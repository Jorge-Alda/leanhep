"""Automated, provider-agnostic onboarding for LeanHEP citizen scientists."""

from __future__ import annotations

import os
import platform
import shutil
import ssl
import subprocess
import sys
import urllib.request
from pathlib import Path
from typing import Any

from .constants import BUDGET_TIERS, REASONING_EFFORTS, REPO_ROOT
from .session import detect_github_handle, load_session, save_session


def augmented_env() -> dict[str, str]:
    """Return environment with ~/.elan/bin on PATH and sane SSL_CERT_FILE fallback."""
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    path_parts = env.get("PATH", "").split(os.pathsep)
    if elan_bin not in path_parts and Path(elan_bin).is_dir():
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")

    cert_file = env.get("SSL_CERT_FILE")
    if not cert_file or not Path(cert_file).is_file():
        default_paths = ssl.get_default_verify_paths()
        candidates = [
            default_paths.cafile,
            "/etc/ssl/cert.pem",
            "/etc/ssl/certs/ca-certificates.crt",
            "/etc/pki/tls/certs/ca-bundle.crt",
        ]
        for cand in candidates:
            if cand and Path(cand).is_file():
                env.setdefault("SSL_CERT_FILE", cand)
                break
    return env


def _which(cmd: str, env: dict[str, str]) -> str | None:
    return shutil.which(cmd, path=env.get("PATH"))


def _install_elan(env: dict[str, str]) -> bool:
    print("[onboard] `elan` (Lean version manager) not found. Installing via official elan-init.sh...")
    url = "https://elan.lean-lang.org/elan-init.sh"
    script_path = REPO_ROOT / ".leanhep" / "elan-init.sh"
    script_path.parent.mkdir(parents=True, exist_ok=True)
    req = urllib.request.Request(url, headers={"User-Agent": "LeanHEP-Onboard/0.1"})
    with urllib.request.urlopen(req, timeout=30) as resp:
        script_path.write_bytes(resp.read())
    script_path.chmod(0o755)
    proc = subprocess.run(
        ["sh", str(script_path), "-y", "--default-toolchain", "none"],
        cwd=REPO_ROOT,
        env=env,
        check=False,
    )
    return proc.returncode == 0


def run_onboard(
    github: str | None = None,
    model: str | None = None,
    effort: str | None = None,
    budget: str | None = None,
    skip_cache: bool = False,
    install_missing: bool = True,
    non_interactive: bool = False,
    topic: str | None = None,
) -> int:
    print("=== LeanHEP Citizen Science Onboarding ===")
    print(f"[1/5] System check: {platform.system()} {platform.machine()} | Python {sys.version.split()[0]}")
    env = augmented_env()

    if not _which("git", env):
        print("ERROR: `git` is required. Please install git first.", file=sys.stderr)
        return 1

    # Step 2: GitHub CLI & identity
    gh_bin = _which("gh", env)
    detected_gh = detect_github_handle()
    if gh_bin:
        print(f"[2/5] GitHub CLI (`gh`): found ({gh_bin})" + (f" | authenticated as @{detected_gh}" if detected_gh else " | not logged in (`gh auth login` needed before opening PRs)"))
    else:
        print("[2/5] GitHub CLI (`gh`): not installed (recommended for 1-command `/claim` and PR submission: https://cli.github.com/)")

    workspace = REPO_ROOT
    if topic:
        from .latex import resolve_topic_dir
        from .workspaces import topic_package

        workspace = REPO_ROOT / topic_package(resolve_topic_dir(topic))
    # Step 3: Elan + Lean 4 toolchain
    toolchain = (workspace / "lean-toolchain").read_text(encoding="utf-8").strip()
    if not _which("elan", env) and not _which("lake", env):
        if install_missing:
            ok = _install_elan(env)
            env = augmented_env()
            if not ok or not _which("lake", env):
                print("ERROR: Failed to install `elan`. Install manually from https://lean-lang.org/install/", file=sys.stderr)
                return 1
        else:
            print("ERROR: `elan`/`lake` not found and --no-install-missing was set.", file=sys.stderr)
            return 1

    lean_proc = subprocess.run(
        ["lean", "--version"],
        cwd=workspace,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if lean_proc.returncode != 0:
        print(f"[3/5] Installing pinned Lean toolchain `{toolchain}` via elan...")
        tc_proc = subprocess.run(
            ["elan", "toolchain", "install", toolchain],
            cwd=workspace,
            env=env,
            check=False,
        )
        if tc_proc.returncode != 0:
            print(f"ERROR: Could not install Lean toolchain {toolchain}.", file=sys.stderr)
            return 1
        lean_proc = subprocess.run(
            ["lean", "--version"],
            cwd=workspace,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
    print(f"[3/5] Lean toolchain ready: {lean_proc.stdout.strip().splitlines()[0]}")

    # Step 4: Mathlib cache & fast single-file sanity check
    if not (workspace / ".lake" / "packages" / "mathlib").exists():
        print("[4/5] Fetching Lake dependencies (`lake update` / `lake resolve-deps`)...")
        manifest_exists = (workspace / "lake-manifest.json").exists()
        dep_cmd = ["lake", "exe", "cache", "get"] if manifest_exists and not skip_cache else ["lake", "update"]
        subprocess.run(dep_cmd, cwd=workspace, env=env, check=False)

    if not skip_cache:
        print("[4/5] Ensuring precompiled Mathlib4 `.olean` cache (`lake exe cache get`)...")
        cache_proc = subprocess.run(
            ["lake", "exe", "cache", "get"],
            cwd=workspace,
            env=env,
            check=False,
        )
        if cache_proc.returncode != 0:
            print("WARNING: `lake exe cache get` returned non-zero; continuing to compilation smoke test.")
    else:
        print("[4/5] Skipping `lake exe cache get` (--skip-cache).")

    smoke_target = "LeanHEP/Common/Provenance.lean"
    smoke_proc = subprocess.run(
        ["lake", "env", "lean", smoke_target],
        cwd=workspace,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    if smoke_proc.returncode != 0:
        print(f"ERROR: Lean smoke test failed on {smoke_target}:\n{smoke_proc.stderr or smoke_proc.stdout}", file=sys.stderr)
        return 1
    print(f"[4/5] Lean 4 smoke check passed (`{smoke_target}` typechecked cleanly).")

    # Step 5: Contributor session signature
    existing: dict[str, Any] = load_session() or {}
    resolved_gh = github or existing.get("github") or detected_gh
    resolved_model = model or existing.get("model")
    resolved_effort = effort or existing.get("reasoning_effort") or "unknown"
    resolved_budget = budget or existing.get("budget_tier") or "standard"

    if not non_interactive and sys.stdin.isatty():
        if not resolved_gh:
            resolved_gh = input("Enter your GitHub username: ").strip()
        if not resolved_model:
            resolved_model = input("Enter your AI agent model name (e.g. claude-sonnet-4-5, gpt-5, gemini-4-carbon): ").strip()
        if effort is None and not existing.get("reasoning_effort"):
            ans = input(f"Enter reasoning effort [{'/'.join(REASONING_EFFORTS)}] (default: medium): ").strip().lower()
            resolved_effort = ans or "medium"
        if budget is None and not existing.get("budget_tier"):
            ans = input(f"Enter session token budget tier [{'/'.join(BUDGET_TIERS)}] (default: standard): ").strip().lower()
            resolved_budget = ans or "standard"

    if resolved_gh and resolved_model:
        record = save_session(
            github=resolved_gh,
            model=resolved_model,
            reasoning_effort=resolved_effort,
            budget_tier=resolved_budget,
        )
        print(
            f"[5/5] Contributor signature saved to `.leanhep/session.json`:\n"
            f"      GitHub: @{record['github']} | Model: {record['model']} | "
            f"Effort: {record['reasoning_effort']} | Budget: {record['budget_tier']}"
        )
    else:
        print(
            "[5/5] Toolchain ready! Before claiming a task, set your contributor signature with:\n"
            "      ./leanhep-cli session set --github <YOUR_GITHUB> --model <MODEL_NAME> --effort <low|medium|high|max>"
        )

    print("\nNext step: list small citizen-science tasks matched to your token budget:")
    print("  ./leanhep-cli tasks list")
    return 0
