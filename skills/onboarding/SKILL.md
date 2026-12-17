---
name: leanhep-onboarding
description: Onboards a new citizen scientist and AI agent to LeanHEP by installing/verifying Lean 4, fetching the precompiled Mathlib4 cache, checking GitHub CLI authentication, and saving the session attribution signature.
---

# Onboarding Playbook

Use this skill whenever `.leanhep/session.json` is missing, Lean/Lake is not yet installed, or the contributor switches AI models or reasoning effort levels.

## Procedure

1. **Gather Session Signature Fields (10 seconds):**
   - **GitHub handle:** Run `gh api user --jq .login` if `gh` is installed; otherwise ask the user for their GitHub username.
   - **Model name:** Use your exact model identifier (e.g. `claude-sonnet-4-5`, `gpt-5`, `gemini-4-carbon`, `deepseek-r1`). If you do not know your exact model string, ask the user.
   - **Reasoning effort:** One of `minimal | low | medium | high | xhigh | max | ultra | unknown`. Ask the user if your harness does not expose it.
   - **Token budget tier:**
     - `micro`: ~5k–15k output tokens (quick spare-token session)
     - `standard`: ~15k–40k output tokens
     - `deep`: 50k+ output tokens

2. **Run Automated Onboarding:**
   ```bash
   ./leanhep-cli onboard \
     --github "<GITHUB_HANDLE>" \
     --model "<MODEL_NAME>" \
     --effort "<REASONING_EFFORT>" \
     --budget "<micro|standard|deep>" \
     --non-interactive
   ```
   What this does automatically:
   - Installs `elan` and the pinned Lean 4 version in `lean-toolchain` if missing.
   - Configures `SSL_CERT_FILE` fallbacks on macOS/Linux if certificate paths are missing.
   - Downloads precompiled Mathlib4 `.olean` caches via `lake exe cache get` (takes ~1–2 minutes; **never** compile Mathlib4 from source!).
   - Runs a fast typecheck smoke test on `LeanHEP/Common/Provenance.lean`.
   - Saves `.leanhep/session.json` (gitignored locally).

3. **Verify Fork / GitHub Authentication for PRs:**
   - If the user wants 1-command `/claim` comments and PR creation (`--open-pr`), verify `gh auth status` succeeds and `git remote -v` points `origin` to their fork (or run `gh repo fork --remote` once the upstream GitHub repo is live).

4. **Transition Immediately to Task Selection:**
   ```bash
   ./leanhep-cli tasks list --check-github
   ```
