# LeanHEP Administrator Guide

Research topics and official scored task queues in LeanHEP are governed exclusively by project administrators (`config/admins.yaml`). Currently configured admin: **`@Jorge-Alda`**.

---

## 1. How Admin Protection Works

Admin-only paths (`/config/`, `/.github/`, `/leanhep-cli`, `/tools/leanhep/`, `/topics/*/topic.yaml`, `/topics/*/tasks/`, `/SCOREBOARD.md`, `/scoreboard/`) are protected at three layers:

1. **CI Path & Actor Guard (`./leanhep-cli verify --pr-actor ... --base-ref ...`):** `.github/workflows/verify-pr.yml` fails any Pull Request touching protected paths unless `github.event.pull_request.user.login` is listed in `config/admins.yaml`.
2. **`.github/CODEOWNERS`:** Automatically synced from `config/admins.yaml`.
3. **GitHub Issue Gatekeeper (`.github/workflows/issue-claim-bot.yml`):** Any `[TASK]` issue opened by a non-admin automatically has its `leanhep-task` label replaced with `needs-admin-approval`.

### Recommended One-Time GitHub Repository Settings
After pushing the repository to GitHub, enable **Branch Protection** (or a **Repository Ruleset**) on `main`:
- Require a Pull Request before merging
- Require review from **Code Owners**
- Require status check **`verify`** (from `verify-pr.yml`) to pass before merging

---

## 2. How to Add More Admins in the Future

Run a single CLI command from the repository root:

```bash
./leanhep-cli admin add-admin <NEW_GITHUB_USERNAME> --note "Co-admin for <area>"
```

What this command updates automatically:
1. Appends `<NEW_GITHUB_USERNAME>` to [`config/admins.yaml`](../config/admins.yaml) with a UTC timestamp and note.
2. Regenerates [`.github/CODEOWNERS`](../.github/CODEOWNERS) so every protected path includes `@<NEW_GITHUB_USERNAME>`.

To remove an admin later:
1. Delete their entry from `config/admins.yaml`.
2. Run `./leanhep-cli admin sync-codeowners` to update `.github/CODEOWNERS`.
3. Commit and merge via an admin-approved PR.

---

## 3. How to Launch a New Research Topic

Adding a new `hep-ph` research topic takes one command:

```bash
./leanhep-cli admin add-topic \
  --id 001-strong-cp-garbrecht-tamarit \
  --title "Strong CP Problem: Order of Limits & Canonical Quantization (Garbrecht, Tamarit et al.)" \
  --description "Formalizing and extending claims on topological sector summation, volume limits, and canonical quantization." \
  --arxiv "2205.15093,2403.00747,2404.16026,2511.04216" \
  --fetch-sources \
  --seed-wave1
```

### What `--fetch-sources` Does (Gitignored LaTeX Policy)
- Resolves each arXiv ID via **InspireHEP** (`https://inspirehep.net/api/literature`) to obtain its canonical `inspire_key` (e.g. `Ai:2022htq`), metadata, and BibTeX.
- Queries the arXiv API to pin the exact version (`2205.15093v3`), downloads the `.tar.gz`/`.gz` e-print source into **gitignored** `.leanhep/cache/latex/<topic>/<texkey>/`, and commits only cryptographic SHA-256 file hashes + line counts in `topics/<topic>/literature/sources.lock.json`.
- Whenever contributors or CI run `./leanhep-cli lit sync --topic 001`, they obtain byte-identical `.tex` files with guaranteed reproducible line numbers — without redistributing third-party LaTeX in git.

### Adding Additional Papers to an Existing Topic
```bash
./leanhep-cli lit fetch <ARXIV_ID_OR_TEXKEY> --topic 001
```

### Adding Wave-2 / Wave-3 Tasks (Statements, Proofs, Extensions)
```bash
./leanhep-cli admin add-task \
  --topic 001 \
  --id T001-05 \
  --title "Formalize finite-volume topological sector partition assumptions" \
  --track statement \
  --budget micro \
  --tokens "8k-15k" \
  --depends-on "T001-01" \
  --target-file "LeanHEP/Topics/StrongCPGarbrechtTamarit/Defs/SectorPartition.lean" \
  --instructions "Encode ASSUMP-01..03 from Ai:2022htq as an explicit Lean 4 structure with ProvenanceRecord."
```

### Publishing Micro-Tasks to GitHub Issues
```bash
# Dry-run preview:
./leanhep-cli admin sync-issues --topic 001 --dry-run

# Create live GitHub Issues and write issue numbers back to tasks/*.yaml:
./leanhep-cli admin sync-issues --topic 001
```

---

## 4. Approving Contributor Extension Proposals

Regular contributors can suggest new toy-model checks, corollaries, or counterexample lemmas using the **Extension or Follow-Up Task Proposal** GitHub Issue template (`[PROPOSAL] ...`).
To promote a good proposal into an official scored micro-task:
1. Run `./leanhep-cli admin add-task ...` referencing the active topic and target Lean file under `Extensions/`.
2. Run `./leanhep-cli admin sync-issues --topic <TOPIC>` (or link `github_issue:` directly to the proposal issue number and replace label `needs-admin-approval` with `leanhep-task` + `status:open`).
