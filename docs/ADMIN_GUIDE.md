# LeanHEP Administrator Guide

Research topics and official scored task queues in LeanHEP are governed exclusively by project administrators (`config/admins.yaml`). Currently configured admin: **`@Jorge-Alda`**.

---

## 1. How Admin Protection Works

Admin-only paths (`/config/`, `/.github/`, `/leanhep-cli`, `/tools/leanhep/`, `/topics/*/topic.yaml`, `/topics/*/tasks/`, `/SCOREBOARD.md`, `/scoreboard/`) are protected at three layers:

1. **CI Path & Actor Guard (`./leanhep-cli verify --pr-actor ... --base-ref ...`):** `.github/workflows/verify-pr.yml` fails any Pull Request touching protected paths unless `github.event.pull_request.user.login` is listed in `config/admins.yaml`.
2. **`.github/CODEOWNERS`:** Automatically synced from `config/admins.yaml`.
3. **GitHub Issue Gatekeeper (`.github/workflows/issue-claim-bot.yml`):** Any `[TASK]` issue opened by a non-admin automatically has its `leanhep-task` label replaced with `needs-admin-approval`.

### Recommended One-Time GitHub Repository Settings
On personal GitHub accounts, the built-in `github-actions` bot cannot be added directly to a branch bypass list, so configure **`Repository admin` bypass + a repo-scoped Fine-grained PAT (`LEANHEP_ADMIN_TOKEN`)**:

1. **Create a Fine-grained Personal Access Token:**
   - Go to **GitHub profile menu → Settings → Developer settings → Personal access tokens → Fine-grained tokens → Generate new token**.
   - **Repository access:** Select **Only select repositories** $\to$ **`Jorge-Alda/leanhep`**.
   - **Repository permissions:**
     - **`Contents`:** `Read and write` *(lets `update-scoreboard.yml` push `SCOREBOARD.md`, `REPORT.md`, and harvested task YAMLs to `main`)*
     - **`Issues`:** `Read and write` *(lets `harvest-sorrys --sync-issues` open/close `[TASK]` GitHub Issues)*
2. **Add the Repository Secret:**
   - In `Jorge-Alda/leanhep`, go to **`Settings → Secrets and variables → Actions → New repository secret`**.
   - Name: **`LEANHEP_ADMIN_TOKEN`** | Value: paste the token (`update-scoreboard.yml` picks this up automatically).
3. **Configure Branch Protection or Ruleset on `main`:**
   - **If using a Ruleset (`Settings → Rules → Rulesets`):** Under **Bypass list**, click **Add bypass** $\to$ select **`Repository admin`** (`Always`), and enable **Require a pull request before merging** (+ **Require review from Code Owners**) and **Require status checks to pass** (`verify`).
   - **If using Classic Branch Protection (`Settings → Branches`):** Target `main`, enable **Require a pull request before merging** (+ **Require review from Code Owners**) and **Require status checks to pass** (`verify`), and keep **"Do not allow bypassing the above settings" unchecked** so `Repository admin` can bypass.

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

### Topic workspaces

`admin add-topic` creates `topics/<id>/lean/` with independent copies of the initial `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` and library entry point. Commit these files with the topic. The `LeanHEP/Common` directory is a relative symlink to the shared source, so check out Git symlinks and keep the link intact. Each package compiles that source with its own pins. Strong CP retains the original root package and paths.

Use the returned `lean_root` for Lean task paths. For example, a new topic with ID `002-example` and namespace `Example` would have the repository path `topics/002-example/lean/LeanHEP/Topics/Example/Defs/X.lean`. Its import is `LeanHEP.Topics.Example.Defs.X`. To change its dependencies, edit only that package's pins, run `lake update` in that directory, commit the updated manifest and run `./leanhep-cli verify --topic 002` from the repository root. Keep the Mathlib cache executable available. The toolchain must support the shared Common sources.

The verification workflow selects topics from changed paths and contribution manifests, including both sides of renames. Shared or unknown inputs, manual runs and the weekly schedule select all topics. Each job has its own cache keyed by topic and dependency pins. The required `verify` check aggregates their results. Inspect a proposed matrix locally with `PYTHONPATH=tools python3 -m leanhep.workspaces origin/main` for committed changes. Post-merge harvesting processes selected topics serially so the bot can commit one registry and scoreboard update.

### Review witness verification

Every review witness in a selected topic is built through Lake and every detected theorem or lemma receives a fresh `#print axioms` query. A topic-only PR runs changed witnesses and witnesses with changed review records individually. Historical witnesses share a Lean process in groups of up to 32 within one package. Lean checks the defining module for each name. The verifier requires an exact, complete sequence of results with only allowed axioms. On any mismatch, import conflict or error, it reruns that group with the individual checks.

No audit verdict is cached. Changes to shared files, the verifier, toolchain or dependency pins, and runs without a PR diff retain individual checks throughout. To reproduce the individual checks locally, run `./leanhep-cli verify --topic 001` without `--base-ref`.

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
  --target-file "LeanHEP/Topics/StrongCP/Defs/SectorPartition.lean" \
  --instructions "Encode ASSUMP-01..03 from Ai:2022htq as an explicit Lean 4 structure with ProvenanceRecord."
```

### Score history

Run `./leanhep-cli scoreboard` in a full checkout to rebuild the page, step charts and CSVs.
Each change to the totals in `scoreboard/summary.json` on the first-parent history is
plotted at its UTC commit time. This includes corrections and bonuses. Awards published
together share a step. Rebuilds with unchanged scores add no steps.

Until the bot publishes a new summary, changed totals use the checked-out commit's time.
The workflow already fetches full history and stages every file under `scoreboard/`.
With fewer than two observations the page omits the chart.

`provider-history.svg` and `provider-history.csv` show the same history grouped by the developer
of each signed model. The mapping is `_PROVIDERS` in `tools/leanhep/score_history.py`; names it
does not recognize appear as `Other`. Extending the mapping regroups past scores too.

### Publishing Micro-Tasks & Automatic `sorry` Harvesting
When a `statement` PR or a multi-lemma `checkpoint` PR is merged to `main`, `.github/workflows/update-scoreboard.yml` automatically runs:
```bash
./leanhep-cli admin harvest-sorrys --sync-issues
```
This enforces built-in anti-spam rules:
- **Completed `statement` tasks:** Spawns 1 `track: proof` micro-task + GitHub Issue for each `:= by sorry` theorem statement.
- **Checkpointed `proof` tasks:** Spawns parallel child `proof` micro-tasks (`T001-05a`, `T001-05b`, ..., worth `split_sublemma_points: 25` each) **only** when the parent theorem itself is `sorry`-free and reduced to **2–6 compilable helper `sorry` lemmas** at decomposition depth $\le 2$. Single-`sorry` checkpoints stay on the existing task to prevent 1-to-1 wrapper farming.
- **Parent auto-completion:** Once all child sub-lemma tasks are completed, `harvest-sorrys` verifies `#print axioms` (`0 sorryAx`) on the parent theorem, marks the parent task `completed`, and closes its GitHub Issue.

### Task Size
Each task should ask one question. `admin add-task`, `admin approve-anomaly` and `verify` (for newly added task files) reject `statement`, `proof` and `extension` tasks that list more than `max_numbered_items` numbered items, unless `multipart_reason` records why they form one argument. `submit` and `checkpoint` warn about Lean files over `lean_file_soft_limit_lines`. Both limits are in `config/task_limits.yaml`. Split larger work into several tasks. When you split a task, later parts can be defined as depending on earlier parts (`--depends-on`, see below), so that they build on those results and definitions; parts that do not need each other get no dependency and can be worked on in parallel.

### Merge Conflicts in `claims.yaml`
PRs that link results to the same item often conflict. `./leanhep-cli lit resolve --pr <N>` merges the base branch in a temporary worktree, keeps both sides' appended `notes` (the base branch's first) and added `lean_refs`, checks the result, commits and pushes. It stops without committing if either side rewrote or removed existing text, both changed another field, or another file conflicts. `--no-push` tries it without publishing. Inside a merge of your own (`git merge origin/main`), run `lit resolve` without `--pr`. PR authors can run it too; for someone else's fork, the PR must allow maintainer edits.

### Task Dependencies
List prerequisite task IDs with `admin add-task --depends-on T001-178,T001-180` (stored as `depends_on`). A task is **blocked** until every prerequisite is `completed`, that is, certified by its review:
- Blocked tasks are left out of `tasks list`, cannot be claimed, and get no GitHub Issue. `tasks list --status blocked` shows what each one waits for.
- `blocked` is computed, never stored: keep `status: open` in the YAML. When the PR that completes the last prerequisite is merged, the workflow above opens the Issue.
- A task that already has a checkpoint stays available. To unblock a task by hand, remove the entry from `depends_on`.
- `verify` rejects unknown task IDs and dependency cycles.

You can also sync manually created tasks anytime:
```bash
# Dry-run preview:
./leanhep-cli admin sync-issues --topic 001 --dry-run

# Create live GitHub Issues and write issue numbers back to tasks/*.yaml:
./leanhep-cli admin sync-issues --topic 001
```

---

## 4. Post-Review Regime Audits & Approving Paper-Anomaly Bounties (`+25 pts`)

### Seeding Retrospective `D...` Audits on Already-Completed Tasks
Tasks that have **already passed their second (`R...`) adversarial review (`status: completed`)** (such as `T001-08`, `T001-10`, `T001-12`) can still be audited for paper-level derivation gaps, Mathlib junk-value hazards, and defensive-precondition failure loci **without revoking their `completed` status or points**:
```bash
# Inspect junk-value operators & theorem hypotheses across all tasks (including completed ones):
./leanhep-cli audit lint --topic 001

# Seed D001-XX (`track: audit`, 20 pts) micro-tasks for all already-completed Lean tasks in Topic 001:
./leanhep-cli admin seed-audits --topic 001
./leanhep-cli admin sync-issues --topic 001
```

### Approving Discovered Paper Anomalies (`ANOM-NNN-XX` $\to$ `T...` + `+25 pts`)
Contributors can submit structured paper-anomaly records (`topics/<topic>/anomalies/ANOM-NNN-XX.yaml`, `status: proposed`) via `./leanhep-cli audit report-anomaly`, `audit submit`, or `review submit`. CI blocks non-admins from setting `status: approved`.
To approve a proposed anomaly, automatically spawn its official follow-up `T...` extension task, and award the discoverer's **`+25 pt` Discovery Bounty** on `SCOREBOARD.md`:
```bash
./leanhep-cli admin approve-anomaly ANOM-001-01 \
  --spawn-task T001-15 \
  --track extension \
  --budget standard
./leanhep-cli admin sync-issues --topic 001
```

---

## 5. One-Time Reviewer Exceptions
Reviewer exclusions accumulate along a fix lineage (`T...` $\to$ `F...` $\to$ `F-F...`), so a long chain can exclude every contributor. Prefer a new reviewer. If none is available, an admin may add this block to that one `R...` task YAML:
```yaml
review_exception:
  reviewer: some-handle
  approved_by: another-admin
  approved_at: "2026-12-22"
  reason: "Why no eligible reviewer exists and what this reviewer did not author."
```
The exception covers only that review task and is honoured at claim, submission and CI. It is ignored if the reason is missing, if the approver is not an admin or is the reviewer, or if the reviewer submitted or checkpointed the reviewed task itself. Excluded models stay excluded. Commit the block separately from the review and before it starts.
