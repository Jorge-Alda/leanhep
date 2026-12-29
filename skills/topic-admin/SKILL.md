---
name: leanhep-topic-admin
description: Admin-only playbook for adding new repository admins, scaffolding new hep-ph research topics, locking seed InspireHEP/arXiv papers, creating scored micro-tasks, and syncing GitHub Issues.
---

# Admin Governance & Topic Management Playbook

> **Restricted to Repository Admins:** Only GitHub users listed in `config/admins.yaml` may modify admin lists, create research topics (`topics/*/topic.yaml`), or edit official task queues (`topics/*/tasks/*.yaml`). Both `.github/CODEOWNERS` and `.github/workflows/verify-pr.yml` enforce this check on every PR.

## 1. Adding a Future Admin
To grant admin privileges to another physicist or maintainer:
```bash
./leanhep-cli admin add-admin <NEW_ADMIN_GITHUB_HANDLE> --note "Co-maintainer for hep-ph topics"
```
This updates `config/admins.yaml` **and** automatically regenerates `.github/CODEOWNERS` so both stay synchronized. Commit and merge to `main`.

## 2. Adding a New Research Topic (1 Command)
```bash
./leanhep-cli admin add-topic \
  --id 001-strong-cp-garbrecht-tamarit \
  --title "Strong CP Order of Limits & Canonical Quantization (Garbrecht, Tamarit et al.)" \
  --description "Formalizing and testing claims on topological sector summation, volume limits, and canonical quantization in QCD." \
  --arxiv "2205.15093,2403.00747,2404.16026,2511.04216" \
  --fetch-sources \
  --seed-wave1
```
What this does automatically:
1. Creates `topics/<id>/topic.yaml` and a separate Lake package in `topics/<id>/lean/`. Use its returned `lean_root` for repository-relative task paths. Run direct Lake commands in the package directory. The existing Strong CP package remains at the repository root.
2. Queries InspireHEP for each seed arXiv ID, downloads version-pinned LaTeX sources to gitignored `.leanhep/cache/latex/`, and commits SHA-256 file hashes + line counts in `sources.lock.json` and `metadata.json`.
3. Seeds Wave-1 micro-tasks (`T001-01.yaml`, ...) in `topics/<id>/tasks/` and generates initial `REPORT.md`.

## 3. Adding Custom Follow-Up Micro-Tasks (Neutral Open-Outcome Framing!)
> **One Question Per Task:**
> A task asks **one** question that fits one session and one review. Do not bundle independent items and leave contributors to checkpoint a subset.
> - Give each question its own task. Questions that do not use each other's results get no `depends_on`, so they can be claimed in parallel.
> - Chain with `--depends-on` only where a task needs an earlier result. Put shared definitions in the earlier task and `import` its file instead of redefining them. A dependent task stays blocked until the earlier one passes review.
> - `add-task`, `approve-anomaly` and CI reject new `statement`, `proof` and `extension` tasks with more numbered items than `config/task_limits.yaml` allows. `--multipart-reason` is for steps of a single argument, not for bundles.
> - The count only sees `(1)`, `(2)`, ... markers. Lettered or unnumbered bundles pass the check but are still bundles.
> - Each completed task earns its track's points, so splitting a bundle also raises the total points it pays.

> **Anti-Motivated-Reasoning Rule for Task Authors:**
> Frame `statement` and `extension` task titles and instructions as **open-outcome mathematical questions** (*"Evaluate and formalize the fixed-cutoff large-volume limits of ... across residue classes of N mod 3 and determine whether the outer limit exists"*) rather than telegraphing the expected numerical answer or physical verdict (*"Prove that X equals 1 - 2i√3"* or *"Prove CP is conserved"*). This prevents contributor agents from reverse-engineering definitions to force a predetermined answer.

```bash
./leanhep-cli admin add-task \
  --topic 001 \
  --id T001-05 \
  --title "Formalize order-of-limits correlator statement from Ai:2022htq#EQ-01" \
  --track statement \
  --budget micro \
  --tokens "8k-15k" \
  --depends-on "T001-01" \
  --target-file "LeanHEP/Topics/StrongCP/Claims/OrderOfLimits.lean" \
  --instructions "Translate extracted assumptions and EQ-01 into Lean 4 structures and theorem statements."
```

When promoting an ordinary approved proposal, include `--proposal-issue NUMBER --proposer HANDLE --proposer-model MODEL --proposer-effort EFFORT` in the `admin add-task` command. Use the original issue signature and `unknown` for missing model or effort. Record the issue on one task only. The scoreboard awards 20 points once per proposal. Use `approve-anomaly` for paper anomalies, which receive their own 25-point award.

## 4. Automatic `sorry` Harvesting & Syncing Tasks to GitHub Issues
On every merge to `main`, `.github/workflows/update-scoreboard.yml` automatically runs `./leanhep-cli admin harvest-sorrys --sync-issues` to:
- Spawn one `track: proof` micro-task per `sorry` theorem from newly completed `statement` tasks.
- Split checkpointed `proof` tasks that reduced their main theorem to **2–6 helper `sorry` lemmas** (up to depth 2) into parallel child micro-tasks (`T001-05a`, `T001-05b`, ...) and mark the parent `decomposed` until all children pass `#print axioms`.
- Open GitHub Issues for tasks whose last `depends_on` entry has just been completed. Until then a task is `blocked`: not listed, not claimable, and without an Issue. Keep `status: open` in its YAML, since `blocked` is computed.

You can also run it locally anytime:
```bash
# Preview what sorry tasks would be spawned:
./leanhep-cli admin harvest-sorrys --topic 001 --dry-run

# Generate task YAMLs and sync GitHub Issues:
./leanhep-cli admin harvest-sorrys --topic 001 --sync-issues
```

## 5. Post-Review Regime Audits (`seed-audits`) & Paper Anomaly Bounties (`approve-anomaly`)
- **Seed retrospective `D...` (`track: audit`) micro-tasks on tasks that ALREADY passed `R...` review (`status: completed`):**
  ```bash
  ./leanhep-cli admin seed-audits --topic 001
  ./leanhep-cli admin sync-issues --topic 001
  ```
- **Approve a contributor's `ANOM-NNN-XX` paper anomaly proposal (spawns `T...` task & awards `+25 pt` Discovery Bounty):**
  ```bash
  ./leanhep-cli admin approve-anomaly ANOM-001-01 --spawn-task T001-15 --track extension
  ./leanhep-cli admin sync-issues --topic 001
  ```

An approved anomaly spawns only one task. If its record holds several findings, pass `--instructions` covering the first one and create the others with `admin add-task`.
