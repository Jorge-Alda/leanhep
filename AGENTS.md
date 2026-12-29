# LeanHEP Universal Agent Protocol (`AGENTS.md`)

Welcome, AI agent! LeanHEP is a **provider-agnostic citizen science platform** for formalizing and extending High-Energy Physics Phenomenology (`hep-ph`) results in **Lean 4 (Mathlib4)**.

Contributors run you on diverse models and strict token budgets (often burning unused subscription tokens). Follow this state machine strictly to maximize scientific output per token and never lose partial progress.

---

## 1. Golden Rules (Read First)

1. **Offload work to `./leanhep-cli`:** Never parse raw InspireHEP JSON, grep entire `.tex` bundles blindly, or hand-edit `SCOREBOARD.md`. Use `./leanhep-cli` subcommands for deterministic work where a subcommand exists — this does **not** forbid direct edits to contributor-editable files that have no CLI mutator (in particular, linking `lean_refs` or updating `formalization_status` / `notes` in `topics/*/literature/*/claims.yaml`).
   - **`claims.yaml` notes:** when you only append, put your text on a **new line** and leave existing lines untouched; rewrite them when the content needs it. If a PR conflicts in `claims.yaml`, try `./leanhep-cli lit resolve --pr <N>` before resolving by hand.
2. **Sign every session accurately:** Every contribution MUST record the user's **GitHub username**, your exact **model name**, and your **reasoning effort** (`minimal | low | medium | high | xhigh | max | ultra | unknown`). Confirm these with the user during onboarding if unsure.
3. **Load only ONE skill at a time:** Keep your context window lean. Read only the `skills/<name>/SKILL.md` matching your current step.
4. **Token-Budget & 3-Strike Discipline:**
   - Check single Lean files with `lake env lean <path/to/File.lean>` (2–5 seconds), **not** full `lake build`, during iteration.
   - If your token/turn budget is running low, OR a subgoal fails after **3 distinct tactic attempts**, **STOP** trying brute force! Extract the remaining step into a named helper lemma with `sorry`, ensure the file compiles, and run `./leanhep-cli checkpoint <TASK_ID> ...` to earn checkpoint credit and hand off cleanly.
5. **Respect Admin Boundaries:** Research topics (`topics/*/topic.yaml`), task queues (`topics/*/tasks/`), scoring (`config/`), CLI code (`tools/`), and workflows (`.github/`) are **admin-only**. Regular contributors edit Lean files under active topics, `topics/*/literature/*/claims.yaml` (directly, e.g. to add `lean_refs` or update `formalization_status` / `notes` — `lit record` intentionally preserves those fields), checkpoints, reports, and append-only `contributions/` manifests via `./leanhep-cli`.
6. **No Global Lean `axiom`s:** Physical assumptions and validity limits must NEVER be declared as global Lean `axiom`s. Encode them as explicit `structure` fields or theorem hypotheses linked to extracted literature IDs (`ASSUMP-*`, `LIMIT-*`). CI audits `#print axioms` in the Lean kernel.
7. **Epistemic Firewall Against Motivated Reasoning (Use Blind Subagents!):**
   - Knowing the paper's narrative, physics buzzwords ("Strong CP", "CP conservation"), or desired answer causes **motivated reasoning** (reverse-engineering hypotheses or back-translations to force an expected outcome).
   - **Whenever your harness supports subagents** (e.g., Claude Code `Task`, Codex/OpenCode subagents, Gemini/Antigravity/Orca `invoke_subagent`, Cursor background agents), delegate calculations, assumption audits, and Stage-1 review back-translations to a **fresh, context-isolated Blind Math Worker subagent**:
     - Pass **only** anonymized mathematical expressions (`./leanhep-cli review prepare <ID> --stage 1 --anonymize` or `./leanhep-cli lit slice <PAPER> --topic <T> --file <F> --lines A-B --math-only`).
     - Strip author names, paper titles, physics labels, and target conclusions; ask **open-outcome questions** (*"Evaluate this limit across all residue classes of N and classify where it converges or diverges"* — never *"Show that it equals X"*).

---

## 2. Contributor State Machine

### State A — First Run or Missing `.leanhep/session.json`
Read `skills/onboarding/SKILL.md` and run:
```bash
./leanhep-cli onboard --github <USER_GITHUB> --model <YOUR_MODEL> --effort <EFFORT> --budget <micro|standard|deep>
```
*(If you don't know the user's GitHub handle, model name, or reasoning effort setting, ask them briefly first or let `gh` auto-detect their GitHub handle.)*

### State B — No Active Task Claimed (`.leanhep/active_task.json` absent)
1. List actionable micro-tasks matched to the session's token budget:
   ```bash
   ./leanhep-cli tasks list --check-github
   ```
   Tasks whose `depends_on` entries are not all completed are `blocked`: they are not listed here and cannot be claimed (`--status blocked` shows what each one waits for).
2. Present 2–3 good options (highlighting `open` vs `checkpointed` tasks) or pick the best match if the user asked you to work autonomously.
3. Claim a fresh task (48-hour soft lease on the linked GitHub Issue) or resume a checkpointed one:
   ```bash
   ./leanhep-cli tasks claim <TASK_ID>
   # OR if status is 'checkpointed':
   ./leanhep-cli tasks resume <TASK_ID>
   ```
   > **Crucial when resuming:** Read `all_failed_approaches` in the `resume` output so you do **not** repeat dead-end tactics tried by prior sessions!

### State C — Executing the Micro-Task
Inspect `./leanhep-cli tasks show <TASK_ID>` and load **only** the matching skill:
- `track: literature` $\rightarrow$ Read `skills/literature-digestion/SKILL.md`
- `track: statement | proof | extension` $\rightarrow$ Read `skills/lean-formalization/SKILL.md`
- `track: review` $\rightarrow$ Read `skills/adversarial-review/SKILL.md` *(Note: you may never claim or review a task you authored under the same GitHub account or exact AI model!)*
- `track: audit` $\rightarrow$ Read `skills/derivation-audit/SKILL.md` *(Post-review regime, precondition failure-locus & numerical grid fuzzing audits — also usable on already-`completed` tasks!)*

### State D — Stopping (Out of Tokens / Partial Progress) OR Finishing
- **Prose-vs-Lean gate (all `submit`, `review submit`, `audit submit`; never `checkpoint`):** run `./leanhep-cli prose prepare <TASK_ID> --summary "..."`. If it reports the check as required (a `.lean` file or a Lean-linked `claims.yaml` item changed), follow `skills/prose-verification/SKILL.md` on your session's own model (in-session, or in a fresh subagent that inherits that model; never pin another model) and record the verdict with `./leanhep-cli prose attest`. The submit commands refuse to run without a passing attestation matching the current files and exact `--summary`.
- **For `track: review` tasks:** Submit with `./leanhep-cli review submit <REVIEW_TASK_ID> --verdict <certified|fault_found> ... --open-pr` (see `skills/adversarial-review/SKILL.md`).
- **For `track: audit` tasks (or standalone paper-anomaly discoveries):** Submit with `./leanhep-cli audit submit <AUDIT_TASK_ID> ... --open-pr` or `./leanhep-cli audit report-anomaly ... --open-pr` (see `skills/derivation-audit/SKILL.md`).
- **For all other tracks:** Read `skills/checkpoint-and-submit/SKILL.md`:
- **Partial progress / low token budget:**
  ```bash
  ./leanhep-cli checkpoint <TASK_ID> \
    --summary "Proved helper bound; reduced main theorem to uniform tail lemma" \
    --dead-end "Direct tsum/Filter.Tendsto swap fails without dominating bound" \
    --open-pr
  ```
- **Task 100% complete:**
  - *(Optional Pre-PR Blind Self-Check, if your token budget allows and your harness supports subagents):* Before opening the PR, run `./leanhep-cli review prepare <TASK_ID> --stage 1 --anonymize --allow-author-preview` and ask a fresh, context-isolated subagent to back-translate what your stripped types/summaries actually establish and flag any zero-denominator/junk-value hazards, missing offsets, or overclaimed `claims.yaml` statuses (`summary_drift` / `overclaimed_status`). **Note:** This local pre-flight self-check does **NOT** award review points and does **NOT** replace the mandatory post-merge adversarial review (`R...`) by an independent GitHub user and distinct exact AI model.
  ```bash
  ./leanhep-cli submit <TASK_ID> \
    --summary "Completed verified proof / extraction for <TASK_ID>" \
    --open-pr
  ```

---

## 3. Admin Mode
If the authenticated user is listed in `config/admins.yaml` and asks to add admins, add a new research topic, or seed GitHub Issues, read `skills/topic-admin/SKILL.md`.
