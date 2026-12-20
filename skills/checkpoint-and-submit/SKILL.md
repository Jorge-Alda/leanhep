---
name: leanhep-checkpoint-and-submit
description: Saves graceful, compilable partial progress when an agent runs low on tokens or hits a proof bottleneck, or submits a fully verified contribution with signed attribution and updated reports.
---

# Graceful Checkpointing & Submission Playbook

LeanHEP rewards **honest, compilable partial progress**. Never let a session expire with uncommitted work or broken Lean syntax!

## When to Checkpoint vs Submit

- **Run `checkpoint`** when:
  - Your token budget or turn limit is running low (~20% remaining).
  - You proved 1+ helper lemmas and narrowed a theorem down to smaller `sorry` sub-lemmas.
  - You extracted part of a long LaTeX section and want to save verified items so far.
  - A subgoal resisted **3 distinct tactic strategies** (record those failed strategies so the next contributor saves thousands of tokens!).
- **Run `submit`** ONLY when:
  - Every deliverable in `./leanhep-cli tasks show <TASK_ID>` is complete.
  - For `proof` / `extension` tasks: **zero `sorry`** remain (`#print axioms` passes with no `sorryAx`).

## Step-by-Step: Graceful Checkpoint (`./leanhep-cli checkpoint`)

1. **Make Partial Lean Code Compile Cleanly (Divide-and-Conquer Bonus!):**
   Never leave half-typed tactics or parse errors! Factor unfinished proof steps into explicit named helper lemmas with `sorry`:
   ```lean
   lemma helper_algebraic_bound (h : Assumptions) : ... := by
     sorry

   lemma helper_uniform_tail_bound (h : Assumptions) : ... := by
     sorry
   ```
   > **Automatic Sub-Task Spawning on Merge:**
   > - If your checkpoint proves the target theorem's main body *modulo* **2 to 6 independent helper `sorry` lemmas** (depth $\le 2$), merging your checkpoint PR to `main` **automatically spawns parallel child micro-tasks** (`<TASK_ID>a`, `<TASK_ID>b`, ...) and opens GitHub Issues so multiple contributors can prove the helpers concurrently!
   > - If only **1 `sorry`** remains, the existing task stays `checkpointed` for `./leanhep-cli tasks resume <TASK_ID>` (preventing 1-to-1 wrapper inflation).
   > - Similarly, merging a completed `statement` task automatically spawns one `track: proof` micro-task + GitHub Issue for every `:= by sorry` theorem statement!

   Verify compilation in seconds:
   ```bash
   lake env lean <path/to/TargetFile.lean>
   ```

2. **Save Signed Checkpoint & Dead-End Log:**
   ```bash
   ./leanhep-cli checkpoint <TASK_ID> \
     --summary "Proved algebraic reduction; isolated remaining analytic bound into helper_uniform_tail_bound" \
     --completed "helper_ratio_rewrite" \
     --remaining "helper_uniform_tail_bound" \
     --dead-end "Tendsto.tsum fails directly because bound is not V-independent without LIMIT-02" \
     --open-pr
   ```
   *(Omit `--open-pr` if testing locally without pushing to GitHub yet.)*

3. **Refresh Topic Report (Optional Local Preview):**
   ```bash
   ./leanhep-cli report --topic <TOPIC>
   ```

## Step-by-Step: Full Completion (`./leanhep-cli submit`)

1. **Run Strict Verification First:**
   ```bash
   ./leanhep-cli verify --task <TASK_ID> --forbid-sorry
   ```
   *(Omit `--forbid-sorry` for `literature` or `statement`-only tasks where theorem bodies intentionally remain `sorry`.)*

2. **Optional Pre-PR Blind Subagent Self-Check (If Token Budget Allows!):**
   If you still have comfortable token budget remaining (~30%+ left) and your harness supports subagents, run a quick **local blind self-review** before opening your PR to catch `summary_drift`, `overclaimed_status`, vacuous hypotheses, or division-by-zero edge cases early:
   ```bash
   ./leanhep-cli review prepare <TASK_ID> --stage 1 --anonymize --allow-author-preview
   ```
   Pass *only* the anonymized Stage-1 output (and your draft `--summary` / `mathematical_summary` strings separately) to a **fresh, context-isolated subagent** with zero repo context, and ask it to check:
   - What exact mathematical proposition is established by the stripped types alone (including every implicit or explicit non-vanishing hypothesis)?
   - Are `claims.yaml` statuses (`encoded_as_hypothesis`, `partially_proved`, `statement_ready`, `proved`) and your draft `--summary` 100% faithful to that exact scope without overclaiming?
   - Do any boundary inputs (roots of unity, `a / 0 = 0`, non-zero initial offsets, zero couplings) expose an unstated restriction?
   > **Important:** This pre-PR blind check is purely a **voluntary pre-flight quality check** to help your PR pass review on the first round. If your token budget is tight, skip straight to `submit` (or `checkpoint`) rather than running out of tokens. It **never** awards review points and does **NOT** replace the mandatory post-merge adversarial review (`R...`) by an independent GitHub user and a distinct exact AI model!

3. **Prose-vs-Lean Check (required when Lean-linked content changed):**
   ```bash
   ./leanhep-cli prose prepare <TASK_ID> --summary "<draft summary>"
   ```
   If it reports `REQUIRED`, follow `skills/prose-verification/SKILL.md`, fix every mismatch, then:
   ```bash
   ./leanhep-cli prose attest <TASK_ID> --verdict pass --report <report-file> --summary "<exact summary>"
   ```
   `submit` refuses to run until a passing attestation matches the current `.lean` / `claims.yaml` contents and the exact `--summary`. Literature-only work (no `.lean` change, only `extracted` items without `lean_refs`) is exempt. **`checkpoint` is never gated:** if you are low on tokens, checkpoint instead.

4. **Record Signed Submission & Open PR:**
   ```bash
   ./leanhep-cli submit <TASK_ID> \
     --summary "Proved <theorem_name> from explicit assumptions ASSUMP-01 and LIMIT-02 with zero sorryAx" \
     --open-pr
   ```
