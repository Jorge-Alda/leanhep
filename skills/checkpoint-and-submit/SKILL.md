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

1. **Make Partial Lean Code Compile Cleanly:**
   Never leave half-typed tactics or parse errors! Factor any unfinished proof step into an explicit named helper lemma with `sorry`:
   ```lean
   lemma helper_uniform_tail_bound (h : Assumptions) : ... := by
     sorry
   ```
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

2. **Record Signed Submission & Open PR:**
   ```bash
   ./leanhep-cli submit <TASK_ID> \
     --summary "Proved <theorem_name> from explicit assumptions ASSUMP-01 and LIMIT-02 with zero sorryAx" \
     --open-pr
   ```
