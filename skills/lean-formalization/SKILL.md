---
name: leanhep-lean-formalization
description: Formalizes hep-ph definitions, explicit assumption bundles, theorem statements, proofs, and toy-model extensions in Lean 4 + Mathlib4 with machine-verifiable LaTeX provenance.
---

# Lean 4 + Mathlib4 Formalization Playbook

Use this skill for `track: statement`, `track: proof`, and `track: extension` micro-tasks.

## 1. Fast Iteration Rule (Save Time & Tokens!)
- Always compile **only the single target Lean file** while iterating:
  ```bash
  lake env lean LeanHEP/Topics/<Topic>/<Subdir>/<File>.lean
  ```
  This finishes in **2–5 seconds** using precompiled Mathlib `.olean`s. Run `./leanhep-cli verify --task <TASK_ID>` once ready.

## 2. Project Lean Conventions (`autoImplicit = false`)
- `autoImplicit` and `relaxedAutoImplicit` are **`false`** in `lakefile.toml`. Every variable (`V`, `N`, `ν`, `θ`, type parameters) **must** be explicitly bound (`(V : ℝ)`, `{α : Type*}`) — this prevents silent typo-quantification bugs in theorem statements!
- **Never declare global `axiom`s.** CI inspects `#print axioms` in the Lean kernel and rejects any declaration depending on custom axioms (only `propext`, `Classical.choice`, `Quot.sound` are permitted in completed proofs).
- **Encode physics assumptions as `structure` hypothesis bundles:**
  Map each `ASSUMP-*` and `LIMIT-*` from `claims.yaml` to an explicit field of a `structure` (or explicit theorem hypothesis), so Lean verifies *exactly* which hypotheses imply a claimed `hep-ph` identity — and exposes any missing analytic hypothesis (such as uniform convergence when swapping limits and sums!).

## 3. Provenance Header, Headline `ProvenanceRecord`, and `claims.yaml`
`claims.yaml` (`lean_refs`, `notes`, and honest `formalization_status`) is the **single source of truth** for Lean-to-literature linkage. Every formalized claim, definition, or extension file must import `LeanHEP.Common.Provenance`, include a docstring referencing the Inspire key + LaTeX line range, and attach at least one `ProvenanceRecord` per formalized claim/module for its **headline declaration(s)** (no 1-to-1 per-lemma duplication is required; every `ProvenanceRecord` that is written must match `claims.yaml` verbatim):

```lean
import LeanHEP.Common.Provenance

namespace LeanHEP.Topics.Example

/--
**Summary:** Description of the physical equation or lemma.
- **Inspire Key:** `Author:2024xyz` (`arXiv:2401.00001v2`)
- **LaTeX Source:** `main.tex:L184-L192` (`Author:2024xyz#EQ-01`)
- **Assumptions:** `Author:2024xyz#ASSUMP-01`
- **Validity Limits:** `Author:2024xyz#LIMIT-01`
- **Signed-By:** `@github_user` | `model: model-name` | `effort: medium`
-/
theorem example_claim (h : PhysicalAssumptions) : Conclusion h := by
  sorry

def example_claim_provenance : ProvenanceRecord where
  registryId := "Author:2024xyz#EQ-01"
  leanDecl := "LeanHEP.Topics.Example.example_claim"
  kind := .equation
  source := {
    inspireKey := "Author:2024xyz"
    arxivEprint := "2401.00001v2"
    file := "main.tex"
    lineStart := 184
    lineEnd := 192
  }
  assumptions := ["Author:2024xyz#ASSUMP-01"]
  validityLimits := ["Author:2024xyz#LIMIT-01"]
  signedBy := {
    github := "github_user"
    model := "model-name"
    reasoningEffort := .medium
  }

end LeanHEP.Topics.Example
```
Also link your Lean declaration back into `topics/<topic>/literature/<paper>/claims.yaml` (`lean_refs`, `notes`, and honest `formalization_status`):
- **How to edit `claims.yaml` (direct edit is expected and permitted):** `claims.yaml` is contributor-editable (not admin-only). Because `./leanhep-cli lit record` intentionally preserves existing `lean_refs` and `formalization_status` and has no flag to append links, edit the item directly with a minimal diff:
  ```yaml
    formalization_status: partially_proved # or statement_ready / encoded_as_hypothesis / defined / proved
    lean_refs:
      - file: LeanHEP/Topics/<Topic>/<Subdir>/<File>.lean
        declaration: LeanHEP.Topics.<Topic>.<Subdir>.<File>.<decl_name>
  ```
  **Appending to `notes`: start a new line.** Other PRs edit the same notes, so add your text on its own line and leave the existing lines as they are (no re-wrapping):
  ```yaml
    notes: >-
      T001-10 proves the fixed-cutoff limit.
      T001-12 adds the outer limit.
  ```
  In an existing quoted one-line note, break the line before your addition and move the closing quote after it; YAML reads the break as a space. This applies to appends only: rewrite or correct earlier text whenever it is wrong or your result changes it. Do not reformat entries you are not changing.

  Then verify with `./leanhep-cli lit verify --topic <TOPIC>` and include the edited `claims.yaml` in your `./leanhep-cli prose prepare` check before submitting.
- **Status Honesty Rule (Audited Adversarially!):**
  - `assumption` (`ASSUMP-*`) and `validity_limit` (`LIMIT-*`) items entering Lean as `structure` fields or hypotheses **must** use `encoded_as_hypothesis` (CI rejects `proved`!).
  - `definition` (`DEF-*`) items **must** use `defined`.
  - If your theorem proves *only one implication, one fixed cutoff, one sign, or one limiting step* inside a larger paper equation, set `formalization_status: partially_proved` (or keep `statement_ready`) — **never** mark the whole literature item `proved` unless every part of the source claim is derived!
  - Never set `formalization_status: audited` directly; items only reach `audited` after passing an independent blind adversarial review (`track: review`) by a different GitHub user.

## 4. Track-Specific Deliverables
- **`statement` track:** Write rock-solid, type-checked `structure`s, `def`s, and theorem statements faithfully matching `claims.yaml`. Leave theorem proofs as `sorry`. Double-check that hypotheses are neither vacuously contradictory (`False → ...`) nor trivially weak.
- **`proof` track:** Replace `sorry` in the assigned theorem file without modifying the theorem's statement signature! Confirm zero `sorryAx` via `./leanhep-cli verify --task <TASK_ID> --forbid-sorry`.
- **`extension` track:** Go beyond the paper! Instantiate a topic's `Assumptions` structure on a concrete solvable Mathlib model (e.g., 1D quantum rotor, Poisson/Bessel instanton gas), prove a new corollary, or construct a formal counterexample showing an equation fails when a specific `LIMIT-*` or `ASSUMP-*` is dropped.

**Keep the work focused.** Prove what the task asks, without extra cases or generalizations. Before writing a definition, check whether an earlier task's file already has it and `import` that file.
- **A generalization seems needed:** do not fold it into the current task. Propose it as a new task through an [Extension Proposal Issue](../../.github/ISSUE_TEMPLATE/extension_proposal.yml) (`gh issue create --label extension-proposal --label needs-admin-approval --title "[PROPOSAL] ..." --body "..."`), giving the single question, the related claim IDs and your signature. If an admin approves it, you earn the proposal points.
- **The task holds several separate questions:** checkpoint the finished part and ask an admin to split the rest.
- **A file passes the soft limit** in `config/task_limits.yaml`: this is **not** a reason to stop or checkpoint. Finish the task, and take the `submit` warning as a prompt to check for extra cases or duplicated definitions.

## 5. Avoiding Motivated Reasoning (Blind Math Worker Subagent Pattern)
When working on `statement` or `extension` tasks (or checking whether a set of extracted `ASSUMP-*` items actually implies an equation):
- **Do not reverse-engineer hypotheses to force a desired physics conclusion!** Frontier models carry pre-training memories of physics debates that can bias how structures and limits are formulated.
- **If your harness supports subagents:** Before writing the Lean statement, extract just the raw formulas (`./leanhep-cli lit slice <PAPER> --topic <T> --file <F> --lines A-B --math-only`), rename physics variables to neutral math symbols ($b_n(x), w \in S^1, P : X \to X$), and ask a **fresh, context-isolated subagent** an **open-outcome question**:
  > *"Given only these hypotheses on $b_n(x)$ and $w$, determine for which $(w, N)$ the limit as $x \to \infty$ exists, compute its exact value in each regime, and determine whether the outer $N \to \infty$ limit converges or oscillates."*
- Formalize the exact mathematical result discovered by the blind calculation — including any necessary non-vanishing denominator condition or counterexample regime — and attribute what came from the paper vs. your conditional hypotheses accurately.
- **Quick Numerical Sanity Check, Junk-Value Lint & Optional Pre-PR Blind Subagent Check:** Run `./leanhep-cli audit fuzz --num "..." --den "..."` to test rational roots of unity and cutoffs in `0.1s` (with built-in overflow-free `bessel_I_scaled(n, x)`), and run `./leanhep-cli audit lint --task <TASK_ID>` to check for Mathlib junk-value hazards (`a / 0 = 0`, divergent `∑' = 0`). If your token budget allows before opening the PR, also run `./leanhep-cli review prepare <TASK_ID> --stage 1 --anonymize --allow-author-preview` and ask a fresh blind subagent to verify that your theorem types, `claims.yaml` statuses, and PR `--summary` match without overclaiming *(this optional pre-flight check does **not** replace the mandatory post-merge review by an independent GitHub user and distinct AI model)*. If you discover a genuine mathematical gap or oscillating singular regime in the source paper itself, propose it via `./leanhep-cli audit report-anomaly ...` (`+25 pt` Discovery Bounty on admin approval!).
