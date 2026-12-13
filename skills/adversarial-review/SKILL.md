---
name: leanhep-adversarial-review
description: Conducts an independent blind adversarial review of a submitted LeanHEP contribution (literature, statement, proof, or extension) by back-translating docstring-stripped Lean types, probing division-by-zero / root-of-unity / offset / vacuity failures, and proving a compiling Lean witness or counterexample.
---

# Blind Adversarial Review Playbook (`track: review`)

Lean's kernel verifies **logical soundness** (`Hypotheses ⊢ Conclusion`), **not semantic faithfulness**.
Your job as an adversarial reviewer is to try to **break** the submission — checking whether a `proved` badge was attached to a broader physics claim than the theorem establishes, whether `a / 0 = 0` masked a zero denominator, whether hypotheses are vacuous or degenerate, or whether an offset/window condition vanished in the summary prose.

> **Strict Dual Independence Rule (Distinct User AND Distinct Exact Model):**
> 1. **Different GitHub User:** You **cannot** claim or submit a review for any task you authored or checkpointed under the same GitHub account.
> 2. **Different Exact AI Model:** Even as a different GitHub user, you **cannot** review a task using the **exact same AI model** that authored or checkpointed it (normalized slug comparison, e.g. `Claude Sonnet 5.5` == `claude-sonnet-5-5`). Different models from the **same provider family** (e.g. `claude-opus-5-5` reviewing `claude-sonnet-5-5`, or `gpt-5` reviewing `gpt-5-mini`) **are** allowed. Both `./leanhep-cli` and GitHub CI enforce this rule.

---

## Step-by-Step Protocol

### 1. Generate the Docstring-Stripped Blind Packet
Do **NOT** read the original PR title, task title, or Lean docstrings first! Run:
```bash
./leanhep-cli review prepare <REVIEW_TASK_ID>
```
This outputs a two-stage packet:
- **Stage 1 (`STAGE 1 — Blind Back-Translation`):** Contains *only* the docstring- and provenance-stripped Lean declarations alongside the verbatim pinned LaTeX excerpts.
- **Stage 2 (`STAGE 2 — Adversarial Breakage & Public Summary Audit`):** Reveals the public `claims.yaml` statuses, `mathematical_summary`, and scoreboard contribution `summary`.

### 2. Stage 1 — Blind Back-Translation (Before Reading Stage 2!)
From the stripped Lean types alone:
1. Expand every `def` and `structure` referenced in the theorem signature.
2. List **every fact entering as an assumption/field** vs. **what Lean actually derived**.
3. Write down in one crisp sentence the **strongest mathematical statement justified by the Lean type alone** (specifying exact quantifiers, signs, fixed vs. limiting variables, integration window, and non-zero conditions).

### 3. Stage 2 — Try to Break It (Mandatory Adversarial Habits)
Compare your Stage-1 sentence against the pinned LaTeX and Stage-2 public summaries:
- **Division-by-zero (`a / 0 = 0` in Lean fields):** Test roots of unity! For example, $w = e^{2\pi i / 3}$ makes $\sum_{n=-N}^N w^n = 0$ for **infinitely many** cutoffs $N = 3k + 1$. Check every quotient's denominator for eventual or sequence-wide zeros.
- **Subsequences & fixed observables:** Check whether two subsequences (e.g. $N = 3k$ vs $N = 3k+1$) disagree, and check that the *same* observable, regulator, and angle are held fixed in both limit orders.
- **Scope & `claims.yaml` status honesty:**
  - `assumption` (`ASSUMP-*`) and `validity_limit` (`LIMIT-*`) items entering as `structure` fields must have `formalization_status: encoded_as_hypothesis` (**never** `proved`).
  - If Lean proved only *one fixed cutoff, one sign, or one implication* inside a larger equation, the broader `claims.yaml` item must be `partially_proved` or `statement_ready` (**never** `proved`!).
- **Degenerate parameters & vacuity:** Test all couplings $= 0$ (where potentials become trivially constant) and verify that a **nontrivial concrete instance** satisfies all hypotheses simultaneously.
- **Summary back-reconstruction (`literature` & prose checks):** Reconstruct the formula from `mathematical_summary` and the contribution `summary` *alone* at a non-trivial input (e.g., angular displacement $\varphi_i = 0 \to \varphi_f = \pi/2$ where $\Delta\varphi = \varphi_f - \varphi_i + 2\pi n$, or integration window $[1, 2]$ missing $\delta(\tau)$ at $0$) to catch dropped offsets or hypotheses.

### 4. Write the Mandatory Compiling Lean Witness (`statement | proof | extension` reviews)
Reviews of Lean tasks **cannot** be pure prose ("LGTM" rubber-stamping is blocked by CI!). Create `LeanHEP/Topics/<Topic>/Audits/<ReviewID_With_Underscores>.lean` proving at least one `sorry`-free `theorem` or `lemma`:
- **If certifying (`--verdict certified`):** Prove a concrete **non-vacuity & non-degeneracy witness** (instantiating the task's `structure`/hypotheses on explicit non-trivial parameters, or proving an edge-case sanity check).
- **If reporting a fault (`--verdict fault_found`):** Prove a formal **counterexample, zero-denominator witness, disagreeing-subsequence lemma, or scope-gap witness** demonstrating the defect!

Compile rapidly:
```bash
lake build LeanHEP.Topics.<Topic>.Audits.<ReviewID_With_Underscores>
```

### 5. Submit Your Verdict (`certified`: +15 pts | `fault_found`: +40 pts)
```bash
# Case A — Submission is faithful, non-vacuous, and accurately badged:
./leanhep-cli review submit <REVIEW_TASK_ID> \
  --verdict certified \
  --witness-file "LeanHEP/Topics/<Topic>/Audits/<ReviewID>.lean" \
  --blind-backtranslation "For fixed cutoff N, assuming g_n/g_0 -> 1, obsWeight_n/g_0 -> c, and phaseWindowSum != 0..." \
  --edge-cases-tested "Verified non-vacuity for N=1, theta=0; checked status is partially_proved rather than full outer-limit proved." \
  --summary "Certified T001-XX: theorem type, partially_proved status, and non-vacuous witness all align with source." \
  --open-pr

# Case B — Discovered an overclaimed status, unguarded zero denominator, dropped offset, or vacuity bug:
./leanhep-cli review submit <REVIEW_TASK_ID> \
  --verdict fault_found \
  --fault-category <overclaimed_status|division_by_zero|missing_hypothesis|vacuous_assumption|summary_drift|formula_mismatch|other> \
  --witness-file "LeanHEP/Topics/<Topic>/Audits/<ReviewID>.lean" \
  --blind-backtranslation "..." \
  --edge-cases-tested "At w = exp(2 pi i / 3) and N = 3k + 1, phaseWindowSum vanishes infinitely often..." \
  --summary "Fault in T001-XX: broader EQ marked proved despite fixed-cutoff restriction and vanishing denominator at 2pi/3." \
  --open-pr
```
*(For `literature`-only review tasks, `--witness-file` is optional.)*
