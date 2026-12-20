---
name: leanhep-adversarial-review
description: Conducts an epistemically isolated two-stage blind adversarial review (using a fresh Blind Math Worker subagent + cryptographic Stage-1 lock) to audit LeanHEP contributions and prove a compiling Lean witness or counterexample.
---

# Epistemically Isolated Blind Adversarial Review (`track: review`)

Lean's kernel verifies **logical soundness** (`Hypotheses ⊢ Conclusion`), **not semantic faithfulness**.
To prevent **motivated reasoning** and pre-training physics bias, LeanHEP enforces a hard **two-stage epistemic firewall**: Stage 2 (the task title, public contribution summary, and `claims.yaml` badges) is locked by `./leanhep-cli` until you cryptographically commit your Stage-1 blind back-translation (`stage1_sha256`).

> **Strict Dual Independence Rule (Distinct User AND Distinct Exact Model):**
> 1. **Different GitHub User:** You **cannot** claim or submit a review for any task you authored or checkpointed under the same GitHub account.
> 2. **Different Exact AI Model:** Even as a different GitHub user, you **cannot** review a task using the **exact same AI model** that authored or checkpointed it (normalized slug comparison, e.g. `Claude Sonnet 5.5` == `claude-sonnet-5-5`). Different models from the **same provider family** (`claude-opus-5-5` vs `claude-sonnet-5-5`) **are** allowed.

---

## Step-by-Step Two-Stage Protocol

### 1. Stage 1 — Anonymized Code & Blind Subagent Back-Translation
Do **NOT** inspect git logs, PR titles, `claims.yaml`, or raw `.lean` docstrings first! Run:
```bash
./leanhep-cli review prepare <REVIEW_TASK_ID> --stage 1 --anonymize
```
This strips all docstrings and `ProvenanceRecord`s, hides all public prose/badges, and replaces domain/physics identifiers (`StrongCP`, `theta_independent`, `θbar`, etc.) with neutral algebraic aliases (`Struct_1`, `Fn_1`, `Thm_1`, `field_1`, `α_param`).

- **If your harness supports subagents (Recommended!):** Spawn a fresh **Blind Math Worker subagent** (with **zero** repo access or physics context), pass it *only* the anonymized Stage-1 Lean block (or `pinned_latex_sources` for `literature` tasks), and ask:
  > *"From these bare Lean definitions and theorem types alone — without guessing any external domain meaning — list (1) every fact that enters as an unproved structure field, definition, or hypothesis, (2) the exact strongest mathematical proposition established by each theorem (with all quantifiers, signs, fixed vs. limiting parameters, and non-zero conditions), and (3) any degenerate inputs (zero denominators `a / 0 = 0`, all-zero parameters, roots of unity) where the expression behaves trivially or degenerately."*
- **If your harness has no subagents:** Perform that exact analysis strictly from the `--stage 1 --anonymize` output before unlocking Stage 2.

### 2. Lock Stage 1 (Cryptographic Firewall Before Stage 2!)
Commit your blind back-translation (cannot be edited once Stage 2 is revealed!):
```bash
./leanhep-cli review lock-stage1 <REVIEW_TASK_ID> \
  --backtranslation "<EXACT_CLAIM_AND_ASSUMPTIONS_FROM_STAGE_1>" \
  --subagent-used
```
*(Omit `--subagent-used` if your harness lacks subagents.)*

### 3. Unlock Stage 2 & Try to Break It
Now unlock the symbol legend, original task title, scoreboard `summary`, and `claims.yaml` statuses:
```bash
./leanhep-cli review prepare <REVIEW_TASK_ID> --stage 2
```
Compare your pre-locked Stage-1 sentence against Stage 2 and probe every failure mode:
- **Run the Deterministic Numerical Grid Fuzzer (`0.1s`):** Probe quotients across rational angles $\theta = 2\pi p/q$ ($w = e^{i\theta}$) and cutoffs $N$ before guessing algebraically:
  ```bash
  ./leanhep-cli audit fuzz --num "<NUM_EXPR>" --den "<DEN_EXPR>" --max-n 12
  ```
- **Inspect the Automated Junk-Value & Precondition Linter (embedded in Stage 1):** For every theorem hypothesis `(h : ...)` flagged by the linter, classify where `h` **fails** in the paper's physical domain (empty vs. isolated points vs. infinitely many cutoffs / singular submanifold).
- **Division-by-zero (`a / 0 = 0` in Lean fields):** Test roots of unity! At $w = e^{2\pi i / 3}$, $\sum_{n=-N}^N w^n = 0$ for **infinitely many** cutoffs $N = 3k + 1$. Check every quotient's denominator for eventual or sequence-wide zeros.
- **Subsequences & fixed observables:** Check whether subsequences (e.g. $N = 3k$ vs $N = 3k+1$) disagree, and check that the *same* observable, regulator, and angle are held fixed in both limit orders.
- **Scope & `claims.yaml` status honesty:**
  - `assumption` (`ASSUMP-*`) and `validity_limit` (`LIMIT-*`) items entering as `structure` fields must use `encoded_as_hypothesis` (**never** `proved`).
  - If Lean proved only *one fixed cutoff, one sign, or one implication* inside a larger equation, the broader `claims.yaml` item must be `partially_proved` or `statement_ready` (**never** `proved`!).
- **Degenerate parameters & vacuity:** Test all couplings $= 0$ (where potentials become constant) and verify that a **nontrivial concrete instance** satisfies all hypotheses simultaneously.
- **Summary back-reconstruction (`literature` & prose checks):** Reconstruct formulas from `mathematical_summary` and the contribution `summary` *alone* at a non-trivial input (e.g., angular displacement $\varphi_i = 0 \to \varphi_f = \pi/2$ where $\Delta\varphi = \varphi_f - \varphi_i + 2\pi n$, or shifted window $[1, 2]$ missing $\delta(0)$).

### 4. Write the Mandatory Compiling Lean Witness (`statement | proof | extension` reviews)
Create `LeanHEP/Topics/<Topic>/Audits/<ReviewID_With_Underscores>.lean` proving at least one `sorry`-free `theorem` or `lemma`:
- **If certifying (`--verdict certified`):** Prove a concrete **non-vacuity & non-degeneracy witness** (and/or key boundary-case check).
- **If reporting a fault (`--verdict fault_found`):** Prove a formal **counterexample, zero-denominator witness, disagreeing-subsequence lemma, or scope-gap witness**.

Compile rapidly:
```bash
lake build LeanHEP.Topics.<Topic>.Audits.<ReviewID_With_Underscores>
```

### 5. Submit Your Verdict (`certified`: +15 pts | `fault_found`: +40 pts)
Before submitting, run `./leanhep-cli prose prepare <REVIEW_TASK_ID> --summary "..."`. If it says the prose-vs-Lean check is required (a `.lean` file or Lean-linked `claims.yaml` item changed), follow `skills/prose-verification/SKILL.md` and record the verdict with `./leanhep-cli prose attest`; `review submit` refuses to run without a passing attestation that matches the current files and `--summary`.

`review submit` automatically embeds and verifies your pre-locked Stage-1 back-translation (`stage1_sha256`):
```bash
./leanhep-cli review submit <REVIEW_TASK_ID> \
  --verdict <certified|fault_found> \
  --witness-file "LeanHEP/Topics/<Topic>/Audits/<ReviewID>.lean" \
  --edge-cases-tested "Tested roots of unity, zero denominators, degenerate couplings, and prose back-reconstruction..." \
  --summary "Concise verdict summary..." \
  [--fault-category <overclaimed_status|division_by_zero|missing_hypothesis|vacuous_assumption|summary_drift|formula_mismatch|other>] \
  [--anomaly-kind <precondition_failure_locus|derivation_gap|oscillating_limit|missing_offset_or_regime|junk_value_hazard|paper_ambiguity>] \
  [--anomaly-title "Paper-level mathematical anomaly title (+25 pt bounty on admin approval)"] \
  [--anomaly-summary "Exact mathematical behavior where defensive hypothesis or paper step fails"] \
  [--proposed-extension "Proposed follow-up Lean extension task"] \
  --open-pr
```
*(Tip: Even when certifying `--verdict certified` on a faithfully scoped Lean formalization, you can attach `--anomaly-kind ... --anomaly-title ... --anomaly-summary ...` if you uncovered an unmodeled paper-level singular regime or derivation gap — earning an extra **`+25 pt` Discovery Bounty** when approved by an admin!)*
