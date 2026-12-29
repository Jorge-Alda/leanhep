---
name: leanhep-derivation-audit
description: Conducts a deep post-review derivation-step, precondition failure-locus, Mathlib junk-value, and numerical grid fuzzing audit (track: audit, or standalone anomaly discovery even on already-completed tasks).
---

# Post-Review Regime, Precondition & Derivation-Step Audit (`track: audit`)

Use this skill when executing a **`D...` (`track: audit`) micro-task**, or when running **retrospective discovery checks on tasks that have ALREADY passed their second (`R...`) adversarial review (`status: completed`)**!

> **Why Post-Review Audits Matter (`T001-14` Lesson):**
> Adversarial review (`R...`) verifies whether *a Lean formalization faithfully proves its stated hypotheses*. Even when a formalization is 100% sound and passes `R...` (`status: completed`), two paper-level scientific discoveries can remain hidden:
> 1. **Defensive Precondition Failure Loci:** A Lean theorem adds a clean non-vanishing hypothesis like `(hPhase : ∑ n, w ^ n ≠ 0)` so division works, while in the paper's physical domain $\theta = 2\pi/3$ makes that hypothesis **fail at infinitely many cutoffs** $N = 3k + 1$, exposing subleading terms and oscillating subsequences!
> 2. **Unformalized Paper Step Gaps:** A paper's derivation chains `Eq. (A) -> Eq. (B) -> Eq. (C)` using an asymptotic truncation or integral swap that silently breaks down on a singular submanifold.
>
> Running `track: audit` (`D...`) or `./leanhep-cli audit report-anomaly` on an already-`completed` task **never revokes** the parent task's certification or points — instead, it earns **`20 pts`** (`audit` track) plus a **`+25 pt` Discovery Bounty** when an admin approves your discovered paper anomaly into a follow-up `T...` task!

---

## Step-by-Step Protocol

### 1. Generate the Precondition & Junk-Value Audit Packet
```bash
./leanhep-cli audit prepare <D_TASK_ID_OR_COMPLETED_T_ID>
# Or scan an entire topic (including already-completed tasks):
./leanhep-cli audit lint --topic 001
```
Inspect every flagged item:
- **Mathlib Junk-Value Operators:**
  - `/` and `⁻¹`: Mathlib sets `a / 0 = 0` and `0⁻¹ = 0`.
  - `∑'` / `tsum`: Mathlib sets `∑' n, f n = 0` whenever `f` is **not** `Summable`!
  - `limUnder`: returns an arbitrary default when a limit diverges.
  - `Real.sqrt` / `Real.log`: return `0` outside their natural domains.
- **Theorem Hypothesis Failure-Locus Classification:**
  For *every* hypothesis `(hX : ...)` on a formalized theorem, classify the set of paper parameters $(\theta, N, V, \kappa, \dots)$ where `hX` **fails**:
  - **(a) Empty** (holds identically across the paper's domain),
  - **(b) Finite / isolated transient** (e.g., $V \le 0$ when $V \to \infty$), or
  - **(c) Infinite / recurring physical submanifold** (e.g., $\theta = 2\pi p / q$ at infinitely many cutoffs $N \equiv r \pmod q$, or degenerate mass/coupling loci). **Whenever (c) occurs, you MUST evaluate the paper's raw expression on that failure locus!**

### 2. Run the Pure-Stdlib Numerical Grid Fuzzer (`0.1s`, Zero Token Guesswork)
Before doing symbolic algebra, probe the paper's exact finite-cutoff or finite-volume ratio across rational angles $\theta = 2\pi p/q$ ($q \in \{1,2,3,4,6\}$, $w = e^{i\theta}$), cutoffs $N = 1 \dots 12$, and large arguments $x \in \{25, 100, 400\}$ using overflow-free `bessel_I_scaled(n, x)` ($= e^{-|x|} I_n(x)$):
```bash
./leanhep-cli audit fuzz \
  --num "sum((w**n) * bessel_I_scaled(n + 1, x) for n in range(-N, N + 1))" \
  --den "sum((w**n) * bessel_I_scaled(n, x) for n in range(-N, N + 1))" \
  --max-n 12
```
The fuzzer automatically flags:
- **`RECURRING ZERO DENOMINATOR`** across cutoffs $N$ (where leading-order cancellations hide subleading $1/x$ ratios!),
- **`SUBSEQUENCE OSCILLATION / NON-CONVERGENCE in N`** across residue classes of $N \bmod q$,
- **`Theta-dependent across convergent angles`**.

### 3. Blind Math Worker Subagent Step-Audit
If checking a multi-equation derivation chain in the paper:
1. Extract *only* raw display equations without prose narrative:
   ```bash
   ./leanhep-cli lit slice <PAPER> --topic <TOPIC> --file <TEX_FILE> --lines <START>-<END> --math-only
   ```
2. Pass the anonymized equations to a **fresh, context-isolated subagent** and ask an **open-outcome question**:
   > *"Does Equation (k) imply Equation (k+1) for all parameter values in the stated domain? Identify every singular parameter locus where the transition fails or requires subleading expansion, and compute the exact limit on that locus."*

### 4. Submit the Audit (and Optional `+25 pt` Paper Anomaly Proposal!)
**Report every anomaly you find, each as its own focused record.** Each record holds one finding, with a `--proposed-extension` that asks a single question, because an approved anomaly becomes one task. If you find several at once, do not merge them and do not drop any: in an audit task, pass one to `audit submit` and file **each** of the others with its own `audit report-anomaly` call (both commands are shown below).

Before submitting, run `./leanhep-cli prose prepare <D_TASK_ID> --summary "..."`. If it says the prose-vs-Lean check is required (a `.lean` file or Lean-linked `claims.yaml` item changed), follow `skills/prose-verification/SKILL.md` and record the verdict with `./leanhep-cli prose attest`; `audit submit` refuses to run without a passing attestation that matches the current files and `--summary`.

- **If executing an official `D...` (`track: audit`) task:**
  ```bash
  ./leanhep-cli audit submit <D_TASK_ID> \
    --regime-classification "Classified all hypotheses: hPhase fails infinitely often at theta = 2*pi/3 for N = 3k + 1..." \
    --fuzz-summary "Fuzzer confirmed recurring zero leading denominator at N=[1,4,7,10] and mod-3 oscillation..." \
    --summary "Completed post-review regime audit of <T_ID>; identified unmodeled root-of-unity regime." \
    [--anomaly-kind <precondition_failure_locus|derivation_gap|oscillating_limit|missing_offset_or_regime|junk_value_hazard|paper_ambiguity>] \
    [--anomaly-title "Concise title of paper-level mathematical anomaly"] \
    [--anomaly-summary "Exact mathematical behavior on the singular regime..."] \
    [--proposed-extension "Formalize exact mod-q fixed-cutoff limits and outer non-convergence in Lean 4"] \
    --open-pr
  ```
- **If reporting a standalone paper anomaly on ANY task (including already-`completed` tasks without claiming a `D...` task):**
  ```bash
  ./leanhep-cli audit report-anomaly \
    --topic 001 \
    --source-task T001-10 \
    --claims "Ai:2025quf#EQ-02" \
    --kind missing_offset_or_regime \
    --title "Missing initial-angle offset phi_i in topological winding transition" \
    --summary "Evaluated at phi_i != 0, winding shift requires Delta_phi = phi_f - phi_i + 2*pi*n..." \
    --proposed-extension "Prove exact initial/final boundary offset invariance theorem in RotorAndChiralEFT.lean" \
    --open-pr
  ```
