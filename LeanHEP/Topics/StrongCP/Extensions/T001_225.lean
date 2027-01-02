/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_165

/-!
# Two-Dimensional Abelian Open Window With and Without an Integer Boundary Variable

Extends the two-dimensional open Gaussian plaquette integral of `T001_165` by coupling the total
real flux `F(x) = ∑ p : Fin P, x p` to an integer boundary variable `n : ℤ` with Gaussian coupling
`μ > 0` and phase `exp(i t n)`:
`w_P(x, n; β, μ, t) = exp(-(β / 2) ∑ x_p² - (μ / 2) (F(x) - 2 π n)² + i t n)`.

For any finite window `W : ℕ` with real couplings `c : Fin W → ℝ` (padded by `0` onto `Fin P`
when `W ≤ P`, specializing at `W = 1` to the single-plaquette observable `exp(i c₀ x₀)`), writing
`S₁ = cSumR c = ∑ j, c j` and `S₂ = cSqSumR c = ∑ j, (c j)²`, this file proves:

1. **Exact finite-`P` fixed-`n` integral and summed dual representation (`W ≤ P, β > 0, μ > 0`):**
   - `fixedSectorInt_eq`: exact evaluation via Hubbard–Stratonovich Fourier transform, Fubini, and
     Gaussian integration,
     `Z_P(n; c) = (2 π / β)^(P / 2) * √(β / (β + P μ)) * exp(-2 π² β μ n² / (β + P μ) - S₂ / (2 β) + μ S₁² / (2 β (β + P μ)) + i 2 π μ S₁ n / (β + P μ))`,
     with `Z_P(n; 0) ≠ 0` (`fixedSectorInt_zero_eq`, `fixedSectorInt_zero_ne_zero`).
   - `fixedSectorExp_eq`: normalized fixed-`n` expectation
     `E_P^{fixed}(n; c) = exp(-S₂ / (2 β) + μ S₁² / (2 β (β + P μ)) + i 2 π μ S₁ n / (β + P μ))`.
   - `summable_boundarySector` & `boundaryWindowInt_eq_dual`: Poisson summation (`Complex.tsum_exp_neg_quadratic`)
     yields the strictly positive dual representation
     `Z_P(t, μ; c) = (2 π / β)^(P / 2) / √(2 π μ) * exp(-S₂ / (2 β)) * ∑' k : ℤ, exp(-γ_P (k - t / (2 π))² + (S₁ / β) (k - t / (2 π)))`
     where `γ_P = 1 / (2 μ) + P / (2 β) > 0`, with strictly positive real dual partition sum
     (`dualPartition_pos`) and non-vanishing denominator `Z_P(t, μ; 0) ≠ 0` for all `W ≤ P, β > 0, μ > 0, t : ℝ`
     (`boundaryWindowInt_zero_ne_zero`).
   - `boundaryWindowExp_periodic`: exact `2 π`-periodicity in `t` for every finite `P : ℕ`.

2. **Part (1) — Large-volume limit `P → ∞` after summing over `n`, `μ`-dependence, and comparison with `T001_165` (`β > 0`):**
   - `tendsto_boundaryWindowExp_atTop`: for every `W : ℕ, β > 0, μ > 0, t : ℝ, c : Fin W → ℝ`,
     `boundaryWindowExp W P β μ t c → boundaryWindowLimit β t c` as `P → ∞`, completely
     independent of `μ > 0`, where:
     - for `t = 2 π k + t̃` with `k : ℤ` and `t̃ ∈ (-π, π)`:
       `boundaryWindowLimit β t c = exp(-S₂ / (2 β) - S₁ t̃ / (2 π β))` (`boundaryWindowLimit_of_mem_Ioo`);
     - for `t = (2 m + 1) π` (`m : ℤ`):
       `boundaryWindowLimit β t c = exp(-S₂ / (2 β)) * cosh(S₁ / (2 β))` (`boundaryWindowLimit_of_odd_pi`).
   - `boundaryWindowLimit_jump_at_odd_pi`: whenever `β > 0` and `S₁ ≠ 0`, `boundaryWindowLimit β · c`
     has distinct left/right limits `exp(-S₂ / (2 β) ∓ S₁ / (2 β))` (right-minus-left jump
     `2 exp(-S₂ / (2 β)) sinh(S₁ / (2 β))`) at every `t = (2 m + 1) π`, takes their exact midpoint
     there, and is not continuous at `(2 m + 1) π`; when `S₁ = 0`,
     `boundaryWindowExp W P β μ t c = exp(-S₂ / (2 β))` identically for all `P ≥ W, β > 0, μ > 0`
     (`boundaryWindowExp_of_cSumR_eq_zero`).
   - `μ`-limits and boundary failure (`β > 0`):
     - `tendsto_boundaryWindowExp_mu_zero`: taking `μ → 0⁺` at any fixed `P ≥ W` (`β > 0`) after
       summing over `n` converges to the same limit `boundaryWindowLimit β t c` (since `γ_P → +∞`).
     - `not_summable_boundarySector_mu_zero`: setting `μ = 0` *before* summing over `n` yields a
       divergent series (`¬ Summable`) for every `W ≤ P, β > 0, t : ℝ`, and `c`.
     - `tendsto_boundaryWindowExp_mu_top`: taking `μ → ∞` at fixed `W ≥ 1, P2 ≥ 1, β > 0` (`P = W + P2`)
       recovers `T001_165.EWindowFull W P2 β t (T001_165.expObs (fun j => I * c j))` (the periodic
       hard-constraint Villain expectation).
   - Comparison with `T001_165`'s open integral (`openFullExpA`, phase `exp(i t F / (2 π))`, no `n`, `β > 0`):
     - `openFullExpA_eq_realWeight`: for `β > 0`, `T001_165.openFullExpA W P2 β t (expObs (fun j => I * c j)) = exp(-S₂ / (2 β) - S₁ t / (2 π β))`
       (independent of `P2 : ℕ`).
     - `openFullExpA_shift_two_pi` & `openFullExpA_not_periodic_of_cSumR_ne_zero`: for `β > 0`,
       shifting `t ↦ t + 2 π` multiplies `T001_165`'s open expectation by `exp(-S₁ / β)`, breaking
       `2 π`-periodicity whenever `S₁ ≠ 0`.
     - `modelA_limit_eq_openFullExpA_iff` & `modelA_limit_eq_openFullExpA_of_cSumR_eq_zero`: for
       `β > 0`, when `S₁ ≠ 0`, `boundaryWindowLimit β t c` agrees with
       `T001_165.openFullExpA W P2 β t (expObs (fun j => I * c j))` **if and only if** `t ∈ (-π, π)`
       (strictly disagreeing everywhere outside `(-π, π)`, including every odd multiple of `π`);
       when `S₁ = 0`, the two agree for all `t : ℝ`.

3. **Part (2) — Large-volume limit `P → ∞` at fixed `n` and linear scaling `n_P / P → q` (`β > 0, μ > 0`):**
   - `tendsto_fixedSectorExp_atTop`: for every fixed `n : ℤ, β > 0, μ > 0`,
     `fixedSectorExp W P β μ n c → exp(-S₂ / (2 β))` as `P → ∞` (independent of `n` and `μ`),
     strictly disagreeing with `boundaryWindowLimit β t c` for every `t ∉ 2 π ℤ` whenever `S₁ ≠ 0`
     (`fixedSectorLimit_ne_boundaryWindowLimit`).
   - `fixedSectorExp_phase_cancel`: multiplying the sector weight by `exp(i t n)` at fixed `n`
     cancels identically in the normalized expectation.
   - `tendsto_fixedSectorPartition_ratio_one`: for `β > 0, μ > 0`, `Z_P(n; 0) / Z_P(0; 0) → 1` as
     `P → ∞` at fixed `n`.
   - `tendsto_fixedSectorExp_scaled` & `scaledFixedSectorLimit_ne_boundaryWindowLimit`: for
     `β > 0, μ > 0`, along any real scaling sequence `n : ℕ → ℤ` with `(n P : ℝ) / P → q ∈ ℝ`,
     `fixedSectorExp W P β μ (n P) c → exp(-S₂ / (2 β) + i 2 π S₁ q)`, which has modulus
     `exp(-S₂ / (2 β))` and therefore disagrees with `boundaryWindowLimit β t c` for every
     `t ∉ 2 π ℤ` and every `q : ℝ` whenever `S₁ ≠ 0`.
   - Single-plaquette specialization (`singlePlaquetteCoupling`, `W = 1`, `β > 0, μ > 0`, `singlePlaquette_summary`).

## Literature Bearing and What Is Special to Two Dimensions

- **Bearing on `Kobakhidze:2026ymc` (`arXiv:2604.02698v1`):**
  - `Kobakhidze:2026ymc#CLAIM-03` (`strongCP.tex:L253-L255`) and `#CLAIM-05` (`L324-L328`): in
    this 2D Abelian Gaussian toy model, introducing the integer boundary variable `n`
    (`β > 0, μ > 0, W ≤ P` at finite `P`) and summing over `n` with phase `exp(i t n)` restores
    exact `2 π`-periodicity in `t` already at every finite `P ≥ W` and in the `P → ∞` limit (unlike
    `T001_165`'s open Gaussian integral without `n`), with a jump discontinuity at every
    `t ∈ π + 2 π ℤ` when `S₁ ≠ 0` and a limit independent of `μ > 0`.
  - `Kobakhidze:2026ymc#CLAIM-06` (`strongCP.tex:L332-L332`, `#LIMIT-02`): for `β > 0, μ > 0`,
    taking `P → ∞` at fixed `n` before summing collapses `E_P^{fixed}(n; c)` to `exp(-S₂ / (2 β))`
    and `Z_P(n; 0) / Z_P(0; 0)` to `1`, eliminating `n`- and `t`-dependence in this 2D model rather
    than preserving nontrivial sector weights.
- **Bearing on `Bhattacharya:2025qsk` (`arXiv:2512.10127v1`):**
  - `Bhattacharya:2025qsk#CLAIM-13` (`main.tex:L55-L55`, `#ASSUMP-04`, `#ASSUMP-05`, `#LIMIT-01`):
    in the 2D non-compact Gaussian open model without `n` (`T001_165`, `β > 0`), `2 π`-periodicity
    of `expObs (imagCoupling c)` fails at every `P2` whenever `S₁ ≠ 0` because there is no
    distance-to-boundary exponential screening; coupling to the integer boundary variable `n`
    (`β > 0, μ > 0`) restores `2 π`-periodicity at every `P ≥ W` and in the `P → ∞` limit
    (agreeing with `T001_165.openFullExpA` iff `t ∈ (-π, π)` when `S₁ ≠ 0`), and at fixed
    `W ≥ 1, P2 ≥ 1` (`P = W + P2`) converges as `μ → ∞` to `T001_165.EWindowFull` (whose `P2 → ∞`
    limit on `(-π, π]` was proved in `T001_165`).
  - `Bhattacharya:2025qsk#CLAIM-25` (`L63-L63`), `#CLAIM-30` (`L65-L65`), `#CLAIM-31` (`L65-L65`):
    at fixed `n`, `exp(i t n)` cancels at finite `P`, and for `β > 0, μ > 0`, `P → ∞` yields solely
    the `t = 0` value `exp(-S₂ / (2 β))`, missing the `t`-dependence of the summed theory for all
    `t ∉ 2 π ℤ` when `S₁ ≠ 0`.
  - `Bhattacharya:2025qsk#CLAIM-33` (`L65-L65`): for `β > 0, μ > 0`, even under linear real scaling
    `n_P / P → q ∈ ℝ`, the fixed-`n` limit acquires only a pure phase `exp(i 2 π S₁ q)` of unit
    modulus relative to `exp(-S₂ / (2 β))`, so no real `q` reproduces the summed real-`t`
    expectation for `t ∉ 2 π ℤ` when `S₁ ≠ 0`.
- **What is special to two dimensions (and separation from continuum 4D QCD):**
  In 2D Abelian lattice gauge theory, plaquette variables `x_p ∈ ℝ` are independent with no Bianchi
  identity, no spatial geometry or distance-to-boundary separation, and no mass-gap screening of
  electric flux; every plaquette couples identically to `F(x) = ∑ x_p`. Consequently, for `β > 0`,
  without `n` the exterior cancels identically at all `P2`, and with `n` (`W ≤ P, β > 0, μ > 0`)
  the normalized expectation depends on `(P, μ)` solely through `γ_P = 1 / (2 μ) + P / (2 β)`,
  making the `P → ∞` limit independent of `μ > 0` and even equal to the finite-`P` (`P ≥ W`) limit
  `μ → 0⁺`. These results are specific to this 2D Abelian Gaussian model and make no theorem-level
  claim about four-dimensional continuum non-Abelian QCD.

Signed-By: `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_225

noncomputable section

open Complex Real MeasureTheory Filter Topology Set Finset
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165

/-! ## Section 1: Core Definitions -/

/-- Pad a `W`-plaquette real window coupling `c : Fin W → ℝ` by `0` onto `Fin P`. -/
def padCoupling (W P : ℕ) (c : Fin W → ℝ) (p : Fin P) : ℝ :=
  if h : p.val < W then c ⟨p.val, h⟩ else 0

/-- Linear coupling sum `S₁(c) = ∑ j : Fin W, c j`. -/
def cSumR {W : ℕ} (c : Fin W → ℝ) : ℝ :=
  ∑ j : Fin W, c j

/-- Quadratic coupling sum `S₂(c) = ∑ j : Fin W, (c j)²`. -/
def cSqSumR {W : ℕ} (c : Fin W → ℝ) : ℝ :=
  ∑ j : Fin W, (c j) ^ 2

/-- Single-plaquette window coupling `c₀` on a `W = 1` window. -/
def singlePlaquetteCoupling (c0 : ℝ) : Fin 1 → ℝ :=
  fun _ => c0

/-- Complex coupling vector `p ↦ i * c p` on `Fin W` matching `T001_165.expObs`. -/
def imagCoupling {W : ℕ} (c : Fin W → ℝ) : Fin W → ℂ :=
  fun j => Complex.I * (c j : ℂ)

/-- Total plaquette flux `F(x) = ∑ p : Fin P, x p`. -/
def totalFlux {P : ℕ} (x : Fin P → ℝ) : ℝ :=
  ∑ p : Fin P, x p

/-- Exponential window observable `exp(i ∑_{p : Fin P} padCoupling W P c p * x_p)`. -/
def windowExpObs (W P : ℕ) (c : Fin W → ℝ) (x : Fin P → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ) * (x p : ℂ))

/-- Fixed-`n` `P`-plaquette integral with Gaussian bulk weight `exp(-(β/2) ∑ x_p²)` and integer
boundary coupling `exp(-(μ/2) (F(x) - 2 π n)²)`. -/
def fixedSectorInt (W P : ℕ) (β μ : ℝ) (n : ℤ) (c : Fin W → ℝ) : ℂ :=
  ∫ x : Fin P → ℝ,
    windowExpObs W P c x *
      ((Real.exp (-(β / 2) * (∑ p : Fin P, (x p) ^ 2) -
        (μ / 2) * (totalFlux x - 2 * Real.pi * (n : ℝ)) ^ 2) : ℝ) : ℂ)

/-- Normalized fixed-`n` expectation `Z_P(n; c) / Z_P(n; 0)`. -/
def fixedSectorExp (W P : ℕ) (β μ : ℝ) (n : ℤ) (c : Fin W → ℝ) : ℂ :=
  fixedSectorInt W P β μ n c / fixedSectorInt W P β μ n (fun _ => 0)

/-- Summed partition-like integral over the integer boundary variable `n : ℤ` with phase
`exp(i t n)`. -/
def boundaryWindowInt (W P : ℕ) (β μ t : ℝ) (c : Fin W → ℝ) : ℂ :=
  ∑' n : ℤ, Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * fixedSectorInt W P β μ n c

/-- Normalized window expectation after summing over the integer boundary variable `n : ℤ`. -/
def boundaryWindowExp (W P : ℕ) (β μ t : ℝ) (c : Fin W → ℝ) : ℂ :=
  boundaryWindowInt W P β μ t c / boundaryWindowInt W P β μ t (fun _ => 0)

/-- Combined dual-mode quadratic stiffness `γ_P(β, μ) = 1 / (2 μ) + P / (2 β)`. -/
def dualGamma (P : ℕ) (β μ : ℝ) : ℝ :=
  1 / (2 * μ) + (P : ℝ) / (2 * β)

/-- Integer index `k₀(t) = ⌊t / (2 π) + 1 / 2⌋` shifting `t` into `[-π, π)`. -/
def halfPeriodIdx (t : ℝ) : ℤ :=
  ⌊t / (2 * Real.pi) + 1 / 2⌋

/-- Canonical angle `t - 2 π k₀(t) ∈ [-π, π)` periodic modulo `2 π`. -/
def reducedAngle (t : ℝ) : ℝ :=
  t - 2 * Real.pi * (halfPeriodIdx t : ℝ)

/-- Large-volume (`P → ∞`) and small-coupling (`μ → 0⁺`) limit of `boundaryWindowExp`:
`exp(-S₂/(2β) - S₁ t̃/(2πβ))` on `t̃ = reducedAngle t ∈ (-π, π)` and
`exp(-S₂/(2β)) * cosh(S₁/(2β))` at every odd multiple of `π` (`reducedAngle t = -π`). -/
def boundaryWindowLimit {W : ℕ} (β t : ℝ) (c : Fin W → ℝ) : ℂ :=
  if reducedAngle t = -Real.pi then
    ((Real.exp (-cSqSumR c / (2 * β)) * Real.cosh (cSumR c / (2 * β)) : ℝ) : ℂ)
  else
    ((Real.exp (-cSqSumR c / (2 * β) - cSumR c * reducedAngle t / (2 * Real.pi * β)) : ℝ) : ℂ)

/-! ## Section 2: Coupling Sum & Reduced-Angle Lemmas -/

lemma sum_padCoupling {W P : ℕ} (hWP : W ≤ P) (c : Fin W → ℝ) :
    (∑ p : Fin P, padCoupling W P c p) = cSumR c := by
  unfold padCoupling cSumR
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.val, lt_of_lt_of_le j.isLt hWP⟩) ?_ ?_ ?_ ?_
  · intro j _ _; simp
  · intro j1 _ _ j2 _ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro p _ hp
    by_cases h : p.val < W
    · exact ⟨⟨p.val, h⟩, Finset.mem_univ _, by simpa [h] using hp, Fin.ext rfl⟩
    · exact absurd (by simp [h]) hp
  · intro j _ _; simp [j.isLt]

lemma sum_padCoupling_sq {W P : ℕ} (hWP : W ≤ P) (c : Fin W → ℝ) :
    (∑ p : Fin P, (padCoupling W P c p) ^ 2) = cSqSumR c := by
  unfold padCoupling cSqSumR
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ => ⟨j.val, lt_of_lt_of_le j.isLt hWP⟩) ?_ ?_ ?_ ?_
  · intro j _ _; simp
  · intro j1 _ _ j2 _ _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro p _ hp
    by_cases h : p.val < W
    · exact ⟨⟨p.val, h⟩, Finset.mem_univ _, by simpa [h] using hp, Fin.ext rfl⟩
    · exact absurd (by simp [h]) hp
  · intro j _ _; simp [j.isLt]

lemma cSumR_zero (W : ℕ) : cSumR (fun _ : Fin W => (0 : ℝ)) = 0 := by
  unfold cSumR; simp

lemma cSqSumR_zero (W : ℕ) : cSqSumR (fun _ : Fin W => (0 : ℝ)) = 0 := by
  unfold cSqSumR; simp

lemma cSumR_single (c0 : ℝ) : cSumR (singlePlaquetteCoupling c0) = c0 := by
  unfold cSumR singlePlaquetteCoupling; simp

lemma cSqSumR_single (c0 : ℝ) : cSqSumR (singlePlaquetteCoupling c0) = c0 ^ 2 := by
  unfold cSqSumR singlePlaquetteCoupling; simp

lemma cSum_imagCoupling {W : ℕ} (c : Fin W → ℝ) :
    cSum (imagCoupling c) = Complex.I * (cSumR c : ℂ) := by
  unfold cSum cSumR imagCoupling
  rw [← Finset.mul_sum, Complex.ofReal_sum]

lemma cSqSum_imagCoupling {W : ℕ} (c : Fin W → ℝ) :
    cSqSum (imagCoupling c) = -((cSqSumR c : ℂ)) := by
  unfold cSqSum cSqSumR imagCoupling
  have hterm : ∀ j : Fin W, (Complex.I * (c j : ℂ)) ^ 2 = -((c j : ℂ) ^ 2) := by
    intro j; rw [mul_pow, Complex.I_sq]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, Complex.ofReal_sum, Complex.ofReal_pow]

lemma dualGamma_pos (P : ℕ) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) :
    0 < dualGamma P β μ := by
  unfold dualGamma
  have h1 : 0 < 1 / (2 * μ) := by positivity
  have h2 : 0 ≤ (P : ℝ) / (2 * β) := by positivity
  linarith

lemma dualGamma_eq_frac (P : ℕ) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) :
    dualGamma P β μ = (β + (P : ℝ) * μ) / (2 * β * μ) := by
  unfold dualGamma
  field_simp [hβ.ne', hμ.ne']

lemma reducedAngle_mem_Ico (t : ℝ) :
    -Real.pi ≤ reducedAngle t ∧ reducedAngle t < Real.pi := by
  unfold reducedAngle halfPeriodIdx
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hle : ((⌊t / (2 * Real.pi) + 1 / 2⌋ : ℤ) : ℝ) ≤ t / (2 * Real.pi) + 1 / 2 :=
    Int.floor_le _
  have hlt : t / (2 * Real.pi) + 1 / 2 < ((⌊t / (2 * Real.pi) + 1 / 2⌋ : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hmul1 := mul_le_mul_of_nonneg_left hle h2pi.le
  have hmul2 := mul_lt_mul_of_pos_left hlt h2pi
  have hdiv : 2 * Real.pi * (t / (2 * Real.pi) + 1 / 2) = t + Real.pi := by
    field_simp [Real.pi_ne_zero]
  rw [hdiv] at hmul1 hmul2
  constructor <;> linarith

lemma halfPeriodIdx_add_two_pi (t : ℝ) :
    halfPeriodIdx (t + 2 * Real.pi) = halfPeriodIdx t + 1 := by
  unfold halfPeriodIdx
  have h : (t + 2 * Real.pi) / (2 * Real.pi) + 1 / 2 = (t / (2 * Real.pi) + 1 / 2) + 1 := by
    field_simp [Real.pi_ne_zero]; ring
  rw [h, Int.floor_add_one]

lemma reducedAngle_add_two_pi (t : ℝ) :
    reducedAngle (t + 2 * Real.pi) = reducedAngle t := by
  unfold reducedAngle
  rw [halfPeriodIdx_add_two_pi]
  push_cast; ring

lemma halfPeriodIdx_eq_of_mem_Ico {t : ℝ} {k : ℤ}
    (hlo : -Real.pi ≤ t - 2 * Real.pi * (k : ℝ))
    (hhi : t - 2 * Real.pi * (k : ℝ) < Real.pi) :
    halfPeriodIdx t = k := by
  unfold halfPeriodIdx
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [Int.floor_eq_iff]
  constructor
  · have h1 : (2 * Real.pi) * (k : ℝ) ≤ t + Real.pi := by linarith
    have h2 : (k : ℝ) ≤ (t + Real.pi) / (2 * Real.pi) := (le_div_iff₀ h2pi).mpr (by linarith)
    have h3 : (t + Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 / 2 := by
      field_simp [Real.pi_ne_zero]
    linarith
  · have h1 : t + Real.pi < (2 * Real.pi) * ((k : ℝ) + 1) := by linarith
    have h2 : (t + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := (div_lt_iff₀ h2pi).mpr (by linarith)
    have h3 : (t + Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 / 2 := by
      field_simp [Real.pi_ne_zero]
    linarith

lemma reducedAngle_eq_of_mem_Ico {t : ℝ} {k : ℤ}
    (hlo : -Real.pi ≤ t - 2 * Real.pi * (k : ℝ))
    (hhi : t - 2 * Real.pi * (k : ℝ) < Real.pi) :
    reducedAngle t = t - 2 * Real.pi * (k : ℝ) := by
  unfold reducedAngle
  rw [halfPeriodIdx_eq_of_mem_Ico hlo hhi]

lemma reducedAngle_eq_neg_pi_iff (t : ℝ) :
    reducedAngle t = -Real.pi ↔ ∃ m : ℤ, t = (2 * (m : ℝ) + 1) * Real.pi := by
  constructor
  · intro h
    refine ⟨halfPeriodIdx t - 1, ?_⟩
    unfold reducedAngle at h
    push_cast; linarith
  · rintro ⟨m, rfl⟩
    have hlo : -Real.pi ≤ (2 * (m : ℝ) + 1) * Real.pi - 2 * Real.pi * ((m + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hhi : (2 * (m : ℝ) + 1) * Real.pi - 2 * Real.pi * ((m + 1 : ℤ) : ℝ) < Real.pi := by
      push_cast; linarith [Real.pi_pos]
    rw [reducedAngle_eq_of_mem_Ico hlo hhi]
    push_cast; ring

lemma boundaryWindowLimit_periodic {W : ℕ} (β t : ℝ) (c : Fin W → ℝ) :
    boundaryWindowLimit β (t + 2 * Real.pi) c = boundaryWindowLimit β t c := by
  unfold boundaryWindowLimit
  rw [reducedAngle_add_two_pi]

lemma boundaryWindowLimit_of_mem_Ioo {W : ℕ} (β : ℝ) {t : ℝ} {k : ℤ}
    (hlo : -Real.pi < t - 2 * Real.pi * (k : ℝ))
    (hhi : t - 2 * Real.pi * (k : ℝ) < Real.pi) (c : Fin W → ℝ) :
    boundaryWindowLimit β t c =
      ((Real.exp (-cSqSumR c / (2 * β) -
        cSumR c * (t - 2 * Real.pi * (k : ℝ)) / (2 * Real.pi * β)) : ℝ) : ℂ) := by
  have hred : reducedAngle t = t - 2 * Real.pi * (k : ℝ) :=
    reducedAngle_eq_of_mem_Ico hlo.le hhi
  have hne : reducedAngle t ≠ -Real.pi := by linarith
  unfold boundaryWindowLimit
  rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hred]

lemma boundaryWindowLimit_of_odd_pi {W : ℕ} (β : ℝ) (m : ℤ) (c : Fin W → ℝ) :
    boundaryWindowLimit β ((2 * (m : ℝ) + 1) * Real.pi) c =
      ((Real.exp (-cSqSumR c / (2 * β)) * Real.cosh (cSumR c / (2 * β)) : ℝ) : ℂ) := by
  have hred : reducedAngle ((2 * (m : ℝ) + 1) * Real.pi) = -Real.pi :=
    (reducedAngle_eq_neg_pi_iff _).mpr ⟨m, rfl⟩
  unfold boundaryWindowLimit
  simp only [hred, ↓reduceIte]

/-! ## Section 3: Exact Fixed-`n` Gaussian Integral and Normalization -/

/-- Exact Hubbard–Stratonovich Fourier identity for `exp(-(μ / 2) u²)` (`μ > 0`). -/
lemma exp_neg_half_mul_sq_eq_fourier {μ : ℝ} (hμ : 0 < μ) (u : ℝ) :
    ((Real.exp (-(μ / 2) * u ^ 2) : ℝ) : ℂ) =
      ∫ s : ℝ, ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
        Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
        Complex.exp (Complex.I * (u : ℂ) * (s : ℂ)) := by
  have hb : 0 < (((1 / (2 * μ) : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]; positivity
  have hrew : ∀ s : ℝ,
      ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
          Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
          Complex.exp (Complex.I * (u : ℂ) * (s : ℂ)) =
        ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (u : ℂ) * (s : ℂ)) *
            Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2)) := by
    intro s; ring
  simp_rw [hrew, MeasureTheory.integral_const_mul]
  rw [fourierIntegral_gaussian hb (u : ℂ)]
  have hcpow : ((Real.pi : ℂ) / (((1 / (2 * μ) : ℝ) : ℂ))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (((1 / (2 * μ) : ℝ) : ℂ)) =
        (((2 * Real.pi * μ : ℝ) : ℂ)) := by
      push_cast; field_simp [hμ.ne']
    rw [hdiv, show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  rw [hcpow, ← mul_assoc, ← Complex.ofReal_mul]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * μ) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [one_div_mul_cancel hsqrt_ne, Complex.ofReal_one, one_mul, Complex.ofReal_exp]
  congr 1; push_cast
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  field_simp [hμC]; ring

/-- **Exact closed-form evaluation of `fixedSectorInt W P β μ n c` (`W ≤ P, β > 0, μ > 0`):**
evaluated via Hubbard–Stratonovich Fourier transform, Fubini (`MeasureTheory.integral_integral_swap`),
`GaussianFourier.integral_cexp_neg_mul_sum_add`, and `integral_cexp_quadratic`. -/
theorem fixedSectorInt_eq {W P : ℕ} (hWP : W ≤ P) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (n : ℤ) (c : Fin W → ℝ) :
    fixedSectorInt W P β μ n c =
      ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ)) *
        Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (μ : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ) ^ 2 -
          ((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
          (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ))) +
          Complex.I * (2 * (Real.pi : ℂ) * (μ : ℂ) * (cSumR c : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ)) := by
  have hden_pos : 0 < β + (P : ℝ) * μ := by positivity
  have hdenC : (β : ℂ) + (P : ℂ) * (μ : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hγ_pos : 0 < dualGamma P β μ := dualGamma_pos P hβ hμ
  have hγC : (dualGamma P β μ : ℂ) ≠ 0 := by exact_mod_cast hγ_pos.ne'
  unfold fixedSectorInt
  let K : (Fin P → ℝ) → ℝ → ℂ := fun x s =>
    windowExpObs W P c x *
      ((Real.exp (-(β / 2) * (∑ p : Fin P, (x p) ^ 2)) : ℝ) : ℂ) *
      ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
      Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
      Complex.exp (Complex.I * ((totalFlux x - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (s : ℂ))
  have hK_eq : ∀ x : Fin P → ℝ,
      windowExpObs W P c x *
          ((Real.exp (-(β / 2) * (∑ p : Fin P, (x p) ^ 2) -
            (μ / 2) * (totalFlux x - 2 * Real.pi * (n : ℝ)) ^ 2) : ℝ) : ℂ) =
        ∫ s : ℝ, K x s := by
    intro x
    have hsplit : ((Real.exp (-(β / 2) * (∑ p : Fin P, (x p) ^ 2) -
          (μ / 2) * (totalFlux x - 2 * Real.pi * (n : ℝ)) ^ 2) : ℝ) : ℂ) =
        ((Real.exp (-(β / 2) * (∑ p : Fin P, (x p) ^ 2)) : ℝ) : ℂ) *
          ((Real.exp (-(μ / 2) * (totalFlux x - 2 * Real.pi * (n : ℝ)) ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [hsplit, exp_neg_half_mul_sq_eq_fourier hμ, ← mul_assoc, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [K]; ring
  simp_rw [hK_eq]
  have hInt : Integrable (Function.uncurry K) (volume.prod volume) := by
    let gx : (Fin P → ℝ) → ℝ := fun x => Real.exp (-(β / 2) * ∑ p : Fin P, (x p) ^ 2)
    let hs : ℝ → ℝ := fun s => (1 / Real.sqrt (2 * Real.pi * μ)) * Real.exp (-(1 / (2 * μ)) * s ^ 2)
    have hgx_int : Integrable gx volume := by
      have hC := GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin P)
        (b := ((β / 2 : ℝ) : ℂ)) (by simp only [Complex.ofReal_re]; positivity) (fun _ => (0 : ℂ))
      refine hC.norm.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [gx]
      have harg : -(((β / 2 : ℝ) : ℂ)) * ∑ i : Fin P, (x i : ℂ) ^ 2 +
          ∑ i : Fin P, (0 : ℂ) * (x i : ℂ) =
          (((-(β / 2) * ∑ p : Fin P, (x p) ^ 2 : ℝ) : ℂ)) := by
        simp
      rw [harg, Complex.norm_exp_ofReal]
    have hhs_int : Integrable hs volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * μ))).const_mul _
    have hprod_int : Integrable (fun p : (Fin P → ℝ) × ℝ => gx p.1 * hs p.2) (volume.prod volume) :=
      hgx_int.mul_prod hhs_int
    have hmeas : AEStronglyMeasurable (Function.uncurry K) (volume.prod volume) := by
      refine Continuous.aestronglyMeasurable ?_
      unfold Function.uncurry K windowExpObs totalFlux
      fun_prop
    refine hprod_int.mono' hmeas (Filter.Eventually.of_forall fun ⟨x, s⟩ => ?_)
    dsimp only [Function.uncurry, K, gx, hs]
    rw [norm_mul, norm_mul, norm_mul, norm_mul]
    have hnorm_obs : ‖windowExpObs W P c x‖ = 1 := by
      unfold windowExpObs
      have harg : Complex.I * ∑ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ) * (x p : ℂ) =
          Complex.I * (((∑ p : Fin P, padCoupling W P c p * x p : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [harg, Complex.norm_exp]; simp [Complex.mul_re]
    have hnorm_phase : ‖Complex.exp (Complex.I * ((totalFlux x - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (s : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hnorm_x : ‖((Real.exp (-(β / 2) * ∑ p : Fin P, (x p) ^ 2) : ℝ) : ℂ)‖ =
        Real.exp (-(β / 2) * ∑ p : Fin P, (x p) ^ 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnorm_pre : ‖((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ)‖ =
        1 / Real.sqrt (2 * Real.pi * μ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_s : ‖Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2)‖ =
        Real.exp (-(1 / (2 * μ)) * s ^ 2) := by
      have harg : -(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2 =
          (((-(1 / (2 * μ)) * s ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
      rw [harg, Complex.norm_exp_ofReal]
    rw [hnorm_obs, hnorm_phase, hnorm_x, hnorm_pre, hnorm_s, one_mul, mul_one, mul_assoc]
  rw [MeasureTheory.integral_integral_swap hInt]
  have hinner : ∀ s : ℝ, (∫ x : Fin P → ℝ, K x s) =
      ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
        (((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ))) *
        Complex.exp (-((dualGamma P β μ : ℂ)) * (s : ℂ) ^ 2 +
          (-((cSumR c : ℂ)) / (β : ℂ) - 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) * (s : ℂ) + 0) := by
    intro s
    let as : Fin P → ℂ := fun p => Complex.I * (((padCoupling W P c p + s : ℝ) : ℂ))
    have hK_split : ∀ x : Fin P → ℝ,
        K x s = (((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
            Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
            Complex.exp (-(2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) * (s : ℂ))) *
          Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P, (x p : ℂ) ^ 2 +
            ∑ p : Fin P, as p * (x p : ℂ)) := by
      intro x
      dsimp only [K, windowExpObs, totalFlux]
      have hphase : Complex.exp (Complex.I * (((∑ p : Fin P, x p) - 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * (s : ℂ)) =
          Complex.exp (-(2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) * (s : ℂ)) *
            Complex.exp (Complex.I * (s : ℂ) * ∑ p : Fin P, (x p : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hphase]
      have hxexp : ((Real.exp (-(β / 2) * ∑ p : Fin P, (x p) ^ 2) : ℝ) : ℂ) =
          Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P, (x p : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
      rw [hxexp]
      have hcomb : Complex.exp (Complex.I * ∑ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ) * (x p : ℂ)) *
          Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P, (x p : ℂ) ^ 2) *
          Complex.exp (Complex.I * (s : ℂ) * ∑ p : Fin P, (x p : ℂ)) =
          Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P, (x p : ℂ) ^ 2 +
            ∑ p : Fin P, as p * (x p : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        have hsum : Complex.I * ∑ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ) * (x p : ℂ) +
            Complex.I * (s : ℂ) * ∑ p : Fin P, (x p : ℂ) = ∑ p : Fin P, as p * (x p : ℂ) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          dsimp only [as]; push_cast; ring
        linear_combination hsum
      calc Complex.exp (Complex.I * ∑ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ) * (x p : ℂ)) *
            Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P, (x p : ℂ) ^ 2) *
            ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
            Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
            (Complex.exp (-(2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) * (s : ℂ)) *
              Complex.exp (Complex.I * (s : ℂ) * ∑ p : Fin P, (x p : ℂ)))
          = (((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
              Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
              Complex.exp (-(2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) * (s : ℂ))) *
            (Complex.exp (Complex.I * ∑ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ) * (x p : ℂ)) *
              Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P, (x p : ℂ) ^ 2) *
              Complex.exp (Complex.I * (s : ℂ) * ∑ p : Fin P, (x p : ℂ))) := by ring
        _ = _ := by rw [hcomb]
    simp_rw [hK_split, MeasureTheory.integral_const_mul]
    have hβ_re : 0 < (((β / 2 : ℝ) : ℂ)).re := by simp only [Complex.ofReal_re]; positivity
    rw [GaussianFourier.integral_cexp_neg_mul_sum_add hβ_re as]
    have hcard : (Fintype.card (Fin P) : ℂ) = (P : ℂ) := by simp
    rw [hcard]
    have hcpow : ((Real.pi : ℂ) / (((β / 2 : ℝ) : ℂ))) ^ ((P : ℂ) / 2) =
        (((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / (((β / 2 : ℝ) : ℂ)) = (((2 * Real.pi / β : ℝ) : ℂ)) := by
        push_cast; field_simp [hβ.ne']
      rw [hdiv, show (P : ℂ) / 2 = (((P : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity)]
    rw [hcpow]
    have hsum_as : (∑ p : Fin P, (as p) ^ 2) =
        -((cSqSumR c : ℂ)) - 2 * (s : ℂ) * (cSumR c : ℂ) - (P : ℂ) * (s : ℂ) ^ 2 := by
      have hterm : ∀ p : Fin P, (as p) ^ 2 =
          -(((padCoupling W P c p : ℝ) : ℂ) ^ 2) - 2 * (s : ℂ) * ((padCoupling W P c p : ℝ) : ℂ) - (s : ℂ) ^ 2 := by
        intro p; dsimp only [as]; rw [mul_pow, Complex.I_sq]; push_cast; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (∑ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ)) = (cSumR c : ℂ) := by
        rw [← Complex.ofReal_sum, sum_padCoupling hWP c]
      have h2 : (∑ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ) ^ 2) = (cSqSumR c : ℂ) := by
        have hsq : ∀ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ) ^ 2 =
            (((padCoupling W P c p) ^ 2 : ℝ) : ℂ) := by intro p; push_cast; rfl
        simp_rw [hsq, ← Complex.ofReal_sum, sum_padCoupling_sq hWP c]
      rw [h1, h2]
    rw [hsum_as]
    have hexps : Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
          Complex.exp (-(2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) * (s : ℂ)) *
          Complex.exp ((-((cSqSumR c : ℂ)) - 2 * (s : ℂ) * (cSumR c : ℂ) - (P : ℂ) * (s : ℂ) ^ 2) /
            (4 * (((β / 2 : ℝ) : ℂ)))) =
        Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ))) *
          Complex.exp (-((dualGamma P β μ : ℂ)) * (s : ℂ) ^ 2 +
            (-((cSumR c : ℂ)) / (β : ℂ) - 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) * (s : ℂ) + 0) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; unfold dualGamma; push_cast; field_simp [hβC, hμC]; ring
    calc ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
          Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
          Complex.exp (-(2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) * (s : ℂ)) *
          ((((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp ((-((cSqSumR c : ℂ)) - 2 * (s : ℂ) * (cSumR c : ℂ) - (P : ℂ) * (s : ℂ) ^ 2) /
              (4 * (((β / 2 : ℝ) : ℂ)))))
        = ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
          (((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-(((1 / (2 * μ) : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
            Complex.exp (-(2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) * (s : ℂ)) *
            Complex.exp ((-((cSqSumR c : ℂ)) - 2 * (s : ℂ) * (cSumR c : ℂ) - (P : ℂ) * (s : ℂ) ^ 2) /
              (4 * (((β / 2 : ℝ) : ℂ))))) := by ring
      _ = _ := by rw [hexps]; ring
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  have hb_neg : (-((dualGamma P β μ : ℂ))).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re]; linarith
  rw [integral_cexp_quadratic hb_neg, neg_neg]
  have hcpow2 : ((Real.pi : ℂ) / (dualGamma P β μ : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi * β * μ / (β + (P : ℝ) * μ)) : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / (dualGamma P β μ : ℂ) =
        (((2 * Real.pi * β * μ / (β + (P : ℝ) * μ) : ℝ) : ℂ)) := by
      rw [dualGamma_eq_frac P hβ hμ]; push_cast; field_simp [hβC, hμC, hdenC]
    rw [hdiv, show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
  rw [hcpow2]
  have hpre : ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
      (((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.sqrt (2 * Real.pi * β * μ / (β + (P : ℝ) * μ)) : ℝ) : ℂ) =
      ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    have hsq : Real.sqrt (2 * Real.pi * β * μ / (β + (P : ℝ) * μ)) =
        Real.sqrt (2 * Real.pi * μ) * Real.sqrt (β / (β + (P : ℝ) * μ)) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * μ)]
      congr 1; ring
    have hne : Real.sqrt (2 * Real.pi * μ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsq]; field_simp [hne]
  have hexp_final : Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ))) *
      Complex.exp (0 - (-((cSumR c : ℂ)) / (β : ℂ) - 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) ^ 2 /
        (4 * -(dualGamma P β μ : ℂ))) =
      Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (μ : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ) ^ 2 -
        ((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ))) +
        Complex.I * (2 * (Real.pi : ℂ) * (μ : ℂ) * (cSumR c : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [dualGamma_eq_frac P hβ hμ]
    push_cast
    field_simp [hβC, hμC, hdenC]
    ring_nf; rw [Complex.I_sq]; ring
  calc ((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
        (((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ))) *
        (((Real.sqrt (2 * Real.pi * β * μ / (β + (P : ℝ) * μ)) : ℝ) : ℂ) *
          Complex.exp (0 - (-((cSumR c : ℂ)) / (β : ℂ) - 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) ^ 2 /
            (4 * -(dualGamma P β μ : ℂ))))
      = (((1 / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ) *
          (((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi * β * μ / (β + (P : ℝ) * μ)) : ℝ) : ℂ)) *
        (Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ))) *
          Complex.exp (0 - (-((cSumR c : ℂ)) / (β : ℂ) - 2 * Complex.I * (Real.pi : ℂ) * (n : ℂ)) ^ 2 /
            (4 * -(dualGamma P β μ : ℂ)))) := by ring
    _ = _ := by rw [hpre, hexp_final]

/-- Exact positive real value of the fixed-`n` denominator `Z_P(n; 0)` (`W ≤ P, β > 0, μ > 0`). -/
theorem fixedSectorInt_zero_eq {W P : ℕ} (hWP : W ≤ P) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (n : ℤ) :
    fixedSectorInt W P β μ n (fun _ => 0) =
      (((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) *
        Real.exp (-(2 * Real.pi ^ 2 * β * μ / (β + (P : ℝ) * μ)) * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
  rw [fixedSectorInt_eq hWP hβ hμ n (fun _ => 0), cSumR_zero, cSqSumR_zero]
  rw [Complex.ofReal_mul ((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ))),
    Complex.ofReal_exp]
  apply congrArg ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ) * ·)
  apply congrArg Complex.exp; push_cast; ring

theorem fixedSectorInt_zero_ne_zero {W P : ℕ} (hWP : W ≤ P) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (n : ℤ) :
    fixedSectorInt W P β μ n (fun _ => 0) ≠ 0 := by
  rw [fixedSectorInt_zero_eq hWP hβ hμ n]
  have hpos : 0 < (2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) *
      Real.exp (-(2 * Real.pi ^ 2 * β * μ / (β + (P : ℝ) * μ)) * (n : ℝ) ^ 2) := by
    have h1 : 0 < (2 * Real.pi / β) ^ ((P : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < Real.sqrt (β / (β + (P : ℝ) * μ)) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (mul_pos h1 h2) (Real.exp_pos _)
  exact_mod_cast hpos.ne'

/-- Exact normalized fixed-`n` expectation `E_P^{fixed}(n; c)` (`W ≤ P, β > 0, μ > 0`). -/
theorem fixedSectorExp_eq {W P : ℕ} (hWP : W ≤ P) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (n : ℤ) (c : Fin W → ℝ) :
    fixedSectorExp W P β μ n c =
      Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ))) +
        Complex.I * (2 * (Real.pi : ℂ) * (μ : ℂ) * (cSumR c : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ)) := by
  unfold fixedSectorExp
  rw [fixedSectorInt_eq hWP hβ hμ n c, fixedSectorInt_zero_eq hWP hβ hμ n]
  have hpre_ne : ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) *
      Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ)) ≠ 0 := by
    have hpos : 0 < (2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) :=
      mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))
    exact_mod_cast hpos.ne'
  rw [Complex.ofReal_mul ((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ))),
    mul_div_mul_left _ _ hpre_ne, Complex.ofReal_exp, ← Complex.exp_sub]
  apply congrArg Complex.exp; push_cast; ring

/-- At fixed `n`, multiplying the sector weight by `exp(i t n)` cancels identically in the ratio
(`Bhattacharya:2025qsk#CLAIM-30`). -/
theorem fixedSectorExp_phase_cancel (W P : ℕ) (β μ t : ℝ) (n : ℤ) (c : Fin W → ℝ) :
    (Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * fixedSectorInt W P β μ n c) /
      (Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * fixedSectorInt W P β μ n (fun _ => 0)) =
    fixedSectorExp W P β μ n c := by
  unfold fixedSectorExp
  exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)

/-! ## Section 4: Summability, Poisson-Summation Dual Form, Positivity, and `2 π`-Periodicity -/

/-- The sector series `n ↦ exp(i t n) * Z_P(n; c)` is absolutely summable for all `W ≤ P, β > 0, μ > 0`. -/
theorem summable_boundarySector {W P : ℕ} (hWP : W ≤ P) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (t : ℝ) (c : Fin W → ℝ) :
    Summable (fun n : ℤ => Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * fixedSectorInt W P β μ n c) := by
  have ha : 0 < 2 * Real.pi ^ 2 * β * μ / (β + (P : ℝ) * μ) := by positivity
  have hgauss : Summable (fun n : ℤ => Real.exp (-(2 * Real.pi ^ 2 * β * μ / (β + (P : ℝ) * μ)) * (n : ℝ) ^ 2)) :=
    summable_exp_neg_mul_int_sq ha
  let M : ℝ := (2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) *
    Real.exp (-cSqSumR c / (2 * β) + μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ)))
  refine Summable.of_norm_bounded (hgauss.mul_left M) fun n => ?_
  rw [fixedSectorInt_eq hWP hβ hμ n c, norm_mul, norm_mul]
  have hph1 : ‖Complex.exp (Complex.I * (t : ℂ) * (n : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have hpre : ‖((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ))‖ =
      (2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (Real.sqrt_nonneg _))]
  have hexp : ‖Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (μ : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ) ^ 2 -
        ((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ))) +
        Complex.I * (2 * (Real.pi : ℂ) * (μ : ℂ) * (cSumR c : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ))‖ =
      Real.exp (-(2 * Real.pi ^ 2 * β * μ / (β + (P : ℝ) * μ)) * (n : ℝ) ^ 2) *
        Real.exp (-cSqSumR c / (2 * β) + μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ))) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have hre1 : (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (μ : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ) ^ 2 -
        ((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ)))).re =
        -(2 * Real.pi ^ 2 * β * μ / (β + (P : ℝ) * μ)) * (n : ℝ) ^ 2 +
        (-cSqSumR c / (2 * β) + μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ))) := by
      have hcast : -(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (μ : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ) ^ 2 -
          ((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
          (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ))) =
          (((-(2 * Real.pi ^ 2 * β * μ / (β + (P : ℝ) * μ)) * (n : ℝ) ^ 2 +
            (-cSqSumR c / (2 * β) + μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ))) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    have hre2 : (Complex.I * (2 * (Real.pi : ℂ) * (μ : ℂ) * (cSumR c : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ)).re = 0 := by
      have hcast : Complex.I * (2 * (Real.pi : ℂ) * (μ : ℂ) * (cSumR c : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ) =
          Complex.I * (((2 * Real.pi * μ * cSumR c / (β + (P : ℝ) * μ) * (n : ℝ) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [hcast, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
    rw [Complex.add_re, hre1, hre2, add_zero]
  rw [hph1, hpre, hexp, one_mul]
  dsimp only [M]; linarith [le_refl (M * Real.exp (-(2 * Real.pi ^ 2 * β * μ / (β + (P : ℝ) * μ)) * (n : ℝ) ^ 2))]

/-- Summability of the real dual series `k ↦ exp(-γ * (k - t / (2 π))² + a * (k - t / (2 π)))`
for every `γ > 0` and real `t, a`. -/
lemma summable_real_dual {γ : ℝ} (hγ : 0 < γ) (t a : ℝ) :
    Summable (fun k : ℤ => Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 + a * ((k : ℝ) - t / (2 * Real.pi)))) := by
  let u : ℝ := t / (2 * Real.pi)
  have hbase : Summable (fun k : ℤ => Real.exp (-(γ / 4) * (k : ℝ) ^ 2)) :=
    summable_exp_neg_mul_int_sq (by positivity)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    (hbase.mul_left (Real.exp ((γ / 2) * u ^ 2 + a ^ 2 / (2 * γ))))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ (γ / 2) * (((k : ℝ) - u) - a / γ) ^ 2 := by positivity
  have h2 : 0 ≤ (γ / 4) * ((k : ℝ) - 2 * u) ^ 2 := by positivity
  have h3 : -γ * ((k : ℝ) - u) ^ 2 + a * ((k : ℝ) - u) +
      ((γ / 2) * (((k : ℝ) - u) - a / γ) ^ 2 + (γ / 4) * ((k : ℝ) - 2 * u) ^ 2) =
      (γ / 2) * u ^ 2 + a ^ 2 / (2 * γ) + -(γ / 4) * (k : ℝ) ^ 2 := by
    field_simp [hγ.ne']; ring
  dsimp only [u] at h1 h2 h3 ⊢
  linarith

/-- **Exact Poisson-summation dual identity for `boundaryWindowInt` (`W ≤ P, β > 0, μ > 0`):**
transforms the oscillatory `n`-sum into a manifestly positive real sum over dual integers `k : ℤ`. -/
theorem boundaryWindowInt_eq_dual {W P : ℕ} (hWP : W ≤ P) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (t : ℝ) (c : Fin W → ℝ) :
    boundaryWindowInt W P β μ t c =
      (((2 * Real.pi / β) ^ ((P : ℝ) / 2) / Real.sqrt (2 * Real.pi * μ) *
        Real.exp (-cSqSumR c / (2 * β)) *
        ∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
          (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi))) : ℝ) : ℂ) := by
  have hden_pos : 0 < β + (P : ℝ) * μ := by positivity
  have hdenC : (β : ℂ) + (P : ℂ) * (μ : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let bC : ℂ := (((2 * Real.pi * β * μ / (β + (P : ℝ) * μ) : ℝ) : ℂ))
  let aC : ℂ := Complex.I * (((t / (2 * Real.pi) + μ * cSumR c / (β + (P : ℝ) * μ) : ℝ) : ℂ))
  have hb_re : 0 < bC.re := by dsimp only [bC]; simp only [Complex.ofReal_re]; positivity
  have hpois := Complex.tsum_exp_neg_quadratic hb_re aC
  have hLHS : boundaryWindowInt W P β μ t c =
      ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ)) *
        Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
          (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ)))) *
        (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * bC * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * aC * (n : ℂ))) := by
    unfold boundaryWindowInt
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [fixedSectorInt_eq hWP hβ hμ n c]
    have hexp : Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) *
        Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (μ : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ) ^ 2 -
          ((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
          (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ))) +
          Complex.I * (2 * (Real.pi : ℂ) * (μ : ℂ) * (cSumR c : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ)) =
        Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
            (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ)))) *
          Complex.exp (-(Real.pi : ℂ) * bC * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * aC * (n : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; dsimp only [bC, aC]; push_cast; field_simp [hβC, hμC, hdenC, hpiC]; ring
    calc Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) *
          (((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ)) *
            Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (μ : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ) ^ 2 -
              ((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
              (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ))) +
              Complex.I * (2 * (Real.pi : ℂ) * (μ : ℂ) * (cSumR c : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ)))
        = ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) *
            Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (β : ℂ) * (μ : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ) ^ 2 -
              ((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
              (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ))) +
              Complex.I * (2 * (Real.pi : ℂ) * (μ : ℂ) * (cSumR c : ℂ) / ((β : ℂ) + (P : ℂ) * (μ : ℂ))) * (n : ℂ))) := by ring
      _ = _ := by rw [hexp]; ring
  rw [hLHS, hpois]
  have hcpow : (1 / bC ^ (1 / 2 : ℂ)) =
      ((Real.sqrt ((β + (P : ℝ) * μ) / (2 * Real.pi * β * μ)) : ℝ) : ℂ) := by
    have hb_eq : bC = (((2 * Real.pi * β * μ / (β + (P : ℝ) * μ) : ℝ) : ℂ)) := rfl
    rw [hb_eq, show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), one_div, ← Complex.ofReal_inv]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.inv_rpow (by positivity), inv_div]
  rw [hcpow]
  have hpre : ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ)) *
      ((Real.sqrt ((β + (P : ℝ) * μ) / (2 * Real.pi * β * μ)) : ℝ) : ℂ) =
      ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul]; congr 1
    rw [mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ β / (β + (P : ℝ) * μ))]
    have hsimp : β / (β + (P : ℝ) * μ) * ((β + (P : ℝ) * μ) / (2 * Real.pi * β * μ)) =
        1 / (2 * Real.pi * μ) := by
      field_simp [hβ.ne', hμ.ne', hden_pos.ne', Real.pi_ne_zero]
    rw [hsimp, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
  have hterm : ∀ k : ℤ,
      Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
          (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ)))) *
        Complex.exp (-(Real.pi : ℂ) / bC * ((k : ℂ) + Complex.I * aC) ^ 2) =
      ((Real.exp (-cSqSumR c / (2 * β)) : ℝ) : ℂ) *
        ((Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
          (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi))) : ℝ) : ℂ) := by
    intro k
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hIa : (k : ℂ) + Complex.I * aC =
        (((k : ℝ) - t / (2 * Real.pi) - μ * cSumR c / (β + (P : ℝ) * μ) : ℝ) : ℂ) := by
      dsimp only [aC]
      rw [← mul_assoc, Complex.I_mul_I]
      push_cast; ring
    rw [hIa]
    dsimp only [bC]
    have hR : -cSqSumR c / (2 * β) + μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ)) +
        -Real.pi / (2 * Real.pi * β * μ / (β + (P : ℝ) * μ)) *
          ((k : ℝ) - t / (2 * Real.pi) - μ * cSumR c / (β + (P : ℝ) * μ)) ^ 2 =
        -cSqSumR c / (2 * β) +
          (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi))) := by
      rw [dualGamma_eq_frac P hβ hμ]
      field_simp [hβ.ne', hμ.ne', hden_pos.ne', Real.pi_ne_zero]; ring
    exact_mod_cast hR
  calc ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ)) *
        Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
          (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ)))) *
        (((Real.sqrt ((β + (P : ℝ) * μ) / (2 * Real.pi * β * μ)) : ℝ) : ℂ) *
          ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / bC * ((k : ℂ) + Complex.I * aC) ^ 2))
      = ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) : ℝ) : ℂ) *
          ((Real.sqrt ((β + (P : ℝ) * μ) / (2 * Real.pi * β * μ)) : ℝ) : ℂ)) *
        (∑' k : ℤ, Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
            (μ : ℂ) * ((cSumR c : ℂ)) ^ 2 / (2 * (β : ℂ) * ((β : ℂ) + (P : ℂ) * (μ : ℂ)))) *
          Complex.exp (-(Real.pi : ℂ) / bC * ((k : ℂ) + Complex.I * aC) ^ 2)) := by
        rw [tsum_mul_left]; ring
    _ = ((((2 * Real.pi / β) ^ ((P : ℝ) / 2) / Real.sqrt (2 * Real.pi * μ) : ℝ) : ℂ)) *
        (((Real.exp (-cSqSumR c / (2 * β)) : ℝ) : ℂ) *
          ∑' k : ℤ, ((Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi))) : ℝ) : ℂ)) := by
        rw [hpre]; simp_rw [hterm, tsum_mul_left]
    _ = _ := by
        rw [← Complex.ofReal_tsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        apply congrArg Complex.ofReal
        rw [← mul_assoc]

/-- Strict positivity of the real dual partition sum for every `γ > 0` and `t : ℝ`. -/
lemma dualPartition_pos {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    0 < ∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2) := by
  have hsum : Summable (fun k : ℤ => Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2)) := by
    simpa using summable_real_dual hγ t 0
  have hpos0 : 0 < Real.exp (-γ * ((0 : ℝ) - t / (2 * Real.pi)) ^ 2) := Real.exp_pos _
  exact lt_of_lt_of_le hpos0 (Summable.le_tsum hsum 0 (fun k _ => (Real.exp_pos _).le))

/-- Strict non-vanishing of the summed partition function `Z_P(t, μ; 0)` for all `W ≤ P, β > 0, μ > 0, t : ℝ`. -/
theorem boundaryWindowInt_zero_ne_zero {W P : ℕ} (hWP : W ≤ P) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (t : ℝ) :
    boundaryWindowInt W P β μ t (fun _ => 0) ≠ 0 := by
  rw [boundaryWindowInt_eq_dual hWP hβ hμ t (fun _ => 0), cSumR_zero, cSqSumR_zero]
  simp only [zero_div, zero_mul, add_zero, neg_zero, Real.exp_zero, mul_one]
  have hpos : 0 < (2 * Real.pi / β) ^ ((P : ℝ) / 2) / Real.sqrt (2 * Real.pi * μ) *
      ∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2) :=
    mul_pos (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity)))
      (dualPartition_pos (dualGamma_pos P hβ hμ) t)
  exact_mod_cast hpos.ne'

/-- **Exact dual ratio formula for `boundaryWindowExp` (`W ≤ P, β > 0, μ > 0`):**
shows that `boundaryWindowExp W P β μ t c` is real-valued, strictly positive, and depends on
`(P, μ)` solely through `γ_P = dualGamma P β μ = 1 / (2 μ) + P / (2 β)`. -/
theorem boundaryWindowExp_eq_dual {W P : ℕ} (hWP : W ≤ P) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (t : ℝ) (c : Fin W → ℝ) :
    boundaryWindowExp W P β μ t c =
      ((Real.exp (-cSqSumR c / (2 * β)) *
        ((∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
          (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))) : ℝ) : ℂ) := by
  unfold boundaryWindowExp
  rw [boundaryWindowInt_eq_dual hWP hβ hμ t c, boundaryWindowInt_eq_dual hWP hβ hμ t (fun _ => 0),
    cSumR_zero, cSqSumR_zero]
  simp only [zero_div, zero_mul, add_zero, neg_zero, Real.exp_zero, mul_one]
  rw [← Complex.ofReal_div]
  congr 1
  have hpre_ne : (2 * Real.pi / β) ^ ((P : ℝ) / 2) / Real.sqrt (2 * Real.pi * μ) ≠ 0 :=
    (div_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))).ne'
  rw [mul_assoc, mul_div_mul_left _ _ hpre_ne, mul_div_assoc]

/-- **Exact `2 π`-periodicity of `boundaryWindowExp` in `t` at every finite `P` (`W, P : ℕ, β, μ, t : ℝ`):**
nontrivial (with convergent `n`-sum and strictly positive denominator) for `W ≤ P, β > 0, μ > 0`
via `summable_boundarySector` and `boundaryWindowInt_zero_ne_zero` (and likewise for
`P < W, β > 0, μ > 0`, where `padCoupling` truncates `c` to `Fin P`, or `P = 0, μ > 0`, where
`boundaryWindowExp = 1`). When `μ ≤ 0` or (`P ≥ 1` and `β ≤ 0`), either the `x`-integral (`∫`) or
the `n`-series (`∑'`) defaults to `0` in both numerator and denominator, yielding `0 / 0 = 0`
(at `μ = 0, W ≤ P, β > 0`, this `0 / 0 = 0` value disagrees with the positive right limit
`μ → 0⁺` in `tendsto_boundaryWindowExp_mu_zero`). -/
theorem boundaryWindowExp_periodic (W P : ℕ) (β μ t : ℝ) (c : Fin W → ℝ) :
    boundaryWindowExp W P β μ (t + 2 * Real.pi) c = boundaryWindowExp W P β μ t c := by
  have hZ : ∀ c' : Fin W → ℝ,
      boundaryWindowInt W P β μ (t + 2 * Real.pi) c' = boundaryWindowInt W P β μ t c' := by
    intro c'
    unfold boundaryWindowInt
    refine tsum_congr fun n => ?_
    congr 1
    have hph : Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) * (n : ℂ) =
        Complex.I * (t : ℂ) * (n : ℂ) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hph, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold boundaryWindowExp
  rw [hZ c, hZ (fun _ => 0)]

/-- When `cSumR c = 0`, `boundaryWindowExp` is identically `exp(-cSqSumR c / (2 β))` for every
`P ≥ W, β > 0, μ > 0, t : ℝ`. -/
theorem boundaryWindowExp_of_cSumR_eq_zero {W P : ℕ} (hWP : W ≤ P) {β μ : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (t : ℝ) {c : Fin W → ℝ} (hS1 : cSumR c = 0) :
    boundaryWindowExp W P β μ t c = ((Real.exp (-cSqSumR c / (2 * β)) : ℝ) : ℂ) := by
  rw [boundaryWindowExp_eq_dual hWP hβ hμ t c, hS1]
  simp only [zero_div, zero_mul, add_zero]
  have hden : (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2)) ≠ 0 :=
    (dualPartition_pos (dualGamma_pos P hβ hμ) t).ne'
  rw [div_self hden, mul_one]

/-! ## Section 5: Part (1) — Limits `P → ∞`, `μ → 0⁺`, `μ → ∞`, and `μ = 0` Divergence -/

/-- Generic real dual-tail decay as `γ → +∞` outside a finite set `s` containing the argmin(s). -/
lemma tendsto_real_dual_tail_zero (t a : ℝ) (k0 : ℤ) (s : Finset ℤ) {gap : ℝ} (hgap : 0 < gap)
    (hbound : ∀ k : ℤ, k ∉ s →
      1 ≤ (k - k0).natAbs ∧
      ((k - k0).natAbs : ℝ) * gap ≤
        ((k : ℝ) - t / (2 * Real.pi)) ^ 2 - ((k0 : ℝ) - t / (2 * Real.pi)) ^ 2) :
    Tendsto (fun γ : ℝ =>
      ∑' k : ℤ, if k ∈ s then (0 : ℝ) else
        Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - ((k0 : ℝ) - t / (2 * Real.pi)) ^ 2) +
          a * ((k : ℝ) - t / (2 * Real.pi))))
      atTop (𝓝 0) := by
  let x0 : ℝ := (k0 : ℝ) - t / (2 * Real.pi)
  let C : ℝ := Real.exp (|a| * |x0|)
  let γ0 : ℝ := (|a| + 1) / gap
  have hγ0_mul : |a| + 1 = γ0 * gap := by dsimp only [γ0]; field_simp [hgap.ne']
  have hgeom_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdom : ∀ γ : ℝ, γ0 ≤ γ →
      0 ≤ (∑' k : ℤ, if k ∈ s then (0 : ℝ) else
        Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          a * ((k : ℝ) - t / (2 * Real.pi)))) ∧
      (∑' k : ℤ, if k ∈ s then (0 : ℝ) else
        Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          a * ((k : ℝ) - t / (2 * Real.pi)))) ≤
        2 * C * (Real.exp (-(γ * gap - |a|)) / (1 - Real.exp (-1))) := by
    intro γ hγ
    have hγ_pos : 0 < γ := by
      have h1 : 0 < |a| + 1 := by linarith [abs_nonneg a]
      have h2 : 0 < γ0 := div_pos h1 hgap
      linarith
    let r : ℝ := γ * gap - |a|
    have hr_ge : 1 ≤ r := by dsimp only [r]; nlinarith
    let g : ℤ → ℝ := fun k =>
      if k = k0 then 0 else C * Real.exp (-r) * (Real.exp (-1)) ^ ((k - k0).natAbs - 1)
    have hle : ∀ k : ℤ,
        (if k ∈ s then (0 : ℝ) else
          Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
            a * ((k : ℝ) - t / (2 * Real.pi)))) ≤ g k := by
      intro k; dsimp only [g]
      by_cases hks : k ∈ s
      · simp only [hks, ↓reduceIte]; split_ifs <;> positivity
      · simp only [hks, ↓reduceIte]
        obtain ⟨hk1, hbd⟩ := hbound k hks
        have hne : k ≠ k0 := by intro heq; subst heq; simp at hk1
        simp only [hne, ↓reduceIte]
        dsimp only [C]
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlin : a * ((k : ℝ) - t / (2 * Real.pi)) ≤
            |a| * ((k - k0).natAbs : ℝ) + |a| * |x0| := by
          have hsub : (k : ℝ) - t / (2 * Real.pi) = ((k - k0 : ℤ) : ℝ) + x0 := by
            dsimp only [x0]; push_cast; ring
          rw [hsub, mul_add]
          have h1 : a * ((k - k0 : ℤ) : ℝ) ≤ |a| * ((k - k0).natAbs : ℝ) := by
            calc a * ((k - k0 : ℤ) : ℝ) ≤ |a * ((k - k0 : ℤ) : ℝ)| := le_abs_self _
              _ = |a| * |((k - k0 : ℤ) : ℝ)| := abs_mul _ _
              _ = |a| * ((k - k0).natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
          have h2 : a * x0 ≤ |a| * |x0| := by
            calc a * x0 ≤ |a * x0| := le_abs_self _
              _ = |a| * |x0| := abs_mul _ _
          linarith
        have hq : -γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) ≤
            -γ * (((k - k0).natAbs : ℝ) * gap) := by
          nlinarith
        have hna1 : (1 : ℝ) ≤ ((k - k0).natAbs : ℝ) := by exact_mod_cast hk1
        have hstep : -γ * (((k - k0).natAbs : ℝ) * gap) + |a| * ((k - k0).natAbs : ℝ) ≤
            -r + (((k - k0).natAbs - 1 : ℕ) : ℝ) * (-1) := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
          dsimp only [r]
          have hnn : 0 ≤ (((k - k0).natAbs : ℝ) - 1) * (γ * gap - |a| - 1) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith
        linarith
    let g0 : ℤ → ℝ := fun m =>
      if m = 0 then 0 else C * Real.exp (-r) * (Real.exp (-1)) ^ (m.natAbs - 1)
    have hsum_g0 : Summable g0 := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hpos : Summable (fun m : ℕ => g0 (m : ℤ)) := by
        rw [← summable_nat_add_iff 1]
        refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt).mul_left
          (C * Real.exp (-r))).congr fun m => ?_
        dsimp only [g0]
        have hm : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [hm, ↓reduceIte]; rfl
      refine ⟨hpos, hpos.congr fun m => ?_⟩
      dsimp only [g0]; simp
    have hsum_g : Summable g := by
      have hcomp := (Equiv.addRight (-k0)).summable_iff.mpr hsum_g0
      refine hcomp.congr fun k => ?_
      dsimp only [g, g0, Function.comp_def, Equiv.coe_addRight]
      have hsub : k + -k0 = k - k0 := by ring
      rw [hsub]
      by_cases h : k = k0
      · subst h; simp
      · simp only [sub_ne_zero.mpr h, h, ↓reduceIte]
    have htsum_g : (∑' k : ℤ, g k) = 2 * C * (Real.exp (-r) / (1 - Real.exp (-1))) := by
      have hshift : (∑' k : ℤ, g k) = ∑' m : ℤ, g0 m := by
        rw [← Equiv.tsum_eq (Equiv.addRight k0)]
        refine tsum_congr fun m => ?_
        dsimp only [g, g0, Equiv.coe_addRight]
        have h1 : m + k0 - k0 = m := by ring
        rw [h1]
        by_cases hm : m = 0
        · subst hm; simp
        · have hm' : m + k0 ≠ k0 := by omega
          simp only [hm', hm, ↓reduceIte]
      rw [hshift, tsum_int_split hsum_g0]
      have h0 : g0 0 = 0 := by dsimp only [g0]; simp
      have h1 : (∑' m : ℕ, g0 ((m + 1 : ℕ) : ℤ)) = C * Real.exp (-r) / (1 - Real.exp (-1)) := by
        have hrew : ∀ m : ℕ, g0 ((m + 1 : ℕ) : ℤ) = C * Real.exp (-r) * (Real.exp (-1)) ^ m := by
          intro m; dsimp only [g0]; have hm : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
          simp only [hm, ↓reduceIte]; rfl
        simp_rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]; ring
      have h2 : (∑' m : ℕ, g0 (-((m + 1 : ℕ) : ℤ))) = C * Real.exp (-r) / (1 - Real.exp (-1)) := by
        have hrew : ∀ m : ℕ, g0 (-((m + 1 : ℕ) : ℤ)) = C * Real.exp (-r) * (Real.exp (-1)) ^ m := by
          intro m; dsimp only [g0]; have hm : -((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
          simp only [hm, ↓reduceIte]; rfl
        simp_rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hgeom_lt]; ring
      rw [h0, h1, h2]; ring
    have hnn : ∀ k : ℤ, 0 ≤ (if k ∈ s then (0 : ℝ) else
        Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          a * ((k : ℝ) - t / (2 * Real.pi)))) := by
      intro k; split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    have hsum_lhs : Summable (fun k : ℤ => if k ∈ s then (0 : ℝ) else
        Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          a * ((k : ℝ) - t / (2 * Real.pi)))) :=
      Summable.of_nonneg_of_le hnn hle hsum_g
    refine ⟨tsum_nonneg hnn, ?_⟩
    rw [← htsum_g]; exact hsum_lhs.tsum_le_tsum hle hsum_g
  refine squeeze_zero' (eventually_atTop.mpr ⟨γ0, fun γ hγ => (hdom γ hγ).1⟩)
    (eventually_atTop.mpr ⟨γ0, fun γ hγ => (hdom γ hγ).2⟩) ?_
  have hexp : Tendsto (fun γ : ℝ => Real.exp (-(γ * gap - |a|))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun γ : ℝ => γ * gap - |a|) atTop atTop :=
      (Tendsto.atTop_mul_const hgap tendsto_id).atTop_add tendsto_const_nhds
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
  simpa using (hexp.div_const (1 - Real.exp (-1))).const_mul (2 * C)

/-- Master real dual-ratio limit as `γ → +∞` covering every real `t` simultaneously (both
interior `reducedAngle t ∈ (-π, π)` and odd-`π` degenerate points `reducedAngle t = -π`). -/
lemma tendsto_real_dual_ratio_atTop (t a : ℝ) :
    Tendsto (fun γ : ℝ =>
      (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 + a * ((k : ℝ) - t / (2 * Real.pi)))) /
        (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2)))
      atTop
      (𝓝 (if reducedAngle t = -Real.pi then Real.cosh (a / 2)
          else Real.exp (-a * reducedAngle t / (2 * Real.pi)))) := by
  let k0 : ℤ := halfPeriodIdx t
  let x0 : ℝ := (k0 : ℝ) - t / (2 * Real.pi)
  have hx0 : x0 = -(reducedAngle t / (2 * Real.pi)) := by
    dsimp only [x0, k0]; unfold reducedAngle; field_simp [Real.pi_ne_zero]; ring
  have hsplit : ∀ (b : ℝ) (s : Finset ℤ) {γ : ℝ}, 0 < γ →
      (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 + b * ((k : ℝ) - t / (2 * Real.pi)))) /
        Real.exp (-γ * x0 ^ 2) =
      (∑ k ∈ s, Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          b * ((k : ℝ) - t / (2 * Real.pi)))) +
        (∑' k : ℤ, if k ∈ s then (0 : ℝ) else
          Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
            b * ((k : ℝ) - t / (2 * Real.pi)))) := by
    intro b s γ hγ
    rw [div_eq_mul_inv, ← Real.exp_neg, ← tsum_mul_right]
    have hrew : ∀ k : ℤ,
        Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 + b * ((k : ℝ) - t / (2 * Real.pi))) *
          Real.exp (-(-γ * x0 ^ 2)) =
        Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          b * ((k : ℝ) - t / (2 * Real.pi))) := by
      intro k; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hrew]
    have hsum : Summable (fun k : ℤ =>
        Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          b * ((k : ℝ) - t / (2 * Real.pi)))) := by
      have h0 := (summable_real_dual hγ t b).mul_right (Real.exp (-(-γ * x0 ^ 2)))
      exact h0.congr hrew
    have hfin : Summable (fun k : ℤ => if k ∈ s then
        Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          b * ((k : ℝ) - t / (2 * Real.pi))) else 0) :=
      summable_of_ne_finset_zero (s := s) (fun k hk => by simp [hk])
    have htail : Summable (fun k : ℤ => if k ∈ s then (0 : ℝ) else
        Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          b * ((k : ℝ) - t / (2 * Real.pi)))) := by
      refine hsum.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    have hadd : (fun k : ℤ => Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
          b * ((k : ℝ) - t / (2 * Real.pi)))) =
        fun k => (if k ∈ s then Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
            b * ((k : ℝ) - t / (2 * Real.pi))) else 0) +
          (if k ∈ s then (0 : ℝ) else Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
            b * ((k : ℝ) - t / (2 * Real.pi)))) := by
      ext k; split_ifs <;> ring
    rw [hadd, hfin.tsum_add htail, tsum_eq_sum (s := s) (fun k hk => by simp [hk])]
    congr 1
    refine Finset.sum_congr rfl fun k hk => by simp [hk]
  by_cases hodd : reducedAngle t = -Real.pi
  · simp only [hodd, ↓reduceIte]
    let s : Finset ℤ := {k0, k0 - 1}
    have hx0_val : x0 = 1 / 2 := by rw [hx0, hodd]; field_simp [Real.pi_ne_zero]
    have hx1_val : ((k0 - 1 : ℤ) : ℝ) - t / (2 * Real.pi) = -(1 / 2) := by
      have : ((k0 - 1 : ℤ) : ℝ) - t / (2 * Real.pi) = x0 - 1 := by dsimp only [x0]; push_cast; ring
      rw [this, hx0_val]; ring
    have hbound : ∀ k : ℤ, k ∉ s →
        1 ≤ (k - k0).natAbs ∧
        ((k - k0).natAbs : ℝ) * 1 ≤ ((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2 := by
      intro k hks
      have hne0 : k ≠ k0 := fun h => hks (by simp [s, h])
      have hne1 : k ≠ k0 - 1 := fun h => hks (by simp [s, h])
      have hm_ne0 : k - k0 ≠ 0 := by omega
      have hsub : (k : ℝ) - t / (2 * Real.pi) = ((k - k0 : ℤ) : ℝ) + 1 / 2 := by
        have : (k : ℝ) - t / (2 * Real.pi) = ((k - k0 : ℤ) : ℝ) + x0 := by
          dsimp only [x0]; push_cast; ring
        rw [this, hx0_val]
      rw [hsub, hx0_val]
      refine ⟨Int.natAbs_pos.mpr hm_ne0, ?_⟩
      have hid : (((k - k0 : ℤ) : ℝ) + 1 / 2) ^ 2 - (1 / 2) ^ 2 =
          ((k - k0 : ℤ) : ℝ) * (((k - k0 : ℤ) : ℝ) + 1) := by ring
      rw [hid, mul_one]
      by_cases hpos : 0 < k - k0
      · have h1 : (1 : ℝ) ≤ ((k - k0 : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - k0)
        have habs : ((k - k0).natAbs : ℝ) = ((k - k0 : ℤ) : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
        rw [habs]; nlinarith
      · have h2 : k - k0 ≤ -2 := by omega
        have hle : ((k - k0 : ℤ) : ℝ) ≤ -2 := by exact_mod_cast h2
        have habs : ((k - k0).natAbs : ℝ) = -((k - k0 : ℤ) : ℝ) := by
          have hZ : ((k - k0).natAbs : ℤ) = -(k - k0) := Int.ofNat_natAbs_of_nonpos (by omega)
          have hR : (((k - k0).natAbs : ℤ) : ℝ) = ((-(k - k0) : ℤ) : ℝ) := by exact_mod_cast hZ
          simpa using hR
        rw [habs]; nlinarith
    have hnum_tail := tendsto_real_dual_tail_zero t a k0 s zero_lt_one hbound
    have hden_tail := tendsto_real_dual_tail_zero t 0 k0 s zero_lt_one hbound
    have hnum_lim : Tendsto (fun γ : ℝ =>
        (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 + a * ((k : ℝ) - t / (2 * Real.pi)))) /
          Real.exp (-γ * x0 ^ 2))
        atTop (𝓝 (2 * Real.cosh (a / 2))) := by
      have hev : ∀ᶠ γ : ℝ in atTop,
          (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 + a * ((k : ℝ) - t / (2 * Real.pi)))) /
            Real.exp (-γ * x0 ^ 2) =
          2 * Real.cosh (a / 2) +
            (∑' k : ℤ, if k ∈ s then (0 : ℝ) else
              Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
                a * ((k : ℝ) - t / (2 * Real.pi)))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
        rw [hsplit a s hγ]
        congr 1
        have hne_pair : k0 ≠ k0 - 1 := by omega
        dsimp only [s]
        rw [Finset.sum_pair hne_pair]
        have h1 : ((k0 : ℝ) - t / (2 * Real.pi)) = x0 := rfl
        rw [h1, sub_self, mul_zero, zero_add, hx0_val, hx1_val]
        norm_num [Real.cosh_eq]; ring
      refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      simpa using tendsto_const_nhds.add hnum_tail
    have hden_lim : Tendsto (fun γ : ℝ =>
        (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2)) /
          Real.exp (-γ * x0 ^ 2))
        atTop (𝓝 2) := by
      have hev : ∀ᶠ γ : ℝ in atTop,
          (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2)) /
            Real.exp (-γ * x0 ^ 2) =
          2 + (∑' k : ℤ, if k ∈ s then (0 : ℝ) else
              Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
                0 * ((k : ℝ) - t / (2 * Real.pi)))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
        have hsp := hsplit 0 s hγ
        simp only [zero_mul, add_zero] at hsp
        rw [hsp]
        simp only [zero_mul, add_zero]
        congr 1
        have hne_pair : k0 ≠ k0 - 1 := by omega
        dsimp only [s]
        rw [Finset.sum_pair hne_pair]
        have h1 : ((k0 : ℝ) - t / (2 * Real.pi)) = x0 := rfl
        rw [h1, sub_self, mul_zero, Real.exp_zero, hx1_val, hx0_val]
        norm_num
      refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      simpa using tendsto_const_nhds.add hden_tail
    have hdiv := hnum_lim.div hden_lim (by norm_num : (2 : ℝ) ≠ 0)
    have hsimp : 2 * Real.cosh (a / 2) / 2 = Real.cosh (a / 2) := by ring
    rw [hsimp] at hdiv
    refine hdiv.congr fun γ => ?_
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (Real.exp_pos _).ne' _ _
  · simp only [hodd, ↓reduceIte]
    let s : Finset ℤ := {k0}
    have hIco := reducedAngle_mem_Ico t
    have hlo : -Real.pi < reducedAngle t := lt_of_le_of_ne hIco.1 (Ne.symm hodd)
    have hhi : reducedAngle t < Real.pi := hIco.2
    have hx0_abs : |x0| < 1 / 2 := by
      rw [hx0, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
      have : |reducedAngle t| < Real.pi := abs_lt.mpr ⟨hlo, hhi⟩
      linarith
    let gap : ℝ := 1 - 2 * |x0|
    have hgap : 0 < gap := by dsimp only [gap]; linarith
    have hbound : ∀ k : ℤ, k ∉ s →
        1 ≤ (k - k0).natAbs ∧
        ((k - k0).natAbs : ℝ) * gap ≤ ((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2 := by
      intro k hks
      have hne0 : k ≠ k0 := fun h => hks (by simp [s, h])
      have hm_ne0 : k - k0 ≠ 0 := by omega
      have hk1 : 1 ≤ (k - k0).natAbs := Int.natAbs_pos.mpr hm_ne0
      refine ⟨hk1, ?_⟩
      have hsub : (k : ℝ) - t / (2 * Real.pi) = ((k - k0 : ℤ) : ℝ) + x0 := by
        dsimp only [x0]; push_cast; ring
      rw [hsub]
      have hid : (((k - k0 : ℤ) : ℝ) + x0) ^ 2 - x0 ^ 2 =
          ((k - k0 : ℤ) : ℝ) ^ 2 + 2 * ((k - k0 : ℤ) : ℝ) * x0 := by ring
      rw [hid]
      have hsq : ((k - k0 : ℤ) : ℝ) ^ 2 = ((k - k0).natAbs : ℝ) ^ 2 := by
        rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
      have hcross : -2 * ((k - k0).natAbs : ℝ) * |x0| ≤ 2 * ((k - k0 : ℤ) : ℝ) * x0 := by
        have h1 : |((k - k0 : ℤ) : ℝ) * x0| = ((k - k0).natAbs : ℝ) * |x0| := by
          rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
        have h2 := neg_abs_le (((k - k0 : ℤ) : ℝ) * x0)
        linarith
      have hna1 : (1 : ℝ) ≤ ((k - k0).natAbs : ℝ) := by exact_mod_cast hk1
      dsimp only [gap]
      nlinarith
    have hnum_tail := tendsto_real_dual_tail_zero t a k0 s hgap hbound
    have hden_tail := tendsto_real_dual_tail_zero t 0 k0 s hgap hbound
    have hnum_lim : Tendsto (fun γ : ℝ =>
        (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 + a * ((k : ℝ) - t / (2 * Real.pi)))) /
          Real.exp (-γ * x0 ^ 2))
        atTop (𝓝 (Real.exp (-a * reducedAngle t / (2 * Real.pi)))) := by
      have hev : ∀ᶠ γ : ℝ in atTop,
          (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 + a * ((k : ℝ) - t / (2 * Real.pi)))) /
            Real.exp (-γ * x0 ^ 2) =
          Real.exp (-a * reducedAngle t / (2 * Real.pi)) +
            (∑' k : ℤ, if k ∈ s then (0 : ℝ) else
              Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
                a * ((k : ℝ) - t / (2 * Real.pi)))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
        rw [hsplit a s hγ]
        congr 1
        dsimp only [s]
        rw [Finset.sum_singleton]
        have h1 : ((k0 : ℝ) - t / (2 * Real.pi)) = x0 := rfl
        rw [h1, sub_self, mul_zero, zero_add, hx0]
        congr 1; ring
      refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      simpa using tendsto_const_nhds.add hnum_tail
    have hden_lim : Tendsto (fun γ : ℝ =>
        (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2)) /
          Real.exp (-γ * x0 ^ 2))
        atTop (𝓝 1) := by
      have hev : ∀ᶠ γ : ℝ in atTop,
          (∑' k : ℤ, Real.exp (-γ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2)) /
            Real.exp (-γ * x0 ^ 2) =
          1 + (∑' k : ℤ, if k ∈ s then (0 : ℝ) else
              Real.exp (-γ * (((k : ℝ) - t / (2 * Real.pi)) ^ 2 - x0 ^ 2) +
                0 * ((k : ℝ) - t / (2 * Real.pi)))) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
        have hsp := hsplit 0 s hγ
        simp only [zero_mul, add_zero] at hsp
        rw [hsp]
        simp only [zero_mul, add_zero]
        congr 1
        dsimp only [s]
        rw [Finset.sum_singleton]
        have h1 : ((k0 : ℝ) - t / (2 * Real.pi)) = x0 := rfl
        rw [h1, sub_self, mul_zero, Real.exp_zero]
      refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      simpa using tendsto_const_nhds.add hden_tail
    have hdiv := hnum_lim.div hden_lim one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr fun γ => ?_
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (Real.exp_pos _).ne' _ _

/-- **Part (1) Main Theorem — Exact `P → ∞` limit of `boundaryWindowExp` for every `β > 0, μ > 0`, and
`t : ℝ`:** completely independent of `μ > 0`, `2 π`-periodic in `t`, equaling
`exp(-S₂/(2β) - S₁ t̃/(2πβ))` on `t̃ = reducedAngle t ∈ (-π, π)` and
`exp(-S₂/(2β)) cosh(S₁/(2β))` at every `t ∈ π + 2 π ℤ`. -/
theorem tendsto_boundaryWindowExp_atTop (W : ℕ) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (t : ℝ) (c : Fin W → ℝ) :
    Tendsto (fun P : ℕ => boundaryWindowExp W P β μ t c) atTop (𝓝 (boundaryWindowLimit β t c)) := by
  have hγ : Tendsto (fun P : ℕ => dualGamma P β μ) atTop atTop := by
    have h1 : Tendsto (fun P : ℕ => (P : ℝ) / (2 * β)) atTop atTop :=
      Tendsto.atTop_div_const (by positivity : 0 < 2 * β) tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun P : ℕ => (P : ℝ) / (2 * β) + 1 / (2 * μ)) atTop atTop :=
      h1.atTop_add tendsto_const_nhds
    refine h2.congr fun P => ?_
    unfold dualGamma; ring
  have hratio : Tendsto (fun P : ℕ =>
      (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
          (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
        (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2)))
      atTop
      (𝓝 (if reducedAngle t = -Real.pi then Real.cosh (cSumR c / β / 2)
          else Real.exp (-(cSumR c / β) * reducedAngle t / (2 * Real.pi)))) :=
    (tendsto_real_dual_ratio_atTop t (cSumR c / β)).comp hγ
  have hmul : Tendsto (fun P : ℕ =>
      Real.exp (-cSqSumR c / (2 * β)) *
        ((∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
          (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))))
      atTop
      (𝓝 (Real.exp (-cSqSumR c / (2 * β)) *
        (if reducedAngle t = -Real.pi then Real.cosh (cSumR c / β / 2)
         else Real.exp (-(cSumR c / β) * reducedAngle t / (2 * Real.pi))))) :=
    hratio.const_mul _
  have hlim_eq : ((Real.exp (-cSqSumR c / (2 * β)) *
      (if reducedAngle t = -Real.pi then Real.cosh (cSumR c / β / 2)
       else Real.exp (-(cSumR c / β) * reducedAngle t / (2 * Real.pi))) : ℝ) : ℂ) =
      boundaryWindowLimit β t c := by
    unfold boundaryWindowLimit
    split_ifs
    · apply congrArg Complex.ofReal
      apply congrArg (Real.exp (-cSqSumR c / (2 * β)) * ·)
      apply congrArg Real.cosh; ring
    · apply congrArg Complex.ofReal; rw [← Real.exp_add]; apply congrArg Real.exp; ring
  have hC : Tendsto (fun P : ℕ =>
      ((Real.exp (-cSqSumR c / (2 * β)) *
        ((∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
          (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))) : ℝ) : ℂ))
      atTop (𝓝 (boundaryWindowLimit β t c)) := by
    rw [← hlim_eq]
    exact (Complex.continuous_ofReal.tendsto _).comp hmul
  refine hC.congr' ?_
  filter_upwards [eventually_ge_atTop W] with P hWP
  exact (boundaryWindowExp_eq_dual hWP hβ hμ t c).symm

/-- Explicit interior-branch corollary (`β > 0, μ > 0, t = 2 π k + t̃, -π < t̃ < π`). -/
theorem tendsto_boundaryWindowExp_atTop_of_mem_Ioo (W : ℕ) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    {t : ℝ} {k : ℤ} (hlo : -Real.pi < t - 2 * Real.pi * (k : ℝ))
    (hhi : t - 2 * Real.pi * (k : ℝ) < Real.pi) (c : Fin W → ℝ) :
    Tendsto (fun P : ℕ => boundaryWindowExp W P β μ t c) atTop
      (𝓝 ((Real.exp (-cSqSumR c / (2 * β) -
        cSumR c * (t - 2 * Real.pi * (k : ℝ)) / (2 * Real.pi * β)) : ℝ) : ℂ)) := by
  rw [← boundaryWindowLimit_of_mem_Ioo β hlo hhi c]
  exact tendsto_boundaryWindowExp_atTop W hβ hμ t c

/-- Explicit degenerate odd-`π` corollary (`β > 0, μ > 0, t = (2 m + 1) π`). -/
theorem tendsto_boundaryWindowExp_atTop_odd_pi (W : ℕ) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (m : ℤ) (c : Fin W → ℝ) :
    Tendsto (fun P : ℕ => boundaryWindowExp W P β μ ((2 * (m : ℝ) + 1) * Real.pi) c) atTop
      (𝓝 ((Real.exp (-cSqSumR c / (2 * β)) * Real.cosh (cSumR c / (2 * β)) : ℝ) : ℂ)) := by
  rw [← boundaryWindowLimit_of_odd_pi β m c]
  exact tendsto_boundaryWindowExp_atTop W hβ hμ _ c

/-- **Jump discontinuity of `boundaryWindowLimit` at every `t = (2 m + 1) π` when `β > 0` and `cSumR c ≠ 0`:**
the left and right limits are `exp(-S₂/(2β) ∓ S₁/(2β))`, strictly distinct (with right-minus-left
difference `2 exp(-S₂/(2β)) sinh(S₁/(2β))`), the value at `(2 m + 1) π` is their exact midpoint,
and the limit function is not continuous at `(2 m + 1) π`. -/
theorem boundaryWindowLimit_jump_at_odd_pi {W : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℤ)
    {c : Fin W → ℝ} (hS1 : cSumR c ≠ 0) :
    Tendsto (fun t : ℝ => boundaryWindowLimit β t c)
      (𝓝[<] ((2 * (m : ℝ) + 1) * Real.pi))
      (𝓝 ((Real.exp (-cSqSumR c / (2 * β) - cSumR c / (2 * β)) : ℝ) : ℂ)) ∧
    Tendsto (fun t : ℝ => boundaryWindowLimit β t c)
      (𝓝[>] ((2 * (m : ℝ) + 1) * Real.pi))
      (𝓝 ((Real.exp (-cSqSumR c / (2 * β) + cSumR c / (2 * β)) : ℝ) : ℂ)) ∧
    ((Real.exp (-cSqSumR c / (2 * β) - cSumR c / (2 * β)) : ℝ) : ℂ) ≠
      ((Real.exp (-cSqSumR c / (2 * β) + cSumR c / (2 * β)) : ℝ) : ℂ) ∧
    boundaryWindowLimit β ((2 * (m : ℝ) + 1) * Real.pi) c =
      (((Real.exp (-cSqSumR c / (2 * β) - cSumR c / (2 * β)) : ℝ) : ℂ) +
        ((Real.exp (-cSqSumR c / (2 * β) + cSumR c / (2 * β)) : ℝ) : ℂ)) / 2 ∧
    ¬ ContinuousAt (fun t : ℝ => boundaryWindowLimit β t c) ((2 * (m : ℝ) + 1) * Real.pi) := by
  let t0 : ℝ := (2 * (m : ℝ) + 1) * Real.pi
  have hleft : Tendsto (fun t : ℝ => boundaryWindowLimit β t c) (𝓝[<] t0)
      (𝓝 ((Real.exp (-cSqSumR c / (2 * β) - cSumR c / (2 * β)) : ℝ) : ℂ)) := by
    have hcont : Continuous (fun t : ℝ =>
        ((Real.exp (-cSqSumR c / (2 * β) -
          cSumR c * (t - 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β)) : ℝ) : ℂ)) := by fun_prop
    have hval : ((Real.exp (-cSqSumR c / (2 * β) -
          cSumR c * (t0 - 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β)) : ℝ) : ℂ) =
        ((Real.exp (-cSqSumR c / (2 * β) - cSumR c / (2 * β)) : ℝ) : ℂ) := by
      congr 2; dsimp only [t0]
      have hsub : (2 * (m : ℝ) + 1) * Real.pi - 2 * Real.pi * (m : ℝ) = Real.pi := by ring
      rw [hsub]; field_simp [Real.pi_ne_zero, hβ.ne']
    have htend : Tendsto (fun t : ℝ =>
        ((Real.exp (-cSqSumR c / (2 * β) -
          cSumR c * (t - 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β)) : ℝ) : ℂ))
        (𝓝[<] t0) (𝓝 ((Real.exp (-cSqSumR c / (2 * β) - cSumR c / (2 * β)) : ℝ) : ℂ)) := by
      rw [← hval]
      exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    have hmem : Set.Ioo (t0 - 2 * Real.pi) t0 ∈ 𝓝[<] t0 :=
      Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with t ht
    have hlo : -Real.pi < t - 2 * Real.pi * (m : ℝ) := by dsimp only [t0] at ht; linarith [ht.1]
    have hhi : t - 2 * Real.pi * (m : ℝ) < Real.pi := by dsimp only [t0] at ht; linarith [ht.2]
    exact (boundaryWindowLimit_of_mem_Ioo β hlo hhi c).symm
  have hright : Tendsto (fun t : ℝ => boundaryWindowLimit β t c) (𝓝[>] t0)
      (𝓝 ((Real.exp (-cSqSumR c / (2 * β) + cSumR c / (2 * β)) : ℝ) : ℂ)) := by
    have hcont : Continuous (fun t : ℝ =>
        ((Real.exp (-cSqSumR c / (2 * β) -
          cSumR c * (t - 2 * Real.pi * ((m + 1 : ℤ) : ℝ)) / (2 * Real.pi * β)) : ℝ) : ℂ)) := by fun_prop
    have hval : ((Real.exp (-cSqSumR c / (2 * β) -
          cSumR c * (t0 - 2 * Real.pi * ((m + 1 : ℤ) : ℝ)) / (2 * Real.pi * β)) : ℝ) : ℂ) =
        ((Real.exp (-cSqSumR c / (2 * β) + cSumR c / (2 * β)) : ℝ) : ℂ) := by
      congr 2; dsimp only [t0]
      have hsub : (2 * (m : ℝ) + 1) * Real.pi - 2 * Real.pi * ((m + 1 : ℤ) : ℝ) = -Real.pi := by
        push_cast; ring
      rw [hsub]; field_simp [Real.pi_ne_zero, hβ.ne']; ring
    have htend : Tendsto (fun t : ℝ =>
        ((Real.exp (-cSqSumR c / (2 * β) -
          cSumR c * (t - 2 * Real.pi * ((m + 1 : ℤ) : ℝ)) / (2 * Real.pi * β)) : ℝ) : ℂ))
        (𝓝[>] t0) (𝓝 ((Real.exp (-cSqSumR c / (2 * β) + cSumR c / (2 * β)) : ℝ) : ℂ)) := by
      rw [← hval]
      exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    have hmem : Set.Ioo t0 (t0 + 2 * Real.pi) ∈ 𝓝[>] t0 :=
      Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
    filter_upwards [hmem] with t ht
    have hlo : -Real.pi < t - 2 * Real.pi * ((m + 1 : ℤ) : ℝ) := by
      dsimp only [t0] at ht; push_cast; linarith [ht.1]
    have hhi : t - 2 * Real.pi * ((m + 1 : ℤ) : ℝ) < Real.pi := by
      dsimp only [t0] at ht; push_cast; linarith [ht.2]
    exact (boundaryWindowLimit_of_mem_Ioo β hlo hhi c).symm
  have hne : ((Real.exp (-cSqSumR c / (2 * β) - cSumR c / (2 * β)) : ℝ) : ℂ) ≠
      ((Real.exp (-cSqSumR c / (2 * β) + cSumR c / (2 * β)) : ℝ) : ℂ) := by
    intro heq
    have hR := Real.exp_injective (Complex.ofReal_injective heq)
    have h0 : cSumR c / (2 * β) = 0 := by linarith
    exact hS1 ((div_eq_zero_iff.mp h0).resolve_right (by positivity))
  have hmid : boundaryWindowLimit β t0 c =
      (((Real.exp (-cSqSumR c / (2 * β) - cSumR c / (2 * β)) : ℝ) : ℂ) +
        ((Real.exp (-cSqSumR c / (2 * β) + cSumR c / (2 * β)) : ℝ) : ℂ)) / 2 := by
    dsimp only [t0]
    rw [boundaryWindowLimit_of_odd_pi β m c, ← Complex.ofReal_add,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div]
    congr 1
    rw [Real.cosh_eq, Real.exp_sub, Real.exp_add, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']; ring
  have hnotcont : ¬ ContinuousAt (fun t : ℝ => boundaryWindowLimit β t c) t0 := by
    intro hcont
    have h1 := tendsto_nhds_unique hleft (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    have h2 := tendsto_nhds_unique hright (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    exact hne (h1.trans h2.symm)
  exact ⟨hleft, hright, hne, hmid, hnotcont⟩

/-- **Small-`μ` limit (`μ → 0⁺`) at any fixed finite `P ≥ W` and `β > 0`:**
because `dualGamma P β μ = 1/(2μ) + P/(2β) → +∞` as `μ → 0⁺`, taking `μ → 0⁺` *after* summing
over `n` produces the exact same limit `boundaryWindowLimit β t c` already at finite `P`. -/
theorem tendsto_boundaryWindowExp_mu_zero {W P : ℕ} (hWP : W ≤ P) {β : ℝ} (hβ : 0 < β)
    (t : ℝ) (c : Fin W → ℝ) :
    Tendsto (fun μ : ℝ => boundaryWindowExp W P β μ t c) (𝓝[>] 0)
      (𝓝 (boundaryWindowLimit β t c)) := by
  have hγ : Tendsto (fun μ : ℝ => dualGamma P β μ) (𝓝[>] 0) atTop := by
    unfold dualGamma
    have h2μ : Tendsto (fun μ : ℝ => 2 * μ) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun μ : ℝ => (2 : ℝ) * μ) := continuous_const.mul continuous_id
        have h0 : (2 : ℝ) * 0 = 0 := by norm_num
        simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with μ hμ
        change 0 < 2 * μ
        have hμ0 : 0 < μ := hμ
        linarith
    have hinv : Tendsto (fun μ : ℝ => 1 / (2 * μ)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun μ : ℝ => (2 * μ)⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp h2μ
      refine h1.congr fun μ => ?_
      rw [one_div]
    exact hinv.atTop_add tendsto_const_nhds
  have hratio : Tendsto (fun μ : ℝ =>
      (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
          (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
        (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2)))
      (𝓝[>] 0)
      (𝓝 (if reducedAngle t = -Real.pi then Real.cosh (cSumR c / β / 2)
          else Real.exp (-(cSumR c / β) * reducedAngle t / (2 * Real.pi)))) :=
    (tendsto_real_dual_ratio_atTop t (cSumR c / β)).comp hγ
  have hmul : Tendsto (fun μ : ℝ =>
      Real.exp (-cSqSumR c / (2 * β)) *
        ((∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
          (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))))
      (𝓝[>] 0)
      (𝓝 (Real.exp (-cSqSumR c / (2 * β)) *
        (if reducedAngle t = -Real.pi then Real.cosh (cSumR c / β / 2)
         else Real.exp (-(cSumR c / β) * reducedAngle t / (2 * Real.pi))))) :=
    hratio.const_mul _
  have hlim_eq : ((Real.exp (-cSqSumR c / (2 * β)) *
      (if reducedAngle t = -Real.pi then Real.cosh (cSumR c / β / 2)
       else Real.exp (-(cSumR c / β) * reducedAngle t / (2 * Real.pi))) : ℝ) : ℂ) =
      boundaryWindowLimit β t c := by
    unfold boundaryWindowLimit
    split_ifs
    · apply congrArg Complex.ofReal
      apply congrArg (Real.exp (-cSqSumR c / (2 * β)) * ·)
      apply congrArg Real.cosh; ring
    · apply congrArg Complex.ofReal; rw [← Real.exp_add]; apply congrArg Real.exp; ring
  have hC : Tendsto (fun μ : ℝ =>
      ((Real.exp (-cSqSumR c / (2 * β)) *
        ((∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
          (∑' k : ℤ, Real.exp (-dualGamma P β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (boundaryWindowLimit β t c)) := by
    rw [← hlim_eq]
    exact (Complex.continuous_ofReal.tendsto _).comp hmul
  refine hC.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  exact (boundaryWindowExp_eq_dual hWP hβ hμ t c).symm

/-- **Boundary-of-parameter-range failure (`μ = 0` set before summing over `n`, for `W ≤ P, β > 0`):**
at `μ = 0`, `fixedSectorInt W P β 0 n c` is independent of `n` and nonzero, so the sector sum
`∑' n : ℤ, exp(i t n) * Z_P(n; c)` fails to converge (`¬ Summable`) for every `t : ℝ` and `c`. -/
theorem not_summable_boundarySector_mu_zero {W P : ℕ} (hWP : W ≤ P) {β : ℝ} (hβ : 0 < β)
    (t : ℝ) (c : Fin W → ℝ) :
    ¬ Summable (fun n : ℤ => Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * fixedSectorInt W P β 0 n c) := by
  have hval : ∀ n : ℤ, fixedSectorInt W P β 0 n c =
      (((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ))) := by
    intro n
    unfold fixedSectorInt windowExpObs
    have hrew : ∀ x : Fin P → ℝ,
        Complex.exp (Complex.I * ∑ p : Fin P, ((padCoupling W P c p : ℝ) : ℂ) * (x p : ℂ)) *
          ((Real.exp (-(β / 2) * ∑ p : Fin P, (x p) ^ 2 -
            (0 / 2) * (totalFlux x - 2 * Real.pi * (n : ℝ)) ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(((β / 2 : ℝ) : ℂ)) * ∑ p : Fin P, (x p : ℂ) ^ 2 +
          ∑ p : Fin P, (Complex.I * ((padCoupling W P c p : ℝ) : ℂ)) * (x p : ℂ)) := by
      intro x
      simp only [zero_div, zero_mul, sub_zero, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; rw [Finset.mul_sum]; push_cast; ring
    simp_rw [hrew]
    have hβ_re : 0 < (((β / 2 : ℝ) : ℂ)).re := by simp only [Complex.ofReal_re]; positivity
    rw [GaussianFourier.integral_cexp_neg_mul_sum_add hβ_re]
    have hcard : (Fintype.card (Fin P) : ℂ) = (P : ℂ) := by simp
    rw [hcard]
    have hcpow : ((Real.pi : ℂ) / (((β / 2 : ℝ) : ℂ))) ^ ((P : ℂ) / 2) =
        (((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ) := by
      have hdiv : (Real.pi : ℂ) / (((β / 2 : ℝ) : ℂ)) = (((2 * Real.pi / β : ℝ) : ℂ)) := by
        push_cast; field_simp [hβ.ne']
      rw [hdiv, show (P : ℂ) / 2 = (((P : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity)]
    rw [hcpow]
    congr 2
    have hsq : (∑ p : Fin P, (Complex.I * ((padCoupling W P c p : ℝ) : ℂ)) ^ 2) = -((cSqSumR c : ℂ)) := by
      have hterm : ∀ p : Fin P, (Complex.I * ((padCoupling W P c p : ℝ) : ℂ)) ^ 2 =
          -((((padCoupling W P c p) ^ 2 : ℝ) : ℂ)) := by
        intro p; rw [mul_pow, Complex.I_sq]; push_cast; ring
      simp_rw [hterm, Finset.sum_neg_distrib, ← Complex.ofReal_sum, sum_padCoupling_sq hWP c]
    rw [hsq]
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    push_cast; field_simp [hβC]; ring
  intro hsum
  have hzero := hsum.tendsto_cofinite_zero
  have hnorm_lim : Tendsto (fun n : ℤ =>
      ‖Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * fixedSectorInt W P β 0 n c‖)
      cofinite (𝓝 0) := by
    simpa using hzero.norm
  have hconst_pos : 0 < (2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.exp (-cSqSumR c / (2 * β)) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hnorm_eq : ∀ n : ℤ,
      ‖Complex.exp (Complex.I * (t : ℂ) * (n : ℂ)) * fixedSectorInt W P β 0 n c‖ =
        (2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.exp (-cSqSumR c / (2 * β)) := by
    intro n
    rw [hval n, norm_mul, norm_mul]
    have hph : ‖Complex.exp (Complex.I * (t : ℂ) * (n : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hpow : ‖(((2 * Real.pi / β : ℝ) ^ ((P : ℝ) / 2) : ℝ) : ℂ)‖ =
        (2 * Real.pi / β) ^ ((P : ℝ) / 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos (by positivity) _).le]
    have hexp : ‖Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)))‖ =
        Real.exp (-cSqSumR c / (2 * β)) := by
      have harg : -((cSqSumR c : ℂ)) / (2 * (β : ℂ)) = (((-cSqSumR c / (2 * β) : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [harg, Complex.norm_exp_ofReal]
    rw [hph, hpow, hexp, one_mul]
  simp_rw [hnorm_eq] at hnorm_lim
  have heq : (2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.exp (-cSqSumR c / (2 * β)) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hnorm_lim
  linarith

/-- Real dual-ratio form of `T001_165.EWindowFull W P2 β t (expObs (imagCoupling c))`
(`1 ≤ W, 1 ≤ P2, β > 0`), corresponding to the hard-constraint (`μ → ∞`) dual stiffness
`(W + P2) / (2 β)`. -/
lemma EWindowFull_eq_real_dual {W P2 : ℕ} (hW : 1 ≤ W) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) (c : Fin W → ℝ) :
    EWindowFull W P2 β t (expObs (imagCoupling c)) =
      ((Real.exp (-cSqSumR c / (2 * β)) *
        ((∑' k : ℤ, Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
          (∑' k : ℤ, Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))) : ℝ) : ℂ) := by
  unfold EWindowFull
  have h1 : (fun _ : Fin W → ℝ => (1 : ℂ)) = expObs (fun _ : Fin W => (0 : ℂ)) := by
    ext x; unfold expObs; simp
  rw [ZWindowFull_expObs_eq_dual hW hP2 hβ t (imagCoupling c),
    h1, ZWindowFull_expObs_eq_dual hW hP2 hβ t (fun _ => 0)]
  have hc0 : cSum (fun _ : Fin W => (0 : ℂ)) = 0 := by unfold cSum; simp
  have hc0sq : cSqSum (fun _ : Fin W => (0 : ℂ)) = 0 := by unfold cSqSum; simp
  rw [hc0, hc0sq, cSum_imagCoupling, cSqSum_imagCoupling]
  have hpre_ne : (((1 / Real.sqrt (2 * Real.pi * β)) ^ (W + P2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) (W + P2)).ne'
  have hnum_rew : (∑' k : ℤ, ((villainMode β k t) ^ (W + P2) : ℂ) *
      Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) -
        Complex.I * (Complex.I * (cSumR c : ℂ) / (β : ℂ)) * (((k : ℝ) - t / (2 * Real.pi) : ℝ) : ℂ))) =
      (((1 / Real.sqrt (2 * Real.pi * β)) ^ (W + P2) : ℝ) : ℂ) *
        (((Real.exp (-cSqSumR c / (2 * β)) *
          ∑' k : ℤ, Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi))) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_tsum, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold villainMode
    rw [← Complex.ofReal_pow, mul_pow, ← Real.exp_natCast_mul, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_exp, Complex.ofReal_exp,
      mul_assoc _ (Complex.exp _) (Complex.exp _), mul_assoc _ (Complex.exp _) (Complex.exp _),
      ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg ((((1 / Real.sqrt (2 * Real.pi * β)) ^ (W + P2) : ℝ) : ℂ) * ·)
    apply congrArg Complex.exp
    have hII : Complex.I * (Complex.I * (cSumR c : ℂ) / (β : ℂ)) = -((cSumR c : ℂ)) / (β : ℂ) := by
      rw [mul_div_assoc', ← mul_assoc, Complex.I_mul_I]; ring
    rw [hII]
    have hR : ((W + P2 : ℕ) : ℝ) * (-(1 / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2) +
        (-cSqSumR c / (2 * β) - (-cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi))) =
        -cSqSumR c / (2 * β) +
          (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi))) := by
      ring
    exact_mod_cast hR
  have hden_rew : (∑' k : ℤ, ((villainMode β k t) ^ (W + P2) : ℂ) *
      Complex.exp (0 / (2 * (β : ℂ)) - Complex.I * (0 / (β : ℂ)) * (((k : ℝ) - t / (2 * Real.pi) : ℝ) : ℂ))) =
      (((1 / Real.sqrt (2 * Real.pi * β)) ^ (W + P2) : ℝ) : ℂ) *
        ((∑' k : ℤ, Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [zero_div, mul_zero, zero_mul, sub_zero, Complex.exp_zero, mul_one]
    unfold villainMode
    rw [← Complex.ofReal_pow, mul_pow, ← Real.exp_natCast_mul, Complex.ofReal_mul]
    apply congrArg ((((1 / Real.sqrt (2 * Real.pi * β)) ^ (W + P2) : ℝ) : ℂ) * ·)
    apply congrArg Complex.ofReal; apply congrArg Real.exp; ring
  rw [hnum_rew, hden_rew, mul_div_mul_left _ _ hpre_ne, ← Complex.ofReal_div]
  apply congrArg Complex.ofReal; rw [mul_div_assoc]

/-- **Hard-constraint limit (`μ → ∞`) at fixed `W ≥ 1, P2 ≥ 1, β > 0` (`P = W + P2`):**
`boundaryWindowExp W (W + P2) β μ t c` converges to `T001_165.EWindowFull W P2 β t (expObs (imagCoupling c))`,
the periodic Villain expectation with exact total-flux constraint `F(x) = 2 π n`. -/
theorem tendsto_boundaryWindowExp_mu_top {W P2 : ℕ} (hW : 1 ≤ W) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) (t : ℝ) (c : Fin W → ℝ) :
    Tendsto (fun μ : ℝ => boundaryWindowExp W (W + P2) β μ t c) atTop
      (𝓝 (EWindowFull W P2 β t (expObs (imagCoupling c)))) := by
  have hPpos : (0 : ℝ) < (W + P2 : ℕ) := by exact_mod_cast (by omega : 0 < W + P2)
  have hWP : W ≤ W + P2 := Nat.le_add_right W P2
  have hγ0 : 0 < ((W + P2 : ℕ) : ℝ) / (2 * β) := by positivity
  have htsum_lim : ∀ a : ℝ,
      Tendsto (fun μ : ℝ =>
        ∑' k : ℤ, Real.exp (-dualGamma (W + P2) β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
          a * ((k : ℝ) - t / (2 * Real.pi))))
        atTop
        (𝓝 (∑' k : ℤ, Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
          a * ((k : ℝ) - t / (2 * Real.pi))))) := by
    intro a
    let bound : ℤ → ℝ := fun k =>
      Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
        a * ((k : ℝ) - t / (2 * Real.pi)))
    have hbound_sum : Summable bound := summable_real_dual hγ0 t a
    refine tendsto_tsum_of_dominated_convergence (bound := bound) hbound_sum ?_ ?_
    · intro k
      have hγ_lim : Tendsto (fun μ : ℝ => dualGamma (W + P2) β μ) atTop
          (𝓝 (((W + P2 : ℕ) : ℝ) / (2 * β))) := by
        unfold dualGamma
        have h1 : Tendsto (fun μ : ℝ => 1 / (2 * μ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop two_pos tendsto_id)
        simpa using h1.add tendsto_const_nhds
      have harg : Tendsto (fun μ : ℝ =>
          -dualGamma (W + P2) β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            a * ((k : ℝ) - t / (2 * Real.pi)))
          atTop
          (𝓝 (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            a * ((k : ℝ) - t / (2 * Real.pi)))) :=
        (hγ_lim.neg.mul_const _).add tendsto_const_nhds
      exact Real.continuous_exp.continuousAt.tendsto.comp harg
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ k
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      dsimp only [bound]
      apply Real.exp_le_exp.mpr
      unfold dualGamma
      have h1 : 0 ≤ (1 / (2 * μ)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 := by positivity
      linarith
  have hnum := htsum_lim (cSumR c / β)
  have hden : Tendsto (fun μ : ℝ =>
      ∑' k : ℤ, Real.exp (-dualGamma (W + P2) β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))
      atTop
      (𝓝 (∑' k : ℤ, Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))) := by
    simpa using htsum_lim 0
  have hden_ne : (∑' k : ℤ, Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) *
      ((k : ℝ) - t / (2 * Real.pi)) ^ 2)) ≠ 0 :=
    (dualPartition_pos hγ0 t).ne'
  have hratio : Tendsto (fun μ : ℝ =>
      Real.exp (-cSqSumR c / (2 * β)) *
        ((∑' k : ℤ, Real.exp (-dualGamma (W + P2) β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
          (∑' k : ℤ, Real.exp (-dualGamma (W + P2) β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))))
      atTop
      (𝓝 (Real.exp (-cSqSumR c / (2 * β)) *
        ((∑' k : ℤ, Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
          (∑' k : ℤ, Real.exp (-(((W + P2 : ℕ) : ℝ) / (2 * β)) * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))))) :=
    (hnum.div hden hden_ne).const_mul (Real.exp (-cSqSumR c / (2 * β)))
  have hC : Tendsto (fun μ : ℝ =>
      ((Real.exp (-cSqSumR c / (2 * β)) *
        ((∑' k : ℤ, Real.exp (-dualGamma (W + P2) β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2 +
            (cSumR c / β) * ((k : ℝ) - t / (2 * Real.pi)))) /
          (∑' k : ℤ, Real.exp (-dualGamma (W + P2) β μ * ((k : ℝ) - t / (2 * Real.pi)) ^ 2))) : ℝ) : ℂ))
      atTop (𝓝 (EWindowFull W P2 β t (expObs (imagCoupling c)))) := by
    rw [EWindowFull_eq_real_dual hW hP2 hβ t c]
    exact (Complex.continuous_ofReal.tendsto _).comp hratio
  refine hC.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
  exact (boundaryWindowExp_eq_dual hWP hβ hμ t c).symm

/-! ## Section 6: Exact Comparison with `T001_165`'s Open Integral Without `n` -/

/-- Exact evaluation of `T001_165.openFullExpA` (phase `exp(i t F / (2 π))`, no integer variable `n`, `β > 0`)
on the real-weighted observable `expObs (imagCoupling c)`, independent of `P2 : ℕ`. -/
theorem openFullExpA_eq_realWeight (W P2 : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ) (c : Fin W → ℝ) :
    openFullExpA W P2 β t (expObs (imagCoupling c)) =
      ((Real.exp (-cSqSumR c / (2 * β) - cSumR c * t / (2 * Real.pi * β)) : ℝ) : ℂ) := by
  rw [openFullExpA_independent_of_P2 W P2 hβ t, windowOpenExp_expObs W hβ t (imagCoupling c),
    cSqSum_imagCoupling, cSum_imagCoupling, Complex.ofReal_exp]
  congr 1
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hβC, hpiC]; ring_nf; rw [Complex.I_sq]; ring

/-- For `β > 0`, under `t ↦ t + 2 π`, `T001_165`'s open integral without `n` multiplies by
`exp(-S₁ / β)` and therefore fails `2 π`-periodicity whenever `cSumR c ≠ 0`
(`openFullExpA_not_periodic_of_cSumR_ne_zero`). -/
theorem openFullExpA_shift_two_pi (W P2 : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ) (c : Fin W → ℝ) :
    openFullExpA W P2 β (t + 2 * Real.pi) (expObs (imagCoupling c)) =
      ((Real.exp (-cSumR c / β) : ℝ) : ℂ) *
        openFullExpA W P2 β t (expObs (imagCoupling c)) := by
  rw [openFullExpA_eq_realWeight W P2 hβ (t + 2 * Real.pi) c,
    openFullExpA_eq_realWeight W P2 hβ t c, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  field_simp [Real.pi_ne_zero, hβ.ne']; ring

theorem openFullExpA_not_periodic_of_cSumR_ne_zero (W P2 : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ)
    {c : Fin W → ℝ} (hS1 : cSumR c ≠ 0) :
    openFullExpA W P2 β (t + 2 * Real.pi) (expObs (imagCoupling c)) ≠
      openFullExpA W P2 β t (expObs (imagCoupling c)) := by
  rw [openFullExpA_eq_realWeight W P2 hβ (t + 2 * Real.pi) c,
    openFullExpA_eq_realWeight W P2 hβ t c]
  intro heq
  have hR := Real.exp_injective (Complex.ofReal_injective heq)
  have hdiff : cSumR c * (2 * Real.pi) / (2 * Real.pi * β) = 0 := by
    have h1 : (-cSqSumR c / (2 * β) - cSumR c * t / (2 * Real.pi * β)) -
        (-cSqSumR c / (2 * β) - cSumR c * (t + 2 * Real.pi) / (2 * Real.pi * β)) =
        cSumR c * (2 * Real.pi) / (2 * Real.pi * β) := by ring
    linarith
  have h2 : cSumR c / β = 0 := by
    have : cSumR c * (2 * Real.pi) / (2 * Real.pi * β) = cSumR c / β := by
      field_simp [Real.pi_ne_zero, hβ.ne']
    linarith
  exact hS1 ((div_eq_zero_iff.mp h2).resolve_right hβ.ne')

/-- **Exact agreement/disagreement biconditional between Model A (`P → ∞` after summing over `n`)
and `T001_165`'s open integral (`openFullExpA`, no `n`, `β > 0`):**
whenever `β > 0` and `cSumR c ≠ 0`, the two agree **if and only if** `t ∈ (-π, π)` (strictly
disagreeing outside `(-π, π)`, including at every odd multiple of `π`). When `β > 0` and
`cSumR c = 0`, they agree for every `t : ℝ` (`modelA_limit_eq_openFullExpA_of_cSumR_eq_zero`). -/
theorem modelA_limit_eq_openFullExpA_iff {W : ℕ} (P2 : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ)
    {c : Fin W → ℝ} (hS1 : cSumR c ≠ 0) :
    boundaryWindowLimit β t c = openFullExpA W P2 β t (expObs (imagCoupling c)) ↔
      -Real.pi < t ∧ t < Real.pi := by
  rw [openFullExpA_eq_realWeight W P2 hβ t c]
  constructor
  · intro heq
    unfold boundaryWindowLimit at heq
    by_cases hodd : reducedAngle t = -Real.pi
    · exfalso
      simp only [hodd, ↓reduceIte] at heq
      obtain ⟨m, rfl⟩ := (reducedAngle_eq_neg_pi_iff t).mp hodd
      have hR := Complex.ofReal_injective heq
      have hcancel : Real.cosh (cSumR c / (2 * β)) =
          Real.exp (-(2 * (m : ℝ) + 1) * (cSumR c / (2 * β))) := by
        have hrhs : Real.exp (-cSqSumR c / (2 * β) -
              cSumR c * ((2 * (m : ℝ) + 1) * Real.pi) / (2 * Real.pi * β)) =
            Real.exp (-cSqSumR c / (2 * β)) *
              Real.exp (-(2 * (m : ℝ) + 1) * (cSumR c / (2 * β))) := by
          rw [← Real.exp_add]; congr 1; field_simp [Real.pi_ne_zero, hβ.ne']; ring
        rw [hrhs] at hR
        exact mul_left_cancel₀ (Real.exp_pos _).ne' hR
      let u : ℝ := cSumR c / (2 * β)
      have hu : u ≠ 0 := div_ne_zero hS1 (by positivity)
      have hN : |(2 * (m : ℝ) + 1)| ≥ 1 := by
        by_cases hm : 0 ≤ m
        · have : (0 : ℝ) ≤ m := by exact_mod_cast hm
          rw [abs_of_nonneg (by linarith)]; linarith
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
          rw [abs_of_neg (by linarith)]; linarith
      have hcosh_lt : Real.cosh u < Real.exp |u| := by
        rw [Real.cosh_eq]
        have hlt : Real.exp (-|u|) < Real.exp |u| :=
          Real.exp_lt_exp.mpr (by linarith [abs_pos.mpr hu])
        have hsym : Real.exp u + Real.exp (-u) = Real.exp |u| + Real.exp (-|u|) := by
          rcases le_or_gt 0 u with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, neg_neg, add_comm]
        rw [hsym]; linarith
      have hcosh_gt : Real.exp (-|u|) < Real.cosh u := by
        rw [Real.cosh_eq]
        have hlt : Real.exp (-|u|) < Real.exp |u| :=
          Real.exp_lt_exp.mpr (by linarith [abs_pos.mpr hu])
        have hsym : Real.exp u + Real.exp (-u) = Real.exp |u| + Real.exp (-|u|) := by
          rcases le_or_gt 0 u with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, neg_neg, add_comm]
        rw [hsym]; linarith
      rcases lt_or_gt_of_ne (mul_ne_zero (by
        intro h0
        have : (0 : ℝ) < 1 := zero_lt_one
        rw [h0, abs_zero] at hN; linarith) hu : (2 * (m : ℝ) + 1) * u ≠ 0) with hneg | hpos
      · have habs : |u| ≤ -(2 * (m : ℝ) + 1) * u := by
          have h1 : |u| ≤ |2 * (m : ℝ) + 1| * |u| := le_mul_of_one_le_left (abs_nonneg u) hN
          have h2 : |2 * (m : ℝ) + 1| * |u| = |(2 * (m : ℝ) + 1) * u| := (abs_mul _ _).symm
          rw [h2, abs_of_neg hneg] at h1; linarith
        have hle : Real.exp |u| ≤ Real.exp (-(2 * (m : ℝ) + 1) * u) := Real.exp_le_exp.mpr habs
        dsimp only [u] at hcosh_lt hle; linarith
      · have habs : -(2 * (m : ℝ) + 1) * u ≤ -|u| := by
          have h1 : |u| ≤ |2 * (m : ℝ) + 1| * |u| := le_mul_of_one_le_left (abs_nonneg u) hN
          have h2 : |2 * (m : ℝ) + 1| * |u| = |(2 * (m : ℝ) + 1) * u| := (abs_mul _ _).symm
          rw [h2, abs_of_pos hpos] at h1; linarith
        have hle : Real.exp (-(2 * (m : ℝ) + 1) * u) ≤ Real.exp (-|u|) := Real.exp_le_exp.mpr habs
        dsimp only [u] at hcosh_gt hle; linarith
    · simp only [hodd, ↓reduceIte] at heq
      have hR := Real.exp_injective (Complex.ofReal_injective heq)
      have hred_eq : reducedAngle t = t := by
        have hsub : cSumR c * (reducedAngle t - t) / (2 * Real.pi * β) = 0 := by
          have h1 : (-cSqSumR c / (2 * β) - cSumR c * t / (2 * Real.pi * β)) -
              (-cSqSumR c / (2 * β) - cSumR c * reducedAngle t / (2 * Real.pi * β)) =
              cSumR c * (reducedAngle t - t) / (2 * Real.pi * β) := by ring
          linarith
        have hmul : cSumR c * (reducedAngle t - t) = 0 :=
          (div_eq_zero_iff.mp hsub).resolve_right (by positivity)
        have hzero : reducedAngle t - t = 0 := (mul_eq_zero.mp hmul).resolve_left hS1
        linarith
      have hIco := reducedAngle_mem_Ico t
      rw [hred_eq] at hIco hodd
      exact ⟨lt_of_le_of_ne hIco.1 (Ne.symm hodd), hIco.2⟩
  · rintro ⟨hlo, hhi⟩
    have h0 := boundaryWindowLimit_of_mem_Ioo β (k := 0) (by simpa using hlo) (by simpa using hhi) c
    simpa using h0

theorem modelA_limit_eq_openFullExpA_of_cSumR_eq_zero {W : ℕ} (P2 : ℕ) {β : ℝ} (hβ : 0 < β)
    (t : ℝ) {c : Fin W → ℝ} (hS1 : cSumR c = 0) :
    boundaryWindowLimit β t c = openFullExpA W P2 β t (expObs (imagCoupling c)) := by
  rw [openFullExpA_eq_realWeight W P2 hβ t c, hS1]
  unfold boundaryWindowLimit
  rw [hS1]
  split_ifs <;> simp

/-! ## Section 7: Part (2) — Fixed-`n` Large-Volume Limit and Real Scaling `n_P / P → q` -/

/-- **Part (2) Main Theorem — Fixed-`n` `P → ∞` limit:**
for every fixed `n : ℤ`, `β > 0`, `μ > 0`, `fixedSectorExp W P β μ n c → exp(-S₂ / (2 β))`,
completely independent of `n` and `μ` (matching `boundaryWindowLimit` at every `t ∈ 2 π ℤ`, and at
all `t : ℝ` when `cSumR c = 0`, while strictly disagreeing for `t ∉ 2 π ℤ` when `cSumR c ≠ 0`). -/
theorem tendsto_fixedSectorExp_atTop (W : ℕ) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (n : ℤ) (c : Fin W → ℝ) :
    Tendsto (fun P : ℕ => fixedSectorExp W P β μ n c) atTop
      (𝓝 ((Real.exp (-cSqSumR c / (2 * β)) : ℝ) : ℂ)) := by
  have hden : Tendsto (fun P : ℕ => β + (P : ℝ) * μ) atTop atTop := by
    have h1 : Tendsto (fun P : ℕ => (P : ℝ) * μ) atTop atTop :=
      Tendsto.atTop_mul_const hμ tendsto_natCast_atTop_atTop
    simpa [add_comm] using h1.atTop_add tendsto_const_nhds
  have hterm1 : Tendsto (fun P : ℕ => μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) hden)
  have hterm2 : Tendsto (fun P : ℕ => 2 * Real.pi * μ * cSumR c * (n : ℝ) / (β + (P : ℝ) * μ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have harg : Tendsto (fun P : ℕ =>
      -((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        (((μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ)) : ℝ) : ℂ)) +
        Complex.I * (((2 * Real.pi * μ * cSumR c * (n : ℝ) / (β + (P : ℝ) * μ) : ℝ) : ℂ)))
      atTop (𝓝 (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)))) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp hterm1
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp hterm2).const_mul Complex.I
    simpa using (tendsto_const_nhds.add h1).add h2
  have hexp : Tendsto (fun P : ℕ =>
      Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        (((μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ)) : ℝ) : ℂ)) +
        Complex.I * (((2 * Real.pi * μ * cSumR c * (n : ℝ) / (β + (P : ℝ) * μ) : ℝ) : ℂ))))
      atTop (𝓝 ((Real.exp (-cSqSumR c / (2 * β)) : ℝ) : ℂ)) := by
    have hlim : Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ))) =
        ((Real.exp (-cSqSumR c / (2 * β)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; rfl
    rw [← hlim]
    exact Complex.continuous_exp.continuousAt.tendsto.comp harg
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop W] with P hWP
  rw [fixedSectorExp_eq hWP hβ hμ n c]
  congr 1; push_cast; ring

/-- Whenever `β > 0`, `cSumR c ≠ 0`, and `t ∉ 2 π ℤ`, the fixed-`n` limit `exp(-S₂/(2β))` strictly
disagrees with the summed-first limit `boundaryWindowLimit β t c`. -/
theorem fixedSectorLimit_ne_boundaryWindowLimit {W : ℕ} {β : ℝ} (hβ : 0 < β) {t : ℝ}
    (ht : ∀ k : ℤ, t ≠ 2 * Real.pi * (k : ℝ)) {c : Fin W → ℝ} (hS1 : cSumR c ≠ 0) :
    ((Real.exp (-cSqSumR c / (2 * β)) : ℝ) : ℂ) ≠ boundaryWindowLimit β t c := by
  unfold boundaryWindowLimit
  by_cases hodd : reducedAngle t = -Real.pi
  · simp only [hodd, ↓reduceIte]
    intro heq
    have hR := Complex.ofReal_injective heq
    have hcosh : Real.cosh (cSumR c / (2 * β)) = 1 := by
      have h1 : Real.exp (-cSqSumR c / (2 * β)) * 1 =
          Real.exp (-cSqSumR c / (2 * β)) * Real.cosh (cSumR c / (2 * β)) := by simpa using hR
      exact (mul_left_cancel₀ (Real.exp_pos _).ne' h1).symm
    have hgt : 1 < Real.cosh (cSumR c / (2 * β)) := by
      rw [Real.cosh_eq]
      have hu : cSumR c / (2 * β) ≠ 0 := div_ne_zero hS1 (by positivity)
      have hpos : 0 < (Real.exp (cSumR c / (2 * β)) - 1) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr (by intro h; exact hu (Real.exp_injective (by simpa using h))))
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp (cSumR c / (2 * β)) := Real.exp_pos _
      have : 2 < Real.exp (cSumR c / (2 * β)) + (Real.exp (cSumR c / (2 * β)))⁻¹ := by
        have hmul : 2 * Real.exp (cSumR c / (2 * β)) <
            (Real.exp (cSumR c / (2 * β))) ^ 2 + 1 := by nlinarith
        have hdiv := (lt_div_iff₀ hexp_pos).mpr hmul
        have hrew : ((Real.exp (cSumR c / (2 * β))) ^ 2 + 1) / Real.exp (cSumR c / (2 * β)) =
            Real.exp (cSumR c / (2 * β)) + (Real.exp (cSumR c / (2 * β)))⁻¹ := by
          field_simp [hexp_pos.ne']
        linarith
      linarith
    linarith
  · simp only [hodd, ↓reduceIte]
    intro heq
    have hR := Real.exp_injective (Complex.ofReal_injective heq)
    have hzero : cSumR c * reducedAngle t / (2 * Real.pi * β) = 0 := by linarith
    have hmul : cSumR c * reducedAngle t = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right (by positivity)
    have hred0 : reducedAngle t = 0 := (mul_eq_zero.mp hmul).resolve_left hS1
    unfold reducedAngle at hred0
    exact ht (halfPeriodIdx t) (by linarith)

/-- At fixed `n : ℤ` (`β > 0, μ > 0`), the relative partition weight `Z_P(n; 0) / Z_P(0; 0)` tends
to `1` as `P → ∞` (`Kobakhidze:2026ymc#CLAIM-06` comparison). -/
theorem tendsto_fixedSectorPartition_ratio_one (W : ℕ) {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (n : ℤ) :
    Tendsto (fun P : ℕ =>
      fixedSectorInt W P β μ n (fun _ => 0) / fixedSectorInt W P β μ 0 (fun _ => 0))
      atTop (𝓝 1) := by
  have hden : Tendsto (fun P : ℕ => β + (P : ℝ) * μ) atTop atTop := by
    have h1 : Tendsto (fun P : ℕ => (P : ℝ) * μ) atTop atTop :=
      Tendsto.atTop_mul_const hμ tendsto_natCast_atTop_atTop
    simpa [add_comm] using h1.atTop_add tendsto_const_nhds
  have harg : Tendsto (fun P : ℕ => -(2 * Real.pi ^ 2 * β * μ * (n : ℝ) ^ 2) / (β + (P : ℝ) * μ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hexpR : Tendsto (fun P : ℕ =>
      Real.exp (-(2 * Real.pi ^ 2 * β * μ * (n : ℝ) ^ 2) / (β + (P : ℝ) * μ)))
      atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp harg
    rw [Real.exp_zero] at h
    exact h
  have hexp : Tendsto (fun P : ℕ =>
      ((Real.exp (-(2 * Real.pi ^ 2 * β * μ * (n : ℝ) ^ 2) / (β + (P : ℝ) * μ)) : ℝ) : ℂ))
      atTop (𝓝 1) := by
    have h := (Complex.continuous_ofReal.tendsto 1).comp hexpR
    rw [Complex.ofReal_one] at h
    exact h
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop W] with P hWP
  rw [fixedSectorInt_zero_eq hWP hβ hμ n, fixedSectorInt_zero_eq hWP hβ hμ 0]
  simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one]
  rw [← Complex.ofReal_div]
  congr 1
  have hpre_ne : (2 * Real.pi / β) ^ ((P : ℝ) / 2) * Real.sqrt (β / (β + (P : ℝ) * μ)) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))).ne'
  rw [mul_div_cancel_left₀ _ hpre_ne]
  congr 1; ring

/-- **Linear real scaling `n_P / P → q ∈ ℝ` (`β > 0, μ > 0`, `Bhattacharya:2025qsk#CLAIM-33` test):**
the fixed-`n_P` expectation converges to `exp(-S₂ / (2 β) + i 2 π S₁ q)`, acquiring only a pure
unit-modulus phase factor `exp(i 2 π S₁ q)` relative to `exp(-S₂ / (2 β))`. -/
theorem tendsto_fixedSectorExp_scaled (W : ℕ) {β μ q : ℝ} (hβ : 0 < β) (hμ : 0 < μ)
    (n : ℕ → ℤ) (hn : Tendsto (fun P : ℕ => (n P : ℝ) / (P : ℝ)) atTop (𝓝 q))
    (c : Fin W → ℝ) :
    Tendsto (fun P : ℕ => fixedSectorExp W P β μ (n P) c) atTop
      (𝓝 (Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        Complex.I * ((2 * Real.pi * cSumR c * q : ℝ) : ℂ)))) := by
  have hden : Tendsto (fun P : ℕ => β + (P : ℝ) * μ) atTop atTop := by
    have h1 : Tendsto (fun P : ℕ => (P : ℝ) * μ) atTop atTop :=
      Tendsto.atTop_mul_const hμ tendsto_natCast_atTop_atTop
    simpa [add_comm] using h1.atTop_add tendsto_const_nhds
  have hterm1 : Tendsto (fun P : ℕ => μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) hden)
  have hratio_P : Tendsto (fun P : ℕ => (P : ℝ) * μ / (β + (P : ℝ) * μ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun P : ℕ => β / ((P : ℝ) * μ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const hμ tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun P : ℕ => (1 : ℝ) / (β / ((P : ℝ) * μ) + 1)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div
        (hinv.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num : (0 : ℝ) + 1 ≠ 0)
      norm_num at h
      exact h
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P hP
    have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    field_simp [hPpos.ne', hμ.ne', (by positivity : β + (P : ℝ) * μ ≠ 0)]
  have hphase_real : Tendsto (fun P : ℕ =>
      2 * Real.pi * μ * cSumR c * (n P : ℝ) / (β + (P : ℝ) * μ))
      atTop (𝓝 (2 * Real.pi * cSumR c * q)) := by
    have hprod := (hratio_P.mul hn).const_mul (2 * Real.pi * cSumR c)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P hP
    have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
    field_simp [hPpos.ne', (by positivity : β + (P : ℝ) * μ ≠ 0)]
  have harg : Tendsto (fun P : ℕ =>
      -((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        (((μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ)) : ℝ) : ℂ)) +
        Complex.I * (((2 * Real.pi * μ * cSumR c * (n P : ℝ) / (β + (P : ℝ) * μ) : ℝ) : ℂ)))
      atTop (𝓝 (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        Complex.I * ((2 * Real.pi * cSumR c * q : ℝ) : ℂ))) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp hterm1
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp hphase_real).const_mul Complex.I
    simpa using (tendsto_const_nhds.add h1).add h2
  have hexp : Tendsto (fun P : ℕ =>
      Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        (((μ * (cSumR c) ^ 2 / (2 * β * (β + (P : ℝ) * μ)) : ℝ) : ℂ)) +
        Complex.I * (((2 * Real.pi * μ * cSumR c * (n P : ℝ) / (β + (P : ℝ) * μ) : ℝ) : ℂ))))
      atTop (𝓝 (Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        Complex.I * ((2 * Real.pi * cSumR c * q : ℝ) : ℂ)))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp harg
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop W] with P hWP
  rw [fixedSectorExp_eq hWP hβ hμ (n P) c]
  congr 1; push_cast; ring

/-- For `β > 0`, no real linear scaling density `q : ℝ` reproduces the summed real-`t` expectation
`boundaryWindowLimit β t c` for any `t ∉ 2 π ℤ` whenever `cSumR c ≠ 0` (the real-`q` limit has
modulus `exp(-S₂/(2β))`, whereas `boundaryWindowLimit β t c` has strictly different modulus). -/
theorem scaledFixedSectorLimit_ne_boundaryWindowLimit {W : ℕ} {β : ℝ} (hβ : 0 < β) (q : ℝ)
    {t : ℝ} (ht : ∀ k : ℤ, t ≠ 2 * Real.pi * (k : ℝ)) {c : Fin W → ℝ} (hS1 : cSumR c ≠ 0) :
    Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        Complex.I * ((2 * Real.pi * cSumR c * q : ℝ) : ℂ)) ≠
      boundaryWindowLimit β t c := by
  intro heq
  have hnorm := congrArg norm heq
  have hnorm_lhs : ‖Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
      Complex.I * ((2 * Real.pi * cSumR c * q : ℝ) : ℂ))‖ =
      Real.exp (-cSqSumR c / (2 * β)) := by
    rw [Complex.norm_exp]
    have hre1 : (-((cSqSumR c : ℂ)) / (2 * (β : ℂ))).re = -cSqSumR c / (2 * β) := by
      have : -((cSqSumR c : ℂ)) / (2 * (β : ℂ)) = (((-cSqSumR c / (2 * β) : ℝ) : ℂ)) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hre2 : (Complex.I * ((2 * Real.pi * cSumR c * q : ℝ) : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [Complex.add_re, hre1, hre2, add_zero]
  have hreal_eq : ((Real.exp (-cSqSumR c / (2 * β)) : ℝ) : ℂ) = boundaryWindowLimit β t c := by
    unfold boundaryWindowLimit at hnorm ⊢
    split_ifs at hnorm ⊢ with hodd
    · have hpos : 0 < Real.exp (-cSqSumR c / (2 * β)) * Real.cosh (cSumR c / (2 * β)) :=
        mul_pos (Real.exp_pos _) (Real.cosh_pos _)
      rw [hnorm_lhs, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hnorm
      exact congrArg Complex.ofReal hnorm
    · have hpos : 0 < Real.exp (-cSqSumR c / (2 * β) -
          cSumR c * reducedAngle t / (2 * Real.pi * β)) := Real.exp_pos _
      rw [hnorm_lhs, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hnorm
      exact congrArg Complex.ofReal hnorm
  exact fixedSectorLimit_ne_boundaryWindowLimit hβ ht hS1 hreal_eq

/-! ## Section 8: Single-Plaquette Specialization (`exp(i c₀ x₀)`) -/

/-- Explicit single-plaquette (`W = 1, β > 0, μ > 0`, `exp(i c₀ x₀)`) summary combining Part (1)
summed-first limit, `T001_165` comparison, and Part (2) fixed-`n` limit. -/
theorem singlePlaquette_summary {β μ : ℝ} (hβ : 0 < β) (hμ : 0 < μ) (t c0 : ℝ) (n : ℤ) :
    Tendsto (fun P : ℕ => boundaryWindowExp 1 P β μ t (singlePlaquetteCoupling c0)) atTop
      (𝓝 (if reducedAngle t = -Real.pi then
          ((Real.exp (-c0 ^ 2 / (2 * β)) * Real.cosh (c0 / (2 * β)) : ℝ) : ℂ)
        else
          ((Real.exp (-c0 ^ 2 / (2 * β) - c0 * reducedAngle t / (2 * Real.pi * β)) : ℝ) : ℂ))) ∧
    (∀ P2 : ℕ, openFullExpA 1 P2 β t (expObs (imagCoupling (singlePlaquetteCoupling c0))) =
      ((Real.exp (-c0 ^ 2 / (2 * β) - c0 * t / (2 * Real.pi * β)) : ℝ) : ℂ)) ∧
    Tendsto (fun P : ℕ => fixedSectorExp 1 P β μ n (singlePlaquetteCoupling c0)) atTop
      (𝓝 ((Real.exp (-c0 ^ 2 / (2 * β)) : ℝ) : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := tendsto_boundaryWindowExp_atTop 1 hβ hμ t (singlePlaquetteCoupling c0)
    unfold boundaryWindowLimit at h
    simpa [cSumR_single, cSqSumR_single] using h
  · intro P2
    simpa [cSumR_single, cSqSumR_single] using
      openFullExpA_eq_realWeight 1 P2 hβ t (singlePlaquetteCoupling c0)
  · simpa [cSqSumR_single] using
      tendsto_fixedSectorExp_atTop 1 hβ hμ n (singlePlaquetteCoupling c0)

/-! ## Section 9: Headline Provenance Records -/

def provenance_Kobakhidze_CLAIM_03 : ProvenanceRecord where
  registryId := "Kobakhidze:2026ymc#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_225.tendsto_boundaryWindowExp_atTop"
  kind := .claim
  source := {
    inspireKey := "Kobakhidze:2026ymc"
    arxivEprint := "2604.02698v1"
    file := "strongCP.tex"
    lineStart := 253
    lineEnd := 255
  }
  assumptions := [
    "Kobakhidze:2026ymc#ASSUMP-01",
    "Kobakhidze:2026ymc#ASSUMP-02",
    "Kobakhidze:2026ymc#ASSUMP-03",
    "Kobakhidze:2026ymc#ASSUMP-04"
  ]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def provenance_Kobakhidze_CLAIM_06 : ProvenanceRecord where
  registryId := "Kobakhidze:2026ymc#CLAIM-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_225.tendsto_fixedSectorExp_atTop"
  kind := .claim
  source := {
    inspireKey := "Kobakhidze:2026ymc"
    arxivEprint := "2604.02698v1"
    file := "strongCP.tex"
    lineStart := 332
    lineEnd := 332
  }
  assumptions := [
    "Kobakhidze:2026ymc#ASSUMP-01",
    "Kobakhidze:2026ymc#ASSUMP-04"
  ]
  validityLimits := ["Kobakhidze:2026ymc#LIMIT-02"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def provenance_Bhattacharya_CLAIM_13 : ProvenanceRecord where
  registryId := "Bhattacharya:2025qsk#CLAIM-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_225.modelA_limit_eq_openFullExpA_iff"
  kind := .claim
  source := {
    inspireKey := "Bhattacharya:2025qsk"
    arxivEprint := "2512.10127v1"
    file := "main.tex"
    lineStart := 55
    lineEnd := 55
  }
  assumptions := [
    "Bhattacharya:2025qsk#ASSUMP-04",
    "Bhattacharya:2025qsk#ASSUMP-05"
  ]
  validityLimits := ["Bhattacharya:2025qsk#LIMIT-01"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def provenance_Bhattacharya_CLAIM_31 : ProvenanceRecord where
  registryId := "Bhattacharya:2025qsk#CLAIM-31"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_225.fixedSectorLimit_ne_boundaryWindowLimit"
  kind := .claim
  source := {
    inspireKey := "Bhattacharya:2025qsk"
    arxivEprint := "2512.10127v1"
    file := "main.tex"
    lineStart := 65
    lineEnd := 65
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def provenance_Bhattacharya_CLAIM_33 : ProvenanceRecord where
  registryId := "Bhattacharya:2025qsk#CLAIM-33"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_225.scaledFixedSectorLimit_ne_boundaryWindowLimit"
  kind := .claim
  source := {
    inspireKey := "Bhattacharya:2025qsk"
    arxivEprint := "2512.10127v1"
    file := "main.tex"
    lineStart := 65
    lineEnd := 65
  }
  assumptions := ["Bhattacharya:2025qsk#ASSUMP-11"]
  validityLimits := ["Bhattacharya:2025qsk#LIMIT-05"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end
end LeanHEP.Topics.StrongCP.Extensions.T001_225
