/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_57
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Dirichlet Green Function, Spectral-Series Second Moment, and Order of Limits for the Quantum Rotor

Formalizes the quantum-rotor fluctuation, spectral-series, and order-of-limits calculations of
`Aghaie:2026pkf` (`arXiv:2601.18248v2`, `revised_manuscript.tex:L448-L601`, `#EQ-12..#EQ-19` and
`#EQ-47`), building directly on the rotor Poisson-summation module `T001_16` (`RotorPoisson`) and
the local/global susceptibility module `T001_57` (`LocalGlobal`). All results here are for the
1D quantum rotor (quantum mechanics on `S¹`); continuum 4D QFT / Yang–Mills analogies are kept
strictly separate.

## Summary of Results

1. **Dirichlet Green function on `[0, β]` (`Aghaie:2026pkf#EQ-12`, `#CLAIM-08..#CLAIM-10`, `#CLAIM-16`):**
   - `dirichletGreen I β τ τ' = (τ + τ' - |τ - τ'|) / (2 * I) - τ * τ' / (β * I)`:
     equals `min τ τ' / I - τ * τ' / (β * I)` (`dirichletGreen_eq_min`), is symmetric
     (`dirichletGreen_symm`), vanishes on all four edges of `[0, β]²` for `β ≠ 0`
     (`dirichletGreen_boundary`), is nonnegative on `[0, β]²` and strictly positive on `(0, β)²`
     for `I > 0, β > 0` (`dirichletGreen_nonneg`, `dirichletGreen_pos`).
   - Exact off-diagonal derivatives (`hasDerivAt_dirichletGreen_left_of_lt`,
     `hasDerivAt_dirichletGreen_left_of_gt`, `dirichletGreen_deriv_jump`,
     `hasDerivAt_mixed_dirichletGreen_offDiag`): `∂_τ G = 1 / I - τ' / (β * I)` for `τ < τ'`,
     `∂_τ G = -τ' / (β * I)` for `τ' < τ` (jump `-1 / I` across `τ = τ'`), and mixed derivative
     `∂_{τ'} ∂_τ G = -(1 / (β * I))` off the diagonal `τ ≠ τ'`.
   - Exact integration-by-parts identities (`I ≠ 0, β > 0`):
     - `dirichletGreen_ibp_identity` & `dirichletGreen_reproduces_dirichlet`: for `f, f', f''` with
       `HasDerivAt f (f' t) t`, `HasDerivAt f' (f'' t) t`, and continuous `f', f''` on `[0, β]`,
       and `s ∈ [0, β]`,
       `∫ t in 0..β, dirichletGreen I β s t * (-I * f'' t) = f s - ((β - s) / β) * f 0 - (s / β) * f β`,
       reproducing `f s` when `f 0 = 0` and `f β = 0`.
     - `dirichletGreen_bilinear_deriv`: for `f, f', g, g'` with `HasDerivAt f (f' s) s`,
       `HasDerivAt g (g' t) t`, and continuous `f', g'` on `[0, β]` (no boundary vanishing required),
       `∫ s in 0..β, ∫ t in 0..β, dirichletGreen I β s t * f' s * g' t = (1 / I) * ∫ s in 0..β, f s * g s - (1 / (β * I)) * (∫ s in 0..β, f s) * (∫ t in 0..β, g t)`,
       encoding `∂_τ ∂_{τ'} G(τ, τ'; β) = (1 / I) δ(τ - τ') - 1 / (β I)`.
   - Exact finite-`β` cancellation vs. limit-first swap (`fluctuationSquareIntegral_eq_zero`,
     `fluctuation_order_noncommute`): for `I ≠ 0, β > 0`, multiplying the `[0, β]²` integral of
     `(1 / I) δ(τ - τ') - 1 / (β I)` (via `LocalGlobal.windowIntegral`) by `1 / (4 π² β)` gives `0`
     identically at every finite `β > 0` (hence limit `0` as `β → ∞`), whereas for `I > 0` and any
     window `[a, b]` with `a ≤ 0 ≤ b`, the smooth term `-1 / (β I)` tends pointwise to `0` as
     `β → ∞` and evaluating `(1 / (4 π²)) * LocalGlobal.windowIntegral (1 / I) 0 a b 0` yields
     `1 / (4 π² I) = rotorContactSusceptibility I ≠ 0`.

2. **Integrated momentum correlator, spectral series, and perturbative curvature
   (`Aghaie:2026pkf#EQ-13..#EQ-16`, `#EQ-47`, `#CLAIM-11`):**
   - `summable_spectralCorr_of_pos`, `integral_Ioi_spectralCorr_eq`, and
     `integral_spectralCorr_eq_two_mul_tsum`: for countable `ι`, `w k ≥ 0`, `Δ k > 0`, and
     `Summable (fun k => w k / Δ k)`, the spectral series `spectralCorr w Δ τ = ∑' k, w k * exp(-Δ k * |τ|)`
     converges for every `τ ≠ 0`, is Lebesgue integrable on `ℝ` (`{0}` has measure zero), and
     satisfies `∫ τ : ℝ, spectralCorr w Δ τ = 2 * ∑' k, w k / Δ k` via Tonelli's theorem for
     countable nonnegative sums.
   - `integratedMomentum_eq_spectralSubtraction` (`#EQ-14`, `#EQ-15`, `#EQ-47`): for `I : ℝ`
     (physical rotor regime `I > 0`; holds over all `ℝ` with Mathlib's `a / 0 = 0` at `I = 0`),
     countable `ι`, `w k ≥ 0`, `Δ k > 0`, and `Summable (fun k => w k / Δ k)`,
     `1 / (4 π² I) - (1 / (4 π² I²)) * ∫ τ : ℝ, spectralCorr w Δ τ = 1 / (4 π² I) - (1 / (2 π² I²)) * ∑' k, w k / Δ k`.
   - `logZSecondDeriv_sign_check` (`#EQ-13` → `#EQ-14`): for `I, c1 : ℝ` (with Mathlib's `a / 0 = 0`
     at `I = 0`), countable `ι`, `w k ≥ 0`, `Δ k > 0`, and `Summable (fun k => w k / Δ k)`, the
     disconnected `c1² / (4 π² I²)` term in `logZSecondDerivSmooth` cancels identically; negating
     the integrated contact-plus-smooth density `-(1 / (4 π² I)) + ∫ logZSecondDerivSmooth`
     recovers `susceptibilitySpectral I w Δ`, whereas omitting the minus sign gives
     `-susceptibilitySpectral I w Δ`.
   - `perturbativeGroundEnergy_secondDeriv` (`#EQ-16`, `#CLAIM-11`): differentiating
     `E(θ) = E₀ + (c₁ / (2 π I)) θ + (1 / (8 π² I) - M / (4 π² I²)) θ² + R(θ)` at `θ = 0`
     (with `HasDerivAt R (R' θ) θ` near `0`, `R'(0) = 0`, `HasDerivAt R' 0 0`) recovers both
     `deriv E 0 = c₁ / (2 π I)` and `deriv (deriv E) 0 = 1 / (4 π² I) - M / (2 π² I²)`.
   - `rotorFreeGroundEnergy_secondDeriv` (`#CLAIM-11`, `#CLAIM-13`): for the free rotor branch
     `E₀(θ) = (θ / (2 π))² / (2 I)` (`I : ℝ`, using Mathlib's `a / 0 = 0` at `I = 0`),
     `deriv (deriv (rotorGroundEnergy I)) 0 = rotorContactSusceptibility I = 1 / (4 π² I)`.

3. **Order of limits for the Gaussian second moment (`Aghaie:2026pkf#EQ-17`, `#EQ-18`, `#CLAIM-12`,
   `#CLAIM-13`, linking to `T001-16` and `T001-57`):**
   - `rotorCutoffSecondMoment_eq_cutoffVar` and `rotorFullSecondMoment_eq_connected`: exact
     equality at `s = 0, t = 0` with `LocalGlobal.cutoffVar` and `RotorPoisson.connected` for all
     `I, β : ℝ` (nontrivial convergent Gaussian series in the physical regime `I > 0, β > 0`; at
     `β = 0` or `I / β ≤ 0`, `rotorFullSecondMoment` and `connected` both default to `0` by
     Mathlib's division-by-zero / non-summable `tsum` conventions).
   - **Time first (`#EQ-17`, `#CLAIM-12`):** for fixed `Δ : ℕ` and `I : ℝ`, the denominator is
     `≥ 1 > 0` (`rotorCutoffDenom_ge_one`), `β * rotorCutoffSecondMoment I β Δ → Δ (Δ + 1) / 3`
     (`tendsto_beta_mul_rotorCutoffSecondMoment`), and `rotorCutoffSecondMoment I β Δ → 0`
     (`tendsto_rotorCutoffSecondMoment_atTop_beta`).
   - **Sum first (`#EQ-18`, `#CLAIM-13`):** for `I > 0, β > 0`,
     `rotorCutoffSecondMoment I β Δ → rotorFullSecondMoment I β` as `Δ → ∞`
     (`tendsto_rotorCutoffSecondMoment_atTop_cutoff`), with exact Poisson dual identity
     `rotorFullSecondMoment I β = 1 / (4 π² I) - (β / (4 π² I²)) * (∑' k : ℤ, k² exp(-β k² / (2 I))) / (∑' k : ℤ, exp(-β k² / (2 I)))`
     (`rotorFullSecondMoment_eq_dual`), hence `rotorFullSecondMoment I β → 1 / (4 π² I) ≠ 0` as
     `β → ∞` (`tendsto_rotorFullSecondMoment_atTop_beta`, `secondMoment_order_noncommute`), and
     explicit specialization of `LocalGlobal.order_of_limits` (`rotor_local_global_order_of_limits`).

4. **Contact-term comparison with `Ai:2025quf` and printed `#EQ-19` discrepancy
   (`Aghaie:2026pkf#EQ-19`, `#CLAIM-14`, `#CLAIM-16`, `#CLAIM-17`):**
   - `eq19_printed_discrepancy`: for `I > 0`, the printed `L581` coefficient `1 / (4 π² I²)` equals
     `1 / (4 π² I)` **if and only if** `I = 1` (disagreeing for every `I ≠ 1`), and the `L490`
     contact coefficient `-(1 / (4 π² I))` differs in sign from `+1 / (4 π² I)` (requiring the
     overall minus sign omitted at `L585`).
   - `combinedKernel_algebraic_cancellation` & `tendsto_combinedKernel_background`: for `I > 0, β > 0`,
     adding `(1 / β) * rotorFullSecondMoment I β` cancels the Dirichlet background `-1 / (4 π² β I)`
     identically, yielding `-(1 / (4 π² I²)) * rotorDualRatio I β`, coinciding with
     `LocalGlobal.smoothConn (rotorContactSusceptibility I) (connected I β 0 0) β`, and tending to `0`
     as `β → ∞`.
   - `zero_momentum_implies_shift_invariant_not_iff` (`#CLAIM-14`): `p = 0` implies
     `exp(2 π i p) = 1`, while the converse fails over `ℤ` (witnessed by `p = 1`).

Signed-By: `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_227

noncomputable section

open Complex Real MeasureTheory Filter Topology Set Finset
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.LocalGlobal

/-! ## Section 1: Dirichlet Green Function on `[0, β]` (`Aghaie:2026pkf#EQ-12`) -/

/-- Dirichlet fluctuation Green function on `[0, β]` (`Aghaie:2026pkf#EQ-12`, L451):
`G(τ, τ'; β) = (τ + τ' - |τ - τ'|) / (2 I) - τ τ' / (β I)`. -/
def dirichletGreen (I β τ τ' : ℝ) : ℝ :=
  (τ + τ' - |τ - τ'|) / (2 * I) - τ * τ' / (β * I)

/-- Simplification `G(τ, τ'; β) = min(τ, τ') / I - τ τ' / (β I)`. -/
theorem dirichletGreen_eq_min (I β τ τ' : ℝ) :
    dirichletGreen I β τ τ' = min τ τ' / I - τ * τ' / (β * I) := by
  unfold dirichletGreen
  have hmin : τ + τ' - |τ - τ'| = 2 * min τ τ' := by
    rw [min_def]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  rw [hmin, mul_div_mul_left _ _ two_ne_zero]

theorem dirichletGreen_symm (I β τ τ' : ℝ) :
    dirichletGreen I β τ' τ = dirichletGreen I β τ τ' := by
  rw [dirichletGreen_eq_min, dirichletGreen_eq_min, min_comm, mul_comm τ' τ]

/-- Dirichlet boundary conditions on all four edges of `[0, β]²` (`β ≠ 0`). -/
theorem dirichletGreen_boundary (I : ℝ) {β : ℝ} (hβ : β ≠ 0) {τ τ' : ℝ}
    (hτ : τ ∈ Icc 0 β) (hτ' : τ' ∈ Icc 0 β) :
    dirichletGreen I β 0 τ' = 0 ∧
    dirichletGreen I β β τ' = 0 ∧
    dirichletGreen I β τ 0 = 0 ∧
    dirichletGreen I β τ β = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dirichletGreen_eq_min, min_eq_left hτ'.1]; simp
  · rw [dirichletGreen_eq_min, min_eq_right hτ'.2, mul_div_mul_left _ _ hβ, sub_self]
  · rw [dirichletGreen_eq_min, min_eq_right hτ.1]; simp
  · rw [dirichletGreen_eq_min, min_eq_left hτ.2, mul_comm τ β, mul_div_mul_left _ _ hβ, sub_self]

/-- Nonnegativity of `dirichletGreen` on `[0, β]²` for `I > 0, β > 0`. -/
theorem dirichletGreen_nonneg {I β τ τ' : ℝ} (hI : 0 < I) (hβ : 0 < β)
    (hτ : τ ∈ Icc 0 β) (hτ' : τ' ∈ Icc 0 β) :
    0 ≤ dirichletGreen I β τ τ' := by
  rw [dirichletGreen_eq_min]
  have hfac : min τ τ' / I - τ * τ' / (β * I) = min τ τ' * (β - max τ τ') / (β * I) := by
    have hmul : min τ τ' * max τ τ' = τ * τ' := min_mul_max τ τ'
    field_simp [hI.ne', hβ.ne']
    nlinarith [hmul]
  rw [hfac]
  have h1 : 0 ≤ min τ τ' := le_min hτ.1 hτ'.1
  have h2 : 0 ≤ β - max τ τ' := sub_nonneg.mpr (max_le hτ.2 hτ'.2)
  positivity

/-- Strict positivity of `dirichletGreen` on the interior `(0, β)²` for `I > 0, β > 0`. -/
theorem dirichletGreen_pos {I β τ τ' : ℝ} (hI : 0 < I) (hβ : 0 < β)
    (hτ : τ ∈ Ioo 0 β) (hτ' : τ' ∈ Ioo 0 β) :
    0 < dirichletGreen I β τ τ' := by
  rw [dirichletGreen_eq_min]
  have hfac : min τ τ' / I - τ * τ' / (β * I) = min τ τ' * (β - max τ τ') / (β * I) := by
    have hmul : min τ τ' * max τ τ' = τ * τ' := min_mul_max τ τ'
    field_simp [hI.ne', hβ.ne']
    nlinarith [hmul]
  rw [hfac]
  have h1 : 0 < min τ τ' := lt_min hτ.1 hτ'.1
  have h2 : 0 < β - max τ τ' := sub_pos.mpr (max_lt hτ.2 hτ'.2)
  positivity

/-- Left-of-diagonal derivative `∂_τ G(τ, τ'; β) = 1 / I - τ' / (β * I)` for `τ < τ'`. -/
theorem hasDerivAt_dirichletGreen_left_of_lt (I β : ℝ) {τ τ' : ℝ} (hlt : τ < τ') :
    HasDerivAt (fun s => dirichletGreen I β s τ') (1 / I - τ' / (β * I)) τ := by
  have hev : (fun s => dirichletGreen I β s τ') =ᶠ[𝓝 τ]
      (fun s => s / I - s * τ' / (β * I)) := by
    filter_upwards [eventually_lt_nhds hlt] with s hs
    rw [dirichletGreen_eq_min, min_eq_left hs.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun s : ℝ => s / I) (1 / I) τ := (hasDerivAt_id τ).div_const I
  have h2 : HasDerivAt (fun s : ℝ => s * τ' / (β * I)) (τ' / (β * I)) τ := by
    simpa using ((hasDerivAt_id τ).mul_const τ').div_const (β * I)
  exact h1.sub h2

/-- Right-of-diagonal derivative `∂_τ G(τ, τ'; β) = -τ' / (β * I)` for `τ' < τ`. -/
theorem hasDerivAt_dirichletGreen_left_of_gt (I β : ℝ) {τ τ' : ℝ} (hgt : τ' < τ) :
    HasDerivAt (fun s => dirichletGreen I β s τ') (-(τ' / (β * I))) τ := by
  have hev : (fun s => dirichletGreen I β s τ') =ᶠ[𝓝 τ]
      (fun s => τ' / I - s * τ' / (β * I)) := by
    filter_upwards [eventually_gt_nhds hgt] with s hs
    rw [dirichletGreen_eq_min, min_eq_right hs.le]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun _ : ℝ => τ' / I) 0 τ := hasDerivAt_const τ _
  have h2 : HasDerivAt (fun s : ℝ => s * τ' / (β * I)) (τ' / (β * I)) τ := by
    simpa using ((hasDerivAt_id τ).mul_const τ').div_const (β * I)
  exact (h1.sub h2).congr_deriv (by ring)

/-- Jump of `∂_τ G` across `τ = τ'` equals `-1 / I` (consistent with `-I ∂_τ² G = δ(τ - τ')`). -/
theorem dirichletGreen_deriv_jump (I β τ' : ℝ) :
    -(τ' / (β * I)) - (1 / I - τ' / (β * I)) = -(1 / I) := by
  ring

/-- Off-diagonal mixed partial derivative `∂_{τ'} ∂_τ G(τ, τ'; β) = -(1 / (β * I))` for `τ ≠ τ'`. -/
theorem hasDerivAt_mixed_dirichletGreen_offDiag (I β : ℝ) {τ τ' : ℝ} (hne : τ ≠ τ') :
    HasDerivAt (fun t => deriv (fun s => dirichletGreen I β s t) τ) (-(1 / (β * I))) τ' := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hev : (fun t => deriv (fun s => dirichletGreen I β s t) τ) =ᶠ[𝓝 τ']
        (fun t => 1 / I - t / (β * I)) := by
      filter_upwards [eventually_gt_nhds hlt] with t ht
      exact (hasDerivAt_dirichletGreen_left_of_lt I β ht).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact ((hasDerivAt_const τ' (1 / I)).sub ((hasDerivAt_id τ').div_const (β * I))).congr_deriv (by ring)
  · have hev : (fun t => deriv (fun s => dirichletGreen I β s t) τ) =ᶠ[𝓝 τ']
        (fun t => -(t / (β * I))) := by
      filter_upwards [eventually_lt_nhds hgt] with t ht
      exact (hasDerivAt_dirichletGreen_left_of_gt I β ht).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact (((hasDerivAt_id τ').div_const (β * I)).neg).congr_deriv (by ring)

/-- Exact integration-by-parts Green identity on `[0, β]` (`I ≠ 0, β > 0, s ∈ [0, β]`):
for `f, f', f''` with `HasDerivAt f (f' t) t`, `HasDerivAt f' (f'' t) t` and continuous `f', f''`
on `[0, β]`, `∫ t in 0..β, G(s, t; β) * (-I * f'' t) = f s - ((β - s)/β) f(0) - (s/β) f(β)`. -/
theorem dirichletGreen_ibp_identity {I β s : ℝ} (hI : I ≠ 0) (hβ : 0 < β) (hs : s ∈ Icc 0 β)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 β, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc 0 β, HasDerivAt f' (f'' t) t)
    (hcf' : ContinuousOn f' (Icc 0 β))
    (hcf'' : ContinuousOn f'' (Icc 0 β)) :
    ∫ t in (0 : ℝ)..β, dirichletGreen I β s t * (-I * f'' t) =
      f s - ((β - s) / β) * f 0 - (s / β) * f β := by
  have hsub1 : uIcc (0 : ℝ) s ⊆ Icc 0 β := by
    rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
  have hsub2 : uIcc s β ⊆ Icc 0 β := by
    rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1
  have hint1 : IntervalIntegrable (fun t => dirichletGreen I β s t * (-I * f'' t)) volume 0 s :=
    ((by unfold dirichletGreen; fun_prop : ContinuousOn (fun t => dirichletGreen I β s t) (uIcc 0 s)).mul
      (continuousOn_const.mul (hcf''.mono hsub1))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t => dirichletGreen I β s t * (-I * f'' t)) volume s β :=
    ((by unfold dirichletGreen; fun_prop : ContinuousOn (fun t => dirichletGreen I β s t) (uIcc s β)).mul
      (continuousOn_const.mul (hcf''.mono hsub2))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hL_eq : (∫ t in (0 : ℝ)..s, dirichletGreen I β s t * (-I * f'' t)) =
      -((β - s) / β) * ∫ t in (0 : ℝ)..s, t * f'' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hs.1] at ht
    rw [dirichletGreen_eq_min, min_eq_right ht.2]
    field_simp [hI, hβ.ne']
  have hL_ibp : (∫ t in (0 : ℝ)..s, t * f'' t) = s * f' s - (f s - f 0) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => t) (u' := fun _ : ℝ => (1 : ℝ)) (v := f') (v' := f'')
      (fun t _ => hasDerivAt_id t) (fun t ht => hf' t (hsub1 ht))
      continuousOn_const.intervalIntegrable (hcf''.mono hsub1).intervalIntegrable
    have hftc : (∫ t in (0 : ℝ)..s, (1 : ℝ) * f' t) = f s - f 0 := by
      simp only [one_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hf t (hsub1 ht)) (hcf'.mono hsub1).intervalIntegrable
    rw [h1, hftc]; ring
  have hR_eq : (∫ t in s..β, dirichletGreen I β s t * (-I * f'' t)) =
      -(s / β) * ∫ t in s..β, (β - t) * f'' t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hs.2] at ht
    rw [dirichletGreen_eq_min, min_eq_left ht.1]
    field_simp [hI, hβ.ne']
  have hR_ibp : (∫ t in s..β, (β - t) * f'' t) = -(β - s) * f' s + (f β - f s) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => β - t) (u' := fun _ : ℝ => (-1 : ℝ)) (v := f') (v' := f'')
      (fun t _ => ((hasDerivAt_const t β).sub (hasDerivAt_id t)).congr_deriv (by norm_num))
      (fun t ht => hf' t (hsub2 ht))
      continuousOn_const.intervalIntegrable (hcf''.mono hsub2).intervalIntegrable
    have hftc : (∫ t in s..β, (-1 : ℝ) * f' t) = -(f β - f s) := by
      simp only [neg_one_mul, intervalIntegral.integral_neg]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hf t (hsub2 ht)) (hcf'.mono hsub2).intervalIntegrable]
    rw [h1, hftc]; ring
  rw [hL_eq, hL_ibp, hR_eq, hR_ibp]
  field_simp [hβ.ne']; ring

/-- Under Dirichlet boundary conditions `f(0) = f(β) = 0`, for `I ≠ 0, β > 0, s ∈ [0, β]` and
`f, f', f''` with `HasDerivAt f (f' t) t`, `HasDerivAt f' (f'' t) t` and continuous `f', f''` on
`[0, β]`, `dirichletGreen` reproduces `f s` as the exact inverse of `-I d²/dt²`. -/
theorem dirichletGreen_reproduces_dirichlet {I β s : ℝ} (hI : I ≠ 0) (hβ : 0 < β) (hs : s ∈ Icc 0 β)
    {f f' f'' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 β, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc 0 β, HasDerivAt f' (f'' t) t)
    (hcf' : ContinuousOn f' (Icc 0 β))
    (hcf'' : ContinuousOn f'' (Icc 0 β))
    (hf0 : f 0 = 0) (hfβ : f β = 0) :
    ∫ t in (0 : ℝ)..β, dirichletGreen I β s t * (-I * f'' t) = f s := by
  rw [dirichletGreen_ibp_identity hI hβ hs hf hf' hcf' hcf'', hf0, hfβ]; ring

/-- Inner integration-by-parts formula `∫_0^β G(s, t; β) g'(t) dt = -(1/I) ∫_0^s g + (s/(β I)) ∫_0^β g`
for `I ≠ 0, β > 0, s ∈ [0, β]`, and `g, g'` with `HasDerivAt g (g' t) t` and continuous `g'` on
`[0, β]` (no boundary vanishing required). -/
lemma dirichletGreen_inner_deriv {I β s : ℝ} (hI : I ≠ 0) (hβ : 0 < β) (hs : s ∈ Icc 0 β)
    {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Icc 0 β, HasDerivAt g (g' t) t)
    (hcg' : ContinuousOn g' (Icc 0 β)) :
    ∫ t in (0 : ℝ)..β, dirichletGreen I β s t * g' t =
      -(1 / I) * (∫ t in (0 : ℝ)..s, g t) + (s / (β * I)) * (∫ t in (0 : ℝ)..β, g t) := by
  have hcg : ContinuousOn g (Icc 0 β) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hsub1 : uIcc (0 : ℝ) s ⊆ Icc 0 β := by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2
  have hsub2 : uIcc s β ⊆ Icc 0 β := by rw [uIcc_of_le hs.2]; exact Icc_subset_Icc_left hs.1
  have hint1 : IntervalIntegrable (fun t => dirichletGreen I β s t * g' t) volume 0 s :=
    ((by unfold dirichletGreen; fun_prop : ContinuousOn (fun t => dirichletGreen I β s t) (uIcc 0 s)).mul
      (hcg'.mono hsub1)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t => dirichletGreen I β s t * g' t) volume s β :=
    ((by unfold dirichletGreen; fun_prop : ContinuousOn (fun t => dirichletGreen I β s t) (uIcc s β)).mul
      (hcg'.mono hsub2)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hL : (∫ t in (0 : ℝ)..s, dirichletGreen I β s t * g' t) =
      ((β - s) / (β * I)) * (s * g s - ∫ t in (0 : ℝ)..s, g t) := by
    have hrew : (∫ t in (0 : ℝ)..s, dirichletGreen I β s t * g' t) =
        ((β - s) / (β * I)) * ∫ t in (0 : ℝ)..s, t * g' t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hs.1] at ht; rw [dirichletGreen_eq_min, min_eq_right ht.2]
      field_simp [hI, hβ.ne']
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => t) (u' := fun _ : ℝ => (1 : ℝ)) (v := g) (v' := g')
      (fun t _ => hasDerivAt_id t) (fun t ht => hg t (hsub1 ht))
      continuousOn_const.intervalIntegrable (hcg'.mono hsub1).intervalIntegrable
    rw [hrew, hibp]; simp only [one_mul, zero_mul, sub_zero]
  have hR : (∫ t in s..β, dirichletGreen I β s t * g' t) =
      (s / (β * I)) * (-(β - s) * g s + ∫ t in s..β, g t) := by
    have hrew : (∫ t in s..β, dirichletGreen I β s t * g' t) =
        (s / (β * I)) * ∫ t in s..β, (β - t) * g' t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hs.2] at ht; rw [dirichletGreen_eq_min, min_eq_left ht.1]
      field_simp [hI, hβ.ne']
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => β - t) (u' := fun _ : ℝ => (-1 : ℝ)) (v := g) (v' := g')
      (fun t _ => ((hasDerivAt_const t β).sub (hasDerivAt_id t)).congr_deriv (by norm_num))
      (fun t ht => hg t (hsub2 ht))
      continuousOn_const.intervalIntegrable (hcg'.mono hsub2).intervalIntegrable
    rw [hrew, hibp]
    simp only [sub_self, zero_mul, zero_sub, neg_one_mul, intervalIntegral.integral_neg, sub_neg_eq_add]
    ring
  have hsplit_g : (∫ t in (0 : ℝ)..β, g t) = (∫ t in (0 : ℝ)..s, g t) + ∫ t in s..β, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcg.mono hsub1).intervalIntegrable (hcg.mono hsub2).intervalIntegrable).symm
  rw [hL, hR, hsplit_g]
  field_simp [hI, hβ.ne']; ring

/-- **Distributional mixed-derivative identity (`Aghaie:2026pkf#EQ-12`, L457):**
for `f, f', g, g'` with `HasDerivAt f (f' s) s`, `HasDerivAt g (g' t) t`, and continuous `f', g'`
on `[0, β]` (`I ≠ 0, β > 0`),
`∫_0^β ∫_0^β G(s, t; β) f'(s) g'(t) dt ds = (1/I) ∫_0^β f g - (1/(β I)) (∫_0^β f)(∫_0^β g)`,
establishing `∂_τ ∂_{τ'} G(τ, τ'; β) = +(1 / I) δ(τ - τ') - 1 / (β I)` with exact signs. -/
theorem dirichletGreen_bilinear_deriv {I β : ℝ} (hI : I ≠ 0) (hβ : 0 < β)
    {f f' g g' : ℝ → ℝ}
    (hf : ∀ s ∈ Icc 0 β, HasDerivAt f (f' s) s)
    (hg : ∀ t ∈ Icc 0 β, HasDerivAt g (g' t) t)
    (hcf' : ContinuousOn f' (Icc 0 β))
    (hcg' : ContinuousOn g' (Icc 0 β)) :
    (∫ s in (0 : ℝ)..β, ∫ t in (0 : ℝ)..β, dirichletGreen I β s t * f' s * g' t) =
      (1 / I) * (∫ s in (0 : ℝ)..β, f s * g s) -
        (1 / (β * I)) * (∫ s in (0 : ℝ)..β, f s) * (∫ t in (0 : ℝ)..β, g t) := by
  have hcf : ContinuousOn f (Icc 0 β) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (Icc 0 β) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hIg : IntervalIntegrable g volume 0 β :=
    (hcg.mono (by rw [uIcc_of_le hβ.le])).intervalIntegrable
  let J : ℝ → ℝ := fun s => -(1 / I) * (∫ t in (0 : ℝ)..s, g t) + (s / (β * I)) * (∫ t in (0 : ℝ)..β, g t)
  let J' : ℝ → ℝ := fun s => -(1 / I) * g s + (1 / (β * I)) * (∫ t in (0 : ℝ)..β, g t)
  have hJ_eq : ∀ s ∈ uIcc (0 : ℝ) β,
      (∫ t in (0 : ℝ)..β, dirichletGreen I β s t * f' s * g' t) = J s * f' s := by
    intro s hs
    rw [uIcc_of_le hβ.le] at hs
    have hpull : (∫ t in (0 : ℝ)..β, dirichletGreen I β s t * f' s * g' t) =
        (∫ t in (0 : ℝ)..β, dirichletGreen I β s t * g' t) * f' s := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t _ => by ring
    rw [hpull, dirichletGreen_inner_deriv hI hβ hs hg hcg']
  rw [intervalIntegral.integral_congr hJ_eq]
  have hJ_cont : ContinuousOn J (uIcc 0 β) := by
    have hprim : ContinuousOn (fun s : ℝ => ∫ t in (0 : ℝ)..s, g t) (uIcc 0 β) :=
      intervalIntegral.continuousOn_primitive_interval
        (by rw [uIcc_of_le hβ.le]; exact hcg.integrableOn_Icc (μ := volume))
    exact (continuousOn_const.mul hprim).add
      ((continuousOn_id.div_const (β * I)).mul continuousOn_const)
  have hJ_deriv : ∀ s ∈ Ioo (min (0 : ℝ) β) (max (0 : ℝ) β), HasDerivAt J (J' s) s := by
    intro s hs
    rw [min_eq_left hβ.le, max_eq_right hβ.le] at hs
    have hs_mem : s ∈ Icc 0 β := Ioo_subset_Icc_self hs
    have hIgs : IntervalIntegrable g volume 0 s :=
      (hcg.mono (by rw [uIcc_of_le hs_mem.1]; exact Icc_subset_Icc_right hs_mem.2)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (𝓝 s) volume :=
      (hcg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hcont_s : ContinuousAt g s := hcg.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have h1 : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, g t) (g s) s :=
      intervalIntegral.integral_hasDerivAt_right hIgs hmeas hcont_s
    have h2 : HasDerivAt (fun u : ℝ => u / (β * I) * ∫ t in (0 : ℝ)..β, g t)
        ((1 / (β * I)) * ∫ t in (0 : ℝ)..β, g t) s :=
      ((hasDerivAt_id s).div_const (β * I)).mul_const _
    exact (h1.const_mul (-(1 / I))).add h2
  have hJ'_int : IntervalIntegrable J' volume 0 β := by
    have hJ'_cont : ContinuousOn J' (uIcc 0 β) := by
      rw [uIcc_of_le hβ.le]
      exact (continuousOn_const.mul hcg).add continuousOn_const
    exact hJ'_cont.intervalIntegrable
  have hf_int : IntervalIntegrable f' volume 0 β :=
    (hcf'.mono (by rw [uIcc_of_le hβ.le])).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := J) (u' := J') (v := f) (v' := f')
    hJ_cont (hcf.mono (by rw [uIcc_of_le hβ.le]))
    hJ_deriv (fun s hs => by
      rw [min_eq_left hβ.le, max_eq_right hβ.le] at hs
      exact hf s (Ioo_subset_Icc_self hs))
    hJ'_int hf_int
  have hJ0 : J 0 = 0 := by dsimp only [J]; simp
  have hJβ : J β = 0 := by
    dsimp only [J]; field_simp [hI, hβ.ne']; ring
  rw [hibp, hJ0, hJβ, zero_mul, zero_mul, sub_self, zero_sub]
  have hterm1 : IntervalIntegrable (fun s => -(1 / I) * (g s * f s)) volume 0 β :=
    (continuousOn_const.mul ((hcg.mul hcf).mono (by rw [uIcc_of_le hβ.le]))).intervalIntegrable
  have hterm2 : IntervalIntegrable (fun s => ((1 / (β * I)) * (∫ t in (0 : ℝ)..β, g t)) * f s) volume 0 β :=
    (continuousOn_const.mul (hcf.mono (by rw [uIcc_of_le hβ.le]))).intervalIntegrable
  have hsplit : (∫ s in (0 : ℝ)..β, J' s * f s) =
      (∫ s in (0 : ℝ)..β, -(1 / I) * (g s * f s)) +
        ∫ s in (0 : ℝ)..β, ((1 / (β * I)) * (∫ t in (0 : ℝ)..β, g t)) * f s := by
    rw [← intervalIntegral.integral_add hterm1 hterm2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    dsimp only [J']; ring
  rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hcomm : (∫ s in (0 : ℝ)..β, g s * f s) = ∫ s in (0 : ℝ)..β, f s * g s :=
    intervalIntegral.integral_congr fun s _ => mul_comm (g s) (f s)
  rw [hcomm]; ring

/-- **Exact finite-`β` fluctuation cancellation (`Aghaie:2026pkf#CLAIM-08`, `eq:chi_5`):**
multiplying the `[0, β]²` integral of `∂_τ ∂_{τ'} G(τ, τ'; β) = (1/I) δ(τ - τ') - 1/(β I)` (via
`LocalGlobal.windowIntegral`) by `1 / (4 π² β)` yields `0` identically for every `β > 0, I ≠ 0`. -/
theorem fluctuationSquareIntegral_eq_zero {I β : ℝ} (hI : I ≠ 0) (hβ : 0 < β) :
    ((4 * Real.pi ^ 2 * β : ℝ) : ℂ)⁻¹ *
      (∫ τ' in Icc (0 : ℝ) β,
        windowIntegral ((1 / I : ℝ) : ℂ) ((-(1 / (β * I)) : ℝ) : ℂ) 0 β τ') = 0 := by
  rw [setIntegral_windowIntegral _ _ hβ.le]
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hIC : (I : ℂ) ≠ 0 := by exact_mod_cast hI
  push_cast
  field_simp [hβC, hIC]; ring

/-- **Order-of-limit non-commutativity for the fluctuation integral alone
(`Aghaie:2026pkf#CLAIM-09`, `#CLAIM-16`):**
for `I > 0` and any window `[a, b]` with `a ≤ 0 ≤ b`, multiplying the `[0, β]²` integral of
`(1/I) δ(τ - τ') - 1/(β I)` by `1 / (4 π² β)` gives `0` at every finite `β > 0` (hence limit `0`
as `β → ∞`), whereas the smooth term `-1 / (β I)` tends pointwise to `0` as `β → ∞` and evaluating
`(1 / (4 π²)) * LocalGlobal.windowIntegral (1 / I) 0 a b 0` yields
`1 / (4 π² I) = rotorContactSusceptibility I ≠ 0`. -/
theorem fluctuation_order_noncommute {I : ℝ} (hI : 0 < I) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β : ℝ => ((4 * Real.pi ^ 2 * β : ℝ) : ℂ)⁻¹ *
      (∫ τ' in Icc (0 : ℝ) β,
        windowIntegral ((1 / I : ℝ) : ℂ) ((-(1 / (β * I)) : ℝ) : ℂ) 0 β τ'))
      atTop (𝓝 0) ∧
    Tendsto (fun β : ℝ => ((-(1 / (β * I)) : ℝ) : ℂ)) atTop (𝓝 0) ∧
    ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * windowIntegral ((1 / I : ℝ) : ℂ) 0 a b 0 =
      (rotorContactSusceptibility I : ℂ) ∧
    (0 : ℂ) ≠ (rotorContactSusceptibility I : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact (fluctuationSquareIntegral_eq_zero hI.ne' hβ).symm
  · have hreal : Tendsto (fun β : ℝ => -(1 / I) * β⁻¹) atTop (𝓝 (-(1 / I) * 0)) :=
      tendsto_inv_atTop_zero.const_mul (-(1 / I))
    rw [mul_zero] at hreal
    have hreal' : Tendsto (fun β : ℝ => -(1 / (β * I))) atTop (𝓝 0) :=
      hreal.congr fun β => by ring
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal'
  · rw [windowIntegral_eq _ _ 0 (le_trans ha hb)]
    have hmem : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
    simp only [hmem, ↓reduceIte, mul_zero, add_zero]
    unfold rotorContactSusceptibility
    push_cast; ring
  · have hpos : 0 < rotorContactSusceptibility I := by unfold rotorContactSusceptibility; positivity
    exact_mod_cast hpos.ne

/-! ## Section 2: Spectral Series, Integrated Momentum Correlator & Perturbative Curvature
(`Aghaie:2026pkf#EQ-13..#EQ-16`, `#EQ-47`, `#CLAIM-11`) -/

/-- Spectral expansion of the connected Euclidean momentum correlator
`C(τ) = ∑' k, w k * exp(-Δ k * |τ|)` (`w k = |⟨k|p|0⟩|² ≥ 0`, `Δ k = E_k - E_0 > 0`). -/
def spectralCorr {ι : Type*} (w Δ : ι → ℝ) (τ : ℝ) : ℝ :=
  ∑' k : ι, w k * Real.exp (-Δ k * |τ|)

/-- Excited-state spectral subtraction sum `M = ∑' k, w k / Δ k`. -/
def spectralMomentSum {ι : Type*} (w Δ : ι → ℝ) : ℝ :=
  ∑' k : ι, w k / Δ k

/-- Susceptibility from spectral subtraction (`Aghaie:2026pkf#EQ-47`, L517 & `#CLAIM-11`, L548):
`1 / (4 π² I) - (1 / (2 π² I²)) * ∑' k, w k / Δ k`. -/
def susceptibilitySpectral {ι : Type*} (I : ℝ) (w Δ : ι → ℝ) : ℝ :=
  1 / (4 * Real.pi ^ 2 * I) - (1 / (2 * Real.pi ^ 2 * I ^ 2)) * spectralMomentSum w Δ

/-- Smooth part of `δ² log Z / (δθ(τ) δθ(0))` at zero source (`Aghaie:2026pkf#EQ-13`, L490):
`-(c₁² / (4 π² I²)) + (1 / (4 π² I²)) * (c₁² + C(τ))`. -/
def logZSecondDerivSmooth {ι : Type*} (I c1 : ℝ) (w Δ : ι → ℝ) (τ : ℝ) : ℝ :=
  -(c1 ^ 2 / (4 * Real.pi ^ 2 * I ^ 2)) + (1 / (4 * Real.pi ^ 2 * I ^ 2)) * (c1 ^ 2 + spectralCorr w Δ τ)

/-- Free quantum-rotor ground-state energy branch `E₀(θ) = (θ / (2 π))² / (2 I)` (`#CLAIM-13`). -/
def rotorGroundEnergy (I θ : ℝ) : ℝ :=
  (θ / (2 * Real.pi)) ^ 2 / (2 * I)

/-- Elementary positive-time exponential integral `∫_{τ > 0} exp(-a * τ) dτ = 1 / a` (`a > 0`). -/
lemma lintegral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * τ)) = ENNReal.ofReal (1 / a) := by
  have hint : IntegrableOn (fun τ : ℝ => Real.exp (-a * τ)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0
  have hval : (∫ τ in Ioi (0 : ℝ), Real.exp (-a * τ)) = 1 / a := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (f := fun τ : ℝ => -(1 / a) * Real.exp (-a * τ))
      (f' := fun τ : ℝ => Real.exp (-a * τ))
      (a := 0) (m := 0)
      (by fun_prop)
      (fun τ _ => by
        have hd : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (-a * Real.exp (-a * τ)) τ := by
          have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) τ := by simpa using (hasDerivAt_id τ).const_mul (-a)
          simpa [mul_comm] using h1.exp
        have h2 := hd.const_mul (-(1 / a))
        have hsimp : -(1 / a) * (-a * Real.exp (-a * τ)) = Real.exp (-a * τ) := by
          field_simp [ha.ne']
        rwa [hsimp] at h2)
      hint
      (by
        have hlin : Tendsto (fun τ : ℝ => -a * τ) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (-(1 / a)))
    simpa using h
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun τ => (Real.exp_pos _).le)]

/-- Under `Summable (fun k => w k / Δ k)` (`w k ≥ 0, Δ k > 0`), the spectral series converges for
every `τ ≠ 0` (via `x * exp(-x) ≤ 1` for `x ≥ 0`). -/
theorem summable_spectralCorr_of_pos {ι : Type*} {w Δ : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hΔ : ∀ k, 0 < Δ k)
    (hsum : Summable (fun k => w k / Δ k)) {τ : ℝ} (hτ : τ ≠ 0) :
    Summable (fun k => w k * Real.exp (-Δ k * |τ|)) := by
  have habs : 0 < |τ| := abs_pos.mpr hτ
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k) (Real.exp_pos _).le) (fun k => ?_)
    (hsum.mul_left (1 / |τ|))
  have h1 : Δ k * |τ| ≤ Real.exp (Δ k * |τ|) := by linarith [Real.add_one_le_exp (Δ k * |τ|)]
  have h2 : Real.exp (-Δ k * |τ|) ≤ 1 / (Δ k * |τ|) := by
    rw [show -Δ k * |τ| = -(Δ k * |τ|) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (mul_pos (hΔ k) habs) h1
  have h3 := mul_le_mul_of_nonneg_left h2 (hw k)
  have h4 : w k * (1 / (Δ k * |τ|)) = (1 / |τ|) * (w k / Δ k) := by ring
  linarith

/-- Positive half-line Tonelli swap (`Aghaie:2026pkf#EQ-15`, L510-512):
for countable `ι`, `w k ≥ 0`, `Δ k > 0`, and `Summable (fun k => w k / Δ k)`,
`spectralCorr w Δ` is integrable on `(0, ∞)` and `∫_{τ > 0} spectralCorr w Δ τ dτ = ∑' k, w k / Δ k`. -/
theorem integral_Ioi_spectralCorr_eq {ι : Type*} [Countable ι] {w Δ : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hΔ : ∀ k, 0 < Δ k)
    (hsum : Summable (fun k => w k / Δ k)) :
    IntegrableOn (spectralCorr w Δ) (Ioi (0 : ℝ)) volume ∧
    (∫ τ in Ioi (0 : ℝ), spectralCorr w Δ τ) = spectralMomentSum w Δ := by
  have hlint : ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (spectralCorr w Δ τ) =
      ENNReal.ofReal (spectralMomentSum w Δ) := by
    have hcongr : ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (spectralCorr w Δ τ) =
        ∫⁻ τ in Ioi (0 : ℝ), ∑' k : ι, ENNReal.ofReal (w k * Real.exp (-Δ k * τ)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun τ hτ => ?_
      have hτpos : 0 < τ := hτ
      unfold spectralCorr
      rw [abs_of_pos hτpos]
      exact ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (hw k) (Real.exp_pos _).le)
        (by simpa [abs_of_pos hτpos] using summable_spectralCorr_of_pos hw hΔ hsum hτpos.ne')
    rw [hcongr, lintegral_tsum (fun k => by
      exact (ENNReal.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).measurable.aemeasurable)]
    have hterm : ∀ k : ι,
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (w k * Real.exp (-Δ k * τ)) =
          ENNReal.ofReal (w k / Δ k) := by
      intro k
      have hpull : ∀ τ : ℝ, ENNReal.ofReal (w k * Real.exp (-Δ k * τ)) =
          ENNReal.ofReal (w k) * ENNReal.ofReal (Real.exp (-Δ k * τ)) := fun τ =>
        ENNReal.ofReal_mul (hw k)
      have hmeas_k : Measurable (fun τ : ℝ => ENNReal.ofReal (Real.exp (-Δ k * τ))) :=
        (ENNReal.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
      simp_rw [hpull, lintegral_const_mul _ hmeas_k]
      rw [lintegral_Ioi_exp_neg_mul (hΔ k), ← ENNReal.ofReal_mul (hw k), mul_one_div]
    simp_rw [hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (hw k) (hΔ k).le) hsum).symm
  have hmeas : AEStronglyMeasurable (spectralCorr w Δ) (volume.restrict (Ioi (0 : ℝ))) := by
    have hm : Measurable (spectralCorr w Δ) := by
      unfold spectralCorr
      exact Measurable.tsum fun k =>
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).measurable
    exact hm.aestronglyMeasurable
  have hnonneg_all : ∀ τ : ℝ, 0 ≤ spectralCorr w Δ τ := fun τ =>
    tsum_nonneg fun k => mul_nonneg (hw k) (Real.exp_pos _).le
  have hfin : HasFiniteIntegral (spectralCorr w Δ) (volume.restrict (Ioi (0 : ℝ))) := by
    rw [HasFiniteIntegral]
    have hen : ∫⁻ τ in Ioi (0 : ℝ), ‖spectralCorr w Δ τ‖ₑ =
        ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (spectralCorr w Δ τ) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
      rw [Real.eNorm_eq_ofReal (hnonneg_all τ)]
    rw [hen, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg_all) hmeas, hlint]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun k => div_nonneg (hw k) (hΔ k).le)

/-- Evenness of the Euclidean spectral correlator `spectralCorr w Δ (-τ) = spectralCorr w Δ τ`. -/
theorem spectralCorr_even {ι : Type*} (w Δ : ι → ℝ) (τ : ℝ) :
    spectralCorr w Δ (-τ) = spectralCorr w Δ τ := by
  unfold spectralCorr
  simp only [abs_neg]

/-- **Full-line Tonelli integral of the spectral series (`Aghaie:2026pkf#EQ-15`, L507-513):**
for countable `ι`, `w k ≥ 0`, `Δ k > 0`, and `Summable (fun k => w k / Δ k)`,
`spectralCorr w Δ` is integrable on `ℝ` and `∫ τ : ℝ, spectralCorr w Δ τ = 2 * ∑' k, w k / Δ k`. -/
theorem integral_spectralCorr_eq_two_mul_tsum {ι : Type*} [Countable ι] {w Δ : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hΔ : ∀ k, 0 < Δ k)
    (hsum : Summable (fun k => w k / Δ k)) :
    Integrable (spectralCorr w Δ) volume ∧
    (∫ τ : ℝ, spectralCorr w Δ τ) = 2 * spectralMomentSum w Δ := by
  obtain ⟨hint_pos, hval_pos⟩ := integral_Ioi_spectralCorr_eq hw hΔ hsum
  have hneg_pre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
    ext x; simp
  have hint_neg : IntegrableOn (spectralCorr w Δ) (Iio (0 : ℝ)) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (0 : ℝ)) (f := spectralCorr w Δ) |>.mpr hint_pos
    rw [hneg_pre] at hcomp
    refine hcomp.congr_fun (fun τ _ => spectralCorr_even w Δ τ) measurableSet_Iio
  have hval_neg : (∫ τ in Iio (0 : ℝ), spectralCorr w Δ τ) = spectralMomentSum w Δ := by
    have h1 : (∫ τ in Iio (0 : ℝ), spectralCorr w Δ τ) =
        ∫ τ in Iio (0 : ℝ), spectralCorr w Δ (-τ) :=
      setIntegral_congr_fun measurableSet_Iio fun τ _ => (spectralCorr_even w Δ τ).symm
    rw [h1, ← hneg_pre, (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (spectralCorr w Δ) (Ioi (0 : ℝ)), hval_pos]
  have hae_Iic : (Iio (0 : ℝ) : Set ℝ) =ᵐ[volume] Iic (0 : ℝ) := Iio_ae_eq_Iic
  have hint_Iic : IntegrableOn (spectralCorr w Δ) (Iic (0 : ℝ)) volume :=
    hint_neg.congr_set_ae hae_Iic.symm
  have hval_Iic : (∫ τ in Iic (0 : ℝ), spectralCorr w Δ τ) = spectralMomentSum w Δ := by
    rw [← setIntegral_congr_set hae_Iic, hval_neg]
  have huniv : Iic (0 : ℝ) ∪ Ioi (0 : ℝ) = univ := Iic_union_Ioi
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioi (0 : ℝ)) := Iic_disjoint_Ioi le_rfl
  have hint_all : Integrable (spectralCorr w Δ) volume := by
    rw [← integrableOn_univ, ← huniv]
    exact hint_Iic.union hint_pos
  refine ⟨hint_all, ?_⟩
  rw [← setIntegral_univ, ← huniv, setIntegral_union hdisj measurableSet_Ioi hint_Iic hint_pos,
    hval_Iic, hval_pos]
  ring

/-- **Integrated momentum correlator equals spectral subtraction
(`Aghaie:2026pkf#EQ-14`, `#EQ-15`, `#EQ-47`, L495-518):**
for `I : ℝ`, countable `ι`, `w k ≥ 0`, `Δ k > 0`, and `Summable (fun k => w k / Δ k)`,
`1 / (4 π² I) - (1 / (4 π² I²)) * ∫ τ : ℝ, spectralCorr w Δ τ = susceptibilitySpectral I w Δ`. -/
theorem integratedMomentum_eq_spectralSubtraction {ι : Type*} [Countable ι]
    (I : ℝ) {w Δ : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hΔ : ∀ k, 0 < Δ k)
    (hsum : Summable (fun k => w k / Δ k)) :
    1 / (4 * Real.pi ^ 2 * I) - (1 / (4 * Real.pi ^ 2 * I ^ 2)) * (∫ τ : ℝ, spectralCorr w Δ τ) =
      susceptibilitySpectral I w Δ := by
  rw [(integral_spectralCorr_eq_two_mul_tsum hw hΔ hsum).2]
  unfold susceptibilitySpectral
  ring

/-- **Sign check passing from `#EQ-13` (L490) to `#EQ-14` (L495):**
for `I, c1 : ℝ` (with Mathlib's `a / 0 = 0` at `I = 0`), countable `ι`, `w k ≥ 0`, `Δ k > 0`, and
`Summable (fun k => w k / Δ k)`, the disconnected `c1² / (4 π² I²)` term in `logZSecondDerivSmooth`
cancels identically; negating the integrated contact-plus-smooth density
`-(1 / (4 π² I)) + ∫ logZSecondDerivSmooth` (matching the overall minus sign in `L479`) gives
`+susceptibilitySpectral I w Δ`, while omitting the minus sign yields
`-susceptibilitySpectral I w Δ`. -/
theorem logZSecondDeriv_sign_check {ι : Type*} [Countable ι]
    (I c1 : ℝ) {w Δ : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hΔ : ∀ k, 0 < Δ k)
    (hsum : Summable (fun k => w k / Δ k)) :
    (∀ τ : ℝ, logZSecondDerivSmooth I c1 w Δ τ =
      (1 / (4 * Real.pi ^ 2 * I ^ 2)) * spectralCorr w Δ τ) ∧
    -(-(1 / (4 * Real.pi ^ 2 * I)) + ∫ τ : ℝ, logZSecondDerivSmooth I c1 w Δ τ) =
      susceptibilitySpectral I w Δ ∧
    (-(1 / (4 * Real.pi ^ 2 * I)) + ∫ τ : ℝ, logZSecondDerivSmooth I c1 w Δ τ) =
      -susceptibilitySpectral I w Δ := by
  have hcancel : ∀ τ : ℝ, logZSecondDerivSmooth I c1 w Δ τ =
      (1 / (4 * Real.pi ^ 2 * I ^ 2)) * spectralCorr w Δ τ := by
    intro τ; unfold logZSecondDerivSmooth; ring
  have hint : (∫ τ : ℝ, logZSecondDerivSmooth I c1 w Δ τ) =
      (1 / (4 * Real.pi ^ 2 * I ^ 2)) * (∫ τ : ℝ, spectralCorr w Δ τ) := by
    simp_rw [hcancel, integral_const_mul]
  have hsub := integratedMomentum_eq_spectralSubtraction I hw hΔ hsum
  refine ⟨hcancel, ?_, ?_⟩
  · rw [hint]; linarith
  · rw [hint]; linarith

/-- **Perturbative ground-state slope and curvature (`Aghaie:2026pkf#EQ-16`, `#CLAIM-11`, L536-550):**
for any remainder `R` with derivative `R'` near `0` satisfying `R'(0) = 0` and `HasDerivAt R' 0 0`,
differentiating `E(θ) = E₀ + (c₁ / (2 π I)) θ + (1 / (8 π² I) - M / (4 π² I²)) θ² + R(θ)` once
and twice at `θ = 0` recovers `deriv E 0 = c₁ / (2 π I)` and
`deriv (deriv E) 0 = 1 / (4 π² I) - M / (2 π² I²)` (for all `I : ℝ`, with Mathlib's `a / 0 = 0`
at `I = 0`). -/
theorem perturbativeGroundEnergy_secondDeriv (I E0 c1 M : ℝ) {R R' : ℝ → ℝ}
    (hR : ∀ᶠ θ in 𝓝 (0 : ℝ), HasDerivAt R (R' θ) θ)
    (hR'0 : R' 0 = 0) (hR'' : HasDerivAt R' 0 0) :
    let E : ℝ → ℝ := fun θ =>
      E0 + (c1 / (2 * Real.pi * I)) * θ +
        (1 / (8 * Real.pi ^ 2 * I) - M / (4 * Real.pi ^ 2 * I ^ 2)) * θ ^ 2 + R θ
    deriv E 0 = c1 / (2 * Real.pi * I) ∧
    deriv (deriv E) 0 = 1 / (4 * Real.pi ^ 2 * I) - M / (2 * Real.pi ^ 2 * I ^ 2) := by
  intro E
  set a1 : ℝ := c1 / (2 * Real.pi * I)
  set a2 : ℝ := 1 / (8 * Real.pi ^ 2 * I) - M / (4 * Real.pi ^ 2 * I ^ 2)
  have hE_deriv : ∀ᶠ θ in 𝓝 (0 : ℝ), deriv E θ = a1 + 2 * a2 * θ + R' θ := by
    filter_upwards [hR] with θ hθ
    have hpoly : HasDerivAt (fun x : ℝ => E0 + a1 * x + a2 * x ^ 2) (a1 + 2 * a2 * θ) θ := by
      have h1 : HasDerivAt (fun x : ℝ => a1 * x) a1 θ := by
        simpa using (hasDerivAt_id θ).const_mul a1
      have h2 : HasDerivAt (fun x : ℝ => a2 * x ^ 2) (2 * a2 * θ) θ := by
        have hsq := (hasDerivAt_pow 2 θ).const_mul a2
        simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using hsq
      exact (((hasDerivAt_const θ E0).add h1).add h2).congr_deriv (by ring)
    exact (hpoly.add hθ).deriv
  have hderiv1 : deriv E 0 = a1 := by
    have h0 := hE_deriv.self_of_nhds
    rw [h0, hR'0]
    ring
  have hderiv2 : HasDerivAt (deriv E) (2 * a2) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hE_deriv
    have hlin : HasDerivAt (fun θ : ℝ => a1 + 2 * a2 * θ) (2 * a2) 0 :=
      ((hasDerivAt_const (0 : ℝ) a1).add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * a2))).congr_deriv
        (by ring)
    exact (hlin.add hR'').congr_deriv (by ring)
  refine ⟨hderiv1, ?_⟩
  rw [hderiv2.deriv]
  dsimp only [a2]
  ring

/-- Free quantum-rotor ground-state curvature (`Aghaie:2026pkf#CLAIM-11`, `#CLAIM-13`, L550, L573):
for `rotorGroundEnergy I θ = (θ / (2 π))² / (2 I)` (`I : ℝ`, using Mathlib's `a / 0 = 0` at `I = 0`),
`deriv (deriv (rotorGroundEnergy I)) 0 = rotorContactSusceptibility I`. -/
theorem rotorFreeGroundEnergy_secondDeriv (I : ℝ) :
    deriv (deriv (rotorGroundEnergy I)) 0 = rotorContactSusceptibility I := by
  have heq : rotorGroundEnergy I = fun θ =>
      (0 : ℝ) + (0 / (2 * Real.pi * I)) * θ +
        (1 / (8 * Real.pi ^ 2 * I) - 0 / (4 * Real.pi ^ 2 * I ^ 2)) * θ ^ 2 + 0 := by
    ext θ
    unfold rotorGroundEnergy
    ring
  rw [heq]
  have h := (perturbativeGroundEnergy_secondDeriv I 0 0 0
    (R := fun _ => (0 : ℝ)) (R' := fun _ => (0 : ℝ))
    (Eventually.of_forall fun θ => hasDerivAt_const θ (0 : ℝ))
    rfl (hasDerivAt_const (0 : ℝ) (0 : ℝ))).2
  rw [h]
  unfold rotorContactSusceptibility
  ring

/-! ## Section 3: Order of Limits for the Gaussian Second Moment (`Aghaie:2026pkf#EQ-17`, `#EQ-18`) -/

/-- Finite-cutoff Gaussian partition sum `∑_{|n| ≤ Δ} exp(-(2 π² I / β) n²)`. -/
def rotorCutoffDenom (I β : ℝ) (Δ : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ), Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2)

/-- Finite-cutoff Gaussian second-moment numerator `∑_{|n| ≤ Δ} n² exp(-(2 π² I / β) n²)`. -/
def rotorCutoffNum (I β : ℝ) (Δ : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ),
    (n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2)

/-- Finite-cutoff normalized second moment `R(I, β; Δ)` (`Aghaie:2026pkf#EQ-17`, L562):
`(1 / β) * (∑_{|n| ≤ Δ} n² exp(-(2 π² I / β) n²)) / (∑_{|n| ≤ Δ} exp(-(2 π² I / β) n²))`. -/
def rotorCutoffSecondMoment (I β : ℝ) (Δ : ℕ) : ℝ :=
  (1 / β) * (rotorCutoffNum I β Δ / rotorCutoffDenom I β Δ)

/-- Unrestricted Gaussian partition sum `∑'_{n : ℤ} exp(-(2 π² I / β) n²)`. -/
def rotorFullDenom (I β : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2)

/-- Unrestricted Gaussian second-moment numerator `∑'_{n : ℤ} n² exp(-(2 π² I / β) n²)`. -/
def rotorFullNum (I β : ℝ) : ℝ :=
  ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2)

/-- Unrestricted normalized second moment `R_∞(I, β)` (`Aghaie:2026pkf#EQ-18`, L568):
`(1 / β) * (∑' n, n² exp(-(2 π² I / β) n²)) / (∑' n, exp(-(2 π² I / β) n²))`. -/
def rotorFullSecondMoment (I β : ℝ) : ℝ :=
  (1 / β) * (rotorFullNum I β / rotorFullDenom I β)

/-- Poisson-dual second-moment ratio
`(∑'_{k : ℤ} k² exp(-(β / (2 I)) k²)) / (∑'_{k : ℤ} exp(-(β / (2 I)) k²))`. -/
def rotorDualRatio (I β : ℝ) : ℝ :=
  (∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2)) /
    (∑' k : ℤ, Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2))

/-- For all `I, β : ℝ` and `Δ : ℕ`, the finite-cutoff denominator satisfies `≥ 1 > 0`
(the `n = 0` term equals `1` and all terms are positive). -/
theorem rotorCutoffDenom_ge_one (I β : ℝ) (Δ : ℕ) :
    1 ≤ rotorCutoffDenom I β Δ := by
  unfold rotorCutoffDenom
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ) := by simp
  have hle := Finset.single_le_sum
    (f := fun n : ℤ => Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2))
    (fun n _ => (Real.exp_pos _).le) hmem
  simpa using hle

/-- Real Gaussian summability on `ℤ` for any power `j : ℕ` and positive rate `d > 0`. -/
lemma summable_int_pow_mul_exp_neg_sq {d : ℝ} (hd : 0 < d) (j : ℕ) :
    Summable fun n : ℤ => (n : ℝ) ^ j * Real.exp (-d * (n : ℝ) ^ 2) := by
  have hbase := summable_centered_gaussian d hd 0 j
  have hnorm : Summable fun n : ℤ => ‖(n : ℝ) ^ j * Real.exp (-d * (n : ℝ) ^ 2)‖ := by
    refine hbase.congr fun n => ?_
    simp [abs_of_pos (Real.exp_pos _)]
  exact hnorm.of_norm

/-- For `I > 0, β > 0`, the unrestricted Gaussian partition sum satisfies `≥ 1 > 0`. -/
theorem rotorFullDenom_ge_one {I β : ℝ} (hI : 0 < I) (hβ : 0 < β) :
    1 ≤ rotorFullDenom I β := by
  unfold rotorFullDenom
  have hd : 0 < 2 * Real.pi ^ 2 * I / β := by positivity
  have hsum : Summable fun n : ℤ => Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2) := by
    simpa [pow_zero, one_mul] using summable_int_pow_mul_exp_neg_sq hd 0
  have hle := hsum.le_tsum (0 : ℤ) (fun n _ => (Real.exp_pos _).le)
  simpa using hle

/-- Pointwise agreement between `RotorPoisson.weight (2 π I / β) 0 0 n` and the real Gaussian weight. -/
lemma weight_zero_zero_eq_real (I β : ℝ) (n : ℤ) :
    weight (2 * Real.pi * I / β) 0 0 n =
      (Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2) : ℂ) := by
  unfold weight
  rw [Complex.ofReal_exp]
  apply congrArg Complex.exp
  push_cast
  ring

/-- Odd finite-cutoff moment vanishes identically by `n ↦ -n` symmetry. -/
lemma cutoffMoment_one_Icc_eq_zero (I β : ℝ) (Δ : ℕ) :
    cutoffMoment (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) 1 (2 * Real.pi * I / β) 0 0 = 0 := by
  let S := Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)
  have hneg : ∑ n ∈ S, (n : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 n =
      ∑ n ∈ S, ((-n : ℤ) : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 (-n) := by
    refine Finset.sum_nbij (fun n : ℤ => -n) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [S, Finset.mem_Icc] at hn ⊢
      omega
    · intro a _ b _ hab; exact neg_inj.mp hab
    · intro n hn
      refine ⟨-n, ?_, neg_neg n⟩
      simp only [S, Finset.mem_coe, Finset.mem_Icc] at hn ⊢
      omega
    · intro n _; simp only [neg_neg]
  have hodd : ∑ n ∈ S, ((-n : ℤ) : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 (-n) =
      -(∑ n ∈ S, (n : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 n) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [weight_zero_zero_eq_real, weight_zero_zero_eq_real]
    simp [pow_one]
  unfold cutoffMoment
  have heq : (∑ n ∈ S, (n : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 n) =
      -(∑ n ∈ S, (n : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 n) := hneg.trans hodd
  have h2 : (2 : ℂ) * (∑ n ∈ S, (n : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 n) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Exact bridge between `rotorCutoffSecondMoment` (`#EQ-17`) and `LocalGlobal.cutoffVar` at `s = t = 0`
(for all `I, β : ℝ`, `Δ : ℕ`). -/
theorem rotorCutoffSecondMoment_eq_cutoffVar (I β : ℝ) (Δ : ℕ) :
    (rotorCutoffSecondMoment I β Δ : ℂ) =
      cutoffVar (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) I 0 0 β := by
  unfold rotorCutoffSecondMoment rotorCutoffNum rotorCutoffDenom cutoffVar normVar
  rw [cutoffMoment_one_Icc_eq_zero I β Δ]
  have h0 : cutoffMoment (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) 0 (2 * Real.pi * I / β) 0 0 =
      ((∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ),
        Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold cutoffMoment
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [pow_zero, one_mul, weight_zero_zero_eq_real]
  have h2 : cutoffMoment (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) 2 (2 * Real.pi * I / β) 0 0 =
      ((∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ),
        (n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold cutoffMoment
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [weight_zero_zero_eq_real, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_intCast]
  rw [h0, h2, zero_div, zero_pow two_ne_zero, sub_zero]
  push_cast
  ring

/-- Odd unrestricted winding moment vanishes identically by `Equiv.neg ℤ`. -/
lemma moment_one_zero_zero_eq_zero (I β : ℝ) :
    moment 1 I β 0 0 = 0 := by
  unfold moment
  have hneg := ((Equiv.neg ℤ).tsum_eq
    (fun n : ℤ => (n : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 n)).symm
  have hodd : (∑' n : ℤ, ((Equiv.neg ℤ n : ℤ) : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 (Equiv.neg ℤ n)) =
      -(∑' n : ℤ, (n : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 n) := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    change ((-n : ℤ) : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 (-n) = _
    rw [weight_zero_zero_eq_real, weight_zero_zero_eq_real]
    simp [pow_one]
  have heq := hneg.trans hodd
  have h2 : (2 : ℂ) * (∑' n : ℤ, (n : ℂ) ^ 1 * weight (2 * Real.pi * I / β) 0 0 n) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Exact bridge between `rotorFullSecondMoment` (`#EQ-18`) and `RotorPoisson.connected` at `s = t = 0`
(for all `I, β : ℝ`; nontrivial convergent Gaussian series when `I > 0, β > 0`, and both sides
default to `0` under Mathlib's `a / 0 = 0` and divergent `∑' = 0` conventions when `β = 0` or `I / β ≤ 0`). -/
theorem rotorFullSecondMoment_eq_connected (I β : ℝ) :
    (rotorFullSecondMoment I β : ℂ) = connected I β 0 0 := by
  unfold rotorFullSecondMoment rotorFullNum rotorFullDenom connected
  rw [moment_one_zero_zero_eq_zero I β, zero_div, zero_pow two_ne_zero, sub_zero]
  have h0 : moment 0 I β 0 0 =
      ((∑' n : ℤ, Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold moment
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [pow_zero, one_mul, weight_zero_zero_eq_real]
  have h2 : moment 2 I β 0 0 =
      ((∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold moment
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [weight_zero_zero_eq_real]
    push_cast; rfl
  rw [h0, h2]
  push_cast
  ring

/-- Elementary average of `n²` over `{-Δ, ..., Δ}` equals `Δ (Δ + 1) / 3`. -/
lemma sum_sq_Icc_div_card (Δ : ℕ) :
    (∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ), (n : ℝ) ^ 2) /
      ((Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)).card : ℝ) =
      (Δ : ℝ) * ((Δ : ℝ) + 1) / 3 := by
  have hsum : (∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ), (n : ℝ) ^ 2) =
      (Δ : ℝ) * ((Δ : ℝ) + 1) * (2 * (Δ : ℝ) + 1) / 3 := by
    induction Δ with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
          insert (-((k + 1 : ℕ) : ℤ)) (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : -((k + 1 : ℕ) : ℤ) ∉ insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
      push_cast; ring
  have hcard : ((Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)).card : ℝ) = 2 * (Δ : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hnat : ((Δ : ℤ) + 1 - -(Δ : ℤ)).toNat = 2 * Δ + 1 := by omega
    rw [hnat]
    push_cast; ring
  rw [hcard, hsum]
  have hpos : (2 * (Δ : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hpos]

/-- **Time-first scaled second moment (`Aghaie:2026pkf#EQ-17`, `#CLAIM-12`):**
for every fixed `Δ : ℕ` and `I : ℝ`, `β * rotorCutoffSecondMoment I β Δ → Δ (Δ + 1) / 3` as `β → ∞`. -/
theorem tendsto_beta_mul_rotorCutoffSecondMoment (I : ℝ) (Δ : ℕ) :
    Tendsto (fun β : ℝ => β * rotorCutoffSecondMoment I β Δ) atTop
      (𝓝 ((Δ : ℝ) * ((Δ : ℝ) + 1) / 3)) := by
  have hnum : Tendsto (fun β : ℝ => rotorCutoffNum I β Δ) atTop
      (𝓝 (∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ), (n : ℝ) ^ 2)) := by
    have hcont : Continuous (fun a : ℝ =>
        ∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ), (n : ℝ) ^ 2 * Real.exp (-a * (n : ℝ) ^ 2)) :=
      continuous_finsetSum _ fun n _ =>
        continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
    have h := hcont.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := 2 * Real.pi ^ 2 * I) |>.div_atTop tendsto_id)
    simpa [rotorCutoffNum, Function.comp_def, Real.exp_zero, mul_one] using h
  have hden : Tendsto (fun β : ℝ => rotorCutoffDenom I β Δ) atTop
      (𝓝 ((Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)).card : ℝ)) := by
    have hcont : Continuous (fun a : ℝ =>
        ∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ), Real.exp (-a * (n : ℝ) ^ 2)) :=
      continuous_finsetSum _ fun n _ =>
        Real.continuous_exp.comp (continuous_neg.mul continuous_const)
    have h := hcont.continuousAt.tendsto.comp
      (tendsto_const_nhds (x := 2 * Real.pi ^ 2 * I) |>.div_atTop tendsto_id)
    simpa [rotorCutoffDenom, Function.comp_def, Real.exp_zero] using h
  have hcard_ne : ((Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)).card : ℝ) ≠ 0 := by
    have hne : (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)).Nonempty := ⟨0, by simp⟩
    exact_mod_cast hne.card_pos.ne'
  have hdiv : Tendsto (fun β : ℝ => rotorCutoffNum I β Δ / rotorCutoffDenom I β Δ) atTop
      (𝓝 ((Δ : ℝ) * ((Δ : ℝ) + 1) / 3)) := by
    rw [← sum_sq_Icc_div_card Δ]
    exact hnum.div hden hcard_ne
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  unfold rotorCutoffSecondMoment
  field_simp [hβ.ne']

/-- **Time-first vanishing at fixed winding cutoff (`Aghaie:2026pkf#EQ-17`, `#CLAIM-12`, L562-565):**
for every fixed `Δ : ℕ` and `I : ℝ`, `rotorCutoffSecondMoment I β Δ → 0` as `β → ∞`. -/
theorem tendsto_rotorCutoffSecondMoment_atTop_beta (I : ℝ) (Δ : ℕ) :
    Tendsto (fun β : ℝ => rotorCutoffSecondMoment I β Δ) atTop (𝓝 0) := by
  have h := (tendsto_beta_mul_rotorCutoffSecondMoment I Δ).mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  field_simp [hβ.ne']

/-- Symmetric integer-interval partial sums of a summable `ℤ → ℝ` series converge to its `tsum`. -/
lemma tendsto_sum_Icc_of_summable {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun Δ : ℕ => ∑ n ∈ Finset.Icc (-(Δ : ℤ)) (Δ : ℤ), f n) atTop (𝓝 (∑' n : ℤ, f n)) := by
  have hIcc : Tendsto (fun Δ : ℕ => Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n ∈ s, -(M : ℤ) ≤ n ∧ n ≤ (M : ℤ) := by
      refine ⟨s.sup (fun n => n.natAbs), fun n hn => ?_⟩
      have hle : n.natAbs ≤ s.sup (fun m => m.natAbs) := Finset.le_sup hn
      omega
    refine ⟨M, fun Δ hΔ n hn => ?_⟩
    simp only [Finset.mem_Icc]
    have hMn := hM n hn
    omega
  exact hf.hasSum.comp hIcc

/-- **Inner cutoff removal (`Aghaie:2026pkf#EQ-18`, L568):**
for fixed `I > 0, β > 0`, `rotorCutoffSecondMoment I β Δ → rotorFullSecondMoment I β` as `Δ → ∞`. -/
theorem tendsto_rotorCutoffSecondMoment_atTop_cutoff {I β : ℝ} (hI : 0 < I) (hβ : 0 < β) :
    Tendsto (fun Δ : ℕ => rotorCutoffSecondMoment I β Δ) atTop (𝓝 (rotorFullSecondMoment I β)) := by
  have hd : 0 < 2 * Real.pi ^ 2 * I / β := by positivity
  have hsum0 : Summable fun n : ℤ => Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2) := by
    simpa [pow_zero, one_mul] using summable_int_pow_mul_exp_neg_sq hd 0
  have hsum2 : Summable fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-(2 * Real.pi ^ 2 * I / β) * (n : ℝ) ^ 2) :=
    summable_int_pow_mul_exp_neg_sq hd 2
  have hden_ne : rotorFullDenom I β ≠ 0 := by linarith [rotorFullDenom_ge_one hI hβ]
  unfold rotorFullDenom at hden_ne
  unfold rotorCutoffSecondMoment rotorFullSecondMoment rotorCutoffNum rotorCutoffDenom
    rotorFullNum rotorFullDenom
  exact ((tendsto_sum_Icc_of_summable hsum2).div (tendsto_sum_Icc_of_summable hsum0) hden_ne).const_mul (1 / β)

/-- Exact Poisson-dual representation of `rotorFullSecondMoment I β` (`I > 0, β > 0`),
derived directly from `RotorPoisson.connected_eq_image_variance` at `s = t = 0, r = 0`. -/
theorem rotorFullSecondMoment_eq_dual {I β : ℝ} (hI : 0 < I) (hβ : 0 < β) :
    rotorFullSecondMoment I β =
      rotorContactSusceptibility I - (β / (4 * Real.pi ^ 2 * I ^ 2)) * rotorDualRatio I β := by
  have hdual_d : 0 < β / (2 * I) := by positivity
  have hsum0_d : Summable fun k : ℤ => Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2) := by
    simpa [pow_zero, one_mul] using summable_int_pow_mul_exp_neg_sq hdual_d 0
  have hden_ge : 1 ≤ ∑' k : ℤ, Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2) := by
    simpa using hsum0_d.le_tsum (0 : ℤ) (fun k _ => (Real.exp_pos _).le)
  have himg_term (j : ℕ) (k : ℤ) :
      ((k : ℂ) - (0 : ℤ)) ^ j * Complex.exp
        (-(β : ℂ) / (2 * (I : ℂ)) * (((k : ℂ) - (0 : ℝ)) ^ 2 - ((0 : ℤ) - (0 : ℝ)) ^ 2) +
          2 * (Real.pi : ℂ) * Complex.I * (0 : ℝ) * ((k : ℂ) - (0 : ℤ))) =
      (((k : ℝ) ^ j * Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
    simp only [Int.cast_zero, Complex.ofReal_zero, sub_zero, mul_zero, zero_mul, add_zero, zero_pow two_ne_zero]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
    apply congrArg ((k : ℂ) ^ j * ·)
    apply congrArg Complex.exp
    push_cast; ring
  have himg0 : imageMoment 0 I β 0 0 0 =
      ((∑' k : ℤ, Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold imageMoment
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    simpa [pow_zero, one_mul] using himg_term 0 k
  have himg2 : imageMoment 2 I β 0 0 0 =
      ((∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold imageMoment
    rw [Complex.ofReal_tsum]
    exact tsum_congr (himg_term 2)
  have himg1 : imageMoment 1 I β 0 0 0 = 0 := by
    have hreal : imageMoment 1 I β 0 0 0 =
        ((∑' k : ℤ, (k : ℝ) * Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
      unfold imageMoment
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => ?_
      simpa [pow_one] using himg_term 1 k
    rw [hreal]
    have hneg := ((Equiv.neg ℤ).tsum_eq
      (fun k : ℤ => (k : ℝ) * Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2))).symm
    have hodd : (∑' k : ℤ, ((Equiv.neg ℤ k : ℤ) : ℝ) * Real.exp (-(β / (2 * I)) * ((Equiv.neg ℤ k : ℤ) : ℝ) ^ 2)) =
        -(∑' k : ℤ, (k : ℝ) * Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2)) := by
      rw [← tsum_neg]
      refine tsum_congr fun k => ?_
      change ((-k : ℤ) : ℝ) * Real.exp (-(β / (2 * I)) * ((-k : ℤ) : ℝ) ^ 2) = _
      push_cast
      simp
    have hzero : (∑' k : ℤ, (k : ℝ) * Real.exp (-(β / (2 * I)) * (k : ℝ) ^ 2)) = 0 := by
      linarith [hneg.trans hodd]
    rw [hzero]
    simp
  have hZ : imageMoment 0 I β 0 0 0 ≠ 0 := by
    rw [himg0]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hconn := (connected_eq_image_variance I β 0 0 0 hI hβ hZ).2
  rw [← rotorFullSecondMoment_eq_connected I β, himg1, himg0, himg2] at hconn
  apply Complex.ofReal_injective
  rw [hconn]
  unfold rotorDualRatio
  simp only [mul_zero, zero_div, sub_zero]
  push_cast
  ring

/-- **Sum-first infinite-time limit (`Aghaie:2026pkf#EQ-18`, `#CLAIM-13`, L568-574):**
for `I > 0`, `rotorFullSecondMoment I β → 1 / (4 π² I) = rotorContactSusceptibility I` as `β → ∞`. -/
theorem tendsto_rotorFullSecondMoment_atTop_beta {I : ℝ} (hI : 0 < I) :
    Tendsto (fun β : ℝ => rotorFullSecondMoment I β) atTop (𝓝 (rotorContactSusceptibility I)) := by
  have hnt : ∀ r : ℤ, (0 : ℝ) ≠ (r : ℝ) + 1 / 2 := by
    intro r hr
    have h2 : (2 * r + 1 : ℤ) = 0 := by
      have : ((2 * r + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    omega
  have hC := (connected_tendsto_contact_off_half_integer I 0 0 hI hnt).2
  have hre : Tendsto (fun β : ℝ => (connected I β 0 0).re) atTop
      (𝓝 ((rotorContactSusceptibility I : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hC
  simpa [← rotorFullSecondMoment_eq_connected I] using hre

/-- **Order-of-limits non-commutativity for the Gaussian second moment
(`Aghaie:2026pkf#EQ-17`, `#EQ-18`, `#CLAIM-12`, `#CLAIM-13`):**
for `I > 0`, taking `β → ∞` at any fixed `Δ` gives `0`, whereas taking `Δ → ∞` first and then
`β → ∞` gives `rotorContactSusceptibility I = 1 / (4 π² I) ≠ 0`. -/
theorem secondMoment_order_noncommute {I : ℝ} (hI : 0 < I) :
    (∀ Δ : ℕ, Tendsto (fun β : ℝ => rotorCutoffSecondMoment I β Δ) atTop (𝓝 0)) ∧
    (∀ β : ℝ, 0 < β →
      Tendsto (fun Δ : ℕ => rotorCutoffSecondMoment I β Δ) atTop (𝓝 (rotorFullSecondMoment I β))) ∧
    Tendsto (fun β : ℝ => rotorFullSecondMoment I β) atTop (𝓝 (rotorContactSusceptibility I)) ∧
    (0 : ℝ) ≠ rotorContactSusceptibility I := by
  refine ⟨fun Δ => tendsto_rotorCutoffSecondMoment_atTop_beta I Δ,
    fun β hβ => tendsto_rotorCutoffSecondMoment_atTop_cutoff hI hβ,
    tendsto_rotorFullSecondMoment_atTop_beta hI, ?_⟩
  have hpos : 0 < rotorContactSusceptibility I := by unfold rotorContactSusceptibility; positivity
  exact hpos.ne

/-- **Local vs. global susceptibility comparison (`Aghaie:2026pkf#CLAIM-17`, linking `T001-57`):**
specialization of `LocalGlobal.order_of_limits` to the symmetric zero-twist cutoff `[-Δ, Δ]` (`I > 0`,
`a ≤ 0 ≤ b`): global susceptibility tends to `0` (time first) vs. `1 / (4 π² I) ≠ 0` (sum first),
while local window susceptibility tends to `1 / (4 π² I)` in both orders. -/
theorem rotor_local_global_order_of_limits {I : ℝ} (hI : 0 < I) (Δ : ℕ)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    rotorContactSusceptibility I ≠ 0 ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility I)
      (cutoffVar (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) I 0 0 β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility I) (connected I β 0 0) β) atTop
      (𝓝 (rotorContactSusceptibility I : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility I)
      (cutoffVar (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) I 0 0 β) β a b) atTop
      (𝓝 (rotorContactSusceptibility I : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility I) (connected I β 0 0) β a b) atTop
      (𝓝 (rotorContactSusceptibility I : ℂ)) := by
  have hnt : ∀ r : ℤ, (0 : ℝ) ≠ (r : ℝ) + 1 / 2 := by
    intro r hr
    have h2 : (2 * r + 1 : ℤ) = 0 := by
      have : ((2 * r + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    omega
  have hK : cutoffMoment (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) 0 0 0 0 ≠ 0 := by
    rw [cutoff_zero_twist_denominator]
    have hne : (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)).Nonempty := ⟨0, by simp⟩
    exact_mod_cast hne.card_pos.ne'
  exact order_of_limits (Finset.Icc (-(Δ : ℤ)) (Δ : ℤ)) I 0 0 hI hnt hK ha hb

/-! ## Section 4: Contact-Term Comparison with `Ai:2025quf` & Printed `#EQ-19` Discrepancy
(`Aghaie:2026pkf#EQ-19`, `#CLAIM-14`, `#CLAIM-16`, `#CLAIM-17`) -/

/-- **Printed `#EQ-19` (L581 & L585-586) discrepancy check:**
for `I > 0`, the printed L581 coefficient `1 / (4 π² I²)` equals the L497/L586 coefficient
`1 / (4 π² I)` **if and only if** `I = 1`, and the L490 contact coefficient `-(1 / (4 π² I))`
differs in sign from `+1 / (4 π² I)` (so L585 requires the overall minus sign from L479). -/
theorem eq19_printed_discrepancy {I : ℝ} (hI : 0 < I) :
    (1 / (4 * Real.pi ^ 2 * I ^ 2) = 1 / (4 * Real.pi ^ 2 * I) ↔ I = 1) ∧
    -(1 / (4 * Real.pi ^ 2 * I)) ≠ 1 / (4 * Real.pi ^ 2 * I) := by
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  refine ⟨⟨fun h => ?_, fun h => by rw [h, one_pow]⟩, ?_⟩
  · field_simp [hI.ne', hπ] at h
    exact h.symm
  · have hpos : 0 < 1 / (4 * Real.pi ^ 2 * I) := by positivity
    linarith

/-- **Exact finite-`β` cancellation of the algebraic Dirichlet background (`I > 0, β > 0`):**
combining the Dirichlet fluctuation background `-1 / (4 π² β I)` (`#EQ-12`) with the unrestricted
winding-sector background `(1 / β) * rotorFullSecondMoment I β` (`#EQ-18`) cancels the `O(1/β)`
algebraic term identically, yielding `-(1 / (4 π² I²)) * rotorDualRatio I β` and matching
`LocalGlobal.smoothConn (rotorContactSusceptibility I) (connected I β 0 0) β`. -/
theorem combinedKernel_algebraic_cancellation {I β : ℝ} (hI : 0 < I) (hβ : 0 < β) :
    -(1 / (4 * Real.pi ^ 2 * β * I)) + (1 / β) * rotorFullSecondMoment I β =
      -(1 / (4 * Real.pi ^ 2 * I ^ 2)) * rotorDualRatio I β ∧
    ((-(1 / (4 * Real.pi ^ 2 * β * I)) + (1 / β) * rotorFullSecondMoment I β : ℝ) : ℂ) =
      smoothConn (rotorContactSusceptibility I) (connected I β 0 0) β := by
  refine ⟨?_, ?_⟩
  · rw [rotorFullSecondMoment_eq_dual hI hβ]
    unfold rotorContactSusceptibility
    field_simp [hI.ne', hβ.ne', Real.pi_ne_zero]
    ring
  · rw [← rotorFullSecondMoment_eq_connected I β]
    unfold smoothConn rotorContactSusceptibility
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hI.ne', Complex.ofReal_ne_zero.mpr hβ.ne',
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring

/-- The combined finite-`β` smooth background vanishes as `β → ∞` (`I > 0`). -/
theorem tendsto_combinedKernel_background {I : ℝ} (hI : 0 < I) :
    Tendsto (fun β : ℝ => -(1 / (4 * Real.pi ^ 2 * β * I)) + (1 / β) * rotorFullSecondMoment I β)
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => -(1 / (4 * Real.pi ^ 2 * I)) * β⁻¹) atTop
      (𝓝 (-(1 / (4 * Real.pi ^ 2 * I)) * 0)) :=
    tendsto_inv_atTop_zero.const_mul (-(1 / (4 * Real.pi ^ 2 * I)))
  rw [mul_zero] at h1
  have h2 : Tendsto (fun β : ℝ => β⁻¹ * rotorFullSecondMoment I β) atTop
      (𝓝 (0 * rotorContactSusceptibility I)) :=
    tendsto_inv_atTop_zero.mul (tendsto_rotorFullSecondMoment_atTop_beta hI)
  rw [zero_mul] at h2
  have hadd : Tendsto (fun β : ℝ =>
      -(1 / (4 * Real.pi ^ 2 * I)) * β⁻¹ + β⁻¹ * rotorFullSecondMoment I β) atTop (𝓝 (0 + 0)) :=
    h1.add h2
  rw [add_zero] at hadd
  refine hadd.congr fun β => ?_
  ring

/-- **Large-gauge invariance implication vs. converse (`Aghaie:2026pkf#CLAIM-14`, L590):**
for integer momentum eigenvalues `p : ℤ`, `p = 0` implies `exp(2 π i p) = 1`, whereas the converse
fails (witnessed by `p = 1 ≠ 0` with `exp(2 π i) = 1`). -/
theorem zero_momentum_implies_shift_invariant_not_iff :
    (∀ p : ℤ, p = 0 → Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ)) = 1) ∧
    ∃ p : ℤ, p ≠ 0 ∧ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (p : ℂ)) = 1 := by
  refine ⟨fun p hp => by simp [hp], ⟨1, one_ne_zero, ?_⟩⟩
  simp [Complex.exp_two_pi_mul_I]

/-! ## Section 5: Source-Linked `ProvenanceRecord`s (`Aghaie:2026pkf#EQ-12..#EQ-19`, `#EQ-47`) -/

def eq12_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_227.dirichletGreen_bilinear_deriv"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 448
    lineEnd := 458
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-05"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq15_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-15"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_227.integral_spectralCorr_eq_two_mul_tsum"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 507
    lineEnd := 513
    latexLabel := some "eq:ts from pi 2"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-01"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq47_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-47"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_227.integratedMomentum_eq_spectralSubtraction"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 515
    lineEnd := 518
    latexLabel := some "eq:ts from methodB"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-01"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq16_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_227.perturbativeGroundEnergy_secondDeriv"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 536
    lineEnd := 543
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-01"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-04"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq17_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_227.tendsto_rotorCutoffSecondMoment_atTop_beta"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 559
    lineEnd := 564
    latexLabel := some "eq:chiDelta"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-05"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-02"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq18_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_227.secondMoment_order_noncommute"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 565
    lineEnd := 570
    latexLabel := some "eq:chiFinal"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-01"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq19_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_227.eq19_printed_discrepancy"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 577
    lineEnd := 586
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-06"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end
end LeanHEP.Topics.StrongCP.Extensions.T001_227
