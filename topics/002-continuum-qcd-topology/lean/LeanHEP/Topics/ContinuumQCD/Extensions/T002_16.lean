/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_12

/-!
# T002-16: Finite response formulas for bounded measurable charges (unit observable)

Consults `YM.Massive.Regulator.gaugeRate`, `YM.Massive.Regulator.continuous_gaugeRate`,
`YM.Massive.Regulator.partition`, `YM.Massive.Regulator.Z`, and `YM.Massive.Regulator.Z_real`
in `YM.Massive.Finite.Core`, `YM.Wilson.prior` in `YM.Wilson.Law`, `YM.QCD.Lat.Grid` in
`YM.QCD.Lattice.Stencil`, and `YM.QCD.su` / `YM.Gauge.probHaar` / `YM.Gauge.preserve_two_sided`
in `YM.QCD.Group` / `YM.Gauge.MatrixGroup`, comparing directly against
`LeanHEP.Topics.ContinuumQCD.Extensions.T002_10` and
`LeanHEP.Topics.ContinuumQCD.Extensions.T002_12`.

Scope: Restricted throughout to the unit observable (`1`) at a fixed finite regulator
`R : YM.Massive.Regulator n F` and fixed real volume parameter `V : ℝ`. No claim is made about
continuum or infinite-volume limits, nor about non-unit Grassmann insertions.

Because upstream `YM.QCD.Lat.Insertion` contains only continuous functions on `Grid n`, we
define the tilted partition function, unit average, nonvanishing domain, absolute first moment,
first/second moments, and principal-branch vacuum-energy density for an arbitrary real charge
`Q : Grid n → ℝ` directly by Bochner integrals against `R.gaugeRate ∂prior su n`:
- `measTiltedZ R Q t := ∫ U, Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) ∂prior su n`,
- `measTiltedUnitAverage R Q t := R.Z⁻¹ * measTiltedZ R Q t`,
- `measNonvanishingDomain R Q := {t : ℝ | measTiltedUnitAverage R Q t ≠ 0}`,
- `measChargeMomentAbs R Q := ∫ U, |Q U| * |R.gaugeRate U| ∂prior su n`,
- `measFirstMoment R Q := R.Z⁻¹ * ((∫ U, Q U * R.gaugeRate U ∂prior su n : ℝ) : ℂ)`,
- `measSecondMoment R Q := R.Z⁻¹ * ((∫ U, (Q U) ^ 2 * R.gaugeRate U ∂prior su n : ℝ) : ℂ)`,
- `measVacuumEnergyDensity R Q V t := -(Complex.log (measTiltedUnitAverage R Q t) / (V : ℂ))`.

Main results proved in this file:

1. **Exact agreement on continuous charges (`agreement_of_continuous`):**
   Every continuous `Q : C(Grid n, ℝ)` satisfies `IsBoundedMeasurable Q` (Borel measurable and
   uniformly bounded on compact `Grid n`), and all seven direct integral definitions agree
   identically with the corresponding `T002_10` and `T002_12` definitions.

2. **Surviving `T002-10` nonvanishing-domain and Lipschitz results:**
   - Integrability of `U ↦ exp(i t Q U) * R.gaugeRate U` requires only `Measurable Q`
     (`integrable_measTilted_integrand`).
   - Under `IsBoundedMeasurable Q` (`Measurable Q ∧ ∃ B : ℝ, ∀ U, |Q U| ≤ B`), proves
     integrability of `U ↦ exp(i t Q U) * (Q U) ^ k * R.gaugeRate U` for every `k : ℕ`,
     global Lipschitz continuity `‖measTiltedZ R Q t - measTiltedZ R Q s‖ ≤ measChargeMomentAbs R Q * |t - s|`,
     continuity of `measTiltedZ R Q` and `measTiltedUnitAverage R Q`, openness of
     `measNonvanishingDomain R Q`, the exact characterization
     `(∃ δ > 0, ∀ t, |t| < δ → t ∈ measNonvanishingDomain R Q) ↔ R.Z ≠ 0`,
     the explicit slit-plane radius `|t| < ‖R.Z‖ / (measChargeMomentAbs R Q + 1)` (under
     `R.Z ≠ 0`), the sharp Lipschitz radius `|t| < ‖R.Z‖ / measChargeMomentAbs R Q` (under
     `R.Z ≠ 0` and `0 < measChargeMomentAbs R Q`), global `measTiltedUnitAverage R Q t = 1`
     when `measChargeMomentAbs R Q = 0` and `R.Z ≠ 0`, and the positive-weight radius
     `|t| < Real.pi / (2 * Qmax)` under `Measurable Q`, `∀ U, |Q U| ≤ Qmax`, `0 < Qmax`,
     `∀ U, 0 ≤ R.gaugeRate U`, and `0 < R.Z.re`.

3. **Surviving `T002-12` moment, differentiation, curvature, and branch-invariance results:**
   Under `IsBoundedMeasurable Q`, proves `hasDerivAt_measPhase_pow` for every `k : ℕ` and
   every `t₀ : ℝ` via dominated convergence with uniform bound `|Q U| ^ (k + 1) * |R.gaugeRate U|`.
   From `k = 0` and `k = 1`, carries over verbatim:
   - `HasDerivAt (measVacuumEnergyDensity R Q V) (-(Complex.I * measFirstMoment R Q / (V : ℂ))) 0`,
   - `HasDerivAt (deriv (measVacuumEnergyDensity R Q V)) ((measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ)) 0`,
   - `iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = (measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ)`
     (under `hZ : R.Z ≠ 0` and `hV : 0 < V`, plus `measVacuumEnergyDensity_eq_zero_of_Z_eq_zero`
     and `measVacuumEnergyDensity_eq_zero_of_V_eq_zero` recording the degenerate totalizations),
   - for any local logarithm branch `L : ℝ → ℂ` continuous at `0` with
     `∀ᶠ t in 𝓝 (0 : ℝ), Complex.exp (L t) = measTiltedUnitAverage R Q t`, local uniqueness up to
     an integer multiple `(k : ℤ)` of `2 * Real.pi * Complex.I` and branch independence of first
     and second derivatives at `0` (under `hZ : R.Z ≠ 0`, `hV : 0 < V`),
   - unconditional reality (`im = 0`) of the moments and curvature formula, the variance-integral
     identity (under `R.Z ≠ 0` and `V ≠ 0`), and conditional nonnegativity under
     `∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`, and `0 < V`.

4. **What changes and fails when continuity of `Q` is dropped:**
   - **Vanishing-curvature criterion weakens strictly from pointwise to `prior su n`-a.e.:**
     Under `IsBoundedMeasurable Q`, `∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`, and `0 < V`,
     `iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = 0 ↔ ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q U = (measFirstMoment R Q).re`
     (`measCurvature_eq_zero_iff_ae_of_nonneg_gaugeRate`).
   - **Refutation of the pointwise vanishing criterion on `Grid n`:** Proving `prior su n {U₀} = 0`
     for every `U₀ : Grid n` (from left-invariance of `su.probHaar` on infinite `su.El`),
     shows that for EVERY regulator `R` with `∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`, and EVERY
     `V > 0`, the bounded Borel-measurable `{0, 1}`-valued indicator charge of a single positive-weight
     configuration `{U₀}` has `iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = 0` yet
     `R.gaugeRate U₀ ≠ 0 ∧ Q U₀ ≠ (measFirstMoment R Q).re`
     (`pointwise_vanishing_criterion_fails_for_bounded_measurable`).
   - **Contrast with `T002-15` (integer-valued charges need not have zero curvature):**
     For EVERY regulator `R` with `∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`, and EVERY `V > 0`,
     constructs a bounded Borel-measurable `{0, 1}`-valued indicator charge `Q` on `Grid n`
     with `0 < (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).re`
     (`exists_intValued_bounded_measurable_pos_curvature`).

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_16

open Filter MeasureTheory Set Topology
open YM (Gauge)
open YM.Lattice (Side)
open YM.QCD (su Hue Mat)
open YM.QCD.Lat (Grid)
open YM.Wilson (prior)
open YM.Massive
open LeanHEP.Topics.ContinuumQCD
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_02
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_12

/-! ## 1. Direct integral definitions for bounded measurable charges and continuous agreement -/

section Definitions

variable {n : Side} {F : ℕ}

/-- A real charge `Q : Grid n → ℝ` is bounded and Borel measurable. -/
def IsBoundedMeasurable (Q : Grid n → ℝ) : Prop :=
  Measurable Q ∧ ∃ B : ℝ, ∀ U : Grid n, |Q U| ≤ B

/-- Every continuous real charge on compact `Grid n` is bounded and Borel measurable. -/
theorem continuous_isBoundedMeasurable (Q : C(Grid n, ℝ)) :
    IsBoundedMeasurable (Q : Grid n → ℝ) := by
  refine ⟨Q.continuous.measurable, ?_⟩
  have hcomp : IsCompact (Set.range (fun U : Grid n => |Q U|)) :=
    isCompact_range Q.continuous.abs
  obtain ⟨B, hB⟩ := hcomp.bddAbove
  exact ⟨B, fun U => hB ⟨U, rfl⟩⟩

/-- Direct integral definition of the tilted partition function (unit observable) for a
real charge `Q : Grid n → ℝ`. -/
noncomputable def measTiltedZ (R : Regulator n F) (Q : Grid n → ℝ) (t : ℝ) : ℂ :=
  ∫ U : Grid n, Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) ∂prior su n

/-- Direct normalized tilted unit average `R.Z⁻¹ * measTiltedZ R Q t`. -/
noncomputable def measTiltedUnitAverage (R : Regulator n F) (Q : Grid n → ℝ) (t : ℝ) : ℂ :=
  R.Z⁻¹ * measTiltedZ R Q t

/-- Nonvanishing domain `{t : ℝ | measTiltedUnitAverage R Q t ≠ 0}`. -/
def measNonvanishingDomain (R : Regulator n F) (Q : Grid n → ℝ) : Set ℝ :=
  {t : ℝ | measTiltedUnitAverage R Q t ≠ 0}

/-- Direct absolute first charge moment `∫ U, |Q U| * |R.gaugeRate U| ∂prior su n`. -/
noncomputable def measChargeMomentAbs (R : Regulator n F) (Q : Grid n → ℝ) : ℝ :=
  ∫ U : Grid n, |Q U| * |R.gaugeRate U| ∂prior su n

/-- Direct first normalized charge moment against `R.gaugeRate ∂prior su n`. -/
noncomputable def measFirstMoment (R : Regulator n F) (Q : Grid n → ℝ) : ℂ :=
  R.Z⁻¹ * ((∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n : ℝ) : ℂ)

/-- Direct second normalized charge moment against `R.gaugeRate ∂prior su n`. -/
noncomputable def measSecondMoment (R : Regulator n F) (Q : Grid n → ℝ) : ℂ :=
  R.Z⁻¹ * ((∫ U : Grid n, (Q U) ^ 2 * R.gaugeRate U ∂prior su n : ℝ) : ℂ)

/-- Direct principal-branch finite vacuum-energy density `-(Complex.log (measTiltedUnitAverage R Q t) / V)`. -/
noncomputable def measVacuumEnergyDensity (R : Regulator n F) (Q : Grid n → ℝ)
    (V : ℝ) (t : ℝ) : ℂ :=
  -(Complex.log (measTiltedUnitAverage R Q t) / (V : ℂ))

/-- Exact agreement of all seven direct integral definitions with `T002_10` and `T002_12`
whenever `Q : C(Grid n, ℝ)` is continuous. -/
theorem agreement_of_continuous (R : Regulator n F) (Q : C(Grid n, ℝ)) (V : ℝ) :
    (∀ t : ℝ, measTiltedZ R Q t = tiltedZ R Q t) ∧
    (∀ t : ℝ, measTiltedUnitAverage R Q t = tiltedUnitAverage R Q t) ∧
    measNonvanishingDomain R Q = nonvanishingDomain R Q ∧
    measChargeMomentAbs R Q = chargeMomentAbs R Q ∧
    measFirstMoment R Q = firstMoment R Q ∧
    measSecondMoment R Q = secondMoment R Q ∧
    (∀ t : ℝ, measVacuumEnergyDensity R Q V t = vacuumEnergyDensity R Q V t) := by
  have hZ : ∀ t : ℝ, measTiltedZ R Q t = tiltedZ R Q t := fun t =>
    (tiltedZ_eq_integral R Q t).symm
  have hU : ∀ t : ℝ, measTiltedUnitAverage R Q t = tiltedUnitAverage R Q t := fun t => by
    unfold measTiltedUnitAverage
    rw [hZ t, ← tiltedUnitAverage_eq_inv_mul_tiltedZ]
  have hD : measNonvanishingDomain R Q = nonvanishingDomain R Q := by
    ext t
    simp [measNonvanishingDomain, nonvanishingDomain, hU t]
  have hAbs : measChargeMomentAbs R Q = chargeMomentAbs R Q := rfl
  have hm1 : measFirstMoment R Q = firstMoment R Q := (firstMoment_eq_integral R Q).symm
  have hm2 : measSecondMoment R Q = secondMoment R Q := (secondMoment_eq_integral R Q).symm
  have hE : ∀ t : ℝ, measVacuumEnergyDensity R Q V t = vacuumEnergyDensity R Q V t := fun t => by
    unfold measVacuumEnergyDensity vacuumEnergyDensity
    rw [hU t]
  exact ⟨hZ, hU, hD, hAbs, hm1, hm2, hE⟩

end Definitions

/-! ## 2. Survival of `T002-10` integrability, Lipschitz bounds, and nonvanishing domain -/

section NonvanishingDomain

variable {n : Side} {F : ℕ}

/-- Uniform upper bound on `|R.gaugeRate U|` over compact `Grid n`. -/
theorem exists_bound_abs_gaugeRate (R : Regulator n F) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ U : Grid n, |R.gaugeRate U| ≤ W := by
  obtain ⟨W, hW⟩ := (isCompact_range R.continuous_gaugeRate.abs).bddAbove
  refine ⟨max W 0, le_max_right W 0, fun U => (hW ⟨U, rfl⟩).trans (le_max_left W 0)⟩

/-- For any Borel-measurable real charge `Q` (without requiring boundedness of `Q`),
`U ↦ exp(i t Q U) * R.gaugeRate U` is `prior su n`-integrable for every `t : ℝ`. -/
theorem integrable_measTilted_integrand (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : Measurable Q) (t : ℝ) :
    Integrable (fun U : Grid n =>
      Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)) (prior su n) := by
  obtain ⟨W, _, hW⟩ := exists_bound_abs_gaugeRate R
  have hmeas : Measurable (fun U : Grid n =>
      Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)) :=
    ((Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hQ)))).mul
      (Complex.continuous_ofReal.measurable.comp R.continuous_gaugeRate.measurable))
  refine Integrable.of_bound hmeas.aestronglyMeasurable W (Eventually.of_forall fun U => ?_)
  have hphase : ‖Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ))‖ = 1 := by
    have harg : Complex.I * (t : ℂ) * (Q U : ℂ) = (((t * Q U : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hphase, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hW U

/-- For any bounded measurable charge `Q` and any `k : ℕ`, `U ↦ |Q U| ^ k * |R.gaugeRate U|`
is `prior su n`-integrable. -/
theorem integrable_meas_abs_pow (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (k : ℕ) :
    Integrable (fun U : Grid n => |Q U| ^ k * |R.gaugeRate U|) (prior su n) := by
  rcases hQ with ⟨hmeas, B, hB⟩
  obtain ⟨W, hW0, hW⟩ := exists_bound_abs_gaugeRate R
  have hB0 : 0 ≤ max B 0 := le_max_right B 0
  have hmeas' : Measurable (fun U : Grid n => |Q U| ^ k * |R.gaugeRate U|) :=
    (((continuous_abs.measurable.comp hmeas).pow_const k).mul R.continuous_gaugeRate.abs.measurable)
  refine Integrable.of_bound hmeas'.aestronglyMeasurable ((max B 0) ^ k * W)
    (Eventually.of_forall fun U => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) k) (abs_nonneg _))]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ((hB U).trans (le_max_left B 0)) k)
    (hW U) (abs_nonneg _) (pow_nonneg hB0 k)

/-- For any bounded measurable charge `Q`, any `k : ℕ`, and any `t : ℝ`,
`U ↦ exp(i t Q U) * (Q U : ℂ) ^ k * R.gaugeRate U` is `prior su n`-integrable. -/
theorem integrable_meas_phase_pow (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (k : ℕ) (t : ℝ) :
    Integrable (fun U : Grid n =>
      Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (Q U : ℂ) ^ k * (R.gaugeRate U : ℂ))
      (prior su n) := by
  have hdom := integrable_meas_abs_pow R Q hQ k
  have hmeas : Measurable (fun U : Grid n =>
      Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (Q U : ℂ) ^ k * (R.gaugeRate U : ℂ)) :=
    (((Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hQ.1))).mul
      ((Complex.continuous_ofReal.measurable.comp hQ.1).pow_const k)).mul
      (Complex.continuous_ofReal.measurable.comp R.continuous_gaugeRate.measurable))
  refine Integrable.mono' hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun U => ?_)
  have hphase : ‖Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ))‖ = 1 := by
    have harg : Complex.I * (t : ℂ) * (Q U : ℂ) = (((t * Q U : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hphase, one_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- Integrability of `|Q U| * |R.gaugeRate U|`, `Q U * R.gaugeRate U`, and
`(Q U) ^ 2 * R.gaugeRate U` under `IsBoundedMeasurable Q`. -/
theorem integrable_meas_moments (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) :
    Integrable (fun U : Grid n => |Q U| * |R.gaugeRate U|) (prior su n) ∧
    Integrable (fun U : Grid n => Q U * R.gaugeRate U) (prior su n) ∧
    Integrable (fun U : Grid n => (Q U) ^ 2 * R.gaugeRate U) (prior su n) := by
  have h1 : Integrable (fun U : Grid n => |Q U| * |R.gaugeRate U|) (prior su n) := by
    simpa only [pow_one] using integrable_meas_abs_pow R Q hQ 1
  have h2 : Integrable (fun U : Grid n => |Q U| ^ 2 * |R.gaugeRate U|) (prior su n) :=
    integrable_meas_abs_pow R Q hQ 2
  refine ⟨h1, ?_, ?_⟩
  · refine Integrable.mono' h1 (hQ.1.mul R.continuous_gaugeRate.measurable).aestronglyMeasurable
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul]
  · refine Integrable.mono' h2
      ((hQ.1.pow_const 2).mul R.continuous_gaugeRate.measurable).aestronglyMeasurable
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

theorem measChargeMomentAbs_nonneg (R : Regulator n F) (Q : Grid n → ℝ) :
    0 ≤ measChargeMomentAbs R Q :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Unconditional evaluation `measTiltedZ R Q 0 = R.Z` (via `Regulator.partition`). -/
theorem measTiltedZ_zero (R : Regulator n F) (Q : Grid n → ℝ) :
    measTiltedZ R Q 0 = R.Z := by
  unfold measTiltedZ
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    integral_complex_ofReal]
  exact R.partition.symm

/-- Evaluation `measTiltedUnitAverage R Q 0 = 1` when `hZ : R.Z ≠ 0`. -/
theorem measTiltedUnitAverage_zero_of_ne_zero (R : Regulator n F) (Q : Grid n → ℝ)
    (hZ : R.Z ≠ 0) :
    measTiltedUnitAverage R Q 0 = 1 := by
  unfold measTiltedUnitAverage
  rw [measTiltedZ_zero, inv_mul_cancel₀ hZ]

/-- Degenerate `R.Z = 0` collapse: `measTiltedUnitAverage R Q t = 0` for all `t : ℝ` and
`measNonvanishingDomain R Q = ∅`. -/
theorem measTiltedUnitAverage_eq_zero_of_Z_eq_zero (R : Regulator n F) (Q : Grid n → ℝ)
    (hZ : R.Z = 0) :
    (∀ t : ℝ, measTiltedUnitAverage R Q t = 0) ∧
    measNonvanishingDomain R Q = ∅ := by
  have hall : ∀ t : ℝ, measTiltedUnitAverage R Q t = 0 := fun t => by
    unfold measTiltedUnitAverage
    rw [hZ, inv_zero, zero_mul]
  refine ⟨hall, ?_⟩
  ext t
  simp [measNonvanishingDomain, hall t]

/-- Global Lipschitz estimate for `measTiltedZ R Q` under `IsBoundedMeasurable Q`. -/
theorem norm_measTiltedZ_sub_le (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (t s : ℝ) :
    ‖measTiltedZ R Q t - measTiltedZ R Q s‖ ≤ measChargeMomentAbs R Q * |t - s| := by
  unfold measTiltedZ measChargeMomentAbs
  rw [← integral_sub (integrable_measTilted_integrand R Q hQ.1 t)
    (integrable_measTilted_integrand R Q hQ.1 s)]
  have hbound : ∀ U : Grid n,
      ‖Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) -
        Complex.exp (Complex.I * (s : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)‖ ≤
      |Q U| * |R.gaugeRate U| * |t - s| := fun U => by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : Complex.I * (t : ℂ) * (Q U : ℂ) = Complex.I * ((t * Q U : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : Complex.I * (s : ℂ) * (Q U : ℂ) = Complex.I * ((s * Q U : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2]
    have hlip := norm_exp_I_mul_sub_le (t * Q U) (s * Q U)
    have hsub : |t * Q U - s * Q U| = |t - s| * |Q U| := by
      rw [← sub_mul, abs_mul]
    rw [hsub] at hlip
    calc
      ‖Complex.exp (Complex.I * ((t * Q U : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((s * Q U : ℝ) : ℂ))‖ * |R.gaugeRate U|
          ≤ (|t - s| * |Q U|) * |R.gaugeRate U| :=
        mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
      _ = |Q U| * |R.gaugeRate U| * |t - s| := by ring
  calc
    ‖∫ U : Grid n,
        (Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) -
          Complex.exp (Complex.I * (s : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)) ∂prior su n‖
        ≤ ∫ U : Grid n,
            ‖Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) -
              Complex.exp (Complex.I * (s : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)‖
            ∂prior su n := norm_integral_le_integral_norm _
    _ ≤ ∫ U : Grid n, (|Q U| * |R.gaugeRate U| * |t - s|) ∂prior su n := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((integrable_meas_moments R Q hQ).1.mul_const |t - s|) (Eventually.of_forall hbound)
    _ = (∫ U : Grid n, |Q U| * |R.gaugeRate U| ∂prior su n) * |t - s| :=
      integral_mul_const |t - s| _

/-- Continuity of `measTiltedZ R Q` under `IsBoundedMeasurable Q`. -/
theorem continuous_measTiltedZ (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) :
    Continuous (measTiltedZ R Q) := by
  refine Metric.continuous_iff.mpr fun t ε hε => ?_
  let M : ℝ := measChargeMomentAbs R Q + 1
  have hMpos : 0 < M := by linarith [measChargeMomentAbs_nonneg R Q]
  refine ⟨ε / M, div_pos hε hMpos, fun s hs => ?_⟩
  rw [dist_eq_norm]
  rw [Real.dist_eq] at hs
  have hlip := norm_measTiltedZ_sub_le R Q hQ s t
  have hle : measChargeMomentAbs R Q * |s - t| ≤ M * |s - t| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hlt : M * |s - t| < ε := by
    have := mul_lt_mul_of_pos_left hs hMpos
    rwa [mul_div_cancel₀ ε hMpos.ne'] at this
  linarith

/-- Continuity of `measTiltedUnitAverage R Q` under `IsBoundedMeasurable Q`. -/
theorem continuous_measTiltedUnitAverage (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) :
    Continuous (measTiltedUnitAverage R Q) :=
  continuous_const.mul (continuous_measTiltedZ R Q hQ)

/-- Openness of `measNonvanishingDomain R Q` under `IsBoundedMeasurable Q`. -/
theorem isOpen_measNonvanishingDomain (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) :
    IsOpen (measNonvanishingDomain R Q) :=
  isOpen_ne.preimage (continuous_measTiltedUnitAverage R Q hQ)

/-- Lower bound on `(measTiltedUnitAverage R Q t).re` under `IsBoundedMeasurable Q` and
`hZ : R.Z ≠ 0`. -/
theorem one_sub_lip_le_re_measTiltedUnitAverage (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (hZ : R.Z ≠ 0) (t : ℝ) :
    1 - ‖R.Z‖⁻¹ * measChargeMomentAbs R Q * |t| ≤ (measTiltedUnitAverage R Q t).re := by
  have hdiff : measTiltedUnitAverage R Q t - 1 = R.Z⁻¹ * (measTiltedZ R Q t - R.Z) := by
    unfold measTiltedUnitAverage
    rw [mul_sub, inv_mul_cancel₀ hZ]
  have hnorm : ‖measTiltedUnitAverage R Q t - 1‖ ≤ ‖R.Z‖⁻¹ * measChargeMomentAbs R Q * |t| := by
    rw [hdiff, norm_mul, norm_inv]
    have hlip := norm_measTiltedZ_sub_le R Q hQ t 0
    rw [measTiltedZ_zero, sub_zero] at hlip
    calc
      ‖R.Z‖⁻¹ * ‖measTiltedZ R Q t - R.Z‖
          ≤ ‖R.Z‖⁻¹ * (measChargeMomentAbs R Q * |t|) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (norm_nonneg _))
      _ = ‖R.Z‖⁻¹ * measChargeMomentAbs R Q * |t| := by ring
  have hre : 1 - (measTiltedUnitAverage R Q t).re ≤ ‖measTiltedUnitAverage R Q t - 1‖ := by
    have hsub : 1 - (measTiltedUnitAverage R Q t).re = -(measTiltedUnitAverage R Q t - 1).re := by
      simp
    rw [hsub]
    calc
      -(measTiltedUnitAverage R Q t - 1).re ≤ |(measTiltedUnitAverage R Q t - 1).re| :=
        neg_le_abs _
      _ ≤ ‖measTiltedUnitAverage R Q t - 1‖ := Complex.abs_re_le_norm _
  linarith

/-- Explicit slit-plane radius `δ = ‖R.Z‖ / (measChargeMomentAbs R Q + 1)` under
`IsBoundedMeasurable Q` and `hZ : R.Z ≠ 0`. -/
theorem measTiltedUnitAverage_mem_slitPlane_on_explicit_radius (R : Regulator n F)
    (Q : Grid n → ℝ) (hQ : IsBoundedMeasurable Q) (hZ : R.Z ≠ 0) :
    let δ : ℝ := ‖R.Z‖ / (measChargeMomentAbs R Q + 1)
    0 < δ ∧ ∀ t : ℝ, |t| < δ →
      0 < (measTiltedUnitAverage R Q t).re ∧
      measTiltedUnitAverage R Q t ∈ Complex.slitPlane ∧
      t ∈ measNonvanishingDomain R Q := by
  intro δ
  have hZpos : 0 < ‖R.Z‖ := norm_pos_iff.mpr hZ
  have hden : 0 < measChargeMomentAbs R Q + 1 := by linarith [measChargeMomentAbs_nonneg R Q]
  have hδ : 0 < δ := div_pos hZpos hden
  refine ⟨hδ, fun t ht => ?_⟩
  have hmul : measChargeMomentAbs R Q * |t| < ‖R.Z‖ := by
    have h1 : (measChargeMomentAbs R Q + 1) * |t| < ‖R.Z‖ := by
      have := mul_lt_mul_of_pos_left ht hden
      rwa [mul_div_cancel₀ ‖R.Z‖ hden.ne'] at this
    have h2 : measChargeMomentAbs R Q * |t| ≤ (measChargeMomentAbs R Q + 1) * |t| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hprod : ‖R.Z‖⁻¹ * measChargeMomentAbs R Q * |t| < 1 := by
    rw [mul_assoc]
    have := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hZpos)
    rwa [inv_mul_cancel₀ hZpos.ne'] at this
  have hre : 0 < (measTiltedUnitAverage R Q t).re := by
    linarith [one_sub_lip_le_re_measTiltedUnitAverage R Q hQ hZ t]
  have hslit : measTiltedUnitAverage R Q t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  exact ⟨hre, hslit, Complex.slitPlane_ne_zero hslit⟩

/-- Sharp Lipschitz radius `|t| < ‖R.Z‖ / measChargeMomentAbs R Q` under
`IsBoundedMeasurable Q`, `hZ : R.Z ≠ 0`, and `hM : 0 < measChargeMomentAbs R Q`. -/
theorem measTiltedUnitAverage_re_pos_of_lt_ratio (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (hZ : R.Z ≠ 0) (hM : 0 < measChargeMomentAbs R Q)
    {t : ℝ} (ht : |t| < ‖R.Z‖ / measChargeMomentAbs R Q) :
    0 < (measTiltedUnitAverage R Q t).re ∧
    measTiltedUnitAverage R Q t ∈ Complex.slitPlane ∧
    t ∈ measNonvanishingDomain R Q := by
  have hZpos : 0 < ‖R.Z‖ := norm_pos_iff.mpr hZ
  have hmul : measChargeMomentAbs R Q * |t| < ‖R.Z‖ := by
    have := mul_lt_mul_of_pos_left ht hM
    rwa [mul_div_cancel₀ ‖R.Z‖ hM.ne'] at this
  have hprod : ‖R.Z‖⁻¹ * measChargeMomentAbs R Q * |t| < 1 := by
    rw [mul_assoc]
    have := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hZpos)
    rwa [inv_mul_cancel₀ hZpos.ne'] at this
  have hre : 0 < (measTiltedUnitAverage R Q t).re := by
    linarith [one_sub_lip_le_re_measTiltedUnitAverage R Q hQ hZ t]
  have hslit : measTiltedUnitAverage R Q t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  exact ⟨hre, hslit, Complex.slitPlane_ne_zero hslit⟩

/-- Global unit average `measTiltedUnitAverage R Q t = 1` under `IsBoundedMeasurable Q`,
`hZ : R.Z ≠ 0`, and `hM : measChargeMomentAbs R Q = 0`. -/
theorem measTiltedUnitAverage_eq_one_of_momentAbs_eq_zero (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (hZ : R.Z ≠ 0) (hM : measChargeMomentAbs R Q = 0) (t : ℝ) :
    measTiltedUnitAverage R Q t = 1 := by
  have hlip := norm_measTiltedZ_sub_le R Q hQ t 0
  rw [measTiltedZ_zero, hM, zero_mul] at hlip
  have hnorm0 : ‖measTiltedZ R Q t - R.Z‖ = 0 := le_antisymm hlip (norm_nonneg _)
  have hZeq : measTiltedZ R Q t = R.Z := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  unfold measTiltedUnitAverage
  rw [hZeq, inv_mul_cancel₀ hZ]

/-- Exact characterization of a nonvanishing neighborhood around `0` under
`IsBoundedMeasurable Q`: `∃ δ > 0, ∀ t, |t| < δ → t ∈ measNonvanishingDomain R Q` iff `R.Z ≠ 0`. -/
theorem measNonvanishing_near_zero_iff (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → t ∈ measNonvanishingDomain R Q) ↔ R.Z ≠ 0 := by
  constructor
  · rintro ⟨δ, hδ, hmem⟩ hZ0
    have h0 : (0 : ℝ) ∈ measNonvanishingDomain R Q := hmem 0 (by simpa using hδ)
    rw [(measTiltedUnitAverage_eq_zero_of_Z_eq_zero R Q hZ0).2] at h0
    exact h0
  · intro hZ
    rcases measTiltedUnitAverage_mem_slitPlane_on_explicit_radius R Q hQ hZ with ⟨hδ, hball⟩
    exact ⟨_, hδ, fun t ht => (hball t ht).2.2⟩

/-- Positive-weight radius `|t| < Real.pi / (2 * Qmax)` under `Measurable Q`,
`∀ U, |Q U| ≤ Qmax`, `0 < Qmax`, `∀ U, 0 ≤ R.gaugeRate U`, and `0 < R.Z.re`. -/
theorem measTiltedUnitAverage_re_pos_of_nonneg_gaugeRate (R : Regulator n F) (Q : Grid n → ℝ)
    (hmeas : Measurable Q) (Qmax : ℝ) (hQmax : 0 < Qmax) (hB : ∀ U : Grid n, |Q U| ≤ Qmax)
    (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U) (hZpos : 0 < R.Z.re)
    {t : ℝ} (ht : |t| < Real.pi / (2 * Qmax)) :
    0 < (measTiltedUnitAverage R Q t).re ∧
    measTiltedUnitAverage R Q t ∈ Complex.slitPlane ∧
    t ∈ measNonvanishingDomain R Q := by
  have hbound : |t| * Qmax < Real.pi / 2 := by
    have h2 : 0 < 2 * Qmax := by positivity
    have := mul_lt_mul_of_pos_left ht h2
    rw [mul_div_cancel₀ Real.pi h2.ne'] at this
    linarith
  have hcos_pos : 0 < Real.cos (|t| * Qmax) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg (abs_nonneg t) hQmax.le, Real.pi_pos], hbound⟩
  have hZre_eq : ∫ U : Grid n, R.gaugeRate U ∂prior su n = R.Z.re := by
    rw [R.partition, Complex.ofReal_re]
  have hint_c := integrable_measTilted_integrand R Q hmeas t
  have hre_int :
      (measTiltedZ R Q t).re =
        ∫ U : Grid n, Real.cos (t * Q U) * R.gaugeRate U ∂prior su n := by
    unfold measTiltedZ
    have hre := Complex.reCLM.integral_comp_comm hint_c
    change (∫ U : Grid n, Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)
      ∂prior su n).re = _
    rw [← Complex.reCLM_apply, ← hre]
    congr 1
    funext U
    have harg : Complex.I * (t : ℂ) * (Q U : ℂ) = (((t * Q U : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hpt : ∀ U : Grid n, Real.cos (|t| * Qmax) * R.gaugeRate U ≤ Real.cos (t * Q U) * R.gaugeRate U := by
    intro U
    apply mul_le_mul_of_nonneg_right _ (hgr U)
    have habs : |t * Q U| ≤ |t| * Qmax := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB U) (abs_nonneg t)
    rw [← Real.cos_abs (t * Q U)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨mul_nonneg (abs_nonneg t) hQmax.le, by linarith [Real.pi_pos]⟩
      habs
  have hint_gr : Integrable R.gaugeRate (prior su n) :=
    R.continuous_gaugeRate.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_re : Integrable (fun U : Grid n => Real.cos (t * Q U) * R.gaugeRate U) (prior su n) := by
    have hre' : Integrable (fun U : Grid n =>
        (Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)).re) (prior su n) :=
      Complex.reCLM.integrable_comp hint_c
    refine hre'.congr (Eventually.of_forall fun U => ?_)
    dsimp only
    have harg : Complex.I * (t : ℂ) * (Q U : ℂ) = (((t * Q U : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hZre_pos_t : 0 < (measTiltedZ R Q t).re := by
    rw [hre_int]
    have hle :
        (∫ U : Grid n, Real.cos (|t| * Qmax) * R.gaugeRate U ∂prior su n) ≤
          ∫ U : Grid n, Real.cos (t * Q U) * R.gaugeRate U ∂prior su n :=
      integral_mono (hint_gr.const_mul _) hint_re hpt
    rw [integral_const_mul, hZre_eq] at hle
    exact lt_of_lt_of_le (mul_pos hcos_pos hZpos) hle
  have hUre : (measTiltedUnitAverage R Q t).re = (R.Z.re)⁻¹ * (measTiltedZ R Q t).re := by
    unfold measTiltedUnitAverage
    conv_lhs => rw [R.Z_real, ← Complex.ofReal_inv]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre : 0 < (measTiltedUnitAverage R Q t).re := by
    rw [hUre]
    exact mul_pos (inv_pos.mpr hZpos) hZre_pos_t
  have hslit : measTiltedUnitAverage R Q t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  exact ⟨hre, hslit, Complex.slitPlane_ne_zero hslit⟩

end NonvanishingDomain

/-! ## 3. Survival of `T002-12` differentiation, moments, curvature, and branch invariance -/

section Curvature

variable {n : Side} {F : ℕ}

/-- Arbitrary-order differentiation under the integral for bounded measurable `Q`:
for every `k : ℕ` and every `t₀ : ℝ`,
`HasDerivAt (fun t => ∫ exp(i t Q) Q^k gaugeRate) (i * ∫ exp(i t₀ Q) Q^(k+1) gaugeRate) t₀`. -/
theorem hasDerivAt_measPhase_pow (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (k : ℕ) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        ∫ U : Grid n,
          Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (Q U : ℂ) ^ k * (R.gaugeRate U : ℂ)
          ∂prior su n)
      (Complex.I *
        ∫ U : Grid n,
          Complex.exp (Complex.I * (t₀ : ℂ) * (Q U : ℂ)) * (Q U : ℂ) ^ (k + 1) * (R.gaugeRate U : ℂ)
          ∂prior su n)
      t₀ := by
  let Ff (t : ℝ) (U : Grid n) : ℂ :=
    Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (Q U : ℂ) ^ k * (R.gaugeRate U : ℂ)
  let Df (t : ℝ) (U : Grid n) : ℂ :=
    Complex.I * (Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (Q U : ℂ) ^ (k + 1) * (R.gaugeRate U : ℂ))
  let bound (U : Grid n) : ℝ := |Q U| ^ (k + 1) * |R.gaugeRate U|
  have hmeasF : ∀ t : ℝ, AEStronglyMeasurable (Ff t) (prior su n) := fun t =>
    (integrable_meas_phase_pow R Q hQ k t).aestronglyMeasurable
  have hintF0 : Integrable (Ff t₀) (prior su n) := integrable_meas_phase_pow R Q hQ k t₀
  have hmeasD0 : AEStronglyMeasurable (Df t₀) (prior su n) :=
    ((integrable_meas_phase_pow R Q hQ (k + 1) t₀).const_mul Complex.I).aestronglyMeasurable
  have hbound : ∀ U : Grid n, ∀ t : ℝ, ‖Df t U‖ ≤ bound U := fun U t => by
    dsimp only [Df, bound]
    have hphase : ‖Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ))‖ = 1 := by
      have harg : Complex.I * (t : ℂ) * (Q U : ℂ) = (((t * Q U : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, hphase, one_mul,
      norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hdiff : ∀ U : Grid n, ∀ t : ℝ, HasDerivAt (fun s : ℝ => Ff s U) (Df t U) t := fun U t => by
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hd := ((((hc.const_mul Complex.I).mul_const (Q U : ℂ)).cexp).mul_const
      ((Q U : ℂ) ^ k * (R.gaugeRate U : ℂ)))
    have hfn : (fun s : ℝ =>
        Complex.exp (Complex.I * (s : ℂ) * (Q U : ℂ)) * ((Q U : ℂ) ^ k * (R.gaugeRate U : ℂ))) =
        fun s : ℝ => Ff s U := by
      funext s; dsimp only [Ff]; ring
    rw [hfn] at hd
    refine hd.congr_deriv ?_
    dsimp only [Df]
    rw [pow_succ]
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Ff) (F' := Df) (μ := prior su n) (x₀ := t₀) (bound := bound) (s := univ)
    univ_mem (Eventually.of_forall hmeasF) hintF0 hmeasD0
    (Eventually.of_forall fun U t _ => hbound U t)
    (integrable_meas_abs_pow R Q hQ (k + 1))
    (Eventually.of_forall fun U t _ => hdiff U t)).2
  simpa only [Ff, Df, integral_const_mul] using hd

/-- First derivative of `measTiltedZ R Q` at any `t₀ : ℝ` under `IsBoundedMeasurable Q`. -/
theorem hasDerivAt_measTiltedZ (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (t₀ : ℝ) :
    HasDerivAt (measTiltedZ R Q)
      (Complex.I * ∫ U : Grid n,
        Complex.exp (Complex.I * (t₀ : ℂ) * (Q U : ℂ)) * (Q U : ℂ) * (R.gaugeRate U : ℂ)
        ∂prior su n) t₀ := by
  have h := hasDerivAt_measPhase_pow R Q hQ 0 t₀
  simp only [pow_zero, mul_one, zero_add, pow_one] at h
  exact h

/-- First derivative of `measTiltedUnitAverage R Q` at any `t₀ : ℝ` under `IsBoundedMeasurable Q`. -/
theorem hasDerivAt_measTiltedUnitAverage (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (t₀ : ℝ) :
    HasDerivAt (measTiltedUnitAverage R Q)
      (R.Z⁻¹ * (Complex.I * ∫ U : Grid n,
        Complex.exp (Complex.I * (t₀ : ℂ) * (Q U : ℂ)) * (Q U : ℂ) * (R.gaugeRate U : ℂ)
        ∂prior su n)) t₀ :=
  (hasDerivAt_measTiltedZ R Q hQ t₀).const_mul R.Z⁻¹

/-- First derivative of `measVacuumEnergyDensity R Q V` under `IsBoundedMeasurable Q` at any
`t : ℝ` where `measTiltedUnitAverage R Q t ∈ Complex.slitPlane`. -/
theorem hasDerivAt_measVacuumEnergyDensity_of_mem_slitPlane (R : Regulator n F)
    (Q : Grid n → ℝ) (hQ : IsBoundedMeasurable Q) (V : ℝ) {t : ℝ}
    (ht : measTiltedUnitAverage R Q t ∈ Complex.slitPlane) :
    HasDerivAt (measVacuumEnergyDensity R Q V)
      (-(R.Z⁻¹ * (Complex.I * ∫ U : Grid n,
        Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (Q U : ℂ) * (R.gaugeRate U : ℂ)
        ∂prior su n) / measTiltedUnitAverage R Q t / (V : ℂ))) t := by
  have hlog := (hasDerivAt_measTiltedUnitAverage R Q hQ t).clog_real ht
  exact (hlog.div_const (V : ℂ)).neg

/-- First derivative at `t = 0` of `measVacuumEnergyDensity R Q V` under
`IsBoundedMeasurable Q`, `hZ : R.Z ≠ 0`, and `hV : 0 < V`. -/
theorem hasDerivAt_measVacuumEnergyDensity_zero (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (V : ℝ) (hZ : R.Z ≠ 0) (_hV : 0 < V) :
    HasDerivAt (measVacuumEnergyDensity R Q V)
      (-(Complex.I * measFirstMoment R Q / (V : ℂ))) 0 := by
  have h0 : measTiltedUnitAverage R Q 0 ∈ Complex.slitPlane := by
    rw [measTiltedUnitAverage_zero_of_ne_zero R Q hZ]
    exact Complex.one_mem_slitPlane
  have hd := hasDerivAt_measVacuumEnergyDensity_of_mem_slitPlane R Q hQ V h0
  refine hd.congr_deriv ?_
  rw [measTiltedUnitAverage_zero_of_ne_zero R Q hZ, div_one]
  unfold measFirstMoment
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    ← Complex.ofReal_mul, integral_complex_ofReal]
  ring

/-- Main curvature theorem at `t = 0` for bounded measurable charges under
`IsBoundedMeasurable Q`, `hZ : R.Z ≠ 0`, and `hV : 0 < V`. -/
theorem hasDerivAt_deriv_measVacuumEnergyDensity_zero (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (V : ℝ) (hZ : R.Z ≠ 0) (_hV : 0 < V) :
    HasDerivAt (deriv (measVacuumEnergyDensity R Q V))
      ((measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ)) 0 := by
  let num (t : ℝ) : ℂ :=
    R.Z⁻¹ * (Complex.I * ∫ U : Grid n,
      Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (Q U : ℂ) * (R.gaugeRate U : ℂ)
      ∂prior su n)
  have hnum0 : num 0 = Complex.I * measFirstMoment R Q := by
    dsimp only [num]
    unfold measFirstMoment
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      ← Complex.ofReal_mul, integral_complex_ofReal]
    ring
  have hnum_deriv : HasDerivAt num (-measSecondMoment R Q) 0 := by
    have hp1 := hasDerivAt_measPhase_pow R Q hQ 1 0
    have hscaled := (hp1.const_mul Complex.I).const_mul R.Z⁻¹
    have hfn : (fun t : ℝ => R.Z⁻¹ * (Complex.I *
        ∫ U : Grid n, Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (Q U : ℂ) ^ 1 *
          (R.gaugeRate U : ℂ) ∂prior su n)) = num := by
      funext t; dsimp only [num]; simp only [pow_one]
    rw [hfn] at hscaled
    refine hscaled.congr_deriv ?_
    unfold measSecondMoment
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    have hint2 :
        (∫ U : Grid n, (Q U : ℂ) ^ 2 * (R.gaugeRate U : ℂ) ∂prior su n) =
          ((∫ U : Grid n, (Q U) ^ 2 * R.gaugeRate U ∂prior su n : ℝ) : ℂ) := by
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [hint2]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      R.Z⁻¹ * (Complex.I * (Complex.I * ((∫ U : Grid n, Q U ^ 2 * R.gaugeRate U ∂prior su n : ℝ) : ℂ)))
          = R.Z⁻¹ * ((Complex.I * Complex.I) * ((∫ U : Grid n, Q U ^ 2 * R.gaugeRate U ∂prior su n : ℝ) : ℂ)) := by
        ring
      _ = R.Z⁻¹ * ((-1 : ℂ) * ((∫ U : Grid n, Q U ^ 2 * R.gaugeRate U ∂prior su n : ℝ) : ℂ)) := by
        rw [hI2]
      _ = -(R.Z⁻¹ * ((∫ U : Grid n, Q U ^ 2 * R.gaugeRate U ∂prior su n : ℝ) : ℂ)) := by ring
  have hden0 : measTiltedUnitAverage R Q 0 = 1 := measTiltedUnitAverage_zero_of_ne_zero R Q hZ
  have hden_deriv : HasDerivAt (measTiltedUnitAverage R Q) (Complex.I * measFirstMoment R Q) 0 := by
    refine (hasDerivAt_measTiltedUnitAverage R Q hQ 0).congr_deriv ?_
    exact hnum0
  have hquot := (hnum_deriv.div hden_deriv (by rw [hden0]; exact one_ne_zero))
  have haux : HasDerivAt (fun t : ℝ => -(num t / measTiltedUnitAverage R Q t / (V : ℂ)))
      ((measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ)) 0 := by
    refine ((hquot.div_const (V : ℂ)).neg).congr_deriv ?_
    rw [hnum0, hden0]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      -((-measSecondMoment R Q * 1 -
          Complex.I * measFirstMoment R Q * (Complex.I * measFirstMoment R Q)) / 1 ^ 2 / (V : ℂ))
          = -((-measSecondMoment R Q -
              (Complex.I * Complex.I) * measFirstMoment R Q ^ 2) / (V : ℂ)) := by ring
      _ = -((-measSecondMoment R Q - (-1 : ℂ) * measFirstMoment R Q ^ 2) / (V : ℂ)) := by rw [hI2]
      _ = (measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ) := by ring
  have hslit_ev : ∀ᶠ t in 𝓝 (0 : ℝ), measTiltedUnitAverage R Q t ∈ Complex.slitPlane := by
    have h0 : measTiltedUnitAverage R Q 0 ∈ Complex.slitPlane := by
      rw [hden0]; exact Complex.one_mem_slitPlane
    exact (continuous_measTiltedUnitAverage R Q hQ).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds h0)
  have heq : deriv (measVacuumEnergyDensity R Q V) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ => -(num t / measTiltedUnitAverage R Q t / (V : ℂ)) :=
    hslit_ev.mono fun t ht => (hasDerivAt_measVacuumEnergyDensity_of_mem_slitPlane R Q hQ V ht).deriv
  exact haux.congr_of_eventuallyEq heq

/-- Equivalent `iteratedDeriv 2` form of the finite curvature at `t = 0` for bounded measurable
charges under `IsBoundedMeasurable Q`, `hZ : R.Z ≠ 0`, and `hV : 0 < V`. -/
theorem iteratedDeriv_two_measVacuumEnergyDensity_zero (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (V : ℝ) (hZ : R.Z ≠ 0) (hV : 0 < V) :
    iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 =
      (measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_measVacuumEnergyDensity_zero R Q hQ V hZ hV).deriv

/-- Degenerate `R.Z = 0` totalization check for `measVacuumEnergyDensity`. -/
theorem measVacuumEnergyDensity_eq_zero_of_Z_eq_zero (R : Regulator n F) (Q : Grid n → ℝ)
    (V : ℝ) (hZ : R.Z = 0) :
    (∀ t : ℝ, measVacuumEnergyDensity R Q V t = 0) ∧
    HasDerivAt (measVacuumEnergyDensity R Q V) 0 0 ∧
    HasDerivAt (deriv (measVacuumEnergyDensity R Q V)) 0 0 ∧
    iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = 0 := by
  have hall : ∀ t : ℝ, measVacuumEnergyDensity R Q V t = 0 := fun t => by
    unfold measVacuumEnergyDensity
    rw [(measTiltedUnitAverage_eq_zero_of_Z_eq_zero R Q hZ).1 t, Complex.log_zero,
      zero_div, neg_zero]
  have hfun : measVacuumEnergyDensity R Q V = fun _ => (0 : ℂ) := funext hall
  have h1 : HasDerivAt (measVacuumEnergyDensity R Q V) 0 0 := by
    rw [hfun]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hd : deriv (measVacuumEnergyDensity R Q V) = fun _ => (0 : ℂ) := by
    rw [hfun]; ext t; exact deriv_const t (0 : ℂ)
  have h2 : HasDerivAt (deriv (measVacuumEnergyDensity R Q V)) 0 0 := by
    rw [hd]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have h3 : iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2.deriv
  exact ⟨hall, h1, h2, h3⟩

/-- Degenerate `V = 0` totalization check for `measVacuumEnergyDensity`. -/
theorem measVacuumEnergyDensity_eq_zero_of_V_eq_zero (R : Regulator n F) (Q : Grid n → ℝ) :
    (∀ t : ℝ, measVacuumEnergyDensity R Q 0 t = 0) ∧
    HasDerivAt (measVacuumEnergyDensity R Q 0) 0 0 ∧
    HasDerivAt (deriv (measVacuumEnergyDensity R Q 0)) 0 0 ∧
    iteratedDeriv 2 (measVacuumEnergyDensity R Q 0) 0 = 0 := by
  have hall : ∀ t : ℝ, measVacuumEnergyDensity R Q 0 t = 0 := fun t => by
    unfold measVacuumEnergyDensity; simp
  have hfun : measVacuumEnergyDensity R Q 0 = fun _ => (0 : ℂ) := funext hall
  have h1 : HasDerivAt (measVacuumEnergyDensity R Q 0) 0 0 := by
    rw [hfun]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hd : deriv (measVacuumEnergyDensity R Q 0) = fun _ => (0 : ℂ) := by
    rw [hfun]; ext t; exact deriv_const t (0 : ℂ)
  have h2 : HasDerivAt (deriv (measVacuumEnergyDensity R Q 0)) 0 0 := by
    rw [hd]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have h3 : iteratedDeriv 2 (measVacuumEnergyDensity R Q 0) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2.deriv
  exact ⟨hall, h1, h2, h3⟩

/-- Local logarithm branch uniqueness (up to an integer multiple `(k : ℤ)` of
`2 * Real.pi * Complex.I`) and derivative invariance at `0` for any `L : ℝ → ℂ` satisfying
`∀ᶠ t in 𝓝 (0 : ℝ), Complex.exp (L t) = measTiltedUnitAverage R Q t` and `ContinuousAt L 0`,
under `IsBoundedMeasurable Q`, `hZ : R.Z ≠ 0`, and `hV : 0 < V`. -/
theorem measBranch_vacuumEnergyDensity_derivatives_zero (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (V : ℝ) (hZ : R.Z ≠ 0) (hV : 0 < V)
    {L : ℝ → ℂ}
    (hexp : ∀ᶠ t in 𝓝 (0 : ℝ), Complex.exp (L t) = measTiltedUnitAverage R Q t)
    (hcont : ContinuousAt L 0) :
    let E_L : ℝ → ℂ := fun t => -(L t / (V : ℂ))
    (∃ k : ℤ, ∀ᶠ t in 𝓝 (0 : ℝ),
      L t = Complex.log (measTiltedUnitAverage R Q t) + (k : ℂ) * (2 * Real.pi * Complex.I)) ∧
    HasDerivAt E_L (-(Complex.I * measFirstMoment R Q / (V : ℂ))) 0 ∧
    HasDerivAt (deriv E_L) ((measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ)) 0 ∧
    iteratedDeriv 2 E_L 0 = (measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ) := by
  intro E_L
  have h0_slit : measTiltedUnitAverage R Q 0 ∈ Complex.slitPlane := by
    rw [measTiltedUnitAverage_zero_of_ne_zero R Q hZ]; exact Complex.one_mem_slitPlane
  have hslit_ev : ∀ᶠ t in 𝓝 (0 : ℝ), measTiltedUnitAverage R Q t ∈ Complex.slitPlane :=
    (continuous_measTiltedUnitAverage R Q hQ).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds h0_slit)
  let g : ℝ → ℂ := fun t => L t - Complex.log (measTiltedUnitAverage R Q t)
  have hg_exp : ∀ᶠ t in 𝓝 (0 : ℝ), Complex.exp (g t) = 1 := by
    filter_upwards [hexp, hslit_ev] with t ht_exp ht_slit
    have hne : measTiltedUnitAverage R Q t ≠ 0 := Complex.slitPlane_ne_zero ht_slit
    change Complex.exp (L t - Complex.log (measTiltedUnitAverage R Q t)) = 1
    rw [Complex.exp_sub, ht_exp, Complex.exp_log hne, div_self hne]
  rcases Complex.exp_eq_one_iff.mp hg_exp.self_of_nhds with ⟨k₀, hk₀⟩
  have hg_cont : ContinuousAt g 0 :=
    hcont.sub (((Complex.hasDerivAt_log h0_slit).continuousAt).comp
      (continuous_measTiltedUnitAverage R Q hQ).continuousAt)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), ‖g t - g 0‖ < 2 * Real.pi :=
    (hg_cont.tendsto.eventually (Metric.ball_mem_nhds (g 0) h2pi_pos)).mono fun t ht => by
      simpa [Metric.mem_ball, dist_eq_norm] using ht
  have hshift : ∀ᶠ t in 𝓝 (0 : ℝ),
      L t = Complex.log (measTiltedUnitAverage R Q t) + (k₀ : ℂ) * (2 * Real.pi * Complex.I) := by
    filter_upwards [hg_exp, hball] with t ht_exp ht_ball
    rcases Complex.exp_eq_one_iff.mp ht_exp with ⟨k, hk⟩
    have hdiff : g t - g 0 = (((k - k₀ : ℤ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hk, hk₀]; push_cast; ring
    have hnorm : ‖g t - g 0‖ = |((k - k₀ : ℤ) : ℝ)| * (2 * Real.pi) := by
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
    rw [hnorm] at ht_ball
    have habs_int : |k - k₀| < 1 := by exact_mod_cast (show |((k - k₀ : ℤ) : ℝ)| < 1 by nlinarith)
    have hkeq : k = k₀ := sub_eq_zero.mp (Int.abs_lt_one_iff.mp habs_int)
    exact eq_add_of_sub_eq' (by change g t = _; rw [hk, hkeq])
  let cShift : ℂ := -((k₀ : ℂ) * (2 * Real.pi * Complex.I) / (V : ℂ))
  have hE_eq : E_L =ᶠ[𝓝 (0 : ℝ)] fun t => measVacuumEnergyDensity R Q V t + cShift := by
    filter_upwards [hshift] with t ht
    dsimp only [E_L, measVacuumEnergyDensity, cShift]
    rw [ht, add_div, neg_add]
  have h1 : HasDerivAt E_L (-(Complex.I * measFirstMoment R Q / (V : ℂ))) 0 :=
    ((hasDerivAt_measVacuumEnergyDensity_zero R Q hQ V hZ hV).add_const cShift).congr_of_eventuallyEq hE_eq
  have hderiv_eq : deriv E_L =ᶠ[𝓝 (0 : ℝ)] deriv (measVacuumEnergyDensity R Q V) := by
    filter_upwards [hE_eq.eventuallyEq_nhds] with t ht
    rw [ht.deriv_eq, deriv_add_const (f := measVacuumEnergyDensity R Q V) (x := t) cShift]
  have h2 : HasDerivAt (deriv E_L) ((measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ)) 0 :=
    (hasDerivAt_deriv_measVacuumEnergyDensity_zero R Q hQ V hZ hV).congr_of_eventuallyEq hderiv_eq
  have h3 : iteratedDeriv 2 E_L 0 = (measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2.deriv
  exact ⟨⟨k₀, hshift⟩, h1, h2, h3⟩

/-- Reality of `measFirstMoment`, `measSecondMoment`, and the curvature formula (holding
unconditionally, without sign or boundedness assumptions). -/
theorem measCurvature_im_eq_zero (R : Regulator n F) (Q : Grid n → ℝ) (V : ℝ) :
    (measFirstMoment R Q).im = 0 ∧
    (measSecondMoment R Q).im = 0 ∧
    ((measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ)).im = 0 := by
  have hm1 : (measFirstMoment R Q).im = 0 := by
    unfold measFirstMoment
    rw [R.Z_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]
  have hm2 : (measSecondMoment R Q).im = 0 := by
    unfold measSecondMoment
    rw [R.Z_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]
  refine ⟨hm1, hm2, ?_⟩
  have h1 : measFirstMoment R Q = ((measFirstMoment R Q).re : ℂ) :=
    Complex.ext rfl (by simp [hm1])
  have h2 : measSecondMoment R Q = ((measSecondMoment R Q).re : ℂ) :=
    Complex.ext rfl (by simp [hm2])
  rw [h1, h2, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Variance-integral identity for the real part of the curvature under `IsBoundedMeasurable Q`,
`hZ : R.Z ≠ 0`, and `hV : V ≠ 0` (without requiring `0 ≤ R.gaugeRate`). -/
theorem measCurvature_re_eq_variance_integral (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (V : ℝ) (hZ : R.Z ≠ 0) (_hV : V ≠ 0) :
    ((measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ)).re =
      (V * R.Z.re)⁻¹ *
        ∫ U : Grid n, (Q U - (measFirstMoment R Q).re) ^ 2 * R.gaugeRate U ∂prior su n := by
  have hZre_ne : R.Z.re ≠ 0 := (average_one_iff_re_ne_zero R).mp ((average_one_iff R).mpr hZ)
  have hZint : ∫ U : Grid n, R.gaugeRate U ∂prior su n = R.Z.re := by
    rw [R.partition, Complex.ofReal_re]
  have hm1_re : (measFirstMoment R Q).re =
      (R.Z.re)⁻¹ * ∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n := by
    unfold measFirstMoment
    conv_lhs => rw [R.Z_real]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hm2_re : (measSecondMoment R Q).re =
      (R.Z.re)⁻¹ * ∫ U : Grid n, (Q U) ^ 2 * R.gaugeRate U ∂prior su n := by
    unfold measSecondMoment
    conv_lhs => rw [R.Z_real]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have him := measCurvature_im_eq_zero R Q V
  have h1 : measFirstMoment R Q = ((measFirstMoment R Q).re : ℂ) :=
    Complex.ext rfl (by simp [him.1])
  have h2 : measSecondMoment R Q = ((measSecondMoment R Q).re : ℂ) :=
    Complex.ext rfl (by simp [him.2.1])
  have hlhs : ((measSecondMoment R Q - measFirstMoment R Q ^ 2) / (V : ℂ)).re =
      ((measSecondMoment R Q).re - (measFirstMoment R Q).re ^ 2) / V := by
    conv_lhs => rw [h1, h2]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  set m1 : ℝ := (measFirstMoment R Q).re
  have hint0 : Integrable R.gaugeRate (prior su n) :=
    R.continuous_gaugeRate.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint1 := (integrable_meas_moments R Q hQ).2.1
  have hint2 := (integrable_meas_moments R Q hQ).2.2
  have hexp :
      (fun U : Grid n => (Q U - m1) ^ 2 * R.gaugeRate U) =
        fun U => ((Q U) ^ 2 * R.gaugeRate U - 2 * m1 * (Q U * R.gaugeRate U)) +
          m1 ^ 2 * R.gaugeRate U := by
    funext U; ring
  have hint_sub :
      Integrable (fun U : Grid n => (Q U) ^ 2 * R.gaugeRate U - 2 * m1 * (Q U * R.gaugeRate U))
        (prior su n) :=
    hint2.sub (hint1.const_mul (2 * m1))
  have hvar :
      (∫ U : Grid n, (Q U - m1) ^ 2 * R.gaugeRate U ∂prior su n) =
        (∫ U : Grid n, (Q U) ^ 2 * R.gaugeRate U ∂prior su n) -
          2 * m1 * (∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n) +
          m1 ^ 2 * (∫ U : Grid n, R.gaugeRate U ∂prior su n) := by
    rw [hexp, integral_add hint_sub (hint0.const_mul (m1 ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * m1)), integral_const_mul, integral_const_mul]
  have hQ1 : (∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n) = R.Z.re * m1 := by
    have : m1 = (R.Z.re)⁻¹ * ∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n := hm1_re
    rw [this]; field_simp [hZre_ne]
  have hQ2 : (∫ U : Grid n, (Q U) ^ 2 * R.gaugeRate U ∂prior su n) =
      R.Z.re * (measSecondMoment R Q).re := by
    rw [hm2_re]; field_simp [hZre_ne]
  rw [hlhs, hvar, hZint, hQ1, hQ2]
  field_simp [hZre_ne]
  ring

/-- Conditional nonnegativity of the curvature at `t = 0` under `IsBoundedMeasurable Q`,
`∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`, and `0 < V`. -/
theorem measCurvature_re_nonneg_of_nonneg_gaugeRate (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (V : ℝ) (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U)
    (hZpos : 0 < R.Z.re) (hV : 0 < V) :
    (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).im = 0 ∧
    0 ≤ (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).re := by
  have hZ : R.Z ≠ 0 := (average_one_iff R).mp (average_one_of_re_pos R hZpos)
  rw [iteratedDeriv_two_measVacuumEnergyDensity_zero R Q hQ V hZ hV]
  refine ⟨(measCurvature_im_eq_zero R Q V).2.2, ?_⟩
  rw [measCurvature_re_eq_variance_integral R Q hQ V hZ hV.ne']
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hV.le hZpos.le))
    (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (hgr U))

end Curvature

/-! ## 4. What changes and fails when continuity of `Q` is dropped -/

section DiscontinuityContrast

variable {n : Side} {F : ℕ}

/-- Surviving `prior su n`-a.e. vanishing-curvature criterion for bounded measurable charges:
under `IsBoundedMeasurable Q`, `∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`, and `0 < V`, the
curvature vanishes at `0` if and only if `Q U = (measFirstMoment R Q).re` holds
`prior su n`-almost everywhere on `{U | R.gaugeRate U ≠ 0}`. -/
theorem measCurvature_eq_zero_iff_ae_of_nonneg_gaugeRate (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (V : ℝ) (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U)
    (hZpos : 0 < R.Z.re) (hV : 0 < V) :
    iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = 0 ↔
      ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q U = (measFirstMoment R Q).re := by
  have hZ : R.Z ≠ 0 := (average_one_iff R).mp (average_one_of_re_pos R hZpos)
  have hiter := iteratedDeriv_two_measVacuumEnergyDensity_zero R Q hQ V hZ hV
  have him : (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).im = 0 := by
    rw [hiter]; exact (measCurvature_im_eq_zero R Q V).2.2
  have hre : (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).re =
      (V * R.Z.re)⁻¹ *
        ∫ U : Grid n, (Q U - (measFirstMoment R Q).re) ^ 2 * R.gaugeRate U ∂prior su n := by
    rw [hiter]; exact measCurvature_re_eq_variance_integral R Q hQ V hZ hV.ne'
  set m1 : ℝ := (measFirstMoment R Q).re
  let g : Grid n → ℝ := fun U => (Q U - m1) ^ 2 * R.gaugeRate U
  have hg_nonneg : ∀ U : Grid n, 0 ≤ g U := fun U => mul_nonneg (sq_nonneg _) (hgr U)
  have hg_int : Integrable g (prior su n) := by
    have hint0 : Integrable R.gaugeRate (prior su n) :=
      R.continuous_gaugeRate.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint1 := (integrable_meas_moments R Q hQ).2.1
    have hint2 := (integrable_meas_moments R Q hQ).2.2
    have hexp : g = fun U =>
        ((Q U) ^ 2 * R.gaugeRate U - 2 * m1 * (Q U * R.gaugeRate U)) + m1 ^ 2 * R.gaugeRate U := by
      funext U; dsimp only [g]; ring
    rw [hexp]
    exact (hint2.sub (hint1.const_mul (2 * m1))).add (hint0.const_mul (m1 ^ 2))
  have hfac_pos : 0 < (V * R.Z.re)⁻¹ := inv_pos.mpr (mul_pos hV hZpos)
  constructor
  · intro hcurv0
    have hre0 : (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).re = 0 := by
      rw [hcurv0, Complex.zero_re]
    rw [hre] at hre0
    have hint0 : ∫ U : Grid n, g U ∂prior su n = 0 :=
      (mul_eq_zero.mp hre0).resolve_left hfac_pos.ne'
    have hg_ae0 : g =ᵐ[prior su n] 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hint0
    filter_upwards [hg_ae0] with U hU hgrU
    have hsq0 : (Q U - m1) ^ 2 = 0 := (mul_eq_zero.mp hU).resolve_right hgrU
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hae
    have hg_ae0 : g =ᵐ[prior su n] (fun _ => (0 : ℝ)) := by
      filter_upwards [hae] with U hU
      by_cases hgrU : R.gaugeRate U = 0
      · simp [g, hgrU]
      · simp [g, hU hgrU]
    have hint0 : ∫ U : Grid n, g U ∂prior su n = 0 := by
      rw [integral_congr_ae hg_ae0, integral_zero]
    apply Complex.ext
    · rw [hre, hint0, mul_zero, Complex.zero_re]
    · rw [him, Complex.zero_im]

/-- Diagonal phase matrix `diag(e^{iθ}, e^{-iθ}, 1)` in `su.El` (used to show `su.El` is
infinite and `prior su n` has no atoms). -/
noncomputable def diagPhaseMat (θ : ℝ) : Mat :=
  !![Complex.exp ((θ : ℂ) * Complex.I), 0, 0;
     0, Complex.exp ((-(θ : ℝ) : ℂ) * Complex.I), 0;
     0, 0, 1]

/-- `diagPhaseMat θ` belongs to `su.El` for every real angle `θ : ℝ`. -/
noncomputable def diagPhaseSu (θ : ℝ) : su.El := by
  have hu : diagPhaseMat θ ∈ Matrix.unitaryGroup Hue ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have h1 : (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have h2 : (starRingEnd ℂ) (Complex.exp (-((θ : ℂ) * Complex.I))) *
        Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        neg_neg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    fin_cases i <;> fin_cases j <;>
      simp [diagPhaseMat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_three]
    · exact h1
    · exact h2
  have hdet : (diagPhaseMat θ).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [diagPhaseMat, ← Complex.exp_add]
  exact ⟨⟨diagPhaseMat θ, hu⟩, hdet⟩

/-- Injection `ℕ → su.El` via `m ↦ diagPhaseSu (1 / (m + 1))`, proving `su.El` is infinite. -/
theorem diagPhaseSu_seq_injective :
    Function.Injective (fun m : ℕ => diagPhaseSu (1 / ((m : ℝ) + 1))) := by
  intro m₁ m₂ h
  have h00 : (su.mat (diagPhaseSu (1 / ((m₁ : ℝ) + 1))) 0 0).re =
      (su.mat (diagPhaseSu (1 / ((m₂ : ℝ) + 1))) 0 0).re :=
    congrArg (fun U : su.El => (su.mat U 0 0).re) h
  have h00_eval : ∀ θ : ℝ, (su.mat (diagPhaseSu θ) 0 0).re = Real.cos θ := fun θ => by
    change (diagPhaseMat θ 0 0).re = Real.cos θ
    simp [diagPhaseMat, Complex.exp_ofReal_mul_I_re]
  rw [h00_eval, h00_eval] at h00
  have hmem : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ∈ Set.Icc (0 : ℝ) Real.pi := fun m => by
    have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle1 : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hm (by positivity)
    exact ⟨by positivity, hle1.trans (by linarith [Real.two_le_pi])⟩
  have hEq : 1 / ((m₁ : ℝ) + 1) = 1 / ((m₂ : ℝ) + 1) :=
    Real.strictAntiOn_cos.injOn (hmem m₁) (hmem m₂) h00
  have hpos1 : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
  have hadd : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := by
    have := congrArg (fun x : ℝ => x⁻¹) hEq
    simpa [one_div] using this
  exact_mod_cast (add_right_cancel hadd)

/-- Haar probability measure `su.probHaar` has no atoms: `su.probHaar {u} = 0` for all `u : su.El`. -/
theorem su_probHaar_singleton_eq_zero (u : su.El) : su.probHaar ({u} : Set su.El) = 0 := by
  by_contra hne
  let g : ℕ → su.El := fun m => diagPhaseSu (1 / ((m : ℝ) + 1))
  have hginj : Function.Injective g := diagPhaseSu_seq_injective
  have htrans : ∀ m : ℕ, su.probHaar ({g m * u} : Set su.El) = su.probHaar ({u} : Set su.El) := by
    intro m
    have hmp := su.preserve_two_sided (g m)⁻¹ 1
    have hpre : (fun x : su.El => (g m)⁻¹ * x * 1) ⁻¹' {u} = {g m * u} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_one]
      constructor
      · intro hx; calc x = g m * ((g m)⁻¹ * x) := by group
          _ = g m * u := by rw [hx]
      · intro hx; rw [hx]; group
    have hmeas_sing : MeasurableSet ({u} : Set su.El) := isClosed_singleton.measurableSet
    have hmap := hmp.measure_preimage hmeas_sing.nullMeasurableSet
    rwa [hpre] at hmap
  have hc_lt_top : su.probHaar ({u} : Set su.El) ≠ ⊤ := measure_ne_top _ _
  have hc_pos : 0 < (su.probHaar ({u} : Set su.El)).toReal :=
    ENNReal.toReal_pos hne hc_lt_top
  obtain ⟨N, hN⟩ := exists_nat_gt ((su.probHaar ({u} : Set su.El)).toReal)⁻¹
  let S : Finset su.El := (Finset.range N).image (fun m => g m * u)
  have hcard : S.card = N := by
    rw [Finset.card_image_of_injective _ (fun a b hab => hginj (mul_right_cancel hab)),
      Finset.card_range]
  have hmeas_S : su.probHaar (S : Set su.El) = (N : ENNReal) * su.probHaar ({u} : Set su.El) := by
    have hbi : (S : Set su.El) = ⋃ m ∈ Finset.range N, ({g m * u} : Set su.El) := by
      ext x
      simp only [S, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio,
        Set.mem_iUnion, Set.mem_singleton_iff, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    rw [hbi, measure_biUnion_finset]
    · simp_rw [htrans]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Set.disjoint_singleton]
      intro heq
      exact hab (hginj (mul_right_cancel heq))
    · intro _ _; exact isClosed_singleton.measurableSet
  have hle1 : su.probHaar (S : Set su.El) ≤ 1 := by
    calc su.probHaar (S : Set su.El) ≤ su.probHaar Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  rw [hmeas_S] at hle1
  have hle1_real : (N : ℝ) * (su.probHaar ({u} : Set su.El)).toReal ≤ 1 := by
    have h1 := ENNReal.toReal_mono (by norm_num) hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
    exact h1
  have hgt1 : 1 < (N : ℝ) * (su.probHaar ({u} : Set su.El)).toReal := by
    have := mul_lt_mul_of_pos_right hN hc_pos
    rwa [inv_mul_cancel₀ hc_pos.ne'] at this
  linarith

/-- Product Haar measure `prior su n` has no atoms: `prior su n {U₀} = 0` for every `U₀ : Grid n`. -/
theorem prior_singleton_eq_zero (U₀ : Grid n) : prior su n ({U₀} : Set (Grid n)) = 0 := by
  let e₀ : YM.Lattice.Edge (YM.Lattice.Site n) := (0, 0)
  have hsub : ({U₀} : Set (Grid n)) ⊆ (fun U : Grid n => U e₀) ⁻¹' ({U₀ e₀} : Set su.El) := by
    intro U hU
    simp only [Set.mem_singleton_iff] at hU
    simp [hU]
  have hmp : MeasurePreserving (fun U : Grid n => U e₀) (prior su n) su.probHaar := by
    unfold prior
    exact measurePreserving_eval (fun _ : YM.Lattice.Edge (YM.Lattice.Site n) => su.probHaar) e₀
  have hle : prior su n ({U₀} : Set (Grid n)) ≤ su.probHaar ({U₀ e₀} : Set su.El) := by
    calc prior su n ({U₀} : Set (Grid n))
        ≤ prior su n ((fun U : Grid n => U e₀) ⁻¹' ({U₀ e₀} : Set su.El)) := measure_mono hsub
      _ = su.probHaar ({U₀ e₀} : Set su.El) :=
        hmp.measure_preimage isClosed_singleton.measurableSet.nullMeasurableSet
  rw [su_probHaar_singleton_eq_zero] at hle
  exact le_antisymm hle zero_le

/-- Refutation of `T002_12`'s pointwise vanishing-curvature criterion for bounded measurable
charges on `Grid n`: for EVERY regulator `R` with `∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`,
and EVERY `V > 0`, there exists a bounded Borel-measurable `{0, 1}`-valued charge `Q` with
`iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = 0`, yet some `U₀ : Grid n` has
`R.gaugeRate U₀ ≠ 0` and `Q U₀ ≠ (measFirstMoment R Q).re`. -/
theorem pointwise_vanishing_criterion_fails_for_bounded_measurable (R : Regulator n F) (V : ℝ)
    (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U) (hZpos : 0 < R.Z.re) (hV : 0 < V) :
    ∃ (Q : Grid n → ℝ),
      IsBoundedMeasurable Q ∧
      (∀ U : Grid n, Q U = 0 ∨ Q U = 1) ∧
      measFirstMoment R Q = 0 ∧
      measSecondMoment R Q = 0 ∧
      iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = 0 ∧
      ∃ U₀ : Grid n, R.gaugeRate U₀ ≠ 0 ∧ Q U₀ ≠ (measFirstMoment R Q).re := by
  have hex : ∃ U₀ : Grid n, 0 < R.gaugeRate U₀ := by
    by_contra hno
    push Not at hno
    have hzero : ∀ U : Grid n, R.gaugeRate U = 0 := fun U => le_antisymm (hno U) (hgr U)
    have hZ0 : R.Z.re = 0 := by
      rw [R.partition, Complex.ofReal_re]
      simp [hzero]
    linarith
  obtain ⟨U₀, hU₀_pos⟩ := hex
  let Q : Grid n → ℝ := Set.indicator ({U₀} : Set (Grid n)) (fun _ => (1 : ℝ))
  have hQ_meas : Measurable Q := measurable_const.indicator isClosed_singleton.measurableSet
  have hQ_vals : ∀ U : Grid n, Q U = 0 ∨ Q U = 1 := fun U => by
    by_cases h : U = U₀
    · right; simp [Q, h]
    · left; simp [Q, h]
  have hQ_bm : IsBoundedMeasurable Q :=
    ⟨hQ_meas, 1, fun U => by rcases hQ_vals U with h | h <;> simp [h]⟩
  have hQ_ae0 : Q =ᵐ[prior su n] (fun _ => (0 : ℝ)) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {U : Grid n | ¬ Q U = 0} ⊆ ({U₀} : Set (Grid n)) := by
      intro U hU
      by_contra hne
      apply hU
      change Set.indicator ({U₀} : Set (Grid n)) (fun _ => (1 : ℝ)) U = 0
      rw [Set.indicator_apply, if_neg hne]
    exact measure_mono_null hsub (prior_singleton_eq_zero U₀)
  have hm1 : measFirstMoment R Q = 0 := by
    unfold measFirstMoment
    have hae : (fun U : Grid n => Q U * R.gaugeRate U) =ᵐ[prior su n] (fun _ => (0 : ℝ)) := by
      filter_upwards [hQ_ae0] with U hU
      simp [hU]
    rw [integral_congr_ae hae, integral_zero, Complex.ofReal_zero, mul_zero]
  have hm2 : measSecondMoment R Q = 0 := by
    unfold measSecondMoment
    have hae : (fun U : Grid n => (Q U) ^ 2 * R.gaugeRate U) =ᵐ[prior su n] (fun _ => (0 : ℝ)) := by
      filter_upwards [hQ_ae0] with U hU
      simp [hU]
    rw [integral_congr_ae hae, integral_zero, Complex.ofReal_zero, mul_zero]
  have hZ : R.Z ≠ 0 := (average_one_iff R).mp (average_one_of_re_pos R hZpos)
  have hcurv : iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = 0 := by
    rw [iteratedDeriv_two_measVacuumEnergyDensity_zero R Q hQ_bm V hZ hV, hm1, hm2]
    simp
  refine ⟨Q, hQ_bm, hQ_vals, hm1, hm2, hcurv, U₀, hU₀_pos.ne', ?_⟩
  rw [hm1, Complex.zero_re]
  simp [Q]

/-- Contrast with `T002-15`: once continuity of `Q` is dropped, integer-valued bounded
Borel-measurable charges on `Grid n` need NOT be constant or have zero curvature. For EVERY
regulator `R` with `∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`, and EVERY `V > 0`, there exists a
`{0, 1}`-valued bounded Borel-measurable charge `Q` with strictly positive real curvature
`0 < (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).re`. -/
theorem exists_intValued_bounded_measurable_pos_curvature (R : Regulator n F) (V : ℝ)
    (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U) (hZpos : 0 < R.Z.re) (hV : 0 < V) :
    ∃ (Q : Grid n → ℝ),
      IsBoundedMeasurable Q ∧
      (∀ U : Grid n, Q U = 0 ∨ Q U = 1) ∧
      (∀ U : Grid n, ∃ k : ℤ, Q U = (k : ℝ)) ∧
      (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).im = 0 ∧
      0 < (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).re := by
  let O : Set (Grid n) := {U : Grid n | 0 < R.gaugeRate U}
  have hO_open : IsOpen O := isOpen_lt continuous_const R.continuous_gaugeRate
  have hO_ne : O.Nonempty := by
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hzero : ∀ U : Grid n, R.gaugeRate U = 0 := fun U => by
      have hnot : ¬ (0 < R.gaugeRate U) := by
        intro hpos
        have : U ∈ O := hpos
        rw [hno] at this
        exact this
      exact le_antisymm (not_lt.mp hnot) (hgr U)
    have hZ0 : R.Z.re = 0 := by
      rw [R.partition, Complex.ofReal_re]
      simp [hzero]
    linarith
  obtain ⟨U₀, hU₀⟩ := hO_ne
  haveI : Measure.IsOpenPosMeasure (prior su n) := by
    unfold prior
    infer_instance
  have hO_pos : 0 < prior su n O := hO_open.measure_pos (prior su n) ⟨U₀, hU₀⟩
  have hU₁_ex : ∃ U₁ ∈ O, U₁ ≠ U₀ := by
    by_contra hno
    push Not at hno
    have hsub : O ⊆ ({U₀} : Set (Grid n)) := fun U hU => Set.mem_singleton_iff.mpr (hno U hU)
    have hle : prior su n O ≤ 0 := by
      calc prior su n O ≤ prior su n ({U₀} : Set (Grid n)) := measure_mono hsub
        _ = 0 := prior_singleton_eq_zero U₀
    exact not_lt_of_ge hle hO_pos
  obtain ⟨U₁, hU₁, hne⟩ := hU₁_ex
  obtain ⟨W₀, W₁, hW₀_open, hW₁_open, hU₀W₀, hU₁W₁, hdisj⟩ := t2_separation hne.symm
  let A : Set (Grid n) := W₀ ∩ O
  let B : Set (Grid n) := W₁ ∩ O
  have hA_open : IsOpen A := hW₀_open.inter hO_open
  have hB_open : IsOpen B := hW₁_open.inter hO_open
  have hA_meas : MeasurableSet A := hA_open.measurableSet
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hAB_disj : Disjoint A B := hdisj.mono Set.inter_subset_left Set.inter_subset_left
  let Q : Grid n → ℝ := Set.indicator A (fun _ => (1 : ℝ))
  have hQ_meas : Measurable Q := measurable_const.indicator hA_meas
  have hQ_vals : ∀ U : Grid n, Q U = 0 ∨ Q U = 1 := fun U => by
    by_cases h : U ∈ A
    · right; simp [Q, h]
    · left; simp [Q, h]
  have hQ_int : ∀ U : Grid n, ∃ k : ℤ, Q U = (k : ℝ) := fun U => by
    rcases hQ_vals U with h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  have hQ_bm : IsBoundedMeasurable Q :=
    ⟨hQ_meas, 1, fun U => by rcases hQ_vals U with h | h <;> simp [h]⟩
  have hint_gr : Integrable R.gaugeRate (prior su n) :=
    R.continuous_gaugeRate.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA_int_pos : 0 < ∫ U in A, R.gaugeRate U ∂prior su n := by
    rw [← integral_indicator hA_meas]
    refine (integral_pos_iff_support_of_nonneg (fun U => Set.indicator_nonneg (fun u _ => hgr u) U)
      (hint_gr.indicator hA_meas)).mpr ?_
    have hsub : A ⊆ Function.support (A.indicator R.gaugeRate) := fun U hU => by
      simp only [Function.mem_support, Set.indicator_of_mem hU]
      exact hU.2.ne'
    exact lt_of_lt_of_le (hA_open.measure_pos (prior su n) ⟨U₀, hU₀W₀, hU₀⟩) (measure_mono hsub)
  have hB_int_pos : 0 < ∫ U in B, R.gaugeRate U ∂prior su n := by
    rw [← integral_indicator hB_meas]
    refine (integral_pos_iff_support_of_nonneg (fun U => Set.indicator_nonneg (fun u _ => hgr u) U)
      (hint_gr.indicator hB_meas)).mpr ?_
    have hsub : B ⊆ Function.support (B.indicator R.gaugeRate) := fun U hU => by
      simp only [Function.mem_support, Set.indicator_of_mem hU]
      exact hU.2.ne'
    exact lt_of_lt_of_le (hB_open.measure_pos (prior su n) ⟨U₁, hU₁W₁, hU₁⟩) (measure_mono hsub)
  have hsum_le :
      (∫ U in A, R.gaugeRate U ∂prior su n) + (∫ U in B, R.gaugeRate U ∂prior su n) ≤ R.Z.re := by
    rw [← setIntegral_union hAB_disj hB_meas hint_gr.integrableOn hint_gr.integrableOn,
      ← integral_indicator (hA_meas.union hB_meas)]
    have hZre : R.Z.re = ∫ U : Grid n, R.gaugeRate U ∂prior su n := by
      rw [R.partition, Complex.ofReal_re]
    rw [hZre]
    refine integral_mono (hint_gr.indicator (hA_meas.union hB_meas)) hint_gr fun U => ?_
    by_cases hU : U ∈ A ∪ B
    · simp [hU]
    · simp [hU, hgr U]
  have hQ_prod : ∀ U : Grid n, Q U * R.gaugeRate U = A.indicator R.gaugeRate U := fun U => by
    by_cases hU : U ∈ A <;> simp [Q, hU]
  have hQ_sq : ∀ U : Grid n, (Q U) ^ 2 = Q U := fun U => by
    rcases hQ_vals U with h | h <;> simp [h]
  set p : ℝ := (R.Z.re)⁻¹ * ∫ U in A, R.gaugeRate U ∂prior su n
  have hp_pos : 0 < p := mul_pos (inv_pos.mpr hZpos) hA_int_pos
  have hp_lt1 : p < 1 := by
    dsimp only [p]
    have hlt : ∫ U in A, R.gaugeRate U ∂prior su n < R.Z.re := by linarith
    have := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hZpos)
    rwa [inv_mul_cancel₀ hZpos.ne'] at this
  have hm1_eq : measFirstMoment R Q = (p : ℂ) := by
    unfold measFirstMoment
    rw [R.Z_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    dsimp only [p]
    congr 1
    simp_rw [hQ_prod]
    exact integral_indicator hA_meas
  have hm2_eq : measSecondMoment R Q = (p : ℂ) := by
    unfold measSecondMoment
    simp_rw [hQ_sq]
    exact hm1_eq
  have hZ : R.Z ≠ 0 := (average_one_iff R).mp (average_one_of_re_pos R hZpos)
  have hcurv_eq :
      iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 =
        (((p * (1 - p) / V : ℝ) : ℂ)) := by
    rw [iteratedDeriv_two_measVacuumEnergyDensity_zero R Q hQ_bm V hZ hV, hm1_eq, hm2_eq]
    push_cast
    ring
  refine ⟨Q, hQ_bm, hQ_vals, hQ_int, ?_, ?_⟩
  · rw [hcurv_eq, Complex.ofReal_im]
  · rw [hcurv_eq, Complex.ofReal_re]
    exact div_pos (mul_pos hp_pos (sub_pos.mpr hp_lt1)) hV

end DiscontinuityContrast

/-! ## 5. Signed upstream provenance record -/

/-- Pinned upstream declarations cited and used in `T002_16`. -/
def t002_16_sources : LeanProvenance where
  localDecl := ``hasDerivAt_deriv_measVacuumEnergyDensity_zero
  sources := [
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.El },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.probHaar },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.preserve_two_sided },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.continuous_gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z_real }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_16_sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_16
