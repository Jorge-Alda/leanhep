/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_11
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# T002-12: Finite vacuum-energy curvature at zero in terms of charge moments

Consults `YM.Massive.Regulator.partition`, `YM.Massive.Regulator.average`, and
`YM.Massive.Regulator.gaugeRate` in `YM.Massive.Finite.Core`, building directly on
`LeanHEP.Topics.ContinuumQCD.Extensions.T002_10` and
`LeanHEP.Topics.ContinuumQCD.Extensions.T002_11`.

Fix a finite regulator `R : YM.Massive.Regulator n F`, a continuous real charge
`Q : C(YM.QCD.Lat.Grid n, ℝ)`, and a fixed real volume parameter `V : ℝ` (with
primary hypotheses `hZ : R.Z ≠ 0` and `hV : 0 < V`). Define the first two normalized
charge moments
- `firstMoment R Q := R.average (chargeInsertion Q)`,
- `secondMoment R Q := R.average (chargeInsertion Q * chargeInsertion Q)`,
and the principal-branch finite vacuum-energy density
- `vacuumEnergyDensity R Q V t := -(Complex.log (tiltedUnitAverage R Q t) / (V : ℂ))`.

Main results proved in this file (at fixed finite regulator and fixed positive `V`;
no claim is made about continuum or infinite-volume limits, topological quantization
of `Q`, or the continuum topological susceptibility):

1. **Shifted phase-integral differentiation and finite moments:** Extending
   `T002_11.hasDerivAt_phase_integral` from `0` to arbitrary `t₀ : ℝ`, proves
   `hasDerivAt_tiltedUnitAverage` at every `t₀ : ℝ` and expresses `firstMoment R Q`
   and `secondMoment R Q` as normalized real integrals against `R.gaugeRate` (hence
   both have zero imaginary part unconditionally).
2. **Principal logarithm branch and explicit slit-plane neighborhood:** When
   `hZ : R.Z ≠ 0`, `tiltedUnitAverage R Q 0 = 1`, `vacuumEnergyDensity R Q V 0 = 0`,
   and on the explicit open radius `|t| < ‖R.Z‖ / (chargeMomentAbs R Q + 1)` from
   `T002_10`, `0 < (tiltedUnitAverage R Q t).re`, placing `tiltedUnitAverage R Q t`
   inside `Complex.slitPlane` where the principal branch `Complex.log` satisfies
   `Complex.exp (Complex.log z) = z` and `-(Real.pi) < (Complex.log z).im < Real.pi`.
   At every `t` with `tiltedUnitAverage R Q t ∈ Complex.slitPlane`,
   `HasDerivAt (vacuumEnergyDensity R Q V) (-(Complex.I * tiltedFunctional R Q t (chargeInsertion Q) / (V : ℂ))) t`.
3. **Curvature at zero, first-moment hypotheses, and branch invariance:** Under
   `hZ : R.Z ≠ 0` and `hV : 0 < V`, applying `T002_11.hasDerivAt_tiltedFunctional_zero`
   at `x := chargeInsertion Q` proves
   - `HasDerivAt (vacuumEnergyDensity R Q V) (-(Complex.I * firstMoment R Q / (V : ℂ))) 0`,
   - `HasDerivAt (deriv (vacuumEnergyDensity R Q V)) ((secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)) 0`,
   - `iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = (secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)`.
   Under the additional first-moment hypothesis `firstMoment R Q = 0` (with
   `hZ : R.Z ≠ 0` and `hV : 0 < V`), the first derivative vanishes and the curvature
   simplifies to `secondMoment R Q / (V : ℂ)`; for any `V ≠ 0`, the two moment-formula
   simplifications `-(Complex.I * firstMoment R Q / (V : ℂ)) = 0` and
   `(secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ) = secondMoment R Q / (V : ℂ)`
   each hold if and only if `firstMoment R Q = 0`.
   Under `hZ : R.Z ≠ 0`, any other logarithm branch `L : ℝ → ℂ` continuous at `0`
   satisfying `∀ᶠ t in 𝓝 0, Complex.exp (L t) = tiltedUnitAverage R Q t` agrees with
   `Complex.log ∘ tiltedUnitAverage R Q` near `0` up to a constant integer multiple
   of `2 * Real.pi * Complex.I`, hence (under `hV : 0 < V`) `t ↦ -(L t / (V : ℂ))`
   yields the exact same first derivative and curvature at `0`. Degenerate totalized
   cases (`R.Z = 0` and `V = 0`) are recorded separately.
4. **Separate reality and conditional sign analysis:** Because `R.gaugeRate` and
   `R.Z` are real, the curvature formula `(secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)`
   always has zero imaginary part, and whenever `R.Z ≠ 0` and `V ≠ 0` its real part equals
   `(V * R.Z.re)⁻¹ * ∫ U, (Q U - (firstMoment R Q).re) ^ 2 * R.gaugeRate U ∂prior su n`.
   Non-negativity of the curvature is proved only under the separate explicit hypotheses
   `∀ U, 0 ≤ R.gaugeRate U`, `0 < R.Z.re`, and `0 < V`, together with the exact vanishing
   criterion `∀ U, R.gaugeRate U ≠ 0 → Q U = (firstMoment R Q).re`. Two abstract finite-sum
   `Fin 3` countermodels with `c = 1`, `m₁ = 0`, and `G t ∈ Complex.slitPlane` globally on `ℝ`
   demonstrate that for every `0 < V`, dropping weight non-negativity allows strictly negative
   real curvature (`iteratedDeriv 2 E 0 = -2 / (V : ℂ)` with `(iteratedDeriv 2 E 0).re < 0`)
   and dropping weight reality allows non-real curvature (`iteratedDeriv 2 E 0 = (2 * Complex.I) / (V : ℂ)`
   with `(iteratedDeriv 2 E 0).im ≠ 0`).

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/Massive/Finite/Core.lean`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_12

open Filter MeasureTheory Set Topology
open YM.Lattice (Side)
open YM.QCD (su)
open YM.QCD.Lat (Grid Insertion Fields)
open YM.QCD.Grass (ber)
open YM.Wilson (prior)
open YM.Massive
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_02
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_11

/-! ## 1. Shifted phase-integral differentiation and finite charge moments -/

/-- Generalization of `T002_11.hasDerivAt_phase_integral` from `0` to any `t₀ : ℝ`
by translating the phase parameter `t = t₀ + (t - t₀)`. -/
theorem hasDerivAt_phase_integral_at {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (Q : C(X, ℝ)) (h : C(X, ℂ)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ u, Complex.exp (Complex.I * (t : ℂ) * (Q u : ℂ)) * h u ∂μ)
      (Complex.I * ∫ u, Complex.exp (Complex.I * (t₀ : ℂ) * (Q u : ℂ)) * ((Q u : ℂ) * h u) ∂μ)
      t₀ := by
  let hShift : C(X, ℂ) :=
    ⟨fun u => Complex.exp (Complex.I * (t₀ : ℂ) * (Q u : ℂ)) * h u, by fun_prop⟩
  have hd0 := hasDerivAt_phase_integral μ Q hShift
  have hsub : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).sub_const t₀
  have hcomp := hd0.scomp_of_eq t₀ hsub (sub_self t₀).symm
  have hfn :
      ((fun s : ℝ =>
          ∫ u, Complex.exp (Complex.I * (s : ℂ) * (Q u : ℂ)) * hShift u ∂μ) ∘
        fun t : ℝ => t - t₀) =
        fun t : ℝ => ∫ u, Complex.exp (Complex.I * (t : ℂ) * (Q u : ℂ)) * h u ∂μ := by
    funext t
    simp only [Function.comp_apply]
    congr 1
    funext u
    dsimp only [hShift, ContinuousMap.coe_mk]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hval :
      (1 : ℝ) • (Complex.I * ∫ u, (Q u : ℂ) * hShift u ∂μ) =
        Complex.I * ∫ u, Complex.exp (Complex.I * (t₀ : ℂ) * (Q u : ℂ)) * ((Q u : ℂ) * h u) ∂μ := by
    rw [one_smul]
    congr 1
    congr 1
    funext u
    dsimp only [hShift, ContinuousMap.coe_mk]
    ring
  rw [hfn, hval] at hcomp
  exact hcomp

variable {n : Side} {F : ℕ}

/-- First normalized charge moment `R.average (chargeInsertion Q)` at a finite regulator. -/
noncomputable def firstMoment (R : Regulator n F) (Q : C(Grid n, ℝ)) : ℂ :=
  R.average (chargeInsertion Q)

/-- Second normalized charge moment `R.average (chargeInsertion Q * chargeInsertion Q)`
at a finite regulator. -/
noncomputable def secondMoment (R : Regulator n F) (Q : C(Grid n, ℝ)) : ℂ :=
  R.average (chargeInsertion Q * chargeInsertion Q)

/-- Pointwise multiplication of two scalar charge insertions corresponds to squaring `Q`. -/
theorem chargeInsertion_mul_chargeInsertion (Q : C(Grid n, ℝ)) :
    chargeInsertion (F := F) Q * chargeInsertion Q = chargeInsertion (Q * Q) := by
  ext U
  simp only [ContinuousMap.mul_apply, chargeInsertion, ContinuousMap.coe_mk,
    smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, Complex.ofReal_mul]

/-- Explicit real-integral representation of `firstMoment R Q` against `R.gaugeRate`. -/
theorem firstMoment_eq_integral (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    firstMoment R Q =
      R.Z⁻¹ * ((∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n : ℝ) : ℂ) := by
  unfold firstMoment
  rw [average_apply]
  congr 1
  have hmul : chargeInsertion (F := F) Q = chargeInsertion Q * 1 := (mul_one _).symm
  rw [hmul, raw_charge_mul_eq_integral]
  have hsd : ∀ U : Grid n, scalarDensity R (1 : Insertion n F) U = (R.gaugeRate U : ℂ) := by
    intro U
    change ber _ ((R.density * 1) U) = (R.gaugeRate U : ℂ)
    rw [mul_one, ← R.gaugeRate_complex]
  simp only [hsd, ← Complex.ofReal_mul, integral_complex_ofReal]

/-- Explicit real-integral representation of `secondMoment R Q` against `R.gaugeRate`. -/
theorem secondMoment_eq_integral (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    secondMoment R Q =
      R.Z⁻¹ * ((∫ U : Grid n, (Q U) ^ 2 * R.gaugeRate U ∂prior su n : ℝ) : ℂ) := by
  unfold secondMoment
  rw [chargeInsertion_mul_chargeInsertion]
  have h1 := firstMoment_eq_integral R (Q * Q)
  unfold firstMoment at h1
  rw [h1]
  congr 2
  congr 1
  funext U
  simp [ContinuousMap.mul_apply, sq]

/-- `firstMoment R Q` always has zero imaginary part (including when `R.Z = 0`, where
it vanishes under Lean's total inverse `0⁻¹ = 0`). -/
theorem firstMoment_im_eq_zero (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    (firstMoment R Q).im = 0 := by
  rw [firstMoment_eq_integral, R.Z_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_im]

/-- `secondMoment R Q` always has zero imaginary part (including when `R.Z = 0`). -/
theorem secondMoment_im_eq_zero (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    (secondMoment R Q).im = 0 := by
  rw [secondMoment_eq_integral, R.Z_real, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_im]

/-- Derivative of `t ↦ R.raw (tiltInsertion Q t * x)` at any `t₀ : ℝ`. -/
theorem hasDerivAt_raw_tilt_at (R : Regulator n F) (Q : C(Grid n, ℝ))
    (x : Insertion n F) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => R.raw (tiltInsertion Q t * x))
      (Complex.I * R.raw (tiltInsertion Q t₀ * (chargeInsertion Q * x))) t₀ := by
  have hfn :
      (fun t : ℝ => R.raw (tiltInsertion Q t * x)) =
        fun t : ℝ =>
          ∫ U, Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * scalarDensity R x U ∂prior su n := by
    funext t
    exact raw_tilt_mul_eq_integral R Q x t
  have hval :
      R.raw (tiltInsertion Q t₀ * (chargeInsertion Q * x)) =
        ∫ U, Complex.exp (Complex.I * (t₀ : ℂ) * (Q U : ℂ)) *
          ((Q U : ℂ) * scalarDensity R x U) ∂prior su n := by
    rw [raw_tilt_mul_eq_integral]
    congr 1
    funext U
    congr 1
    simp only [scalarDensity, ContinuousMap.coe_mk, ContinuousMap.mul_apply, chargeInsertion]
    exact ber_scalar_insert (R.density U) (x U) (Q U : ℂ)
  rw [hfn, hval]
  exact hasDerivAt_phase_integral_at (prior su n) Q (scalarDensity R x) t₀

/-- Derivative of `t ↦ R.average (tiltInsertion Q t * x)` at any `t₀ : ℝ`
(holding unconditionally, including when `R.Z = 0`). -/
theorem hasDerivAt_tiltedAverage_at (R : Regulator n F) (Q : C(Grid n, ℝ))
    (x : Insertion n F) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ => R.average (tiltInsertion Q t * x))
      (Complex.I * R.average (tiltInsertion Q t₀ * (chargeInsertion Q * x))) t₀ := by
  simp only [average_apply]
  apply ((hasDerivAt_raw_tilt_at R Q x t₀).const_mul R.Z⁻¹).congr_deriv
  ring

/-- Derivative of `tiltedUnitAverage R Q : ℝ → ℂ` at every `t₀ : ℝ`. -/
theorem hasDerivAt_tiltedUnitAverage (R : Regulator n F) (Q : C(Grid n, ℝ)) (t₀ : ℝ) :
    HasDerivAt (tiltedUnitAverage R Q)
      (Complex.I * R.average (tiltInsertion Q t₀ * chargeInsertion Q)) t₀ := by
  change HasDerivAt (fun t : ℝ => R.average (tiltInsertion Q t)) _ t₀
  simpa only [mul_one] using hasDerivAt_tiltedAverage_at R Q (1 : Insertion n F) t₀

/-! ## 2. Principal logarithm branch and finite vacuum-energy density -/

/-- Principal-branch finite vacuum-energy density at fixed volume `V : ℝ`:
`t ↦ -(Complex.log (tiltedUnitAverage R Q t) / (V : ℂ))`, where `Complex.log` is
the principal complex logarithm (`Complex.log 1 = 0`, analytic on `Complex.slitPlane`
with `-(Real.pi) < (Complex.log z).im < Real.pi`). -/
noncomputable def vacuumEnergyDensity (R : Regulator n F) (Q : C(Grid n, ℝ))
    (V : ℝ) (t : ℝ) : ℂ :=
  -(Complex.log (tiltedUnitAverage R Q t) / (V : ℂ))

/-- Under `hZ : R.Z ≠ 0`, the principal branch evaluates to `0` at `t = 0`. -/
theorem vacuumEnergyDensity_zero (R : Regulator n F) (Q : C(Grid n, ℝ))
    (V : ℝ) (hZ : R.Z ≠ 0) :
    vacuumEnergyDensity R Q V 0 = 0 := by
  unfold vacuumEnergyDensity
  rw [tiltedUnitAverage_zero, R.average_one hZ, Complex.log_one, zero_div, neg_zero]

/-- Explicit slit-plane domain for the principal logarithm branch when `hZ : R.Z ≠ 0`:
on `|t| < ‖R.Z‖ / (chargeMomentAbs R Q + 1)`, `tiltedUnitAverage R Q t` has strictly
positive real part, hence lies in `Complex.slitPlane`, where `Complex.log` is a right
inverse of `Complex.exp` with imaginary part in `(-Real.pi, Real.pi)`. -/
theorem tiltedUnitAverage_mem_slitPlane_on_explicit_radius (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (hZ : R.Z ≠ 0) :
    let δ : ℝ := ‖R.Z‖ / (chargeMomentAbs R Q + 1)
    0 < δ ∧ ∀ t : ℝ, |t| < δ →
      0 < (tiltedUnitAverage R Q t).re ∧
      tiltedUnitAverage R Q t ∈ Complex.slitPlane ∧
      Complex.exp (Complex.log (tiltedUnitAverage R Q t)) = tiltedUnitAverage R Q t ∧
      -(Real.pi) < (Complex.log (tiltedUnitAverage R Q t)).im ∧
      (Complex.log (tiltedUnitAverage R Q t)).im < Real.pi := by
  intro δ
  rcases tiltedUnitAverage_re_pos_and_ne_zero_on_explicit_radius R Q hZ with ⟨hδ, hball⟩
  refine ⟨hδ, fun t ht => ?_⟩
  rcases hball t ht with ⟨hre, hne⟩
  have hslit : tiltedUnitAverage R Q t ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have him_lt : (Complex.log (tiltedUnitAverage R Q t)).im < Real.pi := by
    have hle := Complex.log_im_le_pi (tiltedUnitAverage R Q t)
    have hne_pi : (Complex.log (tiltedUnitAverage R Q t)).im ≠ Real.pi := by
      rw [Complex.log_im]
      exact Complex.slitPlane_arg_ne_pi hslit
    exact lt_of_le_of_ne hle hne_pi
  exact ⟨hre, hslit, Complex.exp_log hne, Complex.neg_pi_lt_log_im _, him_lt⟩

/-- When `hZ : R.Z ≠ 0`, `tiltedUnitAverage R Q t` lies in `Complex.slitPlane` on a
neighborhood of `t = 0`. -/
theorem eventually_tiltedUnitAverage_mem_slitPlane (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (hZ : R.Z ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), tiltedUnitAverage R Q t ∈ Complex.slitPlane := by
  have h0 : tiltedUnitAverage R Q 0 ∈ Complex.slitPlane := by
    rw [tiltedUnitAverage_zero, R.average_one hZ]
    exact Complex.one_mem_slitPlane
  exact (continuous_tiltedUnitAverage R Q).continuousAt.preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds h0)

/-- Pointwise first derivative of `vacuumEnergyDensity R Q V` at any `t : ℝ` where
`tiltedUnitAverage R Q t ∈ Complex.slitPlane`, written directly via `T002_10.tiltedFunctional`. -/
theorem hasDerivAt_vacuumEnergyDensity_of_mem_slitPlane (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) {t : ℝ}
    (ht : tiltedUnitAverage R Q t ∈ Complex.slitPlane) :
    HasDerivAt (vacuumEnergyDensity R Q V)
      (-(Complex.I * tiltedFunctional R Q t (chargeInsertion Q) / (V : ℂ))) t := by
  have hlog := (hasDerivAt_tiltedUnitAverage R Q t).clog_real ht
  have hdiv := (hlog.div_const (V : ℂ)).neg
  have hfn :
      (-fun s : ℝ => Complex.log (tiltedUnitAverage R Q s) / (V : ℂ)) =
        vacuumEnergyDensity R Q V := rfl
  rw [hfn] at hdiv
  refine hdiv.congr_deriv ?_
  change -(Complex.I * R.average (tiltInsertion Q t * chargeInsertion Q) /
      tiltedUnitAverage R Q t / (V : ℂ)) =
    -(Complex.I * ((tiltedUnitAverage R Q t)⁻¹ *
      R.average (tiltInsertion Q t * chargeInsertion Q)) / (V : ℂ))
  rw [div_eq_mul_inv]
  ring

/-- When `hZ : R.Z ≠ 0`, `vacuumEnergyDensity R Q V` has the tilted-functional derivative
on a neighborhood of `t = 0`. -/
theorem eventually_hasDerivAt_vacuumEnergyDensity (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) (hZ : R.Z ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (vacuumEnergyDensity R Q V)
        (-(Complex.I * tiltedFunctional R Q t (chargeInsertion Q) / (V : ℂ))) t :=
  (eventually_tiltedUnitAverage_mem_slitPlane R Q hZ).mono fun _ ht =>
    hasDerivAt_vacuumEnergyDensity_of_mem_slitPlane R Q V ht

/-- First derivative at `t = 0` of `vacuumEnergyDensity R Q V` under `hZ : R.Z ≠ 0`
and fixed positive volume `hV : 0 < V`: equals `-(Complex.I * firstMoment R Q / (V : ℂ))`. -/
theorem hasDerivAt_vacuumEnergyDensity_zero (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) (hZ : R.Z ≠ 0) (_hV : 0 < V) :
    HasDerivAt (vacuumEnergyDensity R Q V)
      (-(Complex.I * firstMoment R Q / (V : ℂ))) 0 := by
  have h0 : tiltedUnitAverage R Q 0 ∈ Complex.slitPlane := by
    rw [tiltedUnitAverage_zero, R.average_one hZ]
    exact Complex.one_mem_slitPlane
  have hd := hasDerivAt_vacuumEnergyDensity_of_mem_slitPlane R Q V h0
  refine hd.congr_deriv ?_
  have htf : tiltedFunctional R Q 0 (chargeInsertion Q) = firstMoment R Q := by
    change (tiltedUnitAverage R Q 0)⁻¹ * R.average (tiltInsertion Q 0 * chargeInsertion Q) =
      R.average (chargeInsertion Q)
    rw [tiltedUnitAverage_zero, R.average_one hZ, inv_one, one_mul, tiltInsertion_zero, one_mul]
  rw [htf]

/-! ## 3. Curvature at zero, first-moment hypotheses, and logarithm branch invariance -/

/-- Main curvature theorem at `t = 0`: for a fixed finite regulator `R` with `hZ : R.Z ≠ 0`,
continuous real charge `Q`, and fixed positive volume `hV : 0 < V`, the derivative of
`vacuumEnergyDensity R Q V` is differentiable at `0` with derivative
`(secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)`. -/
theorem hasDerivAt_deriv_vacuumEnergyDensity_zero (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) (hZ : R.Z ≠ 0) (_hV : 0 < V) :
    HasDerivAt (deriv (vacuumEnergyDensity R Q V))
      ((secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)) 0 := by
  have htf := hasDerivAt_tiltedFunctional_zero R Q (chargeInsertion Q) hZ
  have hscaled := (((htf.const_mul Complex.I).div_const (V : ℂ)).neg)
  have hderiv_val :
      -(Complex.I *
          (Complex.I *
            (R.average (chargeInsertion Q * chargeInsertion Q) -
              R.average (chargeInsertion Q) * R.average (chargeInsertion Q))) / (V : ℂ)) =
        (secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ) := by
    unfold secondMoment firstMoment
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      -(Complex.I *
          (Complex.I *
            (R.average (chargeInsertion Q * chargeInsertion Q) -
              R.average (chargeInsertion Q) * R.average (chargeInsertion Q))) / (V : ℂ))
          = -((Complex.I * Complex.I) *
              (R.average (chargeInsertion Q * chargeInsertion Q) -
                R.average (chargeInsertion Q) ^ 2) / (V : ℂ)) := by ring
      _ = -((-1 : ℂ) *
              (R.average (chargeInsertion Q * chargeInsertion Q) -
                R.average (chargeInsertion Q) ^ 2) / (V : ℂ)) := by rw [hI2]
      _ = (R.average (chargeInsertion Q * chargeInsertion Q) -
              R.average (chargeInsertion Q) ^ 2) / (V : ℂ) := by ring
  have haux :
      HasDerivAt (fun t : ℝ => -(Complex.I * tiltedFunctional R Q t (chargeInsertion Q) / (V : ℂ)))
        ((secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)) 0 :=
    hscaled.congr_deriv hderiv_val
  have heq :
      deriv (vacuumEnergyDensity R Q V) =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => -(Complex.I * tiltedFunctional R Q t (chargeInsertion Q) / (V : ℂ)) :=
    (eventually_hasDerivAt_vacuumEnergyDensity R Q V hZ).mono fun _ h => h.deriv
  exact haux.congr_of_eventuallyEq heq

/-- Equivalent `iteratedDeriv 2` form of the finite vacuum-energy curvature at `t = 0`
under `hZ : R.Z ≠ 0` and `hV : 0 < V`. -/
theorem iteratedDeriv_two_vacuumEnergyDensity_zero (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) (hZ : R.Z ≠ 0) (hV : 0 < V) :
    iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 =
      (secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_vacuumEnergyDensity_zero R Q V hZ hV).deriv

/-- Under the additional vanishing-first-moment hypothesis `hm1 : firstMoment R Q = 0`
(with `hZ : R.Z ≠ 0` and `hV : 0 < V`), `t = 0` is a stationary point and the curvature
reduces to `secondMoment R Q / (V : ℂ)`. -/
theorem vacuumEnergyDensity_curvature_of_firstMoment_eq_zero (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) (hZ : R.Z ≠ 0) (hV : 0 < V)
    (hm1 : firstMoment R Q = 0) :
    HasDerivAt (vacuumEnergyDensity R Q V) 0 0 ∧
    HasDerivAt (deriv (vacuumEnergyDensity R Q V)) (secondMoment R Q / (V : ℂ)) 0 ∧
    iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = secondMoment R Q / (V : ℂ) := by
  have h1 := hasDerivAt_vacuumEnergyDensity_zero R Q V hZ hV
  have h2 := hasDerivAt_deriv_vacuumEnergyDensity_zero R Q V hZ hV
  have h3 := iteratedDeriv_two_vacuumEnergyDensity_zero R Q V hZ hV
  rw [hm1] at h1 h2 h3
  simp only [mul_zero, zero_div, neg_zero, sq, sub_zero] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- For any nonzero volume `hV : V ≠ 0`, the connected curvature
`(secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)` coincides with the bare second-moment
ratio `secondMoment R Q / (V : ℂ)` if and only if `firstMoment R Q = 0`. -/
theorem curvature_eq_secondMoment_div_iff (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) (hV : V ≠ 0) :
    (secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ) = secondMoment R Q / (V : ℂ) ↔
      firstMoment R Q = 0 := by
  have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
  rw [div_left_inj' hVc, sub_eq_self, sq_eq_zero_iff]

/-- For any nonzero volume `hV : V ≠ 0`, the first-derivative formula
`-(Complex.I * firstMoment R Q / (V : ℂ))` vanishes if and only if `firstMoment R Q = 0`. -/
theorem firstDeriv_eq_zero_iff (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) (hV : V ≠ 0) :
    -(Complex.I * firstMoment R Q / (V : ℂ)) = 0 ↔ firstMoment R Q = 0 := by
  have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
  simp [hVc, Complex.I_ne_zero]

/-- Constant-charge check (`Q ≡ c`): when `hZ : R.Z ≠ 0` and `hV : 0 < V`, the moments
are `firstMoment = c` and `secondMoment = c ^ 2`, the slope at `0` is `-i c / V`, and the
curvature at `0` is identically `0` (whereas `secondMoment / V = c ^ 2 / V`). -/
theorem vacuumEnergyDensity_const_charge (R : Regulator n F) (c : ℝ)
    (V : ℝ) (hZ : R.Z ≠ 0) (hV : 0 < V) :
    let Q : C(Grid n, ℝ) := ContinuousMap.const _ c
    firstMoment R Q = (c : ℂ) ∧
    secondMoment R Q = (c : ℂ) ^ 2 ∧
    HasDerivAt (vacuumEnergyDensity R Q V) (-(Complex.I * (c : ℂ) / (V : ℂ))) 0 ∧
    HasDerivAt (deriv (vacuumEnergyDensity R Q V)) 0 0 ∧
    iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = 0 := by
  intro Q
  have hcharge : chargeInsertion (F := F) Q = (c : ℂ) • (1 : Insertion n F) := by
    ext U
    rfl
  have hm1 : firstMoment R Q = (c : ℂ) := by
    unfold firstMoment
    rw [hcharge, map_smul, R.average_one hZ, smul_eq_mul, mul_one]
  have hm2 : secondMoment R Q = (c : ℂ) ^ 2 := by
    unfold secondMoment
    rw [hcharge, smul_mul_assoc, mul_smul_comm, one_mul, map_smul, map_smul,
      R.average_one hZ, smul_eq_mul, smul_eq_mul, mul_one, sq]
  have h1 := hasDerivAt_vacuumEnergyDensity_zero R Q V hZ hV
  have h2 := hasDerivAt_deriv_vacuumEnergyDensity_zero R Q V hZ hV
  have h3 := iteratedDeriv_two_vacuumEnergyDensity_zero R Q V hZ hV
  rw [hm1] at h1
  rw [hm1, hm2, sub_self, zero_div] at h2 h3
  exact ⟨hm1, hm2, h1, h2, h3⟩

/-- Local logarithm branch uniqueness up to `2 * Real.pi * Complex.I * k`: under
`hZ : R.Z ≠ 0`, any function `L : ℝ → ℂ` continuous at `0` that satisfies
`Complex.exp (L t) = tiltedUnitAverage R Q t` near `0` differs from the principal branch
`Complex.log ∘ tiltedUnitAverage R Q` on a neighborhood of `0` by a fixed integer multiple
of `2 * Real.pi * Complex.I`. -/
theorem exists_int_branch_shift (R : Regulator n F) (Q : C(Grid n, ℝ))
    (hZ : R.Z ≠ 0) {L : ℝ → ℂ}
    (hexp : ∀ᶠ t in 𝓝 (0 : ℝ), Complex.exp (L t) = tiltedUnitAverage R Q t)
    (hcont : ContinuousAt L 0) :
    ∃ k : ℤ, ∀ᶠ t in 𝓝 (0 : ℝ),
      L t = Complex.log (tiltedUnitAverage R Q t) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
  let g : ℝ → ℂ := fun t => L t - Complex.log (tiltedUnitAverage R Q t)
  have hslit_ev := eventually_tiltedUnitAverage_mem_slitPlane R Q hZ
  have h0_slit : tiltedUnitAverage R Q 0 ∈ Complex.slitPlane := by
    rw [tiltedUnitAverage_zero, R.average_one hZ]
    exact Complex.one_mem_slitPlane
  have hg_exp : ∀ᶠ t in 𝓝 (0 : ℝ), Complex.exp (g t) = 1 := by
    filter_upwards [hexp, hslit_ev] with t ht_exp ht_slit
    have hne : tiltedUnitAverage R Q t ≠ 0 := Complex.slitPlane_ne_zero ht_slit
    change Complex.exp (L t - Complex.log (tiltedUnitAverage R Q t)) = 1
    rw [Complex.exp_sub, ht_exp, Complex.exp_log hne, div_self hne]
  have hg0 : Complex.exp (g 0) = 1 := hg_exp.self_of_nhds
  rcases Complex.exp_eq_one_iff.mp hg0 with ⟨k₀, hk₀⟩
  have hg_cont : ContinuousAt g 0 :=
    hcont.sub (((Complex.hasDerivAt_log h0_slit).continuousAt).comp
      (continuous_tiltedUnitAverage R Q).continuousAt)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hball : ∀ᶠ t in 𝓝 (0 : ℝ), ‖g t - g 0‖ < 2 * Real.pi := by
    have hmem : Metric.ball (g 0) (2 * Real.pi) ∈ 𝓝 (g 0) :=
      Metric.ball_mem_nhds (g 0) h2pi_pos
    exact (hg_cont.tendsto.eventually hmem).mono fun t ht => by
      simpa [Metric.mem_ball, dist_eq_norm] using ht
  refine ⟨k₀, ?_⟩
  filter_upwards [hg_exp, hball] with t ht_exp ht_ball
  rcases Complex.exp_eq_one_iff.mp ht_exp with ⟨k, hk⟩
  have hdiff : g t - g 0 = (((k - k₀ : ℤ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hk, hk₀]
    push_cast
    ring
  have hnorm : ‖g t - g 0‖ = |((k - k₀ : ℤ) : ℝ)| * (2 * Real.pi) := by
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  rw [hnorm] at ht_ball
  have habs_lt : |((k - k₀ : ℤ) : ℝ)| < 1 := by
    nlinarith
  have habs_int : |k - k₀| < 1 := by
    exact_mod_cast habs_lt
  have hkeq : k = k₀ := sub_eq_zero.mp (Int.abs_lt_one_iff.mp habs_int)
  have hgt : g t = (k₀ : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hk, hkeq]
  exact eq_add_of_sub_eq' hgt

/-- Branch independence of first and second derivatives at `0`: for any logarithm branch `L`
of `tiltedUnitAverage R Q` near `0` that is continuous at `0` (under `hZ : R.Z ≠ 0` and
`hV : 0 < V`), `t ↦ -(L t / (V : ℂ))` has the exact same first derivative and curvature at `0`
as the principal branch `vacuumEnergyDensity R Q V`. -/
theorem branch_vacuumEnergyDensity_derivatives_zero (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) (hZ : R.Z ≠ 0) (hV : 0 < V)
    {L : ℝ → ℂ}
    (hexp : ∀ᶠ t in 𝓝 (0 : ℝ), Complex.exp (L t) = tiltedUnitAverage R Q t)
    (hcont : ContinuousAt L 0) :
    let E_L : ℝ → ℂ := fun t => -(L t / (V : ℂ))
    HasDerivAt E_L (-(Complex.I * firstMoment R Q / (V : ℂ))) 0 ∧
    HasDerivAt (deriv E_L) ((secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)) 0 ∧
    iteratedDeriv 2 E_L 0 = (secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ) := by
  intro E_L
  rcases exists_int_branch_shift R Q hZ hexp hcont with ⟨k, hshift⟩
  let cShift : ℂ := -((k : ℂ) * (2 * Real.pi * Complex.I) / (V : ℂ))
  have hE_eq : E_L =ᶠ[𝓝 (0 : ℝ)] fun t => vacuumEnergyDensity R Q V t + cShift := by
    filter_upwards [hshift] with t ht
    dsimp only [E_L, vacuumEnergyDensity, cShift]
    rw [ht, add_div, neg_add]
  have h1 : HasDerivAt E_L (-(Complex.I * firstMoment R Q / (V : ℂ))) 0 := by
    have hadd := (hasDerivAt_vacuumEnergyDensity_zero R Q V hZ hV).add_const cShift
    exact hadd.congr_of_eventuallyEq hE_eq
  have hderiv_eq : deriv E_L =ᶠ[𝓝 (0 : ℝ)] deriv (vacuumEnergyDensity R Q V) := by
    filter_upwards [hE_eq.eventuallyEq_nhds] with t ht
    have hsub : deriv (fun s => vacuumEnergyDensity R Q V s + cShift) t =
        deriv (vacuumEnergyDensity R Q V) t :=
      deriv_add_const (f := vacuumEnergyDensity R Q V) (x := t) cShift
    rw [ht.deriv_eq, hsub]
  have h2 : HasDerivAt (deriv E_L) ((secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)) 0 :=
    (hasDerivAt_deriv_vacuumEnergyDensity_zero R Q V hZ hV).congr_of_eventuallyEq hderiv_eq
  have h3 : iteratedDeriv 2 E_L 0 = (secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h2.deriv
  exact ⟨h1, h2, h3⟩

/-- Degenerate `R.Z = 0` totalization check: when `R.Z = 0`, `tiltedUnitAverage R Q t = 0`
for all `t : ℝ`, so `Complex.log 0 = 0` collapses `vacuumEnergyDensity R Q V` identically
to `0` (with zero first and second derivatives at `0`), even though
`tiltedUnitAverage R Q 0 = 0 ∉ Complex.slitPlane`. -/
theorem vacuumEnergyDensity_eq_zero_of_Z_eq_zero (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (V : ℝ) (hZ : R.Z = 0) :
    (∀ t : ℝ, vacuumEnergyDensity R Q V t = 0) ∧
    HasDerivAt (vacuumEnergyDensity R Q V) 0 0 ∧
    HasDerivAt (deriv (vacuumEnergyDensity R Q V)) 0 0 ∧
    iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = 0 := by
  have hall : ∀ t : ℝ, vacuumEnergyDensity R Q V t = 0 := fun t => by
    unfold vacuumEnergyDensity
    rw [tiltedUnitAverage_eq_zero_of_Z_eq_zero R Q hZ t, Complex.log_zero, zero_div, neg_zero]
  have hfun : vacuumEnergyDensity R Q V = fun _ => (0 : ℂ) := funext hall
  have h1 : HasDerivAt (vacuumEnergyDensity R Q V) 0 0 := by
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hd : deriv (vacuumEnergyDensity R Q V) = fun _ => (0 : ℂ) := by
    rw [hfun]
    ext t
    exact deriv_const t (0 : ℂ)
  have h2 : HasDerivAt (deriv (vacuumEnergyDensity R Q V)) 0 0 := by
    rw [hd]
    exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have h3 : iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h2.deriv
  exact ⟨hall, h1, h2, h3⟩

/-- Degenerate `V = 0` totalization check: under Lean's total division `z / 0 = 0`,
`vacuumEnergyDensity R Q 0` collapses identically to `0` with zero first and second
derivatives at `0`. -/
theorem vacuumEnergyDensity_eq_zero_of_V_eq_zero (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    (∀ t : ℝ, vacuumEnergyDensity R Q 0 t = 0) ∧
    HasDerivAt (vacuumEnergyDensity R Q 0) 0 0 ∧
    HasDerivAt (deriv (vacuumEnergyDensity R Q 0)) 0 0 ∧
    iteratedDeriv 2 (vacuumEnergyDensity R Q 0) 0 = 0 := by
  have hall : ∀ t : ℝ, vacuumEnergyDensity R Q 0 t = 0 := fun t => by
    unfold vacuumEnergyDensity
    simp
  have hfun : vacuumEnergyDensity R Q 0 = fun _ => (0 : ℂ) := funext hall
  have h1 : HasDerivAt (vacuumEnergyDensity R Q 0) 0 0 := by
    rw [hfun]
    exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hd : deriv (vacuumEnergyDensity R Q 0) = fun _ => (0 : ℂ) := by
    rw [hfun]
    ext t
    exact deriv_const t (0 : ℂ)
  have h2 : HasDerivAt (deriv (vacuumEnergyDensity R Q 0)) 0 0 := by
    rw [hd]
    exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have h3 : iteratedDeriv 2 (vacuumEnergyDensity R Q 0) 0 = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h2.deriv
  exact ⟨hall, h1, h2, h3⟩

/-! ## 4. Separate reality and conditional sign analysis (plus abstract countermodels) -/

/-- Reality of the finite regulator curvature formula: because `R.gaugeRate` and `R.Z`
are real (`YM.Massive.Regulator.partition`, `Z_real`), `(secondMoment R Q - firstMoment R Q ^ 2) / V`
always has zero imaginary part (without any sign assumption on `R.gaugeRate`). -/
theorem curvature_im_eq_zero (R : Regulator n F) (Q : C(Grid n, ℝ)) (V : ℝ) :
    ((secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)).im = 0 := by
  have h1 : firstMoment R Q = ((firstMoment R Q).re : ℂ) :=
    Complex.ext rfl (by simp [firstMoment_im_eq_zero])
  have h2 : secondMoment R Q = ((secondMoment R Q).re : ℂ) :=
    Complex.ext rfl (by simp [secondMoment_im_eq_zero])
  rw [h1, h2, ← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Variance-integral identity for the real part of the finite regulator curvature under
`hZ : R.Z ≠ 0` and `hV : V ≠ 0` (holding for arbitrary real-valued `R.gaugeRate`, without
assuming `R.gaugeRate ≥ 0`). -/
theorem curvature_re_eq_variance_integral (R : Regulator n F) (Q : C(Grid n, ℝ))
    (V : ℝ) (hZ : R.Z ≠ 0) (_hV : V ≠ 0) :
    ((secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)).re =
      (V * R.Z.re)⁻¹ *
        ∫ U : Grid n, (Q U - (firstMoment R Q).re) ^ 2 * R.gaugeRate U ∂prior su n := by
  have hZre_ne : R.Z.re ≠ 0 := (average_one_iff_re_ne_zero R).mp ((average_one_iff R).mpr hZ)
  have hZint : ∫ U : Grid n, R.gaugeRate U ∂prior su n = R.Z.re := by
    rw [R.partition, Complex.ofReal_re]
  have hm1_re : (firstMoment R Q).re =
      (R.Z.re)⁻¹ * ∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n := by
    conv_lhs => rw [firstMoment_eq_integral, R.Z_real]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hm2_re : (secondMoment R Q).re =
      (R.Z.re)⁻¹ * ∫ U : Grid n, (Q U) ^ 2 * R.gaugeRate U ∂prior su n := by
    conv_lhs => rw [secondMoment_eq_integral, R.Z_real]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1 : firstMoment R Q = ((firstMoment R Q).re : ℂ) :=
    Complex.ext rfl (by simp [firstMoment_im_eq_zero])
  have h2 : secondMoment R Q = ((secondMoment R Q).re : ℂ) :=
    Complex.ext rfl (by simp [secondMoment_im_eq_zero])
  have hlhs : ((secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ)).re =
      ((secondMoment R Q).re - (firstMoment R Q).re ^ 2) / V := by
    conv_lhs => rw [h1, h2]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
  set m1 : ℝ := (firstMoment R Q).re
  have hgr_cont : Continuous R.gaugeRate := R.continuous_gaugeRate
  have hint0 : Integrable R.gaugeRate (prior su n) :=
    hgr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint1 : Integrable (fun U : Grid n => Q U * R.gaugeRate U) (prior su n) :=
    (Q.continuous.mul hgr_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U : Grid n => (Q U) ^ 2 * R.gaugeRate U) (prior su n) :=
    ((Q.continuous.pow 2).mul hgr_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint1' : Integrable (fun U : Grid n => 2 * m1 * (Q U * R.gaugeRate U)) (prior su n) :=
    hint1.const_mul (2 * m1)
  have hint_sub :
      Integrable (fun U : Grid n => (Q U) ^ 2 * R.gaugeRate U - 2 * m1 * (Q U * R.gaugeRate U))
        (prior su n) :=
    hint2.sub hint1'
  have hint0' : Integrable (fun U : Grid n => m1 ^ 2 * R.gaugeRate U) (prior su n) :=
    hint0.const_mul (m1 ^ 2)
  have hexp :
      (fun U : Grid n => (Q U - m1) ^ 2 * R.gaugeRate U) =
        fun U => ((Q U) ^ 2 * R.gaugeRate U - 2 * m1 * (Q U * R.gaugeRate U)) +
          m1 ^ 2 * R.gaugeRate U := by
    funext U
    ring
  have hvar :
      (∫ U : Grid n, (Q U - m1) ^ 2 * R.gaugeRate U ∂prior su n) =
        (∫ U : Grid n, (Q U) ^ 2 * R.gaugeRate U ∂prior su n) -
          2 * m1 * (∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n) +
          m1 ^ 2 * (∫ U : Grid n, R.gaugeRate U ∂prior su n) := by
    rw [hexp, integral_add hint_sub hint0', integral_sub hint2 hint1',
      integral_const_mul, integral_const_mul]
  have hQ1 : (∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n) = R.Z.re * m1 := by
    have hm1' : m1 = (R.Z.re)⁻¹ * ∫ U : Grid n, Q U * R.gaugeRate U ∂prior su n := hm1_re
    rw [hm1']
    field_simp [hZre_ne]
  have hQ2 : (∫ U : Grid n, (Q U) ^ 2 * R.gaugeRate U ∂prior su n) =
      R.Z.re * (secondMoment R Q).re := by
    rw [hm2_re]
    field_simp [hZre_ne]
  rw [hlhs, hvar, hZint, hQ1, hQ2]
  field_simp [hZre_ne]
  ring

/-- Conditional sign theorem (kept explicitly separate from the general moment formula):
under the additional hypotheses `hgr : ∀ U, 0 ≤ R.gaugeRate U`, `hZpos : 0 < R.Z.re`,
and `hV : 0 < V`, the curvature at `t = 0` is real and nonnegative. -/
theorem curvature_re_nonneg_of_nonneg_gaugeRate (R : Regulator n F) (Q : C(Grid n, ℝ))
    (V : ℝ) (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U)
    (hZpos : 0 < R.Z.re) (hV : 0 < V) :
    (iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0).im = 0 ∧
    0 ≤ (iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0).re := by
  have hZ : R.Z ≠ 0 := (average_one_iff R).mp (average_one_of_re_pos R hZpos)
  rw [iteratedDeriv_two_vacuumEnergyDensity_zero R Q V hZ hV]
  refine ⟨curvature_im_eq_zero R Q V, ?_⟩
  rw [curvature_re_eq_variance_integral R Q V hZ hV.ne']
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg hV.le hZpos.le))
    (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (hgr U))

/-- Exact vanishing criterion under `hgr : ∀ U, 0 ≤ R.gaugeRate U`, `hZpos : 0 < R.Z.re`,
and `hV : 0 < V`: because `prior su n` has full open support on `Grid n`, the curvature
vanishes at `t = 0` if and only if `Q` is constant (equal to `(firstMoment R Q).re`) on
`{U : Grid n | R.gaugeRate U ≠ 0}`. -/
theorem curvature_eq_zero_iff_of_nonneg_gaugeRate (R : Regulator n F) (Q : C(Grid n, ℝ))
    (V : ℝ) (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U)
    (hZpos : 0 < R.Z.re) (hV : 0 < V) :
    iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = 0 ↔
      ∀ U : Grid n, R.gaugeRate U ≠ 0 → Q U = (firstMoment R Q).re := by
  have hZ : R.Z ≠ 0 := (average_one_iff R).mp (average_one_of_re_pos R hZpos)
  have hiter := iteratedDeriv_two_vacuumEnergyDensity_zero R Q V hZ hV
  have him : (iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0).im = 0 := by
    rw [hiter]
    exact curvature_im_eq_zero R Q V
  have hre : (iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0).re =
      (V * R.Z.re)⁻¹ *
        ∫ U : Grid n, (Q U - (firstMoment R Q).re) ^ 2 * R.gaugeRate U ∂prior su n := by
    rw [hiter]
    exact curvature_re_eq_variance_integral R Q V hZ hV.ne'
  let g : Grid n → ℝ := fun U => (Q U - (firstMoment R Q).re) ^ 2 * R.gaugeRate U
  have hg_cont : Continuous g :=
    ((Q.continuous.sub continuous_const).pow 2).mul R.continuous_gaugeRate
  have hg_nonneg : ∀ U : Grid n, 0 ≤ g U := fun U => mul_nonneg (sq_nonneg _) (hgr U)
  have hg_int : Integrable g (prior su n) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfac_pos : 0 < (V * R.Z.re)⁻¹ := inv_pos.mpr (mul_pos hV hZpos)
  constructor
  · intro hcurv0 U hgrU
    have hre0 : (iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0).re = 0 := by
      rw [hcurv0, Complex.zero_re]
    rw [hre] at hre0
    have hint0 : ∫ u : Grid n, g u ∂prior su n = 0 :=
      (mul_eq_zero.mp hre0).resolve_left hfac_pos.ne'
    have hnot_pos : ¬ 0 < ∫ u : Grid n, g u ∂prior su n := by linarith
    have hsupp_zero : prior su n (Function.support g) = 0 := by
      by_contra hne
      have hpos : 0 < prior su n (Function.support g) := pos_iff_ne_zero.mpr hne
      exact hnot_pos ((integral_pos_iff_support_of_nonneg hg_nonneg hg_int).mpr hpos)
    have hopen : IsOpen (Function.support g) := isOpen_ne_fun hg_cont continuous_const
    haveI : Measure.IsOpenPosMeasure (prior su n) := by
      unfold prior
      infer_instance
    have hgU0 : g U = 0 := by
      by_contra hne
      have hpos : 0 < prior su n (Function.support g) :=
        hopen.measure_pos (prior su n) ⟨U, hne⟩
      exact hpos.ne' hsupp_zero
    have hsq0 : (Q U - (firstMoment R Q).re) ^ 2 = 0 :=
      (mul_eq_zero.mp hgU0).resolve_right hgrU
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hconst
    have hg_zero : ∀ U : Grid n, g U = 0 := fun U => by
      by_cases hgrU : R.gaugeRate U = 0
      · simp [g, hgrU]
      · simp [g, hconst U hgrU]
    have hint0 : ∫ u : Grid n, g u ∂prior su n = 0 := by
      simp [hg_zero]
    apply Complex.ext
    · rw [hre, hint0, mul_zero, Complex.zero_re]
    · rw [him, Complex.zero_im]

/-- Abstract sign-changing real-weight countermodel on `Fin 3` (finite sums, i.e., counting
measure, with `f = (-1, 0, 1)` and real weights `w = (-1, 3, -1)`): proves `c = 1`, `m₁ = 0`,
`m₂ = -2`, and `1 ≤ (G t).re ∧ G t ∈ Complex.slitPlane` for all `t : ℝ` (with
`G t = 3 - 2 * Real.cos t` shown in the proof), yet for every `0 < V` the principal-branch
vacuum-energy curvature at `0` satisfies `iteratedDeriv 2 E 0 = -2 / (V : ℂ)` and
`(iteratedDeriv 2 E 0).re < 0`. This shows non-negativity cannot be derived from
`c = 1`, `m₁ = 0`, and global slit-plane membership without weight non-negativity. -/
theorem signed_real_weight_negative_curvature_countermodel (V : ℝ) (hV : 0 < V) :
    let f : Fin 3 → ℝ := ![-1, 0, 1]
    let w : Fin 3 → ℂ := ![-1, 3, -1]
    let c : ℂ := ∑ j : Fin 3, w j
    let m₁ : ℂ := c⁻¹ * ∑ j : Fin 3, (f j : ℂ) * w j
    let m₂ : ℂ := c⁻¹ * ∑ j : Fin 3, (f j : ℂ) ^ 2 * w j
    let G : ℝ → ℂ := fun t =>
      c⁻¹ * ∑ j : Fin 3, Complex.exp (Complex.I * (t : ℂ) * (f j : ℂ)) * w j
    let E : ℝ → ℂ := fun t => -(Complex.log (G t) / (V : ℂ))
    c = 1 ∧
    m₁ = 0 ∧
    m₂ = -2 ∧
    (∀ t : ℝ, 1 ≤ (G t).re ∧ G t ∈ Complex.slitPlane) ∧
    HasDerivAt E 0 0 ∧
    HasDerivAt (deriv E) (-2 / (V : ℂ)) 0 ∧
    iteratedDeriv 2 E 0 = -2 / (V : ℂ) ∧
    (iteratedDeriv 2 E 0).re < 0 := by
  intro f w c m₁ m₂ G E
  have hc : c = 1 := by
    simp [c, w, Fin.sum_univ_three]
    norm_num
  have hm1 : m₁ = 0 := by
    simp [m₁, hc, f, w, Fin.sum_univ_three]
  have hm2 : m₂ = -2 := by
    simp [m₂, hc, f, w, Fin.sum_univ_three]
    norm_num
  have hG_eq : ∀ t : ℝ, G t = ((3 - 2 * Real.cos t : ℝ) : ℂ) := by
    intro t
    simp only [G, hc, inv_one, one_mul, Fin.sum_univ_three, f, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have ha : Complex.I * (t : ℂ) * (-1 : ℂ) = -(t : ℂ) * Complex.I := by ring
    have hb : Complex.I * (t : ℂ) * (1 : ℂ) = (t : ℂ) * Complex.I := by ring
    have h0 : Complex.I * (t : ℂ) * (0 : ℂ) = 0 := by ring
    push_cast
    rw [ha, hb, h0, Complex.exp_zero, Complex.cos]
    ring
  have hG_slit : ∀ t : ℝ, 1 ≤ (G t).re ∧ G t ∈ Complex.slitPlane := by
    intro t
    rw [hG_eq t, Complex.ofReal_re]
    have h1 : 1 ≤ 3 - 2 * Real.cos t := by linarith [Real.cos_le_one t]
    have hpos : 0 < ((3 - 2 * Real.cos t : ℝ) : ℂ).re := by
      rw [Complex.ofReal_re]
      linarith
    exact ⟨h1, Complex.mem_slitPlane_iff.mpr (Or.inl hpos)⟩
  have hG_deriv : ∀ t : ℝ, HasDerivAt G ((2 * Real.sin t : ℝ) : ℂ) t := by
    intro t
    have hfn : G = fun s : ℝ => ((3 - 2 * Real.cos s : ℝ) : ℂ) := funext hG_eq
    rw [hfn]
    have hreal : HasDerivAt (fun s : ℝ => 3 - 2 * Real.cos s) (2 * Real.sin t) t := by
      have h1 := ((Real.hasDerivAt_cos t).const_mul (2 : ℝ)).const_sub (3 : ℝ)
      refine h1.congr_deriv ?_
      ring
    exact hreal.ofReal_comp
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (-(((2 * Real.sin t : ℝ) : ℂ) / G t / (V : ℂ))) t := by
    intro t
    exact (((hG_deriv t).clog_real (hG_slit t).2).div_const (V : ℂ)).neg
  have hE0 : HasDerivAt E 0 0 := by
    have h := hE_deriv 0
    simpa [Real.sin_zero] using h
  have hE'_eq : deriv E = fun t : ℝ => -(((2 * Real.sin t : ℝ) : ℂ) / G t / (V : ℂ)) := by
    funext t
    exact (hE_deriv t).deriv
  have hE2 : HasDerivAt (deriv E) (-2 / (V : ℂ)) 0 := by
    rw [hE'_eq]
    have hnum : HasDerivAt (fun t : ℝ => ((2 * Real.sin t : ℝ) : ℂ)) 2 0 := by
      have hr : HasDerivAt (fun t : ℝ => 2 * Real.sin t) (2 * Real.cos 0) 0 :=
        (Real.hasDerivAt_sin 0).const_mul 2
      simpa [Real.cos_zero] using hr.ofReal_comp
    have hG0 : G 0 = 1 := by
      rw [hG_eq 0, Real.cos_zero]
      norm_num
    have hq := (hnum.div (hG_deriv 0) (by rw [hG0]; exact one_ne_zero))
    have hscaled := (hq.div_const (V : ℂ)).neg
    refine hscaled.congr_deriv ?_
    rw [hG0, Real.sin_zero]
    simp
    ring
  have hiter : iteratedDeriv 2 E 0 = -2 / (V : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hE2.deriv
  have hneg : (iteratedDeriv 2 E 0).re < 0 := by
    rw [hiter]
    have hre : ((-2 : ℂ) / (V : ℂ)).re = (-2 : ℝ) / V := by
      have h2 : (-2 : ℂ) = ((-2 : ℝ) : ℂ) := by norm_num
      rw [h2, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre]
    exact div_neg_of_neg_of_pos (by norm_num) hV
  exact ⟨hc, hm1, hm2, hG_slit, hE0, hE2, hiter, hneg⟩

/-- Abstract complex-weight countermodel on `Fin 3` (finite sums, i.e., counting measure,
with `f = (-1, 0, 1)` and complex weights `w = (i, 1 - 2i, i)`): proves `c = 1`, `m₁ = 0`,
`m₂ = 2 * Complex.I`, and `(G t).re = 1 ∧ G t ∈ Complex.slitPlane` for all `t : ℝ` (with
`G t = 1 + 2i (Real.cos t - 1)` shown in the proof), yet for every `0 < V` the
principal-branch vacuum-energy curvature at `0` satisfies
`iteratedDeriv 2 E 0 = (2 * Complex.I) / (V : ℂ)` and `(iteratedDeriv 2 E 0).im ≠ 0`
(with imaginary part `2 / V` shown in the proof). -/
theorem complex_weight_nonreal_curvature_countermodel (V : ℝ) (hV : 0 < V) :
    let f : Fin 3 → ℝ := ![-1, 0, 1]
    let w : Fin 3 → ℂ := ![Complex.I, 1 - 2 * Complex.I, Complex.I]
    let c : ℂ := ∑ j : Fin 3, w j
    let m₁ : ℂ := c⁻¹ * ∑ j : Fin 3, (f j : ℂ) * w j
    let m₂ : ℂ := c⁻¹ * ∑ j : Fin 3, (f j : ℂ) ^ 2 * w j
    let G : ℝ → ℂ := fun t =>
      c⁻¹ * ∑ j : Fin 3, Complex.exp (Complex.I * (t : ℂ) * (f j : ℂ)) * w j
    let E : ℝ → ℂ := fun t => -(Complex.log (G t) / (V : ℂ))
    c = 1 ∧
    m₁ = 0 ∧
    m₂ = 2 * Complex.I ∧
    (∀ t : ℝ, (G t).re = 1 ∧ G t ∈ Complex.slitPlane) ∧
    HasDerivAt E 0 0 ∧
    HasDerivAt (deriv E) ((2 * Complex.I) / (V : ℂ)) 0 ∧
    iteratedDeriv 2 E 0 = (2 * Complex.I) / (V : ℂ) ∧
    (iteratedDeriv 2 E 0).im ≠ 0 := by
  intro f w c m₁ m₂ G E
  have hc : c = 1 := by
    simp [c, w, Fin.sum_univ_three]
    ring
  have hm1 : m₁ = 0 := by
    simp [m₁, hc, f, w, Fin.sum_univ_three]
  have hm2 : m₂ = 2 * Complex.I := by
    simp [m₂, hc, f, w, Fin.sum_univ_three]
    ring
  have hG_eq : ∀ t : ℝ, G t = 1 + 2 * Complex.I * ((Real.cos t - 1 : ℝ) : ℂ) := by
    intro t
    simp only [G, hc, inv_one, one_mul, Fin.sum_univ_three, f, w,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have ha : Complex.I * (t : ℂ) * (-1 : ℂ) = -(t : ℂ) * Complex.I := by ring
    have hb : Complex.I * (t : ℂ) * (1 : ℂ) = (t : ℂ) * Complex.I := by ring
    have h0 : Complex.I * (t : ℂ) * (0 : ℂ) = 0 := by ring
    push_cast
    rw [ha, hb, h0, Complex.exp_zero, Complex.cos]
    ring
  have hG_slit : ∀ t : ℝ, (G t).re = 1 ∧ G t ∈ Complex.slitPlane := by
    intro t
    rw [hG_eq t]
    have hre : (1 + 2 * Complex.I * ((Real.cos t - 1 : ℝ) : ℂ)).re = 1 := by
      simp
    exact ⟨hre, Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))⟩
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (-2 * Complex.I * (Real.sin t : ℂ)) t := by
    intro t
    have hfn : G = fun s : ℝ => 1 + 2 * Complex.I * ((Real.cos s - 1 : ℝ) : ℂ) := funext hG_eq
    rw [hfn]
    have hr : HasDerivAt (fun s : ℝ => Real.cos s - 1) (-Real.sin t) t :=
      (Real.hasDerivAt_cos t).sub_const 1
    have hc' := ((hr.ofReal_comp).const_mul (2 * Complex.I)).const_add (1 : ℂ)
    refine hc'.congr_deriv ?_
    push_cast
    ring
  have hE_deriv : ∀ t : ℝ,
      HasDerivAt E (-((-2 * Complex.I * (Real.sin t : ℂ)) / G t / (V : ℂ))) t := by
    intro t
    exact (((hG_deriv t).clog_real (hG_slit t).2).div_const (V : ℂ)).neg
  have hE0 : HasDerivAt E 0 0 := by
    have h := hE_deriv 0
    simpa [Real.sin_zero] using h
  have hE'_eq : deriv E = fun t : ℝ => -((-2 * Complex.I * (Real.sin t : ℂ)) / G t / (V : ℂ)) := by
    funext t
    exact (hE_deriv t).deriv
  have hE2 : HasDerivAt (deriv E) ((2 * Complex.I) / (V : ℂ)) 0 := by
    rw [hE'_eq]
    have hnum : HasDerivAt (fun t : ℝ => -2 * Complex.I * (Real.sin t : ℂ)) (-2 * Complex.I) 0 := by
      have hr : HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos 0) 0 := Real.hasDerivAt_sin 0
      simpa [Real.cos_zero] using (hr.ofReal_comp).const_mul (-2 * Complex.I)
    have hG0 : G 0 = 1 := by
      rw [hG_eq 0, Real.cos_zero]
      simp
    have hq := hnum.div (hG_deriv 0) (by rw [hG0]; exact one_ne_zero)
    have hscaled := (hq.div_const (V : ℂ)).neg
    refine hscaled.congr_deriv ?_
    rw [hG0, Real.sin_zero]
    simp
    ring
  have hiter : iteratedDeriv 2 E 0 = (2 * Complex.I) / (V : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hE2.deriv
  have him_ne : (iteratedDeriv 2 E 0).im ≠ 0 := by
    rw [hiter]
    have him : ((2 * Complex.I) / (V : ℂ)).im = 2 / V := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
      simp
    rw [him]
    exact (div_pos (by norm_num) hV).ne'
  exact ⟨hc, hm1, hm2, hG_slit, hE0, hE2, hiter, him_ne⟩

/-! ## 5. Upstream provenance verification -/

def curvatureProvenance : LeanProvenance where
  localDecl := ``hasDerivAt_deriv_vacuumEnergyDensity_zero
  sources := [
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Insertion },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Fields },
    { moduleName := `YM.QCD.Grass.Berezin, declaration := ``YM.QCD.Grass.ber },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.raw },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average_one },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate_complex },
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
  for source in curvatureProvenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_12
