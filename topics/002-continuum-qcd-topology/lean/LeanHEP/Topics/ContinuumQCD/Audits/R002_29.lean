/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_13
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_21
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_29
import LeanHEP.Topics.ContinuumQCD.Audits.R002_13

/-!
# Concrete invariant-vs-odd observable witness for `T002-29`

At side two, unit coupling, seam `0`, and six pairwise distinct positive bare
masses `1, 2, 3, 4, 5, 6`, the reflection-antisymmetrized charge `Q` obtained by
antisymmetrizing `R002_11.linkEntryCharge` via `T002_13.pullCharge` (matching the
local odd charge in `R002_13.reflected_affine_witness`) is continuous, bounded
measurable, and pointwise odd under `pull (Signed.mirror 0) 0` (shown in the proof
to evaluate to `−2` on `R002_13.sliceConfiguration` via `R002_13.reflected_link_values`).
For the even observable `O_even(U) = Q(U)^2`, `T002_29.first_response_zero_of_odd_invariant`
yields zero first derivative at zero tilt while `T002_29.response_derivatives_zero` gives
the exact second derivative `-connectedOQQ` at zero tilt (simplified using `q₁ = 0`).
For the odd observable `O_odd(U) = Q(U)`, the mixed first moment `rawMoment R Q O_odd 1`
is nonzero with strictly positive real part (and shown real in the proof), so
`T002_29.first_response_zero_iff_of_odd` and `T002_29.response_derivatives_zero` yield a
strictly nonzero first derivative at zero tilt with positive imaginary part, showing that
the invariance hypothesis `hinv` cannot be dropped in general.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_29

open Filter MeasureTheory
open YM (Axis Signed)
open YM.Lattice (Site pull)
open YM.QCD (Flavor su)
open YM.QCD.Lat (Grid)
open YM.Wilson (prior)
open YM.Massive (Regulator)
open Extensions.T002_13 (pullCharge mirror_antisymmetrized_charge_firstMoment_zero)
open Extensions.T002_16 (IsBoundedMeasurable continuous_isBoundedMeasurable)
open Extensions.T002_21 (gaugeRate_pos_of_pos partition_re_pos_of_nonneg
  integral_pos_of_continuous_nonneg_of_pos_at)
open Extensions.T002_29

/-- Concrete six-flavor regulator on side `2` with coupling `β = 1`, seam `0`,
and pairwise distinct positive bare masses `1, 2, 3, 4, 5, 6`. -/
def distinctPositiveRegulator : Regulator 2 6 :=
  ⟨1, 0, fun i => (i.val : ℝ) + 1⟩

lemma distinctPositiveRegulator_masses_pos (i : Flavor 6) :
    0 < distinctPositiveRegulator.m i := by
  change 0 < (i.val : ℝ) + 1
  positivity

/-- Continuous odd charge on `Grid 2` obtained by antisymmetrizing `R002_11.linkEntryCharge`
under reflection along axis `0`. -/
noncomputable def oddChargeCont : C(Grid 2, ℝ) :=
  R002_11.linkEntryCharge - pullCharge (Signed.mirror 0) 0 R002_11.linkEntryCharge

/-- Non-vacuity and non-redundancy witness for `T002_29`: for the concrete regulator
`distinctPositiveRegulator` (with `R.Z ≠ 0` and `0 < R.Z.re`) and odd charge
`oddChargeCont`, at zero tilt (`t = 0`) the invariant observable `U ↦ ((Q U)^2 : ℂ)`
has vanishing first derivative and second derivative
`-(rawMoment R Q O_even 2 - rawMoment R Q O_even 0 * rawMoment R Q (fun _ => 1) 2)`
(equal to `-connectedOQQ R Q O_even` since `rawMoment R Q (fun _ => 1) 1 = 0`),
whereas the odd observable `U ↦ (Q U : ℂ)` has nonzero mixed first moment with
strictly positive real part and strictly nonzero first derivative at `t = 0` with
strictly positive imaginary part. -/
theorem odd_charge_invariant_vs_odd_observable_witness :
    let R := distinctPositiveRegulator
    let s := Signed.mirror 0
    let Q : Grid 2 → ℝ := fun U => oddChargeCont U
    let O_even : Grid 2 → ℂ := fun U => ((Q U) ^ 2 : ℂ)
    let O_odd : Grid 2 → ℂ := fun U => (Q U : ℂ)
    R.Z ≠ 0 ∧ 0 < R.Z.re ∧
    IsBoundedMeasurable Q ∧
    (∀ U : Grid 2, Q (pull s 0 U) = -Q U) ∧
    IsBoundedObservable O_even ∧
    (∀ U : Grid 2, O_even (pull s 0 U) = O_even U) ∧
    deriv (tiltedExpectation R Q O_even) 0 = 0 ∧
    HasDerivAt (deriv (tiltedExpectation R Q O_even))
      (-(rawMoment R Q O_even 2 - rawMoment R Q O_even 0 * rawMoment R Q (fun _ => 1) 2)) 0 ∧
    IsBoundedObservable O_odd ∧
    0 < (rawMoment R Q O_odd 1).re ∧
    rawMoment R Q O_odd 1 ≠ 0 ∧
    deriv (tiltedExpectation R Q O_odd) 0 ≠ 0 ∧
    0 < (deriv (tiltedExpectation R Q O_odd) 0).im := by
  intro R s Q O_even O_odd
  have hmp : ∀ i : Flavor 6, 0 < R.m i := distinctPositiveRegulator_masses_pos
  have hZall := partition_re_pos_of_nonneg R (fun i => (hmp i).le)
  have hZpos : 0 < R.Z.re := hZall.1
  have hZne : R.Z ≠ 0 := hZall.2.1
  have hQbm : IsBoundedMeasurable Q := continuous_isBoundedMeasurable oddChargeCont
  obtain ⟨hQmeas, B, hB⟩ := hQbm
  have hodd : ∀ U : Grid 2, Q (pull s 0 U) = -Q U :=
    (mirror_antisymmetrized_charge_firstMoment_zero R (0 : Axis) R002_11.linkEntryCharge).1
  have hodd_ae : ∀ᵐ U ∂prior su 2, R.gaugeRate U ≠ 0 → Q (pull s 0 U) = -Q U :=
    Eventually.of_forall fun U _ => hodd U
  have hOeven_bm : IsBoundedObservable O_even := by
    refine ⟨(Complex.continuous_ofReal.measurable.comp hQmeas).pow_const 2, B ^ 2, fun U => ?_⟩
    change ‖((Q U : ℂ) ^ 2)‖ ≤ B ^ 2
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB U) 2
  have hOeven_inv : ∀ U : Grid 2, O_even (pull s 0 U) = O_even U := fun U => by
    dsimp only [O_even]
    rw [hodd U]
    push_cast
    ring
  have hOeven_inv_ae : ∀ᵐ U ∂prior su 2, R.gaugeRate U ≠ 0 → O_even (pull s 0 U) = O_even U :=
    Eventually.of_forall fun U _ => hOeven_inv U
  have hOeven_d1 : deriv (tiltedExpectation R Q O_even) 0 = 0 :=
    first_response_zero_of_odd_invariant R Q O_even ⟨hQmeas, B, hB⟩ hOeven_bm hZne s 0
      hodd_ae hOeven_inv_ae
  have hOeven_d2 : HasDerivAt (deriv (tiltedExpectation R Q O_even))
      (-(rawMoment R Q O_even 2 - rawMoment R Q O_even 0 * rawMoment R Q (fun _ => 1) 2)) 0 := by
    have h2 := (response_derivatives_zero R Q O_even ⟨hQmeas, B, hB⟩ hOeven_bm hZne).2
    have hq1 : rawMoment R Q (fun _ => 1) 1 = 0 :=
      rawMoment_unit_one_eq_zero_of_odd R Q hQmeas s 0 hodd_ae
    simpa [connectedOQQ, hq1] using h2
  have hOodd_bm : IsBoundedObservable O_odd := by
    refine ⟨Complex.continuous_ofReal.measurable.comp hQmeas, B, fun U => ?_⟩
    change ‖(Q U : ℂ)‖ ≤ B
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hB U
  have hQ_slice : Q R002_13.sliceConfiguration = -2 := by
    change oddChargeCont R002_13.sliceConfiguration = -2
    simp only [oddChargeCont, ContinuousMap.sub_apply, Extensions.T002_13.pullCharge_apply]
    rw [R002_13.reflected_link_values.1, R002_13.reflected_link_values.2]
    norm_num
  have hcont_q2 : Continuous (fun U : Grid 2 => (Q U) ^ 2 * R.gaugeRate U) :=
    (oddChargeCont.continuous.pow 2).mul R.continuous_gaugeRate
  have hint_pos : 0 < ∫ U : Grid 2, (Q U) ^ 2 * R.gaugeRate U ∂prior su 2 := by
    have hnn : ∀ U : Grid 2, 0 ≤ (Q U) ^ 2 * R.gaugeRate U := fun U =>
      mul_nonneg (sq_nonneg _) (gaugeRate_pos_of_pos R hmp U).le
    have hpos_at : 0 < (Q R002_13.sliceConfiguration) ^ 2 * R.gaugeRate R002_13.sliceConfiguration := by
      rw [hQ_slice]
      exact mul_pos (by norm_num) (gaugeRate_pos_of_pos R hmp R002_13.sliceConfiguration)
    exact integral_pos_of_continuous_nonneg_of_pos_at hcont_q2 hnn hpos_at
  have hraw_eq : rawMoment R Q O_odd 1 =
      (((∫ U : Grid 2, (Q U) ^ 2 * R.gaugeRate U ∂prior su 2) / R.Z.re : ℝ) : ℂ) := by
    unfold rawMoment
    have hfun : (fun U : Grid 2 => ((Q U : ℂ) ^ 1 * (R.gaugeRate U : ℂ)) * O_odd U) =
        fun U : Grid 2 => Complex.ofRealCLM ((Q U) ^ 2 * R.gaugeRate U) := by
      funext U
      dsimp only [O_odd, Complex.ofRealCLM_apply]
      push_cast
      ring
    have hint_real : Integrable (fun U : Grid 2 => (Q U) ^ 2 * R.gaugeRate U) (prior su 2) :=
      hcont_q2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hfun, Complex.ofRealCLM.integral_comp_comm hint_real, Complex.ofRealCLM_apply, R.Z_real]
    push_cast
    simp only [Complex.ofReal_re]
  have hraw_re_pos : 0 < (rawMoment R Q O_odd 1).re := by
    rw [hraw_eq, Complex.ofReal_re]
    exact div_pos hint_pos hZpos
  have hraw_ne : rawMoment R Q O_odd 1 ≠ 0 := fun h =>
    hraw_re_pos.ne' (by rw [h, Complex.zero_re])
  have hOodd_d1_ne : deriv (tiltedExpectation R Q O_odd) 0 ≠ 0 := by
    intro h0
    exact hraw_ne ((first_response_zero_iff_of_odd R Q O_odd ⟨hQmeas, B, hB⟩ hOodd_bm hZne s 0
      hodd_ae).mp h0)
  have hOodd_d1_im_pos : 0 < (deriv (tiltedExpectation R Q O_odd) 0).im := by
    have hd1 := (response_derivatives_zero R Q O_odd ⟨hQmeas, B, hB⟩ hOodd_bm hZne).1.deriv
    have hq1 : rawMoment R Q (fun _ => 1) 1 = 0 :=
      rawMoment_unit_one_eq_zero_of_odd R Q hQmeas s 0 hodd_ae
    rw [hd1, connectedOQ, hq1, mul_zero, sub_zero, hraw_eq]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    exact div_pos hint_pos hZpos
  exact ⟨hZne, hZpos, ⟨hQmeas, B, hB⟩, hodd, hOeven_bm, hOeven_inv, hOeven_d1, hOeven_d2,
    hOodd_bm, hraw_re_pos, hraw_ne, hOodd_d1_ne, hOodd_d1_im_pos⟩

def reviewSources : LeanProvenance where
  localDecl := ``odd_charge_invariant_vs_odd_observable_witness
  sources := [
    { moduleName := `YM.Space.Index, declaration := ``YM.Signed.mirror },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.pull },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z_real }
  ]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_29
