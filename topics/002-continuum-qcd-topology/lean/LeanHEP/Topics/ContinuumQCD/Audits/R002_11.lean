/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_11

/-!
# R002-11: Certification witness for T002-11 (linear response to the complex charge tilt)

Audits `LeanHEP.Topics.ContinuumQCD.Extensions.T002_11` (`T002_11.lean`):
1. `nonzero_linear_response_regulator_witness`: constructs a concrete zero-flavor regulator
   `R := freeZeroFlavorRegulator : Regulator 2 0` and the continuous real charge
   `Q := linkEntryCharge : C(Grid 2, ℝ)` (`U ↦ (su.mat (U ((0 : Site 2), (0 : Axis))) 0 0).re`),
   and proves `R.Z = 1`, `R.Z ≠ 0`, and that there exists `v : ℝ` with `0 < v`,
   `Complex.I * (v : ℂ) ≠ 0`, and
   `HasDerivAt (fun t : ℝ => tiltedFunctional R Q t (chargeInsertion Q)) (Complex.I * (v : ℂ)) 0`
   (using `T002_11.hasDerivAt_tiltedFunctional_zero`, with `v` constructed in the proof as the
   variance of `Q` under `prior su 2` and shown strictly positive via `Q (fun _ => 1) = 1`,
   `Q (fun _ => suDiagNeg) = -1`, and full open support of `prior su 2`).
2. `zero_response_unit_and_const_charge`: for every `R : Regulator n F` with `hZ : R.Z ≠ 0`,
   verifies via `T002_11.hasDerivAt_tiltedFunctional_zero` that the linear response at `t = 0`
   vanishes both for the unit insertion `x = 1` (any `Q : C(Grid n, ℝ)`) and for any constant
   charge `Q = ContinuousMap.const _ c` (any `x : Insertion n F`).
3. `bool_phase_integral_and_pole_at_pi_div_two`: on `Bool` with symmetric probability measure
   `μ = (1/2) δ_false + (1/2) δ_true`, `Q b = if b then 1 else -1`, and `h b = if b then 1 else 0`,
   directly exercises `T002_11.hasDerivAt_phase_integral` to obtain derivative `Complex.I / 2`
   at `t = 0`, shows the normalized ratio `F_ratio t := (∫ exp(i t Q) ∂μ)⁻¹ * (∫ exp(i t Q) * h ∂μ)`
   has derivative `Complex.I / 2` at `t = 0`, and proves that at `t = Real.pi / 2` the
   denominator vanishes (`F_ratio (Real.pi / 2) = 0` under total inverse `0⁻¹ = 0`) and
   `¬ DifferentiableAt ℝ F_ratio (Real.pi / 2)` (confirming why `T002_11` is local at `t = 0`).

- **Reviewed Task:** `T002-11`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_11

open Filter MeasureTheory Set Topology
open YM (Axis)
open YM.Lattice (Side Site)
open YM.Massive (Regulator)
open YM.QCD (su)
open YM.QCD.Lat (Grid Insertion Fields)
open YM.Wilson (prior bare)
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_02
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_11
open scoped ENNReal

/-- Concrete diagonal element `diag(-1, -1, 1)` in `YM.QCD.su.El` (`SU(3)`). -/
noncomputable def suDiagNeg : su.El := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![-1, -1, 1]
  have hU : M ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  have hdet : M.det = 1 := by
    simp [M, Matrix.det_diagonal, Fin.prod_univ_three]
  exact ⟨⟨M, hU⟩, hdet⟩

/-- Concrete zero-flavor finite regulator on `Grid 2` with `β = 0` and `t = 0`
(so `R.gaugeRate ≡ 1` and `R.Z = 1`). -/
def freeZeroFlavorRegulator : Regulator 2 0 where
  β := 0
  t := 0
  m := Fin.elim0

/-- Concrete non-constant continuous real charge on `Grid 2`: real part of the `(0, 0)`
matrix entry of the `SU(3)` link at edge `(0, 0)`. -/
noncomputable def linkEntryCharge : C(Grid 2, ℝ) :=
  ⟨fun U => (su.mat (U ((0 : Site 2), (0 : Axis))) 0 0).re, by
    have h1 : Continuous (fun U : Grid 2 => U ((0 : Site 2), (0 : Axis))) :=
      continuous_apply _
    have h2 : Continuous (fun g : su.El => su.mat g) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h3 : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M 0 0).re) :=
      Complex.continuous_re.comp ((continuous_apply 0).comp (continuous_apply 0))
    exact h3.comp (h2.comp h1)⟩

/-- Non-vacuity and strictly nonzero linear-response witness on an actual
`YM.Massive.Regulator`: for `R := freeZeroFlavorRegulator : Regulator 2 0` and
`Q := linkEntryCharge : C(Grid 2, ℝ)`, proves `R.Z = 1`, `R.Z ≠ 0`, and the existence of
`v : ℝ` with `0 < v`, `Complex.I * (v : ℂ) ≠ 0`, and
`HasDerivAt (fun t : ℝ => tiltedFunctional R Q t (chargeInsertion Q)) (Complex.I * (v : ℂ)) 0`
(via `T002_11.hasDerivAt_tiltedFunctional_zero`; in the proof, `v` is the variance of `Q`
under `prior su 2`). -/
theorem nonzero_linear_response_regulator_witness :
    let R : Regulator 2 0 := freeZeroFlavorRegulator
    let Q : C(Grid 2, ℝ) := linkEntryCharge
    R.Z = 1 ∧
    R.Z ≠ 0 ∧
    ∃ v : ℝ, 0 < v ∧ Complex.I * (v : ℂ) ≠ 0 ∧
      HasDerivAt (fun t : ℝ => tiltedFunctional R Q t (chargeInsertion Q))
        (Complex.I * (v : ℂ)) 0 := by
  intro R Q
  have hgr : ∀ U : Grid 2, R.gaugeRate U = 1 := by
    intro U
    simp [R, freeZeroFlavorRegulator, Regulator.gaugeRate, bare, YM.QCD.Flavor]
  have hZ1 : R.Z = 1 := by
    rw [R.partition]
    simp only [hgr, integral_const, probReal_univ, one_smul, Complex.ofReal_one]
  have hZne : R.Z ≠ 0 := by
    rw [hZ1]
    exact one_ne_zero
  have hsd1 : ∀ U : Grid 2, scalarDensity R (1 : Insertion 2 0) U = 1 := by
    intro U
    change YM.QCD.Grass.ber _ ((R.density * 1) U) = 1
    rw [mul_one, ← R.gaugeRate_complex, hgr U, Complex.ofReal_one]
  have havg_charge : ∀ f : C(Grid 2, ℝ),
      R.average (chargeInsertion (F := 0) f) = ((∫ U : Grid 2, f U ∂prior su 2 : ℝ) : ℂ) := by
    intro f
    rw [average_apply, hZ1, inv_one, one_mul]
    have hmul : chargeInsertion (F := 0) f = chargeInsertion (F := 0) f * 1 := (mul_one _).symm
    rw [hmul, raw_charge_mul_eq_integral]
    simp only [hsd1, mul_one, integral_complex_ofReal]
  have hsq_eq :
      chargeInsertion (F := 0) Q * chargeInsertion (F := 0) Q =
        chargeInsertion (F := 0) (Q * Q) := by
    ext U
    simp only [ContinuousMap.mul_apply, chargeInsertion, ContinuousMap.coe_mk,
      smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, Complex.ofReal_mul]
  let m : ℝ := ∫ U : Grid 2, Q U ∂prior su 2
  let v : ℝ := ∫ U : Grid 2, (Q U - m) ^ 2 ∂prior su 2
  have hintQ : Integrable (fun U : Grid 2 => Q U) (prior su 2) :=
    Q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hintQ2 : Integrable (fun U : Grid 2 => Q U * Q U) (prior su 2) :=
    (Q.continuous.mul Q.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvar_eq :
      (∫ U : Grid 2, Q U * Q U ∂prior su 2) - m * m = v := by
    have hexp :
        (fun U : Grid 2 => (Q U - m) ^ 2) =
          fun U => (Q U * Q U - 2 * m * Q U) + m * m := by
      funext U; ring
    have h1 : Integrable (fun U : Grid 2 => 2 * m * Q U) (prior su 2) :=
      hintQ.const_mul (2 * m)
    have h2 : Integrable (fun U : Grid 2 => Q U * Q U - 2 * m * Q U) (prior su 2) :=
      hintQ2.sub h1
    have h3 : Integrable (fun _ : Grid 2 => m * m) (prior su 2) :=
      integrable_const (m * m)
    change _ = ∫ U : Grid 2, (Q U - m) ^ 2 ∂prior su 2
    rw [hexp, integral_add h2 h3, integral_sub hintQ2 h1, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ U : Grid 2, Q U * Q U ∂prior su 2) - m * m =
      (∫ U : Grid 2, Q U * Q U ∂prior su 2) - 2 * m * m + m * m
    ring
  have hv_pos : 0 < v := by
    have hcont_g : Continuous (fun U : Grid 2 => (Q U - m) ^ 2) :=
      (Q.continuous.sub continuous_const).pow 2
    have hint_g : Integrable (fun U : Grid 2 => (Q U - m) ^ 2) (prior su 2) :=
      hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (integral_pos_iff_support_of_nonneg (fun U => sq_nonneg _) hint_g).mpr ?_
    have hopen : IsOpen (Function.support (fun U : Grid 2 => (Q U - m) ^ 2)) :=
      isOpen_ne_fun hcont_g continuous_const
    have hU1 : Q (fun _ => (1 : su.El)) = 1 := by
      change (su.mat (1 : su.El) 0 0).re = 1
      change ((1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0).re = 1
      simp
    have hUneg : Q (fun _ => suDiagNeg) = -1 := by
      change (su.mat suDiagNeg 0 0).re = -1
      simp [suDiagNeg, YM.Gauge.mat]
    have hne_empty : (Function.support (fun U : Grid 2 => (Q U - m) ^ 2)).Nonempty := by
      by_cases hm1 : m = 1
      · refine ⟨fun _ => suDiagNeg, ?_⟩
        simp only [Function.mem_support, hUneg, hm1]
        norm_num
      · refine ⟨fun _ => (1 : su.El), ?_⟩
        simp only [Function.mem_support, hU1]
        exact pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hm1))
    haveI : Measure.IsOpenPosMeasure (prior su 2) := by
      unfold prior
      infer_instance
    exact hopen.measure_pos (prior su 2) hne_empty
  have hcov :
      R.average (chargeInsertion (F := 0) Q * chargeInsertion (F := 0) Q) -
        R.average (chargeInsertion (F := 0) Q) * R.average (chargeInsertion (F := 0) Q) =
      (v : ℂ) := by
    rw [hsq_eq, havg_charge (Q * Q), havg_charge Q]
    change (((∫ U : Grid 2, Q U * Q U ∂prior su 2 : ℝ) : ℂ) -
      ((m : ℂ) * (m : ℂ))) = (v : ℂ)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, hvar_eq]
  have hderiv := hasDerivAt_tiltedFunctional_zero R Q (chargeInsertion (F := 0) Q) hZne
  rw [hcov] at hderiv
  refine ⟨hZ1, hZne, v, hv_pos,
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hv_pos.ne'), hderiv⟩

/-- Trivial-observable (`x = 1`) and constant-charge (`Q ≡ c`) zero-response checks under
`R.Z ≠ 0` via `T002_11.hasDerivAt_tiltedFunctional_zero`. -/
theorem zero_response_unit_and_const_charge {n : Side} {F : ℕ}
    (R : Regulator n F) (hZ : R.Z ≠ 0) :
    (∀ Q : C(Grid n, ℝ),
      HasDerivAt (fun t : ℝ => tiltedFunctional R Q t 1) 0 0) ∧
    (∀ (c : ℝ) (x : Insertion n F),
      HasDerivAt (fun t : ℝ => tiltedFunctional R (ContinuousMap.const _ c) t x) 0 0) := by
  refine ⟨?_, ?_⟩
  · intro Q
    have hd := hasDerivAt_tiltedFunctional_zero R Q (1 : Insertion n F) hZ
    simpa only [mul_one, R.average_one hZ, sub_self, mul_zero] using hd
  · intro c x
    have hconst : chargeInsertion (F := F) (ContinuousMap.const _ c) = (c : ℂ) • (1 : Insertion n F) := by
      ext U
      rfl
    have hd := hasDerivAt_tiltedFunctional_zero R (ContinuousMap.const _ c) x hZ
    rw [hconst, smul_mul_assoc, one_mul, map_smul, map_smul, R.average_one hZ,
      smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero] at hd
    exact hd

/-- Concrete `Bool` phase-integral check of `T002_11.hasDerivAt_phase_integral` and
off-origin pole obstruction at `t = Real.pi / 2`: with symmetric probability measure
`μ = (1/2) δ_false + (1/2) δ_true`, `Q b = if b then 1 else -1`, and `h b = if b then 1 else 0`,
the phase integral has derivative `Complex.I / 2` at `t = 0`, the normalized ratio `F_ratio`
has derivative `Complex.I / 2` at `t = 0`, yet at `t = Real.pi / 2` the denominator vanishes
(`F_ratio (Real.pi / 2) = 0` under total inverse `0⁻¹ = 0`) and
`¬ DifferentiableAt ℝ F_ratio (Real.pi / 2)`. -/
theorem bool_phase_integral_and_pole_at_pi_div_two :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let Q : C(Bool, ℝ) := ⟨fun b => if b then 1 else -1, continuous_of_discreteTopology⟩
    let h : C(Bool, ℂ) := ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩
    let num : ℝ → ℂ := fun t =>
      ∫ b : Bool, Complex.exp (Complex.I * (t : ℂ) * (Q b : ℂ)) * h b ∂μ
    let den : ℝ → ℂ := fun t =>
      ∫ b : Bool, Complex.exp (Complex.I * (t : ℂ) * (Q b : ℂ)) ∂μ
    let F_ratio : ℝ → ℂ := fun t => (den t)⁻¹ * num t
    IsProbabilityMeasure μ ∧
    HasDerivAt num (Complex.I / 2) 0 ∧
    HasDerivAt F_ratio (Complex.I / 2) 0 ∧
    den (Real.pi / 2) = 0 ∧
    F_ratio (Real.pi / 2) = 0 ∧
    ¬ DifferentiableAt ℝ F_ratio (Real.pi / 2) := by
  intro μ Q h num den F_ratio
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  haveI : IsProbabilityMeasure μ := hprob
  haveI : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  haveI : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have htoReal : ((1 / 2 : ℝ≥0∞).toReal : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  have hnum_eq : ∀ t : ℝ, num t = (2 : ℂ)⁻¹ * Complex.exp (Complex.I * (t : ℂ)) := by
    intro t
    have hcont : Continuous (fun b : Bool =>
        Complex.exp (Complex.I * (t : ℂ) * (Q b : ℂ)) * h b) :=
      continuous_of_discreteTopology
    have h1 := hcont.integrable_of_hasCompactSupport
      (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac false) (HasCompactSupport.of_compactSpace _)
    have h2 := hcont.integrable_of_hasCompactSupport
      (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac true) (HasCompactSupport.of_compactSpace _)
    change (∫ b : Bool, Complex.exp (Complex.I * (t : ℂ) * (Q b : ℂ)) * h b ∂μ) = _
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true from rfl,
      integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [Q, h, Complex.real_smul]
  have hden_eq : ∀ t : ℝ, den t = (Real.cos t : ℂ) := by
    intro t
    have hcont : Continuous (fun b : Bool =>
        Complex.exp (Complex.I * (t : ℂ) * (Q b : ℂ))) :=
      continuous_of_discreteTopology
    have h1 := hcont.integrable_of_hasCompactSupport
      (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac false) (HasCompactSupport.of_compactSpace _)
    have h2 := hcont.integrable_of_hasCompactSupport
      (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac true) (HasCompactSupport.of_compactSpace _)
    change (∫ b : Bool, Complex.exp (Complex.I * (t : ℂ) * (Q b : ℂ)) ∂μ) = _
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true from rfl,
      integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp only [Q, ContinuousMap.coe_mk, Bool.false_eq_true, ↓reduceIte,
      Complex.real_smul, htoReal, Complex.ofReal_neg, Complex.ofReal_one, mul_one]
    have ha : Complex.I * (t : ℂ) * (-1 : ℂ) = -(t : ℂ) * Complex.I := by ring
    have hb : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
    rw [ha, hb, Complex.ofReal_cos, Complex.cos]
    ring
  have hnum_deriv : HasDerivAt num (Complex.I / 2) 0 := by
    have hd := hasDerivAt_phase_integral μ Q h
    have hint_val : (∫ b : Bool, (Q b : ℂ) * h b ∂μ) = (2 : ℂ)⁻¹ := by
      have hcont : Continuous (fun b : Bool => (Q b : ℂ) * h b) :=
        continuous_of_discreteTopology
      have h1 := hcont.integrable_of_hasCompactSupport
        (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac false) (HasCompactSupport.of_compactSpace _)
      have h2 := hcont.integrable_of_hasCompactSupport
        (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac true) (HasCompactSupport.of_compactSpace _)
      rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true from rfl,
        integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp [Q, h, Complex.real_smul]
    rw [hint_val, ← div_eq_mul_inv] at hd
    exact hd
  have hden_deriv : HasDerivAt den 0 0 := by
    have h1 : den = fun t : ℝ => (Real.cos t : ℂ) := funext hden_eq
    rw [h1]
    simpa only [Real.sin_zero, neg_zero, Complex.ofReal_zero] using
      (Real.hasDerivAt_cos 0).ofReal_comp
  have hden0 : den 0 = 1 := by
    rw [hden_eq, Real.cos_zero, Complex.ofReal_one]
  have hratio_deriv : HasDerivAt F_ratio (Complex.I / 2) 0 := by
    have hq := hnum_deriv.fun_div hden_deriv (hden0.trans_ne one_ne_zero)
    have heq : F_ratio = fun t => num t / den t := by
      funext t
      exact (mul_comm (den t)⁻¹ (num t)).trans (div_eq_mul_inv _ _).symm
    rw [heq]
    refine hq.congr_deriv ?_
    rw [hden0]
    ring
  have hden_pi : den (Real.pi / 2) = 0 := by
    rw [hden_eq, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hF_pi : F_ratio (Real.pi / 2) = 0 := by
    dsimp only [F_ratio]
    rw [hden_pi, inv_zero, zero_mul]
  have hnot_diff : ¬ DifferentiableAt ℝ F_ratio (Real.pi / 2) := by
    intro hdiff
    have hcont : ContinuousAt F_ratio (Real.pi / 2) := hdiff.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    rcases hcont (1 / 2 : ℝ) (by norm_num) with ⟨δ, hδ, hball⟩
    let s : ℝ := Real.pi / 2 - min (δ / 2) (Real.pi / 4)
    have hstep_pos : 0 < min (δ / 2) (Real.pi / 4) := lt_min (half_pos hδ) (by positivity)
    have hstep_lt_δ : min (δ / 2) (Real.pi / 4) < δ :=
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hdist : dist s (Real.pi / 2) < δ := by
      rw [Real.dist_eq]
      have hsub : s - Real.pi / 2 = -min (δ / 2) (Real.pi / 4) := by ring
      rw [hsub, abs_neg, abs_of_pos hstep_pos]
      exact hstep_lt_δ
    have hs_mem : s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have hle : min (δ / 2) (Real.pi / 4) ≤ Real.pi / 4 := min_le_right _ _
      dsimp only [s]
      constructor <;> linarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo hs_mem
    have hcos_le : Real.cos s ≤ 1 := Real.cos_le_one s
    have hnorm_F : ‖F_ratio s‖ = (2 * Real.cos s)⁻¹ := by
      dsimp only [F_ratio]
      rw [hden_eq s, hnum_eq s, norm_mul, norm_inv, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hcos_pos]
      have hexp : ‖Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
        rw [mul_comm]
        exact Complex.norm_exp_ofReal_mul_I s
      have htwo : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
      rw [hexp, htwo, mul_one, mul_inv]
      ring
    have hge : (1 / 2 : ℝ) ≤ ‖F_ratio s‖ := by
      rw [hnorm_F, one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have hlt := hball hdist
    rw [hF_pi, dist_zero_right] at hlt
    linarith
  exact ⟨hprob, hnum_deriv, hratio_deriv, hden_pi, hF_pi, hnot_diff⟩

def reviewSources : LeanProvenance where
  localDecl := ``nonzero_linear_response_regulator_witness
  sources := [
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Site },
    { moduleName := `YM.Space.Index, declaration := ``YM.Axis },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.QCD.Matter, declaration := ``YM.QCD.Flavor },
    { moduleName := `YM.QCD.Grass.Berezin, declaration := ``YM.QCD.Grass.ber },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Insertion },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Fields },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate_complex },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average_one }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_11
