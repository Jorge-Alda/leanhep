/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_167

/-!
# Non-vacuity, boundary, and converse witnesses for T001-167

Independent blind adversarial review `R001-167` of `T001-167`,
Ai:2024cnp (`reply_to_recents.tex` L101, CLAIM-04; L159, CLAIM-05).

Verifies non-vacuity and sharpness of the discrete strip, rotor comparison, and
continuum unit-square theorems:
1. Concrete `2 × 3` lattice configuration with non-zero edge sums and fractional
   charge `1/4`, plus necessity of `0 < m` and half-openness of `(-mn/2, mn/2]`.
2. Rotor comparison distinguishing side-sum equality modulo `2π` (with real jump
   `2π`) from a `π` mismatch, plus failure at degenerate time `ti = tf = 0`
   (showing `ti ≠ tf` is necessary, so `ht : ti < tf` cannot be dropped unconditionally).
3. Concrete `C¹` continuum potential with non-integer charge `2/3` (not pure
   gauge on the boundary), concrete `k = 1` witness for `common_loop_increment`,
   and the converse equivalence `(boundaryTrace a b).PureGauge ↔ ∃ k : ℤ, charge a b = k`
   for every `ContDiff ℝ 1` pair `(a, b)`.

Signed by @Jorge-Alda | gemini-4-neon | high.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_167

noncomputable section

open Real MeasureTheory Set
open LeanHEP.Topics.StrongCP.Strip
open LeanHEP.Topics.StrongCP.RotorWinding

/-- Concrete horizontal links on a `2 × 3` strip: `π/2` on `j = 0`, `π/4` on `j = 3`, `0` elsewhere. -/
def sampleA (_ j : ℕ) : ℝ :=
  if j = 0 then π / 2 else if j = 3 then π / 4 else 0

/-- Concrete vertical links on a `2 × 3` strip: `π/6` on `i = 0`, `π/6` on `i = 2`, `0` elsewhere. -/
def sampleB (i _ : ℕ) : ℝ :=
  if i = 0 then π / 6 else if i = 2 then π / 6 else 0

theorem sample_charge_eq : charge 2 3 sampleA sampleB = 1 / 4 := by
  have hseam : Seam 2 3 sampleB := by
    intro j _
    simp [sampleB]
  rw [charge, flux_of_seam sampleA sampleB hseam]
  simp only [row, Finset.sum_range_succ, Finset.sum_range_zero, sampleA]
  norm_num
  field_simp [Real.pi_ne_zero]
  ring

/-- Fractional charge `1/4` witnesses that `sampleA, sampleB` is not `BoundaryPure` in `Real.Angle`. -/
theorem sample_not_circle_pure : ¬ BoundaryPure 2 3 (angles sampleA) (angles sampleB) := by
  rw [circle_pure_iff_integer, sample_charge_eq]
  rintro ⟨k, hk⟩
  have h1 : (4 : ℝ) * k = 1 := by linarith
  have h2 : (4 : ℤ) * k = 1 := by exact_mod_cast h1
  omega

/-- Degenerate width `m = 0` forces `charge 0 n a b = 0`, so `0 < m` is necessary for surjectivity. -/
theorem zero_width_charge_eq_zero (n : ℕ) (a b : ℕ → ℕ → ℝ) :
    charge 0 n a b = 0 := by
  simp [charge, flux]

theorem zero_width_not_surjective (n : ℕ) :
    ¬ ∃ a b : ℕ → ℕ → ℝ, charge 0 n a b = 1 := by
  rintro ⟨a, b, h⟩
  rw [zero_width_charge_eq_zero] at h
  norm_num at h

/-- On `2 × 3`, the upper endpoint `3 = mn/2` of the principal-argument range is attained,
while the lower endpoint `-3 = -mn/2` is strictly excluded. -/
theorem principal_upper_attained :
    ∃ b : ℕ → ℕ → Real.Angle, principalFlux 2 3 (fun _ _ => 0) b / (2 * π) = 3 := by
  apply principal_charge_attainable (m := 2) (n := 3) (by decide) (by decide) 3
  norm_num

theorem principal_lower_excluded (a b : ℕ → ℕ → Real.Angle) :
    principalFlux 2 3 a b / (2 * π) ≠ -3 := by
  have h := principal_charge_mem (m := 2) (n := 3) (by decide) (by decide) a b
  norm_num at h
  linarith [h.1]

/-- Side sums differing by `2π` (nonzero real difference, zero angle difference) still put the
lattice flux into the rotor's lifted displacement coset for `0 < 1`. -/
theorem rotor_mem_nonzero_real_side_diff :
    let b : ℕ → ℕ → ℝ := addRight 2 sampleB (2 * π)
    col 3 2 b - col 3 0 b = 2 * π ∧
    flux 2 3 sampleA b ∈ LiftedDisplacements 0 1 (row 2 3 sampleA) (row 2 0 sampleA) := by
  dsimp only
  have hdiff : col 3 2 (addRight 2 sampleB (2 * π)) - col 3 0 (addRight 2 sampleB (2 * π)) = 2 * π := by
    simp only [col, Finset.sum_range_succ, Finset.sum_range_zero, addRight, sampleB]
    norm_num
  refine ⟨hdiff, (flux_mem_rotor_iff (by norm_num : (0 : ℝ) < 1) 2 3 sampleA _).mpr ?_⟩
  rw [← sub_eq_zero, ← Real.Angle.coe_sub, hdiff, Real.Angle.coe_two_pi]

/-- A half-turn mismatch `π` between the two side sums keeps the lattice flux out of the rotor coset. -/
theorem rotor_not_mem_half_turn_side_diff :
    flux 2 3 sampleA (addRight 2 sampleB π) ∉
      LiftedDisplacements 0 1 (row 2 3 sampleA) (row 2 0 sampleA) := by
  rw [flux_mem_rotor_iff (by norm_num : (0 : ℝ) < 1) 2 3 sampleA _]
  have hdiff : col 3 2 (addRight 2 sampleB π) - col 3 0 (addRight 2 sampleB π) = π := by
    simp only [col, Finset.sum_range_succ, Finset.sum_range_zero, addRight, sampleB]
    norm_num
  intro h
  have hz : ((π : ℝ) : Real.Angle) = 0 := by
    rw [← hdiff, Real.Angle.coe_sub, h, sub_self]
  have htr : ((π : ℝ) : Real.Angle).toReal = π :=
    Real.Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩
  rw [hz, Real.Angle.toReal_zero] at htr
  exact Real.pi_ne_zero htr.symm

/-- At degenerate time `ti = tf = 0`, `LiftedDisplacements 0 0 0 0` excludes `2 * π`,
showing `ti ≠ tf` is necessary (so `ht : ti < tf` cannot be dropped unconditionally
in `flux_mem_rotor_iff`). -/
theorem rotor_degenerate_time_excludes_two_pi :
    (2 * π) ∉ LiftedDisplacements 0 0 0 0 := by
  rintro ⟨γ, -, -, -, h⟩
  simp only [sub_self] at h
  linarith [Real.pi_pos]

/-- Concrete `C¹` continuum potential on `ℝ²` with non-vanishing curvature and fractional charge `2/3`. -/
def sampleContA (p : ℝ × ℝ) : ℝ := (π / 2) * (1 - 2 * p.2) + p.1
def sampleContB (p : ℝ × ℝ) : ℝ := (π / 3) * p.1

theorem sampleContA_contDiff : ContDiff ℝ 1 sampleContA :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_snd))).add contDiff_fst

theorem sampleContB_contDiff : ContDiff ℝ 1 sampleContB :=
  contDiff_const.mul contDiff_fst

theorem sampleCont_charge_eq :
    Continuum.charge sampleContA sampleContB = 2 / 3 := by
  rw [Continuum.charge, Continuum.flux_eq_boundary sampleContA_contDiff sampleContB_contDiff]
  have hid : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => (x * x) / 2)
      (f' := fun x : ℝ => x) (a := 0) (b := 1)
      (fun x _ => by
        have hd : HasDerivAt (fun t : ℝ => (t * t) / 2) ((1 * x + x * 1) / 2) x :=
          ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2
        convert hd using 1
        ring)
      (continuous_id.intervalIntegrable 0 1)
    simpa using h
  have hr0 : Continuum.row sampleContA 0 = π / 2 + 1 / 2 := by
    unfold Continuum.row sampleContA
    have h1 : IntervalIntegrable (fun _ : ℝ => π / 2 * (1 - 2 * (0 : ℝ))) volume 0 1 :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, hid]
    simp
  have hr1 : Continuum.row sampleContA 1 = -(π / 2) + 1 / 2 := by
    unfold Continuum.row sampleContA
    have h1 : IntervalIntegrable (fun _ : ℝ => π / 2 * (1 - 2 * (1 : ℝ))) volume 0 1 :=
      intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, hid]
    simp
    ring
  have hs0 : Continuum.side sampleContB 0 = 0 := by
    simp [Continuum.side, sampleContB]
  have hs1 : Continuum.side sampleContB 1 = π / 3 := by
    simp [Continuum.side, sampleContB]
  rw [hr0, hr1, hs0, hs1]
  field_simp [Real.pi_ne_zero]
  ring

theorem sampleCont_not_pure_boundary :
    ¬ (Continuum.boundaryTrace sampleContA sampleContB).PureGauge := by
  intro h
  obtain ⟨k, hk⟩ := Continuum.charge_of_pure_boundary sampleContA_contDiff sampleContB_contDiff h
  rw [sampleCont_charge_eq] at hk
  have h1 : (3 : ℝ) * k = 2 := by linarith
  have h2 : (3 : ℤ) * k = 2 := by exact_mod_cast h1
  omega

/-- Concrete `k = 1` witness for `BoundaryLifts.common_loop_increment` with non-zero seam phase. -/
def loopLifts : Continuum.BoundaryLifts where
  bottom := Continuum.EdgeLift.linear (2 * π)
  top := (Continuum.EdgeLift.linear (2 * π)).withStart 1
  right := (Continuum.EdgeLift.linear 1).withStart (2 * π)
  left := Continuum.EdgeLift.linear 1

theorem loopLifts_witness :
    loopLifts.RealCompatible ∧
    loopLifts.slopes.PeriodicSides ∧
    Continuum.SamePhase (loopLifts.bottom.phase 1) (loopLifts.bottom.phase 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Continuum.SamePhase (loopLifts.right.phase t) (loopLifts.left.phase t)) ∧
    loopLifts.bottom.increment = 2 * π ∧
    loopLifts.top.increment = 2 * π := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [loopLifts, Continuum.BoundaryLifts.RealCompatible, Continuum.EdgeLift.linear,
      Continuum.EdgeLift.withStart]
    ring
  · intro t _
    simp [loopLifts, Continuum.BoundaryLifts.slopes, Continuum.EdgeLift.linear,
      Continuum.EdgeLift.withStart]
  · refine ⟨1, ?_⟩
    simp [loopLifts, Continuum.EdgeLift.linear]
  · intro t _
    refine ⟨1, ?_⟩
    simp [loopLifts, Continuum.EdgeLift.linear, Continuum.EdgeLift.withStart]
  · simp [loopLifts, Continuum.EdgeLift.increment, Continuum.EdgeLift.linear]
  · simp [loopLifts, Continuum.EdgeLift.increment, Continuum.EdgeLift.linear,
      Continuum.EdgeLift.withStart]

/-- Build an `EdgeLift` for any continuous function on `ℝ` via the indefinite integral from `0`. -/
def continuousEdgeLift (f : ℝ → ℝ) (hf : Continuous f) : Continuum.EdgeLift where
  phase x := ∫ u in (0 : ℝ)..x, f u
  slope := f
  hasDeriv x _ := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable 0 x) (hf.stronglyMeasurableAtFilter volume (nhds x)) hf.continuousAt
  integrable := hf.intervalIntegrable 0 1

/-- Converse check: for every `C¹` potential `(a, b)` on `ℝ²`, its boundary trace is
`PureGauge` if and only if its normalized charge is an integer. -/
theorem pure_boundary_iff_integer_of_contDiff {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) :
    (Continuum.boundaryTrace a b).PureGauge ↔ ∃ k : ℤ, Continuum.charge a b = k := by
  refine ⟨Continuum.charge_of_pure_boundary ha hb, fun hk => ?_⟩
  let g : Continuum.BoundaryLifts :=
    ⟨continuousEdgeLift (fun x => a (x, 0)) (ha.continuous.comp (continuous_id.prodMk continuous_const)),
     continuousEdgeLift (fun x => a (x, 1)) (ha.continuous.comp (continuous_id.prodMk continuous_const)),
     continuousEdgeLift (fun t => b (1, t)) (hb.continuous.comp (continuous_const.prodMk continuous_id)),
     continuousEdgeLift (fun t => b (0, t)) (hb.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hg : g.slopes = Continuum.boundaryTrace a b := rfl
  rw [← hg, g.pureGauge_iff_integer, hg, ← Continuum.flux_eq_circulation ha hb]
  exact hk

end

end LeanHEP.Topics.StrongCP.Audits.R001_167
