/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_21

/-!
# Signs at three configurations for a fixed mass assignment

At side one, choose the six masses in arithmetic progression from −5 to 25.
Only the first determinant can change sign. The factorisation on the explicit
one-parameter family then gives three configurations at which the weight has
different signs. Equal masses give a separate test of the injectivity hypothesis.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_21

open YM YM.Lattice YM.Wilson YM.QCD YM.QCD.Lat YM.Massive
open Extensions.T002_21

/-- The first mass is −5 and the remaining five masses are strictly positive. -/
def sixMasses (i : Flavor 6) : ℝ := 6 * (i.val : ℝ) - 5

/-- Three angles give all three signs at the same coupling, seam and masses. -/
theorem sixMasses_three_signs (β : ℝ) (t : Site 1) :
    let R : Regulator 1 6 := ⟨β, t, sixMasses⟩
    Function.Injective R.m ∧ 0 < R.gaugeRate (W_config 1 0) ∧
      R.gaugeRate (W_config 1 (Real.pi / 2)) < 0 ∧
      R.gaugeRate (W_config 1 (Real.arccos (-1 / 4))) = 0 := by
  intro R
  have htail (U : Grid 1) :
      0 < ∏ j : Fin 5, (bareD t U (sixMasses j.succ)).det.re := by
    refine Finset.prod_pos fun j _ => det_strict t U ?_
    have hj : 0 ≤ (j.val : ℝ) := by positivity
    simp only [sixMasses, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    linarith
  have hsplit (U : Grid 1) : R.gaugeRate U =
      bare β U * ((bareD t U (-5)).det.re *
        ∏ j : Fin 5, (bareD t U (sixMasses j.succ)).det.re) := by
    dsimp only [R, Regulator.gaugeRate]
    rw [Fin.prod_univ_succ]
    simp [sixMasses]
  have hflat : 0 < (bareD t (W_config 1 0) (-5)).det.re := by
    rw [det_bareD_side_one_W_poly]
    norm_num
  have hroot : (bareD t (W_config 1 (Real.arccos (-1 / 4))) (-5)).det.re = 0 := by
    rw [det_bareD_side_one_W_poly]
    simp only [Complex.ofReal_re, Real.cos_arccos (show (-1 : ℝ) ≤ -1 / 4 by norm_num)
      (show (-1 : ℝ) / 4 ≤ 1 by norm_num)]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    change 6 * (i.val : ℝ) - 5 = 6 * (j.val : ℝ) - 5 at hij
    apply Fin.ext
    have h : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact_mod_cast h
  · rw [hsplit]
    exact mul_pos (bare_pos β _) (mul_pos hflat (htail _))
  · rw [hsplit]
    exact mul_neg_of_pos_of_neg (bare_pos β _)
      (mul_neg_of_neg_of_pos (det_bareD_side_one_witness_neg_five t).2 (htail _))
  · rw [hsplit, hroot, zero_mul, mul_zero]

/-- With all six masses equal to −5, a mass in the open interval (−8,0)
coexists with a nonnegative gauge weight at every configuration. -/
theorem repeated_mass_nonnegative (n : Side) (t : Site n) (β : ℝ) :
    let R : Regulator n 6 := ⟨β, t, fun _ => -5⟩
    (∃ i, -8 < R.m i ∧ R.m i < 0) ∧ ∀ U, 0 ≤ R.gaugeRate U := by
  intro R
  refine ⟨⟨0, by norm_num [R], by norm_num [R]⟩, ?_⟩
  intro U
  change 0 ≤ bare β U * ∏ _i : Fin 6, (bareD t U (-5)).det.re
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_nonneg (bare_pos β U).le (Even.pow_nonneg (by decide : Even 6) _)

def reviewSources : LeanProvenance where
  localDecl := ``sixMasses_three_signs
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.det_strict },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare_pos }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_21
