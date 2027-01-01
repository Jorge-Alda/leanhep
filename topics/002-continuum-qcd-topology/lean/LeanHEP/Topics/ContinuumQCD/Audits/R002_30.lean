/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_21
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_30

/-!
# Concrete positive, boundary, and below-`−8` six-flavor witnesses for `T002-30`

For every finite lattice side `n`, gauge coupling `β`, and antiperiodic seam `t`:
1. The pairwise distinct positive masses `1, 2, 3, 4, 5, 6` instantiate
   `T002_30.six_flavor_positive_mass` (and satisfy the strictly positive branch of
   `T002_30.gaugeRate_pos_everywhere_iff_mass_pos`) without flavor pairing, giving
   strictly positive determinants, gauge weight, and partition function.
2. The pairwise distinct nonnegative boundary masses `0, 1, 2, 3, 4, 5` instantiate
   `T002_30.zero_mass_boundary` (gauge weight nonnegative everywhere, zero at
   `zeroModeConfig t`, and `0 < R_bdry.Z.re`), while `T002_21.gaugeRate_one_pos_of_nonneg`
   and `T002_21.partition_re_pos_of_nonneg` further give `0 < R_bdry.gaugeRate 1` and
   `(0 : ℂ) < R_bdry.Z`; the witness also records that `a = −1` and `a = 0` falsify the
   uniform-positivity left-hand sides of `open_mass_threshold_iff` and
   `closed_mass_threshold_iff`, respectively.
3. The pairwise distinct negative masses `−9, −10, −11, −12, −13, −14` (all `< −8`)
   also yield a strictly positive gauge weight everywhere and strictly positive partition
   function, confirming that the nonnegative-mass hypothesis `∀ i, 0 ≤ R.m i` in
   `T002_30.gaugeRate_pos_everywhere_iff_mass_pos` cannot be dropped from the forward
   implication (without a lower-bound restriction excluding masses `< −8`).
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_30

open YM YM.Lattice YM.Wilson YM.QCD YM.QCD.Lat YM.Massive
open scoped ComplexOrder
open Extensions.T002_21
open Extensions.T002_30

/-- Six pairwise distinct strictly positive bare masses `1, 2, 3, 4, 5, 6`. -/
def distinctPositiveMasses (i : Flavor 6) : ℝ := (i.val : ℝ) + 1

/-- Six pairwise distinct nonnegative boundary bare masses `0, 1, 2, 3, 4, 5`. -/
def distinctBoundaryMasses (i : Flavor 6) : ℝ := (i.val : ℝ)

/-- Six pairwise distinct bare masses below `−8`: `−9, −10, −11, −12, −13, −14`. -/
def distinctBelowNegEightMasses (i : Flavor 6) : ℝ := -9 - (i.val : ℝ)

/-- Concrete non-vacuity and threshold boundary witness for `T002_30` on every lattice
side `n : Side`, coupling `β : ℝ`, and seam `t : Site n`. -/
theorem positive_and_boundary_six_flavor_witness (n : Side) (β : ℝ) (t : Site n) :
    let R_pos : Regulator n 6 := ⟨β, t, distinctPositiveMasses⟩
    let R_bdry : Regulator n 6 := ⟨β, t, distinctBoundaryMasses⟩
    Function.Injective R_pos.m ∧
    (∀ (U : Grid n) (i : Flavor 6), (0 : ℂ) < (bareD t U (R_pos.m i)).det) ∧
    (∀ U : Grid n, 0 < R_pos.gaugeRate U) ∧
    (0 : ℂ) < R_pos.Z ∧
    Function.Injective R_bdry.m ∧
    (∀ U : Grid n, 0 ≤ R_bdry.gaugeRate U) ∧
    0 < R_bdry.gaugeRate 1 ∧
    R_bdry.gaugeRate (zeroModeConfig t) = 0 ∧
    0 < R_bdry.Z.re ∧
    (0 : ℂ) < R_bdry.Z ∧
    ¬ (∀ m : ℝ, (-1 : ℝ) < m → ∀ U : Grid n, (0 : ℂ) < (bareD t U m).det) ∧
    ¬ (∀ m : ℝ, (0 : ℝ) ≤ m → ∀ U : Grid n, (0 : ℂ) < (bareD t U m).det) := by
  intro R_pos R_bdry
  have hpos_inj : Function.Injective R_pos.m := by
    intro i j hij
    change (i.val : ℝ) + 1 = (j.val : ℝ) + 1 at hij
    apply Fin.ext
    have h : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact_mod_cast h
  have hpos_m : ∀ i : Flavor 6, 0 < R_pos.m i := fun i => by
    change 0 < (i.val : ℝ) + 1
    positivity
  have hpos_res := six_flavor_positive_mass R_pos hpos_m
  have hbdry_inj : Function.Injective R_bdry.m := by
    intro i j hij
    change (i.val : ℝ) = (j.val : ℝ) at hij
    apply Fin.ext
    exact_mod_cast hij
  have hbdry_m : ∀ i : Flavor 6, 0 ≤ R_bdry.m i := fun i => by
    change 0 ≤ (i.val : ℝ)
    positivity
  have hbdry_zero : ∃ i : Flavor 6, R_bdry.m i = 0 := ⟨0, by simp [R_bdry, distinctBoundaryMasses]⟩
  have hbdry_res := zero_mass_boundary R_bdry hbdry_m hbdry_zero
  have hbdry_one : 0 < R_bdry.gaugeRate 1 := gaugeRate_one_pos_of_nonneg R_bdry hbdry_m
  have hbdry_Z : (0 : ℂ) < R_bdry.Z := (partition_re_pos_of_nonneg R_bdry hbdry_m).2.2
  have hopen_fail : ¬ (∀ m : ℝ, (-1 : ℝ) < m → ∀ U : Grid n, (0 : ℂ) < (bareD t U m).det) := by
    rw [open_mass_threshold_iff t (-1)]
    norm_num
  have hclosed_fail : ¬ (∀ m : ℝ, (0 : ℝ) ≤ m → ∀ U : Grid n, (0 : ℂ) < (bareD t U m).det) := by
    rw [closed_mass_threshold_iff t 0]
    norm_num
  exact ⟨hpos_inj, hpos_res.1, hpos_res.2.1, hpos_res.2.2.2,
    hbdry_inj, hbdry_res.1, hbdry_one, hbdry_res.2.1, hbdry_res.2.2, hbdry_Z,
    hopen_fail, hclosed_fail⟩

/-- Non-redundancy of the nonnegative-mass precondition in `T002_30.gaugeRate_pos_everywhere_iff_mass_pos`:
six pairwise distinct negative masses below `−8` still produce a strictly positive gauge weight
everywhere and a strictly positive partition function, showing the `∀ i, 0 ≤ R.m i` hypothesis
cannot be dropped from the forward implication. -/
theorem below_neg_eight_gaugeRate_pos_witness (n : Side) (β : ℝ) (t : Site n) :
    let R_neg : Regulator n 6 := ⟨β, t, distinctBelowNegEightMasses⟩
    Function.Injective R_neg.m ∧
    (∀ i : Flavor 6, R_neg.m i < 0) ∧
    (∀ U : Grid n, 0 < R_neg.gaugeRate U) ∧
    (0 : ℂ) < R_neg.Z := by
  intro R_neg
  have hinj : Function.Injective R_neg.m := by
    intro i j hij
    change -9 - (i.val : ℝ) = -9 - (j.val : ℝ) at hij
    apply Fin.ext
    have h : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact_mod_cast h
  have hlt8 : ∀ i : Flavor 6, R_neg.m i < -8 := fun i => by
    change -9 - (i.val : ℝ) < -8
    have hi : 0 ≤ (i.val : ℝ) := by positivity
    linarith
  have hneg : ∀ i : Flavor 6, R_neg.m i < 0 := fun i => by linarith [hlt8 i]
  have hgr_pos : ∀ U : Grid n, 0 < R_neg.gaugeRate U := fun U =>
    mul_pos (bare_pos β U) (Finset.prod_pos fun i _ => det_pos_of_lt_neg_eight t U (hlt8 i))
  have hZpos : (0 : ℂ) < R_neg.Z :=
    (partition_re_pos_of_outside_Ioo R_neg fun i => Or.inl (hlt8 i).le).2.2.2.2
  exact ⟨hinj, hneg, hgr_pos, hZpos⟩

def reviewSources : LeanProvenance where
  localDecl := ``positive_and_boundary_six_flavor_witness
  sources := [
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.bareD },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare_pos },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z }
  ]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_30
