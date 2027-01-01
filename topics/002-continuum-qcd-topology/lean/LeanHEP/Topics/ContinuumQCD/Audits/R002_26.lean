/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_26

/-!
# Independent review of the fixed-spacing annulus bounds

The witnesses test equality in the factor-two bound, strict clipping of a cell,
and the separation condition at its endpoint. The final declaration checks the
three source anchors stored by the reviewed module.
-/

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_26

open MeasureTheory Set LeanHEP.Topics.ContinuumQCD.Extensions.T002_26
open scoped ENNReal BigOperators

noncomputable section

def testWeights (z : Site2D) : ℝ := if z = (2, 0) then 16 else 0

def testProfile (y : Plane) : ℝ := 2 * cellExt (1 / 2) testWeights y

theorem testCell_subset_annulus :
    cell (1 / 2) (2, 0) ⊆ annulus (3 / 4) (3 / 2) := by
  rintro ⟨x, t⟩ hy
  norm_num [cell, Set.mem_prod, Set.mem_Ico] at hy
  obtain ⟨⟨hx₁, hx₂⟩, ht₁, ht₂⟩ := hy
  change 3 / 4 ≤ Real.sqrt (x ^ 2 + t ^ 2) ∧ Real.sqrt (x ^ 2 + t ^ 2) ≤ 3 / 2
  constructor
  · apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg t, sq_nonneg (x - 3 / 4)]
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₂.le) (sub_nonneg.mpr hx₁),
      mul_nonneg (sub_nonneg.mpr ht₂.le) (sub_nonneg.mpr ht₁)]

theorem testProfile_indicator :
    testProfile = (cell (1 / 2) (2, 0)).indicator (fun _ => (32 : ℝ)) := by
  funext y
  by_cases hy : y ∈ cell (1 / 2) (2, 0)
  · have hi := (mem_cell_iff_cellIndex (by norm_num : (0 : ℝ) < 1 / 2) _ y).mp hy
    norm_num [testProfile, cellExt, testWeights, hi, indicator_of_mem hy]
  · have hi := mt (mem_cell_iff_cellIndex (by norm_num : (0 : ℝ) < 1 / 2) _ y).mpr hy
    rw [indicator_of_notMem hy]
    simp only [testProfile, cellExt, testWeights, if_neg hi, mul_zero]

theorem testProfile_integrable : IntegrableOn testProfile (annulus (3 / 4) (3 / 2)) volume := by
  rw [testProfile_indicator]
  apply Integrable.integrableOn
  apply (integrable_indicator_iff (measurableSet_cell _ _)).mpr
  exact integrableOn_const (by
    rw [volume_cell (by norm_num : (0 : ℝ) < 1 / 2)]
    exact ENNReal.ofReal_ne_top)

theorem testProfile_integral : ∫ y in annulus (3 / 4) (3 / 2), testProfile y = 8 := by
  rw [testProfile_indicator, setIntegral_indicator (measurableSet_cell _ _),
    Set.inter_eq_right.mpr testCell_subset_annulus, setIntegral_const, Measure.real,
    volume_cell (by norm_num : (0 : ℝ) < 1 / 2), ENNReal.toReal_ofReal (sq_nonneg _)]
  norm_num

theorem testProfile_nonneg (y : Plane) : 0 ≤ testProfile y := by
  unfold testProfile cellExt testWeights
  split_ifs <;> norm_num

theorem testProfile_relative_eq (y : Plane) :
    |cellExt (1 / 2) testWeights y - testProfile y| = (1 / 2 : ℝ) * testProfile y := by
  unfold testProfile cellExt testWeights
  split_ifs <;> norm_num

abbrev OffOrigin := {z : Site2D // z ≠ (0, 0)}

def occupied : OffOrigin := ⟨(2, 0), by decide⟩

theorem sum_testWeights :
    ∑' z : OffOrigin, (1 / 2 : ℝ) ^ 2 * testWeights z.1 = 4 := by
  rw [tsum_eq_single occupied]
  · norm_num [occupied, testWeights]
  · intro z hz
    have hne : z.1 ≠ (2, 0) := fun h => hz (Subtype.ext h)
    simp [testWeights, hne]

/-- At spacing one half, the single square of height sixteen exhausts the
contact budget when the contact variance equals one. -/
def exampleCorrelator : LatticeCorrelator2D where
  a := 1 / 2
  ha := by norm_num
  q2 := 1
  hq2_nonneg := by norm_num
  F := testWeights
  hRP := by intro z _; simp only [testWeights]; split_ifs <;> norm_num
  hSummable := by
    apply summable_of_ne_finset_zero (s := {occupied})
    intro z hz
    have hne : z.1 ≠ (2, 0) := fun h => hz (Finset.mem_singleton.mpr (Subtype.ext h))
    simp [testWeights, hne]
  hChiNonneg := by rw [sum_testWeights]; norm_num

theorem example_contact :
    exampleCorrelator.separatedSum = 4 ∧ exampleCorrelator.chiT = 0 := by
  refine ⟨sum_testWeights, ?_⟩
  rw [LatticeCorrelator2D.chiT, show exampleCorrelator.separatedSum = 4 from sum_testWeights]
  norm_num [exampleCorrelator]

/-- At the separation threshold the closed annulus contains the included corner
of the half-open origin cell. -/
theorem corner_at_threshold :
    ((-1 / 2, -1 / 2) : Plane) ∈ annulus (Real.sqrt 2 / 2) 1 ∩ cell 1 (0, 0) := by
  have hn : euclNorm ((-1 / 2, -1 / 2) : Plane) = Real.sqrt 2 / 2 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · change Real.sqrt 2 / 2 ≤ euclNorm _ ∧ euclNorm _ ≤ 1
    rw [hn]
    constructor
    · exact le_rfl
    · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  · norm_num [cell, Set.mem_prod]

theorem origin_not_disjoint_at_threshold :
    ¬ Disjoint (annulus (Real.sqrt 2 / 2) 1) (cell 1 (0, 0)) := by
  intro hd
  exact Set.disjoint_left.mp hd corner_at_threshold.1 corner_at_threshold.2

/-- The annulus with radii 1 and 2 intersects the cell centered at (2,0)
in a region of area between 1/8 and 1/2, and the full cell has unit area. -/
theorem clipped_cell_area_bounds :
    ENNReal.ofReal (1 / 8) ≤ volume (annulus 1 2 ∩ cell 1 (2, 0)) ∧
    volume (annulus 1 2 ∩ cell 1 (2, 0)) ≤ ENNReal.ofReal (1 / 2) := by
  let inner : Set Plane := Ico (3 / 2) (7 / 4) ×ˢ Ico 0 (1 / 2)
  let outer : Set Plane := Icc (3 / 2) 2 ×ˢ Ico (-1 / 2) (1 / 2)
  have hi : inner ⊆ annulus 1 2 ∩ cell 1 (2, 0) := by
    rintro ⟨x, y⟩ ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
    change 3 / 2 ≤ x at hx₁
    change x < 7 / 4 at hx₂
    change 0 ≤ y at hy₁
    change y < 1 / 2 at hy₂
    constructor
    · change 1 ≤ Real.sqrt (x ^ 2 + y ^ 2) ∧ Real.sqrt (x ^ 2 + y ^ 2) ≤ 2
      have hrad : 0 ≤ x ^ 2 + y ^ 2 := by positivity
      have hs := Real.sq_sqrt hrad
      constructor
      · nlinarith [Real.sqrt_nonneg (x ^ 2 + y ^ 2), sq_nonneg y,
            mul_nonneg (by linarith : 0 ≤ x - 1) (by linarith : 0 ≤ x + 1)]
      · apply Real.sqrt_le_iff.mpr
        refine ⟨by norm_num, ?_⟩
        nlinarith [mul_nonneg (by linarith : 0 ≤ 7 / 4 - x) (by linarith : 0 ≤ 7 / 4 + x),
          mul_nonneg (by linarith : 0 ≤ 1 / 2 - y) (by linarith : 0 ≤ 1 / 2 + y)]
    · norm_num [cell, Set.mem_prod, Set.mem_Ico]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, hy₂⟩
  have ho : annulus 1 2 ∩ cell 1 (2, 0) ⊆ outer := by
    rintro ⟨x, y⟩ ⟨ha, hc⟩
    change 1 ≤ Real.sqrt (x ^ 2 + y ^ 2) ∧ Real.sqrt (x ^ 2 + y ^ 2) ≤ 2 at ha
    norm_num [cell, Set.mem_prod, Set.mem_Ico] at hc
    have hs := (Real.sqrt_le_iff.mp ha.2).2
    exact ⟨⟨by linarith [hc.1.1], by nlinarith [sq_nonneg y, sq_nonneg (x - 2)]⟩, by simpa [mem_Ico, neg_div] using hc.2⟩
  have hvi : volume inner = ENNReal.ofReal (1 / 8) := by
    dsimp [inner]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hvo : volume outer = ENNReal.ofReal (1 / 2) := by
    dsimp [outer]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact ⟨hvi ▸ measure_mono hi, hvo ▸ measure_mono ho⟩

/-- At spacing one half, the factor-two estimate is attained with separated sum
four and integral eight. The relative-error hypothesis holds at every point. -/
theorem factor_two_attained :
    (1 / 2 : ℝ) * (∫ y in annulus (3 / 4) (3 / 2), testProfile y) =
        exampleCorrelator.separatedSum ∧
    (∫ y in annulus (3 / 4) (3 / 2), testProfile y) =
        2 * exampleCorrelator.a⁻¹ ^ 2 * exampleCorrelator.q2 ∧
    (∫ y in annulus (3 / 4) (3 / 2), testProfile y) ≤
        2 * exampleCorrelator.a⁻¹ ^ 2 * exampleCorrelator.q2 := by
  have hsep : exampleCorrelator.a * (Real.sqrt 2 / 2) < 3 / 4 := by
    change (1 / 2 : ℝ) * (Real.sqrt 2 / 2) < 3 / 4
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hbound := annulus_bound_factor_two exampleCorrelator hsep testProfile_integrable
    (Filter.Eventually.of_forall testProfile_nonneg)
    (Filter.Eventually.of_forall fun y => (testProfile_relative_eq y).le)
  refine ⟨?_, ?_, hbound.2⟩
  · rw [testProfile_integral, example_contact.1]
    norm_num
  · rw [testProfile_integral]
    norm_num [exampleCorrelator]

/-- The three anchors identified as missing by the original review now agree
with the pinned source, with `canc` at line 216, `ineq` at line 211 and `replace` at line 298 of `main.tex`. -/
theorem omitted_equation_anchors :
    chiT_decomp_provenance.source.latexLabel = some "canc" ∧
    unscaled_eq03_provenance.source.latexLabel = some "ineq" ∧
    annulus_bound_provenance.source.latexLabel = some "replace" := ⟨rfl, rfl, rfl⟩

end

end LeanHEP.Topics.ContinuumQCD.Audits.R002_26
