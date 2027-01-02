import LeanHEP.Topics.ContinuumQCD.Extensions.T002_32

/-!
# Sharpness of the conditional annulus estimate

For the fixed-mesh hypotheses of T002-32 (Aguado:2005kp, main.tex lines 370–386),
one full cell suffices to attain the factor two. The comparison function vanishes
off that cell, so this tests the absolute inequality used in Lean. It does not
supply a strictly positive radial profile or a continuum family.
-/

noncomputable section

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_32

open MeasureTheory Set LeanHEP.Topics.ContinuumQCD.Extensions.T002_32

/-- Each coordinate lies in [1/2, 3/2), so the entire cell contributes. -/
theorem diagonal_cell_subset : cell4 1 (fun _ => 1) ⊆ annulus4 1 3 := by
  intro y hy
  have bounds (i : Fin 4) : 1 / 4 ≤ (y i) ^ 2 ∧ (y i) ^ 2 ≤ 9 / 4 := by
    have hi := hy i (mem_univ i)
    change (↑(1 : ℤ) : ℝ) * 1 - 1 / 2 ≤ y i ∧ y i < (↑(1 : ℤ) : ℝ) * 1 + 1 / 2 at hi
    norm_num at hi
    constructor <;> nlinarith [hi.1, hi.2]
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact le_trans (by norm_num : (1 : ℝ)^2 ≤ ∑ _i : Fin 4, (1 : ℝ) / 4)
      (Finset.sum_le_sum fun i _ => (bounds i).1)
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    exact le_trans (Finset.sum_le_sum fun i _ => (bounds i).2)
      (by norm_num : (∑ _i : Fin 4, (9 : ℝ) / 4) ≤ 3^2)

/-- The origin cell touches the inner sphere, but the overlap has zero volume. -/
theorem boundary_overlap :
    annulus4 1 3 ∩ cell4 1 0 = {originCorner 1} ∧
    volume (annulus4 1 3 ∩ cell4 1 0) = 0 := by
  refine ⟨Subset.antisymm (annulus4_inter_origin_cell_subset_singleton one_pos le_rfl) ?_,
    volume_annulus4_inter_origin_cell_eq_zero one_pos le_rfl⟩
  exact singleton_subset_iff.mpr (origin_cell_not_disjoint_at_eq one_pos (by norm_num))

/-- The nonzero integral attains both bounds with β = 2 and c_pt = 4. -/
theorem factor_two_attained :
    ∃ (L : LatticeCorrelator4D) (G : Space4D → ℝ),
      L.a = 1 ∧ L.q2 = 1 ∧ L.separatedSum = 1 ∧ L.chiT = 0 ∧
      L.q2 = 4 / (2 : ℝ)^2 ∧ IntegrableOn G (annulus4 1 3) volume ∧
      (∀ y, |cellExt4 L.a L.F y - G y| = (1 / 2 : ℝ) * G y) ∧
      (∫ y in annulus4 1 3, G y) = 2 := by
  let e : Site4D := fun _ => 1
  have he : e ≠ 0 := fun h => one_ne_zero (show (1 : ℤ) = 0 from congrFun h 0)
  let f : Site4D → ℝ := fun z => if z = e then 1 else 0
  have hs : HasSum (fun z : {z : Site4D // z ≠ 0} => (1 : ℝ)^4 * f z.val) 1 := by
    simpa [f, Subtype.ext_iff] using
      (hasSum_ite_eq (⟨e, he⟩ : {z : Site4D // z ≠ 0}) (1 : ℝ))
  let L : LatticeCorrelator4D :=
    { a := 1
      ha := one_pos
      q2 := 1
      hq2_nonneg := zero_le_one
      F := f
      hRP := fun z _ => by unfold f; split <;> norm_num
      hSummable := hs.summable
      hChiNonneg := by rw [hs.tsum_eq]; norm_num }
  let G := (cell4 1 e).indicator (fun _ => (2 : ℝ))
  have hm := measurableSet_cell4 1 e
  have hv : volume (cell4 1 e) = 1 := by simp [volume_cell4 one_pos]
  have hG : Integrable G volume := (integrable_indicator_iff hm).mpr
    (integrableOn_const (by rw [hv]; simp))
  refine ⟨L, G, rfl, rfl, hs.tsum_eq, ?_, ?_, hG.integrableOn, ?_, ?_⟩
  · rw [LatticeCorrelator4D.chiT, show L.separatedSum = 1 from hs.tsum_eq]
    change (1 : ℝ)⁻¹ ^ 4 * 1 - 1 = 0
    norm_num
  · change (1 : ℝ) = 4 / 2^2
    norm_num
  · intro y
    change |f (cellIndex4 1 y) - G y| = 1 / 2 * G y
    by_cases h : y ∈ cell4 1 e
    · have hidx := (mem_cell4_iff_cellIndex4 one_pos e y).mp h
      norm_num [G, indicator_of_mem h, f, hidx]
    · have hidx := mt (mem_cell4_iff_cellIndex4 one_pos e y).mpr h
      simp [G, indicator_of_notMem h, f, hidx]
  · unfold G
    rw [setIntegral_indicator hm, inter_eq_self_of_subset_right diagonal_cell_subset,
      setIntegral_const, Measure.real, hv]
    simp

end LeanHEP.Topics.ContinuumQCD.Audits.R002_32
