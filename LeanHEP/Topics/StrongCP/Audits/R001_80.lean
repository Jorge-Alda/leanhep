import LeanHEP.Topics.StrongCP.Extensions.T001_80
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Instances.CantorSet

/-!
# Measurability in the real-charge cancellation theorems

The standard measurable space on the real line is the Borel σ-algebra.
A non-Borel subset of the null Cantor set distinguishes it from the Lebesgue
completion. The resulting indicator tests the function hypotheses in T001-80.
For a character, the Steinhaus argument extends to the completed measure by
taking a Borel core of the positive-measure preimage.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_80

open Cardinal Filter MeasureTheory Set TopologicalSpace Topology
open scoped Cardinal ENNReal Pointwise

theorem volume_cantorSet : volume cantorSet = 0 := by
  have third (s : Set ℝ) : volume.real ((· / 3) '' s) = volume.real s / 3 := by
    have himg : (· / 3) '' s = (· * 3) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro hx
        exact ⟨x * 3, hx, by ring⟩
    rw [himg, Measure.real, Real.volume_preimage_mul_right (by norm_num : (3 : ℝ) ≠ 0),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), Measure.real]
    norm_num
    ring
  have translate (s : Set ℝ) : volume.real ((2 + ·) '' s) = volume.real s := by
    simp only [Measure.real, image_add_left, measure_preimage_add]
  have thirdRight : volume.real ((fun x : ℝ ↦ (2 + x) / 3) '' cantorSet) =
      volume.real cantorSet / 3 := by
    rw [← translate cantorSet, ← third, image_image]
  have h := measureReal_union_le (μ := volume) ((· / 3) '' cantorSet)
    ((fun x : ℝ ↦ (2 + x) / 3) '' cantorSet)
  rw [← cantorSet_eq_union_halves, third, thirdRight] at h
  apply (measureReal_eq_zero_iff isCompact_cantorSet.measure_lt_top.ne).mp
  linarith [measureReal_nonneg (μ := volume) (s := cantorSet)]

theorem borel_bound : #{s : Set ℝ | MeasurableSet s} ≤ 𝔠 := by
  change #{s : Set ℝ | @MeasurableSet ℝ (borel ℝ) s} ≤ 𝔠
  rw [(isBasis_countableBasis ℝ).borel_eq_generateFrom]
  apply MeasurableSpace.cardinal_measurableSet_le_continuum
  exact (mk_le_aleph0_iff.mpr (countable_countableBasis ℝ).to_subtype).trans aleph0_le_continuum

theorem cantor_card : #cantorSet = 𝔠 := by
  rw [mk_congr cantorSetEquivNatToBool, ← power_def, mk_bool, mk_nat]
  rfl

theorem exists_nonborel_subset : ∃ s : Set ℝ, s ⊆ cantorSet ∧ ¬ MeasurableSet s := by
  classical
  by_contra! h
  have incl : 𝒫 cantorSet ⊆ {s : Set ℝ | MeasurableSet s} := fun s hs ↦ h s hs
  have upper := (mk_le_mk_of_subset incl).trans borel_bound
  rw [mk_powerset, cantor_card] at upper
  exact (not_le_of_gt (cantor 𝔠)) upper

/-- A Lebesgue-measurable complex function with a non-Borel level set. -/
theorem exists_aemeasurable_not_measurable :
    ∃ f : ℝ → ℂ, AEMeasurable f volume ∧ ¬ Measurable f := by
  classical
  obtain ⟨s, hs, hnot⟩ := exists_nonborel_subset
  let f : ℝ → ℂ := fun x ↦ if x ∈ s then 1 else 0
  have hnull : volume s = 0 := measure_mono_null hs volume_cantorSet
  refine ⟨f, ⟨fun _ ↦ 0, measurable_const, ?_⟩, ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
    simp [f, hx]
  · intro hm
    have hpre : f ⁻¹' ({1} : Set ℂ) = s := by
      ext x
      by_cases hx : x ∈ s <;> simp [f, hx]
    apply hnot
    rw [← hpre]
    exact hm (measurableSet_singleton 1)

/-- Steinhaus applies to a positive-measure preimage under a Lebesgue-measurable
function by passing to a Borel subset of the same volume. -/
theorem preimage_difference_mem_nhds_zero {f : ℝ → ℂ}
    (hf : AEMeasurable f volume) {U : Set ℂ} (hU : MeasurableSet U)
    (hpos : 0 < volume (f ⁻¹' U)) :
    (f ⁻¹' U) - (f ⁻¹' U) ∈ 𝓝 (0 : ℝ) := by
  obtain ⟨B, hsub, hB, heq⟩ :=
    (hf.nullMeasurableSet_preimage hU).exists_measurable_subset_ae_eq
  have hBpos : 0 < volume B := (measure_congr heq).symm ▸ hpos
  exact Filter.mem_of_superset (volume.sub_mem_nhds_zero_of_addHaar_pos B hB hBpos)
    (Set.sub_subset_sub hsub hsub)


/-- A Borel core also transfers the positive-measure ball criterion of
T001-80 to a Lebesgue-measurable testing set. -/
theorem cancels_exp_of_nullMeasurableSet
    {f : ℝ → ℂ} (h : ClusterCancellation.Charges.Cancels f) (hf0 : f 0 ≠ 0)
    {E : Set ℝ} (hE : NullMeasurableSet E volume) (hpos : 0 < volume E)
    {c : ℝ} (hc : c < 1 / 3) (hball : ∀ x ∈ E, ‖f x / f 0 - 1‖ ≤ c) :
    Continuous f ∧ ∃ z : ℂ, ∀ x : ℝ, f x = f 0 * Complex.exp (z * (x : ℂ)) := by
  obtain ⟨B, hsub, hB, heq⟩ := hE.exists_measurable_subset_ae_eq
  exact ClusterCancellation.Regularity.cancels_pos_measure_ball_exp h hf0 hB
    ((measure_congr heq).symm ▸ hpos) hc (fun x hx => hball x (hsub hx))

end LeanHEP.Topics.StrongCP.Audits.R001_80
