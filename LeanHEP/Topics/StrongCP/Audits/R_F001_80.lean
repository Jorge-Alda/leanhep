/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_80

/-!
# R-F001-80. Testing the positive-measure hypotheses and the alternating phase

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_80

open MeasureTheory
open LeanHEP.Topics.StrongCP.ClusterCancellation
open LeanHEP.Topics.StrongCP.ClusterCancellation.Charges
open LeanHEP.Topics.StrongCP.ClusterCancellation.Regularity

/-- A cancellable weight can satisfy both norm bounds with m = M = 1 everywhere
while failing Lebesgue measurability and every positive-volume ball test
with radius below 1/3 on a Lebesgue-measurable set. -/
theorem unit_weight_escapes_balls :
    ∃ f : ℝ → ℂ, Cancels f ∧ (∀ x, ‖f x‖ = 1) ∧ ¬ AEMeasurable f volume ∧
      ∀ E : Set ℝ, NullMeasurableSet E volume → 0 < volume E →
        ∀ c : ℝ, c < 1 / 3 → ∃ x ∈ E, c < ‖f x / f 0 - 1‖ := by
  obtain ⟨f, h, hu, _, _, hdisc, _⟩ := local_boundedness_insufficient_complex
  have hf : f 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  refine ⟨f, h, hu, fun hm => hdisc (cancels_unit_aemeasurable_phase h hu hm).1.continuousAt,
    fun E hE hpos c hc => ?_⟩
  by_contra! hball
  exact hdisc (cancels_ball_exp_of_nullMeasurableSet h hf hE hpos hc hball).1.continuousAt

/-- At phase −1 the three central terms for q = 1/2 cancel. The full
bilateral sums give nonzero pair denominators 1/9 and 1/6 for the
two exterior weights, with local weight q = 1/2 and scale one. -/
theorem alternating_normalizers :
    let f := fun n : ℤ => (1 : ℂ) * (-1 : ℂ) ^ n
    let a := geomTwoSided (1 / 2)
    f (-1) * a (-1) + f 0 * a 0 + f 1 * a 1 = 0 ∧
      pair f a a 1 = 1 / 9 ∧ pair f a (geomTwoSided (1 / 3)) 1 = 1 / 6 := by
  intro f a
  have hr : ‖(-1 : ℂ)‖ = 1 := by simp
  have hf : ∀ k, f k = f 0 * (-1 : ℂ) ^ k := fun k => by simp [f]
  have hpair (q : ℝ) (hp : 0 < q) (hl : q < 1) :
      pair f a (geomTwoSided q) 1 =
        (((1 - q ^ 2 : ℝ) : ℂ) / ((1 + q) * (1 + q))) * (1 / 3) := by
    have hb : Tests.Admissible f (geomTwoSided q) :=
      Tests.admissible_unit 1 (-1) hr (geomTwoSided_summable hp.le hl)
    rw [pair_factor (by norm_num : (-1 : ℂ) ≠ 0) hf hb]
    simp only [Tests.row, f, a, zero_add, one_mul, Pi.one_apply, mul_one]
    rw [geomTwoSided_tsum_eq hp hl hr,
        geomTwoSided_tsum_eq (q := 1 / 2) (by norm_num) (by norm_num) hr]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · norm_num [f, a, geomTwoSided]
  · change pair f a (geomTwoSided (1 / 2)) 1 = _
    rw [hpair _ (by norm_num) (by norm_num)]
    norm_num
  · rw [hpair _ (by norm_num) (by norm_num)]
    norm_num

end LeanHEP.Topics.StrongCP.Audits.R_F001_80
