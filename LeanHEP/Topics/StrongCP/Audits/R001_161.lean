/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_161

/-!
# A finite-size check on the radial normalizations

For the centred fields of Ai:2020ptm#EQ-20 and the printed spinor of
Ai:2020ptm#EQ-22, a single bounded weight distinguishes the squared
spinor density at size two from its shrinking-size limit.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
open LeanHEP.Topics.StrongCP.Extensions.T001_161

namespace LeanHEP.Topics.StrongCP.Audits.R001_161

/-- At size two, reversing the symbol changes the charge sign. The barred
field at coupling −2 has positive action. The two entries in the first
row contribute different amounts to the squared norm. -/
theorem size_two_masses :
    (∫ x, chargeDensity true 2 x) = 1 ∧
    (∫ x, chargeDensity false 2 x) = -1 ∧
    (∫ x, actionDensity false (-2) 2 x) = 2 * Real.pi ^ 2 ∧
    (∫ x, entryDensity 2 x 0 0) = 0 ∧
    (∫ x, entryDensity 2 x 0 1) = 1 / 2 := by
  have h : (0 : ℝ) < 2 := by norm_num
  refine ⟨(chargeDensity_mass true h).2, (chargeDensity_mass false h).2, ?_, ?_, ?_⟩
  · rw [(actionDensity_mass false (show (-2 : ℝ) ≠ 0 by norm_num) h).2]
    ring
  · simp [entryDensity_mass h]
  · simp [entryDensity_mass h]

/-- The weight 1 / (1 + ‖x/2‖²) stays fixed as the size varies. -/
def weight : E4 →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => 1 / (1 + ‖(2 : ℝ)⁻¹ • x‖ ^ 2))
    (continuous_const.div (continuous_const.add
      ((continuous_const_smul (2 : ℝ)⁻¹).norm.pow 2)) (fun _ => by positivity)) 1
    (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg _)))

/-- Multiplication by the fixed weight raises the denominator power from
three to four at size two. The tested mass is then one third, whereas
the same test gives one in the limit through positive sizes. -/
theorem finite_and_shrinking :
    (∫ x, modeDensity 2 x * weight x) = 1 / 3 ∧
    Tendsto (fun ρ => ∫ x, modeDensity ρ x * weight x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h : (0 : ℝ) < 2 := by norm_num
  have factor (x : E4) :
      modeDensity 2 x * weight x = (2 / Real.pi ^ 2) * dilate 2 (shape 4) x := by
    rw [modeDensity_eq h]
    simp only [weight, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      dilate, shape, one_div, ← inv_pow]
    ring
  constructor
  · simp_rw [factor]
    rw [integral_const_mul, integral_dilate h, integral_shape_four]
    field_simp [Real.pi_ne_zero]
    ring
  · have hw : weight 0 = 1 := by simp [weight]
    simpa only [hw] using tendsto_modeDensity weight

/-- Total division gives zero at zero coupling and the printed spinor
vanishes at size zero, even at the centre. -/
theorem excluded_values (s : Bool) (ρ : ℝ) (x : E4) :
    actionDensity s 0 ρ x = 0 ∧ modeDensity 0 x = 0 := by
  simp [actionDensity, modeDensity, entryDensity, modeEntry, modeScale]

end LeanHEP.Topics.StrongCP.Audits.R001_161
