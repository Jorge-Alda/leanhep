/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_160

/-!
# A component check of the bracket sign in T001-160

Use unit size and the fourth unit vector. For colour zero, the Hodge star
exchanges the 03 and 12 entries. Computing both from the differentiated
potential tests the sign of the nonlinear term independently of the
closed curvature formula.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

noncomputable section
namespace LeanHEP.Topics.StrongCP.Audits.R001_160

open LeanHEP.Topics.StrongCP.Extensions.T001_160

/-- At this point only the spatial entry of the pair depends on the bracket coefficient. -/
theorem unit_axis_components (s : Bool) (c : ℝ) :
    let x := Pi.single (3 : Fin 4) (1 : ℝ)
    potential s 1 0 0 x = mixedSign s ∧
    curvature s c 1 x 0 0 3 = -mixedSign s ∧
    curvature s c 1 x 0 1 2 = c - 2 := by
  dsimp only
  simp only [curvature, potential, rowPotential_partial _ _ _ (by norm_num : (0 : ℝ) < 1)]
  cases s <;>
    norm_num [rowPotential, normSq, rowEval, Fin.sum_univ_three, Fin.sum_univ_four,
      Pi.single_apply, epsilon3, symbol, spatialEntry, mixedSign, Fin.isValue] <;> ring

/-- The flipped bracket still has the original duality at the centre.
One unit away it has neither duality, for either choice of symbol. -/
theorem flipped_centre_and_axis (s : Bool) :
    let x := Pi.single (3 : Fin 4) (1 : ℝ)
    HasDuality (mixedSign s) (curvature s (-1) 1 0 0) ∧
    ¬ HasDuality (mixedSign s) (curvature s (-1) 1 x 0) ∧
    ¬ HasDuality (-mixedSign s) (curvature s (-1) 1 x 0) := by
  intro x
  have h : (0 : ℝ) < 1 := zero_lt_one
  have hx : x ≠ 0 := by
    intro he
    have := congrFun he 3
    norm_num [x] at this
  exact ⟨(flipped_duality_iff s 1 h 0 0).2 rfl,
    mt (flipped_duality_iff s 1 h x 0).1 hx, flipped_not_opposite s 1 h x 0⟩

end LeanHEP.Topics.StrongCP.Audits.R001_160
