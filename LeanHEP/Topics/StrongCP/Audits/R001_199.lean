import LeanHEP.Topics.StrongCP.Extensions.T001_199

/-!
# A finite-radius test of the Gaussian susceptibility

Independent review of T001-199, using Ai:2024cnp#EQ-100 and #EQ-101
(cpconservation.tex, lines 1121–1133).
Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_199

open LeanHEP.Topics.StrongCP.Extensions.T001_199

/-- At unit normalization, radius two and kernel mass one, the susceptibility
lies strictly between zero and one. Reversing the exponential-integral sign
negates it. Doubling the mass in the printed prefactor multiplies it by sixteen. -/
theorem sign_and_prefactor_at_unit_shape :
    let χ := gaussianSusceptibility 1 2 1
    0 < χ ∧ χ < 1 ∧ wrongSignShape 1 = -χ ∧ printedEQ101 1 2 1 2 = 16 * χ := by
  dsimp only
  have hshape := gaussianSusceptibility_eq_shape 1 (R := 2) (mK := 1) (by norm_num) (by norm_num)
  norm_num at hshape
  rw [hshape]
  have hb := susceptibilityShape_bounds (z := 1) (by norm_num)
  refine ⟨hb.1, hb.2.2, ?_, ?_⟩
  · rw [(susceptibilityShape_eq_expInt (z := 1) (by norm_num)).2]
    simp [wrongSignShape]
  · rw [(susceptibilityShape_eq_expInt (z := 1) (by norm_num)).2]
    norm_num [printedEQ101]
    ring

/-- A radius-dependent mass can keep the susceptibility at its finite,
intermediate value for every positive radius. -/
theorem reciprocal_mass_path {R : ℝ} (hR : 0 < R) :
    gaussianSusceptibility 1 R (2 / R) = gaussianSusceptibility 1 2 1 := by
  rw [gaussianSusceptibility_eq_shape 1 hR (div_pos (by norm_num) hR),
      gaussianSusceptibility_eq_shape 1 (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)]
  congr 2
  field_simp

end LeanHEP.Topics.StrongCP.Audits.R001_199
