/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_70

/-!
# Review of the linear small-volume ansatz (R001-70)

We apply the criterion of T001-70 to the explicit three-parameter family.
This allows us to vary the zero mode independently of the two first
harmonics. We also compare the two regularity assumptions for real weights.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_70

open Set
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.SmallVolume
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open LeanHEP.Topics.StrongCP.LinearSmallVolume

noncomputable section

/-- Only the constant term of each residual series contributes at zero. -/
lemma first_modes (c A B : ℂ) :
    expTwoModeH c A B 1 0 = A ∧ expTwoModeH c A B (-1) 0 = B := by
  have h0 (n : ℤ) : twoModeF A B n 0 = twoModeCoeff A B n 0 := by
    unfold twoModeF
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [zero_pow hj]
  norm_num [expTwoModeH, h0, twoModeCoeff]

/-- The factor depending on the square of the volume has zero slope.
The whole linear term therefore comes from the prefactor. -/
lemma slope_at_zero (c A B : ℂ) :
    derivWithin (expTwoModeH c A B 0) (Ici 0) 0 = c := by
  have hc : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
  have hs : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hf : HasDerivAt (twoModeF A B 0) (twoModeCoeff A B 0 1) ((0 : ℝ) ^ 2) := by
    simpa using twoModeF_hasDerivAt A B 0
  have hd : HasDerivAt (expTwoModeH c A B 0) c 0 := by
    simpa [expTwoModeH, Function.comp_def, twoModeF_zero] using!
      ((Complex.hasDerivAt_exp _).comp (0 : ℝ) hc).mul (hf.scomp (0 : ℝ) hs)
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- This test includes the degenerate cases A = 0 or B = 0. No division
by either harmonic is involved. -/
theorem parameter_test (c A B : ℂ) :
    (∃ (M : PhaseFactorizedSectorModel) (θ : ℝ),
      ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → expTwoMode c A B n Ω = M.sectorZ θ n Ω) ↔
      c.im = 0 ∧ B = (starRingEnd ℂ) A := by
  rw [linearAnsatzC_phaseFactorized_iff _ _ (expTwoMode_convolution c A B)
    (fun Ω _ => expTwoMode_summable c A B Ω) (expTwoMode_linearAnsatzC c A B)
    (expTwoModeH_zero c A B) (expTwoModeH_differentiableWithinAt c A B)
    (expTwoMode_slopeDominated c A B), slope_at_zero, (first_modes c A B).1,
    (first_modes c A B).2]

/-- A nonzero real shift is allowed even with a nontrivial phase.
Turning off only one of the two harmonics spoils factorization. -/
theorem conjugate_pair_and_single_mode :
    (∃ (M : PhaseFactorizedSectorModel) (θ : ℝ), ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω →
      expTwoMode 1 Complex.I (-Complex.I) n Ω = M.sectorZ θ n Ω) ∧
    ¬ (∃ (M : PhaseFactorizedSectorModel) (θ : ℝ), ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω →
      expTwoMode 1 Complex.I 0 n Ω = M.sectorZ θ n Ω) := by
  rw [parameter_test, parameter_test]
  simp [Complex.conj_I]

/-- With both real parameters equal to one, admitting a differentiable
residual in Ω strictly enlarges the class obtained using Ω². -/
theorem strict_relaxation :
    (∃ h, LinearAnsatz (expBessel 1 1) h ∧ h 0 0 = 1 ∧
      ∀ k, DifferentiableWithinAt ℝ (h k) (Ici 0) 0) ∧
    ¬ ∃ f, SmallVolumeAnsatz (expBessel 1 1) f ∧
      DifferentiableWithinAt ℝ (f 0) (Ici 0) 0 := by
  refine ⟨((expBessel_iff _).mp ⟨1, 1, fun _ _ _ => rfl⟩).2.2.2, ?_⟩
  rintro ⟨f, hf, hd⟩
  exact expBessel_not_ansatz one_ne_zero 1 f hf hd

end

end LeanHEP.Topics.StrongCP.Audits.R001_70
