/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_60

/-!
# Blind Adversarial Review Witness for T001-60 (`R001-60`)

Concrete non-vacuity, non-degeneracy, and boundary-case witnesses certifying
`LeanHEP.Topics.StrongCP.SmallVolumeConverse` (`T001-60`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_60

open Filter Topology Set
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open LeanHEP.Topics.StrongCP.SmallVolume
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.GenFun
open LeanHEP.Topics.StrongCP.SubvolumeConvolution

noncomputable section

/-- Non-vacuity and non-degeneracy witness for the real Bessel converse (`bessel_iff`) at `β = 1`. -/
theorem bessel_nonvacuity_witness :
    SubvolumeConvolution (fun n Ω => besselI n (2 * (1 : ℝ) * Ω)) ∧
    SlopeDominated (fun n Ω => besselI n (2 * (1 : ℝ) * Ω)) ∧
    SmallVolumeAnsatz (fun n Ω => besselI n (2 * (1 : ℝ) * Ω)) (besselF 1) ∧
    besselF 1 0 0 = 1 ∧ besselF 1 1 0 = 1 ∧
    (∀ k, DifferentiableWithinAt ℝ (besselF 1 k) (Ici 0) 0) := by
  refine ⟨bessel_convolution 1, bessel_slopeDominated 1, bessel_ansatz 1,
    ?_, ?_, besselF_differentiableWithinAt 1⟩
  · simp [besselF_zero]
  · simp [besselF_zero]

/-- Concrete asymmetric complex witness (`ρ = 1, r = 2`) satisfying all hypotheses of
`sectors_of_complexAnsatz` while strictly failing the phase-rotated real form (`phase_form_iff`). -/
theorem ratioModel_asymmetric_witness :
    SubvolumeConvolution (ratioModel 1 2) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖ratioModel 1 2 n Ω‖) ∧
    ComplexAnsatz (ratioModel 1 2) (ratioF 1 2) ∧
    ratioF 1 2 0 0 = 1 ∧
    (∀ n, DifferentiableWithinAt ℝ (ratioF 1 2 n) (Ici 0) 0) ∧
    SlopeDominatedC (ratioModel 1 2) ∧
    ratioF 1 2 1 0 = 2 ∧
    ratioF 1 2 (-1) 0 = (2 : ℂ)⁻¹ ∧
    ¬ (∃ β θ : ℝ, ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω →
      ratioModel 1 2 n Ω = (besselI n (2 * β * Ω) : ℂ) * Complex.exp (Complex.I * n * θ)) := by
  have hhyp := ratioModel_hypotheses 1 (by norm_num : (2 : ℝ) ≠ 0)
  refine ⟨hhyp.1, hhyp.2.1, hhyp.2.2.1, hhyp.2.2.2.1, hhyp.2.2.2.2.1, hhyp.2.2.2.2.2, ?_, ?_, ?_⟩
  · simp [ratioF_one]
  · simp [ratioF_neg_one]
  · rw [ratioModel_phase_iff 1 one_ne_zero (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num

/-- Concrete boundary witness for `expBessel` at `c = 1, β = 1`: satisfies convolution,
slice summability, and slope domination, yet admits no `WeakAnsatz` with right-differentiable
charged profiles. -/
theorem expBessel_boundary_witness :
    SubvolumeConvolution (expBessel 1 1) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖expBessel 1 1 n Ω‖) ∧
    SlopeDominated (expBessel 1 1) ∧
    ¬ (∃ (F0 : ℝ → ℝ) (f : ℕ → ℝ → ℝ),
      WeakAnsatz (expBessel 1 1) F0 f ∧
      ∀ k ≠ 0, DifferentiableWithinAt ℝ (f k) (Ici 0) 0) := by
  refine ⟨expBessel_convolution 1 1, fun Ω _ => expBessel_summable 1 1 Ω,
    expBessel_slopeDominated 1 1, ?_⟩
  rw [expBessel_weakAnsatz_iff]
  norm_num

/-- Explicit check of the degenerate `r = 0` boundary: `ratioF 1 0 (-1) 0` and
`genFunHC (ratioModel 1 0) 0` evaluate to `0` via Lean's `0⁻¹ = 0` totalization, confirming
why `r ≠ 0` is required in `ratioModel_convolution`, `ratioModel_hypotheses`, and
`ratioModel_phase_iff`. -/
theorem ratioModel_r_zero_boundary :
    ratioF 1 0 (-1) 0 = 0 ∧ genFunHC (ratioModel 1 0) 0 = 0 := by
  simp [ratioF_neg_one, ratioModel_genFunHC]

end

end LeanHEP.Topics.StrongCP.Audits.R001_60
