/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_102

/-!
# R001-195. A scalar test of the two chiral factors

The sector weights are those of Ai:2024cnp, `cpconservation.tex` L539–542, and the
correlator is the finite-sector model of Ai:2020ptm, `CPlimits.tex` L1132–1151.
For the sign `σ = −1` in T001-195, `signShift (-σ) = 0`. Thus the signed expressions
specialize to the T001-102 functions evaluated below. At a scalar input where
`g5² ≠ 1`, the expression built from `(1 ± g5)/2` differs from the ordinary exponential.

Signed by @arossia94 | model: gpt-6.2-astra | effort: ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_195

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions

/-- At cutoff zero take `g5 = 0`, `h = y = m = 1`, `S = 0` and `α = θ = π`.
The Euclidean normalization is eventually nonzero and the regular volume limit is −1. -/
theorem scalar_regular_limit :
    (∀ᶠ x : ℝ in atTop, T001_102.truncZ 0 1 x Real.pi Real.pi ≠ 0) ∧
    Tendsto (fun x : ℝ =>
      T001_102.normCorr (0 : ℂ) 0 1 0 1 x 1 Real.pi Real.pi) atTop (𝓝 (-1)) := by
  have hr : T001_97.dirichletSum 0 (T001_102.twist Real.pi Real.pi) ≠ 0 := by
    simp [T001_97.dirichletSum]
  have h := T001_102.tendsto_normCorr_euclidean (0 : ℂ) 0 1 0 1 Real.pi Real.pi (κ := 1) zero_lt_one
  rw [T001_102.volumeLimit_of_regular _ _ _ _ _ _ _ hr] at h
  simpa [T001_102.regularLimit, T001_102.chiralPhase_eq_cos_sin] using h

/-- For the same parameters the chiral factors defined using `(1 ± g5)/2` and
ordinary scalar exponentiation give opposite signs in both formulas. -/
theorem scalar_projector_versus_exponential :
    T001_102.regularLimit (0 : ℂ) 1 0 1 1 Real.pi = -1 ∧
    Complex.exp (-(Complex.I * (Real.pi : ℂ) * (0 : ℂ))) = 1 ∧
    T001_102.sumFirstValue (0 : ℂ) 1 0 1 1 Real.pi = 1 ∧
    -(Complex.exp (Complex.I * (Real.pi : ℂ) * (0 : ℂ))) = -1 := by
  simp [T001_102.regularLimit, T001_102.sumFirstValue,
    T001_102.chiralPhase_eq_cos_sin]

end LeanHEP.Topics.StrongCP.Audits.R001_195
