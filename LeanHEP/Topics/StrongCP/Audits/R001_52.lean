/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_52

/-!
# Adversarial Review Witness for R001-52 (`T001-52`)

Concrete non-vacuity witness at `c = -30` in the `CubeWinding` family:
`cubeIntegral = yFlux = 1`, `tFlux = 0`, `normalizedWinding = 1 / (8 * π^2)`, and the
field fails `y`-periodicity (since `-30 ≠ 0`).

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_52

open Real
open LeanHEP.Topics.StrongCP.CubeWinding

/-- Concrete witness at `c = -30`: unit cube integral carried entirely by the `y`-face,
vanishing temporal endpoint flux, nonzero normalized winding `1 / (8π²)`, and failure
of `y`-periodicity. -/
theorem witness_c_neg30_unit_flux :
    cubeIntegral (wedgeDensity (ansatz fT (gT (-30)))) = 1 ∧
      tFlux (ansatz fT (gT (-30))) = 0 ∧
      yFlux (ansatz fT (gT (-30))) = 1 ∧
      normalizedWinding (ansatz fT (gT (-30))) = 1 / (8 * π ^ 2) ∧
      ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x z : ℝ, ∀ μ : Fin 4,
          ansatz fT (gT (-30)) μ (pt t x 0 z) = ansatz fT (gT (-30)) μ (pt t x 1 z)) := by
  have hval := family_value (-30)
  obtain ⟨ht, _, hy, _⟩ := family_faces (-30)
  have hnorm := family_normalizedWinding (-30)
  have hper := family_periodic_iff (-30)
  refine ⟨?_, ht, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hnorm]
    have hπ : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp
    ring
  · rw [hper]
    norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_52
