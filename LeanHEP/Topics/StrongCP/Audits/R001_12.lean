/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.RotorAndChiralEFT

/-!
# Blind Adversarial Audit Witness for `R001-12` (Reviewing `T001-12`)

Certifies `LeanHEP.Topics.StrongCP.chiral_potential_global_min_at_aligned_xi` by proving:
1. **Non-vacuity & non-degeneracy (`r001_12_nonvacuity_and_strict_separation`):**
   On strictly positive parameters `(f_pi, B0, m_u, m_d, lam, θbar) = (1, 2, 3, 5, 7, 2π)`,
   the aligned vacuum `(-π, -π)` satisfies the theorem hypotheses, attains the global minimum `-30`,
   and is strictly below the misaligned point `(0, 0)` where `V = 2`.
2. **Necessity of `ξ = -θbar` alignment (`r001_12_misaligned_xi_counterexample`):**
   When `ξ = 0` instead of `-θbar` (at `θbar = π` and unit positive couplings),
   `(-θbar / 2, -θbar / 2)` is strictly *not* a global minimum (`V(-π/2, -π/2) = 0 > -2 = V(0, 0)`),
   confirming the hypothesis `ξ = -θbar` is essential and non-trivial.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_12

/-- Concrete non-vacuity and strict non-degeneracy witness for
`chiral_potential_global_min_at_aligned_xi` at strictly positive couplings. -/
theorem r001_12_nonvacuity_and_strict_separation :
    (∀ φ_u φ_d : ℝ,
      (-30 : ℝ) ≤
        chiralCondensatePotential 1 2 3 5 7 (2 * Real.pi) (-(2 * Real.pi)) φ_u φ_d) ∧
    chiralCondensatePotential 1 2 3 5 7 (2 * Real.pi) (-(2 * Real.pi))
        (-(2 * Real.pi) / 2) (-(2 * Real.pi) / 2) <
      chiralCondensatePotential 1 2 3 5 7 (2 * Real.pi) (-(2 * Real.pi)) 0 0 := by
  have hmin :=
    (chiral_potential_global_min_at_aligned_xi 1 2 3 5 7 (2 * Real.pi)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hval_min :
      chiralCondensatePotential 1 2 3 5 7 (2 * Real.pi) (-(2 * Real.pi))
        (-(2 * Real.pi) / 2) (-(2 * Real.pi) / 2) = -30 := by
    unfold chiralCondensatePotential
    have h1 : 2 * Real.pi / 2 + -(2 * Real.pi) / 2 = 0 := by ring
    have h2 : -(2 * Real.pi) - -(2 * Real.pi) / 2 - -(2 * Real.pi) / 2 = 0 := by ring
    rw [h1, h2, Real.cos_zero]
    norm_num
  have hval_zero :
      chiralCondensatePotential 1 2 3 5 7 (2 * Real.pi) (-(2 * Real.pi)) 0 0 = 2 := by
    unfold chiralCondensatePotential
    have h1 : 2 * Real.pi / 2 + 0 = Real.pi := by ring
    have h2 : -(2 * Real.pi) - 0 - 0 = -(2 * Real.pi) := by ring
    rw [h1, h2, Real.cos_pi, Real.cos_neg, Real.cos_two_pi]
    norm_num
  refine ⟨?_, ?_⟩
  · intro φ_u φ_d
    rw [← hval_min]
    exact hmin φ_u φ_d
  · rw [hval_min, hval_zero]
    norm_num

/-- Sanity check confirming `ξ = -θbar` is essential: at `ξ = 0`, `θbar = π`, and unit couplings,
`(-θbar / 2, -θbar / 2)` is strictly higher in energy than `(0, 0)`. -/
theorem r001_12_misaligned_xi_counterexample :
    chiralCondensatePotential 1 1 1 1 1 Real.pi 0 0 0 <
      chiralCondensatePotential 1 1 1 1 1 Real.pi 0 (-Real.pi / 2) (-Real.pi / 2) := by
  unfold chiralCondensatePotential
  have h1 : Real.pi / 2 + 0 = Real.pi / 2 := by ring
  have h2 : (0 : ℝ) - 0 - 0 = 0 := by ring
  have h3 : Real.pi / 2 + -Real.pi / 2 = 0 := by ring
  have h4 : (0 : ℝ) - -Real.pi / 2 - -Real.pi / 2 = Real.pi := by ring
  rw [h1, h2, h3, h4, Real.cos_pi_div_two, Real.cos_zero, Real.cos_pi]
  norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_12
