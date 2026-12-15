/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_50

/-!
# Adversarial Review Witness for R001-50 (`T001-50`)

Concrete non-vacuity and incompatibility witnesses on `Smooth = C^∞(ℝ, ℂ)`:
1. At `t = κ = π / 3` and `c = 1`, `phase (π / 3)` is nonzero, satisfies `Bloch (π / 3)`
   and the primed derivative constraint, and `twist 1` shifts its Bloch angle to `π / 3 + 1`.
2. At `t = 0`, `κ = π` (`κ - t ∉ 2πℤ`), no nonzero smooth function satisfies both
   `Bloch 0` and `D (twist (-π) f) = 0`.

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_50

open LeanHEP.Topics.StrongCP.MomentumShift.RealLine

/-- Concrete non-vacuity witness at `t = κ = π / 3`, `c = 1`. -/
theorem witness_bloch_phase_nontrivial :
    phase (Real.pi / 3) ≠ 0 ∧
      Bloch (Real.pi / 3) (phase (Real.pi / 3)) ∧
      D (twist (-(Real.pi / 3)) (phase (Real.pi / 3))) = 0 ∧
      Bloch (Real.pi / 3 + 1) (twist 1 (phase (Real.pi / 3))) := by
  obtain ⟨hne, hbloch, _, hD, _⟩ := phase_solution (Real.pi / 3)
  exact ⟨hne, hbloch, hD, (bloch_twist_iff (Real.pi / 3) 1 (phase (Real.pi / 3))).mpr hbloch⟩

/-- Concrete incompatibility witness at `t = 0`, `κ = π`: no nonzero smooth solution exists. -/
theorem witness_incompatible_angle_no_solution :
    ¬ ∃ f : Smooth, f ≠ 0 ∧ Bloch 0 f ∧ D (twist (-Real.pi) f) = 0 := by
  rw [exists_nonzero_iff]
  rintro ⟨n, hn⟩
  have h1 : Real.pi * (1 - 2 * (n : ℝ)) = 0 := by linarith
  have h2 : (1 - 2 * (n : ℝ)) = 0 := (mul_eq_zero.mp h1).resolve_left Real.pi_ne_zero
  have h3 : (1 - 2 * n : ℤ) = 0 := by exact_mod_cast h2
  omega

end LeanHEP.Topics.StrongCP.Audits.R001_50
