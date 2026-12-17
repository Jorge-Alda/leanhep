/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_67

/-!
# Blind Adversarial Review Witness for T001-67 (`R001-67`)

Concrete generic-angle, `θ = 0` simple vs. degenerate-mixed, hidden vs. ordinary parity,
and `ℤ`-winding wave witnesses certifying
`LeanHEP.Topics.StrongCP.WindingParity` (`T001-67`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_67

open LeanHEP.Topics.StrongCP.WindingParity
open LeanHEP.Topics.StrongCP.CommonBlochAngle
open scoped InnerProductSpace

noncomputable section

lemma half_pi_not_int_mul_pi : ¬ ∃ n : ℤ, Real.pi / 2 = n * Real.pi := by
  rintro ⟨n, hn⟩
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2 : (1 : ℝ) = 2 * (n : ℝ) := by
    apply mul_right_cancel₀ hpi
    linarith
  have h2z : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-- Generic-angle witness at `θ = π / 2`: `e0` fails ordinary `swapOp` parity and has
orthogonal partner `e1 = swapOp e0` in the opposite winding sector. -/
theorem generic_angle_orthogonal_partner_witness :
    ¬ Definite swapOp e0 ∧ swapOp e0 = e1 ∧
    doublet (Real.pi / 2) e1 = phase (-(Real.pi / 2)) • e1 ∧
    ⟪e0, e1⟫_ℂ = 0 := by
  have hg := generic_pair (Real.pi / 2) half_pi_not_int_mul_pi
  exact ⟨hg.2.2.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.1, hg.2.2.2.2.2.2⟩

/-- At `θ = 0 ∈ πℤ`, contrasting simple `Hdiag` (where `e0` has definite `+1` parity under
`Ushift`) against degenerate `H = id` (where `e0` has indefinite parity under `swapOp` and
both `+1` and `-1` parity eigenvectors exist in the joint eigenspace). -/
theorem theta_zero_simple_vs_mixed_witness :
    (Definite Ushift e0 ∧ Ushift e0 = e0 ∧ Ushift e1 = -e1) ∧
    (¬ Definite swapOp e0 ∧
      (∃ z : E2, z ≠ 0 ∧ (LinearMap.id : E2 →ₗ[ℂ] E2) z = (1 : ℂ) • z ∧ doublet 0 z = phase 0 • z ∧ swapOp z = z) ∧
      (∃ z : E2, z ≠ 0 ∧ (LinearMap.id : E2 →ₗ[ℂ] E2) z = (1 : ℂ) • z ∧ doublet 0 z = phase 0 • z ∧ swapOp z = -z)) := by
  have h0 : ∃ n : ℤ, (0 : ℝ) = n * Real.pi := ⟨0, by simp⟩
  have hs := fixed_simple 0 h0
  have hm := fixed_mixed 0 h0
  exact ⟨⟨⟨1, by simpa using hs.2.2.2.2.1⟩, hs.2.2.2.2.1, hs.2.2.2.2.2⟩,
    ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩⟩

/-- Hidden vs. ordinary parity contrast at `θ = π / 2`: `e0` fails ordinary `swapOp` parity
but has definite parity under the untwisted commuting symmetry `Ushift`. -/
theorem hidden_vs_ordinary_parity_witness :
    Model Hdiag (doublet (Real.pi / 2)) swapOp ∧ ¬ Definite swapOp e0 ∧
    Model Hdiag (untwist (doublet (Real.pi / 2)) (Real.pi / 2)) Ushift ∧
    Definite Ushift e0 := by
  have h := hidden_example
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Concrete `ℤ`-winding wave contrast: `n ↦ phase (θ * n)` is parity-definite at `θ = π`
and not parity-definite at `θ = π / 2`. -/
theorem winding_wave_contrast_witness :
    (¬ ∃ c : ℂ, ∀ n : ℤ, phase (Real.pi / 2 * (-n : ℤ)) = c * phase (Real.pi / 2 * (n : ℤ))) ∧
    (∃ c : ℂ, ∀ n : ℤ, phase (Real.pi * (-n : ℤ)) = c * phase (Real.pi * (n : ℤ))) := by
  constructor
  · rw [(winding_wave (Real.pi / 2)).2.2]
    exact half_pi_not_int_mul_pi
  · rw [(winding_wave Real.pi).2.2]
    exact ⟨1, by simp⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_67
