/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_66

/-!
# Blind Adversarial Review Witness for T001-66 (`R001-66`)

Concrete non-vacuity, distinct-phase Dirichlet vs. full-domain contrast, `2π`-periodicity,
and `ZMod 2` orthogonality witnesses certifying
`LeanHEP.Topics.StrongCP.BlochBoundary` (`T001-66`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_66

open scoped ComplexConjugate
open LeanHEP.Topics.StrongCP.BlochBoundary

noncomputable section

lemma phase_zero : phase 0 = 1 := by
  simp [phase]

lemma phase_pi : phase Real.pi = -1 := by
  simp [phase, Complex.exp_pi_mul_I]

lemma phase_two_pi : phase (2 * Real.pi) = 1 := by
  simp only [phase, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact Complex.exp_two_pi_mul_I

/-- Concrete distinct-phase witness (`L = 1, θ = 0, φ = π`): full Bloch domains fail mutual
symmetry, whereas nonzero Dirichlet states with `u'(0) = v'(0) = 1` still satisfy symmetry. -/
theorem distinct_phase_contrast_witness :
    (¬ ∀ u v : State 1, Bloch 0 u → Bloch Real.pi v →
      pairing 1 u.u (H v) = pairing 1 (H u) v.u) ∧
    (∃ u v : State 1, Bloch 0 u ∧ Bloch Real.pi v ∧ u.d 0 = 1 ∧ v.d 0 = 1 ∧
      pairing 1 u.u (H v) = pairing 1 (H u) v.u) := by
  constructor
  · rw [full_domains one_pos, phase_zero, phase_pi]
    norm_num
  · exact uncoupled one_pos 0 Real.pi

/-- Modulo-`2π` phase equality witness (`L = 1, θ = 0, φ = 2π`): distinct real angles with
equal Bloch phase have mutually symmetric full domains. -/
theorem equal_phase_mod_two_pi_witness :
    (0 : ℝ) ≠ 2 * Real.pi ∧
    ∀ u v : State 1, Bloch 0 u → Bloch (2 * Real.pi) v →
      pairing 1 u.u (H v) = pairing 1 (H u) v.u := by
  refine ⟨by linarith [Real.pi_pos], ?_⟩
  exact (full_domains one_pos 0 (2 * Real.pi)).mpr (by rw [phase_zero, phase_two_pi])

/-- Concrete `ZMod 2` orthogonality witness at `θ = 0, φ = π`: self-pairing equals `2`
and cross-pairing equals `0`. -/
theorem cyclic_chain_two_site_witness :
    (∑ j : ZMod 2, conj (wave 0 j) * wave 0 j = (2 : ℂ)) ∧
    (∑ j : ZMod 2, conj (wave 0 j) * wave Real.pi j = 0) := by
  have h0 : phase 0 ^ 2 = 1 := by rw [phase_zero]; norm_num
  have hpi : phase Real.pi ^ 2 = 1 := by rw [phase_pi]; norm_num
  constructor
  · simpa using orthogonality (M := 2) h0 h0
  · have hne : phase 0 ≠ phase Real.pi := by rw [phase_zero, phase_pi]; norm_num
    simpa [hne] using orthogonality (M := 2) h0 hpi

end

end LeanHEP.Topics.StrongCP.Audits.R001_66
