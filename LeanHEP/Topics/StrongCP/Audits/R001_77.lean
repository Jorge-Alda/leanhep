/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_77

/-!
# R001-77. Concrete constrained, ring, and two-angle witnesses

Signed-By: @philip-soerensen-physics | model: mistral-5-flash | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_77

open Complex
open LeanHEP.Topics.StrongCP.CommonBlochAngle
open LeanHEP.Topics.StrongCP.LatticeParity
open LeanHEP.Topics.StrongCP.WindingParity

noncomputable section

/-- At `a = 0` and `γ = π/2`, the constrained problem has a nonzero solution
with energy `disp 1 1 0 (π/2)`, although `γ ≠ a`. -/
theorem constrained_solution_example :
    Real.pi / 2 ≠ 0 ∧ ∃ ψ : ℤ → ℂ, ψ ≠ 0 ∧ transL (Real.pi / 2) ψ = ψ ∧
      hopL 1 1 0 ψ = (disp 1 1 0 (Real.pi / 2) : ℂ) • ψ := by
  refine ⟨by positivity, ?_⟩
  have h := (constrained_spectrum 1 1 0 (Real.pi / 2)).1
    (disp 1 1 0 (Real.pi / 2))
  exact h.mpr rfl

/-- On `M = 4`, `k = 1` has angle `π/2 ∉ πℤ`; the parity-even mixture is a
nonzero energy eigenvector but not a shift eigenvector. -/
theorem ring_mixture_example :
    waveR (1 : ZMod 4) + waveR (-1) ≠ 0 ∧
      hopR 4 1 1 0 (waveR (1 : ZMod 4) + waveR (-1)) =
        (disp 1 1 0 (ringAngle (1 : ZMod 4)) : ℂ) •
          (waveR (1 : ZMod 4) + waveR (-1)) ∧
      reflR 4 (waveR (1 : ZMod 4) + waveR (-1)) =
        waveR (1 : ZMod 4) + waveR (-1) ∧
      ¬ ∃ c : ℂ, shiftR 4 (waveR (1 : ZMod 4) + waveR (-1)) =
        c • (waveR (1 : ZMod 4) + waveR (-1)) := by
  have hk : ¬ ∃ m : ℤ, ringAngle (1 : ZMod 4) = m * Real.pi := by
    rintro ⟨m, hm⟩
    have hfrac : (1 / 2 : ℝ) = (m : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      have hval : (1 : ZMod 4).val = 1 := by decide
      simp only [ringAngle] at hm
      rw [hval] at hm
      linear_combination hm
    have hm2 : (2 * m : ℤ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * (m : ℝ) = 1 by linarith)
    omega
  exact ring_even_mixture (M := 4) 1 1 0 ⟨0, by norm_num⟩ 1 hk

/-- Differently ordered diagonal gauge-winding and spatial-translation shifts with parity
`swapOp`; no parameter-independent distinctness is asserted. -/
abbrev gaugeUnitary (α : ℝ) := doublet α
abbrev translationUnitary (β : ℝ) := diagOp ![phase (-β), phase β]

/-- An explicit two-unitary model with differently ordered diagonal shifts: they commute,
have the model structure with parity, and share `e₀` with independent angles. -/
theorem gauge_translation_model (α β : ℝ) :
    Model LinearMap.id (gaugeUnitary α) swapOp ∧
      Model LinearMap.id (translationUnitary β) swapOp ∧
      (∀ x, gaugeUnitary α (translationUnitary β x) =
        translationUnitary β (gaugeUnitary α x)) ∧
      gaugeUnitary α e0 = phase α • e0 ∧
      translationUnitary β e0 = phase (-β) • e0 := by
  have htrans : Model LinearMap.id (translationUnitary β) swapOp := by
    simpa only [translationUnitary, doublet, neg_neg] using (degenerate_model (-β))
  refine ⟨degenerate_model α, htrans, ?_, ?_⟩
  · intro x
    ext i
    simp [gaugeUnitary, translationUnitary, doublet, diagOp_apply]
    ring
  · have h := (independent_angles α (-β)).2.2.2.2.2.2.2.2
    refine ⟨h.1, ?_⟩
    simpa only [translationUnitary, doublet, neg_neg] using h.2

/-- Definite ordinary parity at `0` and at `π`. -/
theorem definite_parity_at_zero_and_pi :
    (∃ c : ℂ, reflL (wave 0) = c • wave 0) ∧
      ∃ c : ℂ, reflL (wave Real.pi) = c • wave Real.pi := by
  constructor
  · exact (wave_definite_iff 0).mpr ⟨0, by norm_num⟩
  · exact (wave_definite_iff Real.pi).mpr ⟨1, by norm_num⟩

/-- At `b ∉ πℤ`, the waves `wave b` and `wave (-b)` are distinct but have
the same energy at `a = 0` and at `a = π`. No parameter-dependent crossing is claimed. -/
theorem degenerate_levels_at_zero_and_pi {b : ℝ} (hb : ¬ ∃ k : ℤ, b = k * Real.pi) :
    disp 1 1 0 b = disp 1 1 0 (-b) ∧
      disp 1 1 Real.pi b = disp 1 1 Real.pi (-b) ∧
      wave b ≠ wave (-b) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [disp]
  · simp [disp, Real.cos_sub_pi, Real.cos_neg]
  · intro h
    have h1 := congrFun h 1
    simp only [wave, Int.cast_one, mul_one, neg_neg] at h1
    exact hb ((phase_real_iff b).mp h1.symm)

/-- The `γ`-form of `disp_eq_min_iff`. For a constrained state, `trans_fixed_iff`
identifies the sector variable with `γ`; no constraint is assumed in this theorem itself. -/
theorem constrained_min_iff (ε t a γ : ℝ) (ht : 0 < t) :
    disp ε t a γ = ε - 2 * t ↔ ∃ k : ℤ, γ = a + k * (2 * Real.pi) :=
  disp_eq_min_iff ε t a γ ht

/-- The minimum at `b = a` and a distinct value at `b = π/2`. -/
theorem minimum_example :
    disp 1 1 0 0 = -1 ∧ disp 1 1 0 (Real.pi / 2) = 1 := by
  norm_num [disp, Real.cos_zero, Real.cos_pi_div_two]

/-- A second constrained example at `a = π/4`, `γ = π/2`, with `γ ≠ a` and
energy `disp 1 1 (π/4) (π/2) = 1 - √2`. -/
theorem constrained_solution_example_pi_four :
    Real.pi / 2 ≠ Real.pi / 4 ∧
      disp 1 1 (Real.pi / 4) (Real.pi / 2) = 1 - Real.sqrt 2 ∧
      ∃ ψ : ℤ → ℂ, ψ ≠ 0 ∧ transL (Real.pi / 2) ψ = ψ ∧
        hopL 1 1 (Real.pi / 4) ψ = (disp 1 1 (Real.pi / 4) (Real.pi / 2) : ℂ) • ψ := by
  refine ⟨ne_of_gt (by linarith [Real.pi_pos]), ?_, ?_⟩
  · have hsub : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    simp [disp, hsub, Real.cos_pi_div_four]
    ring
  · have h := (constrained_spectrum 1 1 (Real.pi / 4) (Real.pi / 2)).1
      (disp 1 1 (Real.pi / 4) (Real.pi / 2))
    exact h.mpr rfl

end

end LeanHEP.Topics.StrongCP.Audits.R001_77
