/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_77

/-!
# R-F001-77. Certification witnesses for F001-77 (`second_phase_iff`, scope & boundary checks)

Witnesses non-vacuity and boundary behavior of the `F001-77` additions and scope corrections:
1. `second_phase_iff` at `v = 0` (arbitrary mismatched angles) and `v = e0 ≠ 0` (matching and
   mismatched angles, plus the degenerate `c = 0` case).
2. `twist_definite_iff` at `b - a = 0 ∈ πℤ` (eigenvector) vs `b - a = -π/4 ∉ πℤ` (not eigenvector).
3. Finite-ring boundedness (`Continuous (hopR M ε t a)` via finite dimensionality) and the
   smallest non-vacuous ring size `M = 3, k = 1` (`ringAngle 1 = 2π/3 ∉ πℤ`), contrasted with
   `M = 2` where every `k : ZMod 2` has `ringAngle k ∈ πℤ`.

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_77

open Complex
open LeanHEP.Topics.StrongCP.CommonBlochAngle
open LeanHEP.Topics.StrongCP.LatticeParity
open LeanHEP.Topics.StrongCP.WindingParity

noncomputable section

/-- Zero vector satisfies both eigenvalue equations for proportional operators even when
`phase β ≠ c * phase α` (witnessing the `v = 0` branch of `second_phase_iff`). -/
theorem second_phase_zero_branch :
    doublet 0 (0 : E2) = phase 0 • (0 : E2) ∧
      ((1 : ℂ) • doublet 0) (0 : E2) = phase (Real.pi / 2) • (0 : E2) ∧
      phase (Real.pi / 2) ≠ (1 : ℂ) * phase 0 := by
  have h1 : doublet 0 (0 : E2) = phase 0 • (0 : E2) := by simp
  have h2 : ((1 : ℂ) • doublet 0) (0 : E2) = phase (Real.pi / 2) • (0 : E2) := by
    exact (second_phase_iff (U₁ := doublet 0) (U₂ := (1 : ℂ) • doublet 0)
      (c := 1) (fun _ => rfl) (α := 0) (β := Real.pi / 2) h1).mpr (Or.inl rfl)
  refine ⟨h1, h2, ?_⟩
  intro hEq
  rw [one_mul, phase_zero, phase, Complex.exp_eq_one_iff] at hEq
  rcases hEq with ⟨n, hn⟩
  have hre : (Real.pi / 2 : ℝ) = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re] using this
  have hdiv : (1 : ℝ) = 4 * (n : ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have hint : (4 * n : ℤ) = 1 := by exact_mod_cast hdiv.symm
  omega

/-- Nonzero vector `e0 : E2` witnesses both the true (`β = α + γ`) and false (`c = 0`)
cases of the nonzero branch of `second_phase_iff`. -/
theorem second_phase_nonzero_and_zero_scalar (α γ : ℝ) :
    (phase γ • doublet α) e0 = phase (α + γ) • e0 ∧
      ¬ ((0 : ℂ) • doublet α) e0 = phase γ • e0 := by
  have h1 : doublet α e0 = phase α • e0 := doublet_e0 α
  have he0 : (e0 : E2) ≠ 0 := by
    intro h
    have := congrArg (fun y : E2 => y 0) h
    simp [e0] at this
  constructor
  · exact (second_phase_iff (U₁ := doublet α) (U₂ := phase γ • doublet α)
      (c := phase γ) (fun _ => rfl) h1).mpr
      (Or.inr (by rw [phase_add, mul_comm]))
  · intro h0
    rcases (second_phase_iff (U₁ := doublet α) (U₂ := (0 : ℂ) • doublet α)
      (c := 0) (fun _ => rfl) h1).mp h0 with hz | hph
    · exact he0 hz
    · rw [zero_mul] at hph
      exact phase_ne γ hph

/-- Concrete witness for `twist_definite_iff`: `wave (π/4)` is an eigenvector of
`twistL (π/4)`, while `wave 0` is not. -/
theorem twist_definite_witness :
    (∃ c : ℂ, twistL (Real.pi / 4) (wave (Real.pi / 4)) = c • wave (Real.pi / 4)) ∧
      ¬ (∃ c : ℂ, twistL (Real.pi / 4) (wave 0) = c • wave 0) := by
  constructor
  · exact (twist_definite_iff (Real.pi / 4) (Real.pi / 4)).mpr ⟨0, by ring⟩
  · intro h
    obtain ⟨k, hk⟩ := (twist_definite_iff (Real.pi / 4) 0).mp h
    have hdiv : (-1 : ℝ) = 4 * (k : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    have hint : (4 * k : ℤ) = -1 := by exact_mod_cast hdiv.symm
    omega

/-- On every finite ring `Chain M` (`M ≥ 1`), `hopR M ε t a` is a continuous (bounded)
linear operator because `Chain M` is finite-dimensional. -/
theorem hopR_continuous (M : ℕ) [NeZero M] (ε t a : ℝ) :
    Continuous (hopR M ε t a) :=
  LinearMap.continuous_of_finiteDimensional (hopR M ε t a)

/-- Smallest non-vacuous ring witness (`M = 3`, `k = 1`, angle `2π/3 ∉ πℤ`):
`ring_even_mixture` holds non-vacuously at `M = 3`. -/
theorem ring_three_nonvacuous :
    waveR (1 : ZMod 3) + waveR (-1) ≠ 0 ∧
      hopR 3 1 1 0 (waveR (1 : ZMod 3) + waveR (-1)) =
        (disp 1 1 0 (ringAngle (1 : ZMod 3)) : ℂ) • (waveR (1 : ZMod 3) + waveR (-1)) ∧
      reflR 3 (waveR (1 : ZMod 3) + waveR (-1)) = waveR (1 : ZMod 3) + waveR (-1) ∧
      ¬ ∃ c : ℂ, shiftR 3 (waveR (1 : ZMod 3) + waveR (-1)) =
        c • (waveR (1 : ZMod 3) + waveR (-1)) := by
  have hk : ¬ ∃ m : ℤ, ringAngle (1 : ZMod 3) = m * Real.pi := by
    rintro ⟨m, hm⟩
    have hval : (1 : ZMod 3).val = 1 := by decide
    simp only [ringAngle, hval] at hm
    have hdiv : (2 : ℝ) = 3 * (m : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    have hint : (3 * m : ℤ) = 2 := by exact_mod_cast hdiv.symm
    omega
  exact ring_even_mixture (M := 3) 1 1 0 ⟨0, by norm_num⟩ 1 hk

/-- Boundary check at `M = 2`: every `k : ZMod 2` has `ringAngle k ∈ πℤ`, so the
`hk : ¬ ∃ m, ringAngle k = m * π` hypothesis of `ring_partner` / `ring_even_mixture`
is vacuous for `M = 2`. -/
theorem ring_two_all_real_angles (k : ZMod 2) : ∃ m : ℤ, ringAngle k = m * Real.pi := by
  have hk : k.val = 0 ∨ k.val = 1 := by
    have hlt := k.val_lt
    omega
  rcases hk with h0 | h1
  · refine ⟨0, ?_⟩
    simp [ringAngle, h0]
  · refine ⟨1, ?_⟩
    simp [ringAngle, h1]

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_77
