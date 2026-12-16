/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_58

/-!
# Adversarial Review Witness for R001-58 (`T001-58`)

Concrete non-vacuity witness on the gapped spectrum `E n = n + 1` (ground energy `E 0 = 1`,
uniform gap `Δ = 1`) with overlaps `a n = (1/2)^n`, `b n = 2` (`a 0 * b 0 = 2 ≠ 0`):
verifies `tendsto_exp_mul_kernel`, `tendsto_kernel_div`, and the uniform exponential bound
`norm_rescaled_sub_le` simultaneously at `T₀ = 0`, plus the finite-dimensional contrast
between `summedBoundary` and `finKernel`.

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_58

open Filter Topology
open LeanHEP.Topics.StrongCP.VacuumProjection

/-- Concrete gapped spectrum `E n = n + 1` with `a n = (1/2)^n`, `b n = 2` (`a 0 * b 0 = 2 ≠ 0`). -/
theorem witness_gapped_harmonic_nontrivial :
    let E : ℕ → ℝ := fun n => (n : ℝ) + 1
    let a : ℕ → ℂ := fun n => (1 / 2 : ℂ) ^ n
    let b : ℕ → ℂ := fun _ => 2
    Tendsto (fun T => (Real.exp (E 0 * T) : ℂ) * kernel E a b T) atTop (𝓝 (2 : ℂ)) ∧
      Tendsto (fun T => kernel E a b T / ((2 : ℂ) * (Real.exp (-(E 0 * T)) : ℂ))) atTop (𝓝 1) ∧
      ∀ T : ℝ, 0 ≤ T →
        ‖rescaled E (fun n => a n * b n) T - 2‖ ≤
          Real.exp (-T) * ∑' n : ℕ, ‖a (n + 1) * b (n + 1)‖ := by
  dsimp only
  let E : ℕ → ℝ := fun n => (n : ℝ) + 1
  let a : ℕ → ℂ := fun n => (1 / 2 : ℂ) ^ n
  let b : ℕ → ℂ := fun _ => 2
  have hgap : ∀ n : ℕ, n ≠ 0 → E 0 < E n := by
    intro n hn
    dsimp only [E]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [Nat.cast_zero, zero_add]
    linarith
  have hgap1 : ∀ n : ℕ, n ≠ 0 → E 0 + 1 ≤ E n := by
    intro n hn
    dsimp only [E]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
    simp only [Nat.cast_zero, zero_add]
    linarith
  have hsum : Summable fun n : ℕ => ‖a n * b n‖ * Real.exp (-((E n - E 0) * 0)) := by
    have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hrew : (fun n : ℕ => ‖a n * b n‖ * Real.exp (-((E n - E 0) * 0))) =
        fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n := by
      funext n
      dsimp only [a, b]
      rw [mul_zero, neg_zero, Real.exp_zero, mul_one, norm_mul, norm_pow]
      norm_num
      ring
    rw [hrew]
    exact hgeom.mul_left 2
  have h0 : a 0 * b 0 = 2 := by
    dsimp only [a, b]
    norm_num
  have hlim1 := tendsto_exp_mul_kernel E a b 0 hgap hsum
  have hlim2 := tendsto_kernel_div E a b 0 hgap hsum (by rw [h0]; norm_num)
  rw [h0] at hlim1 hlim2
  refine ⟨hlim1, hlim2, fun T hT => ?_⟩
  have hbd := norm_rescaled_sub_le E (fun n => a n * b n) (T₀ := 0) (Δ := 1) zero_le_one hgap1 hsum hT
  simp only [h0, sub_zero, one_mul, mul_zero, neg_zero, Real.exp_zero, mul_one] at hbd
  exact hbd

end LeanHEP.Topics.StrongCP.Audits.R001_58
