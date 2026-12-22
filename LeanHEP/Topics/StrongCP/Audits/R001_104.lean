/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_104

/-!
# Concrete witnesses and boundary checks for three-flavour CP-odd couplings

R001-104, auditing T001-104 for Ai:2020ptm (`CPlimits.tex` L1626–1697,
`Ai:2020ptm#EQ-29`, `#EQ-30`, `#EQ-31`, `#CLAIM-05`).
Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.

We verify a concrete positive-mass finite-`k` linear solution (`m = ![1, 2, 2]`, `k = 1`,
`q = 3/10`), compute the explicit nonzero common weight `√2 / 2` and two-pion cubic value
`3 √2 / 2` at the global minimum `φ = (π/4, π/4, π/4)` for `f = B₀ = mᵢ = 1`, `α = 0`,
`ξ = π`, `λ = 1/2`, and `(z, η, η', p) = (1, √3, 0, I)`, exhibit a massless-flavour
stationary point (`f = B₀ = 1`, `λ = 1/2`, `m = ![0, 1, 1]`, `ξ = π/2`, `α = 0`,
`φ = ![π/2, 0, 0]`) with `common = 0` and `sin(ξ + ∑ α) = 1 ≠ 0` (confirming `∀ i, m i ≠ 0`
is required in `input_sine_zero`), verify the constant vector nucleon rephasing for unitary
`W` (`Wᴴ * W = 1`) that restores `Φ` from `P = W Φ W†` in `bilin`, and check the Lean
`a / 0 = 0` guard necessities at `m = ![0, 1, 1]` (`reduced_eq`) and `m = ![1, 1, 1], k = 0, q = 1`
(`finite_correction`).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_104

noncomputable section

open LeanHEP.Topics.StrongCP.Extensions.T001_96
open LeanHEP.Topics.StrongCP.Extensions.T001_104
open LeanHEP.Topics.StrongCP.ChiralProjectors
open Matrix
open scoped Kronecker

/-- Concrete positive-mass, finite-`k` non-vacuity witness for `reduced`, `response`,
`linear_solution`, and `constrained_error` at `m = ![1, 2, 2]`, `k = 1`, `q = 3/10`. -/
theorem witness_linear_finite_k :
    let m : Triple := ![1, 2, 2]
    let φ : Triple := ![1 / 10, 1 / 20, 1 / 20]
    inverseSum m = 2 ∧
    reduced m = 1 / 2 ∧
    response m 1 (3 / 10) = 1 / 10 ∧
    (∀ i, m i * φ i = 1 * (3 / 10 - ∑ j, φ j)) ∧
    reduced m * (3 / 10) - response m 1 (3 / 10) = 1 / 20 := by
  intro m φ
  have hinv : inverseSum m = 2 := by
    simp [inverseSum, m, Fin.sum_univ_three]
    norm_num
  have hred : reduced m = 1 / 2 := by
    simp [reduced, hinv]
  have hresp : response m 1 (3 / 10) = 1 / 10 := by
    rw [response, hinv]
    norm_num
  have hsol : ∀ i, m i * φ i = 1 * (3 / 10 - ∑ j, φ j) := by
    have hm : ∀ i, 0 < m i := fun i => by fin_cases i <;> norm_num [m]
    refine (linear_solution hm (show (0 : ℝ) ≤ 1 by norm_num) (3 / 10) φ).mpr ?_
    intro i
    rw [hresp]
    fin_cases i <;> norm_num [m, φ]
  refine ⟨hinv, hred, hresp, hsol, ?_⟩
  rw [hred, hresp]
  norm_num

/-- Explicit nonzero common weight and two-pion cubic evaluation at the global diagonal
minimum `φ = (π/4, π/4, π/4)` of `shiftedPotential 1 1 (1/2) π 1 0` (from `pi_quarter_min`),
with neutral pion `z = 1`, charged pion `p = I`, `η = √3`, `η' = 0`. -/
theorem witness_pi_quarter_explicit :
    let φ : Triple := fun _ => Real.pi / 4
    common 1 1 (1 / 2) Real.pi 0 φ = Real.sqrt 2 / 2 ∧
    pionCubic 1 1 Real.pi (fun _ => 1) 0 φ 1 (Real.sqrt 3) 0 Complex.I = 3 * Real.sqrt 2 / 2 := by
  intro φ
  have h3 : Real.pi + (∑ i : Fin 3, (0 : Triple) i) - ∑ i : Fin 3, φ i = Real.pi / 4 := by
    simp [φ]
    ring
  have hc : common 1 1 (1 / 2) Real.pi 0 φ = Real.sqrt 2 / 2 := by
    unfold common strength
    rw [h3, Real.sin_pi_div_four]
    norm_num
  have hs : ∀ i, (1 : Triple) i * Real.sin (φ i) = Real.sqrt 2 / 2 := by
    intro i
    simp [φ, Real.sin_pi_div_four]
  refine ⟨hc, ?_⟩
  rw [pionCubic_stationary 1 1 Real.pi one_pos (fun _ => 1) 0 φ (Real.sqrt 2 / 2) hs]
  simp [Complex.normSq_I]
  ring

/-- Concrete massless-flavour stationary witness (`f = B₀ = 1`, `λ = 1/2`, `m = ![0, 1, 1]`,
`ξ = π/2`, `α = 0`, `φ = ![π/2, 0, 0]`): exact stationarity holds with `common = 0` even
though `sin(ξ + ∑ α) = 1 ≠ 0`, confirming `∀ i, m i ≠ 0` is essential in `input_sine_zero`. -/
theorem witness_massless_nonzero_input_sine :
    let m : Triple := ![0, 1, 1]
    let φ : Triple := ![Real.pi / 2, 0, 0]
    (∀ i, deriv (fun s => shiftedPotential 1 1 (1 / 2) (Real.pi / 2) m 0
      (Function.update φ i s)) (φ i) = 0) ∧
    common 1 1 (1 / 2) (Real.pi / 2) 0 φ = 0 ∧
    Real.sin (Real.pi / 2 + ∑ i : Fin 3, (0 : Triple) i) = 1 := by
  intro m φ
  have hsum : ∑ i : Fin 3, φ i = Real.pi / 2 := by
    simp [φ, Fin.sum_univ_three]
  have hc : common 1 1 (1 / 2) (Real.pi / 2) 0 φ = 0 := by
    unfold common strength
    simp [hsum]
  refine ⟨(exact_stationarity one_pos one_pos (1 / 2) (Real.pi / 2) m 0 φ).mpr ?_, hc, ?_⟩
  · intro i
    rw [hc]
    fin_cases i <;> simp [m, φ]
  · simp

/-- Constant vector rephasing of the nucleon bilinear: for unitary `W`, setting
`P = W Φ W†` and `𝒩 = (I₄ ⊗ W) 𝒩'` gives `𝒩̄ (I₄ ⊗ P) 𝒩 = 𝒩'̄ (I₄ ⊗ Φ) 𝒩'`,
confirming the working-copy remark in `audit-Ai-2020ptm.md`. -/
theorem witness_nucleon_vector_rephasing (W Φ : Matrix (Fin 3) (Fin 3) ℂ) (hW : Wᴴ * W = 1)
    (N' : Fin 4 × Fin 3 → ℂ) :
    let P := W * Φ * Wᴴ
    let N := ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ W) *ᵥ N'
    bilin (metric G4) ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ P) N =
      bilin (metric G4) ((1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ Φ) N' := by
  intro P N
  have hG4 : G4 * G4 = 1 := weyl_hypotheses.2.2.2.2.2.1
  have hPW : Wᴴ * P * W = Φ := by
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, Matrix.mul_one]
  rw [bilin_mulVec (metric_sq hG4)]
  refine congrArg (fun K => bilin (metric G4) K N') ?_
  simp only [metric, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hG4, hPW]

/-- Lean `a / 0 = 0` boundary checks: `reduced ![0, 1, 1] = 1/2` whereas the cleared-denominator
formula of `reduced_eq` gives `0` (so `∀ i, m i ≠ 0` is required and `0 < m i` cannot be
weakened to `0 ≤ m i`), and at `m = ![1, 1, 1]`, `k = 0`, `q = 1`, `response ![1, 1, 1] 0 1 = 0`
whereas the RHS of `finite_correction` evaluates to `1/3` (so `k ≠ 0` is required and `0 < k`
cannot be weakened to `0 ≤ k`). -/
theorem witness_degenerate_guards :
    (reduced ![0, 1, 1] = 1 / 2 ∧
      ((0 : ℝ) * 1 * 1 / (0 * 1 + 1 * 1 + 1 * 0)) = 0) ∧
    (response ![1, 1, 1] 0 1 = 0 ∧
      reduced ![1, 1, 1] * 1 / (1 + reduced ![1, 1, 1] / 0) = 1 / 3) := by
  have h1 : inverseSum ![0, 1, 1] = 2 := by
    simp [inverseSum, Fin.sum_univ_three]
    norm_num
  have h2 : inverseSum ![1, 1, 1] = 3 := by
    simp [inverseSum, Fin.sum_univ_three]
    norm_num
  refine ⟨⟨?_, by norm_num⟩, ⟨?_, ?_⟩⟩
  · simp [reduced, h1]
  · simp [response]
  · simp [reduced, h2]

end
end LeanHEP.Topics.StrongCP.Audits.R001_104
