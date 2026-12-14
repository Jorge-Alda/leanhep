/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.PhysicalParityEigenstates

/-!
# Blind Adversarial Audit Witness for `R001-20` (Reviewing `T001-20`)

`T001-20` (`track: proof`) supplies the `sorry`-free proof of `hidden_parity_eigenvalue`
in `LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean`. This file certifies
`T001-20` by exercising `hidden_parity_eigenvalue` across four regimes:

1. **Both eigenvalue branches realized (`r001_20_both_branches_realized`):**
   On `Config = ℤ` (`intData`: `winding n = n`, `parity n = -n`, `largeGaugeRep n = n + 1`),
   both `+exp(i θeff)` and `-exp(i θeff)` are non-vacuously realized by explicit nonzero
   eigenstates for every `θeff : ℝ`, and `hidden_parity_eigenvalue` extracts `σ = 1` and
   `σ = -1` respectively.
2. **Branch distinctness & exclusion of `z = 0` (`r001_20_branches_distinct_and_nonzero`):**
   For every `θeff : ℝ`, `+exp(i θeff) ≠ -exp(i θeff)`, and `hidden_parity_eigenvalue` rules
   out `z = 0` as an eigenvalue for any `d` and `Ψ`.
3. **Load-bearing `Ψ ≠ 0` hypothesis (`r001_20_nonzero_hypothesis_necessary`):**
   `Ψ = 0` satisfies the pointwise eigenvalue equation for `z = 0` (which is not `±exp(i θeff)`),
   while `HiddenParityEigenstate d θeff 0 z` is unconditionally `False`.
4. **Special angles & π-periodicity of the allowed spectrum (`r001_20_special_angles`):**
   At `θeff = 0` and `θeff = π`, `hidden_parity_eigenvalue` constrains any eigenvalue to
   `z = 1 ∨ z = -1`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_20

open LeanHEP.Topics.StrongCP

noncomputable section

/-- Discrete canonical gauge-parity model on `Config = ℤ`. -/
def intData : CanonicalGaugeParityData ℤ where
  parity n := -n
  winding n := (n : ℝ)
  largeGaugeRep n := n + 1
  winding_shift n := by push_cast; ring
  winding_parity n := by push_cast; ring
  rep_parity_involutive n := by ring

/-- Even (`σ = +1`) eigenstate on `ℤ`: `Ψ₊(n) = exp(i θ_eff n)`. -/
def evenZ (θeff : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (θeff : ℂ) * (n : ℂ))

/-- Odd (`σ = -1`) two-point eigenstate on `ℤ` supported on `{0, 1}` (swapped by `n ↦ 1 - n`). -/
def oddZ (θeff : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (θeff : ℂ) * (n : ℂ)) *
    if n = 0 then (1 : ℂ) else if n = 1 then (-1 : ℂ) else 0

/-- Both branches `+exp(i θeff)` and `-exp(i θeff)` of `hidden_parity_eigenvalue` are
non-vacuously realized for every `θeff : ℝ`, and `hidden_parity_eigenvalue` recovers
`σ = 1` and `σ = -1` respectively. -/
theorem r001_20_both_branches_realized (θeff : ℝ) :
    HiddenParityEigenstate intData θeff (evenZ θeff) (Complex.exp (Complex.I * (θeff : ℂ))) ∧
      HiddenParityEigenstate intData θeff (oddZ θeff) (-Complex.exp (Complex.I * (θeff : ℂ))) ∧
      (∀ z, HiddenParityEigenstate intData θeff (evenZ θeff) z →
        ∃ σ, (σ = 1 ∨ σ = -1) ∧ z = σ * Complex.exp (Complex.I * (θeff : ℂ))) := by
  have hEvenNe : evenZ θeff ≠ 0 := by
    intro h0
    have h := congrFun h0 (0 : ℤ)
    simp [evenZ] at h
  have hEvenEq : ∀ n : ℤ,
      hiddenParityOp intData θeff (evenZ θeff) n =
        Complex.exp (Complex.I * (θeff : ℂ)) * evenZ θeff n := by
    intro n
    unfold hiddenParityOp evenZ intData
    dsimp only
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hOddNe : oddZ θeff ≠ 0 := by
    intro h0
    have h := congrFun h0 (0 : ℤ)
    simp [oddZ] at h
  have hOddEq : ∀ n : ℤ,
      hiddenParityOp intData θeff (oddZ θeff) n =
        -Complex.exp (Complex.I * (θeff : ℂ)) * oddZ θeff n := by
    intro n
    unfold hiddenParityOp oddZ intData
    dsimp only
    have hexp :
        Complex.exp (2 * Complex.I * (θeff : ℂ) * ((n : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (θeff : ℂ) * ((-n + 1 : ℤ) : ℂ)) =
          Complex.exp (Complex.I * (θeff : ℂ)) *
            Complex.exp (Complex.I * (θeff : ℂ) * (n : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← mul_assoc, hexp]
    by_cases h0 : n = 0
    · subst h0; norm_num
    · by_cases h1 : n = 1
      · subst h1; norm_num
      · have h0' : -n + 1 ≠ 0 := by omega
        have h1' : -n + 1 ≠ 1 := by omega
        simp [h0, h1, h0', h1']
  exact ⟨⟨hEvenNe, hEvenEq⟩, ⟨hOddNe, hOddEq⟩,
    fun z hz => hidden_parity_eigenvalue intData θeff (evenZ θeff) z hz⟩

/-- The two eigenvalue branches never coincide, and `z = 0` is never an eigenvalue of
`hiddenParityOp` (derived directly from `hidden_parity_eigenvalue`). -/
theorem r001_20_branches_distinct_and_nonzero {Config : Type*}
    (d : CanonicalGaugeParityData Config) (θeff : ℝ) (Ψ : Config → ℂ) :
    Complex.exp (Complex.I * (θeff : ℂ)) ≠ -Complex.exp (Complex.I * (θeff : ℂ)) ∧
      ¬ HiddenParityEigenstate d θeff Ψ 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h2 : (2 : ℂ) * Complex.exp (Complex.I * (θeff : ℂ)) = 0 := by
      linear_combination h
    exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _) h2
  · intro h0
    obtain ⟨σ, hσ, hz⟩ := hidden_parity_eigenvalue d θeff Ψ 0 h0
    rcases hσ with rfl | rfl
    · rw [one_mul] at hz
      exact Complex.exp_ne_zero _ hz.symm
    · rw [neg_one_mul] at hz
      exact neg_ne_zero.mpr (Complex.exp_ne_zero _) hz.symm

/-- Load-bearing `Ψ ≠ 0` check: `Ψ = 0` satisfies the pointwise eigenvalue equation for `z = 0`
(which violates the `±exp(i θeff)` form), while `HiddenParityEigenstate` rejects `Ψ = 0`. -/
theorem r001_20_nonzero_hypothesis_necessary {Config : Type*}
    (d : CanonicalGaugeParityData Config) (θeff : ℝ) (z : ℂ) :
    (∀ A, hiddenParityOp d θeff 0 A = 0 * (0 : Config → ℂ) A) ∧
      ¬ HiddenParityEigenstate d θeff 0 z := by
  refine ⟨fun A => by simp [hiddenParityOp], fun h => h.1 rfl⟩

/-- Special-angle & π-periodicity check: at `θeff = 0` and `θeff = π`, `hidden_parity_eigenvalue`
forces any eigenvalue `z` to lie in `{1, -1}`. -/
theorem r001_20_special_angles {Config : Type*}
    (d : CanonicalGaugeParityData Config) (Ψ : Config → ℂ) (z : ℂ) :
    (HiddenParityEigenstate d 0 Ψ z → z = 1 ∨ z = -1) ∧
      (HiddenParityEigenstate d Real.pi Ψ z → z = 1 ∨ z = -1) := by
  constructor
  · intro h
    obtain ⟨σ, hσ, hz⟩ := hidden_parity_eigenvalue d 0 Ψ z h
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hz
    rwa [hz]
  · intro h
    obtain ⟨σ, hσ, hz⟩ := hidden_parity_eigenvalue d Real.pi Ψ z h
    have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]
      exact Complex.exp_pi_mul_I
    rw [hexp] at hz
    rcases hσ with rfl | rfl
    · right; simpa using hz
    · left; simpa using hz

end

end LeanHEP.Topics.StrongCP.Audits.R001_20
