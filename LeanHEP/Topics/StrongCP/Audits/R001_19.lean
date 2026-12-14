/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.PhysicalParityEigenstates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Blind Adversarial Audit Witness for `R001-19` (Reviewing `T001-19`)

`T001-19` (`track: proof`) supplies the `sorry`-free proof of `hidden_parity_in_primed_basis`
in `LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean`. This file certifies
`T001-19` by exercising `hidden_parity_in_primed_basis` across four regimes:

1. **Non-vacuity with an odd-parity (`σ = -1`) physical eigenstate (`r001_19_odd_eigenstate_witness`):**
   On `Config = ℝ` with `winding = id`, `parity = (- ·)`, `largeGaugeRep = (· + 1)`, the
   wave functional `oddPsi θeff x = exp(i θeff x) * sin(2π x)` is nonzero at `x = 1/4`,
   satisfies `U`-invariance in the primed basis, and is an odd (`σ = -1`) hidden-parity
   eigenstate via `hidden_parity_in_primed_basis` for every `θeff : ℝ`.
2. **Root-of-unity angle & non-integer winding (`r001_19_root_of_unity_noninteger_winding`):**
   At `θeff = 2π/3` and non-integer winding `x = 1/4`, `hiddenParityOp` is nonzero and
   matches `-exp(i 2π/3) * oddPsi (2π/3) (1/4)`.
3. **Zero-angle limit (`r001_19_zero_theta_reduces`):**
   At `θeff = 0`, `hidden_parity_in_primed_basis` reduces cleanly to
   `hiddenParityOp d 0 Ψ A = Ψ (d.largeGaugeRep (d.parity A))`.
4. **Consistency with `hiddenParityOp_sq` (`r001_19_primed_basis_recovers_sq`):**
   Iterating `hidden_parity_in_primed_basis` twice reproduces the `exp(2 i θeff)` eigenvalue
   factor of `hiddenParityOp_sq`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_19

open LeanHEP.Topics.StrongCP

noncomputable section

/-- Canonical gauge-parity model on `Config = ℝ` with `W[x] = x`, `P(x) = -x`, `U(x) = x + 1`. -/
def realLineData : CanonicalGaugeParityData ℝ where
  parity x := -x
  winding x := x
  largeGaugeRep x := x + 1
  winding_shift _ := rfl
  winding_parity _ := rfl
  rep_parity_involutive x := by ring

/-- Odd-parity physical wave functional `Ψ(x) = exp(i θ_eff x) * sin(2π x)`. -/
def oddPsi (θeff : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θeff : ℂ) * (x : ℂ)) * (Real.sin (2 * Real.pi * x) : ℂ)

lemma primed_oddPsi (θeff x : ℝ) :
    primedWaveFunctional realLineData θeff (oddPsi θeff) x =
      (Real.sin (2 * Real.pi * x) : ℂ) := by
  unfold primedWaveFunctional oddPsi realLineData
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : -Complex.I * (θeff : ℂ) * (x : ℂ) + Complex.I * (θeff : ℂ) * (x : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

lemma oddPsi_quarter_ne_zero (θeff : ℝ) : oddPsi θeff (1 / 4 : ℝ) ≠ 0 := by
  unfold oddPsi
  have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
    have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
  rw [hsin, Complex.ofReal_one, mul_one]
  exact Complex.exp_ne_zero _

/-- Non-vacuity witness (`σ = -1`): for every `θeff : ℝ`, `oddPsi θeff` is nonzero,
its primed functional is `U`-invariant, and `hidden_parity_in_primed_basis` establishes
that it is a hidden-parity eigenstate with eigenvalue `-exp(i θeff)`. -/
theorem r001_19_odd_eigenstate_witness (θeff : ℝ) :
    HiddenParityEigenstate realLineData θeff (oddPsi θeff)
        (-Complex.exp (Complex.I * (θeff : ℂ))) ∧
      (∀ x : ℝ, primedWaveFunctional realLineData θeff (oddPsi θeff) (realLineData.largeGaugeRep x) =
        primedWaveFunctional realLineData θeff (oddPsi θeff) x) := by
  have hne : oddPsi θeff ≠ 0 := by
    intro h0
    exact oddPsi_quarter_ne_zero θeff (congrFun h0 (1 / 4 : ℝ))
  have hU : ∀ x : ℝ,
      primedWaveFunctional realLineData θeff (oddPsi θeff) (realLineData.largeGaugeRep x) =
        primedWaveFunctional realLineData θeff (oddPsi θeff) x := by
    intro x
    rw [primed_oddPsi, primed_oddPsi]
    change (Real.sin (2 * Real.pi * (x + 1)) : ℂ) = (Real.sin (2 * Real.pi * x) : ℂ)
    have hper : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
    rw [hper, Real.sin_add_two_pi]
  have heig : ∀ x : ℝ,
      hiddenParityOp realLineData θeff (oddPsi θeff) x =
        -Complex.exp (Complex.I * (θeff : ℂ)) * oddPsi θeff x := by
    intro x
    rw [hidden_parity_in_primed_basis, primed_oddPsi]
    change Complex.exp (Complex.I * (θeff : ℂ)) *
        Complex.exp (Complex.I * (θeff : ℂ) * (x : ℂ)) *
        (Real.sin (2 * Real.pi * (-x + 1)) : ℂ) =
      -Complex.exp (Complex.I * (θeff : ℂ)) * oddPsi θeff x
    have harg : 2 * Real.pi * (-x + 1) = -(2 * Real.pi * x) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi, Real.sin_neg, Complex.ofReal_neg]
    unfold oddPsi
    ring
  exact ⟨⟨hne, heig⟩, hU⟩

/-- Concrete root-of-unity & non-integer winding evaluation at `θeff = 2π/3`, `x = 1/4`:
the hidden-parity image is nonzero and equals `-exp(i 2π/3) * oddPsi (2π/3) (1/4)`. -/
theorem r001_19_root_of_unity_noninteger_winding :
    hiddenParityOp realLineData (2 * Real.pi / 3) (oddPsi (2 * Real.pi / 3)) (1 / 4 : ℝ) =
        -Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
          oddPsi (2 * Real.pi / 3) (1 / 4 : ℝ) ∧
      hiddenParityOp realLineData (2 * Real.pi / 3) (oddPsi (2 * Real.pi / 3)) (1 / 4 : ℝ) ≠ 0 := by
  have heq := (r001_19_odd_eigenstate_witness (2 * Real.pi / 3)).1.2 (1 / 4 : ℝ)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_ne_zero (neg_ne_zero.mpr (Complex.exp_ne_zero _))
    (oddPsi_quarter_ne_zero (2 * Real.pi / 3))

/-- Zero-angle specialization: at `θeff = 0`, `hidden_parity_in_primed_basis` reduces cleanly
to `Ψ (U A^P)` with no degeneracy. -/
theorem r001_19_zero_theta_reduces {Config : Type*}
    (d : CanonicalGaugeParityData Config) (Ψ : Config → ℂ) (A : Config) :
    hiddenParityOp d 0 Ψ A = Ψ (d.largeGaugeRep (d.parity A)) := by
  rw [hidden_parity_in_primed_basis]
  unfold primedWaveFunctional
  simp

/-- Two-step consistency: applying `hidden_parity_in_primed_basis` followed by
`primedWaveFunctional` recovers `exp(2 i θeff) * Ψ A`. -/
theorem r001_19_primed_basis_recovers_sq {Config : Type*}
    (d : CanonicalGaugeParityData Config) (θeff : ℝ) (Ψ : Config → ℂ) (A : Config) :
    hiddenParityOp d θeff (hiddenParityOp d θeff Ψ) A =
      Complex.exp (2 * Complex.I * (θeff : ℂ)) * Ψ A := by
  rw [hidden_parity_in_primed_basis]
  unfold primedWaveFunctional
  rw [hidden_parity_in_primed_basis]
  unfold primedWaveFunctional
  rw [d.rep_parity_involutive, winding_largeGaugeRep_parity]
  simp only [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end

end LeanHEP.Topics.StrongCP.Audits.R001_19
