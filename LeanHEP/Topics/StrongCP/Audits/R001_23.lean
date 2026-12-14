/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.PhysicalParityEigenstates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Blind Adversarial Audit Witness for `R001-23` (Reviewing `T001-23`)

`T001-23` (`track: proof`) supplies the `sorry`-free proof of `parity_symmetry_physical`
in `LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean`. This file certifies
`T001-23` by exercising `parity_symmetry_physical` across three regimes:

1. **Non-vacuity on an odd physical eigenstate (`r001_23_nonvacuous_odd_physical`):**
   On `Config = ℝ` (`realData`), `sinPsi θeff x = exp(i θeff x) * sin(2π x)` is nonzero,
   `U`-invariant in the primed basis, and satisfies `parity_symmetry_physical` with `σ = -1`
   for every `θeff : ℝ`, with a nonzero phase-twisted parity value at `x = 1/4`.
2. **Non-involutive parity accommodated (`r001_23_no_involution_needed`):**
   On `Config = ℤ × Fin 3` (`cycle3Data`, where `parity` is a 3-cycle, hence not involutive),
   a `U`-invariant hidden-parity eigenstate still satisfies all three conclusions of
   `parity_symmetry_physical` with `σ = 1`.
3. **Load-bearing `hGauge` hypothesis (`r001_23_hGauge_load_bearing`):**
   On `Config = ℤ` (`intData`), the non-`U`-invariant two-point odd eigenstate `twoPointOdd θeff`
   (`σ = -1`) satisfies `HiddenParityEigenstate`, yet both `Ψ'(P n) = (-1) * Ψ'(n)` and
   `Ψ(P n) = (-1) * exp(-2 i θeff n) * Ψ(n)` fail at `n = 1`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_23

open LeanHEP.Topics.StrongCP

noncomputable section

/-- Canonical gauge-parity model on `Config = ℝ`. -/
def realData : CanonicalGaugeParityData ℝ where
  parity x := -x
  winding x := x
  largeGaugeRep x := x + 1
  winding_shift _ := rfl
  winding_parity _ := rfl
  rep_parity_involutive x := by ring

/-- Odd (`σ = -1`) `U`-invariant physical wave functional on `ℝ`. -/
def sinPsi (θeff : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θeff : ℂ) * (x : ℂ)) * (Real.sin (2 * Real.pi * x) : ℂ)

lemma primed_sinPsi (θeff x : ℝ) :
    primedWaveFunctional realData θeff (sinPsi θeff) x = (Real.sin (2 * Real.pi * x) : ℂ) := by
  unfold primedWaveFunctional sinPsi realData
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  have h0 : -Complex.I * (θeff : ℂ) * (x : ℂ) + Complex.I * (θeff : ℂ) * (x : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_mul]

/-- Non-vacuity witness (`σ = -1`): `sinPsi θeff` satisfies all three conclusions of
`parity_symmetry_physical` for every `θeff : ℝ`, with a nonzero phase-twisted parity value
at `x = 1/4`. -/
theorem r001_23_nonvacuous_odd_physical (θeff : ℝ) :
    sinPsi θeff (-(1 / 4 : ℝ)) =
        (-1 : ℂ) * Complex.exp (-2 * Complex.I * (θeff : ℂ) * ((1 / 4 : ℝ) : ℂ)) *
          sinPsi θeff (1 / 4 : ℝ) ∧
      sinPsi θeff (1 / 4 : ℝ) ≠ 0 := by
  have hquarter : sinPsi θeff (1 / 4 : ℝ) ≠ 0 := by
    unfold sinPsi
    have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
      have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two]
    rw [hsin, Complex.ofReal_one, mul_one]
    exact Complex.exp_ne_zero _
  have hne : sinPsi θeff ≠ 0 := fun h0 => hquarter (congrFun h0 (1 / 4 : ℝ))
  have hU : ∀ x : ℝ,
      primedWaveFunctional realData θeff (sinPsi θeff) (realData.largeGaugeRep x) =
        primedWaveFunctional realData θeff (sinPsi θeff) x := by
    intro x
    rw [primed_sinPsi, primed_sinPsi]
    change (Real.sin (2 * Real.pi * (x + 1)) : ℂ) = (Real.sin (2 * Real.pi * x) : ℂ)
    have hper : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
    rw [hper, Real.sin_add_two_pi]
  have heig : HiddenParityEigenstate realData θeff (sinPsi θeff)
      ((-1 : ℂ) * Complex.exp (Complex.I * (θeff : ℂ))) := by
    refine ⟨hne, fun x => ?_⟩
    rw [hidden_parity_in_primed_basis, primed_sinPsi]
    change Complex.exp (Complex.I * (θeff : ℂ)) *
        Complex.exp (Complex.I * (θeff : ℂ) * (x : ℂ)) *
        (Real.sin (2 * Real.pi * (-x + 1)) : ℂ) =
      (-1 : ℂ) * Complex.exp (Complex.I * (θeff : ℂ)) * sinPsi θeff x
    have harg : 2 * Real.pi * (-x + 1) = -(2 * Real.pi * x) + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi, Real.sin_neg, Complex.ofReal_neg]
    unfold sinPsi; ring
  have hphys := parity_symmetry_physical realData θeff (sinPsi θeff) (-1 : ℂ) heig hU
  exact ⟨by simpa [realData] using hphys.2.2 (1 / 4 : ℝ), hquarter⟩

/-- Model on `ℤ × Fin 3` with non-involutive 3-cycle parity. -/
def cycle3Data : CanonicalGaugeParityData (ℤ × Fin 3) where
  parity p := (-p.1, p.2 + 1)
  winding p := (p.1 : ℝ)
  largeGaugeRep p := (p.1 + 1, p.2 - 1)
  winding_shift p := by push_cast; ring
  winding_parity p := by push_cast; ring
  rep_parity_involutive p := by
    rcases p with ⟨n, k⟩
    apply Prod.ext
    · dsimp; ring
    · dsimp; fin_cases k <;> decide

/-- `U`-invariant plane-wave state on `ℤ × Fin 3`. -/
def cycle3ConstPsi (θeff : ℝ) (p : ℤ × Fin 3) : ℂ :=
  Complex.exp (Complex.I * (θeff : ℂ) * (p.1 : ℂ))

/-- Non-involutive parity is accommodated by `parity_symmetry_physical`. -/
theorem r001_23_no_involution_needed (θeff : ℝ) :
    ¬ Function.Involutive cycle3Data.parity ∧
      (∀ p, cycle3ConstPsi θeff (cycle3Data.parity p) =
        (1 : ℂ) * Complex.exp (-2 * Complex.I * (θeff : ℂ) * (cycle3Data.winding p : ℂ)) *
          cycle3ConstPsi θeff p) := by
  have hnotinv : ¬ Function.Involutive cycle3Data.parity := by
    intro h
    have h0 := congrArg Prod.snd (h (0, 0))
    change ((0 : Fin 3) + 1) + 1 = (0 : Fin 3) at h0
    revert h0; decide
  have hne : cycle3ConstPsi θeff ≠ 0 := by
    intro h0
    have h := congrFun h0 (0, 0)
    simp [cycle3ConstPsi] at h
  have hU : ∀ p,
      primedWaveFunctional cycle3Data θeff (cycle3ConstPsi θeff) (cycle3Data.largeGaugeRep p) =
        primedWaveFunctional cycle3Data θeff (cycle3ConstPsi θeff) p := by
    intro ⟨n, k⟩
    unfold primedWaveFunctional cycle3ConstPsi cycle3Data
    dsimp only
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have heig : HiddenParityEigenstate cycle3Data θeff (cycle3ConstPsi θeff)
      ((1 : ℂ) * Complex.exp (Complex.I * (θeff : ℂ))) := by
    refine ⟨hne, fun ⟨n, k⟩ => ?_⟩
    unfold hiddenParityOp cycle3ConstPsi cycle3Data
    dsimp only
    rw [one_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  exact ⟨hnotinv, (parity_symmetry_physical cycle3Data θeff (cycle3ConstPsi θeff) 1 heig hU).2.2⟩

/-- Discrete model on `Config = ℤ`. -/
def intData : CanonicalGaugeParityData ℤ where
  parity n := -n
  winding n := (n : ℝ)
  largeGaugeRep n := n + 1
  winding_shift n := by push_cast; ring
  winding_parity n := by push_cast; ring
  rep_parity_involutive n := by ring

/-- Non-`U`-invariant two-point odd eigenstate on `ℤ`. -/
def twoPointOdd (θeff : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (θeff : ℂ) * (n : ℂ)) *
    if n = 0 then (1 : ℂ) else if n = 1 then (-1 : ℂ) else 0

/-- Load-bearing `hGauge`: `twoPointOdd θeff` satisfies `HiddenParityEigenstate` with
`σ = -1`, yet fails both ordinary parity conclusions of `parity_symmetry_physical` at `n = 1`. -/
theorem r001_23_hGauge_load_bearing (θeff : ℝ) :
    HiddenParityEigenstate intData θeff (twoPointOdd θeff)
        ((-1 : ℂ) * Complex.exp (Complex.I * (θeff : ℂ))) ∧
      twoPointOdd θeff (intData.parity 1) ≠
        (-1 : ℂ) * Complex.exp (-2 * Complex.I * (θeff : ℂ) * (intData.winding 1 : ℂ)) *
          twoPointOdd θeff 1 := by
  have hne : twoPointOdd θeff ≠ 0 := by
    intro h0
    have h := congrFun h0 (0 : ℤ)
    simp [twoPointOdd] at h
  have heig : HiddenParityEigenstate intData θeff (twoPointOdd θeff)
      ((-1 : ℂ) * Complex.exp (Complex.I * (θeff : ℂ))) := by
    refine ⟨hne, fun n => ?_⟩
    unfold hiddenParityOp twoPointOdd intData
    dsimp only
    have hexp :
        Complex.exp (2 * Complex.I * (θeff : ℂ) * ((n : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (θeff : ℂ) * ((-n + 1 : ℤ) : ℂ)) =
          Complex.exp (Complex.I * (θeff : ℂ)) *
            Complex.exp (Complex.I * (θeff : ℂ) * (n : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← mul_assoc, hexp]
    by_cases h0 : n = 0
    · subst h0; norm_num
    · by_cases h1 : n = 1
      · subst h1; norm_num
      · have h0' : -n + 1 ≠ 0 := by omega
        have h1' : -n + 1 ≠ 1 := by omega
        simp [h0, h1, h0', h1']
  refine ⟨heig, ?_⟩
  unfold twoPointOdd intData
  dsimp only
  simp [Complex.exp_ne_zero]

end

end LeanHEP.Topics.StrongCP.Audits.R001_23
