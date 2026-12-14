/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.PhysicalParityEigenstates

/-!
# Blind Adversarial Audit Witness for `R001-22` (Reviewing `T001-22`)

`T001-22` (`track: proof`) supplies the `sorry`-free proof of `parity_general`
in `LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean`. This file certifies
`T001-22` by exercising `parity_general` across three regimes:

1. **Non-vacuity & unit-offset verification (`r001_22_nonvacuous_unit_offset`):**
   On `Config = ℤ` (`intData`), the non-`U`-invariant odd eigenstate `twoPointOdd θeff`
   (`σ = -1`) satisfies `parity_general`, and at `n = 0` its parity value matches
   `-exp(-i θeff) * twoPointOdd θeff 1` (nonzero, directly witnessing the `1 + 2 W[A]` offset).
2. **Non-integer winding at root-of-unity angle (`r001_22_noninteger_winding_root_of_unity`):**
   On `Config = ℝ` (`realData`), `evenR (2π/3)` satisfies `parity_general` at `x = 1/4`
   with nonzero values on both sides.
3. **Load-bearing `hP : Function.Involutive d.parity` (`r001_22_hP_load_bearing`):**
   On `Config = ℤ × Fin 3` (`cycle3Data`), `cycle3Psi θeff` is a `HiddenParityEigenstate`
   with eigenvalue `1 * exp(i θeff)`, yet the conclusion of `parity_general` fails at `(0, 2)`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_22

open LeanHEP.Topics.StrongCP

noncomputable section

/-- Discrete canonical gauge-parity model on `Config = ℤ` with involutive parity. -/
def intData : CanonicalGaugeParityData ℤ where
  parity n := -n
  winding n := (n : ℝ)
  largeGaugeRep n := n + 1
  winding_shift n := by push_cast; ring
  winding_parity n := by push_cast; ring
  rep_parity_involutive n := by ring

/-- Non-`U`-invariant odd (`σ = -1`) two-point eigenstate on `ℤ` supported on `{0, 1}`. -/
def twoPointOdd (θeff : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (Complex.I * (θeff : ℂ) * (n : ℂ)) *
    if n = 0 then (1 : ℂ) else if n = 1 then (-1 : ℂ) else 0

/-- Non-vacuity and unit-offset check: `parity_general` applies to `twoPointOdd θeff`
(`σ = -1`) for every `θeff : ℝ`, and at `n = 0` gives the nonzero identity
`Ψ(0) = -exp(-i θeff) * Ψ(1)`. -/
theorem r001_22_nonvacuous_unit_offset (θeff : ℝ) :
    twoPointOdd θeff 0 =
        (-1 : ℂ) * Complex.exp (-Complex.I * (θeff : ℂ) * (1 + 2 * (0 : ℂ))) *
          twoPointOdd θeff 1 ∧
      twoPointOdd θeff 0 ≠ 0 := by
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
  have hgen := parity_general intData θeff (twoPointOdd θeff) neg_neg (-1 : ℂ) heig 0
  refine ⟨?_, ?_⟩
  · simpa [intData] using hgen
  · simp [twoPointOdd]

/-- Canonical gauge-parity model on `Config = ℝ`. -/
def realData : CanonicalGaugeParityData ℝ where
  parity x := -x
  winding x := x
  largeGaugeRep x := x + 1
  winding_shift _ := rfl
  winding_parity _ := rfl
  rep_parity_involutive x := by ring

/-- Even (`σ = +1`) plane-wave eigenstate on `ℝ`. -/
def evenR (θeff : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (θeff : ℂ) * (x : ℂ))

/-- Non-integer winding `x = 1/4` at root-of-unity angle `θeff = 2π/3` via `parity_general`. -/
theorem r001_22_noninteger_winding_root_of_unity :
    let θ := 2 * Real.pi / 3
    evenR θ (-(1 / 4 : ℝ)) =
        (1 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) * (1 + 2 * ((1 / 4 : ℝ) : ℂ))) *
          evenR θ (1 / 4 + 1 : ℝ) ∧
      evenR θ (-(1 / 4 : ℝ)) ≠ 0 := by
  intro θ
  have hne : evenR θ ≠ 0 := by
    intro h0
    have h := congrFun h0 (0 : ℝ)
    simp [evenR] at h
  have heig : HiddenParityEigenstate realData θ (evenR θ)
      ((1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    refine ⟨hne, fun x => ?_⟩
    unfold hiddenParityOp evenR realData
    dsimp only
    rw [one_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hgen := parity_general realData θ (evenR θ) neg_neg (1 : ℂ) heig (1 / 4 : ℝ)
  refine ⟨by simpa [realData] using hgen, ?_⟩
  exact Complex.exp_ne_zero _

/-- Counterexample model on `ℤ × Fin 3` with non-involutive 3-cycle parity. -/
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

/-- Nonzero hidden-parity eigenstate on `ℤ × Fin 3` supported on `k = 0`. -/
def cycle3Psi (θeff : ℝ) (p : ℤ × Fin 3) : ℂ :=
  if p.2 = 0 then Complex.exp (Complex.I * (θeff : ℂ) * (p.1 : ℂ)) else 0

/-- Load-bearing `hP`: `cycle3Psi θeff` is a `HiddenParityEigenstate` with eigenvalue
`1 * exp(i θeff)`, yet the conclusion of `parity_general` fails at `(0, 2)`. -/
theorem r001_22_hP_load_bearing (θeff : ℝ) :
    HiddenParityEigenstate cycle3Data θeff (cycle3Psi θeff)
        ((1 : ℂ) * Complex.exp (Complex.I * (θeff : ℂ))) ∧
      cycle3Psi θeff (cycle3Data.parity (0, 2)) ≠
        (1 : ℂ) * Complex.exp (-Complex.I * (θeff : ℂ) *
            (1 + 2 * (cycle3Data.winding (0, 2) : ℂ))) *
          cycle3Psi θeff (cycle3Data.largeGaugeRep (0, 2)) := by
  have hne : cycle3Psi θeff ≠ 0 := by
    intro h0
    have h := congrFun h0 (0, 0)
    simp [cycle3Psi] at h
  have heig : HiddenParityEigenstate cycle3Data θeff (cycle3Psi θeff)
      ((1 : ℂ) * Complex.exp (Complex.I * (θeff : ℂ))) := by
    refine ⟨hne, fun ⟨n, k⟩ => ?_⟩
    unfold hiddenParityOp cycle3Psi cycle3Data
    dsimp only
    have hk : k + 1 - 1 = k := by fin_cases k <;> decide
    simp only [hk]
    by_cases h0 : k = 0
    · simp only [h0, ↓reduceIte, one_mul]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    · simp [h0]
  refine ⟨heig, ?_⟩
  unfold cycle3Psi cycle3Data
  dsimp only
  have h21 : (2 : Fin 3) + 1 = 0 := by decide
  simp [h21]

end

end LeanHEP.Topics.StrongCP.Audits.R001_22
