/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_49

/-!
# Adversarial Review Witness for R001-49 (`T001-49`)

Concrete non-vacuity witness on `PowerSeries ℂ` with `D = derivative`, `W = X`, `c = 3`,
`E = exp(3 i X)` (unit), `a = 5`, `V = X`, `Ψ = X^2`, verifying `IsPhase`,
`conj_matching_square`, and a nonzero constant coefficient `-10 ≠ 0`.

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_49

open Complex PowerSeries
open LeanHEP.Topics.StrongCP.MomentumShift

/-- Non-vacuity witness on `PowerSeries ℂ` at `W = X`, `c = 3`, `a = 5`, `V = X`, `Ψ = X^2`. -/
theorem witness_powerSeries_matching_square :
    let D := derivative (R := ℂ)
    let E : (PowerSeries ℂ)ˣ := (isUnit_expAX (I * 3)).unit
    IsPhase D X 3 E ∧
      (↑E⁻¹ : PowerSeries ℂ) *
          ((5 : ℂ) • momentumSquare D X 3 ((E : PowerSeries ℂ) * (X * X)) +
            X * ((E : PowerSeries ℂ) * (X * X))) =
        (5 : ℂ) • (-D (D (X * X))) + X * (X * X) ∧
      constantCoeff ((5 : ℂ) • (-D (D (X * X))) + X * (X * X)) = -10 := by
  dsimp only
  set E : (PowerSeries ℂ)ˣ := (isUnit_expAX (I * 3)).unit
  have hE : IsPhase (derivative (R := ℂ)) X 3 E := by
    change derivative (R := ℂ) (expAX (I * 3)) = (I * 3) • (derivative (R := ℂ) X * expAX (I * 3))
    rw [derivative_expAX, derivative_X, one_mul]
  have hconj := conj_matching_square hE (5 : ℂ) X (X * X)
  have hcoeff :
      constantCoeff ((5 : ℂ) • (-derivative (R := ℂ) (derivative (R := ℂ) (X * X))) + X * (X * X)) =
        -10 := by
    simp [Derivation.leibniz, smul_eq_mul, constantCoeff_smul]
    norm_num
  exact ⟨hE, hconj, hcoeff⟩

end LeanHEP.Topics.StrongCP.Audits.R001_49
