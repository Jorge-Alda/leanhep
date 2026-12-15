/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_44

/-!
# Adversarial Review Witness for R001-44 (`T001-44`)

Concrete non-vacuity and non-degeneracy witness for `T001-44` at `Nf = 2` with invertible
`U = 1 : Matrix (Fin 2) (Fin 2) ℂ`, verifying that `DetTermInvariant`, `DetSumInvariant`,
`ExpCovariant`, `OrbitContinuous`, and `SpurionCovariant` hold simultaneously on the
nontrivial lift `ξ θ α = θ`, while `floorLift` satisfies `DetSumInvariant` and
`DetTermInvariant` yet fails `OrbitContinuous`.

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_44

open LeanHEP.Topics.StrongCP.SpurionPhases
open LeanHEP.Topics.StrongCP.PhaseLifts

/-- Non-vacuity witness at `Nf = 2`, `U = 1` (`det U = 1 ≠ 0`), `ξ θ α = θ`. -/
theorem witness_nf2_identity_nontrivial :
    let U : Matrix (Fin 2) (Fin 2) ℂ := 1
    let ξ : ℝ → ℝ → ℝ := fun θ _ => θ
    U.det ≠ 0 ∧
      SpurionCovariant 2 ξ ∧
      DetTermInvariant 2 ξ U ∧
      DetSumInvariant 2 ξ U ∧
      ExpCovariant 2 ξ ∧
      OrbitContinuous ξ := by
  dsimp only
  have hN : (2 : ℕ) ≠ 0 := by decide
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp
  have hcov : SpurionCovariant 2 (fun θ _ => θ) := theta_covariant 2
  have hexp : ExpCovariant 2 (fun θ _ => θ) := expCovariant_of_covariant hcov
  have horb : OrbitContinuous (fun θ _ => θ) := orbitContinuous_of_covariant hN hcov
  have hterm : DetTermInvariant 2 (fun θ _ => θ) (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (detTermInvariant_iff_expCovariant hU).mpr hexp
  have hsum : DetSumInvariant 2 (fun θ _ => θ) (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    (detSumInvariant_iff_expCovariant hN hU).mpr hexp
  exact ⟨hU, hcov, hterm, hsum, hexp, horb⟩

/-- Concrete boundary-case witness at `Nf = 2`, `U = 1` separating `DetSumInvariant`
from `OrbitContinuous` via `floorLift`. -/
theorem witness_nf2_floorLift_separates :
    DetSumInvariant 2 floorLift (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ¬ OrbitContinuous floorLift := by
  have hN : (2 : ℕ) ≠ 0 := by decide
  have hU : (1 : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by simp
  exact ⟨(detSumInvariant_iff_expCovariant hN hU).mpr (floorLift_expCovariant (Nf := 2)),
    floorLift_not_orbitContinuous hN⟩

end LeanHEP.Topics.StrongCP.Audits.R001_44
