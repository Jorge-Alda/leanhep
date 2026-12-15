/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_53

/-!
# Adversarial Review Witness for R001-53 (`T001-53`)

Concrete non-vacuity witness on `L²([-1, 1], ℂ)`:
- `window (-1) 0` is a nonzero element of `sector`,
- `sector.map (boundedEvolution hamiltonian 1).toLinearMap = sector`,
- `window (-1) 0` is not an eigenvector of `hamiltonian` for any `z : ℂ`,
- `restricted` has nonempty purely continuous spectrum.

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_53

open LeanHEP.Topics.StrongCP.GaussLaw
open LeanHEP.Topics.StrongCP.GaussLaw.SpectralExample

/-- Concrete non-vacuity and no-eigenvector witness in `L²([-1, 1], ℂ)`. -/
theorem witness_sector_invariant_no_eigenvector :
    window (-1) 0 ≠ 0 ∧
      window (-1) 0 ∈ sector ∧
      sector.map (boundedEvolution hamiltonian 1).toLinearMap = sector ∧
      (∀ z : ℂ, hamiltonian (window (-1) 0) ≠ z • window (-1) 0) ∧
      (spectrum ℂ restricted).Nonempty ∧
      spectrum ℂ restricted = continuousSpectrum restricted := by
  have hne : window (-1) 0 ≠ 0 := window_ne_zero le_rfl (by norm_num) zero_le_one
  have hmem : window (-1) 0 ∈ sector := by
    rw [mem_sector_iff]
    filter_upwards [window_apply (-1) 0] with x hx hxpos
    rw [hx]
    have hnot : x ∉ Set.Ioc (-1 : ℝ) 0 := fun h => not_lt_of_ge h.2 hxpos
    simp [Set.indicator_of_notMem hnot]
  exact ⟨hne, hmem, evolution_maps_sector_onto 1,
    fun z hz => hne (eigenfunction_eq_zero z (window (-1) 0) hz),
    restricted_spectrum.1, restricted_spectrum.2⟩

end LeanHEP.Topics.StrongCP.Audits.R001_53
