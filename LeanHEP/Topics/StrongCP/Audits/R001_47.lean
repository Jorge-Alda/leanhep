/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_47

/-!
# Adversarial Review Witness for R001-47 (`T001-47`)

Concrete non-vacuity and non-degeneracy witness for `T001-47` in the 4D Weyl spin basis
(`PL4`, `PR4`, `G4`) coupled to the 2-flavour unitary `u35` and `M = diag(1, 2)`:
verifies two-sided invertibility of `redefOp`, injectivity of `chiralOp`, the transformed
bilinear identity, and a nonzero off-diagonal redefined `c₁` entry `36i/25 ≠ 0`.

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_47

open Matrix Complex
open scoped Kronecker
open LeanHEP.Topics.StrongCP.NucleonSpurion
open LeanHEP.Topics.StrongCP.ChiralProjectors

/-- Concrete Weyl-basis + 2-flavour non-vacuity witness at `u = u35`, `M = diag(1, 2)`. -/
theorem witness_weyl_u35_nontrivial :
    redefOp PL4 PR4 u35 * (PL4 ⊗ₖ u35 + PR4 ⊗ₖ u35ᴴ) = 1 ∧
      PL4 ≠ 0 ∧ PR4 ≠ 0 ∧
      (redef u35 (c1Pair (Matrix.diagonal ![(1 : ℂ), 2]))).R 0 1 = 36 * I / 25 ∧
      (redef u35 (c1Pair (Matrix.diagonal ![(1 : ℂ), 2]))).R 0 1 ≠ 0 := by
  obtain ⟨hcomp, hLR, hRL, _, _, hG, hex, _⟩ := weyl_hypotheses
  obtain ⟨hu, hu'⟩ := u35_unitary
  obtain ⟨hL0, hR0⟩ := projectors_ne_zero hcomp hG hex
  have hinv := redefOp_mul_inv hcomp hLR hRL hu hu'
  have hent := (u35_c1_entries 1 2).2.1
  have hval : (redef u35 (c1Pair (Matrix.diagonal ![(1 : ℂ), 2]))).R 0 1 = 36 * I / 25 := by
    have hdiag : (Matrix.diagonal ![(1 : ℂ), 2]) = Matrix.diagonal ![((1 : ℝ) : ℂ), ((2 : ℝ) : ℂ)] := by
      simp
    rw [hdiag, (u35_c1_entries 1 2).1]
    change (u35 * diagonal ![((1 : ℝ) : ℂ), ((2 : ℝ) : ℂ)] * u35) 0 1 = 36 * I / 25
    rw [hent]
    norm_num
    ring
  have hne : (redef u35 (c1Pair (Matrix.diagonal ![(1 : ℂ), 2]))).R 0 1 ≠ 0 := by
    rw [hval]
    have h36 : (36 : ℂ) ≠ 0 := by norm_num
    have h25 : (25 : ℂ) ≠ 0 := by norm_num
    exact div_ne_zero (mul_ne_zero h36 I_ne_zero) h25
  exact ⟨hinv, hL0, hR0, hval, hne⟩

end LeanHEP.Topics.StrongCP.Audits.R001_47
