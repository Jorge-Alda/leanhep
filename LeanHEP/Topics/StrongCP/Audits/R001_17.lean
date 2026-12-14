/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_17

/-!
# R001-17 — Two conditions on the exact results at ξ + θ = π

The Lean theorem `heavyEigenvalue_sub_etaPrimeMassSq_bounds` includes the
sign hypothesis. The contribution summary and the notes on CLAIM-02 omit it.
The unqualified bound fails at a global minimum with positive masses and
couplings. The EQ-06 notes also need the strict condition for two canted
minima. Both tests concern the extension beyond the paper's approximation.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_17

open Real
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification

/-- At finite λ = 1 with equal positive masses m = 5, f = B = 1, the
canting ratio is 5/4. There is only one minimizing pair modulo 2π. -/
theorem equal_mass_minima (u v : ℝ) :
    IsGlobalMinimizer (chiralCondensatePotential 1 1 5 5 1 0 π) u v ↔
      cos u = 1 ∧ cos v = 1 := by
  rw [isGlobalMinimizer_chiral_iff]
  norm_num
  have bound := reducedPotential_dashen_aligned (a := 5) (c := 2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [← (bound u v).2]
  constructor
  · intro h
    have h₀ := h 0 0
    rw [show reducedPotential 5 5 2 π 0 0 = 2 - 2 * 5 by
      norm_num [reducedPotential]] at h₀
    exact le_antisymm h₀ (bound u v).1
  · intro heq u' v'
    exact heq.le.trans (bound u' v').1

/-- At λ = 0 the aligned theorem uses 4λf² ≤ Bm. Its parenthetical
rephrasing as r ≥ 1 would divide by zero. -/
theorem zero_coupling :
    4 * (0 : ℝ) * 1 ^ 2 ≤ 1 * 5 ∧ ¬ 1 ≤ dashenCantingRatio 1 1 5 0 := by
  norm_num [dashenCantingRatio]

/-- At f = B = λ = 1, masses (5,6), θ = 0, ξ = π, increasing the second
mass from 5 to 6 adds −cos v. This is minimized at the same aligned pair. -/
theorem aligned_minimum :
    IsGlobalMinimizer (chiralCondensatePotential 1 1 5 6 1 0 π) 0 0 := by
  rw [isGlobalMinimizer_chiral_iff]
  norm_num
  intro u v
  have h := (reducedPotential_dashen_aligned (a := 5) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) u v).1
  unfold reducedPotential at h ⊢
  norm_num at h ⊢
  linarith [cos_le_one v]

/-- At this minimum D = −1, so the common direction fails the eigenvector
test. K = −4 gives a strictly negative proposed upper bound for a positive
gap. The denominator 2K is nonzero. -/
theorem gap_exceeds_unguarded_bound :
    let D : ℝ := 1 * (5 * cos (0 / 2 + 0) - 6 * cos (0 / 2 + 0))
    let K : ℝ := 4 * 1 * 1 ^ 2 * cos (π - 0 - 0)
    let gap := heavyEigenvalue 1 1 5 6 1 0 π 0 0 - etaPrimeMassSq 1 1 5 6 1 0 π 0 0
    D = -1 ∧ K = -4 ∧ D ^ 2 / (2 * K) = -1 / 8 ∧
      gap = 4 + √17 ∧ D ^ 2 / (2 * K) < gap := by
  norm_num [heavyEigenvalue, etaPrimeMassSq]
  constructor <;> linarith [Real.sqrt_nonneg 17]

/-- The two row sums are 2 and 4, so no scalar works. -/
theorem common_direction_not_eigenvector (μ : ℝ) :
    (canonicalMassMatrix 1 1 5 6 1 0 π 0 0).mulVec ![1, 1] ≠ μ • ![1, 1] := by
  intro heq
  have h₀ := congrFun heq 0
  have h₁ := congrFun heq 1
  norm_num [canonicalMassMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
  linarith

/-- With ξ = 0 instead, the same masses and couplings give K = 4.
The actual guarded theorem applies and yields the positive upper bound. -/
theorem positive_K_control :
    let gap := heavyEigenvalue 1 1 5 6 1 0 0 0 0 - etaPrimeMassSq 1 1 5 6 1 0 0 0 0
    0 ≤ gap ∧ gap ≤ 1 / 8 := by
  have h := heavyEigenvalue_sub_etaPrimeMassSq_bounds 1 1 5 6 1 0 0 0 0 (by norm_num)
  norm_num at h ⊢
  exact h

end LeanHEP.Topics.StrongCP.Audits.R001_17
