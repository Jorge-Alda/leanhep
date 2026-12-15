/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_48

/-!
# Testing the nonzero denominator condition in T001-48

For the weight (-1)^k, the same two interior sites can give a pole or a
well-defined ratio. Changing the exterior point changes the sign of both
sums. We test every exterior point, including negative integers.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_48

open LeanHEP.Topics.StrongCP.ClusterCancellation

noncomputable section

def alternating (k : ℤ) : ℂ := (-1 : ℂ) ^ k

def twoSites (c : ℂ) : ℤ →₀ ℂ := Finsupp.single 0 c + Finsupp.single 1 1

def probe (m : ℤ) : ℤ →₀ ℂ := Finsupp.single m 1

def indicator (k : ℤ) : ℂ := if k = 0 then 1 else 0

theorem alternating_cancels : FiniteClusterCancellable alternating := by
  apply (finiteClusterCancellable_iff _).mpr
  exact Or.inr ⟨1, -1, one_ne_zero, neg_ne_zero.mpr one_ne_zero, fun _ => (one_mul _).symm⟩

theorem signed_denominator (c : ℂ) (m : ℤ) :
    clusterDen alternating (twoSites c) (probe m) = (c - 1) * alternating m := by
  rw [twoSites, probe, clusterDen_two_point]
  unfold alternating
  rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_one]
  ring

/-- At c = 1 the numerator survives. Lean's totalized division would return zero. -/
theorem excluded_test (m : ℤ) :
    clusterDen alternating (twoSites 1) (probe m) = 0 ∧
    clusterNum alternating (twoSites 1) (probe m) indicator ≠ 0 := by
  refine ⟨by simp [signed_denominator], ?_⟩
  unfold indicator
  rw [twoSites, probe, clusterNum_two_point_delta0 _ _ one_ne_zero, one_mul]
  exact zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

/-- The coefficient 2 makes every point probe admissible with the same nonzero ratio. -/
theorem regular_test (m : ℤ) :
    clusterDen alternating (twoSites 2) (probe m) ≠ 0 ∧
    clusterNum alternating (twoSites 2) (probe m) indicator /
      clusterDen alternating (twoSites 2) (probe m) = 2 := by
  have hm : alternating m ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [signed_denominator, show (2 : ℂ) - 1 = 1 by norm_num, one_mul]
  refine ⟨hm, (div_eq_iff hm).mpr ?_⟩
  exact clusterNum_two_point_delta0 _ _ one_ne_zero _

/-- A nonzero weight can still have two consecutive zeros. Then even varying c
over all of ℂ cannot rescue this particular probe. -/
theorem flat_test (c : ℂ) :
    clusterDen indicator (twoSites c) (probe 1) = 0 := by
  rw [twoSites, probe, clusterDen_two_point]
  norm_num [indicator]

end

end LeanHEP.Topics.StrongCP.Audits.R001_48
