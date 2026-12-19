import LeanHEP.Topics.StrongCP.Extensions.T001_85
import LeanHEP.Topics.StrongCP.Audits.R001_72

/-!
# Two marked Gaussian links at fixed winding

For two distinct sites the intermediate displacement is a single real variable.
Integrating it out gives an independent check of the marked generating function
used in T001-85. A half-twist example tests the nonzero denominator in
the finite-cutoff connected kernel.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_85

open MeasureTheory LocalWalk PeriodicWinding RotorPoisson

/-- At fixed winding the two link displacements are `y` and `k - y`.
The same Gaussian normalisation occurs in the marked and unmarked integrals. -/
theorem twoLinkResponse {c : ℝ} (hc : 0 < c) (k : ℤ) (s u : ℝ) :
    (∫ y : ℝ, link c (c * s) y * link c (c * u) (k - y)) /
      (∫ y : ℝ, link c 0 y * link c 0 (k - y)) =
    mg c k (0 : Fin 2) 1 s u := by
  let p := Real.sqrt (Real.pi / ((1 + 1) / (2 * c * 1)))
  have hp : 0 < p := by dsimp [p]; positivity
  have step (a b : ℝ) :
      (∫ y : ℝ, link c a y * link c b (k - y)) =
        block c 2 (a + b) (a ^ 2 + b ^ 2) k * p := by
    have h := transfer hc (by norm_num : (0 : ℝ) < 1) a (a ^ 2) b (k : ℝ)
    simp_rw [start c a] at h
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact h
  rw [step, step, mul_div_mul_right _ _ hp.ne']
  have hsites : (0 : Fin 2) ≠ 1 := by decide
  simp only [mg, hsites, ite_false, mul_zero, add_zero, Nat.cast_ofNat,
    zero_pow two_ne_zero, ← mul_add, mul_pow]

/-- At unit winding and width two, the two distinct links have a negative
mixed moment. The diagonal and mixed moments sum to one over the four pairs. -/
theorem twoSiteMoments :
    corr 2 1 (0 : Fin 2) 0 = 5 / 4 ∧
    corr 2 1 (0 : Fin 2) 1 = -(3 / 4) ∧
    (∑ x : Fin 2, ∑ y : Fin 2, corr 2 1 x y) = 1 := by
  have hc : (0 : ℝ) < 2 := by norm_num
  have entry (x y : Fin 2) := (moments hc 1 x y).2.trans (pair_eq hc.le 1 x y)
  constructor
  · norm_num [entry, dist_zero]
  constructor
  · norm_num [entry, dist_zero]
  · simpa using (exact_rule hc (1 : ℤ) (by decide : 0 < 2))

/-- A positive mass realises the zero denominator at length two and half
twist. Total division then gives zero for every pair of moment numerators,
whereas the off-diagonal kernel at width two equals minus one. -/
theorem halfTwistRequiresNonzeroDenominator :
    ∃ m : ℝ, 0 < m ∧ FixedCutoff.Z 1 0 m 0 (1 / 2) 2 = 0 ∧
      (∀ a b : ℂ, a / FixedCutoff.Z 1 0 m 0 (1 / 2) 2 -
        (b / FixedCutoff.Z 1 0 m 0 (1 / 2) 2) ^ 2 = 0) ∧
      kernel 2 (glob m (1 / 2) 1 2) (0 : Fin 2) 1 = -1 := by
  obtain ⟨β, hβ, hzero⟩ := R001_72.halfTwist_finite_zero.1
  let m := 2 / β
  have hz : FixedCutoff.Z 1 0 m 0 (1 / 2) 2 = 0 := by
    unfold FixedCutoff.Z
    rwa [show 2 * Real.pi * m / 2 = 2 * Real.pi * 1 / β by dsimp [m]; ring]
  refine ⟨m, div_pos (by norm_num) hβ, hz, ?_, ?_⟩
  · intro a b
    rw [hz]
    simp
  unfold FixedCutoff.Z at hz
  norm_num [kernel, PeriodicWinding.dist_zero, glob, LocalGlobal.cutoffVar, LocalGlobal.normVar,
    LocalGlobal.smoothConn, hz]

end LeanHEP.Topics.StrongCP.Audits.R001_85
