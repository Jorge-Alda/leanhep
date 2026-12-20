import LeanHEP.Topics.StrongCP.Extensions.T001_87

/-! # Review R001-87: the right insertion depends on the slope of the scale

`T001_87.insertion_at_center` evaluates `rightInsertion coupling (π/2) 1 …`, which fixes
the unit mass z = 1 and the scale `coupling s = s/2`, so β(1) = 1/2 and β'(1) = 1/2.

The partition sum at z = 1 sees only the value β(1). The Wirtinger derivative also
contains a term proportional to β'(1). For every scale with β(1) = 1/2 and slope b' at 1,
the insertion differs from the `coupling` insertion by −(2b' − 1)·A/F. Here
A = Σₙ phaseⁿ (I_{n−1} + I_{n+1})/2 and F is the partition sum. This holds at every angle,
strict cutoff N and nonzero Ω, with Lean's convention x/0 = 0. When F = 0 both
insertions are the junk value 0 and the identity has no content; it carries content
only where F ≠ 0. At N = 1 and Ω > 0 the shift is nonzero whenever b' ≠ 1/2.
So `insertion_at_center` is a statement about the particular scale `coupling s = s/2`.
This witness does not show that the difference survives along the T001-87 scaling window.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_87

noncomputable section

open Real
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10

/-- At z = 1, any scale with β(1) = 1/2 gives the same partition sum as `coupling`. -/
lemma partition_eq_coupling {β : ℝ → ℝ} (h1 : β 1 = 1/2) (θ : ℝ) (N : ℕ) (Ω : ℝ) :
    partition β θ N Ω 1 = partition coupling θ N Ω 1 := by
  unfold partition
  simp [Complex.normSq_one, h1, coupling]

/-- Wirtinger derivative at z = 1, split into the phase term and the slope term. -/
lemma wirtinger_split {β : ℝ → ℝ} {b' : ℝ} (h1 : β 1 = 1/2)
    (hb : HasDerivAt β b' (Complex.normSq 1)) (θ : ℝ) (N : ℕ) (Ω : ℝ) :
    wirtinger (partition β θ N Ω) 1 =
      (∑ n ∈ strictWindow N, phase θ 1 ^ n * ((n : ℂ) * ↑(besselI n Ω) / 2)) +
        2 * (b' : ℂ) * (Ω : ℂ) * ∑ n ∈ strictWindow N, phase θ 1 ^ n * avg n Ω := by
  rw [partition_wirtinger one_ne_zero hb θ N Ω, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [h1, map_one]
  norm_num
  ring

/-- Exact shift of the insertion away from the scale `coupling`: for every angle,
strict cutoff and nonzero Ω, a scale with β(1) = 1/2 and slope b' at 1 changes the
insertion by −(2b' − 1)·A/F. With x/0 = 0, both sides are 0 when F = 0, so the
identity has content only where F ≠ 0. -/
theorem rightInsertion_slope_shift {β : ℝ → ℝ} {b' : ℝ} (h1 : β 1 = 1/2)
    (hb : HasDerivAt β b' (Complex.normSq 1)) (θ : ℝ) (N : ℕ) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    rightInsertion β θ 1 N Ω =
      rightInsertion coupling θ 1 N Ω -
        (2 * (b' : ℂ) - 1) * (∑ n ∈ strictWindow N, phase θ 1 ^ n * avg n Ω) /
          partition coupling θ N Ω 1 := by
  have hc : coupling 1 = 1/2 := by norm_num [coupling]
  unfold rightInsertion
  rw [partition_eq_coupling h1, wirtinger_split h1 hb, wirtinger_split hc coupling_deriv]
  have hΩ' : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  by_cases hF : partition coupling θ N Ω 1 = 0
  · simp [hF]
  · field_simp
    push_cast
    ring

/-- Non-degeneracy: with only the zero sector (strict cutoff 1) and Ω > 0, the insertion
for any scale with β(1) = 1/2 and slope b' ≠ 1/2 differs from the `coupling` insertion. -/
theorem rightInsertion_ne_coupling {β : ℝ → ℝ} {b' : ℝ} (h1 : β 1 = 1/2)
    (hb : HasDerivAt β b' (Complex.normSq 1)) (hb' : b' ≠ 1/2) (θ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    rightInsertion β θ 1 1 Ω ≠ rightInsertion coupling θ 1 1 Ω := by
  rw [rightInsertion_slope_shift h1 hb θ 1 hΩ.ne']
  have hw : strictWindow 1 = {0} := by decide
  have hA : avg 0 Ω = ((besselI 1 Ω : ℝ) : ℂ) := by
    have hr := reflected 1 Ω
    simp only [avg, zero_sub, zero_add]
    rw [show ((-1 : ℤ)) = -((1 : ℕ) : ℤ) by norm_num, reflected]
    push_cast
    ring
  have hP : partition coupling θ 1 Ω 1 = ((besselI 0 (2 * coupling 1 * Ω) : ℝ) : ℂ) := by
    simp [partition, hw, Complex.normSq_one]
  have hI1 : 0 < besselI 1 Ω := by exact_mod_cast order_positive 1 hΩ
  have hI0 := besselI_zero_pos (2 * coupling 1 * Ω)
  rw [hw, Finset.sum_singleton, zpow_zero, one_mul, hA, hP]
  intro h
  have h' : (2 * (b' : ℂ) - 1) * ((besselI 1 Ω : ℝ) : ℂ) /
      ((besselI 0 (2 * coupling 1 * Ω) : ℝ) : ℂ) = 0 := by
    linear_combination -h
  rcases div_eq_zero_iff.mp h' with h0 | h0
  · rcases mul_eq_zero.mp h0 with h2 | h2
    · apply hb'
      have := congrArg Complex.re h2
      simp at this
      linarith
    · exact hI1.ne' (by exact_mod_cast h2)
  · exact hI0.ne' (by exact_mod_cast h0)

end

end LeanHEP.Topics.StrongCP.Audits.R001_87
