import LeanHEP.Topics.StrongCP.Extensions.T001_143

/-!
Independent checks for R001-143 on the retained Bessel coefficient.
Ai:2020ptm#EQ-17 and #LIMIT-04 motivate the cutoff question. The examples
below concern the finite sums at positive density.

@philip-soerensen-physics | GPT-6.3-Astra | ultra
-/

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_119
open LeanHEP.Topics.StrongCP.Extensions.T001_135
open LeanHEP.Topics.StrongCP.Extensions.T001_143

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_143

/-- Two equal scales and a common cutoff growing at the same rate. -/
def scale (n : ℕ) : ℝ := n + 1

/-- The subtracted coefficient is the full ratio at the same index and shift. -/
def errorAt (c : ℤ) (n : ℕ) : ℝ :=
  let d := c * ((n : ℤ) + 1)
  unequalRatio true (scale n) (scale n) (n + 1) (n + 1) d (-1) -
    mass (scale n) (scale n) d (-1)

/-- The truncated denominator is positive at every index, including n = 0. -/
theorem positive_denominator (n : ℕ) (d : ℤ) :
    0 < retained true (scale n) (scale n) (n + 1) d 0 := by
  have hp : 0 < scale n := by unfold scale; positivity
  exact denominator_pos true hp hp _ _

/-- At width 1 and shift −1 the error vanishes in the limit at density 1.
At density 2 it does not tend to zero. -/
theorem threshold_pair :
    Tendsto (errorAt 2) atTop (𝓝 0) ∧ ¬ Tendsto (errorAt 4) atTop (𝓝 0) := by
  have hp (n : ℕ) : 0 < scale n := by unfold scale; positivity
  have ht : Tendsto scale atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / scale n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    change 1 = ((n + 1 : ℕ) : ℝ) / scale n
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_self (hp n).ne').symm
  have step (c : ℤ) (hc : 0 < (c : ℝ) / 2) :
      Tendsto (errorAt c) atTop (𝓝 0) ↔ (c : ℝ) / 2 ≤ 1 := by
    let d (n : ℕ) := c * ((n : ℤ) + 1)
    have hd : Tendsto (fun n => (d n : ℝ) / (scale n + scale n))
        atTop (𝓝 ((c : ℝ) / 2)) := by
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      unfold d
      push_cast
      rw [← two_mul, show (n : ℝ) + 1 = scale n from rfl]
      exact (mul_div_mul_right (c : ℝ) 2 (hp n).ne').symm
    exact critical_retained_exact_iff hp hp ht hw one_pos hc hd (m := -1) (by decide)
  exact ⟨(step 2 (by norm_num)).2 (by norm_num),
    fun h => (by norm_num : ¬ ((4 : ℤ) : ℝ) / 2 ≤ 1) ((step 4 (by norm_num)).1 h)⟩

end LeanHEP.Topics.StrongCP.Audits.R001_143
