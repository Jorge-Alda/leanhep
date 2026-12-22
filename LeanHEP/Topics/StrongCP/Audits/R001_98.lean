import LeanHEP.Topics.StrongCP.Extensions.T001_98

/-!
# Review of the moving cutoff and the index window

R001-98, signed by @philip-soerensen-physics | model GPT-6.3-Astra | effort ultra.

For the comparison in CPlimits.tex L2020–2025 take x = n and M = 3n or 4n.
Both cutoffs are admissible for every positive n. At the excluded endpoint
M = ex, Lean's division by zero would make the estimate vanish.
For L2053 and L2061 test the opposite edge of every positive window.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_98

open Filter Topology Real
open LeanHEP.Topics.StrongCP.Extensions
open LeanHEP.Topics.StrongCP.Extensions.T001_98
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)

lemma cutoff_ratio (a : ℕ) :
    Tendsto (fun n : ℕ => ((a * n : ℕ) : ℝ) / n) atTop (𝓝 (a : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [Nat.cast_mul, mul_div_cancel_right₀ _ hn']

lemma admissible {a n : ℕ} (ha : 3 ≤ a) (hn : 0 < n) :
    exp 1 * n < ((a * n : ℕ) : ℝ) ∧ 0 < printedBound n (a * n) := by
  have ha' : exp 1 < (a : ℝ) :=
    lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9] : exp 1 < (3 : ℝ)) (by exact_mod_cast ha)
  have hadm : exp 1 * n < ((a * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_right ha' (by positivity)
  have hden : 0 < 1 - exp 1 * n / ((a * n : ℕ) : ℝ) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr hadm)
  refine ⟨hadm, ?_⟩
  unfold printedBound
  positivity

/-- At slope three the estimate tends to zero while the tail grows without bound. -/
theorem slope_three :
    Tendsto (fun n : ℕ => printedBound n (3 * n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => besselTail n (3 * n)) atTop atTop := by
  obtain ⟨b, ⟨_, hb, _, _⟩, hlim, _⟩ := besselTail_threshold
  have hx : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := cutoff_ratio 3
  exact ⟨(printedBound_fixed_ratio (by norm_num; linarith [Real.exp_one_lt_d9]) hx hr).2.1,
    (hlim _ _ _ (by positivity) hx hr).1 (by simpa using hb)⟩

/-- At slope four both terms decay, yet their ratio grows without bound. -/
theorem slope_four :
    Tendsto (fun n : ℕ => besselTail n (4 * n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => printedBound n (4 * n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => besselTail n (4 * n) / printedBound n (4 * n)) atTop atTop := by
  obtain ⟨b, ⟨_, _, hb, _⟩, hlim, _⟩ := besselTail_threshold
  have hx : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hr := cutoff_ratio 4
  exact ⟨(hlim _ _ _ (by positivity) hx hr).2.1 (by norm_num; linarith),
    (printedBound_fixed_ratio (by norm_num; linarith [Real.exp_one_lt_d9]) hx hr).2⟩

/-- At x = M/e the geometric denominator is zero for every positive M. -/
theorem excluded_edge {M : ℕ} (hM : 0 < M) :
    printedBound (M / exp 1) M = 0 ∧ 0 < besselTail (M / exp 1) M := by
  refine ⟨?_, besselTail_pos (by positivity) M⟩
  have h : (M : ℝ) ≠ 0 := by positivity
  simp [printedBound, mul_div_cancel₀ _ (exp_pos 1).ne', h]

/-- At d = M and k = −M the minus square is zero, yet the error is strictly positive.
The plus square bounds this same error for all y > 0. -/
theorem opposite_edge {M : ℕ} (hM : 0 < M) {y : ℝ} (hy : 0 < y) :
    (|(M : ℝ)| - M) ^ 2 / y < |besselI ((M : ℤ) - -M) y / besselI 0 y - 1| ∧
    |besselI ((M : ℤ) - -M) y / besselI 0 y - 1| ≤ 2 * (|(M : ℝ)| + M) ^ 2 / y := by
  refine ⟨?_, numerator_error_uniform M M (k := -(M : ℤ)) (by simp) hy⟩
  have hlt : besselI ((M : ℤ) - -M) y < besselI 0 y := by
    simpa [sub_neg_eq_add] using
      T001_81.besselI_strictAnti_nat hy (show 0 < M + M by omega)
  have h := (div_lt_one (T001_93.besselI_zero_pos y)).mpr hlt
  rw [abs_of_nonneg (Nat.cast_nonneg M), sub_self, zero_pow (by decide : 2 ≠ 0), zero_div]
  exact abs_pos.mpr (sub_ne_zero.mpr h.ne)

open LeanHEP.Topics.StrongCP.Extensions.T001_93 (debyeRate naiveRate debyeRate_gt_naiveRate)

/-- The fixed-ratio exponent gap is strictly smaller than the proposed 1/A. -/
theorem rate_gap {A : ℝ} (hA : 0 < A) :
    0 < debyeRate A - naiveRate A ∧ debyeRate A - naiveRate A < 1 / A := by
  refine ⟨sub_pos.mpr (debyeRate_gt_naiveRate hA), (lt_div_iff₀ hA).mpr ?_⟩
  let w := exp (-arsinh (A / 2))
  have hw : 0 < w := exp_pos _
  have hid : (A + w) * w = 1 := by
    unfold w
    rw [exp_arsinh_sub, ← exp_add, add_neg_cancel, exp_zero]
  have hlog := Real.log_le_sub_one_of_pos (mul_pos hA hw)
  rw [Real.log_mul hA.ne' hw.ne', show Real.log w = -arsinh (A / 2) from Real.log_exp _] at hlog
  have heq : A * w - 1 = -w ^ 2 := by linarith
  rw [heq] at hlog
  have hbound : debyeRate A - naiveRate A ≤ 2 * w - A * w ^ 2 := by
    rw [debyeRate_eq_exp, ← exp_arsinh_sub, naiveRate]
    change A + w + w - A * arsinh (A / 2) - A * (1 - Real.log A) ≤ _
    linarith [mul_le_mul_of_nonneg_left hlog hA.le]
  calc
    _ ≤ (2 * w - A * w ^ 2) * A := mul_le_mul_of_nonneg_right hbound hA.le
    _ = 1 - (A * w - 1) ^ 2 := by ring
    _ < 1 := by
      rw [heq]
      exact sub_lt_self _ (sq_pos_of_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hw.ne')))

/-- Along any admissible limiting ratio A > e the tail divided by the printed
estimate grows more slowly than exp(x/A). -/
theorem overcorrection {ι : Type*} {l : Filter ι} {x : ι → ℝ} {M : ι → ℕ} {A : ℝ}
    (hA : exp 1 < A) (hx : Tendsto x l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / x i) l (𝓝 A)) :
    Tendsto (fun i => besselTail (x i) (M i) / printedBound (x i) (M i) /
      exp (x i / A)) l (𝓝 0) := by
  have hdiff := (tendsto_log_besselTail_div hx hM).sub (printedBound_fixed_ratio hA hx hM).1
  have hgap := sub_neg.mpr (rate_gap ((exp_pos 1).trans hA)).2
  refine (Real.tendsto_exp_atBot.comp ((hdiff.sub_const (1 / A)).neg_mul_atTop hgap hx)).congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0, hM.eventually_const_lt hA] with i hi hiA
  have hadm := (lt_div_iff₀ hi).mp hiA
  have hm : 0 < (M i : ℝ) := lt_trans (by positivity) hadm
  have hden : 0 < 1 - exp 1 * x i / M i := sub_pos.mpr ((div_lt_one hm).mpr hadm)
  have hp : 0 < printedBound (x i) (M i) := by unfold printedBound; positivity
  simp only [Function.comp_apply, sub_mul, div_mul_cancel₀ _ hi.ne']
  rw [show 1 / A * x i = x i / A by ring, exp_sub, exp_sub,
    exp_log (besselTail_pos hi _), exp_log hp]

end LeanHEP.Topics.StrongCP.Audits.R001_98
