import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_147

/-!
# Tail crossings and growing orders in the Bessel expansion (T001-154)

Ai:2020ptm (2001.07152v5), CPlimits.tex L1999–2026, EQ-16 and the window in LIMIT-04.
The tail comparison concerns the actual Bessel sum against the right hand side of
L2024. The growing-order statements concern the single ratio in L2005.
For the scaling prescription in CPlimits.tex L2069–2070 we track the error
of this factor alone. No conclusion about a full quotient of sums follows.

* At fixed M/x > e the tail-to-bound ratio increases strictly through one
  reversal. At fixed x above the critical root, the first strict failure
  lies between explicit cutoffs. It is e x + O(1) at infinity.
* For every K the degree of the ratio coefficient is K in n². For integer
  orders with n²/x → s as x → +∞ the ratio tends to exp(−s/2).
  At n = floor(c x) with fixed real c ≠ 0 it tends to zero, while a
  positive-order truncation has unbounded absolute error.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_154

noncomputable section

open Real Filter Topology Set Polynomial
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions.T001_93
open LeanHEP.Topics.StrongCP.Extensions.T001_98
open LeanHEP.Topics.StrongCP.Extensions.T001_147
open scoped Nat

/-! ## The fixed-argument threshold -/

/-- Distance from the sharp boundary, in the quadratic coordinate of T001-147. -/
def gap (x : ℝ) : ℝ := x ^ 2 - (exp 1 - 1) * x - 1 / 12

/-- Sufficient test for the estimate, retaining the difference between the two
geometric ratios before bounding the logarithm. -/
theorem below {x : ℝ} {M : ℕ} (hx : 0 < x) (hadm : exp 1 * x < M)
    (h : M * gap x ≤ exp 1 * x) : besselTail x M < printedBound x M := by
  have hm : (0 : ℝ) < M := lt_trans (by positivity) hadm
  have hq : 0 < 1 - exp 1 * x / M := sub_pos.mpr ((div_lt_one hm).mpr hadm)
  have hz : 0 < 1 - x / (M + 1) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (lt_succ_of_adm hx hadm))
  have hzq : x / (M + 1) ≤ exp 1 * x / M := by
    calc x / (M + 1) ≤ x / M := by gcongr; linarith
      _ ≤ exp 1 * x / M := by
        gcongr
        exact le_mul_of_one_le_left hx.le (by linarith [Real.exp_one_gt_d9])
  have hd := Real.log_le_sub_one_of_pos (div_pos hq hz)
  rw [Real.log_div hq.ne' hz.ne'] at hd
  have hd' : Real.log (1 - exp 1 * x / M) - Real.log (1 - x / (M + 1)) ≤
      x / (M + 1) - exp 1 * x / M := by
    refine hd.trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hz]
    nlinarith [mul_nonneg (sub_nonneg.mpr hzq) (show 0 ≤ x / (M + 1) by positivity)]
  have he : x ^ 2 / (M + 1) + (x / (M + 1) - exp 1 * x / M) ≤
      1 / (12 * (M + 1)) := by
    unfold gap at h
    field_simp
    linarith
  have he' : (1 : ℝ) / (12 * (M + 1)) < 1 / (12 * M + 1) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  apply tail_lt_printedBound_of hx hadm
  rw [← Real.log_lt_log_iff (mul_pos hq (exp_pos _)) (mul_pos hz (exp_pos _)),
    Real.log_mul hq.ne' (exp_pos _).ne', Real.log_mul hz.ne' (exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  linarith

/-- Numerator of an explicit upper cutoff. -/
def upper (x : ℝ) : ℝ := exp 1 * x * (1 + x ^ 2 + x) + 1

/-- A sufficient test in the opposite direction, from two layers of the series. -/
theorem above {x : ℝ} {M : ℕ} (hx : 0 < x) (hadm : exp 1 * x < M)
    (h : upper x ≤ M * gap x) : printedBound x M < besselTail x M := by
  have hm : (0 : ℝ) < M := lt_trans (by positivity) hadm
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from Nat.one_le_of_lt (by exact_mod_cast hm))
  apply printedBound_lt_tail_of hx hadm
  have ht : 1 / (12 * (M : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) ht).trans_lt ?_
  calc
    _ < 1 + (M / 12 + 1) / ((M : ℝ) * (M + 1)) := by
      rw [div_lt_iff₀ (sub_pos.mpr ht)]
      field_simp
      linarith
    _ ≤ _ := by
      unfold upper gap at h
      field_simp
      linarith


/-- The strict failure threshold of T001-147, with its admissibility condition. -/
def IsThreshold (x : ℝ) (N : ℕ) : Prop :=
  exp 1 * x < N ∧ ∀ M : ℕ, exp 1 * x < M →
    (printedBound x M < besselTail x M ↔ N ≤ M)

theorem threshold_exists {x : ℝ} (hx : 0 < x) (hg : 0 < gap x) :
    ∃ N, IsThreshold x N :=
  printedBound_threshold hx (sub_pos.mp hg)

/-- Explicit two-sided cutoff bounds for every positive gap. -/
theorem threshold_bounds {x : ℝ} {N : ℕ} (hx : 0 < x) (hg : 0 < gap x)
    (hN : IsThreshold x N) :
    exp 1 * x / gap x < N ∧ N ≤ ⌈upper x / gap x⌉₊ := by
  constructor
  · rw [div_lt_iff₀ hg]
    exact lt_of_not_ge fun h =>
      lt_asymm (below hx hN.1 h) ((hN.2 N hN.1).2 le_rfl)
  · have h : exp 1 * x < upper x / gap x := by
      rw [lt_div_iff₀ hg]
      unfold upper gap
      nlinarith [sq_nonneg (exp 1 * x), show 0 < exp 1 * x by positivity]
    have ha := h.trans_le (Nat.le_ceil _)
    exact (hN.2 _ ha).1 (above hx ha ((div_le_iff₀ hg).1 (Nat.le_ceil _)))

/-- In particular, the threshold is e x plus a bounded rounding and cutoff error. -/
theorem threshold_large {x : ℝ} {N : ℕ} (hx : 15 ≤ x) (hN : IsThreshold x N) :
    exp 1 * x < N ∧ (N : ℝ) < exp 1 * x + 31 := by
  have hx0 : 0 < x := by linarith
  let M := ⌈exp 1 * x + 30⌉₊
  have hm : exp 1 * x + 30 ≤ M := Nat.le_ceil _
  have ha : exp 1 * x < M := by linarith
  have hmp : (0 : ℝ) < M := lt_trans (by positivity) ha
  have h : 6 ≤ (x + 1) * (1 - exp 1 * x / M) := by
    field_simp
    have he := mul_le_mul_of_nonneg_right (show exp 1 ≤ 3 by linarith [exp_one_lt_d9]) hx0.le
    nlinarith [mul_nonneg (show 0 ≤ x - 5 by linarith) (sub_nonneg.mpr hm)]
  have hn := (hN.2 M ha).1 (printedBound_lt_tail_of_region hx0 ha h)
  refine ⟨hN.1, lt_of_le_of_lt (Nat.cast_le.mpr hn) ?_⟩
  have : (M : ℝ) < exp 1 * x + 30 + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/-- The singular boundary is the unique positive zero of the gap. -/
theorem boundary_root : ∃! r : ℝ, 0 < r ∧ gap r = 0 := by
  have he : exp 1 < 2.72 := by linarith [exp_one_lt_d9]
  have h : (0 : ℝ) ∈ Icc (gap 1) (gap 2) := by
    unfold gap
    constructor <;> linarith [exp_one_gt_d9]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    (show ContinuousOn gap (Icc 1 2) by unfold gap; fun_prop) h
  have hr1 := hr.1
  refine ⟨r, ⟨by linarith, hr0⟩, ?_⟩
  rintro y ⟨hy, hy0⟩
  have hy' : exp 1 - 1 < y := by
    unfold gap at hy0
    exact lt_of_mul_lt_mul_left (by nlinarith : y * (exp 1 - 1) < y * y) hy.le
  have hp : (y - r) * (y + r - (exp 1 - 1)) = 0 := by
    unfold gap at hr0 hy0
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (by linarith))

/-- At the positive root r the threshold grows on the scale 1/(x-r) from above.
The constants apply on the entire indicated one-sided interval. -/
theorem threshold_near_root {r x : ℝ} {N : ℕ} (hr : 0 < r) (hr0 : gap r = 0)
    (hrx : r < x) (hx : x ≤ 2) (hN : IsThreshold x N) :
    1 / 2 < (N : ℝ) * (x - r) ∧ (N : ℝ) * (x - r) < 45 := by
  have hx0 := hr.trans hrx
  have he : 2 < exp 1 := by linarith [exp_one_gt_d9]
  have he' : exp 1 < 3 := by linarith [exp_one_lt_d9]
  have hr' : exp 1 - 1 < r := by
    unfold gap at hr0
    exact lt_of_mul_lt_mul_left (by nlinarith : r * (exp 1 - 1) < r * r) hr.le
  have hfac : gap x = (x - r) * (x + r - (exp 1 - 1)) := by
    unfold gap at *
    linarith
  have hlo : x - r < gap x := by
    rw [hfac]
    exact lt_mul_of_one_lt_right (sub_pos.mpr hrx) (by linarith)
  have hhi : gap x ≤ (x - r) * 4 := by rw [hfac]; gcongr; linarith
  have hg := (sub_pos.mpr hrx).trans hlo
  obtain ⟨hl, hu⟩ := threshold_bounds hx0 hg hN
  have hu' : (N : ℝ) < upper x / gap x + 1 := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr hu) (Nat.ceil_lt_add_one ?_)
    unfold upper
    positivity
  have hb : upper x ≤ 43 := by
    unfold upper
    calc
      _ ≤ 3 * 2 * (1 + (2 : ℝ) ^ 2 + 2) + 1 := by gcongr
      _ = _ := by norm_num
  have hn : (0 : ℝ) < N := lt_trans (by positivity) hN.1
  constructor
  · have h2 : (2 : ℝ) < exp 1 * x := by nlinarith
    nlinarith [(div_lt_iff₀ hg).mp hl, mul_le_mul_of_nonneg_left hhi hn.le]
  · have hp := (lt_div_iff₀ hg).mp (show (N : ℝ) - 1 < upper x / gap x by linarith)
    have hn1 : (0 : ℝ) ≤ N - 1 := by nlinarith [hN.1]
    nlinarith [mul_le_mul_of_nonneg_left hlo.le hn1]


/-! ## Equality before strict failure -/

lemma continuous_tail {a b : ℝ} (ha : 0 < a) (M : ℕ) :
    ContinuousOn (fun x => besselTail x M) (Icc a b) := by
  refine continuousOn_tsum (f := fun k : ℕ => fun x : ℝ =>
    besselI ((M + k : ℕ) : ℤ) (2 * x)) (fun k => ?_) (summable_bessel_tail b M) ?_
  · exact ((T001_81.besselI_continuous _).comp (continuous_const.mul continuous_id)).continuousOn
  intro k x hx
  have hx0 := ha.trans_le hx.1
  rw [Real.norm_eq_abs, abs_of_pos (besselI_pos_int _ (by positivity))]
  refine hasSum_le (fun j => ?_) (T001_92.hasSum_bessel_series (M+k) x)
    (T001_92.hasSum_bessel_series (M+k) b)
  gcongr
  exact hx.2

lemma continuous_comparison {a b : ℝ} {M : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hadm : exp 1 * b < M) :
    ContinuousOn (fun x => besselTail x M - printedBound x M) (Icc a b) := by
  have hm : (0 : ℝ) < M := lt_trans (by positivity) hadm
  have hc : ContinuousOn (fun x : ℝ => exp 1 * x / M) (Icc a b) := by fun_prop
  refine (continuous_tail ha M).sub
    (continuousOn_const.mul ((hc.pow M).div (continuousOn_const.sub hc) ?_))
  intro x h
  exact (sub_pos.mpr ((div_lt_one hm).mpr
    ((mul_le_mul_of_nonneg_left h.2 (exp_pos 1).le).trans_lt hadm))).ne'

/-- Two distinct admissible equality points at cutoff 30. The threshold is defined
by strict failure, so in each case equality occurs strictly before that threshold. -/
theorem equality_before_threshold :
    ∃ x y : ℝ, x ∈ Ioo (1 : ℝ) 10 ∧ y ∈ Ioo (10 : ℝ) 11 ∧
      ∀ z ∈ ({x, y} : Set ℝ), 0 < z ∧ exp 1 * z < (30 : ℕ) ∧
        besselTail z 30 = printedBound z 30 ∧ ∃ N, IsThreshold z N ∧ 30 < N := by
  let f := fun z => besselTail z 30 - printedBound z 30
  have h1 : f 1 < 0 := sub_neg.mpr (tail_lt_printedBound_of_small (by norm_num)
    (by linarith [exp_one_gt_d9]) (by norm_num; linarith [exp_one_lt_d9]))
  have h10 : 0 < f 10 := sub_pos.mpr witness_fails_ten_thirty.2
  have h11 : f 11 < 0 := sub_neg.mpr witness_holds_near_edge.2.2
  have c1 : ContinuousOn f (Icc 1 10) :=
    continuous_comparison (by norm_num) (by norm_num) witness_fails_ten_thirty.1
  have c2 : ContinuousOn f (Icc 10 11) :=
    continuous_comparison (by norm_num) (by norm_num) witness_holds_near_edge.1
  obtain ⟨x, ⟨hxl, hxu⟩, ex⟩ := intermediate_value_Icc (by norm_num) c1
    (show (0 : ℝ) ∈ Icc (f 1) (f 10) from ⟨h1.le, h10.le⟩)
  obtain ⟨y, ⟨hyl, hyu⟩, ey⟩ := intermediate_value_Icc' (by norm_num) c2
    (show (0 : ℝ) ∈ Icc (f 11) (f 10) from ⟨h11.le, h10.le⟩)
  refine ⟨x, y, ⟨hxl.lt_of_ne (by rintro rfl; linarith), hxu.lt_of_ne (by rintro rfl; linarith)⟩,
    ⟨hyl.lt_of_ne (by rintro rfl; linarith), hyu.lt_of_ne (by rintro rfl; linarith)⟩, ?_⟩
  intro z hz
  have hz' : 0 < z ∧ z ≤ 11 ∧ f z = 0 := by
    rcases hz with (rfl | hz)
    · exact ⟨by linarith, by linarith, ex⟩
    · obtain rfl : z = y := hz
      exact ⟨by linarith, hyu, ey⟩
  obtain ⟨hz0, hz11, hf⟩ := hz'
  have ha := (mul_le_mul_of_nonneg_left hz11 (exp_pos 1).le).trans_lt witness_holds_near_edge.1
  have eq : besselTail z 30 = printedBound z 30 := sub_eq_zero.mp hf
  have hg : 0 < gap z := by
    by_contra! h
    exact (tail_lt_printedBound_of_le hz0 (sub_nonpos.mp h) ha).ne eq
  obtain ⟨N, hn⟩ := threshold_exists hz0 hg
  exact ⟨hz0, ha, eq, N, hn, lt_of_not_ge fun h => ((hn.2 _ ha).2 h).ne eq.symm⟩


/-! ## The ray x = M/A -/

/-- Each extra factor in the factorial quotient is M/(A(M+i)), i ≥ 1. -/
def risingRatio (A : ℝ) (M d : ℕ) : ℝ :=
  ((M : ℝ) / A) ^ d * (M ! : ℝ) / ((M+d)! : ℝ)

lemma risingRatio_mono {A : ℝ} (ha : 0 < A) {M N : ℕ} (hmn : M ≤ N) (d : ℕ) :
    risingRatio A M d ≤ risingRatio A N d := by
  have step (m i : ℕ) : risingRatio A m (i+1) =
      risingRatio A m i * ((m : ℝ) / (m+i+1) / A) := by
    unfold risingRatio
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    push_cast
    rw [div_mul_eq_div_div]
    ring
  induction d with
  | zero => simp [risingRatio, Nat.factorial_ne_zero]
  | succ d ih =>
    rw [step, step]
    have hn : (M : ℝ) ≤ N := by exact_mod_cast hmn
    refine mul_le_mul ih (div_le_div_of_nonneg_right ?_ ha.le) (by positivity)
      (by unfold risingRatio; positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) d)]

def unitTerm (A : ℝ) (m : ℕ) : ℝ := ((m : ℝ) / A) ^ m / (m ! : ℝ)

lemma normalized_mono {A : ℝ} (ha : 0 < A) {M N : ℕ} (hm : 0 < M) (hmn : M ≤ N) :
    besselTail (M / A) M / unitTerm A M ≤ besselTail (N / A) N / unitTerm A N := by
  have factor (m k j : ℕ) (h : 0 < m) :
      ((m : ℝ) / A) ^ (m + k + j + j) / (((m + k + j)! : ℝ) * (j ! : ℝ)) / unitTerm A m =
        risingRatio A m (k+j) * ((m : ℝ) / A) ^ j / (j ! : ℝ) := by
    unfold risingRatio unitTerm
    rw [← Nat.add_assoc m k j, pow_add, pow_add, pow_add]
    field_simp
    ring
  refine hasSum_le (fun k => ?_) ((summable_bessel_tail _ _).hasSum.div_const _)
    ((summable_bessel_tail _ _).hasSum.div_const _)
  refine hasSum_le (fun j => ?_) ((T001_92.hasSum_bessel_series (M+k) _).div_const _)
    ((T001_92.hasSum_bessel_series (N+k) _).div_const _)
  rw [factor M k j hm, factor N k j (hm.trans_le hmn)]
  have hp : 0 ≤ risingRatio A N (k+j) := by unfold risingRatio; positivity
  refine div_le_div_of_nonneg_right
    (mul_le_mul (risingRatio_mono ha hmn _) ?_ (by positivity) hp) (by positivity)
  gcongr

lemma stirling_strict {M N : ℕ} (hm : 0 < M) (hmn : M < N) :
    Stirling.stirlingSeq N < Stirling.stirlingSeq M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hm.trans hmn).ne'
  have h := sum_le_hasSum ({0} : Finset ℕ) (fun i _ => by positivity)
    (Stirling.log_stirlingSeq_sdiff_hasSum m)
  rw [Finset.sum_singleton] at h
  have hs : Stirling.stirlingSeq (m+2) < Stirling.stirlingSeq (m+1) := by
    rw [← Real.log_lt_log_iff (Stirling.stirlingSeq'_pos (m+1)) (Stirling.stirlingSeq'_pos m)]
    exact sub_pos.mp (lt_of_lt_of_le (by positivity) h)
  exact lt_of_le_of_lt (Stirling.stirlingSeq'_antitone (show m+1 ≤ n by omega)) hs

lemma ray_factor {A : ℝ} (ha : exp 1 < A) {M : ℕ} (hm : 0 < M) :
    besselTail (M / A) M / printedBound (M / A) M =
      besselTail (M / A) M / unitTerm A M * (√π * (1 - exp 1 / A)) /
        Stirling.stirlingSeq M := by
  have ha0 := (exp_pos 1).trans ha
  have ha1 : 0 < 1 - exp 1 / A := sub_pos.mpr ((div_lt_one ha0).mpr ha)
  rw [printedBound_eq, show exp 1 * (M / A) / M = exp 1 / A by field_simp,
    Stirling.stirlingSeq, unitTerm, show 2 * π * (M : ℝ) = π * (2 * M) by ring,
    Real.sqrt_mul pi_pos.le, div_pow, div_pow, div_pow]
  field_simp

/-- At fixed M/x = A > e the actual-to-printed quotient strictly increases. -/
theorem ray_strict {A : ℝ} (ha : exp 1 < A) {M N : ℕ} (hm : 0 < M) (hmn : M < N) :
    besselTail (M / A) M / printedBound (M / A) M <
      besselTail (N / A) N / printedBound (N / A) N := by
  have ha0 := (exp_pos 1).trans ha
  have ha1 : 0 < 1 - exp 1 / A := sub_pos.mpr ((div_lt_one ha0).mpr ha)
  have ht := besselTail_pos (show (0 : ℝ) < M / A by positivity) M
  have hu : 0 < unitTerm A M := by unfold unitTerm; positivity
  have hn := hm.trans hmn
  have hs := (Real.sqrt_pos.mpr pi_pos).trans_le (Stirling.sqrt_pi_le_stirlingSeq hn.ne')
  rw [ray_factor ha hm, ray_factor ha hn]
  exact lt_of_lt_of_le (div_lt_div_of_pos_left (by positivity) hs (stirling_strict hm hmn))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (normalized_mono ha0 hm hmn.le) (by positivity)) hs.le)


/-- Explicit tests on a ray. The small-x test includes M = 1. The large-x
test applies as soon as x + 1 reaches 6/(1-e/A). -/
theorem ray_tests {A x : ℝ} {M : ℕ} (ha : exp 1 < A) (hx : 0 < x)
    (hr : (M : ℝ) = A * x) :
    (x ≤ exp 1 - 1 → besselTail x M < printedBound x M) ∧
    (6 / (1 - exp 1 / A) ≤ x + 1 → printedBound x M < besselTail x M) := by
  have ha0 := (exp_pos 1).trans ha
  have hadm : exp 1 * x < M := hr ▸ (mul_lt_mul_of_pos_right ha hx)
  refine ⟨fun h => tail_lt_printedBound_of_small hx h hadm, fun h =>
    printedBound_lt_tail_of_region hx hadm ?_⟩
  rw [hr, mul_div_mul_right _ _ hx.ne']
  exact (div_le_iff₀ (sub_pos.mpr ((div_lt_one ha0).mpr ha))).mp h

/-- At each fixed A > e there is a first strict reversal. Equality is possible
only at its predecessor. -/
theorem ray_crossing {A : ℝ} (ha : exp 1 < A) :
    ∃ N : ℕ, 1 < N ∧ ∀ M : ℕ, 0 < M →
      (printedBound (M / A) M < besselTail (M / A) M ↔ N ≤ M) ∧
      (M + 1 < N → besselTail (M / A) M < printedBound (M / A) M) := by
  have ha0 := (exp_pos 1).trans ha
  have hr (M : ℕ) : (M : ℝ) = A * (M / A) := (mul_div_cancel₀ _ ha0.ne').symm
  have hp (M : ℕ) (hm : 0 < M) : 0 < printedBound (M / A) M := by
    rw [printedBound_eq, show exp 1 * (M / A) / M = exp 1 / A by field_simp]
    have := sub_pos.mpr ((div_lt_one ha0).mpr ha)
    positivity
  have hex : ∃ M : ℕ, 0 < M ∧ printedBound (M / A) M < besselTail (M / A) M := by
    obtain ⟨M, hM⟩ := exists_nat_gt (6 / (1 - exp 1 / A) * A)
    have ht := sub_pos.mpr ((div_lt_one ha0).mpr ha)
    have hm : 0 < M := by exact_mod_cast (show (0 : ℝ) < M from lt_trans (by positivity) hM)
    exact ⟨M, hm, (ray_tests ha (by positivity) (hr M)).2
      (by linarith [(lt_div_iff₀ ha0).2 hM])⟩
  classical
  let N := Nat.find hex
  obtain ⟨hn, hn'⟩ := Nat.find_spec hex
  have hN : 1 < N := by
    have h1 := (ray_tests ha (by positivity) (hr 1)).1 (by
      rw [div_le_iff₀ ha0]; norm_num; nlinarith [exp_one_gt_d9])
    change 0 < N at hn
    change printedBound (N / A) N < besselTail (N / A) N at hn'
    by_contra! h
    rw [show N = 1 by omega] at hn'
    exact lt_asymm h1 hn'
  refine ⟨N, hN, fun M hm => ⟨⟨fun h => Nat.find_min' hex ⟨hm, h⟩, fun h => ?_⟩, fun h => ?_⟩⟩
  · rcases h.eq_or_lt with he | hl
    · subst M; exact hn'
    exact (one_lt_div (hp M hm)).1
      (((one_lt_div (hp N hn)).2 hn').trans (ray_strict ha hn hl))
  · by_contra! hge
    have hgt := ((one_le_div (hp M hm)).2 hge).trans_lt (ray_strict ha hm M.lt_succ_self)
    exact (Nat.find_min hex h) ⟨by omega, (one_lt_div (hp _ (by omega))).1 hgt⟩


/-! ## Leading coefficients -/

/-- Leading coefficient at order k. -/
def lead (k : ℕ) : ℝ := (-1 / 2 : ℝ) ^ k / (k ! : ℝ)

lemma lead_ne (k : ℕ) : lead k ≠ 0 := by
  unfold lead
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

lemma aPoly_top (k : ℕ) :
    (aPoly k).natDegree = k ∧ (aPoly k).leadingCoeff = lead k := by
  induction k with
  | zero => simp [aPoly, lead]
  | succ k ih =>
    have hp : aPoly k ≠ 0 := leadingCoeff_ne_zero.mp (ih.2 ▸ lead_ne k)
    have hq : X - C (((k : ℝ) + 1 / 2) ^ 2) ≠ 0 := X_sub_C_ne_zero _
    rw [aPoly, ← neg_sub (X : ℝ[X])]
    constructor
    · rw [natDegree_mul_C (by positivity), natDegree_mul hp (neg_ne_zero.mpr hq),
        natDegree_neg, natDegree_X_sub_C, ih.1]
    · rw [leadingCoeff_mul, leadingCoeff_mul, ih.2, leadingCoeff_neg, leadingCoeff_X_sub_C,
        leadingCoeff_C, lead, lead, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp

/-- The denominator corrections all have strictly lower degree in m = n². -/
theorem rPoly_top (k : ℕ) :
    (rPoly k).natDegree = k ∧ (rPoly k).leadingCoeff = lead k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [rPoly_zero, lead]
    | succ k =>
      have hlt : (∑ j : Fin (k+1), C ((aPoly (j.val+1)).eval 0) *
          rPoly (k+1-1-j.val)).natDegree < (aPoly (k+1)).natDegree := by
        rw [(aPoly_top _).1]
        apply Nat.lt_succ_of_le
        apply natDegree_sum_le_of_forall_le
        intro j _
        refine (natDegree_C_mul_le _ _).trans ?_
        rw [(ih _ (by omega)).1]
        omega
      rw [rPoly, natDegree_sub_eq_left_of_natDegree_lt hlt,
        leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)]
      exact aPoly_top _

lemma scaled_coeff (k : ℕ) :
    Tendsto (fun m : ℝ => (rPoly k).eval m / m ^ k) atTop (𝓝 (lead k)) := by
  obtain ⟨hd, hl⟩ := rPoly_top k
  have hn : rPoly k ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hl]; exact lead_ne k)
  have he : (rPoly k).degree = (X ^ k : ℝ[X]).degree := by
    rw [degree_eq_natDegree hn, hd, degree_X_pow]
  simpa [hl] using div_tendsto_atTop_leadingCoeff_div_of_degree_eq he

/-! ## Moving orders

Monotonicity puts the middle Bessel value between its two neighbours.
The recurrence then brackets the two-step logarithmic increment. -/

def loss (n : ℕ) (x : ℝ) : ℝ :=
  Real.log (besselI 0 x) - Real.log (besselI n x)

lemma step_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    besselI n x - besselI ((n+2 : ℕ) : ℤ) x =
      2 * (n + 1) / x * besselI ((n+1 : ℕ) : ℤ) x := by
  have h := besselI_recurrence_int (n + 1) hx
  rw [add_sub_cancel_right, add_assoc] at h
  simpa using h

lemma loss_step (n : ℕ) {x : ℝ} (hx : 0 < x) :
    2 * (n + 1) / (x + 2 * (n + 1)) ≤ loss (n+2) x - loss n x ∧
    loss (n+2) x - loss n x ≤ 2 * (n + 1) / x * (1 + 2 * (n + 2) / x) := by
  let a := besselI n x
  let b := besselI ((n+1 : ℕ) : ℤ) x
  let c := besselI ((n+2 : ℕ) : ℤ) x
  let d := 2 * ((n : ℝ) + 1) / x
  have ha : 0 < a := besselI_pos_int _ hx
  have hb : 0 < b := besselI_pos_int _ hx
  have hc : 0 < c := besselI_pos_int _ hx
  have hd : 0 < d := by unfold d; positivity
  have hcb : c ≤ b := (T001_81.besselI_strictAnti_nat hx).antitone (by omega : n+1 ≤ n+2)
  have hrec : a - c = d * b := step_eq n hx
  have he : loss (n+2) x - loss n x = Real.log (a / c) := by
    rw [Real.log_div ha.ne' hc.ne']
    exact sub_sub_sub_cancel_left _ _ _
  rw [he]
  constructor
  · have hcl : c ≤ a / (1 + d) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hcb hd.le]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos ha hc))
    rw [inv_div]
    calc
      _ = 1 - (a / (1 + d)) / a := by unfold d; field_simp; ring
      _ ≤ _ := by gcongr
  · refine (Real.log_le_sub_one_of_pos (div_pos ha hc)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hc]
    let e := 2 * ((n : ℝ) + 2) / x
    have hc' : b - besselI ((n+1+2 : ℕ) : ℤ) x = e * c := by
      simpa only [e, b, c, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
        using step_eq (n+1) hx
    have hbc : b ≤ (1 + e) * c := by
      have hh : besselI ((n+1+2 : ℕ) : ℤ) x ≤ c :=
        (T001_81.besselI_strictAnti_nat hx).antitone (by omega : n+2 ≤ n+1+2)
      linarith
    change a ≤ (d * (1 + e) + 1) * c
    linarith [mul_le_mul_of_nonneg_left hbc hd.le]

lemma loss_bounds {x : ℝ} (hx : 0 < x) (N n : ℕ) (hn : n ≤ N) :
    ((n : ℝ)^2 - 1) / (2 * (x + 2 * N)) ≤ loss n x ∧
    loss n x ≤ ((n : ℝ)^2 + 3) / (2 * x) * (1 + 2 * (N + 2) / x) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [loss, Nat.cast_zero, sub_self, zero_pow (by decide : 2 ≠ 0), zero_sub]
    exact ⟨div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity), by positivity⟩
  | one =>
    have h01 : 0 ≤ loss 1 x := by
      exact sub_nonneg.mpr (Real.log_le_log (besselI_pos_int _ hx)
        (by simpa using (T001_81.besselI_strictAnti_nat hx).antitone (by decide : 0 ≤ 1)))
    have h12 : loss 1 x ≤ loss 2 x := by
      exact sub_le_sub_left (Real.log_le_log (besselI_pos_int _ hx)
        ((T001_81.besselI_strictAnti_nat hx).antitone (by decide : 1 ≤ 2))) _
    have hb := (loss_step 0 hx).2
    rw [show loss 0 x = 0 by simp [loss], sub_zero] at hb
    constructor
    · simpa using h01
    refine h12.trans (hb.trans ?_)
    push_cast
    rw [show ((1 : ℝ)^2 + 3) / (2 * x) = 2 * (0 + 1) / x by ring]
    gcongr; exact Nat.cast_nonneg _
  | more n ih _ =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := loss_step n hx
    have hn' : (n : ℝ) + 2 ≤ N := by exact_mod_cast hn
    push_cast
    constructor
    · have h5 : 2 * (n + 1) / (x + 2 * N) ≤ 2 * (n + 1) / (x + 2 * (n + 1)) := by
        gcongr; linarith
      calc
        _ = ((n : ℝ)^2 - 1) / (2 * (x + 2 * N)) + 2 * (n + 1) / (x + 2 * N) := by field_simp; ring
        _ ≤ _ := by linarith
    · have h5 : 2 * (n + 1) / x * (1 + 2 * (n + 2) / x) ≤
          2 * (n + 1) / x * (1 + 2 * (N + 2) / x) := by gcongr; omega
      calc
        _ ≤ ((n : ℝ)^2 + 3) / (2 * x) * (1 + 2 * (N + 2) / x) +
            2 * (n + 1) / x * (1 + 2 * (N + 2) / x) := by linarith
        _ = _ := by ring


lemma loss_limit {n : ℝ → ℕ} {s : ℝ}
    (hs : Tendsto (fun x => (n x : ℝ)^2 / x) atTop (𝓝 s)) :
    Tendsto (fun x => loss (n x) x) atTop (𝓝 (s / 2)) := by
  have hi : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hn : Tendsto (fun x => (n x : ℝ) / x) atTop (𝓝 0) := by
    have h := (hs.div_atTop (tendsto_id (α := ℝ))).sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp
    rw [div_div, ← pow_two, ← div_pow, Real.sqrt_sq (by positivity)]
  have hl := (hs.sub hi).div ((hn.const_mul 2).const_add 1 |>.const_mul 2) (by norm_num)
  have hu := ((hs.add (hi.const_mul 3)).div_const 2).mul
    (((hn.add (hi.const_mul 2)).const_mul 2).const_add 1)
  norm_num at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    refine le_trans (le_of_eq ?_) (loss_bounds hx (n x) _ le_rfl).1
    dsimp
    field_simp
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    refine le_trans (loss_bounds hx (n x) _ le_rfl).2 (le_of_eq ?_)
    ring

/-- Gaussian transition on the square-root scale, including bounded orders. -/
theorem gaussian_limit {n : ℝ → ℤ} {s : ℝ}
    (hs : Tendsto (fun x => (n x : ℝ)^2 / x) atTop (𝓝 s)) :
    Tendsto (fun x => besselI (n x) x / besselI 0 x) atTop (𝓝 (exp (-(s / 2)))) := by
  have ha : Tendsto (fun x => ((n x).natAbs : ℝ)^2 / x) atTop (𝓝 s) := by
    simpa [Nat.cast_natAbs, sq_abs] using hs
  refine (loss_limit ha).neg.rexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [loss]
  rw [neg_sub, Real.exp_sub, Real.exp_log (besselI_pos_int _ hx),
    Real.exp_log (besselI_pos_int _ hx), LeanHEP.Topics.StrongCP.SmallVolumeConverse.besselI_natAbs]

/-- Signed truncation error at positive x. The Bessel denominator is positive
by T001_93.besselI_pos_int. -/
def err (K : ℕ) (n : ℤ) (x : ℝ) : ℝ :=
  besselI n x / besselI 0 x -
    ∑ k ∈ Finset.range (K + 1), (rPoly k).eval ((n : ℝ)^2) / x ^ k

lemma floor_limit (c : ℝ) :
    Tendsto (fun y : ℝ => (⌊c * y⌋ : ℝ) / y) atTop (𝓝 c) := by
  have h : Tendsto (fun y : ℝ => c - 1 / y) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_id (α := ℝ)) |>.const_sub c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [le_div_iff₀ hy, sub_mul, div_mul_cancel₀ _ hy.ne']
    linarith [Int.lt_floor_add_one (c * y)]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact (div_le_iff₀ hy).mpr (Int.floor_le _)

lemma moving_term (k : ℕ) {m y : ℝ → ℝ} {s : ℝ}
    (hs : 0 < s) (hy : Tendsto y atTop atTop)
    (h : Tendsto (fun x => m x / y x) atTop (𝓝 s)) :
    Tendsto (fun x => (rPoly k).eval (m x) / y x ^ k) atTop (𝓝 (lead k * s ^ k)) := by
  have hm : Tendsto m atTop atTop := by
    refine (h.pos_mul_atTop hs hy).congr' ?_
    filter_upwards [hy.eventually_gt_atTop 0] with x hx using div_mul_cancel₀ _ hx.ne'
  refine (((scaled_coeff k).comp hm).mul (h.pow k)).congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0, hy.eventually_gt_atTop 0] with x hx hyx
  dsimp
  rw [div_pow]
  field_simp

/-- The remainder of the limiting exponential series. -/
def remainder (K : ℕ) (s : ℝ) : ℝ :=
  exp (-(s / 2)) - ∑ k ∈ Finset.range (K+1), lead k * s ^ k

/-- At square-root growth the unscaled error converges to a finite limit. -/
theorem error_sqrt (K : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => err K ⌊c * √x⌋ x) atTop (𝓝 (remainder K (c^2))) := by
  have hs : Tendsto (fun x : ℝ => (⌊c * √x⌋ : ℝ)^2 / x) atTop (𝓝 (c^2)) := by
    refine (((floor_limit c).comp Real.tendsto_sqrt_atTop).pow 2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp
    rw [div_pow, Real.sq_sqrt hx.le]
  exact (gaussian_limit hs).sub (tendsto_finsetSum _ fun k _ =>
    moving_term k (sq_pos_of_ne_zero hc) tendsto_id hs)

theorem remainder_ne (K : ℕ) {s : ℝ} (hs : 0 < s) : remainder K s ≠ 0 := by
  let z := -(s / 2)
  have hz : (0 : ℝ) ≠ z := by unfold z; linarith
  have hd (k : ℕ) {y : ℝ} (hy : y ∈ uIcc 0 z) :
      iteratedDerivWithin k Real.exp (uIcc 0 z) y = exp y := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hz) contDiff_exp.contDiffAt hy,
      iteratedDeriv_eq_iterate, iter_deriv_exp]
  have hsub : uIoo 0 z ⊆ uIcc 0 z := Ioo_subset_Icc_self
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin K exp (uIcc 0 z)) (uIoo 0 z) :=
    differentiable_exp.differentiableOn.congr fun _ h => hd K (hsub h)
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange hz contDiff_exp.contDiffOn hdiff
  rw [hd _ (hsub hy), sub_zero] at he
  have hp : taylorWithinEval exp K (uIcc 0 z) 0 z =
      ∑ k ∈ Finset.range (K + 1), lead k * s ^ k := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd k left_mem_uIcc, exp_zero, smul_eq_mul, sub_zero, show z = -1 / 2 * s by
      unfold z; ring, mul_pow, lead]
    ring
  rw [hp] at he
  unfold remainder
  rw [he]
  exact div_ne_zero (mul_ne_zero (exp_pos y).ne' (pow_ne_zero _ hz.symm)) (by positivity)

/-- Thus the fixed-order O(x^(-K-1)) error constant cannot be uniform here. -/
theorem error_sqrt_scaled (K : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => |err K ⌊c * √x⌋ x| * x^(K+1)) atTop atTop :=
  (error_sqrt K hc).abs.pos_mul_atTop (abs_pos.mpr (remainder_ne K (sq_pos_of_ne_zero hc)))
    (tendsto_pow_atTop (by omega))

lemma linear_ratio {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => besselI ⌊c * x⌋ x / besselI 0 x) atTop (𝓝 0) := by
  let n := fun x : ℝ => ⌊c * x⌋.natAbs
  have hn : Tendsto (fun x => (n x : ℝ) / x) atTop (𝓝 |c|) := by
    refine (floor_limit c).abs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [n, abs_div, abs_of_pos hx, Nat.cast_natAbs]
  have hi : Tendsto (fun x : ℝ => 1 / x^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have hh := ((hn.pow 2).sub hi).div ((hn.const_mul 2).const_add 1 |>.const_mul 2)
    (by positivity)
  have hp : 0 < (|c| ^ 2 - 0) / (2 * (1 + 2 * |c|)) := by rw [sub_zero]; positivity
  have ht : Tendsto (fun x => loss (n x) x) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (hh.pos_mul_atTop hp tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    refine le_trans (le_of_eq ?_) (loss_bounds hx (n x) _ le_rfl).1
    dsimp
    field_simp
  refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, loss, neg_sub, Real.exp_sub, Real.exp_log (besselI_pos_int _ hx),
    n, LeanHEP.Topics.StrongCP.SmallVolumeConverse.besselI_natAbs]


/-- Linear growth gives a nonzero leading error at scale x^K.
At K = 0 this says the signed error tends to −1. -/
theorem error_linear (K : ℕ) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => err K ⌊c * x⌋ x / x ^ K) atTop (𝓝 (-(lead K * (c^2)^K))) := by
  induction K with
  | zero =>
    simpa [err, lead, rPoly_zero] using (linear_ratio hc).sub_const 1
  | succ k ih =>
    have h : Tendsto (fun x : ℝ => (⌊c * x⌋ : ℝ)^2 / x^2) atTop (𝓝 (c^2)) := by
      simpa only [div_pow] using (floor_limit c).pow 2
    have hm := moving_term (k+1) (sq_pos_of_ne_zero hc) (tendsto_pow_atTop (by decide)) h
    have hh := (ih.div_atTop tendsto_id).sub hm
    rw [zero_sub] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [err, id_eq]
    rw [Finset.sum_range_succ _ (k+1), ← pow_mul, mul_comm 2, pow_mul, pow_succ]
    field_simp
    ring

/-- At every positive truncation order the unscaled absolute error diverges
along a nonzero linear slope. -/
theorem error_linear_unbounded {K : ℕ} (hk : 0 < K) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => |err K ⌊c * x⌋ x|) atTop atTop := by
  have hp := abs_pos.mpr (neg_ne_zero.mpr (mul_ne_zero (lead_ne K)
    (pow_ne_zero K (pow_ne_zero 2 hc))))
  refine ((error_linear K hc).abs.pos_mul_atTop hp (tendsto_pow_atTop hk.ne')).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [abs_div, abs_of_pos (pow_pos hx K), div_mul_cancel₀ _ (pow_pos hx K).ne']

/-- Both floor rules give zero error identically at slope zero. -/
theorem error_zero (K : ℕ) (x : ℝ) (hx : 0 < x) : err K 0 x = 0 := by
  have hz : ∀ k : ℕ, (rPoly (k+1)).eval 0 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have h := rPoly_convolution 0 (k+1)
      rw [Finset.sum_range_succ', Finset.sum_range_succ] at h
      have hsum : ∑ j ∈ Finset.range k, a 0 (j+1) *
          (rPoly (k+1-(j+1))).eval ((↑(0 : ℤ) : ℝ)^2) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show k+1-(j+1) = k-j-1+1 by omega]
        simp [ih (k-j-1) (by omega)]
      rw [hsum] at h
      simpa [rPoly_zero] using h
  unfold err
  rw [div_self (besselI_pos_int _ hx).ne', Finset.sum_range_succ']
  simp [hz, rPoly_zero]


/-! ## Headline provenance

The complete list of registry links is in claims.yaml. -/

def sourceRecord (id decl : String) (first last : ℕ) (limits : List String) :
    ProvenanceRecord where
  registryId := "Ai:2020ptm#" ++ id
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_154." ++ decl
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := first
    lineEnd := last
    latexLabel := if id == "EQ-16" then some "eq:approx0" else none
  }
  assumptions := []
  validityLimits := limits
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .max
  }

def expansionRecord (decl : String) : ProvenanceRecord :=
  sourceRecord "EQ-16" decl 1999 2026 ["Ai:2020ptm#LIMIT-02", "Ai:2020ptm#LIMIT-04"]

def ray_crossing_provenance : ProvenanceRecord := expansionRecord "ray_crossing"

def threshold_bounds_provenance : ProvenanceRecord := expansionRecord "threshold_bounds"

def equality_before_threshold_provenance : ProvenanceRecord :=
  expansionRecord "equality_before_threshold"

def rPoly_top_provenance : ProvenanceRecord := expansionRecord "rPoly_top"

def gaussian_limit_provenance : ProvenanceRecord := expansionRecord "gaussian_limit"

def error_sqrt_scaled_provenance : ProvenanceRecord :=
  sourceRecord "LIMIT-04" "error_sqrt_scaled" 2069 2070 []

def error_linear_unbounded_provenance : ProvenanceRecord :=
  sourceRecord "LIMIT-04" "error_linear_unbounded" 2069 2070 []

end

end LeanHEP.Topics.StrongCP.Extensions.T001_154
