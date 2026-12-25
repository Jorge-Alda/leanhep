import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_98
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.Algebra.Polynomial

/-!
# All-order Bessel asymptotics and the threshold of the printed tail estimate (T001-147)

## Large argument (integer order `n`, every truncation order `K`)

* `scaledBessel_expansion`: `√(2πx) e^{-x} I_n(x) = ∑_{k ≤ K} a_k(n) x^{-k} + O(x^{-(K+1)})`,
  with `a_0 = 1` and `a_{k+1} = a_k ((k+1/2)² - n²) / (2(k+1))`.
* `besselRatio_expansion`: `I_n(x)/I_0(x) = ∑_{k ≤ K} r_k(n²) x^{-k} + O(x^{-(K+1)})`, where the
  `r_k` are real polynomials with `∑_{j ≤ k} a_j(0) r_{k-j} = a_k(n)`.

## The tail `T(x,M) = ∑_{k ≥ M} I_k(2x)` against the printed `R(x,M)`, on `M > ex`

* `tail_lt_printedBound_iff_forall`: for `x > 0`, `T < R` for every `M > ex` if and only if
  `x² - (e-1)x ≤ 1/12`.
* `printedBound_lt_tail_succ`: for every `x > 0`, `R < T` persists from `M` to `M + 1`.
* `printedBound_threshold`: if `x > 0` and `x² - (e-1)x > 1/12`, there is `M₀ > ex` such that, for `M > ex`,
  `R < T` exactly when `M₀ ≤ M`.

Signed-By: @Jorge-Alda | model: claude-sonnet-5-6 | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_147

noncomputable section

open Real Filter Topology Set MeasureTheory Asymptotics Polynomial
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions.T001_98
open scoped Nat

/-! ## Coefficients -/

/-- `a_k` as a polynomial in the variable `m = n²`. -/
def aPoly : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => aPoly k * (C (((k : ℝ) + 1 / 2) ^ 2) - X) * C (1 / (2 * ((k : ℝ) + 1)))

/-- The coefficient `a_k(n)` of `x^{-k}` in `√(2πx) e^{-x} I_n(x)`. -/
def a (n : ℤ) (k : ℕ) : ℝ := (aPoly k).eval ((n : ℝ) ^ 2)

@[simp] lemma a_zero (n : ℤ) : a n 0 = 1 := by simp [a, aPoly]

/-- Recurrence in the order `k` of the expansion. -/
theorem a_succ (n : ℤ) (k : ℕ) :
    a n (k + 1) = a n k * (((k : ℝ) + 1 / 2) ^ 2 - (n : ℝ) ^ 2) / (2 * ((k : ℝ) + 1)) := by
  simp only [a, aPoly, eval_mul, eval_sub, eval_C, eval_X]
  ring

def Q (y : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, ((j : ℝ) + 1 / 2 + y)

lemma Q_succ (y : ℝ) (k : ℕ) : Q y (k + 1) = Q y k * ((k : ℝ) + 1 / 2 + y) :=
  Finset.prod_range_succ _ _

lemma a_eq_prod (n : ℤ) (k : ℕ) :
    a n k = Q n k * Q (-n) k / ((k ! : ℝ) * 2 ^ k) := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    rw [a_succ, ih]
    rw [Q_succ, Q_succ, Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring

lemma Q_shift_down (y : ℝ) (k : ℕ) : Q (y - 1) (k + 1) = Q y k * (y - 1 / 2) := by
  unfold Q
  rw [Finset.prod_range_succ']
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by push_cast; ring
  · push_cast; ring

lemma Q_shift_up (y : ℝ) (k : ℕ) :
    Q (y + 1) k * (y + 1 / 2) = Q y (k + 1) := by
  unfold Q
  rw [Finset.prod_range_succ']
  congr 1
  · exact Finset.prod_congr rfl fun j _ => by push_cast; ring
  · push_cast; ring

/-- Recurrence in the Bessel order. -/
theorem a_order_recurrence (n : ℤ) (k : ℕ) :
    a (n + 1) (k + 1) = a (n - 1) (k + 1) - 2 * (n : ℝ) * a n k := by
  have key : ∀ y : ℝ, Q (y + 1) (k + 1) * Q (-(y + 1)) (k + 1) = -(Q (-y) k * Q y (k + 2)) := by
    intro y
    rw [show -(y + 1) = -y - 1 by ring, Q_shift_down, ← Q_shift_up y (k + 1)]
    ring
  have h1 := key n
  have h2 := key (-n)
  rw [neg_neg, show -(-(n : ℝ) + 1) = (n : ℝ) - 1 by ring,
    show -(n : ℝ) + 1 = -((n : ℝ) - 1) by ring] at h2
  have e1 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have e2 : ((n - 1 : ℤ) : ℝ) = (n : ℝ) - 1 := by push_cast; ring
  rw [a_eq_prod, a_eq_prod, a_eq_prod, e1, e2, h1, mul_comm (Q ((n : ℝ) - 1) (k + 1)), h2]
  have hs : ∀ y : ℝ, Q y (k + 2) = Q y k * ((k : ℝ) + 1 / 2 + y) * ((k : ℝ) + 3 / 2 + y) := by
    intro y
    rw [Q_succ, Q_succ]
    push_cast; ring
  rw [hs, hs, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

/-! ## Watson lemma on `[0, √2/2]` -/

def gm (j : ℕ) (x : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), s ^ (2 * j) * exp (-(2 * x) * s ^ 2)

def hp (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, ((i : ℝ) + 1 / 2)

lemma Gamma_half (j : ℕ) : Real.Gamma ((j : ℝ) + 1 / 2) = √π * hp j := by
  induction j with
  | zero => simp [hp, ← Real.Gamma_one_half_eq]
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℝ) + 1 / 2 = ((j : ℝ) + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih]
    simp only [hp, Finset.prod_range_succ]
    ring

lemma gm_eq (j : ℕ) {x : ℝ} (hx : 0 < x) :
    gm j x = √π * hp j / (2 * (2 * x) ^ j * √(2 * x)) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * j : ℕ) : ℝ)) (b := 2 * x)
    two_pos (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) (by positivity)
  simp only [Real.rpow_natCast, Real.rpow_two] at h
  rw [gm, h, show (((2 * j : ℕ) : ℝ) + 1) / 2 = (j : ℝ) + 1 / 2 by push_cast; ring, Gamma_half,
    show -(((2 * j : ℕ) : ℝ) + 1) / 2 = -((j : ℝ) + 1 / 2) by push_cast; ring,
    Real.rpow_neg (by positivity), Real.rpow_add (by positivity), Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  field_simp

lemma gm_integrable (j : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun s : ℝ => s ^ (2 * j) * exp (-(2 * x) * s ^ 2)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 2 * x) (by positivity)
    (s := ((2 * j : ℕ) : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simpa only [Real.rpow_natCast] using h

lemma exp_bigO (N : ℕ) :
    (fun x : ℝ => exp (-x)) =O[atTop] fun x => (x ^ N)⁻¹ := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop one_pos (-(N : ℝ))).isBigO
  refine h.congr' (Eventually.of_forall fun x => by simp) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_neg hx.le, Real.rpow_natCast]

lemma sqrt_exp_bigO (N : ℕ) :
    (fun x : ℝ => √(2 * π * x) * exp (-x)) =O[atTop] fun x => (x ^ N)⁻¹ := by
  have h1 : (fun x : ℝ => √(2 * π * x)) =O[atTop] fun x => x := by
    refine IsBigO.of_bound (2 * π) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (by linarith), sqrt_le_iff]
    have h6 : 1 ≤ 2 * π := by linarith [pi_gt_three]
    have hx0 : 0 ≤ x := by linarith
    refine ⟨by positivity, ?_⟩
    have : x ≤ x ^ 2 := by nlinarith
    calc 2 * π * x ≤ (2 * π) ^ 2 * x ^ 2 := by
          gcongr
          exact le_self_pow₀ h6 two_ne_zero
      _ = _ := by ring
  refine (h1.mul (exp_bigO (N + 1))).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [pow_succ]
  field_simp

lemma watson (g : ℝ → ℝ) (d : ℕ → ℝ) (K : ℕ) (C₀ : ℝ)
    (hg : ContinuousOn (fun s => g (s ^ 2)) (Icc 0 (√2 / 2)))
    (hb : ∀ w ∈ Icc (0 : ℝ) (1 / 2),
      |g w - ∑ j ∈ Finset.range (K + 1), d j * w ^ j| ≤ C₀ * w ^ (K + 1)) :
    (fun x => √(2 * π * x) / π * (∫ s in (0 : ℝ)..(√2 / 2), 2 * g (s ^ 2) * exp (-(2 * x) * s ^ 2))
      - ∑ j ∈ Finset.range (K + 1), d j * hp j / 2 ^ j / x ^ j)
      =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
  set c : ℝ := √2 / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [hc, div_pow, sq_sqrt (by norm_num)]; norm_num
  have hC0 : 0 ≤ C₀ := by
    have h := (abs_nonneg _).trans (hb (1 / 2) ⟨by norm_num, le_rfl⟩)
    exact nonneg_of_mul_nonneg_left h (by positivity)
  set F : ℕ → ℝ → ℝ → ℝ := fun j x s => s ^ (2 * j) * exp (-(2 * x) * s ^ 2) with hF
  have hFint : ∀ j x, IntervalIntegrable (F j x) volume 0 c := fun j x =>
    Continuous.intervalIntegrable (by simp only [hF]; fun_prop) _ _
  -- tails
  have htail : ∀ j, (fun x => √(2 * π * x) * (gm j x - ∫ s in (0 : ℝ)..c, F j x s))
      =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
    intro j
    have h1 : (fun x => gm j x - ∫ s in (0 : ℝ)..c, F j x s) =O[atTop] fun x => exp (-x) := by
      refine IsBigO.of_bound (exp 1 * gm j 1) ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := by linarith
      have hi := gm_integrable j hx0
      have hsplit : gm j x - ∫ s in (0 : ℝ)..c, F j x s = ∫ s in Ioi c, F j x s := by
        have := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := c) (f := F j x) hi
          (hi.mono_set (Ioi_subset_Ioi hc0))
        rw [gm]; simp only [hF] at this ⊢; linarith
      have hnn : 0 ≤ ∫ s in Ioi c, F j x s :=
        setIntegral_nonneg measurableSet_Ioi fun s hs => by
          have : 0 ≤ s := hc0.trans (le_of_lt hs)
          simp only [hF]; positivity
      rw [hsplit, Real.norm_of_nonneg hnn, Real.norm_of_nonneg (exp_pos _).le]
      have hi1 := gm_integrable j one_pos
      have hle : ∫ s in Ioi c, F j x s ≤ ∫ s in Ioi c, exp (1 - x) * F j 1 s := by
        refine setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hc0))
          ((hi1.mono_set (Ioi_subset_Ioi hc0)).const_mul _) measurableSet_Ioi fun s hs => ?_
        have hs0 : 0 ≤ s := hc0.trans (le_of_lt hs)
        have hs2 : 1 / 2 ≤ s ^ 2 := by
          rw [← hc2]; exact pow_le_pow_left₀ hc0 (le_of_lt hs) 2
        simp only [hF]
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith
      have hmono : ∫ s in Ioi c, F j 1 s ≤ gm j 1 := by
        refine setIntegral_mono_set hi1 ?_ (Eventually.of_forall (Ioi_subset_Ioi hc0))
        refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
        have : 0 ≤ s := le_of_lt hs
        simp only [Pi.zero_apply]; positivity
      refine hle.trans ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hmono (exp_pos _).le).trans (le_of_eq ?_)
      rw [sub_eq_add_neg, Real.exp_add]; ring
    exact ((isBigO_refl (fun x : ℝ => √(2 * π * x)) atTop).mul h1).trans (sqrt_exp_bigO _)
  -- remainder
  have hrem : (fun x => √(2 * π * x) / π *
      ((∫ s in (0 : ℝ)..c, 2 * g (s ^ 2) * exp (-(2 * x) * s ^ 2))
        - ∑ j ∈ Finset.range (K + 1), 2 * d j * ∫ s in (0 : ℝ)..c, F j x s))
      =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
    refine IsBigO.of_bound (C₀ * hp (K + 1) / 2 ^ (K + 1)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hgi : IntervalIntegrable (fun s => 2 * g (s ^ 2) * exp (-(2 * x) * s ^ 2)) volume 0 c := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hc0]
      exact (continuousOn_const.mul hg).mul (Continuous.continuousOn (by fun_prop))
    have hsi : IntervalIntegrable
        (fun s => ∑ j ∈ Finset.range (K + 1), 2 * d j * F j x s) volume 0 c :=
      Continuous.intervalIntegrable (by simp only [hF]; fun_prop) _ _
    have heq : (∫ s in (0 : ℝ)..c, 2 * g (s ^ 2) * exp (-(2 * x) * s ^ 2))
        - ∑ j ∈ Finset.range (K + 1), 2 * d j * ∫ s in (0 : ℝ)..c, F j x s
        = ∫ s in (0 : ℝ)..c, (2 * g (s ^ 2) * exp (-(2 * x) * s ^ 2)
          - ∑ j ∈ Finset.range (K + 1), 2 * d j * F j x s) := by
      rw [intervalIntegral.integral_sub hgi hsi, intervalIntegral.integral_finsetSum
        (fun j _ => (hFint j x).const_mul _)]
      simp only [intervalIntegral.integral_const_mul]
    have hbound : ‖∫ s in (0 : ℝ)..c, (2 * g (s ^ 2) * exp (-(2 * x) * s ^ 2)
          - ∑ j ∈ Finset.range (K + 1), 2 * d j * F j x s)‖
        ≤ ∫ s in (0 : ℝ)..c, 2 * C₀ * F (K + 1) x s := by
      refine intervalIntegral.norm_integral_le_of_norm_le hc0
        (Eventually.of_forall fun s hs => ?_) ((hFint _ x).const_mul _)
      have hs0 : 0 ≤ s := le_of_lt hs.1
      have hw : s ^ 2 ∈ Icc (0 : ℝ) (1 / 2) :=
        ⟨sq_nonneg _, hc2 ▸ pow_le_pow_left₀ hs0 hs.2 2⟩
      have hsum : ∑ j ∈ Finset.range (K + 1), 2 * d j * F j x s =
          2 * (∑ j ∈ Finset.range (K + 1), d j * (s ^ 2) ^ j) * exp (-(2 * x) * s ^ 2) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by simp only [hF, pow_mul]; ring
      rw [hsum, ← sub_mul, ← mul_sub, norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
      have := hb _ hw
      simp only [hF, pow_mul]
      calc 2 * |g (s ^ 2) - ∑ j ∈ Finset.range (K + 1), d j * (s ^ 2) ^ j|
              * exp (-(2 * x) * s ^ 2)
          ≤ 2 * (C₀ * (s ^ 2) ^ (K + 1)) * exp (-(2 * x) * s ^ 2) := by gcongr
        _ = _ := by ring
    have hup : ∫ s in (0 : ℝ)..c, F (K + 1) x s ≤ gm (K + 1) x := by
      rw [intervalIntegral.integral_of_le hc0]
      refine setIntegral_mono_set (gm_integrable _ hx) ?_ (Eventually.of_forall Ioc_subset_Ioi_self)
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have : 0 ≤ s := le_of_lt hs
      simp only [Pi.zero_apply]; positivity
    rw [heq, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ √(2 * π * x) / π),
      Real.norm_of_nonneg (by positivity : 0 ≤ (x ^ (K + 1))⁻¹)]
    have hb2 : ∫ s in (0 : ℝ)..c, 2 * C₀ * F (K + 1) x s ≤ 2 * C₀ * gm (K + 1) x := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hup (by positivity)
    refine (mul_le_mul_of_nonneg_left (hbound.trans hb2) (by positivity)).trans (le_of_eq ?_)
    have hs : √(2 * π * x) = √π * √(2 * x) := by
      rw [← Real.sqrt_mul pi_pos.le]; ring_nf
    have hpi : √π * √π = π := mul_self_sqrt pi_pos.le
    have h2x : √(2 * x) ≠ 0 := by positivity
    rw [gm_eq _ hx, hs, mul_pow]
    field_simp
    rw [sq_sqrt pi_pos.le]
  -- assemble
  have hsum : (fun x => ∑ j ∈ Finset.range (K + 1),
      (2 * d j / π) * (√(2 * π * x) * (gm j x - ∫ s in (0 : ℝ)..c, F j x s)))
      =O[atTop] fun x => (x ^ (K + 1))⁻¹ :=
    IsBigO.fun_sum fun j _ => (htail j).const_mul_left _
  refine (hrem.sub hsum).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hmain : ∀ j, √(2 * π * x) / π * (2 * d j * gm j x) = d j * hp j / 2 ^ j / x ^ j := by
    intro j
    have hs : √(2 * π * x) = √π * √(2 * x) := by
      rw [← Real.sqrt_mul pi_pos.le]; ring_nf
    have h2x : √(2 * x) ≠ 0 := by positivity
    rw [gm_eq _ hx, hs, mul_pow]
    field_simp
    rw [sq_sqrt pi_pos.le]
  rw [← Finset.sum_congr rfl fun j (_ : j ∈ Finset.range (K + 1)) => hmain j, mul_sub,
    Finset.mul_sum, sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ## The amplitude `(1 - w)^(-1/2)` -/

def cb (j : ℕ) : ℝ := hp j / (j ! : ℝ)

lemma choose_half (j : ℕ) : Ring.choose ((1 / 2 : ℝ) + j - 1) j = cb j := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) j
  have hm : Ring.choose ((1 / 2 : ℝ) + j - 1) j = Ring.multichoose (1 / 2 : ℝ) j := by
    rw [Ring.choose, show (1 / 2 : ℝ) + j - 1 - j + 1 = 1 / 2 by ring]
  have ha : ∀ k : ℕ, (ascPochhammer ℕ k).smeval (1 / 2 : ℝ) = hp k := by
    intro k
    induction k with
    | zero => simp [hp]
    | succ k ih =>
      rw [ascPochhammer_succ_right, smeval_mul, ih]
      simp [hp, Finset.prod_range_succ, smeval_add, smeval_X, smeval_natCast, add_comm]
  rw [ha, nsmul_eq_mul] at h
  rw [hm, cb, eq_div_iff (by positivity), mul_comm, h]

lemma amp_bound (K : ℕ) : ∃ C₀ : ℝ, ∀ w ∈ Icc (0 : ℝ) (1 / 2),
    |1 / √(1 - w) - ∑ j ∈ Finset.range (K + 1), cb j * w ^ j| ≤ C₀ * w ^ (K + 1) := by
  have h := one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)
  obtain ⟨r, hr, C₀, hC, hb⟩ := h.uniform_geometric_approx' (r' := 3 / 4) (by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]; norm_num)
  refine ⟨C₀ * (r / (3 / 4)) ^ (K + 1), fun w hw => ?_⟩
  have h1 := hb w (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hw.1]
    refine lt_of_le_of_lt hw.2 ?_
    norm_num) (K + 1)
  have hsum : (FormalMultilinearSeries.ofScalars ℝ
      fun n : ℕ => Ring.choose ((1 / 2 : ℝ) + n - 1) n).partialSum (K + 1) w =
      ∑ j ∈ Finset.range (K + 1), cb j * w ^ j := by
    unfold FormalMultilinearSeries.partialSum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, choose_half, smul_eq_mul]
  rw [hsum, zero_add, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg hw.1] at h1
  refine h1.trans (le_of_eq ?_)
  push_cast
  rw [mul_assoc, ← mul_pow]
  ring_nf

/-! ## Expansion of the scaled Bessel function -/

/-- `√(2πx) e^{-x} I_n(x)`. -/
def scaledBessel (n : ℤ) (x : ℝ) : ℝ := √(2 * π * x) * exp (-x) * besselI n x

lemma sin_half_sq (t : ℝ) : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
  have h := Real.cos_two_mul' (t / 2)
  rw [show 2 * (t / 2) = t by ring] at h
  linarith [sin_sq_add_cos_sq (t / 2)]

/-- Change of variable `s = sin (t/2)` on `[0, π/2]`. -/
lemma half_angle (x : ℝ) (P : ℝ → ℝ) (hP : Continuous P) :
    ∫ t in (0 : ℝ)..(π / 2), exp (-(2 * x) * sin (t / 2) ^ 2) * P (sin (t / 2) ^ 2) =
      ∫ s in (0 : ℝ)..(√2 / 2),
        2 * (P (s ^ 2) * (1 / √(1 - s ^ 2))) * exp (-(2 * x) * s ^ 2) := by
  set G : ℝ → ℝ := fun s => 2 * (P (s ^ 2) * (1 / √(1 - s ^ 2))) * exp (-(2 * x) * s ^ 2) with hG
  have hcos : ∀ t ∈ uIcc (0 : ℝ) (π / 2), 0 < cos (t / 2) := by
    intro t ht
    rw [uIcc_of_le (by positivity)] at ht
    exact cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩
  have hsq : ∀ t ∈ uIcc (0 : ℝ) (π / 2), √(1 - sin (t / 2) ^ 2) = cos (t / 2) := by
    intro t ht
    rw [← cos_sq', sqrt_sq (hcos t ht).le]
  have h := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := π / 2)
    (f := fun t => sin (t / 2)) (f' := fun t => cos (t / 2) / 2) (g := G)
    (fun t _ => (((hasDerivAt_id t).div_const 2).sin).congr_deriv (by simp [div_eq_mul_inv]))
    (by fun_prop) (by
      rintro _ ⟨t, ht, rfl⟩
      have h0 : 1 - sin (t / 2) ^ 2 ≠ 0 := by
        rw [← cos_sq']; exact pow_ne_zero 2 (hcos t ht).ne'
      have h1 : √(1 - sin (t / 2) ^ 2) ≠ 0 := by rw [hsq t ht]; exact (hcos t ht).ne'
      refine ContinuousAt.continuousWithinAt ?_
      simp only [hG]
      have : ContinuousAt (fun s : ℝ => 1 / √(1 - s ^ 2)) (sin (t / 2)) :=
        continuousAt_const.div (by fun_prop) h1
      exact (continuousAt_const.mul (((hP.comp (continuous_pow 2)).continuousAt).mul this)).mul
        (by fun_prop))
  rw [show sin (0 / 2) = 0 by simp, show sin (π / 2 / 2) = √2 / 2 by
    rw [show π / 2 / 2 = π / 4 by ring, sin_pi_div_four]] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [Function.comp_apply, hG]
  rw [hsq t ht]
  have := (hcos t ht).ne'
  field_simp

lemma scaled_split (n : ℤ) (P : ℝ → ℝ) (hP : Continuous P)
    (hPc : ∀ t : ℝ, cos (n * t) = P (sin (t / 2) ^ 2)) (N : ℕ) :
    (fun x => scaledBessel n x - √(2 * π * x) / π *
      ∫ s in (0 : ℝ)..(√2 / 2), 2 * (P (s ^ 2) * (1 / √(1 - s ^ 2))) * exp (-(2 * x) * s ^ 2))
      =O[atTop] fun x => (x ^ N)⁻¹ := by
  refine IsBigO.trans ?_ (sqrt_exp_bigO N)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  set f : ℝ → ℝ := fun t => exp (x * (cos t - 1)) * cos (n * t) with hf
  have hfi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v =>
    Continuous.intervalIntegrable (by simp only [hf]; fun_prop) _ _
  have h1 : scaledBessel n x = √(2 * π * x) / π * ∫ t in (0 : ℝ)..π, f t := by
    have : ∫ t in (0 : ℝ)..π, f t =
        exp (-x) * LeanHEP.Topics.StrongCP.AnalyticInsertion.coeff n x := by
      unfold LeanHEP.Topics.StrongCP.AnalyticInsertion.coeff
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hf, LeanHEP.Topics.StrongCP.AnalyticInsertion.kernel]
      rw [← mul_assoc, ← Real.exp_add]; ring_nf
    rw [this, scaledBessel, besselI]; ring
  have h2 : ∫ t in (0 : ℝ)..(π / 2), f t =
      ∫ s in (0 : ℝ)..(√2 / 2), 2 * (P (s ^ 2) * (1 / √(1 - s ^ 2))) * exp (-(2 * x) * s ^ 2) := by
    rw [← half_angle x P hP]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hf]
    rw [hPc, sin_half_sq t]; ring_nf
  have h3 : ‖∫ t in (π / 2)..π, f t‖ ≤ exp (-x) * |π - π / 2| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by linarith [pi_pos])] at ht
    have hc : cos t ≤ 0 :=
      cos_nonpos_of_pi_div_two_le_of_le ht.1.le (by linarith [ht.2, pi_pos])
    simp only [hf]
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_of_le_one_right (exp_pos _).le (by
      rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).trans (Real.exp_le_exp.2 ?_)
    nlinarith
  rw [h1, ← h2, ← mul_sub, ← intervalIntegral.integral_add_adjacent_intervals (hfi 0 (π / 2))
    (hfi (π / 2) π), add_sub_cancel_left, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ √(2 * π * x) / π), one_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ √(2 * π * x) * exp (-x))]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  rw [show π - π / 2 = π / 2 by ring, abs_of_pos (by positivity)]
  have hpi := pi_ne_zero
  have e : √(2 * π * x) / π * (rexp (-x) * (π / 2)) = √(2 * π * x) * rexp (-x) / 2 := by
    field_simp
  have : 0 ≤ √(2 * π * x) * exp (-x) := by positivity
  rw [e]
  linarith

def Sn (n : ℤ) (K : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (K + 1), a n k / x ^ k

lemma base_expansion (n : ℤ) (P : ℝ → ℝ) (hP : Continuous P)
    (hPc : ∀ t : ℝ, cos (n * t) = P (sin (t / 2) ^ 2)) (K : ℕ) (d : ℕ → ℝ) (C₀ : ℝ)
    (hb : ∀ w ∈ Icc (0 : ℝ) (1 / 2),
      |P w * (1 / √(1 - w)) - ∑ j ∈ Finset.range (K + 1), d j * w ^ j| ≤ C₀ * w ^ (K + 1))
    (hd : ∀ j, d j * hp j / 2 ^ j = a n j) :
    (fun x => scaledBessel n x - Sn n K x) =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
  have hg : ContinuousOn (fun s : ℝ => P (s ^ 2) * (1 / √(1 - s ^ 2))) (Icc 0 (√2 / 2)) := by
    refine (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.div
      (Continuous.continuousOn (by fun_prop)) fun s hs => ?_)
    have h2 : s ^ 2 ≤ (√2 / 2) ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
    rw [div_pow, sq_sqrt (by norm_num)] at h2
    exact (sqrt_pos.2 (by linarith)).ne'
  have h := watson (fun w => P w * (1 / √(1 - w))) d K C₀ hg hb
  refine ((scaled_split n P hP hPc (K + 1)).add h).congr' (Eventually.of_forall fun x => ?_)
    EventuallyEq.rfl
  simp only [hd, Sn]
  ring

lemma hp_succ (j : ℕ) : hp (j + 1) = hp j * ((j : ℝ) + 1 / 2) := by
  simp [hp, Finset.prod_range_succ]

lemma cb_succ (j : ℕ) : cb (j + 1) = cb j * ((j : ℝ) + 1 / 2) / ((j : ℝ) + 1) := by
  rw [cb, cb, hp_succ, Nat.factorial_succ]
  push_cast
  field_simp

lemma a_zero_order (j : ℕ) : cb j * hp j / 2 ^ j = a 0 j := by
  induction j with
  | zero => simp [cb, hp]
  | succ j ih =>
    rw [a_succ, ← ih, cb_succ, hp_succ, pow_succ]
    push_cast
    field_simp
    ring

lemma expansion_zero (K : ℕ) :
    (fun x => scaledBessel 0 x - Sn 0 K x) =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
  obtain ⟨C₀, h⟩ := amp_bound K
  refine base_expansion 0 (fun _ => 1) continuous_const (fun t => by simp) K cb C₀
    (fun w hw => ?_) a_zero_order
  simpa only [one_mul] using h w hw

def d1 : ℕ → ℝ
  | 0 => 1
  | j + 1 => cb (j + 1) - 2 * cb j

lemma d1_eq (j : ℕ) : d1 j * (1 / 2 - (j : ℝ)) = cb j * ((j : ℝ) + 1 / 2) := by
  cases j with
  | zero => simp [d1, cb, hp]
  | succ j =>
    simp only [d1]
    rw [cb_succ]
    push_cast
    field_simp
    ring

lemma a_one_order (j : ℕ) : d1 j * hp j / 2 ^ j = a 1 j := by
  have key : ∀ j : ℕ, a 1 j * (1 / 2 - (j : ℝ)) = a 0 j * ((j : ℝ) + 1 / 2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h0 : (j : ℝ) + 1 / 2 ≠ 0 := by positivity
      have h1 : a 1 j * (1 / 2 - (j : ℝ)) / ((j : ℝ) + 1 / 2) = a 0 j := by
        rw [ih]; field_simp
      rw [a_succ, a_succ, ← h1]
      push_cast
      field_simp
      ring
  have hj : (1 / 2 - (j : ℝ)) ≠ 0 := by
    intro h
    have : (2 * j : ℕ) = 1 := by exact_mod_cast (show (2 : ℝ) * j = 1 by linarith)
    omega
  refine mul_right_cancel₀ hj ?_
  rw [key, ← a_zero_order, show d1 j * hp j / 2 ^ j * (1 / 2 - (j : ℝ)) =
    d1 j * (1 / 2 - (j : ℝ)) * hp j / 2 ^ j by ring, d1_eq]
  ring

lemma sum_d1 (K : ℕ) (w : ℝ) : ∑ j ∈ Finset.range (K + 1), d1 j * w ^ j =
    (1 - 2 * w) * (∑ j ∈ Finset.range (K + 1), cb j * w ^ j) + 2 * cb K * w ^ (K + 1) := by
  induction K with
  | zero => simp [d1, cb, hp]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun j => cb j * w ^ j) (K + 1)]
    simp only [d1]
    ring

lemma expansion_one (K : ℕ) :
    (fun x => scaledBessel 1 x - Sn 1 K x) =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
  obtain ⟨C₀, h⟩ := amp_bound K
  refine base_expansion 1 (fun w => 1 - 2 * w) (by fun_prop)
    (fun t => by rw [Int.cast_one, one_mul]; exact sin_half_sq t) K d1 (C₀ + 2 * |cb K|)
    (fun w hw => ?_) a_one_order
  rw [sum_d1]
  have h1 := h w hw
  have hw1 : |1 - 2 * w| ≤ 1 := abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩
  have hwp : 0 ≤ w ^ (K + 1) := pow_nonneg hw.1 _
  rw [show (1 - 2 * w) * (1 / √(1 - w)) - ((1 - 2 * w) * (∑ j ∈ Finset.range (K + 1), cb j * w ^ j)
      + 2 * cb K * w ^ (K + 1)) =
    (1 - 2 * w) * (1 / √(1 - w) - ∑ j ∈ Finset.range (K + 1), cb j * w ^ j)
      - 2 * cb K * w ^ (K + 1) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hwp, abs_two, add_mul]
  refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hw1).trans h1) le_rfl

lemma scaled_recurrence (n : ℤ) {x : ℝ} (hx : 0 < x) :
    scaledBessel (n + 1) x = scaledBessel (n - 1) x - 2 * (n : ℝ) * (scaledBessel n x / x) := by
  have h := LeanHEP.Topics.StrongCP.Extensions.T001_93.besselI_recurrence_int n hx
  have h' : besselI (n + 1) x = besselI (n - 1) x - 2 * (n : ℝ) / x * besselI n x := by linarith
  simp only [scaledBessel, h']
  ring

lemma expansion_nat (K : ℕ) : ∀ m : ℕ,
    (fun x => scaledBessel m x - Sn m K x) =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simpa using expansion_zero K
  | one => simpa using expansion_one K
  | more m ih0 ih1 =>
    set n : ℤ := ((m + 1 : ℕ) : ℤ) with hn
    have e0 : ((m : ℕ) : ℤ) = n - 1 := by omega
    have e2 : ((m + 2 : ℕ) : ℤ) = n + 1 := by omega
    rw [e0] at ih0
    rw [e2]
    have hinv : (fun x : ℝ => x⁻¹) =O[atTop] fun _ => (1 : ℝ) :=
      tendsto_inv_atTop_zero.isBigO_one ℝ
    have h1 : (fun x => x⁻¹ * (scaledBessel n x - Sn n K x))
        =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
      simpa using hinv.mul ih1
    have h2 : (fun x : ℝ => a n K * (x ^ (K + 1))⁻¹) =O[atTop] fun x => (x ^ (K + 1))⁻¹ :=
      (isBigO_refl _ _).const_mul_left _
    refine (ih0.sub ((h1.add h2).const_mul_left (2 * (n : ℝ)))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hS : Sn (n + 1) K x + 2 * (n : ℝ) * (x⁻¹ * Sn n K x) =
        Sn (n - 1) K x + 2 * (n : ℝ) * (a n K * (x ^ (K + 1))⁻¹) := by
      have gen : ∀ L : ℕ, Sn (n + 1) L x + 2 * (n : ℝ) * (x⁻¹ * Sn n L x) =
          Sn (n - 1) L x + 2 * (n : ℝ) * (a n L * (x ^ (L + 1))⁻¹) := by
        intro L
        induction L with
        | zero => simp [Sn]
        | succ L ih =>
          have hs : ∀ q : ℤ, Sn q (L + 1) x = Sn q L x + a q (L + 1) / x ^ (L + 1) :=
            fun q => Finset.sum_range_succ _ _
          rw [hs, hs, hs, a_order_recurrence, pow_succ x (L + 1)]
          linear_combination (norm := (field_simp; ring)) ih
      exact gen K
    rw [scaled_recurrence n hx, div_eq_inv_mul]
    linear_combination hS

lemma a_natAbs (n : ℤ) (k : ℕ) : a (n.natAbs : ℤ) k = a n k := by
  unfold a
  congr 1
  rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- **All-order large-argument expansion.** For every integer `n` and every natural `K`,
`√(2πx) e^{-x} I_n(x) - ∑_{k ≤ K} a_k(n)/x^k = O(x^{-(K+1)})` as `x → +∞`. -/
theorem scaledBessel_expansion (n : ℤ) (K : ℕ) :
    (fun x => √(2 * π * x) * exp (-x) * besselI n x - ∑ k ∈ Finset.range (K + 1), a n k / x ^ k)
      =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
  refine (expansion_nat K n.natAbs).congr_left fun x => ?_
  simp only [scaledBessel, Sn, a_natAbs,
    LeanHEP.Topics.StrongCP.SmallVolumeConverse.besselI_natAbs]

/-! ## The ratio `I_n / I_0` -/

/-- The coefficient of `x^{-k}` in `I_n/I_0`, as a polynomial in `m = n²`. -/
def rPoly (k : ℕ) : ℝ[X] :=
  aPoly k - ∑ j : Fin k, C ((aPoly (j.val + 1)).eval 0) * rPoly (k - 1 - j.val)
termination_by k
decreasing_by omega

/-- Defining convolution `∑_{j ≤ k} a_j(0) r_{k-j}(n²) = a_k(n)`. -/
theorem rPoly_convolution (n : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), a 0 j * (rPoly (k - j)).eval ((n : ℝ) ^ 2) = a n k := by
  have hr : (rPoly k).eval ((n : ℝ) ^ 2) = a n k -
      ∑ j ∈ Finset.range k, a 0 (j + 1) * (rPoly (k - 1 - j)).eval ((n : ℝ) ^ 2) := by
    conv_lhs => rw [rPoly]
    rw [eval_sub, eval_finsetSum, ← Fin.sum_univ_eq_sum_range]
    simp [a]
  rw [Finset.sum_range_succ', a_zero, one_mul, Nat.sub_zero, hr,
    Finset.sum_congr rfl (fun j _ => by rw [show k - (j + 1) = k - 1 - j by omega])]
  ring

theorem rPoly_zero : rPoly 0 = 1 := by
  rw [rPoly]; simp [aPoly]

theorem rPoly_one_eval (m : ℝ) : (rPoly 1).eval m = -m / 2 := by
  rw [rPoly]
  simp [rPoly_zero, aPoly]
  ring

theorem rPoly_two_eval (m : ℝ) : (rPoly 2).eval m = m * (m - 2) / 8 := by
  rw [rPoly]
  simp [Fin.sum_univ_two, rPoly_zero, rPoly_one_eval, aPoly]
  ring

theorem rPoly_three_eval (m : ℝ) : (rPoly 3).eval m = -(m * (m ^ 2 - 8 * m + 13)) / 48 := by
  rw [rPoly]
  simp [Fin.sum_univ_three, rPoly_zero, rPoly_one_eval, rPoly_two_eval, aPoly]
  ring

lemma poly_inv_bigO (p : ℝ[X]) :
    (fun x : ℝ => p.eval x⁻¹) =O[atTop] fun _ => (1 : ℝ) :=
  (((Polynomial.continuous p).tendsto 0).comp tendsto_inv_atTop_zero).isBigO_one ℝ

/-- **All-order expansion of the ratio.** For every integer `n` and natural `K`,
`I_n(x)/I_0(x) - ∑_{k ≤ K} r_k(n²)/x^k = O(x^{-(K+1)})` as `x → +∞`. -/
theorem besselRatio_expansion (n : ℤ) (K : ℕ) :
    (fun x => besselI n x / besselI 0 x
      - ∑ k ∈ Finset.range (K + 1), (rPoly k).eval ((n : ℝ) ^ 2) / x ^ k)
      =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
  set r : ℕ → ℝ := fun k => (rPoly k).eval ((n : ℝ) ^ 2) with hr
  set pA : ℤ → ℝ[X] := fun q => ∑ k ∈ Finset.range (K + 1), C (a q k) * X ^ k with hpA
  set pR : ℝ[X] := ∑ k ∈ Finset.range (K + 1), C (r k) * X ^ k with hpR
  have hcoeff : ∀ (f : ℕ → ℝ) (j : ℕ), j ≤ K →
      (∑ k ∈ Finset.range (K + 1), C (f k) * X ^ k).coeff j = f j := by
    intro f j hj
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_of_le hj]
  have hdvd : X ^ (K + 1) ∣ pA n - pA 0 * pR := by
    rw [X_pow_dvd_iff]
    intro d hd
    have hd' : d ≤ K := by omega
    rw [coeff_sub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have : ∀ j ∈ Finset.range d.succ, (pA 0).coeff j * pR.coeff (d - j) = a 0 j * r (d - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hcoeff _ j (by omega), hcoeff _ (d - j) (by omega)]
    rw [Finset.sum_congr rfl this, hcoeff _ d hd', sub_eq_zero]
    exact (rPoly_convolution n d).symm
  obtain ⟨q, hq⟩ := hdvd
  have heval : ∀ (f : ℕ → ℝ) (x : ℝ), (∑ k ∈ Finset.range (K + 1), C (f k) * X ^ k).eval x⁻¹ =
      ∑ k ∈ Finset.range (K + 1), f k / x ^ k := by
    intro f x
    rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ => by simp [div_eq_mul_inv]
  have hA : ∀ m : ℤ, (fun x => scaledBessel m x - (pA m).eval x⁻¹)
      =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
    intro m
    refine (scaledBessel_expansion m K).congr_left fun x => ?_
    rw [heval]
    rfl
  have h1 : Tendsto (fun x => scaledBessel 0 x) atTop (𝓝 1) := by
    have hrem : Tendsto (fun x : ℝ => scaledBessel 0 x - (pA 0).eval x⁻¹) atTop (𝓝 0) :=
      (hA 0).trans_tendsto
        ((tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero K)).inv_tendsto_atTop)
    have hp0 : Tendsto (fun x : ℝ => (pA 0).eval x⁻¹) atTop (𝓝 ((pA 0).eval 0)) :=
      ((Polynomial.continuous (pA 0)).tendsto 0).comp tendsto_inv_atTop_zero
    have h00 : (pA 0).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, hcoeff _ 0 (Nat.zero_le _), a_zero]
    have := hrem.add hp0
    rw [zero_add, h00] at this
    exact this.congr fun x => by ring
  have hinv : (fun x => (scaledBessel 0 x)⁻¹) =O[atTop] fun _ => (1 : ℝ) :=
    (h1.inv₀ one_ne_zero).isBigO_one ℝ
  have hR : (fun x : ℝ => pR.eval x⁻¹) =O[atTop] fun _ => (1 : ℝ) := poly_inv_bigO _
  have hQ : (fun x : ℝ => x⁻¹ ^ (K + 1) * q.eval x⁻¹) =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
    refine ((isBigO_refl (fun x : ℝ => (x ^ (K + 1))⁻¹) atTop).mul (poly_inv_bigO q)).congr
      (fun x => by rw [inv_pow]) (fun x => mul_one _)
  have hnum : (fun x => (scaledBessel n x - (pA n).eval x⁻¹)
      - (scaledBessel 0 x - (pA 0).eval x⁻¹) * pR.eval x⁻¹ + x⁻¹ ^ (K + 1) * q.eval x⁻¹)
      =O[atTop] fun x => (x ^ (K + 1))⁻¹ := by
    refine ((hA n).sub ?_).add hQ
    simpa using (hA 0).mul hR
  have := hnum.mul hinv
  simp only [mul_one] at this
  refine this.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h0 : 0 < besselI 0 x := LeanHEP.Topics.StrongCP.AnalyticInsertion.besselI_zero_pos x
  have hpref : √(2 * π * x) * exp (-x) ≠ 0 := by positivity
  have hs0 : scaledBessel 0 x ≠ 0 := mul_ne_zero hpref h0.ne'
  have hratio : besselI n x / besselI 0 x = scaledBessel n x / scaledBessel 0 x := by
    rw [scaledBessel, scaledBessel, mul_div_mul_left _ _ hpref]
  have hq' := congrArg (Polynomial.eval x⁻¹) hq
  rw [eval_sub, eval_mul, eval_mul, eval_pow, eval_X] at hq'
  rw [← heval r x, ← hpR, hratio, ← hq']
  field_simp
  ring

/-! ## Comparison of the tail with the printed right-hand side -/

/-- Robbins' lower bound for the Stirling sequence. -/
lemma le_log_stirlingSeq {n : ℕ} (hn : n ≠ 0) :
    Real.log √π + 1 / (12 * n + 1) ≤ Real.log (Stirling.stirlingSeq n) := by
  let g : ℕ → ℝ := fun m =>
    Real.log (Stirling.stirlingSeq (m + 1)) - 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1)
  have hanti : Antitone g := antitone_nat_of_succ_le fun m => by
    have hs := Stirling.log_stirlingSeq_sdiff_hasSum m
    set t : ℝ := (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with ht
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 9 := by
      rw [ht, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hgeo := (hasSum_geometric_of_lt_one (r := 3 / 5 * t) (by positivity) (by linarith)).mul_left
      (t / 3)
    have hle : t / 3 * (1 - 3 / 5 * t)⁻¹ ≤
        Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
      refine hasSum_le (fun k => ?_) hgeo hs
      have hk : ∀ k : ℕ, (1 : ℝ) / 3 * (3 / 5) ^ k ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
        intro k
        have h : ∀ k : ℕ, (2 * (k : ℝ) + 3) * 3 ^ k ≤ 3 * 5 ^ k := by
          intro k
          induction k with
          | zero => norm_num
          | succ k ih =>
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have h3 : (0 : ℝ) ≤ 3 ^ k := by positivity
            rw [pow_succ, pow_succ]; push_cast; nlinarith
        rw [div_pow, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        linarith [h k]
      calc t / 3 * (3 / 5 * t) ^ k = 1 / 3 * (3 / 5) ^ k * t ^ (k + 1) := by
            rw [mul_pow, pow_succ]; ring
        _ ≤ _ := by gcongr; exact hk k
    have hfin : 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 1 + 1 : ℕ) : ℝ) + 1)
        ≤ t / 3 * (1 - 3 / 5 * t)⁻¹ := by
      set y : ℝ := ((m + 1 : ℕ) : ℝ) with hy
      have e : ((m + 1 + 1 : ℕ) : ℝ) = y + 1 := by rw [hy]; push_cast; ring
      have hd : (0 : ℝ) < 15 * (2 * y + 1) ^ 2 - 9 := by nlinarith
      have h1 : t / 3 * (1 - 3 / 5 * t)⁻¹ = 5 / (15 * (2 * y + 1) ^ 2 - 9) := by
        have key : ∀ w : ℝ, 1 ≤ w → 1 / w / 3 * (1 - 3 / 5 * (1 / w))⁻¹ = 5 / (15 * w - 9) := by
          intro w hw
          have h2 : w ≠ 0 := by linarith
          have h3 : w * 5 - 3 ≠ 0 := by
            have : (0 : ℝ) < w * 5 - 3 := by linarith
            exact this.ne'
          have h4 : 15 * w - 9 ≠ 0 := by
            have : (0 : ℝ) < 15 * w - 9 := by linarith
            exact this.ne'
          have h5 : 1 - 3 / 5 * (1 / w) = (w * 5 - 3) / (5 * w) := by field_simp
          rw [h5, inv_div, show 15 * w - 9 = 3 * (w * 5 - 3) by ring]
          field_simp
        rw [ht, div_pow, one_pow]
        exact key _ (by nlinarith)
      have h6 : 1 / (12 * y + 1) - 1 / (12 * (y + 1) + 1) = 12 / ((12 * y + 1) * (12 * y + 13)) := by
        have h7 : (12 * y + 1) ≠ 0 := by positivity
        have h8 : (12 * (y + 1) + 1) ≠ 0 := by positivity
        have h9 : (12 * y + 13) ≠ 0 := by positivity
        field_simp
        ring
      rw [e, h1, h6, div_le_div_iff₀ (by positivity) hd]
      nlinarith
    simp only [g]
    rw [show m + 1 + 1 = m + 2 from rfl] at hfin ⊢
    linarith
  have hlim : Tendsto g atTop (𝓝 (Real.log √π - 0)) := by
    refine Tendsto.sub ?_ ?_
    · exact ((Real.continuousAt_log (by positivity)).tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi).comp (tendsto_add_atTop_nat 1)
    · refine Tendsto.comp (g := fun m : ℕ => (1 : ℝ) / (12 * (m : ℝ) + 1)) ?_
        (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := hanti.le_of_tendsto hlim m
  simp only [g, sub_zero] at h
  simp only [Nat.succ_eq_add_one]
  linarith

def P0 (x : ℝ) (M : ℕ) : ℝ := (exp 1 * x / M) ^ M / √(2 * π * M)

lemma printedBound_eq_P0 (x : ℝ) (M : ℕ) :
    printedBound x M = P0 x M / (1 - exp 1 * x / M) := printedBound_eq x M

lemma pow_div_factorial_le_robbins {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : M ≠ 0) :
    x ^ M / (M ! : ℝ) * exp (1 / (12 * M + 1)) ≤ P0 x M := by
  have hM' : (0 : ℝ) < M := by positivity
  have hs : 0 < Stirling.stirlingSeq M := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM
    exact Stirling.stirlingSeq'_pos m
  have h : √π * exp (1 / (12 * M + 1)) ≤ Stirling.stirlingSeq M := by
    rw [← Real.log_le_log_iff (by positivity) hs,
      Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
    exact le_log_stirlingSeq hM
  rw [Stirling.stirlingSeq, le_div_iff₀ (by positivity)] at h
  have h' : √(2 * π * M) * (M / exp 1) ^ M * exp (1 / (12 * M + 1)) ≤ (M ! : ℝ) := by
    refine le_trans (le_of_eq ?_) h
    rw [show 2 * π * (M : ℝ) = π * (2 * M) by ring, Real.sqrt_mul pi_pos.le]
    ring
  rw [P0, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc x ^ M * exp (1 / (12 * M + 1)) * √(2 * π * M)
      = (exp 1 * x / M) ^ M * (√(2 * π * M) * (M / exp 1) ^ M * exp (1 / (12 * M + 1))) := by
        rw [div_pow, div_pow, mul_pow]; field_simp
    _ ≤ _ := by gcongr

lemma lt_succ_of_adm {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : exp 1 * x < M) : x < M + 1 := by
  have he := Real.exp_one_gt_d9
  nlinarith

/-- Sufficient condition for the printed estimate to hold. -/
theorem tail_lt_printedBound_of {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : exp 1 * x < M)
    (h : (1 - exp 1 * x / M) * exp (x ^ 2 / (M + 1)) <
      (1 - x / (M + 1)) * exp (1 / (12 * M + 1))) :
    besselTail x M < printedBound x M := by
  have hM' : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM'
  have hr : 0 < 1 - exp 1 * x / M := by rw [sub_pos, div_lt_one hM']; exact hM
  have hxM := lt_succ_of_adm hx hM
  have hy : 0 < 1 - x / (M + 1) := by rw [sub_pos, div_lt_one (by positivity)]; exact hxM
  have hP : 0 < P0 x M := by unfold P0; positivity
  rw [printedBound_eq_P0, lt_div_iff₀ hr]
  have h1 := besselTail_le_geometric hx hxM
  have h2 := pow_div_factorial_le_robbins hx hM0
  rw [← le_div_iff₀ (exp_pos _)] at h2
  calc besselTail x M * (1 - exp 1 * x / M)
      ≤ (P0 x M / exp (1 / (12 * M + 1)) * exp (x ^ 2 / (M + 1)) * (1 - x / (M + 1))⁻¹)
          * (1 - exp 1 * x / M) := by
        gcongr
        refine h1.trans ?_
        gcongr
    _ = P0 x M * ((1 - exp 1 * x / M) * exp (x ^ 2 / (M + 1)) /
          ((1 - x / (M + 1)) * exp (1 / (12 * M + 1)))) := by
        field_simp
    _ < P0 x M * 1 := by
        gcongr
        rw [div_lt_one (mul_pos hy (exp_pos _))]
        exact h
    _ = P0 x M := mul_one _

/-- If `x > 0` and `x² - (e - 1)x ≤ 1/12`, the printed estimate holds strictly for every
`M > ex`. -/
theorem tail_lt_printedBound_of_le {x : ℝ} (hx : 0 < x)
    (hxs : x ^ 2 - (exp 1 - 1) * x ≤ 1 / 12) {M : ℕ} (hM : exp 1 * x < M) :
    besselTail x M < printedBound x M := by
  rcases le_or_gt x (exp 1 - 1) with hsm | hbig
  · exact tail_lt_printedBound_of_small hx hsm hM
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hM' : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hxM := lt_succ_of_adm hx hM
  have hr : 0 < 1 - exp 1 * x / M := by rw [sub_pos, div_lt_one hM']; exact hM
  have hy : 0 < 1 - x / (M + 1) := by rw [sub_pos, div_lt_one (by positivity)]; exact hxM
  refine tail_lt_printedBound_of hx hM ?_
  set q := exp 1 * x / M with hq
  have hq0 : 0 < q := by positivity
  have hlogq : Real.log (1 - q) ≤ -(q + q ^ 2 / 2) := by
    have h := hasSum_pow_div_log_of_abs_lt_one (x := q) (by rw [abs_of_pos hq0]; linarith)
    have h2 := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) h
    norm_num [Finset.sum_range_succ] at h2
    linarith
  have hlogy : -Real.log (1 - x / (M + 1)) ≤ x / (M + 1 - x) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 hy)
    rw [Real.log_inv] at h
    refine h.trans (le_of_eq ?_)
    have : (M : ℝ) + 1 - x ≠ 0 := by linarith
    field_simp
    ring
  have hd : 0 < (M : ℝ) + 1 - x := by linarith
  have hxe : exp 1 * x < M := hM
  have hkey : x ^ 2 / (M + 1) + x / (M + 1 - x) - (q + q ^ 2 / 2) < 1 / (12 * M + 1) := by
    have e1 : x ^ 2 / (M + 1) + x / (M + 1 - x) =
        (x ^ 2 + x) / (M + 1) + x ^ 2 / ((M + 1) * (M + 1 - x)) := by
      field_simp
      ring
    have h1 : (x ^ 2 + x) / (M + 1) ≤ q + 1 / (12 * (M + 1)) := by
      have h11 : (x ^ 2 + x) / (M + 1) ≤ (exp 1 * x + 1 / 12) / (M + 1) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h12 : exp 1 * x / (M + 1) ≤ q := by
        rw [hq]; gcongr; linarith
      have h13 : (exp 1 * x + 1 / 12) / (M + 1) = exp 1 * x / (M + 1) + 1 / (12 * (M + 1)) := by
        field_simp
      linarith
    have h2 : x ^ 2 / ((M + 1) * (M + 1 - x)) ≤ q ^ 2 / 2 := by
      have hx3 : x ≤ 2 / 5 * M := by nlinarith
      have h21 : 2 * (M : ℝ) ^ 2 ≤ exp 1 ^ 2 * ((M + 1) * (M + 1 - x)) := by
        have h22 : (M : ℝ) * (3 / 5 * M) ≤ (M + 1) * (M + 1 - x) := by
          gcongr <;> linarith
        have h23 : (7 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
        have h24 : 7 * ((M : ℝ) * (3 / 5 * M)) ≤ exp 1 ^ 2 * ((M + 1) * (M + 1 - x)) :=
          mul_le_mul h23 h22 (by positivity) (by positivity)
        nlinarith
      rw [hq, div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h21 (sq_nonneg x)]
    have h3 : (1 : ℝ) / (12 * (M + 1)) < 1 / (12 * M + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      linarith
    rw [e1]
    linarith
  have hlog : Real.log ((1 - q) * exp (x ^ 2 / (M + 1))) <
      Real.log ((1 - x / (M + 1)) * exp (1 / (12 * M + 1))) := by
    rw [Real.log_mul hr.ne' (exp_pos _).ne', Real.log_mul hy.ne' (exp_pos _).ne', Real.log_exp,
      Real.log_exp]
    linarith
  exact (Real.log_lt_log_iff (mul_pos hr (exp_pos _)) (mul_pos hy (exp_pos _))).1 hlog

/-- **Sharp range of the printed estimate in `x`.** For `x > 0`, it holds strictly for every
`M > ex` exactly when `x² - (e - 1)x ≤ 1/12`. -/
theorem tail_lt_printedBound_iff_forall {x : ℝ} (hx : 0 < x) :
    (∀ M : ℕ, exp 1 * x < M → besselTail x M < printedBound x M) ↔
      x ^ 2 - (exp 1 - 1) * x ≤ 1 / 12 := by
  refine ⟨fun h => ?_, fun h M hM => tail_lt_printedBound_of_le hx h hM⟩
  by_contra hc
  obtain ⟨M, h1, h2⟩ := ((printedBound_eventually_fails_fixed_x hx (not_le.1 hc)).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (exp 1 * x))).exists
  exact lt_asymm h1 (h M h2)

/-- Ratio bound for consecutive Bessel terms. -/
lemma bessel_step {x : ℝ} (hx : 0 < x) (k : ℕ) :
    besselI ((k + 1 : ℕ) : ℤ) (2 * x) ≤ x / (k + 1) * besselI (k : ℤ) (2 * x) := by
  have h1 := T001_92.hasSum_bessel_series (k + 1) x
  have h0 := (T001_92.hasSum_bessel_series k x).mul_left (x / (k + 1))
  refine hasSum_le (fun j => ?_) h1 h0
  have hf : ((k + j)! : ℝ) * (k + 1) ≤ ((k + 1 + j)! : ℝ) := by
    rw [show k + 1 + j = (k + j) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [mul_comm]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) j]
  calc x ^ (k + 1 + j + j) / (((k + 1 + j)! : ℝ) * (j ! : ℝ))
      ≤ x ^ (k + 1 + j + j) / (((k + j)! : ℝ) * (k + 1) * (j ! : ℝ)) := by gcongr
    _ = _ := by
        rw [show k + 1 + j + j = (k + j + j) + 1 by ring, pow_succ]
        field_simp

/-- For `x > 0` and `x < M + 2`, with `I_k = I_k(2x)`:
`I_M ≤ ((M+1)/x + 1/(M+2-x) - 1 + x/(M+2)) T_{M+1}`. -/
lemma head_le_tail {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : x < M + 2) :
    besselI (M : ℤ) (2 * x) ≤
      ((M + 1) / x + 1 / (M + 2 - x) - 1 + x / (M + 2)) * besselTail x (M + 1) := by
  set I : ℕ → ℝ := fun k => besselI (k : ℤ) (2 * x) with hI
  set T := besselTail x (M + 1) with hT
  have hIpos : ∀ k, 0 < I k := fun k =>
    LeanHEP.Topics.StrongCP.Extensions.T001_93.besselI_pos_int _ (by linarith)
  have hsum : HasSum (fun i => I (M + 1 + i)) T := (summable_bessel_tail x (M + 1)).hasSum
  set g : ℝ := x / (M + 2) with hg
  have hg0 : 0 ≤ g := by positivity
  have hg1 : g < 1 := (div_lt_one (by positivity)).2 hM
  have hstep : ∀ i, I (M + 1 + i + 1) ≤ g * I (M + 1 + i) := by
    intro i
    refine (bessel_step hx (M + 1 + i)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hIpos _).le
    rw [hg]
    refine div_le_div_of_nonneg_left hx.le (by positivity) ?_
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i]
  -- the shifted tail
  have hshift : HasSum (fun i => I (M + 1 + i + 1)) (T - I (M + 1)) := by
    have h := (hasSum_nat_add_iff' 1).2 hsum
    simpa [add_assoc] using h
  have hlow : (1 - g) * T ≤ I (M + 1) := by
    have h := hasSum_le hstep hshift (hsum.mul_left g)
    linarith
  -- weighted sum from the recurrence
  have hrec : ∀ i : ℕ, x * (I (M + i) - I (M + i + 2)) = ((M + i : ℕ) + 1) * I (M + 1 + i) := by
    intro i
    have h := LeanHEP.Topics.StrongCP.Extensions.T001_93.besselI_recurrence_int
      ((M + i + 1 : ℕ) : ℤ) (show 0 < 2 * x by linarith)
    rw [show ((M + i + 1 : ℕ) : ℤ) - 1 = ((M + i : ℕ) : ℤ) by push_cast; ring,
      show ((M + i + 1 : ℕ) : ℤ) + 1 = ((M + i + 2 : ℕ) : ℤ) by push_cast; ring] at h
    simp only [hI]
    rw [show M + 1 + i = M + i + 1 by ring, h, Int.cast_natCast]
    push_cast
    field_simp
  have hsumM : HasSum (fun i => I (M + i)) (I M + T) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, add_zero, add_sub_cancel_left]
    refine hsum.congr_fun fun i => ?_
    rw [show M + (i + 1) = M + 1 + i by ring]
  have hsumM2 : HasSum (fun i => I (M + i + 2)) (T - I (M + 1)) := by
    refine hshift.congr_fun fun i => ?_
    rw [show M + i + 2 = M + 1 + i + 1 by ring]
  have hW : HasSum (fun i : ℕ => ((M + i : ℕ) + 1 : ℝ) * I (M + 1 + i))
      (x * ((I M + T) - (T - I (M + 1)))) :=
    ((hsumM.sub hsumM2).mul_left x).congr_fun fun i => (hrec i).symm
  -- bound the weighted sum
  have hE : HasSum (fun i : ℕ => (i : ℝ) * I (M + 1 + i))
      (x * ((I M + T) - (T - I (M + 1))) - (M + 1) * T) := by
    refine (hW.sub (hsum.mul_left ((M : ℝ) + 1))).congr_fun fun i => ?_
    push_cast; ring
  set E := x * ((I M + T) - (T - I (M + 1))) - (M + 1) * T with hEdef
  have hEle : E ≤ g * (E + T) := by
    have h0 : HasSum (fun i : ℕ => ((i + 1 : ℕ) : ℝ) * I (M + 1 + (i + 1))) E := by
      have h := (hasSum_nat_add_iff' 1).2 hE
      simpa using h
    have h1 : HasSum (fun i : ℕ => g * (((i : ℝ) + 1) * I (M + 1 + i))) (g * (E + T)) := by
      refine ((hE.add hsum).mul_left g).congr_fun fun i => ?_
      ring
    refine hasSum_le (fun i => ?_) h0 h1
    rw [show M + 1 + (i + 1) = M + 1 + i + 1 by ring]
    push_cast
    calc ((i : ℝ) + 1) * I (M + 1 + i + 1) ≤ ((i : ℝ) + 1) * (g * I (M + 1 + i)) :=
          mul_le_mul_of_nonneg_left (hstep i) (by positivity)
      _ = _ := by ring
  have hd : (0 : ℝ) < M + 2 - x := by linarith
  have hE2 : E ≤ x / (M + 2 - x) * T := by
    have e : g * (E + T) = (x * (E + T)) / (M + 2) := by rw [hg]; ring
    rw [e, le_div_iff₀ (by positivity)] at hEle
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  have hxI : x * I M ≤ (M + 1) * T + x / (M + 2 - x) * T - x * ((1 - g) * T) := by
    have := mul_le_mul_of_nonneg_left hlow hx.le
    rw [hEdef] at hE2
    linarith
  refine le_of_mul_le_mul_left (hxI.trans (le_of_eq ?_)) hx
  rw [hg]
  have := hd.ne'
  field_simp
  ring

/-- Upper bound for the consecutive ratio of the printed right-hand side. -/
lemma printedBound_succ_le {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : exp 1 * x < M) :
    printedBound x (M + 1) ≤ printedBound x M *
      (x * (M - exp 1 * x) / (M * (M - exp 1 * x + 1)) *
        exp (-(1 / (3 * (2 * M + 1) ^ 2)))) := by
  have hM' : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hδ : 0 < (M : ℝ) - exp 1 * x := by linarith
  have hr : 0 < 1 - exp 1 * x / M := by rw [sub_pos, div_lt_one hM']; exact hM
  have hP : ∀ N : ℕ, N ≠ 0 → 0 < P0 x N := fun N hN => by
    have : (0 : ℝ) < N := by positivity
    unfold P0; positivity
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM'
  have hlogP : ∀ N : ℕ, N ≠ 0 → Real.log (P0 x N) =
      N * (1 + Real.log x - Real.log N) - (Real.log (2 * π) + Real.log N) / 2 := by
    intro N hN
    have : (0 : ℝ) < N := by positivity
    rw [P0, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) this.ne', Real.log_div (by positivity) this.ne',
      Real.log_mul (exp_pos 1).ne' hx.ne', Real.log_exp]
  have hstir : P0 x (M + 1) ≤ P0 x M * (x / (M + 1) * exp (-(1 / (3 * (2 * M + 1) ^ 2)))) := by
    set u : ℝ := 1 / (2 * M + 1) with hu
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u < 1 := by
      rw [hu, div_lt_one (by positivity)]; linarith
    have h := Real.sum_range_le_log_div hu0 hu1 2
    have hquot : (1 + u) / (1 - u) = ((M : ℝ) + 1) / M := by
      have h1 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
      have h2 : 1 - u ≠ 0 := by linarith
      have h3 : u * (2 * M + 1) = 1 := by rw [hu]; field_simp
      rw [div_eq_div_iff h2 hM'.ne']
      linear_combination h3
    rw [hquot, Real.log_div (by positivity) hM'.ne'] at h
    norm_num [Finset.sum_range_succ] at h
    have hkey : 1 + 1 / (3 * (2 * (M : ℝ) + 1) ^ 2) ≤
        ((M : ℝ) + 1 / 2) * (Real.log (M + 1) - Real.log M) := by
      have h4 : ((M : ℝ) + 1 / 2) * (2 * (u + u ^ 3 / 3)) = 1 + 1 / (3 * (2 * (M : ℝ) + 1) ^ 2) := by
        rw [hu]
        have h1 : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [← h4]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hR : 0 < P0 x M * (x / (M + 1) * exp (-(1 / (3 * (2 * M + 1) ^ 2)))) :=
      mul_pos (hP M hM0) (by positivity)
    rw [← Real.log_le_log_iff (hP _ (Nat.succ_ne_zero M)) hR,
      Real.log_mul (hP M hM0).ne' (by positivity), Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_exp, Real.log_div hx.ne' (by positivity), hlogP _ (Nat.succ_ne_zero M), hlogP M hM0]
    push_cast
    linarith
  have hr1 : 0 < 1 - exp 1 * x / ((M + 1 : ℕ) : ℝ) := by
    rw [sub_pos, div_lt_one (by positivity)]; push_cast; linarith
  have hd1 : (0 : ℝ) < M - exp 1 * x + 1 := by linarith
  have e1 : 1 - exp 1 * x / ((M + 1 : ℕ) : ℝ) = (M - exp 1 * x + 1) / (M + 1) := by
    push_cast; field_simp; ring
  have e2 : 1 - exp 1 * x / (M : ℝ) = (M - exp 1 * x) / M := by field_simp
  rw [printedBound_eq_P0, printedBound_eq_P0, e1, e2]
  refine (div_le_div_of_nonneg_right hstir (e1 ▸ hr1.le)).trans (le_of_eq ?_)
  generalize (M : ℝ) - exp 1 * x = δ at hd1 hδ ⊢
  have := hd1.ne'
  have := hδ.ne'
  have := hM'.ne'
  field_simp

set_option maxHeartbeats 1000000 in
/-- **The inequality changes at most once in `M`.** For `x > 0` and `M > ex`, if `R < T` at `M`
then `R < T` at `M + 1`. -/
theorem printedBound_lt_tail_succ {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : exp 1 * x < M)
    (h : printedBound x M < besselTail x M) :
    printedBound x (M + 1) < besselTail x (M + 1) := by
  have hbig : 1 / 12 < x ^ 2 - (exp 1 - 1) * x := by
    by_contra hc
    exact lt_asymm h (tail_lt_printedBound_of_le hx (not_lt.1 hc) hM)
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hxb : exp 1 - 1 < x := by
    by_contra hc
    have : x * (x - (exp 1 - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hx.le (by linarith [not_lt.1 hc])
    nlinarith
  have hM' : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM4 : (4 : ℝ) < M := by nlinarith
  have hM5 : (5 : ℝ) ≤ M := by
    have : 4 < M := by exact_mod_cast hM4
    exact_mod_cast this
  set δ : ℝ := M - exp 1 * x with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  have hxM : x < M := by nlinarith
  have hd : (0 : ℝ) < M + 2 - x := by linarith
  set η : ℝ := 1 / (3 * (2 * M + 1) ^ 2) with hη
  have hη0 : 0 ≤ η := by positivity
  set E : ℝ := x / (M + 2 - x) with hE
  have hE0 : 0 ≤ E := by positivity
  by_cases hR : δ * (1 + E + x ^ 2 / (M + 2)) ≤ M + M * (δ + 1) * η
  · -- ratio comparison
    set ρ : ℝ := x * δ / (M * (δ + 1)) * exp (-η) with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hP : printedBound x (M + 1) ≤ printedBound x M * ρ := printedBound_succ_le hx hM
    set T1 := besselTail x (M + 1) with hT1
    have hT1pos : 0 < T1 := besselTail_pos hx _
    have hsplit : besselTail x M = besselI (M : ℤ) (2 * x) + T1 := by
      have h0 := (summable_bessel_tail x M).tsum_eq_zero_add
      have h1 : (∑' k : ℕ, besselI ((M + (k + 1) : ℕ) : ℤ) (2 * x)) = T1 :=
        tsum_congr fun k => by rw [show M + (k + 1) = M + 1 + k by ring]
      rw [h1, Nat.add_zero] at h0
      exact h0
    have hhead := head_le_tail hx (M := M) (by linarith)
    set U : ℝ := (M + 1) / x + 1 / (M + 2 - x) - 1 + x / (M + 2) with hU
    have hρU : ρ * (U + 1) ≤ 1 := by
      have hUx : (U + 1) * x = M + 1 + E + x ^ 2 / (M + 2) := by
        rw [hU, hE]
        have := hd.ne'
        field_simp
        ring
      have h1 : δ * ((U + 1) * x) ≤ M * (δ + 1) * (1 + η) := by
        rw [hUx]; linarith
      have h2 : M * (δ + 1) * (1 + η) ≤ M * (δ + 1) * exp η := by
        have := Real.add_one_le_exp η
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : ρ * (U + 1) = δ * ((U + 1) * x) / (M * (δ + 1) * exp η) := by
        rw [hρ, Real.exp_neg]
        have := (exp_pos η).ne'
        field_simp
      rw [h3, div_le_one (by positivity)]
      exact h1.trans h2
    have hρT : besselTail x M * ρ ≤ T1 := by
      calc besselTail x M * ρ ≤ (U * T1 + T1) * ρ := by
            rw [hsplit]
            exact mul_le_mul_of_nonneg_right (by linarith) hρ0
        _ = ρ * (U + 1) * T1 := by ring
        _ ≤ 1 * T1 := by gcongr
        _ = T1 := one_mul _
    have hρpos : 0 < ρ := by positivity
    exact lt_of_le_of_lt hP (lt_of_lt_of_le (mul_lt_mul_of_pos_right h hρpos) hρT)
  · -- the two-layer lower bound at `M + 1`
    rw [not_le] at hR
    refine printedBound_lt_tail_of hx (by push_cast; linarith) ?_
    push_cast
    have hu : (1 : ℝ) / (12 * (M + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    refine (Real.exp_bound_div_one_sub_of_interval (by positivity) hu).trans_lt ?_
    have h11 : (0 : ℝ) < 12 * M + 11 := by positivity
    have e1 : 1 / (1 - 1 / (12 * ((M : ℝ) + 1))) = (12 * M + 12) / (12 * M + 11) := by
      have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
      have h2 : 12 * ((M : ℝ) + 1) - 1 ≠ 0 := by
        have : (0 : ℝ) < 12 * ((M : ℝ) + 1) - 1 := by linarith
        exact this.ne'
      have h3 := h11.ne'
      field_simp
      ring
    have e2 : (1 - exp 1 * x / (M + 1)) * (1 + (x ^ 2 + x) / (M + 1 + 1)) =
        (δ + 1) * (M + 2 + x ^ 2 + x) / ((M + 1) * (M + 2)) := by
      rw [hδdef]
      have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (M : ℝ) + 2 ≠ 0 := by positivity
      rw [show (M : ℝ) + 1 + 1 = M + 2 by ring]
      field_simp
      ring
    rw [e1, e2, div_lt_div_iff₀ h11 (by positivity)]
    set η' : ℝ := M * (M + 2) * η with hη'
    have hη'0 : 0 ≤ η' := by positivity
    have hη'1 : η' ≤ 1 / 10 := by
      rw [hη', hη, mul_one_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hEM : E * (M + 2) = x + x * E := by
      have : E * (M + 2 - x) = x := by rw [hE]; exact div_mul_cancel₀ x hd.ne'
      linear_combination this
    have hR' : M * (M + 2) + η' * (δ + 1) < δ * (M + 2 + x ^ 2 + x + x * E) := by
      have h1 := mul_lt_mul_of_pos_right hR (show (0 : ℝ) < M + 2 by positivity)
      have h2 : δ * (1 + E + x ^ 2 / (M + 2)) * (M + 2) = δ * (M + 2 + x ^ 2 + x + x * E) := by
        have h3 : x ^ 2 / (M + 2) * (M + 2) = x ^ 2 := div_mul_cancel₀ _ (by positivity)
        linear_combination δ * hEM + δ * h3
      have h4 : (M + M * (δ + 1) * η) * (M + 2) = M * (M + 2) + η' * (δ + 1) := by
        rw [hη']; ring
      linarith
    have hδE : δ * E ≤ x := by
      rw [hE, mul_div_assoc', div_le_iff₀ hd, mul_comm x]
      refine mul_le_mul_of_nonneg_right ?_ hx.le
      rw [hδdef]
      nlinarith
    have hxδE : δ * (x * E) ≤ x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδE hx.le
      nlinarith
    have hmain : (M + 1) * (M + 2) / (12 * M + 11) ≤ η' * (M + 1) + 1 / 10 := by
      have e3 : η' = M * (M + 2) / (3 * (2 * M + 1) ^ 2) := by rw [hη', hη]; ring
      rw [e3, div_mul_eq_mul_div, div_add_div _ _ (by positivity) (by norm_num),
        div_le_div_iff₀ h11 (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hM5) (sq_nonneg (M : ℝ)),
        mul_nonneg (sub_nonneg.2 hM5) hM'.le, pow_nonneg hM'.le 4, pow_nonneg hM'.le 3]
    have hηex : η' * (exp 1 * x) ≤ 1 / 10 * (exp 1 * x) :=
      mul_le_mul_of_nonneg_right hη'1 (by positivity)
    have hex : exp 1 * x ≤ 2.72 * x := mul_le_mul_of_nonneg_right (by linarith) hx.le
    have hηδ : η' * (δ + 1) = η' * (M + 1) - η' * (exp 1 * x) := by rw [hδdef]; ring
    have hfin : (M + 1) * (M + 2) / (12 * M + 11) ≤ x + η' * (δ + 1) := by linarith
    have hS : (M + 1) * (M + 2) + (M + 1) * (M + 2) / (12 * M + 11) <
        (δ + 1) * (M + 2 + x ^ 2 + x) := by nlinarith
    have e4 : (M + 1) * (M + 2) + (M + 1) * (M + 2) / (12 * (M : ℝ) + 11) =
        (12 * M + 12) * ((M + 1) * (M + 2)) / (12 * M + 11) := by
      have := h11.ne'
      field_simp
      ring
    rw [e4, div_lt_iff₀ h11] at hS
    exact hS

/-- **Threshold in `M`.** If `x > 0` and `x² - (e - 1)x > 1/12`, there is `M₀ > ex` such that for
all `M > ex` one has `R < T` if and only if `M₀ ≤ M`. -/
theorem printedBound_threshold {x : ℝ} (hx : 0 < x) (h : 1 / 12 < x ^ 2 - (exp 1 - 1) * x) :
    ∃ M₀ : ℕ, exp 1 * x < M₀ ∧ ∀ M : ℕ, exp 1 * x < M →
      (printedBound x M < besselTail x M ↔ M₀ ≤ M) := by
  classical
  have hex : ∃ M : ℕ, exp 1 * x < M ∧ printedBound x M < besselTail x M := by
    obtain ⟨M, h1, h2⟩ := ((printedBound_eventually_fails_fixed_x hx h).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop (exp 1 * x))).exists
    exact ⟨M, h2, h1⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, fun M hM =>
    ⟨fun hlt => Nat.find_min' hex ⟨hM, hlt⟩, fun hle => ?_⟩⟩
  clear hM
  induction M, hle using Nat.le_induction with
  | base => exact (Nat.find_spec hex).2
  | succ N hN ih =>
    refine printedBound_lt_tail_succ hx ((Nat.find_spec hex).1.trans_le ?_) ih
    exact_mod_cast hN

/-! ## Provenance -/

def record (registryId decl : String) (lineStart lineEnd : ℕ) : ProvenanceRecord where
  registryId := registryId
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_147." ++ decl
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := lineStart
    lineEnd := lineEnd
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "claude-sonnet-5-6"
    reasoningEffort := .medium
  }

def scaledBessel_expansion_provenance : ProvenanceRecord :=
  record "Ai:2020ptm#EQ-16" "scaledBessel_expansion" 1999 2026

def besselRatio_expansion_provenance : ProvenanceRecord :=
  record "Ai:2020ptm#EQ-16" "besselRatio_expansion" 1999 2026

def tail_lt_printedBound_iff_forall_provenance : ProvenanceRecord :=
  record "Ai:2020ptm#EQ-16" "tail_lt_printedBound_iff_forall" 1999 2026

def printedBound_lt_tail_succ_provenance : ProvenanceRecord :=
  record "Ai:2020ptm#EQ-16" "printedBound_lt_tail_succ" 1999 2026

def printedBound_threshold_provenance : ProvenanceRecord :=
  record "Ai:2020ptm#EQ-16" "printedBound_threshold" 1999 2026

end

end LeanHEP.Topics.StrongCP.Extensions.T001_147
