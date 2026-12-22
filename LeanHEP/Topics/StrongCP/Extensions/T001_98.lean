import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_92
import LeanHEP.Topics.StrongCP.Extensions.T001_93
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact rate of the Bessel tail and range of the printed estimate (T001-98)

Source: `Ai:2020ptm` (`arXiv:2001.07152v5`, `CPlimits.tex`), lines 2015-2025 (`#EQ-16`),
2050-2066 (`#EQ-17`) and 2069-2070 (`#LIMIT-04`). Put `x = κΩ₁ > 0`,
`T(x, M) = ∑_{k ≥ M} I_k(2x)` (`besselTail`) and
`R(x, M) = (2πM)^(-1/2) (ex/M)^M / (1 - ex/M)` (`printedBound`). The source uses `R` as an upper
bound for `T` on `M > ex`. `T001_93.bessel_chernoff_tail` gives `T < exp(x · debyeRate(M/x))`.

## Asymptotic statements

* `tendsto_log_besselTail_div`: if `x → ∞` and `M/x → A`, then `(1/x) log T → debyeRate A`. The
  Chernoff exponent of T001-93 is therefore the exact rate.
* `besselTail_threshold`: a zero `Astar` of `debyeRate` with `e < Astar` and `3 < Astar < 3.05`
  separates `T → ∞` (`0 ≤ A < Astar`) from `T → 0` (`A > Astar`). At `A = Astar` the rate is zero,
  and this file does not determine the behaviour of `T` from the limiting ratio alone.
* `printedBound_fixed_ratio`: if `x → ∞` and `M/x → A > e`, then
  `(1/x) log R → naiveRate A < 0`, `R → 0` and `T/R → ∞`.
* `printedBound_eventually_fails`: `R < T` eventually if `x → ∞` and eventually both
  `M > 0` and `ex/M ≤ q` hold for a fixed `q < 1`.
* `printedBound_eventually_fails_fixed_x`: at fixed `x > 0` with `x² - (e - 1)x > 1/12`, `R < T`
  for all large `M`.

## Pointwise statements

* `besselTail_threshold` also gives `T < 1` for every `x > 0` and `M ≥ Astar · x`.
* `tail_lt_printedBound_of_small`: `T < R` if `0 < x ≤ e - 1` and `ex < M`.
* `printedBound_lt_tail_of_region`: `R < T` if `x > 0`, `ex < M` and `(x + 1)(1 - ex/M) ≥ 6`.
* `besselTail_le_geometric`: `T ≤ x^M/M! · exp(x²/(M+1)) / (1 - x/(M+1))` for `0 < x < M + 1`.
* Witnesses: `T < R` at `(1, 3)`, `R < T` at `(10, 30)`, `R < 1 < T` at `(20, 56)`, and
  `1 < T < R` at `(11, 30)`, where `ex/M` is close to one.

The remaining pairs, with `x > e - 1` and `(x + 1)(1 - ex/M) < 6`, are not classified in general.

## Index error, uniform in the window `|k| ≤ M`

* `isGreatest_index_error`: the maximum of `|d - k|` is `|d| + M`.
* `numerator_error_uniform`: `|I_{d-k}(y)/I_0(y) - 1| ≤ 2(|d| + M)²/y` for `y > 0`. This supports
  the square printed in the numerator (line 2053).
* `denominator_square_exceeded_iff` and `denominator_error_not_uniform`: the square
  `(|d| - M)²` printed in the denominator (line 2061) is exceeded whenever `d ≠ 0` and `M ≠ 0`,
  and no constant makes `(|d| - M)²/y` a uniform bound on the relative error.

The results concern Bessel sums only. They do not decide whether the factorization at line 2072
holds. `T001_93.localRatio_tendsto_C` treats that limit for finitely many shifts without using `R`.

Signed-By: @Jorge-Alda | model: claude-opus-5-6 | effort: high
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_98

noncomputable section

open Real Filter Topology Set
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions.T001_93
open scoped Nat

/-- The tail `∑_{k ≥ M} I_k(2x)`. -/
def besselTail (x : ℝ) (M : ℕ) : ℝ := ∑' k : ℕ, besselI ((M + k : ℕ) : ℤ) (2 * x)

/-- The right-hand side printed at `CPlimits.tex:L2020-2025`, with `x = κΩ₁`. -/
def printedBound (x : ℝ) (M : ℕ) : ℝ :=
  1 / √(2 * π * M) * ((exp 1 * x / M) ^ M / (1 - exp 1 * x / M))

/-! ## Elementary bounds on the tail -/

lemma summable_bessel_tail (x : ℝ) (M : ℕ) :
    Summable fun k : ℕ => besselI ((M + k : ℕ) : ℤ) (2 * x) := by
  have h2 : Summable fun k : ℤ => besselI k (2 * x) := by
    simpa using (hasSum_bessel_genFun x 0).summable
  exact h2.comp_injective (i := fun k : ℕ => ((M + k : ℕ) : ℤ)) (fun a b h => by simpa using h)

lemma sum_series_le_bessel {x : ℝ} (hx : 0 < x) (k : ℕ) (F : Finset ℕ) :
    ∑ j ∈ F, x ^ (k + j + j) / (((k + j)! : ℝ) * (j ! : ℝ)) ≤ besselI (k : ℤ) (2 * x) :=
  sum_le_hasSum F (fun _ _ => by positivity) (T001_92.hasSum_bessel_series k x)

lemma sum_bessel_le_tail {x : ℝ} (hx : 0 < x) (M : ℕ) (F : Finset ℕ) :
    ∑ k ∈ F, besselI ((M + k : ℕ) : ℤ) (2 * x) ≤ besselTail x M :=
  (summable_bessel_tail x M).sum_le_tsum F
    (fun _ _ => (besselI_pos_int _ (by linarith)).le)

lemma sum_series_le_tail {x : ℝ} (hx : 0 < x) (M : ℕ) (F : Finset ℕ) :
    ∑ j ∈ F, x ^ (M + j + j) / (((M + j)! : ℝ) * (j ! : ℝ)) ≤ besselTail x M := by
  have h := sum_bessel_le_tail hx M {0}
  simp only [Finset.sum_singleton, add_zero] at h
  exact (sum_series_le_bessel hx M F).trans h

lemma besselTail_pos {x : ℝ} (hx : 0 < x) (M : ℕ) : 0 < besselTail x M :=
  lt_of_lt_of_le (by simp; positivity) (sum_series_le_tail hx M {0})

/-- Three terms of the double series bound the tail below. -/
lemma two_layer_le_tail {x : ℝ} (hx : 0 < x) (M : ℕ) :
    x ^ M / (M ! : ℝ) * (1 + (x ^ 2 + x) / (M + 1)) ≤ besselTail x M := by
  have h := sum_bessel_le_tail hx M {0, 1}
  rw [Finset.sum_pair (by norm_num)] at h
  have h0 := sum_series_le_bessel hx M {0, 1}
  rw [Finset.sum_pair (by norm_num)] at h0
  have h1 := sum_series_le_bessel hx (M + 1) {0}
  rw [Finset.sum_singleton] at h1
  simp only [add_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one] at h h0 h1
  refine le_trans (le_of_eq ?_) ((add_le_add h0 h1).trans h)
  rw [Nat.factorial_succ]
  push_cast
  have : (M ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Upper bound by a geometric series, valid for `0 < x < M + 1`. -/
theorem besselTail_le_geometric {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : x < M + 1) :
    besselTail x M ≤
      x ^ M / (M ! : ℝ) * exp (x ^ 2 / (M + 1)) * (1 - x / (M + 1))⁻¹ := by
  have hM1 : (0 : ℝ) < M + 1 := by positivity
  have hy0 : 0 ≤ x / (M + 1) := by positivity
  have hy1 : x / (M + 1) < 1 := (div_lt_one hM1).2 hM
  have hterm : ∀ k : ℕ, besselI ((M + k : ℕ) : ℤ) (2 * x) ≤
      x ^ M / (M ! : ℝ) * exp (x ^ 2 / (M + 1)) * (x / (M + 1)) ^ k := by
    intro k
    have hfac : (M ! : ℝ) * (M + 1) ^ k ≤ ((M + k)! : ℝ) := by
      exact_mod_cast Nat.factorial_mul_pow_le_factorial (m := M) (n := k)
    have hexp : HasSum (fun j : ℕ => x ^ (M + k) / ((M + k)! : ℝ) *
        ((x ^ 2 / (M + 1)) ^ j / (j ! : ℝ)))
        (x ^ (M + k) / ((M + k)! : ℝ) * exp (x ^ 2 / (M + 1))) := by
      have h := (Real.summable_pow_div_factorial (x ^ 2 / (M + 1))).hasSum
      rw [tsum_pow_div_fact] at h
      exact h.mul_left _
    have h1 : besselI ((M + k : ℕ) : ℤ) (2 * x) ≤
        x ^ (M + k) / ((M + k)! : ℝ) * exp (x ^ 2 / (M + 1)) := by
      refine hasSum_le (fun j => ?_) (T001_92.hasSum_bessel_series (M + k) x) hexp
      have hf2 : ((M + k)! : ℝ) * (M + 1) ^ j ≤ ((M + k + j)! : ℝ) := by
        have h := Nat.factorial_mul_pow_le_factorial (m := M + k) (n := j)
        have h' : ((M + k)! : ℝ) * ((M + k : ℕ) + 1) ^ j ≤ ((M + k + j)! : ℝ) := by
          exact_mod_cast h
        refine le_trans ?_ h'
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) k]
      calc x ^ (M + k + j + j) / (((M + k + j)! : ℝ) * (j ! : ℝ))
          ≤ x ^ (M + k + j + j) / (((M + k)! : ℝ) * (M + 1) ^ j * (j ! : ℝ)) := by gcongr
        _ = _ := by rw [div_pow]; field_simp; ring
    refine h1.trans ?_
    calc x ^ (M + k) / ((M + k)! : ℝ) * exp (x ^ 2 / (M + 1))
        ≤ x ^ (M + k) / ((M ! : ℝ) * (M + 1) ^ k) * exp (x ^ 2 / (M + 1)) := by gcongr
      _ = _ := by rw [div_pow, pow_add]; field_simp
  exact hasSum_le hterm (summable_bessel_tail x M).hasSum
    ((hasSum_geometric_of_lt_one hy0 hy1).mul_left _)

/-! ## Two-sided Stirling bounds -/

/-- Robbins' upper bound for the Stirling sequence. -/
lemma log_stirlingSeq_le {n : ℕ} (hn : n ≠ 0) :
    Real.log (Stirling.stirlingSeq n) ≤ Real.log √π + 1 / (12 * n) := by
  let g : ℕ → ℝ := fun m =>
    Real.log (Stirling.stirlingSeq (m + 1)) - 1 / (12 * ((m + 1 : ℕ) : ℝ))
  have hmono : Monotone g := monotone_nat_of_le_succ fun m => by
    have h := Stirling.log_stirlingSeq_sdiff_le (m + 1)
    have h2 : (1 : ℝ) / (12 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) =
        1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 1 + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    rw [h2] at h
    simp only [g]
    linarith
  have hlim : Tendsto g atTop (𝓝 (Real.log √π - 0)) := by
    refine Tendsto.sub ?_ ?_
    · exact ((Real.continuousAt_log (by positivity)).tendsto.comp
        Stirling.tendsto_stirlingSeq_sqrt_pi).comp (tendsto_add_atTop_nat 1)
    · refine Tendsto.comp (g := fun m : ℕ => (1 : ℝ) / (12 * (m : ℝ))) ?_ (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h := hmono.ge_of_tendsto hlim m
  simp only [g, sub_zero] at h
  simp only [Nat.succ_eq_add_one]
  linarith

/-- `n! ≤ √(2πn) (n/e)ⁿ exp(1/(12n))` for `n ≥ 1`. -/
lemma factorial_le_robbins {n : ℕ} (hn : n ≠ 0) :
    (n ! : ℝ) ≤ √(2 * π * n) * (n / exp 1) ^ n * exp (1 / (12 * n)) := by
  have hn' : (0 : ℝ) < n := by positivity
  have hs : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact Stirling.stirlingSeq'_pos m
  have h : Stirling.stirlingSeq n ≤ √π * exp (1 / (12 * n)) := by
    rw [← Real.log_le_log_iff hs (by positivity),
      Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
    exact log_stirlingSeq_le hn
  rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  refine h.trans (le_of_eq ?_)
  rw [show 2 * π * (n : ℝ) = π * (2 * n) by ring, Real.sqrt_mul pi_pos.le]
  ring

/-- Upper bound for `log n!`, valid also at `n = 0` with Lean's `log 0 = 0`. -/
lemma log_factorial_le (n : ℕ) :
    Real.log (n ! : ℝ) ≤ n * Real.log n - n + Real.log n / 2 + (Real.log (2 * π) / 2 + 1) := by
  have h2pi : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [pi_gt_three])
  rcases eq_or_ne n 0 with rfl | hn
  · simp; linarith
  have hn' : (0 : ℝ) < n := by positivity
  have h := Real.log_le_log (by positivity) (factorial_le_robbins hn)
  rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) hn'.ne', Real.log_pow, Real.log_div hn'.ne' (exp_pos _).ne',
    Real.log_exp] at h
  have h12 : (1 : ℝ) / (12 * n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    linarith
  linarith

/-! ## Exact exponential rate of the tail -/

lemma continuous_debyeRate : Continuous debyeRate := by
  unfold debyeRate
  have h1 : Continuous (fun A : ℝ => √(A ^ 2 + 4)) := by fun_prop
  have h2 : Continuous (fun A : ℝ => Real.arsinh (A / 2)) :=
    Real.continuous_arsinh.comp (continuous_id.div_const 2)
  exact h1.sub (continuous_id.mul h2)

lemma debyeRate_eq_exp (A : ℝ) :
    debyeRate A = exp (arsinh (A / 2)) + exp (-arsinh (A / 2)) - A * arsinh (A / 2) := by
  have h : √(A ^ 2 + 4) = 2 * Real.cosh (arsinh (A / 2)) := by
    rw [Real.cosh_arsinh, show A ^ 2 + 4 = 2 ^ 2 * (1 + (A / 2) ^ 2) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [debyeRate, h, Real.cosh_eq]
  ring

lemma exp_arsinh_sub (A : ℝ) : A + exp (-arsinh (A / 2)) = exp (arsinh (A / 2)) := by
  have h := Real.sinh_arsinh (A / 2)
  rw [Real.sinh_eq] at h
  linarith

section Rate

variable {ι : Type*} {l : Filter ι} {x : ι → ℝ} {M : ι → ℕ} {A : ℝ}

lemma tendsto_log_div (hx : Tendsto x l atTop) : Tendsto (fun i => Real.log (x i) / x i) l (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hx

lemma tendsto_log_nat_div (hx : Tendsto x l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / x i) l (𝓝 A)) :
    Tendsto (fun i => Real.log (M i) / x i) l (𝓝 0) := by
  have hup : Tendsto (fun i => Real.log (|A| + 1) / x i + Real.log (x i) / x i) l (𝓝 0) := by
    simpa using (hx.const_div_atTop (Real.log (|A| + 1))).add (tendsto_log_div hx)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hx.eventually_gt_atTop 0] with i hi
    exact div_nonneg (Real.log_natCast_nonneg _) hi.le
  · have hA : A < |A| + 1 := by linarith [le_abs_self A]
    filter_upwards [hx.eventually_ge_atTop 1, hM.eventually_lt_const hA] with i hi hMi
    have hi0 : 0 < x i := by linarith
    have hpos : 0 < |A| + 1 := by positivity
    rw [← add_div, ← Real.log_mul hpos.ne' hi0.ne']
    refine div_le_div_of_nonneg_right ?_ hi0.le
    rcases Nat.eq_zero_or_pos (M i) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by nlinarith [abs_nonneg A])
    · exact Real.log_le_log (by exact_mod_cast h0) ((div_lt_iff₀ hi0).1 hMi).le

/-- If `x → ∞` and `n/x → c`, the Stirling upper bound for `log (n!/xⁿ)`, divided by `x`, tends
to `c log c - c`. -/
lemma tendsto_stirling_rate {n : ι → ℕ} {c : ℝ} (hx : Tendsto x l atTop)
    (hn : Tendsto (fun i => (n i : ℝ) / x i) l (𝓝 c)) (C : ℝ) :
    Tendsto (fun i => (n i * Real.log (n i) - n i + Real.log (n i) / 2 + C
      - n i * Real.log (x i)) / x i) l (𝓝 (c * Real.log c - c)) := by
  have h1 : Tendsto (fun i => (n i : ℝ) / x i * Real.log ((n i : ℝ) / x i)) l
      (𝓝 (c * Real.log c)) := (Real.continuous_mul_log.tendsto c).comp hn
  have h2 := (tendsto_log_nat_div hx hn).div_const 2
  have h3 := hx.const_div_atTop C
  have h := ((h1.sub hn).add h2).add h3
  simp only [zero_div, add_zero] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with i hi
  rcases Nat.eq_zero_or_pos (n i) with h0 | h0
  · simp [h0]
  · have : (0 : ℝ) < n i := by exact_mod_cast h0
    rw [Real.log_div this.ne' hi.ne']
    field_simp
    ring

/-- If `x → ∞` and `M/x → A` with natural `M`, then `(1/x) log ∑_{k ≥ M} I_k(2x) → debyeRate A`. -/
theorem tendsto_log_besselTail_div (hx : Tendsto x l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / x i) l (𝓝 A)) :
    Tendsto (fun i => Real.log (besselTail (x i) (M i)) / x i) l (𝓝 (debyeRate A)) := by
  set s := arsinh (A / 2) with hs
  let j : ι → ℕ := fun i => ⌊exp (-s) * x i⌋₊
  have hj : Tendsto (fun i => (j i : ℝ) / x i) l (𝓝 (exp (-s))) :=
    (tendsto_nat_floor_mul_div_atTop (exp_pos _).le).comp hx
  have hMj : Tendsto (fun i => ((M i + j i : ℕ) : ℝ) / x i) l (𝓝 (exp s)) := by
    rw [← exp_arsinh_sub A]
    refine (hM.add hj).congr fun i => ?_
    push_cast; ring
  set C := Real.log (2 * π) / 2 + 1
  have hlow := ((tendsto_stirling_rate hx hMj C).add (tendsto_stirling_rate hx hj C)).neg
  have hval : -(exp s * Real.log (exp s) - exp s +
      (exp (-s) * Real.log (exp (-s)) - exp (-s))) = debyeRate A := by
    rw [Real.log_exp, Real.log_exp, debyeRate_eq_exp, ← hs]
    have := exp_arsinh_sub A
    rw [← hs] at this
    rw [show A = exp s - exp (-s) by linarith]
    ring
  rw [hval] at hlow
  have hupp : Tendsto (fun i => debyeRate ((M i : ℝ) / x i)) l (𝓝 (debyeRate A)) :=
    (continuous_debyeRate.tendsto A).comp hM
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hx.eventually_gt_atTop 0] with i hi
    have ht := sum_series_le_tail hi (M i) {j i}
    rw [Finset.sum_singleton] at ht
    have hl := Real.log_le_log (by positivity) ht
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at hl
    have h1 := log_factorial_le (M i + j i)
    have h2 := log_factorial_le (j i)
    rw [← add_div, ← neg_div]
    refine div_le_div_of_nonneg_right ?_ hi.le
    refine le_trans ?_ hl
    push_cast at h1 ⊢
    simp only [C]
    linarith
  · filter_upwards [hx.eventually_gt_atTop 0] with i hi
    have h := Real.log_lt_log (besselTail_pos hi _) (bessel_chernoff_tail (M i) hi)
    rw [Real.log_exp] at h
    rw [div_le_iff₀ hi]
    linarith

/-- Growth below the threshold: if `x → ∞`, `M/x → A` and `debyeRate A > 0`, the tail diverges. -/
theorem tendsto_besselTail_atTop (hrate : 0 < debyeRate A) (hx : Tendsto x l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / x i) l (𝓝 A)) :
    Tendsto (fun i => besselTail (x i) (M i)) l atTop := by
  have h := (tendsto_log_besselTail_div hx hM).pos_mul_atTop hrate hx
  refine (Real.tendsto_exp_atTop.comp h).congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply]
  rw [div_mul_cancel₀ _ hi.ne', Real.exp_log (besselTail_pos hi _)]

/-- Decay above the threshold: if `x → ∞`, `M/x → A` and `debyeRate A < 0`, the tail tends to
zero. -/
theorem tendsto_besselTail_zero (hrate : debyeRate A < 0) (hx : Tendsto x l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / x i) l (𝓝 A)) :
    Tendsto (fun i => besselTail (x i) (M i)) l (𝓝 0) := by
  have h := (tendsto_log_besselTail_div hx hM).neg_mul_atTop hrate hx
  refine (Real.tendsto_exp_atBot.comp h).congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply]
  rw [div_mul_cancel₀ _ hi.ne', Real.exp_log (besselTail_pos hi _)]

end Rate

/-- There is a threshold `Astar`, with `exp 1 < Astar` and `3 < Astar < 3.05`. As `n → ∞` with
`x n → ∞` and `M n / x n → A ≥ 0`, the tail diverges for `A < Astar`, vanishes for `A > Astar`,
and has zero exponential rate for `A = Astar`. For every `x > 0`, it is below one once
`Astar * x ≤ M`. -/
theorem besselTail_threshold :
    ∃ Astar : ℝ, (exp 1 < Astar ∧ 3 < Astar ∧ Astar < 3.05 ∧ debyeRate Astar = 0) ∧
      (∀ (x : ℕ → ℝ) (M : ℕ → ℕ) (A : ℝ), 0 ≤ A → Tendsto x atTop atTop →
        Tendsto (fun n => (M n : ℝ) / x n) atTop (𝓝 A) →
        (A < Astar → Tendsto (fun n => besselTail (x n) (M n)) atTop atTop) ∧
        (Astar < A → Tendsto (fun n => besselTail (x n) (M n)) atTop (𝓝 0)) ∧
        (A = Astar →
          Tendsto (fun n => Real.log (besselTail (x n) (M n)) / x n) atTop (𝓝 0))) ∧
      (∀ (x : ℝ) (M : ℕ), 0 < x → Astar * x ≤ M → besselTail x M < 1) := by
  obtain ⟨B, ⟨hB, hB0⟩, -⟩ := debyeRate_existsUnique_zero
  obtain ⟨h1, h2, h3⟩ := debyeRate_root_bracket hB hB0
  refine ⟨B, ⟨h1, h2, h3, hB0⟩, fun x M A hA hx hM => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun x M hx hM => ?_⟩
  · refine tendsto_besselTail_atTop ?_ hx hM
    rw [← hB0]; exact debyeRate_strictAntiOn hA hB.le h
  · refine tendsto_besselTail_zero ?_ hx hM
    rw [← hB0]; exact debyeRate_strictAntiOn hB.le hA h
  · have := tendsto_log_besselTail_div hx hM
    rwa [h, hB0] at this
  · refine (bessel_chernoff_tail M hx).trans_le ?_
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.2 (mul_nonpos_of_nonneg_of_nonpos hx.le ?_)
    rw [← hB0]
    exact debyeRate_strictAntiOn.antitoneOn hB.le (by simp; positivity) ((le_div_iff₀ hx).2 hM)

/-! ## Comparison with the printed right-hand side -/

/-- The factor multiplying `1/(1 - ex/M)` in the printed bound. -/
lemma printedBound_eq (x : ℝ) (M : ℕ) :
    printedBound x M = (exp 1 * x / M) ^ M / √(2 * π * M) / (1 - exp 1 * x / M) := by
  unfold printedBound; ring

lemma pow_div_factorial_le {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : M ≠ 0) :
    x ^ M / (M ! : ℝ) ≤ (exp 1 * x / M) ^ M / √(2 * π * M) := by
  have hM' : (0 : ℝ) < M := by positivity
  have h := Stirling.le_factorial_stirling M
  calc x ^ M / (M ! : ℝ) ≤ x ^ M / (√(2 * π * M) * (M / exp 1) ^ M) := by gcongr
    _ = _ := by rw [div_pow, div_pow, mul_pow]; field_simp

lemma le_pow_div_factorial {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : M ≠ 0) :
    (exp 1 * x / M) ^ M / √(2 * π * M) ≤ x ^ M / (M ! : ℝ) * exp (1 / (12 * M)) := by
  have hM' : (0 : ℝ) < M := by positivity
  have h := factorial_le_robbins hM
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc (exp 1 * x / M) ^ M / √(2 * π * M) * (M ! : ℝ)
      ≤ (exp 1 * x / M) ^ M / √(2 * π * M) *
        (√(2 * π * M) * (M / exp 1) ^ M * exp (1 / (12 * M))) := by gcongr
    _ = x ^ M * exp (1 / (12 * M)) := by
        rw [div_pow, div_pow, mul_pow]; field_simp

/-- Sufficient condition for the printed estimate to fail. -/
theorem printedBound_lt_tail_of {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : exp 1 * x < M)
    (h : exp (1 / (12 * M)) < (1 - exp 1 * x / M) * (1 + (x ^ 2 + x) / (M + 1))) :
    printedBound x M < besselTail x M := by
  have hM' : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM'
  have hr : 0 < 1 - exp 1 * x / M := by rw [sub_pos, div_lt_one hM']; exact hM
  refine lt_of_lt_of_le ?_ (two_layer_le_tail hx M)
  rw [printedBound_eq, div_lt_iff₀ hr]
  calc _ ≤ x ^ M / (M ! : ℝ) * exp (1 / (12 * M)) := le_pow_div_factorial hx hM0
    _ < x ^ M / (M ! : ℝ) * ((1 - exp 1 * x / M) * (1 + (x ^ 2 + x) / (M + 1))) := by gcongr
    _ = _ := by ring

/-- The printed estimate holds strictly for every admissible `M` when `0 < x ≤ e - 1`. -/
theorem tail_lt_printedBound_of_small {x : ℝ} (hx : 0 < x) (hxe : x ≤ exp 1 - 1) {M : ℕ}
    (hM : exp 1 * x < M) : besselTail x M < printedBound x M := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hM' : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM0
  have hr0 : 0 < exp 1 * x / M := by positivity
  have hr : 0 < 1 - exp 1 * x / M := by rw [sub_pos, div_lt_one hM']; exact hM
  have hxM : x < M + 1 := by nlinarith
  have hy : 0 < 1 - x / (M + 1) := by rw [sub_pos, div_lt_one (by positivity)]; exact hxM
  have hsq : x ^ 2 ≤ M + 1 := by
    rcases Nat.lt_or_ge M 2 with h2 | h2
    · have : M = 1 := by omega
      subst this
      norm_num at hM ⊢
      nlinarith
    · have : (2 : ℝ) ≤ M := by exact_mod_cast h2
      nlinarith
  have hinv : (1 - x / (M + 1))⁻¹ ≤ exp (x / (M + 1 - x)) := by
    have h := Real.add_one_le_exp (x / (M + 1 - x))
    refine le_trans (le_of_eq ?_) h
    have : (M : ℝ) + 1 - x ≠ 0 := by linarith
    field_simp
    ring
  have hexpo : x ^ 2 / (M + 1) + x / (M + 1 - x) ≤ exp 1 * x / M := by
    have hd : 0 < (M : ℝ) + 1 - x := by linarith
    have hstep : M / (M + 1 - x) ≤ 1 + x / (M + 1) := by
      rw [div_le_iff₀ hd]
      have : (1 + x / (M + 1)) * (M + 1 - x) = M + 1 - x ^ 2 / (M + 1) := by field_simp; ring
      rw [this]
      have : x ^ 2 / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 hsq
      linarith
    have hkey : M * x / (M + 1) + M / (M + 1 - x) ≤ exp 1 := by
      have : M * x / (M + 1) = x - x / (M + 1) := by field_simp; ring
      rw [this]; linarith
    calc x ^ 2 / (M + 1) + x / (M + 1 - x)
        = x / M * (M * x / (M + 1) + M / (M + 1 - x)) := by field_simp
      _ ≤ x / M * exp 1 := by gcongr
      _ = _ := by ring
  have hstrict : 1 - exp 1 * x / M < exp (-(exp 1 * x / M)) := by
    have := Real.add_one_lt_exp (x := -(exp 1 * x / M)) (by linarith)
    linarith
  rw [printedBound_eq, lt_div_iff₀ hr]
  set P := (exp 1 * x / M) ^ M / √(2 * π * M) with hP
  have hPpos : 0 < P := by positivity
  calc besselTail x M * (1 - exp 1 * x / M)
      ≤ (P * exp (x ^ 2 / (M + 1)) * exp (x / (M + 1 - x))) * (1 - exp 1 * x / M) := by
        gcongr
        refine (besselTail_le_geometric hx hxM).trans ?_
        gcongr
        exact pow_div_factorial_le hx hM0
    _ ≤ P * exp (exp 1 * x / M) * (1 - exp 1 * x / M) := by
        rw [mul_assoc P, ← Real.exp_add]
        gcongr
    _ < P * exp (exp 1 * x / M) * exp (-(exp 1 * x / M)) := by gcongr
    _ = P := by rw [mul_assoc, ← Real.exp_add]; simp

/-- Failure region: on `ex < M`, the condition `(x + 1)(1 - ex/M) ≥ 6` makes the printed
estimate false. -/
theorem printedBound_lt_tail_of_region {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : exp 1 * x < M)
    (h : 6 ≤ (x + 1) * (1 - exp 1 * x / M)) : printedBound x M < besselTail x M := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hM' : (0 : ℝ) < M := lt_trans (by positivity) hM
  refine printedBound_lt_tail_of hx hM ?_
  set r := exp 1 * x / M with hr
  have hr0 : 0 < r := by positivity
  have hx5 : 5 < x := by nlinarith
  have hM13 : (13 : ℝ) < M := by nlinarith
  have hM14 : (14 : ℝ) ≤ M := by exact_mod_cast (show 13 < M by exact_mod_cast hM13)
  have hrM : r * M = exp 1 * x := by rw [hr]; field_simp
  have hs : 2 * r ≤ (1 - r) * ((x ^ 2 + x) / (M + 1)) := by
    rw [show (1 - r) * ((x ^ 2 + x) / (M + 1)) = x * ((x + 1) * (1 - r)) / (M + 1) by ring,
      le_div_iff₀ (by positivity)]
    have h1 : x * 6 ≤ x * ((x + 1) * (1 - r)) := by gcongr
    have h2 : 2 * r * (M + 1) ≤ 2 * (15 / 14) * (exp 1 * x) := by
      rw [← hrM]; nlinarith
    nlinarith
  have hrlow : 13 / M < r := by
    rw [hr]; gcongr; nlinarith
  have hu : (1 : ℝ) / (12 * M) = 1 / 12 * (1 / M) := by field_simp
  have hinv : (1 : ℝ) / M ≤ 1 := (div_le_one hM').2 (by linarith)
  have hinv0 : (0 : ℝ) < 1 / M := by positivity
  have hexp : exp (1 / (12 * M)) ≤ 1 + 2 * (1 / (12 * M)) := by
    have hu1 : (1 : ℝ) / (12 * M) ≤ 1 / 2 := by rw [hu]; linarith
    have hu0 : (0 : ℝ) < 1 / (12 * M) := by positivity
    have h := Real.exp_bound_div_one_sub_of_interval hu0.le (by linarith)
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h13 : 13 / (M : ℝ) = 13 * (1 / M) := by ring
  rw [mul_add, mul_one]
  rw [hu] at hexp ⊢
  linarith

/-- If `x → ∞` with `M > 0` and `ex/M ≤ q` eventually for a fixed `q < 1`, the printed estimate
eventually fails.
This covers every limiting ratio `M/x → A > e` and also `M/x → ∞`. -/
theorem printedBound_eventually_fails {ι : Type*} {l : Filter ι} {x : ι → ℝ} {M : ι → ℕ} {q : ℝ}
    (hq : q < 1) (hx : Tendsto x l atTop) (hM : ∀ᶠ i in l, 0 < M i ∧ exp 1 * x i / M i ≤ q) :
    ∀ᶠ i in l, printedBound (x i) (M i) < besselTail (x i) (M i) := by
  have hq' : 0 < 1 - q := by linarith
  filter_upwards [hM, hx.eventually_ge_atTop (6 / (1 - q)), hx.eventually_gt_atTop 0]
    with i ⟨hMi, hri⟩ hxi hx0
  have hMi' : (0 : ℝ) < M i := by exact_mod_cast hMi
  refine printedBound_lt_tail_of_region hx0 ((div_lt_one hMi').1 (by linarith)) ?_
  rw [div_le_iff₀ hq'] at hxi
  nlinarith

/-- If `x → ∞` and `M/x → A > e`, then `(1/x) log` of the printed right-hand side tends to
`naiveRate A < 0`, the printed right-hand side tends to zero, and the ratio of the tail to it
diverges. -/
theorem printedBound_fixed_ratio {ι : Type*} {l : Filter ι} {x : ι → ℝ} {M : ι → ℕ} {A : ℝ}
    (hA : exp 1 < A) (hx : Tendsto x l atTop)
    (hM : Tendsto (fun i => (M i : ℝ) / x i) l (𝓝 A)) :
    Tendsto (fun i => Real.log (printedBound (x i) (M i)) / x i) l (𝓝 (naiveRate A)) ∧
    Tendsto (fun i => printedBound (x i) (M i)) l (𝓝 0) ∧
    Tendsto (fun i => besselTail (x i) (M i) / printedBound (x i) (M i)) l atTop := by
  have hA0 : 0 < A := (exp_pos 1).trans hA
  have hadm : ∀ᶠ i in l, 0 < x i ∧ exp 1 * x i < M i := by
    filter_upwards [hx.eventually_gt_atTop 0, hM.eventually_const_lt hA] with i hi hi2
    exact ⟨hi, (lt_div_iff₀ hi).1 hi2⟩
  have hpos : ∀ᶠ i in l, 0 < printedBound (x i) (M i) := by
    filter_upwards [hadm] with i ⟨hi, hi2⟩
    have hMi : (0 : ℝ) < M i := lt_trans (by positivity) hi2
    have : 0 < 1 - exp 1 * x i / M i := by rw [sub_pos, div_lt_one hMi]; exact hi2
    unfold printedBound; positivity
  have hrate : Tendsto (fun i => Real.log (printedBound (x i) (M i)) / x i) l
      (𝓝 (naiveRate A)) := by
    have h1 : Tendsto (fun i => (M i : ℝ) / x i * (1 - Real.log ((M i : ℝ) / x i))) l
        (𝓝 (A * (1 - Real.log A))) :=
      hM.mul (tendsto_const_nhds.sub ((Real.continuousAt_log hA0.ne').tendsto.comp hM))
    have h2 := (tendsto_log_nat_div hx hM).div_const 2
    have h3 := hx.const_div_atTop (Real.log (2 * π) / 2)
    have h4 : Tendsto (fun i => Real.log (1 - exp 1 / ((M i : ℝ) / x i))) l
        (𝓝 (Real.log (1 - exp 1 / A))) := by
      refine (Real.continuousAt_log ?_).tendsto.comp
        (tendsto_const_nhds.sub (tendsto_const_nhds.div hM hA0.ne'))
      have : exp 1 / A < 1 := (div_lt_one hA0).2 hA
      linarith
    have h5 := h4.div_atTop hx
    have h := ((h1.sub h2).sub h3).sub h5
    simp only [zero_div, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hadm] with i ⟨hi, hi2⟩
    have hMi : (0 : ℝ) < M i := lt_trans (by positivity) hi2
    have hr : 0 < 1 - exp 1 * x i / M i := by rw [sub_pos, div_lt_one hMi]; exact hi2
    have hlogR : Real.log (printedBound (x i) (M i)) =
        M i * (1 + Real.log (x i) - Real.log (M i)) - (Real.log (2 * π) + Real.log (M i)) / 2
          - Real.log (1 - exp 1 * x i / M i) := by
      rw [printedBound_eq, Real.log_div (by positivity) hr.ne',
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (by positivity),
        Real.log_mul (by positivity) hMi.ne', Real.log_div (by positivity) hMi.ne',
        Real.log_mul (exp_pos 1).ne' hi.ne', Real.log_exp]
    rw [hlogR, Real.log_div hMi.ne' hi.ne',
      show exp 1 / ((M i : ℝ) / x i) = exp 1 * x i / M i by field_simp]
    field_simp
    ring
  have hneg : naiveRate A < 0 := by
    have hlog : 1 < Real.log A := by rwa [Real.lt_log_iff_exp_lt hA0]
    exact mul_neg_of_pos_of_neg hA0 (by linarith)
  refine ⟨hrate, ?_, ?_⟩
  · refine (Real.tendsto_exp_atBot.comp (hrate.neg_mul_atTop hneg hx)).congr' ?_
    filter_upwards [hadm, hpos] with i ⟨hi, _⟩ hp
    simp only [Function.comp_apply]
    rw [div_mul_cancel₀ _ hi.ne', Real.exp_log hp]
  · have hdiff := (tendsto_log_besselTail_div hx hM).sub hrate
    have hgap : 0 < debyeRate A - naiveRate A := sub_pos.2 (debyeRate_gt_naiveRate hA0)
    refine (Real.tendsto_exp_atTop.comp (hdiff.pos_mul_atTop hgap hx)).congr' ?_
    filter_upwards [hadm, hpos] with i ⟨hi, _⟩ hp
    simp only [Function.comp_apply]
    rw [← sub_div, div_mul_cancel₀ _ hi.ne', Real.exp_sub, Real.exp_log (besselTail_pos hi _),
      Real.exp_log hp]

/-- Fixed `x > 0`, `M → ∞`: the printed estimate eventually fails if `x² - (e - 1)x > 1/12`. -/
theorem printedBound_eventually_fails_fixed_x {x : ℝ} (hx : 0 < x)
    (h : 1 / 12 < x ^ 2 - (exp 1 - 1) * x) :
    ∀ᶠ M : ℕ in atTop, printedBound x M < besselTail x M := by
  have hinv : Tendsto (fun M : ℕ => (1 : ℝ) / M) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hfrac : Tendsto (fun M : ℕ => (M : ℝ) / (M + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hL : Tendsto (fun M : ℕ => (1 - exp 1 * x * (1 / M)) * ((x ^ 2 + x) * ((M : ℝ) / (M + 1)))
      - exp 1 * x) atTop (𝓝 ((1 - exp 1 * x * 0) * ((x ^ 2 + x) * 1) - exp 1 * x)) :=
    ((tendsto_const_nhds.sub (hinv.const_mul _)).mul (hfrac.const_mul _)).sub_const _
  have hR : Tendsto (fun M : ℕ => (1 : ℝ) / (12 - 1 / M)) atTop (𝓝 (1 / (12 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hinv) (by norm_num)
  have hlt : (1 : ℝ) / (12 - 0) < (1 - exp 1 * x * 0) * ((x ^ 2 + x) * 1) - exp 1 * x := by
    norm_num; linarith
  filter_upwards [hR.eventually_lt hL hlt, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (exp 1 * x)] with M hM hM1 hMx
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hM' : (0 : ℝ) < M := by linarith
  refine printedBound_lt_tail_of hx hMx ?_
  have hu : (1 : ℝ) / (12 * M) < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) hu).trans_lt ?_
  have e1 : 1 / (1 - 1 / (12 * (M : ℝ))) = 1 + 1 / (12 - 1 / M) * (1 / M) := by
    have : (12 : ℝ) * M - 1 ≠ 0 := by linarith
    field_simp
    ring
  have e2 : (1 - exp 1 * x / M) * (1 + (x ^ 2 + x) / (M + 1)) =
      1 + ((1 - exp 1 * x * (1 / M)) * ((x ^ 2 + x) * ((M : ℝ) / (M + 1))) - exp 1 * x)
        * (1 / M) := by
    field_simp
    ring
  rw [e1, e2]
  gcongr

/-! ### Explicit witnesses -/

/-- `(x, M) = (1, 3)`: the printed estimate holds. -/
theorem witness_holds_one_three : exp 1 * 1 < (3 : ℕ) ∧ besselTail 1 3 < printedBound 1 3 := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have h : exp 1 * 1 < ((3 : ℕ) : ℝ) := by norm_num; linarith
  exact ⟨h, tail_lt_printedBound_of_small one_pos (by linarith) h⟩

lemma printedBound_le_of {x c s : ℝ} (hx : 0 < x) {M : ℕ} (hM : 0 < M) (hc : exp 1 ≤ c)
    (hcM : c * x < M) (hs : 0 < s) (hs2 : s ^ 2 ≤ 6.28 * M) :
    printedBound x M ≤ (c * x / M) ^ M / s / (1 - c * x / M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc0 : 0 < c := (exp_pos 1).trans_le hc
  have h1 : 0 < 1 - c * x / M := by rw [sub_pos, div_lt_one hM']; exact hcM
  have hr : exp 1 * x / M ≤ c * x / M := by gcongr
  have hsq : s ≤ √(2 * π * M) := by
    refine Real.le_sqrt_of_sq_le (hs2.trans ?_)
    have := pi_gt_d2
    gcongr; linarith
  rw [printedBound_eq]
  gcongr

/-- `(x, M) = (10, 30)`: the printed estimate fails. -/
theorem witness_fails_ten_thirty :
    exp 1 * 10 < (30 : ℕ) ∧ printedBound 10 30 < besselTail 10 30 := by
  have he2 : exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  refine ⟨by norm_num; linarith, ?_⟩
  refine (printedBound_le_of (c := 2.72) (s := 13.7) (by norm_num) (by norm_num) he2
    (by norm_num) (by norm_num) (by norm_num)).trans_lt ?_
  refine lt_of_lt_of_le ?_ (sum_series_le_tail (by norm_num) 30 {2, 3, 4})
  norm_num [Nat.factorial]

/-- `(x, M) = (20, 56)`: the printed right-hand side is below one and the tail is above one. -/
theorem witness_fails_twenty :
    exp 1 * 20 < (56 : ℕ) ∧ printedBound 20 56 < 1 ∧ 1 < besselTail 20 56 := by
  have he2 : exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  refine ⟨by norm_num; linarith, ?_, ?_⟩
  · refine (printedBound_le_of (c := 2.72) (s := 18.7) (by norm_num) (by norm_num) he2
      (by norm_num) (by norm_num) (by norm_num)).trans_lt ?_
    norm_num
  · refine lt_of_lt_of_le ?_ (sum_series_le_tail (by norm_num) 56 {5})
    norm_num [Nat.factorial]

/-- `(x, M) = (11, 30)`: the ratio `30/11` lies above `e` and the tail exceeds one, yet the
printed estimate holds because `ex/M` is close to one. -/
theorem witness_holds_near_edge :
    exp 1 * 11 < (30 : ℕ) ∧ 1 < besselTail 11 30 ∧ besselTail 11 30 < printedBound 11 30 := by
  have he1 := Real.exp_one_gt_d9
  have he2 := Real.exp_one_lt_d9
  have hadm : exp 1 * 11 < ((30 : ℕ) : ℝ) := by norm_num; linarith
  refine ⟨hadm, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (sum_series_le_tail (by norm_num) 30 {2, 3, 4})
    norm_num [Nat.factorial]
  · have hr : 0 < 1 - exp 1 * 11 / ((30 : ℕ) : ℝ) := by
      rw [sub_pos, div_lt_one (by norm_num)]; exact hadm
    have hr2 : 1 - exp 1 * 11 / ((30 : ℕ) : ℝ) < 1 / 200 := by norm_num; linarith
    have hE : exp ((11 : ℝ) ^ 2 / ((30 : ℕ) + 1)) < 60 := by
      have h4 : exp (4 : ℝ) = exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
      calc exp ((11 : ℝ) ^ 2 / ((30 : ℕ) + 1)) ≤ exp 4 := Real.exp_le_exp.2 (by norm_num)
        _ = exp 1 ^ 4 := h4
        _ ≤ 2.72 ^ 4 := by gcongr; linarith
        _ < 60 := by norm_num
    rw [printedBound_eq, lt_div_iff₀ hr]
    set P := (exp 1 * 11 / ((30 : ℕ) : ℝ)) ^ 30 / √(2 * π * ((30 : ℕ) : ℝ)) with hP
    have hPpos : 0 < P := by positivity
    have hT : besselTail 11 30 ≤ P * 60 * 2 := by
      refine (besselTail_le_geometric (by norm_num) (by norm_num)).trans ?_
      gcongr
      · exact pow_div_factorial_le (by norm_num) (by norm_num)
      · norm_num
    calc besselTail 11 30 * (1 - exp 1 * 11 / ((30 : ℕ) : ℝ))
        ≤ P * 60 * 2 * (1 / 200) := by gcongr
      _ < P := by linarith

/-! ## Index error in the finite window -/

/-- The largest index shift over `|k| ≤ M` is exactly `|d| + M`. -/
theorem isGreatest_index_error (d : ℤ) (M : ℕ) :
    IsGreatest ((fun k : ℤ => |d - k|) '' {k | |k| ≤ (M : ℤ)}) (|d| + M) := by
  constructor
  · rcases le_total 0 d with h | h
    · refine ⟨-M, by simp, ?_⟩
      simp only [sub_neg_eq_add]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg h]
    · refine ⟨M, by simp, ?_⟩
      simp only
      rw [abs_of_nonpos (by linarith [Int.natCast_nonneg M]), abs_of_nonpos h]
      ring
  · rintro _ ⟨k, hk, rfl⟩
    exact (abs_sub d k).trans (by simpa using hk)

/-- The square printed in the denominator remainder, `(|d| - M)²`, is exceeded by some admissible
`(d - k)²` exactly when both `d` and `M` are nonzero. -/
theorem denominator_square_exceeded_iff (d : ℤ) (M : ℕ) :
    (∃ k : ℤ, |k| ≤ (M : ℤ) ∧ (|d| - M) ^ 2 < (d - k) ^ 2) ↔ d ≠ 0 ∧ M ≠ 0 := by
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨?_, ?_⟩
    · rintro rfl
      have := sq_le_sq' (by linarith [neg_abs_le k]) ((le_abs_self k).trans hk)
      simp at h; linarith
    · rintro rfl
      have : k = 0 := by simpa using hk
      subst this
      simp at h
  · rintro ⟨hd, hM⟩
    obtain ⟨k, hk, hkeq⟩ := (isGreatest_index_error d M).1
    refine ⟨k, hk, ?_⟩
    simp only at hkeq
    rw [← sq_abs (d - k), hkeq]
    have h1 : 0 < |d| := abs_pos.2 hd
    have h2 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    nlinarith

open LeanHEP.Topics.StrongCP.Extensions.T001_81 in
/-- `0 ≤ 1 - I_n(y)/I_0(y) ≤ 2n²/y` for every integer `n` and `y > 0`. -/
theorem bessel_order_error (n : ℤ) {y : ℝ} (hy : 0 < y) :
    0 ≤ 1 - besselI n y / besselI 0 y ∧ 1 - besselI n y / besselI 0 y ≤ 2 * (n : ℝ) ^ 2 / y := by
  have h0 : 0 < besselI 0 y := besselI_zero_pos y
  have hanti := (besselI_strictAnti_nat hy).antitone
  have hle : ∀ m : ℕ, besselI (m : ℤ) y ≤ besselI 0 y := fun m => by
    simpa using hanti (Nat.zero_le m)
  have hstep : ∀ m : ℕ, besselI 0 y - besselI (m : ℤ) y ≤ m * (m + 1) / y * besselI 0 y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hrec := besselI_recurrence_int ((m : ℤ) + 1) hy
      have e1 : (m : ℤ) + 1 - 1 = m := by ring
      have e2 : (m : ℤ) + 1 + 1 = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
      have e3 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2, e3] at hrec
      have hdec : besselI ((m + 2 : ℕ) : ℤ) y ≤ besselI ((m + 1 : ℕ) : ℤ) y := hanti (by omega)
      have hmul : 2 * (((m + 1 : ℕ) : ℤ) : ℝ) / y * besselI ((m + 1 : ℕ) : ℤ) y ≤
          2 * (((m + 1 : ℕ) : ℤ) : ℝ) / y * besselI 0 y := by
        have := hle (m + 1)
        gcongr
      have hsum : ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1) / y * besselI 0 y =
          m * (m + 1) / y * besselI 0 y + 2 * (((m + 1 : ℕ) : ℤ) : ℝ) / y * besselI 0 y := by
        push_cast; ring
      rw [hsum]
      linarith
  have hn := LeanHEP.Topics.StrongCP.SmallVolumeConverse.besselI_natAbs n y
  have hle' := hle n.natAbs
  have hst := hstep n.natAbs
  rw [hn] at hle' hst
  refine ⟨by rw [sub_nonneg, div_le_one h0]; exact hle', ?_⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h0]
  have hsq : ((n.natAbs : ℕ) : ℝ) * (n.natAbs + 1) ≤ 2 * (n : ℝ) ^ 2 := by
    have h1 : ((n.natAbs : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have h2 : ((n.natAbs : ℕ) : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow two_ne_zero n.natAbs
    nlinarith
  have : ((n.natAbs : ℕ) : ℝ) * (n.natAbs + 1) / y * besselI 0 y ≤
      2 * (n : ℝ) ^ 2 / y * besselI 0 y := by gcongr
  nlinarith

/-- For `y > 0` and `|k| ≤ M`, the relative error of `I_{d-k}(y)` against `I_0(y)` is at most
`2(|d| + M)²/y`, with the square printed in the numerator remainder. -/
theorem numerator_error_uniform (d : ℤ) (M : ℕ) {k : ℤ} (hk : |k| ≤ (M : ℤ)) {y : ℝ}
    (hy : 0 < y) :
    |besselI (d - k) y / besselI 0 y - 1| ≤ 2 * (|(d : ℝ)| + M) ^ 2 / y := by
  obtain ⟨h1, h2⟩ := bessel_order_error (d - k) hy
  rw [abs_sub_comm, abs_of_nonneg h1]
  refine h2.trans ?_
  have h : |d - k| ≤ |d| + M := (isGreatest_index_error d M).2 ⟨k, hk, rfl⟩
  have h' : |((d - k : ℤ) : ℝ)| ≤ |(d : ℝ)| + M := by exact_mod_cast h
  rw [← sq_abs ((d - k : ℤ) : ℝ)]
  gcongr

/-- No constant makes `(|d| - M)²/y` a uniform bound. At `d = M = 1`, `k = -1` it vanishes, and
the actual relative error is positive for every `y > 0`. -/
theorem denominator_error_not_uniform (C : ℝ) :
    ∃ (d : ℤ) (M : ℕ) (k : ℤ), |k| ≤ (M : ℤ) ∧
      ∀ y : ℝ, 0 < y → C * (|(d : ℝ)| - M) ^ 2 / y < |besselI (d - k) y / besselI 0 y - 1| := by
  refine ⟨1, 1, -1, by simp, fun y hy => ?_⟩
  have h0 : 0 < besselI 0 y := besselI_zero_pos y
  have hlt : besselI 2 y < besselI 0 y := by
    have := T001_81.besselI_strictAnti_nat hy (show 0 < 2 by norm_num)
    simpa using this
  have h1 : besselI 2 y / besselI 0 y < 1 := (div_lt_one h0).2 hlt
  norm_num
  linarith

/-! ## Provenance -/

def tendsto_log_besselTail_div_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_98.tendsto_log_besselTail_div"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1999
    lineEnd := 2026
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "claude-opus-5-6"
    reasoningEffort := .high
  }

def printedBound_lt_tail_of_region_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_98.printedBound_lt_tail_of_region"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1999
    lineEnd := 2026
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "claude-opus-5-6"
    reasoningEffort := .high
  }

def printedBound_fixed_ratio_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_98.printedBound_fixed_ratio"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1999
    lineEnd := 2026
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "claude-opus-5-6"
    reasoningEffort := .high
  }

def tail_lt_printedBound_of_small_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_98.tail_lt_printedBound_of_small"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1999
    lineEnd := 2026
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "claude-opus-5-6"
    reasoningEffort := .high
  }

def besselTail_threshold_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_98.besselTail_threshold"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "claude-opus-5-6"
    reasoningEffort := .high
  }

def numerator_error_uniform_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_98.numerator_error_uniform"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2050
    lineEnd := 2079
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "claude-opus-5-6"
    reasoningEffort := .high
  }

def denominator_error_not_uniform_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_98.denominator_error_not_uniform"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2050
    lineEnd := 2079
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "claude-opus-5-6"
    reasoningEffort := .high
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_98
