/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_42
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Moving zeros at the regular phase π

Ai:2022htq, CP_proceedings_arxiv.tex L147–160 (EQ-02, EQ-03).
M is the inclusive radius, so the strict cutoff in the paper is N = M + 1.
We study the exact finite sums, including the region where the cutoff and
the real Bessel argument can both be large. The volume-first limit at each
fixed cutoff is a separate statement.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.Audits.ANOM_001_10

open Filter Topology Real AnalyticInsertion PhaseFactorizedSectorModel
open OddRootOfUnityClassification

noncomputable section

/-! ## Bounds from the cosine integral and three-term recurrence -/

lemma reflected (n : ℤ) (x : ℝ) : besselI (-n) x = besselI n x := by
  simp [besselI, coeff, kernel, neg_mul]

lemma order_bound (n : ℤ) {x : ℝ} (hx : 0 ≤ x) : |besselI n x| ≤ exp x := by
  have hb (t : ℝ) : ‖kernel n x t‖ ≤ exp x := by
    rw [kernel, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
      (exp_le_exp.mpr (mul_le_of_le_one_right hx (cos_le_one _)))
  have hh : ‖coeff n x‖ ≤ exp x * |π - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hb t
  rwa [Real.norm_eq_abs, sub_zero, abs_of_pos pi_pos, ← div_le_iff₀ pi_pos,
    ← abs_of_pos pi_pos, ← abs_div] at hh

lemma recurrence (n : ℕ) (x : ℝ) :
    ((n : ℝ) + 1) * besselI (↑(n+1 : ℕ)) x =
      x / 2 * (besselI n x - besselI (↑(n+2 : ℕ)) x) := by
  have h := coeff_recurrence (↑(n+1 : ℕ)) x
  rw [show (↑(n+1 : ℕ) : ℤ) - 1 = n by omega,
    show (↑(n+1 : ℕ) : ℤ) + 1 = ↑(n+2 : ℕ) by omega, Int.cast_natCast, Nat.cast_add,
    Nat.cast_one] at h
  unfold besselI
  rw [← sub_div, ← mul_div_assoc, ← mul_div_assoc, h]

lemma order_decay {x X : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) {n : ℕ} (hn : 0 < n) :
    |besselI n x| ≤ X * exp X / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [le_div_iff₀ (by positivity), mul_comm, ← abs_of_pos (by positivity : 0 < (↑(k+1 : ℕ) : ℝ)),
    ← abs_mul, Nat.cast_add, Nat.cast_one, recurrence, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x / 2)]
  have hh := abs_sub (besselI k x) (besselI (↑(k+2 : ℕ)) x)
  have he := exp_le_exp.mpr hX
  have hs := hh.trans (add_le_add ((order_bound _ hx).trans he) ((order_bound _ hx).trans he))
  calc
    _ ≤ X / 2 * (exp X + exp X) :=
      mul_le_mul (by linarith) hs (abs_nonneg _) (by linarith)
    _ = _ := by ring

lemma order_tendsto_zero {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => besselI n x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_natCast_atTop_atTop.const_div_atTop (x * exp x))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact order_decay hx le_rfl hn

theorem positive_of_three_term_recurrence {a : ℕ → ℝ} {x : ℝ} (ha : 0 < a 0) (hx : 0 < x)
    (hrec : ∀ n : ℕ, (↑n + 1) * a (n+1) = x / 2 * (a n - a (n+2)))
    (hlim : Tendsto a atTop (𝓝 0)) (n : ℕ) : 0 < a n := by
  have hx' : 0 < x / 2 := half_pos hx
  have hc : ∀ j : ℕ, 0 < (j : ℝ) + 1 := fun j =>
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) one_pos
  induction n with
  | zero => exact ha
  | succ n ih =>
    by_contra! h
    have hloop : ∀ k : ℕ, a n ≤ a (n + 2*k) ∧ a (n + 2*k + 1) ≤ 0 := by
      intro k
      induction k with
      | zero => exact ⟨le_rfl, h⟩
      | succ k hk =>
        let j := n + 2*k
        have h1 : a j ≤ a (j + 2) := by
          have hm := mul_nonpos_of_nonneg_of_nonpos (hc j).le hk.2
          rw [hrec j] at hm
          exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hm hx')
        have h2 : a (j + 1 + 2) ≤ a (j + 1) := by
          have hm := mul_nonneg (hc (j + 1)).le (ih.le.trans (hk.1.trans h1))
          rw [hrec (j + 1)] at hm
          exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hm hx')
        exact ⟨hk.1.trans h1, h2.trans hk.2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds ih))
    exact (hN (n + 2*N) (by omega)).not_ge (hloop N).1

lemma order_positive (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < besselI n x :=
  positive_of_three_term_recurrence (a := fun k => besselI k x)
    (by simpa using besselI_zero_pos x) hx (fun k => recurrence k x) (order_tendsto_zero hx.le) n

/-! ## Exact boundary term -/

def D (M : ℕ) (x : ℝ) : ℝ := ∑ n ∈ sectorWindow M, (-1 : ℝ) ^ n * besselI n x

def edge (M : ℕ) (x : ℝ) : ℝ := besselI M x + besselI (↑(M+1 : ℕ)) x

def G (M : ℕ) (x : ℝ) : ℝ := exp x * D M x

lemma window_step {A : Type*} [AddCommMonoid A] (f : ℤ → A) (M : ℕ) :
    (∑ n ∈ sectorWindow (M+1), f n) =
      f (-↑(M+1 : ℕ)) + (f (↑(M+1 : ℕ)) + ∑ n ∈ sectorWindow M, f n) := by
  have hw : sectorWindow (M+1) =
      insert (-↑(M+1 : ℕ)) (insert (↑(M+1 : ℕ)) (sectorWindow M)) := by
    ext n
    simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hw, Finset.sum_insert, Finset.sum_insert] <;>
    simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert] <;> omega

lemma D_step (M : ℕ) (x : ℝ) :
    D (M+1) x = 2 * (-1 : ℝ) ^ (M+1) * besselI (↑(M+1 : ℕ)) x + D M x := by
  unfold D
  rw [window_step, reflected, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  ring

lemma D_base (x : ℝ) : D 0 x = besselI 0 x := by simp [D, sectorWindow]

lemma D_at_zero (M : ℕ) : D M 0 = 1 := by
  simp [D, GenFun.besselI_at_zero, mul_ite, sectorWindow]

/-- The derivative telescopes down to the two outermost orders. -/
theorem D_deriv (M : ℕ) (x : ℝ) :
    HasDerivAt (D M) (-D M x + (-1 : ℝ)^M * edge M x) x := by
  induction M with
  | zero =>
    have h := besselI_deriv 0 x
    rw [zero_sub, reflected, zero_add] at h
    simp only [funext D_base, edge, Nat.cast_zero, pow_zero]
    convert h using 1
    norm_num
  | succ M ih =>
    have h := besselI_deriv (↑(M+1 : ℕ)) x
    rw [show (↑(M+1 : ℕ) : ℤ) - 1 = M by omega,
      show (↑(M+1 : ℕ) : ℤ) + 1 = ↑(M+2 : ℕ) by omega] at h
    rw [funext (D_step M)]
    convert (h.const_mul (2 * (-1 : ℝ) ^ (M+1))).fun_add ih using 1
    simp only [edge, pow_succ]
    ring

lemma D_cont (M : ℕ) : Continuous (D M) :=
  continuous_iff_continuousAt.mpr fun x => (D_deriv M x).continuousAt

lemma G_deriv (M : ℕ) (x : ℝ) :
    HasDerivAt (G M) (exp x * ((-1 : ℝ)^M * edge M x)) x := by
  unfold G
  convert (Real.hasDerivAt_exp x).fun_mul (D_deriv M x) using 1
  ring

lemma G_cont (M : ℕ) : Continuous (G M) :=
  continuous_iff_continuousAt.mpr fun x => (G_deriv M x).continuousAt

lemma edge_pos (M : ℕ) {x : ℝ} (hx : 0 < x) : 0 < edge M x :=
  add_pos (order_positive M hx) (order_positive (M+1) hx)

lemma G_odd {M : ℕ} (hM : Odd M) : StrictAntiOn (G M) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) (G_cont M).continuousOn fun x hx => ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(G_deriv M x).deriv, hM.neg_one_pow, neg_one_mul]
  exact mul_neg_of_pos_of_neg (exp_pos _) (neg_neg_of_pos (edge_pos M hx))

lemma G_even {M : ℕ} (hM : Even M) : StrictMonoOn (G M) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (G_cont M).continuousOn fun x hx => ?_
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(G_deriv M x).deriv, hM.neg_one_pow, one_mul]
  exact mul_pos (exp_pos _) (edge_pos M hx)

/-! ## The sign change escapes every bounded volume interval -/

lemma large_argument (M : ℕ) :
    Tendsto (fun x => D M x / besselI 0 x) atTop (𝓝 ((-1 : ℝ)^M)) := by
  induction M with
  | zero =>
    simp only [D_base, div_self (besselI_zero_pos _).ne', pow_zero]
    exact tendsto_const_nhds
  | succ M ih =>
    have h : Tendsto (fun x => besselI (↑(M+1 : ℕ)) x / besselI 0 x) atTop (𝓝 1) := by
      simp only [besselI, div_div_div_cancel_right₀ pi_ne_zero]
      exact leading (all_corrections _)
    have ht := (h.const_mul (2 * (-1 : ℝ)^(M+1))).add ih
    rw [show 2 * (-1 : ℝ)^(M+1) * 1 + (-1 : ℝ)^M = (-1 : ℝ)^(M+1) by rw [pow_succ]; ring] at ht
    simpa only [D_step, add_div, mul_div_assoc, Pi.add_apply] using ht

lemma eventually_negative {M : ℕ} (hM : Odd M) : ∀ᶠ x in atTop, D M x < 0 := by
  have h := large_argument M
  rw [hM.neg_one_pow] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx
  simpa only [Set.mem_Iio, div_lt_iff₀ (besselI_zero_pos x), zero_mul] using hx

lemma G_at_zero (M : ℕ) : G M 0 = 1 := by simp [G, D_at_zero]

/-- At fixed argument, the accumulated endpoint correction tends to zero.
The MVT uses a bound uniform on [0,X], with no Fourier inversion assumption. -/
theorem large_cutoff {X : ℝ} (hX : 0 < X) :
    Tendsto (fun M => G M X) atTop (𝓝 1) := by
  suffices h : Tendsto (fun M => G M X - 1) atTop (𝓝 0) by
    simpa only [sub_add_cancel, zero_add] using h.add_const 1
  have hb := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (X * exp X)
  have hc := ((hb.add hb).const_mul (exp X)).mul_const X
  rw [add_zero, mul_zero, zero_mul] at hc
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [eventually_gt_atTop 0] with M hM
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (G M)
    (fun t => exp t * ((-1 : ℝ)^M * edge M t)) hX (G_cont M).continuousOn
    (fun t _ => G_deriv M t)
  rw [G_at_zero, sub_zero, eq_div_iff hX.ne'] at he
  rw [← he, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hX, abs_of_pos (exp_pos _),
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h₁ := order_decay ht.1.le ht.2.le hM
  have h₂ := (order_decay ht.1.le ht.2.le (Nat.succ_pos M)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < (M : ℝ))
      (Nat.cast_le.mpr (Nat.le_succ M)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul (exp_le_exp.mpr ht.2.le)
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _) (exp_pos _).le) hX.le

theorem even_positive {M : ℕ} (hM : Even M) {x : ℝ} (hx : 0 < x) : 0 < D M x := by
  have h := G_even hM (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx.le) hx
  rw [G_at_zero] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans h : 0 < exp x * D M x) (exp_pos _).le

theorem odd_unique_zero {M : ℕ} (hM : Odd M) :
    ∃! x : ℝ, 0 < x ∧ D M x = 0 := by
  obtain ⟨b, hb, hd⟩ := ((eventually_gt_atTop 0).and (eventually_negative hM)).exists
  obtain ⟨x, hx, hz⟩ := intermediate_value_Ioo' hb.le (D_cont M).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (D M b) (D M 0) from ⟨hd, by rw [D_at_zero]; norm_num⟩)
  refine ⟨x, ⟨hx.1, hz⟩, fun y hy => (G_odd hM).injOn hy.1.le hx.1.le ?_⟩
  simp [G, hy.2, hz]

lemma derivative_at_zero {M : ℕ} (hM : Odd M) {x : ℝ} (hx : 0 < x) (hd : D M x = 0) :
    deriv (D M) x < 0 := by
  rw [(D_deriv M x).deriv, hd, neg_zero, zero_add, hM.neg_one_pow, neg_one_mul]
  exact neg_neg_of_pos (edge_pos M hx)

theorem zeros_escape {X : ℝ} (hX : 0 < X) :
    ∀ᶠ M in atTop, Odd M → ∃ x > X, D M x = 0 := by
  filter_upwards [(large_cutoff hX).eventually (lt_mem_nhds zero_lt_one)] with M hpos hM
  have hd : 0 < D M X := pos_of_mul_pos_right hpos (exp_pos _).le
  obtain ⟨b, hb, hn⟩ := ((eventually_gt_atTop X).and (eventually_negative hM)).exists
  obtain ⟨x, hx, hz⟩ := intermediate_value_Ioo' hb.le (D_cont M).continuousOn
    (show (0 : ℝ) ∈ Set.Ioo (D M b) (D M X) from ⟨hn, hd⟩)
  exact ⟨x, hx.1, hz⟩

open Set

/-- A sign change forces the logarithmic derivative to be unbounded in both
directions, even after discarding all the zeros. -/
theorem exists_logDeriv_lt_and_gt_of_sign_change
    {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    {a b : ℝ} (hab : a < b) (ha : 0 < f a) (hb : f b < 0) (M : ℝ) :
    (∃ x ∈ Ioo a b, f x ≠ 0 ∧ g x / f x < M) ∧
    (∃ y ∈ Ioo a b, f y ≠ 0 ∧ M < g y / f y) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hab.le hc.continuousOn ⟨hb, ha⟩
  let F (t : ℝ) := f t * f t * Real.exp ((-2 * M) * t)
  let D (t : ℝ) := (g t / f t - M) * (2 * F t)
  have hD (t : ℝ) : HasDerivAt F (D t) t := by
    have H := ((hf t).mul (hf t)).mul (((hasDerivAt_id' t).const_mul (-2 * M)).exp)
    convert H using 1
    dsimp [D, F]
    by_cases h : f t = 0
    · simp [h]
    · field_simp
      ring
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hFz : F z = 0 := by simp [F, hz0]
  have hpos (t : ℝ) (ht : f t ≠ 0) : 0 < F t :=
    mul_pos (mul_self_pos.mpr ht) (Real.exp_pos _)
  have hne (t : ℝ) (ht : D t ≠ 0) : f t ≠ 0 := by
    intro ht0
    exact ht (by simp [D, F, ht0])
  constructor
  · obtain ⟨x, hx, hxD⟩ := exists_hasDerivAt_eq_slope F D hz.1 hF.continuousOn
      (fun t _ => hD t)
    have hneg : D x < 0 := by
      rw [hxD, hFz]
      exact div_neg_of_neg_of_pos (sub_neg.mpr (hpos a ha.ne')) (sub_pos.mpr hz.1)
    have hx0 := hne x hneg.ne
    exact ⟨x, ⟨hx.1, hx.2.trans hz.2⟩, hx0,
      sub_neg.mp (neg_of_mul_neg_left hneg (mul_pos two_pos (hpos x hx0)).le)⟩
  · obtain ⟨y, hy, hyD⟩ := exists_hasDerivAt_eq_slope F D hz.2 hF.continuousOn
      (fun t _ => hD t)
    have hgt : 0 < D y := by
      rw [hyD, hFz]
      exact div_pos (sub_pos.mpr (hpos b hb.ne)) (sub_pos.mpr hz.2)
    have hy0 := hne y hgt.ne'
    exact ⟨y, ⟨hz.1.trans hy.1, hy.2⟩, hy0,
      sub_pos.mp (pos_of_mul_pos_left hgt (mul_pos two_pos (hpos y hy0)).le)⟩

/-! ## The actual insertion at z = 1, β(u) = u/2 -/

def coupling (u : ℝ) := u / 2

lemma coupling_deriv : HasDerivAt coupling (1/2) (Complex.normSq 1) :=
  (hasDerivAt_id' _).div_const 2

lemma phase_pi : phase π 1 = -1 := by
  simp [phase, phaseExp, mul_comm Complex.I, Complex.exp_pi_mul_I]

lemma partition_pi (M : ℕ) (x : ℝ) : partition coupling π (M+1) x 1 = ↑(D M x) := by
  rw [partition, strictWindow_succ, phase_pi, D]
  push_cast
  norm_num [coupling]

lemma odd_moment (M : ℕ) (x : ℝ) :
    ∑ n ∈ sectorWindow M, (-1 : ℂ)^n * ((n : ℂ) * ↑(besselI n x) / 2) = 0 := by
  induction M with
  | zero => simp [sectorWindow]
  | succ M ih =>
    rw [window_step, ih, reflected, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one,
      Int.cast_neg]
    ring

lemma deriv_sum (M : ℕ) (x : ℝ) :
    (↑(deriv (D M) x) : ℂ) = ∑ n ∈ sectorWindow M, (-1 : ℂ)^n * avg n x := by
  have hh : HasDerivAt (D M)
      (∑ n ∈ sectorWindow M, (-1 : ℝ)^n * ((besselI (n-1) x + besselI (n+1) x)/2)) x :=
    HasDerivAt.fun_sum fun n _ => (besselI_deriv n x).const_mul ((-1 : ℝ)^n)
  rw [hh.deriv]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zpow,
    Complex.ofReal_neg, Complex.ofReal_one, avg]

/-- At this phase the mass-phase derivative is an odd sum. We keep it
until after differentiation and only then cancel it by reflection. -/
theorem insertion_pi (M : ℕ) {x : ℝ} (hx : 0 < x) :
    rightInsertion coupling π 1 (M+1) x = -↑(deriv (D M) x / D M x) := by
  have h : wirtinger (partition coupling π (M+1) x) 1 = ↑(deriv (D M) x) * (x : ℂ) := by
    rw [partition_wirtinger one_ne_zero coupling_deriv, strictWindow_succ, phase_pi, deriv_sum]
    norm_num [coupling, mul_add, Finset.sum_add_distrib, odd_moment, Finset.sum_mul, mul_assoc]
  rw [rightInsertion, h, partition_pi, Complex.ofReal_div, mul_comm (x : ℂ), neg_div,
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

/-- Every positive strict cutoff is regular at π. -/
theorem volume_first : IteratedLimit (rightInsertion coupling π 1) atTop atTop (-1) := by
  apply (rightInsertion_limit_iff π one_ne_zero coupling_deriv
    (by norm_num [coupling]) _).mpr
  refine ⟨fun N hN => ?_, by norm_num⟩
  rw [Complex.arg_one, add_zero, show π = 2 * π * (↑(1 : ℤ) : ℝ) / (↑(2 : ℕ) : ℝ) by
    norm_num, ne_eq, strictSum_rat_eq_zero_iff 1 (by decide : 0 < 2) (by decide) hN]
  omega

/-- On any sign-changing interval the actual insertion is unbounded on
both sides, even if every point with zero partition sum is excluded. -/
theorem insertion_unbounded {M : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hp : 0 < D M a) (hn : D M b < 0) (C : ℝ) :
    (∃ x ∈ Ioo a b, partition coupling π (M+1) x 1 ≠ 0 ∧
      (rightInsertion coupling π 1 (M+1) x).re < C) ∧
    (∃ y ∈ Ioo a b, partition coupling π (M+1) y 1 ≠ 0 ∧
      C < (rightInsertion coupling π 1 (M+1) y).re) := by
  have hd (t : ℝ) : HasDerivAt (D M) (deriv (D M) t) t := by
    rw [(D_deriv M t).deriv]
    exact D_deriv M t
  obtain ⟨⟨y, hy, hdy, hly⟩, ⟨x, hx, hdx, hlx⟩⟩ :=
    exists_logDeriv_lt_and_gt_of_sign_change hd hab hp hn (-C)
  constructor
  · refine ⟨x, hx, by rw [partition_pi]; exact Complex.ofReal_ne_zero.mpr hdx, ?_⟩
    rw [insertion_pi M (ha.trans hx.1), Complex.neg_re, Complex.ofReal_re]
    linarith
  · refine ⟨y, hy, by rw [partition_pi]; exact Complex.ofReal_ne_zero.mpr hdy, ?_⟩
    rw [insertion_pi M (ha.trans hy.1), Complex.neg_re, Complex.ofReal_re]
    linarith

/-! ## Values attained when both cutoffs are large

To find a point with −D′/D = c, use the intermediate value theorem on
D′ + c D. The equation cannot hold at a positive zero of D, since its
endpoint contribution is strictly positive in absolute value there.
-/

def testSum (M : ℕ) (c x : ℝ) : ℝ :=
  (c - 1) * D M x + (-1 : ℝ)^M * edge M x

lemma test_cont (M : ℕ) (c : ℝ) : Continuous (testSum M c) := by
  have hb (n : ℤ) : Continuous (besselI n) :=
    continuous_iff_continuousAt.mpr fun t => (besselI_deriv n t).continuousAt
  exact (continuous_const.mul (D_cont M)).add
    (continuous_const.mul ((hb _).add (hb _)))

lemma test_zero {M : ℕ} {c x : ℝ} (hx : 0 < x) (h : testSum M c x = 0) :
    partition coupling π (M+1) x 1 ≠ 0 ∧ rightInsertion coupling π 1 (M+1) x = ↑c := by
  unfold testSum at h
  have hd : D M x ≠ 0 := by
    intro he
    rw [he, mul_zero, zero_add] at h
    exact mul_ne_zero (by positivity) (edge_pos M hx).ne' h
  rw [partition_pi, insertion_pi M hx, ← Complex.ofReal_neg, Complex.ofReal_inj]
  refine ⟨Complex.ofReal_ne_zero.mpr hd, ?_⟩
  rw [(D_deriv M x).deriv, ← neg_div, div_eq_iff hd]
  linarith

lemma D_fixed_x {X : ℝ} (hx : 0 < X) :
    Tendsto (fun M => D M X) atTop (𝓝 (1 / exp X)) := by
  simpa only [G, mul_div_cancel_left₀ _ (exp_pos X).ne'] using
    (large_cutoff hx).div_const (exp X)

lemma test_fixed_x (c : ℝ) {X : ℝ} (hx : 0 < X) :
    Tendsto (fun M => testSum M c X) atTop (𝓝 ((c-1) * (1 / exp X))) := by
  have he := order_tendsto_zero hx.le
  have he' : Tendsto (fun M => (-1 : ℝ)^M * edge M X) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [edge, Function.comp_def] using (he.add (he.comp (tendsto_add_atTop_nat 1))).norm
  simpa only [add_zero, Pi.add_apply, testSum] using ((D_fixed_x hx).const_mul (c-1)).add he'

/-- In the reverse order each fixed positive x gives +1.
The denominator tends to exp(−x), strictly positive for each such x. -/
theorem cutoff_first : IteratedLimit (fun x N => rightInsertion coupling π 1 N x)
    atTop atTop 1 := by
  refine ⟨fun _ => 1, ?_, tendsto_const_nhds⟩
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [← tendsto_add_atTop_iff_nat 1]
  have hne : 1 / exp x ≠ 0 := by positivity
  have h := (test_fixed_x 0 hx).neg.div (D_fixed_x hx) hne
  rw [zero_sub, neg_one_mul, neg_neg, div_self hne] at h
  have hh := (Complex.continuous_ofReal.tendsto _).comp h
  rw [Complex.ofReal_one] at hh
  refine hh.congr' (Eventually.of_forall fun M => ?_)
  simp only [Function.comp_apply, Pi.div_apply, insertion_pi M hx,
    testSum, zero_sub, neg_one_mul, (D_deriv M x).deriv, neg_div, Complex.ofReal_neg]

lemma test_fixed_M (M : ℕ) (c : ℝ) :
    Tendsto (fun x => testSum M c x / besselI 0 x) atTop (𝓝 ((c+1) * (-1 : ℝ)^M)) := by
  have hb (n : ℤ) : Tendsto (fun x => besselI n x / besselI 0 x) atTop (𝓝 1) := by
    simp only [besselI, div_div_div_cancel_right₀ pi_ne_zero]
    exact leading (all_corrections _)
  have h := ((large_argument M).const_mul (c-1)).add
    (((hb M).add (hb (↑(M+1 : ℕ)))).const_mul ((-1 : ℝ)^M))
  rw [show (c-1) * (-1 : ℝ)^M + (-1 : ℝ)^M * (1+1) = (c+1) * (-1 : ℝ)^M by ring] at h
  simpa only [testSum, edge, add_div, mul_div_assoc, Pi.add_apply] using h

/-- Each c other than the two endpoint values is realized exactly, beyond
any prescribed pair of cutoffs, with genuine division. -/
theorem attain {c X : ℝ} (hc : c ≠ 1) (hc' : c ≠ -1) (hX : 0 < X) (K : ℕ) :
    ∃ M ≥ K, ∃ x > X, partition coupling π (M+1) x 1 ≠ 0 ∧
      rightInsertion coupling π 1 (M+1) x = ↑c := by
  have ht := (test_fixed_x c hX).mul_const (c+1)
  have hn : (c-1) * (1 / exp X) * (c+1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hc) (by positivity)) (by intro h; apply hc'; linarith)
  obtain ⟨M, hM, hs⟩ : ∃ M ≥ K, testSum M c X * ((c+1) * (-1 : ℝ)^M) < 0 := by
    rcases lt_or_gt_of_ne hn with h | h
    · obtain ⟨m, hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds h))
      refine ⟨2*(K+m), by omega, ?_⟩
      rw [(even_two_mul _).neg_one_pow, mul_one]
      exact hm _ (by omega)
    · obtain ⟨m, hm⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds h))
      refine ⟨2*(K+m)+1, by omega, ?_⟩
      rw [(show Odd (2*(K+m)+1) from ⟨K+m, rfl⟩).neg_one_pow, mul_neg_one, mul_neg]
      exact neg_neg_of_pos (hm _ (by omega))
  have hy := ((test_fixed_M M c).const_mul (testSum M c X)).eventually (gt_mem_nhds hs)
  obtain ⟨y, hxy, hneg⟩ := ((eventually_gt_atTop X).and hy).exists
  rw [← mul_div_assoc, div_lt_iff₀ (besselI_zero_pos _), zero_mul] at hneg
  have hz : (0 : ℝ) ∈ testSum M c '' Ioo X y := by
    rcases mul_neg_iff.mp hneg with h | h
    · exact intermediate_value_Ioo' hxy.le (test_cont M c).continuousOn ⟨h.2, h.1⟩
    · exact intermediate_value_Ioo hxy.le (test_cont M c).continuousOn h
  obtain ⟨x, hx, he⟩ := hz
  exact ⟨M, hM, x, hx.1, test_zero (hX.trans hx.1) he⟩

/-- All real numbers are joint cluster values of the right insertion.
The strict cutoff N and the volume x can independently exceed arbitrary
thresholds. Every sampled denominator is nonzero. -/
theorem joint_cluster (c : ℝ) {ε : ℝ} (hε : 0 < ε) (K : ℕ) (X : ℝ) :
    ∃ N > K, ∃ x > X, 0 < x ∧ partition coupling π N x 1 ≠ 0 ∧
      ‖rightInsertion coupling π 1 N x - (c : ℂ)‖ < ε := by
  obtain ⟨d, hd, hd', hdist⟩ : ∃ d : ℝ, d ≠ 1 ∧ d ≠ -1 ∧ |d - c| < ε := by
    by_cases h : c = 1
    · exact ⟨1 + ε/2, by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    by_cases h' : c = -1
    · exact ⟨-1 - ε/2, by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    exact ⟨c, h, h', by simpa using hε⟩
  obtain ⟨M, hM, x, hx, hden, hval⟩ := attain hd hd'
    (show (0 : ℝ) < max X 1 from lt_of_lt_of_le zero_lt_one (le_max_right _ _)) K
  refine ⟨M+1, by omega, x, (max_lt_iff.mp hx).1,
    zero_lt_one.trans (max_lt_iff.mp hx).2, hden, ?_⟩
  rwa [hval, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

end

def movingZeros_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Audits.ANOM_001_10.joint_cluster"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 151
    lineEnd := 157
    latexLabel := some "eq:finalcorrelators"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01", "Ai:2022htq#ASSUMP-02"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

end LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
