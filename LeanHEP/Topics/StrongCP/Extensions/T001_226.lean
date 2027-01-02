/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_147
import LeanHEP.Topics.StrongCP.Extensions.T001_191

/-!
# Fixed-cutoff pendulum trace at large β

Aghaie:2026pkf (arXiv:2601.18248v2), revised_manuscript.tex L830–885,
especially EQ-40 through EQ-43, CLAIM-22 and CLAIM-25.

Take the dilute-gas Bessel weights in L832 as input. For K > 0 put
a = 2 K exp(−S), E = ω/2 − a and fix N : ℕ and θ, S, ω : ℝ.
Write Dₖ = coeff N θ k. Let m = 0 if D₀ ≠ 0 and m = 1 otherwise.
The order-zero coefficient is the Dirichlet kernel. Its zeros are
θ = 2πj/(2N+1) with integer j not divisible by 2N+1.
At those angles D₁ ≠ 0, with its sign given by `coeff_one_at_root`.

`relative_expansion` gives, for fixed parameters as β → +∞,
Z = exp(−Eβ) A β^(−m−1/2) (1 + B/β + O(β⁻²)),
where A = Dₘ / (√(2πa) a^m) and B = Dₘ₊₁ / (a Dₘ).
The real logarithm is eventually defined exactly when Dₘ > 0.
For either sign, −log |Z| / β = E + ((m+1/2) log β − log |A| + o(1)) / β.
The limiting rate does not imply a constant prefactor.

No uniformity in angle or cutoff, interchange of limits, susceptibility or
continuum QCD result is asserted.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_226

noncomputable section

open Real Filter Topology Asymptotics
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)

open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification

/-! ## Angular coefficients and all exceptional real angles -/

/-- Coefficient of order `k` after removing the common Bessel prefactor. -/
def coeff (N : ℕ) (θ : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.cos (θ * (j : ℝ)) * T001_147.a j k

/-- Pairing opposite indices eliminates the imaginary part for any even real weights. -/
theorem cosine_sum_eq_exp (N : ℕ) (θ : ℝ) (w : ℤ → ℝ) (hw : ∀ j, w (-j) = w j) :
    ((∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.cos (θ * (j : ℝ)) * w j : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ)) *
        (w j : ℂ) := by
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let f (j : ℤ) := Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ)) * (w j : ℂ)
  have hm (j : ℤ) (hj : j ∈ s) : -j ∈ s := by
    simp only [s, Finset.mem_Icc] at hj ⊢
    omega
  have he : ∑ j ∈ s, f (-j) = ∑ j ∈ s, f j :=
    Finset.sum_nbij' Neg.neg Neg.neg hm hm (fun j _ => neg_neg j) (fun j _ => neg_neg j)
      (fun _ _ => rfl)
  calc
    _ = ∑ j ∈ s, (f j + f (-j)) / 2 := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [f, Int.cast_neg, hw, Complex.ofReal_mul, Complex.ofReal_cos,
        Complex.ofReal_intCast, Complex.cos]
      ring_nf
    _ = ∑ j ∈ s, f j := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, he]
      ring

theorem coeff_zero_eq_kernel (N : ℕ) (θ : ℝ) :
    (coeff N θ 0 : ℂ) = T001_166.dirichletKernel N θ := by
  simpa only [coeff, T001_147.a_zero, Complex.ofReal_one, mul_one, T001_166.dirichletKernel]
    using cosine_sum_eq_exp N θ (fun _ => 1) (fun _ => rfl)

theorem coeff_zero_eq_window (N : ℕ) (θ : ℝ) :
    (coeff N θ 0 : ℂ) = PhaseFactorizedSectorModel.phaseWindowSum θ N := by
  rw [coeff_zero_eq_kernel, phaseWindowSum_eq_zpow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phaseExp_zpow, mul_right_comm]

theorem sin_mul_coeff_zero (N : ℕ) (θ : ℝ) :
    Real.sin (θ / 2) * coeff N θ 0 = Real.sin (((N : ℝ) + 1 / 2) * θ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, coeff_zero_eq_kernel, T001_166.sin_mul_dirichletKernel]

/-- At every multiple of `2π` all phases equal one. -/
theorem coeff_zero_eq_card (N : ℕ) {θ : ℝ} (h : Real.sin (θ / 2) = 0) :
    coeff N θ 0 = 2 * (N : ℝ) + 1 := by
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
  have he : phaseExp θ = 1 :=
    (phaseExp_eq_one_iff θ).mpr ⟨m, by linear_combination -2 * hm⟩
  apply Complex.ofReal_injective
  rw [coeff_zero_eq_window, phaseWindowSum_of_phaseExp_eq_one N he]
  push_cast
  rfl

theorem coeff_zero_eq_div (N : ℕ) {θ : ℝ} (h : Real.sin (θ / 2) ≠ 0) :
    coeff N θ 0 = Real.sin (((N : ℝ) + 1 / 2) * θ) / Real.sin (θ / 2) := by
  rw [eq_div_iff h, mul_comm, sin_mul_coeff_zero]

theorem coeff_zero_iff (N : ℕ) (θ : ℝ) :
    coeff N θ 0 = 0 ↔
      Real.sin (θ / 2) ≠ 0 ∧ Real.sin (((N : ℝ) + 1 / 2) * θ) = 0 := by
  by_cases hs : Real.sin (θ / 2) = 0
  · have hn : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
    simp [coeff_zero_eq_card N hs, hs, hn]
  · simp [coeff_zero_eq_div N hs, div_eq_zero_iff, hs]

/-- At a zero of the kernel only the quadratic term in `a₁(j) = 1/8 − j²/2` survives. -/
theorem coeff_one_eq_moment {N : ℕ} {θ : ℝ} (h : coeff N θ 0 = 0) :
    (coeff N θ 1 : ℂ) = -(1/2 : ℂ) * moment2 θ N := by
  have hD : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0 := by
    rw [← coeff_zero_eq_window, h, Complex.ofReal_zero]
  have hw (j : ℤ) : T001_147.a (-j) 1 = T001_147.a j 1 := by
    simp only [T001_147.a, Int.cast_neg, neg_sq]
  calc
    _ = _ := cosine_sum_eq_exp N θ (fun j => T001_147.a j 1) hw
    _ = 1/8 * PhaseFactorizedSectorModel.phaseWindowSum θ N - 1/2 * moment2 θ N := by
      rw [phaseWindowSum_eq_zpow, moment2, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [phaseExp_zpow, mul_right_comm Complex.I (j : ℂ), T001_147.a_succ j 0,
        T001_147.a_zero]
      push_cast
      ring
    _ = _ := by rw [hD]; ring

/-- No real angle cancels both of the first two coefficients. -/
theorem coeff_one_ne {N : ℕ} {θ : ℝ} (h : coeff N θ 0 = 0) : coeff N θ 1 ≠ 0 := by
  have hD : PhaseFactorizedSectorModel.phaseWindowSum θ N = 0 := by
    rw [← coeff_zero_eq_window, h, Complex.ofReal_zero]
  apply Complex.ofReal_ne_zero.mp
  rw [coeff_one_eq_moment h]
  exact mul_ne_zero (by norm_num) (moment2_ne_zero_of_phaseWindowSum_eq_zero hD)

/-- Differentiate the sine product twice, as in T001_166.dirichlet_at_root.
At a root the second derivative of the kernel equals twice the order-one coefficient. -/
theorem coeff_one_at_root {N : ℕ} {θ : ℝ} (h : coeff N θ 0 = 0)
    (hs : Real.sin (θ / 2) ≠ 0) :
    coeff N θ 1 = -((N : ℝ) + 1 / 2) * Real.cos (((N : ℝ) + 1 / 2) * θ) *
      Real.cos (θ / 2) / (2 * Real.sin (θ / 2) ^ 2) := by
  let a : ℝ := (N : ℝ) + 1 / 2
  let D' := fun t : ℝ => ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    -Real.sin (t * (j : ℝ)) * (j : ℝ)
  have hd (t : ℝ) : HasDerivAt (fun x => coeff N x 0) (D' t) t := by
    simp only [coeff, T001_147.a_zero, mul_one, D']
    refine HasDerivAt.fun_sum fun j _ => ?_
    simpa using ((hasDerivAt_id' t).mul_const (j : ℝ)).cos
  have hd' : HasDerivAt D' (2 * coeff N θ 1) θ := by
    have hsum : 2 * coeff N θ 1 = ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        -(Real.cos (θ * (j : ℝ)) * (j : ℝ)) * (j : ℝ) := by
      calc
        _ = 2 * coeff N θ 1 - coeff N θ 0 / 4 := by rw [h]; ring
        _ = _ := by
          unfold coeff
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [T001_147.a_succ j 0, T001_147.a_zero, Nat.cast_zero]
          ring
    rw [hsum]
    unfold D'
    refine HasDerivAt.fun_sum fun j _ => ?_
    simpa using (((hasDerivAt_id' θ).mul_const (j : ℝ)).sin.neg.mul_const (j : ℝ))
  have h1 (t : ℝ) : Real.cos (t / 2) * (1 / 2) * coeff N t 0 +
      Real.sin (t / 2) * D' t = Real.cos (a * t) * a := by
    have hL : HasDerivAt (fun x => Real.sin (x / 2) * coeff N x 0) _ t :=
      ((hasDerivAt_id' t).div_const 2).sin.mul (hd t)
    rw [funext (sin_mul_coeff_zero N)] at hL
    simpa only [mul_one] using hL.unique ((hasDerivAt_id' t).const_mul a).sin
  have hbig : Real.sin (a * θ) = 0 := by
    rw [← sin_mul_coeff_zero N θ, h, mul_zero]
  have hL : HasDerivAt (fun x => Real.cos (x / 2) * (1 / 2) * coeff N x 0 +
      Real.sin (x / 2) * D' x) _ θ :=
    ((((hasDerivAt_id' θ).div_const 2).cos.mul_const (1 / 2)).mul (hd θ)).add
      (((hasDerivAt_id' θ).div_const 2).sin.mul hd')
  rw [funext h1] at hL
  have h2 := hL.unique (((hasDerivAt_id' θ).const_mul a).cos.mul_const a)
  have hfirst := h1 θ
  rw [h, hbig] at h2
  rw [h] at hfirst
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs))).2
  unfold a at h2 hfirst
  linear_combination Real.sin (θ / 2) * h2 - Real.cos (θ / 2) * hfirst

/-- Scale out the exponential, the square root and the first `m` inverse powers. -/
def scaled (m : ℕ) (E : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt t * t ^ m * Real.exp (E * t) * Z t

section Consequences

variable {m : ℕ} {E A : ℝ} {Z : ℝ → ℝ}

lemma eventually_ne_zero (h : Tendsto (scaled m E Z) atTop (𝓝 A)) (ha : A ≠ 0) :
    ∀ᶠ t in atTop, Z t ≠ 0 :=
  (h.eventually_ne ha).mono fun _ ht => right_ne_zero_of_mul ht

lemma eventually_neg (h : Tendsto (scaled m E Z) atTop (𝓝 A)) (ha : A < 0) :
    ∀ᶠ t in atTop, Z t < 0 := by
  filter_upwards [eventually_gt_atTop 0, h.eventually_lt_const ha] with t ht hs
  unfold scaled at hs
  exact neg_of_mul_neg_right hs (by positivity)

lemma eventually_pos_iff (h : Tendsto (scaled m E Z) atTop (𝓝 A)) (ha : A ≠ 0) :
    (∀ᶠ t in atTop, 0 < Z t) ↔ 0 < A := by
  constructor
  · intro hp
    by_contra hn
    obtain ⟨_, hpos, hneg⟩ := (hp.and (eventually_neg h (lt_of_le_of_ne (le_of_not_gt hn) ha))).exists
    exact hpos.asymm hneg
  · intro ha'
    filter_upwards [eventually_gt_atTop 0, h.eventually_const_lt ha'] with t ht hs
    unfold scaled at hs
    exact pos_of_mul_pos_right hs (by positivity)

/-- The absolute value allows either eventual sign of the unscaled function. -/
theorem log_remainder (h : Tendsto (scaled m E Z) atTop (𝓝 A)) (ha : A ≠ 0) :
    Tendsto (fun t => -Real.log |Z t| - E * t - ((m : ℝ) + 1 / 2) * Real.log t)
      atTop (𝓝 (-Real.log |A|)) := by
  rw [Real.log_abs A]
  refine (h.log ha).neg.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ne_zero h ha] with t ht hz
  rw [scaled, Real.log_abs, Real.log_mul (by positivity) hz,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (pow_ne_zero _ ht.ne'), Real.log_sqrt ht.le, Real.log_pow]
  ring

theorem log_rate (h : Tendsto (scaled m E Z) atTop (𝓝 A)) (ha : A ≠ 0) :
    Tendsto (fun t => -Real.log |Z t| / t) atTop (𝓝 E) := by
  have hl : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hr := ((log_remainder h ha).div_atTop tendsto_id).add (hl.const_mul ((m : ℝ) + 1 / 2))
  have hs := hr.add_const E
  rw [mul_zero, add_zero, zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  dsimp only [id]
  rw [sub_div, sub_div, mul_div_cancel_right₀ _ ht.ne', mul_div_assoc, sub_add_cancel,
    sub_add_cancel]

/-- Any finite nonzero exponential normalization would force `c = E`, where the
remaining factor `1 / (√t * t ^ m)` instead forces the normalized limit to vanish. -/
theorem no_pure_exponential (h : Tendsto (scaled m E Z) atTop (𝓝 A)) (ha : A ≠ 0)
    {c B : ℝ} (hb : B ≠ 0) :
    ¬ Tendsto (fun t => Real.exp (c * t) * Z t) atTop (𝓝 B) := by
  intro hB
  have hc : Tendsto (fun t => -Real.log |Z t| / t) atTop (𝓝 c) := by
    have hr := ((hB.log hb).div_atTop tendsto_id).const_sub c
    rw [sub_zero] at hr
    refine hr.congr' ?_
    filter_upwards [eventually_gt_atTop 0, eventually_ne_zero h ha] with t ht hz
    dsimp only [id]
    rw [Real.log_abs, Real.log_mul (Real.exp_pos _).ne' hz, Real.log_exp, add_div,
      mul_div_cancel_right₀ _ ht.ne']
    ring
  have heq : c = E := tendsto_nhds_unique hc (log_rate h ha)
  subst c
  have hg : Tendsto (fun t : ℝ => Real.sqrt t * t ^ m) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ Real.tendsto_sqrt_atTop
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ ht)
  apply hb
  refine tendsto_nhds_unique hB ((h.div_atTop hg).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [scaled, mul_assoc (Real.sqrt t * t ^ m), mul_div_cancel_left₀ _ (by positivity)]

end Consequences

/-- Finite cosine sum with the common exponential and Gaussian scale removed. -/
def reduced (N : ℕ) (θ x : ℝ) : ℝ :=
  √(2 * π * x) * exp (-x) *
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), cos (θ * (j : ℝ)) * besselI j x

/-- The order of the first surviving coefficient. -/
def order (N : ℕ) (θ : ℝ) : ℕ := if coeff N θ 0 = 0 then 1 else 0

/-- The fixed, finite window allows summation of the fixed-order Bessel error bounds. -/
theorem reduced_expansion (N : ℕ) (θ : ℝ) (L : ℕ) :
    (fun x => reduced N θ x - ∑ k ∈ Finset.range (L+1), coeff N θ k / x^k)
      =O[atTop] fun x => (x^(L+1))⁻¹ := by
  have h : (fun x => ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), cos (θ * (j : ℝ)) *
      (√(2 * π * x) * exp (-x) * besselI j x -
        ∑ k ∈ Finset.range (L+1), T001_147.a j k / x^k))
      =O[atTop] fun x => (x^(L+1))⁻¹ :=
    IsBigO.fun_sum fun j _ => (T001_147.scaledBessel_expansion j L).const_mul_left _
  refine h.congr_left fun x => ?_
  simp only [reduced, coeff, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.range (L+1))]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- The extra factor of x at a zero costs one additional order of the expansion. -/
theorem reduced_two_terms (N : ℕ) (θ : ℝ) :
    (fun x => x ^ order N θ * reduced N θ x -
      (coeff N θ (order N θ) + coeff N θ (order N θ + 1) / x))
    =O[atTop] fun x => (x^2)⁻¹ := by
  by_cases h : coeff N θ 0 = 0
  · have hh := (isBigO_refl (fun x : ℝ => x) atTop).mul (reduced_expansion N θ 2)
    refine hh.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [show order N θ = 1 by simp [order, h]]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero,
        h, zero_div, pow_one, zero_add]
      field_simp
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp
  · simpa [order, h, Finset.sum_range_succ] using reduced_expansion N θ 1

/-- The parameter multiplying β in the Bessel argument. -/
def rate (K S : ℝ) : ℝ := 2 * K * exp (-S)

theorem rate_pos {K : ℝ} (hK : 0 < K) (S : ℝ) : 0 < rate K S := by
  unfold rate
  positivity

/-- Fixed-cutoff dilute-gas sum of revised_manuscript.tex L830–837. -/
def Z (N : ℕ) (θ K S ω β : ℝ) : ℝ :=
  exp (-ω * β / 2) *
    ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), cos (θ * (j : ℝ)) * besselI j (rate K S * β)

/-- Signed coefficient of the leading power of β after removing the exponential. -/
def leading (N : ℕ) (θ K S : ℝ) : ℝ :=
  coeff N θ (order N θ) / (√(2 * π * rate K S) * rate K S ^ order N θ)

/-- Coefficient of 1/β in the relative expansion. -/
def correction (N : ℕ) (θ K S : ℝ) : ℝ :=
  coeff N θ (order N θ + 1) / (rate K S * coeff N θ (order N θ))

lemma scale_identity (N : ℕ) (θ K S ω β : ℝ) (hK : 0 < K) :
    √(2 * π * rate K S) * rate K S ^ order N θ *
      scaled (order N θ) (ω / 2 - rate K S) (Z N θ K S ω) β =
      (rate K S * β) ^ order N θ * reduced N θ (rate K S * β) := by
  have hd := rate_pos hK S
  unfold scaled Z reduced
  rw [← mul_assoc (2 * π) (rate K S) β, Real.sqrt_mul (by positivity : 0 ≤ 2 * π * rate K S),
    mul_pow]
  rw [show -(rate K S * β) = (ω / 2 - rate K S) * β + -ω * β / 2 by ring, exp_add]
  ring

lemma order_nonzero (N : ℕ) (θ : ℝ) : coeff N θ (order N θ) ≠ 0 := by
  unfold order
  split
  · exact coeff_one_ne ‹_›
  · assumption

theorem leading_ne_zero (N : ℕ) (θ K S : ℝ) (hK : 0 < K) : leading N θ K S ≠ 0 := by
  have hd := rate_pos hK S
  exact div_ne_zero (order_nonzero N θ) (by positivity)

theorem leading_pos_iff (N : ℕ) (θ K S : ℝ) (hK : 0 < K) :
    0 < leading N θ K S ↔ 0 < coeff N θ (order N θ) := by
  have hd := rate_pos hK S
  exact div_pos_iff_of_pos_right (by positivity)

/-- Relative error O(β⁻²) after keeping the first correction, also at a Dirichlet zero. -/
theorem relative_expansion (N : ℕ) (θ K S ω : ℝ) (hK : 0 < K) :
    (fun β => scaled (order N θ) (ω / 2 - rate K S) (Z N θ K S ω) β / leading N θ K S -
      (1 + correction N θ K S / β)) =O[atTop] fun β => (β^2)⁻¹ := by
  have hd := rate_pos hK S
  have hc := order_nonzero N θ
  have ht : Tendsto (fun β => rate K S * β) atTop atTop := tendsto_id.const_mul_atTop hd
  have hb := ((reduced_two_terms N θ).comp_tendsto ht).const_mul_left
    (coeff N θ (order N θ))⁻¹
  have he : (fun β => ((rate K S * β)^2)⁻¹) =O[atTop] fun β => (β^2)⁻¹ := by
    simpa only [mul_pow, mul_inv] using
      (isBigO_refl (fun β : ℝ => (β^2)⁻¹) atTop).const_mul_left ((rate K S)^2)⁻¹
  refine (hb.trans he).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simp only [Function.comp_apply, leading, correction, ← scale_identity N θ K S ω β hK]
  field_simp

/-- The scaled sum tends to the signed prefactor. -/
theorem scaled_limit (N : ℕ) (θ K S ω : ℝ) (hK : 0 < K) :
    Tendsto (scaled (order N θ) (ω / 2 - rate K S) (Z N θ K S ω)) atTop
      (𝓝 (leading N θ K S)) := by
  have hn := leading_ne_zero N θ K S hK
  have hr := (relative_expansion N θ K S ω hK).trans_tendsto
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ (0 : ℕ))))
  have ht : Tendsto (fun β : ℝ => 1 + correction N θ K S / β) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds (x := correction N θ K S) |>.div_atTop tendsto_id)
  simpa only [sub_add_cancel, div_mul_cancel₀ _ hn, zero_add, one_mul] using
    (hr.add ht).mul_const (leading N θ K S)

/-- The real sum is exactly the complex winding sum, with integer orders replaced
by their absolute values as in L832. -/
theorem Z_winding (N : ℕ) (θ K S ω β : ℝ) :
    (Z N θ K S ω β : ℂ) = (exp (-ω * β / 2) : ℂ) *
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (Complex.I * (θ : ℂ) * (j : ℂ)) *
        (besselI j.natAbs (rate K S * β) : ℂ) := by
  simp only [Z, Complex.ofReal_mul, SmallVolumeConverse.besselI_natAbs]
  rw [cosine_sum_eq_exp N θ (fun j => besselI j (rate K S * β))
    (fun j => SmallVolumeConverse.besselI_neg j _)]

/-- Explicit multipliers for the two possible correction terms. -/
theorem first_two_weights (j : ℤ) :
    T001_147.a j 1 = (1 - 4 * (j : ℝ)^2) / 8 ∧
    T001_147.a j 2 = (1 - 4 * (j : ℝ)^2) * (9 - 4 * (j : ℝ)^2) / 128 := by
  rw [T001_147.a_succ j 1, T001_147.a_succ j 0, T001_147.a_zero]
  push_cast
  constructor <;> ring

/-- Reflecting the second half of a period cancels the sine term in each mode. -/
lemma mode_integral (j : ℤ) (θ a x : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, cos ((θ - t) * (j : ℝ)) * exp (a + x * cos t)) =
      (2 * cos (θ * (j : ℝ)) * exp a) * AnalyticInsertion.coeff j x := by
  let f (t : ℝ) := cos ((θ - t) * (j : ℝ)) * exp (a + x * cos t)
  have hc : Continuous f := by unfold f; fun_prop
  have hr : (∫ t in (0 : ℝ)..π, f (2 * π - t)) = ∫ t in π..2 * π, f t := by
    rw [intervalIntegral.integral_comp_sub_left f, sub_zero, show 2 * π - π = π by ring]
  change (∫ t in (0 : ℝ)..2 * π, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2 * π)), ← hr,
    ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    AnalyticInsertion.coeff, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  dsimp only [f, AnalyticInsertion.kernel]
  rw [cos_two_pi_sub, exp_add,
    show (θ - (2 * π - t)) * (j : ℝ) = θ * j + j * t - j * (2 * π) by ring,
    cos_sub_int_mul_two_pi, cos_add, sub_mul, mul_comm t (j : ℝ), cos_sub]
  ring

/-- Full-period integral representation of the finite sum, valid at every cutoff. -/
theorem Z_integral (N : ℕ) (θ K S ω β : ℝ) :
    Z N θ K S ω β = (1 / (2 * π)) * ∫ t in (0 : ℝ)..2 * π,
      coeff N (θ - t) 0 * exp (-ω * β / 2 + rate K S * β * cos t) := by
  simp only [Z, coeff, T001_147.a_zero, mul_one, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum
    (f := fun (j : ℤ) (t : ℝ) =>
      cos ((θ - t) * (j : ℝ)) * exp (-ω * β / 2 + rate K S * β * cos t))
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mode_integral, besselI]
  ring

/-! ## Eventual domain and logarithmic rates -/

/-- The sign test uses the first nonzero coefficient, including on the exceptional locus. -/
theorem real_log_domain (N : ℕ) (θ K S ω : ℝ) (hK : 0 < K) :
    (∀ᶠ β in atTop, 0 < Z N θ K S ω β) ↔ 0 < coeff N θ (order N θ) :=
  (eventually_pos_iff (scaled_limit N θ K S ω hK) (leading_ne_zero N θ K S hK)).trans
    (leading_pos_iff N θ K S hK)

theorem negative_tail (N : ℕ) (θ K S ω : ℝ) (hK : 0 < K)
    (hs : coeff N θ (order N θ) < 0) : ∀ᶠ β in atTop, Z N θ K S ω β < 0 := by
  have hd := rate_pos hK S
  exact eventually_neg (scaled_limit N θ K S ω hK) (div_neg_of_neg_of_pos hs (by positivity))

/-- After multiplying the energy correction by β and removing the logarithm,
the remaining constant is minus the logarithm of the absolute leading coefficient. -/
theorem log_abs_expansion (N : ℕ) (θ K S ω : ℝ) (hK : 0 < K) :
    Tendsto (fun β => -log |Z N θ K S ω β| - (ω / 2 - rate K S) * β -
      ((order N θ : ℝ) + 1 / 2) * log β) atTop (𝓝 (-log |leading N θ K S|)) :=
  log_remainder (scaled_limit N θ K S ω hK) (leading_ne_zero N θ K S hK)

/-- The magnitude is eventually nonzero for every fixed angle and cutoff. -/
theorem log_abs_limit (N : ℕ) (θ K S ω : ℝ) (hK : 0 < K) :
    (∀ᶠ β in atTop, Z N θ K S ω β ≠ 0) ∧
    Tendsto (fun β => -log |Z N θ K S ω β| / β) atTop (𝓝 (ω / 2 - rate K S)) :=
  ⟨eventually_ne_zero (scaled_limit N θ K S ω hK) (leading_ne_zero N θ K S hK),
   log_rate (scaled_limit N θ K S ω hK) (leading_ne_zero N θ K S hK)⟩

/-- State the real logarithm result with its domain, independently of totalized log. -/
theorem real_log_limit (N : ℕ) (θ K S ω : ℝ) (hK : 0 < K)
    (hs : 0 < coeff N θ (order N θ)) :
    (∀ᶠ β in atTop, 0 < Z N θ K S ω β) ∧
    Tendsto (fun β => -log (Z N θ K S ω β) / β) atTop (𝓝 (ω / 2 - rate K S)) ∧
    Tendsto (fun β => -log (Z N θ K S ω β) - (ω / 2 - rate K S) * β -
      ((order N θ : ℝ) + 1 / 2) * log β) atTop (𝓝 (-log (leading N θ K S))) := by
  have hp := (real_log_domain N θ K S ω hK).mpr hs
  have hl := log_abs_expansion N θ K S ω hK
  rw [abs_of_pos ((leading_pos_iff N θ K S hK).mpr hs)] at hl
  refine ⟨hp, (log_abs_limit N θ K S ω hK).2.congr' ?_, hl.congr' ?_⟩
  · filter_upwards [hp] with β hβ using by rw [abs_of_pos hβ]
  · filter_upwards [hp] with β hβ using by rw [abs_of_pos hβ]

/-- No real exponential rate leaves a nonzero constant prefactor. -/
theorem no_constant_prefactor (N : ℕ) (θ K S ω : ℝ) (hK : 0 < K)
    (c B : ℝ) (hB : B ≠ 0) :
    ¬ Tendsto (fun β => exp (c * β) * Z N θ K S ω β) atTop (𝓝 B) :=
  no_pure_exponential (scaled_limit N θ K S ω hK) (leading_ne_zero N θ K S hK) hB

/-- For cutoff one the angle π gives a negative trace on a positive tail. -/
theorem cutoff_one_pi (K S ω : ℝ) (hK : 0 < K) :
    ∀ᶠ β in atTop, Z 1 π K S ω β < 0 := by
  have h : coeff 1 π 0 = -1 := by
    rw [coeff_zero_eq_div 1 (by simp : sin (π / 2) ≠ 0)]
    rw [show ((↑(1 : ℕ) : ℝ) + 1 / 2) * π = π / 2 + π by push_cast; ring]
    simp
  apply negative_tail _ _ _ _ _ hK
  simp [order, h]

/-! ## Source links for the integral, corrected expansion and logarithm -/

def Z_integral_provenance : LeanHEP.ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-40"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_226.Z_integral"
  kind := .extension
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 856
    lineEnd := 862
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-09"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-07"]
  signedBy := { github := "philip-soerensen-physics", model := "GPT-6.3-Astra", reasoningEffort := .ultra }

def relative_expansion_provenance : LeanHEP.ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-42"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_226.relative_expansion"
  kind := .extension
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 869
    lineEnd := 871
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-09", "Aghaie:2026pkf#ASSUMP-10"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-07"]
  signedBy := { github := "philip-soerensen-physics", model := "GPT-6.3-Astra", reasoningEffort := .ultra }

def log_abs_expansion_provenance : LeanHEP.ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-43"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_226.log_abs_expansion"
  kind := .extension
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 873
    lineEnd := 878
    latexLabel := some "eq:logZ/beta a la ACGT"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-09", "Aghaie:2026pkf#ASSUMP-10"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-07"]
  signedBy := { github := "philip-soerensen-physics", model := "GPT-6.3-Astra", reasoningEffort := .ultra }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_226
