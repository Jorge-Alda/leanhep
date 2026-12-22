import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_98
import LeanHEP.Topics.StrongCP.Extensions.T001_117

/-!
# Additive error bounds for the fixed-sector quotient

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L2050–2080.
Write a = κΩ₁ > 0, b = κΩ₂ > 0. Divide both truncated sums by exp(2a) I₀(2b) before
estimating their errors. This keeps the leading term of the denominator
equal to one. The numerator may cancel.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
-/
open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions.T001_93

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_119

/-- Addition of the two arguments gives this bound without any cutoff. -/
def shiftCost (x : ℝ) (d m : ℤ) :=
  (1 + 2 * (((|d| + |m| : ℤ) : ℝ) / (2*x))) ^ m.natAbs - 1

theorem shift_bound {x : ℝ} (hx : 0 < x) (d m : ℤ) :
    |besselI (d+m) (2*x) / besselI d (2*x) - 1| ≤ shiftCost x d m := by
  obtain ⟨hl, hu⟩ := besselI_shift_div_bounds d m (by positivity : 0 < 2*x)
  unfold shiftCost
  set u := (1 + 2 * (((|d| + |m| : ℤ) : ℝ) / (2*x))) ^ m.natAbs
  have hp : 0 < u := by unfold u; positivity
  have hm : 2 - u ≤ u⁻¹ := by
    rw [← one_div, le_div_iff₀ hp]
    nlinarith [sq_nonneg (u-1)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {ι : Type*}

lemma combine (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) {c : ℂ} (hc : ‖c‖ = 1)
    (f e : ℤ → ℝ) (hb : ∀ j, |f j - 1| ≤ e j) :
    ‖(∑ r ∈ s, B r * c ^ m r * (f (m r) : ℂ)) - ∑ r ∈ s, B r * c ^ m r‖ ≤
      ∑ r ∈ s, ‖B r‖ * e (m r) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [← mul_sub_one, norm_mul, norm_mul, norm_zpow, hc, one_zpow, mul_one,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem direct_bound (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) {c : ℂ} (hc : ‖c‖ = 1)
    (d : ℤ) {a b : ℝ} (hx : 0 < a+b) :
    ‖localRatio s B m c d a b - ∑ r ∈ s, B r * c ^ m r‖ ≤
      ∑ r ∈ s, ‖B r‖ * shiftCost (a+b) d (m r) := by
  rw [localRatio_eq_neumann]
  exact combine s B m hc (fun j => besselI (d+j) (2*(a+b)) / besselI d (2*(a+b)))
    (shiftCost (a+b) d) (shift_bound hx d)

/-- A positive denominator lower bound controls the absolute quotient error.
No lower bound on the leading numerator is required. -/
lemma ratio_bound {u v e f : ℝ} (hu : 1-e ≤ u) (hu' : u ≤ 1) (hv : 1-f ≤ v)
    (hv' : v ≤ 1) (hf : f < 1) :
    |u / v - 1| ≤ (e+f) / (1-f) := by
  have hp : 0 < 1-f := by linarith
  have hvp : 0 < v := hp.trans_le hv
  rw [div_sub_one hvp.ne', abs_div, abs_of_pos hvp]
  have h : |u-v| ≤ e+f := abs_le.mpr ⟨by linarith, by linarith⟩
  exact div_le_div₀ ((abs_nonneg _).trans h) h hp hv

/-! ### Shifted mass retained by a symmetric cutoff -/

def prob (a : ℝ) (j : ℤ) : ℝ := besselI j (2*a) / Real.exp (2*a)

def tailCost (a : ℝ) (M : ℕ) (m : ℤ) : ℝ := (4*a + 2*(m:ℝ)^2) / ((M:ℝ)+1)^2

lemma prob_pos {a : ℝ} (ha : 0 < a) (j : ℤ) : 0 < prob a j :=
  div_pos (T001_93.besselI_pos_int _ (by positivity)) (Real.exp_pos _)

lemma prob_shift_sum (a : ℝ) (r : ℤ) : HasSum (fun j : ℤ => prob a (j+r)) 1 := by
  have h : HasSum (prob a) 1 := by
    unfold prob
    simpa [Real.exp_ne_zero] using
      (T001_93.hasSum_bessel_genFun a 0).div_const (Real.exp (2*a))
  exact (Equiv.addRight r).hasSum_iff.mpr h

/-- Summing the second-order recurrence over all integers cancels the second differences. -/
lemma prob_second {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℤ => (j:ℝ)^2 * prob a j) (2*a) := by
  have shift := prob_shift_sum a
  have hs := (((shift (-1)).add (shift 1)).mul_left a).add
    ((((shift (-2)).sub ((shift 0).mul_left 2)).add (shift 2)).mul_left (a^2))
  convert hs.congr_fun (g := fun j : ℤ => (j:ℝ)^2 * prob a j) (fun j => ?_) using 1
  · ring
  · have hr : (j:ℝ)^2 * besselI j (2*a) =
        a * (besselI (j-1) (2*a) + besselI (j+1) (2*a)) +
        a^2 * (besselI (j-2) (2*a) - 2*besselI j (2*a) + besselI (j+2) (2*a)) := by
      apply Complex.ofReal_injective
      push_cast
      exact T001_103.second_shift j ha
    simp only [prob, ← sub_eq_add_neg, add_zero]
    linear_combination hr / Real.exp (2*a)

/-- Chebyshev bound with an explicit shift cost. It also covers M smaller than |m|. -/
theorem window_mass {a : ℝ} (ha : 0 < a) (M : ℕ) (m : ℤ) :
    1 - tailCost a M m ≤ ∑ k ∈ sectorWindow M, prob a (k+m) ∧
    (∑ k ∈ sectorWindow M, prob a (k+m)) ≤ 1 := by
  have hp := prob_shift_sum a m
  have h₂ : HasSum (fun k : ℤ => ((k+m:ℤ):ℝ)^2 * prob a (k+m)) (2*a) :=
    (Equiv.addRight m).hasSum_iff.mpr (prob_second ha)
  have ht := ((h₂.mul_left 2).add (hp.mul_left (2*(m:ℝ)^2))).div_const (((M:ℝ)+1)^2)
  have hwin : HasSum (fun k : ℤ => if k ∈ sectorWindow M then prob a (k+m) else 0)
      (∑ k ∈ sectorWindow M, prob a (k+m)) := by
    have hc := hasSum_sum_of_ne_finset_zero (s := sectorWindow M)
      (L := SummationFilter.unconditional ℤ)
      (f := fun k : ℤ => if k ∈ sectorWindow M then prob a (k+m) else 0)
      (fun k h => ite_eq_right h)
    simpa using hc
  refine ⟨?_, (hp.summable.sum_le_tsum _ (fun k _ => (prob_pos ha _).le)).trans_eq hp.tsum_eq⟩
  rw [sub_le_iff_le_add, tailCost, show 4*a + 2*(m:ℝ)^2 = 2*(2*a) + 2*(m:ℝ)^2*1 by ring]
  refine hasSum_le (fun k => ?_) hp (hwin.add ht)
  have h₀ := prob_pos ha (k+m)
  by_cases hk : k ∈ sectorWindow M
  · rw [ite_eq_left hk]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hk, zero_add]
  have hbig : (M:ℤ)+1 ≤ |k| := by
    simp only [sectorWindow, Finset.mem_Icc] at hk
    have := le_abs_self k
    have := neg_le_abs k
    omega
  have hs : ((M:ℝ)+1)^2 ≤ (k:ℝ)^2 := by
    rw [sq_le_sq, abs_of_pos (by positivity : 0 < (M:ℝ)+1)]
    exact_mod_cast hbig
  have hq : ((M:ℝ)+1)^2 ≤ 2*((k+m:ℤ):ℝ)^2 + 2*(m:ℝ)^2 := by
    push_cast
    nlinarith [sq_nonneg ((k:ℝ) + 2*m)]
  rw [le_div_iff₀ (by positivity)]
  linear_combination mul_le_mul_of_nonneg_right hq h₀.le


def flat (a : ℝ) (M : ℕ) (m : ℤ) : ℝ := ∑ k ∈ sectorWindow M, prob a (k+m)

def indexCost (b : ℝ) (M : ℕ) (d : ℤ) : ℝ := (|(d:ℝ)| + M)^2 / b

/-- With keep = true retain the exterior order d−k. With keep = false replace
its Bessel factor by I₀ before dividing by the common normalization. -/
def retained (keep : Bool) (a b : ℝ) (M : ℕ) (d m : ℤ) : ℝ :=
  if keep then ∑ k ∈ sectorWindow M, prob a (k+m) *
    (besselI (d-k) (2*b) / besselI 0 (2*b))
  else flat a M m

def cost (keep : Bool) (a b : ℝ) (M : ℕ) (d m : ℤ) : ℝ :=
  tailCost a M m + if keep then indexCost b M d else 0

/-- In particular, setting m = 0 bounds the normalized denominator. -/
theorem retained_bounds (keep : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (M : ℕ) (d m : ℤ) :
    1 - cost keep a b M d m ≤ retained keep a b M d m ∧
    retained keep a b M d m ≤ 1 := by
  obtain ⟨hl,hu⟩ := window_mass ha M m
  cases keep
  · simpa [retained, cost, flat] using And.intro hl hu
  simp only [retained, cost, ite_true]
  constructor
  · have hc : 0 ≤ indexCost b M d := by unfold indexCost; positivity
    calc
      _ ≤ (∑ k ∈ sectorWindow M, prob a (k+m)) * (1 - indexCost b M d) := by
        nlinarith [mul_le_mul_of_nonneg_right hu hc]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro k hk
        have hkm : |k| ≤ (M : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
        have h := (abs_le.mp (T001_98.numerator_error_uniform d M hkm
          (by positivity : 0 < 2*b))).1
        apply mul_le_mul_of_nonneg_left _ (prob_pos ha _).le
        unfold indexCost
        rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at h
        linarith
  · apply le_trans _ hu
    refine Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (prob_pos ha _).le ?_
    exact sub_nonneg.mp (T001_98.bessel_order_error _ (by positivity : 0 < 2*b)).1

/-- The factor 1/D is distributed across the finite sum over shifts. -/
def approxRatio (keep : Bool) (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ)
    (c : ℂ) (d : ℤ) (a b : ℝ) (M : ℕ) : ℂ :=
  ∑ r ∈ s, B r * c ^ m r *
    ((retained keep a b M d (m r) / retained keep a b M d 0 : ℝ) : ℂ)

def quotientCost (keep : Bool) (a b : ℝ) (M : ℕ) (d m : ℤ) :=
  (cost keep a b M d m + cost keep a b M d 0) / (1 - cost keep a b M d 0)

theorem approx_bound (keep : Bool) (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) {c : ℂ}
    (hc : ‖c‖ = 1) (d : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    (hsmall : cost keep a b M d 0 < 1) :
    ‖approxRatio keep s B m c d a b M - ∑ r ∈ s, B r * c ^ m r‖ ≤
      ∑ r ∈ s, ‖B r‖ * quotientCost keep a b M d (m r) := by
  refine combine s B m hc (fun j => retained keep a b M d j / retained keep a b M d 0)
    (quotientCost keep a b M d) fun j => ?_
  have h := retained_bounds keep ha hb M d
  exact ratio_bound (h j).1 (h j).2 (h 0).1 (h 0).2 hsmall

theorem error_to_exact (keep : Bool) (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) {c : ℂ}
    (hc : ‖c‖ = 1) (d : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    (hsmall : cost keep a b M d 0 < 1) :
    ‖approxRatio keep s B m c d a b M - localRatio s B m c d a b‖ ≤
      (∑ r ∈ s, ‖B r‖ * quotientCost keep a b M d (m r)) +
      ∑ r ∈ s, ‖B r‖ * shiftCost (a+b) d (m r) := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ r ∈ s, B r * c ^ m r) _).trans
    (add_le_add (approx_bound keep s B m hc d ha hb M hsmall) ?_)
  rw [norm_sub_rev]
  exact direct_bound s B m hc d (add_pos ha hb)


/-- For positive a,b the window estimates allow growing a and |d|. Sufficient conditions
are M → ∞, a/(M+1)² → 0 and (|d|+M)²/b → 0. -/
theorem approximations_converge (keep : Bool) (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ)
    (c : ℂ) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hM : Tendsto M atTop atTop)
    (ht : Tendsto (fun n => a n / ((M n:ℝ)+1)^2) atTop (𝓝 0))
    (hi : Tendsto (fun n => indexCost (b n) (M n) (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => approxRatio keep s B m c (d n) (a n) (b n) (M n) -
      localRatio s B m c (d n) (a n) (b n)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => (M n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hm2 : Tendsto (fun n => ((M n:ℝ)+1)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ 1 hm)
  have hc (j : ℤ) : Tendsto (fun n => cost keep (a n) (b n) (M n) (d n) j)
      atTop (𝓝 0) := by
    have hc₁ := (ht.const_mul 4).add (hm2.const_div_atTop (2*(j:ℝ)^2))
    rw [mul_zero, zero_add] at hc₁
    have hc₂ : Tendsto (fun n => tailCost (a n) (M n) j) atTop (𝓝 0) :=
      hc₁.congr fun n => by unfold tailCost; ring
    cases keep
    · simpa [cost] using hc₂
    · simpa [cost] using hc₂.add hi
  have hr (j : ℤ) : Tendsto (fun n => retained keep (a n) (b n) (M n) (d n) j)
      atTop (𝓝 1) := by
    have hlo := (hc j).const_sub 1
    rw [sub_zero] at hlo
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun n => (retained_bounds keep (ha n) (hb n) (M n) (d n) j).1)
      (fun n => (retained_bounds keep (ha n) (hb n) (M n) (d n) j).2)
  have happ : Tendsto (fun n => approxRatio keep s B m c (d n) (a n) (b n) (M n))
      atTop (𝓝 (∑ r ∈ s, B r * c ^ m r)) := by
    refine tendsto_finsetSum _ fun r _ => ?_
    have hw := (hr (m r)).div (hr 0) one_ne_zero
    rw [div_one] at hw
    simpa only [Function.comp_def, Pi.div_apply, Complex.ofReal_one, mul_one] using
      ((Complex.continuous_ofReal.tendsto 1).comp hw).const_mul (B r * c ^ m r)
  have he : ∀ᶠ n in atTop, (M n:ℝ) ≤ (|(d n:ℝ)| + M n)^2 ∧
      |(d n:ℝ)| ≤ (|(d n:ℝ)| + M n)^2 := by
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
    have h := abs_nonneg (d n:ℝ)
    constructor <;> nlinarith [sq_nonneg (|(d n:ℝ)| + M n - 1)]
  have htop : Tendsto (fun n => a n + b n) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hm
    filter_upwards [he, hi.eventually (gt_mem_nhds zero_lt_one)] with n hn hi'
    have h := (div_lt_iff₀ (hb n)).mp (show (|(d n:ℝ)| + M n)^2 / b n < 1 from hi')
    linarith [hn.1, ha n]
  have hd : Tendsto (fun n => |(d n:ℝ)| / (a n + b n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (abs_nonneg _)
      (add_pos (ha n) (hb n)).le) ?_ hi
    filter_upwards [he] with n hn
    exact div_le_div₀ (sq_nonneg _) hn.2 (hb n) (le_add_of_nonneg_left (ha n).le)
  simpa only [sub_self] using happ.sub
    (localRatio_tendsto_C s B m c (d := d) (x1 := a) (x2 := b)
      (fun n => add_pos (ha n) (hb n)) htop hd)

/-! ### Persistent cutoff bias and a cancelling pair of shifts -/

theorem flat_shift_lt {a : ℝ} (ha : 0 < a) (M : ℕ) : flat a M 1 < flat a M 0 := by
  let J := Finset.Icc (-(M : ℤ) + 1) (M : ℤ)
  have he : Finset.Icc (-(M : ℤ) + 1) (M + 1 : ℤ) = insert ((M : ℤ) + 1) J := by
    ext k
    simp only [J, Finset.mem_Icc, Finset.mem_insert]
    omega
  have hf : sectorWindow M = insert (-(M : ℤ)) J := by
    ext k
    simp only [J, sectorWindow, Finset.mem_Icc, Finset.mem_insert]
    omega
  have hs : flat a M 1 = ∑ k ∈ Finset.Icc (-(M : ℤ) + 1) (M + 1 : ℤ), prob a k := by
    simpa only [Finset.Ico_add_one_right_eq_Icc, flat, sectorWindow] using
      Finset.sum_Ico_add' (prob a) (-(M : ℤ)) ((M : ℤ) + 1) 1
  rw [hs, he, flat, hf, Finset.sum_insert (by simp [J]), Finset.sum_insert (by simp [J])]
  simp only [add_zero]
  apply add_lt_add_left
  unfold prob
  rw [SmallVolumeConverse.besselI_neg]
  exact div_lt_div_of_pos_right (by
    simpa using T001_81.besselI_strictAnti_nat (by positivity : 0 < 2*a) (Nat.lt_succ_self M))
    (Real.exp_pos _)

/-- At a = 1, d = 0 and shift 1, the exact ratio minus the flattened ratio has
a positive limit as b grows through integers, for every fixed M. -/
theorem fixed_cutoff_bias (M : ℕ) :
    0 < 1 - flat 1 M 1 / flat 1 M 0 ∧
    Tendsto (fun n : ℕ =>
      besselI 1 (2 * (1 + (n : ℝ))) / besselI 0 (2 * (1 + (n : ℝ))) -
        flat 1 M 1 / flat 1 M 0) atTop (𝓝 (1 - flat 1 M 1 / flat 1 M 0)) := by
  have hp : 0 < flat 1 M 0 :=
    Finset.sum_pos (fun _ _ => div_pos (T001_93.besselI_pos_int _ (by norm_num))
      (Real.exp_pos _)) ⟨0, by simp [sectorWindow]⟩
  refine ⟨sub_pos.mpr ((div_lt_one hp).mpr (flat_shift_lt zero_lt_one M)), ?_⟩
  have h := (T001_93.linear_scaling_iff (X := fun n => 1 + (n : ℝ)) (d := fun _ => 0)
    (fun n => by positivity)).mpr
      ⟨tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop,
       by simp⟩ 1
  simpa only [zero_add] using h.sub_const (flat 1 M 1 / flat 1 M 0)

theorem flat_reflection (a : ℝ) (M : ℕ) (m : ℤ) : flat a M (-m) = flat a M m := by
  have h (k : ℤ) (hk : k ∈ sectorWindow M) : -k ∈ sectorWindow M := by
    simp only [sectorWindow, Finset.mem_Icc] at *
    omega
  refine Finset.sum_bij' (fun k _ => -k) (fun k _ => -k) h h
    (fun k _ => neg_neg k) (fun k _ => neg_neg k) ?_
  intro k _
  rw [show -k + m = -(k + -m) by omega]
  simp only [prob, SmallVolumeConverse.besselI_neg]

/-- For a,b > 0, c = 1, shifts (−1,1) and coefficients (1,−1), the flattened
quotient and leading sum vanish. The exact quotient is d/(a+b). -/
theorem cancelling_shifts {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) (d : ℤ) :
    (flat a M (-1) - flat a M 1) / flat a M 0 = 0 ∧
    T001_93.localRatio (Finset.univ : Finset (Fin 2)) ![1, -1] ![-1, 1] 1 d a b =
      ((d : ℝ) / (a+b) : ℝ) := by
  refine ⟨by rw [flat_reflection, sub_self, zero_div], ?_⟩
  have hp : 0 < 2*(a+b) := by positivity
  have hz := (T001_93.besselI_pos_int d hp).ne'
  have he : besselI (d + -1) (2*(a+b)) / besselI d (2*(a+b)) -
      besselI (d + 1) (2*(a+b)) / besselI d (2*(a+b)) = (d : ℝ) / (a+b) := by
    rw [← sub_div, ← sub_eq_add_neg, T001_93.besselI_recurrence_int d hp]
    field_simp
  rw [T001_93.localRatio_eq_neumann, ← he]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

/-- Summing the recurrence from m+1 to 2m bounds a growing-order weight. -/
theorem high_order_bound {b : ℝ} (hb : 0 < b) (m : ℕ) :
    (m : ℝ)^2 * besselI ((2*m : ℕ) : ℤ) (2*b) ≤ 2*b * besselI 0 (2*b) := by
  let f (j : ℕ) := besselI (j : ℤ) (2*b)
  let g (j : ℕ) := f (m+j) + f (m+j+1)
  have hpos : ∀ j, 0 < f j := fun j => T001_93.besselI_pos_int _ (by positivity)
  have hdec : Antitone f := (T001_81.besselI_strictAnti_nat (by positivity : 0 < 2*b)).antitone
  have hsum : ∑ _j ∈ Finset.range m, (m : ℝ) * f (2*m) ≤
      ∑ j ∈ Finset.range m, b * (g j - g (j+1)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjm := Finset.mem_range.mp hj
    have hstep : b * (g j - g (j+1)) = ((m+j+1 : ℕ) : ℝ) * f (m+j+1) := by
      have hr := T001_93.besselI_recurrence_int ((m+j+1 : ℕ) : ℤ) (by positivity : 0 < 2*b)
      rw [show ((m+j+1 : ℕ) : ℤ) - 1 = ((m+j : ℕ) : ℤ) by omega,
          show ((m+j+1 : ℕ) : ℤ) + 1 = ((m+j+1+1 : ℕ) : ℤ) by omega,
          Int.cast_natCast] at hr
      have he : g j - g (j+1) = f (m+j) - f (m+j+1+1) := by
        simp only [g, ← Nat.add_assoc]
        ring
      rw [he]
      unfold f
      rw [hr]
      field_simp
    rw [hstep]
    exact mul_le_mul (Nat.cast_le.mpr (by omega)) (hdec (by omega)) (hpos _).le (by positivity)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_range_sub'] at hsum
  have hg : g 0 - g m ≤ 2 * f 0 := by
    unfold g
    linarith [hdec (Nat.zero_le (m+0)), hdec (Nat.zero_le (m+0+1)), hpos (m+m), hpos (m+m+1)]
  have he := hsum.trans (mul_le_mul_of_nonneg_left hg hb.le)
  rw [← mul_assoc, ← sq, ← mul_assoc, mul_comm b 2] at he
  simpa only [f, Nat.cast_zero] using he

/-- At the central summand k=0, b/d → ∞ can coexist with a normalized
exterior factor tending to zero. Any fixed cutoff eventually satisfies M ≤ d. -/
theorem growing_index_failure (M : ℕ) :
    let d (n : ℕ) := 2*(n+1)^2
    let b (n : ℕ) := ((n : ℝ)+1)^3
    (∀ᶠ n in atTop, M ≤ d n) ∧
    Tendsto (fun n => b n / (d n : ℝ)) atTop atTop ∧
    Tendsto (fun n => besselI (d n : ℤ) (2 * b n) / besselI 0 (2 * b n)) atTop (𝓝 0) := by
  intro d b
  have hx : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop M] with n hn
    unfold d
    nlinarith
  · refine (hx.atTop_div_const (by norm_num : (0 : ℝ) < 2)).congr fun n => ?_
    unfold d b
    push_cast
    field_simp
  · refine squeeze_zero (fun n => ?_) (fun n => ?_) (hx.const_div_atTop 2)
    · have hp : 0 < 2 * b n := by unfold b; positivity
      exact div_nonneg (T001_93.besselI_pos_int _ hp).le (T001_93.besselI_zero_pos _).le
    · have ht := high_order_bound (by unfold b; positivity : 0 < b n) ((n+1)^2)
      have hd := T001_93.besselI_zero_pos (2*b n)
      have hn : 0 < (n : ℝ)+1 := by positivity
      rw [div_le_div_iff₀ hd hn]
      apply le_of_mul_le_mul_left _ (pow_pos hn 3)
      unfold d
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at ht
      unfold b at ht ⊢
      convert ht using 1 <;> ring


theorem denominator_pos (keep : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (M : ℕ) (d : ℤ) : 0 < retained keep a b M d 0 := by
  have hn : (sectorWindow M).Nonempty := ⟨0, by simp [sectorWindow]⟩
  cases keep
  · exact Finset.sum_pos (fun _ _ => prob_pos ha _) hn
  · exact Finset.sum_pos (fun _ _ => mul_pos (prob_pos ha _) (div_pos
      (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity)))) hn

/-- For a,b > 0, ‖c‖ = 1 and e₀ < 1, dividing the absolute bound by ‖C‖
gives a relative bound when the leading sum C is nonzero. -/
theorem relative_bound (keep : Bool) (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) {c : ℂ}
    (hc : ‖c‖ = 1) (d : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    (hsmall : cost keep a b M d 0 < 1) (hne : ∑ r ∈ s, B r * c ^ m r ≠ 0) :
    ‖approxRatio keep s B m c d a b M / (∑ r ∈ s, B r * c ^ m r) - 1‖ ≤
      (∑ r ∈ s, ‖B r‖ * quotientCost keep a b M d (m r)) / ‖∑ r ∈ s, B r * c ^ m r‖ := by
  rw [div_sub_one hne, norm_div]
  exact div_le_div_of_nonneg_right (approx_bound keep s B m hc d ha hb M hsmall) (norm_nonneg _)

def error_to_exact_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_119.error_to_exact"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2050
    lineEnd := 2079
    latexLabel := some "eq:Ocluster_fixed_sector"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def approximations_converge_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_119.approximations_converge"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def growing_index_failure_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_119.growing_index_failure"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def direct_bound_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_119.direct_bound"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2080
    lineEnd := 2080
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def cancelling_shifts_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_119.cancelling_shifts"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2050
    lineEnd := 2079
    latexLabel := some "eq:Ocluster_fixed_sector"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_119
