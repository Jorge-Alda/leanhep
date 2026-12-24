import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_129

/-!
# Windows in the fixed-sector Bessel quotient

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L2050–2079,
particularly the choice of cutoff at L2069 (EQ-17, LIMIT-04).
The estimates concern a finite family of fixed integer shifts in the Bessel
model. Let a and b be positive, with a+b → ∞ and |d|/(a+b) → 0. For either
choice of exterior weight, all fixed-shift ratios tend to one if and only if
max(a,M) → ∞. For a prescribed family, cancellations can give convergence on
additional sequences. The criterion in `quotient_error_iff` evaluates its
flattened quotient at each finite accumulation point of a with fixed cutoff.

For a complex base c the coefficients use integer powers in ℂ, including
Lean’s totalized inverse at c=0. At fixed cutoff the normalized numerator and denominator for a single
flattened shift can both tend to zero while their ratio tends to one.
Thus a direct comparison of the quotients allows limits beyond the separate
remainder estimates considered in the source.

@arossia94 | gpt-6.2-astra | ultra
-/

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_135

section Window

open T001_119

lemma flat_step_sum (f : ℤ → ℝ) (M : ℕ) :
    (∑ k ∈ sectorWindow M, f k) - (∑ k ∈ sectorWindow M, f (k+1)) =
      f (-(M : ℤ)) - f ((M : ℤ)+1) := by
  let J := Finset.Icc (-(M : ℤ) + 1) (M : ℤ)
  have he : Finset.Icc (-(M : ℤ) + 1) (M + 1 : ℤ) = insert ((M : ℤ)+1) J := by
    ext k
    simp only [J, Finset.mem_Icc, Finset.mem_insert]
    omega
  have hf : sectorWindow M = insert (-(M : ℤ)) J := by
    ext k
    simp only [J, sectorWindow, Finset.mem_Icc, Finset.mem_insert]
    omega
  have hs : (∑ k ∈ sectorWindow M, f (k+1)) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)+1) (M+1 : ℤ), f k := by
    simpa only [Finset.Ico_add_one_right_eq_Icc, sectorWindow] using
      Finset.sum_Ico_add' f (-(M : ℤ)) ((M : ℤ)+1) 1
  rw [hs, he, hf, Finset.sum_insert (by simp [J]), Finset.sum_insert (by simp [J])]
  abel

lemma prob_antitone_nat {a : ℝ} (ha : 0 < a) :
    Antitone (fun k : ℕ => prob a k) := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    ((T001_81.besselI_strictAnti_nat (by positivity : 0 < 2*a)).antitone hij)
    (Real.exp_pos _).le

lemma flat_loss {a : ℝ} (ha : 0 < a) (M r : ℕ) (hr : r ≤ M) :
    0 ≤ flat a M 0 - flat a M (r : ℤ) ∧
    flat a M 0 - flat a M (r : ℤ) ≤ (r : ℝ) * prob a ((M-r : ℕ) : ℤ) := by
  have dec := prob_antitone_nat ha
  have h (j : ℕ) (hj : j ≤ r) : 0 ≤ flat a M 0 - flat a M (j : ℤ) ∧
      flat a M 0 - flat a M (j : ℤ) ≤ (j : ℝ) * prob a ((M-r : ℕ) : ℤ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨hl,hu⟩ := ih (by omega)
      have hstep : flat a M (j : ℤ) - flat a M ((j+1 : ℕ) : ℤ) =
          prob a ((M-j : ℕ) : ℤ) - prob a ((M+j+1 : ℕ) : ℤ) := by
        have h := flat_step_sum (fun k => prob a (k+(j : ℤ))) M
        have hn : -(M : ℤ) + (j : ℤ) = -((M-j : ℕ) : ℤ) := by omega
        rw [hn, show prob a (-((M-j : ℕ) : ℤ)) = prob a ((M-j : ℕ) : ℤ) by
          simp only [prob, SmallVolumeConverse.besselI_neg]] at h
        simpa [flat, add_assoc, add_comm, add_left_comm] using h
      have h1 := dec (show M-j ≤ M+j+1 by omega)
      have h2 := dec (show M-r ≤ M-j by omega)
      have hp := (prob_pos ha ((M+j+1 : ℕ) : ℤ)).le
      simp only [Nat.cast_succ, add_mul, one_mul]
      change prob a ((M+j+1 : ℕ) : ℤ) ≤ prob a ((M-j : ℕ) : ℤ) at h1
      change prob a ((M-j : ℕ) : ℤ) ≤ prob a ((M-r : ℕ) : ℤ) at h2
      simp only [Nat.cast_succ] at hstep h1 hp
      constructor <;> linarith
  exact h r le_rfl

lemma flat_central_lower {a : ℝ} (ha : 0 < a) (M K : ℕ) (hK : K ≤ M) :
    ((K : ℝ) + 1) * prob a (K : ℤ) ≤ flat a M 0 := by
  let s := Finset.Icc (0 : ℤ) (K : ℤ)
  have hc : s.card = K+1 := by simp only [s, Int.card_Icc]; omega
  have hsub : s ⊆ sectorWindow M := by
    intro k hk
    simp only [s, sectorWindow, Finset.mem_Icc] at hk ⊢
    omega
  calc
    _ = ∑ _k ∈ s, prob a (K : ℤ) := by simp [hc]
    _ ≤ ∑ k ∈ s, prob a k := by
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨hk0,hkK⟩ := Finset.mem_Icc.mp hk
      have h := prob_antitone_nat ha (show k.toNat ≤ K by omega)
      simpa only [Int.toNat_of_nonneg hk0] using h
    _ ≤ ∑ k ∈ sectorWindow M, prob a k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (prob_pos ha k).le)
    _ = _ := by simp only [flat, add_zero]

/-- At fixed cutoff, shifting by at most its radius costs a fraction controlled
by the shift and radius alone, for every positive interior scale. -/
theorem flat_ratio_shift_bound {a : ℝ} (ha : 0 < a) (M : ℕ) (m : ℤ) (hm : m.natAbs ≤ M) :
    |flat a M m / flat a M 0 - 1| ≤
      (m.natAbs : ℝ) / ((M : ℝ) + 1 - (m.natAbs : ℝ)) := by
  let r := m.natAbs
  have hflat : flat a M m = flat a M (r : ℤ) := by
    change flat a M m = flat a M (m.natAbs : ℤ)
    rw [Int.natCast_natAbs]
    rcases le_total 0 m with hp | hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn, flat_reflection]
  rw [hflat]
  have hr : r ≤ M := hm
  obtain ⟨hl, hu⟩ := flat_loss ha M r hr
  have hlow := flat_central_lower ha M (M-r) (by omega)
  have hd : 0 < flat a M 0 := by
    exact Finset.sum_pos (fun _ _ => prob_pos ha _) ⟨0, by simp [sectorWindow]⟩
  have hK : 0 < (M : ℝ) + 1 - (r : ℝ) := by
    have hc : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hr
    linarith
  have hcast : ((M-r : ℕ) : ℝ) + 1 = (M : ℝ) + 1 - r := by
    rw [Nat.cast_sub hr]; ring
  rw [hcast] at hlow
  change |_ / _ - 1| ≤ (r : ℝ) / ((M : ℝ) + 1 - r)
  have hle : flat a M (r : ℤ) / flat a M 0 ≤ 1 :=
    (div_le_one hd).mpr (by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  have he : -(flat a M (r : ℤ) / flat a M 0 - 1) =
      (flat a M 0 - flat a M (r : ℤ)) / flat a M 0 := by field_simp; ring
  rw [he, div_le_div_iff₀ hd hK]
  calc
    _ ≤ ((r : ℝ) * prob a ((M-r : ℕ) : ℤ)) * ((M : ℝ) + 1 - r) :=
      mul_le_mul_of_nonneg_right hu hK.le
    _ = (r : ℝ) * (((M : ℝ) + 1 - r) * prob a ((M-r : ℕ) : ℤ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)

/-- For arbitrary positive interior scales and M tending to infinity, the
flattened quotient tends to one for each fixed integer shift. -/
theorem flat_ratio_growing_window {a : ℕ → ℝ} {M : ℕ → ℕ}
    (ha : ∀ n, 0 < a n) (hM : Tendsto M atTop atTop) (m : ℤ) :
    Tendsto (fun n => flat (a n) (M n) m / flat (a n) (M n) 0) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => (M n : ℝ) + 1 - (m.natAbs : ℝ)) atTop atTop := by
    simpa only [Function.comp_apply, sub_eq_add_neg, add_assoc] using
      tendsto_atTop_add_const_right atTop (1 - (m.natAbs : ℝ))
        (tendsto_natCast_atTop_atTop.comp hM : Tendsto (fun n => (M n : ℝ)) atTop atTop)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (ht.const_div_atTop (m.natAbs : ℝ))
  filter_upwards [hM.eventually_ge_atTop m.natAbs] with n hn
  simpa only [Real.norm_eq_abs] using flat_ratio_shift_bound (ha n) (M n) m hn

/-- For positive a tending to infinity, the normalized mass at each fixed
integer order tends to zero. -/
theorem prob_fixed_mode_zero {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ht : Tendsto a atTop atTop) (j : ℤ) :
    Tendsto (fun n => prob (a n) j) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hpos : 0 < (K : ℝ) + 1 := by positivity
  have hsmall : 2 / ((K : ℝ) + 1) < ε := by
    apply (div_lt_iff₀ hpos).mpr
    nlinarith [(div_lt_iff₀ hε).mp hK]
  have hr := (T001_93.linear_scaling_iff (d := fun _ => (K : ℤ)) ha).mpr
    ⟨ht, ht.const_div_atTop _⟩ (j-(K : ℤ))
  have hratio : Tendsto (fun n => prob (a n) j / prob (a n) (K : ℤ)) atTop (𝓝 1) := by
    simpa only [prob, div_div_div_cancel_right₀ (Real.exp_ne_zero _),
      show (K : ℤ) + (j-(K : ℤ)) = j by omega] using hr
  filter_upwards [hratio.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with n hn
  have hk := (flat_central_lower (ha n) K K le_rfl).trans (window_mass (ha n) K 0).2
  have hk' : prob (a n) (K : ℤ) ≤ 1 / ((K : ℝ)+1) := by
    apply (le_div_iff₀ hpos).mpr
    simpa only [mul_comm] using hk
  rw [Real.dist_eq, sub_zero, abs_of_pos (prob_pos (ha n) j)]
  calc
    _ < 2 * prob (a n) (K : ℤ) := (div_lt_iff₀ (prob_pos (ha n) _)).mp hn
    _ ≤ 2 * (1 / ((K : ℝ)+1)) := mul_le_mul_of_nonneg_left hk' (by norm_num)
    _ = 2 / ((K : ℝ)+1) := by ring
    _ < ε := hsmall

/-- If a is positive and tends to infinity, the normalized mass of a window
of fixed radius and fixed integer shift tends to zero. -/
theorem flat_fixed_window_zero {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ht : Tendsto a atTop atTop) (M : ℕ) (m : ℤ) :
    Tendsto (fun n => flat (a n) M m) atTop (𝓝 0) := by
  simpa only [flat, Finset.sum_const_zero] using
    tendsto_finsetSum (sectorWindow M) (fun k _ => prob_fixed_mode_zero ha ht (k+m))

end Window

section Moment

open T001_93 T001_119

/-- Shifted convolution coefficients divided by the unshifted full convolution. -/
def weight (a b : ℝ) (d m k : ℤ) : ℝ :=
  besselI (k+m) (2*a) * besselI (d-k) (2*b) / besselI d (2*(a+b))

def mass (a b : ℝ) (d m : ℤ) : ℝ :=
  besselI (d+m) (2*(a+b)) / besselI d (2*(a+b))

def moment (a b : ℝ) (d m : ℤ) : ℝ :=
  a * (mass a b d (m-1) + mass a b d (m+1)) +
  a^2 * (mass a b d (m-2) - 2*mass a b d m + mass a b d (m+2))

lemma weight_hasSum (a b : ℝ) (d m : ℤ) :
    HasSum (weight a b d m) (mass a b d m) := by
  have h : HasSum (fun k : ℤ => besselI (k+m) (2*a) * besselI (d-k) (2*b))
      (besselI (d+m) (2*(a+b))) := by
    apply Complex.hasSum_ofReal.mp
    simpa only [Complex.ofReal_mul, T001_103.kernel] using T001_103.shift_sum a b d m
  exact h.div_const _

/-- The moment uses the translated interior order k+m. -/
lemma weighted_sq_hasSum {a : ℝ} (ha : 0 < a) (b : ℝ) (d m : ℤ) :
    HasSum (fun k : ℤ => ((k+m : ℤ) : ℝ)^2 * weight a b d m k) (moment a b d m) := by
  let I := fun j : ℤ => besselI j (2*(a+b))
  have hs : HasSum (fun j : ℤ => (j : ℝ)^2 * besselI j (2*a) * besselI (d+m-j) (2*b))
      (a * (I (d+m-1) + I (d+m+1)) + a^2 * (I (d+m-2) - 2*I (d+m) + I (d+m+2))) := by
    apply Complex.hasSum_ofReal.mp
    simpa only [I, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_intCast, Complex.ofReal_ofNat, T001_103.kernel, T001_103.splitNumerator] using
      T001_103.split_second (d+m) ha b
  have h := ((Equiv.addRight m).hasSum_iff.mpr hs).div_const (I d)
  convert h.congr_fun (g := fun k : ℤ => ((k+m : ℤ) : ℝ)^2 * weight a b d m k) (fun k => ?_) using 1
  · simp only [moment, mass, I, sub_eq_add_neg, add_assoc]
    ring
  · simp only [Function.comp_apply, show Equiv.addRight m k = k + m from rfl, weight, I,
      show d+m-(k+m) = d-k by omega]
    ring

lemma weight_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d m k : ℤ) :
    0 ≤ weight a b d m k :=
  div_nonneg (mul_nonneg (besselI_pos_int _ (by positivity)).le
    (besselI_pos_int _ (by positivity)).le) (besselI_pos_int _ (by positivity)).le

/-- For a,b > 0 the omitted weight lies between zero and
(2·moment + 2m²·mass)/(M+1)². The moment weights the translated order k+m. -/
lemma weight_window {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) (d m : ℤ) :
    mass a b d m - (2*moment a b d m + 2*(m:ℝ)^2*mass a b d m) / ((M:ℝ)+1)^2 ≤
      ∑ k ∈ sectorWindow M, weight a b d m k ∧
    (∑ k ∈ sectorWindow M, weight a b d m k) ≤ mass a b d m := by
  have hp := weight_hasSum a b d m
  have h₂ := weighted_sq_hasSum ha b d m
  have ht := ((h₂.mul_left 2).add (hp.mul_left (2*(m:ℝ)^2))).div_const (((M:ℝ)+1)^2)
  have hwin : HasSum (fun k : ℤ => if k ∈ sectorWindow M then weight a b d m k else 0)
      (∑ k ∈ sectorWindow M, weight a b d m k) := by
    simpa using hasSum_sum_of_ne_finset_zero (s := sectorWindow M)
      (L := SummationFilter.unconditional ℤ)
      (f := fun k : ℤ => if k ∈ sectorWindow M then weight a b d m k else 0)
      (fun k h => ite_eq_right h)
  refine ⟨?_, (hp.summable.sum_le_tsum _ (fun k _ => weight_nonneg ha hb d m k)).trans_eq hp.tsum_eq⟩
  rw [sub_le_iff_le_add]
  refine hasSum_le (fun k => ?_) hp (hwin.add ht)
  have hw := weight_nonneg ha hb d m k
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
  linear_combination mul_le_mul_of_nonneg_right hq hw

variable {a b : ℕ → ℝ} {d : ℕ → ℤ}

lemma mass_tendsto (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0)) (m : ℤ) :
    Tendsto (fun n => mass (a n) (b n) (d n) m) atTop (𝓝 1) :=
  (linear_scaling_iff (d := d) (fun n => add_pos (ha n) (hb n))).mpr ⟨ht,hd⟩ m

/-- For a,b > 0, a+b → ∞ and |d|/(a+b) → 0, the shifted second moment
eventually lies in [0,4(1+a)²] for each fixed integer m. -/
lemma moment_eventually_le (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0)) (m : ℤ) :
    ∀ᶠ n in atTop, 0 ≤ moment (a n) (b n) (d n) m ∧
      moment (a n) (b n) (d n) m ≤ 4*(1+a n)^2 := by
  have hr (j : ℤ) := (mass_tendsto ha hb ht hd j).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))
  filter_upwards [hr (m-1), hr (m+1), hr (m-2), hr (m+2)] with n hm hp hm' hp'
  have hc : 0 ≤ mass (a n) (b n) (d n) m := by
    rw [← (weight_hasSum _ _ _ _).tsum_eq]
    exact tsum_nonneg (weight_nonneg (ha n) (hb n) _ _)
  constructor
  · rw [← (weighted_sq_hasSum (ha n) _ _ _).tsum_eq]
    exact tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (weight_nonneg (ha n) (hb n) _ _ k)
  · have hs : mass (a n) (b n) (d n) (m-1) + mass (a n) (b n) (d n) (m+1) ≤ 4 :=
      by change _ < 2 at hm hp; linarith
    have hs' : mass (a n) (b n) (d n) (m-2) - 2*mass (a n) (b n) (d n) m +
        mass (a n) (b n) (d n) (m+2) ≤ 4 := by change _ < 2 at hm' hp'; linarith
    unfold moment
    nlinarith [mul_le_mul_of_nonneg_left hs (ha n).le, mul_le_mul_of_nonneg_left hs' (sq_nonneg (a n)), ha n]

/-- Suppose a,b > 0, a+b → ∞ and |d|/(a+b) → 0. For a fixed integer shift
and a positive comparison scale u → ∞ with a/u eventually bounded above,
the shifted second moment divided by u² tends to zero. -/
lemma moment_div_scale {u : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0))
    (hu : ∀ n, 0 < u n) (hu' : Tendsto u atTop atTop) {C : ℝ}
    (hC : ∀ᶠ n in atTop, a n / u n ≤ C) (m : ℤ) :
    Tendsto (fun n => moment (a n) (b n) (d n) m / (u n)^2) atTop (𝓝 0) := by
  have hr := mass_tendsto ha hb ht hd
  have hnon : ∀ᶠ n in atTop, 0 ≤ a n / u n :=
    .of_forall fun n => (div_pos (ha n) (hu n)).le
  have h₁ := tendsto_bdd_div_atTop_nhds_zero hnon hC hu'
  have hsum := h₁.mul ((hr (m-1)).add (hr (m+1)))
  have hdiff := ((hr (m-2)).sub ((hr m).const_mul 2)).add (hr (m+2))
  norm_num at hdiff
  have hsq : ∀ᶠ n in atTop, (a n / u n)^2 ≤ C^2 := by
    filter_upwards [hnon, hC] with n hn hc
    exact pow_le_pow_left₀ hn hc 2
  have h₂ := bdd_le_mul_tendsto_zero (Eventually.of_forall fun n => sq_nonneg (a n / u n)) hsq hdiff
  have h := hsum.add h₂
  rw [zero_mul, zero_add] at h
  apply h.congr
  intro n
  simp only [moment]
  field_simp [(hu n).ne']

lemma moment_div_interior (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0))
    (ha' : Tendsto a atTop atTop) (m : ℤ) :
    Tendsto (fun n => moment (a n) (b n) (d n) m / (a n)^2) atTop (𝓝 0) :=
  moment_div_scale ha hb ht hd ha ha' (C := 1)
    (.of_forall fun n => (div_self (ha n).ne').le) m

lemma weight_window_tendsto {M : ℕ → ℕ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0))
    (hM : Tendsto M atTop atTop) {C : ℝ} (hC : ∀ᶠ n in atTop, a n / ((M n:ℝ)+1) ≤ C)
    (m : ℤ) : Tendsto (fun n => ∑ k ∈ sectorWindow (M n), weight (a n) (b n) (d n) m k)
      atTop (𝓝 1) := by
  let u := fun n => (M n:ℝ)+1
  have hu : Tendsto u atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hM)
  have hr := mass_tendsto ha hb ht hd m
  have hq := moment_div_scale ha hb ht hd (fun n => by dsimp [u]; positivity) hu hC m
  have hi := ((hu.const_div_atTop (1:ℝ)).pow 2).mul hr
  have he := (hq.const_mul 2).add (hi.const_mul (2*(m:ℝ)^2))
  norm_num at he
  have hl := hr.sub he
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr (fun n => ?_) (fun n => (weight_window (ha n) (hb n) (M n) (d n) m).2)
  apply le_trans _ (weight_window (ha n) (hb n) (M n) (d n) m).1
  apply le_of_eq
  dsimp [u]
  field_simp

/-- For positive a,b with a+b → ∞ and |d|/(a+b) → 0, the retained quotient
tends to one for each fixed shift if M → ∞ and a/(M+1) is eventually bounded above. -/
theorem retained_wide_tendsto {M : ℕ → ℕ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0))
    (hM : Tendsto M atTop atTop) {C : ℝ} (hC : ∀ᶠ n in atTop, a n / ((M n:ℝ)+1) ≤ C)
    (m : ℤ) : Tendsto (fun n => retained true (a n) (b n) (M n) (d n) m /
      retained true (a n) (b n) (M n) (d n) 0) atTop (𝓝 1) := by
  have hw := weight_window_tendsto ha hb ht hd hM hC
  have h := (hw m).div (hw 0) one_ne_zero
  rw [div_one] at h
  apply h.congr
  intro n
  let F := besselI (d n) (2*(a n+b n)) / (Real.exp (2*a n)*besselI 0 (2*b n))
  have htotal := besselI_pos_int (d n) (show 0 < 2*(a n+b n) by have := ha n; have := hb n; positivity)
  have hb₀ := besselI_pos_int 0 (show 0 < 2*b n by have := hb n; positivity)
  have hf : 0 < F := div_pos htotal (mul_pos (Real.exp_pos _) hb₀)
  have eqn (j : ℤ) : retained true (a n) (b n) (M n) (d n) j =
      (∑ k ∈ sectorWindow (M n), weight (a n) (b n) (d n) j k) * F := by
    simp only [retained, ite_true, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [weight, prob, F]
    field_simp [htotal.ne', hb₀.ne']
  rw [eqn m, eqn 0, mul_div_mul_right _ _ hf.ne']
  rfl

end Moment

section Finite

open T001_119

/-- At zero interior scale only the summand with k = -m can contribute. -/
theorem flat_zero_scale (M : ℕ) (m : ℤ) :
    flat 0 M m = if m.natAbs ≤ M then 1 else 0 := by
  have hm : -m ∈ sectorWindow M ↔ m.natAbs ≤ M := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
    simp only [sectorWindow, Finset.mem_Icc]
    omega
  simp [flat, prob, GenFun.besselI_at_zero, add_eq_zero_iff_eq_neg, hm]

lemma flat_nonneg_scale_den {A : ℝ} (hA : 0 ≤ A) (M : ℕ) :
    0 < flat A M 0 := by
  rcases hA.eq_or_lt with h | h
  · subst A
    simp [flat_zero_scale]
  · exact (prob_pos h 0).trans_le (T001_129.flat_lower h M)

lemma flat_tendsto_scale {a : ℕ → ℝ} {A : ℝ}
    (h : Tendsto a atTop (𝓝 A)) (M : ℕ) (m : ℤ) :
    Tendsto (fun n => flat (a n) M m) atTop (𝓝 (flat A M m)) := by
  have h₂ : Tendsto (fun n => 2 * a n) atTop (𝓝 (2 * A)) := h.const_mul 2
  unfold flat prob
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (((T001_81.besselI_continuous (k + m)).tendsto _).comp h₂).div
    (Real.continuous_exp.continuousAt.tendsto.comp h₂) (Real.exp_ne_zero _)

/-- As the interior scale approaches a finite nonnegative value, each fixed-window
shift quotient approaches its value at that scale. -/
theorem flat_ratio_finite_scale {a : ℕ → ℝ} {A : ℝ}
    (h : Tendsto a atTop (𝓝 A)) (hA : 0 ≤ A) (M : ℕ) (m : ℤ) :
    Tendsto (fun n => flat (a n) M m / flat (a n) M 0) atTop
      (𝓝 (flat A M m / flat A M 0)) :=
  (flat_tendsto_scale h M m).div (flat_tendsto_scale h M 0)
    (flat_nonneg_scale_den hA M).ne'

/-- The zero-scale fixed-window limit equals the membership indicator of the shift. -/
theorem flat_ratio_zero_scale {a : ℕ → ℝ}
    (h : Tendsto a atTop (𝓝 0)) (M : ℕ) (m : ℤ) :
    Tendsto (fun n => flat (a n) M m / flat (a n) M 0) atTop
      (𝓝 (if m.natAbs ≤ M then 1 else 0)) := by
  simpa [flat_zero_scale] using flat_ratio_finite_scale h le_rfl M m

/-- For nonnegative a, if (a,M) visits some bounded rectangle infinitely
often, a subsequence has constant cutoff and a finite nonnegative limit of a. -/
lemma finite_cluster_of_not_escape {a : ℕ → ℝ} {M : ℕ → ℕ} (ha : ∀ n, 0 ≤ a n)
    (hn : ¬ ∀ K : ℕ, ∀ᶠ n in atTop, K < M n ∨ (K : ℝ) < a n) :
    ∃ (L : ℕ) (A : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ n, M (φ n) = L) ∧
      Tendsto (a ∘ φ) atTop (𝓝 A) ∧ 0 ≤ A := by
  obtain ⟨K, hK⟩ := not_forall.mp hn
  have hf : ∃ᶠ n in atTop, (a n, M n) ∈ (Set.Icc (0 : ℝ) K) ×ˢ (Set.Iic K) := by
    apply (show ∃ᶠ n in atTop, ¬ (K < M n ∨ (K : ℝ) < a n) from not_eventually.mp hK).mono
    intro n h
    exact ⟨⟨ha n, le_of_not_gt fun h' => h (.inr h')⟩, le_of_not_gt fun h' => h (.inl h')⟩
  obtain ⟨⟨A, L⟩, hAL, φ, hφ, hprod⟩ :=
    (isCompact_Icc.prod (Set.finite_Iic K).isCompact).tendsto_subseq' hf
  have hA : Tendsto (a ∘ φ) atTop (𝓝 A) := hprod.fst_nhds
  have hL : ∀ᶠ n in atTop, M (φ n) = L := by
    have hl : Tendsto (fun n => M (φ n)) atTop (𝓝 L) := hprod.snd_nhds
    simpa [nhds_discrete, tendsto_pure] using hl
  obtain ⟨ψ, hψ, hψL⟩ := extraction_of_eventually_atTop hL
  exact ⟨L, A, φ ∘ ψ, hφ.comp hψ, hψL, hA.comp hψ.tendsto_atTop, hAL.1.1⟩

/-- Let a ≥ 0. Suppose the observable tends to y along subsequences with
max(a,M) → ∞ and tends to F(A,L) along subsequences with M = L and a → A finite.
It tends to y exactly when F(A,L) = y at every such finite pair. -/
theorem window_cluster_iff {E : Type*} [MetricSpace E] {u : ℕ → E}
    {F : ℝ → ℕ → E} {y : E} {a : ℕ → ℝ} {M : ℕ → ℕ} (ha : ∀ n, 0 ≤ a n)
    (hinfty : ∀ φ : ℕ → ℕ, StrictMono φ →
      (∀ K : ℕ, ∀ᶠ n in atTop, K < M (φ n) ∨ (K : ℝ) < a (φ n)) →
      Tendsto (u ∘ φ) atTop (𝓝 y))
    (hfinite : ∀ (L : ℕ) (A : ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ n, M (φ n) = L) →
      Tendsto (a ∘ φ) atTop (𝓝 A) → Tendsto (u ∘ φ) atTop (𝓝 (F A L))) :
    Tendsto u atTop (𝓝 y) ↔
      ∀ (L : ℕ) (A : ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ n, M (φ n) = L) →
        Tendsto (a ∘ φ) atTop (𝓝 A) → F A L = y := by
  constructor
  · intro h L A φ hφ hL hA
    exact tendsto_nhds_unique (hfinite L A φ hφ hL hA) (h.comp hφ.tendsto_atTop)
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    by_contra hn
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop
      (show ∃ᶠ n in atTop, ¬ dist (u n) y < ε from not_eventually.mp hn)
    by_cases hesc : ∀ K : ℕ, ∀ᶠ n in atTop, K < M (φ n) ∨ (K : ℝ) < a (φ n)
    · obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hinfty φ hφ hesc) ε hε).exists
      exact hbad n hn
    · obtain ⟨L, A, ψ, hψ, hL, hA, _⟩ := finite_cluster_of_not_escape
        (M := M ∘ φ) (a := a ∘ φ) (fun n => ha (φ n)) hesc
      have hlim := hfinite L A (φ ∘ ψ) (hφ.comp hψ) hL hA
      rw [h L A (φ ∘ ψ) (hφ.comp hψ) hL hA] at hlim
      obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
      exact hbad (ψ n) hn
/-- For positive a, convergence of every fixed flattened shift quotient to
one implies that max(a,M) tends to infinity. -/
theorem flat_escape_necessary {a : ℕ → ℝ} {M : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    (hall : ∀ m : ℤ, Tendsto (fun n => flat (a n) (M n) m / flat (a n) (M n) 0)
      atTop (𝓝 1)) (K : ℕ) :
    ∀ᶠ n in atTop, K < M n ∨ (K : ℝ) < a n := by
  by_contra hn
  obtain ⟨L, A, φ, hφ, hL, hA, hge⟩ := finite_cluster_of_not_escape
    (fun n => (ha n).le) (fun h => hn (h K))
  have hone (m : ℤ) : flat A L m / flat A L 0 = 1 := by
    apply tendsto_nhds_unique (flat_ratio_finite_scale hA hge L m)
    exact ((hall m).comp hφ.tendsto_atTop).congr fun n => by simp [hL]
  rcases hge.eq_or_lt with h | h
  · subst A
    have hx := hone ((L + 1 : ℕ) : ℤ)
    rw [flat_zero_scale, flat_zero_scale] at hx
    simp only [Int.natAbs_natCast, Int.natAbs_zero, Nat.zero_le, ite_true, div_one,
      Nat.not_succ_le_self, ite_false] at hx
    exact zero_ne_one hx
  · exact ((div_lt_one (flat_nonneg_scale_den h.le L)).mpr (flat_shift_lt h L)).ne (hone 1)

/-- For a fixed cutoff and a → A ≥ 0, the flattened quotient of a finite
family tends to its value at A, with all shifts and complex coefficients fixed. -/
theorem flat_family_finite_scale {ι : Type*} (s : Finset ι) (B : ι → ℂ)
    (m : ι → ℤ) (c : ℂ) {a b : ℕ → ℝ} {d : ℕ → ℤ} {A : ℝ}
    (h : Tendsto a atTop (𝓝 A)) (hA : 0 ≤ A) (M : ℕ) :
    Tendsto (fun n => approxRatio false s B m c (d n) (a n) (b n) M) atTop
      (𝓝 (approxRatio false s B m c 0 A 1 M)) := by
  refine tendsto_finsetSum _ fun r _ => ?_
  exact ((Complex.continuous_ofReal.tendsto _).comp
    (flat_ratio_finite_scale h hA M (m r))).const_mul (B r * c ^ m r)

end Finite

section Narrow

open T001_119 T001_129 T001_93

/-- On a symmetric window with a,b > 0, each prescription bounds the
absolute deviation of the shifted quotient from one by (1+(M+|m|)/a)^|m|−1. -/
theorem retained_window_bound (keep : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (M : ℕ) (d m : ℤ) :
    |retained keep a b M d m / retained keep a b M d 0 - 1| ≤
      (1 + ((M : ℝ) + |(m : ℝ)|) / a)^m.natAbs - 1 := by
  let W (k : ℤ) := if keep then besselI (d-k) (2*b) / besselI 0 (2*b) else 1
  let E := (1 + ((M : ℝ) + |(m : ℝ)|) / a)^m.natAbs - 1
  have hw (k : ℤ) : 0 ≤ W k := by
    dsimp [W]
    split
    · exact (div_pos (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity))).le
    · exact zero_le_one
  have hs (j : ℤ) : retained keep a b M d j =
      ∑ k ∈ sectorWindow M, prob a (k+j) * W k := by
    cases keep <;> simp [W, retained, flat]
  have hk (k : ℤ) (hk : k ∈ sectorWindow M) :
      |prob a (k+m) / prob a k - 1| ≤ E := by
    have hab : |k| ≤ (M : ℤ) := by
      simpa only [sectorWindow, Finset.mem_Icc, abs_le] using hk
    have hr := shift_bound ha k m
    rw [show prob a (k+m) / prob a k = besselI (k+m) (2*a) / besselI k (2*a) from
      div_div_div_cancel_right₀ (Real.exp_pos _).ne' _ _]
    apply hr.trans
    unfold E shiftCost
    apply sub_le_sub_right
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    have hrk : |(k : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hab
    rw [show (2 : ℝ) * ((|(k : ℝ)| + |(m : ℝ)|) / (2*a)) =
      (|(k : ℝ)| + |(m : ℝ)|) / a by ring]
    gcongr
  have hden := denominator_pos keep ha hb M d
  change |_ - 1| ≤ E
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hden, hs, hs, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hkm
    rw [add_zero, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw k)
    apply (le_div_iff₀ (prob_pos ha k)).mp
    linarith [(abs_le.mp (hk k hkm)).1]
  · rw [sub_le_iff_le_add, div_le_iff₀ hden, hs, hs, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hkm
    rw [add_zero, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hw k)
    apply (div_le_iff₀ (prob_pos ha k)).mp
    linarith [(abs_le.mp (hk k hkm)).2]

/-- For a,b > 0 and a/(M+1) → ∞, either quotient tends to one at each
fixed shift, with arbitrary variation of the exterior index. -/
theorem retained_narrow_tendsto (keep : Bool) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hn : Tendsto (fun n => a n / ((M n : ℝ)+1)) atTop atTop) (m : ℤ) :
    Tendsto (fun n => retained keep (a n) (b n) (M n) (d n) m /
      retained keep (a n) (b n) (M n) (d n) 0) atTop (𝓝 1) := by
  have hat : Tendsto a atTop atTop := tendsto_atTop_mono (fun n =>
    div_le_self (ha n).le (by linarith [Nat.cast_nonneg (α := ℝ) (M n)] : 1 ≤ (M n : ℝ)+1)) hn
  have hi := hn.inv_tendsto_atTop
  change Tendsto (fun n => (a n / ((M n : ℝ)+1))⁻¹) atTop (𝓝 0) at hi
  simp only [inv_div] at hi
  have hm := squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (ha n).le)
    (fun n => div_le_div_of_nonneg_right (by linarith : (M n : ℝ) ≤ (M n : ℝ)+1) (ha n).le) hi
  have hsum := hm.add (hat.const_div_atTop |(m : ℝ)|)
  simp only [zero_add, ← add_div] at hsum
  have hcost := (((hsum.const_add 1).pow m.natAbs).sub_const 1)
  simp only [add_zero, one_pow, sub_self] at hcost
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => (Real.norm_eq_abs _).le.trans (retained_window_bound keep (ha n) (hb n) _ _ _)) hcost

end Narrow

open T001_119 T001_129 T001_93

/-- Suppose a,b > 0, a+b → ∞ and |d|/(a+b) → 0. If max(a,M) → ∞,
either prescription has quotient tending to one at each fixed integer shift. -/
theorem retained_escape {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    (keep : Bool) (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0))
    (he : ∀ K : ℕ, ∀ᶠ n in atTop, K < M n ∨ (K : ℝ) < a n) (m : ℤ) :
    Tendsto (fun n => retained keep (a n) (b n) (M n) (d n) m /
      retained keep (a n) (b n) (M n) (d n) 0) atTop (𝓝 1) := by
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  by_cases hn : Tendsto (fun n => a (σ n) / ((M (σ n) : ℝ)+1)) atTop atTop
  · exact ⟨id, retained_narrow_tendsto keep (fun n => ha (σ n)) (fun n => hb (σ n)) hn m⟩
  obtain ⟨C, hC⟩ := not_forall.mp (mt tendsto_atTop.mpr hn)
  obtain ⟨τ, hτ, hτC⟩ := exists_seq_forall_of_frequently
    (show ∃ᶠ n in atTop, ¬ C ≤ a (σ n) / ((M (σ n) : ℝ)+1) from not_eventually.mp hC)
  let φ := σ ∘ τ
  have hφ : Tendsto φ atTop atTop := hσ.comp hτ
  have hc (n : ℕ) : a (φ n) / ((M (φ n) : ℝ)+1) ≤ |C| :=
    (lt_of_not_ge (hτC n)).le.trans (le_abs_self C)
  have hM : Tendsto (fun n => M (φ n)) atTop atTop := by
    refine tendsto_atTop.mpr fun K => ?_
    obtain ⟨L, hL⟩ := exists_nat_ge (max (K : ℝ) (|C| * ((K : ℝ)+1)))
    have hKL : K ≤ L := by exact_mod_cast (le_max_left _ _).trans hL
    filter_upwards [hφ.eventually (he L)] with n hn
    by_contra! hsmall
    have hMK : (M (φ n) : ℝ) ≤ K := by exact_mod_cast hsmall.le
    have hab := (div_le_iff₀ (by positivity : 0 < (M (φ n) : ℝ)+1)).mp (hc n)
    have hAL := hab.trans ((mul_le_mul_of_nonneg_left (show (M (φ n) : ℝ)+1 ≤ (K : ℝ)+1 by linarith)
      (abs_nonneg C)).trans ((le_max_right _ _).trans hL))
    rcases hn with h | h
    · omega
    · exact h.not_ge hAL
  refine ⟨τ, ?_⟩
  cases keep
  · exact flat_ratio_growing_window (fun n => ha (φ n)) hM m
  · exact retained_wide_tendsto (d := d ∘ φ) (fun n => ha (φ n)) (fun n => hb (φ n))
      (ht.comp hφ) (hd.comp hφ) hM (.of_forall hc) m

/-- Suppose a,b > 0, a+b → ∞ and |d|/(a+b) → 0. With fixed cutoff and
a → A finite, either shifted quotient tends to the flattened quotient at A. -/
theorem retained_finite_scale (keep : Bool) {a b : ℕ → ℝ} {d : ℕ → ℤ} {A : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hA : Tendsto a atTop (𝓝 A))
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0)) (M : ℕ) (m : ℤ) :
    Tendsto (fun n => retained keep (a n) (b n) M (d n) m /
      retained keep (a n) (b n) M (d n) 0) atTop (𝓝 (flat A M m / flat A M 0)) := by
  have hA₀ : 0 ≤ A := le_of_tendsto_of_tendsto tendsto_const_nhds hA (.of_forall fun n => (ha n).le)
  cases keep
  · exact flat_ratio_finite_scale hA hA₀ M m
  have hbt : Tendsto b atTop atTop := by
    refine tendsto_atTop.mpr fun L => ?_
    filter_upwards [ht.eventually_ge_atTop (L+A+1),
      hA.eventually_lt_const (show A < A+1 by linarith)] with n hn hn'
    linarith
  have har := hA.div_atTop hbt
  have hscale : Tendsto (fun n => (a n+b n)/b n) atTop (𝓝 1) := by
    convert har.add_const 1 using 1
    · ext n
      simp [add_div, (hb n).ne']
    · simp
  have hdb : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hd.mul hscale).congr (fun n => by
      field_simp [(hb n).ne', (add_pos (ha n) (hb n)).ne'])
  have hcenter (j : ℤ) : Tendsto (fun n => centred (a n) (b n) M (d n) j) atTop
      (𝓝 (flat A M j)) := by
    unfold centred flat
    apply tendsto_finsetSum
    intro k _
    have hprob : Tendsto (fun n => prob (a n) (k+j)) atTop (𝓝 (prob A (k+j))) := by
      unfold prob
      exact (((T001_81.besselI_continuous _).tendsto _).comp (hA.const_mul 2)).div
        ((Real.continuous_exp.tendsto _).comp (hA.const_mul 2)) (Real.exp_ne_zero _)
    have hout := (linear_scaling_iff (d := d) hb).mpr ⟨hbt,hdb⟩ (-k)
    simpa only [← sub_eq_add_neg, mul_one] using hprob.mul hout
  exact ((hcenter m).div (hcenter 0) (flat_nonneg_scale_den hA₀ M).ne').congr
    fun n => (retained_div_eq (hb n) M (d n) m).symm

/-- Suppose a,b > 0, a+b → ∞ and |d|/(a+b) → 0. For one fixed finite
family and either prescription, the error tends to zero exactly when its flattened
value equals the leading sum at each finite subsequential limit of a at constant cutoff. -/
theorem quotient_error_iff {ι : Type*} (keep : Bool) (s : Finset ι) (B : ι → ℂ)
    (m : ι → ℤ) (c : ℂ) {a b : ℕ → ℝ} {d : ℕ → ℤ} {M : ℕ → ℕ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0)) :
    Tendsto (fun n => approxRatio keep s B m c (d n) (a n) (b n) (M n) -
      localRatio s B m c (d n) (a n) (b n)) atTop (𝓝 0) ↔
    ∀ (L : ℕ) (A : ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ n, M (φ n) = L) →
      Tendsto (a ∘ φ) atTop (𝓝 A) →
      approxRatio false s B m c 0 A 1 L = ∑ r ∈ s, B r * c ^ m r := by
  let z := ∑ r ∈ s, B r * c ^ m r
  let u := fun n => approxRatio keep s B m c (d n) (a n) (b n) (M n)
  have hdir := localRatio_tendsto_C s B m c (d := d) (x1 := a) (x2 := b)
    (fun n => add_pos (ha n) (hb n)) ht hd
  have heq : Tendsto (fun n => u n - localRatio s B m c (d n) (a n) (b n)) atTop (𝓝 0) ↔
      Tendsto u atTop (𝓝 z) := by
    constructor
    · intro h
      simpa only [sub_add_cancel, zero_add] using h.add hdir
    · intro h
      simpa only [z, sub_self] using h.sub hdir
  rw [heq]
  apply window_cluster_iff (F := fun A L => approxRatio false s B m c 0 A 1 L)
    (fun n => (ha n).le)
  · intro φ hφ hh
    apply tendsto_finsetSum
    intro r _
    have h := retained_escape (M := M ∘ φ) (d := d ∘ φ) keep (fun n => ha (φ n))
      (fun n => hb (φ n)) (ht.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop) hh (m r)
    simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using
      ((Complex.continuous_ofReal.tendsto _).comp h).const_mul (B r * c ^ m r)
  · intro L A φ hφ hL hA
    have hfixed : Tendsto (fun n => approxRatio keep s B m c (d (φ n)) (a (φ n)) (b (φ n)) L)
        atTop (𝓝 (approxRatio false s B m c 0 A 1 L)) := by
      apply tendsto_finsetSum
      intro r _
      have h := retained_finite_scale (d := d ∘ φ) keep (fun n => ha (φ n)) (fun n => hb (φ n))
        hA (ht.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop) L (m r)
      exact ((Complex.continuous_ofReal.tendsto _).comp h).const_mul (B r * c ^ m r)
    exact hfixed.congr fun n => by simp [u, hL]

/-- For a,b > 0 with a+b → ∞ and |d|/(a+b) → 0, fix either exterior
prescription. All fixed-shift quotients tend to one exactly when max(a,M) → ∞. -/
theorem all_shifts_iff_escape (keep : Bool) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0)) :
    (∀ m : ℤ, Tendsto (fun n => retained keep (a n) (b n) (M n) (d n) m /
      retained keep (a n) (b n) (M n) (d n) 0) atTop (𝓝 1)) ↔
    ∀ K : ℕ, ∀ᶠ n in atTop, K < M n ∨ (K : ℝ) < a n := by
  refine ⟨?_, fun he => retained_escape keep ha hb ht hd he⟩
  intro hall
  apply flat_escape_necessary ha
  intro m
  apply (window_cluster_iff (M := M) (u := fun n => flat (a n) (M n) m / flat (a n) (M n) 0)
    (F := fun A L => flat A L m / flat A L 0) (y := 1) (fun n => (ha n).le) ?_ ?_).mpr
  · intro L A φ hφ hL hA
    have hlim := retained_finite_scale (d := d ∘ φ) keep (fun n => ha (φ n))
      (fun n => hb (φ n)) hA (ht.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop) L m
    exact tendsto_nhds_unique hlim (((hall m).comp hφ.tendsto_atTop).congr fun n => by simp [hL])
  · intro φ hφ he
    exact retained_escape (M := M ∘ φ) (d := d ∘ φ) false (fun n => ha (φ n))
      (fun n => hb (φ n)) (ht.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop) he m
  · intro L A φ hφ hL hA
    have hge : 0 ≤ A := le_of_tendsto_of_tendsto tendsto_const_nhds hA
      (.of_forall fun n => (ha (φ n)).le)
    exact (flat_ratio_finite_scale hA hge L m).congr fun n => by simp [hL]

/-- For a,b > 0 and M ≥ |m| for each shift in the finite family, the
flattened comparison with the full quotient adds the uniform window bound to the
shift bound at total scale a+b. The estimate also applies when the leading sum vanishes. -/
theorem flat_error_bound {ι : Type*} (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ)
    (c : ℂ) (d : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ)
    (hm : ∀ r ∈ s, (m r).natAbs ≤ M) :
    ‖approxRatio false s B m c d a b M - localRatio s B m c d a b‖ ≤
      ∑ r ∈ s, ‖B r * c ^ m r‖ *
        ((m r).natAbs / ((M : ℝ)+1-(m r).natAbs) + shiftCost (a+b) d (m r)) := by
  rw [localRatio_eq_neumann, approxRatio, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let x := flat a M (m r) / flat a M 0
  let y := besselI (d+m r) (2*(a+b)) / besselI d (2*(a+b))
  change |x-y| ≤ _
  calc |x-y| = |(x-1)+(1-y)| := by ring_nf
       _ ≤ |x-1| + |1-y| := abs_add_le _ _
       _ ≤ _ := by
          rw [abs_sub_comm 1 y]
          exact add_le_add (flat_ratio_shift_bound ha M _ (hm r hr)) (shift_bound (add_pos ha hb) _ _)

/-- For M=d=0, a=1/(n+1), b=n+1 and a single unit shift of unit coefficient,
the tail parameter tends to zero and the flattened quotient minus the full one tends to −1. -/
theorem missed_shift :
    let a := fun n : ℕ => 1 / ((n : ℝ)+1)
    let b := fun n : ℕ => (n : ℝ)+1
    let s : Finset Unit := {()}
    let B : Unit → ℂ := fun _ => 1
    let m : Unit → ℤ := fun _ => 1
    Tendsto (fun n => a n / ((0:ℝ)+1)^2) atTop (𝓝 0) ∧
      Tendsto (fun n => approxRatio false s B m 1 0 (a n) (b n) 0 -
        localRatio s B m 1 0 (a n) (b n)) atTop (𝓝 (-1)) := by
  intro a b s B m
  have hb : Tendsto b atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hpos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hlo : Tendsto a atTop (𝓝 0) := hb.const_div_atTop 1
  have hsum : Tendsto (fun n => a n + b n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (hpos n).le) hb
  refine ⟨by simpa using hlo, ?_⟩
  have hf := (Complex.continuous_ofReal.tendsto _).comp (flat_ratio_zero_scale hlo 0 1)
  have he := localRatio_tendsto_C s B m 1 (d := fun _ => 0) (x1 := a) (x2 := b)
    (fun n => add_pos (hpos n) (by dsimp [b]; positivity)) hsum (by simp)
  simpa [s,B,m,approxRatio,retained,Function.comp_def] using hf.sub he

/-- Here both scales and the index vary. With `a=(n+1)^2`, `b=d=n+1` and
`M=n`, the quotient error vanishes for either prescription although the
tail parameter equals one and `d^2/b` diverges. -/
theorem growing_index_example {ι : Type*} (keep : Bool) (s : Finset ι)
    (B : ι → ℂ) (m : ι → ℤ) (c : ℂ) :
    let t := fun n : ℕ => (n : ℝ)+1
    let d := fun n : ℕ => (n : ℤ)+1
    (∀ n, t n ^ 2 / ((n : ℝ)+1)^2 = 1) ∧
      Tendsto (fun n => ((d n : ℝ)^2) / t n) atTop atTop ∧
      Tendsto (fun n => approxRatio keep s B m c (d n) (t n^2) (t n) n -
        localRatio s B m c (d n) (t n^2) (t n)) atTop (𝓝 0) := by
  intro t d
  have hp (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht : Tendsto t atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hcast (n : ℕ) : (d n : ℝ) = t n := by simp [t,d]
  have htot : Tendsto (fun n => t n^2+t n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (sq_nonneg _)) ht
  have hd : Tendsto (fun n => |(d n : ℝ)|/(t n^2+t n)) atTop (𝓝 0) := by
    have h := (tendsto_atTop_add_const_right atTop 1 ht).const_div_atTop (1:ℝ)
    apply h.congr
    intro n
    rw [hcast, abs_of_pos (hp n)]
    field_simp [(hp n).ne', (show 0 < t n+1 by linarith [hp n]).ne',
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (hp n)).ne']
  refine ⟨fun n => div_self (pow_ne_zero _ (hp n).ne'), ht.congr (fun n => ?_), ?_⟩
  · rw [hcast, sq, mul_div_cancel_right₀ _ (hp n).ne']
  have hh := (quotient_error_iff keep s B m c (d := d) (M := id)
    (fun n => sq_pos_of_pos (hp n)) hp htot hd).mpr
  apply hh
  intro L A φ hφ hL _
  obtain ⟨n, hn⟩ := (hφ.tendsto_atTop.eventually_ge_atTop (L+1)).exists
  have := hL n
  change φ n = L at this
  omega

/-- For positive a → ∞, fixed M and fixed m, the two omitted flattened
masses both tend to one, and their retained-mass quotient tends to one.
The unshifted retained mass is positive for every n. -/
theorem fixed_window_remainders {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ht : Tendsto a atTop atTop) (M : ℕ) (m : ℤ) :
    Tendsto (fun n => 1 - flat (a n) M m) atTop (𝓝 1) ∧
    Tendsto (fun n => 1 - flat (a n) M 0) atTop (𝓝 1) ∧
    Tendsto (fun n => flat (a n) M m / flat (a n) M 0) atTop (𝓝 1) := by
  have h (j : ℤ) := (flat_fixed_window_zero ha ht M j).const_sub 1
  simp only [sub_zero] at h
  have hn : Tendsto (fun n => a n / ((M : ℝ)+1)) atTop atTop :=
    ht.atTop_div_const (by positivity)
  exact ⟨h m, h 0, retained_narrow_tendsto (M := fun _ => M) (d := fun _ => 0)
    false ha (fun _ => zero_lt_one) hn m⟩

def quotient_error_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_135.quotient_error_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2050
    lineEnd := 2079
    latexLabel := some "eq:Ocluster_fixed_sector"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def retained_finite_scale_provenance : ProvenanceRecord :=
  { quotient_error_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_135.retained_finite_scale" }

def flat_ratio_shift_bound_provenance : ProvenanceRecord :=
  { quotient_error_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_135.flat_ratio_shift_bound" }

def flat_error_bound_provenance : ProvenanceRecord :=
  { quotient_error_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_135.flat_error_bound" }

def weight_window_provenance : ProvenanceRecord :=
  { quotient_error_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_135.weight_window" }

def missed_shift_provenance : ProvenanceRecord :=
  { quotient_error_iff_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_135.missed_shift" }

def all_shifts_iff_escape_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_135.all_shifts_iff_escape"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def growing_index_example_provenance : ProvenanceRecord :=
  { all_shifts_iff_escape_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_135.growing_index_example" }

def fixed_window_remainders_provenance : ProvenanceRecord :=
  { all_shifts_iff_escape_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_135.fixed_window_remainders" }

end LeanHEP.Topics.StrongCP.Extensions.T001_135
