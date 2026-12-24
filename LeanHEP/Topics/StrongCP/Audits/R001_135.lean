/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_135

/-!
# Boundary checks for R001-135 (audit of T001-135)

These checks concern the window classification in `T001_135.lean`, linked to
Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L2050–2079 (EQ-17, LIMIT-04).
Write Q(m) for the truncated quotient at shift m. As in the audited file, a and b
are the interior and exterior scales, M is the cutoff and d is the sector index.
Each check uses one explicit sequence, given in the docstring of the theorem.

1. `one_shift_without_escape`: Q(1) → 1 and Q(2) → 0 on a sequence with M = 1 and
   a → 0. Convergence at a single nonzero shift does not imply max(a,M) → ∞.
2. `positive_scale_cancellation`: with a = 1 and M = 0, a two-term family has
   vanishing error although Q(1) has a limit below one.
3. `index_condition_needed`: |d|/(a+b) → ∞ while the other hypotheses hold and
   max(a,M) → ∞. Q(1) → 0 for the retained exterior weight and Q(1) → 1 for the
   flattened one.
4. `interleaved_instance`: max(a,M) → ∞ although neither a nor M tends to infinity.
   All fixed-shift quotients tend to one while I_d(2b)/I₀(2b) → 0.

@philip-soerensen-physics | claude-opus-5-6 | xhigh
-/

open Filter Topology
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions
open LeanHEP.Topics.StrongCP.Extensions.T001_119
open LeanHEP.Topics.StrongCP.Extensions.T001_135

noncomputable section
namespace LeanHEP.Topics.StrongCP.Audits.R001_135

lemma succ_atTop : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- Take a = 1/(n+1), b = n+1, M = 1 and d = 0. For either exterior weight the
quotient tends to one at shift 1 and to zero at shift 2, and max(a,M) does not tend
to infinity. -/
theorem one_shift_without_escape (keep : Bool) :
    let a := fun n : ℕ => 1 / ((n : ℝ)+1)
    let b := fun n : ℕ => (n : ℝ)+1
    Tendsto (fun n => retained keep (a n) (b n) 1 0 1 / retained keep (a n) (b n) 1 0 0)
      atTop (𝓝 1) ∧
    Tendsto (fun n => retained keep (a n) (b n) 1 0 2 / retained keep (a n) (b n) 1 0 0)
      atTop (𝓝 0) ∧
    ¬ ∀ K : ℕ, ∀ᶠ n in atTop, K < 1 ∨ (K : ℝ) < a n := by
  intro a b
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have h0 : Tendsto a atTop (𝓝 0) := succ_atTop.const_div_atTop 1
  have ht : Tendsto (fun n => a n + b n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (ha n).le) succ_atTop
  have h (m : ℤ) := retained_finite_scale keep (d := fun _ => 0) ha hb h0 ht (by simp) 1 m
  refine ⟨?_, ?_, fun he => ?_⟩
  · simpa [flat_zero_scale] using h 1
  · simpa [flat_zero_scale] using h 2
  · obtain ⟨n, hn⟩ := (he 1).exists
    rcases hn with hn | hn
    · exact lt_irrefl _ hn
    · have : a n ≤ 1 := by
        dsimp [a]
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Nat.cast_one] at hn
      linarith

/-- Take a = 1, b = n+1, M = 0, d = 0 and base c = 1. The shifts (1,2) with
coefficients (I₁(2), −I₂(2)) have a positive leading sum and a quotient error tending
to zero for either exterior weight. The quotient at shift 1 tends to I₁(2)/I₀(2) < 1. -/
theorem positive_scale_cancellation (keep : Bool) :
    let b := fun n : ℕ => (n : ℝ)+1
    let s : Finset (Fin 2) := Finset.univ
    let B : Fin 2 → ℂ := ![(besselI 1 2 : ℂ), -(besselI 2 2 : ℂ)]
    let m : Fin 2 → ℤ := ![1, 2]
    Tendsto (fun n => approxRatio keep s B m 1 0 1 (b n) 0 -
      T001_93.localRatio s B m 1 0 1 (b n)) atTop (𝓝 0) ∧
    (∑ r ∈ s, B r * 1 ^ m r = ((besselI 1 2 - besselI 2 2 : ℝ) : ℂ)) ∧
    0 < besselI 1 2 - besselI 2 2 ∧
    Tendsto (fun n => retained keep 1 (b n) 0 0 1 / retained keep 1 (b n) 0 0 0)
      atTop (𝓝 (besselI 1 2 / besselI 0 2)) ∧
    besselI 1 2 / besselI 0 2 < 1 := by
  intro b s B m
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have ht : Tendsto (fun n => 1 + b n) atTop atTop := tendsto_atTop_add_const_left _ 1 succ_atTop
  have h0 : 0 < besselI 0 2 := T001_93.besselI_pos_int 0 two_pos
  have hdec := T001_81.besselI_strictAnti_nat (two_pos : (0:ℝ) < 2)
  have h10 : besselI 1 2 < besselI 0 2 := by simpa using hdec zero_lt_one
  have h21 : besselI 2 2 < besselI 1 2 := by simpa using hdec one_lt_two
  have hrec : besselI 0 2 - besselI 2 2 = besselI 1 2 := by
    simpa using T001_93.besselI_recurrence_int 1 (two_pos : (0:ℝ) < 2)
  have hq (j : ℤ) : flat 1 0 j / flat 1 0 0 = besselI j 2 / besselI 0 2 := by
    simp [flat, sectorWindow, prob, div_div_div_cancel_right₀ (Real.exp_ne_zero _)]
  refine ⟨?_, ?_, sub_pos.mpr h21, ?_, (div_lt_one h0).mpr h10⟩
  · refine (quotient_error_iff keep s B m 1 (a := fun _ => 1) (d := fun _ => 0) (M := fun _ => 0)
      (fun _ => one_pos) hb ht (by simp)).mpr ?_
    intro L A φ _ hL hA
    obtain rfl : 0 = L := hL 0
    obtain rfl : 1 = A := tendsto_nhds_unique tendsto_const_nhds hA
    have hr : besselI 1 2 * (besselI 1 2 / besselI 0 2) - besselI 2 2 * (besselI 2 2 / besselI 0 2) =
        besselI 1 2 - besselI 2 2 := by
      field_simp
      rw [← hrec]
      ring
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
    simp only [approxRatio, retained, Bool.false_eq_true, ite_false, hq]
    simpa [s, B, m, Fin.sum_univ_two, sub_eq_add_neg] using hc
  · simp [s, B, m, Fin.sum_univ_two, sub_eq_add_neg]
  · have h := retained_finite_scale keep (a := fun _ => 1) (d := fun _ => 0)
      (fun _ => one_pos) hb tendsto_const_nhds ht (by simp) 0 1
    rwa [hq] at h

/-- For x > 0 and integer j ≥ 0 the recurrence gives I_{j+1}(2x) ≤ x I_j(2x)/(j+1). -/
lemma bessel_step {x : ℝ} (hx : 0 < x) {j : ℤ} (hj : 0 ≤ j) :
    besselI (j+1) (2*x) ≤ x / ((j : ℝ)+1) * besselI j (2*x) := by
  have hj' : (0:ℝ) < (j : ℝ)+1 := by exact_mod_cast (by omega : 0 < j+1)
  have hr := T001_93.besselI_recurrence_int (j+1) (by positivity : 0 < 2*x)
  have hp := T001_93.besselI_pos_int (j+1+1) (by positivity : 0 < 2*x)
  rw [add_sub_cancel_right, Int.cast_add, Int.cast_one, mul_div_mul_left _ _ two_ne_zero] at hr
  have hle : ((j : ℝ)+1) / x * besselI (j+1) (2*x) ≤ besselI j (2*x) := by linarith
  calc besselI (j+1) (2*x) = x / ((j : ℝ)+1) * (((j : ℝ)+1) / x * besselI (j+1) (2*x)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)

/-- For a,b > 0 and d > M the retained quotient at shift 1 is at most
b/(d−M) + a/(M+1). The first term bounds the summands with k < M and the second
the summand k = M. -/
theorem retained_edge_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) {d : ℤ}
    (hd : (M : ℤ) < d) :
    retained true a b M d 1 / retained true a b M d 0 ≤
      b / ((d : ℝ) - M) + a / ((M : ℝ)+1) := by
  let w (k : ℤ) := besselI (d-k) (2*b) / besselI 0 (2*b)
  let f (k : ℤ) := prob a k * w k
  have hz := T001_93.besselI_pos_int 0 (by positivity : 0 < 2*b)
  have hw (k : ℤ) : 0 < w k := div_pos (T001_93.besselI_pos_int _ (by positivity)) hz
  have hf (k : ℤ) : 0 < f k := mul_pos (prob_pos ha k) (hw k)
  have hdM : (0:ℝ) < (d : ℝ) - M := by exact_mod_cast sub_pos.mpr hd
  have hwin : sectorWindow M = insert (M : ℤ) (Finset.Ico (-(M : ℤ)) M) := by
    ext k
    simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hD : retained true a b M d 0 = ∑ k ∈ sectorWindow M, f k := by simp [retained, f, w]
  have hN : retained true a b M d 1 = ∑ k ∈ sectorWindow M, prob a (k+1) * w k := by
    simp [retained, w]
  have hinner : ∑ k ∈ Finset.Ico (-(M : ℤ)) M, prob a (k+1) * w k ≤
      b / ((d : ℝ) - M) * ∑ k ∈ sectorWindow M, f k := by
    calc _ ≤ ∑ k ∈ Finset.Ico (-(M : ℤ)) M, b / ((d : ℝ) - M) * f (k+1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkM := (Finset.mem_Ico.mp hk).2
          have hs := bessel_step hb (show 0 ≤ d-(k+1) by omega)
          rw [show d-(k+1)+1 = d-k by omega] at hs
          have hc : b / (((d-(k+1) : ℤ) : ℝ)+1) ≤ b / ((d : ℝ) - M) := by
            apply div_le_div_of_nonneg_left hb.le hdM
            have : (k : ℝ)+1 ≤ M := by exact_mod_cast hkM
            push_cast
            linarith
          have hs' := hs.trans (mul_le_mul_of_nonneg_right hc
            (T001_93.besselI_pos_int _ (by positivity)).le)
          have hww : w k ≤ b / ((d : ℝ) - M) * w (k+1) := by
            have := div_le_div_of_nonneg_right hs' hz.le
            rwa [mul_div_assoc] at this
          calc _ ≤ prob a (k+1) * (b / ((d : ℝ) - M) * w (k+1)) :=
                mul_le_mul_of_nonneg_left hww (prob_pos ha _).le
            _ = _ := by ring
      _ = b / ((d : ℝ) - M) * ∑ k ∈ Finset.Ico (-(M : ℤ)+1) (M+1), f k := by
          rw [← Finset.mul_sum, Finset.sum_Ico_add' f]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => (hf k).le) (by positivity)
          intro k hk
          simp only [sectorWindow, Finset.mem_Icc, Finset.mem_Ico] at hk ⊢
          omega
  have hedge : prob a (M+1) * w M ≤ a / ((M : ℝ)+1) * ∑ k ∈ sectorWindow M, f k := by
    have hs := div_le_div_of_nonneg_right (bessel_step ha (Int.natCast_nonneg M))
      (Real.exp_pos (2*a)).le
    rw [mul_div_assoc, Int.cast_natCast] at hs
    have hmem : (M : ℤ) ∈ sectorWindow M := by simp [sectorWindow]
    calc _ ≤ a / ((M : ℝ)+1) * prob a M * w M := mul_le_mul_of_nonneg_right hs (hw _).le
      _ = a / ((M : ℝ)+1) * f M := by simp only [f]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ => (hf k).le) hmem) (by positivity)
  rw [div_le_iff₀ (denominator_pos true ha hb M d), hD, hN]
  nth_rewrite 1 [hwin]
  rw [Finset.sum_insert (by simp), add_mul]
  linarith

/-- Take a = 1, b = n+1, M = n and d = (n+1)²+n. Then a+b → ∞ and max(a,M) → ∞, but
|d|/(a+b) → ∞. The retained quotient at shift 1 tends to zero and the flattened one to one. -/
theorem index_condition_needed :
    let b := fun n : ℕ => (n : ℝ)+1
    let d : ℕ → ℤ := fun n => ((n : ℤ)+1)^2 + n
    Tendsto (fun n => 1 + b n) atTop atTop ∧
    (∀ K : ℕ, ∀ᶠ n : ℕ in atTop, K < n ∨ (K : ℝ) < 1) ∧
    Tendsto (fun n => |(d n : ℝ)| / (1 + b n)) atTop atTop ∧
    Tendsto (fun n => retained true 1 (b n) n (d n) 1 / retained true 1 (b n) n (d n) 0)
      atTop (𝓝 0) ∧
    Tendsto (fun n => retained false 1 (b n) n (d n) 1 / retained false 1 (b n) n (d n) 0)
      atTop (𝓝 1) := by
  intro b d
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hd (n : ℕ) : (d n : ℝ) = ((n : ℝ)+1)^2 + n := by simp [d]
  refine ⟨tendsto_atTop_add_const_left _ 1 succ_atTop,
    fun K => (eventually_gt_atTop K).mono fun n hn => .inl hn, ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    rw [hd, abs_of_nonneg (by positivity), le_div_iff₀ (by have := hb n; positivity)]
    dsimp [b]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · refine squeeze_zero (fun n => ?_) (fun n => ?_) (succ_atTop.const_div_atTop 2)
    · refine div_nonneg ?_ (denominator_pos true one_pos (hb n) _ _).le
      simp only [retained, ite_true]
      refine Finset.sum_nonneg fun k _ => ?_
      exact mul_nonneg (prob_pos one_pos _).le (div_nonneg
        (T001_93.besselI_pos_int _ (by have := hb n; positivity)).le
        (T001_93.besselI_pos_int _ (by have := hb n; positivity)).le)
    · refine (retained_edge_bound one_pos (hb n) n (d := d n) ?_).trans (le_of_eq ?_)
      · dsimp [d]
        nlinarith [Int.natCast_nonneg n]
      · rw [hd]
        dsimp [b]
        have : (n : ℝ)+1 ≠ 0 := by positivity
        field_simp
        ring
  · exact flat_ratio_growing_window (fun _ => one_pos) tendsto_id 1

/-- Let b = (n+1)³ and d = 2(n+1)². For even n take a = n+1 and M = 0, for odd n take
a = 1 and M = n. Then neither a nor M tends to infinity, but max(a,M) does. Every fixed-shift
quotient tends to one for either exterior weight, although I_d(2b)/I₀(2b) → 0. -/
theorem interleaved_instance (keep : Bool) :
    let a := fun n : ℕ => if Even n then (n : ℝ)+1 else 1
    let M := fun n : ℕ => if Even n then 0 else n
    let b := fun n : ℕ => ((n : ℝ)+1)^3
    let d : ℕ → ℤ := fun n => 2*((n : ℤ)+1)^2
    ¬ Tendsto a atTop atTop ∧ ¬ Tendsto M atTop atTop ∧
    (∀ K : ℕ, ∀ᶠ n in atTop, K < M n ∨ (K : ℝ) < a n) ∧
    Tendsto (fun n => besselI (d n) (2 * b n) / besselI 0 (2 * b n)) atTop (𝓝 0) ∧
    ∀ m : ℤ, Tendsto (fun n => retained keep (a n) (b n) (M n) (d n) m /
      retained keep (a n) (b n) (M n) (d n) 0) atTop (𝓝 1) := by
  intro a M b d
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; split_ifs <;> positivity
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have he (K : ℕ) : ∀ᶠ n in atTop, K < M n ∨ (K : ℝ) < a n := by
    filter_upwards [eventually_gt_atTop K] with n hn
    have hn' : (K : ℝ) < n := by exact_mod_cast hn
    by_cases h : Even n
    · right
      simp only [a, ite_eq_left h]
      linarith
    · left
      simpa only [M, ite_eq_right h] using hn
  have hbt : Tendsto b atTop atTop := tendsto_atTop_mono (fun n => by
    dsimp [b]
    have h1 : 1 ≤ (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact le_self_pow₀ h1 three_ne_zero) succ_atTop
  have ht : Tendsto (fun n => a n + b n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (ha n).le) hbt
  have hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => div_nonneg (abs_nonneg _) (add_pos (ha n) (hb n)).le)
      (fun n => ?_) (succ_atTop.const_div_atTop 2)
    calc _ ≤ |(d n : ℝ)| / b n :=
          div_le_div_of_nonneg_left (abs_nonneg _) (hb n) (le_add_of_nonneg_left (ha n).le)
      _ = _ := by
          have hn : (0:ℝ) < (n : ℝ)+1 := by positivity
          rw [abs_of_nonneg (by dsimp [d]; positivity)]
          simp only [d, b]
          push_cast
          field_simp
  refine ⟨fun h => ?_, fun h => ?_, he, ?_, (all_shifts_iff_escape keep ha hb ht hd).mpr he⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_gt_atTop 1)
    have := hN (2*N+1) (by omega)
    simp [a, show ¬ Even (2*N+1) by simp] at this
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_gt_atTop 0)
    have := hN (2*N) (by omega)
    simp [M] at this
  · simpa [d, b] using (growing_index_failure 0).2.2

end LeanHEP.Topics.StrongCP.Audits.R001_135
