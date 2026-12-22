import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Claims.OrderOfLimits
import LeanHEP.Topics.StrongCP.Extensions.T001_103
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Winding density and its phase-weighted mean

Ai:2024cnp, arXiv:2404.16026v2, `cpconservation.tex` L190–201 and L257
(Ai:2024cnp#CLAIM-01). The integer ratio extends the natural-index result
`winding_density_iterated_limit_zero`. For the weighted mean we take the
dilute-gas weights of T001-103, a positive scale κ, and the window |n| ≤ N.
The phase φ is the phase multiplying the integer charge in these weights.

@arossia94 | gpt-6.2-astra | ultra
-/

open Filter Topology Asymptotics LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_92

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_117

/-- At fixed signed charge the infinite-volume density is zero, so either outer
integer tail gives the same answer (Ai:2024cnp, cpconservation.tex L190–201). -/
theorem density_volume_first (tail : Filter ℤ) :
    IteratedLimit (fun (n : ℤ) (Ω : ℝ) => (n : ℝ) / Ω) tail atTop 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun n => tendsto_id.const_div_atTop (n : ℝ),
    tendsto_const_nhds⟩

/-- The two signed integer tails at fixed positive volume. -/
theorem density_charge_first {Ω : ℝ} (hΩ : 0 < Ω) :
    Tendsto (fun n : ℤ => (n : ℝ) / Ω) atTop atTop ∧
    Tendsto (fun n : ℤ => (n : ℝ) / Ω) atBot atBot := by
  have hn : Tendsto ((↑) : ℤ → ℝ) atBot atBot :=
    (tendsto_intCast_atBot_iff (R := ℝ) (f := id)).2 tendsto_id
  exact ⟨tendsto_intCast_atTop_atTop.atTop_div_const hΩ, hn.atBot_div_const hΩ⟩

/-- Taking either signed charge limit first, followed by Ω → +∞, gives no real iterated limit. -/
theorem density_charge_first_no_real (L : ℝ) :
    ¬ IteratedLimit (fun (Ω : ℝ) (n : ℤ) => (n : ℝ) / Ω) atTop atTop L ∧
    ¬ IteratedLimit (fun (Ω : ℝ) (n : ℤ) => (n : ℝ) / Ω) atTop atBot L := by
  constructor
  · rintro ⟨g, hg, _⟩
    obtain ⟨Ω, hΩ, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and hg).exists
    exact not_tendsto_nhds_of_tendsto_atTop (density_charge_first hΩ).1 (g Ω) h
  · rintro ⟨g, hg, _⟩
    obtain ⟨Ω, hΩ, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and hg).exists
    exact not_tendsto_nhds_of_tendsto_atBot (density_charge_first hΩ).2 (g Ω) h

/-- Taking n → +∞ or n → −∞ first and then Ω → +∞ gives +∞ or −∞ in the extended reals. -/
theorem density_charge_first_extended :
    IteratedLimit (fun (Ω : ℝ) (n : ℤ) => (((n : ℝ) / Ω : ℝ) : EReal)) atTop atTop ⊤ ∧
    IteratedLimit (fun (Ω : ℝ) (n : ℤ) => (((n : ℝ) / Ω : ℝ) : EReal)) atTop atBot ⊥ := by
  constructor
  · refine ⟨fun _ => ⊤, ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
    exact EReal.tendsto_coe_atTop.comp (density_charge_first hΩ).1
  · refine ⟨fun _ => ⊥, ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
    exact EReal.tendsto_coe_atBot.comp (density_charge_first hΩ).2

/-- Along a sequence with Ω → +∞, the density tends to a finite L exactly when n − LΩ = o(Ω). -/
theorem density_joint_iff (n : ℕ → ℤ) (Ω : ℕ → ℝ) (hΩ : Tendsto Ω atTop atTop) (L : ℝ) :
    Tendsto (fun k => (n k : ℝ) / Ω k) atTop (𝓝 L) ↔
      (fun k => (n k : ℝ) - L * Ω k) =o[atTop] Ω := by
  have hp := hΩ.eventually (eventually_gt_atTop (0 : ℝ))
  rw [isLittleO_iff_tendsto' (hp.mono fun k hk hz => (hk.ne' hz).elim),
    ← tendsto_sub_nhds_zero_iff]
  apply tendsto_congr'
  filter_upwards [hp] with k hk
  simp [sub_div, hk.ne']

/-- For n → +∞ and Ω → +∞ the finite limits attained along sequences form [0,∞).
The witnesses use n=k and volume k/L for L>0, or k² for L=0. -/
theorem density_joint_atTop_iff (L : ℝ) :
    (∃ (n : ℕ → ℤ) (Ω : ℕ → ℝ), Tendsto n atTop atTop ∧ Tendsto Ω atTop atTop ∧
      Tendsto (fun k => (n k : ℝ) / Ω k) atTop (𝓝 L)) ↔ 0 ≤ L := by
  constructor
  · rintro ⟨n, Ω, hn, hΩ, h⟩
    apply ge_of_tendsto h
    filter_upwards [hn.eventually (eventually_ge_atTop (0 : ℤ)),
      hΩ.eventually (eventually_ge_atTop (0 : ℝ))] with k hk hV
    exact div_nonneg (by exact_mod_cast hk) hV
  · intro hL
    have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    rcases eq_or_lt_of_le hL with he | hpos
    · subst L
      refine ⟨fun k => k, fun k => (k : ℝ) * k, tendsto_natCast_atTop_atTop,
        hk.atTop_mul_atTop₀ hk, ?_⟩
      refine (hk.const_div_atTop (1 : ℝ)).congr' ?_
      filter_upwards [hk.eventually (eventually_gt_atTop (0 : ℝ))] with k hpos
      push_cast
      field_simp [hpos.ne']
    · refine ⟨fun k => k, fun k => (k : ℝ) / L, tendsto_natCast_atTop_atTop,
        hk.atTop_div_const hpos, ?_⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hk.eventually (eventually_gt_atTop (0 : ℝ))] with k hpos'
      push_cast
      field_simp [hpos.ne', hpos'.ne']

/-- For n → −∞ and Ω → +∞ the finite limits attained along sequences form (−∞,0]. -/
theorem density_joint_atBot_iff (L : ℝ) :
    (∃ (n : ℕ → ℤ) (Ω : ℕ → ℝ), Tendsto n atTop atBot ∧ Tendsto Ω atTop atTop ∧
      Tendsto (fun k => (n k : ℝ) / Ω k) atTop (𝓝 L)) ↔ L ≤ 0 := by
  constructor
  · rintro ⟨n, Ω, hn, hΩ, h⟩
    apply le_of_tendsto h
    filter_upwards [hn.eventually (eventually_le_atBot (0 : ℤ)),
      hΩ.eventually (eventually_ge_atTop (0 : ℝ))] with k hk hV
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk) hV
  · intro hL
    obtain ⟨n, Ω, hn, hΩ, h⟩ := (density_joint_atTop_iff (-L)).2 (neg_nonneg.mpr hL)
    refine ⟨fun k => -n k, Ω, tendsto_neg_atTop_atBot.comp hn, hΩ, ?_⟩
    simpa [neg_div] using h.neg

/-- Along n = ±k² and Ω=k the joint density tends respectively to +∞ and −∞. -/
theorem density_joint_infinite_paths :
    ∃ (n : ℕ → ℤ) (Ω : ℕ → ℝ), Tendsto n atTop atTop ∧
      Tendsto (fun k => -n k) atTop atBot ∧ Tendsto Ω atTop atTop ∧
      Tendsto (fun k => (n k : ℝ) / Ω k) atTop atTop ∧
      Tendsto (fun k => ((-n k : ℤ) : ℝ) / Ω k) atTop atBot := by
  let n (k : ℕ) : ℤ := (k : ℤ) * k
  have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn : Tendsto n atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
  have h : Tendsto (fun k : ℕ => (n k : ℝ) / k) atTop atTop := by
    refine hk.congr' ?_
    filter_upwards [hk.eventually (eventually_gt_atTop (0 : ℝ))] with k hpos
    simp [n, hpos.ne']
  refine ⟨n, fun k => k, hn, tendsto_neg_atTop_atBot.comp hn, hk, h, ?_⟩
  simpa [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp h


/-- If Ω → +∞, the density tends to +∞ exactly when, for each real A, eventually AΩ ≤ n. -/
theorem density_joint_pos_infinity_iff (n : ℕ → ℤ) (Ω : ℕ → ℝ)
    (hΩ : Tendsto Ω atTop atTop) :
    Tendsto (fun k => (((n k : ℝ) / Ω k : ℝ) : EReal)) atTop (𝓝 ⊤) ↔
      ∀ A : ℝ, ∀ᶠ k in atTop, A * Ω k ≤ (n k : ℝ) := by
  rw [EReal.tendsto_coe_nhds_top_iff, tendsto_atTop]
  apply forall_congr' fun A => eventually_congr ?_
  filter_upwards [hΩ.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
  exact le_div_iff₀ hk

/-- If Ω → +∞, the density tends to −∞ exactly when, for each real A, eventually n ≤ AΩ. -/
theorem density_joint_neg_infinity_iff (n : ℕ → ℤ) (Ω : ℕ → ℝ)
    (hΩ : Tendsto Ω atTop atTop) :
    Tendsto (fun k => (((n k : ℝ) / Ω k : ℝ) : EReal)) atTop (𝓝 ⊥) ↔
      ∀ A : ℝ, ∀ᶠ k in atTop, (n k : ℝ) ≤ A * Ω k := by
  rw [EReal.tendsto_coe_nhds_bot_iff, tendsto_atBot]
  apply forall_congr' fun A => eventually_congr ?_
  filter_upwards [hΩ.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
  exact div_le_iff₀ hk

/-- On each product filter (n → ±∞, Ω → +∞), the density has no extended-real limit.
The positive tail admits both zero and one, the negative tail zero and minus one. -/
theorem density_no_joint_limit (L : EReal) :
    ¬ Tendsto (fun p : ℤ × ℝ => (((p.1 : ℝ) / p.2 : ℝ) : EReal))
      (atTop ×ˢ atTop) (𝓝 L) ∧
    ¬ Tendsto (fun p : ℤ × ℝ => (((p.1 : ℝ) / p.2 : ℝ) : EReal))
      (atBot ×ˢ atTop) (𝓝 L) := by
  have agree (tail : Filter ℤ) (a : ℝ)
      (h : Tendsto (fun p : ℤ × ℝ => (((p.1 : ℝ) / p.2 : ℝ) : EReal))
        (tail ×ˢ atTop) (𝓝 L))
      (ha : ∃ (n : ℕ → ℤ) (Ω : ℕ → ℝ), Tendsto n atTop tail ∧ Tendsto Ω atTop atTop ∧
        Tendsto (fun k => (n k : ℝ) / Ω k) atTop (𝓝 a)) : (a : EReal) = L := by
    obtain ⟨n, Ω, hn, hΩ, hval⟩ := ha
    have hp : Tendsto (fun k => (n k, Ω k)) atTop (tail ×ˢ atTop) := hn.prodMk hΩ
    have hc : Tendsto (fun k => (((n k : ℝ) / Ω k : ℝ) : EReal)) atTop (𝓝 L) := h.comp hp
    exact tendsto_nhds_unique ((continuous_coe_real_ereal.tendsto a).comp hval) hc
  constructor
  · intro h
    have hz := agree atTop 0 h ((density_joint_atTop_iff 0).2 le_rfl)
    have ho := agree atTop 1 h ((density_joint_atTop_iff 1).2 zero_le_one)
    have he := hz.trans ho.symm
    norm_num at he
  · intro h
    have hz := agree atBot 0 h ((density_joint_atBot_iff 0).2 le_rfl)
    have hm := agree atBot (-1) h ((density_joint_atBot_iff (-1)).2 (by norm_num))
    have he : (0 : ℝ) = -1 := EReal.coe_eq_coe_iff.mp (hz.trans hm.symm)
    norm_num at he

/-! ## Mean density in a symmetric charge window -/

/-- First moment of the finite window, after division by the common positive Bessel factor. -/
def firstWindow (φ : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ sectorWindow N, (j : ℂ) * phaseExp φ ^ j * normalized j x

def meanDensity (κ φ : ℝ) (N : ℕ) (Ω : ℝ) : ℂ :=
  firstWindow φ N (2 * κ * Ω) / ((Ω : ℂ) * phaseWeightedDen normalized φ N (2 * κ * Ω))

theorem meanDensity_eq_sector_ratio (κ φ : ℝ) (N : ℕ) (Ω : ℝ) :
    meanDensity κ φ N Ω =
      (∑ j ∈ sectorWindow N, (j : ℂ) * phaseExp φ ^ j *
        (Extensions.T001_92.sectorZ j (κ*Ω) : ℂ)) /
      ((Ω : ℂ) * ∑ j ∈ sectorWindow N, phaseExp φ ^ j *
        (Extensions.T001_92.sectorZ j (κ*Ω) : ℂ)) := by
  simp only [meanDensity, firstWindow, phaseWeightedDen, normalized, sectorZ_eq_besselI,
    mul_assoc 2 κ Ω, Complex.ofReal_div, ← mul_div_assoc, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (besselI_zero_pos _).ne') _ _

/-- For κ > 0 and each fixed cutoff, the denominator with the original sector weights is
nonzero at all sufficiently large Ω, including when its leading coefficient vanishes. -/
theorem sector_denominator_on_tail {κ : ℝ} (hk : 0 < κ) (φ : ℝ) (N : ℕ) :
    ∀ᶠ Ω : ℝ in atTop, (Ω : ℂ) * ∑ j ∈ sectorWindow N, phaseExp φ ^ j *
      (Extensions.T001_92.sectorZ j (κ*Ω) : ℂ) ≠ 0 := by
  filter_upwards [T001_103.defined_on_tail hk φ N] with Ω h
  simp only [phaseWeightedDen, normalized, mul_assoc 2 κ Ω, Complex.ofReal_div,
    ← mul_div_assoc, ← Finset.sum_div] at h
  simpa only [sectorZ_eq_besselI] using (div_ne_zero_iff.mp h).1

lemma firstWindow_limit (φ : ℝ) (N : ℕ) :
    Tendsto (firstWindow φ N) atTop (𝓝 (moment1 φ N)) := by
  unfold firstWindow moment1
  refine tendsto_finsetSum _ fun j _ => ?_
  simpa only [mul_one] using (normalized_asymptotic.tendsto_one j).const_mul
    ((j : ℂ) * phaseExp φ ^ j)

theorem mean_regular_window {κ φ : ℝ} {N : ℕ} (hk : 0 < κ) (h : phaseWindowSum φ N ≠ 0) :
    Tendsto (meanDensity κ φ N) atTop (𝓝 0) := by
  have inv : Tendsto (fun Ω : ℝ => (Ω : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ratio := ((firstWindow_limit φ N).div
    (phaseWeightedDen_tendsto_phaseWindowSum normalized_asymptotic φ N) h).comp (scale_tendsto hk)
  have lim := ratio.mul inv
  rw [mul_zero] at lim
  refine lim.congr fun Ω => ?_
  simp only [Function.comp_apply, Pi.div_apply, meanDensity]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem mean_cancelling_window {κ φ : ℝ} {N : ℕ} (hk : 0 < κ) (h : phaseWindowSum φ N = 0) :
    Tendsto (meanDensity κ φ N) atTop (𝓝 (4 * (κ : ℂ) * Complex.I * (Real.tan (φ / 2) : ℂ))) := by
  have hm := moment2_ne_zero_of_phaseWindowSum_eq_zero h
  have hd : -(1 / 2 : ℂ) * moment2 φ N ≠ 0 := mul_ne_zero (by norm_num) hm
  have lim := (((firstWindow_limit φ N).const_mul (2 * (κ : ℂ))).div
    (mul_phaseWeightedDen_tendsto_subDen normalized_asymptotic h) hd).comp (scale_tendsto hk)
  have hv : (2 * (κ : ℂ)) * moment1 φ N / (-(1/2 : ℂ) * moment2 φ N) =
      4 * (κ : ℂ) * Complex.I * (Real.tan (φ / 2) : ℂ) := by
    calc
      _ = -4 * (κ : ℂ) * (moment1 φ N / moment2 φ N) := by field_simp; ring
      _ = _ := by rw [moment1_div_moment2_eq_neg_I_tan h]; ring
  rw [hv] at lim
  refine lim.congr fun Ω => ?_
  simp only [Function.comp_apply, Pi.div_apply, meanDensity, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_assoc (2 * (κ : ℂ)) (Ω : ℂ), mul_div_mul_left _ _
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hk.ne'))]

/-- For κ > 0, cancellation at one cutoff gives two unbounded progressions of cutoffs
with different infinite-volume limits. -/
theorem mean_volume_first_iff {κ : ℝ} (hk : 0 < κ) (φ : ℝ) (L : ℂ) :
    IteratedLimit (meanDensity κ φ) atTop atTop L ↔ (∀ N, phaseWindowSum φ N ≠ 0) ∧ L = 0 := by
  constructor
  · intro hl
    have hall : ∀ N, phaseWindowSum φ N ≠ 0 := by
      intro M hM
      have hs : strictSum φ (M+1) = 0 := by rwa [strictSum_succ]
      have hzero : strictSum φ (0+1) ≠ 0 := by
        rw [strictSum_succ, phaseWindowSum_eq_zpow]
        simp [sectorWindow]
      have hreg := T001_103.along (v := 0) hl 0 M (fun k => by
        apply mean_regular_window hk
        rw [← strictSum_succ]
        exact mt (cancellation_repeats hs 0 k).mp hzero)
      have hcan := T001_103.along (v := 4 * (κ : ℂ) * Complex.I * (Real.tan (φ / 2) : ℂ))
        hl M M (fun k => by
          apply mean_cancelling_window hk
          rw [← strictSum_succ]
          exact (cancellation_repeats hs M k).mpr hs)
      have ht : (Real.tan (φ / 2) : ℂ) ≠ 0 := by
        intro ht
        apply one_sub_two_I_tan_ne_one hM
        rw [ht, mul_zero, sub_zero]
      exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr hk.ne')) Complex.I_ne_zero) ht) (hcan.symm.trans hreg)
    exact ⟨hall, T001_103.along hl 0 0 fun k => mean_regular_window hk (hall _)⟩
  · rintro ⟨hall, rfl⟩
    exact ⟨fun _ => 0, Eventually.of_forall fun N => mean_regular_window hk (hall N),
      tendsto_const_nhds⟩

/-- For κ > 0, taking Ω → +∞ first gives an iterated limit exactly when exp(iφ) is outside
the nontrivial roots of unity of odd order. The limit then equals zero. -/
theorem mean_volume_first_phase_iff {κ : ℝ} (hk : 0 < κ) (φ : ℝ) (L : ℂ) :
    IteratedLimit (meanDensity κ φ) atTop atTop L ↔
      (¬ ∃ N : ℕ, phaseExp φ ≠ 1 ∧ phaseExp φ ^ (2*N+1) = 1) ∧ L = 0 := by
  simp only [mean_volume_first_iff hk, ne_eq, phaseWindowSum_eq_zero_iff, not_exists]

/-! ## Removing the cutoff at fixed volume -/

lemma sector_sum (t φ : ℝ) :
    HasSum (fun j : ℤ => phaseExp φ ^ j * (T001_92.sectorZ j t : ℂ))
      (T001_103.partition t φ : ℂ) := by
  simpa only [(T001_103.full_sum t φ).tsum_eq] using T001_103.full_by_sector t φ

/-- For t > 0, shifting the two terms in the Bessel recurrence gives the first moment
of the same sector weights as the finite symmetric cutoff. -/
theorem first_sector_sum {t : ℝ} (ht : 0 < t) (φ : ℝ) :
    HasSum (fun j : ℤ => (j : ℂ) * phaseExp φ ^ j * (T001_92.sectorZ j t : ℂ))
      ((((2*t*Real.sin φ : ℝ) : ℂ) * Complex.I) * (T001_103.partition t φ : ℂ)) := by
  have shift (r : ℤ) :
      HasSum (fun j : ℤ => phaseExp φ ^ j * (T001_92.sectorZ (j-r) t : ℂ))
        (phaseExp φ ^ r * (T001_103.partition t φ : ℂ)) := by
    have hs := (sector_sum t φ).mul_left (phaseExp φ ^ r)
    apply ((Equiv.subRight r).hasSum_iff.mpr hs).congr_fun
    intro j
    simp only [Function.comp_apply, Equiv.subRight_apply]
    rw [← mul_assoc, ← zpow_add₀ (phaseExp_ne_zero φ), show r + (j-r) = j by abel]
  have hs := ((shift 1).sub (shift (-1))).mul_left (t : ℂ)
  simp only [zpow_one, zpow_neg_one, sub_neg_eq_add] at hs
  rw [← (T001_103.phase_values t φ).2]
  convert hs.congr_fun (g := fun j : ℤ => (j : ℂ) * phaseExp φ ^ j *
    (T001_92.sectorZ j t : ℂ)) (fun j => ?_) using 1
  · ring
  · have hr := T001_103.first_shift j ht
    simpa only [T001_92.sectorZ_eq_besselI, T001_103.kernel] using
      (show (j : ℂ) * phaseExp φ ^ j * T001_103.kernel j t =
          (t : ℂ) * (phaseExp φ ^ j * T001_103.kernel (j-1) t -
            phaseExp φ ^ j * T001_103.kernel (j+1) t) by
        linear_combination phaseExp φ ^ j * hr)

theorem cutoff_denominator_nonzero {κ Ω : ℝ} (hΩ : 0 < Ω) (φ : ℝ) :
    ∀ᶠ N in atTop, (Ω : ℂ) * ∑ j ∈ sectorWindow N,
      phaseExp φ ^ j * (T001_92.sectorZ j (κ*Ω) : ℂ) ≠ 0 := by
  have hd := (sector_sum (κ*Ω) φ).comp ChargeCutoff.windows_tendsto
  exact (hd.const_mul (Ω : ℂ)).eventually_ne (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr hΩ.ne') (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))

theorem cutoff_sector_ratio {κ Ω : ℝ} (hk : 0 < κ) (hΩ : 0 < Ω) (φ : ℝ) :
    Tendsto (fun N =>
      (∑ j ∈ sectorWindow N, (j : ℂ) * phaseExp φ ^ j * (T001_92.sectorZ j (κ*Ω) : ℂ)) /
      ((Ω : ℂ) * ∑ j ∈ sectorWindow N, phaseExp φ ^ j * (T001_92.sectorZ j (κ*Ω) : ℂ)))
      atTop (𝓝 (((2*κ*Real.sin φ : ℝ) : ℂ) * Complex.I)) := by
  have hd := (sector_sum (κ*Ω) φ).comp ChargeCutoff.windows_tendsto
  have hn := (first_sector_sum (mul_pos hk hΩ) φ).comp ChargeCutoff.windows_tendsto
  have hZ : (T001_103.partition (κ*Ω) φ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hv := Complex.ofReal_ne_zero.mpr hΩ.ne'
  have h := hn.div (hd.const_mul (Ω : ℂ)) (mul_ne_zero hv hZ)
  convert h using 1
  congr 1
  push_cast
  field_simp

/-- For κ > 0 and fixed Ω > 0, removing the symmetric cutoff gives 2iκ sin φ.
This value also gives the outer limit as Ω → +∞. -/
theorem mean_cutoff_first {κ : ℝ} (hk : 0 < κ) (φ : ℝ) :
    IteratedLimit (fun Ω N => meanDensity κ φ N Ω) atTop atTop
      (((2 * κ * Real.sin φ : ℝ) : ℂ) * Complex.I) := by
  refine ⟨fun _ => _, ?_, tendsto_const_nhds⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
  simpa only [meanDensity_eq_sector_ratio] using cutoff_sector_ratio hk hΩ φ

/-- At φ = π/2 every fixed charge has vanishing density as Ω → +∞. For κ > 0 the
dilute-gas mean tends to zero with volume first, and to 2iκ with cutoff first. -/
theorem quarter_turn_contrast {κ : ℝ} (hk : 0 < κ) :
    (∀ n : ℤ, Tendsto (fun Ω : ℝ => (n : ℝ) / Ω) atTop (𝓝 0)) ∧
    IteratedLimit (meanDensity κ (Real.pi / 2)) atTop atTop 0 ∧
    IteratedLimit (fun Ω N => meanDensity κ (Real.pi / 2) N Ω) atTop atTop
      ((2 * (κ : ℂ)) * Complex.I) ∧ (2 * (κ : ℂ)) * Complex.I ≠ 0 := by
  refine ⟨fun n => tendsto_id.const_div_atTop (n : ℝ), ?_, ?_,
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hk.ne')) Complex.I_ne_zero⟩
  · apply (mean_volume_first_iff hk _ 0).mpr
    refine ⟨fun N => ?_, rfl⟩
    convert phaseWindowSum_ne_zero_of_even_denom (1 : ℤ) (by decide : 0 < (4 : ℕ))
      (by decide) (by decide) N using 2
    push_cast
    ring
  · simpa only [Real.sin_pi_div_two, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      mean_cutoff_first hk (Real.pi / 2)

def density_volume_first_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_117.density_volume_first"
  kind := .claim
  source := winding_density_iterated_limit_zero_provenance.source
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def density_joint_iff_provenance : ProvenanceRecord :=
  { density_volume_first_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_117.density_joint_iff"
    kind := .extension }

def density_charge_first_extended_provenance : ProvenanceRecord :=
  { density_joint_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_117.density_charge_first_extended" }

def mean_volume_first_phase_iff_provenance : ProvenanceRecord :=
  { density_joint_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_117.mean_volume_first_phase_iff" }

def mean_cutoff_first_provenance : ProvenanceRecord :=
  { mean_volume_first_phase_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_117.mean_cutoff_first" }

end LeanHEP.Topics.StrongCP.Extensions.T001_117
