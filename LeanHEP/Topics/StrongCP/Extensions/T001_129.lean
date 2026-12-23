import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_79
import LeanHEP.Topics.StrongCP.Extensions.T001_115
import LeanHEP.Topics.StrongCP.Extensions.T001_118
import LeanHEP.Topics.StrongCP.Extensions.T001_119

/-!
# Signed mean densities and finite windows

We test the symmetric Bessel model against Ai:2024cnp (cpconservation.tex
L190–201) and Ai:2020ptm (CPlimits.tex L2224–2228 and L2050–2079).
The signed scale is a mathematical extension. We distinguish existence
of the actual iterated limits from analytic extension off their domain.
For the local quotient we compare both finite windows with the exact sum
for fixed finite families of shifts.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_129
noncomputable section

open LeanHEP

section Signed

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open T001_117

/-! ### Signed scales for the density and raw second moment

We use |j| ≤ N throughout (Ai:2024cnp#CLAIM-01, Ai:2020ptm#LIMIT-06).
The negative-scale extension uses signed weights. -/

lemma phase_add_pi (φ : ℝ) : phaseExp (φ + Real.pi) = phaseExp φ * (-1) := by
  unfold phaseExp
  rw [Complex.ofReal_add, mul_add, mul_comm Complex.I (Real.pi : ℂ),
    Complex.exp_add, Complex.exp_pi_mul_I]

lemma signed_sector (κ φ Ω : ℝ) (j : ℤ) :
    phaseExp φ ^ j * (T001_92.sectorZ j (κ*Ω) : ℂ) =
    phaseExp (φ + Real.pi) ^ j * (T001_92.sectorZ j (-κ*Ω) : ℂ) := by
  rw [phase_add_pi, mul_zpow, mul_assoc, T001_92.sectorZ_eq_besselI,
    T001_92.sectorZ_eq_besselI, ← T001_97.besselIC_ofReal, ← T001_97.besselIC_ofReal,
    ← T001_102.besselIC_neg_arg_zpow]
  simp [mul_neg, neg_mul]

lemma signed_den (κ φ Ω : ℝ) (N : ℕ) :
    (∑ j ∈ sectorWindow N, phaseExp φ ^ j * (T001_92.sectorZ j (κ*Ω) : ℂ)) =
    ∑ j ∈ sectorWindow N, phaseExp (φ + Real.pi) ^ j * (T001_92.sectorZ j (-κ*Ω) : ℂ) :=
  Finset.sum_congr rfl fun j _ => signed_sector κ φ Ω j

lemma mean_shift (κ φ : ℝ) : meanDensity κ φ = meanDensity (-κ) (φ + Real.pi) := by
  funext N Ω
  simp only [meanDensity_eq_sector_ratio, mul_assoc, signed_sector κ φ Ω]

lemma raw_shift (κ φ : ℝ) : T001_103.raw κ φ = T001_103.raw (-κ) (φ + Real.pi) := by
  funext N Ω
  simp only [T001_103.raw_eq_sector_ratio, mul_assoc, signed_sector κ φ Ω]

theorem zero_scale_weights (φ Ω : ℝ) (N : ℕ) :
    (∑ j ∈ sectorWindow N, phaseExp φ ^ j * (T001_92.sectorZ j (0*Ω) : ℂ)) = 1 ∧
    meanDensity 0 φ N Ω = 0 ∧ T001_103.raw 0 φ N Ω = 0 := by
  rw [meanDensity_eq_sector_ratio, T001_103.raw_eq_sector_ratio]
  simp [T001_92.sectorZ_eq_besselI, GenFun.besselI_at_zero, apply_ite Complex.ofReal, mul_ite, sectorWindow]

/-- For each fixed phase, cutoff and real scale the denominator is
eventually nonzero as Ω → ∞, even when the limiting phase sum cancels. -/
theorem signed_denominator_tail (κ φ : ℝ) (N : ℕ) :
    ∀ᶠ Ω : ℝ in atTop, (Ω : ℂ) * ∑ j ∈ sectorWindow N, phaseExp φ ^ j *
      (T001_92.sectorZ j (κ*Ω) : ℂ) ≠ 0 := by
  rcases lt_trichotomy κ 0 with hn | rfl | hp
  · simp_rw [signed_den κ φ]
    exact sector_denominator_on_tail (neg_pos.mpr hn) _ N
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
    rw [(zero_scale_weights φ Ω N).1, mul_one]
    exact Complex.ofReal_ne_zero.mpr hΩ.ne'
  · exact sector_denominator_on_tail hp φ N

/-- The fixed-window mean and second moment use φ+π when the scale is
negative. With zero scale neither moment has a cancellation correction. -/
theorem signed_fixed_limits (κ φ : ℝ) (N : ℕ) :
    let ψ := if κ < 0 then φ + Real.pi else φ
    Tendsto (meanDensity κ φ N) atTop
      (𝓝 (if phaseWindowSum ψ N = 0 then
        4 * (|κ| : ℝ) * Complex.I * (Real.tan (ψ / 2) : ℂ) else 0)) ∧
    Tendsto (T001_103.raw κ φ N) atTop
      (𝓝 (if phaseWindowSum ψ N = 0 then -4 * ↑|κ| else 0)) := by
  intro ψ
  have hp (k h : ℝ) (hk : 0 < k) := (T001_118.fixed_limits hk h N).2
  rcases lt_trichotomy κ 0 with hn | rfl | hk
  · simp only [ψ, ite_eq_left hn, mean_shift κ φ, raw_shift κ φ, abs_of_neg hn]
    split
    · exact (hp _ _ (neg_pos.mpr hn)).2 ‹_›
    · exact (hp _ _ (neg_pos.mpr hn)).1 ‹_›
  · have hm : meanDensity 0 φ N = fun _ => 0 :=
      funext fun Ω => (zero_scale_weights φ Ω N).2.1
    have hr : T001_103.raw 0 φ N = fun _ => 0 :=
      funext fun Ω => (zero_scale_weights φ Ω N).2.2
    simp [hm, hr]
  · simp only [ψ, ite_eq_right hk.not_gt, abs_of_pos hk]
    split
    · exact (hp _ _ hk).2 ‹_›
    · exact (hp _ _ hk).1 ‹_›

lemma signed_zero_iterated {f : ℕ → ℝ → ℂ} (hf : ∀ N Ω, f N Ω = 0) (L : ℂ) :
    IteratedLimit f atTop atTop L ↔ L = 0 := by
  have ht (N : ℕ) : Tendsto (f N) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun Ω => (hf N Ω).symm
  exact ⟨fun h => T001_103.along h 0 0 fun _ => ht _, fun h => h.symm ▸
    (show IteratedLimit f atTop atTop 0 from
      ⟨fun _ => 0, Eventually.of_forall ht, tendsto_const_nhds⟩)⟩

theorem mean_signed_volume_iff (κ φ : ℝ) (L : ℂ) :
    IteratedLimit (meanDensity κ φ) atTop atTop L ↔
      (κ = 0 ∨ ∀ N, phaseWindowSum (if κ < 0 then φ + Real.pi else φ) N ≠ 0) ∧ L = 0 := by
  rcases lt_trichotomy κ 0 with hn | rfl | hp
  · rw [mean_shift κ φ, mean_volume_first_iff (neg_pos.mpr hn)]
    simp [hn, hn.ne]
  · simpa using signed_zero_iterated (f := meanDensity 0 φ)
      (fun N Ω => (zero_scale_weights φ Ω N).2.1) L
  · rw [mean_volume_first_iff hp]
    simp [hp.not_gt, hp.ne']

theorem raw_signed_volume_iff (κ φ : ℝ) (L : ℂ) :
    IteratedLimit (T001_103.raw κ φ) atTop atTop L ↔
      (κ = 0 ∨ ∀ N, phaseWindowSum (if κ < 0 then φ + Real.pi else φ) N ≠ 0) ∧ L = 0 := by
  rcases lt_trichotomy κ 0 with hn | rfl | hp
  · rw [raw_shift κ φ, T001_103.volume_first_iff (neg_pos.mpr hn)]
    simp [hn, hn.ne]
  · simpa using signed_zero_iterated (f := T001_103.raw 0 φ)
      (fun N Ω => (zero_scale_weights φ Ω N).2.2) L
  · rw [T001_103.volume_first_iff hp]
    simp [hp.not_gt, hp.ne']

theorem mean_signed_cutoff_fixed (κ φ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    Tendsto (fun N => meanDensity κ φ N Ω) atTop
      (𝓝 (((2 * κ * Real.sin φ : ℝ) : ℂ) * Complex.I)) := by
  rcases lt_trichotomy κ 0 with hn | rfl | hp
  · rw [mean_shift κ φ]
    simpa only [meanDensity_eq_sector_ratio, Real.sin_add_pi, mul_neg, neg_mul, neg_neg] using
      cutoff_sector_ratio (neg_pos.mpr hn) hΩ (φ + Real.pi)
  · simp only [mul_zero, zero_mul, Complex.ofReal_zero]
    exact tendsto_const_nhds.congr fun N => (zero_scale_weights φ Ω N).2.1.symm
  · simpa only [meanDensity_eq_sector_ratio] using cutoff_sector_ratio hp hΩ φ

theorem mean_signed_cutoff (κ φ : ℝ) :
    IteratedLimit (fun Ω N => meanDensity κ φ N Ω) atTop atTop
      (((2 * κ * Real.sin φ : ℝ) : ℂ) * Complex.I) :=
  ⟨fun _ => _, (eventually_gt_atTop 0).mono fun _ h => mean_signed_cutoff_fixed κ φ h,
    tendsto_const_nhds⟩

theorem mean_signed_cutoff_iff (κ φ : ℝ) (L : ℂ) :
    IteratedLimit (fun Ω N => meanDensity κ φ N Ω) atTop atTop L ↔
      L = ((2 * κ * Real.sin φ : ℝ) : ℂ) * Complex.I := by
  constructor
  · rintro ⟨g, hg, hL⟩
    refine tendsto_nhds_unique hL (tendsto_const_nhds.congr' ?_)
    filter_upwards [hg, eventually_gt_atTop 0] with Ω h hΩ
    exact tendsto_nhds_unique (mean_signed_cutoff_fixed κ φ hΩ) h
  · rintro rfl
    exact mean_signed_cutoff κ φ

lemma real_phase_regular {φ : ℝ} (h : Real.sin φ = 0) (N : ℕ) :
    phaseWindowSum φ N ≠ 0 := by
  have hc : Real.cos φ = 1 ∨ Real.cos φ = -1 := by
    have := Real.sin_sq_add_cos_sq φ
    rw [h] at this
    apply sq_eq_one_iff.mp
    linarith
  have hw : phaseExp φ = 1 ∨ phaseExp φ = -1 := by
    unfold phaseExp
    rw [mul_comm, Complex.exp_ofReal_mul_I, h]
    rcases hc with h1 | h1 <;> simp [h1]
  rw [ne_eq, phaseWindowSum_eq_zero_iff]
  rcases hw with h1 | h1
  · simp [h1]
  · norm_num [h1, pow_add, pow_mul]

/-- Every individual integer charge has vanishing density at large volume.
The cutoff-first mean shares this value exactly at zero scale or integer
multiples of π. Volume first shares it throughout its domain of existence. -/
theorem signed_density_comparison (κ φ : ℝ) (j : ℤ) :
    Tendsto (fun Ω : ℝ => (j : ℝ) / Ω) atTop (𝓝 0) ∧
    (IteratedLimit (meanDensity κ φ) atTop atTop 0 ↔
      κ = 0 ∨ ∀ N, phaseWindowSum (if κ < 0 then φ + Real.pi else φ) N ≠ 0) ∧
    (IteratedLimit (fun Ω N => meanDensity κ φ N Ω) atTop atTop 0 ↔
      κ = 0 ∨ ∃ p : ℤ, (p : ℝ) * Real.pi = φ) := by
  refine ⟨tendsto_id.const_div_atTop _, by simp [mean_signed_volume_iff], ?_⟩
  rw [mean_signed_cutoff_iff, eq_comm]
  rw [mul_eq_zero, Complex.ofReal_eq_zero, mul_eq_zero, mul_eq_zero, Real.sin_eq_zero_iff]
  simp [Complex.I_ne_zero]

theorem signed_commute_iff (κ φ : ℝ) (L : ℂ) :
    LimitsCommuteAt (meanDensity κ φ) atTop atTop L ↔
      (κ = 0 ∨ ∃ p : ℤ, (p : ℝ) * Real.pi = φ) ∧ L = 0 := by
  have h := (signed_density_comparison κ φ 0).2
  constructor
  · rintro ⟨hv, hc⟩
    obtain ⟨_, rfl⟩ := (mean_signed_volume_iff κ φ L).mp hv
    exact ⟨h.2.mp hc, rfl⟩
  · rintro ⟨ha, rfl⟩
    refine ⟨h.1.mpr ?_, h.2.mpr ha⟩
    rcases ha with hz | hp
    · exact .inl hz
    · right
      apply real_phase_regular
      split
      · rw [Real.sin_add_pi, Real.sin_eq_zero_iff.mpr hp, neg_zero]
      · exact Real.sin_eq_zero_iff.mpr hp

/-- At the unshifted reference angle volume first always gives zero, even
for negative scale, whose effective angle π never cancels. -/
theorem signed_reference_volume (κ : ℝ) :
    IteratedLimit (T001_103.raw κ 0) atTop atTop 0 := by
  refine (raw_signed_volume_iff κ 0 0).mpr ⟨.inr ?_, rfl⟩
  apply real_phase_regular
  split <;> simp

lemma signed_second_series (t : ℝ) :
    HasSum (fun j : ℤ => (j : ℂ)^2 * phaseExp 0 ^ j * (T001_92.sectorZ j t : ℂ))
      (2 * (t : ℂ) * (T001_103.partition t 0 : ℂ)) := by
  have first (j : ℤ) : (j : ℂ) * T001_103.kernel j t =
      (t : ℂ) * (T001_103.kernel (j-1) t - T001_103.kernel (j+1) t) := by
    have hr : (j : ℝ) * besselI j (2*t) =
        t * (besselI (j-1) (2*t) - besselI (j+1) (2*t)) := by
      unfold besselI
      rw [← mul_div_assoc, coeff_recurrence, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
        ← sub_div, mul_div_assoc]
    unfold T001_103.kernel
    exact_mod_cast hr
  have shift (r : ℤ) : HasSum (fun j : ℤ => T001_103.kernel (j+r) t)
      (T001_103.partition t 0 : ℂ) := by
    simpa [Function.comp_def, phaseExp, T001_92.sectorZ_eq_besselI, T001_103.kernel] using
      (Equiv.addRight r).hasSum_iff.mpr (sector_sum t 0)
  have hs := (((shift (-1)).add (shift 1)).mul_left (t : ℂ)).add
    ((((shift (-2)).sub ((shift 0).mul_left 2)).add (shift 2)).mul_left ((t : ℂ)^2))
  convert hs.congr_fun (g := fun j : ℤ => (j : ℂ)^2 * phaseExp 0 ^ j *
    (T001_92.sectorZ j t : ℂ)) (fun j => ?_) using 1
  · ring
  · have hm := first (j-1)
    have hp := first (j+1)
    rw [show j-1-1 = j-2 by omega, sub_add_cancel] at hm
    rw [show j+1+1 = j+2 by omega, add_sub_cancel_right] at hp
    push_cast at hm hp
    rw [T001_92.sectorZ_eq_besselI, ← T001_103.kernel, show phaseExp 0 = 1 by simp [phaseExp],
      one_zpow, mul_one, add_zero, ← sub_eq_add_neg, ← sub_eq_add_neg]
    linear_combination (j : ℂ) * first j + (t : ℂ) * hm - (t : ℂ) * hp

theorem signed_cutoff_coefficient (κ : ℝ) {Ω : ℝ} (hv : 0 < Ω) :
    Tendsto (fun N => T001_103.raw κ 0 N Ω) atTop (𝓝 (2 * (κ : ℂ))) := by
  have hd := (sector_sum (κ*Ω) 0).comp ChargeCutoff.windows_tendsto
  have hn := (signed_second_series (κ*Ω)).comp ChargeCutoff.windows_tendsto
  have hZ : (T001_103.partition (κ*Ω) 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hΩ := Complex.ofReal_ne_zero.mpr hv.ne'
  simp only [T001_103.raw_eq_sector_ratio]
  convert hn.div (hd.const_mul (Ω : ℂ)) (mul_ne_zero hΩ hZ) using 1
  congr 1
  push_cast
  field_simp

theorem signed_cutoff_response (κ h : ℝ) :
    IteratedLimit (fun Ω N => meanDensity κ h N Ω) atTop atTop
      (((2*κ*Real.sin h : ℝ) : ℂ) * Complex.I) ∧
    IteratedLimit (fun Ω N => T001_103.raw κ 0 N Ω) atTop atTop (2 * (κ : ℂ)) :=
  ⟨mean_signed_cutoff κ h, fun _ => 2 * (κ : ℂ),
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hv => signed_cutoff_coefficient κ hv,
    tendsto_const_nhds⟩

end Signed

section Zeros
open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.SubleadingRootOfUnity
open LeanHEP.Topics.StrongCP.RotorJointNonInteger
open T001_118 T001_92

/-! ### Finite-cutoff denominators (Ai:2020ptm#LIMIT-06, CPlimits.tex L2228)

At each fixed positive scale and cutoff a neighbourhood of h = 0 works
for every positive volume. With both cutoff and volume free the exact
denominator has zeros at arbitrarily small positive angles. -/

lemma cosineSum_at_zero_pos {t : ℝ} (ht : 0 < t) (N : ℕ) :
    0 < cosineSum t 0 N := by
  unfold cosineSum
  refine Finset.sum_pos (fun j _ => ?_) ⟨0, by simp [sectorWindow]⟩
  simpa using weight_pos ht j

theorem fixed_cutoff_zero_free {κ : ℝ} (hk : 0 < κ) (N : ℕ) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ Ω : ℝ, 0 < Ω →
      (Ω : ℂ) * ∑ j ∈ sectorWindow N, phaseExp h ^ j * (sectorZ j (κ*Ω) : ℂ) ≠ 0 := by
  have hc : ∀ᶠ h : ℝ in 𝓝 0, ∀ j ∈ sectorWindow N, 0 < Real.cos (j * h) := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    have ht : Continuous (fun h : ℝ => Real.cos (j * h)) := by fun_prop
    exact (ht.tendsto 0).eventually_const_lt (by simp)
  filter_upwards [hc] with h hh Ω hΩ
  rw [window_cosine]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hΩ.ne') (Complex.ofReal_ne_zero.mpr ?_)
  exact (Finset.sum_pos (fun j hj => mul_pos (hh j hj) (weight_pos (mul_pos hk hΩ) j))
    ⟨0, by simp [sectorWindow]⟩).ne'

lemma cosineSum_scaled_limit {κ : ℝ} (hk : 0 < κ) (h : ℝ) (N : ℕ) :
    Tendsto (fun Ω => cosineSum (κ*Ω) h N / besselI 0 (2*(κ*Ω))) atTop
      (𝓝 (phaseWindowSum h N).re) := by
  have hl := (phaseWeightedDen_tendsto_phaseWindowSum normalized_asymptotic h N).comp
    (scale_tendsto hk)
  refine ((Complex.continuous_re.tendsto _).comp hl).congr fun Ω => ?_
  simp only [Function.comp_apply, phaseWeightedDen, normalized, mul_assoc 2 κ Ω,
    Complex.ofReal_div, ← mul_div_assoc, ← Finset.sum_div]
  have hw := window_cosine (κ*Ω) h N
  simp only [sectorZ_eq_besselI] at hw
  rw [hw, ← Complex.ofReal_div, Complex.ofReal_re]

/-- For N > 0 the Dirichlet numerator is −1 at 3π/(2N+1). -/
lemma negative_lobe {N : ℕ} (hN : 0 < N) :
    (phaseWindowSum (3 * Real.pi / (2 * N + 1)) N).re < 0 := by
  let t : ℝ := 3 / (2 * (2 * N + 1))
  have ht : 0 < t := by unfold t; positivity
  have hu : t < 1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity)]
    linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hs : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (mul_lt_of_lt_one_right Real.pi_pos hu)
  rw [show (3 * Real.pi / (2 * N + 1) : ℝ) = 2 * Real.pi * t by unfold t; field_simp,
    phaseWindowSum_eq_dirichletK t hs.ne', Complex.ofReal_re, dirichletK]
  push_cast
  rw [show Real.pi * t * (2 * N + 1) = Real.pi / 2 + Real.pi by
    unfold t
    field_simp
    ring, Real.sin_add_pi, Real.sin_pi_div_two]
  exact div_neg_of_neg_of_pos (by norm_num) hs

theorem finite_cutoff_zero {κ : ℝ} (hk : 0 < κ) {N : ℕ} (hN : 0 < N) :
    ∀ᶠ Ω : ℝ in atTop, ∃ h ∈ Set.Ioo 0 (3 * Real.pi / (2 * N + 1)),
      (∑ j ∈ sectorWindow N, phaseExp h ^ j * (sectorZ j (κ*Ω) : ℂ)) = 0 := by
  have hn := (cosineSum_scaled_limit hk _ N).eventually_lt_const (negative_lobe hN)
  filter_upwards [hn, eventually_gt_atTop 0] with Ω hneg hΩ
  have hc : Continuous (fun h => cosineSum (κ * Ω) h N) := by unfold cosineSum; fun_prop
  have hp := besselI_zero_pos (2*(κ*Ω))
  have he := (div_lt_iff₀ hp).mp hneg
  rw [zero_mul] at he
  obtain ⟨h, hh, hv⟩ := intermediate_value_Ioo' (by positivity :
    (0 : ℝ) ≤ 3 * Real.pi / (2 * N + 1)) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨he, cosineSum_at_zero_pos (mul_pos hk hΩ) N⟩)
  exact ⟨h, hh, by rw [window_cosine, Complex.ofReal_eq_zero]; exact hv⟩

/-- For κ > 0, the neighbourhood uniform over all cutoffs at fixed
volume cannot be chosen uniformly over positive volumes. Every small
positive interval (0, ε) contains a zero for every sufficiently large
cutoff and then every sufficiently large volume. The angle may vary. -/
theorem finite_cutoff_zero_near {κ : ℝ} (hk : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ Ω : ℝ in atTop, ∃ h ∈ Set.Ioo 0 ε,
      (Ω : ℂ) * ∑ j ∈ sectorWindow N, phaseExp h ^ j * (sectorZ j (κ*Ω) : ℂ) = 0 := by
  have ht : Tendsto (fun N : ℕ => 3 * Real.pi / (2 * N + 1)) atTop (𝓝 (0 : ℝ)) := by
    have hu := (moving_angles.1.mono_right nhdsWithin_le_nhds).const_mul ((3 : ℝ) / 2)
    rw [mul_zero] at hu
    exact hu.congr fun N => by unfold movingAngle; ring
  filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop 0] with N hlt hN
  filter_upwards [finite_cutoff_zero hk hN] with Ω hw
  obtain ⟨h, ⟨ha, hb⟩, he⟩ := hw
  exact ⟨h, ⟨ha, hb.trans hlt⟩, by rw [he, mul_zero]⟩

/-- For κ > 0 the three-term denominator vanishes at π for some
positive volume. This equality precedes division. -/
theorem three_terms_zero_pi {κ : ℝ} (hk : 0 < κ) :
    ∃ Ω : ℝ, 0 < Ω ∧
      (∑ j ∈ sectorWindow 1, phaseExp Real.pi ^ j * (sectorZ j (κ*Ω) : ℂ)) = 0 := by
  have hc : Continuous (fun Ω => cosineSum (κ * Ω) Real.pi 1) := by
    have hi (j : ℤ) : Continuous (besselI j) :=
      continuous_iff_continuousAt.mpr fun x => (besselI_deriv j x).continuousAt
    unfold cosineSum
    simp_rw [sectorZ_eq_besselI]
    fun_prop
  have h0 : 0 < cosineSum (κ * 0) Real.pi 1 := by
    simp only [cosineSum, sectorZ_eq_besselI, mul_zero, GenFun.besselI_at_zero]
    rw [Finset.sum_eq_single_of_mem 0 (by simp [sectorWindow])]
    · simp
    · intro j _ hj
      simp [hj]
  have hl : (phaseWindowSum Real.pi 1).re < 0 := by
    have hn := negative_lobe (show 0 < (1 : ℕ) by decide)
    rw [Nat.cast_one, show 3 * Real.pi / (2 * 1 + 1) = Real.pi by ring] at hn
    exact hn
  obtain ⟨v, hneg, hv⟩ := (((cosineSum_scaled_limit hk _ 1).eventually_lt_const hl).and
    (eventually_gt_atTop 0)).exists
  have he := (div_lt_iff₀ (besselI_zero_pos (2*(κ*v)))).mp hneg
  rw [zero_mul] at he
  obtain ⟨Ω, hΩ, hw⟩ := intermediate_value_Ioo' hv.le hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨he, h0⟩)
  exact ⟨Ω, hΩ.1, by rw [window_cosine, Complex.ofReal_eq_zero]; exact hw⟩

/-- For κ < 0 and N = 1 the denominator can vanish at h = 0. -/
theorem negative_scale_zero {κ : ℝ} (hk : κ < 0) :
    ∃ Ω : ℝ, 0 < Ω ∧
      (∑ j ∈ sectorWindow 1, phaseExp 0 ^ j * (sectorZ j (κ*Ω) : ℂ)) = 0 := by
  obtain ⟨Ω, hp, hw⟩ := three_terms_zero_pi (neg_pos.mpr hk)
  exact ⟨Ω, hp, by rw [signed_den, zero_add]; exact hw⟩

/-- For N = 1 and κ > 0 each sufficiently large volume admits an
interior denominator zero with nonzero first numerator. Lean returns
zero by totalized division. The normalized mean is undefined there. -/
theorem three_terms_nonzero_numerator {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ Ω : ℝ in atTop, ∃ h ∈ Set.Ioo 0 Real.pi,
      (∑ j ∈ sectorWindow 1, phaseExp h ^ j * (sectorZ j (κ*Ω) : ℂ)) = 0 ∧
      (∑ j ∈ sectorWindow 1, (j : ℂ) * phaseExp h ^ j * (sectorZ j (κ*Ω) : ℂ)) ≠ 0 ∧
      T001_117.meanDensity κ h 1 Ω = 0 := by
  have hw := finite_cutoff_zero hk (show 0 < (1 : ℕ) by decide)
  rw [Nat.cast_one, show 3 * Real.pi / (2 * 1 + 1) = Real.pi by ring] at hw
  filter_upwards [hw, eventually_gt_atTop 0] with Ω hw hΩ
  obtain ⟨h, hh, hd⟩ := hw
  refine ⟨h, hh, hd, ?_, by rw [T001_117.meanDensity_eq_sector_ratio, hd, mul_zero, div_zero]⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hh.1 hh.2
  have hpos : 0 < sineMoment (κ*Ω) h 1 := by
    refine Finset.sum_pos' (fun j hj => ?_) ⟨1, by simp [sectorWindow], ?_⟩
    · refine mul_nonneg ?_ (weight_pos (mul_pos hk hΩ) j).le
      simp only [sectorWindow, Finset.mem_Icc] at hj
      rcases (show j = -1 ∨ j = 0 ∨ j = 1 by omega) with rfl | rfl | rfl <;>
        simp [Real.sin_neg, hs.le]
    · simpa only [Int.cast_one, one_mul] using mul_pos hs (weight_pos (mul_pos hk hΩ) 1)
  rw [window_sine]
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- The first numerator vanishes at h = 0 and π, including at the
denominator zeros from the two fixed-angle examples. -/
lemma endpoint_numerator_zero (t : ℝ) (N : ℕ) {h : ℝ} (hh : h = 0 ∨ h = Real.pi) :
    (∑ j ∈ sectorWindow N, (j : ℂ) * phaseExp h ^ j * (sectorZ j t : ℂ)) = 0 := by
  rw [window_sine, sineMoment]
  rcases hh with rfl | rfl <;> simp [Real.sin_int_mul_pi]

end Zeros

section Analytic

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open T001_117 T001_118

/-! ### The analytic full-sum value and the domain of volume-first limits -/

theorem mean_signed_odd_iff (κ φ : ℝ) (L : ℂ) :
    let ψ := if κ < 0 then φ + Real.pi else φ
    IteratedLimit (meanDensity κ φ) atTop atTop L ↔
      (κ = 0 ∨ ¬∃ N : ℕ, phaseExp ψ ≠ 1 ∧ phaseExp ψ ^ (2*N+1) = 1) ∧ L = 0 := by
  intro ψ
  rw [mean_signed_volume_iff]
  simp only [ψ, ne_eq, phaseWindowSum_eq_zero_iff, not_exists]

/-- At every real scale the cutoff-first values are real analytic in the
angle. The formula is global, including the zero scale. -/
theorem mean_cutoff_analytic (κ : ℝ) :
    AnalyticOnNhd ℝ (fun φ => ((2 * κ * Real.sin φ : ℝ) : ℂ) * Complex.I) Set.univ ∧
    ∀ φ : ℝ, IteratedLimit (fun Ω N => meanDensity κ φ N Ω) atTop atTop
      (((2 * κ * Real.sin φ : ℝ) : ℂ) * Complex.I) := by
  refine ⟨fun φ _ => ?_, mean_signed_cutoff κ⟩
  have ha : AnalyticAt ℝ (fun x : ℝ => 2 * κ * Real.sin x) φ :=
    (analyticAt_const (v := 2 * κ)).mul Real.analyticAt_sin
  exact ((Complex.ofRealCLM.analyticAt _).comp ha).mul (analyticAt_const (v := Complex.I))

/-- The constant zero function extends the existing volume-first values
real analytically. Existence of the original limits is a separate issue. -/
theorem mean_volume_extension (κ : ℝ) :
    AnalyticOnNhd ℝ (fun _ : ℝ => (0 : ℂ)) Set.univ ∧
    ∀ (φ : ℝ) (L : ℂ), IteratedLimit (meanDensity κ φ) atTop atTop L → L = 0 :=
  ⟨fun _ _ => analyticAt_const, fun φ L h => ((mean_signed_volume_iff κ φ L).mp h).2⟩

/-- For N > 0, at least one of any two consecutive grid points with
spacing 2π/(2N+1) has nontrivial phase. Thus every angle has cancelling windows
arbitrarily close on its right. -/
lemma cancellation_right (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ Set.Ioo φ (φ + ε), ∃ N : ℕ, phaseWindowSum ψ N = 0 := by
  have ht := tendsto_nhdsWithin_iff.mp moving_angles.1
  obtain ⟨N, hN, hp⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.1.eventually_lt_const (half_pos hε))).exists
  let h := movingAngle N
  have hh : 0 < h := by unfold h movingAngle; positivity
  have hh' : h < ε / 2 := hp
  have hg := (phaseWindowSum_eq_zero_iff _ _).mp (moving_cancellation hN)
  let k := ⌊φ / h⌋ + 1
  have hk : φ < (k : ℝ) * h := by
    rw [← div_lt_iff₀ hh]
    simp [k]
  have hk' : (k : ℝ) * h ≤ φ + h := by
    have hu := (le_div_iff₀ hh).mp (Int.floor_le (φ / h))
    unfold k
    push_cast
    linarith
  have hgrid (j : ℤ) (hj : phaseExp ((j : ℝ) * h) ≠ 1) :
      phaseWindowSum ((j : ℝ) * h) N = 0 := by
    refine (phaseWindowSum_eq_zero_iff _ _).mpr ⟨hj, ?_⟩
    refine (phaseExp_pow_eq_one_iff _ _).mpr ⟨j, ?_⟩
    have hm : ((2 * N + 1 : ℕ) : ℝ) * h = 2 * Real.pi := by
      unfold h movingAngle
      push_cast
      exact mul_div_cancel₀ _ (by positivity)
    rw [mul_left_comm, hm, mul_comm]
  by_cases h1 : phaseExp ((k : ℝ) * h) = 1
  · have h2 : phaseExp (((k+1 : ℤ) : ℝ) * h) = phaseExp ((k : ℝ) * h) * phaseExp h := by
      unfold phaseExp
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [h1, one_mul] at h2
    refine ⟨_, ⟨?_, ?_⟩, N, hgrid (k+1) (by rw [h2]; exact hg.1)⟩ <;> push_cast <;> linarith
  · exact ⟨_, ⟨hk, by linarith⟩, N, hgrid k h1⟩

/-- At nonzero scale, every right interval contains an angle where the
volume-first iterated mean is undefined. -/
theorem mean_volume_gap {κ : ℝ} (hk : κ ≠ 0) (φ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ ∈ Set.Ioo φ (φ + ε), ¬∃ L, IteratedLimit (meanDensity κ ψ) atTop atTop L := by
  let δ := if κ < 0 then Real.pi else 0
  obtain ⟨x, ⟨hl, hr⟩, N, hz⟩ := cancellation_right (φ + δ) hε
  refine ⟨x - δ, ⟨by linarith, by linarith⟩, ?_⟩
  rintro ⟨L, h⟩
  have he := (((mean_signed_volume_iff κ (x - δ) L).mp h).1.resolve_left hk) N
  apply he
  by_cases hn : κ < 0 <;> simpa [δ, hn] using hz

theorem mean_volume_neighborhood_iff (κ φ : ℝ) :
    (∀ᶠ ψ in 𝓝 φ, ∃ L, IteratedLimit (meanDensity κ ψ) atTop atTop L) ↔ κ = 0 := by
  constructor
  · intro h
    by_contra hk
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h
    obtain ⟨ψ, ⟨hl, hr⟩, hgap⟩ := mean_volume_gap hk φ hε
    exact hgap (hb (y := ψ) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hl)]; linarith))
  · rintro rfl
    exact Eventually.of_forall fun ψ => ⟨0, (mean_signed_volume_iff 0 ψ 0).mpr ⟨.inl rfl, rfl⟩⟩

theorem mean_volume_analytic_iff (κ φ : ℝ) :
    (∃ f : ℝ → ℂ, AnalyticAt ℝ f φ ∧
      ∀ᶠ ψ in 𝓝 φ, IteratedLimit (meanDensity κ ψ) atTop atTop (f ψ)) ↔ κ = 0 := by
  constructor
  · rintro ⟨f, _, hf⟩
    exact (mean_volume_neighborhood_iff κ φ).mp (hf.mono fun ψ h => ⟨f ψ, h⟩)
  · rintro rfl
    exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun ψ =>
      (mean_signed_volume_iff 0 ψ 0).mpr ⟨.inl rfl, rfl⟩⟩

end Analytic

section Scale

open Filter Topology
open T001_119 T001_93

variable {ι : Type*}

/-! ### The flattened window and the direct ratio (Ai:2020ptm, CPlimits.tex L2050–2079)

The flattened sum depends on the interior scale and the cutoff. The
exterior scale and total index enter only when comparing with the exact
ratio. The estimates here concern fixed finite families of shifts. -/

theorem flat_mass_tendsto {a : ℕ → ℝ} {M : ℕ → ℕ}
    (ha : ∀ n, 0 < a n) (hM : Tendsto M atTop atTop)
    (ht : Tendsto (fun n => a n / ((M n : ℝ) + 1)^2) atTop (𝓝 0)) (j : ℤ) :
    Tendsto (fun n => flat (a n) (M n) j) atTop (𝓝 1) := by
  have hm : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hm2 : Tendsto (fun n => ((M n : ℝ) + 1)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ 1 hm)
  have hc := (ht.const_mul 4).add (hm2.const_div_atTop (2 * (j : ℝ)^2))
  rw [mul_zero, zero_add] at hc
  have hcost : Tendsto (fun n => tailCost (a n) (M n) j) atTop (𝓝 0) :=
    hc.congr fun n => by unfold tailCost; ring
  have hlo := hcost.const_sub 1
  rw [sub_zero] at hlo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n => (window_mass (ha n) (M n) j).1) (fun n => (window_mass (ha n) (M n) j).2)

theorem flat_approx_tendsto (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ)
    (c : ℂ) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hM : Tendsto M atTop atTop)
    (ht : Tendsto (fun n => a n / ((M n : ℝ) + 1)^2) atTop (𝓝 0)) :
    Tendsto (fun n => approxRatio false s B m c (d n) (a n) (b n) (M n))
      atTop (𝓝 (∑ r ∈ s, B r * c ^ m r)) := by
  refine tendsto_finsetSum _ fun r _ => ?_
  have hw := (flat_mass_tendsto ha hM ht (m r)).div (flat_mass_tendsto ha hM ht 0) one_ne_zero
  rw [div_one] at hw
  simpa only [retained, Bool.false_eq_true, ite_false, Function.comp_def, Pi.div_apply,
    Complex.ofReal_one, mul_one] using
    ((Complex.continuous_ofReal.tendsto 1).comp hw).const_mul (B r * c ^ m r)

/-- For positive scales a,b the tail conditions M → ∞ and
a/(M+1)² → 0 together with X = a+b → ∞ and |d|/X → 0 suffice for
the flattened approximation to approach the exact quotient. -/
theorem flat_error_tendsto (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ)
    (c : ℂ) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hM : Tendsto M atTop atTop)
    (ht : Tendsto (fun n => a n / ((M n : ℝ) + 1)^2) atTop (𝓝 0))
    (hX : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0)) :
    Tendsto (fun n => approxRatio false s B m c (d n) (a n) (b n) (M n) -
      localRatio s B m c (d n) (a n) (b n)) atTop (𝓝 0) := by
  have h := flat_approx_tendsto s B m c (d := d) (b := b) ha hM ht
  simpa only [sub_self] using h.sub
    (localRatio_tendsto_C s B m c (d := d) (x1 := a) (x2 := b)
      (fun n => add_pos (ha n) (hb n)) hX hd)

/-- For a,b > 0, c = 1, shifts −1 and 1 and coefficients 1 and −1,
the leading sum and flattened approximation vanish. For d ≠ 0, even an
arbitrary finite multiple of the modulus of that sum fails to bound
the absolute error. No division by the zero leading sum is used. -/
theorem no_relative_error_at_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (M : ℕ) {d : ℤ} (hd : d ≠ 0) :
    let s := (Finset.univ : Finset (Fin 2))
    let B : Fin 2 → ℂ := ![1, -1]
    let m : Fin 2 → ℤ := ![-1, 1]
    let C := ∑ r ∈ s, B r * (1 : ℂ) ^ m r
    let A := approxRatio false s B m 1 d a b M
    let R := localRatio s B m 1 d a b
    C = 0 ∧ A = 0 ∧ R = ↑((d : ℝ) / (a+b)) ∧ ∀ K : ℝ, K * ‖C‖ < ‖A - R‖ := by
  intro s B m C A R
  have hC : C = 0 := by simp [C, s, B, Fin.sum_univ_two]
  have hA : A = 0 := by
    simp [A, approxRatio, retained, s, B, m, Fin.sum_univ_two, flat_reflection]
  have hR : R = ↑((d : ℝ) / (a+b)) := (cancelling_shifts ha hb M d).2
  refine ⟨hC, hA, hR, fun K => ?_⟩
  rw [hC, hA, hR, norm_zero, mul_zero, zero_sub, norm_neg, norm_pos_iff, Complex.ofReal_ne_zero]
  exact div_ne_zero (by exact_mod_cast hd) (add_pos ha hb).ne'

/-! ### Comparing the sufficient window bound with the direct criterion
(Ai:2020ptm, CPlimits.tex L2069)

These equivalences concern decay of the bound `indexCost`. They impose
no necessity claim on the error of either quotient. -/

variable {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}

/-- For b > 0, the index cost tends to zero iff u²/b tends to zero
when 0 ≤ u ≤ |d| + M ≤ 2u on a tail. -/
lemma indexCost_comparison (hb : ∀ n, 0 < b n) {u : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ |(d n : ℝ)| + M n ∧ |(d n : ℝ)| + M n ≤ 2 * u n) :
    Tendsto (fun n => indexCost (b n) (M n) (d n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (u n)^2 / b n) atTop (𝓝 0) := by
  constructor
  · intro h
    refine squeeze_zero' (.of_forall fun n => div_nonneg (sq_nonneg _) (hb n).le) ?_ h
    filter_upwards [hu] with n hn
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hn.1 hn.2.1 2) (hb n).le
  · intro h
    have hh := h.const_mul 4
    rw [mul_zero] at hh
    refine squeeze_zero' (.of_forall fun n => div_nonneg (sq_nonneg _) (hb n).le) ?_ hh
    filter_upwards [hu] with n hn
    rw [indexCost, ← mul_div_assoc, show (4 : ℝ) * (u n)^2 = (2 * u n)^2 by ring]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hn.1.trans hn.2.1) hn.2.2 2) (hb n).le

theorem indexCost_inside_iff (hb : ∀ n, 0 < b n)
    (hin : ∀ᶠ n in atTop, |(d n : ℝ)| < M n) :
    Tendsto (fun n => indexCost (b n) (M n) (d n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (M n : ℝ)^2 / b n) atTop (𝓝 0) := by
  apply indexCost_comparison (u := fun n => (M n : ℝ)) hb
  filter_upwards [hin] with n hn
  exact ⟨by positivity, le_add_of_nonneg_left (abs_nonneg _), by linarith⟩

theorem indexCost_outside_iff (hb : ∀ n, 0 < b n)
    (hout : ∀ᶠ n in atTop, (M n : ℝ) ≤ |(d n : ℝ)|) :
    Tendsto (fun n => indexCost (b n) (M n) (d n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (d n : ℝ)^2 / b n) atTop (𝓝 0) := by
  simp_rw [← sq_abs (d _ : ℝ)]
  apply indexCost_comparison (u := fun n => |(d n : ℝ)|) hb
  filter_upwards [hout] with n hn
  exact ⟨abs_nonneg _, le_add_of_nonneg_right (by positivity), by linarith⟩

/-- For positive a,b with M/a tending to a positive constant and
|d| < M eventually, the index cost tends to zero iff a²/b does. -/
theorem indexCost_proportional_iff (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hin : ∀ᶠ n in atTop, |(d n : ℝ)| < M n) {A : ℝ} (hA : 0 < A)
    (hr : Tendsto (fun n => (M n : ℝ) / a n) atTop (𝓝 A)) :
    Tendsto (fun n => indexCost (b n) (M n) (d n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (a n)^2 / b n) atTop (𝓝 0) := by
  rw [indexCost_inside_iff hb hin]
  have he (n : ℕ) : (M n : ℝ)^2 / b n = ((M n : ℝ) / a n)^2 * ((a n)^2 / b n) := by
    field_simp [(ha n).ne']
  have hr2 := hr.pow 2
  constructor
  · intro h
    have ht := h.div hr2 (pow_ne_zero 2 hA.ne')
    rw [zero_div] at ht
    apply ht.congr'
    filter_upwards [hin] with n hn
    have hp : (M n : ℝ) ≠ 0 := (lt_of_le_of_lt (abs_nonneg _) hn).ne'
    rw [Pi.div_apply, he n, mul_div_cancel_left₀ _ (pow_ne_zero 2 (div_ne_zero hp (ha n).ne'))]
  · intro h
    have ht := hr2.mul h
    rw [mul_zero] at ht
    exact ht.congr fun n => (he n).symm

/-- For positive a,b, vanishing quadratic cost with M → ∞ implies
the direct linear criterion at total scale a+b. This implication uses
no tail bound on a/(M+1)². -/
theorem indexCost_implies_direct (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hM : Tendsto M atTop atTop)
    (hi : Tendsto (fun n => indexCost (b n) (M n) (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => a n + b n) atTop atTop ∧
      Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have he : ∀ᶠ n in atTop, (M n : ℝ) ≤ (|(d n : ℝ)| + M n)^2 ∧
      |(d n : ℝ)| ≤ (|(d n : ℝ)| + M n)^2 := by
    filter_upwards [hm.eventually (eventually_ge_atTop 1)] with n hn
    have h := abs_nonneg (d n : ℝ)
    constructor <;> nlinarith [sq_nonneg (|(d n : ℝ)| + M n - 1)]
  constructor
  · apply tendsto_atTop_mono' _ _ hm
    filter_upwards [he, hi.eventually (gt_mem_nhds zero_lt_one)] with n hn hi'
    have h := (div_lt_iff₀ (hb n)).mp (show (|(d n : ℝ)| + M n)^2 / b n < 1 from hi')
    linarith [hn.1, ha n]
  · refine squeeze_zero' (.of_forall fun n => div_nonneg (abs_nonneg _)
      (add_pos (ha n) (hb n)).le) ?_ hi
    filter_upwards [he] with n hn
    exact div_le_div₀ (sq_nonneg _) hn.2 (hb n) (le_add_of_nonneg_left (ha n).le)

/-- The exterior scale is superlinear in the growing index. -/
theorem cubic_outer :
    let d : ℕ → ℤ := fun n => 2 * ((n : ℤ) + 1)^2
    let b : ℕ → ℝ := fun n => ((n : ℝ) + 1)^3
    Tendsto b atTop atTop ∧
    Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0) := by
  intro d b
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine ⟨(tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hx, ?_⟩
  refine (hx.const_div_atTop 2).congr fun n => ?_
  unfold d b
  push_cast
  rw [abs_of_nonneg (by positivity)]
  field_simp

/-- For any positive interior scales the growing-index example of
T001_119 satisfies the direct criterion while the quadratic bound
diverges for every choice of cutoff. -/
theorem cubic_scale_comparison (ha : ∀ n, 0 < a n) (M : ℕ → ℕ) :
    let d : ℕ → ℤ := fun n => 2 * ((n : ℤ) + 1)^2
    let b : ℕ → ℝ := fun n => ((n : ℝ) + 1)^3
    Tendsto (fun n => a n + b n) atTop atTop ∧
    Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0) ∧
    Tendsto (fun n => indexCost (b n) (M n) (d n)) atTop atTop := by
  intro d b
  have hx : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : ∀ n, 0 < b n := fun n => by unfold b; positivity
  have hd (n : ℕ) : |(d n : ℝ)| = 2 * ((n : ℝ) + 1)^2 := by
    unfold d
    push_cast
    exact abs_of_nonneg (by positivity)
  refine ⟨tendsto_atTop_mono (fun n => le_add_of_nonneg_left (ha n).le) cubic_outer.1, ?_, ?_⟩
  · exact squeeze_zero (fun n => div_nonneg (abs_nonneg _) (add_pos (ha n) (hb n)).le)
      (fun n => div_le_div_of_nonneg_left (abs_nonneg _) (hb n)
        (le_add_of_nonneg_left (ha n).le)) cubic_outer.2
  · apply tendsto_atTop_mono _ hx
    intro n
    rw [indexCost, hd, le_div_iff₀ (hb n)]
    calc
      _ = (((n : ℝ) + 1)^2)^2 := by unfold b; ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [Nat.cast_nonneg (α := ℝ) (M n)]) 2

end Scale

section Windows

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.SmallVolumeConverse (besselI_neg)
open T001_93 T001_119

variable {ι : Type*}

/-! ### Normalizing by the central exterior coefficient

For fixed a > 0 and positive exterior scales, the factor at the centre
can itself tend to zero relative to order zero. Divide all terms by
the same **positive** central coefficient before taking any limit. -/

def centred (a b : ℝ) (M : ℕ) (d m : ℤ) :=
  ∑ k ∈ sectorWindow M, prob a (k+m) * (besselI (d-k) (2*b) / besselI d (2*b))

lemma centred_eq {a b : ℝ} (hb : 0 < b) (M : ℕ) (d m : ℤ) :
    centred a b M d m = retained true a b M d m /
      (besselI d (2*b) / besselI 0 (2*b)) := by
  have hn := (besselI_pos_int 0 (by positivity : 0 < 2*b)).ne'
  simp only [centred, retained, ite_true, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_div_assoc, div_div_div_cancel_right₀ hn]

lemma retained_div_eq {a b : ℝ} (hb : 0 < b) (M : ℕ) (d m : ℤ) :
    retained true a b M d m / retained true a b M d 0 =
      centred a b M d m / centred a b M d 0 := by
  have hn : 0 < besselI d (2*b) / besselI 0 (2*b) :=
    div_pos (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity))
  rw [centred_eq hb, centred_eq hb, div_div_div_cancel_right₀ hn.ne']

lemma step_bound {b : ℝ} (hb : 0 < b) (d : ℤ) (hd : -(d : ℝ) ≤ b) (k : ℕ) :
    besselI (d+k) (2*b) ≤ 2^k * besselI d (2*b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := (besselI_succ_div_bounds (d+k) (by positivity : 0 < 2*b)).2
    have hu : max (-((d + (k : ℤ) : ℤ) : ℝ)) 0 ≤ b :=
      max_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]) hb.le
    have ht : besselI (d+k+1) (2*b) < 2 * besselI (d+k) (2*b) := by
      apply (div_lt_iff₀ (besselI_pos_int _ (by positivity))).mp
      refine he.trans_le ?_
      have hv : 2 * max (-((d + (k : ℤ) : ℤ) : ℝ)) 0 / (2*b) ≤ 1 :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    rw [Nat.cast_succ, ← add_assoc, pow_succ', mul_assoc]
    exact ht.le.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- For b > 0 and |d| ≤ b an exponential envelope bounds every shift. -/
lemma exterior_bound {b : ℝ} (hb : 0 < b) {d : ℤ} (hd : |(d : ℝ)| ≤ b) (k : ℤ) :
    besselI (d-k) (2*b) / besselI d (2*b) ≤ Real.exp |(k : ℝ)| := by
  have h : besselI (d-k) (2*b) ≤ 2^k.natAbs * besselI d (2*b) := by
    rcases Int.natAbs_eq k with hk | hk
    · have h := step_bound hb (-d) (by rw [Int.cast_neg, neg_neg]; exact (le_abs_self _).trans hd) k.natAbs
      rw [show -d + (k.natAbs : ℤ) = -(d-k) by omega, besselI_neg, besselI_neg] at h
      exact h
    · rw [show d - k = d + (k.natAbs : ℤ) by omega]
      exact step_bound hb d ((neg_le_abs _).trans hd) _
  refine ((div_le_iff₀ (besselI_pos_int _ (by positivity))).mpr h).trans ?_
  rw [show |(k : ℝ)| = (k.natAbs : ℝ) by simp, ← mul_one (k.natAbs : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

lemma prob_exp_summable (a : ℝ) (m : ℤ) :
    Summable (fun k : ℤ => prob a (k+m) * Real.exp |(k : ℝ)|) := by
  have he (r : ℝ) : Summable (fun k : ℤ => prob a (k+m) * Real.exp (r*k)) := by
    have hs := (Equiv.addRight m).hasSum_iff.mpr (hasSum_bessel_genFun a r)
    refine ((hs.div_const (Real.exp (r*m) * Real.exp (2*a))).congr_fun ?_).summable
    intro k
    simp only [Function.comp_apply, show Equiv.addRight m k = k + m from rfl, Int.cast_add,
      mul_add, Real.exp_add, prob]
    field_simp
  apply Summable.of_norm_bounded ((he 1).norm.add (he (-1)).norm)
  intro k
  rcases le_total 0 (k : ℝ) with h | h
  · rw [abs_of_nonneg h, one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [abs_of_nonpos h, neg_one_mul]
    exact le_add_of_nonneg_left (norm_nonneg _)

variable {a : ℝ} {b : ℕ → ℝ} {d : ℕ → ℤ}

/-- For fixed a > 0 and shift, positive b → ∞ and |d|/b → 0,
the error majorant is independent of the window. -/
theorem centred_sub_flat (ha : 0 < a) (hb : ∀ n, 0 < b n)
    (ht : Tendsto b atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0)) (M : ℕ → ℕ) (m : ℤ) :
    Tendsto (fun n => centred a (b n) (M n) (d n) m - flat a (M n) m) atTop (𝓝 0) := by
  let R (n : ℕ) (k : ℤ) := besselI (d n - k) (2 * b n) / besselI (d n) (2 * b n)
  have hl (k : ℤ) : Tendsto (fun n => R n k) atTop (𝓝 1) := by
    simpa only [R, sub_eq_add_neg] using
      (linear_scaling_iff (d := d) hb).mpr ⟨ht, hd⟩ (-k)
  let f (n : ℕ) (k : ℤ) := prob a (k+m) * |R n k - 1|
  have hsum : Summable (fun k : ℤ => prob a (k+m) * (Real.exp |(k : ℝ)| + 1)) := by
    simpa only [mul_add, mul_one] using (prob_exp_summable a m).add (prob_shift_sum a m).summable
  have hlim (k : ℤ) : Tendsto (fun n => f n k) atTop (𝓝 0) := by
    simpa only [f, sub_self, abs_zero, mul_zero] using
      ((hl k).sub_const 1).abs.const_mul (prob a (k+m))
  have hbound : ∀ᶠ n in atTop, ∀ k : ℤ, ‖f n k‖ ≤ prob a (k+m) * (Real.exp |(k : ℝ)| + 1) := by
    filter_upwards [hd.eventually_lt_const zero_lt_one] with n hn k
    have hu := exterior_bound (hb n) (le_of_lt ((div_lt_one (hb n)).mp hn)) k
    have hp : 0 < R n k := div_pos (besselI_pos_int _ (by have := hb n; positivity))
      (besselI_pos_int _ (by have := hb n; positivity))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (prob_pos ha _).le (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [Real.exp_pos |(k : ℝ)|],
      by linarith [show R n k ≤ _ from hu]⟩) (prob_pos ha _).le
  have htend := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0) hsum hlim hbound
  rw [tsum_zero] at htend
  apply squeeze_zero_norm' _ htend
  filter_upwards [hbound] with n hn
  have hs : Summable (f n) := Summable.of_norm_bounded hsum hn
  rw [centred, flat, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    (hs.sum_le_tsum (sectorWindow (M n)) (fun k _ => mul_nonneg (prob_pos ha _).le (abs_nonneg _))))
  intro k _
  rw [← mul_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (prob_pos ha _)]

lemma centred_lower (ha : 0 < a) {x : ℝ} (hx : 0 < x) (M : ℕ) (j : ℤ) :
    prob a 0 ≤ centred a x M j 0 := by
  have hp (k : ℤ) : 0 ≤ prob a (k+0) * (besselI (j-k) (2*x) / besselI j (2*x)) :=
    mul_nonneg (prob_pos ha _).le (div_pos (besselI_pos_int _ (by positivity))
      (besselI_pos_int _ (by positivity))).le
  have h := Finset.single_le_sum (f := fun k => prob a (k+0) *
    (besselI (j-k) (2*x) / besselI j (2*x))) (fun k _ => hp k)
    (show (0 : ℤ) ∈ sectorWindow M by simp [sectorWindow])
  simpa only [centred, add_zero, sub_zero, div_self (besselI_pos_int j (by positivity : 0 < 2*x)).ne',
    mul_one] using h

lemma flat_lower (ha : 0 < a) (M : ℕ) : prob a 0 ≤ flat a M 0 := by
  simpa [flat] using Finset.single_le_sum (f := prob a) (fun k _ => (prob_pos ha k).le)
    (show (0 : ℤ) ∈ sectorWindow M by simp [sectorWindow])

lemma comparison_bound {u v x y p : ℝ} (hp : 0 < p) (hx : p ≤ x) (hy : p ≤ y)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    ‖v/y - u/x‖ ≤ (|u-v| + 1/p * |x-y|) / p := by
  have hx' := hp.trans_le hx
  have hy' := hp.trans_le hy
  have he : v/y - u/x = ((v-u) + v/y * (x-y)) / x := by field_simp; ring
  have hq : |v/y| ≤ 1/p := by
    rw [abs_of_nonneg (div_nonneg hv hy'.le)]
    exact div_le_div₀ zero_le_one hv' hp hy
  rw [Real.norm_eq_abs, he, abs_div, abs_of_pos hx']
  apply div_le_div₀ (by positivity) _ hp hx
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_sub_comm v u]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hq (abs_nonneg _))

lemma window_ratio_difference (ha : 0 < a) (hb : ∀ n, 0 < b n)
    (ht : Tendsto b atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0)) (M : ℕ → ℕ) (j : ℤ) :
    Tendsto (fun n => flat a (M n) j / flat a (M n) 0 -
      retained true a (b n) (M n) (d n) j / retained true a (b n) (M n) (d n) 0)
      atTop (𝓝 0) := by
  have hp := prob_pos ha 0
  have hl := (((centred_sub_flat ha hb ht hd M j).abs.add
    ((centred_sub_flat ha hb ht hd M 0).abs.const_mul (1/prob a 0)))).div_const (prob a 0)
  rw [abs_zero, mul_zero, add_zero, zero_div] at hl
  refine squeeze_zero_norm (fun n => ?_) hl
  rw [retained_div_eq (hb n)]
  exact comparison_bound hp (centred_lower ha (hb n) _ _) (flat_lower ha _)
    (Finset.sum_nonneg fun k _ => (prob_pos ha _).le)
    (retained_bounds false ha (hb n) (M n) (d n) j).2

/-- For fixed a > 0, positive b → ∞ and |d|/b → 0, the two
truncated quotients approach each other for any cutoff sequence. -/
theorem window_difference (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) (c : ℂ)
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0)) (M : ℕ → ℕ) :
    Tendsto (fun n => approxRatio false s B m c (d n) a (b n) (M n) -
      approxRatio true s B m c (d n) a (b n) (M n)) atTop (𝓝 0) := by
  simp only [approxRatio, ← Finset.sum_sub_distrib]
  have hl (r : ι) := ((Complex.continuous_ofReal.tendsto 0).comp
    (window_ratio_difference ha hb ht hd M (m r))).const_mul (B r * c ^ m r)
  simpa only [retained, Bool.false_eq_true, ite_false, Function.comp_def, Complex.ofReal_zero,
    Complex.ofReal_sub, mul_sub, mul_zero, Finset.sum_const_zero] using
    tendsto_finsetSum s (fun r _ => hl r)

lemma direct_outer (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) (c : ℂ)
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0)) :
    Tendsto (fun n => localRatio s B m c (d n) a (b n)) atTop (𝓝 (∑ r ∈ s, B r * c ^ m r)) := by
  apply localRatio_tendsto_C s B m c (d := d) (x1 := fun _ => a) (x2 := b)
    (fun n => add_pos ha (hb n)) (tendsto_atTop_add_const_left _ _ ht)
  exact squeeze_zero (fun n => div_nonneg (abs_nonneg _) (add_pos ha (hb n)).le)
    (fun n => div_le_div_of_nonneg_left (abs_nonneg _) (hb n) (le_add_of_nonneg_left ha.le)) hd

/-- For fixed a > 0 and cutoff, positive b → ∞ and |d|/b → 0, the
error against the exact ratio has a computable limiting norm.
This includes cancellations between shifts. -/
theorem fixed_window_error (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) (c : ℂ)
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0)) (M : ℕ) :
    Tendsto (fun n => ‖approxRatio false s B m c (d n) a (b n) M -
      localRatio s B m c (d n) a (b n)‖) atTop
      (𝓝 ‖approxRatio false s B m c 0 a 1 M - ∑ r ∈ s, B r * c ^ m r‖) := by
  have he (j : ℤ) (x : ℝ) :
      approxRatio false s B m c j a x M = approxRatio false s B m c 0 a 1 M := by
    simp [approxRatio, retained]
  have h := (direct_outer s B m c ha hb ht hd).const_sub (approxRatio false s B m c 0 a 1 M)
  exact h.norm.congr fun n => by simp only [he (d n) (b n)]

/-- At d = 0 with a = c = 1, shift and coefficient one and b = n,
the error norm has strictly positive limit for every fixed M > 0. -/
theorem singleton_bias (M : ℕ) (hM : 0 < M) :
    let s : Finset Unit := {()}
    let B : Unit → ℂ := fun _ => 1
    let m : Unit → ℤ := fun _ => 1
    let e := 1 - flat 1 M 1 / flat 1 M 0
    (0 : ℤ).natAbs < M ∧ 0 < e ∧
    Tendsto (fun n : ℕ => ‖approxRatio false s B m 1 0 1 n M -
      localRatio s B m 1 0 1 n‖) atTop (𝓝 e) := by
  intro s B m e
  obtain ⟨hp, ht⟩ := fixed_cutoff_bias M
  refine ⟨hM, hp, ?_⟩
  have hl := ((Complex.continuous_ofReal.tendsto _).comp ht).norm
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at hl
  refine hl.congr fun n => ?_
  rw [norm_sub_rev]
  simp [s, m, B, approxRatio, retained, localRatio_eq_neumann]

/-- For fixed a > 0 and M, positive b → ∞ and |d|/b → 0, the
absolute error stays bounded away from zero exactly when the
flattened ratio differs from the leading sum. -/
theorem window_bias_iff (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) (c : ℂ)
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0)) (M : ℕ) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε < ‖approxRatio false s B m c (d n) a (b n) M -
      localRatio s B m c (d n) a (b n)‖) ↔
      approxRatio false s B m c 0 a 1 M ≠ ∑ r ∈ s, B r * c ^ m r := by
  have h := fixed_window_error s B m c ha hb ht hd M
  constructor
  · rintro ⟨ε, hp, he⟩ heq
    rw [heq, sub_self, norm_zero] at h
    obtain ⟨n, hn, hn'⟩ := (he.and (h.eventually_lt_const hp)).exists
    exact hn.not_ge hn'.le
  · intro hn
    obtain ⟨ε, hp, he⟩ := exists_between (norm_sub_pos_iff.mpr hn)
    exact ⟨ε, hp, h.eventually_const_lt he⟩

/-- For fixed a > 0 and M, positive b → ∞ and |d|/b → 0, a single
unit shift with c = 1 and coefficient one gives persistent bias. -/
theorem persistent_shift (ha : 0 < a) (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0)) (M : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      ε < ‖approxRatio false {()} (fun _ => 1) (fun _ => 1) 1 (d n) a (b n) M -
        localRatio {()} (fun _ => 1) (fun _ => 1) 1 (d n) a (b n)‖ := by
  apply (window_bias_iff _ _ _ _ ha hb ht hd M).mpr
  have hp := (prob_pos ha 0).trans_le (flat_lower ha M)
  have hn := ((div_lt_one hp).mpr (flat_shift_lt ha M)).ne
  have hc : ((flat a M 1 / flat a M 0 : ℝ) : ℂ) ≠ 1 := by exact_mod_cast hn
  simpa [approxRatio, retained] using hc

/-- For fixed a > 0, positive b → ∞ and |d|/b → 0, growing windows
recover the exact quotient with no upper growth restriction on M. -/
theorem growing_window_error (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) (c : ℂ)
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0))
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => ‖approxRatio false s B m c (d n) a (b n) (M n) -
      localRatio s B m c (d n) a (b n)‖) atTop (𝓝 0) := by
  have hm := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hM
  have hm2 := (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp
    (tendsto_atTop_add_const_right _ 1 hm)
  have hl := flat_approx_tendsto s B m c (d := d) (b := b) (a := fun _ => a)
    (fun _ => ha) hM (hm2.const_div_atTop a)
  simpa only [sub_self, norm_zero] using (hl.sub (direct_outer s B m c ha hb ht hd)).norm

/-- Whole quotients for fixed a > 0 along T001_119.growing_index_failure.
The central exterior weight divided by I₀ tends to zero. The two
windows approach each other for any cutoff sequence. The comparison
with the full ratio distinguishes growing and fixed cutoffs. -/
theorem cubic_ratios (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ) (c : ℂ)
    (ha : 0 < a) (M : ℕ → ℕ) :
    let d : ℕ → ℤ := fun n => 2 * ((n : ℤ)+1)^2
    let b : ℕ → ℝ := fun n => ((n : ℝ)+1)^3
    Tendsto (fun n => besselI (d n) (2 * b n) / besselI 0 (2 * b n)) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖approxRatio false s B m c (d n) a (b n) (M n) -
      approxRatio true s B m c (d n) a (b n) (M n)‖) atTop (𝓝 0) ∧
    (Tendsto M atTop atTop →
      Tendsto (fun n => ‖approxRatio false s B m c (d n) a (b n) (M n) -
        localRatio s B m c (d n) a (b n)‖) atTop (𝓝 0)) ∧
    ∀ K : ℕ, Tendsto (fun n => ‖approxRatio false s B m c (d n) a (b n) K -
      localRatio s B m c (d n) a (b n)‖) atTop
      (𝓝 ‖approxRatio false s B m c 0 a 1 K - ∑ r ∈ s, B r * c ^ m r‖) := by
  intro d b
  have hb : ∀ n, 0 < b n := fun n => by unfold b; positivity
  have htop : Tendsto b atTop atTop := cubic_outer.1
  have hd : Tendsto (fun n => |(d n : ℝ)| / b n) atTop (𝓝 0) := cubic_outer.2
  refine ⟨?_, ?_, growing_window_error s B m c ha hb htop hd,
    fixed_window_error s B m c ha hb htop hd⟩
  · simpa only [d, b, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
      using (growing_index_failure 0).2.2
  · simpa only [norm_zero] using (window_difference s B m c ha hb htop hd M).norm

end Windows

section Interior

open Filter Topology
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open T001_119 T001_93

/-- For either exterior prescription and fixed cutoff, positive
interior scales tending to infinity suffice for convergence to the
leading sum. Exterior scales need only be positive, and the total
index may vary freely. -/
theorem growing_interior {ι : Type*} (keep : Bool) (s : Finset ι) (B : ι → ℂ)
    (m : ι → ℤ) (c : ℂ) (M : ℕ) {a b : ℕ → ℝ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (ht : Tendsto a atTop atTop) :
    Tendsto (fun n => approxRatio keep s B m c (d n) (a n) (b n) M)
      atTop (𝓝 (∑ r ∈ s, B r * c ^ m r)) := by
  let W := fun (n : ℕ) (k : ℤ) => if keep then
    besselI (d n - k) (2 * b n) / besselI 0 (2 * b n) else 1
  have hw (n : ℕ) (k : ℤ) : 0 < W n k := by
    have h : 0 < 2 * b n := by linarith [hb n]
    unfold W
    split
    · exact div_pos (besselI_pos_int _ h) (besselI_pos_int _ h)
    · exact one_pos
  have hs (n : ℕ) (j : ℤ) : retained keep (a n) (b n) M (d n) j =
      ∑ k ∈ sectorWindow M, prob (a n) (k + j) * W n k := by
    cases keep <;> simp [W, retained, flat]
  have hne : (sectorWindow M).Nonempty := ⟨0, by simp [sectorWindow]⟩
  have hr (j k : ℤ) :
      Tendsto (fun n => prob (a n) (k + j) / prob (a n) k) atTop (𝓝 1) := by
    have h := (linear_scaling_iff (d := fun _ => k) ha).mpr ⟨ht, ht.const_div_atTop _⟩ j
    exact h.congr fun n => (div_div_div_cancel_right₀ (Real.exp_pos (2 * a n)).ne' _ _).symm
  have hl (j : ℤ) : Tendsto (fun n => retained keep (a n) (b n) M (d n) j /
      retained keep (a n) (b n) M (d n) 0) atTop (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      have h : ∀ᶠ n in atTop, ∀ k ∈ sectorWindow M, x < prob (a n) (k + j) / prob (a n) k :=
        (eventually_all_finset _).mpr fun k _ => (hr j k).eventually_const_lt hx
      filter_upwards [h] with n hn
      rw [lt_div_iff₀ (denominator_pos keep (ha n) (hb n) M (d n)), hs, hs, Finset.mul_sum]
      refine Finset.sum_lt_sum_of_nonempty hne fun k hk => ?_
      rw [add_zero, ← mul_assoc]
      exact mul_lt_mul_of_pos_right ((lt_div_iff₀ (prob_pos (ha n) k)).mp (hn k hk)) (hw n k)
    · intro x hx
      have h : ∀ᶠ n in atTop, ∀ k ∈ sectorWindow M, prob (a n) (k + j) / prob (a n) k < x :=
        (eventually_all_finset _).mpr fun k _ => (hr j k).eventually_lt_const hx
      filter_upwards [h] with n hn
      rw [div_lt_iff₀ (denominator_pos keep (ha n) (hb n) M (d n)), hs, hs, Finset.mul_sum]
      refine Finset.sum_lt_sum_of_nonempty hne fun k hk => ?_
      rw [add_zero, ← mul_assoc]
      exact mul_lt_mul_of_pos_right ((div_lt_iff₀ (prob_pos (ha n) k)).mp (hn k hk)) (hw n k)
  refine tendsto_finsetSum _ fun r _ => ?_
  simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using
    ((Complex.continuous_ofReal.tendsto 1).comp (hl (m r))).const_mul (B r * c ^ m r)

end Interior

/-! ### Source records -/

def zero_scale_weights_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.zero_scale_weights"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def signed_denominator_tail_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.signed_denominator_tail"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_signed_volume_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_signed_volume_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_signed_cutoff_fixed_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_signed_cutoff_fixed"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_signed_cutoff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_signed_cutoff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_signed_cutoff_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_signed_cutoff_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def signed_density_comparison_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.signed_density_comparison"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def signed_commute_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.signed_commute_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_signed_odd_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_signed_odd_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def signed_fixed_limits_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.signed_fixed_limits"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def raw_signed_volume_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.raw_signed_volume_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def signed_reference_volume_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.signed_reference_volume"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def signed_cutoff_coefficient_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.signed_cutoff_coefficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def signed_cutoff_response_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.signed_cutoff_response"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def fixed_cutoff_zero_free_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.fixed_cutoff_zero_free"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def finite_cutoff_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.finite_cutoff_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def finite_cutoff_zero_near_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.finite_cutoff_zero_near"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def three_terms_zero_pi_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.three_terms_zero_pi"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def negative_scale_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.negative_scale_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def three_terms_nonzero_numerator_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.three_terms_nonzero_numerator"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def endpoint_numerator_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.endpoint_numerator_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_cutoff_analytic_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_cutoff_analytic"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_volume_extension_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_volume_extension"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_volume_gap_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_volume_gap"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_volume_neighborhood_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_volume_neighborhood_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def mean_volume_analytic_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.mean_volume_analytic_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def indexCost_comparison_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.indexCost_comparison"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def indexCost_inside_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.indexCost_inside_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def indexCost_outside_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.indexCost_outside_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def indexCost_proportional_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.indexCost_proportional_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def indexCost_implies_direct_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.indexCost_implies_direct"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def cubic_outer_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.cubic_outer"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def cubic_scale_comparison_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.cubic_scale_comparison"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def cubic_ratios_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.cubic_ratios"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def flat_mass_tendsto_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.flat_mass_tendsto"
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

def flat_approx_tendsto_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.flat_approx_tendsto"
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

def flat_error_tendsto_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.flat_error_tendsto"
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

def no_relative_error_at_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.no_relative_error_at_zero"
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

def centred_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.centred"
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

def centred_sub_flat_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.centred_sub_flat"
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

def window_difference_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.window_difference"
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

def fixed_window_error_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.fixed_window_error"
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

def singleton_bias_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.singleton_bias"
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

def window_bias_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.window_bias_iff"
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

def persistent_shift_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.persistent_shift"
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

def growing_window_error_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.growing_window_error"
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

def growing_interior_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_129.growing_interior"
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

end
end LeanHEP.Topics.StrongCP.Extensions.T001_129
