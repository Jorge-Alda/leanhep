/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_57
import LeanHEP.Topics.StrongCP.Extensions.T001_28
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exponential correlations and the two susceptibility limits (T001-68)

Ai:2024cnp (arXiv:2404.16026v2), `reply_to_recents.tex:L84–L92`, defines local and
global susceptibilities (#DEF-02, #DEF-03) and discusses their order dependence
(#CLAIM-03). We test their one-dimensional analogues on a prescribed kernel.
The winding weights and smooth term come from T001-57 at endpoint shift zero.
We replace its contact term by a correlation of length 1 / D, with D > 0.
The exponential uses ordinary distance on an interval with open ends. We do
not impose a finite-volume charge sum rule or infer reflection positivity.
This model makes no claim about four-dimensional Yang–Mills renormalization.

With mass m > 0 and c = 1/(4π²m), the sector background is k²/β² − c/β.
The connected average has background (V − c)/β for V the winding variance
divided by β. For a finite limit of V the local susceptibility is B = 2A/D.
The global susceptibility retains the offset lim V − c.
* Removing the cutoff first gives B for both observables off half-integer
  twists. At a half-integer both magnitudes diverge in the outer limits.
* Taking β first gives B locally and B − c globally on eventually regular
  cutoffs. The global value vanishes iff B = c. For the full symmetric
  sequence, a nontrivial odd root leads to both regular and cancelling
  cutoffs arbitrarily far out. Neither iterated limit exists there, even
  with fixed positive local radius. Restricting to cancelling cutoffs
  gives divergence in norm for the global and large-window observables.

Signed by @philip-soerensen-physics, GPT-6.3-Astra, Ultra.
-/

namespace LeanHEP.Topics.StrongCP.Gapped

open Filter Topology MeasureTheory Set RotorPoisson LocalGlobal
open PhaseFactorizedSectorModel OddRootOfUnityClassification SubleadingRootOfUnity

noncomputable section

/-- Correlator in sector k, with the original rotor smooth term and a gapped mode. -/
def sector (A D m β : ℝ) (k : ℤ) (x y : ℝ) : ℂ :=
  ↑(A * Real.exp (-D * |x - y|)) + sectorSmooth m β 0 k

/-- Kernel with smooth coefficient S, also used after connected averaging. -/
def kernel (A D : ℝ) (S : ℂ) (x y : ℝ) : ℂ :=
  ↑(A * Real.exp (-D * |x - y|)) + S

/-- With the product of means subtracted, smoothing the contact term leaves
the winding variance V unchanged. The new smooth coefficient is (V − c) / β. -/
theorem connected_average (A D x y : ℝ) (K : Finset ℤ) (w : ℤ → ℂ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (h0 : ∑ k ∈ K, w k ≠ 0) :
    (∑ k ∈ K, w k * sector A D m β k x y) / (∑ k ∈ K, w k) -
        ((∑ k ∈ K, w k * sectorMean β 0 k) / (∑ k ∈ K, w k)) ^ 2 =
      kernel A D (smoothConn (rotorContactSusceptibility m)
        (normVar (∑ k ∈ K, w k) (∑ k ∈ K, (k : ℂ) * w k)
          (∑ k ∈ K, (k : ℂ) ^ 2 * w k) β) β) x y := by
  simp only [sector, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, add_div,
    mul_div_cancel_left₀ _ h0, add_sub_assoc, sector_average K w 0 hm.ne' hβ.ne' h0, kernel]

/-- Specialization to the twisted Gaussian winding weights of the toy model. -/
theorem finite_kernel (A D x y t : ℝ) (N : ℕ) {m β : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (h0 : FixedCutoff.Z N 0 m 0 t β ≠ 0) :
    let w := weight (2 * Real.pi * m / β) 0 t
    let K := sectorWindow N
    (∑ k ∈ K, w k * sector A D m β k x y) / (∑ k ∈ K, w k) -
        ((∑ k ∈ K, w k * sectorMean β 0 k) / (∑ k ∈ K, w k)) ^ 2 =
      kernel A D (smoothConn (rotorContactSusceptibility m)
        (cutoffVar K m 0 t β) β) x y := by
  intro w K
  have hw : ∑ k ∈ K, w k ≠ 0 := by
    simpa [FixedCutoff.Z, cutoffMoment, w, K] using h0
  simpa only [cutoffVar, cutoffMoment, pow_zero, pow_one, one_mul] using
    connected_average A D x y K w hm hβ hw

/-! ## Exact integrals -/

/-- The one-sided exponential area over a length r. -/
def area (D r : ℝ) : ℝ := (1 - Real.exp (-D * r)) / D

theorem integral_exp_segment {D : ℝ} (hD : 0 < D) (r : ℝ) :
    (∫ x in (0 : ℝ)..r, Real.exp (-D * x)) = area D r := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hD.ne'),
    integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, area]
  field_simp
  ring

theorem integral_profile {D a b y : ℝ} (hD : 0 < D) (hay : a ≤ y) (hyb : y ≤ b) :
    (∫ x in a..b, Real.exp (-D * |x - y|)) = area D (y - a) + area D (b - y) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-D * |x - y|)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a y) (hc.intervalIntegrable y b)]
  congr 1
  · have eq : EqOn (fun x : ℝ => Real.exp (-D * |x - y|))
        (fun x => Real.exp (-D * (y - x))) (uIcc a y) := by
      rw [uIcc_of_le hay]
      intro x hx
      simp only [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    rw [intervalIntegral.integral_congr eq,
      intervalIntegral.integral_comp_sub_left (fun x => Real.exp (-D * x)) y, sub_self,
      integral_exp_segment hD]
  · have eq : EqOn (fun x : ℝ => Real.exp (-D * |x - y|))
        (fun x => Real.exp (-D * (x - y))) (uIcc y b) := by
      rw [uIcc_of_le hyb]
      intro x hx
      simp only [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    rw [intervalIntegral.integral_congr eq,
      intervalIntegral.integral_comp_sub_right (fun x => Real.exp (-D * x)) y, sub_self,
      integral_exp_segment hD]

theorem integral_area {D : ℝ} (hD : 0 < D) (r : ℝ) :
    (∫ x in (0 : ℝ)..r, area D x) = (r - area D r) / D := by
  unfold area
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    intervalIntegrable_const ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-D * x))).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_comp_mul_left
    Real.exp (neg_ne_zero.mpr hD.ne'), integral_exp, mul_zero, Real.exp_zero,
    smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem integral_kernel (A : ℝ) (S : ℂ) {D a b y : ℝ} (hD : 0 < D)
    (hay : a ≤ y) (hyb : y ≤ b) :
    (∫ x in a..b, kernel A D S x y) =
      ↑(A * (area D (y - a) + area D (b - y))) + ↑(b - a) * S := by
  unfold kernel
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun x : ℝ => (↑(A * Real.exp (-D * |x - y|)) : ℂ))).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_profile hD hay hyb, intervalIntegral.integral_const, Complex.real_smul]

theorem double_integral (A : ℝ) (S : ℂ) {D a b : ℝ} (hD : 0 < D) (hab : a ≤ b) :
    (∫ y in a..b, ∫ x in a..b, kernel A D S x y) =
      ↑(2 * A * ((b - a) - area D (b - a)) / D) + ↑(b - a) ^ 2 * S := by
  have eq : EqOn (fun y => ∫ x in a..b, kernel A D S x y)
      (fun y => (↑(A * (area D (y - a) + area D (b - y))) : ℂ) + ↑(b - a) * S) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact fun y hy => integral_kernel A S hD hy.1 hy.2
  have hc : Continuous (area D) := by unfold area; fun_prop
  have hl : Continuous (fun x => area D (x - a)) := hc.comp (continuous_id.sub continuous_const)
  have hr : Continuous (fun x => area D (b - x)) := hc.comp (continuous_const.sub continuous_id)
  have he : Continuous (fun y => (↑(A * (area D (y - a) + area D (b - y))) : ℂ)) := by fun_prop
  rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_add
    (he.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, Complex.real_smul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hl.intervalIntegrable _ _) (hr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_right (area D) a,
    intervalIntegral.integral_comp_sub_left (area D) b, sub_self, sub_self,
    integral_area hD]
  push_cast
  ring

/-- Centered window, second insertion at zero, evaluated before sending its radius R to infinity. -/
def localAt (A D c : ℝ) (V : ℂ) (β R : ℝ) : ℂ :=
  ∫ x in -R..R, kernel A D (smoothConn c V β) x 0

/-- Average over the full square, with both insertions integrated. -/
def globalAt (A D c : ℝ) (V : ℂ) (β : ℝ) : ℂ :=
  (β : ℂ)⁻¹ * ∫ y in -β / 2..β / 2, ∫ x in -β / 2..β / 2, kernel A D (smoothConn c V β) x y

/-- Area of the exponential in the local window. -/
def core (A D R : ℝ) : ℂ := ↑(2 * A * area D R)

/-- Limiting weight of the exponential on the line. -/
def bulk (A D : ℝ) : ℂ := ↑(2 * A / D)

/-- The open-end correction depends on β through the area lost near each endpoint. -/
def edge (A D β : ℝ) : ℂ := bulk A D * (1 - (area D β : ℂ) / β)

theorem local_eq (A c β : ℝ) (V : ℂ) {D R : ℝ} (hD : 0 < D) (hR : 0 ≤ R) :
    localAt A D c V β R = core A D R + 2 * R * ((V - c) / β) := by
  rw [localAt, integral_kernel A _ hD (neg_nonpos.mpr hR) hR, core, smoothConn,
    zero_sub, neg_neg, sub_zero]
  push_cast
  ring

theorem global_eq (A c : ℝ) (V : ℂ) {D β : ℝ} (hD : 0 < D) (hβ : 0 < β) :
    globalAt A D c V β = edge A D β + (V - c) := by
  have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [globalAt, double_integral A _ hD (by linarith),
    show β / 2 - -β / 2 = β by ring, edge, bulk, smoothConn]
  push_cast
  field_simp

theorem area_limit {D : ℝ} (hD : 0 < D) :
    Tendsto (area D) atTop (𝓝 (1 / D)) := by
  have hx : Tendsto (fun r : ℝ => Real.exp (-D * r)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hD))
  unfold area
  simpa [area] using (hx.const_sub 1).div_const D

theorem core_limit (A : ℝ) {D : ℝ} (hD : 0 < D) :
    Tendsto (core A D) atTop (𝓝 (bulk A D)) := by
  unfold core
  simpa only [core, bulk, Function.comp_def, ← mul_div_assoc, mul_one] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp ((area_limit hD).const_mul (2 * A))

theorem edge_limit (A : ℝ) {D : ℝ} (hD : 0 < D) :
    Tendsto (edge A D) atTop (𝓝 (bulk A D)) := by
  have ha : Tendsto (fun β => (area D β : ℂ)) atTop (𝓝 ↑(1 / D : ℝ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (area_limit hD)
  unfold edge
  simpa only [edge, sub_zero, mul_one] using
    ((scaled_tendsto_zero ha).const_sub 1).const_mul (bulk A D)

/-! ## Separate the two sources of volume dependence -/

theorem local_limit (A c : ℝ) {D R : ℝ} (hD : 0 < D) (hR : 0 ≤ R)
    {V : ℝ → ℂ} {L : ℂ} (h : Tendsto (fun β => V β / β) atTop (𝓝 L)) :
    Tendsto (fun β => localAt A D c (V β) β R) atTop (𝓝 (core A D R + 2 * R * L)) := by
  have hc : Tendsto (fun β : ℝ => (c : ℂ) / β) atTop (𝓝 0) := scaled_tendsto_zero tendsto_const_nhds
  have hs := ((h.sub hc).const_mul (2 * (R : ℂ))).const_add (core A D R)
  rw [sub_zero] at hs
  exact hs.congr fun β => by rw [local_eq _ _ _ _ hD hR, sub_div]

/-- At fixed radius, first taking the volume limit of the correlator and
then integrating yields the same value as taking the limit of the integral.
The sector-dependent background is spatially constant. -/
theorem vacuum_window (A c : ℝ) {D R : ℝ} (hD : 0 < D) (hR : 0 ≤ R)
    {V : ℝ → ℂ} {L : ℂ} (h : Tendsto (fun β => V β / β) atTop (𝓝 L)) :
    (∀ x y, Tendsto (fun β => kernel A D (smoothConn c (V β) β) x y)
      atTop (𝓝 (kernel A D L x y))) ∧
    Tendsto (fun β => localAt A D c (V β) β R) atTop
      (𝓝 (∫ x in -R..R, kernel A D L x 0)) := by
  constructor
  · intro x y
    have hc : Tendsto (fun β : ℝ => (c : ℂ) / β) atTop (𝓝 0) :=
      scaled_tendsto_zero tendsto_const_nhds
    have hs := (h.sub hc).const_add (↑(A * Real.exp (-D * |x - y|)) : ℂ)
    simpa only [kernel, smoothConn, sub_div, sub_zero] using hs
  · have heq : (∫ x in -R..R, kernel A D L x 0) = core A D R + 2 * R * L := by
      rw [integral_kernel A _ hD (neg_nonpos.mpr hR) hR, core, zero_sub, neg_neg, sub_zero]
      push_cast
      ring
    rw [heq]
    exact local_limit A c hD hR h

theorem global_limit (A c : ℝ) {D : ℝ} (hD : 0 < D)
    {V : ℝ → ℂ} {L : ℂ} (h : Tendsto V atTop (𝓝 L)) :
    Tendsto (fun β => globalAt A D c (V β) β) atTop (𝓝 (bulk A D + (L - c))) := by
  refine ((edge_limit A hD).add (h.sub_const (c : ℂ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [global_eq _ _ _ hD hβ]

lemma norm_diverges {f : ℝ → ℂ} {L : ℂ} (h : Tendsto (fun r => f r / r) atTop (𝓝 L))
    (hL : L ≠ 0) : Tendsto (fun r => ‖f r‖) atTop atTop := by
  refine (tendsto_id.atTop_mul_pos (norm_pos_iff.mpr hL) h.norm).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [id, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_div_cancel₀ _ hr.ne']

theorem global_diverges (A c : ℝ) {D : ℝ} (hD : 0 < D)
    {V : ℝ → ℂ} {L : ℂ} (h : Tendsto (fun β => V β / β) atTop (𝓝 L)) (hL : L ≠ 0) :
    Tendsto (fun β => ‖globalAt A D c (V β) β‖) atTop atTop := by
  refine norm_diverges ?_ hL
  have hs := (scaled_tendsto_zero ((edge_limit A hD).sub_const (c : ℂ))).add h
  rw [zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [global_eq _ _ _ hD hβ]
  ring

theorem window_diverges (A : ℝ) {D : ℝ} (hD : 0 < D) {L : ℂ} (hL : L ≠ 0) :
    Tendsto (fun R : ℝ => ‖core A D R + 2 * R * L‖) atTop atTop := by
  refine norm_diverges ?_ (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) hL)
  have hs := (scaled_tendsto_zero (core_limit A hD)).add_const (2 * L)
  rw [zero_add] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hr : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp

/-! ## The N-first limit for twisted Gaussian sectors -/

/-- Connected local window with sectors |k| ≤ N, m > 0 and twist t in turns. -/
def win (A D m t R : ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  localAt A D (rotorContactSusceptibility m) (cutoffVar (sectorWindow N) m 0 t β) β R

/-- Global susceptibility at the same cutoff. -/
def glob (A D m t : ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  globalAt A D (rotorContactSusceptibility m) (cutoffVar (sectorWindow N) m 0 t β) β

/-- Each complex moment converges absolutely for positive β and m. -/
theorem moment_limit (j : ℕ) (t : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    Tendsto (fun N => cutoffMoment (sectorWindow N) j (2 * Real.pi * m / β) 0 t)
      atTop (𝓝 (moment j m β 0 t)) := by
  let a := 2 * Real.pi * m / β
  have ha : 0 < a := by unfold a; positivity
  have hs : Summable (fun k : ℤ => (k : ℂ) ^ j * weight a 0 t k) := by
    apply Summable.of_norm
    refine (summable_centered_gaussian (Real.pi * a) (by positivity) 0 j).congr fun k => ?_
    simp [weight, norm_pow, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      sq, Complex.norm_intCast]
  have hw := hs.hasSum
  change Tendsto (fun K : Finset ℤ => ∑ k ∈ K, (k : ℂ) ^ j * weight a 0 t k)
    atTop (𝓝 (moment j m β 0 t)) at hw
  exact hw.comp ChargeCutoff.windows_tendsto

/-- At each positive β with nonzero partition function, removing the cutoff
recovers the infinite winding variance. Finite denominators are eventually nonzero. -/
theorem variance_limit (t : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (hz : moment 0 m β 0 t ≠ 0) :
    (∀ᶠ N in atTop, FixedCutoff.Z N 0 m 0 t β ≠ 0) ∧
    Tendsto (fun N => cutoffVar (sectorWindow N) m 0 t β) atTop (𝓝 (connected m β 0 t)) := by
  have h := fun j => moment_limit j t hm hβ
  exact ⟨(h 0).eventually_ne hz, (((h 2).div (h 0) hz).sub
    (((h 1).div (h 0) hz).pow 2)).div_const (β : ℂ)⟩

/-- Both observables admit an inner limit for all sufficiently large β,
including at half-integer twists. -/
theorem cutoff_first_inner (A t : ℝ) {D m R : ℝ} (hD : 0 < D) (hm : 0 < m) (hR : 0 ≤ R) :
    ∀ᶠ β in atTop, (∀ᶠ N in atTop, FixedCutoff.Z N 0 m 0 t β ≠ 0) ∧
      Tendsto (fun N => win A D m t R N β) atTop
        (𝓝 (localAt A D (rotorContactSusceptibility m) (connected m β 0 t) β R)) ∧
      Tendsto (fun N => glob A D m t N β) atTop
        (𝓝 (globalAt A D (rotorContactSusceptibility m) (connected m β 0 t) β)) := by
  have hz : ∀ᶠ β in atTop, moment 0 m β 0 t ≠ 0 := by
    by_cases h : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2
    · exact (connected_tendsto_contact_off_half_integer m 0 t hm h).1
    push Not at h
    obtain ⟨r, rfl⟩ := h
    exact (connected_scaled_tendsto_half_integer m 0 r hm (by norm_num)).1
  filter_upwards [hz, eventually_gt_atTop 0] with β h0 hβ
  obtain ⟨hNZ, hv⟩ := variance_limit t hm hβ h0
  have hv' := hv.sub_const (rotorContactSusceptibility m : ℂ)
  refine ⟨hNZ, ?_, ?_⟩
  · simp only [win, local_eq A _ _ _ hD hR]
    exact ((hv'.div_const (β : ℂ)).const_mul (2 * (R : ℂ))).const_add _
  · simp only [glob, global_eq A _ _ hD hβ]
    exact hv'.const_add _

/-- Away from half-integers the sector-first limits agree. Send R to infinity
after removing both regulators for the local susceptibility. -/
theorem cutoff_first (A t : ℝ) {D m : ℝ} (hD : 0 < D) (hm : 0 < m)
    (ht : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2) :
    (∀ R : ℝ, 0 ≤ R → IteratedLimit (fun β N => win A D m t R N β)
      atTop atTop (core A D R)) ∧
    Tendsto (core A D) atTop (𝓝 (bulk A D)) ∧
    IteratedLimit (fun β N => glob A D m t N β) atTop atTop (bulk A D) := by
  have hv := (connected_tendsto_contact_off_half_integer m 0 t hm ht).2
  refine ⟨fun R hR => ⟨_, (cutoff_first_inner A t hD hm hR).mono fun _ h => h.2.1, ?_⟩,
    core_limit A hD, ⟨_, (cutoff_first_inner A t hD hm (le_refl 0)).mono fun _ h => h.2.2, ?_⟩⟩
  · simpa only [mul_zero, add_zero] using
      local_limit A (rotorContactSusceptibility m) hD hR (scaled_tendsto_zero hv)
  · simpa only [sub_self, add_zero] using global_limit A (rotorContactSusceptibility m) hD hv

/-- At a half-integer twist the global limit diverges in norm. The fixed-R
window still has a finite limit but its norm diverges as R grows. -/
theorem cutoff_first_half (A : ℝ) (r : ℤ) {D m : ℝ} (hD : 0 < D) (hm : 0 < m) :
    let t := (r : ℝ) + 1 / 2
    let L := halfCoefficient m 0
    (∀ R : ℝ, 0 ≤ R → IteratedLimit (fun β N => win A D m t R N β)
      atTop atTop (core A D R + 2 * R * L)) ∧
    Tendsto (fun R : ℝ => ‖core A D R + 2 * R * L‖) atTop atTop ∧
    (∃ g : ℝ → ℂ, (∀ᶠ β in atTop, Tendsto (fun N => glob A D m t N β) atTop (𝓝 (g β))) ∧
      Tendsto (fun β => ‖g β‖) atTop atTop) := by
  intro t L
  have hv := (connected_scaled_tendsto_half_integer m 0 r hm (by norm_num)).2
  have hn := sumFirst_half_coefficient_ne_zero m 0 hm (by norm_num)
  exact ⟨fun R hR => ⟨_, (cutoff_first_inner A t hD hm hR).mono fun _ h => h.2.1,
    local_limit A _ hD hR hv⟩, window_diverges A hD hn,
    ⟨_, (cutoff_first_inner A t hD hm (le_refl 0)).mono fun _ h => h.2.2,
    global_diverges A _ hD hv hn⟩⟩

/-! ## The β-first limit, with arbitrary subsequences of the symmetric cutoff -/

/-- The actual denominator is eventually nonzero even when the undamped sum is zero. -/
theorem finite_denominator (t : ℝ) (N : ℕ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ β in atTop, FixedCutoff.Z N 0 m 0 t β ≠ 0 :=
  FixedCutoff.eventually_denominator_ne_zero N m 0 t hm.ne'

theorem volume_regular (A t : ℝ) (N : ℕ) {D m : ℝ} (hD : 0 < D) (hm : 0 < m)
    (h : phaseWindowSum (2 * Real.pi * t) N ≠ 0) :
    (∀ R : ℝ, 0 ≤ R → Tendsto (win A D m t R N) atTop (𝓝 (core A D R))) ∧
    Tendsto (glob A D m t N) atTop (𝓝 (bulk A D - rotorContactSusceptibility m)) := by
  have hv : Tendsto (cutoffVar (sectorWindow N) m 0 t) atTop (𝓝 0) := by
    have heq : cutoffVar (sectorWindow N) m 0 t = FixedCutoff.susceptibility N m 0 t :=
      funext (cutoffVar_eq_susceptibility N m 0 t)
    rw [heq]
    exact (FixedCutoff.tendsto_zero_iff N m 0 t hm.ne').mpr h
  constructor
  · intro R hR
    unfold win
    simpa only [mul_zero, add_zero] using
      local_limit A (rotorContactSusceptibility m) hD hR (scaled_tendsto_zero hv)
  · unfold glob
    simpa only [← add_sub_assoc, add_zero] using
      global_limit A (rotorContactSusceptibility m) hD hv

/-- At every cancelling cutoff, the coefficient of the anomalous term is the same. -/
def slope (m t : ℝ) : ℂ :=
  -(-Complex.I * (Real.tan ((2 * Real.pi * t) / 2) : ℂ)) ^ 2 /
    (4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2)

theorem coefficient_eq (m t : ℝ) (N : ℕ)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) :
    FixedCutoff.coefficient N m 0 (2 * Real.pi * t) = slope m t := by
  rw [slope, ← moment1_div_moment2_eq_neg_I_tan h, FixedCutoff.coefficient, FixedCutoff.shifted]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, div_pow, neg_div]
  ring

theorem volume_cancelling (A t : ℝ) (N : ℕ) {D m : ℝ} (hD : 0 < D) (hm : 0 < m)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) :
    slope m t ≠ 0 ∧
    (∀ R : ℝ, 0 ≤ R → Tendsto (win A D m t R N) atTop
      (𝓝 (core A D R + 2 * R * slope m t))) ∧
    Tendsto (fun β => ‖glob A D m t N β‖) atTop atTop := by
  have hv : Tendsto (fun β => cutoffVar (sectorWindow N) m 0 t β / β) atTop
      (𝓝 (slope m t)) := by
    simp only [cutoffVar_eq_susceptibility, ← coefficient_eq m t N h]
    exact FixedCutoff.linear_limit N m 0 t hm.ne' h
  have hn : slope m t ≠ 0 := by
    rw [← coefficient_eq m t N h]
    exact FixedCutoff.coefficient_ne_zero 0 hm.ne' h
  exact ⟨hn, fun _ hR => local_limit A _ hD hR hv, global_diverges A _ hD hv hn⟩

/-- For every eventually regular scheme the global and local values differ by c.
The global value is zero precisely at the matching amplitude. -/
theorem volume_first (A t : ℝ) (n : ℕ → ℕ) {D m : ℝ} (hD : 0 < D) (hm : 0 < m)
    (h : ∀ᶠ j in atTop, phaseWindowSum (2 * Real.pi * t) (n j) ≠ 0) :
    (∀ R : ℝ, 0 ≤ R → IteratedLimit (fun j => win A D m t R (n j))
      atTop atTop (core A D R)) ∧
    Tendsto (core A D) atTop (𝓝 (bulk A D)) ∧
    IteratedLimit (fun j => glob A D m t (n j)) atTop atTop
      (bulk A D - rotorContactSusceptibility m) ∧
    bulk A D - rotorContactSusceptibility m ≠ bulk A D ∧
    (bulk A D - rotorContactSusceptibility m = 0 ↔
      2 * A / D = rotorContactSusceptibility m) := by
  refine ⟨fun R hR => ⟨fun _ => core A D R, h.mono fun j hj =>
      (volume_regular A t (n j) hD hm hj).1 R hR, tendsto_const_nhds⟩,
    core_limit A hD, ⟨fun _ => _, h.mono fun j hj =>
      (volume_regular A t (n j) hD hm hj).2, tendsto_const_nhds⟩, ?_, ?_⟩
  · have hc : rotorContactSusceptibility m ≠ 0 := by
      unfold rotorContactSusceptibility
      positivity
    simpa using hc
  · rw [sub_eq_zero, bulk, Complex.ofReal_inj]

/-- Restricting to cancelling cutoffs, the norm of the global susceptibility
diverges already in the inner limit. Local divergence needs the large window. -/
theorem volume_first_cancelling (A t : ℝ) (n : ℕ → ℕ) {D m : ℝ}
    (hD : 0 < D) (hm : 0 < m)
    (h : ∀ᶠ j in atTop, phaseWindowSum (2 * Real.pi * t) (n j) = 0) :
    (∀ R : ℝ, 0 ≤ R → IteratedLimit (fun j => win A D m t R (n j))
      atTop atTop (core A D R + 2 * R * slope m t)) ∧
    Tendsto (fun R : ℝ => ‖core A D R + 2 * R * slope m t‖) atTop atTop ∧
    (∀ᶠ j in atTop, Tendsto (fun β => ‖glob A D m t (n j) β‖) atTop atTop) := by
  obtain ⟨k, hk⟩ := h.exists
  exact ⟨fun R hR => ⟨fun _ => _, h.mono fun j hj =>
      (volume_cancelling A t (n j) hD hm hj).2.1 R hR, tendsto_const_nhds⟩,
    window_diverges A hD (volume_cancelling A t (n k) hD hm hk).1,
    h.mono fun j hj => (volume_cancelling A t (n j) hD hm hj).2.2⟩

/-- When both classes recur, there is no β-first iterated limit at any
strictly positive radius. The obstruction for the global observable occurs
one step earlier because some inner limits already diverge. -/
theorem volume_first_mixed (A t : ℝ) (n : ℕ → ℕ) {D m : ℝ} (hD : 0 < D) (hm : 0 < m)
    (hz : ∃ᶠ j in atTop, phaseWindowSum (2 * Real.pi * t) (n j) = 0)
    (hr : ∃ᶠ j in atTop, phaseWindowSum (2 * Real.pi * t) (n j) ≠ 0) :
    (∀ R : ℝ, 0 < R → ¬ ∃ L, IteratedLimit (fun j => win A D m t R (n j)) atTop atTop L) ∧
    ¬ ∃ L, IteratedLimit (fun j => glob A D m t (n j)) atTop atTop L := by
  constructor
  · rintro R hR ⟨L, g, hg, hl⟩
    have leq : L = core A D R := by
      refine tendsto_nhds_unique_of_frequently_eq hl tendsto_const_nhds ?_
      exact (hr.and_eventually hg).mono fun j hj => tendsto_nhds_unique hj.2
        ((volume_regular A t (n j) hD hm hj.1).1 R hR.le)
    have leq' : L = core A D R + 2 * R * slope m t := by
      refine tendsto_nhds_unique_of_frequently_eq hl tendsto_const_nhds ?_
      exact (hz.and_eventually hg).mono fun j hj => tendsto_nhds_unique hj.2
        ((volume_cancelling A t (n j) hD hm hj.1).2.1 R hR.le)
    obtain ⟨j, hj⟩ := hz.exists
    have hn : 2 * (R : ℂ) * slope m t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hR.ne'))
        (volume_cancelling A t (n j) hD hm hj).1
    apply hn
    linear_combination leq - leq'
  · rintro ⟨L, g, hg, _⟩
    obtain ⟨j, hj, hj'⟩ := (hz.and_eventually hg).exists
    exact not_tendsto_nhds_of_tendsto_atTop (volume_cancelling A t (n j) hD hm hj).2.2 _ hj'.norm

/-- The exceptional twists for the full symmetric cutoff sequence are exactly the
nontrivial odd-order roots. The power may be a multiple of the minimal order. -/
def oddRoot (t : ℝ) : Prop :=
  phaseExp (2 * Real.pi * t) ≠ 1 ∧ ∃ n : ℕ, phaseExp (2 * Real.pi * t) ^ (2 * n + 1) = 1

theorem regular_iff (t : ℝ) :
    (∀ N, phaseWindowSum (2 * Real.pi * t) N ≠ 0) ↔ ¬ oddRoot t := by
  constructor
  · rintro hr ⟨hne, N, hN⟩
    exact hr N ((phaseWindowSum_eq_zero_iff _ _).mpr ⟨hne, hN⟩)
  · intro hn N hz
    obtain ⟨hne, hpow⟩ := (phaseWindowSum_eq_zero_iff _ _).mp hz
    exact hn ⟨hne, N, hpow⟩

/-- The two exceptional families are disjoint. -/
theorem half_regular (r : ℤ) : ¬ oddRoot ((r : ℝ) + 1 / 2) := by
  rintro ⟨_, n, hp⟩
  obtain ⟨k, hk⟩ := (phaseExp_pow_eq_one_iff _ _).mp hp
  have heq : (2 * (n : ℝ) + 1) * (2 * (r : ℝ) + 1) = 2 * (k : ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    push_cast at hk
    linear_combination hk
  have hi : (2 * (n : ℤ) + 1) * (2 * r + 1) = 2 * k := by exact_mod_cast heq
  have hodd : Odd ((2 * (n : ℤ) + 1) * (2 * r + 1)) :=
    (show Odd (2 * (n : ℤ) + 1) from ⟨_, rfl⟩).mul ⟨_, rfl⟩
  rw [hi] at hodd
  obtain ⟨j, hj⟩ := hodd
  omega

theorem mixed_at_odd_root {t : ℝ} (h : oddRoot t) :
    (∃ᶠ N in atTop, phaseWindowSum (2 * Real.pi * t) N = 0) ∧
    (∃ᶠ N in atTop, phaseWindowSum (2 * Real.pi * t) N ≠ 0) := by
  obtain ⟨hne, n, hp⟩ := h
  have large (k : ℕ) : k ≤ (2 * n + 1) * k := Nat.le_mul_of_pos_left k (by omega)
  constructor
  · refine frequently_atTop.mpr fun k => ⟨(2 * n + 1) * k + n, le_trans (large k) (by omega), ?_⟩
    refine (phaseWindowSum_eq_zero_iff _ _).mpr ⟨hne, ?_⟩
    rw [show 2 * ((2 * n + 1) * k + n) + 1 = (2 * n + 1) * (2 * k + 1) by ring,
      pow_mul, hp, one_pow]
  · refine frequently_atTop.mpr fun k => ⟨(2 * n + 1) * k, large k, ?_⟩
    intro hz
    have hh := ((phaseWindowSum_eq_zero_iff _ _).mp hz).2
    rw [show 2 * ((2 * n + 1) * k) + 1 = (2 * n + 1) * (2 * k) + 1 by ring,
      pow_succ, pow_mul, hp, one_pow, one_mul] at hh
    exact hne hh

/-- Along all symmetric windows a finite volume-first global limit exists
exactly away from odd roots. The same test applies to the local window at
each fixed positive radius. -/
theorem symmetric_iff (A t : ℝ) {D m R : ℝ} (hD : 0 < D) (hm : 0 < m) (hR : 0 < R) :
    ((∃ L, IteratedLimit (win A D m t R) atTop atTop L) ↔ ¬ oddRoot t) ∧
    ((∃ L, IteratedLimit (glob A D m t) atTop atTop L) ↔ ¬ oddRoot t) := by
  by_cases ho : oddRoot t
  · obtain ⟨hz, hr⟩ := mixed_at_odd_root ho
    obtain ⟨hw, hg⟩ := volume_first_mixed A t id hD hm hz hr
    exact ⟨iff_of_false (hw R hR) (not_not.mpr ho), iff_of_false hg (not_not.mpr ho)⟩
  · have H := volume_first A t id hD hm (Eventually.of_forall ((regular_iff t).mpr ho))
    exact ⟨iff_of_true ⟨_, H.1 R hR.le⟩ ho, iff_of_true ⟨_, H.2.2.1⟩ ho⟩

/-- Under both regularity conditions, the local limits agree. The global
limits differ by c > 0. No relation between A, D and m is imposed. -/
theorem order_comparison (A t : ℝ) {D m : ℝ} (hD : 0 < D) (hm : 0 < m)
    (ht : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2) (ho : ¬ oddRoot t) :
    (∀ R : ℝ, 0 ≤ R →
      IteratedLimit (win A D m t R) atTop atTop (core A D R) ∧
      IteratedLimit (fun β N => win A D m t R N β) atTop atTop (core A D R)) ∧
    Tendsto (core A D) atTop (𝓝 (bulk A D)) ∧
    IteratedLimit (glob A D m t) atTop atTop (bulk A D - rotorContactSusceptibility m) ∧
    IteratedLimit (fun β N => glob A D m t N β) atTop atTop (bulk A D) ∧
    bulk A D - rotorContactSusceptibility m ≠ bulk A D := by
  have hv := volume_first A t id hD hm (Eventually.of_forall ((regular_iff t).mpr ho))
  have hs := cutoff_first A t hD hm ht
  exact ⟨fun R hR => ⟨hv.1 R hR, hs.1 R hR⟩, hs.2.1, hv.2.2.1, hs.2.2, hv.2.2.2.1⟩

end

/-- Source for the order-of-limits question, with an exponential replacing the contact term. -/
def t001_68_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Gapped.order_comparison"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 84
    lineEnd := 92
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.Gapped
