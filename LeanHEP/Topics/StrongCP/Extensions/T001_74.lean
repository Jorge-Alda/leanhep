/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_69

/-!
# Finite Bessel sums at arbitrary phase (T001-74)

Ai:2022htq, `CP_proceedings_arxiv.tex`, lines 120–160 (EQ-02 and EQ-03),
and line 172 (LIMIT-03).

We compare a symmetric finite sum with its full Fourier series along the
rays x = y M. The rate below compares the size of one boundary term with
that of the full sum. The two tails carry different phases, and their
cancellation has to be taken into account before dividing. For instance,
at θ = π/3 and y = 4/3 the leading coefficient vanishes every third
cutoff. In this subsequence the insertion eventually exceeds any fixed
bound in norm wherever its denominator is nonzero.

For relative convergence the rate is Φ(y) − (1 + cos θ)y. For the absolute
error one sets the cosine to zero. At θ = π we also determine the constant
in the location of the positive zero for odd M. Writing s = √(1 + λ⋆²)
and r = λ⋆/(1 + s), the constant is log(c⋆ √(2πs)/(1 + r)) / c⋆.
These ray limits and the iterated limit of LIMIT-03 are distinct prescriptions;
no equality or inequality between their values is asserted here.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_74

open Filter Topology Real Set
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
open LeanHEP.Topics.StrongCP.Extensions.T001_69

noncomputable section

/-- Relative exponential rate, allowing the cosine to be varied separately. -/
def rate (c y : ℝ) : ℝ := Phi y - (1 + c) * y

lemma rate_deriv (c : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (rate c) (PhiDeriv y - (1 + c)) y := by
  simpa [rate] using! (hasDerivAt_Phi hy).sub ((hasDerivAt_id' y).const_mul (1 + c))

lemma rate_mono {c : ℝ} (hc : c ≤ 1) : StrictMonoOn (rate c) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun y hy =>
    (rate_deriv c hy).continuousAt.continuousWithinAt) ?_
  intro y hy
  rw [interior_Ioi] at hy
  rw [(rate_deriv c hy).deriv]
  linarith [PhiDeriv_gt_two hy]

/-- At trivial phase there is no transition at a finite positive slope. -/
theorem rate_one_neg {y : ℝ} (hy : 0 < y) : rate 1 y < 0 := by
  have hr := rho_pos hy
  have hr' := rho_lt_one hy
  have he : √(1 + y ^ 2) - y < 1 - rho y := by
    rw [← one_sub_rho_div_one_add_rho hy, div_lt_iff₀ (by positivity)]
    nlinarith
  unfold rate Phi
  linarith [Real.log_le_sub_one_of_pos hr]

/-- For every other physical cosine, the rate crosses zero exactly once. -/
theorem unique_rate_zero {c : ℝ} (hc : -1 ≤ c) (hc' : c < 1) :
    ∃! y : ℝ, 0 < y ∧ rate c y = 0 := by
  let z := 1 + 3 / (1 - c)
  have hc0 : 0 < 1 - c := by linarith
  have hz : 1 < z := by dsimp [z]; exact lt_add_of_pos_right _ (by positivity)
  have hz0 : 0 < z := by linarith
  have hsmall : rate c (1 / 10) < 0 := by unfold rate; linarith [Phi_neg_small]
  have hlarge : 0 < rate c z := by
    have hs : √(1 + z ^ 2) ≤ z + 1 := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    have hs' : z ≤ √(1 + z ^ 2) := by
      rw [Real.le_sqrt hz0.le (by positivity)]
      linarith
    have hi : (rho z)⁻¹ ≤ 3 := by
      rw [rho, inv_div, div_le_iff₀ hz0]
      linarith
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (rho_pos hz0))
    rw [Real.log_inv] at hl
    have hd : (1 - c) * z = (1 - c) + 3 := by
      rw [show z = 1 + 3 / (1 - c) from rfl, mul_add, mul_one, mul_div_cancel₀ _ hc0.ne']
    unfold rate Phi
    linarith
  have hcont : ContinuousOn (rate c) (Icc (1 / 10) z) :=
    fun t ht => (rate_deriv c (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) ht.1)).continuousAt.continuousWithinAt
  obtain ⟨y, hy, he⟩ := intermediate_value_Ioo (by linarith : 1 / 10 ≤ z)
    hcont ⟨hsmall, hlarge⟩
  have hy0 : 0 < y := lt_trans (by norm_num : (0 : ℝ) < 1 / 10) hy.1
  exact ⟨y, ⟨hy0, he⟩, fun t ht => (rate_mono hc'.le).injOn ht.1 hy0 (ht.2.trans he.symm)⟩

theorem critical_iff (θ : ℝ) :
    (∃! y : ℝ, 0 < y ∧ rate (cos θ) y = 0) ↔ cos θ < 1 := by
  refine ⟨fun ⟨y, ⟨hy, h⟩, _⟩ => ?_, unique_rate_zero (neg_one_le_cos θ)⟩
  exact lt_of_le_of_ne (cos_le_one θ) (fun he => (rate_one_neg hy).ne (he ▸ h))

/-- The transition moves to larger slopes as the cosine increases.
This includes the comparison with the zero-cosine case on either side. -/
theorem critical_increasing {c d y z : ℝ} (hcd : c < d) (hd : d ≤ 1)
    (hy : 0 < y) (hz : 0 < z) (he : rate c y = 0) (hf : rate d z = 0) : y < z := by
  by_contra! h
  have H := (rate_mono hd).monotoneOn hz hy h
  unfold rate at *
  nlinarith

/-- Boundary term relative to the full transform. -/
def boundary (θ : ℝ) (M : ℕ) (x : ℝ) : ℝ := besselI M x / exp (x * cos θ)

theorem boundary_bounds (θ : ℝ) {M : ℕ} (hM : 1 ≤ M) {y : ℝ} (hy : 0 < y) :
    2 / (exp 1 * √(M : ℝ) * (1 + √(1 + y ^ 2))) * exp (M * rate (cos θ) y) <
        boundary θ M (y * M) ∧
    boundary θ M (y * M) < 1 / √(2 * π * M) * exp (M * rate (cos θ) y) := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hL := lt_exp_mul_besselI hM (mul_pos hy hM0)
  have hU := exp_mul_besselI_lt hM (mul_pos hy hM0)
  rw [mul_div_cancel_right₀ _ hM0.ne'] at hL hU
  have e : exp (M * rate (cos θ) y) =
      exp (M * Phi y) / (exp (y * M) * exp (y * M * cos θ)) := by
    rw [rate, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [boundary, e, ← mul_div_assoc, ← mul_div_assoc]
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hL (exp_pos (y * M * cos θ))]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hU (exp_pos (y * M * cos θ))]

def Z (θ : ℝ) (M : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ sectorWindow M, phaseExp θ ^ n * (besselI n x : ℂ)

theorem partition_Z (θ : ℝ) (M : ℕ) (x : ℝ) :
    partition coupling θ (M + 1) x 1 = Z θ M x := by
  rw [partition, strictWindow_succ]
  norm_num [Z, coupling, phase]

lemma Z_one (θ x : ℝ) :
    Z θ 1 x = ↑(besselI 0 x + 2 * cos θ * besselI 1 x) := by
  have he : (phaseExp θ)⁻¹ + phaseExp θ = 2 * (cos θ : ℂ) := by
    rw [phaseExp, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos, mul_comm Complex.I]
    ring_nf
  rw [Z, window_step _ 0, reflected]
  norm_num [sectorWindow]
  rw [Complex.ofReal_cos] at he
  linear_combination ↑(besselI 1 x) * he

/-- A zero of the complex partition function in the open interval (0,π).
There is such a phase at every sufficiently large positive x already at M=1. -/
theorem non_pi_zero : ∀ᶠ x in atTop, ∃ θ ∈ Ioo 0 π, partition coupling θ 2 x 1 = 0 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_negative (show Odd 1 by decide)] with x hx hneg
  have h0 : 0 < besselI 0 x := besselI_zero_pos x
  have h1 : 0 < besselI 1 x := by simpa using order_positive 1 hx
  have hneg' : besselI 0 x - 2 * besselI 1 x < 0 := by
    rw [D_step 0, D_base] at hneg
    norm_num at hneg
    linarith
  let t := -(besselI 0 x) / (2 * besselI 1 x)
  have ht : -1 < t := by rw [show t = _ from rfl, lt_div_iff₀ (by positivity)]; linarith
  have ht' : t < 1 := by unfold t; rw [div_lt_iff₀ (by positivity)]; linarith
  refine ⟨arccos t, ⟨Real.arccos_pos.mpr ht', Real.arccos_lt_pi.mpr ht⟩, ?_⟩
  rw [partition_Z _ 1, Z_one, Real.cos_arccos ht.le ht'.le]
  have he : t * (2 * besselI 1 x) = -(besselI 0 x) := div_mul_cancel₀ _ (by positivity)
  rw [show besselI 0 x + 2 * t * besselI 1 x = 0 by linarith, Complex.ofReal_zero]

lemma phase_norm (θ : ℝ) : ‖phaseExp θ‖ = 1 := by simp [phaseExp, Complex.norm_exp]

lemma Z_limit (θ x : ℝ) :
    Tendsto (fun N => Z θ N x) atTop (𝓝 (exp (x * cos θ) : ℂ)) := by
  have hw : Tendsto sectorWindow atTop atTop := by
    apply tendsto_atTop_finset_of_monotone
    · intro m n h
      exact Finset.Icc_subset_Icc (by omega) (by omega)
    · intro j
      exact ⟨j.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hs : Summable (fun n : ℤ => phaseExp θ ^ n * (besselI n x : ℂ)) := by
    apply Summable.of_norm
    simpa only [norm_mul, norm_zpow, phase_norm, one_zpow, one_mul, Complex.norm_real] using
      LeanHEP.Topics.StrongCP.Audits.R001_42.besselI_summable x
  have he : (∑' n : ℤ, phaseExp θ ^ n * (besselI n x : ℂ)) = ↑(exp (x * cos θ)) := by
    rw [← LeanHEP.Topics.StrongCP.Audits.R001_42.besselI_series x θ]
    exact tsum_congr fun n => by rw [phaseExp_zpow, mul_comm]
  rw [← he]
  exact hs.hasSum.comp hw

lemma ratio_le {N M : ℕ} (hM : 1 ≤ M) (hN : M ≤ N) {x : ℝ} (hx : 0 < x) :
    besselRatio N x ≤ rho (x / M) := by
  induction N, hN using Nat.le_induction with
  | base => exact (besselRatio_lt_rho hM hx).le
  | succ N _ ih =>
    have h := besselRatio_strictAnti (N+1) (Nat.succ_pos N) hx
    rw [Nat.add_sub_cancel] at h
    exact h.le.trans ih

lemma order_step {N M : ℕ} (hM : 1 ≤ M) (hN : M ≤ N) {x : ℝ} (hx : 0 < x) :
    besselI (↑(N+1 : ℕ)) x ≤ rho (x / M) * besselI N x :=
  (div_le_iff₀ (order_positive N hx)).mp (ratio_le hM hN hx)

lemma Z_step (θ : ℝ) (N : ℕ) (x : ℝ) :
    Z θ (N+1) x = Z θ N x +
      ((phaseExp θ)⁻¹ ^ (N+1) + phaseExp θ ^ (N+1)) * ↑(besselI (↑(N+1 : ℕ)) x) := by
  rw [Z, window_step, reflected, zpow_neg, zpow_natCast, ← inv_pow, Z]
  ring

lemma Z_step_bound (θ : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    ‖Z θ (N+1) x - Z θ N x‖ ≤ 2 * besselI (↑(N+1 : ℕ)) x := by
  rw [Z_step, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (order_positive (N+1) hx)]
  apply mul_le_mul_of_nonneg_right _ (order_positive (N+1) hx).le
  refine (norm_add_le _ _).trans ?_
  simp [norm_pow, phase_norm]
  norm_num

/-- All finite intermediate cutoffs are bounded by a telescoping majorant. -/
lemma Z_tail_finite (θ : ℝ) {M N : ℕ} (hM : 1 ≤ M) (hN : M ≤ N) {x : ℝ} (hx : 0 < x) :
    (1 - rho (x / M)) * ‖Z θ N x - Z θ M x‖ ≤
      2 * rho (x / M) * (besselI M x - besselI N x) := by
  have hp := rho_lt_one (div_pos hx (Nat.cast_pos.mpr hM : (0 : ℝ) < M))
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have ht := dist_triangle (Z θ (N+1) x) (Z θ N x) (Z θ M x)
    simp only [dist_eq_norm] at ht
    have h := ht.trans (add_le_add_left (Z_step_bound θ N hx) _)
    apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp.le)).trans
    nlinarith [order_step hM hN hx]

/-- Absolute error in the partition function. It holds also at its zeros. -/
theorem Z_tail (θ : ℝ) {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    ‖Z θ M x - ↑(exp (x * cos θ))‖ ≤
      2 * rho (x / M) / (1 - rho (x / M)) * besselI M x := by
  have h := ((Z_limit θ x).sub_const (Z θ M x)).norm.const_mul (1 - rho (x / M))
  have g := ((order_tendsto_zero hx.le).const_sub (besselI M x)).const_mul (2 * rho (x / M))
  have hh := le_of_tendsto_of_tendsto h g
    ((eventually_ge_atTop M).mono fun _ hN => Z_tail_finite θ hM hN hx)
  rw [norm_sub_rev, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr (rho_lt_one
    (div_pos hx (Nat.cast_pos.mpr hM : (0 : ℝ) < M)))), mul_comm]
  simpa only [sub_zero] using hh

/-- Telescoping the shift by one place across the symmetric window. -/
lemma shift (f : ℤ → ℂ) (M : ℕ) :
    (∑ n ∈ sectorWindow M, f (n+1)) = (∑ n ∈ sectorWindow M, f n) +
      (f (M+1) - f (-↑M)) := by
  induction M with
  | zero => simp [sectorWindow]
  | succ M ih =>
    rw [window_step, window_step f, ih, show -(↑(M+1 : ℕ) : ℤ)+1 = -↑M by omega,
      show (↑(M+1 : ℕ) : ℤ) = ↑M+1 by omega]
    ring

lemma shift_back (f : ℤ → ℂ) (M : ℕ) :
    (∑ n ∈ sectorWindow M, f (n-1)) = (∑ n ∈ sectorWindow M, f n) +
      (f (-↑M-1) - f M) := by
  have h := shift (fun n => f (n-1)) M
  simp only [add_sub_cancel_right] at h
  linear_combination -h

lemma insertion_term (n : ℤ) (x : ℝ) :
    (n : ℂ) * ↑(besselI n x) / 2 + avg n x * ↑x =
    ↑x * (3 * ↑(besselI (n-1) x) + ↑(besselI (n+1) x)) / 4 := by
  have h : (n : ℝ) * besselI n x = x / 2 * (besselI (n-1) x - besselI (n+1) x) := by
    rw [besselI, besselI, besselI, ← sub_div, ← mul_div_assoc, ← mul_div_assoc, coeff_recurrence]
  have hh := congrArg Complex.ofReal h
  unfold avg
  push_cast at hh ⊢
  linear_combination hh / 2

/-- The order shift in the Wirtinger derivative is asymmetric. -/
def main (θ : ℝ) : ℂ := (3 * phaseExp θ + (phaseExp θ)⁻¹) / 4

def term (θ x : ℝ) (n : ℤ) := phaseExp θ ^ n * (besselI n x : ℂ)

def correction (θ : ℝ) (M : ℕ) (x : ℝ) : ℂ :=
  (3 * phaseExp θ * (term θ x (-↑M-1) - term θ x M) +
    (phaseExp θ)⁻¹ * (term θ x (M+1) - term θ x (-↑M))) / 4

lemma derivative_edge (θ : ℝ) (M : ℕ) (x : ℝ) :
    wirtinger (partition coupling θ (M+1) x) 1 =
      ↑x * (main θ * Z θ M x + correction θ M x) := by
  rw [partition_wirtinger one_ne_zero coupling_deriv, strictWindow_succ]
  have he (n : ℤ) :
      phaseExp θ ^ n * ((n : ℂ) * ↑(besselI n x) / 2 + avg n x * ↑x) =
      (x : ℂ) / 4 * (3 * phaseExp θ * term θ x (n-1) + (phaseExp θ)⁻¹ * term θ x (n+1)) := by
    rw [insertion_term, term, term, zpow_sub₀ (phaseExp_ne_zero θ),
      zpow_add₀ (phaseExp_ne_zero θ), zpow_one]
    field_simp [phaseExp_ne_zero θ]
  norm_num [coupling, phase]
  simp only [he, ← Finset.mul_sum, Finset.sum_add_distrib, shift_back, shift]
  change (x : ℂ) / 4 * (3 * phaseExp θ * (Z θ M x + _) +
    (phaseExp θ)⁻¹ * (Z θ M x + _)) = _
  unfold correction main
  ring

theorem insertion_edge (θ : ℝ) (M : ℕ) {x : ℝ} (hx : 0 < x)
    (hz : Z θ M x ≠ 0) :
    rightInsertion coupling θ 1 (M+1) x = -main θ - correction θ M x / Z θ M x := by
  rw [rightInsertion, derivative_edge, partition_Z]
  field_simp [Complex.ofReal_ne_zero.mpr hx.ne', hz]
  ring

lemma term_norm (θ : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ‖term θ x n‖ = besselI n x ∧ ‖term θ x (-↑n)‖ = besselI n x := by
  simp [term, reflected, phase_norm, Real.norm_eq_abs, abs_of_pos (order_positive n hx)]

lemma correction_bound (θ : ℝ) {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    ‖correction θ M x‖ ≤ 2 * besselI M x := by
  have hp := order_positive M hx
  have hstep := (order_step hM le_rfl hx).trans
    (mul_le_of_le_one_left hp.le (rho_lt_one
      (div_pos hx (Nat.cast_pos.mpr hM : (0 : ℝ) < M))).le)
  have he : ‖term θ x (-↑M-1) - term θ x M‖ ≤ 2 * besselI M x := by
    apply (norm_sub_le _ _).trans
    rw [show -(↑M : ℤ)-1 = -↑(M+1 : ℕ) by omega, (term_norm θ hx _).2, (term_norm θ hx _).1]
    linarith
  have hf : ‖term θ x (M+1) - term θ x (-↑M)‖ ≤ 2 * besselI M x := by
    apply (norm_sub_le _ _).trans
    rw [show (↑M : ℤ)+1 = ↑(M+1 : ℕ) by omega, (term_norm θ hx _).1, (term_norm θ hx _).2]
    linarith
  rw [correction, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_iff₀ (by norm_num)]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, norm_mul, phase_norm, norm_inv, phase_norm,
    show ‖(3 : ℂ)‖ = 3 by norm_num, inv_one]
  linarith

def tailFactor (y : ℝ) : ℝ := 2 * rho y / (1 - rho y)

def envelope (θ y : ℝ) (M : ℕ) : ℝ := 1 / √(2 * π * M) * exp (M * rate (cos θ) y)

lemma tailFactor_pos {y : ℝ} (hy : 0 < y) : 0 < tailFactor y :=
  div_pos (mul_pos two_pos (rho_pos hy)) (sub_pos.mpr (rho_lt_one hy))

theorem partition_ray_bound (θ : ℝ) {y : ℝ} (hy : 0 < y) {M : ℕ} (hM : 1 ≤ M) :
    ‖Z θ M (y * M) / (exp (y * M * cos θ) : ℂ) - 1‖ ≤ tailFactor y * envelope θ y M := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h := Z_tail θ hM (mul_pos hy hM0)
  rw [mul_div_cancel_right₀ _ hM0.ne'] at h
  rw [div_sub_one (Complex.ofReal_ne_zero.mpr (exp_pos _).ne'), norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  apply (div_le_div_of_nonneg_right h (exp_pos _).le).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (boundary_bounds θ hM hy).2.le (tailFactor_pos hy).le

/-- An explicit finite-M criterion simultaneously controls the denominator
and the right insertion. Its hypothesis holds eventually up to and including
the critical ray. -/
theorem insertion_ray_bound (θ : ℝ) {y : ℝ} (hy : 0 < y) {M : ℕ} (hM : 1 ≤ M)
    (he : tailFactor y * envelope θ y M ≤ 1 / 2) :
    partition coupling θ (M + 1) (y * M) 1 ≠ 0 ∧
    ‖rightInsertion coupling θ 1 (M + 1) (y * M) - (-main θ)‖ ≤ 4 * envelope θ y M := by
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hx := mul_pos hy hM0
  have ht := (partition_ray_bound θ hy hM).trans he
  have hl := norm_sub_norm_le (1 : ℂ) (Z θ M (y*M) / (exp (y*M*cos θ) : ℂ))
  rw [norm_sub_rev] at hl
  have hq := hl.trans ht
  rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at hq
  have hd : exp (y * M * cos θ) / 2 ≤ ‖Z θ M (y * M)‖ := by
    have H : 1 / 2 ≤ ‖Z θ M (y * M)‖ / exp (y * M * cos θ) := by linarith
    linarith [(le_div_iff₀ (exp_pos _)).mp H]
  have hp := lt_of_lt_of_le (half_pos (exp_pos _)) hd
  have hz := norm_pos_iff.mp hp
  rw [partition_Z, insertion_edge θ M hx hz, sub_right_comm, sub_self, zero_sub, norm_neg, norm_div]
  refine ⟨hz, ?_⟩
  have hb : besselI M (y*M) / exp (y*M*cos θ) ≤ envelope θ y M :=
    (boundary_bounds θ hM hy).2.le
  apply (div_le_div₀ (mul_nonneg zero_le_two (order_positive M hx).le) (correction_bound θ hM hx)
    (half_pos (exp_pos _)) hd).trans
  rw [show 2 * besselI M (y*M) / (exp (y*M*cos θ) / 2) =
    4 * (besselI M (y*M) / exp (y*M*cos θ)) by ring]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

/-- Formal envelope limit for the nonpositive-rate regime. The intended physical
interpretation requires `y > 0`; for `y ≤ 0`, `Phi` and `rate` use totalized `log` and
this statement carries no physical asymptotic meaning. -/
lemma envelope_limit {θ y : ℝ} (h : rate (cos θ) y ≤ 0) :
    Tendsto (envelope θ y) atTop (𝓝 0) := by
  have hu : Tendsto (fun M : ℕ => 1 / √(2 * π * (M : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * π)))
  refine squeeze_zero (fun M => by unfold envelope; positivity) (fun M => ?_) hu
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h))

theorem subcritical_and_critical {θ y : ℝ} (hy : 0 < y) (h : rate (cos θ) y ≤ 0) :
    (∀ᶠ M : ℕ in atTop, partition coupling θ (M+1) (y*M) 1 ≠ 0) ∧
    Tendsto (fun M : ℕ => Z θ M (y*M) / (exp (y*M*cos θ) : ℂ)) atTop (𝓝 1) ∧
    Tendsto (fun M : ℕ => rightInsertion coupling θ 1 (M+1) (y*M)) atTop (𝓝 (-main θ)) := by
  have he := envelope_limit h
  have ht := he.const_mul (tailFactor y)
  have hc := he.const_mul 4
  rw [mul_zero] at ht hc
  have hh := ((eventually_ge_atTop (1 : ℕ)).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).mono
      fun _ hM => insertion_ray_bound θ hy hM.1 hM.2.le
  refine ⟨hh.mono fun _ hM => hM.1, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun _ hM => partition_ray_bound θ hy hM) ht
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hh.mono fun _ hM => hM.2) hc

/-- The geometric factor contributed by one of the two ends of the window. -/
def geometricTail (w : ℂ) (q : ℝ) : ℂ := w * q / (1 - w * q)

def tailCoeff (θ : ℝ) (N : ℕ) (q : ℝ) : ℂ :=
  phaseExp θ ^ N * geometricTail (phaseExp θ) q +
    (phaseExp θ)⁻¹ ^ N * geometricTail (phaseExp θ)⁻¹ q

/-- Keeping the oscillatory coefficient gives an absolute estimate also
when the leading contributions from the two ends cancel. -/
def adjusted (θ q x : ℝ) (N : ℕ) : ℂ :=
  Z θ N x + tailCoeff θ N q * (besselI N x : ℂ)

lemma ratio_error_aux {M N : ℕ} (hM : 1 ≤ M) (hN : M ≤ N) {x : ℝ} (hx : 0 < x) :
    (M : ℝ) * (rho (x / M) - besselRatio N x) ≤
      ((N : ℝ) - M + 1) * rho (x / M) := by
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hn : (M : ℝ) ≤ N := by exact_mod_cast hN
  have hd : (M : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hd' := div_le_div_of_nonneg_left hx.le hm hd
  have hs : √(1 + (x / (N + 1 : ℝ)) ^ 2) ≤ √(1 + (x / M) ^ 2) :=
    Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (by positivity) hd' 2) _)
  have he (t : ℝ) (ht : 0 < t) :
      t * rho (x / t) = x / (1 + √(1 + (x / t) ^ 2)) := by
    rw [rho, ← mul_div_assoc, mul_div_cancel₀ _ ht.ne']
  have hb : (M : ℝ) * rho (x / M) ≤ ((N : ℝ) + 1) * besselRatio N x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (rho_lt_besselRatio N hx).le (by positivity))
    rw [he _ hm, he _ (by positivity)]
    exact div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (ratio_le hM hN hx))]

lemma ratio_error {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    |besselRatio M x - rho (x / M)| ≤ rho (x / M) / (M : ℝ) := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ratio_le hM le_rfl hx)),
    le_div_iff₀ (Nat.cast_pos.mpr hM : (0 : ℝ) < M), mul_comm]
  simpa only [sub_self, zero_add, one_mul] using ratio_error_aux hM le_rfl hx

lemma geom_den {w : ℂ} (hw : ‖w‖ = 1) {q : ℝ} (hq : 0 ≤ q) :
    1 - q ≤ ‖1 - w * q‖ := by
  simpa only [norm_one, norm_mul, hw, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hq] using norm_sub_norm_le (1 : ℂ) (w * (q : ℂ))

lemma geom_ne {w : ℂ} (hw : ‖w‖ = 1) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    1 - w * q ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hq').trans_le (geom_den hw hq))

lemma geom_step (w : ℂ) (hw : ‖w‖ = 1) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (N : ℕ) (u v : ℂ) :
    w ^ (N+1) * v + w ^ (N+1) * geometricTail w q * v -
      w ^ N * geometricTail w q * u = w ^ (N+1) / (1 - w * q) * (v - q * u) := by
  rw [geometricTail, pow_succ]
  field_simp [geom_ne hw hq hq']
  ring

lemma geom_factor_bound (w : ℂ) (hw : ‖w‖ = 1) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (N : ℕ) : ‖w ^ N / (1 - w * q)‖ ≤ 1 / (1 - q) := by
  rw [norm_div, norm_pow, hw, one_pow]
  exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hq') (geom_den hw hq)

lemma adjusted_step_bound (θ : ℝ) {M N : ℕ} (hM : 1 ≤ M) (hN : M ≤ N)
    {x : ℝ} (hx : 0 < x) :
    let q := rho (x / M)
    ‖adjusted θ q x (N + 1) - adjusted θ q x N‖ ≤
      2 / (1 - q) * (((N : ℝ) - M + 1) * q / M * besselI N x) := by
  intro q
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq : 0 ≤ q := (rho_pos (div_pos hx hm)).le
  have hq' : q < 1 := rho_lt_one (div_pos hx hm)
  have hi := order_positive N hx
  have hw := phase_norm θ
  have hw' : ‖(phaseExp θ)⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  let w := phaseExp θ
  let v : ℂ := besselI (↑(N+1 : ℕ)) x
  let u : ℂ := besselI N x
  have he : adjusted θ q x (N + 1) - adjusted θ q x N =
      (w ^ (N+1) / (1 - w * q) + w⁻¹ ^ (N+1) / (1 - w⁻¹ * q)) * (v - q * u) := by
    rw [add_mul _ _ (v - q * u), ← geom_step w hw hq hq', ← geom_step w⁻¹ hw' hq hq']
    unfold adjusted tailCoeff w v u
    rw [Z_step]
    ring
  rw [he, norm_mul]
  have hb : ‖w ^ (N+1) / (1 - w * q) + w⁻¹ ^ (N+1) / (1 - w⁻¹ * q)‖ ≤ 2 / (1 - q) :=
    (norm_add_le _ _).trans ((add_le_add (geom_factor_bound w hw hq hq' _)
      (geom_factor_bound w⁻¹ hw' hq hq' _)).trans_eq (by ring))
  refine mul_le_mul hb ?_ (norm_nonneg _) (by have := sub_pos.mpr hq'; positivity)
  have hstep : besselI (↑(N+1 : ℕ)) x ≤ q * besselI N x := order_step hM hN hx
  have ha : q - besselRatio N x ≤ ((N : ℝ) - M + 1) * q / M := by
    rw [le_div_iff₀ hm, mul_comm]
    exact ratio_error_aux hM hN hx
  unfold v u
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hstep)]
  have he' := mul_le_mul_of_nonneg_right ha hi.le
  rwa [sub_mul, besselRatio, div_mul_cancel₀ _ hi.ne'] at he'

/-- The factor linear in N−M accounts for the variation of the Bessel
ratio along the tail. Its first difference absorbs the error at each step. -/
def tailMajorant (M : ℕ) (q x : ℝ) (N : ℕ) : ℝ :=
  2 * q / ((1 - q) ^ 3 * M) * (((N : ℝ) - M) * (1 - q) + 1) * besselI N x

lemma tailMajorant_step (θ : ℝ) {M N : ℕ} (hM : 1 ≤ M) (hN : M ≤ N)
    {x : ℝ} (hx : 0 < x) :
    let q := rho (x / M)
    ‖adjusted θ q x (N + 1) - adjusted θ q x N‖ + tailMajorant M q x (N + 1) ≤
      tailMajorant M q x N := by
  intro q
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hn : (M : ℝ) ≤ N := by exact_mod_cast hN
  have hq : 0 ≤ q := (rho_pos (div_pos hx hm)).le
  have hq' : 0 < 1 - q := sub_pos.mpr (rho_lt_one (div_pos hx hm))
  have hd : 0 ≤ (N : ℝ) + 1 - M := by linarith
  have hb : 0 ≤ 2 * q / ((1 - q) ^ 3 * M) * (((N : ℝ) + 1 - M) * (1 - q) + 1) := by
    positivity
  have hh : besselI (↑(N+1 : ℕ)) x ≤ q * besselI N x := order_step hM hN hx
  have he : ‖adjusted θ q x (N + 1) - adjusted θ q x N‖ ≤
      2 / (1 - q) * (((N : ℝ) - M + 1) * q / M * besselI N x) :=
    adjusted_step_bound θ hM hN hx
  unfold tailMajorant
  rw [Nat.cast_add, Nat.cast_one]
  refine (add_le_add he (mul_le_mul_of_nonneg_left hh hb)).trans_eq ?_
  field_simp
  ring

lemma adjusted_finite (θ : ℝ) {M N : ℕ} (hM : 1 ≤ M) (hN : M ≤ N)
    {x : ℝ} (hx : 0 < x) :
    let q := rho (x / M)
    ‖adjusted θ q x N - adjusted θ q x M‖ + tailMajorant M q x N ≤ tailMajorant M q x M := by
  intro q
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have ht := dist_triangle (adjusted θ q x (N+1)) (adjusted θ q x N) (adjusted θ q x M)
    simp only [dist_eq_norm] at ht
    have hs : ‖adjusted θ q x (N+1) - adjusted θ q x N‖ + tailMajorant M q x (N+1) ≤
        tailMajorant M q x N := tailMajorant_step θ hM hN hx
    linarith

/-- Formal adjusted-sum limit. The tail interpretation requires `x > 0` and `0 ≤ q < 1`;
the theorem's arbitrary-`q` form relies on totalized geometric denominators and must not
be read as a physical tail estimate for `q ≥ 1` or `q < 0`. -/
lemma adjusted_limit (θ q : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (adjusted θ q x) atTop (𝓝 (exp (x * cos θ) : ℂ)) := by
  let C := ‖geometricTail (phaseExp θ) q‖ + ‖geometricTail (phaseExp θ)⁻¹ q‖
  have ht : Tendsto (fun N : ℕ => tailCoeff θ N q * (besselI N x : ℂ)) atTop (𝓝 0) := by
    have h := (order_tendsto_zero hx.le).const_mul C
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards with N
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (order_positive N hx)]
    apply mul_le_mul_of_nonneg_right _ (order_positive N hx).le
    unfold tailCoeff
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, phase_norm, norm_inv, inv_one, one_pow, one_mul, C, le_refl]
  simpa only [add_zero] using! (Z_limit θ x).add ht

/-- Uniform in the phase `θ`, and valid for every `x > 0` with `x`-dependent
constants. On a fixed ray the absolute error after division by `I_M` is at most
`2q/((1−q)³M)`. No lower bound on the oscillatory coefficient is assumed. The
bound is not uniform in the slope: it degenerates as `q = ρ(x/M) → 1` and near
the rate threshold. -/
theorem corrected_tail (θ : ℝ) {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    let q := rho (x / M)
    ‖Z θ M x + tailCoeff θ M q * (besselI M x : ℂ) - ↑(exp (x * cos θ))‖ ≤
      2 * q / ((1 - q) ^ 3 * (M : ℝ)) * besselI M x := by
  intro q
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hq : 0 ≤ q := (rho_pos (div_pos hx hm)).le
  have hq' : 0 < 1 - q := sub_pos.mpr (rho_lt_one (div_pos hx hm))
  have ht := ((adjusted_limit θ q hx).sub_const (adjusted θ q x M)).norm
  rw [norm_sub_rev]
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop M] with N hN
  have hd : 0 ≤ (N : ℝ) - M := sub_nonneg.mpr (by exact_mod_cast hN)
  have hi := order_positive N hx
  have ha : 0 ≤ tailMajorant M q x N := by unfold tailMajorant; positivity
  have he : ‖adjusted θ q x N - adjusted θ q x M‖ + tailMajorant M q x N ≤
      tailMajorant M q x M := adjusted_finite θ hM hN hx
  have hb := (le_add_of_nonneg_right ha).trans he
  simpa only [tailMajorant, sub_self, zero_mul, zero_add, mul_one] using hb

/-! ## The supercritical regime

The natural scale is now the Bessel coefficient at the cutoff. On this
scale we can bound the error uniformly even where the leading terms
cancel. The quotient requires a further lower bound on their sum. -/

/-- Error in replacing the full sum by zero in units of the boundary
coefficient. The bound uses `1 + t ≤ exp t` for `t > 0`. -/
def fullError (θ y : ℝ) (M : ℕ) : ℝ :=
  (exp 1 * (1 + √(1 + y ^ 2)) / (2 * rate (cos θ) y)) / √(M : ℝ)

def superError (θ y : ℝ) (M : ℕ) : ℝ :=
  2 * rho y / ((1 - rho y) ^ 3 * M) + fullError θ y M

theorem full_bound {θ y : ℝ} (hy : 0 < y) (hr : 0 < rate (cos θ) y)
    {M : ℕ} (hM : 1 ≤ M) :
    exp (y * M * cos θ) / besselI M (y*M) ≤ fullError θ y M := by
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hI := order_positive M (mul_pos hy hp)
  have hc := (boundary_bounds θ hM hy).1
  have ht := Real.add_one_le_exp ((M : ℝ) * rate (cos θ) y)
  have H := (mul_le_mul_of_nonneg_left (show (M : ℝ) * rate (cos θ) y ≤
    exp (M * rate (cos θ) y) by linarith)
    (show 0 ≤ 2 / (exp 1 * √(M : ℝ) * (1 + √(1 + y ^ 2))) by positivity)).trans hc.le
  rw [← inv_div]
  refine (inv_anti₀ (by positivity) H).trans_eq ?_
  unfold fullError
  have hs := Real.sq_sqrt hp.le
  field_simp
  nlinarith [congrArg (fun t => exp 1 * (1 + √(1 + y ^ 2)) * t) hs]

/-- Formal `superError` limit. Its use as a supercritical error bound requires `y > 0`
and `0 < rate (cos θ) y`; outside that regime, totalized division can make the statement
formally true without providing a physical bound. -/
theorem superError_limit (θ y : ℝ) : Tendsto (superError θ y) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := 2 * rho y / (1 - rho y) ^ 3)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have g : Tendsto (fullError θ y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [superError, div_div, Pi.add_def, zero_add] using! h.add g

/-- Uniform *absolute* approximation after scaling by the boundary term. -/
theorem supercritical_partition {θ y : ℝ} (hy : 0 < y) (hr : 0 < rate (cos θ) y)
    {M : ℕ} (hM : 1 ≤ M) :
    ‖Z θ M (y * M) / (besselI M (y*M) : ℂ) + tailCoeff θ M (rho y)‖ ≤
      superError θ y M := by
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hx := mul_pos hy hp
  have hI := order_positive M hx
  have hb := corrected_tail θ hM hx
  dsimp only at hb
  rw [mul_div_cancel_right₀ _ hp.ne'] at hb
  let B : ℂ := besselI M (y*M)
  let A : ℂ := exp (y*M*cos θ)
  let t := tailCoeff θ M (rho y)
  have hB : B ≠ 0 := Complex.ofReal_ne_zero.mpr hI.ne'
  have hn : ‖B‖ = besselI M (y*M) := by
    rw [show B = (besselI M (y*M) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI]
  have hA : ‖A‖ = exp (y*M*cos θ) := by
    unfold A
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rw [show Z θ M (y*M) / B + t =
      (Z θ M (y*M) + t * B - A) / B + A / B by field_simp; ring]
  apply (norm_add_le _ _).trans
  rw [norm_div, norm_div A, hn, hA]
  exact add_le_add ((div_le_iff₀ hI).mpr hb) (full_bound hy hr hM)

def edgeModel (θ : ℝ) (M : ℕ) (q : ℝ) : ℂ :=
  (3 * phaseExp θ * (phaseExp θ ^ (-(M : ℤ)-1) * q - phaseExp θ ^ (M : ℤ)) +
    (phaseExp θ)⁻¹ * (phaseExp θ ^ ((M : ℤ)+1) * q - phaseExp θ ^ (-(M : ℤ)))) / 4

lemma scaled_correction (θ : ℝ) (M : ℕ) {x : ℝ} (hx : 0 < x) :
    correction θ M x / (besselI M x : ℂ) = edgeModel θ M (besselRatio M x) := by
  have hi := Complex.ofReal_ne_zero.mpr (order_positive M hx).ne'
  unfold correction edgeModel term besselRatio
  rw [show -(↑M : ℤ)-1 = -↑(M+1 : ℕ) by omega, show (↑M : ℤ)+1 = ↑(M+1 : ℕ) by omega,
    reflected, reflected, Complex.ofReal_div]
  field_simp

lemma edgeModel_lipschitz (θ : ℝ) (M : ℕ) (u v : ℝ) :
    ‖edgeModel θ M u - edgeModel θ M v‖ ≤ |u-v| := by
  let w := phaseExp θ
  have hw : ‖w‖ = 1 := phase_norm θ
  have h : ‖3 * w * w ^ (-(M : ℤ)-1) + w⁻¹ * w ^ ((M : ℤ)+1)‖ ≤ 4 := by
    apply (norm_add_le _ _).trans
    norm_num [norm_mul, norm_zpow, hw]
  rw [show edgeModel θ M u - edgeModel θ M v =
      (3 * w * w ^ (-(M : ℤ)-1) + w⁻¹ * w ^ ((M : ℤ)+1)) * ↑(u-v) / 4 by
    unfold edgeModel w; push_cast; ring]
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show ‖(4 : ℂ)‖ = 4 by norm_num, div_le_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- Denominator separation and a perturbation estimate for the quotient.
We isolate this algebraic step to keep the size assumption explicit. -/
lemma separated_quotient {a b u v : ℂ} {d ε η : ℝ} (hd : 0 < d) (hb : d ≤ ‖b‖)
    (he : ‖a + b‖ ≤ ε) (hs : ε ≤ d / 2) (hu : ‖u‖ ≤ 2) (hv : ‖u-v‖ ≤ η) :
    d / 2 ≤ ‖a‖ ∧ ‖-u / a - v / b‖ ≤ 2 * ε / (d / 2 * d) + η / d := by
  have ha : d / 2 ≤ ‖a‖ := by
    have H := norm_sub_norm_le b (-a)
    rw [norm_neg, sub_neg_eq_add, add_comm b a] at H
    linarith
  have ha' := norm_pos_iff.mp ((half_pos hd).trans_le ha)
  have hb' := norm_pos_iff.mp (hd.trans_le hb)
  refine ⟨ha, ?_⟩
  rw [show -u / a - v / b = -u * (a+b) / (a * b) + (u-v) / b by field_simp; ring]
  apply (norm_add_le _ _).trans
  rw [norm_div, norm_div, norm_mul, norm_mul, norm_neg]
  refine add_le_add (div_le_div₀ (mul_nonneg zero_le_two ((norm_nonneg _).trans he))
      (mul_le_mul hu he (norm_nonneg _) (by norm_num)) (by positivity)
      (mul_le_mul ha hb hd.le (norm_nonneg _))) ?_
  exact div_le_div₀ ((norm_nonneg _).trans hv) hv hd hb

/-- Uniform error in the right insertion wherever the leading oscillatory
coefficient stays a distance d from zero. The expression approximating
the insertion depends on M. -/
theorem supercritical_insertion {θ y d : ℝ} (hy : 0 < y) (hr : 0 < rate (cos θ) y)
    (hd : 0 < d) {M : ℕ} (hM : 1 ≤ M) (hb : d ≤ ‖tailCoeff θ M (rho y)‖)
    (hs : superError θ y M ≤ d / 2) :
    partition coupling θ (M + 1) (y * M) 1 ≠ 0 ∧
    d / 2 ≤ ‖Z θ M (y*M) / (besselI M (y*M) : ℂ)‖ ∧
    ‖rightInsertion coupling θ 1 (M+1) (y*M) -
      (-main θ + edgeModel θ M (rho y) / tailCoeff θ M (rho y))‖ ≤
      2 * superError θ y M / (d / 2 * d) + rho y / (M : ℝ) / d := by
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hx := mul_pos hy hp
  have hI := order_positive M hx
  have hu : ‖correction θ M (y*M) / (besselI M (y*M) : ℂ)‖ ≤ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI, div_le_iff₀ hI]
    exact correction_bound θ hM hx
  have hv : ‖correction θ M (y*M) / (besselI M (y*M) : ℂ) - edgeModel θ M (rho y)‖ ≤
      rho y / (M : ℝ) := by
    rw [scaled_correction θ M hx]
    have he := ratio_error hM hx
    rw [mul_div_cancel_right₀ _ hp.ne'] at he
    exact (edgeModel_lipschitz θ M _ _).trans he
  obtain ⟨hZ, hQ⟩ := separated_quotient hd hb (supercritical_partition hy hr hM) hs hu hv
  have hz := (div_ne_zero_iff.mp (norm_pos_iff.mp ((half_pos hd).trans_le hZ))).1
  refine ⟨by rwa [partition_Z], hZ, ?_⟩
  rw [insertion_edge θ M hx hz, sub_add_eq_sub_sub, sub_right_comm (-main θ) _ (-main θ), sub_self, zero_sub]
  rw [neg_div, div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hI.ne')] at hQ
  exact hQ

lemma full_limit {θ y : ℝ} (hy : 0 < y) (hr : 0 < rate (cos θ) y) :
    Tendsto (fun M : ℕ => exp (y * M * cos θ) / besselI M (y*M)) atTop (𝓝 0) := by
  have g : Tendsto (fullError θ y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' ?_ ((eventually_ge_atTop 1).mono fun _ hM => full_bound hy hr hM) g
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact div_nonneg (exp_pos _).le (order_positive M (mul_pos hy (Nat.cast_pos.mpr hM))).le

open scoped ComplexConjugate

lemma term_conj (θ x : ℝ) (n : ℤ) : conj (term θ x n) = term θ x (-n) := by
  simp only [term, phaseExp_zpow, reflected, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, map_intCast, Int.cast_neg, neg_mul, mul_neg]

lemma main_ne (θ : ℝ) : main θ ≠ 0 := by
  have h := norm_sub_le_norm_add (3 * phaseExp θ) (phaseExp θ)⁻¹
  rw [norm_mul, norm_inv, phase_norm, show ‖(3 : ℂ)‖ = 3 by norm_num] at h
  exact div_ne_zero (norm_pos_iff.mp (by linarith)) (by norm_num)

/-- Reflection makes the two edge differences equal in norm. Their
coefficients in the mass derivative are 3 and 1, so that they cannot
cancel completely. -/
theorem correction_lower (θ : ℝ) {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    (1 - rho (x / M)) / 2 * besselI M x ≤ ‖correction θ M x‖ := by
  let a := term θ x (-↑M-1) - term θ x M
  let b := term θ x (M+1) - term θ x (-↑M)
  have he : conj a = b := by
    unfold a b
    rw [map_sub, term_conj, term_conj, show -(-(↑M : ℤ)-1) = ↑M+1 by omega]
  have hb : ‖b‖ = ‖a‖ := by rw [← he, RCLike.norm_conj]
  have ha : besselI M x - besselI (↑(M+1 : ℕ)) x ≤ ‖a‖ := by
    unfold a
    rw [norm_sub_rev, show -(↑M : ℤ)-1 = -↑(M+1 : ℕ) by omega,
      ← (term_norm θ hx _).1, ← (term_norm θ hx (M+1)).2]
    exact norm_sub_norm_le _ _
  have h := norm_sub_le_norm_add (3 * phaseExp θ * a) ((phaseExp θ)⁻¹ * b)
  rw [norm_mul, norm_mul, norm_mul, norm_inv, phase_norm, hb, show ‖(3 : ℂ)‖ = 3 by norm_num,
    inv_one, mul_one, one_mul] at h
  change _ ≤ ‖(3 * phaseExp θ * a + (phaseExp θ)⁻¹ * b) / 4‖
  rw [norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num, le_div_iff₀ (by norm_num)]
  linarith [order_step hM le_rfl hx]

/-- At every regular cutoff above threshold the insertion stays away
from its full-series value by a fixed positive distance for all large M. -/
theorem supercritical_gap {θ y : ℝ} (hy : 0 < y) (hr : 0 < rate (cos θ) y) :
    ∀ᶠ M : ℕ in atTop, Z θ M (y*M) ≠ 0 →
      (1 - rho y) / 2 / (tailFactor y + 1) ≤
        ‖rightInsertion coupling θ 1 (M+1) (y*M) - (-main θ)‖ := by
  filter_upwards [eventually_ge_atTop 1, (full_limit hy hr).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with M hM he
  intro hz
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hx := mul_pos hy hp
  have hi := order_positive M hx
  have ht := Z_tail θ hM hx
  have hl := correction_lower θ hM hx
  rw [mul_div_cancel_right₀ _ hp.ne'] at ht hl
  have hZ : ‖Z θ M (y*M)‖ ≤ (tailFactor y + 1) * besselI M (y*M) := by
    have H := (norm_sub_norm_le _ _).trans ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at H
    have H' := (div_lt_iff₀ hi).mp (show exp (y*M*cos θ) / besselI M (y*M) < 1 from he)
    unfold tailFactor
    linarith
  rw [insertion_edge θ M hx hz, sub_right_comm, sub_self, zero_sub, norm_neg, norm_div]
  have heq : (1 - rho y) / 2 / (tailFactor y + 1) =
      ((1 - rho y) / 2 * besselI M (y*M)) / ((tailFactor y + 1) * besselI M (y*M)) :=
    (mul_div_mul_right _ _ hi.ne').symm
  rw [heq]
  exact div_le_div₀ (norm_nonneg _) hl (norm_pos_iff.mpr hz) hZ

/-- Characterisation of convergence to the infinite-series insertion.
At an actual zero Lean returns zero, which differs from the limiting
value. Hence a purported limit of that value forces eventual regularity. -/
theorem insertion_limit_iff {θ y : ℝ} (hy : 0 < y) :
    Tendsto (fun M : ℕ => rightInsertion coupling θ 1 (M+1) (y*M)) atTop (𝓝 (-main θ)) ↔
      rate (cos θ) y ≤ 0 := by
  refine ⟨fun h => ?_, fun hr => (subcritical_and_critical hy hr).2.2⟩
  by_contra! hr
  have hne := h.eventually_ne (neg_ne_zero.mpr (main_ne θ))
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  have hp := sub_pos.mpr (rho_lt_one hy)
  have hq := tailFactor_pos hy
  have hpos : 0 < (1 - rho y) / 2 / (tailFactor y + 1) := by positivity
  obtain ⟨M, hM, hgap, hsmall⟩ := (hne.and ((supercritical_gap hy hr).and
    (h.eventually (gt_mem_nhds hpos)))).exists
  have hz : Z θ M (y*M) ≠ 0 := by
    intro he
    apply hM
    simp [rightInsertion, partition_Z, he]
  exact (not_lt.mpr (hgap hz)) hsmall

/-- The two tails cannot cancel at every sufficiently large cutoff. When
the two phases differ, a first difference eliminates one of them and has
constant nonzero modulus. When they agree, the terms add. -/
theorem tailCoeff_frequently (θ : ℝ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ N : ℕ in atTop, ε ≤ ‖tailCoeff θ N q‖ := by
  let w := phaseExp θ
  have hw : ‖w‖ = 1 := phase_norm θ
  have hw0 : w ≠ 0 := norm_pos_iff.mp (by rw [hw]; norm_num)
  have hg : 0 < ‖geometricTail w q‖ :=
    norm_pos_iff.mpr (div_ne_zero (mul_ne_zero hw0 (Complex.ofReal_ne_zero.mpr hq.ne'))
      (geom_ne hw hq.le hq'))
  by_cases he : w⁻¹ = w
  · refine ⟨‖geometricTail w q‖, hg, Eventually.frequently ?_⟩
    filter_upwards with N
    change ‖geometricTail w q‖ ≤ ‖w ^ N * geometricTail w q + w⁻¹ ^ N * geometricTail w⁻¹ q‖
    rw [he, ← two_mul, norm_mul, norm_mul, norm_pow, hw, one_pow, one_mul]
    norm_num
    linarith
  · have hd : 0 < ‖w - w⁻¹‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    refine ⟨‖w - w⁻¹‖ * ‖geometricTail w q‖ / 2, by positivity, ?_⟩
    intro h
    obtain ⟨N, hN, hN'⟩ := (h.and ((tendsto_add_atTop_nat 1).eventually h)).exists
    have H : tailCoeff θ (N+1) q - w⁻¹ * tailCoeff θ N q =
        (w - w⁻¹) * w ^ N * geometricTail w q := by
      unfold tailCoeff w
      rw [pow_succ, pow_succ]
      ring
    have hb := norm_sub_le (tailCoeff θ (N+1) q) (w⁻¹ * tailCoeff θ N q)
    rw [H, norm_mul, norm_mul, norm_pow, hw, one_pow, mul_one, norm_mul, norm_inv,
      hw, inv_one, one_mul] at hb
    exact (not_lt.mpr hb) (by linarith [not_le.mp hN, not_le.mp hN'])

/-- Above the critical slope the ratio to the full transform is unbounded
on arbitrarily late cutoffs. A lower bound at *every* cutoff is unnecessary. -/
theorem supercritical_unbounded {θ y : ℝ} (hy : 0 < y) (hr : 0 < rate (cos θ) y)
    (R : ℝ) :
    ∃ᶠ M : ℕ in atTop, R < ‖Z θ M (y*M) / (exp (y*M*cos θ) : ℂ)‖ := by
  obtain ⟨d, hd, hfreq⟩ := tailCoeff_frequently θ (rho_pos hy) (rho_lt_one hy)
  have he := (superError_limit θ y).eventually (gt_mem_nhds (half_pos hd))
  have hf := (full_limit hy hr).const_mul R
  rw [mul_zero] at hf
  have hg := hf.eventually (gt_mem_nhds (half_pos hd))
  refine (hfreq.and_eventually ((eventually_ge_atTop 1).and (he.and hg))).mono ?_
  rintro M ⟨hb, hM, hs, ht⟩
  have hx := mul_pos hy (Nat.cast_pos.mpr hM : (0 : ℝ) < M)
  have hI := order_positive M hx
  have hn := (supercritical_insertion hy hr hd hM hb (le_of_lt hs)).2.1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI] at hn
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    lt_div_iff₀ (exp_pos _)]
  have hh : R * (exp (y*M*cos θ) / besselI M (y*M)) < d / 2 := ht
  rw [← mul_div_assoc] at hh
  exact (div_lt_div_iff_of_pos_right hI).mp (hh.trans_le hn)

/-- The modulus of the relative partition sum is unbounded above threshold.
At and below threshold the ratio tends to one. -/
theorem relative_limit_iff {θ y : ℝ} (hy : 0 < y) :
    (∃ L : ℂ, Tendsto (fun M : ℕ => Z θ M (y*M) / (exp (y*M*cos θ) : ℂ)) atTop (𝓝 L)) ↔
      rate (cos θ) y ≤ 0 := by
  refine ⟨?_, fun hr => ⟨1, (subcritical_and_critical hy hr).2.1⟩⟩
  rintro ⟨L, h⟩
  by_contra! hr
  apply supercritical_unbounded hy hr (‖L‖ + 1)
  exact (h.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖))).mono fun _ hm => not_lt.mpr (le_of_lt hm)

/-! ## Absolute and relative errors

The full sum itself depends exponentially on the slope. Consequently
the transition for the absolute difference is governed by the rate at
zero cosine, independently of θ. -/

theorem absolute_unbounded (θ : ℝ) {y : ℝ} (hy : 0 < y) (hr : 0 < rate 0 y)
    (R : ℝ) :
    ∃ᶠ M : ℕ in atTop, R < ‖Z θ M (y*M) - (exp (y*M*cos θ) : ℂ)‖ := by
  obtain ⟨d, hd, hfreq⟩ := tailCoeff_frequently θ (rho_pos hy) (rho_lt_one hy)
  have he : Tendsto (fun M : ℕ => 2 * rho y / ((1 - rho y) ^ 3 * M)) atTop (𝓝 0) := by
    simp_rw [← div_div]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun M : ℕ => R / besselI M (y*M)) atTop (𝓝 0) := by
    have H := (full_limit (θ := π / 2) hy (by rwa [Real.cos_pi_div_two])).const_mul R
    simpa only [Real.cos_pi_div_two, mul_zero, exp_zero, ← mul_div_assoc, mul_one] using H
  refine (hfreq.and_eventually ((eventually_ge_atTop 1).and
    ((he.eventually (gt_mem_nhds (half_pos hd))).and
      (hg.eventually (gt_mem_nhds (half_pos hd)))))).mono ?_
  rintro M ⟨hb, hM, hs, ht⟩
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hx := mul_pos hy hp
  have hi := order_positive M hx
  have h := corrected_tail θ hM hx
  dsimp only at h
  rw [mul_div_cancel_right₀ _ hp.ne', add_sub_right_comm] at h
  rw [add_comm (Z θ M (y*M) - _)] at h
  have H := (norm_sub_le_norm_add _ _).trans h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi] at H
  have hR : R / besselI M (y*M) < d / 2 := ht
  have hc : 2 * rho y / ((1 - rho y) ^ 3 * M) < d / 2 := hs
  linarith [(div_lt_iff₀ hi).mp hR, mul_le_mul_of_nonneg_right hb hi.le,
    mul_lt_mul_of_pos_right hc hi]

theorem absolute_limit_iff (θ : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun M : ℕ => Z θ M (y*M) - (exp (y*M*cos θ) : ℂ)) atTop (𝓝 0) ↔
      rate 0 y ≤ 0 := by
  constructor
  · intro h
    by_contra! hr
    apply absolute_unbounded θ hy hr 1
    have hn := h.norm
    rw [norm_zero] at hn
    exact (hn.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hm => not_lt.mpr (le_of_lt hm)
  · intro hr
    have H := (envelope_limit (θ := π / 2) (by rwa [Real.cos_pi_div_two] : rate (cos (π / 2)) y ≤ 0)).const_mul
      (tailFactor y)
    rw [mul_zero] at H
    refine squeeze_zero_norm' ?_ H
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hb : besselI M (y*M) ≤ envelope (π / 2) y M := by
      simpa only [boundary, Real.cos_pi_div_two, mul_zero, exp_zero, div_one, envelope]
        using (boundary_bounds (π / 2) hM hy).2.le
    have ht := Z_tail θ hM (mul_pos hy hp)
    rw [mul_div_cancel_right₀ _ hp.ne'] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left hb (tailFactor_pos hy).le)

/-- The uniform estimate also controls the complementary case. Along
cutoffs where the leading coefficient tends to zero, every sufficiently
late quotient is either undefined or larger in norm than a prescribed
bound. No value is assigned to the physical ratio at its poles. -/
theorem cancelling_tail {θ y : ℝ} (hy : 0 < y) (hr : 0 < rate (cos θ) y)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (ht : Tendsto (fun n => tailCoeff θ (N n) (rho y)) atTop (𝓝 0)) (R : ℝ) :
    ∀ᶠ n in atTop, Z θ (N n) (y * N n) = 0 ∨
      R < ‖rightInsertion coupling θ 1 (N n + 1) (y * N n)‖ := by
  let C := |R| + ‖main θ‖
  have hc : 0 ≤ C := by unfold C; positivity
  have ht' := ht.norm
  rw [norm_zero] at ht'
  have he := ((ht'.add ((superError_limit θ y).comp hN)).const_mul C)
  rw [add_zero, mul_zero] at he
  filter_upwards [hN.eventually (eventually_ge_atTop 1),
    he.eventually (gt_mem_nhds (half_pos (sub_pos.mpr (rho_lt_one hy))))] with n hn hsmall
  by_cases hz : Z θ (N n) (y * N n) = 0
  · exact Or.inl hz
  right
  have hp : (0 : ℝ) < N n := Nat.cast_pos.mpr hn
  have hx := mul_pos hy hp
  have hi := order_positive (N n) hx
  have hu := (norm_sub_le_norm_add _ _).trans (supercritical_partition hy hr hn)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hi] at hu
  have hl := correction_lower θ hn hx
  rw [mul_div_cancel_right₀ _ hp.ne'] at hl
  have hbound : C < ‖correction θ (N n) (y * N n) / Z θ (N n) (y * N n)‖ := by
    rw [norm_div, lt_div_iff₀ (norm_pos_iff.mpr hz)]
    apply lt_of_lt_of_le _ hl
    rw [← div_lt_iff₀ hi, mul_div_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : ‖Z θ (N n) (y * N n)‖ /
      besselI (N n) (y * N n) ≤ ‖tailCoeff θ (N n) (rho y)‖ + superError θ y (N n)) hc) hsmall
  rw [insertion_edge θ _ hx hz, norm_sub_rev]
  apply lt_of_lt_of_le _ (norm_sub_norm_le _ _)
  rw [norm_neg]
  unfold C at hbound
  linarith [le_abs_self R]

/-- At θ = π/3, y = 4/3 every third cutoff has zero leading coefficient.
This cancellation need not be an exact zero of the finite sum. -/
theorem third_cutoff :
    0 < rate (cos (π / 3)) (4 / 3) ∧
    ∀ n : ℕ, tailCoeff (π / 3) (3 * n) (rho (4 / 3)) = 0 := by
  have hs : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hq : rho (4 / 3) = 1 / 2 := by rw [rho, hs]; norm_num
  constructor
  · rw [rate, Phi, hs, hq, Real.cos_pi_div_three, one_div, Real.log_inv]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  intro n
  let w := phaseExp (π / 3)
  have hw : w ≠ 0 := norm_ne_zero_iff.mp (by simp [w, phase_norm])
  have he : w⁻¹ + w = 1 := by
    have H : w⁻¹ + w = 2 * (cos (π / 3) : ℂ) := by
      rw [show w = phaseExp (π / 3) from rfl, phaseExp, ← Complex.exp_neg, Complex.ofReal_cos,
        Complex.cos, mul_comm Complex.I]
      ring_nf
    rw [H, Real.cos_pi_div_three]
    norm_num
  have hw3 : w ^ 3 = -1 := by
    have hu : 1 + w ^ 2 = w := by
      have := congrArg (fun z : ℂ => z * w) he
      simpa [add_mul, hw, sq] using this
    linear_combination (w + 1) * hu
  have h1 := geom_ne (phase_norm (π / 3)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := geom_ne (w := w⁻¹) (by simp [w, phase_norm])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hz : geometricTail w (1/2) + geometricTail w⁻¹ (1/2) = 0 := by
    rw [geometricTail, geometricTail, div_add_div _ _ h1 h2]
    apply div_eq_zero_iff.mpr
    left
    push_cast
    have hv := inv_mul_cancel₀ hw
    linear_combination he / 2 - hv / 2
  rw [tailCoeff, hq]
  change w ^ (3*n) * _ + w⁻¹ ^ (3*n) * _ = 0
  rw [pow_mul, pow_mul, inv_pow, hw3, inv_neg, inv_one, ← mul_add, hz, mul_zero]

/-- Thus along multiples of three either the finite denominator is zero
or the insertion eventually exceeds any fixed bound in norm. -/
theorem third_cutoff_alternative (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, Z (π / 3) (3*n) (4/3 * (3*n : ℕ)) = 0 ∨
      R < ‖rightInsertion coupling (π / 3) 1 (3*n + 1) (4/3 * (3*n : ℕ))‖ := by
  have hn : Tendsto (fun n : ℕ => 3 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 3 * n by omega) tendsto_id
  exact cancelling_tail (by norm_num) third_cutoff.1 hn
    (by simp only [third_cutoff.2]; exact tendsto_const_nhds) R

namespace Transition

open LeanHEP.Topics.StrongCP.SmallVolumeConverse

/-! ## Constant term at the transition

It is sufficient to control the logarithm of the normalised Bessel series
up to an error tending to zero. Write R = √(M² + x²), X = M + x I_{M+1}/I_M.
By the recurrence, x X' = R² − X². The correction (X/R − 1)/2 in the
primitive below cancels the leading error in its derivative. This gives
the prefactor without assuming a large-order expansion.
-/

def radius (M : ℕ) (x : ℝ) := √((M : ℝ) ^ 2 + x ^ 2)
def slopeTerm (M : ℕ) (x : ℝ) := (M : ℝ) + x * besselRatio M x
def remainder (M : ℕ) (x : ℝ) :=
  log (besselNorm M x) - Psi M x +
    (log (radius M x / M) + (slopeTerm M x / radius M x - 1)) / 2

lemma rho_scaled {m x : ℝ} (hm : 0 < m) :
    x * rho (x / m) = √(m ^ 2 + x ^ 2) - m := by
  have he : √(1 + (x / m) ^ 2) = √(m ^ 2 + x ^ 2) / m := by
    rw [show 1 + (x / m) ^ 2 = (m ^ 2 + x ^ 2) / m ^ 2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hm.le]
  unfold rho
  rw [he]
  have hp : 0 < m + √(m ^ 2 + x ^ 2) := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ m ^ 2 + x ^ 2 by positivity)]

lemma gap_bounds {M : ℕ} (hm : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    0 ≤ radius M x - slopeTerm M x ∧ radius M x - slopeTerm M x ≤ 1 ∧
    (radius M x - slopeTerm M x) / x ≤ 1 / (M : ℝ) := by
  have h : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have hr := besselRatio_pos M hx
  have hu := besselRatio_lt_rho hm hx
  have hl := rho_lt_besselRatio M hx
  have hlt : besselRatio M x < 1 := hu.trans (rho_lt_one (div_pos hx h))
  have hR : (M : ℝ) ≤ radius M x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hX : (M : ℝ) ≤ slopeTerm M x := le_add_of_nonneg_right (by positivity)
  have h0 : 0 ≤ radius M x - slopeTerm M x := by
    unfold radius slopeTerm
    linarith [rho_scaled (x := x) h, mul_lt_mul_of_pos_left hu hx]
  have h1 : radius M x - slopeTerm M x ≤ 1 := by
    have H := Real.sqrt_le_sqrt (show (M : ℝ) ^ 2 + x ^ 2 ≤ (M + 1 : ℝ) ^ 2 + x ^ 2 by linarith)
    unfold radius slopeTerm
    linarith [rho_scaled (x := x) (show (0 : ℝ) < M + 1 by positivity),
      mul_lt_mul_of_pos_left hl hx]
  refine ⟨h0, h1, (div_le_div_iff₀ hx h).mpr ?_⟩
  have hb : radius M x ^ 2 ≤ (slopeTerm M x + 1) ^ 2 - (2 * M + 1 : ℝ) := by
    have haux : √(((M : ℝ) + 1) ^ 2 + x ^ 2) ≤ slopeTerm M x + 1 := by
      unfold slopeTerm
      linarith [rho_scaled (x := x) (show (0 : ℝ) < M + 1 by positivity),
        mul_lt_mul_of_pos_left hl hx]
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) haux 2
    rw [Real.sq_sqrt (by positivity)] at hs
    unfold radius
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have hstep : slopeTerm M x ≤ M + x := by
    unfold slopeTerm
    nlinarith
  nlinarith [mul_nonneg h0 (show 0 ≤ radius M x + slopeTerm M x - 2 * M by linarith)]

lemma radius_pos {M : ℕ} (hm : 1 ≤ M) (x : ℝ) : 0 < radius M x := by
  have h : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  unfold radius
  positivity

lemma deriv_slope {M : ℕ} (hm : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (slopeTerm M) ((radius M x ^ 2 - slopeTerm M x ^ 2) / x) x := by
  have hi := (order_positive M hx).ne'
  have hr := (hasDerivAt_besselI_succ M hx).div (hasDerivAt_besselI_nat hm hx) hi
  convert ((hasDerivAt_id' x).mul hr).const_add (M : ℝ) using 1 <;> try rfl
  unfold radius slopeTerm besselRatio
  rw [Real.sq_sqrt (by positivity)]
  simp only [Pi.div_apply]
  field_simp
  ring

def errorRate (M : ℕ) (x : ℝ) :=
  (radius M x - slopeTerm M x) / (2 * radius M x) *
    (x / radius M x ^ 2 - (radius M x - slopeTerm M x) / x)

lemma deriv_remainder {M : ℕ} (hm : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (remainder M) (errorRate M x) x := by
  have h : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have hp := radius_pos hm x
  have hr : HasDerivAt (radius M) (x / radius M x) x := by
    have hsq : HasDerivAt (fun t : ℝ => (M : ℝ) ^ 2 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add ((M : ℝ) ^ 2)
    convert hsq.sqrt (by dsimp; positivity) using 1 <;> try rfl
    unfold radius
    ring
  have hd := ((hasDerivAt_log_besselNorm hm hx).sub (hasDerivAt_Psi_x h hx)).add
    ((((hr.div_const (M : ℝ)).log (div_pos hp h).ne').add
      (((deriv_slope hm hx).div hr hp.ne').sub_const 1)).div_const 2)
  have he : besselRatio M x - rho (x / M) = (slopeTerm M x - radius M x) / x := by
    rw [eq_div_iff hx.ne']
    unfold radius slopeTerm
    linarith [rho_scaled (x := x) h]
  convert hd using 1 <;> try rfl
  rw [he]
  unfold errorRate
  field_simp
  ring


lemma rate_bound {M : ℕ} (hm : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    |errorRate M x| ≤ 1 / (M : ℝ) ^ 2 := by
  have h : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have hp := radius_pos hm x
  have hmR : (M : ℝ) ≤ radius M x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hxR : x ≤ radius M x := Real.le_sqrt_of_sq_le (by nlinarith)
  obtain ⟨h0, h1, hd⟩ := gap_bounds hm hx
  have hl : x / radius M x ^ 2 ≤ 1 / M := by
    rw [div_le_div_iff₀ (by positivity) h, one_mul, sq]
    exact mul_le_mul hxR hmR h.le hp.le
  have ha : |x / radius M x ^ 2 - (radius M x - slopeTerm M x) / x| ≤ 1 / M := by
    have := div_nonneg h0 hx.le
    have : 0 ≤ x / radius M x ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hb : (radius M x - slopeTerm M x) / (2 * radius M x) ≤ 1 / M := by
    rw [div_le_div_iff₀ (by positivity) h]
    nlinarith
  rw [errorRate, abs_mul, abs_of_nonneg (div_nonneg h0 (by positivity))]
  exact (mul_le_mul hb ha (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- The primitive extends continuously to zero even though the ratio is
defined there by totalised division. -/
lemma continuous_remainder {M : ℕ} (hm : 1 ≤ M) :
    ContinuousOn (remainder M) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx
  · have h : (0 : ℝ) < M := Nat.cast_pos.mpr hm
    have hr : ContinuousWithinAt (radius M) (Ici 0) 0 := by unfold radius; fun_prop
    have he : radius M 0 = M := by simp [radius, Real.sqrt_sq h.le]
    have hx : ContinuousWithinAt (slopeTerm M) (Ici 0) 0 := by
      rw [ContinuousWithinAt, show slopeTerm M 0 = M by simp [slopeTerm]]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (show Tendsto (radius M) (𝓝[≥] 0) (𝓝 (M : ℝ)) from he ▸ hr.tendsto) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx
        · simp [slopeTerm]
        exact le_add_of_nonneg_right (mul_nonneg hx.le (besselRatio_pos M hx).le)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx
        · simp [slopeTerm, he]
        exact sub_nonneg.mp (gap_bounds hm hx).1
    have hn : ContinuousWithinAt (fun x => log (besselNorm M x)) (Ici 0) 0 := by
      rw [ContinuousWithinAt, besselNorm_zero]
      exact ((Real.continuousAt_log one_ne_zero).tendsto.comp
        (tendsto_besselNorm_zero M)).mono_left nhdsWithin_le_nhds
    exact (hn.sub (Psi_continuousOn_x h 0 (mem_Ici.mpr le_rfl))).add
      ((((hr.div_const _).log (by rw [he]; positivity)).add
        ((hx.div hr (by rw [he]; positivity)).sub continuousWithinAt_const)).div_const _)
  · exact (deriv_remainder hm hx).continuousAt.continuousWithinAt

theorem remainder_bound {M : ℕ} (hm : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    |remainder M x| ≤ x / (M : ℝ) ^ 2 := by
  have h : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have he : remainder M 0 = 0 := by
    simp [remainder, slopeTerm, radius, Real.sqrt_sq h.le, Psi_zero h, besselNorm_zero,
      div_self h.ne']
  obtain ⟨y, hy, heq⟩ := exists_hasDerivAt_eq_slope (remainder M) (errorRate M) hx
    ((continuous_remainder hm).mono Icc_subset_Ici_self) (fun _ hy => deriv_remainder hm hy.1)
  have hb := rate_bound hm hy.1
  rw [heq, he, sub_zero, sub_zero, abs_div, abs_of_pos hx, div_le_iff₀ hx] at hb
  exact hb.trans_eq (by ring)

lemma remainder_limit : Tendsto (fun M => remainder M (a M)) atTop (𝓝 0) := by
  have h := a_div_M_tendsto.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with M hm
  rw [Real.norm_eq_abs]
  exact (remainder_bound hm (a_pos hm)).trans_eq (by ring)


lemma rad_limit :
    Tendsto (fun M => radius M (a M) / (M : ℝ)) atTop (𝓝 (√(1 + lambdaStar ^ 2))) := by
  refine (Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_const_nhds.add (a_div_M_tendsto.pow 2))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hm
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  change √(1 + (a M / (M : ℝ)) ^ 2) = _
  rw [show 1 + (a M / (M : ℝ)) ^ 2 = ((M : ℝ) ^ 2 + a M ^ 2) / M ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
  rfl

lemma slope_limit :
    Tendsto (fun M => slopeTerm M (a M) / radius M (a M)) atTop (𝓝 1) := by
  have hh : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh' := (tendsto_const_nhds (x := (1 : ℝ))).sub hh
  rw [sub_zero] at hh'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hm
    have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hm
    have hr := radius_pos hm (a M)
    have hR : (M : ℝ) ≤ radius M (a M) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hgap := (gap_bounds hm (a_pos hm)).2.1
    rw [le_div_iff₀ hr]
    field_simp
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with M hm
    exact (div_le_one (radius_pos hm _)).mpr (sub_nonneg.mp (gap_bounds hm (a_pos hm)).1)

lemma ratio_limit :
    Tendsto (fun M => besselRatio M (a M)) atTop (𝓝 (rho lambdaStar)) := by
  have hρ : ContinuousAt rho lambdaStar := by
    unfold rho
    have hh : ContinuousAt (fun y : ℝ => 1 + √(1 + y ^ 2)) lambdaStar := by fun_prop
    exact continuousAt_id.div hh (one_add_sqrt_pos _).ne'
  have hu := hρ.tendsto.comp a_div_M_tendsto
  have hh : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl := hu.sub hh
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hm
    have h := (gap_bounds hm (a_pos hm)).2.2
    have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hm
    rw [div_le_iff₀ (a_pos hm)] at h
    change rho (a M / M) - 1 / (M : ℝ) ≤ _
    rw [← mul_le_mul_iff_right₀ (a_pos hm)]
    unfold radius slopeTerm at h
    linarith [rho_scaled (x := a M) hp]
  · filter_upwards [eventually_ge_atTop 1] with M hm
    exact (besselRatio_lt_rho hm (a_pos hm)).le

/-- This limit supplies the factor (1 + λ²)^(−1/4) missing from
the two bounds on the normalised series. -/
theorem prefactor_limit :
    Tendsto (fun M => log (besselNorm M (a M)) - Psi M (a M)) atTop
      (𝓝 (-(log (√(1 + lambdaStar ^ 2)) / 2))) := by
  have h := remainder_limit.sub (((rad_limit.log (sqrt_one_add_sq_pos _).ne').add
    (slope_limit.sub (tendsto_const_nhds (x := (1 : ℝ))))).div_const 2)
  simpa only [remainder, sub_self, add_zero, zero_sub, add_sub_cancel_right] using h

/-- An exact identity isolates the logarithmic shift. -/
lemma balance {M : ℕ} (hm : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    Real.exp ((M : ℝ) * Phi (x / M) - log M / 2) =
      h M x * √2 * Stirling.stirlingSeq M /
        ((1 + besselRatio M x) * Real.exp (log (besselNorm M x) - Psi M x)) := by
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hm
  have hfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hr := besselRatio_pos M hx
  have hi := order_positive M hx
  rw [Real.exp_sub, ← exp_Psi_identity hm hx, Real.exp_sub, Real.exp_log (besselNorm_pos M x),
    show Real.exp (log (M : ℝ) / 2) = √(M : ℝ) by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp]; congr 1; ring, h_eq_exp_mul_besselI_mul_one_add_ratio M hx]
  unfold Stirling.stirlingSeq
  rw [besselNorm_eq_mul_besselI M hx, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp


/-- The factor left after removing the leading exponential and √M. -/
def factorStar : ℝ :=
  cStar * √2 * √π /
    ((1 + rho lambdaStar) * Real.exp (-(log (√(1 + lambdaStar ^ 2)) / 2)))

def constantStar := log factorStar / cStar

lemma rate_limit :
    Tendsto (fun M : ℕ => (M : ℝ) * Phi (a M / M) - log M / 2) atTop (𝓝 (log factorStar)) := by
  have hp := rho_pos lambdaStar_pos
  have hc := cStar_pos
  have he : Tendsto (fun M : ℕ => Real.exp ((M : ℝ) * Phi (a M / M) - log M / 2))
      atTop (𝓝 factorStar) := by
    have hn := (h_at_a_tendsto.mul_const (√(2 : ℝ))).mul Stirling.tendsto_stirlingSeq_sqrt_pi
    have hd := (ratio_limit.const_add 1).mul (Real.continuous_exp.continuousAt.tendsto.comp prefactor_limit)
    have ht := hn.div hd (by positivity)
    unfold factorStar
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hm
    exact (balance hm (a_pos hm)).symm
  simpa only [Real.log_exp] using he.log (show factorStar ≠ 0 by unfold factorStar; positivity)

lemma quadratic_limit :
    Tendsto (fun M : ℕ => (a M - lambdaStar * M) ^ 2 / (M : ℝ)) atTop (𝓝 0) := by
  have h := (a_sub_linear_div_log_tendsto.pow 2).mul log_sq_div_nat_tendsto_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hm
  have hp : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hl := (Real.log_pos hp).ne'
  field_simp

lemma linearisation :
    Tendsto (fun M => cStar * (a M - lambdaStar * M) - (M : ℝ) * Phi (a M / M))
      atTop (𝓝 0) := by
  have ht := quadratic_limit.div_const (lambdaStar ^ 2)
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hm
    have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hm
    have hu := Phi_le_tangent (div_pos (a_pos hm) hp) lambdaStar_pos
    rw [Phi_lambdaStar, zero_add] at hu
    change 0 ≤ cStar * (a M - lambdaStar * M) - M * Phi (a M / M)
    apply sub_nonneg.mpr
    exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (by unfold cStar; field_simp)
  · filter_upwards [eventually_ge_atTop 1] with M hm
    have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hm
    have hy := (le_div_iff₀ hp).mpr (lambdaStar_mul_lt_a hm).le
    have hl := Phi_ge_quad lambdaStar_pos hy
    rw [Phi_lambdaStar, zero_add] at hl
    rw [sub_le_comm]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hp.le)
    unfold cStar
    have := lambdaStar_pos
    field_simp

/-- In particular, along odd M this is the constant in the location of
the positive zero. The same transition point is defined for even M. -/
theorem transition_constant :
    Tendsto (fun M => a M - lambdaStar * M - log M / (2 * cStar))
      atTop (𝓝 constantStar) := by
  have h := (linearisation.add rate_limit).div_const cStar
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards with M
  have := cStar_pos
  field_simp
  ring

/-- We use the Bessel expression for the sector weights as input. The root
of the finite phase-π sum is the transition point for odd M. R001-74 review
amendment by @philip-soerensen-physics / mistral-5-flash / max: ASSUMP-01 and
LIMIT-01 are restored to match registry EQ-02. LIMIT-03 is linked separately
below rather than substituted for EQ-02's own validity limit. The original
declaration signature is retained; only metadata and this note were amended. -/
def provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_74.Transition.transition_constant"
  kind := .extension
  source := { inspireKey := "Ai:2022htq", arxivEprint := "2205.15093v1",
              file := "CP_proceedings_arxiv.tex", lineStart := 147, lineEnd := 149,
              latexLabel := some "eq:Zbeta0" }
  assumptions := ["Ai:2022htq#ASSUMP-01"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

end Transition

/-- Source of the regulated correlator and its mass derivative. The map
from the coupling and mass to x and the choice of ray are model inputs.
R001-74 review amendment by @philip-soerensen-physics / mistral-5-flash / max:
the source range and validity limits now match registry EQ-03 exactly. The
original declaration signature and signed contribution history are retained. -/
def phase_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_74.insertion_limit_iff"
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

/-- Review-added separate context link for LIMIT-03 at its actual source line.
`relative_limit_iff` is only the nearest ray-context anchor; it does not formalize
LIMIT-03's iterated order, which is formalized separately in ANOM-001-10 and T001-27.
The `signedBy` field identifies the original declaration author, not the reviewer
who added this metadata. R001-74 amendment by @philip-soerensen-physics /
mistral-5-flash / max: the ray and iterated limits are distinct prescriptions;
no equality or inequality between their values is proved by this record. -/
def limit03Provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_74.relative_limit_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 172
    lineEnd := 172
  }
  assumptions := []
  validityLimits := []
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_74
