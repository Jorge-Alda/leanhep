/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_15

/-!
# Cutoffs on the exterior charge and on the total charge (T001-28)
Signed by @philip-soerensen-physics · GPT-6.3-Astra · max

Ai:2024cnp, `cpconservation.tex:L592–641`, EQ-09, EQ-11 and EQ-13.
Write j for the inner charge, n for the exterior charge and k = j+n.
The finite independent sum uses |j| ≤ M, |n| ≤ N. The finite total sum
uses |j| ≤ M, |k| ≤ N. We also evaluate the original total regulator with
an unrestricted split, by convolution *before* taking any limit.

The analytic inputs for I_n are explicit. Only the fixed-index expansion
is used inside a finite sum. No uniformity in the winding number is assumed.
-/

namespace LeanHEP.Topics.StrongCP.ChargeCutoff

open Filter PhaseFactorizedSectorModel OddRootOfUnityClassification SubleadingRootOfUnity
open scoped Topology

noncomputable section

/-- Bessel input data. The transform and convolution are genuine convergent sums.
The last field gives the leading I₀ ratio for two fixed volume offsets. -/
structure Kernel where
  w : ℝ → ℤ → ℂ
  nonzero : ∀ a : ℝ, 0 < a → w a 0 ≠ 0
  transform : ∀ a : ℝ, 0 < a → ∀ θ : ℝ,
    HasSum (fun j : ℤ => phaseExp θ ^ j * w a j) (Real.exp (a * Real.cos θ) : ℂ)
  split : ∀ a b : ℝ, 0 < a → 0 < b → ∀ k : ℤ,
    HasSum (fun j : ℤ => w a j * w b (k - j)) (w (a+b) k)
  expansion : SubleadingSectorAsymptotic (fun j x => w x j / w x 0)
  offsets : ∀ a b : ℝ, 0 < a → 0 < b →
    Tendsto (fun x : ℝ => w (x+b) 0 / w (x+(a+b)) 0) atTop (𝓝 (Real.exp (-a) : ℂ))

/-- The selected region has charge h. A buffer of argument b is part of the inner sum. -/
def inserted (K : Kernel) (a b : ℝ) (h j : ℤ) := K.w a h * K.w b (j - h)

theorem indicator_insertion (K : Kernel) (a b : ℝ) (h j : ℤ) :
    (∀ i : ℤ, ‖(if i = h then (1 : ℂ) else 0)‖ ≤ 1) ∧
    HasSum (fun i : ℤ => (if i = h then (1 : ℂ) else 0) * (K.w a i * K.w b (j-i)))
      (inserted K a b h j) := by
  constructor
  · intro i
    split <;> simp
  · have hs := hasSum_single (f := fun i : ℤ =>
        (if i = h then (1 : ℂ) else 0) * (K.w a i * K.w b (j-i))) h
        (fun i hi => by simp [hi]) (SummationFilter.unconditional ℤ)
    simpa [inserted] using hs

def window (θ : ℝ) (N : ℕ) (u : ℤ → ℂ) :=
  ∑ j ∈ sectorWindow N, phaseExp θ ^ j * u j

def independent (θ : ℝ) (M N : ℕ) (u v : ℤ → ℂ) :=
  ∑ j ∈ sectorWindow M, ∑ n ∈ sectorWindow N, phaseExp θ ^ (j+n) * (u j * v n)

def boundedTotal (θ : ℝ) (M N : ℕ) (u v : ℤ → ℂ) :=
  ∑ j ∈ sectorWindow M, u j * window θ N (fun k => v (k-j))

def total (θ : ℝ) (N : ℕ) (u v : ℤ → ℂ) :=
  window θ N (fun k => ∑' j : ℤ, u j * v (k-j))

/-- The translated exterior constraint need not be a bound on the total. -/
theorem distinct_domains (N : ℕ) (hN : 0 < N) :
    (N : ℤ) ∈ sectorWindow N ∧ (2 * N - N : ℤ) ∈ sectorWindow N ∧
      (2 * N : ℤ) ∉ sectorWindow N := by
  simp only [sectorWindow, Finset.mem_Icc]
  omega

theorem independent_eq (θ : ℝ) (M N : ℕ) (u v : ℤ → ℂ) :
    independent θ M N u v = window θ M u * window θ N v := by
  unfold independent window
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [zpow_add₀ (phaseExp_ne_zero θ)]
  ring

lemma windows_tendsto : Tendsto sectorWindow atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro m n h
    exact Finset.Icc_subset_Icc (by omega) (by omega)
  · intro j
    exact ⟨j.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

lemma window_limit {θ : ℝ} {u : ℤ → ℂ} {L : ℂ}
    (hu : HasSum (fun j => phaseExp θ ^ j * u j) L) :
    Tendsto (fun N => window θ N u) atTop (𝓝 L) := by
  change Tendsto (fun s : Finset ℤ => ∑ j ∈ s, phaseExp θ ^ j * u j) atTop (𝓝 L) at hu
  exact hu.comp windows_tendsto

lemma normal_window (K : Kernel) (θ : ℝ) (N : ℕ) (x : ℝ) :
    phaseWeightedDen (fun j t => K.w t j / K.w t 0) θ N x =
      window θ N (K.w x) / K.w x 0 := by
  simp only [phaseWeightedDen, window, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

lemma exterior_ne (K : Kernel) (θ : ℝ) (N : ℕ) :
    ∀ᶠ x in atTop, window θ N (K.w x) ≠ 0 := by
  filter_upwards [phaseWeightedDen_eventually_ne_zero K.expansion θ N] with x hx
  rw [normal_window] at hx
  exact fun he => hx (by rw [he, zero_div])

/-- Independent removal along M = N. At each N the exterior factor is eventually
nonzero in x. The inner factor is nonzero for all sufficiently large N. -/
theorem independent_limit (K : Kernel) (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IteratedLimit (fun N x => independent θ N N (inserted K a b 0) (K.w x) /
      independent θ N N (K.w (a+b)) (K.w x)) atTop atTop
      (K.w a 0 * (Real.exp (-a * Real.cos θ) : ℂ)) := by
  have hp := window_limit (K.transform (a+b) (by positivity) θ)
  have he : (Real.exp ((a+b) * Real.cos θ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hu : Tendsto (fun N => window θ N (inserted K a b 0)) atTop
      (𝓝 (K.w a 0 * (Real.exp (b * Real.cos θ) : ℂ))) := by
    apply window_limit
    apply ((K.transform b hb θ).mul_left (K.w a 0)).congr_fun
    intro j
    simp only [inserted, sub_zero]
    ring
  refine ⟨fun N => window θ N (inserted K a b 0) / window θ N (K.w (a+b)), ?_, ?_⟩
  · filter_upwards [hp.eventually_ne he] with N hP
    apply tendsto_const_nhds.congr'
    filter_upwards [exterior_ne K θ N] with x hx
    rw [independent_eq, independent_eq, mul_div_mul_right _ _ hx]
  · have hl := hu.div hp he
    rw [mul_div_assoc, ← Complex.ofReal_div, ← Real.exp_sub,
      show b * Real.cos θ - (a+b) * Real.cos θ = -a * Real.cos θ by ring] at hl
    exact hl

/-- Fixed-index expansion after a shift of the exterior index. The subleading
coefficient is −S₂/2 + j S₁ on a cancelling window. -/
theorem shifted_scaled (K : Kernel) (j : ℤ) {θ : ℝ} {N : ℕ} (h : phaseWindowSum θ N = 0) :
    Tendsto (fun x : ℝ => (x : ℂ) * window θ N (fun k => K.w x (k-j) / K.w x 0))
      atTop (𝓝 (-(1 / 2 : ℂ) * moment2 θ N + j * moment1 θ N)) := by
  rw [phaseWindowSum_eq_zpow] at h
  have heq (x : ℝ) : (x : ℂ) * window θ N (fun k => K.w x (k-j) / K.w x 0) =
      ∑ k ∈ sectorWindow N, phaseExp θ ^ k * ((x : ℂ) * (K.w x (k-j) / K.w x 0 - 1)) := by
    have hs : ∑ k ∈ sectorWindow N, phaseExp θ ^ k * (K.w x (k-j) / K.w x 0 - 1) =
        window θ N (fun k => K.w x (k-j) / K.w x 0) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h, sub_zero, window]
    rw [← hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [heq]
  have hl : ∑ k ∈ sectorWindow N, phaseExp θ ^ k * (-(((k-j : ℤ) : ℂ) ^ 2) / 2) =
      -(1 / 2 : ℂ) * moment2 θ N + j * moment1 θ N -
        ((j : ℂ) ^ 2 / 2) * ∑ k ∈ sectorWindow N, phaseExp θ ^ k := by
    unfold moment1 moment2
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [h, mul_zero, sub_zero] at hl
  rw [← hl]
  exact tendsto_finsetSum _ fun k _ => (K.expansion.subleading_quad (k-j)).const_mul _

/-- Thus the first moment of *any* retained insertion enters before the
interior cutoff is removed. Apply to the vacuum and insertion separately. -/
theorem bounded_first_moment (K : Kernel) (u : ℤ → ℂ) (M : ℕ)
    {θ : ℝ} {N : ℕ} (h : phaseWindowSum θ N = 0) :
    Tendsto (fun x : ℝ => (x : ℂ) * boundedTotal θ M N u (fun n => K.w x n / K.w x 0))
      atTop (𝓝 (-(1 / 2 : ℂ) * moment2 θ N * (∑ j ∈ sectorWindow M, u j) +
        moment1 θ N * ∑ j ∈ sectorWindow M, (j : ℂ) * u j)) := by
  simp only [boundedTotal, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine tendsto_finsetSum _ fun j _ => ?_
  simp only [mul_left_comm _ (u j), mul_comm (moment1 θ N) _, mul_assoc]
  convert (shifted_scaled K j h).const_mul (u j) using 1
  ring_nf

/-- Absolute convergence of the unrestricted insertion split is inherited
from convolution after translation by h. -/
lemma insert_split (K : Kernel) (a b x : ℝ) (hb : 0 < b) (hx : 0 < x) (h k : ℤ) :
    HasSum (fun j => inserted K a b h j * K.w x (k-j)) (K.w a h * K.w (x+b) (k-h)) := by
  rw [add_comm x b]
  have hs := (K.split b x hb hx (k-h)).mul_left (K.w a h)
  apply ((Equiv.subRight h).hasSum_iff.mpr hs).congr_fun
  intro j
  simp only [Function.comp_apply, Equiv.subRight_apply, inserted, mul_assoc]
  rw [show k-h-(j-h) = k-j by abel]

lemma total_insert (K : Kernel) (a b x θ : ℝ) (hb : 0 < b) (hx : 0 < x)
    (h : ℤ) (N : ℕ) :
    total θ N (inserted K a b h) (K.w x) =
    K.w a h * window θ N (fun k => K.w (x+b) (k-h)) := by
  unfold total window
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [(insert_split K a b x hb hx h k).tsum_eq, mul_left_comm]

lemma total_vacuum (K : Kernel) (a b x θ : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (N : ℕ) :
    total θ N (K.w (a+b)) (K.w x) = window θ N (K.w (x+(a+b))) := by
  unfold total window
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only
  rw [(K.split (a+b) x (by positivity) hx k).tsum_eq, add_comm (a+b) x]
/-- Inner-denominator control is only needed on a tail in N. -/
theorem independent_denominator (K : Kernel) (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ N in atTop, ∀ᶠ x in atTop, independent θ N N (K.w (a+b)) (K.w x) ≠ 0 := by
  have hp := window_limit (K.transform (a+b) (by positivity) θ)
  have he : (Real.exp ((a+b) * Real.cos θ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  filter_upwards [hp.eventually_ne he] with N hP
  filter_upwards [exterior_ne K θ N] with x hx
  rw [independent_eq]
  exact mul_ne_zero hP hx

/-- At each regular total cutoff the inserted charge drops out of the
exterior leading sum. -/
theorem total_regular (K : Kernel) (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ℤ) (N : ℕ) (hN : phaseWindowSum θ N ≠ 0) :
    Tendsto (fun x => total θ N (inserted K a b h) (K.w x) /
      total θ N (K.w (a+b)) (K.w x)) atTop (𝓝 (K.w a h * (Real.exp (-a) : ℂ))) := by
  have hw (d : ℝ) : Tendsto (fun x : ℝ =>
      window θ N (K.w (x+d)) / K.w (x+d) 0) atTop (𝓝 (phaseWindowSum θ N)) := by
    have hl := phaseWeightedDen_tendsto_phaseWindowSum K.expansion θ N
    simp_rw [normal_window] at hl
    exact hl.comp (tendsto_atTop_add_const_right atTop d tendsto_id)
  have hi : Tendsto (fun x : ℝ =>
      window θ N (fun k => K.w (x+b) (k-h)) / K.w (x+b) 0) atTop
      (𝓝 (phaseWindowSum θ N)) := by
    rw [phaseWindowSum_eq_zpow]
    simp only [window, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    refine tendsto_finsetSum _ fun k _ => ?_
    have ht : Tendsto (fun x : ℝ => x+b) atTop atTop := tendsto_atTop_add_const_right atTop b tendsto_id
    simpa only [Function.comp_apply, mul_one, div_eq_mul_inv] using
      ((K.expansion.tendsto_one (k-h)).comp ht).const_mul (phaseExp θ ^ k)
  have hl := ((K.offsets a b ha hb).mul (hi.div (hw (a+b)) hN)).const_mul (K.w a h)
  rw [div_self hN, mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [total_insert K a b x θ hb hx, total_vacuum K a b x θ ha hb hx]
  simp only [Pi.div_apply]
  have hb' := K.nonzero (x+b) (by positivity)
  have hab' := K.nonzero (x+(a+b)) (by positivity)
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp


/-- For the central indicator the shift h vanishes. The unbounded split has
already been summed exactly when fixed-index limits are applied. -/
theorem total_limit (K : Kernel) (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ᶠ N in atTop, phaseWindowSum θ N ≠ 0) :
    IteratedLimit (fun N x => total θ N (inserted K a b 0) (K.w x) /
      total θ N (K.w (a+b)) (K.w x)) atTop atTop (K.w a 0 * (Real.exp (-a) : ℂ)) := by
  refine ⟨fun _ => K.w a 0 * (Real.exp (-a) : ℂ), ?_, tendsto_const_nhds⟩
  filter_upwards [hr] with N hN
  exact total_regular K a b θ ha hb 0 N hN

/-- At θ = π/3 the phase sum never vanishes. The two regulators still
give unequal iterated limits, for every positive buffer b. -/
theorem different_limits (K : Kernel) (b : ℝ) (hb : 0 < b) :
    let θ := Real.pi / 3
    let u := inserted K 1 b 0
    let v := K.w (1+b)
    IteratedLimit (fun N x => independent θ N N u (K.w x) / independent θ N N v (K.w x))
      atTop atTop (K.w 1 0 * (Real.exp (-(1/2)) : ℂ)) ∧
    IteratedLimit (fun N x => total θ N u (K.w x) / total θ N v (K.w x))
      atTop atTop (K.w 1 0 * (Real.exp (-1) : ℂ)) ∧
    K.w 1 0 * (Real.exp (-(1/2)) : ℂ) ≠ K.w 1 0 * (Real.exp (-1) : ℂ) := by
  refine ⟨?_, total_limit K 1 b (Real.pi / 3) one_pos hb ?_, ?_⟩
  · simpa only [Real.cos_pi_div_three, neg_mul, one_mul] using
      independent_limit K 1 b (Real.pi / 3) one_pos hb
  · refine Eventually.of_forall fun N => ?_
    have h := phaseWindowSum_ne_zero_of_even_denom 1 (q := 6)
      (by decide) (by decide) (by decide) N
    rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring] at h
    exact h
  · intro he
    have eq := Complex.ofReal_injective (mul_left_cancel₀ (K.nonzero 1 one_pos) he)
    have := Real.exp_injective eq
    norm_num at this

/-- For regular windows the exterior phase sum factors out of the volume
limit of the finite bounded split. -/
lemma bounded_leading (K : Kernel) (u : ℤ → ℂ) (M N : ℕ) (θ : ℝ) :
    Tendsto (fun x => boundedTotal θ M N u (K.w x) / K.w x 0) atTop
      (𝓝 (window 0 M u * phaseWindowSum θ N)) := by
  have hw : window 0 M u = ∑ j ∈ sectorWindow M, u j := by
    simp [window, phaseExp]
  rw [hw, phaseWindowSum_eq_zpow, Finset.sum_mul]
  simp only [boundedTotal, window, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
  refine tendsto_finsetSum _ fun k _ => ?_
  simpa only [mul_one, div_eq_mul_inv] using
    (K.expansion.tendsto_one (k-j)).const_mul (phaseExp θ ^ k)

theorem bounded_limit (K : Kernel) (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ᶠ N in atTop, phaseWindowSum θ N ≠ 0) :
    IteratedLimit (fun N x => boundedTotal θ N N (inserted K a b 0) (K.w x) /
      boundedTotal θ N N (K.w (a+b)) (K.w x)) atTop atTop (K.w a 0 * (Real.exp (-a) : ℂ)) := by
  have hp := window_limit (K.transform (a+b) (by positivity) 0)
  have he : (Real.exp ((a+b) * Real.cos 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have hu : Tendsto (fun N => window 0 N (inserted K a b 0)) atTop
      (𝓝 (K.w a 0 * (Real.exp (b * Real.cos 0) : ℂ))) := by
    apply window_limit
    apply ((K.transform b hb 0).mul_left (K.w a 0)).congr_fun
    intro j
    simp only [inserted, sub_zero]
    ring
  refine ⟨fun N => window 0 N (inserted K a b 0) / window 0 N (K.w (a+b)), ?_, ?_⟩
  · filter_upwards [hr, hp.eventually_ne he] with N hN hP
    have hl := (bounded_leading K (inserted K a b 0) N N θ).div
      (bounded_leading K (K.w (a+b)) N N θ) (mul_ne_zero hP hN)
    rw [mul_div_mul_right _ _ hN] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ (K.nonzero x hx)]
  · have hl := hu.div hp he
    rw [mul_div_assoc, ← Complex.ofReal_div, ← Real.exp_sub, Real.cos_zero, mul_one, mul_one,
      show b - (a+b) = -a by ring] at hl
    exact hl

/-- A fixed positive buffer does not change the scaled limit at phase zeros. -/
lemma scaled_offset (K : Kernel) (h : ℤ) (b : ℝ) (hb : 0 < b)
    {θ : ℝ} {N : ℕ} (hN : phaseWindowSum θ N = 0) :
    Tendsto (fun x : ℝ => (x : ℂ) *
      (window θ N (fun k => K.w (x+b) (k-h)) / K.w (x+b) 0))
      atTop (𝓝 (-(1 / 2 : ℂ) * moment2 θ N + h * moment1 θ N)) := by
  have ht : Tendsto (fun x : ℝ => x+b) atTop atTop := tendsto_atTop_add_const_right atTop b tendsto_id
  have hr : Tendsto (fun x : ℝ => (x : ℂ) / ↑(x+b)) atTop (𝓝 1) := by
    have hd : Tendsto (fun x : ℝ => b / (x+b)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    have hl := (Complex.continuous_ofReal.tendsto 0).comp hd
    rw [Complex.ofReal_zero] at hl
    have hs := (tendsto_const_nhds (x := (1 : ℂ))).sub hl
    rw [sub_zero] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hne : ((x+b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    simp only [Function.comp_apply, Complex.ofReal_div]
    field_simp
    push_cast
    ring
  have hl := hr.mul ((shifted_scaled K h hN).comp ht)
  rw [one_mul] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hne : ((x+b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [Function.comp_apply, ← mul_assoc, div_mul_cancel₀ _ hne]
  simp only [window, div_eq_mul_inv, Finset.sum_mul, mul_assoc]

/-- For the original total regulator a fixed charge h produces the first-moment
correction 2 i h tan(θ/2). No uniform approximation of an infinite split is used. -/
theorem total_at_zero (K : Kernel) (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ℤ) (N : ℕ) (hN : phaseWindowSum θ N = 0) :
    Tendsto (fun x => total θ N (inserted K a b h) (K.w x) /
      total θ N (K.w (a+b)) (K.w x)) atTop
      (𝓝 (K.w a h * ((Real.exp (-a) : ℂ) *
        (1 + 2 * Complex.I * h * (Real.tan (θ/2) : ℂ))))) := by
  have hd := scaled_offset K 0 (a+b) (by positivity) hN
  simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at hd
  have hm := moment2_ne_zero_of_phaseWindowSum_eq_zero hN
  have he : -(1 / 2 : ℂ) * moment2 θ N ≠ 0 := mul_ne_zero (by norm_num) hm
  have hl := ((K.offsets a b ha hb).mul
    ((scaled_offset K h b hb hN).div hd he)).const_mul (K.w a h)
  have heq : (-(1 / 2 : ℂ) * moment2 θ N + h * moment1 θ N) /
      (-(1 / 2 : ℂ) * moment2 θ N) =
      1 + 2 * Complex.I * h * (Real.tan (θ/2) : ℂ) := by
    rw [add_div, div_self he]
    have hr := (div_eq_iff hm).mp (moment1_div_moment2_eq_neg_I_tan hN)
    rw [hr]
    field_simp
  rw [heq] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [total_insert K a b x θ hb hx, total_vacuum K a b x θ ha hb hx]
  have hb' := K.nonzero (x+b) (by positivity)
  have hab' := K.nonzero (x+(a+b)) (by positivity)
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

/-- The authentic change of variable preserves a translated interval. -/
theorem reindex_independent (θ : ℝ) (M N : ℕ) (u v : ℤ → ℂ) :
    independent θ M N u v =
      ∑ j ∈ sectorWindow M, ∑ k ∈ Finset.Icc (j - N) (j + N),
        phaseExp θ ^ k * (u j * v (k-j)) := by
  unfold independent
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_bij (fun n _ => j+n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [sectorWindow, Finset.mem_Icc] at hn ⊢
    omega
  · intro n _ m _ he
    omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact ⟨k-j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n _
    rw [add_sub_cancel_left]

/-- Every total denominator is eventually nonzero, even for an exceptional phase. -/
theorem total_denominator (K : Kernel) (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∀ᶠ x in atTop, total θ N (K.w (a+b)) (K.w x) ≠ 0 := by
  have ht : Tendsto (fun x : ℝ => x+(a+b)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (a+b) tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (exterior_ne K θ N)] with x hx h
  rw [total_vacuum K a b x θ ha hb hx]
  exact h

/-- For a nonzero selected charge with nonzero weight, the unrestricted
total regulator has distinct subsequential limits at an odd-order twist. -/
theorem no_outer (K : Kernel) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : ℤ) (hh : h ≠ 0) (hw : K.w a h ≠ 0) (p : ℤ) {q : ℕ}
    (ho : Odd q) (hq : 3 ≤ q) (hc : Int.gcd p q = 1) :
    let θ := 2 * Real.pi * (p : ℝ) / q
    ¬ ∃ L, IteratedLimit (fun N x => total θ N (inserted K a b h) (K.w x) /
      total θ N (K.w (a+b)) (K.w x)) atTop atTop L := by
  intro θ
  rintro ⟨L, g, hg, hl⟩
  have sub (r : ℕ) : Tendsto (fun k : ℕ => q*k+r) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => by
      have := Nat.le_mul_of_pos_left k (by omega : 0 < q)
      omega⟩
  have good (k : ℕ) : phaseWindowSum θ (q*k+0) ≠ 0 := by
    rw [add_zero]
    intro hz
    have hd := ((phaseWindowSum_rat_eq_zero_iff p (by omega : 0 < q) hc _).mp hz).2
    have hmul : q ∣ 2 * (q*k) := ⟨2*k, by ring⟩
    have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right hmul).mp hd)
    omega
  have bad (k : ℕ) : phaseWindowSum θ (q*k+(q-1)/2) = 0 :=
    (phaseWindowSum_odd_rat_eq_zero_iff p ho hq hc _).mpr ⟨k, rfl⟩
  have h₀ : L = K.w a h * (Real.exp (-a) : ℂ) := by
    refine tendsto_nhds_unique (hl.comp (sub 0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [(sub 0).eventually hg] with k hk
    exact tendsto_nhds_unique (total_regular K a b θ ha hb h _ (good k)) hk
  have h₁ : L = K.w a h * ((Real.exp (-a) : ℂ) *
      (1 + 2 * Complex.I * h * (Real.tan (θ/2) : ℂ))) := by
    refine tendsto_nhds_unique (hl.comp (sub ((q-1)/2))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [(sub ((q-1)/2)).eventually hg] with k hk
    exact tendsto_nhds_unique (total_at_zero K a b θ ha hb h _ (bad k)) hk
  have he := mul_left_cancel₀ hw (h₁.symm.trans h₀)
  have he' := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-a))) (he.trans (mul_one _).symm)
  apply one_sub_two_I_tan_ne_one (bad 0)
  apply mul_left_cancel₀ (show (h : ℂ) ≠ 0 by exact_mod_cast hh)
  linear_combination -he'

end

def provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.ChargeCutoff.different_limits"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 616
    lineEnd := 620
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP.ChargeCutoff
