/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_55
import LeanHEP.Topics.StrongCP.Extensions.T001_60
import LeanHEP.Topics.StrongCP.Extensions.T001_97
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Derivatives of sector weights on the closed half-line

T001-149. Ai:2020ptm, arXiv:2001.07152v5, CPlimits.tex L1805–1838 (EQ-10)
and L1841–1854 (EQ-11). Signed by philip-soerensen-physics, GPT-6.3-Astra, max.

We start with convolution of the reduced weights. The real ansatz incorporates
parity. We assume neither a phase formula for the partition function nor a
derivation of these inputs from the path integral (ASSUMP-05 and ASSUMP-06).
The power in ASSUMP-07 fixes the support of the initial slopes. We use right
differentiability of the coefficient functions at zero and allow zero rates.

The proof of `symmetric` uses convolution directly at zero increment. Absolute
summability of each slice lets us dominate the differentiated sum with a
constant times the fixed slice. The constant can come from `BoundedSlopes`.
The conclusion covers right derivatives at zero and ordinary derivatives at
positive volumes via `interior`. Normalization enters the Taylor calculation.
We use T001-97 to sum the series and T001-55 to identify its sum with the
original weight in `reconstruction`.

## Further observation on domination (informal, outside the Lean proofs)

Suppose the complex slices are in ℓ¹(ℤ) for all t ≥ 0, compose by convolution,
start at the unit mass and have coordinate right derivatives A ∈ ℓ¹ at zero.
This includes the normalized finite-range generators above. In fact these
hypotheses already imply a summable majorant. Here is a separate argument.

Write G_t and P for the continuous Fourier series of the slice and A. Fix t > 0.
Integrate with normalized circle measure. For each nonnegative trigonometric
polynomial w of integral one, its finite spectrum gives
`∫ w Re G_{t/n} = 1 + (t/n) ∫ w Re P + o(1/n)`.
Since `G_{t/n}^n = G_t`, concavity bounds the integral on the left by
`(∫ w |G_t|)^(1/n)`. Raise to the nth power for large n, take the limit,
then use translated Fejér kernels for w. This gives
`|G_t| ≥ exp(t Re P) > 0` pointwise.

Choose a continuous logarithm L of G_t on the interval [0,2π]. Connectedness
makes `G_{t/n} exp(-L/n)` a constant nth root of unity ζ_n. Integrating gives
`n(ζ_n - 1) → t A₀ - ∫ L`. Hence `n(G_{t/n} - 1)` converges uniformly to
`L + t A₀ - ∫ L`, a periodic function with the Fourier coefficients of tP.
Fourier uniqueness and taking nth powers now give `G_t = exp(tP)`.
Inverting the absolutely convergent exponential series bounds the absolute
slopes for 0 < h ≤ 1 by the sum of the k-fold convolution powers of |A|
divided by k!, k ≥ 1. Its ℓ¹ norm is at most `exp(‖A‖₁) - 1`.
The examples at the end test the bounds without imposing the semigroup law.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_149

open Filter Topology Set SmallVolume SmallVolumeConverse GenFun AnalyticInsertion
open scoped ContDiff
noncomputable section

section Direct

variable {K : Type*} [RCLike K] {g : ℤ → ℝ → K}

/-- A uniform bound on the sum of absolute slopes. The mass may move with h. -/
def BoundedSlopes (g : ℤ → ℝ → K) (δ C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h ≤ δ →
    Summable (fun j => ‖slope (g j) 0 h‖) ∧ ∑' j, ‖slope (g j) 0 h‖ ≤ C

theorem bounded_of_domination {δ : ℝ} {u : ℤ → ℝ} (hu : Summable u)
    (hb : ∀ j h, 0 < h → h ≤ δ → ‖g j h - g j 0‖ ≤ u j * h) :
    BoundedSlopes g δ (∑' j, u j) := by
  intro h hp hl
  have b (j : ℤ) : ‖slope (g j) 0 h‖ ≤ u j := by
    rw [slope_def_module, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
      inv_mul_le_iff₀ hp, mul_comm]
    exact hb j h hp hl
  have hsum := Summable.of_nonneg_of_le (fun j => norm_nonneg _) b hu
  exact ⟨hsum, hsum.tsum_le_tsum b hu⟩

theorem product_sum (hc : SubvolumeConvolution g) (d : ℤ)
    {h t : ℝ} (hh : 0 ≤ h) (ht : 0 ≤ t) :
    HasSum (fun j => slope (g j) 0 h * g (d-j) t) (slope (g d) t (t+h)) := by
  have H (s : ℝ) (hs : 0 ≤ s) :
      HasSum (fun j => g j s * g (d-j) t) (g d (s+t)) :=
    (hc.summable d s t hs ht).hasSum_iff.mpr (hc.convolution d s t hs ht).symm
  have diff := ((H h hh).sub (H 0 le_rfl)).const_smul h⁻¹
  rw [zero_add, add_comm h t] at diff
  rw [slope_def_module, add_sub_cancel_left]
  exact diff.congr_fun fun j => by simp only [slope_def_module, sub_zero, smul_mul_assoc, sub_mul]

theorem weighted_bound {u v : ℤ → K} {z : K} {C B : ℝ}
    (hu : Summable (fun j => ‖u j‖)) (hC : ∑' j, ‖u j‖ ≤ C)
    (hB : 0 ≤ B) (hv : ∀ j, ‖v j‖ ≤ B) (hs : HasSum (fun j => u j * v j) z) :
    ‖z‖ ≤ C * B := by
  exact (hs.norm_le_of_bounded (hu.hasSum.mul_right B)
    (fun j => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right hC hB)

theorem step_bound (hc : SubvolumeConvolution g) {δ C : ℝ}
    (hb : BoundedSlopes g δ C) {B t h : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hv : ∀ j, ‖g j t‖ ≤ B) (hp : 0 < h) (hl : h ≤ δ) (d : ℤ) :
    ‖g d (t+h) - g d t‖ ≤ h * (C * B) := by
  obtain ⟨hs, hC⟩ := hb h hp hl
  have b := weighted_bound (u := fun j => slope (g j) 0 h) (v := fun j => g (d-j) t)
    hs hC hB (fun j => hv _) (product_sum hc d hp.le ht)
  rwa [slope_def_module, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp] at b

/-- Uniform in the integer index on any compact time segment starting at zero. -/
theorem compact_bound (hc : SubvolumeConvolution g) (hs : Summable (fun j => ‖g j 0‖))
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hb : BoundedSlopes g δ C) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ j, ‖g j t‖ ≤ B := by
  have aux (n : ℕ) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → t ≤ n * δ → ∀ j, ‖g j t‖ ≤ B := by
    induction n with
    | zero =>
      refine ⟨∑' j, ‖g j 0‖, tsum_nonneg fun _ => norm_nonneg _, ?_⟩
      intro t ht hn j
      simp only [Nat.cast_zero, zero_mul] at hn
      rw [le_antisymm hn ht]
      exact hs.le_tsum j fun _ _ => norm_nonneg _
    | succ n ih =>
      obtain ⟨B,hB,H⟩ := ih
      refine ⟨B + δ * (C * B), by positivity, ?_⟩
      intro t ht hn j
      by_cases h : t ≤ n * δ
      · exact le_add_of_le_of_nonneg (H t ht h j) (by positivity)
      push Not at h
      rw [Nat.cast_succ, add_mul, one_mul] at hn
      have h0 : 0 ≤ (n:ℝ) * δ := by positivity
      have b := step_bound hc hb hB h0 (H _ h0 le_rfl) (sub_pos.mpr h)
        (sub_le_iff_le_add'.mpr hn) j
      rw [add_sub_cancel] at b
      exact (norm_le_norm_sub_add (g j t) (g j (n * δ))).trans (by
        rw [add_comm B]
        exact add_le_add (b.trans (mul_le_mul_of_nonneg_right
          (sub_le_iff_le_add'.mpr hn) (by positivity))) (H _ h0 le_rfl j))
  obtain ⟨n,hn⟩ := exists_nat_gt (T / δ)
  obtain ⟨B,hB,H⟩ := aux n
  exact ⟨B,hB,fun t ht h => H t ht (h.trans ((div_lt_iff₀ hδ).mp hn).le)⟩

/-- Direct differentiation of the convolution. Freeze the second factor at x.
For a left increment, moving it back to x costs at most C² B times the step. -/
theorem derivative_of_bounded_slopes (hc : SubvolumeConvolution g)
    (hs : ∀ t, 0 ≤ t → Summable (fun j => ‖g j t‖))
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hb : BoundedSlopes g δ C)
    (a : ℤ → K) (ha : ∀ j, HasDerivWithinAt (g j) (a j) (Ici 0) 0)
    (d : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (g d) (∑' j, a j * g (d-j) x) (Ici 0) x := by
  obtain ⟨B,hB,H⟩ := compact_bound hc (hs 0 le_rfl) hδ hC hb x
  let L := 𝓝[Ici (0:ℝ) \ {x}] x
  have move : Tendsto (fun y => |y-x|) L (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun y => y) L (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (h.sub_const x).abs
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact abs_pos.mpr (sub_ne_zero.mpr hy.2)
  have short : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ δ :=
    inter_mem_nhdsWithin _ (Iic_mem_nhds hδ)
  have frozen : Tendsto (fun h => slope (g d) x (x+h)) (𝓝[>] 0)
      (𝓝 (∑' j, a j * g (d-j) x)) := by
    have hu : Summable (fun j => C * ‖g (d-j) x‖) :=
      (((Equiv.subLeft d).summable_iff).mpr (hs x hx)).mul_left C
    have lim : Tendsto (fun h => ∑' j, slope (g j) 0 h * g (d-j) x) (𝓝[>] 0)
        (𝓝 (∑' j, a j * g (d-j) x)) := by
      refine tendsto_tsum_of_dominated_convergence hu (fun j => ?_) ?_
      · have ht := hasDerivWithinAt_Ioi_iff_Ici.mpr (ha j)
        rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at ht
        exact ht.mul_const _
      · filter_upwards [short] with h hh j
        obtain ⟨s,b⟩ := hb h hh.1 hh.2
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((s.le_tsum j fun _ _ => norm_nonneg _).trans b) (norm_nonneg _)
    exact lim.congr' (short.mono fun h hh => (product_sum hc d hh.1.le hx).tsum_eq)
  have err : Tendsto (fun y => slope (g d) x y - slope (g d) x (x+|y-x|)) L (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have small : Tendsto (fun y => C * (|y-x| * (C*B))) L (𝓝 0) := by
      simpa using (((tendsto_nhdsWithin_iff.mp move).1.mul_const (C*B)).const_mul C)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, move.eventually short] with y hy h
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy), add_sub_cancel, sub_self, norm_zero]
      exact mul_nonneg hC (mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg hC hB))
    have hy0 : 0 ≤ y := hy.1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at h ⊢
    obtain ⟨s,b⟩ := hb _ h.1 h.2
    have left := product_sum hc d h.1.le hy0
    rw [add_sub_cancel, slope_comm] at left
    refine weighted_bound (u := fun j => slope (g j) 0 (x-y))
      (v := fun j => g (d-j) y - g (d-j) x) s b (by positivity) ?_ ?_
    · intro j
      have hh := step_bound hc hb hB hy0 (H _ hy0 hyx) h.1 h.2 (d-j)
      rwa [add_sub_cancel, norm_sub_rev] at hh
    · exact (left.sub (product_sum hc d h.1.le hx)).congr_fun fun j => mul_sub _ _ _
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have result := err.add (frozen.comp move)
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using result

end Direct

section Laws
variable {K : Type*} [RCLike K] {g : ℤ → ℝ → K}

/-- With unit initial data and the uniform sum bound, the law everywhere is equivalent
to the coordinate derivatives at zero. No assumptions on negative volumes enter. -/
theorem generator_iff (hc : SubvolumeConvolution g)
    (hs : ∀ t, 0 ≤ t → Summable (fun j => ‖g j t‖))
    (h0 : ∀ j, g j 0 = if j = 0 then 1 else 0)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hb : BoundedSlopes g δ C) (a : ℤ → K) :
    (∀ d x, 0 ≤ x → HasDerivWithinAt (g d) (∑' j, a j * g (d-j) x) (Ici 0) x) ↔
      ∀ j, HasDerivWithinAt (g j) (a j) (Ici 0) 0 := by
  constructor
  · intro H d
    have e := H d 0 le_rfl
    rw [tsum_eq_single d] at e
    · simpa [h0] using e
    · intro j hj
      simp [h0, sub_ne_zero.mpr (Ne.symm hj)]
  · intro h d x hx
    exact derivative_of_bounded_slopes hc hs hδ hC hb a h d hx

/-- On the open half-line the within derivative is the ordinary derivative. -/
theorem interior {F : ℝ → K} {v : K} {x : ℝ} (hx : 0 < x)
    (hd : HasDerivWithinAt F v (Ici 0) x) : HasDerivAt F v x :=
  hd.hasDerivAt (Ici_mem_nhds hx)

theorem exists_bound {δ : ℝ} (hδ : 0 < δ) {u : ℤ → ℝ} (hu : Summable u)
    (hb : ∀ j h, 0 < h → h ≤ δ → ‖g j h - g j 0‖ ≤ u j * h) :
    ∃ C, 0 ≤ C ∧ BoundedSlopes g δ C := by
  have H := bounded_of_domination hu hb
  exact ⟨_, (tsum_nonneg fun _ => norm_nonneg _).trans (H δ hδ le_rfl).2, H⟩

/-- Equal slopes at ±1 and zero elsewhere give the nearest-neighbour equation. -/
theorem symmetric {w : ℤ → ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hc : SubvolumeConvolution w) (hs : ∀ t, 0 ≤ t → Summable (fun j => ‖w j t‖))
    (hA : SmallVolumeAnsatz w f)
    (hf : ∀ k, DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (hd : SlopeDominated w) (d : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (w d) (f 1 0 * (w (d+1) x + w (d-1) x)) (Ici 0) x := by
  obtain ⟨δ,hδ,u,hu,hb⟩ := hd
  obtain ⟨C,hC,H⟩ := exists_bound (g := w) hδ hu (by simpa only [Real.norm_eq_abs] using hb)
  have D := derivative_of_bounded_slopes hc hs hδ hC H (ansatzSlope f)
    (fun j => ansatz_hasDerivWithinAt hA j (hf _)) d hx
  rw [tsum_eq_sum (s := {1, -1})] at D
  · rw [Finset.sum_pair (by decide), ansatzSlope_one, ansatzSlope_neg_one,
      sub_neg_eq_add, add_comm, ← mul_add] at D
    exact D
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [ansatzSlope, natAbs_ne_one_of_not_mem hj.1 hj.2]

/-- A free neutral slope contributes a diagonal term. -/
theorem neutral {w : ℤ → ℝ → ℝ} {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {c : ℝ}
    (hc : SubvolumeConvolution w) (hs : ∀ t, 0 ≤ t → Summable (fun j => ‖w j t‖))
    (hA : WeakAnsatz w F f) (hF : HasDerivWithinAt F c (Ici 0) 0)
    (hf : ∀ k, k ≠ 0 → DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (hd : SlopeDominated w) (d : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (w d) (c * w d x + f 1 0 * (w (d+1) x + w (d-1) x)) (Ici 0) x := by
  obtain ⟨δ,hδ,u,hu,hb⟩ := hd
  obtain ⟨C,hC,H⟩ := exists_bound (g := w) hδ hu (by simpa only [Real.norm_eq_abs] using hb)
  have D := derivative_of_bounded_slopes hc hs hδ hC H (weakSlope c f)
    (weakAnsatz_hasDerivWithinAt hA hF hf) d hx
  rw [tsum_eq_sum (s := {0, 1, -1})] at D
  · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at D
    simpa [weakSlope, ansatzSlope, mul_add, add_comm, add_left_comm, add_assoc] using D
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [weakSlope, hj.1, ansatzSlope, natAbs_ne_one_of_not_mem hj.2.1 hj.2.2]

/-- In the signed complex case the +1 slope multiplies the d−1 sector. -/
theorem signed {w f : ℤ → ℝ → ℂ}
    (hc : SubvolumeConvolution w) (hs : ∀ t, 0 ≤ t → Summable (fun j => ‖w j t‖))
    (hA : ComplexAnsatz w f)
    (hf : ∀ j, DifferentiableWithinAt ℝ (f j) (Ici 0) 0)
    (hd : SlopeDominatedC w) (d : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (w d) (f 1 0 * w (d-1) x + f (-1) 0 * w (d+1) x) (Ici 0) x := by
  obtain ⟨δ,hδ,u,hu,hb⟩ := hd
  obtain ⟨C,hC,H⟩ := exists_bound hδ hu hb
  have D := derivative_of_bounded_slopes hc hs hδ hC H (complexSlope f)
    (fun j => complexAnsatz_hasDerivWithinAt hA j (hf j)) d hx
  rw [tsum_eq_sum (s := {1, -1})] at D
  · rw [Finset.sum_pair (by decide)] at D
    simpa [complexSlope] using D
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [complexSlope, natAbs_ne_one_of_not_mem hj.1 hj.2]

end Laws

/-- Any of the three constant-coefficient laws is smooth on its domain, including
the endpoint of the closed ray. No summability is required for this step. -/
theorem smooth_on {K : Type*} [RCLike K] {g : ℤ → ℝ → K}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) {a b c : K}
    (h : ∀ d x, x ∈ s → HasDerivWithinAt (g d)
      (c * g d x + (a * g (d+1) x + b * g (d-1) x)) s x) (d : ℤ) :
    ContDiffOn ℝ ∞ (g d) s := by
  have hd (j : ℤ) : DifferentiableOn ℝ (g j) s :=
    fun x hx => (h j x hx).differentiableWithinAt
  rw [contDiffOn_infty]
  intro n
  induction n generalizing d with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using (hd d).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs]
    refine ⟨hd d, fun hbad => (WithTop.coe_ne_top hbad).elim, ?_⟩
    have H : ContDiffOn ℝ (n : ℕ∞ω)
        (fun x => c * g d x + (a * g (d+1) x + b * g (d-1) x)) s :=
      (contDiffOn_const.mul (ih d)).add
        ((contDiffOn_const.mul (ih (d+1))).add (contDiffOn_const.mul (ih (d-1))))
    exact H.congr fun x hx => (h d x hx).derivWithin (hs x hx)

/-- The real recurrence uses within derivatives, including at zero. -/
def Recurrence (w : ℤ → ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ d x, 0 ≤ x → HasDerivWithinAt (w d) (b * (w (d+1) x + w (d-1) x)) (Ici 0) x

theorem smooth {w : ℤ → ℝ → ℝ} {b : ℝ} (h : Recurrence w b) (d : ℤ) :
    ContDiffOn ℝ ∞ (w d) (Ici 0) :=
  smooth_on (uniqueDiffOn_Ici 0) (a := b) (b := b) (c := 0)
    (fun j x hx => by simpa only [zero_mul, zero_add, ← mul_add] using h j x hx) d

theorem canonical (b : ℝ) (d : ℤ) (x : ℝ) :
    HasDerivAt (fun t => besselI d (2*b*t))
      (b * (besselI (d+1) (2*b*x) + besselI (d-1) (2*b*x))) x := by
  have h := (besselI_deriv d (2*b*x)).comp x ((hasDerivAt_id x).const_mul (2*b))
  exact h.congr_deriv (by ring)

/-- Splice a real solution to the canonical solution on negative times only.
Matching values at zero force matching derivatives there. -/
theorem extend_law {w : ℤ → ℝ → ℝ} {b : ℝ} (h : Recurrence w b)
    (h0 : ∀ j, w j 0 = if j = 0 then 1 else 0) :
    ∃ G : ℤ → ℝ → ℝ, (∀ d, EqOn (G d) (w d) (Ici 0)) ∧
      ∀ d x, HasDerivAt (G d) (b * (G (d+1) x + G (d-1) x)) x := by
  let G := fun (d : ℤ) (x : ℝ) => if 0 ≤ x then w d x else besselI d (2*b*x)
  have plus (d : ℤ) : EqOn (G d) (w d) (Ici 0) := fun _ hx => ite_eq_left hx
  have minus (d : ℤ) : EqOn (G d) (fun x => besselI d (2*b*x)) (Iic 0) := by
    intro x hx
    rcases (show x ≤ 0 from hx).eq_or_lt with rfl | hneg
    · simp [G, h0, besselI_at_zero]
    · exact ite_eq_right hneg.not_ge
  refine ⟨G, plus, ?_⟩
  intro d x
  have right (hx : 0 ≤ x) : HasDerivWithinAt (G d) (b * (G (d+1) x + G (d-1) x)) (Ici 0) x := by
    rw [plus _ hx, plus _ hx]
    exact (h d x hx).congr (fun _ hy => plus _ hy) (plus _ hx)
  have left (hx : x ≤ 0) : HasDerivWithinAt (G d) (b * (G (d+1) x + G (d-1) x)) (Iic 0) x := by
    rw [minus _ hx, minus _ hx]
    exact (canonical b d x).hasDerivWithinAt.congr (fun _ hy => minus _ hy) (minus _ hx)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (left hx.le).hasDerivAt (Iic_mem_nhds hx)
  · exact ((left le_rfl).union (right le_rfl)).hasDerivAt
      (Filter.mem_of_superset univ_mem fun y _ => le_total y 0)
  · exact (right hx.le).hasDerivAt (Ici_mem_nhds hx)

open T001_97


/-- Transfer the half-line derivatives to a complex-valued solution on the line. -/
theorem lift_jets {w : ℤ → ℝ → ℝ} {b : ℝ} (h : Recurrence w b)
    (h0 : ∀ j, w j 0 = if j = 0 then 1 else 0) :
    ∃ F : ℤ → ℝ → ℂ, (∀ j, F j 0 = if j = 0 then 1 else 0) ∧
      (∀ j t, HasDerivAt (F j) ((b:ℂ) * (F (j+1) t + F (j-1) t)) t) ∧
      ∀ d n, iteratedDerivWithin n (fun t => (w d t : ℂ)) (Ici 0) 0 = iteratedDeriv n (F d) 0 := by
  obtain ⟨G,hG,hder⟩ := extend_law h h0
  let F : ℤ → ℝ → ℂ := fun j t => G j t
  have f0 (j : ℤ) : F j 0 = if j = 0 then 1 else 0 := by
    change (↑(G j 0) : ℂ) = _
    rw [hG j (by simp : (0:ℝ) ∈ Ici 0), h0]
    split <;> simp
  have fd (j : ℤ) (t : ℝ) : HasDerivAt (F j) ((b:ℂ) * (F (j+1) t + F (j-1) t)) t := by
    simpa [F] using (hder j t).ofReal_comp
  refine ⟨F, f0, fd, ?_⟩
  intro d n
  have fs : ContDiff ℝ ∞ (F d) := by
    rw [← contDiffOn_univ]
    exact smooth_on uniqueDiffOn_univ (a := (b:ℂ)) (b := (b:ℂ)) (c := 0)
      (fun j t _ => by simpa only [zero_mul, zero_add, ← mul_add] using
        (fd j t).hasDerivWithinAt (s := univ)) d
  have eq : EqOn (fun t => (w d t : ℂ)) (F d) (Ici 0) :=
    fun t ht => congrArg Complex.ofReal (hG d ht).symm
  rw [iteratedDerivWithin_congr (n := n) eq (by simp : (0:ℝ) ∈ Ici 0),
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (contDiff_infty.mp fs n).contDiffAt (by simp : (0:ℝ) ∈ Ici 0)]

/-- The binomial at zero uses both ends of the index range, even for d < 0. -/
theorem ray_coefficients {w : ℤ → ℝ → ℝ} {b : ℝ} (h : Recurrence w b)
    (h0 : ∀ j, w j 0 = if j = 0 then 1 else 0) (d : ℤ) (n : ℕ) :
    iteratedDerivWithin n (fun t => (w d t : ℂ)) (Ici 0) 0 =
      if d.natAbs ≤ n ∧ (2:ℤ) ∣ ((n:ℤ) - d)
      then (b:ℂ)^n * (n.choose (((n:ℤ) - d).toNat / 2) : ℂ)
      else 0 := by
  obtain ⟨F,f0,fd,jet⟩ := lift_jets h h0
  rw [jet, lattice_iteratedDeriv_zero F b f0 fd]

/-- The Taylor series formed from right derivatives always sums to the canonical
solution. The recurrence alone does not identify that sum with w. -/
theorem ray_taylor {w : ℤ → ℝ → ℝ} {b : ℝ} (h : Recurrence w b)
    (h0 : ∀ j, w j 0 = if j = 0 then 1 else 0) (d : ℤ) (x : ℝ) :
    HasSum (fun n : ℕ => iteratedDerivWithin n (fun t => (w d t : ℂ)) (Ici 0) 0 *
        (x : ℂ) ^ n / (n.factorial : ℂ)) (besselI d (2*b*x) : ℂ) := by
  obtain ⟨F,f0,fd,jet⟩ := lift_jets h h0
  have ht := lattice_taylor_hasSum_besselISer F b f0 fd d x
  rw [← besselIC_eq_besselISer, show (2:ℂ) * b * (x:ℂ) = ↑(2*b*x) by push_cast; rfl,
    besselIC_ofReal] at ht
  exact ht.congr_fun fun n => by rw [jet]

/-- For the normalized strong ansatz the series actually reconstructs the function.
Only at this last identification do we use the Bessel solution of T001-55. -/
theorem reconstruction {w : ℤ → ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hc : SubvolumeConvolution w) (hs : ∀ t, 0 ≤ t → Summable (fun j => ‖w j t‖))
    (hA : SmallVolumeAnsatz w f) (hf0 : f 0 0 = 1)
    (hf : ∀ k, DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (hd : SlopeDominated w) (d : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffOn ℝ ∞ (w d) (Ici 0) ∧
    HasSum (fun n : ℕ => iteratedDerivWithin n (fun t => (w d t : ℂ)) (Ici 0) 0 *
        (x : ℂ) ^ n / (n.factorial : ℂ)) (w d x : ℂ) := by
  have law : Recurrence w (f 1 0) := fun j _ ht => symmetric hc hs hA hf hd j ht
  have h0 (j : ℤ) : w j 0 = if j = 0 then 1 else 0 := by
    rw [hA j 0 le_rfl]
    by_cases hj : j = 0
    · simp [hj, hf0]
    · simp [hj, zero_pow (Int.natAbs_ne_zero.mpr hj)]
  refine ⟨smooth law d, ?_⟩
  have ht := ray_taylor law h0 d x
  rwa [← sectors_eq_besselI_of_ansatz w f hc hs hA hf0 hf hd d x hx] at ht

theorem zero_rate {w : ℤ → ℝ → ℝ} (h : Recurrence w 0)
    (h0 : ∀ j, w j 0 = if j = 0 then 1 else 0) (d : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    w d x = w d 0 := by
  obtain ⟨G,he,hd⟩ := extend_law h h0
  rw [← he d hx, ← he d (by simp : (0:ℝ) ∈ Ici 0)]
  exact is_const_of_deriv_eq_zero (fun t => (hd d t).differentiableAt)
    (fun t => by rw [(hd d t).deriv, zero_mul]) _ _

/-! A smooth perturbation with zero initial data. No spatial growth bound is imposed. -/

def seed (t : ℝ) : ℝ := expNegInvGlue (t-1)

def row (b : ℝ) : ℕ → ℝ → ℝ
  | 0 => seed
  | 1 => fun t => deriv seed t / (2*b)
  | n+2 => fun t => deriv (row b (n+1)) t / b - row b n t

theorem seed_good : ContDiff ℝ ∞ seed ∧ ∀ t < 1, seed t = 0 := by
  refine ⟨expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const), ?_⟩
  exact fun _ ht => expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht.le)

theorem row_good (b : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (row b n) ∧ ∀ t < 1, row b n t = 0 := by
  have hz {f : ℝ → ℝ} (hf : ∀ t < 1, f t = 0) {t : ℝ} (ht : t < 1) :
      deriv f t = 0 := by
    have eq : f =ᶠ[𝓝 t] (fun _ => 0) := (eventually_lt_nhds ht).mono hf
    rw [eq.deriv_eq, deriv_const]
  induction n using Nat.twoStepInduction with
  | zero => exact seed_good
  | one =>
    rw [row]
    exact ⟨((contDiff_infty_iff_deriv.mp seed_good.1).2).div_const _,
      fun t ht => by simp only [hz seed_good.2 ht, zero_div]⟩
  | more n h k =>
    rw [row]
    exact ⟨(((contDiff_infty_iff_deriv.mp k.1).2).div_const _).sub h.1,
      fun t ht => by simp only [hz k.2 ht, zero_div, h.2 t ht, sub_zero]⟩

theorem row_law {b : ℝ} (hb : b ≠ 0) (d : ℤ) (x : ℝ) :
    HasDerivAt (row b d.natAbs)
      (b * (row b (d+1).natAbs x + row b (d-1).natAbs x)) x := by
  have hd := (contDiff_infty_iff_deriv.mp (row_good b d.natAbs).1).1 x
  refine hd.hasDerivAt.congr_deriv ?_
  rcases lt_trichotomy d 0 with hn | rfl | hp
  · obtain ⟨n, he⟩ : ∃ n : ℕ, d.natAbs = n+1 := ⟨d.natAbs-1, by omega⟩
    rw [show (d+1).natAbs = n by omega, show (d-1).natAbs = n+2 by omega, he]
    simp only [row]
    field_simp
    ring
  · change deriv (row b 0) x = b * (row b 1 x + row b 1 x)
    rw [row, row]
    field_simp
    ring
  · obtain ⟨n, he⟩ : ∃ n : ℕ, d.natAbs = n+1 := ⟨d.natAbs-1, by omega⟩
    rw [show (d+1).natAbs = n+2 by omega, show (d-1).natAbs = n by omega, he]
    simp only [row]
    field_simp
    ring

/-- For each nonzero rate, a normalized smooth solution without a convolution
hypothesis disagrees with its Taylor sum at index zero and time two. -/
theorem recurrence_alone {b : ℝ} (hb : b ≠ 0) :
    ∃ w : ℤ → ℝ → ℝ, Recurrence w b ∧ (∀ j, w j 0 = if j = 0 then 1 else 0) ∧
      ContDiffOn ℝ ∞ (w 0) (Ici 0) ∧
      ¬ HasSum (fun n : ℕ => iteratedDerivWithin n (fun t => (w 0 t : ℂ)) (Ici 0) 0 *
          (2 : ℂ) ^ n / (n.factorial : ℂ)) (w 0 2 : ℂ) := by
  let w := fun (d : ℤ) (t : ℝ) => besselI d (2*b*t) + row b d.natAbs t
  have law : Recurrence w b := by
    intro d x _
    exact (((canonical b d x).add (row_law hb d x)).congr_deriv
      (show _ = b * (w (d+1) x + w (d-1) x) by dsimp [w]; ring)).hasDerivWithinAt
  have h0 (j : ℤ) : w j 0 = if j = 0 then 1 else 0 := by
    simp [w, (row_good b j.natAbs).2 0 zero_lt_one, besselI_at_zero]
  refine ⟨w, law, h0, smooth law 0, ?_⟩
  intro H
  have H' := ray_taylor law h0 0 2
  rw [Complex.ofReal_ofNat] at H'
  have eq := Complex.ofReal_injective (H.unique H')
  have hp : 0 < row b (0:ℤ).natAbs 2 := expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ) < 2-1)
  exact (ne_of_gt (lt_add_of_pos_right (besselI 0 (2*b*2)) hp)) eq

/-- The non-dominated example in T001-55 fails convolution already at t = u = 1. -/
theorem spike_fails : ¬ SubvolumeConvolution spike := by
  intro hc
  have H := (hc.summable 0 1 1 zero_le_one zero_le_one).sum_le_tsum {0,1}
    (fun j _ => by unfold spike; split_ifs <;> norm_num)
  rw [← hc.convolution 0 1 1 zero_le_one zero_le_one] at H
  norm_num [spike] at H

/-- A moving unit slope separates the two bounds as conditions on families.
This comparison makes no convolution assumption. -/
theorem bounds_differ :
    ∃ w : ℤ → ℝ → ℝ, BoundedSlopes w 1 1 ∧ ¬ SlopeDominated w := by
  let w := fun (j : ℤ) (t : ℝ) => if j = ⌈t⁻¹⌉ then t else 0
  have wz (j : ℤ) : w j 0 = 0 := by simp [w]
  refine ⟨w, ?_, ?_⟩
  · intro h hp _
    have H : HasSum (fun j => ‖slope (w j) 0 h‖) 1 := by
      refine (hasSum_ite_eq ⌈h⁻¹⌉ (1:ℝ)).congr_fun fun j => ?_
      rw [slope_def_module, sub_zero, wz, sub_zero, smul_eq_mul]
      by_cases hj : j = ⌈h⁻¹⌉ <;> simp [w, hj, hp.ne']
    exact ⟨H.summable, H.tsum_eq.le⟩
  · rintro ⟨δ,hδ,u,hu,H⟩
    have hu0 : Tendsto (fun n : ℕ => u (n:ℤ)) atTop (𝓝 0) :=
      (hu.comp_injective (Nat.cast_injective (R := ℤ))).tendsto_atTop_zero
    have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    obtain ⟨n,hn,hs,hl⟩ := ((eventually_gt_atTop (0:ℕ)).and
      ((hu0.eventually (gt_mem_nhds zero_lt_one)).and
        (hi.eventually (Iic_mem_nhds hδ)))).exists
    have hp : 0 < (n:ℝ)⁻¹ := by positivity
    have b := H (n:ℤ) _ hp hl
    have he : w (n:ℤ) (n:ℝ)⁻¹ = (n:ℝ)⁻¹ := by simp [w]
    rw [wz, he, sub_zero, abs_of_pos hp] at b
    exact (not_lt_of_ge b) (mul_lt_of_lt_one_left hp hs)


end

/-- Direct recurrence for the reduced weights. -/
def recurrence_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_149.symmetric"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1817
    lineEnd := 1831
    latexLabel := some "eq:derszero" }
  assumptions := ["Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06", "Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

/-- Taylor reconstruction for the reduced weights. -/
def reconstruction_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_149.reconstruction"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1841
    lineEnd := 1854
    latexLabel := some "eq:Zbeta" }
  assumptions := ["Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06", "Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_149
