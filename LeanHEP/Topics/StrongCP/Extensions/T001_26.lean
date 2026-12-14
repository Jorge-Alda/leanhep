/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Claims.SubvolumeConvolution
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Zero-volume normalization (T001-26, ANOM-001-06)

Ai:2022htq (arXiv:2205.15093v1), `CP_proceedings_arxiv.tex:L138-L141`,
specializes eq:clustertilde0 to zero volume. This gives a convolution
idempotent. Nontriviality and absolute summability of the zero-volume
slice suffice to obtain the Kronecker delta. A half-circle indicator
gives a parity-even counterexample if absolute summability is omitted.

Signed by `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`.
-/

namespace LeanHEP.Topics.StrongCP.ZeroVolume

open AddCircle MeasureTheory Set
open scoped Real ComplexConjugate ENNReal InnerProductSpace

noncomputable section

/-- Parseval paired with the modulation of the conjugate gives the full
convolution, including summability, even for a discontinuous L² function. -/
lemma hasSum_square_coeff {f : UnitAddCircle → ℂ}
    (hf : MemLp f 2 haarAddCircle) (n : ℤ) :
    HasSum (fun k : ℤ => fourierCoeff f k * fourierCoeff f (n - k))
      (fourierCoeff (fun x => f x * f x) n) := by
  have hm : MemLp (fun x => fourier n x * conj (f x)) 2 haarAddCircle :=
    (ContinuousMap.memLp (p := ∞) haarAddCircle ℂ (fourier n)).mul hf.star
  have pair (k : ℤ) :
      ⟪hm.toLp, fourierBasis k⟫_ℂ = fourierCoeff f (n - k) := by
    rw [coe_fourierBasis, L2.inner_def, fourierCoeff]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp, coeFn_fourierLp 2 k] with t ht hu
    rw [ht, hu, RCLike.inner_apply', map_mul, starRingEnd_self_apply,
      ← fourier_neg, smul_eq_mul, neg_sub, sub_eq_add_neg, fourier_add]
    ring
  have val : ⟪hm.toLp, hf.toLp⟫_ℂ = fourierCoeff (fun x => f x * f x) n := by
    rw [L2.inner_def, fourierCoeff]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp] with t ht hu
    rw [ht, hu, RCLike.inner_apply', map_mul, starRingEnd_self_apply,
      ← fourier_neg, smul_eq_mul, mul_assoc]
  rw [← val]
  refine (fourierBasis.hasSum_inner_mul_inner hm.toLp hf.toLp).congr_fun fun k => ?_
  rw [pair, ← HilbertBasis.repr_apply_apply, fourierBasis_repr,
    fourierCoeff_congr_ae hf.coeFn_toLp, mul_comm]

/-- Every absolutely summable sequence on ℤ is the coefficient sequence
of a continuous function on the circle. -/
lemma continuous_series {c : ℤ → ℂ} (hc : Summable c) :
    ∃ F : C(UnitAddCircle, ℂ), fourierCoeff F = c := by
  have hs : Summable (fun k => c k • (fourier k : C(UnitAddCircle, ℂ))) := by
    refine Summable.of_norm ?_
    simp_rw [norm_smul, fourier_norm, mul_one]
    exact hc.norm
  refine ⟨∑' i, c i • fourier i, fourierCoeff_eq_of_hasSum (fun x => ?_)⟩
  refine (ContinuousMap.hasSum_apply hs.hasSum x).congr_fun ?_
  intro k
  rw [ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- Connectedness rules out nonconstant continuous idempotents. -/
lemma constant_of_idempotent {F : C(UnitAddCircle, ℂ)} (h : F * F = F) :
    (∀ x, F x = 0) ∨ ∀ x, F x = 1 := by
  have hd (x) : F x = 0 ∨ F x = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (congrArg (fun f : C(UnitAddCircle, ℂ) => f x) h)
  have hfin : (range F).Finite := by
    refine (finite_singleton (1 : ℂ) |>.insert 0).subset ?_
    rintro _ ⟨x, rfl⟩
    exact hd x
  have hconst := (isPreconnected_range F.continuous).isDiscrete_iff_subsingleton.mp
    hfin.isDiscrete
  exact (hd 0).imp
    (fun hz x => (hconst (mem_range_self x) (mem_range_self 0)).trans hz)
    (fun ho x => (hconst (mem_range_self x) (mem_range_self 0)).trans ho)

/-- The only absolutely summable convolution idempotents on ℤ are
zero and the point mass at zero. -/
theorem idempotent_dichotomy {c : ℤ → ℂ} (hc : Summable c)
    (hid : ∀ n : ℤ, HasSum (fun k : ℤ => c k * c (n - k)) (c n)) :
    (∀ n, c n = 0) ∨ ∀ n, c n = if n = 0 then 1 else 0 := by
  obtain ⟨F, hF⟩ := continuous_series hc
  have hs : fourierCoeff (F * F : C(UnitAddCircle, ℂ)) = c := by
    funext n
    have H := hasSum_square_coeff (F.memLp haarAddCircle ℂ) n
    rw [hF] at H
    exact H.unique (hid n)
  have he : F * F = F := by
    have h₁ := hasSum_fourier_series_of_summable (hs.symm ▸ hc : Summable (fourierCoeff
      (F * F : C(UnitAddCircle, ℂ))))
    have h₂ := hasSum_fourier_series_of_summable (hF.symm ▸ hc : Summable (fourierCoeff F))
    rw [hs] at h₁
    rw [hF] at h₂
    exact h₁.unique h₂
  rw [← hF]
  rcases constant_of_idempotent he with hz | ho
  · left
    rw [funext hz, fourierCoeff_const]
    simp [Pi.single_apply]
  · right
    rw [funext ho, fourierCoeff_const]
    simp [Pi.single_apply]

/-- A zero slice at volume zero annihilates all nonnegative volumes. -/
theorem zero_slice {g : ℤ → ℝ → ℝ} (h : SubvolumeConvolution g)
    (hz : ∀ n, g n 0 = 0) (n : ℤ) {Ω : ℝ} (hΩ : 0 ≤ Ω) : g n Ω = 0 := by
  simpa [hz] using h.convolution n Ω 0 hΩ le_rfl

/-- Under subvolume convolution and absolute summability at zero volume,
nontriviality on the physical domain forces the normalization at L141.
Parity and regularity in volume are unnecessary. -/
theorem normalization {g : ℤ → ℝ → ℝ} (h : SubvolumeConvolution g)
    (hs : Summable (fun n => ‖g n 0‖))
    (hne : ∃ n Ω, 0 ≤ Ω ∧ g n Ω ≠ 0) (n : ℤ) :
    g n 0 = if n = 0 then 1 else 0 := by
  have hc : Summable (fun k => (g k 0 : ℂ)) :=
    Complex.summable_ofReal.mpr (Summable.of_norm hs)
  have hid (m : ℤ) : HasSum (fun k : ℤ => (g k 0 : ℂ) * (g (m - k) 0 : ℂ)) (g m 0 : ℂ) := by
    simp_rw [← Complex.ofReal_mul]
    apply Complex.hasSum_ofReal.mpr
    apply (h.summable m 0 0 le_rfl le_rfl).hasSum_iff.mpr
    simpa using (h.convolution m 0 0 le_rfl le_rfl).symm
  rcases idempotent_dichotomy hc hid with hz | ho
  · obtain ⟨m, Ω, hΩ, hm⟩ := hne
    exact False.elim (hm (zero_slice h (fun k => Complex.ofReal_eq_zero.mp (hz k)) m hΩ))
  · apply Complex.ofReal_injective
    simpa [apply_ite] using ho n

/-- These two conditions also follow from the normalization itself. -/
theorem normalization_iff {g : ℤ → ℝ → ℝ} (h : SubvolumeConvolution g) :
    (∀ n, g n 0 = if n = 0 then 1 else 0) ↔
      Summable (fun n => ‖g n 0‖) ∧ ∃ n Ω, 0 ≤ Ω ∧ g n Ω ≠ 0 := by
  refine ⟨fun hδ => ⟨?_, 0, 0, le_rfl, by simp [hδ]⟩,
    fun ⟨hs, hne⟩ => normalization h hs hne⟩
  apply summable_of_ne_finset_zero (s := {0})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [hδ, hn]

/-- The nonzero modes are sin(nπ/2)/(πn). The removable singularity
at the origin is assigned its value separately. -/
def sincCoeff (n : ℤ) : ℝ :=
  if n = 0 then 1 / 2 else Real.sin (n * π / 2) / (π * n)

@[simp] theorem sincCoeff_zero : sincCoeff 0 = 1 / 2 := ite_eq_left rfl

theorem sincCoeff_neg (n : ℤ) : sincCoeff (-n) = sincCoeff n := by
  simp [sincCoeff, neg_div, div_neg]

def halfArc : UnitAddCircle → ℂ :=
  liftIoc 1 (-(1 / 4)) ((Ioc (-(1 / 4) : ℝ) (1 / 4)).indicator (fun _ => (1 : ℂ)))

lemma halfArc_sq (x : UnitAddCircle) : halfArc x * halfArc x = halfArc x := by
  simp only [halfArc, liftIoc, Function.comp_apply, domRestrict, indicator]
  split <;> simp

lemma halfArc_memLp : MemLp halfArc 2 haarAddCircle := by
  apply MemLp.haarAddCircle
  apply MemLp.memLp_liftIoc
  exact (memLp_const (1 : ℂ)).indicator measurableSet_Ioc.nullMeasurableSet

/-- Integrating the half-circle indicator reduces the period integral
to the arc (−1/4, 1/4] in the unit-period coordinate. -/
lemma halfArc_integral (n : ℤ) :
    fourierCoeff halfArc n =
      ∫ x in (-(1 / 4) : ℝ)..(1 / 4), fourier (-n) (x : UnitAddCircle) := by
  rw [halfArc, fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral,
    add_sub_cancel_left, div_one, one_smul,
    intervalIntegral.integral_of_le (by norm_num : -(1 / 4 : ℝ) ≤ -(1 / 4) + 1),
    intervalIntegral.integral_of_le (by norm_num : -(1 / 4 : ℝ) ≤ 1 / 4)]
  have he (x : ℝ) :
      fourier (-n) (x : UnitAddCircle) •
        (Ioc (-(1 / 4) : ℝ) (1 / 4)).indicator (fun _ => (1 : ℂ)) x =
      (Ioc (-(1 / 4) : ℝ) (1 / 4)).indicator
        (fun y : ℝ => fourier (-n) (y : UnitAddCircle)) x := by
    simp only [Set.indicator]
    split <;> simp
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc le_rfl (by norm_num))]

open Complex in
lemma arc_integral_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    (∫ x in (-(1 / 4) : ℝ)..(1 / 4), fourier (-n) (x : UnitAddCircle)) =
      (sincCoeff n : ℂ) := by
  have hc : Continuous (fun x : ℝ => fourier (-n) (x : UnitAddCircle)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => has_antideriv_at_fourier_neg (T := 1) inferInstance hn x)
    (hc.intervalIntegrable _ _), sincCoeff, ite_eq_right hn, fourier_coe_apply, fourier_coe_apply,
    ofReal_div (Real.sin _) _, ofReal_sin, Complex.sin]
  push_cast
  rw [show 2 * (π : ℂ) * I * -(n : ℂ) * (1 / 4) / 1 = -((n : ℂ) * π / 2) * I by ring,
    show 2 * (π : ℂ) * I * -(n : ℂ) * -(1 / 4) / 1 = (n : ℂ) * π / 2 * I by ring]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring_nf
  simp [I_sq]

lemma halfArc_coeff (n : ℤ) :
    fourierCoeff halfArc n = (sincCoeff n : ℂ) := by
  rw [halfArc_integral]
  by_cases hn : n = 0
  · subst n
    simp only [neg_zero, fourier_zero, intervalIntegral.integral_const, sincCoeff_zero,
      Complex.real_smul, mul_one]
    norm_num
  exact arc_integral_of_ne_zero hn

/-- The coefficient convolution is absolutely convergent at every index. -/
theorem sinc_hasSum (n : ℤ) :
    HasSum (fun k : ℤ => sincCoeff k * sincCoeff (n - k)) (sincCoeff n) := by
  apply Complex.hasSum_ofReal.mp
  have H := hasSum_square_coeff halfArc_memLp n
  simp_rw [halfArc_sq, halfArc_coeff] at H
  simp_rw [Complex.ofReal_mul]
  exact H

/-- A parity-even family independent of volume. -/
def sincModel : PhaseFactorizedSectorModel where
  g n _ := sincCoeff n
  g_neg n _ := sincCoeff_neg n

theorem sinc_convolution : SubvolumeConvolution sincModel.g where
  summable n _ _ _ _ := (sinc_hasSum n).summable
  convolution n _ _ _ _ := (sinc_hasSum n).tsum_eq.symm

/-- Without absolute summability the nonzero, parity-even sinc family
satisfies every convolution law yet has zero-mode weight 1/2 at zero volume. -/
theorem sinc_counterexample :
    SubvolumeConvolution sincModel.g ∧
    (∀ n : ℤ, Summable (fun k : ℤ => ‖sincCoeff k * sincCoeff (n - k)‖)) ∧
    (∀ n Ω, sincModel.g (-n) Ω = sincModel.g n Ω) ∧
    (∃ n Ω, 0 ≤ Ω ∧ sincModel.g n Ω ≠ 0) ∧
    sincModel.g 0 0 = 1 / 2 ∧
    ¬ (∀ n, sincModel.g n 0 = if n = 0 then 1 else 0) ∧
    ¬ Summable (fun n => ‖sincModel.g n 0‖) := by
  have hne : ∃ n Ω, 0 ≤ Ω ∧ sincModel.g n Ω ≠ 0 :=
    ⟨0, 0, le_rfl, by norm_num [sincModel]⟩
  have hfail : ¬ (∀ n, sincModel.g n 0 = if n = 0 then 1 else 0) := by
    intro h
    have := h 0
    norm_num [sincModel] at this
  exact ⟨sinc_convolution, fun n => (sinc_hasSum n).summable.norm, sincModel.g_neg,
    hne, sincCoeff_zero, hfail,
    fun hs => hfail (normalization sinc_convolution hs hne)⟩

end

/-- Extension of Ai:2022htq#ASSUMP-01 to the normalization question
in `CP_proceedings_arxiv.tex:L138-L141`. -/
def normalization_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EXT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.ZeroVolume.normalization_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 138
    lineEnd := 141
    latexLabel := some "eq:clustertilde0"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def sinc_counterexample_provenance : ProvenanceRecord :=
  { normalization_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.ZeroVolume.sinc_counterexample" }

end LeanHEP.Topics.StrongCP.ZeroVolume
