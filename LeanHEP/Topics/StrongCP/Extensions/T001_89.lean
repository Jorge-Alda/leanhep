/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_83
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import LeanHEP.Common.Provenance
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The one-dimensional Zak transform and interval boundary domains

For `L > 0`, restricting a whole-line L² function to the intervals `(nL,(n+1)L]`
and taking the Fourier series in the integer index defines `zakUnitary`. It is a
surjective complex linear isometry onto L² of the angle circle with values in
`IntervalL2 L`. The measures are Lebesgue measure in position and Haar probability
measure in angle. A function supported on finitely many cells has the representative
`∑ₙ exp(-inθ) f(x+nL)` for almost every angle and almost every point in the cell.

Multiplication by a pointwise L-periodic, essentially bounded, a.e. strongly measurable function
intertwines on the whole Hilbert space. For compactly supported C² input the same
transform takes the pair `(f,-f''+vf)` into the corresponding interval graph for
almost every angle and every real lift of that angle. The fiber domain is precisely
`InH2Bloch`. The translate sums for the input and its first derivative both acquire
the factor `exp(iθ)` across the cell. The compactly supported smooth inputs are
dense in the whole-line L² norm. At each angle the closed fiber graph is the closure,
in the product norm, of the span of the smooth Bloch modes paired with their
Hamiltonian images.

For a general boundary unitary, `IntervalH2` uses a smooth lift and a periodic
weighted Fourier remainder. Membership is equivalent to existence of an L² negative
second derivative tested against twice differentiable states with continuous
derivatives and zero endpoint values and slopes. Every member of the weak operator
domain has a C¹ representative. For any such representative the pair belongs to the
graph exactly when it passes the second-derivative test and its traces satisfy the
unitary relation. The endpoint derivatives are taken within the interval.
`weakDomain_classical_endpoints` gives the Dirichlet, Neumann, separated Robin and
left-Dirichlet/right-Neumann conditions.

The comparison with the repeated cells in `Ai:2024vfa#EQ-11`
(`arXiv:2403.00747v1`, `torus.tex:L398-L405`) is an extension in one space dimension.
The common-phase questions in `Ai:2024vfa#CLAIM-02` (`torus.tex:L462-L466`) and
`Ai:2024cnp#CLAIM-06` (`arXiv:2404.16026v2`, `reply_to_recents.tex:L135`) motivate
the comparison of boundary conditions. The source results about gauge fields and
distributional normalization remain outside the scope of these interval theorems.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.BlochBoundary.ContinuousFloquet

open Filter MeasureTheory Set Real Topology
open scoped ENNReal ComplexConjugate InnerProductSpace lp
open LeanHEP LeanHEP.Topics.StrongCP.BlochBoundary
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions
open LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet

noncomputable section

/-! ## Decomposition of the line into intervals -/

abbrev translatedCell (L : ℝ) (n : ℤ) := Ioc (n • L) ((n + 1) • L)

lemma cellTranslate_mp (L : ℝ) (n : ℤ) :
    MeasurePreserving (fun x : ℝ => x + n • L) (volume.restrict (Ioc 0 L))
      (volume.restrict (translatedCell L n)) := by
  have H := (measurePreserving_add_right (volume : Measure ℝ) (n • L)).restrict_preimage
    (measurableSet_Ioc (a := n • L) (b := (n + 1) • L))
  have he : (fun x : ℝ => x + n • L) ⁻¹' translatedCell L n = Ioc 0 L := by
    ext x
    simp only [mem_preimage, translatedCell, mem_Ioc, add_smul, one_smul]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  rwa [← he]

lemma cellUntranslate_mp (L : ℝ) (n : ℤ) :
    MeasurePreserving (fun x : ℝ => x + -(n • L)) (volume.restrict (translatedCell L n))
      (volume.restrict (Ioc 0 L)) := by
  have H := (measurePreserving_add_right (volume : Measure ℝ) (-(n • L))).restrict_preimage
    (measurableSet_Ioc (a := (0 : ℝ)) (b := L))
  have he : (fun x : ℝ => x + -(n • L)) ⁻¹' Ioc 0 L = translatedCell L n := by
    ext x
    simp only [mem_preimage, translatedCell, mem_Ioc, add_smul, one_smul]
    constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith
  rwa [← he]

lemma cellL2_norm_sq {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_def, toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  simpa only [Real.sqrt_eq_rpow, one_div] using
    Real.sq_sqrt (integral_nonneg (μ := μ) fun x : ℝ => sq_nonneg ‖f x‖)

lemma cellRestrict_memLp (L : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    MemLp (fun x : ℝ => f (x + n • L)) 2 (volume.restrict (Ioc 0 L)) :=
  ((Lp.memLp f).restrict _).comp_measurePreserving (cellTranslate_mp L n)

def cellRestrict (L : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) : IntervalL2 L :=
  (cellRestrict_memLp L f n).toLp _

lemma cellRestrict_ae (L : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    cellRestrict L f n =ᵐ[volume.restrict (Ioc 0 L)] fun x => f (x + n • L) :=
  (cellRestrict_memLp L f n).coeFn_toLp

lemma cellRestrict_norm_sq (L : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    ‖cellRestrict L f n‖ ^ 2 = ∫ x in translatedCell L n, ‖f x‖ ^ 2 := by
  rw [cellL2_norm_sq]
  calc
    _ = ∫ x in Ioc 0 L, ‖f (x + n • L)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [cellRestrict_ae L f n] with x hx using by rw [hx]
    _ = _ := (cellTranslate_mp L n).integral_comp
      (Homeomorph.addRight (n • L)).isClosedEmbedding.measurableEmbedding (fun x => ‖f x‖ ^ 2)

lemma cellRestrict_hasSum {L : ℝ} (hL : 0 < L) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n : ℤ => ‖cellRestrict L f n‖ ^ 2) (‖f‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h := hasSum_integral_iUnion (fun _ : ℤ => measurableSet_Ioc)
    (pairwise_disjoint_Ioc_zsmul L) hi.integrableOn
  simpa only [cellRestrict_norm_sq, cellL2_norm_sq f, translatedCell, iUnion_Ioc_zsmul hL,
    Measure.restrict_univ] using h

def cellSequence {L : ℝ} (hL : 0 < L) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ℓ²(ℤ, IntervalL2 L) :=
  ⟨cellRestrict L f, memℓp_gen (by simpa using (cellRestrict_hasSum hL f).summable)⟩

def cellIsometry {L : ℝ} (hL : 0 < L) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] ℓ²(ℤ, IntervalL2 L) where
  toFun := cellSequence hL
  map_add' f g := by
    apply lp.ext
    funext n
    change cellRestrict L (f + g) n = cellRestrict L f n + cellRestrict L g n
    apply Lp.ext
    have h := (cellTranslate_mp L n).quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae (s := translatedCell L n) (Lp.coeFn_add f g))
    filter_upwards [cellRestrict_ae L (f + g) n, cellRestrict_ae L f n,
      cellRestrict_ae L g n, Lp.coeFn_add (cellRestrict L f n) (cellRestrict L g n),
      h] with x hfg hf hg hsum hx
    simpa only [Function.comp_apply, Pi.add_apply] using hfg.trans
      ((hx.trans (congrArg₂ (· + ·) hf.symm hg.symm)).trans hsum.symm)
  map_smul' c f := by
    apply lp.ext
    funext n
    change cellRestrict L (c • f) n = c • cellRestrict L f n
    apply Lp.ext
    have h := (cellTranslate_mp L n).quasiMeasurePreserving.ae_eq_comp
      (ae_restrict_of_ae (s := translatedCell L n) (Lp.coeFn_smul c f))
    filter_upwards [cellRestrict_ae L (c • f) n, cellRestrict_ae L f n,
      Lp.coeFn_smul c (cellRestrict L f n), h] with x hcf hf hsm hx
    exact hcf.trans ((hx.trans (congrArg (c • ·) hf.symm)).trans hsm.symm)
  norm_map' f := by
    have hs : HasSum (fun n : ℤ => ‖cellRestrict L f n‖ ^ 2) (‖cellSequence hL f‖ ^ 2) := by
      change HasSum (fun n : ℤ => ‖(cellSequence hL f) n‖ ^ 2) _
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.hasSum_norm (p := 2) (by norm_num) (cellSequence hL f)
    have h := hs.unique (cellRestrict_hasSum hL f)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def glueCells {L : ℝ} (hL : 0 < L) (a : ℓ²(ℤ, IntervalL2 L)) (x : ℝ) : ℂ :=
  a (toIocDiv hL 0 x) (x - toIocDiv hL 0 x • L)

lemma glueCells_on {L : ℝ} (hL : 0 < L) (a : ℓ²(ℤ, IntervalL2 L)) (n : ℤ) :
    glueCells hL a =ᵐ[volume.restrict (translatedCell L n)] fun x => a n (x + -(n • L)) := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := n • L) (b := (n + 1) • L))]
    with x hx
  have hn : toIocDiv hL 0 x = n := by
    apply toIocDiv_eq_of_sub_zsmul_mem_Ioc
    simp only [mem_Ioc, add_smul, one_smul] at hx ⊢
    constructor <;> linarith [hx.1, hx.2]
  simp [glueCells, hn, sub_eq_add_neg]

lemma glueCells_memLp {L : ℝ} (hL : 0 < L) (a : ℓ²(ℤ, IntervalL2 L)) :
    MemLp (glueCells hL a) 2 (volume : Measure ℝ) := by
  have hm (n : ℤ) : MemLp (glueCells hL a) 2 (volume.restrict (translatedCell L n)) :=
    (memLp_congr_ae (glueCells_on hL a n)).mpr
      ((Lp.memLp (a n)).comp_measurePreserving (cellUntranslate_mp L n))
  have hi (n : ℤ) := (memLp_two_iff_integrable_sq_norm (hm n).aestronglyMeasurable).mp (hm n)
  have he (n : ℤ) : (∫ x in translatedCell L n, ‖‖glueCells hL a x‖ ^ 2‖) = ‖a n‖ ^ 2 := by
    rw [cellL2_norm_sq]
    calc
      _ = ∫ x in translatedCell L n, ‖a n (x + -(n • L))‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [glueCells_on hL a n] with x hx using by rw [hx, Real.norm_of_nonneg (sq_nonneg _)]
      _ = _ := (cellUntranslate_mp L n).integral_comp
        (Homeomorph.addRight (-(n • L))).isClosedEmbedding.measurableEmbedding (fun x => ‖a n x‖ ^ 2)
  have ha : AEStronglyMeasurable (glueCells hL a) volume := by
    simpa only [translatedCell, iUnion_Ioc_zsmul hL, Measure.restrict_univ] using
      (AEStronglyMeasurable.iUnion fun n : ℤ => (hm n).aestronglyMeasurable)
  apply (memLp_two_iff_integrable_sq_norm ha).mpr
  have hs : Summable (fun n : ℤ => ‖a n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using a.property.summable (by norm_num)
  simpa only [IntegrableOn, translatedCell, iUnion_Ioc_zsmul hL, Measure.restrict_univ] using
    integrableOn_iUnion_of_summable_integral_norm hi (by simpa only [he] using hs)

lemma cellIsometry_surjective {L : ℝ} (hL : 0 < L) :
    Function.Surjective (cellIsometry hL) := by
  intro a
  let f := (glueCells_memLp hL a).toLp _
  refine ⟨f, lp.ext ?_⟩
  funext n
  apply Lp.ext
  change cellRestrict L f n =ᵐ[volume.restrict (Ioc 0 L)] a n
  have hf : ⇑f =ᵐ[volume.restrict (translatedCell L n)] glueCells hL a :=
    ae_restrict_of_ae (glueCells_memLp hL a).coeFn_toLp
  have h := (cellTranslate_mp L n).quasiMeasurePreserving.ae_eq_comp (hf.trans (glueCells_on hL a n))
  filter_upwards [cellRestrict_ae L f n, h] with x hx hy
  exact hx.trans (by simpa only [Function.comp_apply, add_neg_cancel_right] using hy)

/-- The unitary decomposition of the real line into cells of positive length `L`. -/
def cellUnitary {L : ℝ} (hL : 0 < L) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] ℓ²(ℤ, IntervalL2 L) :=
  LinearIsometryEquiv.ofSurjective (cellIsometry hL) (cellIsometry_surjective hL)

/-- On the base interval the `n`th cell is the original wavefunction translated by `nL`. -/
theorem cellUnitary_ae {L : ℝ} (hL : 0 < L) (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ) :
    ((cellUnitary hL f) n) =ᵐ[volume.restrict (Ioc 0 L)] fun x => f (x + (n : ℝ) * L) := by
  change cellRestrict L f n =ᵐ[volume.restrict (Ioc 0 L)] _
  simpa only [zsmul_eq_mul] using cellRestrict_ae L f n

/-! ## Fourier synthesis in the cell index -/

attribute [local instance] twoPiPositive

/-- Haar probability measure on the circle of angles. -/
abbrev AngleHaar := @AddCircle.haarAddCircle (2 * π) twoPiPositive

/-- Scalar multiplication on each fibre of an angular square-integrable function. -/
def angularTensor (L : ℝ) :
    IntervalL2 L →L[ℂ] Angular →L[ℂ] Lp (IntervalL2 L) 2 AngleHaar :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := IntervalL2 L)).flip.compLpL₂ 2 AngleHaar

theorem angularTensor_ae (L : ℝ) (v : IntervalL2 L) (f : Angular) :
    angularTensor L v f =ᵐ[AngleHaar] fun t => f t • v :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp f

theorem angularTensor_inner (L : ℝ) (v w : IntervalL2 L) (f g : Angular) :
    ⟪angularTensor L v f, angularTensor L w g⟫_ℂ = ⟪f, g⟫_ℂ * ⟪v, w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def (f := f), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [angularTensor_ae L v f, angularTensor_ae L w g] with t hv hw
  rw [hv, hw, inner_smul_left, inner_smul_right, RCLike.inner_apply', mul_assoc]

/-- The angular Fourier mode of a single cell, with the negative synthesis sign. -/
def cellMode (L : ℝ) (n : ℤ) :
    IntervalL2 L →ₗᵢ[ℂ] Lp (IntervalL2 L) 2 AngleHaar :=
  ((angularTensor L).flip (fourierLp 2 (-n))).toLinearMap.isometryOfInner <| by
    intro v w
    change ⟪angularTensor L v (fourierLp 2 (-n)), angularTensor L w (fourierLp 2 (-n))⟫_ℂ = _
    rw [angularTensor_inner, inner_self_eq_one_of_norm_eq_one (orthonormal_fourier.1 (-n)), one_mul]

theorem cellMode_orthogonal (L : ℝ) :
    OrthogonalFamily ℂ (fun _ : ℤ => IntervalL2 L) (cellMode L) := by
  intro i j hij v w
  change ⟪angularTensor L v (fourierLp 2 (-i)), angularTensor L w (fourierLp 2 (-j))⟫_ℂ = 0
  rw [angularTensor_inner, orthonormal_fourier.2 ((by omega : -i ≠ -j)), zero_mul]

theorem cellMode_surjective (L : ℝ) :
    Function.Surjective (cellMode_orthogonal L).linearIsometry := by
  let S := (cellMode_orthogonal L).linearIsometry
  let M := LinearMap.range S.toLinearMap
  have hclosed : IsClosed (M : Set (Lp (IntervalL2 L) 2 AngleHaar)) := by
    change IsClosed (Set.range S)
    exact S.isometry.isUniformInducing.isComplete_range.isClosed
  have htensor (f : Angular) (v : IntervalL2 L) : angularTensor L v f ∈ M := by
    apply hclosed.mem_of_tendsto
      ((hasSum_fourier_series_L2 f).map (angularTensor L v) (angularTensor L v).continuous)
    apply Eventually.of_forall
    intro s
    apply M.sum_mem
    intro n _
    simp only [Function.comp_apply, map_smul]
    apply M.smul_mem
    refine ⟨lp.single 2 (-n) v, ?_⟩
    change (cellMode_orthogonal L).linearIsometry (lp.single 2 (-n) v) = _
    rw [OrthogonalFamily.linearIsometry_apply_single]
    change angularTensor L v (fourierLp 2 (- -n)) = _
    rw [neg_neg]
  intro y
  change y ∈ M
  refine Lp.induction (by norm_num) (fun f => f ∈ M) ?_ ?_ hclosed y
  · intro v s hs hμ
    rw [Lp.simpleFunc.coe_indicatorConst]
    let f : Angular := indicatorConstLp 2 hs hμ.ne 1
    have heq : angularTensor L v f = indicatorConstLp 2 hs hμ.ne v := by
      apply Lp.ext
      filter_upwards [angularTensor_ae L v f,
        (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ.ne) (c := (1 : ℂ))),
        (indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμ.ne) (c := v))] with t hv hf hi
      change f t = _ at hf
      rw [hv, hf, hi]
      by_cases ht : t ∈ s <;> simp [ht]
    exact heq ▸ htensor f v
  · intro _ _ _ _ _ hf hg
    exact M.add_mem hf hg

/-- Vector-valued Fourier synthesis from the square-summable sequence of interval restrictions. -/
def seriesUnitary (L : ℝ) : ℓ²(ℤ, IntervalL2 L) ≃ₗᵢ[ℂ] Lp (IntervalL2 L) 2 AngleHaar :=
  LinearIsometryEquiv.ofSurjective (cellMode_orthogonal L).linearIsometry (cellMode_surjective L)

/-- A sequence supported on one cell has a single angular character. -/
theorem seriesUnitary_single_ae (L : ℝ) (n : ℤ) (v : IntervalL2 L) :
    seriesUnitary L (lp.single 2 n v) =ᵐ[AngleHaar] fun t => fourier (-n) t • v := by
  change (cellMode_orthogonal L).linearIsometry (lp.single 2 n v) =ᵐ[AngleHaar] _
  rw [OrthogonalFamily.linearIsometry_apply_single]
  change angularTensor L v (fourierLp 2 (-n)) =ᵐ[AngleHaar] _
  filter_upwards [angularTensor_ae L v (fourierLp 2 (-n)), coeFn_fourierLp 2 (-n)] with t hv hf
  rw [hv, hf]

/-! ## The translate sum on a compactly supported input -/

abbrev Angle := AddCircle (2 * π)

/-- Pointwise Zak series, used below on functions supported on finitely many cells. -/
def zakSum (L : ℝ) (t : Angle) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, fourier (-n) t * f (x + (n : ℝ) * L)

/-- Compact support gives a common finite set of translates for the entire closed cell. -/
theorem finite_cells {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    ∃ s : Finset ℤ, ∀ n ∉ s, ∀ x ∈ Icc 0 L, f (x + (n : ℝ) * L) = 0 := by
  obtain ⟨a, ha⟩ := IsCompact.bddBelow hf
  obtain ⟨b, hb⟩ := IsCompact.bddAbove hf
  obtain ⟨i, hi⟩ := exists_int_lt ((a-L)/L)
  obtain ⟨j, hj⟩ := exists_int_gt (b/L)
  refine ⟨Finset.Icc i j, ?_⟩
  intro n hn x hx
  by_contra h
  have hm := subset_tsupport f (Function.mem_support.mpr h)
  have hlo := ha hm
  have hhi := hb hm
  have hix : (i : ℝ) * L < a - L := (lt_div_iff₀ hL).mp hi
  have hjx : b < (j : ℝ) * L := (div_lt_iff₀ hL).mp hj
  apply hn
  apply Finset.mem_Icc.mpr
  constructor
  · have : (i : ℝ) * L ≤ (n : ℝ) * L := by linarith [hx.2]
    exact_mod_cast (le_of_mul_le_mul_right this hL)
  · have : (n : ℝ) * L ≤ (j : ℝ) * L := by linarith [hx.1]
    exact_mod_cast (le_of_mul_le_mul_right this hL)

lemma zakSum_on_cell {L : ℝ} {f : ℝ → ℂ} {s : Finset ℤ}
    (hs : ∀ n ∉ s, ∀ x ∈ Icc 0 L, f (x + (n : ℝ) * L) = 0) (t : Angle)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    zakSum L t f x = ∑ n ∈ s, fourier (-n) t * f (x + (n : ℝ) * L) := by
  exact tsum_eq_sum fun n hn => by rw [hs n hn x hx, mul_zero]

theorem zakSum_translate (L : ℝ) (t : Angle) (f : ℝ → ℂ) (x : ℝ) :
    zakSum L t f (x + L) = fourier 1 t * zakSum L t f x := by
  unfold zakSum
  rw [← tsum_mul_left]
  convert (Equiv.addRight (1 : ℤ)).tsum_eq
    (fun n : ℤ => fourier 1 t * (fourier (-n) t * f (x + (n : ℝ) * L))) using 1
  apply tsum_congr
  intro n
  change _ = fourier 1 t * (fourier (-(n + 1)) t * f (x + ((n + 1 : ℤ) : ℝ) * L))
  rw [← mul_assoc, ← fourier_add, show 1 + -(n+1) = -n by omega]
  push_cast
  ring_nf

lemma zakSum_continuousOn {L : ℝ} (hL : 0 < L) (t : Angle) {f : ℝ → ℂ}
    (hc : Continuous f) (hf : HasCompactSupport f) :
    ContinuousOn (zakSum L t f) (Icc 0 L) := by
  obtain ⟨s, hs⟩ := finite_cells hL hf
  apply ContinuousOn.congr (f := fun x : ℝ => ∑ n ∈ s, fourier (-n) t * f (x + (n : ℝ) * L))
  · exact (continuous_finsetSum s fun n _ =>
      continuous_const.mul (hc.comp (continuous_id.add continuous_const))).continuousOn
  · exact fun x hx => zakSum_on_cell hs t hx

lemma zakSum_hasDerivAt {L : ℝ} (hL : 0 < L) (t : Angle) {f g : ℝ → ℂ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hd : ∀ y, HasDerivAt f (g y) y) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (zakSum L t f) (zakSum L t g x) x := by
  obtain ⟨s, hs⟩ := finite_cells hL hf
  obtain ⟨r, hr⟩ := finite_cells hL hg
  let u := s ∪ r
  have h₁ : ∀ n ∉ u, ∀ y ∈ Icc 0 L, f (y + (n : ℝ)*L) = 0 :=
    fun n hn => hs n (fun he => hn (Finset.mem_union_left r he))
  have h₂ : ∀ n ∉ u, ∀ y ∈ Icc 0 L, g (y + (n : ℝ)*L) = 0 :=
    fun n hn => hr n (fun he => hn (Finset.mem_union_right s he))
  rw [zakSum_on_cell h₂ t (Ioo_subset_Icc_self hx)]
  apply HasDerivAt.congr_of_eventuallyEq (f := fun y : ℝ => ∑ n ∈ u, fourier (-n) t * f (y + (n : ℝ)*L))
  · exact HasDerivAt.fun_sum fun n _ => ((hd _).comp_add_const x ((n : ℝ)*L)).const_mul _
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact zakSum_on_cell h₁ t (Ioo_subset_Icc_self hy)

/-- On compactly supported C² input the value, first derivative and second derivative
are given by the three translate sums. -/
def zakState {L : ℝ} (hL : 0 < L) (t : Angle) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) : State L where
  u := zakSum L t f
  d := zakSum L t (deriv f)
  dd := zakSum L t (deriv (deriv f))
  cu := zakSum_continuousOn hL t hf.continuous hs
  cd := zakSum_continuousOn hL t (hf.continuous_deriv (by decide)) hs.deriv
  cdd := zakSum_continuousOn hL t ((hf.deriv' (n := 1)).continuous_deriv_one) hs.deriv.deriv
  hd := fun _ hx => zakSum_hasDerivAt hL t hs hs.deriv
    (fun y => (hf.differentiable (by decide) y).hasDerivAt) hx
  hdd := fun _ hx => zakSum_hasDerivAt hL t hs.deriv hs.deriv.deriv
    (fun y => ((hf.deriv' (n := 1)).differentiable (by decide) y).hasDerivAt) hx

lemma fourier_one_phase (θ : ℝ) : fourier 1 (θ : Angle) = phase θ := by
  rw [fourier_coe_apply, phase]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

theorem zakState_bloch {L : ℝ} (hL : 0 < L) (θ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    Bloch θ (zakState hL (θ : Angle) hf hs) := by
  constructor <;> simpa only [zero_add, fourier_one_phase, zakState] using
    zakSum_translate L (θ : Angle) _ 0

theorem zakState_inH2 {L : ℝ} (hL : 0 < L) (θ : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) :
    InH2Bloch hL θ (value (zakState hL (θ : Angle) hf hs)) :=
  (inH2Bloch_iff_exists_weak hL θ _).2 ⟨_, (smooth_weak_iff hL _ _).2
    ((twist_iff θ _).2 (zakState_bloch hL θ hf hs))⟩

theorem zakSum_mul_periodic {L : ℝ} {v : ℝ → ℂ} (hv : Function.Periodic v L)
    (t : Angle) (f : ℝ → ℂ) (x : ℝ) :
    zakSum L t (fun y => v y * f y) x = v x * zakSum L t f x := by
  unfold zakSum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  dsimp only
  rw [show v (x + (n : ℝ) * L) = v x by simpa [zsmul_eq_mul] using hv.zsmul n x]
  ring

/-- Fiberwise action of the differential expression on compactly supported C² functions.
Periodicity alone suffices for this pointwise identity. -/
theorem zakSum_schrodinger {L : ℝ} (hL : 0 < L) {v : ℝ → ℂ} (hv : Function.Periodic v L)
    (t : Angle) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    zakSum L t (fun y => -deriv (deriv f) y + v y * f y) x =
      H (zakState hL t hf hs) x + v x * (zakState hL t hf hs).u x := by
  change _ = -zakSum L t (deriv (deriv f)) x + v x * zakSum L t f x
  rw [← zakSum_mul_periodic hv]
  obtain ⟨s, hs₀⟩ := finite_cells hL hs
  obtain ⟨r, hr⟩ := finite_cells hL hs.deriv.deriv
  let u := s ∪ r
  have hd : ∀ n ∉ u, ∀ y ∈ Icc 0 L, deriv (deriv f) (y + (n : ℝ)*L) = 0 :=
    fun n hn => hr n (fun he => hn (Finset.mem_union_right s he))
  have hm : ∀ n ∉ u, ∀ y ∈ Icc 0 L, (fun z => v z * f z) (y + (n : ℝ)*L) = 0 := by
    intro n hn y hy
    exact mul_eq_zero_of_right _ (hs₀ n (fun he => hn (Finset.mem_union_left r he)) y hy)
  have ha : ∀ n ∉ u, ∀ y ∈ Icc 0 L,
      (fun z => -deriv (deriv f) z + v z * f z) (y + (n : ℝ)*L) = 0 := by
    intro n hn y hy
    exact (by dsimp; rw [hd n hn y hy, show v _ * f _ = 0 from hm n hn y hy]; simp)
  rw [zakSum_on_cell (f := fun z => -deriv (deriv f) z + v z * f z) ha t hx,
    zakSum_on_cell (f := deriv (deriv f)) hd t hx,
    zakSum_on_cell (f := fun z => v z * f z) hm t hx]
  simp [mul_add, Finset.sum_add_distrib]

/-- The Zak transform uses Lebesgue measure on the line and on the interval,
and normalized Haar measure on the circle. -/
def zakUnitary {L : ℝ} (hL : 0 < L) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp (IntervalL2 L) 2 AngleHaar :=
  (cellUnitary hL).trans (seriesUnitary L)

theorem cellUnitary_toLp_ae {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 volume) (n : ℤ) :
    ⇑(cellUnitary hL (hf.toLp f) n) =ᵐ[volume.restrict (Ioc 0 L)]
      fun x => f (x + (n : ℝ) * L) := by
  refine (cellUnitary_ae hL _ n).trans ?_
  exact ae_restrict_of_ae ((measurePreserving_add_right (volume : Measure ℝ)
    ((n : ℝ) * L)).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)

/-- On data supported in finitely many cells, the Hilbert-space transform has the pointwise
finite Fourier sum as a representative for almost every angle and almost every cell point. -/
theorem zakUnitary_finite_ae {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    {s : Finset ℤ} (hs : ∀ n ∉ s, ∀ x ∈ Icc 0 L, f (x + (n : ℝ) * L) = 0) :
    ∀ᵐ t ∂AngleHaar, ⇑(zakUnitary hL (hf.toLp f) t) =ᵐ[volume.restrict (Ioc 0 L)]
      zakSum L t f := by
  let a := cellUnitary hL (hf.toLp f)
  have hc (n : ℤ) : ⇑(a n) =ᵐ[volume.restrict (Ioc 0 L)] fun x => f (x + (n : ℝ) * L) :=
    cellUnitary_toLp_ae hL hf n
  have haz : ∀ n ∉ s, a n = 0 := by
    intro n hn
    apply Lp.ext
    filter_upwards [hc n, ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := L)),
      Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc 0 L))] with x hx hmem hzero
    exact hx.trans ((hs n hn x ⟨hmem.1.le, hmem.2⟩).trans hzero.symm)
  have hsum : a = ∑ n ∈ s, lp.single 2 n (a n) := by
    have hz : ∀ n ∉ s, lp.single 2 n (a n) = (0 : ℓ²(ℤ, IntervalL2 L)) := by
      intro n hn
      simp [haz n hn]
    exact (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) a).unique
      (hasSum_sum_of_ne_finset_zero hz)
  change ∀ᵐ t ∂AngleHaar, ⇑(seriesUnitary L a t) =ᵐ[_] _
  have hang : ⇑(seriesUnitary L a) =ᵐ[AngleHaar] fun t => ∑ n ∈ s, fourier (-n) t • a n := by
    calc
      ⇑(seriesUnitary L a) =ᵐ[AngleHaar] ⇑(∑ n ∈ s, seriesUnitary L (lp.single 2 n (a n))) := by
        rw [← map_sum, ← hsum]
      _ =ᵐ[AngleHaar] _ := (Lp.coeFn_finsetSum _ _).trans
        (eventuallyEq_sum fun n _ => seriesUnitary_single_ae L n (a n))
      _ =ᵐ[AngleHaar] _ := Eventually.of_forall fun t => Finset.sum_apply _ _ _
  filter_upwards [hang] with t ht
  rw [ht]
  have hterm (n : ℤ) : ⇑(fourier (-n) t • a n) =ᵐ[volume.restrict (Ioc 0 L)]
      fun x => fourier (-n) t * f (x + (n : ℝ)*L) := by
    filter_upwards [Lp.coeFn_smul (fourier (-n) t) (a n), hc n] with x h₁ h₂
    simpa only [Pi.smul_apply, smul_eq_mul, h₂] using h₁
  refine ((Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun n _ => hterm n)).trans ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := L))] with x hx
  simpa only [Finset.sum_apply] using (zakSum_on_cell hs t ⟨hx.1.le, hx.2⟩).symm

/-! ## The potential and the differential expression -/

/-- Bounded multiplication by an essentially bounded measurable potential. -/
def mulPotential {μ : Measure ℝ} {V : ℝ → ℂ} (hV : MemLp V ∞ μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 (hV.toLp V)

theorem mulPotential_ae {μ : Measure ℝ} {V : ℝ → ℂ} (hV : MemLp V ∞ μ) (f : Lp ℂ 2 μ) :
    mulPotential hV f =ᵐ[μ] fun x => V x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hV.toLp V) f,
    hV.coeFn_toLp] with x hx hVx
  change mulPotential hV f x = (hV.toLp V) x * f x at hx
  rw [hx, hVx]

/-- Fourier synthesis commutes with the application of one bounded operator to each cell. -/
theorem seriesUnitary_comp_fiber {L : ℝ} (A : IntervalL2 L →L[ℂ] IntervalL2 L)
    {a b : ℓ²(ℤ, IntervalL2 L)} (hab : ∀ n, b n = A (a n)) :
    seriesUnitary L b = A.compLpL 2 AddCircle.haarAddCircle (seriesUnitary L a) := by
  let S := (seriesUnitary L).toLinearIsometry.toContinuousLinearMap
  let M := A.compLpL 2 (@AddCircle.haarAddCircle (2 * π) twoPiPositive)
  have heq (n : ℤ) : S (lp.single 2 n (b n)) = M (S (lp.single 2 n (a n))) := by
    apply Lp.ext
    filter_upwards [seriesUnitary_single_ae L n (b n), A.coeFn_compLpL (S (lp.single 2 n (a n))),
      seriesUnitary_single_ae L n (a n)] with t hb hM ha
    change seriesUnitary L (lp.single 2 n (b n)) t = A.compLpL 2 _ (S (lp.single 2 n (a n))) t
    rw [hb, hM]
    change _ = A (seriesUnitary L (lp.single 2 n (a n)) t)
    rw [ha, map_smul, hab]
  have hb := (lp.hasSum_single (by norm_num) b).map S S.continuous
  have ha := (lp.hasSum_single (by norm_num) a).map (M.comp S) (M.comp S).continuous
  exact (hb.congr_fun fun n => (heq n).symm).unique ha

/-- Translation of an essentially bounded periodic multiplier to one fundamental interval
and Fourier synthesis give the same multiplier in almost every angular fibre. -/
theorem series_mulPotential {L : ℝ}
    (C : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] ℓ²(ℤ, IntervalL2 L))
    (hC : ∀ (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℤ),
      (C f n : IntervalL2 L) =ᵐ[volume.restrict (Ioc 0 L)] fun x => f (x + (n : ℝ) * L))
    {V : ℝ → ℂ} (hV : MemLp V ∞ volume) (hperiod : Function.Periodic V L)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    seriesUnitary L (C (mulPotential hV f)) =
      (mulPotential (hV.restrict (s := Ioc 0 L))).compLpL 2 AddCircle.haarAddCircle
        (seriesUnitary L (C f)) := by
  apply seriesUnitary_comp_fiber
  intro n
  apply Lp.ext
  have ht := (measurePreserving_add_right (volume : Measure ℝ) ((n : ℝ) * L)).quasiMeasurePreserving.ae_eq_comp
    (mulPotential_ae hV f)
  filter_upwards [hC (mulPotential hV f) n, hC f n,
    mulPotential_ae (hV.restrict (s := Ioc 0 L)) (C f n),
    (ae_restrict_of_ae ht : _ =ᵐ[volume.restrict (Ioc 0 L)] _)] with x hy hf hv hxt
  change mulPotential hV f (x + (n : ℝ) * L) = V (x + (n : ℝ) * L) * f (x + (n : ℝ) * L) at hxt
  rw [hy, hxt, hperiod.int_mul n x, hv, hf]

/-- An essentially bounded periodic multiplier acts on every angular fiber by multiplication
by its restriction to the interval. The equality holds on all of whole-line L². -/
theorem zakUnitary_mulPotential {L : ℝ} (hL : 0 < L) {v : ℝ → ℂ}
    (hv : MemLp v ∞ volume) (hp : Function.Periodic v L) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    zakUnitary hL (mulPotential hv f) =
      (mulPotential (hv.restrict (s := Ioc 0 L))).compLpL 2 AngleHaar (zakUnitary hL f) :=
  series_mulPotential (cellUnitary hL) (cellUnitary_ae hL) hv hp f

/-- The periodic Schrödinger differential expression on the whole line. -/
def schrodingerExpr (v f : ℝ → ℂ) (x : ℝ) : ℂ := -deriv (deriv f) x + v x * f x

lemma schrodingerExpr_memLp {f v : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hv : MemLp v ∞ volume) : MemLp (schrodingerExpr v f) 2 volume := by
  have hd : MemLp (deriv (deriv f)) 2 volume :=
    (hf.deriv' (n := 1)).continuous_deriv_one.memLp_of_hasCompactSupport hs.deriv.deriv
  have hm : MemLp (v * f) 2 volume := hv.mul (hf.continuous.memLp_of_hasCompactSupport hs
    (p := 2))
  exact hd.neg.add hm

open scoped ContDiff in
/-- Smooth compactly supported functions form a dense subspace of whole-line L². -/
theorem dense_schrodinger_smooth_inputs :
    Dense {f : Lp ℂ 2 (volume : Measure ℝ) | ∃ g : ℝ → ℂ,
      f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
  Lp.dense_hasCompactSupport_contDiff (p := 2) ENNReal.ofNat_ne_top

/-- The whole-line Schrödinger expression intertwines with its Bloch fibers on compactly
supported C² input. For almost every angle the transformed state belongs to the H² domain
for every real representative of that angle. -/
theorem zakUnitary_schrodinger_on_core {L : ℝ} (hL : 0 < L) {f v : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f) (hp : Function.Periodic v L)
    (hv : MemLp v ∞ volume) :
    let F := (hf.continuous.memLp_of_hasCompactSupport hs (p := 2) (μ := volume)).toLp f
    let G := (schrodingerExpr_memLp hf hs hv).toLp (schrodingerExpr v f)
    ∀ᵐ t ∂AddCircle.haarAddCircle, zakUnitary hL F t = value (zakState hL t hf hs) ∧
      (∀ θ : ℝ, (θ : Angle) = t → InH2Bloch hL θ (zakUnitary hL F t)) ∧
      (⇑(zakUnitary hL G t) =ᵐ[volume.restrict (Ioc 0 L)]
        fun x => H (zakState hL t hf hs) x + v x * (zakState hL t hf hs).u x) := by
  let hmem : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hs
  have hcompact : HasCompactSupport (schrodingerExpr v f) :=
    hs.deriv.deriv.neg.add (HasCompactSupport.mul_left hs)
  obtain ⟨s, hs₀⟩ := finite_cells hL hs
  obtain ⟨r, hr⟩ := finite_cells hL hcompact
  filter_upwards [zakUnitary_finite_ae hL hmem hs₀,
    zakUnitary_finite_ae hL (schrodingerExpr_memLp hf hs hv) hr] with t ht htH
  have he : zakUnitary hL (hmem.toLp f) t = value (zakState hL t hf hs) :=
    Lp.ext (ht.trans (value_ae (zakState hL t hf hs)).symm)
  refine ⟨he, ?_, htH.trans ?_⟩
  · intro θ hθ
    rw [he, ← hθ]
    exact zakState_inH2 hL θ hf hs
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := L))] with x hx
    exact zakSum_schrodinger hL hp t hf hs (Ioc_subset_Icc_self hx)

/-- The graph of the bounded potential perturbation of the interval Laplacian
with boundary phase θ. Subtracting the potential from the second coordinate
recovers the weak graph for the kinetic operator. -/
def fiberGraph {L : ℝ} (θ : ℝ) {v : ℝ → ℂ}
    (hv : MemLp v ∞ (volume.restrict (Ioc 0 L))) (f g : IntervalL2 L) : Prop :=
  weak (twist θ) (f, g - mulPotential hv f)

theorem fiberGraph_domain {L : ℝ} (hL : 0 < L) (θ : ℝ) {v : ℝ → ℂ}
    (hv : MemLp v ∞ (volume.restrict (Ioc 0 L))) (f : IntervalL2 L) :
    (∃ g, fiberGraph θ hv f g) ↔ InH2Bloch hL θ f := by
  rw [inH2Bloch_iff_exists_weak]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, hg⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + mulPotential hv f, by simpa [fiberGraph] using hk⟩

theorem fiberGraph_single_valued {L : ℝ} (hL : 0 < L) {θ : ℝ} {v : ℝ → ℂ}
    {hv : MemLp v ∞ (volume.restrict (Ioc 0 L))} {f g₁ g₂ : IntervalL2 L}
    (h₁ : fiberGraph θ hv f g₁) (h₂ : fiberGraph θ hv f g₂) : g₁ = g₂ :=
  sub_left_inj.mp (weak_single_valued hL (twist θ) f _ _ h₁ h₂)

/-- For compactly supported C² input the transformed pair belongs almost everywhere
to the graph with domain `InH2Bloch`, for every real lift of the angle. -/
theorem zakUnitary_fiberGraph {L : ℝ} (hL : 0 < L) {f v : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport f)
    (hp : Function.Periodic v L) (hv : MemLp v ∞ volume) :
    let F := (hf.continuous.memLp_of_hasCompactSupport hs (p := 2) (μ := volume)).toLp f
    let G := (schrodingerExpr_memLp hf hs hv).toLp (schrodingerExpr v f)
    ∀ᵐ t ∂AngleHaar, ∀ θ : ℝ, (θ : Angle) = t →
      fiberGraph θ (hv.restrict (s := Ioc 0 L)) (zakUnitary hL F t) (zakUnitary hL G t) := by
  intro F G
  filter_upwards [zakUnitary_schrodinger_on_core hL hf hs hp hv] with t ht
  intro θ hθ
  subst t
  let u := zakState hL (θ : Angle) hf hs
  have he : zakUnitary hL G (θ : Angle) - mulPotential (hv.restrict (s := Ioc 0 L)) (value u) =
      imageH u := by
    apply Lp.ext
    filter_upwards [ht.2.2, value_ae u, imageH_ae u,
      mulPotential_ae (hv.restrict (s := Ioc 0 L)) (value u),
      Lp.coeFn_sub (zakUnitary hL G (θ : Angle)) (mulPotential (hv.restrict (s := Ioc 0 L)) (value u))]
      with x hg hu hi hm hsub
    change zakUnitary hL G (θ : Angle) x = H u x + v x * u.u x at hg
    simp only [Pi.sub_apply] at hsub
    rw [hsub, hg, hm, hu, hi, add_sub_cancel_right]
  change weak (twist θ) (_, _ - _)
  rw [ht.1, he]
  exact (smooth_weak_iff hL _ u).2 ((twist_iff θ u).2 (zakState_bloch hL θ hf hs))

/-! ## A graph core at each angle -/

section ModeApproximation

variable {L : ℝ} (hL : 0 < L) (θ : ℝ) {v : ℝ → ℂ}
  (hv : MemLp v ∞ (volume.restrict (Ioc 0 L)))

/-- The state and Hamiltonian image of one normalized Bloch mode. -/
def fiberModePair (n : ℤ) : Pair L :=
  let u := eigenstate L θ n
  (value u, imageH u + mulPotential hv (value u))

theorem fiberModePair_eq (n : ℤ) :
    fiberModePair θ hv n =
      (intervalBasis hL θ n,
        (energy L θ n : ℂ) • intervalBasis hL θ n + mulPotential hv (intervalBasis hL θ n)) := by
  let u := eigenstate L θ n
  have he : value u = intervalBasis hL θ n :=
    Lp.ext ((value_ae u).trans (basis_ae hL θ n).symm)
  have hk : imageH u = (energy L θ n : ℂ) • intervalBasis hL θ n := by
    apply Lp.ext
    filter_upwards [imageH_ae u, Lp.coeFn_smul (energy L θ n : ℂ) (intervalBasis hL θ n),
      basis_ae hL θ n] with x hx hy hz
    rw [hx, hy, Pi.smul_apply, hz, smul_eq_mul, energy, Complex.ofReal_pow]
    exact (bloch_eigenstate hL θ n).2 x
  change (value u, imageH u + mulPotential hv (value u)) = _
  rw [he, hk]

theorem fiberGraph_coeff_iff (p : Pair L) :
    fiberGraph θ hv p.1 p.2 ↔ ∀ n : ℤ,
      ⟪intervalBasis hL θ n, p.2 - mulPotential hv p.1⟫_ℂ =
        (energy L θ n : ℂ) * ⟪intervalBasis hL θ n, p.1⟫_ℂ :=
  weak_twist_iff hL θ (p.1, p.2 - mulPotential hv p.1)

/-- The fiber graph is a complex linear subspace of the product Hilbert space. -/
def fiberGraphSubmodule : Submodule ℂ (Pair L) where
  carrier := {p | fiberGraph θ hv p.1 p.2}
  zero_mem' := by
    apply (fiberGraph_coeff_iff hL θ hv 0).mpr
    simp
  add_mem' := by
    intro x y hx hy
    apply (fiberGraph_coeff_iff hL θ hv _).mpr
    intro n
    have hx' := (fiberGraph_coeff_iff hL θ hv x).mp hx n
    have hy' := (fiberGraph_coeff_iff hL θ hv y).mp hy n
    simp only [inner_sub_right] at hx' hy'
    simp only [Prod.fst_add, Prod.snd_add, map_add, inner_sub_right, inner_add_right]
    linear_combination hx' + hy'
  smul_mem' := by
    intro c x hx
    apply (fiberGraph_coeff_iff hL θ hv _).mpr
    intro n
    have hx' := (fiberGraph_coeff_iff hL θ hv x).mp hx n
    simp only [inner_sub_right] at hx'
    simp only [Prod.smul_snd, Prod.smul_fst, map_smul, inner_sub_right, inner_smul_right]
    linear_combination c * hx'

theorem fiberModePair_mem (n : ℤ) : fiberModePair θ hv n ∈ fiberGraphSubmodule hL θ hv := by
  change weak (twist θ) (value _, imageH _ + _ - _)
  simp only [fiberModePair, add_sub_cancel_right]
  exact (smooth_weak_iff hL _ _).mpr (bloch_eigenstate hL θ n).1

/-- Finite linear combinations of smooth modes and their images belong to the graph. -/
theorem fiberModePair_sum_mem (s : Finset ℤ) (c : ℤ → ℂ) :
    ∑ n ∈ s, c n • fiberModePair θ hv n ∈ fiberGraphSubmodule hL θ hv :=
  (fiberGraphSubmodule hL θ hv).sum_mem fun n _ =>
    (fiberGraphSubmodule hL θ hv).smul_mem _ (fiberModePair_mem hL θ hv n)

include hL in
/-- At fixed angle the perturbed operator has closed graph. -/
theorem fiberGraph_isClosed :
    IsClosed {p : Pair L | fiberGraph θ hv p.1 p.2} := by
  simp_rw [fiberGraph_coeff_iff hL θ hv, Set.ofPred_forall]
  apply isClosed_iInter
  intro n
  apply isClosed_eq
  · exact continuous_const.inner (continuous_snd.sub ((mulPotential hv).continuous.comp continuous_fst))
  · exact continuous_const.mul (continuous_const.inner continuous_fst)

/-- Simultaneous convergence of the Bloch expansion and its Hamiltonian image. -/
theorem fiberModePair_hasSum {f g : IntervalL2 L} (hg : fiberGraph θ hv f g) :
    HasSum (fun n : ℤ => ⟪intervalBasis hL θ n, f⟫_ℂ • fiberModePair θ hv n) (f, g) := by
  let b := intervalBasis hL θ
  let V := mulPotential hv
  have hf := b.hasSum_repr f
  have hk := b.hasSum_repr (g - V f)
  have h := hf.prodMk (hk.add (hf.mapL V))
  rw [sub_add_cancel] at h
  apply h.congr_fun
  intro n
  have he := (fiberGraph_coeff_iff hL θ hv (f, g)).mp hg n
  change ⟪b n, g - V f⟫_ℂ = (energy L θ n : ℂ) * ⟪b n, f⟫_ℂ at he
  rw [fiberModePair_eq hL θ hv n]
  change (⟪b n, f⟫_ℂ • b n, ⟪b n, f⟫_ℂ • ((energy L θ n : ℂ) • b n + V (b n))) =
    (b.repr f n • b n, b.repr (g - V f) n • b n + V (b.repr f n • b n))
  simp only [b.repr_apply_apply, he, smul_add, smul_smul, map_smul, mul_comm]

include hL in
/-- The fiber graph is the closure in the product norm of the span of smooth Bloch
modes paired with their Hamiltonian images. -/
theorem fiberGraph_eq_closure_modeSpan :
    {p : Pair L | fiberGraph θ hv p.1 p.2} =
      closure ((Submodule.span ℂ (Set.range (fiberModePair θ hv)) : Submodule ℂ (Pair L)) :
        Set (Pair L)) := by
  apply Set.Subset.antisymm
  · intro p hp
    apply mem_closure_of_tendsto (fiberModePair_hasSum hL θ hv hp)
    apply Eventually.of_forall
    intro s
    apply Submodule.sum_mem
    intro n _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
  · apply closure_minimal _ (fiberGraph_isClosed hL θ hv)
    change Submodule.span ℂ _ ≤ fiberGraphSubmodule hL θ hv
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (fiberModePair_mem hL θ hv))

end ModeApproximation

/-! ## Boundary traces for a general unitary -/

section BoundaryTraces

variable {L : ℝ}

/-- A representative on the closed interval, with its continuous first derivative. -/
structure IntervalC1Rep (f : IntervalL2 L) (v d : ℝ → ℂ) : Prop where
  ae_eq : f =ᵐ[volume.restrict (Ioc 0 L)] v
  value_cont : ContinuousOn v (Icc 0 L)
  deriv_cont : ContinuousOn d (Icc 0 L)
  hasDeriv : ∀ x ∈ Ioo 0 L, HasDerivAt v (d x) x

/-- On the boundary the derivative is taken from inside the interval. -/
theorem IntervalC1Rep.hasDerivWithin {f : IntervalL2 L} {v d : ℝ → ℂ}
    (h : IntervalC1Rep f v d) (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt v (d x) (Icc 0 L) x := by
  have ht : Tendsto (deriv v) (𝓝[Ioo 0 L] x) (𝓝 (d x)) :=
    ((h.deriv_cont x hx).mono Ioo_subset_Icc_self).congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun y hy => (h.hasDeriv y hy).deriv.symm)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← closure_Ioo hL.ne]
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (h.hasDeriv y hy).differentiableAt.differentiableWithinAt)
    (convex_Ioo 0 L) isOpen_Ioo
  · rw [closure_Ioo hL.ne]
    exact fun y hy => (h.value_cont y hy).mono Ioo_subset_Icc_self
  · simp only [← toSpanSingleton_deriv]
    exact ((StrongDual.smulRightL ℝ ℝ ℂ 1).continuous.tendsto (d x)).comp ht

theorem IntervalC1Rep.unique {f : IntervalL2 L} {v d w e : ℝ → ℂ}
    (h : IntervalC1Rep f v d) (k : IntervalC1Rep f w e) (hL : 0 < L) :
    EqOn v w (Icc 0 L) ∧ EqOn d e (Icc 0 L) := by
  have hae := h.ae_eq.symm.trans k.ae_eq
  rw [restrict_Ioc_eq_restrict_Icc] at hae
  have hv := Measure.eqOn_Icc_of_ae_eq volume hL.ne hae h.value_cont k.value_cont
  refine ⟨hv, ?_⟩
  have he : EqOn d e (Ioo 0 L) := fun x hx =>
    (h.hasDeriv x hx).unique <| (k.hasDeriv x hx).congr_of_eventuallyEq
      ((hv.mono Ioo_subset_Icc_self).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx))
  exact he.of_subset_closure h.deriv_cont k.deriv_cont Ioo_subset_Icc_self
    (by rw [closure_Ioo hL.ne])

theorem smoothC1Rep (u : State L) : IntervalC1Rep (value u) u.u u.d :=
  ⟨value_ae u, u.cu, u.cd, u.hd⟩

theorem IntervalC1Rep.add {f g : IntervalL2 L} {v d w e : ℝ → ℂ}
    (h : IntervalC1Rep f v d) (k : IntervalC1Rep g w e) :
    IntervalC1Rep (f + g) (v + w) (d + e) :=
  ⟨(Lp.coeFn_add f g).trans (h.ae_eq.add k.ae_eq), h.value_cont.add k.value_cont,
    h.deriv_cont.add k.deriv_cont, fun x hx => (h.hasDeriv x hx).add (k.hasDeriv x hx)⟩

abbrev repCoeff (hL : 0 < L) (θ : ℝ) (f : IntervalL2 L) (n : ℤ) : ℂ :=
  ⟪intervalBasis hL θ n, f⟫_ℂ

abbrev repValue (hL : 0 < L) (θ : ℝ) (f : IntervalL2 L) :=
  h2Rep L θ (repCoeff hL θ f)

abbrev repSlope (hL : 0 < L) (θ : ℝ) (f : IntervalL2 L) :=
  h2RepDeriv L θ (repCoeff hL θ f)

theorem spectralC1Rep {hL : 0 < L} {θ : ℝ} {f : IntervalL2 L}
    (h : InH2Bloch hL θ f) : IntervalC1Rep f (repValue hL θ f) (repSlope hL θ f) :=
  ⟨h2Rep_ae_eq hL h, (h2Rep_continuous hL h).continuousOn,
    (h2RepDeriv_continuous hL h).continuousOn, fun x _ => h2Rep_hasDerivAt hL h x⟩

/-- Both the value and the first derivative vanish at either endpoint. -/
def ZeroEndData (L : ℝ) (v d : ℝ → ℂ) : Prop :=
  v 0 = 0 ∧ d 0 = 0 ∧ v L = 0 ∧ d L = 0

/-- The periodic and antiperiodic representatives of a residual agree throughout
the closed cell. Their endpoint relations therefore force all four traces to vanish. -/
theorem residual_zero_end_data (hL : 0 < L) {p : Pair L} (hp : residual p) :
    InH2Bloch hL 0 p.1 ∧ ∃ v d, IntervalC1Rep p.1 v d ∧ ZeroEndData L v d := by
  have hh (θ : ℝ) : InH2Bloch hL θ p.1 :=
    (inH2Bloch_iff_exists_weak hL θ p.1).mpr ⟨p.2, fun u _ => hp u⟩
  have hrep := spectralC1Rep (hh 0)
  have he := hrep.unique (spectralC1Rep (hh π)) hL
  have h0 := h2Rep_bloch_traces hL (hh 0)
  have hπ := h2Rep_bloch_traces hL (hh π)
  have ends {v w : ℝ → ℂ} (e : EqOn v w (Icc 0 L))
      (hv : v L = phase 0 * v 0) (hw : w L = phase π * w 0) : v 0 = 0 ∧ v L = 0 := by
    rw [← e (right_mem_Icc.mpr hL.le), ← e (left_mem_Icc.mpr hL.le)] at hw
    simp [phase, Complex.exp_pi_mul_I] at hv hw
    have hz : v 0 = 0 := by linear_combination (hw - hv) / 2
    exact ⟨hz, hv.trans hz⟩
  have hv := ends he.1 h0.1 hπ.1
  have hd := ends he.2 h0.2 hπ.2
  exact ⟨hh 0, _, _, hrep, hv.1, hd.1, hv.2, hd.2⟩


/-- The interval Sobolev space described by smooth lifts of periodic Fourier H²
functions. The definition makes no reference to a boundary unitary. -/
def IntervalH2 (hL : 0 < L) (f : IntervalL2 L) : Prop :=
  ∃ u : State L, InH2Bloch hL 0 (f - value u)

/-- A residual can be added to a smooth graph element without changing which
unitary boundary conditions it satisfies. -/
theorem weak_add_residual_iff (hL : 0 < L) {r : Pair L} (hr : residual r)
    (u : State L) (U : Unitary2) :
    weak U (smooth u + r) ↔ trace u ∈ graph U := by
  rw [← smooth_weak_iff hL U u]
  have hb (v : State L) : bracket (smooth v) (smooth u + r) =
      bracket (smooth v) (smooth u) := by
    have h := bracket_sub (smooth v) (smooth u + r) r
    rw [add_sub_cancel_right, hr, sub_zero] at h
    exact h.symm
  exact ⟨fun h v hv => (hb v).symm.trans (h v hv), fun h v hv => (hb v).trans (h v hv)⟩

theorem intervalH2_iff_lift_residual (hL : 0 < L) (f : IntervalL2 L) :
    IntervalH2 hL f ↔ ∃ (u : State L) (r : Pair L), residual r ∧ f = value u + r.1 := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨g, hg⟩ := (inH2Bloch_iff_exists_weak hL 0 _).mp hu
    obtain ⟨v, _, hr⟩ := weak_decomposition hL (twist 0) hg
    refine ⟨subtract u (-1) v, _, hr, ?_⟩
    have he := congrArg Prod.fst (smooth_subtract u (-1) v)
    change value (subtract u (-1) v) = value u - (-1 : ℂ) • value v at he
    change f = value (subtract u (-1) v) + (f - value u - value v)
    rw [he, neg_one_smul]
    abel
  · rintro ⟨u, r, hr, rfl⟩
    exact ⟨u, by simpa using (residual_zero_end_data hL hr).1⟩

theorem rep_add_residual (hL : 0 < L) (u : State L) {r : Pair L} (hr : residual r) :
    ∃ v d, IntervalC1Rep (value u + r.1) v d ∧
      v 0 = u.u 0 ∧ d 0 = u.d 0 ∧ v L = u.u L ∧ d L = u.d L := by
  obtain ⟨_, v, d, hrep, hv0, hd0, hvL, hdL⟩ := residual_zero_end_data hL hr
  refine ⟨u.u + v, u.d + d, (smoothC1Rep u).add hrep, ?_⟩
  simp only [Pi.add_apply, hv0, hd0, hvL, hdL, add_zero, and_self]

/-- Every weak graph vector has a C¹ representative whose actual endpoint
values and derivatives satisfy the unitary relation. -/
theorem weak_has_intervalH2_rep (hL : 0 < L) {U : Unitary2} {p : Pair L} (hp : weak U p) :
    IntervalH2 hL p.1 ∧ ∃ v d, IntervalC1Rep p.1 v d ∧
      coords (v 0) (d 0) (v L) (d L) ∈ graph U := by
  obtain ⟨u, hu, hr⟩ := weak_decomposition hL U hp
  refine ⟨⟨u, (residual_zero_end_data hL hr).1⟩, ?_⟩
  obtain ⟨v, d, hrep, hv0, hd0, hvL, hdL⟩ := rep_add_residual hL u hr
  change IntervalC1Rep (value u + (p.1 - value u)) v d at hrep
  refine ⟨v, d, by simpa using hrep, ?_⟩
  rwa [hv0, hd0, hvL, hdL]

/-- For any C¹ representative the weak domain consists exactly of the
interval H² vectors obeying the endpoint relation of the chosen unitary. -/
theorem weakDomain_iff_intervalH2_trace (hL : 0 < L) (U : Unitary2) {f : IntervalL2 L}
    {v d : ℝ → ℂ} (hrep : IntervalC1Rep f v d) :
    (∃ g : IntervalL2 L, weak U (f, g)) ↔
      IntervalH2 hL f ∧ coords (v 0) (d 0) (v L) (d L) ∈ graph U := by
  have hleft := left_mem_Icc.mpr hL.le
  have hright := right_mem_Icc.mpr hL.le
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨hf, w, e, hw, ht⟩ := weak_has_intervalH2_rep hL hg
    have he := hrep.unique hw hL
    exact ⟨hf, by rwa [he.1 hleft, he.2 hleft, he.1 hright, he.2 hright]⟩
  · rintro ⟨hf, ht⟩
    obtain ⟨u, r, hr, rfl⟩ := (intervalH2_iff_lift_residual hL f).mp hf
    obtain ⟨w, e, hw, hw0, he0, hwL, heL⟩ := rep_add_residual hL u hr
    have he := hrep.unique hw hL
    rw [he.1 hleft, he.2 hleft, he.1 hright, he.2 hright, hw0, he0, hwL, heL] at ht
    exact ⟨imageH u + r.2, (weak_add_residual_iff hL hr u U).mpr ht⟩

/-- The residual graph consists exactly of the periodic spectral pairs whose
C¹ representative has zero value and zero first derivative at both ends. -/
theorem residual_iff_periodic_zero_end_data (hL : 0 < L) (p : Pair L) :
    residual p ↔ solution hL 0 p.1 p.2 ∧
      ∃ v d, IntervalC1Rep p.1 v d ∧ ZeroEndData L v d := by
  refine ⟨fun hp => ⟨residual_diagonal hL _ hp, (residual_zero_end_data hL hp).2⟩, ?_⟩
  rintro ⟨hs, v, d, hrep, hv0, hd0, hvL, hdL⟩
  obtain ⟨u, _, hr⟩ := weak_decomposition hL (twist 0) ((weak_twist_iff hL 0 p).mpr hs)
  obtain ⟨w, e, hw, hw0, he0, hwL, heL⟩ := rep_add_residual hL u hr
  change IntervalC1Rep (value u + (p.1 - value u)) w e at hw
  have he := hrep.unique (by simpa using hw : IntervalC1Rep p.1 w e) hL
  have hl := left_mem_Icc.mpr hL.le
  have hR := right_mem_Icc.mpr hL.le
  have hu : trace u = 0 := by
    rw [trace, ← hw0, ← he0, ← hwL, ← heL, ← he.1 hl, ← he.2 hl, ← he.1 hR, ← he.2 hR,
      hv0, hd0, hvL, hdL]
    simp [coords]
  intro z
  have h := smooth_green hL z u
  rw [hu] at h
  simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_right, sub_zero] at h
  have hz : bracket (smooth z) (smooth u) = 0 := (mul_eq_zero.mp h).resolve_left (by simp)
  have := hr z
  rwa [bracket_sub, hz, sub_zero] at this

/-- Characterization at the level of graph pairs, including the weak image.
Subtracting the smooth lift leaves the zero-trace periodic H² graph pair. -/
theorem weak_iff_periodic_zero_remainder (hL : 0 < L) (U : Unitary2) (p : Pair L) :
    weak U p ↔ ∃ u : State L, trace u ∈ graph U ∧
      solution hL 0 (p.1 - value u) (p.2 - imageH u) ∧
      ∃ v d, IntervalC1Rep (p.1 - value u) v d ∧ ZeroEndData L v d := by
  constructor
  · intro hp
    obtain ⟨u, hu, hr⟩ := weak_decomposition hL U hp
    exact ⟨u, hu, (residual_iff_periodic_zero_end_data hL (p - smooth u)).mp hr⟩
  · rintro ⟨u, hu, hr⟩
    have hz : residual (p - smooth u) := (residual_iff_periodic_zero_end_data hL (p - smooth u)).mpr hr
    simpa using (weak_add_residual_iff hL hz u U).mpr hu

theorem realize_end_data (hL : 0 < L) (a b c d : ℂ) :
    ∃ u : State L, u.u 0 = a ∧ u.d 0 = b ∧ u.u L = c ∧ u.d L = d := by
  let s := c - a - b * L
  let t := d - b
  refine ⟨cubic L a b ((3 * s - t * L) / (L : ℂ)^2) ((t * L - 2 * s) / (L : ℂ)^3), ?_⟩
  have hn := Complex.ofReal_ne_zero.mpr hL.ne'
  simp [cubic, s, t]
  constructor <;> field_simp <;> ring

/-- Reflection of the left endpoint coordinate imposes a Dirichlet condition
on the left and a Neumann condition on the right. -/
def mixedUnitary : Unitary2 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 =>
    if i = 0 then LinearIsometryEquiv.neg ℂ else LinearIsometryEquiv.refl ℂ ℂ

theorem mixed_trace_iff (a b c d : ℂ) :
    coords a b c d ∈ graph mixedUnitary ↔ a = 0 ∧ d = 0 := by
  rw [mem_graph]
  constructor
  · intro h
    have hl := congrArg (fun x : V => x 0) h
    have hr := congrArg (fun x : V => x 1) h
    simp [mixedUnitary, coords, LinearIsometryEquiv.piLpCongrRight_apply] at hl hr
    constructor
    · linear_combination hl / 2
    · apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination -hr / 2
  · rintro ⟨rfl, rfl⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [mixedUnitary, coords, LinearIsometryEquiv.piLpCongrRight_apply]

/-- The four endpoint examples for arbitrary interval H² vectors. -/
theorem weakDomain_classical_endpoints (hL : 0 < L) {f : IntervalL2 L} {v d : ℝ → ℂ}
    (hf : IntervalH2 hL f) (hrep : IntervalC1Rep f v d) :
    ((∃ g, weak (separated (-1) (by simp)) (f, g)) ↔ v 0 = 0 ∧ v L = 0) ∧
    ((∃ g, weak (separated 1 (by simp)) (f, g)) ↔ d 0 = 0 ∧ d L = 0) ∧
    ((∃ g, weak (separated Complex.I (by simp)) (f, g)) ↔ d 0 = v 0 ∧ d L = -v L) ∧
    ((∃ g, weak mixedUnitary (f, g)) ↔ v 0 = 0 ∧ d L = 0) := by
  obtain ⟨u, hu0, hd0, huL, hdL⟩ := realize_end_data hL (v 0) (d 0) (v L) (d L)
  have he : coords (v 0) (d 0) (v L) (d L) = trace u := by
    simp [trace, hu0, hd0, huL, hdL]
  simp only [weakDomain_iff_intervalH2_trace hL _ hrep, hf, true_and, mixed_trace_iff]
  rw [he, (dirichlet_neumann u).1, (dirichlet_neumann u).2, robin u, hu0, hd0, huL, hdL]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, trivial⟩

/-- The negative second derivative in the open interval, tested against smooth
states whose value and first derivative vanish at both ends. -/
def WeakNegativeSecondDerivative (p : Pair L) : Prop :=
  ∀ u : State L, trace u = 0 → bracket (smooth u) p = 0

/-- Subtracting a smooth lift removes the four unconstrained boundary terms
of the weak negative second derivative. -/
theorem weakNegativeSecondDerivative_iff_residual (hL : 0 < L) (p : Pair L) :
    WeakNegativeSecondDerivative p ↔ ∃ u : State L, residual (p - smooth u) := by
  classical
  have greenZero (v u : State L) (hv : trace v = 0) : bracket (smooth v) (smooth u) = 0 := by
    have h := smooth_green hL v u
    rw [hv] at h
    simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_left, sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by simp)
  constructor
  · intro hp
    choose a ha using fun i : Fin 2 => trace_onto hL (EuclideanSpace.single i (1 : ℂ), 0)
    choose b hb using fun i : Fin 2 => trace_onto hL (0, EuclideanSpace.single i (1 : ℂ))
    let x : V := WithLp.toLp 2 fun i => -(2 * Complex.I) * bracket (smooth (a i)) p
    let y : V := WithLp.toLp 2 fun i => (2 * Complex.I) * bracket (smooth (b i)) p
    obtain ⟨u, hu⟩ := trace_onto hL (x, y)
    have hcancel : -(2 * Complex.I) ≠ 0 := by simp
    have hA (i : Fin 2) : bracket (smooth (a i)) (p - smooth u) = 0 := by
      rw [bracket_sub, sub_eq_zero]
      apply mul_left_cancel₀ hcancel
      rw [smooth_green hL, ha, hu]
      simp [x, EuclideanSpace.inner_single_left]
    have hB (i : Fin 2) : bracket (smooth (b i)) (p - smooth u) = 0 := by
      rw [bracket_sub, sub_eq_zero]
      apply mul_left_cancel₀ hcancel
      rw [smooth_green hL, hb, hu]
      simp [y, EuclideanSpace.inner_single_left]
    refine ⟨u, fun z => ?_⟩
    let w := subtract (subtract (subtract (subtract z ((trace z).1 0) (a 0))
      ((trace z).1 1) (a 1)) ((trace z).2 0) (b 0)) ((trace z).2 1) (b 1)
    have hw : trace w = 0 := by
      simp only [w, trace_subtract, ha, hb]
      apply Prod.ext <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
        simp
    have hw0 : bracket (smooth w) (p - smooth u) = 0 := by
      rw [bracket_sub, hp w hw, greenZero w u hw, sub_zero]
    simpa only [w, bracket_subtract, hA, hB, mul_zero, sub_zero] using hw0
  · rintro ⟨u, hu⟩ v hv
    have he := hu v
    rwa [bracket_sub, greenZero v u hv, sub_zero] at he

/-- The boundary-independent Fourier-lift space is equivalently the space
of L² functions admitting an L² weak negative second derivative. -/
theorem intervalH2_iff_weak_second_derivative (hL : 0 < L) (f : IntervalL2 L) :
    IntervalH2 hL f ↔ ∃ g : IntervalL2 L, WeakNegativeSecondDerivative (f, g) := by
  rw [intervalH2_iff_lift_residual]
  constructor
  · rintro ⟨u, r, hr, rfl⟩
    refine ⟨imageH u + r.2, (weakNegativeSecondDerivative_iff_residual hL _).mpr ⟨u, ?_⟩⟩
    change residual ((smooth u + r) - smooth u)
    simpa using hr
  · rintro ⟨g, hg⟩
    obtain ⟨u, hu⟩ := (weakNegativeSecondDerivative_iff_residual hL _).mp hg
    refine ⟨u, _, hu, ?_⟩
    change f = value u + (f - value u)
    abel

/-- On the maximal weak graph the four traces decide membership in every
self-adjoint extension, with the same L² image. -/
theorem weak_iff_weak_second_derivative_trace (hL : 0 < L) (U : Unitary2) (p : Pair L)
    {v d : ℝ → ℂ} (hrep : IntervalC1Rep p.1 v d) :
    weak U p ↔ WeakNegativeSecondDerivative p ∧ coords (v 0) (d 0) (v L) (d L) ∈ graph U := by
  constructor
  · intro hp
    exact ⟨fun u hu => hp u (hu ▸ (graph U).zero_mem),
      ((weakDomain_iff_intervalH2_trace hL U hrep).mp ⟨p.2, hp⟩).2⟩
  · rintro ⟨h, ht⟩
    obtain ⟨u, hr⟩ := (weakNegativeSecondDerivative_iff_residual hL p).mp h
    obtain ⟨w, e, hw, hw0, he0, hwL, heL⟩ := rep_add_residual hL u hr
    change IntervalC1Rep (value u + (p.1 - value u)) w e at hw
    have he := hrep.unique (by simpa using hw : IntervalC1Rep p.1 w e) hL
    have hl := left_mem_Icc.mpr hL.le
    have hR := right_mem_Icc.mpr hL.le
    rw [he.1 hl, he.2 hl, he.1 hR, he.2 hR, hw0, he0, hwL, heL] at ht
    simpa using (weak_add_residual_iff hL hr u U).mpr ht

end BoundaryTraces

/-! ## Source records -/

def zakProvenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.ContinuousFloquet.zakUnitary"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 398
    lineEnd := 405
    latexLabel := some "prod:nonnormalizable"
  }
  validityLimits := ["Ai:2024vfa#LIMIT-01", "Ai:2024vfa#LIMIT-03"]
  signedBy := {
    github := "arossia94"
    model := "gpt-6.2-astra"
    reasoningEffort := .ultra
  }

def phaseProvenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.ContinuousFloquet.zakState_bloch"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 462
    lineEnd := 466
    latexLabel := some "product:function:phase2"
  }
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "gpt-6.2-astra"
    reasoningEffort := .ultra
  }

def traceProvenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-06"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.ContinuousFloquet.weak_iff_weak_second_derivative_trace"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 135
    lineEnd := 135
  }
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "gpt-6.2-astra"
    reasoningEffort := .ultra
  }

end

end LeanHEP.Topics.StrongCP.BlochBoundary.ContinuousFloquet
