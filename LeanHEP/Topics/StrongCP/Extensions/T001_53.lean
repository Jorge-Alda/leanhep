/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_41
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Basic.Denumerable
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# An invariant charge kernel without a Hamiltonian eigenbasis (T001-53)

Ai:2024vfa (arXiv:2403.00747v1), torus.tex L615–620, uses [H,Q] = 0
in discussing two assertions. T001-39 and T001-41 concern invariance
(CLAIM-03). The eigenbasis assertion on L620 is recorded as CLAIM-04.

On complex L² of the interval [−1,1] with Lebesgue measure, take H to be
multiplication by the coordinate and Q the projection onto the positive half.
The kernel of Q is nonzero and proper. It is invariant under H and is mapped
onto itself by exp(−itH). Yet every level set of the coordinate is null, so
even on this kernel H admits no nonzero eigenvectors.

An eigenbasis for a self-adjoint restriction would require pure point spectral
type. Here the spectrum is nonempty and every spectral point has injective
shift with dense, proper range. This tests the inference from commutation.
The field operators, their domains, the surface condition in LIMIT-05 and
the spectral type of the physical Hamiltonian remain separate questions.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.GaussLaw.SpectralExample

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

abbrev intervalMeasure : Measure ℝ := volume.restrict (Icc (-1) 1)

abbrev Space := Lp ℂ 2 intervalMeasure

/-! ### Bounded self-adjoint multipliers -/

/-- Hölder multiplication L∞ × L² → L² gives boundedness on the entire space. -/
def multiplier (m : ℝ → ℝ) (hm : MemLp (fun x => (m x : ℂ)) ∞ intervalMeasure) :
    Space →L[ℂ] Space :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL intervalMeasure ∞ 2 2 (hm.toLp _)

lemma multiplier_apply {m : ℝ → ℝ} (hm : MemLp (fun x => (m x : ℂ)) ∞ intervalMeasure)
    (f : Space) :
    ⇑(multiplier m hm f) =ᵐ[intervalMeasure] fun x => (m x : ℂ) * f x := by
  rw [multiplier, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hm.toLp _) f,
    hm.coeFn_toLp] with x hx hm'
  rw [hx, hm', ContinuousLinearMap.mul_apply']

lemma multiplier_selfAdjoint {m : ℝ → ℝ} (hm : MemLp (fun x => (m x : ℂ)) ∞ intervalMeasure) :
    IsSelfAdjoint (multiplier m hm) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change ⟪multiplier m hm f, g⟫_ℂ = ⟪f, multiplier m hm g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_apply hm f, multiplier_apply hm g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

lemma coordinate_bounded : MemLp (fun x : ℝ => (x : ℂ)) ∞ intervalMeasure := by
  refine memLp_top_of_bound Complex.continuous_ofReal.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))] with x hx
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr hx

/-- The charge measures support in the positive half of the interval. -/
def positiveHalf (x : ℝ) : ℝ := if 0 < x then 1 else 0

lemma positiveHalf_bounded : MemLp (fun x => (positiveHalf x : ℂ)) ∞ intervalMeasure := by
  have hm : Measurable positiveHalf :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun x => by by_cases h : 0 < x <;> simp [positiveHalf, h]

def hamiltonian : Space →L[ℂ] Space := multiplier (fun x => x) coordinate_bounded

def charge : Space →L[ℂ] Space := multiplier positiveHalf positiveHalf_bounded

lemma hamiltonian_apply (f : Space) :
    ⇑(hamiltonian f) =ᵐ[intervalMeasure] fun x => (x : ℂ) * f x :=
  multiplier_apply coordinate_bounded f

lemma charge_apply (f : Space) :
    ⇑(charge f) =ᵐ[intervalMeasure] fun x => (positiveHalf x : ℂ) * f x :=
  multiplier_apply positiveHalf_bounded f

theorem hamiltonian_selfAdjoint : IsSelfAdjoint hamiltonian :=
  multiplier_selfAdjoint coordinate_bounded

theorem charge_selfAdjoint : IsSelfAdjoint charge :=
  multiplier_selfAdjoint positiveHalf_bounded

theorem hamiltonian_commutes : Commute hamiltonian charge := by
  rw [commute_iff_eq]
  ext f : 1
  change hamiltonian (charge f) = charge (hamiltonian f)
  apply Lp.ext
  filter_upwards [hamiltonian_apply (charge f), charge_apply (hamiltonian f),
    hamiltonian_apply f, charge_apply f] with x h₁ h₂ hf hq
  rw [h₁, h₂, hq, hf, mul_left_comm]

/-! ### The zero-charge subspace and its evolution -/

def sector : Submodule ℂ Space := LinearMap.ker charge.toLinearMap

theorem mem_sector_iff (f : Space) :
    f ∈ sector ↔ ∀ᵐ x ∂intervalMeasure, 0 < x → f x = 0 := by
  change charge f = 0 ↔ _
  constructor
  · intro h
    have hf := charge_apply f
    rw [h] at hf
    filter_upwards [hf, Lp.coeFn_zero ℂ 2 intervalMeasure] with x hx hz hxpos
    simpa [positiveHalf, hxpos] using hx.symm.trans hz
  · intro h
    apply Lp.ext
    filter_upwards [charge_apply f, h, Lp.coeFn_zero ℂ 2 intervalMeasure] with x hf hx hz
    rw [hf, hz]
    by_cases hpos : 0 < x
    · simp [hx hpos]
    · simp [positiveHalf, hpos]

/-- Indicator vectors for the two half intervals. -/
def window (a b : ℝ) : Space :=
  indicatorConstLp 2 measurableSet_Ioc (measure_ne_top intervalMeasure (Ioc a b)) (1 : ℂ)

lemma window_apply (a b : ℝ) :
    ⇑(window a b) =ᵐ[intervalMeasure] (Ioc a b).indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn

lemma window_ne_zero {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    window a b ≠ 0 := by
  have hs : Ioc a b ⊆ Icc (-1 : ℝ) 1 :=
    fun _ hx => ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  apply norm_ne_zero_iff.mp
  rw [window, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
    measureReal_def, intervalMeasure, Measure.restrict_eq_self _ hs, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  exact (Real.rpow_pos_of_pos (sub_pos.mpr hab) _).ne'

theorem sector_ne_bot : sector ≠ ⊥ := by
  refine sector.ne_bot_iff.mpr ⟨window (-1) 0, ?_, window_ne_zero le_rfl (by norm_num) zero_le_one⟩
  rw [mem_sector_iff]
  filter_upwards [window_apply (-1) 0] with x hx hpos
  have hout : x ∉ Ioc (-1 : ℝ) 0 := fun h => hpos.not_ge h.2
  rw [hx, indicator_of_notMem hout]

theorem sector_ne_top : sector ≠ ⊤ := by
  have hfix : charge (window 0 1) = window 0 1 := by
    apply Lp.ext
    filter_upwards [charge_apply (window 0 1), window_apply 0 1] with x hf hx
    rw [hf, hx]
    by_cases h : x ∈ Ioc (0 : ℝ) 1
    · simp [positiveHalf, h.1]
    · simp [indicator_of_notMem h]
  intro h
  have hz : charge (window 0 1) = 0 := show window 0 1 ∈ sector by rw [h]; trivial
  exact window_ne_zero (by norm_num) zero_lt_one le_rfl (hfix.symm.trans hz)

theorem sector_closed : IsClosed (sector : Set Space) := charge.isClosed_ker

/-- Express one charge as a singleton family for T001-39 and T001-41. -/
lemma sector_eq_jointKernel :
    sector = jointKernel (fun _ : Unit => charge.toLinearMap) := by
  rw [jointKernel, iInf_const]
  rfl

theorem sector_invariant : sector ∈ Module.End.invtSubmodule hamiltonian.toLinearMap := by
  rw [sector_eq_jointKernel]
  exact jointKernel_invariant _ _ fun _ =>
    hamiltonian_commutes.map ContinuousLinearMap.toLinearMapRingHom

/-- Surjectivity on the sector uses evolution at −t, with no spectral hypothesis. -/
theorem evolution_maps_sector_onto (t : ℝ) :
    sector.map (boundedEvolution hamiltonian t).toLinearMap = sector := by
  rw [sector_eq_jointKernel]
  exact boundedEvolution_map_jointKernel hamiltonian (fun _ : Unit => charge)
    (fun _ => hamiltonian_commutes) t

/-! ### The eigenvalue equation -/

/-- Multiplication by the coordinate can have an eigenfunction only on a level
set. For complex z even the larger set {x | x = Re z} has measure zero. -/
theorem eigenfunction_eq_zero (z : ℂ) (f : Space) (h : hamiltonian f = z • f) :
    f = 0 := by
  have he := hamiltonian_apply f
  rw [h] at he
  apply Lp.ext
  filter_upwards [he, Lp.coeFn_smul z f, intervalMeasure.ae_ne z.re,
    Lp.coeFn_zero ℂ 2 intervalMeasure] with x hx hs hne hz
  rw [hz]
  change f x = 0
  by_contra hn
  have hmul : (x : ℂ) * f x = z * f x := hx.symm.trans hs
  exact hne (by simpa using congrArg Complex.re (mul_right_cancel₀ hn hmul))

local instance sectorComplete : CompleteSpace ↥sector :=
  sector_closed.isComplete.completeSpace_coe

local instance sectorNontrivial : Nontrivial ↥sector :=
  Submodule.nontrivial_iff_ne_bot.mpr sector_ne_bot

/-- The restriction acts on a nonzero Hilbert space. -/
def restricted : sector →L[ℂ] sector :=
  hamiltonian.restrict (p := sector) (q := sector) sector_invariant

theorem restricted_selfAdjoint : IsSelfAdjoint restricted := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  exact hamiltonian_selfAdjoint.isSymmetric (f : Space) (g : Space)

theorem restricted_eigenfunction_eq_zero (z : ℂ) (f : sector) (h : restricted f = z • f) :
    f = 0 := by
  apply Subtype.ext
  exact eigenfunction_eq_zero z f (congrArg (fun g : sector => (g : Space)) h)

/-- Every eigenspace of the restriction is zero, even for complex eigenvalues. -/
theorem restricted_eigenspace_eq_bot (z : ℂ) :
    Module.End.eigenspace restricted.toLinearMap z = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  exact restricted_eigenfunction_eq_zero z f (Module.End.mem_eigenspace_iff.mp hf)

/-- Even the closed span of all the eigenspaces is zero. -/
theorem closed_eigenspan_eq_bot :
    (⨆ z : ℂ, Module.End.eigenspace restricted.toLinearMap z).topologicalClosure = ⊥ := by
  simp only [restricted_eigenspace_eq_bot, iSup_bot]
  apply IsClosed.submodule_topologicalClosure_eq
  simpa only [Submodule.bot_coe] using (isClosed_singleton (X := ↥sector) (x := 0))

/-- No Hilbert basis of the sector can consist of Hamiltonian eigenvectors.
The ambient eigenvalue equation and the restricted one agree on this sector. -/
theorem no_eigenbasis {ι : Type*} (b : HilbertBasis ι ℂ ↥sector) :
    ¬ ∀ i, ∃ z : ℂ, hamiltonian (b i : Space) = z • (b i : Space) := by
  intro h
  have hspan : Submodule.span ℂ (Set.range b) ≤
      ⨆ z : ℂ, Module.End.eigenspace restricted.toLinearMap z := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨z, hz⟩ := h i
    exact Submodule.mem_iSup_of_mem z (Module.End.mem_eigenspace_iff.mpr (Subtype.ext hz))
  have hle := Submodule.topologicalClosure_mono hspan
  rw [b.dense_span, closed_eigenspan_eq_bot] at hle
  exact top_ne_bot (le_antisymm hle bot_le)

/-! ### Continuous spectrum, both before and after restriction -/

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The continuous spectrum in the range classification. This does not distinguish
absolutely continuous from singular continuous spectral measures. -/
def continuousSpectrum (T : E →L[ℂ] E) : Set ℂ :=
  {z | let S := algebraMap ℂ (E →L[ℂ] E) z - T
       Function.Injective S ∧ DenseRange S ∧ ¬ Function.Surjective S}

/-- For a bounded self-adjoint operator with no eigenvectors, the adjoint of
each shift is injective too. Thus its range is dense, and a spectral point
can only arise from failure of surjectivity. -/
theorem spectrum_eq_continuousSpectrum [CompleteSpace E] (T : E →L[ℂ] E)
    (hT : IsSelfAdjoint T) (he : ∀ (z : ℂ) (f : E), T f = z • f → f = 0) :
    spectrum ℂ T = continuousSpectrum T := by
  have hker (w : ℂ) : LinearMap.ker (algebraMap ℂ (E →L[ℂ] E) w - T).toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro f hf
    change (algebraMap ℂ (E →L[ℂ] E) w - T) f = 0 at hf
    rw [sub_apply, ContinuousLinearMap.algebraMap_apply, sub_eq_zero] at hf
    exact he w f hf.symm
  ext z
  let S := algebraMap ℂ (E →L[ℂ] E) z - T
  have hinj : Function.Injective S := LinearMap.ker_eq_bot.mp (hker z)
  have hadj : star S = algebraMap ℂ (E →L[ℂ] E) (star z) - T := by
    have hstar : star T = T := hT
    simp only [S, star_sub, Algebra.algebraMap_eq_smul_one, star_smul, star_one, hstar]
  have hdense : DenseRange S := by
    change Dense (LinearMap.range S.toLinearMap : Set E)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      ContinuousLinearMap.orthogonal_range, ← ContinuousLinearMap.star_eq_adjoint, hadj]
    exact hker (star z)
  rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective]
  change ¬ Function.Bijective S ↔ Function.Injective S ∧ DenseRange S ∧ ¬ Function.Surjective S
  exact ⟨fun h => ⟨hinj, hdense, fun hs => h ⟨hinj, hs⟩⟩, fun h hb => h.2.2 hb.2⟩

end Spectrum

theorem hamiltonian_spectrum :
    (spectrum ℂ hamiltonian).Nonempty ∧ spectrum ℂ hamiltonian = continuousSpectrum hamiltonian := by
  let _ : Nontrivial ↥Space := ⟨window (-1) 0, 0, window_ne_zero le_rfl (by norm_num) zero_le_one⟩
  exact ⟨spectrum.nonempty hamiltonian,
    spectrum_eq_continuousSpectrum hamiltonian hamiltonian_selfAdjoint eigenfunction_eq_zero⟩

theorem restricted_spectrum :
    (spectrum ℂ restricted).Nonempty ∧ spectrum ℂ restricted = continuousSpectrum restricted :=
  ⟨spectrum.nonempty restricted,
    spectrum_eq_continuousSpectrum restricted restricted_selfAdjoint restricted_eigenfunction_eq_zero⟩

open scoped lp in
/-- The interval model is linearly isometric to ℓ²(ℤ). Separability makes
an orthonormal basis countable. A continuous spectral point rules out a
finite basis, since an injective endomorphism would then be surjective. -/
theorem equivalent_to_l2 : Nonempty (Space ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ)) := by
  classical
  let _ : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ ↥Space
  have hcont : Continuous (⇑b) := by
    rw [hb]
    exact continuous_subtypeVal
  have hdisc : DiscreteTopology ↥s := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro i
    have hs : ({i} : Set ↥s) = {j | ⟪b j, b i⟫_ℂ ≠ 0} := by
      ext j
      simp [orthonormal_iff_ite.mp b.orthonormal]
    rw [hs]
    exact isOpen_ne_fun (hcont.inner continuous_const) continuous_const
  have hc : Countable ↥s := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hi : Infinite ↥s := by
    rw [← not_finite_iff_infinite]
    intro hfinite
    let _ := Fintype.ofFinite ↥s
    have : FiniteDimensional ℂ ↥Space := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
    obtain ⟨z, hz⟩ := hamiltonian_spectrum.1
    rw [hamiltonian_spectrum.2] at hz
    let S := algebraMap ℂ (Space →L[ℂ] Space) z - hamiltonian
    exact hz.2.2 (LinearMap.surjective_of_injective (f := S.toLinearMap) hz.1)
  obtain ⟨e⟩ : Nonempty (↥s ≃ ℤ) := nonempty_equiv_of_countable
  exact ⟨(b.reindex e).repr⟩

/-- In one example, commutation preserves a proper nonzero kernel under H
and maps it onto itself under the evolution, with no eigenvectors in it. -/
theorem commuting_kernel_counterexample :
    ∃ H Q : Space →L[ℂ] Space, IsSelfAdjoint H ∧ IsSelfAdjoint Q ∧ Commute H Q ∧
      let K := LinearMap.ker Q.toLinearMap
      K ≠ ⊥ ∧ K ≠ ⊤ ∧ K ∈ Module.End.invtSubmodule H.toLinearMap ∧
      (∀ t : ℝ, K.map (boundedEvolution H t).toLinearMap = K) ∧
      ∀ (z : ℂ) (f : Space), f ∈ K → H f = z • f → f = 0 :=
  ⟨hamiltonian, charge, hamiltonian_selfAdjoint, charge_selfAdjoint, hamiltonian_commutes,
    sector_ne_bot, sector_ne_top, sector_invariant, evolution_maps_sector_onto,
    fun z f _ => eigenfunction_eq_zero z f⟩

/-- The abstract evolution statement is separate from the spectral assertion at L620. -/
def evolution_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.GaussLaw.SpectralExample.evolution_maps_sector_onto"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 615
    lineEnd := 620
    latexLabel := some "H:Q:commute"
  }
  validityLimits := ["Ai:2024vfa#LIMIT-05"]
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

/-- Counterexample to inferring an eigenbasis from commutation alone. -/
def eigenbasis_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-04"
  leanDecl := "LeanHEP.Topics.StrongCP.GaussLaw.SpectralExample.no_eigenbasis"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 620
    lineEnd := 620
  }
  validityLimits := ["Ai:2024vfa#LIMIT-05"]
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

end LeanHEP.Topics.StrongCP.GaussLaw.SpectralExample

end
