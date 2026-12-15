/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_53
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Commutation on a domain and at one resolvent parameter (T001-54)

Ai:2024vfa#CLAIM-03 (arXiv:2403.00747v1, torus.tex L615–620) uses
[H,Q(Ω)] = 0 to discuss evolution. Here H is linear on a subspace D with
values in the ambient space. We use the sign convention R = (H − zI)⁻¹.
The two inverse identities imply that commuting with R is equivalent to
preserving D and commuting with H there. No density or completeness is
needed for this equivalence. For a family of such charges with joint
kernel K the exact resolvent image is D ∩ K.

T001-41 uses a bounded, everywhere-defined generator on a complex Banach
space to obtain equality under exponential evolution. We recover that
result under those additional hypotheses. For a general domain we do
not construct an evolution, prove self-adjointness, or infer commutation
of spectral projections. The charge, its boundary condition (LIMIT-05),
and the field Hamiltonian remain physical inputs.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.GaussLaw.DomainResolvent

section General

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {D : Submodule ℂ X} {H : D →ₗ[ℂ] X} {z w : ℂ} {R S Q : X →L[ℂ] X}

/-- The first identity holds on X, the second on D. The bounded inverse takes
values in D, equipped with the ambient norm. -/
structure IsResolvent (H : D →ₗ[ℂ] X) (z : ℂ) (R : X →L[ℂ] X) : Prop where
  mem : ∀ y : X, R y ∈ D
  right_inv : ∀ y : X, H ⟨R y, mem y⟩ - z • R y = y
  left_inv : ∀ x : D, R (H x - z • (x : X)) = (x : X)

/-- The domain condition is part of the commutator statement. -/
structure CommutesOn (H : D →ₗ[ℂ] X) (Q : X →L[ℂ] X) : Prop where
  mapsTo : ∀ x : D, Q (x : X) ∈ D
  commute : ∀ x : D, H ⟨Q x, mapsTo x⟩ = Q (H x)

namespace IsResolvent

lemma injective (hR : IsResolvent H z R) : Function.Injective R := by
  intro x y he
  have hd : (⟨R x, hR.mem x⟩ : D) = ⟨R y, hR.mem y⟩ := Subtype.ext he
  exact (hR.right_inv x).symm.trans
    ((congrArg (fun u : D => H u - z • (u : X)) hd).trans (hR.right_inv y))

theorem range_eq (hR : IsResolvent H z R) :
    LinearMap.range R.toLinearMap = D := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact hR.mem y
  · intro x hx
    exact ⟨H ⟨x, hx⟩ - z • x, hR.left_inv ⟨x, hx⟩⟩

/-- A single bounded two-sided inverse detects both parts of domain commutation. -/
theorem commutesOn_iff (hR : IsResolvent H z R) :
    CommutesOn H Q ↔ Commute Q R := by
  constructor
  · intro h
    rw [commute_iff_eq]
    ext y : 1
    let x : D := ⟨R y, hR.mem y⟩
    have hx : H x - z • (x : X) = y := hR.right_inv y
    have hQ : H ⟨Q x, h.mapsTo x⟩ - z • Q (x : X) = Q y := by
      rw [h.commute, ← map_smul, ← map_sub, hx]
    change Q (x : X) = R (Q y)
    rw [← hQ]
    exact (hR.left_inv ⟨Q x, h.mapsTo x⟩).symm
  · intro h
    have hQR (x : D) : R (Q (H x - z • (x : X))) = Q (x : X) :=
      (DFunLike.congr_fun h.eq.symm _).trans (congrArg Q (hR.left_inv x))
    have hm (x : D) : Q (x : X) ∈ D := by
      rw [← hQR x]
      exact hR.mem _
    refine ⟨hm, fun x => ?_⟩
    apply (sub_left_inj (a := z • Q (x : X))).mp
    apply hR.injective
    calc
      R (H ⟨Q x, hm x⟩ - z • Q (x : X)) = Q (x : X) := hR.left_inv ⟨Q x, hm x⟩
      _ = R (Q (H x - z • (x : X))) := (hQR x).symm
      _ = R (Q (H x) - z • Q (x : X)) := by rw [map_sub, map_smul]

end IsResolvent

/-- At any other parameter we still require a two-sided inverse to exist. -/
theorem commute_iff_other_parameter (hR : IsResolvent H z R) (hS : IsResolvent H w S) :
    Commute Q R ↔ Commute Q S :=
  hR.commutesOn_iff.symm.trans hS.commutesOn_iff

/-- H takes the part of the joint kernel in its domain into the ambient kernel.
There is no requirement that H x belong to D. -/
theorem jointKernel_on_domain (B : ι → X →L[ℂ] X) (hB : ∀ i, CommutesOn H (B i))
    (x : D) (hx : (x : X) ∈ jointKernel fun i => (B i).toLinearMap) :
    H x ∈ jointKernel fun i => (B i).toLinearMap := by
  refine (Submodule.mem_iInf _).mpr fun i => ?_
  have hi : B i x = 0 := (Submodule.mem_iInf _).mp hx i
  change B i (H x) = 0
  rw [← (hB i).commute]
  have hz : (⟨B i x, (hB i).mapsTo x⟩ : D) = 0 := Subtype.ext hi
  rw [hz, map_zero]

namespace IsResolvent

/-- R maps K onto D ∩ K. The preimage of x ∈ D ∩ K is H x − z x. -/
theorem map_jointKernel (hR : IsResolvent H z R)
    (B : ι → X →L[ℂ] X) (hB : ∀ i, Commute (B i) R) :
    let K := jointKernel fun i => (B i).toLinearMap
    K.map R.toLinearMap = D ⊓ K := by
  intro K
  apply le_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    have hinv := jointKernel_invariant (fun i => (B i).toLinearMap) R.toLinearMap
      (fun i => (hB i).symm.map ContinuousLinearMap.toLinearMapRingHom)
    exact ⟨hR.mem y, hinv hy⟩
  · intro x hx
    let u : D := ⟨x, hx.1⟩
    have hu : H u ∈ K :=
      jointKernel_on_domain B (fun i => hR.commutesOn_iff.mpr (hB i)) u hx.2
    exact ⟨H u - z • x, K.sub_mem hu (K.smul_mem z hx.2), hR.left_inv u⟩

/-- Equality with the entire kernel holds precisely when every constrained
vector belongs to the domain. -/
theorem map_jointKernel_eq_self_iff (hR : IsResolvent H z R)
    (B : ι → X →L[ℂ] X) (hB : ∀ i, Commute (B i) R) :
    let K := jointKernel fun i => (B i).toLinearMap
    K.map R.toLinearMap = K ↔ K ≤ D := by
  intro K
  rw [hR.map_jointKernel B hB, inf_eq_right]

/-- In the ambient product space the graph is the closed set R(y − z x) = x.
Closedness here says nothing about density of D. -/
theorem closed_graph (hR : IsResolvent H z R) :
    IsClosed {p : X × X | ∃ x : D, (x : X) = p.1 ∧ H x = p.2} := by
  have hgraph : {p : X × X | ∃ x : D, (x : X) = p.1 ∧ H x = p.2} =
      {p : X × X | R (p.2 - z • p.1) = p.1} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, hy⟩
      rw [← hx, ← hy]
      exact hR.left_inv x
    · intro h
      let x : D := ⟨R (p.2 - z • p.1), hR.mem _⟩
      have hx : (x : X) = p.1 := h
      have he : H x - z • (x : X) = p.2 - z • p.1 := hR.right_inv _
      rw [hx] at he
      exact ⟨x, hx, sub_left_inj.mp he⟩
  rw [hgraph]
  exact isClosed_eq (R.continuous.comp (continuous_snd.sub (continuous_const.smul continuous_fst)))
    continuous_fst

end IsResolvent

/-! ### Comparison with the bounded generator of T001-41 -/

/-- Regard an everywhere-defined bounded operator as a map on the top submodule. -/
def fullDomain (A : X →L[ℂ] X) : (⊤ : Submodule ℂ X) →ₗ[ℂ] X :=
  A.toLinearMap.comp (⊤ : Submodule ℂ X).subtype

theorem commutesOn_fullDomain_iff (A Q : X →L[ℂ] X) :
    CommutesOn (fullDomain A) Q ↔ Commute A Q := by
  constructor
  · intro h
    rw [commute_iff_eq]
    ext x : 1
    exact h.commute ⟨x, Submodule.mem_top⟩
  · intro h
    exact ⟨fun _ => Submodule.mem_top, fun x => DFunLike.congr_fun h.eq (x : X)⟩

/-- With a bounded generator on the whole Banach space, one resolvent suffices
to supply T001-41's commutation hypothesis for every charge. -/
theorem bounded_evolution_of_resolvent [CompleteSpace X] (A : X →L[ℂ] X)
    (hR : IsResolvent (fullDomain A) z R) (B : ι → X →L[ℂ] X)
    (hB : ∀ i, Commute (B i) R) (t : ℝ) :
    let K := jointKernel fun i => (B i).toLinearMap
    K.map (boundedEvolution A t).toLinearMap = K :=
  boundedEvolution_map_jointKernel A B
    (fun i => (commutesOn_fullDomain_iff A (B i)).mp (hR.commutesOn_iff.mpr (hB i))) t

end General

/-! ### A dense proper domain in L²([−1,1])

Use T001-53's coordinate multiplier M as the *resolvent* here. The charge
is still the projection onto the positive half. The new generator acts
as multiplication by 1/x + a on the range of M. -/

namespace Reciprocal

open MeasureTheory Set Filter
open LeanHEP.Topics.StrongCP.GaussLaw.SpectralExample

/-- Domain of division by the coordinate with the inherited L² norm. -/
def domain : Submodule ℂ Space := LinearMap.range hamiltonian.toLinearMap

lemma coordinate_ker : LinearMap.ker hamiltonian.toLinearMap = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun f hf => eigenfunction_eq_zero 0 f ?_
  rw [zero_smul]
  exact hf

lemma coordinate_injective : Function.Injective hamiltonian :=
  LinearMap.ker_eq_bot.mp coordinate_ker

/-- The orthogonal complement of the range of M is its zero kernel. -/
theorem domain_dense : Dense (domain : Set Space) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    domain, hamiltonian_selfAdjoint.isSymmetric.orthogonal_range, coordinate_ker]

/-- The left half-interval has zero charge. -/
lemma left_window_mem_sector : window (-1) 0 ∈ sector := by
  rw [mem_sector_iff]
  filter_upwards [window_apply (-1) 0] with x hx hpos
  have hout : x ∉ Ioc (-1 : ℝ) 0 := fun h => hpos.not_ge h.2
  rw [hx, indicator_of_notMem hout]

/-- A preimage of this window under M would equal 1/x almost everywhere on
(−1,0]. Even L¹ integrability fails there, whereas L² implies L¹ on our interval. -/
theorem left_window_not_mem_domain : window (-1) 0 ∉ domain := by
  rintro ⟨f, hf⟩
  change hamiltonian f = window (-1) 0 at hf
  have hm := hamiltonian_apply f
  rw [hf] at hm
  have hs : Ioc (-1 : ℝ) 0 ⊆ Icc (-1) 1 :=
    fun _ hx => ⟨hx.1.le, hx.2.trans zero_le_one⟩
  have hμ : volume.restrict (Ioc (-1 : ℝ) 0) ≤ intervalMeasure :=
    Measure.restrict_mono hs le_rfl
  have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc (-1) 0) := by
    refine (((Lp.memLp f).integrable (by norm_num)).re.mono_measure hμ).congr ?_
    filter_upwards [hm.filter_mono (ae_mono hμ), (window_apply (-1) 0).filter_mono (ae_mono hμ),
      ae_restrict_mem measurableSet_Ioc] with x hx hw hs
    have hprod : (x : ℂ) * f x = 1 := by rw [← hx, hw, indicator_of_mem hs]
    change (f x).re = x⁻¹
    rw [← inv_eq_of_mul_eq_one_right hprod, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hI : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr hi
  norm_num [intervalIntegrable_inv_iff, uIcc] at hI

theorem domain_proper : domain ≠ ⊤ := by
  intro h
  exact left_window_not_mem_domain (by rw [h]; exact Submodule.mem_top)

/-- The inverse of M exists as a linear map on its range. -/
def divide : domain →ₗ[ℂ] Space :=
  (LinearEquiv.ofInjective hamiltonian.toLinearMap coordinate_injective).symm.toLinearMap

/-- Any complex shift a is allowed in this family of generators. -/
def generator (a : ℂ) : domain →ₗ[ℂ] Space := divide + a • domain.subtype

lemma generator_shift (a : ℂ) (f : domain) :
    generator a f - a • (f : Space) = divide f :=
  add_sub_cancel_right _ _

theorem coordinate_resolvent (a : ℂ) : IsResolvent (generator a) a hamiltonian := by
  refine ⟨fun y => LinearMap.mem_range_self hamiltonian.toLinearMap y, ?_, ?_⟩
  · intro y
    refine (generator_shift a ⟨hamiltonian y, LinearMap.mem_range_self _ y⟩).trans ?_
    exact (LinearEquiv.ofInjective hamiltonian.toLinearMap coordinate_injective).symm_apply_apply y
  · intro f
    rw [generator_shift]
    exact LinearEquiv.ofInjective_symm_apply hamiltonian.toLinearMap (h := coordinate_injective) f

/-- The pointwise formula only needs division off the null singleton {0}. -/
theorem generator_apply_ae (a : ℂ) (f : domain) :
    ⇑(generator a f) =ᵐ[intervalMeasure] fun x => ((x : ℂ)⁻¹ + a) * (f : Space) x := by
  have hM : hamiltonian (divide f) = (f : Space) :=
    LinearEquiv.ofInjective_symm_apply hamiltonian.toLinearMap (h := coordinate_injective) f
  have hm := hamiltonian_apply (divide f)
  rw [hM] at hm
  rw [sub_eq_iff_eq_add.mp (generator_shift a f)]
  filter_upwards [hm, intervalMeasure.ae_ne 0, Lp.coeFn_add (divide f) (a • (f : Space)),
    Lp.coeFn_smul a (f : Space)] with x hx hne hadd hsmul
  rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, add_mul, hx,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hne)]

/-- Continuity of the inverse on its range would make the coordinate multiplier
a uniform embedding of a complete space, contradicting dense proper range. -/
theorem generator_not_continuous (a : ℂ) : ¬ Continuous (generator a) := by
  intro hc
  have hdiv : Continuous divide := by
    have he : (fun f : domain => generator a f - a • (f : Space)) = divide :=
      funext (generator_shift a)
    rw [← he]
    exact hc.sub (by fun_prop)
  let e := LinearEquiv.ofInjective hamiltonian.toLinearMap coordinate_injective
  have hem : IsUniformEmbedding hamiltonian :=
    isUniformEmbedding_subtypeVal.comp (e.isUniformEmbedding hamiltonian.rangeRestrict.continuous hdiv)
  exact left_window_not_mem_domain
    (hem.isClosedEmbedding.isClosed_range.closure_subset (domain_dense (window (-1) 0)))

theorem generator_commutesOn (a : ℂ) : CommutesOn (generator a) charge :=
  (coordinate_resolvent a).commutesOn_iff.mpr hamiltonian_commutes.symm

/-- In particular, M maps the charge kernel strictly inside itself. -/
theorem resolvent_image_strict : sector.map hamiltonian.toLinearMap < sector := by
  have hmap : sector.map hamiltonian.toLinearMap = domain ⊓ sector := by
    rw [sector_eq_jointKernel]
    exact (coordinate_resolvent 0).map_jointKernel (fun _ : Unit => charge)
      (fun _ => hamiltonian_commutes.symm)
  rw [hmap, inf_lt_right]
  exact fun h => left_window_not_mem_domain (h left_window_mem_sector)

/-- On a nonzero vector in D ∩ K the generator can leave D while staying in K.
Take x times the left window. Subtracting the shift recovers that window. -/
theorem generator_leaves_domain (a : ℂ) :
    ∃ f : domain, (f : Space) ≠ 0 ∧ (f : Space) ∈ sector ∧
      generator a f ∈ sector ∧ generator a f ∉ domain := by
  let u := window (-1) 0
  let f : domain := ⟨hamiltonian u, LinearMap.mem_range_self _ u⟩
  have hne : (f : Space) ≠ 0 := by
    change hamiltonian u ≠ 0
    rw [← map_zero hamiltonian]
    exact coordinate_injective.ne (window_ne_zero le_rfl (by norm_num) zero_le_one)
  have hf : (f : Space) ∈ sector := sector_invariant left_window_mem_sector
  have he : generator a f - a • (f : Space) = u := (coordinate_resolvent a).right_inv u
  refine ⟨f, hne, hf, ?_, ?_⟩
  · rw [sub_eq_iff_eq_add.mp he]
    exact sector.add_mem left_window_mem_sector (sector.smul_mem a hf)
  · intro hg
    apply left_window_not_mem_domain
    change u ∈ domain
    rw [← he]
    exact domain.sub_mem hg (domain.smul_mem a f.property)

end Reciprocal

/-- Domain-sensitive extension of the commutator at torus.tex L616–619. -/
def commutesOn_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.GaussLaw.DomainResolvent.IsResolvent.commutesOn_iff"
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

end LeanHEP.Topics.StrongCP.GaussLaw.DomainResolvent

end
