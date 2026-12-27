import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_144

/-!
# Compact vertex groups on a finite graph

Ai:2024cnp (2404.16026v2), reply_to_recents.tex L130–152, EQ-18 and EQ-19.
For a finite graph and compact second-countable group with Borel structure,
use normalized Haar on the link and vertex products. A boundary set B freezes
exactly its own temporal links. Taking B empty integrates over every vertex.
The pullback acts on L² classes. No diagonal restriction of an arbitrary L²
kernel, division by an orbit size or functional measure in the continuum is used.

@philip-soerensen-physics | GPT-6.3-Astra | max
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Topology Matrix LeanHEP
open scoped InnerProductSpace ComplexConjugate
open LeanHEP.Topics.StrongCP.Extensions.T001_113
open LeanHEP.Topics.StrongCP.Extensions.T001_136
open LeanHEP.Topics.StrongCP.Extensions.T001_144

namespace LeanHEP.Topics.StrongCP.Extensions.T001_170

section Average

variable {D H : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Normalize on the whole compact group, including the trivial group. -/
def probabilityHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] : Measure G :=
  haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance probabilityHaar_prob : IsProbabilityMeasure (probabilityHaar D) :=
  ⟨haarMeasure_self (K₀ := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩)⟩

instance probabilityHaar_haar : IsHaarMeasure (probabilityHaar D) := by
  unfold probabilityHaar
  infer_instance

/-- Right translations preserve this normalization, also for nonabelian groups. -/
theorem right_translate (g : D) :
    MeasurePreserving (· * g) (probabilityHaar D) (probabilityHaar D) := by
  have hm : Measurable (· * g) := measurable_id.mul_const g
  have : IsProbabilityMeasure ((probabilityHaar D).map (· * g)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact ⟨hm, isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

/-- A strongly continuous isometric action, with multiplication in operator order. -/
structure Action (D H : Type*) [Group D] [TopologicalSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  act : D → H →ₗᵢ[ℂ] H
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g * h) x = act g (act h x)
  orbit : ∀ x, Continuous (fun g => act g x)

variable (U : Action D H)

def fixed : Submodule ℂ H where
  carrier := {x | ∀ g, U.act g x = x}
  add_mem' := fun {x y} hx hy g => by rw [map_add, hx g, hy g]
  zero_mem' := fun g => map_zero _
  smul_mem' := fun c x hx g => by rw [map_smul, hx g]

instance fixed_complete : CompleteSpace (fixed U) := by
  have hc : IsClosed (fixed U : Set H) := by
    change IsClosed {x | ∀ g, U.act g x = x}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (U.act g).continuous continuous_id
  exact hc.completeSpace_coe

omit [CompleteSpace H] in
/-- Each orbit satisfies `Integrable` without operator-norm continuity.
The projection theorem below additionally uses completeness of H. -/
theorem orbit_integrable (x : H) :
    Integrable (fun g => U.act g x) (probabilityHaar D) :=
  (U.orbit x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Haar averaging is exactly the orthogonal projection onto the closed fixed subspace. -/
theorem haar_projection (x : H) :
    (fixed U).starProjection x = ∫ g, U.act g x ∂probabilityHaar D := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · intro h
    rw [← (U.act h).integral_comp_comm]
    simp_rw [← U.mul]
    exact integral_mul_left_eq_self (fun g => U.act g x) h
  · intro y hy
    apply inner_eq_zero_symm.mp
    rw [inner_sub_right, ← integral_inner (orbit_integrable U x)]
    have hi (g : D) : ⟪y, U.act g x⟫_ℂ = ⟪y, x⟫_ℂ := by
      exact (congrArg (fun z => ⟪z, U.act g x⟫_ℂ) (hy g).symm).trans
        ((U.act g).inner_map_map y x)
    simp [hi]

end Average

section Graph

variable {V E K : Type*} [Group K] (B : Set V)

/-- A variable at each vertex outside B. The remaining entries are identities. -/
def extend : ({v // v ∉ B} → K) →* (V → K) := by
  classical
  exact {
    toFun := fun g v => if h : v ∉ B then g ⟨v,h⟩ else 1
    map_one' := by ext v; split <;> simp
    map_mul' := by intro g h; ext v; by_cases hv : v ∈ B <;> simp [hv] }

theorem temporal_fixed (g : {v // v ∉ B} → K) (v : V) (hv : v ∈ B) :
    extend B g v = 1 := by simp [extend, hv]

theorem temporal_free (g : {v // v ∉ B} → K) (v : V) (hv : v ∉ B) :
    extend B g v = g ⟨v, hv⟩ := by simp [extend, hv]

variable [Fintype V] [Fintype E] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (s t : E → V)

/-- The inverse graph action used in the pullback. -/
def shift (g : {v // v ∉ B} → K) (x : E → K) : E → K :=
  linkAction s t (extend B g⁻¹) x

omit [Fintype V] in
theorem shift_preserves (g : {v // v ∉ B} → K) :
    MeasurePreserving (shift B s t g) (probabilityHaar (E → K)) (probabilityHaar (E → K)) :=
  (right_translate (fun e => (extend B g⁻¹ (t e))⁻¹)).comp
    (measurePreserving_mul_left _ (fun e => extend B g⁻¹ (s e)))

omit [Fintype V] [Fintype E] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace K] [BorelSpace K] in
theorem shift_continuous :
    Continuous (fun p : ({v // v ∉ B} → K) × (E → K) => shift B s t p.1 p.2) := by
  have he (v : V) : Continuous (fun g : {v // v ∉ B} → K => extend B g v) := by
    by_cases h : v ∈ B
    · simp_rw [temporal_fixed B _ v h]
      exact continuous_const
    · simp_rw [temporal_free B _ v h]
      exact continuous_apply _
  apply continuous_pi
  intro e
  simp only [shift, linkAction_apply]
  exact (((he (s e)).comp continuous_fst.inv).mul
    ((continuous_apply e).comp continuous_snd)).mul ((he (t e)).comp continuous_fst.inv).inv

/-- In particular the group need not be finite, abelian, or act freely. -/
def linkRep : Action ({v // v ∉ B} → K) (Lp ℂ 2 (probabilityHaar (E → K))) where
  act g := Lp.compMeasurePreservingₗᵢ ℂ _ (shift_preserves B s t g)
  one x := by
    have h : shift B s t (1 : {v // v ∉ B} → K) = id := by
      funext y
      simp [shift]
    change Lp.compMeasurePreserving _ (shift_preserves B s t 1) x = x
    simp [h]
  mul g h x := by
    have he : shift B s t (g * h) = shift B s t h ∘ shift B s t g := by
      funext y
      simp [shift, _root_.mul_inv_rev]
    change Lp.compMeasurePreserving _ (shift_preserves B s t (g*h)) x =
      Lp.compMeasurePreserving _ (shift_preserves B s t g)
        (Lp.compMeasurePreserving _ (shift_preserves B s t h) x)
    rw [← Lp.compMeasurePreserving_comp_apply]
    simp only [he]
  orbit x := by
    let F : C(({v // v ∉ B} → K) × (E → K), E → K) := ⟨_, shift_continuous B s t⟩
    exact (continuous_const (y := x)).compMeasurePreservingLp F.curry.continuous
      (shift_preserves B s t) (by norm_num)

/-- EQ-18 on graph links, with equality in L² and the indicated boundary choice. -/
theorem graph_projection (x : Lp ℂ 2 (probabilityHaar (E → K))) :
    (fixed (linkRep (K := K) B s t)).starProjection x =
      ∫ g, Lp.compMeasurePreserving _ (shift_preserves B s t g) x
        ∂probabilityHaar ({v // v ∉ B} → K) :=
  haar_projection _ x

end Graph

section Examples

open scoped Matrix.Norms.L2Operator

/-- Two concrete choices of compact link group. The SU(2) topology is the subspace
topology on matrices. Use the operator norm only to bound the unitary locus. -/
abbrev SU2 := ↥(Matrix.specialUnitaryGroup (Fin 2) ℂ)

local instance su2_topological : IsTopologicalGroup SU2 := by
  have inv : ContinuousInv SU2 := ⟨continuous_induced_rng.mpr continuous_subtypeVal.star⟩
  exact IsTopologicalGroup.mk

local instance su2_countable : SecondCountableTopology SU2 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  infer_instance

local instance su2_compact : CompactSpace SU2 := by
  let M := Matrix (Fin 2) (Fin 2) ℂ
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_sphere (0 : M) 1).of_isClosed_subset
  · have hd : IsClosed {m : M | m.det = 1} :=
      isClosed_eq continuous_id.matrix_det continuous_const
    exact isClosed_unitary.inter hd
  · intro m hm
    rw [Metric.mem_sphere, dist_zero_right]
    exact CStarRing.norm_of_mem_unitary (mem_specialUnitaryGroup_iff.mp hm).1

variable {V E : Type*} [Fintype V] [Fintype E] (B : Set V) (s t : E → V)

theorem circle_projection (x : Lp ℂ 2 (probabilityHaar (E → Circle))) :
    (fixed (linkRep (K := Circle) B s t)).starProjection x =
      ∫ g, (linkRep (K := Circle) B s t).act g x ∂probabilityHaar ({v // v ∉ B} → Circle) :=
  graph_projection B s t x

theorem su2_projection (x : Lp ℂ 2 (probabilityHaar (E → SU2))) :
    (fixed (linkRep (K := SU2) B s t)).starProjection x =
      ∫ g, (linkRep (K := SU2) B s t).act g x ∂probabilityHaar ({v // v ∉ B} → SU2) :=
  graph_projection B s t x

end Examples

section Trace

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι] [Fintype κ] (e : ι → H) (T : H →L[ℂ] H)

/-- A finite orthonormal family spanning a space containing the range of T.
No assumption on the action of T on the orthogonal complement is needed. -/
structure SupportsRange : Prop where
  orth : Orthonormal ℂ e
  expand : ∀ x, ∑ i, ⟪e i, T x⟫_ℂ • e i = T x

theorem basis_supports (W : Submodule ℂ H) (b : OrthonormalBasis ι ℂ W)
    (h : ∀ x, T x ∈ W) : SupportsRange (fun i => (b i : H)) T := by
  refine ⟨b.orthonormal.comp_linearIsometry W.subtypeₗᵢ, fun x => ?_⟩
  have he := b.sum_repr ⟨T x, h x⟩
  simp_rw [OrthonormalBasis.repr_apply_apply] at he
  exact (W.coe_sum _ _).symm.trans (congrArg W.subtype he)

/-- Matrix of pairings. For an orthonormal family this represents compression
to its span, even for an operator whose range is larger. -/
def block : Matrix ι ι ℂ := Matrix.of fun i j => ⟪e i, T (e j)⟫_ℂ

/-- Use with a supporting frame. The trace is taken on this finite subspace. -/
def frameTrace : ℂ := (block e T).trace

variable {e T}

/-- Enlarge a supporting frame. Expand the input on one side and the output
on the other, so the two traces differ only in summation order. -/
theorem frameTrace_enlarge (he : SupportsRange e T) (W : Submodule ℂ H)
    (b : OrthonormalBasis κ ℂ W) (hw : ∀ i, e i ∈ W) :
    frameTrace e T = frameTrace (fun j => (b j : H)) T := by
  have he' (i : ι) : ∑ j, ⟪(b j : H), e i⟫_ℂ • (b j : H) = e i := by
    have hex := b.sum_repr ⟨e i, hw i⟩
    simp_rw [OrthonormalBasis.repr_apply_apply] at hex
    exact (W.coe_sum _ _).symm.trans (congrArg W.subtype hex)
  calc
    _ = ∑ i, ∑ j, ⟪(b j : H), e i⟫_ℂ * ⟪e i, T (b j)⟫_ℂ := by
      change ∑ i, ⟪e i, T (e i)⟫_ℂ = _
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← congrArg T (he' i)]
      simp only [_root_.map_sum, map_smul, inner_sum, inner_smul_right]
    _ = _ := by
      rw [Finset.sum_comm]
      change _ = ∑ j, ⟪(b j : H), T (b j)⟫_ℂ
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← he.expand (b j)]
      simp only [inner_sum, inner_smul_right, mul_comm]

theorem frameTrace_independent {f : κ → H} (he : SupportsRange e T) (hf : SupportsRange f T) :
    frameTrace e T = frameTrace f T := by
  have de := FiniteDimensional.span_of_finite (K := ℂ) (Set.finite_range e)
  have df := FiniteDimensional.span_of_finite (K := ℂ) (Set.finite_range f)
  let W := Submodule.span ℂ (Set.range e) ⊔ Submodule.span ℂ (Set.range f)
  let b := stdOrthonormalBasis ℂ W
  exact (frameTrace_enlarge he W b fun i =>
    Submodule.mem_sup_left (Submodule.subset_span (Set.mem_range_self i))).trans
      (frameTrace_enlarge hf W b fun j =>
        Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self j))).symm

theorem supports_comp (h : SupportsRange e T) (A : H →L[ℂ] H) :
    SupportsRange e (T * A) := ⟨h.orth, fun x => h.expand (A x)⟩

theorem supports_power (h : SupportsRange e T) {n : ℕ} (hn : 0 < n) :
    SupportsRange e (T ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ']
  exact supports_comp h _

theorem block_mul (A : H →L[ℂ] H) (h : SupportsRange e T) :
    block e (A * T) = block e A * block e T := by
  ext i j
  rw [Matrix.mul_apply]
  change ⟪e i, A (T (e j))⟫_ℂ = _
  conv_lhs => rw [← h.expand (e j)]
  simp only [_root_.map_sum, map_smul, inner_sum, inner_smul_right, block, of_apply, mul_comm]

variable [DecidableEq ι]

theorem block_pow (h : SupportsRange e T) (n : ℕ) :
    block e (T ^ n) = block e T ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    ext i j
    exact (orthonormal_iff_ite.mp h.orth i j).trans Matrix.one_apply.symm
  | succ n ih => rw [pow_succ, block_mul _ h, ih, pow_succ]

end Trace

section Temporal

variable {D H ι : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] (U : Action D H) {e : ι → H} {T : H →L[ℂ] H}

def Equivariant (A : H →L[ℂ] H) : Prop :=
  ∀ g, Commute A (U.act g).toContinuousLinearMap

theorem commute_average (h : Equivariant U T) : Commute T (fixed U).starProjection := by
  show T * _ = _ * T
  ext x
  rw [mul_apply_eq_comp, mul_apply_eq_comp, haar_projection,
    haar_projection, ← T.integral_comp_comm (orbit_integrable U x)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g =>
    DFunLike.congr_fun (h g).eq x)

/-- A projector at every time slice equals a single insertion for positive powers. -/
theorem insert_each_step (h : Equivariant U T) (n : ℕ) :
    (T * (fixed U).starProjection) ^ (n + 1) = T ^ (n + 1) * (fixed U).starProjection := by
  have hp : IsIdempotentElem (fixed U).starProjection := by
    show (fixed U).starProjection * (fixed U).starProjection = _
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr ((fixed U).orthogonalProjectionOnto x).property
  rw [(commute_average U h).mul_pow, hp.pow_succ_eq]

/-- Iterated probability Haar integral of F at the ordered product, starting at g.
The recursion uses Lean’s total integral. In the trace application the first
integrand is a finite sum of continuous coefficients on a compact group.
Its left translates are continuous too. Subsequent integrands are constant. -/
def slices (F : D → ℂ) : ℕ → D → ℂ
  | 0, g => F g
  | n + 1, g => ∫ h, slices F n (g * h) ∂probabilityHaar D

theorem slices_succ (F : D → ℂ) (n : ℕ) (g : D) :
    slices F (n + 1) g = ∫ h, F h ∂probabilityHaar D := by
  induction n generalizing g with
  | zero => exact integral_mul_left_eq_self F g
  | succ n ih =>
    rw [slices]
    simp_rw [ih]
    simp

omit [CompleteSpace H] [Fintype ι] in
theorem integrable_trace (a : ι → H) (A : H →L[ℂ] H) (i : ι) :
    Integrable (fun g => ⟪a i, A (U.act g (a i))⟫_ℂ) (probabilityHaar D) :=
  (continuous_const.inner (A.continuous.comp (U.orbit (a i)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- EQ-19, finite-rank operator version. Each iteration integrates over an independent
copy of D. For linkRep these are precisely the unfrozen vertices. Cyclic closure is
the trace, so no pointwise kernel or delta distribution is needed. -/
theorem trace_average (n : ℕ) :
    frameTrace e (T ^ (n + 1) * (fixed U).starProjection) =
      slices (fun g => frameTrace e (T ^ (n + 1) * (U.act g).toContinuousLinearMap))
        (n + 1) 1 := by
  rw [slices_succ]
  let A := T ^ (n + 1)
  change ∑ i, ⟪e i, A ((fixed U).starProjection (e i))⟫_ℂ =
    ∫ g, ∑ i, ⟪e i, A (U.act g (e i))⟫_ℂ ∂probabilityHaar D
  rw [integral_finsetSum _ (fun i _ => integrable_trace U e A i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [haar_projection, integral_inner (A.integrable_comp (orbit_integrable U (e i))),
    A.integral_comp_comm (orbit_integrable U (e i))]

/-- The frame for the left side may differ from the one inside the integral. -/
theorem temporal_trace {κ : Type*} [Fintype κ] {f : κ → H}
    (h : SupportsRange e T) (hf : SupportsRange f T) (ht : Equivariant U T) (n : ℕ) :
    frameTrace e ((T * (fixed U).starProjection) ^ (n + 1)) =
      slices (fun g => frameTrace f (T ^ (n + 1) * (U.act g).toContinuousLinearMap))
        (n + 1) 1 := by
  rw [insert_each_step U ht, ← trace_average]
  exact frameTrace_independent (supports_comp (supports_power h (Nat.succ_pos n)) _)
    (supports_comp (supports_power hf (Nat.succ_pos n)) _)

end Temporal

section Ratios

open scoped ComplexOrder

variable {D H ι : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  [CompactSpace D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι] [DecidableEq ι] (U : Action D H) {e : ι → H} {T : H →L[ℂ] H}

/-- The observable is the fraction of the transfer trace retained by the projector,
as in T001-136 and T001-144. Only positive powers matter. A subsequence of zeros
in the denominator cannot be treated as a sequence of measured zero ratios. -/
def HasFraction (a : ι → H) (A : H →L[ℂ] H) (L : ℂ) : Prop :=
  (∀ᶠ n in atTop, frameTrace a (A ^ (n : ℕ)) ≠ 0) ∧
  Tendsto (fun n : ℕ => frameTrace a (A ^ n * (fixed U).starProjection) /
    frameTrace a (A ^ n)) atTop (𝓝 L)

omit [Fintype ι] [DecidableEq ι] [IsTopologicalGroup D] [CompactSpace D]
  [MeasurableSpace D] [BorelSpace D] in
theorem block_hermitian (a : ι → H) : (block a (fixed U).starProjection).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  exact (inner_conj_symm ((fixed U).starProjection (a i)) (a j)).trans
    ((fixed U).inner_starProjection_left_eq_right _ _)

/-- Exact transfer to a finite matrix for every equivariant finite-rank operator.
The compression of the projector is Hermitian even if the chosen larger support
is not itself invariant. -/
theorem fraction_iff (h : SupportsRange e T) (ht : Equivariant U T) (L : ℂ) :
    HasFraction U e T L ↔
      GenuineConverges (block e (fixed U).starProjection) (block e T) L := by
  have hd (n : ℕ) : frameTrace e (T ^ n) = (block e T ^ n).trace := by
    rw [frameTrace, block_pow h]
  have hr : (fun n : ℕ => frameTrace e (T ^ n * (fixed U).starProjection) /
      frameTrace e (T ^ n)) =ᶠ[atTop]
      traceRatio (block e (fixed U).starProjection) (block e T) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [hd, ((commute_average U ht).pow_left n).eq, frameTrace,
      block_mul _ (supports_power h hn), block_pow h, traceRatio]
  unfold HasFraction GenuineConverges
  rw [tendsto_congr' hr]
  simp only [hd]

/-- Hermitian transfer, including ties at opposite signs. The largest modulus with
unequal positive and negative multiplicities controls the odd denominator.
There the signed weight must equal the top average times the signed multiplicity.
At larger moduli it must vanish. If all multiplicities balance, no genuine limit exists. -/
theorem hermitian_fraction_iff (h : SupportsRange e T) (ht : Equivariant U T)
    (hs : (block e T).IsHermitian) {ρ L : ℝ} (hρ : 0 < ρ)
    (hle : ∀ i, |hs.eigenvalues i| ≤ ρ) (hex : ∃ i, |hs.eigenvalues i| = ρ) :
    HasFraction U e T L ↔
      ∃ r₁ > 0, oddMass hs.eigenvalues (fun _ => 1) r₁ ≠ 0 ∧
        (∀ r > r₁, oddMass hs.eigenvalues (fun _ => 1) r = 0) ∧
        L = topRatio hs.eigenvalues (weight hs (block e (fixed U).starProjection)) ρ ∧
        ∀ r ≥ r₁, oddMass hs.eigenvalues (weight hs (block e (fixed U).starProjection)) r =
          topRatio hs.eigenvalues (weight hs (block e (fixed U).starProjection)) ρ *
            oddMass hs.eigenvalues (fun _ => 1) r :=
  (fraction_iff U h ht L).trans (genuine_converges_iff hs (block_hermitian U e) hρ hle hex)

/-- A positive semidefinite compression with positive top eigenvalue has nonzero
power traces. The limit averages over the whole top eigenspace with multiplicity. -/
theorem positive_fraction (h : SupportsRange e T) (ht : Equivariant U T)
    (hp : (block e T).PosSemidef) {ρ : ℝ} (hρ : 0 < ρ)
    (hle : ∀ i, |hp.isHermitian.eigenvalues i| ≤ ρ)
    (hex : ∃ i, |hp.isHermitian.eigenvalues i| = ρ) :
    HasFraction U e T (topRatio hp.isHermitian.eigenvalues
      (weight hp.isHermitian (block e (fixed U).starProjection)) ρ) := by
  rw [fraction_iff U h ht]
  refine ⟨Eventually.of_forall fun n => ?_,
    ratio_posSemidef hp.isHermitian hp (block_hermitian U e) hρ hle hex⟩
  rw [trace_weights_one hp.isHermitian, Ne, Complex.ofReal_eq_zero]
  obtain ⟨i, hi⟩ := hex
  rw [abs_of_nonneg (hp.eigenvalues_nonneg i)] at hi
  apply ne_of_gt
  unfold powerSum
  refine Finset.sum_pos' (fun j _ => mul_nonneg zero_le_one
    (pow_nonneg (hp.eigenvalues_nonneg j) n)) ⟨i, Finset.mem_univ _, ?_⟩
  rw [hi, one_mul]
  exact pow_pos hρ n

omit [DecidableEq ι] [IsTopologicalGroup D] [CompactSpace D] [MeasurableSpace D]
  [BorelSpace D] in
theorem zero_no_fraction (a : ι → H) (L : ℂ) : ¬ HasFraction U a 0 L := by
  intro h
  obtain ⟨n, hn, hpos⟩ := (h.1.and (eventually_gt_atTop 0)).exists
  apply hn
  simp [zero_pow hpos.ne', frameTrace, Matrix.trace, block]

theorem balanced_no_fraction (h : SupportsRange e T) (ht : Equivariant U T)
    (hs : (block e T).IsHermitian)
    (hz : ∀ r > 0, oddMass hs.eigenvalues (fun _ => 1) r = 0) (L : ℂ) :
    ¬ HasFraction U e T L :=
  fun hc => symmetric_no_genuine_convergence hs hz _ L ((fraction_iff U h ht L).mp hc)

/-- Damped finite spectral evolution, allowing degeneracy of the lowest energy. -/
theorem damped_fraction [Nonempty ι] (h : SupportsRange e T) (ht : Equivariant U T)
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) {dt ε E₀ : ℝ} (hd : 0 < dt) (hε : 0 < ε)
    (he : block e T = wickOp ha dt ε)
    (hmin : ∀ i, E₀ ≤ ha.eigenvalues i) (hex : ∃ i, ha.eigenvalues i = E₀) :
    HasFraction U e T ((∑ i with ha.eigenvalues i = E₀,
      cWeight ha (block e (fixed U).starProjection) i) /
      ((Finset.univ.filter fun i => ha.eigenvalues i = E₀).card : ℂ)) := by
  rw [fraction_iff U h ht, he]
  exact wick_converges ha _ hd hε hmin hex

/-- At zero damping, group by coincident phases, including possible aliasing. -/
theorem undamped_fraction_iff [Nonempty ι] (h : SupportsRange e T) (ht : Equivariant U T)
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (dt : ℝ) (he : block e T = wickOp ha dt 0)
    (L : ℂ) :
    HasFraction U e T L ↔
      (∀ᶠ n in atTop, frameTrace e (T ^ (n : ℕ)) ≠ 0) ∧
        L = (block e (fixed U).starProjection).trace / (Fintype.card ι : ℂ) ∧
        ∀ w : ℂ, ∑ i with Complex.exp ((-Complex.I * (dt : ℂ)) *
          (ha.eigenvalues i : ℂ)) = w, cWeight ha (block e (fixed U).starProjection) i =
            L * ((Finset.univ.filter fun i =>
              Complex.exp ((-Complex.I * (dt : ℂ)) * (ha.eigenvalues i : ℂ)) = w).card : ℂ) := by
  rw [fraction_iff U h ht, he, unitary_genuine_converges_iff]
  simp only [frameTrace, block_pow h, he]

end Ratios

/-!
## Scope of the finite results

* T001-113's trivial-character projection, commutation, repeated insertion and
  temporal integration survive. Haar probability replaces the uniform count.
  Orbit counts, sums over configurations and the regular-character dimension
  formula use finiteness. We make no assertion about traces of the bare projector.
* T001-144's matrix criteria apply on a finite supporting space by `fraction_iff`.
  No finite gauge-group order is needed. A compression to an enlarged support
  need not be idempotent, so bounds requiring a matrix projection need a
  subspace reducing the projector. The finite permutation positivity and orbit-rank arguments
  do not follow from compactness. Equivariance alone imposes no positivity
  or damping. For example, a trivial action on a two-dimensional space allows the
  balanced two-level spectrum 1 and −1 whose odd traces vanish.
* These are finite-rank results. No general trace-class limit, momentum
  integration, continuum evolution or construction of a field measure is claimed.
-/

def graph_projection_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_170.graph_projection"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 131
    lineEnd := 134
    latexLabel := some "eq:gauge:invariance:projector"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def temporal_trace_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_170.temporal_trace"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def positive_fraction_provenance : ProvenanceRecord :=
  { temporal_trace_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_170.positive_fraction" }


end LeanHEP.Topics.StrongCP.Extensions.T001_170
