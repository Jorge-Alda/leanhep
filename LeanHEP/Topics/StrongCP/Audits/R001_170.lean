/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_170

/-!
# Adversarial Audit Witness for `R001-170` (Review of `T001-170`)

Non-vacuity, non-degeneracy, and boundary-case witnesses for
`LeanHEP.Topics.StrongCP.Extensions.T001_170` on the concrete 2-vertex, 1-edge graph
(`V = Fin 2`, `E = Unit`, `s () = 0`, `t () = 1`) with compact link groups `Circle` (`U(1)`)
and `SU2` (`SU(2)`):

1. On the infinite-dimensional Hilbert space `L²(Unit → Circle)` with boundary `B = {0}`
   (vertex `0` frozen, vertex `1` free):
   - Exhibits two explicit orthonormal vectors `e0` (constant `1`) and `e1` (link character
     `x ↦ (x () : ℂ)`) in `Lp ℂ 2 (probabilityHaar (Unit → Circle))`.
   - Proves `circle_projection` fixes `e0` (`P e0 = e0 ≠ 0`) and annihilates `e1`
     (`P e1 = 0` with `e1 ≠ 0`), whereas for `B = Set.univ` the projector fixes `e1`.
   - Constructs a concrete family of finite-rank equivariant transfer operators
     `diagOp a0 a1` satisfying `SupportsRange ![e0, e1] (diagOp a0 a1)` and
     `Equivariant circleRep (diagOp a0 a1)` with `block ![e0, e1] (diagOp a0 a1) = diag(a0, a1)`
     and `block ![e0, e1] P = diag(1, 0)`.
   - Instantiates `temporal_trace`, proves direct `HasFraction` witnesses matching the
     `positive_fraction` regime (`a0 = 2, a1 = 1` gives limit `1`; `a0 = 1, a1 = 1` gives
     limit `1/2`) and the `balanced_no_fraction` regime (`a0 = 1, a1 = -1` fails `HasFraction`
     for every `L : ℂ`), and contrasts damped Wick evolution (`ε > 0`, `dt = π`,
     `A = diag(0, 1)` with `block = wickOp ha π ε` → limit `1`) against undamped unitary
     evolution (`ε = 0`, `dt = π` → `block frame (diagOp 1 (-1)) = wickOp ha π 0` and
     `diagOp 1 (-1)` fails `HasFraction` for every `L : ℂ`).
2. On `L²(Unit → SU2)` with `B = {0}`:
   - Exhibits `v0` (constant `1`, fixed by `graph_projection` and nonzero) and `v1`
     (matrix entry `(0, 0)`, nonzero in `L²` yet annihilated by `graph_projection` via
     `-I ∈ SU(2)`), proving non-degeneracy of the non-abelian `SU(2)` Haar projector.

Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter Topology Matrix
open scoped InnerProductSpace ComplexConjugate
open LeanHEP.Topics.StrongCP.Extensions.T001_113
open LeanHEP.Topics.StrongCP.Extensions.T001_136
open LeanHEP.Topics.StrongCP.Extensions.T001_144
open LeanHEP.Topics.StrongCP.Extensions.T001_170

namespace LeanHEP.Topics.StrongCP.Audits.R001_170

/-- Source vertex `0` of the single edge `() : Unit`. -/
def src : Unit → Fin 2 := fun _ => 0

/-- Target vertex `1` of the single edge `() : Unit`. -/
def tgt : Unit → Fin 2 := fun _ => 1

/-- Boundary vertex set `B = {0}` freezing vertex `0` and leaving vertex `1` free. -/
def bdy : Set (Fin 2) := {0}

/-- The free vertex `1 ∉ {0}`. -/
def freeV : {v : Fin 2 // v ∉ bdy} := ⟨1, by simp [bdy]⟩

/-- Polymorphic eigenfunction rule for `linkRep.act` on `ContinuousMap.toLp`, keeping `Lp.ext`
and `Lp.coeFn_compMeasurePreserving` generic over `K` to avoid concrete-group `whnf` blowup. -/
lemma linkRep_act_toLp_smul {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (g : {v : Fin 2 // v ∉ bdy} → K) (c : ℂ) (f : C(Unit → K, ℂ))
    (hfh : ∀ x, f (shift bdy src tgt g x) = c * f x) :
    (linkRep (K := K) bdy src tgt).act g
      (ContinuousMap.toLp 2 (probabilityHaar (Unit → K)) ℂ f) =
    c • ContinuousMap.toLp 2 (probabilityHaar (Unit → K)) ℂ f := by
  apply Lp.ext
  have hcomp : (((linkRep (K := K) bdy src tgt).act g
      (ContinuousMap.toLp 2 (probabilityHaar (Unit → K)) ℂ f) :
        Lp ℂ 2 (probabilityHaar (Unit → K))) : (Unit → K) → ℂ) =ᵐ[probabilityHaar (Unit → K)]
      ((ContinuousMap.toLp 2 (probabilityHaar (Unit → K)) ℂ f : (Unit → K) → ℂ) ∘ shift bdy src tgt g) :=
    Lp.coeFn_compMeasurePreserving _ (shift_preserves (K := K) bdy src tgt g)
  have hf := ContinuousMap.coeFn_toLp (μ := probabilityHaar (Unit → K)) (p := 2) (𝕜 := ℂ) f
  have hfs := (shift_preserves (K := K) bdy src tgt g).quasiMeasurePreserving.ae_eq_comp hf
  have hsmul := Lp.coeFn_smul c (ContinuousMap.toLp 2 (probabilityHaar (Unit → K)) ℂ f)
  filter_upwards [hcomp, hfs, hsmul, hf] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3]
  change f (shift bdy src tgt g x) =
    c * (ContinuousMap.toLp 2 (probabilityHaar (Unit → K)) ℂ f : (Unit → K) → ℂ) x
  rw [hfh x, hx4]

section CircleWitness

/-- The `L²` Hilbert space on `Unit → Circle` with normalized Haar measure. -/
abbrev CircleH := Lp ℂ 2 (probabilityHaar (Unit → Circle))

/-- The graph Koopman action of free vertex `1` on `CircleH`. -/
def circleRep : Action ({v : Fin 2 // v ∉ bdy} → Circle) CircleH :=
  linkRep (K := Circle) bdy src tgt

/-- Continuous constant-`1` function on `Unit → Circle`. -/
def constOneCMap : C(Unit → Circle, ℂ) := ⟨fun _ => 1, continuous_const⟩

/-- Continuous fundamental character `x ↦ (x () : ℂ)` on `Unit → Circle`. -/
def charOneCMap : C(Unit → Circle, ℂ) :=
  ⟨fun x => (x () : ℂ), continuous_subtypeVal.comp (continuous_apply ())⟩

/-- Constant `1` vector in `CircleH`. -/
def e0 : CircleH :=
  ContinuousMap.toLp 2 (probabilityHaar (Unit → Circle)) ℂ constOneCMap

/-- Fundamental character vector in `CircleH`. -/
def e1 : CircleH :=
  ContinuousMap.toLp 2 (probabilityHaar (Unit → Circle)) ℂ charOneCMap

/-- Two-vector frame `![e0, e1]` in `CircleH`. -/
def frame : Fin 2 → CircleH := ![e0, e1]

/-- The antipodal element `-1` in `Circle`. -/
def negOneCircle : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by norm_num)⟩

lemma negOneCircle_mul_coe (z : Circle) : ((negOneCircle * z : Circle) : ℂ) = -(z : ℂ) := by
  change (negOneCircle : ℂ) * (z : ℂ) = -(z : ℂ)
  simp [negOneCircle]

lemma integral_charOne_eq_zero :
    ∫ x : Unit → Circle, (x () : ℂ) ∂probabilityHaar (Unit → Circle) = 0 := by
  let g0 : Unit → Circle := fun _ => negOneCircle
  have hinv := integral_mul_left_eq_self (μ := probabilityHaar (Unit → Circle))
    (fun x : Unit → Circle => (x () : ℂ)) g0
  have hneg : (∫ x : Unit → Circle, ((g0 * x) () : ℂ) ∂probabilityHaar (Unit → Circle)) =
      -(∫ x : Unit → Circle, (x () : ℂ) ∂probabilityHaar (Unit → Circle)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact negOneCircle_mul_coe (x ())
  rw [hneg] at hinv
  have h2 : (2 : ℂ) * (∫ x : Unit → Circle, (x () : ℂ) ∂probabilityHaar (Unit → Circle)) = 0 := by
    linear_combination -hinv
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma integral_freeVertex_eq_zero :
    ∫ g : {v : Fin 2 // v ∉ bdy} → Circle, (g freeV : ℂ)
      ∂probabilityHaar ({v : Fin 2 // v ∉ bdy} → Circle) = 0 := by
  let g0 : {v : Fin 2 // v ∉ bdy} → Circle := fun _ => negOneCircle
  have hinv := integral_mul_left_eq_self
    (μ := probabilityHaar ({v : Fin 2 // v ∉ bdy} → Circle))
    (fun g : {v : Fin 2 // v ∉ bdy} → Circle => (g freeV : ℂ)) g0
  have hneg : (∫ g : {v : Fin 2 // v ∉ bdy} → Circle, ((g0 * g) freeV : ℂ)
        ∂probabilityHaar ({v : Fin 2 // v ∉ bdy} → Circle)) =
      -(∫ g : {v : Fin 2 // v ∉ bdy} → Circle, (g freeV : ℂ)
        ∂probabilityHaar ({v : Fin 2 // v ∉ bdy} → Circle)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    exact negOneCircle_mul_coe (g freeV)
  rw [hneg] at hinv
  have h2 : (2 : ℂ) * (∫ g : {v : Fin 2 // v ∉ bdy} → Circle, (g freeV : ℂ)
        ∂probabilityHaar ({v : Fin 2 // v ∉ bdy} → Circle)) = 0 := by
    linear_combination -hinv
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma inner_e0_e0 : ⟪e0, e0⟫_ℂ = 1 := by
  rw [L2.inner_def]
  have hcongr : (fun x => ⟪(e0 : (Unit → Circle) → ℂ) x, (e0 : (Unit → Circle) → ℂ) x⟫_ℂ) =ᵐ[probabilityHaar (Unit → Circle)]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [ContinuousMap.coeFn_toLp (μ := probabilityHaar (Unit → Circle)) (p := 2) (𝕜 := ℂ) constOneCMap] with x hx
    rw [show (e0 : (Unit → Circle) → ℂ) x = 1 from hx]
    simp only [RCLike.inner_apply, map_one, mul_one]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

lemma inner_e1_e1 : ⟪e1, e1⟫_ℂ = 1 := by
  rw [L2.inner_def]
  have hcongr : (fun x => ⟪(e1 : (Unit → Circle) → ℂ) x, (e1 : (Unit → Circle) → ℂ) x⟫_ℂ) =ᵐ[probabilityHaar (Unit → Circle)]
      (fun _ => (1 : ℂ)) := by
    filter_upwards [ContinuousMap.coeFn_toLp (μ := probabilityHaar (Unit → Circle)) (p := 2) (𝕜 := ℂ) charOneCMap] with x hx
    rw [show (e1 : (Unit → Circle) → ℂ) x = (x () : ℂ) from hx]
    rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow,
      Complex.ofReal_one]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

lemma inner_e0_e1 : ⟪e0, e1⟫_ℂ = 0 := by
  rw [L2.inner_def]
  have hcongr : (fun x => ⟪(e0 : (Unit → Circle) → ℂ) x, (e1 : (Unit → Circle) → ℂ) x⟫_ℂ) =ᵐ[probabilityHaar (Unit → Circle)]
      (fun x => (x () : ℂ)) := by
    filter_upwards
      [ContinuousMap.coeFn_toLp (μ := probabilityHaar (Unit → Circle)) (p := 2) (𝕜 := ℂ) constOneCMap,
       ContinuousMap.coeFn_toLp (μ := probabilityHaar (Unit → Circle)) (p := 2) (𝕜 := ℂ) charOneCMap] with x hx0 hx1
    rw [show (e0 : (Unit → Circle) → ℂ) x = 1 from hx0,
      show (e1 : (Unit → Circle) → ℂ) x = (x () : ℂ) from hx1]
    simp only [RCLike.inner_apply, map_one, mul_one]
  rw [integral_congr_ae hcongr]
  exact integral_charOne_eq_zero

lemma inner_e1_e0 : ⟪e1, e0⟫_ℂ = 0 := by
  rw [← inner_conj_symm, inner_e0_e1, map_zero]

lemma frame_orthonormal : Orthonormal ℂ frame := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [frame] using inner_e0_e0
  · simpa [frame] using inner_e0_e1
  · simpa [frame] using inner_e1_e0
  · simpa [frame] using inner_e1_e1

lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have h1 := inner_e0_e0
  rw [h, inner_zero_left] at h1
  exact zero_ne_one h1

lemma e1_ne_zero : e1 ≠ 0 := by
  intro h
  have h1 := inner_e1_e1
  rw [h, inner_zero_left] at h1
  exact zero_ne_one h1

lemma shift_bdy_apply (g : {v : Fin 2 // v ∉ bdy} → Circle) (x : Unit → Circle) :
    shift bdy src tgt g x () = x () * g freeV := by
  have h0 : (0 : Fin 2) ∈ bdy := by simp [bdy]
  have h1 : (1 : Fin 2) ∉ bdy := by simp [bdy]
  simp only [shift, linkAction_apply, src, tgt, temporal_fixed bdy _ 0 h0,
    temporal_free bdy _ 1 h1, one_mul, Pi.inv_apply, inv_inv]
  rfl

lemma circleRep_act_e0 (g : {v : Fin 2 // v ∉ bdy} → Circle) :
    circleRep.act g e0 = e0 := by
  have h := linkRep_act_toLp_smul (K := Circle) g (1 : ℂ) constOneCMap (fun _ => by
    simp [constOneCMap])
  rw [one_smul] at h
  exact h

lemma circleRep_act_e1 (g : {v : Fin 2 // v ∉ bdy} → Circle) :
    circleRep.act g e1 = (g freeV : ℂ) • e1 :=
  linkRep_act_toLp_smul (K := Circle) g (g freeV : ℂ) charOneCMap (fun x => by
    change ((shift bdy src tgt g x) () : ℂ) = (g freeV : ℂ) * (x () : ℂ)
    rw [shift_bdy_apply]
    change (x () : ℂ) * (g freeV : ℂ) = (g freeV : ℂ) * (x () : ℂ)
    ring)

/-- Non-degeneracy of `circle_projection` on `L²(Unit → Circle)` with `B = {0}`:
`P e0 = e0 ≠ 0`, `P e1 = 0` with `e1 ≠ 0`, whereas with `B = Set.univ` the projector fixes `e1`. -/
theorem witness_circle_projection_nontrivial :
    (fixed circleRep).starProjection e0 = e0 ∧
    (fixed circleRep).starProjection e1 = 0 ∧
    e0 ≠ 0 ∧ e1 ≠ 0 ∧
    (fixed (linkRep (K := Circle) Set.univ src tgt)).starProjection e1 = e1 := by
  refine ⟨?_, ?_, e0_ne_zero, e1_ne_zero, ?_⟩
  · exact Submodule.starProjection_eq_self_iff.mpr fun g => circleRep_act_e0 g
  · change (fixed (linkRep (K := Circle) bdy src tgt)).starProjection e1 = 0
    rw [circle_projection bdy src tgt e1]
    have hrew : (fun g => (linkRep (K := Circle) bdy src tgt).act g e1) =
        (fun g => (g freeV : ℂ) • e1) := funext circleRep_act_e1
    rw [hrew, integral_smul_const, integral_freeVertex_eq_zero, zero_smul]
  · refine Submodule.starProjection_eq_self_iff.mpr fun g => ?_
    have hg : g = 1 := by
      funext ⟨v, hv⟩
      exact (hv (Set.mem_univ v)).elim
    rw [hg]
    exact (linkRep (K := Circle) Set.univ src tgt).one e1

/-- Concrete rank-≤-2 equivariant operator on the infinite-dimensional space `CircleH`:
`diagOp a0 a1 x = (a0 * ⟪e0, x⟫) • e0 + (a1 * ⟪e1, x⟫) • e1`. -/
def diagOp (a0 a1 : ℂ) : CircleH →L[ℂ] CircleH :=
  (innerSL ℂ e0).smulRight (a0 • e0) + (innerSL ℂ e1).smulRight (a1 • e1)

lemma diagOp_apply (a0 a1 : ℂ) (x : CircleH) :
    diagOp a0 a1 x = (a0 * ⟪e0, x⟫_ℂ) • e0 + (a1 * ⟪e1, x⟫_ℂ) • e1 := by
  simp only [diagOp, add_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_smul, mul_comm]

lemma diagOp_e0 (a0 a1 : ℂ) : diagOp a0 a1 e0 = a0 • e0 := by
  rw [diagOp_apply, inner_e0_e0, inner_e1_e0]
  simp

lemma diagOp_e1 (a0 a1 : ℂ) : diagOp a0 a1 e1 = a1 • e1 := by
  rw [diagOp_apply, inner_e0_e1, inner_e1_e1]
  simp

lemma diagOp_supports (a0 a1 : ℂ) : SupportsRange frame (diagOp a0 a1) := by
  refine ⟨frame_orthonormal, fun x => ?_⟩
  rw [Fin.sum_univ_two, frame]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, diagOp_apply,
    inner_add_right, inner_smul_right, inner_e0_e0, inner_e1_e1, inner_e0_e1, inner_e1_e0,
    mul_one, mul_zero, add_zero, zero_add]

lemma diagOp_equivariant (a0 a1 : ℂ) : Equivariant circleRep (diagOp a0 a1) := by
  intro g
  show diagOp a0 a1 * (circleRep.act g).toContinuousLinearMap =
    (circleRep.act g).toContinuousLinearMap * diagOp a0 a1
  apply ContinuousLinearMap.ext
  intro x
  change diagOp a0 a1 (circleRep.act g x) = circleRep.act g (diagOp a0 a1 x)
  simp only [diagOp_apply, map_add, map_smul, circleRep_act_e0, circleRep_act_e1, smul_smul]
  have h0 : ⟪e0, circleRep.act g x⟫_ℂ = ⟪e0, x⟫_ℂ := by
    calc ⟪e0, circleRep.act g x⟫_ℂ
        = ⟪circleRep.act g e0, circleRep.act g x⟫_ℂ := by rw [circleRep_act_e0]
      _ = ⟪e0, x⟫_ℂ := (circleRep.act g).inner_map_map e0 x
  have h1 : ⟪e1, circleRep.act g x⟫_ℂ = (g freeV : ℂ) * ⟪e1, x⟫_ℂ := by
    have hiso : ⟪(g freeV : ℂ) • e1, circleRep.act g x⟫_ℂ = ⟪e1, x⟫_ℂ := by
      rw [← circleRep_act_e1 g, (circleRep.act g).inner_map_map]
    rw [inner_smul_left] at hiso
    have hunit : (g freeV : ℂ) * (starRingEnd ℂ) (g freeV : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, Complex.ofReal_one]
    calc ⟪e1, circleRep.act g x⟫_ℂ
        = ((g freeV : ℂ) * (starRingEnd ℂ) (g freeV : ℂ)) * ⟪e1, circleRep.act g x⟫_ℂ := by
            rw [hunit, one_mul]
      _ = (g freeV : ℂ) * ((starRingEnd ℂ) (g freeV : ℂ) * ⟪e1, circleRep.act g x⟫_ℂ) := by ring
      _ = (g freeV : ℂ) * ⟪e1, x⟫_ℂ := by rw [hiso]
  rw [h0, h1]
  have hcoeff : a1 * ((g freeV : ℂ) * ⟪e1, x⟫_ℂ) = (a1 * ⟪e1, x⟫_ℂ) * (g freeV : ℂ) := by ring
  rw [hcoeff]

lemma block_diagOp (a0 a1 : ℂ) : block frame (diagOp a0 a1) = Matrix.diagonal ![a0, a1] := by
  ext i j
  fin_cases i <;> fin_cases j
  · change ⟪e0, diagOp a0 a1 e0⟫_ℂ = a0
    rw [diagOp_e0, inner_smul_right, inner_e0_e0, mul_one]
  · change ⟪e0, diagOp a0 a1 e1⟫_ℂ = 0
    rw [diagOp_e1, inner_smul_right, inner_e0_e1, mul_zero]
  · change ⟪e1, diagOp a0 a1 e0⟫_ℂ = 0
    rw [diagOp_e0, inner_smul_right, inner_e1_e0, mul_zero]
  · change ⟪e1, diagOp a0 a1 e1⟫_ℂ = a1
    rw [diagOp_e1, inner_smul_right, inner_e1_e1, mul_one]

lemma block_circleProj :
    block frame (fixed circleRep).starProjection = Matrix.diagonal ![(1 : ℂ), 0] := by
  have hP0 := witness_circle_projection_nontrivial.1
  have hP1 := witness_circle_projection_nontrivial.2.1
  ext i j
  fin_cases i <;> fin_cases j
  · change ⟪e0, (fixed circleRep).starProjection e0⟫_ℂ = 1
    rw [hP0, inner_e0_e0]
  · change ⟪e0, (fixed circleRep).starProjection e1⟫_ℂ = 0
    rw [hP1, inner_zero_right]
  · change ⟪e1, (fixed circleRep).starProjection e0⟫_ℂ = 0
    rw [hP0, inner_e1_e0]
  · change ⟪e1, (fixed circleRep).starProjection e1⟫_ℂ = 0
    rw [hP1, inner_zero_right]

/-- Concrete instantiation of `temporal_trace` on `L²(Unit → Circle)`:
for any `a0, a1 : ℂ` and `n : ℕ`, the `(n+1)`-slice iterated Haar integral equals `a0^(n+1)`. -/
theorem witness_temporal_trace (a0 a1 : ℂ) (n : ℕ) :
    slices (fun g => frameTrace frame
        ((diagOp a0 a1) ^ (n + 1) * (circleRep.act g).toContinuousLinearMap)) (n + 1) 1 =
      a0 ^ (n + 1) := by
  rw [← temporal_trace circleRep (diagOp_supports a0 a1) (diagOp_supports a0 a1)
    (diagOp_equivariant a0 a1) n]
  rw [insert_each_step circleRep (diagOp_equivariant a0 a1) n,
    ((commute_average circleRep (diagOp_equivariant a0 a1)).pow_left (n + 1)).eq,
    frameTrace, block_mul _ (supports_power (diagOp_supports a0 a1) (Nat.succ_pos n)),
    block_pow (diagOp_supports a0 a1), block_circleProj, block_diagOp]
  rw [Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp

/-- Direct `HasFraction` witnesses on `CircleH` matching the `positive_fraction` regime
(with diagonal positive-semidefinite blocks `diag(2, 1)` and `diag(1, 1)` by `block_diagOp`):
- `diagOp 2 1` (unique dominant invariant mode) has `HasFraction` limit `1`;
- `diagOp 1 1` (degenerate top eigenspace) has `HasFraction` limit `1 / 2`. -/
theorem witness_positive_fraction :
    HasFraction circleRep frame (diagOp 2 1) 1 ∧
    HasFraction circleRep frame (diagOp 1 1) (1 / 2) := by
  constructor
  · have htr : ∀ n : ℕ, frameTrace frame ((diagOp 2 1) ^ n) = (2 : ℂ) ^ n + 1 := by
      intro n
      rw [frameTrace, block_pow (diagOp_supports 2 1), block_diagOp, Matrix.diagonal_pow,
        Matrix.trace_diagonal, Fin.sum_univ_two]; simp
    have hnum : ∀ n : ℕ, frameTrace frame ((diagOp 2 1) ^ (n + 1) * (fixed circleRep).starProjection) =
        (2 : ℂ) ^ (n + 1) := by
      intro n
      rw [((commute_average circleRep (diagOp_equivariant 2 1)).pow_left (n + 1)).eq,
        frameTrace, block_mul _ (supports_power (diagOp_supports 2 1) (Nat.succ_pos n)),
        block_pow (diagOp_supports 2 1), block_circleProj, block_diagOp,
        Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp
    refine ⟨Eventually.of_forall fun n => ?_, ?_⟩
    · rw [htr]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n + 1 := by positivity
      exact_mod_cast hpos.ne'
    · have hrew : (fun n : ℕ => frameTrace frame ((diagOp 2 1) ^ n * (fixed circleRep).starProjection) /
          frameTrace frame ((diagOp 2 1) ^ n)) =ᶠ[atTop]
          (fun n : ℕ => (1 : ℂ) / (1 + ((1 / 2 : ℝ) : ℂ) ^ n)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [hnum, htr]
        have h2 : (2 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
        push_cast
        rw [show k.succ = k + 1 from rfl, _root_.one_div_pow]
        field_simp [h2]
      rw [tendsto_congr' hrew]
      have hhalf : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) : ℂ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
      have hden : Tendsto (fun n : ℕ => (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) ^ n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hhalf
      have hdiv := (tendsto_const_nhds (x := (1 : ℂ))).div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
  · have htr : ∀ n : ℕ, frameTrace frame ((diagOp 1 1) ^ n) = 2 := by
      intro n
      rw [frameTrace, block_pow (diagOp_supports 1 1), block_diagOp, Matrix.diagonal_pow,
        Matrix.trace_diagonal, Fin.sum_univ_two]; norm_num
    have hnum : ∀ n : ℕ, frameTrace frame ((diagOp 1 1) ^ (n + 1) * (fixed circleRep).starProjection) = 1 := by
      intro n
      rw [((commute_average circleRep (diagOp_equivariant 1 1)).pow_left (n + 1)).eq,
        frameTrace, block_mul _ (supports_power (diagOp_supports 1 1) (Nat.succ_pos n)),
        block_pow (diagOp_supports 1 1), block_circleProj, block_diagOp,
        Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp
    refine ⟨Eventually.of_forall fun n => by rw [htr]; exact two_ne_zero, ?_⟩
    have hrew : (fun n : ℕ => frameTrace frame ((diagOp 1 1) ^ n * (fixed circleRep).starProjection) /
        frameTrace frame ((diagOp 1 1) ^ n)) =ᶠ[atTop] (fun _ : ℕ => (1 / 2 : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hnum, htr]
    rw [tendsto_congr' hrew]
    exact tendsto_const_nhds

/-- Direct `HasFraction` witnesses illustrating the balanced Hermitian obstruction
(`balanced_no_fraction`) and damped-vs-undamped Wick evolution contrast (`damped_fraction` vs
`undamped_fraction_iff`) on `CircleH` for `A = diag(0, 1)` and `dt = π`: there exists
`ha : A.IsHermitian` such that:
- at `ε = 0`, `block frame (diagOp 1 (-1)) = wickOp ha π 0` and `diagOp 1 (-1)` fails
  `HasFraction` for every `L : ℂ`;
- for every `ε > 0`, `block frame (diagOp 1 (exp((-ε - I) * π))) = wickOp ha π ε` and
  `diagOp 1 (exp((-ε - I) * π))` has `HasFraction` limit `1`. -/
theorem witness_damped_vs_undamped_and_balanced :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(0 : ℂ), 1]
    ∃ ha : A.IsHermitian,
      (block frame (diagOp 1 (-1)) = wickOp ha Real.pi 0) ∧
      (∀ L : ℂ, ¬ HasFraction circleRep frame (diagOp 1 (-1)) L) ∧
      (∀ ε : ℝ, 0 < ε →
        block frame (diagOp 1 (Complex.exp ((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)))) =
          wickOp ha Real.pi ε ∧
        HasFraction circleRep frame
          (diagOp 1 (Complex.exp ((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)))) 1) := by
  intro A
  have ha : A.IsHermitian := by
    rw [Matrix.isHermitian_diagonal_iff]
    intro i; fin_cases i <;> simp
  have hwick : ∀ ε : ℝ, wickOp ha Real.pi ε =
      Matrix.diagonal ![1, Complex.exp ((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ))] := by
    intro ε
    have hU_comm : ∀ (i : Fin 2),
        (eigenMatrix ha) 0 i * (ha.eigenvalues i : ℂ) = 0 ∧
        (eigenMatrix ha) 1 i * (ha.eigenvalues i : ℂ) = (eigenMatrix ha) 1 i := by
      intro i
      have heig := ha.mulVec_eigenvectorBasis i
      have h0 := congrFun heig 0
      have h1 := congrFun heig 1
      simp only [A, Matrix.mulVec_diagonal, Pi.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, zero_mul, one_mul, Complex.real_smul] at h0 h1
      have hcol : ∀ j, eigenMatrix ha j i = ha.eigenvectorBasis i j := fun j => rfl
      rw [hcol 0, hcol 1]
      exact ⟨by rw [mul_comm, ← h0], by rw [mul_comm, ← h1]⟩
    have hU_unit : eigenMatrix ha * (eigenMatrix ha)ᴴ = 1 :=
      Unitary.coe_mul_star_self ha.eigenvectorUnitary
    have hentry : ∀ j k : Fin 2, wickOp ha Real.pi ε j k =
        ∑ i : Fin 2, eigenMatrix ha j i *
          Complex.exp (((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) * (ha.eigenvalues i : ℂ)) *
          star (eigenMatrix ha k i) := by
      intro j k
      rw [wickOp, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    ext j k
    rw [hentry j k]
    fin_cases j <;> fin_cases k
    · have hterm : ∀ i : Fin 2,
          eigenMatrix ha 0 i * Complex.exp (((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) * (ha.eigenvalues i : ℂ)) *
            star (eigenMatrix ha 0 i) =
          eigenMatrix ha 0 i * star (eigenMatrix ha 0 i) := by
        intro i
        by_cases h0 : eigenMatrix ha 0 i = 0
        · simp [h0]
        · have hlam : (ha.eigenvalues i : ℂ) = 0 := (mul_eq_zero.mp (hU_comm i).1).resolve_left h0
          rw [hlam, mul_zero, Complex.exp_zero, mul_one]
      change ∑ i : Fin 2, eigenMatrix ha 0 i *
          Complex.exp (((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) * (ha.eigenvalues i : ℂ)) *
          star (eigenMatrix ha 0 i) = 1
      simp_rw [hterm]
      have h00 := congrFun (congrFun hU_unit 0) 0
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h00
    · have hterm : ∀ i : Fin 2,
          eigenMatrix ha 0 i * Complex.exp (((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) * (ha.eigenvalues i : ℂ)) *
            star (eigenMatrix ha 1 i) =
          eigenMatrix ha 0 i * star (eigenMatrix ha 1 i) := by
        intro i
        by_cases h0 : eigenMatrix ha 0 i = 0
        · simp [h0]
        · have hlam : (ha.eigenvalues i : ℂ) = 0 := (mul_eq_zero.mp (hU_comm i).1).resolve_left h0
          rw [hlam, mul_zero, Complex.exp_zero, mul_one]
      change ∑ i : Fin 2, eigenMatrix ha 0 i *
          Complex.exp (((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) * (ha.eigenvalues i : ℂ)) *
          star (eigenMatrix ha 1 i) = 0
      simp_rw [hterm]
      have h01 := congrFun (congrFun hU_unit 0) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h01
    · have hterm : ∀ i : Fin 2,
          eigenMatrix ha 1 i * Complex.exp (((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) * (ha.eigenvalues i : ℂ)) *
            star (eigenMatrix ha 0 i) =
          Complex.exp ((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) *
            (eigenMatrix ha 1 i * star (eigenMatrix ha 0 i)) := by
        intro i
        by_cases h1 : eigenMatrix ha 1 i = 0
        · simp [h1]
        · have hlam : (ha.eigenvalues i : ℂ) = 1 :=
            mul_left_cancel₀ h1 (by rw [mul_one]; exact (hU_comm i).2)
          rw [hlam, mul_one]; ring
      change ∑ i : Fin 2, eigenMatrix ha 1 i *
          Complex.exp (((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) * (ha.eigenvalues i : ℂ)) *
          star (eigenMatrix ha 0 i) = 0
      simp_rw [hterm, ← Finset.mul_sum]
      have h10 := congrFun (congrFun hU_unit 1) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at h10
      rw [h10, mul_zero]
    · have hterm : ∀ i : Fin 2,
          eigenMatrix ha 1 i * Complex.exp (((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) * (ha.eigenvalues i : ℂ)) *
            star (eigenMatrix ha 1 i) =
          Complex.exp ((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) *
            (eigenMatrix ha 1 i * star (eigenMatrix ha 1 i)) := by
        intro i
        by_cases h1 : eigenMatrix ha 1 i = 0
        · simp [h1]
        · have hlam : (ha.eigenvalues i : ℂ) = 1 :=
            mul_left_cancel₀ h1 (by rw [mul_one]; exact (hU_comm i).2)
          rw [hlam, mul_one]; ring
      change ∑ i : Fin 2, eigenMatrix ha 1 i *
          Complex.exp (((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)) * (ha.eigenvalues i : ℂ)) *
          star (eigenMatrix ha 1 i) = Complex.exp ((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ))
      simp_rw [hterm, ← Finset.mul_sum]
      have h11 := congrFun (congrFun hU_unit 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h11
      rw [h11, mul_one]
  refine ⟨ha, ?_, ?_, ?_⟩
  · rw [block_diagOp, hwick 0]
    congr 1
    ext i; fin_cases i
    · rfl
    · change (-1 : ℂ) = Complex.exp ((-(0 : ℝ) - Complex.I) * (Real.pi : ℂ))
      simp only [Complex.ofReal_zero, neg_zero, zero_sub]
      rw [neg_mul, Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I, inv_neg, inv_one]
  · intro L hfrac
    have htr_odd : ∀ k : ℕ, frameTrace frame ((diagOp 1 (-1)) ^ (2 * k + 1)) = 0 := by
      intro k
      rw [frameTrace, block_pow (diagOp_supports 1 (-1)), block_diagOp, Matrix.diagonal_pow,
        Matrix.trace_diagonal, Fin.sum_univ_two]
      simp [Odd.neg_one_pow ⟨k, rfl⟩]
    obtain ⟨N, hN⟩ := eventually_atTop.mp hfrac.1
    exact hN (2 * N + 1) (by omega) (htr_odd N)
  · intro ε hε
    refine ⟨by rw [block_diagOp, hwick ε], ?_⟩
    let z : ℂ := Complex.exp ((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ))
    have hz_norm : ‖z‖ < 1 := by
      dsimp only [z]
      rw [Complex.norm_exp]
      have hre : ((-(ε : ℂ) - Complex.I) * (Real.pi : ℂ)).re = -ε * Real.pi := by
        simp [Complex.mul_re]
      rw [hre]
      exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have htr : ∀ n : ℕ, frameTrace frame ((diagOp 1 z) ^ n) = 1 + z ^ n := by
      intro n
      rw [frameTrace, block_pow (diagOp_supports 1 z), block_diagOp, Matrix.diagonal_pow,
        Matrix.trace_diagonal, Fin.sum_univ_two]; simp
    have hnum : ∀ n : ℕ, frameTrace frame ((diagOp 1 z) ^ (n + 1) * (fixed circleRep).starProjection) = 1 := by
      intro n
      rw [((commute_average circleRep (diagOp_equivariant 1 z)).pow_left (n + 1)).eq,
        frameTrace, block_mul _ (supports_power (diagOp_supports 1 z) (Nat.succ_pos n)),
        block_pow (diagOp_supports 1 z), block_circleProj, block_diagOp,
        Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
      simp
    have hz0 : Tendsto (fun n : ℕ => z ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hz_norm
    have hden : Tendsto (fun n : ℕ => (1 : ℂ) + z ^ n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hz0
    refine ⟨?_, ?_⟩
    · filter_upwards [hden.eventually_ne one_ne_zero] with n hn
      rwa [htr]
    · have hrew : (fun n : ℕ => frameTrace frame ((diagOp 1 z) ^ n * (fixed circleRep).starProjection) /
          frameTrace frame ((diagOp 1 z) ^ n)) =ᶠ[atTop] (fun n : ℕ => (1 : ℂ) / (1 + z ^ n)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        rw [hnum, htr]
      rw [tendsto_congr' hrew]
      have hdiv := (tendsto_const_nhds (x := (1 : ℂ))).div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv

end CircleWitness

section SU2Witness

open scoped Matrix.Norms.L2Operator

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

/-- The central element `-I ∈ SU(2)`. -/
def negOneSU2 : SU2 :=
  ⟨-1, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]; simp
    · rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]; norm_num⟩

/-- Continuity of the `(0, 0)` matrix-entry map `x ↦ (x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0` on
`Unit → SU2` under the L2 operator-norm subspace topology. -/
lemma continuous_entry00 :
    Continuous (fun x : Unit → SU2 => ((x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) := by
  let L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => M 0 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.continuous_of_finiteDimensional L).comp
    (continuous_subtypeVal.comp (continuous_apply ()))

/-- Non-degeneracy of the non-abelian `SU(2)` Haar projector (`graph_projection` for `K = SU2`) on
`L²(Unit → SU2)` with `B = {0}`: the constant function `1` is fixed and nonzero, while the
`(0, 0)` matrix-entry function `x ↦ (x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0` is nonzero in `L²`
yet annihilated by the Haar projector (via `-I ∈ SU(2)`). -/
theorem witness_su2_projection_nontrivial :
    let U := linkRep (K := SU2) bdy src tgt
    let v0 : Lp ℂ 2 (probabilityHaar (Unit → SU2)) :=
      ContinuousMap.toLp 2 (probabilityHaar (Unit → SU2)) ℂ ⟨fun _ => 1, continuous_const⟩
    let v1 : Lp ℂ 2 (probabilityHaar (Unit → SU2)) :=
      ContinuousMap.toLp 2 (probabilityHaar (Unit → SU2)) ℂ
        ⟨fun x => (x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0, continuous_entry00⟩
    (fixed U).starProjection v0 = v0 ∧ v0 ≠ 0 ∧
    (fixed U).starProjection v1 = 0 ∧ v1 ≠ 0 := by
  intro U v0 v1
  have hv0_fixed : ∀ g, U.act g v0 = v0 := by
    intro g
    have h := linkRep_act_toLp_smul (K := SU2) g (1 : ℂ) ⟨fun _ => 1, continuous_const⟩ (fun _ => by
      simp)
    rw [one_smul] at h
    exact h
  have hv0_ne : v0 ≠ 0 := by
    intro h
    have hin : ⟪v0, v0⟫_ℂ = 1 := by
      rw [L2.inner_def]
      have h0 := ContinuousMap.coeFn_toLp (μ := probabilityHaar (Unit → SU2)) (p := 2) (𝕜 := ℂ)
        ⟨fun _ => (1 : ℂ), continuous_const⟩
      have hcongr : (fun x => ⟪(v0 : (Unit → SU2) → ℂ) x, (v0 : (Unit → SU2) → ℂ) x⟫_ℂ) =ᵐ[probabilityHaar (Unit → SU2)]
          (fun _ => (1 : ℂ)) := by
        filter_upwards [h0] with x hx
        rw [show (v0 : (Unit → SU2) → ℂ) x = 1 from hx]
        simp only [RCLike.inner_apply, map_one, mul_one]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
    rw [h, inner_zero_left] at hin
    exact zero_ne_one hin
  have hv1_proj : (fixed U).starProjection v1 = 0 := by
    rw [haar_projection U v1]
    let g0 : {v : Fin 2 // v ∉ bdy} → SU2 := fun _ => negOneSU2
    have hneg1 : U.act g0 v1 = -v1 := by
      have h := linkRep_act_toLp_smul (K := SU2) g0 (-1 : ℂ)
        ⟨fun x => (x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0, continuous_entry00⟩ (fun x => by
          have hshift : shift bdy src tgt g0 x () = x () * negOneSU2 := by
            have h0b : (0 : Fin 2) ∈ bdy := by simp [bdy]
            have h1b : (1 : Fin 2) ∉ bdy := by simp [bdy]
            simp only [shift, linkAction_apply, src, tgt, temporal_fixed bdy _ 0 h0b,
              temporal_free bdy _ 1 h1b, one_mul, Pi.inv_apply, inv_inv, g0]
          change (((shift bdy src tgt g0 x) () : Matrix (Fin 2) (Fin 2) ℂ) 0 0) =
            (-1 : ℂ) * ((x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
          rw [hshift]
          change ((x () : Matrix (Fin 2) (Fin 2) ℂ) * (-1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 =
            (-1 : ℂ) * ((x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
          simp)
      rw [neg_one_smul] at h
      exact h
    have hact_neg : ∀ g : {v : Fin 2 // v ∉ bdy} → SU2,
        U.act (g0 * g) v1 = -(U.act g v1) := by
      intro g
      have hg_comm : g0 * g = g * g0 := by
        funext ⟨v, hv⟩
        simp only [Pi.mul_apply, g0]
        apply Subtype.ext
        change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (g ⟨v, hv⟩ : Matrix (Fin 2) (Fin 2) ℂ) =
          (g ⟨v, hv⟩ : Matrix (Fin 2) (Fin 2) ℂ) * (-1 : Matrix (Fin 2) (Fin 2) ℂ)
        simp
      rw [hg_comm, U.mul, hneg1, map_neg]
    have hinv := integral_mul_left_eq_self
      (μ := probabilityHaar ({v : Fin 2 // v ∉ bdy} → SU2))
      (fun g => U.act g v1) g0
    have hneg_int : (∫ g, U.act (g0 * g) v1 ∂probabilityHaar ({v : Fin 2 // v ∉ bdy} → SU2)) =
        -(∫ g, U.act g v1 ∂probabilityHaar ({v : Fin 2 // v ∉ bdy} → SU2)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall hact_neg)
    rw [hneg_int] at hinv
    have h2 : (2 : ℂ) • (∫ g, U.act g v1 ∂probabilityHaar ({v : Fin 2 // v ∉ bdy} → SU2)) = 0 := by
      have : (∫ g, U.act g v1 ∂probabilityHaar ({v : Fin 2 // v ∉ bdy} → SU2)) +
          (∫ g, U.act g v1 ∂probabilityHaar ({v : Fin 2 // v ∉ bdy} → SU2)) = 0 := by
        rw [eq_neg_iff_add_eq_zero.mp hinv.symm]
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      exact this
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hv1_ne : v1 ≠ 0 := by
    intro h0
    have h1 := ContinuousMap.coeFn_toLp (μ := probabilityHaar (Unit → SU2)) (p := 2) (𝕜 := ℂ)
      ⟨fun x => (x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0, continuous_entry00⟩
    have hz : (v1 : (Unit → SU2) → ℂ) =ᵐ[probabilityHaar (Unit → SU2)] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℂ 2 (probabilityHaar (Unit → SU2))
    have hae : (fun x : Unit → SU2 => ((x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) =ᵐ[probabilityHaar (Unit → SU2)] 0 :=
      h1.symm.trans hz
    let S : Set (Unit → SU2) := {x | ((x () : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ≠ 0}
    have hS_open : IsOpen S := isOpen_ne.preimage continuous_entry00
    have hS_ne : S.Nonempty := ⟨1, by
      change ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) ≠ 0
      simp⟩
    have hpos : 0 < probabilityHaar (Unit → SU2) S := hS_open.measure_pos (probabilityHaar (Unit → SU2)) hS_ne
    have hzero : probabilityHaar (Unit → SU2) S = 0 := by
      rw [Filter.EventuallyEq, ae_iff] at hae
      exact hae
    exact hpos.ne' hzero
  exact ⟨Submodule.starProjection_eq_self_iff.mpr hv0_fixed, hv0_ne, hv1_proj, hv1_ne⟩

end SU2Witness

end LeanHEP.Topics.StrongCP.Audits.R001_170
