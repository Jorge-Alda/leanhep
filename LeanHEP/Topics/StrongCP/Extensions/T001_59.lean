/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Logic.Relation

/-!
# Hermiticity, a commuting unitary shift, and a common Bloch angle (`T001-59`)

`Ai:2024vfa#CLAIM-02` (`torus.tex:L462-L466`) imposes Hermiticity for arbitrary
pairs of states and infers one state-independent phase. `Ai:2024cnp#CLAIM-06`
(`reply_to_recents.tex:L135`) uses Hermiticity to absorb a common rephasing, and
`#CLAIM-07` (`L137-L141`) concludes that energy eigenstates are symmetry
eigenstates. This file asks what Hermiticity and a commuting unitary give in a
*discrete* complex inner-product space `V` (any dimension, no completeness
needed). `H` is a linear map, `U` a linear map preserving the inner product
(`PreservesInner`; a unitary is such a map), and `HU = UH`. A `U`-eigenvector
`Uv = c v` has phase `c`; for the Bloch angle `θ`, `c = e^{iθ}`.

1. **Cross-sector matrix elements vanish** (`inner_map_eq_zero_of_phase_ne`).
   If `Uv = c v`, `Uw = d w` and `c ≠ d`, then `⟪v, H w⟫ = 0`. The proof uses
   only `HU = UH` and the fact that `U` preserves the inner product.
   **Self-adjointness of `H` is not used.** With `H = 1`, states with
   different phases are orthogonal (`inner_eq_zero_of_phase_ne`), which is the
   discrete counterpart of the `δ(θ⁽ⁱ⁾ − θ⁽ʲ⁾)` in `Ai:2024vfa#EQ-11`
   (`torus.tex:L398-L405`).
2. **Hermiticity does not force a common phase** (`distinct_bloch_angles`). On
   `ℂ²`, `U = diag(1, −1)` and `H = diag(0, 1)` satisfy every hypothesis. `H`
   is self-adjoint with simple spectrum, yet its two eigenstates have Bloch
   angles `0` and `π`, and `U` is not a scalar. The Hamiltonian graph has no
   edge between the two sectors (`hdiag_no_cross_edge`).
3. **What does force a common phase** (`eq_smul_of_connected`). Take a
   spanning family `e i` of `U`-eigenvectors with phases `c i`. Suppose the
   *Hamiltonian graph* (an edge `i → j` iff `⟪e i, H (e j)⟫ ≠ 0`) is connected.
   Then all phases are equal and `U = c • 1`. Connectedness is a hypothesis on
   `H` relative to a `U`-eigenbasis. Self-adjointness of `H` enters only to make
   the edge relation symmetric (`hamAdj_symm`). The hypothesis is satisfiable
   with a nonzero off-diagonal `H` (`swapOp_connected`).
4. **Degenerate energies** (`superposition_not_eigen`). With `H = 1`,
   `e0 + e1` is an energy eigenvector that is not a `U`-eigenvector. So
   "energy eigenstate ⇒ symmetry eigenstate" can fail without simplicity of
   the energy level.
5. **Commutation is essential** (`swapOp_couples_sectors`). The self-adjoint
   swap `σ_x`, which does not commute with `U`, has
   `⟪e0, σ_x e1⟫ = 1 ≠ 0` across the two phases.

Other hypotheses sufficient for a common phase are tautological here and are
not restated as theorems. One is irreducibility of a set of observables that
`U` commutes with (Schur). Another is restricting to one superselection sector,
that is, one eigenspace of `U`. "Hermiticity on all pairs of `U`-eigenvectors"
adds nothing beyond `H` being self-adjoint when these eigenvectors span `V`.

**Scope honesty.** The model is discrete and finite-dimensional in the
counterexamples. Nothing here constructs the continuum functional-integral
inner product of `Ai:2024vfa#EQ-11`, the non-normalizable `δ`-overlaps, gauge
fixing (`Ai:2024vfa#ASSUMP-06`, `#ASSUMP-07`), or the temporal-gauge physical
inner product (`Ai:2024cnp#ASSUMP-08`, `#ASSUMP-09`). `U` here is an abstract
commuting unitary. Whether the Yang–Mills Hamiltonian has a connected
Hamiltonian graph across winding sectors is not addressed.

- **Inspire Keys:** `Ai:2024vfa` (`arXiv:2403.00747v1`), `Ai:2024cnp`
  (`arXiv:2404.16026v2`)
- **LaTeX Sources:** `torus.tex:L398-L405`, `L462-L466`;
  `reply_to_recents.tex:L135`, `L137-L141`
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: medium`
-/

namespace LeanHEP.Topics.StrongCP.CommonBlochAngle

open scoped InnerProductSpace ComplexConjugate

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `U` preserves the inner product. -/
def PreservesInner (U : V →ₗ[ℂ] V) : Prop :=
  ∀ x y : V, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ

/-- Moving `U` through a matrix element: `⟪v, H w⟫ = (c̄ d) ⟪v, H w⟫`. -/
theorem inner_map_eq_phase_mul {U H : V →ₗ[ℂ] V} (hU : PreservesInner U)
    (hHU : ∀ x, H (U x) = U (H x)) {v w : V} {c d : ℂ}
    (hv : U v = c • v) (hw : U w = d • w) :
    ⟪v, H w⟫_ℂ = (conj c * d) * ⟪v, H w⟫_ℂ := by
  calc ⟪v, H w⟫_ℂ = ⟪U v, U (H w)⟫_ℂ := (hU _ _).symm
    _ = ⟪c • v, H (d • w)⟫_ℂ := by rw [hv, ← hHU, hw]
    _ = (conj c * d) * ⟪v, H w⟫_ℂ := by
        rw [map_smul, inner_smul_left, inner_smul_right]; ring

/-- A nonzero eigenvector of an inner-product-preserving map has a unimodular phase. -/
theorem conj_mul_self_of_eigen {U : V →ₗ[ℂ] V} (hU : PreservesInner U) {v : V} {c : ℂ}
    (hv : U v = c • v) (hv0 : v ≠ 0) : conj c * c = 1 := by
  have h := inner_map_eq_phase_mul (H := LinearMap.id) hU (fun _ => rfl) hv hv
  simp only [LinearMap.id_apply] at h
  have hne : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv0
  have h2 : (conj c * c - 1) * ⟪v, v⟫_ℂ = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h1 | h1
  · linear_combination h1
  · exact absurd h1 hne

/-- **Cross-sector matrix elements vanish.** No self-adjointness of `H` is assumed. -/
theorem inner_map_eq_zero_of_phase_ne {U H : V →ₗ[ℂ] V} (hU : PreservesInner U)
    (hHU : ∀ x, H (U x) = U (H x)) {v w : V} {c d : ℂ}
    (hv : U v = c • v) (hw : U w = d • w) (hcd : c ≠ d) :
    ⟪v, H w⟫_ℂ = 0 := by
  by_cases hv0 : v = 0
  · rw [hv0, inner_zero_left]
  have hc := conj_mul_self_of_eigen hU hv hv0
  have h := inner_map_eq_phase_mul hU hHU hv hw
  have h2 : (conj c * d - 1) * ⟪v, H w⟫_ℂ = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exfalso
    apply hcd
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hc) (by linear_combination hc - h1)
  · exact h1

theorem inner_eq_zero_of_phase_ne {U : V →ₗ[ℂ] V} (hU : PreservesInner U) {v w : V} {c d : ℂ}
    (hv : U v = c • v) (hw : U w = d • w) (hcd : c ≠ d) : ⟪v, w⟫_ℂ = 0 :=
  inner_map_eq_zero_of_phase_ne (H := LinearMap.id) hU (fun _ => rfl) hv hw hcd

theorem phase_eq_of_inner_map_ne_zero {U H : V →ₗ[ℂ] V} (hU : PreservesInner U)
    (hHU : ∀ x, H (U x) = U (H x)) {v w : V} {c d : ℂ}
    (hv : U v = c • v) (hw : U w = d • w) (hne : ⟪v, H w⟫_ℂ ≠ 0) : c = d := by
  by_contra hcd
  exact hne (inner_map_eq_zero_of_phase_ne hU hHU hv hw hcd)

/-- Edge relation of the Hamiltonian graph on a family of vectors. -/
def HamAdj {ι : Type*} (H : V →ₗ[ℂ] V) (e : ι → V) (i j : ι) : Prop :=
  ⟪e i, H (e j)⟫_ℂ ≠ 0

theorem hamAdj_symm {ι : Type*} {H : V →ₗ[ℂ] V} (hH : H.IsSymmetric) (e : ι → V) {i j : ι} :
    HamAdj H e i j ↔ HamAdj H e j i := by
  unfold HamAdj
  rw [← hH (e i) (e j), ← inner_conj_symm, map_ne_zero]

theorem phase_eq_of_reflTransGen {ι : Type*} {U H : V →ₗ[ℂ] V} (hU : PreservesInner U)
    (hHU : ∀ x, H (U x) = U (H x)) {e : ι → V} {c : ι → ℂ} (he : ∀ i, U (e i) = c i • e i)
    {i j : ι} (hij : Relation.ReflTransGen (HamAdj H e) i j) : c i = c j := by
  induction hij with
  | refl => rfl
  | tail _ hjk ih => exact ih.trans (phase_eq_of_inner_map_ne_zero hU hHU (he _) (he _) hjk)

/-- **A connected Hamiltonian graph forces a common phase.** If a spanning family of
`U`-eigenvectors has a connected Hamiltonian graph, then `U` is the scalar `c i`. -/
theorem eq_smul_of_connected {ι : Type*} {U H : V →ₗ[ℂ] V} (hU : PreservesInner U)
    (hHU : ∀ x, H (U x) = U (H x)) {e : ι → V} {c : ι → ℂ} (he : ∀ i, U (e i) = c i • e i)
    (hspan : Submodule.span ℂ (Set.range e) = ⊤)
    (hconn : ∀ i j, Relation.ReflTransGen (HamAdj H e) i j) (i : ι) (x : V) :
    U x = c i • x := by
  have hle : Submodule.span ℂ (Set.range e) ≤ LinearMap.ker (U - c i • LinearMap.id) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, he j, ← phase_eq_of_reflTransGen hU hHU he (hconn i j), sub_self]
  have hx := hle (hspan ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range e))
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hx

end Abstract

section Counterexample

abbrev E2 := EuclideanSpace ℂ (Fin 2)

def diagOp (s : Fin 2 → ℂ) : E2 →ₗ[ℂ] E2 where
  toFun x := WithLp.toLp 2 (fun i => s i * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp; ring

@[simp] lemma diagOp_apply (s : Fin 2 → ℂ) (x : E2) (i : Fin 2) :
    diagOp s x i = s i * x i := rfl

def Ushift : E2 →ₗ[ℂ] E2 := diagOp ![1, -1]

def Hdiag : E2 →ₗ[ℂ] E2 := diagOp ![0, 1]

noncomputable def e0 : E2 := EuclideanSpace.single 0 1

noncomputable def e1 : E2 := EuclideanSpace.single 1 1

theorem ushift_preservesInner : PreservesInner Ushift := by
  intro x y
  simp [Ushift, PiLp.inner_apply, Fin.sum_univ_two]

theorem hdiag_isSymmetric : Hdiag.IsSymmetric := by
  intro x y
  simp [Hdiag, PiLp.inner_apply, Fin.sum_univ_two]

theorem hdiag_comm : ∀ x, Hdiag (Ushift x) = Ushift (Hdiag x) := by
  intro x
  ext i
  simp only [Hdiag, Ushift, diagOp_apply]
  ring

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := congrArg (fun y : E2 => y 0) h
  simp [e0] at this

theorem e1_ne_zero : e1 ≠ 0 := by
  intro h
  have := congrArg (fun y : E2 => y 1) h
  simp [e1] at this

theorem ushift_e0 : Ushift e0 = Complex.exp (0 * Complex.I) • e0 := by
  rw [zero_mul, Complex.exp_zero]
  ext i; fin_cases i <;> simp [Ushift, e0]

theorem ushift_e1 : Ushift e1 = Complex.exp (Real.pi * Complex.I) • e1 := by
  rw [Complex.exp_pi_mul_I]
  ext i; fin_cases i <;> simp [Ushift, e1]

theorem hdiag_e0 : Hdiag e0 = (0 : ℂ) • e0 := by
  ext i; fin_cases i <;> simp [Hdiag, e0]

theorem hdiag_e1 : Hdiag e1 = (1 : ℂ) • e1 := by
  ext i; fin_cases i <;> simp [Hdiag, e1]

theorem bloch_phases_ne : Complex.exp (0 * Complex.I) ≠ Complex.exp (Real.pi * Complex.I) := by
  rw [zero_mul, Complex.exp_zero, Complex.exp_pi_mul_I]
  norm_num

theorem eq_of_smul_eq_smul_of_ne_zero {v : E2} (hv : v ≠ 0) {a b : ℂ} (h : a • v = b • v) :
    a = b :=
  smul_left_injective ℂ hv h

theorem ushift_not_scalar : ¬ ∃ c : ℂ, ∀ x : E2, Ushift x = c • x := by
  rintro ⟨c, hc⟩
  have h0 := eq_of_smul_eq_smul_of_ne_zero e0_ne_zero ((ushift_e0).symm.trans (hc e0))
  have h1 := eq_of_smul_eq_smul_of_ne_zero e1_ne_zero ((ushift_e1).symm.trans (hc e1))
  exact bloch_phases_ne (h0.trans h1.symm)

/-- **Reducible counterexample.** `H` self-adjoint with simple spectrum `{0, 1}`, `U`
inner-product preserving with `HU = UH`, yet two energy eigenstates carry the
distinct Bloch phases `e^{i·0}` and `e^{iπ}`, and `U` is not a scalar. -/
theorem distinct_bloch_angles :
    PreservesInner Ushift ∧ Hdiag.IsSymmetric ∧ (∀ x, Hdiag (Ushift x) = Ushift (Hdiag x)) ∧
      e0 ≠ 0 ∧ e1 ≠ 0 ∧
      Ushift e0 = Complex.exp (0 * Complex.I) • e0 ∧
      Ushift e1 = Complex.exp (Real.pi * Complex.I) • e1 ∧
      Complex.exp (0 * Complex.I) ≠ Complex.exp (Real.pi * Complex.I) ∧
      Hdiag e0 = (0 : ℂ) • e0 ∧ Hdiag e1 = (1 : ℂ) • e1 ∧ (0 : ℂ) ≠ 1 ∧
      ¬ ∃ c : ℂ, ∀ x : E2, Ushift x = c • x :=
  ⟨ushift_preservesInner, hdiag_isSymmetric, hdiag_comm, e0_ne_zero, e1_ne_zero, ushift_e0,
    ushift_e1, bloch_phases_ne, hdiag_e0, hdiag_e1, zero_ne_one, ushift_not_scalar⟩

/-- The Hamiltonian graph of the counterexample has no edge between the two sectors. -/
theorem hdiag_no_cross_edge : ⟪e0, Hdiag e1⟫_ℂ = 0 :=
  inner_map_eq_zero_of_phase_ne ushift_preservesInner hdiag_comm ushift_e0 ushift_e1
    bloch_phases_ne

/-- **Degenerate energy.** With `H = 1`, `e0 + e1` is an energy eigenvector that is not
a `U`-eigenvector. -/
theorem superposition_not_eigen :
    (LinearMap.id : E2 →ₗ[ℂ] E2) (e0 + e1) = (1 : ℂ) • (e0 + e1) ∧
      ¬ ∃ c : ℂ, Ushift (e0 + e1) = c • (e0 + e1) := by
  refine ⟨by rw [one_smul, LinearMap.id_apply], ?_⟩
  rintro ⟨c, hc⟩
  have h0 := congrArg (fun y : E2 => y 0) hc
  have h1 := congrArg (fun y : E2 => y 1) hc
  simp [Ushift, e0, e1] at h0 h1
  rw [← h0] at h1
  norm_num at h1

def swapOp : E2 →ₗ[ℂ] E2 where
  toFun x := WithLp.toLp 2 (fun i => x (Equiv.swap 0 1 i))
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

theorem swapOp_isSymmetric : swapOp.IsSymmetric := by
  intro x y
  simp [swapOp, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem swapOp_e0_e1 : ⟪e0, swapOp e1⟫_ℂ = 1 := by
  simp [swapOp, e0, e1, PiLp.inner_apply]

/-- **Commutation is essential.** A self-adjoint `H` not commuting with `U` couples
the two phase sectors. -/
theorem swapOp_couples_sectors : ⟪e0, swapOp e1⟫_ℂ ≠ 0 := by
  rw [swapOp_e0_e1]; exact one_ne_zero

/-- **Non-vacuity of the connectivity hypothesis.** With `U = 1` (single sector) and
the off-diagonal self-adjoint `swapOp`, the Hamiltonian graph on `{e0, e1}` is
connected. -/
theorem swapOp_connected :
    ∀ i j : Fin 2, Relation.ReflTransGen (HamAdj swapOp ![e0, e1]) i j := by
  have h01 : HamAdj swapOp ![e0, e1] 0 1 := by
    unfold HamAdj; simpa using swapOp_couples_sectors
  have h10 : HamAdj swapOp ![e0, e1] 1 0 := (hamAdj_symm swapOp_isSymmetric _).mp h01
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h01
  · exact Relation.ReflTransGen.single h10
  · exact Relation.ReflTransGen.refl

end Counterexample

def claim02_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.CommonBlochAngle.distinct_bloch_angles"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 462
    lineEnd := 466
    latexLabel := some "product:function:phase2"
  }
  signedBy := ⟨"arossia94", "claude-opus-5-5", .medium⟩

def eq11_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.CommonBlochAngle.inner_eq_zero_of_phase_ne"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 398
    lineEnd := 405
    latexLabel := some "prod:nonnormalizable"
  }
  signedBy := ⟨"arossia94", "claude-opus-5-5", .medium⟩

def claim06_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-06"
  leanDecl := "LeanHEP.Topics.StrongCP.CommonBlochAngle.eq_smul_of_connected"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 135
    lineEnd := 135
  }
  signedBy := ⟨"arossia94", "claude-opus-5-5", .medium⟩

def claim07_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-07"
  leanDecl := "LeanHEP.Topics.StrongCP.CommonBlochAngle.superposition_not_eigen"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 137
    lineEnd := 141
  }
  signedBy := ⟨"arossia94", "claude-opus-5-5", .medium⟩

end LeanHEP.Topics.StrongCP.CommonBlochAngle
