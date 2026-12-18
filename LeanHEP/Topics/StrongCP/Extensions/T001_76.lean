/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_66
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Unitary boundary conditions and wave packets (T001-76)

Ai:2024vfa, `torus.tex`, lines 462–466 (CLAIM-02) and 398–405 (EQ-11).
Compare Ai:2024cnp, `reply_to_recents.tex`, line 135 (CLAIM-06).

We classify the endpoint conditions for the second derivative by the
boundary form of T001-66. We use both endpoint values and both outward
derivatives. The Green adjoint on smooth
states determines the maximal boundary conditions. For each of these
we then construct the Hilbert adjoint of the smooth operator. We prove
that this graph is single valued and coincides with its own adjoint,
without requiring traces of arbitrary L² functions. We do not identify
the domain with a Sobolev space. The wave packets below concern the
circle. No gauge-field integration is involved.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

open MeasureTheory Set Real Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace LeanHEP.Topics.StrongCP.BlochBoundary.Extensions

abbrev V := EuclideanSpace ℂ (Fin 2)
abbrev Domain := Submodule ℂ (V × V)
abbrev Unitary2 := V ≃ₗᵢ[ℂ] V

/-- Write a trace in the coordinates (u + i∂ₙu, u − i∂ₙu). -/
def coords (a b c d : ℂ) : V × V :=
  (!₂[a - Complex.I*b, c + Complex.I*d], !₂[a + Complex.I*b, c - Complex.I*d])

variable {L : ℝ}

def trace (u : State L) : V × V := coords (u.u 0) (u.d 0) (u.u L) (u.d L)

theorem trace_onto (hL : 0 < L) : Function.Surjective (@trace L) := by
  rintro ⟨x, y⟩
  let a := (x 0 + y 0) / 2
  let b := Complex.I * (x 0 - y 0) / 2
  let c := (x 1 + y 1) / 2
  let d := Complex.I * (y 1 - x 1) / 2
  let s := c - a - b*L
  let t := d - b
  let u := cubic L a b ((3*s - t*L) / (L : ℂ)^2) ((t*L - 2*s) / (L : ℂ)^3)
  have hn : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hu : u.u 0 = a ∧ u.d 0 = b ∧ u.u L = c ∧ u.d L = d := by
    simp [u, cubic, s, t]
    constructor <;> field_simp <;> ring
  refine ⟨u, ?_⟩
  rw [trace, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]
  apply Prod.ext <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    simp [coords, a, b, c, d] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

def Compatible (p q : V × V) : Prop := ⟪p.1, q.1⟫_ℂ = ⟪p.2, q.2⟫_ℂ

theorem green_iff (hL : 0 < L) (u v : State L) :
    pairing L u.u (H v) = pairing L (H u) v.u ↔ Compatible (trace u) (trace v) := by
  have he : ⟪(trace u).1, (trace v).1⟫_ℂ - ⟪(trace u).2, (trace v).2⟫_ℂ =
      -(2 * Complex.I) * (boundary u v L - boundary u v 0) := by
    simp [trace, coords, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, boundary]
    ring
  rw [← sub_eq_zero, green hL, Compatible]
  conv_rhs => rw [← sub_eq_zero, he, mul_eq_zero]
  simp

def Isotropic (D : Domain) : Prop := ∀ p ∈ D, ∀ q ∈ D, Compatible p q

def Maximal (D : Domain) : Prop :=
  Isotropic D ∧ ∀ E : Domain, D ≤ E → Isotropic E → E ≤ D

def graph (U : Unitary2) : Domain := U.toLinearEquiv.toLinearMap.graph

lemma mem_graph (U : Unitary2) (p : V × V) : p ∈ graph U ↔ p.2 = U p.1 := Iff.rfl

theorem graph_adjoint (U : Unitary2) (q : V × V) :
    (∀ p ∈ graph U, Compatible p q) ↔ q ∈ graph U := by
  rw [mem_graph]
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro w
    obtain ⟨v, rfl⟩ := U.surjective w
    rw [U.inner_map_map]
    exact (h (v, U v) rfl).symm
  · intro h p hp
    rw [Compatible, (mem_graph U p).mp hp, h, U.inner_map_map]

theorem graph_maximal (U : Unitary2) : Maximal (graph U) := by
  constructor
  · exact fun p hp q hq => (graph_adjoint U q).mpr hq p hp
  · exact fun E h he q hq => (graph_adjoint U q).mp fun p hp => he p (h hp) q hq

/-- The projections of an isotropic subspace have identical Gram forms.
The second projection composed with the inverse first projection therefore
extends to a unitary of the two-dimensional endpoint space. -/
theorem extend_graph {D : Domain} (h : Isotropic D) : ∃ U : Unitary2, D ≤ graph U := by
  let P := (LinearMap.fst ℂ V V).comp D.subtype
  let Q := (LinearMap.snd ℂ V V).comp D.subtype
  have hp : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hy : ⟪P x, P x⟫_ℂ = ⟪Q x, Q x⟫_ℂ := h x x.property x x.property
    rw [hx, inner_zero_left] at hy
    exact Subtype.ext (Prod.ext hx (inner_self_eq_zero.mp hy.symm))
  let e : D ≃ₗ[ℂ] P.range := LinearEquiv.ofInjective P hp
  let A : P.range →ₗ[ℂ] V := Q.comp e.symm.toLinearMap
  have hi (x y : P.range) : ⟪A x, A y⟫_ℂ = ⟪x, y⟫_ℂ := by
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    simp only [A, LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    exact (h u u.property v v.property).symm
  let B : P.range →ₗᵢ[ℂ] V := ⟨A, fun x => by simp only [@norm_eq_sqrt_re_inner ℂ, hi]⟩
  refine ⟨B.extend.toLinearIsometryEquiv rfl, ?_⟩
  intro p hp
  let x : D := ⟨p, hp⟩
  change Q x = B.extend (e x)
  rw [B.extend_apply]
  change Q x = Q (e.symm (e x))
  rw [e.symm_apply_apply]

theorem maximal_iff (D : Domain) : Maximal D ↔ ∃! U : Unitary2, D = graph U := by
  constructor
  · intro h
    obtain ⟨U, hU⟩ := extend_graph h.1
    have he := le_antisymm hU (h.2 _ hU (graph_maximal U).1)
    refine ⟨U, he, ?_⟩
    intro W hW
    apply LinearIsometryEquiv.ext
    intro x
    have hm : (x, W x) ∈ graph U := by rw [← he, hW]; exact rfl
    exact (mem_graph U _).mp hm
  · rintro ⟨U, rfl, _⟩
    exact graph_maximal U

/-- Testing against all smooth states in the domain recovers precisely
the same boundary condition. The surjectivity of the trace is essential. -/
theorem adjoint_domain (hL : 0 < L) (U : Unitary2) (v : State L) :
    (∀ u : State L, trace u ∈ graph U → pairing L u.u (H v) = pairing L (H u) v.u) ↔
      trace v ∈ graph U := by
  rw [← graph_adjoint U (trace v)]
  constructor
  · intro h p hp
    obtain ⟨u, rfl⟩ := trace_onto hL p
    exact (green_iff hL u v).mp (h u hp)
  · exact fun h u hu => (green_iff hL u v).mpr (h _ hu)

/-- The two off-diagonal entries are conjugate phases. -/
def interchange (θ : ℝ) : V →ₗ[ℂ] V where
  toFun x := !₂[conj (phase θ) * x 1, phase θ * x 0]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [mul_add]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp <;> ring

def twist (θ : ℝ) : Unitary2 :=
  let A := interchange θ
  have hi (x y : V) : ⟪A x, A y⟫_ℂ = ⟪x, y⟫_ℂ := by
    simp [A, interchange, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
    linear_combination (y 1 * conj (x 1) + y 0 * conj (x 0)) * unit θ
  let B : V →ₗᵢ[ℂ] V := ⟨A, fun x => by simp only [@norm_eq_sqrt_re_inner ℂ, hi]⟩
  B.toLinearIsometryEquiv rfl

theorem twist_iff (θ : ℝ) (u : State L) : trace u ∈ graph (twist θ) ↔ Bloch θ u := by
  rw [mem_graph]
  change (trace u).2 = interchange θ (trace u).1 ↔ _
  constructor
  · intro h
    have ha := congrArg (fun x : V => x 0) h
    have hb := congrArg (fun x : V => x 1) h
    simp [trace, coords, interchange] at ha hb
    have hc : u.u L + Complex.I * u.d L = phase θ * (u.u 0 + Complex.I * u.d 0) := by
      linear_combination -(phase θ) * ha - (u.u L + Complex.I * u.d L) * unit θ
    constructor
    · linear_combination (hc + hb) / 2
    · apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination (hc - hb) / 2
  · rintro ⟨ha, hb⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [trace, coords, interchange, ha, hb]
    · linear_combination -(u.u 0 + Complex.I * u.d 0) * unit θ
    · ring

theorem common_phase_iff (hL : 0 < L) (U : Unitary2) (θ : ℝ) :
    (∀ u : State L, trace u ∈ graph U ↔ Bloch θ u) ↔ U = twist θ := by
  constructor
  · intro h
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨u, hu⟩ := trace_onto hL (x, U x)
    have hmem : trace u ∈ graph U := by rw [hu]; exact rfl
    have he := (twist_iff θ u).mpr ((h u).mp hmem)
    rw [hu, mem_graph] at he
    exact he
  · rintro rfl
    exact twist_iff θ

/-- Scalar unitaries act independently at the two ends of the interval. -/
def separated (z : ℂ) (hz : conj z * z = 1) : Unitary2 :=
  let A : V →ₗ[ℂ] V := z • LinearMap.id
  have hi (x y : V) : ⟪A x, A y⟫_ℂ = ⟪x, y⟫_ℂ := by
    change ⟪z • x, z • y⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, hz, one_mul]
  let B : V →ₗᵢ[ℂ] V := ⟨A, fun x => by simp only [@norm_eq_sqrt_re_inner ℂ, hi]⟩
  B.toLinearIsometryEquiv rfl

theorem separated_iff (z : ℂ) (hz : conj z * z = 1) (u : State L) :
    trace u ∈ graph (separated z hz) ↔
      (1-z)*u.u 0 = -Complex.I*(1+z)*u.d 0 ∧
      (1-z)*u.u L = Complex.I*(1+z)*u.d L := by
  rw [mem_graph]
  change (trace u).2 = z • (trace u).1 ↔ _
  constructor
  · intro h
    have ha := congrArg (fun x : V => x 0) h
    have hb := congrArg (fun x : V => x 1) h
    simp [trace, coords] at ha hb
    constructor
    · linear_combination ha
    · linear_combination hb
  · rintro ⟨ha, hb⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [trace, coords]
    · linear_combination ha
    · linear_combination hb

theorem dirichlet_neumann (u : State L) :
    (trace u ∈ graph (separated (-1) (by simp)) ↔ u.u 0 = 0 ∧ u.u L = 0) ∧
    (trace u ∈ graph (separated 1 (by simp)) ↔ u.d 0 = 0 ∧ u.d L = 0) := by
  simp only [separated_iff]
  norm_num [mul_eq_zero, Complex.I_ne_zero]

theorem separated_not_bloch (hL : 0 < L) (z : ℂ) (hz : conj z * z = 1) (θ : ℝ) :
    ¬ ∀ u : State L, trace u ∈ graph (separated z hz) ↔ Bloch θ u := by
  intro h
  have H := (common_phase_iff hL _ θ).mp h
  have he := congrArg (fun U : Unitary2 => U !₂[(1 : ℂ), 0] 1) H
  change (z • (!₂[(1 : ℂ), 0] : V)) 1 = (interchange θ !₂[1, 0]) 1 at he
  simp [interchange, phase] at he
  exact Complex.exp_ne_zero _ he.symm


/-- The diagonal unitary i times the identity imposes real Robin
conditions with opposite endpoint signs. -/
theorem robin (u : State L) :
    trace u ∈ graph (separated Complex.I (by simp)) ↔
      u.d 0 = u.u 0 ∧ u.d L = -u.u L := by
  have he : Complex.I * (1 + Complex.I) = -(1 - Complex.I) := by
    linear_combination Complex.I_sq
  have hn : 1 - Complex.I ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    norm_num at e
  rw [separated_iff, neg_mul, he, neg_neg, neg_mul, ← mul_neg]
  simp only [mul_right_inj' hn]
  constructor
  · rintro ⟨h0, hL⟩
    exact ⟨h0.symm, by rw [hL, neg_neg]⟩
  · rintro ⟨h0, hL⟩
    rw [h0, hL, neg_neg]
    exact ⟨rfl, rfl⟩

/-- On the trace space itself, equality to the Green adjoint is
equivalent to maximal symmetry. -/
theorem boundary_adjoint_iff (D : Domain) :
    (∀ q, (∀ p ∈ D, Compatible p q) ↔ q ∈ D) ↔ Maximal D := by
  constructor
  · intro h
    exact ⟨fun p hp q hq => (h q).mpr hq p hp,
      fun E hDE hE q hq => (h q).mp fun p hp => hE p (hDE hp) q hq⟩
  · intro h
    obtain ⟨U, rfl, _⟩ := (maximal_iff D).mp h
    exact graph_adjoint U

/-! ## The twisted basis on the interval -/

/-- We use (0,L] as a representative of [0,L] up to a null set. -/
abbrev IntervalL2 (L : ℝ) := Lp ℂ 2 (volume.restrict (Ioc 0 L))

def frequency (L θ : ℝ) (n : ℤ) := (2 * π * n + θ) / L

def mode (L θ : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  (↑(√L) : ℂ)⁻¹ * Complex.exp (↑(frequency L θ n) * Complex.I * x)

theorem mode_formula (L θ : ℝ) (n : ℤ) (x : ℝ) :
    mode L θ n x = (↑(√L) : ℂ)⁻¹ * phase (θ*x/L) * fourier n (x : AddCircle L) := by
  rw [mode, phase, fourier_coe_apply]
  conv_rhs => rw [mul_assoc, ← Complex.exp_add]
  unfold frequency
  push_cast
  ring_nf

theorem mode_mem (L θ : ℝ) (n : ℤ) :
    MemLp (mode L θ n) 2 (volume.restrict (Ioc 0 L)) := by
  have hc : Continuous (mode L θ n) := by unfold mode; fun_prop
  refine MemLp.of_bound hc.aestronglyMeasurable ‖(↑(√L) : ℂ)⁻¹‖
    (Filter.Eventually.of_forall fun x => ?_)
  rw [mode_formula, norm_mul, norm_mul, phase, Complex.norm_exp_ofReal_mul_I,
    fourier_apply, Circle.norm_coe, mul_one, mul_one]

def vector (L θ : ℝ) (n : ℤ) : IntervalL2 L := (mode_mem L θ n).toLp _

theorem vector_ae (L θ : ℝ) (n : ℤ) :
    vector L θ n =ᵐ[volume.restrict (Ioc 0 L)] mode L θ n :=
  (mode_mem L θ n).coeFn_toLp

theorem orthonormal (hL : 0 < L) (θ : ℝ) : Orthonormal ℂ (vector L θ) := by
  have : Fact (0 < L) := ⟨hL⟩
  rw [orthonormal_iff_ite]
  intro n m
  have hs : (↑(√L) : ℂ)^2 = ↑L := by exact_mod_cast Real.sq_sqrt hL.le
  have h := congrFun (fourierCoeff_fourier (T := L) m) n
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, Pi.single_apply,
    intervalIntegral.integral_of_le hL.le, Complex.real_smul, ← integral_const_mul] at h
  rw [L2.inner_def, ← h]
  apply integral_congr_ae
  filter_upwards [vector_ae L θ n, vector_ae L θ m] with x hn hm
  rw [RCLike.inner_apply, hn, hm, mode_formula, mode_formula, fourier_neg, smul_eq_mul]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_one]
  rw [← hs]
  simp only [one_div]
  linear_combination
    ((↑(√L) : ℂ)⁻¹ ^ 2 * fourier m (x : AddCircle L) * conj (fourier n (x : AddCircle L))) *
      unit (θ*x/L)

def untwist (L θ : ℝ) (f : IntervalL2 L) (x : ℝ) := conj (phase (θ*x/L)) * f x

lemma untwist_norm (L θ : ℝ) (f : IntervalL2 L) (x : ℝ) :
    ‖untwist L θ f x‖ = ‖f x‖ := by
  rw [untwist, norm_mul, RCLike.norm_conj, phase, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma untwist_mem (L θ : ℝ) (f : IntervalL2 L) :
    MemLp (untwist L θ f) 2 (volume.restrict (Ioc 0 L)) := by
  have hc : Continuous (fun x : ℝ => conj (phase (θ*x/L))) := by unfold phase; fun_prop
  exact (Lp.memLp f).of_le (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun x => (untwist_norm L θ f x).le)

lemma coeff_untwist (hL : 0 < L) (θ : ℝ) (f : IntervalL2 L) (n : ℤ) :
    fourierCoeffOn hL (untwist L θ f) n =
      (1 / (L : ℂ)) * ((↑(√L) : ℂ) * ⟪vector L θ n, f⟫_ℂ) := by
  rw [fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hL.le,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, L2.inner_def,
    ← integral_const_mul (↑(√L) : ℂ)]
  congr 1
  apply integral_congr_ae
  filter_upwards [vector_ae L θ n] with x hn
  rw [RCLike.inner_apply, hn, mode_formula, fourier_neg, smul_eq_mul, untwist]
  simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  have hs : (↑(√L) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  field_simp

theorem complete (hL : 0 < L) (θ : ℝ) :
    (Submodule.span ℂ (range (vector L θ)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hz (n : ℤ) : fourierCoeffOn hL (untwist L θ f) n = 0 := by
    have hh := (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (mem_range_self n))
    rw [coeff_untwist, hh, mul_zero, mul_zero]
  have hs := tsum_sq_fourierCoeffOn hL (untwist_mem L θ f)
  simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, tsum_zero, sub_zero, smul_eq_mul, intervalIntegral.integral_of_le hL.le,
    untwist_norm] at hs
  have he := congr(RCLike.re $(@L2.inner_def ℝ ℂ ℂ _ _ _ _ _ f f))
  rw [← integral_re (L2.integrable_inner f f)] at he
  simp only [← norm_sq_eq_re_inner] at he
  rw [← he] at hs
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hs.symm).resolve_left (inv_ne_zero hL.ne')))

def intervalBasis (hL : 0 < L) (θ : ℝ) : HilbertBasis ℤ ℂ (IntervalL2 L) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal hL θ) (complete hL θ)

theorem basis_ae (hL : 0 < L) (θ : ℝ) (n : ℤ) :
    intervalBasis hL θ n =ᵐ[volume.restrict (Ioc 0 L)] mode L θ n := by
  rw [intervalBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact vector_ae L θ n

lemma mode_deriv (L θ : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (mode L θ n) ((↑(frequency L θ n) * Complex.I) * mode L θ n x) x := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have he := ((hd.const_mul (↑(frequency L θ n) * Complex.I)).cexp).const_mul
    (↑(√L) : ℂ)⁻¹
  convert he using 1 <;> unfold mode <;> ring

/-- Bundling an eigenfunction of the first derivative also gives its
second derivative without differentiating the exponential twice. -/
def firstOrder (L : ℝ) (c : ℂ) (f : ℝ → ℂ) (hf : ∀ x, HasDerivAt f (c * f x) x) :
    State L where
  u := f
  d x := c * f x
  dd x := c * (c * f x)
  cu := (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
  cd := continuousOn_const.mul
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
  cdd := continuousOn_const.mul (continuousOn_const.mul
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn)
  hd x _ := hf x
  hdd x _ := (hf x).const_mul c

def eigenstate (L θ : ℝ) (n : ℤ) : State L :=
  firstOrder L (Complex.ofReal (frequency L θ n) * Complex.I) (mode L θ n) (mode_deriv L θ n)

theorem bloch_eigenstate (hL : 0 < L) (θ : ℝ) (n : ℤ) :
    trace (eigenstate L θ n) ∈ graph (twist θ) ∧
    ∀ x : ℝ, H (eigenstate L θ n) x = (frequency L θ n : ℂ)^2 * mode L θ n x := by
  have he : mode L θ n L = phase θ * mode L θ n 0 := by
    have hex : (↑(frequency L θ n) * Complex.I) * (L : ℂ) =
        (n : ℂ) * (2 * ↑π * Complex.I) + θ * Complex.I := by
      unfold frequency
      push_cast
      have hn := Complex.ofReal_ne_zero.mpr hL.ne'
      field_simp
    rw [mode, mode, hex, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, phase]
    simp [mul_comm]
  rw [twist_iff]
  constructor
  · refine ⟨he, ?_⟩
    simp only [eigenstate, firstOrder, he]
    ring
  · intro x
    simp only [H, eigenstate, firstOrder]
    linear_combination -(↑(frequency L θ n) : ℂ)^2 * mode L θ n x * Complex.I_sq


/-! ## The self-adjoint realisation for a fixed phase

The full spectral graph can be tested on arbitrary pairs in L². Its
definition asks that multiplication of the Fourier coefficients by the
energies gives the coefficients of another L² function. We show that
this graph is single valued and coincides with its Hilbert adjoint.
For smooth functions its restriction agrees exactly with the differential
expression and the common phase condition.
-/

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Diagonal (b : HilbertBasis ℤ ℂ E) (w : ℤ → ℝ) (x y : E) : Prop :=
  ∀ n : ℤ, ⟪b n, y⟫_ℂ = (w n : ℂ) * ⟪b n, x⟫_ℂ

theorem single_valued {b : HilbertBasis ℤ ℂ E} {w : ℤ → ℝ} {x y z : E}
    (hy : Diagonal b w x y) (hz : Diagonal b w x z) : y = z := by
  apply b.repr.injective
  apply lp.ext
  funext n
  rw [b.repr_apply_apply, b.repr_apply_apply, hy n, hz n]

theorem diagonal_adjoint (b : HilbertBasis ℤ ℂ E) (w : ℤ → ℝ) (x y : E) :
    (∀ u v : E, Diagonal b w u v → ⟪u, y⟫_ℂ = ⟪v, x⟫_ℂ) ↔ Diagonal b w x y := by
  constructor
  · intro h n
    have hn : Diagonal b w (b n) ((w n : ℂ) • b n) := by
      intro m
      rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      split_ifs with he
      · rw [he]
      · simp
    rw [h _ _ hn, inner_smul_left, Complex.conj_ofReal]
  · intro h u v huv
    rw [← b.tsum_inner_mul_inner u y, ← b.tsum_inner_mul_inner v x]
    apply tsum_congr
    intro n
    rw [h n, ← inner_conj_symm v (b n), huv n, map_mul, Complex.conj_ofReal, inner_conj_symm]
    ring

end Spectral

def energy (L θ : ℝ) (n : ℤ) := (frequency L θ n) ^ 2

def solution (hL : 0 < L) (θ : ℝ) := Diagonal (intervalBasis hL θ) (energy L θ)

lemma continuous_mem {f : ℝ → ℂ} (h : ContinuousOn f (Icc 0 L)) :
    MemLp f 2 (volume.restrict (Ioc 0 L)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine MemLp.of_bound ((h.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

def value (u : State L) : IntervalL2 L := (continuous_mem u.cu).toLp _
def imageH (u : State L) : IntervalL2 L := (continuous_mem u.cdd.neg).toLp _

lemma pairing_eq_inner (hL : 0 < L) {u v : ℝ → ℂ} {f g : IntervalL2 L}
    (hf : f =ᵐ[volume.restrict (Ioc 0 L)] u)
    (hg : g =ᵐ[volume.restrict (Ioc 0 L)] v) :
    pairing L u v = ⟪f, g⟫_ℂ := by
  rw [pairing, intervalIntegral.integral_of_le hL.le, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  rw [RCLike.inner_apply, hx, hy, mul_comm]

lemma value_ae (u : State L) : value u =ᵐ[volume.restrict (Ioc 0 L)] u.u :=
  (continuous_mem u.cu).coeFn_toLp

lemma imageH_ae (u : State L) : imageH u =ᵐ[volume.restrict (Ioc 0 L)] H u :=
  (continuous_mem u.cdd.neg).coeFn_toLp

theorem smooth_solution (hL : 0 < L) (θ : ℝ) (u : State L) (hu : Bloch θ u) :
    solution hL θ (value u) (imageH u) := by
  intro n
  obtain ⟨htr, he⟩ := bloch_eigenstate hL θ n
  have heq := (adjoint_domain hL (twist θ) u).mpr
    ((twist_iff θ u).mpr hu) (eigenstate L θ n) htr
  have hb : intervalBasis hL θ n =ᵐ[volume.restrict (Ioc 0 L)] (eigenstate L θ n).u :=
    basis_ae hL θ n
  have hp : H (eigenstate L θ n) =
      fun x => (energy L θ n : ℂ) * (eigenstate L θ n).u x := by
    funext x
    rw [he, energy, Complex.ofReal_pow]
    rfl
  have hr : pairing L (H (eigenstate L θ n)) u.u =
      (energy L θ n : ℂ) * pairing L (eigenstate L θ n).u u.u := by
    rw [hp, pairing, pairing, ← intervalIntegral.integral_const_mul]
    simp only [map_mul, Complex.conj_ofReal, mul_assoc]
  rw [hr, pairing_eq_inner hL hb (imageH_ae u), pairing_eq_inner hL hb (value_ae u)] at heq
  exact heq

theorem smooth_solution_iff (hL : 0 < L) (θ : ℝ) (u : State L) :
    solution hL θ (value u) (imageH u) ↔ Bloch θ u := by
  refine ⟨fun h => ?_, smooth_solution hL θ u⟩
  rw [← twist_iff, ← adjoint_domain hL]
  intro v hv
  rw [pairing_eq_inner hL (value_ae v) (imageH_ae u),
    pairing_eq_inner hL (imageH_ae v) (value_ae u)]
  exact (diagonal_adjoint _ _ _ _).mpr h _ _ (smooth_solution hL θ v ((twist_iff θ v).mp hv))


/-! ## The Hilbert adjoint for general boundary conditions

We decompose a weak adjoint pair into a smooth pair with the prescribed
boundary condition and a remainder which annihilates all smooth states.
For the remainder we need only test on the complete family of periodic
modes. This avoids assigning endpoint values to arbitrary L² functions.
-/

abbrev Pair (L : ℝ) := IntervalL2 L × IntervalL2 L

def bracket (p q : Pair L) : ℂ := ⟪p.1, q.2⟫_ℂ - ⟪p.2, q.1⟫_ℂ

def smooth (u : State L) : Pair L := (value u, imageH u)

def weak (U : Unitary2) (p : Pair L) : Prop :=
  ∀ u : State L, trace u ∈ graph U → bracket (smooth u) p = 0

def residual (p : Pair L) : Prop := ∀ u : State L, bracket (smooth u) p = 0

lemma bracket_sub (p q r : Pair L) :
    bracket p (q - r) = bracket p q - bracket p r := by
  simp only [bracket, Prod.fst_sub, Prod.snd_sub, inner_sub_right]
  ring

lemma bracket_flip {p q : Pair L} (h : bracket p q = 0) : bracket q p = 0 := by
  rw [bracket, sub_eq_zero] at h ⊢
  rw [← inner_conj_symm, ← inner_conj_symm q.2, h]

lemma smooth_green (hL : 0 < L) (u v : State L) :
    -(2 * Complex.I) * bracket (smooth u) (smooth v) =
      ⟪(trace u).1, (trace v).1⟫_ℂ - ⟪(trace u).2, (trace v).2⟫_ℂ := by
  change -(2 * Complex.I) * (⟪value u, imageH v⟫_ℂ - ⟪imageH u, value v⟫_ℂ) = _
  rw [← pairing_eq_inner hL (value_ae u) (imageH_ae v),
      ← pairing_eq_inner hL (imageH_ae u) (value_ae v), green hL]
  simp [trace, coords, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, boundary]
  ring

theorem smooth_weak_iff (hL : 0 < L) (U : Unitary2) (u : State L) :
    weak U (smooth u) ↔ trace u ∈ graph U := by
  rw [← adjoint_domain hL U u]
  simp only [weak, bracket, smooth, sub_eq_zero,
    pairing_eq_inner hL (value_ae _) (imageH_ae _),
    pairing_eq_inner hL (imageH_ae _) (value_ae _)]

def subtract (v : State L) (a : ℂ) (u : State L) : State L where
  u x := v.u x - a * u.u x
  d x := v.d x - a * u.d x
  dd x := v.dd x - a * u.dd x
  cu := v.cu.sub (continuousOn_const.mul u.cu)
  cd := v.cd.sub (continuousOn_const.mul u.cd)
  cdd := v.cdd.sub (continuousOn_const.mul u.cdd)
  hd x hx := (v.hd x hx).sub ((u.hd x hx).const_mul a)
  hdd x hx := (v.hdd x hx).sub ((u.hdd x hx).const_mul a)

lemma trace_subtract (v : State L) (a : ℂ) (u : State L) :
    trace (subtract v a u) = trace v - a • trace u := by
  apply Prod.ext <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    simp [trace, subtract, coords] <;> ring

lemma smooth_subtract (v : State L) (a : ℂ) (u : State L) :
    smooth (subtract v a u) = smooth v - a • smooth u := by
  apply Prod.ext
  · change value (subtract v a u) = value v - a • value u
    apply Lp.ext
    filter_upwards [value_ae (subtract v a u), Lp.coeFn_sub (value v) (a • value u),
      Lp.coeFn_smul a (value u), value_ae v, value_ae u] with x hx hy hz hv hu
    rw [hx, hy, Pi.sub_apply, hz, Pi.smul_apply, hv, hu, smul_eq_mul]
    rfl
  · change imageH (subtract v a u) = imageH v - a • imageH u
    apply Lp.ext
    filter_upwards [imageH_ae (subtract v a u), Lp.coeFn_sub (imageH v) (a • imageH u),
      Lp.coeFn_smul a (imageH u), imageH_ae v, imageH_ae u] with x hx hy hz hv hu
    rw [hx, hy, Pi.sub_apply, hz, Pi.smul_apply, hv, hu, smul_eq_mul]
    simp only [H, subtract]
    ring

lemma bracket_subtract (v : State L) (a : ℂ) (u : State L) (p : Pair L) :
    bracket (smooth (subtract v a u)) p =
      bracket (smooth v) p - conj a * bracket (smooth u) p := by
  rw [smooth_subtract]
  simp only [bracket, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    inner_sub_left, inner_smul_left]
  ring

lemma weak_decomposition (hL : 0 < L) (U : Unitary2) {p : Pair L} (hp : weak U p) :
    ∃ u : State L, trace u ∈ graph U ∧ residual (p - smooth u) := by
  obtain ⟨e, he⟩ := trace_onto hL (0, !₂[(1 : ℂ), 0])
  obtain ⟨f, hf⟩ := trace_onto hL (0, !₂[(0 : ℂ), 1])
  let y : V := !₂[2 * Complex.I * bracket (smooth e) p, 2 * Complex.I * bracket (smooth f) p]
  obtain ⟨u, hu⟩ := trace_onto hL (U.symm y, y)
  have ht : trace u ∈ graph U := by rw [hu, mem_graph]; exact (U.apply_symm_apply y).symm
  let r := p - smooth u
  have hr : weak U r := by
    intro v hv
    rw [show r = p - smooth u from rfl, bracket_sub, hp v hv,
      (smooth_weak_iff hL U u).mpr ht v hv, sub_zero]
  have hn : -(2 * Complex.I) ≠ 0 := by simp
  have hr0 : bracket (smooth e) r = 0 := by
    change bracket (smooth e) (p - smooth u) = _
    rw [bracket_sub, sub_eq_zero]
    apply mul_left_cancel₀ hn
    rw [smooth_green hL, he, hu]
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, y]
  have hr1 : bracket (smooth f) r = 0 := by
    change bracket (smooth f) (p - smooth u) = _
    rw [bracket_sub, sub_eq_zero]
    apply mul_left_cancel₀ hn
    rw [smooth_green hL, hf, hu]
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, y]
  refine ⟨u, ht, ?_⟩
  intro v
  let z := (trace v).2 - U (trace v).1
  let w := subtract (subtract v (z 0) e) (z 1) f
  have hw : trace w ∈ graph U := by
    rw [mem_graph, show w = subtract (subtract v (z 0) e) (z 1) f from rfl,
      trace_subtract, trace_subtract, he, hf]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [z]
  have h := hr w hw
  rw [show w = subtract (subtract v (z 0) e) (z 1) f from rfl,
    bracket_subtract, bracket_subtract, hr0, hr1, mul_zero, mul_zero, sub_zero, sub_zero] at h
  exact h

lemma test_modes (hL : 0 < L) (θ : ℝ) (p : Pair L)
    (hp : ∀ n : ℤ, bracket (smooth (eigenstate L θ n)) p = 0) :
    solution hL θ p.1 p.2 := by
  intro n
  let u := eigenstate L θ n
  have hv : value u = intervalBasis hL θ n :=
    Lp.ext ((value_ae u).trans (basis_ae hL θ n).symm)
  have hg : imageH u = (energy L θ n : ℂ) • intervalBasis hL θ n := by
    apply Lp.ext
    filter_upwards [imageH_ae u, Lp.coeFn_smul (energy L θ n : ℂ) (intervalBasis hL θ n),
      basis_ae hL θ n] with x hx hy hz
    rw [hx, hy, Pi.smul_apply, hz, smul_eq_mul, energy, Complex.ofReal_pow]
    exact (bloch_eigenstate hL θ n).2 x
  have h : ⟪value u, p.2⟫_ℂ - ⟪imageH u, p.1⟫_ℂ = 0 := hp n
  rw [hv, hg, inner_smul_left, Complex.conj_ofReal, sub_eq_zero] at h
  exact h

lemma residual_diagonal (hL : 0 < L) (p : Pair L) (hp : residual p) :
    solution hL 0 p.1 p.2 := test_modes hL 0 p fun _ => hp _

/-- For a common angle the weak and spectral realisations agree on
their whole domain, including nonsmooth vectors. -/
theorem weak_twist_iff (hL : 0 < L) (θ : ℝ) (p : Pair L) :
    weak (twist θ) p ↔ solution hL θ p.1 p.2 := by
  constructor
  · exact fun h => test_modes hL θ p fun n => h _ (bloch_eigenstate hL θ n).1
  · intro h u hu
    exact sub_eq_zero.mpr ((diagonal_adjoint _ _ _ _).mpr h _ _
      (smooth_solution hL θ u ((twist_iff θ u).mp hu)))

/-- The Hilbert adjoint of the smooth U-domain equals its own adjoint.
The test pairs on both sides are unrestricted L² pairs. -/
theorem weak_self_adjoint (hL : 0 < L) (U : Unitary2) (p : Pair L) :
    (∀ q : Pair L, weak U q → bracket q p = 0) ↔ weak U p := by
  constructor
  · exact fun h u hu => h _ ((smooth_weak_iff hL U u).mpr hu)
  · intro hp q hq
    obtain ⟨u, hu, hpu⟩ := weak_decomposition hL U hp
    obtain ⟨v, hv, hqv⟩ := weak_decomposition hL U hq
    have hpp := residual_diagonal hL _ hpu
    have hqq := residual_diagonal hL _ hqv
    have he : bracket (q - smooth v) (p - smooth u) = 0 :=
      sub_eq_zero.mpr ((diagonal_adjoint _ _ _ _).mpr hpp _ _ hqq)
    rw [bracket_sub] at he
    have h3 : bracket (q - smooth v) (smooth u) = 0 := bracket_flip (hqv u)
    rw [h3, sub_zero] at he
    have hh := bracket_flip he
    rw [bracket_sub] at hh
    rw [bracket_flip (hp v hv), sub_zero] at hh
    exact bracket_flip hh


/-! ## Density and uniqueness of the weak image

Multiplying each Fourier mode by x²(L−x)² gives a smooth test state
whose value and first derivative vanish at either end. The multiplier
is nonzero almost everywhere. These tests are enough for every U.
-/

def product (u v : State L) : State L where
  u x := u.u x * v.u x
  d x := u.d x * v.u x + u.u x * v.d x
  dd x := (u.dd x * v.u x + u.d x * v.d x) + (u.d x * v.d x + u.u x * v.dd x)
  cu := u.cu.mul v.cu
  cd := (u.cd.mul v.cu).add (u.cu.mul v.cd)
  cdd := ((u.cdd.mul v.cu).add (u.cd.mul v.cd)).add ((u.cd.mul v.cd).add (u.cu.mul v.cdd))
  hd x hx := (u.hd x hx).mul (v.hd x hx)
  hdd x hx := ((u.hdd x hx).mul (v.hd x hx)).add ((u.hd x hx).mul (v.hdd x hx))

def window (L : ℝ) : State L :=
  let v := cubic L 0 L (-1) 0
  product v v

lemma window_value (L x : ℝ) : (window L).u x = ((x : ℂ) * (L - (x : ℂ))) ^ 2 := by
  simp [window, product, cubic]
  ring

lemma window_trace (u : State L) : trace (product (window L) u) = 0 := by
  apply Prod.ext <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    simp [window, product, cubic, trace, coords] <;> ring

lemma weighted_mem (f : IntervalL2 L) :
    MemLp (fun x => conj ((window L).u x) * f x) 2 (volume.restrict (Ioc 0 L)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (window L).cu
  have hc := ((window L).cu.mono Ioc_subset_Icc_self).aestronglyMeasurable
    (μ := volume) measurableSet_Ioc
  refine ((Lp.memLp f).const_mul (C : ℂ)).of_le
    (hc.star.mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hC x (Ioc_subset_Icc_self hx)).trans (le_abs_self C))
    (norm_nonneg _)

theorem smooth_total (hL : 0 < L) (U : Unitary2) (f : IntervalL2 L)
    (hf : ∀ u : State L, trace u ∈ graph U → ⟪value u, f⟫_ℂ = 0) : f = 0 := by
  let g := (weighted_mem f).toLp _
  have hg : g =ᵐ[volume.restrict (Ioc 0 L)] fun x => conj ((window L).u x) * f x :=
    (weighted_mem f).coeFn_toLp
  have hb (n : ℤ) : ⟪intervalBasis hL 0 n, g⟫_ℂ = 0 := by
    let u := product (window L) (eigenstate L 0 n)
    have hu : trace u ∈ graph U := by rw [show trace u = 0 from window_trace _]; exact zero_mem _
    rw [← hf u hu, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [basis_ae hL 0 n, hg, value_ae u] with x hx hy hz
    rw [RCLike.inner_apply, RCLike.inner_apply, hx, hy, hz]
    change conj ((window L).u x) * f x * conj (mode L 0 n x) =
      f x * conj ((window L).u x * mode L 0 n x)
    rw [map_mul]
    ring
  have hgz : g = 0 := by
    apply (intervalBasis hL 0).repr.injective
    rw [map_zero]
    apply lp.ext
    funext n
    exact ((intervalBasis hL 0).repr_apply_apply g n).trans (hb n)
  rw [hgz] at hg
  apply Lp.ext
  filter_upwards [hg, Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc 0 L)),
    (volume.restrict (Ioc 0 L)).ae_ne 0, (volume.restrict (Ioc 0 L)).ae_ne L]
    with x hx hz hx0 hxL
  have hn : (window L).u x ≠ 0 := by
    rw [window_value]
    exact pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx0)
      (sub_ne_zero.mpr (fun e => hxL (Complex.ofReal_injective e.symm))))
  rw [hz] at hx ⊢
  exact (mul_eq_zero.mp hx.symm).resolve_left (by simpa using hn)

theorem weak_single_valued (hL : 0 < L) (U : Unitary2) (x y z : IntervalL2 L)
    (hy : weak U (x, y)) (hz : weak U (x, z)) : y = z := by
  apply sub_eq_zero.mp
  apply smooth_total hL U
  intro u hu
  rw [inner_sub_right, sub_eq_zero]
  exact (sub_eq_zero.mp (hy u hu)).trans (sub_eq_zero.mp (hz u hu)).symm

/-! ## Wave packets on a circle of circumference 2π -/

open scoped lp
local instance twoPiPositive : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

abbrev Angular := Lp ℂ 2 (@AddCircle.haarAddCircle (2 * π) twoPiPositive)

def floquet : ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] Angular := fourierBasis.repr.symm

theorem single_mode (n : ℤ) :
    floquet (lp.single 2 n 1) =ᵐ[AddCircle.haarAddCircle] fourier n := by
  rw [floquet, HilbertBasis.repr_symm_single, coe_fourierBasis]
  exact coeFn_fourierLp 2 n

/-- Synthesis is in L², without an assertion of pointwise convergence. -/
theorem wave_packet (a : ℓ²(ℤ, ℂ)) :
    HasSum (fun n => a n • fourierLp 2 n) (floquet a) := by
  have h := fourierBasis.hasSum_repr (floquet a)
  simpa only [floquet, LinearIsometryEquiv.apply_symm_apply, coe_fourierBasis] using h

/-- The factor 1/(2π) is fixed by the normalisation of Haar measure. -/
theorem angular_pairing (f g : Angular) :
    ⟪f, g⟫_ℂ = (2 * π)⁻¹ • ∫ x in (0 : ℝ)..(2 * π),
      conj (f (x : AddCircle (2 * π))) * g (x : AddCircle (2 * π)) := by
  rw [L2.inner_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.integral_preimage (2 * π) 0, zero_add,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [RCLike.inner_apply, mul_comm]

/-- Normalized Parseval for normalizable `ℓ²` wave packets on the fixed `2π` circle.
This is a Hilbert-space analogue of the integer-phase calculation in EQ-11, not a proof of
EQ-11's gauge-field functional integral or its nonnormalizable `2π δ(θⁱ−θʲ) δ_ab` overlap;
`Ai:2024vfa#LIMIT-03` remains outside this model. -/
theorem smeared_orthogonality (a b : ℓ²(ℤ, ℂ)) :
    (2 * π)⁻¹ • (∫ x in (0 : ℝ)..(2 * π),
      conj (floquet a (x : AddCircle (2 * π))) * floquet b (x : AddCircle (2 * π))) =
      ∑' n : ℤ, conj (a n) * b n := by
  rw [← angular_pairing, floquet.inner_map_map, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply, mul_comm]

/-- Source link for `common_phase_iff`. R001-76 review amendment by
@philip-soerensen-physics / mistral-5-flash / max: ASSUMP-06 and ASSUMP-07 are
source-context inputs, not a gauge slice or measure constructed or proved by this
one-dimensional model. The original declaration signature is retained; only the registry
links and this correction note were added by the reviewer. -/
def traceProvenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.Extensions.common_phase_iff"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 462, lineEnd := 466,
              latexLabel := some "product:function:phase2" }
  assumptions := ["Ai:2024vfa#ASSUMP-06", "Ai:2024vfa#ASSUMP-07"]
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.3-astra", reasoningEffort := .unknown }

/-- Review-added registry link for the existing CLAIM-06 references to `twist_iff` and
`common_phase_iff`. The `signedBy` field identifies the original declaration author, not
the reviewer who added this metadata. R001-76 amendment by @philip-soerensen-physics /
mistral-5-flash / max: ASSUMP-08 and ASSUMP-09 remain source context; the Gauss-law and
boundary-generator setting is not formalized here. -/
def claim06Provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-06"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.Extensions.common_phase_iff"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 135, lineEnd := 135 }
  assumptions := ["Ai:2024cnp#ASSUMP-08", "Ai:2024cnp#ASSUMP-09"]
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.3-astra", reasoningEffort := .unknown }

/-- Source link for `smeared_orthogonality`. R001-76 review amendment by
@philip-soerensen-physics / mistral-5-flash / max: ASSUMP-08 and LIMIT-01/LIMIT-03 are
preserved explicitly. In particular, LIMIT-03's nonnormalizable distributional overlap is
not the normalizable circle Parseval theorem proved here. The original declaration
signature is retained; only the registry links and this correction note were added by the
reviewer. -/
def provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.Extensions.smeared_orthogonality"
  kind := .extension
  source := { inspireKey := "Ai:2024vfa", arxivEprint := "2403.00747v1",
              file := "torus.tex", lineStart := 398, lineEnd := 405,
              latexLabel := some "prod:nonnormalizable" }
  assumptions := ["Ai:2024vfa#ASSUMP-08"]
  validityLimits := ["Ai:2024vfa#LIMIT-01", "Ai:2024vfa#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.3-astra", reasoningEffort := .unknown }

end LeanHEP.Topics.StrongCP.BlochBoundary.Extensions
end
