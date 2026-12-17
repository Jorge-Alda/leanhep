/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Countable spectral projection and a continuous threshold

T001-65 extends T001-58. The source is Ai:2022htq (arXiv:2205.15093v1),
`CP_proceedings_arxiv.tex` L86–88 (EQ-04), L90–93 (EQ-05 and ASSUMP-03)
and L104–110 (EQ-06). The energy basis encodes completeness. A second Hilbert
basis resolves each boundary. No field eigenstates or path integrals enter.

* A lower energy bound and nonnegative time give a bounded diagonal semigroup.
  The spectral sum followed by the two boundary sums converges to the vacuum
  amplitude without a trace-class hypothesis. The proof uses three separate
  resolutions of the identity.
* Unconditional summation of all three indices has its own exact criterion.
* For a finite Borel measure the rescaled amplitude sees exactly the mass
  of the threshold singleton, even without a spectral gap.

Signed by @philip-soerensen-physics with GPT-6.3-Astra at Ultra effort.
-/

namespace LeanHEP.Topics.StrongCP.SpectralProjection

open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate lp

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e b : HilbertBasis ℕ ℂ H) (E : ℕ → ℝ)

/-- Scalar evolution on each energy level. -/
def weight (T : ℝ) (n : ℕ) : ℂ := Real.exp (-(E n * T))

/-- The diagonal semigroup acts on the whole Hilbert space for nonnegative time
when the spectrum is bounded below by the reference energy. -/
def evolution (hE : ∀ n, E 0 ≤ E n) (T : ℝ) (hT : 0 ≤ T) : H →L[ℂ] H :=
  let D := lp.mapCLM 2 (fun n => weight E T n • ContinuousLinearMap.id ℂ ℂ)
    (Real.exp_pos (-(E 0 * T))).le (fun n => by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
      simp only [weight, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hE n) hT)))
  e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.comp e.repr.toContinuousLinearEquiv.toContinuousLinearMap)

variable (hE : ∀ n, E 0 ≤ E n) (T : ℝ) (hT : 0 ≤ T)

lemma coeff_evolution (x : H) (n : ℕ) :
    e.repr (evolution e E hE T hT x) n = weight E T n * e.repr x n := by
  unfold evolution
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem evolution_zero (x : H) : evolution e E hE 0 le_rfl x = x := by
  apply e.repr.injective
  apply lp.ext
  funext n
  simp [coeff_evolution, weight]

theorem evolution_add (S : ℝ) (hS : 0 ≤ S) (x : H) :
    evolution e E hE (T + S) (add_nonneg hT hS) x =
      evolution e E hE T hT (evolution e E hE S hS x) := by
  apply e.repr.injective
  apply lp.ext
  funext n
  simp only [coeff_evolution, weight, mul_add, neg_add, Real.exp_add, Complex.ofReal_mul,
    mul_assoc]

theorem evolution_basis (n : ℕ) :
    evolution e E hE T hT (e n) = weight E T n • e n := by
  apply e.repr.injective
  apply lp.ext
  funext m
  rw [coeff_evolution, map_smul, e.repr_self]
  by_cases hm : m = n <;> simp [lp.single_apply, hm]

/-- EQ-04 at finite time, including degenerate ground spaces. -/
theorem vacuum_amplitude :
    ⟪e 0, evolution e E hE T hT (e 0)⟫_ℂ = (Real.exp (-(E 0 * T)) : ℂ) := by
  rw [evolution_basis, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
  simp [weight]

/-- Resolving a bounded operator on its input side preserves Hilbert convergence. -/
theorem resolve_input (A : H →L[ℂ] H) (x y : H) :
    HasSum (fun j => ⟪x, A (b j)⟫_ℂ * ⟪b j, y⟫_ℂ) ⟪x, A y⟫_ℂ := by
  let L := (innerSL ℂ x).comp A
  have h := (b.hasSum_repr y).map L L.continuous
  simpa only [Function.comp_def, L, ContinuousLinearMap.comp_apply, map_smul,
    innerSL_apply_apply, smul_eq_mul, HilbertBasis.repr_apply_apply, mul_comm] using h

/-- Each fixed boundary kernel, expanded in energy levels as in EQ-05. -/
def term (i j n : ℕ) : ℂ := ⟪b i, e n⟫_ℂ * ⟪e n, b j⟫_ℂ * weight E T n

theorem kernel_hasSum (i j : ℕ) :
    HasSum (term e b E T i j) ⟪b i, evolution e E hE T hT (b j)⟫_ℂ := by
  refine (resolve_input e (evolution e E hE T hT) (b i) (b j)).congr_fun fun n => ?_
  rw [evolution_basis, inner_smul_right]
  unfold term
  ring

/-- The two boundary sums with the energy sum innermost. -/
def projection : ℂ := ∑' i, ∑' j,
  ⟪e 0, b i⟫_ℂ * (∑' n, term e b E T i j n) * ⟪b j, e 0⟫_ℂ

theorem boundary_row (i : ℕ) :
    HasSum (fun j => ⟪e 0, b i⟫_ℂ * (∑' n, term e b E T i j n) * ⟪b j, e 0⟫_ℂ)
      (⟪e 0, b i⟫_ℂ * ⟪b i, evolution e E hE T hT (e 0)⟫_ℂ) := by
  simp_rw [fun j => (kernel_hasSum e b E hE T hT i j).tsum_eq, mul_assoc]
  exact (resolve_input b (evolution e E hE T hT) (b i) (e 0)).mul_left _

/-- EQ-06, in iterated order. Every scalar sum is absolutely convergent at its
own stage. No exchange of three sums is used. -/
theorem boundary_hasSum (hE : ∀ n, E 0 ≤ E n) (hT : 0 ≤ T) :
    HasSum (fun i => ∑' j, ⟪e 0, b i⟫_ℂ * (∑' n, term e b E T i j n) * ⟪b j, e 0⟫_ℂ)
      (Real.exp (-(E 0 * T)) : ℂ) := by
  simp_rw [fun i => (boundary_row e b E hE T hT i).tsum_eq]
  rw [← vacuum_amplitude e E hE T hT]
  exact b.hasSum_inner_mul_inner _ _

theorem projection_eq (hE : ∀ n, E 0 ≤ E n) (hT : 0 ≤ T) :
    projection e b E T = (Real.exp (-(E 0 * T)) : ℂ) :=
  (boundary_hasSum e b E T hE hT).tsum_eq

/-! ## Exact criterion for unconditional summation -/

/-- Vacuum overlap against level `n` at a single boundary. -/
def overlap (n i : ℕ) : ℂ := ⟪e 0, b i⟫_ℂ * ⟪b i, e n⟫_ℂ

def mass (n : ℕ) : ℝ := ∑' i, ‖overlap e b n i‖

lemma overlap_summable (n : ℕ) : Summable (fun i => ‖overlap e b n i‖) :=
  (b.summable_inner_mul_inner (e 0) (e n)).norm

lemma mass_bounds (n : ℕ) : 0 ≤ mass e b n ∧ mass e b n ≤ 1 := by
  refine ⟨tsum_nonneg fun _ => norm_nonneg _, ?_⟩
  have ha := ((b.hasSum_norm_inner_sq (e 0)).add (b.hasSum_norm_inner_sq (e n))).mul_right
    (1 / 2 : ℝ)
  have he : (‖e 0‖ ^ 2 + ‖e n‖ ^ 2) * (1 / 2 : ℝ) = 1 := by
    rw [e.orthonormal.norm_eq_one, e.orthonormal.norm_eq_one]
    norm_num
  rw [← he, ← ha.tsum_eq]
  refine (overlap_summable e b n).tsum_le_tsum (fun i => ?_) ha.summable
  rw [overlap, norm_mul, norm_inner_symm]
  nlinarith [sq_nonneg (‖⟪b i, e 0⟫_ℂ‖ - ‖⟪b i, e n⟫_ℂ‖)]

/-- A single term of the fully expanded sum, indexed by energy and both endpoints. -/
def triple (p : ℕ × ℕ × ℕ) : ℂ :=
  overlap e b p.1 p.2.1 * star (overlap e b p.1 p.2.2) * weight E T p.1

theorem triple_eq (n i j : ℕ) :
    triple e b E T (n,i,j) = ⟪e 0, b i⟫_ℂ * term e b E T i j n * ⟪b j, e 0⟫_ℂ := by
  simp only [triple, overlap, term, star_mul, Complex.star_def, inner_conj_symm]
  ring

lemma conj_square_sum {f : ℕ → ℂ} {z : ℂ} (h : HasSum f z) (v : ℂ) :
    HasSum (fun p : ℕ × ℕ => f p.1 * star (f p.2) * v) (z * star z * v) := by
  have hs : Summable (fun p : ℕ × ℕ => f p.1 * star (f p.2)) :=
    summable_mul_of_summable_norm (f := f) (g := fun j => star (f j))
      h.summable.norm h.star.summable.norm
  exact (h.mul h.star hs).mul_right v

/-- Resolving the endpoints *first*, at each fixed energy, always works.
No energy lower bound or time restriction is needed in this order. -/
theorem endpoints_first (n : ℕ) :
    HasSum (fun p : ℕ × ℕ => triple e b E T (n,p))
      (if n = 0 then weight E T 0 else 0) := by
  have h : HasSum (overlap e b n) ⟪e 0, e n⟫_ℂ := b.hasSum_inner_mul_inner (e 0) (e n)
  have hm : ⟪e 0, e n⟫_ℂ * star ⟪e 0, e n⟫_ℂ * weight E T n =
      if n = 0 then weight E T 0 else 0 := by
    rw [orthonormal_iff_ite.mp e.orthonormal]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, Ne.symm hn]
  rw [← hm]
  exact conj_square_sum h (weight E T n)

theorem endpoints_then_energy :
    HasSum (fun n => ∑' p : ℕ × ℕ, triple e b E T (n,p)) (weight E T 0) := by
  simp_rw [fun n => (endpoints_first e b E T n).tsum_eq]
  exact hasSum_ite_eq _ _

lemma endpoints_mass (n : ℕ) :
    HasSum (fun p : ℕ × ℕ => ‖triple e b E T (n,p)‖)
      (mass e b n ^ 2 * Real.exp (-(E n * T))) := by
  have h := overlap_summable e b n
  have hp : 0 ≤ fun i => ‖overlap e b n i‖ := fun _ => norm_nonneg _
  rw [sq]
  have s := (h.hasSum.mul h.hasSum (h.mul_of_nonneg h hp hp)).mul_right
    (Real.exp (-(E n * T)))
  simpa only [triple, norm_mul, norm_star, weight, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mass] using s

/-- A necessary and sufficient scalar test for full Fubini, including both endpoints
and every energy level. -/
theorem absolute_iff :
    Summable (triple e b E T) ↔
      Summable (fun n => mass e b n ^ 2 * Real.exp (-(E n * T))) := by
  rw [← summable_norm_iff, summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  simp_rw [fun n => (endpoints_mass e b E T n).tsum_eq]
  exact and_iff_right (fun n => (endpoints_mass e b E T n).summable)

/-- When the scalar test succeeds every unconditional rearrangement gives EQ-04. -/
theorem full_projection_iff :
    HasSum (triple e b E T) (weight E T 0) ↔
      Summable (fun n => mass e b n ^ 2 * Real.exp (-(E n * T))) := by
  rw [← absolute_iff]
  refine ⟨HasSum.summable, fun h => ?_⟩
  have heq : ∑' p, triple e b E T p = weight E T 0 :=
    h.tsum_prod.trans (endpoints_then_energy e b E T).tsum_eq
  exact heq ▸ h.hasSum

theorem full_projection_of_trace (hs : Summable (fun n => Real.exp (-(E n * T)))) :
    HasSum (triple e b E T) (weight E T 0) := by
  apply (full_projection_iff e b E T).mpr
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  have h := mass_bounds e b n
  exact mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ h.1 h.2)

/-- The trace test is only sufficient. For coincident bases and a completely
degenerate spectrum, the fully expanded sum is supported at one triple. -/
theorem flat_identity :
    HasSum (triple e e (fun _ => 0) 1) 1 ∧
    ¬ Summable (fun _ : ℕ => Real.exp (-(0 * (1 : ℝ)))) := by
  constructor
  · have heq : weight (fun _ => 0) 1 0 = 1 := by simp [weight]
    rw [← heq, full_projection_iff]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.congr fun n => ?_
    have h : mass e e n = if n = 0 then 1 else 0 := by
      unfold mass overlap
      simp only [orthonormal_iff_ite.mp e.orthonormal, ite_mul, one_mul, zero_mul,
        apply_ite norm, norm_zero]
      by_cases hn : n = 0 <;> simp [hn, eq_comm]
    rw [h]
    split <;> simp
  · simp [summable_const_iff]

/-- At unit kernel, a phase `i` on the final weight requires its conjugate on
the initial side. Using that same phase twice would reverse the sign. -/
theorem endpoint_phase :
    Complex.I * conj Complex.I = 1 ∧ Complex.I * Complex.I = -1 := by
  simp [Complex.conj_I, Complex.I_mul_I]

/-! ## A finite Borel spectrum at and above the threshold -/

variable (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ)

/-- The unscaled spectral integral with lower endpoint `a`. -/
def amplitude (t : ℝ) : ℝ := ∫ x in Set.Ici a, Real.exp (-(x * t)) ∂μ

theorem integrable_amplitude (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun x => Real.exp (-(x * t))) (Set.Ici a) μ := by
  refine (integrable_const (Real.exp (-(a * t)))).mono'
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x * t)))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ici] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hx ht))

omit [IsFiniteMeasure μ] in
lemma scaled_amplitude (t : ℝ) :
    Real.exp (a * t) * amplitude μ a t =
      ∫ x in Set.Ici a, Real.exp (-((x - a) * t)) ∂μ := by
  rw [amplitude, ← integral_const_mul]
  congr 1
  funext x
  rw [← Real.exp_add]
  congr 1
  ring

/-- No gap is needed. A point mass survives with exactly its own coefficient. -/
theorem threshold_limit :
    Tendsto (fun t => Real.exp (a * t) * amplitude μ a t) atTop (𝓝 (μ.real {a})) := by
  let ν := μ.restrict (Set.Ici a)
  have heq : (∫ x, ({a} : Set ℝ).indicator (1 : ℝ → ℝ) x ∂ν) = μ.real {a} := by
    rw [integral_indicator_one (measurableSet_singleton a), Measure.real_def,
      Measure.real_def, Measure.restrict_apply (measurableSet_singleton a),
      Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr Set.self_mem_Ici)]
  simp_rw [scaled_amplitude]
  rw [← heq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun t => (by fun_prop : Continuous
      (fun x : ℝ => Real.exp (-((x - a) * t)))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ici] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hx) ht))
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ici] with x hx
    rcases (show a ≤ x from hx).eq_or_lt with h | h
    · subst x
      simp
    · rw [Set.indicator_of_notMem (show x ∉ ({a} : Set ℝ) from h.ne')]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.mpr h))

theorem threshold_atom (ha : μ {a} ≠ 0) :
    0 < μ.real {a} ∧
    Tendsto (fun t => Real.exp (a * t) * amplitude μ a t) atTop (𝓝 (μ.real {a})) :=
  ⟨ENNReal.toReal_pos ha (measure_lt_top _ _).ne, threshold_limit μ a⟩

/-- Absolute continuity on even a single neighbourhood of the threshold suffices. -/
theorem threshold_ac {s : Set ℝ} (ha : a ∈ s)
    (hac : μ.restrict s ≪ (volume : Measure ℝ)) :
    Tendsto (fun t => Real.exp (a * t) * amplitude μ a t) atTop (𝓝 0) := by
  have hn := hac (measure_singleton a)
  rw [Measure.restrict_apply (measurableSet_singleton a),
    Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr ha)] at hn
  simpa [Measure.real_def, hn] using threshold_limit μ a

/-! ## Failure of the spectral-first order without control of the weights

Use two genuine orthonormal bases in ℓ². Reflect the coordinate basis in the line
spanned by `v n = 2⁻ⁿ`. Take energies `log (v n ^ 2)`, unbounded below, at time 1.
The growing reciprocal square cancels both geometric tails. At every fixed pair
of endpoints the spectral summand is eventually a nonzero constant. The swapped
order still gives 1 by orthogonality. This leaves the bounded semigroup regime:
the example tests dropping the energy bound, not a failure within that regime.
-/

namespace Failure

abbrev Space := ℓ²(ℕ, ℂ)

def q (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma q_pos (n : ℕ) : 0 < q n := by unfold q; positivity

def v : Space := ⟨fun n => (q n : ℂ), by
  apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr
  have hs := summable_geometric_of_lt_one (r := (1 / 2 : ℝ) ^ 2)
    (by norm_num) (by norm_num)
  refine hs.congr fun n => ?_
  simp only [Complex.norm_real, Real.norm_of_nonneg (q_pos n).le]
  simp [q, ← pow_mul, Nat.mul_comm]⟩

lemma v_ne : v ≠ 0 := by
  intro hv
  have hc : v 0 = 0 := by rw [hv]; rfl
  change (q 0 : ℂ) = 0 at hc
  exact (q_pos 0).ne' (by exact_mod_cast hc)

def energy : ℕ → ℝ := fun n => Real.log (q n ^ 2)

def levels : HilbertBasis ℕ ℂ Space :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ Space)

def boundary : HilbertBasis ℕ ℂ Space :=
  HilbertBasis.ofRepr (ℂ ∙ v).reflection

def c (i : ℕ) : ℂ := 2 * (q i : ℂ) / (‖v‖ : ℂ) ^ 2

lemma c_ne (i : ℕ) : c i ≠ 0 := by
  have hq : (q i : ℂ) ≠ 0 := by exact_mod_cast (q_pos i).ne'
  have hv : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr v_ne
  unfold c
  exact div_ne_zero (mul_ne_zero (by norm_num) hq) (pow_ne_zero _ hv)

lemma off_diag {i n : ℕ} (h : i ≠ n) :
    ⟪boundary i, levels n⟫_ℂ = c i * (q n : ℂ) := by
  rw [← boundary.repr_apply_apply, ← levels.repr_symm_single]
  change ((ℂ ∙ v).reflection (lp.single 2 n (1 : ℂ) : Space)) i = _
  rw [Submodule.reflection_singleton_apply, lp.inner_single_right, RCLike.inner_apply,
    two_smul, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_eq_of_ne h]
  change 1 * conj (q n : ℂ) / _ * (q i : ℂ) + 1 * conj (q n : ℂ) / _ * (q i : ℂ) - 0 = _
  rw [Complex.conj_ofReal, c]
  ring!

lemma off_diag_rev {i n : ℕ} (h : i ≠ n) :
    ⟪levels n, boundary i⟫_ℂ = conj (c i) * (q n : ℂ) := by
  rw [← inner_conj_symm, off_diag h, map_mul, Complex.conj_ofReal]

lemma weight_eq (n : ℕ) : weight energy 1 n = ((q n : ℂ) ^ 2)⁻¹ := by
  simp only [weight, energy, mul_one, Real.exp_neg, Real.exp_log (pow_pos (q_pos n) 2),
    Complex.ofReal_inv, Complex.ofReal_pow]

lemma tail (i j : ℕ) :
    ∀ᶠ n in atTop, term levels boundary energy 1 i j n = c i * conj (c j) := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  rw [term, off_diag hi.ne, off_diag_rev hj.ne, weight_eq]
  have hq : (q n : ℂ) ≠ 0 := by exact_mod_cast (q_pos n).ne'
  field_simp

lemma kernel_diverges (i j : ℕ) : ¬ Summable (term levels boundary energy 1 i j) := by
  intro h
  have ht : Tendsto (term levels boundary energy 1 i j) atTop (𝓝 (c i * conj (c j))) :=
    tendsto_const_nhds.congr' ((tail i j).mono (fun _ h => h.symm))
  exact mul_ne_zero (c_ne i) ((map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr (c_ne j))
    (tendsto_nhds_unique ht h.tendsto_atTop_zero)

theorem no_fubini : ¬ Summable (triple levels boundary energy 1) := by
  intro h
  have hs := h.comp_injective (i := fun n => (n,1,1)) (by
    intro m n hmn; exact congrArg Prod.fst hmn)
  have hc : ⟪boundary 1, levels 0⟫_ℂ ≠ 0 := by
    rw [off_diag (by decide : (1 : ℕ) ≠ 0)]
    simpa [q] using c_ne 1
  have hc' : ⟪levels 0, boundary 1⟫_ℂ ≠ 0 := by
    rw [← inner_conj_symm]
    exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hc
  apply kernel_diverges 1 1
  refine ((hs.mul_left (⟪levels 0, boundary 1⟫_ℂ)⁻¹).mul_right
    (⟪boundary 1, levels 0⟫_ℂ)⁻¹).congr fun n => ?_
  rw [Function.comp_apply, triple_eq]
  field_simp

/-- Each kernel `tsum` takes the default value zero on a divergent family.
Only the endpoint-first sum on the right is an actual convergent evaluation. -/
theorem order_failure :
    projection levels boundary energy 1 = 0 ∧
    HasSum (fun n => ∑' p : ℕ × ℕ, triple levels boundary energy 1 (n,p)) 1 := by
  constructor
  · simp [projection, fun i j => tsum_eq_zero_of_not_summable (kernel_diverges i j)]
  · simpa [weight, energy, q] using endpoints_then_energy levels boundary energy 1

end Failure


/-! ## Source links -/

/-- The source uses a normalized vacuum eigenvector. The model additionally fixes
an energy basis, a lower bound and nonnegative time. -/
def vacuum_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-04"
  leanDecl := "LeanHEP.Topics.StrongCP.SpectralProjection.vacuum_amplitude"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 86
    lineEnd := 88
    latexLabel := some "eq:ZQCD"
  }
  assumptions := ["Ai:2022htq#ASSUMP-03"]
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .unknown
  }

def kernel_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.SpectralProjection.kernel_hasSum"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 90
    lineEnd := 92
    latexLabel := some "eq:pathint"
  }
  assumptions := ["Ai:2022htq#ASSUMP-03"]
  signedBy := vacuum_provenance.signedBy

def projection_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.SpectralProjection.projection_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 104
    lineEnd := 110
    latexLabel := some "eq:pathint2"
  }
  assumptions := ["Ai:2022htq#ASSUMP-03", "Ai:2022htq#ASSUMP-05"]
  signedBy := vacuum_provenance.signedBy

end

end LeanHEP.Topics.StrongCP.SpectralProjection
