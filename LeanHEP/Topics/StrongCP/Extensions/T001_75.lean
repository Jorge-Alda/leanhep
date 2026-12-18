/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_65
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Insertion ratios and the lower end of the spectrum

We extend the spectral model of T001-65. The source is Ai:2022htq
(arXiv:2205.15093v1), `CP_proceedings_arxiv.tex` L86–88 (EQ-04),
L90–93 (EQ-05 and ASSUMP-03) and L104–110 (EQ-06).

In the countable case completeness is encoded by a Hilbert basis. We keep
both boundary vectors and insert a bounded operator at half the propagation
time. In the integral model we state separately the hypothesis that the
measure gives positive weight to every right neighbourhood of the lower end.
Neither construction involves a path integral over field eigenstates.

Signed by @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.Insertion

open Filter Topology MeasureTheory SpectralProjection
open scoped InnerProductSpace ComplexConjugate NNReal

noncomputable section

section Discrete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : HilbertBasis ℕ ℂ H) (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n)

/-- Keep all coordinates with the lowest energy, including degeneracies. -/
def ground (v : H) : H :=
  let D := lp.mapCLM 2
    (fun n => if E n = E 0 then ContinuousLinearMap.id ℂ ℂ else 0)
    (show (0 : ℝ) ≤ 1 by norm_num) (fun n => by split <;> simp)
  e.repr.symm (D (e.repr v))

lemma coeff_ground (v : H) (n : ℕ) :
    e.repr (ground e E v) n = if E n = E 0 then e.repr v n else 0 := by
  unfold ground
  dsimp only
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (if E n = E 0 then ContinuousLinearMap.id ℂ ℂ else 0) (e.repr v n) = _
  split <;> rfl

/-- Each propagator in the numerator runs for half the total time. -/
def halfStep (t : ℝ≥0) : H →L[ℂ] H :=
  evolution e E hE (t / 2 : ℝ) (by positivity)

def scale (t : ℝ≥0) : ℂ := Real.exp (E 0 * (t / 2 : ℝ))

def shifted (v : H) (t : ℝ≥0) : H := scale E t • halfStep e E hE t v

lemma coeff_shifted (v : H) (n : ℕ) (t : ℝ≥0) :
    e.repr (shifted e E hE v t) n =
      (Real.exp (-((E n - E 0) * (t / 2 : ℝ))) : ℂ) * e.repr v n := by
  rw [shifted, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, halfStep,
    coeff_evolution, ← mul_assoc, scale, weight, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

/-- Strong convergence of the rescaled half-step. Parseval provides a
summable majorant even if the excited energies accumulate at the minimum. -/
theorem shifted_limit (v : H) :
    Tendsto (shifted e E hE v) atTop (𝓝 (ground e E v)) := by
  let F (t : ℝ≥0) (n : ℕ) :=
    ‖e.repr (shifted e E hE v t - ground e E v) n‖ ^ 2
  have he (t : ℝ≥0) (n : ℕ) : F t n =
      if E n = E 0 then 0 else
        (Real.exp (-((E n - E 0) * (t / 2 : ℝ))) * ‖e.repr v n‖) ^ 2 := by
    unfold F
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, coeff_shifted, coeff_ground]
    split
    · next hn => simp [hn]
    · rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hlim : Tendsto (fun t => ∑' n, F t n) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (e.summable_norm_inner_sq v)
    · intro n
      simp_rw [he]
      split
      · exact tendsto_const_nhds
      · next hn =>
        have ht : Tendsto (fun t : ℝ≥0 => (t / 2 : ℝ)) atTop atTop :=
          (NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (by norm_num)
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (ht.const_mul_atTop (sub_pos.mpr (lt_of_le_of_ne (hE n) (Ne.symm hn))))
        simpa [Function.comp_def] using (h.mul_const ‖e.repr v n‖).pow 2
    · refine Eventually.of_forall fun t n => ?_
      rw [he, ← e.repr_apply_apply]
      split
      · simp
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hle := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
          (mul_nonneg (sub_nonneg.mpr (hE n)) (show (0 : ℝ) ≤ t / 2 by positivity)))
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_of_le_one_left (norm_nonneg _) hle) 2
  have heq (t : ℝ≥0) : ∑' n, F t n = ‖shifted e E hE v t - ground e E v‖ ^ 2 := by
    simpa only [F, HilbertBasis.repr_apply_apply] using
      e.tsum_norm_inner_sq (shifted e E hE v t - ground e E v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [heq, tsum_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim.sqrt

/-- Expressing the denominator at full time or at two half-times gives
the same matrix element, since the eigenvalues of the evolution are real. -/
theorem split_denominator (x y : H) (t : ℝ≥0) :
    ⟪x, evolution e E hE t t.coe_nonneg y⟫_ℂ =
      ⟪halfStep e E hE t x, halfStep e E hE t y⟫_ℂ := by
  rw [← e.tsum_inner_mul_inner, ← e.tsum_inner_mul_inner (halfStep e E hE t x)]
  apply tsum_congr
  intro n
  rw [← inner_conj_symm (halfStep e E hE t x) (e n), ← e.repr_apply_apply,
    ← e.repr_apply_apply, ← e.repr_apply_apply, halfStep, coeff_evolution,
    coeff_evolution, coeff_evolution]
  simp only [map_mul, weight, Complex.conj_ofReal, HilbertBasis.repr_apply_apply,
    inner_conj_symm]
  rw [show -(E n * (t : ℝ)) = -(E n * (t / 2 : ℝ)) + -(E n * (t / 2 : ℝ)) by ring,
    Real.exp_add, Complex.ofReal_mul]
  ring


variable (O : H →L[ℂ] H) (x y : H)

def denominator (t : ℝ≥0) : ℂ := ⟪x, evolution e E hE t t.coe_nonneg y⟫_ℂ

def ratio (t : ℝ≥0) : ℂ :=
  ⟪halfStep e E hE t x, O (halfStep e E hE t y)⟫_ℂ / denominator e E hE x y t

lemma shifted_inner (t : ℝ≥0) :
    ⟪shifted e E hE x t, shifted e E hE y t⟫_ℂ =
      (conj (scale E t) * scale E t) * denominator e E hE x y t := by
  rw [shifted, shifted, inner_smul_left, inner_smul_right, denominator, split_denominator]
  ring

lemma shifted_ratio (t : ℝ≥0) :
    ⟪shifted e E hE x t, O (shifted e E hE y t)⟫_ℂ /
      ⟪shifted e E hE x t, shifted e E hE y t⟫_ℂ = ratio e E hE O x y t := by
  rw [shifted_inner, shifted, shifted, map_smul, inner_smul_left, inner_smul_right,
    ← mul_assoc, mul_div_mul_left _ _ (show conj (scale E t) * scale E t ≠ 0 by
      simp [scale])]
  rfl

/-- If the ground components have nonzero mutual overlap, the limiting
matrix element is computed in the entire ground space. -/
theorem compressed_limit (h : ⟪ground e E x, ground e E y⟫_ℂ ≠ 0) :
    (∀ᶠ t in atTop, denominator e E hE x y t ≠ 0) ∧
    Tendsto (ratio e E hE O x y) atTop
      (𝓝 (⟪ground e E x, O (ground e E y)⟫_ℂ / ⟪ground e E x, ground e E y⟫_ℂ)) := by
  have hx := shifted_limit e E hE x
  have hy := shifted_limit e E hE y
  have hd := hx.inner (𝕜 := ℂ) hy
  constructor
  · filter_upwards [hd.eventually_ne h] with t ht
    rw [shifted_inner] at ht
    exact right_ne_zero_of_mul ht
  · have hn := hx.inner (𝕜 := ℂ) ((O.continuous.tendsto _).comp hy)
    exact (hn.div hd h).congr' (Eventually.of_forall (shifted_ratio e E hE O x y))

lemma simple_ground (h : ∀ n, E n = E 0 → n = 0) (v : H) :
    ground e E v = ⟪e 0, v⟫_ℂ • e 0 := by
  apply e.repr.injective
  apply lp.ext
  funext n
  rw [coeff_ground, map_smul, e.repr_self]
  by_cases hn : E n = E 0
  · rw [h n hn]
    simp [lp.single_apply, HilbertBasis.repr_apply_apply]
  · have hn0 : n ≠ 0 := fun h0 => hn (by rw [h0])
    simp [lp.single_apply, hn, hn0]

/-- For a unique ground state, the two nonzero overlaps cancel. No
positive lower bound on the excitation energies is needed. -/
theorem vacuum_limit (hs : ∀ n, E n = E 0 → n = 0)
    (hxy : ⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ ≠ 0) :
    (∀ᶠ t in atTop, denominator e E hE x y t ≠ 0) ∧
    Tendsto (ratio e E hE O x y) atTop (𝓝 ⟪e 0, O (e 0)⟫_ℂ) := by
  have hd : ⟪ground e E x, ground e E y⟫_ℂ = ⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ := by
    rw [simple_ground e E hs, simple_ground e E hs, inner_smul_left, inner_smul_right,
      inner_conj_symm, orthonormal_iff_ite.mp e.orthonormal]
    simp
  have hl := compressed_limit e E hE O x y (hd.symm ▸ hxy)
  rw [hd, simple_ground e E hs, simple_ground e E hs, map_smul, inner_smul_left,
    inner_smul_right, inner_conj_symm, ← mul_assoc, mul_div_cancel_left₀ _ hxy] at hl
  exact hl


/-- The insertion in the examples is the projector onto the first basis vector. -/
def testOp : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (e 0) (e 0)

lemma diagonal_test (n : ℕ) (t : ℝ≥0) :
    denominator e E hE (e n) (e n) t ≠ 0 ∧
    ratio e E hE (testOp e) (e n) (e n) t = if n = 0 then 1 else 0 := by
  have hd : denominator e E hE (e n) (e n) t ≠ 0 := by
    rw [denominator, evolution_basis, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
    simp [weight]
  refine ⟨hd, ?_⟩
  have ha : testOp e (halfStep e E hE t (e n)) =
      if n = 0 then halfStep e E hE t (e n) else 0 := by
    by_cases hn : n = 0
    · simp [hn, halfStep, evolution_basis, testOp, InnerProductSpace.rankOne_apply,
        e.orthonormal.norm_eq_one]
    · simp [hn, halfStep, evolution_basis, testOp, InnerProductSpace.rankOne_apply,
        orthonormal_iff_ite.mp e.orthonormal, Ne.symm hn]
  rw [ratio, ha]
  split
  · rw [← split_denominator]
    exact div_self hd
  · simp

/-- Two degenerate ground states give different results for the same insertion. -/
theorem degenerate_boundaries (t : ℝ≥0) :
    let E₀ : ℕ → ℝ := fun _ => 0
    let h₀ : ∀ n, E₀ 0 ≤ E₀ n := fun _ => le_rfl
    (denominator e E₀ h₀ (e 0) (e 0) t ≠ 0 ∧ ratio e E₀ h₀ (testOp e) (e 0) (e 0) t = 1) ∧
    (denominator e E₀ h₀ (e 1) (e 1) t ≠ 0 ∧ ratio e E₀ h₀ (testOp e) (e 1) (e 1) t = 0) := by
  intro E₀ h₀
  simpa using And.intro (diagonal_test e E₀ h₀ 0 t) (diagonal_test e E₀ h₀ 1 t)

/-- The spectrum `E n = n` has simple ground state. Two excited boundaries
give an identically zero ratio with nonzero denominator, whereas the mixed
pair has zero denominator at every time. The vacuum expectation is one. -/
theorem missing_overlap :
    let U : ℕ → ℝ := fun n => n
    let hu : ∀ n, U 0 ≤ U n := fun n => by simp [U]
    (∀ n, U n = U 0 → n = 0) ∧ ⟪e 1, e 0⟫_ℂ = 0 ∧ ⟪e 0, testOp e (e 0)⟫_ℂ = 1 ∧
    (∀ t, denominator e U hu (e 1) (e 1) t ≠ 0 ∧
      ratio e U hu (testOp e) (e 1) (e 1) t = 0 ∧ denominator e U hu (e 0) (e 1) t = 0) ∧
    Tendsto (denominator e U hu (e 1) (e 1)) atTop (𝓝 0) := by
  intro U hu
  refine ⟨by simp [U], by simp [orthonormal_iff_ite.mp e.orthonormal],
    by simp [testOp, InnerProductSpace.rankOne_apply, e.orthonormal.norm_eq_one],
    fun t => ?_, ?_⟩
  · have h := diagonal_test e U hu 1 t
    exact ⟨h.1, by simpa using h.2, by simp [denominator, evolution_basis,
      inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]⟩
  · have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    unfold denominator
    simpa [evolution_basis, inner_smul_right, e.orthonormal.norm_eq_one,
      weight, U, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).ofReal

end Discrete

/-! ## Concentration at a spectral threshold -/

section ContinuousSpectrum

variable (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ)

/-- The lower endpoint belongs to the support of the measure restricted to
`[a, ∞)`. Absolute continuity by itself does not impose this condition. -/
def AtEdge : Prop := ∀ r : ℝ, 0 < r → 0 < μ.real (Set.Icc a (a + r))

lemma mass_lower {r t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-((a + r) * t)) * μ.real (Set.Icc a (a + r)) ≤ amplitude μ a t := by
  have hi := integrable_amplitude μ a t ht
  have hs : Set.Icc a (a + r) ⊆ Set.Ici a := Set.Icc_subset_Ici_self
  exact (setIntegral_ge_of_const_le_real measurableSet_Icc (measure_ne_top μ _)
    (fun x hx => Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hx.2 ht)))
    (hi.mono_set hs)).trans (setIntegral_mono_set hi
      (Eventually.of_forall fun x => (Real.exp_pos _).le) (Eventually.of_forall fun _ hx => hs hx))

lemma mass_pos (ha : AtEdge μ a) {t : ℝ} (ht : 0 ≤ t) : 0 < amplitude μ a t :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (ha 1 zero_lt_one)) (mass_lower μ a ht)


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- An energy-dependent spectral density with values in a real Banach space,
in particular in the real or complex numbers. -/
def laplace (f : ℝ → V) (t : ℝ) : V :=
  ∫ x in Set.Ici a, Real.exp (-(x * t)) • f x ∂μ

def average (f : ℝ → V) (t : ℝ) : V := (amplitude μ a t)⁻¹ • laplace μ a f t

variable {f : ℝ → V}

omit [IsFiniteMeasure μ] [CompleteSpace V] in
lemma integrable_laplace (hf : IntegrableOn f (Set.Ici a) μ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun x => Real.exp (-(x * t)) • f x) (Set.Ici a) μ := by
  refine (hf.norm.const_mul (Real.exp (-(a * t)))).mono'
    ((by fun_prop : Continuous (fun x : ℝ => Real.exp (-(x * t)))).aestronglyMeasurable.smul
      hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ici] with x hx
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hx ht))) (norm_nonneg _)

/-- We bound the error by continuity in a neighbourhood of `a` and by
the exponentially small weight of its complement. -/
lemma local_bound (hf : IntegrableOn f (Set.Ici a) μ) {δ ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (hnear : ∀ x, a ≤ x → x < a + δ → ‖f x - f a‖ ≤ ε) :
    ‖laplace μ a f t - amplitude μ a t • f a‖ ≤ ε * amplitude μ a t +
      Real.exp (-((a + δ) * t)) * ∫ x in Set.Ici a, ‖f x - f a‖ ∂μ := by
  have hi := integrable_amplitude μ a t ht
  have he : Integrable (fun x => ‖f x - f a‖) (μ.restrict (Set.Ici a)) :=
    (hf.sub (integrable_const (f a))).norm
  rw [laplace, amplitude, ← integral_smul_const,
    ← integral_sub (integrable_laplace μ a hf ht) (hi.smul_const (f a)),
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul ε) (he.const_mul (Real.exp (-((a + δ) * t))))]
  apply norm_integral_le_of_norm_le ((hi.const_mul ε).add (he.const_mul (Real.exp (-((a + δ) * t)))))
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Ici] with x hx
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Pi.add_apply]
  rcases lt_or_ge x (a + δ) with h | h
  · apply le_add_of_le_of_nonneg
    · rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left (hnear x hx h) (Real.exp_pos _).le
    · exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  · apply le_add_of_nonneg_of_le (mul_nonneg hε (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h ht))) (norm_nonneg _)

lemma small_tail (ha : AtEdge μ a) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ t in atTop, Real.exp (-((a + δ) * t)) * C < ε * amplitude μ a t := by
  have hl := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (half_pos hδ))).mul_const C
  rw [zero_mul] at hl
  have hs := hl.eventually (gt_mem_nhds (mul_pos hε (ha (δ / 2) (half_pos hδ))))
  filter_upwards [hs, eventually_ge_atTop (0 : ℝ)] with t h ht
  change Real.exp (-(δ / 2 * t)) * C < ε * μ.real (Set.Icc a (a + δ / 2)) at h
  have hh := mul_lt_mul_of_pos_left h (Real.exp_pos (-((a + δ / 2) * t)))
  rw [← mul_assoc, ← Real.exp_add,
    show -((a + δ / 2) * t) + -(δ / 2 * t) = -((a + δ) * t) by ring] at hh
  refine hh.trans_le ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mass_lower μ a ht) hε.le

/-- Only continuity at the edge and integrability of the density are
needed. The measure may have an atom at the edge or be atomless. -/
theorem average_limit (ha : AtEdge μ a) (hf : IntegrableOn f (Set.Ici a) μ)
    (hc : ContinuousAt f a) : Tendsto (average μ a f) atTop (𝓝 (f a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  have hn : ∀ x, a ≤ x → x < a + δ → ‖f x - f a‖ ≤ ε / 2 := by
    intro x hax hx
    rw [← dist_eq_norm]
    exact (h (show dist x a < δ by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hax)]
      linarith)).le
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    small_tail μ a ha hδ (half_pos hε) (∫ x in Set.Ici a, ‖f x - f a‖ ∂μ)] with t ht hs
  have hm := mass_pos μ a ha ht
  rw [dist_eq_norm, average, ← inv_smul_smul₀ hm.ne' (f a), ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_lt_iff₀ hm]
  exact (local_bound μ a hf (half_pos hε).le ht hn).trans_lt
    ((add_lt_add_right hs _).trans_eq (by ring))


/-- In the absolutely continuous case the rescaled integral still tends to
zero. This is compatible with a nonzero limiting ratio. -/
theorem weighted_threshold_ac (ha : AtEdge μ a) {s : Set ℝ} (has : a ∈ s)
    (hac : μ.restrict s ≪ (volume : Measure ℝ))
    (hf : IntegrableOn f (Set.Ici a) μ) (hc : ContinuousAt f a) :
    Tendsto (fun t => Real.exp (a * t) • laplace μ a f t) atTop (𝓝 0) := by
  have h := (threshold_ac μ a has hac).smul (average_limit μ a ha hf hc)
  rw [zero_smul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [average, mul_smul, smul_inv_smul₀ (mass_pos μ a ha ht).ne']

/-- The two densities can be complex. In the absolutely continuous case of
`weighted_threshold_ac`, each rescaled integral tends to zero individually;
this theorem still gives an eventually nonzero denominator and a finite ratio
when `q a ≠ 0`. That vanishing clause is not assumed by `threshold_ratio`
itself. -/
theorem threshold_ratio {K : Type*} [RCLike K] {p q : ℝ → K} (ha : AtEdge μ a)
    (hp : IntegrableOn p (Set.Ici a) μ) (hq : IntegrableOn q (Set.Ici a) μ)
    (hcp : ContinuousAt p a) (hcq : ContinuousAt q a) (hne : q a ≠ 0) :
    (∀ᶠ t in atTop, laplace μ a q t ≠ 0) ∧
    Tendsto (fun t => laplace μ a p t / laplace μ a q t) atTop (𝓝 (p a / q a)) := by
  have h := average_limit μ a ha hq hcq
  constructor
  · filter_upwards [h.eventually_ne hne] with t ht
    exact fun hz => ht (by rw [average, hz, smul_zero])
  · refine ((average_limit μ a ha hp hcp).div h hne).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change average μ a p t / average μ a q t = _
    rw [average, average, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
      mul_div_mul_left _ _ (by simp [(mass_pos μ a ha ht).ne'])]

end ContinuousSpectrum


/-! ## Two absolutely continuous examples -/

namespace Windows

/-- Lebesgue measure on an interval of unit length. -/
abbrev band (b : ℝ) : Measure ℝ := volume.restrict (Set.Icc b (b + 1))

lemma band_ac (b : ℝ) : band b ≪ (volume : Measure ℝ) :=
  Measure.restrict_le_self.absolutelyContinuous

lemma band_edge (b : ℝ) : AtEdge (band b) b := by
  intro r hr
  rw [Measure.real_def, band, Measure.restrict_apply measurableSet_Icc,
    Set.Icc_inter_Icc, sup_idem, Real.volume_Icc]
  have hp : 0 < (b + r) ⊓ (b + 1) - b :=
    sub_pos.mpr (lt_min (by linarith) (by linarith))
  rw [ENNReal.toReal_ofReal hp.le]
  exact hp

lemma id_integrable (b a : ℝ) : IntegrableOn (fun x => x) (Set.Ici a) (band b) := by
  have h : Integrable (fun x => x) (band b) := continuous_id.integrableOn_Icc
  exact h.integrableOn

lemma one_transform (b a t : ℝ) :
    laplace (band b) a (fun _ => (1 : ℝ)) t = amplitude (band b) a t := by
  simp [laplace, amplitude]

lemma id_pos {t : ℝ} (ht : 0 ≤ t) : 0 < laplace (band 0) 0 (fun x => x) t := by
  have hi := integrable_laplace (band 0) 0 (id_integrable 0 0) ht
  have hn : 0 ≤ᵐ[(band 0).restrict (Set.Ici 0)] (fun x => Real.exp (-(x * t)) • x) := by
    filter_upwards [ae_restrict_mem (μ := band 0) measurableSet_Ici] with x hx
    exact mul_nonneg (Real.exp_pos _).le hx
  rw [laplace, integral_pos_iff_support_of_nonneg_ae hn hi]
  have h₁ : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) (0 + 1) := by
    intro x hx
    exact ⟨le_trans (by norm_num) hx.1, by simpa using hx.2⟩
  have h₂ : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Ici 0 := h₁.trans Set.Icc_subset_Ici_self
  refine lt_of_lt_of_le (b := ((band 0).restrict (Set.Ici 0)) (Set.Icc (1 / 2 : ℝ) 1)) ?_
    (measure_mono ?_)
  · rw [Measure.restrict_eq_self _ h₂, band, Measure.restrict_eq_self _ h₁, Real.volume_Icc]
    norm_num
  · intro x hx
    exact mul_ne_zero (Real.exp_pos _).ne' (lt_of_lt_of_le (by norm_num) hx.1).ne'

/-- For `f(x)=1` and `g(x)=x`, both transforms vanish but their ratio tends
to infinity. Taking `f=g` instead gives one with exactly the same denominator. -/
theorem vanishing_edge :
    let F := laplace (band 0) 0 (fun _ => (1 : ℝ))
    let G := laplace (band 0) 0 (fun x => x)
    Tendsto F atTop (𝓝 0) ∧ Tendsto G atTop (𝓝 0) ∧
    (∀ t, 0 ≤ t → 0 < G t ∧ G t / G t = 1) ∧
    Tendsto (fun t => F t / G t) atTop atTop := by
  intro F G
  have hac : (band 0).restrict Set.univ ≪ (volume : Measure ℝ) := by
    rw [Measure.restrict_univ]
    exact band_ac 0
  have hv {f : ℝ → ℝ} := weighted_threshold_ac (f := f) (band 0) 0 (band_edge 0)
    (Set.mem_univ _) hac
  refine ⟨?_, ?_, fun _ ht => ⟨id_pos ht, div_self (id_pos ht).ne'⟩, ?_⟩
  · simpa [F] using hv (f := fun _ => (1 : ℝ)) (integrable_const _) continuousAt_const
  · simpa [G] using hv (id_integrable 0 0) continuousAt_id
  · have hl : Tendsto (average (band 0) 0 (fun x => x)) atTop (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨average_limit _ _ (band_edge 0) (id_integrable 0 0) continuousAt_id, ?_⟩
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_pos (inv_pos.mpr (mass_pos _ _ (band_edge 0) ht)) (id_pos ht)
    refine hl.inv_tendsto_nhdsGT_zero.congr' (Eventually.of_forall fun t => ?_)
    change (average (band 0) 0 (fun x => x) t)⁻¹ = _
    simp [F, G, one_transform, average, div_eq_mul_inv, mul_comm]

lemma same_band {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (t : ℝ) :
    laplace (band b) a f t = laplace (band b) b f t := by
  have h (c : ℝ) (hc : c ≤ b) : (band b).restrict (Set.Ici c) = band b := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := b) (b := b + 1))]
      with x hx
    exact hc.trans hx.1
  unfold laplace
  rw [h a hab, h b le_rfl]

/-- With spectral weight confined to `[1,2]`, starting both integrals at
zero yields the value at one. Thus continuity and a nonzero denominator
density at zero do not suffice in the absence of support there. -/
theorem gap_at_zero :
    (∀ᶠ t in atTop, laplace (band 1) 0 (fun _ => (1 : ℝ)) t ≠ 0) ∧
    Tendsto (fun t => laplace (band 1) 0 (fun x => x) t /
      laplace (band 1) 0 (fun _ => (1 : ℝ)) t) atTop (𝓝 1) := by
  simp_rw [same_band (by norm_num : (0 : ℝ) ≤ 1)]
  simpa only [div_one] using threshold_ratio (band 1) 1 (band_edge 1) (id_integrable 1 1)
    (q := fun _ => (1 : ℝ)) (integrable_const _) continuousAt_id continuousAt_const one_ne_zero

end Windows


/-! ## Source links -/

/-- The insertion and the two freely chosen, normalisable boundary vectors
are additions to the vacuum amplitude in EQ-04. -/
def vacuum_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Insertion.vacuum_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 86
    lineEnd := 88
    latexLabel := some "eq:ZQCD"
  }
  assumptions := ["Ai:2022htq#ASSUMP-03", "Ai:2022htq#ASSUMP-04"]
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

/-- Only the spectral decomposition in EQ-05 enters the countable model. -/
def compressed_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Insertion.compressed_limit"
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
  signedBy := vacuum_limit_provenance.signedBy

/-- The Borel model replaces the sum over levels by a finite spectral
measure. We impose integrability, support and noncancellation explicitly.
No countable-completeness or boundary-resolution assumption is inherited;
those are replaced by `AtEdge`, integrability, continuity, and `q a ≠ 0`. -/
def threshold_ratio_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Insertion.threshold_ratio"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 104
    lineEnd := 110
    latexLabel := some "eq:pathint2"
  }
  assumptions := []
  signedBy := vacuum_limit_provenance.signedBy

end

end LeanHEP.Topics.StrongCP.Insertion
