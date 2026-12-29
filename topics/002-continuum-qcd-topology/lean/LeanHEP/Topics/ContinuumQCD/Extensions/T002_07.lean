/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream

/-!
# T002-07: Characterization of constant separated moments across vacuum components

Consults `YM.Massive.Vacua` and `YM.Massive.Vacua.Decomposes` in
`YM.Massive.Target.Wightman`. For a fixed separated configuration `x ∈ YM.conf n` and
fixed field slots `v : Fin n → F.W`, defines the mean squared complex deviation
`meanSquaredDeviation P S n x v := ∫ p, ‖P.ensemble p n x v - S n x v‖ ^ 2 ∂P.μ` and
establishes:

1. **Integrability:** From compactness of `P.X` (`P.compact`), Borel measurability
   (`P.borel`), probability measure `hDec.accessible` (`IsProbabilityMeasure P.μ`), and
   continuity `hDec.continuous n x hx v`, the maps `p ↦ ‖P.ensemble p n x v - S n x v‖ ^ 2`
   and `p ↦ ‖P.ensemble p n x v‖ ^ 2` are continuous on a compact space with finite
   measure, hence integrable.
2. **Exact characterization:** Under `hDec : P.Decomposes S T X`, the following are
   mutually equivalent:
   - `∀ p : P.X, P.ensemble p n x v = S n x v` (every component moment equals the
     ensemble moment);
   - `∃ c : ℂ, ∀ p : P.X, P.ensemble p n x v = c` (constancy across components);
   - `∀ᵐ p ∂P.μ, P.ensemble p n x v = S n x v` (almost-everywhere equality);
   - `meanSquaredDeviation P S n x v = 0`;
   - `(∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) = ‖S n x v‖ ^ 2`.
   Moreover, `meanSquaredDeviation P S n x v ≥ 0` and satisfies the complex variance
   identity `meanSquaredDeviation P S n x v = (∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) - ‖S n x v‖ ^ 2`.
3. **Role of hypotheses & non-uniqueness:** Concrete abstract counterexamples show that
   (a) dropping full open support allows continuous nonconstant functions with zero mean
   squared deviation; (b) dropping continuity allows bounded measurable nonconstant
   functions on `[0, 1]` under Lebesgue measure with zero mean squared deviation;
   (c) dropping `μ(X) = 1` (e.g. `μ(X) = 2`) breaks constancy-implies-zero-deviation and
   the variance identity; and (d) on a two-point full-support probability space, a
   continuous function can have strictly positive mean squared deviation (`1 > 0`) and
   disagree with its average at every point.

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/Massive/Target/Wightman.lean`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_07

open Filter MeasureTheory Set Topology
open YM (Points conf)
open YM.Massive
open scoped ENNReal

/-! ## 1. Abstract integrability, variance identity, and constancy characterization -/

/-- Any continuous function from a compact Borel topological space into a
second-countable real normed space is integrable with respect to any finite Borel measure. -/
theorem integrable_of_continuous_compact {X E : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- For a continuous function `f : X → ℂ` on a compact Borel space with finite measure `μ`
and any constant `c : ℂ`, the squared deviation `p ↦ ‖f p - c‖ ^ 2` is integrable. -/
theorem integrable_norm_sq_sub {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Continuous f) (c : ℂ) :
    Integrable (fun p => ‖f p - c‖ ^ 2) μ :=
  integrable_of_continuous_compact (((hf.sub continuous_const).norm).pow 2)

/-- For a continuous function `f : X → ℂ` on a compact Borel space with finite measure `μ`,
the squared norm `p ↦ ‖f p‖ ^ 2` is integrable. -/
theorem integrable_norm_sq {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Continuous f) :
    Integrable (fun p => ‖f p‖ ^ 2) μ :=
  integrable_of_continuous_compact (hf.norm.pow 2)

/-- The mean squared complex deviation from any constant `c : ℂ` is nonnegative. -/
theorem integral_norm_sq_sub_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℂ) (c : ℂ) :
    0 ≤ ∫ p, ‖f p - c‖ ^ 2 ∂μ :=
  integral_nonneg fun _ => sq_nonneg _

/-- Under a finite Borel measure on a compact space, vanishing of `∫ ‖f - c‖^2 dμ` for
continuous `f : X → ℂ` is equivalent to `μ`-almost-everywhere equality `f = c`. -/
theorem integral_norm_sq_sub_eq_zero_iff_ae {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Continuous f) (c : ℂ) :
    (∫ p, ‖f p - c‖ ^ 2 ∂μ) = 0 ↔ ∀ᵐ p ∂μ, f p = c := by
  have hint := integrable_norm_sq_sub (μ := μ) hf c
  have hnonneg : (0 : X → ℝ) ≤ fun p => ‖f p - c‖ ^ 2 := fun _ => sq_nonneg _
  rw [integral_eq_zero_iff_of_nonneg hnonneg hint]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun p => ?_)
  simp [sub_eq_zero]

/-- Under full open support (`∀ U, IsOpen U → U.Nonempty → 0 < μ U`), a continuous map
`f : X → ℂ` equals a constant `c` `μ`-almost everywhere if and only if it equals `c` at
every point of `X`. -/
theorem ae_eq_const_iff_forall_eq_const {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hsupp : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U)
    {f : X → ℂ} (hf : Continuous f) (c : ℂ) :
    (∀ᵐ p ∂μ, f p = c) ↔ ∀ p : X, f p = c := by
  constructor
  · intro hae p
    by_contra hne
    let U : Set X := {q : X | f q ≠ c}
    have hUopen : IsOpen U := isOpen_compl_singleton.preimage hf
    have hUpos : 0 < μ U := hsupp U hUopen ⟨p, hne⟩
    have hUzero : μ U = 0 := ae_iff.mp hae
    exact hUpos.ne' hUzero
  · intro hall
    exact Filter.Eventually.of_forall hall

/-- Under a finite Borel measure with full open support on a compact space, a continuous
function `f : X → ℂ` equals a constant `c` everywhere if and only if
`∫ p, ‖f p - c‖ ^ 2 ∂μ = 0`. -/
theorem forall_eq_const_iff_integral_norm_sq_sub_eq_zero {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    (hsupp : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U)
    {f : X → ℂ} (hf : Continuous f) (c : ℂ) :
    (∀ p : X, f p = c) ↔ (∫ p, ‖f p - c‖ ^ 2 ∂μ) = 0 := by
  rw [integral_norm_sq_sub_eq_zero_iff_ae hf c, ae_eq_const_iff_forall_eq_const hsupp hf c]

/-- Pointwise algebraic expansion of `‖z - w‖ ^ 2` in `ℂ` in terms of real and imaginary parts. -/
theorem complex_norm_sq_sub_expand (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (w.re * z.re + w.im * z.im) + ‖w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  ring

/-- Complex variance identity: for a continuous function `f : X → ℂ` on a compact Borel
probability space `(X, μ)` with mean `m := ∫ q, f q ∂μ`,
`∫ p, ‖f p - m‖ ^ 2 ∂μ = (∫ p, ‖f p‖ ^ 2 ∂μ) - ‖m‖ ^ 2`. -/
theorem integral_norm_sq_sub_mean_eq {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} (hf : Continuous f) :
    (∫ p, ‖f p - ∫ q, f q ∂μ‖ ^ 2 ∂μ) = (∫ p, ‖f p‖ ^ 2 ∂μ) - ‖∫ q, f q ∂μ‖ ^ 2 := by
  set m : ℂ := ∫ q, f q ∂μ
  have hf_int : Integrable f μ := integrable_of_continuous_compact hf
  have hnorm_int : Integrable (fun p => ‖f p‖ ^ 2) μ := integrable_norm_sq hf
  have hre_int : Integrable (fun p => (f p).re) μ :=
    integrable_of_continuous_compact (Complex.continuous_re.comp hf)
  have him_int : Integrable (fun p => (f p).im) μ :=
    integrable_of_continuous_compact (Complex.continuous_im.comp hf)
  have hcross_int : Integrable (fun p => 2 * (m.re * (f p).re + m.im * (f p).im)) μ :=
    ((hre_int.const_mul m.re).add (him_int.const_mul m.im)).const_mul 2
  have hconst_int : Integrable (fun _ : X => ‖m‖ ^ 2) μ := integrable_const (‖m‖ ^ 2)
  have hre_mean : (∫ p, (f p).re ∂μ) = m.re := by
    simpa [m] using Complex.reCLM.integral_comp_comm hf_int
  have him_mean : (∫ p, (f p).im ∂μ) = m.im := by
    simpa [m] using Complex.imCLM.integral_comp_comm hf_int
  have hcross_val :
      (∫ p, 2 * (m.re * (f p).re + m.im * (f p).im) ∂μ) = 2 * ‖m‖ ^ 2 := by
    rw [integral_const_mul, integral_add (hre_int.const_mul m.re) (him_int.const_mul m.im),
      integral_const_mul, integral_const_mul, hre_mean, him_mean,
      Complex.sq_norm, Complex.normSq_apply]
  have hconst_val : (∫ _ : X, ‖m‖ ^ 2 ∂μ) = ‖m‖ ^ 2 := by
    simp [integral_const]
  have hexpand : (fun p => ‖f p - m‖ ^ 2) =
      fun p => ‖f p‖ ^ 2 - 2 * (m.re * (f p).re + m.im * (f p).im) + ‖m‖ ^ 2 := by
    funext p
    exact complex_norm_sq_sub_expand (f p) m
  have hdiff_int :
      Integrable (fun p => ‖f p‖ ^ 2 - 2 * (m.re * (f p).re + m.im * (f p).im)) μ :=
    hnorm_int.sub hcross_int
  rw [hexpand, integral_add hdiff_int hconst_int,
    integral_sub hnorm_int hcross_int, hcross_val, hconst_val]
  ring

/-- Five-way equivalence on a compact Borel probability space with full open support for
a continuous function `f : X → ℂ` and its mean `m := ∫ q, f q ∂μ`: everywhere equality
with `m`, constancy, `μ`-a.e. equality with `m`, vanishing mean squared deviation, and
`(∫ p, ‖f p‖ ^ 2 ∂μ) = ‖m‖ ^ 2` are all mutually equivalent. -/
theorem continuous_constancy_equivalences {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (hsupp : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U)
    {f : X → ℂ} (hf : Continuous f) :
    let m : ℂ := ∫ q, f q ∂μ
    ((∀ p : X, f p = m) ↔ (∃ c : ℂ, ∀ p : X, f p = c)) ∧
    ((∀ p : X, f p = m) ↔ (∀ᵐ p ∂μ, f p = m)) ∧
    ((∀ p : X, f p = m) ↔ (∫ p, ‖f p - m‖ ^ 2 ∂μ) = 0) ∧
    ((∀ p : X, f p = m) ↔ (∫ p, ‖f p‖ ^ 2 ∂μ) = ‖m‖ ^ 2) := by
  intro m
  have h1 : (∀ p : X, f p = m) ↔ (∃ c : ℂ, ∀ p : X, f p = c) := by
    constructor
    · exact fun h => ⟨m, h⟩
    · rintro ⟨c, hc⟩ p
      have hm : m = c := by
        change (∫ q, f q ∂μ) = c
        simp [hc, integral_const]
      rw [hm, hc p]
  have h2 : (∀ p : X, f p = m) ↔ (∀ᵐ p ∂μ, f p = m) :=
    (ae_eq_const_iff_forall_eq_const hsupp hf m).symm
  have h3 : (∀ p : X, f p = m) ↔ (∫ p, ‖f p - m‖ ^ 2 ∂μ) = 0 :=
    forall_eq_const_iff_integral_norm_sq_sub_eq_zero hsupp hf m
  have h4 : (∀ p : X, f p = m) ↔ (∫ p, ‖f p‖ ^ 2 ∂μ) = ‖m‖ ^ 2 := by
    rw [h3, integral_norm_sq_sub_mean_eq hf, sub_eq_zero]
  exact ⟨h1, h2, h3, h4⟩

/-! ## 2. Abstract necessity counterexamples and non-uniqueness -/

/-- Necessity of full open support: on `Bool` with Dirac measure `Measure.dirac false`
(compact Borel probability space, without full open support), the continuous function
`f b := if b then 1 else 0` has mean `0` and zero mean squared deviation, yet
`f true = 1 ≠ 0`. -/
theorem full_support_necessary_counterexample :
    let μ : Measure Bool := Measure.dirac false
    let f : Bool → ℂ := fun b => if b then 1 else 0
    IsProbabilityMeasure μ ∧
      Continuous f ∧
      (∫ b, f b ∂μ) = 0 ∧
      (∫ b, ‖f b - ∫ q, f q ∂μ‖ ^ 2 ∂μ) = 0 ∧
      f true ≠ ∫ b, f b ∂μ := by
  intro μ f
  have hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hcont : Continuous f := continuous_of_discreteTopology
  have hmean : (∫ b, f b ∂μ) = 0 := by
    simp [μ, f]
  have hvar : (∫ b, ‖f b - ∫ q, f q ∂μ‖ ^ 2 ∂μ) = 0 := by
    rw [hmean]
    simp [μ, f]
  have hne : f true ≠ ∫ b, f b ∂μ := by
    rw [hmean]
    simp [f]
  exact ⟨hprob, hcont, hmean, hvar, hne⟩

/-- Necessity of continuity: on the compact metric space `Set.Icc (0 : ℝ) 1` equipped
with normalized Lebesgue measure (a Borel probability measure with full open support),
the bounded Borel indicator `f x := if x.1 = 0 then 1 else 0` has mean `0` and zero mean
squared deviation, yet `f ⟨0, _⟩ = 1 ≠ 0`. -/
theorem continuity_necessary_counterexample :
    let I := Set.Icc (0 : ℝ) 1
    let μ : Measure I := Measure.comap Subtype.val (volume.restrict I)
    let f : I → ℂ := fun x => if x.1 = 0 then 1 else 0
    IsProbabilityMeasure μ ∧
      (∀ U : Set I, IsOpen U → U.Nonempty → 0 < μ U) ∧
      Measurable f ∧
      (∀ x : I, ‖f x‖ ≤ 1) ∧
      (∫ x, f x ∂μ) = 0 ∧
      (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) = 0 ∧
      f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ≠ ∫ x, f x ∂μ := by
  intro I μ f
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have hval_emb : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe hI_meas
  have hμ_apply : ∀ s : Set I, MeasurableSet s → μ s = volume (Subtype.val '' s) := by
    intro s hs
    change Measure.comap Subtype.val (volume.restrict I) s = volume (Subtype.val '' s)
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun t ht => hval_emb.measurableSet_image.mpr ht) _ hs,
      Measure.restrict_apply (hval_emb.measurableSet_image.mpr hs)]
    have hsub : Subtype.val '' s ⊆ I := Subtype.coe_image_subset I s
    rw [Set.inter_eq_left.mpr hsub]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ_apply Set.univ MeasurableSet.univ, Subtype.coe_image_univ]
    simp [I, Real.volume_Icc]
  have hsupp : ∀ U : Set I, IsOpen U → U.Nonempty → 0 < μ U := by
    rintro U hU ⟨⟨x, hxI⟩, hxU⟩
    rw [hμ_apply U hU.measurableSet]
    rcases Metric.isOpen_iff.mp hU ⟨x, hxI⟩ hxU with ⟨r, hr, hball⟩
    have hmin_pos : 0 < min (r / 2) (1 / 2) := lt_min (half_pos hr) (by norm_num)
    set δ : ℝ := min (r / 2) (1 / 2)
    have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    by_cases hx_half : x ≤ 1 / 2
    · have hsub : Set.Ioo x (x + δ) ⊆ Subtype.val '' U := by
        intro y hy
        have hyI : y ∈ I := ⟨le_trans hxI.1 (le_of_lt hy.1), by linarith [hy.2, hx_half, hδ_le_half]⟩
        refine ⟨⟨y, hyI⟩, hball ?_, rfl⟩
        change |y - x| < r
        rw [abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2, hδ_lt_r]
      have hvol : 0 < volume (Set.Ioo x (x + δ)) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact lt_of_lt_of_le hvol (measure_mono hsub)
    · push Not at hx_half
      have hsub : Set.Ioo (x - δ) x ⊆ Subtype.val '' U := by
        intro y hy
        have hyI : y ∈ I := ⟨by linarith [hy.1, hx_half, hδ_le_half], le_trans (le_of_lt hy.2) hxI.2⟩
        refine ⟨⟨y, hyI⟩, hball ?_, rfl⟩
        change |y - x| < r
        rw [abs_of_neg (sub_neg.mpr hy.2)]
        linarith [hy.1, hδ_lt_r]
      have hvol : 0 < volume (Set.Ioo (x - δ) x) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact lt_of_lt_of_le hvol (measure_mono hsub)
  have hzero_meas : μ {⟨0, Set.left_mem_Icc.mpr zero_le_one⟩} = 0 := by
    rw [hμ_apply _ (measurableSet_singleton _)]
    simp
  have hf_ae : f =ᵐ[μ] (fun _ : I => (0 : ℂ)) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x : I | ¬ f x = 0} ⊆ {⟨0, Set.left_mem_Icc.mpr zero_le_one⟩} := by
      intro x hx
      by_cases hx0 : x.1 = 0
      · exact Set.mem_singleton_iff.mpr (Subtype.ext hx0)
      · exact (hx (by dsimp only [f]; rw [if_neg hx0])).elim
    exact measure_mono_null hsub hzero_meas
  have hmean : (∫ x, f x ∂μ) = 0 := by
    rw [integral_congr_ae hf_ae, integral_zero]
  have hvar : (∫ x, ‖f x - ∫ y, f y ∂μ‖ ^ 2 ∂μ) = 0 := by
    rw [hmean]
    have hnorm_ae : (fun x => ‖f x - 0‖ ^ 2) =ᵐ[μ] (fun _ : I => (0 : ℝ)) := by
      filter_upwards [hf_ae] with x hx
      simp [hx]
    rw [integral_congr_ae hnorm_ae, integral_zero]
  have hmeas_f : Measurable f :=
    Measurable.ite (isClosed_eq continuous_subtype_val continuous_const).measurableSet
      measurable_const measurable_const
  have hbdd_f : ∀ x : I, ‖f x‖ ≤ 1 := by
    intro x
    dsimp only [f]
    split_ifs <;> simp
  have hne : f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ ≠ ∫ x, f x ∂μ := by
    rw [hmean]
    simp [f]
  exact ⟨hprob, hsupp, hmeas_f, hbdd_f, hmean, hvar, hne⟩

/-- Necessity of probability normalization (`μ(X) = 1`) for constancy-implies-zero-deviation
and the variance identity: on `Unit` with `μ = 2 • Measure.dirac ()` (compact finite Borel
measure with full open support), the constant function `f ≡ 1` has `∫ f dμ = 2 ≠ 1`,
mean squared deviation `2 > 0`, and `(∫ ‖f‖^2 dμ) - ‖∫ f dμ‖^2 = -2 ≠ 2`. -/
theorem probability_normalization_necessary_counterexample :
    let μ : Measure Unit := (2 : ℝ≥0∞) • Measure.dirac ()
    let f : Unit → ℂ := fun _ => 1
    IsFiniteMeasure μ ∧
      (∀ U : Set Unit, IsOpen U → U.Nonempty → 0 < μ U) ∧
      Continuous f ∧
      (∫ p, f p ∂μ) = 2 ∧
      (∫ p, ‖f p - ∫ q, f q ∂μ‖ ^ 2 ∂μ) = 2 ∧
      (∫ p, ‖f p‖ ^ 2 ∂μ) - ‖∫ q, f q ∂μ‖ ^ 2 = -2 := by
  intro μ f
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ]
  have hsupp : ∀ U : Set Unit, IsOpen U → U.Nonempty → 0 < μ U := by
    rintro U _ ⟨⟨⟩, hmem⟩
    have hU : U = Set.univ := Set.eq_univ_of_forall fun ⟨⟩ => hmem
    rw [hU]
    simp [μ]
  have hcont : Continuous f := continuous_const
  have hmean : (∫ p, f p ∂μ) = 2 := by
    simp [μ, f]
  have hvar : (∫ p, ‖f p - ∫ q, f q ∂μ‖ ^ 2 ∂μ) = 2 := by
    rw [hmean]
    have h12 : ‖(1 : ℂ) - 2‖ = 1 := by norm_num
    simp [μ, f, h12]
  have hdiff : (∫ p, ‖f p‖ ^ 2 ∂μ) - ‖∫ q, f q ∂μ‖ ^ 2 = -2 := by
    rw [hmean]
    simp [μ, f]
    norm_num
  exact ⟨hfin, hsupp, hcont, hmean, hvar, hdiff⟩

/-- Non-uniqueness of component values from an ensemble average alone: on `Bool` with
the symmetric full-support probability measure `(1/2) δ_false + (1/2) δ_true`, the
continuous function `f b := if b then 1 else -1` has average `0` and strictly positive
mean squared deviation `1 > 0`, disagreeing with its average at every point of `Bool`. -/
theorem average_does_not_determine_components_example :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let f : Bool → ℂ := fun b => if b then 1 else -1
    IsProbabilityMeasure μ ∧
      (∀ U : Set Bool, IsOpen U → U.Nonempty → 0 < μ U) ∧
      Continuous f ∧
      (∫ b, f b ∂μ) = 0 ∧
      (∫ b, ‖f b - ∫ q, f q ∂μ‖ ^ 2 ∂μ) = 1 ∧
      ∀ b : Bool, f b ≠ ∫ q, f q ∂μ := by
  intro μ f
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hhalf_pos : (0 : ℝ≥0∞) < 1 / 2 := by simp
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  have hsupp : ∀ U : Set Bool, IsOpen U → U.Nonempty → 0 < μ U := by
    rintro U _ ⟨b, hb⟩
    cases b with
    | false =>
      have hle : (1 / 2 : ℝ≥0∞) ≤ μ U := by
        simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
          Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator_of_mem hb,
          Pi.one_apply, smul_eq_mul, mul_one]
        exact le_self_add
      exact lt_of_lt_of_le hhalf_pos hle
    | true =>
      have hle : (1 / 2 : ℝ≥0∞) ≤ μ U := by
        simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
          Measure.dirac_apply' _ (MeasurableSet.of_discrete), Set.indicator_of_mem hb,
          Pi.one_apply, smul_eq_mul, mul_one]
        exact le_add_self
      exact lt_of_lt_of_le hhalf_pos hle
  have hcont : Continuous f := continuous_of_discreteTopology
  haveI : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  haveI : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hmean : (∫ b, f b ∂μ) = 0 := by
    have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      integrable_of_continuous_compact (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac false) hcont
    have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      integrable_of_continuous_compact (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac true) hcont
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true from rfl,
      integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [f]
  haveI : IsProbabilityMeasure μ := hprob
  have hvar : (∫ b, ‖f b - ∫ q, f q ∂μ‖ ^ 2 ∂μ) = 1 := by
    rw [hmean]
    have hsq : (fun b : Bool => ‖f b - 0‖ ^ 2) = fun _ => (1 : ℝ) := by
      funext b
      cases b <;> simp [f]
    rw [hsq, integral_const, smul_eq_mul, mul_one, probReal_univ]
  have hne : ∀ b : Bool, f b ≠ ∫ q, f q ∂μ := by
    intro b
    rw [hmean]
    cases b <;> simp [f]
  exact ⟨hprob, hsupp, hcont, hmean, hvar, hne⟩

/-! ## 3. Application to `YM.Massive.Vacua.Decomposes` -/

/-- Mean squared complex deviation of the component moments `P.ensemble p n x v` from the
ensemble value `S n x v` across the vacuum space `P.X`. -/
noncomputable def meanSquaredDeviation {F : Fields} (P : Vacua F) (S : Fields.Kernel F)
    (n : ℕ) (x : Points n) (v : Fin n → F.W) : ℝ :=
  ∫ p, ‖P.ensemble p n x v - S n x v‖ ^ 2 ∂P.μ

/-- Under `P.Decomposes S T X`, for any `x ∈ conf n` and `v : Fin n → F.W`, the squared
deviation `p ↦ ‖P.ensemble p n x v - S n x v‖ ^ 2` is integrable on `(P.X, P.μ)`
(justified by compactness of `P.X`, Borel measurability, probability measure `accessible`,
and continuity `continuous`). -/
theorem integrable_meanSquaredDeviation {F : Fields} {P : Vacua F}
    {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X)
    {n : ℕ} {x : Points n} (hx : x ∈ conf n) (v : Fin n → F.W) :
    Integrable (fun p => ‖P.ensemble p n x v - S n x v‖ ^ 2) P.μ := by
  haveI : IsProbabilityMeasure P.μ := hDec.accessible
  exact integrable_norm_sq_sub (hDec.continuous n x hx v) (S n x v)

/-- Under `P.Decomposes S T X`, for any `x ∈ conf n` and `v : Fin n → F.W`, the squared
norm `p ↦ ‖P.ensemble p n x v‖ ^ 2` is integrable on `(P.X, P.μ)`. -/
theorem integrable_component_norm_sq {F : Fields} {P : Vacua F}
    {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X)
    {n : ℕ} {x : Points n} (hx : x ∈ conf n) (v : Fin n → F.W) :
    Integrable (fun p => ‖P.ensemble p n x v‖ ^ 2) P.μ := by
  haveI : IsProbabilityMeasure P.μ := hDec.accessible
  exact integrable_norm_sq (hDec.continuous n x hx v)

/-- The mean squared complex deviation is always nonnegative. -/
theorem meanSquaredDeviation_nonneg {F : Fields} (P : Vacua F) (S : Fields.Kernel F)
    (n : ℕ) (x : Points n) (v : Fin n → F.W) :
    0 ≤ meanSquaredDeviation P S n x v :=
  integral_norm_sq_sub_nonneg P.μ (fun p => P.ensemble p n x v) (S n x v)

/-- Complex variance identity under `P.Decomposes S T X`, for any separated
configuration `x ∈ conf n` and field slots `v : Fin n → F.W`:
`meanSquaredDeviation P S n x v = (∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) - ‖S n x v‖ ^ 2`. -/
theorem meanSquaredDeviation_eq_sub_norm_sq {F : Fields} {P : Vacua F}
    {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X)
    {n : ℕ} {x : Points n} (hx : x ∈ conf n) (v : Fin n → F.W) :
    meanSquaredDeviation P S n x v =
      (∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) - ‖S n x v‖ ^ 2 := by
  haveI : IsProbabilityMeasure P.μ := hDec.accessible
  unfold meanSquaredDeviation
  rw [hDec.preserves n x hx v]
  exact integral_norm_sq_sub_mean_eq (hDec.continuous n x hx v)

/-- Main characterization: under `P.Decomposes S T X`, for fixed `x ∈ conf n` and fixed
field slots `v : Fin n → F.W`, every vacuum component moment equals the ensemble moment
if and only if the mean squared complex deviation vanishes. -/
theorem forall_component_eq_ensemble_iff_meanSquaredDeviation_eq_zero {F : Fields}
    {P : Vacua F} {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X)
    {n : ℕ} {x : Points n} (hx : x ∈ conf n) (v : Fin n → F.W) :
    (∀ p : P.X, P.ensemble p n x v = S n x v) ↔ meanSquaredDeviation P S n x v = 0 := by
  haveI : IsProbabilityMeasure P.μ := hDec.accessible
  exact forall_eq_const_iff_integral_norm_sq_sub_eq_zero hDec.support
    (hDec.continuous n x hx v) (S n x v)

/-- Under `P.Decomposes S T X`, for any `x ∈ conf n` and `v : Fin n → F.W`, equality of
every component moment with `S n x v` is equivalent to `P.μ`-almost-everywhere equality. -/
theorem forall_component_eq_ensemble_iff_ae {F : Fields}
    {P : Vacua F} {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X)
    {n : ℕ} {x : Points n} (hx : x ∈ conf n) (v : Fin n → F.W) :
    (∀ p : P.X, P.ensemble p n x v = S n x v) ↔
      ∀ᵐ p ∂P.μ, P.ensemble p n x v = S n x v :=
  (ae_eq_const_iff_forall_eq_const hDec.support (hDec.continuous n x hx v) (S n x v)).symm

/-- Under `P.Decomposes S T X`, for any `x ∈ conf n` and `v : Fin n → F.W`, equality of
every component moment with `S n x v` is equivalent to constancy across all vacuum
components `p : P.X`. -/
theorem forall_component_eq_ensemble_iff_const {F : Fields}
    {P : Vacua F} {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X)
    {n : ℕ} {x : Points n} (hx : x ∈ conf n) (v : Fin n → F.W) :
    (∀ p : P.X, P.ensemble p n x v = S n x v) ↔
      ∃ c : ℂ, ∀ p : P.X, P.ensemble p n x v = c := by
  haveI : IsProbabilityMeasure P.μ := hDec.accessible
  rw [hDec.preserves n x hx v]
  exact (continuous_constancy_equivalences hDec.support (hDec.continuous n x hx v)).1

/-- Under `P.Decomposes S T X`, for any `x ∈ conf n` and `v : Fin n → F.W`, equality of
every component moment with `S n x v` is equivalent to
`(∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) = ‖S n x v‖ ^ 2`. -/
theorem forall_component_eq_ensemble_iff_second_moment_eq_norm_sq {F : Fields}
    {P : Vacua F} {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X)
    {n : ℕ} {x : Points n} (hx : x ∈ conf n) (v : Fin n → F.W) :
    (∀ p : P.X, P.ensemble p n x v = S n x v) ↔
      (∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) = ‖S n x v‖ ^ 2 := by
  rw [forall_component_eq_ensemble_iff_meanSquaredDeviation_eq_zero hDec hx v,
    meanSquaredDeviation_eq_sub_norm_sq hDec hx v, sub_eq_zero]

/-- Under `P.Decomposes S T X`, for any `x ∈ conf n` and `v : Fin n → F.W`, vanishing
mean squared deviation implies that the selected component `P.chosen` matches the
ensemble moment `S n x v`. -/
theorem chosen_eq_ensemble_of_meanSquaredDeviation_eq_zero {F : Fields}
    {P : Vacua F} {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X)
    {n : ℕ} {x : Points n} (hx : x ∈ conf n) (v : Fin n → F.W)
    (hzero : meanSquaredDeviation P S n x v = 0) :
    P.ensemble P.chosen n x v = S n x v :=
  (forall_component_eq_ensemble_iff_meanSquaredDeviation_eq_zero hDec hx v).mpr hzero P.chosen

/--
**Summary:** Complete characterization of component-moment constancy across vacuum
components in `YM.Massive.Vacua.Decomposes` for a fixed separated configuration
`x ∈ YM.conf n` and fixed field slots `v : Fin n → F.W`:
1. Both `p ↦ ‖P.ensemble p n x v - S n x v‖ ^ 2` and `p ↦ ‖P.ensemble p n x v‖ ^ 2` are
   integrable on `(P.X, P.μ)`;
2. `0 ≤ meanSquaredDeviation P S n x v` and
   `meanSquaredDeviation P S n x v = (∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) - ‖S n x v‖ ^ 2`;
3. `∀ p : P.X, P.ensemble p n x v = S n x v` is equivalent to each of:
   `meanSquaredDeviation P S n x v = 0`, `∃ c : ℂ, ∀ p : P.X, P.ensemble p n x v = c`,
   `∀ᵐ p ∂P.μ, P.ensemble p n x v = S n x v`, and
   `(∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) = ‖S n x v‖ ^ 2`.
- **Upstream Source:** `YM.Massive.Target.Wightman` (`Vacua`, `Vacua.Decomposes`,
  `Vacua.Decomposes.accessible`, `Vacua.Decomposes.support`,
  `Vacua.Decomposes.continuous`, `Vacua.Decomposes.preserves`),
  `YM.Massive.Target.Euclidean` (`Fields`, `Fields.Kernel`),
  `YM.Massive.Target.Physics` (`Momentum`, `Bases`),
  `YM.Space.Configurations` (`Points`, `conf`).
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/
theorem vacua_component_moment_constancy_characterization {F : Fields}
    {P : Vacua F} {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X)
    {n : ℕ} {x : Points n} (hx : x ∈ conf n) (v : Fin n → F.W) :
    Integrable (fun p => ‖P.ensemble p n x v - S n x v‖ ^ 2) P.μ ∧
    Integrable (fun p => ‖P.ensemble p n x v‖ ^ 2) P.μ ∧
    0 ≤ meanSquaredDeviation P S n x v ∧
    meanSquaredDeviation P S n x v = (∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) - ‖S n x v‖ ^ 2 ∧
    ((∀ p : P.X, P.ensemble p n x v = S n x v) ↔ meanSquaredDeviation P S n x v = 0) ∧
    ((∀ p : P.X, P.ensemble p n x v = S n x v) ↔ ∃ c : ℂ, ∀ p : P.X, P.ensemble p n x v = c) ∧
    ((∀ p : P.X, P.ensemble p n x v = S n x v) ↔ ∀ᵐ p ∂P.μ, P.ensemble p n x v = S n x v) ∧
    ((∀ p : P.X, P.ensemble p n x v = S n x v) ↔
      (∫ p, ‖P.ensemble p n x v‖ ^ 2 ∂P.μ) = ‖S n x v‖ ^ 2) :=
  ⟨integrable_meanSquaredDeviation hDec hx v,
   integrable_component_norm_sq hDec hx v,
   meanSquaredDeviation_nonneg P S n x v,
   meanSquaredDeviation_eq_sub_norm_sq hDec hx v,
   forall_component_eq_ensemble_iff_meanSquaredDeviation_eq_zero hDec hx v,
   forall_component_eq_ensemble_iff_const hDec hx v,
   forall_component_eq_ensemble_iff_ae hDec hx v,
   forall_component_eq_ensemble_iff_second_moment_eq_norm_sq hDec hx v⟩

def t002_07_provenance : LeanProvenance where
  localDecl := ``vacua_component_moment_constancy_characterization
  sources := [
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Vacua },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Vacua.Decomposes },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Vacua.Decomposes.accessible },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Vacua.Decomposes.support },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Vacua.Decomposes.continuous },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Vacua.Decomposes.preserves },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Kernel },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Momentum },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Bases },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.Points },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.conf }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_07_provenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_07
