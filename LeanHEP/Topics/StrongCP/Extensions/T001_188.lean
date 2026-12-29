import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_93
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba
import LeanHEP.Topics.StrongCP.Extensions.T001_107
import LeanHEP.Topics.StrongCP.Extensions.T001_190
import Mathlib.Algebra.Order.Round
import LeanHEP.Topics.StrongCP.Extensions.T001_164
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import LeanHEP.Topics.StrongCP.Extensions.T001_166
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Charge windows and the order of the sector sum

Ai:2024cnp (arXiv:2404.16026v2, `cpconservation.tex` L154–160, L173–182, L264–270)
compares summing over sectors before and after the volume limit. Here the probability of
a charge window is its mass divided by the full zero-angle mass. In the Bessel gas and
the periodic lattice models the window is measured on its model-dependent square-root scale.
Dividing by the weight of the zero sector gives unit-modulus fixed-sector limits at every angle.

The Bessel weights specialize Ai:2020ptm (arXiv:2001.07152v5, `CPlimits.tex` L1841–1854)
to a real positive argument. The principal-plaquette law uses a fixed continuous,
strictly positive, even, periodic weight. The shifted Villain law uses fixed β > 0.
For the free rotor, `reply_to_recents.tex` L319–331 motivates separate tests of the
spectral sum between fixed endpoints and the sum over images on the real-line cover.

Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

/-! ## Exchanging the sector sum and the limit -/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

open Filter
open scoped BigOperators Topology

/-- For each tolerance and every sufficiently large finite set of indices, the norm
of the sum over its complement is eventually small along the parameter filter.
The eventual parameter bound may depend on the chosen finite set. -/
def SmallSectorTails {V E : Type*} [NormedAddCommGroup E]
    (l : Filter V) (a : V → ℤ → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset ℤ in atTop, ∀ᶠ v in l,
    ‖∑' k : (sᶜ : Set ℤ), a v k‖ < ε

/-- For summable rows and a summable pointwise limit, convergence of the row sums
is equivalent to eventual control of the norm of the sum outside finite sets.
In particular this criterion for complex rows allows cancellation in each tail. -/
theorem tendsto_tsum_iff_smallSectorTails {V E : Type*} [NormedAddCommGroup E]
    {l : Filter V} {a : V → ℤ → E} {b : ℤ → E}
    (ha : ∀ v, Summable (a v)) (hb : Summable b)
    (hpoint : ∀ k, Tendsto (fun v => a v k) l (𝓝 (b k))) :
    Tendsto (fun v => ∑' k, a v k) l (𝓝 (∑' k, b k)) ↔ SmallSectorTails l a := by
  have hcore (s : Finset ℤ) :
      Tendsto (fun v => ∑ k ∈ s, a v k) l (𝓝 (∑ k ∈ s, b k)) :=
    tendsto_finsetSum s fun k _ => hpoint k
  have hlim : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, b k) atTop (𝓝 (∑' k, b k)) :=
    hb.hasSum
  have hdist (v : V) (s : Finset ℤ) :
      dist (∑' k, a v k) (∑ k ∈ s, a v k) = ‖∑' k : (sᶜ : Set ℤ), a v k‖ := by
    rw [dist_eq_norm, ← (ha v).sum_add_tsum_compl (s := s), add_sub_cancel_left]
  constructor
  · intro htotal ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)] with s hs
    filter_upwards [Metric.tendsto_nhds.mp htotal (ε / 3) (by positivity),
      Metric.tendsto_nhds.mp (hcore s) (ε / 3) (by positivity)] with v hv hvs
    rw [← hdist]
    have h := dist_triangle4 (∑' k, a v k) (∑' k, b k) (∑ k ∈ s, b k) (∑ k ∈ s, a v k)
    rw [dist_comm (∑' k, b k) _, dist_comm (∑ k ∈ s, b k) (∑ k ∈ s, a v k)] at h
    linarith
  · intro ht
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨s, hs, htail⟩ :=
      ((Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)).and
        (ht (ε / 3) (by positivity))).exists
    filter_upwards [htail, Metric.tendsto_nhds.mp (hcore s) (ε / 3) (by positivity)] with v hv hvs
    have h := dist_triangle4 (∑' k, a v k) (∑ k ∈ s, a v k) (∑ k ∈ s, b k) (∑' k, b k)
    rw [hdist] at h
    linarith

/-- For nonnegative real summable rows with pointwise limits along a nontrivial
filter, small tails are necessary and sufficient for a summable limit and for
convergence of the row sums to its sum. -/
theorem nonneg_interchange_iff_smallSectorTails {V : Type*}
    {l : Filter V} [l.NeBot] {a : V → ℤ → ℝ} {b : ℤ → ℝ}
    (ha : ∀ v, Summable (a v)) (hn : ∀ v k, 0 ≤ a v k)
    (hpoint : ∀ k, Tendsto (fun v => a v k) l (𝓝 (b k))) :
    (Summable b ∧ Tendsto (fun v => ∑' k, a v k) l (𝓝 (∑' k, b k))) ↔
      SmallSectorTails l a := by
  constructor
  · rintro ⟨hb, htotal⟩
    exact (tendsto_tsum_iff_smallSectorTails ha hb hpoint).mp htotal
  · intro ht
    obtain ⟨s, hs⟩ := (ht 1 zero_lt_one).exists
    have hcore (t : Finset ℤ) :
        Tendsto (fun v => ∑ k ∈ t, a v k) l (𝓝 (∑ k ∈ t, b k)) :=
      tendsto_finsetSum t fun k _ => hpoint k
    have hb : Summable b := by
      apply summable_of_sum_le (c := (∑ k ∈ s, b k) + 2)
        (fun k => ge_of_tendsto' (hpoint k) (fun v => hn v k))
      intro t
      apply le_of_tendsto (hcore t)
      filter_upwards [hs, Metric.tendsto_nhds.mp (hcore s) 1 zero_lt_one] with v hv hvs
      have hle := (ha v).sum_le_tsum t (fun k _ => hn v k)
      rw [← (ha v).sum_add_tsum_compl (s := s)] at hle
      have htail := Real.le_norm_self (∑' k : (sᶜ : Set ℤ), a v k)
      rw [Real.dist_eq] at hvs
      have hdiff := (abs_lt.mp hvs).2
      linarith
    exact ⟨hb, (tendsto_tsum_iff_smallSectorTails ha hb hpoint).mpr ht⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_188

/-! ## The dilute gas -/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_93
open LeanHEP.Topics.StrongCP.Audits.R001_42

noncomputable section

/-- For x ≥ 0 this is the zero-angle probability mass, normalized by exp(x). -/
def gasMass (x : ℝ) (q : ℤ) := Real.exp (-x) * besselI q x

theorem gasMass_hasSum (x : ℝ) : HasSum (gasMass x) 1 := by
  have hb : HasSum (fun q : ℤ => besselI q x) (Real.exp x) := by
    simpa only [zero_mul, Real.exp_zero, one_mul, Real.cosh_zero, mul_one, show 2 * (x / 2) = x by ring] using hasSum_bessel_genFun (x/2) 0
  unfold gasMass
  simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using hb.mul_left (Real.exp (-x))

theorem gasMass_pos {x : ℝ} (hx : 0 < x) (q : ℤ) : 0 < gasMass x q :=
  mul_pos (Real.exp_pos _) (besselI_pos_int _ hx)

/-- The integer law with masses exp(-x) I_q(x), for positive Bessel argument. -/
def gasPMF (x : ℝ) (hx : 0 < x) : PMF ℤ :=
  ⟨fun q => ENNReal.ofReal (gasMass x q), by
    apply CompleteLattice.summable.hasSum_iff.mpr
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => (gasMass_pos hx q).le)
      (gasMass_hasSum x).summable, (gasMass_hasSum x).tsum_eq, ENNReal.ofReal_one]⟩

/-- Law of the total charge in units of √x. -/
def scaledGas (x : ℝ) (hx : 0 < x) : ProbabilityMeasure ℝ :=
  ⟨((gasPMF x hx).toMeasure).map (fun q : ℤ => (q : ℝ) / Real.sqrt x),
    inferInstance⟩

theorem charFun_scaledGas {x : ℝ} (hx : 0 < x) (t : ℝ) :
    charFun (scaledGas x hx) t = (Real.exp (x * (Real.cos (t / Real.sqrt x) - 1)) : ℂ) := by
  rw [charFun_apply_real]
  change (∫ y, Complex.exp (↑t * ↑y * Complex.I)
    ∂((gasPMF x hx).toMeasure.map (fun q : ℤ => (q : ℝ) / Real.sqrt x))) = _
  rw [integral_map (by fun_prop) (by fun_prop), PMF.integral_eq_tsum]
  · have h := besselI_series x (t / Real.sqrt x)
    unfold series at h
    calc
      _ = (Real.exp (-x) : ℂ) * ∑' q : ℤ, (besselI q x : ℂ) *
          Complex.exp (Complex.I * (q : ℂ) * ↑(t / Real.sqrt x)) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro q
        change (ENNReal.ofReal (gasMass x q)).toReal • _ = _
        rw [ENNReal.toReal_ofReal (gasMass_pos hx q).le, Complex.real_smul]
        simp only [gasMass, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast]
        rw [mul_assoc, show (t : ℂ) * (↑q / ↑(Real.sqrt x)) * Complex.I = Complex.I * ↑q * (↑t / ↑(Real.sqrt x)) by ring]
      _ = _ := by rw [h, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  · apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    filter_upwards with q
    simp [Complex.norm_exp]

theorem gasExponent_tendsto {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hxTop : Tendsto x atTop atTop) (t : ℝ) :
    Tendsto (fun n => x n * (Real.cos (t / Real.sqrt (x n)) - 1)) atTop (𝓝 (-(t^2)/2)) := by
  let z := fun n => t / (2 * Real.sqrt (x n))
  have hz : Tendsto z atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp hxTop).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hs : Tendsto (fun n => Real.sinc (z n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.sinc_zero] using (Real.continuous_sinc.tendsto 0).comp hz
  have hl := (hs.pow 2).const_mul (-(t^2)/2)
  simp only [one_pow, mul_one] at hl
  refine hl.congr fun n => ?_
  have hpos := Real.sqrt_pos.2 (hx n)
  have heq : t / Real.sqrt (x n) = 2 * z n := by dsimp [z]; ring
  rw [heq, Real.cos_two_mul_eq_one_sub]
  have hsin : Real.sin (z n) = Real.sinc (z n) * z n := by
    by_cases h : z n = 0
    · simp [h]
    · simp [Real.sinc_of_ne_zero h, h]
  rw [hsin]
  dsimp [z]
  field_simp [hpos.ne']
  ring_nf
  simp [Real.sq_sqrt (hx n).le]
  ring

/-- At positive volumes with x tending to infinity, the rescaled gas law converges
weakly to the standard Gaussian. -/
theorem scaledGas_tendsto {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hxTop : Tendsto x atTop atTop) :
    Tendsto (fun n => scaledGas (x n) (hx n)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 1) t))
  rw [charFun_gaussianReal]
  simp only [charFun_scaledGas]
  simpa [Function.comp_def, Complex.ofReal_exp, neg_div]
    using (Complex.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (gasExponent_tendsto hx hxTop t))

/-- For a continuous function g, weak convergence of the laws and convergence of the thresholds to b
give convergence of the moving sublevel probabilities when the limiting law assigns zero mass to {g = b}. -/
theorem movingWindow {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (hμ : Tendsto μ atTop (𝓝 ν)) {g : ℝ → ℝ} (hg : Continuous g)
    {r : ℕ → ℝ} {b : ℝ} (hr : Tendsto r atTop (𝓝 b))
    (hnull : (ν : Measure ℝ) {y | g y = b} = 0) :
    Tendsto (fun n => (μ n : Measure ℝ) {y | g y ≤ r n}) atTop
      (𝓝 ((ν : Measure ℝ) {y | g y ≤ b})) := by
  let S : Set (ℝ × ℝ) := {p | g p.1 ≤ p.2}
  have hS : IsClosed S := isClosed_le (hg.comp continuous_fst) continuous_snd
  have slice (m : ProbabilityMeasure ℝ) (u : ℝ) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
      (m.prod (diracProba u) : Measure (ℝ × ℝ)) s =
        (m : Measure ℝ) ((fun y => (y,u)) ⁻¹' s) := by
    change ((m : Measure ℝ).prod (Measure.dirac u)) s = _
    rw [Measure.prod_dirac, Measure.map_apply (by fun_prop) hs]
  have hprod := (ProbabilityMeasure.continuous_prod.tendsto (ν,diracProba b)).comp
    (hμ.prodMk_nhds ((continuous_diracProba.tendsto b).comp hr))
  change Tendsto (fun n => (μ n).prod (diracProba (r n))) atTop (𝓝 (ν.prod (diracProba b))) at hprod
  have hb : (ν.prod (diracProba b) : Measure (ℝ × ℝ)) (frontier S) = 0 := by
    rw [slice _ _ _ isClosed_frontier.measurableSet]
    apply measure_mono_null _ hnull
    intro y hy
    exact frontier_le_subset_eq (hg.comp continuous_fst) continuous_snd hy
  simpa only [slice _ _ _ hS.measurableSet, S, preimage_ofPred_eq] using
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hprod hb

/-- For x ≥ 0 this is the probability of the integer interval [-N,N], with exp(x) in the denominator. -/
def gasWindow (x : ℝ) (N : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), gasMass x q

lemma scaledGas_window {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (scaledGas x hx : Measure ℝ) {y | Real.arctan |y| ≤ Real.arctan (N / Real.sqrt x)} =
      ENNReal.ofReal (gasWindow x N) := by
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have heq : (fun q : ℤ => (q : ℝ) / Real.sqrt x) ⁻¹'
      {y | Real.arctan |y| ≤ Real.arctan (N / Real.sqrt x)} = (s : Set ℤ) := by
    ext q
    change Real.arctan |(q : ℝ) / Real.sqrt x| ≤ _ ↔ q ∈ s
    rw [Real.arctan_le_arctan_iff, abs_div, abs_of_pos (Real.sqrt_pos.2 hx),
      div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hx), abs_le, Finset.mem_Icc]
    exact_mod_cast Iff.rfl
  change (((gasPMF x hx).toMeasure).map _) _ = _
  rw [Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const),
    heq, PMF.toMeasure_apply_finset]
  exact (ENNReal.ofReal_sum_of_nonneg (fun q _ => (gasMass_pos hx q).le)).symm

/-- For complex rows with pointwise limits along a nontrivial filter, a summable majorant
for the norms on all sufficiently late rows ensures absolute convergence there and at the limit,
and permits the limit to pass through the sum. -/
theorem complex_interchange_of_majorant {V : Type*} {l : Filter V} [l.NeBot]
    {a : V → ℤ → ℂ} {b : ℤ → ℂ} {B : ℤ → ℝ} (hB : Summable B)
    (hp : ∀ k, Tendsto (fun v => a v k) l (𝓝 (b k)))
    (hdom : ∀ᶠ v in l, ∀ k, ‖a v k‖ ≤ B k) :
    Summable (fun k => ‖b k‖) ∧ (∀ᶠ v in l, Summable (fun k => ‖a v k‖)) ∧
      Tendsto (fun v => ∑' k, a v k) l (𝓝 (∑' k, b k)) := by
  refine ⟨hB.of_norm_bounded (fun k => ?_), ?_, tendsto_tsum_of_dominated_convergence hB hp hdom⟩
  · rw [norm_norm]
    exact le_of_tendsto (hp k).norm (hdom.mono fun v h => h k)
  · filter_upwards [hdom] with v hv
    exact hB.of_norm_bounded (fun k => by simpa only [norm_norm] using hv k)

/-- For an atomless weak limit, the moving symmetric interval can be evaluated
under the limiting law with an error tending to zero, for every radius sequence. -/
theorem movingInterval_error {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    [NullSingletonClass (ν : Measure ℝ)] (hμ : Tendsto μ atTop (𝓝 ν)) (r : ℕ → ℝ) :
    Tendsto (fun n => (μ n : Measure ℝ).real (Icc (-r n) (r n)) -
      (ν : Measure ℝ).real (Icc (-r n) (r n))) atTop (𝓝 0) := by
  let g (y : ℝ) := Real.arctan |y|
  have hg : Continuous g := Real.continuous_arctan.comp continuous_abs
  have heq (u : ℝ) : {y | g y ≤ Real.arctan u} = Icc (-u) u := by
    ext; exact Real.arctan_le_arctan_iff.trans abs_le
  have hnull (b : ℝ) : (ν : Measure ℝ) {y | g y = b} = 0 := by
    by_cases h : ∃ v, g v = b
    · obtain ⟨v, rfl⟩ := h
      apply measure_mono_null (t := ({v,-v} : Set ℝ)) _ (((Set.finite_singleton (-v)).insert v).measure_zero _)
      intro y hy
      rcases abs_eq_abs.mp (Real.arctan_injective hy) with h | h <;> simp [h]
    · have hEmpty : {y | g y = b} = ∅ := eq_empty_iff_forall_notMem.2 (fun y hy => h ⟨y,hy⟩)
      simp [hEmpty]
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨b, _, ms, hms, hb⟩ := isCompact_Icc.tendsto_subseq
    (s := Icc (-(Real.pi/2)) (Real.pi/2)) (x := fun n => Real.arctan (r (ns n)))
    (fun n => ⟨by linarith [Real.neg_pi_div_two_lt_arctan (r (ns n))],
      (Real.arctan_lt_pi_div_two _).le⟩)
  refine ⟨ms, ?_⟩
  have h1 := movingWindow (hμ.comp (hns.comp hms.tendsto_atTop)) hg hb (hnull b)
  have h2 := movingWindow (μ := fun _ => ν) tendsto_const_nhds hg hb (hnull b)
  have hReal := ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) {y | g y ≤ b})
  simpa only [Function.comp_def, heq, measureReal_def, sub_self] using
    (hReal.comp h1).sub (hReal.comp h2)

/-- For positive x tending to infinity, the Gaussian window approximation holds for every
sequence of natural cutoffs, including oscillating N/√x. -/
theorem gasWindow_arbitrary {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hxTop : Tendsto x atTop atTop) (N : ℕ → ℕ) :
    Tendsto (fun n => gasWindow (x n) (N n) - (gaussianReal 0 1).real
      (Icc (-(N n / Real.sqrt (x n))) (N n / Real.sqrt (x n)))) atTop (𝓝 0) := by
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  let _ : NullSingletonClass (ν : Measure ℝ) := nullSingletonClass_gaussianReal one_ne_zero
  have h := movingInterval_error (ν := ν) (scaledGas_tendsto hx hxTop) (fun n => (N n : ℝ) / Real.sqrt (x n))
  refine h.congr fun n => ?_
  congr 1
  have he (r : ℝ) : Icc (-r) r = {y | Real.arctan |y| ≤ Real.arctan r} := by
    ext; exact (Real.arctan_le_arctan_iff.trans abs_le).symm
  rw [measureReal_def, he, scaledGas_window, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun q _ => (gasMass_pos (hx n) q).le

/-- The probability captured by a symmetric interval in the standard normal law. -/
def gaussianFraction (b : ℝ) : ℝ := (gaussianReal 0 1).real (Icc (-b) b)

lemma arctanWindow_eq (r : ℝ) :
    {y : ℝ | Real.arctan |y| ≤ Real.arctan r} = Icc (-r) r := by
  ext; exact Real.arctan_le_arctan_iff.trans abs_le

theorem gaussianFraction_zero : gaussianFraction 0 = 0 := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  simp [gaussianFraction, measureReal_def]

theorem gaussianFraction_tendsto {r : ℕ → ℝ} {b : ℝ} (hr : Tendsto r atTop (𝓝 b)) :
    Tendsto (fun n => gaussianFraction (r n)) atTop (𝓝 (gaussianFraction b)) := by
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  let _ : NullSingletonClass (ν : Measure ℝ) := nullSingletonClass_gaussianReal one_ne_zero
  have hnull : (ν : Measure ℝ) {y | |y| = b} = 0 := by
    apply measure_mono_null (t := ({b,-b} : Set ℝ)) _ (((Set.finite_singleton (-b)).insert b).measure_zero _)
    intro y hy
    change |y| = b at hy
    rcases le_or_gt 0 y with h | h <;> simp_all [abs_of_nonneg, abs_of_neg, neg_eq_iff_eq_neg]
  have h := movingWindow (μ := fun _ => ν) tendsto_const_nhds continuous_abs hr hnull
  have heq (u : ℝ) : {y : ℝ | |y| ≤ u} = Icc (-u) u := by
    ext y
    exact (abs_le : |y| ≤ u ↔ -u ≤ y ∧ y ≤ u)
  simpa only [heq, Function.comp_def, gaussianFraction, measureReal_def, ν, ProbabilityMeasure.coe_mk] using
    (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) _)).comp h

theorem gaussianFraction_tendsto_one {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) :
    Tendsto (fun n => gaussianFraction (r n)) atTop (𝓝 1) := by
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have heq : {y : ℝ | Real.arctan |y| ≤ Real.pi / 2} = univ :=
    eq_univ_of_forall fun y => (Real.arctan_lt_pi_div_two _).le
  have hnull : (ν : Measure ℝ) {y | Real.arctan |y| = Real.pi / 2} = 0 := by
    simp [show {y : ℝ | Real.arctan |y| = Real.pi / 2} = ∅ from
      eq_empty_iff_forall_notMem.2 fun y => (Real.arctan_lt_pi_div_two _).ne]
  have h := movingWindow (μ := fun _ => ν) tendsto_const_nhds (g := fun y => Real.arctan |y|)
    (by fun_prop) (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp hr) hnull
  simp only [Function.comp_apply, arctanWindow_eq, heq, measure_univ] at h
  exact_mod_cast (show Tendsto (fun n => gaussianFraction (r n)) atTop (𝓝 (1 : ℝ≥0∞).toReal) from
    (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp h)

/-- At x = 0 every symmetric window of natural half-width has mass one. -/
theorem gasWindow_zero_intensity (N : ℕ) : gasWindow 0 N = 1 := by
  classical
  simp [gasWindow, gasMass, LeanHEP.Topics.StrongCP.GenFun.besselI_at_zero]

/-- For positive x tending to infinity and N/√x tending to a finite b, the captured mass
converges to the standard Gaussian probability in [-b,b]. -/
theorem gasWindow_finite {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hxTop : Tendsto x atTop atTop) (N : ℕ → ℕ) {b : ℝ}
    (hr : Tendsto (fun n => (N n : ℝ) / Real.sqrt (x n)) atTop (𝓝 b)) :
    Tendsto (fun n => gasWindow (x n) (N n)) atTop (𝓝 (gaussianFraction b)) := by
  simpa only [sub_add_cancel, zero_add, gaussianFraction] using
    (gasWindow_arbitrary hx hxTop N).add (gaussianFraction_tendsto hr)

/-- For positive x tending to infinity, a window with N/√x tending to infinity captures all mass in the limit. -/
theorem gasWindow_fast {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hxTop : Tendsto x atTop atTop) (N : ℕ → ℕ)
    (hr : Tendsto (fun n => (N n : ℝ) / Real.sqrt (x n)) atTop atTop) :
    Tendsto (fun n => gasWindow (x n) (N n)) atTop (𝓝 1) := by
  simpa only [sub_add_cancel, zero_add, gaussianFraction] using
    (gasWindow_arbitrary hx hxTop N).add (gaussianFraction_tendsto_one hr)

/-- For positive x tending to infinity, every fixed charge window loses all probability. -/
theorem gasWindow_fixed {x : ℕ → ℝ} (hx : ∀ n, 0 < x n)
    (hxTop : Tendsto x atTop atTop) (N : ℕ) :
    Tendsto (fun n => gasWindow (x n) N) atTop (𝓝 0) := by
  simpa only [gaussianFraction_zero] using gasWindow_finite hx hxTop (fun _ => N)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hxTop) :
      Tendsto (fun n => (N : ℝ) / Real.sqrt (x n)) atTop (𝓝 0))

end
end LeanHEP.Topics.StrongCP.Extensions.T001_188

/-! ## Angle-dependent gas weights -/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

noncomputable section

open Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.GenFun (norm_exp_int_mul)
open LeanHEP.Topics.StrongCP.Audits.R001_42 (besselI_summable besselI_series)
open LeanHEP.Topics.StrongCP.Extensions.T001_92 (besselI_pos)
open LeanHEP.Topics.StrongCP.Extensions.T001_97 (besselIC besselIC_ofReal)
open LeanHEP.Topics.StrongCP.Extensions.T001_102 (ray)
open LeanHEP.Topics.StrongCP.Extensions.T001_107 (mode mode_tendsto density_tendsto_zero
  density_tendsto_atTop)

/-- The gas sector with Fourier weight exp(i q θ) and Bessel argument x. -/
def gasAngleTerm (x θ : ℝ) (q : ℤ) : ℂ :=
  (besselI q x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))

/-- The finite-argument gas series converges absolutely at every real angle. -/
theorem gasAngle_abs_summable (x θ : ℝ) : Summable (fun q : ℤ => ‖gasAngleTerm x θ q‖) := by
  simpa only [gasAngleTerm, norm_mul, norm_exp_int_mul, mul_one, Complex.norm_real] using
    besselI_summable x

/-- The phased total equals exp(x cos θ), which is strictly positive for real x and θ. -/
theorem gasAngle_hasSum (x θ : ℝ) :
    HasSum (gasAngleTerm x θ) (Real.exp (x * Real.cos θ) : ℂ) := by
  rw [← besselI_series x θ]
  exact (gasAngle_abs_summable x θ).of_norm.hasSum

theorem gasAngle_total_ne_zero (x θ : ℝ) : (∑' q, gasAngleTerm x θ q) ≠ 0 := by
  rw [(gasAngle_hasSum x θ).tsum_eq]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)

/-- Dividing each term by the summed, phased partition function gives a series of total one. -/
theorem gasAngle_total_normalized_hasSum (x θ : ℝ) :
    HasSum (fun q : ℤ => gasAngleTerm x θ q / ∑' k, gasAngleTerm x θ k) 1 := by
  simpa only [div_self (gasAngle_total_ne_zero x θ)] using
    (gasAngle_abs_summable x θ).of_norm.hasSum.div_const (∑' k, gasAngleTerm x θ k)

/-- For x > 0 the zero-charge denominator I₀(x) is nonzero. -/
theorem gasAngle_zero_sector_ne_zero {x : ℝ} (hx : 0 < x) (θ : ℝ) :
    gasAngleTerm x θ 0 ≠ 0 := by
  simpa [gasAngleTerm] using (besselI_pos 0 hx).ne'

/-- For every fixed charge and angle the zero-sector-normalized term approaches its
unit phase as the positive argument tends to infinity. -/
theorem gasAngle_zero_sector_limit (θ : ℝ) (q : ℤ) :
    Tendsto (fun x : ℝ => gasAngleTerm x θ q / gasAngleTerm x θ 0) atTop
      (𝓝 (Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)))) := by
  have hr := mode_tendsto (φ := 0) (by simpa using Real.pi_div_two_pos) q
  simp only [mode, ray, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    besselIC_ofReal] at hr
  convert hr.mul_const (Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))) using 1
  · ext x
    simp [gasAngleTerm, div_mul_eq_mul_div]
  · simp

/-- The sequence of limiting phases after normalization by the zero sector is nonsummable at every angle. -/
theorem gasAngle_limiting_phases_not_summable (θ : ℝ) :
    ¬ Summable (fun q : ℤ => Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ))) := by
  intro h
  have hnorm := h.norm
  simp only [norm_exp_int_mul, summable_const_iff, one_ne_zero] at hnorm

theorem gasAngle_density_norm (x θ : ℝ) :
    ‖Complex.exp (ray 0 x * (Real.cos θ : ℂ)) /
      besselIC 0 (ray 0 x)‖ =
      ‖(∑' k, gasAngleTerm x θ k) / gasAngleTerm x θ 0‖ := by
  rw [(gasAngle_hasSum x θ).tsum_eq]
  simp [ray, gasAngleTerm, besselIC_ofReal, Complex.ofReal_exp]

theorem gasAngle_norm_factor {x : ℝ} (hx : 0 < x) (θ : ℝ) (q : ℤ) :
    ‖gasAngleTerm x θ q / ∑' k, gasAngleTerm x θ k‖ =
      ‖gasAngleTerm x θ q / gasAngleTerm x θ 0‖ *
      ‖(∑' k, gasAngleTerm x θ k) / gasAngleTerm x θ 0‖⁻¹ := by
  simp only [norm_div, inv_div]
  field_simp [norm_ne_zero_iff.mpr (gasAngle_zero_sector_ne_zero hx θ),
    norm_ne_zero_iff.mpr (gasAngle_total_ne_zero x θ)]

/-- At fixed θ with cos θ < 1 and fixed q, the norm of the term divided by its phased total tends to infinity as x grows. -/
theorem gasAngle_total_normalized_norm_atTop {θ : ℝ} (hθ : Real.cos θ < 1) (q : ℤ) :
    Tendsto (fun x : ℝ => ‖gasAngleTerm x θ q / ∑' k, gasAngleTerm x θ k‖) atTop atTop := by
  have hden : Tendsto (fun x => ‖(∑' k, gasAngleTerm x θ k) / gasAngleTerm x θ 0‖)
      atTop (𝓝 0) := by
    simpa only [gasAngle_density_norm, norm_zero] using
      (density_tendsto_zero (φ := 0) (by simpa using Real.pi_div_two_pos) hθ).norm
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < ‖(∑' k, gasAngleTerm x θ k) / gasAngleTerm x θ 0‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact norm_pos_iff.mpr (div_ne_zero (gasAngle_total_ne_zero x θ) (gasAngle_zero_sector_ne_zero hx θ))
  have hi := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hden, hpos⟩)
  have hnum := (gasAngle_zero_sector_limit θ q).norm
  rw [norm_exp_int_mul] at hnum
  refine (hnum.pos_mul_atTop one_pos hi).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (gasAngle_norm_factor hx θ q).symm

/-- At fixed θ with cos θ = 1 and fixed q, the term divided by its phased total tends to zero as x grows. -/
theorem gasAngle_total_normalized_zero {θ : ℝ} (hθ : Real.cos θ = 1) (q : ℤ) :
    Tendsto (fun x : ℝ => gasAngleTerm x θ q / ∑' k, gasAngleTerm x θ k) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hden : Tendsto (fun x => ‖(∑' k, gasAngleTerm x θ k) / gasAngleTerm x θ 0‖)
      atTop atTop := by
    simpa only [gasAngle_density_norm] using
      density_tendsto_atTop (φ := 0) (by simpa using Real.pi_div_two_pos) hθ
  have h := (gasAngle_zero_sector_limit θ q).norm.mul (tendsto_inv_atTop_zero.comp hden)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (gasAngle_norm_factor hx θ q).symm

/-- At every fixed angle and charge the phased term divided by the zero-angle total tends to zero as x grows. -/
theorem gasAngle_positive_total_limit (θ : ℝ) (q : ℤ) :
    Tendsto (fun x : ℝ => gasAngleTerm x θ q / ∑' k, gasAngleTerm x 0 k) atTop (𝓝 0) := by
  have h := (gasAngle_total_normalized_zero Real.cos_zero q).mul_const
    (Complex.exp (Complex.I * (q : ℂ) * (θ : ℂ)))
  simpa only [zero_mul] using h.congr (fun x => by
    simp [gasAngleTerm, div_mul_eq_mul_div])

end
end LeanHEP.Topics.StrongCP.Extensions.T001_188

/-! ## Principal plaquette angles -/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_184
open LeanHEP.Topics.StrongCP.Extensions.T001_190

lemma principal_off_box (W : PlaquetteWeight) (P : ℕ) {q : ℤ}
    (hq : q ∉ Finset.Icc (-(P : ℤ)) P) : probSector W P q = 0 := by
  cases P with
  | zero => simp [probSector, sectorIntegral, show q ≠ 0 by simpa using hq]
  | succ P => simp [probSector, sector_off_box W (by omega : 1 ≤ P+1) hq]

lemma principalSector_nonneg (W : PlaquetteWeight) (P : ℕ) (q : ℤ) :
    0 ≤ probSector W P q :=
  div_nonneg (sectorIntegral_nonneg W P q) (pow_nonneg (Z0_pos W).le _)

lemma principalCentral_pos (W : PlaquetteWeight) (P : ℕ) : 0 < sectorIntegral W P 0 := by
  cases P with
  | zero => simp [sectorIntegral]
  | succ P => exact sectorIntegral_pos_of_two_mul_abs_lt W (by omega) (by simp)

def principalTotal (W : PlaquetteWeight) (P : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc (-(P : ℤ)) P, probSector W P q

lemma principalTotal_pos (W : PlaquetteWeight) (P : ℕ) : 0 < principalTotal W P := by
  refine lt_of_lt_of_le (div_pos (principalCentral_pos W P) (pow_pos (Z0_pos W) P)) ?_
  exact Finset.single_le_sum (f := probSector W P) (fun q _ => principalSector_nonneg W P q)
    (show (0 : ℤ) ∈ Finset.Icc (-(P : ℤ)) P by simp)

def principalMass (W : PlaquetteWeight) (P : ℕ) (q : ℤ) : ℝ :=
  probSector W P q / principalTotal W P

lemma principalMass_nonneg (W : PlaquetteWeight) (P : ℕ) (q : ℤ) : 0 ≤ principalMass W P q :=
  div_nonneg (principalSector_nonneg W P q) (principalTotal_pos W P).le

lemma principalMass_sum (W : PlaquetteWeight) (P : ℕ) : HasSum (principalMass W P) 1 := by
  have H : HasSum (probSector W P) (principalTotal W P) := hasSum_sum_of_ne_finset_zero (s := Finset.Icc (-(P : ℤ)) P)
    (f := probSector W P) (fun q hq => principal_off_box W P hq)
  unfold principalMass
  simpa only [div_self (principalTotal_pos W P).ne']
    using H.div_const (principalTotal W P)

/-- Probability of the symmetric integer window at zero vacuum angle. -/
def principalWindow (W : PlaquetteWeight) (P N : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) N, principalMass W P q

/-- Finite-volume phased sectors have finite support for every real angle. -/
theorem principal_angle_absolute (W : PlaquetteWeight) (P : ℕ) (θ : ℝ) :
    Summable (fun q : ℤ => ‖chargePhase θ q * (sectorIntegral W P q : ℂ)‖) := by
  apply (hasSum_sum_of_ne_finset_zero (s := Finset.Icc (-(P : ℤ)) P) _).summable
  intro q hq
  have h := principal_off_box W P hq
  have hq' := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ (Z0_pos W).ne')
  simp [hq']

/-- At fixed weight, twist and charge, the phased sector divided by the positive central sector
converges to its unit phase as P tends to infinity. -/
theorem principal_central_limit (W : PlaquetteWeight) (θ : ℝ) (q : ℤ) :
    Tendsto (fun P => chargePhase θ q * ((sectorIntegral W P q / sectorIntegral W P 0 : ℝ) : ℂ))
      atTop (𝓝 (chargePhase θ q)) := by
  have h : Tendsto (fun n => sectorIntegral W n q / sectorIntegral W n 0) atTop (𝓝 1) := by
    simpa using (sector_quotient_limits W 0 q 0).1
  simpa using ((Complex.continuous_ofReal.tendsto 1).comp h).const_mul (chargePhase θ q)

theorem principal_limits_not_summable (θ : ℝ) : ¬ Summable (fun q : ℤ => chargePhase θ q) := by
  intro hs
  have hh : Summable (fun _ : ℤ => (1 : ℝ)) := by
    simpa only [norm_chargePhase] using hs.norm
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp hh)

/-- Probability mass function of the integer principal-branch charge. -/
def principalPMF (W : PlaquetteWeight) (P : ℕ) : PMF ℤ := by
  refine ⟨fun q => ENNReal.ofReal (principalMass W P q), ?_⟩
  have h := principalMass_sum W P
  rw [← ENNReal.ofReal_one, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (principalMass_nonneg W P) h.summable]
  exact CompleteLattice.summable.hasSum

/-- Law of the real variable 2πuq under the normalized integer charge distribution. -/
def principalLaw (W : PlaquetteWeight) (P : ℕ) (u : ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨(principalPMF W P).toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ)
    (fun q : ℤ => (q : ℝ) * (2 * Real.pi * u))

theorem principalLaw_window (W : PlaquetteWeight) (P N : ℕ) {u : ℝ} (hu : 0 < u) :
    (principalLaw W P u : Measure ℝ)
      {y | Real.arctan |y| ≤ Real.arctan (N * (2 * Real.pi * u))} =
      ENNReal.ofReal (principalWindow W P N) := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hc : 0 < 2 * Real.pi * u := by positivity
  have hpre : (fun q : ℤ => (q : ℝ) * (2 * Real.pi * u)) ⁻¹'
      {y | Real.arctan |y| ≤ Real.arctan (N * (2 * Real.pi * u))} = (S : Set ℤ) := by
    ext q
    change Real.arctan |(q : ℝ) * (2 * Real.pi * u)| ≤ _ ↔ q ∈ S
    rw [Real.arctan_le_arctan_iff, abs_mul, abs_of_pos hc, mul_le_mul_iff_left₀ hc,
      abs_le, Finset.mem_Icc]
    exact_mod_cast Iff.rfl
  change (((principalPMF W P).toMeasure).map _) _ = _
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_le (by fun_prop) measurable_const),
    hpre, PMF.toMeasure_apply_finset]
  exact (ENNReal.ofReal_sum_of_nonneg (fun q _ => principalMass_nonneg W P q)).symm

theorem principalLaw_charFun (W : PlaquetteWeight) (P : ℕ) (hP : 2 ≤ P) (u t : ℝ) :
    charFun (principalLaw W P u) t = ((aliases W P (-(u*t)) / principalTotal W P : ℝ) : ℂ) := by
  let f (q : ℤ) := (q : ℝ) * (2 * Real.pi * u)
  let g (x : ℝ) := Complex.exp ((t : ℂ) * x * Complex.I)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hf : Measurable f := measurable_of_countable f
  have hInt : Integrable (fun q => g (f q)) (principalPMF W P).toMeasure := by
    refine (integrable_const (1 : ℝ)).mono' (hg.measurable.comp hf).aestronglyMeasurable ?_
    filter_upwards with q
    simp [g, Complex.norm_exp]
  rw [charFun_apply_real]
  change ∫ x, g x ∂((principalPMF W P).toMeasure.map f) = _
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable, PMF.integral_eq_tsum _ _ hInt]
  let S := Finset.Icc (-(P : ℤ)) (P : ℤ)
  have hgq (q : ℤ) : g (f q) = osc (u*t) q := by
    unfold g f osc
    congr 1
    push_cast
    ring
  change (∑' q, (ENNReal.ofReal (principalMass W P q)).toReal • g (f q)) = _
  simp_rw [ENNReal.toReal_ofReal (principalMass_nonneg W P _), Complex.real_smul, hgq]
  rw [tsum_eq_sum (s := S) (fun q hq => by simp [principalMass, principal_off_box W P hq]),
    Complex.ofReal_div, ← sector_char_sum W hP, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q _
  simp only [principalMass, Complex.ofReal_div, neg_neg]
  ring

lemma principal_alias_error (W : PlaquetteWeight) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => aliases W n (s n) - phiW W (s n)^n) atTop (𝓝 0) := by
  obtain ⟨C, η, _, hη, hη1, _, h⟩ := alias_gap W
  have hn : Tendsto (fun n : ℕ => n-2) atTop atTop :=
    tendsto_atTop.mpr fun k => (eventually_ge_atTop (k+2)).mono fun _ h => by omega
  have hsmall : ∀ᶠ n in atTop, |s n| ≤ 1/2 :=
    ((show Tendsto (fun n => |s n|) atTop (𝓝 0) by simpa using hs.abs).eventually_le_const
      (by norm_num : (0 : ℝ) < 1/2))
  have hz := ((tendsto_pow_atTop_nhds_zero_of_lt_one hη hη1).comp hn).const_mul C
  have hnorm := squeeze_zero' (Eventually.of_forall fun n => abs_nonneg (aliases W n (s n) -
    phiW W (s n)^n)) (by
      filter_upwards [eventually_ge_atTop 2, hsmall] with n hn hs'
      exact (h n (s n) hn).2 hs') (by simpa only [Function.comp_apply, mul_zero] using hz)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hnorm)

theorem principalTotal_tendsto (W : PlaquetteWeight) :
    Tendsto (principalTotal W) atTop (𝓝 1) := by
  have h := (principal_alias_error W (s := fun _ => 0) tendsto_const_nhds).add_const 1
  simp only [phiW_zero, one_pow, sub_add_cancel, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with P hP
  have hc := congrArg Complex.re (sector_char_sum W hP 0)
  simpa [principalTotal, osc] using hc.symm

/-- Characteristic functions of the real single-plaquette weight in a shrinking Fourier window. -/
theorem principal_phi_power (W : PlaquetteWeight) (a : ℝ) :
    Tendsto (fun n : ℕ => phiW W (a / Real.sqrt n)^n) atTop
      (𝓝 (Real.exp (-(varW W / 2 * a^2)))) := by
  let s (n : ℕ) := a / Real.sqrt n
  have hs : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨δ,K,_, hδ, _, _, h⟩ := exists_log_phiW_expansion W
  have hsmall : ∀ᶠ n in atTop, |s n| ≤ δ :=
    (show Tendsto (fun n => |s n|) atTop (𝓝 0) by simpa using hs.abs).eventually_le_const hδ
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (phiW W (s n)) + varW W / 2 * a^2)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun n : ℕ => K*a^4 / n) ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0, hsmall] with n hn hsn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hr := Real.sq_sqrt hn'.le
    have hsq : (n : ℝ) * (s n)^2 = a^2 := by dsimp [s]; rw [div_pow, hr]; field_simp
    have hpow : (n : ℝ) * (K * (s n)^4) = K*a^4/n := by
      dsimp [s]; rw [div_pow, show (Real.sqrt n)^4 = (n : ℝ)^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, hr]]
      field_simp
    rw [← hpow, Real.norm_eq_abs, show (n : ℝ) * Real.log (phiW W (s n)) + varW W / 2*a^2 =
      (n : ℝ) * (Real.log (phiW W (s n)) + varW W/2*(s n)^2) by rw [← hsq]; ring,
      abs_mul, abs_of_pos hn']
    exact mul_le_mul_of_nonneg_left (h _ hsn).2.2.1 hn'.le
  have ht' := ht.sub_const (varW W/2*a^2)
  simp only [add_sub_cancel_right, zero_sub] at ht'
  apply ((Real.continuous_exp.tendsto _).comp ht').congr'
  filter_upwards [hsmall] with n hn
  change Real.exp ((n : ℝ) * Real.log (phiW W (s n))) = _
  rw [← Real.log_pow, Real.exp_log (pow_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ)<1/2)
    (h _ hn).1) n)]

/-- For P > 0, rescale the integer charge by 2π times this factor to obtain the standard normal weak limit. -/
def principalScale (W : PlaquetteWeight) (P : ℕ) : ℝ :=
  1 / (sigmaW W * Real.sqrt P)

theorem principalLaw_standardNormal (W : PlaquetteWeight) :
    Tendsto (fun n => principalLaw W n (principalScale W n)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let a := -t / sigmaW W
  have hu (n : ℕ) : -(principalScale W n * t) = a / Real.sqrt n := by
    unfold principalScale a
    ring
  have hs : Tendsto (fun n : ℕ => a / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hr := ((principal_alias_error W hs).add (principal_phi_power W a)).div
    (principalTotal_tendsto W) one_ne_zero
  simp only [sub_add_cancel, zero_add, div_one] at hr
  have hv : varW W / 2 * a^2 = t^2/2 := by
    dsimp [a]; rw [← sigmaW_sq W]; field_simp [(sigmaW_pos W).ne']
  rw [hv] at hr
  have hc := (Complex.continuous_ofReal.tendsto _).comp hr
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 1) t))
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one,
    one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_exp]
  apply hc.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [principalLaw_charFun W n hn, hu]
  rfl

/-- For P > 0, the window half-width N in units of σ(W)√P/(2π). -/
def principalRadius (W : PlaquetteWeight) (P N : ℕ) : ℝ :=
  N * (2 * Real.pi * principalScale W P)

/-- For a fixed admissible plaquette weight and any sequence of integer cutoffs, the Gaussian
approximation to the normalized principal-branch window probability has vanishing error as P grows. -/
theorem principalWindow_arbitrary (W : PlaquetteWeight) (N : ℕ → ℕ) :
    Tendsto (fun P => principalWindow W P (N P) - gaussianFraction (principalRadius W P (N P)))
      atTop (𝓝 0) := by
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  let _ : NullSingletonClass (ν : Measure ℝ) := nullSingletonClass_gaussianReal one_ne_zero
  have h := movingInterval_error (ν := ν) (principalLaw_standardNormal W) (fun P => principalRadius W P (N P))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with P hP
  congr 1
  have hs : 0 < principalScale W P := by
    unfold principalScale
    exact one_div_pos.mpr (mul_pos (sigmaW_pos W) (Real.sqrt_pos.mpr (by exact_mod_cast hP)))
  rw [measureReal_def, ← arctanWindow_eq, principalRadius, principalLaw_window W P (N P) hs,
    ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun q _ => principalMass_nonneg W P q

theorem principalWindow_finite (W : PlaquetteWeight) (N : ℕ → ℕ) {b : ℝ}
    (hr : Tendsto (fun P => principalRadius W P (N P)) atTop (𝓝 b)) :
    Tendsto (fun P => principalWindow W P (N P)) atTop (𝓝 (gaussianFraction b)) := by
  simpa only [sub_add_cancel, zero_add] using
    (principalWindow_arbitrary W N).add (gaussianFraction_tendsto hr)

theorem principalWindow_fast (W : PlaquetteWeight) (N : ℕ → ℕ)
    (hr : Tendsto (fun P => principalRadius W P (N P)) atTop atTop) :
    Tendsto (fun P => principalWindow W P (N P)) atTop (𝓝 1) := by
  simpa only [sub_add_cancel, zero_add] using
    (principalWindow_arbitrary W N).add (gaussianFraction_tendsto_one hr)

theorem principalWindow_fixed (W : PlaquetteWeight) (N : ℕ) :
    Tendsto (fun P => principalWindow W P N) atTop (𝓝 0) := by
  have hs := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sigmaW_pos W)
  have hr : Tendsto (fun P : ℕ => principalRadius W P N) atTop (𝓝 0) := by
    simpa [principalRadius, principalScale] using
      (((tendsto_const_nhds.div_atTop hs : Tendsto (fun P : ℕ => 1 / (sigmaW W * Real.sqrt P)) atTop (𝓝 0)).const_mul
        (2 * Real.pi)).const_mul (N : ℝ))
  simpa only [gaussianFraction_zero] using principalWindow_finite W (fun _ => N) hr

end LeanHEP.Topics.StrongCP.Extensions.T001_188

/-! ## Phased principal-branch partition function -/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

open Filter MeasureTheory Set
open scoped Topology BigOperators
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_184
open LeanHEP.Topics.StrongCP.Extensions.T001_190

/-- The factor from the open plaquette partition function cancels in the probability. -/
theorem principalMass_eq_sector_ratio (W : PlaquetteWeight) (P : ℕ) (q : ℤ) :
    principalMass W P q = sectorIntegral W P q / ∑' j, sectorIntegral W P j := by
  let S := Finset.Icc (-(P : ℤ)) (P : ℤ)
  have hoff (j : ℤ) (hj : j ∉ S) : sectorIntegral W P j = 0 :=
    (div_eq_zero_iff.mp (principal_off_box W P hj)).resolve_right (pow_ne_zero _ (Z0_pos W).ne')
  rw [tsum_eq_sum (s := S) hoff]
  unfold principalMass principalTotal probSector
  rw [← Finset.sum_div]
  dsimp [S]
  field_simp [(Z0_pos W).ne']

/-- The coefficient of the fixed-sector probability at order 1/√P. -/
theorem principalMass_leading (W : PlaquetteWeight) (q : ℤ) :
    Tendsto (fun n : ℕ => Real.sqrt n * principalMass W n q) atTop
      (𝓝 (Real.sqrt (2*Real.pi) / sigmaW W)) := by
  have H := ((tendsto_scaledRho W q).const_mul (Real.sqrt (2*Real.pi) / sigmaW W)).div
    (principalTotal_tendsto W) one_ne_zero
  simp only [mul_one, div_one] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change _ * scaledRho W n q / _ = _
  rw [scaledRho, rho_int_eq_sectorIntegral W hn]
  unfold principalMass probSector
  field_simp [(sigmaW_pos W).ne', show Real.sqrt (2*Real.pi) ≠ 0 by positivity]

theorem principalWindow_fixed_leading (W : PlaquetteWeight) (N : ℕ) :
    Tendsto (fun n : ℕ => Real.sqrt n * principalWindow W n N) atTop
      (𝓝 ((2*N+1 : ℝ) * (Real.sqrt (2*Real.pi) / sigmaW W))) := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hcard : S.card = 2*N+1 := by dsimp [S]; rw [Int.card_Icc]; omega
  have H := tendsto_finsetSum S (fun q _ => principalMass_leading W q)
  simpa only [principalWindow, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard,
    Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, S] using H

/-- The phased partition sum divided by its strictly positive zero-angle value.
The twist u is the vacuum angle in units of 2π. -/
def principalAngleTotal (W : PlaquetteWeight) (P : ℕ) (u : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(P : ℤ)) P, chargePhase u q * (principalMass W P q : ℂ)

theorem principalAngleTotal_eq_alias (W : PlaquetteWeight) {P : ℕ} (hP : 2 ≤ P) (u : ℝ) :
    principalAngleTotal W P u = ((aliases W P (-u) / principalTotal W P : ℝ) : ℂ) := by
  have he (q : ℤ) : chargePhase u q = osc u q := by
    unfold chargePhase osc
    push_cast
    congr 1
    ring
  simp only [principalAngleTotal, he, principalMass, Complex.ofReal_div, ← mul_div_assoc,
    ← Finset.sum_div]
  rw [← neg_neg u, sector_char_sum W hP, neg_neg]

theorem principalAngleTotal_integer (W : PlaquetteWeight) (P : ℕ) (k : ℤ) :
    principalAngleTotal W P k = 1 := by
  have he (q : ℤ) : chargePhase k q = 1 := by
    unfold chargePhase
    rw [← Complex.exp_int_mul_two_pi_mul_I (k*q)]
    congr 1
    push_cast
    ring
  unfold principalAngleTotal
  simp only [he, one_mul, ← Complex.ofReal_sum]
  have h := (principalMass_sum W P).tsum_eq
  rw [tsum_eq_sum (s := Finset.Icc (-(P : ℤ)) P)
    (fun q hq => by simp [principalMass, principal_off_box W P hq])] at h
  simp [h]

lemma principal_alias_gap_twist (W : PlaquetteWeight) (u : ℝ)
    (hu : ∀ k : ℤ, u ≠ (k : ℝ)) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 ≤ η ∧ η < 1 ∧ ∀ P ≥ 2, |aliases W P (-u)| ≤ C * η^(P-2) := by
  let δ := |u - (round u : ℤ)|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (hu _))
  obtain ⟨η,hη,hη1,haway⟩ := exists_phiW_outer_bound W hδ
  let c (j : ℤ) := phiW W ((j : ℝ) + -u)
  have hs : Summable (fun j => (c j)^2) := by
    simpa [c, phiW, div_pow, sub_eq_add_neg] using (hasSum_modeCoeff_sq_shift W u).summable.div_const ((Z0 W)^2)
  refine ⟨∑' j, (c j)^2, η, tsum_nonneg fun j => sq_nonneg _, hη, hη1, ?_⟩
  intro P hP
  have hg (j : ℤ) : |c j| ≤ η := haway _ (by rw [← sub_eq_add_neg, abs_sub_comm (j : ℝ) u]; exact round_le u j)
  have hbound (j : ℤ) : ‖(c j)^P‖ ≤ (c j)^2 * η^(P-2) := by
    rw [Real.norm_eq_abs, abs_pow, show |c j|^P = |c j|^2 * |c j|^(P-2) by rw [← pow_add]; congr 1; omega, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hg j) _) (sq_nonneg _)
  have hdom := hs.mul_right (η^(P-2))
  have hnorm := Summable.of_nonneg_of_le (fun j => norm_nonneg _) hbound hdom
  calc
    |aliases W P (-u)| ≤ ∑' j, ‖(c j)^P‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j, (c j)^2 * η^(P-2) := hnorm.tsum_le_tsum hbound hdom
    _ = _ := tsum_mul_right

/-- At every nonintegral twist the phased total in zero-angle units decays exponentially. -/
theorem principalAngleTotal_exponential (W : PlaquetteWeight) (u : ℝ)
    (hu : ∀ k : ℤ, u ≠ (k : ℝ)) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 ≤ η ∧ η < 1 ∧
      ∀ᶠ P in atTop, ‖principalAngleTotal W P u‖ ≤ C * η^(P-2) := by
  obtain ⟨C,η,hC,hη,hη1,hbound⟩ := principal_alias_gap_twist W u hu
  refine ⟨2*C,η,by positivity,hη,hη1,?_⟩
  filter_upwards [eventually_ge_atTop 2, (principalTotal_tendsto W).eventually_const_lt
    (by norm_num : (1/2:ℝ) < 1)] with P hP hd
  rw [principalAngleTotal_eq_alias W hP, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos (principalTotal_pos W P), div_le_iff₀ (principalTotal_pos W P)]
  calc
    |aliases W P (-u)| ≤ C * η^(P-2) := hbound P hP
    _ ≤ (2*C)*η^(P-2)*principalTotal W P := by
      nlinarith only [mul_nonneg (mul_nonneg hC (pow_nonneg hη (P-2))) (sub_nonneg.mpr hd.le)]

lemma principal_scaled_angle_zero (W : PlaquetteWeight) (u : ℝ)
    (hu : ∀ k : ℤ, u ≠ (k : ℝ)) :
    Tendsto (fun P : ℕ => Real.sqrt P * ‖principalAngleTotal W P u‖) atTop (𝓝 0) := by
  obtain ⟨C,η,hC,hη,hη1,hb⟩ := principalAngleTotal_exponential W u hu
  obtain ⟨D,_,hD⟩ := exists_sqrt_mul_pow_le_div_sq hη hη1
  apply squeeze_zero' (Eventually.of_forall fun P => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (g := fun n : ℕ => C*D / (n:ℝ)^2) ?_ (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop 2, hb] with P hP H
  calc
    _ ≤ Real.sqrt P * (C * η^(P-2)) := mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)
    _ = C * (Real.sqrt P * η^(P-2)) := by ring
    _ ≤ C * (D / (P:ℝ)^2) := mul_le_mul_of_nonneg_left (hD P hP) hC
    _ = _ := by ring

/-- On every diverging subsequence where the phased partition sum is nonzero, the
modulus of each fixed partition-normalized sector tends to infinity at a nonintegral twist. -/
theorem principalAngle_sector_diverges (W : PlaquetteWeight) (u : ℝ)
    (hu : ∀ k : ℤ, u ≠ (k : ℝ)) (q : ℤ) {P : ℕ → ℕ} (hP : Tendsto P atTop atTop)
    (hd : ∀ᶠ n in atTop, principalAngleTotal W (P n) u ≠ 0) :
    Tendsto (fun n => ‖chargePhase u q * (principalMass W (P n) q : ℂ) /
        principalAngleTotal W (P n) u‖) atTop atTop := by
  have hpos : ∀ᶠ n in atTop, 0 < Real.sqrt (P n) * ‖principalAngleTotal W (P n) u‖ := by
    filter_upwards [hP.eventually_gt_atTop 0, hd] with n hn hden
    exact mul_pos (Real.sqrt_pos.mpr (by exact_mod_cast hn)) (norm_pos_iff.mpr hden)
  have hi := (tendsto_nhdsWithin_iff.mpr ⟨(principal_scaled_angle_zero W u hu).comp hP,hpos⟩).inv_tendsto_nhdsGT_zero
  have hlead := (principalMass_leading W q).comp hP
  apply (hlead.pos_mul_atTop (div_pos (by positivity) (sigmaW_pos W)) hi).congr'
  filter_upwards [hP.eventually_gt_atTop 0] with n hn
  rw [norm_div, norm_mul, norm_chargePhase, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (principalMass_nonneg W _ _)]
  change (Real.sqrt (P n) * principalMass W (P n) q) * (Real.sqrt (P n) * _)⁻¹ = _
  have hs : Real.sqrt (P n) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  simp [mul_inv_rev, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm, hs]

/-- For even positive lattice volumes the phased partition sum is nonzero at every angle. -/
theorem principalAngleTotal_even_ne (W : PlaquetteWeight) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    principalAngleTotal W (2*m) u ≠ 0 := by
  let P := 2*m
  have hP : 2 ≤ P := by dsimp [P]; omega
  have he := (extFactor_even_zero_pos W hm (2*Real.pi*u)).2
  rw [extFactor_eq_dual_tsum W hP] at he
  have harg : 2*Real.pi*u / (2*Real.pi) = u := by field_simp
  simp only [harg, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at he
  have hsum : (∑' j : ℤ, (modeCoeff W ((j:ℝ)-u)) ^ P) ≠ 0 := by
    intro hz
    apply he
    simpa only [Complex.ofReal_tsum, Complex.ofReal_pow, Complex.ofReal_zero] using
      congrArg Complex.ofReal hz
  have hA : aliases W P (-u) ≠ 0 := by
    simpa only [aliases, phiW, div_pow, ← sub_eq_add_neg, tsum_div_const] using
      div_ne_zero hsum (pow_ne_zero P (Z0_pos W).ne')
  rw [principalAngleTotal_eq_alias W hP, Complex.ofReal_ne_zero]
  exact div_ne_zero hA (principalTotal_pos W P).ne'

end LeanHEP.Topics.StrongCP.Extensions.T001_188

/-! ## Shifted Villain weights -/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

open Filter Topology MeasureTheory
open LeanHEP.Topics.StrongCP.Extensions.T001_164
noncomputable section

/-- Twice the oriented integral of exp(−c u²) from zero to r. -/
def villainGaussIntegral (c r : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..r, Real.exp (-c * u ^ 2)

def meshWeight (c s : ℝ) (q : ℤ) := Real.exp (-c * ((q : ℝ) / s) ^ 2)

def meshSum (c s : ℝ) (N : ℕ) :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), meshWeight c s q

lemma meshSum_half (c s : ℝ) (N : ℕ) :
    meshSum c s N = 1 + 2 * ∑ k ∈ Finset.range N, meshWeight c s (↑(k+1 : ℕ)) := by
  induction N with
  | zero => simp [meshSum, meshWeight]
  | succ N ih =>
    have hset : Finset.Icc (-(↑(N+1 : ℕ) : ℤ)) (↑(N+1 : ℕ) : ℤ) =
        insert (-(↑(N+1 : ℕ) : ℤ)) (insert (↑(N+1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hleft : -(↑(N+1 : ℕ) : ℤ) ∉ insert (↑(N+1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hright : (↑(N+1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) N := by
      simp only [Finset.mem_Icc]
      omega
    have heven (k : ℤ) : meshWeight c s (-k) = meshWeight c s k := by simp [meshWeight, neg_div]
    unfold meshSum at ih ⊢
    rw [hset, Finset.sum_insert hleft, Finset.sum_insert hright, ih, heven, Finset.sum_range_succ]
    ring

/-- For c > 0 and s > 0, the quadrature error on any symmetric integer window is at most 1/s. -/
lemma meshSum_error {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (N : ℕ) :
    |meshSum c s N / s - villainGaussIntegral c (N / s)| ≤ 1 / s := by
  let f (x : ℝ) := Real.exp (-c * (x / s) ^ 2)
  have hanti : AntitoneOn f (Set.Icc (0 : ℝ) (0 + (N : ℝ))) := by
    intro x hx y _ hxy
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (by linarith : -c ≤ 0)
    exact pow_le_pow_left₀ (div_nonneg hx.1 hs.le) (div_le_div_of_nonneg_right hxy hs.le) _
  have hL := hanti.integral_le_sum
  have hU := hanti.sum_le_integral
  simp only [zero_add] at hL hU
  have hshift := Finset.sum_range_succ' (fun k : ℕ => f k) N
  rw [Finset.sum_range_succ] at hshift
  have hf0 : f 0 = 1 := by simp [f]
  have hN0 : 0 ≤ f N := (Real.exp_pos _).le
  simp only [Nat.cast_zero, hf0] at hshift
  have hscale : (∫ x in (0 : ℝ)..(N : ℝ), f x) =
      s * ∫ x in (0 : ℝ)..(N / s), Real.exp (-c * x ^ 2) := by
    simpa only [zero_div, smul_eq_mul] using
      (intervalIntegral.integral_comp_div (fun x : ℝ => Real.exp (-c * x^2)) hs.ne'
        (a := 0) (b := (N : ℝ)))
  rw [hscale] at hL hU
  rw [meshSum_half]
  change |(1 + 2 * ∑ k ∈ Finset.range N, f (↑(k + 1 : ℕ))) / s -
    2 * (∫ x in (0 : ℝ)..(N / s), Real.exp (-c * x ^ 2))| ≤ 1 / s
  rw [abs_le]
  simp only [neg_mul] at hL hU ⊢
  constructor <;> field_simp [hs] <;> linarith

lemma meshWeight_summable {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Summable (meshWeight c s) := by
  convert summable_exp_neg_mul_int_sq (div_pos hc (sq_pos_of_pos hs)) using 1
  ext k
  unfold meshWeight
  congr 1
  ring

lemma meshSum_tendsto {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    Tendsto (meshSum c s) atTop (𝓝 (∑' q, meshWeight c s q)) := by
  apply (meshWeight_summable hc hs).hasSum.comp
  change Tendsto (fun n : ℕ => Finset.Icc (-(n : ℤ)) n) atTop atTop
  rw [Filter.tendsto_atTop_atTop]
  intro t
  refine ⟨t.sup Int.natAbs, fun n hn q hq => Finset.mem_Icc.mpr ?_⟩
  have := Finset.le_sup (f := Int.natAbs) hq
  omega

lemma villainGaussIntegral_infty {c : ℝ} (hc : 0 < c) :
    Tendsto (villainGaussIntegral c) atTop (𝓝 (Real.sqrt (Real.pi / c))) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 (integrable_exp_neg_mul_sq hc).integrableOn
    (tendsto_id (α := ℝ) (x := atTop))).const_mul 2
  rw [integral_gaussian_Ioi] at h
  rw [show 2 * (Real.sqrt (Real.pi / c) / 2) = Real.sqrt (Real.pi / c) by ring] at h
  exact h

lemma meshTotal_error {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    |(∑' q, meshWeight c s q) / s - Real.sqrt (Real.pi / c)| ≤ 1 / s := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / s) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hs
  have h := (((meshSum_tendsto hc hs).div_const s).sub
    ((villainGaussIntegral_infty hc).comp hx)).abs
  exact le_of_tendsto' h (meshSum_error hc hs)

lemma mesh_mass_limit {c L : ℝ} (hc : 0 < c) (N : ℕ → ℕ)
    (hL : Tendsto (fun P : ℕ => villainGaussIntegral c (N P / Real.sqrt P)) atTop (𝓝 L)) :
    Tendsto (fun P : ℕ => meshSum c (Real.sqrt P) (N P) /
      ∑' q, meshWeight c (Real.sqrt P) q) atTop (𝓝 (L / Real.sqrt (Real.pi / c))) := by
  let s (P : ℕ) := Real.sqrt P
  have hs : ∀ᶠ P : ℕ in atTop, 0 < s P := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    exact Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < P))
  have hi : Tendsto (fun P : ℕ => 1 / s P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun P => meshSum c (s P) (N P) / s P -
      villainGaussIntegral c (N P / s P)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hi
    filter_upwards [hs] with P hP
    exact meshSum_error hc hP (N P)
  have hnum : Tendsto (fun P => meshSum c (s P) (N P) / s P) atTop (𝓝 L) := by
    simpa only [s, zero_add, sub_add_cancel] using he.add hL
  have hden : Tendsto (fun P => (∑' q, meshWeight c (s P) q) / s P)
      atTop (𝓝 (Real.sqrt (Real.pi / c))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ hi
    filter_upwards [hs] with P hP
    exact meshTotal_error hc hP
  refine (hnum.div hden (Real.sqrt_pos.mpr (div_pos Real.pi_pos hc)).ne').congr' ?_
  filter_upwards [hs] with P hP
  exact div_div_div_cancel_right₀ hP.ne' _ _

/-- For β > 0 and P ≥ 1, the fraction of the positive Villain mass in the symmetric charge window. -/
def villainWindowMass (P N : ℕ) (β : ℝ) : ℝ :=
  (∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), gVillainPer P β q) / ∑' q, gVillainPer P β q

lemma villainWindow_eq_mesh {P : ℕ} (hP : 0 < P) (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    villainWindowMass P N β = meshSum (2 * Real.pi ^ 2 * β) (Real.sqrt P) N /
      ∑' q, meshWeight (2 * Real.pi ^ 2 * β) (Real.sqrt P) q := by
  let A := (2 * Real.pi * β) ^ (-(((P : ℝ) - 1) / 2)) / Real.sqrt (P : ℝ)
  have ha : 0 < A := div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.sqrt_pos.mpr (by exact_mod_cast hP))
  have heq (q : ℤ) : gVillainPer P β q = A * meshWeight (2 * Real.pi ^ 2 * β) (Real.sqrt P) q := by
    unfold gVillainPer meshWeight A
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg P)]
    congr 2
    ring
  simp_rw [villainWindowMass, heq, ← Finset.mul_sum, tsum_mul_left]
  exact mul_div_mul_left _ _ ha.ne'

lemma villainWindow_limit {β L : ℝ} (hβ : 0 < β) (N : ℕ → ℕ)
    (hL : Tendsto (fun P : ℕ => villainGaussIntegral (2 * Real.pi ^ 2 * β)
      (N P / Real.sqrt P)) atTop (𝓝 L)) :
    Tendsto (fun P : ℕ => villainWindowMass P (N P) β) atTop
      (𝓝 (L / Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * β)))) := by
  refine (mesh_mass_limit (by positivity : 0 < 2 * Real.pi ^ 2 * β) N hL).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P hP
  exact (villainWindow_eq_mesh (by omega) _ hβ).symm

/-- For fixed β > 0 and P tending to infinity, a finite limiting N/√P gives the normalized
Gaussian mass with that half-width, including the zero-width limit. -/
theorem villain_window_finite {β r : ℝ} (hβ : 0 < β) (N : ℕ → ℕ)
    (hN : Tendsto (fun P : ℕ => (N P : ℝ) / Real.sqrt P) atTop (𝓝 r)) :
    Tendsto (fun P : ℕ => villainWindowMass P (N P) β) atTop
      (𝓝 (villainGaussIntegral (2 * Real.pi ^ 2 * β) r /
        Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * β)))) := by
  apply villainWindow_limit hβ
  have hg : Continuous (fun x : ℝ => Real.exp (-(2 * Real.pi ^ 2 * β) * x ^ 2)) := by fun_prop
  exact ((intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0).const_mul 2
    |>.tendsto r).comp hN

/-- At fixed β > 0, a fixed cutoff captures vanishing mass as P tends to infinity. -/
theorem villain_window_fixed {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    Tendsto (fun P : ℕ => villainWindowMass P N β) atTop (𝓝 0) := by
  have h := villain_window_finite hβ (fun _ => N) (r := 0)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  simpa [villainGaussIntegral] using h

/-- For fixed β > 0, a window with N/√P tending to infinity captures all mass as P grows. -/
theorem villain_window_fast {β : ℝ} (hβ : 0 < β) (N : ℕ → ℕ)
    (hN : Tendsto (fun P : ℕ => (N P : ℝ) / Real.sqrt P) atTop atTop) :
    Tendsto (fun P : ℕ => villainWindowMass P (N P) β) atTop (𝓝 1) := by
  have hc : 0 < 2 * Real.pi ^ 2 * β := by positivity
  simpa only [div_self (Real.sqrt_pos.mpr (div_pos Real.pi_pos hc)).ne'] using
    villainWindow_limit hβ N ((villainGaussIntegral_infty hc).comp hN)

/-- At fixed β > 0, charge and angle, the coefficient divided by the positive zero sector
converges to its unit phase as P grows. -/
theorem villain_sector_zero_normalization {β : ℝ} (hβ : 0 < β) (θ : ℝ) (q : ℤ) :
    Tendsto (fun P : ℕ => ZVillainSector P β θ q / (gVillainPer P β 0 : ℂ)) atTop
      (𝓝 (Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)))) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_gVillainPer_ratio_one hβ q)).mul_const (Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ)))
  simp only [Complex.ofReal_one, one_mul] at h
  refine h.congr fun P => ?_
  unfold ZVillainSector
  simp only [Function.comp_apply, Complex.ofReal_div]
  ring

/-- For P ≥ 1 and β > 0 the zero-sector-normalized series is absolutely summable for every
real angle. Its sequence of fixed-charge limits is nonsummable at every angle. -/
theorem villain_summability {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    Summable (fun q => ‖ZVillainSector P β θ q / (gVillainPer P β 0 : ℂ)‖) ∧
    ¬Summable (fun q : ℤ => Complex.exp (Complex.I * (θ : ℂ) * (q : ℂ))) := by
  refine ⟨((summable_ZVillainSector hP hβ θ).div_const _).norm, ?_⟩
  intro h
  have h1 : Summable (fun _ : ℤ => (1 : ℝ)) := h.norm.congr fun q => by
    rw [show Complex.I * (θ : ℂ) * (q : ℂ) = ((θ * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  exact one_ne_zero ((summable_const_iff _).mp h1)

/-- For c > 0 and r > 0, the normalized Gaussian mass of [-r,r] lies strictly between zero and one. -/
theorem villain_gaussian_fraction_bounds {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    0 < villainGaussIntegral c r / Real.sqrt (Real.pi / c) ∧
    villainGaussIntegral c r / Real.sqrt (Real.pi / c) < 1 := by
  let f (u : ℝ) := Real.exp (-c * u ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  have hd (x : ℝ) : HasDerivAt (villainGaussIntegral c) (2 * f x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_mul 2
  have hm : StrictMono (villainGaussIntegral c) := strictMono_of_deriv_pos fun x => by
    rw [(hd x).deriv]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  have hp := hm hr
  have hlt := (hm (lt_add_one r)).trans_le
    (hm.monotone.ge_of_tendsto (villainGaussIntegral_infty hc) (r+1))
  have hs := Real.sqrt_pos.mpr (div_pos Real.pi_pos hc)
  exact ⟨div_pos (by simpa only [villainGaussIntegral, intervalIntegral.integral_same, mul_zero] using hp) hs,
    (div_lt_one hs).mpr hlt⟩

/-- For fixed β > 0 and N/√P tending to zero, the window probability tends to zero as P grows. -/
theorem villain_window_slow {β : ℝ} (hβ : 0 < β) (N : ℕ → ℕ)
    (hN : Tendsto (fun P : ℕ => (N P : ℝ) / Real.sqrt P) atTop (𝓝 0)) :
    Tendsto (fun P : ℕ => villainWindowMass P (N P) β) atTop (𝓝 0) := by
  simpa [villainGaussIntegral] using villain_window_finite hβ N hN

lemma villain_total_pos {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) :
    0 < ∑' q, gVillainPer P β q :=
  lt_of_lt_of_le (gVillainPer_pos hP hβ 0)
    ((summable_gVillainPer hP hβ).le_tsum 0 fun q _ => (gVillainPer_pos hP hβ q).le)

/-- For β > 0 and P ≥ 1 the sector masses divided by the positive total sum to one. -/
theorem villain_probability_sum {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) :
    HasSum (fun q => gVillainPer P β q / ∑' k, gVillainPer P β k) 1 := by
  simpa only [div_self (villain_total_pos hP hβ).ne'] using
    (summable_gVillainPer hP hβ).hasSum.div_const (∑' k, gVillainPer P β k)

/-- For fixed β > 0, charge and angle, division by the positive zero-angle total gives
a vanishing coefficient as P grows. -/
theorem villain_sector_probability_limit {β : ℝ} (hβ : 0 < β) (θ : ℝ) (q : ℤ) :
    Tendsto (fun P : ℕ => ZVillainSector P β θ q / ((∑' k, gVillainPer P β k : ℝ) : ℂ))
      atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (villain_window_fixed hβ q.natAbs)
  filter_upwards [eventually_ge_atTop 1] with P hP
  rw [norm_div, ZVillainSector, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (gVillainPer_pos hP hβ q).le,
    show Complex.I * (θ : ℂ) * (q : ℂ) = ((θ * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (villain_total_pos hP hβ).le]
  apply div_le_div_of_nonneg_right _ (villain_total_pos hP hβ).le
  apply Finset.single_le_sum (f := gVillainPer P β) (fun k _ => (gVillainPer_pos hP hβ k).le)
  exact Finset.mem_Icc.mpr (by omega)

end

end LeanHEP.Topics.StrongCP.Extensions.T001_188

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164

noncomputable section

lemma scaled_sum_powers_zero {f : ℤ → ℝ} (hf : Summable f) (hn : ∀ k, 0 ≤ f k)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (hle : ∀ k, f k ≤ r) :
    Tendsto (fun P : ℕ => Real.sqrt P * ∑' k, f k ^ P) atTop (𝓝 0) := by
  have ht := (tendsto_self_mul_const_pow_of_lt_one hr.le hr1).mul_const ((∑' k, f k) / r)
  apply squeeze_zero' (.of_forall fun P => mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun k => pow_nonneg (hn k) P)) _
    (by simpa only [zero_mul] using ht)
  filter_upwards [eventually_ge_atTop 1] with P hP
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show P ≠ 0 by omega)
  have hk (k : ℤ) : f k ^ (n + 1) ≤ r ^ n * f k := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn _) (hle _) _) (hn _)
  have hs := Summable.of_nonneg_of_le (fun k => pow_nonneg (hn k) (n+1)) hk (hf.mul_left (r ^ n))
  have hsum := hs.tsum_le_tsum hk (hf.mul_left (r ^ n))
  rw [tsum_mul_left] at hsum
  have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hP
  have hroot : Real.sqrt (n+1 : ℕ) ≤ (n+1 : ℕ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith⟩
  calc Real.sqrt (n+1 : ℕ) * ∑' k, f k ^ (n+1) ≤ ((n+1 : ℕ) : ℝ) * (r^n * ∑' k, f k) :=
        mul_le_mul hroot hsum (tsum_nonneg fun k => pow_nonneg (hn k) _) (by positivity)
    _ = _ := by dsimp; rw [pow_succ]; field_simp [hr.ne']

def dualGaussian (β θ : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-(1 / (2 * β)) * ((k : ℝ) - θ / (2 * Real.pi)) ^ 2)

lemma scaled_dual_off_integer {β θ : ℝ} (hβ : 0 < β)
    (hθ : ∀ k : ℤ, θ / (2 * Real.pi) ≠ (k : ℝ)) :
    Tendsto (fun P : ℕ => Real.sqrt P * ∑' k, dualGaussian β θ k ^ P) atTop (𝓝 0) := by
  let a := θ / (2 * Real.pi)
  let r := dualGaussian β θ (round a)
  have hconst : 1 / Real.sqrt (2 * Real.pi * β) ≠ 0 := by positivity
  have hf : Summable (dualGaussian β θ) := by
    have H := (summable_villainMode_pow (P := 1) (by decide) hβ θ).div_const
      (1 / Real.sqrt (2 * Real.pi * β))
    refine H.congr fun k => ?_
    simp only [pow_one, villainMode, dualGaussian]
    exact mul_div_cancel_left₀ _ hconst
  apply scaled_sum_powers_zero hf (fun k => (Real.exp_pos _).le) (r := r) (Real.exp_pos _) _ _
  · apply Real.exp_lt_one_iff.mpr
    apply mul_neg_of_neg_of_pos (neg_lt_zero.mpr (one_div_pos.mpr (mul_pos two_pos hβ)))
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hθ (round a)).symm)
  · intro k
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (one_div_pos.mpr (mul_pos two_pos hβ)).le)
    have H := pow_le_pow_left₀ (abs_nonneg _) (round_le a k) 2
    simpa only [sq_abs, sub_sq_comm a] using H

lemma villain_total_div_g0 {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    ZVillainPer P β θ / gVillainPer P β 0 =
      (Real.sqrt P * ∑' k, dualGaussian β θ k ^ P) / Real.sqrt (2 * Real.pi * β) := by
  have hA : 0 < 2 * Real.pi * β := by positivity
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hbase : gVillainPer P β 0 * (Real.sqrt P / Real.sqrt (2 * Real.pi * β)) =
      (1 / Real.sqrt (2 * Real.pi * β)) ^ P := by
    simp only [gVillainPer, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, mul_one]
    rw [div_mul_div_cancel₀ (Real.sqrt_pos.mpr hPpos).ne', div_eq_mul_inv, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hA.le, ← Real.rpow_add hA]
    simp only [one_div]
    rw [inv_pow, ← Real.rpow_natCast _ P, ← Real.rpow_mul hA.le, ← Real.rpow_neg hA.le]
    congr 1; ring
  have hsum : ZVillainPer P β θ = (1 / Real.sqrt (2 * Real.pi * β)) ^ P *
      ∑' k, dualGaussian β θ k ^ P := by simp [ZVillainPer, villainMode, dualGaussian, mul_pow, tsum_mul_left]
  rw [hsum, ← hbase]
  field_simp [(gVillainPer_pos hP hβ 0).ne']

/-- For fixed β > 0 and θ/(2π) outside the integers, each fixed coefficient divided by the
partition function at the same angle grows without bound in norm as P tends to infinity. -/
theorem villain_phased_total_diverges {β θ : ℝ} (hβ : 0 < β)
    (hθ : ∀ k : ℤ, θ / (2 * Real.pi) ≠ (k : ℝ)) (q : ℤ) :
    Tendsto (fun P : ℕ => ‖ZVillainSector P β θ q / (ZVillainPer P β θ : ℂ)‖) atTop atTop := by
  have hZ : Tendsto (fun P : ℕ => ZVillainPer P β θ / gVillainPer P β 0) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := (scaled_dual_off_integer hβ hθ).div_const (Real.sqrt (2 * Real.pi * β))
      rw [zero_div] at h
      exact h.congr' ((eventually_ge_atTop 1).mono fun P hP => (villain_total_div_g0 hP hβ θ).symm)
    · filter_upwards [eventually_ge_atTop 1] with P hP
      exact div_pos (ZVillainPer_pos hP hβ θ) (gVillainPer_pos hP hβ 0)
  have H := (tendsto_gVillainPer_ratio_one hβ q).pos_mul_atTop one_pos hZ.inv_tendsto_nhdsGT_zero
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P hP
  rw [norm_div, ZVillainSector, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (gVillainPer_pos hP hβ q).le,
    show Complex.I * (θ : ℂ) * (q : ℂ) = ((θ * (q : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (ZVillainPer_pos hP hβ θ).le]
  change _ / gVillainPer P β 0 * (ZVillainPer P β θ / gVillainPer P β 0)⁻¹ = _
  field_simp [(gVillainPer_pos hP hβ 0).ne', (ZVillainPer_pos hP hβ θ).ne']

/-- For β > 0, P ≥ 1 and θ an integer multiple of 2π, the phased total equals the positive zero-angle total. -/
theorem villain_trivial_phased_total {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (k : ℤ) :
    ZVillainPer P β (2 * Real.pi * k) = ∑' q, gVillainPer P β q := by
  apply Complex.ofReal_injective
  rw [ZVillainPer_eq_tsum_gVillainPer hP hβ, Complex.ofReal_tsum]
  refine tsum_congr fun q => ?_
  unfold ZVillainSector
  rw [show Complex.I * ((2 * Real.pi * k : ℝ) : ℂ) * (q : ℂ) =
    ((k*q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

end

end LeanHEP.Topics.StrongCP.Extensions.T001_188

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164

theorem villain_trivial_phased_limit {β : ℝ} (hβ : 0 < β) (k q : ℤ) :
    Tendsto (fun P : ℕ => ZVillainSector P β (2 * Real.pi * k) q /
      (ZVillainPer P β (2 * Real.pi * k) : ℂ)) atTop (𝓝 0) := by
  apply (villain_sector_probability_limit hβ (2 * Real.pi * k) q).congr'
  filter_upwards [eventually_ge_atTop 1] with P hP
  rw [villain_trivial_phased_total hP hβ k]

/-- For fixed β > 0 the Gaussian approximation has vanishing error as P grows for every cutoff sequence. -/
theorem villain_window_arbitrary {β : ℝ} (hβ : 0 < β) (N : ℕ → ℕ) :
    Tendsto (fun P : ℕ => villainWindowMass P (N P) β -
      villainGaussIntegral (2 * Real.pi ^ 2 * β) (N P / Real.sqrt P) /
        Real.sqrt (Real.pi / (2 * Real.pi ^ 2 * β))) atTop (𝓝 0) := by
  let c := 2 * Real.pi ^ 2 * β
  let B := Real.sqrt (Real.pi / c)
  have hc : 0 < c := by dsimp [c]; positivity
  have hB : 0 < B := Real.sqrt_pos.mpr (div_pos Real.pi_pos hc)
  have hi : Tendsto (fun P : ℕ => 1 / Real.sqrt P) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero_norm' _ (by simpa only [zero_add, zero_div] using (hi.add hi).div_const B)
  filter_upwards [eventually_ge_atTop 1] with P hP
  let s := Real.sqrt (P : ℝ)
  let S := meshSum c s (N P)
  let D := ∑' q, meshWeight c s q
  let J := villainGaussIntegral c (N P / s)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < P))
  have hsum := meshWeight_summable hc hs
  have hw (q : ℤ) : 0 < meshWeight c s q := Real.exp_pos _
  have hD : 0 < D := (hw 0).trans_le (hsum.le_tsum 0 fun k _ => (hw k).le)
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => (hw k).le
  have hSD : S ≤ D := hsum.sum_le_tsum _ fun k _ => (hw k).le
  have hratio : |S / D| ≤ 1 := by rw [abs_of_nonneg (div_nonneg hS hD.le)]; exact (div_le_one hD).mpr hSD
  have hd : |B - D / s| ≤ 1 / s := by rw [abs_sub_comm]; exact meshTotal_error hc hs
  have hj : |S / s - J| ≤ 1 / s := meshSum_error hc hs (N P)
  rw [villainWindow_eq_mesh (by omega) _ hβ, Real.norm_eq_abs]
  change |S / D - J / B| ≤ (1 / s + 1 / s) / B
  have halg : S / D - J / B = (S / D * (B - D / s) + (S / s - J)) / B := by
    field_simp [hD.ne', hB.ne', hs.ne']
    ring
  rw [halg, abs_div, abs_of_pos hB]
  apply div_le_div_of_nonneg_right _ hB.le
  calc |S / D * (B - D / s) + (S / s - J)| ≤ |S / D| * |B - D / s| + |S / s - J| := by
         simpa only [abs_mul] using abs_add_le (S / D * (B - D / s)) (S / s - J)
    _ ≤ 1 * (1 / s) + 1 / s := add_le_add (mul_le_mul hratio hd (abs_nonneg _) zero_le_one) hj
    _ = _ := by rw [one_mul]

end LeanHEP.Topics.StrongCP.Extensions.T001_188

/-! ## Compact rotor modes and lifted images -/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

noncomputable section

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_166

/-- For the free circle rotor with normalized Haar measure and diffusion constant
`d > 0`, write `a = d t / π`. Its Fourier eigenvalue at time `t` is this Gaussian. -/
def heatMode (a : ℝ) (n : ℤ) : ℝ := Real.exp (-Real.pi * a * (n : ℝ)^2)

/-- The compact Fourier mode evaluated between an endpoint and its winding-`q` image. -/
def compactImageMode (a x : ℝ) (q n : ℤ) : ℂ :=
  (heatMode a n : ℂ) * Complex.exp
    (((n : ℂ) * ((x + (q : ℝ) * (2 * Real.pi) - x : ℝ) : ℂ)) * Complex.I)

/-- Every image of the same endpoint has the same value in a compact Fourier mode. -/
theorem compactImageMode_eq (a x : ℝ) (q n : ℤ) :
    compactImageMode a x q n = (heatMode a n : ℂ) := by
  unfold compactImageMode
  rw [show x + (q : ℝ) * (2 * Real.pi) - x = (q : ℝ) * (2 * Real.pi) by ring]
  push_cast
  rw [show (n : ℂ) * ((q : ℂ) * (2 * (Real.pi : ℂ))) * Complex.I =
    (((n * q : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem summable_heatMode {a : ℝ} (ha : 0 < a) : Summable (heatMode a) := by
  unfold heatMode
  simpa only [neg_mul] using
    summable_exp_neg_mul_int_sq (mul_pos Real.pi_pos ha)

/-- For each fixed endpoint and every positive lower bound on time, the compact spectral
partial sums converge uniformly over *all* its winding images and all later times. -/
theorem compactImage_spectral_uniform {a₀ : ℝ} (h₀ : 0 < a₀) (x : ℝ) :
    TendstoUniformlyOn
      (fun S : Finset ℤ => fun p : ℝ × ℤ => ∑ n ∈ S, compactImageMode p.1 x p.2 n)
      (fun p => ∑' n, compactImageMode p.1 x p.2 n) atTop {p | a₀ ≤ p.1} := by
  apply tendstoUniformlyOn_tsum (summable_heatMode h₀)
  intro n p hp
  rw [compactImageMode_eq, Complex.norm_real, Real.norm_eq_abs, heatMode, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _)

/-- Duplicating the compact diagonal kernel over winding images produces a divergent outer
series at every positive time. Its zero mode supplies a strictly positive lower bound. -/
theorem compactImage_outer_not_summable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ¬ Summable (fun q : ℤ => ∑' n : ℤ, compactImageMode a x q n) := by
  simp only [compactImageMode_eq, ← Complex.ofReal_tsum, summable_const_iff,
    Complex.ofReal_eq_zero]
  have hpos : 0 < ∑' n, heatMode a n := (Real.exp_pos _).trans_le
    ((summable_heatMode ha).le_tsum 0 fun n _ => (Real.exp_pos _).le)
  exact hpos.ne'

/-- The heat kernel on the real-line cover at displacement `2πq`, multiplied by `2π`
for normalized Haar measure on the circle. Here `a = d t / π > 0`. -/
def liftedHeatImage (a : ℝ) (q : ℤ) : ℝ :=
  (1 / Real.sqrt a) * Real.exp (-Real.pi / a * (q : ℝ)^2)

/-- The lifted image series converges absolutely for every positive time. -/
theorem summable_liftedHeatImage {a : ℝ} (ha : 0 < a) :
    Summable (liftedHeatImage a) := by
  unfold liftedHeatImage
  simpa only [neg_div] using
    (summable_exp_neg_mul_int_sq (div_pos Real.pi_pos ha)).mul_left (1 / Real.sqrt a)

/-- For times in `[l,u]` with `0 < l ≤ u`, the lifted winding series converges uniformly. -/
theorem liftedHeatImage_uniform_on_compact {l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) :
    TendstoUniformlyOn
      (fun S : Finset ℤ => fun a => ∑ q ∈ S, liftedHeatImage a q)
      (fun a => ∑' q, liftedHeatImage a q) atTop (Set.Icc l u) := by
  have hu := hl.trans_le hlu
  have hsum := (summable_exp_neg_mul_int_sq (div_pos Real.pi_pos hu)).mul_left
    (1 / Real.sqrt l)
  apply tendstoUniformlyOn_tsum hsum
  intro q a ha
  have ha' := hl.trans_le ha.1
  unfold liftedHeatImage
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hl)
    (Real.sqrt_le_sqrt ha.1)) _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [neg_div]
  exact neg_le_neg ((div_le_div_iff₀ hu ha').mpr (mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le))

/-- At matched endpoints, the sum of the lifted images is exactly the compact spectral
sum for each positive time. Both sums have nonnegative terms. -/
theorem liftedHeatImage_sum_eq_spectral {a : ℝ} (ha : 0 < a) :
    (∑' q, liftedHeatImage a q) = ∑' n, heatMode a n := by
  simpa only [liftedHeatImage, heatMode, tsum_mul_left, Real.sqrt_eq_rpow] using
    (Real.tsum_exp_neg_mul_int_sq ha).symm

/-- The full fixed-endpoint spectral sum approaches its single zero mode. -/
theorem tendsto_heatMode_sum :
    Tendsto (fun a : ℝ => ∑' n, heatMode a n) atTop (𝓝 1) := by
  classical
  have h : Tendsto (fun a : ℝ => ∑' n, heatMode a n) atTop
      (𝓝 (∑' n : ℤ, if n = 0 then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (f := heatMode)
      (g := fun n : ℤ => if n = 0 then (1 : ℝ) else 0)
      (summable_heatMode (show (0 : ℝ) < 1 by norm_num)) ?_ ?_
    · intro n
      by_cases hn : n = 0
      · subst n
        simp [heatMode]
      · have hpos : 0 < Real.pi * (n : ℝ)^2 :=
          mul_pos Real.pi_pos (sq_pos_of_ne_zero (by exact_mod_cast hn))
        simpa only [hn, ite_false, heatMode, Function.comp_def, id_eq,
          show ∀ a : ℝ, -Real.pi * a * (n : ℝ)^2 = -(a * (Real.pi * (n : ℝ)^2)) by intro a; ring] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hpos)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha n
      rw [Real.norm_eq_abs, heatMode, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonpos_left ha (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _)
  simpa using h

/-- The compact diagonal kernel tends to its ground-state value uniformly over all
images of a fixed endpoint. -/
theorem compactImage_ground_uniform (x : ℝ) :
    TendstoUniformly (fun a : ℝ => fun q : ℤ => ∑' n, compactImageMode a x q n)
      (fun _ => 1) atTop := by
  simp only [compactImageMode_eq, ← Complex.ofReal_tsum]
  have hc : Tendsto (fun a : ℝ => ((∑' n, heatMode a n : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp tendsto_heatMode_sum
  exact hc.tendstoUniformly_const

/-- All individual lifted images tend uniformly to zero as time grows. Their common
upper bound is the zero-image value `1 / √a`. -/
theorem liftedHeatImage_zero_uniform :
    TendstoUniformly (fun a : ℝ => fun q : ℤ => liftedHeatImage a q) (fun _ => 0) atTop := by
  have hp : Tendsto (fun a : ℝ => 1 / Real.sqrt a) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [(tendsto_order.mp hp).2 ε hε, eventually_gt_atTop (0 : ℝ)] with a he ha q
  rw [dist_zero_left, Real.norm_eq_abs, liftedHeatImage, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ he
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) ha.le) (sq_nonneg _))

/-- Each fixed winding image vanishes in the long-time limit. -/
theorem tendsto_liftedHeatImage_zero (q : ℤ) :
    Tendsto (fun a : ℝ => liftedHeatImage a q) atTop (𝓝 0) := by
  exact liftedHeatImage_zero_uniform.tendsto_at q

/-- The sum over all lifted images tends to the constant compact ground-state kernel. -/
theorem tendsto_liftedHeatImage_sum :
    Tendsto (fun a : ℝ => ∑' q, liftedHeatImage a q) atTop (𝓝 1) := by
  refine tendsto_heatMode_sum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (liftedHeatImage_sum_eq_spectral ha).symm

/-- The lifted image expansion fails to converge uniformly on every unbounded time
interval `[A,∞)`. Each finite image sum tends to zero, while the full sum tends to one. -/
theorem liftedHeatImage_not_uniform_on_time_tail (A : ℝ) :
    ¬ TendstoUniformlyOn
      (fun S : Finset ℤ => fun a => ∑ q ∈ S, liftedHeatImage a q)
      (fun a => ∑' q, liftedHeatImage a q) atTop (Set.Ici A) := by
  intro hu
  obtain ⟨S, hS⟩ := (Metric.tendstoUniformlyOn_iff.mp hu (1/2) (by norm_num)).exists
  have hfin : Tendsto (fun a : ℝ => ∑ q ∈ S, liftedHeatImage a q) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S (fun q _ => tendsto_liftedHeatImage_zero q)
  have hdist := tendsto_liftedHeatImage_sum.dist hfin
  have hle : dist (1 : ℝ) 0 ≤ 1/2 := le_of_tendsto hdist <| by
    filter_upwards [eventually_ge_atTop A] with a ha
    exact (hS a ha).le
  norm_num [Real.dist_eq] at hle

end
end LeanHEP.Topics.StrongCP.Extensions.T001_188

/-! ## Literature provenance -/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_188

def gasWindow_arbitrary_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_188.gasWindow_arbitrary"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1841
    lineEnd := 1854
    latexLabel := some "eq:Zbeta"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06", "Ai:2020ptm#ASSUMP-07"]
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def gasAngle_zero_sector_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_188.gasAngle_zero_sector_limit"
  kind := .claim
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1272
    lineEnd := 1307
    latexLabel := some "L:eff"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01", "Ai:2020ptm#ASSUMP-02", "Ai:2020ptm#ASSUMP-03", "Ai:2020ptm#ASSUMP-04"]
  validityLimits := ["Ai:2020ptm#LIMIT-01", "Ai:2020ptm#LIMIT-02"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def nonneg_interchange_iff_smallSectorTails_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_188.nonneg_interchange_iff_smallSectorTails"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 154
    lineEnd := 160
    latexLabel := some "partition:function:sectors"
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def principalWindow_arbitrary_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_188.principalWindow_arbitrary"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 173
    lineEnd := 182
    latexLabel := some "partition:function:wrong:limits"
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def compactImage_spectral_uniform_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-48"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_188.compactImage_spectral_uniform"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 327
    lineEnd := 330
  }
  assumptions := ["Ai:2024cnp#ASSUMP-35", "Ai:2024cnp#ASSUMP-38"]
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def liftedHeatImage_not_uniform_on_time_tail_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-76"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_188.liftedHeatImage_not_uniform_on_time_tail"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 331
    lineEnd := 331
  }
  assumptions := ["Ai:2024cnp#ASSUMP-38"]
  validityLimits := ["Ai:2024cnp#LIMIT-26"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_188
