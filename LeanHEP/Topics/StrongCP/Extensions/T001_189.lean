import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import LeanHEP.Common.Provenance

/-!
# Volume limits and sums over cells

Ai:2024cnp, arXiv:2404.16026v2, compares the orders of the volume limit and
the sector sum in `cpconservation.tex` L154–182 and discusses the connection
between the integration cycles at L246–271. Here the configurations are points
of a measure space, and the sectors form a countable measurable partition.

For a measurable nonnegative action and a measurable complex insertion,
absolute integrability at one volume supplies an integrable bound at every
larger volume. The limit receives weight only from the zero set of the action.
We compare the integral on the original space with that on labelled disjoint
copies of its cells. The real line is partitioned explicitly into unit cells.
For a > 0 the profile a|2u−1| on the unit interval has a strict midpoint
minimum. Its mass can be evaluated at any positive volume.

We also consider a prescribed exhaustion by intervals with alternating signs.
The signed areas telescope, even though neither the positive nor the negative
half-cell areas are summable. We compute all partial final-cell contributions
as interval integrals. When the number of pairs per cell tends to infinity,
exhausting the cells before taking the volume limit gives 1/2. Reversing the
order gives zero. With one pair per cell, the midpoint and endpoint exhaustions
already differ at fixed positive volume.
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_189

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

def density (S : X → ℝ) (z : X → ℂ) (V : ℝ) (x : X) : ℂ :=
  z x * (Real.exp (-V * S x) : ℂ)

def zeroDensity (S : X → ℝ) (z : X → ℂ) (x : X) : ℂ := if S x = 0 then z x else 0

theorem density_measurable {S : X → ℝ} {z : X → ℂ} (hS : Measurable S) (hz : Measurable z)
    (V : ℝ) : Measurable (density S z V) := by
  unfold density
  fun_prop

omit [MeasurableSpace X] in
theorem density_norm_le {S : X → ℝ} (z : X → ℂ) {V V₀ : ℝ} (hV : V₀ ≤ V)
    (x : X) (hS : 0 ≤ S x) : ‖density S z V x‖ ≤ ‖density S z V₀ x‖ := by
  simp only [density, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)

omit [MeasurableSpace X] in
theorem density_pointwise {S : X → ℝ} (z : X → ℂ) (x : X) (hS : 0 ≤ S x) :
    Tendsto (fun V => density S z V x) atTop (𝓝 (zeroDensity S z x)) := by
  by_cases h : S x = 0
  · simp [density, zeroDensity,h]
  · have hs : 0 < S x := lt_of_le_of_ne hS (Ne.symm h)
    have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
    have hc := ((Complex.continuous_ofReal.tendsto 0).comp he).const_mul (z x)
    simpa [density,zeroDensity,h,Function.comp_def,mul_comm (S x)] using hc

/-- An absolutely integrable weight at one volume dominates every later volume
when the real action is nonnegative almost everywhere. -/
theorem density_integral_limit {μ : Measure X} {S : X → ℝ} {z : X → ℂ} {V₀ : ℝ}
    (hS : Measurable S) (hz : Measurable z) (hn : ∀ᵐ x ∂μ, 0 ≤ S x)
    (hi : Integrable (density S z V₀) μ) :
    Tendsto (fun V => ∫ x, density S z V x ∂μ) atTop (𝓝 (∫ x, zeroDensity S z x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖density S z V₀ x‖)
  · exact .of_forall fun V => (density_measurable hS hz V).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop V₀] with V hV
    exact hn.mono fun x hx => density_norm_le z hV x hx
  · exact hi.norm
  · exact hn.mono fun x hx => density_pointwise z x hx

theorem density_integrable {μ : Measure X} {S : X → ℝ} {z : X → ℂ} {V V₀ : ℝ}
    (hS : Measurable S) (hz : Measurable z) (hn : ∀ᵐ x ∂μ, 0 ≤ S x)
    (hi : Integrable (density S z V₀) μ) (hV : V₀ ≤ V) : Integrable (density S z V) μ :=
  hi.mono (density_measurable hS hz V).aestronglyMeasurable (hn.mono fun x hx => density_norm_le z hV x hx)

theorem zeroDensity_integrable {μ : Measure X} {S : X → ℝ} {z : X → ℂ} {V₀ : ℝ}
    (hS : Measurable S) (hi : Integrable (density S z V₀) μ) :
    Integrable (zeroDensity S z) μ := by
  have he : zeroDensity S z = {x | S x = 0}.indicator (density S z V₀) := by
    funext x
    by_cases h : S x = 0 <;> simp [zeroDensity, density, Set.indicator, h]
  rw [he]
  exact hi.indicator (measurableSet_eq_fun hS measurable_const)

/-- For an integrable complex function, its integral over a countable measurable
partition is the unconditional sum of its cell integrals. -/
theorem partition_sum {ι : Type*} [Countable ι] (μ : Measure X) {s : ι → Set X}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s)) (hc : ⋃ i, s i = univ)
    {g : X → ℂ} (hg : Integrable g μ) :
    HasSum (fun i => ∫ x in s i, g x ∂μ) (∫ x, g x ∂μ) := by
  simpa only [hc, Measure.restrict_univ] using hasSum_integral_iUnion hm hd (hg.integrableOn (s := ⋃ i, s i))

/-- The components of the disjoint union carry copies of the restricted measures. -/
def taggedMeasure (μ : Measure X) (s : ℕ → Set X) : Measure (ℕ × X) :=
  Measure.sum (fun i => (μ.restrict (s i)).map (Prod.mk i))

theorem forget_tag_measure (μ : Measure X) {s : ℕ → Set X}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s)) (hc : ⋃ i, s i = univ) :
    (taggedMeasure μ s).map Prod.snd = μ := by
  unfold taggedMeasure
  rw [Measure.map_sum measurable_snd.aemeasurable]
  have h (i : ℕ) : ((μ.restrict (s i)).map (Prod.mk i)).map Prod.snd = μ.restrict (s i) := by
    have hmk : Measurable (Prod.mk i : X → ℕ × X) := measurable_const.prodMk measurable_id
    rw [Measure.map_map measurable_snd hmk]
    exact Measure.map_id
  simp_rw [h]
  rw [← Measure.restrict_iUnion hd hm, hc, Measure.restrict_univ]

theorem disjoint_union_integral (μ : Measure X) {s : ℕ → Set X}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s)) (hc : ⋃ i, s i = univ)
    {g : X → ℂ} (hg : Integrable g μ) :
    (∫ p, g p.2 ∂taggedMeasure μ s) = ∫ x, g x ∂μ := by
  have hp := forget_tag_measure μ hm hd hc
  have hg' : AEStronglyMeasurable g ((taggedMeasure μ s).map Prod.snd) := by
    rw [hp]
    exact hg.aestronglyMeasurable
  have he := integral_map (μ := taggedMeasure μ s) (φ := Prod.snd) measurable_snd.aemeasurable hg'
  rw [hp] at he
  exact he.symm

/-- Both iterated limits are supplied with their inner limits. No connectedness,
continuity at cell boundaries, or nonzero Hessian is assumed. -/
theorem absolute_orders {μ : Measure X} {S : X → ℝ} {z : X → ℂ} {V₀ : ℝ}
    (hS : Measurable S) (hz : Measurable z) (hn : ∀ᵐ x ∂μ, 0 ≤ S x) (hi : Integrable (density S z V₀) μ)
    {s : ℕ → Set X} (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s)) (hc : ⋃ i, s i = univ) :
    (∀ V ≥ V₀, Tendsto (fun N => ∑ i ∈ Finset.range N, ∫ x in s i, density S z V x ∂μ) atTop
      (𝓝 (∫ x, density S z V x ∂μ))) ∧
    Tendsto (fun V => ∫ x, density S z V x ∂μ) atTop (𝓝 (∫ x, zeroDensity S z x ∂μ)) ∧
    (∀ N, Tendsto (fun V => ∑ i ∈ Finset.range N, ∫ x in s i, density S z V x ∂μ) atTop
      (𝓝 (∑ i ∈ Finset.range N, ∫ x in s i, zeroDensity S z x ∂μ))) ∧
    Tendsto (fun N => ∑ i ∈ Finset.range N, ∫ x in s i, zeroDensity S z x ∂μ) atTop
      (𝓝 (∫ x, zeroDensity S z x ∂μ)) := by
  refine ⟨fun V hV => (partition_sum μ hm hd hc (density_integrable hS hz hn hi hV)).comp tendsto_finset_range,
    density_integral_limit hS hz hn hi, ?_, (partition_sum μ hm hd hc (zeroDensity_integrable hS hi)).comp tendsto_finset_range⟩
  intro N
  exact tendsto_finsetSum _ fun i _ =>
    density_integral_limit hS hz (ae_restrict_of_ae hn) hi.integrableOn

/-- Any two prescriptions that differ only on null separators have equal integrals,
including the convention of assigning zero weight at an infinite barrier. -/
theorem null_separator_integral (μ : Measure X) {B : Set X} (hB : μ B = 0) {f g : X → ℂ}
    (h : ∀ x ∉ B, f x = g x) : (∫ x, f x ∂μ) = ∫ x, g x ∂μ := by
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ x ∂μ, x ∉ B from by simpa [ae_iff] using hB] with x hx
  exact h x hx

end LeanHEP.Topics.StrongCP.Extensions.T001_189
end

namespace LeanHEP.Topics.StrongCP.Extensions.T001_189

open MeasureTheory Set Filter Topology Function

noncomputable section

theorem real_cells_partition :
    (⋃ n : ℤ, Ico (n:ℝ) ((n:ℝ)+1)) = univ ∧
    Pairwise (Disjoint on (fun n : ℤ => Ico (n:ℝ) ((n:ℝ)+1))) := by
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  · intro i j hij
    change Disjoint (Ico (i:ℝ) ((i:ℝ)+1)) (Ico (j:ℝ) ((j:ℝ)+1))
    rw [Set.disjoint_left]
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
      linarith [hi.2,hj.1]
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
      linarith [hj.2,hi.1]

theorem real_line_cell_sum {g : ℝ → ℂ} (hg : Integrable g) :
    HasSum (fun n : ℤ => ∫ x in Ico (n:ℝ) ((n:ℝ)+1), g x) (∫ x, g x) :=
  partition_sum volume (fun _ => measurableSet_Ico) real_cells_partition.2 real_cells_partition.1 hg

/-- For measurable B and integrable g, adding height H on B multiplies its weight
by exp(−VH). At fixed positive V
the limit as H increases is the integral over the complement. This includes
separators of positive measure. -/
theorem barrier_height_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : Set X} (hB : MeasurableSet B) {g : X → ℂ} (hg : Integrable g μ) {V : ℝ} (hV : 0 < V) :
    Tendsto (fun H : ℝ => ∫ x, Bᶜ.indicator g x +
      (Real.exp (-V*H) : ℂ) * B.indicator g x ∂μ) atTop (𝓝 (∫ x in Bᶜ, g x ∂μ)) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hV))
  have hz := ((Complex.continuous_ofReal.tendsto 0).comp he).mul_const (∫ x in B, g x ∂μ)
  have h := hz.const_add (∫ x in Bᶜ, g x ∂μ)
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at h
  refine h.congr fun H => ?_
  rw [integral_add (hg.indicator hB.compl) ((hg.indicator hB).const_mul _),
      integral_const_mul, integral_indicator hB,integral_indicator hB.compl]
  rfl

end
end LeanHEP.Topics.StrongCP.Extensions.T001_189

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_189

open Filter MeasureTheory
open scoped Topology Interval

/-- The unit-cell profile with parameter `a`. For `a > 0` its strict minimum is at `1/2`. -/
def centralWell (a u : ℝ) : ℝ := a * |2 * u - 1|

theorem centralWell_midpoint (a : ℝ) : centralWell a (1 / 2) = 0 := by
  norm_num [centralWell]

theorem centralWell_strict_min {a u : ℝ} (ha : 0 < a) (hu : u ≠ 1 / 2) :
    centralWell a (1 / 2) < centralWell a u := by
  rw [centralWell_midpoint]
  exact mul_pos ha (abs_pos.mpr (fun h => hu (by linarith)))

theorem centralWell_endpoints (a : ℝ) : centralWell a 0 = a ∧ centralWell a 1 = a := by
  norm_num [centralWell]

theorem centralWell_bounds {a u : ℝ} (ha : 0 ≤ a) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ centralWell a u ∧ centralWell a u ≤ a := by
  obtain ⟨hl, hr⟩ := hu
  refine ⟨mul_nonneg ha (abs_nonneg _), ?_⟩
  have hb : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa [centralWell] using mul_le_mul_of_nonneg_left hb ha

/-- Integrated exponential weight of a single well. -/
def centralWellMass (t a : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, Real.exp (-t * centralWell a u)

theorem centralWellMass_eq {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    centralWellMass t a = (1 - Real.exp (-(t * a))) / (t * a) := by
  let f := fun y : ℝ => Real.exp (-(t * a) * y)
  have hc : Continuous (fun u => Real.exp (-t * centralWell a u)) := by
    unfold centralWell
    fun_prop
  have hleft : (∫ u in (0 : ℝ)..1 / 2, Real.exp (-t * centralWell a u)) =
      (2 : ℝ)⁻¹ * ∫ y in (0 : ℝ)..1, f y := by
    calc
      _ = ∫ u in (0 : ℝ)..1 / 2, f (1 - 2 * u) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro u hu
        dsimp [f, centralWell]
        rw [abs_of_nonpos (by linarith [hu.2] : 2 * u - 1 ≤ 0)]
        congr 1
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_mul f (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num [smul_eq_mul]
  have hright : (∫ u in (1 / 2 : ℝ)..1, Real.exp (-t * centralWell a u)) =
      (2 : ℝ)⁻¹ * ∫ y in (0 : ℝ)..1, f y := by
    calc
      _ = ∫ u in (1 / 2 : ℝ)..1, f (2 * u - 1) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro u hu
        dsimp [f, centralWell]
        rw [abs_of_nonneg (by linarith [hu.1] : 0 ≤ 2 * u - 1)]
        congr 1
        ring
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_sub f (by norm_num : (2 : ℝ) ≠ 0)]
        norm_num [smul_eq_mul]
  have hn : -(t * a) ≠ 0 := neg_ne_zero.mpr (mul_pos ht ha).ne'
  have hf : (∫ y in (0 : ℝ)..1, f y) = (1 - Real.exp (-(t * a))) / (t * a) := by
    dsimp only [f]
    rw [intervalIntegral.integral_comp_mul_left Real.exp hn, integral_exp]
    simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul, inv_neg, div_eq_mul_inv]
    ring
  unfold centralWellMass
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0 : ℝ) (1 / 2)) (hc.intervalIntegrable (1 / 2 : ℝ) 1),
    hleft, hright, hf]
  ring

theorem centralWellMass_pos {t a : ℝ} (ht : 0 < t) (ha : 0 < a) : 0 < centralWellMass t a := by
  rw [centralWellMass_eq ht ha]
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht ha)))) (mul_pos ht ha)

/-- Growth of the barriers makes the mass of one cell tend to zero at fixed positive `t`. -/
theorem centralWellMass_tendsto_zero {t : ℝ} (ht : 0 < t) :
    Tendsto (centralWellMass t) atTop (𝓝 0) := by
  have hp : Tendsto (fun a : ℝ => t * a) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ht).mpr tendsto_id
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hp
  have hi := tendsto_inv_atTop_zero.comp hp
  have hm := ((tendsto_const_nhds (x := (1 : ℝ))).sub he).mul hi
  apply Tendsto.congr' _ (by simpa using hm)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  simpa [Function.comp_def, div_eq_mul_inv] using (centralWellMass_eq ht ha).symm

theorem centralWellMass_growing {t : ℝ} (ht : 0 < t) {a : ℕ → ℝ} (h : Tendsto a atTop atTop) :
    Tendsto (fun n => centralWellMass t (a n)) atTop (𝓝 0) :=
  (centralWellMass_tendsto_zero ht).comp h

/-- At fixed positive volume and height, the mass of the first `N` identical cells diverges with `N`. -/
theorem centralWellMass_fixed_sum {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    Tendsto (fun N : ℕ => ∑ _n ∈ Finset.range N, centralWellMass t a) atTop atTop := by
  simpa [nsmul_eq_mul] using
    (tendsto_mul_const_atTop_of_pos (centralWellMass_pos ht ha)).mpr
      (tendsto_natCast_atTop_atTop (R := ℝ))

end LeanHEP.Topics.StrongCP.Extensions.T001_189

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_189

open Filter MeasureTheory
open scoped Topology Interval

/-- In the cell indexed by `n`, the negative halves have this weight
and the positive halves have the weight indexed by `n+1`. -/
def pairWeight (t : ℝ) (n : ℕ) : ℝ := Real.exp (-t / ((n : ℝ) + 1))

/-- Signed area of the two consecutive halves of the `k`-th pair
in a unit cell containing `m` pairs. -/
def pairArea (t : ℝ) (n m k : ℕ) : ℝ :=
  intervalIntegral (fun _ => pairWeight t (n+1)) ((k : ℝ) / m) (((k : ℝ) + 1/2) / m) volume +
  intervalIntegral (fun _ => -pairWeight t n) (((k : ℝ) + 1/2) / m) (((k : ℝ) + 1) / m) volume

theorem pairArea_eq (t : ℝ) (n m k : ℕ) :
    pairArea t n m k = (pairWeight t (n+1) - pairWeight t n) / (2 * m) := by
  simp only [pairArea, intervalIntegral.integral_const, smul_eq_mul]
  ring

def pairedCell (t : ℝ) (n m : ℕ) : ℝ := ∑ k ∈ Finset.range m, pairArea t n m k

theorem pairedCell_eq (t : ℝ) (n m : ℕ) (hm : 0 < m) :
    pairedCell t n m = (pairWeight t (n+1) - pairWeight t n) / 2 := by
  simp [pairedCell, pairArea_eq]
  field_simp [show (m : ℝ) ≠ 0 by positivity]

def pairedCutoff (t : ℝ) (M : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, pairedCell t n (M n)

theorem pairedCutoff_eq (t : ℝ) (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (N : ℕ) :
    pairedCutoff t M N = (pairWeight t N - pairWeight t 0) / 2 := by
  unfold pairedCutoff
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pairedCell_eq _ _ _ (hM _)]
    ring

theorem pairWeight_tendsto_width (t : ℝ) :
    Tendsto (pairWeight t) atTop (𝓝 1) := by
  have hg : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => Real.exp (-t / ((n : ℝ) + 1))) atTop (𝓝 1)
  simpa [Function.comp_def] using
    (Real.continuous_exp.tendsto 0).comp (hg.const_div_atTop (-t))

theorem pairWeight_tendsto_time (n : ℕ) :
    Tendsto (fun t => pairWeight t n) atTop (𝓝 0) := by
  have hg : Tendsto (fun t : ℝ => t / ((n : ℝ) + 1)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  simpa [pairWeight, Function.comp_def, neg_div] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)

theorem pairedCutoff_tendsto_width (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (t : ℝ) :
    Tendsto (pairedCutoff t M) atTop (𝓝 ((1 - pairWeight t 0) / 2)) := by
  simp_rw [funext (pairedCutoff_eq t M hM)]
  exact ((pairWeight_tendsto_width t).sub tendsto_const_nhds).div_const 2

theorem pairedCutoff_tendsto_time (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) (N : ℕ) :
    Tendsto (fun t => pairedCutoff t M N) atTop (𝓝 0) := by
  simp_rw [pairedCutoff_eq _ M hM N]
  simpa using ((pairWeight_tendsto_time N).sub (pairWeight_tendsto_time 0)).div_const 2

theorem pairedCutoff_width_then_time :
    Tendsto (fun t => (1 - pairWeight t 0) / 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (pairWeight_tendsto_time 0)).div_const 2

theorem pairedCutoff_time_then_width :
    Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds

/-- The two unsigned half-areas integrated over all pairs in a cell. -/
theorem pairedCell_halfAreas (t : ℝ) (n m : ℕ) (hm : 0 < m) :
    (∑ k ∈ Finset.range m, intervalIntegral (fun _ => pairWeight t (n+1))
       ((k : ℝ) / m) (((k : ℝ) + 1/2) / m) volume) = pairWeight t (n+1) / 2 ∧
    (∑ k ∈ Finset.range m, intervalIntegral (fun _ => pairWeight t n)
       (((k : ℝ) + 1/2) / m) (((k : ℝ) + 1) / m) volume) = pairWeight t n / 2 := by
  have h (x k : ℝ) : (((k + 1/2) / m - k / m) * x) = x / (2 * m) := by ring
  have h' (x k : ℝ) : (((k + 1) / m - (k + 1/2) / m) * x) = x / (2 * m) := by ring
  constructor <;> simp only [intervalIntegral.integral_const, smul_eq_mul, h, h',
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] <;>
    field_simp [show (m : ℝ) ≠ 0 by positivity]

theorem pairedCell_halves_diverge (t : ℝ) :
    ¬ Summable (fun n => pairWeight t (n+1) / 2) ∧
    ¬ Summable (fun n => pairWeight t n / 2) := by
  have hw := (pairWeight_tendsto_width t).comp (tendsto_add_atTop_nat 1)
  constructor
  · intro hs
    have he := tendsto_nhds_unique hs.tendsto_atTop_zero (hw.div_const 2)
    norm_num at he
  · intro hs
    have he := tendsto_nhds_unique hs.tendsto_atTop_zero ((pairWeight_tendsto_width t).div_const 2)
    norm_num at he

/-- The integral after `k` complete pairs and fractions `a,b` of the next
positive and negative halves. At a physical cutoff either `a=1` or `b=0`. -/
def pairedFragment (t : ℝ) (n m k : ℕ) (a b : ℝ) : ℝ :=
  (∑ j ∈ Finset.range k, pairArea t n m j) +
  intervalIntegral (fun _ => pairWeight t (n+1)) ((k : ℝ) / m) (((k : ℝ) + a / 2) / m) volume +
  intervalIntegral (fun _ => -pairWeight t n) (((k : ℝ) + 1/2) / m)
    (((k : ℝ) + (1 + b) / 2) / m) volume

theorem pairedFragment_eq (t : ℝ) (n m k : ℕ) (a b : ℝ) :
    pairedFragment t n m k a b =
    ((k : ℝ) / m) * ((pairWeight t (n+1) - pairWeight t n) / 2) +
    (a * pairWeight t (n+1) - b * pairWeight t n) / (2 * m) := by
  simp only [pairedFragment, pairArea_eq, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem pairedFragment_bound (t : ℝ) (ht : 0 ≤ t) (n m k : ℕ) (hm : 0 < m)
    (hk : k ≤ m) (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |pairedFragment t n m k a b| ≤
      |(pairWeight t (n+1) - pairWeight t n) / 2| + 1 / (2 * m) := by
  have hw (i : ℕ) : pairWeight t i ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (by positivity)
  have hfrac : |(k : ℝ) / m| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  have htop : |a * pairWeight t (n+1) - b * pairWeight t n| ≤ 1 := by
    have h₁ : a * pairWeight t (n+1) ≤ 1 :=
      (mul_le_of_le_one_left (hw (n+1)).1 ha.2).trans (hw (n+1)).2
    have h₂ : b * pairWeight t n ≤ 1 :=
      (mul_le_of_le_one_left (hw n).1 hb.2).trans (hw n).2
    have h₃ := mul_nonneg ha.1 (hw (n+1)).1
    have h₄ := mul_nonneg hb.1 (hw n).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [pairedFragment_eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_div (a * pairWeight t (n+1) - b * pairWeight t n) (2 * m),
    abs_of_nonneg (show (0 : ℝ) ≤ 2 * m by positivity)]
  apply add_le_add
  · simpa only [one_mul] using (mul_le_mul_of_nonneg_right hfrac
      (abs_nonneg ((pairWeight t (n+1) - pairWeight t n) / 2)))
  · exact div_le_div_of_nonneg_right htop (by positivity)

/-- At fixed nonnegative volume, let each cell contain a positive number of pairs,
with the count tending to infinity. Every encoded cutoff with at most that many
complete pairs and both half-pair fractions in [0,1] has the same limit. -/
theorem pairedCutoff_with_fragment (t : ℝ) (ht : 0 ≤ t)
    (M k : ℕ → ℕ) (hM : ∀ n, 0 < M n) (hg : Tendsto M atTop atTop)
    (hk : ∀ n, k n ≤ M n) (a b : ℕ → ℝ)
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ n, b n ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => pairedCutoff t M n + pairedFragment t n (M n) (k n) (a n) (b n))
      atTop (𝓝 ((1 - pairWeight t 0) / 2)) := by
  have hw := pairWeight_tendsto_width t
  have hw' : Tendsto (fun n => pairWeight t (n+1)) atTop (𝓝 1) :=
    hw.comp (tendsto_add_atTop_nat 1)
  have hΔ : Tendsto (fun n => |(pairWeight t (n+1) - pairWeight t n) / 2|)
      atTop (𝓝 0) := by simpa using ((hw'.sub hw).div_const 2).abs
  have hden : Tendsto (fun n => (2 : ℝ) * (M n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hg).const_mul_atTop (by norm_num)
  have herr : Tendsto (fun n => pairedFragment t n (M n) (k n) (a n) (b n))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      pairedFragment_bound t ht n _ _ (hM n) (hk n) _ _ (ha n) (hb n)) ?_
    simpa using hΔ.add (hden.const_div_atTop 1)
  simpa using (pairedCutoff_tendsto_width M hM t).add herr

/-- With one pair per cell, cutoffs at every midpoint differ asymptotically
from the integer-endpoint value by one half. -/
theorem pairedCutoff_single_midpoints (t : ℝ) :
    Tendsto (fun n => pairedCutoff t (fun _ => 1) n + pairedFragment t n 1 0 1 0)
      atTop (𝓝 ((1 - pairWeight t 0) / 2 + 1 / 2)) := by
  have hw : Tendsto (fun n => pairWeight t (n+1)) atTop (𝓝 1) :=
    (pairWeight_tendsto_width t).comp (tendsto_add_atTop_nat 1)
  simpa [pairedFragment_eq] using
    (pairedCutoff_tendsto_width (fun _ => 1) (fun _ => by decide) t).add (hw.div_const 2)

theorem pairedCutoff_single_no_common_limit (t : ℝ) :
    ¬ ∃ L : ℝ, Tendsto (pairedCutoff t (fun _ => 1)) atTop (𝓝 L) ∧
      Tendsto (fun n => pairedCutoff t (fun _ => 1) n + pairedFragment t n 1 0 1 0)
        atTop (𝓝 L) := by
  rintro ⟨L, hEnd, hMid⟩
  have h₁ := tendsto_nhds_unique hEnd
    (pairedCutoff_tendsto_width (fun _ => 1) (fun _ => by decide) t)
  have h₂ := tendsto_nhds_unique hMid (pairedCutoff_single_midpoints t)
  linarith

end LeanHEP.Topics.StrongCP.Extensions.T001_189

namespace LeanHEP.Topics.StrongCP.Extensions.T001_189

open Filter Topology

/-- Two distinct limits for the same sums of signed interval integrals. -/
theorem paired_orders (M : ℕ → ℕ) (hM : ∀ n, 0 < M n) :
    (∀ t, Tendsto (pairedCutoff t M) atTop (𝓝 ((1 - pairWeight t 0) / 2))) ∧
    Tendsto (fun t => (1 - pairWeight t 0) / 2) atTop (𝓝 (1 / 2 : ℝ)) ∧
    (∀ N, Tendsto (fun t => pairedCutoff t M N) atTop (𝓝 0)) ∧
    Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
  ⟨pairedCutoff_tendsto_width M hM, pairedCutoff_width_then_time,
    pairedCutoff_tendsto_time M hM, pairedCutoff_time_then_width⟩

def partitionOrders_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_189.absolute_orders"
  kind := .equation
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 154, lineEnd := 160,
              latexLabel := some "partition:function:sectors" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def pairedOrders_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_189.paired_orders"
  kind := .equation
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 173, lineEnd := 182,
              latexLabel := some "partition:function:wrong:limits" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_189
