import LeanHEP.Common.Provenance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite total action in an independent-site measure

Consider a countable lattice with one-site probability law ν and nonnegative
measurable action s. This includes a normalizable one-site Gibbs density
proportional to exp(−s). If ν(s > 0) > 0, the probability of a finite total action
is zero. For a finite product conditioned on total action at most a fixed B > 0,
the limiting expectation of a bounded measurable real block observable depends
on the one-site law. If ν(s = 0) > 0, the limiting block law for these expectations
is the product of the one-site laws conditioned on s = 0. The unconditioned
expectation uses the original product law at every volume. If ν(s = 0) = 0
and ν(s ≤ a) > 0 for every a > 0, the cap has positive probability at every
positive volume, but a measurable one-site indicator has no limiting expectation.
If ν(s ≤ a) = 0 for some a > 0, the cap eventually has probability zero.

Ai:2024cnp, cpconservation.tex L233 and L238 (CLAIM-13 and CLAIM-14), considers
minima of a continuum field action and their winding numbers. A saddle-point
expansion would also require the weights of the fluctuations about the chosen
configurations. The product law describes typical configurations sampled independently at each site.

Signed by @arossia94, model gpt-6.2-astra, effort ultra.
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_214

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal

variable {E : Type*} [MeasurableSpace E]

/-- Under the infinite product of one-site probability laws, a nonnegative measurable
action with positive probability of a positive value has divergent partial sums almost surely. -/
theorem partialAction_tendsto_atTop (ν : Measure E) [IsProbabilityMeasure ν]
    (s : E → ℝ) (hs : Measurable s) (h₀ : ∀ x, 0 ≤ s x) (hpos : 0 < ν {x | 0 < s x}) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => ν),
      Tendsto (fun n => ∑ i ∈ Finset.range n, s (x i)) atTop atTop := by
  let g : E → ℝ := fun x => min (s x) 1
  have hg : Measurable g := hs.min measurable_const
  have hnonneg : ∀ x, 0 ≤ g x := fun x => le_min (h₀ x) zero_le_one
  have hint : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable 1
    (.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]; exact min_le_right _ _)
  have hmean : 0 < ∫ x, g x ∂ν := by
    apply (integral_pos_iff_support_of_nonneg hnonneg hint).2
    exact hpos.trans_le (measure_mono fun x hx => (lt_min hx zero_lt_one).ne')
  let P := Measure.infinitePi (fun _ : ℕ => ν)
  let Y : ℕ → (ℕ → E) → ℝ := fun i x => g (x i)
  have heval (i : ℕ) := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) i
  have hind : iIndepFun Y P := iIndepFun_infinitePi (fun _ => hg)
  have hi : Integrable (Y 0) P := ((heval 0).integrable_comp hg.aestronglyMeasurable).2 hint
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    ((heval i).hasLaw.identDistrib (heval 0).hasLaw).comp hg
  have hmean' : 0 < ∫ x, Y 0 x ∂P := by
    change 0 < ∫ x, (g ∘ Function.eval 0) x ∂P
    rw [(heval 0).hasLaw.integral_comp hg.aestronglyMeasurable]
    exact hmean
  filter_upwards [strong_law_ae_real Y hi (fun _ _ h => hind.indepFun h) hid] with x hx
  apply tendsto_atTop_mono (f := fun n => ∑ i ∈ Finset.range n, Y i x)
    (fun n => Finset.sum_le_sum fun i _ => min_le_left _ _)
  exact tendsto_natCast_atTop_atTop.num hmean' hx

/-- The probability of a finite total action is zero under these one-site hypotheses. -/
theorem finiteAction_probability_zero (ν : Measure E) [IsProbabilityMeasure ν]
    (s : E → ℝ) (hs : Measurable s) (h₀ : ∀ x, 0 ≤ s x) (hpos : 0 < ν {x | 0 < s x}) :
    Measure.infinitePi (fun _ : ℕ => ν) {x | Summable (fun i => s (x i))} = 0 := by
  have h : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => ν), ¬Summable (fun i => s (x i)) :=
    (partialAction_tendsto_atTop ν s hs h₀ hpos).mono fun x hx
    (hsum : Summable (fun i => s (x i))) => not_tendsto_atTop_of_tendsto_nhds hsum.tendsto_sum_tsum_nat hx
  simpa only [not_not] using ae_iff.mp h

/-- Configurations whose total score is at most the fixed bound. -/
def capEvent (s : E → ℝ) (B : ℝ) (N : ℕ) : Set (Fin N → E) :=
  {x | ∑ i, s (x i) ≤ B}

theorem measurableSet_capEvent {s : E → ℝ} (hs : Measurable s) (B : ℝ) (N : ℕ) :
    MeasurableSet (capEvent s B N) :=
  measurableSet_le (Finset.measurable_fun_sum _ fun i _ => hs.comp (measurable_pi_apply i))
    measurable_const

/-- The joint probability of the cap and a one-coordinate event is the same at every coordinate. -/
theorem cap_inter_eval_eq (ν : Measure E) [IsProbabilityMeasure ν] (s : E → ℝ)
    (B : ℝ) {N : ℕ} (i j : Fin N) (A : Set E) :
    (Measure.pi fun _ : Fin N => ν) (capEvent s B N ∩ (fun x => x i) ⁻¹' A) =
      (Measure.pi fun _ : Fin N => ν) (capEvent s B N ∩ (fun x => x j) ⁻¹' A) := by
  classical
  let e := Equiv.swap i j
  let p := MeasurableEquiv.piCongrLeft (fun _ : Fin N => E) e
  have hp := measurePreserving_piCongrLeft (fun _ : Fin N => ν) e
  have he (x : Fin N → E) (k : Fin N) : p x (e k) = x k :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => E) e x k
  have hsum (x : Fin N → E) : ∑ k, s (p x k) = ∑ k, s (x k) := by
    rw [← Equiv.sum_comp e (fun k => s (p x k))]
    simp only [he]
  have hpre : p ⁻¹' (capEvent s B N ∩ (fun x => x j) ⁻¹' A) =
      capEvent s B N ∩ (fun x => x i) ⁻¹' A := by
    ext x
    change ((∑ k, s (p x k)) ≤ B ∧ p x j ∈ A) ↔ _
    have hej : p x j = x i := by simpa [e] using he x i
    rw [hsum, hej]
    rfl
  rw [← hpre]
  exact hp.measure_preimage_equiv _

/-- For a measurable nonnegative action and a non-null cap at B, the conditional
probability that a coordinate exceeds δ > 0 is at most B/(Nδ). -/
theorem cond_coordinate_tail_le (ν : Measure E) [IsProbabilityMeasure ν] {s : E → ℝ}
    (hs : Measurable s) (hs₀ : ∀ x, 0 ≤ s x) {B δ : ℝ} (hδ : 0 < δ)
    {N : ℕ} (i : Fin N) (hcap : (Measure.pi fun _ : Fin N => ν) (capEvent s B N) ≠ 0) :
    (cond (Measure.pi fun _ : Fin N => ν) (capEvent s B N)).real
      {x | δ < s (x i)} ≤ B / ((N : ℝ) * δ) := by
  classical
  let μ := Measure.pi fun _ : Fin N => ν
  let C := capEvent s B N
  let T (j : Fin N) := C ∩ {x : Fin N → E | δ < s (x j)}
  have hC : MeasurableSet C := measurableSet_capEvent hs B N
  have hT (j : Fin N) : MeasurableSet (T j) :=
    hC.inter (measurableSet_lt measurable_const (hs.comp (measurable_pi_apply j)))
  have heq (j : Fin N) : μ.real (T j) = μ.real (T i) :=
    congrArg ENNReal.toReal (cap_inter_eval_eq ν s B j i {y | δ < s y})
  let f (j : Fin N) := (T j).indicator (fun _ => δ)
  have hf (j : Fin N) : Integrable (f j) μ :=
    (integrable_const δ).indicator (hT j)
  have hle (x : Fin N → E) : ∑ j, f j x ≤ C.indicator (fun _ => B) x := by
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      refine (Finset.sum_le_sum (g := fun j => s (x j)) fun j _ => ?_).trans hx
      by_cases hj : x ∈ T j
      · simpa [f, indicator_of_mem hj] using le_of_lt hj.2
      · simpa [f, indicator_of_notMem hj] using hs₀ (x j)
    · have hnot (j : Fin N) : x ∉ T j := fun hj => hx hj.1
      simp [f, indicator_of_notMem (hnot _), indicator_of_notMem hx]
  have hbound := integral_mono (μ := μ) (integrable_finsetSum _ fun j _ => hf j)
    ((integrable_const B).indicator hC) hle
  rw [integral_finsetSum _ (fun j _ => hf j), integral_indicator_const B hC] at hbound
  simp only [f, integral_indicator_const δ (hT _), heq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul] at hbound
  have hmass : 0 < μ.real C := ENNReal.toReal_pos hcap (measure_ne_top μ C)
  have hn : (0 : ℝ) < N := by exact_mod_cast i.pos
  change ((cond μ C) {x | δ < s (x i)}).toReal ≤ _
  rw [cond_apply hC, ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (μ.real C)⁻¹ * μ.real (T i) ≤ _
  rw [← div_eq_inv_mul, div_le_div_iff₀ hmass (mul_pos hn hδ)]
  linarith only [hbound]


/-- A positive one-site mass at zero gives positive probability to the total-action
cap for every B ≥ 0 and every finite volume. -/
theorem capEvent_ne_zero_of_atom (ν : Measure E) [IsProbabilityMeasure ν] {s : E → ℝ}
    (hq : ν {y | s y = 0} ≠ 0) {B : ℝ} (hB : 0 ≤ B) (N : ℕ) :
    (Measure.pi fun _ : Fin N => ν) (capEvent s B N) ≠ 0 := by
  let Z := {y | s y = 0}
  have hsub : univ.pi (fun _ : Fin N => Z) ⊆ capEvent s B N := by
    intro x hx
    have hz (i : Fin N) : s (x i) = 0 := hx i (mem_univ i)
    simpa [capEvent, hz] using hB
  apply ne_of_gt
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.pi_pi]
  simpa [Z] using (pos_iff_ne_zero.mpr (pow_ne_zero N hq))

/-- For nonnegative measurable scores, B ≥ 0 and one-site zero-score mass q > 0,
the conditioned probability of a measurable one-site event A is at most ν(A)/q. -/
theorem cond_coordinate_le_of_atom (ν : Measure E) [IsProbabilityMeasure ν] {s : E → ℝ}
    (hs : Measurable s) (hs₀ : ∀ x, 0 ≤ s x) (hq : ν {y | s y = 0} ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (i : Fin (n + 1)) (A : Set E) :
    (cond (Measure.pi fun _ : Fin (n + 1) => ν) (capEvent s B (n + 1))).real
      ((fun x => x i) ⁻¹' A) ≤ ν.real A / ν.real {y | s y = 0} := by
  let μ := Measure.pi fun _ : Fin (n + 1) => ν
  let η := Measure.pi fun _ : Fin n => ν
  let C := capEvent s B (n + 1)
  let D := capEvent s B n
  let Z := {y | s y = 0}
  let p := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => E) i
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) i
  have hrect (S : Set E) : μ.real (p ⁻¹' (S ×ˢ D)) = ν.real S * η.real D := by
    rw [measureReal_def, hp.measure_preimage_equiv, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have hup : C ∩ (fun x => x i) ⁻¹' A ⊆ p ⁻¹' (A ×ˢ D) := by
    rintro x ⟨hc, hA⟩
    refine ⟨hA, ?_⟩
    change ∑ j : Fin n, s (x (i.succAbove j)) ≤ B
    change ∑ j : Fin (n + 1), s (x j) ≤ B at hc
    rw [i.sum_univ_succAbove] at hc
    linarith [hs₀ (x i)]
  have hlo : p ⁻¹' (Z ×ˢ D) ⊆ C := by
    intro x hx
    obtain ⟨(hz : s (x i) = 0), (hd : ∑ j : Fin n, s (x (i.succAbove j)) ≤ B)⟩ := hx
    change ∑ j : Fin (n + 1), s (x j) ≤ B
    rwa [i.sum_univ_succAbove, hz, zero_add]
  have h1 := measureReal_mono (μ := μ) hup
  have h2 := measureReal_mono (μ := μ) hlo
  rw [hrect] at h1 h2
  have hmass : 0 < μ.real C :=
    ENNReal.toReal_pos (capEvent_ne_zero_of_atom ν hq hB _) (measure_ne_top μ _)
  have hz : 0 < ν.real Z := ENNReal.toReal_pos hq (measure_ne_top ν _)
  change ((cond μ C) _).toReal ≤ _
  rw [cond_apply (measurableSet_capEvent hs B _), ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (μ.real C)⁻¹ * μ.real _ ≤ ν.real A / ν.real Z
  rw [← div_eq_inv_mul, div_le_div_iff₀ hmass hz]
  calc
    _ ≤ (ν.real A * η.real D) * ν.real Z := mul_le_mul_of_nonneg_right h1 hz.le
    _ = ν.real A * (ν.real Z * η.real D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg

/-- The first block in a product indexed by `Fin (k + n)`. -/
def firstBlock (k n : ℕ) (x : Fin (k + n) → E) : Fin k → E :=
  fun i => x (i.castAdd n)

/-- The set on which all scores in a finite block vanish. -/
def zeroBlock (s : E → ℝ) (k : ℕ) : Set (Fin k → E) :=
  univ.pi (fun _ => {y | s y = 0})

theorem measurableSet_zeroBlock {s : E → ℝ} (hs : Measurable s) (k : ℕ) :
    MeasurableSet (zeroBlock s k) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_eq_fun hs measurable_const)

theorem measure_zeroBlock (ν : Measure E) [IsProbabilityMeasure ν] (s : E → ℝ) (k : ℕ) :
    (Measure.pi fun _ : Fin k => ν) (zeroBlock s k) = (ν {y | s y = 0}) ^ k := by
  simp [zeroBlock, Measure.pi_pi]

/-- Splitting a finite product after a fixed prefix preserves its product law. -/
theorem measurePreserving_splitBlocks (ν : Measure E) [IsProbabilityMeasure ν] (k n : ℕ) :
    MeasurePreserving (fun x : Fin (k + n) → E => (firstBlock k n x, fun j : Fin n => x (j.natAdd k)))
      (Measure.pi fun _ : Fin (k + n) => ν)
      ((Measure.pi fun _ : Fin k => ν).prod (Measure.pi fun _ : Fin n => ν)) := by
  let e : (Fin k ⊕ Fin n) ≃ Fin (k + n) := finSumFinEquiv
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin k ⊕ Fin n => ν)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (k + n) => ν) e).symm

/-- The unconditioned integral of a measurable real block observable equals its
integral against the original block product law at every volume. For bounded
observables these are finite expectations. -/
theorem unconditioned_local_expectation (ν : Measure E) [IsProbabilityMeasure ν] (k n : ℕ)
    {f : (Fin k → E) → ℝ} (hf : Measurable f) :
    (∫ x, f (firstBlock k n x) ∂(Measure.pi fun _ : Fin (k + n) => ν)) =
      ∫ y, f y ∂(Measure.pi fun _ : Fin k => ν) := by
  have hp : MeasurePreserving (firstBlock k n) (Measure.pi fun _ : Fin (k + n) => ν)
      (Measure.pi fun _ : Fin k => ν) :=
    measurePreserving_fst.comp (measurePreserving_splitBlocks ν k n)
  rw [← hp.map_eq, integral_map hp.aemeasurable hf.aestronglyMeasurable]

/-- When every score in a fixed block is zero, the cutoff depends only on
the remaining coordinates. The product below holds for every measurable block event. -/
theorem cap_inter_zeroBlock_factor (ν : Measure E) [IsProbabilityMeasure ν] (s : E → ℝ)
    (B : ℝ) (k n : ℕ) (A : Set (Fin k → E)) (hA : MeasurableSet A)
    (hs : Measurable s) :
    (Measure.pi fun _ : Fin (k + n) => ν)
        (capEvent s B (k + n) ∩ firstBlock k n ⁻¹' (zeroBlock s k ∩ A)) =
      (Measure.pi fun _ : Fin k => ν) (zeroBlock s k ∩ A) *
        (Measure.pi fun _ : Fin n => ν) (capEvent s B n) := by
  let p (x : Fin (k + n) → E) : (Fin k → E) × (Fin n → E) :=
    (firstBlock k n x, fun j => x (j.natAdd k))
  have hp := measurePreserving_splitBlocks ν k n
  have he : capEvent s B (k + n) ∩ firstBlock k n ⁻¹' (zeroBlock s k ∩ A) =
      p ⁻¹' ((zeroBlock s k ∩ A) ×ˢ capEvent s B n) := by
    ext x
    have hz (h : firstBlock k n x ∈ zeroBlock s k) (i : Fin k) :
        s (x (i.castAdd n)) = 0 := h i (mem_univ i)
    change ((∑ i, s (x i)) ≤ B ∧ firstBlock k n x ∈ zeroBlock s k ∩ A) ↔
      (firstBlock k n x ∈ zeroBlock s k ∩ A ∧ (∑ j : Fin n, s (x (j.natAdd k))) ≤ B)
    constructor
    · rintro ⟨hb, ha⟩
      exact ⟨ha, by simpa [Fin.sum_univ_add (fun i => s (x i)), hz ha.1] using hb⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by simpa [Fin.sum_univ_add (fun i => s (x i)), hz ha.1] using hb, ha⟩
  rw [he, hp.measure_preimage (((measurableSet_zeroBlock hs k).inter hA).prod
    (measurableSet_capEvent hs B n)).nullMeasurableSet, Measure.prod_prod]

/-- The probability in a shrinking interval immediately above zero tends to zero. -/
theorem tendsto_small_positive_score (ν : Measure E) [IsProbabilityMeasure ν] {s : E → ℝ}
    (hs : Measurable s) :
    Tendsto (fun n : ℕ => ν.real {y | 0 < s y ∧ s y ≤ 1 / ((n : ℝ) + 1)})
      atTop (nhds 0) := by
  let S (n : ℕ) := {y | 0 < s y ∧ s y ≤ 1 / ((n : ℝ) + 1)}
  have hm (n : ℕ) : MeasurableSet (S n) := by
    change MeasurableSet ({y | 0 < s y} ∩ {y | s y ≤ 1 / ((n : ℝ) + 1)})
    exact (measurableSet_lt measurable_const hs).inter (measurableSet_le hs measurable_const)
  have hanti : Antitone S := by
    intro i j hij x hx
    refine ⟨hx.1, hx.2.trans ?_⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hempty : (⋂ n, S n) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro y hy
    have ha := mem_iInter.mp hy
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ha 0).1
    exact hn.not_ge (ha n).2
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hm n).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hempty, measure_empty] at ht
  simpa [S, measureReal_def, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht

/-- For a measurable nonnegative action with positive mass at zero, and a fixed
cap B ≥ 0, the conditioned probability of a positive score at any chosen
coordinate tends to zero along every sequence of volumes tending to infinity. -/
theorem tendsto_cond_coordinate_positive (ν : Measure E) [IsProbabilityMeasure ν] {s : E → ℝ}
    (hs : Measurable s) (hs₀ : ∀ x, 0 ≤ s x) (hq : ν {y | s y = 0} ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (i : ∀ n, Fin (m n)) :
    Tendsto (fun n => (cond (Measure.pi fun _ : Fin (m n) => ν) (capEvent s B (m n))).real
      {x | 0 < s (x (i n))}) atTop (nhds 0) := by
  let q := ν.real {y | s y = 0}
  have hq' : 0 < q := ENNReal.toReal_pos hq (measure_ne_top ν _)
  let ρ (n : ℕ) := cond (Measure.pi fun _ : Fin (m n) => ν) (capEvent s B (m n))
  have hρ (n : ℕ) : IsProbabilityMeasure (ρ n) :=
    cond_isProbabilityMeasure (capEvent_ne_zero_of_atom ν hq hB _)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le ENNReal.toReal_nonneg
  intro ε hε
  obtain ⟨r, hr⟩ := ((tendsto_small_positive_score ν hs).eventually_lt_const
    (mul_pos (half_pos hε) hq')).exists
  let δ : ℝ := 1 / ((r : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let A := {y | 0 < s y ∧ s y ≤ δ}
  have hA : ν.real A / q < ε / 2 := (div_lt_iff₀ hq').2 hr
  have ht : Tendsto (fun n => B / ((m n : ℝ) * δ)) atTop (nhds 0) := by
    simpa [div_mul_eq_div_div_swap, Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (B / δ)).comp hm
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with n hn
  have h1 : (ρ n).real ((fun x => x (i n)) ⁻¹' A) ≤ ν.real A / q := by
    have hall (N : ℕ) (j : Fin N) :
        (cond (Measure.pi fun _ : Fin N => ν) (capEvent s B N)).real
          ((fun x => x j) ⁻¹' A) ≤ ν.real A / q := by
      cases N with
      | zero => exact Fin.elim0 j
      | succ n => exact cond_coordinate_le_of_atom ν hs hs₀ hq hB j A
    exact hall _ _
  have h2 := cond_coordinate_tail_le ν hs hs₀ hδ (i n) (capEvent_ne_zero_of_atom ν hq hB _)
  have hsub : {x : Fin (m n) → E | 0 < s (x (i n))} ⊆
      ((fun x => x (i n)) ⁻¹' A ∪ {x | δ < s (x (i n))}) := by
    intro x hx
    by_cases h : s (x (i n)) ≤ δ
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (lt_of_not_ge h)
  have hle := (measureReal_mono (μ := ρ n) hsub).trans (measureReal_union_le _ _)
  change (ρ n).real _ ≤ B / ((m n : ℝ) * δ) at h2
  linarith

theorem measurable_firstBlock (k n : ℕ) :
    Measurable (firstBlock k n : (Fin (k + n) → E) → (Fin k → E)) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i.castAdd n)

/-- Pushforward of the capped conditional measure to its first k coordinates, with n further sites. -/
noncomputable def cappedBlockLaw (ν : Measure E) (s : E → ℝ) (B : ℝ) (k n : ℕ) :
    Measure (Fin k → E) :=
  (cond (Measure.pi fun _ : Fin (k + n) => ν) (capEvent s B (k + n))).map (firstBlock k n)

/-- For measurable scores with positive one-site mass at zero, conditioning a block
on all its scores vanishing gives the product of the zero-score one-site laws. -/
theorem cond_zeroBlock_eq_pi (ν : Measure E) [IsProbabilityMeasure ν] {s : E → ℝ}
    (hs : Measurable s) (hq : ν {y | s y = 0} ≠ 0) (k : ℕ) :
    cond (Measure.pi fun _ : Fin k => ν) (zeroBlock s k) =
      Measure.pi (fun _ : Fin k => cond ν {y | s y = 0}) := by
  let Z := {y | s y = 0}
  have hmZ : MeasurableSet Z := measurableSet_eq_fun hs measurable_const
  have : IsProbabilityMeasure (cond ν Z) := cond_isProbabilityMeasure hq
  change _ = Measure.pi (fun _ : Fin k => cond ν Z)
  apply Eq.symm
  apply Measure.pi_eq
  intro T hT
  rw [cond_apply (measurableSet_zeroBlock hs _), measure_zeroBlock]
  simp_rw [cond_apply hmZ]
  unfold zeroBlock
  rw [← pi_inter_distrib, Measure.pi_pi, Finset.prod_mul_distrib]
  simp [Z, ENNReal.inv_pow]

/-- For measurable scores with positive one-site mass at zero, restricting the
capped block marginal to configurations with all scores zero gives its mass there
times the product of the one-site laws conditioned on zero score. -/
theorem cappedBlockLaw_restrict_zeroBlock (ν : Measure E) [IsProbabilityMeasure ν] {s : E → ℝ}
    (hs : Measurable s) (hq : ν {y | s y = 0} ≠ 0) (B : ℝ) (k n : ℕ) :
    (cappedBlockLaw ν s B k n).restrict (zeroBlock s k) =
      (cappedBlockLaw ν s B k n) (zeroBlock s k) •
        Measure.pi (fun _ : Fin k => cond ν {y | s y = 0}) := by
  let Z := zeroBlock s k
  let μ := Measure.pi fun _ : Fin k => ν
  let ρ := cappedBlockLaw ν s B k n
  let c := ((Measure.pi fun _ : Fin (k + n) => ν) (capEvent s B (k + n)))⁻¹ *
    (Measure.pi fun _ : Fin n => ν) (capEvent s B n)
  have hmZ : MeasurableSet Z := measurableSet_zeroBlock hs k
  have hmass : μ Z ≠ 0 := by
    change (Measure.pi fun _ : Fin k => ν) (zeroBlock s k) ≠ 0
    rw [measure_zeroBlock]
    exact pow_ne_zero _ hq
  have hfac (A : Set (Fin k → E)) (hA : MeasurableSet A) :
      ρ (Z ∩ A) = c * μ (Z ∩ A) := by
    unfold ρ cappedBlockLaw
    rw [Measure.map_apply (measurable_firstBlock _ _) (hmZ.inter hA),
      cond_apply (measurableSet_capEvent hs B _), cap_inter_zeroBlock_factor ν s B k n A hA hs]
    dsimp [c, μ, Z]
    ac_rfl
  have hZ : ρ Z = c * μ Z := by simpa using hfac univ MeasurableSet.univ
  rw [← cond_zeroBlock_eq_pi ν hs hq k]
  ext A hA
  change ρ.restrict Z A = (ρ Z • cond μ Z) A
  rw [Measure.restrict_apply hA, inter_comm A Z, smul_apply, smul_eq_mul,
    cond_apply hmZ, hfac A hA, hZ]
  rw [← mul_assoc, mul_assoc c, ENNReal.mul_inv_cancel hmass (measure_ne_top μ Z), mul_one]

/-- For nonnegative measurable scores with positive one-site mass at zero and a
fixed cap B ≥ 0, the conditioned probability of a nonzero score in a fixed block
tends to zero as the number of remaining sites increases. -/
theorem tendsto_cappedBlockLaw_zeroBlock_compl (ν : Measure E) [IsProbabilityMeasure ν] {s : E → ℝ}
    (hs : Measurable s) (hs₀ : ∀ x, 0 ≤ s x) (hq : ν {y | s y = 0} ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (k : ℕ) :
    Tendsto (fun n => (cappedBlockLaw ν s B k n).real (zeroBlock s k)ᶜ)
      atTop (nhds 0) := by
  let ρ (n : ℕ) := cond (Measure.pi fun _ : Fin (k + n) => ν) (capEvent s B (k + n))
  have (n : ℕ) : IsProbabilityMeasure (ρ n) :=
    cond_isProbabilityMeasure (capEvent_ne_zero_of_atom ν hq hB _)
  let T (n : ℕ) (j : Fin k) := {x : Fin (k + n) → E | 0 < s (x (j.castAdd n))}
  have hT (j : Fin k) : Tendsto (fun n => (ρ n).real (T n j)) atTop (nhds 0) :=
    tendsto_cond_coordinate_positive ν hs hs₀ hq hB (fun n => k + n)
      (by simpa [Nat.add_comm k] using tendsto_add_atTop_nat k)
      (fun n => j.castAdd n)
  have ht : Tendsto (fun n => ∑ j : Fin k, (ρ n).real (T n j)) atTop (nhds 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun j _ => hT j)
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun n => ?_) ht
  change ((ρ n).map (firstBlock k n) (zeroBlock s k)ᶜ).toReal ≤ _
  rw [Measure.map_apply (measurable_firstBlock _ _) (measurableSet_zeroBlock hs _).compl]
  have hsub : firstBlock k n ⁻¹' (zeroBlock s k)ᶜ ⊆ ⋃ j, T n j := by
    intro x hx
    by_contra hn
    apply hx
    intro j _
    have hj : ¬ 0 < s (x (j.castAdd n)) := fun hj => hn (mem_iUnion.mpr ⟨j, hj⟩)
    exact le_antisymm (le_of_not_gt hj) (hs₀ _)
  exact (measureReal_mono (μ := ρ n) hsub).trans (measureReal_iUnion_fintype_le _)

/-- For a measurable nonnegative action with positive one-site mass at zero, fix a
cap B ≥ 0. As the number of remaining sites increases, the conditioned expectation
of each bounded measurable real observable of a fixed block tends to its mean
under the product of the one-site laws conditioned on zero action. -/
theorem tendsto_capped_local_expectation (ν : Measure E) [IsProbabilityMeasure ν] {s : E → ℝ}
    (hs : Measurable s) (hs₀ : ∀ x, 0 ≤ s x) (hq : ν {y | s y = 0} ≠ 0)
    {B : ℝ} (hB : 0 ≤ B) (k : ℕ) {f : (Fin k → E) → ℝ} (hf : Measurable f)
    (M : ℝ) (hM : ∀ y, ‖f y‖ ≤ M) :
    Tendsto (fun n => ∫ x, f (firstBlock k n x) ∂(cond (Measure.pi fun _ : Fin (k + n) => ν)
          (capEvent s B (k + n)))) atTop
      (nhds (∫ y, f y ∂(Measure.pi fun _ : Fin k => cond ν {u | s u = 0}))) := by
  let Z := zeroBlock s k
  let ρ (n : ℕ) := cappedBlockLaw ν s B k n
  let L := ∫ y, f y ∂(Measure.pi fun _ : Fin k => cond ν {u | s u = 0})
  have hZ := measurableSet_zeroBlock hs k
  have hρ (n : ℕ) : IsProbabilityMeasure (ρ n) := by
    have := cond_isProbabilityMeasure (capEvent_ne_zero_of_atom ν hq hB (k + n))
    dsimp [ρ, cappedBlockLaw]
    infer_instance
  have hbad : Tendsto (fun n => (ρ n).real Zᶜ) atTop (nhds 0) :=
    tendsto_cappedBlockLaw_zeroBlock_compl ν hs hs₀ hq hB k
  have hgood : Tendsto (fun n => (ρ n).real Z) atTop (nhds 1) := by
    have he (n : ℕ) : 1 - (ρ n).real Zᶜ = (ρ n).real Z := by
      rw [probReal_compl_eq_one_sub hZ, sub_sub_cancel]
    simpa only [he, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  have hstratum (n : ℕ) : (∫ y in Z, f y ∂ρ n) = (ρ n).real Z * L := by
    change (∫ y, f y ∂(cappedBlockLaw ν s B k n).restrict (zeroBlock s k)) = _
    rw [cappedBlockLaw_restrict_zeroBlock ν hs hq, integral_smul_measure, smul_eq_mul]
    rfl
  have herror : Tendsto (fun n => (∫ y, f y ∂ρ n) - ∫ y in Z, f y ∂ρ n) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero (g := fun n => (ρ n).real Zᶜ * M) (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · have hbound := ae_of_all (ρ n) hM
      exact norm_integral_sub_setIntegral_le hbound hZ
        (Integrable.of_bound hf.aestronglyMeasurable M hbound)
    · simpa using hbad.mul_const M
  have hmain : Tendsto (fun n => ∫ y in Z, f y ∂ρ n) atTop (nhds L) := by
    simpa only [hstratum, one_mul] using hgood.mul_const L
  have he (n : ℕ) : (∫ y, f y ∂ρ n) = ∫ x, f (firstBlock k n x)
      ∂(cond (Measure.pi fun _ : Fin (k + n) => ν) (capEvent s B (k + n))) :=
    integral_map (measurable_firstBlock k n).aemeasurable hf.aestronglyMeasurable
  simpa only [sub_add_cancel, he, zero_add] using herror.add hmain


/-- For a fixed B > 0, the conditioning event has positive probability for every nonempty finite lattice
if the one-site law gives positive mass below every positive action threshold. -/
theorem cap_pos_of_small (ν : Measure E) [IsProbabilityMeasure ν] (s : E → ℝ)
    {B : ℝ} (hB : 0 < B) (hsmall : ∀ a > 0, 0 < ν {x | s x ≤ a}) (n : ℕ) :
    0 < (Measure.pi fun _ : Fin (n+1) => ν) (capEvent s B (n+1)) := by
  let a := B / (n+1 : ℝ)
  let A := {x | s x ≤ a}
  have ha : 0 < a := div_pos hB (by positivity)
  have he : Set.univ.pi (fun _ : Fin (n+1) => A) ⊆ capEvent s B (n+1) := by
    intro x hx
    change ∑ i, s (x i) ≤ B
    calc
      _ ≤ ∑ _i : Fin (n+1), a := Finset.sum_le_sum fun i _ => hx i (Set.mem_univ _)
      _ = B := by simp [a]; field_simp
  apply lt_of_lt_of_le _ (measure_mono he)
  rw [Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (pow_ne_zero _ (hsmall a ha).ne').bot_lt

/-- An almost-sure strictly positive lower bound on each action makes a fixed
total-action cap a null event once the number of sites is large enough. -/
theorem cap_eventually_null (ν : Measure E) [IsProbabilityMeasure ν] (s : E → ℝ)
    {a : ℝ} (ha : 0 < a) (h : ∀ᵐ x ∂ν, a ≤ s x) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n => ν) (capEvent s B n) = 0 := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ha
  filter_upwards [ht.eventually_gt_atTop B] with n hn
  let μ := Measure.pi fun _ : Fin n => ν
  have Hall : ∀ᵐ x ∂μ, ∀ i, a ≤ s (x i) :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae h
  have hnot : ∀ᵐ x ∂μ, x ∉ capEvent s B n := Hall.mono fun x hx hcap => by
    have hc : ∑ i : Fin n, s (x i) ≤ B := hcap
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => hx i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact (not_le_of_gt hn) (hsum.trans hc)
  simpa only [not_notMem, Set.ofPred_mem_eq] using ae_iff.mp hnot

/-- Failure to put mass below every positive threshold makes the cap eventually null. -/
theorem cap_null_of_not_small (ν : Measure E) [IsProbabilityMeasure ν] (s : E → ℝ)
    (h : ¬ ∀ a > 0, 0 < ν {x | s x ≤ a}) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n => ν) (capEvent s B n) = 0 := by
  push Not at h
  obtain ⟨a, ha, hz⟩ := h
  apply cap_eventually_null ν s ha _ B
  apply ae_iff.mpr
  apply measure_mono_null _ (le_bot_iff.mp hz)
  intro x hx
  exact (lt_of_not_ge hx).le
/-- Let A be a decreasing sequence of measurable sets under probability laws Pₙ.
Suppose Pₙ(Aⱼ) tends to one as n increases at fixed j, and tends to zero as j
increases at fixed n. A union of alternating disjoint shells then gives one
measurable event whose probabilities have no limit. -/
theorem exists_oscillating_event (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (A : ℕ → Set E) (hA : ∀ j, MeasurableSet (A j)) (ha : Antitone A)
    (houter : ∀ j, Tendsto (fun n => (P n).real (A j)) atTop (𝓝 1))
    (hinner : ∀ n, Tendsto (fun j => (P n).real (A j)) atTop (𝓝 0)) :
    ∃ S : Set E, MeasurableSet S ∧ ∀ L : ℝ, ¬ Tendsto (fun n => (P n).real S) atTop (𝓝 L) := by
  classical
  have high (j k : ℕ) : ∃ n ≥ k, 7/8 < (P n).real (A j) :=
    ((eventually_ge_atTop k).and ((houter j).eventually (Ioi_mem_nhds (by norm_num : (7/8:ℝ) < 1)))).exists
  have low (n j : ℕ) : ∃ k > j, (P n).real (A k) < 1/8 :=
    ((eventually_gt_atTop j).and ((hinner n).eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/8)))).exists
  choose v hv hhi using high
  choose next hnext hlo using low
  let cut : ℕ → ℕ := Nat.rec 0 (fun k a => next (v a k) a)
  let vol (k : ℕ) := v (cut k) k
  have hc : StrictMono cut := strictMono_nat_of_lt_succ fun k => hnext (vol k) (cut k)
  let shell (k : ℕ) := A (cut k) \ A (cut (k+1))
  have hm (k : ℕ) : (3/4 : ℝ) < (P (vol k)).real (shell k) := by
    rw [show shell k = _ from rfl, measureReal_sdiff (ha (hc.monotone (Nat.le_succ k))) (hA _)]
    linarith [hhi (cut k) k, show (P (vol k)).real (A (cut (k+1))) < 1/8 from hlo _ _]
  have hdis {i j : ℕ} (h : i < j) : Disjoint (shell i) (shell j) :=
    Set.disjoint_left.mpr fun _ hi hj => hi.2 (ha (hc.monotone h) hj.1)
  let S := ⋃ k, shell (2*k)
  have hS : MeasurableSet S := MeasurableSet.iUnion fun _ => (hA _).diff (hA _)
  refine ⟨S, hS, fun L h => ?_⟩
  have highS (k : ℕ) : (3/4 : ℝ) ≤ (P (vol (2*k))).real S :=
    (hm _).le.trans (measureReal_mono (subset_iUnion (fun j => shell (2*j)) k))
  have lowS (k : ℕ) : (P (vol (2*k+1))).real S ≤ 1/4 := by
    have hsub : shell (2*k+1) ⊆ Sᶜ := by
      intro x hx hxS
      obtain ⟨j,hj⟩ := mem_iUnion.mp hxS
      by_cases hjk : j ≤ k
      · exact Set.disjoint_left.mp (hdis (i:=2*j) (j:=2*k+1) (by omega)) hj hx
      · exact Set.disjoint_left.mp (hdis (i:=2*k+1) (j:=2*j) (by omega)) hx hj
    have hbound := (hm (2*k+1)).le.trans (measureReal_mono (μ := P (vol (2*k+1))) hsub)
    rw [probReal_compl_eq_one_sub hS] at hbound
    linarith
  have evenV : Tendsto (fun k => vol (2*k)) atTop atTop :=
    tendsto_atTop_mono (fun k => (show k ≤ 2*k by omega).trans (hv _ _)) tendsto_id
  have oddV : Tendsto (fun k => vol (2*k+1)) atTop atTop :=
    tendsto_atTop_mono (fun k => (show k ≤ 2*k+1 by omega).trans (hv _ _)) tendsto_id
  have a : 3/4 ≤ L := ge_of_tendsto (h.comp evenV) (.of_forall highS)
  have b : L ≤ 1/4 := le_of_tendsto (h.comp oddV) (.of_forall lowS)
  linarith


/-- The first coordinate under the finite product law conditioned on the cap.
The index n denotes a lattice of n+1 sites. -/
noncomputable def firstMarginal (ν : Measure E) [IsProbabilityMeasure ν] (s : E → ℝ)
    (B : ℝ) (n : ℕ) : Measure E :=
  (cond (Measure.pi fun _ : Fin (n+1) => ν) (capEvent s B (n+1))).map (Function.eval 0)

/-- For a measurable nonnegative action and a fixed cap B > 0, suppose the
one-site probability of zero action is zero and every interval [0,a] with a > 0
has positive score probability. A single bounded measurable one-site observable has
no limiting conditioned expectation. Here it is the indicator of a measurable set. -/
theorem atomless_cap_oscillates (ν : Measure E) [IsProbabilityMeasure ν] (s : E → ℝ)
    (hs : Measurable s) (h₀ : ∀ x, 0 ≤ s x) (hz : ν {x | s x = 0} = 0)
    (hsmall : ∀ a > 0, 0 < ν {x | s x ≤ a}) {B : ℝ} (hB : 0 < B) :
    ∃ S : Set E, MeasurableSet S ∧ ∀ L : ℝ, ¬ Tendsto
      (fun n => ∫ x, S.indicator (1 : E → ℝ) x ∂firstMarginal ν s B n) atTop (𝓝 L) := by
  classical
  let μ (n : ℕ) := Measure.pi fun _ : Fin (n+1) => ν
  let C (n : ℕ) := capEvent s B (n+1)
  have hc (n : ℕ) : μ n (C n) ≠ 0 := (cap_pos_of_small ν s hB hsmall n).ne'
  let (n : ℕ) : IsProbabilityMeasure (cond (μ n) (C n)) := cond_isProbabilityMeasure (hc n)
  let P := firstMarginal ν s B
  let (n : ℕ) : IsProbabilityMeasure (P n) := by
    change IsProbabilityMeasure ((cond (μ n) (C n)).map _)
    infer_instance
  let A (j : ℕ) := {x | s x ≤ 1 / ((j : ℝ)+1)}
  have hm j : MeasurableSet (A j) := measurableSet_le hs measurable_const
  have ha : Antitone A := by
    intro j k hjk x hx
    change s x ≤ 1 / ((j : ℝ) + 1)
    exact le_trans hx (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hjk) 1))
  have hzP (n : ℕ) : P n {x | s x = 0} = 0 := by
    change ((cond (μ n) (C n)).map (Function.eval (0 : Fin (n+1)))) {x | s x = 0} = 0
    rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_eq_fun hs measurable_const)]
    apply cond_absolutelyContinuous
    rw [(measurePreserving_eval (fun _ : Fin (n+1) => ν) 0).measure_preimage
      (measurableSet_eq_fun hs measurable_const).nullMeasurableSet]
    exact hz
  have hinter : (⋂ j, A j) ⊆ {x | s x = 0} := by
    intro x hx
    by_contra hn
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (h₀ x) (Ne.symm hn))
    exact hj.not_ge (mem_iInter.mp hx j)
  have hinner (n : ℕ) : Tendsto (fun j => (P n).real (A j)) atTop (𝓝 0) := by
    have H := tendsto_measure_iInter_atTop (μ := P n) (fun j => (hm j).nullMeasurableSet) ha
      ⟨0, measure_ne_top _ _⟩
    rw [measure_mono_null hinter (hzP n)] at H
    simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
  have houter (j : ℕ) : Tendsto (fun n => (P n).real (A j)) atTop (𝓝 1) := by
    let δ : ℝ := 1 / ((j : ℝ)+1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have ht (n : ℕ) : (P n).real (A j)ᶜ ≤ (B/δ) / ((n+1 : ℕ) : ℝ) := by
      change ((cond (μ n) (C n)).map (Function.eval (0 : Fin (n+1)))).real (A j)ᶜ ≤ _
      rw [map_measureReal_apply (measurable_pi_apply _) (hm j).compl]
      have he : (fun x : Fin (n+1) → E => x 0) ⁻¹' (A j)ᶜ = {x | δ < s (x 0)} := by
        ext x
        change (¬ s (x 0) ≤ δ) ↔ δ < s (x 0)
        exact not_le
      rw [he]
      simpa only [div_div, mul_comm δ] using cond_coordinate_tail_le ν hs h₀ hδ (0 : Fin (n+1)) (hc n)
    have hlim : Tendsto (fun n => (P n).real (A j)ᶜ) atTop (𝓝 0) :=
      squeeze_zero (fun n => measureReal_nonneg) ht
        ((tendsto_const_div_atTop_nhds_zero_nat (B/δ)).comp (tendsto_add_atTop_nat 1))
    have hr := tendsto_const_nhds (x := (1:ℝ)) |>.sub hlim
    simpa [probReal_compl_eq_one_sub (hm j)] using hr
  obtain ⟨S, hS, hbad⟩ := exists_oscillating_event P A hm ha houter hinner
  exact ⟨S, hS, by simpa only [integral_indicator_one hS] using hbad⟩

/-- Independent-site comparison with the minima discussed in Ai:2024cnp, L233. -/
def finiteActionRecord : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_214.finiteAction_probability_zero"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 233, lineEnd := 233 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Fixed-cap comparison with the order of operations discussed in Ai:2024cnp, L238. -/
def fixedCapRecord : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_214.atomless_cap_oscillates"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 238, lineEnd := 238 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_214
