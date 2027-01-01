/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_214
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# R001-214. Concrete regime witnesses for independent-site finite-action conditioning

We instantiate all three regimes of `T001_214` on concrete probability laws:
1. The fair two-point Bernoulli one-site law (`fairBool`, `s false = 0`, `s true = 1`) where
   infinite-volume finite action has probability `0`, the unconditioned expectation of `s (x 0)`
   is `1 / 2` at every positive volume `1 + n`, and the capped expectation converges to `0` as
   `n → ∞` for every fixed `B ≥ 0`.
2. The uniform law on `(0, 1]` with `s x = |x|`, where `ν {s = 0} = 0` and
   `∀ a > 0, 0 < ν {s ≤ a}`, so `atomless_cap_oscillates` yields an oscillating measurable
   one-site indicator for every `B > 0`, whereas at `B = 0` the cap has measure `0` at every
   positive volume `n + 1` and `firstMarginal` collapses to the zero measure (with every
   indicator integral identically `0`, showing `0 < B` cannot be weakened to `0 ≤ B`).
3. A unit-action Dirac law (`ν = dirac 1`, `s x = |x|`) where the cap has measure `1` at `n = 0`
   (for `B ≥ 0`) and eventually measure `0` for `n → ∞`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_214

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators ENNReal
open LeanHEP.Topics.StrongCP.Extensions.T001_214

noncomputable section

/-- Two-point fair Bernoulli law on `Bool`. -/
def fairBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure fairBool where
  measure_univ := by
    simp only [fairBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
      mul_one, one_div]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- One-site action on `Bool`: `0` on `false`, `1` on `true`. -/
def boolAction (b : Bool) : ℝ := if b then 1 else 0

lemma fairBool_zero_mass : fairBool {b | boolAction b = 0} = 1 / 2 := by
  have hset : {b : Bool | boolAction b = 0} = {false} := by
    ext b; cases b <;> simp [boolAction]
  rw [hset]
  simp [fairBool, Measure.dirac_apply' _ (MeasurableSet.singleton false)]

lemma fairBool_pos_mass : 0 < fairBool {b | 0 < boolAction b} := by
  have hset : {b : Bool | 0 < boolAction b} = {true} := by
    ext b; cases b <;> simp [boolAction]
  rw [hset]
  simp [fairBool, Measure.dirac_apply' _ (MeasurableSet.singleton true)]

/-- On the fair two-point law, finite total action has infinite-product probability `0`,
the unconditioned expectation of `boolAction (x 0)` is `1 / 2` at every volume `1 + n`,
and for every cap `B ≥ 0` its conditioned expectation converges to `0`. -/
theorem bernoulli_positive_atom_witness {B : ℝ} (hB : 0 ≤ B) :
    Measure.infinitePi (fun _ : ℕ => fairBool)
      {x | Summable (fun i => boolAction (x i))} = 0 ∧
    (∀ n : ℕ,
      (∫ x, boolAction (firstBlock 1 n x 0) ∂(Measure.pi fun _ : Fin (1 + n) => fairBool)) =
        1 / 2) ∧
    Tendsto
      (fun n => ∫ x, boolAction (firstBlock 1 n x 0)
        ∂(cond (Measure.pi fun _ : Fin (1 + n) => fairBool) (capEvent boolAction B (1 + n))))
      atTop (𝓝 0) := by
  have hs : Measurable boolAction := measurable_of_finite _
  have h₀ : ∀ b, 0 ≤ boolAction b := fun b => by cases b <;> norm_num [boolAction]
  have hq : fairBool {b | boolAction b = 0} ≠ 0 := by
    rw [fairBool_zero_mass]; norm_num
  have hf : Measurable (fun y : Fin 1 → Bool => boolAction (y 0)) :=
    hs.comp (measurable_pi_apply 0)
  have hM : ∀ y : Fin 1 → Bool, ‖boolAction (y 0)‖ ≤ (1 : ℝ) := fun y => by
    cases y 0 <;> norm_num [boolAction]
  refine ⟨finiteAction_probability_zero fairBool boolAction hs h₀ fairBool_pos_mass, ?_, ?_⟩
  · intro n
    rw [unconditioned_local_expectation fairBool 1 n hf]
    have hpe : MeasurePreserving (Function.eval (0 : Fin 1))
        (Measure.pi fun _ : Fin 1 => fairBool) fairBool :=
      measurePreserving_eval (fun _ : Fin 1 => fairBool) 0
    change (∫ y, boolAction (Function.eval 0 y) ∂(Measure.pi fun _ : Fin 1 => fairBool)) = 1 / 2
    rw [← integral_map hpe.aemeasurable hs.aestronglyMeasurable, hpe.map_eq]
    have hba : boolAction = ({true} : Set Bool).indicator (1 : Bool → ℝ) := by
      ext b; cases b <;> simp [boolAction]
    rw [hba, integral_indicator_one (MeasurableSet.singleton true)]
    simp [Measure.real, fairBool, Measure.dirac_apply' _ (MeasurableSet.singleton true)]
  · have hlim := tendsto_capped_local_expectation fairBool hs h₀ hq hB 1 hf 1 hM
    have hzero : (∫ y, boolAction (y 0)
        ∂(Measure.pi fun _ : Fin 1 => cond fairBool {u | boolAction u = 0})) = 0 := by
      have : IsProbabilityMeasure (cond fairBool {u | boolAction u = 0}) :=
        cond_isProbabilityMeasure hq
      have hpe := measurePreserving_eval (fun _ : Fin 1 => cond fairBool {u | boolAction u = 0}) 0
      change (∫ y, boolAction (Function.eval 0 y)
        ∂(Measure.pi fun _ : Fin 1 => cond fairBool {u | boolAction u = 0})) = 0
      rw [← integral_map hpe.aemeasurable hs.aestronglyMeasurable, hpe.map_eq]
      have hcond : cond fairBool {u | boolAction u = 0} = Measure.dirac false := by
        have hset : {u : Bool | boolAction u = 0} = {false} := by
          ext b; cases b <;> simp [boolAction]
        rw [hset]
        ext A hA
        rw [cond_apply (MeasurableSet.singleton false)]
        have hmass : fairBool {false} = 1 / 2 := by
          rw [← hset]; exact fairBool_zero_mass
        rw [hmass]
        by_cases hmem : false ∈ A
        · have hinter : ({false} : Set Bool) ∩ A = {false} := by
            ext b; simp only [mem_inter_iff, mem_singleton_iff]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hmem⟩⟩
          rw [hinter, hmass, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
            Measure.dirac_apply' _ hA, indicator_of_mem hmem, Pi.one_apply]
        · have hinter : ({false} : Set Bool) ∩ A = ∅ := by
            ext b; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
            rintro rfl; exact hmem
          rw [hinter, measure_empty, mul_zero, Measure.dirac_apply' _ hA, indicator_of_notMem hmem]
      rw [hcond, integral_dirac]
      simp [boolAction]
    simpa only [hzero] using hlim

/-- Uniform probability measure on `(0, 1]` as a restriction of Lebesgue measure. -/
def uniformUnit : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure uniformUnit where
  measure_univ := by
    simp [uniformUnit, Real.volume_Ioc]

/-- On `uniformUnit` with `s x = |x|`, every `B > 0` admits an oscillating measurable one-site
indicator via `atomless_cap_oscillates`, whereas at `B = 0` (via nullity of `capEvent abs 0 (n + 1)`
at every positive volume `n + 1`), for every `n : ℕ` and `S : Set ℝ`,
`firstMarginal uniformUnit abs 0 n = 0` and the indicator integral of `S` against
`firstMarginal uniformUnit abs 0 n` is `0`. -/
theorem uniform_atomless_and_zero_cap_boundary :
    (∀ B : ℝ, 0 < B →
      ∃ S : Set ℝ, MeasurableSet S ∧ ∀ L : ℝ, ¬ Tendsto
        (fun n => ∫ x, S.indicator (1 : ℝ → ℝ) x ∂firstMarginal uniformUnit abs B n)
        atTop (𝓝 L)) ∧
    (∀ (n : ℕ) (S : Set ℝ),
      firstMarginal uniformUnit abs 0 n = 0 ∧
      (∫ x, S.indicator (1 : ℝ → ℝ) x ∂firstMarginal uniformUnit abs 0 n) = 0) := by
  have hs : Measurable (abs : ℝ → ℝ) := continuous_abs.measurable
  have h₀ : ∀ x : ℝ, 0 ≤ |x| := abs_nonneg
  have hz : uniformUnit {x : ℝ | |x| = 0} = 0 := by
    have hset : {x : ℝ | |x| = 0} = {0} := by ext x; simp
    rw [hset, uniformUnit, Measure.restrict_apply (MeasurableSet.singleton 0)]
    exact measure_mono_null inter_subset_left Real.volume_singleton
  have hsmall : ∀ a > 0, 0 < uniformUnit {x : ℝ | |x| ≤ a} := by
    intro a ha
    rw [uniformUnit, Measure.restrict_apply (measurableSet_le hs measurable_const)]
    have hsub : Set.Ioc (0 : ℝ) (min a 1) ⊆ {x : ℝ | |x| ≤ a} ∩ Set.Ioc 0 1 := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hxa : x ≤ a := hx.2.trans (min_le_left _ _)
      have hx1 : x ≤ 1 := hx.2.trans (min_le_right _ _)
      exact ⟨by change |x| ≤ a; rw [abs_of_pos hx0]; exact hxa, hx0, hx1⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr (lt_min ha zero_lt_one)
  refine ⟨fun B hB => atomless_cap_oscillates uniformUnit abs hs h₀ hz hsmall hB, fun n S => ?_⟩
  have hcap0 : (Measure.pi fun _ : Fin (n + 1) => uniformUnit) (capEvent abs 0 (n + 1)) = 0 := by
    have hsub : capEvent abs 0 (n + 1) ⊆ (fun x : Fin (n + 1) → ℝ => x 0) ⁻¹' {x : ℝ | |x| = 0} := by
      intro x hx
      have hsum : ∑ i : Fin (n + 1), |x i| ≤ 0 := hx
      have hle : |x 0| ≤ ∑ i : Fin (n + 1), |x i| :=
        Finset.single_le_sum (fun i _ => abs_nonneg (x i)) (Finset.mem_univ 0)
      exact le_antisymm (hle.trans hsum) (abs_nonneg _)
    refine measure_mono_null hsub ?_
    rw [(measurePreserving_eval (fun _ : Fin (n + 1) => uniformUnit) 0).measure_preimage
      (measurableSet_eq_fun hs measurable_const).nullMeasurableSet]
    exact hz
  have hfm : firstMarginal uniformUnit abs 0 n = 0 := by
    have hres : (Measure.pi fun _ : Fin (n + 1) => uniformUnit).restrict (capEvent abs 0 (n + 1)) = 0 :=
      Measure.restrict_eq_zero.mpr hcap0
    simp [firstMarginal, ProbabilityTheory.cond, hres]
  exact ⟨hfm, by simp [hfm]⟩

/-- For `ν = dirac 1`, `s x = |x|`, and `B ≥ 0`, the cap is eventually null as `n → ∞`,
while at `n = 0` the empty-sum cap has measure `1`. -/
theorem dirac_gap_witness (B : ℝ) (hB : 0 ≤ B) :
    (∀ᶠ n : ℕ in atTop,
      (Measure.pi fun _ : Fin n => (Measure.dirac (1 : ℝ))) (capEvent abs B n) = 0) ∧
    (Measure.pi fun _ : Fin 0 => (Measure.dirac (1 : ℝ))) (capEvent abs B 0) = 1 := by
  have hnot : ¬ ∀ a > 0, 0 < (Measure.dirac (1 : ℝ)) {x : ℝ | |x| ≤ a} := by
    push Not
    refine ⟨1 / 2, by norm_num, ?_⟩
    rw [nonpos_iff_eq_zero,
      Measure.dirac_apply' _ (measurableSet_le continuous_abs.measurable measurable_const)]
    have hnotmem : (1 : ℝ) ∉ {x : ℝ | |x| ≤ (1 / 2 : ℝ)} := by norm_num
    rw [indicator_of_notMem hnotmem]
  refine ⟨cap_null_of_not_small (Measure.dirac (1 : ℝ)) abs hnot B, ?_⟩
  have huniv : capEvent (abs : ℝ → ℝ) B 0 = Set.univ := by
    ext x; simp [capEvent, hB]
  rw [huniv, measure_univ]

end

end LeanHEP.Topics.StrongCP.Audits.R001_214
