/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_03

/-!
# R002-03: Certification witness for T002-03 (flavor determinant pairing)

Audits `LeanHEP.Topics.ContinuumQCD.FlavorPairing` (`T002_03.lean`):
1. `positive_paired_regulator_witness`: constructs a concrete six-flavor regulator
   `R : Regulator 2 6` at `β = 1`, `t = 0` with three distinct strictly positive bare mass
   pairs `(1, 2, 3)` satisfying the `Fin 3 × Fin 2 ≃ Flavor 6` pairing hypothesis, proves
   pointwise strict positivity `0 < R.gaugeRate U` for every `U : Grid 2` (combining
   `FlavorPairing.gaugeRate_sign` with `YM.QCD.Lat.det_strict`), and proves `0 < R.Z.re` (confirming
   non-vacuity and showing `FlavorPairing.partition_re_nonneg` is realized strictly).
2. `negative_paired_regulator_witness`: constructs a concrete six-flavor regulator
   `R : Regulator 2 6` at `β = 1`, `t = 0` with three distinct strictly negative bare mass
   pairs `(-1, -2, -3)` (outside the `0 ≤ m` regime of `YM.QCD.Lat.det_sign`) and applies
   `FlavorPairing.gaugeRate_sign` and `FlavorPairing.partition_re_nonneg` to obtain `∀ U, 0 ≤ R.gaugeRate U`
   and `0 ≤ R.Z.re`.
3. `paired_vs_unpaired_abstract_sign_separation`: verifies the abstract boundary between
   `pairEquiv`-paired six-tuples (nonnegative product, zero locus characterized by and realized at a
   vanishing representative) and unpaired six-tuples (`FlavorPairing.exists_negative_real_product`).

- **Reviewed Task:** `T002-03`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_03

open MeasureTheory Set
open YM.Lattice (Side)
open YM.Massive (Regulator)
open YM.QCD (Flavor su)
open YM.QCD.Lat (Grid bareD det_strict)
open YM.Wilson (prior)
open LeanHEP.Topics.ContinuumQCD.FlavorPairing
open scoped BigOperators

/-- Explicit pairing bijection `Fin 3 × Fin 2 ≃ Flavor 6` grouping flavors into the three
adjacent pairs `(0, 1)`, `(2, 3)`, `(4, 5)`. -/
def pairEquiv : Fin 3 × Fin 2 ≃ Flavor 6 :=
  finProdFinEquiv

/-- Concrete six-flavor regulator on `Grid 2` with `β = 1`, `t = 0`, and three distinct
positive bare mass pairs `1, 2, 3`. -/
def positivePairedRegulator : Regulator 2 6 where
  β := 1
  t := 0
  m := ![1, 1, 2, 2, 3, 3]

/-- Concrete six-flavor regulator on `Grid 2` with `β = 1`, `t = 0`, and three distinct
negative bare mass pairs `-1, -2, -3`. -/
def negativePairedRegulator : Regulator 2 6 where
  β := 1
  t := 0
  m := ![-1, -1, -2, -2, -3, -3]

theorem positivePairedRegulator_paired :
    ∀ j : Fin 3,
      positivePairedRegulator.m (pairEquiv (j, 0)) =
        positivePairedRegulator.m (pairEquiv (j, 1)) := by
  intro j
  fin_cases j <;> rfl

theorem negativePairedRegulator_paired :
    ∀ j : Fin 3,
      negativePairedRegulator.m (pairEquiv (j, 0)) =
        negativePairedRegulator.m (pairEquiv (j, 1)) := by
  intro j
  fin_cases j <;> rfl

/-- Non-vacuity and strict-positivity witness for `T002-03`: `positivePairedRegulator` has
three pairwise distinct positive pair masses satisfying the pairing hypothesis, yields
`0 < R.gaugeRate U` at every `U : Grid 2`, and has strictly positive `0 < R.Z.re`. -/
theorem positive_paired_regulator_witness :
    let R := positivePairedRegulator
    (∀ j : Fin 3, R.m (pairEquiv (j, 0)) = R.m (pairEquiv (j, 1))) ∧
    R.m (pairEquiv (0, 0)) ≠ R.m (pairEquiv (1, 0)) ∧
    R.m (pairEquiv (1, 0)) ≠ R.m (pairEquiv (2, 0)) ∧
    R.m (pairEquiv (0, 0)) ≠ R.m (pairEquiv (2, 0)) ∧
    (∀ U : Grid 2, 0 < R.gaugeRate U) ∧
    0 < R.Z.re := by
  intro R
  have hpaired : ∀ j : Fin 3, R.m (pairEquiv (j, 0)) = R.m (pairEquiv (j, 1)) :=
    positivePairedRegulator_paired
  have hm_pos : ∀ j : Fin 3, 0 < R.m (pairEquiv (j, 0)) := by
    intro j
    fin_cases j <;> norm_num [R, positivePairedRegulator, pairEquiv, finProdFinEquiv]
  have hrate_pos : ∀ U : Grid 2, 0 < R.gaugeRate U := by
    intro U
    rcases gaugeRate_sign R pairEquiv hpaired U with ⟨hnonneg, hzero_iff⟩
    have hne : R.gaugeRate U ≠ 0 := by
      intro hz
      rcases hzero_iff.mp hz with ⟨j, hj⟩
      have hpos : 0 < factor R U (pairEquiv (j, 0)) :=
        det_strict R.t U (hm_pos j)
      linarith
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  have hZ_pos : 0 < R.Z.re := by
    rw [R.partition, Complex.ofReal_re]
    have hint : Integrable R.gaugeRate (prior su 2) :=
      R.continuous_gaugeRate.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine (integral_pos_iff_support_of_nonneg (fun U => (hrate_pos U).le) hint).mpr ?_
    have hsupp : Function.support R.gaugeRate = univ :=
      Set.eq_univ_of_forall fun U => (hrate_pos U).ne'
    simp [hsupp]
  refine ⟨hpaired, ?_, ?_, ?_, hrate_pos, hZ_pos⟩ <;>
    norm_num [R, positivePairedRegulator, pairEquiv, finProdFinEquiv]

/-- Negative-mass witness for `T002-03`: `negativePairedRegulator` has all six bare masses
strictly negative (outside `YM.QCD.Lat.det_sign`), yet pairing still yields `0 ≤ R.gaugeRate U` for
every `U : Grid 2` and `0 ≤ R.Z.re` via `FlavorPairing.gaugeRate_sign` and
`FlavorPairing.partition_re_nonneg`. -/
theorem negative_paired_regulator_witness :
    let R := negativePairedRegulator
    (∀ j : Fin 3, R.m (pairEquiv (j, 0)) = R.m (pairEquiv (j, 1))) ∧
    (∀ i : Flavor 6, R.m i < 0) ∧
    (∀ U : Grid 2, 0 ≤ R.gaugeRate U) ∧
    0 ≤ R.Z.re := by
  intro R
  have hpaired := negativePairedRegulator_paired
  have hm_neg : ∀ i : Flavor 6, R.m i < 0 := by
    intro i
    fin_cases i <;> norm_num [R, negativePairedRegulator]
  exact ⟨hpaired, hm_neg,
    fun U => (gaugeRate_sign R pairEquiv hpaired U).1,
    partition_re_nonneg R pairEquiv hpaired⟩

/-- Abstract boundary check complementing `FlavorPairing.exists_negative_real_product`:
`pairEquiv`-paired six-tuples in `Fin 6 → ℝ` have nonnegative product, vanish iff a pair
representative vanishes, and realize the zero boundary, whereas unpaired six-tuples can
have strictly negative product. -/
theorem paired_vs_unpaired_abstract_sign_separation :
    (∀ f : Fin 6 → ℝ,
      (∀ j : Fin 3, f (pairEquiv (j, 0)) = f (pairEquiv (j, 1))) →
      0 ≤ (∏ i : Fin 6, f i) ∧
        ((∏ i : Fin 6, f i) = 0 ↔ ∃ j : Fin 3, f (pairEquiv (j, 0)) = 0)) ∧
    (∃ f : Fin 6 → ℝ,
      (∀ j : Fin 3, f (pairEquiv (j, 0)) = f (pairEquiv (j, 1))) ∧
      (∏ i : Fin 6, f i) = 0) ∧
    (∃ f : Fin 6 → ℝ, (∏ i : Fin 6, f i) < 0) := by
  refine ⟨?_, ?_, exists_negative_real_product⟩
  · intro f hf
    have hsq : (∏ i : Fin 6, f i) = (∏ j : Fin 3, f (pairEquiv (j, 0))) ^ 2 := by
      calc
        (∏ i : Fin 6, f i) = ∏ p : Fin 3 × Fin 2, f (pairEquiv p) :=
          (pairEquiv.prod_comp f).symm
        _ = ∏ j : Fin 3, (f (pairEquiv (j, 0))) ^ 2 := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fin.prod_univ_two, pow_two, hf j]
        _ = (∏ j : Fin 3, f (pairEquiv (j, 0))) ^ 2 := Finset.prod_pow _ _ _
    rw [hsq]
    exact ⟨sq_nonneg _, by simp [Finset.prod_eq_zero_iff]⟩
  · refine ⟨![0, 0, 1, 1, 2, 2], ?_, ?_⟩
    · intro j
      fin_cases j <;> rfl
    · simp [Fin.prod_univ_six]

def reviewSources : LeanProvenance where
  localDecl := ``positive_paired_regulator_witness
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.continuous_gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.bareD },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.det_strict },
    { moduleName := `YM.QCD.Matter, declaration := ``YM.QCD.Flavor },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_03
