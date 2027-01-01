/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_21
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_28

/-!
# Concrete six-flavor excision and boundary-sector witness for `T002-28`

At side two, unit gauge coupling, seam `0`, and six pairwise distinct positive
bare masses `1, 2, 3, 4, 5, 6`, the finite regulator `distinctPositiveRegulator`
together with volume `V = 2` satisfies the hypotheses of
`T002_28.exists_excised_charge_pos_curvature`, with nonnegative gauge rate
(`0 ≤ R.gaugeRate U`) and positive real partition function (`0 < R.Z.re`).
At volume `V = 2`, the constructed excised charge achieves real curvature
`p (1 − p) / 2` in `(0, 1 / 8]` at zero real tilt (with
`p = sectorMass R {U | Q U = 1} ∈ (0, 1)`).
Separately, for `distinctPositiveRegulator` (where `R.Z ≠ 0`) and `V = 2`, the
empty and full sectors satisfy `sectorMass = 0` and `1`, and both give zero
curvature at zero real tilt under `T002_28.indicator_curvature`.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_28

open MeasureTheory Set
open YM.QCD (Flavor su)
open YM.QCD.Lat (Grid)
open YM.Wilson (prior)
open YM.Massive (Regulator)
open Extensions.T002_16 (IsBoundedMeasurable measVacuumEnergyDensity)
open Extensions.T002_21 (gaugeRate_nonneg_of_nonneg partition_re_pos_of_nonneg)
open Extensions.T002_28

/-- Concrete six-flavor regulator on side `2` with coupling `β = 1`, seam `0`,
and pairwise distinct positive bare masses `1, 2, 3, 4, 5, 6`. -/
def distinctPositiveRegulator : Regulator 2 6 :=
  ⟨1, 0, fun i => (i.val : ℝ) + 1⟩

lemma distinctPositiveRegulator_masses_pos (i : Flavor 6) :
    0 < distinctPositiveRegulator.m i := by
  change 0 < (i.val : ℝ) + 1
  positivity

lemma distinctPositiveRegulator_masses_nonneg (i : Flavor 6) :
    0 ≤ distinctPositiveRegulator.m i :=
  (distinctPositiveRegulator_masses_pos i).le

/-- Non-vacuity and non-degeneracy witness for `T002_28.exists_excised_charge_pos_curvature`
at `distinctPositiveRegulator` and `V = 2`, including the binary upper bound `≤ 1 / 8`. -/
theorem excised_charge_concrete_witness :
    let R := distinctPositiveRegulator
    Function.Injective R.m ∧
    (∀ U : Grid 2, 0 ≤ R.gaugeRate U) ∧
    0 < R.Z.re ∧
    ∃ D : Set (Grid 2), IsOpen D ∧ IsClosed Dᶜ ∧ Dᶜ.Nonempty ∧ ¬ IsPreconnected D ∧
      ∃ q : C(↥D, ℤ), (∃ x, q x = 0) ∧ (∃ x, q x = 1) ∧
        ∃ Q : Grid 2 → ℝ, IsBoundedMeasurable Q ∧ ¬ Continuous Q ∧
          (∀ x : D, Q x.val = (q x : ℝ)) ∧ (∀ U ∉ D, Q U = 0) ∧
          (∀ U, Q U = 0 ∨ Q U = 1) ∧
          ∃ p : ℝ, p = sectorMass R {U | Q U = 1} ∧ 0 < p ∧ p < 1 ∧
            iteratedDeriv 2 (measVacuumEnergyDensity R Q 2) 0 = ((p * (1 - p) / 2 : ℝ) : ℂ) ∧
            0 < (iteratedDeriv 2 (measVacuumEnergyDensity R Q 2) 0).re ∧
            (iteratedDeriv 2 (measVacuumEnergyDensity R Q 2) 0).re ≤ 1 / 8 := by
  intro R
  have hgr : ∀ U : Grid 2, 0 ≤ R.gaugeRate U :=
    gaugeRate_nonneg_of_nonneg R distinctPositiveRegulator_masses_nonneg
  have hZpos : 0 < R.Z.re :=
    (partition_re_pos_of_nonneg R distinctPositiveRegulator_masses_nonneg).1
  have hinj : Function.Injective R.m := by
    intro i j hij
    change (i.val : ℝ) + 1 = (j.val : ℝ) + 1 at hij
    apply Fin.ext
    have h : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact_mod_cast h
  obtain ⟨D, hDopen, hDclosed, hDne, hDdisc, q, hq0, hq1, Q, hQbm, hQnc, hQext, hQzero,
      hQbin, p, hp_eq, hp0, hp1, hcurv, hcurv_pos⟩ :=
    exists_excised_charge_pos_curvature R 2 hgr hZpos (by norm_num)
  refine ⟨hinj, hgr, hZpos, D, hDopen, hDclosed, hDne, hDdisc, q, hq0, hq1, Q, hQbm, hQnc,
    hQext, hQzero, hQbin, p, hp_eq, hp0, hp1, hcurv, hcurv_pos, ?_⟩
  rw [hcurv, Complex.ofReal_re]
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- Boundary checks of `T002_28.indicator_curvature` at `distinctPositiveRegulator`
(where `R.Z ≠ 0`) and `V = 2`: the empty and full sectors have `sectorMass` `0` and `1`,
and both produce zero curvature at zero tilt. -/
theorem indicator_curvature_boundary_cases :
    let R := distinctPositiveRegulator
    sectorMass R ∅ = 0 ∧
    sectorMass R Set.univ = 1 ∧
    iteratedDeriv 2 (measVacuumEnergyDensity R ((∅ : Set (Grid 2)).indicator (fun _ => (1 : ℝ))) 2) 0 = 0 ∧
    iteratedDeriv 2 (measVacuumEnergyDensity R ((Set.univ : Set (Grid 2)).indicator (fun _ => (1 : ℝ))) 2) 0 = 0 := by
  intro R
  have hZpos : 0 < R.Z.re :=
    (partition_re_pos_of_nonneg R distinctPositiveRegulator_masses_nonneg).1
  have hZne : R.Z ≠ 0 := fun h => hZpos.ne' (by rw [h, Complex.zero_re])
  have hempty : sectorMass R ∅ = 0 := by
    simp [sectorMass]
  have huniv : sectorMass R Set.univ = 1 := by
    unfold sectorMass
    rw [Measure.restrict_univ]
    have htotal : (∫ U : Grid 2, R.gaugeRate U ∂prior su 2) = R.Z.re := by
      rw [R.partition, Complex.ofReal_re]
    rw [htotal, div_self hZpos.ne']
  refine ⟨hempty, huniv, ?_, ?_⟩
  · rw [indicator_curvature R ∅ MeasurableSet.empty 2 hZne (by norm_num), hempty]
    norm_num
  · rw [indicator_curvature R Set.univ MeasurableSet.univ 2 hZne (by norm_num), huniv]
    norm_num

def reviewSources : LeanProvenance where
  localDecl := ``excised_charge_concrete_witness
  sources := [
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition }
  ]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_28
