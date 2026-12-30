/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Audits.R002_03
import LeanHEP.Topics.ContinuumQCD.Audits.R002_11
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_12

/-!
# Curvature for two charges on the same six-flavor regulator

At unit coupling the regulator with paired masses 1, 2 and 3 has positive
density at the identity and diagonal configurations used below. Their
link-entry charges differ, so the centered second moment is strictly positive.
A constant charge on the same regulator tests the subtraction of the squared mean.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_12

open YM.QCD (su)
open YM.QCD.Lat (Grid)
open R002_03 (positivePairedRegulator positive_paired_regulator_witness)
open R002_11 (linkEntryCharge suDiagNeg)
open Extensions.T002_12

/-- At every positive volume the link-entry charge has strictly positive real curvature. -/
theorem linkEntry_curvature_pos (V : ℝ) (hV : 0 < V) :
    0 < (iteratedDeriv 2 (vacuumEnergyDensity positivePairedRegulator linkEntryCharge V) 0).re := by
  let R := positivePairedRegulator
  let Q := linkEntryCharge
  let κ := iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0
  obtain ⟨_, _, _, _, hrate, hZ⟩ := positive_paired_regulator_witness
  have hnonneg : ∀ U : Grid 2, 0 ≤ R.gaugeRate U := fun U => (hrate U).le
  obtain ⟨him, hre⟩ := curvature_re_nonneg_of_nonneg_gaugeRate R Q V hnonneg hZ hV
  change 0 < κ.re
  refine lt_of_le_of_ne hre ?_
  intro hzero
  have hκ : κ = 0 := Complex.ext hzero.symm him
  have hconst := (curvature_eq_zero_iff_of_nonneg_gaugeRate R Q V hnonneg hZ hV).mp hκ
  have hidentity := hconst (fun _ => (1 : su.El)) (hrate _).ne'
  have hdiagonal := hconst (fun _ => suDiagNeg) (hrate _).ne'
  have heq := hidentity.trans hdiagonal.symm
  change ((1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0).re = (su.mat suDiagNeg 0 0).re at heq
  simp [suDiagNeg, YM.Gauge.mat] at heq
  change (1 : ℝ) = -1 at heq
  norm_num at heq

/-- The constant charge 2 at unit volume has second moment 4 and curvature 0. -/
theorem constantCharge_curvature :
    let R := positivePairedRegulator
    let Q : C(Grid 2, ℝ) := ContinuousMap.const _ 2
    secondMoment R Q = 4 ∧
      HasDerivAt (vacuumEnergyDensity R Q 1) (-(Complex.I * 2)) 0 ∧
      iteratedDeriv 2 (vacuumEnergyDensity R Q 1) 0 = 0 := by
  intro R Q
  obtain ⟨_, _, _, _, _, hpos⟩ := positive_paired_regulator_witness
  have hZ : R.Z ≠ 0 := by
    intro hz
    change 0 < R.Z.re at hpos
    simp [hz] at hpos
  obtain ⟨_, hm₂, hd, _, hκ⟩ := vacuumEnergyDensity_const_charge R 2 1 hZ zero_lt_one
  refine ⟨hm₂.trans ?_, by simpa using hd, hκ⟩
  norm_num

def reviewSources : LeanProvenance where
  localDecl := ``linkEntry_curvature_pos
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_12
