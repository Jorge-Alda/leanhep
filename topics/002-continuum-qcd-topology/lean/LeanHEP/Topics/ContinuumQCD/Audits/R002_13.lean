/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_13
import LeanHEP.Topics.ContinuumQCD.Audits.R002_03
import LeanHEP.Topics.ContinuumQCD.Audits.R002_11

/-!
# An affine reflection law on a two-site-per-axis torus

Consider the real part of a diagonal link entry at the origin. Subtracting
its reflected value produces an odd charge. On a concrete reflection orbit
the charge takes the values −2 and 2. Adding 2 to the charge then tests the
nonzero offset in the affine first-moment formula.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_13

open YM (Axis Signed)
open YM.Lattice (Site pull affine step)
open YM.QCD (su)
open YM.QCD.Lat (Grid)
open R002_03 (positivePairedRegulator positive_paired_regulator_witness)
open R002_11 (linkEntryCharge suDiagNeg)
open Extensions.T002_11 (chargeInsertion)
open Extensions.T002_12 (firstMoment)
open Extensions.T002_13

/-- Assign the diagonal matrix to links starting in the slice with coordinate zero. -/
noncomputable def sliceConfiguration : Grid 2 :=
  fun e => if e.1 0 = 0 then suDiagNeg else 1

/-- The selected link has entry −1, while its reflected partner has entry 1. -/
theorem reflected_link_values :
    linkEntryCharge sliceConfiguration = -1 ∧
    linkEntryCharge (pull (Signed.mirror 0) 0 sliceConfiguration) = 1 := by
  have hback : pull (Signed.mirror 0) 0 sliceConfiguration ((0 : Site 2), (0 : Axis)) = 1 := by
    change ((YM.Lattice.posDir 0).rotate (Signed.mirror 0)).read sliceConfiguration
      (affine (Signed.mirror 0) 0 (0 : Site 2)) = 1
    rw [show (YM.Lattice.posDir 0).rotate (Signed.mirror 0) = YM.Lattice.negDir 0 from rfl,
      YM.Lattice.Step.neg_read]
    have hne : (-1 : YM.Lattice.Per 2) ≠ 0 := by decide
    simp [affine, sliceConfiguration, step, hne]
  constructor
  · change (su.mat suDiagNeg 0 0).re = -1
    change (-1 : ℂ).re = -1
    norm_num
  · change (su.mat (pull (Signed.mirror 0) 0 sliceConfiguration (0, 0)) 0 0).re = 1
    rw [hback]
    change ((1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0).re = 1
    simp

/-- For the paired massive regulator at unit coupling, the odd charge has vanishing
raw and normalized moments. Adding 2 gives a nonconstant charge of mean 2. -/
theorem reflected_affine_witness :
    let R := positivePairedRegulator
    let s := Signed.mirror 0
    let D := linkEntryCharge - pullCharge s 0 linkEntryCharge
    let Q := ContinuousMap.const (Grid 2) (2 : ℝ) + D
    R.Z ≠ 0 ∧ D sliceConfiguration = -2 ∧ D (pull s 0 sliceConfiguration) = 2 ∧
      R.raw (chargeInsertion D) = 0 ∧ firstMoment R D = 0 ∧
      (∀ U, Q (pull s 0 U) = -Q U + 4) ∧ firstMoment R Q = 2 := by
  intro R s D Q
  obtain ⟨hodd, hraw, hmean⟩ :=
    mirror_antisymmetrized_charge_firstMoment_zero R (0 : Axis) linkEntryCharge
  have hD : D sliceConfiguration = -2 := by
    simp only [D, s, ContinuousMap.sub_apply, pullCharge_apply]
    rw [reflected_link_values.1, reflected_link_values.2]
    norm_num
  have hpos : 0 < R.Z.re := positive_paired_regulator_witness.2.2.2.2.2
  have hZ : R.Z ≠ 0 := fun h => by simp [h] at hpos
  have haff (U : Grid 2) : Q (pull s 0 U) = -Q U + 4 := by
    change 2 + D (pull s 0 U) = -(2 + D U) + 4
    rw [show D (pull s 0 U) = -D U from hodd U]
    ring
  refine ⟨hZ, hD, ?_, hraw, hmean, haff, ?_⟩
  · rw [show D (pull s 0 sliceConfiguration) = -D sliceConfiguration from hodd _, hD]
    norm_num
  · have hm := firstMoment_of_affine R s 0 Q (-1) 4 (by norm_num)
        (Filter.Eventually.of_forall fun U _ => by simpa using haff U)
    convert hm.2.1 hZ using 1
    norm_num

def reviewSources : LeanProvenance where
  localDecl := ``reflected_affine_witness
  sources := [
    { moduleName := `YM.Space.Index, declaration := ``YM.Axis },
    { moduleName := `YM.Space.Index, declaration := ``YM.Signed.mirror },
    { moduleName := `YM.Space.Index, declaration := ``YM.Signed.act_zero },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Per },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Site },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.step },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.pull },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.affine },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.posDir },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.negDir },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.Step.rotate },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.Step.read },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.Step.neg_read },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.raw },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_13
