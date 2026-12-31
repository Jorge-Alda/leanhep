/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_15
import LeanHEP.Topics.ContinuumQCD.Audits.R002_03
import LeanHEP.Topics.ContinuumQCD.Audits.R002_11

/-!
# Integer-valued charges on the full finite lattice

The real part of a link entry takes every value between its values on two
constant configurations. For the positive paired regulator at constant charge −1,
both endpoints of the central phase interval give the same principal logarithm.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_15

open YM.QCD.Lat (Grid)
open R002_03 (positivePairedRegulator positive_paired_regulator_witness)
open R002_11 (linkEntryCharge suDiagNeg)
open Extensions.T002_10 (tiltedUnitAverage)
open Extensions.T002_12 (vacuumEnergyDensity)
open Extensions.T002_15 (tiltedAverage_of_intValued)

/-- In particular, integrality at the two endpoint configurations allows a
half-integer value elsewhere on the same grid. -/
theorem linkEntry_attains_interval :
    Set.Icc (-1 : ℝ) 1 ⊆ Set.range (fun U : Grid 2 => linkEntryCharge U) := by
  let A : Grid 2 := fun _ => suDiagNeg
  let B : Grid 2 := fun _ => 1
  have ha : linkEntryCharge A = -1 := by
    change (-1 : ℂ).re = -1
    norm_num
  have hb : linkEntryCharge B = 1 := by
    change ((1 : Matrix (Fin 3) (Fin 3) ℂ) 0 0).re = 1
    simp
  simpa only [ha, hb] using intermediate_value_univ A B linkEntryCharge.continuous

/-- For the positive six-flavour paired regulator at constant charge −1 and
volume 2, the affine energy near zero is it/2. At π the principal energy
takes the value of that affine function at −π. -/
theorem negative_charge_branch_endpoints :
    let R := positivePairedRegulator
    let Q := ContinuousMap.const (Grid 2) (-1 : ℝ)
    R.Z ≠ 0 ∧
      tiltedUnitAverage R Q (-Real.pi) = -1 ∧ tiltedUnitAverage R Q Real.pi = -1 ∧
      vacuumEnergyDensity R Q 2 (-Real.pi) = -((Real.pi : ℂ) * Complex.I / 2) ∧
      vacuumEnergyDensity R Q 2 Real.pi = -((Real.pi : ℂ) * Complex.I / 2) ∧
      vacuumEnergyDensity R Q 2 Real.pi ≠ (Real.pi : ℂ) * Complex.I / 2 := by
  intro R Q
  have hpos : 0 < R.Z.re := positive_paired_regulator_witness.2.2.2.2.2
  have hZ : R.Z ≠ 0 := fun h => by simp [h] at hpos
  have hQ (U : Grid 2) : ∃ k : ℤ, Q U = (k : ℝ) := ⟨-1, by simp [Q]⟩
  obtain ⟨k, hk, _⟩ := tiltedAverage_of_intValued R Q hQ hZ
  have hval : (-1 : ℝ) = (k : ℝ) := hk.1 (fun _ => 1)
  have heq : k = -1 := by exact_mod_cast hval.symm
  subst k
  have hminus : tiltedUnitAverage R Q (-Real.pi) = -1 := by
    rw [hk.2.1]
    convert Complex.exp_pi_mul_I using 1
    congr 1
    push_cast
    ring
  have hplus : tiltedUnitAverage R Q Real.pi = -1 := by
    rw [hk.2.1]
    rw [show Complex.I * (Real.pi : ℂ) * ((-1 : ℤ) : ℂ) = -((Real.pi : ℂ) * Complex.I)
      by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨hZ, hminus, hplus, ?_, ?_, ?_⟩
  · simp [vacuumEnergyDensity, hminus, Complex.log_neg_one]
  · simp [vacuumEnergyDensity, hplus, Complex.log_neg_one]
  · rw [vacuumEnergyDensity, hplus, Complex.log_neg_one]
    intro hequal
    have him := congrArg Complex.im hequal
    norm_num [Complex.div_ofNat_im, Complex.mul_im] at him
    linarith [Real.pi_pos]

def reviewSources : LeanProvenance where
  localDecl := ``negative_charge_branch_endpoints
  sources := [
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_15
