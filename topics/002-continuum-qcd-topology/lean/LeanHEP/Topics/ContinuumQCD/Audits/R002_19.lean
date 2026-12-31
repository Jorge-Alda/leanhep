/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_19
import YM.Massive.Finite.Strict

/-!
# R002-19

A one-mode check separates the insertion variation from the action variation.
A second test uses one flavor on a periodic lattice of side four. Strict positivity
makes the normalized local identity applicable at this particular regulator.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_19

open LeanHEP.Topics.ContinuumQCD.Extensions.T002_19
open YM.Massive (Regulator)
open YM.QCD.Grass (ber gauss gauss_add unit_amp)
open YM.QCD.Lat (Grid Insertion)
open scoped ComplexOrder

/-- At M = 0 the action variation vanishes. The insertion gauss(1) alone
supplies the factor of two for the one-dimensional identity generator. -/
theorem insertion_factor_two :
    ber (Fin 1) (gauss 0 * deltaOp 1 (gauss 1)) = 2 := by
  have h := general_axial_ibp_identity (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 (gauss 1)
  rw [mul_zero, zero_mul, zero_add, form_zero_mat, zero_mul, mul_zero, map_zero,
    zero_add, ← gauss_add, zero_add, unit_amp, Matrix.trace_one] at h
  simpa using h

/-- Unit coupling, seam at the origin and one flavor of unit mass. -/
noncomputable def sample : Regulator 4 1 := ⟨1, 0, fun _ => 1⟩

theorem sample_Z_ne_zero : sample.Z ≠ 0 := by
  apply ne_of_gt
  apply YM.Massive.Checker.nonzero
  · change (0 : ℝ) ≤ 1
    exact zero_le_one
  · exact ⟨2, rfl⟩
  · exact le_rfl
  · intro i
    change (1 : ℝ) + 4 ≠ 0
    norm_num

/-- At a single site all three terms remain on the right, with positive signs.
The insertion may be any continuous function of the links. -/
theorem sample_local (x : Insertion 4 1) :
    sample.average 1 = 1 ∧
    sample.average (axialDivergenceIns sample 0 (siteIndicator 0) x) =
      sample.average (axialMassIns sample 0 (siteIndicator 0) x) +
      sample.average (axialWilsonIns sample 0 (siteIndicator 0) x) +
      sample.average (axialDeltaIns 0 (siteIndicator 0) x) :=
  average_axial_divergence_identity sample 0 (siteIndicator 0) x sample_Z_ne_zero

/-- With constant profile one the summed divergence disappears, while the
Wilson anticommutator is nonzero as a matrix at every link configuration. -/
theorem sample_global (U : Grid 4) (x : Insertion 4 1) :
    axialDivergenceIns sample 0 (fun _ => 1) x = 0 ∧
    siteAxial (fun _ => 1) * wilsonOp sample.t U +
      wilsonOp sample.t U * siteAxial (fun _ => 1) ≠ 0 :=
  ⟨(raw_axial_global_identity sample 0 1 x).1,
   siteAxial_anticomm_wilsonOp_const_ne_zero (by decide) sample.t U one_ne_zero⟩

def sources : LeanProvenance where
  localDecl := ``sample_local
  sources := [
    { moduleName := `YM.QCD.Grass.Berezin, declaration := ``YM.QCD.Grass.ber },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.gauss },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.gauss_add },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.unit_amp },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Insertion },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Strict, declaration := ``YM.Massive.Checker.nonzero }]
  signedBy := { github := "philip-soerensen-physics", model := "GPT-6.3-Astra",
                reasoningEffort := .ultra }

run_cmd do
  for source in sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_19
