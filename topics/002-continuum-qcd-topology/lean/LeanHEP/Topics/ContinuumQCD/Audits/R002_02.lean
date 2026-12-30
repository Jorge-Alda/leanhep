/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_02

/-!
# A finite regulator witnessing unit preservation

With zero flavors the determinant product is empty. The remaining gauge
integral is the Wilson partition function, which is positive at every real
coupling. This gives a family of examples for the nonzero branch of T002-02.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_02

open YM.Wilson (partition partition_pos)
open YM.Lattice (Side)
open YM.Massive (Regulator)
open YM.QCD (su)
open Extensions.T002_02 (average_one_of_re_pos)

/-- Without flavors the real part of the regulator partition function is positive. -/
theorem zeroFlavor_partition_pos {n : Side} (R : Regulator n 0) : 0 < R.Z.re := by
  rw [R.partition, Complex.ofReal_re]
  simpa [Regulator.gaugeRate, YM.QCD.Flavor, partition] using
    (partition_pos (G := su) (n := n) R.β)

/-- On a side-two lattice at unit gauge coupling, the normalized average
takes the values one and two on the unit and twice the unit, respectively. -/
theorem unitCoupling_witness :
    ∃ R : Regulator 2 0, R.β = 1 ∧ 0 < R.Z.re ∧
      R.average 1 = 1 ∧ R.average (1 + 1) = 2 := by
  let R : Regulator 2 0 := ⟨1, 0, Fin.elim0⟩
  have hpos := zeroFlavor_partition_pos R
  have hone := average_one_of_re_pos R hpos
  refine ⟨R, rfl, hpos, hone, ?_⟩
  rw [map_add, hone, one_add_one_eq_two]

def reviewSources : LeanProvenance where
  localDecl := ``unitCoupling_witness
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.QCD.Matter, declaration := ``YM.QCD.Flavor },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.partition },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.partition_pos }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_02
