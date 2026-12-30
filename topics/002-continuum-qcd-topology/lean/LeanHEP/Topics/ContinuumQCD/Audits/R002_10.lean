/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
import LeanHEP.Topics.ContinuumQCD.Audits.R002_02

/-!
# A finite regulator with a nonvanishing tilt at every real parameter

For a constant unit charge the phase factors out of the normalized average.
At unit gauge coupling and zero flavors this gives a nonzero denominator for
every real tilt. Its real part is negative at π.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_10

open YM.Massive (Regulator)
open YM.QCD.Lat (Grid Insertion)
open Extensions.T002_10

/-- At side two and unit coupling the unit charge has normalized phase
`exp(it)`. The tilted functional preserves the unit even at `t = π`. -/
theorem unitCharge_witness :
    ∃ R : Regulator 2 0, R.β = 1 ∧ 0 < R.Z.re ∧
      (∀ t : ℝ, tiltedUnitAverage R (1 : C(Grid 2, ℝ)) t = Complex.exp (Complex.I * t)) ∧
      tiltedUnitAverage R (1 : C(Grid 2, ℝ)) Real.pi = -1 ∧
      (∀ t : ℝ, tiltedFunctional R (1 : C(Grid 2, ℝ)) t 1 = 1) := by
  obtain ⟨R, hβ, hpos, hone, _⟩ := R002_02.unitCoupling_witness
  have phase (t : ℝ) :
      tiltedUnitAverage R (1 : C(Grid 2, ℝ)) t = Complex.exp (Complex.I * t) := by
    have hins : tiltInsertion (F := 0) (1 : C(Grid 2, ℝ)) t =
        Complex.exp (Complex.I * t) • (1 : Insertion 2 0) := by
      apply ContinuousMap.ext
      intro U
      simp [tiltInsertion]
    rw [tiltedUnitAverage, hins, map_smul, hone, smul_eq_mul, mul_one]
  refine ⟨R, hβ, hpos, phase, ?_, ?_⟩
  · rw [phase, mul_comm, Complex.exp_pi_mul_I]
  · intro t
    apply (tiltedFunctional_one_iff R _ t).mpr
    rw [phase t]
    exact Complex.exp_ne_zero _

def reviewSources : LeanProvenance where
  localDecl := ``unitCharge_witness
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Insertion },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_10
