/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_16
import LeanHEP.Topics.ContinuumQCD.Audits.R002_02

/-!
# Binary charge at unit volume

A measurable charge taking values in {0, 1} has equal first and second moments.
For nonzero partition function, completing the square bounds the real curvature
from above even for a signed gauge rate.
A side-two regulator with unit gauge coupling and no flavors realizes a
strictly positive value within that bound.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_16

open YM.Massive (Regulator)
open YM.Lattice (Side)
open YM.QCD.Lat (Grid)
open Extensions.T002_16

/-- At unit volume with nonzero partition function the real curvature of a bounded
measurable {0, 1}-valued charge is at most one quarter. -/
theorem binary_curvature_le {n : Side} {F : ℕ} (R : Regulator n F) (Q : Grid n → ℝ)
    (hZ : R.Z ≠ 0) (hQ : IsBoundedMeasurable Q) (hbin : ∀ U, Q U = 0 ∨ Q U = 1) :
    (iteratedDeriv 2 (measVacuumEnergyDensity R Q 1) 0).re ≤ 1 / 4 := by
  have hsq (U : Grid n) : Q U ^ 2 = Q U := by
    rcases hbin U with h | h <;> simp [h]
  have hm : measSecondMoment R Q = measFirstMoment R Q := by
    unfold measSecondMoment measFirstMoment
    simp_rw [hsq]
  rw [iteratedDeriv_two_measVacuumEnergyDensity_zero R Q hQ 1 hZ zero_lt_one,
    hm, Complex.ofReal_one, div_one, Complex.sub_re, pow_two, Complex.mul_re,
    (measCurvature_im_eq_zero R Q 1).1]
  nlinarith [sq_nonneg ((measFirstMoment R Q).re - 1 / 2)]

/-- At side two with no flavors, unit coupling and unit volume, some measurable
{0, 1}-valued charge has real curvature in (0, 1/4]. -/
theorem positive_binary_witness :
    ∃ (R : Regulator 2 0) (Q : Grid 2 → ℝ),
      R.β = 1 ∧ 0 < R.Z.re ∧ IsBoundedMeasurable Q ∧ (∀ U, Q U = 0 ∨ Q U = 1) ∧
      (iteratedDeriv 2 (measVacuumEnergyDensity R Q 1) 0).re ∈ Set.Ioc 0 (1 / 4) := by
  let R : Regulator 2 0 := ⟨1, 0, Fin.elim0⟩
  have hpos := R002_02.zeroFlavor_partition_pos R
  have hgr (U : Grid 2) : 0 ≤ R.gaugeRate U := by
    simpa [Regulator.gaugeRate, YM.QCD.Flavor] using (YM.Wilson.bare_pos R.β U).le
  obtain ⟨Q, hQ, hbin, _, _, hcurv⟩ :=
    exists_intValued_bounded_measurable_pos_curvature R 1 hgr hpos zero_lt_one
  have hZ : R.Z ≠ 0 := fun h => (ne_of_gt hpos) (by rw [h, Complex.zero_re])
  exact ⟨R, Q, rfl, hpos, hQ, hbin, hcurv, binary_curvature_le R Q hZ hQ hbin⟩

def reviewSources : LeanProvenance where
  localDecl := ``positive_binary_witness
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Matter, declaration := ``YM.QCD.Flavor },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare_pos }]
  signedBy := { github := "philip-soerensen-physics", model := "GPT-6.3-Astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_16
