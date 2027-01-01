/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_21

/-!
# Sharp uniform mass threshold at finite lattice spacing

On every finite lattice and for every reference site, the single-flavor Wilson
determinant is strictly positive on every link configuration for all masses
`m > a` exactly when `a ≥ 0`. For the closed mass interval `m ≥ a`, the necessary
and sufficient condition is `a > 0`. The massless determinant is nonnegative
on every configuration, positive at the identity, and zero on an explicit
seam-twisted configuration.

For six strictly positive bare masses the gauge weight is strictly positive at
every configuration and the partition function is strictly positive. Among
nonnegative mass assignments the partition function remains strictly positive
even when a zero mass permits a configuration of zero gauge weight. The mass
assignments may be pairwise distinct.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_30

open YM YM.Lattice YM.Wilson YM.QCD YM.QCD.Lat YM.Massive
open scoped ComplexOrder
open T002_21

variable {n : Side}

/-- Strict positivity in the real order on complex numbers for positive bare mass. -/
theorem determinant_pos_of_mass_pos (t : Site n) (U : Grid n) {m : ℝ} (hm : 0 < m) :
    (0 : ℂ) < (bareD t U m).det := by
  rw [← realD t U m, Complex.lt_def]
  exact ⟨by simpa using det_strict t U hm, by simp⟩

/-- At zero mass the determinant is nonnegative everywhere, is strictly positive
at the identity, and vanishes on the seam-twisted configuration. -/
theorem massless_determinant (t : Site n) :
    (∀ U : Grid n, (0 : ℂ) ≤ (bareD t U 0).det) ∧
    (0 : ℂ) < (bareD t 1 0).det ∧ (bareD t (zeroModeConfig t) 0).det = 0 := by
  constructor
  · intro U
    rw [← realD t U 0, Complex.le_def]
    exact ⟨by simpa using det_sign t U (le_refl (0 : ℝ)), by simp⟩
  constructor
  · rw [← realD t 1 0, Complex.lt_def]
    exact ⟨by simpa using det_bareD_one_zero_pos t, by simp⟩
  · rw [← realD t (zeroModeConfig t) 0, det_bareD_zeroModeConfig_zero, Complex.ofReal_zero]

/-- Every mass above the real cut `a` gives a positive determinant on every
configuration exactly when the cut is nonnegative. -/
theorem open_mass_threshold_iff (t : Site n) (a : ℝ) :
    (∀ m : ℝ, a < m → ∀ U : Grid n, (0 : ℂ) < (bareD t U m).det) ↔ 0 ≤ a := by
  constructor
  · intro h
    by_contra! hneg
    have hx := h 0 hneg (zeroModeConfig t)
    rw [(massless_determinant t).2.2] at hx
    exact (lt_irrefl _ hx)
  · intro ha m hm U
    exact determinant_pos_of_mass_pos t U (ha.trans_lt hm)

/-- Including the lower endpoint in the uniform positivity demand requires and
suffices that the cut itself be positive. -/
theorem closed_mass_threshold_iff (t : Site n) (a : ℝ) :
    (∀ m : ℝ, a ≤ m → ∀ U : Grid n, (0 : ℂ) < (bareD t U m).det) ↔ 0 < a := by
  constructor
  · intro h
    by_contra! hnonpos
    have hx := h 0 hnonpos (zeroModeConfig t)
    rw [(massless_determinant t).2.2] at hx
    exact (lt_irrefl _ hx)
  · intro ha m hm U
    exact determinant_pos_of_mass_pos t U (ha.trans_le hm)

/-- The single-flavor determinants, gauge weight and partition function are all
strictly positive for any assignment of six strictly positive bare masses. -/
theorem six_flavor_positive_mass (R : Regulator n 6) (hm : ∀ i : Flavor 6, 0 < R.m i) :
    (∀ (U : Grid n) (i : Flavor 6), (0 : ℂ) < (bareD R.t U (R.m i)).det) ∧
    (∀ U : Grid n, 0 < R.gaugeRate U) ∧ 0 < R.Z.re ∧ (0 : ℂ) < R.Z := by
  have hp := partition_re_pos_of_nonneg R (fun i => (hm i).le)
  exact ⟨fun U i => determinant_pos_of_mass_pos R.t U (hm i), gaugeRate_pos_of_pos R hm,
    hp.1, hp.2.2⟩

/-- Among nonnegative masses, the gauge weight is strictly positive on every
configuration exactly when each mass is strictly positive. -/
theorem gaugeRate_pos_everywhere_iff_mass_pos (R : Regulator n 6)
    (hm : ∀ i : Flavor 6, 0 ≤ R.m i) :
    (∀ U : Grid n, 0 < R.gaugeRate U) ↔ ∀ i : Flavor 6, 0 < R.m i := by
  constructor
  · intro hpos i
    apply lt_of_le_of_ne (hm i)
    intro hi
    exact (hpos (T002_21.zeroModeConfig R.t)).ne'
      (T002_21.gaugeRate_zeroModeConfig_eq_zero R ⟨i, hi.symm⟩)
  · exact T002_21.gaugeRate_pos_of_pos R

/-- A zero mass on the nonnegative boundary gives an explicit zero of the
gauge weight while its partition integral remains strictly positive. -/
theorem zero_mass_boundary (R : Regulator n 6)
    (hm : ∀ i : Flavor 6, 0 ≤ R.m i) (hzero : ∃ i : Flavor 6, R.m i = 0) :
    (∀ U : Grid n, 0 ≤ R.gaugeRate U) ∧
      R.gaugeRate (T002_21.zeroModeConfig R.t) = 0 ∧ 0 < R.Z.re :=
  ⟨T002_21.gaugeRate_nonneg_of_nonneg R hm, T002_21.gaugeRate_zeroModeConfig_eq_zero R hzero,
    (T002_21.partition_re_pos_of_nonneg R hm).1⟩

/-- Pinned declarations for the finite single-flavor determinant and regulator weight. -/
def t002_30_sources : LeanProvenance where
  localDecl := ``open_mass_threshold_iff
  sources := [
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.bareD },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.realD },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.det_sign },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.det_strict },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition }
  ]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in t002_30_sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_30
