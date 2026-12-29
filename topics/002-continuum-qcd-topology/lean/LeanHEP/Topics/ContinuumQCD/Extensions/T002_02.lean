/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream

/-!
# T002-02: Normalization characterization of the finite massive QCD regulator

Characterizes exactly when the normalized finite regulator functional
`YM.Massive.Regulator.average` maps the unit insertion `1` to `1`, and determines
its behavior on arbitrary insertions in the exceptional (`Z = 0`) case under
Lean's total inverse (`0⁻¹ = 0`).

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/Massive/Finite/Core.lean`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_02

open YM.Massive
open YM.QCD.Lat (Insertion)
open YM.Lattice (Side)

/-- Pointwise formula for the normalized finite regulator functional in terms of
Lean's total inverse `R.Z⁻¹` and the unnormalized functional `R.raw`. -/
theorem average_apply {n : Side} {F : ℕ} (R : Regulator n F) (x : Insertion n F) :
    R.average x = R.Z⁻¹ * R.raw x :=
  rfl

/-- Evaluating `R.average` on the unit insertion `1` yields `R.Z⁻¹ * R.Z`. -/
theorem average_one_eq_inv_mul_Z {n : Side} {F : ℕ} (R : Regulator n F) :
    R.average 1 = R.Z⁻¹ * R.Z :=
  rfl

/-- When `R.Z = 0`, Lean's total inverse gives `0⁻¹ = 0`, so `R.average` vanishes on
every insertion `x` (even if `R.raw x ≠ 0`). -/
theorem average_apply_of_Z_eq_zero {n : Side} {F : ℕ} (R : Regulator n F)
    (hZ : R.Z = 0) (x : Insertion n F) :
    R.average x = 0 := by
  rw [average_apply, hZ, inv_zero, zero_mul]

/-- When `R.Z = 0`, `R.average` is identically the zero linear functional. -/
theorem average_eq_zero_of_Z_eq_zero {n : Side} {F : ℕ} (R : Regulator n F)
    (hZ : R.Z = 0) :
    R.average = 0 := by
  ext x
  exact average_apply_of_Z_eq_zero R hZ x

/-- When `R.Z = 0`, the normalized functional maps the unit insertion to `0`. -/
theorem average_one_eq_zero_of_Z_eq_zero {n : Side} {F : ℕ} (R : Regulator n F)
    (hZ : R.Z = 0) :
    R.average 1 = 0 :=
  average_apply_of_Z_eq_zero R hZ 1

/-- Exact characterization: for any finite `Regulator`, `R.average 1 = 1` if and
only if `R.Z ≠ 0` (equivalently `R.raw 1 ≠ 0`). -/
theorem average_one_iff {n : Side} {F : ℕ} (R : Regulator n F) :
    R.average 1 = 1 ↔ R.Z ≠ 0 := by
  constructor
  · intro h1 hZ
    have h0 : R.average 1 = 0 := average_one_eq_zero_of_Z_eq_zero R hZ
    exact one_ne_zero (h1.symm.trans h0)
  · exact R.average_one

/-- Equivalent form of `average_one_iff` expressed directly in terms of `R.raw 1`. -/
theorem average_one_iff_raw_one_ne_zero {n : Side} {F : ℕ} (R : Regulator n F) :
    R.average 1 = 1 ↔ R.raw 1 ≠ 0 :=
  average_one_iff R

/-- Because `R.Z` is real (`YM.Massive.Regulator.Z_real`), `R.Z = 0` holds if and
only if its real part `R.Z.re` vanishes. -/
theorem Z_eq_zero_iff_re_eq_zero {n : Side} {F : ℕ} (R : Regulator n F) :
    R.Z = 0 ↔ R.Z.re = 0 := by
  constructor
  · intro hZ
    rw [hZ, Complex.zero_re]
  · intro hre
    rw [R.Z_real, hre, Complex.ofReal_zero]

/-- Real-part characterization: `R.average 1 = 1` if and only if `R.Z.re ≠ 0`.
In particular, either sign (`0 < R.Z.re` or `R.Z.re < 0`) suffices for unit
preservation without assuming `0 < R.Z.re` as a hypothesis (this file does not
construct a regulator witnessing `R.Z.re < 0` or `R.Z = 0`). -/
theorem average_one_iff_re_ne_zero {n : Side} {F : ℕ} (R : Regulator n F) :
    R.average 1 = 1 ↔ R.Z.re ≠ 0 := by
  rw [average_one_iff, ne_eq, Z_eq_zero_iff_re_eq_zero]

/-- Strict positivity of `R.Z.re` implies `R.average 1 = 1`. -/
theorem average_one_of_re_pos {n : Side} {F : ℕ} (R : Regulator n F)
    (hpos : 0 < R.Z.re) :
    R.average 1 = 1 :=
  (average_one_iff_re_ne_zero R).mpr hpos.ne'

/-- Strict negativity of `R.Z.re` also implies `R.average 1 = 1`. -/
theorem average_one_of_re_neg {n : Side} {F : ℕ} (R : Regulator n F)
    (hneg : R.Z.re < 0) :
    R.average 1 = 1 :=
  (average_one_iff_re_ne_zero R).mpr hneg.ne

/-- Exact characterization of the exceptional case: `R.average 1 ≠ 1` if and only
if `R.Z = 0`. -/
theorem average_one_ne_one_iff {n : Side} {F : ℕ} (R : Regulator n F) :
    R.average 1 ≠ 1 ↔ R.Z = 0 := by
  rw [ne_eq, average_one_iff, not_not]

/-- `R.average 1 = 0` holds if and only if `R.Z = 0`. -/
theorem average_one_eq_zero_iff {n : Side} {F : ℕ} (R : Regulator n F) :
    R.average 1 = 0 ↔ R.Z = 0 := by
  constructor
  · intro h0
    by_contra hZ
    exact one_ne_zero ((R.average_one hZ).symm.trans h0)
  · exact average_one_eq_zero_of_Z_eq_zero R

/-- `R.average` is the zero linear functional if and only if `R.Z = 0`. -/
theorem average_eq_zero_iff {n : Side} {F : ℕ} (R : Regulator n F) :
    R.average = 0 ↔ R.Z = 0 := by
  constructor
  · intro havg
    have h0 : R.average 1 = 0 := by rw [havg]; rfl
    exact (average_one_eq_zero_iff R).mp h0
  · exact average_eq_zero_of_Z_eq_zero R

/-- In the exceptional case (`R.average 1 ≠ 1`, equivalently `R.Z = 0`), Lean's
total inverse (`0⁻¹ = 0`) makes `R.average` the zero linear functional. -/
theorem average_eq_zero_of_average_one_ne_one {n : Side} {F : ℕ} (R : Regulator n F)
    (h : R.average 1 ≠ 1) :
    R.average = 0 :=
  average_eq_zero_of_Z_eq_zero R ((average_one_ne_one_iff R).mp h)

/-- In the exceptional case (`R.average 1 ≠ 1`, equivalently `R.Z = 0`), Lean's
total inverse (`0⁻¹ = 0`) makes `R.average` vanish on every insertion `x : Insertion n F`. -/
theorem average_apply_of_average_one_ne_one {n : Side} {F : ℕ} (R : Regulator n F)
    (h : R.average 1 ≠ 1) (x : Insertion n F) :
    R.average x = 0 :=
  average_apply_of_Z_eq_zero R ((average_one_ne_one_iff R).mp h) x

/-- Complete dichotomy for `R.average`: either `R.Z ≠ 0` and `R.average 1 = 1`, or
`R.Z = 0` and `R.average` is identically zero on all insertions. -/
theorem average_dichotomy {n : Side} {F : ℕ} (R : Regulator n F) :
    (R.Z ≠ 0 ∧ R.average 1 = 1) ∨
    (R.Z = 0 ∧ R.average = 0 ∧ ∀ x : Insertion n F, R.average x = 0) := by
  by_cases hZ : R.Z = 0
  · exact Or.inr ⟨hZ, average_eq_zero_of_Z_eq_zero R hZ, average_apply_of_Z_eq_zero R hZ⟩
  · exact Or.inl ⟨hZ, R.average_one hZ⟩

/--
**Summary:** Complete characterization of unit preservation and the total-inverse
exceptional case for the finite massive QCD regulator `YM.Massive.Regulator`.
- **Upstream Source:** `YM.Massive.Finite.Core` (`Regulator`, `Regulator.raw`,
  `Regulator.Z`, `Regulator.average`, `Regulator.average_one`, `Regulator.Z_real`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/
theorem average_normalization_characterization {n : Side} {F : ℕ} (R : Regulator n F) :
    (R.average 1 = 1 ↔ R.Z ≠ 0) ∧
    (R.average 1 = 1 ↔ R.Z.re ≠ 0) ∧
    (R.average = 0 ↔ R.Z = 0) ∧
    (R.average 1 ≠ 1 → R.average = 0 ∧ ∀ x : Insertion n F, R.average x = 0) :=
  ⟨average_one_iff R,
   average_one_iff_re_ne_zero R,
   average_eq_zero_iff R,
   fun h => ⟨average_eq_zero_of_average_one_ne_one R h,
             average_apply_of_average_one_ne_one R h⟩⟩

def t002_02_provenance : LeanProvenance where
  localDecl := ``average_normalization_characterization
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.raw },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average_one },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z_real }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_02_provenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_02
