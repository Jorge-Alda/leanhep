/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_02

/-!
# Unit normalization at the terminal level of an actual run

The partition function belongs to the regulator at level `N`. To apply the
positivity field of `Run.Actual` to this regulator, we first identify its
partition function with the joint integral of the run density at the same
level. In the complex real-axis order, strict positivity gives a positive real
part and a vanishing imaginary part. T002-02 then gives unit normalization at
each index of a given path.

The source is `YM.Massive.Target.Tower` at revision
`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_04

open YM.Massive
open YM.Lattice (Side)
open scoped ComplexOrder

variable {S : Scheme} {N F : ℕ} {R : Side}

/-- Matching the terminal density suffices to identify the partition function. -/
theorem partition_eq_terminal_joint {A : Run S N R F}
    (hstart : A.density N = A.regulator.density) :
    A.regulator.Z = joint (A.density N) := by
  rw [hstart]
  change joint ⇑(A.regulator.density * 1) = joint ⇑A.regulator.density
  rw [mul_one]

/-- At the terminal level of an actual run the complex partition function has
positive real part and zero imaginary part, and the average maps one to one. -/
theorem actual_terminal_normalization {A : Run S N R F} (hA : A.Actual) :
    0 < A.regulator.Z.re ∧ A.regulator.Z.im = 0 ∧ A.regulator.average 1 = 1 := by
  have hZ : 0 < A.regulator.Z := by
    rw [partition_eq_terminal_joint hA.start]
    exact hA.normal (m := N) le_rfl
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hZ
  exact ⟨hre, him.symm, T002_02.average_one_of_re_pos A.regulator hre⟩

/-- At every index of a path, the joint integral at its terminal level equals
the finite partition function, which is positive real and normalizes the unit. -/
theorem path_terminal_normalization {C : Sequence} {βRef ε : ℝ} (h : C.Path βRef ε)
    (i : ℕ) :
    (C.A i).regulator.Z = joint ((C.A i).density (C.N i)) ∧
    0 < (C.A i).regulator.Z.re ∧ (C.A i).regulator.Z.im = 0 ∧
    (C.A i).regulator.average 1 = 1 := by
  have hA := h.normalized i
  exact ⟨partition_eq_terminal_joint hA.start, actual_terminal_normalization hA⟩

def normalizationSources : LeanProvenance where
  localDecl := ``path_terminal_normalization
  sources := [
    { moduleName := `YM.Lattice.Site, declaration := ``Side },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Scheme },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Run },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Run.density },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Run.regulator },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Run.Actual },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Run.Actual.start },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Run.Actual.normal },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Sequence },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Sequence.A },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Sequence.N },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Sequence.Path },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``Sequence.Path.normalized },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``joint },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``Regulator.density },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``Regulator.raw },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``Regulator.average }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in normalizationSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_04
