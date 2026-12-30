/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_04

/-!
# R002-04: Certification witness for T002-04 (finite normalization along an actual scaling path)

Audits `LeanHEP.Topics.ContinuumQCD.Extensions.T002_04` (`T002_04.lean`):
1. `zeroStepRun_actual` and `actual_sixFlavor_witness`: for every `S : YM.Massive.Scheme`,
   `R : YM.Lattice.Side`, and strictly positive `β₀, m₀ : ℝ`, constructs a concrete six-flavor
   `N = 0` run `zeroStepRun S R β₀ m₀ : Run S 0 R 6` satisfying all seven fields of
   `YM.Massive.Run.Actual`, and exercises `T002_04.partition_eq_terminal_joint` and
   `T002_04.actual_terminal_normalization` (at `R = 2, β₀ = 1, m₀ = 1`) to verify non-vacuity
   of `Run.Actual` together with `A.regulator.Z = joint (A.density 0)`,
   `0 < A.regulator.Z.re`, `A.regulator.Z.im = 0`, `A.regulator.average 1 = 1`, and
   `A.regulator.average (1 + 1) = 2`.
2. `terminal_density_mismatch_witness`: constructs a six-flavor `N = 0` run with identical
   regulator parameters (`β₀ = 1, m₀ = 1`) whose `density` is identically zero (violating
   `hstart : A.density 0 = A.regulator.density`), proving `joint (A.density 0) = 0`,
   `0 < A.regulator.Z.re`, `A.regulator.Z ≠ joint (A.density 0)`, and `¬ A.Actual` — confirming
   that `hstart` in `T002_04.partition_eq_terminal_joint` is non-redundant.
3. `path_index_consequence_check`: exercises `T002_04.path_terminal_normalization` at every
   index `i : ℕ` of any path `h : C.Path βRef ε`, verifying `(C.A i).regulator.Z ≠ 0` and
   `(C.A i).regulator.average (1 + 1) = 2` alongside the four conjuncts of
   `T002_04.path_terminal_normalization`.

- **Reviewed Task:** `T002-04`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_04

open MeasureTheory Set
open YM.Lattice (Side gauge)
open YM.Massive (Scheme Run Regulator joint)
open YM.QCD (Flavor su)
open YM.QCD.Grass (Plus Hom gauss_plus)
open YM.QCD.Lat (Cut Grid bareD det_strict slots invariant_weight)
open YM.Wilson (prior bare bare_pos bare_gauge)
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_04
open scoped BigOperators ComplexOrder

/-- Concrete six-flavor `N = 0` run matching its terminal common-mass regulator at `m = 0`. -/
noncomputable def zeroStepRun (S : Scheme) (R : Side) (β₀ m₀ : ℝ) : Run S 0 R 6 where
  β := fun _ => β₀
  w := fun _ => 1
  u := fun _ => m₀
  density := fun m =>
    if h : m = 0 then
      h ▸ (Regulator.common (⟨β₀, 0, m₀⟩ : Cut (S.side R 0) 6)).density
    else
      fun _ => 0

/-- Concrete six-flavor `N = 0` run whose `density` is identically zero while its regulator
has `β = 1`, `t = 0`, and constant positive bare mass `1`. -/
noncomputable def mismatchedZeroStepRun (S : Scheme) (R : Side) : Run S 0 R 6 where
  β := fun _ => 1
  w := fun _ => 1
  u := fun _ => 1
  density := fun _ _ => 0

/-- Auxiliary strict positivity of the real partition integral for the six-flavor
common-mass regulator `⟨β₀, 0, m₀⟩ : Cut n 6` (with seam `t = 0` and `0 < m₀`). -/
theorem commonSixFlavor_Z_re_pos {n : Side} (β₀ : ℝ) {m₀ : ℝ} (hm : 0 < m₀) :
    0 < (Regulator.common (⟨β₀, 0, m₀⟩ : Cut n 6)).Z.re := by
  let R₀ : Regulator n 6 := Regulator.common ⟨β₀, 0, m₀⟩
  change 0 < R₀.Z.re
  rw [R₀.partition, Complex.ofReal_re]
  have hrate_pos : ∀ U : Grid n, 0 < R₀.gaugeRate U := by
    intro U
    unfold Regulator.gaugeRate
    refine mul_pos (bare_pos R₀.β U) ?_
    refine Finset.prod_pos fun i _ => ?_
    exact det_strict R₀.t U hm
  have hint : Integrable R₀.gaugeRate (prior su n) :=
    R₀.continuous_gaugeRate.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine (integral_pos_iff_support_of_nonneg (fun U => (hrate_pos U).le) hint).mpr ?_
  have hsupp : Function.support R₀.gaugeRate = univ :=
    Set.eq_univ_of_forall fun U => (hrate_pos U).ne'
  simp [hsupp]

/-- For every `S : Scheme`, `R : Side`, `0 < β₀`, and `0 < m₀`, the six-flavor `N = 0` run
`zeroStepRun S R β₀ m₀` satisfies all seven fields of `YM.Massive.Run.Actual`. -/
theorem zeroStepRun_actual (S : Scheme) (R : Side) {β₀ m₀ : ℝ}
    (hβ : 0 < β₀) (hm : 0 < m₀) :
    (zeroStepRun S R β₀ m₀).Actual := by
  let C₀ : Cut (S.side R 0) 6 := ⟨β₀, 0, m₀⟩
  let R₀ : Regulator (S.side R 0) 6 := Regulator.common C₀
  have hstart : (zeroStepRun S R β₀ m₀).density 0 = (zeroStepRun S R β₀ m₀).regulator.density := by
    simp [zeroStepRun, Run.regulator, Regulator.common]
  refine ⟨hstart, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro m _ hm_le
      have hm0 : m = 0 := Nat.le_zero.mp hm_le
      subst hm0
      change Integrable (⇑R₀.density) (prior su (S.side R 0))
      exact R₀.density.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro m _ hm_lt
      exact False.elim (Nat.not_lt_zero m hm_lt)
    · intro m _ hm_lt
      exact False.elim (Nat.not_lt_zero m hm_lt)
  · intro m _
    exact hβ
  · intro m hm_lt
    exact False.elim (Nat.not_lt_zero m hm_lt)
  · intro m hm_le U
    have hm0 : m = 0 := Nat.le_zero.mp hm_le
    subst hm0
    change Plus (R₀.density U)
    rw [Regulator.density_apply]
    exact Hom.smul (p := false) (gauss_plus _) _
  · intro m hm_le U k
    have hm0 : m = 0 := Nat.le_zero.mp hm_le
    subst hm0
    change slots 6 k (R₀.density (gauge k U)) = R₀.density U
    rw [Regulator.density_apply, Regulator.density_apply, map_smul, bare_gauge]
    exact congrArg ((bare β₀ U : ℂ) • ·) (invariant_weight k C₀ U)
  · intro m hm_le
    have hm0 : m = 0 := Nat.le_zero.mp hm_le
    subst hm0
    rw [← partition_eq_terminal_joint hstart]
    change 0 < R₀.Z
    rw [Complex.pos_iff]
    refine ⟨commonSixFlavor_Z_re_pos β₀ hm, ?_⟩
    rw [R₀.partition, Complex.ofReal_im]

/-- Non-vacuity witness for `T002_04.partition_eq_terminal_joint` and
`T002_04.actual_terminal_normalization`: for every `S : Scheme`, there exists a six-flavor
`N = 0` run on side `2` satisfying `A.Actual` and all normalization conclusions (plus
linearity check `A.regulator.average (1 + 1) = 2`). -/
theorem actual_sixFlavor_witness (S : Scheme) :
    ∃ A : Run S 0 2 6,
      A.Actual ∧
      A.regulator.Z = joint (A.density 0) ∧
      0 < A.regulator.Z.re ∧
      A.regulator.Z.im = 0 ∧
      A.regulator.average 1 = 1 ∧
      A.regulator.average (1 + 1) = 2 := by
  let A := zeroStepRun S 2 1 1
  have hA : A.Actual := zeroStepRun_actual S 2 zero_lt_one zero_lt_one
  have hZ := partition_eq_terminal_joint hA.start
  rcases actual_terminal_normalization hA with ⟨hre, him, hone⟩
  refine ⟨A, hA, hZ, hre, him, hone, ?_⟩
  rw [map_add, hone, one_add_one_eq_two]

/-- Non-redundancy boundary check for `hstart` in `T002_04.partition_eq_terminal_joint`:
for every `S : Scheme` and `R : Side`, `mismatchedZeroStepRun S R` has zero terminal
`joint (A.density 0)` while `0 < A.regulator.Z.re`, so `A.regulator.Z ≠ joint (A.density 0)`
and `¬ A.Actual`. -/
theorem terminal_density_mismatch_witness (S : Scheme) (R : Side) :
    let A := mismatchedZeroStepRun S R
    joint (A.density 0) = 0 ∧
    0 < A.regulator.Z.re ∧
    A.regulator.Z ≠ joint (A.density 0) ∧
    ¬ A.Actual := by
  intro A
  have hj0 : joint (A.density 0) = 0 := by
    change (∫ U : Grid (S.side R 0), YM.QCD.Grass.ber _ (0 : YM.QCD.Lat.Fields (S.side R 0) 6)
      ∂prior su (S.side R 0)) = 0
    simp
  have hre : 0 < A.regulator.Z.re :=
    commonSixFlavor_Z_re_pos (n := S.side R 0) 1 zero_lt_one
  have hne : A.regulator.Z ≠ joint (A.density 0) := by
    rw [hj0]
    intro h0
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hnot : ¬ A.Actual := by
    intro hA
    exact hne (partition_eq_terminal_joint hA.start)
  exact ⟨hj0, hre, hne, hnot⟩

/-- Index-by-index check of `T002_04.path_terminal_normalization` along any path
`h : C.Path βRef ε`: at every `i : ℕ`, the finite partition function equals
`joint ((C.A i).density (C.N i))`, is nonzero real positive, and the normalized average
sends `1 ↦ 1` and `1 + 1 ↦ 2`. -/
theorem path_index_consequence_check {C : YM.Massive.Sequence} {βRef ε : ℝ}
    (h : C.Path βRef ε) (i : ℕ) :
    (C.A i).regulator.Z = joint ((C.A i).density (C.N i)) ∧
    0 < (C.A i).regulator.Z.re ∧
    (C.A i).regulator.Z.im = 0 ∧
    (C.A i).regulator.Z ≠ 0 ∧
    (C.A i).regulator.average 1 = 1 ∧
    (C.A i).regulator.average (1 + 1) = 2 := by
  rcases path_terminal_normalization h i with ⟨hZ, hre, him, hone⟩
  have hne : (C.A i).regulator.Z ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  refine ⟨hZ, hre, him, hne, hone, ?_⟩
  rw [map_add, hone, one_add_one_eq_two]

def reviewSources : LeanProvenance where
  localDecl := ``actual_sixFlavor_witness
  sources := [
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.gauge },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Scheme },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Run },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Run.Actual },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.common },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.density },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.continuous_gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.joint },
    { moduleName := `YM.QCD.Grass.Super, declaration := ``YM.QCD.Grass.Plus },
    { moduleName := `YM.QCD.Grass.Super, declaration := ``YM.QCD.Grass.Hom },
    { moduleName := `YM.QCD.Grass.Gauss, declaration := ``YM.QCD.Grass.gauss_plus },
    { moduleName := `YM.QCD.Grass.Berezin, declaration := ``YM.QCD.Grass.ber },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Cut },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Fields },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.slots },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.invariant_weight },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.bareD },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.det_strict },
    { moduleName := `YM.QCD.Matter, declaration := ``YM.QCD.Flavor },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare_pos },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.bare_gauge }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_04
