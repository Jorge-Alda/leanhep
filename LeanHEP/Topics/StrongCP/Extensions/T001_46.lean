/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_35
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Differentiating a two-flavour square root (T001-46)

Ai:2025quf (arXiv:2511.04216v1), clearingcomment.tex L211–214,
EQ-07 and CLAIM-01. The rotated mass term of T001-35 contains X = u M u
with u² = U. All derivatives below are with respect to a real parameter at zero.

For a prescribed U, differentiability of a chosen root is a hypothesis.
The classification concerns the linear equation for its derivative. Every
solution is realized by some squared curve with the prescribed first-order
data. This does not construct a branch for an arbitrary given U.
The input variation dU is supplied explicitly when recovering dX.

Signed-By: @Jorge-Alda | model: GPT-6.3-Astra | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.NucleonSpurion

open Matrix
open scoped Matrix.Norms.Operator

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

variable {a b : ℂ} {X D : Mat₂} {u U : ℝ → Mat₂}

/-- The first-order equation, with X the candidate derivative and D the input. -/
def SolvesVariation (a b : ℂ) (X D : Mat₂) : Prop :=
  u0 a b * X + X * u0 a b = D

/-- Differentiate the square before imposing any invertibility requirement. -/
theorem square_variation (hu : HasDerivAt u X 0) (h0 : u 0 = u0 a b)
    (hsq : ∀ s, u s ^ 2 = U s) (hU : HasDerivAt U D 0) :
    SolvesVariation a b X D := by
  have he : u * u = U := funext fun s => (pow_two (u s)).symm.trans (hsq s)
  have h := hu.mul hu
  rw [he, h0, add_comm] at h
  exact h.unique hU

/-- Conversely, the affine root realizes any compatible first-order data
when the squared curve is allowed to vary. -/
theorem realize_variation (h : SolvesVariation a b X D) :
    ∃ v : ℝ → Mat₂, v 0 = u0 a b ∧ HasDerivAt v X 0 ∧
      HasDerivAt (fun s => v s ^ 2) D 0 := by
  let v : ℝ → Mat₂ := fun s => u0 a b + s • X
  have hv : HasDerivAt v X 0 := by
    have hlin := ((hasDerivAt_id' (0 : ℝ)).smul_const X).const_add (u0 a b)
    rw [one_smul] at hlin
    exact hlin
  have hz : v 0 = u0 a b := by simp [v]
  refine ⟨v, hz, hv, ?_⟩
  have hd := hv.mul hv
  rw [hz, add_comm, show u0 a b * X + X * u0 a b = D from h] at hd
  simp only [pow_two]
  exact hd

/-- The diagonal multipliers are 2a and 2b. Both mixed entries have multiplier a+b. -/
theorem variation_entries :
    SolvesVariation a b X D ↔
      ∀ i j : Fin 2, (![a, b] i + ![a, b] j) * X i j = D i j := by
  rw [SolvesVariation, ← Matrix.ext_iff]
  simp only [u0, Matrix.add_apply, diagonal_mul, mul_diagonal, add_mul,
    mul_comm (X _ _) _]

/-- At each zero multiplier the input must vanish and the unknown is free.
Else the entry coincides with the quotient used by T001-35. -/
theorem variation_entry_cases :
    SolvesVariation a b X D ↔ ∀ i j : Fin 2,
      if ![a, b] i + ![a, b] j = 0 then D i j = 0 else X i j = sylv a b D i j := by
  rw [variation_entries]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  split
  · rename_i h
    rw [h, zero_mul, eq_comm]
  · rename_i h
    change _ ↔ X i j = D i j / (![a, b] i + ![a, b] j)
    rw [eq_div_iff h, mul_comm]

/-- In a compatible singular system the totalized quotient selects zeros
at the free entries. It is not a solution for incompatible data. -/
theorem variation_exists_iff :
    (∃ X, SolvesVariation a b X D) ↔
      ∀ i j : Fin 2, ![a, b] i + ![a, b] j = 0 → D i j = 0 := by
  constructor
  · rintro ⟨X, h⟩ i j hz
    simpa only [ite_eq_left hz] using variation_entry_cases.mp h i j
  · intro h
    refine ⟨sylv a b D, variation_entry_cases.mpr fun i j => ?_⟩
    split
    · exact h i j ‹_›
    · rfl

/-- All exceptional cases, including simultaneous vanishing of a and b. -/
theorem variation_compatibility :
    (∃ X, SolvesVariation a b X D) ↔
      (a = 0 → D 0 0 = 0) ∧ (b = 0 → D 1 1 = 0) ∧
      (a + b = 0 → D 0 1 = 0 ∧ D 1 0 = 0) := by
  rw [variation_exists_iff]
  constructor
  · intro h
    refine ⟨fun ha => h 0 0 (by simp [ha]), fun hb => h 1 1 (by simp [hb]),
      fun hab => ⟨h 0 1 hab, h 1 0 (by simpa [add_comm] using hab)⟩⟩
  · rintro ⟨ha, hb, hab⟩ i j
    fin_cases i <;> fin_cases j
    · change a + a = 0 → _
      rw [← two_mul, mul_eq_zero, or_iff_right two_ne_zero]
      exact ha
    · exact fun h => (hab h).1
    · exact fun h => (hab ((add_comm a b).trans h)).2
    · change b + b = 0 → _
      rw [← two_mul, mul_eq_zero, or_iff_right two_ne_zero]
      exact hb

/-- An arbitrary replacement at one free entry preserves the equation. -/
theorem variation_free_entry (h : SolvesVariation a b X D) (i j : Fin 2)
    (hz : ![a, b] i + ![a, b] j = 0) (z : ℂ) :
    ∃ Y, SolvesVariation a b Y D ∧ Y i j = z := by
  let Y : Mat₂ := Matrix.of fun k l => if k = i ∧ l = j then z else X k l
  refine ⟨Y, variation_entries.mpr fun k l => ?_, by simp [Y]⟩
  have he := variation_entries.mp h k l
  by_cases e : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := e
    simpa only [hz, zero_mul] using he
  · simpa only [Y, Matrix.of_apply, ite_eq_right e] using he

/-- This equivalence holds for each D, including D = 0. -/
theorem variation_unique_iff :
    (∃! X, SolvesVariation a b X D) ↔ a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 := by
  constructor
  · rintro ⟨X, h, uniq⟩
    have hn (i j : Fin 2) : ![a, b] i + ![a, b] j ≠ 0 := by
      intro hz
      obtain ⟨Y, hy, he⟩ := variation_free_entry h i j hz (X i j + 1)
      rw [uniq Y hy] at he
      exact one_ne_zero (add_left_cancel ((add_zero (X i j)).trans he)).symm
    exact ⟨fun ha => hn 0 0 (by simp [ha]), fun hb => hn 1 1 (by simp [hb]), hn 0 1⟩
  · rintro ⟨ha, hb, hab⟩
    refine ⟨sylv a b D, sylv_solves ha hb hab D, fun Y hy => ?_⟩
    ext i j
    have hn : ![a, b] i + ![a, b] j ≠ 0 := by
      fin_cases i <;> fin_cases j <;> simp [← two_mul, ha, hb, hab, add_comm b a]
    simpa only [ite_eq_right hn] using variation_entry_cases.mp hy i j

/-- The noncommutative product rule keeps the constant matrix between the factors. -/
theorem mass_variation (hu : HasDerivAt u X 0) (h0 : u 0 = u0 a b) (M : Mat₂) :
    HasDerivAt (fun s => u s * M * u s) (X * M * u0 a b + u0 a b * M * X) 0 := by
  have h := (hu.mul_const M).mul hu
  rw [h0] at h
  exact h

/-- On the regular locus the derivative of any differentiable branch
is the particular quotient of T001-35. -/
theorem regular_root_derivative (hu : HasDerivAt u X 0) (h0 : u 0 = u0 a b)
    (hsq : ∀ s, u s ^ 2 = U s) (hU : HasDerivAt U D 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    X = sylv a b D := by
  have h : ∃! Y, SolvesVariation a b Y D := variation_unique_iff.mpr ⟨ha, hb, hab⟩
  exact h.unique (square_variation hu h0 hsq hU) (sylv_solves ha hb hab D)

/-- With the input tangent supplied by the pion parametrization, the
defined dX of T001-35 is the actual derivative of the rotated mass term. -/
theorem hasDerivAt_dX (hu : DifferentiableAt ℝ u 0) (h0 : u 0 = u0 a b)
    (hsq : ∀ s, u s ^ 2 = U s) (P : Mat₂) (hU : HasDerivAt U (dU a b P) 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (μ₁ μ₂ : ℂ) :
    HasDerivAt (fun s => u s * diagonal ![μ₁, μ₂] * u s) (dX a b μ₁ μ₂ P) 0 := by
  have h := mass_variation hu.hasDerivAt h0 (diagonal ![μ₁, μ₂])
  rw [regular_root_derivative hu.hasDerivAt h0 hsq hU ha hb hab] at h
  exact h

/-- A nonzero mixed input is obstructed at opposite eigenvalues. -/
theorem opposite_no_root_tangent :
    ¬ ∃ X, SolvesVariation 1 (-1) X !![0, 1; 0, 0] := by
  intro h
  have h01 := (variation_compatibility.mp h).2.2 (by norm_num)
  exact one_ne_zero h01.1

/-- At one zero eigenvalue the diagonal tangent is unconstrained,
even for a nonzero compatible input. -/
theorem zero_eigenvalue_family (z : ℂ) :
    SolvesVariation 0 1 !![z, 1; 0, 0] !![0, 1; 0, 0] := by
  apply variation_entries.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- A family of branches of the same constant square. The parameter r
changes the derivative of the mass term while leaving the initial root fixed. -/
theorem opposite_branches (r : ℂ) :
    ∃ v : ℝ → Mat₂, v 0 = u0 1 (-1) ∧ (∀ s, v s ^ 2 = 1) ∧
      HasDerivAt v !![0, r; 0, 0] 0 ∧
      HasDerivAt (fun s => v s * u0 1 0 * v s) !![0, r; 0, 0] 0 := by
  let H : Mat₂ := !![0, r; 0, 0]
  let v : ℝ → Mat₂ := fun s => u0 1 (-1) + s • H
  have hv : HasDerivAt v H 0 := by
    have hlin := ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add (u0 1 (-1))
    rw [one_smul] at hlin
    exact hlin
  have hz : v 0 = u0 1 (-1) := by simp [v]
  refine ⟨v, hz, ?_, hv, ?_⟩
  · intro s
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v, H, u0, Matrix.mul_apply, Fin.sum_univ_two]
  · have he : H * u0 1 0 * u0 1 (-1) + u0 1 (-1) * u0 1 0 * H = H := by
      ext i j
      simp only [u0, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [H]
    have h := mass_variation hv hz (u0 1 0)
    rw [he] at h
    exact h

def root_variation_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.NucleonSpurion.mass_variation"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 211
    lineEnd := 213
  }
  assumptions := ["Ai:2025quf#ASSUMP-01"]
  validityLimits := []
  signedBy := ⟨"Jorge-Alda", "GPT-6.3-Astra", .medium⟩

def dX_variation_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.NucleonSpurion.hasDerivAt_dX"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 214
    lineEnd := 214
  }
  assumptions := ["Ai:2025quf#ASSUMP-01", "Ai:2025quf#ASSUMP-02"]
  validityLimits := []
  signedBy := ⟨"Jorge-Alda", "GPT-6.3-Astra", .medium⟩

end LeanHEP.Topics.StrongCP.NucleonSpurion
