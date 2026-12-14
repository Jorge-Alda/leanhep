/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Auxiliary-field signs on a local phase chart (T001-25)
Signed by @philip-soerensen-physics · GPT-6.3-Astra · max

Ai:2025quf, `clearingcomment.tex:L177,L180–182,L222–249`. Work with lifted
eigenphases, so P = Tr Φ is a real sum. The two logarithms on this chart
have traces iP and -iP. There is no global choice of a matrix logarithm here.
-/

namespace LeanHEP.Topics.StrongCP.AuxiliaryPhase

open Complex

/-- Coefficient A = N_c/(a fπ²). The printed coupling has s = -1. -/
noncomputable def sector (A s P ξ q : ℝ) : ℝ := A * q ^ 2 + s * q * P - ξ * q

theorem printed_log (P q : ℝ) :
    I / 2 * q * (I * P - (-I * P)) = -((q : ℂ) * P) := by
  linear_combination (q : ℂ) * P * Complex.I_sq

/-- Each phase is lifted by 2β when multiplying the eigenvalue by exp(2iβ). -/
theorem lift_phase (φ β : ℝ) :
    Complex.exp (I * ((φ + 2 * β : ℝ) : ℂ)) =
      Complex.exp (2 * I * β) * Complex.exp (I * φ) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem change {n : ℕ} (φ : Fin n → ℝ) (A s ξ q β : ℝ) :
    sector A s (∑ j, (φ j + 2 * β)) (ξ + 2 * n * β) q -
      sector A s (∑ j, φ j) ξ q = 2 * n * β * q * (s - 1) := by
  simp only [sector, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- A symmetry must work for all rotations and all auxiliary fields. -/
theorem invariant_iff {n : ℕ} (hn : 0 < n) (φ : Fin n → ℝ) (A s ξ : ℝ) :
    (∀ β q : ℝ, sector A s (∑ j, (φ j + 2 * β)) (ξ + 2 * n * β) q =
      sector A s (∑ j, φ j) ξ q) ↔ s = 1 := by
  constructor
  · intro h
    have e := change φ A s ξ 1 1
    rw [h, sub_self] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (by positivity))
  · rintro rfl β q
    apply sub_eq_zero.mp
    rw [change, sub_self, mul_zero]

theorem printed_change {n : ℕ} (φ : Fin n → ℝ) (A ξ q β : ℝ) :
    sector A (-1) (∑ j, (φ j + 2 * β)) (ξ + 2 * n * β) q -
      sector A (-1) (∑ j, φ j) ξ q = -4 * n * β * q := by
  rw [change]
  ring

/-- Eliminate q on either sign branch. The sign of the stationary term
in the Lagrangian is opposite to the potential. -/
theorem complete_square (A s P ξ q : ℝ) (hA : A ≠ 0) (hs : s ^ 2 = 1) :
    sector A s P ξ q = A * (q - (ξ - s * P) / (2 * A)) ^ 2 -
      (P - s * ξ) ^ 2 / (4 * A) := by
  unfold sector
  field_simp
  ring_nf
  simp only [hs]
  ring

/-- The determinant potential −2λ fπ⁴ cos(Tr Φ − η), with η = sξ. -/
noncomputable def detPotential (l f η P : ℝ) : ℝ :=
  -2 * l * f ^ 4 * Real.cos (P - η)

theorem det_slope (l f η P : ℝ) :
    HasDerivAt (detPotential l f η) (2 * l * f ^ 4 * Real.sin (P - η)) P := by
  have hd := (((hasDerivAt_id' P).sub_const η).cos).const_mul (-2 * l * f ^ 4)
  unfold detPotential
  convert hd using 1
  ring

theorem det_curvature (l f η : ℝ) :
    HasDerivAt (fun P => 2 * l * f ^ 4 * Real.sin (P - η)) (2 * l * f ^ 4) η := by
  simpa using (((hasDerivAt_id' η).sub_const η).sin).const_mul (2 * l * f ^ 4)

/-- The stationary potential equals the quadratic term (half the curvature
times squared displacement) for λ = a/(4 N_c fπ²). -/
theorem stationary_matches (Nc a f s P ξ : ℝ) (hNc : 0 < Nc)
    (ha : 0 < a) (hf : 0 < f) (hs : s ^ 2 = 1) :
    let A := Nc / (a * f ^ 2)
    let l := a / (4 * Nc * f ^ 2)
    (-sector A s P ξ ((ξ - s * P) / (2 * A))) =
      (2 * l * f ^ 4) / 2 * (P - s * ξ) ^ 2 := by
  dsimp only
  rw [complete_square _ _ _ _ _ (by positivity) hs, sub_self]
  norm_num
  field_simp

def provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.AuxiliaryPhase.invariant_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 222
    lineEnd := 226
  }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP.AuxiliaryPhase
