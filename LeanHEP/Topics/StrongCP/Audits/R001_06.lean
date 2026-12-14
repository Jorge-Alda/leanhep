/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.PhysicalParityEigenstates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Blind Adversarial Audit Witness for `R001-06` (Reviewing `T001-06`)

`T001-06` is a statement task. Its five theorems in
`LeanHEP/Topics/StrongCP/Claims/PhysicalParityEigenstates.lean` end in `sorry`. This witness
certifies them.

1. **All five statements are true.** Each `r001_06_*_holds` theorem has the hypotheses and
   conclusion of the corresponding `T001-06` theorem and is proved without `sorry`:
   `hidden_parity_in_primed_basis`, `hidden_parity_eigenvalue`, `primed_parity_relations`,
   `parity_general` and `parity_symmetry_physical`.
2. **Non-vacuity (`r001_06_real_model_nonvacuous`):** on `Config = ℝ` with `winding = id`,
   `parity = neg` and `largeGaugeRep = (· + 1)`, the wave functional
   `Ψ x = exp(i θeff x) cos(2πx)` is, for every real `θeff`, a hidden-parity eigenstate with
   eigenvalue `1 * exp(i θeff)` whose primed functional is invariant under `largeGaugeRep`.
   This model satisfies the hypotheses of all five theorems.
3. **The involution hypothesis of `parity_general` is essential
   (`r001_06_parity_general_needs_involution`):** on `Config = ℝ × ZMod 3` with
   `parity (x, n) = (-x, n + 1)` and `largeGaugeRep (x, n) = (x + 1, n - 1)`, all
   `CanonicalGaugeParityData` axioms hold and parity is not involutive. The indicator of
   `n = 0` is an eigenstate with eigenvalue `1 * exp(i·0)`, yet the conclusion of
   `parity_general` fails at `A = (0, 2)`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_06

open LeanHEP.Topics.StrongCP Complex

noncomputable section

variable {Config : Type*} (d : CanonicalGaugeParityData Config) (θeff : ℝ) (Ψ : Config → ℂ)

lemma psi_eq (A : Config) :
    Ψ A = Complex.exp (I * (θeff : ℂ) * (d.winding A : ℂ)) * primedWaveFunctional d θeff Ψ A := by
  rw [primedWaveFunctional, ← mul_assoc, ← Complex.exp_add]
  ring_nf; rw [Complex.exp_zero, one_mul]

theorem r001_06_hidden_parity_in_primed_basis_holds (A : Config) :
    hiddenParityOp d θeff Ψ A = Complex.exp (I * (θeff : ℂ)) * Complex.exp (I * (θeff : ℂ) * (d.winding A : ℂ)) *
      primedWaveFunctional d θeff Ψ (d.largeGaugeRep (d.parity A)) := by
  simp only [hiddenParityOp, primedWaveFunctional, winding_largeGaugeRep_parity]
  rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem r001_06_hidden_parity_eigenvalue_holds (z : ℂ) (h : HiddenParityEigenstate d θeff Ψ z) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ z = σ * Complex.exp (I * (θeff : ℂ)) := by
  obtain ⟨hne, heig⟩ := h
  obtain ⟨A, hA⟩ : ∃ A, Ψ A ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (funext hc)
  have hfun : hiddenParityOp d θeff Ψ = fun B => z * Ψ B := funext heig
  have hlin : hiddenParityOp d θeff (fun B => z * Ψ B) A = z * hiddenParityOp d θeff Ψ A := by simp only [hiddenParityOp]; ring
  have h2 : hiddenParityOp d θeff (hiddenParityOp d θeff Ψ) A = z ^ 2 * Ψ A := by
    rw [hfun, hlin, heig]; ring
  rw [hiddenParityOp_sq] at h2
  have hz : z ^ 2 = Complex.exp (I * (θeff : ℂ)) ^ 2 := by
    rw [← Complex.exp_natCast_mul]
    have := mul_right_cancel₀ hA h2
    rw [← this]; congr 1; push_cast; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with h | h
  · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
  · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul]⟩

lemma eig_pt (σ : ℂ) (A : Config) :
    hiddenParityOp d θeff Ψ A = σ * Complex.exp (I * (θeff : ℂ)) * Ψ A ↔
      primedWaveFunctional d θeff Ψ (d.largeGaugeRep (d.parity A)) = σ * primedWaveFunctional d θeff Ψ A := by
  have hne : Complex.exp (I * (θeff : ℂ)) * Complex.exp (I * (θeff : ℂ) * (d.winding A : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  rw [r001_06_hidden_parity_in_primed_basis_holds, psi_eq d θeff Ψ A, show σ * Complex.exp (I * (θeff : ℂ)) *
      (Complex.exp (I * (θeff : ℂ) * (d.winding A : ℂ)) * primedWaveFunctional d θeff Ψ A) =
      Complex.exp (I * (θeff : ℂ)) * Complex.exp (I * (θeff : ℂ) * (d.winding A : ℂ)) *
        (σ * primedWaveFunctional d θeff Ψ A) by ring]
  exact mul_right_inj' hne

theorem r001_06_primed_parity_relations_holds (hP : Function.Involutive d.parity) (σ : ℂ) (hne : Ψ ≠ 0) :
    let Ψ' := primedWaveFunctional d θeff Ψ
    let shifted := ∀ A, Ψ' (d.largeGaugeRep (d.parity A)) = σ * Ψ' A
    (HiddenParityEigenstate d θeff Ψ (σ * Complex.exp (I * (θeff : ℂ))) ↔ shifted) ∧
    (shifted ↔ ∀ A, Ψ' (d.parity A) = σ * Ψ' (d.largeGaugeRep A)) := by
  intro Ψ' shifted
  have hkey (A : Config) : d.largeGaugeRep (d.parity (d.largeGaugeRep A)) = d.parity A := by
    have := d.rep_parity_involutive (d.parity A)
    rwa [hP A] at this
  refine ⟨⟨fun h A => (eig_pt d θeff Ψ σ A).mp (h.2 A),
    fun h => ⟨hne, fun A => (eig_pt d θeff Ψ σ A).mpr (h A)⟩⟩, ⟨fun h A => ?_, fun h A => ?_⟩⟩
  · have := h (d.largeGaugeRep A); rwa [hkey] at this
  · have := h (d.parity (d.largeGaugeRep (d.parity A)))
    rwa [hP (d.largeGaugeRep (d.parity A)), d.rep_parity_involutive] at this

theorem r001_06_parity_general_holds (hP : Function.Involutive d.parity) (σ : ℂ)
    (h : HiddenParityEigenstate d θeff Ψ (σ * Complex.exp (I * (θeff : ℂ)))) (A : Config) :
    Ψ (d.parity A) = σ * Complex.exp (-I * (θeff : ℂ) * (1 + 2 * (d.winding A : ℂ))) *
      Ψ (d.largeGaugeRep A) := by
  have hs := ((r001_06_primed_parity_relations_holds d θeff Ψ hP σ h.1).2).mp (((r001_06_primed_parity_relations_holds d θeff Ψ hP σ h.1).1).mp h) A
  simp only [primedWaveFunctional, d.winding_parity, d.winding_shift] at hs
  set w := d.winding A
  have hinv : Complex.exp (-I * (θeff : ℂ) * (w : ℂ)) * Complex.exp (-I * (θeff : ℂ) * ((-w : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  calc Ψ (d.parity A)
      = (Complex.exp (-I * (θeff : ℂ) * (w : ℂ)) * Complex.exp (-I * (θeff : ℂ) * ((-w : ℝ) : ℂ))) *
          Ψ (d.parity A) := by rw [hinv, one_mul]
    _ = Complex.exp (-I * (θeff : ℂ) * (w : ℂ)) *
          (Complex.exp (-I * (θeff : ℂ) * ((-w : ℝ) : ℂ)) * Ψ (d.parity A)) := by ring
    _ = Complex.exp (-I * (θeff : ℂ) * (w : ℂ)) *
          (σ * (Complex.exp (-I * (θeff : ℂ) * ((w + 1 : ℝ) : ℂ)) * Ψ (d.largeGaugeRep A))) := by rw [hs]
    _ = σ * (Complex.exp (-I * (θeff : ℂ) * (w : ℂ)) *
          Complex.exp (-I * (θeff : ℂ) * ((w + 1 : ℝ) : ℂ))) * Ψ (d.largeGaugeRep A) := by ring
    _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring

theorem r001_06_parity_symmetry_physical_holds (σ : ℂ) (h : HiddenParityEigenstate d θeff Ψ (σ * Complex.exp (I * (θeff : ℂ))))
    (hGauge : ∀ A, primedWaveFunctional d θeff Ψ (d.largeGaugeRep A) = primedWaveFunctional d θeff Ψ A) :
    (σ = 1 ∨ σ = -1) ∧
    (∀ A, primedWaveFunctional d θeff Ψ (d.parity A) = σ * primedWaveFunctional d θeff Ψ A) ∧
    (∀ A, Ψ (d.parity A) =
      σ * Complex.exp (-2 * I * (θeff : ℂ) * (d.winding A : ℂ)) * Ψ A) := by
  have hpar (A : Config) : primedWaveFunctional d θeff Ψ (d.parity A) = σ * primedWaveFunctional d θeff Ψ A := by
    rw [← hGauge (d.parity A)]; exact (eig_pt d θeff Ψ σ A).mp (h.2 A)
  refine ⟨?_, hpar, fun A => ?_⟩
  · obtain ⟨τ, hτ, hz⟩ := r001_06_hidden_parity_eigenvalue_holds d θeff Ψ _ h
    have hσ : σ = τ := mul_right_cancel₀ (Complex.exp_ne_zero _) hz
    rcases hτ with rfl | rfl
    · exact Or.inl hσ
    · exact Or.inr hσ
  · rw [psi_eq d θeff Ψ (d.parity A), hpar, d.winding_parity, primedWaveFunctional, ← mul_assoc, ← mul_assoc,
      mul_comm (Complex.exp _) σ, mul_assoc σ, ← Complex.exp_add]
    congr 3; push_cast; ring

/-- Explicit model on `ℝ`. -/
def realModel : CanonicalGaugeParityData ℝ where
  parity := fun x => -x
  winding := id
  largeGaugeRep := fun x => x + 1
  winding_shift _ := rfl
  winding_parity _ := rfl
  rep_parity_involutive x := by simp

def realPsi (x : ℝ) : ℂ := Complex.exp (I * (θeff : ℂ) * (x : ℂ)) * (Real.cos (2 * Real.pi * x) : ℂ)

theorem r001_06_real_model_nonvacuous :
    Function.Involutive realModel.parity ∧ realPsi θeff ≠ 0 ∧
      HiddenParityEigenstate realModel θeff (realPsi θeff) (1 * Complex.exp (I * (θeff : ℂ))) ∧
      (∀ A, primedWaveFunctional realModel θeff (realPsi θeff) (realModel.largeGaugeRep A) = primedWaveFunctional realModel θeff (realPsi θeff) A) := by
  have hprimed (x : ℝ) : primedWaveFunctional realModel θeff (realPsi θeff) x = (Real.cos (2 * Real.pi * x) : ℂ) := by
    simp only [primedWaveFunctional, realPsi, realModel, id, ← mul_assoc, ← Complex.exp_add]
    ring_nf; simp
  refine ⟨neg_neg, fun h => ?_, ⟨fun h => ?_, fun x => ?_⟩, fun x => ?_⟩
  · have := congrFun h 0; simp [realPsi] at this
  · have := congrFun h 0; simp [realPsi] at this
  · simp only [hiddenParityOp, realPsi, realModel, id]
    have hc : Real.cos (2 * Real.pi * (-x + 1)) = Real.cos (2 * Real.pi * x) := by
      rw [show 2 * Real.pi * (-x + 1) = -(2 * Real.pi * x) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_neg]
    rw [hc, one_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [hprimed, hprimed]
    simp only [realModel]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- A model without involutive parity. -/
def zmodModel : CanonicalGaugeParityData (ℝ × ZMod 3) where
  parity := fun p => (-p.1, p.2 + 1)
  winding := fun p => p.1
  largeGaugeRep := fun p => (p.1 + 1, p.2 - 1)
  winding_shift _ := rfl
  winding_parity _ := rfl
  rep_parity_involutive p := by
    ext
    · simp
    · simp only; ring

/-- The indicator of the `n = 0` slice. -/
def zmodPsi (p : ℝ × ZMod 3) : ℂ := if p.2 = 0 then 1 else 0

/-- Without `Function.Involutive d.parity`, the conclusion of `parity_general` can fail. -/
theorem r001_06_parity_general_needs_involution :
    ¬ Function.Involutive zmodModel.parity ∧
      HiddenParityEigenstate zmodModel 0 zmodPsi (1 * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) ∧
      ¬ (zmodPsi (zmodModel.parity (0, 2)) =
          1 * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (1 + 2 * (zmodModel.winding (0, 2) : ℂ))) *
            zmodPsi (zmodModel.largeGaugeRep (0, 2))) := by
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  have h20 : (2 : ZMod 3) - 1 ≠ 0 := by decide
  refine ⟨fun h => ?_, ⟨fun h => ?_, fun p => ?_⟩, ?_⟩
  · have := congrArg Prod.snd (h (0, 0))
    simp [zmodModel] at this
    exact absurd this (by decide)
  · have := congrFun h (0, 0)
    simp [zmodPsi] at this
  · simp only [hiddenParityOp, zmodModel, zmodPsi]
    have : p.2 + 1 - 1 = p.2 := by ring
    simp [this]
  · simp [zmodPsi, zmodModel, h21, h20]

end

end LeanHEP.Topics.StrongCP.Audits.R001_06
