/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Defs.CanonicalParity

/-!
# Ordinary parity in the diagonal basis

T001-06, Ai:2024vfa (arXiv:2403.00747v1), `torus.tex:L802-L826`.
We work with an individual hidden-parity eigenstate. No nondegeneracy of
the Hamiltonian or simultaneous diagonalization theorem is assumed here.
The representative and winding conventions are Ai:2024vfa#ASSUMP-01 and
Ai:2024vfa#ASSUMP-02. Write θeff for θ − θΠ.
-/

namespace LeanHEP.Topics.StrongCP

variable {Config : Type*} (d : CanonicalGaugeParityData Config) (θeff : ℝ) (Ψ : Config → ℂ)

/-- Invert eq:Psi_vs_Psiprime (Ai:2024vfa, torus.tex L711–713). -/
noncomputable def primedWaveFunctional (A : Config) : ℂ :=
  Complex.exp (-Complex.I * (θeff : ℂ) * (d.winding A : ℂ)) * Ψ A

/-- The eigenvalue equation, with the zero vector explicitly excluded. -/
def HiddenParityEigenstate (eigenvalue : ℂ) : Prop :=
  Ψ ≠ 0 ∧ ∀ A, hiddenParityOp d θeff Ψ A = eigenvalue * Ψ A

/-- Ai:2024vfa, torus.tex L802–808, eq:hatPPsiprime. -/
theorem hidden_parity_in_primed_basis (A : Config) :
    hiddenParityOp d θeff Ψ A =
      Complex.exp (Complex.I * (θeff : ℂ)) *
      Complex.exp (Complex.I * (θeff : ℂ) * (d.winding A : ℂ)) *
      primedWaveFunctional d θeff Ψ (d.largeGaugeRep (d.parity A)) := by
  unfold hiddenParityOp primedWaveFunctional
  rw [winding_largeGaugeRep_parity, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The two possible eigenvalues follow from eq:P2diag (torus.tex L798–809). -/
theorem hidden_parity_eigenvalue (z : ℂ) (h : HiddenParityEigenstate d θeff Ψ z) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ z = σ * Complex.exp (Complex.I * (θeff : ℂ)) := by
  obtain ⟨A, hA⟩ := Function.ne_iff.mp h.1
  have hs : z ^ 2 = Complex.exp (Complex.I * (θeff : ℂ)) ^ 2 := by
    apply mul_right_cancel₀ (show Ψ A ≠ 0 from hA)
    calc
      z ^ 2 * Ψ A = z * hiddenParityOp d θeff Ψ A := by rw [h.2 A]; ring
      _ = hiddenParityOp d θeff (hiddenParityOp d θeff Ψ) A := by
        change _ = Complex.exp (2 * Complex.I * (θeff : ℂ) * (d.winding A : ℂ)) *
          hiddenParityOp d θeff Ψ (d.largeGaugeRep (d.parity A))
        rw [h.2 (d.largeGaugeRep (d.parity A))]
        unfold hiddenParityOp
        ring
      _ = _ := by
        rw [hiddenParityOp_sq, sq, ← Complex.exp_add]
        congr 2
        ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hz | hz
  · exact ⟨1, Or.inl rfl, by rw [one_mul, hz]⟩
  · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, hz]⟩

/-- Cancel the two nonzero basis phases. This step does not use involutivity of P. -/
private theorem shifted_iff (σ : ℂ) (hne : Ψ ≠ 0) :
    HiddenParityEigenstate d θeff Ψ (σ * Complex.exp (Complex.I * (θeff : ℂ))) ↔
      ∀ A, primedWaveFunctional d θeff Ψ (d.largeGaugeRep (d.parity A)) =
        σ * primedWaveFunctional d θeff Ψ A := by
  rw [HiddenParityEigenstate, and_iff_right hne]
  refine forall_congr' fun A => ?_
  rw [hidden_parity_in_primed_basis]
  have restore : Complex.exp (Complex.I * (θeff : ℂ) * (d.winding A : ℂ)) *
      primedWaveFunctional d θeff Ψ A = Ψ A := by
    rw [primedWaveFunctional, ← mul_assoc, ← Complex.exp_add]
    ring_nf
    simp
  conv_lhs =>
    rhs
    rw [← restore, mul_comm σ, mul_mul_mul_comm]
  exact mul_right_inj' (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))

/--
Ai:2024vfa, torus.tex L810–816, eq:Psi'_P and eq:WtildeUinvA.
For the chosen representative U, (UP)² = 1 and P² = 1 imply (PUP)⁻¹ = U.
Thus U A represents the inverse parity-transformed gauge action in the paper,
and its winding shift is exactly `d.winding_shift`.
-/
theorem primed_parity_relations (hP : Function.Involutive d.parity) (σ : ℂ)
    (hne : Ψ ≠ 0) :
    let Ψ' := primedWaveFunctional d θeff Ψ
    let shifted := ∀ A, Ψ' (d.largeGaugeRep (d.parity A)) = σ * Ψ' A
    (HiddenParityEigenstate d θeff Ψ (σ * Complex.exp (Complex.I * (θeff : ℂ))) ↔ shifted) ∧
    (shifted ↔ ∀ A, Ψ' (d.parity A) = σ * Ψ' (d.largeGaugeRep A)) := by
  refine ⟨shifted_iff d θeff Ψ σ hne, ?_⟩
  constructor
  · intro h A
    have hu := d.rep_parity_involutive (d.parity A)
    rw [hP A] at hu
    simpa only [hu] using h (d.largeGaugeRep A)
  · intro h A
    simpa only [hP _, d.rep_parity_involutive] using
      h (d.parity (d.largeGaugeRep (d.parity A)))

/-- Undo the basis change on both sides, keeping the winding of the second argument. -/
private theorem parity_phase (σ : ℂ) (A B : Config)
    (h : primedWaveFunctional d θeff Ψ (d.parity A) = σ * primedWaveFunctional d θeff Ψ B) :
    Ψ (d.parity A) = σ * Complex.exp
      (-Complex.I * (θeff : ℂ) * ((d.winding B : ℂ) + (d.winding A : ℂ))) * Ψ B := by
  unfold primedWaveFunctional at h
  rw [d.winding_parity, Complex.ofReal_neg] at h
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-Complex.I * (θeff : ℂ) * -(d.winding A : ℂ)))
  rw [h, mul_assoc σ, mul_left_comm _ σ, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
  ring_nf

/-- General eigenstates retain a gauge shift (torus.tex L818–820, eq:Parity_general). -/
theorem parity_general (hP : Function.Involutive d.parity) (σ : ℂ)
    (h : HiddenParityEigenstate d θeff Ψ (σ * Complex.exp (Complex.I * (θeff : ℂ))))
    (A : Config) :
    Ψ (d.parity A) = σ *
      Complex.exp (-Complex.I * (θeff : ℂ) * (1 + 2 * (d.winding A : ℂ))) *
      Ψ (d.largeGaugeRep A) := by
  have laws := primed_parity_relations d θeff Ψ hP σ h.1
  have hp := parity_phase d θeff Ψ σ A (d.largeGaugeRep A) (laws.2.mp (laws.1.mp h) A)
  rw [d.winding_shift, Complex.ofReal_add, Complex.ofReal_one] at hp
  convert hp using 1
  ring_nf

/--
Ai:2024vfa, torus.tex L821–826, eq:parity_symmetry_physical.
Only invariance under the chosen unit-winding representative is needed here.
The physical restriction on Ψ' is explicit and applies in the diagonal basis.
- **Statement by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem parity_symmetry_physical (σ : ℂ)
    (h : HiddenParityEigenstate d θeff Ψ (σ * Complex.exp (Complex.I * (θeff : ℂ))))
    (hGauge : ∀ A, primedWaveFunctional d θeff Ψ (d.largeGaugeRep A) =
      primedWaveFunctional d θeff Ψ A) :
    (σ = 1 ∨ σ = -1) ∧
    (∀ A, primedWaveFunctional d θeff Ψ (d.parity A) = σ * primedWaveFunctional d θeff Ψ A) ∧
    (∀ A, Ψ (d.parity A) =
      σ * Complex.exp (-2 * Complex.I * (θeff : ℂ) * (d.winding A : ℂ)) * Ψ A) := by
  obtain ⟨τ, hτ, heq⟩ := hidden_parity_eigenvalue d θeff Ψ _ h
  have hσ := mul_right_cancel₀ (Complex.exp_ne_zero _) heq
  have shifted := (shifted_iff d θeff Ψ σ h.1).mp h
  have hp (A : Config) : primedWaveFunctional d θeff Ψ (d.parity A) =
      σ * primedWaveFunctional d θeff Ψ A := by
    rw [← hGauge (d.parity A)]
    exact shifted A
  refine ⟨hσ.symm ▸ hτ, hp, fun A => ?_⟩
  convert parity_phase d θeff Ψ σ A A (hp A) using 1
  ring_nf

def parity_symmetry_physical_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.parity_symmetry_physical"
  kind := .equation
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 822
    lineEnd := 826
    latexLabel := some "eq:parity_symmetry_physical"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-01", "Ai:2024vfa#ASSUMP-02", "Ai:2024vfa#ASSUMP-03"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP
