/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Canonical Quantization Hidden Parity Operator (`Ai:2024vfa`)

Complete worked formalization and kernel-verified proof of the projective involution
identity `P̂² Ψ[A] = exp(2 i (θ - θ_Π)) Ψ[A]` from Section 10 of:
- `Ai:2024vfa` (`arXiv:2403.00747v1`, `torus.tex:L746-L800`).

This module serves as a `sorry`-free reference example for citizen scientists.
-/

namespace LeanHEP.Topics.StrongCP

/--
**Assumption Bundle:** Spatial gauge-field configuration space equipped with spatial parity `P`,
Chern–Simons winding functional `W`, and an involution-compatible unit large gauge transformation `Ũ⁽¹⁾`.
- **Inspire Key:** `Ai:2024vfa` (`arXiv:2403.00747v1`)
- **LaTeX Source:** `torus.tex:L756-L772` (`Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02`)
-/
structure CanonicalGaugeParityData (Config : Type*) where
  /-- Spatial parity transformation `A ↦ A^P` (`torus.tex:L751-L753`). -/
  parity : Config → Config
  /-- Chern–Simons functional `W[A]` (`torus.tex:L757`). -/
  winding : Config → ℝ
  /-- Representative unit-winding large gauge transformation `Ũ⁽¹⁾` (`torus.tex:L770-L772`). -/
  largeGaugeRep : Config → Config
  /-- `W[Ũ⁽¹⁾ A] = W[A] + 1` (`torus.tex:L757`). -/
  winding_shift : ∀ A : Config, winding (largeGaugeRep A) = winding A + 1
  /-- `W[A^P] = -W[A]` (`torus.tex:L761`, `eq:W_AP`). -/
  winding_parity : ∀ A : Config, winding (parity A) = -winding A
  /-- `Ũ⁽¹⁾ (Ũ⁽¹⁾ A^P)^P = A` (`torus.tex:L771`, `eq:Utilde`). -/
  rep_parity_involutive :
    ∀ A : Config, largeGaugeRep (parity (largeGaugeRep (parity A))) = A

/--
**Definition:** Modified parity operator `(P̂ Ψ)[A] = exp(2 i θ_eff W[A]) Ψ[Ũ⁽¹⁾ A^P]`
acting on wave functionals `Ψ : Config → ℂ`, with `θ_eff = θ - θ_Π`.
- **Inspire Key:** `Ai:2024vfa` (`arXiv:2403.00747v1`)
- **LaTeX Source:** `torus.tex:L774-L776` (`Ai:2024vfa#DEF-01`, `eq:Pdef`)
-/
noncomputable def hiddenParityOp {Config : Type*}
    (d : CanonicalGaugeParityData Config) (θeff : ℝ) (Ψ : Config → ℂ) : Config → ℂ :=
  fun A =>
    Complex.exp (2 * Complex.I * (θeff : ℂ) * (d.winding A : ℂ)) *
      Ψ (d.largeGaugeRep (d.parity A))

/-- Helper identity `W[Ũ⁽¹⁾ A^P] = 1 - W[A]` (`torus.tex:L797`). -/
lemma winding_largeGaugeRep_parity {Config : Type*}
    (d : CanonicalGaugeParityData Config) (A : Config) :
    d.winding (d.largeGaugeRep (d.parity A)) = 1 - d.winding A := by
  rw [d.winding_shift, d.winding_parity]
  ring

/--
**Verified Theorem:** Applying the modified parity operator `P̂` twice cancels the
field-dependent Chern–Simons functional `W[A]` and yields the constant phase `exp(2 i θ_eff)`:
`(P̂ (P̂ Ψ))[A] = exp(2 i (θ - θ_Π)) Ψ[A]`.
- **Inspire Key:** `Ai:2024vfa` (`arXiv:2403.00747v1`)
- **LaTeX Source:** `torus.tex:L792-L800` (`Ai:2024vfa#EQ-01`, `eq:P2diag`)
- **Assumptions:** `Ai:2024vfa#ASSUMP-01`, `Ai:2024vfa#ASSUMP-02`
- **Signed-By:** `@Jorge-Alda` | `model: Gemini 4 Carbon` | `effort: medium`
-/
theorem hiddenParityOp_sq {Config : Type*}
    (d : CanonicalGaugeParityData Config) (θeff : ℝ) (Ψ : Config → ℂ) (A : Config) :
    hiddenParityOp d θeff (hiddenParityOp d θeff Ψ) A =
      Complex.exp (2 * Complex.I * (θeff : ℂ)) * Ψ A := by
  simp only [hiddenParityOp, winding_largeGaugeRep_parity, d.rep_parity_involutive]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf

def hiddenParityOp_sq_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.hiddenParityOp_sq"
  kind := .equation
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 798
    lineEnd := 800
    latexLabel := some "eq:P2diag"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-01", "Ai:2024vfa#ASSUMP-02"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "Gemini 4 Carbon"
    reasoningEffort := .medium
  }

end LeanHEP.Topics.StrongCP
