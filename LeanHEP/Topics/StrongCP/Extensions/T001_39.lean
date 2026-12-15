/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Evolution of the Gauss-law joint kernel

In `Ai:2024vfa` (`torus.tex`, lines 614–620), the admissible smearings have
vanishing boundary term. The paper identifies their charges with the constraints
and invokes commutation with the Hamiltonian. Here the index type ranges over the
admissible smearings. The results concern everywhere-defined linear maps.

Signed by `@arossia94` · `gpt-6.2-astra` · `max`.
-/

namespace LeanHEP.Topics.StrongCP.GaussLaw

variable {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- States annihilated by every charge in the given family. -/
def jointKernel (Q : ι → Module.End 𝕜 V) : Submodule 𝕜 V :=
  ⨅ i, LinearMap.ker (Q i)

/-- A Hamiltonian commuting with each charge preserves their common kernel.
The charges may be indexed by an arbitrary set of admissible smearings. -/
theorem jointKernel_invariant (Q : ι → Module.End 𝕜 V) (H : Module.End 𝕜 V)
    (h : ∀ i, Commute H (Q i)) : jointKernel Q ∈ H.invtSubmodule := by
  intro v hv
  change H v ∈ ⨅ i, LinearMap.ker (Q i)
  refine (Submodule.mem_iInf _).mpr fun i => ?_
  have hv₀ : Q i v = 0 := (Submodule.mem_iInf _).mp hv i
  change Q i (H v) = 0
  calc
    Q i (H v) = H (Q i v) := LinearMap.congr_fun (h i).eq.symm v
    _ = 0 := by rw [hv₀, map_zero]

/-- Every polynomial in the same Hamiltonian preserves the constraints. -/
theorem jointKernel_polynomial_invariant (Q : ι → Module.End 𝕜 V) (H : Module.End 𝕜 V)
    (h : ∀ i, Commute H (Q i)) (p : Polynomial 𝕜) :
    jointKernel Q ∈ (Polynomial.aeval H p).invtSubmodule := by
  intro v hv
  exact Polynomial.aeval_apply_smul_mem_of_le_comap hv p H (jointKernel_invariant Q H h)

/-- For a supplied evolution family, pointwise commutation with each charge is sufficient. -/
theorem jointKernel_evolution_invariant {T : Type*}
    (Q : ι → Module.End 𝕜 V) (U : T → Module.End 𝕜 V)
    (h : ∀ t i, Commute (U t) (Q i)) (t : T) : jointKernel Q ∈ (U t).invtSubmodule :=
  jointKernel_invariant Q (U t) (h t)

/-- With the sign convention Q = G − S, a conserved full charge preserves the bulk
kernel under H precisely when the surface term commutes with H on that kernel. -/
theorem bulk_kernel_invariant_iff (H G S : Module.End 𝕜 V) (h : Commute H (G - S)) :
    LinearMap.ker G ∈ H.invtSubmodule ↔ ∀ v ∈ LinearMap.ker G, S (H v) = H (S v) := by
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine forall_congr' fun v => forall_congr' fun hv => ?_
  have hc := LinearMap.congr_fun h.eq v
  change H (G v - S v) = G (H v) - S (H v) at hc
  rw [map_sub, LinearMap.mem_ker.mp hv, map_zero, zero_sub] at hc
  rw [LinearMap.mem_ker, sub_eq_iff_eq_add.mp hc.symm, add_comm, ← sub_eq_add_neg, sub_eq_zero]

/-- The coordinate swap commutes with the sum of the identity and the swap, whose
kernel contains the antidiagonal. It takes the second basis vector out of the
kernel of first-coordinate projection. -/
theorem boundary_term_counterexample :
    ∃ A G S : Module.End ℂ (ℂ × ℂ),
      S ≠ 0 ∧ G - S ≠ 0 ∧ LinearMap.ker (G - S) ≠ ⊥ ∧
        Commute A (G - S) ∧ LinearMap.ker G ∉ A.invtSubmodule := by
  let A : Module.End ℂ (ℂ × ℂ) := (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap
  let G : Module.End ℂ (ℂ × ℂ) := (LinearMap.fst ℂ ℂ ℂ).prod 0
  let Q : Module.End ℂ (ℂ × ℂ) := 1 + A
  refine ⟨A, G, G - Q, ?_⟩
  rw [sub_sub_cancel]
  refine ⟨?_, ?_, ?_, (Commute.one_right A).add_right (Commute.refl A), ?_⟩
  · intro h
    have hc := congrArg (fun f : Module.End ℂ (ℂ × ℂ) => (f (0, 1)).1) h
    change 0 - (0 + 1) = (0 : ℂ) at hc
    simp at hc
  · intro h
    have hc := congrArg (fun f : Module.End ℂ (ℂ × ℂ) => (f (0, 1)).1) h
    change 0 + 1 = (0 : ℂ) at hc
    simp at hc
  · intro h
    have hv : ((1, -1) : ℂ × ℂ) ∈ LinearMap.ker Q := by
      change ((1 : ℂ) + -1, (-1 : ℂ) + 1) = (0, 0)
      simp
    rw [h, Submodule.mem_bot] at hv
    exact one_ne_zero (congrArg Prod.fst hv : (1 : ℂ) = 0)
  · intro h
    have hv : ((0, 1) : ℂ × ℂ) ∈ LinearMap.ker G := rfl
    have hav := (A.mem_invtSubmodule_iff_forall_mem_of_mem.mp h) _ hv
    exact one_ne_zero (congrArg Prod.fst (LinearMap.mem_ker.mp hav) : (1 : ℂ) = 0)

/-- Source of the operator implication in the Gauss-law argument. -/
def jointKernel_invariant_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.GaussLaw.jointKernel_invariant"
  kind := .claim
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 615
    lineEnd := 620
    latexLabel := some "H:Q:commute"
  }
  validityLimits := ["Ai:2024vfa#LIMIT-05"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .max⟩

end LeanHEP.Topics.StrongCP.GaussLaw
