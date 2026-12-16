import LeanHEP.Topics.StrongCP.Extensions.T001_59

/-!
# Adversarial Audit Witness for R001-59 (Auditing T001-59)

Concrete non-vacuity and separation witnesses for `LeanHEP.Topics.StrongCP.Extensions.T001_59`:
1. Full joint satisfiability (non-vacuity) of `eq_smul_of_connected` on `E2` with
   `U = LinearMap.id`, `H = swapOp`, `e = ![e0, e1]`, `c = ![1, 1]`, verifying all hypotheses
   (`PreservesInner`, commutation, eigenbasis, algebraic span = `⊤`, and `swapOp_connected`)
   simultaneously and applying `eq_smul_of_connected`.
2. Concrete separation and orthogonality witnesses: `distinct_bloch_angles`,
   `inner_eq_zero_of_phase_ne` (`⟪e0, e1⟫_ℂ = 0`), `hdiag_no_cross_edge`,
   `superposition_not_eigen`, and `swapOp_couples_sectors`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_59

open LeanHEP.Topics.StrongCP.CommonBlochAngle
open scoped InnerProductSpace

/-- Full non-vacuity witness for `eq_smul_of_connected`: on `E2`, `U = id`, `H = swapOp`,
`e = ![e0, e1]`, and `c = ![1, 1]` satisfy every hypothesis simultaneously, and
`eq_smul_of_connected` yields `∀ x : E2, (LinearMap.id : E2 →ₗ[ℂ] E2) x = (1 : ℂ) • x`. -/
theorem witness_eq_smul_of_connected_nonvacuous :
    PreservesInner (LinearMap.id : E2 →ₗ[ℂ] E2) ∧
    (∀ x : E2, swapOp ((LinearMap.id : E2 →ₗ[ℂ] E2) x) =
      (LinearMap.id : E2 →ₗ[ℂ] E2) (swapOp x)) ∧
    (∀ i : Fin 2, (LinearMap.id : E2 →ₗ[ℂ] E2) (![e0, e1] i) = (![(1 : ℂ), 1] i) • ![e0, e1] i) ∧
    Submodule.span ℂ (Set.range (![e0, e1] : Fin 2 → E2)) = ⊤ ∧
    (∀ i j : Fin 2, Relation.ReflTransGen (HamAdj swapOp ![e0, e1]) i j) ∧
    (∀ x : E2, (LinearMap.id : E2 →ₗ[ℂ] E2) x = (1 : ℂ) • x) := by
  have hU : PreservesInner (LinearMap.id : E2 →ₗ[ℂ] E2) := fun _ _ => rfl
  have hHU : ∀ x : E2, swapOp ((LinearMap.id : E2 →ₗ[ℂ] E2) x) =
      (LinearMap.id : E2 →ₗ[ℂ] E2) (swapOp x) := fun _ => rfl
  have he : ∀ i : Fin 2, (LinearMap.id : E2 →ₗ[ℂ] E2) (![e0, e1] i) =
      (![(1 : ℂ), 1] i) • ![e0, e1] i := by
    intro i; fin_cases i <;> simp
  have hspan : Submodule.span ℂ (Set.range (![e0, e1] : Fin 2 → E2)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • e0 + x 1 • e1 := by
      ext i; fin_cases i <;> simp [e0, e1]
    rw [hx]
    have h0 : e0 ∈ Submodule.span ℂ (Set.range (![e0, e1] : Fin 2 → E2)) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h1 : e1 ∈ Submodule.span ℂ (Set.range (![e0, e1] : Fin 2 → E2)) :=
      Submodule.subset_span ⟨1, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ (x 0) h0) (Submodule.smul_mem _ (x 1) h1)
  have hconn := swapOp_connected
  have hres : ∀ x : E2, (LinearMap.id : E2 →ₗ[ℂ] E2) x = (1 : ℂ) • x := by
    intro x
    exact eq_smul_of_connected hU hHU he hspan hconn 0 x
  exact ⟨hU, hHU, he, hspan, hconn, hres⟩

/-- Separation and orthogonality witnesses on `E2`:
- `Ushift` and `Hdiag` commute with simple spectrum yet `Ushift` is not scalar,
- `⟪e0, e1⟫_ℂ = 0` via `inner_eq_zero_of_phase_ne`,
- `⟪e0, Hdiag e1⟫_ℂ = 0` (disconnected Hamiltonian graph),
- `e0 + e1` is an eigenvector of `id` but not of `Ushift`,
- non-commuting symmetric `swapOp` couples `e0` and `e1` (`⟪e0, swapOp e1⟫_ℂ ≠ 0`). -/
theorem witness_separation_and_orthogonality :
    (¬ ∃ c : ℂ, ∀ x : E2, Ushift x = c • x) ∧
    ⟪e0, e1⟫_ℂ = 0 ∧
    ⟪e0, Hdiag e1⟫_ℂ = 0 ∧
    ((LinearMap.id : E2 →ₗ[ℂ] E2) (e0 + e1) = (1 : ℂ) • (e0 + e1) ∧
      ¬ ∃ c : ℂ, Ushift (e0 + e1) = c • (e0 + e1)) ∧
    ⟪e0, swapOp e1⟫_ℂ ≠ 0 := by
  exact ⟨ushift_not_scalar,
    inner_eq_zero_of_phase_ne ushift_preservesInner ushift_e0 ushift_e1 bloch_phases_ne,
    hdiag_no_cross_edge,
    superposition_not_eigen,
    swapOp_couples_sectors⟩

end LeanHEP.Topics.StrongCP.Audits.R001_59
