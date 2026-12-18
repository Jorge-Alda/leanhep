import LeanHEP.Topics.StrongCP.Extensions.T001_83

/-! # Support symmetry for a finite sum of lattice shifts

The coefficient function and the finite summation set are independent arguments of
`periodicLatticeOp`. With constant unit coefficients and summation set `{1}`,
the operator sends each coordinate vector to the next one.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_83

open LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet
open scoped ComplexConjugate InnerProductSpace lp

/-- The coefficient symmetry holds at every integer, yet the forward and reverse
matrix elements for the coordinate vectors at 0 and 1 differ. -/
theorem oneSidedShift_matrix_elements :
    let h : ℤ → ℂ := fun _ => 1
    let H := periodicLatticeOp {1} h
    let a : ℓ²(ℤ, ℂ) := lp.single 2 0 1
    let b : ℓ²(ℤ, ℂ) := lp.single 2 1 1
    (∀ k, h (-k) = conj (h k)) ∧ (-1 : ℤ) ∉ ({1} : Finset ℤ) ∧
      ⟪H a, b⟫_ℂ = 1 ∧ ⟪a, H b⟫_ℂ = 0 := by
  dsimp only
  simp [periodicLatticeOp, shiftL2_single, lp.inner_single_left, lp.single_apply,
    RCLike.inner_apply]

end LeanHEP.Topics.StrongCP.Audits.R001_83
