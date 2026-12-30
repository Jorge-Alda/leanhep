import LeanHEP.Topics.StrongCP.Extensions.T001_202

/-!
# A period of the matrix constraint on a fixed plane

Independent review of T001-202. We compare the reduced-plane constraint on a
constant profile with the evolution of the four-dimensional matrix kernel.
The source argument assumes a vanishing surface term (Ai:2024vfa, torus.tex
lines 614–620, LIMIT-05 and CLAIM-03).

Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_202

open LeanHEP.Topics.StrongCP.Extensions.T001_187
open LeanHEP.Topics.StrongCP.Extensions.T001_202
open Matrix
open scoped Real Matrix.Norms.Operator

noncomputable section

def samplePlane : PlaneSpec where
  c0 := 0
  gam := 1
  kap := 1
  guu := 3
  guv := 0
  gvv := 1

/-- At s = 0 the constant profile satisfies the constraint everywhere.
For the harmonic potential of frequency four, applying the rephased
Hamiltonian to this profile gives constraint value 3α² at (0, 1). -/
theorem plane_constraint_on_one (α : ℝ) :
    (∀ u v, conjConstraint 0 samplePlane.W (fun _ _ => 1) u v = 0) ∧
    conjConstraint 0 samplePlane.W
      (rephasedHamiltonian samplePlane (fun u _ => 8 * u ^ 2) α (fun _ _ => 1))
      0 1 = 3 * (α : ℂ) ^ 2 := by
  constructor
  · intro u v
    simp [conjConstraint, dv]
  · have h := rephasedHamiltonian_constraint_on_ker samplePlane (fun u _ => 8 * u ^ 2)
        0 α (f := fun _ => 1) contDiff_const (u := 0) (v := 1) (differentiableAt_const _)
    simpa [phaseFactor, samplePlane] using h

/-- At α = 2π and s = 0 all matrix kernel vectors stay in the kernel for
every time t. The same α gives 12π² on the reduced-plane test at (0, 1). -/
theorem full_turn_preserves_matrix_kernel :
    (∀ t : ℝ, ∀ ψ : Fin 4 → ℂ, Gs_mat samplePlane 0 *ᵥ ψ = 0 →
      Gs_mat samplePlane 0 *ᵥ
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_reph_mat samplePlane 4 (2 * π)) *ᵥ ψ) = 0) ∧
    conjConstraint 0 samplePlane.W
      (rephasedHamiltonian samplePlane (fun u _ => 8 * u ^ 2) (2 * π) (fun _ _ => 1))
      0 1 = 12 * (π : ℂ) ^ 2 := by
  constructor
  · apply (trunc4_rephased_classification samplePlane (by norm_num [samplePlane])
        4 (2 * π) 0).2.2.2.1.mpr
    simp [samplePlane, Real.sin_pi]
  · rw [(plane_constraint_on_one (2 * π)).2]
    push_cast
    ring

/-- At α = π and s = 0 the initial vector psi0 is in the matrix kernel.
At t = π/10 its projected component of index 3 in the constraint basis
has norm 3/5. -/
theorem half_turn_leakage :
    Gs_mat samplePlane 0 *ᵥ psi0 = 0 ∧
    ‖(((unitaryPhase4 samplePlane 0)ᴴ * Gs_mat samplePlane 0 *
        NormedSpace.exp ((-Complex.I * ((π / 10 : ℝ) : ℂ)) • H_reph_mat samplePlane 4 π))
      *ᵥ psi0) 3‖ = 3 / 5 := by
  refine ⟨psi0_mem_ker_Gs _ _, ?_⟩
  rw [(trunc4_rephased_classification samplePlane (by norm_num [samplePlane]) 4 π 0).2.1]
  norm_num [samplePlane, show (5 : ℝ) * (π / 10) = π / 2 by ring, Real.sin_pi_div_two]

end

end LeanHEP.Topics.StrongCP.Audits.R001_202
