import LeanHEP.Topics.StrongCP.Extensions.T001_140

/-!
Independent checks for R001-140, on the diagonal potential motivated by
Ai:2020ptm#EQ-29. At π the strict and equality regimes have different slopes
and different uniqueness properties.

@philip-soerensen-physics | GPT-6.3-Astra | ultra
-/

open Real Set
open LeanHEP.Topics.StrongCP.Extensions.T001_99
open LeanHEP.Topics.StrongCP.Extensions.T001_110
open LeanHEP.Topics.StrongCP.Extensions.T001_132
open LeanHEP.Topics.StrongCP.Extensions.T001_140

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_140

/-- Four unit weights give a cusp, with the positive derivative on the left. -/
theorem equal_weights_cusp :
    let A : Angles := fun _ => 1
    ¬ UniquePhases A 1 π ∧
    HasDerivWithinAt (minEnergy A 1) (√(1/2)) (Iic π) π ∧
    HasDerivWithinAt (minEnergy A 1) (-√(1/2)) (Ici π) π := by
  let A : Angles := fun _ => 1
  have ha (i : Fin 3) : 0 < A i := one_pos
  have strict : ¬ ∃ j, weight A 1 j ≤ 2 * susceptibility A 1 := by
    rintro ⟨j, hj⟩
    have hw : weight A 1 j = 1 := by
      refine Fin.cases ?_ (fun _ => ?_) j <;> rfl
    rw [hw] at hj
    norm_num [susceptibility, A] at hj
  have hn := mt (differentiableAt_pi ha one_pos).mp strict
  have he : cuspMagnitude 1 (A 0) (A 1) (A 2) = √(1/2) := by
    norm_num [cuspMagnitude, pairCos, pairScale, A]
  have h := (cusp_derivatives_explicit (fun i => (ha i).le) zero_le_one hn).2
  rw [he] at h
  exact ⟨mt (uniquePhases_pi ha one_pos).mp strict, h⟩

/-- With weights (1,3,3,3) the first weight equals twice the susceptibility.
At π the minimum is differentiable and minimizing phases are unique modulo periods. -/
theorem boundary_smooth :
    let A : Angles := fun _ => 3
    weight A 1 0 = 2 * susceptibility A 1 ∧
    UniquePhases A 1 π ∧ DifferentiableAt ℝ (minEnergy A 1) π := by
  let A : Angles := fun _ => 3
  have ha (i : Fin 3) : 0 < A i := by norm_num [A]
  have he : weight A 1 0 = 2 * susceptibility A 1 := by
    norm_num [weight, susceptibility, A]
  exact ⟨he, (uniquePhases_pi ha one_pos).2 ⟨0, he.le⟩,
    (differentiableAt_pi ha one_pos).2 ⟨0, he.le⟩⟩

end LeanHEP.Topics.StrongCP.Audits.R001_140
