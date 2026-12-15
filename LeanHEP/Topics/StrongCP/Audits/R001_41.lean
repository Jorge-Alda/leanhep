import LeanHEP.Topics.StrongCP.Extensions.T001_41

open LeanHEP.Topics.StrongCP.GaussLaw

namespace LeanHEP.Topics.StrongCP.Audits.R001_41

theorem scalar_commutes {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Q : V →L[ℂ] V) : Commute (Complex.I • (1 : V →L[ℂ] V)) Q :=
  (Commute.one_left Q).smul_left Complex.I

theorem imaginary_generator (t : ℝ) :
    ∃ Q : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ),
      Q (1, 0) = (1, 0) ∧ Q (0, 1) = 0 ∧
      (jointKernel (fun _ : Unit => Q.toLinearMap)).map
        (boundedEvolution (Complex.I • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) t).toLinearMap =
        jointKernel (fun _ : Unit => Q.toLinearMap) := by
  let Q : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := (ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0
  exact ⟨Q, rfl, rfl, boundedEvolution_map_jointKernel _ (fun _ : Unit => Q)
    (fun _ => scalar_commutes Q) t⟩

end LeanHEP.Topics.StrongCP.Audits.R001_41
