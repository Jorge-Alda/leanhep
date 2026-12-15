import LeanHEP.Topics.StrongCP.Extensions.T001_39

open LeanHEP.Topics.StrongCP.GaussLaw

namespace LeanHEP.Topics.StrongCP.Audits.R001_39

theorem proper_kernel :
    ∃ Q H : Module.End ℂ (ℂ × ℂ), Commute H Q ∧
      ((0, 1) : ℂ × ℂ) ∈ LinearMap.ker Q ∧
      ((1, 0) : ℂ × ℂ) ∉ LinearMap.ker Q ∧
      H (0, 1) = (0, 1) ∧ H (1, 0) = (2, 0) ∧
      jointKernel (fun _ : Unit => Q) ∈ H.invtSubmodule := by
  let Q : Module.End ℂ (ℂ × ℂ) := (LinearMap.fst ℂ ℂ ℂ).prod 0
  have hc : Commute (1 + Q) Q := (Commute.one_left Q).add_left (Commute.refl Q)
  refine ⟨Q, 1 + Q, hc, rfl, ?_, ?_, ?_, jointKernel_invariant _ _ (fun _ => hc)⟩
  · intro h
    exact one_ne_zero (congrArg Prod.fst (LinearMap.mem_ker.mp h) : (1 : ℂ) = 0)
  · change ((0 : ℂ) + 0, (1 : ℂ) + 0) = (0, 1)
    simp
  · change ((1 : ℂ) + 1, (0 : ℂ) + 0) = (2, 0)
    norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_39
