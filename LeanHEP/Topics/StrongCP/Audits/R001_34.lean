import LeanHEP.Topics.StrongCP.Extensions.T001_34

open LeanHEP.Topics.StrongCP.SpurionPhases

namespace LeanHEP.Topics.StrongCP.Audits.R001_34

theorem affine_shift :
    SpurionCovariant 2 (fun θ α => 2 * θ + 1 * α + 5) ∧
    (2 * (2 : ℝ) + 2 + 5) = (2 * 1 + 3 + 5) + 1 := by
  exact ⟨(affine_covariant_iff (by decide : (2 : ℕ) ≠ 0) 2 1 5).mpr (by norm_num),
    by norm_num⟩

theorem zero_flavours : SpurionCovariant 0 (fun _ _ => 0) := by
  intro θ α β
  simp

end LeanHEP.Topics.StrongCP.Audits.R001_34
