import LeanHEP.Topics.StrongCP.Extensions.T001_40

open LeanHEP.Topics.StrongCP.RotorWinding

namespace LeanHEP.Topics.StrongCP.Audits.R001_40

open Real

theorem crossing_the_cut :
    -3 * π / 2 ∈ LiftedDisplacements 0 2 (3 * π / 4) (-3 * π / 4) ∧
    π / 2 ∈ LiftedDisplacements 0 2 (3 * π / 4) (-3 * π / 4) := by
  rw [liftedDisplacements_eq _ _ _ _ (by norm_num)]
  constructor
  · exact ⟨0, by push_cast; ring⟩
  · exact ⟨1, by push_cast; ring⟩

end LeanHEP.Topics.StrongCP.Audits.R001_40
