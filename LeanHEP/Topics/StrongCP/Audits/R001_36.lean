import LeanHEP.Topics.StrongCP.Extensions.T001_36

open LeanHEP.Topics.StrongCP.SectorWeights

namespace LeanHEP.Topics.StrongCP.Audits.R001_36

theorem contracting_generator :
    SectorMultiplicative (fun k : ℤ => ((1 / 2 : ℝ) : ℂ) ^ k) ∧
    ‖((1 / 2 : ℝ) : ℂ) ^ (-1 : ℤ)‖ = 2 := by
  constructor
  · exact (sectorMultiplicative_iff _).mpr
      (Or.inr ⟨((1 / 2 : ℝ) : ℂ), by norm_num, fun _ => rfl⟩)
  · norm_num [norm_zpow]

end LeanHEP.Topics.StrongCP.Audits.R001_36
