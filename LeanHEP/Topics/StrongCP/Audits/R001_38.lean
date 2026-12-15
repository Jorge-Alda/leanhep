import LeanHEP.Topics.StrongCP.Extensions.T001_38

open LeanHEP.Topics.StrongCP.MomentumShift

namespace LeanHEP.Topics.StrongCP.Audits.R001_38

open Complex

theorem translation_phase (θ : ℝ) :
    ∀ (n : ℤ) (x : ℝ),
      exp (I * θ * (((Equiv.addRight (1 : ℝ)) ^ n) x : ℝ)) =
        exp (I * n * θ) * exp (I * θ * x) := by
  apply (bloch_iff (Equiv.addRight (1 : ℝ)) id (fun _ => rfl) θ
    (fun x => exp (I * θ * x))).mpr
  intro x
  simp only [id_eq, ← Complex.exp_add, neg_add_cancel]

end LeanHEP.Topics.StrongCP.Audits.R001_38
