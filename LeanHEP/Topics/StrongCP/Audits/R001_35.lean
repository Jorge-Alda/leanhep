import LeanHEP.Topics.StrongCP.Extensions.T001_35

open LeanHEP.Topics.StrongCP.NucleonSpurion

namespace LeanHEP.Topics.StrongCP.Audits.R001_35

open Real

theorem nonzero_at_cosine_zero :
    cos (π / 2) = 0 ∧ (Kang 2 2 π 0 0).re = -2 := by
  have h := Kang_re_xi_zero (m := 2) (β := π) (by norm_num)
    (by rw [sin_pi_div_two]; norm_num)
  exact ⟨cos_pi_div_two, by rw [h.2.2.1, sin_pi_div_two, mul_one]⟩

end LeanHEP.Topics.StrongCP.Audits.R001_35
