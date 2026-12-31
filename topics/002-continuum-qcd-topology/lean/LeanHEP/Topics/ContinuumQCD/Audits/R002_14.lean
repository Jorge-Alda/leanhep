import LeanHEP.Topics.ContinuumQCD.Extensions.T002_14

/-!
# Two tests of the determinant hypothesis on a single site

Fix the configuration at angle π/2 and change only the mass. At mass −5 the determinant
is negative. Dividing by its value at phase zero gives a ratio near 1 and a logarithm near 0.
At mass −4 the determinant vanishes and division by zero discards a nonzero derivative.
-/

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_14

open YM.Lattice (Site)
open YM.QCD.Lat (bareD)
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_14
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_21

/-- A negative base determinant still gives a nonzero normalized logarithmic derivative. -/
theorem negative_det_normalized_log (t : Site 1) :
    (bareD t (W_config 1 (Real.pi / 2)) (-5)).det = -63 ∧
    HasDerivAt (fun a => Complex.log (detAxial t (W_config 1 (Real.pi / 2)) (-5) a / (-63)))
      (Complex.I * (320 / 21)) 0 := by
  have hd : (bareD t (W_config 1 (Real.pi / 2)) (-5)).det = -63 := by
    rw [det_bareD_side_one_witness_poly]
    norm_num
  have h := hasDerivAt_log_detAxial_div_zero t (W_config 1 (Real.pi / 2)) (-5)
    (by rw [hd]; norm_num)
  rw [hd, logDerivDetAxial_eq_I_mul_axialCharge,
    axialCharge_side_one_witness t (-5) (by norm_num) (by norm_num)] at h
  refine ⟨hd, ?_⟩
  norm_num at h ⊢
  exact h

/-- At the adjacent singular mass the total quotient is zero despite a nonzero numerator. -/
theorem singular_det_total_quotient (t : Site 1) :
    (bareD t (W_config 1 (Real.pi / 2)) (-4)).det = 0 ∧
    deriv (detAxial t (W_config 1 (Real.pi / 2)) (-4)) 0 = -16384 * Complex.I ∧
    logDerivDetAxial t (W_config 1 (Real.pi / 2)) (-4) = 0 := by
  have hd : (bareD t (W_config 1 (Real.pi / 2)) (-4)).det = 0 := by
    rw [det_bareD_side_one_witness_poly]
    norm_num
  refine ⟨hd, ?_, ?_⟩
  · rw [deriv_detAxial_side_one_W_zero]
    norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  · rw [logDerivDetAxial, hd, div_zero]

end LeanHEP.Topics.ContinuumQCD.Audits.R002_14
