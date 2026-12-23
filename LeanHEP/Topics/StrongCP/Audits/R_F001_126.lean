import LeanHEP.Topics.StrongCP.Extensions.T001_126

/-! Boundary tests and a two-component instance of the corrected count sum in F001-126. -/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_126

open MeasureTheory
open Extensions.T001_92 Extensions.T001_102 Extensions.T001_110 Extensions.T001_126

/-- Setting just the first coefficient to zero leaves the public denominator nonzero.
The reciprocal expression drops that coefficient because Lean sets the inverse of zero to zero. -/
theorem one_zero :
    susceptibility ![1, 2, 3] 6 = 1 / 2 ∧
    susceptibility ![0, 2, 3] 6 = 0 ∧ inverseSusceptibility ![0, 2, 3] 6 = 1 := by
  norm_num [susceptibility, inverseSusceptibility, Fin.sum_univ_three]

/-- At this signed coupling both denominators vanish. The two zeros are values of
totalized division. -/
theorem signed_pole :
    susceptibility ![1, 1, 1] (-1 / 3) = 0 ∧
    inverseSusceptibility ![1, 1, 1] (-1 / 3) = 0 := by
  norm_num [susceptibility, inverseSusceptibility, Fin.sum_univ_three]

/-- The nonnegative approach in the massless limit matters. The signed path has
constant value one half away from the origin, while the corner value is zero. -/
theorem signed_path (t : ℝ) (ht : t ≠ 0) :
    susceptibility ![t, -t, 1] 1 = 1 / 2 ∧ susceptibility ![0, 0, 1] 1 = 0 := by
  constructor
  · rw [susceptibility_eq_inverse 1 (by intro i; fin_cases i <;> simp [ht])]
    norm_num [inverseSusceptibility, Fin.sum_univ_three]
  · norm_num [susceptibility]

/-- Both coefficients survive for the involution with signs in opposite components. -/
theorem two_components :
    projL ((1, -1) : ℂ × ℂ) = (0, 1) ∧ projR ((1, -1) : ℂ × ℂ) = (1, 0) := by
  constructor <;> ext <;> norm_num [projL, projR, smul_eq_mul]

/-- A unit point mass with weights −1 and insertions −i and i realizes the four
prescribed moments at α = π/2 and θ = −π/2. The weighted moments are i and −i.
The same data work at every integer difference. -/
theorem graded_count_sum (d : ℤ) :
    CompleteOrthogonalIdempotents
      ![projL ((1, -1) : ℂ × ℂ), projR ((1, -1) : ℂ × ℂ)] ∧
    HasSum (fun k => chi ((1, -1) : ℂ × ℂ)
      (countIntegral (Measure.dirac ()) (fun _ => -1) (fun _ => 0)
        (fun _ => -1) (fun _ => Complex.I) 1 (instantonPair d k))
      (countIntegral (Measure.dirac ()) (fun _ => -1) (fun _ => -Complex.I)
        (fun _ => -1) (fun _ => 0) 1 (instantonPair d k)))
      (sectorCorr ((1, -1) : ℂ × ℂ) 1 1 1 1 1 (Real.pi / 2) (-(Real.pi / 2)) d) := by
  have hp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  have hu : twist (Real.pi / 2) (-(Real.pi / 2)) = -1 := by simp [twist]
  refine count_bessel_projectors (μ := Measure.dirac ())
    (w := fun _ => -1) (v := fun _ => -1)
    (h := fun _ => -Complex.I) (g := fun _ => Complex.I)
    ((1, -1) : ℂ × ℂ) (by ext <;> simp) 1 1 1 (V := 1) one_ne_zero (m := 1) one_ne_zero
    (Real.pi / 2) (-(Real.pi / 2)) (integrable_const _) (integrable_const _)
    (integrable_const _) (integrable_const _) ?_ ?_ ?_ ?_ d
  · simp [hu]
  · simp [hu]
  · simp [hu, hp, Complex.inv_I]
  · simp [hu, Complex.exp_neg, hp, Complex.inv_I]

end LeanHEP.Topics.StrongCP.Audits.R_F001_126
