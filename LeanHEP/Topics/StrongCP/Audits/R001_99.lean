import LeanHEP.Topics.StrongCP.Extensions.T001_99

/-!
# Witnesses for the angular Hessian of the three-flavour potential

R001-99, Ai:2020ptm, CPlimits.tex L1640–1642 and L1663–1670 (EQ-29 and EQ-30).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_99

open Extensions.T001_99

/-- At these equal angles the determinant term balances each mass term.
Omitting the factor f⁴ from the determinant term leaves a residual of 15/8. -/
theorem stationarity_at_nonunit_scale :
    let φ : Angles := fun _ => Real.pi / 6
    let ξ := 4 * Real.pi / 3
    stationary 2 1 (1/8) ξ (fun _ => 1) 0 φ ∧
      (∀ i, 1 * (2 : ℝ)^2 * 1 * Real.sin (φ i) -
        2 * |(1/8 : ℝ)| * Real.sin (angle ξ 0 φ) = 15/8) := by
  dsimp only
  have hang : angle (4 * Real.pi / 3) 0 (fun _ => Real.pi / 6) =
      Real.pi - Real.pi / 6 := by
    simp [angle]
    ring
  constructor <;> intro i <;>
    norm_num [component, hang, Real.sin_pi_sub, Real.sin_pi_div_six]

/-- At unit masses and f = b = 1, with α = φ = 0, ξ = π and λ ≥ 0,
the curvature in the uniform angular direction changes sign at λ = 1/6. -/
theorem equal_mass_collective_mode (lam : ℝ) (hl : 0 ≤ lam) :
    stationary 1 1 lam Real.pi (fun _ => 1) 0 0 ∧
    form (weights 1 1 (fun _ => 1) 0) (shift 1 lam Real.pi 0 0) (fun _ => 1) =
      3 * (1 - 6 * lam) := by
  constructor
  · intro i
    simp [component, angle]
  · simp [form, weights, shift, angle, abs_of_nonneg hl]
    ring

/-- At the same stationary point the equal-angle mode gives the sharp thresholds
for nonnegative and for strictly positive angular curvature. -/
theorem equal_mass_curvature_thresholds (lam : ℝ) (hl : 0 ≤ lam) :
    (PSD (weights 1 1 (fun _ => 1) 0) (shift 1 lam Real.pi 0 0) ↔ lam ≤ 1/6) ∧
    (PD (weights 1 1 (fun _ => 1) 0) (shift 1 lam Real.pi 0 0) ↔ lam < 1/6) := by
  have hmode := (equal_mass_collective_mode lam hl).2
  have hsplit (v : Angles) :
      form (weights 1 1 (fun _ => 1) 0) (shift 1 lam Real.pi 0 0) v =
        (1 - 6 * lam) * (∑ i, v i ^ 2) +
        2 * lam * ((v 0 - v 1)^2 + (v 1 - v 2)^2 + (v 2 - v 0)^2) := by
    simp [form, weights, shift, angle, abs_of_nonneg hl, Fin.sum_univ_three]
    ring
  have hd (v : Angles) :
      0 ≤ 2 * lam * ((v 0 - v 1)^2 + (v 1 - v 2)^2 + (v 2 - v 0)^2) := by
    positivity
  constructor
  · constructor
    · intro h
      have htest := h (fun _ => 1)
      rw [hmode] at htest
      linarith
    · intro h v
      rw [hsplit]
      exact add_nonneg (mul_nonneg (by linarith)
        (Finset.sum_nonneg fun i _ => sq_nonneg (v i))) (hd v)
  · constructor
    · intro h
      have hne : (fun _ : Fin 3 => (1 : ℝ)) ≠ 0 := by
        intro he
        simpa using congrFun he 0
      have htest := h _ hne
      rw [hmode] at htest
      linarith
    · intro h v hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      have hsum : 0 < ∑ j, v j ^ 2 :=
        Finset.sum_pos' (fun j _ => sq_nonneg (v j))
          ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
      rw [hsplit]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hsum) (hd v)

open Extensions.T001_96 NormedSpace
open scoped Matrix Matrix.Norms.Operator

/-- At the angular threshold for unit masses and f = b = 1, with α = φ = 0
and ξ = π, the potential along the displayed unitary path has second derivative two at t = 0. -/
theorem off_diagonal_at_threshold :
    let H : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
    deriv (deriv (fun t : ℝ => matrixPotential 1 1 (1/6) Real.pi
      (massMatrix (fun _ => 1) 0)
      (vacuumMatrix 0 * exp (t • (Complex.I • H))))) 0 = 2 := by
  let H : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  have hH : H.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hdiag : ∀ i, H i i = 0 := by
    intro i
    fin_cases i <;> rfl
  have h := offDiag_second_deriv 1 1 (1/6) Real.pi (fun _ => 1) 0 0 H hH hdiag
  simpa [H, offDiagForm, one_add_one_eq_two] using h

end LeanHEP.Topics.StrongCP.Audits.R001_99
