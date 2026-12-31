import LeanHEP.Topics.ContinuumQCD.Extensions.T002_20
import LeanHEP.Topics.ContinuumQCD.Audits.R002_20

/-! # A convergent log modulus with two distinct phases

At unit volume, take the normalized logarithms `-z²` and `-z² + I*z` on
alternate indices. On the real diameter the negative log modulus is `t²` in
both cases. This realizes the hypotheses of the log-modulus theorem in T002-20
and tests the stronger pointwise hypothesis of its complex-energy theorem. -/

noncomputable section

namespace LeanHEP.Topics.ContinuumQCD.Audits.R_F002_20

open Filter Topology
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_20

def branch (k : ℕ) (z : ℂ) : ℂ :=
  -(z ^ 2) + (if Even k then 0 else Complex.I) * z

theorem neg_log_norm_real (k : ℕ) (t : ℝ) :
    -Real.log ‖Complex.exp (branch k t)‖ = t ^ 2 := by
  rw [Complex.norm_exp, Real.log_exp]
  by_cases hk : Even k <;> simp [branch, hk, ← Complex.ofReal_pow, Complex.mul_re]

/-- At one half the two subsequences of the complex energy differ by `I/2`. -/
theorem no_complex_energy_limit :
    ¬ ∃ L, Tendsto (fun k => -branch k (1 / 2)) atTop (𝓝 L) := by
  apply R002_20.no_limit_of_parity (a := 1 / 4) (b := 1 / 4 - Complex.I / 2)
  · intro h
    have := congrArg Complex.im h
    norm_num [Complex.sub_im, Complex.div_ofNat_im] at this
  · intro m
    norm_num [branch]
  · intro m
    simp [branch]
    ring

/-- The log-modulus theorem applies on the unit disk with growth constant two.
Its limiting second real derivative at the origin is two. -/
theorem curvature_tends_to_two :
    Tendsto (fun k => iteratedDeriv 2 (fun t : ℝ => -branch k t) 0) atTop (𝓝 2) := by
  have bound (k : ℕ) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      ‖Complex.exp (branch k z)‖ ≤ Real.exp 2 := by
    have hz' : ‖z‖ ≤ 1 := (show ‖z‖ < 1 by simpa using hz).le
    have hs : ‖(if Even k then 0 else Complex.I : ℂ)‖ ≤ 1 := by
      split <;> simp
    rw [Complex.norm_exp, Real.exp_le_exp]
    calc
      (branch k z).re ≤ ‖branch k z‖ := Complex.re_le_norm _
      _ ≤ ‖-(z ^ 2)‖ + ‖(if Even k then 0 else Complex.I : ℂ) * z‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_neg, norm_pow, norm_mul]
        exact add_le_add (pow_le_one₀ (norm_nonneg _) hz')
          (mul_le_one₀ hs (norm_nonneg _) hz')
      _ = 2 := by norm_num
  have symm (k : ℕ) (t : ℝ) :
      Complex.exp (branch k (-t : ℝ)) = star (Complex.exp (branch k t)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    by_cases hk : Even k <;> simp [branch, hk]
  obtain ⟨E, _, hE, hcurv⟩ := tendsto_even_deriv_of_real_part_converges
    (r := 1) (δ := 1) (C := 2) (V := fun _ => 1)
    (L := branch) (G := fun k z => Complex.exp (branch k z)) (e₀ := fun t => t ^ 2)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun k => by unfold branch; fun_prop) (fun k => by simp [branch])
    (fun _ _ _ => rfl) (fun k z hz => by simpa using bound k z hz)
    (fun k t _ => symm k t)
    (fun t _ => by simp [neg_log_norm_real])
  have hlocal : (fun t : ℝ => E (t : ℂ)) =ᶠ[𝓝 0] (fun t : ℝ => (t : ℂ) ^ 2) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    simpa using hE t (by simpa [Real.dist_eq] using ht)
  have htwo : iteratedDeriv 2 (fun t : ℝ => E (t : ℂ)) 0 = 2 := by
    rw [hlocal.iteratedDeriv_eq 2,
      iteratedDeriv_comp_ofReal isOpen_univ (f := fun z : ℂ => z ^ 2)
        (by fun_prop) 2 0 (Set.mem_univ _)]
    simp [iteratedDeriv_pow]
  simpa [htwo] using hcurv

end LeanHEP.Topics.ContinuumQCD.Audits.R_F002_20
