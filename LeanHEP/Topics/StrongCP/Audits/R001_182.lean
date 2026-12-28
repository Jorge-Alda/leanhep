import LeanHEP.Topics.StrongCP.Extensions.T001_182
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Three Gaussian scaling limits at the angle π

For the modified-Bessel convolution, take the numerator supported at charge one
and the denominator supported at charge zero. The denominator's Fourier series
is identically one. At the saddles π/2 and 3π/2 the numerator’s periodic Fourier series takes opposite values.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_182

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_182

noncomputable section

/-- At fixed angle and fixed local data, the scales with limiting ratios
`0`, `2 / π` and `+∞` give the respective expectations `1`, `0` and `-1`. -/
theorem three_branch_limits :
    let u : ℤ → ℂ := fun j => if j = 1 then 1 else 0
    let observable := fun (x σ : ℝ) => besselExpReg x Real.pi (gaussReg σ) u deltaZero
    Tendsto (fun x => observable x 1) atTop (𝓝 1) ∧
    Tendsto (fun x => observable x (Real.sqrt ((2 / Real.pi) * max 1 x))) atTop (𝓝 0) ∧
    Tendsto (fun x => observable x (max 1 x)) atTop (𝓝 (-1)) := by
  intro u observable
  obtain ⟨hα, hαlt, ht, heq, _, _, hu, _, _, hcancel⟩ :=
    part4_bessel_gauss_pi_lt_one_den_zero_witness
  have hv : Summable (fun j => ‖deltaZero j‖) :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℤ)) fun j hj => by
      have hj' : j ≠ 0 := by simpa using hj
      simp [deltaZero, hj']
  have hden (t : ℝ) : localGen deltaZero t = 1 := by
    unfold localGen
    rw [tsum_eq_single (0 : ℤ) (fun j hj => by simp [deltaZero, hj])]
    simp [deltaZero]
  have hnum (t : ℝ) : localGen u t = Complex.exp (Complex.I * (t : ℂ)) := by
    unfold localGen
    rw [tsum_eq_single (1 : ℤ) (fun j hj => by simp [u, hj])]
    simp [u]
  have hpos (x : ℝ) : 0 < max 1 x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let σ := fun x : ℝ => Real.sqrt ((2 / Real.pi) * max 1 x)
  have hσ (x : ℝ) : 0 < σ x := Real.sqrt_pos.2 (mul_pos hα (hpos x))
  have hscale : Tendsto (fun x : ℝ => (σ x) ^ 2 / x) atTop (𝓝 (2 / Real.pi)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [σ]
    rw [Real.sq_sqrt (mul_pos hα (hpos x)).le, max_eq_right hx,
      mul_div_cancel_right₀ _ (by linarith : x ≠ 0)]
  have hlarge : Tendsto (fun x : ℝ => (max 1 x) ^ 2 / x) atTop atTop := by
    apply tendsto_id.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [max_eq_right hx, sq, mul_div_cancel_right₀ _ (by linarith : x ≠ 0)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hsmall : Tendsto (fun x : ℝ => (1 : ℝ) ^ 2 / x) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h := part4_bessel_gauss_zero_alpha Real.pi (u := u) (σ := fun _ => 1)
      (fun _ => zero_lt_one) hsmall hu hv (by simp [← localGen_zero, hden])
    simpa [observable, ← localGen_zero, hden, hnum] using h
  · obtain ⟨t, ⟨_, _, hroot, _, hlimit⟩, _⟩ :=
      part4_bessel_gauss_pi_lt_one hα hαlt 0 hσ hscale hu hv
    have ht' := hroot (Real.pi / 2) ht heq
    subst t
    have h := hlimit (by norm_num [hden])
    simpa [observable, σ, hcancel, hden] using h
  · have h := part4_bessel_gauss_infty_alpha Real.pi (u := u) hpos hlarge hu hv (by simp [hden])
    simpa [observable, hden, hnum, mul_comm Complex.I, Complex.exp_pi_mul_I] using h

/-- Two scores with identical maximizers have different regularity of their
maximal values at the parameter where the two maximizing points merge. -/
theorem maximizers_and_maximal_values :
    let F := fun a t : ℝ => -((t ^ 2 - max (1 - a) 0) ^ 2)
    let G := fun a t : ℝ => F a t + |a - 1|
    (∀ a t : ℝ, F a t ≤ 0 ∧ G a t ≤ |a - 1| ∧
      (F a t = 0 ↔ t ^ 2 = max (1 - a) 0) ∧ (G a t = |a - 1| ↔ F a t = 0)) ∧
    (∀ a : ℝ, F a (Real.sqrt (max (1 - a) 0)) = 0 ∧
      G a (Real.sqrt (max (1 - a) 0)) = |a - 1|) ∧
    DifferentiableAt ℝ (fun _ : ℝ => (0 : ℝ)) 1 ∧
    ¬ DifferentiableAt ℝ (fun a : ℝ => |a - 1|) 1 := by
  intro F G
  refine ⟨?_, ?_, differentiableAt_const _, ?_⟩
  · intro a t
    have hF : F a t ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    refine ⟨hF, by dsimp [G]; linarith, ?_, ?_⟩
    · simp [F, sub_eq_zero]
    · simp [G]
  · intro a
    simp [F, G, Real.sq_sqrt (le_max_right (1 - a) 0)]
  · intro h
    exact not_differentiableAt_abs_zero (by
      simpa using (differentiableAt_comp_sub_const (f := (abs : ℝ → ℝ))
        (a := 1) (b := 1)).mp h)

end

end LeanHEP.Topics.StrongCP.Audits.R001_182
