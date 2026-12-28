import LeanHEP.Topics.StrongCP.Extensions.T001_191

/-!
# A third root in the factorial sector model

Fix the activity density, mass and removed charge at one, and the mass angle at zero.
Here the total-charge character is exp(2πi/3). The extra sector sign in
Ai:2024cnp, `cpconservation.tex` L541, would shift the angle by π.

Reviewed by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_191

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_166
open LeanHEP.Topics.StrongCP.Extensions.T001_191
open Sums

noncomputable section

/-- The same total-charge regulator and insertion are used along both subsequences. -/
def ratio (N : ℕ) : ℝ → ℂ :=
  fun V => amplitude (window N) (Mass.w 1 V 1) (2 * Real.pi / 3) 0 1

/-- On the regular subsequence the leading Fourier coefficient survives. -/
theorem regular (n : ℕ) :
    Tendsto (ratio (3 * n)) atTop (𝓝 1) := by
  have hd : dirichletKernel (3 * n) (2 * Real.pi / 3 + 0) ≠ 0 := by
    rw [add_zero]
    intro hz
    have hs := sin_mul_dirichletKernel (3 * n) (2 * Real.pi / 3)
    have harg : ((↑(3 * n : ℕ) : ℝ) + 1 / 2) * (2 * Real.pi / 3) =
        Real.pi / 3 + n * (2 * Real.pi) := by push_cast; ring
    rw [hz, mul_zero, harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_three] at hs
    have hpos : 0 < Real.sqrt 3 / 2 := by positivity
    exact (Complex.ofReal_ne_zero.mpr hpos.ne') hs.symm
  unfold ratio
  simpa [character] using!
    Mass.volume_first (c := 1) (m := 1) one_pos one_pos (2 * Real.pi / 3) 0 1 (3 * n) hd

/-- The leading coefficient vanishes, but the Bessel denominator is eventually nonzero.
The surviving correction has positive imaginary part. -/
theorem exceptional (n : ℕ) :
    dirichletKernel (3 * n + 1) (2 * Real.pi / 3) = 0 ∧
    (∀ᶠ V : ℝ in atTop, partition (window (3 * n + 1)) (Mass.w 1 V 1)
      (2 * Real.pi / 3) ≠ 0) ∧
    Tendsto (ratio (3 * n + 1)) atTop (𝓝 (1 + 2 * Complex.I * (Real.sqrt 3 : ℂ))) := by
  have hx : 2 * Real.pi / 3 =
      2 * Real.pi * (↑(2 * n + 1 : ℕ) : ℝ) / (2 * (↑(3 * n + 1 : ℕ) : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  have hd : dirichletKernel (3 * n + 1) (2 * Real.pi / 3) = 0 := by
    rw [hx]
    exact (dirichlet_at_root (N := 3 * n + 1) (k := 2 * n + 1)
      (by omega) (by omega) (by omega)).1
  have hlim : Tendsto (ratio (3 * n + 1)) atTop
      (𝓝 (1 + 2 * Complex.I * (Real.sqrt 3 : ℂ))) := by
    have h := Mass.root_volume_first (c := 1) (m := 1) one_pos one_pos
      (N := 3 * n + 1) (j := 2 * n + 1) (by omega) (by omega) (by omega)
      (θ := 2 * Real.pi / 3) (α := 0) (by rw [add_zero]; exact hx) 1
    unfold ratio
    simpa [character, show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring,
      Real.tan_pi_div_three] using! h
  refine ⟨hd, ?_, hlim⟩
  have hn : (1 + 2 * Complex.I * (Real.sqrt 3 : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num [Complex.mul_re, Complex.mul_im] at this
  filter_upwards [hlim.eventually_ne hn] with V hV
  intro hz
  exact hV (by simp [ratio, amplitude, hz])

/-- Taking volume first at this angle gives no outer cutoff limit. -/
theorem no_volume_first_limit : ¬ ∃ L : ℂ, LeanHEP.IteratedLimit ratio atTop atTop L := by
  rintro ⟨L, g, hg, hL⟩
  have along (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (z : ℂ)
      (hz : ∀ n, Tendsto (ratio (f n)) atTop (𝓝 z)) : L = z := by
    have he : (g ∘ f) =ᶠ[atTop] fun _ => z := by
      filter_upwards [hf.eventually hg] with n hn
      exact tendsto_nhds_unique hn (hz n)
    exact tendsto_nhds_unique ((hL.comp hf).congr' he) tendsto_const_nhds
  have hr := along (fun n => 3 * n) (tendsto_atTop_mono (fun n => by dsimp; omega)
    tendsto_id) 1 regular
  have he := along (fun n => 3 * n + 1) (tendsto_atTop_mono (fun n => by dsimp; omega)
    tendsto_id) _ (fun n => (exceptional n).2.2)
  have hi := congrArg Complex.im (hr.symm.trans he)
  norm_num [Complex.mul_im, Complex.mul_re] at hi

end

end LeanHEP.Topics.StrongCP.Audits.R001_191
