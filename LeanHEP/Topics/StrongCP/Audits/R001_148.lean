import LeanHEP.Topics.StrongCP.Extensions.T001_148

/-!
# Non-vacuity, parity-shift, bilinear-moment, and imaginary-axis witnesses for T001-148

Independent blind adversarial review `R001-148` of `T001-148`,
Ai:2020ptm (`CPlimits.tex` L1385–1393, EQ-06; L2176–2187, EQ-19).
Signed by @Jorge-Alda | gemini-4-helium | high.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_148

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_92 (instantonPair)
open LeanHEP.Topics.StrongCP.Extensions.T001_97 (besselIC dirichletSum dirichletSum_eq_zero_iff)
open LeanHEP.Topics.StrongCP.Extensions.T001_102 (shiftSum)
open LeanHEP.Topics.StrongCP.Extensions.T001_148

/-- Non-vacuous odd-flavour Minkowski witness (`f = 1, y = i, V = 1, s = π/2, d = -1`):
`q = -i`, the sector sum picks up `q^(-1) = i`, the sum-first particle density is `1`,
and the relative fluctuation magnitude is `1 / √|i| = 1`. -/
theorem nonvacuous_odd_flavour_sector_and_fluctuation :
    phase 1 (Real.pi / 2) = -Complex.I ∧
    HasSum (fun k => gasWeight 1 (Complex.I * 1) (Real.pi / 2) (instantonPair (-1) k))
      (Complex.I * besselIC (-1) (2 * Complex.I)) ∧
    gasMean 1 Complex.I 1 (Real.pi / 2) (fun p => p.1) / 1 = 1 ∧
    ‖relativeFluctuation (Complex.I * 1 * phase 1 (Real.pi / 2))
      (Complex.I * 1 * (phase 1 (Real.pi / 2))⁻¹)‖ = 1 := by
  have hp : phase 1 (Real.pi / 2) = -Complex.I := by
    rw [phase, pow_one, mul_comm Complex.I, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
    ring
  refine ⟨hp, ?_, ?_, ?_⟩
  · have h := hasSum_sector 1 Complex.I 1 (Real.pi / 2) (-1)
    rw [hp, zpow_neg_one, inv_neg, Complex.inv_I, neg_neg,
      show (2 : ℂ) * (Complex.I * 1) = 2 * Complex.I by ring] at h
    exact h
  · rw [(sumFirst_densities 1 Complex.I one_ne_zero (Real.pi / 2)).1, hp]
    simp [mul_neg, Complex.I_mul_I]
  · have h := (sumFirst_fluctuation 1 Complex.I_ne_zero one_ne_zero (Real.pi / 2)).2.2
    rw [show ‖Complex.I * 1‖ = 1 by simp, Real.sqrt_one, div_one] at h
    exact h

/-- For `u = v = -1` (corresponding to `f = 0, y = -1, V = 1, s = 0`), the bilinear centered
moment `varianceN (-1) (-1)` is `-1` (not a nonnegative real variance),
`relativeFluctuation (-1) (-1) = 1 / (-1 : ℂ) ^ ((2 : ℂ)⁻¹)` (the principal complex square
root, left unreduced here), and `‖relativeFluctuation (-1) (-1)‖ = 1`. -/
theorem bilinear_moment_negative_real :
    varianceN (-1) (-1) = -1 ∧
    relativeFluctuation (-1) (-1) = 1 / (-1 : ℂ) ^ ((2 : ℂ)⁻¹) ∧
    ‖relativeFluctuation (-1) (-1)‖ = 1 := by
  refine ⟨varianceN_eq (-1) (-1), ?_, ?_⟩
  · exact relativeFluctuation_eq (-1) (by norm_num)
  · rw [norm_relativeFluctuation (-1) (by norm_num)]
    simp

/-- For odd flavour count `f = 1`, coupling `y = 2`, volume `V = 1`, and real angle `s = 0`
(`q = -1`), the sum-first density is `-2`, whereas the open right-half-plane ray volume-first
sequence tends to `2` (all cutoffs are regular in the proof) and does not converge to `-2`.
At `s = π` (`q = 1`), the volume-first sequence tends to `2 * phase 1 π` (equal to `2`,
matching the sum-first density from `sumFirst_densities`). -/
theorem odd_flavour_order_comparison :
    phase 1 0 = -1 ∧
    gasMean 1 2 1 0 (fun p => p.1) / 1 = -2 ∧
    Tendsto (cutoffVolumeLimit 2 (phase 1 0)) atTop (𝓝 2) ∧
    ¬ Tendsto (cutoffVolumeLimit 2 (phase 1 0)) atTop
      (𝓝 (gasMean 1 2 1 0 (fun p => p.1) / 1)) ∧
    phase 1 Real.pi = 1 ∧
    Tendsto (cutoffVolumeLimit 2 (phase 1 Real.pi)) atTop (𝓝 (2 * phase 1 Real.pi)) := by
  have hp0 : phase 1 0 = -1 := by simp [phase]
  have hpPi : phase 1 Real.pi = 1 := by
    rw [phase, pow_one, mul_comm Complex.I, Complex.exp_pi_mul_I]
    norm_num
  have hmean0 : gasMean 1 2 1 0 (fun p => p.1) / 1 = -2 := by
    rw [(sumFirst_densities 1 2 one_ne_zero 0).1, hp0]
    norm_num
  have hregNeg : ∀ N : ℕ, dirichletSum N (-1) ≠ 0 := by
    intro N hD
    have hpow := ((dirichletSum_eq_zero_iff N (by norm_num : (-1 : ℂ) ≠ 0)).mp hD).1
    rw [Odd.neg_pow ⟨N, rfl⟩, one_pow] at hpow
    norm_num at hpow
  have hlim0 : Tendsto (cutoffVolumeLimit 2 (phase 1 0)) atTop (𝓝 2) := by
    rw [hp0]
    exact (cutoff_outer_tendsto_iff (by norm_num) (by norm_num) 2).mpr ⟨hregNeg, rfl⟩
  have hdisagree : ¬ Tendsto (cutoffVolumeLimit 2 (phase 1 0)) atTop
      (𝓝 (gasMean 1 2 1 0 (fun p => p.1) / 1)) := by
    rw [hmean0, hp0]
    intro h
    have hq := (cutoff_orders_agree_iff (q := (-1 : ℂ)) (y := 2) (by norm_num) (by norm_num)).mp
      (by simpa using h)
    norm_num at hq
  have hagree : Tendsto (cutoffVolumeLimit 2 (phase 1 Real.pi)) atTop (𝓝 (2 * phase 1 Real.pi)) := by
    rw [hpPi]
    exact (cutoff_orders_agree_iff (q := (1 : ℂ)) (y := 2) one_ne_zero (by norm_num)).mpr rfl
  exact ⟨hp0, hmean0, hlim0, hdisagree, hpPi, hagree⟩

/-- At `s = 2π/3` and symmetric cutoff `N = 1`, even flavour count (`f = 0`) cancels
`dirichletSum 1 q`, shifting the open-RHP ray limit away from `y = 2` and sending the
unrotated imaginary-axis density (`κ = 1`) to `-i`; odd flavour count (`f = 1`) flips the
cancellation to `dirichletSum 1 (-q) = 0`, sending the imaginary-axis density to `+i`. -/
theorem third_root_parity_flip_at_cutoff_one :
    let q0 := phase 0 (2 * Real.pi / 3)
    let q1 := phase 1 (2 * Real.pi / 3)
    dirichletSum 1 q0 = 0 ∧
    dirichletSum 1 (-q0) ≠ 0 ∧
    cutoffVolumeLimit 2 q0 1 ≠ 2 ∧
    Tendsto (fun V : ℝ => Complex.I * 1 * (shiftSum 1 q0 (-1) (2 * (Complex.I * 1 * V)) /
      shiftSum 1 q0 0 (2 * (Complex.I * 1 * V)))) atTop (𝓝 (-Complex.I)) ∧
    dirichletSum 1 q1 ≠ 0 ∧
    dirichletSum 1 (-q1) = 0 ∧
    Tendsto (fun V : ℝ => Complex.I * 1 * (shiftSum 1 q1 (-1) (2 * (Complex.I * 1 * V)) /
      shiftSum 1 q1 0 (2 * (Complex.I * 1 * V)))) atTop (𝓝 Complex.I) := by
  dsimp only
  have hD0 : dirichletSum 1 (phase 0 (2 * Real.pi / 3)) = 0 := by
    rw [cutoff_zero_iff]
    refine ⟨⟨1, by push_cast; ring⟩, ?_⟩
    rintro ⟨j, hj⟩
    simp only [Nat.cast_zero, zero_mul, add_zero] at hj
    have h2 : (1 : ℝ) = 3 * (j : ℝ) := by
      have hp : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hi : (1 : ℤ) = 3 * j := by exact_mod_cast h2
    omega
  have hD0n : dirichletSum 1 (-(phase 0 (2 * Real.pi / 3))) ≠ 0 :=
    axis_dirichlet_disjoint 1 (phase_ne_zero 0 (2 * Real.pi / 3)) hD0
  have hq1_eq : phase 1 (2 * Real.pi / 3) = -(phase 0 (2 * Real.pi / 3)) := by
    simp [phase]
  have hD1 : dirichletSum 1 (phase 1 (2 * Real.pi / 3)) ≠ 0 := by
    rwa [hq1_eq]
  have hD1n : dirichletSum 1 (-(phase 1 (2 * Real.pi / 3))) = 0 := by
    simpa [hq1_eq] using hD0
  have hlim0 : Tendsto (fun V : ℝ => Complex.I * 1 * (shiftSum 1 (phase 0 (2 * Real.pi / 3)) (-1)
      (2 * (Complex.I * 1 * V)) / shiftSum 1 (phase 0 (2 * Real.pi / 3)) 0
      (2 * (Complex.I * 1 * V)))) atTop (𝓝 (-Complex.I)) := by
    have h := (axis_density_cancelling 1 (by norm_num : (0 : ℝ) < 1)
      (phase_ne_zero 0 (2 * Real.pi / 3)) (Or.inl hD0)).2
    simpa [hD0] using h
  have hlim1 : Tendsto (fun V : ℝ => Complex.I * 1 * (shiftSum 1 (phase 1 (2 * Real.pi / 3)) (-1)
      (2 * (Complex.I * 1 * V)) / shiftSum 1 (phase 1 (2 * Real.pi / 3)) 0
      (2 * (Complex.I * 1 * V)))) atTop (𝓝 Complex.I) := by
    have h := (axis_density_cancelling 1 (by norm_num : (0 : ℝ) < 1)
      (phase_ne_zero 1 (2 * Real.pi / 3)) (Or.inr hD1n)).2
    simpa [hD1] using h
  exact ⟨hD0, hD0n, cutoffVolumeLimit_ne_of_cancel (by norm_num) (phase_ne_zero 0 _) hD0,
    hlim0, hD1, hD1n, hlim1⟩

/-- Degenerate-input check for the Stage-1 observation: `axis_cutoff_no_limit` omits `q ≠ 0`
and holds at `q = 0` via Lean's `0 ^ (0 : ℤ) = 1` and `0 ^ (d : ℤ) = 0` (`d ≠ 0`) conventions,
collapsing `shiftSum N 0 σ z` to `besselIC σ z` and `dirichletSum N 0` to `1`. -/
theorem axis_q_zero_convention (N : ℕ) :
    dirichletSum N 0 = 1 ∧
    (∀ (σ : ℤ) (z : ℂ), shiftSum N 0 σ z = besselIC σ z) ∧
    ¬ ∃ L : ℂ, Tendsto (fun x : ℝ => shiftSum N 0 (-1) (Complex.I * x) /
      shiftSum N 0 0 (Complex.I * x)) (regularCutoffAxis N 0) (𝓝 L) := by
  have hd : dirichletSum N 0 = 1 := by
    unfold dirichletSum
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro b _ hb
      exact zero_zpow b hb
    · intro h
      exact (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  have hs (σ : ℤ) (z : ℂ) : shiftSum N 0 σ z = besselIC σ z := by
    unfold shiftSum
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro b _ hb
      simp [zero_zpow b hb]
    · intro h
      exact (h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  refine ⟨hd, hs, axis_cutoff_no_limit N 0 ?_ ?_⟩
  · rw [hd]; exact one_ne_zero
  · rw [neg_zero, hd]; exact one_ne_zero

/-- Even at `q = 1` (`f = 0, s = 0`) and the simplest cutoff `N = 0`, the unrotated
imaginary-axis cutoff ratio has no limit along the denominator-regular filter. -/
theorem imaginary_axis_q_one_cutoff_zero :
    ¬ ∃ L : ℂ, Tendsto (fun x : ℝ => shiftSum 0 1 (-1) (Complex.I * x) /
      shiftSum 0 1 0 (Complex.I * x)) (regularCutoffAxis 0 1) (𝓝 L) := by
  apply axis_cutoff_no_limit 0 1
  · simp [dirichletSum]
  · simp [dirichletSum]

end LeanHEP.Topics.StrongCP.Audits.R001_148
