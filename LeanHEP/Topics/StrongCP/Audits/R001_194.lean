/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_194

/-!
# Adversarial Review Witness for `T001-194` (`R001-194`)

Independent certification witnesses exercising `LeanHEP.Topics.StrongCP.Extensions.T001_194`
across non-vacuous regular, exceptional (odd-order root of unity), sign-mismatched,
finite-volume zero-denominator, and small-mass regimes:

1. `nonvacuous_regular_and_exceptional_witness`: at physical parameters `κ = 1, m = 1, b = 1,
   L = 1, R = 0, α = 0, χ = 0, θ = φ = π / 3` (`w = -phase (π / 3)` of odd order `3`, proved in
   `neg_phase_pi_div_three_props`), instantiates `fixed_physical_value`, `source_volume_first` at
   `N = 0` (`→ 2`) and `N = 1` (`→ 2 + 2√3 i ≠ 2`), non-existence of the outer cutoff limit
   (`physical_outer_limit_iff`), the sum-first value `1/2 + (√3/2)i` (`physical_sum_first`), and
   decay to `0` of the mixed-denominator sum-first limit (`mixedValue_tendsto_zero`).
2. `nonvacuous_convergent_and_mixed_divergence_witness`: at `κ = 1, m = 1, b = 1, L = 1, R = 0,
   α = 0, χ = 0, θ = φ = 2π / 3` (`w = -phase (2π / 3)`, proved to have even order `6`, with
   `cos (2π / 3) < 0`), proves `orderOf w = 6`, every cutoff is regular
   (`∀ N, dirichletSum N w ≠ 0`), the outer volume-first limit converges to `2`, the sum-first
   limit is `3/2 + (√3/2)i ≠ 0`, and the mixed-denominator norm diverges to `atTop`
   (`mixedValue_norm_diverges`).
3. `agreed_regular_value_still_oscillates_witness`: at `w = -phase (π / 3)`, `b = 0, h = w, j = 1`,
   shows the regular volume-first value equals the sum-first value (`cutoff_values_agree_iff`),
   while the outer cutoff sequence `cutoffValue N w 0 w 1` still fails to converge (`h ≠ j` and
   `dirichletSum 1 w = 0`).
4. `finite_volume_zero_denominator_and_mass_scaling_witness`: proves via IVT that at `N = 1,
   w = -1` there exists `x₀ > 0` with `cutoffDen 1 (-1) x₀ = 0` and `cutoffNum 1 (-1) 0 1 0 x₀ ≠ 0`
   (so `cutoffRatio` returns `0` by totalized division via `cutoffRatio_of_den_zero`, whereas
   `cutoffDen` is eventually nonzero as `x → ∞`), alongside concrete `m → 0+` witnesses for
   `mass_ratio_limit_iff` and `inverse_mass_ratio_diverges`.

Signed by @Jorge-Alda | model: gemini-4-neon | effort: xhigh.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_194

noncomputable section

open Filter Topology Complex Real
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions.T001_81 (besselI_continuous)
open LeanHEP.Topics.StrongCP.Extensions.T001_97 (dirichletSum)
open LeanHEP.Topics.StrongCP.Extensions.T001_194

lemma phase_pi_div_three :
    phase (Real.pi / 3) = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  unfold phase
  rw [mul_comm, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

lemma phase_neg_pi_div_three :
    phase (-(Real.pi / 3)) = (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  unfold phase
  rw [mul_comm, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

lemma phase_two_pi_div_three :
    phase (2 * Real.pi / 3) = -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h1 : 2 * Real.pi / 3 = Real.pi / 3 + Real.pi / 3 := by ring
  rw [h1, phase_add, phase_pi_div_three]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  push_cast
  ring_nf
  rw [Complex.I_sq, hsq]
  ring

lemma phase_neg_two_pi_div_three :
    phase (-(2 * Real.pi / 3)) = -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h1 : -(2 * Real.pi / 3) = -(Real.pi / 3) + -(Real.pi / 3) := by ring
  rw [h1, phase_add, phase_neg_pi_div_three]
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  push_cast
  ring_nf
  rw [Complex.I_sq, hsq]
  ring

lemma dirichletSum_zero_eq_one (w : ℂ) : dirichletSum 0 w = 1 := by
  simp [dirichletSum]

lemma neg_phase_pi_div_three_props :
    let w : ℂ := -phase (Real.pi / 3)
    w ≠ 0 ∧ w ≠ 1 ∧ w ^ 3 = 1 ∧ orderOf w = 3 ∧ dirichletSum 0 w = 1 ∧ dirichletSum 1 w = 0 ∧
    (w - 1) / (w + 1) = -((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
  intro w
  have hw0 : w ≠ 0 := neg_ne_zero.mpr (phase_ne_zero _)
  have hw_val : w = -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [w]
    rw [phase_pi_div_three]
    ring
  have hw_ne1 : w ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [hw_val] at hre
    norm_num at hre
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hw_cube : w ^ 3 = 1 := by
    rw [hw_val]
    push_cast
    ring_nf
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq,
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
      show ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 = 3 * ((Real.sqrt 3 : ℝ) : ℂ) by
        rw [pow_succ, hsq, mul_comm], hsq]
    ring
  have hord3 : orderOf w = 3 := by
    have hdvd : orderOf w ∣ 3 := orderOf_dvd_of_pow_eq_one hw_cube
    have hpos : 0 < orderOf w := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
    have hne1 : orderOf w ≠ 1 := fun h => hw_ne1 (orderOf_eq_one_iff.mp h)
    have hle : orderOf w ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases h : orderOf w <;> simp_all
  have hd1 : dirichletSum 1 w = 0 := by
    rw [cutoff_exceptional_iff 1 hw0]
    exact ⟨orderOf_dvd_of_pow_eq_one hw_cube, hw_ne1⟩
  have hwp1_ne : w + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [hw_val] at hre
    norm_num at hre
  have hfrac : (w - 1) / (w + 1) = -((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    rw [div_eq_iff hwp1_ne, hw_val]
    push_cast
    ring_nf
    rw [Complex.I_sq, hsq]
    ring
  exact ⟨hw0, hw_ne1, hw_cube, hord3, dirichletSum_zero_eq_one w, hd1, hfrac⟩

/-- **Witness 1 (Non-vacuous regular vs. exceptional cutoff, sum-first, and mixed decay at
`θ = φ = π / 3`):**
at `κ = 1, m = 1, b = 1, L = 1, R = 0, α = 0, χ = 0, θ = φ = π / 3`:
1. Fixed-charge large-volume ratio tends to `2` (`fixed_physical_value`).
2. At regular cutoff `N = 0`, `sourceRatio` tends to `2` (`source_volume_first`).
3. At exceptional cutoff `N = 1`, `sourceRatio` tends to `2 + 2√3 i ≠ 2` (`source_volume_first`).
4. The outer volume-first limit fails to exist (`physical_outer_limit_iff`).
5. The consistently normalized sum-first limit equals `1/2 + (√3/2)i` (`physical_sum_first`).
6. The mixed-denominator sum-first limit decays to `0` as `x → ∞` (`mixedValue_tendsto_zero`). -/
theorem nonvacuous_regular_and_exceptional_witness :
    let φ : ℝ := Real.pi / 3
    let p : ℂ := leftEvent 1 1 1 0 0
    let q : ℂ := rightEvent 0 1 1 0 0
    (∀ d : ℤ, Tendsto (fun x => sectorPoint 0 φ 1 p q d x / (phase φ ^ d * sectorWeight 0 d x))
        atTop (𝓝 2)) ∧
    Tendsto (fun Ω => sourceRatio 0 0 φ 1 p q (2 * 1 * Ω)) atTop (𝓝 2) ∧
    Tendsto (fun Ω => sourceRatio 1 0 φ 1 p q (2 * 1 * Ω)) atTop
        (𝓝 (2 + 2 * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I)) ∧
    (2 + 2 * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I ≠ (2 : ℂ)) ∧
    (∀ v : ℂ, ¬ Tendsto (fun N => cutoffValue N (-phase (0 + φ)) 1 (p * phase 0) (q / phase 0))
        atTop (𝓝 v)) ∧
    (∀ x : ℝ, Tendsto (fun N => sourceRatio N 0 φ 1 p q x) atTop
        (𝓝 ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I))) ∧
    Tendsto (mixedValue φ 1 (p * phase 0) (q / phase 0)) atTop (𝓝 0) := by
  intro φ p q
  obtain ⟨_, _, _, _, hd0, hd1, hfrac⟩ := neg_phase_pi_div_three_props
  have hp_eq : p * phase 0 = 1 := by
    dsimp only [p]; simp [leftEvent, phase]
  have hq_eq : q / phase 0 = 0 := by
    dsimp only [q]; simp [rightEvent, phase]
  have hcv0 : cutoffValue 0 (-phase (0 + φ)) 1 (p * phase 0) (q / phase 0) = 2 := by
    rw [zero_add, hp_eq, hq_eq, cutoffValue, hd0]
    norm_num
  have hcv1 : cutoffValue 1 (-phase (0 + φ)) 1 (p * phase 0) (q / phase 0) =
      2 + 2 * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
    rw [zero_add, hp_eq, hq_eq, cutoffValue, hd1]
    simp only [↓reduceIte]
    have hmul : 2 * ((1 : ℂ) - 0) * (-phase φ - 1) / (-phase φ + 1) =
        2 * ((-phase φ - 1) / (-phase φ + 1)) := by ring
    rw [hmul, hfrac]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d
    have h := fixed_physical_value 1 1 0 1 1 0 0 φ d
    have h2 : (1 : ℂ) + ((1 / 1 : ℝ) : ℂ) * 1 * phase 0 + ((1 / 1 : ℝ) : ℂ) * 0 * phase (-0) = 2 := by
      simp [phase]; norm_num
    simpa only [p, q, h2] using h
  · simpa only [hcv0] using source_volume_first 0 0 φ 1 p q (by norm_num : (0 : ℝ) < 1)
  · simpa only [hcv1] using source_volume_first 1 0 φ 1 p q (by norm_num : (0 : ℝ) < 1)
  · intro h
    have him := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
      zero_add, add_zero, re_ofNat, im_ofNat, mul_re, sub_zero] at him
    have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · intro v hv
    have hiff := (physical_outer_limit_iff 1 1 0 v 1 1 0 0 φ).mp hv
    rcases hiff.2 with hcoef | hreg
    · norm_num [phase] at hcoef
    · exact hreg 1 (by simpa [zero_add] using hd1)
  · intro x
    have h := physical_sum_first 1 1 0 1 1 0 φ 0 φ x (by ring)
    have hrhs : (1 : ℂ) - ((1 / 1 : ℝ) : ℂ) * 1 * phase (-φ) - ((1 / 1 : ℝ) : ℂ) * 0 * phase φ =
        (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [φ]
      rw [phase_neg_pi_div_three]
      push_cast; ring
    simpa only [p, q, hrhs] using h
  · exact mixedValue_tendsto_zero (by dsimp only [φ]; rw [Real.cos_pi_div_three]; norm_num) _ _ _

/-- **Witness 2 (Even-order convergent volume-first limit and mixed-denominator divergence at
`θ = φ = 2π / 3`):**
at `κ = 1, m = 1, b = 1, L = 1, R = 0, α = 0, χ = 0, θ = φ = 2π / 3`:
1. `w = -phase (2π / 3)` has even order `6` (`orderOf w = 6`), so `dirichletSum N w ≠ 0` for
   EVERY `N : ℕ`.
2. The outer volume-first limit converges to `2` (`physical_outer_limit_iff`).
3. For every `x : ℝ`, the consistently normalized sum-first limit equals `3/2 + (√3/2)i ≠ 0`
   (`physical_sum_first`).
4. Since `cos (2π / 3) < 0` and the sum-first coefficient `3/2 + (√3/2)i ≠ 0`, the
   mixed-denominator norm diverges to `atTop` as `x → ∞` (`mixedValue_norm_diverges`). -/
theorem nonvacuous_convergent_and_mixed_divergence_witness :
    let φ : ℝ := 2 * Real.pi / 3
    let p : ℂ := leftEvent 1 1 1 0 0
    let q : ℂ := rightEvent 0 1 1 0 0
    orderOf (-phase φ) = 6 ∧
    (∀ N : ℕ, dirichletSum N (-phase φ) ≠ 0) ∧
    Tendsto (fun N => cutoffValue N (-phase (0 + φ)) 1 (p * phase 0) (q / phase 0))
        atTop (𝓝 2) ∧
    (∀ x : ℝ, Tendsto (fun N => sourceRatio N 0 φ 1 p q x) atTop
        (𝓝 ((3 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I))) ∧
    ((3 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ≠ 0) ∧
    Tendsto (fun x => ‖mixedValue φ 1 (p * phase 0) (q / phase 0) x‖) atTop atTop := by
  intro φ p q
  let w : ℂ := -phase φ
  have hw0 : w ≠ 0 := neg_ne_zero.mpr (phase_ne_zero _)
  have hw_val : w = (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [w, φ]; rw [phase_two_pi_div_three]; ring
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hw_ne1 : w ≠ 1 := by
    intro h; have hre := congrArg Complex.re h; rw [hw_val] at hre; norm_num at hre
  have hw_sq_ne1 : w ^ 2 ≠ 1 := by
    intro h
    have hw2 : w ^ 2 = -(1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hw_val]; push_cast; ring_nf; rw [Complex.I_sq, hsq]; ring
    have hre := congrArg Complex.re h
    rw [hw2] at hre
    norm_num at hre
  have hw_cube : w ^ 3 = -1 := by
    rw [hw_val]; push_cast; ring_nf
    rw [show Complex.I ^ 2 = -1 from Complex.I_sq,
      show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
      show ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 = 3 * ((Real.sqrt 3 : ℝ) : ℂ) by
        rw [pow_succ, hsq, mul_comm], hsq]
    ring
  have hw_six : w ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hw_cube]; norm_num
  have hord_dvd : orderOf w ∣ 6 := orderOf_dvd_of_pow_eq_one hw_six
  have hord6 : orderOf w = 6 := by
    have hpos : 0 < orderOf w := Nat.pos_of_dvd_of_pos hord_dvd (by norm_num)
    have hle : orderOf w ≤ 6 := Nat.le_of_dvd (by norm_num) hord_dvd
    have hne1 : orderOf w ≠ 1 := fun h => hw_ne1 (orderOf_eq_one_iff.mp h)
    have hne2 : orderOf w ≠ 2 := fun h => hw_sq_ne1 (by rw [← h]; exact pow_orderOf_eq_one w)
    have hne3 : orderOf w ≠ 3 := fun h => by
      have h1 : w ^ 3 = 1 := by rw [← h]; exact pow_orderOf_eq_one w
      rw [hw_cube] at h1; norm_num at h1
    interval_cases h : orderOf w <;> simp_all
  have hord_not_odd : ¬ Odd (orderOf w) := by
    rw [hord6]
    rintro ⟨k, hk⟩
    omega
  have hreg : ∀ N : ℕ, dirichletSum N (-phase φ) ≠ 0 := by
    intro N hN
    have hex : ∃ M, dirichletSum M w = 0 := ⟨N, hN⟩
    exact hord_not_odd ((exists_cutoff_exceptional_iff_odd_order hw0).mp hex).2
  have hp_eq : p * phase 0 = 1 := by dsimp only [p]; simp [leftEvent, phase]
  have hq_eq : q / phase 0 = 0 := by dsimp only [q]; simp [rightEvent, phase]
  have hcos_neg : Real.cos φ < 0 := by
    dsimp only [φ]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hA_val : (1 : ℂ) + (p * phase 0) / (-phase φ) + (q / phase 0) * (-phase φ) =
      (3 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hp_eq, hq_eq, zero_mul, add_zero, div_neg, one_div, ← phase_neg]
    dsimp only [φ]
    rw [phase_neg_two_pi_div_three]
    push_cast; ring
  have hval_ne : (3 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [add_re, div_ofNat_re, re_ofNat, mul_re, ofReal_re, I_re, ofReal_im, I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_re] at hre
    norm_num at hre
  have hA_ne : (1 : ℂ) + (p * phase 0) / (-phase φ) + (q / phase 0) * (-phase φ) ≠ 0 := by
    rwa [hA_val]
  refine ⟨hord6, hreg, ?_, ?_, hval_ne, ?_⟩
  · rw [physical_outer_limit_iff 1 1 0 2 1 1 0 0 φ]
    exact ⟨by norm_num [phase], Or.inr (by simpa [zero_add] using hreg)⟩
  · intro x
    have h := physical_sum_first 1 1 0 1 1 0 φ 0 φ x (by ring)
    have hrhs : (1 : ℂ) - ((1 / 1 : ℝ) : ℂ) * 1 * phase (-φ) - ((1 / 1 : ℝ) : ℂ) * 0 * phase φ =
        (3 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp only [φ]
      rw [phase_neg_two_pi_div_three]
      push_cast; ring
    simpa only [p, q, hrhs] using h
  · exact mixedValue_norm_diverges hcos_neg 1 (p * phase 0) (q / phase 0) hA_ne

/-- **Witness 3 (`cutoff_values_agree_iff` vs. `cutoffValue_tendsto_iff` separation):**
at `w = -phase (π / 3)` (odd order `3`) with `b = 0, h = w, j = 1`, the regular volume-first value
`b + h + j` equals the bilateral sum-first value `b + h / w + j * w`, yet `cutoffValue N w 0 w 1`
still has NO limit as `N → ∞` because `h ≠ j` and `dirichletSum 1 w = 0`. -/
theorem agreed_regular_value_still_oscillates_witness :
    let w : ℂ := -phase (Real.pi / 3)
    ((0 : ℂ) + w + 1 = 0 + w / w + 1 * w) ∧
    (∀ L : ℂ, ¬ Tendsto (fun N => cutoffValue N w 0 w 1) atTop (𝓝 L)) := by
  intro w
  obtain ⟨hw0, hw_ne1, _, _, _, hd1, _⟩ := neg_phase_pi_div_three_props
  refine ⟨?_, ?_⟩
  · exact (cutoff_values_agree_iff hw0 0 w 1).mpr (Or.inr (by ring))
  · intro L hL
    rcases ((cutoffValue_tendsto_iff hw0 0 w 1 L).mp hL).2 with heq | hreg
    · exact hw_ne1 heq
    · exact hreg 1 hd1

/-- **Witness 4 (Finite-volume zero denominator with nonzero numerator + small-mass scaling):**
1. At `N = 1, w = -1`, there exists `x₀ > 0` with `cutoffDen 1 (-1) x₀ = 0` while
   `cutoffNum 1 (-1) 0 1 0 x₀ ≠ 0`, so `cutoffRatio 1 (-1) 0 1 0 x₀ = 0` via totalized division
   (`cutoffRatio_of_den_zero`), whereas `cutoffDen 1 (-1) x ≠ 0` eventually as `x → ∞`.
2. For `κ(m) = m + m ^ 2`, `κ(m) / m → 1` as `m → 0+` (`mass_ratio_limit_iff`), whereas
   `(1 / m) / m → atTop` as `m → 0+` (`inverse_mass_ratio_diverges`). -/
theorem finite_volume_zero_denominator_and_mass_scaling_witness :
    (∃ x₀ : ℝ, 0 < x₀ ∧
      cutoffDen 1 (-1) x₀ = 0 ∧
      cutoffNum 1 (-1) 0 1 0 x₀ ≠ 0 ∧
      cutoffRatio 1 (-1) 0 1 0 x₀ = 0) ∧
    (∀ᶠ x in atTop, cutoffDen 1 (-1) x ≠ 0) ∧
    Tendsto (fun m : ℝ => (m + m ^ 2) / m) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto (fun m : ℝ => (1 / m) / m) (𝓝[>] (0 : ℝ)) atTop := by
  have hb_neg : ∀ (n : ℤ) (x : ℝ), besselI (-n) x = besselI n x := by
    intro n x
    simp [besselI, LeanHEP.Topics.StrongCP.AnalyticInsertion.coeff,
      LeanHEP.Topics.StrongCP.AnalyticInsertion.kernel, Real.cos_neg]
  have hb0_zero : besselI 0 0 = 1 := by
    simp [besselI, LeanHEP.Topics.StrongCP.AnalyticInsertion.coeff,
      LeanHEP.Topics.StrongCP.AnalyticInsertion.kernel, Real.pi_ne_zero]
  have hb1_zero : besselI 1 0 = 0 := by
    simp [besselI, LeanHEP.Topics.StrongCP.AnalyticInsertion.coeff,
      LeanHEP.Topics.StrongCP.AnalyticInsertion.kernel]
  have hden_eq : ∀ x : ℝ, cutoffDen 1 (-1) x = ((besselI 0 x - 2 * besselI 1 x : ℝ) : ℂ) := by
    intro x
    unfold cutoffDen
    have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
    rw [hIcc]
    simp [hb_neg 1 x]
    ring
  have hnum_eq : ∀ x : ℝ,
      cutoffNum 1 (-1) 0 1 0 x = ((-besselI 0 x + besselI 1 x - besselI 2 x : ℝ) : ℂ) := by
    intro x
    unfold cutoffNum
    have hIcc : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
    rw [hIcc]
    simp
    ring
  let g : ℝ → ℝ := fun x => besselI 0 x - 2 * besselI 1 x
  have hg_cont : Continuous g := (besselI_continuous 0).sub (continuous_const.mul (besselI_continuous 1))
  have hg0 : g 0 = 1 := by simp [g, hb0_zero, hb1_zero]
  have hrat_tendsto : Tendsto (fun x : ℝ => besselI 1 x / besselI 0 x) atTop (𝓝 1) := by
    have h := (both_neighbors_at_zero 0).1
    have hre := (Complex.continuous_re.tendsto (-1 : ℂ)).comp h
    have hneg : Tendsto (fun x : ℝ => -(besselI 1 x / besselI 0 x)) atTop (𝓝 (-1 : ℝ)) := by
      refine hre.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp [sectorWeight, phase]
      ring
    simpa using hneg.neg
  have hev_neg : ∀ᶠ x : ℝ in atTop, g x < 0 := by
    have hlt : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) < besselI 1 x / besselI 0 x :=
      hrat_tendsto.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlt] with x hx hhalf
    have hI0 : 0 < besselI 0 x := LeanHEP.Topics.StrongCP.Extensions.T001_92.besselI_pos 0 hx
    have h1 : (1 / 2 : ℝ) * besselI 0 x < besselI 1 x := (lt_div_iff₀ hI0).mp hhalf
    dsimp only [g]
    linarith
  obtain ⟨x₁, hx₁_pos, hx₁_neg⟩ : ∃ x₁ : ℝ, 0 < x₁ ∧ g x₁ < 0 := by
    have hboth := (eventually_gt_atTop (0 : ℝ)).and hev_neg
    exact hboth.exists
  have hmem : (0 : ℝ) ∈ Set.Icc (g x₁) (g 0) := ⟨hx₁_neg.le, by linarith [hg0]⟩
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
    intermediate_value_Icc' hx₁_pos.le hg_cont.continuousOn hmem
  have hx₀_pos : 0 < x₀ := by
    rcases lt_or_eq_of_le hx₀_mem.1 with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq, hg0] at hx₀_zero
      norm_num at hx₀_zero
  have hden0 : cutoffDen 1 (-1) x₀ = 0 := by
    rw [hden_eq x₀]
    simpa [g] using congrArg (fun r : ℝ => (r : ℂ)) hx₀_zero
  have hnum_ne : cutoffNum 1 (-1) 0 1 0 x₀ ≠ 0 := by
    rw [hnum_eq x₀]
    intro h
    have hre := congrArg Complex.re h
    simp only [ofReal_re, zero_re] at hre
    have hI1 : 0 < besselI 1 x₀ := LeanHEP.Topics.StrongCP.Extensions.T001_92.besselI_pos 1 hx₀_pos
    have hI2 : 0 < besselI 2 x₀ := LeanHEP.Topics.StrongCP.Extensions.T001_92.besselI_pos 2 hx₀_pos
    have hI0_eq : besselI 0 x₀ = 2 * besselI 1 x₀ := by dsimp only [g] at hx₀_zero; linarith
    linarith
  refine ⟨⟨x₀, hx₀_pos, hden0, hnum_ne, cutoffRatio_of_den_zero hden0 0 1 0⟩,
    cutoffDen_eventually_ne 1 (by norm_num), ?_,
    inverse_mass_ratio_diverges (by norm_num : (0 : ℝ) < 1)⟩
  rw [mass_ratio_limit_iff (fun m : ℝ => m + m ^ 2) 1]
  rw [Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [self_mem_nhdsWithin] with m hm h0
    exact (hm.ne' h0).elim)]
  have hcongr : (fun m : ℝ => (m + m ^ 2 - 1 * m) / m) =ᶠ[𝓝[>] (0 : ℝ)] fun m => m := by
    filter_upwards [self_mem_nhdsWithin] with m hm
    have hm_ne : m ≠ 0 := hm.ne'
    field_simp [hm_ne]
    ring
  rw [tendsto_congr' hcongr]
  exact tendsto_id.mono_left nhdsWithin_le_nhds

end

end LeanHEP.Topics.StrongCP.Audits.R001_194
