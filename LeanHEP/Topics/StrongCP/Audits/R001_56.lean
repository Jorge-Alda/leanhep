/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_56
import Mathlib.Algebra.BigOperators.Field

/-!
# Denominator conditions and observable dependence in T001-56 (R001-56)

Ai:2024cnp, cpconservation.tex L622–638 (EQ-12 and EQ-13), and Ai:2025quf,
clearingcomment.tex L257–261 (EQ-11). We test the finite model with a fixed
positive weight on three sites and a bounded insertion supported at zero.

* With Nf = 2 and α = 0 the x-first diagonal limit is 1/4 for every θ.
  At an odd root the first moments vanish, so the two subsequences agree.
* With Nf = 1, α = 0 and θ = −π every exterior window is regular, but
  the reweighted local denominator is zero. For each fixed N ≥ 1 the
  bounded-total quotient divided by x tends to 1. Its denominator is
  eventually nonzero. The independent-cutoff denominator is exactly zero.

All limits involving K are conditional on the same ChargeCutoff.Kernel
inputs as T001-56. No continuum realization is assumed.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_56

open Filter PhaseFactorizedSectorModel OddRootOfUnityClassification SubleadingRootOfUnity
open ChargeCutoff ExteriorRemoval
open scoped Topology

noncomputable section

/-- Values 1, 2, 1 at −1, 0, 1. Taking half the indicator at zero gives δ₀. -/
def Z (j : ℤ) : ℂ := (if j = -1 then 1 else 0) +
  (if j = 0 then 2 else 0) + (if j = 1 then 1 else 0)

theorem insertion (j : ℤ) : delta0 j = (if j = 0 then (1/2 : ℂ) else 0) * Z j := by
  by_cases h : j = 0 <;> simp [h, delta0, Z]

/-- Evaluate a three-site sum once, for any coefficients on the sites. -/
lemma sum_Z {N : ℕ} (hN : 1 ≤ N) (v : ℤ → ℂ) :
    ∑ j ∈ sectorWindow N, v j * Z j = v (-1) + v 0 * 2 + v 1 := by
  have hm : (-1 : ℤ) ∈ sectorWindow N := by simp only [sectorWindow, Finset.mem_Icc]; omega
  have hz : (0 : ℤ) ∈ sectorWindow N := by simp [sectorWindow]
  have hp : (1 : ℤ) ∈ sectorWindow N := by simp only [sectorWindow, Finset.mem_Icc]; omega
  simp [Z, mul_add, Finset.sum_add_distrib, mul_ite, hm, hz, hp]

lemma sum_delta {N : ℕ} (v : ℤ → ℂ) :
    ∑ j ∈ sectorWindow N, v j * delta0 j = v 0 := by
  have hz : (0 : ℤ) ∈ sectorWindow N := by simp [sectorWindow]
  simp [delta0, mul_ite, hz]

lemma zero_moment {N : ℕ} (hN : 1 ≤ N) :
    localMoment0 1 0 N Z = 0 ∧ localMoment1 1 0 N Z = 0 := by
  unfold localMoment0 localMoment1 localWeighted
  simp only [← mul_assoc, sum_Z hN]
  norm_num [localPhase, extPhaseBase]

lemma positive_moment {N : ℕ} (hN : 1 ≤ N) :
    localMoment0 2 0 N Z = 4 ∧ localMoment1 2 0 N Z = 0 := by
  unfold localMoment0 localMoment1 localWeighted
  simp only [← mul_assoc, sum_Z hN]
  norm_num [localPhase, extPhaseBase]

/-- At θ = −π the independent-cutoff local denominator vanishes as well. -/
theorem independent_zero {N : ℕ} (hN : 1 ≤ N) :
    window (-Real.pi) N delta0 = 1 ∧ window (-Real.pi) N Z = 0 := by
  refine ⟨window_delta0 _ _, ?_⟩
  have hp : phaseExp (-Real.pi) = -1 := by
    rw [phaseExp, Complex.ofReal_neg, mul_neg, Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I]
    norm_num
  rw [window, sum_Z hN, hp]
  norm_num

/-- In the independent sum the denominator is exactly zero for every x.
The eventual equality of quotients then compares two totalized zeros. -/
theorem independent_totalized (K : Kernel) {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (x : ℝ) :
    eq09Sum K 1 (-Real.pi) 0 N M x Z = 0 ∧
      eq09Sum K 1 (-Real.pi) 0 N M x delta0 / eq09Sum K 1 (-Real.pi) 0 N M x Z = 0 := by
  have h : eq09Sum K 1 (-Real.pi) 0 N M x Z = 0 := by
    rw [eq09Sum_eq_mul, (independent_zero hN).2, zero_mul]
  exact ⟨h, by rw [h, div_zero]⟩

lemma regular (N : ℕ) : phaseWindowSum (effAngle (-Real.pi) 0 1) N ≠ 0 := by
  have hz : (0 : ℤ) ∈ sectorWindow N := by simp [sectorWindow]
  have hn := Finset.card_pos.mpr (show (sectorWindow N).Nonempty from ⟨0, hz⟩)
  simpa [phaseWindowSum, effAngle] using hn.ne'

/-- The diagonal iterated limit exists even at odd roots for this insertion
when the exterior base is +1. The first moments of both sequences vanish. -/
theorem all_angles (K : Kernel) (θ : ℝ) :
    IteratedLimit (fun N x => eq12Sum K 2 θ 0 N N x delta0 / eq12Sum K 2 θ 0 N N x Z)
      atTop atTop (1/4 : ℂ) := by
  refine ⟨fun _ => 1/4, ?_, tendsto_const_nhds⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨hz, hz1⟩ := positive_moment hN
  by_cases h : phaseWindowSum (effAngle θ 0 2) N = 0
  · have H := eq12_ratio_at_phase_zero K 2 θ 0 N N delta0 Z h (by rw [hz, hz1]; norm_num)
    simpa [localMoment0_delta0, localMoment1_delta0, hz, hz1] using H
  · have hZ : window 0 N (localWeighted 2 0 Z) = 4 := by
      simpa [window, phaseExp, localMoment0] using hz
    have H := eq12_ratio_regular K 2 θ 0 N N delta0 Z h (by rw [hZ]; norm_num)
    have hO : window 0 N (localWeighted 2 0 delta0) = 1 := by
      simpa [window, phaseExp, localMoment0] using localMoment0_delta0 2 0 N
    rwa [hO, hZ] at H

/-! Now take Nf = 1, α = 0, θ = −π. The effective angle is zero. -/

theorem regular_but_local_zero {N : ℕ} (hN : 1 ≤ N) :
    phaseWindowSum (effAngle (-Real.pi) 0 1) N ≠ 0 ∧
      window 0 N (localWeighted 1 0 Z) = 0 := by
  exact ⟨regular N, by simpa [window, phaseExp, localMoment0] using (zero_moment hN).1⟩

lemma total_form (K : Kernel) (N : ℕ) (x : ℝ) (u : ℤ → ℂ) :
    eq12Sum K 1 (-Real.pi) 0 N N x u =
      ∑ k ∈ sectorWindow N, ∑ j ∈ sectorWindow N,
        (localPhase 1 0 j * K.w x (k-j)) * u j := by
  rw [eq12Sum_eq_boundedTotal, Finset.sum_comm]
  unfold boundedTotal window localWeighted
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [effAngle, phaseExp, mul_right_comm]

lemma numerator_form (K : Kernel) (N : ℕ) (x : ℝ) :
    eq12Sum K 1 (-Real.pi) 0 N N x delta0 = ∑ k ∈ sectorWindow N, K.w x k := by
  rw [total_form]
  simp only [sum_delta, localPhase, zpow_zero, one_mul, sub_zero]

lemma denominator_form (K : Kernel) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    eq12Sum K 1 (-Real.pi) 0 N N x Z =
      ∑ k ∈ sectorWindow N, (2 * K.w x k - K.w x (k+1) - K.w x (k-1)) := by
  rw [total_form]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_Z hN]
  norm_num [localPhase, extPhaseBase]
  ring

/-- After multiplication by x, each normalized second difference tends to 1.
Only three fixed-index expansions enter at each k. -/
lemma scaled_difference (K : Kernel) (k : ℤ) :
    Tendsto (fun x : ℝ => (x : ℂ) *
      ((2 * K.w x k - K.w x (k+1) - K.w x (k-1)) / K.w x 0)) atTop (𝓝 1) := by
  have h := (((K.expansion.subleading_quad k).const_mul 2).sub
    (K.expansion.subleading_quad (k+1))).sub (K.expansion.subleading_quad (k-1))
  convert h using 1
  · funext x
    ring
  · push_cast
    ring_nf

lemma numerator_limit (K : Kernel) (N : ℕ) :
    Tendsto (fun x : ℝ => eq12Sum K 1 (-Real.pi) 0 N N x delta0 / K.w x 0)
      atTop (𝓝 ((sectorWindow N).card : ℂ)) := by
  simp_rw [numerator_form, Finset.sum_div]
  simpa using (tendsto_finsetSum (sectorWindow N) fun k _ => K.expansion.tendsto_one k)

lemma denominator_limit (K : Kernel) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun x : ℝ => (x : ℂ) * (eq12Sum K 1 (-Real.pi) 0 N N x Z / K.w x 0))
      atTop (𝓝 ((sectorWindow N).card : ℂ)) := by
  simp_rw [denominator_form K hN, Finset.sum_div, Finset.mul_sum]
  simpa using (tendsto_finsetSum (sectorWindow N) fun k _ => scaled_difference K k)

lemma card_ne_zero (N : ℕ) : ((sectorWindow N).card : ℂ) ≠ 0 := by
  have hz : (0 : ℤ) ∈ sectorWindow N := by simp [sectorWindow]
  exact_mod_cast (Finset.card_pos.mpr (show (sectorWindow N).Nonempty from ⟨0, hz⟩)).ne'

theorem eventually_nonzero (K : Kernel) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᶠ x in atTop, eq12Sum K 1 (-Real.pi) 0 N N x Z ≠ 0 := by
  filter_upwards [(denominator_limit K hN).eventually_ne (card_ne_zero N)] with x hx
  intro h
  apply hx
  rw [h, zero_div, mul_zero]

def ratio (K : Kernel) (N : ℕ) (x : ℝ) : ℂ :=
  eq12Sum K 1 (-Real.pi) 0 N N x delta0 / eq12Sum K 1 (-Real.pi) 0 N N x Z

/-- Every fixed N ≥ 1 is regular, yet the quotient grows like x. The
original denominator is eventually nonzero, so this is ordinary division. -/
theorem linear_growth (K : Kernel) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun x : ℝ => ratio K N x / (x : ℂ)) atTop (𝓝 1) := by
  have h := (numerator_limit K N).div (denominator_limit K hN) (card_ne_zero N)
  rw [div_self (card_ne_zero N)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.div_apply, ratio]
  rw [mul_comm (x : ℂ), div_mul_eq_div_div, div_div_div_cancel_right₀ (K.nonzero x hx)]

theorem no_inner (K : Kernel) {N : ℕ} (hN : 1 ≤ N) (L : ℂ) :
    ¬ Tendsto (ratio K N) atTop (𝓝 L) := by
  intro h
  have hzero : Tendsto (fun x : ℝ => (x : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  have h' := h.mul hzero
  rw [mul_zero] at h'
  exact one_ne_zero (tendsto_nhds_unique (linear_growth K hN) (by simpa [div_eq_mul_inv] using h'))

theorem no_iterated_limit (K : Kernel) :
    ¬ ∃ L, IteratedLimit (ratio K) atTop atTop L := by
  rintro ⟨_, g, hg, _⟩
  obtain ⟨N, hN, h⟩ := ((eventually_ge_atTop 1).and hg).exists
  exact no_inner K hN (g N) h

end

end LeanHEP.Topics.StrongCP.Audits.R001_56
