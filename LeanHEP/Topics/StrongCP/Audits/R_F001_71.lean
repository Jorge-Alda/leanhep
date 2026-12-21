/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_71

/-!
# Local phases and nonzero rates in the fixed-cutoff expansion

The total phase controls the outer window. The local phase still weights the
two entries of the odd denominator separately. We test this distinction at
fixed cutoffs and check both rate criteria on the same cancelling window.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_71

open Filter Topology
open LeanHEP.Topics.StrongCP.BesselHigherOrder
open LeanHEP.Topics.StrongCP.BesselKernel
open LeanHEP.Topics.StrongCP.ExteriorRemoval
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel

noncomputable section

/-- For `m = 0`, `θ = −π/2` and `α = π/2`, the two weighted entries equal `-i`.
The three outer terms therefore give a leading coefficient of `-6i`. -/
theorem odd_leading_term :
    coeff0 0 (-(Real.pi / 2)) (Real.pi / 2) 1 1 Z_odd = -6 * Complex.I := by
  have hw : sectorWindow 1 = ({-1, 0, 1} : Finset ℤ) := by decide
  have hb : extPhaseBase 0 (Real.pi / 2) = Complex.I := by
    simp only [extPhaseBase, pow_zero, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  have hi : Complex.I⁻¹ = -Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [coeff0_eq]
  unfold phaseWindowSum localMoment0
  rw [hw]
  simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
  norm_num [effAngle, localWeighted, localPhase, hb, Z_odd, hi]
  ring

/-- At `M = N = 1` both phase choices have effective angle zero.
Only the untwisted choice in this pair has identically zero denominator. -/
theorem zero_angle_contrast :
    effAngle (-(Real.pi / 2)) (Real.pi / 2) 0 = effAngle 0 0 0 ∧
    effAngle 0 0 0 = 0 ∧
    (∀ x, eq12Sum besselKernel 0 0 0 1 1 x Z_odd = 0) ∧
    (∀ᶠ x in atTop, eq12Sum besselKernel 0 (-(Real.pi / 2)) (Real.pi / 2) 1 1 x Z_odd ≠ 0) := by
  refine ⟨by simp [effAngle], by simp [effAngle],
    fun x => (exact_zero_denominator_contrast 1 x).1, ?_⟩
  have h := eq12_order_zero 0 (-(Real.pi / 2)) (Real.pi / 2) 1 1 Z_odd
  rw [odd_leading_term] at h
  have hn : (-6 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  filter_upwards [h.eventually_ne hn] with x hx
  exact fun hz => hx (by rw [hz, zero_div])

/-- At `m = α = 0`, `θ = 2π/3` and `M = N = 1`, the point insertion over `Z_cancel`
has a nonzero linear rate and no nonzero quadratic rate. The self-quotient has neither. -/
theorem cancelling_rates :
    let F := fun x => eq12Sum besselKernel 0 (2 * Real.pi / 3) 0 1 1 x
    let rate := fun (O : ℤ → ℂ) (p : ℕ) =>
      ∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun x => (F x O / F x Z_cancel) / (x : ℂ) ^ p) atTop (𝓝 L)
    rate delta0 1 ∧ ¬ rate delta0 2 ∧ ¬ rate Z_cancel 1 ∧ ¬ rate Z_cancel 2 := by
  obtain ⟨hs, h0, h1, h2, _, _, hlin⟩ := cancelling_double_zero_witness
  have hn : coeff2 0 (2 * Real.pi / 3) 0 1 1 Z_cancel ≠ 0 := by rw [h2]; norm_num
  have hd : coeff0 0 (2 * Real.pi / 3) 0 1 1 delta0 = 0 := by
    rw [coeff0_eq, hs, zero_mul]
  dsimp only
  simp only [pow_one]
  exact ⟨⟨4 / 3, by norm_num, hlin⟩,
    fun h => (quadratic_rate_ne_zero_iff h0 h1 hn).mp h hd,
    fun h => (linear_rate_ne_zero_iff h0 h0 h1 hn).mp h h1,
    fun h => (quadratic_rate_ne_zero_iff h0 h1 hn).mp h h0⟩

end
end LeanHEP.Topics.StrongCP.Audits.R_F001_71
