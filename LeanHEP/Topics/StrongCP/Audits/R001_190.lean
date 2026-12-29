import LeanHEP.Topics.StrongCP.Extensions.T001_190

/-!
# R001-190. A unit insertion at the tie between two modes

Fix Wilson coupling zero, one interior face, insertion charge one and angle π.
As the exterior grows, removing the charge cutoff first gives 1/3. Reversing
the limits gives zero. The first calculation uses both leading modes.
-/

open Filter
open scoped Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_190

namespace LeanHEP.Topics.StrongCP.Audits.R001_190

/-- At twist 1/2 the shifted coefficients at 3/2 and 1/2 have ratio −1/3. -/
theorem shifted_half :
    modeCoeff (wilsonWeight 0) (3/2) / modeCoeff (wilsonWeight 0) (1/2) = -(1/3) := by
  rw [wilsonZero_modeCoeff (by norm_num), wilsonZero_modeCoeff (by norm_num),
    show (3/2 : ℝ) * Real.pi = Real.pi / 2 + Real.pi by ring,
    show (1/2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]
  ring

/-- The cutoff denominator is eventually nonzero in the sum-first order. -/
theorem half_orders :
    (∀ᶠ B : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
      cutoffWindowIntegral (wilsonWeight 0) 1 B K (1/2) 0 ≠ 0) ∧
    Tendsto (fun B => limUnder atTop (fun K =>
      cutoffWindowRatio (wilsonWeight 0) 1 B K (1/2) 1)) atTop (𝓝 (1/3 : ℂ)) ∧
    Tendsto (fun K => limUnder atTop (fun B =>
      cutoffWindowRatio (wilsonWeight 0) 1 B K (1/2) 1)) atTop (𝓝 (0 : ℂ)) := by
  obtain ⟨hd, ht⟩ := wilson_modeSumRatio_tendsto_half 1 (β := 0) (u := 1/2)
    le_rfl 0 1 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hd, eventually_ge_atTop 2] with B hden hB
    filter_upwards [eventually_ge_atTop (1+B)] with K hK
    rw [cutoffWindowIntegral_eq_modes _ le_rfl hB hK]
    simpa [pow_add] using Complex.ofReal_ne_zero.mpr hden
  · have hc : modeCoeff (wilsonWeight 0) (1/2) ≠ 0 :=
      (wilson_modeCoeff_nearest_pos le_rfl (by norm_num)).ne'
    have h := (div_eq_iff hc).mp shifted_half
    rw [Int.cast_one, show (1/2 : ℝ) + 1 = 3/2 by norm_num,
      show -(1/2 : ℝ) + 1 = 1/2 by norm_num, pow_one, pow_one, h,
      show (-(1/3) * modeCoeff (wilsonWeight 0) (1/2) + modeCoeff (wilsonWeight 0) (1/2)) /
        (2 * modeCoeff (wilsonWeight 0) (1/2)) = 1/3 by field_simp; ring] at ht
    have hcplx := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
    push_cast at hcplx
    refine hcplx.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with B hB
    have hi : Tendsto (fun K => cutoffWindowRatio (wilsonWeight 0) 1 B K (1/2) 1)
        atTop (𝓝 (modeSumRatio (wilsonWeight 0) 1 B (1/2) 1 : ℂ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1+B)] with K hK
      exact (cutoffWindowRatio_eq_modeSumRatio _ le_rfl hB hK _ _).symm
    exact hi.limUnder_eq.symm
  · have hr := (cutoffWindowRatio_outer_rat_iff (wilsonWeight 0) 1 le_rfl 1
      (q := 2) (by decide) (by decide) 1 0).mpr
    norm_num at hr
    apply hr
    rw [wilsonZero_modeCoeff (by norm_num)]
    simp

end LeanHEP.Topics.StrongCP.Audits.R001_190
