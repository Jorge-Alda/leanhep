import LeanHEP.Topics.StrongCP.Extensions.T001_201

/-!
# Moments in the sector sum and at fixed charge

Independent review of T001-201. The comparison uses the Bessel sector model of
Ai:2024cnp#EQ-96 and the fixed-flux prescription of #EQ-97
(cpconservation.tex, lines 1095–1102).
Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_201

open LeanHEP.Topics.StrongCP.Extensions.T001_201
open LeanHEP.Topics.StrongCP.GenFun (besselI_at_zero)

/-- For zero flavours, κ = 1/3, angle π/3 and Ω ≠ 0, the raw second
moment per volume is (1−Ω)/3. The mean density is i√3/3 and the connected
moment per volume stays at 1/3. -/
theorem raw_moment_crossing {Ω : ℝ} (hΩ : Ω ≠ 0) :
    besselMeanDensity 0 (1 / 3) Ω (Real.pi / 3) = Complex.I * ((Real.sqrt 3 / 3 : ℝ) : ℂ) ∧
    besselRawSecondMomentPerVol 0 (1 / 3) Ω (Real.pi / 3) = (((1 - Ω) / 3 : ℝ) : ℂ) ∧
    besselConnectedSecondMomentPerVol 0 (1 / 3) Ω (Real.pi / 3) = 1 / 3 := by
  obtain ⟨hr, hc⟩ := besselSecondMoments_eq 0 (1 / 3) hΩ (Real.pi / 3)
  rw [(besselMeanDensity_eq 0 (1 / 3) hΩ (Real.pi / 3)).1, hr, hc]
  constructor
  · congr 1
    norm_num [Real.sin_pi_div_three]
  constructor <;> norm_num [Real.sin_pi_div_three, Real.cos_pi_div_three, div_pow, Real.sq_sqrt]
  ring

/-- At charge three and total volume three the fixed-flux raw second moment
per volume is three and its connected part vanishes. At unit coupling the unit subvolume has
mean charge one and strictly positive variance per volume. -/
theorem fixed_flux_and_unequal_subvolumes :
    fixedRawSecondMomentPerVol 3 3 = 3 ∧ fixedConnectedSecondMomentPerVol 3 3 = 0 ∧
    subvolMean 1 1 2 3 = 1 ∧ 0 < subvolVariancePerVol 1 1 2 3 := by
  have hm := subvolMean_eq (κ := 1) (Ω₁ := 1) (Ω₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) 3
  have hv := subvolSecondMoment_and_variance_eq (κ := 1) (Ω₁ := 1) (Ω₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) 3
  exact ⟨by norm_num [fixedRawSecondMomentPerVol], by simp [fixedConnectedSecondMomentPerVol],
    by norm_num at hm; exact hm, hv.2.2.2⟩

/-- At zero coupling every nonzero total charge has zero conditional weight
at each index under Lean's division convention. The resulting total mass is zero. -/
theorem zero_coupling_conditional_mass (u v : ℝ) {q : ℤ} (hq : q ≠ 0) :
    (∀ j : ℤ, subvolProb 0 u v q j = 0) ∧ (∑' j : ℤ, subvolProb 0 u v q j) = 0 := by
  have hw (j : ℤ) : subvolProb 0 u v q j = 0 := by
    simp [subvolProb, besselI_at_zero, hq]
  exact ⟨hw, by simp [hw]⟩

end LeanHEP.Topics.StrongCP.Audits.R001_201
