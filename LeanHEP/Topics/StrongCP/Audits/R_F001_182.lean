import LeanHEP.Topics.StrongCP.Extensions.T001_182

/-! # Audit of the maximal exponent at angle π

Work with the supremum itself. At α = 2/π the two maximizers give the same
height and the height has nonzero derivative. The limiting denominator of
a normalized observable depends separately on the chosen coefficients.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_182

open Real Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_182
open LeanHEP.Topics.StrongCP.Extensions.T001_182.MaximalExponent

noncomputable section

/-- Only positive parameters enter the comparison with the selected saddle. -/
def peak (a : ℝ) : ℝ := ⨆ t : ℝ, phiBessel a π t

lemma peak_germ {a : ℝ} (ha : 0 < a) :
    peak =ᶠ[𝓝 a] maximumValue := by
  filter_upwards [lt_mem_nhds ha] with b hb
  exact (maximumValue_eq_iSup hb).symm

/-- Both reflected points attain the supremum. Its derivative at this
parameter is negative, even though its derivative at the transition is zero. -/
theorem split_peak :
    phiBessel (2 / π) π (π / 2) = peak (2 / π) ∧
    phiBessel (2 / π) π (3 * π / 2) = peak (2 / π) ∧
    peak (2 / π) = -π / 4 ∧ HasDerivAt peak (-(π ^ 2) / 8) (2 / π) := by
  have ha : 0 < 2 / π := by positivity
  have hb : 2 / π < 1 := (div_lt_one pi_pos).mpr (by linarith [pi_gt_three])
  have ht : leftSaddle (2 / π) = π / 2 := by
    refine ((leftSaddle_spec ha hb).2.2.1 _ ⟨by positivity, by linarith [pi_pos]⟩ ?_).symm
    rw [sin_pi_div_two]
    field_simp
    ring
  have hleft : phiBessel (2 / π) π (π / 2) = peak (2 / π) := by
    rw [(peak_germ ha).eq_of_nhds, maximumValue, ht]
  refine ⟨hleft, ?_, ?_, ?_⟩
  · rw [← hleft, show 3 * π / 2 = 2 * π - π / 2 by ring]
    unfold phiBessel
    rw [cos_two_pi_sub]
    ring
  · rw [← hleft, phiBessel, cos_pi_div_two]
    field_simp
    ring
  · have hd := (hasDerivAt_maximumValue ha hb).congr_of_eventuallyEq (peak_germ ha)
    rw [ht, show -((π - π / 2) ^ 2) / 2 = -(π ^ 2) / 8 by ring] at hd
    exact hd

/-- The slopes at the transition apply to the derivative of the actual
supremum. The arbitrary extension of the saddle to nonpositive α is immaterial. -/
theorem critical_slopes :
    HasDerivAt peak 0 1 ∧ ContinuousAt (deriv peak) 1 ∧
    Tendsto (slope (deriv peak) 1) (𝓝[<] 1) (𝓝 3) ∧
    Tendsto (slope (deriv peak) 1) (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨hd, hc, hl, hr, _⟩ := maximumValue_critical_regularity
  have he := peak_germ (show (0 : ℝ) < 1 by norm_num)
  have hs : slope (deriv maximumValue) 1 =ᶠ[𝓝 1] slope (deriv peak) 1 := by
    filter_upwards [he.deriv] with a ha
    simp only [slope_def_field, ha, he.deriv.eq_of_nhds]
  exact ⟨hd.congr_of_eventuallyEq he, hc.congr he.deriv.symm,
    hl.congr' (hs.filter_mono nhdsWithin_le_nhds),
    hr.congr' (hs.filter_mono nhdsWithin_le_nhds)⟩

/-- The constant mode gives a nonvanishing reflected sum at the split peak. -/
theorem constant_mode_pair :
    localGen deltaZero (π / 2) + localGen deltaZero (-(π / 2)) = 2 := by
  have h (t : ℝ) : localGen deltaZero t = 1 := by
    unfold localGen
    rw [tsum_eq_single (0 : ℤ)]
    · simp [deltaZero]
    · intro j hj
      simp [deltaZero, hj]
  rw [h, h, one_add_one_eq_two]

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_182
