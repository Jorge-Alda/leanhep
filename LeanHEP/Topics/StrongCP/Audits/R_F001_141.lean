import LeanHEP.Topics.StrongCP.Extensions.T001_141

/-!
Independent checks for R-F001-141 on Ai:2020ptm#EQ-02.
We test the two signs of the sector index in ℂ and check the case of zero amplitude.

@philip-soerensen-physics | GPT-6.3-Astra | ultra
-/

open Filter Topology LeanHEP
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_102
open LeanHEP.Topics.StrongCP.Extensions.T001_141

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_141

/-- The normalized ratio for c = V = 1 and S = α = θ = 0. -/
def ratio (G H : ℂ) (d : ℤ) (m : ℝ) : ℂ :=
  (sectorZ (m : ℂ) 1 0 0 d)⁻¹ • sectorCorr G H 0 (m : ℂ) 1 m 0 0 d

/-- The denominator is nonzero throughout the approach from positive masses. -/
theorem denominator_nonzero (d : ℤ) {m : ℝ} (hm : 0 < m) : sectorZ (m : ℂ) 1 0 0 d ≠ 0 := by
  have harg : 2 * ((m : ℂ) * 1) = ((2 * m : ℝ) : ℂ) := by push_cast; ring
  rw [sectorZ, harg, besselIC_ofReal]
  exact mul_ne_zero (zpow_ne_zero _ (twist_ne_zero 0 0))
    (Complex.ofReal_ne_zero.mpr (besselI_pos_of_pos (mul_pos two_pos hm) d).ne')

/-- For H = 1, choosing G = d at d = ±1 gives no finite limit in either sector. -/
theorem two_signs (L : ℂ) :
    ¬ Tendsto (ratio 1 1 1) (𝓝[>] 0) (𝓝 L) ∧
    ¬ Tendsto (ratio (-1) 1 (-1)) (𝓝[>] 0) (𝓝 L) := by
  delta ratio
  constructor
  · have hp : (1 : ℂ) • projR (1 : ℂ) ≠ 0 := by norm_num [projR, smul_eq_mul]
    simpa only [one_mul, Complex.ofReal_one] using
      fixedSectorRatio_pos_not_tendsto (1 : ℂ) 1 0 (c := 1) (V := 1) one_pos one_pos
        0 0 (d := 1) (by decide) hp L
  · have hp : (1 : ℂ) • projL (-1 : ℂ) ≠ 0 := by norm_num [projL, smul_eq_mul]
    simpa only [one_mul, Complex.ofReal_one] using
      fixedSectorRatio_neg_not_tendsto (-1 : ℂ) 1 0 (c := 1) (V := 1) one_pos one_pos
        0 0 (d := -1) (by decide) hp L

/-- Setting H = 0 in this family gives a finite limit for every G and d. -/
theorem zero_amplitude (G : ℂ) (d : ℤ) : Tendsto (ratio G 0 d) (𝓝[>] 0) (𝓝 0) := by
  have he : ratio G 0 d = fun _ => 0 := by
    funext m
    simp [ratio, sectorCorr]
  rw [he]
  exact tendsto_const_nhds

end LeanHEP.Topics.StrongCP.Audits.R_F001_141
