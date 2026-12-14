import LeanHEP.Topics.StrongCP.Extensions.T001_17

/-!
# Adversarial Review Witness for `R-F001-17` (reviewing `F001-17` / `T001-17`)

Concrete non-vacuity and boundary witnesses certifying `F001-17`:
1. All three `K`-sign regimes (`K > 0`, `K = 0`, `K < 0`) of
   `heavyEigenvalue_sub_etaPrimeMassSq_regimes`.
2. Strict canted (`B0 * m < 4 * lam * f_pi ^ 2`), exact critical boundary
   (`B0 * m = 4 * lam * f_pi ^ 2`), and zero-coupling (`lam = 0`) instances of
   `chiral_dashen_sin_ne_zero_iff`.
3. The negative canted-branch limit `-m` as `lam → +∞`, complementing `canted_branch_tendsto`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_17

open Real Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification

/-- Concrete `K > 0` witness: `f_pi = B0 = lam = 1, m_u = 2, m_d = 1, θbar = ξ = φ_u = φ_d = 0`
gives `K = 4 > 0`, `D = 1`, and `0 ≤ μ_+ - m_{η'}² ≤ 1 / 8`. -/
theorem r_f001_17_gap_pos_K_witness :
    0 ≤ heavyEigenvalue 1 1 2 1 1 0 0 0 0 - etaPrimeMassSq 1 1 2 1 1 0 0 0 0 ∧
      heavyEigenvalue 1 1 2 1 1 0 0 0 0 - etaPrimeMassSq 1 1 2 1 1 0 0 0 0 ≤ 1 / 8 := by
  have h := (heavyEigenvalue_sub_etaPrimeMassSq_regimes 1 1 2 1 1 0 0 0 0).1
  have hK : (0 : ℝ) < 4 * 1 * 1 ^ 2 * cos (0 - 0 - 0) := by norm_num
  have hres := h hK
  norm_num [cos_pi_div_two] at hres
  exact ⟨by linarith [hres.1], by linarith [hres.2]⟩

/-- Concrete `K = 0` witness: at `ξ = π / 2, φ_u = φ_d = 0`, `K = 0`, `D = 1`,
and the gap equals `|D| = 1`. -/
theorem r_f001_17_gap_zero_K_witness :
    heavyEigenvalue 1 1 2 1 1 0 (π / 2) 0 0 - etaPrimeMassSq 1 1 2 1 1 0 (π / 2) 0 0 = 1 := by
  have h := (heavyEigenvalue_sub_etaPrimeMassSq_regimes 1 1 2 1 1 0 (π / 2) 0 0).2.1
  have hK : 4 * (1 : ℝ) * 1 ^ 2 * cos (π / 2 - 0 - 0) = 0 := by simp [cos_pi_div_two]
  have hres := h hK
  norm_num [cos_pi_div_two] at hres
  exact hres

/-- Concrete `K < 0` witness: at `ξ = π, φ_u = φ_d = 0, m_u = 6, m_d = 5`, `K = -4 < 0`,
`D = 1`, and `D² / (2K) = -1/8 ≤ 0 < gap`. -/
theorem r_f001_17_gap_neg_K_witness :
    (-1 / 8 : ℝ) ≤ 0 ∧
      0 < heavyEigenvalue 1 1 6 5 1 0 π 0 0 - etaPrimeMassSq 1 1 6 5 1 0 π 0 0 := by
  have h := (heavyEigenvalue_sub_etaPrimeMassSq_regimes 1 1 6 5 1 0 π 0 0).2.2
  have hK : 4 * (1 : ℝ) * 1 ^ 2 * cos (π - 0 - 0) < 0 := by norm_num [cos_pi]
  have hres := h hK
  exact ⟨by norm_num, hres.2⟩

/-- Strict canted Dashen-point witness (`B0 * m = 2 < 4 = 4 * lam * f_pi ^ 2`):
`(π / 3, π / 3)` is a global minimizer with `sin (π / 3) ≠ 0`. -/
theorem r_f001_17_dashen_strict_canted_witness :
    IsGlobalMinimizer (chiralCondensatePotential 1 1 2 2 1 0 (π - 0)) (π / 3) (π / 3) ∧
      sin (0 / 2 + π / 3) ≠ 0 := by
  have hvac := chiral_dashen_canted_vacua 1 1 2 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hratio : dashenCantingRatio 1 1 2 1 = 1 / 2 := by
    unfold dashenCantingRatio
    norm_num
  have harccos : arccos (dashenCantingRatio 1 1 2 1) = π / 3 := by
    rw [hratio, ← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]
  have hmin : IsGlobalMinimizer (chiralCondensatePotential 1 1 2 2 1 0 (π - 0)) (π / 3) (π / 3) := by
    rw [hvac.2.1]
    refine ⟨0, 0, Or.inl ?_⟩
    rw [harccos]
    constructor <;> ring
  have hsin : sin (0 / 2 + π / 3) ≠ 0 :=
    (chiral_dashen_sin_ne_zero_iff 1 1 2 1 0 (π / 3) (π / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmin).mpr (by norm_num)
  exact ⟨hmin, hsin⟩

/-- Critical boundary witness (`B0 * m = 4 = 4 * lam * f_pi ^ 2`):
`(0, 0)` is a global minimizer with `sin 0 = 0`, matching `chiral_dashen_sin_ne_zero_iff`. -/
theorem r_f001_17_dashen_critical_boundary_witness :
    IsGlobalMinimizer (chiralCondensatePotential 1 1 4 4 1 0 (π - 0)) 0 0 ∧
      sin (0 / 2 + (0 : ℝ)) = 0 := by
  have hal := chiral_dashen_aligned_vacuum 1 1 4 1 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hval : chiralCondensatePotential 1 1 4 4 1 0 (π - 0) 0 0 =
      2 * 1 * 1 ^ 4 - 2 * (1 ^ 2 * 1 * 4) :=
    (hal 0 0).2.mpr ⟨0, 0, by norm_num, by norm_num⟩
  have hmin : IsGlobalMinimizer (chiralCondensatePotential 1 1 4 4 1 0 (π - 0)) 0 0 := by
    intro φ_u φ_d
    rw [hval]
    exact (hal φ_u φ_d).1
  have hsin_not_ne : ¬ sin (0 / 2 + (0 : ℝ)) ≠ 0 :=
    mt (chiral_dashen_sin_ne_zero_iff 1 1 4 1 0 0 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmin).mp (by norm_num)
  exact ⟨hmin, not_not.mp hsin_not_ne⟩

/-- Zero-coupling witness (`lam = 0`, `4 * lam * f_pi ^ 2 = 0 ≤ 1 = B0 * m`):
`(0, 0)` is a global minimizer with `sin 0 = 0`. -/
theorem r_f001_17_dashen_zero_coupling_witness :
    IsGlobalMinimizer (chiralCondensatePotential 1 1 1 1 0 0 (π - 0)) 0 0 ∧
      sin (0 / 2 + (0 : ℝ)) = 0 := by
  have hal := chiral_dashen_aligned_vacuum 1 1 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hval : chiralCondensatePotential 1 1 1 1 0 0 (π - 0) 0 0 =
      2 * 0 * 1 ^ 4 - 2 * (1 ^ 2 * 1 * 1) :=
    (hal 0 0).2.mpr ⟨0, 0, by norm_num, by norm_num⟩
  have hmin : IsGlobalMinimizer (chiralCondensatePotential 1 1 1 1 0 0 (π - 0)) 0 0 := by
    intro φ_u φ_d
    rw [hval]
    exact (hal φ_u φ_d).1
  exact ⟨hmin, by simp⟩

/-- Negative canted branch limit `-m` as `lam → +∞`, complementing `canted_branch_tendsto`. -/
theorem r_f001_17_canted_neg_branch_tendsto (f_pi B0 m : ℝ) (hf : f_pi ≠ 0) :
    Tendsto (fun lam => -(m * √(1 - dashenCantingRatio f_pi B0 m lam ^ 2))) atTop (𝓝 (-m)) :=
  (canted_branch_tendsto f_pi B0 m hf).neg

end LeanHEP.Topics.StrongCP.Audits.R_F001_17
