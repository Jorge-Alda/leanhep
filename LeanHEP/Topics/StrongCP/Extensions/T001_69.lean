/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
import LeanHEP.Topics.StrongCP.Extensions.T001_60
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Zero Location, Ray Classification, and Transition Scaling at Phase π (`T001-69`)

Promoted from paper anomaly `ANOM-001-10` (`Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03`).

For the finite Bessel sum at phase `π`,
`D M x = ∑ n ∈ sectorWindow M, (-1)^n * besselI n x`,
`G M x = exp x * D M x`,
`h M x = exp x * (besselI M x + besselI (M + 1) x)`,
`H M x = ∫ t in 0..x, h M t`,
we have `G M x = 1 + (-1)^M * H M x` and, whenever `D M x ≠ 0`,
`rightInsertion coupling π 1 (M + 1) x = 1 - (-1)^M * h M x / G M x`.

## Main results proved (`0 sorryAx`)

1. **Rate function & critical slope `lambdaStar`:**
   `Phi y = y + √(1 + y^2) + log (y / (1 + √(1 + y^2)))` is strictly increasing and strictly
   concave on `(0, ∞)` with a unique positive zero `lambdaStar > 0` and critical rate
   `cStar = PhiDeriv lambdaStar = 1 + √(1 + lambdaStar^2) / lambdaStar > 2`.
2. **Elementary uniform Bessel & integral bounds (all `M ≥ 1`, all `x > 0`):**
   - Turán inequality `I_{n-1}(x) I_{n+1}(x) < I_n(x)^2` and ratio bounds
     `rho (x / (M + 1)) < I_{M+1}(x) / I_M(x) < rho (x / M)`.
   - Two-sided uniform bounds on `exp x * I_M(x)`, `h M x`, `h' M / h M`, and `H M x`.
3. **Transition point `a M` (`H M (a M) = 1`) and exact zero vs. finite ratio:**
   - For odd `M`, `a M` is the unique positive zero of `D M` and `partition coupling π (M+1) (a M) 1 = 0`.
   - For even `M`, `D M x > 0` and `partition coupling π (M+1) x 1 ≠ 0` for all `x > 0`.
   - Uniform bounds for all `M ≥ 1`:
     `lambdaStar * M + log M / (2 * cStar) + C_lo < a M < lambdaStar * M + log M / (2 * cStar) + C_hi`,
     hence `a M / M → lambdaStar` and `(a M - lambdaStar * M) / log M → 1 / (2 * cStar)`.
4. **Ray classification along `x = λ M` with uniform-in-`M` error bounds (both parities):**
   - Subcritical & critical (`0 < x ≤ lambdaStar * M`): `partition ≠ 0` for all `M ≥ 1`, and
     `‖rightInsertion ... - 1‖ ≤ (6 / √(2 * π)) / √M * exp (M * Phi (x / M))`.
     Hence `rightInsertion → 1` exponentially for `0 < λ < lambdaStar` and at `O(1/√M)` at `λ = lambdaStar`.
   - Supercritical (`x ≥ λ M` for fixed `λ > lambdaStar`): eventually `partition ≠ 0`, and
     `‖rightInsertion ... - (-√(1 + (M / x)^2))‖ ≤ C(λ) * log M / M`.
     In particular, along `x = λ M`, `rightInsertion → -√(1 + λ⁻²) < -1` (not `-1`!).
5. **`O(1)` transition scale around `a M`:**
   - For odd `M`, `u = 0` is an exact zero of `partition`, while for every fixed `u ≠ 0`
     eventually `partition ≠ 0` and
     `rightInsertion coupling π 1 (M + 1) (a M + u) → 1 + cStar * exp (cStar * u) / (1 - exp (cStar * u))`.
   - For even `M`, `partition ≠ 0` everywhere, and for every fixed `u : ℝ`,
     `rightInsertion coupling π 1 (M + 1) (a M + u) → 1 - cStar * exp (cStar * u) / (1 + exp (cStar * u))`.

- **Inspire Key:** `Ai:2022htq` (`arXiv:2205.15093v1`)
- **LaTeX Source:** `CP_proceedings_arxiv.tex:L120-L160` (`Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: medium`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_69

open Filter Topology Real Set
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10

noncomputable section

/-! ## Section 1: Rate function `Phi`, critical slope `lambdaStar`, and `cStar` -/

/-- The limiting Bessel ratio `ρ(y) = y / (1 + √(1 + y²))`. -/
def rho (y : ℝ) : ℝ := y / (1 + √(1 + y ^ 2))

/-- The exponential rate function `Φ(y) = y + √(1 + y²) + log (ρ(y))` for `y > 0`. -/
def Phi (y : ℝ) : ℝ := y + √(1 + y ^ 2) + log (rho y)

/-- Derivative of `Φ`: `Φ'(y) = 1 + √(1 + y²) / y`. -/
def PhiDeriv (y : ℝ) : ℝ := 1 + √(1 + y ^ 2) / y

lemma sqrt_one_add_sq_pos (y : ℝ) : 0 < √(1 + y ^ 2) := by positivity

lemma one_add_sqrt_pos (y : ℝ) : 0 < 1 + √(1 + y ^ 2) := by positivity

lemma rho_pos {y : ℝ} (hy : 0 < y) : 0 < rho y :=
  div_pos hy (one_add_sqrt_pos y)

lemma rho_lt_one {y : ℝ} (hy : 0 < y) : rho y < 1 := by
  unfold rho
  rw [div_lt_one (one_add_sqrt_pos y)]
  have h1 : y < √(1 + y ^ 2) :=
    calc y = √(y ^ 2) := (Real.sqrt_sq hy.le).symm
      _ < √(1 + y ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
  linarith

lemma rho_sq_eq {y : ℝ} (hy : 0 < y) : rho y ^ 2 + 2 / y * rho y = 1 := by
  unfold rho
  have hs : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hd : 1 + √(1 + y ^ 2) ≠ 0 := (one_add_sqrt_pos y).ne'
  field_simp [hy.ne', hd]
  nlinarith [hs]

lemma one_sub_rho_div_one_add_rho {y : ℝ} (hy : 0 < y) :
    (1 - rho y) / (1 + rho y) = √(1 + y ^ 2) - y := by
  unfold rho
  have hs : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hd1 : 1 + √(1 + y ^ 2) ≠ 0 := (one_add_sqrt_pos y).ne'
  have hd2 : 1 + √(1 + y ^ 2) + y ≠ 0 := by positivity
  have h1 : 1 - y / (1 + √(1 + y ^ 2)) = (1 + √(1 + y ^ 2) - y) / (1 + √(1 + y ^ 2)) := by
    field_simp [hd1]
  have h2 : 1 + y / (1 + √(1 + y ^ 2)) = (1 + √(1 + y ^ 2) + y) / (1 + √(1 + y ^ 2)) := by
    field_simp [hd1]
  rw [h1, h2, div_div_div_cancel_right₀ hd1, div_eq_iff hd2]
  nlinarith [hs]

lemma PhiDeriv_gt_two {y : ℝ} (hy : 0 < y) : 2 < PhiDeriv y := by
  unfold PhiDeriv
  have h1 : y < √(1 + y ^ 2) :=
    calc y = √(y ^ 2) := (Real.sqrt_sq hy.le).symm
      _ < √(1 + y ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith)
  have h2 : 1 < √(1 + y ^ 2) / y := (one_lt_div hy).mpr h1
  linarith

lemma PhiDeriv_eq_one_add_sqrt_inv {y : ℝ} (hy : 0 < y) :
    PhiDeriv y = 1 + √(1 + y⁻¹ ^ 2) := by
  unfold PhiDeriv
  congr 1
  rw [show √(1 + y ^ 2) / y = √(1 + y ^ 2) / √(y ^ 2) by rw [Real.sqrt_sq hy.le],
    ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp [hy.ne']
  ring

lemma PhiDeriv_strictAntiOn : StrictAntiOn PhiDeriv (Ioi 0) := by
  intro a ha b hb hab
  simp only [mem_Ioi] at ha hb
  rw [PhiDeriv_eq_one_add_sqrt_inv ha, PhiDeriv_eq_one_add_sqrt_inv hb]
  have hinv : b⁻¹ < a⁻¹ := inv_strictAnti₀ ha hab
  have hsq : b⁻¹ ^ 2 < a⁻¹ ^ 2 := sq_lt_sq' (by linarith [inv_pos.mpr hb]) hinv
  linarith [Real.sqrt_lt_sqrt (by positivity) (show 1 + b⁻¹ ^ 2 < 1 + a⁻¹ ^ 2 by linarith)]

lemma hasDerivAt_sqrt_one_add_sq (y : ℝ) :
    HasDerivAt (fun t => √(1 + t ^ 2)) (y / √(1 + y ^ 2)) y := by
  have h1 : HasDerivAt (fun t => 1 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add 1
  convert h1.sqrt (by positivity : (1 + y ^ 2 : ℝ) ≠ 0) using 1
  field_simp [(sqrt_one_add_sq_pos y).ne']

lemma hasDerivAt_Phi {y : ℝ} (hy : 0 < y) : HasDerivAt Phi (PhiDeriv y) y := by
  unfold Phi PhiDeriv rho
  have hsq := hasDerivAt_sqrt_one_add_sq y
  have hden : HasDerivAt (fun t => 1 + √(1 + t ^ 2)) (y / √(1 + y ^ 2)) y := by
    simpa using hsq.const_add 1
  have hrho : HasDerivAt (fun t => t / (1 + √(1 + t ^ 2)))
      ((1 * (1 + √(1 + y ^ 2)) - y * (y / √(1 + y ^ 2))) / (1 + √(1 + y ^ 2)) ^ 2) y :=
    (hasDerivAt_id y).div hden (one_add_sqrt_pos y).ne'
  have hlog := hrho.log (rho_pos hy).ne'
  have hsum := ((hasDerivAt_id y).add hsq).add hlog
  have hval : 1 + y / √(1 + y ^ 2) +
      (1 * (1 + √(1 + y ^ 2)) - y * (y / √(1 + y ^ 2))) / (1 + √(1 + y ^ 2)) ^ 2 /
        (y / (1 + √(1 + y ^ 2))) = 1 + √(1 + y ^ 2) / y := by
    have hs : √(1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hsp : √(1 + y ^ 2) ≠ 0 := (sqrt_one_add_sq_pos y).ne'
    have hd : 1 + √(1 + y ^ 2) ≠ 0 := (one_add_sqrt_pos y).ne'
    field_simp [hy.ne', hsp, hd]
    linear_combination -√(1 + y ^ 2) * hs
  rw [hval] at hsum
  exact hsum

lemma Phi_strictMonoOn : StrictMonoOn Phi (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact continuousOn_iff_continuous_domRestrict.mpr <|
      continuous_iff_continuousAt.mpr fun ⟨y, hy⟩ =>
        (hasDerivAt_Phi hy).continuousAt.comp continuous_subtypeVal.continuousAt
  · intro y hy
    rw [interior_Ioi] at hy
    rw [(hasDerivAt_Phi hy).deriv]
    linarith [PhiDeriv_gt_two hy]

lemma Phi_continuousOn : ContinuousOn Phi (Ioi 0) := fun _ hy =>
  (hasDerivAt_Phi hy).continuousAt.continuousWithinAt

/-- Concavity tangent bound: `Φ(y) ≤ Φ(z) + Φ'(z) * (y - z)` for all `y, z > 0`. -/
lemma Phi_le_tangent {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    Phi y ≤ Phi z + PhiDeriv z * (y - z) := by
  rcases lt_trichotomy y z with hlt | rfl | hgt
  · obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope Phi PhiDeriv hlt
      (Phi_continuousOn.mono fun t ht => hy.trans_le ht.1)
      (fun t ht => hasDerivAt_Phi (hy.trans ht.1))
    have hanti : PhiDeriv z < PhiDeriv c := PhiDeriv_strictAntiOn (hy.trans hc.1) hz hc.2
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at heq
    nlinarith
  · simp
  · obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope Phi PhiDeriv hgt
      (Phi_continuousOn.mono fun t ht => hz.trans_le ht.1)
      (fun t ht => hasDerivAt_Phi (hz.trans ht.1))
    have hanti : PhiDeriv c < PhiDeriv z := PhiDeriv_strictAntiOn hz (hz.trans hc.1) hc.1
    rw [eq_div_iff (sub_pos.mpr hgt).ne'] at heq
    nlinarith

/-- Lower quadratic bound on `Φ` above `z > 0`:
`Φ(z) + Φ'(z) * (y - z) - (y - z)^2 / z^2 ≤ Φ(y)` for `z ≤ y`. -/
lemma Phi_ge_quad {z y : ℝ} (hz : 0 < z) (hzy : z ≤ y) :
    Phi z + PhiDeriv z * (y - z) - (y - z) ^ 2 / z ^ 2 ≤ Phi y := by
  rcases eq_or_lt_of_le hzy with rfl | hlt
  · simp
  · obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope Phi PhiDeriv hlt
      (Phi_continuousOn.mono fun t ht => hz.trans_le ht.1)
      (fun t ht => hasDerivAt_Phi (hz.trans ht.1))
    have hcz : z < c := hc.1
    have hcy : c < y := hc.2
    have hcp : 0 < c := hz.trans hcz
    -- Φ'(z) - Φ'(c) = √(1 + z⁻²) - √(1 + c⁻²) ≤ z⁻¹ - c⁻¹ = (c - z)/(z*c) ≤ (y - z)/z²
    have hdiff : PhiDeriv z - PhiDeriv c ≤ (y - z) / z ^ 2 := by
      rw [PhiDeriv_eq_one_add_sqrt_inv hz, PhiDeriv_eq_one_add_sqrt_inv hcp]
      have h1 : √(1 + z⁻¹ ^ 2) - √(1 + c⁻¹ ^ 2) ≤ z⁻¹ - c⁻¹ := by
        have hpos : 0 < √(1 + z⁻¹ ^ 2) + √(1 + c⁻¹ ^ 2) := by positivity
        have hsq1 : √(1 + z⁻¹ ^ 2) ^ 2 = 1 + z⁻¹ ^ 2 := Real.sq_sqrt (by positivity)
        have hsq2 : √(1 + c⁻¹ ^ 2) ^ 2 = 1 + c⁻¹ ^ 2 := Real.sq_sqrt (by positivity)
        have hprod : (√(1 + z⁻¹ ^ 2) - √(1 + c⁻¹ ^ 2)) * (√(1 + z⁻¹ ^ 2) + √(1 + c⁻¹ ^ 2)) =
            (z⁻¹ - c⁻¹) * (z⁻¹ + c⁻¹) := by nlinarith [hsq1, hsq2]
        have hle1 : z⁻¹ ≤ √(1 + z⁻¹ ^ 2) :=
          calc z⁻¹ = √(z⁻¹ ^ 2) := (Real.sqrt_sq (inv_nonneg.mpr hz.le)).symm
            _ ≤ √(1 + z⁻¹ ^ 2) := Real.sqrt_le_sqrt (by linarith)
        have hle2 : c⁻¹ ≤ √(1 + c⁻¹ ^ 2) :=
          calc c⁻¹ = √(c⁻¹ ^ 2) := (Real.sqrt_sq (inv_nonneg.mpr hcp.le)).symm
            _ ≤ √(1 + c⁻¹ ^ 2) := Real.sqrt_le_sqrt (by linarith)
        have hsub : 0 ≤ z⁻¹ - c⁻¹ := sub_nonneg.mpr (inv_anti₀ hz hcz.le)
        nlinarith
      have h2 : z⁻¹ - c⁻¹ ≤ (y - z) / z ^ 2 := by
        have hzc : z⁻¹ - c⁻¹ = (c - z) / (z * c) := by field_simp [hz.ne', hcp.ne']
        rw [hzc]
        calc (c - z) / (z * c) ≤ (c - z) / (z * z) :=
              div_le_div_of_nonneg_left (sub_nonneg.mpr hcz.le) (by positivity)
                (mul_le_mul_of_nonneg_left hcz.le hz.le)
          _ ≤ (y - z) / (z * z) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (y - z) / z ^ 2 := by ring
      linarith
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at heq
    have hmul : (PhiDeriv z - PhiDeriv c) * (y - z) ≤ (y - z) ^ 2 / z ^ 2 := by
      calc (PhiDeriv z - PhiDeriv c) * (y - z) ≤ (y - z) / z ^ 2 * (y - z) :=
            mul_le_mul_of_nonneg_right hdiff (sub_nonneg.mpr hlt.le)
        _ = (y - z) ^ 2 / z ^ 2 := by ring
    linarith

lemma Phi_neg_small : Phi (1 / 10) < 0 := by
  unfold Phi rho
  have hs : √(1 + (1 / 10 : ℝ) ^ 2) < 11 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrho : (1 / 10 : ℝ) / (1 + √(1 + (1 / 10 : ℝ) ^ 2)) < 1 / 20 := by
    have h1 : (1 : ℝ) < √(1 + (1 / 10 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    rw [div_lt_div_iff₀ (one_add_sqrt_pos _) (by norm_num)]
    linarith
  have hlog : log ((1 / 10 : ℝ) / (1 + √(1 + (1 / 10 : ℝ) ^ 2))) < -2 := by
    have h1 : log ((1 / 10 : ℝ) / (1 + √(1 + (1 / 10 : ℝ) ^ 2))) < log (1 / 20) :=
      Real.log_lt_log (rho_pos (by norm_num)) hrho
    have h2 : log (1 / 20 : ℝ) < -2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp 2 < 9 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 2)]
      nlinarith
    linarith
  linarith

lemma Phi_pos_one : 0 < Phi 1 := by
  unfold Phi rho
  norm_num only [one_pow, one_add_one_eq_two]
  have h1 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2 : √2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hrho : (2 / 5 : ℝ) < 1 / (1 + √2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hlog : -3 / 2 < log (1 / (1 + √2)) := by
    have hl1 : log (2 / 5 : ℝ) < log (1 / (1 + √2)) :=
      Real.log_lt_log (by norm_num) hrho
    have hl2 : (-3 / 2 : ℝ) < log (2 / 5 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : (25 / 4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      have h3' : (25 / 4 : ℝ) < Real.exp 3 := lt_trans h3 (Real.exp_lt_exp.mpr (by norm_num))
      have hsq : Real.exp (-3 / 2) ^ 2 < (2 / 5 : ℝ) ^ 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
        rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 3)]
        linarith
      nlinarith [Real.exp_pos (-3 / 2)]
    linarith
  linarith

/-- Existence and uniqueness of the critical slope `λ_* > 0` with `Φ(λ_*) = 0`. -/
theorem existsUnique_lambdaStar : ∃! y : ℝ, 0 < y ∧ Phi y = 0 := by
  have hcont : ContinuousOn Phi (Icc (1 / 10) 1) :=
    Phi_continuousOn.mono fun t ht => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 10) ht.1
  obtain ⟨y, hy, hzy⟩ := intermediate_value_Ioo (by norm_num : (1 / 10 : ℝ) ≤ 1) hcont
    ⟨Phi_neg_small, Phi_pos_one⟩
  refine ⟨y, ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 10) hy.1, hzy⟩, fun z hz => ?_⟩
  exact Phi_strictMonoOn.injOn hz.1 (lt_trans (by norm_num : (0 : ℝ) < 1 / 10) hy.1) (hz.2.trans hzy.symm)

/-- The unique critical slope `λ_* > 0` satisfying `Φ(λ_*) = 0`. -/
def lambdaStar : ℝ := Classical.choose existsUnique_lambdaStar

lemma lambdaStar_pos : 0 < lambdaStar := (Classical.choose_spec existsUnique_lambdaStar).1.1

lemma Phi_lambdaStar : Phi lambdaStar = 0 := (Classical.choose_spec existsUnique_lambdaStar).1.2

lemma lambdaStar_unique {y : ℝ} (hy : 0 < y) (h : Phi y = 0) : y = lambdaStar :=
  (Classical.choose_spec existsUnique_lambdaStar).2 y ⟨hy, h⟩

lemma lambdaStar_gt_tenth : (1 / 10 : ℝ) < lambdaStar := by
  by_contra h
  push Not at h
  have h1 : Phi lambdaStar ≤ Phi (1 / 10) :=
    Phi_strictMonoOn.monotoneOn lambdaStar_pos (by norm_num) h
  linarith [Phi_lambdaStar, Phi_neg_small]

lemma lambdaStar_lt_one : lambdaStar < 1 := by
  by_contra h
  push Not at h
  have h1 : Phi 1 ≤ Phi lambdaStar :=
    Phi_strictMonoOn.monotoneOn (by norm_num) lambdaStar_pos h
  linarith [Phi_lambdaStar, Phi_pos_one]

/-- The critical exponential rate `c_* = Φ'(λ_*) > 2`. -/
def cStar : ℝ := PhiDeriv lambdaStar

lemma cStar_gt_two : 2 < cStar := PhiDeriv_gt_two lambdaStar_pos

lemma cStar_pos : 0 < cStar := lt_trans (by norm_num) cStar_gt_two

lemma Phi_neg_of_lt_lambdaStar {y : ℝ} (hy : 0 < y) (hlt : y < lambdaStar) : Phi y < 0 := by
  rw [← Phi_lambdaStar]
  exact Phi_strictMonoOn hy lambdaStar_pos hlt

lemma Phi_nonpos_of_le_lambdaStar {y : ℝ} (hy : 0 < y) (hle : y ≤ lambdaStar) : Phi y ≤ 0 := by
  rw [← Phi_lambdaStar]
  exact Phi_strictMonoOn.monotoneOn hy lambdaStar_pos hle

lemma Phi_pos_of_gt_lambdaStar {y : ℝ} (hgt : lambdaStar < y) : 0 < Phi y := by
  rw [← Phi_lambdaStar]
  exact Phi_strictMonoOn lambdaStar_pos (lambdaStar_pos.trans hgt) hgt

/-! ## Section 2: Turán inequality and two-sided Bessel ratio bounds -/

/-- The ratio `r_M(x) = I_{M+1}(x) / I_M(x)`. -/
def besselRatio (M : ℕ) (x : ℝ) : ℝ := besselI (↑(M + 1 : ℕ)) x / besselI M x

lemma besselRatio_pos (M : ℕ) {x : ℝ} (hx : 0 < x) : 0 < besselRatio M x :=
  div_pos (order_positive (M + 1) hx) (order_positive M hx)

/-- Summability of the power-series terms for `I_n(x)`. -/
lemma besselI_series_summable (n : ℕ) (x : ℝ) :
    Summable fun j : ℕ =>
      (x / 2) ^ (n + j) / ((n + j).factorial : ℝ) * ((x / 2) ^ j / (j.factorial : ℝ)) := by
  have h1 : Summable fun j : ℕ => ‖(x / 2) ^ j / (j.factorial : ℝ)‖ := by
    simpa [norm_div, norm_pow] using Real.summable_pow_div_factorial ‖x / 2‖
  refine Summable.of_norm_bounded_eventually (g := fun j => ‖(x / 2) ^ j / (j.factorial : ℝ)‖ *
      (|x / 2| ^ n * Real.exp |x / 2|)) (h1.mul_right _) ?_
  filter_upwards with j
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast, pow_add]
  have hfac : ((j.factorial : ℝ)) ≤ ((n + j).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left j n))
  have hle : |x / 2| ^ n * |x / 2| ^ j / ((n + j).factorial : ℝ) ≤
      |x / 2| ^ n * (|x / 2| ^ j / (j.factorial : ℝ)) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac) (by positivity)
  have hexp : |x / 2| ^ j / (j.factorial : ℝ) ≤ Real.exp |x / 2| :=
    Real.pow_div_factorial_le_exp |x / 2| (abs_nonneg _) j
  exact hle.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Chu-Vandermonde binomial identity for the Turán Cauchy product:
`∑ j ∈ range (m + 1), C(m, j) * C(2n + m, n + j) = C(2n + 2m, n + m)`. -/
lemma chu_vandermonde_diag (n m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), m.choose j * (2 * n + m).choose (n + j) =
      (2 * n + 2 * m).choose (n + m) := by
  have h := Nat.add_choose_eq m (2 * n + m) (n + m)
  rw [show m + (2 * n + m) = 2 * n + 2 * m by omega] at h
  rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  -- Reindex `k` by `j = m - k` when `k ≤ m`; terms with `k > m` have `m.choose k = 0`.
  have hsplit : ∑ k ∈ Finset.range (n + m + 1), m.choose k * (2 * n + m).choose (n + m - k) =
      ∑ k ∈ Finset.range (m + 1), m.choose k * (2 * n + m).choose (n + m - k) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkm => ?_
    simp only [Finset.mem_range] at hk hkm
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [hsplit, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have h1 : m + 1 - 1 - j = m - j := by omega
  have h2 : n + m - (m - j) = n + j := by omega
  rw [h1, h2, Nat.choose_symm (by omega)]

/-- Shifted Chu-Vandermonde identity for `I_{n-1} * I_{n+1}`:
`∑ j ∈ range (m + 1), C(m, j) * C(2n + m, n - 1 + j) = C(2n + 2m, n + m - 1)` for `1 ≤ n`. -/
lemma chu_vandermonde_off (n m : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (m + 1), m.choose j * (2 * n + m).choose (n - 1 + j) =
      (2 * n + 2 * m).choose (n + m - 1) := by
  have h := Nat.add_choose_eq m (2 * n + m) (n + m - 1)
  rw [show m + (2 * n + m) = 2 * n + 2 * m by omega] at h
  rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  have hsplit : ∑ k ∈ Finset.range (n + m - 1 + 1), m.choose k * (2 * n + m).choose (n + m - 1 - k) =
      ∑ k ∈ Finset.range (m + 1), m.choose k * (2 * n + m).choose (n + m - 1 - k) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hkm => ?_
    simp only [Finset.mem_range] at hk hkm
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [hsplit, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have h1 : m + 1 - 1 - j = m - j := by omega
  have h2 : n + m - 1 - (m - j) = n - 1 + j := by omega
  rw [h1, h2, Nat.choose_symm (by omega)]

/-- Turán-type inequality: `I_{n-1}(x) * I_{n+1}(x) < I_n(x)^2` for all `n ≥ 1` and `x > 0`. -/
theorem besselI_turan (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    besselI (↑(n - 1 : ℕ)) x * besselI (↑(n + 1 : ℕ)) x < besselI n x ^ 2 := by
  rw [sq, besselI_natCast_eq_tsum x n, besselI_natCast_eq_tsum x (n - 1),
    besselI_natCast_eq_tsum x (n + 1)]
  have hnorm (k : ℕ) : Summable fun j : ℕ =>
      ‖(x / 2) ^ (k + j) / ((k + j).factorial : ℝ) * ((x / 2) ^ j / (j.factorial : ℝ))‖ := by
    have h := besselI_series_summable k x
    refine h.congr fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm n) (hnorm n),
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hnorm (n - 1)) (hnorm (n + 1))]
  -- Show each antidiagonal sum for `I_n^2` is strictly larger than for `I_{n-1} * I_{n+1}`
  have hterm : ∀ m : ℕ,
      (∑ kl ∈ Finset.antidiagonal m,
        ((x / 2) ^ (n - 1 + kl.1) / ((n - 1 + kl.1).factorial : ℝ) *
          ((x / 2) ^ kl.1 / (kl.1.factorial : ℝ))) *
        ((x / 2) ^ (n + 1 + kl.2) / ((n + 1 + kl.2).factorial : ℝ) *
          ((x / 2) ^ kl.2 / (kl.2.factorial : ℝ)))) <
      (∑ kl ∈ Finset.antidiagonal m,
        ((x / 2) ^ (n + kl.1) / ((n + kl.1).factorial : ℝ) *
          ((x / 2) ^ kl.1 / (kl.1.factorial : ℝ))) *
        ((x / 2) ^ (n + kl.2) / ((n + kl.2).factorial : ℝ) *
          ((x / 2) ^ kl.2 / (kl.2.factorial : ℝ)))) := by
    intro m
    -- Factor out `(x/2)^(2n+2m) / (m! * (2n+m)!)` from both sides
    have hcoef_diag :
        (∑ kl ∈ Finset.antidiagonal m,
          ((x / 2) ^ (n + kl.1) / ((n + kl.1).factorial : ℝ) *
            ((x / 2) ^ kl.1 / (kl.1.factorial : ℝ))) *
          ((x / 2) ^ (n + kl.2) / ((n + kl.2).factorial : ℝ) *
            ((x / 2) ^ kl.2 / (kl.2.factorial : ℝ)))) =
        (x / 2) ^ (2 * n + 2 * m) / ((m.factorial : ℝ) * ((2 * n + m).factorial : ℝ)) *
          ((2 * n + 2 * m).choose (n + m) : ℝ) := by
      rw [← chu_vandermonde_diag n m, Nat.cast_sum, Finset.mul_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hjle : j ≤ m := by omega
      have hch1 : (m.choose j : ℝ) = (m.factorial : ℝ) / ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) := by
        rw [Nat.cast_choose ℝ hjle]
      have hch2 : ((2 * n + m).choose (n + j) : ℝ) =
          ((2 * n + m).factorial : ℝ) / (((n + j).factorial : ℝ) * ((n + (m - j)).factorial : ℝ)) := by
        rw [Nat.cast_choose ℝ (by omega), show 2 * n + m - (n + j) = n + (m - j) by omega]
      rw [Nat.cast_mul, hch1, hch2]
      have hpow : (x / 2) ^ (n + j) * (x / 2) ^ j * ((x / 2) ^ (n + (m - j)) * (x / 2) ^ (m - j)) =
          (x / 2) ^ (2 * n + 2 * m) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      have hf1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((2 * n + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf4 : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf5 : ((n + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf6 : ((n + (m - j)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hf1, hf2, hf3, hf4, hf5, hf6]
      linarith [hpow]
    have hcoef_off :
        (∑ kl ∈ Finset.antidiagonal m,
          ((x / 2) ^ (n - 1 + kl.1) / ((n - 1 + kl.1).factorial : ℝ) *
            ((x / 2) ^ kl.1 / (kl.1.factorial : ℝ))) *
          ((x / 2) ^ (n + 1 + kl.2) / ((n + 1 + kl.2).factorial : ℝ) *
            ((x / 2) ^ kl.2 / (kl.2.factorial : ℝ)))) =
        (x / 2) ^ (2 * n + 2 * m) / ((m.factorial : ℝ) * ((2 * n + m).factorial : ℝ)) *
          ((2 * n + 2 * m).choose (n + m - 1) : ℝ) := by
      rw [← chu_vandermonde_off n m hn, Nat.cast_sum, Finset.mul_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      have hjle : j ≤ m := by omega
      have hch1 : (m.choose j : ℝ) = (m.factorial : ℝ) / ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) := by
        rw [Nat.cast_choose ℝ hjle]
      have hch2 : ((2 * n + m).choose (n - 1 + j) : ℝ) =
          ((2 * n + m).factorial : ℝ) / (((n - 1 + j).factorial : ℝ) * ((n + 1 + (m - j)).factorial : ℝ)) := by
        rw [Nat.cast_choose ℝ (by omega), show 2 * n + m - (n - 1 + j) = n + 1 + (m - j) by omega]
      rw [Nat.cast_mul, hch1, hch2]
      have hpow : (x / 2) ^ (n - 1 + j) * (x / 2) ^ j * ((x / 2) ^ (n + 1 + (m - j)) * (x / 2) ^ (m - j)) =
          (x / 2) ^ (2 * n + 2 * m) := by
        rw [← pow_add, ← pow_add, ← pow_add]
        congr 1; omega
      have hf1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((2 * n + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf3 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf4 : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf5 : ((n - 1 + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf6 : ((n + 1 + (m - j)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hf1, hf2, hf3, hf4, hf5, hf6]
      linarith [hpow]
    rw [hcoef_diag, hcoef_off]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    exact_mod_cast (show (2 * n + 2 * m).choose (n + m - 1) < (2 * n + 2 * m).choose (n + m) by
      have hmul := Nat.choose_succ_right_eq (2 * n + 2 * m) (n + m - 1)
      rw [show n + m - 1 + 1 = n + m by omega,
        show 2 * n + 2 * m - (n + m - 1) = n + m + 1 by omega] at hmul
      have hpos : 0 < (2 * n + 2 * m).choose (n + m) := Nat.choose_pos (by omega)
      nlinarith)
  have hs_off : Summable fun m : ℕ =>
      ∑ kl ∈ Finset.antidiagonal m,
        ((x / 2) ^ (n - 1 + kl.1) / ((n - 1 + kl.1).factorial : ℝ) *
          ((x / 2) ^ kl.1 / (kl.1.factorial : ℝ))) *
        ((x / 2) ^ (n + 1 + kl.2) / ((n + 1 + kl.2).factorial : ℝ) *
          ((x / 2) ^ kl.2 / (kl.2.factorial : ℝ))) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm (hnorm (n - 1)) (hnorm (n + 1))).of_norm
  have hs_diag : Summable fun m : ℕ =>
      ∑ kl ∈ Finset.antidiagonal m,
        ((x / 2) ^ (n + kl.1) / ((n + kl.1).factorial : ℝ) *
          ((x / 2) ^ kl.1 / (kl.1.factorial : ℝ))) *
        ((x / 2) ^ (n + kl.2) / ((n + kl.2).factorial : ℝ) *
          ((x / 2) ^ kl.2 / (kl.2.factorial : ℝ))) :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm (hnorm n) (hnorm n)).of_norm
  exact Summable.tsum_lt_tsum (i := 0) (fun m => (hterm m).le) (hterm 0) hs_off hs_diag

lemma besselRatio_strictAnti (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    besselRatio n x < besselRatio (n - 1) x := by
  unfold besselRatio
  have h1 : (↑(n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  rw [h1, div_lt_div_iff₀ (order_positive n hx) (order_positive (n - 1) hx)]
  have ht := besselI_turan n hn hx
  linarith [sq (besselI n x)]

/-- Recurrence in ratio form: `r_{n-1}(x) = 1 / (2n/x + r_n(x))`. -/
lemma besselRatio_recurrence (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    besselRatio (n - 1) x * (2 * (n : ℝ) / x + besselRatio n x) = 1 := by
  unfold besselRatio
  have h1 : (↑(n - 1 + 1 : ℕ) : ℤ) = (n : ℤ) := by omega
  rw [h1]
  have hrec := recurrence (n - 1) x
  have h2 : (↑(n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one]; ring
  have h3 : (↑(n - 1 + 2 : ℕ) : ℤ) = (↑(n + 1 : ℕ) : ℤ) := by omega
  rw [h2, h1, h3] at hrec
  have hp0 : besselI (↑(n - 1 : ℕ)) x ≠ 0 := (order_positive (n - 1) hx).ne'
  have hp1 : besselI n x ≠ 0 := (order_positive n hx).ne'
  field_simp [hx.ne', hp0, hp1]
  linarith

/-- Upper ratio bound: `r_M(x) < ρ(x / M)` for all `M ≥ 1` and `x > 0`. -/
theorem besselRatio_lt_rho {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    besselRatio M x < rho (x / M) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hrec := besselRatio_recurrence M hM hx
  have hlt := besselRatio_strictAnti M hM hx
  have hpos : 0 < 2 * (M : ℝ) / x + besselRatio M x := by
    have := besselRatio_pos M hx; positivity
  have hquad : besselRatio M x ^ 2 + 2 * (M : ℝ) / x * besselRatio M x < 1 := by
    have hmul : besselRatio M x * (2 * (M : ℝ) / x + besselRatio M x) <
        besselRatio (M - 1) x * (2 * (M : ℝ) / x + besselRatio M x) :=
      mul_lt_mul_of_pos_right hlt hpos
    rw [hrec] at hmul
    linarith
  have hrho := rho_sq_eq (div_pos hx hMpos)
  have h2 : 2 / (x / (M : ℝ)) = 2 * (M : ℝ) / x := by field_simp [hx.ne', hMpos.ne']
  rw [h2] at hrho
  have hrp : 0 < besselRatio M x := besselRatio_pos M hx
  have hrhop : 0 < rho (x / M) := rho_pos (div_pos hx hMpos)
  nlinarith

/-- Lower ratio bound: `ρ(x / (M + 1)) < r_M(x)` for all `M ≥ 0` and `x > 0`. -/
theorem rho_lt_besselRatio (M : ℕ) {x : ℝ} (hx : 0 < x) :
    rho (x / (M + 1)) < besselRatio M x := by
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hrec := besselRatio_recurrence (M + 1) (Nat.succ_pos M) hx
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hrec
  have hlt := besselRatio_strictAnti (M + 1) (Nat.succ_pos M) hx
  simp only [Nat.add_sub_cancel] at hlt
  have hpos : 0 < besselRatio M x := besselRatio_pos M hx
  have hquad : 1 < besselRatio M x ^ 2 + 2 * ((M : ℝ) + 1) / x * besselRatio M x := by
    have hmul : besselRatio M x * (2 * ((M : ℝ) + 1) / x + besselRatio (M + 1) x) <
        besselRatio M x * (2 * ((M : ℝ) + 1) / x + besselRatio M x) :=
      mul_lt_mul_of_pos_left (by linarith) hpos
    rw [hrec] at hmul
    linarith
  have hrho := rho_sq_eq (div_pos hx hMpos)
  have h2 : 2 / (x / ((M : ℝ) + 1)) = 2 * ((M : ℝ) + 1) / x := by field_simp [hx.ne', hMpos.ne']
  rw [h2] at hrho
  have hrhop : 0 < rho (x / ((M : ℝ) + 1)) := rho_pos (div_pos hx hMpos)
  have hcoeff : 0 < 2 * ((M : ℝ) + 1) / x := by positivity
  nlinarith

/-! ## Section 3: Uniform two-sided bounds on `exp x * besselI M x` and `h M x` -/

/-- The normalized Bessel function `f_M(t) = ∑_j M! / (j! (M+j)!) (t/2)^(2j)`,
which equals `M! * I_M(t) / (t/2)^M` for `t > 0` and satisfies `f_M(0) = 1`. -/
def besselNorm (M : ℕ) (t : ℝ) : ℝ :=
  ∑' j : ℕ, (M.factorial : ℝ) / ((j.factorial : ℝ) * ((M + j).factorial : ℝ)) * (t / 2) ^ (2 * j)

lemma besselNorm_eq_mul_besselI (M : ℕ) {t : ℝ} (ht : 0 < t) :
    besselNorm M t = (M.factorial : ℝ) * besselI M t / (t / 2) ^ M := by
  rw [besselI_natCast_eq_tsum t M, besselNorm]
  have hfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have htpow : (t / 2) ^ M ≠ 0 := pow_ne_zero M (by positivity)
  rw [← tsum_mul_left, ← tsum_div_const]
  refine tsum_congr fun j => ?_
  have h1 : (t / 2) ^ (M + j) * (t / 2) ^ j = (t / 2) ^ M * (t / 2) ^ (2 * j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hf1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hf2 : ((M + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M + j))
  field_simp [hfac, htpow, hf1, hf2]
  linarith [h1]

lemma besselNorm_summable (M : ℕ) (t : ℝ) :
    Summable fun j : ℕ =>
      (M.factorial : ℝ) / ((j.factorial : ℝ) * ((M + j).factorial : ℝ)) * (t / 2) ^ (2 * j) := by
  have hexp : Summable fun j : ℕ => ((t / 2) ^ 2) ^ j / (j.factorial : ℝ) :=
    Real.summable_pow_div_factorial ((t / 2) ^ 2)
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hexp
  · have : 0 ≤ (t / 2) ^ (2 * j) := by rw [pow_mul]; positivity
    positivity
  have hfac : (M.factorial : ℝ) ≤ ((M + j).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right M j))
  have hdiv : (M.factorial : ℝ) / ((j.factorial : ℝ) * ((M + j).factorial : ℝ)) ≤
      1 / (j.factorial : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hj : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
    nlinarith
  rw [pow_mul]
  calc (M.factorial : ℝ) / ((j.factorial : ℝ) * ((M + j).factorial : ℝ)) * ((t / 2) ^ 2) ^ j
      ≤ (1 / (j.factorial : ℝ)) * ((t / 2) ^ 2) ^ j :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = ((t / 2) ^ 2) ^ j / (j.factorial : ℝ) := by ring

lemma one_le_besselNorm (M : ℕ) (t : ℝ) : 1 ≤ besselNorm M t := by
  have hs := besselNorm_summable M t
  have h0 : (M.factorial : ℝ) / ((((0 : ℕ).factorial : ℝ)) * ((M + 0).factorial : ℝ)) * (t / 2) ^ (2 * 0) = 1 := by
    have hfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
    simp [hfac]
  rw [← h0]
  exact Summable.le_tsum hs 0 (fun j _ => by
    have : 0 ≤ (t / 2) ^ (2 * j) := by rw [pow_mul]; positivity
    positivity)

lemma besselNorm_le_exp (M : ℕ) (t : ℝ) : besselNorm M t ≤ Real.exp ((t / 2) ^ 2) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)]
  refine Summable.tsum_le_tsum (fun j => ?_) (besselNorm_summable M t)
    (Real.summable_pow_div_factorial ((t / 2) ^ 2))
  have hfac : (M.factorial : ℝ) ≤ ((M + j).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right M j))
  have hdiv : (M.factorial : ℝ) / ((j.factorial : ℝ) * ((M + j).factorial : ℝ)) ≤
      1 / (j.factorial : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hj : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos j)
    nlinarith
  rw [pow_mul]
  calc (M.factorial : ℝ) / ((j.factorial : ℝ) * ((M + j).factorial : ℝ)) * ((t / 2) ^ 2) ^ j
      ≤ (1 / (j.factorial : ℝ)) * ((t / 2) ^ 2) ^ j :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = ((t / 2) ^ 2) ^ j / (j.factorial : ℝ) := by ring

lemma besselNorm_zero (M : ℕ) : besselNorm M 0 = 1 :=
  le_antisymm (by simpa using besselNorm_le_exp M 0) (one_le_besselNorm M 0)

lemma besselNorm_pos (M : ℕ) (t : ℝ) : 0 < besselNorm M t :=
  lt_of_lt_of_le one_pos (one_le_besselNorm M t)

lemma tendsto_besselNorm_zero (M : ℕ) : Tendsto (besselNorm M) (𝓝 0) (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (one_le_besselNorm M) (besselNorm_le_exp M)
  have h : Continuous fun t : ℝ => Real.exp ((t / 2) ^ 2) := by fun_prop
  simpa using h.tendsto 0

/-- Derivative of `I_M(t)` in the form `I_M'(t) = (M / t) * I_M(t) + I_{M+1}(t)` for `M ≥ 1, t > 0`. -/
lemma hasDerivAt_besselI_nat {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => besselI M x) ((M : ℝ) / t * besselI M t + besselI (↑(M + 1 : ℕ)) t) t := by
  have hd := besselI_deriv M t
  have hrec := recurrence (M - 1) t
  have h1 : (↑(M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
    rw [Nat.cast_sub hM, Nat.cast_one]; ring
  have h2 : (↑(M - 1 + 1 : ℕ) : ℤ) = (M : ℤ) := by omega
  have h3 : (↑(M - 1 + 2 : ℕ) : ℤ) = (↑(M + 1 : ℕ) : ℤ) := by omega
  have h4 : (M : ℤ) - 1 = (↑(M - 1 : ℕ) : ℤ) := by omega
  have h5 : (M : ℤ) + 1 = (↑(M + 1 : ℕ) : ℤ) := by omega
  rw [h1, h2, h3] at hrec
  rw [h4, h5] at hd
  convert hd using 1
  field_simp [ht.ne']
  linarith

/-- Derivative of `I_{M+1}(t)` in the form `I_{M+1}'(t) = I_M(t) - ((M + 1) / t) * I_{M+1}(t)`. -/
lemma hasDerivAt_besselI_succ (M : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => besselI (↑(M + 1 : ℕ)) x)
      (besselI M t - ((M : ℝ) + 1) / t * besselI (↑(M + 1 : ℕ)) t) t := by
  have hd := besselI_deriv (↑(M + 1 : ℕ)) t
  have hrec := recurrence M t
  have h1 : (↑(M + 1 : ℕ) : ℤ) - 1 = (M : ℤ) := by omega
  have h2 : (↑(M + 1 : ℕ) : ℤ) + 1 = (↑(M + 2 : ℕ) : ℤ) := by omega
  rw [h1, h2] at hd
  convert hd using 1
  field_simp [ht.ne']
  linarith

lemma hasDerivAt_log_besselNorm {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => log (besselNorm M x)) (besselRatio M t) t := by
  have heq : (fun x => log (besselNorm M x)) =ᶠ[𝓝 t]
      (fun x => log ((M.factorial : ℝ) * besselI M x / (x / 2) ^ M)) := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    rw [besselNorm_eq_mul_besselI M hx]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hI := hasDerivAt_besselI_nat hM ht
  have hnum : HasDerivAt (fun x => (M.factorial : ℝ) * besselI M x)
      ((M.factorial : ℝ) * ((M : ℝ) / t * besselI M t + besselI (↑(M + 1 : ℕ)) t)) t :=
    hI.const_mul _
  have hden : HasDerivAt (fun x => (x / 2) ^ M)
      ((M : ℝ) * (t / 2) ^ (M - 1) * (1 / 2)) t := by
    have h1 := ((hasDerivAt_id t).div_const 2).fun_pow M
    simpa [one_div] using h1
  have hquot := hnum.fun_div hden (pow_ne_zero M (by positivity))
  have hlog := hquot.log (by
    have hfac : (0 : ℝ) < M.factorial := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have hIp : 0 < besselI M t := order_positive M ht
    have htp : 0 < (t / 2) ^ M := pow_pos (by positivity) M
    positivity)
  convert hlog using 1
  unfold besselRatio
  have hfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hIp : besselI M t ≠ 0 := (order_positive M ht).ne'
  have ht2 : t / 2 ≠ 0 := by positivity
  have hpow : (t / 2) ^ M = (t / 2) ^ (M - 1) * (t / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hM]
  have hpow1 : (t / 2) ^ (M - 1) ≠ 0 := pow_ne_zero _ ht2
  rw [hpow]
  field_simp [hfac, hIp, ht.ne', ht2, hpow1]
  ring

/-- Antiderivative of `t ↦ ρ(t / a)`:
`Ψ_a(x) = √(a² + x²) - a - a * log ((a + √(a² + x²)) / (2 * a))`. -/
def Psi (a x : ℝ) : ℝ :=
  √(a ^ 2 + x ^ 2) - a - a * log ((a + √(a ^ 2 + x ^ 2)) / (2 * a))

lemma Psi_zero {a : ℝ} (ha : 0 < a) : Psi a 0 = 0 := by
  unfold Psi
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq ha.le, sub_self, zero_sub]
  have h1 : (a + a) / (2 * a) = 1 := by field_simp [ha.ne']; ring
  rw [h1, Real.log_one, mul_zero, neg_zero]

lemma hasDerivAt_Psi_x {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (Psi a) (rho (x / a)) x := by
  unfold Psi rho
  have hsq : HasDerivAt (fun t => √(a ^ 2 + t ^ 2)) (x / √(a ^ 2 + x ^ 2)) x := by
    have h1 : HasDerivAt (fun t => a ^ 2 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add (a ^ 2)
    convert h1.sqrt (by positivity : a ^ 2 + x ^ 2 ≠ 0) using 1
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < a ^ 2 + x ^ 2)).ne']
  have harg : HasDerivAt (fun t => (a + √(a ^ 2 + t ^ 2)) / (2 * a))
      ((x / √(a ^ 2 + x ^ 2)) / (2 * a)) x := by
    simpa using (hsq.const_add a).div_const (2 * a)
  have hlog := harg.log (by positivity : (a + √(a ^ 2 + x ^ 2)) / (2 * a) ≠ 0)
  have hfull := (hsq.sub_const a).sub (hlog.const_mul a)
  convert hfull using 1
  have hsp : √(a ^ 2 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsqeq : √(a ^ 2 + x ^ 2) ^ 2 = a ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hsqdiv : √(1 + (x / a) ^ 2) = √(a ^ 2 + x ^ 2) / a := by
    rw [show √(a ^ 2 + x ^ 2) / a = √(a ^ 2 + x ^ 2) / √(a ^ 2) by rw [Real.sqrt_sq ha.le],
      ← Real.sqrt_div (by positivity)]
    congr 1; field_simp [ha.ne']
  rw [hsqdiv]
  have hd1 : a + √(a ^ 2 + x ^ 2) ≠ 0 := by positivity
  have hd2 : 1 + √(a ^ 2 + x ^ 2) / a ≠ 0 := by positivity
  field_simp [ha.ne', hsp, hd1, hd2]
  nlinarith [hsqeq]

lemma Psi_continuousOn_x {a : ℝ} (ha : 0 < a) : ContinuousOn (Psi a) (Ici 0) := by
  unfold Psi
  refine Continuous.continuousOn ?_
  have h1 : Continuous fun x : ℝ => √(a ^ 2 + x ^ 2) := by fun_prop
  have h2 : Continuous fun x : ℝ => (a + √(a ^ 2 + x ^ 2)) / (2 * a) := by fun_prop
  have h3 : Continuous fun x : ℝ => log ((a + √(a ^ 2 + x ^ 2)) / (2 * a)) :=
    h2.log fun x => by positivity
  exact (h1.sub continuous_const).sub (continuous_const.mul h3)

/-- Core integrated ratio bound: `exp (Ψ_{M+1}(x)) < f_M(x) < exp (Ψ_M(x))` for `M ≥ 1, x > 0`. -/
lemma Psi_lt_log_besselNorm_lt_Psi {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    Psi ((M : ℝ) + 1) x < log (besselNorm M x) ∧ log (besselNorm M x) < Psi M x := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hlogCont : ContinuousOn (fun t => log (besselNorm M t)) (Ici 0) := by
    intro t ht
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | htpos
    · have h := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_besselNorm_zero M)
      rw [ContinuousWithinAt, besselNorm_zero]
      exact h.mono_left nhdsWithin_le_nhds
    · exact (hasDerivAt_log_besselNorm hM htpos).continuousAt.continuousWithinAt
  constructor
  · let g (t : ℝ) := log (besselNorm M t) - Psi ((M : ℝ) + 1) t
    have hg0 : g 0 = 0 := by simp [g, besselNorm_zero, Psi_zero hM1pos]
    have hgMono : StrictMonoOn g (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        (hlogCont.sub (Psi_continuousOn_x hM1pos)) fun t ht => ?_
      rw [interior_Ici, mem_Ioi] at ht
      have hd : HasDerivAt g (besselRatio M t - rho (t / ((M : ℝ) + 1))) t :=
        (hasDerivAt_log_besselNorm hM ht).sub (hasDerivAt_Psi_x hM1pos ht)
      rw [hd.deriv]
      linarith [rho_lt_besselRatio M ht]
    have hgt := hgMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
    rw [hg0] at hgt
    linarith
  · let g (t : ℝ) := Psi M t - log (besselNorm M t)
    have hg0 : g 0 = 0 := by simp [g, besselNorm_zero, Psi_zero hMpos]
    have hgMono : StrictMonoOn g (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0)
        ((Psi_continuousOn_x hMpos).sub hlogCont) fun t ht => ?_
      rw [interior_Ici, mem_Ioi] at ht
      have hd : HasDerivAt g (rho (t / M) - besselRatio M t) t :=
        (hasDerivAt_Psi_x hMpos ht).sub (hasDerivAt_log_besselNorm hM ht)
      rw [hd.deriv]
      linarith [besselRatio_lt_rho hM ht]
    have hgt := hgMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
    rw [hg0] at hgt
    linarith

/-- Derivative of `a ↦ Ψ_a(x)` is `-log ((a + √(a² + x²)) / (2 * a))`. -/
lemma hasDerivAt_Psi_a {a x : ℝ} (ha : 0 < a) :
    HasDerivAt (fun s => Psi s x) (-log ((a + √(a ^ 2 + x ^ 2)) / (2 * a))) a := by
  unfold Psi
  have hsq : HasDerivAt (fun s => √(s ^ 2 + x ^ 2)) (a / √(a ^ 2 + x ^ 2)) a := by
    have h1 : HasDerivAt (fun s => s ^ 2 + x ^ 2) (2 * a) a := by
      simpa using (hasDerivAt_pow 2 a).add_const (x ^ 2)
    convert h1.sqrt (by positivity : a ^ 2 + x ^ 2 ≠ 0) using 1
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < a ^ 2 + x ^ 2)).ne']
  have hnum : HasDerivAt (fun s => s + √(s ^ 2 + x ^ 2)) (1 + a / √(a ^ 2 + x ^ 2)) a :=
    (hasDerivAt_id' a).fun_add hsq
  have hden : HasDerivAt (fun s => 2 * s) 2 a := by
    simpa using (hasDerivAt_id' a).const_mul 2
  have hquot := hnum.fun_div hden (by positivity : 2 * a ≠ 0)
  have hlog := hquot.log (by positivity : (a + √(a ^ 2 + x ^ 2)) / (2 * a) ≠ 0)
  have hprod := (hasDerivAt_id' a).fun_mul hlog
  have hfull := (hsq.fun_sub (hasDerivAt_id' a)).fun_sub hprod
  have hval : a / √(a ^ 2 + x ^ 2) - 1 -
      (1 * log ((a + √(a ^ 2 + x ^ 2)) / (2 * a)) +
        a * (((1 + a / √(a ^ 2 + x ^ 2)) * (2 * a) - (a + √(a ^ 2 + x ^ 2)) * 2) / (2 * a) ^ 2 /
          ((a + √(a ^ 2 + x ^ 2)) / (2 * a)))) = -log ((a + √(a ^ 2 + x ^ 2)) / (2 * a)) := by
    have hsp : √(a ^ 2 + x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd : a + √(a ^ 2 + x ^ 2) ≠ 0 := by positivity
    field_simp [ha.ne', hsp, hd]
    ring
  rw [hval] at hfull
  exact hfull

/-- Difference bound `Ψ_M(x) - Ψ_{M+1}(x) ≤ log ((1 + √(1 + (x / M)²)) / 2)`. -/
lemma Psi_sub_Psi_succ_le {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    Psi M x - Psi ((M : ℝ) + 1) x ≤ log ((1 + √(1 + (x / M) ^ 2)) / 2) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hcont : ContinuousOn (fun s => Psi s x) (Icc (M : ℝ) ((M : ℝ) + 1)) := fun s hs =>
    (hasDerivAt_Psi_a (lt_of_lt_of_le hMpos hs.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun s => Psi s x)
    (fun s => -log ((s + √(s ^ 2 + x ^ 2)) / (2 * s))) (by linarith : (M : ℝ) < (M : ℝ) + 1)
    hcont (fun s hs => hasDerivAt_Psi_a (hMpos.trans hs.1))
  have hcp : 0 < c := hMpos.trans hc.1
  rw [show (M : ℝ) + 1 - M = 1 by ring, div_one] at heq
  have hle : (c + √(c ^ 2 + x ^ 2)) / (2 * c) ≤ (1 + √(1 + (x / M) ^ 2)) / 2 := by
    have hc1 : (c + √(c ^ 2 + x ^ 2)) / (2 * c) = (1 + √(1 + (x / c) ^ 2)) / 2 := by
      have hsq : √(1 + (x / c) ^ 2) = √(c ^ 2 + x ^ 2) / c := by
        rw [show √(c ^ 2 + x ^ 2) / c = √(c ^ 2 + x ^ 2) / √(c ^ 2) by rw [Real.sqrt_sq hcp.le],
          ← Real.sqrt_div (by positivity)]
        congr 1; field_simp [hcp.ne']
      rw [hsq]; field_simp [hcp.ne']
    rw [hc1]
    have hdiv : x / c ≤ x / M := div_le_div_of_nonneg_left hx.le hMpos hc.1.le
    have hsq : (x / c) ^ 2 ≤ (x / M) ^ 2 := sq_le_sq' (by linarith [div_pos hx hcp]) hdiv
    linarith [Real.sqrt_le_sqrt (show 1 + (x / c) ^ 2 ≤ 1 + (x / M) ^ 2 by linarith)]
  have hlog : log ((c + √(c ^ 2 + x ^ 2)) / (2 * c)) ≤ log ((1 + √(1 + (x / M) ^ 2)) / 2) :=
    Real.log_le_log (by positivity) hle
  linarith

/-- Key algebraic identity connecting `exp x * (x/2)^M / (M/e)^M * exp (Ψ_M(x))` to `exp (M * Φ(x/M))`. -/
lemma exp_Psi_identity {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    Real.exp x * (x / 2) ^ M / ((M : ℝ) / Real.exp 1) ^ M * Real.exp (Psi M x) =
      Real.exp ((M : ℝ) * Phi (x / M)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set y : ℝ := x / M with hy_def
  have hy : 0 < y := div_pos hx hMpos
  have hx_eq : x = (M : ℝ) * y := by rw [hy_def]; field_simp [hMpos.ne']
  have hsq : √((M : ℝ) ^ 2 + x ^ 2) = (M : ℝ) * √(1 + y ^ 2) := by
    rw [hx_eq, mul_pow, ← mul_one_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hMpos.le]
  have harg : ((M : ℝ) + √((M : ℝ) ^ 2 + x ^ 2)) / (2 * (M : ℝ)) =
      (1 + √(1 + y ^ 2)) / 2 := by
    rw [hsq]; field_simp [hMpos.ne']
  have hPsi : Psi M x = (M : ℝ) * (√(1 + y ^ 2) - 1 - log ((1 + √(1 + y ^ 2)) / 2)) := by
    unfold Psi
    rw [harg, hsq]; ring
  have hpow : (x / 2) ^ M / ((M : ℝ) / Real.exp 1) ^ M =
      Real.exp ((M : ℝ) * (1 + log (y / 2))) := by
    rw [← div_pow, hx_eq]
    have hsimp : (M : ℝ) * y / 2 / ((M : ℝ) / Real.exp 1) = Real.exp 1 * (y / 2) := by
      field_simp [hMpos.ne', (Real.exp_pos 1).ne']
    rw [hsimp]
    have hpos : 0 < Real.exp 1 * (y / 2) := by positivity
    rw [← Real.exp_log (pow_pos hpos M), Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity),
      Real.log_exp]
  rw [mul_div_assoc, hpow, hPsi, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold Phi rho
  rw [hx_eq, Real.log_div hy.ne' (one_add_sqrt_pos y).ne',
      Real.log_div hy.ne' two_ne_zero,
      Real.log_div (one_add_sqrt_pos y).ne' two_ne_zero]
  ring

/-- Upper Stirling bound for all `M ≥ 1`: `M! ≤ exp 1 * √M * (M / exp 1)^M`. -/
lemma factorial_le_stirling_upper {M : ℕ} (hM : 1 ≤ M) :
    (M.factorial : ℝ) ≤ Real.exp 1 * √(M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have hanti : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hanti
  have hden : 0 < √(2 * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    positivity
  rw [div_le_iff₀ hden] at hanti
  have hsqrt : √(2 * ((k + 1 : ℕ) : ℝ)) = √2 * √((k + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  rw [hsqrt] at hanti
  calc (((k + 1).factorial : ℝ))
      ≤ Real.exp 1 / √2 * (√2 * √((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) := hanti
    _ = Real.exp 1 * √((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
        have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        field_simp [h2]

/-- Uniform upper bound on `e^x I_M(x)` for all `M ≥ 1` and `x > 0`. -/
theorem exp_mul_besselI_lt {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    Real.exp x * besselI M x < (1 / √(2 * π * M)) * Real.exp ((M : ℝ) * Phi (x / M)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hI : besselI M x = (x / 2) ^ M / (M.factorial : ℝ) * besselNorm M x := by
    rw [besselNorm_eq_mul_besselI M hx]
    field_simp [hfac, (pow_ne_zero M (by positivity : x / 2 ≠ 0))]
  have hf_lt : besselNorm M x < Real.exp (Psi M x) := by
    have hlog := (Psi_lt_log_besselNorm_lt_Psi hM hx).2
    simpa [Real.exp_log (besselNorm_pos M x)] using Real.exp_lt_exp.mpr hlog
  have hst := Stirling.le_factorial_stirling M
  rw [hI]
  calc Real.exp x * ((x / 2) ^ M / (M.factorial : ℝ) * besselNorm M x)
      < Real.exp x * ((x / 2) ^ M / (M.factorial : ℝ) * Real.exp (Psi M x)) := by
        exact mul_lt_mul_of_pos_left
          (mul_lt_mul_of_pos_left hf_lt (by positivity)) (Real.exp_pos x)
    _ ≤ Real.exp x * ((x / 2) ^ M / (√(2 * π * M) * ((M : ℝ) / Real.exp 1) ^ M) * Real.exp (Psi M x)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (Real.exp_pos _).le
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hst
    _ = (1 / √(2 * π * M)) * (Real.exp x * (x / 2) ^ M / ((M : ℝ) / Real.exp 1) ^ M * Real.exp (Psi M x)) := by
        ring
    _ = (1 / √(2 * π * M)) * Real.exp ((M : ℝ) * Phi (x / M)) := by
        rw [exp_Psi_identity hM hx]

/-- Uniform lower bound on `e^x I_M(x)` for all `M ≥ 1` and `x > 0`. -/
theorem lt_exp_mul_besselI {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    (2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + (x / M) ^ 2)))) * Real.exp ((M : ℝ) * Phi (x / M)) <
      Real.exp x * besselI M x := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  have hI : besselI M x = (x / 2) ^ M / (M.factorial : ℝ) * besselNorm M x := by
    rw [besselNorm_eq_mul_besselI M hx]
    field_simp [hfac, (pow_ne_zero M (by positivity : x / 2 ≠ 0))]
  have hf_gt : Real.exp (Psi ((M : ℝ) + 1) x) < besselNorm M x := by
    have hlog := (Psi_lt_log_besselNorm_lt_Psi hM hx).1
    simpa [Real.exp_log (besselNorm_pos M x)] using Real.exp_lt_exp.mpr hlog
  have hdiff : Real.exp (Psi M x) * (2 / (1 + √(1 + (x / M) ^ 2))) ≤ Real.exp (Psi ((M : ℝ) + 1) x) := by
    have h1 := Psi_sub_Psi_succ_le hM hx
    have h2 : Psi M x - log ((1 + √(1 + (x / M) ^ 2)) / 2) ≤ Psi ((M : ℝ) + 1) x := by linarith
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_sub, Real.exp_log (by positivity : 0 < (1 + √(1 + (x / M) ^ 2)) / 2)] at h3
    convert h3 using 1
    field_simp [(one_add_sqrt_pos (x / M)).ne']
  have hst := factorial_le_stirling_upper hM
  rw [hI]
  calc (2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + (x / M) ^ 2)))) * Real.exp ((M : ℝ) * Phi (x / M))
      = (2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + (x / M) ^ 2)))) *
          (Real.exp x * (x / 2) ^ M / ((M : ℝ) / Real.exp 1) ^ M * Real.exp (Psi M x)) := by
        rw [exp_Psi_identity hM hx]
    _ = Real.exp x * ((x / 2) ^ M / (Real.exp 1 * √(M : ℝ) * ((M : ℝ) / Real.exp 1) ^ M) *
          (Real.exp (Psi M x) * (2 / (1 + √(1 + (x / M) ^ 2))))) := by
        have h1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have h2 : √(M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
        have h3 : 1 + √(1 + (x / M) ^ 2) ≠ 0 := (one_add_sqrt_pos _).ne'
        have h4 : ((M : ℝ) / Real.exp 1) ^ M ≠ 0 := pow_ne_zero M (by positivity)
        field_simp [h1, h2, h3, h4]
    _ ≤ Real.exp x * ((x / 2) ^ M / (M.factorial : ℝ) * Real.exp (Psi ((M : ℝ) + 1) x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hst)
          hdiff (by positivity) (by positivity)
    _ < Real.exp x * ((x / 2) ^ M / (M.factorial : ℝ) * besselNorm M x) := by
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hf_gt (by positivity)) (Real.exp_pos _)

/-- The weighted edge function `h_M(x) = e^x (I_M(x) + I_{M+1}(x))`. -/
def h (M : ℕ) (x : ℝ) : ℝ := Real.exp x * edge M x

/-- The integrated edge function `H_M(x) = ∫ t in 0..x, h_M(t)`. -/
def H (M : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, h M t

lemma h_pos (M : ℕ) {x : ℝ} (hx : 0 < x) : 0 < h M x :=
  mul_pos (Real.exp_pos x) (edge_pos M hx)

lemma h_zero {M : ℕ} (hM : 1 ≤ M) : h M 0 = 0 := by
  unfold h edge
  rw [GenFun.besselI_at_zero, GenFun.besselI_at_zero]
  have h1 : M ≠ 0 := by omega
  have h2 : (M : ℤ) + 1 ≠ 0 := by omega
  simp [h1, h2]

lemma h_continuous (M : ℕ) : Continuous (h M) := by
  unfold h edge
  have hb (n : ℤ) : Continuous (besselI n) :=
    continuous_iff_continuousAt.mpr fun t => (besselI_deriv n t).continuousAt
  exact Real.continuous_exp.mul ((hb M).add (hb (↑(M + 1 : ℕ))))

lemma h_eq_exp_mul_besselI_mul_one_add_ratio (M : ℕ) {x : ℝ} (hx : 0 < x) :
    h M x = Real.exp x * besselI M x * (1 + besselRatio M x) := by
  unfold h edge besselRatio
  have hIp : besselI M x ≠ 0 := (order_positive M hx).ne'
  field_simp [hIp]

lemma h_lt {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    h M x < (1 + rho (x / M)) / √(2 * π * M) * Real.exp ((M : ℝ) * Phi (x / M)) := by
  rw [h_eq_exp_mul_besselI_mul_one_add_ratio M hx]
  have h1 := exp_mul_besselI_lt hM hx
  have h2 : 1 + besselRatio M x < 1 + rho (x / M) := by linarith [besselRatio_lt_rho hM hx]
  calc Real.exp x * besselI M x * (1 + besselRatio M x)
      < ((1 / √(2 * π * M)) * Real.exp ((M : ℝ) * Phi (x / M))) * (1 + rho (x / M)) :=
        mul_lt_mul'' h1 h2 (by have := order_positive M hx; positivity)
          (by have := besselRatio_pos M hx; positivity)
    _ = (1 + rho (x / M)) / √(2 * π * M) * Real.exp ((M : ℝ) * Phi (x / M)) := by ring

lemma lt_h {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    (2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + (x / M) ^ 2)))) * Real.exp ((M : ℝ) * Phi (x / M)) <
      h M x := by
  have h1 := lt_exp_mul_besselI hM hx
  have h2 : Real.exp x * besselI M x < h M x := by
    unfold h edge
    have hpos := order_positive (M + 1) hx
    nlinarith [Real.exp_pos x]
  exact h1.trans h2

lemma G_eq_one_add_H (M : ℕ) (x : ℝ) : G M x = 1 + (-1 : ℝ) ^ M * H M x := by
  unfold H
  have hftc : ∫ t in (0 : ℝ)..x, Real.exp t * ((-1 : ℝ) ^ M * edge M t) = G M x - G M 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => G_deriv M t)
      (((Real.continuous_exp.mul (continuous_const.mul
        ((continuous_iff_continuousAt.mpr fun t => (besselI_deriv M t).continuousAt).add
         (continuous_iff_continuousAt.mpr fun t => (besselI_deriv (↑(M + 1 : ℕ)) t).continuousAt))))).intervalIntegrable 0 x)
  have hpull : ∫ t in (0 : ℝ)..x, Real.exp t * ((-1 : ℝ) ^ M * edge M t) =
      (-1 : ℝ) ^ M * ∫ t in (0 : ℝ)..x, h M t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold h; ring
  rw [hpull, G_at_zero] at hftc
  linarith

lemma H_zero (M : ℕ) : H M 0 = 0 := intervalIntegral.integral_same

lemma H_hasDerivAt (M : ℕ) (x : ℝ) : HasDerivAt (H M) (h M x) x :=
  intervalIntegral.integral_hasDerivAt_right ((h_continuous M).intervalIntegrable 0 x)
    ((h_continuous M).stronglyMeasurableAtFilter _ _) (h_continuous M).continuousAt

lemma H_continuous (M : ℕ) : Continuous (H M) :=
  continuous_iff_continuousAt.mpr fun x => (H_hasDerivAt M x).continuousAt

lemma H_strictMonoOn (M : ℕ) : StrictMonoOn (H M) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (H_continuous M).continuousOn fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(H_hasDerivAt M x).deriv]
  exact h_pos M hx

lemma H_pos (M : ℕ) {x : ℝ} (hx : 0 < x) : 0 < H M x := by
  have h := H_strictMonoOn M (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx
  rwa [H_zero] at h

/-- Exact representation of `rightInsertion` in terms of `h_M` and `H_M` whenever `D_M(x) ≠ 0`. -/
lemma rightInsertion_eq_one_sub (M : ℕ) {x : ℝ} (hx : 0 < x) (hd : D M x ≠ 0) :
    rightInsertion coupling π 1 (M + 1) x =
      ((1 - (-1 : ℝ) ^ M * (h M x / G M x) : ℝ) : ℂ) := by
  rw [insertion_pi M hx, ← Complex.ofReal_neg, Complex.ofReal_inj]
  rw [(D_deriv M x).deriv]
  have hG : G M x ≠ 0 := mul_ne_zero (Real.exp_pos x).ne' hd
  unfold h G
  field_simp [hd, hG, (Real.exp_pos x).ne']
  ring

/-! ## Section 4: Log-derivative of `h_M` and two-sided integral bounds on `H_M` -/

lemma hasDerivAt_h {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (h M) (h M t * (2 + (M : ℝ) / t * ((1 - besselRatio M t) / (1 + besselRatio M t)) -
      besselRatio M t / (t * (1 + besselRatio M t)))) t := by
  unfold h edge
  have h1 := hasDerivAt_besselI_nat hM ht
  have h2 := hasDerivAt_besselI_succ M ht
  have hprod := (Real.hasDerivAt_exp t).fun_mul (h1.fun_add h2)
  convert hprod using 1
  unfold besselRatio
  have hIp : besselI M t ≠ 0 := (order_positive M ht).ne'
  have hsum_ne : besselI M t + besselI (↑(M + 1 : ℕ)) t ≠ 0 := (edge_pos M ht).ne'
  have h1r : 1 + besselI (↑(M + 1 : ℕ)) t / besselI M t ≠ 0 := by
    have := order_positive (M + 1) ht; have := order_positive M ht; positivity
  field_simp [ht.ne', hIp, hsum_ne, h1r]
  ring

/-- Two-sided log-derivative bound:
`Φ'(t / M) - 1 / (2 * M) < h_M'(t) / h_M(t) < Φ'(t / (M + 1))` for all `M ≥ 1, t > 0`. -/
theorem h_logDeriv_bounds {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 0 < t) :
    PhiDeriv (t / M) - 1 / (2 * (M : ℝ)) < deriv (h M) t / h M t ∧
      deriv (h M) t / h M t < PhiDeriv (t / ((M : ℝ) + 1)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hp := h_pos M ht
  rw [(hasDerivAt_h hM ht).deriv, mul_div_cancel_left₀ _ hp.ne']
  set r := besselRatio M t
  have hrp : 0 < r := besselRatio_pos M ht
  have hr_lt : r < rho (t / M) := besselRatio_lt_rho hM ht
  have hr_gt : rho (t / ((M : ℝ) + 1)) < r := rho_lt_besselRatio M ht
  -- Monotonicity of `u ↦ (1 - u) / (1 + u)` on `(0, ∞)`
  have hmono : ∀ {u v : ℝ}, 0 < u → u < v → (1 - v) / (1 + v) < (1 - u) / (1 + u) := by
    intro u v hu huv
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  constructor
  · -- Lower bound: use `r < rho (t / M)` and `r / (t * (1 + r)) < 1 / (2 * M)`
    have hfrac1 : (1 - rho (t / M)) / (1 + rho (t / M)) < (1 - r) / (1 + r) :=
      hmono hrp hr_lt
    rw [one_sub_rho_div_one_add_rho (div_pos ht hMpos)] at hfrac1
    have hPhi : 2 + (M : ℝ) / t * (√(1 + (t / M) ^ 2) - t / M) = PhiDeriv (t / M) := by
      unfold PhiDeriv
      field_simp [ht.ne', hMpos.ne']
      ring
    have htail : r / (t * (1 + r)) < 1 / (2 * (M : ℝ)) := by
      have h1 : r / (t * (1 + r)) < r / t := by
        rw [div_lt_div_iff₀ (by positivity) ht]
        nlinarith [mul_pos hrp ht]
      have h2 : r / t < rho (t / M) / t := div_lt_div_of_pos_right hr_lt ht
      have h3 : rho (t / M) / t < 1 / (2 * (M : ℝ)) := by
        unfold rho
        have hsq : 1 < √(1 + (t / M) ^ 2) := by
          rw [Real.lt_sqrt zero_le_one]
          have : 0 < (t / M) ^ 2 := by positivity
          linarith
        have hd : 1 + √(1 + (t / M) ^ 2) ≠ 0 := (one_add_sqrt_pos _).ne'
        rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
        have hmul : t / (M : ℝ) * (2 * (M : ℝ)) = 2 * t := by field_simp [hMpos.ne']
        nlinarith
      linarith
    have hmul : (M : ℝ) / t * (√(1 + (t / M) ^ 2) - t / M) < (M : ℝ) / t * ((1 - r) / (1 + r)) :=
      mul_lt_mul_of_pos_left hfrac1 (by positivity)
    linarith
  · -- Upper bound: drop the negative `- r / (t * (1 + r))` term and use `rho (t / (M+1)) < r`
    have htail_pos : 0 < r / (t * (1 + r)) := by positivity
    have hfrac2 : (1 - r) / (1 + r) < (1 - rho (t / ((M : ℝ) + 1))) / (1 + rho (t / ((M : ℝ) + 1))) :=
      hmono (rho_pos (div_pos ht hM1pos)) hr_gt
    rw [one_sub_rho_div_one_add_rho (div_pos ht hM1pos)] at hfrac2
    have hpos_rhs : 0 < √(1 + (t / ((M : ℝ) + 1)) ^ 2) - t / ((M : ℝ) + 1) := by
      have hlt : t / ((M : ℝ) + 1) < √(1 + (t / ((M : ℝ) + 1)) ^ 2) :=
        calc t / ((M : ℝ) + 1) = √((t / ((M : ℝ) + 1)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ < √(1 + (t / ((M : ℝ) + 1)) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by linarith)
      linarith
    have hmul1 : (M : ℝ) / t * ((1 - r) / (1 + r)) <
        (M : ℝ) / t * (√(1 + (t / ((M : ℝ) + 1)) ^ 2) - t / ((M : ℝ) + 1)) :=
      mul_lt_mul_of_pos_left hfrac2 (by positivity)
    have hmul2 : (M : ℝ) / t * (√(1 + (t / ((M : ℝ) + 1)) ^ 2) - t / ((M : ℝ) + 1)) ≤
        ((M : ℝ) + 1) / t * (√(1 + (t / ((M : ℝ) + 1)) ^ 2) - t / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) ht.le) hpos_rhs.le
    have hPhi : 2 + ((M : ℝ) + 1) / t * (√(1 + (t / ((M : ℝ) + 1)) ^ 2) - t / ((M : ℝ) + 1)) =
        PhiDeriv (t / ((M : ℝ) + 1)) := by
      unfold PhiDeriv
      field_simp [ht.ne', hM1pos.ne']
      ring
    linarith

lemma PhiDeriv_sub_half_pos {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    (3 / 2 : ℝ) < PhiDeriv (x / M) - 1 / (2 * (M : ℝ)) := by
  have hMpos : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have h1 : 2 < PhiDeriv (x / M) := PhiDeriv_gt_two (div_pos hx (by positivity))
  have h2 : 1 / (2 * (M : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Uniform upper bound on `H_M(x)` in terms of `h_M(x)`:
`H_M(x) < h_M(x) / (Φ'(x / M) - 1 / (2 * M))` for all `M ≥ 1` and `x > 0`. -/
theorem H_lt_h_div {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    H M x < h M x / (PhiDeriv (x / M) - 1 / (2 * (M : ℝ))) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set κ := PhiDeriv (x / M) - 1 / (2 * (M : ℝ))
  have hκ : 0 < κ := lt_trans (by norm_num) (PhiDeriv_sub_half_pos hM hx)
  -- Show `g(t) := h M t - κ * H M t` is strictly increasing on `[0, x]` with `g(0) = 0`.
  let g (t : ℝ) := h M t - κ * H M t
  have hg0 : g 0 = 0 := by simp [g, h_zero hM, H_zero]
  have hgMono : StrictMonoOn g (Icc 0 x) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x)
      ((h_continuous M).sub (continuous_const.mul (H_continuous M))).continuousOn fun t ht => ?_
    rw [interior_Icc, mem_Ioo] at ht
    have hd_h : HasDerivAt (h M) (deriv (h M) t) t := by
      have h1 := hasDerivAt_h hM ht.1
      rwa [h1.deriv]
    have hd : HasDerivAt g (deriv (h M) t - κ * h M t) t :=
      hd_h.sub ((H_hasDerivAt M t).const_mul κ)
    rw [hd.deriv]
    have hlog := (h_logDeriv_bounds hM ht.1).1
    have hanti : PhiDeriv (x / M) < PhiDeriv (t / M) :=
      PhiDeriv_strictAntiOn (div_pos ht.1 hMpos) (div_pos hx hMpos) (div_lt_div_of_pos_right ht.2 hMpos)
    have hgt : κ < deriv (h M) t / h M t := by linarith
    rw [lt_div_iff₀ (h_pos M ht.1)] at hgt
    linarith
  have hpos := hgMono (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  rw [hg0] at hpos
  rw [lt_div_iff₀ hκ]
  linarith

/-- Uniform lower bound on `H_M(x)` via a cutoff `0 < a < x`:
`(1 - exp (-(Φ'(x / M) - 1 / (2 * M)) * (x - a))) / Φ'(a / (M + 1)) * h_M(x) < H_M(x)`. -/
theorem H_gt_of_cut {M : ℕ} (hM : 1 ≤ M) {a x : ℝ} (ha : 0 < a) (hax : a < x) :
    (1 - Real.exp (-(PhiDeriv (x / M) - 1 / (2 * (M : ℝ))) * (x - a))) /
      PhiDeriv (a / ((M : ℝ) + 1)) * h M x < H M x := by
  have hx : 0 < x := ha.trans hax
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  set κ := PhiDeriv (x / M) - 1 / (2 * (M : ℝ))
  set μ := PhiDeriv (a / ((M : ℝ) + 1))
  have hμ : 0 < μ := lt_trans (by norm_num) (PhiDeriv_gt_two (div_pos ha hM1pos))
  -- Step A: `h M x - h M a < μ * (H M x - H M a)` via `g₁(t) = μ * H M t - h M t`
  have hstepA : h M x - h M a < μ * (H M x - H M a) := by
    let g₁ (t : ℝ) := μ * H M t - h M t
    have hg₁ : StrictMonoOn g₁ (Icc a x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a x)
        ((continuous_const.mul (H_continuous M)).sub (h_continuous M)).continuousOn fun t ht => ?_
      rw [interior_Icc, mem_Ioo] at ht
      have htpos : 0 < t := ha.trans ht.1
      have hd_h : HasDerivAt (h M) (deriv (h M) t) t := by
        have h1 := hasDerivAt_h hM htpos; rwa [h1.deriv]
      have hd : HasDerivAt g₁ (μ * h M t - deriv (h M) t) t :=
        ((H_hasDerivAt M t).const_mul μ).sub hd_h
      rw [hd.deriv]
      have hlog := (h_logDeriv_bounds hM htpos).2
      have hanti : PhiDeriv (t / ((M : ℝ) + 1)) < μ :=
        PhiDeriv_strictAntiOn (div_pos ha hM1pos) (div_pos htpos hM1pos)
          (div_lt_div_of_pos_right ht.1 hM1pos)
      have hlt : deriv (h M) t / h M t < μ := hlog.trans hanti
      rw [div_lt_iff₀ (h_pos M htpos)] at hlt
      linarith
    have hgt := hg₁ (left_mem_Icc.mpr hax.le) (right_mem_Icc.mpr hax.le) hax
    dsimp [g₁] at hgt
    linarith
  -- Step B: `h M a < h M x * exp (-κ * (x - a))` via `g₂(t) = log (h M t) - κ * t`
  have hstepB : h M a < h M x * Real.exp (-κ * (x - a)) := by
    let g₂ (t : ℝ) := log (h M t) - κ * t
    have hg₂ : StrictMonoOn g₂ (Icc a x) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc a x) ?_ fun t ht => ?_
      · refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
        exact fun t ht =>
          ((h_continuous M).continuousAt.log (h_pos M (ha.trans_le ht.1)).ne').continuousWithinAt
      · rw [interior_Icc, mem_Ioo] at ht
        have htpos : 0 < t := ha.trans ht.1
        have hd_h : HasDerivAt (h M) (deriv (h M) t) t := by
          have h1 := hasDerivAt_h hM htpos; rwa [h1.deriv]
        have hd : HasDerivAt g₂ (deriv (h M) t / h M t - κ) t :=
          (hd_h.log (h_pos M htpos).ne').sub (by simpa using (hasDerivAt_id t).const_mul κ)
        rw [hd.deriv]
        have hlog := (h_logDeriv_bounds hM htpos).1
        have hanti : PhiDeriv (x / M) < PhiDeriv (t / M) :=
          PhiDeriv_strictAntiOn (div_pos htpos hMpos) (div_pos hx hMpos)
            (div_lt_div_of_pos_right ht.2 hMpos)
        linarith
    have hgt := hg₂ (left_mem_Icc.mpr hax.le) (right_mem_Icc.mpr hax.le) hax
    dsimp [g₂] at hgt
    have hlog_lt : log (h M a) < log (h M x) + (-κ * (x - a)) := by linarith
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rwa [Real.exp_add, Real.exp_log (h_pos M ha), Real.exp_log (h_pos M hx)] at hexp
  -- Combine Step A, Step B, and `0 < H M a`
  have hHa : 0 < H M a := H_pos M ha
  have h1 : (1 - Real.exp (-κ * (x - a))) * h M x < h M x - h M a := by linarith
  have h2 : (1 - Real.exp (-κ * (x - a))) * h M x < μ * H M x := by nlinarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hμ]
  linarith

/-! ## Section 5: Transition point `a M`, exact zeros vs. finite ratios, and uniform bounds -/

/-- For every `M ≥ 1`, `H M x → +∞` as `x → +∞`. -/
lemma H_tendsto_atTop {M : ℕ} (_hM : 1 ≤ M) : Tendsto (H M) atTop atTop := by
  have hc : 0 < (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) := by
    have : (0 : ℝ) < M.factorial := Nat.cast_pos.mpr (Nat.factorial_pos M)
    positivity
  have hlower : ∀ x ≥ (1 : ℝ),
      (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) * (Real.exp x - Real.exp 1) ≤ H M x := by
    intro x hx
    have hsplit : H M x = H M 1 + ∫ t in (1 : ℝ)..x, h M t := by
      unfold H
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((h_continuous M).intervalIntegrable 0 1)
        ((h_continuous M).intervalIntegrable 1 x)).symm
    have hH1 : 0 ≤ H M 1 := (H_pos M one_pos).le
    have hint : (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) * (Real.exp x - Real.exp 1) ≤
        ∫ t in (1 : ℝ)..x, h M t := by
      have hconst : ∫ t in (1 : ℝ)..x, ((1 / 2 : ℝ) ^ M / (M.factorial : ℝ) * Real.exp t) =
          (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) * (Real.exp x - Real.exp 1) := by
        rw [intervalIntegral.integral_const_mul, integral_exp]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hx
        ((continuous_const.mul Real.continuous_exp).intervalIntegrable 1 x)
        ((h_continuous M).intervalIntegrable 1 x) fun t ht => ?_
      have htpos : 0 < t := lt_of_lt_of_le one_pos ht.1
      have hI : (t / 2) ^ M / (M.factorial : ℝ) ≤ besselI M t := by
        have hbn := one_le_besselNorm M t
        rw [besselNorm_eq_mul_besselI M htpos, one_le_div (pow_pos (by positivity) M)] at hbn
        have hfac : (0 : ℝ) < M.factorial := Nat.cast_pos.mpr (Nat.factorial_pos M)
        rwa [div_le_iff₀ hfac, mul_comm]
      have hpow : (1 / 2 : ℝ) ^ M ≤ (t / 2) ^ M := by
        gcongr; linarith [ht.1]
      have hI1 : (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) ≤ besselI M t :=
        (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hI
      have hIp : 0 < besselI (↑(M + 1 : ℕ)) t := order_positive (M + 1) htpos
      unfold h edge
      nlinarith [Real.exp_pos t]
    linarith
  have hlim : Tendsto (fun x : ℝ => (1 / 2 : ℝ) ^ M / (M.factorial : ℝ) * (Real.exp x - Real.exp 1))
      atTop atTop :=
    Tendsto.const_mul_atTop hc (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop 1 |>.mono fun x hx => hlower x hx) hlim

/-- For every `M ≥ 1` (both odd and even), there is a unique `a_M > 0` with `H_M(a_M) = 1`. -/
theorem existsUnique_transitionPoint {M : ℕ} (hM : 1 ≤ M) :
    ∃! x : ℝ, 0 < x ∧ H M x = 1 := by
  obtain ⟨b, hb, hHb⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((H_tendsto_atTop hM).eventually (eventually_gt_atTop (1 : ℝ)))).exists
  obtain ⟨x, hx, hHx⟩ := intermediate_value_Ioo hb.le (H_continuous M).continuousOn
    (show (1 : ℝ) ∈ Ioo (H M 0) (H M b) by rw [H_zero]; exact ⟨one_pos, hHb⟩)
  refine ⟨x, ⟨hx.1, hHx⟩, fun y hy => ?_⟩
  exact (H_strictMonoOn M).injOn (mem_Ici.mpr hy.1.le) (mem_Ici.mpr hx.1.le) (hy.2.trans hHx.symm)

/-- The unique transition point `a_M > 0` satisfying `H_M(a_M) = 1` (for `M ≥ 1`).
For odd `M`, `a_M` is the unique positive zero of `D_M` and `partition coupling π (M+1) · 1`. -/
def a (M : ℕ) : ℝ :=
  if hM : 1 ≤ M then Classical.choose (existsUnique_transitionPoint hM) else 0

lemma a_pos {M : ℕ} (hM : 1 ≤ M) : 0 < a M := by
  simp only [a, hM, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_transitionPoint hM)).1.1

lemma H_a {M : ℕ} (hM : 1 ≤ M) : H M (a M) = 1 := by
  simp only [a, hM, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_transitionPoint hM)).1.2

lemma a_unique {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) (hH : H M x = 1) : x = a M := by
  simp only [a, hM, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_transitionPoint hM)).2 x ⟨hx, hH⟩

/-- For odd `M`, `a_M` is the unique positive zero of `D_M` and of `partition coupling π (M+1) · 1`,
with strictly negative derivative `D_M'(a_M) < 0`. -/
theorem odd_zero_at_a {M : ℕ} (hM : Odd M) :
    D M (a M) = 0 ∧ partition coupling π (M + 1) (a M) 1 = 0 ∧ deriv (D M) (a M) < 0 := by
  have hM1 : 1 ≤ M := by rcases hM with ⟨k, rfl⟩; omega
  have hG : G M (a M) = 0 := by
    rw [G_eq_one_add_H, hM.neg_one_pow, H_a hM1]; ring
  have hD : D M (a M) = 0 := by
    unfold G at hG
    exact (mul_eq_zero.mp hG).resolve_left (Real.exp_pos _).ne'
  refine ⟨hD, ?_, derivative_at_zero hM (a_pos hM1) hD⟩
  rw [partition_pi, hD, Complex.ofReal_zero]

/-- For odd `M`, every `x > 0` with `x ≠ a_M` has `D_M(x) ≠ 0` and `partition ≠ 0` (genuine finite ratio). -/
theorem odd_ne_zero_of_ne_a {M : ℕ} (hM : Odd M) {x : ℝ} (hx : 0 < x) (hne : x ≠ a M) :
    D M x ≠ 0 ∧ partition coupling π (M + 1) x 1 ≠ 0 := by
  have hM1 : 1 ≤ M := by rcases hM with ⟨k, rfl⟩; omega
  have hD : D M x ≠ 0 := by
    intro h0
    have hG : G M x = 0 := by simp [G, h0]
    rw [G_eq_one_add_H, hM.neg_one_pow] at hG
    exact hne (a_unique hM1 hx (by linarith))
  exact ⟨hD, by rw [partition_pi]; exact Complex.ofReal_ne_zero.mpr hD⟩

/-- For even `M`, `D_M(x) > 0` and `partition ≠ 0` for all `x > 0` (no zeros anywhere). -/
theorem even_ne_zero {M : ℕ} (hM : Even M) {x : ℝ} (hx : 0 < x) :
    0 < D M x ∧ partition coupling π (M + 1) x 1 ≠ 0 := by
  have hD := even_positive hM hx
  exact ⟨hD, by rw [partition_pi]; exact Complex.ofReal_ne_zero.mpr hD.ne'⟩

/-- Uniform upper bound on `H_M(x)` for all `M ≥ 1` and all `x > 0`:
`H_M(x) < (4 / (3 * √(2 * π * M))) * exp (M * Φ(x / M))`. -/
theorem H_lt_uniform {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx : 0 < x) :
    H M x < (4 / (3 * √(2 * π * M))) * Real.exp ((M : ℝ) * Phi (x / M)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 := H_lt_h_div hM hx
  have h2 := PhiDeriv_sub_half_pos hM hx
  have h3 := h_lt hM hx
  have hrho : 1 + rho (x / M) < 2 := by linarith [rho_lt_one (div_pos hx hMpos)]
  have h4 : h M x < (2 / √(2 * π * M)) * Real.exp ((M : ℝ) * Phi (x / M)) := by
    refine h3.trans ?_
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hrho (by positivity)) (Real.exp_pos _)
  calc H M x < h M x / (PhiDeriv (x / M) - 1 / (2 * (M : ℝ))) := h1
    _ < h M x / (3 / 2) := div_lt_div_of_pos_left (h_pos M hx) (by norm_num) h2
    _ < ((2 / √(2 * π * M)) * Real.exp ((M : ℝ) * Phi (x / M))) / (3 / 2) :=
        div_lt_div_of_pos_right h4 (by norm_num)
    _ = (4 / (3 * √(2 * π * M))) * Real.exp ((M : ℝ) * Phi (x / M)) := by ring

lemma sqrt_two_pi_gt_two : (2 : ℝ) < √(2 * π) := by
  rw [Real.lt_sqrt (by norm_num)]
  linarith [Real.pi_gt_three]

/-- For ALL `M ≥ 1` and ALL `0 < x ≤ λ_* M`, `H_M(x) < 2 / 3`. -/
lemma H_lt_two_thirds_of_le_critical {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx : 0 < x) (hle : x ≤ lambdaStar * M) : H M x < 2 / 3 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have h1 := H_lt_uniform hM hx
  have hPhi : Phi (x / M) ≤ 0 :=
    Phi_nonpos_of_le_lambdaStar (div_pos hx hMpos) ((div_le_iff₀ hMpos).mpr hle)
  have hexp : Real.exp ((M : ℝ) * Phi (x / M)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hMpos.le hPhi)
  have hsq : (2 : ℝ) < √(2 * π * M) := by
    calc (2 : ℝ) < √(2 * π) := sqrt_two_pi_gt_two
      _ ≤ √(2 * π * M) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
  have hfrac : 4 / (3 * √(2 * π * M)) < 2 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  calc H M x < (4 / (3 * √(2 * π * M))) * Real.exp ((M : ℝ) * Phi (x / M)) := h1
    _ ≤ (4 / (3 * √(2 * π * M))) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ < 2 / 3 := by linarith

/-- Uniform lower bound on `a_M` valid for ALL `M ≥ 1`:
`λ_* M + log M / (2 c_*) + log (3 √(2 π) / 4) / c_* < a_M`. -/
theorem a_gt_asymptotic {M : ℕ} (hM : 1 ≤ M) :
    lambdaStar * M + log M / (2 * cStar) + log (3 * √(2 * π) / 4) / cStar < a M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have ha := a_pos hM
  have h1 := H_lt_uniform hM ha
  rw [H_a hM] at h1
  have htan : Phi (a M / M) ≤ cStar * (a M / M - lambdaStar) := by
    have h := Phi_le_tangent (div_pos ha hMpos) lambdaStar_pos
    rwa [Phi_lambdaStar, zero_add] at h
  have hMtan : (M : ℝ) * Phi (a M / M) ≤ cStar * (a M - lambdaStar * M) := by
    have hmul := mul_le_mul_of_nonneg_left htan hMpos.le
    convert hmul using 1
    field_simp [hMpos.ne']
  have h2 : (1 : ℝ) < (4 / (3 * √(2 * π * M))) * Real.exp (cStar * (a M - lambdaStar * M)) :=
    h1.trans_le (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hMtan) (by positivity))
  have hlog := Real.log_lt_log one_pos h2
  rw [Real.log_one, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hsq : √(2 * π * M) = √(2 * π) * √(M : ℝ) := Real.sqrt_mul (by positivity) _
  have hlog_frac : log (4 / (3 * √(2 * π * M))) =
      -log (3 * √(2 * π) / 4) - log M / 2 := by
    rw [hsq, ← mul_assoc, Real.log_div (by norm_num) (by positivity),
      Real.log_mul (by positivity) (Real.sqrt_pos.mpr hMpos).ne',
      Real.log_div (by positivity) (by norm_num),
      Real.log_sqrt hMpos.le]
    ring
  rw [hlog_frac] at hlog
  have hc : 0 < cStar := cStar_pos
  have h3 : log M / 2 + log (3 * √(2 * π) / 4) < cStar * (a M - lambdaStar * M) := by linarith
  have h4 : (log M / 2 + log (3 * √(2 * π) / 4)) / cStar < a M - lambdaStar * M :=
    (div_lt_iff₀ hc).mpr (by linarith)
  have h5 : (log M / 2 + log (3 * √(2 * π) / 4)) / cStar =
      log M / (2 * cStar) + log (3 * √(2 * π) / 4) / cStar := by
    field_simp [hc.ne']
  linarith

/-- In particular, `λ_* M < a_M` for every `M ≥ 1` (since `3 √(2 π) / 4 > 3/2 > 1`). -/
theorem lambdaStar_mul_lt_a {M : ℕ} (hM : 1 ≤ M) : lambdaStar * M < a M := by
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have hlogM : 0 ≤ log M := Real.log_nonneg hM1
  have hconst : 0 < log (3 * √(2 * π) / 4) := by
    refine Real.log_pos ?_
    linarith [sqrt_two_pi_gt_two]
  have h1 := a_gt_asymptotic hM
  have h2 : 0 ≤ log M / (2 * cStar) := div_nonneg hlogM (by linarith [cStar_pos])
  have h3 : 0 < log (3 * √(2 * π) / 4) / cStar := div_pos hconst cStar_pos
  linarith

/-- Auxiliary decay: `(log M)^2 / M → 0` as `M → ∞`. -/
lemma log_sq_div_nat_tendsto_zero :
    Tendsto (fun M : ℕ => log M ^ 2 / (M : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x ^ 2 / x) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    -- Use `log x ≤ 2 * x^(1/4)` or `isLittleO_log_rpow_atTop`
    have h2 : Tendsto (fun x : ℝ => log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hsq := h2.mul h2
    rw [mul_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← mul_div_mul_comm, ← sq, ← Real.rpow_add hx]
    norm_num
  exact h.comp tendsto_natCast_atTop_atTop

/-- Auxiliary decay: `log M / M → 0` as `M → ∞`. -/
lemma log_div_nat_tendsto_zero :
    Tendsto (fun M : ℕ => log M / (M : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

/-- Uniform upper bound on `a_M` valid for ALL `M ≥ 1`:
there exists `C_hi : ℝ` such that `a_M < λ_* M + log M / (2 c_*) + C_hi` for all `M ≥ 1`. -/
theorem exists_a_lt_asymptotic_uniform :
    ∃ C_hi : ℝ, ∀ M : ℕ, 1 ≤ M → a M < lambdaStar * M + log M / (2 * cStar) + C_hi := by
  -- Step 1: Prove the bound eventually with an explicit constant `C₀`.
  set B : ℝ := (2 / (Real.exp 1 * (1 + √(1 + (lambdaStar + 1) ^ 2)))) *
    ((1 - Real.exp (-3 / 4)) / PhiDeriv (lambdaStar / 4))
  have hB_pos : 0 < B := by
    have h1 : 0 < 1 - Real.exp (-3 / 4) := by
      have : Real.exp (-3 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have h2 : 0 < PhiDeriv (lambdaStar / 4) :=
      lt_trans (by norm_num) (PhiDeriv_gt_two (div_pos lambdaStar_pos (by norm_num)))
    positivity
  set C₀ : ℝ := max 1 ((1 - log B) / cStar + 1)
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_exp : 1 < B * Real.exp (cStar * C₀ - 1) := by
    have h1 : (1 - log B) / cStar < C₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : 1 - log B < cStar * C₀ := by
      rwa [div_lt_iff₀ cStar_pos, mul_comm] at h1
    have h3 : -log B < cStar * C₀ - 1 := by linarith
    have h4 := Real.exp_lt_exp.mpr h3
    rw [Real.exp_neg, Real.exp_log hB_pos] at h4
    rw [inv_lt_iff_one_lt_mul₀ hB_pos] at h4
    linarith
  have hev : ∀ᶠ M : ℕ in atTop, a M < lambdaStar * M + log M / (2 * cStar) + C₀ := by
    have hy_div : Tendsto (fun M : ℕ => (log M / (2 * cStar) + C₀) / (M : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => log M / (M : ℝ) / (2 * cStar) + C₀ / (M : ℝ)) atTop (𝓝 0) := by
        simpa using (log_div_nat_tendsto_zero.div_const (2 * cStar)).add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      field_simp [hMp, cStar_pos.ne']
    have hy_sq : Tendsto (fun M : ℕ => (log M / (2 * cStar) + C₀) ^ 2 / (lambdaStar ^ 2 * (M : ℝ)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ =>
          (log M ^ 2 / (M : ℝ) / (4 * cStar ^ 2) +
            C₀ / cStar * (log M / (M : ℝ)) + C₀ ^ 2 / (M : ℝ)) / lambdaStar ^ 2) atTop (𝓝 0) := by
        have ha := (log_sq_div_nat_tendsto_zero.div_const (4 * cStar ^ 2)).add
          (log_div_nat_tendsto_zero.const_mul (C₀ / cStar))
        have hb := ha.add (tendsto_const_nhds (x := C₀ ^ 2).div_atTop tendsto_natCast_atTop_atTop)
        simpa using hb.div_const (lambdaStar ^ 2)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      field_simp [hMp, cStar_pos.ne', lambdaStar_pos.ne']
      ring
    filter_upwards [eventually_ge_atTop 2,
      hy_div.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1)),
      hy_sq.eventually (gt_mem_nhds (one_pos : (0 : ℝ) < 1))] with M hM2 hy1 hysq
    have hM1 : 1 ≤ M := by omega
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    set y := log M / (2 * cStar) + C₀
    set x := lambdaStar * M + y
    have hy_ge1 : 1 ≤ y := by
      have hlog : 0 ≤ log M := Real.log_nonneg (Nat.one_le_cast.mpr hM1)
      have : 0 ≤ log M / (2 * cStar) := div_nonneg hlog (by linarith [cStar_pos])
      linarith
    have hx_pos : 0 < x := by
      have : 0 < lambdaStar * M := mul_pos lambdaStar_pos hMpos
      linarith
    have hx_le : x / M ≤ lambdaStar + 1 := by
      have h1 : x / M = lambdaStar + y / M := by dsimp [x]; field_simp [hMpos.ne']
      rw [h1]; linarith
    -- Cutoff `cut = x - 1/2`
    set cut := x - 1 / 2
    have hcut_gt : lambdaStar * ((M : ℝ) + 1) / 4 < cut := by
      have hMge2 : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM2
      have h1 : lambdaStar * ((M : ℝ) + 1) / 4 ≤ lambdaStar * M := by
        nlinarith [lambdaStar_pos]
      dsimp [cut, x]; linarith
    have hcut_pos : 0 < cut := lt_trans (by have := lambdaStar_pos; positivity) hcut_gt
    -- Lower bound `H M x` via `H_gt_of_cut` and `lt_h`
    have hHgt := H_gt_of_cut hM1 hcut_pos (by dsimp [cut]; linarith : cut < x)
    have hPhiDeriv_cut : PhiDeriv (cut / ((M : ℝ) + 1)) < PhiDeriv (lambdaStar / 4) := by
      have hlt_arg : lambdaStar / 4 < cut / ((M : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
        linarith
      exact PhiDeriv_strictAntiOn (div_pos lambdaStar_pos (by norm_num : (0 : ℝ) < 4))
        (div_pos hcut_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)) hlt_arg
    have hexp_cut : 1 - Real.exp (-3 / 4) ≤
        1 - Real.exp (-(PhiDeriv (x / M) - 1 / (2 * (M : ℝ))) * (x - cut)) := by
      have h1 := PhiDeriv_sub_half_pos hM1 hx_pos
      have h2 : x - cut = 1 / 2 := by dsimp [cut]; ring
      rw [h2]
      have h3 : -(PhiDeriv (x / M) - 1 / (2 * (M : ℝ))) * (1 / 2) ≤ -3 / 4 := by linarith
      linarith [Real.exp_le_exp.mpr h3]
    have hPhi_quad : cStar * y - 1 ≤ (M : ℝ) * Phi (x / M) := by
      have hq := Phi_ge_quad lambdaStar_pos (show lambdaStar ≤ x / M by
        rw [le_div_iff₀ hMpos]; dsimp [x]; linarith)
      rw [Phi_lambdaStar, zero_add] at hq
      have hmul := mul_le_mul_of_nonneg_left hq hMpos.le
      have heq1 : (M : ℝ) * (PhiDeriv lambdaStar * (x / M - lambdaStar) - (x / M - lambdaStar) ^ 2 / lambdaStar ^ 2) =
          cStar * y - y ^ 2 / (lambdaStar ^ 2 * M) := by
        have hsub : x / M - lambdaStar = y / M := by dsimp [x]; field_simp [hMpos.ne']; ring
        rw [hsub]; change (M : ℝ) * (cStar * (y / M) - (y / M) ^ 2 / lambdaStar ^ 2) = _
        field_simp [hMpos.ne', lambdaStar_pos.ne']
      rw [heq1] at hmul
      linarith
    have hexp_Phi : √(M : ℝ) * Real.exp (cStar * C₀ - 1) ≤ Real.exp ((M : ℝ) * Phi (x / M)) := by
      have h1 : cStar * y - 1 = log M / 2 + (cStar * C₀ - 1) := by
        dsimp [y]; field_simp [cStar_pos.ne']; ring
      rw [← Real.exp_log (Real.sqrt_pos.mpr hMpos), Real.log_sqrt hMpos.le, ← Real.exp_add, ← h1]
      exact Real.exp_le_exp.mpr hPhi_quad
    have hsqrt_le : 1 + √(1 + (x / M) ^ 2) ≤ 1 + √(1 + (lambdaStar + 1) ^ 2) := by
      gcongr
    have hh_gt : (2 / (Real.exp 1 * (1 + √(1 + (lambdaStar + 1) ^ 2)))) * Real.exp (cStar * C₀ - 1) <
        h M x := by
      have h1 := lt_h hM1 hx_pos
      have h2 : 2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + (lambdaStar + 1) ^ 2))) ≤
          2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + (x / M) ^ 2))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      have h3 : (2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + (lambdaStar + 1) ^ 2)))) *
          (√(M : ℝ) * Real.exp (cStar * C₀ - 1)) ≤
          (2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + (x / M) ^ 2)))) * Real.exp ((M : ℝ) * Phi (x / M)) :=
        mul_le_mul h2 hexp_Phi (by positivity) (by positivity)
      have h4 : (2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + (lambdaStar + 1) ^ 2)))) *
          (√(M : ℝ) * Real.exp (cStar * C₀ - 1)) =
          (2 / (Real.exp 1 * (1 + √(1 + (lambdaStar + 1) ^ 2)))) * Real.exp (cStar * C₀ - 1) := by
        have hsq : √(M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
        field_simp [hsq]
      linarith
    have hcoef_le : (1 - Real.exp (-3 / 4)) / PhiDeriv (lambdaStar / 4) ≤
        (1 - Real.exp (-(PhiDeriv (x / M) - 1 / (2 * (M : ℝ))) * (x - cut))) / PhiDeriv (cut / ((M : ℝ) + 1)) := by
      have hpos1 : 0 < 1 - Real.exp (-3 / 4) := by
        linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 / 4 : ℝ) < 0)]
      have hpos2 : 0 < PhiDeriv (cut / ((M : ℝ) + 1)) :=
        lt_trans (by norm_num) (PhiDeriv_gt_two (div_pos hcut_pos (by positivity)))
      exact div_le_div₀ (by linarith) hexp_cut hpos2 hPhiDeriv_cut.le
    have hH_gt1 : 1 < H M x := by
      have hmul : B * Real.exp (cStar * C₀ - 1) < H M x := by
        calc B * Real.exp (cStar * C₀ - 1)
            = ((1 - Real.exp (-3 / 4)) / PhiDeriv (lambdaStar / 4)) *
                ((2 / (Real.exp 1 * (1 + √(1 + (lambdaStar + 1) ^ 2)))) * Real.exp (cStar * C₀ - 1)) := by
              dsimp [B]; ring
          _ < ((1 - Real.exp (-(PhiDeriv (x / M) - 1 / (2 * (M : ℝ))) * (x - cut))) /
                PhiDeriv (cut / ((M : ℝ) + 1))) * h M x := by
              have hpos1 : 0 < (1 - Real.exp (-3 / 4)) / PhiDeriv (lambdaStar / 4) := by
                have : 0 < 1 - Real.exp (-3 / 4) := by
                  linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 / 4 : ℝ) < 0)]
                have : 0 < PhiDeriv (lambdaStar / 4) :=
                  lt_trans (by norm_num) (PhiDeriv_gt_two (div_pos lambdaStar_pos (by norm_num)))
                positivity
              exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hcoef_le hh_gt
                (by positivity) (by linarith)
          _ < H M x := hHgt
      exact hC₀_exp.trans hmul
    -- Since `H M (a M) = 1 < H M x` and `H M` is strictly increasing on `[0, ∞)`, `a M < x`.
    by_contra hle
    push Not at hle
    have hle' : x ≤ a M := by dsimp [x, y]; linarith
    have hmono := (H_strictMonoOn M).monotoneOn (mem_Ici.mpr hx_pos.le) (mem_Ici.mpr (a_pos hM1).le) hle'
    rw [H_a hM1] at hmono
    linarith
  -- Step 2: Lift from `∀ᶠ M` to `∀ M ≥ 1` by taking a finite max over `Finset.range (M₀ + 1)`.
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  refine ⟨max C₀ (((Finset.range (M₀ + 1)).image fun M => a M - lambdaStar * M - log M / (2 * cStar) + 1).sup'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos M₀)⟩) id), ?_⟩
  intro M hM1
  by_cases hge : M₀ ≤ M
  · exact (hM₀ M hge).trans_le (by linarith [le_max_left C₀ (((Finset.range (M₀ + 1)).image
      fun M => a M - lambdaStar * M - log M / (2 * cStar) + 1).sup'
      (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos M₀)⟩) id)])
  · have hmem : a M - lambdaStar * M - log M / (2 * cStar) + 1 ∈
        (Finset.range (M₀ + 1)).image (fun M => a M - lambdaStar * M - log M / (2 * cStar) + 1) :=
      Finset.mem_image.mpr ⟨M, Finset.mem_range.mpr (by omega), rfl⟩
    have hle := Finset.le_sup' id hmem
    have hmax := le_max_right C₀ (((Finset.range (M₀ + 1)).image
      fun M => a M - lambdaStar * M - log M / (2 * cStar) + 1).sup'
      (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos M₀)⟩) id)
    dsimp only [id_eq] at hle
    linarith

/-- Leading asymptotic of the transition point (and of the odd-`M` zero): `a_M / M → λ_*`. -/
theorem a_div_M_tendsto : Tendsto (fun M : ℕ => a M / (M : ℝ)) atTop (𝓝 lambdaStar) := by
  obtain ⟨C_hi, hC_hi⟩ := exists_a_lt_asymptotic_uniform
  set C_lo := log (3 * √(2 * π) / 4) / cStar
  have hlo : Tendsto (fun M : ℕ => lambdaStar + log M / (2 * cStar * (M : ℝ)) + C_lo / (M : ℝ))
      atTop (𝓝 lambdaStar) := by
    have h1 : Tendsto (fun M : ℕ => log M / (M : ℝ) / (2 * cStar)) atTop (𝓝 0) := by
      simpa using log_div_nat_tendsto_zero.div_const (2 * cStar)
    have h2 : Tendsto (fun M : ℕ => C_lo / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h3 := (tendsto_const_nhds (x := lambdaStar).add h1).add h2
    simp only [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp [hMp, cStar_pos.ne']
  have hhi : Tendsto (fun M : ℕ => lambdaStar + log M / (2 * cStar * (M : ℝ)) + C_hi / (M : ℝ))
      atTop (𝓝 lambdaStar) := by
    have h1 : Tendsto (fun M : ℕ => log M / (M : ℝ) / (2 * cStar)) atTop (𝓝 0) := by
      simpa using log_div_nat_tendsto_zero.div_const (2 * cStar)
    have h2 : Tendsto (fun M : ℕ => C_hi / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h3 := (tendsto_const_nhds (x := lambdaStar).add h1).add h2
    simp only [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    field_simp [hMp, cStar_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have h := (div_lt_div_of_pos_right (a_gt_asymptotic hM) hMp).le
    convert h using 1
    dsimp [C_lo]; field_simp [hMp.ne', cStar_pos.ne']
  · filter_upwards [eventually_ge_atTop 1] with M hM
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have h := (div_lt_div_of_pos_right (hC_hi M hM) hMp).le
    convert h using 1
    field_simp [hMp.ne', cStar_pos.ne']

/-- Subleading logarithmic coefficient of `a_M`: `(a_M - λ_* M) / log M → 1 / (2 c_*)`. -/
theorem a_sub_linear_div_log_tendsto :
    Tendsto (fun M : ℕ => (a M - lambdaStar * M) / log M) atTop (𝓝 (1 / (2 * cStar))) := by
  obtain ⟨C_hi, hC_hi⟩ := exists_a_lt_asymptotic_uniform
  set C_lo := log (3 * √(2 * π) / 4) / cStar
  have hlog_atTop : Tendsto (fun M : ℕ => log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun M : ℕ => 1 / (2 * cStar) + C_lo / log M) atTop (𝓝 (1 / (2 * cStar))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_atTop)
  have hhi : Tendsto (fun M : ℕ => 1 / (2 * cStar) + C_hi / log M) atTop (𝓝 (1 / (2 * cStar))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with M hM
    have hlogp : 0 < log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have h := a_gt_asymptotic (by omega : 1 ≤ M)
    rw [le_div_iff₀ hlogp]
    have heq : (1 / (2 * cStar) + C_lo / log M) * log M = log M / (2 * cStar) + C_lo := by
      field_simp [hlogp.ne', cStar_pos.ne']
    rw [heq]; linarith
  · filter_upwards [eventually_ge_atTop 2] with M hM
    have hlogp : 0 < log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have h := hC_hi M (by omega : 1 ≤ M)
    rw [div_le_iff₀ hlogp]
    have heq : (1 / (2 * cStar) + C_hi / log M) * log M = log M / (2 * cStar) + C_hi := by
      field_simp [hlogp.ne', cStar_pos.ne']
    rw [heq]; linarith

/-! ## Section 6: Ray classification along `x = λ M` with uniform-in-`M` error bounds -/

/-- For ALL `M ≥ 1` (both odd and even) and ALL `0 < x ≤ λ_* M`, `D_M(x) > 0` and
`partition coupling π (M+1) x 1 ≠ 0` (no zeros on or below the critical ray). -/
theorem D_pos_of_le_critical {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx : 0 < x) (hle : x ≤ lambdaStar * M) :
    0 < D M x ∧ partition coupling π (M + 1) x 1 ≠ 0 := by
  have hH := H_lt_two_thirds_of_le_critical hM hx hle
  have hG : (1 / 3 : ℝ) < G M x := by
    rw [G_eq_one_add_H]
    rcases neg_one_pow_eq_or ℝ M with h | h <;> rw [h] <;> linarith [H_pos M hx]
  have hD : 0 < D M x := pos_of_mul_pos_right (lt_trans (by norm_num) hG : 0 < Real.exp x * D M x)
    (Real.exp_pos x).le
  exact ⟨hD, by rw [partition_pi]; exact Complex.ofReal_ne_zero.mpr hD.ne'⟩

/-- Uniform-in-`M` error bound in the subcritical & critical regime (`0 < x ≤ λ_* M`):
for ALL `M ≥ 1` (both odd and even) and ALL `0 < x ≤ λ_* M`,
`‖rightInsertion coupling π 1 (M + 1) x - 1‖ ≤ (6 / √(2 π)) / √M * exp (M * Φ(x / M))`. -/
theorem rightInsertion_subcritical_bound {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx : 0 < x) (hle : x ≤ lambdaStar * M) :
    ‖rightInsertion coupling π 1 (M + 1) x - 1‖ ≤
      (6 / √(2 * π)) / √(M : ℝ) * Real.exp ((M : ℝ) * Phi (x / M)) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hD := (D_pos_of_le_critical hM hx hle).1
  have hG : (1 / 3 : ℝ) < G M x := by
    rw [G_eq_one_add_H]
    have hH := H_lt_two_thirds_of_le_critical hM hx hle
    rcases neg_one_pow_eq_or ℝ M with h | h <;> rw [h] <;> linarith [H_pos M hx]
  rw [rightInsertion_eq_one_sub M hx hD.ne']
  have hsub : ((1 - (-1 : ℝ) ^ M * (h M x / G M x) : ℝ) : ℂ) - 1 =
      ((-((-1 : ℝ) ^ M * (h M x / G M x)) : ℝ) : ℂ) := by push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (div_pos (h_pos M hx) (lt_trans (by norm_num) hG))]
  have hh := h_lt hM hx
  have hrho : 1 + rho (x / M) < 2 := by linarith [rho_lt_one (div_pos hx hMpos)]
  have hh2 : h M x < (2 / √(2 * π * M)) * Real.exp ((M : ℝ) * Phi (x / M)) :=
    hh.trans (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hrho (by positivity)) (Real.exp_pos _))
  have hsq : √(2 * π * M) = √(2 * π) * √(M : ℝ) := Real.sqrt_mul (by positivity) _
  calc h M x / G M x
      ≤ h M x / (1 / 3) := div_le_div_of_nonneg_left (h_pos M hx).le (by norm_num) hG.le
    _ = 3 * h M x := by ring
    _ ≤ 3 * ((2 / √(2 * π * M)) * Real.exp ((M : ℝ) * Phi (x / M))) := by linarith
    _ = (6 / √(2 * π)) / √(M : ℝ) * Real.exp ((M : ℝ) * Phi (x / M)) := by rw [hsq]; ring

/-- Along any subcritical or critical ray `x = λ M` (`0 < λ ≤ λ_*`), `rightInsertion → 1`
(for both odd and even `M`), with `partition ≠ 0` for every `M ≥ 1`. -/
theorem rightInsertion_ray_le_critical {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ lambdaStar) :
    (∀ M : ℕ, 1 ≤ M → partition coupling π (M + 1) (lam * M) 1 ≠ 0) ∧
      Tendsto (fun M : ℕ => rightInsertion coupling π 1 (M + 1) (lam * M)) atTop (𝓝 1) := by
  constructor
  · intro M hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    exact (D_pos_of_le_critical hM (mul_pos hlam hMpos) (mul_le_mul_of_nonneg_right hle hMpos.le)).2
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun M : ℕ => (6 / √(2 * π)) / √(M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hb := rightInsertion_subcritical_bound hM (mul_pos hlam hMpos)
      (mul_le_mul_of_nonneg_right hle hMpos.le)
    have hdiv : lam * (M : ℝ) / M = lam := mul_div_cancel_right₀ lam hMpos.ne'
    rw [hdiv] at hb
    have hexp : Real.exp ((M : ℝ) * Phi lam) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hMpos.le
        (Phi_nonpos_of_le_lambdaStar hlam hle))
    rw [norm_norm]
    exact hb.trans (mul_le_of_le_one_right (by positivity) hexp)

/-- Supercritical exponential lower bound on `H_M(x)` uniform over all `x ≥ λ M` (fixed `λ > λ_*`). -/
lemma H_supercritical_lower {lam : ℝ} (hlam : lambdaStar < lam) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ x ≥ lam * M,
      c / √(M : ℝ) * Real.exp ((M : ℝ) * Phi lam) ≤ H M x := by
  have hlam_pos : 0 < lam := lambdaStar_pos.trans hlam
  set c : ℝ := (2 / (Real.exp 1 * (1 + √(1 + lam ^ 2)))) *
    ((1 - Real.exp (-3 / 4)) / PhiDeriv (lam / 4))
  have hc_pos : 0 < c := by
    have h1 : 0 < 1 - Real.exp (-3 / 4) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 / 4 : ℝ) < 0)]
    have h2 : 0 < PhiDeriv (lam / 4) := lt_trans (by norm_num) (PhiDeriv_gt_two (by positivity))
    positivity
  -- Pick `M₀ ≥ 2` large enough that `lam * M₀ ≥ 2` so `cut = lam * M - 1/2 > lam * (M + 1) / 4`.
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max 2 (2 / lam))
  refine ⟨c, hc_pos, M₀, fun M hM x hx => ?_⟩
  have hM1 : 1 ≤ M := by
    have : (2 : ℝ) < M₀ := lt_of_le_of_lt (le_max_left _ _) hM₀
    have : 2 ≤ M₀ := by exact_mod_cast this.le
    omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlamM_ge2 : 2 ≤ lam * M := by
    have h1 : 2 / lam < M₀ := lt_of_le_of_lt (le_max_right _ _) hM₀
    have h2 : 2 / lam < M := h1.trans_le (Nat.cast_le.mpr hM)
    rw [div_lt_iff₀ hlam_pos, mul_comm] at h2
    exact h2.le
  have hlamM_pos : 0 < lam * M := by linarith
  -- By monotonicity of `H M`, it suffices to bound `H M (lam * M)`.
  have hmono : H M (lam * M) ≤ H M x :=
    (H_strictMonoOn M).monotoneOn (mem_Ici.mpr hlamM_pos.le) (mem_Ici.mpr (hlamM_pos.le.trans hx)) hx
  set cut := lam * M - 1 / 2
  have hcut_gt : lam * ((M : ℝ) + 1) / 4 < cut := by
    have hMge2 : (2 : ℝ) ≤ M := by
      have : (2 : ℝ) < M₀ := lt_of_le_of_lt (le_max_left _ _) hM₀
      exact (this.trans_le (Nat.cast_le.mpr hM)).le
    dsimp [cut]; nlinarith
  have hcut_pos : 0 < cut := lt_trans (by positivity) hcut_gt
  have hHgt := H_gt_of_cut hM1 hcut_pos (by dsimp [cut]; linarith : cut < lam * M)
  have hPhiDeriv_cut : PhiDeriv (cut / ((M : ℝ) + 1)) < PhiDeriv (lam / 4) := by
    have hlt_arg : lam / 4 < cut / ((M : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
      linarith
    exact PhiDeriv_strictAntiOn (div_pos hlam_pos (by norm_num : (0 : ℝ) < 4))
      (div_pos hcut_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)) hlt_arg
  have hexp_cut : 1 - Real.exp (-3 / 4) ≤
      1 - Real.exp (-(PhiDeriv (lam * M / M) - 1 / (2 * (M : ℝ))) * (lam * M - cut)) := by
    have h1 := PhiDeriv_sub_half_pos hM1 hlamM_pos
    have h2 : lam * M - cut = 1 / 2 := by dsimp [cut]; ring
    rw [h2]
    linarith [Real.exp_le_exp.mpr (show -(PhiDeriv (lam * M / M) - 1 / (2 * (M : ℝ))) * (1 / 2) ≤ -3 / 4 by linarith)]
  have hcoef : (1 - Real.exp (-3 / 4)) / PhiDeriv (lam / 4) ≤
      (1 - Real.exp (-(PhiDeriv (lam * M / M) - 1 / (2 * (M : ℝ))) * (lam * M - cut))) /
        PhiDeriv (cut / ((M : ℝ) + 1)) := by
    have hpos1 : 0 < 1 - Real.exp (-3 / 4) := by
      linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 / 4 : ℝ) < 0)]
    have hpos2 : 0 < PhiDeriv (cut / ((M : ℝ) + 1)) :=
      lt_trans (by norm_num) (PhiDeriv_gt_two (div_pos hcut_pos (by positivity)))
    exact div_le_div₀ (by linarith) hexp_cut hpos2 hPhiDeriv_cut.le
  have hh := lt_h hM1 hlamM_pos
  rw [mul_div_cancel_right₀ lam hMpos.ne'] at hh
  have hstep : c / √(M : ℝ) * Real.exp ((M : ℝ) * Phi lam) < H M (lam * M) := by
    calc c / √(M : ℝ) * Real.exp ((M : ℝ) * Phi lam)
        = ((1 - Real.exp (-3 / 4)) / PhiDeriv (lam / 4)) *
            ((2 / (Real.exp 1 * √(M : ℝ) * (1 + √(1 + lam ^ 2)))) * Real.exp ((M : ℝ) * Phi lam)) := by
          dsimp [c]
          have h1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
          have h2 : √(M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
          have h3 : 1 + √(1 + lam ^ 2) ≠ 0 := (one_add_sqrt_pos lam).ne'
          have h4 : PhiDeriv (lam / 4) ≠ 0 := (lt_trans (by norm_num) (PhiDeriv_gt_two (by positivity))).ne'
          field_simp [h1, h2, h3, h4]
      _ < ((1 - Real.exp (-(PhiDeriv (lam * M / M) - 1 / (2 * (M : ℝ))) * (lam * M - cut))) /
            PhiDeriv (cut / ((M : ℝ) + 1))) * h M (lam * M) := by
          have hpos1 : 0 < (1 - Real.exp (-3 / 4)) / PhiDeriv (lam / 4) := by
            have : 0 < 1 - Real.exp (-3 / 4) := by
              linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-3 / 4 : ℝ) < 0)]
            have : 0 < PhiDeriv (lam / 4) := lt_trans (by norm_num) (PhiDeriv_gt_two (by positivity))
            positivity
          exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hcoef hh (by positivity) (by linarith)
      _ < H M (lam * M) := hHgt
  exact hstep.le.trans hmono

/-- Elementary difference bound: for `0 < v < u`, `√(1 + u²) - √(1 + v²) < u - v`. -/
lemma sqrt_one_add_sq_sub_lt {u v : ℝ} (hv : 0 < v) (hvu : v < u) :
    √(1 + u ^ 2) - √(1 + v ^ 2) < u - v := by
  have hpos : 0 < √(1 + u ^ 2) + √(1 + v ^ 2) := by positivity
  have hsq1 : √(1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : (√(1 + u ^ 2) - √(1 + v ^ 2)) * (√(1 + u ^ 2) + √(1 + v ^ 2)) =
      (u - v) * (u + v) := by nlinarith [hsq1, hsq2]
  have h1 : u < √(1 + u ^ 2) :=
    calc u = √(u ^ 2) := (Real.sqrt_sq (hv.trans hvu).le).symm
      _ < √(1 + u ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  have h2 : v < √(1 + v ^ 2) :=
    calc v = √(v ^ 2) := (Real.sqrt_sq hv.le).symm
      _ < √(1 + v ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith)
  nlinarith

/-- Helper bound for `rightInsertion_supercritical_bound`:
`Φ'((x - log M) / (M + 1)) - Φ'(x / M) ≤ (2 * (1 + λ) / λ²) * log M / M`. -/
lemma supercritical_PhiDeriv_diff {lam : ℝ} (hlam_pos : 0 < lam) {M : ℕ} (hM1 : 1 ≤ M)
    {x : ℝ} (hx : lam * M ≤ x) (hlog_ge1 : 1 ≤ log (M : ℝ)) (hlog_le : log (M : ℝ) ≤ lam / 2 * M) :
    PhiDeriv ((x - log M) / ((M : ℝ) + 1)) - PhiDeriv (x / M) ≤
      (2 * (1 + lam) / lam ^ 2) * log M / M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos hlam_pos hMpos) hx
  set cut := x - log M
  have hcut_ge : lam * M / 2 ≤ cut := by dsimp [cut]; linarith
  have hcut_pos : 0 < cut := lt_of_lt_of_le (by positivity) hcut_ge
  rw [PhiDeriv_eq_one_add_sqrt_inv (div_pos hcut_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)),
    PhiDeriv_eq_one_add_sqrt_inv (div_pos hx_pos hMpos), inv_div, inv_div]
  have hlt_inv : (M : ℝ) / x < ((M : ℝ) + 1) / cut := by
    rw [div_lt_div_iff₀ hx_pos hcut_pos]; dsimp [cut]; nlinarith
  have hsq_diff := sqrt_one_add_sq_sub_lt (div_pos hMpos hx_pos) hlt_inv
  have halg : ((M : ℝ) + 1) / cut - (M : ℝ) / x = (M * log M + x) / (cut * x) := by
    have hcut_ne : x - log M ≠ 0 := hcut_pos.ne'
    dsimp [cut]; field_simp [hcut_ne, hx_pos.ne']; ring
  have h1 : (M * log M + x) / (cut * x) = M * log M / (cut * x) + 1 / cut := by
    field_simp [hcut_pos.ne', hx_pos.ne']
  have h2 : M * log M / (cut * x) ≤ (2 / lam ^ 2) * log M / M := by
    have hcx : (lam ^ 2 * (M : ℝ) ^ 2) / 2 ≤ cut * x := by
      nlinarith [mul_le_mul hcut_ge hx (by positivity) (by positivity)]
    rw [show (2 / lam ^ 2) * log M / M = M * log M / ((lam ^ 2 * (M : ℝ) ^ 2) / 2) by
      field_simp [hlam_pos.ne', hMpos.ne']]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hcx
  have h3 : 1 / cut ≤ (2 / lam) * log M / M := by
    have h3a : 1 / cut ≤ 2 / (lam * M) := by
      rw [div_le_div_iff₀ hcut_pos (by positivity)]; linarith
    have h3b : 2 / (lam * M) ≤ (2 / lam) * log M / M := by
      rw [show (2 / lam) * log M / M = 2 * log M / (lam * M) by field_simp [hlam_pos.ne', hMpos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact h3a.trans h3b
  have hsum : (2 / lam ^ 2) * log M / M + (2 / lam) * log M / M =
      (2 * (1 + lam) / lam ^ 2) * log M / M := by
    field_simp [hlam_pos.ne', hMpos.ne']
  linarith

/-- Supercritical uniform error bound (both odd and even `M`):
for every fixed `λ > λ_*`, there exist `C > 0` and `M₀ : ℕ` such that for ALL `M ≥ M₀` and
ALL `x ≥ λ M`, `partition ≠ 0` and
`‖rightInsertion coupling π 1 (M + 1) x - (-√(1 + (M / x)²))‖ ≤ C * log M / M`. -/
theorem rightInsertion_supercritical_bound {lam : ℝ} (hlam : lambdaStar < lam) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ x ≥ lam * M,
      partition coupling π (M + 1) x 1 ≠ 0 ∧
        ‖rightInsertion coupling π 1 (M + 1) x - ((-(√(1 + ((M : ℝ) / x) ^ 2) : ℝ) : ℂ))‖ ≤
          C * log M / M := by
  have hlam_pos : 0 < lam := lambdaStar_pos.trans hlam
  have hPhi_pos : 0 < Phi lam := Phi_pos_of_gt_lambdaStar hlam
  obtain ⟨c, hc_pos, M₁, hH_lo⟩ := H_supercritical_lower hlam
  -- Exponential growth `c / √M * exp (M * Phi lam) ≥ max 2 M` eventually
  have hexp_large : ∀ᶠ M : ℕ in atTop,
      2 * (M : ℝ) ≤ c / √(M : ℝ) * Real.exp ((M : ℝ) * Phi lam) := by
    have ht : Tendsto (fun M : ℕ => (M : ℝ) ^ (3 / 2 : ℝ) / Real.exp ((M : ℝ) * Phi lam))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => t ^ (3 / 2 : ℝ) / Real.exp t) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using
          (isLittleO_rpow_exp_atTop (3 / 2 : ℝ)).tendsto_div_nhds_zero
      have h2 := h1.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hPhi_pos)
      have h3 := h2.div_const (Phi lam ^ (3 / 2 : ℝ))
      rw [zero_div] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      dsimp only [Function.comp_apply]
      rw [Real.mul_rpow hMp.le hPhi_pos.le, div_div, mul_comm (Real.exp _), ← div_div,
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hPhi_pos _).ne']
    filter_upwards [eventually_ge_atTop 1,
      ht.eventually (gt_mem_nhds (div_pos hc_pos two_pos))] with M hM hlt
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rw [div_lt_div_iff₀ (Real.exp_pos _) two_pos] at hlt
    have hrpow : (M : ℝ) * √(M : ℝ) = (M : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hMp.le (by norm_num)]
      norm_num
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hMp)]
    nlinarith [hrpow]
  -- Also `log M ≤ (lam / 2) * M` and `M ^ (3/2) ≥ 2` eventually
  have hlog_small : ∀ᶠ M : ℕ in atTop, log (M : ℝ) ≤ lam / 2 * (M : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      log_div_nat_tendsto_zero.eventually (gt_mem_nhds (half_pos hlam_pos))] with M hM hlt
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    exact ((div_lt_iff₀ hMp).mp hlt).le
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hexp_large.and (hlog_small.and (eventually_ge_atTop 3)))
  set M₀ := max M₁ M₂
  set B_phi := PhiDeriv (lam / 4)
  have hB_pos : 0 < B_phi := lt_trans (by norm_num) (PhiDeriv_gt_two (by positivity))
  -- Explicit constant `C`
  set C : ℝ := 1 + 2 * (1 + lam) / lam ^ 2 + 2 * B_phi + 2 * B_phi
  refine ⟨C, by positivity, M₀, fun M hM x hx => ?_⟩
  have hM1_le : M₁ ≤ M := le_trans (le_max_left _ _) hM
  have hM2_le : M₂ ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨hH_big, hlog_le, hM3⟩ := hM₂ M hM2_le
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hMge3 : (3 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM3
  have hlog_ge1 : 1 ≤ log (M : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he.le.trans hMge3)
  have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos hlam_pos hMpos) hx
  have hH_ge : 2 * (M : ℝ) ≤ H M x := hH_big.trans (hH_lo M hM1_le x hx)
  have hH_ge2 : 2 ≤ H M x := by linarith
  -- Hence `|G M x| ≥ H M x - 1 ≥ H M x / 2 ≥ M > 0`
  have hG_abs : H M x / 2 ≤ |G M x| := by
    rw [G_eq_one_add_H]
    rcases neg_one_pow_eq_or ℝ M with h | h <;> rw [h]
    · rw [one_mul, abs_of_pos (by linarith)]; linarith
    · rw [neg_one_mul, abs_of_neg (by linarith)]; linarith
  have hG_ne : G M x ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hG_abs; linarith
  have hD_ne : D M x ≠ 0 := by
    intro h0; exact hG_ne (by simp [G, h0])
  refine ⟨by rw [partition_pi]; exact Complex.ofReal_ne_zero.mpr hD_ne, ?_⟩
  -- Rewrite the norm difference using `rightInsertion_eq_one_sub`
  rw [rightInsertion_eq_one_sub M hx_pos hD_ne]
  have htarget : 1 - PhiDeriv (x / M) = -√(1 + ((M : ℝ) / x) ^ 2) := by
    rw [PhiDeriv_eq_one_add_sqrt_inv (div_pos hx_pos hMpos), inv_div]; ring
  have hdecomp : (1 - (-1 : ℝ) ^ M * (h M x / G M x)) - (-√(1 + ((M : ℝ) / x) ^ 2)) =
      (PhiDeriv (x / M) - h M x / H M x) + h M x / (H M x * G M x) := by
    rw [← htarget, G_eq_one_add_H]
    have hHne : H M x ≠ 0 := by linarith
    have hGne' : 1 + (-1 : ℝ) ^ M * H M x ≠ 0 := by rwa [← G_eq_one_add_H]
    rcases neg_one_pow_eq_or ℝ M with hsgn | hsgn
    · rw [hsgn] at hGne' ⊢
      have hG1 : 1 + H M x ≠ 0 := by linarith
      field_simp [hHne, hG1]; ring
    · rw [hsgn] at hGne' ⊢
      have hG1 : 1 - H M x ≠ 0 := by linarith
      rw [show (1 : ℝ) + -1 * H M x = 1 - H M x by ring]
      field_simp [hHne, hG1]; ring
  rw [← Complex.ofReal_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hdecomp]
  -- Bound `h M x / H M x` from below and above via `H_lt_h_div` and `H_gt_of_cut` with `cut = x - log M`
  have hratio_lo : PhiDeriv (x / M) - 1 / (2 * (M : ℝ)) < h M x / H M x := by
    have h1 := H_lt_h_div hM1 hx_pos
    have hκ : 0 < PhiDeriv (x / M) - 1 / (2 * (M : ℝ)) := lt_trans (by norm_num) (PhiDeriv_sub_half_pos hM1 hx_pos)
    rw [lt_div_iff₀ hκ] at h1
    rwa [lt_div_iff₀ (H_pos M hx_pos), mul_comm]
  set cut := x - log M
  have hcut_ge_half : x / 2 ≤ cut := by dsimp [cut]; linarith
  have hcut_pos : 0 < cut := lt_of_lt_of_le (half_pos hx_pos) hcut_ge_half
  have hcut_lt : cut < x := by dsimp [cut]; linarith
  have hHcut := H_gt_of_cut hM1 hcut_pos hcut_lt
  have hexp_cut : 1 - (M : ℝ) ^ (-3 / 2 : ℝ) ≤
      1 - Real.exp (-(PhiDeriv (x / M) - 1 / (2 * (M : ℝ))) * (x - cut)) := by
    have h1 := PhiDeriv_sub_half_pos hM1 hx_pos
    have h2 : x - cut = log M := by dsimp [cut]; ring
    rw [h2]
    have h3 : -(PhiDeriv (x / M) - 1 / (2 * (M : ℝ))) * log M ≤ (-3 / 2) * log M := by nlinarith
    have h4 : Real.exp ((-3 / 2 : ℝ) * log M) = (M : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hMpos, mul_comm]
    linarith [Real.exp_le_exp.mpr h3]
  have hMrpow : (M : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 / (M : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one (M : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h1m_ge_half : (1 / 2 : ℝ) ≤ 1 - (M : ℝ) ^ (-3 / 2 : ℝ) := by
    have : 1 / (M : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left one_pos.le (by norm_num) hMge3
    linarith
  have hPhiDeriv_cut_le : PhiDeriv (cut / ((M : ℝ) + 1)) ≤ B_phi := by
    have hle_arg : lam / 4 ≤ cut / ((M : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
      nlinarith
    exact PhiDeriv_strictAntiOn.antitoneOn (div_pos hlam_pos (by norm_num : (0 : ℝ) < 4))
      (div_pos hcut_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1)) hle_arg
  have hratio_hi : h M x / H M x < PhiDeriv (cut / ((M : ℝ) + 1)) / (1 - (M : ℝ) ^ (-3 / 2 : ℝ)) := by
    have hpos_num : 0 < 1 - (M : ℝ) ^ (-3 / 2 : ℝ) := by linarith
    have hpos_den : 0 < PhiDeriv (cut / ((M : ℝ) + 1)) :=
      lt_trans (by norm_num) (PhiDeriv_gt_two (div_pos hcut_pos (by positivity)))
    have h1 : (1 - (M : ℝ) ^ (-3 / 2 : ℝ)) / PhiDeriv (cut / ((M : ℝ) + 1)) * h M x < H M x :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hexp_cut hpos_den.le) (h_pos M hx_pos).le) hHcut
    rw [div_lt_div_iff₀ (H_pos M hx_pos) hpos_num]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos_den] at h1
    linarith
  -- Bound `PhiDeriv (cut / (M + 1)) - PhiDeriv (x / M) ≤ 2 * (1 + lam) / lam^2 * log M / M`
  have hPhiDeriv_diff : PhiDeriv (cut / ((M : ℝ) + 1)) - PhiDeriv (x / M) ≤
      (2 * (1 + lam) / lam ^ 2) * log M / M :=
    supercritical_PhiDeriv_diff hlam_pos hM1 hx hlog_ge1 hlog_le
  -- Bound the denominator distortion `PhiDeriv(cut/(M+1)) / (1 - M^(-3/2)) - PhiDeriv(cut/(M+1)) ≤ 2 * B_phi * log M / M`
  have hden_err : PhiDeriv (cut / ((M : ℝ) + 1)) / (1 - (M : ℝ) ^ (-3 / 2 : ℝ)) -
      PhiDeriv (cut / ((M : ℝ) + 1)) ≤ 2 * B_phi * log M / M := by
    have hpos_num : 0 < 1 - (M : ℝ) ^ (-3 / 2 : ℝ) := by linarith
    have heq : PhiDeriv (cut / ((M : ℝ) + 1)) / (1 - (M : ℝ) ^ (-3 / 2 : ℝ)) - PhiDeriv (cut / ((M : ℝ) + 1)) =
        PhiDeriv (cut / ((M : ℝ) + 1)) * (M : ℝ) ^ (-3 / 2 : ℝ) / (1 - (M : ℝ) ^ (-3 / 2 : ℝ)) := by
      rw [sub_eq_iff_eq_add, div_eq_iff hpos_num.ne', add_mul, div_mul_cancel₀ _ hpos_num.ne']
      ring
    rw [heq]
    have h1 : PhiDeriv (cut / ((M : ℝ) + 1)) * (M : ℝ) ^ (-3 / 2 : ℝ) / (1 - (M : ℝ) ^ (-3 / 2 : ℝ)) ≤
        B_phi * (1 / M) / (1 / 2) := by
      have hnum : PhiDeriv (cut / ((M : ℝ) + 1)) * (M : ℝ) ^ (-3 / 2 : ℝ) ≤ B_phi * (1 / M) :=
        mul_le_mul hPhiDeriv_cut_le hMrpow (by positivity) hB_pos.le
      exact (div_le_div_of_nonneg_right hnum hpos_num.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) h1m_ge_half)
    have h2 : B_phi * (1 / M) / (1 / 2) ≤ 2 * B_phi * log M / M := by
      rw [show B_phi * (1 / M) / (1 / 2) = 2 * B_phi * 1 / M by ring]
      exact div_le_div_of_nonneg_right (by nlinarith) hMpos.le
    exact h1.trans h2
  -- Term 1 bound: `|PhiDeriv (x / M) - h M x / H M x| ≤ (1 + 2*(1+lam)/lam^2 + 2*B_phi) * log M / M`
  have hterm1 : |PhiDeriv (x / M) - h M x / H M x| ≤
      (1 + 2 * (1 + lam) / lam ^ 2 + 2 * B_phi) * log M / M := by
    have hsplit : (1 + 2 * (1 + lam) / lam ^ 2 + 2 * B_phi) * log M / M =
        log M / M + (2 * (1 + lam) / lam ^ 2) * log M / M + 2 * B_phi * log M / M := by ring
    rw [hsplit, abs_le]
    have hlogM_nonneg : 0 ≤ log M / (M : ℝ) := div_nonneg (by linarith) hMpos.le
    constructor
    · linarith
    · have hhalf : 1 / (2 * (M : ℝ)) ≤ log M / (M : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos two_pos hMpos) hMpos]; nlinarith
      have h1 : 0 ≤ (2 * (1 + lam) / lam ^ 2) * log M / M :=
        div_nonneg (mul_nonneg (div_nonneg (by linarith) (sq_nonneg lam)) (by linarith)) hMpos.le
      have h2 : 0 ≤ 2 * B_phi * log M / M :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) hMpos.le
      linarith
  -- Term 2 bound: `|h M x / (H M x * G M x)| ≤ 2 * B_phi * log M / M`
  have hterm2 : |h M x / (H M x * G M x)| ≤ 2 * B_phi * log M / M := by
    rw [abs_div, abs_mul, abs_of_pos (h_pos M hx_pos), abs_of_pos (H_pos M hx_pos), ← div_div]
    have hratio_ub : h M x / H M x ≤ 2 * B_phi := by
      have h1 : PhiDeriv (cut / ((M : ℝ) + 1)) / (1 - (M : ℝ) ^ (-3 / 2 : ℝ)) ≤ B_phi / (1 / 2) :=
        (div_le_div_of_nonneg_right hPhiDeriv_cut_le (by linarith)).trans
          (div_le_div_of_nonneg_left hB_pos.le (by norm_num) h1m_ge_half)
      linarith
    have hG_ge_M : (M : ℝ) ≤ |G M x| := by linarith
    have h1 : h M x / H M x / |G M x| ≤ 2 * B_phi / M :=
      (div_le_div_of_nonneg_right hratio_ub (abs_nonneg _)).trans
        (div_le_div_of_nonneg_left (by linarith) hMpos hG_ge_M)
    have h2 : 2 * B_phi / M ≤ 2 * B_phi * log M / M :=
      div_le_div_of_nonneg_right (by nlinarith) hMpos.le
    exact h1.trans h2
  -- Combine via triangle inequality
  calc |(PhiDeriv (x / M) - h M x / H M x) + h M x / (H M x * G M x)|
      ≤ |PhiDeriv (x / M) - h M x / H M x| + |h M x / (H M x * G M x)| :=
        abs_add_le _ _
    _ ≤ (1 + 2 * (1 + lam) / lam ^ 2 + 2 * B_phi) * log M / M + 2 * B_phi * log M / M :=
        add_le_add hterm1 hterm2
    _ = C * log M / M := by dsimp [C]; ring

/-- Along any supercritical ray `x = λ M` (`λ > λ_*`), `rightInsertion` converges to
`-√(1 + λ⁻²) = 1 - Φ'(λ) < -1` (not `-1`), for both odd and even `M`. -/
theorem rightInsertion_ray_gt_critical {lam : ℝ} (hlam : lambdaStar < lam) :
    (∀ᶠ M : ℕ in atTop, partition coupling π (M + 1) (lam * M) 1 ≠ 0) ∧
      Tendsto (fun M : ℕ => rightInsertion coupling π 1 (M + 1) (lam * M)) atTop
        (𝓝 ((-(√(1 + lam⁻¹ ^ 2) : ℝ) : ℂ))) := by
  have hlam_pos : 0 < lam := lambdaStar_pos.trans hlam
  obtain ⟨C, hC_pos, M₀, hbound⟩ := rightInsertion_supercritical_bound hlam
  constructor
  · filter_upwards [eventually_ge_atTop M₀] with M hM
    exact (hbound M hM (lam * M) le_rfl).1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun M : ℕ => C * log M / (M : ℝ)) atTop (𝓝 0) := by
      have h := log_div_nat_tendsto_zero.const_mul C
      rw [mul_zero] at h
      refine h.congr fun M => by ring
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_ge_atTop (max M₀ 1)] with M hM
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hb := (hbound M (le_trans (le_max_left _ _) hM) (lam * M) le_rfl).2
    have hdiv : (M : ℝ) / (lam * (M : ℝ)) = lam⁻¹ := by field_simp [hMp.ne', hlam_pos.ne']
    rw [hdiv] at hb
    rwa [norm_norm]

/-! ## Section 7: `O(1)` transition scale around `a_M` (odd vs. even `M`) -/

lemma PhiDeriv_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt PhiDeriv y := by
  unfold PhiDeriv
  have h1 : ContinuousAt (fun t : ℝ => √(1 + t ^ 2)) y := by fun_prop
  exact continuousAt_const.add (h1.div continuousAt_id hy.ne')

/-- For any fixed `u : ℝ`, `(a_M + u) / M → λ_*`. -/
lemma a_add_div_M_tendsto (u : ℝ) :
    Tendsto (fun M : ℕ => (a M + u) / (M : ℝ)) atTop (𝓝 lambdaStar) := by
  have h := a_div_M_tendsto.add (tendsto_const_nhds (x := u).div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h
  refine h.congr fun M => by ring

/-- For any fixed `u : ℝ`, `h_M(a_M + u) / H_M(a_M + u) → c_*`. -/
lemma h_div_H_shift_tendsto (u : ℝ) :
    Tendsto (fun M : ℕ => h M (a M + u) / H M (a M + u)) atTop (𝓝 cStar) := by
  have hlim_arg := a_add_div_M_tendsto u
  have hlim_cut : Tendsto (fun M : ℕ => (a M + u - log M) / ((M : ℝ) + 1)) atTop (𝓝 lambdaStar) := by
    have h1 : Tendsto (fun M : ℕ => ((a M + u) / (M : ℝ) - log M / (M : ℝ)) *
        ((M : ℝ) / ((M : ℝ) + 1))) atTop (𝓝 lambdaStar) := by
      have hm : Tendsto (fun M : ℕ => (M : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun M : ℕ => (1 + 1 / (M : ℝ))⁻¹) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).inv₀
            (by norm_num)
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hMp]
      simpa using (hlim_arg.sub log_div_nat_tendsto_zero).mul hm
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hMp]
  have hlo : Tendsto (fun M : ℕ => PhiDeriv ((a M + u) / (M : ℝ)) - 1 / (2 * (M : ℝ)))
      atTop (𝓝 cStar) := by
    have h1 := (PhiDeriv_continuousAt lambdaStar_pos).tendsto.comp hlim_arg
    have h2 : Tendsto (fun M : ℕ => 1 / (2 * (M : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    simpa [cStar] using h1.sub h2
  have hhi : Tendsto (fun M : ℕ =>
      PhiDeriv ((a M + u - log M) / ((M : ℝ) + 1)) / (1 - (M : ℝ) ^ (-3 / 2 : ℝ))) atTop (𝓝 cStar) := by
    have h1 := (PhiDeriv_continuousAt lambdaStar_pos).tendsto.comp hlim_cut
    have h2 : Tendsto (fun M : ℕ => 1 - (M : ℝ) ^ (-3 / 2 : ℝ)) atTop (𝓝 1) := by
      have hr : Tendsto (fun M : ℕ => (M : ℝ) ^ (-3 / 2 : ℝ)) atTop (𝓝 0) := by
        have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)
        have h' : Tendsto (fun x : ℝ => x ^ (-3 / 2 : ℝ)) atTop (𝓝 0) := by
          simpa [neg_div] using h
        exact h'.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr
    have hdiv := h1.div h2 one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2,
      hlim_arg.eventually (lt_mem_nhds (half_lt_self lambdaStar_pos))] with M hM2 harg
    have hM1 : 1 ≤ M := by omega
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hx : 0 < a M + u := by
      have := (lt_div_iff₀ hMp).mp harg; linarith [mul_pos (half_pos lambdaStar_pos) hMp]
    have h1 := H_lt_h_div hM1 hx
    have hκ : 0 < PhiDeriv ((a M + u) / M) - 1 / (2 * (M : ℝ)) :=
      lt_trans (by norm_num) (PhiDeriv_sub_half_pos hM1 hx)
    rw [lt_div_iff₀ hκ] at h1
    exact ((lt_div_iff₀ (H_pos M hx)).mpr (by linarith)).le
  · filter_upwards [eventually_ge_atTop 3,
      hlim_cut.eventually (lt_mem_nhds (half_lt_self lambdaStar_pos)),
      hlim_arg.eventually (lt_mem_nhds (half_lt_self lambdaStar_pos))] with M hM3 hcut_arg harg
    have hM1 : 1 ≤ M := by omega
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
    have hx : 0 < a M + u := by
      have := (lt_div_iff₀ hMp).mp harg; linarith [mul_pos (half_pos lambdaStar_pos) hMp]
    have hcut_pos : 0 < a M + u - log M := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mp hcut_arg
      linarith [mul_pos (half_pos lambdaStar_pos) (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
    have hlogp : 0 < log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hHcut := H_gt_of_cut hM1 hcut_pos (by linarith : a M + u - log M < a M + u)
    have h1 := PhiDeriv_sub_half_pos hM1 hx
    have hsub_eq : (a M + u) - (a M + u - log M) = log M := by ring
    rw [hsub_eq] at hHcut
    have hexp : Real.exp (-(PhiDeriv ((a M + u) / M) - 1 / (2 * (M : ℝ))) * log M) ≤
        (M : ℝ) ^ (-3 / 2 : ℝ) := by
      have h3 : -(PhiDeriv ((a M + u) / M) - 1 / (2 * (M : ℝ))) * log M ≤ log M * (-3 / 2) := by nlinarith
      rw [Real.rpow_def_of_pos hMp]
      exact Real.exp_le_exp.mpr h3
    have hpos_num : 0 < 1 - (M : ℝ) ^ (-3 / 2 : ℝ) := by
      have hMr : (M : ℝ) ^ (-3 / 2 : ℝ) ≤ 1 / (M : ℝ) := by
        rw [one_div, ← Real.rpow_neg_one (M : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (by norm_num)
      have hM3' : (3 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM3
      have : 1 / (M : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left one_pos.le (by norm_num) hM3'
      linarith
    have hpos_den : 0 < PhiDeriv ((a M + u - log M) / ((M : ℝ) + 1)) :=
      lt_trans (by norm_num) (PhiDeriv_gt_two (div_pos hcut_pos (by positivity)))
    have h2 : (1 - (M : ℝ) ^ (-3 / 2 : ℝ)) / PhiDeriv ((a M + u - log M) / ((M : ℝ) + 1)) * h M (a M + u) <
        H M (a M + u) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) hpos_den.le) (h_pos M hx).le) hHcut
    rw [div_le_div_iff₀ (H_pos M hx) hpos_num]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos_den] at h2
    linarith

lemma h_at_a_tendsto : Tendsto (fun M : ℕ => h M (a M)) atTop (𝓝 cStar) := by
  refine (h_div_H_shift_tendsto 0).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  simp [H_a hM]

/-- Along the `O(1)` transition window `x = a_M + u`, `h_M(a_M + u) → c_* * exp (c_* * u)`. -/
lemma h_shift_tendsto (u : ℝ) :
    Tendsto (fun M : ℕ => h M (a M + u)) atTop (𝓝 (cStar * Real.exp (cStar * u))) := by
  -- Show `log (h M (a M + u)) - log (h M (a M)) → cStar * u` via MVT and `h_logDeriv_bounds`.
  have hlog_diff : Tendsto (fun M : ℕ => log (h M (a M + u)) - log (h M (a M)))
      atTop (𝓝 (cStar * u)) := by
    by_cases hu0 : u = 0
    · subst hu0; simp
    have hlo_arg : Tendsto (fun M : ℕ => (a M - |u|) / ((M : ℝ) + 1)) atTop (𝓝 lambdaStar) := by
      have h1 := a_add_div_M_tendsto (-|u|)
      have hm : Tendsto (fun M : ℕ => (M : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun M : ℕ => (1 + 1 / (M : ℝ))⁻¹) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).inv₀
            (by norm_num)
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hMp]
      have h2 := h1.mul hm
      rw [mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have hMp : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hMp]
      ring
    have hhi_arg := a_add_div_M_tendsto |u|
    -- Upper and lower squeeze functions for `log(h(a+u)) - log(h(a))`
    let f_min (M : ℕ) : ℝ := PhiDeriv ((a M + |u|) / (M : ℝ)) - 1 / (2 * (M : ℝ))
    let f_max (M : ℕ) : ℝ := PhiDeriv ((a M - |u|) / ((M : ℝ) + 1))
    have hf_min : Tendsto f_min atTop (𝓝 cStar) := by
      have h1 := (PhiDeriv_continuousAt lambdaStar_pos).tendsto.comp hhi_arg
      have h2 : Tendsto (fun M : ℕ => 1 / (2 * (M : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
      simpa [f_min, cStar] using h1.sub h2
    have hf_max : Tendsto f_max atTop (𝓝 cStar) :=
      (PhiDeriv_continuousAt lambdaStar_pos).tendsto.comp hlo_arg
    -- Handle `u > 0` and `u < 0` uniformly via `min (f_min M * u) (f_max M * u)` and `max`
    have hmin_lim : Tendsto (fun M : ℕ => min (f_min M * u) (f_max M * u)) atTop (𝓝 (cStar * u)) := by
      simpa using (hf_min.mul_const u).min (hf_max.mul_const u)
    have hmax_lim : Tendsto (fun M : ℕ => max (f_min M * u) (f_max M * u)) atTop (𝓝 (cStar * u)) := by
      simpa using (hf_min.mul_const u).max (hf_max.mul_const u)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_lim hmax_lim ?_ ?_
    all_goals
      filter_upwards [eventually_ge_atTop 1,
        hlo_arg.eventually (lt_mem_nhds (half_lt_self lambdaStar_pos))] with M hM harg_lo
      have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      have hlo_pos : 0 < a M - |u| := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)).mp harg_lo
        linarith [mul_pos (half_pos lambdaStar_pos) (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
      have h_mvt : ∃ c : ℝ, a M - |u| < c ∧ c < a M + |u| ∧
          log (h M (a M + u)) - log (h M (a M)) = (deriv (h M) c / h M c) * u := by
        rcases lt_or_gt_of_ne hu0 with hneg | hpos
        · have hab : a M + u < a M := by linarith
          have hcont : ContinuousOn (fun t => log (h M t)) (Icc (a M + u) (a M)) := fun t ht =>
            ((h_continuous M).continuousAt.log (h_pos M (by
              have : a M - |u| ≤ a M + u := by linarith [neg_abs_le u]
              linarith [ht.1])).ne').continuousWithinAt
          have hderiv : ∀ t ∈ Ioo (a M + u) (a M),
              HasDerivAt (fun s => log (h M s)) (deriv (h M) t / h M t) t := fun t ht => by
            have htpos : 0 < t := by linarith [neg_abs_le u, ht.1]
            have hd : HasDerivAt (h M) (deriv (h M) t) t := by
              have h1 := hasDerivAt_h hM htpos; rwa [h1.deriv]
            exact hd.log (h_pos M htpos).ne'
          obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t => log (h M t))
            (fun t => deriv (h M) t / h M t) hab hcont hderiv
          refine ⟨c, by linarith [neg_abs_le u, hc.1], by linarith [abs_pos.mpr hu0, hc.2], ?_⟩
          rw [eq_div_iff (sub_pos.mpr hab).ne'] at heq
          linarith
        · have hab : a M < a M + u := by linarith
          have hcont : ContinuousOn (fun t => log (h M t)) (Icc (a M) (a M + u)) := fun t ht =>
            ((h_continuous M).continuousAt.log (h_pos M (by linarith [a_pos hM, ht.1])).ne').continuousWithinAt
          have hderiv : ∀ t ∈ Ioo (a M) (a M + u),
              HasDerivAt (fun s => log (h M s)) (deriv (h M) t / h M t) t := fun t ht => by
            have htpos : 0 < t := by linarith [a_pos hM, ht.1]
            have hd : HasDerivAt (h M) (deriv (h M) t) t := by
              have h1 := hasDerivAt_h hM htpos; rwa [h1.deriv]
            exact hd.log (h_pos M htpos).ne'
          obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun t => log (h M t))
            (fun t => deriv (h M) t / h M t) hab hcont hderiv
          refine ⟨c, by linarith [abs_pos.mpr hu0, hc.1], by linarith [le_abs_self u, hc.2], ?_⟩
          rw [eq_div_iff (sub_pos.mpr hab).ne'] at heq
          linarith
      obtain ⟨c, hcl, hcu, heq⟩ := h_mvt
      have hcpos : 0 < c := hlo_pos.trans hcl
      have hb := h_logDeriv_bounds hM hcpos
      have hf1 : f_min M < deriv (h M) c / h M c := by
        have hanti : PhiDeriv ((a M + |u|) / M) < PhiDeriv (c / M) :=
          PhiDeriv_strictAntiOn (div_pos hcpos hMp) (div_pos (hcpos.trans hcu) hMp)
            (div_lt_div_of_pos_right hcu hMp)
        dsimp [f_min]; linarith [hb.1]
      have hf2 : deriv (h M) c / h M c < f_max M := by
        have hM1p : (0 : ℝ) < (M : ℝ) + 1 := by positivity
        have hanti : PhiDeriv (c / ((M : ℝ) + 1)) < PhiDeriv ((a M - |u|) / ((M : ℝ) + 1)) :=
          PhiDeriv_strictAntiOn (div_pos hlo_pos hM1p) (div_pos hcpos hM1p)
            (div_lt_div_of_pos_right hcl hM1p)
        dsimp [f_max]; linarith [hb.2]
      rw [heq]
      rcases lt_or_gt_of_ne hu0 with hneg | hpos
      · have h1 : f_max M * u < deriv (h M) c / h M c * u := mul_lt_mul_of_neg_right hf2 hneg
        have h2 : deriv (h M) c / h M c * u < f_min M * u := mul_lt_mul_of_neg_right hf1 hneg
        first | exact le_trans (min_le_right _ _) h1.le | exact le_trans h2.le (le_max_left _ _)
      · have h1 : f_min M * u < deriv (h M) c / h M c * u := mul_lt_mul_of_pos_right hf1 hpos
        have h2 : deriv (h M) c / h M c * u < f_max M * u := mul_lt_mul_of_pos_right hf2 hpos
        first | exact le_trans (min_le_left _ _) h1.le | exact le_trans h2.le (le_max_right _ _)
  -- Exponentiate and multiply by `h M (a M) → cStar`
  have hratio : Tendsto (fun M : ℕ => h M (a M + u) / h M (a M)) atTop (𝓝 (Real.exp (cStar * u))) := by
    have hexp := (Real.continuous_exp.tendsto _).comp hlog_diff
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1,
      (a_add_div_M_tendsto u).eventually (lt_mem_nhds (half_lt_self lambdaStar_pos))] with M hM harg
    have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hx : 0 < a M + u := by
      have := (lt_div_iff₀ hMp).mp harg; linarith [mul_pos (half_pos lambdaStar_pos) hMp]
    dsimp only [Function.comp_apply]
    rw [Real.exp_sub, Real.exp_log (h_pos M hx), Real.exp_log (h_pos M (a_pos hM))]
  have hprod := h_at_a_tendsto.mul hratio
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  exact mul_div_cancel₀ _ (h_pos M (a_pos hM)).ne'

/-- Along the `O(1)` transition window `x = a_M + u`, `H_M(a_M + u) → exp (c_* * u)`. -/
lemma H_shift_tendsto (u : ℝ) :
    Tendsto (fun M : ℕ => H M (a M + u)) atTop (𝓝 (Real.exp (cStar * u))) := by
  have hdiv := (h_shift_tendsto u).div (h_div_H_shift_tendsto u) cStar_pos.ne'
  rw [mul_div_cancel_left₀ _ cStar_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (a_add_div_M_tendsto u).eventually (lt_mem_nhds (half_lt_self lambdaStar_pos))] with M hM harg
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hx : 0 < a M + u := by
    have := (lt_div_iff₀ hMp).mp harg; linarith [mul_pos (half_pos lambdaStar_pos) hMp]
  dsimp only [Pi.div_apply]
  field_simp [(h_pos M hx).ne', (H_pos M hx).ne']

/-- **Odd-`M` transition scaling limit:**
At `u = 0`, `a_M` is an exact zero of `partition` (`odd_zero_at_a`).
For every fixed `u ≠ 0`, eventually `0 < a_M + u`, `partition ≠ 0` (genuine finite ratio), and
`rightInsertion coupling π 1 (2k + 2) (a (2k + 1) + u) → 1 + c_* e^{c_* u} / (1 - e^{c_* u})`. -/
theorem rightInsertion_transition_odd {u : ℝ} (hu : u ≠ 0) :
    (∀ᶠ k : ℕ in atTop, 0 < a (2 * k + 1) + u ∧
      partition coupling π (2 * k + 2) (a (2 * k + 1) + u) 1 ≠ 0) ∧
    Tendsto (fun k : ℕ => rightInsertion coupling π 1 (2 * k + 2) (a (2 * k + 1) + u)) atTop
      (𝓝 (((1 + cStar * Real.exp (cStar * u) / (1 - Real.exp (cStar * u)) : ℝ) : ℂ))) := by
  have hodd_tendsto : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have hev_pos : ∀ᶠ k : ℕ in atTop, 0 < a (2 * k + 1) + u := by
    filter_upwards [((a_add_div_M_tendsto u).comp hodd_tendsto).eventually
      (lt_mem_nhds (half_lt_self lambdaStar_pos))] with k harg
    have hMp : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
    have := (lt_div_iff₀ hMp).mp harg
    linarith [mul_pos (half_pos lambdaStar_pos) hMp]
  constructor
  · filter_upwards [hev_pos] with k hk
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    exact ⟨hk, (odd_ne_zero_of_ne_a hodd hk (fun h => hu (by linarith))).2⟩
  · have hh := (h_shift_tendsto u).comp hodd_tendsto
    have hH := (H_shift_tendsto u).comp hodd_tendsto
    have hden_ne : 1 - Real.exp (cStar * u) ≠ 0 := by
      intro h0
      have h1 : Real.exp (cStar * u) = 1 := by linarith
      have h2 : cStar * u = 0 := by rwa [Real.exp_eq_one_iff] at h1
      exact hu ((mul_eq_zero.mp h2).resolve_left cStar_pos.ne')
    have hreal : Tendsto (fun k : ℕ => 1 + h (2 * k + 1) (a (2 * k + 1) + u) /
        (1 - H (2 * k + 1) (a (2 * k + 1) + u))) atTop
        (𝓝 (1 + cStar * Real.exp (cStar * u) / (1 - Real.exp (cStar * u)))) :=
      tendsto_const_nhds.add (hh.div (tendsto_const_nhds.sub hH) hden_ne)
    have hC := (Complex.continuous_ofReal.tendsto _).comp hreal
    refine hC.congr' ?_
    filter_upwards [hev_pos] with k hk
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hD := (odd_ne_zero_of_ne_a hodd hk (fun h => hu (by linarith))).1
    dsimp only [Function.comp_apply]
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, rightInsertion_eq_one_sub (2 * k + 1) hk hD,
      G_eq_one_add_H, hodd.neg_one_pow]
    congr 1; ring

/-- **Even-`M` transition scaling limit:**
For every fixed `u : ℝ`, eventually `0 < a_M + u`, `partition ≠ 0` everywhere (no zeros), and
`rightInsertion coupling π 1 (2k + 3) (a (2k + 2) + u) → 1 - c_* e^{c_* u} / (1 + e^{c_* u})`. -/
theorem rightInsertion_transition_even (u : ℝ) :
    (∀ᶠ k : ℕ in atTop, 0 < a (2 * k + 2) + u ∧
      partition coupling π (2 * k + 3) (a (2 * k + 2) + u) 1 ≠ 0) ∧
    Tendsto (fun k : ℕ => rightInsertion coupling π 1 (2 * k + 3) (a (2 * k + 2) + u)) atTop
      (𝓝 (((1 - cStar * Real.exp (cStar * u) / (1 + Real.exp (cStar * u)) : ℝ) : ℂ))) := by
  have heven_tendsto : Tendsto (fun k : ℕ => 2 * k + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have hev_pos : ∀ᶠ k : ℕ in atTop, 0 < a (2 * k + 2) + u := by
    filter_upwards [((a_add_div_M_tendsto u).comp heven_tendsto).eventually
      (lt_mem_nhds (half_lt_self lambdaStar_pos))] with k harg
    have hMp : (0 : ℝ) < (2 * k + 2 : ℕ) := by positivity
    have := (lt_div_iff₀ hMp).mp harg
    linarith [mul_pos (half_pos lambdaStar_pos) hMp]
  constructor
  · filter_upwards [hev_pos] with k hk
    have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    exact ⟨hk, (even_ne_zero hev hk).2⟩
  · have hh := (h_shift_tendsto u).comp heven_tendsto
    have hH := (H_shift_tendsto u).comp heven_tendsto
    have hden_ne : 1 + Real.exp (cStar * u) ≠ 0 := by positivity
    have hreal : Tendsto (fun k : ℕ => 1 - h (2 * k + 2) (a (2 * k + 2) + u) /
        (1 + H (2 * k + 2) (a (2 * k + 2) + u))) atTop
        (𝓝 (1 - cStar * Real.exp (cStar * u) / (1 + Real.exp (cStar * u)))) :=
      tendsto_const_nhds.sub (hh.div (tendsto_const_nhds.add hH) hden_ne)
    have hC := (Complex.continuous_ofReal.tendsto _).comp hreal
    refine hC.congr' ?_
    filter_upwards [hev_pos] with k hk
    have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    have hD := (even_ne_zero hev hk).1
    dsimp only [Function.comp_apply]
    rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, rightInsertion_eq_one_sub (2 * k + 2) hk hD.ne',
      G_eq_one_add_H, hev.neg_one_pow]
    congr 1; ring

end

/-! ## Section 8: Provenance record -/

/-- Source-linked provenance record for the `T001-69` asymptotic zero location, ray
classification, uniform error bounds, and `O(1)` transition scaling analysis promoted from
`ANOM-001-10` (`Ai:2022htq#EQ-02`, `#EQ-03`, `#LIMIT-03`). -/
def movingZerosAsymptotics_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_69.rightInsertion_transition_odd"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 120
    lineEnd := 160
    latexLabel := some "eq:finalcorrelators"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01", "Ai:2022htq#ASSUMP-02"]
  validityLimits := ["Ai:2022htq#LIMIT-01", "Ai:2022htq#LIMIT-03"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_69
