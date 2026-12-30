/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_183

/-!
# Independent Adversarial Audit Witness for `T001-183` (`R001-183`)

Certifies `LeanHEP/Topics/StrongCP/Extensions/T001_183.lean` (`Ai:2024cnp#EQ-01`, `#EQ-02`,
`#EQ-07`, `#CLAIM-03`) via concrete non-vacuity and boundary-case witnesses:

1. **Non-vacuity of `PowerWellPartition` with asymmetric equal-order wells (`asymQuadWell`):**
   Constructs `asymQuadWell x = min (36 * dist x 0 ^ 2) (9 * dist x halfPeriod ^ 2)` and a concrete
   4-arc partition `asymQuadWellPartition : PowerWellPartition asymQuadWell 4` with cuts
   `0, 1/6, 1/2, 5/6, 1`, equal exponent `2`, and unequal quadratic factor coefficients `36` vs.
   `9` (second-derivative curvatures `72` vs. `18` in turns). Proves via
   `PowerWellPartition.fixedRatio_limit` that the `q = 0` and odd `q = 1` Fourier denominators are
   eventually nonzero as `V → ∞` (unlike symmetric `twoWellEnergy`, where every odd mode vanishes
   identically) and that `fixedRatio` for `g = fourier 1` has strictly distinct large-volume limits
   (`-1/3` at `q = 0` vs. `-3` at `q = 1`), and via `PowerWellPartition.sharpRatio_limit` that at
   `K = 1, t = thirdTurn` (where `sharpKernel` vanishes at `0` but equals `2 ≠ 0` at `halfPeriod`)
   `sharpSum` is eventually nonzero and `sharpRatio` for `g = fourier 1` converges to `-1` as
   `V → ∞`.
2. **Non-vacuity of `PowerWellPartition` with mixed-order wells (`mixedPowerWell`):**
   Constructs `mixedPowerWell x = min (16 * dist x 0 ^ 2) (4 * dist x halfPeriod)` and a concrete
   4-arc partition `mixedPowerWellPartition : PowerWellPartition mixedPowerWell 4` with cuts
   `0, 1/4, 1/2, 3/4, 1`, quadratic minimum (`p = 2`) at `0`, and linear cusp (`p = 1`) at
   `halfPeriod`. Proves `mixedPowerWell 0 = 0` and `mixedPowerWell halfPeriod = 0` (global minima
   since `mixedPowerWell ≥ 0` by definition and `mixedPowerWellPartition.profile` with `level = 0`),
   yet for every continuous `g : Circle → ℂ` and every `q : ℤ`,
   `PowerWellPartition.fixedRatio_limit` at `P = 2` yields eventually nonzero Fourier denominators
   and `fixedRatio V mixedPowerWell g q → g 0` as `V → ∞` (suppressing the `p = 1` cusp).
3. **Boundary-case and guard-necessity checks:**
   - `powerWellPartition_zero_empty`: `IsEmpty (PowerWellPartition f 0)` for every `f : Circle → ℝ`.
   - `exceptional_cutoffs_infinite_thirdTurn`: `∀ m : ℕ, sharpKernel (3 * m + 1) thirdTurn 0 = 0`,
     confirming infinitely many cutoffs violate `hreg` at `thirdTurn`.
   - `boundary_guards_witness`: verifies `fullSusceptibility 0 (gasDensity 1) 0 = 0` (Lean's
     `0 / 0 = 0` at a removable singularity whose punctured limit for `V ≠ 0` is `2`) vs.
     `fullSusceptibility 1 (gasDensity 1) 0 = 2`, and that at negative activity `κ = -1` (where
     `gasDensity (-1)` has its unique global minimum at `halfPeriod`, proved internally)
     `fixedRatio V (gasDensity (-1)) (fourier 1) 0 → -1 ≠ 1` as `V → ∞`.

Signed-By: `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.StrongCP.Audits.R001_183

open LeanHEP.Topics.StrongCP.Extensions.T001_183
open Filter Set Topology

noncomputable section

/-! ### Helper distance formulas on `Circle = AddCircle (1 : ℝ)` -/

lemma circle_dist_zero_of_mem_Icc_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    dist (t : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) = t := by
  rw [dist_zero_right,
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
      (by rw [abs_of_nonneg ht0, abs_one]; linarith),
    abs_of_nonneg ht0]

lemma circle_dist_zero_of_mem_half_one {t : ℝ} (ht0 : 1 / 2 ≤ t) (ht1 : t ≤ 1) :
    dist (t : AddCircle (1 : ℝ)) (0 : AddCircle (1 : ℝ)) = 1 - t := by
  have hcoe : (t : AddCircle (1 : ℝ)) = ((t - 1 : ℝ) : AddCircle (1 : ℝ)) := by
    have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period (1 : ℝ)
    calc (t : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) - 0 := (sub_zero _).symm
      _ = (t : AddCircle (1 : ℝ)) - ((1 : ℝ) : AddCircle (1 : ℝ)) := by rw [h1]
      _ = ((t - 1 : ℝ) : AddCircle (1 : ℝ)) := (QuotientAddGroup.mk_sub _ t (1 : ℝ)).symm
  rw [hcoe, dist_zero_right,
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
      (by rw [abs_of_nonpos (by linarith), abs_one]; linarith),
    abs_of_nonpos (by linarith)]
  ring

lemma circle_dist_halfPeriod_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    dist (t : AddCircle (1 : ℝ)) halfPeriod = |t - 1 / 2| := by
  rw [dist_eq_norm, halfPeriod, ← QuotientAddGroup.mk_sub,
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
      (by rw [abs_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩)]

/-! ### 1. Concrete asymmetric quadratic two-well `PowerWellPartition` -/

/-- Continuous circle energy with two quadratic global minima (`= 0`) of unequal curvature:
`36 t²` near `0` and `9 (t - 1/2)²` near `halfPeriod`. -/
def asymQuadWell (x : AddCircle (1 : ℝ)) : ℝ :=
  min (36 * dist x 0 ^ 2) (9 * dist x halfPeriod ^ 2)

lemma continuous_asymQuadWell : Continuous asymQuadWell :=
  (continuous_const.mul ((continuous_id.dist continuous_const).pow 2)).min
    (continuous_const.mul ((continuous_id.dist continuous_const).pow 2))

/-- Cut sequence `0 < 1/6 < 1/2 < 5/6 < 1` for `asymQuadWell`. -/
def asymQuadCut : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 6
  | 2 => 1 / 2
  | 3 => 5 / 6
  | _ => 1

/-- Concrete 4-arc `PowerWellPartition` witnessing non-vacuity of `PowerWellPartition` with equal
exponent `2` and unequal quadratic factor coefficients `36` (at `0`, curvature `72` in turns) and
`9` (at `halfPeriod`, curvature `18` in turns). -/
def asymQuadWellPartition : PowerWellPartition asymQuadWell 4 where
  cut := asymQuadCut
  period := by norm_num [asymQuadCut]
  increasing := by
    intro i; fin_cases i <;> norm_num [asymQuadCut]
  fromRight := fun i =>
    match i with
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => true
  exponent := fun _ => 2
  exponent_pos := fun _ => by norm_num
  factor := fun i _ =>
    match i with
    | ⟨0, _⟩ => 36
    | ⟨1, _⟩ => 9
    | ⟨2, _⟩ => 9
    | ⟨3, _⟩ => 36
  continuous_factor := fun i => by fin_cases i <;> exact continuous_const
  factor_pos := fun i _ _ => by fin_cases i <;> norm_num
  level := 0
  profile := by
    intro i x hx
    fin_cases i
    · simp only [asymQuadCut, powerArcPoint, zero_add, sub_zero, ↓reduceIte,
        Bool.false_eq_true, Real.rpow_two, asymQuadWell] at hx ⊢
      rw [circle_dist_zero_of_mem_Icc_half hx.1 (by linarith [hx.2]),
        circle_dist_halfPeriod_of_mem_Icc hx.1 (by linarith [hx.2]),
        abs_of_nonpos (by linarith [hx.2])]
      exact min_eq_left (by nlinarith [hx.1, hx.2])
    · simp only [asymQuadCut, powerArcPoint, sub_zero, ↓reduceIte, Real.rpow_two,
        asymQuadWell] at hx ⊢
      have ht0 : (0 : ℝ) ≤ 1 / 2 - x := by linarith [hx.2]
      have ht1 : (1 / 2 - x : ℝ) ≤ 1 / 2 := by linarith [hx.1]
      rw [circle_dist_zero_of_mem_Icc_half ht0 ht1,
        circle_dist_halfPeriod_of_mem_Icc ht0 (by linarith),
        show (1 / 2 - x : ℝ) - 1 / 2 = -x by ring, abs_neg, abs_of_nonneg hx.1]
      exact min_eq_right (by nlinarith [hx.1, hx.2])
    · simp only [asymQuadCut, powerArcPoint, sub_zero, ↓reduceIte, Bool.false_eq_true,
        Real.rpow_two, asymQuadWell] at hx ⊢
      have ht0 : (1 / 2 : ℝ) ≤ 1 / 2 + x := by linarith [hx.1]
      have ht1 : (1 / 2 + x : ℝ) ≤ 1 := by linarith [hx.2]
      rw [circle_dist_zero_of_mem_half_one ht0 ht1,
        circle_dist_halfPeriod_of_mem_Icc (by linarith) ht1,
        show (1 / 2 + x : ℝ) - 1 / 2 = x by ring, abs_of_nonneg hx.1]
      exact min_eq_right (by nlinarith [hx.1, hx.2])
    · simp only [asymQuadCut, powerArcPoint, sub_zero, ↓reduceIte, Real.rpow_two,
        asymQuadWell] at hx ⊢
      have ht0 : (1 / 2 : ℝ) ≤ 1 - x := by linarith [hx.2]
      have ht1 : (1 - x : ℝ) ≤ 1 := by linarith [hx.1]
      rw [circle_dist_zero_of_mem_half_one ht0 ht1,
        circle_dist_halfPeriod_of_mem_Icc (by linarith) ht1,
        show (1 - x : ℝ) - 1 / 2 = 1 / 2 - x by ring, abs_of_nonneg (by linarith [hx.2]),
        show (1 : ℝ) - (1 - x) = x by ring]
      exact min_eq_left (by nlinarith [hx.1, hx.2])

lemma asymQuadWellPartition_leading (u : AddCircle (1 : ℝ) → ℂ) :
    asymQuadWellPartition.leading 2 u =
      ((Real.Gamma (1 / 2 + 1) / 3 : ℝ) : ℂ) * (u 0 + 2 * u halfPeriod) := by
  have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period (1 : ℝ)
  have h36 : (36 : ℝ) ^ (-1 / (2 : ℝ)) = 1 / 6 := by
    have hsq : (36 : ℝ) = (6 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have h9 : (9 : ℝ) ^ (-1 / (2 : ℝ)) = 1 / 3 := by
    have hsq : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  simp only [PowerWellPartition.leading, Fin.sum_univ_four, asymQuadWellPartition,
    PowerWellPartition.point, powerArcPoint, asymQuadCut, ↓reduceIte, Bool.false_eq_true,
    add_zero, sub_zero, h1, Complex.real_smul, powerWellWeight, h36, h9]
  change (((1 / 6 * Real.Gamma (1 / 2 + 1) : ℝ) : ℂ) * u 0 +
      ((1 / 3 * Real.Gamma (1 / 2 + 1) : ℝ) : ℂ) * u halfPeriod) +
      ((1 / 3 * Real.Gamma (1 / 2 + 1) : ℝ) : ℂ) * u halfPeriod +
      ((1 / 6 * Real.Gamma (1 / 2 + 1) : ℝ) : ℂ) * u 0 = _
  push_cast
  ring

/-- Non-vacuity witness for `PowerWellPartition.fixedRatio_limit`: on `asymQuadWell`, both
`q = 0` and `q = 1` have eventually nonzero Fourier denominators, and `fixedRatio` for `fourier 1`
converges to strictly distinct `q`-dependent limits `-1/3` (at `q = 0`) vs. `-3` (at `q = 1`). -/
theorem asymQuadWell_fixedRatio_q_dependent :
    ((∀ᶠ V : ℝ in atTop, fourierCoeff (weighted V asymQuadWell (fun _ => 1)) 0 ≠ 0) ∧
      Tendsto (fun V => fixedRatio V asymQuadWell (fourier 1) 0) atTop (𝓝 (-(1 / 3 : ℂ)))) ∧
    ((∀ᶠ V : ℝ in atTop, fourierCoeff (weighted V asymQuadWell (fun _ => 1)) 1 ≠ 0) ∧
      Tendsto (fun V => fixedRatio V asymQuadWell (fourier 1) 1) atTop (𝓝 (-3 : ℂ))) ∧
    (-(1 / 3 : ℂ) ≠ -3) := by
  have hgpos : (0 : ℝ) < Real.Gamma (1 / 2 + 1) / 3 :=
    div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by norm_num)
  have hgne : ((Real.Gamma (1 / 2 + 1) / 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have h0e : fourier (0 : ℤ) (0 : AddCircle (1 : ℝ)) = 1 := fourier_eval_zero 0
  have h0h : fourier (0 : ℤ) halfPeriod = 1 := fourier_halfPeriod_of_even Even.zero
  have h1e : fourier (1 : ℤ) (0 : AddCircle (1 : ℝ)) = 1 := fourier_eval_zero 1
  have h1h : fourier (1 : ℤ) halfPeriod = -1 := fourier_halfPeriod_of_odd odd_one
  have hm1e : fourier (-1 : ℤ) (0 : AddCircle (1 : ℝ)) = 1 := fourier_eval_zero (-1)
  have hm1h : fourier (-1 : ℤ) halfPeriod = -1 := fourier_halfPeriod_of_odd (by exact ⟨-1, by omega⟩)
  have hP : ∀ i : Fin 4, asymQuadWellPartition.exponent i ≤ 2 := fun _ => le_rfl
  refine ⟨?_, ?_, by norm_num⟩
  · have hb0 : asymQuadWellPartition.leading 2 (fourier (-(0 : ℤ))) ≠ 0 := by
      rw [asymQuadWellPartition_leading, neg_zero, h0e, h0h]
      exact mul_ne_zero hgne (by norm_num)
    have h := asymQuadWellPartition.fixedRatio_limit 2 hP continuous_asymQuadWell
      (fourier 1).continuous 0 hb0
    refine ⟨h.1, ?_⟩
    have hval : asymQuadWellPartition.leading 2 (fun x => fourier (-(0 : ℤ)) x * fourier 1 x) /
        asymQuadWellPartition.leading 2 (fourier (-(0 : ℤ))) = -(1 / 3 : ℂ) := by
      rw [asymQuadWellPartition_leading, asymQuadWellPartition_leading, neg_zero, h0e, h0h,
        h1e, h1h, mul_div_mul_left _ _ hgne]
      norm_num
    simpa only [hval] using h.2
  · have hb1 : asymQuadWellPartition.leading 2 (fourier (-(1 : ℤ))) ≠ 0 := by
      rw [asymQuadWellPartition_leading, hm1e, hm1h]
      exact mul_ne_zero hgne (by norm_num)
    have h := asymQuadWellPartition.fixedRatio_limit 2 hP continuous_asymQuadWell
      (fourier 1).continuous 1 hb1
    refine ⟨h.1, ?_⟩
    have hval : asymQuadWellPartition.leading 2 (fun x => fourier (-(1 : ℤ)) x * fourier 1 x) /
        asymQuadWellPartition.leading 2 (fourier (-(1 : ℤ))) = (-3 : ℂ) := by
      rw [asymQuadWellPartition_leading, asymQuadWellPartition_leading, hm1e, hm1h,
        h1e, h1h, mul_div_mul_left _ _ hgne]
      norm_num
    simpa only [hval] using h.2

/-- Non-vacuity witness for `PowerWellPartition.sharpRatio_limit`: at `K = 1, t = thirdTurn`,
`sharpKernel` vanishes at the global minimum `0` (`= 0`) yet equals `2 ≠ 0` at the second global
minimum `halfPeriod`, so the combined leading denominator is nonzero and `sharpRatio` for
`fourier 1` converges to `fourier 1 halfPeriod = -1`. -/
theorem asymQuadWell_sharpRatio_at_thirdTurn :
    sharpKernel 1 thirdTurn 0 = 0 ∧
    sharpKernel 1 thirdTurn halfPeriod = 2 ∧
    (∀ᶠ V : ℝ in atTop, sharpSum (weighted V asymQuadWell (fun _ => 1)) 1 thirdTurn ≠ 0) ∧
    Tendsto (fun V => sharpRatio V asymQuadWell (fourier 1) 1 thirdTurn) atTop (𝓝 (-1 : ℂ)) := by
  have hk0 : sharpKernel 1 thirdTurn 0 = 0 := (gas_exceptional_cutoff one_pos).1
  have hkh : sharpKernel 1 thirdTurn halfPeriod = 2 := by
    have h3 : (1 : ℂ) + modeOne thirdTurn + (modeOne thirdTurn)⁻¹ = 0 := by
      have h0 : sharpKernel 1 thirdTurn 0 =
          1 + modeOne thirdTurn + (modeOne thirdTurn)⁻¹ := by
        rw [sharpKernel_one]
        simp [modeOne]
      rw [hk0] at h0
      exact h0.symm
    have hm1 : modeOne halfPeriod = -1 := fourier_halfPeriod_of_odd odd_one
    rw [sharpKernel_one, hm1]
    simp only [inv_neg, inv_one, mul_neg, mul_one]
    linear_combination -h3
  have hgpos : (0 : ℝ) < Real.Gamma (1 / 2 + 1) / 3 :=
    div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by norm_num)
  have hgne : ((Real.Gamma (1 / 2 + 1) / 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hb : asymQuadWellPartition.leading 2 (sharpKernel 1 thirdTurn) ≠ 0 := by
    rw [asymQuadWellPartition_leading, hk0, hkh]
    exact mul_ne_zero hgne (by norm_num)
  have hP : ∀ i : Fin 4, asymQuadWellPartition.exponent i ≤ 2 := fun _ => le_rfl
  have h := asymQuadWellPartition.sharpRatio_limit 2 hP continuous_asymQuadWell
    (fourier 1).continuous 1 thirdTurn hb
  refine ⟨hk0, hkh, h.1, ?_⟩
  have h1e : fourier (1 : ℤ) (0 : AddCircle (1 : ℝ)) = 1 := fourier_eval_zero 1
  have h1h : fourier (1 : ℤ) halfPeriod = -1 := fourier_halfPeriod_of_odd odd_one
  have hval : asymQuadWellPartition.leading 2 (fun x => sharpKernel 1 thirdTurn x * fourier 1 x) /
      asymQuadWellPartition.leading 2 (sharpKernel 1 thirdTurn) = (-1 : ℂ) := by
    rw [asymQuadWellPartition_leading, asymQuadWellPartition_leading, hk0, hkh, h1e, h1h,
      mul_div_mul_left _ _ hgne]
    norm_num
  simpa only [hval] using h.2

/-! ### 2. Concrete mixed-exponent `PowerWellPartition` (quadratic vs. cusp) -/

/-- Continuous circle energy with two global minima (`= 0`) of different algebraic orders:
quadratic (`p = 2`) at `0` and linear cusp (`p = 1`) at `halfPeriod`. -/
def mixedPowerWell (x : AddCircle (1 : ℝ)) : ℝ :=
  min (16 * dist x 0 ^ 2) (4 * dist x halfPeriod)

lemma continuous_mixedPowerWell : Continuous mixedPowerWell :=
  (continuous_const.mul ((continuous_id.dist continuous_const).pow 2)).min
    (continuous_const.mul (continuous_id.dist continuous_const))

/-- Cut sequence `0 < 1/4 < 1/2 < 3/4 < 1` for `mixedPowerWell`. -/
def mixedPowerCut : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 4
  | 2 => 1 / 2
  | 3 => 3 / 4
  | _ => 1

/-- Concrete 4-arc `PowerWellPartition` with mixed exponents `2, 1, 1, 2`. -/
def mixedPowerWellPartition : PowerWellPartition mixedPowerWell 4 where
  cut := mixedPowerCut
  period := by norm_num [mixedPowerCut]
  increasing := by
    intro i; fin_cases i <;> norm_num [mixedPowerCut]
  fromRight := fun i =>
    match i with
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true
    | ⟨2, _⟩ => false
    | ⟨3, _⟩ => true
  exponent := fun i =>
    match i with
    | ⟨0, _⟩ => 2
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
  exponent_pos := fun i => by fin_cases i <;> norm_num
  factor := fun i _ =>
    match i with
    | ⟨0, _⟩ => 16
    | ⟨1, _⟩ => 4
    | ⟨2, _⟩ => 4
    | ⟨3, _⟩ => 16
  continuous_factor := fun i => by fin_cases i <;> exact continuous_const
  factor_pos := fun i _ _ => by fin_cases i <;> norm_num
  level := 0
  profile := by
    intro i x hx
    fin_cases i
    · simp only [mixedPowerCut, powerArcPoint, zero_add, sub_zero, ↓reduceIte,
        Bool.false_eq_true, Real.rpow_two, mixedPowerWell] at hx ⊢
      rw [circle_dist_zero_of_mem_Icc_half hx.1 (by linarith [hx.2]),
        circle_dist_halfPeriod_of_mem_Icc hx.1 (by linarith [hx.2]),
        abs_of_nonpos (by linarith [hx.2])]
      exact min_eq_left (by nlinarith [hx.1, hx.2])
    · simp only [mixedPowerCut, powerArcPoint, sub_zero, ↓reduceIte, Real.rpow_one,
        mixedPowerWell] at hx ⊢
      have ht0 : (0 : ℝ) ≤ 1 / 2 - x := by linarith [hx.2]
      have ht1 : (1 / 2 - x : ℝ) ≤ 1 / 2 := by linarith [hx.1]
      rw [circle_dist_zero_of_mem_Icc_half ht0 ht1,
        circle_dist_halfPeriod_of_mem_Icc ht0 (by linarith),
        show (1 / 2 - x : ℝ) - 1 / 2 = -x by ring, abs_neg, abs_of_nonneg hx.1]
      exact min_eq_right (by nlinarith [hx.1, hx.2])
    · simp only [mixedPowerCut, powerArcPoint, sub_zero, ↓reduceIte, Bool.false_eq_true,
        Real.rpow_one, mixedPowerWell] at hx ⊢
      have ht0 : (1 / 2 : ℝ) ≤ 1 / 2 + x := by linarith [hx.1]
      have ht1 : (1 / 2 + x : ℝ) ≤ 1 := by linarith [hx.2]
      rw [circle_dist_zero_of_mem_half_one ht0 ht1,
        circle_dist_halfPeriod_of_mem_Icc (by linarith) ht1,
        show (1 / 2 + x : ℝ) - 1 / 2 = x by ring, abs_of_nonneg hx.1]
      exact min_eq_right (by nlinarith [hx.1, hx.2])
    · simp only [mixedPowerCut, powerArcPoint, sub_zero, ↓reduceIte, Real.rpow_two,
        mixedPowerWell] at hx ⊢
      have ht0 : (1 / 2 : ℝ) ≤ 1 - x := by linarith [hx.2]
      have ht1 : (1 - x : ℝ) ≤ 1 := by linarith [hx.1]
      rw [circle_dist_zero_of_mem_half_one ht0 ht1,
        circle_dist_halfPeriod_of_mem_Icc (by linarith) ht1,
        show (1 - x : ℝ) - 1 / 2 = 1 / 2 - x by ring, abs_of_nonneg (by linarith [hx.2]),
        show (1 : ℝ) - (1 - x) = x by ring]
      exact min_eq_left (by nlinarith [hx.1, hx.2])

/-- Non-vacuity witness for mixed-exponent `PowerWellPartition`: `mixedPowerWell` vanishes at both
`0` and `halfPeriod` (so unique minimality fails), yet for every continuous `g : Circle → ℂ` and
every `q : ℤ`, the flatter quadratic minimum (`p = 2`) at `0` completely dominates the cusp
(`p = 1`) at `halfPeriod`, so `fixedRatio` has eventually nonzero denominator and tends to `g 0`. -/
theorem mixedPowerWell_flatter_minimum_dominates {g : AddCircle (1 : ℝ) → ℂ} (hg : Continuous g) (q : ℤ) :
    mixedPowerWell 0 = 0 ∧
    mixedPowerWell halfPeriod = 0 ∧
    (∀ᶠ V : ℝ in atTop, fourierCoeff (weighted V mixedPowerWell (fun _ => 1)) q ≠ 0) ∧
    Tendsto (fun V => fixedRatio V mixedPowerWell g q) atTop (𝓝 (g 0)) := by
  have hm0 : mixedPowerWell 0 = 0 := by
    simp only [mixedPowerWell, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    exact min_eq_left (by positivity)
  have hmh : mixedPowerWell halfPeriod = 0 := by
    simp only [mixedPowerWell, dist_self, mul_zero]
    exact min_eq_right (by positivity)
  have hlead (u : AddCircle (1 : ℝ) → ℂ) :
      mixedPowerWellPartition.leading 2 u =
        ((2 * powerWellWeight 2 16 : ℝ) : ℂ) * u 0 := by
    have h1 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period (1 : ℝ)
    simp only [PowerWellPartition.leading, Fin.sum_univ_four, mixedPowerWellPartition,
      PowerWellPartition.point, powerArcPoint, mixedPowerCut, ↓reduceIte, Bool.false_eq_true,
      add_zero, sub_zero, h1, Complex.real_smul]
    norm_num
    ring
  have hwpos : 0 < 2 * powerWellWeight 2 16 :=
    mul_pos (by norm_num) (powerWellWeight_pos (by norm_num) (by norm_num))
  have hwne : ((2 * powerWellWeight 2 16 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hwpos.ne'
  have hb : mixedPowerWellPartition.leading 2 (fourier (-q)) ≠ 0 := by
    rw [hlead, fourier_eval_zero, mul_one]
    exact hwne
  have hP : ∀ i : Fin 4, mixedPowerWellPartition.exponent i ≤ 2 := by
    intro i; fin_cases i <;> norm_num [mixedPowerWellPartition]
  have h := mixedPowerWellPartition.fixedRatio_limit 2 hP continuous_mixedPowerWell hg q hb
  refine ⟨hm0, hmh, h.1, ?_⟩
  have hval : mixedPowerWellPartition.leading 2 (fun x => fourier (-q) x * g x) /
      mixedPowerWellPartition.leading 2 (fourier (-q)) = g 0 := by
    rw [hlead, hlead, fourier_eval_zero, one_mul, mul_one, mul_div_cancel_left₀ _ hwne]
  simpa only [hval] using h.2

/-! ### 3. Boundary-case, infinite-exceptional-cutoff, and guard-necessity witnesses -/

/-- `PowerWellPartition f 0` is empty for every `f : Circle → ℝ` (`period` forces `n ≥ 1`). -/
theorem powerWellPartition_zero_empty (f : AddCircle (1 : ℝ) → ℝ) :
    IsEmpty (PowerWellPartition f 0) :=
  ⟨fun A => by linarith [A.period]⟩

/-- Infinitely many symmetric cutoffs `K = 3 * m + 1` fail the regularity guard
`sharpKernel K thirdTurn 0 ≠ 0` at one-third of a turn. -/
theorem exceptional_cutoffs_infinite_thirdTurn (m : ℕ) :
    sharpKernel (3 * m + 1) thirdTurn 0 = 0 := by
  rw [sharpKernel_eq_zero_iff_torsion]
  refine ⟨?_, ?_⟩
  · intro h
    exact (third_root.ne_one (by decide)) (by simp [h, modeOne])
  · rw [sub_zero, show 2 * (3 * m + 1) + 1 = 3 * (2 * m + 1) by ring, mul_nsmul]
    have h3 : (3 : ℕ) • thirdTurn = 0 := by
      rw [thirdTurn, ← QuotientAddGroup.mk_nsmul]
      simp [AddCircle.coe_period]
    rw [h3, smul_zero]

/-- Boundary-guard necessity checks:
1. At `V = 0`, `fullSusceptibility 0 (gasDensity 1) 0 = 0` via Lean's `0 / 0 = 0` at a removable
   singularity (both numerator and denominator vanish, while the punctured limit for `V ≠ 0` is
   `2`), whereas `fullSusceptibility 1 (gasDensity 1) 0 = 2 ≠ 0` (confirming `V ≠ 0` is necessary
   so `hV : 0 < V` cannot be dropped in `gas_fullSusceptibility`, though `V < 0` still satisfies
   the algebraic identity).
2. At negative activity `κ = -1` (where `gasDensity (-1)` attains its unique global minimum at
   `halfPeriod`, proved internally), the `V → ∞` limit of
   `fixedRatio V (gasDensity (-1)) (fourier 1) 0` flips from `1` to `-1` (confirming `hκ : 0 < κ`
   cannot be dropped in `gas_bessel_shift_limit`, as negative `κ` fails at `q = 0, k = 1`; `κ = 0`
   is not separately witnessed here). -/
theorem boundary_guards_witness :
    fullSusceptibility 0 (gasDensity 1) 0 = 0 ∧
    fullSusceptibility 1 (gasDensity 1) 0 = 2 ∧
    (0 : ℝ) ≠ 2 ∧
    Tendsto (fun V => fixedRatio V (gasDensity (-1)) (fourier 1) 0) atTop (𝓝 (-1 : ℂ)) ∧
    (-1 : ℂ) ≠ 1 := by
  refine ⟨by simp [fullSusceptibility], ?_, by norm_num, ?_, by norm_num⟩
  · rw [gas_fullSusceptibility one_pos, Real.cos_zero]; norm_num
  · have hmin : ∀ x : AddCircle (1 : ℝ), x ≠ halfPeriod →
        gasDensity (-1) halfPeriod < gasDensity (-1) x := by
      intro x hx
      have hne : x + halfPeriod ≠ 0 := by
        intro h0
        apply hx
        calc x = (x + halfPeriod) + halfPeriod := by rw [add_assoc, halfPeriod_add_self, add_zero]
          _ = 0 + halfPeriod := by rw [h0]
          _ = halfPeriod := zero_add _
      have hre : (fourier 1 (x + halfPeriod)).re < 1 := character_re_lt_one hne
      have hneg : (fourier 1 (x + halfPeriod)).re = -(fourier 1 x).re := by
        rw [fourier_mul_translate, fourier_halfPeriod_of_odd odd_one, mul_neg, mul_one,
          Complex.neg_re]
      have hhp : (fourier 1 halfPeriod).re = -1 := by
        rw [fourier_halfPeriod_of_odd odd_one]; simp
      unfold gasDensity
      rw [hhp]
      linarith
    simpa only [fourier_halfPeriod_of_odd odd_one] using
      (fixedRatio_limit (gasDensity_continuous (-1)) hmin (fourier 1).continuous 0).2

end

end LeanHEP.Topics.StrongCP.Audits.R001_183
