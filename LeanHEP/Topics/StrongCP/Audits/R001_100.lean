/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_100

/-!
# Concrete witnesses and boundary checks for varying-charge relative fluctuations

R001-100, auditing T001-100 for Ai:2020ptm (`CPlimits.tex` L2176–2183, `Ai:2020ptm#EQ-19`).
Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.

We verify concrete non-vacuous instances of both signs of the finite-slope profile
(`a = 3/2` and `a = -3/2`), show that the `5/8` bound of `printed_bound` fails along the
negative slope `d = -3n, t = 2n`, verify the negative superlinear specialization
`relStd (-n^2) n → 1` cited in `ANOM-001-11.md`, show that bounded positive charge
`d = 1` along `t = n → +∞` yields a nonzero limit ratio `1 / √2` against the printed
square root (confirming `d → +∞` is needed in `printed_ratio_zero`), and check the `t = 4` boundary and `t = 0`
division-by-zero degeneracy.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_100

noncomputable section

open Filter LeanHEP.Topics.StrongCP.Extensions.T001_92 LeanHEP.Topics.StrongCP.Extensions.T001_100
open scoped Topology

/-- Exact rational profile value at positive slope `a = 3/2` (`z = 1/2`). -/
theorem profile_three_halves : profile (3 / 2) = 1 / 10 := by
  have hs : Real.sqrt ((3 / 2 : ℝ) ^ 2 + 4) = 5 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  unfold profile
  rw [hs]
  norm_num

/-- Exact rational profile value at negative slope `a = -3/2` (`z = 2`). -/
theorem profile_neg_three_halves : profile (-3 / 2) = 8 / 5 := by
  have hs : Real.sqrt ((-3 / 2 : ℝ) ^ 2 + 4) = 5 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  unfold profile
  rw [hs]
  norm_num

/-- Non-vacuous positive-slope witness: along `d_n = 3n, t_n = 2n`, `t_n * relVar d_n t_n → 1/10`. -/
theorem witness_positive_slope :
    Tendsto (fun n : ℕ => (2 * (n : ℝ)) * relVar (3 * (n : ℤ)) (2 * (n : ℝ)))
      atTop (𝓝 (1 / 10)) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have ha : Tendsto (fun n : ℕ => ((3 * (n : ℤ) : ℤ) : ℝ) / (2 * (n : ℝ)))
      atTop (𝓝 (3 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp [hn']
  simpa only [profile_three_halves] using finite_slope (fun n => 3 * (n : ℤ)) ht ha

/-- Non-vacuous negative-slope witness: along `d_n = -3n, t_n = 2n`, `t_n * relVar d_n t_n → 8/5`,
which eventually exceeds the `5/8` upper bound of `printed_bound` (confirming `0 < d` is essential). -/
theorem witness_negative_slope :
    Tendsto (fun n : ℕ => (2 * (n : ℝ)) * relVar (-(3 * (n : ℤ))) (2 * (n : ℝ)))
      atTop (𝓝 (8 / 5)) ∧
    ∀ᶠ n : ℕ in atTop, 5 / 8 < (2 * (n : ℝ)) * relVar (-(3 * (n : ℤ))) (2 * (n : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have ha : Tendsto (fun n : ℕ => ((-(3 * (n : ℤ)) : ℤ) : ℝ) / (2 * (n : ℝ)))
      atTop (𝓝 (-3 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp [hn']
  have hlim : Tendsto (fun n : ℕ => (2 * (n : ℝ)) * relVar (-(3 * (n : ℤ))) (2 * (n : ℝ)))
      atTop (𝓝 (8 / 5)) := by
    simpa only [profile_neg_three_halves] using finite_slope (fun n => -(3 * (n : ℤ))) ht ha
  exact ⟨hlim, hlim.eventually (eventually_gt_nhds (by norm_num))⟩

/-- Negative superlinear witness: along `d_n = -n^2, t_n = n`, `relStd (-n^2) n → 1`,
verifying the negative quadratic-charge specialization stated in `ANOM-001-11.md`. -/
theorem witness_neg_quadratic_charge :
    Tendsto (fun n : ℕ => relStd (-(n : ℤ) ^ 2) (n : ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => ((-(n : ℤ) ^ 2 : ℤ) : ℝ) / (n : ℝ)) atTop atBot := by
    refine (tendsto_neg_atTop_atBot.comp ht).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Function.comp_apply]
    push_cast
    field_simp [hn']
  have h := (negative_superlinear (fun n => -(n : ℤ) ^ 2) ht hu).sqrt
  rw [Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [relStd, Int.cast_neg, Int.cast_pow, Int.cast_natCast, neg_neg]
  rw [div_self (pow_ne_zero 2 hn'), one_mul]

/-- Sharpness of `d → +∞` in `printed_ratio_zero`: at constant positive charge `d = 1`
and `t_n = n`, the ratio `relStd 1 n / √(1 / n)` tends to `1 / √2 ≠ 0`. -/
theorem witness_bounded_charge_printed_ratio :
    Tendsto (fun n : ℕ => relStd 1 (n : ℝ) / Real.sqrt ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 (1 / Real.sqrt 2)) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd0 : Tendsto (fun n : ℕ => ((1 : ℤ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have h := ((fixed_std_iff (fun _ => (1 : ℤ)) ht).mpr hd0).div_const (Real.sqrt 2)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [h2, (Real.sqrt_pos.mpr hn').ne']

/-- Non-vacuity of `printed_separation` at the threshold `d = 1, t = 4`, together with the
zero-volume degeneracy `relVar 0 0 = 0` (via Lean's `a / 0 = 0`) showing `0 < t` is required. -/
theorem witness_boundary_and_zero_volume :
    (0 < relStd 1 4 ∧ relStd 1 4 ≤ Real.sqrt (5 / 8) * Real.sqrt ((1 : ℝ) / 4)) ∧
    relVar 0 0 = 0 := by
  refine ⟨⟨relStd_pos 1 (by norm_num), ?_⟩, ?_⟩
  · simpa using printed_separation (d := 1) (by omega) (t := 4) (by norm_num)
  · have hmean : meanInstanton 0 0 = 0 := by
      unfold meanInstanton
      have hnum : (∑' k : ℕ, ((instantonPair 0 k).1 : ℝ) *
          poissonWeight 0 (instantonPair 0 k)) = 0 := by
        convert tsum_zero with k
        cases k with
        | zero => simp [instantonPair]
        | succ m =>
          simp [instantonPair, poissonWeight, Nat.add_eq_zero_iff]
      rw [hnum, zero_div]
    rw [relVar, hmean, sq, mul_zero, div_zero]

end
end LeanHEP.Topics.StrongCP.Audits.R001_100
