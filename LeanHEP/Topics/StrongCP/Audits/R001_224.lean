/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_224

/-!
# Adversarial Audit Witness for `T001-224` (`R001-224`)

Concrete non-vacuity, non-degeneracy, boundary-necessity, and diagonal-limit
witnesses certifying `LeanHEP.Topics.StrongCP.Extensions.T001_224`:
- Concrete rational evaluations at `(R, ρ) = (1, 1)`, `(2, 1)`, and `(1, 2)`
  confirming `ballCharge_eq`, `centred_excess`, and `printed_lt_ballCharge`
  are non-vacuous and match the exact excess `2 R^4 ρ^2 / (R^2 + ρ^2)^3`.
- Strict unit-interval bounds `0 < ballCharge R ρ < 1` for all `R > 0`, `ρ > 0`.
- Diagonal scaling witness `ballCharge ρ ρ = 1 / 2` for all `ρ > 0` and
  `Tendsto (fun r => ballCharge r r) atTop (𝓝 (1 / 2))`, contrasting with
  `tendsto_ballCharge_radius` (`→ 1`) and `tendsto_ballCharge_size` (`→ 0`).
- Necessity of `0 < R`: `ballCharge R ρ = 0` for all `R ≤ 0` and `ρ : ℝ`,
  whereas `profile (-1) 1 = 1 / 2 ≠ 0` (so `ballCharge_eq` fails at `R = -1, ρ = 1`)
  and at `R = 0, ρ = 1` `ballCharge 0 1 = 0 = profile 0 1` and the first printed branch
  `0^4 (0^2 + 1^2) / (0^2 + 1^2)^3 = 0` (so `printed_lt_ballCharge` fails at `R = 0, ρ = 1`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: xhigh
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace LeanHEP.Topics.StrongCP.Audits.R001_224

open LeanHEP.Topics.StrongCP.Extensions.T001_224

/-- Concrete non-vacuity witness at `R = 1, ρ = 1`: exact centred ball charge is `1 / 2`,
while the first printed branch of `Kobakhidze:2026ymc#EQ-10` evaluates to `1 / 4`,
leaving a strict excess of `1 / 4`. -/
theorem equal_radius_size_witness :
    ballCharge 1 1 = 1 / 2 ∧
    (1 : ℝ) ^ 4 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ^ 3 = 1 / 4 ∧
    ballCharge 1 1 -
      (1 : ℝ) ^ 4 * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ^ 3 = 1 / 4 := by
  have hbc : ballCharge 1 1 = 1 / 2 := by
    rw [ballCharge_eq (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hbc, by norm_num, ?_⟩
  rw [centred_excess (by norm_num) (by norm_num)]
  norm_num

/-- Concrete asymmetric evaluations at `(R, ρ) = (2, 1)` and `(1, 2)` verifying
`ballCharge_eq` and `centred_excess` both above and below `R = ρ`. -/
theorem asymmetric_radius_size_witness :
    ballCharge 2 1 = 112 / 125 ∧
    ballCharge 2 1 -
      (2 : ℝ) ^ 4 * ((2 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / ((2 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ^ 3 = 32 / 125 ∧
    ballCharge 1 2 = 13 / 125 ∧
    ballCharge 1 2 -
      (1 : ℝ) ^ 4 * ((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2) / ((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2) ^ 3 = 8 / 125 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ballCharge_eq (by norm_num) (by norm_num)]; norm_num
  · rw [centred_excess (by norm_num) (by norm_num)]; norm_num
  · rw [ballCharge_eq (by norm_num) (by norm_num)]; norm_num
  · rw [centred_excess (by norm_num) (by norm_num)]; norm_num

/-- Strict unit-interval bounds: for every `R > 0` and `ρ > 0`,
`0 < ballCharge R ρ < 1`. -/
theorem ballCharge_mem_Ioo {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    0 < ballCharge R ρ ∧ ballCharge R ρ < 1 := by
  rw [ballCharge_eq hR hρ]
  have hden : 0 < (R ^ 2 + ρ ^ 2) ^ 3 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hden]
  have hdiff : (R ^ 2 + ρ ^ 2) ^ 3 - R ^ 4 * (R ^ 2 + 3 * ρ ^ 2) =
      ρ ^ 4 * (3 * R ^ 2 + ρ ^ 2) := by ring
  have hpos : 0 < ρ ^ 4 * (3 * R ^ 2 + ρ ^ 2) := by positivity
  linarith

/-- Along the diagonal `R = ρ > 0`, `ballCharge ρ ρ = 1 / 2` identically, so
`r ↦ ballCharge r r` converges to `1 / 2` as `r → ∞` (distinct from both
`tendsto_ballCharge_radius → 1` and `tendsto_ballCharge_size → 0`). -/
theorem diagonal_charge_and_limit :
    (∀ {ρ : ℝ}, 0 < ρ → ballCharge ρ ρ = 1 / 2) ∧
    Tendsto (fun r : ℝ => ballCharge r r) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hdiag : ∀ {ρ : ℝ}, 0 < ρ → ballCharge ρ ρ = 1 / 2 := by
    intro ρ hρ
    rw [ballCharge_eq hρ hρ]
    have hρne : ρ ^ 6 ≠ 0 := pow_ne_zero 6 hρ.ne'
    have hnum : ρ ^ 4 * (ρ ^ 2 + 3 * ρ ^ 2) = 4 * ρ ^ 6 := by ring
    have hden : (ρ ^ 2 + ρ ^ 2) ^ 3 = 8 * ρ ^ 6 := by ring
    rw [hnum, hden]
    field_simp [hρne]
    norm_num
  refine ⟨hdiag, ?_⟩
  refine (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (hdiag hr).symm

/-- Sharpness of the hypothesis `0 < R`: for every `R ≤ 0` and `ρ : ℝ`,
`ballCharge R ρ = 0` (empty open ball), while `profile (-1) 1 = 1 / 2` and
`ballCharge (-1) 1 ≠ profile (-1) 1` (showing `ballCharge_eq` fails at `R = -1, ρ = 1`),
and at `R = 0, ρ = 1` both `ballCharge 0 1 = 0`, `profile 0 1 = 0`, and the first printed
branch `0^4 (0^2 + 1^2) / (0^2 + 1^2)^3 = 0` vanish (showing `printed_lt_ballCharge` fails at `R = 0`). -/
theorem nonpositive_radius_boundary_witness :
    (∀ {R : ℝ} (ρ : ℝ), R ≤ 0 → ballCharge R ρ = 0) ∧
    profile (-1) 1 = 1 / 2 ∧
    ballCharge (-1) 1 ≠ profile (-1) 1 ∧
    ballCharge 0 1 = 0 ∧
    profile 0 1 = 0 ∧
    (0 : ℝ) ^ 4 * ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) / ((0 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ^ 3 = 0 := by
  have hzero : ∀ {R : ℝ} (ρ : ℝ), R ≤ 0 → ballCharge R ρ = 0 := by
    intro R ρ hR
    unfold ballCharge
    rw [Metric.ball_eq_empty.mpr hR, Measure.restrict_empty, integral_zero_measure]
  have hprof_neg : profile (-1) 1 = 1 / 2 := by unfold profile; norm_num
  have hprof_zero : profile 0 1 = 0 := by unfold profile; norm_num
  refine ⟨hzero, hprof_neg, ?_, hzero 1 le_rfl, hprof_zero, by norm_num⟩
  rw [hzero 1 (by norm_num), hprof_neg]
  norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_224
