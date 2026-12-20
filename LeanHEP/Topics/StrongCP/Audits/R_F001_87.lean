import LeanHEP.Topics.StrongCP.Extensions.T001_87

/-! # Review R-F001-87: Non-vacuity and boundary checks for F001-87

After locking Stage 1 on the anonymized Lean module, we compared the locked
back-translation against the revised docstrings and public summary of `F001-87`.
`F001-87` restricts the right-insertion limit in `T001_87` to phase `π / 2`,
unit mass `z = 1`, and the linear coupling `coupling s = s / 2`, matching the
actual Lean theorem types.

This witness records concrete non-vacuity and boundary checks:
1. `coupling_at_one`: `coupling 1 = 1 / 2` and `HasDerivAt coupling (1 / 2) 1`.
2. `center_zero_eq_center_one`: `center 0 = center 1` (pairing at `M = 0`).
3. `partition_at_center_mod4_witness`: concrete evaluations of
   `partition_at_center_eq_zero_iff` at `M = 0, 1, 2, 3` (nonzero for `0, 1`,
   zero for `2, 3`).
4. `insertion_at_center_r0_zero_u_nonvacuous` and
   `insertion_at_center_r2_unit_u_nonvacuous`: concrete instantiations of
   `insertion_at_center` at `(r = 0, u = 0)` and `(r = 2, u = 1)`.
5. `evenness_negative_root_witness`: `ZReal (π / 2) 0 (-center 0) = 2` with
   `-center 0 < 0`, verifying that `0 ≤ x` is essential in
   `quarter_level_two_iff` and `center_eq_iff`.
6. `residueSign_four_ne_sign`: `residueSign 4 = -1 ≠ (-1 : ℝ) ^ ((4 * 0 + 4) / 2)`,
   verifying that `r < 4` is essential in `sign_four`.
7. `insertionProfile_r2_zero_junk`: `insertionProfile 2 0 = -Complex.I / 2`,
   showing that `r < 2 ∨ u ≠ 0` genuinely excludes Lean's `a / 0 = 0` value
   at the pole `r = 2, u = 0`.

Signed by @Jorge-Alda | model gemini-4-helium | effort xhigh.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_87

noncomputable section

open Real Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
open LeanHEP.Topics.StrongCP.Extensions.T001_69
open LeanHEP.Topics.StrongCP.Extensions.T001_74
open LeanHEP.Topics.StrongCP.Extensions.T001_81
open LeanHEP.Topics.StrongCP.Extensions.T001_87

/-- The fixed coupling used by `insertion_at_center` satisfies `β(1) = 1/2`
and `β'(1) = 1/2`. -/
lemma coupling_at_one :
    coupling 1 = 1 / 2 ∧ HasDerivAt coupling (1 / 2) 1 := by
  refine ⟨by norm_num [coupling], ?_⟩
  unfold coupling
  simpa using (hasDerivAt_id (1 : ℝ)).div_const (2 : ℝ)

/-- Boundary pairing at `M = 0`: `center 0 = center 1`. -/
theorem center_zero_eq_center_one : center 0 = center 1 := by
  refine (center_eq_iff 1 (center_pos 0).le).mpr ?_
  have hdev : signedDeviation 1 = signedDeviation 0 := by
    funext x
    unfold signedDeviation
    have hq : ZReal (π / 2) 1 = ZReal (π / 2) 0 := by
      simpa using quarter_odd_eq_even 0
    norm_num [hq]
  rw [hdev]
  exact signedDeviation_center 0

/-- Concrete mod-4 check of `partition_at_center_eq_zero_iff` at `M = 0, 1, 2, 3`. -/
theorem partition_at_center_mod4_witness :
    partition coupling (π / 2) 1 (center 0) 1 ≠ 0 ∧
    partition coupling (π / 2) 2 (center 1) 1 ≠ 0 ∧
    partition coupling (π / 2) 3 (center 2) 1 = 0 ∧
    partition coupling (π / 2) 4 (center 3) 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have := (partition_at_center_eq_zero_iff 0).mp h
    omega
  · intro h
    have := (partition_at_center_eq_zero_iff 1).mp h
    omega
  · exact (partition_at_center_eq_zero_iff 2).mpr (by omega)
  · exact (partition_at_center_eq_zero_iff 3).mpr (by omega)

/-- Non-vacuity witness for `insertion_at_center` at `(r = 0, u = 0)`. -/
theorem insertion_at_center_r0_zero_u_nonvacuous :
    (∀ᶠ k : ℕ in atTop, 0 < center (4 * k) ∧
      partition coupling (π / 2) (4 * k + 1) (center (4 * k)) 1 ≠ 0) ∧
    Tendsto (fun k : ℕ => rightInsertion coupling (π / 2) 1 (4 * k + 1) (center (4 * k)))
      atTop (𝓝 (insertionProfile 0 0)) := by
  simpa using insertion_at_center 0 (by norm_num) 0 (Or.inl (by norm_num))

/-- Non-vacuity witness for `insertion_at_center` at `(r = 2, u = 1)`. -/
theorem insertion_at_center_r2_unit_u_nonvacuous :
    (∀ᶠ k : ℕ in atTop, 0 < center (4 * k + 2) + 1 ∧
      partition coupling (π / 2) (4 * k + 2 + 1) (center (4 * k + 2) + 1) 1 ≠ 0) ∧
    Tendsto (fun k : ℕ => rightInsertion coupling (π / 2) 1 (4 * k + 2 + 1) (center (4 * k + 2) + 1))
      atTop (𝓝 (insertionProfile 2 1)) :=
  insertion_at_center 2 (by norm_num) 1 (Or.inr one_ne_zero)

/-- `besselI 0` is even on `ℝ`. -/
lemma besselI_zero_neg (x : ℝ) : besselI 0 (-x) = besselI 0 x := by
  unfold besselI coeff kernel
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => exp (x * cos t)) π (a := 0) (b := π)
  have h : (∫ t in (0 : ℝ)..π, exp (-(x * cos t))) = ∫ t in (0 : ℝ)..π, exp (x * cos t) := by
    simpa [Real.cos_pi_sub, mul_neg] using hcomp
  simpa [neg_mul] using congrArg (· / π) h

/-- At `M = 0`, `-center 0 < 0` is a distinct root of `ZReal (π / 2) 0 x = 2`,
showing that the domain restriction `0 ≤ x` in `quarter_level_two_iff` is necessary. -/
theorem evenness_negative_root_witness :
    -center 0 < 0 ∧ ZReal (π / 2) 0 (-center 0) = 2 := by
  refine ⟨neg_lt_zero.mpr (center_pos 0), ?_⟩
  rw [ZReal_zero_order, besselI_zero_neg, ← ZReal_zero_order (π / 2)]
  exact (quarter_level_two_iff (M := 0) (Or.inl rfl) (center_pos 0).le).mpr rfl

/-- `residueSign` is not mod-4 periodic for `r ≥ 4`, showing `r < 4` is necessary
in `sign_four`. -/
theorem residueSign_four_ne_sign :
    residueSign 4 = -1 ∧ (-1 : ℝ) ^ ((4 * 0 + 4) / 2) = 1 := by
  norm_num [residueSign]

/-- At the excluded pole `(r = 2, u = 0)`, Lean's `a / 0 = 0` evaluates
`insertionProfile 2 0` to the junk value `-I / 2`. -/
theorem insertionProfile_r2_zero_junk :
    insertionProfile 2 0 = -Complex.I / 2 := by
  norm_num [insertionProfile, residueSign]

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_87
