/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_78

/-!
# R001-78. Scope wording and concrete limit/denominator witnesses

The uniform site measure is positive and normalized, and `avg` preserves
nonnegativity of functions. The `summary_drift` finding concerns public prose
that drops the qualifier "within each sector" and then invokes sector-summed
complex weights; it does not follow merely from signed charge configurations,
and it does not deny that the uniform site measure is positive. The limit and
denominator theorems below are scope and non-vacuity checks, not evidence of a
mathematical error in the extension.

Signed-By: @philip-soerensen-physics | model: mistral-5-flash | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_78

open Filter Topology
open LeanHEP.Topics.StrongCP.PeriodicWinding
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification

/-- The averaging theorem called `positive_law` is true; it concerns averages
of nonnegative functions, not pointwise nonnegativity of `charge`. -/
theorem positive_law_holds :
    avg (fun _ : Fin 2 => (1 : ℝ)) = 1 ∧
      ∀ u : Fin 2 → ℝ, (∀ j, 0 ≤ u j) → 0 ≤ avg u :=
  positive_law (by norm_num)

/-- A strictly positive amplitude and a nontrivial exact sum rule coexist with
a strictly negative charge configuration. -/
theorem negative_charge_with_positive_amplitude_and_sum_rule :
    0 < (1 : ℝ) ∧ charge 1 1 (0 : Fin 2) 1 < 0 ∧
      ∑ x : Fin 2, ∑ y : Fin 2, pair 1 1 x y = (1 : ℝ) ^ 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hsqrt : 1 < Real.sqrt (2 : ℝ) := by
      simpa using (Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) < 2))
    have hcharge : charge 1 1 (0 : Fin 2) 1 = (1 - Real.sqrt 2) / 2 := by
      norm_num [charge]
    rw [hcharge]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hsqrt) (by norm_num)
  · exact sum_rule (B := 1) (k := 1) (L := 2) (by norm_num)

/-- A concrete instance of `order_comparison` at zero twist, with positive
mass and amplitude, showing the two global values `0` and `c ≠ 0`. -/
theorem order_comparison_zero_twist :
    IteratedLimit (win (2 * rotorContactSusceptibility 1) 1 0 1) atTop atTop
        ((2 * rotorContactSusceptibility 1 : ℝ) : ℂ) ∧
      IteratedLimit (fun L N => win (2 * rotorContactSusceptibility 1) 1 0 1 N L)
        atTop atTop ((2 * rotorContactSusceptibility 1 : ℝ) : ℂ) ∧
      IteratedLimit (glob 1 0) atTop atTop 0 ∧
      IteratedLimit (fun L N => glob 1 0 N L) atTop atTop
        (rotorContactSusceptibility 1 : ℂ) ∧
      rotorContactSusceptibility 1 ≠ 0 := by
  apply order_comparison (B := 2 * rotorContactSusceptibility 1) (t := 0) (W := 1) (m := 1)
  · norm_num
  · intro r hzero
    have hreal : (2 * (r : ℝ) + 1) = 0 := by linarith
    have hint : (2 * r + 1 : ℤ) = 0 := by exact_mod_cast hreal
    omega
  · rintro ⟨hne, _⟩
    exact hne (by simp [phaseExp])

/-- The phase at one third of a turn is not one. -/
theorem phaseExp_one_third_ne_one :
    phaseExp (2 * Real.pi * (1 / 3 : ℝ)) ≠ 1 := by
  rw [ne_eq, phaseExp_eq_one_iff]
  rintro ⟨m, hm⟩
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfrac : (1 / 3 : ℝ) = (m : ℝ) := by
    apply mul_left_cancel₀ hπ
    linear_combination hm
  have hm3 : (3 * m : ℤ) = 1 := by
    exact_mod_cast (show (3 : ℝ) * (m : ℝ) = 1 by linarith)
  omega

/-- The cube of the one-third-turn phase is one. -/
theorem phaseExp_one_third_cubed :
    phaseExp (2 * Real.pi * (1 / 3 : ℝ)) ^ (2 * 1 + 1) = 1 := by
  rw [phaseExp_pow_eq_one_iff]
  refine ⟨1, ?_⟩
  push_cast
  ring

/-- One third of a turn is a nontrivial odd root in the formal classification. -/
theorem oddRoot_one_third : Gapped.oddRoot (1 / 3 : ℝ) := by
  refine ⟨phaseExp_one_third_ne_one, ⟨1, ?_⟩⟩
  simpa using phaseExp_one_third_cubed

/-- At `N = 1`, the undamped phase sum vanishes at one third of a turn. -/
theorem phaseWindowSum_one_third_one :
    PhaseFactorizedSectorModel.phaseWindowSum (2 * Real.pi * (1 / 3 : ℝ)) 1 = 0 := by
  apply (phaseWindowSum_eq_zero_iff _ _).mpr
  exact ⟨phaseExp_one_third_ne_one, by simpa using phaseExp_one_third_cubed⟩

/-- Despite that phase-zero cutoff, the actual damped denominator is
 eventually nonzero, so phase zero and denominator zero must not be conflated. -/
theorem finite_denominator_one_third :
    ∀ᶠ L : ℕ in atTop,
      LeanHEP.Topics.StrongCP.RotorPoisson.FixedCutoff.Z 1 0 1 0 (1 / 3 : ℝ) L ≠ 0 := by
  exact finite_denominator (t := (1 / 3 : ℝ)) (N := 1) (m := 1) (by norm_num)

/-- Half-integer twists are outside the generic local-limit statement:
volume-first gives `B`, while sector-first gives `B + W * halfCoefficient`. -/
theorem half_integer_local_limits_differ :
    IteratedLimit (win 0 1 (1 / 2 : ℝ) 1) atTop atTop (0 : ℂ) ∧
      IteratedLimit (fun L N => win 0 1 (1 / 2 : ℝ) 1 N L) atTop atTop
        ((0 : ℂ) + (1 : ℂ) * LocalGlobal.halfCoefficient 1 0) ∧
      LocalGlobal.halfCoefficient 1 0 ≠ 0 ∧
      (0 : ℂ) ≠ (0 : ℂ) + (1 : ℂ) * LocalGlobal.halfCoefficient 1 0 := by
  have hvolume := volume_first_half (B := 0) (W := 1) (r := 0) (m := 1) (by norm_num)
  have hcutoff := cutoff_first_half (B := 0) (W := 1) (r := 0) (m := 1) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hvolume.1
  · simpa using hcutoff.2.1
  · exact hcutoff.1
  · simpa [eq_comm] using hcutoff.1

end LeanHEP.Topics.StrongCP.Audits.R001_78
