/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_64

/-!
# Blind Adversarial Review Witness for T001-64 (`R001-64`)

Concrete non-vacuity, non-unit-modulus admissibility boundary, vacuous-zero, and
non-exponential rejection witnesses certifying
`LeanHEP.Topics.StrongCP.ClusterCancellation.Tests` (`T001-64`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_64

open LeanHEP.Topics.StrongCP.ClusterCancellation.Tests
open LeanHEP.Topics.StrongCP.ClusterCancellation
open LeanHEP.Topics.StrongCP.SectorWeights

noncomputable section

/-- Non-vacuity witness: unit-modulus character `f k = I ^ k` satisfies `PositiveTests`,
`SummableTests`, `FiniteClusterCancellable`, and admits every `ℓ¹` exterior. -/
theorem unit_character_witness :
    let f : ℤ → ℂ := fun k => Complex.I ^ k
    PositiveTests f ∧ SummableTests f ∧ FiniteClusterCancellable f ∧
    ∀ b : ℤ → ℂ, (Summable fun m => ‖b m‖) → Admissible f b := by
  intro f
  have hform : Form f := Or.inr ⟨1, Complex.I, one_ne_zero, Complex.I_ne_zero, fun k => by simp [f]⟩
  have hpos : PositiveTests f := (positive_iff f).mpr hform
  have hsum : SummableTests f := (summable_iff f).mpr hform
  have hfin : FiniteClusterCancellable f := (classification f).1.mp hpos
  refine ⟨hpos, hsum, hfin, fun b hb => ?_⟩
  have hunit : Admissible (fun k : ℤ => (1 : ℂ) * Complex.I ^ k) b :=
    admissible_unit (c := 1) (r := Complex.I) Complex.norm_I hb
  simpa [f] using hunit

/-- Non-unit-modulus witness: `f k = 2 ^ k` satisfies all three cancellation predicates
(`‖r‖ = 1` is not forced), yet fails `Admissible` on an explicit `ℓ¹` sequence `b`. -/
theorem nonunit_admissibility_boundary :
    let f : ℤ → ℂ := fun k => (2 : ℂ) ^ k
    let b : ℤ → ℂ := fun m => if 0 ≤ m then ((1 / 2 : ℝ) : ℂ) ^ m.toNat else 0
    PositiveTests f ∧ SummableTests f ∧ FiniteClusterCancellable f ∧
    (Summable fun m => ‖b m‖) ∧ ¬ Admissible f b := by
  intro f b
  have hform : Form f := Or.inr ⟨1, 2, one_ne_zero, by norm_num, fun k => by simp [f]⟩
  have hpos : PositiveTests f := (positive_iff f).mpr hform
  have hsum : SummableTests f := (summable_iff f).mpr hform
  have hfin : FiniteClusterCancellable f := (classification f).1.mp hpos
  have hb : Summable fun m => ‖b m‖ := by
    refine Summable.of_nat_of_neg ?_ ?_
    · have hgeom : Summable fun n : ℕ => ((1 / 2 : ℝ) ^ n) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine hgeom.congr fun n => ?_
      simp [b, norm_pow]
    · have : (fun n : ℕ => ‖b (-(n : ℤ))‖) = fun n => if n = 0 then (1 : ℝ) else 0 := by
        funext n
        cases n with
        | zero => simp [b]
        | succ m =>
          simp [b]
          omega
      rw [this]
      exact summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all
  have hnot : ¬ Admissible f b := by
    intro hadm
    have hs0 := hadm.2 0
    have hlim := hs0.tendsto_cofinite_zero
    have hnat : Filter.Tendsto (fun n : ℕ => ‖f (0 + (n : ℤ)) * b (n : ℤ)‖)
        Filter.atTop (nhds 0) :=
      hlim.comp ((Nat.cast_injective (R := ℤ)).tendsto_cofinite.comp
        (Filter.tendsto_id.mono_right Nat.cofinite_eq_atTop.symm.le))
    have hconst : (fun n : ℕ => ‖f (0 + (n : ℤ)) * b (n : ℤ)‖) = fun _ => (1 : ℝ) := by
      funext n
      have h0n : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      simp only [f, b, zero_add, h0n, ↓reduceIte, Int.toNat_natCast, zpow_natCast,
        norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← mul_pow]
      norm_num
    rw [hconst] at hnat
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnat
    norm_num at h10
  exact ⟨hpos, hsum, hfin, hb, hnot⟩

/-- Vacuous zero witness: `f = 0` satisfies all three predicates because every denominator vanishes. -/
theorem vacuous_zero_witness :
    PositiveTests (0 : ℤ → ℂ) ∧ SummableTests (0 : ℤ → ℂ) ∧ FiniteClusterCancellable (0 : ℤ → ℂ) := by
  have hpos : PositiveTests 0 := (positive_iff 0).mpr (Or.inl rfl)
  exact ⟨hpos, (summable_iff 0).mpr (Or.inl rfl), (classification 0).1.mp hpos⟩

/-- Non-exponential rejection witness: the indicator `δ₀` fails both `PositiveTests` and
`SummableTests`. -/
theorem delta_zero_not_cancellable :
    let f : ℤ → ℂ := fun k => if k = 0 then 1 else 0
    ¬ PositiveTests f ∧ ¬ SummableTests f := by
  intro f
  have hnotForm : ¬ Form f := by
    rintro (h0 | ⟨c, r, hc, hr, hcr⟩)
    · have : f 0 = 0 := congrFun h0 0
      simp [f] at this
    · have h1 := hcr 1
      simp only [f, one_ne_zero, ↓reduceIte, zpow_one] at h1
      exact mul_ne_zero hc hr h1.symm
  exact ⟨fun h => hnotForm ((positive_iff f).mp h), fun h => hnotForm ((summable_iff f).mp h)⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_64
