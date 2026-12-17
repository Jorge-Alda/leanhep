/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_65

/-!
# Blind Adversarial Review Witness for T001-65 (`R001-65`)

Concrete non-vacuity, trace-class, Dirac vs. absolutely continuous threshold, and
unbounded-below divergence witnesses certifying
`LeanHEP.Topics.StrongCP.SpectralProjection` (`T001-65`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_65

open Filter Topology MeasureTheory
open LeanHEP.Topics.StrongCP.SpectralProjection

noncomputable section

/-- Non-vacuity witness with nontrivial reflected boundary basis (`Failure.boundary`) and
strictly increasing spectrum `E n = n + 1` at `T = 1`: both the iterated projection and
the unconditional triple sum converge to `exp (-1)`. -/
theorem bounded_below_projection_witness :
    let E : ℕ → ℝ := fun n => (n : ℝ) + 1
    projection Failure.levels Failure.boundary E 1 = (Real.exp (-1) : ℂ) ∧
    HasSum (triple Failure.levels Failure.boundary E 1) (Real.exp (-1) : ℂ) := by
  intro E
  have hE : ∀ n, E 0 ≤ E n := fun n => by
    simp only [E, Nat.cast_zero, zero_add]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hproj : projection Failure.levels Failure.boundary E 1 = (Real.exp (-1) : ℂ) := by
    simpa [E] using projection_eq Failure.levels Failure.boundary E 1 hE zero_le_one
  have htr : Summable fun n : ℕ => Real.exp (-(E n * 1)) := by
    have hgeom : Summable fun n : ℕ => (Real.exp (-1)) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [Real.exp_lt_one_iff]; norm_num)
    refine (hgeom.mul_right (Real.exp (-1))).congr fun n => ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]
    congr 1
    simp only [E]
    ring
  have hfull : HasSum (triple Failure.levels Failure.boundary E 1) (Real.exp (-1) : ℂ) := by
    simpa [E, weight] using full_projection_of_trace Failure.levels Failure.boundary E 1 htr
  exact ⟨hproj, hfull⟩

/-- Concrete threshold-measure contrast: a Dirac atom at `a = 1` gives positive limit `1`,
whereas Lebesgue measure restricted to `[0, 1]` at `a = 0` gives limit `0`. -/
theorem threshold_dirac_and_lebesgue_witness :
    (Tendsto (fun t => Real.exp (1 * t) * amplitude (Measure.dirac (1 : ℝ)) 1 t) atTop (𝓝 1) ∧
      0 < (Measure.dirac (1 : ℝ)).real {1}) ∧
    Tendsto (fun t => Real.exp (0 * t) * amplitude (volume.restrict (Set.Icc (0 : ℝ) 1)) 0 t)
      atTop (𝓝 0) := by
  constructor
  · have hlim := threshold_limit (Measure.dirac (1 : ℝ)) 1
    have hreal : (Measure.dirac (1 : ℝ)).real {1} = 1 := by
      simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
    rw [hreal] at hlim ⊢
    exact ⟨hlim, zero_lt_one⟩
  · have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    have hac : (volume.restrict (Set.Icc (0 : ℝ) 1)).restrict Set.univ ≪ (volume : Measure ℝ) := by
      rw [Measure.restrict_univ]
      exact Measure.restrict_le_self.absolutelyContinuous
    exact threshold_ac (volume.restrict (Set.Icc (0 : ℝ) 1)) 0 (Set.mem_univ 0) hac

/-- Verification of the unbounded-below failure mode: inner energy sum diverges at `(0, 0)`,
triple sum is non-summable, while endpoint-first summation genuinely converges to `1`. -/
theorem unbounded_below_divergence_witness :
    ¬ Summable (term Failure.levels Failure.boundary Failure.energy 1 0 0) ∧
    ¬ Summable (triple Failure.levels Failure.boundary Failure.energy 1) ∧
    HasSum (fun n => ∑' p : ℕ × ℕ, triple Failure.levels Failure.boundary Failure.energy 1 (n, p)) 1 :=
  ⟨Failure.kernel_diverges 0 0, Failure.no_fubini, Failure.order_failure.2⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_65
