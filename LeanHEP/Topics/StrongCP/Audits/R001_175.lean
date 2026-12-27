/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_175

/-!
# Testing the angular normalization on a nonzero family

For the unit cell in Ai:2024vfa, `torus.tex` lines 398–410, the angular
representative jumps at the cut. Choose a compensating phase in the cell
profile. The resulting overlap is identically one, so the regularity
hypotheses of the tested limit hold even at the cut.
-/

noncomputable section
namespace LeanHEP.Topics.StrongCP.WindingSlice.Review175

open BlochBoundary Filter MeasureTheory Real
open scoped ComplexConjugate Topology

local notation "τ" => (2 * Real.pi)
local instance : Fact (0 < τ) := ⟨by positivity⟩

/-- Each profile is continuous in the cell coordinate. -/
def profile (x : AddCircle τ) : C(ℝ, ℂ) :=
  ⟨fun w => phase (-(angleRep x * w)), by unfold phase; fun_prop⟩

theorem profile_zero (w : ℝ) : profile 0 w = 1 := by
  simp [profile, angleRep_zero, phase]

theorem profile_gram (a : ℝ) (x : AddCircle τ) :
    cellGram a (a + angleRep x) (profile 0) (profile x) = 1 := by
  have cancel (t : ℝ) : phase t * phase (-t) = 1 := by
    rw [← phase_add, add_neg_cancel]
    simp [phase]
  have eval (w : ℝ) : profile x w = phase (-(angleRep x * w)) := rfl
  simp only [cellGram, show a + angleRep x - a = angleRep x by ring,
    profile_zero, eval, map_one, one_mul, cancel]
  simp

/-- The singleton family is orthonormal at the reference angle. Its
repeated overlap against the constant test has the full period as limit. -/
theorem profile_limit (a : ℝ) :
    Tendsto (fun s : Finset ℤ => ∫ x : AddCircle τ,
      repeatedGram s a (profile 0) profile x) atTop (𝓝 (τ : ℂ)) := by
  have h := tested_orthonormal_overlap (ι := Unit) a (fun x _ => profile x) () () 1
    (by intro i j; cases i; cases j; simp [profile_zero])
    (by simp only [profile_gram, ContinuousMap.one_apply, mul_one]; exact continuous_const)
    (by simp only [profile_gram, ContinuousMap.one_apply, mul_one]; exact contDiff_const)
  simpa using h

/-- At angular difference π, the cells numbered 0 and 1 cancel despite
each contributing a nonzero term. -/
theorem two_cells_cancel (a : ℝ) :
    repeatedGram {0} a (profile 0) profile (π : AddCircle τ) = 1 ∧
    repeatedGram {1} a (profile 0) profile (π : AddCircle τ) = -1 ∧
    repeatedGram {0, 1} a (profile 0) profile (π : AddCircle τ) = 0 := by
  simp [repeatedGram_factor, profile_gram, windingKernel_phase, phase, Complex.exp_pi_mul_I]

end LeanHEP.Topics.StrongCP.WindingSlice.Review175
