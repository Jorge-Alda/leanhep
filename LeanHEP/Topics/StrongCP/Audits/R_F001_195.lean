import LeanHEP.Topics.StrongCP.Extensions.T001_195

/-! # Audit of the two phase weights

The sign shift can be removed before assuming anything about the square
of the algebra element. At a quarter turn, a non-involution distinguishes
the two phase conventions even when the remaining scalar inputs agree.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_195

open LeanHEP.Topics.StrongCP.Extensions
open T001_102 T001_195
open Filter Topology

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The sum-first expression uses the negative angle for either sign.
This algebraic identity also holds when one of the scalar inputs is zero. -/
theorem signed_phase (σ : ℤˣ) (g : R) (h S y : ℂ) (m θ : ℝ) :
    signedSumFirstValue σ g h S y m θ =
      S • (1 : R) + (signC σ * (h / m * y)) • chiralPhase g (-θ) := by
  have shift : chiralPhase g (-(θ + Real.pi)) = -chiralPhase g (-θ) := by
    rw [chiralPhase_eq_cos_sin, chiralPhase_eq_cos_sin, Real.cos_neg, Real.cos_neg,
      Real.sin_neg, Real.sin_neg, Real.cos_add_pi, Real.sin_add_pi]
    simp only [neg_neg, Complex.ofReal_neg, mul_neg, neg_smul]
    abel
  unfold signedSumFirstValue sumFirstValue
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [signShift, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, shift, smul_neg,
      sub_neg_eq_add, signC, Units.val_one, Int.cast_one, one_mul]
  · simp [signShift, signC, sub_eq_add_neg]

/-- At g = 2 and a quarter turn the two values have opposite imaginary parts. -/
theorem quarter_turn :
    (2 : ℂ) * 2 ≠ 1 ∧
    signedSumFirstValue 1 (2 : ℂ) 1 0 1 1 (Real.pi / 2) = 2 * Complex.I ∧
    regularLimit (2 : ℂ) 1 0 1 1 (Real.pi / 2) = -(2 * Complex.I) := by
  rw [signed_phase]
  norm_num [regularLimit, signC, chiralPhase_eq_cos_sin, mul_comm]

/-- At zero mass, totalized division removes the insertion on the Euclidean
ray at cutoff zero. The normalization is eventually nonzero for both signs. -/
theorem zero_mass_ray (σ : ℤˣ) (g h S : ℂ) (α θ : ℝ) :
    (∀ᶠ x : ℝ in atTop, signedTruncZ σ 0 1 x α θ ≠ 0) ∧
    Tendsto (fun x : ℝ => signedNormCorr σ g 0 h S 1 x 0 α θ) atTop (𝓝 S) := by
  have hr : T001_97.dirichletSum 0 (signedTwist σ α θ) ≠ 0 := by
    simp [T001_97.dirichletSum]
  simpa [regularLimit] using
    (volumeFirst_regularLimit_indep_sign σ g 0 h S 0 α θ hr).1 (κ := 1) zero_lt_one

end LeanHEP.Topics.StrongCP.Audits.R_F001_195
