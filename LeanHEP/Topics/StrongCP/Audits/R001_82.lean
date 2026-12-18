import LeanHEP.Topics.StrongCP.Extensions.T001_82

/-! # A two-point limit and a damped diagonal insertion for the spectrum Eₙ = n -/

namespace LeanHEP.Topics.StrongCP.Audits.R001_82

open LeanHEP.Topics.StrongCP.SpectralProjection
open LeanHEP.Topics.StrongCP.Insertion.MultiTimeAndUnbounded
open Filter Topology
open scoped InnerProductSpace NNReal

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : HilbertBasis ℕ ℂ H)

/-- The first insertion takes the ground vector to the first excited vector.
The second returns it to the ground vector after propagation for time τ. -/
theorem excitedIntermediateState (τ : ℝ≥0) :
    Tendsto (twoPointRatio e (fun n => (n : ℝ)) (by simp)
      (InnerProductSpace.rankOne ℂ (e 0) (e 1))
      (InnerProductSpace.rankOne ℂ (e 1) (e 0)) (e 0) (e 0) τ)
      atTop (𝓝 (Real.exp (-(τ : ℝ)) : ℂ)) := by
  have hself (n : ℕ) : ⟪e n, e n⟫_ℂ = 1 := by
    rw [orthonormal_iff_ite.mp e.orthonormal]; simp
  have hlim := (twoPoint_vacuum_limit e (fun n => (n : ℝ)) (by simp)
    (InnerProductSpace.rankOne ℂ (e 0) (e 1))
    (InnerProductSpace.rankOne ℂ (e 1) (e 0)) (e 0) (e 0) τ
    (by intro n hn; exact_mod_cast hn) (by rw [hself]; norm_num)).2
  simpa [InnerProductSpace.rankOne_apply, shiftedEvolution, evolution_basis,
    weight, inner_smul_right, e.orthonormal.norm_eq_one] using hlim

/-- A bandwidth-zero insertion whose diagonal entries grow linearly. -/
def linearDiagonal : BandLimitedPolyOp (fun n => (n : ℝ)) where
  a m n := if m = n then (n : ℂ) else 0
  B := 0
  C := 1
  p := 1
  hC := zero_le_one
  hband m n h := ite_eq_right (by rintro rfl; simp at h)
  hpoly m n := by
    split_ifs with h
    · subst m
      simp [abs_of_nonneg, Nat.cast_nonneg]
      positivity
    · simp only [norm_zero, one_mul, pow_one]; positivity

/-- At every positive time the bounded operator has diagonal entry n exp(-nT). -/
theorem dampedLinearDiagonal (T : ℝ≥0) (hT : 0 < T) (n : ℕ) :
    ⟪e n, linearDiagonal.dampedOp e (by simp) T hT (e n)⟫_ℂ =
      (n : ℂ) * (Real.exp (-((n : ℝ) * T)) : ℂ) := by
  rw [BandLimitedPolyOp.dampedOp_matrix_elem]
  simp only [linearDiagonal, ↓reduceIte]
  rw [mul_comm _ (n : ℂ), mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

end
end LeanHEP.Topics.StrongCP.Audits.R001_82
