import LeanHEP.Topics.StrongCP.Extensions.T001_95

/-!
# Review of the complex-mass block and Pauli contraction

The spectral sum below is the two-dimensional expression in Lean. The mode sum
in Ai:2020ptm, `CPlimits.tex` L693–694, runs over positive frequencies.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_95

open LeanHEP.Topics.StrongCP.Extensions.T001_95
open Complex Matrix

/-- At zero frequency the totalized common prefactor sets both columns to zero. -/
theorem printed_sum_zero_frequency (a b : ℝ) : specSumPrinted 0 a b = 0 := by
  have hv (p : Bool) : vPrinted 0 b p = 0 := by
    ext j
    fin_cases j <;> simp [vPrinted, csqrt_zero]
  ext i j
  simp [specSumPrinted, hv, houter]

/-- The printed spectral sum fails the left-inverse test throughout the real parameter space. -/
theorem printed_sum_ne_left_inverse (ω a b : ℝ) :
    specSumPrinted ω a b * blockA ω a b ≠ 1 := by
  by_cases hω : ω = 0
  · subst ω
    simp [printed_sum_zero_frequency]
  by_cases hb : b = 0
  · subst b
    exact (printed_v_b_zero (a := a) hω).2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := printed_v_properties (a := a) hω hb
  exact h

/-- Components of the two-form with E₁₄ = E₂₃ = 1 in the ordered basis (4,1,2,3). -/
private def reorderedForm : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- For these components the Pauli contraction is supported in the positive chiral block. -/
theorem reordered_pauli_blocks :
    let B := pauliProd reorderedForm
    B = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -2; 0, 0, -2, 0] ∧
    tens projPlus (1 : ℂ) * B = B ∧ tens projMinus (1 : ℂ) * B = 0 := by
  intro B
  have hanti (m n : Fin 4) : reorderedForm m n = -reorderedForm n m := by
    fin_cases m <;> fin_cases n <;> norm_num [reorderedForm]
  have hB : B = !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -2; 0, 0, -2, 0] := by
    dsimp only [B]
    rw [pauliProd_eq_six hanti]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [tens, gammaE, reorderedForm, Matrix.mul_apply, Fin.sum_univ_four,
        mul_add, Complex.I_mul_I]
  refine ⟨hB, ?_, ?_⟩ <;> rw [hB] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [tens, projPlus, projMinus, gamma5, Matrix.mul_apply, Fin.sum_univ_four]

end LeanHEP.Topics.StrongCP.Audits.R001_95
