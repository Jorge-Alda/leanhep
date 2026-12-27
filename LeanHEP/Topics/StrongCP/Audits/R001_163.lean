/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_163

/-!
# An exact centre and a mixed complement

At mass one and angle zero a single left column selects the first coordinate.
The two remaining coordinates mix with strength one. An entry outside the
selected support tests the choice of background. A separate two-dimensional
example checks the error at the splitting threshold for every real phase angle.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_163

open Matrix
open LeanHEP.Topics.StrongCP.Extensions.T001_109
open LeanHEP.Topics.StrongCP.Extensions.T001_163

def mixing : Matrix (Fin 2) (Fin 1) ℂ := !![0; 1]
def leftCol : Matrix (Fin 2) (Fin 1) ℂ := !![1; 0]
def rightCols : Matrix (Fin 1) (Fin 0) ℂ := 0

def background : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ :=
  fromBlocks !![0, 0; 0, 1/2] !![0; -1/2] !![0, 1/2] !![1/2]

/-- The selected column is orthonormal, lies in the massless kernel and admits
the displayed complementary inverse at mass one and angle zero. -/
theorem exact_frame :
    let U := chiralFrame leftCol rightCols
    Uᴴ * U = 1 ∧ block mixing 0 * U = 0 ∧
      block mixing (mass 1 0) * background = 1 - U * Uᴴ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply,
        chiralFrame, block, mass, mixing, leftCol, rightCols, background]

/-- Even where the selected row vanishes, using the identity on the complement
would give 1 in place of the true diagonal entry 1/2. -/
theorem outside_support :
    let x : Fin 2 ⊕ Fin 1 := .inl 1
    (∀ j, chiralFrame leftCol rightCols x j = 0) ∧
      (block mixing (mass 1 0))⁻¹ x x = 1/2 ∧
      (block mixing (mass 1 0))⁻¹ x x ≠ 1 := by
  dsimp only
  have hoff : ∀ j, chiralFrame leftCol rightCols (.inl 1) j = 0 := by
    rintro (j | j)
    · fin_cases j
      simp [chiralFrame, leftCol]
    · exact Fin.elim0 j
  obtain ⟨ho, hz, hc⟩ := exact_frame
  have h := exact_chiral_entry_away mixing (m := 1) one_ne_zero 0 leftCol rightCols
    background ho hz hc (.inl 1) (.inl 1) (fun j => Or.inl (hoff j))
  refine ⟨hoff, ?_⟩
  rw [h]
  norm_num [background]

/-- For unit mass and mixing i, both diagonal errors and both mixed magnitudes
are exactly one half, independently of the phase angle. -/
theorem threshold (a : ℝ) :
    let K := (splitPair 1 a Complex.I)⁻¹
    ‖K 0 0 - pairPhase (-a)‖ = 1/2 ∧ ‖K 1 1 - pairPhase a‖ = 1/2 ∧
    ‖K 0 1‖ = 1/2 ∧ ‖K 1 0‖ = 1/2 := by
  have hd := splitPair_diag_defects (m := 1) (t := Complex.I) a zero_lt_one
  have hm := splitPair_mixed_sizes (m := 1) (t := Complex.I) a zero_lt_one
  norm_num [pairDiagDefect, pairMixSize, pairDen] at hd hm
  exact ⟨hd.1, hd.2, hm⟩

/-- At simultaneous zero mass and mixing the totalized inverse gives no right inverse. -/
theorem singular_pair (a : ℝ) :
    (splitPair 0 a 0)⁻¹ = 0 ∧ splitPair 0 a 0 * (splitPair 0 a 0)⁻¹ ≠ 1 := by
  have h : (splitPair 0 a 0)⁻¹ = 0 := by simp [splitPair_massless]
  exact ⟨h, by simp [h]⟩

end LeanHEP.Topics.StrongCP.Audits.R001_163
