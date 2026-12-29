import LeanHEP.Topics.StrongCP.Extensions.T001_197

/-!
# Endpoint tests for finite time slicing

Independent review of T001-197, linked to Ai:2024vfa#EQ-33 and Ai:2024vfa#EQ-36.
Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_197

open LeanHEP.Topics.StrongCP.Extensions.T001_197

/-- At endpoint 1 with one interior time, compare the flat terminal row,
the closing row, a reversed matrix product, and two ordinary kernel steps. -/
theorem one_interior_time :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let K : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 3, 4]
    slices P K (fun _ => 1) 1 1 = 2 ∧
    slices P K (K 1) 1 1 = 6 ∧
    ((P * K) * K) 1 1 = 0 ∧ (K ^ 2) 1 1 = 22 := by
  dsimp only
  norm_num [printed, closed, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

def columnCancellingKernel : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -1, 0]

theorem columnCancellingKernel_pow (n : ℕ) : columnCancellingKernel ^ (n + 1) = columnCancellingKernel := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [columnCancellingKernel, Matrix.mul_apply, Fin.sum_univ_two]

/-- At every positive number of interior times the printed column sums
vanish. The diagonal entry at endpoint 0 remains one, ruling out every
common normalization although all the pairwise cross differences vanish. -/
theorem zero_column_sums (n : ℕ) :
    (∀ a, slices 1 columnCancellingKernel (fun _ => 1) (n + 1) a = 0) ∧
    (columnCancellingKernel ^ (n + 2)) 0 0 = 1 ∧
    ¬ ∃ c : ℂ, ∀ a, (columnCancellingKernel ^ (n + 2)) a a =
      c * slices 1 columnCancellingKernel (fun _ => 1) (n + 1) a := by
  have hg (a : Fin 2) : slices 1 columnCancellingKernel (fun _ => 1) (n + 1) a = 0 := by
    rw [printed, one_mul, columnCancellingKernel_pow]
    fin_cases a <;> norm_num [columnCancellingKernel, Fin.sum_univ_two]
  have hd : (columnCancellingKernel ^ (n + 2)) 0 0 = 1 := by rw [columnCancellingKernel_pow (n + 1)]; rfl
  refine ⟨hg, hd, ?_⟩
  rintro ⟨c, hc⟩
  have h := hc 0
  rw [hd, hg, mul_zero] at h
  exact one_ne_zero h

end LeanHEP.Topics.StrongCP.Audits.R001_197
