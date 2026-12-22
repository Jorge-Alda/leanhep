import LeanHEP.Topics.StrongCP.Extensions.T001_113

/-!
# A single link with permutation group S₃

We compare the full average and the average with one endpoint fixed. We use
identity transfer to test the distinction between zero and positive numbers
of time steps in Ai:2024cnp#EQ-19 (reply_to_recents.tex L144–151).
-/

open Matrix
open LeanHEP.Topics.StrongCP.Extensions.T001_113

namespace LeanHEP.Topics.StrongCP.Audits.R001_113

/-- Each transition has weight 1/6 with either choice of endpoint average. -/
theorem edge_entry (x y : Equiv.Perm (Fin 3)) :
    fullEdge _ x y = 1/6 ∧ sourceFixed _ x y = 1/6 := by
  rw [fullEdge_eq]
  have h : sourceFixed _ x y = 1/6 := by
    simp only [sourceFixed, Matrix.of_apply, edge_sum, mul_one]
    norm_num [Fintype.card_perm, Nat.factorial]
  exact ⟨h, h⟩

/-- With identity transfer, the trace is six at zero steps and one at
every positive number of steps. -/
theorem trace_by_steps :
    let P := fullEdge (Equiv.Perm (Fin 3))
    (P ^ 0).trace = 6 ∧ ∀ n : ℕ, (P ^ (n + 1)).trace = 1 := by
  let G := Equiv.Perm (Fin 3)
  have hc : Fintype.card G = 6 := by simp [G, Fintype.card_perm, Nat.factorial]
  have he (x y : G) : fullEdge G x y = 1/6 := (edge_entry x y).1
  have hi : fullEdge G * fullEdge G = fullEdge G := by
    ext x y
    simp only [Matrix.mul_apply, he, Finset.sum_const,
      Finset.card_univ, hc, nsmul_eq_mul]
    norm_num
  have hp (n : ℕ) : fullEdge G ^ (n + 1) = fullEdge G := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ _ (n + 1), ih, hi]
  dsimp only
  constructor
  · simp [Matrix.trace_one, Fintype.card_perm, Nat.factorial]
  · intro n
    change (fullEdge G ^ (n + 1)).trace = 1
    rw [hp, fullEdge_trace]

end LeanHEP.Topics.StrongCP.Audits.R001_113
