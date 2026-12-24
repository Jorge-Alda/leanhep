import LeanHEP.Topics.StrongCP.Extensions.T001_144

/-!
Independent witness for R001-144, linked to Ai:2024cnp#EQ-19.
A diagonal projection selects half the vectors in each of two eigenspaces of a
unitary involution. Both traces depend on parity and their quotient is constant.

@arossia94 | gpt-6.2-astra | ultra
-/

open LeanHEP Matrix Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_136
open LeanHEP.Topics.StrongCP.Extensions.T001_144

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_144

def evolution : Matrix (Fin 6) (Fin 6) ℂ := diagonal ![1, 1, 1, 1, -1, -1]
def insertion : Matrix (Fin 6) (Fin 6) ℂ := diagonal ![1, 1, 0, 0, 1, 0]

/-- On the two eigenspaces the projection has ranks two and one, respectively. -/
theorem balanced_projection_witness :
    evolutionᴴ * evolution = 1 ∧ insertion.IsHermitian ∧ insertion * insertion = insertion ∧
    Commute insertion evolution ∧
    (∀ n : ℕ, (evolution ^ (2 * n)).trace = 6 ∧ (insertion * evolution ^ (2 * n)).trace = 3 ∧
      (evolution ^ (2 * n + 1)).trace = 2 ∧ (insertion * evolution ^ (2 * n + 1)).trace = 1) ∧
    (∀ N, traceRatio insertion evolution N = 1 / 2) ∧ GenuineConverges insertion evolution (1 / 2) := by
  have invol : evolution * evolution = 1 := by
    rw [evolution, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  have herm : evolution.IsHermitian :=
    isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp [IsSelfAdjoint]
  have traces (n : ℕ) :
      (evolution ^ (2 * n)).trace = 6 ∧ (insertion * evolution ^ (2 * n)).trace = 3 ∧
      (evolution ^ (2 * n + 1)).trace = 2 ∧ (insertion * evolution ^ (2 * n + 1)).trace = 1 := by
    rw [(swap_pow invol n).1, (swap_pow invol n).2, Matrix.mul_one]
    norm_num [evolution, insertion, diagonal_mul_diagonal, Matrix.trace, Fin.sum_univ_succ]
  have powers (N : ℕ) : (evolution ^ N).trace ≠ 0 ∧ traceRatio insertion evolution N = 1 / 2 := by
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' N
    · norm_num [traceRatio, (traces n).1, (traces n).2.1]
    · norm_num [traceRatio, (traces n).2.2.1, (traces n).2.2.2]
  refine ⟨by rw [herm.eq]; exact invol, ?_, ?_, ?_, traces, fun N => (powers N).2,
    Eventually.of_forall fun N => (powers N).1, ?_⟩
  · exact isHermitian_diagonal_iff.mpr fun i => by fin_cases i <;> simp [IsSelfAdjoint]
  · rw [insertion, diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num
  · change insertion * evolution = evolution * insertion
    rw [insertion, evolution, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  · exact tendsto_const_nhds.congr fun N => (powers N).2.symm

def balanced_projection_witness_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Audits.R001_144.balanced_projection_witness"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 144
    lineEnd := 151
    latexLabel := some "path:integral:standard"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Audits.R001_144
