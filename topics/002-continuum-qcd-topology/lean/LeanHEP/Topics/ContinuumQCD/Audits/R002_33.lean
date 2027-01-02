/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_33

/-!
# A parity check at a quarter turn

With diagonal weight one and off-diagonal weight two, the transfer matrix at
`π / 2` squares to three times the identity. Its even and odd powers therefore
give an independent evaluation of the numerator at this angle.
-/

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_33

open Extensions.T002_33

/-- At these positive, unequal weights the matrix has trace zero and square `3 I`. -/
theorem quarterTurn_trace_and_square :
    (transferMatrix 1 2 (Real.pi / 2)).trace = 0 ∧
    transferMatrix 1 2 (Real.pi / 2) ^ 2 =
      (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor
  · rw [transferMatrix_trace]
    norm_num
  · rw [transferMatrix_sq]
    norm_num [← neg_smul]

/-- At a quarter turn the traces for lengths `2 k` and `2 k + 1` are
`2 · 3^k` and zero, respectively. -/
theorem quarterTurn_power_traces (k : ℕ) :
    (transferMatrix 1 2 (Real.pi / 2) ^ (2 * k)).trace = 2 * 3 ^ k ∧
    (transferMatrix 1 2 (Real.pi / 2) ^ (2 * k + 1)).trace = 0 := by
  have heven : transferMatrix 1 2 (Real.pi / 2) ^ (2 * k) =
      (3 : ℂ) ^ k • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pow_mul, quarterTurn_trace_and_square.2, smul_pow, one_pow]
  constructor
  · rw [heven, Matrix.trace_smul, Matrix.trace_one]
    simp [Fintype.card_fin, smul_eq_mul, mul_comm]
  · rw [pow_succ, heven, smul_mul_assoc, one_mul, Matrix.trace_smul,
      quarterTurn_trace_and_square.1, smul_zero]

/-- For lengths one and two the normalized traces at the same angle are
zero and three fifths. -/
theorem quarterTurn_normalized_values :
    normalizedTilt 1 2 1 (Real.pi / 2) = 0 ∧
    normalizedTilt 1 2 2 (Real.pi / 2) = 3 / 5 := by
  constructor
  · simp [normalizedTilt, quarterTurn_trace_and_square.1]
  · unfold normalizedTilt
    rw [(quarterTurn_power_traces 1).1, trace_pow_zero_eq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

def reviewSources : LeanProvenance where
  localDecl := ``quarterTurn_power_traces
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_33
