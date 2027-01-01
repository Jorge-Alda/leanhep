/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_223

/-!
# A two-site check of the kinetic Gaussian

On a periodic chain of length two the two neighbours coincide. The positive
Laplacian has diagonal 2 and off-diagonal −2. The constant and alternating
columns test the uniform correction and a nonzero momentum at m = g = 1.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_223

open LeanHEP.Topics.StrongCP.Extensions.T001_223
open Modes

noncomputable section

def amplitude : ℝ := (Real.sqrt 2)⁻¹

theorem amplitude_sq : amplitude ^ 2 = 1 / 2 := by
  rw [amplitude, inv_pow, Real.sq_sqrt (by norm_num), one_div]

/-- Orthonormal real modes of the two-site chain with eigenvalues 0 and 4. -/
def chain : Modes 2 where
  zero := 0
  U := ![![amplitude, amplitude], ![amplitude, -amplitude]]
  lam := ![0, 4]
  kinetic := ![![2, -2], ![-2, 2]]
  nonneg := by intro k; fin_cases k <;> norm_num
  zero_eigenvalue := rfl
  uniform := by intro x; fin_cases x <;> norm_num [amplitude]
  orthogonal := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num [Fin.sum_univ_two] <;> nlinarith [amplitude_sq]
  orthogonal_cols := by
    intro k l
    fin_cases k <;> fin_cases l <;> norm_num [Fin.sum_univ_two] <;> nlinarith [amplitude_sq]
  eigen := by
    intro x k
    fin_cases x <;> fin_cases k <;> norm_num [Fin.sum_univ_two] <;> ring

/-- The nonuniform response retains the imaginary cross term. -/
theorem alternating_response :
    cumulant (4 + 1 ^ 2) 1 1 1 = 1 - Complex.I / 3 := by
  rw [(momentum_two_point 4 1 1 1 1).1 (by norm_num)]
  norm_num
  ring

/-- Restricting the uniform flux increases the off-diagonal scalar entry by 1/4. -/
theorem scalar_entry :
    chain.kernel (fun k => scalar 1 1 (chain.lam k)) 0 1 = 1 / 6 ∧
    chain.kernel (fun k => if k = chain.zero then 1 / 1^2 else scalar 1 1 (chain.lam k))
      0 1 = 5 / 12 := by
  rw [(chain.position_propagators 1 1 one_ne_zero 0 1).1]
  norm_num [kernel, chain, scalar, Fin.sum_univ_two]
  constructor <;> nlinarith [amplitude_sq]

/-- A singleton retains nonzero flux susceptibility under the restriction.
The whole chain has zero restricted susceptibility. -/
theorem window_values :
    let Q := chain.kernel (fun k => flux 1 1 (chain.lam k))
    let Q₀ := chain.kernel (fun k => if k = chain.zero then 0 else flux 1 1 (chain.lam k))
    window {0} Q = 2 / 3 ∧ window {0} Q₀ = 5 / 12 ∧
    window Finset.univ Q = 1 / 2 ∧ window Finset.univ Q₀ = 0 := by
  dsimp only
  rw [chain.window_susceptibility 1 1 one_ne_zero {0} (by simp),
    chain.full_susceptibility, chain.full_susceptibility]
  norm_num [window, kernel, chain, flux, Fin.sum_univ_two]
  constructor <;> nlinarith [amplitude_sq]

end

end LeanHEP.Topics.StrongCP.Audits.R001_223
