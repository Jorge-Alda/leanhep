/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_25

/-!
# Blind Adversarial Audit Witness for `R001-25` (Reviewing `T001-25`)

`T001-25` (`track: extension`) formalizes the local-chart spurion sign check and auxiliary-field
elimination for `Ai:2025quf#EQ-12` in `LeanHEP/Topics/StrongCP/Extensions/T001_25.lean`.
This file certifies `T001-25` by exercising its theorems across four regimes:

1. **Physical non-vacuity & sign separation (`r001_25_physical_nonvacuity`):**
   At `Nc = 3`, `N_f = 2`, `a = 1`, `f = 1`, `P = 1`, `ξ = 2`, `invariant_iff` selects
   `s = 1`, `printed_change` at `β = 1, q = 1` is `-8 ≠ 0`, and `stationary_matches` gives
   strictly different positive potentials for `s = 1` (`1/12`) vs `s = -1` (`9/12`).
2. **Load-bearing `hn : 0 < n` (`r001_25_hn_load_bearing`):**
   At `n = 0`, the invariance condition in `invariant_iff` holds for `s = -1 ≠ 1`.
3. **Load-bearing `hs : s ^ 2 = 1` (`r001_25_hs_load_bearing`):**
   At `s = 0`, `A = 1`, `P = 1`, `ξ = 0`, `q = 0`, `complete_square` fails (`0 ≠ -1/4`).
4. **Load-bearing `hA : A ≠ 0` (`r001_25_hA_load_bearing`):**
   At `A = 0`, `s = 1`, `P = 1`, `ξ = 0`, `q = 1`, Lean's `x / 0 = 0` makes the RHS of
   `complete_square` equal `0` while `sector 0 1 1 0 1 = 1`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_25

open LeanHEP.Topics.StrongCP.AuxiliaryPhase

noncomputable section

/-- Physical non-vacuity and sign-branch separation at `Nc = 3, N_f = 2, a = 1, f = 1, P = 1, ξ = 2`. -/
theorem r001_25_physical_nonvacuity :
    (∀ β q : ℝ, sector 3 1 (∑ j : Fin 2, ((0 : Fin 2 → ℝ) j + 2 * β)) (2 + 2 * (2 : ℕ) * β) q =
        sector 3 1 (∑ j : Fin 2, (0 : Fin 2 → ℝ) j) 2 q) ∧
      (sector 3 (-1) (∑ j : Fin 2, ((0 : Fin 2 → ℝ) j + 2 * 1)) (2 + 2 * (2 : ℕ) * 1) 1 -
        sector 3 (-1) (∑ j : Fin 2, (0 : Fin 2 → ℝ) j) 2 1 = -8) ∧
      (-sector (3 / (1 * 1 ^ 2)) 1 1 2 ((2 - 1 * 1) / (2 * (3 / (1 * 1 ^ 2)))) = 1 / 12) ∧
      (-sector (3 / (1 * 1 ^ 2)) (-1) 1 2 ((2 - (-1) * 1) / (2 * (3 / (1 * 1 ^ 2)))) = 3 / 4) := by
  have hinv := (invariant_iff (n := 2) (by decide) (0 : Fin 2 → ℝ) 3 1 2).mpr rfl
  have hchg := printed_change (n := 2) (0 : Fin 2 → ℝ) 3 2 1 1
  have hm1 := stationary_matches 3 1 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmm1 := stationary_matches 3 1 1 (-1) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hinv, ?_, ?_, ?_⟩
  · rw [hchg]; norm_num
  · dsimp only at hm1; rw [hm1]; norm_num
  · dsimp only at hmm1; rw [hmm1]; norm_num

/-- Load-bearing `hn : 0 < n`: at `n = 0`, invariance holds even for `s = -1 ≠ 1`. -/
theorem r001_25_hn_load_bearing (φ : Fin 0 → ℝ) (A ξ : ℝ) :
    (∀ β q : ℝ, sector A (-1) (∑ j : Fin 0, (φ j + 2 * β)) (ξ + 2 * (0 : ℕ) * β) q =
      sector A (-1) (∑ j : Fin 0, φ j) ξ q) ∧ (-1 : ℝ) ≠ 1 := by
  refine ⟨fun β q => ?_, by norm_num⟩
  simp [sector]

/-- Load-bearing `hs : s ^ 2 = 1`: at `s = 0`, `complete_square` fails (`0 ≠ -1/4`). -/
theorem r001_25_hs_load_bearing :
    sector 1 0 1 0 0 ≠
      1 * (0 - (0 - 0 * 1) / (2 * 1)) ^ 2 - (1 - 0 * 0) ^ 2 / (4 * 1) := by
  unfold sector
  norm_num

/-- Load-bearing `hA : A ≠ 0`: at `A = 0`, Lean's `x / 0 = 0` collapses the RHS to `0 ≠ 1`. -/
theorem r001_25_hA_load_bearing :
    sector 0 1 1 0 1 ≠
      0 * (1 - (0 - 1 * 1) / (2 * 0)) ^ 2 - (1 - 1 * 0) ^ 2 / (4 * 0) := by
  unfold sector
  norm_num

end

end LeanHEP.Topics.StrongCP.Audits.R001_25
