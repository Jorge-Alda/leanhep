import LeanHEP.Topics.StrongCP.Extensions.T001_57

/-!
# Adversarial Audit Witness for R001-57 (Auditing T001-57)

Concrete non-vacuity, shifted-window edge case, and exceptional-locus witnesses for
`LeanHEP.Topics.StrongCP.Extensions.T001_57`:
1. Non-vacuity of `order_of_limits` at `K = {0}`, `m = 1`, `s = 0`, `t = 0`, `[a, b] = [-1, 1]`.
2. Shifted-window edge case `[1, 2]` excluding `τ' = 0`: `windowIntegral C S 1 2 0 = S`,
   confirming the contact term `C` drops when `0 ∉ [a, b]` and hence `a ≤ 0 ≤ b` is essential.
3. Half-integer twist witness (`t = 1/2`, `s = 0`, `m = 1`): `halfCoefficient 1 0 ≠ 0`,
   `Re χ_glob → -∞`, `localWindow → c + (b - a) * halfCoefficient 1 0`, and strict window-length
   dependence between `[0, 1]` and `[0, 2]`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_57

open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.LocalGlobal
open LeanHEP.Topics.StrongCP.RotorPoisson
open Filter Topology

/-- Concrete non-vacuity witness for `order_of_limits` at `K = {0}`, `m = 1`, `s = 0`, `t = 0`,
and window `[-1, 1]`. -/
theorem witness_order_of_limits_nonvacuous :
    rotorContactSusceptibility 1 ≠ 0 ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility 1) (cutoffVar {0} 1 0 0 β) β) atTop
      (𝓝 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility 1) (connected 1 β 0 0) β) atTop
      (𝓝 (rotorContactSusceptibility 1 : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility 1) (cutoffVar {0} 1 0 0 β) β (-1) 1)
      atTop (𝓝 (rotorContactSusceptibility 1 : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility 1) (connected 1 β 0 0) β (-1) 1)
      atTop (𝓝 (rotorContactSusceptibility 1 : ℂ)) := by
  have ht : ∀ r : ℤ, (0 : ℝ) ≠ (r : ℝ) + 1 / 2 := by
    intro r hr
    have h2 : (2 : ℝ) * (r : ℝ) = -1 := by linarith
    have h2' : (2 : ℤ) * r = -1 := by exact_mod_cast h2
    omega
  have hK : cutoffMoment ({0} : Finset ℤ) 0 0 0 0 ≠ 0 := by
    simp [cutoffMoment, weight]
  exact order_of_limits {0} 1 0 0 (by norm_num) ht hK (by norm_num) (by norm_num)

/-- Shifted-window edge case: for `[1, 2]` (which excludes `τ' = 0`), `windowIntegral C S 1 2 0`
drops the contact term `C` and equals `S`, confirming `a ≤ 0 ≤ b` is essential. -/
theorem witness_shifted_window_drops_contact (C S : ℂ) :
    windowIntegral C S 1 2 0 = S := by
  rw [windowIntegral_eq C S (a := 1) (b := 2) 0 (by norm_num)]
  have h0 : (0 : ℝ) ∉ Set.Icc (1 : ℝ) 2 := by norm_num
  simp [h0]
  ring

/-- Half-integer twist witness (`t = 1/2`, `s = 0`, `m = 1`): `halfCoefficient 1 0 ≠ 0`,
`Re χ_glob → -∞`, `localWindow` converges to `c + (b - a) * halfCoefficient 1 0`, and
windows `[0, 1]` and `[0, 2]` yield strictly distinct limits. -/
theorem witness_half_integer_twist_and_window_dependence :
    halfCoefficient 1 0 ≠ 0 ∧
    Tendsto (fun β => (globalSusc (rotorContactSusceptibility 1)
      (connected 1 β 0 ((0 : ℤ) + 1 / 2)) β).re) atTop atBot ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility 1)
      (connected 1 β 0 ((0 : ℤ) + 1 / 2)) β 0 1) atTop
      (𝓝 ((rotorContactSusceptibility 1 : ℂ) +
        ((1 - 0 : ℝ) : ℂ) * halfCoefficient 1 0)) ∧
    ((rotorContactSusceptibility 1 : ℂ) + ((1 - 0 : ℝ) : ℂ) * halfCoefficient 1 0 ≠
      (rotorContactSusceptibility 1 : ℂ) + ((2 - 0 : ℝ) : ℂ) * halfCoefficient 1 0) := by
  have hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * (0 : ℝ)) ≠ 0 := by
    norm_num
  have hcoeff : halfCoefficient 1 0 ≠ 0 :=
    sumFirst_half_coefficient_ne_zero 1 0 (by norm_num) hs
  exact ⟨hcoeff,
    sumFirst_half_global 1 0 0 (by norm_num) hs,
    sumFirst_half_local 1 0 0 (by norm_num) hs (by norm_num) (by norm_num),
    local_window_dependent (rotorContactSusceptibility 1) hcoeff (by norm_num)⟩

end LeanHEP.Topics.StrongCP.Audits.R001_57
