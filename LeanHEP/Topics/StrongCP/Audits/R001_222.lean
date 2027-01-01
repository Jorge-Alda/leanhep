/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_222

/-!
# Review of the cubic singlet–pion coefficients

Use masses (1, 2) and (1, 2, 4) with common B₀ = f = 1.
The value 7 tests the linear formula algebraically. It carries no small-angle
accuracy claim. The test keeps the pure singlet term as well as both pion terms.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_222

open LeanHEP.Topics.StrongCP.Extensions
open T001_222

/-- At unit field entries the charged pair contributes twice the neutral term. -/
theorem cubic_values :
    massTraceTerm 1 1 (fun i => alignedMass (![1, 2] i) (14 / 3))
        (phi2 1 1 (chargedEntry 1) (chargedEntry 1)) 3 = 140 / 9 ∧
    massTraceTerm 1 1 (fun i => alignedMass (![1, 2, 4] i) 4)
        (phi3 1 1 (chargedEntry 1) (chargedEntry 1)) 3 = 40 * (singlet3 : ℂ) / 3 := by
  have h := mass_term_pion_channels 1 1 (14 / 3) 4 one_ne_zero
    (fun i => alignedMass (![1, 2] i) (14 / 3))
    (fun i => alignedMass (![1, 2, 4] i) 4)
    (by intro i; fin_cases i <;> norm_num [alignedMass, Complex.mul_im])
    (by intro i; fin_cases i <;> norm_num [alignedMass, Complex.mul_im]) 1 1 1 1
  have hq : (singlet3 : ℂ) ^ 2 = 2 / 3 := by
    have hreal : singlet3 ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
    rw [← Complex.ofReal_pow, hreal, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_ofNat]
  rw [h.1, h.2]
  norm_num [mixedCoeff, pow_succ _ 2, hq]
  ring

/-- The nonzero ratio at angle 7 also describes the slopes at the origin.
The quotient of the values at the origin instead reduces to zero in Lean. -/
theorem ratio_and_origin :
    mixedCoeff 1 1 (linearCoeff2 1 2 7) 1 = 14 / 3 ∧
    mixedCoeff 1 1 (T001_205.linearCoeff 1 2 4 7) singlet3 = 4 * singlet3 ∧
    mixedCoeff 1 1 (T001_205.linearCoeff 1 2 4 7) singlet3 /
      mixedCoeff 1 1 (linearCoeff2 1 2 7) 1 = 6 * singlet3 / 7 ∧
    0 < 6 * singlet3 / 7 ∧ 6 * singlet3 / 7 < singlet3 ∧
    deriv (fun t => mixedCoeff 1 1 (T001_205.linearCoeff 1 2 4 t) singlet3) 0 /
      deriv (fun t => mixedCoeff 1 1 (linearCoeff2 1 2 t) 1) 0 = 6 * singlet3 / 7 ∧
    mixedCoeff 1 1 (T001_205.linearCoeff 1 2 4 0) singlet3 /
      mixedCoeff 1 1 (linearCoeff2 1 2 0) 1 = 0 := by
  have h := equal_angle_ratio (u := 1) (d := 2) (s := 4) (B := 1) (f := 1) (t := 7)
    zero_lt_one (by norm_num) (by norm_num) one_ne_zero zero_lt_one (by norm_num)
  have hs := zero_angle_slope_ratio (u := 1) (d := 2) (s := 4) (B := 1) (f := 1)
    zero_lt_one (by norm_num) (by norm_num) one_ne_zero zero_lt_one
  have hr : massRatio 1 2 4 = 6 * singlet3 / 7 := by unfold massRatio; ring
  rw [hr] at h hs
  refine ⟨?_, ?_, h.1, h.2.1, h.2.2, hs, ?_⟩ <;>
    norm_num [mixedCoeff, linearCoeff2, T001_205.linearCoeff]

end LeanHEP.Topics.StrongCP.Audits.R001_222
