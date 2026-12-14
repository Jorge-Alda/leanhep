/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_28

/-!
# Blind Adversarial Audit Witness for `R001-28` (Reviewing `T001-28`)

`T001-28` (`track: extension`) formalizes the independent vs. total finite-charge summation
domains, unequal volume-first limits at `θ = π/3`, first-moment shift on cancelling windows,
and odd-denominator failure of the outer limit in `LeanHEP/Topics/StrongCP/Extensions/T001_28.lean`.
This file certifies `T001-28` by exercising `ChargeCutoff` across three regimes:

1. **Load-bearing `h ≠ 0` in `no_outer` (`r001_28_h_zero_converges_at_odd_root`):**
   At `h = 0` and `θ = 2π/3` (`q = 3` odd), `total_regular` and `total_at_zero` give the
   same inner limit `K.w a 0 * exp(-a)` for every `N : ℕ`, so `IteratedLimit` **exists**
   (proving `hh : h ≠ 0` in `no_outer` is strictly load-bearing).
2. **Unequal limits & distinct domains at `θ = π/3` (`r001_28_pi_div_3_separation`):**
   Exercises `different_limits` at `b = 1` and `distinct_domains` at `N = 1`.
3. **Zero-angle coincidence (`r001_28_zero_angle_coincide`):**
   At `θ = 0`, `independent_limit` and `total_limit` both converge to `K.w a 0 * exp(-a)`,
   showing that a nonzero angle (like `θ = π/3`) is needed to separate the two regulators.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_28

open Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.ChargeCutoff

noncomputable section

/-- Load-bearing `h ≠ 0` check: at `h = 0`, even for the odd root of unity `θ = 2π/3`
where `phaseWindowSum θ N = 0` infinitely often, `total_regular` and `total_at_zero` both
yield the same inner limit `K.w a 0 * exp(-a)` for every `N`, so `IteratedLimit` exists. -/
theorem r001_28_h_zero_converges_at_odd_root (K : Kernel) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IteratedLimit (fun N x => total (2 * Real.pi / 3) N (inserted K a b 0) (K.w x) /
        total (2 * Real.pi / 3) N (K.w (a + b)) (K.w x)) atTop atTop
      (K.w a 0 * (Real.exp (-a) : ℂ)) := by
  refine ⟨fun _ => K.w a 0 * (Real.exp (-a) : ℂ), Eventually.of_forall fun N => ?_,
    tendsto_const_nhds⟩
  by_cases hN : phaseWindowSum (2 * Real.pi / 3) N = 0
  · have h0 := total_at_zero K a b (2 * Real.pi / 3) ha hb 0 N hN
    simpa only [Int.cast_zero, mul_zero, zero_mul, add_zero, mul_one] using h0
  · exact total_regular K a b (2 * Real.pi / 3) ha hb 0 N hN

/-- Direct witness of the two unequal limits at `θ = π/3`, `a = b = 1` and distinct
summation domains at `N = 1`. -/
theorem r001_28_pi_div_3_separation (K : Kernel) :
    (1 : ℤ) ∈ sectorWindow 1 ∧ (2 : ℤ) ∉ sectorWindow 1 ∧
      K.w 1 0 * (Real.exp (-(1 / 2)) : ℂ) ≠ K.w 1 0 * (Real.exp (-1) : ℂ) := by
  have hd := distinct_domains 1 one_pos
  have hdiff := different_limits K 1 one_pos
  exact ⟨hd.1, by simpa using hd.2.2, hdiff.2.2⟩

/-- At `θ = 0`, `independent_limit` and `total_limit` both converge to `K.w a 0 * exp(-a)`. -/
theorem r001_28_zero_angle_coincide (K : Kernel) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IteratedLimit (fun N x => independent 0 N N (inserted K a b 0) (K.w x) /
        independent 0 N N (K.w (a + b)) (K.w x)) atTop atTop
      (K.w a 0 * (Real.exp (-a) : ℂ)) ∧
      IteratedLimit (fun N x => total 0 N (inserted K a b 0) (K.w x) /
        total 0 N (K.w (a + b)) (K.w x)) atTop atTop
      (K.w a 0 * (Real.exp (-a) : ℂ)) := by
  have hind := independent_limit K a b 0 ha hb
  rw [Real.cos_zero, mul_one] at hind
  have htot : IteratedLimit (fun N x => total 0 N (inserted K a b 0) (K.w x) /
      total 0 N (K.w (a + b)) (K.w x)) atTop atTop (K.w a 0 * (Real.exp (-a) : ℂ)) := by
    refine total_limit K a b 0 ha hb (Eventually.of_forall fun N => ?_)
    unfold phaseWindowSum sectorWindow
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
      Int.card_Icc, nsmul_eq_mul, mul_one]
    have hne : ((N : ℤ) + 1 - -(N : ℤ)).toNat ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr hne
  exact ⟨hind, htot⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_28
