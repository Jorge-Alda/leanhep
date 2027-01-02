/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_231

/-!
# Adversarial Audit Witness for `T001-231` (`R001-231`)

Concrete non-vacuity, non-degeneracy, and boundary-regime witnesses certifying
`LeanHEP.Topics.StrongCP.Extensions.T001_231`:
- Concrete saddle-point elimination at `(f, a, N, K, t, P) = (2, 3, 6, 10, 1, 2)`
  confirming stationary point `q₀ = 3` (`HasDerivAt L 0 3`), stationary value
  `L 3 = 11 / 2`, and strict inequality `L 3 < L 0`.
- Concrete evaluations of `determinant_term` (at negative `l = -2`, `f = 1`, `ξ = 0`, `x = 0`)
  and `log_term` (at `P = 3, q = 5`).
- Concrete singlet-normalization checks at `(f, N, a, B, R, y) = (2, 3, 6, 5, 4, 2)`
  comparing `printed_singlet` (kinetic `1 / 4`, second difference `12`) against
  `canonical_shift` (kinetic `1 / 2`, `2 B m + 3 a / N = 16` at `m = 1` and `6` at `m = 0`).
- Concrete `phase_response` checks: `2π`-periodicity and positive curvature `1 / 2` at `0`
  for `A = ![2, 2, 2]`, `C = 2`, and constancy `energy false ![0, 2, 2] 2 0 = energy false ![0, 2, 2] 2 π`
  when a single mass coefficient vanishes.
- Sign-sensitivity boundary checks: `stationary_iff` at `D = -1 ≠ 0` with
  `(K, t, P) = (0, 2, 0)` yields a stationary point at `q = -1` with
  `Lneg (-1) = 1 > 0 = Lneg 0` (not a minimum), and `canonical_shift` at
  `(f, N, B, m) = (2, 3, 5, 1)` accepts `a ≤ 0` (`10` at `a = 0`, `0` at `a = -10`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: xhigh
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_231

open LeanHEP.Topics.StrongCP.Extensions.T001_231
open LeanHEP.Topics.StrongCP.Extensions.T001_151
open LeanHEP.Topics.StrongCP.Extensions.T001_96
open AuxiliaryPhase

/-- Concrete non-vacuity witness for `eliminate_density` at `(f, a, N, K, t, P) = (2, 3, 6, 10, 1, 2)`:
`D = 6 / (3 * 2^2) = 1 / 2`, stationary point `q₀ = 3` (`HasDerivAt L 0 3`), stationary
value `L 3 = 11 / 2`, and strict inequality `L 3 < L 0`. -/
theorem concrete_elimination_witness :
    let L : ℝ → ℝ := fun q => 10 + sector (6 / (3 * (2 : ℝ) ^ 2)) (-1) 2 1 q
    HasDerivAt L 0 3 ∧ L 3 = 11 / 2 ∧ L 3 < L 0 := by
  have h := eliminate_density (f := 2) (a := 3) (N := 6) (by norm_num) (by norm_num) (by norm_num)
    10 1 2
  dsimp only at h ⊢
  have hq : (3 : ℝ) * 2 ^ 2 / (2 * 6) * (1 + 2) = 3 := by norm_num
  have hv : (10 : ℝ) - 3 * 2 ^ 2 / (4 * 6) * (1 + 2) ^ 2 = 11 / 2 := by norm_num
  rw [hq, hv] at h
  exact ⟨(h.1 3).mpr rfl, h.2.1, h.2.2 0 (by norm_num)⟩

/-- Concrete evaluations of `determinant_term` (at negative `l = -2`, `f = 1`, `ξ = 0`, `x = 0`)
and `log_term` (at `P = 3`, `q = 5`). -/
theorem concrete_determinant_and_log_witness :
    let z := unitPhase (-(0 : ℝ)) * (vacuumMatrix (fun _ : Fin 3 => (0 : ℝ))).det
    (|(-2 : ℝ)| * (1 : ℝ) ^ 4 * (z + star z).re = 4) ∧
    (Complex.I / 2 * (5 : ℝ) * (Complex.I * (3 : ℝ) - (-Complex.I * (3 : ℝ))) = -15) := by
  constructor
  · have h := determinant_term (-2) 1 0 (fun _ : Fin 3 => (0 : ℝ))
    dsimp only at h ⊢
    rw [h]
    unfold detPotential
    norm_num
  · have h := log_term 3 5
    rw [h]
    norm_num

/-- Concrete comparison of `printed_singlet` and `canonical_shift` at `f = 2`, `N = 3`,
`a = 6`, `B = 5`, `R = 4`, `y = 2`: `printed_singlet` has kinetic coefficient `1 / 4` and
second difference `12`, while `canonical_shift` has kinetic coefficient `1 / 2`, evaluates
to `16` at `m = 1`, and evaluates to `6` in the chiral limit `m = 0`. -/
theorem concrete_singlet_normalization_witness :
    let u := 1 / (Real.sqrt 3 * (2 : ℝ))
    let W := fun s : ℝ => (6 : ℝ) * 2 ^ 2 / (4 * 3) * (4 + 3 * u * s) ^ 2
    let v := fun _ : Fin 3 => speed 3 2
    kinetic 2 (fun _ : Fin 3 => u) = 1 / 4 ∧
    W 2 + W (-2) - 2 * W 0 = 12 ∧
    kinetic 2 v = 1 / 2 ∧
    second false (masses 2 5 (fun _ : Fin 3 => 1)) (6 * 2 ^ 2 / (2 * 3)) 0 0 v = 16 ∧
    second false (masses 2 5 (fun _ : Fin 3 => 0)) (6 * 2 ^ 2 / (2 * 3)) 0 0 v = 6 := by
  have hp := printed_singlet (f := 2) (N := 3) (by norm_num) (by norm_num) 6 4 2
  have hc1 := canonical_shift (f := 2) (N := 3) (by norm_num) (by norm_num) 6 5 1
  have hc0 := canonical_shift (f := 2) (N := 3) (by norm_num) (by norm_num) 6 5 0
  dsimp only at hp hc1 hc0 ⊢
  refine ⟨hp.1, ?_, hc1.1, ?_, ?_⟩
  · rw [hp.2]; norm_num
  · rw [hc1.2]; norm_num
  · rw [hc0.2]; norm_num

/-- Concrete `phase_response` witness at `C = 2`: for `A = ![2, 2, 2]`, `energy false A 2`
is `2π`-periodic and has exact second derivative `1 / 2` at `0`; for `A₀ = ![0, 2, 2]`
(one vanishing mass coefficient), `energy false A₀ 2 0 = energy false A₀ 2 π`. -/
theorem concrete_phase_response_witness :
    let A : Fin 3 → ℝ := ![2, 2, 2]
    let A₀ : Fin 3 → ℝ := ![0, 2, 2]
    Function.Periodic (energy false A 2) (2 * Real.pi) ∧
    HasDerivAt (deriv (energy false A 2)) (1 / 2 : ℝ) 0 ∧
    energy false A₀ 2 0 = energy false A₀ 2 Real.pi := by
  intro A A₀
  have hpos := phase_response A (C := 2) (by norm_num)
  have hzero := phase_response A₀ (C := 2) (by norm_num)
  have hApos : ∀ i : Fin 3, 0 < A i := by
    intro i; fin_cases i <;> norm_num [A]
  have hcurv : (2 : ℝ) / (1 + 2 * ∑ i : Fin 3, (A i)⁻¹) = 1 / 2 := by
    simp [A, Fin.sum_univ_three]
    norm_num
  have hd := (hpos.2.1 hApos).1
  rw [hcurv] at hd
  exact ⟨hpos.1, hd, hzero.2.2 0 (by simp [A₀]) 0 Real.pi⟩

/-- Sign-sensitivity boundary witness:
1. In `stationary_iff`, negative `D = -1 ≠ 0` (at `K = 0, t = 2, P = 0`) yields a stationary
   point at `q = -1` (`HasDerivAt Lneg 0 (-1)`) with `Lneg (-1) = 1` and `Lneg 0 = 0`
   (so `q = -1` is not a minimum, showing why minimality requires `D > 0`—guaranteed in
   `eliminate_density` by `0 < f, 0 < a, 0 < N`—rather than `D ≠ 0` alone).
2. In `canonical_shift`, `a` is unrestricted (`f = 2, N = 3, B = 5, m = 1`): `a = 0` yields
   `10` and `a = -10` yields `0`. -/
theorem boundary_necessity_witness :
    let Lneg : ℝ → ℝ := fun r => 0 + sector (-1) (-1) 0 2 r
    let v := fun _ : Fin 3 => speed 3 2
    HasDerivAt Lneg 0 (-1) ∧
    Lneg (-1) = 1 ∧
    Lneg 0 = 0 ∧
    second false (masses 2 5 (fun _ : Fin 3 => 1)) (0 * 2 ^ 2 / (2 * 3)) 0 0 v = 10 ∧
    second false (masses 2 5 (fun _ : Fin 3 => 1)) ((-10) * 2 ^ 2 / (2 * 3)) 0 0 v = 0 := by
  have hst := (stationary_iff (D := -1) (by norm_num) 0 2 0 (-1)).mpr (by norm_num)
  have hc0 := canonical_shift (f := 2) (N := 3) (by norm_num) (by norm_num) 0 5 1
  have hcneg := canonical_shift (f := 2) (N := 3) (by norm_num) (by norm_num) (-10) 5 1
  dsimp only at hc0 hcneg ⊢
  refine ⟨hst, ?_, ?_, ?_, ?_⟩
  · unfold sector; norm_num
  · unfold sector; norm_num
  · rw [hc0.2]; norm_num
  · rw [hcneg.2]; norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_231
