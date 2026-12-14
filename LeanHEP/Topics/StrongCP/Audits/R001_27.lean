/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_27

/-!
# Blind Adversarial Audit Witness for `R001-27` (Reviewing `T001-27`)

`T001-27` (`track: extension`) formalizes the analytic modified Bessel recurrence,
fixed-index asymptotic expansion, and fixed-`θ` Wirtinger right-handed insertion limit
classification in `LeanHEP/Topics/StrongCP/Extensions/T001_27.lean`.
This file certifies `T001-27` by exercising `AnalyticInsertion` across three regimes:

1. **Non-vacuous regular convergence at `θ = π` (`r001_27_nonvacuous_regular_pi`):**
   For `β(u) = u + 1`, `z = 1` (`z ≠ 0`, `β(|1|²) = 2 > 0`, `b' = 1`), and `θ = π` (`q = 2`
   even), `rightInsertion_limit_iff` proves `IteratedLimit` converges to `-2 ≠ 0`.
2. **Odd-denominator oscillation at `θ = 2π/3` (`r001_27_cube_root_no_limit`):**
   For `β(u) = u + 1`, `z = 1`, and `θ = 2π/3` (`q = 3` odd), `odd_denominator_no_limit`
   rules out any `IteratedLimit`, and `strictSum_rat_eq_zero_iff` confirms `N = 1` is regular
   (`strictSum ≠ 0`) while `N = 2` is exceptional (`strictSum = 0`).
3. **Zero-cutoff boundary (`r001_27_zero_cutoff_vanishes`):**
   At `N = 0`, `strictWindow 0 = ∅` and `rightInsertion β θ z 0 Ω = 0` identically,
   confirming the necessity of `0 < N`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_27

open Filter Topology Real
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion

noncomputable section

/-- Non-vacuity at `β(u) = u + 1`, `z = 1`, `θ = π` (`q = 2` even): `rightInsertion_limit_iff`
yields `IteratedLimit` equal to `-2 ≠ 0`. -/
theorem r001_27_nonvacuous_regular_pi :
    IteratedLimit (rightInsertion (fun u : ℝ => u + 1) Real.pi 1) atTop atTop (-2 : ℂ) := by
  have hz : (1 : ℂ) ≠ 0 := one_ne_zero
  have hb : HasDerivAt (fun u : ℝ => u + 1) 1 (Complex.normSq (1 : ℂ)) := by
    simpa using (hasDerivAt_id (Complex.normSq (1 : ℂ))).add_const (1 : ℝ)
  have hp : (0 : ℝ) < Complex.normSq (1 : ℂ) + 1 := by norm_num
  rw [rightInsertion_limit_iff Real.pi hz hb hp (-2 : ℂ)]
  refine ⟨fun N hN => ?_, by simp⟩
  have harg : Real.pi + (1 : ℂ).arg = 2 * Real.pi * ((1 : ℤ) : ℝ) / (2 : ℕ) := by
    simp [Complex.arg_one]
  rw [harg, ne_eq, strictSum_rat_eq_zero_iff (1 : ℤ) (q := 2) (by decide) (by decide) hN]
  rintro ⟨_, hdvd⟩
  omega

/-- Odd-denominator witness at `θ = 2π/3` (`q = 3`): no `IteratedLimit` exists, with `N = 1`
regular and `N = 2` exceptional. -/
theorem r001_27_cube_root_no_limit :
    (¬ ∃ L : ℂ, IteratedLimit (rightInsertion (fun u : ℝ => u + 1) (2 * Real.pi / 3) 1)
        atTop atTop L) ∧
      strictSum (2 * Real.pi / 3) 1 ≠ 0 ∧
      strictSum (2 * Real.pi / 3) 2 = 0 := by
  have hz : (1 : ℂ) ≠ 0 := one_ne_zero
  have hb : HasDerivAt (fun u : ℝ => u + 1) 1 (Complex.normSq (1 : ℂ)) := by
    simpa using (hasDerivAt_id (Complex.normSq (1 : ℂ))).add_const (1 : ℝ)
  have hp : (0 : ℝ) < Complex.normSq (1 : ℂ) + 1 := by norm_num
  have hphi : 2 * Real.pi / 3 + (1 : ℂ).arg = 2 * Real.pi * ((1 : ℤ) : ℝ) / (3 : ℕ) := by
    simp [Complex.arg_one]
  have hno := odd_denominator_no_limit (2 * Real.pi / 3) hz hb hp (1 : ℤ) (q := 3)
    (by decide) ⟨1, rfl⟩ (by decide) hphi
  have h2pi3 : 2 * Real.pi / 3 = 2 * Real.pi * ((1 : ℤ) : ℝ) / (3 : ℕ) := by push_cast; ring
  have h1 : strictSum (2 * Real.pi / 3) 1 ≠ 0 := by
    rw [h2pi3, ne_eq, strictSum_rat_eq_zero_iff (1 : ℤ) (q := 3) (by decide) (by decide) (by decide)]
    decide
  have h2 : strictSum (2 * Real.pi / 3) 2 = 0 := by
    rw [h2pi3, strictSum_rat_eq_zero_iff (1 : ℤ) (q := 3) (by decide) (by decide) (by decide)]
    decide
  exact ⟨hno, h1, h2⟩

/-- Zero-cutoff boundary: `strictWindow 0 = ∅` and `rightInsertion β θ z 0 Ω = 0` identically. -/
theorem r001_27_zero_cutoff_vanishes (β : ℝ → ℝ) (θ : ℝ) (z : ℂ) (Ω : ℝ) :
    strictWindow 0 = ∅ ∧ rightInsertion β θ z 0 Ω = 0 := by
  have hw : strictWindow 0 = ∅ := by
    unfold strictWindow
    ext n
    simp
  refine ⟨hw, ?_⟩
  unfold rightInsertion partition
  rw [hw]
  simp

end

end LeanHEP.Topics.StrongCP.Audits.R001_27
