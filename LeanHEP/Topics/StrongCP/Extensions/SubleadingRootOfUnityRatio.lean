/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Common.Regime
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs

/-!
# Fixed-Cutoff Large-Volume Limits of the Shifted Sector Ratio at `w = exp(2πi/3)` (`Ai:2024cnp`)

Analyzes the shifted left-projector sector ratio
`shiftedRatio b w N x := (∑_{|n| ≤ N} w^n b(n+1, x)) / (∑_{|n| ≤ N} w^n b(n, x))`
at the primitive cube root of unity `w = exp(2πi/3)`, corresponding to `Ai:2024cnp`
(`cpconservation.tex:L502-L523` `psipsibarDeltan` and `L539-L553` `Z:Bessel`, `correlation:function`).

**Scope & Explicit Hypotheses:**
The leading (`b n x → 1`) and subleading (`x * (b n x - 1) → -n^2 / 2`) large-volume asymptotic
properties of the normalized sector weights `b n x` (abstracting `I_n(x) / I_0(x) = 1 - n^2 / (2x) + O(x^{-2})`)
enter as explicit hypotheses in `SubleadingSectorAsymptotic` rather than deriving modified-Bessel
asymptotics directly.

**Main Results (`0 sorryAx`):**
1. Leading phase sum: `phaseSum (3k) = 1`, `phaseSum (3k+1) = 0`, `phaseSum (3k+2) = -1`.
2. Fixed-cutoff `x → ∞` limits across residue classes of `N mod 3`:
   - `N = 3k`: `shiftedRatio b omega3 (3k) x → 1` (with denominator eventually nonzero).
   - `N = 3k + 2`: `shiftedRatio b omega3 (3k + 2) x → 1` (with denominator eventually nonzero).
   - `N = 3k + 1`: the leading phase sum vanishes, so the subleading `O(1/x)` terms dominate:
     the subleading denominator equals `(2k + 1) / 2 ≠ 0` (hence the denominator is still
     eventually nonzero for large `x`) and the subleading numerator equals
     `((2k + 1) / 2) * (1 - 2i√3)`, yielding `shiftedRatio b omega3 (3k + 1) x → 1 - 2i√3`.
3. Non-existence of the outer cutoff limit: since the fixed-cutoff limit sequence is strictly
   3-periodic (`1, 1 - 2i√3, 1, ...`) with `1 - 2i√3 ≠ 1`,
   `¬ ∃ L : ℂ, IteratedLimit (shiftedRatio b omega3) Filter.atTop Filter.atTop L`.
4. Non-vacuity witness: `toyBesselModel n x := 1 - n^2 / (2x)` satisfies
   `SubleadingSectorAsymptotic`.
-/

namespace LeanHEP.Topics.StrongCP.SubleadingRootOfUnity

open Filter Topology

noncomputable section

/-- Primitive cube root of unity `w = exp(2πi/3)`. -/
def omega3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Explicit leading and subleading `O(1/x)` asymptotic hypotheses for normalized sector weights
`b : ℤ → ℝ → ℂ`, abstracting `I_n(x) / I_0(x) = 1 - n^2 / (2x) + o(1/x)` as `x → ∞`. -/
structure SubleadingSectorAsymptotic (b : ℤ → ℝ → ℂ) : Prop where
  tendsto_one : ∀ n : ℤ, Tendsto (fun x => b n x) atTop (𝓝 (1 : ℂ))
  subleading_quad : ∀ n : ℤ,
    Tendsto (fun x : ℝ => (x : ℂ) * (b n x - 1)) atTop (𝓝 (-((n : ℂ) ^ 2) / 2))

/-- Symmetric integer summation window `[-N, N] ⊆ ℤ`. -/
def symWindow (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Numerator of the shifted sector ratio at cutoff `N` and parameter `x`. -/
def shiftedNum (b : ℤ → ℝ → ℂ) (w : ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ symWindow N, w ^ n * b (n + 1) x

/-- Denominator of the shifted sector ratio at cutoff `N` and parameter `x`. -/
def shiftedDen (b : ℤ → ℝ → ℂ) (w : ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ symWindow N, w ^ n * b n x

/-- Shifted sector ratio `(∑_{|n| ≤ N} w^n b(n+1, x)) / (∑_{|n| ≤ N} w^n b(n, x))`. -/
def shiftedRatio (b : ℤ → ℝ → ℂ) (w : ℂ) (N : ℕ) (x : ℝ) : ℂ :=
  shiftedNum b w N x / shiftedDen b w N x

/-- Leading phase sum `∑_{|n| ≤ N} w^n` at `w = exp(2πi/3)`. -/
def phaseSum (N : ℕ) : ℂ :=
  ∑ n ∈ symWindow N, omega3 ^ n

/-- Subleading numerator sum `∑_{|n| ≤ N} w^n * (-(n+1)^2 / 2)` at `w = exp(2πi/3)`. -/
def subNum (N : ℕ) : ℂ :=
  ∑ n ∈ symWindow N, omega3 ^ n * (-(((n + 1 : ℤ) : ℂ) ^ 2) / 2)

/-- Subleading denominator sum `∑_{|n| ≤ N} w^n * (-n^2 / 2)` at `w = exp(2πi/3)`. -/
def subDen (N : ℕ) : ℂ :=
  ∑ n ∈ symWindow N, omega3 ^ n * (-((n : ℂ) ^ 2) / 2)

/-! ### Algebraic Identities for `omega3 = exp(2πi/3)` -/

lemma omega3_eq_cos_sin :
    omega3 = (-(1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  unfold omega3
  have harg : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

lemma omega3_ne_zero : omega3 ≠ 0 :=
  Complex.exp_ne_zero _

lemma omega3_cube : omega3 ^ 3 = 1 := by
  unfold omega3
  rw [← Complex.exp_natCast_mul]
  have h : (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

lemma one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  have h : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    linear_combination omega3_cube
  have hne : omega3 - 1 ≠ 0 := by
    intro h0
    have h1 : omega3 = 1 := sub_eq_zero.mp h0
    have him := congrArg Complex.im (h1.symm.trans omega3_eq_cos_sin)
    simp at him
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  exact (mul_eq_zero.mp h).resolve_left hne

lemma omega3_sq_eq : omega3 ^ 2 = -1 - omega3 := by
  linear_combination one_add_omega3_add_sq

lemma omega3_inv_eq : omega3⁻¹ = omega3 ^ 2 := by
  have h : omega3 * omega3 ^ 2 = 1 := by
    simpa [pow_succ, mul_comm] using omega3_cube
  exact inv_eq_of_mul_eq_one_right h

lemma neg_one_sub_four_omega3 :
    (-1 : ℂ) - 4 * omega3 = 1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) := by
  rw [omega3_eq_cos_sin]
  push_cast
  ring

lemma subleading_limit_ne_one :
    (1 : ℂ) - 2 * Complex.I * (Real.sqrt 3 : ℂ) ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp at him

lemma omega3_zpow_three_mul (k : ℕ) : omega3 ^ ((3 * k : ℕ) : ℤ) = 1 := by
  rw [zpow_natCast, pow_mul, omega3_cube, one_pow]

lemma omega3_zpow_neg_three_mul (k : ℕ) : omega3 ^ (-((3 * k : ℕ) : ℤ)) = 1 := by
  rw [zpow_neg, omega3_zpow_three_mul, inv_one]

lemma omega3_zpow_three_mul_add_one (k : ℕ) :
    omega3 ^ ((3 * k + 1 : ℕ) : ℤ) = omega3 := by
  push_cast
  rw [zpow_add₀ omega3_ne_zero, zpow_one]
  simpa using congrArg (· * omega3) (omega3_zpow_three_mul k)

lemma omega3_zpow_neg_three_mul_add_one (k : ℕ) :
    omega3 ^ (-((3 * k + 1 : ℕ) : ℤ)) = omega3 ^ 2 := by
  rw [zpow_neg, omega3_zpow_three_mul_add_one, omega3_inv_eq]

lemma omega3_zpow_three_mul_add_two (k : ℕ) :
    omega3 ^ ((3 * k + 2 : ℕ) : ℤ) = omega3 ^ 2 := by
  push_cast
  rw [zpow_add₀ omega3_ne_zero]
  have h3 : omega3 ^ ((3 : ℤ) * (k : ℤ)) = 1 := by
    simpa using omega3_zpow_three_mul k
  have h2 : omega3 ^ (2 : ℤ) = omega3 ^ 2 := rfl
  rw [h3, h2, one_mul]

lemma omega3_zpow_neg_three_mul_add_two (k : ℕ) :
    omega3 ^ (-((3 * k + 2 : ℕ) : ℤ)) = omega3 := by
  rw [zpow_neg, omega3_zpow_three_mul_add_two]
  have h : omega3 ^ 2 * omega3 = 1 := by
    simpa [pow_succ] using omega3_cube
  exact inv_eq_of_mul_eq_one_right h

/-! ### Symmetric Window Recurrence and Closed-Form Sums -/

lemma sum_symWindow_succ (f : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ symWindow (N + 1), f n =
      f (-((N + 1 : ℕ) : ℤ)) + f ((N + 1 : ℕ) : ℤ) + ∑ n ∈ symWindow N, f n := by
  have hstep : symWindow (N + 1) =
      insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (symWindow N)) := by
    ext n
    simp only [symWindow, Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hstep, Finset.sum_insert, Finset.sum_insert, add_assoc]
  · simp only [symWindow, Finset.mem_Icc]
    omega
  · simp only [symWindow, Finset.mem_insert, Finset.mem_Icc]
    omega

lemma phaseSum_zero : phaseSum 0 = 1 := by
  unfold phaseSum symWindow
  simp

lemma phaseSum_three_mul (k : ℕ) : phaseSum (3 * k) = 1 := by
  induction k with
  | zero => exact phaseSum_zero
  | succ k ih =>
    have h1 : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
    have h2 : 3 * k + 2 = (3 * k + 1) + 1 := by omega
    have h3 : 3 * k + 1 = 3 * k + 1 := rfl
    unfold phaseSum at ih ⊢
    rw [h1, sum_symWindow_succ, h2, sum_symWindow_succ, sum_symWindow_succ]
    have h3k3 : (3 * k + 2 + 1 : ℕ) = 3 * (k + 1) := by omega
    rw [h3k3, omega3_zpow_neg_three_mul, omega3_zpow_three_mul,
      omega3_zpow_neg_three_mul_add_two, omega3_zpow_three_mul_add_two,
      omega3_zpow_neg_three_mul_add_one, omega3_zpow_three_mul_add_one, ih]
    linear_combination 2 * one_add_omega3_add_sq

lemma phaseSum_three_mul_add_one (k : ℕ) : phaseSum (3 * k + 1) = 0 := by
  unfold phaseSum
  rw [sum_symWindow_succ]
  have ih := phaseSum_three_mul k
  unfold phaseSum at ih
  rw [omega3_zpow_neg_three_mul_add_one, omega3_zpow_three_mul_add_one, ih]
  linear_combination one_add_omega3_add_sq

lemma phaseSum_three_mul_add_two (k : ℕ) : phaseSum (3 * k + 2) = -1 := by
  have h2 : 3 * k + 2 = (3 * k + 1) + 1 := by omega
  unfold phaseSum
  rw [h2, sum_symWindow_succ]
  have ih := phaseSum_three_mul_add_one k
  unfold phaseSum at ih
  rw [← h2, omega3_zpow_neg_three_mul_add_two, omega3_zpow_three_mul_add_two, ih]
  linear_combination one_add_omega3_add_sq

lemma subDen_one : subDen 1 = 1 / 2 := by
  unfold subDen symWindow
  have hset : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [zpow_neg_one, omega3_inv_eq, zpow_zero, zpow_one]
  push_cast
  linear_combination -(1 / 2 : ℂ) * one_add_omega3_add_sq

lemma subDen_three_mul_add_one (k : ℕ) :
    subDen (3 * k + 1) = ((2 * k + 1 : ℕ) : ℂ) / 2 := by
  induction k with
  | zero =>
    simpa using subDen_one
  | succ k ih =>
    have h4 : 3 * (k + 1) + 1 = (3 * k + 3) + 1 := by omega
    have h3 : 3 * k + 3 = (3 * k + 2) + 1 := by omega
    have h2 : 3 * k + 2 = (3 * k + 1) + 1 := by omega
    have h3k3 : (3 * k + 2 + 1 : ℕ) = 3 * (k + 1) := by omega
    have h3k4 : (3 * k + 3 + 1 : ℕ) = 3 * (k + 1) + 1 := by omega
    unfold subDen at ih ⊢
    rw [h4, sum_symWindow_succ, h3, sum_symWindow_succ, h2, sum_symWindow_succ]
    rw [h3k4, h3k3,
      omega3_zpow_neg_three_mul_add_one, omega3_zpow_three_mul_add_one,
      omega3_zpow_neg_three_mul, omega3_zpow_three_mul,
      omega3_zpow_neg_three_mul_add_two, omega3_zpow_three_mul_add_two, ih,
      omega3_sq_eq]
    push_cast
    ring

lemma subNum_one : subNum 1 = (1 / 2 : ℂ) * (-1 - 4 * omega3) := by
  unfold subNum symWindow
  have hset : Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [zpow_zero, zpow_one]
  norm_num
  ring

lemma subNum_three_mul_add_one (k : ℕ) :
    subNum (3 * k + 1) = (((2 * k + 1 : ℕ) : ℂ) / 2) * (-1 - 4 * omega3) := by
  induction k with
  | zero =>
    simpa using subNum_one
  | succ k ih =>
    have h4 : 3 * (k + 1) + 1 = (3 * k + 3) + 1 := by omega
    have h3 : 3 * k + 3 = (3 * k + 2) + 1 := by omega
    have h2 : 3 * k + 2 = (3 * k + 1) + 1 := by omega
    have h3k3 : (3 * k + 2 + 1 : ℕ) = 3 * (k + 1) := by omega
    have h3k4 : (3 * k + 3 + 1 : ℕ) = 3 * (k + 1) + 1 := by omega
    unfold subNum at ih ⊢
    rw [h4, sum_symWindow_succ, h3, sum_symWindow_succ, h2, sum_symWindow_succ]
    rw [h3k4, h3k3,
      omega3_zpow_neg_three_mul_add_one, omega3_zpow_three_mul_add_one,
      omega3_zpow_neg_three_mul, omega3_zpow_three_mul,
      omega3_zpow_neg_three_mul_add_two, omega3_zpow_three_mul_add_two, ih,
      omega3_sq_eq]
    push_cast
    ring

lemma subDen_three_mul_add_one_ne_zero (k : ℕ) : subDen (3 * k + 1) ≠ 0 := by
  rw [subDen_three_mul_add_one]
  refine div_ne_zero ?_ (by norm_num)
  exact Nat.cast_ne_zero.mpr (by omega)

/-! ### Fixed-Cutoff `x → ∞` Limits Across Residue Classes `N mod 3` -/

lemma shiftedNum_tendsto_phaseSum {b : ℤ → ℝ → ℂ} (hb : SubleadingSectorAsymptotic b) (N : ℕ) :
    Tendsto (fun x => shiftedNum b omega3 N x) atTop (𝓝 (phaseSum N)) := by
  unfold shiftedNum phaseSum
  refine tendsto_finsetSum _ fun n _ => ?_
  simpa only [mul_one] using (hb.tendsto_one (n + 1)).const_mul (omega3 ^ n)

lemma shiftedDen_tendsto_phaseSum {b : ℤ → ℝ → ℂ} (hb : SubleadingSectorAsymptotic b) (N : ℕ) :
    Tendsto (fun x => shiftedDen b omega3 N x) atTop (𝓝 (phaseSum N)) := by
  unfold shiftedDen phaseSum
  refine tendsto_finsetSum _ fun n _ => ?_
  simpa only [mul_one] using (hb.tendsto_one n).const_mul (omega3 ^ n)

/-- For `N = 3k`, `phaseSum (3k) = 1 ≠ 0`, so the fixed-cutoff large-volume limit is `1`. -/
theorem shiftedRatio_tendsto_zero_mod_three {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (k : ℕ) :
    Tendsto (fun x => shiftedRatio b omega3 (3 * k) x) atTop (𝓝 (1 : ℂ)) := by
  have hNum := shiftedNum_tendsto_phaseSum hb (3 * k)
  have hDen := shiftedDen_tendsto_phaseSum hb (3 * k)
  rw [phaseSum_three_mul] at hNum hDen
  have h := hNum.div hDen one_ne_zero
  rw [div_one] at h
  exact h

/-- For `N = 3k + 2`, `phaseSum (3k + 2) = -1 ≠ 0`, so the fixed-cutoff large-volume limit is `1`. -/
theorem shiftedRatio_tendsto_two_mod_three {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (k : ℕ) :
    Tendsto (fun x => shiftedRatio b omega3 (3 * k + 2) x) atTop (𝓝 (1 : ℂ)) := by
  have hNum := shiftedNum_tendsto_phaseSum hb (3 * k + 2)
  have hDen := shiftedDen_tendsto_phaseSum hb (3 * k + 2)
  rw [phaseSum_three_mul_add_two] at hNum hDen
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  have h := hNum.div hDen hne
  rw [div_self hne] at h
  exact h

lemma mul_shiftedNum_tendsto_subNum {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (k : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ) * shiftedNum b omega3 (3 * k + 1) x) atTop
      (𝓝 (subNum (3 * k + 1))) := by
  have hphase : ∑ n ∈ symWindow (3 * k + 1), omega3 ^ n = 0 := phaseSum_three_mul_add_one k
  have heq : ∀ x : ℝ, (x : ℂ) * shiftedNum b omega3 (3 * k + 1) x =
      ∑ n ∈ symWindow (3 * k + 1), omega3 ^ n * ((x : ℂ) * (b (n + 1) x - 1)) := by
    intro x
    unfold shiftedNum
    have hsub : ∑ n ∈ symWindow (3 * k + 1), omega3 ^ n * (b (n + 1) x - 1) =
        ∑ n ∈ symWindow (3 * k + 1), omega3 ^ n * b (n + 1) x := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hphase, sub_zero]
    rw [← hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  simp_rw [heq]
  unfold subNum
  refine tendsto_finsetSum _ fun n _ => ?_
  have hterm := (hb.subleading_quad (n + 1)).const_mul (omega3 ^ n)
  exact hterm

lemma mul_shiftedDen_tendsto_subDen {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (k : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ) * shiftedDen b omega3 (3 * k + 1) x) atTop
      (𝓝 (subDen (3 * k + 1))) := by
  have hphase : ∑ n ∈ symWindow (3 * k + 1), omega3 ^ n = 0 := phaseSum_three_mul_add_one k
  have heq : ∀ x : ℝ, (x : ℂ) * shiftedDen b omega3 (3 * k + 1) x =
      ∑ n ∈ symWindow (3 * k + 1), omega3 ^ n * ((x : ℂ) * (b n x - 1)) := by
    intro x
    unfold shiftedDen
    have hsub : ∑ n ∈ symWindow (3 * k + 1), omega3 ^ n * (b n x - 1) =
        ∑ n ∈ symWindow (3 * k + 1), omega3 ^ n * b n x := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hphase, sub_zero]
    rw [← hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  simp_rw [heq]
  unfold subDen
  refine tendsto_finsetSum _ fun n _ => ?_
  exact (hb.subleading_quad n).const_mul (omega3 ^ n)

/-- For `N = 3k + 1`, the leading phase sum vanishes (`phaseSum (3k + 1) = 0`), so the
subleading `O(1/x)` terms govern the limit: `shiftedRatio b omega3 (3k + 1) x → 1 - 2i√3`
(with denominator asymptotically `(2k + 1) / (2x) ≠ 0`). -/
theorem shiftedRatio_tendsto_one_mod_three {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (k : ℕ) :
    Tendsto (fun x => shiftedRatio b omega3 (3 * k + 1) x) atTop
      (𝓝 ((1 : ℂ) - 2 * Complex.I * (Real.sqrt 3 : ℂ))) := by
  have hxNum := mul_shiftedNum_tendsto_subNum hb k
  have hxDen := mul_shiftedDen_tendsto_subDen hb k
  have hdiv : Tendsto
      (fun x : ℝ =>
        ((x : ℂ) * shiftedNum b omega3 (3 * k + 1) x) /
          ((x : ℂ) * shiftedDen b omega3 (3 * k + 1) x))
      atTop (𝓝 (subNum (3 * k + 1) / subDen (3 * k + 1))) :=
    hxNum.div hxDen (subDen_three_mul_add_one_ne_zero k)
  have hval : subNum (3 * k + 1) / subDen (3 * k + 1) =
      (1 : ℂ) - 2 * Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [subNum_three_mul_add_one, subDen_three_mul_add_one]
    have hne : (((2 * k + 1 : ℕ) : ℂ) / 2) ≠ 0 := by
      refine div_ne_zero ?_ (by norm_num)
      exact Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel_left₀ _ hne, neg_one_sub_four_omega3]
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  exact mul_div_mul_left _ _ hxC

/-- The denominator `shiftedDen b omega3 N x` is eventually nonzero for every cutoff `N : ℕ`
(by the leading phase sum for `N ≡ 0, 2 mod 3`, and by `subDen (3k + 1) = (2k + 1)/2 ≠ 0`
for `N ≡ 1 mod 3`). -/
theorem shiftedDen_eventually_ne_zero {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) (N : ℕ) :
    ∀ᶠ x in atTop, shiftedDen b omega3 N x ≠ 0 := by
  obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, N = 3 * k ∨ N = 3 * k + 1 ∨ N = 3 * k + 2 :=
    ⟨N / 3, by omega⟩
  · have hDen := shiftedDen_tendsto_phaseSum hb (3 * k)
    rw [phaseSum_three_mul] at hDen
    exact hDen.eventually_ne one_ne_zero
  · have hxDen := mul_shiftedDen_tendsto_subDen hb k
    filter_upwards [hxDen.eventually_ne (subDen_three_mul_add_one_ne_zero k)] with x hx
    exact right_ne_zero_of_mul hx
  · have hDen := shiftedDen_tendsto_phaseSum hb (3 * k + 2)
    rw [phaseSum_three_mul_add_two] at hDen
    exact hDen.eventually_ne (by norm_num)

/-! ### Non-Existence of the Outer Cutoff Limit `N → ∞` -/

/--
**Micro-Task Extension (`T001-14`):** At `w = exp(2πi/3)`, under `SubleadingSectorAsymptotic b`,
the fixed-cutoff large-volume limit sequence `L(N) = lim_{x → ∞} shiftedRatio b omega3 N x`
is strictly 3-periodic (`L(3k) = 1`, `L(3k + 1) = 1 - 2i√3`, `L(3k + 2) = 1`), so the outer
iterated limit `lim_{N → ∞} lim_{x → ∞} shiftedRatio b omega3 N x` does not exist.
- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L539-L553` (`correlation:function`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: medium`
-/
theorem shiftedRatio_no_iterated_limit {b : ℤ → ℝ → ℂ}
    (hb : SubleadingSectorAsymptotic b) :
    ¬ ∃ L : ℂ, IteratedLimit (shiftedRatio b omega3) atTop atTop L := by
  rintro ⟨L, g, hg, hlim⟩
  have h3k_tendsto : Tendsto (fun k : ℕ => 3 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => by omega⟩
  have h3k1_tendsto : Tendsto (fun k : ℕ => 3 * k + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => by omega⟩
  have hg0 : ∀ᶠ k in atTop, g (3 * k) = 1 := by
    filter_upwards [h3k_tendsto.eventually hg] with k hk
    exact tendsto_nhds_unique hk (shiftedRatio_tendsto_zero_mod_three hb k)
  have hg1 : ∀ᶠ k in atTop, g (3 * k + 1) = (1 : ℂ) - 2 * Complex.I * (Real.sqrt 3 : ℂ) := by
    filter_upwards [h3k1_tendsto.eventually hg] with k hk
    exact tendsto_nhds_unique hk (shiftedRatio_tendsto_one_mod_three hb k)
  have hL0 : L = 1 := by
    have hcomp := hlim.comp h3k_tendsto
    have hconst : Tendsto (fun k : ℕ => g (3 * k)) atTop (𝓝 (1 : ℂ)) :=
      tendsto_const_nhds.congr' (hg0.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hcomp hconst
  have hL1 : L = (1 : ℂ) - 2 * Complex.I * (Real.sqrt 3 : ℂ) := by
    have hcomp := hlim.comp h3k1_tendsto
    have hconst : Tendsto (fun k : ℕ => g (3 * k + 1)) atTop
        (𝓝 ((1 : ℂ) - 2 * Complex.I * (Real.sqrt 3 : ℂ))) :=
      tendsto_const_nhds.congr' (hg1.mono fun _ h => h.symm)
    exact tendsto_nhds_unique hcomp hconst
  exact subleading_limit_ne_one (hL1.symm.trans hL0)

/-! ### Non-Vacuity Witness -/

/-- Concrete toy model `b(n, x) = 1 - n^2 / (2x)` certifying non-vacuity of
`SubleadingSectorAsymptotic`. -/
def toyBesselModel (n : ℤ) (x : ℝ) : ℂ :=
  1 - ((n : ℂ) ^ 2) / (2 * (x : ℂ))

lemma toyBesselModel_asymptotic : SubleadingSectorAsymptotic toyBesselModel where
  tendsto_one n := by
    have hinvR : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    have hinvC : Tendsto (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp hinvR
    have heq : ∀ x : ℝ, toyBesselModel n x = 1 - (((n : ℂ) ^ 2) / 2) * ((x⁻¹ : ℝ) : ℂ) := by
      intro x
      unfold toyBesselModel
      rw [Complex.ofReal_inv]
      ring
    simp_rw [heq]
    simpa using tendsto_const_nhds.sub (hinvC.const_mul (((n : ℂ) ^ 2) / 2))
  subleading_quad n := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    unfold toyBesselModel
    field_simp [hxC]
    ring

/-- Concrete non-vacuity corollary on `toyBesselModel`: the outer `N → ∞` limit does not exist. -/
theorem toyBesselModel_no_iterated_limit :
    ¬ ∃ L : ℂ, IteratedLimit (shiftedRatio toyBesselModel omega3) atTop atTop L :=
  shiftedRatio_no_iterated_limit toyBesselModel_asymptotic

/-! ### Machine-Verifiable Provenance -/

def shiftedRatio_no_iterated_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EXT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.SubleadingRootOfUnity.shiftedRatio_no_iterated_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 539
    lineEnd := 553
    latexLabel := some "correlation:function"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

end

end LeanHEP.Topics.StrongCP.SubleadingRootOfUnity
