/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_22

/-!
# Real Zero Set and Asymptotic Zero-Free Radius of a Non-Factorizing 2×2 Positive Transfer Matrix

Abstract 1D statistical-mechanics model extending `T002-31` (whose 1-dependent edge-sum
chain still factored over independent spins) to a `2 × 2` complex-tilted positive transfer
matrix on a periodic ring of length `n ≥ 1` (non-factorizing whenever `a ≠ b`):
`T(θ) = !![a * exp(i θ), b; b, a * exp(-i θ)]` with real parameters `a > 0`, `b > 0`
(entrywise positive at `θ = 0`).

Scope: This is an abstract 1D transfer-matrix model; no claim is made that it describes
4D QCD. The connection to the pinned regulator normalization `YM.Massive.Regulator.partition`
is structural (testing how real zero-free radii behave when a tilted partition function
does not factor as `g(θ)^n`).

Main results proved for all `a > 0`, `b > 0`, `θ ∈ ℝ`, and `n ≥ 1`:
1. **Spectral structure and unconditional trace-power formula:**
   `Tr(T(θ)) = 2 a cos θ`, `det(T(θ)) = a² - b²`, reduced discriminant
   `D(θ) = b² - a² sin² θ`, and Cayley–Hamilton identity
   `T(θ)² = (2 a cos θ) T(θ) - (a² - b²) I`, yielding
   `Tr(T(θ)^n) = λ₊(θ)^n + λ₋(θ)^n` for every `n : ℕ`—including at the degenerate points
   `D(θ) = 0` where `T(θ)` is proved non-diagonalizable (nilpotent part `N ≠ 0`, `N² = 0`
   whenever `b ≠ 0`). At `θ = 0`, `Tr(T(0)^n) = (a + b)^n + (a - b)^n > 0` for all
   `a > 0`, `b > 0`, `n ≥ 1`, so `normalizedTilt a b n θ := Tr(T(θ)^n) / Tr(T(0)^n)` is
   well-defined with `normalizedTilt a b n 0 = 1`. At `n = 2`,
   `normalizedTilt a b 2 θ = (normalizedTilt a b 1 θ)² ↔ a = b ∨ sin θ = 0`, certifying
   genuine non-factorization whenever `a ≠ b`.
2. **Exact real zero set `{θ ∈ ℝ | normalizedTilt a b n θ = 0}` across all three regimes:**
   - **Regime `0 < b < a` (`n ≥ 1`):** All real zeros lie strictly in `{D(θ) < 0}` (where
     `Tr(T(θ)^n) = 2 (√(a² - b²))^n cos(n φ(θ))` with
     `φ(θ) = arccos(a cos θ / √(a² - b²))`), while `Tr(T(θ)^n) ≠ 0` whenever
     `D(θ) ≥ 0`. The exact real zero set is
     `{k π + zeroAngle a b n m | k : ℤ, m : Fin n}`, where
     `zeroAngle a b n m = arccos(√(a² - b²)/a * cos((2 m + 1) π / (2 n))) ∈ (θ_c, π - θ_c)`
     and `θ_c = criticalAngle a b = arcsin(b / a) = arccos(√(a² - b²) / a) ∈ (0, π / 2)`
     is the eigenvalue-degeneracy angle (`discriminant_criticalAngle`: `D(θ_c) = 0`,
     `λ₊(θ_c) = λ₋(θ_c)`, `D(θ) > 0` for `|θ| < θ_c`, and `D(θ) < 0` for
     `θ ∈ (θ_c, π - θ_c)`).
   - **Regime `b = a` (`n ≥ 1`):** `normalizedTilt a a n θ = (cos θ)^n`, with exact real
     zero set `{π / 2 + k π | k : ℤ}`.
   - **Regime `b > a` (`n ≥ 1`):** For odd `n`, the exact real zero set is
     `{π / 2 + k π | k : ℤ}`; for even `n ≥ 2`, the real zero set is empty (proved using
     `D(θ) > 0` everywhere on `ℝ`).
3. **Exact zero-free distance `T002_22.zeroDistance` and `n → ∞` limits:**
   - **Regime `0 < b < a`:** For all `n ≥ 1`,
     `zeroDistance (normalizedTilt a b n) = ENNReal.ofReal (firstZero a b n)`, where
     `firstZero a b n = arccos(√(a² - b²)/a * cos(π / (2 n)))` satisfies
     `θ_c < firstZero a b n ≤ π / 2` and decreases strictly in `n ≥ 1`; as `k → ∞`,
     `zeroDistance (normalizedTilt a b (k + 1))` converges to
     `ENNReal.ofReal (criticalAngle a b) = ENNReal.ofReal (arcsin(b / a))`
     (where `D(θ_c) = 0` and `λ₊(θ_c) = λ₋(θ_c)`).
   - **Regime `b = a`:** `zeroDistance (normalizedTilt a a n) = ENNReal.ofReal (π / 2)`
     for all `n ≥ 1`, converging constantly to `ENNReal.ofReal (π / 2) = ENNReal.ofReal (arcsin(a / a))`.
   - **Regime `b > a`:** `zeroDistance (normalizedTilt a b n)` equals `ENNReal.ofReal (π / 2)`
     for odd `n` and `⊤` for even `n ≥ 2`, so `k ↦ zeroDistance (normalizedTilt a b (k + 1))`
     has no limit in `ℝ≥0∞` as `k → ∞`.

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

noncomputable section

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_33

open Filter Topology Matrix
open scoped Real ENNReal

/-! ### Section 1: Transfer Matrix, Eigenvalues, Cayley–Hamilton Trace Formula, and Positivity -/

/-- The `2 × 2` complex transfer matrix `!![a * exp(i θ), b; b, a * exp(-i θ)]`. -/
def transferMatrix (a b θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a : ℂ) * Complex.exp (Complex.I * (θ : ℂ)), (b : ℂ);
     (b : ℂ), (a : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))]

/-- Reduced discriminant `D(θ) = b² - a² sin² θ = (a cos θ)² - (a² - b²)`. -/
def discriminant (a b θ : ℝ) : ℝ :=
  b ^ 2 - a ^ 2 * Real.sin θ ^ 2

/-- Branch-explicit complex square root of `discriminant a b θ`: real nonnegative when
`0 ≤ D(θ)` and positive-imaginary `i √(-D(θ))` when `D(θ) < 0`. -/
def sqrtDisc (a b θ : ℝ) : ℂ :=
  if 0 ≤ discriminant a b θ then
    (Real.sqrt (discriminant a b θ) : ℂ)
  else
    Complex.I * (Real.sqrt (-discriminant a b θ) : ℂ)

/-- First eigenvalue `λ₊(θ) = a cos θ + √D(θ)` of `transferMatrix a b θ`. -/
def eigPlus (a b θ : ℝ) : ℂ :=
  ((a * Real.cos θ : ℝ) : ℂ) + sqrtDisc a b θ

/-- Second eigenvalue `λ₋(θ) = a cos θ - √D(θ)` of `transferMatrix a b θ`. -/
def eigMinus (a b θ : ℝ) : ℂ :=
  ((a * Real.cos θ : ℝ) : ℂ) - sqrtDisc a b θ

/-- Normalized tilted partition function `Tr(T(θ)^n) / Tr(T(0)^n)` on a periodic ring of
length `n`. -/
def normalizedTilt (a b : ℝ) (n : ℕ) (θ : ℝ) : ℂ :=
  (transferMatrix a b θ ^ n).trace / (transferMatrix a b 0 ^ n).trace

/-- Angle `θ_c = arcsin(b / a)` (for `0 < b ≤ a`, where `discriminant_criticalAngle`
shows `D(θ_c) = 0` and `λ₊(θ_c) = λ₋(θ_c)`; it lies in `(0, π / 2)` for `0 < b < a` and
equals `π / 2` for `b = a > 0`; outside `|b| ≤ |a|` or at `a = 0`, division and
`Real.arcsin` take Mathlib's totalized defaults). -/
def criticalAngle (a b : ℝ) : ℝ :=
  Real.arcsin (b / a)

/-- The `m`-th real zero in `(0, π)` for `0 < b < a` and `n ≥ 1`:
`arccos(√(a² - b²) / a * cos((2 m + 1) π / (2 n)))`. -/
def zeroAngle (a b : ℝ) (n : ℕ) (m : Fin n) : ℝ :=
  Real.arccos (Real.sqrt (a ^ 2 - b ^ 2) / a *
    Real.cos ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))))

/-- Nearest positive real zero `arccos(√(a² - b²) / a * cos(π / (2 n)))` for `0 < b < a`
and `n ≥ 1`. -/
def firstZero (a b : ℝ) (n : ℕ) : ℝ :=
  Real.arccos (Real.sqrt (a ^ 2 - b ^ 2) / a * Real.cos (Real.pi / (2 * (n : ℝ))))

lemma exp_add_exp_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ)) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm]; exact Complex.exp_mul_I (θ : ℂ) |> fun h => by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using h
  have h2 : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have he : -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I := by ring
    rw [he, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [h1, h2]
  push_cast
  ring

lemma exp_mul_exp_neg (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

theorem discriminant_eq_cos_sub (a b θ : ℝ) :
    discriminant a b θ = (a * Real.cos θ) ^ 2 - (a ^ 2 - b ^ 2) := by
  unfold discriminant
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith

theorem sqrtDisc_sq (a b θ : ℝ) :
    sqrtDisc a b θ ^ 2 = (discriminant a b θ : ℂ) := by
  unfold sqrtDisc
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · have hneg : 0 ≤ -discriminant a b θ := by linarith
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hneg]
    push_cast
    ring

theorem eig_sum (a b θ : ℝ) :
    eigPlus a b θ + eigMinus a b θ = ((2 * a * Real.cos θ : ℝ) : ℂ) := by
  unfold eigPlus eigMinus
  push_cast
  ring

theorem eig_mul (a b θ : ℝ) :
    eigPlus a b θ * eigMinus a b θ = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) := by
  unfold eigPlus eigMinus
  have hsq : ((a * Real.cos θ : ℝ) : ℂ) ^ 2 - sqrtDisc a b θ ^ 2 =
      ((a ^ 2 - b ^ 2 : ℝ) : ℂ) := by
    rw [sqrtDisc_sq, discriminant_eq_cos_sub]
    push_cast
    ring
  linear_combination hsq

theorem transferMatrix_trace (a b θ : ℝ) :
    (transferMatrix a b θ).trace = ((2 * a * Real.cos θ : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [transferMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [← mul_add, exp_add_exp_neg]
  push_cast
  ring

theorem transferMatrix_det (a b θ : ℝ) :
    (transferMatrix a b θ).det = ((a ^ 2 - b ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [transferMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hmul : (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
      ((a : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))) = (a : ℂ) ^ 2 := by
    calc (a : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) *
          ((a : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)))
        = (a : ℂ) ^ 2 * (Complex.exp (Complex.I * (θ : ℂ)) *
            Complex.exp (-Complex.I * (θ : ℂ))) := by ring
      _ = (a : ℂ) ^ 2 := by rw [exp_mul_exp_neg, mul_one]
  rw [hmul]
  push_cast
  ring

/-- Cayley–Hamilton identity for `transferMatrix a b θ`:
`T(θ)² = (2 a cos θ) T(θ) - (a² - b²) I`. -/
theorem transferMatrix_sq (a b θ : ℝ) :
    transferMatrix a b θ ^ 2 =
      ((2 * a * Real.cos θ : ℝ) : ℂ) • transferMatrix a b θ -
      ((a ^ 2 - b ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq]
  ext i j
  have hadd := exp_add_exp_neg θ
  have hmul := exp_mul_exp_neg θ
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, transferMatrix, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_zero, Fin.mk_one,
      Fin.isValue, ite_true, ite_false, Fin.reduceEq]
  · -- (0, 0)
    have h0 : ((2 * a * Real.cos θ : ℝ) : ℂ) =
        (a : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by
      rw [hadd]; push_cast; ring
    rw [h0]
    push_cast
    linear_combination -((a : ℂ) ^ 2 * hmul)
  · -- (0, 1)
    have h0 : ((2 * a * Real.cos θ : ℝ) : ℂ) =
        (a : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by
      rw [hadd]; push_cast; ring
    rw [h0]
    ring
  · -- (1, 0)
    have h0 : ((2 * a * Real.cos θ : ℝ) : ℂ) =
        (a : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by
      rw [hadd]; push_cast; ring
    rw [h0]
    ring
  · -- (1, 1)
    have h0 : ((2 * a * Real.cos θ : ℝ) : ℂ) =
        (a : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-Complex.I * (θ : ℂ))) := by
      rw [hadd]; push_cast; ring
    rw [h0]
    push_cast
    linear_combination -((a : ℂ) ^ 2 * hmul)

/-- Unconditional eigenvalue power-sum identity for every `a, b, θ : ℝ` and every `n : ℕ`
(including the repeated-eigenvalue points `discriminant a b θ = 0`, which are
non-diagonalizable whenever `b ≠ 0`):
`Tr(T(θ)^n) = eigPlus a b θ ^ n + eigMinus a b θ ^ n`. -/
theorem trace_pow_eq_eig_pow_sum (a b θ : ℝ) :
    ∀ n : ℕ, (transferMatrix a b θ ^ n).trace = eigPlus a b θ ^ n + eigMinus a b θ ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      simp only [pow_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
      norm_num
    | 1 =>
      rw [pow_one, pow_one, pow_one, transferMatrix_trace, eig_sum]
    | m + 2 =>
      have hpow : transferMatrix a b θ ^ (m + 2) =
          transferMatrix a b θ ^ m * transferMatrix a b θ ^ 2 := by
        rw [← pow_add]
      rw [hpow, transferMatrix_sq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
        ← pow_succ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, ih (m + 1) (by omega), ih m (by omega),
        ← eig_sum a b θ, ← eig_mul a b θ]
      ring

/-- At any degenerate point `discriminant a b θ = 0` with `b ≠ 0`, the shifted matrix
`N = T(θ) - (a cos θ) I` satisfies `N ≠ 0` and `N² = 0`, and `T(θ)` is not diagonalizable
over `ℂ` (`P.val * T(θ) * P.inv ≠ Matrix.diagonal d` for every unit `P` and diagonal `d`). -/
theorem non_diagonalizable_at_discriminant_zero {a b θ : ℝ} (hb : b ≠ 0)
    (hD : discriminant a b θ = 0) :
    let N : Matrix (Fin 2) (Fin 2) ℂ :=
      transferMatrix a b θ - ((a * Real.cos θ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    N ≠ 0 ∧ N ^ 2 = 0 ∧
      ∀ (P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (d : Fin 2 → ℂ),
        P.val * transferMatrix a b θ * P.inv ≠ Matrix.diagonal d := by
  intro N
  have hN_ne : N ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [N, transferMatrix, hb] at h01
  have hN_sq : N ^ 2 = 0 := by
    have hN_expand : N ^ 2 = transferMatrix a b θ ^ 2 -
        ((2 * a * Real.cos θ : ℝ) : ℂ) • transferMatrix a b θ +
        (((a * Real.cos θ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      dsimp only [N]
      rw [sq, sub_mul, mul_sub, mul_sub]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      rw [← sq]
      have h2 : ((a * Real.cos θ : ℝ) : ℂ) + ((a * Real.cos θ : ℝ) : ℂ) =
          ((2 * a * Real.cos θ : ℝ) : ℂ) := by push_cast; ring
      have hsq : ((a * Real.cos θ : ℝ) : ℂ) * ((a * Real.cos θ : ℝ) : ℂ) =
          (((a * Real.cos θ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [← h2, ← hsq, add_smul]
      abel
    rw [hN_expand, transferMatrix_sq]
    have hcoef : (((a * Real.cos θ) ^ 2 : ℝ) : ℂ) - ((a ^ 2 - b ^ 2 : ℝ) : ℂ) = 0 := by
      have h1 := discriminant_eq_cos_sub a b θ
      rw [hD] at h1
      exact_mod_cast h1.symm
    calc ((2 * a * Real.cos θ : ℝ) : ℂ) • transferMatrix a b θ -
          ((a ^ 2 - b ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          ((2 * a * Real.cos θ : ℝ) : ℂ) • transferMatrix a b θ +
          (((a * Real.cos θ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        = ((((a * Real.cos θ) ^ 2 : ℝ) : ℂ) - ((a ^ 2 - b ^ 2 : ℝ) : ℂ)) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [sub_smul]; abel
      _ = 0 := by rw [hcoef, zero_smul]
  refine ⟨hN_ne, hN_sq, ?_⟩
  intro P d hdiag
  let lam : ℂ := ((a * Real.cos θ : ℝ) : ℂ)
  have hconjN : P.val * N * P.inv = Matrix.diagonal (fun i => d i - lam) := by
    have h1 : P.val * N * P.inv =
        P.val * transferMatrix a b θ * P.inv - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      dsimp only [N, lam]
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, P.val_inv]
    rw [h1, hdiag]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdiag_sq : Matrix.diagonal (fun i => d i - lam) ^ 2 = 0 := by
    rw [← hconjN, sq]
    calc (P.val * N * P.inv) * (P.val * N * P.inv)
        = P.val * N * (P.inv * P.val) * N * P.inv := by simp only [Matrix.mul_assoc]
      _ = P.val * (N ^ 2) * P.inv := by
          rw [P.inv_val, Matrix.mul_one, sq]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hN_sq, Matrix.mul_zero, Matrix.zero_mul]
  have hd_eq : ∀ i : Fin 2, d i - lam = 0 := by
    intro i
    have hii := congrFun (congrFun hdiag_sq i) i
    simp only [sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Matrix.zero_apply] at hii
    exact mul_self_eq_zero.mp hii
  have hdiag0 : Matrix.diagonal (fun i => d i - lam) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hd_eq]
  rw [hdiag0] at hconjN
  have hN0 : N = 0 := by
    have hmul := congrArg (fun M => P.inv * M * P.val) hconjN
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hmul
    calc N = (P.inv * P.val) * N * (P.inv * P.val) := by
            rw [P.inv_val, Matrix.one_mul, Matrix.mul_one]
      _ = P.inv * (P.val * N * P.inv) * P.val := by simp only [Matrix.mul_assoc]
      _ = 0 := hmul
  exact hN_ne hN0

/-- At `θ = 0` with `0 ≤ b`, `Tr(T(0)^n) = (a + b)^n + (a - b)^n`. -/
theorem trace_pow_zero_eq {a b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (transferMatrix a b 0 ^ n).trace = (((a + b) ^ n + (a - b) ^ n : ℝ) : ℂ) := by
  rw [trace_pow_eq_eig_pow_sum]
  have hD : discriminant a b 0 = b ^ 2 := by simp [discriminant]
  have hsqrt : sqrtDisc a b 0 = (b : ℂ) := by
    unfold sqrtDisc
    rw [hD, if_pos (sq_nonneg b), Real.sqrt_sq hb]
  have hep : eigPlus a b 0 = ((a + b : ℝ) : ℂ) := by
    unfold eigPlus; rw [hsqrt]; simp [Complex.ofReal_add]
  have hem : eigMinus a b 0 = ((a - b : ℝ) : ℂ) := by
    unfold eigMinus; rw [hsqrt]; simp [Complex.ofReal_sub]
  rw [hep, hem]
  push_cast
  rfl

/-- Strict positivity of the denominator `(a + b)^n + (a - b)^n > 0` for all `a > 0`,
`b > 0`, and `n ≥ 1` (covering `a > b`, `a = b`, and `a < b`, even and odd `n`). -/
theorem denom_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    0 < (a + b) ^ n + (a - b) ^ n := by
  have habs_lt : |a - b| < a + b := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow_lt : |a - b| ^ n < (a + b) ^ n :=
    pow_lt_pow_left₀ habs_lt (abs_nonneg _) (by omega)
  have hneg_le : -(|a - b| ^ n) ≤ (a - b) ^ n := by
    have hle : |(a - b) ^ n| ≤ |a - b| ^ n := by rw [abs_pow]
    linarith [(abs_le.mp hle).1]
  linarith

theorem trace_pow_zero_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    (transferMatrix a b 0 ^ n).trace ≠ 0 := by
  rw [trace_pow_zero_eq hb.le n]
  exact_mod_cast (denom_pos ha hb hn).ne'

theorem normalizedTilt_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n) :
    normalizedTilt a b n 0 = 1 :=
  div_self (trace_pow_zero_ne_zero ha hb hn)

theorem normalizedTilt_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ} (hn : 1 ≤ n)
    (θ : ℝ) :
    normalizedTilt a b n θ = 0 ↔ (transferMatrix a b θ ^ n).trace = 0 := by
  unfold normalizedTilt
  simp [trace_pow_zero_ne_zero ha hb hn]

theorem trace_pow_neg (a b θ : ℝ) (n : ℕ) :
    (transferMatrix a b (-θ) ^ n).trace = (transferMatrix a b θ ^ n).trace := by
  rw [trace_pow_eq_eig_pow_sum, trace_pow_eq_eig_pow_sum]
  have hD : discriminant a b (-θ) = discriminant a b θ := by
    simp [discriminant, Real.sin_neg]
  have hs : sqrtDisc a b (-θ) = sqrtDisc a b θ := by
    unfold sqrtDisc; rw [hD]
  simp [eigPlus, eigMinus, Real.cos_neg, hs]

theorem normalizedTilt_neg (a b : ℝ) (n : ℕ) (θ : ℝ) :
    normalizedTilt a b n (-θ) = normalizedTilt a b n θ := by
  unfold normalizedTilt
  rw [trace_pow_neg]

theorem trace_pow_add_pi (a b θ : ℝ) (n : ℕ) :
    (transferMatrix a b (θ + Real.pi) ^ n).trace =
      (-1 : ℂ) ^ n * (transferMatrix a b θ ^ n).trace := by
  rw [trace_pow_eq_eig_pow_sum, trace_pow_eq_eig_pow_sum]
  have hD : discriminant a b (θ + Real.pi) = discriminant a b θ := by
    simp [discriminant, Real.sin_add_pi]
  have hs : sqrtDisc a b (θ + Real.pi) = sqrtDisc a b θ := by
    unfold sqrtDisc; rw [hD]
  have hep : eigPlus a b (θ + Real.pi) = -eigMinus a b θ := by
    unfold eigPlus eigMinus; rw [Real.cos_add_pi, hs]; push_cast; ring
  have hem : eigMinus a b (θ + Real.pi) = -eigPlus a b θ := by
    unfold eigPlus eigMinus; rw [Real.cos_add_pi, hs]; push_cast; ring
  rw [hep, hem, neg_eq_neg_one_mul, neg_eq_neg_one_mul, mul_pow, mul_pow]
  ring

theorem normalizedTilt_add_pi (a b : ℝ) (n : ℕ) (θ : ℝ) :
    normalizedTilt a b n (θ + Real.pi) = (-1 : ℂ) ^ n * normalizedTilt a b n θ := by
  unfold normalizedTilt
  rw [trace_pow_add_pi, mul_div_assoc]

/-! ### Section 2: Exact Real Zero Sets Across All Three Parameter Regimes -/

/-- For `0 < b < a`, any `θ : ℝ` with `discriminant a b θ < 0`, and any `n : ℕ`,
`Tr(T(θ)^n) = 2 r^n cos(n φ)`, where `r = √(a² - b²)` and `φ = arccos(a cos θ / r)`
(proved via the conjugate eigenvalue representation `r * exp(±i φ)`). -/
theorem trace_pow_of_discriminant_neg {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    (hD : discriminant a b θ < 0) (n : ℕ) :
    let r := Real.sqrt (a ^ 2 - b ^ 2)
    let φ := Real.arccos (a * Real.cos θ / r)
    (transferMatrix a b θ ^ n).trace = ((2 * r ^ n * Real.cos ((n : ℝ) * φ) : ℝ) : ℂ) := by
  intro r φ
  have hsub_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsub_pos
  have hr_sq : r ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hsub_pos.le
  have hcos_lt : (a * Real.cos θ) ^ 2 < r ^ 2 := by
    have h1 := discriminant_eq_cos_sub a b θ
    rw [hr_sq]; linarith
  have hdiv_abs_lt : |a * Real.cos θ / r| < 1 := by
    rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
    have hsq : |a * Real.cos θ| ^ 2 < r ^ 2 := by rw [sq_abs]; exact hcos_lt
    nlinarith [abs_nonneg (a * Real.cos θ)]
  have hcos_φ : Real.cos φ = a * Real.cos θ / r :=
    Real.cos_arccos (abs_lt.mp hdiv_abs_lt).1.le (abs_lt.mp hdiv_abs_lt).2.le
  have hsin_φ : Real.sin φ = Real.sqrt (-discriminant a b θ) / r := by
    rw [Real.sin_arccos]
    have hident : 1 - (a * Real.cos θ / r) ^ 2 = (-discriminant a b θ) / r ^ 2 := by
      have h1 := discriminant_eq_cos_sub a b θ
      rw [div_pow, hr_sq]
      field_simp [hsub_pos.ne']
      linarith
    rw [hident, Real.sqrt_div (by linarith), Real.sqrt_sq hr_pos.le]
  have hsqrtD : sqrtDisc a b θ = Complex.I * (Real.sqrt (-discriminant a b θ) : ℂ) := by
    unfold sqrtDisc; rw [if_neg (not_le.mpr hD)]
  have hep : eigPlus a b θ = (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
    unfold eigPlus
    rw [hsqrtD, mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_φ, hsin_φ]
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    push_cast
    field_simp [hr_ne]
  have hem : eigMinus a b θ = (r : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) := by
    unfold eigMinus
    have he : -Complex.I * (φ : ℂ) = (-(φ : ℂ)) * Complex.I := by ring
    rw [hsqrtD, he, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos_φ, hsin_φ]
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
    push_cast
    field_simp [hr_ne]
    ring
  rw [trace_pow_eq_eig_pow_sum, hep, hem, mul_pow, mul_pow, ← mul_add,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have h1 : (n : ℂ) * (Complex.I * (φ : ℂ)) = Complex.I * (((n : ℝ) * φ : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : (n : ℂ) * (-Complex.I * (φ : ℂ)) = -Complex.I * (((n : ℝ) * φ : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, exp_add_exp_neg]
  push_cast
  ring

/-- In regime `0 < b < a`, `Tr(T(θ)^n)` never vanishes where `discriminant a b θ ≥ 0`:
both eigenvalues are nonzero real numbers of the same strict sign (for all `n : ℕ`). -/
theorem trace_pow_ne_zero_of_b_lt_a_of_disc_nonneg {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b < a) (n : ℕ) (hD : 0 ≤ discriminant a b θ) :
    (transferMatrix a b θ ^ n).trace ≠ 0 := by
  have hsub_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  let x := a * Real.cos θ + Real.sqrt (discriminant a b θ)
  let y := a * Real.cos θ - Real.sqrt (discriminant a b θ)
  have hxy : x * y = a ^ 2 - b ^ 2 := by
    dsimp only [x, y]
    have h1 := discriminant_eq_cos_sub a b θ
    have hsq : Real.sqrt (discriminant a b θ) ^ 2 = discriminant a b θ := Real.sq_sqrt hD
    nlinarith
  have htr : (transferMatrix a b θ ^ n).trace = ((x ^ n + y ^ n : ℝ) : ℂ) := by
    rw [trace_pow_eq_eig_pow_sum]
    have hs : sqrtDisc a b θ = (Real.sqrt (discriminant a b θ) : ℂ) := by
      unfold sqrtDisc; rw [if_pos hD]
    have hep : eigPlus a b θ = (x : ℂ) := by
      unfold eigPlus; rw [hs, ← Complex.ofReal_add]
    have hem : eigMinus a b θ = (y : ℂ) := by
      unfold eigMinus; rw [hs, ← Complex.ofReal_sub]
    rw [hep, hem, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  rw [htr]
  suffices hreal : x ^ n + y ^ n ≠ 0 by exact_mod_cast hreal
  have hmul_pos : 0 < x * y := by linarith
  rcases lt_trichotomy x 0 with hx_neg | hx_zero | hx_pos
  · have hy_neg : y < 0 := by nlinarith
    have hsum : x ^ n + y ^ n = (-1 : ℝ) ^ n * ((-x) ^ n + (-y) ^ n) := by
      have hx' : x = (-1) * (-x) := by ring
      have hy' : y = (-1) * (-y) := by ring
      conv_lhs => rw [hx', hy', mul_pow, mul_pow]
      ring
    rw [hsum]
    have hpos_sum : 0 < (-x) ^ n + (-y) ^ n :=
      add_pos (pow_pos (neg_pos.mpr hx_neg) n) (pow_pos (neg_pos.mpr hy_neg) n)
    exact mul_ne_zero (pow_ne_zero n (by norm_num)) hpos_sum.ne'
  · rw [hx_zero, zero_mul] at hmul_pos; linarith
  · have hy_pos : 0 < y := by nlinarith
    exact (add_pos (pow_pos hx_pos n) (pow_pos hy_pos n)).ne'

/-- Exact relation between `arcsin(b / a)` and `arccos(√(a² - b²) / a)` for `0 < b ≤ a`. -/
theorem criticalAngle_eq_arccos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    criticalAngle a b = Real.arccos (Real.sqrt (a ^ 2 - b ^ 2) / a) := by
  unfold criticalAngle
  have hsub : 0 ≤ a ^ 2 - b ^ 2 := by nlinarith
  have hdiv_le : b / a ≤ 1 := (div_le_one ha).mpr hba
  have hdiv_ge : -1 ≤ b / a := by linarith [div_pos hb ha]
  have hsqrt_eq : Real.sqrt (1 - (b / a) ^ 2) = Real.sqrt (a ^ 2 - b ^ 2) / a := by
    have h1 : 1 - (b / a) ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 := by
      rw [div_pow]; field_simp [ha.ne']
    rw [h1, Real.sqrt_div hsub, Real.sqrt_sq ha.le]
  rw [← hsqrt_eq]
  have hsin_nn : 0 ≤ Real.arcsin (b / a) := Real.arcsin_nonneg.mpr (div_pos hb ha).le
  have hcos_eq : Real.cos (Real.arcsin (b / a)) = Real.sqrt (1 - (b / a) ^ 2) :=
    Real.cos_arcsin (b / a)
  rw [← hcos_eq, Real.arccos_cos hsin_nn (le_trans (Real.arcsin_le_pi_div_two _) (by linarith [Real.pi_pos]))]

theorem criticalAngle_mem_Ioo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    0 < criticalAngle a b ∧ criticalAngle a b < Real.pi / 2 := by
  unfold criticalAngle
  refine ⟨?_, ?_⟩
  · rw [Real.arcsin_pos]; exact div_pos hb ha
  · have hlt : b / a < 1 := (div_lt_one ha).mpr hba
    have h := Real.arcsin_lt_arcsin (by linarith [div_pos hb ha]) hlt (le_refl 1)
    simpa [Real.arcsin_one] using h

/-- For `0 < b ≤ a`, `criticalAngle a b = arcsin(b / a)` is the exact eigenvalue-degeneracy
angle: `discriminant a b (criticalAngle a b) = 0` and
`eigPlus a b (criticalAngle a b) = eigMinus a b (criticalAngle a b)`, with
`0 < discriminant a b θ` for `|θ| < criticalAngle a b` and `discriminant a b θ < 0` for
`criticalAngle a b < θ < π - criticalAngle a b`. -/
theorem discriminant_criticalAngle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    discriminant a b (criticalAngle a b) = 0 ∧
    eigPlus a b (criticalAngle a b) = eigMinus a b (criticalAngle a b) ∧
    (∀ θ : ℝ, |θ| < criticalAngle a b → 0 < discriminant a b θ) ∧
    (∀ θ : ℝ, criticalAngle a b < θ → θ < Real.pi - criticalAngle a b →
      discriminant a b θ < 0) := by
  have hdiv_pos : 0 < b / a := div_pos hb ha
  have hdiv_le : b / a ≤ 1 := (div_le_one ha).mpr hba
  have hsin_c : Real.sin (criticalAngle a b) = b / a :=
    Real.sin_arcsin (by linarith) hdiv_le
  have hc_pos : 0 < criticalAngle a b := Real.arcsin_pos.mpr hdiv_pos
  have hc_le : criticalAngle a b ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (b / a)
  have hD0 : discriminant a b (criticalAngle a b) = 0 := by
    unfold discriminant
    rw [hsin_c, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne'), sub_self]
  refine ⟨hD0, ?_, ?_, ?_⟩
  · unfold eigPlus eigMinus sqrtDisc
    rw [hD0, if_pos le_rfl, Real.sqrt_zero]
    simp
  · intro θ hθ
    have hθ_lo : -(Real.pi / 2) ≤ θ := by linarith [(abs_lt.mp hθ).1]
    have hθ_hi : θ ≤ Real.pi / 2 := by linarith [(abs_lt.mp hθ).2]
    have hsin_sq : Real.sin θ ^ 2 < (b / a) ^ 2 := by
      rcases le_or_gt 0 θ with hnn | hneg
      · have hlt : Real.sin θ < Real.sin (criticalAngle a b) :=
          Real.strictMonoOn_sin ⟨hθ_lo, hθ_hi⟩ ⟨by linarith, hc_le⟩ (abs_lt.mp hθ).2
        rw [hsin_c] at hlt
        have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos])
        nlinarith
      · have hlt : Real.sin (-criticalAngle a b) < Real.sin θ :=
          Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨hθ_lo, hθ_hi⟩ (abs_lt.mp hθ).1
        rw [Real.sin_neg, hsin_c] at hlt
        have hsin_np : Real.sin θ ≤ 0 := by
          have : 0 ≤ Real.sin (-θ) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
          rw [Real.sin_neg] at this; linarith
        nlinarith
    unfold discriminant
    have hmul : a ^ 2 * Real.sin θ ^ 2 < a ^ 2 * (b / a) ^ 2 :=
      mul_lt_mul_of_pos_left hsin_sq (sq_pos_of_pos ha)
    have hrhs : a ^ 2 * (b / a) ^ 2 = b ^ 2 := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    linarith
  · intro θ hlo hhi
    have hsin_gt : b / a < Real.sin θ := by
      rcases le_or_gt θ (Real.pi / 2) with hle | hgt
      · have hlt := Real.strictMonoOn_sin ⟨by linarith, hc_le⟩ ⟨by linarith, hle⟩ hlo
        rwa [hsin_c] at hlt
      · have hlt := Real.strictMonoOn_sin ⟨by linarith, hc_le⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith : criticalAngle a b < Real.pi - θ)
        rwa [hsin_c, Real.sin_pi_sub] at hlt
    have hsin_sq : (b / a) ^ 2 < Real.sin θ ^ 2 := by nlinarith
    unfold discriminant
    have hmul : a ^ 2 * (b / a) ^ 2 < a ^ 2 * Real.sin θ ^ 2 :=
      mul_lt_mul_of_pos_left hsin_sq (sq_pos_of_pos ha)
    have hlhs : a ^ 2 * (b / a) ^ 2 = b ^ 2 := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')]
    linarith

/-- Strict interior bounds `criticalAngle a b < zeroAngle a b n m < π - criticalAngle a b`
for `0 < b < a` and `m : Fin n`. -/
theorem zeroAngle_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    {n : ℕ} (m : Fin n) :
    criticalAngle a b < zeroAngle a b n m ∧
    zeroAngle a b n m < Real.pi - criticalAngle a b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro h0; exact Fin.elim0 (h0 ▸ m)))
  have hsub_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hr_pos : 0 < Real.sqrt (a ^ 2 - b ^ 2) := Real.sqrt_pos.mpr hsub_pos
  have hr_lt_a : Real.sqrt (a ^ 2 - b ^ 2) < a := by
    rw [Real.sqrt_lt' ha]; nlinarith
  have hfrac_pos : 0 < Real.sqrt (a ^ 2 - b ^ 2) / a := div_pos hr_pos ha
  have hfrac_lt_one : Real.sqrt (a ^ 2 - b ^ 2) / a < 1 := (div_lt_one ha).mpr hr_lt_a
  set α := (2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))
  have hα_pos : 0 < α := by
    dsimp only [α]; positivity
  have hα_lt_pi : α < Real.pi := by
    dsimp only [α]
    rw [div_lt_iff₀ (by positivity)]
    have hm_lt : (m.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast m.isLt
    nlinarith [Real.pi_pos]
  have hcos_lt_one : Real.cos α < 1 := by
    have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα_pos.le, hα_lt_pi.le⟩ hα_pos
    simpa [Real.cos_zero] using h1
  have hcos_gt_neg_one : -1 < Real.cos α := by
    have h1 := Real.strictAntiOn_cos ⟨hα_pos.le, hα_lt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hα_lt_pi
    simpa [Real.cos_pi] using h1
  have hprod_lt : Real.sqrt (a ^ 2 - b ^ 2) / a * Real.cos α < Real.sqrt (a ^ 2 - b ^ 2) / a := by
    nlinarith
  have hprod_gt : -(Real.sqrt (a ^ 2 - b ^ 2) / a) < Real.sqrt (a ^ 2 - b ^ 2) / a * Real.cos α := by
    nlinarith
  rw [criticalAngle_eq_arccos ha hb hba.le]
  unfold zeroAngle
  constructor
  · exact Real.arccos_lt_arccos (by linarith) hprod_lt hfrac_lt_one.le
  · have hpi_sub : Real.pi - Real.arccos (Real.sqrt (a ^ 2 - b ^ 2) / a) =
        Real.arccos (-(Real.sqrt (a ^ 2 - b ^ 2) / a)) :=
      (Real.arccos_neg _).symm
    rw [hpi_sub]
    exact Real.arccos_lt_arccos (by linarith) hprod_gt (by linarith)

/-- Exact real zero set in Regime (i) (`0 < b < a`, all `n ≥ 1`):
`normalizedTilt a b n θ = 0 ↔ ∃ k : ℤ, ∃ m : Fin n, θ = k π + zeroAngle a b n m`. -/
theorem zero_set_of_b_lt_a {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    normalizedTilt a b n θ = 0 ↔
      ∃ (k : ℤ) (m : Fin n), θ = (k : ℝ) * Real.pi + zeroAngle a b n m := by
  rw [normalizedTilt_eq_zero_iff ha hb hn]
  have hsub_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  let r := Real.sqrt (a ^ 2 - b ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsub_pos
  have hr_sq : r ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hsub_pos.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · intro htr0
    have hD_neg : discriminant a b θ < 0 := by
      by_contra hge
      push Not at hge
      exact trace_pow_ne_zero_of_b_lt_a_of_disc_nonneg ha hb hba n hge htr0
    have hformula := trace_pow_of_discriminant_neg ha hb hba hD_neg n
    rw [htr0] at hformula
    have hreal0 : 2 * r ^ n * Real.cos ((n : ℝ) * Real.arccos (a * Real.cos θ / r)) = 0 := by
      exact_mod_cast hformula.symm
    have hcos_nφ : Real.cos ((n : ℝ) * Real.arccos (a * Real.cos θ / r)) = 0 := by
      have hfac : 2 * r ^ n ≠ 0 := (mul_pos (by norm_num) (pow_pos hr_pos n)).ne'
      exact (mul_eq_zero.mp hreal0).resolve_left hfac
    have hdiv_abs_lt : |a * Real.cos θ / r| < 1 := by
      have h1 := discriminant_eq_cos_sub a b θ
      have hcos_lt : (a * Real.cos θ) ^ 2 < r ^ 2 := by rw [hr_sq]; linarith
      rw [abs_div, abs_of_pos hr_pos, div_lt_one hr_pos]
      have hsq : |a * Real.cos θ| ^ 2 < r ^ 2 := by rw [sq_abs]; exact hcos_lt
      nlinarith [abs_nonneg (a * Real.cos θ)]
    set φ := Real.arccos (a * Real.cos θ / r)
    have hφ_pos : 0 < φ := by
      have h := Real.arccos_lt_arccos (abs_lt.mp hdiv_abs_lt).1.le (abs_lt.mp hdiv_abs_lt).2 (le_refl 1)
      rw [Real.arccos_one] at h
      exact h
    have hφ_lt_pi : φ < Real.pi := by
      have h := Real.arccos_lt_arccos (le_refl (-1)) (abs_lt.mp hdiv_abs_lt).1 (abs_lt.mp hdiv_abs_lt).2.le
      rw [Real.arccos_neg_one] at h
      exact h
    rw [Real.cos_eq_zero_iff] at hcos_nφ
    obtain ⟨j, hj⟩ := hcos_nφ
    -- `0 < n * φ < n * π` forces `0 ≤ j < n`
    have hj_nonneg : 0 ≤ j := by
      by_contra hlt; push Not at hlt
      have hle : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      have : (n : ℝ) * φ < 0 := by nlinarith [Real.pi_pos]
      linarith [mul_pos hn_pos hφ_pos]
    have hj_lt_n : j < (n : ℤ) := by
      by_contra hge; push Not at hge
      have hge' : (n : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
      have : (n : ℝ) * Real.pi < (n : ℝ) * φ := by nlinarith [Real.pi_pos]
      have : (n : ℝ) * φ < (n : ℝ) * Real.pi := by nlinarith
      linarith
    let mNat : ℕ := j.toNat
    have hm_lt : mNat < n := by omega
    have hm_cast : (mNat : ℝ) = (j : ℝ) := by
      have : (mNat : ℤ) = j := Int.toNat_of_nonneg hj_nonneg
      exact_mod_cast this
    have hφ_eq : φ = (2 * (mNat : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      rw [← hm_cast] at hj
      field_simp [hne]
      linear_combination 2 * hj
    have hcos_θ_eq : Real.cos θ =
        r / a * Real.cos ((2 * (mNat : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := by
      have hca : Real.cos φ = a * Real.cos θ / r :=
        Real.cos_arccos (abs_lt.mp hdiv_abs_lt).1.le (abs_lt.mp hdiv_abs_lt).2.le
      rw [← hφ_eq, hca]
      field_simp [ha.ne', hr_pos.ne']
    -- Fold `θ` into `[0, π)` via `k := ⌊θ / π⌋`
    let k : ℤ := ⌊θ / Real.pi⌋
    let u : ℝ := θ - (k : ℝ) * Real.pi
    have hu_nn : 0 ≤ u := by
      have hfl := Int.floor_le (θ / Real.pi)
      have := (le_div_iff₀ Real.pi_pos).mp hfl
      dsimp only [u]; linarith
    have hu_lt_pi : u < Real.pi := by
      have hfl := Int.lt_floor_add_one (θ / Real.pi)
      have := (div_lt_iff₀ Real.pi_pos).mp hfl
      dsimp only [u]; linarith
    have hcos_u : Real.cos u = (-1 : ℝ) ^ k * Real.cos θ := by
      have hθ : θ = u + (k : ℝ) * Real.pi := by dsimp only [u]; ring
      conv_rhs => rw [hθ]
      rw [Real.cos_add_int_mul_pi]
      have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, _root_.zpow_mul]
        norm_num
      linear_combination -(Real.cos u * hsq)
    rcases Int.even_or_odd k with ⟨t, hk⟩ | ⟨t, hk⟩
    · -- Even `k`: `cos u = cos θ`, so `u = zeroAngle a b n ⟨mNat, hm_lt⟩`
      have hpow1 : (-1 : ℝ) ^ k = 1 := by
        rw [hk, ← two_mul, _root_.zpow_mul]; norm_num
      rw [hpow1, one_mul] at hcos_u
      refine ⟨k, ⟨mNat, hm_lt⟩, ?_⟩
      have hu_eq : u = zeroAngle a b n ⟨mNat, hm_lt⟩ := by
        unfold zeroAngle
        rw [← hcos_θ_eq, ← hcos_u, Real.arccos_cos hu_nn hu_lt_pi.le]
      dsimp only [u] at hu_eq; linarith
    · -- Odd `k`: `cos u = -cos θ = r/a * cos(π - φ) = r/a * cos((2(n-1-mNat)+1)π/(2n))`
      have hpow1 : (-1 : ℝ) ^ k = -1 := by
        rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), _root_.zpow_mul]; norm_num
      rw [hpow1, neg_one_mul] at hcos_u
      let m' : ℕ := n - 1 - mNat
      have hm'_lt : m' < n := by omega
      have hangle_sym : (2 * (m' : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) =
          Real.pi - (2 * (mNat : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by
        have hm'_cast : (m' : ℝ) = (n : ℝ) - 1 - (mNat : ℝ) := by
          have : m' + 1 + mNat = n := by omega
          have hcast : ((m' + 1 + mNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
          push_cast at hcast; linarith
        rw [hm'_cast]
        field_simp [hn_pos.ne']
        ring
      have hcos_u_eq : Real.cos u =
          r / a * Real.cos ((2 * (m' : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := by
        rw [hangle_sym, Real.cos_pi_sub, hcos_u, hcos_θ_eq]
        ring
      refine ⟨k, ⟨m', hm'_lt⟩, ?_⟩
      have hu_eq : u = zeroAngle a b n ⟨m', hm'_lt⟩ := by
        unfold zeroAngle
        rw [← hcos_u_eq, Real.arccos_cos hu_nn hu_lt_pi.le]
      dsimp only [u] at hu_eq; linarith
  · rintro ⟨k, m, rfl⟩
    -- Shift by `k * π` preserves vanishing of `Tr(T(θ)^n)`
    have hshift : ∀ (z : ℤ) (x : ℝ),
        (transferMatrix a b ((z : ℝ) * Real.pi + x) ^ n).trace = 0 ↔
        (transferMatrix a b x ^ n).trace = 0 := by
      intro z x
      have hpow_z : ∀ (z : ℤ) (x : ℝ),
          (transferMatrix a b (x + (z : ℝ) * Real.pi) ^ n).trace =
            ((-1 : ℂ) ^ n) ^ z * (transferMatrix a b x ^ n).trace := by
        intro z
        refine Int.induction_on z ?_ ?_ ?_
        · intro x; simp
        · intro q ih x
          rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
            trace_pow_add_pi, ih, zpow_add₀ (pow_ne_zero n (by norm_num)), zpow_one]
          ring
        · intro q ih x
          have hstep := trace_pow_add_pi a b (x - ((q : ℝ) + 1) * Real.pi) n
          have harg : x - ((q : ℝ) + 1) * Real.pi + Real.pi =
              x + ((-(q : ℤ) : ℤ) : ℝ) * Real.pi := by
            push_cast; ring
          rw [harg, ih] at hstep
          have harg2 : x + ((-(q : ℤ) - 1 : ℤ) : ℝ) * Real.pi = x - ((q : ℝ) + 1) * Real.pi := by
            push_cast; ring
          rw [harg2]
          have hu : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
          have hinv : ((-1 : ℂ) ^ n)⁻¹ * ((-1 : ℂ) ^ n *
              (transferMatrix a b (x - ((q : ℝ) + 1) * Real.pi) ^ n).trace) =
              ((-1 : ℂ) ^ n)⁻¹ * (((-1 : ℂ) ^ n) ^ (-(q : ℤ)) *
                (transferMatrix a b x ^ n).trace) := congrArg (((-1 : ℂ) ^ n)⁻¹ * ·) hstep.symm
          rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul] at hinv
          rw [hinv, zpow_sub₀ hu, zpow_one, div_eq_inv_mul]
          ring
      rw [add_comm, hpow_z]
      have hne : ((-1 : ℂ) ^ n) ^ z ≠ 0 := zpow_ne_zero z (pow_ne_zero n (by norm_num))
      exact mul_eq_zero_iff_left hne
    rw [hshift]
    set θ₀ := zeroAngle a b n m
    have hbounds := zeroAngle_bounds ha hb hba m
    have hc_mem := criticalAngle_mem_Ioo ha hb hba
    -- `θ₀ ∈ (θ_c, π - θ_c)` implies `discriminant a b θ₀ < 0`
    have hD_neg : discriminant a b θ₀ < 0 := by
      rw [discriminant_eq_cos_sub]
      have hcos_θ₀ : Real.cos θ₀ =
          r / a * Real.cos ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := by
        unfold θ₀ zeroAngle
        apply Real.cos_arccos
        · have hr_le : r / a ≤ 1 := (div_le_one ha).mpr (by rw [Real.sqrt_le_left ha.le]; nlinarith)
          nlinarith [Real.neg_one_le_cos ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))),
            div_pos hr_pos ha]
        · have hr_le : r / a ≤ 1 := (div_le_one ha).mpr (by rw [Real.sqrt_le_left ha.le]; nlinarith)
          nlinarith [Real.cos_le_one ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))),
            div_pos hr_pos ha]
      have hα_pos : 0 < (2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by positivity
      have hα_lt : (2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) < Real.pi := by
        rw [div_lt_iff₀ (by positivity)]
        have hm_lt : (m.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast m.isLt
        nlinarith [Real.pi_pos]
      have hsin_pos : 0 < Real.sin ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) :=
        Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
      have hcos_sq_lt : Real.cos ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) ^ 2 < 1 := by
        have := Real.sin_sq_add_cos_sq ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ)))
        nlinarith
      have ha_cos : a * Real.cos θ₀ =
          r * Real.cos ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := by
        rw [hcos_θ₀]; field_simp [ha.ne']
      rw [ha_cos, mul_pow, hr_sq]
      nlinarith
    rw [trace_pow_of_discriminant_neg ha hb hba hD_neg n]
    have hcos_θ₀ : Real.cos θ₀ =
        r / a * Real.cos ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := by
      unfold θ₀ zeroAngle
      apply Real.cos_arccos
      · have hr_le : r / a ≤ 1 := (div_le_one ha).mpr (by rw [Real.sqrt_le_left ha.le]; nlinarith)
        nlinarith [Real.neg_one_le_cos ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))),
          div_pos hr_pos ha]
      · have hr_le : r / a ≤ 1 := (div_le_one ha).mpr (by rw [Real.sqrt_le_left ha.le]; nlinarith)
        nlinarith [Real.cos_le_one ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))),
          div_pos hr_pos ha]
    have harg : a * Real.cos θ₀ / r =
        Real.cos ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) := by
      rw [hcos_θ₀]; field_simp [ha.ne', hr_pos.ne']
    have hα_nn : 0 ≤ (2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by positivity
    have hα_le : (2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have hm_lt : (m.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast m.isLt
      nlinarith [Real.pi_pos]
    rw [harg, Real.arccos_cos hα_nn hα_le]
    have hn_mul : (n : ℝ) * ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) =
        (m.val : ℝ) * Real.pi + Real.pi / 2 := by
      field_simp [hn_pos.ne']
    rw [hn_mul, Real.cos_eq_zero_iff.mpr ⟨(m.val : ℤ), by push_cast; ring⟩]
    simp

/-- Regime (ii) (`b = a`, all `n ≥ 1`): `Tr(T(θ)^n) = (2 a cos θ)^n`. -/
theorem trace_pow_of_b_eq_a (a : ℝ) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    (transferMatrix a a θ ^ n).trace = (((2 * a * Real.cos θ) ^ n : ℝ) : ℂ) := by
  rw [trace_pow_eq_eig_pow_sum]
  have hD : discriminant a a θ = (a * Real.cos θ) ^ 2 := by
    rw [discriminant_eq_cos_sub]; ring
  have hs : sqrtDisc a a θ = ((|a * Real.cos θ| : ℝ) : ℂ) := by
    unfold sqrtDisc
    rw [hD, if_pos (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hcases : (eigPlus a a θ = ((2 * a * Real.cos θ : ℝ) : ℂ) ∧ eigMinus a a θ = 0) ∨
      (eigPlus a a θ = 0 ∧ eigMinus a a θ = ((2 * a * Real.cos θ : ℝ) : ℂ)) := by
    rcases le_or_gt 0 (a * Real.cos θ) with hnn | hneg
    · left
      unfold eigPlus eigMinus
      rw [hs, abs_of_nonneg hnn]
      constructor <;> push_cast <;> ring
    · right
      unfold eigPlus eigMinus
      rw [hs, abs_of_neg hneg]
      constructor <;> push_cast <;> ring
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, zero_pow (by omega), add_zero, ← Complex.ofReal_pow]
  · rw [h1, h2, zero_pow (by omega), zero_add, ← Complex.ofReal_pow]

/-- Regime (ii) (`b = a > 0`, all `n ≥ 1`): `normalizedTilt a a n θ = (cos θ)^n`. -/
theorem normalizedTilt_of_b_eq_a {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    normalizedTilt a a n θ = ((Real.cos θ ^ n : ℝ) : ℂ) := by
  unfold normalizedTilt
  rw [trace_pow_of_b_eq_a a hn θ, trace_pow_zero_eq ha.le n]
  have hden : (a + a) ^ n + (a - a) ^ n = (2 * a) ^ n := by
    rw [sub_self, zero_pow (by omega), add_zero]; ring
  rw [hden, ← Complex.ofReal_div]
  have h2a_ne : (2 * a) ^ n ≠ 0 := (pow_pos (by linarith) n).ne'
  rw [mul_pow, mul_div_cancel_left₀ _ h2a_ne]

/-- Exact real zero set in Regime (ii) (`b = a > 0`, all `n ≥ 1`):
`normalizedTilt a a n θ = 0 ↔ cos θ = 0 ↔ ∃ k : ℤ, θ = π / 2 + k π`. -/
theorem zero_set_of_b_eq_a {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    normalizedTilt a a n θ = 0 ↔ ∃ k : ℤ, θ = Real.pi / 2 + (k : ℝ) * Real.pi := by
  rw [normalizedTilt_of_b_eq_a ha hn θ]
  have h1 : (((Real.cos θ ^ n : ℝ) : ℂ) = 0) ↔ Real.cos θ = 0 := by
    constructor
    · intro h
      have hr : Real.cos θ ^ n = 0 := by exact_mod_cast h
      exact eq_zero_of_pow_eq_zero hr
    · intro h
      have hn0 : n ≠ 0 := by omega
      simp [h, zero_pow hn0]
  rw [h1, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

/-- Regime (iii) (`0 < a < b`), even `n ≥ 2` (encoded as `1 ≤ n` and `Even n`):
`normalizedTilt a b n θ ≠ 0` for all `θ : ℝ` (empty real zero set, proved via
`discriminant a b θ > 0` and positivity of the real eigenvalue power sum). -/
theorem normalizedTilt_ne_zero_of_a_lt_b_even {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {n : ℕ} (hn : 1 ≤ n) (heven : Even n) (θ : ℝ) :
    normalizedTilt a b n θ ≠ 0 := by
  have hb : 0 < b := lt_trans ha hab
  rw [ne_eq, normalizedTilt_eq_zero_iff ha hb hn]
  have hD_pos : 0 < discriminant a b θ := by
    unfold discriminant
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith
  let x := a * Real.cos θ + Real.sqrt (discriminant a b θ)
  let y := a * Real.cos θ - Real.sqrt (discriminant a b θ)
  have htr : (transferMatrix a b θ ^ n).trace = ((x ^ n + y ^ n : ℝ) : ℂ) := by
    rw [trace_pow_eq_eig_pow_sum]
    have hs : sqrtDisc a b θ = (Real.sqrt (discriminant a b θ) : ℂ) := by
      unfold sqrtDisc; rw [if_pos hD_pos.le]
    have hep : eigPlus a b θ = (x : ℂ) := by unfold eigPlus; rw [hs, ← Complex.ofReal_add]
    have hem : eigMinus a b θ = (y : ℂ) := by unfold eigMinus; rw [hs, ← Complex.ofReal_sub]
    rw [hep, hem, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  rw [htr]
  obtain ⟨k, rfl⟩ := heven
  have hsqrt_gt : |a * Real.cos θ| < Real.sqrt (discriminant a b θ) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs, discriminant_eq_cos_sub]
    nlinarith
  have hx_pos : 0 < x := by
    dsimp only [x]; linarith [(abs_lt.mp hsqrt_gt).1, (abs_lt.mp hsqrt_gt).2]
  have hy_neg : y < 0 := by
    dsimp only [y]; linarith [(abs_lt.mp hsqrt_gt).1, (abs_lt.mp hsqrt_gt).2]
  have hsum_pos : 0 < x ^ (k + k) + y ^ (k + k) := by
    have h1 : 0 < x ^ (k + k) := pow_pos hx_pos _
    have h2 : 0 ≤ y ^ (k + k) := by
      rw [show k + k = 2 * k by ring, pow_mul]; positivity
    linarith
  exact_mod_cast hsum_pos.ne'

/-- Regime (iii) (`0 < a < b`), odd `n`: exact real zero set
`normalizedTilt a b n θ = 0 ↔ ∃ k : ℤ, θ = π / 2 + k π` (proved via `discriminant a b θ > 0`
and `x^n + y^n = 0 ↔ x + y = 0 ↔ cos θ = 0`). -/
theorem zero_set_of_a_lt_b_odd {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {n : ℕ} (hodd : Odd n) (θ : ℝ) :
    normalizedTilt a b n θ = 0 ↔ ∃ k : ℤ, θ = Real.pi / 2 + (k : ℝ) * Real.pi := by
  have hb : 0 < b := lt_trans ha hab
  obtain ⟨q, rfl⟩ := hodd
  have hn : 1 ≤ 2 * q + 1 := by omega
  rw [normalizedTilt_eq_zero_iff ha hb hn]
  have hD_pos : 0 < discriminant a b θ := by
    unfold discriminant
    have hsin : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    nlinarith
  let x := a * Real.cos θ + Real.sqrt (discriminant a b θ)
  let y := a * Real.cos θ - Real.sqrt (discriminant a b θ)
  have htr : (transferMatrix a b θ ^ (2 * q + 1)).trace =
      ((x ^ (2 * q + 1) + y ^ (2 * q + 1) : ℝ) : ℂ) := by
    rw [trace_pow_eq_eig_pow_sum]
    have hs : sqrtDisc a b θ = (Real.sqrt (discriminant a b θ) : ℂ) := by
      unfold sqrtDisc; rw [if_pos hD_pos.le]
    have hep : eigPlus a b θ = (x : ℂ) := by unfold eigPlus; rw [hs, ← Complex.ofReal_add]
    have hem : eigMinus a b θ = (y : ℂ) := by unfold eigMinus; rw [hs, ← Complex.ofReal_sub]
    rw [hep, hem, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  rw [htr]
  have hcast_zero : (((x ^ (2 * q + 1) + y ^ (2 * q + 1) : ℝ) : ℂ) = 0) ↔
      x ^ (2 * q + 1) + y ^ (2 * q + 1) = 0 := by
    exact_mod_cast Iff.rfl
  rw [hcast_zero]
  have hodd_iff : x ^ (2 * q + 1) + y ^ (2 * q + 1) = 0 ↔ x + y = 0 := by
    have hneg_pow : (-y) ^ (2 * q + 1) = -(y ^ (2 * q + 1)) := by
      rw [Odd.neg_pow ⟨q, rfl⟩]
    constructor
    · intro h
      have heq : x ^ (2 * q + 1) = (-y) ^ (2 * q + 1) := by linarith [hneg_pow]
      have hxy : x = -y := (Odd.strictMono_pow ⟨q, rfl⟩).injective heq
      linarith
    · intro h
      have hxy : x = -y := by linarith
      rw [hxy, hneg_pow]; ring
  rw [hodd_iff]
  have hxy_sum : x + y = 2 * a * Real.cos θ := by dsimp only [x, y]; ring
  rw [hxy_sum]
  have hcos_iff : 2 * a * Real.cos θ = 0 ↔ Real.cos θ = 0 := by
    have h2a : 2 * a ≠ 0 := by linarith
    exact mul_eq_zero_iff_left h2a
  rw [hcos_iff, Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

/-! ### Section 3: Exact Zero-Free Distance (`T002_22.zeroDistance`) and `n → ∞` Limits -/

/-- For `0 < b < a` and `n ≥ 1`, `firstZero a b n` lies strictly above
`criticalAngle a b = arcsin(b / a)` and at most `π / 2`. -/
theorem firstZero_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    {n : ℕ} (hn : 1 ≤ n) :
    criticalAngle a b < firstZero a b n ∧ firstZero a b n ≤ Real.pi / 2 := by
  have h0 : firstZero a b n = zeroAngle a b n ⟨0, by omega⟩ := by
    unfold firstZero zeroAngle; simp
  have hgt : criticalAngle a b < firstZero a b n := by
    rw [h0]; exact (zeroAngle_bounds ha hb hba ⟨0, by omega⟩).1
  have hle : firstZero a b n ≤ Real.pi / 2 := by
    unfold firstZero
    have hsub_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
    have hfrac_nn : 0 ≤ Real.sqrt (a ^ 2 - b ^ 2) / a := by positivity
    have hcos_nn : 0 ≤ Real.cos (Real.pi / (2 * (n : ℝ))) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have : 0 < Real.pi / (2 * (n : ℝ)) := by positivity
        linarith [Real.pi_pos]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hprod_nn : 0 ≤ Real.sqrt (a ^ 2 - b ^ 2) / a * Real.cos (Real.pi / (2 * (n : ℝ))) :=
      mul_nonneg hfrac_nn hcos_nn
    have hle_arccos := Real.arccos_le_arccos hprod_nn
    simpa [Real.arccos_zero] using hle_arccos
  exact ⟨hgt, hle⟩

/-- For `0 < b < a`, `firstZero a b n` is strictly decreasing in `n ≥ 1`. -/
theorem firstZero_strictAnti {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    firstZero a b n < firstZero a b m := by
  unfold firstZero
  have hsub_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
  have hr_pos : 0 < Real.sqrt (a ^ 2 - b ^ 2) := Real.sqrt_pos.mpr hsub_pos
  have hfrac_pos : 0 < Real.sqrt (a ^ 2 - b ^ 2) / a := div_pos hr_pos ha
  have hfrac_le : Real.sqrt (a ^ 2 - b ^ 2) / a ≤ 1 :=
    (div_le_one ha).mpr (by rw [Real.sqrt_le_left ha.le]; nlinarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn_r : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
  have hang_lt : Real.pi / (2 * (n : ℝ)) < Real.pi / (2 * (m : ℝ)) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hang_n_nn : 0 ≤ Real.pi / (2 * (n : ℝ)) := by positivity
  have hang_m_le : Real.pi / (2 * (m : ℝ)) ≤ Real.pi := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have : Real.pi / (2 * (m : ℝ)) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    linarith [Real.pi_pos]
  have hcos_lt : Real.cos (Real.pi / (2 * (m : ℝ))) < Real.cos (Real.pi / (2 * (n : ℝ))) :=
    Real.strictAntiOn_cos ⟨hang_n_nn, le_trans hang_lt.le hang_m_le⟩
      ⟨le_trans hang_n_nn hang_lt.le, hang_m_le⟩ hang_lt
  have hprod_lt : Real.sqrt (a ^ 2 - b ^ 2) / a * Real.cos (Real.pi / (2 * (m : ℝ))) <
      Real.sqrt (a ^ 2 - b ^ 2) / a * Real.cos (Real.pi / (2 * (n : ℝ))) :=
    mul_lt_mul_of_pos_left hcos_lt hfrac_pos
  have hprod_ge : -1 ≤ Real.sqrt (a ^ 2 - b ^ 2) / a * Real.cos (Real.pi / (2 * (m : ℝ))) := by
    nlinarith [Real.neg_one_le_cos (Real.pi / (2 * (m : ℝ)))]
  have hprod_le : Real.sqrt (a ^ 2 - b ^ 2) / a * Real.cos (Real.pi / (2 * (n : ℝ))) ≤ 1 := by
    nlinarith [Real.cos_le_one (Real.pi / (2 * (n : ℝ)))]
  exact Real.arccos_lt_arccos hprod_ge hprod_lt hprod_le

/-- Exact zero-free distance in Regime (i) (`0 < b < a`, all `n ≥ 1`):
`T002_22.zeroDistance (normalizedTilt a b n) = ENNReal.ofReal (firstZero a b n)`. -/
theorem zeroDistance_of_b_lt_a {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a)
    {n : ℕ} (hn : 1 ≤ n) :
    T002_22.zeroDistance (normalizedTilt a b n) = ENNReal.ofReal (firstZero a b n) := by
  have hfb := firstZero_bounds ha hb hba hn
  have hc_mem := criticalAngle_mem_Ioo ha hb hba
  have hf_pos : 0 < firstZero a b n := lt_trans hc_mem.1 hfb.1
  apply T002_22.zeroDistance_of_first_zero hf_pos.le
  · intro θ hθ hzero
    rw [zero_set_of_b_lt_a ha hb hba hn] at hzero
    obtain ⟨k, m, rfl⟩ := hzero
    have hzm_bounds := zeroAngle_bounds ha hb hba m
    have hzm_ge_first : firstZero a b n ≤ zeroAngle a b n m := by
      unfold firstZero zeroAngle
      have hsub_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
      have hfrac_pos : 0 < Real.sqrt (a ^ 2 - b ^ 2) / a := by positivity
      have hfrac_le : Real.sqrt (a ^ 2 - b ^ 2) / a ≤ 1 :=
        (div_le_one ha).mpr (by rw [Real.sqrt_le_left ha.le]; nlinarith)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hα0_nn : 0 ≤ Real.pi / (2 * (n : ℝ)) := by positivity
      have hαm_le : (2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi := by
        rw [div_le_iff₀ (by positivity)]
        have hm_lt : (m.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast m.isLt
        nlinarith [Real.pi_pos]
      have hα_le : Real.pi / (2 * (n : ℝ)) ≤ (2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (0 : ℝ) ≤ (m.val : ℝ) := Nat.cast_nonneg _
        nlinarith [Real.pi_pos]
      have hcos_le : Real.cos ((2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) ≤
          Real.cos (Real.pi / (2 * (n : ℝ))) :=
        Real.antitoneOn_cos ⟨hα0_nn, le_trans hα_le hαm_le⟩ ⟨le_trans hα0_nn hα_le, hαm_le⟩ hα_le
      exact Real.arccos_le_arccos (mul_le_mul_of_nonneg_left hcos_le hfrac_pos.le)
    have hzm_le_pi_sub_first : zeroAngle a b n m ≤ Real.pi - firstZero a b n := by
      have hm'_lt : n - 1 - m.val < n := by omega
      have hsym : zeroAngle a b n m = Real.pi - zeroAngle a b n ⟨n - 1 - m.val, hm'_lt⟩ := by
        unfold zeroAngle
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((n - 1 - m.val : ℕ) : ℝ) = (n : ℝ) - 1 - (m.val : ℝ) := by
          have : (n - 1 - m.val) + 1 + m.val = n := by omega
          have h := congrArg (Nat.cast (R := ℝ)) this
          push_cast at h; linarith
        have hang : (2 * ((n - 1 - m.val : ℕ) : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) =
            Real.pi - (2 * (m.val : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by
          rw [hcast]; field_simp [hn_pos.ne']; ring
        rw [hang, Real.cos_pi_sub, mul_neg, Real.arccos_neg]; ring
      have hge := (by
        unfold firstZero zeroAngle
        have hsub_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
        have hfrac_pos : 0 < Real.sqrt (a ^ 2 - b ^ 2) / a := by positivity
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hα0_nn : 0 ≤ Real.pi / (2 * (n : ℝ)) := by positivity
        have hαm_le : (2 * ((n - 1 - m.val : ℕ) : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) ≤ Real.pi := by
          rw [div_le_iff₀ (by positivity)]
          have : ((n - 1 - m.val : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm'_lt
          nlinarith [Real.pi_pos]
        have hα_le : Real.pi / (2 * (n : ℝ)) ≤
            (2 * ((n - 1 - m.val : ℕ) : ℝ) + 1) * Real.pi / (2 * (n : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : (0 : ℝ) ≤ ((n - 1 - m.val : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith [Real.pi_pos]
        have hcos_le : Real.cos ((2 * ((n - 1 - m.val : ℕ) : ℝ) + 1) * Real.pi / (2 * (n : ℝ))) ≤
            Real.cos (Real.pi / (2 * (n : ℝ))) :=
          Real.antitoneOn_cos ⟨hα0_nn, le_trans hα_le hαm_le⟩ ⟨le_trans hα0_nn hα_le, hαm_le⟩ hα_le
        exact Real.arccos_le_arccos (mul_le_mul_of_nonneg_left hcos_le hfrac_pos.le) :
        firstZero a b n ≤ zeroAngle a b n ⟨n - 1 - m.val, hm'_lt⟩)
      linarith
    have hge_first : firstZero a b n ≤ |(k : ℝ) * Real.pi + zeroAngle a b n m| := by
      rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        have hneg_val : (k : ℝ) * Real.pi + zeroAngle a b n m ≤ -firstZero a b n := by
          nlinarith [Real.pi_pos]
        have : firstZero a b n ≤ -((k : ℝ) * Real.pi + zeroAngle a b n m) := by linarith
        exact le_trans this (neg_le_abs _)
      · have hpos : 0 < zeroAngle a b n m := lt_of_lt_of_le hf_pos hzm_ge_first
        rw [hk_zero, Int.cast_zero, zero_mul, zero_add, abs_of_pos hpos]
        exact hzm_ge_first
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have hpos_val : firstZero a b n ≤ (k : ℝ) * Real.pi + zeroAngle a b n m := by
          nlinarith [Real.pi_pos]
        exact le_trans hpos_val (le_abs_self _)
    linarith
  · rw [zero_set_of_b_lt_a ha hb hba hn]
    refine ⟨0, ⟨0, by omega⟩, ?_⟩
    unfold firstZero zeroAngle; simp

/-- Asymptotic limit in Regime (i) (`0 < b < a`): as ring length `k + 1 → ∞`,
`T002_22.zeroDistance (normalizedTilt a b (k + 1))` converges to
`ENNReal.ofReal (criticalAngle a b) = ENNReal.ofReal (arcsin(b / a))`, the
eigenvalue-degeneracy angle characterized in `discriminant_criticalAngle`. -/
theorem tendsto_zeroDistance_of_b_lt_a {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
    Tendsto (fun k : ℕ => T002_22.zeroDistance (normalizedTilt a b (k + 1)))
      atTop (𝓝 (ENNReal.ofReal (criticalAngle a b))) := by
  have hcongr : (fun k : ℕ => T002_22.zeroDistance (normalizedTilt a b (k + 1))) =
      fun k : ℕ => ENNReal.ofReal (firstZero a b (k + 1)) := by
    ext k
    exact zeroDistance_of_b_lt_a ha hb hba (Nat.succ_pos k)
  rw [hcongr]
  have hreal : Tendsto (fun k : ℕ => firstZero a b (k + 1)) atTop (𝓝 (criticalAngle a b)) := by
    rw [criticalAngle_eq_arccos ha hb hba.le]
    unfold firstZero
    have harg0 : Tendsto (fun k : ℕ => Real.pi / (2 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.pi / 2)).comp
        (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, div_div] using h
    have hcos1 : Tendsto (fun k : ℕ => Real.cos (Real.pi / (2 * ((k + 1 : ℕ) : ℝ)))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp harg0
    have hmul : Tendsto (fun k : ℕ => Real.sqrt (a ^ 2 - b ^ 2) / a *
        Real.cos (Real.pi / (2 * ((k + 1 : ℕ) : ℝ)))) atTop (𝓝 (Real.sqrt (a ^ 2 - b ^ 2) / a)) := by
      simpa using hcos1.const_mul (Real.sqrt (a ^ 2 - b ^ 2) / a)
    exact (Real.continuous_arccos.tendsto _).comp hmul
  exact (ENNReal.continuous_ofReal.tendsto _).comp hreal

/-- Exact zero-free distance in Regime (ii) (`b = a > 0`, all `n ≥ 1`): constant `π / 2`
(= `criticalAngle a a = arcsin(a / a)`). -/
theorem zeroDistance_of_b_eq_a {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    T002_22.zeroDistance (normalizedTilt a a n) = ENNReal.ofReal (Real.pi / 2) := by
  apply T002_22.zeroDistance_of_first_zero (by positivity)
  · intro θ hθ
    rw [normalizedTilt_of_b_eq_a ha hn θ]
    have hcos := T002_22.cos_ne_zero_of_abs_lt hθ
    have hreal : Real.cos θ ≠ 0 := by exact_mod_cast hcos
    exact_mod_cast pow_ne_zero n hreal
  · rw [normalizedTilt_of_b_eq_a ha hn, Real.cos_pi_div_two, zero_pow (by omega)]
    simp

theorem tendsto_zeroDistance_of_b_eq_a {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => T002_22.zeroDistance (normalizedTilt a a (k + 1)))
      atTop (𝓝 (ENNReal.ofReal (Real.pi / 2))) ∧
    criticalAngle a a = Real.pi / 2 := by
  refine ⟨?_, ?_⟩
  · have hcongr : (fun k : ℕ => T002_22.zeroDistance (normalizedTilt a a (k + 1))) =
        fun _ => ENNReal.ofReal (Real.pi / 2) := by
      ext k; exact zeroDistance_of_b_eq_a ha (Nat.succ_pos k)
    rw [hcongr]
    exact tendsto_const_nhds
  · unfold criticalAngle
    rw [div_self ha.ne', Real.arcsin_one]

/-- Exact zero-free distance in Regime (iii) (`0 < a < b`), odd `n`: constant `π / 2`. -/
theorem zeroDistance_of_a_lt_b_odd {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {n : ℕ} (hodd : Odd n) :
    T002_22.zeroDistance (normalizedTilt a b n) = ENNReal.ofReal (Real.pi / 2) := by
  apply T002_22.zeroDistance_of_first_zero (by positivity)
  · intro θ hθ hzero
    rw [zero_set_of_a_lt_b_odd ha hab hodd] at hzero
    obtain ⟨k, rfl⟩ := hzero
    have hge : Real.pi / 2 ≤ |Real.pi / 2 + (k : ℝ) * Real.pi| := by
      rcases lt_trichotomy k 0 with hk_neg | hk_zero | hk_pos
      · have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk_neg
        have : Real.pi / 2 ≤ -(Real.pi / 2 + (k : ℝ) * Real.pi) := by nlinarith [Real.pi_pos]
        exact le_trans this (neg_le_abs _)
      · rw [hk_zero, Int.cast_zero, zero_mul, add_zero]
        exact le_abs_self _
      · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have : Real.pi / 2 ≤ Real.pi / 2 + (k : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
        exact le_trans this (le_abs_self _)
    linarith
  · rw [zero_set_of_a_lt_b_odd ha hab hodd]
    exact ⟨0, by simp⟩

/-- Exact zero-free distance in Regime (iii) (`0 < a < b`), even `n ≥ 2`: `+∞` (`⊤`),
since `normalizedTilt a b n` has no real zeros. -/
theorem zeroDistance_of_a_lt_b_even {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    T002_22.zeroDistance (normalizedTilt a b n) = ⊤ := by
  unfold T002_22.zeroDistance
  simp [normalizedTilt_ne_zero_of_a_lt_b_even ha hab hn heven]

/-- In Regime (iii) (`0 < a < b`), the zero-free distance sequence alternates between
`ENNReal.ofReal (π / 2)` (odd lengths `2 k + 1`) and `⊤` (even lengths `2 k + 2`), so it
has no limit in `ℝ≥0∞` as `n → ∞`. -/
theorem not_tendsto_zeroDistance_of_a_lt_b {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ¬ ∃ L : ℝ≥0∞,
      Tendsto (fun k : ℕ => T002_22.zeroDistance (normalizedTilt a b (k + 1))) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hodd_sub : Tendsto (fun m : ℕ => T002_22.zeroDistance (normalizedTilt a b (2 * m + 1)))
      atTop (𝓝 (ENNReal.ofReal (Real.pi / 2))) := by
    have hconst : (fun m : ℕ => T002_22.zeroDistance (normalizedTilt a b (2 * m + 1))) =
        fun _ => ENNReal.ofReal (Real.pi / 2) := by
      ext m; exact zeroDistance_of_a_lt_b_odd ha hab ⟨m, rfl⟩
    rw [hconst]; exact tendsto_const_nhds
  have heven_sub : Tendsto (fun m : ℕ => T002_22.zeroDistance (normalizedTilt a b (2 * m + 2)))
      atTop (𝓝 ⊤) := by
    have hconst : (fun m : ℕ => T002_22.zeroDistance (normalizedTilt a b (2 * m + 2))) =
        fun _ => ⊤ := by
      ext m; exact zeroDistance_of_a_lt_b_even ha hab (by omega) ⟨m + 1, by omega⟩
    rw [hconst]; exact tendsto_const_nhds
  have h1 : Tendsto (fun m : ℕ => T002_22.zeroDistance (normalizedTilt a b (2 * m + 1)))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 2 * m) tendsto_id)
  have h2 : Tendsto (fun m : ℕ => T002_22.zeroDistance (normalizedTilt a b (2 * m + 2)))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_mono (fun m => by omega : ∀ m : ℕ, m ≤ 2 * m + 1) tendsto_id)
  have hL1 : L = ENNReal.ofReal (Real.pi / 2) := tendsto_nhds_unique h1 hodd_sub
  have hL2 : L = ⊤ := tendsto_nhds_unique h2 heven_sub
  exact ENNReal.ofReal_ne_top (hL1.symm.trans hL2)

/-! ### Section 4: Explicit Non-Factorization Witness at `n = 2` -/

/-- Exact `n = 1` closed form for `a > 0`: `normalizedTilt a b 1 θ = cos θ` (independent
of `b`). -/
theorem normalizedTilt_one {a b : ℝ} (ha : 0 < a) (θ : ℝ) :
    normalizedTilt a b 1 θ = (Real.cos θ : ℂ) := by
  unfold normalizedTilt
  rw [pow_one, pow_one, transferMatrix_trace, transferMatrix_trace, Real.cos_zero, mul_one,
    ← Complex.ofReal_div]
  have h2a : (2 * a : ℝ) ≠ 0 := by linarith
  rw [mul_div_cancel_left₀ (Real.cos θ) h2a]

/-- Exact `n = 2` closed form and non-factorization biconditional for `a > 0`, `b > 0`:
`normalizedTilt a b 2 θ = (a² cos(2 θ) + b²) / (a² + b²)`, and
`normalizedTilt a b 2 θ = (normalizedTilt a b 1 θ)² ↔ a = b ∨ sin θ = 0`.
Thus for `a ≠ b`, the `2 × 2` transfer-matrix tilt genuinely does not factor as `g(θ)^n`. -/
theorem normalizedTilt_two_nonfactorizing {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    normalizedTilt a b 2 θ = (((a ^ 2 * Real.cos (2 * θ) + b ^ 2) / (a ^ 2 + b ^ 2) : ℝ) : ℂ) ∧
    (normalizedTilt a b 2 θ = normalizedTilt a b 1 θ ^ 2 ↔ a = b ∨ Real.sin θ = 0) := by
  have hden2 : (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by ring
  have htr2 : (transferMatrix a b θ ^ 2).trace =
      ((2 * (a ^ 2 * Real.cos (2 * θ) + b ^ 2) : ℝ) : ℂ) := by
    rw [transferMatrix_sq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, transferMatrix_trace, Matrix.trace_one, Fintype.card_fin]
    have hcos2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    push_cast [hcos2]
    ring
  have hnorm2 : normalizedTilt a b 2 θ =
      (((a ^ 2 * Real.cos (2 * θ) + b ^ 2) / (a ^ 2 + b ^ 2) : ℝ) : ℂ) := by
    unfold normalizedTilt
    rw [htr2, trace_pow_zero_eq hb.le 2, hden2]
    have hpos : (a ^ 2 + b ^ 2 : ℝ) ≠ 0 := (by positivity : 0 < a ^ 2 + b ^ 2).ne'
    have hposC : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos
    push_cast
    field_simp [hposC]
  refine ⟨hnorm2, ?_⟩
  rw [hnorm2, normalizedTilt_one ha θ]
  have hpos : 0 < a ^ 2 + b ^ 2 := by positivity
  have hcast : ((((a ^ 2 * Real.cos (2 * θ) + b ^ 2) / (a ^ 2 + b ^ 2) : ℝ) : ℂ) =
      (Real.cos θ : ℂ) ^ 2) ↔
      (a ^ 2 * Real.cos (2 * θ) + b ^ 2) / (a ^ 2 + b ^ 2) = Real.cos θ ^ 2 := by
    exact_mod_cast Iff.rfl
  rw [hcast, div_eq_iff hpos.ne']
  have hcos2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
    linarith [Real.cos_two_mul' θ, Real.sin_sq_add_cos_sq θ]
  have hsc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hcos2, hsc]
  have hdiff : (a ^ 2 * (1 - 2 * Real.sin θ ^ 2) + b ^ 2 = (1 - Real.sin θ ^ 2) * (a ^ 2 + b ^ 2)) ↔
      (b - a) * (b + a) * Real.sin θ ^ 2 = 0 := by
    constructor <;> intro h <;> linarith
  rw [hdiff, mul_eq_zero, mul_eq_zero]
  have hsum_ne : b + a ≠ 0 := by linarith
  simp only [hsum_ne, or_false, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

/-! ### Section 5: Upstream Source Provenance -/

def t002_33_provenance : LeanProvenance where
  localDecl := ``tendsto_zeroDistance_of_b_lt_a
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_33_provenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_33
