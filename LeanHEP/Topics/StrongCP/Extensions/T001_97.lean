/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_27
import LeanHEP.Topics.StrongCP.Extensions.T001_42
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact `EQ-10` index range, Minkowski Stokes-line reversal, and convention checks (`T001-97`)

Formalizes the mathematical content of `ANOM-001-16` (`Ai:2020ptm`, arXiv:2001.07152v5,
`CPlimits.tex`):

1. **Part 1 — Derivative recurrence and exact index condition (`Ai:2020ptm#EQ-10`,
   `eq:derszero`, `L1827`):** For any `g : ℤ → ℝ → ℂ` and `c : ℂ` satisfying
   `g d 0 = δ_{d, 0}` and `HasDerivAt (g d) (c * (g (d + 1) w + g (d - 1) w)) w` for all
   `d : ℤ`, `w : ℝ`, we prove by induction that
   `iteratedDeriv n (g d) w = c^n ∑_{m=0}^n C(n, m) g (d - n + 2m) w`, evaluate at `w = 0`,
   prove the exact nonvanishing condition `(n = 0 ∨ c ≠ 0) ∧ ∃ k : ℕ, (n : ℤ) - |d| = 2 * k`,
   for `c ≠ 0` classify every counterexample to the weaker condition `∃ k : ℕ, (n : ℤ) - d = 2 * k`
   as `d < -n ∧ 2 ∣ (n - d)` (with explicit counterexamples `(n, d) = (0, -2)` for all `c`,
   `(1, -3)` for all `c`, and `(1, 1)` for `c = 0`), and sum the formal Taylor series to
   `besselISer d (2 * c * w)`. Identifying this sum with `g d w` needs a separate
   justification, such as the analyticity argument invoked at L1832.

2. **Part 2 — Complex modified Bessel function `besselIC`, Stokes line `Re z = 0`, and
   truncated phase sums (`Ai:2020ptm#EQ-04`, `#ASSUMP-04`, `#LIMIT-02`, `#EQ-13`):**
   In the cited L1193–1224 passage, EQ-04 is the display at L1193–1201 and
   ASSUMP-04 is the regulator discussion at L1219–1224. LIMIT-02 refers to
   the open-sector asymptotic at L1532–1535. The finite sums here test the
   cancellation step in EQ-13 (L1908–1912) at fixed cutoff. They do not
   evaluate the full correlator or condensates.
   Defining `besselIC d z = π⁻¹ ∫_0^π exp(z cos t) cos(d t) dt`, we prove agreement with
   `AnalyticInsertion.besselI` on `ℝ`, agreement with `besselISer` on all of `ℂ`, parity
   `besselIC (-d) z = besselIC d z` and `besselIC d (-z) = (-1)^|d| besselIC d z`, hence
   oddness of `r_{d,s}(z) = besselIC (d + s) z / besselIC d z` for `s = ±1`. Using dominated
   convergence after rescaling `t = u / √R`, we prove that as `R → +∞`, `besselIC d (R e^{iφ})`
   is eventually nonzero and `besselIC (d + s) (R e^{iφ}) / besselIC d (R e^{iφ})` converges to
   `+1` for `|φ| < π/2` and any `s : ℤ` (hence for `z = 2 i κ x e^{-iε}` as `x → +∞` with
   `κ > 0, 0 < ε < π, s ∈ {±1}`) and to `-1` for `π/2 < |φ| ≤ π` and `s ∈ {±1}` (hence for
   `z = 2 i κ x e^{+iε}` as `x → +∞`), reversing the sign of the asymptotic Bessel ratio (which
   in the paper multiplies the instanton term). On the Stokes line `Re z = 0` (`z = ±i x`), we
   prove `besselIC d (i x) = i^d besselJ d x`, prove `besselJ d` has infinitely many simple
   positive zeros via Bessel's ODE and Sturm comparison, show `r_{d,s}(i x) = i s J_{d+s}(x) / J_d(x)`
   has `Re = 0` for `s ∈ {±1}`, and obtain the identity at `-i x` by `besselIC_ratio_neg`.
   At a denominator zero, Lean assigns the quotient the value zero for any numerator.
   The witnesses in `Audits/R001_97.lean` give two examples. At the origin both `I₂` and `I₁`
   vanish, and as nonzero real `x → 0`, `I₁(i x)` is eventually nonzero and `I₂(i x) / I₁(i x) → 0`.
   For every integer `d`, each fixed `s ∈ {±1}` and every `a > 2|d|`, there is an `x ∈ (a, a + 2π)`
   where `I_d(i x) = 0` and `I_{d+s}(i x) ≠ 0`.
   The follow-up audit `R_F001_97.lean` checks the punctured limits. At any positive
   zero `t` of `J_d`, the product `(x − t) r_{d,s}(i x)` tends to `−i` as real `x → t`
   through `x ≠ t`. At the origin, `x I₀(i x) / I₁(i x)` tends to `−2i`.
   As `x → +∞`, we prove that `r_{d,s}(i x)` has neither a finite limit nor an infinite limit in norm
   (and `r_{d,s}(-i x)` has no finite limit). Finally, reusing `AnalyticInsertion.all_corrections`, we prove
   exact `x → +∞` limits of the finite truncated ratios `truncRatio1` (with `w = -e^{iθ}`) and
   `truncRatio2` (with `u = e^{iθ}`) both away from and at roots of the Dirichlet kernel
   `D_N(w) = 0` (for `truncRatio1`) and `D_N(u) = 0` (for `truncRatio2`), where
   `D_N(ζ) = ∑_{d=-N}^N ζ^d`, evaluating `N = 10` explicitly to `1 ± 2i√3` at `θ = π/3, 5π/3`
   and `∓4i√3` at `θ = 2π/3, 4π/3` (exact `x → +∞` jumps `±2i√3 ≈ ±3.4641i` and
   `∓4i√3 ≈ ∓6.9282i`, approximated by the finite-`x` fuzz values `±3.4582i` and `∓6.9164i`
   noted in `ANOM-001-16`).

3. **Part 3 — Convention and index checks (`L542`, `L2240`, `L2458`):**
   Under `η = diag(1, -1, -1, -1)`, `γ^5 = i γ^0 γ^1 γ^2 γ^3`, `γ_4^E = γ^0`, and
   `γ_j^E = -i γ^j` (`L478–487`, `L540`), we verify `γ_1^E γ_2^E γ_3^E γ_4^E = -γ^5` and
   `γ_4^E γ_1^E γ_2^E γ_3^E = +γ^5` for any Minkowski Clifford family in a unital
   `ℂ`-algebra (`gammaE_prod_eq_neg_g5`). For the paper's Euclidean blocks
   (`sourceWeylE`), `sourceWeylE_rephase_iff` shows that among `U = diag(I₂, z I₂)`,
   exactly `z = i` gives the Euclidean matrices of `weylGamma` by conjugation with
   `U` and its adjoint. This unitary fixes `γ⁵ = diag(−I₂, I₂)`. Thus the order of
   the factors accounts for the sign at L542 in both bases (`sourceWeylE_products`).
   We also verify the non-Abelian
   magnetic field index contraction with three color and three spatial components
   `(1/2) ε_{ijk} (∂_j A^a_k - ∂_k A^a_j - f^{abc} A^b_j A^c_k) = (∇ × A^a)_i - (1/2) f^{abc} (A^b × A^c)_i`
   with explicit `SU(2)` counterexamples comparing against readings of
   `-(1/2) f^{abc} (A^a × A^b)_i` (noting the `a = 0` vs `c = 2` index mismatch in `Tsum_ab`),
   and verify the chiral-rotated Dirac factor product
   `(p̸ - m e^{iα γ^5})(p̸ + m e^{-iα γ^5}) = (p^2 - m^2) 1` over any unital `ℂ`-algebra `R`
   (hence `I_4` for `4×4` matrices) together with the exact discrepancy when `α` is replaced by
   `1` in the second factor `e^{-iα γ^5}` (witnessed in `weylGamma` at `(p, m, α) = (0, 1, 0)`).

Note: `besselIC` uses the standard `AnalyticInsertion.besselI` cosine-integral normalization;
no global `axiom`s or `sorry`s are used.

Working-copy LaTeX for `CPlimits.tex` with the original spinor basis and index order.

* At L542 the ordered product is
  `\gamma^5=i\gamma^0\gamma^1\gamma^2\gamma^3=-\gamma^\E_1\gamma^\E_2\gamma^\E_3\gamma^\E_4`.
* At L1827 use `n-|\Delta n|\in 2\mathbb{N}_0` for the allowed binomial indices.
  Nonvanishing at positive order also requires `f_1(0)\ne0`.
* At L2240 the last product in the magnetic field should read
  `-\tfrac12 f^{abc}\vec A^b\times\vec A^c`.
* At L2458 replace the numerator by `\slashed p+m e^{-i\alpha\gamma^5}`.
  The product identity alone leaves the pole prescription open.

Signed-By: @Jorge-Alda | model: gemini-4-helium | effort: xhigh
R-F001-97 source comparison by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
F-F001-97 Euclidean basis comparison by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_97

open Filter Topology MeasureTheory Real
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open scoped BigOperators Matrix

noncomputable section

/-! ## Part 1: Exact derivative recurrence and index condition (`Ai:2020ptm#EQ-10`) -/

/-- Binomial recurrence for the `n`-th derivative on the integer lattice: if
`(g d)' w = c * (g (d + 1) w + g (d - 1) w)` for all `d : ℤ` and `w : ℝ`, then
`iteratedDeriv n (g d) w = c^n ∑_{m=0}^n C(n, m) g (d - n + 2m) w`. -/
theorem lattice_iteratedDeriv (g : ℤ → ℝ → ℂ) (c : ℂ)
    (hrec : ∀ (d : ℤ) (w : ℝ), HasDerivAt (g d) (c * (g (d + 1) w + g (d - 1) w)) w) :
    ∀ (n : ℕ) (d : ℤ) (w : ℝ),
      iteratedDeriv n (g d) w =
        c ^ n * ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * g (d - n + 2 * m) w := by
  intro n
  induction n with
  | zero =>
    intro d w
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro d w
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (g d) = fun u =>
        c ^ n * ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * g (d - n + 2 * m) u := by
      funext u
      exact ih d u
    rw [hfun]
    have hderiv_sum : HasDerivAt
        (fun u => ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * g (d - n + 2 * m) u)
        (∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
          (c * (g (d - n + 2 * m + 1) w + g (d - n + 2 * m - 1) w))) w := by
      exact HasDerivAt.fun_sum fun m _ => (hrec (d - n + 2 * m) w).const_mul (n.choose m : ℂ)
    rw [(hderiv_sum.const_mul (c ^ n)).deriv]
    -- Split into shifted +1 and -1 sums and apply Pascal's identity.
    have hfactor :
        c ^ n * ∑ m ∈ Finset.range (n + 1),
            (n.choose m : ℂ) * (c * (g (d - n + 2 * m + 1) w + g (d - n + 2 * m - 1) w)) =
        c ^ (n + 1) *
          ((∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * g (d - (n + 1 : ℕ) + 2 * (m + 1 : ℕ)) w) +
           (∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * g (d - (n + 1 : ℕ) + 2 * m) w)) := by
      rw [pow_succ, mul_assoc]
      congr 1
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hi1 : d - (n : ℤ) + 2 * (m : ℤ) + 1 = d - ((n + 1 : ℕ) : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) := by
        push_cast; ring
      have hi2 : d - (n : ℤ) + 2 * (m : ℤ) - 1 = d - ((n + 1 : ℕ) : ℤ) + 2 * (m : ℤ) := by
        push_cast; ring
      rw [hi1, hi2]
      ring
    rw [hfactor]
    congr 1
    let a : ℕ → ℂ := fun j => g (d - ((n + 1 : ℕ) : ℤ) + 2 * (j : ℤ)) w
    change (∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * a (m + 1)) +
        (∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) * a m) =
      ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j : ℂ) * a j
    rw [Finset.sum_range_succ (fun m => (n.choose m : ℂ) * a (m + 1)) n]
    rw [Finset.sum_range_succ' (fun m => (n.choose m : ℂ) * a m) n]
    rw [Finset.sum_range_succ (fun j => ((n + 1).choose j : ℂ) * a j) (n + 1)]
    rw [Finset.sum_range_succ' (fun j => ((n + 1).choose j : ℂ) * a j) n]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
    have hmid :
        (∑ k ∈ Finset.range n, (n.choose k : ℂ) * a (k + 1)) +
          (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℂ) * a (k + 1)) =
        ∑ k ∈ Finset.range n, ((n + 1).choose (k + 1) : ℂ) * a (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [show (∑ m ∈ Finset.range n, (n.choose m : ℂ) * a (m + 1)) + a (n + 1) +
        ((∑ k ∈ Finset.range n, (n.choose (k + 1) : ℂ) * a (k + 1)) + a 0) =
      ((∑ m ∈ Finset.range n, (n.choose m : ℂ) * a (m + 1)) +
        (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℂ) * a (k + 1))) + a 0 + a (n + 1) by ring]
    rw [hmid]

/-- Exact equivalence between the bounded parity condition `d.natAbs ≤ n ∧ 2 ∣ (n - d)` and the
`|d|` condition `∃ k : ℕ, n - |d| = 2 * k`. -/
theorem index_cond_iff (n : ℕ) (d : ℤ) :
    (d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)) ↔
      (∃ k : ℕ, (n : ℤ) - |d| = 2 * (k : ℤ)) := by
  constructor
  · rintro ⟨hle, k, hk⟩
    have habs : |d| ≤ (n : ℤ) := by
      have : (d.natAbs : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hle
      simpa [Int.natCast_natAbs] using this
    have hd_nonneg : 0 ≤ (n : ℤ) - |d| := sub_nonneg.mpr habs
    have hdiv : (2 : ℤ) ∣ ((n : ℤ) - |d|) := by
      rcases le_or_gt 0 d with hd | hd
      · rw [abs_of_nonneg hd]; exact ⟨k, hk⟩
      · rw [abs_of_neg hd]; exact ⟨k + d, by linarith⟩
    rcases hdiv with ⟨q, hq⟩
    have hq0 : 0 ≤ q := by linarith
    exact ⟨q.toNat, by rw [Int.toNat_of_nonneg hq0]; exact hq⟩
  · rintro ⟨k, hk⟩
    have habs : |d| ≤ (n : ℤ) := by linarith
    have hle : d.natAbs ≤ n := by
      have : (d.natAbs : ℤ) ≤ (n : ℤ) := by simpa [Int.natCast_natAbs] using habs
      exact Int.ofNat_le.mp this
    refine ⟨hle, ?_⟩
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd] at hk; exact ⟨k, hk⟩
    · rw [abs_of_neg hd] at hk; exact ⟨k - d, by linarith⟩

/-- Equivalence with the binomial-index range `∃ m : ℕ, m ≤ n ∧ n - d = 2 * m`. -/
theorem index_cond_iff_binom (n : ℕ) (d : ℤ) :
    (d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)) ↔
      (∃ m : ℕ, m ≤ n ∧ (n : ℤ) - d = 2 * (m : ℤ)) := by
  constructor
  · rintro ⟨hle, q, hq⟩
    have hlo : -(n : ℤ) ≤ d ∧ d ≤ (n : ℤ) := by
      have : |d| ≤ (n : ℤ) := by
        simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr hle)
      exact abs_le.mp this
    have hq0 : 0 ≤ q := by linarith
    have hqn : q ≤ (n : ℤ) := by linarith
    exact ⟨q.toNat, by omega, by omega⟩
  · rintro ⟨m, hmn, hm⟩
    have hlo : -(n : ℤ) ≤ d := by linarith
    have hhi : d ≤ (n : ℤ) := by linarith
    have habs : |d| ≤ (n : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
    have hle : d.natAbs ≤ n := by
      have : (d.natAbs : ℤ) ≤ (n : ℤ) := by simpa [Int.natCast_natAbs] using habs
      exact Int.ofNat_le.mp this
    exact ⟨hle, ⟨m, hm⟩⟩

/-- Equivalence with `∃ k : ℕ, n = d.natAbs + 2 * k`. -/
theorem index_cond_iff_nat (n : ℕ) (d : ℤ) :
    (d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)) ↔
      (∃ k : ℕ, n = d.natAbs + 2 * k) := by
  rw [index_cond_iff]
  constructor
  · rintro ⟨k, hk⟩
    have : (d.natAbs : ℤ) = |d| := Int.natCast_natAbs d
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    have : (d.natAbs : ℤ) = |d| := Int.natCast_natAbs d
    exact ⟨k, by omega⟩

/-- Exact evaluation of `iteratedDeriv n (g d) 0` given `g d 0 = δ_{d, 0}` and the recurrence. -/
theorem lattice_iteratedDeriv_zero (g : ℤ → ℝ → ℂ) (c : ℂ)
    (h0 : ∀ d : ℤ, g d 0 = if d = 0 then 1 else 0)
    (hrec : ∀ (d : ℤ) (w : ℝ), HasDerivAt (g d) (c * (g (d + 1) w + g (d - 1) w)) w)
    (n : ℕ) (d : ℤ) :
    iteratedDeriv n (g d) 0 =
      if d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)
      then c ^ n * (n.choose (((n : ℤ) - d).toNat / 2) : ℂ)
      else 0 := by
  rw [lattice_iteratedDeriv g c hrec n d 0]
  simp_rw [h0]
  by_cases hcond : d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)
  · rw [ite_eq_left hcond]
    obtain ⟨m, hmn, hm⟩ := (index_cond_iff_binom n d).mp hcond
    have hm_eq : ((n : ℤ) - d).toNat / 2 = m := by omega
    rw [hm_eq]
    congr 1
    rw [Finset.sum_eq_single m]
    · have hz : d - (n : ℤ) + 2 * (m : ℤ) = 0 := by linarith
      simp [hz]
    · intro j _ hjm
      have hne : d - (n : ℤ) + 2 * (j : ℤ) ≠ 0 := by omega
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hmem
  · rw [ite_eq_right hcond]
    have hzero : ∀ m ∈ Finset.range (n + 1),
        (n.choose m : ℂ) * (if d - (n : ℤ) + 2 * (m : ℤ) = 0 then (1 : ℂ) else 0) = 0 := by
      intro m hm
      have hne : d - (n : ℤ) + 2 * (m : ℤ) ≠ 0 := by
        intro heq
        apply hcond
        exact (index_cond_iff_binom n d).mpr ⟨m, Nat.le_of_lt_succ (Finset.mem_range.mp hm),
          by linarith⟩
      simp [hne]
    rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Exact necessary and sufficient condition on `(n, d, c)` for `iteratedDeriv n (g d) 0 ≠ 0`.
Includes the `(n, d, c) = (0, 0, 0)` edge case where `g 0 0 = 1 ≠ 0`. -/
theorem lattice_iteratedDeriv_zero_ne_zero_iff (g : ℤ → ℝ → ℂ) (c : ℂ)
    (h0 : ∀ d : ℤ, g d 0 = if d = 0 then 1 else 0)
    (hrec : ∀ (d : ℤ) (w : ℝ), HasDerivAt (g d) (c * (g (d + 1) w + g (d - 1) w)) w)
    (n : ℕ) (d : ℤ) :
    iteratedDeriv n (g d) 0 ≠ 0 ↔
      (n = 0 ∨ c ≠ 0) ∧ (∃ k : ℕ, (n : ℤ) - |d| = 2 * (k : ℤ)) := by
  rw [lattice_iteratedDeriv_zero g c h0 hrec n d, ← index_cond_iff n d]
  split_ifs with hcond
  · rw [mul_ne_zero_iff]
    obtain ⟨m, hmn, _⟩ := (index_cond_iff_binom n d).mp hcond
    have hch : (n.choose (((n : ℤ) - d).toNat / 2) : ℂ) ≠ 0 := by
      have hm_eq : ((n : ℤ) - d).toNat / 2 = m := by omega
      rw [hm_eq]
      exact Nat.cast_ne_zero.mpr (Nat.choose_pos hmn).ne'
    have hpow : c ^ n ≠ 0 ↔ n = 0 ∨ c ≠ 0 := by
      cases n with
      | zero => simp
      | succ n => simp [pow_ne_zero_iff (Nat.succ_ne_zero n)]
    exact ⟨fun ⟨hp, _⟩ => ⟨hpow.mp hp, hcond⟩, fun ⟨hn, _⟩ => ⟨hpow.mpr hn, hch⟩⟩
  · simp [hcond]

/-- Complete classification of failures of the weak `eq:derszero` condition
`∃ k : ℕ, n - d = 2 * k` when `c ≠ 0`: it holds with `iteratedDeriv n (g d) 0 = 0` iff
`d < -n` and `2 ∣ (n - d)`. -/
theorem lattice_weak_cond_fail_iff_of_ne_zero (g : ℤ → ℝ → ℂ) {c : ℂ} (hc : c ≠ 0)
    (h0 : ∀ d : ℤ, g d 0 = if d = 0 then 1 else 0)
    (hrec : ∀ (d : ℤ) (w : ℝ), HasDerivAt (g d) (c * (g (d + 1) w + g (d - 1) w)) w)
    (n : ℕ) (d : ℤ) :
    ((∃ k : ℕ, (n : ℤ) - d = 2 * (k : ℤ)) ∧ iteratedDeriv n (g d) 0 = 0) ↔
      d < -(n : ℤ) ∧ (2 : ℤ) ∣ ((n : ℤ) - d) := by
  have hiff := lattice_iteratedDeriv_zero_ne_zero_iff g c h0 hrec n d
  rw [← not_iff_not] at hiff
  push Not at hiff
  rw [hiff]
  constructor
  · rintro ⟨⟨k, hk⟩, hfail⟩
    have hdiv : (2 : ℤ) ∣ ((n : ℤ) - d) := ⟨k, hk⟩
    have hnotle : ¬ d.natAbs ≤ n := by
      intro hle
      obtain ⟨q, hq⟩ := (index_cond_iff n d).mp ⟨hle, hdiv⟩
      exact hfail (Or.inr hc) q hq
    refine ⟨?_, hdiv⟩
    have : (n : ℤ) < (d.natAbs : ℤ) := Int.ofNat_lt.mpr (lt_of_not_ge hnotle)
    rw [Int.natCast_natAbs] at this
    by_contra hge
    push Not at hge
    have hd_le : d ≤ (n : ℤ) := by linarith
    have habs : |d| ≤ (n : ℤ) := abs_le.mpr ⟨hge, hd_le⟩
    linarith
  · rintro ⟨hlt, q, hq⟩
    have hq0 : 0 ≤ q := by linarith
    refine ⟨⟨q.toNat, by omega⟩, fun _ k hk => ?_⟩
    have hle : d.natAbs ≤ n := ((index_cond_iff n d).mpr ⟨k, hk⟩).1
    have : (d.natAbs : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hle
    rw [Int.natCast_natAbs] at this
    have habs : -(n : ℤ) ≤ d := (abs_le.mp this).1
    linarith

/-- Counterexample to the weak `eq:derszero` condition (valid for all `c : ℂ`):
at `(n, d) = (0, -2)`, `n - d = 2 = 2 * 1` yet `iteratedDeriv 0 (g (-2)) 0 = 0`. -/
theorem weak_cond_counterexample_0_neg2 (g : ℤ → ℝ → ℂ) (c : ℂ)
    (h0 : ∀ d : ℤ, g d 0 = if d = 0 then 1 else 0)
    (hrec : ∀ (d : ℤ) (w : ℝ), HasDerivAt (g d) (c * (g (d + 1) w + g (d - 1) w)) w) :
    (∃ k : ℕ, ((0 : ℕ) : ℤ) - (-2 : ℤ) = 2 * (k : ℤ)) ∧ iteratedDeriv 0 (g (-2)) 0 = 0 := by
  refine ⟨⟨1, by norm_num⟩, ?_⟩
  rw [lattice_iteratedDeriv_zero g c h0 hrec 0 (-2)]
  simp

/-- Explicit `n ≥ 1` counterexample to the weak `eq:derszero` condition (valid for all `c : ℂ`):
at `(n, d) = (1, -3)`, `n - d = 4 = 2 * 2` yet `iteratedDeriv 1 (g (-3)) 0 = 0`. -/
theorem weak_cond_counterexample_1_neg3 (g : ℤ → ℝ → ℂ) (c : ℂ)
    (h0 : ∀ d : ℤ, g d 0 = if d = 0 then 1 else 0)
    (hrec : ∀ (d : ℤ) (w : ℝ), HasDerivAt (g d) (c * (g (d + 1) w + g (d - 1) w)) w) :
    (∃ k : ℕ, ((1 : ℕ) : ℤ) - (-3 : ℤ) = 2 * (k : ℤ)) ∧ iteratedDeriv 1 (g (-3)) 0 = 0 := by
  refine ⟨⟨2, by norm_num⟩, ?_⟩
  rw [lattice_iteratedDeriv_zero g c h0 hrec 1 (-3)]
  simp

/-- Explicit `c = 0` counterexample: at `(n, d) = (1, 1)`, `|d| ≤ n` and `2 ∣ (n - d)`
hold (`k = 0`), yet `iteratedDeriv 1 (g 1) 0 = 0` when `c = 0`. -/
theorem zero_c_counterexample_1_1 (g : ℤ → ℝ → ℂ)
    (h0 : ∀ d : ℤ, g d 0 = if d = 0 then 1 else 0)
    (hrec : ∀ (d : ℤ) (w : ℝ), HasDerivAt (g d) ((0 : ℂ) * (g (d + 1) w + g (d - 1) w)) w) :
    (∃ k : ℕ, ((1 : ℕ) : ℤ) - |(1 : ℤ)| = 2 * (k : ℤ)) ∧ iteratedDeriv 1 (g 1) 0 = 0 := by
  refine ⟨⟨0, by norm_num⟩, ?_⟩
  rw [lattice_iteratedDeriv_zero g 0 h0 hrec 1 1]
  simp

/-- Power-series definition of the integer-order modified Bessel function `I_{|d|}(z)`. -/
def besselISer (d : ℤ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (z / 2) ^ (d.natAbs + 2 * k) / ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ))

/-- Absolute summability of the modified Bessel power series for all `d : ℤ`, `z : ℂ`. -/
lemma summable_besselISer_term (d : ℤ) (z : ℂ) :
    Summable fun k : ℕ =>
      (z / 2) ^ (d.natAbs + 2 * k) / ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ =>
      (‖z / 2‖ ^ d.natAbs) * ((‖z / 2‖ ^ 2) ^ k / (k.factorial : ℝ))) ?_ ?_
  · exact (Real.summable_pow_div_factorial (‖z / 2‖ ^ 2)).mul_left _
  · intro k
    simp only [norm_div, norm_pow, norm_mul, Complex.norm_natCast]
    have hpos1 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpos2 : (1 : ℝ) ≤ ((d.natAbs + k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (d.natAbs + k)
    have hnd : ‖z / 2‖ = ‖z‖ / ‖(2 : ℂ)‖ := norm_div z 2
    rw [← hnd]
    calc
      ‖z / 2‖ ^ (d.natAbs + 2 * k) / ((k.factorial : ℝ) * ((d.natAbs + k).factorial : ℝ))
          ≤ ‖z / 2‖ ^ (d.natAbs + 2 * k) / (k.factorial : ℝ) := by
            apply div_le_div_of_nonneg_left (by positivity) hpos1
            exact le_mul_of_one_le_right hpos1.le hpos2
      _ = ‖z / 2‖ ^ d.natAbs * ((‖z / 2‖ ^ 2) ^ k / (k.factorial : ℝ)) := by
            rw [pow_add, pow_mul]; ring

/-- The formal Taylor series of any lattice solution sums to `besselISer d (2 * c * w)` for
all `d : ℤ`, `c : ℂ`, `w : ℝ` (including `c = 0` and `w = 0`). -/
theorem lattice_taylor_hasSum_besselISer (g : ℤ → ℝ → ℂ) (c : ℂ)
    (h0 : ∀ d : ℤ, g d 0 = if d = 0 then 1 else 0)
    (hrec : ∀ (d : ℤ) (w : ℝ), HasDerivAt (g d) (c * (g (d + 1) w + g (d - 1) w)) w)
    (d : ℤ) (w : ℝ) :
    HasSum (fun n : ℕ => iteratedDeriv n (g d) 0 * (w : ℂ) ^ n / (n.factorial : ℂ))
      (besselISer d (2 * c * (w : ℂ))) := by
  let f : ℕ → ℂ := fun n => iteratedDeriv n (g d) 0 * (w : ℂ) ^ n / (n.factorial : ℂ)
  let emb : ℕ → ℕ := fun k => d.natAbs + 2 * k
  have hinj : Function.Injective emb := by
    intro k₁ k₂ hk
    dsimp [emb] at hk
    omega
  have hcomp : (f ∘ emb) = fun k : ℕ =>
      ((2 * c * (w : ℂ)) / 2) ^ (d.natAbs + 2 * k) /
        ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)) := by
    funext k
    dsimp [f, emb]
    rw [lattice_iteratedDeriv_zero g c h0 hrec (d.natAbs + 2 * k) d]
    have hcond : d.natAbs ≤ d.natAbs + 2 * k ∧ (2 : ℤ) ∣ (((d.natAbs + 2 * k : ℕ) : ℤ) - d) :=
      (index_cond_iff_nat (d.natAbs + 2 * k) d).mpr ⟨k, rfl⟩
    rw [ite_eq_left hcond]
    have hpair :
        let m := (((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2
        m.factorial * (d.natAbs + 2 * k - m).factorial =
          k.factorial * (d.natAbs + k).factorial := by
      dsimp only
      rcases le_or_gt 0 d with hd | hd
      · have hda : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
        have hm : (((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2 = k := by omega
        rw [hm, show d.natAbs + 2 * k - k = d.natAbs + k by omega]
      · have hda : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd.le
        have hm : (((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2 = d.natAbs + k := by omega
        rw [hm, show d.natAbs + 2 * k - (d.natAbs + k) = k by omega, mul_comm]
    have hmn : (((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2 ≤ d.natAbs + 2 * k := by
      obtain ⟨m, hml, hm⟩ := (index_cond_iff_binom (d.natAbs + 2 * k) d).mp hcond
      omega
    have hchoose : (((d.natAbs + 2 * k).choose ((((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2) : ℕ) : ℂ) =
        ((d.natAbs + 2 * k).factorial : ℂ) /
          ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)) := by
      have hm_eq := Nat.choose_mul_factorial_mul_factorial hmn
      rw [mul_assoc, hpair] at hm_eq
      have hden : ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)) ≠ 0 := by
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [eq_div_iff hden]
      exact_mod_cast hm_eq
    rw [hchoose]
    have hfac : ((d.natAbs + 2 * k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (2 * c * (w : ℂ)) / 2 = c * (w : ℂ) := by ring
    rw [h2, mul_pow]
    field_simp [hfac]
  have hsum_comp : HasSum (f ∘ emb) (besselISer d (2 * c * (w : ℂ))) := by
    rw [hcomp]
    exact (summable_besselISer_term d (2 * c * (w : ℂ))).hasSum
  have hzero_out : ∀ n ∉ Set.range emb, f n = 0 := by
    intro n hn
    by_contra hne
    have hder : iteratedDeriv n (g d) 0 ≠ 0 := by
      intro hz; apply hne; simp [f, hz]
    have hcond := (lattice_iteratedDeriv_zero_ne_zero_iff g c h0 hrec n d).mp hder |>.2
    obtain ⟨k, hk⟩ := (index_cond_iff_nat n d).mp ((index_cond_iff n d).mpr hcond)
    exact hn ⟨k, hk.symm⟩
  exact (hinj.hasSum_iff hzero_out).mp hsum_comp

/-! ## Part 2: Complex modified Bessel function, Stokes line, and truncated phase sums -/

/-- Complex-argument integer-order modified Bessel function via the cosine integral. -/
def besselIC (d : ℤ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
    Complex.exp (z * (Real.cos t : ℂ)) * (Real.cos ((d : ℝ) * t) : ℂ)

/-- On the real axis, `besselIC` coincides with `AnalyticInsertion.besselI`. -/
theorem besselIC_ofReal (d : ℤ) (x : ℝ) : besselIC d (x : ℂ) = (besselI d x : ℂ) := by
  unfold besselIC besselI coeff kernel
  rw [Complex.ofReal_div, div_eq_inv_mul]
  refine congrArg ((Real.pi : ℂ)⁻¹ * ·) ?_
  rw [← intervalIntegral.integral_ofReal (μ := volume)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]

/-- Order-inversion symmetry `I_{-d}(z) = I_d(z)`. -/
theorem besselIC_neg_order (d : ℤ) (z : ℂ) : besselIC (-d) z = besselIC d z := by
  unfold besselIC
  refine congrArg ((Real.pi : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun t _ => ?_)
  rw [Int.cast_neg, neg_mul, Real.cos_neg]

/-- Sign-reversal parity `I_d(-z) = (-1)^{|d|} I_d(z)` for all `d : ℤ`, `z : ℂ`. -/
theorem besselIC_neg_arg (d : ℤ) (z : ℂ) :
    besselIC d (-z) = (-1 : ℂ) ^ d.natAbs * besselIC d z := by
  unfold besselIC
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => Complex.exp ((-z) * (Real.cos u : ℂ)) * (Real.cos ((d : ℝ) * u) : ℂ))
    Real.pi (a := (0 : ℝ)) (b := Real.pi)
  rw [sub_self, sub_zero] at hsub
  rw [← hsub]
  have hcongr : ∫ t in (0 : ℝ)..Real.pi,
      Complex.exp ((-z) * (Real.cos (Real.pi - t) : ℂ)) *
        (Real.cos ((d : ℝ) * (Real.pi - t)) : ℂ) =
      (-1 : ℂ) ^ d.natAbs * ∫ t in (0 : ℝ)..Real.pi,
        Complex.exp (z * (Real.cos t : ℂ)) * (Real.cos ((d : ℝ) * t) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Real.cos_pi_sub, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
    have hcd : Real.cos ((d : ℝ) * (Real.pi - t)) = (-1 : ℝ) ^ d.natAbs * Real.cos ((d : ℝ) * t) := by
      have : (d : ℝ) * (Real.pi - t) = -((d : ℝ) * t) + (d : ℝ) * Real.pi := by ring
      rw [this, Real.cos_add_int_mul_pi, Real.cos_neg]
      have hpow : ((-1 : ℝ) ^ d : ℝ) = (-1 : ℝ) ^ d.natAbs := by
        rcases le_or_gt 0 d with hd | hd
        · have : d = (d.natAbs : ℤ) := (Int.natAbs_of_nonneg hd).symm
          conv_lhs => rw [this]
          rw [zpow_natCast]
        · have : d = -(d.natAbs : ℤ) := by omega
          conv_lhs => rw [this]
          rw [zpow_neg, zpow_natCast]
          have : (-1 : ℝ) ^ d.natAbs = 1 ∨ (-1 : ℝ) ^ d.natAbs = -1 := neg_one_pow_eq_or ℝ _
          rcases this with h | h <;> rw [h] <;> norm_num
      rw [hpow, mul_comm]
    rw [hcd, Complex.ofReal_mul]
    push_cast
    ring
  rw [hcongr]
  ring

/-- Oddness of the nearest-neighbor Bessel ratio `I_{d+s}(-z) / I_d(-z) = -I_{d+s}(z) / I_d(z)`
for `s ∈ {1, -1}`. If `I_d(z) = 0`, parity gives `I_d(-z) = 0` and both quotients equal zero
by Lean's convention `w / 0 = 0` for every complex `w`. -/
theorem besselIC_ratio_neg (d : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) (z : ℂ) :
    besselIC (d + s) (-z) / besselIC d (-z) = -(besselIC (d + s) z / besselIC d z) := by
  rw [besselIC_neg_arg (d + s) z, besselIC_neg_arg d z]
  have hsign : (-1 : ℂ) ^ (d + s).natAbs = -((-1 : ℂ) ^ d.natAbs) := by
    have hcast (a : ℤ) : (-1 : ℂ) ^ a.natAbs = (-1 : ℂ) ^ a := by
      rcases le_or_gt 0 a with ha | ha
      · have : a = (a.natAbs : ℤ) := (Int.natAbs_of_nonneg ha).symm
        conv_rhs => rw [this]
        rw [zpow_natCast]
      · have : a = -(a.natAbs : ℤ) := by omega
        conv_rhs => rw [this]
        rw [zpow_neg, zpow_natCast]
        have : (-1 : ℂ) ^ a.natAbs = 1 ∨ (-1 : ℂ) ^ a.natAbs = -1 := neg_one_pow_eq_or ℂ _
        rcases this with h | h <;> rw [h] <;> norm_num
    rw [hcast, hcast, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    rcases hs with rfl | rfl <;> norm_num
  rw [hsign, neg_mul, neg_div, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0))]

/-- Auxiliary integral identity `∫_{-π}^π exp(i k t) dt = 2π δ_{k, 0}` for `k : ℤ`. -/
lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp; ring
  · rw [ite_eq_right hk]
    have hcoeff : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hd : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) /
          (Complex.I * (k : ℂ))) (Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ => Complex.I * (k : ℂ) * (u : ℂ)) (Complex.I * (k : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))
      have h2 := h1.cexp.div_const (Complex.I * (k : ℂ))
      simpa [mul_div_cancel_right₀ _ hcoeff] using h2
    have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have hper : Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have heq : Complex.I * (k : ℂ) * (Real.pi : ℂ) =
          Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- Evaluation of the Fourier cosine moment `(1/π) ∫_0^π (cos t)^n cos(d t) dt`. -/
lemma cos_pow_mul_cos_integral (n : ℕ) (d : ℤ) :
    (Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
      (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ) =
      if d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)
      then ((2 : ℂ)⁻¹) ^ n * (n.choose (((n : ℤ) - d).toNat / 2) : ℂ)
      else 0 := by
  -- Use evenness to rewrite `∫_0^π` as `(1/2) ∫_{-π}^π`.
  have heven : ∫ t in (0 : ℝ)..Real.pi, (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ) =
      (2 : ℂ)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
        (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ) := by
    have hsplit : ∫ t in (-Real.pi)..Real.pi, (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ) =
        (∫ t in (-Real.pi)..(0 : ℝ), (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ)) +
        (∫ t in (0 : ℝ)..Real.pi, (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ)) := by
      have h1 : IntervalIntegrable
          (fun t : ℝ => (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ))
          volume (-Real.pi) 0 := (by fun_prop : Continuous _).intervalIntegrable _ _
      have h2 : IntervalIntegrable
          (fun t : ℝ => (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ))
          volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hneg : ∫ t in (-Real.pi)..(0 : ℝ),
        (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ) =
        ∫ t in (0 : ℝ)..Real.pi, (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun t : ℝ => (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ))
        (a := (0 : ℝ)) (b := Real.pi)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [Real.cos_neg]
    rw [hsplit, hneg]
    ring
  rw [heven]
  -- Expand `(cos t)^n` via the binomial theorem and `cos(d t)` into exponentials.
  have hterm : ∀ t : ℝ, (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ) =
      ((2 : ℂ)⁻¹) ^ n * (2 : ℂ)⁻¹ * ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
        (Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) + d : ℤ) : ℂ) * (t : ℂ)) +
         Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) - d : ℤ) : ℂ) * (t : ℂ))) := by
    intro t
    have hct : (Real.cos t : ℂ) = (2 : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ)))) := by
      rw [Complex.ofReal_cos, Complex.cos]
      ring_nf
    have hcdt : (Real.cos ((d : ℝ) * t) : ℂ) = (2 : ℂ)⁻¹ *
        (Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) +
         Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ)))) := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    rw [hct, mul_pow, add_pow, hcdt]
    have hsum :
        (∑ m ∈ Finset.range (n + 1),
          Complex.exp (Complex.I * (t : ℂ)) ^ m *
            Complex.exp (-(Complex.I * (t : ℂ))) ^ (n - m) * (n.choose m : ℂ)) *
          (Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) +
            Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ)))) =
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
          (Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) + d : ℤ) : ℂ) * (t : ℂ)) +
           Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) - d : ℤ) : ℂ) * (t : ℂ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
      have hmul : Complex.exp ((m : ℂ) * (Complex.I * (t : ℂ)) +
            ((n - m : ℕ) : ℂ) * -(Complex.I * (t : ℂ))) *
          (Complex.exp (Complex.I * (d : ℂ) * (t : ℂ)) +
            Complex.exp (-(Complex.I * (d : ℂ) * (t : ℂ)))) =
          Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) + d : ℤ) : ℂ) * (t : ℂ)) +
          Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) - d : ℤ) : ℂ) * (t : ℂ)) := by
        rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1 <;> congr 1 <;> (rw [Nat.cast_sub hmn]; push_cast; ring)
      rw [mul_comm _ (n.choose m : ℂ), mul_assoc, hmul]
    rw [← hsum]
    ring
  simp_rw [hterm]
  rw [intervalIntegral.integral_const_mul]
  have hint_sum : ∀ m ∈ Finset.range (n + 1), IntervalIntegrable
      (fun t : ℝ => (n.choose m : ℂ) *
        (Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) + d : ℤ) : ℂ) * (t : ℂ)) +
         Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) - d : ℤ) : ℂ) * (t : ℂ))))
      volume (-Real.pi) Real.pi := fun m _ => (by fun_prop : Continuous _).intervalIntegrable _ _
  have hswap : ∫ t in (-Real.pi)..Real.pi,
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
        (Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) + d : ℤ) : ℂ) * (t : ℂ)) +
         Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) - d : ℤ) : ℂ) * (t : ℂ))) =
      ∑ m ∈ Finset.range (n + 1), ∫ t in (-Real.pi)..Real.pi,
        (n.choose m : ℂ) *
          (Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) + d : ℤ) : ℂ) * (t : ℂ)) +
           Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) - d : ℤ) : ℂ) * (t : ℂ))) := by
    let g : ℕ → ℝ → ℂ := fun m t => (n.choose m : ℂ) *
      (Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) + d : ℤ) : ℂ) * (t : ℂ)) +
       Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) - d : ℤ) : ℂ) * (t : ℂ)))
    have hg : ∀ m : ℕ, IntervalIntegrable (g m) volume (-Real.pi) Real.pi :=
      fun m => (by dsimp [g]; fun_prop : Continuous _).intervalIntegrable _ _
    change ∫ t in (-Real.pi)..Real.pi, ∑ m ∈ Finset.range (n + 1), g m t =
      ∑ m ∈ Finset.range (n + 1), ∫ t in (-Real.pi)..Real.pi, g m t
    have hgen : ∀ s : Finset ℕ, ∫ t in (-Real.pi)..Real.pi, ∑ m ∈ s, g m t =
        ∑ m ∈ s, ∫ t in (-Real.pi)..Real.pi, g m t := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        have hsum_int : IntervalIntegrable (fun u => ∑ m ∈ t, g m u) volume (-Real.pi) Real.pi := by
          clear ih hat a
          induction t using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const (μ := volume) (c := (0 : ℂ))
          | @insert b u hbu ihu =>
            simp_rw [Finset.sum_insert hbu]
            exact (hg b).add ihu
        rw [intervalIntegral.integral_add (hg a) hsum_int, ih]
    exact hgen (Finset.range (n + 1))
  rw [hswap]
  have hterm_int : ∀ m ∈ Finset.range (n + 1),
      ∫ t in (-Real.pi)..Real.pi, (n.choose m : ℂ) *
        (Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) + d : ℤ) : ℂ) * (t : ℂ)) +
         Complex.exp (Complex.I * ((2 * (m : ℤ) - (n : ℤ) - d : ℤ) : ℂ) * (t : ℂ))) =
      (n.choose m : ℂ) *
        ((if 2 * (m : ℤ) - (n : ℤ) + d = 0 then (2 * Real.pi : ℂ) else 0) +
         (if 2 * (m : ℤ) - (n : ℤ) - d = 0 then (2 * Real.pi : ℂ) else 0)) := by
    intro m _
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      integral_exp_int_mul_I, integral_exp_int_mul_I]
  rw [Finset.sum_congr rfl hterm_int]
  · -- Evaluate each delta sum (both signs yield the same binomial coefficient).
    have hdelta (s : ℤ) (hs : s = d ∨ s = -d) :
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
          (if (2 * (m : ℤ) - (n : ℤ) + s) = 0 then (2 * Real.pi : ℂ) else 0) =
        if d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)
        then (2 * Real.pi : ℂ) * (n.choose (((n : ℤ) - d).toNat / 2) : ℂ)
        else 0 := by
      have hcond_eq : (d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)) ↔
          (s.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - s)) := by
        rcases hs with rfl | rfl
        · rfl
        · rw [index_cond_iff, index_cond_iff, abs_neg]
      by_cases hc : d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)
      · rw [ite_eq_left hc]
        obtain ⟨m, hmn, hm⟩ := (index_cond_iff_binom n s).mp (hcond_eq.mp hc)
        rw [Finset.sum_eq_single m]
        · have hz : 2 * (m : ℤ) - (n : ℤ) + s = 0 := by linarith
          simp only [hz, ↓reduceIte]
          have hch : n.choose m = n.choose (((n : ℤ) - d).toNat / 2) := by
            rcases hs with rfl | rfl
            · congr 1; omega
            · have : n - m = ((n : ℤ) - d).toNat / 2 := by omega
              rw [← this, Nat.choose_symm hmn]
          rw [hch]; ring
        · intro j _ hjm
          have hne : 2 * (j : ℤ) - (n : ℤ) + s ≠ 0 := by omega
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hmem
      · rw [ite_eq_right hc]
        refine Finset.sum_eq_zero fun m hm => ?_
        have hne : 2 * (m : ℤ) - (n : ℤ) + s ≠ 0 := by
          intro hz
          apply hc
          exact hcond_eq.mpr ((index_cond_iff_binom n s).mpr
            ⟨m, Nat.le_of_lt_succ (Finset.mem_range.mp hm), by linarith⟩)
        simp [hne]
    have hsplit_sum :
        ∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
          ((if 2 * (m : ℤ) - (n : ℤ) + d = 0 then (2 * Real.pi : ℂ) else 0) +
           (if 2 * (m : ℤ) - (n : ℤ) - d = 0 then (2 * Real.pi : ℂ) else 0)) =
        (∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
          (if 2 * (m : ℤ) - (n : ℤ) + d = 0 then (2 * Real.pi : ℂ) else 0)) +
        (∑ m ∈ Finset.range (n + 1), (n.choose m : ℂ) *
          (if 2 * (m : ℤ) - (n : ℤ) + (-d) = 0 then (2 * Real.pi : ℂ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [sub_eq_add_neg, mul_add]
    rw [hsplit_sum, hdelta d (Or.inl rfl), hdelta (-d) (Or.inr rfl)]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    split_ifs <;> field_simp [hpi] <;> ring

/-- Agreement between the integral representation `besselIC` and the power series `besselISer`
for all `d : ℤ` and `z : ℂ`. -/
theorem besselIC_eq_besselISer (d : ℤ) (z : ℂ) : besselIC d z = besselISer d z := by
  let F : ℕ → ℝ → ℂ := fun n t =>
    (z * (Real.cos t : ℂ)) ^ n / (n.factorial : ℂ) * (Real.cos ((d : ℝ) * t) : ℂ)
  have hI : HasSum (fun n : ℕ => ∫ t in (0 : ℝ)..Real.pi, F n t)
      (∫ t in (0 : ℝ)..Real.pi,
        Complex.exp (z * (Real.cos t : ℂ)) * (Real.cos ((d : ℝ) * t) : ℂ)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖z‖ ^ n / (n.factorial : ℝ))
    · intro n; exact (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable
    · intro n
      filter_upwards with t _
      simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 : |Real.cos t| ^ n ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one t) n
      have h2 : |Real.cos ((d : ℝ) * t)| ≤ 1 := Real.abs_cos_le_one _
      rw [mul_pow]
      calc
        (‖z‖ ^ n * |Real.cos t| ^ n) / (n.factorial : ℝ) * |Real.cos ((d : ℝ) * t)|
            ≤ (‖z‖ ^ n * 1) / (n.factorial : ℝ) * 1 := by
              gcongr
        _ = ‖z‖ ^ n / (n.factorial : ℝ) := by ring
    · filter_upwards with t _
      exact Real.summable_pow_div_factorial ‖z‖
    · exact intervalIntegrable_const
    · filter_upwards with t _
      have hexp : HasSum (fun n : ℕ => (z * (Real.cos t : ℂ)) ^ n / (n.factorial : ℂ))
          (Complex.exp (z * (Real.cos t : ℂ))) := by
        simpa [Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (x := z * (Real.cos t : ℂ))
      exact hexp.mul_right (Real.cos ((d : ℝ) * t) : ℂ)
  have hscaled := hI.mul_left (Real.pi : ℂ)⁻¹
  have hterm (n : ℕ) : (Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, F n t =
      if d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)
      then (z / 2) ^ n / (n.factorial : ℂ) * (n.choose (((n : ℤ) - d).toNat / 2) : ℂ)
      else 0 := by
    have hpull : ∫ t in (0 : ℝ)..Real.pi, F n t =
        (z ^ n / (n.factorial : ℂ)) *
          ∫ t in (0 : ℝ)..Real.pi, (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp [F]; rw [mul_pow]; ring
    rw [hpull]
    have hrearr : (Real.pi : ℂ)⁻¹ * ((z ^ n / (n.factorial : ℂ)) *
          ∫ t in (0 : ℝ)..Real.pi, (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ)) =
        (z ^ n / (n.factorial : ℂ)) *
          ((Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
            (Real.cos t : ℂ) ^ n * (Real.cos ((d : ℝ) * t) : ℂ)) := by ring
    rw [hrearr, cos_pow_mul_cos_integral n d]
    split_ifs
    · rw [div_pow, inv_pow]; ring
    · ring
  have hrew : HasSum (fun n : ℕ =>
      if d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)
      then (z / 2) ^ n / (n.factorial : ℂ) * (n.choose (((n : ℤ) - d).toNat / 2) : ℂ)
      else 0) (besselIC d z) := by
    exact hscaled.congr_fun (fun n => (hterm n).symm)
  -- Re-index along `k ↦ d.natAbs + 2 * k`, dropping the zero terms.
  let emb : ℕ → ℕ := fun k => d.natAbs + 2 * k
  have hinj : Function.Injective emb := fun k₁ k₂ hk => by dsimp [emb] at hk; omega
  have hzero_out : ∀ n ∉ Set.range emb,
      (if d.natAbs ≤ n ∧ (2 : ℤ) ∣ ((n : ℤ) - d)
      then (z / 2) ^ n / (n.factorial : ℂ) * (n.choose (((n : ℤ) - d).toNat / 2) : ℂ)
      else 0) = 0 := by
    intro n hn
    split_ifs with hcond
    · obtain ⟨k, hk⟩ := (index_cond_iff_nat n d).mp hcond
      exact absurd ⟨k, hk.symm⟩ hn
    · rfl
  have hcomp := (hinj.hasSum_iff hzero_out).mpr hrew
  have hfun : ∀ k : ℕ,
      (z / 2) ^ (d.natAbs + 2 * k) / ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)) =
      (if d.natAbs ≤ emb k ∧ (2 : ℤ) ∣ ((emb k : ℤ) - d)
      then (z / 2) ^ emb k / ((emb k).factorial : ℂ) *
        ((emb k).choose (((emb k : ℤ) - d).toNat / 2) : ℂ)
      else 0) := by
    intro k
    have hcond : d.natAbs ≤ emb k ∧ (2 : ℤ) ∣ ((emb k : ℤ) - d) :=
      (index_cond_iff_nat (emb k) d).mpr ⟨k, rfl⟩
    rw [ite_eq_left hcond]
    dsimp [emb]
    have hmn : (((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2 ≤ d.natAbs + 2 * k := by
      obtain ⟨m, hml, hm⟩ := (index_cond_iff_binom (d.natAbs + 2 * k) d).mp hcond
      omega
    have hpair :
        let m := (((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2
        m.factorial * (d.natAbs + 2 * k - m).factorial =
          k.factorial * (d.natAbs + k).factorial := by
      dsimp only
      rcases le_or_gt 0 d with hd | hd
      · have hda : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
        have hm : (((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2 = k := by omega
        rw [hm, show d.natAbs + 2 * k - k = d.natAbs + k by omega]
      · have hda : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos hd.le
        have hm : (((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2 = d.natAbs + k := by omega
        rw [hm, show d.natAbs + 2 * k - (d.natAbs + k) = k by omega, mul_comm]
    have hm_eq := Nat.choose_mul_factorial_mul_factorial hmn
    rw [mul_assoc, hpair] at hm_eq
    have hchoose : (((d.natAbs + 2 * k).choose ((((d.natAbs + 2 * k : ℕ) : ℤ) - d).toNat / 2) : ℕ) : ℂ) =
        ((d.natAbs + 2 * k).factorial : ℂ) /
          ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)) := by
      have hden : ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [eq_div_iff hden]
      exact_mod_cast hm_eq
    have hchoose' : (((d.natAbs + 2 * k).choose ((((d.natAbs : ℤ) + 2 * (k : ℤ) - d).toNat) / 2) : ℕ) : ℂ) =
        ((d.natAbs + 2 * k).factorial : ℂ) /
          ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)) := by
      have heq : (d.natAbs : ℤ) + 2 * (k : ℤ) - d = ((d.natAbs + 2 * k : ℕ) : ℤ) - d := by
        push_cast; ring
      rwa [heq]
    rw [hchoose']
    have hfac : ((d.natAbs + 2 * k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hfac]
  exact (hcomp.congr_fun hfun).unique (summable_besselISer_term d z).hasSum

/-- Elementary lower bound `1 - cos t ≥ (2 / π²) t²` on `[0, π]`. -/
lemma one_sub_cos_ge {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ Real.pi) :
    2 / Real.pi ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
  have hsin : t / Real.pi ≤ Real.sin (t / 2) := by
    have h := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
    calc
      t / Real.pi = 2 / Real.pi * (t / 2) := by ring
      _ ≤ Real.sin (t / 2) := h
  have hsq : (t / Real.pi) ^ 2 ≤ Real.sin (t / 2) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg ht0 Real.pi_pos.le) hsin 2
  have hhalf : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    linarith
  rw [hhalf]
  calc
    2 / Real.pi ^ 2 * t ^ 2 = 2 * (t / Real.pi) ^ 2 := by ring
    _ ≤ 2 * Real.sin (t / 2) ^ 2 := by linarith

/-- Elementary Gaussian limit `lim_{t → 0} (cos t - 1) / t² = -1/2`. -/
lemma tendsto_cos_sub_one_div_sq :
    Tendsto (fun t : ℝ => (Real.cos t - 1) / t ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  have hsin : Tendsto (fun t : ℝ => Real.sin (t / 2) / (t / 2)) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
      simpa [hasDerivAt_iff_tendsto_slope_zero, div_eq_inv_mul] using hd.tendsto_slope_zero
    have h2 : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ => t / 2) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_ne_zero ht (by norm_num)
    exact h1.comp h2
  have hlim : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * (Real.sin (t / 2) / (t / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    have h := (hsin.pow 2).const_mul (-(1 / 2 : ℝ))
    convert h using 1
    norm_num
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hhalf : Real.cos t - 1 = -2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    have hsc := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    linarith
  rw [hhalf]
  field_simp [ht]

/-- The complex Gaussian ray integral `∫_0^∞ exp(-(1/2) e^{iφ} u²) du` for `|φ| < π/2`. -/
def gaussRay (φ : ℝ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(1 / 2 : ℂ) * Complex.exp (Complex.I * φ) * (u : ℂ) ^ 2)

/-- Exact evaluation `gaussRay φ = √(π/2) e^{-iφ/2}` for all `|φ| < π/2`, proved via
differentiating under the integral sign and integrating by parts. -/
theorem gaussRay_eq {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    gaussRay φ = (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ) / 2) := by
  -- Show `ψ ↦ exp(iψ/2) * gaussRay ψ` has zero derivative on `(-π/2, π/2)`.
  have hderiv : ∀ ψ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (fun α : ℝ => Complex.exp (Complex.I * (α : ℂ) / 2) * gaussRay α) 0 ψ := by
    intro ψ hψ
    have hcos_pos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo hψ
    let δ : ℝ := min (ψ + Real.pi / 2) (Real.pi / 2 - ψ) / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      have h1 : 0 < ψ + Real.pi / 2 := by linarith [hψ.1]
      have h2 : 0 < Real.pi / 2 - ψ := by linarith [hψ.2]
      positivity
    let φ₀ : ℝ := |ψ| + δ
    have hφ₀_lt : φ₀ < Real.pi / 2 := by
      dsimp [φ₀, δ]
      rcases le_or_gt 0 ψ with h | h
      · rw [abs_of_nonneg h]; linarith [min_le_right (ψ + Real.pi / 2) (Real.pi / 2 - ψ), hψ.2]
      · rw [abs_of_neg h]; linarith [min_le_left (ψ + Real.pi / 2) (Real.pi / 2 - ψ), hψ.1]
    have hc₀_pos : 0 < Real.cos φ₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_nonneg ψ, hδ_pos], hφ₀_lt⟩
    let F : ℝ → ℝ → ℂ := fun α u =>
      Complex.exp (-(1 / 2 : ℂ) * Complex.exp (Complex.I * α) * (u : ℂ) ^ 2)
    let F' : ℝ → ℝ → ℂ := fun α u =>
      (-(Complex.I / 2) * Complex.exp (Complex.I * α) * (u : ℂ) ^ 2) * F α u
    let bound : ℝ → ℝ := fun u => (1 / 2 : ℝ) * u ^ 2 * Real.exp (-(Real.cos φ₀ / 2) * u ^ 2)
    have hre_exp (α u : ℝ) :
        (-(1 / 2 : ℂ) * Complex.exp (Complex.I * α) * (u : ℂ) ^ 2).re =
          -(Real.cos α / 2) * u ^ 2 := by
      have he : (Complex.exp (Complex.I * (α : ℂ))).re = Real.cos α := by
        rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      rw [show -(1 / 2 : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * (u : ℂ) ^ 2 =
        Complex.exp (Complex.I * (α : ℂ)) * ((-(u ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, he]
      ring
    have hre_bound : ∀ α ∈ Metric.ball ψ δ, ∀ u : ℝ,
        (-(1 / 2 : ℂ) * Complex.exp (Complex.I * α) * (u : ℂ) ^ 2).re ≤ -(Real.cos φ₀ / 2) * u ^ 2 := by
      intro α hα u
      rw [Metric.mem_ball, Real.dist_eq] at hα
      have hα_abs : |α| ≤ φ₀ := by
        have htri := abs_sub_abs_le_abs_sub α ψ
        dsimp [φ₀]; linarith
      have hcos_ge : Real.cos φ₀ ≤ Real.cos α := by
        rw [← Real.cos_abs α]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg α, by linarith [Real.pi_pos]⟩
          ⟨by linarith [abs_nonneg ψ, hδ_pos], by linarith [Real.pi_pos]⟩ hα_abs
      rw [hre_exp α u]
      nlinarith [sq_nonneg u]
    have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) volume := by
      have ha : 0 < Real.cos φ₀ / 4 := by positivity
      have hgauss : IntegrableOn (fun u : ℝ => Real.exp (-(Real.cos φ₀ / 4) * u ^ 2))
          (Set.Ioi 0) volume := (integrable_exp_neg_mul_sq ha).integrableOn
      have hC : ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u →
          (1 / 2 : ℝ) * u ^ 2 * Real.exp (-(Real.cos φ₀ / 4) * u ^ 2) ≤ C := by
        refine ⟨2 / Real.cos φ₀, fun u _ => ?_⟩
        have hx : (Real.cos φ₀ / 4) * u ^ 2 ≤ Real.exp ((Real.cos φ₀ / 4) * u ^ 2) := by
          linarith [Real.add_one_le_exp ((Real.cos φ₀ / 4) * u ^ 2)]
        have heq : Real.exp (-(Real.cos φ₀ / 4) * u ^ 2) =
            (Real.exp ((Real.cos φ₀ / 4) * u ^ 2))⁻¹ := by
          rw [neg_mul, Real.exp_neg]
        rw [heq]
        have hpos : 0 < Real.exp ((Real.cos φ₀ / 4) * u ^ 2) := Real.exp_pos _
        rw [show (1 / 2 : ℝ) * u ^ 2 * (Real.exp ((Real.cos φ₀ / 4) * u ^ 2))⁻¹ =
          ((1 / 2 : ℝ) * u ^ 2) / Real.exp ((Real.cos φ₀ / 4) * u ^ 2) by ring]
        rw [div_le_iff₀ hpos]
        calc
          (1 / 2 : ℝ) * u ^ 2 = (2 / Real.cos φ₀) * ((Real.cos φ₀ / 4) * u ^ 2) := by
            field_simp [hc₀_pos.ne']; ring
          _ ≤ (2 / Real.cos φ₀) * Real.exp ((Real.cos φ₀ / 4) * u ^ 2) := by
            exact mul_le_mul_of_nonneg_left hx (by positivity)
      obtain ⟨C, hC⟩ := hC
      refine (hgauss.const_mul C).mono' (by dsimp [bound]; fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hpos : 0 ≤ bound u := by dsimp [bound]; positivity
      rw [Real.norm_of_nonneg hpos]
      calc
        bound u = ((1 / 2 : ℝ) * u ^ 2 * Real.exp (-(Real.cos φ₀ / 4) * u ^ 2)) *
            Real.exp (-(Real.cos φ₀ / 4) * u ^ 2) := by
          dsimp [bound]
          rw [show (1 / 2 : ℝ) * u ^ 2 * Real.exp (-(Real.cos φ₀ / 4) * u ^ 2) *
              Real.exp (-(Real.cos φ₀ / 4) * u ^ 2) =
            (1 / 2 : ℝ) * u ^ 2 * (Real.exp (-(Real.cos φ₀ / 4) * u ^ 2) *
              Real.exp (-(Real.cos φ₀ / 4) * u ^ 2)) by ring, ← Real.exp_add]
          congr 2; ring
        _ ≤ C * Real.exp (-(Real.cos φ₀ / 4) * u ^ 2) :=
          mul_le_mul_of_nonneg_right (hC u (le_of_lt hu)) (Real.exp_pos _).le
    have hF_meas : ∀ᶠ α in 𝓝 ψ, AEStronglyMeasurable (F α) (volume.restrict (Set.Ioi 0)) :=
      Eventually.of_forall fun α => (show Continuous (F α) by dsimp [F]; fun_prop).aestronglyMeasurable
    have hF_int : Integrable (F ψ) (volume.restrict (Set.Ioi 0)) := by
      have ha : 0 < Real.cos ψ / 2 := by positivity
      refine (integrable_exp_neg_mul_sq ha).integrableOn.mono'
        (show Continuous (F ψ) by dsimp [F]; fun_prop).aestronglyMeasurable ?_
      filter_upwards with u
      dsimp [F]
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have he : (Complex.exp (Complex.I * (ψ : ℂ))).re = Real.cos ψ := by
        rw [mul_comm, Complex.exp_ofReal_mul_I_re]
      rw [show -(1 / 2 : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)) * (u : ℂ) ^ 2 =
        Complex.exp (Complex.I * (ψ : ℂ)) * ((-(u ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, he]
      ring_nf; exact le_rfl
    have hF'_meas : AEStronglyMeasurable (F' ψ) (volume.restrict (Set.Ioi 0)) :=
      (show Continuous (F' ψ) by dsimp [F', F]; fun_prop).aestronglyMeasurable
    have hF'_bound : ∀ᵐ u ∂volume.restrict (Set.Ioi 0), ∀ α ∈ Metric.ball ψ δ,
        ‖F' α u‖ ≤ bound u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu α hα
      dsimp [F', F, bound]
      simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat,
        Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hexp1 : (Complex.I * (α : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [hexp1, Real.exp_zero, mul_one, sq_abs]
      have hre := hre_bound α hα u
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (by positivity)
    have hF_deriv : ∀ᵐ u ∂volume.restrict (Set.Ioi 0), ∀ α ∈ Metric.ball ψ δ,
        HasDerivAt (fun t => F t u) (F' α u) α := by
      filter_upwards with u α _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul Complex.I
      have h2 := ((h1.cexp.const_mul (-(1 / 2 : ℂ))).mul_const ((u : ℂ) ^ 2)).cexp
      convert h2 using 1
      dsimp [F', F]; ring
    have hg_deriv : HasDerivAt gaussRay (∫ u in Set.Ioi (0 : ℝ), F' ψ u) ψ :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (Metric.ball_mem_nhds ψ hδ_pos) hF_meas hF_int hF'_meas hF'_bound hbound_int hF_deriv).2
    -- Integration by parts on `∫_0^∞ F' ψ u du = -(i/2) gaussRay ψ`.
    have hibp : ∫ u in Set.Ioi (0 : ℝ), F' ψ u = -(Complex.I / 2) * gaussRay ψ := by
      let H : ℝ → ℂ := fun u => (u : ℂ) * F ψ u
      have hH_deriv : ∀ u : ℝ, HasDerivAt H (F ψ u - Complex.exp (Complex.I * ψ) * (u : ℂ) ^ 2 * F ψ u) u := by
        intro u
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt (x := u)
        have h2 : HasDerivAt (fun t : ℝ => -(1 / 2 : ℂ) * Complex.exp (Complex.I * ψ) * (t : ℂ) ^ 2)
            (-(Complex.exp (Complex.I * ψ)) * (u : ℂ)) u := by
          have hs := (h1.pow 2).const_mul (-(1 / 2 : ℂ) * Complex.exp (Complex.I * ψ))
          convert hs using 1; ring
        have h3 := h1.mul h2.cexp
        convert h3 using 1
        dsimp [F]; ring
      have hH_tendsto : Tendsto H atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by
          have ha : 0 < Real.cos ψ / 2 := by positivity
          have : Tendsto (fun u : ℝ => u * Real.exp (-(Real.cos ψ / 2) * u ^ 2)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
              simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
            have h2 : Tendsto (fun u : ℝ => (Real.cos ψ / 2) * u ^ 2) atTop atTop :=
              Tendsto.const_mul_atTop ha (tendsto_pow_atTop (by norm_num))
            have h3 := (h1.comp h2).const_mul (2 / Real.cos ψ)
            rw [mul_zero] at h3
            refine squeeze_zero_norm' ?_ h3
            filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
            have hpos : 0 ≤ u * Real.exp (-(Real.cos ψ / 2) * u ^ 2) := by positivity
            rw [Real.norm_of_nonneg hpos]
            dsimp [Function.comp_def]
            rw [show (2 / Real.cos ψ) * (Real.cos ψ / 2 * u ^ 2 *
                Real.exp (-(Real.cos ψ / 2 * u ^ 2))) =
              u ^ 2 * Real.exp (-(Real.cos ψ / 2) * u ^ 2) by
                field_simp [hcos_pos.ne']]
            nlinarith [Real.exp_pos (-(Real.cos ψ / 2) * u ^ 2)]
          exact this)
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        dsimp [H, F]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu, Complex.norm_exp, hre_exp ψ u]
      have hH_int : IntegrableOn
          (fun u : ℝ => F ψ u - Complex.exp (Complex.I * ψ) * (u : ℂ) ^ 2 * F ψ u)
          (Set.Ioi 0) volume := by
        have hi2 : IntegrableOn (fun u : ℝ =>
            Complex.exp (Complex.I * ψ) * (u : ℂ) ^ 2 * F ψ u) (Set.Ioi 0) volume := by
          have : IntegrableOn (fun u : ℝ => F' ψ u) (Set.Ioi 0) volume :=
            hbound_int.mono' hF'_meas (by
              filter_upwards [hF'_bound] with u hu
              exact hu ψ (Metric.mem_ball_self hδ_pos))
          have hscale : (fun u : ℝ => Complex.exp (Complex.I * ψ) * (u : ℂ) ^ 2 * F ψ u) =
              fun u => (2 * Complex.I) * F' ψ u := by
            funext u; dsimp [F']
            ring_nf; rw [Complex.I_sq]; ring
          rw [hscale]; exact this.const_mul (2 * Complex.I)
        exact hF_int.sub hi2
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun u _ => hH_deriv u) hH_int hH_tendsto
      have hH0 : H 0 = 0 := by simp [H]
      rw [hH0, sub_zero] at hftc
      have heq_fn : (fun u : ℝ => F' ψ u) = fun u =>
          -(Complex.I / 2) * (F ψ u - (F ψ u - Complex.exp (Complex.I * ψ) * (u : ℂ) ^ 2 * F ψ u)) := by
        funext u; dsimp [F']; ring
      rw [heq_fn, integral_const_mul]
      have hsub : ∫ u in Set.Ioi (0 : ℝ),
          (F ψ u - (F ψ u - Complex.exp (Complex.I * ψ) * (u : ℂ) ^ 2 * F ψ u)) =
          (∫ u in Set.Ioi (0 : ℝ), F ψ u) -
          (∫ u in Set.Ioi (0 : ℝ), (F ψ u - Complex.exp (Complex.I * ψ) * (u : ℂ) ^ 2 * F ψ u)) := by
        exact integral_sub hF_int hH_int
      rw [hsub, hftc, sub_zero]
      rfl
    have he_deriv : HasDerivAt (fun α : ℝ => Complex.exp (Complex.I * (α : ℂ) / 2))
        ((Complex.I / 2) * Complex.exp (Complex.I * (ψ : ℂ) / 2)) ψ := by
      have h1 : HasDerivAt (fun α : ℝ => Complex.I * (α : ℂ) / 2) (Complex.I / 2) ψ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := ψ)).const_mul Complex.I).div_const 2
      simpa [mul_comm] using h1.cexp
    have hprod := he_deriv.mul hg_deriv
    rw [hibp] at hprod
    convert hprod using 1
    ring
  have hconst : Complex.exp (Complex.I * (φ : ℂ) / 2) * gaussRay φ =
      Complex.exp (Complex.I * (0 : ℂ) / 2) * gaussRay 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun α : ℝ => Complex.exp (Complex.I * (α : ℂ) / 2) * gaussRay α)
      (f' := fun _ => (0 : ℂ)) (a := (0 : ℝ)) (b := φ)
      (fun ψ hψ => by
        apply hderiv ψ
        have ⟨h1, h2⟩ := abs_lt.mp hφ
        rcases Set.mem_uIcc.mp hψ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          exact ⟨by linarith, by linarith⟩)
      (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hG0 : gaussRay 0 = (Real.sqrt (Real.pi / 2) : ℂ) := by
    unfold gaussRay
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hrew : (fun u : ℝ => Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2)) =
        fun u : ℝ => Complex.ofRealCLM (Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
      funext u
      change Complex.exp _ = ((Real.exp _ : ℝ) : ℂ)
      rw [Complex.ofReal_exp]
      push_cast; rfl
    rw [hrew, Complex.ofRealCLM.integral_comp_comm
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn]
    change ((∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) = _
    rw [integral_gaussian_Ioi (1 / 2 : ℝ)]
    congr 1
    have : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [this]
    have hsq : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← hs4, ← Real.sqrt_div (by positivity), hs4]
      congr 1; ring
    exact hsq
  simp only [mul_zero, zero_div, Complex.exp_zero, one_mul, hG0] at hconst
  calc
    gaussRay φ = Complex.exp (-(Complex.I * (φ : ℂ) / 2)) *
        (Complex.exp (Complex.I * (φ : ℂ) / 2) * gaussRay φ) := by
      rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp (-(Complex.I * (φ : ℂ) / 2)) * (Real.sqrt (Real.pi / 2) : ℂ) := by
      rw [hconst]
    _ = (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ) / 2) := by
      ring

/-- Nonvanishing of `gaussRay φ` for every `|φ| < π/2`. -/
theorem gaussRay_ne_zero {φ : ℝ} (hφ : |φ| < Real.pi / 2) : gaussRay φ ≠ 0 := by
  rw [gaussRay_eq hφ]
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    (Complex.exp_ne_zero _)

/-- Rescaled asymptotic limit along any ray in the open right half-plane `|φ| < π/2`:
`π √R e^{-R e^{iφ}} I_d(R e^{iφ}) → gaussRay φ = √(π/2) e^{-iφ/2}`, independent of `d`. -/
theorem besselIC_asymp_ray {φ : ℝ} (hφ : |φ| < Real.pi / 2) (d : ℤ) :
    Tendsto (fun R : ℝ =>
        (Real.pi : ℂ) * (Real.sqrt R : ℂ) * Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ)) *
          besselIC d ((R : ℂ) * Complex.exp (Complex.I * φ)))
      atTop (𝓝 (gaussRay φ)) := by
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hφ).1], (abs_lt.mp hφ).2⟩
  let f : ℝ → ℝ → ℂ := fun R u =>
    Set.indicator (Set.Ioc (0 : ℝ) (Real.pi * Real.sqrt R))
      (fun u => Complex.exp ((R : ℂ) * Complex.exp (Complex.I * φ) *
          ((Real.cos (u / Real.sqrt R) : ℂ) - 1)) *
        (Real.cos ((d : ℝ) * (u / Real.sqrt R)) : ℂ)) u
  let g : ℝ → ℂ := fun u =>
    Complex.exp (-(1 / 2 : ℂ) * Complex.exp (Complex.I * φ) * (u : ℂ) ^ 2)
  let bound : ℝ → ℝ := fun u => Real.exp (-(2 * Real.cos φ / Real.pi ^ 2) * u ^ 2)
  have hdom : Tendsto (fun R : ℝ => ∫ u in Set.Ioi (0 : ℝ), f R u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), g u)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun R => ?_
      have hm : Measurable (f R) :=
        (by fun_prop : Continuous _).measurable.indicator measurableSet_Ioc
      exact hm.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      dsimp [f, bound]
      by_cases hmem : u ∈ Set.Ioc (0 : ℝ) (Real.pi * Real.sqrt R)
      · rw [Set.indicator_of_mem hmem, norm_mul, Complex.norm_exp, Complex.norm_real,
          Real.norm_eq_abs]
        have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
        have ht0 : 0 ≤ u / Real.sqrt R := div_nonneg (le_of_lt hu) hsR.le
        have htpi : u / Real.sqrt R ≤ Real.pi := (div_le_iff₀ hsR).mpr hmem.2
        have hcos_lb := one_sub_cos_ge ht0 htpi
        have hre : ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
            ((Real.cos (u / Real.sqrt R) : ℂ) - 1)).re =
            -R * Real.cos φ * (1 - Real.cos (u / Real.sqrt R)) := by
          have he : (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
            rw [mul_comm, Complex.exp_ofReal_mul_I_re]
          rw [show (Real.cos (u / Real.sqrt R) : ℂ) - 1 =
            ((Real.cos (u / Real.sqrt R) - 1 : ℝ) : ℂ) by push_cast; rfl]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, he, mul_zero, sub_zero]
          ring
        have hle : -R * Real.cos φ * (1 - Real.cos (u / Real.sqrt R)) ≤
            -(2 * Real.cos φ / Real.pi ^ 2) * u ^ 2 := by
          have h1 : R * Real.cos φ * (2 / Real.pi ^ 2 * (u / Real.sqrt R) ^ 2) ≤
              R * Real.cos φ * (1 - Real.cos (u / Real.sqrt R)) :=
            mul_le_mul_of_nonneg_left hcos_lb (by positivity)
          have h2 : R * Real.cos φ * (2 / Real.pi ^ 2 * (u / Real.sqrt R) ^ 2) =
              (2 * Real.cos φ / Real.pi ^ 2) * u ^ 2 := by
            rw [div_pow, Real.sq_sqrt hR.le]
            field_simp [hR.ne', Real.pi_ne_zero]
          linarith
        calc
          Real.exp (((R : ℂ) * Complex.exp (Complex.I * φ) *
              ((Real.cos (u / Real.sqrt R) : ℂ) - 1)).re) *
              |Real.cos ((d : ℝ) * (u / Real.sqrt R))|
              ≤ Real.exp (-(2 * Real.cos φ / Real.pi ^ 2) * u ^ 2) * 1 := by
                apply mul_le_mul (Real.exp_le_exp.mpr (hre ▸ hle))
                  (Real.abs_cos_le_one _) (abs_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (-(2 * Real.cos φ / Real.pi ^ 2) * u ^ 2) := mul_one _
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact (Real.exp_pos _).le
    · have ha : 0 < 2 * Real.cos φ / Real.pi ^ 2 := by positivity
      exact (integrable_exp_neg_mul_sq ha).integrableOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hsr : Tendsto Real.sqrt atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun b => ⟨max b 0 ^ 2, fun R hR => ?_⟩
        exact le_trans (le_max_left b 0) (by
          rw [← Real.sqrt_sq (le_max_right b 0)]
          exact Real.sqrt_le_sqrt hR)
      have hev : ∀ᶠ R : ℝ in atTop, u ∈ Set.Ioc (0 : ℝ) (Real.pi * Real.sqrt R) := by
        filter_upwards [hsr.eventually_ge_atTop (u / Real.pi)] with R hR
        exact ⟨hu, by linarith [(div_le_iff₀ Real.pi_pos).mp hR]⟩
      have ht0 : Tendsto (fun R : ℝ => u / Real.sqrt R) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact tendsto_const_nhds.div_atTop hsr
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          exact div_ne_zero hu.ne' (Real.sqrt_pos.mpr hR).ne'
      have harg : Tendsto (fun R : ℝ =>
          (R : ℂ) * Complex.exp (Complex.I * φ) * ((Real.cos (u / Real.sqrt R) : ℂ) - 1))
          atTop (𝓝 (-(1 / 2 : ℂ) * Complex.exp (Complex.I * φ) * (u : ℂ) ^ 2)) := by
        have hreal : Tendsto (fun R : ℝ =>
            (Real.cos (u / Real.sqrt R) - 1) / (u / Real.sqrt R) ^ 2 * u ^ 2)
            atTop (𝓝 (-(1 / 2 : ℝ) * u ^ 2)) := by
          simpa [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using
            (tendsto_cos_sub_one_div_sq.comp ht0).mul_const (u ^ 2)
        have hc := ((Complex.continuous_ofReal.tendsto _).comp hreal).const_mul
          (Complex.exp (Complex.I * φ))
        refine (hc.congr' ?_).trans_eq ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          dsimp [Function.comp_def]
          rw [show (Real.cos (u / Real.sqrt R) : ℂ) - 1 =
            ((Real.cos (u / Real.sqrt R) - 1 : ℝ) : ℂ) by push_cast; rfl]
          have hsq : ((u / Real.sqrt R) ^ 2 : ℝ) = u ^ 2 / R := by
            rw [div_pow, Real.sq_sqrt hR.le]
          rw [hsq]
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hu.ne', Complex.ofReal_ne_zero.mpr hR.ne']
        · push_cast; ring
      have hcosd : Tendsto (fun R : ℝ => (Real.cos ((d : ℝ) * (u / Real.sqrt R)) : ℂ))
          atTop (𝓝 1) := by
        have ht : Tendsto (fun R : ℝ => (d : ℝ) * (u / Real.sqrt R)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.div_atTop hsr).const_mul (d : ℝ)
        have hc : Tendsto (fun R : ℝ => Real.cos ((d : ℝ) * (u / Real.sqrt R))) atTop (𝓝 1) := by
          have := (Real.continuous_cos.tendsto 0).comp ht
          rwa [Real.cos_zero] at this
        have hco := (Complex.continuous_ofReal.tendsto 1).comp hc
        rwa [Complex.ofReal_one] at hco
      have hprod : Tendsto (fun R : ℝ =>
          Complex.exp ((R : ℂ) * Complex.exp (Complex.I * φ) *
              ((Real.cos (u / Real.sqrt R) : ℂ) - 1)) *
            (Real.cos ((d : ℝ) * (u / Real.sqrt R)) : ℂ)) atTop (𝓝 (g u)) := by
        have hexp := (Complex.continuous_exp.tendsto
          (-(1 / 2 : ℂ) * Complex.exp (Complex.I * φ) * (u : ℂ) ^ 2)).comp harg
        have hmul := hexp.mul hcosd
        rwa [mul_one] at hmul
      refine hprod.congr' ?_
      filter_upwards [hev] with R hmem
      dsimp [f]
      rw [Set.indicator_of_mem hmem]
  refine hdom.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold besselIC
  have h1 : (Real.pi : ℂ) * (Real.sqrt R : ℂ) *
      Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ)) *
      ((Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
        Complex.exp ((R : ℂ) * Complex.exp (Complex.I * φ) * (Real.cos t : ℂ)) *
          (Real.cos ((d : ℝ) * t) : ℂ)) =
      (Real.sqrt R : ℂ) * ∫ t in (0 : ℝ)..Real.pi,
        Complex.exp ((R : ℂ) * Complex.exp (Complex.I * φ) * ((Real.cos t : ℂ) - 1)) *
          (Real.cos ((d : ℝ) * t) : ℂ) := by
    let I0 : ℂ := ∫ t in (0 : ℝ)..Real.pi,
      Complex.exp ((R : ℂ) * Complex.exp (Complex.I * φ) * (Real.cos t : ℂ)) *
        (Real.cos ((d : ℝ) * t) : ℂ)
    have hrearr : (Real.pi : ℂ) * (Real.sqrt R : ℂ) *
        Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ)) * ((Real.pi : ℂ)⁻¹ * I0) =
      (Real.sqrt R : ℂ) * (Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ)) * I0) := by
      field_simp [hpi]
    change (Real.pi : ℂ) * (Real.sqrt R : ℂ) *
        Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ)) * ((Real.pi : ℂ)⁻¹ * I0) = _
    rw [hrearr]
    refine congrArg ((Real.sqrt R : ℂ) * ·) ?_
    change Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ)) *
      ∫ t in (0 : ℝ)..Real.pi,
        Complex.exp ((R : ℂ) * Complex.exp (Complex.I * φ) * (Real.cos t : ℂ)) *
          (Real.cos ((d : ℝ) * t) : ℂ) = _
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    congr 1; congr 1; ring
  rw [h1]
  have hsub := intervalIntegral.integral_comp_div
    (fun t : ℝ => Complex.exp ((R : ℂ) * Complex.exp (Complex.I * φ) * ((Real.cos t : ℂ) - 1)) *
      (Real.cos ((d : ℝ) * t) : ℂ)) hsR.ne' (a := (0 : ℝ)) (b := Real.pi * Real.sqrt R)
  rw [zero_div, mul_div_cancel_right₀ _ hsR.ne', Complex.real_smul] at hsub
  have hIoc : ∫ u in Set.Ioi (0 : ℝ), f R u =
      ∫ u in (0 : ℝ)..(Real.pi * Real.sqrt R),
        Complex.exp ((R : ℂ) * Complex.exp (Complex.I * φ) *
            ((Real.cos (u / Real.sqrt R) : ℂ) - 1)) *
          (Real.cos ((d : ℝ) * (u / Real.sqrt R)) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    dsimp [f]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.Ioc_inter_Ioi, max_self]
  exact hIoc.trans hsub

/-- For every ray `|φ| < π/2` (strict right half-plane `Re z > 0`), `besselIC d (R e^{iφ})`
is eventually nonzero and `besselIC (d + s) (R e^{iφ}) / besselIC d (R e^{iφ}) → +1` for all
`d, s : ℤ`. -/
theorem besselIC_ratio_tendsto_one {φ : ℝ} (hφ : |φ| < Real.pi / 2) (d s : ℤ) :
    (∀ᶠ R : ℝ in atTop, besselIC d ((R : ℂ) * Complex.exp (Complex.I * φ)) ≠ 0) ∧
    Tendsto (fun R : ℝ =>
        besselIC (d + s) ((R : ℂ) * Complex.exp (Complex.I * φ)) /
          besselIC d ((R : ℂ) * Complex.exp (Complex.I * φ)))
      atTop (𝓝 1) := by
  have hnum := besselIC_asymp_ray hφ (d + s)
  have hden := besselIC_asymp_ray hφ d
  have hne : gaussRay φ ≠ 0 := gaussRay_ne_zero hφ
  let z : ℝ → ℂ := fun R => (R : ℂ) * Complex.exp (Complex.I * φ)
  let P : ℝ → ℂ := fun R =>
    (Real.pi : ℂ) * (Real.sqrt R : ℂ) * Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ))
  have hev_nz : ∀ᶠ R : ℝ in atTop, besselIC d (z R) ≠ 0 := by
    filter_upwards [hden.eventually_ne hne] with R hR hzero
    exact hR (by change P R * besselIC d (z R) = 0; rw [hzero, mul_zero])
  refine ⟨hev_nz, ?_⟩
  have hdiv : Tendsto (fun R : ℝ => (P R * besselIC (d + s) (z R)) / (P R * besselIC d (z R)))
      atTop (𝓝 1) := by
    have h := hnum.div hden hne
    rwa [div_self hne] at h
  have heq : ∀ᶠ R : ℝ in atTop,
      (P R * besselIC (d + s) (z R)) / (P R * besselIC d (z R)) =
        besselIC (d + s) (z R) / besselIC d (z R) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hpref : P R ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hR).ne'))
        (Complex.exp_ne_zero _)
    exact mul_div_mul_left (besselIC (d + s) (z R)) (besselIC d (z R)) hpref
  exact hdiv.congr' heq

/-- For every ray `π/2 < |φ| ≤ π` (strict left half-plane `Re z < 0`) and `s ∈ {1, -1}`,
`besselIC d (R e^{iφ})` is eventually nonzero and the ratio converges to `-1`. -/
theorem besselIC_ratio_tendsto_neg_one {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi)
    (d : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (∀ᶠ R : ℝ in atTop, besselIC d ((R : ℂ) * Complex.exp (Complex.I * φ)) ≠ 0) ∧
    Tendsto (fun R : ℝ =>
        besselIC (d + s) ((R : ℂ) * Complex.exp (Complex.I * φ)) /
          besselIC d ((R : ℂ) * Complex.exp (Complex.I * φ)))
      atTop (𝓝 (-1)) := by
  let ψ : ℝ := if 0 ≤ φ then φ - Real.pi else φ + Real.pi
  have hψ : |ψ| < Real.pi / 2 := by
    dsimp [ψ]
    split_ifs with h
    · rw [abs_of_nonneg h] at hφ1 hφ2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_neg (lt_of_not_ge h)] at hφ1 hφ2
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hneg : ∀ R : ℝ, (R : ℂ) * Complex.exp (Complex.I * φ) =
      -((R : ℂ) * Complex.exp (Complex.I * ψ)) := by
    intro R
    dsimp [ψ]
    split_ifs with h
    · have : Complex.I * (φ : ℂ) = Complex.I * ((φ - Real.pi : ℝ) : ℂ) + Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    · have : Complex.I * (φ : ℂ) = Complex.I * ((φ + Real.pi : ℝ) : ℂ) - Real.pi * Complex.I := by
        push_cast; ring
      rw [this, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]; ring
  obtain ⟨hev, hlim⟩ := besselIC_ratio_tendsto_one hψ d s
  refine ⟨?_, ?_⟩
  · filter_upwards [hev] with R hR
    rw [hneg R, besselIC_neg_arg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) hR
  · have h := hlim.neg
    refine h.congr fun R => ?_
    rw [hneg R, besselIC_ratio_neg d hs]

/-- Minkowski regulator sign reversal: for `κ > 0`, `0 < ε < π`, `d : ℤ`, and `s ∈ {1, -1}`,
as `x → +∞` the regulated argument `z_-(x) = 2 i κ x e^{-iε}` has ratio limit `+1`,
while the reversed regulator `z_+(x) = 2 i κ x e^{+iε}` has ratio limit `-1`. -/
theorem besselIC_ratio_minkowski_regulator {κ ε : ℝ} (hκ : 0 < κ) (hε0 : 0 < ε) (hεpi : ε < Real.pi)
    (d : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    Tendsto (fun x : ℝ =>
        besselIC (d + s) (2 * Complex.I * κ * x * Complex.exp (-Complex.I * ε)) /
          besselIC d (2 * Complex.I * κ * x * Complex.exp (-Complex.I * ε)))
      atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ =>
        besselIC (d + s) (2 * Complex.I * κ * x * Complex.exp (Complex.I * ε)) /
          besselIC d (2 * Complex.I * κ * x * Complex.exp (Complex.I * ε)))
      atTop (𝓝 (-1)) := by
  have hscale : Tendsto (fun x : ℝ => 2 * κ * x) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  constructor
  · have hφ : |Real.pi / 2 - ε| < Real.pi / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have h := (besselIC_ratio_tendsto_one hφ d s).2.comp hscale
    refine h.congr fun x => ?_
    have hz : ((2 * κ * x : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 - ε : ℝ) : ℂ)) =
        2 * Complex.I * κ * x * Complex.exp (-Complex.I * ε) := by
      have he : Complex.I * ((Real.pi / 2 - ε : ℝ) : ℂ) =
          (Real.pi / 2 : ℂ) * Complex.I + (-Complex.I * ε) := by push_cast; ring
      rw [he, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      push_cast; ring
    dsimp [Function.comp_def]; rw [hz]
  · have hφ1 : Real.pi / 2 < |Real.pi / 2 + ε| := by
      rw [abs_of_pos (by linarith)]; linarith
    have hφ2 : |Real.pi / 2 + ε| ≤ Real.pi ∨
        (Real.pi / 2 + ε - 2 * Real.pi < 0 ∧ Real.pi / 2 < |Real.pi / 2 + ε - 2 * Real.pi| ∧
          |Real.pi / 2 + ε - 2 * Real.pi| ≤ Real.pi) := by
      by_cases hle : ε ≤ Real.pi / 2
      · left; rw [abs_of_pos (by linarith)]; linarith
      · right
        have hgt : Real.pi / 2 < ε := lt_of_not_ge hle
        refine ⟨by linarith, ?_, ?_⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith
    rcases hφ2 with hle | ⟨_, h1, h2⟩
    · have h := (besselIC_ratio_tendsto_neg_one hφ1 hle d hs).2.comp hscale
      refine h.congr fun x => ?_
      have hz : ((2 * κ * x : ℝ) : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 + ε : ℝ) : ℂ)) =
          2 * Complex.I * κ * x * Complex.exp (Complex.I * ε) := by
        have he : Complex.I * ((Real.pi / 2 + ε : ℝ) : ℂ) =
            (Real.pi / 2 : ℂ) * Complex.I + Complex.I * ε := by push_cast; ring
        rw [he, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
        push_cast; ring
      dsimp [Function.comp_def]; rw [hz]
    · have h := (besselIC_ratio_tendsto_neg_one h1 h2 d hs).2.comp hscale
      refine h.congr fun x => ?_
      have hz : ((2 * κ * x : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 2 + ε - 2 * Real.pi : ℝ) : ℂ)) =
          2 * Complex.I * κ * x * Complex.exp (Complex.I * ε) := by
        have he : Complex.I * ((Real.pi / 2 + ε - 2 * Real.pi : ℝ) : ℂ) =
            (Real.pi / 2 : ℂ) * Complex.I + Complex.I * ε - (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [he, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I,
          inv_one, mul_one, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
        push_cast; ring
      dsimp [Function.comp_def]; rw [hz]

/-- Ordinary integer-order Bessel function `J_d(x) = π⁻¹ ∫_0^π cos(x sin t - d t) dt`. -/
def besselJ (d : ℤ) (x : ℝ) : ℝ :=
  (Real.pi : ℝ)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin t - (d : ℝ) * t)

/-- Exact Stokes-line identity `I_d(i x) = i^d J_d(x)` for all `d : ℤ` and `x : ℝ`. -/
theorem besselIC_pure_imag (d : ℤ) (x : ℝ) :
    besselIC d (Complex.I * (x : ℂ)) = Complex.I ^ d * (besselJ d x : ℂ) := by
  unfold besselIC besselJ
  -- Rewrite cosine integral as `(2π)⁻¹ ∫_{-π}^π exp(i x cos t - i d t) dt`.
  have h1 : ∫ t in (0 : ℝ)..Real.pi,
      Complex.exp (Complex.I * (x : ℂ) * (Real.cos t : ℂ)) * (Real.cos ((d : ℝ) * t) : ℂ) =
      (2 : ℂ)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((x : ℂ) * (Real.cos t : ℂ) - (d : ℂ) * (t : ℂ))) := by
    have hsplit : ∫ t in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((x : ℂ) * (Real.cos t : ℂ) - (d : ℂ) * (t : ℂ))) =
        (∫ t in (-Real.pi)..(0 : ℝ),
          Complex.exp (Complex.I * ((x : ℂ) * (Real.cos t : ℂ) - (d : ℂ) * (t : ℂ)))) +
        (∫ t in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I * ((x : ℂ) * (Real.cos t : ℂ) - (d : ℂ) * (t : ℂ)))) := by
      have ha : IntervalIntegrable
          (fun t : ℝ => Complex.exp (Complex.I * ((x : ℂ) * (Real.cos t : ℂ) - (d : ℂ) * (t : ℂ))))
          volume (-Real.pi) 0 := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hb : IntervalIntegrable
          (fun t : ℝ => Complex.exp (Complex.I * ((x : ℂ) * (Real.cos t : ℂ) - (d : ℂ) * (t : ℂ))))
          volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
      exact (intervalIntegral.integral_add_adjacent_intervals ha hb).symm
    have hneg := intervalIntegral.integral_comp_neg
      (fun t : ℝ => Complex.exp (Complex.I * ((x : ℂ) * (Real.cos t : ℂ) - (d : ℂ) * (t : ℂ))))
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero] at hneg
    rw [hsplit, ← hneg, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Real.cos_neg, Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
    have ha : Complex.I * ((x : ℂ) * (Real.cos t : ℂ) + (d : ℂ) * (t : ℂ)) =
        Complex.I * (x : ℂ) * (Real.cos t : ℂ) + (Complex.I * ((d : ℝ) * t : ℂ)) := by
      push_cast; ring
    have hb : Complex.I * ((x : ℂ) * (Real.cos t : ℂ) - (d : ℂ) * (t : ℂ)) =
        Complex.I * (x : ℂ) * (Real.cos t : ℂ) + (-(Complex.I * ((d : ℝ) * t : ℂ))) := by
      push_cast; ring
    rw [ha, hb, Complex.exp_add, Complex.exp_add, ← mul_add]
    have hcosd : (Real.cos ((d : ℝ) * t) : ℂ) =
        (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * ((d : ℝ) * t : ℂ)) +
          Complex.exp (-(Complex.I * ((d : ℝ) * t : ℂ)))) := by
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast; ring_nf
    rw [hcosd]
    ring_nf
  -- Shift by `-π/2` using `2π`-periodicity.
  have hper : Function.Periodic (fun u : ℝ =>
      Complex.exp (Complex.I * ((x : ℂ) * (Real.cos u : ℂ) - (d : ℂ) * (u : ℂ)))) (2 * Real.pi) := by
    intro u
    dsimp only
    have hc : Real.cos (u + 2 * Real.pi) = Real.cos u := Real.cos_add_two_pi u
    rw [hc]
    have he : Complex.I * ((x : ℂ) * (Real.cos u : ℂ) - (d : ℂ) * ((u + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * ((x : ℂ) * (Real.cos u : ℂ) - (d : ℂ) * (u : ℂ)) +
          ((-d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift : ∫ t in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((x : ℂ) * (Real.cos t : ℂ) - (d : ℂ) * (t : ℂ))) =
      Complex.I ^ d * ∫ u in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ))) := by
    let Fp : ℝ → ℂ := fun u =>
      Complex.exp (Complex.I * ((x : ℂ) * (Real.cos u : ℂ) - (d : ℂ) * (u : ℂ)))
    have hcontFp : Continuous Fp := by dsimp [Fp]; fun_prop
    have hsp1 : ∫ t in (-Real.pi)..Real.pi, Fp t =
        (∫ t in (-Real.pi)..(Real.pi / 2), Fp t) + (∫ t in (Real.pi / 2)..Real.pi, Fp t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcontFp.intervalIntegrable _ _) (hcontFp.intervalIntegrable _ _)).symm
    have hsh_tail : ∫ t in (Real.pi / 2)..Real.pi, Fp t =
        ∫ s in (-3 * Real.pi / 2)..(-Real.pi), Fp s := by
      have hc := intervalIntegral.integral_comp_add_right Fp (2 * Real.pi)
        (a := -3 * Real.pi / 2) (b := -Real.pi)
      rw [show -3 * Real.pi / 2 + 2 * Real.pi = Real.pi / 2 by ring,
        show -Real.pi + 2 * Real.pi = Real.pi by ring] at hc
      rw [← hc]
      refine intervalIntegral.integral_congr fun s _ => ?_
      exact hper s
    have hsp2 : ∫ s in (-3 * Real.pi / 2)..(Real.pi / 2), Fp s =
        (∫ s in (-3 * Real.pi / 2)..(-Real.pi), Fp s) + (∫ s in (-Real.pi)..(Real.pi / 2), Fp s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcontFp.intervalIntegrable _ _) (hcontFp.intervalIntegrable _ _)).symm
    have hp : ∫ t in (-Real.pi)..Real.pi, Fp t = ∫ s in (-3 * Real.pi / 2)..(Real.pi / 2), Fp s := by
      rw [hsp1, hsh_tail, add_comm, ← hsp2]
    change ∫ t in (-Real.pi)..Real.pi, Fp t = _
    rw [hp]
    have hcomp := intervalIntegral.integral_comp_sub_right Fp (Real.pi / 2)
      (a := -Real.pi) (b := Real.pi)
    rw [show -Real.pi - Real.pi / 2 = -3 * Real.pi / 2 by ring,
      show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp [Fp]
    rw [Real.cos_sub_pi_div_two]
    have he : Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * ((u - Real.pi / 2 : ℝ) : ℂ)) =
        (d : ℂ) * ((Real.pi / 2 : ℂ) * Complex.I) +
          Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ)) := by
      push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_div_two_mul_I]
  -- Fold `[-π, π]` onto `[0, π]` to get `2 ∫_0^π cos(x sin u - d u) du`.
  have hfold : ∫ u in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ))) =
      2 * ((∫ u in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin u - (d : ℝ) * u) : ℝ) : ℂ) := by
    have hsplit : ∫ u in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ))) =
        (∫ u in (-Real.pi)..(0 : ℝ),
          Complex.exp (Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ)))) +
        (∫ u in (0 : ℝ)..Real.pi,
          Complex.exp (Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ)))) := by
      have ha : IntervalIntegrable
          (fun u : ℝ => Complex.exp (Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ))))
          volume (-Real.pi) 0 := (by fun_prop : Continuous _).intervalIntegrable _ _
      have hb : IntervalIntegrable
          (fun u : ℝ => Complex.exp (Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ))))
          volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
      exact (intervalIntegral.integral_add_adjacent_intervals ha hb).symm
    have hneg := intervalIntegral.integral_comp_neg
      (fun u : ℝ => Complex.exp (Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ))))
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero] at hneg
    rw [hsplit, ← hneg, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Real.sin_neg, Complex.ofReal_neg, mul_neg]
    have ha : Complex.I * (-((x : ℂ) * (Real.sin u : ℂ)) - -((d : ℂ) * (u : ℂ))) =
        -(Complex.I * (((x * Real.sin u - (d : ℝ) * u : ℝ) : ℂ))) := by push_cast; ring
    have hb : Complex.I * ((x : ℂ) * (Real.sin u : ℂ) - (d : ℂ) * (u : ℂ)) =
        Complex.I * (((x * Real.sin u - (d : ℝ) * u : ℝ) : ℂ)) := by push_cast; ring
    rw [ha, hb, Complex.ofReal_cos, Complex.cos]
    ring_nf
  rw [h1, hshift, hfold]
  push_cast
  ring

/-- On the Stokes line `z = i x`, the nearest-neighbor ratio equals
`i * s * (J_{d+s}(x) / J_d(x))` and is purely imaginary (`Re = 0`) for every `d : ℤ`,
`s ∈ {1, -1}`, and `x : ℝ`. If `J_d(x) = 0`, then `I_d(i x) = i^d J_d(x) = 0`.
Both quotients in the identity take the value zero by totalized division. -/
theorem besselIC_ratio_pure_imag (d : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    besselIC (d + s) (Complex.I * (x : ℂ)) / besselIC d (Complex.I * (x : ℂ)) =
      Complex.I * (s : ℂ) * ((besselJ (d + s) x / besselJ d x : ℝ) : ℂ) ∧
    (besselIC (d + s) (Complex.I * (x : ℂ)) / besselIC d (Complex.I * (x : ℂ))).re = 0 := by
  have heq : besselIC (d + s) (Complex.I * (x : ℂ)) / besselIC d (Complex.I * (x : ℂ)) =
      Complex.I * (s : ℂ) * ((besselJ (d + s) x / besselJ d x : ℝ) : ℂ) := by
    rw [besselIC_pure_imag (d + s) x, besselIC_pure_imag d x,
      zpow_add₀ Complex.I_ne_zero]
    rw [mul_assoc, mul_div_mul_left _ _ (zpow_ne_zero d Complex.I_ne_zero),
      Complex.ofReal_div]
    rcases hs with rfl | rfl <;> (simp [zpow_neg]; ring)
  refine ⟨heq, ?_⟩
  rw [heq]
  rcases hs with rfl | rfl <;> simp [Complex.mul_re]

/-- Derivative identity `J_d'(x) = (J_{d-1}(x) - J_{d+1}(x)) / 2`. -/
lemma besselJ_hasDerivAt (d : ℤ) (x : ℝ) :
    HasDerivAt (besselJ d) ((besselJ (d - 1) x - besselJ (d + 1) x) / 2) x := by
  unfold besselJ
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => Real.cos (y * Real.sin t - (d : ℝ) * t))
    (F' := fun y t => -Real.sin (y * Real.sin t - (d : ℝ) * t) * Real.sin t)
    (bound := fun _ => (1 : ℝ))
    (s := Set.univ) (a := (0 : ℝ)) (b := Real.pi) (x₀ := x) Filter.univ_mem
    (Eventually.of_forall fun y => (by fun_prop : Continuous _).aestronglyMeasurable)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).aestronglyMeasurable)
    (Eventually.of_forall fun t _ y _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      calc
        |Real.sin (y * Real.sin t - (d : ℝ) * t)| * |Real.sin t|
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
              (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1)
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun t _ y _ => by
      have h1 := ((hasDerivAt_id' y).mul_const (Real.sin t)).sub_const ((d : ℝ) * t)
      convert h1.cos using 1; ring)
  have hsc := h.2.const_mul (Real.pi : ℝ)⁻¹
  convert hsc using 1
  have hcongr : ∫ t in (0 : ℝ)..Real.pi, -Real.sin (x * Real.sin t - (d : ℝ) * t) * Real.sin t =
      (2 : ℝ)⁻¹ * ((∫ t in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin t - ((d - 1 : ℤ) : ℝ) * t)) -
        (∫ t in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin t - ((d + 1 : ℤ) : ℝ) * t))) := by
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    let A : ℝ := x * Real.sin t - (d : ℝ) * t
    have ha : x * Real.sin t - ((d - 1 : ℤ) : ℝ) * t = A + t := by dsimp [A]; push_cast; ring
    have hb : x * Real.sin t - ((d + 1 : ℤ) : ℝ) * t = A - t := by dsimp [A]; push_cast; ring
    rw [ha, hb, Real.cos_add A t, Real.cos_sub A t]
    change -Real.sin A * Real.sin t = _
    ring
  rw [hcongr]; ring

/-- Three-term recurrence `2 d J_d(x) = x (J_{d-1}(x) + J_{d+1}(x))`. -/
lemma besselJ_recurrence (d : ℤ) (x : ℝ) :
    2 * (d : ℝ) * besselJ d x = x * (besselJ (d - 1) x + besselJ (d + 1) x) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun u : ℝ => Real.sin (x * Real.sin u - (d : ℝ) * u))
        ((x / 2) * (Real.cos (x * Real.sin t - ((d - 1 : ℤ) : ℝ) * t) +
          Real.cos (x * Real.sin t - ((d + 1 : ℤ) : ℝ) * t)) -
          (d : ℝ) * Real.cos (x * Real.sin t - (d : ℝ) * t)) t := by
    intro t _
    have h1 := ((Real.hasDerivAt_sin t).const_mul x).sub ((hasDerivAt_id' t).const_mul (d : ℝ))
    convert h1.sin using 1
    let A : ℝ := x * Real.sin t - (d : ℝ) * t
    have ha : x * Real.sin t - ((d - 1 : ℤ) : ℝ) * t = A + t := by dsimp [A]; push_cast; ring
    have hb : x * Real.sin t - ((d + 1 : ℤ) : ℝ) * t = A - t := by dsimp [A]; push_cast; ring
    rw [ha, hb, Real.cos_add A t, Real.cos_sub A t]
    dsimp only [Pi.sub_apply]
    change _ = Real.cos A * _
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hrhs : Real.sin (x * Real.sin Real.pi - (d : ℝ) * Real.pi) -
      Real.sin (x * Real.sin 0 - (d : ℝ) * 0) = 0 := by
    rw [Real.sin_pi, mul_zero, zero_sub, Real.sin_neg, Real.sin_int_mul_pi,
      Real.sin_zero, mul_zero, mul_zero, sub_zero, Real.sin_zero]; ring
  rw [hrhs, intervalIntegral.integral_sub
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)] at hftc
  unfold besselJ
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  linarith

/-- Neighbor-step formula `J_{d+s}(x) = (d/x) J_d(x) - s J_d'(x)` for `x ≠ 0`, `s ∈ {1, -1}`. -/
lemma besselJ_step (d : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) {x : ℝ} (hx : x ≠ 0) :
    besselJ (d + s) x = (d : ℝ) / x * besselJ d x - (s : ℝ) * deriv (besselJ d) x := by
  rw [(besselJ_hasDerivAt d x).deriv]
  have hrec := besselJ_recurrence d x
  rcases hs with rfl | rfl
  · push_cast; field_simp [hx]; linarith
  · have hm : d + (-1 : ℤ) = d - 1 := by omega
    rw [hm]; push_cast; field_simp [hx]; linarith

/-- Bessel's ODE: `x² J_d''(x) + x J_d'(x) + (x² - d²) J_d(x) = 0` for `x ≠ 0`. -/
lemma besselJ_ode (d : ℤ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (besselJ d))
      (((d : ℝ) ^ 2 / x ^ 2 - 1) * besselJ d x - deriv (besselJ d) x / x) x := by
  have hd_eq : deriv (besselJ d) = fun y => (besselJ (d - 1) y - besselJ (d + 1) y) / 2 :=
    funext fun y => (besselJ_hasDerivAt d y).deriv
  rw [hd_eq]
  have hd := ((besselJ_hasDerivAt (d - 1) x).sub (besselJ_hasDerivAt (d + 1) x)).div_const 2
  convert hd using 1
  have h1 := besselJ_step (d - 1) (Or.inl rfl) hx
  have h2 := besselJ_step (d + 1) (Or.inr rfl) hx
  rw [show d - 1 + 1 = d by ring] at h1
  rw [show d + 1 + -1 = d by ring] at h2
  rw [(besselJ_hasDerivAt (d - 1) x).deriv] at h1
  rw [(besselJ_hasDerivAt (d + 1) x).deriv] at h2
  have hrec := besselJ_recurrence d x
  push_cast at h1 h2
  dsimp only
  field_simp [hx] at h1 h2 ⊢
  linear_combination 2 * (d : ℝ) * hrec - x * h1 - x * h2

/-- For every integer order, evaluating the power series at `x = 1` gives a positive argument where `J_d` is nonzero. -/
lemma besselJ_exists_pos_ne_zero (d : ℤ) : ∃ x : ℝ, 0 < x ∧ besselJ d x ≠ 0 := by
  let n : ℕ := d.natAbs
  refine ⟨1, by norm_num, ?_⟩
  have hser := besselIC_eq_besselISer d (Complex.I * (1 : ℂ))
  have hpi_id := besselIC_pure_imag d 1
  simp only [Complex.ofReal_one] at hpi_id
  rw [hpi_id] at hser
  -- Compare `J_d(1)` against the leading `k = 0` term `(1/2)^n / n!`.
  have htail : Summable fun k : ℕ =>
      (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) / (((k + 1).factorial : ℝ) * ((n + (k + 1)).factorial : ℝ)) := by
    rw [summable_nat_add_iff (f := fun k : ℕ =>
      (1 / 2 : ℝ) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))) 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((Real.summable_pow_div_factorial ((1 / 2 : ℝ) ^ 2)).mul_left ((1 / 2 : ℝ) ^ n / (n.factorial : ℝ)))
    have hnf : (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
    have hpos1 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hpos2 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    calc
      (1 / 2 : ℝ) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))
          ≤ (1 / 2 : ℝ) ^ (n + 2 * k) / ((k.factorial : ℝ) * (n.factorial : ℝ)) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left hnf hpos1.le
      _ = (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) * (((1 / 2 : ℝ) ^ 2) ^ k / (k.factorial : ℝ)) := by
            rw [pow_add, pow_mul]; ring
  have hbound : ∑' k : ℕ,
      (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) / (((k + 1).factorial : ℝ) * ((n + (k + 1)).factorial : ℝ))
      < (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
    have hle : ∑' k : ℕ,
        (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) / (((k + 1).factorial : ℝ) * ((n + (k + 1)).factorial : ℝ)) ≤
        ((1 / 2 : ℝ) ^ n / (n.factorial : ℝ)) * (1 / 4 : ℝ) *
          ∑' k : ℕ, (1 / 4 : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [← tsum_mul_left]
      refine htail.tsum_le_tsum (fun k => ?_)
        ((Real.summable_pow_div_factorial (1 / 4 : ℝ)).mul_left _)
      have hnf : (n.factorial : ℝ) ≤ ((n + (k + 1)).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right n (k + 1))
      have hkf : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have hposn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hposk : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      calc
        (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) / (((k + 1).factorial : ℝ) * ((n + (k + 1)).factorial : ℝ))
            ≤ (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) / ((k.factorial : ℝ) * (n.factorial : ℝ)) := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              exact mul_le_mul hkf hnf hposn.le (by positivity)
        _ = (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) * (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k / (k.factorial : ℝ)) := by
              rw [show n + 2 * (k + 1) = n + 2 + 2 * k by ring, pow_add, pow_add, pow_mul]; norm_num; ring
    have hexp_eq : ∑' k : ℕ, (1 / 4 : ℝ) ^ k / (k.factorial : ℝ) = Real.exp (1 / 4) := by
      simpa [Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp (x := (1 / 4 : ℝ))).tsum_eq
    rw [hexp_eq] at hle
    have he4 : Real.exp (1 / 4 : ℝ) < 4 := by
      have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      rw [Real.exp_neg] at hneg
      have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
      have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 3 / 4) hpos).mp hneg
      linarith
    have hlead : (0 : ℝ) < (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) := by
      have := Nat.factorial_pos n; positivity
    nlinarith
  have hcast_id : ((besselJ d 1 : ℝ) : ℂ) =
      Complex.I ^ ((n : ℤ) - d) *
        ∑' k : ℕ, ((-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n + 2 * k) /
          ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) : ℂ) := by
    have hmul : (besselJ d 1 : ℂ) = Complex.I ^ (-d) * besselISer d (Complex.I * 1) := by
      rw [← hser, ← mul_assoc, ← zpow_add₀ Complex.I_ne_zero, neg_add_cancel, zpow_zero, one_mul]
    rw [hmul, besselISer, ← tsum_mul_left]
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hpow : (Complex.I * 1 / 2) ^ (n + 2 * k) =
        Complex.I ^ n * (-1 : ℂ) ^ k * ((1 / 2 : ℝ) ^ (n + 2 * k) : ℂ) := by
      rw [mul_one, div_eq_mul_inv, mul_pow, pow_add, pow_mul, Complex.I_sq]
      push_cast; ring
    rw [hpow, show (n : ℤ) - d = -d + (n : ℤ) by ring, zpow_add₀ Complex.I_ne_zero, zpow_natCast]
    dsimp [n]; push_cast; ring
  have hnorm_eq : |besselJ d 1| =
      |∑' k : ℕ, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n + 2 * k) /
        ((k.factorial : ℝ) * ((n + k).factorial : ℝ))| := by
    have h1 := congrArg norm hcast_id
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_zpow, Complex.norm_I, one_zpow,
      one_mul] at h1
    have hreal : (∑' k : ℕ, ((-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n + 2 * k) /
          ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) : ℂ)) =
        ((∑' k : ℕ, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n + 2 * k) /
          ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => by push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  intro hzero
  rw [hzero, abs_zero] at hnorm_eq
  have hsz := abs_eq_zero.mp hnorm_eq.symm
  have hs_all : Summable fun k : ℕ => (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (n + 2 * k) /
      ((k.factorial : ℝ) * ((n + k).factorial : ℝ)) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ =>
      (1 / 2 : ℝ) ^ (n + 2 * k) / ((k.factorial : ℝ) * ((n + k).factorial : ℝ))) ?_ ?_
    · exact (summable_nat_add_iff 1).mp htail
    · intro k
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  rw [hs_all.tsum_eq_zero_add] at hsz
  simp only [pow_zero, one_mul, mul_zero, add_zero, Nat.factorial_zero, Nat.cast_one] at hsz
  have htail_abs : |∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) /
        (((k + 1).factorial : ℝ) * ((n + (k + 1)).factorial : ℝ))| ≤
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) /
        (((k + 1).factorial : ℝ) * ((n + (k + 1)).factorial : ℝ)) := by
    have hns : Summable fun k : ℕ => ‖(-1 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) /
        (((k + 1).factorial : ℝ) * ((n + (k + 1)).factorial : ℝ))‖ := by
      refine htail.congr fun k => ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    refine (norm_tsum_le_tsum_norm hns).trans_eq ?_
    refine tsum_congr fun k => ?_
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hlt : |(1 / 2 : ℝ) ^ n / (n.factorial : ℝ)| =
      |∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) /
        (((k + 1).factorial : ℝ) * ((n + (k + 1)).factorial : ℝ))| := by
    rw [show (1 / 2 : ℝ) ^ n / (n.factorial : ℝ) =
      -(∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (n + 2 * (k + 1)) /
        (((k + 1).factorial : ℝ) * ((n + (k + 1)).factorial : ℝ))) by linarith, abs_neg]
  rw [abs_of_pos (by have := Nat.factorial_pos n; positivity)] at hlt
  linarith

/-- Uniqueness for Bessel's ODE on `(0, ∞)` via the Lyapunov energy `E = u² + u'²`:
if `J_d x₀ = 0` and `deriv (besselJ d) x₀ = 0` at some `x₀ > 0`, then `J_d x = 0` for all `x > 0`. -/
lemma besselJ_eq_zero_of_double_zero (d : ℤ) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hz : besselJ d x₀ = 0) (hd : deriv (besselJ d) x₀ = 0) :
    ∀ x : ℝ, 0 < x → besselJ d x = 0 := by
  let u : ℝ → ℝ := fun x => Real.sqrt x * besselJ d x
  let u' : ℝ → ℝ := fun x => besselJ d x / (2 * Real.sqrt x) + Real.sqrt x * deriv (besselJ d) x
  let q : ℝ → ℝ := fun x => 1 - ((d : ℝ) ^ 2 - 1 / 4) / x ^ 2
  have hu_deriv : ∀ x : ℝ, 0 < x → HasDerivAt u (u' x) x := by
    intro x hx
    have h := (Real.hasDerivAt_sqrt hx.ne').mul (besselJ_hasDerivAt d x)
    rw [← (besselJ_hasDerivAt d x).deriv] at h
    convert h using 1; dsimp [u']; ring
  have hu'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt u' (-q x * u x) x := by
    intro x hx
    have hsr : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have h1 := ((besselJ_hasDerivAt d x).div
      ((Real.hasDerivAt_sqrt hx.ne').const_mul 2) (by positivity))
    rw [← (besselJ_hasDerivAt d x).deriv] at h1
    have h2 := (Real.hasDerivAt_sqrt hx.ne').mul (besselJ_ode d hx.ne')
    convert h1.add h2 using 1
    dsimp [q, u]
    field_simp [hx.ne', hsr.ne']
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hsq4 : Real.sqrt x ^ 4 = x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
    rw [hsq2, hsq4]
    ring
  intro x hx
  let a : ℝ := min x x₀
  let b : ℝ := max x x₀
  have ha : 0 < a := lt_min hx hx₀
  let M : ℝ := 1 + |(d : ℝ) ^ 2 - 1 / 4| / a ^ 2
  have hM : ∀ t ∈ Set.Icc a b, |1 - q t| ≤ M := by
    intro t ht
    dsimp [q, M]
    rw [show 1 - (1 - ((d : ℝ) ^ 2 - 1 / 4) / t ^ 2) = ((d : ℝ) ^ 2 - 1 / 4) / t ^ 2 by ring,
      abs_div, abs_of_pos (sq_pos_of_pos (lt_of_lt_of_le ha ht.1))]
    have : |(d : ℝ) ^ 2 - 1 / 4| / t ^ 2 ≤ |(d : ℝ) ^ 2 - 1 / 4| / a ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ha)
        (pow_le_pow_left₀ ha.le ht.1 2)
    linarith
  let E : ℝ → ℝ := fun t => u t ^ 2 + u' t ^ 2
  have hE_deriv : ∀ t : ℝ, 0 < t → HasDerivAt E (2 * u t * u' t * (1 - q t)) t := by
    intro t ht
    have h := ((hu_deriv t ht).pow 2).add ((hu'_deriv t ht).pow 2)
    convert h using 1; ring
  have hE0 : E x₀ = 0 := by
    simp [E, u, u', hz, hd]
  have hE_zero : E x = 0 := by
    rcases le_or_gt x₀ x with hle | hlt
    · have hanti : AntitoneOn (fun t => Real.exp (-M * t) * E t) (Set.Icc x₀ x) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ x) ?_ ?_ ?_
        · exact ((by fun_prop : Continuous fun t => Real.exp (-M * t)).continuousOn).mul
            (fun t ht => ((hE_deriv t (lt_of_lt_of_le hx₀ ht.1)).continuousAt).continuousWithinAt)
        · exact fun t ht => (((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id' t).const_mul (-M))).mul
            (hE_deriv t (lt_of_lt_of_le hx₀ (interior_subset ht).1))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hx₀ (interior_subset ht).1
          have htd := (((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id' t).const_mul (-M))).mul
            (hE_deriv t ht_pos)).deriv
          change deriv (fun t => Real.exp (-M * t) * E t) t = _ at htd
          rw [htd]
          have hmem : t ∈ Set.Icc a b := ⟨le_trans (min_le_right x x₀) (interior_subset ht).1,
            le_trans (interior_subset ht).2 (le_max_left x x₀)⟩
          have hbd := hM t hmem
          have h1 : 2 * u t * u' t * (1 - q t) ≤ M * E t := by
            have h2 : |2 * u t * u' t * (1 - q t)| ≤ M * E t := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              calc
                2 * |u t| * |u' t| * |1 - q t| ≤ (u t ^ 2 + u' t ^ 2) * M := by
                  apply mul_le_mul _ hbd (abs_nonneg _) (by positivity)
                  nlinarith [sq_abs (u t), sq_abs (u' t), sq_nonneg (|u t| - |u' t|)]
                _ = M * E t := by dsimp [E]; ring
            exact (abs_le.mp h2).2
          have hexp : 0 < Real.exp (-M * t) := Real.exp_pos _
          dsimp only [Function.comp_def]
          nlinarith
      have hcmp := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      dsimp only at hcmp
      rw [hE0, mul_zero] at hcmp
      have hnonneg : 0 ≤ E x := by dsimp [E]; positivity
      have hexp : 0 < Real.exp (-M * x) := Real.exp_pos _
      nlinarith
    · have hmono : MonotoneOn (fun t => Real.exp (M * t) * E t) (Set.Icc x x₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x x₀) ?_ ?_ ?_
        · exact ((by fun_prop : Continuous fun t => Real.exp (M * t)).continuousOn).mul
            (fun t ht => ((hE_deriv t (lt_of_lt_of_le hx ht.1)).continuousAt).continuousWithinAt)
        · exact fun t ht => (((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id' t).const_mul M)).mul
            (hE_deriv t (lt_of_lt_of_le hx (interior_subset ht).1))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hx (interior_subset ht).1
          have htd := (((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id' t).const_mul M)).mul
            (hE_deriv t ht_pos)).deriv
          change deriv (fun t => Real.exp (M * t) * E t) t = _ at htd
          rw [htd]
          have hmem : t ∈ Set.Icc a b := ⟨le_trans (min_le_left x x₀) (interior_subset ht).1,
            le_trans (interior_subset ht).2 (le_max_right x x₀)⟩
          have hbd := hM t hmem
          have h1 : -(M * E t) ≤ 2 * u t * u' t * (1 - q t) := by
            have h2 : |2 * u t * u' t * (1 - q t)| ≤ M * E t := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              calc
                2 * |u t| * |u' t| * |1 - q t| ≤ (u t ^ 2 + u' t ^ 2) * M := by
                  apply mul_le_mul _ hbd (abs_nonneg _) (by positivity)
                  nlinarith [sq_abs (u t), sq_abs (u' t), sq_nonneg (|u t| - |u' t|)]
                _ = M * E t := by dsimp [E]; ring
            exact (abs_le.mp h2).1
          have hexp : 0 < Real.exp (M * t) := Real.exp_pos _
          dsimp only [Function.comp_def]
          nlinarith
      have hcmp := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
      dsimp only at hcmp
      rw [hE0, mul_zero] at hcmp
      have hnonneg : 0 ≤ E x := by dsimp [E]; positivity
      have hexp : 0 < Real.exp (M * x) := Real.exp_pos _
      nlinarith
  have hu0 : u x = 0 := by nlinarith [show 0 ≤ u x ^ 2 by positivity, show 0 ≤ u' x ^ 2 by positivity]
  exact (mul_eq_zero.mp hu0).resolve_left (Real.sqrt_pos.mpr hx).ne'

/-- Sturm oscillation: for every `a > max (2 * |d|) 0`, `J_d` has a simple zero in
`(a, a + 2π)`. -/
theorem besselJ_exists_simple_zero (d : ℤ) {a : ℝ} (ha : 2 * |(d : ℝ)| < a) :
    ∃ x ∈ Set.Ioo a (a + 2 * Real.pi), besselJ d x = 0 ∧ deriv (besselJ d) x ≠ 0 := by
  have ha_pos : 0 < a := lt_of_le_of_lt (by positivity) ha
  let u : ℝ → ℝ := fun x => Real.sqrt x * besselJ d x
  let u' : ℝ → ℝ := fun x => besselJ d x / (2 * Real.sqrt x) + Real.sqrt x * deriv (besselJ d) x
  let q : ℝ → ℝ := fun x => 1 - ((d : ℝ) ^ 2 - 1 / 4) / x ^ 2
  let v : ℝ → ℝ := fun x => Real.sin ((x - a) / 2)
  have hu_deriv : ∀ x : ℝ, 0 < x → HasDerivAt u (u' x) x := by
    intro x hx
    have h := (Real.hasDerivAt_sqrt hx.ne').mul (besselJ_hasDerivAt d x)
    rw [← (besselJ_hasDerivAt d x).deriv] at h
    convert h using 1; dsimp [u']; ring
  have hu'_deriv : ∀ x : ℝ, 0 < x → HasDerivAt u' (-q x * u x) x := by
    intro x hx
    have hsr : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have h1 := ((besselJ_hasDerivAt d x).div
      ((Real.hasDerivAt_sqrt hx.ne').const_mul 2) (by positivity))
    rw [← (besselJ_hasDerivAt d x).deriv] at h1
    have h2 := (Real.hasDerivAt_sqrt hx.ne').mul (besselJ_ode d hx.ne')
    convert h1.add h2 using 1
    dsimp [q, u]
    field_simp [hx.ne', hsr.ne']
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hsq4 : Real.sqrt x ^ 4 = x ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]
    rw [hsq2, hsq4]
    ring
  have hq_gt : ∀ x ∈ Set.Icc a (a + 2 * Real.pi), 0 < q x - 1 / 4 := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx.1
    have hsq : 4 * (d : ℝ) ^ 2 < x ^ 2 := by
      have h2dx : 2 * |(d : ℝ)| < x := lt_of_lt_of_le ha hx.1
      have hnn : 0 ≤ 2 * |(d : ℝ)| := by positivity
      have hs : (2 * |(d : ℝ)|) ^ 2 < x ^ 2 := by nlinarith
      nlinarith [sq_abs (d : ℝ)]
    dsimp [q]
    have : ((d : ℝ) ^ 2 - 1 / 4) / x ^ 2 < 3 / 4 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hx_pos)]
      nlinarith
    linarith
  have hv_pos : ∀ x ∈ Set.Ioo a (a + 2 * Real.pi), 0 < v x := by
    intro x hx
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hcont_core : ContinuousOn (fun x => (1 / 4 - q x) * u x * v x)
      (Set.Icc a (a + 2 * Real.pi)) := by
    have hqc : ContinuousOn (fun x : ℝ => 1 / 4 - q x) (Set.Icc a (a + 2 * Real.pi)) := by
      refine continuousOn_const.sub (continuousOn_const.sub (continuousOn_const.div
        (continuousOn_id.pow 2) fun x hx => (sq_pos_of_pos (lt_of_lt_of_le ha_pos hx.1)).ne'))
    have huc : ContinuousOn u (Set.Icc a (a + 2 * Real.pi)) :=
      Real.continuous_sqrt.continuousOn.mul
        (fun x _ => (besselJ_hasDerivAt d x).continuousAt.continuousWithinAt)
    have hvc : ContinuousOn v (Set.Icc a (a + 2 * Real.pi)) :=
      (Real.continuous_sin.comp ((continuous_id.sub continuous_const).div_const 2)).continuousOn
    exact (hqc.mul huc).mul hvc
  -- Integrate `d/dx (u' v - u v') = (1/4 - q) u v` over `[a, a + 2π]`.
  have hsturm : (u (a + 2 * Real.pi) + u a) / 2 =
      ∫ x in a..(a + 2 * Real.pi), (1 / 4 - q x) * u x * v x := by
    have hd : ∀ x ∈ Set.uIcc a (a + 2 * Real.pi),
        HasDerivAt (fun t => u' t * v t - u t * (Real.cos ((t - a) / 2) / 2))
          ((1 / 4 - q x) * u x * v x) x := by
      intro x hx
      have hx_pos : 0 < x := by
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
        exact lt_of_lt_of_le ha_pos hx.1
      have hv1 : HasDerivAt v (Real.cos ((x - a) / 2) / 2) x := by
        have := ((hasDerivAt_id' x).sub_const a).div_const 2
        convert this.sin using 1; ring
      have hv2 : HasDerivAt (fun t => Real.cos ((t - a) / 2) / 2) (-v x / 4) x := by
        have := (((hasDerivAt_id' x).sub_const a).div_const 2).cos.div_const 2
        convert this using 1; dsimp [v]; ring
      convert ((hu'_deriv x hx_pos).mul hv1).sub ((hu_deriv x hx_pos).mul hv2) using 1; ring
    have hcont : ContinuousOn (fun x => (1 / 4 - q x) * u x * v x) (Set.uIcc a (a + 2 * Real.pi)) := by
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      exact hcont_core
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)
    rw [hftc]
    have hv_a : v a = 0 := by simp [v]
    have hv_b : v (a + 2 * Real.pi) = 0 := by
      dsimp [v]
      rw [show (a + 2 * Real.pi - a) / 2 = Real.pi by ring, Real.sin_pi]
    have hc_a : Real.cos ((a - a) / 2) = 1 := by simp
    have hc_b : Real.cos ((a + 2 * Real.pi - a) / 2) = -1 := by
      rw [show (a + 2 * Real.pi - a) / 2 = Real.pi by ring, Real.cos_pi]
    rw [hv_a, hv_b, hc_a, hc_b]; ring
  -- `u` cannot stay nonnegative or nonpositive on `(a, a + 2π)`.
  have hnot_nn : ¬ ∀ x ∈ Set.Icc a (a + 2 * Real.pi), 0 ≤ u x := by
    intro hnn
    have hlhs : 0 ≤ (u (a + 2 * Real.pi) + u a) / 2 :=
      div_nonneg (add_nonneg (hnn _ ⟨by linarith [Real.pi_pos], le_rfl⟩)
        (hnn _ ⟨le_rfl, by linarith [Real.pi_pos]⟩)) (by norm_num)
    have hrhs_le : ∀ x ∈ Set.Icc a (a + 2 * Real.pi), (1 / 4 - q x) * u x * v x ≤ 0 := by
      intro x hx
      have h1 : 1 / 4 - q x < 0 := by linarith [hq_gt x hx]
      have h2 : 0 ≤ v x := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hx.1]) (by linarith [hx.2])
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1.le (hnn x hx)) h2
    obtain ⟨w, hw, hJw⟩ := besselJ_exists_pos_ne_zero d
    have hsome_pos : ∃ x ∈ Set.Ioo a (a + 2 * Real.pi), 0 < u x := by
      by_contra hno
      have hno' : ∀ x ∈ Set.Ioo a (a + 2 * Real.pi), u x ≤ 0 := by
        intro x hx; by_contra hlt; push Not at hlt; exact hno ⟨x, hx, hlt⟩
      have hmid_zero : ∀ x ∈ Set.Ioo a (a + 2 * Real.pi), besselJ d x = 0 := by
        intro x hx
        have hu0 : u x = 0 := le_antisymm (hno' x hx) (hnn x ⟨hx.1.le, hx.2.le⟩)
        exact (mul_eq_zero.mp hu0).resolve_left (Real.sqrt_pos.mpr (lt_of_lt_of_le ha_pos hx.1.le)).ne'
      let m := a + Real.pi
      have hm_mem : m ∈ Set.Ioo a (a + 2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hm_ev : besselJ d =ᶠ[𝓝 m] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm_mem) hmid_zero
      have hdm : deriv (besselJ d) m = 0 := by
        rw [hm_ev.deriv_eq]; simp
      exact hJw (besselJ_eq_zero_of_double_zero d (lt_of_lt_of_le ha_pos hm_mem.1.le)
        (hmid_zero m hm_mem) hdm w hw)
    obtain ⟨x₁, hx₁, hux₁⟩ := hsome_pos
    have hpos_int : 0 < ∫ x in a..(a + 2 * Real.pi), -((1 / 4 - q x) * u x * v x) := by
      exact intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hcont_core.neg
        (fun x hx => neg_nonneg.mpr (hrhs_le x ⟨hx.1.le, hx.2⟩))
        ⟨x₁, ⟨hx₁.1.le, hx₁.2.le⟩, by
          have h1 : 1 / 4 - q x₁ < 0 := by linarith [hq_gt x₁ ⟨hx₁.1.le, hx₁.2.le⟩]
          have h2 : 0 < v x₁ := hv_pos x₁ hx₁
          have h3 : 0 < -(1 / 4 - q x₁) * u x₁ * v x₁ :=
            mul_pos (mul_pos (neg_pos.mpr h1) hux₁) h2
          linarith⟩
    rw [intervalIntegral.integral_neg] at hpos_int
    linarith
  have hnot_np : ¬ ∀ x ∈ Set.Icc a (a + 2 * Real.pi), u x ≤ 0 := by
    intro hnp
    have hlhs : (u (a + 2 * Real.pi) + u a) / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (add_nonpos (hnp _ ⟨by linarith [Real.pi_pos], le_rfl⟩)
        (hnp _ ⟨le_rfl, by linarith [Real.pi_pos]⟩)) (by norm_num)
    have hrhs_ge : ∀ x ∈ Set.Icc a (a + 2 * Real.pi), 0 ≤ (1 / 4 - q x) * u x * v x := by
      intro x hx
      have h1 : 1 / 4 - q x < 0 := by linarith [hq_gt x hx]
      have h2 : 0 ≤ v x := Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [hx.1]) (by linarith [hx.2])
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos h1.le (hnp x hx)) h2
    obtain ⟨w, hw, hJw⟩ := besselJ_exists_pos_ne_zero d
    have hsome_neg : ∃ x ∈ Set.Ioo a (a + 2 * Real.pi), u x < 0 := by
      by_contra hno
      have hno' : ∀ x ∈ Set.Ioo a (a + 2 * Real.pi), 0 ≤ u x := by
        intro x hx; by_contra hlt; push Not at hlt; exact hno ⟨x, hx, hlt⟩
      have hmid_zero : ∀ x ∈ Set.Ioo a (a + 2 * Real.pi), besselJ d x = 0 := by
        intro x hx
        have hu0 : u x = 0 := le_antisymm (hnp x ⟨hx.1.le, hx.2.le⟩) (hno' x hx)
        exact (mul_eq_zero.mp hu0).resolve_left (Real.sqrt_pos.mpr (lt_of_lt_of_le ha_pos hx.1.le)).ne'
      let m := a + Real.pi
      have hm_mem : m ∈ Set.Ioo a (a + 2 * Real.pi) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hm_ev : besselJ d =ᶠ[𝓝 m] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm_mem) hmid_zero
      have hdm : deriv (besselJ d) m = 0 := by rw [hm_ev.deriv_eq]; simp
      exact hJw (besselJ_eq_zero_of_double_zero d (lt_of_lt_of_le ha_pos hm_mem.1.le)
        (hmid_zero m hm_mem) hdm w hw)
    obtain ⟨x₁, hx₁, hux₁⟩ := hsome_neg
    have hpos_int : 0 < ∫ x in a..(a + 2 * Real.pi), (1 / 4 - q x) * u x * v x := by
      exact intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hcont_core
        (fun x hx => hrhs_ge x ⟨hx.1.le, hx.2⟩)
        ⟨x₁, ⟨hx₁.1.le, hx₁.2.le⟩, by
          have h1 : 1 / 4 - q x₁ < 0 := by linarith [hq_gt x₁ ⟨hx₁.1.le, hx₁.2.le⟩]
          have h2 : 0 < v x₁ := hv_pos x₁ hx₁
          exact mul_pos (mul_pos_of_neg_of_neg h1 hux₁) h2⟩
    linarith
  push Not at hnot_nn hnot_np
  obtain ⟨xneg, hxneg_mem, huxneg⟩ := hnot_nn
  obtain ⟨xpos, hxpos_mem, huxpos⟩ := hnot_np
  have hu_cont : ContinuousOn u (Set.Icc a (a + 2 * Real.pi)) :=
    Real.continuous_sqrt.continuousOn.mul
      (fun x _ => (besselJ_hasDerivAt d x).continuousAt.continuousWithinAt)
  -- Apply IVT between `xneg` and `xpos` (whichever is smaller); if a zero lands at an endpoint,
  -- shift strictly inside via `besselJ_exists_simple_zero` on `a + ε`? Actually `xneg` and `xpos`
  -- satisfy `u xneg < 0 < u xpos`, so IVT yields `x₀` strictly between `xneg` and `xpos`!
  have hzero : ∃ x₀ ∈ Set.Ioo a (a + 2 * Real.pi), u x₀ = 0 := by
    rcases lt_or_gt_of_ne (show xneg ≠ xpos by intro h; rw [h] at huxneg; linarith) with hlt | hgt
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (u xneg) (u xpos) := ⟨huxneg.le, huxpos.le⟩
      obtain ⟨x₀, hx₀, hux₀⟩ := intermediate_value_Icc hlt.le
        (hu_cont.mono (Set.Icc_subset_Icc hxneg_mem.1 hxpos_mem.2)) h0_mem
      have hne1 : x₀ ≠ xneg := by intro h; rw [h] at hux₀; linarith
      have hne2 : x₀ ≠ xpos := by intro h; rw [h] at hux₀; linarith
      exact ⟨x₀, ⟨lt_of_le_of_lt hxneg_mem.1 (lt_of_le_of_ne hx₀.1 hne1.symm),
        lt_of_lt_of_le (lt_of_le_of_ne hx₀.2 hne2) hxpos_mem.2⟩, hux₀⟩
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (u xneg) (u xpos) := ⟨huxneg.le, huxpos.le⟩
      obtain ⟨x₀, hx₀, hux₀⟩ := intermediate_value_Icc' hgt.le
        (hu_cont.mono (Set.Icc_subset_Icc hxpos_mem.1 hxneg_mem.2)) h0_mem
      have hne1 : x₀ ≠ xpos := by intro h; rw [h] at hux₀; linarith
      have hne2 : x₀ ≠ xneg := by intro h; rw [h] at hux₀; linarith
      exact ⟨x₀, ⟨lt_of_le_of_lt hxpos_mem.1 (lt_of_le_of_ne hx₀.1 hne1.symm),
        lt_of_lt_of_le (lt_of_le_of_ne hx₀.2 hne2) hxneg_mem.2⟩, hux₀⟩
  obtain ⟨x₀, hx₀_mem, hux₀⟩ := hzero
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le ha_pos hx₀_mem.1.le
  have hJ0 : besselJ d x₀ = 0 :=
    (mul_eq_zero.mp hux₀).resolve_left (Real.sqrt_pos.mpr hx₀_pos).ne'
  refine ⟨x₀, hx₀_mem, hJ0, fun hd0 => ?_⟩
  obtain ⟨w, hw, hJw⟩ := besselJ_exists_pos_ne_zero d
  exact hJw (besselJ_eq_zero_of_double_zero d hx₀_pos hJ0 hd0 w hw)

/-- Non-existence on the Stokes line `Re z = 0`: for every `d : ℤ`, `s ∈ {1, -1}`,
as `x → +∞` the ratio `I_{d+s}(i x) / I_d(i x)` has neither a finite limit nor an infinite limit
in norm, and `I_{d+s}(-i x) / I_d(-i x)` has no finite limit. -/
theorem besselIC_ratio_stokes_no_limit (d : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (¬ ∃ L : ℂ, Tendsto (fun x : ℝ =>
        besselIC (d + s) (Complex.I * (x : ℂ)) / besselIC d (Complex.I * (x : ℂ)))
      atTop (𝓝 L)) ∧
    (¬ Tendsto (fun x : ℝ =>
        ‖besselIC (d + s) (Complex.I * (x : ℂ)) / besselIC d (Complex.I * (x : ℂ))‖)
      atTop atTop) ∧
    (¬ ∃ L : ℂ, Tendsto (fun x : ℝ =>
        besselIC (d + s) (-Complex.I * (x : ℂ)) / besselIC d (-Complex.I * (x : ℂ)))
      atTop (𝓝 L)) := by
  -- Near any simple zero `x₀ > 0` of `J_d`, `‖ratio‖` blows up arbitrarily large.
  have hlarge : ∀ (R M : ℝ), ∃ x : ℝ, R < x ∧
      M < ‖besselIC (d + s) (Complex.I * (x : ℂ)) / besselIC d (Complex.I * (x : ℂ))‖ := by
    intro R M
    let a : ℝ := max R (2 * |(d : ℝ)|) + 1
    obtain ⟨x₀, hx₀_mem, hJ0, hJd0⟩ := besselJ_exists_simple_zero d
      (a := a) (by dsimp [a]; linarith [le_max_right R (2 * |(d : ℝ)|)])
    have hx₀_pos : 0 < x₀ := by
      have ha_pos : 0 < a := by
        dsimp [a]
        linarith [le_max_right R (2 * |(d : ℝ)|), abs_nonneg (d : ℝ)]
      exact lt_trans ha_pos hx₀_mem.1
    have hx₀_gt : R < x₀ := by dsimp [a] at hx₀_mem; linarith [le_max_left R (2 * |(d : ℝ)|), hx₀_mem.1]
    have hnum_ne : besselJ (d + s) x₀ ≠ 0 := by
      rw [besselJ_step d hs hx₀_pos.ne', hJ0, mul_zero, zero_sub]
      rcases hs with rfl | rfl <;> simpa using hJd0
    have hcont_num : ContinuousAt (fun x => |besselJ (d + s) x|) x₀ :=
      continuous_abs.continuousAt.comp (besselJ_hasDerivAt (d + s) x₀).continuousAt
    have hcont_den : ContinuousAt (fun x => |besselJ d x|) x₀ :=
      continuous_abs.continuousAt.comp (besselJ_hasDerivAt d x₀).continuousAt
    have hB : 0 < |besselJ (d + s) x₀| / 2 := by positivity
    let K : ℝ := max M 0 + 1
    have hev1 : ∀ᶠ x in 𝓝[≠] x₀, |besselJ (d + s) x₀| / 2 < |besselJ (d + s) x| :=
      (hcont_num.eventually (Ioi_mem_nhds (by linarith [abs_pos.mpr hnum_ne]))).filter_mono
        nhdsWithin_le_nhds
    have hev2 : ∀ᶠ x in 𝓝[≠] x₀, |besselJ d x| < (|besselJ (d + s) x₀| / 2) / K := by
      have h0 : |besselJ d x₀| = 0 := by simp [hJ0]
      exact (hcont_den.eventually (Iio_mem_nhds (by dsimp only; rw [h0]; positivity))).filter_mono
        nhdsWithin_le_nhds
    have hev3 : ∀ᶠ x in 𝓝[≠] x₀, besselJ d x ≠ 0 := by
      have hsl : Tendsto (fun x => (besselJ d x - besselJ d x₀) / (x - x₀)) (𝓝[≠] x₀)
          (𝓝 (deriv (besselJ d) x₀)) := by
        have h1 := (besselJ_hasDerivAt d x₀).tendsto_slope
        rw [← (besselJ_hasDerivAt d x₀).deriv] at h1
        exact h1.congr fun x => by rw [slope_def_field]
      filter_upwards [hsl.eventually_ne hJd0, self_mem_nhdsWithin] with x hx hne hzero
      rw [hzero, hJ0, sub_self, zero_div] at hx
      exact hx rfl
    have hev4 : ∀ᶠ x in 𝓝[≠] x₀, R < x := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (show x₀ ∈ Set.Ioi R from hx₀_gt))] with x hx
      exact hx
    have hev_all := hev1.and (hev2.and (hev3.and hev4))
    obtain ⟨x, hx1, hx2, hx3, hx4⟩ := hev_all.exists
    refine ⟨x, hx4, ?_⟩
    have hnorm : ‖besselIC (d + s) (Complex.I * (x : ℂ)) / besselIC d (Complex.I * (x : ℂ))‖ =
        |besselJ (d + s) x| / |besselJ d x| := by
      rw [(besselIC_ratio_pure_imag d hs x).1, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_div]
      rcases hs with rfl | rfl <;> simp
    rw [hnorm]
    have hden_pos : 0 < |besselJ d x| := abs_pos.mpr hx3
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hgt_K : K < |besselJ (d + s) x| / |besselJ d x| := by
      rw [lt_div_iff₀ hden_pos]
      have : K * |besselJ d x| < |besselJ (d + s) x₀| / 2 := by
        have := (lt_div_iff₀ hK_pos).mp hx2
        linarith
      linarith
    linarith [le_max_left M 0]
  -- At zeros of `J_{d+s}`, the ratio vanishes identically.
  have hzero_pt : ∀ R : ℝ, ∃ y : ℝ, R < y ∧
      besselIC (d + s) (Complex.I * (y : ℂ)) / besselIC d (Complex.I * (y : ℂ)) = 0 := by
    intro R
    let a : ℝ := max R (2 * |((d + s : ℤ) : ℝ)|) + 1
    obtain ⟨y, hy_mem, hJy, _⟩ := besselJ_exists_simple_zero (d + s)
      (a := a) (by dsimp [a]; linarith [le_max_right R (2 * |((d + s : ℤ) : ℝ)|)])
    refine ⟨y, by dsimp [a] at hy_mem; linarith [le_max_left R (2 * |((d + s : ℤ) : ℝ)|), hy_mem.1], ?_⟩
    rw [(besselIC_ratio_pure_imag d hs y).1, hJy, zero_div, Complex.ofReal_zero, mul_zero]
  have hno_fin : ¬ ∃ L : ℂ, Tendsto (fun x : ℝ =>
      besselIC (d + s) (Complex.I * (x : ℂ)) / besselIC d (Complex.I * (x : ℂ)))
      atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hbn := (Metric.tendsto_atTop.mp (hL.norm)) 1 one_pos
    obtain ⟨R, hR⟩ := hbn
    obtain ⟨x, hxR, hxM⟩ := hlarge R (‖L‖ + 1)
    have hdist := hR x hxR.le
    rw [Real.dist_eq] at hdist
    have := (abs_lt.mp hdist).2
    linarith
  refine ⟨hno_fin, ?_, ?_⟩
  · intro hinf
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hinf.eventually_gt_atTop 1)
    obtain ⟨y, hyR, hy0⟩ := hzero_pt R
    have := hR y hyR.le
    rw [hy0, norm_zero] at this
    linarith
  · rintro ⟨L, hL⟩
    apply hno_fin
    refine ⟨-L, hL.neg.congr fun x => ?_⟩
    rw [show -Complex.I * (x : ℂ) = -(Complex.I * (x : ℂ)) by ring,
      besselIC_ratio_neg d hs, neg_neg]

/-! ### Finite truncated phase sums, Dirichlet-kernel shift, and exact `N = 10` jumps -/

/-- Symmetric Dirichlet-kernel sum `D_N(u) = ∑_{d=-N}^N u^d`. -/
def dirichletSum (N : ℕ) (u : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d

/-- Weighted moment sum `S_k(N, u) = ∑_{d=-N}^N d^k u^d`. -/
def momentSum (k N : ℕ) (u : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (d : ℂ) ^ k * u ^ d

/-- Closed form `(u - 1) * D_N(u) = u^{-N} (u^{2N+1} - 1)` for `u ≠ 0`. -/
lemma mul_dirichletSum (N : ℕ) {u : ℂ} (hu : u ≠ 0) :
    (u - 1) * dirichletSum N u = u ^ (-(N : ℤ)) * (u ^ (2 * N + 1) - 1) := by
  unfold dirichletSum
  have hshift : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d =
      u ^ (-(N : ℤ)) * ∑ j ∈ Finset.range (2 * N + 1), u ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun d : ℤ => (d + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_Icc] at hd
      rw [Finset.mem_range]; omega
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
      dsimp only at heq
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨(j : ℤ) - (N : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro d hd
      rw [Finset.mem_Icc] at hd
      rw [← zpow_natCast u (d + N).toNat, ← zpow_add₀ hu]
      congr 1; omega
  rw [hshift, show (u - 1) * (u ^ (-(N : ℤ)) * ∑ j ∈ Finset.range (2 * N + 1), u ^ j) =
    u ^ (-(N : ℤ)) * ((∑ j ∈ Finset.range (2 * N + 1), u ^ j) * (u - 1)) by ring,
    geom_sum_mul]

/-- Exact zero locus of the Dirichlet kernel for `u ≠ 0`. -/
theorem dirichletSum_eq_zero_iff (N : ℕ) {u : ℂ} (hu : u ≠ 0) :
    dirichletSum N u = 0 ↔ u ^ (2 * N + 1) = 1 ∧ u ≠ 1 := by
  constructor
  · intro hz
    have hm := mul_dirichletSum N hu
    rw [hz, mul_zero] at hm
    have hpow : u ^ (2 * N + 1) = 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hm.symm).resolve_left (zpow_ne_zero _ hu))
    refine ⟨hpow, ?_⟩
    rintro rfl
    unfold dirichletSum at hz
    simp only [one_zpow, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one] at hz
    have hpos : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [hpos] at hz
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _) hz
  · rintro ⟨hpow, hne⟩
    have hm := mul_dirichletSum N hu
    rw [hpow, sub_self, mul_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hne)

/-- Exact `π`-shift relating `w = -e^{iθ}` and `u = e^{iθ}` in the Dirichlet kernel. -/
theorem dirichletSum_neg_exp_eq_shift (N : ℕ) (θ : ℝ) :
    dirichletSum N (-Complex.exp (Complex.I * θ)) =
      dirichletSum N (Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ))) := by
  congr 1
  rw [show Complex.I * ((θ + Real.pi : ℝ) : ℂ) = Complex.I * θ + Real.pi * Complex.I by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- For the primitive cube roots `u = e^{±2πi/3}` (equivalently `-e^{±iπ/3}`), the Dirichlet
kernel vanishes iff `N ≡ 1 [MOD 3]`. -/
theorem dirichletSum_cube_root_eq_zero_iff (N : ℕ) (sgn : Bool) :
    let u := Complex.exp (Complex.I * ((if sgn then 2 * Real.pi / 3 else -2 * Real.pi / 3 : ℝ) : ℂ))
    dirichletSum N u = 0 ↔ N % 3 = 1 := by
  intro u
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu_pow3 : u ^ 3 = 1 := by
    dsimp [u]
    rw [← Complex.exp_natCast_mul]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have : ((3 : ℕ) : ℂ) * (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ)) =
          -(2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
    · simp only [↓reduceIte]
      have : ((3 : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
          2 * Real.pi * Complex.I := by push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I]
  have hu_ne1 : u ≠ 1 := by
    intro h1
    have hre : u.re = Real.cos (if sgn then 2 * Real.pi / 3 else -2 * Real.pi / 3) := by
      dsimp [u]; rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    rw [h1, Complex.one_re] at hre
    have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hre
      rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg, hc] at hre
      linarith
    · simp only [↓reduceIte] at hre
      rw [hc] at hre; linarith
  rw [dirichletSum_eq_zero_iff N hu_ne]
  constructor
  · rintro ⟨hp, _⟩
    have hmod : u ^ ((2 * N + 1) % 3) = 1 := by
      have hdiv := Nat.div_add_mod (2 * N + 1) 3
      rw [← hdiv, pow_add, pow_mul, hu_pow3, one_pow, one_mul] at hp
      exact hp
    have hu2 : u ^ 2 ≠ 1 := by
      intro h2
      have h1 : u = 1 := by
        calc u = u ^ 3 / u ^ 2 := by field_simp [hu_ne]
          _ = 1 := by rw [hu_pow3, h2, div_self one_ne_zero]
      exact hu_ne1 h1
    have hlt := Nat.mod_lt (2 * N + 1) (by norm_num : 0 < 3)
    by_cases h0 : (2 * N + 1) % 3 = 0
    · omega
    · by_cases h1 : (2 * N + 1) % 3 = 1
      · rw [h1, pow_one] at hmod; exact absurd hmod hu_ne1
      · have h2 : (2 * N + 1) % 3 = 2 := by omega
        rw [h2] at hmod; exact absurd hmod hu2
  · intro hN
    refine ⟨?_, hu_ne1⟩
    have h3 : 3 ∣ 2 * N + 1 := by omega
    obtain ⟨k, hk⟩ := h3
    rw [hk, pow_mul, hu_pow3, one_pow]

/-- Exact closed forms for `S_1(N, u)` and `S_2(N, u)` at any root of `D_N(u) = 0`. -/
lemma momentSum_at_root (N : ℕ) {u : ℂ} (hu : u ≠ 0) (hpow : u ^ (2 * N + 1) = 1) (hne : u ≠ 1) :
    momentSum 1 N u = (2 * N + 1 : ℂ) * u ^ (-(N : ℤ)) / (u - 1) ∧
    momentSum 2 N u = -(2 * N + 1 : ℂ) * u ^ (-(N : ℤ)) * (u + 1) / (u - 1) ^ 2 ∧
    momentSum 2 N u ≠ 0 := by
  have hsub_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsum_range1 : (u - 1) * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j =
      (2 * N + 1 : ℂ) := by
    have ht : ∀ m : ℕ, (u - 1) * ∑ j ∈ Finset.range m, (j : ℂ) * u ^ j =
        (m : ℂ) * u ^ m - ∑ j ∈ Finset.range m, u ^ (j + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
        push_cast; ring
    have h1 := ht (2 * N + 1)
    have hgeom : ∑ j ∈ Finset.range (2 * N + 1), u ^ (j + 1) = 0 := by
      rw [show (∑ j ∈ Finset.range (2 * N + 1), u ^ (j + 1)) =
        u * ∑ j ∈ Finset.range (2 * N + 1), u ^ j by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      have hg := geom_sum_mul u (2 * N + 1)
      rw [hpow, sub_self] at hg
      rw [(mul_eq_zero.mp hg).resolve_right hsub_ne, mul_zero]
    rw [hgeom, sub_zero, hpow, mul_one] at h1
    simpa [Nat.cast_add, Nat.cast_mul] using h1
  have hsum_range2 : (u - 1) ^ 2 * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) ^ 2 * u ^ j =
      (2 * N + 1 : ℂ) * ((2 * N + 1 : ℂ) * (u - 1) - 2 * u) := by
    have ht : ∀ m : ℕ, (u - 1) * ∑ j ∈ Finset.range m, (j : ℂ) ^ 2 * u ^ j =
        (m : ℂ) ^ 2 * u ^ m - 2 * ∑ j ∈ Finset.range m, (j : ℂ) * u ^ (j + 1) -
          ∑ j ∈ Finset.range m, u ^ (j + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, Finset.sum_range_succ]
        push_cast; ring
    have h1 := ht (2 * N + 1)
    have hgeom : ∑ j ∈ Finset.range (2 * N + 1), u ^ (j + 1) = 0 := by
      rw [show (∑ j ∈ Finset.range (2 * N + 1), u ^ (j + 1)) =
        u * ∑ j ∈ Finset.range (2 * N + 1), u ^ j by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      have hg := geom_sum_mul u (2 * N + 1)
      rw [hpow, sub_self] at hg
      rw [(mul_eq_zero.mp hg).resolve_right hsub_ne, mul_zero]
    rw [hgeom, sub_zero, hpow, mul_one] at h1
    have h2 : (u - 1) * ((u - 1) * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) ^ 2 * u ^ j) =
        (u - 1) * ((2 * N + 1 : ℂ) ^ 2 -
          2 * u * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j) := by
      rw [h1]
      congr 1
      have hcast : ((2 * N + 1 : ℕ) : ℂ) ^ 2 = (2 * (N : ℂ) + 1) ^ 2 := by push_cast; ring
      rw [hcast]
      congr 1
      rw [show (∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ (j + 1)) =
        u * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      ring
    rw [← mul_assoc, ← sq] at h2
    rw [h2]
    have h3 : (u - 1) * (2 * u * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j) =
        2 * u * (2 * N + 1 : ℂ) := by
      calc _ = 2 * u * ((u - 1) * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j) := by ring
        _ = 2 * u * (2 * N + 1 : ℂ) := by rw [hsum_range1]
    have : (u - 1) * ((2 * N + 1 : ℂ) ^ 2 -
        2 * u * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j) =
      (u - 1) * (2 * N + 1 : ℂ) ^ 2 - 2 * u * (2 * N + 1 : ℂ) := by
      rw [mul_sub, h3]
    rw [this]
    -- Wait: check `-2u` vs `-(u+1)` — `S_2 = (u-1)^{-2} [(2N+1)^2(u-1) - 2u(2N+1)] - 2N S_1 + N^2 S_0`!
    ring
  have hS0 : dirichletSum N u = 0 := (dirichletSum_eq_zero_iff N hu).mpr ⟨hpow, hne⟩
  have hshift1 : momentSum 1 N u = u ^ (-(N : ℤ)) *
      ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j := by
    have h1 : momentSum 1 N u = u ^ (-(N : ℤ)) *
        ∑ j ∈ Finset.range (2 * N + 1), ((j : ℂ) - (N : ℂ)) * u ^ j := by
      unfold momentSum
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun d : ℤ => (d + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
      · intro d₁ hd₁ d₂ hd₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂; dsimp only at heq; omega
      · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨(j : ℤ) - (N : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro d hd; rw [Finset.mem_Icc] at hd
        have hd_eq : ((d + (N : ℤ)).toNat : ℂ) - (N : ℂ) = (d : ℂ) := by
          have : ((d + (N : ℤ)).toNat : ℤ) - (N : ℤ) = d := by omega
          exact_mod_cast this
        rw [pow_one, hd_eq, ← mul_assoc, mul_comm (u ^ (-(N : ℤ))) (d : ℂ), mul_assoc,
          ← zpow_natCast u (d + N).toNat, ← zpow_add₀ hu]
        congr 2; omega
    have hsum0 : ∑ j ∈ Finset.range (2 * N + 1), u ^ j = 0 := by
      have hg := geom_sum_mul u (2 * N + 1)
      rw [hpow, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right hsub_ne
    rw [h1]
    congr 1
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum0, mul_zero, sub_zero]
  have hS1 : momentSum 1 N u = (2 * N + 1 : ℂ) * u ^ (-(N : ℤ)) / (u - 1) := by
    rw [eq_div_iff hsub_ne, hshift1]
    calc _ = u ^ (-(N : ℤ)) * ((u - 1) * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j) := by ring
      _ = u ^ (-(N : ℤ)) * (2 * N + 1 : ℂ) := by rw [hsum_range1]
      _ = (2 * N + 1 : ℂ) * u ^ (-(N : ℤ)) := by ring
  have hS2 : momentSum 2 N u = -(2 * N + 1 : ℂ) * u ^ (-(N : ℤ)) * (u + 1) / (u - 1) ^ 2 := by
    have hshift2 : momentSum 2 N u = u ^ (-(N : ℤ)) *
        ∑ j ∈ Finset.range (2 * N + 1), ((j : ℂ) - (N : ℂ)) ^ 2 * u ^ j := by
      unfold momentSum
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun d : ℤ => (d + (N : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro d hd; rw [Finset.mem_Icc] at hd; rw [Finset.mem_range]; omega
      · intro d₁ hd₁ d₂ hd₂ heq; rw [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂; dsimp only at heq; omega
      · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨(j : ℤ) - (N : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro d hd; rw [Finset.mem_Icc] at hd
        have hd_eq : ((d + (N : ℤ)).toNat : ℂ) - (N : ℂ) = (d : ℂ) := by
          have : ((d + (N : ℤ)).toNat : ℤ) - (N : ℤ) = d := by omega
          exact_mod_cast this
        rw [hd_eq, ← mul_assoc, mul_comm (u ^ (-(N : ℤ))) ((d : ℂ) ^ 2), mul_assoc,
          ← zpow_natCast u (d + N).toNat, ← zpow_add₀ hu]
        congr 2; omega
    have hsum0 : ∑ j ∈ Finset.range (2 * N + 1), u ^ j = 0 := by
      have hg := geom_sum_mul u (2 * N + 1)
      rw [hpow, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right hsub_ne
    have hexp : ∑ j ∈ Finset.range (2 * N + 1), ((j : ℂ) - (N : ℂ)) ^ 2 * u ^ j =
        (∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) ^ 2 * u ^ j) -
        2 * (N : ℂ) * (∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j) := by
      have hcongr : ∀ j : ℕ, ((j : ℂ) - (N : ℂ)) ^ 2 * u ^ j =
          (j : ℂ) ^ 2 * u ^ j - 2 * (N : ℂ) * ((j : ℂ) * u ^ j) + (N : ℂ) ^ 2 * u ^ j := by
        intro j; ring
      simp_rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum0, mul_zero, add_zero]
    rw [eq_div_iff (pow_ne_zero 2 hsub_ne), hshift2, hexp]
    have h_alg : (u - 1) ^ 2 * ((∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) ^ 2 * u ^ j) -
        2 * (N : ℂ) * (∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j)) =
        -(2 * N + 1 : ℂ) * (u + 1) := by
      rw [mul_sub, hsum_range2, show (u - 1) ^ 2 *
        (2 * (N : ℂ) * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j) =
        2 * (N : ℂ) * (u - 1) * ((u - 1) * ∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j) by ring,
        hsum_range1]
      ring
    calc _ = u ^ (-(N : ℤ)) * ((u - 1) ^ 2 * ((∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) ^ 2 * u ^ j) -
          2 * (N : ℂ) * (∑ j ∈ Finset.range (2 * N + 1), (j : ℂ) * u ^ j))) := by ring
      _ = u ^ (-(N : ℤ)) * (-(2 * N + 1 : ℂ) * (u + 1)) := by rw [h_alg]
      _ = -(2 * N + 1 : ℂ) * u ^ (-(N : ℤ)) * (u + 1) := by ring
  have hup1_ne : u + 1 ≠ 0 := by
    intro h0
    have hm1 : u = -1 := eq_neg_of_add_eq_zero_left h0
    rw [hm1, show (-1 : ℂ) ^ (2 * N + 1) = -1 by
      rw [pow_add, pow_mul]; norm_num] at hpow
    norm_num at hpow
  refine ⟨hS1, hS2, ?_⟩
  rw [hS2]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero (2 * N)))
      (zpow_ne_zero _ hu)) hup1_ne)
    (pow_ne_zero 2 hsub_ne)

/-- Helper: pointwise limit of a finite sum of complex-valued functions. -/
lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℂ) (L : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- First finite truncated ratio `R_1(N, x, θ)` with weight `w = -e^{iθ}`. -/
def truncRatio1 (N : ℕ) (x θ : ℝ) : ℂ :=
  let w := -Complex.exp (Complex.I * θ)
  (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d * (besselI (d + 1) x : ℂ)) /
    (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d * (besselI d x : ℂ))

/-- Second finite truncated difference ratio `R_2(N, x, θ)` with weight `u = e^{iθ}`. -/
def truncRatio2 (N : ℕ) (x θ : ℝ) : ℂ :=
  let u := Complex.exp (Complex.I * θ)
  (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d * ((besselI (d + 1) x - besselI (d - 1) x : ℝ) : ℂ)) /
    (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d * (besselI d x : ℂ))

/-- Exact `x → +∞` limit of `truncRatio1` for fixed `N`: `+1` when `D_N(w) ≠ 0`, and
`1 + 2 S_1(N, w) / S_2(N, w) = (3 - w) / (w + 1)` when `D_N(w) = 0`. -/
theorem truncRatio1_tendsto (N : ℕ) (θ : ℝ) :
    let w := -Complex.exp (Complex.I * θ)
    (dirichletSum N w ≠ 0 → Tendsto (fun x : ℝ => truncRatio1 N x θ) atTop (𝓝 1)) ∧
    (dirichletSum N w = 0 → Tendsto (fun x : ℝ => truncRatio1 N x θ) atTop (𝓝 ((3 - w) / (w + 1)))) := by
  intro w
  have hw_ne : w ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  constructor
  · intro hD
    have hnum : Tendsto (fun x : ℝ =>
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d * ((coeff (d + 1) x / coeff 0 x : ℝ) : ℂ))
        atTop (𝓝 (dirichletSum N w)) := by
      unfold dirichletSum
      refine tendsto_sum_finset (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun d x => w ^ d * ((coeff (d + 1) x / coeff 0 x : ℝ) : ℂ)) (fun d => w ^ d) fun d _ => ?_
      have h := ((Complex.continuous_ofReal.tendsto 1).comp
        (leading (all_corrections (d + 1)))).const_mul (w ^ d)
      rw [Complex.ofReal_one, mul_one] at h
      exact h
    have hden : Tendsto (fun x : ℝ =>
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ))
        atTop (𝓝 (dirichletSum N w)) := by
      unfold dirichletSum
      refine tendsto_sum_finset (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun d x => w ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ)) (fun d => w ^ d) fun d _ => ?_
      have h := ((Complex.continuous_ofReal.tendsto 1).comp
        (leading (all_corrections d))).const_mul (w ^ d)
      rw [Complex.ofReal_one, mul_one] at h
      exact h
    have hdiv := hnum.div hden hD
    rw [div_self hD] at hdiv
    refine hdiv.congr fun x => ?_
    unfold truncRatio1 besselI
    have hc0 : (coeff 0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (coeff_pos x).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hf (k : ℤ) : ((coeff k x / Real.pi : ℝ) : ℂ) =
        ((coeff 0 x : ℂ) / (Real.pi : ℂ)) * ((coeff k x / coeff 0 x : ℝ) : ℂ) := by
      push_cast; field_simp [hc0, hpi]
    dsimp only [Pi.div_apply]
    have hpull (s : ℤ) : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          w ^ d * ((coeff (d + s) x / Real.pi : ℝ) : ℂ) =
        ((coeff 0 x : ℂ) / (Real.pi : ℂ)) *
          ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d * ((coeff (d + s) x / coeff 0 x : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by rw [hf (d + s)]; ring
    have hp1 := hpull 1
    have hp0 := hpull 0
    simp only [add_zero] at hp0
    rw [hp1, hp0, mul_div_mul_left _ _ (div_ne_zero hc0 hpi)]
  · intro hD
    obtain ⟨hpow, hne⟩ := (dirichletSum_eq_zero_iff N hw_ne).mp hD
    obtain ⟨hS1, hS2, hS2_ne⟩ := momentSum_at_root N hw_ne hpow hne
    have hnum : Tendsto (fun x : ℝ =>
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          w ^ d * ((x * (coeff (d + 1) x / coeff 0 x - 1) : ℝ) : ℂ))
        atTop (𝓝 (-(momentSum 2 N w + 2 * momentSum 1 N w) / 2)) := by
      have hsum := tendsto_sum_finset (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun d x => w ^ d * ((x * (coeff (d + 1) x / coeff 0 x - 1) : ℝ) : ℂ))
        (fun d => w ^ d * ((-(((d + 1 : ℤ) : ℝ) ^ 2) / 2 : ℝ) : ℂ)) fun d _ =>
        ((Complex.continuous_ofReal.tendsto _).comp (all_corrections (d + 1))).const_mul (w ^ d)
      convert hsum using 1
      unfold momentSum
      simp only [pow_one]
      have : ∀ d : ℤ, w ^ d * ((-(((d + 1 : ℤ) : ℝ) ^ 2) / 2 : ℝ) : ℂ) =
          -(1 / 2 : ℂ) * ((d : ℂ) ^ 2 * w ^ d + 2 * ((d : ℂ) * w ^ d) + w ^ d) := by
        intro d; push_cast; ring
      simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold dirichletSum at hD
      rw [hD]; ring
    have hden : Tendsto (fun x : ℝ =>
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          w ^ d * ((x * (coeff d x / coeff 0 x - 1) : ℝ) : ℂ))
        atTop (𝓝 (-momentSum 2 N w / 2)) := by
      have hsum := tendsto_sum_finset (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun d x => w ^ d * ((x * (coeff d x / coeff 0 x - 1) : ℝ) : ℂ))
        (fun d => w ^ d * ((-((d : ℝ) ^ 2) / 2 : ℝ) : ℂ)) fun d _ =>
        ((Complex.continuous_ofReal.tendsto _).comp (all_corrections d)).const_mul (w ^ d)
      convert hsum using 1
      unfold momentSum
      have : ∀ d : ℤ, w ^ d * ((-((d : ℝ) ^ 2) / 2 : ℝ) : ℂ) =
          -(1 / 2 : ℂ) * ((d : ℂ) ^ 2 * w ^ d) := by
        intro d; push_cast; ring
      simp_rw [this, ← Finset.mul_sum]; ring
    have hden_ne : -momentSum 2 N w / 2 ≠ 0 := by
      exact div_ne_zero (neg_ne_zero.mpr hS2_ne) (by norm_num)
    have hdiv := hnum.div hden hden_ne
    have hlim_eq : (-(momentSum 2 N w + 2 * momentSum 1 N w) / 2) / (-momentSum 2 N w / 2) =
        (3 - w) / (w + 1) := by
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0), neg_div_neg_eq,
        hS1, hS2]
      have hsub_ne : w - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hup1_ne : w + 1 ≠ 0 := by
        intro h0
        have hm1 : w = -1 := eq_neg_of_add_eq_zero_left h0
        rw [hm1, show (-1 : ℂ) ^ (2 * N + 1) = -1 by rw [pow_add, pow_mul]; norm_num] at hpow
        norm_num at hpow
      have h2N1 : (2 * N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * N)
      have hz_ne : w ^ (-(N : ℤ)) ≠ 0 := zpow_ne_zero _ hw_ne
      field_simp [hsub_ne, hup1_ne, h2N1, hz_ne]
      ring
    rw [hlim_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    unfold truncRatio1 besselI
    have hc0 : (coeff 0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (coeff_pos x).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hshift (k : ℤ) :
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          w ^ d * (((x * (coeff (d + k) x / coeff 0 x - 1) : ℝ) : ℂ)) =
        (x : ℂ) * ((Real.pi : ℂ) / (coeff 0 x : ℂ)) *
          ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d * ((coeff (d + k) x / Real.pi : ℝ) : ℂ) := by
      have hz : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d = 0 := hD
      calc
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            w ^ d * (((x * (coeff (d + k) x / coeff 0 x - 1) : ℝ) : ℂ))
            = (x : ℂ) * (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                w ^ d * ((coeff (d + k) x / coeff 0 x : ℝ) : ℂ)) -
              (x : ℂ) * ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d := by
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun d _ => by push_cast; ring
        _ = (x : ℂ) * ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                w ^ d * ((coeff (d + k) x / coeff 0 x : ℝ) : ℂ) := by rw [hz, mul_zero, sub_zero]
        _ = (x : ℂ) * ((Real.pi : ℂ) / (coeff 0 x : ℂ)) *
              ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), w ^ d * ((coeff (d + k) x / Real.pi : ℝ) : ℂ) := by
                rw [mul_assoc]
                congr 1
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ => by push_cast; field_simp [hc0, hpi]
    have hs1 := hshift 1
    have hs0 := hshift 0
    simp only [add_zero] at hs0
    change (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        w ^ d * (((x * (coeff (d + 1) x / coeff 0 x - 1) : ℝ) : ℂ))) /
      (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        w ^ d * (((x * (coeff d x / coeff 0 x - 1) : ℝ) : ℂ))) = _
    rw [hs1, hs0, mul_div_mul_left _ _ (mul_ne_zero hx_ne (div_ne_zero hpi hc0))]

/-- Exact `x → +∞` limit of `truncRatio2` for fixed `N`: `0` when `D_N(u) ≠ 0`, and
`4 S_1(N, u) / S_2(N, u) = -4 (u - 1) / (u + 1)` when `D_N(u) = 0`. -/
theorem truncRatio2_tendsto (N : ℕ) (θ : ℝ) :
    let u := Complex.exp (Complex.I * θ)
    (dirichletSum N u ≠ 0 → Tendsto (fun x : ℝ => truncRatio2 N x θ) atTop (𝓝 0)) ∧
    (dirichletSum N u = 0 → Tendsto (fun x : ℝ => truncRatio2 N x θ) atTop (𝓝 (-4 * (u - 1) / (u + 1)))) := by
  intro u
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hrec_rw : ∀ (x : ℝ), x ≠ 0 →
      truncRatio2 N x θ =
        (-2 / (x : ℂ)) *
          ((∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (d : ℂ) * u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ)) /
           (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ))) := by
    intro x hx
    unfold truncRatio2 besselI
    have hc0 : (coeff 0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (coeff_pos x).ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hnum_rw : ∀ d : ℤ,
        u ^ d * ((coeff (d + 1) x / Real.pi - coeff (d - 1) x / Real.pi : ℝ) : ℂ) =
        (-2 / (x : ℂ)) * ((coeff 0 x : ℂ) / (Real.pi : ℂ)) *
          ((d : ℂ) * u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ)) := by
      intro d
      have hr : coeff (d + 1) x - coeff (d - 1) x = -2 * (d : ℝ) * coeff d x / x := by
        have h := coeff_recurrence d x
        field_simp [hx]; linarith
      have : ((coeff (d + 1) x / Real.pi - coeff (d - 1) x / Real.pi : ℝ) : ℂ) =
          ((-2 * (d : ℝ) * coeff d x / x / Real.pi : ℝ) : ℂ) := by
        congr 1; rw [← sub_div, hr]
      rw [this]; push_cast; field_simp [hc0, hpi, hx_ne]
    have hden_rw : ∀ d : ℤ,
        u ^ d * ((coeff d x / Real.pi : ℝ) : ℂ) =
        ((coeff 0 x : ℂ) / (Real.pi : ℂ)) * (u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ)) := by
      intro d; push_cast; field_simp [hc0, hpi]
    have hpull_n : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          u ^ d * ((coeff (d + 1) x / Real.pi - coeff (d - 1) x / Real.pi : ℝ) : ℂ) =
        (-2 / (x : ℂ)) * ((coeff 0 x : ℂ) / (Real.pi : ℂ)) *
          ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (d : ℂ) * u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => hnum_rw d
    have hpull_d : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d * ((coeff d x / Real.pi : ℝ) : ℂ) =
        ((coeff 0 x : ℂ) / (Real.pi : ℂ)) *
          ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => hden_rw d
    dsimp only
    rw [hpull_n, hpull_d, mul_assoc (-2 / (x : ℂ)), mul_div_assoc,
      mul_div_mul_left _ _ (div_ne_zero hc0 hpi)]
  constructor
  · intro hD
    have hnum : Tendsto (fun x : ℝ =>
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (d : ℂ) * u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ))
        atTop (𝓝 (momentSum 1 N u)) := by
      unfold momentSum
      refine tendsto_sum_finset (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun d x => (d : ℂ) * u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ))
        (fun d => (d : ℂ) ^ 1 * u ^ d) fun d _ => ?_
      have h := ((Complex.continuous_ofReal.tendsto 1).comp
        (leading (all_corrections d))).const_mul ((d : ℂ) * u ^ d)
      rw [Complex.ofReal_one, mul_one] at h
      simpa only [pow_one, Function.comp_def] using h
    have hden : Tendsto (fun x : ℝ =>
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ))
        atTop (𝓝 (dirichletSum N u)) := by
      unfold dirichletSum
      refine tendsto_sum_finset (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun d x => u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ)) (fun d => u ^ d) fun d _ => ?_
      have h := ((Complex.continuous_ofReal.tendsto 1).comp
        (leading (all_corrections d))).const_mul (u ^ d)
      rwa [Complex.ofReal_one, mul_one] at h
    have hinv : Tendsto (fun x : ℝ => (-2 / (x : ℂ))) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => (-2 * (x⁻¹ : ℝ) : ℝ)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-2)
      have hc := (Complex.continuous_ofReal.tendsto 0).comp this
      simpa [Function.comp_def, div_eq_mul_inv] using hc
    have hprod := hinv.mul (hnum.div hden hD)
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hrec_rw x hx.ne').symm
  · intro hD
    obtain ⟨hpow, hne⟩ := (dirichletSum_eq_zero_iff N hu_ne).mp hD
    obtain ⟨hS1, hS2, hS2_ne⟩ := momentSum_at_root N hu_ne hpow hne
    have hnum : Tendsto (fun x : ℝ =>
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (d : ℂ) * u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ))
        atTop (𝓝 (momentSum 1 N u)) := by
      unfold momentSum
      refine tendsto_sum_finset (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun d x => (d : ℂ) * u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ))
        (fun d => (d : ℂ) ^ 1 * u ^ d) fun d _ => ?_
      have h := ((Complex.continuous_ofReal.tendsto 1).comp
        (leading (all_corrections d))).const_mul ((d : ℂ) * u ^ d)
      rw [Complex.ofReal_one, mul_one] at h
      simpa only [pow_one, Function.comp_def] using h
    have hden : Tendsto (fun x : ℝ =>
        ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          u ^ d * ((x * (coeff d x / coeff 0 x - 1) : ℝ) : ℂ))
        atTop (𝓝 (-momentSum 2 N u / 2)) := by
      have hsum := tendsto_sum_finset (Finset.Icc (-(N : ℤ)) (N : ℤ))
        (fun d x => u ^ d * ((x * (coeff d x / coeff 0 x - 1) : ℝ) : ℂ))
        (fun d => u ^ d * ((-((d : ℝ) ^ 2) / 2 : ℝ) : ℂ)) fun d _ =>
        ((Complex.continuous_ofReal.tendsto _).comp (all_corrections d)).const_mul (u ^ d)
      convert hsum using 1
      unfold momentSum
      have : ∀ d : ℤ, u ^ d * ((-((d : ℝ) ^ 2) / 2 : ℝ) : ℂ) =
          -(1 / 2 : ℂ) * ((d : ℂ) ^ 2 * u ^ d) := by intro d; push_cast; ring
      simp_rw [this, ← Finset.mul_sum]; ring
    have hden_ne : -momentSum 2 N u / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hS2_ne) (by norm_num)
    have hdiv := (hnum.div hden hden_ne).const_mul (-2)
    have hlim_eq : -2 * (momentSum 1 N u / (-momentSum 2 N u / 2)) = -4 * (u - 1) / (u + 1) := by
      rw [hS1, hS2]
      have hsub_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hup1_ne : u + 1 ≠ 0 := by
        intro h0
        have hm1 : u = -1 := eq_neg_of_add_eq_zero_left h0
        rw [hm1, show (-1 : ℂ) ^ (2 * N + 1) = -1 by rw [pow_add, pow_mul]; norm_num] at hpow
        norm_num at hpow
      have h2N1 : (2 * N + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * N)
      have hz_ne : u ^ (-(N : ℤ)) ≠ 0 := zpow_ne_zero _ hu_ne
      field_simp [hsub_ne, hup1_ne, h2N1, hz_ne]
      ring
    rw [hlim_eq] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hrec_rw x hx.ne']
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hden_eq : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        u ^ d * ((x * (coeff d x / coeff 0 x - 1) : ℝ) : ℂ) =
        (x : ℂ) * ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ) := by
      have hz : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d = 0 := hD
      calc
        _ = (x : ℂ) * (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ)) -
            (x : ℂ) * ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), u ^ d := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun d _ => by push_cast; ring
        _ = _ := by rw [hz, mul_zero, sub_zero]
    change -2 * ((∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (d : ℂ) * u ^ d * ((coeff d x / coeff 0 x : ℝ) : ℂ)) /
        (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          u ^ d * ((x * (coeff d x / coeff 0 x - 1) : ℝ) : ℂ))) = _
    rw [hden_eq]; field_simp [hx_ne]

/-- Exact `N = 10` `x → +∞` evaluations at angles whose weights `w = -e^{iθ}` / `u = e^{iθ}`
are primitive cube roots of unity:
`truncRatio1 10 x (π/3) → 1 + 2i√3`, `truncRatio1 10 x (5π/3) → 1 - 2i√3`,
`truncRatio2 10 x (2π/3) → -4i√3`, `truncRatio2 10 x (4π/3) → 4i√3`.
(The finite-`x` fuzz observations `±3.4582i` / `∓6.9164i` approximate `±2i√3 ≈ ±3.4641i`
and `∓4i√3 ≈ ∓6.9282i`.) -/
theorem truncRatio_N10_cube_roots :
    Tendsto (fun x : ℝ => truncRatio1 10 x (Real.pi / 3)) atTop
      (𝓝 (1 + 2 * Complex.I * Real.sqrt 3)) ∧
    Tendsto (fun x : ℝ => truncRatio1 10 x (5 * Real.pi / 3)) atTop
      (𝓝 (1 - 2 * Complex.I * Real.sqrt 3)) ∧
    Tendsto (fun x : ℝ => truncRatio2 10 x (2 * Real.pi / 3)) atTop
      (𝓝 (-4 * Complex.I * Real.sqrt 3)) ∧
    Tendsto (fun x : ℝ => truncRatio2 10 x (4 * Real.pi / 3)) atTop
      (𝓝 (4 * Complex.I * Real.sqrt 3)) := by
  have he_pos : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
      -(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
    have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]; ring
    have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [hc, hs]; push_cast; ring
  have he_neg : Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ)) =
      -(1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℂ) := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
    have hc : Real.cos (-2 * Real.pi / 3) = -1 / 2 := by
      rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs : Real.sin (-2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
      rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hc, hs]; push_cast; ring
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hD_pos : dirichletSum 10 (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) = 0 := by
    simpa using (dirichletSum_cube_root_eq_zero_iff 10 true).mpr rfl
  have hD_neg : dirichletSum 10 (Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ))) = 0 := by
    simpa using (dirichletSum_cube_root_eq_zero_iff 10 false).mpr rfl
  have hw_pi3 : -Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ)) := by
    rw [show -Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / 3 + Real.pi : ℝ) : ℂ)) by
        rw [show Complex.I * ((Real.pi / 3 + Real.pi : ℝ) : ℂ) =
          Complex.I * ((Real.pi / 3 : ℝ) : ℂ) + Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring]
    have : Complex.I * ((Real.pi / 3 + Real.pi : ℝ) : ℂ) =
        Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hw_5pi3 : -Complex.exp (Complex.I * ((5 * Real.pi / 3 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
    rw [show -Complex.exp (Complex.I * ((5 * Real.pi / 3 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((5 * Real.pi / 3 + Real.pi : ℝ) : ℂ)) by
        rw [show Complex.I * ((5 * Real.pi / 3 + Real.pi : ℝ) : ℂ) =
          Complex.I * ((5 * Real.pi / 3 : ℝ) : ℂ) + Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring]
    have : Complex.I * ((5 * Real.pi / 3 + Real.pi : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hu_4pi3 : Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ)) := by
    have : Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ) =
        Complex.I * ((-2 * Real.pi / 3 : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (truncRatio1_tendsto 10 (Real.pi / 3)).2 (by rw [hw_pi3]; exact hD_neg)
    refine h.trans_eq ?_
    rw [hw_pi3, he_neg]
    have hden : (-(1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℂ) + 1) ≠ 0 := by
      intro hz; have := congrArg Complex.re hz; norm_num at this
    congr 1; rw [div_eq_iff hden]
    ring_nf; rw [Complex.I_sq, hsq3]; ring
  · have h := (truncRatio1_tendsto 10 (5 * Real.pi / 3)).2 (by rw [hw_5pi3]; exact hD_pos)
    refine h.trans_eq ?_
    rw [hw_5pi3, he_pos]
    have hden : (-(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ) + 1) ≠ 0 := by
      intro hz; have := congrArg Complex.re hz; norm_num at this
    congr 1; rw [div_eq_iff hden]
    ring_nf; rw [Complex.I_sq, hsq3]; ring
  · have h := (truncRatio2_tendsto 10 (2 * Real.pi / 3)).2 hD_pos
    refine h.trans_eq ?_
    rw [he_pos]
    have hden : (-(1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℂ) + 1) ≠ 0 := by
      intro hz; have := congrArg Complex.re hz; norm_num at this
    congr 1; rw [div_eq_iff hden]
    ring_nf; rw [Complex.I_sq, hsq3]; ring
  · have h := (truncRatio2_tendsto 10 (4 * Real.pi / 3)).2 (by rw [hu_4pi3]; exact hD_neg)
    refine h.trans_eq ?_
    rw [hu_4pi3, he_neg]
    have hden : (-(1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℂ) + 1) ≠ 0 := by
      intro hz; have := congrArg Complex.re hz; norm_num at this
    congr 1; rw [div_eq_iff hden]
    ring_nf; rw [Complex.I_sq, hsq3]; ring

/-! ## Part 3: Minor convention and index checks (`L542`, `L2240`, `L2458`) -/

/-- Minkowski metric `η = diag(1, -1, -1, -1)`. -/
def eta (a b : Fin 4) : ℂ :=
  if a = b then (if a = 0 then 1 else -1) else 0

/-- Abstract Minkowski Clifford + chiral `γ⁵` identities over any unital `ℂ`-algebra `R`. -/
structure MinkowskiGamma (R : Type*) [Ring R] [Algebra ℂ R] where
  g : Fin 4 → R
  anticomm : ∀ a b : Fin 4, g a * g b + g b * g a = (2 * eta a b) • (1 : R)

/-- Chiral matrix `γ⁵ = i γ⁰ γ¹ γ² γ³`. -/
def MinkowskiGamma.g5 {R : Type*} [Ring R] [Algebra ℂ R] (G : MinkowskiGamma R) : R :=
  Complex.I • (G.g 0 * G.g 1 * G.g 2 * G.g 3)

/-- Euclidean continuation `γ_4^E = γ⁰`, `γ_j^E = -i γ^j` (`j = 1, 2, 3`), matching
`CPlimits.tex` `L540`. -/
def MinkowskiGamma.gE {R : Type*} [Ring R] [Algebra ℂ R] (G : MinkowskiGamma R) : Fin 4 → R
  | 0 => -Complex.I • G.g 1
  | 1 => -Complex.I • G.g 2
  | 2 => -Complex.I • G.g 3
  | 3 => G.g 0

/-- Under `CPlimits.tex` `L540` (`γ_4^E = γ⁰`, `γ_j^E = -i γ^j`) and `γ⁵ = i γ⁰ γ¹ γ² γ³`,
`γ_1^E γ_2^E γ_3^E γ_4^E = -γ⁵` (opposite sign to `L542`), while
`γ_4^E γ_1^E γ_2^E γ_3^E = +γ⁵`. -/
theorem gammaE_prod_eq_neg_g5 {R : Type*} [Ring R] [Algebra ℂ R] (G : MinkowskiGamma R) :
    G.gE 0 * G.gE 1 * G.gE 2 * G.gE 3 = -G.g5 ∧
    G.gE 3 * G.gE 0 * G.gE 1 * G.gE 2 = G.g5 := by
  have hanti : ∀ {a b : Fin 4}, a ≠ b → G.g b * G.g a = -(G.g a * G.g b) := by
    intro a b hne
    have h := G.anticomm a b
    simp [eta, hne] at h
    exact eq_neg_of_add_eq_zero_right h
  have hI3 : (-Complex.I) * ((-Complex.I) * (-Complex.I)) = Complex.I := by
    rw [neg_mul_neg, Complex.I_mul_I]; simp
  have hswap : G.g 1 * G.g 2 * G.g 3 * G.g 0 = -(G.g 0 * G.g 1 * G.g 2 * G.g 3) := by
    calc
      G.g 1 * G.g 2 * G.g 3 * G.g 0
          = G.g 1 * G.g 2 * (G.g 3 * G.g 0) := by simp [mul_assoc]
      _ = -(G.g 1 * (G.g 2 * G.g 0) * G.g 3) := by
          rw [hanti (by decide : (0 : Fin 4) ≠ 3)]; simp [mul_assoc]
      _ = G.g 1 * G.g 0 * G.g 2 * G.g 3 := by
          rw [hanti (by decide : (0 : Fin 4) ≠ 2)]; simp [mul_assoc]
      _ = -(G.g 0 * G.g 1 * G.g 2 * G.g 3) := by
          rw [hanti (by decide : (0 : Fin 4) ≠ 1)]; simp [mul_assoc]
  constructor
  · simp only [MinkowskiGamma.gE, MinkowskiGamma.g5, smul_mul_assoc, mul_smul_comm, smul_smul,
      hswap, smul_neg, hI3]
  · simp only [MinkowskiGamma.gE, MinkowskiGamma.g5, smul_mul_assoc, mul_smul_comm, smul_smul, hI3,
      mul_assoc]

/-- `γ⁵` squares to `1` and anticommutes with every `γ^a`. -/
theorem MinkowskiGamma.g5_sq_and_anticomm {R : Type*} [Ring R] [Algebra ℂ R] (G : MinkowskiGamma R) :
    G.g5 * G.g5 = 1 ∧ ∀ a : Fin 4, G.g5 * G.g a = -(G.g a * G.g5) := by
  have hanti : ∀ {a b : Fin 4}, a ≠ b → G.g a * G.g b = -(G.g b * G.g a) := by
    intro a b hne
    have h := G.anticomm a b
    simp [eta, hne] at h
    exact eq_neg_of_add_eq_zero_left h
  have hsq0 : G.g 0 * G.g 0 = 1 := by
    have h := G.anticomm 0 0; simp [eta] at h
    have h2 : (2 : ℂ) • (G.g 0 * G.g 0) = (2 : ℂ) • (1 : R) := by
      rw [two_smul, h]
    exact smul_right_injective R (by norm_num : (2 : ℂ) ≠ 0) h2
  have hsqj (j : Fin 4) (hj : j ≠ 0) : G.g j * G.g j = -1 := by
    have h := G.anticomm j j; simp [eta, hj] at h
    have h2 : (2 : ℂ) • (G.g j * G.g j) = (2 : ℂ) • (-1 : R) := by
      rw [two_smul, h]; simp
    exact smul_right_injective R (by norm_num : (2 : ℂ) ≠ 0) h2
  have hsq_prod : (G.g 0 * G.g 1 * G.g 2 * G.g 3) * (G.g 0 * G.g 1 * G.g 2 * G.g 3) = -1 := by
    have h1 : G.g 0 * G.g 1 * G.g 2 * G.g 3 * G.g 0 = -(G.g 1 * G.g 2 * G.g 3) := by
      rw [show G.g 0 * G.g 1 * G.g 2 * G.g 3 * G.g 0 =
        G.g 0 * G.g 1 * G.g 2 * (G.g 3 * G.g 0) by simp [mul_assoc],
        hanti (by decide : (3 : Fin 4) ≠ 0), mul_neg,
        show G.g 0 * G.g 1 * G.g 2 * (G.g 0 * G.g 3) =
        G.g 0 * G.g 1 * (G.g 2 * G.g 0) * G.g 3 by simp [mul_assoc],
        hanti (by decide : (2 : Fin 4) ≠ 0), mul_neg, neg_mul, neg_neg,
        show G.g 0 * G.g 1 * (G.g 0 * G.g 2) * G.g 3 =
        G.g 0 * (G.g 1 * G.g 0) * G.g 2 * G.g 3 by simp [mul_assoc],
        hanti (by decide : (1 : Fin 4) ≠ 0), mul_neg, neg_mul, neg_mul,
        show G.g 0 * (G.g 0 * G.g 1) * G.g 2 * G.g 3 =
        (G.g 0 * G.g 0) * G.g 1 * G.g 2 * G.g 3 by simp [mul_assoc], hsq0, one_mul]
    have h2 : G.g 1 * G.g 2 * G.g 3 * G.g 1 = -(G.g 2 * G.g 3) := by
      rw [show G.g 1 * G.g 2 * G.g 3 * G.g 1 =
        G.g 1 * G.g 2 * (G.g 3 * G.g 1) by simp [mul_assoc],
        hanti (by decide : (3 : Fin 4) ≠ 1), mul_neg,
        show G.g 1 * G.g 2 * (G.g 1 * G.g 3) =
        G.g 1 * (G.g 2 * G.g 1) * G.g 3 by simp [mul_assoc],
        hanti (by decide : (2 : Fin 4) ≠ 1), mul_neg, neg_mul, neg_neg,
        show G.g 1 * (G.g 1 * G.g 2) * G.g 3 = (G.g 1 * G.g 1) * G.g 2 * G.g 3 by simp [mul_assoc],
        hsqj 1 (by decide), neg_one_mul, neg_mul]
    have h3 : G.g 2 * G.g 3 * G.g 2 = G.g 3 := by
      rw [show G.g 2 * G.g 3 * G.g 2 = G.g 2 * (G.g 3 * G.g 2) by simp [mul_assoc],
        hanti (by decide : (3 : Fin 4) ≠ 2), mul_neg,
        show G.g 2 * (G.g 2 * G.g 3) = (G.g 2 * G.g 2) * G.g 3 by simp [mul_assoc],
        hsqj 2 (by decide), neg_one_mul, neg_neg]
    calc
      G.g 0 * G.g 1 * G.g 2 * G.g 3 * (G.g 0 * G.g 1 * G.g 2 * G.g 3)
          = (G.g 0 * G.g 1 * G.g 2 * G.g 3 * G.g 0) * G.g 1 * G.g 2 * G.g 3 := by simp [mul_assoc]
      _ = -(G.g 1 * G.g 2 * G.g 3 * G.g 1 * G.g 2 * G.g 3) := by rw [h1]; simp [mul_assoc]
      _ = G.g 2 * G.g 3 * G.g 2 * G.g 3 := by rw [h2]; simp [mul_assoc]
      _ = G.g 3 * G.g 3 := by rw [h3]
      _ = -1 := hsqj 3 (by decide)
  constructor
  · unfold MinkowskiGamma.g5
    rw [smul_mul_smul_comm, Complex.I_mul_I, hsq_prod, neg_one_smul, neg_neg]
  · intro a
    unfold MinkowskiGamma.g5
    rw [smul_mul_assoc, mul_smul_comm, ← smul_neg]
    congr 1
    fin_cases a
    · calc
        G.g 0 * G.g 1 * G.g 2 * G.g 3 * G.g 0
            = G.g 0 * G.g 1 * G.g 2 * (G.g 3 * G.g 0) := by simp [mul_assoc]
        _ = -(G.g 0 * G.g 1 * (G.g 2 * G.g 0) * G.g 3) := by
            rw [hanti (by decide : (3 : Fin 4) ≠ 0)]; simp [mul_assoc]
        _ = G.g 0 * (G.g 1 * G.g 0) * G.g 2 * G.g 3 := by
            rw [hanti (by decide : (2 : Fin 4) ≠ 0)]; simp [mul_assoc]
        _ = -(G.g 0 * (G.g 0 * G.g 1 * G.g 2 * G.g 3)) := by
            rw [hanti (by decide : (1 : Fin 4) ≠ 0)]; simp [mul_assoc]
    · calc
        G.g 0 * G.g 1 * G.g 2 * G.g 3 * G.g 1
            = G.g 0 * G.g 1 * G.g 2 * (G.g 3 * G.g 1) := by simp [mul_assoc]
        _ = -(G.g 0 * G.g 1 * (G.g 2 * G.g 1) * G.g 3) := by
            rw [hanti (by decide : (3 : Fin 4) ≠ 1)]; simp [mul_assoc]
        _ = G.g 0 * G.g 1 * G.g 1 * G.g 2 * G.g 3 := by
            rw [hanti (by decide : (2 : Fin 4) ≠ 1)]; simp [mul_assoc]
        _ = -(G.g 1 * (G.g 0 * G.g 1 * G.g 2 * G.g 3)) := by
            have h01 : G.g 0 * G.g 1 = -(G.g 1 * G.g 0) := hanti (by decide : (0 : Fin 4) ≠ 1)
            have hL : G.g 0 * G.g 1 * G.g 1 * G.g 2 * G.g 3 =
                (G.g 0 * G.g 1) * (G.g 1 * G.g 2 * G.g 3) := by simp [mul_assoc]
            rw [hL]
            conv_lhs => rw [h01]
            simp [mul_assoc]
    · calc
        G.g 0 * G.g 1 * G.g 2 * G.g 3 * G.g 2
            = G.g 0 * G.g 1 * G.g 2 * (G.g 3 * G.g 2) := by simp [mul_assoc]
        _ = -(G.g 0 * G.g 1 * G.g 2 * G.g 2 * G.g 3) := by
            rw [hanti (by decide : (3 : Fin 4) ≠ 2)]; simp [mul_assoc]
        _ = G.g 0 * (G.g 2 * G.g 1) * G.g 2 * G.g 3 := by
            have : G.g 1 * G.g 2 = -(G.g 2 * G.g 1) := hanti (by decide : (1 : Fin 4) ≠ 2)
            rw [show G.g 0 * G.g 1 * G.g 2 * G.g 2 * G.g 3 =
              G.g 0 * (G.g 1 * G.g 2) * G.g 2 * G.g 3 by simp [mul_assoc], this]; simp [mul_assoc]
        _ = -(G.g 2 * (G.g 0 * G.g 1 * G.g 2 * G.g 3)) := by
            have : G.g 0 * G.g 2 = -(G.g 2 * G.g 0) := hanti (by decide : (0 : Fin 4) ≠ 2)
            rw [show G.g 0 * (G.g 2 * G.g 1) * G.g 2 * G.g 3 =
              (G.g 0 * G.g 2) * G.g 1 * G.g 2 * G.g 3 by simp [mul_assoc], this]; simp [mul_assoc]
    · calc
        G.g 0 * G.g 1 * G.g 2 * G.g 3 * G.g 3
            = G.g 0 * G.g 1 * (G.g 2 * G.g 3) * G.g 3 := by simp [mul_assoc]
        _ = -(G.g 0 * G.g 1 * G.g 3 * G.g 2 * G.g 3) := by
            rw [hanti (by decide : (2 : Fin 4) ≠ 3)]; simp [mul_assoc]
        _ = G.g 0 * G.g 3 * G.g 1 * G.g 2 * G.g 3 := by
            have : G.g 1 * G.g 3 = -(G.g 3 * G.g 1) := hanti (by decide : (1 : Fin 4) ≠ 3)
            rw [show G.g 0 * G.g 1 * G.g 3 * G.g 2 * G.g 3 =
              G.g 0 * (G.g 1 * G.g 3) * G.g 2 * G.g 3 by simp [mul_assoc], this]; simp [mul_assoc]
        _ = -(G.g 3 * (G.g 0 * G.g 1 * G.g 2 * G.g 3)) := by
            have : G.g 0 * G.g 3 = -(G.g 3 * G.g 0) := hanti (by decide : (0 : Fin 4) ≠ 3)
            rw [this]; simp [mul_assoc]

/-- The three `2×2` Pauli matrices used to construct `weylMat`. -/
def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![0, 1], ![1, 0]]
  | 1 => ![![0, -Complex.I], ![Complex.I, 0]]
  | 2 => ![![1, 0], ![0, -1]]

def weylMat : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | 0 => Matrix.fromBlocks 0 (-Complex.I • 1) (Complex.I • 1) 0
  | 1 => Matrix.fromBlocks 0 (-Complex.I • pauliMat 0) (-Complex.I • pauliMat 0) 0
  | 2 => Matrix.fromBlocks 0 (-Complex.I • pauliMat 1) (-Complex.I • pauliMat 1) 0
  | 3 => Matrix.fromBlocks 0 (-Complex.I • pauliMat 2) (-Complex.I • pauliMat 2) 0

/-- Conjugating the Minkowski matrices from `CPlimits.tex` L478–487 and L540
by `U = diag(I₂, i I₂)` gives `weylMat j = U γ_source^j U†`.
The upper-right block of the time matrix changes from `I₂` to `−i I₂`.
See `weyl_phase` in the follow-up audit `R_F001_97.lean`. -/
def weylGamma : MinkowskiGamma (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) where
  g := weylMat
  anticomm := by
    intro a b
    have hmul (A B : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin 2) :
        (A * B) r c = A r 0 * B 0 c + A r 1 * B 1 c := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hp (j k : Fin 3) : pauliMat j * pauliMat k + pauliMat k * pauliMat j =
        (if j = k then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      fin_cases j <;> fin_cases k <;> ext r c <;> fin_cases r <;> fin_cases c <;>
        (simp only [Matrix.add_apply, Matrix.smul_apply, hmul, Fin.isValue];
         simp [pauliMat, Complex.I_mul_I];
         try norm_num)
    have hsm (j k : Fin 3) :
        (-Complex.I • pauliMat j) * (-Complex.I • pauliMat k) +
          (-Complex.I • pauliMat k) * (-Complex.I • pauliMat j) =
        (if j = k then (-2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, hp j k, smul_smul]
      congr 1
      split_ifs <;> simp [Complex.I_mul_I]
    have h0j (j : Fin 3) :
        (-Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-Complex.I • pauliMat j) +
          (-Complex.I • pauliMat j) * (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, ← add_smul]
      simp [Complex.I_mul_I]
    have hj0 (j : Fin 3) :
        (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-Complex.I • pauliMat j) +
          (-Complex.I • pauliMat j) * (-Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, one_mul, mul_one, ← add_smul]
      simp [Complex.I_mul_I]
    have h00 : (-Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Complex.I • 1) +
        (-Complex.I • 1) * (Complex.I • 1) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [smul_mul_smul_comm, mul_one, ← add_smul]
      simp [Complex.I_mul_I]; norm_num
    have h00' : (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (-Complex.I • 1) +
        (Complex.I • 1) * (-Complex.I • 1) = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [smul_mul_smul_comm, mul_one, ← add_smul]
      simp [Complex.I_mul_I]; norm_num
    fin_cases a <;> fin_cases b <;>
      simp only [weylMat, eta, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        ↓reduceIte, Fin.reduceEq,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, zero_mul, mul_zero, add_zero, zero_add,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, zero_smul, mul_one, mul_neg]
    · rw [h00, h00']
    · rw [h0j 0, hj0 0]; exact Matrix.fromBlocks_zero
    · rw [h0j 1, hj0 1]; exact Matrix.fromBlocks_zero
    · rw [h0j 2, hj0 2]; exact Matrix.fromBlocks_zero
    · rw [add_comm, h0j 0, add_comm, hj0 0]; exact Matrix.fromBlocks_zero
    · have h := hsm 0 0; simp only [↓reduceIte] at h; rw [h]
    · have h := hsm 0 1; simp only [Fin.reduceEq, ↓reduceIte, zero_smul] at h; rw [h]; exact Matrix.fromBlocks_zero
    · have h := hsm 0 2; simp only [Fin.reduceEq, ↓reduceIte, zero_smul] at h; rw [h]; exact Matrix.fromBlocks_zero
    · rw [add_comm, h0j 1, add_comm, hj0 1]; exact Matrix.fromBlocks_zero
    · have h := hsm 1 0; simp only [Fin.reduceEq, ↓reduceIte, zero_smul] at h; rw [h]; exact Matrix.fromBlocks_zero
    · have h := hsm 1 1; simp only [↓reduceIte] at h; rw [h]
    · have h := hsm 1 2; simp only [Fin.reduceEq, ↓reduceIte, zero_smul] at h; rw [h]; exact Matrix.fromBlocks_zero
    · rw [add_comm, h0j 2, add_comm, hj0 2]; exact Matrix.fromBlocks_zero
    · have h := hsm 2 0; simp only [Fin.reduceEq, ↓reduceIte, zero_smul] at h; rw [h]; exact Matrix.fromBlocks_zero
    · have h := hsm 2 1; simp only [Fin.reduceEq, ↓reduceIte, zero_smul] at h; rw [h]; exact Matrix.fromBlocks_zero
    · have h := hsm 2 2; simp only [↓reduceIte] at h; rw [h]

/-- In the rephased Weyl basis of `weylGamma`, `γ⁵ = diag(-I₂, I₂)` and
`γ_1^E γ_2^E γ_3^E γ_4^E = -γ⁵ ≠ γ⁵` (while `γ_4^E γ_1^E γ_2^E γ_3^E = +γ⁵` follows from
`gammaE_prod_eq_neg_g5 weylGamma`). -/
theorem weyl_gammaE_sign_witness :
    weylGamma.g5 = Matrix.fromBlocks (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 1 ∧
    weylGamma.gE 0 * weylGamma.gE 1 * weylGamma.gE 2 * weylGamma.gE 3 = -weylGamma.g5 ∧
    weylGamma.gE 0 * weylGamma.gE 1 * weylGamma.gE 2 * weylGamma.gE 3 ≠ weylGamma.g5 := by
  have hmul (A B : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin 2) :
      (A * B) r c = A r 0 * B 0 c + A r 1 * B 1 c := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hg5 : weylGamma.g5 = Matrix.fromBlocks (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 1 := by
    have h01 : weylGamma.g 0 * weylGamma.g 1 =
        Matrix.fromBlocks (-pauliMat 0) 0 0 (pauliMat 0) := by
      simp [weylGamma, weylMat, Matrix.fromBlocks_multiply, smul_smul, Complex.I_mul_I]
    have h23 : weylGamma.g 2 * weylGamma.g 3 =
        Matrix.fromBlocks (-(Complex.I • pauliMat 0)) 0 0 (-(Complex.I • pauliMat 0)) := by
      have hp12 : pauliMat 1 * pauliMat 2 = Complex.I • pauliMat 0 := by
        ext r c; fin_cases r <;> fin_cases c <;>
          (simp only [hmul, Matrix.smul_apply, Fin.isValue]; simp [pauliMat])
      simp [weylGamma, weylMat, Matrix.fromBlocks_multiply, hp12,
        smul_smul, Complex.I_mul_I]
    have hp00 : pauliMat 0 * pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext r c; fin_cases r <;> fin_cases c <;>
        (simp only [hmul, Fin.isValue]; simp [pauliMat])
    unfold MinkowskiGamma.g5
    rw [show weylGamma.g 0 * weylGamma.g 1 * weylGamma.g 2 * weylGamma.g 3 =
      (weylGamma.g 0 * weylGamma.g 1) * (weylGamma.g 2 * weylGamma.g 3) by simp [mul_assoc],
      h01, h23, Matrix.fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, zero_add, mul_neg, neg_mul, neg_neg,
      mul_smul_comm, hp00, Matrix.fromBlocks_smul, smul_zero, smul_neg, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_zero]
  have hprod := (gammaE_prod_eq_neg_g5 weylGamma).1
  refine ⟨hg5, hprod, ?_⟩
  intro heq
  rw [hprod, hg5] at heq
  have h00 := congrArg (fun M => M (Sum.inl 0) (Sum.inl 0)) heq
  simp [Matrix.fromBlocks_apply₁₁, Matrix.neg_apply, Matrix.one_apply_eq] at h00
  norm_num at h00

/-- Euclidean Weyl matrices of `Ai:2020ptm#DEF-04` (`CPlimits.tex` L478–487).
Indices 0, 1, 2, 3 here correspond to 1, 2, 3, 4 in the paper. In the last
matrix the factors `−i(i I₂)` and `i(−i I₂)` both reduce to `I₂`. -/
def sourceWeylE : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | 0 => Matrix.fromBlocks 0 (-Complex.I • pauliMat 0) (Complex.I • pauliMat 0) 0
  | 1 => Matrix.fromBlocks 0 (-Complex.I • pauliMat 1) (Complex.I • pauliMat 1) 0
  | 2 => Matrix.fromBlocks 0 (-Complex.I • pauliMat 2) (Complex.I • pauliMat 2) 0
  | 3 => Matrix.fromBlocks 0 1 1 0

/-- Keep the upper two components fixed and scale the lower two by `z`. -/
def weylBlockDiag (z : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 1 0 0 (z • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- The lower-left time block determines the only `z` in this family
that carries all four source matrices to the continuation of `weylGamma`
at `CPlimits.tex` L540. No condition on the modulus of `z` is needed. -/
theorem sourceWeylE_rephase_iff (z : ℂ) :
    (∀ j, weylBlockDiag z * sourceWeylE j * (weylBlockDiag z)ᴴ = weylGamma.gE j) ↔
      z = Complex.I := by
  constructor
  · intro h
    have he := congrArg (fun M => M (Sum.inr 0) (Sum.inl 0)) (h 3)
    simpa [weylBlockDiag, sourceWeylE, weylGamma, MinkowskiGamma.gE, weylMat,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] using he
  · rintro rfl j
    fin_cases j <;> simp [weylBlockDiag, sourceWeylE, weylGamma, MinkowskiGamma.gE,
      weylMat, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_smul, Matrix.fromBlocks_neg, smul_smul, Complex.I_mul_I]

/-- In the source basis (`Ai:2020ptm`, `CPlimits.tex` L478–487), the ordered
product at L542 is minus the displayed chiral matrix. Moving the fourth
factor to the front restores the plus sign. The rephasing fixes `γ⁵`. -/
theorem sourceWeylE_products :
    sourceWeylE 0 * sourceWeylE 1 * sourceWeylE 2 * sourceWeylE 3 = -weylGamma.g5 ∧
    sourceWeylE 3 * sourceWeylE 0 * sourceWeylE 1 * sourceWeylE 2 = weylGamma.g5 := by
  let U := weylBlockDiag Complex.I
  have hU : Uᴴ * U = 1 := by
    simp [U, weylBlockDiag, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      smul_smul, Complex.I_mul_I, Matrix.fromBlocks_one]
  have cancel (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) : Uᴴ * (U * A) = A := by
    rw [← mul_assoc, hU, one_mul]
  have transport (a b c d : Fin 4) :
      U * (sourceWeylE a * sourceWeylE b * sourceWeylE c * sourceWeylE d) * Uᴴ =
        weylGamma.gE a * weylGamma.gE b * weylGamma.gE c * weylGamma.gE d := by
    have h (j : Fin 4) : weylGamma.gE j = U * sourceWeylE j * Uᴴ :=
      ((sourceWeylE_rephase_iff Complex.I).2 rfl j).symm
    simp only [h, mul_assoc, cancel]
  have h5 : Uᴴ * weylGamma.g5 * U = weylGamma.g5 := by
    rw [weyl_gammaE_sign_witness.1]
    simp [U, weylBlockDiag, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      smul_smul, Complex.I_mul_I]
  obtain ⟨h₁, h₄⟩ := gammaE_prod_eq_neg_g5 weylGamma
  rw [← transport] at h₁ h₄
  have undo (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
      Uᴴ * (U * A * Uᴴ) * U = A := by
    rw [mul_assoc U A, cancel, mul_assoc, hU, mul_one]
  constructor
  · simpa only [undo, mul_neg, neg_mul, h5] using congrArg (fun A => Uᴴ * A * U) h₁
  · simpa only [undo, h5] using congrArg (fun A => Uᴴ * A * U) h₄

/-- 3D Levi-Civita tensor `ε_{ijk}`. -/
def levicivita3 (i j k : Fin 3) : ℝ :=
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
  else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1
  else 0

/-- 3D cross product `(u × v)_i = ∑_{j,k} ε_{ijk} u_j v_k`. -/
def cross3 (u v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, ∑ k : Fin 3, levicivita3 i j k * u j * v k

/-- Exact non-Abelian magnetic field index contraction with three color and three spatial components (`CPlimits.tex` `L2240` corrected):
`(1/2) ε_{ijk} (∂_j A^a_k - ∂_k A^a_j - f^{abc} A^b_j A^c_k) = (∇ × A^a)_i - (1/2) f^{abc} (A^b × A^c)_i`. -/
theorem magField_eq_curl_sub_cross (f : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (dA : Fin 3 → Fin 3 → Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ) (a i : Fin 3) :
    (1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, levicivita3 i j k *
        (dA a j k - dA a k j - ∑ b : Fin 3, ∑ c : Fin 3, f a b c * A b j * A c k) =
      (∑ j : Fin 3, ∑ k : Fin 3, levicivita3 i j k * dA a j k) -
      (1 / 2 : ℝ) * ∑ b : Fin 3, ∑ c : Fin 3, f a b c * cross3 (A b) (A c) i := by
  fin_cases i <;>
    simp [levicivita3, cross3, Fin.sum_univ_three] <;>
    ring

/-- Explicit `SU(2)` (`f^{abc} = ε^{abc}`) constant-field counterexample comparing
`B^a = -(1/2) f^{abc} (A^b × A^c)` against three readings of `-(1/2) f^{abc} (A^a × A^b)`:
sum over `a, b` with mismatched free index `c = 2` vs `a = 0` (`Tsum_ab 2 2 = -1 ≠ 0 = Btrue 0 2`,
noting `Tsum_ab c i = Btrue c i` identically by cyclic symmetry), fixed `a = 0, c = 2` summing
over `b` (`-1/2 ≠ 0`), and fixed `a = 0` summing over `b, c` (`-1/2 ≠ 0`). -/
theorem magField_su2_index_counterexample :
    let A : Fin 3 → Fin 3 → ℝ := fun a i =>
      if a = 0 ∧ i = 0 then 1 else if a = 1 ∧ i = 1 then 1 else 0
    let Btrue : Fin 3 → Fin 3 → ℝ := fun a i =>
      -(1 / 2 : ℝ) * ∑ b : Fin 3, ∑ c : Fin 3, levicivita3 a b c * cross3 (A b) (A c) i
    let Tsum_ab : Fin 3 → Fin 3 → ℝ := fun c i =>
      -(1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3, levicivita3 a b c * cross3 (A a) (A b) i
    let Tfix_a_sum_b : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a c i =>
      -(1 / 2 : ℝ) * ∑ b : Fin 3, levicivita3 a b c * cross3 (A a) (A b) i
    let Tfix_a_sum_bc : Fin 3 → Fin 3 → ℝ := fun a i =>
      -(1 / 2 : ℝ) * ∑ b : Fin 3, ∑ c : Fin 3, levicivita3 a b c * cross3 (A a) (A b) i
    Btrue 0 2 = 0 ∧ Btrue 2 2 = -1 ∧
    Tsum_ab 2 2 = -1 ∧ Btrue 0 2 ≠ Tsum_ab 2 2 ∧
    Tfix_a_sum_b 0 2 2 = -1 / 2 ∧ Btrue 0 2 ≠ Tfix_a_sum_b 0 2 2 ∧
    Tfix_a_sum_bc 0 2 = -1 / 2 ∧ Btrue 0 2 ≠ Tfix_a_sum_bc 0 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [levicivita3, cross3, Fin.sum_univ_three] <;> norm_num

/-- Chiral exponential `exp(i β γ⁵) = cos(β) • 1 + (i sin β) • γ⁵`. -/
def MinkowskiGamma.expIG5 {R : Type*} [Ring R] [Algebra ℂ R] (G : MinkowskiGamma R) (β : ℂ) : R :=
  (Complex.cos β) • (1 : R) + (Complex.I * Complex.sin β) • G.g5

/-- Feynman slash `p̸ = ∑_a p_a γ^a`. -/
def MinkowskiGamma.slash {R : Type*} [Ring R] [Algebra ℂ R] (G : MinkowskiGamma R)
    (p : Fin 4 → ℂ) : R :=
  ∑ a : Fin 4, p a • G.g a

/-- Minkowski inner square `p² = p_0² - p_1² - p_2² - p_3²`. -/
def mSq (p : Fin 4 → ℂ) : ℂ :=
  p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2

/-- Exact chiral-rotated Dirac factor identity (verifying `L2458` requires `e^{-iα γ⁵}`):
`(p̸ - m e^{iα γ⁵})(p̸ + m e^{-iα γ⁵}) = (p² - m²) 1`, and the discrepancy when `α` is
replaced by `1` in the second factor `e^{-iα γ⁵}` is
`(1 - e^{i(α-1) γ⁵})(m e^{i γ⁵} p̸ + m² 1)`. -/
theorem dirac_chiral_product_and_typo {R : Type*} [Ring R] [Algebra ℂ R] (G : MinkowskiGamma R)
    (p : Fin 4 → ℂ) (m α : ℂ) :
    (G.slash p - m • G.expIG5 α) * (G.slash p + m • G.expIG5 (-α)) = (mSq p - m ^ 2) • (1 : R) ∧
    (G.slash p - m • G.expIG5 α) * (G.slash p + m • G.expIG5 (-1)) - (mSq p - m ^ 2) • (1 : R) =
      (1 - G.expIG5 (α - 1)) * (m • G.expIG5 1 * G.slash p + m ^ 2 • (1 : R)) := by
  obtain ⟨hg5_sq, hg5_anti⟩ := G.g5_sq_and_anticomm
  have hslash_sq : G.slash p * G.slash p = mSq p • (1 : R) := by
    unfold MinkowskiGamma.slash mSq
    rw [Fin.sum_univ_four]
    have hpair (a b : Fin 4) : (p a • G.g a) * (p b • G.g b) + (p b • G.g b) * (p a • G.g a) =
        (2 * eta a b * p a * p b) • (1 : R) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (p b) (p a), ← smul_add,
        G.anticomm a b, smul_smul]
      congr 1; ring
    have h01 : (p 0 • G.g 0) * (p 1 • G.g 1) + (p 1 • G.g 1) * (p 0 • G.g 0) = 0 := by
      simpa [eta] using hpair 0 1
    have h02 : (p 0 • G.g 0) * (p 2 • G.g 2) + (p 2 • G.g 2) * (p 0 • G.g 0) = 0 := by
      simpa [eta] using hpair 0 2
    have h03 : (p 0 • G.g 0) * (p 3 • G.g 3) + (p 3 • G.g 3) * (p 0 • G.g 0) = 0 := by
      simpa [eta] using hpair 0 3
    have h12 : (p 1 • G.g 1) * (p 2 • G.g 2) + (p 2 • G.g 2) * (p 1 • G.g 1) = 0 := by
      simpa [eta] using hpair 1 2
    have h13 : (p 1 • G.g 1) * (p 3 • G.g 3) + (p 3 • G.g 3) * (p 1 • G.g 1) = 0 := by
      simpa [eta] using hpair 1 3
    have h23 : (p 2 • G.g 2) * (p 3 • G.g 3) + (p 3 • G.g 3) * (p 2 • G.g 2) = 0 := by
      simpa [eta] using hpair 2 3
    have hs (a : Fin 4) (s : ℂ) (hs : eta a a = s) :
        (p a • G.g a) * (p a • G.g a) = (s * p a ^ 2) • (1 : R) := by
      have hp := hpair a a
      rw [hs] at hp
      have h2 : (2 : ℂ) • ((p a • G.g a) * (p a • G.g a)) = (2 : ℂ) • ((s * p a ^ 2) • (1 : R)) := by
        rw [two_smul, hp, smul_smul]; congr 1; ring
      exact smul_right_injective R (by norm_num : (2 : ℂ) ≠ 0) h2
    have s0 := hs 0 1 (by simp [eta])
    have s1 := hs 1 (-1) (by simp [eta])
    have s2 := hs 2 (-1) (by simp [eta])
    have s3 := hs 3 (-1) (by simp [eta])
    have hadd : (p 0 • G.g 0 + p 1 • G.g 1 + p 2 • G.g 2 + p 3 • G.g 3) *
        (p 0 • G.g 0 + p 1 • G.g 1 + p 2 • G.g 2 + p 3 • G.g 3) =
      (p 0 • G.g 0) * (p 0 • G.g 0) + (p 1 • G.g 1) * (p 1 • G.g 1) +
      (p 2 • G.g 2) * (p 2 • G.g 2) + (p 3 • G.g 3) * (p 3 • G.g 3) +
      ((p 0 • G.g 0) * (p 1 • G.g 1) + (p 1 • G.g 1) * (p 0 • G.g 0)) +
      ((p 0 • G.g 0) * (p 2 • G.g 2) + (p 2 • G.g 2) * (p 0 • G.g 0)) +
      ((p 0 • G.g 0) * (p 3 • G.g 3) + (p 3 • G.g 3) * (p 0 • G.g 0)) +
      ((p 1 • G.g 1) * (p 2 • G.g 2) + (p 2 • G.g 2) * (p 1 • G.g 1)) +
      ((p 1 • G.g 1) * (p 3 • G.g 3) + (p 3 • G.g 3) * (p 1 • G.g 1)) +
      ((p 2 • G.g 2) * (p 3 • G.g 3) + (p 3 • G.g 3) * (p 2 • G.g 2)) := by
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
      rw [mul_comm (p 1) (p 0), mul_comm (p 2) (p 0), mul_comm (p 3) (p 0),
        mul_comm (p 2) (p 1), mul_comm (p 3) (p 1), mul_comm (p 3) (p 2)]
      abel
    rw [hadd, s0, s1, s2, s3, h01, h02, h03, h12, h13, h23]
    simp only [add_zero, ← add_smul]
    congr 1; ring
  have hslash_exp (β : ℂ) : G.slash p * G.expIG5 (-β) = G.expIG5 β * G.slash p := by
    unfold MinkowskiGamma.expIG5 MinkowskiGamma.slash
    rw [Complex.cos_neg, Complex.sin_neg, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
      hg5_anti a, mul_neg, neg_smul, smul_neg]
    rw [smul_add, smul_neg, smul_comm (p a) (Complex.cos β),
      smul_comm (p a) (Complex.I * Complex.sin β)]
  have hexp_mul (β γ : ℂ) : G.expIG5 β * G.expIG5 γ = G.expIG5 (β + γ) := by
    unfold MinkowskiGamma.expIG5
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, one_mul, one_mul, mul_one, hg5_sq]
    rw [Complex.cos_add, Complex.sin_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [show (Complex.cos β * Complex.cos γ) • (1 : R) +
        (Complex.cos β * (Complex.I * Complex.sin γ)) • G.g5 +
        ((Complex.I * Complex.sin β * Complex.cos γ) • G.g5 +
        (Complex.I * Complex.sin β * (Complex.I * Complex.sin γ)) • (1 : R)) =
      ((Complex.cos β * Complex.cos γ) • (1 : R) +
        (Complex.I * Complex.sin β * (Complex.I * Complex.sin γ)) • (1 : R)) +
      ((Complex.cos β * (Complex.I * Complex.sin γ)) • G.g5 +
        (Complex.I * Complex.sin β * Complex.cos γ) • G.g5) by abel,
      ← add_smul, ← add_smul]
    congr 1
    · congr 1; linear_combination Complex.sin β * Complex.sin γ * hI2
    · congr 1; ring
  have hexp0 : G.expIG5 0 = 1 := by simp [MinkowskiGamma.expIG5]
  have hmain : (G.slash p - m • G.expIG5 α) * (G.slash p + m • G.expIG5 (-α)) =
      (mSq p - m ^ 2) • (1 : R) := by
    rw [sub_mul, mul_add, mul_add, hslash_sq, mul_smul_comm, smul_mul_assoc,
      hslash_exp α, smul_mul_smul_comm, hexp_mul, add_neg_cancel, hexp0,
      show m * m = m ^ 2 by ring, sub_smul]
    abel
  refine ⟨hmain, ?_⟩
  have htypo : (G.slash p - m • G.expIG5 α) * (G.slash p + m • G.expIG5 (-1)) -
      (mSq p - m ^ 2) • (1 : R) =
      (m • G.expIG5 1 - m • G.expIG5 α) * G.slash p +
      m ^ 2 • (1 - G.expIG5 (α - 1)) := by
    rw [sub_mul, mul_add, mul_add, hslash_sq, mul_smul_comm, smul_mul_assoc,
      hslash_exp 1, smul_mul_smul_comm, hexp_mul, show α + (-1) = α - 1 by ring,
      show m * m = m ^ 2 by ring, sub_smul, smul_sub, sub_mul, smul_mul_assoc, smul_mul_assoc]
    abel
  rw [htypo]
  have hfac : (1 - G.expIG5 (α - 1)) * (m • G.expIG5 1) = m • G.expIG5 1 - m • G.expIG5 α := by
    rw [sub_mul, one_mul, mul_smul_comm, hexp_mul, show α - 1 + 1 = α by ring]
  rw [mul_add, ← mul_assoc, hfac, mul_smul_comm, mul_one]

/-- In the Weyl basis at `(p, m, α) = (0, 1, 0)`, the product with matched angles equals `-I₄`.
Replacing `α` by `1` in the second exponential as in `L2458` gives the product
`-e^{-i γ⁵}`, which differs from `-I₄`. -/
theorem weyl_dirac_typo_counterexample :
    (weylGamma.slash 0 - (1 : ℂ) • weylGamma.expIG5 0) *
      (weylGamma.slash 0 + (1 : ℂ) • weylGamma.expIG5 (-0)) = -(1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) ∧
    (weylGamma.slash 0 - (1 : ℂ) • weylGamma.expIG5 0) *
      (weylGamma.slash 0 + (1 : ℂ) • weylGamma.expIG5 (-1)) ≠ -(1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  have h := (dirac_chiral_product_and_typo weylGamma 0 1 0).1
  have h2 := (dirac_chiral_product_and_typo weylGamma 0 1 0).2
  have hms : mSq 0 - (1 : ℂ) ^ 2 = -1 := by simp [mSq]
  rw [hms, neg_one_smul] at h h2
  refine ⟨h, ?_⟩
  intro heq
  rw [heq, sub_self] at h2
  have h00 := congrArg (fun M => M (Sum.inl 0) (Sum.inl 0)) h2.symm
  unfold MinkowskiGamma.expIG5 MinkowskiGamma.slash at h00
  rw [(weyl_gammaE_sign_witness).1] at h00
  simp only [zero_sub, Complex.cos_neg, Complex.sin_neg,
    one_pow, one_smul, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    mul_zero, zero_add, mul_one, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.one_apply_eq, Matrix.neg_apply, Matrix.zero_apply,
    smul_eq_mul] at h00
  -- `(1 - cos 1) - i sin 1 = 0` contradicts `sin 1 ≠ 0` (since `0 < 1 < π`).
  simp only [mul_neg, neg_neg, mul_one] at h00
  have him := congrArg Complex.im h00
  have hsin_re : (Complex.sin (1 : ℂ)).re = Real.sin 1 := by
    simpa [Complex.ofReal_sin] using (Complex.ofReal_re (Real.sin 1))
  have hcos_im : (Complex.cos (1 : ℂ)).im = 0 := by
    simpa [Complex.ofReal_cos] using (Complex.ofReal_im (Real.cos 1))
  simp only [Complex.zero_im, Complex.sub_im, Complex.add_im, Complex.one_im,
    Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at him
  rw [hsin_re, hcos_im] at him
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])
  linarith

/-! ## Provenance records (`ANOM-001-16`) -/

/-- The matrix part of `Ai:2020ptm#DEF-04`. The two products also use the
continuation at L540 to compare the bases in the sign check at L542. -/
def sourceWeylE_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_97.sourceWeylE_products"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 478
    lineEnd := 487
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def eq10_index_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_97.lattice_iteratedDeriv_zero_ne_zero_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1817
    lineEnd := 1831
    latexLabel := some "eq:derszero"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06", "Ai:2020ptm#ASSUMP-07"]
  validityLimits := []
  signedBy := ⟨"Jorge-Alda", "gemini-4-helium", .xhigh⟩

def stokes_reversal_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_97.besselIC_ratio_minkowski_regulator"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1193
    lineEnd := 1224
    latexLabel := some "correlation:effective"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-04"]
  validityLimits := ["Ai:2020ptm#LIMIT-02"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-helium", .xhigh⟩

def stokes_no_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_97.besselIC_ratio_stokes_no_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-04"]
  validityLimits := ["Ai:2020ptm#LIMIT-02"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-helium", .xhigh⟩

def truncRatio_N10_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_97.truncRatio_N10_cube_roots"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
    latexLabel := none
  }
  assumptions := ["Ai:2020ptm#ASSUMP-03", "Ai:2020ptm#ASSUMP-05"]
  validityLimits := ["Ai:2020ptm#LIMIT-02"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-helium", .xhigh⟩

end

end LeanHEP.Topics.StrongCP.Extensions.T001_97
