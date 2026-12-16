/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Fin.VecNotation

/-!
# T001-58: Spectral-gap and summability conditions for large-Euclidean-time vacuum projection

Source: `Ai:2022htq` (`arXiv:2205.15093v1`), `CP_proceedings_arxiv.tex`:
`eq:pathint` (L90–L92, `#EQ-05`), the large-`T` argument (L95, `#ASSUMP-04`) and `eq:pathint2`
(L104–L110, `#EQ-06`). `eq:ZQCD` (L86–L88, `#EQ-04`) enters only as the target value
`exp (-(E 0 * T))` of the summed-boundary projection; it is not formalized separately.

The fixed-boundary kernel `eq:pathint` is modelled by a countable spectrum `E : ℕ → ℝ`
(`E 0` is the reference "vacuum" level) and endpoint overlaps `a n, b n : ℂ`:
`kernel E a b T = ∑' n, a n * b n * exp (-(E n * T))`.
The paper's large-`T` step says that, for finite overlaps, the excited contributions are
suppressed relative to the vacuum contribution. Here this is tested on the rescaled sum
`exp (E 0 * T) * kernel E a b T = ∑' n, a n * b n * exp (-((E n - E 0) * T))`
(`exp_mul_kernel`, an identity that holds for every `T`).

## Results

1. **Limit under a pointwise gap** (`tendsto_rescaled`, `tendsto_exp_mul_kernel`). If
   `E 0 < E n` for every `n ≠ 0`, and `∑ ‖c n‖ * exp (-((E n - E 0) * T₀))` is summable for
   *one* real `T₀`, then the rescaled sum tends to `c 0` as `T → ∞`. No uniform gap and no
   condition `c 0 ≠ 0` is needed for this limit. If moreover `a 0 * b 0 ≠ 0`, the kernel divided
   by `a 0 * b 0 * exp (-(E 0 * T))` tends to `1` (`tendsto_kernel_div`).
2. **Degenerate levels** (`tendsto_rescaled_groundSum`). If only `E 0 ≤ E n` is assumed, the
   limit is the sum of `c n` over all levels with `E n = E 0`. Two-level example
   (`deg_rescaled`): with `E 0 = E 1` the rescaled sum is the constant `c₀ + c₁` for every `T`.
   It does not tend to `c₀` when `c₁ ≠ 0` (`deg_not_tendsto`), and it is identically `0` for
   `c₀ = 1`, `c₁ = -1` (`deg_cancel`).
3. **Exponential rate needs a uniform gap** (`norm_rescaled_sub_le`). If `E 0 + Δ ≤ E n` for all
   `n ≠ 0` with `Δ ≥ 0`, then for `T ≥ T₀`,
   `‖rescaled - c 0‖ ≤ exp (-(Δ * (T - T₀))) * ∑' n, ‖c (n+1)‖ * exp (-((E (n+1) - E 0) * T₀))`.
4. **Gap vanishing asymptotically** (`slowE`, `slowC`). A gap that closes as `n → ∞` does not
   by itself break the limit, since item 1 only needs a pointwise gap. With `E n = 1/n → E 0 = 0`
   (`slowE_tendsto`) and `c n = (1/2)^n`, the limit is still `c 0 = 1` (`slow_tendsto`), but the
   approach is slower than every exponential: `exp (δ * T) * ‖rescaled - 1‖ → ∞` for every
   `δ > 0` (`slow_not_exponential`).
5. **Summability failure with a uniform gap** (`flatE`, `flatC`). With `E n = 1` for `n ≥ 1`
   (gap exactly `1`) and all overlaps `1`, the series is not summable for any `T`
   (`flat_not_summable`). Each truncation `∑_{n ≤ N}` tends to `1` as `T → ∞`
   (`flat_partial_tendsto`), but for each fixed `T` the truncations diverge in norm as
   `N → ∞` (`flat_partial_norm_tendsto_atTop`), so the two limits do not commute. Mathlib's
   `tsum` returns the junk value `0` here (`flat_rescaled_eq_zero`).
6. **Summability only for large `T` is enough** (`zetaE`). With `E n = log (n+1)` and unit
   overlaps, the summability hypothesis holds exactly for `T₀ > 1` (`zeta_summable_iff`), so it
   fails at `T₀ = 1` (`zeta_not_summable_one`), and the rescaled sum still tends to `1`
   (`zeta_tendsto`).
7. **Truncations** (`tendsto_partialRescaled`). For every finite truncation with `N ≥ 1` terms,
   a pointwise gap alone gives the limit `c 0`; no summability is involved.
8. **Fixed versus summed boundaries in a finite model.** For a unitary `U` (`U φ n` playing the
   role of `⟨φ|n⟩`) and real levels `E`, with
   `finKernel U E T i j = ∑ n, U i n * conj (U j n) * exp (-(E n * T))`:
   * the summed-boundary projection `∑ i j, conj (U i 0) * finKernel U E T i j * U j 0` equals
     `exp (-(E 0 * T))` exactly, for every real `T`, with no gap, ordering or limit
     (`summedBoundary_eq`);
   * the fixed-boundary kernel satisfies
     `exp (E m * T) * finKernel U E T i j → U i m * conj (U j m)` whenever every other level
     `n` with `U i n * conj (U j n) ≠ 0` has `E m < E n` (`tendsto_fixedBoundary_level`); with a
     gap above `E 0` this is `U i 0 * conj (U j 0)` (`tendsto_fixedBoundary`), which depends on
     the endpoints and vanishes when an endpoint has zero vacuum overlap;
   * example with `U = 1`, `E = ![0, 1]` (`ex_summed`, `ex_fixed_vacuum`, `ex_fixed_excited`):
     the summed projection is `1` for every `T`, while at the endpoints `(1, 1)` the
     vacuum-rescaled kernel tends to `0` and the kernel is exactly `exp (-T)`.

**Scope.** These are statements about sums of exponentials and a finite-dimensional unitary
model. The countable spectrum, the overlaps and the resolution of the identity are inputs; no
statement is made about the QCD path integral, field eigenstates or gauge fields.

- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.VacuumProjection

open Filter Topology

/-! ## Countable spectrum -/

/-- Level-`n` term of the vacuum-rescaled kernel: `c n * exp (-((E n - E 0) * T))`. -/
noncomputable def rescaledTerm (E : ℕ → ℝ) (c : ℕ → ℂ) (T : ℝ) (n : ℕ) : ℂ :=
  c n * (Real.exp (-((E n - E 0) * T)) : ℂ)

/-- Vacuum-rescaled kernel `∑' n, c n * exp (-((E n - E 0) * T))`. -/
noncomputable def rescaled (E : ℕ → ℝ) (c : ℕ → ℂ) (T : ℝ) : ℂ :=
  ∑' n, rescaledTerm E c T n

/-- Fixed-boundary spectral kernel `∑' n, a n * b n * exp (-(E n * T))` (model of `eq:pathint`). -/
noncomputable def kernel (E : ℕ → ℝ) (a b : ℕ → ℂ) (T : ℝ) : ℂ :=
  ∑' n, a n * b n * (Real.exp (-(E n * T)) : ℂ)

/-- Truncation of the rescaled kernel to the levels `n < N`. -/
noncomputable def partialRescaled (E : ℕ → ℝ) (c : ℕ → ℂ) (N : ℕ) (T : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, rescaledTerm E c T n

/-- Sum of `c n` over the levels degenerate with level `0`. -/
noncomputable def groundSum (E : ℕ → ℝ) (c : ℕ → ℂ) : ℂ :=
  ∑' n, if E n = E 0 then c n else 0

/-- Multiplying the kernel by `exp (E 0 * T)` gives the rescaled kernel, for every `T`. -/
theorem exp_mul_kernel (E : ℕ → ℝ) (a b : ℕ → ℂ) (T : ℝ) :
    (Real.exp (E 0 * T) : ℂ) * kernel E a b T = rescaled E (fun n => a n * b n) T := by
  rw [kernel, ← tsum_mul_left]
  unfold rescaled rescaledTerm
  congr 1
  funext n
  have h : Real.exp (E 0 * T) * Real.exp (-(E n * T)) = Real.exp (-((E n - E 0) * T)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← h]
  push_cast
  ring

theorem tendsto_const_mul_exp_neg (c : ℂ) {g : ℝ} (hg : 0 < g) :
    Tendsto (fun T : ℝ => c * (Real.exp (-(g * T)) : ℂ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => Real.exp (-(g * T))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hg)
  have h2 : Tendsto (fun T : ℝ => (Real.exp (-(g * T)) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp h1
  simpa using h2.const_mul c

/-- Termwise limit: a level degenerate with level `0` keeps its coefficient, a level strictly
above it is suppressed. -/
theorem tendsto_rescaledTerm (E : ℕ → ℝ) (c : ℕ → ℂ) (n : ℕ) (hn : E 0 ≤ E n) :
    Tendsto (fun T => rescaledTerm E c T n) atTop
      (𝓝 (if E n = E 0 then c n else 0)) := by
  unfold rescaledTerm
  split_ifs with h
  · simp [h]
  · exact tendsto_const_mul_exp_neg (c n) (sub_pos.mpr (lt_of_le_of_ne hn (Ne.symm h)))

theorem norm_rescaledTerm_le (E : ℕ → ℝ) (c : ℕ → ℂ) {T₀ T : ℝ} (hT : T₀ ≤ T) (n : ℕ)
    (hn : E 0 ≤ E n) :
    ‖rescaledTerm E c T n‖ ≤ ‖c n‖ * Real.exp (-((E n - E 0) * T₀)) := by
  unfold rescaledTerm
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr hn)
  linarith

/-- **Limit with possibly degenerate levels.** If every level lies at or above level `0` and the
dominating series is summable at one real `T₀`, the rescaled kernel tends to the sum of the
coefficients of all levels degenerate with level `0`. -/
theorem tendsto_rescaled_groundSum (E : ℕ → ℝ) (c : ℕ → ℂ) (T₀ : ℝ)
    (hge : ∀ n, E 0 ≤ E n)
    (hsum : Summable fun n => ‖c n‖ * Real.exp (-((E n - E 0) * T₀))) :
    Tendsto (rescaled E c) atTop (𝓝 (groundSum E c)) := by
  unfold rescaled groundSum
  refine tendsto_tsum_of_dominated_convergence hsum
    (fun n => tendsto_rescaledTerm E c n (hge n)) ?_
  filter_upwards [eventually_ge_atTop T₀] with T hT n
  exact norm_rescaledTerm_le E c hT n (hge n)

theorem ge_of_gap {E : ℕ → ℝ} (hgap : ∀ n, n ≠ 0 → E 0 < E n) (n : ℕ) : E 0 ≤ E n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact le_rfl
  · exact (hgap n hn).le

theorem groundSum_eq_of_gap (E : ℕ → ℝ) (c : ℕ → ℂ) (hgap : ∀ n, n ≠ 0 → E 0 < E n) :
    groundSum E c = c 0 := by
  unfold groundSum
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [(hgap n hn).ne']

/-- **Main limit.** A pointwise gap `E 0 < E n` (`n ≠ 0`) and summability of the dominating series
at one real `T₀` give `rescaled E c T → c 0` as `T → ∞`. -/
theorem tendsto_rescaled (E : ℕ → ℝ) (c : ℕ → ℂ) (T₀ : ℝ) (hgap : ∀ n, n ≠ 0 → E 0 < E n)
    (hsum : Summable fun n => ‖c n‖ * Real.exp (-((E n - E 0) * T₀))) :
    Tendsto (rescaled E c) atTop (𝓝 (c 0)) := by
  rw [← groundSum_eq_of_gap E c hgap]
  exact tendsto_rescaled_groundSum E c T₀ (ge_of_gap hgap) hsum

/-- The main limit stated for the kernel: `exp (E 0 * T) * kernel E a b T → a 0 * b 0`. -/
theorem tendsto_exp_mul_kernel (E : ℕ → ℝ) (a b : ℕ → ℂ) (T₀ : ℝ)
    (hgap : ∀ n, n ≠ 0 → E 0 < E n)
    (hsum : Summable fun n => ‖a n * b n‖ * Real.exp (-((E n - E 0) * T₀))) :
    Tendsto (fun T => (Real.exp (E 0 * T) : ℂ) * kernel E a b T) atTop (𝓝 (a 0 * b 0)) := by
  simp only [exp_mul_kernel]
  exact tendsto_rescaled E (fun n => a n * b n) T₀ hgap hsum

/-- With a nonzero vacuum overlap product, the kernel is asymptotic to its vacuum term:
`kernel E a b T / (a 0 * b 0 * exp (-(E 0 * T))) → 1`. -/
theorem tendsto_kernel_div (E : ℕ → ℝ) (a b : ℕ → ℂ) (T₀ : ℝ)
    (hgap : ∀ n, n ≠ 0 → E 0 < E n)
    (hsum : Summable fun n => ‖a n * b n‖ * Real.exp (-((E n - E 0) * T₀)))
    (h0 : a 0 * b 0 ≠ 0) :
    Tendsto (fun T => kernel E a b T / (a 0 * b 0 * (Real.exp (-(E 0 * T)) : ℂ))) atTop
      (𝓝 1) := by
  have h := (tendsto_exp_mul_kernel E a b T₀ hgap hsum).div_const (a 0 * b 0)
  rw [div_self h0] at h
  refine h.congr (fun T => ?_)
  have he : (Real.exp (-(E 0 * T)) : ℂ) = ((Real.exp (E 0 * T) : ℂ))⁻¹ := by
    rw [Real.exp_neg]; push_cast; rfl
  have hne : (Real.exp (E 0 * T) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [he]
  field_simp

/-- **Exponential rate under a uniform gap.** If `E 0 + Δ ≤ E n` for all `n ≠ 0` (`Δ ≥ 0`) and
the dominating series is summable at `T₀`, then for every `T ≥ T₀` the distance to `c 0` is at
most `exp (-(Δ * (T - T₀)))` times the excited part of the dominating series at `T₀`. -/
theorem norm_rescaled_sub_le (E : ℕ → ℝ) (c : ℕ → ℂ) {Δ T₀ T : ℝ} (hΔ : 0 ≤ Δ)
    (hgap : ∀ n, n ≠ 0 → E 0 + Δ ≤ E n)
    (hsum : Summable fun n => ‖c n‖ * Real.exp (-((E n - E 0) * T₀))) (hT : T₀ ≤ T) :
    ‖rescaled E c T - c 0‖ ≤ Real.exp (-(Δ * (T - T₀))) *
      ∑' n, ‖c (n + 1)‖ * Real.exp (-((E (n + 1) - E 0) * T₀)) := by
  have hge : ∀ n, E 0 ≤ E n := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact le_rfl
    · linarith [hgap n hn]
  have hs : Summable fun n => rescaledTerm E c T n :=
    Summable.of_norm_bounded hsum (fun n => norm_rescaledTerm_le E c hT n (hge n))
  have hs1 : Summable fun n => ‖c (n + 1)‖ * Real.exp (-((E (n + 1) - E 0) * T₀)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hterm : ∀ n, ‖rescaledTerm E c T (n + 1)‖ ≤
      Real.exp (-(Δ * (T - T₀))) * (‖c (n + 1)‖ * Real.exp (-((E (n + 1) - E 0) * T₀))) := by
    intro n
    unfold rescaledTerm
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hg : Δ ≤ E (n + 1) - E 0 := by linarith [hgap (n + 1) (Nat.succ_ne_zero n)]
    have hTT : 0 ≤ T - T₀ := sub_nonneg.mpr hT
    have key : Real.exp (-((E (n + 1) - E 0) * T)) ≤
        Real.exp (-(Δ * (T - T₀))) * Real.exp (-((E (n + 1) - E 0) * T₀)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hg hTT
      nlinarith
    calc ‖c (n + 1)‖ * Real.exp (-((E (n + 1) - E 0) * T))
        ≤ ‖c (n + 1)‖ * (Real.exp (-(Δ * (T - T₀))) * Real.exp (-((E (n + 1) - E 0) * T₀))) :=
          mul_le_mul_of_nonneg_left key (norm_nonneg _)
      _ = _ := by ring
  have hsn : Summable fun n => ‖rescaledTerm E c T (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm (hs1.mul_left _)
  rw [rescaled, hs.tsum_eq_zero_add]
  have h0 : rescaledTerm E c T 0 = c 0 := by simp [rescaledTerm]
  rw [h0, add_sub_cancel_left]
  calc ‖∑' n, rescaledTerm E c T (n + 1)‖
      ≤ ∑' n, ‖rescaledTerm E c T (n + 1)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' n, Real.exp (-(Δ * (T - T₀))) *
          (‖c (n + 1)‖ * Real.exp (-((E (n + 1) - E 0) * T₀))) :=
        hsn.tsum_le_tsum hterm (hs1.mul_left _)
    _ = _ := tsum_mul_left

/-- **Truncations.** For a finite truncation with `N ≥ 1` levels a pointwise gap alone gives the
limit `c 0`. -/
theorem tendsto_partialRescaled (E : ℕ → ℝ) (c : ℕ → ℂ) (hgap : ∀ n, n ≠ 0 → E 0 < E n)
    (N : ℕ) (hN : 0 < N) :
    Tendsto (partialRescaled E c N) atTop (𝓝 (c 0)) := by
  have h : c 0 = ∑ n ∈ Finset.range N, (if E n = E 0 then c n else 0) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro n _ hn
      simp [(hgap n hn).ne']
    · intro h
      exact absurd (Finset.mem_range.mpr hN) h
  rw [h]
  exact tendsto_finsetSum _ (fun n _ => tendsto_rescaledTerm E c n (ge_of_gap hgap n))

/-! ## Degenerate levels -/

/-- Two degenerate levels `E 0 = E 1 = 0`, all other levels at `1`. -/
noncomputable def degE (n : ℕ) : ℝ := if n ≤ 1 then 0 else 1

/-- Overlap products `c₀, c₁` on the two degenerate levels and `0` elsewhere. -/
def degC (c₀ c₁ : ℂ) (n : ℕ) : ℂ := if n = 0 then c₀ else if n = 1 then c₁ else 0

theorem deg_rescaled (c₀ c₁ : ℂ) (T : ℝ) : rescaled degE (degC c₀ c₁) T = c₀ + c₁ := by
  unfold rescaled
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, rescaledTerm, degE, degC]
  · intro n hn
    have : 2 ≤ n := by simp at hn; omega
    simp [rescaledTerm, degC, show n ≠ 0 by omega, show n ≠ 1 by omega]

theorem deg_not_tendsto (c₀ c₁ : ℂ) (hc₁ : c₁ ≠ 0) :
    ¬ Tendsto (rescaled degE (degC c₀ c₁)) atTop (𝓝 c₀) := by
  intro h
  have h' : Tendsto (rescaled degE (degC c₀ c₁)) atTop (𝓝 (c₀ + c₁)) := by
    rw [show rescaled degE (degC c₀ c₁) = fun _ => c₀ + c₁ from funext (deg_rescaled c₀ c₁)]
    exact tendsto_const_nhds
  have := tendsto_nhds_unique h' h
  exact hc₁ (by linear_combination this)

theorem deg_cancel (T : ℝ) : rescaled degE (degC 1 (-1)) T = 0 := by
  rw [deg_rescaled]; ring

/-! ## A gap that closes asymptotically -/

/-- Levels `E n = 1 / n` (so `slowE 0 = 0` and `slowE n → 0`). -/
noncomputable def slowE (n : ℕ) : ℝ := (n : ℝ)⁻¹

/-- Overlap products `(1/2)^n`. -/
noncomputable def slowC (n : ℕ) : ℂ := (((1 : ℝ) / 2) ^ n : ℝ)

theorem slowE_zero : slowE 0 = 0 := by simp [slowE]

theorem slowE_gap : ∀ n, n ≠ 0 → slowE 0 < slowE n := by
  intro n hn
  simp only [slowE, Nat.cast_zero, inv_zero]
  exact inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)

theorem slowE_tendsto : Tendsto slowE atTop (𝓝 (slowE 0)) := by
  rw [slowE_zero]; exact tendsto_inv_atTop_nhds_zero_nat

theorem slow_tendsto : Tendsto (rescaled slowE slowC) atTop (𝓝 1) := by
  have h := tendsto_rescaled slowE slowC 0 slowE_gap ?_
  · simpa [slowC] using h
  · refine summable_geometric_two.congr (fun n => ?_)
    simp [slowC]

/-- **No exponential rate without a uniform gap.** For every `δ > 0`,
`exp (δ * T) * ‖rescaled slowE slowC T - 1‖ → ∞`. -/
theorem slow_not_exponential (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun T => Real.exp (δ * T) * ‖rescaled slowE slowC T - 1‖) atTop atTop := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  set m : ℕ := k + 1 with hm
  have hm0 : m ≠ 0 := Nat.succ_ne_zero k
  have hmδ : (m : ℝ)⁻¹ < δ := by simpa [hm, one_div] using hk
  -- real summand
  set f : ℝ → ℕ → ℝ := fun T n => ((1 : ℝ) / 2) ^ n * Real.exp (-((slowE n - slowE 0) * T))
    with hf
  have hres : ∀ T, rescaled slowE slowC T = ((∑' n, f T n : ℝ) : ℂ) := by
    intro T
    rw [Complex.ofReal_tsum]
    unfold rescaled rescaledTerm slowC
    congr 1; funext n
    simp only [hf]; push_cast; ring
  have hf0 : ∀ T, f T 0 = 1 := by intro T; simp [hf]
  have hfm : ∀ T, f T m = ((1 : ℝ) / 2) ^ m * Real.exp (-((m : ℝ)⁻¹ * T)) := by
    intro T; simp [hf, slowE]
  have hsumf : ∀ T, 0 ≤ T → Summable (f T) := by
    intro T hT
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_geometric_two
    simp only [hf]
    have h1 : Real.exp (-((slowE n - slowE 0) * T)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      have : 0 ≤ slowE n - slowE 0 := by
        rw [slowE_zero, sub_zero]; exact inv_nonneg.mpr (Nat.cast_nonneg n)
      nlinarith
    calc ((1 : ℝ) / 2) ^ n * Real.exp (-((slowE n - slowE 0) * T))
        ≤ ((1 : ℝ) / 2) ^ n * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := mul_one _
  have hlow : ∀ T, 0 ≤ T →
      ((1 : ℝ) / 2) ^ m * Real.exp ((δ - (m : ℝ)⁻¹) * T) ≤
        Real.exp (δ * T) * ‖rescaled slowE slowC T - 1‖ := by
    intro T hT
    have hS : 1 + f T m ≤ ∑' n, f T n := by
      have := (hsumf T hT).sum_le_tsum {0, m} (fun n _ => by simp only [hf]; positivity)
      rw [Finset.sum_pair (Ne.symm hm0), hf0] at this
      exact this
    have hnorm : f T m ≤ ‖rescaled slowE slowC T - 1‖ := by
      rw [hres T]
      have : ((∑' n, f T n : ℝ) : ℂ) - 1 = (((∑' n, f T n) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      exact le_trans (by linarith) (le_abs_self _)
    calc ((1 : ℝ) / 2) ^ m * Real.exp ((δ - (m : ℝ)⁻¹) * T)
        = Real.exp (δ * T) * f T m := by
          rw [hfm, mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (δ * T) * ‖rescaled slowE slowC T - 1‖ :=
          mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
  have hlim : Tendsto (fun T : ℝ => ((1 : ℝ) / 2) ^ m * Real.exp ((δ - (m : ℝ)⁻¹) * T))
      atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hmδ))).const_mul_atTop
      (by positivity)
  exact tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono hlow) hlim

/-! ## Summability failure with a uniform gap -/

/-- Levels `0, 1, 1, 1, …`: a uniform gap `1` above level `0`. -/
noncomputable def flatE (n : ℕ) : ℝ := if n = 0 then 0 else 1

/-- All overlap products equal to `1`. -/
def flatC (_ : ℕ) : ℂ := 1

theorem flatE_gap : ∀ n, n ≠ 0 → flatE 0 + 1 ≤ flatE n := by
  intro n hn; simp [flatE, hn]

theorem flat_not_summable (T : ℝ) : ¬ Summable (fun n => rescaledTerm flatE flatC T n) := by
  intro hs
  have h1 := hs.tendsto_atTop_zero
  have h2 : Tendsto (fun n => rescaledTerm flatE flatC T n) atTop
      (𝓝 ((Real.exp (-T) : ℝ) : ℂ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [rescaledTerm, flatE, flatC, show n ≠ 0 by omega]
  have := tendsto_nhds_unique h2 h1
  exact (Real.exp_pos (-T)).ne' (by exact_mod_cast this)

/-- Mathlib's `tsum` of the non-summable series is the junk value `0`. -/
theorem flat_rescaled_eq_zero (T : ℝ) : rescaled flatE flatC T = 0 :=
  tsum_eq_zero_of_not_summable (flat_not_summable T)

theorem flat_partial (N : ℕ) (T : ℝ) :
    partialRescaled flatE flatC (N + 1) T = 1 + (N : ℂ) * (Real.exp (-T) : ℂ) := by
  unfold partialRescaled
  rw [Finset.sum_range_succ']
  simp [rescaledTerm, flatE, flatC]
  ring

/-- `T → ∞` first: each truncation tends to `1`. -/
theorem flat_partial_tendsto (N : ℕ) :
    Tendsto (partialRescaled flatE flatC (N + 1)) atTop (𝓝 1) := by
  have hgap : ∀ n, n ≠ 0 → flatE 0 < flatE n := fun n hn => by
    linarith [flatE_gap n hn]
  simpa [flatC] using tendsto_partialRescaled flatE flatC hgap (N + 1) (Nat.succ_pos N)

/-- `N → ∞` first: for each `T` the truncations diverge in norm. -/
theorem flat_partial_norm_tendsto_atTop (T : ℝ) :
    Tendsto (fun N : ℕ => ‖partialRescaled flatE flatC (N + 1) T‖) atTop atTop := by
  have key : ∀ N : ℕ, (N : ℝ) * Real.exp (-T) ≤ ‖partialRescaled flatE flatC (N + 1) T‖ := by
    intro N
    rw [flat_partial]
    have : (1 + (N : ℂ) * (Real.exp (-T) : ℂ)) = ((1 + N * Real.exp (-T) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  exact tendsto_atTop_mono key
    (Tendsto.atTop_mul_const (Real.exp_pos _) tendsto_natCast_atTop_atTop)

/-! ## Summability only for large `T` -/

/-- Levels `E n = log (n + 1)`, so `exp (-(E n * T)) = (n + 1) ^ (-T)`. -/
noncomputable def zetaE (n : ℕ) : ℝ := Real.log (n + 1)

theorem zetaE_term (n : ℕ) (T : ℝ) :
    ‖flatC n‖ * Real.exp (-((zetaE n - zetaE 0) * T)) = ((n : ℝ) + 1) ^ (-T) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [flatC, norm_one, one_mul, zetaE, Nat.cast_zero, zero_add, Real.log_one, sub_zero]
  rw [Real.rpow_def_of_pos hpos]
  congr 1; ring

theorem zeta_summable_iff (T : ℝ) :
    (Summable fun n => ‖flatC n‖ * Real.exp (-((zetaE n - zetaE 0) * T))) ↔ 1 < T := by
  simp only [zetaE_term]
  have h := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-T)) 1
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [h, Real.summable_nat_rpow]
  constructor <;> intro h <;> linarith

theorem zeta_not_summable_one :
    ¬ Summable fun n => ‖flatC n‖ * Real.exp (-((zetaE n - zetaE 0) * 1)) := by
  rw [zeta_summable_iff]; exact lt_irrefl 1

theorem zeta_tendsto : Tendsto (rescaled zetaE flatC) atTop (𝓝 1) := by
  have hgap : ∀ n, n ≠ 0 → zetaE 0 < zetaE n := by
    intro n hn
    simp only [zetaE, Nat.cast_zero, zero_add, Real.log_one]
    apply Real.log_pos
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    linarith
  simpa [flatC] using tendsto_rescaled zetaE flatC 2 hgap ((zeta_summable_iff 2).mpr one_lt_two)

/-! ## Fixed versus summed boundaries in a finite-dimensional model -/

variable {d : ℕ}

/-- Fixed-boundary kernel `∑ n, U i n * conj (U j n) * exp (-(E n * T))` with `U i n ≈ ⟨i|n⟩`. -/
noncomputable def finKernel (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (E : Fin (d + 1) → ℝ)
    (T : ℝ) (i j : Fin (d + 1)) : ℂ :=
  ∑ n, U i n * star (U j n) * (Real.exp (-(E n * T)) : ℂ)

/-- Summed-boundary projection `∑ i j, conj (U i 0) * finKernel U E T i j * U j 0`
(model of `eq:pathint2`). -/
noncomputable def summedBoundary (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (E : Fin (d + 1) → ℝ) (T : ℝ) : ℂ :=
  ∑ i, ∑ j, star (U i 0) * finKernel U E T i j * U j 0

/-- **Summed boundaries project exactly.** For unitary `U` and any real levels `E`, the
summed-boundary projection equals `exp (-(E 0 * T))` for every real `T`. -/
theorem summedBoundary_eq (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ) (E : Fin (d + 1) → ℝ) (T : ℝ) :
    summedBoundary U E T = (Real.exp (-(E 0 * T)) : ℂ) := by
  have horth : ∀ m n, ∑ i, star (U i m) * U i n = if m = n then 1 else 0 := by
    intro m n
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) m) n
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  set e : Fin (d + 1) → ℂ := fun n => (Real.exp (-(E n * T)) : ℂ) with he
  unfold summedBoundary finKernel
  calc ∑ i, ∑ j, star (U i 0) * (∑ n, U i n * star (U j n) * e n) * U j 0
      = ∑ i, ∑ j, ∑ n, (star (U i 0) * U i n) * (star (U j n) * U j 0) * e n := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun n _ => by ring)
    _ = ∑ i, ∑ n, ∑ j, (star (U i 0) * U i n) * (star (U j n) * U j 0) * e n :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ n, ∑ i, ∑ j, (star (U i 0) * U i n) * (star (U j n) * U j 0) * e n :=
        Finset.sum_comm
    _ = ∑ n, (∑ i, star (U i 0) * U i n) * (∑ j, star (U j n) * U j 0) * e n := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul]
    _ = e 0 := by
        rw [Finset.sum_eq_single 0]
        · rw [horth]; simp
        · intro n _ hn
          rw [horth 0 n]
          simp [Ne.symm hn]
        · intro h; exact absurd (Finset.mem_univ 0) h

/-- **Fixed boundaries select the lowest level with nonzero endpoint overlaps.** If every level
`n ≠ m` with `U i n * conj (U j n) ≠ 0` lies strictly above `E m`, then
`exp (E m * T) * finKernel U E T i j → U i m * conj (U j m)`. No unitarity is used. -/
theorem tendsto_fixedBoundary_level (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (E : Fin (d + 1) → ℝ) (i j m : Fin (d + 1))
    (hlow : ∀ n, n ≠ m → U i n * star (U j n) ≠ 0 → E m < E n) :
    Tendsto (fun T => (Real.exp (E m * T) : ℂ) * finKernel U E T i j) atTop
      (𝓝 (U i m * star (U j m))) := by
  unfold finKernel
  simp only [Finset.mul_sum]
  have hsum : U i m * star (U j m) =
      ∑ n, (if n = m then U i m * star (U j m) else 0) := by simp
  rw [hsum]
  refine tendsto_finsetSum _ (fun n _ => ?_)
  have hrw : ∀ T : ℝ, (Real.exp (E m * T) : ℂ) * (U i n * star (U j n) * (Real.exp (-(E n * T)) : ℂ))
      = U i n * star (U j n) * (Real.exp (-((E n - E m) * T)) : ℂ) := by
    intro T
    have h : Real.exp (E m * T) * Real.exp (-(E n * T)) = Real.exp (-((E n - E m) * T)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← h]; push_cast; ring
  simp only [hrw]
  split_ifs with h
  · subst h; simp
  · by_cases hz : U i n * star (U j n) = 0
    · simp only [hz, zero_mul]; exact tendsto_const_nhds
    · exact tendsto_const_mul_exp_neg _ (sub_pos.mpr (hlow n h hz))

/-- With a gap above `E 0`, the vacuum-rescaled fixed-boundary kernel tends to
`U i 0 * conj (U j 0)`; this depends on the endpoints `(i, j)` and vanishes when an endpoint has
zero overlap with level `0`. -/
theorem tendsto_fixedBoundary (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (E : Fin (d + 1) → ℝ) (hgap : ∀ n, n ≠ 0 → E 0 < E n) (i j : Fin (d + 1)) :
    Tendsto (fun T => (Real.exp (E 0 * T) : ℂ) * finKernel U E T i j) atTop
      (𝓝 (U i 0 * star (U j 0))) :=
  tendsto_fixedBoundary_level U E i j 0 (fun n hn _ => hgap n hn)

/-! ### Example: `U = 1`, `E = ![0, 1]` -/

/-- Two levels `0 < 1`. -/
noncomputable def exE : Fin 2 → ℝ := ![0, 1]

theorem ex_summed (T : ℝ) : summedBoundary (1 : Matrix (Fin 2) (Fin 2) ℂ) exE T = 1 := by
  rw [summedBoundary_eq 1 (one_mem _) exE T]
  simp [exE]

theorem ex_fixed_vacuum :
    Tendsto (fun T => (Real.exp (exE 0 * T) : ℂ) * finKernel (1 : Matrix (Fin 2) (Fin 2) ℂ) exE T 1 1)
      atTop (𝓝 0) := by
  have hgap : ∀ n : Fin 2, n ≠ 0 → exE 0 < exE n := by
    intro n hn
    fin_cases n
    · exact absurd rfl hn
    · simp [exE]
  simpa using tendsto_fixedBoundary (1 : Matrix (Fin 2) (Fin 2) ℂ) exE hgap 1 1

theorem ex_fixed_excited (T : ℝ) :
    finKernel (1 : Matrix (Fin 2) (Fin 2) ℂ) exE T 1 1 = (Real.exp (-T) : ℂ) := by
  simp [finKernel, exE, Matrix.one_apply]

/-! ## Provenance -/

/-- Provenance: the fixed-boundary large-`T` limit (`eq:pathint`, `#EQ-05`, with the large-`T`
argument `#ASSUMP-04`). -/
def t001_58_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.VacuumProjection.tendsto_exp_mul_kernel"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 90
    lineEnd := 92
  }
  assumptions := ["Ai:2022htq#ASSUMP-03", "Ai:2022htq#ASSUMP-04"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

/-- Provenance: the summed-boundary projection in a finite unitary model (`eq:pathint2`,
`#EQ-06`, with `#ASSUMP-05`). -/
def t001_58_summed_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.VacuumProjection.summedBoundary_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 104
    lineEnd := 110
  }
  assumptions := ["Ai:2022htq#ASSUMP-05"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.VacuumProjection
