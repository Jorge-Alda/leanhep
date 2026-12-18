/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_75

/-!
# T001-82: Multi-time two-point correlator projection and unbounded polynomial-growth observables

Source: `Ai:2022htq` (`arXiv:2205.15093v1`), `CP_proceedings_arxiv.tex:L86-L110`
(`#EQ-04`, `#EQ-05`, `#EQ-06`, `#ASSUMP-03`). Extends `T001-75` (`Insertion`).

## Summary of proved results
1. **Two-point correlator large-`T` projection at fixed separation `τ ≥ 0`:**
   - `twoPoint_compressed_limit`: for any bounded `O₁, O₂ : H →L[ℂ] H`, fixed `τ ≥ 0`, and
     boundary vectors with nonzero ground-space overlap `⟪ground e E x, ground e E y⟫_ℂ ≠ 0`,
     the denominator is eventually nonzero and
     `⟪x, U(T/2 - τ) O₁ U(τ) O₂ U(T/2) y⟫ / ⟪x, U(T) y⟫ → ⟪P₀ x, O₁ U_shift(τ) O₂ P₀ y⟫ / ⟪P₀ x, P₀ y⟫`.
   - `twoPoint_vacuum_limit`: for a non-degenerate ground state (`∀ n, E n = E 0 → n = 0`) with
     `⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ ≠ 0`, the boundary overlaps cancel and the ratio converges to
     `⟪e 0, O₁ U_shift(τ) O₂ e 0⟫_ℂ`.
   - `twoPoint_degenerate_boundary_dependence`, `twoPoint_vanishing_ground_overlap_pathologies`:
     explicit counterexamples showing boundary dependence under ground-state degeneracy (even with
     all ground overlaps nonzero), excited-state convergence under vanishing ground overlap, and
     exponential divergence `exp(T/2) → ∞` when `⟪P₀ x, P₀ y⟫ = 0` with nonzero finite-`T` denominator.
2. **Unbounded polynomial-growth observables vs. super-exponential failure:**
   - `BandLimitedPolyOp.dampedOp`, `BandLimitedPolyOp.ratio_tendsto`: for any band-limited
     observable `a : ℕ → ℕ → ℂ` (bandwidth `B`, including diagonal `B = 0`) with polynomial
     energy growth `‖a m n‖ ≤ C * (1 + |E m|^p + |E n|^p)`, the two-sided damped operator
     `U(T/2) O U(T/2)` is a bounded linear operator `H →L[ℂ] H` for every `T > 0` (requiring only
     `∀ n, E 0 ≤ E n`), and its normalized ratio converges as `T → +∞` to the ground-space
     compression ratio `⟪P₀ x, O₀ P₀ y⟫ / ⟪P₀ x, P₀ y⟫` whenever `⟪P₀ x, P₀ y⟫ ≠ 0`.
   - `superExp_growth_failure`: for `E n = n` and diagonal `c n = exp(n²)`, no bounded linear
     operator represents `U(T/2) O U(T/2)` for any `T > 0`, and on the explicit vector
     `φ = ∑ 2^{-n} e_n ∈ H` (with unit ground overlap and finite nonzero denominator), the
     quadratic form series is non-summable with partial sums tending to `+∞` for every `T > 0`.

Continuum field-eigenstate path integrals remain separate.

- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: high`
-/

namespace LeanHEP.Topics.StrongCP.Insertion.MultiTimeAndUnbounded

open Filter Topology SpectralProjection Insertion
open scoped InnerProductSpace ComplexConjugate NNReal

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : HilbertBasis ℕ ℂ H) (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n)

/-! ## Section 1: Shifted Evolution Semigroup and Two-Point Correlator Projection -/

/-- Shifted Euclidean evolution `U_shift(t) = exp(E₀ t) U(t)` with eigenvalues `exp(-(E_n - E₀) t)`. -/
def shiftedEvolution (t : ℝ≥0) : H →L[ℂ] H :=
  ((Real.exp (E 0 * (t : ℝ)) : ℝ) : ℂ) • evolution e E hE t t.coe_nonneg

lemma coeff_shiftedEvolution (t : ℝ≥0) (v : H) (n : ℕ) :
    e.repr (shiftedEvolution e E hE t v) n =
      (Real.exp (-((E n - E 0) * (t : ℝ))) : ℂ) * e.repr v n := by
  rw [shiftedEvolution, smul_apply, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, coeff_evolution, ← mul_assoc, weight, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; ring

lemma shiftedEvolution_eq_shifted_two (t : ℝ≥0) (v : H) :
    shiftedEvolution e E hE t v = shifted e E hE v (2 * t) := by
  apply e.repr.injective
  apply lp.ext
  funext n
  rw [coeff_shiftedEvolution, coeff_shifted]
  have h : ((2 * t : ℝ≥0) : ℝ) / 2 = (t : ℝ) := by push_cast; ring
  rw [h]

/-- Strong operator convergence `U_shift(t) v → ground e E v` as `t → +∞` (requires only `∀ n, E 0 ≤ E n`). -/
theorem shiftedEvolution_tendsto (v : H) :
    Tendsto (fun t : ℝ≥0 => shiftedEvolution e E hE t v) atTop (𝓝 (ground e E v)) := by
  have h2 : Tendsto (fun t : ℝ≥0 => (2 : ℝ≥0) * t) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun t ht => by
      calc b ≤ t := ht
        _ = 1 * t := (one_mul t).symm
        _ ≤ 2 * t := mul_le_mul_of_nonneg_right (by norm_num) bot_le⟩
  exact ((shifted_limit e E hE v).comp h2).congr fun t => (shiftedEvolution_eq_shifted_two e E hE t v).symm

lemma evolution_selfAdjoint (t : ℝ≥0) (x y : H) :
    ⟪x, evolution e E hE t t.coe_nonneg y⟫_ℂ = ⟪evolution e E hE t t.coe_nonneg x, y⟫_ℂ := by
  rw [← e.tsum_inner_mul_inner, ← e.tsum_inner_mul_inner (evolution e E hE t t.coe_nonneg x)]
  refine tsum_congr fun n => ?_
  rw [← inner_conj_symm (evolution e E hE t t.coe_nonneg x) (e n), ← inner_conj_symm x (e n),
    ← e.repr_apply_apply, ← e.repr_apply_apply, ← e.repr_apply_apply, ← e.repr_apply_apply,
    coeff_evolution, coeff_evolution]
  simp only [map_mul, weight, Complex.conj_ofReal]
  ring

/-- Two-point numerator `⟨x | U(T/2 - τ) O₁ U(τ) O₂ U(T/2) | y⟩` (defined for `T : ℝ≥0` using
truncated subtraction `T / 2 - τ`, which equals `T / 2 - τ` in `ℝ` whenever `2 * τ ≤ T`). -/
def twoPointNum (O₁ O₂ : H →L[ℂ] H) (x y : H) (τ T : ℝ≥0) : ℂ :=
  ⟪x, evolution e E hE ((T / 2 - τ : ℝ≥0) : ℝ) (T / 2 - τ).coe_nonneg
    (O₁ (evolution e E hE (τ : ℝ) τ.coe_nonneg (O₂ (halfStep e E hE T y))))⟫_ℂ

/-- Normalized two-point correlator ratio `twoPointNum / denominator`. -/
def twoPointRatio (O₁ O₂ : H →L[ℂ] H) (x y : H) (τ T : ℝ≥0) : ℂ :=
  twoPointNum e E hE O₁ O₂ x y τ T / denominator e E hE x y T

lemma twoPointRatio_eq_shifted (O₁ O₂ : H →L[ℂ] H) (x y : H) (τ : ℝ≥0) {T : ℝ≥0}
    (hT : 2 * τ ≤ T) :
    twoPointRatio e E hE O₁ O₂ x y τ T =
      ⟪shiftedEvolution e E hE (T / 2 - τ) x,
        O₁ (shiftedEvolution e E hE τ (O₂ (shifted e E hE y T)))⟫_ℂ /
      ⟪shifted e E hE x T, shifted e E hE y T⟫_ℂ := by
  have hτ_le : τ ≤ T / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
    simpa [mul_comm] using hT
  have hsub_coe : ((T / 2 - τ : ℝ≥0) : ℝ) = (T : ℝ) / 2 - (τ : ℝ) := by
    rw [NNReal.coe_sub hτ_le, NNReal.coe_div, NNReal.coe_ofNat]
  rw [shifted_inner, twoPointRatio, twoPointNum, evolution_selfAdjoint]
  have hnum : ⟪shiftedEvolution e E hE (T / 2 - τ) x,
        O₁ (shiftedEvolution e E hE τ (O₂ (shifted e E hE y T)))⟫_ℂ =
      (conj (scale E T) * scale E T) *
      ⟪evolution e E hE ((T / 2 - τ : ℝ≥0) : ℝ) (T / 2 - τ).coe_nonneg x,
        O₁ (evolution e E hE (τ : ℝ) τ.coe_nonneg (O₂ (halfStep e E hE T y)))⟫_ℂ := by
    unfold shiftedEvolution shifted
    simp only [smul_apply, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    have hcoeff : ((Real.exp (E 0 * ((T / 2 - τ : ℝ≥0) : ℝ)) : ℝ) : ℂ) *
        (((Real.exp (E 0 * (τ : ℝ)) : ℝ) : ℂ) * scale E T) =
        conj (scale E T) * scale E T := by
      unfold scale
      simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; rw [hsub_coe]; ring
    linear_combination hcoeff *
      ⟪evolution e E hE ((T / 2 - τ : ℝ≥0) : ℝ) (T / 2 - τ).coe_nonneg x,
        O₁ (evolution e E hE (τ : ℝ) τ.coe_nonneg (O₂ (halfStep e E hE T y)))⟫_ℂ
  rw [hnum, mul_div_mul_left _ _ (show conj (scale E T) * scale E T ≠ 0 by simp [scale])]

/-- **General two-point correlator large-`T` projection:**
Whenever `⟪ground e E x, ground e E y⟫_ℂ ≠ 0`, for any bounded `O₁, O₂ : H →L[ℂ] H` and fixed
separation `τ ≥ 0`, the denominator is eventually nonzero and `twoPointRatio` converges to
`⟪P₀ x, O₁ U_shift(τ) O₂ P₀ y⟫ / ⟪P₀ x, P₀ y⟫`. -/
theorem twoPoint_compressed_limit (O₁ O₂ : H →L[ℂ] H) (x y : H) (τ : ℝ≥0)
    (h : ⟪ground e E x, ground e E y⟫_ℂ ≠ 0) :
    (∀ᶠ T in atTop, denominator e E hE x y T ≠ 0) ∧
    Tendsto (twoPointRatio e E hE O₁ O₂ x y τ) atTop
      (𝓝 (⟪ground e E x, O₁ (shiftedEvolution e E hE τ (O₂ (ground e E y)))⟫_ℂ /
        ⟪ground e E x, ground e E y⟫_ℂ)) := by
  have hx := shifted_limit e E hE x
  have hy := shifted_limit e E hE y
  have hd := hx.inner (𝕜 := ℂ) hy
  have hsub_atTop : Tendsto (fun T : ℝ≥0 => T / 2 - τ) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨2 * (b + τ), fun T hT => ?_⟩
    have h1 : b + τ ≤ T / 2 := (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr (by simpa [mul_comm] using hT)
    exact le_tsub_of_add_le_right h1
  have hx_left : Tendsto (fun T : ℝ≥0 => shiftedEvolution e E hE (T / 2 - τ) x) atTop (𝓝 (ground e E x)) :=
    (shiftedEvolution_tendsto e E hE x).comp hsub_atTop
  have hK : Continuous (fun v : H => O₁ (shiftedEvolution e E hE τ (O₂ v))) :=
    O₁.continuous.comp ((shiftedEvolution e E hE τ).continuous.comp O₂.continuous)
  have hnum := hx_left.inner (𝕜 := ℂ) ((hK.tendsto _).comp hy)
  refine ⟨?_, ?_⟩
  · filter_upwards [hd.eventually_ne h] with T hT
    rw [shifted_inner] at hT
    exact right_ne_zero_of_mul hT
  · refine (hnum.div hd h).congr' ?_
    filter_upwards [eventually_ge_atTop (2 * τ)] with T hT
    exact (twoPointRatio_eq_shifted e E hE O₁ O₂ x y τ hT).symm

/-- **Non-degenerate vacuum two-point limit:**
When the ground state `e 0` is unique (`∀ n, E n = E 0 → n = 0`) and `⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ ≠ 0`,
the boundary vectors drop out and `twoPointRatio` converges to `⟪e 0, O₁ U_shift(τ) O₂ e 0⟫_ℂ`. -/
theorem twoPoint_vacuum_limit (O₁ O₂ : H →L[ℂ] H) (x y : H) (τ : ℝ≥0)
    (hs : ∀ n, E n = E 0 → n = 0) (hxy : ⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ ≠ 0) :
    (∀ᶠ T in atTop, denominator e E hE x y T ≠ 0) ∧
    Tendsto (twoPointRatio e E hE O₁ O₂ x y τ) atTop
      (𝓝 ⟪e 0, O₁ (shiftedEvolution e E hE τ (O₂ (e 0)))⟫_ℂ) := by
  have hd : ⟪ground e E x, ground e E y⟫_ℂ = ⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ := by
    rw [simple_ground e E hs, simple_ground e E hs, inner_smul_left, inner_smul_right,
      inner_conj_symm, orthonormal_iff_ite.mp e.orthonormal]
    simp
  have hl := twoPoint_compressed_limit e E hE O₁ O₂ x y τ (hd.symm ▸ hxy)
  rw [hd, simple_ground e E hs, simple_ground e E hs, map_smul, map_smul, map_smul,
    inner_smul_left, inner_smul_right, inner_conj_symm, ← mul_assoc, mul_div_cancel_left₀ _ hxy] at hl
  exact hl

/-- **Boundary dependence under ground-state degeneracy (even with all ground overlaps nonzero):**
For `E_deg(0) = E_deg(1) = 0`, `E_deg(n) = n` (`n ≥ 2`), `O₁ = |e₀⟩⟨e₀|`, `O₂ = I`, and any `τ ≥ 0`,
the two-point limit equals `1/2` for `(e₀ + e₁, e₀ + e₁)` but `2/3 ≠ 1/2` for `(2 e₀ + e₁, e₀ + e₁)`. -/
theorem twoPoint_degenerate_boundary_dependence (τ : ℝ≥0) :
    let E_deg : ℕ → ℝ := fun n => if n ≤ 1 then 0 else (n : ℝ)
    let h_deg : ∀ n, E_deg 0 ≤ E_deg n := fun n => by dsimp [E_deg]; split_ifs <;> positivity
    let O₁ : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (e 0) (e 0)
    let O₂ : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
    Tendsto (twoPointRatio e E_deg h_deg O₁ O₂ (e 0 + e 1) (e 0 + e 1) τ) atTop (𝓝 (1 / 2 : ℂ)) ∧
    Tendsto (twoPointRatio e E_deg h_deg O₁ O₂ ((2 : ℂ) • e 0 + e 1) (e 0 + e 1) τ) atTop
      (𝓝 (2 / 3 : ℂ)) ∧
    ((1 / 2 : ℂ) ≠ 2 / 3) := by
  intro E_deg h_deg O₁ O₂
  have hg0 : ground e E_deg (e 0) = e 0 := by
    apply e.repr.injective; apply lp.ext; funext n
    rw [coeff_ground, e.repr_self]
    by_cases hn : n = 0
    · simp [hn, E_deg]
    · simp [lp.single_apply, hn]
  have hg1 : ground e E_deg (e 1) = e 1 := by
    apply e.repr.injective; apply lp.ext; funext n
    rw [coeff_ground, e.repr_self]
    by_cases hn : n = 1
    · simp [hn, E_deg]
    · simp [lp.single_apply, hn]
  have hg_add : ∀ a b : ℂ, ground e E_deg (a • e 0 + b • e 1) = a • e 0 + b • e 1 := fun a b => by
    apply e.repr.injective; apply lp.ext; funext n
    rw [coeff_ground, map_add, map_smul, map_smul, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, e.repr_self, e.repr_self]
    by_cases h0 : n = 0
    · simp [h0, E_deg]
    · by_cases h1 : n = 1
      · simp [h1, E_deg]
      · simp [lp.single_apply, h0, h1]
  have hsh0 : shiftedEvolution e E_deg h_deg τ (e 0) = e 0 := by
    apply e.repr.injective; apply lp.ext; funext n
    rw [coeff_shiftedEvolution, e.repr_self]
    by_cases hn : n = 0
    · simp [hn, E_deg]
    · simp [lp.single_apply, hn]
  have hsh1 : shiftedEvolution e E_deg h_deg τ (e 1) = e 1 := by
    apply e.repr.injective; apply lp.ext; funext n
    rw [coeff_shiftedEvolution, e.repr_self]
    by_cases hn : n = 1
    · simp [hn, E_deg]
    · simp [lp.single_apply, hn]
  have h00 : ⟪e 0, e 0⟫_ℂ = 1 := by rw [orthonormal_iff_ite.mp e.orthonormal]; simp
  have h11 : ⟪e 1, e 1⟫_ℂ = 1 := by rw [orthonormal_iff_ite.mp e.orthonormal]; simp
  have h01 : ⟪e 0, e 1⟫_ℂ = 0 := by rw [orthonormal_iff_ite.mp e.orthonormal]; simp
  have h10 : ⟪e 1, e 0⟫_ℂ = 0 := by rw [orthonormal_iff_ite.mp e.orthonormal]; simp
  have hL1 : Tendsto (twoPointRatio e E_deg h_deg O₁ O₂ (e 0 + e 1) (e 0 + e 1) τ) atTop (𝓝 (1 / 2 : ℂ)) := by
    have hgx : ground e E_deg (e 0 + e 1) = e 0 + e 1 := by simpa using hg_add 1 1
    have hden : ⟪ground e E_deg (e 0 + e 1), ground e E_deg (e 0 + e 1)⟫_ℂ = 2 := by
      rw [hgx, inner_add_left, inner_add_right, inner_add_right, h00, h01, h10, h11]; norm_num
    have hnum : ⟪ground e E_deg (e 0 + e 1), O₁ (shiftedEvolution e E_deg h_deg τ (O₂ (ground e E_deg (e 0 + e 1))))⟫_ℂ = 1 := by
      rw [hgx]; dsimp only [O₂]; rw [ContinuousLinearMap.id_apply, map_add, hsh0, hsh1]
      dsimp only [O₁]; rw [InnerProductSpace.rankOne_apply, inner_add_right, h00, h01, add_zero, one_smul,
        inner_add_left, h00, h10, add_zero]
    have h := (twoPoint_compressed_limit e E_deg h_deg O₁ O₂ (e 0 + e 1) (e 0 + e 1) τ
      (by rw [hden]; norm_num)).2
    rwa [hnum, hden] at h
  have hL2 : Tendsto (twoPointRatio e E_deg h_deg O₁ O₂ ((2 : ℂ) • e 0 + e 1) (e 0 + e 1) τ) atTop
      (𝓝 (2 / 3 : ℂ)) := by
    have hgx : ground e E_deg ((2 : ℂ) • e 0 + e 1) = (2 : ℂ) • e 0 + e 1 := by simpa using hg_add 2 1
    have hgy : ground e E_deg (e 0 + e 1) = e 0 + e 1 := by simpa using hg_add 1 1
    have hden : ⟪ground e E_deg ((2 : ℂ) • e 0 + e 1), ground e E_deg (e 0 + e 1)⟫_ℂ = 3 := by
      rw [hgx, hgy, inner_add_left, inner_smul_left, inner_add_right, inner_add_right, h00, h01, h10, h11,
        map_ofNat]
      norm_num
    have hnum : ⟪ground e E_deg ((2 : ℂ) • e 0 + e 1),
        O₁ (shiftedEvolution e E_deg h_deg τ (O₂ (ground e E_deg (e 0 + e 1))))⟫_ℂ = 2 := by
      rw [hgx, hgy]; dsimp only [O₂]; rw [ContinuousLinearMap.id_apply, map_add, hsh0, hsh1]
      dsimp only [O₁]; rw [InnerProductSpace.rankOne_apply, inner_add_right, h00, h01, add_zero, one_smul,
        inner_add_left, inner_smul_left, h00, h10, map_ofNat]; norm_num
    have h := (twoPoint_compressed_limit e E_deg h_deg O₁ O₂ ((2 : ℂ) • e 0 + e 1) (e 0 + e 1) τ
      (by rw [hden]; norm_num)).2
    rwa [hnum, hden] at h
  exact ⟨hL1, hL2, by norm_num⟩

/-- **Vanishing ground-overlap pathologies (`E n = n`, unique ground state `e 0`):**
1. Excited-state convergence: with `x = y = e 1` (`⟪P₀ x, P₀ y⟫ = 0`), `O₁ = |e₁⟩⟨e₁|`, `O₂ = I`,
   the ratio equals `1` for all `T ≥ 2τ` (failing to converge to the vacuum expectation `0`).
2. Exponential divergence: with `x = e 0 + e 1`, `y = e 1` (`⟪P₀ x, P₀ y⟫ = 0`, yet `denominator T = exp(-T) ≠ 0`),
   `O₁ = |e₀⟩⟨e₁|`, `O₂ = I`, `τ = 0`, we have `‖twoPointRatio T‖ = exp(T/2) → +∞`! -/
theorem twoPoint_vanishing_ground_overlap_pathologies (τ : ℝ≥0) :
    let En : ℕ → ℝ := fun n => (n : ℝ)
    let hEn : ∀ n, En 0 ≤ En n := fun n => by simp [En]
    let O_exc : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (e 1) (e 1)
    let O_jump : H →L[ℂ] H := InnerProductSpace.rankOne ℂ (e 0) (e 1)
    let O_id : H →L[ℂ] H := ContinuousLinearMap.id ℂ H
    (∀ T : ℝ≥0, 2 * τ ≤ T → denominator e En hEn (e 1) (e 1) T ≠ 0 ∧
      twoPointRatio e En hEn O_exc O_id (e 1) (e 1) τ T = 1) ∧
    ⟪e 0, O_exc (shiftedEvolution e En hEn τ (O_id (e 0)))⟫_ℂ = 0 ∧
    (∀ T : ℝ≥0, denominator e En hEn (e 0 + e 1) (e 1) T ≠ 0 ∧
      twoPointRatio e En hEn O_jump O_id (e 0 + e 1) (e 1) 0 T =
        ((Real.exp ((T : ℝ) / 2) : ℝ) : ℂ)) ∧
    Tendsto (fun T : ℝ≥0 => ‖twoPointRatio e En hEn O_jump O_id (e 0 + e 1) (e 1) 0 T‖)
      atTop atTop := by
  intro En hEn O_exc O_jump O_id
  have h00 : ⟪e 0, e 0⟫_ℂ = 1 := by rw [orthonormal_iff_ite.mp e.orthonormal]; simp
  have h11 : ⟪e 1, e 1⟫_ℂ = 1 := by rw [orthonormal_iff_ite.mp e.orthonormal]; simp
  have h01 : ⟪e 0, e 1⟫_ℂ = 0 := by rw [orthonormal_iff_ite.mp e.orthonormal]; simp
  have h10 : ⟪e 1, e 0⟫_ℂ = 0 := by rw [orthonormal_iff_ite.mp e.orthonormal]; simp
  have h_part1 : ∀ T : ℝ≥0, 2 * τ ≤ T → denominator e En hEn (e 1) (e 1) T ≠ 0 ∧
      twoPointRatio e En hEn O_exc O_id (e 1) (e 1) τ T = 1 := fun T hT => by
    have hτ_le : τ ≤ T / 2 := (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr (by simpa [mul_comm] using hT)
    have hsub_coe : ((T / 2 - τ : ℝ≥0) : ℝ) = (T : ℝ) / 2 - (τ : ℝ) := by
      rw [NNReal.coe_sub hτ_le, NNReal.coe_div, NNReal.coe_ofNat]
    have hden : denominator e En hEn (e 1) (e 1) T = ((Real.exp (-(T : ℝ)) : ℝ) : ℂ) := by
      rw [denominator, evolution_basis, inner_smul_right, h11, mul_one]; simp [weight, En]
    have hden_ne : denominator e En hEn (e 1) (e 1) T ≠ 0 := by rw [hden]; simp
    refine ⟨hden_ne, ?_⟩
    rw [twoPointRatio, twoPointNum, hden]
    dsimp only [O_id, O_exc]
    rw [halfStep, evolution_basis, ContinuousLinearMap.id_apply, map_smul, evolution_basis, map_smul,
      InnerProductSpace.rankOne_apply, inner_smul_right, h11, mul_one, map_smul, map_smul, evolution_basis,
      inner_smul_right, inner_smul_right, inner_smul_right, h11, mul_one]
    simp only [weight, En, Nat.cast_one, one_mul, ← Complex.ofReal_mul, ← Real.exp_add]
    rw [hsub_coe, show -((T : ℝ) / 2) + (-(τ : ℝ) + -((T : ℝ) / 2 - (τ : ℝ))) = -(T : ℝ) by ring]
    exact div_self (by simp)
  have h_vac : ⟪e 0, O_exc (shiftedEvolution e En hEn τ (O_id (e 0)))⟫_ℂ = 0 := by
    have hsh0 : shiftedEvolution e En hEn τ (e 0) = e 0 := by
      apply e.repr.injective; apply lp.ext; funext n
      rw [coeff_shiftedEvolution, e.repr_self]
      by_cases hn : n = 0 <;> simp [hn, En, lp.single_apply]
    dsimp only [O_id, O_exc]
    rw [ContinuousLinearMap.id_apply, hsh0, InnerProductSpace.rankOne_apply, h10, zero_smul, inner_zero_right]
  have h_part2 : ∀ T : ℝ≥0, denominator e En hEn (e 0 + e 1) (e 1) T ≠ 0 ∧
      twoPointRatio e En hEn O_jump O_id (e 0 + e 1) (e 1) 0 T =
        ((Real.exp ((T : ℝ) / 2) : ℝ) : ℂ) := fun T => by
    have hden : denominator e En hEn (e 0 + e 1) (e 1) T = ((Real.exp (-(T : ℝ)) : ℝ) : ℂ) := by
      rw [denominator, evolution_basis, inner_smul_right, inner_add_left, h01, h11, zero_add, mul_one]
      simp [weight, En]
    have hden_ne : denominator e En hEn (e 0 + e 1) (e 1) T ≠ 0 := by rw [hden]; simp
    refine ⟨hden_ne, ?_⟩
    rw [twoPointRatio, twoPointNum, hden]
    dsimp only [O_id, O_jump]
    simp only [tsub_zero, NNReal.coe_zero]
    rw [halfStep, evolution_basis, ContinuousLinearMap.id_apply, map_smul, evolution_basis, map_smul,
      InnerProductSpace.rankOne_apply, inner_smul_right, h11, mul_one, map_smul, map_smul, evolution_basis,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_add_left, h00, h10, add_zero, mul_one]
    simp only [weight, En, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, neg_zero, Real.exp_zero,
      Complex.ofReal_one, mul_one, one_mul, ← Complex.ofReal_div, ← Real.exp_sub]
    congr 2; ring
  have h_inf : Tendsto (fun T : ℝ≥0 => ‖twoPointRatio e En hEn O_jump O_id (e 0 + e 1) (e 1) 0 T‖)
      atTop atTop := by
    have hlim : Tendsto (fun T : ℝ≥0 => Real.exp ((T : ℝ) / 2)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        ((NNReal.tendsto_coe_atTop.mpr tendsto_id).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    refine hlim.congr fun T => ?_
    rw [(h_part2 T).2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact ⟨h_part1, h_vac, h_part2, h_inf⟩

/-! ## Section 2: Band-Limited Polynomial-Growth Unbounded Observables -/

/-- Scalar damping bound: `exp(-Δ t) * Δ^p ≤ p! / t^p` for all `Δ ≥ 0`, `t > 0`, `p : ℕ`. -/
lemma exp_neg_mul_pow_le {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht : 0 < t) (p : ℕ) :
    Real.exp (-Δ * t) * Δ ^ p ≤ (p.factorial : ℝ) / t ^ p := by
  have hexp : (Δ * t) ^ p / (p.factorial : ℝ) ≤ Real.exp (Δ * t) :=
    Real.pow_div_factorial_le_exp (Δ * t) (by positivity) p
  have hfac : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
  rw [mul_pow] at hexp
  have h1 : Δ ^ p * t ^ p ≤ (p.factorial : ℝ) * Real.exp (Δ * t) := by
    have h := (div_le_iff₀ hfac).mp hexp; linarith
  rw [le_div_iff₀ (pow_pos ht p), neg_mul, Real.exp_neg]
  calc (Real.exp (Δ * t))⁻¹ * Δ ^ p * t ^ p
      = (Real.exp (Δ * t))⁻¹ * (Δ ^ p * t ^ p) := by ring
    _ ≤ (Real.exp (Δ * t))⁻¹ * ((p.factorial : ℝ) * Real.exp (Δ * t)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = (p.factorial : ℝ) := by field_simp [(Real.exp_pos _).ne']

/-- Two-sided energy damping bound (depends ONLY on `E 0 ≤ E m, E n` and `t > 0`). -/
lemma poly_two_sided_damp_le {E0 Em En t : ℝ} (hm : E0 ≤ Em) (hn : E0 ≤ En) (ht : 0 < t) (p : ℕ) :
    Real.exp (-(Em - E0) * t) * (1 + |Em| ^ p + |En| ^ p) * Real.exp (-(En - E0) * t) ≤
      1 + 2 ^ (p + 1) * (|E0| ^ p + (p.factorial : ℝ) / t ^ p) := by
  have hΔm : 0 ≤ Em - E0 := sub_nonneg.mpr hm
  have hΔn : 0 ≤ En - E0 := sub_nonneg.mpr hn
  have hem : Real.exp (-(Em - E0) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hen : Real.exp (-(En - E0) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow : ∀ x Δ : ℝ, 0 ≤ Δ → x = E0 + Δ → |x| ^ p ≤ 2 ^ p * (|E0| ^ p + Δ ^ p) := by
    intro x Δ hΔ hx
    have htri : |x| ≤ |E0| + Δ := by rw [hx]; exact (abs_add_le E0 Δ).trans (by rw [abs_of_nonneg hΔ])
    have hmax : |E0| + Δ ≤ 2 * max |E0| Δ := by linarith [le_max_left |E0| Δ, le_max_right |E0| Δ]
    have h1 : |x| ^ p ≤ (2 * max |E0| Δ) ^ p := pow_le_pow_left₀ (abs_nonneg _) (htri.trans hmax) p
    rw [mul_pow] at h1
    have h2 : (max |E0| Δ) ^ p ≤ |E0| ^ p + Δ ^ p := by
      rcases max_choice |E0| Δ with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (pow_nonneg hΔ p)
      · exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) p)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hEm_pow := hpow Em (Em - E0) hΔm (by ring)
  have hEn_pow := hpow En (En - E0) hΔn (by ring)
  have hdm := exp_neg_mul_pow_le hΔm ht p
  have hdn := exp_neg_mul_pow_le hΔn ht p
  have h1 : Real.exp (-(Em - E0) * t) * |Em| ^ p * Real.exp (-(En - E0) * t) ≤
      2 ^ p * (|E0| ^ p + (p.factorial : ℝ) / t ^ p) := by
    calc _ ≤ Real.exp (-(Em - E0) * t) * |Em| ^ p * 1 :=
          mul_le_mul_of_nonneg_left hen (by positivity)
      _ = Real.exp (-(Em - E0) * t) * |Em| ^ p := mul_one _
      _ ≤ Real.exp (-(Em - E0) * t) * (2 ^ p * (|E0| ^ p + (Em - E0) ^ p)) :=
          mul_le_mul_of_nonneg_left hEm_pow (Real.exp_pos _).le
      _ = 2 ^ p * (Real.exp (-(Em - E0) * t) * |E0| ^ p + Real.exp (-(Em - E0) * t) * (Em - E0) ^ p) := by ring
      _ ≤ 2 ^ p * (1 * |E0| ^ p + (p.factorial : ℝ) / t ^ p) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hem (by positivity)) hdm) (by positivity)
      _ = _ := by ring
  have h2 : Real.exp (-(Em - E0) * t) * |En| ^ p * Real.exp (-(En - E0) * t) ≤
      2 ^ p * (|E0| ^ p + (p.factorial : ℝ) / t ^ p) := by
    calc _ ≤ 1 * |En| ^ p * Real.exp (-(En - E0) * t) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hem (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (-(En - E0) * t) * |En| ^ p := by ring
      _ ≤ Real.exp (-(En - E0) * t) * (2 ^ p * (|E0| ^ p + (En - E0) ^ p)) :=
          mul_le_mul_of_nonneg_left hEn_pow (Real.exp_pos _).le
      _ = 2 ^ p * (Real.exp (-(En - E0) * t) * |E0| ^ p + Real.exp (-(En - E0) * t) * (En - E0) ^ p) := by ring
      _ ≤ 2 ^ p * (1 * |E0| ^ p + (p.factorial : ℝ) / t ^ p) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hen (by positivity)) hdn) (by positivity)
      _ = _ := by ring
  have h0 : Real.exp (-(Em - E0) * t) * 1 * Real.exp (-(En - E0) * t) ≤ 1 := by
    have := mul_le_mul hem hen (Real.exp_pos _).le zero_le_one; linarith
  have hexpand : Real.exp (-(Em - E0) * t) * (1 + |Em| ^ p + |En| ^ p) * Real.exp (-(En - E0) * t) =
      Real.exp (-(Em - E0) * t) * 1 * Real.exp (-(En - E0) * t) +
      Real.exp (-(Em - E0) * t) * |Em| ^ p * Real.exp (-(En - E0) * t) +
      Real.exp (-(Em - E0) * t) * |En| ^ p * Real.exp (-(En - E0) * t) := by ring
  rw [hexpand, pow_succ]
  linarith

lemma shift_index_injective (d : ℤ) :
    Function.Injective (fun m : {m : ℕ // 0 ≤ (m : ℤ) + d} => ((m.1 : ℤ) + d).toNat) := by
  rintro ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ heq
  dsimp only at heq
  apply Subtype.ext
  dsimp only
  omega

lemma summable_shift_indicator (d : ℤ) {f : ℕ → ℝ} (hf : Summable f) :
    Summable fun m : ℕ => if 0 ≤ (m : ℤ) + d then f ((m : ℤ) + d).toNat else 0 := by
  let g : ℕ → ℝ := fun m => f ((m : ℤ) + d).toNat
  have hsub : Summable (g ∘ (Subtype.val : {m : ℕ // 0 ≤ (m : ℤ) + d} → ℕ)) :=
    hf.comp_injective (shift_index_injective d)
  have hind : Summable (Set.indicator {m : ℕ | 0 ≤ (m : ℤ) + d} g) :=
    (summable_subtype_iff_indicator (s := {m : ℕ | 0 ≤ (m : ℤ) + d}) (f := g)).mp hsub
  exact hind.congr fun m => by simp [Set.indicator, g]

lemma tsum_shift_indicator_le (d : ℤ) {f : ℕ → ℝ} (hf : Summable f) (hnn : ∀ k, 0 ≤ f k) :
    (∑' m : ℕ, if 0 ≤ (m : ℤ) + d then f ((m : ℤ) + d).toNat else 0) ≤ ∑' k : ℕ, f k := by
  let s : Set ℕ := {m : ℕ | 0 ≤ (m : ℤ) + d}
  let g : ℕ → ℝ := fun m => f ((m : ℤ) + d).toNat
  have hind : (∑' m : ℕ, if 0 ≤ (m : ℤ) + d then f ((m : ℤ) + d).toNat else 0) =
      ∑' m : s, g m := by
    rw [tsum_subtype s g]
    exact tsum_congr fun m => by simp [Set.indicator, s, g]
  rw [hind]
  exact tsum_comp_le_tsum_of_inj hf hnn (shift_index_injective d)

lemma lp_finset_sum_apply {ι : Type*} (s : Finset ι) (f : ι → lp (fun _ : ℕ => ℂ) 2) (m : ℕ) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

/-- Shift a sequence in `ℓ²(ℕ, ℂ)` by `d : ℤ`: `(S_d x)_m = c_m * x_{m + d}` (zero when `m + d < 0`). -/
def shiftedDiagL2 (d : ℤ) (c : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ m, ‖c m‖ ≤ M) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  let F : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
    { toFun := fun x =>
        ⟨fun m => if h : 0 ≤ (m : ℤ) + d then c m * x ((m : ℤ) + d).toNat else 0, by
          apply memℓp_gen
          simp only [ENNReal.toReal_ofNat, Real.rpow_two]
          have hx2 : Summable fun k : ℕ => ‖x k‖ ^ 2 := by
            have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
            simpa using h
          have hmaj : Summable fun m : ℕ =>
              M ^ 2 * (if 0 ≤ (m : ℤ) + d then ‖x ((m : ℤ) + d).toNat‖ ^ 2 else 0) :=
            (summable_shift_indicator d hx2).mul_left (M ^ 2)
          refine hmaj.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_)
          split_ifs with h
          · rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc m) 2) (sq_nonneg _)
          · simp⟩
      map_add' := fun x y => by
        apply lp.ext; funext m
        change (if h : 0 ≤ (m : ℤ) + d then c m * (x + y) ((m : ℤ) + d).toNat else 0) =
          (if h : 0 ≤ (m : ℤ) + d then c m * x ((m : ℤ) + d).toNat else 0) +
          (if h : 0 ≤ (m : ℤ) + d then c m * y ((m : ℤ) + d).toNat else 0)
        rw [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp [mul_add]
      map_smul' := fun a x => by
        apply lp.ext; funext m
        change (if h : 0 ≤ (m : ℤ) + d then c m * (a • x) ((m : ℤ) + d).toNat else 0) =
          a * (if h : 0 ≤ (m : ℤ) + d then c m * x ((m : ℤ) + d).toNat else 0)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp [mul_left_comm] }
  LinearMap.mkContinuous F M fun x => by
    have hnorm : ∀ y : lp (fun _ : ℕ => ℂ) 2, ‖y‖ ^ 2 = ∑' m : ℕ, ‖y m‖ ^ 2 := fun y => by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    have hle_sq : ‖F x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [hnorm (F x), mul_pow, hnorm x, ← tsum_mul_left]
      have hx2 : Summable fun k : ℕ => ‖x k‖ ^ 2 := by
        have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa using h
      have hsum_r : Summable fun m : ℕ =>
          M ^ 2 * (if 0 ≤ (m : ℤ) + d then ‖x ((m : ℤ) + d).toNat‖ ^ 2 else 0) :=
        (summable_shift_indicator d hx2).mul_left (M ^ 2)
      have hpt : ∀ m : ℕ, ‖(F x) m‖ ^ 2 ≤
          M ^ 2 * (if 0 ≤ (m : ℤ) + d then ‖x ((m : ℤ) + d).toNat‖ ^ 2 else 0) := fun m => by
        change ‖if h : 0 ≤ (m : ℤ) + d then c m * x ((m : ℤ) + d).toNat else 0‖ ^ 2 ≤ _
        split_ifs with h
        · rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc m) 2) (sq_nonneg _)
        · simp
      have hsum_l : Summable fun m : ℕ => ‖(F x) m‖ ^ 2 :=
        hsum_r.of_nonneg_of_le (fun _ => sq_nonneg _) hpt
      have hstep1 := hsum_l.tsum_le_tsum hpt hsum_r
      have hstep2 : (∑' m : ℕ, M ^ 2 * (if 0 ≤ (m : ℤ) + d then ‖x ((m : ℤ) + d).toNat‖ ^ 2 else 0)) ≤
          ∑' k : ℕ, M ^ 2 * ‖x k‖ ^ 2 := by
        rw [tsum_mul_left, tsum_mul_left]
        exact mul_le_mul_of_nonneg_left
          (tsum_shift_indicator_le d (f := fun k => ‖x k‖ ^ 2) hx2 fun k => sq_nonneg ‖x k‖)
          (sq_nonneg M)
      exact hstep1.trans hstep2
    by_contra hlt
    push Not at hlt
    have hsq_lt : (M * ‖x‖) ^ 2 < ‖F x‖ ^ 2 :=
      pow_lt_pow_left₀ hlt (mul_nonneg hM (norm_nonneg x)) (by norm_num)
    exact not_lt.mpr hle_sq hsq_lt

/-- Transport `shiftedDiagL2` to `H` via `e.repr`. -/
def shiftedDiagOp (d : ℤ) (c : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ m, ‖c m‖ ≤ M) : H →L[ℂ] H :=
  e.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((shiftedDiagL2 d c M hM hc).comp e.repr.toLinearIsometry.toContinuousLinearMap)

lemma coeff_shiftedDiagOp (d : ℤ) (c : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hc : ∀ m, ‖c m‖ ≤ M)
    (v : H) (m : ℕ) :
    e.repr (shiftedDiagOp e d c M hM hc v) m =
      if h : 0 ≤ (m : ℤ) + d then c m * e.repr v ((m : ℤ) + d).toNat else 0 := by
  unfold shiftedDiagOp shiftedDiagL2
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Strong operator convergence of `shiftedDiagOp` under uniform bound + pointwise convergence. -/
lemma shiftedDiagOp_sot_tendsto {ι : Type*} {l : Filter ι} (d : ℤ)
    (c : ι → ℕ → ℂ) (c0 : ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hc : ∀ i m, ‖c i m‖ ≤ M) (hc0 : ∀ m, ‖c0 m‖ ≤ M)
    (hlim : ∀ m, Tendsto (fun i => c i m) l (𝓝 (c0 m))) (v : H) :
    Tendsto (fun i => shiftedDiagOp e d (c i) M hM (hc i) v) l
      (𝓝 (shiftedDiagOp e d c0 M hM hc0 v)) := by
  let F (i : ι) (m : ℕ) : ℝ :=
    ‖e.repr (shiftedDiagOp e d (c i) M hM (hc i) v - shiftedDiagOp e d c0 M hM hc0 v) m‖ ^ 2
  have hF_eq : ∀ i m, F i m =
      if h : 0 ≤ (m : ℤ) + d then ‖c i m - c0 m‖ ^ 2 * ‖e.repr v ((m : ℤ) + d).toNat‖ ^ 2 else 0 := fun i m => by
    dsimp only [F]
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, coeff_shiftedDiagOp, coeff_shiftedDiagOp]
    split_ifs with h
    · rw [← sub_mul, norm_mul, mul_pow]
    · simp
  have hmaj : Summable fun m : ℕ =>
      (2 * M) ^ 2 * (if 0 ≤ (m : ℤ) + d then ‖e.repr v ((m : ℤ) + d).toNat‖ ^ 2 else 0) := by
    have hv2 : Summable fun k : ℕ => ‖e.repr v k‖ ^ 2 := by
      simpa only [HilbertBasis.repr_apply_apply] using e.summable_norm_inner_sq v
    exact (summable_shift_indicator d hv2).mul_left ((2 * M) ^ 2)
  have htsum : Tendsto (fun i => ∑' m, F i m) l (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hmaj
    · intro m
      simp_rw [hF_eq]
      split_ifs with h
      · have h0 : Tendsto (fun i => ‖c i m - c0 m‖ ^ 2 * ‖e.repr v ((m : ℤ) + d).toNat‖ ^ 2) l
            (𝓝 (‖c0 m - c0 m‖ ^ 2 * ‖e.repr v ((m : ℤ) + d).toNat‖ ^ 2)) :=
          (((hlim m).sub_const (c0 m)).norm.pow 2).mul_const _
        simpa using h0
      · exact tendsto_const_nhds
    · refine Eventually.of_forall fun i m => ?_
      rw [hF_eq, Real.norm_of_nonneg (by split_ifs <;> positivity)]
      split_ifs with h
      · have hdiff : ‖c i m - c0 m‖ ≤ 2 * M :=
          (norm_sub_le _ _).trans (by linarith [hc i m, hc0 m])
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdiff 2) (sq_nonneg _)
      · simp
  have heq : ∀ i, ∑' m, F i m = ‖shiftedDiagOp e d (c i) M hM (hc i) v -
      shiftedDiagOp e d c0 M hM hc0 v‖ ^ 2 := fun i => by
    simpa only [F, HilbertBasis.repr_apply_apply] using
      e.tsum_norm_inner_sq (shiftedDiagOp e d (c i) M hM (hc i) v - shiftedDiagOp e d c0 M hM hc0 v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [heq, tsum_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using htsum.sqrt

/-- A band-limited (possibly unbounded) observable with polynomial energy growth in the basis `e`. -/
structure BandLimitedPolyOp (E : ℕ → ℝ) where
  a : ℕ → ℕ → ℂ
  B : ℕ
  C : ℝ
  p : ℕ
  hC : 0 ≤ C
  hband : ∀ m n : ℕ, B < Int.natAbs ((m : ℤ) - (n : ℤ)) → a m n = 0
  hpoly : ∀ m n : ℕ, ‖a m n‖ ≤ C * (1 + |E m| ^ p + |E n| ^ p)

namespace BandLimitedPolyOp

variable {E} (O : BandLimitedPolyOp E)

def dampBound (t : ℝ) : ℝ :=
  O.C * (1 + 2 ^ (O.p + 1) * (|E 0| ^ O.p + (O.p.factorial : ℝ) / t ^ O.p))

lemma dampBound_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ O.dampBound t := by
  unfold dampBound; have := O.hC; positivity

lemma damped_entry_le (hE : ∀ n, E 0 ≤ E n) {t : ℝ} (ht : 0 < t) (m n : ℕ) :
    ‖((Real.exp (-((E m - E 0) * t)) : ℝ) : ℂ) * O.a m n *
      ((Real.exp (-((E n - E 0) * t)) : ℝ) : ℂ)‖ ≤ O.dampBound t := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-((E m - E 0) * t)) * ‖O.a m n‖ * Real.exp (-((E n - E 0) * t)) ≤
      Real.exp (-((E m - E 0) * t)) * (O.C * (1 + |E m| ^ O.p + |E n| ^ O.p)) *
        Real.exp (-((E n - E 0) * t)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (O.hpoly m n) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have h2 := poly_two_sided_damp_le (hE m) (hE n) ht O.p
  have h3 := mul_le_mul_of_nonneg_left h2 O.hC
  have heq : Real.exp (-((E m - E 0) * t)) * (O.C * (1 + |E m| ^ O.p + |E n| ^ O.p)) *
      Real.exp (-((E n - E 0) * t)) =
      O.C * (Real.exp (-(E m - E 0) * t) * (1 + |E m| ^ O.p + |E n| ^ O.p) *
        Real.exp (-(E n - E 0) * t)) := by ring_nf
  unfold dampBound; linarith

/-- Shifted bounded two-sided damped operator `U_shift(T/2) O U_shift(T/2) : H →L[ℂ] H` for `T > 0`. -/
def shiftedDampedOp (hE : ∀ n, E 0 ≤ E n) (T : ℝ≥0) (hT : 0 < T) : H →L[ℂ] H :=
  ∑ d ∈ Finset.Icc (-(O.B : ℤ)) (O.B : ℤ),
    shiftedDiagOp e d
      (fun m => if h : 0 ≤ (m : ℤ) + d then
        ((Real.exp (-((E m - E 0) * ((T : ℝ) / 2))) : ℝ) : ℂ) *
          O.a m ((m : ℤ) + d).toNat *
          ((Real.exp (-((E ((m : ℤ) + d).toNat - E 0) * ((T : ℝ) / 2))) : ℝ) : ℂ)
        else 0)
      (O.dampBound ((T : ℝ) / 2))
      (O.dampBound_nonneg (by have : (0 : ℝ) < T := hT; positivity))
      (fun m => by
        split_ifs
        · exact O.damped_entry_le hE (by have : (0 : ℝ) < T := hT; positivity) _ _
        · rw [norm_zero]; exact O.dampBound_nonneg (by have : (0 : ℝ) < T := hT; positivity))

/-- Unshifted bounded two-sided damped operator `U(T/2) O U(T/2) : H →L[ℂ] H` for `T > 0`. -/
def dampedOp (hE : ∀ n, E 0 ≤ E n) (T : ℝ≥0) (hT : 0 < T) : H →L[ℂ] H :=
  ((Real.exp (-(E 0 * (T : ℝ))) : ℝ) : ℂ) • O.shiftedDampedOp e hE T hT

/-- Exact matrix elements `⟪e m, dampedOp T hT (e n)⟫_ℂ = exp(-E_m T/2) a_{m,n} exp(-E_n T/2)`. -/
theorem dampedOp_matrix_elem (hE : ∀ n, E 0 ≤ E n) (T : ℝ≥0) (hT : 0 < T) (m n : ℕ) :
    ⟪e m, O.dampedOp e hE T hT (e n)⟫_ℂ =
      ((Real.exp (-(E m * ((T : ℝ) / 2))) : ℝ) : ℂ) * O.a m n *
        ((Real.exp (-(E n * ((T : ℝ) / 2))) : ℝ) : ℂ) := by
  rw [← e.repr_apply_apply, dampedOp, smul_apply, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, shiftedDampedOp, sum_apply, map_sum, lp_finset_sum_apply]
  simp_rw [coeff_shiftedDiagOp]
  have hsum_eq : (∑ d ∈ Finset.Icc (-(O.B : ℤ)) (O.B : ℤ),
      if h : 0 ≤ (m : ℤ) + d then
        (if h : 0 ≤ (m : ℤ) + d then
          ((Real.exp (-((E m - E 0) * ((T : ℝ) / 2))) : ℝ) : ℂ) *
            O.a m ((m : ℤ) + d).toNat *
            ((Real.exp (-((E ((m : ℤ) + d).toNat - E 0) * ((T : ℝ) / 2))) : ℝ) : ℂ)
        else 0) * e.repr (e n) ((m : ℤ) + d).toNat
      else 0) =
      ∑ d ∈ Finset.Icc (-(O.B : ℤ)) (O.B : ℤ),
        if d = (n : ℤ) - (m : ℤ) then
          ((Real.exp (-((E m - E 0) * ((T : ℝ) / 2))) : ℝ) : ℂ) * O.a m n *
            ((Real.exp (-((E n - E 0) * ((T : ℝ) / 2))) : ℝ) : ℂ)
        else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with h1 h2 h2
    · have hto : ((m : ℤ) + d).toNat = n := by omega
      rw [hto, e.repr_self, lp.single_apply, Pi.single_eq_same, mul_one]
    · have hne : ((m : ℤ) + d).toNat ≠ n := by omega
      rw [e.repr_self, lp.single_apply, Pi.single_eq_of_ne hne, mul_zero]
    · omega
    · rfl
  rw [hsum_eq, Finset.sum_ite_eq']
  by_cases hmem : (n : ℤ) - (m : ℤ) ∈ Finset.Icc (-(O.B : ℤ)) (O.B : ℤ)
  · rw [ite_eq_left_iff.mpr (fun h => absurd hmem h)]
    have hcoeff : ((Real.exp (-(E 0 * (T : ℝ))) : ℝ) : ℂ) *
        (((Real.exp (-((E m - E 0) * ((T : ℝ) / 2))) : ℝ) : ℂ) * O.a m n *
          ((Real.exp (-((E n - E 0) * ((T : ℝ) / 2))) : ℝ) : ℂ)) =
        ((Real.exp (-(E m * ((T : ℝ) / 2))) : ℝ) : ℂ) * O.a m n *
          ((Real.exp (-(E n * ((T : ℝ) / 2))) : ℝ) : ℂ) := by
      have hexp : Real.exp (-(E 0 * (T : ℝ))) * Real.exp (-((E m - E 0) * ((T : ℝ) / 2))) *
          Real.exp (-((E n - E 0) * ((T : ℝ) / 2))) =
          Real.exp (-(E m * ((T : ℝ) / 2))) * Real.exp (-(E n * ((T : ℝ) / 2))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hc := congrArg (fun r : ℝ => (r : ℂ) * O.a m n) hexp
      simp only [Complex.ofReal_mul] at hc
      linear_combination hc
    exact hcoeff
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hmem), mul_zero]
    have hgt : O.B < Int.natAbs ((m : ℤ) - (n : ℤ)) := by
      rw [Finset.mem_Icc] at hmem; omega
    rw [O.hband m n hgt, mul_zero, zero_mul]

/-- Bounded ground-space compression `O₀ = P₀ O P₀ : H →L[ℂ] H`. -/
def groundCompression : H →L[ℂ] H :=
  ∑ d ∈ Finset.Icc (-(O.B : ℤ)) (O.B : ℤ),
    shiftedDiagOp e d
      (fun m => if h : 0 ≤ (m : ℤ) + d then
        if E m = E 0 ∧ E ((m : ℤ) + d).toNat = E 0 then O.a m ((m : ℤ) + d).toNat else 0
        else 0)
      (O.C * (1 + 2 * |E 0| ^ O.p))
      (by have := O.hC; positivity)
      (fun m => by
        split_ifs with h1 h2
        · have hle := O.hpoly m ((m : ℤ) + d).toNat
          rw [h2.1, h2.2] at hle; linarith
        · rw [norm_zero]; have := O.hC; positivity
        · rw [norm_zero]; have := O.hC; positivity)

/-- **Normalized ratio convergence for unbounded band-limited polynomial-growth observables:**
For any `O : BandLimitedPolyOp E` and boundary vectors with `⟪ground e E x, ground e E y⟫_ℂ ≠ 0`,
the normalized ratio `⟪x, U(T/2) O U(T/2) y⟫ / ⟪x, U(T) y⟫` converges as `T → +∞` to
`⟪ground e E x, O.groundCompression e (ground e E y)⟫_ℂ / ⟪ground e E x, ground e E y⟫_ℂ`. -/
theorem ratio_tendsto (hE : ∀ n, E 0 ≤ E n) (x y : H)
    (h : ⟪ground e E x, ground e E y⟫_ℂ ≠ 0) :
    (∀ᶠ T : ℝ≥0 in atTop, denominator e E hE x y T ≠ 0) ∧
    Tendsto (fun T : ℝ≥0 =>
        if hT : 0 < T then ⟪x, O.dampedOp e hE T hT y⟫_ℂ / denominator e E hE x y T else 0)
      atTop
      (𝓝 (⟪ground e E x, O.groundCompression e (ground e E y)⟫_ℂ /
        ⟪ground e E x, ground e E y⟫_ℂ)) := by
  have hx := shifted_limit e E hE x
  have hy := shifted_limit e E hE y
  have hd := hx.inner (𝕜 := ℂ) hy
  refine ⟨?_, ?_⟩
  · filter_upwards [hd.eventually_ne h] with T hT
    rw [shifted_inner] at hT; exact right_ne_zero_of_mul hT
  -- Prove `O.shiftedDampedOp e hE T hT y → O.groundCompression e y` in norm as `T → +∞`
  set M0 : ℝ := O.dampBound 1
  have hM0 : 0 ≤ M0 := O.dampBound_nonneg zero_lt_one
  have hsot : Tendsto (fun T : ℝ≥0 =>
      if hT : 0 < T then O.shiftedDampedOp e hE T hT y else 0) atTop (𝓝 (O.groundCompression e y)) := by
    let termT (d : ℤ) (T : ℝ≥0) : H :=
      shiftedDiagOp e d
        (fun m => if h : 0 ≤ (m : ℤ) + d then
          ((Real.exp (-((E m - E 0) * ((max T 2 : ℝ≥0) : ℝ) / 2)) : ℝ) : ℂ) *
            O.a m ((m : ℤ) + d).toNat *
            ((Real.exp (-((E ((m : ℤ) + d).toNat - E 0) * ((max T 2 : ℝ≥0) : ℝ) / 2)) : ℝ) : ℂ)
          else 0)
        M0 hM0
        (fun m => by
          split_ifs
          · have hge1 : (1 : ℝ) ≤ ((max T 2 : ℝ≥0) : ℝ) / 2 := by
              have : (2 : ℝ) ≤ ((max T 2 : ℝ≥0) : ℝ) := by exact_mod_cast le_max_right T 2
              linarith
            have h1 := O.damped_entry_le hE (by positivity : 0 < ((max T 2 : ℝ≥0) : ℝ) / 2)
              m ((m : ℤ) + d).toNat
            have hmono : O.dampBound (((max T 2 : ℝ≥0) : ℝ) / 2) ≤ M0 := by
              dsimp only [M0, dampBound]
              have hdiv : (O.p.factorial : ℝ) / (((max T 2 : ℝ≥0) : ℝ) / 2) ^ O.p ≤
                  (O.p.factorial : ℝ) / 1 ^ O.p := by
                apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                exact pow_le_pow_left₀ zero_le_one hge1 O.p
              have h1' : 2 ^ (O.p + 1) * (|E 0| ^ O.p + (O.p.factorial : ℝ) / (((max T 2 : ℝ≥0) : ℝ) / 2) ^ O.p) ≤
                  2 ^ (O.p + 1) * (|E 0| ^ O.p + (O.p.factorial : ℝ) / 1 ^ O.p) :=
                mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) (by positivity)
              exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h1') O.hC
            have harg1 : -((E m - E 0) * ((max T 2 : ℝ≥0) : ℝ) / 2) =
                -((E m - E 0) * (((max T 2 : ℝ≥0) : ℝ) / 2)) := by ring
            have harg2 : -((E ((m : ℤ) + d).toNat - E 0) * ((max T 2 : ℝ≥0) : ℝ) / 2) =
                -((E ((m : ℤ) + d).toNat - E 0) * (((max T 2 : ℝ≥0) : ℝ) / 2)) := by ring
            rw [harg1, harg2]; exact h1.trans hmono
          · rw [norm_zero]; exact hM0)
        y
    let term0 (d : ℤ) : H :=
      shiftedDiagOp e d
        (fun m => if h : 0 ≤ (m : ℤ) + d then
          if E m = E 0 ∧ E ((m : ℤ) + d).toNat = E 0 then O.a m ((m : ℤ) + d).toNat else 0
          else 0)
        M0 hM0
        (fun m => by
          split_ifs with h1 h2
          · have hle := O.hpoly m ((m : ℤ) + d).toNat
            rw [h2.1, h2.2] at hle
            have h2p : (2 : ℝ) ≤ 2 ^ (O.p + 1) := by
              rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ O.p := one_le_pow₀ (by norm_num); linarith
            have hfac_nn : 0 ≤ (O.p.factorial : ℝ) / (1 : ℝ) ^ O.p := by positivity
            have hstep : 1 + |E 0| ^ O.p + |E 0| ^ O.p ≤
                1 + 2 ^ (O.p + 1) * (|E 0| ^ O.p + (O.p.factorial : ℝ) / (1 : ℝ) ^ O.p) := by
              have : 2 * |E 0| ^ O.p ≤ 2 ^ (O.p + 1) * |E 0| ^ O.p :=
                mul_le_mul_of_nonneg_right h2p (by positivity)
              nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (O.p + 1)) hfac_nn]
            exact hle.trans (mul_le_mul_of_nonneg_left hstep O.hC)
          · rw [norm_zero]; exact hM0
          · rw [norm_zero]; exact hM0)
        y
    have hterm_lim : ∀ d : ℤ, Tendsto (termT d) atTop (𝓝 (term0 d)) := fun d => by
      refine shiftedDiagOp_sot_tendsto e d _ _ M0 hM0 _ _ (fun m => ?_) y
      split_ifs with h1 h2
      · simp only [h2.1, h2.2, sub_self, zero_mul, neg_zero, zero_div, Real.exp_zero,
          Complex.ofReal_one, one_mul, mul_one]
        exact tendsto_const_nhds
      · have hpos : 0 < (E m - E 0) + (E ((m : ℤ) + d).toNat - E 0) := by
          have hm0 := sub_nonneg.mpr (hE m)
          have hn0 := sub_nonneg.mpr (hE ((m : ℤ) + d).toNat)
          by_contra hle; push Not at hle
          exact h2 ⟨by linarith, by linarith⟩
        have hT2 : Tendsto (fun T : ℝ≥0 => ((max T 2 : ℝ≥0) : ℝ) / 2) atTop atTop :=
          ((NNReal.tendsto_coe_atTop.mpr (tendsto_atTop_mono (fun T => le_max_left T 2) tendsto_id))).atTop_div_const
            (by norm_num : (0 : ℝ) < 2)
        have hexp0 : Tendsto (fun T : ℝ≥0 =>
            Real.exp (-(((E m - E 0) + (E ((m : ℤ) + d).toNat - E 0)) * (((max T 2 : ℝ≥0) : ℝ) / 2))))
            atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (hT2.const_mul_atTop hpos)
        have hc0 : Tendsto (fun T : ℝ≥0 =>
            ((Real.exp (-(((E m - E 0) + (E ((m : ℤ) + d).toNat - E 0)) *
              (((max T 2 : ℝ≥0) : ℝ) / 2))) : ℝ) : ℂ) * O.a m ((m : ℤ) + d).toNat) atTop (𝓝 0) := by
          have h := ((Complex.continuous_ofReal.tendsto 0).comp hexp0).mul_const (O.a m ((m : ℤ) + d).toNat)
          simpa using h
        refine hc0.congr fun T => ?_
        have hre : Real.exp (-((E m - E 0) * ((max T 2 : ℝ≥0) : ℝ) / 2)) *
            Real.exp (-((E ((m : ℤ) + d).toNat - E 0) * ((max T 2 : ℝ≥0) : ℝ) / 2)) =
            Real.exp (-(((E m - E 0) + (E ((m : ℤ) + d).toNat - E 0)) * (((max T 2 : ℝ≥0) : ℝ) / 2))) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← hre, Complex.ofReal_mul]; ring
      · exact tendsto_const_nhds
    have hsum_lim : ∀ s : Finset ℤ,
        Tendsto (fun T : ℝ≥0 => ∑ d ∈ s, termT d T) atTop (𝓝 (∑ d ∈ s, term0 d)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm_lim a).add ih
    have hsum_lim_B := hsum_lim (Finset.Icc (-(O.B : ℤ)) (O.B : ℤ))
    have h0_eq : (∑ d ∈ Finset.Icc (-(O.B : ℤ)) (O.B : ℤ), term0 d) = O.groundCompression e y := by
      unfold groundCompression
      rw [sum_apply]
      refine Finset.sum_congr rfl fun d _ => ?_
      apply e.repr.injective; apply lp.ext; funext m
      dsimp only [term0]
      rw [coeff_shiftedDiagOp, coeff_shiftedDiagOp]
    rw [h0_eq] at hsum_lim_B
    refine hsum_lim_B.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ≥0)] with T hT2
    have hTpos : 0 < T := lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < 2) hT2
    simp only [hTpos, ↓reduceDIte]
    rw [shiftedDampedOp, sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    apply e.repr.injective; apply lp.ext; funext m
    dsimp only [termT]
    rw [coeff_shiftedDiagOp, coeff_shiftedDiagOp, max_eq_left hT2]
    split_ifs <;> [ring_nf; rfl]
  -- Combine numerator `⟪x, shiftedDampedOp y⟫ → ⟪x, O₀ y⟫ = ⟪P₀ x, O₀ P₀ y⟫` with denominator
  have hO0_ground : ⟪x, O.groundCompression e y⟫_ℂ = ⟪ground e E x, O.groundCompression e (ground e E y)⟫_ℂ := by
    rw [← e.tsum_inner_mul_inner x, ← e.tsum_inner_mul_inner (ground e E x)]
    refine tsum_congr fun m => ?_
    rw [← e.repr_apply_apply, ← e.repr_apply_apply, ← inner_conj_symm x (e m),
      ← inner_conj_symm (ground e E x) (e m), ← e.repr_apply_apply, ← e.repr_apply_apply, coeff_ground]
    unfold groundCompression
    simp only [sum_apply, map_sum, lp_finset_sum_apply, coeff_shiftedDiagOp, coeff_ground]
    by_cases hm : E m = E 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd hm h)]; congr 1
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h2.2 h3
      · simp
      · simp
      · rfl
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hm), map_zero, zero_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun d _ => ?_)
      split_ifs with h1 h2
      · exact absurd h2.1 hm
      · simp
      · rfl
  have hnum_lim : Tendsto (fun T : ℝ≥0 =>
      ⟪x, if hT : 0 < T then O.shiftedDampedOp e hE T hT y else 0⟫_ℂ) atTop
      (𝓝 ⟪ground e E x, O.groundCompression e (ground e E y)⟫_ℂ) := by
    rw [← hO0_ground]
    exact (tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hsot
  refine (hnum_lim.div hd h).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  dsimp only [Pi.div_apply]
  simp only [hT, ↓reduceDIte]
  rw [shifted_inner, dampedOp, smul_apply, inner_smul_right]
  have hsc : conj (scale E T) * scale E T = ((Real.exp (E 0 * (T : ℝ)) : ℝ) : ℂ) := by
    unfold scale; simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hinv : ((Real.exp (E 0 * (T : ℝ)) : ℝ) : ℂ)⁻¹ = ((Real.exp (-(E 0 * (T : ℝ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv, ← Real.exp_neg]
  rw [hsc, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hinv]
  ring

end BandLimitedPolyOp

/-! ## Section 3: Super-Exponential Growth Counterexample (`c_n = exp(n²)`, `E_n = n`) -/

/-- **Failure under super-exponential growth (`E_n = n`, `c_n = exp(n²)`):**
1. For every `T > 0`, no bounded linear operator `B : H →L[ℂ] H` satisfies
   `B (e n) = exp(n² - n T) • e n` for all `n`.
2. For the explicit vector `φ = ∑ 2^{-n} e_n ∈ H` (unit ground overlap, strictly positive finite
   denominator for every `T > 0`), the quadratic form series `n ↦ exp(n² - n T) * ‖⟨e_n, φ⟩‖²`
   is NOT summable and its partial sums tend to `+∞` for EVERY `T > 0`. -/
theorem superExp_growth_failure :
    let En : ℕ → ℝ := fun n => (n : ℝ)
    let hEn : ∀ n, En 0 ≤ En n := fun n => by simp [En]
    (∀ T : ℝ, 0 < T → ¬ ∃ B : H →L[ℂ] H, ∀ n : ℕ,
      B (e n) = ((Real.exp ((n : ℝ) ^ 2 - (n : ℝ) * T) : ℝ) : ℂ) • e n) ∧
    (∃ φ : H, ⟪ground e En φ, ground e En φ⟫_ℂ = 1 ∧
      (∀ T : ℝ≥0, denominator e En hEn φ φ T ≠ 0) ∧
      (∀ T : ℝ, 0 < T →
        ¬ Summable (fun n : ℕ => Real.exp ((n : ℝ) ^ 2 - (n : ℝ) * T) * ‖e.repr φ n‖ ^ 2) ∧
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
          Real.exp ((n : ℝ) ^ 2 - (n : ℝ) * T) * ‖e.repr φ n‖ ^ 2) atTop atTop)) := by
  intro En hEn
  constructor
  · intro T hT ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (T + 1) ‖B‖)
    have hnT : T + 1 < (n : ℝ) := (le_max_left _ _).trans_lt hn
    have hnB : ‖B‖ < (n : ℝ) := (le_max_right _ _).trans_lt hn
    have hnorm : ‖B (e n)‖ ≤ ‖B‖ := by
      have := B.le_opNorm (e n); rwa [e.orthonormal.norm_eq_one, mul_one] at this
    rw [hB n, norm_smul, e.orthonormal.norm_eq_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hnorm
    have hexp_ge : (n : ℝ) + 1 ≤ Real.exp ((n : ℝ) ^ 2 - (n : ℝ) * T) := by
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 - (n : ℝ) * T := by nlinarith
      exact (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) ^ 2 - (n : ℝ) * T + 1).trans
        (by linarith [Real.add_one_le_exp ((n : ℝ) ^ 2 - (n : ℝ) * T)])
    linarith
  · -- Construct `φ = e.repr.symm (n ↦ 2^{-n})`
    have hmem : Memℓp (fun n : ℕ => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ)) 2 := by
      apply memℓp_gen
      have hterm : (fun n : ℕ => ‖(((1 / 2 : ℝ) ^ n : ℝ) : ℂ)‖ ^ (2 : ENNReal).toReal) =
          fun n : ℕ => (1 / 4 : ℝ) ^ n := funext fun n => by
        rw [ENNReal.toReal_ofNat, Real.rpow_two, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n), ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      rw [hterm]
      exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
    let φ : H := e.repr.symm ⟨fun n => (((1 / 2 : ℝ) ^ n : ℝ) : ℂ), hmem⟩
    have hφ_coeff : ∀ n : ℕ, e.repr φ n = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := fun n => by
      dsimp only [φ]; rw [LinearIsometryEquiv.apply_symm_apply]
    have hgφ : ground e En φ = e 0 := by
      apply e.repr.injective; apply lp.ext; funext n
      rw [coeff_ground, hφ_coeff, e.repr_self]
      by_cases hn : n = 0
      · simp [hn, En]
      · simp [lp.single_apply, hn, En]
    refine ⟨φ, by rw [hgφ, orthonormal_iff_ite.mp e.orthonormal]; simp, fun T => ?_, fun T hT => ?_⟩
    · have hden_pos : 0 < (denominator e En hEn φ φ T).re := by
        rw [denominator, ← e.tsum_inner_mul_inner]
        have hsum : Summable (fun n : ℕ => ⟪φ, e n⟫_ℂ * ⟪e n, evolution e En hEn T T.coe_nonneg φ⟫_ℂ) :=
          e.summable_inner_mul_inner φ (evolution e En hEn T T.coe_nonneg φ)
        rw [Complex.re_tsum hsum]
        have hterm : ∀ n : ℕ, (⟪φ, e n⟫_ℂ * ⟪e n, evolution e En hEn T T.coe_nonneg φ⟫_ℂ).re =
            Real.exp (-((n : ℝ) * (T : ℝ))) * ((1 / 2 : ℝ) ^ n) ^ 2 := fun n => by
          rw [← inner_conj_symm φ (e n), ← e.repr_apply_apply, ← e.repr_apply_apply,
            coeff_evolution, hφ_coeff]
          simp only [weight, En, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        simp_rw [hterm]
        have hre_sum : Summable (fun n : ℕ => Real.exp (-((n : ℝ) * (T : ℝ))) * ((1 / 2 : ℝ) ^ n) ^ 2) := by
          have := Complex.reCLM.summable hsum
          simpa [hterm] using this
        have h0 : 0 < Real.exp (-(((0 : ℕ) : ℝ) * (T : ℝ))) * ((1 / 2 : ℝ) ^ 0) ^ 2 := by norm_num
        exact lt_of_lt_of_le h0 (hre_sum.le_tsum 0 fun k _ => by positivity)
      intro hz; rw [hz, Complex.zero_re] at hden_pos; linarith
    · -- For `n ≥ ⌈T⌉ + 3`, each term is `≥ 1`!
      set N0 : ℕ := Nat.ceil T + 3
      have hge1 : ∀ n : ℕ, N0 ≤ n →
          1 ≤ Real.exp ((n : ℝ) ^ 2 - (n : ℝ) * T) * ‖e.repr φ n‖ ^ 2 := fun n hn => by
        rw [hφ_coeff, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _)]
        have h4 : ((1 / 2 : ℝ) ^ n) ^ 2 = (1 / 4 : ℝ) ^ n := by
          rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
        rw [h4, show (n : ℝ) ^ 2 - (n : ℝ) * T = (n : ℝ) * ((n : ℝ) - T) by ring,
          Real.exp_natCast_mul, ← mul_pow]
        have hbase : 1 ≤ Real.exp ((n : ℝ) - T) * (1 / 4 : ℝ) := by
          have hTle : T + 3 ≤ (n : ℝ) := by
            have h1 : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
            have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            dsimp only [N0] at h2; push_cast at h2; linarith
          linarith [Real.add_one_le_exp ((n : ℝ) - T)]
        exact one_le_pow₀ hbase
      constructor
      · intro hsum
        have hlim := hsum.tendsto_atTop_zero
        have hlt := (hlim.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop N0)
        obtain ⟨n, h1, h2⟩ := hlt.exists
        linarith [hge1 n h2]
      · rw [tendsto_atTop_atTop]
        intro B
        refine ⟨N0 + Nat.ceil (max B 0), fun N hN => ?_⟩
        have hsub : Finset.Ico N0 N ⊆ Finset.range N := fun k hk =>
          Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hsum_ge : (N - N0 : ℝ) ≤ ∑ n ∈ Finset.range N,
            Real.exp ((n : ℝ) ^ 2 - (n : ℝ) * T) * ‖e.repr φ n‖ ^ 2 := by
          calc (N - N0 : ℝ) = ((N - N0 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]
            _ = ∑ _ ∈ Finset.Ico N0 N, (1 : ℝ) := by simp
            _ ≤ ∑ n ∈ Finset.Ico N0 N, Real.exp ((n : ℝ) ^ 2 - (n : ℝ) * T) * ‖e.repr φ n‖ ^ 2 :=
                Finset.sum_le_sum fun n hn => hge1 n (Finset.mem_Ico.mp hn).1
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        have hB : B ≤ (N - N0 : ℝ) := by
          have h1 : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
          have h2 : (N0 : ℝ) + (Nat.ceil (max B 0) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith [le_max_left B 0]
        linarith

/-! ## Section 4: Provenance Records -/

def t001_82_twoPoint_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Insertion.MultiTimeAndUnbounded.twoPoint_vacuum_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 90
    lineEnd := 93
  }
  assumptions := ["Ai:2022htq#ASSUMP-03"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

def t001_82_unbounded_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Insertion.MultiTimeAndUnbounded.BandLimitedPolyOp.ratio_tendsto"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 104
    lineEnd := 110
  }
  assumptions := ["Ai:2022htq#ASSUMP-03"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

end

end LeanHEP.Topics.StrongCP.Insertion.MultiTimeAndUnbounded
