/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_09
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_17
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# T002-23: Finite-order extensions of signed singular two-point kernels across the origin

Consults `YM.E4`, `YM.Points`, `YM.points`, `YM.conf`, `YM.cubedist`, `YM.spaced`, `YM.basis` in
`YM.Space.Configurations`, `YM.Massive.Fields.Euclidean.smooth` and
`YM.Massive.Fields.Euclidean.capped` in `YM.Massive.Target.Euclidean`, and `YM.Analysis.D`,
`YM.Analysis.cons_jet`, `YM.Analysis.sym_Jet` in `YM.Analysis.SmoothJets`, extending
`T002_09` (`ContactMass`) and `T002_17` (`ReflectionOdd`).

`T002-09` treats finite positive Borel measures on `E4` agreeing on `punctured := ({0} : Set E4)ᶜ`.
Here we take a real or complex kernel `K : E4 → 𝕜` (`[RCLike 𝕜]`, covering both `ℝ` and `ℂ`) that is
continuous on `punctured` and satisfies a polynomial inverse-distance bound
`HasInversePolyBound K m A`: `0 ≤ A` and `‖K x‖ ≤ A * r⁻¹ ^ m` for all `0 < r ≤ 1` and `x : E4`
with `r ≤ cubedist 0 x`. We study `𝕜`-linear functionals `T : TestFn 𝕜 →ₗ[𝕜] 𝕜` on smooth
compactly supported test functions `TestFn 𝕜 := TestFunction (⊤ : Opens E4) 𝕜 ⊤` that have finite
order at most `k : ℕ` (`HasOrderLe k T`) and agree with `K` away from the origin
(`AgreesAwayFromOrigin K T`: `T φ = ∫ x, K x * φ x` whenever `0 ∉ tsupport φ`).

Main results proved (with explicit hypotheses, zero `sorry`, and zero custom axioms):

1. **Norm comparison, pointwise inverse-distance bounds, and bridge to `Fields.Euclidean` (Section 1):**
   - On `E4`, `cubedist 0 x = ‖WithLp.ofLp x‖` (`cubedist_zero_eq_norm_ofLp`) and
     `cubedist 0 x ≤ ‖x‖ ≤ 2 * cubedist 0 x` (`cubedist_zero_le_norm`, `norm_le_two_mul_cubedist_zero`).
   - `HasInversePolyBound K m A` implies `‖K x‖ ≤ A * (cubedist 0 x)⁻¹ ^ m` for
     `0 < cubedist 0 x ≤ 1`, the uniform exterior bound `‖K x‖ ≤ A` for `1 ≤ cubedist 0 x`, and
     the Euclidean bound `‖K x‖ ≤ A * max (2 ^ m * ‖x‖⁻¹ ^ m) 1` on `punctured`
     (`norm_le_euclidean_of_inversePolyBound`).
   - For every `h : Fields.Euclidean S` and any two field insertions `v₁ v₂ : F.W`, the relative
     two-point kernel `twoPointKernel S v₁ v₂ x := S 2 (points ![0, x]) ![v₁, v₂]` satisfies
     `ContinuousOn (twoPointKernel S v₁ v₂) punctured` (via `h.smooth`) and
     `∃ m A, HasInversePolyBound (twoPointKernel S v₁ v₂) m A` (via `h.capped` at `j = 0`).

2. **Multi-indices, monomials, Taylor polynomials, and jet-vanishing MVT bound (Section 2):**
   - Defines `MultiIdx := Axis → ℕ`, `multiDeg α := ∑ a, α a`, `multiIdxLe k`, `multiIdxLt k`,
     proving `(multiIdxLe k).card = Nat.choose (k + 4) 4` (`card_multiIdxLe`).
   - Defines partial derivatives `partialDeriv α f x` via `iteratedFDeriv ℝ (multiDeg α) f x` and
     normalized coordinate monomials `monomial α x := ∏ a, (x a) ^ (α a) / (α a)!`, proving the
     Kronecker delta identity `partialDeriv_monomial_zero`, vanishing of `iteratedFDeriv ℝ j` of
     `monomial α` whenever `multiDeg α < j`, and the unified MVT downward-induction bound
     `norm_iteratedFDeriv_le_of_vanish_zero`.

3. **Exact characterization of differences of two finite-order extensions (Section 3):**
   - If `Δ : TestFn 𝕜 →ₗ[𝕜] 𝕜` has order `≤ k` (`HasOrderLe k Δ`) and is supported at `{0}`
     (`SupportedAtOrigin Δ`), then `Δ φ = 0` whenever `∀ j ≤ k, iteratedFDeriv ℝ j φ 0 = 0`
     (`vanish_of_jet_zero`, via scaled smooth bump functions `ContDiffBump`).
   - **Exact representation and uniqueness (`supportedAtOrigin_iff_exists_unique_coeffs`):**
     `HasOrderLe k Δ ∧ SupportedAtOrigin Δ` holds **if and only if** there exists a unique
     coefficient vector `c : {α // α ∈ multiIdxLe k} → 𝕜` (of dimension `(k + 4).choose 4`:
     `1` for `k = 0`, `5` for `k = 1`, `15` for `k = 2`, ...) such that
     `∀ φ : TestFn 𝕜, Δ φ = ∑ α : {α // α ∈ multiIdxLe k}, c α * partialDeriv α.1 φ 0`.
   - Consequently, any two order-`≤ k` extensions `T₁, T₂` of `K` differ by a unique such linear
     combination `deltaCombo k c` (`extension_sub_exists_unique_coeffs`), and adding any
     `deltaCombo k c` to an order-`≤ k` extension produces another order-`≤ k` extension
     (`isExtensionOfOrder_add_deltaCombo`).

4. **Pairing with a test function equal to `1` near the origin (Section 4):**
   - For any `ψ : TestFn 𝕜` with `IsOneNearOrigin ψ` (`∀ᶠ x in 𝓝 0, ψ x = 1`),
     `partialDeriv α ψ 0 = if α = 0 then 1 else 0`, so for ANY two order-`≤ k` extensions `T₁, T₂`
     with difference coefficients `c`, `T₁ ψ - T₂ ψ = c ⟨0, _⟩` — depending **only** on the
     order-`0` coefficient `c 0` and completely independent of all higher-order coefficients
     (`α ≠ 0`) and of the choice of `ψ` (`extension_sub_apply_isOneNearOrigin`).
   - Fixing `T ψ₀` for a single `ψ₀` with `IsOneNearOrigin ψ₀` uniquely fixes `T ψ` for **every**
     `ψ` with `IsOneNearOrigin ψ` via `T ψ = T ψ₀ + ∫ x, K x * (ψ x - ψ₀ x)` (even without any
     order bound, `pairing_isOneNearOrigin_determined_by_one`).
   - For `k = 0`, fixing `T ψ₀` uniquely determines the entire extension `T`
     (`order_zero_extension_eq_of_isOneNearOrigin`). For `1 ≤ k`, whenever an order-`≤ k` extension
     `T₁` exists, fixing `T ψ` on **all** `ψ` with `IsOneNearOrigin ψ` does **not** fix `T`
     (`higher_order_not_fixed_by_isOneNearOrigin`).
   - Orthogonal / rotational invariance (`O(4)`, hence `SO(4)`) never kills `c 0` (`deltaZero` is
     `O(4)`-invariant, `deltaZero_pullTest`), and for `k ≥ 2` the Laplacian at `0`
     (`laplacianAtZero`) is also `O(4)`-invariant while vanishing on every `IsOneNearOrigin ψ`
     (`laplacianAtZero_pullTest`, `laplacianAtZero_isOneNearOrigin`).

5. **Existence of finite-order extensions via Taylor subtraction and sharp `m = 4` threshold (Section 5):**
   - By dyadic cube-shell decomposition on `E4`, for every `R > 0`, `‖x‖ ^ k * (cubedist 0 x)⁻¹ ^ m`
     is integrable on `cube R` whenever `m ≤ k + 3` (`integrableOn_norm_pow_mul_cubedist_inv_pow`),
     whereas for every `m ≥ 4`, `fun x : E4 => ‖x‖⁻¹ ^ m` is **not** integrable on `Metric.ball 0 1`
     (`not_integrableOn_norm_inv_pow_of_four_le`).
   - **Existence theorem (`taylorExtension_isExtensionOfOrder`, `exists_extension_of_inversePolyBound`):**
     Under `ContinuousOn K punctured` and `HasInversePolyBound K m A`, for every `R > 0` and every
     `k : ℕ` with `m ≤ k + 3` (in particular `k = 0` when `m ≤ 3` and `k = m - 3` when `m ≥ 4`),
     the Taylor-subtracted functional `taylorExtension hcont hK hR hkm` is a genuine
     `IsExtensionOfOrder K k`.
   - Changing the subtraction cube radius from `R₁` to `R₂` (`0 < R₁ ≤ R₂`) shifts
     `taylorExtension hcont hK hR₁ hkm - taylorExtension hcont hK (hR₁.trans_le hR₁₂) hkm` by an
     explicit linear combination of `partialDeriv α · 0` over `α ∈ multiIdxLt k` (order `< k`,
     hence `0` when `k = 0`, `taylorExtension_radius_sub`).
   - **Application to `Fields.Euclidean` (`exists_extension_of_euclidean_twoPointKernel`):** Every
     `h : Fields.Euclidean S` and `v₁ v₂ : F.W` yield `m : ℕ` such that for every `k` with
     `m ≤ k + 3`, `twoPointKernel S v₁ v₂` admits an order-`≤ k` extension on `TestFn ℂ` and any
     two order-`≤ k` extensions differ uniquely by a linear combination of `partialDeriv α · 0`
     (`α ∈ multiIdxLe k`).

6. **Where `T002-17` changes the admissible kernels (Section 6):**
   - Whenever `ContinuousOn K punctured` and `∃ x₀ ∈ punctured, (K x₀).re < 0`, **no** positive
     Borel measure `μ : Measure E4` agrees with `(K ·).re` on real smooth test functions supported
     away from `0` (`no_positive_measure_of_neg_re_point`), regardless of finiteness.
   - Combining `T002_17` (`ReflectionOdd.exists_time_neg`) with `Fields.Euclidean.smooth` and
     `Fields.Euclidean.capped` (`t002_17_changes_admissible_kernels`): for any `h : Fields.Euclidean S`
     and nonzero time-reflection-odd insertion `v : F.W` (`F.adj timeAxis v = -v`, `v ≠ 0`),
     1. `twoPointKernel S v v` is **excluded** from `T002-09`'s positive-measure class (no positive
        Borel measure agrees with `(twoPointKernel S v v ·).re` away from `0`),
     2. `twoPointKernel S v v` **remains admissible** in the signed/complex finite-order class:
        there exists `m : ℕ` such that for every `k : ℕ` with `m ≤ k + 3`, any two order-`≤ k`
        complex extensions differ uniquely by a linear combination over `multiIdxLe k`, and for
        any `ψ` with `IsOneNearOrigin ψ` and any target value `z : ℂ` (or any real target `t : ℝ`
        for `fun x => (twoPointKernel S v v x).re`), there exists an order-`≤ k` extension `T` with
        `T ψ = z` (removing the positive-measure lower bound `μ.real punctured ≤ t` of
        `ContactMass.attainable_total_mass` in `T002_09`).
   - Exhibits both independent obstructions explicitly: a bounded negative kernel (`K_neg x := -1`)
     excluded from positive measures yet admitting order-`0` signed extensions with arbitrary
     `T ψ ∈ ℝ` (`sign_obstruction_example`), and the nonnegative singular kernel `‖x‖⁻¹ ^ 4`
     non-integrable on `Metric.ball 0 1` yet admitting order-`1` extensions (`(multiIdxLe 1).card = 5`)
     with arbitrary `T ψ ∈ ℝ` (`singularity_obstruction_example`).

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_23

noncomputable section

open Finset Function MeasureTheory Metric Set Topology WithLp
open YM YM.Massive YM.Massive.Fields
open LeanHEP.Topics.ContinuumQCD.ContactMass
open LeanHEP.Topics.ContinuumQCD.ReflectionOdd
open scoped BigOperators ContDiff Distributions NNReal ComplexOrder RealInnerProductSpace

/-! ## 1. Norm comparisons, inverse-polynomial bounds, and `Fields.Euclidean` bridge -/

section InversePolyBounds

/-- On `E4`, `cubedist 0 x` equals the `ℓ^∞` norm `‖WithLp.ofLp x‖` on `Axis → ℝ`. -/
theorem cubedist_zero_eq_norm_ofLp (x : E4) : cubedist (0 : E4) x = ‖WithLp.ofLp x‖ := by
  simp [cubedist, dist_eq_norm]

/-- Coordinatewise bound `|x a| ≤ cubedist 0 x` for every `a : Axis`. -/
theorem abs_apply_le_cubedist_zero (x : E4) (a : Axis) : |x a| ≤ cubedist (0 : E4) x := by
  rw [cubedist_zero_eq_norm_ofLp]
  simpa [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp x) a

/-- Lower norm comparison on `E4`: `cubedist 0 x ≤ ‖x‖`. -/
theorem cubedist_zero_le_norm (x : E4) : cubedist (0 : E4) x ≤ ‖x‖ := by
  rw [cubedist_zero_eq_norm_ofLp]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun a => ?_
  simpa using PiLp.norm_apply_le x a

/-- Upper norm comparison on `E4`: `‖x‖ ≤ 2 * cubedist 0 x`. -/
theorem norm_le_two_mul_cubedist_zero (x : E4) : ‖x‖ ≤ 2 * cubedist (0 : E4) x := by
  have hsq : ‖x‖ ^ 2 ≤ (2 * cubedist (0 : E4) x) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ a : Axis, ‖x a‖ ^ 2 ≤ cubedist (0 : E4) x ^ 2 := fun a => by
      have ha : ‖x a‖ ≤ cubedist (0 : E4) x := by
        simpa [Real.norm_eq_abs] using abs_apply_le_cubedist_zero x a
      exact sq_le_sq' (by linarith [norm_nonneg (x a)]) ha
    calc
      ∑ a : Axis, ‖x a‖ ^ 2 ≤ ∑ _a : Axis, cubedist (0 : E4) x ^ 2 :=
        Finset.sum_le_sum fun a _ => hterm a
      _ = 4 * cubedist (0 : E4) x ^ 2 := by simp [Axis]
      _ = (2 * cubedist (0 : E4) x) ^ 2 := by ring
  have hnonneg : 0 ≤ 2 * cubedist (0 : E4) x := by
    rw [cubedist_zero_eq_norm_ofLp]; positivity
  nlinarith [norm_nonneg x]

/-- Positivity of `cubedist 0 x` on `punctured := ({0} : Set E4)ᶜ`. -/
theorem cubedist_zero_pos_of_mem_punctured {x : E4} (hx : x ∈ punctured) :
    0 < cubedist (0 : E4) x := by
  have hne : x ≠ 0 := hx
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hne
  have hle := norm_le_two_mul_cubedist_zero x
  linarith

/-- Polynomial inverse-distance bound in `cubedist` (directly matching `Fields.Euclidean.capped`):
`0 ≤ A` and for every `r ∈ (0, 1]` and `x : E4` with `r ≤ cubedist 0 x`, `‖K x‖ ≤ A * r⁻¹ ^ m`. -/
def HasInversePolyBound {𝕜 : Type*} [NormedField 𝕜] (K : E4 → 𝕜) (m : ℕ) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x : E4, r ≤ cubedist (0 : E4) x → ‖K x‖ ≤ A * r⁻¹ ^ m

/-- Pointwise interior bound for `0 < cubedist 0 x ≤ 1`. -/
theorem norm_le_of_cubedist_le_one {𝕜 : Type*} [NormedField 𝕜] {K : E4 → 𝕜} {m : ℕ} {A : ℝ}
    (hK : HasInversePolyBound K m A) {x : E4} (hpos : 0 < cubedist (0 : E4) x)
    (hle : cubedist (0 : E4) x ≤ 1) :
    ‖K x‖ ≤ A * (cubedist (0 : E4) x)⁻¹ ^ m :=
  hK.2 (cubedist (0 : E4) x) hpos hle x le_rfl

/-- Uniform exterior bound for `1 ≤ cubedist 0 x`. -/
theorem norm_le_of_one_le_cubedist {𝕜 : Type*} [NormedField 𝕜] {K : E4 → 𝕜} {m : ℕ} {A : ℝ}
    (hK : HasInversePolyBound K m A) {x : E4} (hle : 1 ≤ cubedist (0 : E4) x) :
    ‖K x‖ ≤ A := by
  simpa using hK.2 1 zero_lt_one le_rfl x hle

/-- Combined pointwise bound on `punctured` in terms of `cubedist 0 x`. -/
theorem norm_le_cubedist_max {𝕜 : Type*} [NormedField 𝕜] {K : E4 → 𝕜} {m : ℕ} {A : ℝ}
    (hK : HasInversePolyBound K m A) {x : E4} (hx : x ∈ punctured) :
    ‖K x‖ ≤ A * max ((cubedist (0 : E4) x)⁻¹ ^ m) 1 := by
  by_cases h1 : cubedist (0 : E4) x ≤ 1
  · exact (norm_le_of_cubedist_le_one hK (cubedist_zero_pos_of_mem_punctured hx) h1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hK.1)
  · push Not at h1
    exact (norm_le_of_one_le_cubedist hK h1.le).trans <| by
      simpa using mul_le_mul_of_nonneg_left (le_max_right ((cubedist (0 : E4) x)⁻¹ ^ m) 1) hK.1

/-- Euclidean-norm bound on `punctured` under `HasInversePolyBound K m A`:
`‖K x‖ ≤ A * max (2 ^ m * ‖x‖⁻¹ ^ m) 1`. -/
theorem norm_le_euclidean_of_inversePolyBound {𝕜 : Type*} [NormedField 𝕜] {K : E4 → 𝕜}
    {m : ℕ} {A : ℝ} (hK : HasInversePolyBound K m A) {x : E4} (hx : x ∈ punctured) :
    ‖K x‖ ≤ A * max (2 ^ m * ‖x‖⁻¹ ^ m) 1 := by
  have hcb := norm_le_cubedist_max hK hx
  have hcd_pos : 0 < cubedist (0 : E4) x := cubedist_zero_pos_of_mem_punctured hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hinv_le : (cubedist (0 : E4) x)⁻¹ ≤ 2 * ‖x‖⁻¹ := by
    have h2 : ‖x‖ ≤ 2 * cubedist (0 : E4) x := norm_le_two_mul_cubedist_zero x
    rw [← div_eq_mul_inv, inv_le_comm₀ hcd_pos (div_pos (by norm_num) hnorm_pos)]
    rw [inv_div]
    linarith
  have hpow : (cubedist (0 : E4) x)⁻¹ ^ m ≤ 2 ^ m * ‖x‖⁻¹ ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hcd_pos.le) hinv_le m
  exact hcb.trans (mul_le_mul_of_nonneg_left (max_le_max_right 1 hpow) hK.1)

/-- Taking real parts preserves `HasInversePolyBound`. -/
theorem HasInversePolyBound.re {K : E4 → ℂ} {m : ℕ} {A : ℝ}
    (hK : HasInversePolyBound K m A) :
    HasInversePolyBound (fun x => (K x).re) m A := by
  refine ⟨hK.1, fun r hr h1 x hx => ?_⟩
  exact (Complex.abs_re_le_norm (K x)).trans (hK.2 r hr h1 x hx)

/-- Relative two-point kernel of a pinned `Fields.Kernel` at fixed insertions `v₁, v₂ : F.W`. -/
def twoPointKernel {F : Fields} (S : F.Kernel) (v₁ v₂ : F.W) (x : E4) : ℂ :=
  S 2 (points ![0, x]) ![v₁, v₂]

/-- The map `x ↦ points ![0, x]` is smooth (in fact continuous affine/linear). -/
theorem contDiff_pairZero : ContDiff ℝ ∞ (fun x : E4 => points ![0, x]) := by
  let L : E4 →L[ℝ] Points 2 := LinearMap.toContinuousLinearMap
    { toFun := fun x => points ![0, x]
      map_add' := fun x y => by
        apply PiLp.ext; intro i; fin_cases i <;> simp
      map_smul' := fun c x => by
        apply PiLp.ext; intro i; fin_cases i <;> simp }
  exact L.contDiff

/-- From `Fields.Euclidean.smooth`, `twoPointKernel S v₁ v₂` is smooth (hence continuous)
on `punctured`. -/
theorem twoPointKernel_contDiffOn_punctured {F : Fields} {S : F.Kernel}
    (h : Euclidean S) (v₁ v₂ : F.W) :
    ContDiffOn ℝ ∞ (twoPointKernel S v₁ v₂) punctured := by
  refine (h.smooth 2 ![v₁, v₂]).comp contDiff_pairZero.contDiffOn ?_
  intro x hx
  exact pair_conf (Ne.symm (show x ≠ 0 from hx))

theorem twoPointKernel_continuousOn_punctured {F : Fields} {S : F.Kernel}
    (h : Euclidean S) (v₁ v₂ : F.W) :
    ContinuousOn (twoPointKernel S v₁ v₂) punctured :=
  (twoPointKernel_contDiffOn_punctured h v₁ v₂).continuousOn

/-- For `points ![0, x]`, `r ≤ cubedist 0 x` implies `spaced r (points ![0, x])`. -/
theorem spaced_pairZero_of_le_cubedist {r : ℝ} {x : E4} (hr : r ≤ cubedist (0 : E4) x) :
    spaced r (points ![0, x]) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa using hr
  · simpa [cubedist, dist_comm] using hr
  · exact (hij rfl).elim

/-- From `Fields.Euclidean.capped` at derivative order `j = 0`, `twoPointKernel S v₁ v₂` satisfies
`HasInversePolyBound` for some `m : ℕ` and `A ≥ 0`. -/
theorem twoPointKernel_hasInversePolyBound {F : Fields} {S : F.Kernel}
    (h : Euclidean S) (v₁ v₂ : F.W) :
    ∃ m : ℕ, ∃ A : ℝ, HasInversePolyBound (twoPointKernel S v₁ v₂) m A := by
  obtain ⟨m, A, hA, hcap⟩ := h.capped 2 ![v₁, v₂] 0
  refine ⟨m, A, hA, fun r hr h1 x hx => ?_⟩
  have h0 := hcap r hr h1 (points ![0, x]) (spaced_pairZero_of_le_cubedist hx)
  simpa [twoPointKernel, norm_iteratedFDeriv_zero] using h0

end InversePolyBounds

/-! ## 2. Test functions, multi-indices, monomials, Taylor polynomials, and MVT jet bound -/

section JetsAndMonomials

/-- Smooth compactly supported `𝕜`-valued test functions on Euclidean four-space `E4`. -/
abbrev TestFn (𝕜 : Type*) [RCLike 𝕜] := TestFunction (⊤ : TopologicalSpace.Opens E4) 𝕜 ⊤

/-- Multi-indices on four-dimensional Euclidean space `Axis := Fin 4`. -/
abbrev MultiIdx := Axis → ℕ

/-- Total order `|α| = ∑ a : Axis, α a` of a multi-index. -/
def multiDeg (α : MultiIdx) : ℕ := ∑ a : Axis, α a

/-- All multi-indices of total order `≤ k`. -/
def multiIdxLe (k : ℕ) : Finset MultiIdx :=
  (Fintype.piFinset fun _ : Axis => Finset.range (k + 1)).filter fun α => multiDeg α ≤ k

/-- All multi-indices of total order `< k` (empty when `k = 0`). -/
def multiIdxLt (k : ℕ) : Finset MultiIdx :=
  (Fintype.piFinset fun _ : Axis => Finset.range k).filter fun α => multiDeg α < k

theorem mem_multiIdxLe {k : ℕ} {α : MultiIdx} : α ∈ multiIdxLe k ↔ multiDeg α ≤ k := by
  simp only [multiIdxLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h a
  have hle : α a ≤ multiDeg α :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  omega

theorem mem_multiIdxLt {k : ℕ} {α : MultiIdx} : α ∈ multiIdxLt k ↔ multiDeg α < k := by
  simp only [multiIdxLt, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h a
  have hle : α a ≤ multiDeg α :=
    Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  omega

theorem zero_mem_multiIdxLe (k : ℕ) : (0 : MultiIdx) ∈ multiIdxLe k := by
  rw [mem_multiIdxLe]
  simp [multiDeg]

theorem multiIdxLt_zero : multiIdxLt 0 = ∅ := by
  ext α
  simp [mem_multiIdxLt]

/-- Hockey-stick binomial sum `∑ i ∈ range (n + 1), (i + r).choose r = (n + r + 1).choose (r + 1)`. -/
theorem sum_range_choose_add (n r : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose (i + r) r = Nat.choose (n + r + 1) (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + r + 1 = (n + r + 1) + 1 := by omega
    have h2 : n + 1 + r = n + r + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ (n + r + 1) r, add_comm]

/-- Exact count of 4D multi-indices of order `≤ k`: `|(multiIdxLe k)| = Nat.choose (k + 4) 4`. -/
theorem card_multiIdxLe (k : ℕ) : (multiIdxLe k).card = Nat.choose (k + 4) 4 := by
  -- Express as a 4-fold nested sigma finset of tuples `(a₀, a₁, a₂, a₃)` with `a₀ + a₁ + a₂ + a₃ ≤ k`.
  let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Finset.range (k + 1)).biUnion fun a₀ =>
      (Finset.range (k + 1 - a₀)).biUnion fun a₁ =>
        (Finset.range (k + 1 - a₀ - a₁)).biUnion fun a₂ =>
          (Finset.range (k + 1 - a₀ - a₁ - a₂)).image fun a₃ => ((a₀, a₁), (a₂, a₃))
  have hcard_eq : (multiIdxLe k).card = S.card := by
    refine Finset.card_bij (fun α _ => ((α 0, α 1), (α 2, α 3))) ?_ ?_ ?_
    · intro α hα
      rw [mem_multiIdxLe] at hα
      have hsum : α 0 + α 1 + α 2 + α 3 ≤ k := by
        simpa [multiDeg, Fin.sum_univ_four, add_assoc] using hα
      simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
      exact ⟨α 0, by omega, α 1, by omega, α 2, by omega, α 3, by omega, ⟨⟨rfl, rfl⟩, rfl, rfl⟩⟩
    · intro α₁ _ α₂ _ heq
      simp only [Prod.mk.injEq] at heq
      funext i
      fin_cases i
      · exact heq.1.1
      · exact heq.1.2
      · exact heq.2.1
      · exact heq.2.2
    · intro p hp
      simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp
      rcases hp with ⟨a₀, h₀, a₁, h₁, a₂, h₂, a₃, h₃, rfl⟩
      refine ⟨![a₀, a₁, a₂, a₃], ?_, by simp⟩
      rw [mem_multiIdxLe]
      simp only [multiDeg, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      omega
  rw [hcard_eq]
  have hS : S.card = ∑ a₀ ∈ Finset.range (k + 1),
      ∑ a₁ ∈ Finset.range (k + 1 - a₀),
        ∑ a₂ ∈ Finset.range (k + 1 - a₀ - a₁), (k + 1 - a₀ - a₁ - a₂) := by
    dsimp only [S]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a₀ _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.card_image_of_injective]
          · simp
          · intro x y h; simpa using h
        · intro x _ y _ hxy
          refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hxy ?_
          simp only [Finset.mem_image] at hz₁ hz₂
          rcases hz₁ with ⟨_, _, rfl⟩
          rcases hz₂ with ⟨_, _, h⟩
          exact (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      · intro x _ y _ hxy
        refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hxy ?_
        simp only [Finset.mem_biUnion, Finset.mem_image] at hz₁ hz₂
        rcases hz₁ with ⟨_, _, _, _, rfl⟩
        rcases hz₂ with ⟨_, _, _, _, h⟩
        exact (Prod.mk.inj (Prod.mk.inj h).1).2.symm
    · intro x _ y _ hxy
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hxy ?_
      simp only [Finset.mem_biUnion, Finset.mem_image] at hz₁ hz₂
      rcases hz₁ with ⟨_, _, _, _, _, _, rfl⟩
      rcases hz₂ with ⟨_, _, _, _, _, _, h⟩
      exact (Prod.mk.inj (Prod.mk.inj h).1).1.symm
  rw [hS]
  have hrev : ∀ n r : ℕ,
      ∑ i ∈ Finset.range (n + 1), Nat.choose (n - i + r) r = Nat.choose (n + r + 1) (r + 1) := by
    intro n r
    have hcongr : ∑ i ∈ Finset.range (n + 1), Nat.choose (n - i + r) r =
        ∑ i ∈ Finset.range (n + 1), Nat.choose (n + 1 - 1 - i + r) r := by
      refine Finset.sum_congr rfl fun i _ => by simp
    rw [hcongr, Finset.sum_range_reflect (fun i => Nat.choose (i + r) r) (n + 1)]
    exact sum_range_choose_add n r
  have h1 : ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), (m + 1 - i) = Nat.choose (m + 2) 2 := fun m => by
    have heq : ∑ i ∈ Finset.range (m + 1), (m + 1 - i) =
        ∑ i ∈ Finset.range (m + 1), Nat.choose (m - i + 1) 1 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Nat.choose_one_right]
      omega
    rw [heq, hrev m 1]
  have h2 : ∀ m : ℕ,
      ∑ a₁ ∈ Finset.range (m + 1), ∑ a₂ ∈ Finset.range (m + 1 - a₁), (m + 1 - a₁ - a₂) =
        Nat.choose (m + 3) 3 := fun m => by
    have heq : (∑ a₁ ∈ Finset.range (m + 1),
          ∑ a₂ ∈ Finset.range (m + 1 - a₁), (m + 1 - a₁ - a₂)) =
        ∑ a₁ ∈ Finset.range (m + 1), Nat.choose (m - a₁ + 2) 2 := by
      refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
      rw [Finset.mem_range] at ha₁
      have hsub : m + 1 - a₁ = (m - a₁) + 1 := by omega
      rw [hsub]
      simpa only [Nat.sub_sub, add_comm] using h1 (m - a₁)
    rw [heq, hrev m 2]
  have h3 : (∑ a₀ ∈ Finset.range (k + 1),
        ∑ a₁ ∈ Finset.range (k + 1 - a₀),
          ∑ a₂ ∈ Finset.range (k + 1 - a₀ - a₁), (k + 1 - a₀ - a₁ - a₂)) =
      ∑ a₀ ∈ Finset.range (k + 1), Nat.choose (k - a₀ + 3) 3 := by
    refine Finset.sum_congr rfl fun a₀ ha₀ => ?_
    rw [Finset.mem_range] at ha₀
    have hsub : k + 1 - a₀ = (k - a₀) + 1 := by omega
    rw [hsub]
    exact h2 (k - a₀)
  rw [h3, hrev k 3]

/-- Canonical list of `multiDeg α` axes representing the multi-index `α`. -/
def multiAxisList (α : MultiIdx) : List Axis :=
  List.replicate (α 0) 0 ++ List.replicate (α 1) 1 ++
    List.replicate (α 2) 2 ++ List.replicate (α 3) 3

theorem multiAxisList_length (α : MultiIdx) : (multiAxisList α).length = multiDeg α := by
  simp [multiAxisList, multiDeg, Fin.sum_univ_four, add_assoc]

/-- Canonical axis tuple `Fin (multiDeg α) → Axis` with histogram `α`. -/
def multiAxis (α : MultiIdx) (i : Fin (multiDeg α)) : Axis :=
  (multiAxisList α).get (i.cast (multiAxisList_length α).symm)

/-- Axis histogram of a finite tuple `v : Fin j → Axis`. -/
def axisHist {j : ℕ} (v : Fin j → Axis) : MultiIdx :=
  fun a => (Finset.univ.filter fun i : Fin j => v i = a).card

theorem multiDeg_axisHist {j : ℕ} (v : Fin j → Axis) : multiDeg (axisHist v) = j := by
  unfold multiDeg axisHist
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ.biUnion fun a : Axis => Finset.univ.filter fun i : Fin j => v i = a) =
        Finset.univ := by
      ext i; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => hab ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hi₁.symm.trans hi₂

theorem axisHist_multiAxis (α : MultiIdx) : axisHist (multiAxis α) = α := by
  funext a
  unfold axisHist multiAxis
  have hcount : ∀ (L : List Axis) (hL : L.length = multiDeg α),
      (Finset.univ.filter fun i : Fin (multiDeg α) => L.get (i.cast hL.symm) = a).card =
        L.count a := by
    intro L hL
    have hbij : (Finset.univ.filter fun i : Fin (multiDeg α) => L.get (i.cast hL.symm) = a).card =
        (Finset.univ.filter fun i : Fin L.length => L.get i = a).card := by
      refine Finset.card_bij (fun i _ => i.cast hL.symm) ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj; exact ⟨j.cast hL, by simpa using hj, by simp⟩
    rw [hbij]
    clear hL hbij
    induction L with
    | nil => simp
    | cons x xs ih =>
      rw [List.count_cons]
      have hsplit : (Finset.univ.filter fun i : Fin (xs.length + 1) => (x :: xs).get i = a).card =
          (if x = a then 1 else 0) +
            (Finset.univ.filter fun i : Fin xs.length => xs.get i = a).card := by
        have hsum : (Finset.univ.filter fun i : Fin (xs.length + 1) => (x :: xs).get i = a).card =
            ∑ i : Fin (xs.length + 1), if (x :: xs).get i = a then 1 else 0 := by
          rw [Finset.card_filter]
        rw [hsum, Fin.sum_univ_succ]
        simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
          List.getElem_cons_succ]
        congr 1
        rw [Finset.card_filter]
        rfl
      change (Finset.univ.filter fun i : Fin (xs.length + 1) => (x :: xs).get i = a).card = _
      rw [hsplit, ih]
      by_cases hxa : x = a <;> simp [hxa, add_comm]
  rw [hcount (multiAxisList α) (multiAxisList_length α)]
  unfold multiAxisList
  simp only [List.count_append, List.count_replicate]
  fin_cases a <;> simp

/-- Two axis tuples with the same histogram differ by a permutation of `Fin j`. -/
theorem exists_perm_of_axisHist_eq {j : ℕ} {v w : Fin j → Axis} (h : axisHist v = axisHist w) :
    ∃ σ : Equiv.Perm (Fin j), v ∘ σ = w := by
  have hcard : ∀ a : Axis, Fintype.card {i : Fin j // v i = a} = Fintype.card {i : Fin j // w i = a} := by
    intro a
    simpa [axisHist, Fintype.card_subtype] using congrFun h a
  let f : ∀ a : Axis, {i : Fin j // w i = a} ≃ {i : Fin j // v i = a} :=
    fun a => Fintype.equivOfCardEq (hcard a).symm
  let σ : Equiv.Perm (Fin j) :=
    (Equiv.sigmaFiberEquiv w).symm.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv v))
  refine ⟨σ, funext fun i => ?_⟩
  change v ((f (w i) ⟨i, rfl⟩).1) = w i
  exact (f (w i) ⟨i, rfl⟩).2

/-- Multi-index partial derivative `∂^α f(x)` defined via `iteratedFDeriv ℝ |α| f x` evaluated on
the canonical basis tuple `fun i => basis (multiAxis α i)`. -/
def partialDeriv {𝕜 : Type*} [RCLike 𝕜] (α : MultiIdx) (f : E4 → 𝕜) (x : E4) : 𝕜 :=
  iteratedFDeriv ℝ (multiDeg α) f x (fun i => basis (multiAxis α i))

/-- Cast lemma for `iteratedFDeriv` across equal natural indices. -/
theorem iteratedFDeriv_cast_apply {𝕜 : Type*} [RCLike 𝕜] {f : E4 → 𝕜} {x : E4}
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₂ → E4) :
    iteratedFDeriv ℝ n₁ f x (fun i => u (i.cast h)) = iteratedFDeriv ℝ n₂ f x u := by
  subst h; rfl

/-- Symmetry of smooth higher Fréchet derivatives (`YM.Analysis.sym_Jet`): evaluating
`iteratedFDeriv ℝ j f x` on ANY basis tuple depends only on its histogram `axisHist v`. -/
theorem iteratedFDeriv_basis_eq_partialDeriv {𝕜 : Type*} [RCLike 𝕜] {f : E4 → 𝕜} {j : ℕ}
    {x : E4} (hf : ContDiffAt ℝ j f x) (v : Fin j → Axis) :
    iteratedFDeriv ℝ j f x (fun i => basis (v i)) = partialDeriv (axisHist v) f x := by
  have hj : multiDeg (axisHist v) = j := multiDeg_axisHist v
  unfold partialDeriv
  let α : MultiIdx := axisHist v
  let w : Fin j → Axis := fun i => multiAxis α (i.cast hj.symm)
  have hw_hist : axisHist w = α := by
    funext a
    have ha : axisHist (multiAxis α) a = α a := congrFun (axisHist_multiAxis α) a
    rw [← ha]
    change (Finset.univ.filter fun i : Fin j => w i = a).card =
      (Finset.univ.filter fun i : Fin (multiDeg α) => multiAxis α i = a).card
    refine Finset.card_bij (fun i _ => i.cast hj.symm) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hi ⊢
      exact hi
    · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro i hi
      refine ⟨i.cast hj, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w] at hi ⊢
      simpa using hi
  obtain ⟨σ, hσ⟩ := exists_perm_of_axisHist_eq hw_hist.symm
  have hsym := YM.Analysis.sym_Jet hf (fun i => basis (v i)) σ
  have hcomp : (fun i => basis (v i)) ∘ σ = fun i => basis (w i) := by
    funext i; simp [← congrFun hσ i]
  rw [← hsym, hcomp]
  exact iteratedFDeriv_cast_apply hj.symm (fun i => basis (multiAxis α i))

/-- Expansion of any vector `x : E4` in the standard basis `basis a`. -/
theorem eq_sum_smul_basis (x : E4) : x = ∑ a : Axis, x a • basis a := by
  apply PiLp.ext
  intro b
  simp [basis_eq]

/-- A continuous `j`-multilinear map on `E4` vanishing on all basis tuples is zero. -/
theorem continuousMultilinearMap_eq_zero_of_basis {𝕜 : Type*} [RCLike 𝕜] {j : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => E4) 𝕜)
    (hL : ∀ v : Fin j → Axis, L (fun i => basis (v i)) = 0) :
    L = 0 := by
  induction j with
  | zero =>
    ext v
    have hv : v = fun i : Fin 0 => basis (Fin.elim0 i) := funext fun i => Fin.elim0 i
    rw [hv, hL Fin.elim0]
    rfl
  | succ j ih =>
    ext v
    have hcons : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hcons, eq_sum_smul_basis (v 0)]
    have hupd : ∀ u : E4, Fin.cons u (Fin.tail v) = Function.update (Fin.cons 0 (Fin.tail v)) 0 u := by
      intro u; funext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp
    rw [hupd]
    change L.toMultilinearMap (Function.update (Fin.cons 0 (Fin.tail v)) 0 (∑ a : Axis, v 0 a • basis a)) = 0
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [MultilinearMap.map_update_smul]
    change (v 0 a) • L (Function.update (Fin.cons 0 (Fin.tail v)) 0 (basis a)) = 0
    rw [← hupd]
    let L_a : ContinuousMultilinearMap ℝ (fun _ : Fin j => E4) 𝕜 :=
      L.curryLeft (basis a)
    have hL_a : L_a = 0 := ih L_a fun w => by
      change L (Fin.cons (basis a) (fun i => basis (w i))) = 0
      have hvec : Fin.cons (basis a) (fun i => basis (w i)) =
          fun i => basis ((Fin.cons a w : Fin (j + 1) → Axis) i) := by
        funext i; refine Fin.cases rfl (fun k => rfl) i
      rw [hvec]
      exact hL (Fin.cons a w)
    have hzero : L (Fin.cons (basis a) (Fin.tail v)) = 0 := by
      change L_a (Fin.tail v) = 0
      rw [hL_a]
      rfl
    rw [hzero, smul_zero]

/-- Under `ContDiffAt ℝ j f x`, if `partialDeriv α f x = 0` for all `α` with `multiDeg α = j`,
then `iteratedFDeriv ℝ j f x = 0`. -/
theorem iteratedFDeriv_eq_zero_of_partialDeriv_eq_zero {𝕜 : Type*} [RCLike 𝕜] {f : E4 → 𝕜}
    {j : ℕ} {x : E4} (hf : ContDiffAt ℝ j f x)
    (h : ∀ α : MultiIdx, multiDeg α = j → partialDeriv α f x = 0) :
    iteratedFDeriv ℝ j f x = 0 := by
  refine continuousMultilinearMap_eq_zero_of_basis _ fun v => ?_
  rw [iteratedFDeriv_basis_eq_partialDeriv hf v]
  exact h (axisHist v) (multiDeg_axisHist v)

/-- Basic algebraic properties of `partialDeriv` on smooth functions. -/
theorem partialDeriv_add {𝕜 : Type*} [RCLike 𝕜] (α : MultiIdx) {f g : E4 → 𝕜} {x : E4}
    (hf : ContDiffAt ℝ (multiDeg α) f x) (hg : ContDiffAt ℝ (multiDeg α) g x) :
    partialDeriv α (fun y => f y + g y) x = partialDeriv α f x + partialDeriv α g x := by
  unfold partialDeriv
  change iteratedFDeriv ℝ (multiDeg α) (f + g) x _ = _
  rw [iteratedFDeriv_add_apply hf hg]
  rfl

theorem partialDeriv_sub {𝕜 : Type*} [RCLike 𝕜] (α : MultiIdx) {f g : E4 → 𝕜} {x : E4}
    (hf : ContDiffAt ℝ (multiDeg α) f x) (hg : ContDiffAt ℝ (multiDeg α) g x) :
    partialDeriv α (fun y => f y - g y) x = partialDeriv α f x - partialDeriv α g x := by
  unfold partialDeriv
  change iteratedFDeriv ℝ (multiDeg α) (f - g) x _ = _
  rw [iteratedFDeriv_sub_apply hf hg]
  rfl

theorem partialDeriv_const_smul {𝕜 : Type*} [RCLike 𝕜] (α : MultiIdx) (c : 𝕜) {f : E4 → 𝕜}
    {x : E4} (hf : ContDiffAt ℝ (multiDeg α) f x) :
    partialDeriv α (fun y => c * f y) x = c * partialDeriv α f x := by
  unfold partialDeriv
  have h : (fun y => c * f y) = (ContinuousLinearMap.mul ℝ 𝕜 c) ∘ f := rfl
  rw [h, (ContinuousLinearMap.mul ℝ 𝕜 c).iteratedFDeriv_comp_left hf le_rfl]
  rfl

theorem partialDeriv_sum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} (u : Finset ι) (α : MultiIdx)
    {f : ι → E4 → 𝕜} {x : E4} (hf : ∀ i ∈ u, ContDiffAt ℝ (multiDeg α) (f i) x) :
    partialDeriv α (fun y => ∑ i ∈ u, f i y) x = ∑ i ∈ u, partialDeriv α (f i) x := by
  unfold partialDeriv
  have h := iteratedFDeriv_sum_apply (𝕜 := ℝ) (u := u) (f := f) (n := multiDeg α) (x := x) hf
  have hfun : (∑ i ∈ u, f i) = fun y => ∑ i ∈ u, f i y := by
    funext y; simp
  rw [← hfun, h]
  simp

theorem partialDeriv_congr_of_eventuallyEq {𝕜 : Type*} [RCLike 𝕜] (α : MultiIdx)
    {f g : E4 → 𝕜} {x : E4} (h : f =ᶠ[𝓝 x] g) :
    partialDeriv α f x = partialDeriv α g x := by
  unfold partialDeriv
  rw [(h.iteratedFDeriv ℝ (multiDeg α)).eq_of_nhds]

theorem partialDeriv_zero_idx {𝕜 : Type*} [RCLike 𝕜] (f : E4 → 𝕜) (x : E4) :
    partialDeriv (0 : MultiIdx) f x = f x := by
  unfold partialDeriv
  have h0 : multiDeg (0 : MultiIdx) = 0 := by simp [multiDeg]
  have h1 := iteratedFDeriv_cast_apply (f := f) (x := x) h0 (fun i : Fin 0 => basis (Fin.elim0 i))
  have harg : (fun i : Fin (multiDeg 0) => basis (multiAxis 0 i)) =
      fun i : Fin (multiDeg 0) => basis (Fin.elim0 (i.cast h0)) := funext fun i =>
    Fin.elim0 (i.cast h0)
  rw [harg, h1]
  exact iteratedFDeriv_zero_apply _

theorem partialDeriv_const {𝕜 : Type*} [RCLike 𝕜] (α : MultiIdx) (c : 𝕜) (x : E4) :
    partialDeriv α (fun _ => c) x = if α = 0 then c else 0 := by
  by_cases hα : α = 0
  · subst hα; simp [partialDeriv_zero_idx]
  · rw [if_neg hα]
    have hdeg : multiDeg α ≠ 0 := by
      intro h0
      apply hα
      funext a
      have hle : α a ≤ multiDeg α :=
        Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      simp only [Pi.zero_apply]
      omega
    unfold partialDeriv
    rw [iteratedFDeriv_const_of_ne hdeg]
    rfl

theorem partialDeriv_eq_zero_of_notMem_tsupport {𝕜 : Type*} [RCLike 𝕜] (α : MultiIdx)
    {f : E4 → 𝕜} {x : E4} (hx : x ∉ tsupport f) :
    partialDeriv α f x = 0 := by
  have hev : f =ᶠ[𝓝 x] (fun _ => (0 : 𝕜)) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [partialDeriv_congr_of_eventuallyEq α hev, partialDeriv_const]
  split_ifs <;> rfl

/-- Norm bound `‖partialDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ (multiDeg α) f x‖` since `‖basis a‖ = 1`. -/
theorem norm_partialDeriv_le {𝕜 : Type*} [RCLike 𝕜] (α : MultiIdx) (f : E4 → 𝕜) (x : E4) :
    ‖partialDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ (multiDeg α) f x‖ := by
  unfold partialDeriv
  calc
    ‖iteratedFDeriv ℝ (multiDeg α) f x (fun i => basis (multiAxis α i))‖
        ≤ ‖iteratedFDeriv ℝ (multiDeg α) f x‖ * ∏ i : Fin (multiDeg α), ‖basis (multiAxis α i)‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ (multiDeg α) f x‖ := by simp [basis_norm]

/-- Normalized real coordinate monomial `x^α / α!` on `E4`. -/
def monomial (α : MultiIdx) (x : E4) : ℝ :=
  ∏ a : Axis, (x a) ^ (α a) / ((α a).factorial : ℝ)

theorem contDiff_monomial (α : MultiIdx) : ContDiff ℝ ∞ (monomial α) := by
  unfold monomial
  refine contDiff_prod fun a _ => ?_
  have hcoord : ContDiff ℝ ∞ (fun x : E4 => x a) :=
    (EuclideanSpace.proj a : E4 →L[ℝ] ℝ).contDiff
  exact (hcoord.pow (α a)).div_const ((α a).factorial : ℝ)

theorem monomial_zero_eval (α : MultiIdx) :
    monomial α (0 : E4) = if α = 0 then 1 else 0 := by
  by_cases hα : α = 0
  · subst hα; simp [monomial]
  · rw [if_neg hα]
    have hex : ∃ a : Axis, α a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hα (funext hall)
    rcases hex with ⟨a, ha⟩
    unfold monomial
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    simp [zero_pow ha]

/-- Directional derivative of `monomial α` along `basis a`: decrements `α a` or vanishes. -/
theorem D_basis_monomial (a : Axis) (α : MultiIdx) (x : E4) :
    YM.Analysis.D (basis a) (monomial α) x =
      if α a = 0 then 0 else monomial (Function.update α a (α a - 1)) x := by
  have hcurve : HasDerivAt (fun t : ℝ => monomial α (x + t • basis a))
      (if α a = 0 then 0 else monomial (Function.update α a (α a - 1)) x) 0 := by
    let rest : ℝ := ∏ b ∈ Finset.univ.erase a, (x b) ^ (α b) / ((α b).factorial : ℝ)
    have hfn : (fun t : ℝ => monomial α (x + t • basis a)) =
        fun t : ℝ => ((x a + t) ^ (α a) / ((α a).factorial : ℝ)) * rest := by
      funext t
      unfold monomial
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · simp [basis_eq]
      · refine Finset.prod_congr rfl fun b hb => ?_
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        simp [basis_eq, hba]
    rw [hfn]
    cases hd : α a with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, ↓reduceIte]
      exact hasDerivAt_const (0 : ℝ) rest
    | succ d =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : HasDerivAt (fun t : ℝ => x a + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x a)
      have h2 : HasDerivAt (fun t : ℝ => (x a + t) ^ (d + 1))
          (((d + 1 : ℕ) : ℝ) * (x a + 0) ^ d * 1) 0 := h1.pow (d + 1)
      have h3 : HasDerivAt (fun t : ℝ => (x a + t) ^ (d + 1) / (((d + 1).factorial : ℕ) : ℝ))
          ((((d + 1 : ℕ) : ℝ) * (x a + 0) ^ d * 1) / (((d + 1).factorial : ℕ) : ℝ)) 0 :=
        h2.div_const _
      have h4 := h3.mul_const rest
      refine h4.congr_deriv ?_
      have hfac : (((d + 1).factorial : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) * (d.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hcoeff : (((d + 1 : ℕ) : ℝ) * (x a + 0) ^ d * 1) / (((d + 1).factorial : ℕ) : ℝ) =
          (x a) ^ d / (d.factorial : ℝ) := by
        rw [add_zero, mul_one, hfac]
        have hne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        field_simp [hne]
      rw [hcoeff]
      unfold monomial
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun b hb => ?_
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        simp [hba]
  have hf : HasFDerivAt (monomial α) (fderiv ℝ (monomial α) x) (x + (0 : ℝ) • basis a) := by
    simpa using ((contDiff_monomial α).differentiable (by simp) x).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => x + t • basis a) (basis a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basis a)).const_add x
  have hcomp : HasDerivAt (monomial α ∘ fun t : ℝ => x + t • basis a)
      (YM.Analysis.D (basis a) (monomial α) x) 0 := hf.comp_hasDerivAt (0 : ℝ) hl
  have h1 : deriv (fun t : ℝ => monomial α (x + t • basis a)) 0 =
      YM.Analysis.D (basis a) (monomial α) x := hcomp.deriv
  have h2 : deriv (fun t : ℝ => monomial α (x + t • basis a)) 0 =
      if α a = 0 then 0 else monomial (Function.update α a (α a - 1)) x :=
    hcurve.deriv
  exact h1.symm.trans h2

/-- Exact formula for all iterated basis derivatives of `monomial α` at every `x : E4`. -/
theorem iteratedFDeriv_monomial_basis :
    ∀ (j : ℕ) (α : MultiIdx) (x : E4) (v : Fin j → Axis),
      iteratedFDeriv ℝ j (monomial α) x (fun i => basis (v i)) =
        if (∀ a : Axis, axisHist v a ≤ α a) then
          monomial (fun a => α a - axisHist v a) x
        else 0 := by
  intro j
  induction j with
  | zero =>
    intro α x v
    have hv : axisHist v = 0 := by funext a; simp [axisHist]
    simp [hv, iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro α x v
    let a : Axis := v 0
    let w : Fin j → Axis := Fin.tail v
    have hvec : (fun i : Fin (j + 1) => basis (v i)) =
        Fin.cons (basis a) (fun i => basis (w i)) := by
      funext i; refine Fin.cases rfl (fun k => rfl) i
    have hhist : ∀ b : Axis, axisHist v b = axisHist w b + if a = b then 1 else 0 := by
      intro b
      unfold axisHist
      rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
      change (if a = b then 1 else 0) + (∑ i : Fin j, if w i = b then 1 else 0) = _
      omega
    rw [hvec, YM.Analysis.cons_jet ((contDiff_monomial α).contDiffAt.of_le (by exact_mod_cast le_top))]
    have hinner : (fun z : E4 => iteratedFDeriv ℝ j (monomial α) z (fun i => basis (w i))) =
        if (∀ b : Axis, axisHist w b ≤ α b) then
          monomial (fun b => α b - axisHist w b)
        else fun _ => 0 := by
      funext z
      rw [ih α z w]
      split_ifs <;> rfl
    rw [hinner]
    by_cases hw : ∀ b : Axis, axisHist w b ≤ α b
    · rw [if_pos hw, D_basis_monomial]
      by_cases ha0 : α a - axisHist w a = 0
      · rw [if_pos ha0]
        have hnotv : ¬ ∀ b : Axis, axisHist v b ≤ α b := by
          intro hv
          have hva := hv a
          rw [hhist a] at hva
          simp only [↓reduceIte] at hva
          omega
        rw [if_neg hnotv]
      · rw [if_neg ha0]
        have hv : ∀ b : Axis, axisHist v b ≤ α b := by
          intro b
          rw [hhist b]
          by_cases hba : a = b
          · subst hba; simp only [↓reduceIte]; omega
          · simp only [hba, ↓reduceIte, add_zero]; exact hw b
        rw [if_pos hv]
        congr 1
        funext b
        rw [hhist b]
        by_cases hba : b = a
        · subst hba; simp; omega
        · have hab : a ≠ b := Ne.symm hba
          simp [hba, hab]
    · rw [if_neg hw]
      have hnotv : ¬ ∀ b : Axis, axisHist v b ≤ α b := by
        intro hv
        apply hw
        intro b
        have hvb := hv b
        rw [hhist b] at hvb
        omega
      rw [if_neg hnotv]
      simp [YM.Analysis.D]

/-- Kronecker delta evaluation of `partialDeriv β` on `monomial α` at `0 : E4`. -/
theorem partialDeriv_monomial_zero (α β : MultiIdx) :
    partialDeriv β (monomial α) (0 : E4) = if α = β then 1 else 0 := by
  unfold partialDeriv
  rw [iteratedFDeriv_monomial_basis, axisHist_multiAxis]
  by_cases hle : ∀ a : Axis, β a ≤ α a
  · rw [if_pos hle, monomial_zero_eval]
    by_cases hEq : α = β
    · subst hEq
      have h0 : (fun a : Axis => α a - α a) = 0 := by funext a; simp
      rw [h0]; simp
    · rw [if_neg hEq]
      have hne0 : (fun a : Axis => α a - β a) ≠ 0 := by
        intro h0
        apply hEq
        funext a
        have ha : α a - β a = 0 := congrFun h0 a
        have hba := hle a
        omega
      rw [if_neg hne0]
  · rw [if_neg hle]
    have hne : α ≠ β := by
      intro hEq; subst hEq; exact hle fun _ => le_rfl
    rw [if_neg hne]

/-- Every `j`-th Fréchet derivative of `monomial α` vanishes identically when `multiDeg α < j`. -/
theorem iteratedFDeriv_monomial_eq_zero_of_lt {α : MultiIdx} {j : ℕ} (h : multiDeg α < j)
    (x : E4) :
    iteratedFDeriv ℝ j (monomial α) x = 0 := by
  refine continuousMultilinearMap_eq_zero_of_basis _ fun v => ?_
  rw [iteratedFDeriv_monomial_basis]
  have hnot : ¬ ∀ a : Axis, axisHist v a ≤ α a := by
    intro hle
    have hsum : multiDeg (axisHist v) ≤ multiDeg α :=
      Finset.sum_le_sum fun a _ => hle a
    rw [multiDeg_axisHist] at hsum
    omega
  rw [if_neg hnot]

/-- The scalar-coerced monomial `x ↦ (monomial α x : 𝕜)` is smooth (`ContDiff ℝ ∞`). -/
theorem contDiff_monomial_ofReal {𝕜 : Type*} [RCLike 𝕜] (α : MultiIdx) :
    ContDiff ℝ ∞ (fun x : E4 => (monomial α x : 𝕜)) :=
  (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp (contDiff_monomial α)

/-- Kronecker delta evaluation of `partialDeriv β` on the scalar-coerced monomial `α` at `0 : E4`. -/
theorem partialDeriv_monomial_ofReal_zero {𝕜 : Type*} [RCLike 𝕜] (α β : MultiIdx) :
    partialDeriv β (fun x : E4 => (monomial α x : 𝕜)) (0 : E4) = if α = β then 1 else 0 := by
  unfold partialDeriv
  have hfun : (fun x : E4 => (monomial α x : 𝕜)) = (RCLike.ofRealCLM (K := 𝕜)) ∘ monomial α := rfl
  rw [hfun, (RCLike.ofRealCLM (K := 𝕜)).iteratedFDeriv_comp_left
    ((contDiff_monomial α).contDiffAt.of_le (by exact_mod_cast le_top)) le_rfl]
  change ((partialDeriv β (monomial α) (0 : E4) : ℝ) : 𝕜) = _
  rw [partialDeriv_monomial_zero]
  split_ifs <;> simp

/-- Every `j`-th Fréchet derivative of the scalar-coerced monomial `α` vanishes identically when
`multiDeg α < j`. -/
theorem iteratedFDeriv_monomial_ofReal_eq_zero_of_lt {𝕜 : Type*} [RCLike 𝕜] {α : MultiIdx}
    {j : ℕ} (h : multiDeg α < j) (x : E4) :
    iteratedFDeriv ℝ j (fun y : E4 => (monomial α y : 𝕜)) x = 0 := by
  have hfun : (fun y : E4 => (monomial α y : 𝕜)) = (RCLike.ofRealCLM (K := 𝕜)) ∘ monomial α := rfl
  rw [hfun, (RCLike.ofRealCLM (K := 𝕜)).iteratedFDeriv_comp_left
    ((contDiff_monomial α).contDiffAt.of_le (by exact_mod_cast le_top)) le_rfl,
    iteratedFDeriv_monomial_eq_zero_of_lt h x]
  ext v
  simp

/-- Degree-`< k` Taylor polynomial of `f : E4 → 𝕜` at the origin (identically `0` when `k = 0`). -/
def taylorPolyLt {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (f : E4 → 𝕜) (x : E4) : 𝕜 :=
  ∑ α ∈ multiIdxLt k, (monomial α x : 𝕜) * partialDeriv α f 0

theorem contDiff_taylorPolyLt {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (f : E4 → 𝕜) :
    ContDiff ℝ ∞ (taylorPolyLt k f) := by
  unfold taylorPolyLt
  refine ContDiff.sum fun α _ => (contDiff_monomial_ofReal α).mul contDiff_const

theorem taylorPolyLt_zero {𝕜 : Type*} [RCLike 𝕜] (f : E4 → 𝕜) (x : E4) :
    taylorPolyLt 0 f x = 0 := by
  simp [taylorPolyLt, multiIdxLt_zero]

theorem iteratedFDeriv_taylorPolyLt_top {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (f : E4 → 𝕜) (x : E4) :
    iteratedFDeriv ℝ k (taylorPolyLt k f) x = 0 := by
  unfold taylorPolyLt
  have hfun : (fun y : E4 => ∑ α ∈ multiIdxLt k, (monomial α y : 𝕜) * partialDeriv α f 0) =
      ∑ α ∈ multiIdxLt k, fun y : E4 => partialDeriv α f 0 * (monomial α y : 𝕜) := by
    funext y; simp [mul_comm]
  rw [hfun, iteratedFDeriv_sum_apply]
  · refine Finset.sum_eq_zero fun α hα => ?_
    have hlt : multiDeg α < k := mem_multiIdxLt.mp hα
    have hsmul : (fun y : E4 => partialDeriv α f 0 * (monomial α y : 𝕜)) =
        (ContinuousLinearMap.mul ℝ 𝕜 (partialDeriv α f 0)) ∘
          (fun y : E4 => (monomial α y : 𝕜)) := rfl
    rw [hsmul, (ContinuousLinearMap.mul ℝ 𝕜 _).iteratedFDeriv_comp_left
      ((contDiff_monomial_ofReal α).contDiffAt.of_le (by exact_mod_cast le_top)) le_rfl,
      iteratedFDeriv_monomial_ofReal_eq_zero_of_lt hlt x]
    ext v; simp
  · intro α _
    exact (contDiff_const.mul (contDiff_monomial_ofReal α)).contDiffAt.of_le (by exact_mod_cast le_top)

theorem iteratedFDeriv_sub_taylorPolyLt_zero {𝕜 : Type*} [RCLike 𝕜] {k j : ℕ} (hj : j < k)
    {f : E4 → 𝕜} (hf : ContDiff ℝ ∞ f) :
    iteratedFDeriv ℝ j (fun x => f x - taylorPolyLt k f x) 0 = 0 := by
  refine iteratedFDeriv_eq_zero_of_partialDeriv_eq_zero
    ((hf.sub (contDiff_taylorPolyLt k f)).contDiffAt.of_le (by exact_mod_cast le_top)) fun β hβ => ?_
  rw [partialDeriv_sub β (hf.contDiffAt.of_le (by exact_mod_cast le_top))
    ((contDiff_taylorPolyLt k f).contDiffAt.of_le (by exact_mod_cast le_top))]
  unfold taylorPolyLt
  have hfun : (fun y : E4 => ∑ α ∈ multiIdxLt k, (monomial α y : 𝕜) * partialDeriv α f 0) =
      fun y : E4 => ∑ α ∈ multiIdxLt k, partialDeriv α f 0 * (monomial α y : 𝕜) := by
    funext y; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hfun, partialDeriv_sum]
  · have hmem : β ∈ multiIdxLt k := mem_multiIdxLt.mpr (hβ.trans_lt hj)
    have hsum : (∑ α ∈ multiIdxLt k,
          partialDeriv β (fun y => partialDeriv α f 0 * (monomial α y : 𝕜)) 0) =
        partialDeriv β f 0 := by
      have hterm : ∀ α ∈ multiIdxLt k,
          partialDeriv β (fun y => partialDeriv α f 0 * (monomial α y : 𝕜)) 0 =
            if α = β then partialDeriv β f 0 else 0 := fun α _ => by
        rw [partialDeriv_const_smul β _
            ((contDiff_monomial_ofReal α).contDiffAt.of_le (by exact_mod_cast le_top)),
          partialDeriv_monomial_ofReal_zero]
        split_ifs with hEq
        · subst hEq; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (multiIdxLt k) β]
      simp [hmem]
    rw [hsum, sub_self]
  · intro α _
    exact (contDiff_const.mul (contDiff_monomial_ofReal α)).contDiffAt.of_le (by exact_mod_cast le_top)

/-- **Unified MVT downward-induction bound:**
if `f : E4 → 𝕜` is smooth, vanishes to order `< N` at `0` (`∀ r < N, iteratedFDeriv ℝ r f 0 = 0`),
and satisfies `‖iteratedFDeriv ℝ N f y‖ ≤ M` on `closedBall 0 R` (`0 ≤ R`, `0 ≤ M`), then for every
`r ≤ N` and every `x ∈ closedBall 0 R`:
`‖iteratedFDeriv ℝ r f x‖ ≤ M * ‖x‖ ^ (N - r)`. -/
theorem norm_iteratedFDeriv_le_of_vanish_zero {𝕜 : Type*} [RCLike 𝕜] {f : E4 → 𝕜}
    (hf : ContDiff ℝ ∞ f) {N : ℕ} {R M : ℝ} (_hR : 0 ≤ R) (hM : 0 ≤ M)
    (hvan : ∀ r < N, iteratedFDeriv ℝ r f 0 = 0)
    (hbound : ∀ y ∈ closedBall (0 : E4) R, ‖iteratedFDeriv ℝ N f y‖ ≤ M) :
    ∀ d : ℕ, d ≤ N → ∀ x ∈ closedBall (0 : E4) R,
      ‖iteratedFDeriv ℝ (N - d) f x‖ ≤ M * ‖x‖ ^ d := by
  intro d
  induction d with
  | zero =>
    intro _ x hx
    simpa using hbound x hx
  | succ d ih =>
    intro hd x hx
    have hr_lt : N - (d + 1) < N := by omega
    have hsucc : N - (d + 1) + 1 = N - d := by omega
    have hball_sub : closedBall (0 : E4) ‖x‖ ⊆ closedBall (0 : E4) R :=
      closedBall_subset_closedBall (mem_closedBall_zero_iff.mp hx)
    have hdiff : ∀ y ∈ closedBall (0 : E4) ‖x‖,
        DifferentiableAt ℝ (iteratedFDeriv ℝ (N - (d + 1)) f) y := fun y _ =>
      (hf.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    have hderiv_bd : ∀ y ∈ closedBall (0 : E4) ‖x‖,
        ‖fderiv ℝ (iteratedFDeriv ℝ (N - (d + 1)) f) y‖ ≤ M * ‖x‖ ^ d := fun y hy => by
      rw [norm_fderiv_iteratedFDeriv, hsucc]
      have h1 := ih (by omega) y (hball_sub hy)
      have hyx : ‖y‖ ≤ ‖x‖ := mem_closedBall_zero_iff.mp hy
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg y) hyx d) hM)
    have hmvt := (convex_closedBall (0 : E4) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      hdiff hderiv_bd (mem_closedBall_self (norm_nonneg x))
      (mem_closedBall_zero_iff.mpr le_rfl)
    rw [hvan (N - (d + 1)) hr_lt, sub_zero, sub_zero] at hmvt
    simpa [pow_succ, mul_assoc] using hmvt

/-- Taylor remainder bound on `closedBall 0 R` (`0 ≤ R`, `0 ≤ M`): for smooth `f : E4 → 𝕜` with
`‖iteratedFDeriv ℝ k f y‖ ≤ M` on `closedBall 0 R`,
`‖f x - taylorPolyLt k f x‖ ≤ M * ‖x‖ ^ k` on `closedBall 0 R`. -/
theorem norm_sub_taylorPolyLt_le {𝕜 : Type*} [RCLike 𝕜] {f : E4 → 𝕜} (hf : ContDiff ℝ ∞ f)
    {k : ℕ} {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hbound : ∀ y ∈ closedBall (0 : E4) R, ‖iteratedFDeriv ℝ k f y‖ ≤ M) :
    ∀ x ∈ closedBall (0 : E4) R, ‖f x - taylorPolyLt k f x‖ ≤ M * ‖x‖ ^ k := by
  have h := norm_iteratedFDeriv_le_of_vanish_zero (f := fun x => f x - taylorPolyLt k f x)
    (hf.sub (contDiff_taylorPolyLt k f)) (N := k) hR hM
    (fun r hr => iteratedFDeriv_sub_taylorPolyLt_zero hr hf)
    (fun y hy => by
      change ‖iteratedFDeriv ℝ k (f - taylorPolyLt k f) y‖ ≤ M
      rw [iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
        ((contDiff_taylorPolyLt k f).contDiffAt.of_le (by exact_mod_cast le_top)),
        iteratedFDeriv_taylorPolyLt_top, sub_zero]
      exact hbound y hy) k le_rfl
  intro x hx
  have hx' := h x hx
  have h0 : k - k = 0 := Nat.sub_self k
  rw [h0, norm_iteratedFDeriv_zero] at hx'
  exact hx'

end JetsAndMonomials

/-! ## 3. Finite-order extensions and exact characterization of differences -/

section Characterization

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A `𝕜`-linear functional `T : TestFn 𝕜 →ₗ[𝕜] 𝕜` has **order at most `k`** if on every compact
subset `C ⊆ E4` it is bounded by a constant multiple of the `C^k` seminorm on `C`. -/
def HasOrderLe (k : ℕ) (T : TestFn 𝕜 →ₗ[𝕜] 𝕜) : Prop :=
  ∀ C : Set E4, IsCompact C → ∃ M : ℝ, 0 ≤ M ∧
    ∀ φ : TestFn 𝕜, tsupport (φ : E4 → 𝕜) ⊆ C →
      ∀ B : ℝ, 0 ≤ B → (∀ j ≤ k, ∀ x ∈ C, ‖iteratedFDeriv ℝ j (φ : E4 → 𝕜) x‖ ≤ B) →
        ‖T φ‖ ≤ M * B

/-- `T` agrees with the kernel `K : E4 → 𝕜` away from the origin. -/
def AgreesAwayFromOrigin (K : E4 → 𝕜) (T : TestFn 𝕜 →ₗ[𝕜] 𝕜) : Prop :=
  ∀ φ : TestFn 𝕜, (0 : E4) ∉ tsupport (φ : E4 → 𝕜) → T φ = ∫ x : E4, K x * φ x

/-- `T` is a finite-order extension of `K` of order at most `k`. -/
def IsExtensionOfOrder (K : E4 → 𝕜) (k : ℕ) (T : TestFn 𝕜 →ₗ[𝕜] 𝕜) : Prop :=
  HasOrderLe k T ∧ AgreesAwayFromOrigin K T

/-- `Δ` is supported at `{0}` (vanishes on every test function whose support avoids `0`). -/
def SupportedAtOrigin (Δ : TestFn 𝕜 →ₗ[𝕜] 𝕜) : Prop :=
  ∀ φ : TestFn 𝕜, (0 : E4) ∉ tsupport (φ : E4 → 𝕜) → Δ φ = 0

theorem HasOrderLe.add {k : ℕ} {T₁ T₂ : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (h₁ : HasOrderLe k T₁) (h₂ : HasOrderLe k T₂) : HasOrderLe k (T₁ + T₂) := by
  intro C hC
  obtain ⟨M₁, hM₁, hb₁⟩ := h₁ C hC
  obtain ⟨M₂, hM₂, hb₂⟩ := h₂ C hC
  refine ⟨M₁ + M₂, add_nonneg hM₁ hM₂, fun φ hφ B hB hbd => ?_⟩
  calc
    ‖(T₁ + T₂) φ‖ = ‖T₁ φ + T₂ φ‖ := rfl
    _ ≤ ‖T₁ φ‖ + ‖T₂ φ‖ := norm_add_le _ _
    _ ≤ M₁ * B + M₂ * B := add_le_add (hb₁ φ hφ B hB hbd) (hb₂ φ hφ B hB hbd)
    _ = (M₁ + M₂) * B := by ring

theorem HasOrderLe.neg {k : ℕ} {T : TestFn 𝕜 →ₗ[𝕜] 𝕜} (h : HasOrderLe k T) :
    HasOrderLe k (-T) := by
  intro C hC
  obtain ⟨M, hM, hb⟩ := h C hC
  exact ⟨M, hM, fun φ hφ B hB hbd => by simpa using hb φ hφ B hB hbd⟩

theorem HasOrderLe.sub {k : ℕ} {T₁ T₂ : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (h₁ : HasOrderLe k T₁) (h₂ : HasOrderLe k T₂) : HasOrderLe k (T₁ - T₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

theorem HasOrderLe.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {T : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (h : HasOrderLe k₁ T) : HasOrderLe k₂ T := by
  intro C hC
  obtain ⟨M, hM, hb⟩ := h C hC
  exact ⟨M, hM, fun φ hφ B hB hbd => hb φ hφ B hB fun j hj => hbd j (hj.trans hk)⟩

theorem sub_supportedAtOrigin_of_agrees {K : E4 → 𝕜} {T₁ T₂ : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (h₁ : AgreesAwayFromOrigin K T₁) (h₂ : AgreesAwayFromOrigin K T₂) :
    SupportedAtOrigin (T₁ - T₂) := fun φ hφ => by
  simp [h₁ φ hφ, h₂ φ hφ]

/-- Standard smooth bump function `χ : E4 → ℝ` equal to `1` on `closedBall 0 (1/2)` and supported
in `closedBall 0 1`. -/
def stdBump : ContDiffBump (0 : E4) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Multiply a test function `φ : TestFn 𝕜` by a smooth real function `g : E4 → ℝ` (as
`(g x : 𝕜) * φ x`). -/
def mulSmoothReal (g : E4 → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (φ : TestFn 𝕜) : TestFn 𝕜 where
  toFun := fun x => (g x : 𝕜) * φ x
  contDiff' := ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp hg).mul φ.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_left
  tsupport_subset' := subset_univ _

/-- Cutoff test function `x ↦ (stdBump (ε⁻¹ • x) : 𝕜) * φ x` for `ε > 0`. -/
def scaledCutoff (ε : ℝ) (φ : TestFn 𝕜) : TestFn 𝕜 :=
  mulSmoothReal (fun x => stdBump (ε⁻¹ • x))
    ((stdBump.contDiff (n := (⊤ : ℕ∞))).comp (ε⁻¹ • ContinuousLinearMap.id ℝ E4).contDiff) φ

/-- **Vanishing lemma for order-`≤ k` functionals supported at `{0}`:**
if `HasOrderLe k Δ` and `SupportedAtOrigin Δ`, and `φ : TestFn 𝕜` vanishes to order `k` at `0`
(`∀ j ≤ k, iteratedFDeriv ℝ j φ 0 = 0`), then `Δ φ = 0`. -/
theorem vanish_of_jet_zero {k : ℕ} {Δ : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (hord : HasOrderLe k Δ) (hsupp : SupportedAtOrigin Δ) (φ : TestFn 𝕜)
    (hvan : ∀ j ≤ k, iteratedFDeriv ℝ j (φ : E4 → 𝕜) 0 = 0) :
    Δ φ = 0 := by
  let C₁ : Set E4 := closedBall (0 : E4) 1
  obtain ⟨M, hM, hbd⟩ := hord C₁ (isCompact_closedBall 0 1)
  have hφ_smooth : ContDiff ℝ ∞ (φ : E4 → 𝕜) := φ.contDiff
  -- Uniform bound `M_φ` on `‖D^{k+1} φ‖` on `C₁`.
  have hcont_φ : ContinuousOn (fun y : E4 => ‖iteratedFDeriv ℝ (k + 1) (φ : E4 → 𝕜) y‖) C₁ :=
    (hφ_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
  obtain ⟨x_max, _, hx_max⟩ := (isCompact_closedBall (0 : E4) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hcont_φ
  let M_φ : ℝ := max 0 ‖iteratedFDeriv ℝ (k + 1) (φ : E4 → 𝕜) x_max‖
  have hM_φ_nn : 0 ≤ M_φ := le_max_left _ _
  have hφ_k1 : ∀ y ∈ C₁, ‖iteratedFDeriv ℝ (k + 1) (φ : E4 → 𝕜) y‖ ≤ M_φ := fun y hy =>
    (hx_max hy).trans (le_max_right _ _)
  -- Uniform bound `B_χ` on `‖D^s stdBump‖` for all `s ≤ k` everywhere on `E4`.
  have hB_ex : ∃ B_χ : ℝ, 0 ≤ B_χ ∧ ∀ s ≤ k, ∀ y : E4,
      ‖iteratedFDeriv ℝ s (stdBump : E4 → ℝ) y‖ ≤ B_χ := by
    have hstep : ∀ s : ℕ, ∃ B_s : ℝ, 0 ≤ B_s ∧
        ∀ y : E4, ‖iteratedFDeriv ℝ s (stdBump : E4 → ℝ) y‖ ≤ B_s := fun s => by
      have hcont_s : ContinuousOn (fun y : E4 => ‖iteratedFDeriv ℝ s (stdBump : E4 → ℝ) y‖) C₁ :=
        ((stdBump.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
      obtain ⟨y_s, _, hy_s⟩ := (isCompact_closedBall (0 : E4) 1).exists_isMaxOn
        ⟨0, mem_closedBall_self zero_le_one⟩ hcont_s
      refine ⟨max 0 ‖iteratedFDeriv ℝ s (stdBump : E4 → ℝ) y_s‖, le_max_left _ _, fun y => ?_⟩
      by_cases hy : y ∈ C₁
      · exact (hy_s hy).trans (le_max_right _ _)
      · have hnot : y ∉ tsupport (stdBump : E4 → ℝ) := by
          rw [stdBump.tsupport_eq]
          exact hy
        have hnot' : y ∉ tsupport (iteratedFDeriv ℝ s (stdBump : E4 → ℝ)) :=
          fun hm => hnot (tsupport_iteratedFDeriv_subset s hm)
        rw [image_eq_zero_of_notMem_tsupport hnot', norm_zero]
        exact le_max_left _ _
    choose Bs hBs_nn hBs_le using hstep
    refine ⟨∑ s ∈ Finset.range (k + 1), Bs s, Finset.sum_nonneg fun s _ => hBs_nn s,
      fun s hs y => ?_⟩
    exact (hBs_le s y).trans
      (Finset.single_le_sum (fun i _ => hBs_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)))
  obtain ⟨B_χ, hB_χ_nn, hB_χ_le⟩ := hB_ex
  -- For every `ε ∈ (0, 1]`, prove `‖Δ φ‖ ≤ M * ((2 : ℝ) ^ k * B_χ * M_φ) * ε`.
  have hbound_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖Δ φ‖ ≤ M * ((2 : ℝ) ^ k * B_χ * M_φ) * ε := by
    intro ε hε_pos hε_le
    let ψ : TestFn 𝕜 := scaledCutoff ε φ
    have hdiff_supp : (0 : E4) ∉ tsupport ((φ - ψ : TestFn 𝕜) : E4 → 𝕜) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [closedBall_mem_nhds (0 : E4) (half_pos hε_pos)] with x hx
      have hscaled : ε⁻¹ • x ∈ closedBall (0 : E4) stdBump.rIn := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε_pos]
        have hx' : ‖x‖ ≤ ε / 2 := mem_closedBall_zero_iff.mp hx
        change ε⁻¹ * ‖x‖ ≤ 1 / 2
        rw [← div_eq_inv_mul, div_le_iff₀ hε_pos]
        linarith
      have h1 : stdBump (ε⁻¹ • x) = 1 := stdBump.one_of_mem_closedBall hscaled
      simp only [Pi.zero_apply]
      change φ x - (stdBump (ε⁻¹ • x) : 𝕜) * φ x = 0
      rw [h1]
      simp
    have hΔ_eq : Δ φ = Δ ψ := by
      have h0 : Δ (φ - ψ) = 0 := hsupp (φ - ψ) hdiff_supp
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    have hψ_supp_eps : tsupport (ψ : E4 → 𝕜) ⊆ closedBall (0 : E4) ε := by
      refine closure_minimal ?_ (isClosed_closedBall)
      intro x hx
      rw [Function.mem_support] at hx
      change (stdBump (ε⁻¹ • x) : 𝕜) * φ x ≠ 0 at hx
      have hb_ne : stdBump (ε⁻¹ • x) ≠ 0 := fun h0 => hx (by simp [h0])
      have hmem : ε⁻¹ • x ∈ Function.support (stdBump : E4 → ℝ) := hb_ne
      rw [stdBump.support_eq, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hε_pos] at hmem
      change ε⁻¹ * ‖x‖ < 1 at hmem
      rw [mem_closedBall_zero_iff]
      rw [← div_eq_inv_mul, div_lt_one hε_pos] at hmem
      exact hmem.le
    have hψ_supp_C1 : tsupport (ψ : E4 → 𝕜) ⊆ C₁ :=
      hψ_supp_eps.trans (closedBall_subset_closedBall hε_le)
    -- Bound `‖D^j ψ x‖ ≤ (2^k * B_χ * M_φ) * ε` for all `j ≤ k` and `x ∈ C₁`.
    have hB_val_nn : 0 ≤ (2 : ℝ) ^ k * B_χ * M_φ * ε := by positivity
    have hψ_bd : ∀ j ≤ k, ∀ x ∈ C₁,
        ‖iteratedFDeriv ℝ j (ψ : E4 → 𝕜) x‖ ≤ (2 : ℝ) ^ k * B_χ * M_φ * ε := by
      intro j hj x _
      by_cases hx_eps : x ∈ closedBall (0 : E4) ε
      · -- Apply Leibniz bound `norm_iteratedFDeriv_mul_le`.
        let g : E4 → ℝ := fun y => stdBump (ε⁻¹ • y)
        let gK : E4 → 𝕜 := fun y => (g y : 𝕜)
        have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g :=
          (stdBump.contDiff (n := (⊤ : ℕ∞))).comp (ε⁻¹ • ContinuousLinearMap.id ℝ E4).contDiff
        have hgK_smooth : ContDiff ℝ ∞ gK :=
          (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp hg_smooth
        have hleib : ‖iteratedFDeriv ℝ j (ψ : E4 → 𝕜) x‖ ≤
            ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i gK x‖ *
                ‖iteratedFDeriv ℝ (j - i) (φ : E4 → 𝕜) x‖ :=
          norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞)
            hgK_smooth hφ_smooth x (WithTop.coe_le_coe.mpr le_top)
        -- Bound each derivative of `gK` by `B_χ * ε⁻¹ ^ i` via `ofRealLI`.
        have hg_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i gK x‖ ≤ B_χ * ε⁻¹ ^ i := fun i hi => by
          have hnorm_gK : ‖iteratedFDeriv ℝ i gK x‖ = ‖iteratedFDeriv ℝ i g x‖ :=
            (RCLike.ofRealLI (K := 𝕜)).norm_iteratedFDeriv_comp_left (i := i)
              hg_smooth.contDiffAt (WithTop.coe_le_coe.mpr le_top)
          rw [hnorm_gK]
          let L : E4 →L[ℝ] E4 := ε⁻¹ • ContinuousLinearMap.id ℝ E4
          have hcomp : g = (stdBump : E4 → ℝ) ∘ L := rfl
          rw [hcomp, L.iteratedFDeriv_comp_right (stdBump.contDiff (n := (⊤ : ℕ∞))) x
            (WithTop.coe_le_coe.mpr le_top)]
          calc
            ‖(iteratedFDeriv ℝ i (stdBump : E4 → ℝ) (L x)).compContinuousLinearMap fun _ => L‖
                ≤ ‖iteratedFDeriv ℝ i (stdBump : E4 → ℝ) (L x)‖ * ∏ _r : Fin i, ‖L‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
            _ ≤ B_χ * ∏ _r : Fin i, ε⁻¹ := by
              refine mul_le_mul (hB_χ_le i hi (L x)) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB_χ_nn
              refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => ?_
              have hL : ‖L‖ ≤ ε⁻¹ := by
                refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hε_pos.le) fun v => ?_
                simp [L, norm_smul, abs_of_pos hε_pos]
              exact hL
            _ = B_χ * ε⁻¹ ^ i := by simp
        -- Bound `‖D^{j - i} φ x‖ ≤ M_φ * ε ^ (k + 1 - (j - i))` via our MVT lemma.
        have hφ_bd : ∀ i ≤ j,
            ‖iteratedFDeriv ℝ (j - i) (φ : E4 → 𝕜) x‖ ≤ M_φ * ε ^ (k + 1 - (j - i)) := by
          intro i hi
          have hmvt := norm_iteratedFDeriv_le_of_vanish_zero hφ_smooth (N := k + 1)
            zero_le_one hM_φ_nn (fun r hr => hvan r (Nat.lt_succ_iff.mp hr)) hφ_k1
            (k + 1 - (j - i)) (by omega) x (closedBall_subset_closedBall hε_le hx_eps)
          have hidx : k + 1 - (k + 1 - (j - i)) = j - i := by omega
          rw [hidx] at hmvt
          exact hmvt.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx_eps) _) hM_φ_nn)
        calc
          ‖iteratedFDeriv ℝ j (ψ : E4 → 𝕜) x‖
              ≤ ∑ i ∈ Finset.range (j + 1),
                  (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i gK x‖ *
                    ‖iteratedFDeriv ℝ (j - i) (φ : E4 → 𝕜) x‖ := hleib
          _ ≤ ∑ i ∈ Finset.range (j + 1),
                (j.choose i : ℝ) * (B_χ * ε⁻¹ ^ i) * (M_φ * ε ^ (k + 1 - (j - i))) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := mul_le_mul (hg_bd i (hij.trans hj)) (hφ_bd i hij) (norm_nonneg _)
              (by positivity)
            have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (j.choose i))
            linarith
          _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (B_χ * M_φ * ε) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hexp : k + 1 - (j - i) = i + (k - j + 1) := by omega
            have hpow_cancel : ε⁻¹ ^ i * ε ^ (k + 1 - (j - i)) = ε ^ (k - j + 1) := by
              rw [hexp, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε_pos.ne', one_pow, one_mul]
            have hpow_le : ε ^ (k - j + 1) ≤ ε := by
              rw [pow_succ']
              have hle1 : ε ^ (k - j) ≤ 1 := pow_le_one₀ hε_pos.le hε_le
              nlinarith
            have hsimp : (j.choose i : ℝ) * (B_χ * ε⁻¹ ^ i) * (M_φ * ε ^ (k + 1 - (j - i))) =
                (j.choose i : ℝ) * (B_χ * M_φ * (ε⁻¹ ^ i * ε ^ (k + 1 - (j - i)))) := by ring
            rw [hsimp, hpow_cancel]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hB_χ_nn hM_φ_nn))
              (Nat.cast_nonneg _)
          _ = ((2 : ℝ) ^ j) * (B_χ * M_φ * ε) := by
            rw [← Finset.sum_mul]
            congr 1
            exact_mod_cast Nat.sum_range_choose j
          _ ≤ ((2 : ℝ) ^ k) * (B_χ * M_φ * ε) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) hj
          _ = (2 : ℝ) ^ k * B_χ * M_φ * ε := by ring
      · have hnot : x ∉ tsupport (ψ : E4 → 𝕜) := fun hm => hx_eps (hψ_supp_eps hm)
        have hnot' : x ∉ tsupport (iteratedFDeriv ℝ j (ψ : E4 → 𝕜)) :=
          fun hm => hnot (tsupport_iteratedFDeriv_subset j hm)
        rw [image_eq_zero_of_notMem_tsupport hnot', norm_zero]
        exact hB_val_nn
    rw [hΔ_eq]
    calc
      ‖Δ ψ‖ ≤ M * ((2 : ℝ) ^ k * B_χ * M_φ * ε) := hbd ψ hψ_supp_C1 _ hB_val_nn hψ_bd
      _ = M * ((2 : ℝ) ^ k * B_χ * M_φ) * ε := by ring
  -- Letting `ε → 0⁺` forces `‖Δ φ‖ = 0`.
  by_contra hne
  have hpos : 0 < ‖Δ φ‖ := norm_pos_iff.mpr hne
  let Kconst : ℝ := M * ((2 : ℝ) ^ k * B_χ * M_φ)
  have hK_nn : 0 ≤ Kconst := by dsimp only [Kconst]; positivity
  let ε : ℝ := min 1 (‖Δ φ‖ / (2 * (Kconst + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hpos (by linarith))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ ‖Δ φ‖ / (2 * (Kconst + 1)) := min_le_right _ _
  have hb := hbound_eps ε hε_pos hε_le1
  have hlt : Kconst * ε < ‖Δ φ‖ := by
    calc
      Kconst * ε ≤ (Kconst + 1) * ε := by nlinarith
      _ ≤ (Kconst + 1) * (‖Δ φ‖ / (2 * (Kconst + 1))) :=
        mul_le_mul_of_nonneg_left hε_le2 (by linarith)
      _ = ‖Δ φ‖ / 2 := by field_simp [show Kconst + 1 ≠ 0 by linarith]
      _ < ‖Δ φ‖ := half_lt_self hpos
  linarith

/-- Test function `φ_α(x) := (monomial α x : 𝕜) * stdBump x` with `∂^β φ_α(0) = δ_{α, β}`. -/
def basisTestFn (𝕜 : Type*) [RCLike 𝕜] (α : MultiIdx) : TestFn 𝕜 where
  toFun := fun x => (monomial α x : 𝕜) * (stdBump x : 𝕜)
  contDiff' := (contDiff_monomial_ofReal α).mul
    ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp (stdBump.contDiff (n := (⊤ : ℕ∞))))
  hasCompactSupport' := (stdBump.hasCompactSupport.comp_left (by simp)).mul_left
  tsupport_subset' := subset_univ _

theorem basisTestFn_eventuallyEq_monomial (α : MultiIdx) :
    (basisTestFn 𝕜 α : E4 → 𝕜) =ᶠ[𝓝 (0 : E4)] (fun x => (monomial α x : 𝕜)) := by
  filter_upwards [stdBump.eventuallyEq_one] with x hx
  change (monomial α x : 𝕜) * (stdBump x : 𝕜) = (monomial α x : 𝕜)
  rw [hx]
  simp

theorem partialDeriv_basisTestFn_zero (α β : MultiIdx) :
    partialDeriv β (basisTestFn 𝕜 α : E4 → 𝕜) 0 = if α = β then 1 else 0 := by
  rw [partialDeriv_congr_of_eventuallyEq β (basisTestFn_eventuallyEq_monomial (𝕜 := 𝕜) α),
    partialDeriv_monomial_ofReal_zero]

/-- Linear combination of derivatives of `δ_0` of order `≤ k`:
`deltaCombo k c φ := ∑ α ∈ multiIdxLe k, c α * partialDeriv α φ 0`. -/
def deltaCombo (k : ℕ) (c : MultiIdx → 𝕜) : TestFn 𝕜 →ₗ[𝕜] 𝕜 where
  toFun := fun φ => ∑ α ∈ multiIdxLe k, c α * partialDeriv α (φ : E4 → 𝕜) 0
  map_add' := fun φ₁ φ₂ => by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show ((φ₁ + φ₂ : TestFn 𝕜) : E4 → 𝕜) = fun y => (φ₁ : E4 → 𝕜) y + (φ₂ : E4 → 𝕜) y from rfl,
      partialDeriv_add α (φ₁.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))
        (φ₂.contDiff.contDiffAt.of_le (by exact_mod_cast le_top)), mul_add]
  map_smul' := fun a φ => by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [show ((a • φ : TestFn 𝕜) : E4 → 𝕜) = fun y => a * (φ : E4 → 𝕜) y from rfl,
      partialDeriv_const_smul α a (φ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))]
    ring

@[simp]
theorem deltaCombo_apply (k : ℕ) (c : MultiIdx → 𝕜) (φ : TestFn 𝕜) :
    deltaCombo k c φ = ∑ α ∈ multiIdxLe k, c α * partialDeriv α (φ : E4 → 𝕜) 0 := rfl

/-- Every `deltaCombo k c` is supported at `{0}`. -/
theorem deltaCombo_supportedAtOrigin (k : ℕ) (c : MultiIdx → 𝕜) :
    SupportedAtOrigin (deltaCombo k c) := fun φ hφ => by
  rw [deltaCombo_apply]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [partialDeriv_eq_zero_of_notMem_tsupport α hφ, mul_zero]

/-- Every `deltaCombo k c` has order at most `k` (handling both `0 ∈ C` and `0 ∉ C`). -/
theorem deltaCombo_hasOrderLe (k : ℕ) (c : MultiIdx → 𝕜) :
    HasOrderLe k (deltaCombo k c) := by
  intro C _
  refine ⟨∑ α ∈ multiIdxLe k, ‖c α‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun φ hφ B hB hbd => ?_⟩
  by_cases h0 : (0 : E4) ∈ C
  · calc
      ‖deltaCombo k c φ‖ ≤ ∑ α ∈ multiIdxLe k, ‖c α * partialDeriv α (φ : E4 → 𝕜) 0‖ :=
        norm_sum_le _ _
      _ = ∑ α ∈ multiIdxLe k, ‖c α‖ * ‖partialDeriv α (φ : E4 → 𝕜) 0‖ := by
        simp [norm_mul]
      _ ≤ ∑ α ∈ multiIdxLe k, ‖c α‖ * B := by
        refine Finset.sum_le_sum fun α hα => ?_
        have hdeg : multiDeg α ≤ k := mem_multiIdxLe.mp hα
        exact mul_le_mul_of_nonneg_left
          ((norm_partialDeriv_le α (φ : E4 → 𝕜) 0).trans (hbd (multiDeg α) hdeg 0 h0))
          (norm_nonneg _)
      _ = (∑ α ∈ multiIdxLe k, ‖c α‖) * B := by rw [← Finset.sum_mul]
  · have hnot : (0 : E4) ∉ tsupport (φ : E4 → 𝕜) := fun hm => h0 (hφ hm)
    rw [deltaCombo_supportedAtOrigin k c φ hnot, norm_zero]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hB

/-- For `β ∈ multiIdxLe k`, evaluating `deltaCombo k c` on `basisTestFn 𝕜 β` recovers `c β`. -/
theorem deltaCombo_basisTestFn {k : ℕ} (c : MultiIdx → 𝕜) {β : MultiIdx}
    (hβ : β ∈ multiIdxLe k) :
    deltaCombo k c (basisTestFn 𝕜 β) = c β := by
  rw [deltaCombo_apply]
  have hterm : ∀ α ∈ multiIdxLe k,
      c α * partialDeriv α (basisTestFn 𝕜 β : E4 → 𝕜) 0 = if α = β then c β else 0 := fun α _ => by
    rw [partialDeriv_basisTestFn_zero]
    by_cases hEq : α = β
    · subst hEq; simp
    · simp [hEq, Ne.symm hEq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (multiIdxLe k) β, if_pos hβ]

/-- **Exact structure theorem for order-`≤ k` distributions supported at `{0}`:**
`Δ : TestFn 𝕜 →ₗ[𝕜] 𝕜` satisfies `HasOrderLe k Δ ∧ SupportedAtOrigin Δ` **if and only if**
there exists a (unique!) coefficient family `c : {α // α ∈ multiIdxLe k} → 𝕜` such that
`Δ = deltaCombo k (fun α => if h : α ∈ multiIdxLe k then c ⟨α, h⟩ else 0)`. -/
theorem supportedAtOrigin_iff_exists_unique_coeffs (k : ℕ) (Δ : TestFn 𝕜 →ₗ[𝕜] 𝕜) :
    (HasOrderLe k Δ ∧ SupportedAtOrigin Δ) ↔
      ∃! c : {α : MultiIdx // α ∈ multiIdxLe k} → 𝕜,
        ∀ φ : TestFn 𝕜, Δ φ = ∑ α : {α : MultiIdx // α ∈ multiIdxLe k},
          c α * partialDeriv α.1 (φ : E4 → 𝕜) 0 := by
  constructor
  · rintro ⟨hord, hsupp⟩
    refine ⟨fun α => Δ (basisTestFn 𝕜 α.1), ?_, ?_⟩
    · intro φ
      let ψ : TestFn 𝕜 := φ - ∑ α ∈ multiIdxLe k, partialDeriv α (φ : E4 → 𝕜) 0 • basisTestFn 𝕜 α
      have hvan : ∀ j ≤ k, iteratedFDeriv ℝ j (ψ : E4 → 𝕜) 0 = 0 := fun j hj => by
        refine iteratedFDeriv_eq_zero_of_partialDeriv_eq_zero
          (ψ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top)) fun β hβ => ?_
        have hβ_mem : β ∈ multiIdxLe k := mem_multiIdxLe.mpr (hβ.le.trans hj)
        have hψ_fn : (ψ : E4 → 𝕜) = fun y =>
            (φ : E4 → 𝕜) y - ∑ α ∈ multiIdxLe k,
              partialDeriv α (φ : E4 → 𝕜) 0 * (basisTestFn 𝕜 α : E4 → 𝕜) y := by
          funext y
          change (φ : E4 → 𝕜) y - (∑ α ∈ multiIdxLe k,
              partialDeriv α (φ : E4 → 𝕜) 0 • basisTestFn 𝕜 α : TestFn 𝕜) y = _
          simp
        have hsum_cd : ContDiff ℝ ∞ (fun y : E4 => ∑ α ∈ multiIdxLe k,
            partialDeriv α (φ : E4 → 𝕜) 0 * (basisTestFn 𝕜 α : E4 → 𝕜) y) :=
          ContDiff.sum fun α _ => contDiff_const.mul (basisTestFn 𝕜 α).contDiff
        rw [hψ_fn, partialDeriv_sub β (φ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))
          (hsum_cd.contDiffAt.of_le (by exact_mod_cast le_top)),
          partialDeriv_sum]
        · have hterm : ∀ α ∈ multiIdxLe k,
              partialDeriv β (fun y => partialDeriv α (φ : E4 → 𝕜) 0 *
                (basisTestFn 𝕜 α : E4 → 𝕜) y) 0 =
                if α = β then partialDeriv β (φ : E4 → 𝕜) 0 else 0 := fun α _ => by
            rw [partialDeriv_const_smul β _
                ((basisTestFn 𝕜 α).contDiff.contDiffAt.of_le (by exact_mod_cast le_top)),
              partialDeriv_basisTestFn_zero]
            split_ifs with hEq
            · subst hEq; simp
            · simp
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (multiIdxLe k) β, if_pos hβ_mem,
            sub_self]
        · intro α _
          exact (contDiff_const.mul (basisTestFn 𝕜 α).contDiff).contDiffAt.of_le
            (by exact_mod_cast le_top)
      have h0 : Δ ψ = 0 := vanish_of_jet_zero hord hsupp ψ hvan
      have hlin : Δ ψ = Δ φ - ∑ α ∈ multiIdxLe k,
          partialDeriv α (φ : E4 → 𝕜) 0 * Δ (basisTestFn 𝕜 α) := by
        dsimp only [ψ]
        rw [map_sub, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]
      rw [hlin, sub_eq_zero] at h0
      rw [h0, ← Finset.sum_coe_sort (multiIdxLe k)]
      refine Finset.sum_congr rfl fun α _ => mul_comm _ _
    · intro c' hc'
      funext ⟨β, hβ⟩
      rw [hc' (basisTestFn 𝕜 β)]
      have hterm : ∀ α : {α : MultiIdx // α ∈ multiIdxLe k},
          c' α * partialDeriv α.1 (basisTestFn 𝕜 β : E4 → 𝕜) 0 =
            if α = ⟨β, hβ⟩ then c' ⟨β, hβ⟩ else 0 := fun α => by
        rw [partialDeriv_basisTestFn_zero]
        by_cases hEq : α.1 = β
        · have hsub : α = ⟨β, hβ⟩ := Subtype.ext hEq
          subst hsub; simp
        · rw [if_neg (Ne.symm hEq), mul_zero, if_neg (fun h => hEq (congrArg Subtype.val h))]
      simp [hterm]
  · rintro ⟨c, hc, _⟩
    let cExt : MultiIdx → 𝕜 := fun α => if h : α ∈ multiIdxLe k then c ⟨α, h⟩ else 0
    have hEq : Δ = deltaCombo k cExt := by
      ext φ
      rw [hc φ, deltaCombo_apply, ← Finset.sum_coe_sort (multiIdxLe k)]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp [cExt, α.2]
    rw [hEq]
    exact ⟨deltaCombo_hasOrderLe k cExt, deltaCombo_supportedAtOrigin k cExt⟩

/-- **Main difference characterization for two order-`≤ k` extensions `T₁, T₂` of `K`:**
there exist unique coefficients `c : {α // α ∈ multiIdxLe k} → 𝕜` (a `Nat.choose (k + 4) 4`-dimensional
`𝕜`-vector space) such that `T₁ φ - T₂ φ = ∑ α, c α * partialDeriv α.1 φ 0` for all `φ : TestFn 𝕜`. -/
theorem extension_sub_exists_unique_coeffs {K : E4 → 𝕜} {k : ℕ} {T₁ T₂ : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (h₁ : IsExtensionOfOrder K k T₁) (h₂ : IsExtensionOfOrder K k T₂) :
    ∃! c : {α : MultiIdx // α ∈ multiIdxLe k} → 𝕜,
      ∀ φ : TestFn 𝕜, T₁ φ - T₂ φ = ∑ α : {α : MultiIdx // α ∈ multiIdxLe k},
        c α * partialDeriv α.1 (φ : E4 → 𝕜) 0 :=
  (supportedAtOrigin_iff_exists_unique_coeffs k (T₁ - T₂)).mp
    ⟨h₁.1.sub h₂.1, sub_supportedAtOrigin_of_agrees h₁.2 h₂.2⟩

/-- Conversely, adding any order-`≤ k` derivative combination `deltaCombo k c` to an order-`≤ k`
extension of `K` yields another order-`≤ k` extension of `K`. -/
theorem isExtensionOfOrder_add_deltaCombo {K : E4 → 𝕜} {k : ℕ} {T : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (hT : IsExtensionOfOrder K k T) (c : MultiIdx → 𝕜) :
    IsExtensionOfOrder K k (T + deltaCombo k c) :=
  ⟨hT.1.add (deltaCombo_hasOrderLe k c), fun φ hφ => by
    simp [hT.2 φ hφ, deltaCombo_supportedAtOrigin k c φ hφ]⟩

end Characterization

/-! ## 4. Pairing with a test function equal to `1` near the origin, and rotational invariance -/

section PairingOneNearOrigin

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A test function `ψ : TestFn 𝕜` is identically `1` on a neighborhood of the origin `0 : E4`. -/
def IsOneNearOrigin (ψ : TestFn 𝕜) : Prop :=
  (ψ : E4 → 𝕜) =ᶠ[𝓝 (0 : E4)] (fun _ => (1 : 𝕜))

/-- Explicit smooth test function equal to `1` on `ball 0 (1/2)` and supported in `closedBall 0 1`. -/
def stdOneNearOrigin (𝕜 : Type*) [RCLike 𝕜] : TestFn 𝕜 where
  toFun := fun x => (stdBump x : 𝕜)
  contDiff' := (RCLike.ofRealCLM (K := 𝕜)).contDiff.comp stdBump.contDiff
  hasCompactSupport' := stdBump.hasCompactSupport.comp_left (by simp)
  tsupport_subset' := subset_univ _

theorem stdOneNearOrigin_isOneNearOrigin : IsOneNearOrigin (stdOneNearOrigin 𝕜) := by
  filter_upwards [stdBump.eventuallyEq_one] with x hx
  change (stdBump x : 𝕜) = 1
  simp [hx]

/-- On any `ψ` equal to `1` near `0`, `partialDeriv α ψ 0 = if α = 0 then 1 else 0`. -/
theorem partialDeriv_isOneNearOrigin {ψ : TestFn 𝕜} (hψ : IsOneNearOrigin ψ) (α : MultiIdx) :
    partialDeriv α (ψ : E4 → 𝕜) 0 = if α = 0 then 1 else 0 := by
  rw [partialDeriv_congr_of_eventuallyEq α hψ, partialDeriv_const]

/-- Evaluating `deltaCombo k c` on any `ψ` with `IsOneNearOrigin ψ` extracts ONLY `c 0`. -/
theorem deltaCombo_apply_isOneNearOrigin (k : ℕ) (c : MultiIdx → 𝕜) {ψ : TestFn 𝕜}
    (hψ : IsOneNearOrigin ψ) :
    deltaCombo k c ψ = c 0 := by
  rw [deltaCombo_apply]
  have hterm : ∀ α ∈ multiIdxLe k,
      c α * partialDeriv α (ψ : E4 → 𝕜) 0 = if α = 0 then c 0 else 0 := fun α _ => by
    rw [partialDeriv_isOneNearOrigin hψ]
    split_ifs with h0
    · subst h0; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (multiIdxLe k) 0, if_pos (zero_mem_multiIdxLe k)]

/-- **Pairing difference on `ψ ≡ 1` near `0`:**
for any two order-`≤ k` extensions `T₁, T₂` of `K` with unique difference coefficients `c`,
`T₁ ψ - T₂ ψ = c ⟨0, zero_mem_multiIdxLe k⟩` — independent of all higher coefficients `α ≠ 0`
and independent of the choice of `ψ`. -/
theorem extension_sub_apply_isOneNearOrigin {k : ℕ} {T₁ T₂ : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (c : {α : MultiIdx // α ∈ multiIdxLe k} → 𝕜)
    (hc : ∀ φ : TestFn 𝕜, T₁ φ - T₂ φ = ∑ α : {α : MultiIdx // α ∈ multiIdxLe k},
      c α * partialDeriv α.1 (φ : E4 → 𝕜) 0)
    {ψ : TestFn 𝕜} (hψ : IsOneNearOrigin ψ) :
    T₁ ψ - T₂ ψ = c ⟨0, zero_mem_multiIdxLe k⟩ := by
  rw [hc ψ]
  have hterm : ∀ α : {α : MultiIdx // α ∈ multiIdxLe k},
      c α * partialDeriv α.1 (ψ : E4 → 𝕜) 0 =
        if α = ⟨0, zero_mem_multiIdxLe k⟩ then c ⟨0, zero_mem_multiIdxLe k⟩ else 0 := fun α => by
    rw [partialDeriv_isOneNearOrigin hψ]
    by_cases h0 : α.1 = 0
    · have hsub : α = ⟨0, zero_mem_multiIdxLe k⟩ := Subtype.ext h0
      subst hsub; simp
    · rw [if_neg h0, mul_zero, if_neg (fun h => h0 (congrArg Subtype.val h))]
  simp [hterm]

/-- **What fixes `T ψ` for all `ψ ≡ 1` near `0` (even without any order bound!):**
for any functional `T` agreeing with `K` away from `0` and any `ψ₀, ψ` equal to `1` near `0`,
`T ψ = T ψ₀ + ∫ x, K x * (ψ x - ψ₀ x)`. Thus fixing `T ψ₀` for ONE `ψ₀` fixes `T ψ` for EVERY
`ψ` equal to `1` near `0`. -/
theorem pairing_isOneNearOrigin_determined_by_one {K : E4 → 𝕜} {T : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (hT : AgreesAwayFromOrigin K T) {ψ₀ ψ : TestFn 𝕜}
    (hψ₀ : IsOneNearOrigin ψ₀) (hψ : IsOneNearOrigin ψ) :
    T ψ = T ψ₀ + ∫ x : E4, K x * (ψ x - ψ₀ x) := by
  have hsupp : (0 : E4) ∉ tsupport ((ψ - ψ₀ : TestFn 𝕜) : E4 → 𝕜) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hψ, hψ₀] with x hx hx₀
    change ψ x - ψ₀ x = 0
    rw [hx, hx₀, sub_self]
  have hsub := hT (ψ - ψ₀) hsupp
  rw [map_sub] at hsub
  have heq : T ψ = T ψ₀ + (T ψ - T ψ₀) := by ring
  rw [heq, hsub]
  rfl

/-- For any `T₁, T₂` satisfying `AgreesAwayFromOrigin K` and any `ψ₀` with `IsOneNearOrigin ψ₀`,
`T₁ ψ = T₂ ψ` for all `IsOneNearOrigin ψ` iff `T₁ ψ₀ = T₂ ψ₀`. -/
theorem pairing_isOneNearOrigin_eq_iff {K : E4 → 𝕜} {T₁ T₂ : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (h₁ : AgreesAwayFromOrigin K T₁) (h₂ : AgreesAwayFromOrigin K T₂)
    {ψ₀ : TestFn 𝕜} (hψ₀ : IsOneNearOrigin ψ₀) :
    (∀ ψ : TestFn 𝕜, IsOneNearOrigin ψ → T₁ ψ = T₂ ψ) ↔ T₁ ψ₀ = T₂ ψ₀ := by
  constructor
  · intro hall; exact hall ψ₀ hψ₀
  · intro h0 ψ hψ
    rw [pairing_isOneNearOrigin_determined_by_one h₁ hψ₀ hψ,
      pairing_isOneNearOrigin_determined_by_one h₂ hψ₀ hψ, h0]

/-- **Order `k = 0` rigidity:** for order-`0` extensions, fixing `T ψ₀` for a single `ψ₀` equal to
`1` near `0` uniquely determines the ENTIRE functional `T`. -/
theorem order_zero_extension_eq_of_isOneNearOrigin {K : E4 → 𝕜} {T₁ T₂ : TestFn 𝕜 →ₗ[𝕜] 𝕜}
    (h₁ : IsExtensionOfOrder K 0 T₁) (h₂ : IsExtensionOfOrder K 0 T₂)
    {ψ₀ : TestFn 𝕜} (hψ₀ : IsOneNearOrigin ψ₀) (heq : T₁ ψ₀ = T₂ ψ₀) :
    T₁ = T₂ := by
  obtain ⟨c, hc, _⟩ := extension_sub_exists_unique_coeffs h₁ h₂
  have hc0 : c ⟨0, zero_mem_multiIdxLe 0⟩ = 0 := by
    have h := extension_sub_apply_isOneNearOrigin c hc hψ₀
    rw [heq, sub_self] at h
    exact h.symm
  ext φ
  have hsub := hc φ
  have h0 : ∀ α : {α : MultiIdx // α ∈ multiIdxLe 0}, α = ⟨0, zero_mem_multiIdxLe 0⟩ := fun α => by
    apply Subtype.ext
    funext a
    have hdeg : multiDeg α.1 ≤ 0 := mem_multiIdxLe.mp α.2
    have hle : α.1 a ≤ multiDeg α.1 :=
      Finset.single_le_sum (f := α.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    change α.1 a = 0
    omega
  have hsum0 : (∑ α : {α : MultiIdx // α ∈ multiIdxLe 0},
      c α * partialDeriv α.1 (φ : E4 → 𝕜) 0) = 0 := by
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [h0 α, hc0, zero_mul]
  rw [hsum0] at hsub
  exact sub_eq_zero.mp hsub

/-- **Higher-order non-rigidity (`k ≥ 1`):** whenever an order-`≤ k` extension `T₁` exists with
`1 ≤ k`, there exists a distinct order-`≤ k` extension `T₂ ≠ T₁` that has the EXACT SAME pairing
`T₂ ψ = T₁ ψ` on EVERY test function `ψ` equal to `1` near `0`. -/
theorem higher_order_not_fixed_by_isOneNearOrigin {K : E4 → 𝕜} {k : ℕ} (hk : 1 ≤ k)
    {T₁ : TestFn 𝕜 →ₗ[𝕜] 𝕜} (h₁ : IsExtensionOfOrder K k T₁) :
    ∃ T₂ : TestFn 𝕜 →ₗ[𝕜] 𝕜, IsExtensionOfOrder K k T₂ ∧ T₂ ≠ T₁ ∧
      ∀ ψ : TestFn 𝕜, IsOneNearOrigin ψ → T₂ ψ = T₁ ψ := by
  let e₀ : MultiIdx := Function.update (0 : MultiIdx) 0 1
  have he₀_mem : e₀ ∈ multiIdxLe k := by
    rw [mem_multiIdxLe]
    have hdeg : multiDeg e₀ = 1 := by simp [multiDeg, e₀, Fin.sum_univ_four]
    omega
  have he₀_ne : e₀ ≠ 0 := fun h => by
    have := congrFun h 0; simp [e₀] at this
  let c : MultiIdx → 𝕜 := fun α => if α = e₀ then 1 else 0
  let T₂ : TestFn 𝕜 →ₗ[𝕜] 𝕜 := T₁ + deltaCombo k c
  refine ⟨T₂, isExtensionOfOrder_add_deltaCombo h₁ c, ?_, ?_⟩
  · intro hEq
    have hval := congrArg (fun T : TestFn 𝕜 →ₗ[𝕜] 𝕜 => T (basisTestFn 𝕜 e₀)) hEq
    change T₁ (basisTestFn 𝕜 e₀) + deltaCombo k c (basisTestFn 𝕜 e₀) = T₁ (basisTestFn 𝕜 e₀) at hval
    rw [deltaCombo_basisTestFn c he₀_mem] at hval
    simp [c] at hval
  · intro ψ hψ
    change T₁ ψ + deltaCombo k c ψ = T₁ ψ
    rw [deltaCombo_apply_isOneNearOrigin k c hψ]
    simp [c, he₀_ne.symm]

/-- Pullback of a test function under an orthogonal transformation (linear isometry equiv) `g` of `E4`. -/
def pullTest (g : E4 ≃ₗᵢ[ℝ] E4) (φ : TestFn 𝕜) : TestFn 𝕜 where
  toFun := fun x => φ (g.symm x)
  contDiff' := φ.contDiff.comp (g.symm.contDiff.of_le le_top)
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph g.symm.toHomeomorph
  tsupport_subset' := subset_univ _

/-- Point evaluation at `0` (`δ_0`) as a linear functional of order `0`. -/
def deltaZero (𝕜 : Type*) [RCLike 𝕜] : TestFn 𝕜 →ₗ[𝕜] 𝕜 :=
  deltaCombo 0 (fun _ => 1)

theorem deltaZero_apply (φ : TestFn 𝕜) : deltaZero 𝕜 φ = φ 0 := by
  rw [deltaZero, deltaCombo_apply]
  have hset : multiIdxLe 0 = {0} := by
    ext α
    simp only [mem_multiIdxLe, Finset.mem_singleton, Nat.le_zero]
    constructor
    · intro h0
      funext a
      have hle : α a ≤ multiDeg α :=
        Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
      simp only [Pi.zero_apply]
      omega
    · rintro rfl; simp [multiDeg]
  rw [hset, Finset.sum_singleton, one_mul, partialDeriv_zero_idx]

/-- **`O(4)`-invariance of `δ_0`:** every linear isometry `g : E4 ≃ₗᵢ[ℝ] E4` leaves `deltaZero 𝕜`
invariant, so rotational/orthogonal invariance never eliminates the contact constant `c 0`. -/
theorem deltaZero_pullTest (g : E4 ≃ₗᵢ[ℝ] E4) (φ : TestFn 𝕜) :
    deltaZero 𝕜 (pullTest g φ) = deltaZero 𝕜 φ := by
  simp [deltaZero_apply, pullTest]

/-- Laplacian evaluation at `0`: `φ ↦ ∑ a : Axis, ∂_a² φ(0)` (order `2`). -/
def laplacianAtZero (𝕜 : Type*) [RCLike 𝕜] : TestFn 𝕜 →ₗ[𝕜] 𝕜 :=
  deltaCombo 2 fun α => if ∃ a : Axis, α = Function.update (0 : MultiIdx) a 2 then 1 else 0

theorem laplacianAtZero_apply (φ : TestFn 𝕜) :
    laplacianAtZero 𝕜 φ = ∑ a : Axis, iteratedFDeriv ℝ 2 (φ : E4 → 𝕜) 0 ![basis a, basis a] := by
  rw [laplacianAtZero, deltaCombo_apply]
  have hdeg2 : ∀ a : Axis, multiDeg (Function.update (0 : MultiIdx) a 2) = 2 := fun a => by
    fin_cases a <;> simp [multiDeg, Fin.sum_univ_four]
  have hmem2 : ∀ a : Axis, Function.update (0 : MultiIdx) a 2 ∈ multiIdxLe 2 := fun a =>
    mem_multiIdxLe.mpr (hdeg2 a).le
  have hsub : (multiIdxLe 2).filter (fun α => ∃ a : Axis, α = Function.update (0 : MultiIdx) a 2) =
      Finset.univ.image (fun a : Axis => Function.update (0 : MultiIdx) a 2) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨hmem2 a, a, rfl⟩
  rw [show (∑ α ∈ multiIdxLe 2,
        (if ∃ a : Axis, α = Function.update (0 : MultiIdx) a 2 then (1 : 𝕜) else 0) *
          partialDeriv α (φ : E4 → 𝕜) 0) =
      ∑ α ∈ (multiIdxLe 2).filter (fun α => ∃ a : Axis, α = Function.update (0 : MultiIdx) a 2),
        partialDeriv α (φ : E4 → 𝕜) 0 by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp]
  rw [hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hhist : axisHist (![a, a] : Fin 2 → Axis) = Function.update (0 : MultiIdx) a 2 := by
      funext b
      unfold axisHist
      rw [Finset.card_filter, Fin.sum_univ_two]
      by_cases hba : b = a
      · subst hba; simp
      · have hab : a ≠ b := Ne.symm hba
        simp [hba, hab]
    have h := iteratedFDeriv_basis_eq_partialDeriv (x := (0 : E4))
      (φ.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (![a, a] : Fin 2 → Axis)
    rw [hhist] at h
    rw [← h]
    congr 1
    funext i; fin_cases i <;> rfl
  · intro a _ b _ hab
    have h0 := congrFun hab a
    by_contra hne
    simp [hne] at h0

theorem laplacianAtZero_isOneNearOrigin {ψ : TestFn 𝕜} (hψ : IsOneNearOrigin ψ) :
    laplacianAtZero 𝕜 ψ = 0 := by
  rw [laplacianAtZero, deltaCombo_apply_isOneNearOrigin 2 _ hψ]
  simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_exists]
  intro a ha
  have := congrFun ha a
  simp at this

/-- **`O(4)`-invariance of `laplacianAtZero`:** every linear isometry `g : E4 ≃ₗᵢ[ℝ] E4` leaves
`laplacianAtZero 𝕜` invariant (together with `laplacianAtZero_isOneNearOrigin` and
`laplacianAtZero_ne_zero`, adding `laplacianAtZero 𝕜` to any existing `O(4)`-invariant
order-`≤ k` extension with `k ≥ 2` yields a distinct one with identical pairings on all
`IsOneNearOrigin ψ`). -/
theorem laplacianAtZero_pullTest (g : E4 ≃ₗᵢ[ℝ] E4) (φ : TestFn 𝕜) :
    laplacianAtZero 𝕜 (pullTest g φ) = laplacianAtZero 𝕜 φ := by
  rw [laplacianAtZero_apply, laplacianAtZero_apply]
  have hcomp : iteratedFDeriv ℝ 2 (pullTest g φ : E4 → 𝕜) 0 =
      (iteratedFDeriv ℝ 2 (φ : E4 → 𝕜) 0).compContinuousLinearMap
        (fun _ => g.symm.toContinuousLinearMap) := by
    have hfun : (pullTest g φ : E4 → 𝕜) = (φ : E4 → 𝕜) ∘ (g.symm.toContinuousLinearMap : E4 → E4) := rfl
    rw [hfun]
    have h := g.symm.toContinuousLinearMap.iteratedFDeriv_comp_right (i := 2) φ.contDiff 0
      (WithTop.coe_le_coe.mpr le_top)
    simpa only [map_zero] using h
  rw [hcomp]
  set B := iteratedFDeriv ℝ 2 (φ : E4 → 𝕜) 0
  have hexpand : ∀ a : Axis,
      B ![g.symm (basis a), g.symm (basis a)] =
        ∑ b : Axis, ∑ c : Axis,
          (((g.symm (basis a) b) * (g.symm (basis a) c) : ℝ) • B ![basis b, basis c]) := by
    intro a
    let u := g.symm (basis a)
    have h1 : B ![u, u] = ∑ b : Axis, u b • B ![basis b, u] := by
      have hu : u = ∑ b : Axis, u b • basis b := eq_sum_smul_basis u
      have hupd : ∀ w : E4, ![w, u] = Function.update ![0, u] 0 w := fun w => by
        funext i; fin_cases i <;> simp
      have h1a : B ![u, u] =
          B.toMultilinearMap (Function.update ![0, u] 0 (∑ b : Axis, u b • basis b)) := by
        rw [← hu, ← hupd u]; rfl
      rw [h1a, MultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [MultilinearMap.map_update_smul]
      change u b • B (Function.update ![0, u] 0 (basis b)) = _
      rw [← hupd]
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h2 : B ![basis b, u] = ∑ c : Axis, u c • B ![basis b, basis c] := by
      have hu : u = ∑ c : Axis, u c • basis c := eq_sum_smul_basis u
      have hupd : ∀ w : E4, ![basis b, w] = Function.update ![basis b, 0] 1 w := fun w => by
        funext i; fin_cases i <;> simp
      have h2a : B ![basis b, u] =
          B.toMultilinearMap (Function.update ![basis b, 0] 1 (∑ c : Axis, u c • basis c)) := by
        rw [← hu, ← hupd u]; rfl
      rw [h2a, MultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [MultilinearMap.map_update_smul]
      change u c • B (Function.update ![basis b, 0] 1 (basis c)) = _
      rw [← hupd]
    rw [h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [smul_smul]
  have hterm : ∀ a : Axis,
      (B.compContinuousLinearMap fun _ => g.symm.toContinuousLinearMap) ![basis a, basis a] =
        B ![g.symm (basis a), g.symm (basis a)] := fun a => by
    change B (fun i => g.symm ((![basis a, basis a] : Fin 2 → E4) i)) = _
    congr 1; funext i; fin_cases i <;> rfl
  simp_rw [hterm, hexpand]
  rw [Finset.sum_comm]
  have hswap : ∀ b : Axis,
      (∑ a : Axis, ∑ c : Axis,
          (g.symm (basis a) b * g.symm (basis a) c) • B ![basis b, basis c]) =
        ∑ c : Axis, (∑ a : Axis, g.symm (basis a) b * g.symm (basis a) c) •
          B ![basis b, basis c] := fun b => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_smul]
  simp_rw [hswap]
  have hortho : ∀ b c : Axis,
      (∑ a : Axis, g.symm (basis a) b * g.symm (basis a) c) = if b = c then 1 else 0 := by
    intro b c
    have hcoeff : ∀ a d : Axis, g.symm (basis a) d = g (basis d) a := fun a d => by
      rw [← basis_inner d (g.symm (basis a)), ← basis_inner a (g (basis d)),
        ← g.inner_map_map (basis d) (g.symm (basis a)), g.apply_symm_apply, real_inner_comm]
    simp_rw [hcoeff]
    have hinner : ∑ a : Axis, g (basis b) a * g (basis c) a =
        inner ℝ (g (basis b)) (g (basis c)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hinner, g.inner_map_map, basis_inner, basis_eq]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [hortho]

/-- `laplacianAtZero 𝕜` is nonzero (witnessed by `basisTestFn 𝕜 (Function.update 0 0 2)`). -/
theorem laplacianAtZero_ne_zero : laplacianAtZero 𝕜 ≠ 0 := by
  intro h0
  let α₂ : MultiIdx := Function.update (0 : MultiIdx) 0 2
  have hmem : α₂ ∈ multiIdxLe 2 := by
    rw [mem_multiIdxLe]; simp [α₂, multiDeg, Fin.sum_univ_four]
  have hval := congrArg (fun T : TestFn 𝕜 →ₗ[𝕜] 𝕜 => T (basisTestFn 𝕜 α₂)) h0
  rw [laplacianAtZero, deltaCombo_basisTestFn _ hmem] at hval
  simp only [LinearMap.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false, not_exists] at hval
  exact hval 0 rfl

end PairingOneNearOrigin

/-! ## 5. Existence of finite-order extensions via Taylor subtraction & sharp `m = 4` threshold -/

section ExistenceAndThreshold

/-- Open `ℓ^∞` cube `{x : E4 | cubedist 0 x < R}` of radius `R`. -/
def cube (R : ℝ) : Set E4 := {x : E4 | cubedist (0 : E4) x < R}

theorem measurableSet_cube (R : ℝ) : MeasurableSet (cube R) :=
  (isOpen_lt (continuous_cubedist.comp (continuous_const.prodMk continuous_id))
    continuous_const).measurableSet

theorem cube_preimage_pi (R : ℝ) (hR : 0 < R) :
    cube R = (WithLp.ofLp (p := 2)) ⁻¹' (Set.univ.pi fun _ : Axis => Set.Ioo (-R) R) := by
  ext x
  simp only [cube, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ioo,
    forall_true_left, cubedist_zero_eq_norm_ofLp]
  rw [pi_norm_lt_iff hR]
  refine forall_congr' fun a => ?_
  rw [Real.norm_eq_abs, abs_lt]

/-- Exact Lebesgue volume of the 4D open cube `cube R` (`R > 0`): `volume (cube R) = ofReal (16 * R^4)`. -/
theorem volume_cube {R : ℝ} (hR : 0 < R) :
    volume (cube R) = ENNReal.ofReal (16 * R ^ 4) := by
  rw [cube_preimage_pi R hR]
  have hmeas : MeasurableSet (Set.univ.pi fun _ : Axis => Set.Ioo (-R) R) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [(PiLp.volume_preserving_ofLp (ι := Axis)).measure_preimage hmeas.nullMeasurableSet]
  change Measure.pi (fun _ : Axis => (volume : Measure ℝ))
      (Set.univ.pi fun _ : Axis => Set.Ioo (-R) R) = _
  rw [Measure.pi_pi]
  have h1 : (volume : Measure ℝ) (Set.Ioo (-R) R) = ENNReal.ofReal (2 * R) := by
    rw [Real.volume_Ioo]; ring_nf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1; ring

/-- Dyadic cube shell `shell R n := cube (R * 2⁻¹ ^ n) \ cube (R * 2⁻¹ ^ (n + 1))`. -/
def shell (R : ℝ) (n : ℕ) : Set E4 :=
  cube (R * (2⁻¹ : ℝ) ^ n) \ cube (R * (2⁻¹ : ℝ) ^ (n + 1))

theorem measurableSet_shell (R : ℝ) (n : ℕ) : MeasurableSet (shell R n) :=
  (measurableSet_cube _).diff (measurableSet_cube _)

theorem pairwise_disjoint_shell {R : ℝ} (hR : 0 < R) :
    Pairwise (Disjoint on shell R) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  have h1 : R * (2⁻¹ : ℝ) ^ (i + 1) ≤ cubedist (0 : E4) x := not_lt.mp hxi.2
  have h2 : cubedist (0 : E4) x < R * (2⁻¹ : ℝ) ^ j := hxj.1
  have hpow : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ (i + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
  have hmul : R * (2⁻¹ : ℝ) ^ j ≤ R * (2⁻¹ : ℝ) ^ (i + 1) :=
    mul_le_mul_of_nonneg_left hpow hR.le
  linarith

theorem iUnion_shell_eq {R : ℝ} (hR : 0 < R) :
    (⋃ n : ℕ, shell R n) = cube R \ {0} := by
  ext x
  simp only [Set.mem_iUnion, shell, Set.mem_sdiff, cube, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hlt, hge⟩
    have hpow : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    refine ⟨lt_of_lt_of_le hlt (by nlinarith), fun hx0 => ?_⟩
    subst hx0
    have h0 : cubedist (0 : E4) 0 = 0 := by simp [cubedist]
    rw [h0] at hge
    exact hge (by positivity)
  · rintro ⟨hlt, hne⟩
    have hpos : 0 < cubedist (0 : E4) x := cubedist_zero_pos_of_mem_punctured hne
    have htend : Filter.Tendsto (fun n : ℕ => R * (2⁻¹ : ℝ) ^ n) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul R
    have hex : ∃ n : ℕ, R * (2⁻¹ : ℝ) ^ n ≤ cubedist (0 : E4) x := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (cubedist (0 : E4) x / 2) (half_pos hpos)
      refine ⟨N, ?_⟩
      have h := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h
      linarith
    let m : ℕ := Nat.find hex
    have hm_spec : R * (2⁻¹ : ℝ) ^ m ≤ cubedist (0 : E4) x := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, pow_zero, mul_one] at hm_spec
      linarith
    refine ⟨m - 1, ?_, ?_⟩
    · have hmin := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
      exact not_le.mp hmin
    · rw [Nat.sub_add_cancel hm_pos]
      exact not_lt.mpr hm_spec

/-- Exact volume of a dyadic shell `shell R n` (`R > 0`): `ofReal (15 * R^4 * (2⁻¹^4)^n)`. -/
theorem volume_shell {R : ℝ} (hR : 0 < R) (n : ℕ) :
    volume (shell R n) = ENNReal.ofReal (15 * R ^ 4 * ((2⁻¹ : ℝ) ^ 4) ^ n) := by
  have hsub : cube (R * (2⁻¹ : ℝ) ^ (n + 1)) ⊆ cube (R * (2⁻¹ : ℝ) ^ n) := fun x hx => by
    have hpow : (2⁻¹ : ℝ) ^ (n + 1) ≤ (2⁻¹ : ℝ) ^ n :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ n)
    have : R * (2⁻¹ : ℝ) ^ (n + 1) ≤ R * (2⁻¹ : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hpow hR.le
    exact lt_of_lt_of_le hx this
  have hfin : volume (cube (R * (2⁻¹ : ℝ) ^ (n + 1))) ≠ ⊤ := by
    rw [volume_cube (by positivity)]
    exact ENNReal.ofReal_ne_top
  rw [shell, measure_sdiff hsub (measurableSet_cube _).nullMeasurableSet hfin,
    volume_cube (by positivity), volume_cube (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  rw [mul_pow, mul_pow, pow_succ (2⁻¹ : ℝ) n, mul_pow]
  have h24 : ((2⁻¹ : ℝ) ^ n) ^ 4 = ((2⁻¹ : ℝ) ^ 4) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
  rw [h24]
  ring

/-- **Dyadic shell integrability on `cube R`:**
for any `R > 0` and `k m : ℕ` with `m ≤ k + 3`, `fun x => ‖x‖ ^ k * (cubedist 0 x)⁻¹ ^ m` is
integrable on `cube R`. -/
theorem integrableOn_norm_pow_mul_cubedist_inv_pow {R : ℝ} (hR : 0 < R) {k m : ℕ}
    (hkm : m ≤ k + 3) :
    IntegrableOn (fun x : E4 => ‖x‖ ^ k * (cubedist (0 : E4) x)⁻¹ ^ m) (cube R) volume := by
  let f : E4 → ℝ := fun x => ‖x‖ ^ k * (cubedist (0 : E4) x)⁻¹ ^ m
  have hf_meas : AEStronglyMeasurable f (volume.restrict (cube R)) := by
    have hcont : ContinuousOn f (cube R \ {0}) := by
      refine ContinuousOn.mul (continuous_norm.pow k).continuousOn ?_
      refine ContinuousOn.pow ?_ m
      refine ContinuousOn.inv₀
        (continuous_cubedist.comp (continuous_const.prodMk continuous_id)).continuousOn ?_
      intro x hx
      exact (cubedist_zero_pos_of_mem_punctured hx.2).ne'
    have hmeas_diff : MeasurableSet (cube R \ {0}) :=
      (measurableSet_cube R).diff (measurableSet_singleton 0)
    have hae : (volume.restrict (cube R)) = (volume.restrict (cube R \ {0})) := by
      refine Measure.restrict_congr_set ?_
      refine ae_eq_set.mpr ⟨?_, by simp⟩
      simpa [Set.sdiff_sdiff_right_self] using
        (measure_mono_null Set.inter_subset_right (by simp : volume ({0} : Set E4) = 0))
    rw [hae]
    exact hcont.aestronglyMeasurable hmeas_diff
  refine ⟨hf_meas, ?_⟩
  rw [HasFiniteIntegral]
  have hdiff_ae : (cube R \ {0} : Set E4) =ᵐ[volume] cube R := by
    refine ae_eq_set.mpr ⟨by simp, ?_⟩
    simpa [Set.sdiff_sdiff_right_self] using
      (measure_mono_null Set.inter_subset_right (by simp : volume ({0} : Set E4) = 0))
  have hl_eq : ∫⁻ x in cube R, ‖f x‖ₑ = ∫⁻ x in (cube R \ {0}), ‖f x‖ₑ :=
    (setLIntegral_congr hdiff_ae).symm
  rw [hl_eq, ← iUnion_shell_eq hR,
    lintegral_iUnion (measurableSet_shell R) (pairwise_disjoint_shell hR)]
  let r_geom : ℝ := (2⁻¹ : ℝ) ^ (k + 4 - m)
  have hr_pos : 0 < r_geom := by positivity
  have hr_lt1 : r_geom < 1 := by
    dsimp only [r_geom]
    have hpos_exp : 1 ≤ k + 4 - m := by omega
    calc
      (2⁻¹ : ℝ) ^ (k + 4 - m) ≤ (2⁻¹ : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hpos_exp
      _ < 1 := by norm_num
  let C_geom : ℝ := 15 * 2 ^ (k + m) * R ^ (k + 4) * R⁻¹ ^ m
  have hC_nn : 0 ≤ C_geom := by positivity
  have hshell_le : ∀ n : ℕ,
      (∫⁻ x in shell R n, ‖f x‖ₑ) ≤ ENNReal.ofReal C_geom * (ENNReal.ofReal r_geom) ^ n := by
    intro n
    have hpt : ∀ x ∈ shell R n,
        ‖f x‖ₑ ≤ ENNReal.ofReal ((2 * R * (2⁻¹ : ℝ) ^ n) ^ k * (R * (2⁻¹ : ℝ) ^ (n + 1))⁻¹ ^ m) := by
      intro x hx
      have h1 : cubedist (0 : E4) x < R * (2⁻¹ : ℝ) ^ n := hx.1
      have h2 : R * (2⁻¹ : ℝ) ^ (n + 1) ≤ cubedist (0 : E4) x := not_lt.mp hx.2
      have hnorm : ‖x‖ ≤ 2 * R * (2⁻¹ : ℝ) ^ n := by
        have := norm_le_two_mul_cubedist_zero x; linarith
      have hinv : (cubedist (0 : E4) x)⁻¹ ≤ (R * (2⁻¹ : ℝ) ^ (n + 1))⁻¹ :=
        inv_anti₀ (by positivity) h2
      have hcd_nn : 0 ≤ cubedist (0 : E4) x := by rw [cubedist_zero_eq_norm_ofLp]; positivity
      have hfn_le : f x ≤ (2 * R * (2⁻¹ : ℝ) ^ n) ^ k * (R * (2⁻¹ : ℝ) ^ (n + 1))⁻¹ ^ m :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hnorm k)
          (pow_le_pow_left₀ (inv_nonneg.mpr hcd_nn) hinv m)
          (pow_nonneg (inv_nonneg.mpr hcd_nn) m) (by positivity)
      have hf_nn : 0 ≤ f x := mul_nonneg (pow_nonneg (norm_nonneg x) k) (pow_nonneg (inv_nonneg.mpr hcd_nn) m)
      rw [Real.enorm_eq_ofReal hf_nn]
      exact ENNReal.ofReal_le_ofReal hfn_le
    calc
      ∫⁻ x in shell R n, ‖f x‖ₑ
          ≤ ∫⁻ _x in shell R n,
              ENNReal.ofReal ((2 * R * (2⁻¹ : ℝ) ^ n) ^ k * (R * (2⁻¹ : ℝ) ^ (n + 1))⁻¹ ^ m) :=
        setLIntegral_mono' (measurableSet_shell R n) hpt
      _ = ENNReal.ofReal ((2 * R * (2⁻¹ : ℝ) ^ n) ^ k * (R * (2⁻¹ : ℝ) ^ (n + 1))⁻¹ ^ m) *
            volume (shell R n) := by rw [setLIntegral_const]
      _ = ENNReal.ofReal C_geom * (ENNReal.ofReal r_geom) ^ n := by
        rw [volume_shell hR n, ← ENNReal.ofReal_pow hr_pos.le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hC_nn]
        congr 1
        have hinv_pow : (R * (2⁻¹ : ℝ) ^ (n + 1))⁻¹ ^ m = R⁻¹ ^ m * 2 ^ m * (2 ^ m) ^ n := by
          rw [mul_inv, inv_pow, inv_inv, mul_pow, pow_succ, mul_pow, ← pow_mul, mul_comm n m,
            pow_mul]
          ring
        have h2k : (2 * R * (2⁻¹ : ℝ) ^ n) ^ k = 2 ^ k * R ^ k * ((2⁻¹ : ℝ) ^ k) ^ n := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm n k, pow_mul]
        have hexp_n : ((2⁻¹ : ℝ) ^ k) ^ n * (2 ^ m) ^ n * ((2⁻¹ : ℝ) ^ 4) ^ n = r_geom ^ n := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          dsimp only [r_geom]
          have hsub : k + 4 = (k + 4 - m) + m := by omega
          have h2 : (2⁻¹ : ℝ) ^ k * 2 ^ m * (2⁻¹ : ℝ) ^ 4 = (2⁻¹ : ℝ) ^ (k + 4) * 2 ^ m := by
            rw [pow_add]; ring
          conv_lhs => rw [h2, hsub, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num),
            one_pow, mul_one]
        rw [hinv_pow, h2k]
        dsimp only [C_geom]
        calc
          2 ^ k * R ^ k * ((2⁻¹ : ℝ) ^ k) ^ n * (R⁻¹ ^ m * 2 ^ m * (2 ^ m) ^ n) *
              (15 * R ^ 4 * ((2⁻¹ : ℝ) ^ 4) ^ n)
              = (15 * (2 ^ k * 2 ^ m) * (R ^ k * R ^ 4) * R⁻¹ ^ m) *
                  (((2⁻¹ : ℝ) ^ k) ^ n * (2 ^ m) ^ n * ((2⁻¹ : ℝ) ^ 4) ^ n) := by ring
          _ = 15 * 2 ^ (k + m) * R ^ (k + 4) * R⁻¹ ^ m * r_geom ^ n := by
            rw [hexp_n, ← pow_add, ← pow_add]
  calc
    (∑' n : ℕ, ∫⁻ x in shell R n, ‖f x‖ₑ)
        ≤ ∑' n : ℕ, ENNReal.ofReal C_geom * (ENNReal.ofReal r_geom) ^ n :=
      ENNReal.tsum_le_tsum hshell_le
    _ = ENNReal.ofReal C_geom * ∑' n : ℕ, (ENNReal.ofReal r_geom) ^ n := ENNReal.tsum_mul_left
    _ < ⊤ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      rw [ENNReal.tsum_geometric]
      refine ENNReal.inv_lt_top.mpr (tsub_pos_of_lt ?_)
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hr_lt1

/-- For every `m : ℕ`, `fun x : E4 => ‖x‖⁻¹ ^ m` satisfies `HasInversePolyBound _ m 1`. -/
theorem norm_inv_pow_hasInversePolyBound (m : ℕ) :
    HasInversePolyBound (fun x : E4 => ‖x‖⁻¹ ^ m) m 1 := by
  refine ⟨zero_le_one, fun r hr _ x hx => ?_⟩
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hle : r ≤ ‖x‖ := hx.trans (cubedist_zero_le_norm x)
  exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg x)) (inv_anti₀ hr hle) m

/-- **Sharpness at the `m = 4` threshold:** for every `m ≥ 4`, `fun x : E4 => ‖x‖⁻¹ ^ m` is
**not** integrable on `Metric.ball (0 : E4) 1`. -/
theorem not_integrableOn_norm_inv_pow_of_four_le {m : ℕ} (hm : 4 ≤ m) :
    ¬ IntegrableOn (fun x : E4 => ‖x‖⁻¹ ^ m) (Metric.ball (0 : E4) 1) volume := by
  intro hint
  have hfin : (∫⁻ x in Metric.ball (0 : E4) 1, ‖(‖x‖⁻¹ ^ m : ℝ)‖ₑ) < ⊤ := hint.2
  -- Every shell `shell (1/2) n` lies inside `Metric.ball 0 1` since `‖x‖ ≤ 2 * cubedist 0 x < 1`.
  have hsub : (⋃ n : ℕ, shell (1 / 2) n) ⊆ Metric.ball (0 : E4) 1 := by
    rw [iUnion_shell_eq (by norm_num)]
    intro x hx
    rw [mem_ball_zero_iff]
    have h1 : cubedist (0 : E4) x < 1 / 2 := hx.1
    have h2 := norm_le_two_mul_cubedist_zero x
    linarith
  have hlower : ∀ n : ℕ, ENNReal.ofReal (15 / 16) ≤
      ∫⁻ x in shell (1 / 2) n, ‖(‖x‖⁻¹ ^ m : ℝ)‖ₑ := fun n => by
    have hpt : ∀ x ∈ shell (1 / 2) n,
        ENNReal.ofReal ((2 ^ 4) ^ n) ≤ ‖(‖x‖⁻¹ ^ m : ℝ)‖ₑ := fun x hx => by
      have h1 : cubedist (0 : E4) x < (1 / 2) * (2⁻¹ : ℝ) ^ n := hx.1
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 => by
        subst h0
        have hnot : ¬ cubedist (0 : E4) 0 < (1 / 2) * (2⁻¹ : ℝ) ^ (n + 1) := hx.2
        have hc0 : cubedist (0 : E4) 0 = 0 := by simp [cubedist]
        rw [hc0] at hnot
        exact hnot (by positivity)
      have hnorm_lt : ‖x‖ < (2⁻¹ : ℝ) ^ n := by
        have := norm_le_two_mul_cubedist_zero x; linarith
      have hinv_ge : (2 : ℝ) ^ n ≤ ‖x‖⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hpos]
        simpa [inv_pow] using hnorm_lt.le
      have hge1 : (1 : ℝ) ≤ ‖x‖⁻¹ :=
        (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hinv_ge
      have hm_ge : (2 ^ 4 : ℝ) ^ n ≤ ‖x‖⁻¹ ^ m := by
        calc
          (2 ^ 4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ ‖x‖⁻¹ ^ 4 := pow_le_pow_left₀ (by positivity) hinv_ge 4
          _ ≤ ‖x‖⁻¹ ^ m := pow_le_pow_right₀ hge1 hm
      rw [Real.enorm_eq_ofReal (by positivity)]
      exact ENNReal.ofReal_le_ofReal hm_ge
    calc
      ENNReal.ofReal (15 / 16)
          = ENNReal.ofReal ((2 ^ 4 : ℝ) ^ n) * volume (shell (1 / 2) n) := by
            rw [volume_shell (by norm_num) n, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hcancel : (2 ^ 4 : ℝ) ^ n * ((2⁻¹ : ℝ) ^ 4) ^ n = 1 := by
              rw [← mul_pow, ← mul_pow]; norm_num
            calc
              (15 / 16 : ℝ) = 15 * (1 / 2 : ℝ) ^ 4 * 1 := by norm_num
              _ = 15 * (1 / 2 : ℝ) ^ 4 * ((2 ^ 4 : ℝ) ^ n * ((2⁻¹ : ℝ) ^ 4) ^ n) := by rw [hcancel]
              _ = (2 ^ 4 : ℝ) ^ n * (15 * (1 / 2 : ℝ) ^ 4 * ((2⁻¹ : ℝ) ^ 4) ^ n) := by ring
      _ = ∫⁻ _x in shell (1 / 2) n, ENNReal.ofReal ((2 ^ 4 : ℝ) ^ n) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in shell (1 / 2) n, ‖(‖x‖⁻¹ ^ m : ℝ)‖ₑ :=
            setLIntegral_mono' (measurableSet_shell (1 / 2) n) hpt
  have htop : (⊤ : ENNReal) ≤ ∫⁻ x in Metric.ball (0 : E4) 1, ‖(‖x‖⁻¹ ^ m : ℝ)‖ₑ := by
    calc
      (⊤ : ENNReal) = ∑' _n : ℕ, ENNReal.ofReal (15 / 16) := by
        symm
        exact ENNReal.tsum_const_eq_top_of_ne_zero
          (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      _ ≤ ∑' n : ℕ, ∫⁻ x in shell (1 / 2) n, ‖(‖x‖⁻¹ ^ m : ℝ)‖ₑ :=
        ENNReal.tsum_le_tsum hlower
      _ = ∫⁻ x in (⋃ n : ℕ, shell (1 / 2) n), ‖(‖x‖⁻¹ ^ m : ℝ)‖ₑ :=
        (lintegral_iUnion (measurableSet_shell (1 / 2)) (pairwise_disjoint_shell (by norm_num)) _).symm
      _ ≤ ∫⁻ x in Metric.ball (0 : E4) 1, ‖(‖x‖⁻¹ ^ m : ℝ)‖ₑ := lintegral_mono_set hsub
  exact not_lt_of_ge htop hfin

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Uniform exterior bound on `(cube R)ᶜ` for any `R > 0` under `HasInversePolyBound K m A`. -/
theorem norm_le_exterior_cube {K : E4 → 𝕜} {m : ℕ} {A : ℝ} (hK : HasInversePolyBound K m A)
    {R : ℝ} (hR : 0 < R) {x : E4} (hx : x ∈ (cube R)ᶜ) :
    ‖K x‖ ≤ A * (min R 1)⁻¹ ^ m := by
  have hle : min R 1 ≤ cubedist (0 : E4) x :=
    (min_le_left R 1).trans (not_lt.mp hx)
  exact hK.2 (min R 1) (lt_min hR zero_lt_one) (min_le_right R 1) x hle

/-- Pointwise bound on `cube R \ {0}` for any `R > 0` under `HasInversePolyBound K m A`:
`‖K x‖ ≤ A * max 1 (R ^ m) * (cubedist 0 x)⁻¹ ^ m`. -/
theorem norm_le_interior_cube {K : E4 → 𝕜} {m : ℕ} {A : ℝ} (hK : HasInversePolyBound K m A)
    {R : ℝ} (_hR : 0 < R) {x : E4} (hx : x ∈ cube R \ {0}) :
    ‖K x‖ ≤ A * max 1 (R ^ m) * (cubedist (0 : E4) x)⁻¹ ^ m := by
  have hpos : 0 < cubedist (0 : E4) x := cubedist_zero_pos_of_mem_punctured hx.2
  have hlt : cubedist (0 : E4) x < R := hx.1
  by_cases h1 : cubedist (0 : E4) x ≤ 1
  · exact (norm_le_of_cubedist_le_one hK hpos h1).trans <| by
      have : A * (cubedist (0 : E4) x)⁻¹ ^ m = A * 1 * (cubedist (0 : E4) x)⁻¹ ^ m := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left 1 (R ^ m)) hK.1) (by positivity)
  · push Not at h1
    have hR_ge : 1 ≤ R ^ m * (cubedist (0 : E4) x)⁻¹ ^ m := by
      rw [← mul_pow]
      refine one_le_pow₀ ?_
      rw [← div_eq_mul_inv, one_le_div hpos]
      exact hlt.le
    calc
      ‖K x‖ ≤ A := norm_le_of_one_le_cubedist hK h1.le
      _ ≤ A * (R ^ m * (cubedist (0 : E4) x)⁻¹ ^ m) := by
        simpa using mul_le_mul_of_nonneg_left hR_ge hK.1
      _ = A * R ^ m * (cubedist (0 : E4) x)⁻¹ ^ m := by ring
      _ ≤ A * max 1 (R ^ m) * (cubedist (0 : E4) x)⁻¹ ^ m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right 1 (R ^ m)) hK.1) (by positivity)

/-- Interior integrability of the Taylor-subtracted integrand on `cube R` for `R > 0` and
`m ≤ k + 3`, under `ContinuousOn K punctured` and `HasInversePolyBound K m A`. -/
theorem integrableOn_taylor_interior {K : E4 → 𝕜} {m : ℕ} {A : ℝ}
    (hcont : ContinuousOn K punctured) (hK : HasInversePolyBound K m A)
    {R : ℝ} (hR : 0 < R) {k : ℕ} (hkm : m ≤ k + 3) (φ : TestFn 𝕜) :
    IntegrableOn (fun x : E4 => K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x))
      (cube R) volume := by
  have hφ_smooth : ContDiff ℝ ∞ (φ : E4 → 𝕜) := φ.contDiff
  -- Bound `‖D^k φ‖` uniformly on `closedBall 0 (2 * R)`.
  have hcont_k : ContinuousOn (fun y : E4 => ‖iteratedFDeriv ℝ k (φ : E4 → 𝕜) y‖)
      (closedBall (0 : E4) (2 * R)) :=
    (hφ_smooth.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm.continuousOn
  obtain ⟨y_max, _, hy_max⟩ := (isCompact_closedBall (0 : E4) (2 * R)).exists_isMaxOn
    ⟨0, mem_closedBall_self (by positivity)⟩ hcont_k
  let M_φ : ℝ := max 0 ‖iteratedFDeriv ℝ k (φ : E4 → 𝕜) y_max‖
  have hM_nn : 0 ≤ M_φ := le_max_left _ _
  have hbd_k : ∀ y ∈ closedBall (0 : E4) (2 * R), ‖iteratedFDeriv ℝ k (φ : E4 → 𝕜) y‖ ≤ M_φ :=
    fun y hy => (hy_max hy).trans (le_max_right _ _)
  have hrem := norm_sub_taylorPolyLt_le hφ_smooth (by positivity : (0 : ℝ) ≤ 2 * R) hM_nn hbd_k
  have hdom : IntegrableOn
      (fun x : E4 => (A * max 1 (R ^ m) * M_φ) * (‖x‖ ^ k * (cubedist (0 : E4) x)⁻¹ ^ m))
      (cube R) volume :=
    (integrableOn_norm_pow_mul_cubedist_inv_pow hR hkm).const_mul _
  have hae_meas : AEStronglyMeasurable
      (fun x : E4 => K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x))
      (volume.restrict (cube R)) := by
    have hcont_prod : ContinuousOn
        (fun x : E4 => K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)) (cube R \ {0}) :=
      (hcont.mono fun x hx => hx.2).mul
        (φ.continuous.continuousOn.sub (contDiff_taylorPolyLt k (φ : E4 → 𝕜)).continuous.continuousOn)
    have hae : volume.restrict (cube R) = volume.restrict (cube R \ {0}) := by
      refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, by simp⟩)
      simpa [Set.sdiff_sdiff_right_self] using
        (measure_mono_null Set.inter_subset_right (by simp : volume ({0} : Set E4) = 0))
    rw [hae]
    exact hcont_prod.aestronglyMeasurable ((measurableSet_cube R).diff (measurableSet_singleton 0))
  refine hdom.mono' hae_meas ?_
  have h0_ae : ∀ᵐ x ∂(volume.restrict (cube R)), x ∈ cube R \ {0} := by
    rw [ae_restrict_iff' (measurableSet_cube R)]
    have hne0 : ∀ᵐ x : E4 ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne0] with x hx hmem
    exact ⟨hmem, hx⟩
  filter_upwards [h0_ae] with x hx
  have hx_ball : x ∈ closedBall (0 : E4) (2 * R) := by
    rw [mem_closedBall_zero_iff]
    have h1 := norm_le_two_mul_cubedist_zero x
    have h2 : cubedist (0 : E4) x < R := hx.1
    linarith
  have hA : 0 ≤ A := hK.1
  have hcd : 0 ≤ cubedist (0 : E4) x := by rw [cubedist_zero_eq_norm_ofLp]; positivity
  rw [norm_mul]
  calc
    ‖K x‖ * ‖(φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x‖
        ≤ (A * max 1 (R ^ m) * (cubedist (0 : E4) x)⁻¹ ^ m) * (M_φ * ‖x‖ ^ k) :=
      mul_le_mul (norm_le_interior_cube hK hR hx) (hrem x hx_ball) (norm_nonneg _) (by positivity)
    _ = (A * max 1 (R ^ m) * M_φ) * (‖x‖ ^ k * (cubedist (0 : E4) x)⁻¹ ^ m) := by ring

/-- Exterior integrability of `K * φ` on `(cube R)ᶜ` for any `R > 0`, under
`ContinuousOn K punctured` and `HasInversePolyBound K m A`. -/
theorem integrableOn_taylor_exterior {K : E4 → 𝕜} {m : ℕ} {A : ℝ}
    (hcont : ContinuousOn K punctured) (hK : HasInversePolyBound K m A)
    {R : ℝ} (hR : 0 < R) (φ : TestFn 𝕜) :
    IntegrableOn (fun x : E4 => K x * (φ : E4 → 𝕜) x) (cube R)ᶜ volume := by
  have hsub : (cube R)ᶜ ⊆ punctured := fun x hx h0 => by
    subst h0
    apply hx
    simpa [cube, cubedist] using hR
  have hcont_ext : ContinuousOn (fun x : E4 => K x * (φ : E4 → 𝕜) x) (cube R)ᶜ :=
    (hcont.mono hsub).mul φ.continuous.continuousOn
  have hsupp_comp : IsCompact (tsupport (φ : E4 → 𝕜)) := φ.hasCompactSupport
  have hbound : ∃ M_φ : ℝ, 0 ≤ M_φ ∧ ∀ x : E4, ‖(φ : E4 → 𝕜) x‖ ≤ M_φ := by
    obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    exact ⟨max 0 C, le_max_left _ _, fun x => (hC x).trans (le_max_right _ _)⟩
  obtain ⟨M_φ, hM_nn, hM_le⟩ := hbound
  have hdom : IntegrableOn
      (Set.indicator (tsupport (φ : E4 → 𝕜)) (fun _ : E4 => A * (min R 1)⁻¹ ^ m * M_φ))
      (cube R)ᶜ volume :=
    ((integrable_indicator_iff (isClosed_tsupport (φ : E4 → 𝕜)).measurableSet).mpr
      (integrableOn_const (hs := hsupp_comp.measure_lt_top.ne))).integrableOn
  refine hdom.mono' (hcont_ext.aestronglyMeasurable (measurableSet_cube R).compl) ?_
  filter_upwards [ae_restrict_mem (measurableSet_cube R).compl] with x hx
  by_cases hmem : x ∈ tsupport (φ : E4 → 𝕜)
  · have hA : 0 ≤ A := hK.1
    rw [Set.indicator_of_mem hmem, norm_mul]
    exact mul_le_mul (norm_le_exterior_cube hK hR hx) (hM_le x) (norm_nonneg _) (by positivity)
  · rw [Set.indicator_of_notMem hmem, image_eq_zero_of_notMem_tsupport hmem, mul_zero, norm_zero]

/-- Explicit Taylor-subtracted extension functional `taylorExtensionVal K R k φ` at cutoff cube
radius `R > 0` and subtraction order `k : ℕ`. -/
def taylorExtensionVal (K : E4 → 𝕜) (R : ℝ) (k : ℕ) (φ : TestFn 𝕜) : 𝕜 :=
  (∫ x in cube R, K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)) +
    ∫ x in (cube R)ᶜ, K x * (φ : E4 → 𝕜) x

/-- Linear map packaging `taylorExtensionVal` whenever `ContinuousOn K punctured`,
`HasInversePolyBound K m A`, `0 < R`, and `m ≤ k + 3`. -/
def taylorExtension {K : E4 → 𝕜} {m : ℕ} {A : ℝ}
    (hcont : ContinuousOn K punctured) (hK : HasInversePolyBound K m A)
    {R : ℝ} (hR : 0 < R) {k : ℕ} (hkm : m ≤ k + 3) : TestFn 𝕜 →ₗ[𝕜] 𝕜 where
  toFun := taylorExtensionVal K R k
  map_add' := fun φ₁ φ₂ => by
    unfold taylorExtensionVal
    have h1 := integrableOn_taylor_interior hcont hK hR hkm φ₁
    have h2 := integrableOn_taylor_interior hcont hK hR hkm φ₂
    have he1 := integrableOn_taylor_exterior hcont hK hR φ₁
    have he2 := integrableOn_taylor_exterior hcont hK hR φ₂
    have hint_eq : (fun x : E4 => K x * (((φ₁ + φ₂ : TestFn 𝕜) : E4 → 𝕜) x -
          taylorPolyLt k ((φ₁ + φ₂ : TestFn 𝕜) : E4 → 𝕜) x)) =
        fun x : E4 => K x * ((φ₁ : E4 → 𝕜) x - taylorPolyLt k (φ₁ : E4 → 𝕜) x) +
          K x * ((φ₂ : E4 → 𝕜) x - taylorPolyLt k (φ₂ : E4 → 𝕜) x) := by
      funext x
      have ht : taylorPolyLt k ((φ₁ + φ₂ : TestFn 𝕜) : E4 → 𝕜) x =
          taylorPolyLt k (φ₁ : E4 → 𝕜) x + taylorPolyLt k (φ₂ : E4 → 𝕜) x := by
        unfold taylorPolyLt
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [show ((φ₁ + φ₂ : TestFn 𝕜) : E4 → 𝕜) = fun y => (φ₁ : E4 → 𝕜) y + (φ₂ : E4 → 𝕜) y from rfl,
          partialDeriv_add α (φ₁.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))
            (φ₂.contDiff.contDiffAt.of_le (by exact_mod_cast le_top)), mul_add]
      rw [ht]
      change K x * (φ₁ x + φ₂ x - _) = _
      ring
    have hext_eq : (fun x : E4 => K x * ((φ₁ + φ₂ : TestFn 𝕜) : E4 → 𝕜) x) =
        fun x : E4 => K x * (φ₁ : E4 → 𝕜) x + K x * (φ₂ : E4 → 𝕜) x := by
      funext x; change K x * (φ₁ x + φ₂ x) = _; ring
    rw [hint_eq, hext_eq, integral_add h1 h2, integral_add he1 he2]
    ring
  map_smul' := fun a φ => by
    unfold taylorExtensionVal
    simp only [RingHom.id_apply]
    have hint_eq : (fun x : E4 => K x * (((a • φ : TestFn 𝕜) : E4 → 𝕜) x -
          taylorPolyLt k ((a • φ : TestFn 𝕜) : E4 → 𝕜) x)) =
        fun x : E4 => a • (K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)) := by
      funext x
      have ht : taylorPolyLt k ((a • φ : TestFn 𝕜) : E4 → 𝕜) x =
          a * taylorPolyLt k (φ : E4 → 𝕜) x := by
        unfold taylorPolyLt
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [show ((a • φ : TestFn 𝕜) : E4 → 𝕜) = fun y => a * (φ : E4 → 𝕜) y from rfl,
          partialDeriv_const_smul α a (φ.contDiff.contDiffAt.of_le (by exact_mod_cast le_top))]
        ring
      rw [ht]
      change K x * (a * φ x - a * _) = a * (K x * (φ x - _))
      ring
    have hext_eq : (fun x : E4 => K x * ((a • φ : TestFn 𝕜) : E4 → 𝕜) x) =
        fun x : E4 => a • (K x * (φ : E4 → 𝕜) x) := by
      funext x; change K x * (a * φ x) = a * (K x * φ x); ring
    rw [hint_eq, hext_eq, integral_smul, integral_smul, smul_add]

/-- **Main existence theorem:** under `ContinuousOn K punctured` and `HasInversePolyBound K m A`,
for every `R > 0` and every `k : ℕ` with `m ≤ k + 3` (equivalently `m - 3 ≤ k`),
`taylorExtension hcont hK hR hkm` is a genuine `IsExtensionOfOrder K k`. -/
theorem taylorExtension_isExtensionOfOrder {K : E4 → 𝕜} {m : ℕ} {A : ℝ}
    (hcont : ContinuousOn K punctured) (hK : HasInversePolyBound K m A)
    {R : ℝ} (hR : 0 < R) {k : ℕ} (hkm : m ≤ k + 3) :
    IsExtensionOfOrder K k (taylorExtension hcont hK hR hkm) := by
  constructor
  · -- Order `≤ k` bound on any compact set `C ⊆ E4`.
    intro C hC
    have hA : 0 ≤ A := hK.1
    let I_int : ℝ := ∫ x in cube R,
      (A * max 1 (R ^ m)) * (‖x‖ ^ k * (cubedist (0 : E4) x)⁻¹ ^ m)
    have hI_int_nn : 0 ≤ I_int :=
      setIntegral_nonneg (measurableSet_cube R) fun x _ => by
        have hcd : 0 ≤ cubedist (0 : E4) x := by rw [cubedist_zero_eq_norm_ofLp]; positivity
        positivity
    let M_ext : ℝ := A * (min R 1)⁻¹ ^ m * (volume C).toReal
    have hM_ext_nn : 0 ≤ M_ext := by positivity
    refine ⟨I_int + M_ext, add_nonneg hI_int_nn hM_ext_nn, fun φ hφ B hB hbd => ?_⟩
    -- Notice `‖D^k φ y‖ ≤ B` for ALL `y : E4` (zero outside `tsupport φ ⊆ C`!).
    have hbd_all : ∀ y : E4, ‖iteratedFDeriv ℝ k (φ : E4 → 𝕜) y‖ ≤ B := fun y => by
      by_cases hy : y ∈ C
      · exact hbd k le_rfl y hy
      · have hnot : y ∉ tsupport (φ : E4 → 𝕜) := fun hm => hy (hφ hm)
        have hnot' : y ∉ tsupport (iteratedFDeriv ℝ k (φ : E4 → 𝕜)) :=
          fun hm => hnot (tsupport_iteratedFDeriv_subset k hm)
        rw [image_eq_zero_of_notMem_tsupport hnot', norm_zero]
        exact hB
    have hrem := norm_sub_taylorPolyLt_le φ.contDiff
      (by positivity : (0 : ℝ) ≤ 2 * R) hB (fun y _ => hbd_all y)
    have h1_le : ‖∫ x in cube R, K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)‖ ≤
        I_int * B := by
      have hint_dom : IntegrableOn
          (fun x : E4 => ((A * max 1 (R ^ m)) * (‖x‖ ^ k * (cubedist (0 : E4) x)⁻¹ ^ m)) * B)
          (cube R) volume :=
        ((integrableOn_norm_pow_mul_cubedist_inv_pow hR hkm).const_mul _).mul_const B
      have h0_ae : ∀ᵐ x ∂(volume.restrict (cube R)), x ∈ cube R \ {0} := by
        rw [ae_restrict_iff' (measurableSet_cube R)]
        have hne0 : ∀ᵐ x : E4 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne0] with x hx hmem; exact ⟨hmem, hx⟩
      calc
        ‖∫ x in cube R, K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)‖
            ≤ ∫ x in cube R, ‖K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ x in cube R,
              ((A * max 1 (R ^ m)) * (‖x‖ ^ k * (cubedist (0 : E4) x)⁻¹ ^ m)) * B := by
          refine integral_mono_ae
            (integrableOn_taylor_interior hcont hK hR hkm φ).norm hint_dom ?_
          filter_upwards [h0_ae] with x hx
          have hx_ball : x ∈ closedBall (0 : E4) (2 * R) := by
            rw [mem_closedBall_zero_iff]
            have := norm_le_two_mul_cubedist_zero x
            have : cubedist (0 : E4) x < R := hx.1
            linarith
          have hcd : 0 ≤ cubedist (0 : E4) x := by rw [cubedist_zero_eq_norm_ofLp]; positivity
          rw [norm_mul]
          calc
            ‖K x‖ * ‖(φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x‖
                ≤ (A * max 1 (R ^ m) * (cubedist (0 : E4) x)⁻¹ ^ m) * (B * ‖x‖ ^ k) :=
              mul_le_mul (norm_le_interior_cube hK hR hx) (hrem x hx_ball)
                (norm_nonneg _) (by positivity)
            _ = (A * max 1 (R ^ m) * (‖x‖ ^ k * (cubedist (0 : E4) x)⁻¹ ^ m)) * B := by ring
        _ = I_int * B := by rw [integral_mul_const]
    have h2_le : ‖∫ x in (cube R)ᶜ, K x * (φ : E4 → 𝕜) x‖ ≤ M_ext * B := by
      have hdom : IntegrableOn
          (Set.indicator C (fun _ : E4 => A * (min R 1)⁻¹ ^ m * B)) (cube R)ᶜ volume :=
        ((integrable_indicator_iff hC.measurableSet).mpr
          (integrableOn_const (hs := hC.measure_lt_top.ne))).integrableOn
      calc
        ‖∫ x in (cube R)ᶜ, K x * (φ : E4 → 𝕜) x‖
            ≤ ∫ x in (cube R)ᶜ, ‖K x * (φ : E4 → 𝕜) x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in (cube R)ᶜ, Set.indicator C (fun _ : E4 => A * (min R 1)⁻¹ ^ m * B) x := by
          refine integral_mono_ae
            (integrableOn_taylor_exterior hcont hK hR φ).norm hdom ?_
          filter_upwards [ae_restrict_mem (measurableSet_cube R).compl] with x hx
          by_cases hxC : x ∈ C
          · rw [Set.indicator_of_mem hxC, norm_mul]
            have hφx : ‖(φ : E4 → 𝕜) x‖ ≤ B := by
              simpa [norm_iteratedFDeriv_zero] using hbd 0 (Nat.zero_le k) x hxC
            exact mul_le_mul (norm_le_exterior_cube hK hR hx) hφx (norm_nonneg _) (by positivity)
          · have hnot : x ∉ tsupport (φ : E4 → 𝕜) := fun hm => hxC (hφ hm)
            rw [Set.indicator_of_notMem hxC, image_eq_zero_of_notMem_tsupport hnot, mul_zero,
              norm_zero]
        _ ≤ ∫ x : E4, Set.indicator C (fun _ : E4 => A * (min R 1)⁻¹ ^ m * B) x := by
          refine setIntegral_le_integral
            ((integrable_indicator_iff hC.measurableSet).mpr
              (integrableOn_const (hs := hC.measure_lt_top.ne))) ?_
          exact Filter.Eventually.of_forall fun x =>
            Set.indicator_nonneg (fun _ _ => by positivity) x
        _ = M_ext * B := by
          rw [integral_indicator hC.measurableSet, setIntegral_const, smul_eq_mul,
            Measure.real_def]
          dsimp only [M_ext]; ring
    calc
      ‖taylorExtension hcont hK hR hkm φ‖
          ≤ ‖∫ x in cube R, K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)‖ +
              ‖∫ x in (cube R)ᶜ, K x * (φ : E4 → 𝕜) x‖ := norm_add_le _ _
      _ ≤ I_int * B + M_ext * B := add_le_add h1_le h2_le
      _ = (I_int + M_ext) * B := by ring
  · -- Agreement with `K` away from `0`.
    intro φ hφ
    change (∫ x in cube R, K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)) +
        (∫ x in (cube R)ᶜ, K x * (φ : E4 → 𝕜) x) = ∫ x : E4, K x * (φ : E4 → 𝕜) x
    have htp0 : ∀ x : E4, taylorPolyLt k (φ : E4 → 𝕜) x = 0 := fun x => by
      unfold taylorPolyLt
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [partialDeriv_eq_zero_of_notMem_tsupport α hφ, mul_zero]
    simp_rw [htp0, sub_zero]
    have hint1 : IntegrableOn (fun x : E4 => K x * (φ : E4 → 𝕜) x) (cube R) volume := by
      have h := integrableOn_taylor_interior hcont hK hR hkm φ
      simpa only [htp0, sub_zero] using h
    have hint2 : IntegrableOn (fun x : E4 => K x * (φ : E4 → 𝕜) x) (cube R)ᶜ volume :=
      integrableOn_taylor_exterior hcont hK hR φ
    exact integral_add_compl (measurableSet_cube R) (integrableOn_univ.mp <| by
      rw [← Set.union_compl_self (cube R)]
      exact hint1.union hint2)

/-- Existence corollary under `ContinuousOn K punctured` and `HasInversePolyBound K m A` for every
`k : ℕ` with `m ≤ k + 3` (in particular at the minimal order `k = m - 3`, which is `0` for `m ≤ 3`
and `m - 3` for `m ≥ 4`). -/
theorem exists_extension_of_inversePolyBound {K : E4 → 𝕜} {m : ℕ} {A : ℝ}
    (hcont : ContinuousOn K punctured) (hK : HasInversePolyBound K m A)
    {k : ℕ} (hkm : m ≤ k + 3) :
    ∃ T : TestFn 𝕜 →ₗ[𝕜] 𝕜, IsExtensionOfOrder K k T :=
  ⟨taylorExtension hcont hK zero_lt_one hkm,
    taylorExtension_isExtensionOfOrder hcont hK zero_lt_one hkm⟩

/-- **Explicit cutoff-radius dependence:** for `0 < R₁ ≤ R₂`, changing the subtraction cube radius
from `R₁` to `R₂` shifts `taylorExtension` by an explicit linear combination of `partialDeriv α · 0`
of order **strictly `< k`** (hence `0` when `k = 0`). -/
theorem taylorExtension_radius_sub {K : E4 → 𝕜} {m : ℕ} {A : ℝ}
    (hcont : ContinuousOn K punctured) (hK : HasInversePolyBound K m A)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) {k : ℕ} (hkm : m ≤ k + 3) (φ : TestFn 𝕜) :
    taylorExtension hcont hK hR₁ hkm φ - taylorExtension hcont hK (hR₁.trans_le hR₁₂) hkm φ =
      ∑ α ∈ multiIdxLt k,
        (∫ x in cube R₂ \ cube R₁, K x * (monomial α x : 𝕜)) * partialDeriv α (φ : E4 → 𝕜) 0 := by
  have hR₂ : 0 < R₂ := hR₁.trans_le hR₁₂
  have hsub : cube R₁ ⊆ cube R₂ := fun x hx => lt_of_lt_of_le hx hR₁₂
  have hdiff_meas : MeasurableSet (cube R₂ \ cube R₁) :=
    (measurableSet_cube R₂).diff (measurableSet_cube R₁)
  have hdisj1 : Disjoint (cube R₁) (cube R₂ \ cube R₁) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ => hx₂.2 hx₁
  have hunion1 : cube R₁ ∪ (cube R₂ \ cube R₁) = cube R₂ := Set.union_sdiff_cancel hsub
  have hdisj2 : Disjoint (cube R₂ \ cube R₁) (cube R₂)ᶜ :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ => hx₂ hx₁.1
  have hunion2 : (cube R₂ \ cube R₁) ∪ (cube R₂)ᶜ = (cube R₁)ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    tauto
  -- Split `∫_{cube R₂}` and `∫_{(cube R₁)ᶜ}` across the bounded annulus `cube R₂ \ cube R₁`.
  have hInt2 := integrableOn_taylor_interior hcont hK hR₂ hkm φ
  have hExt1 := integrableOn_taylor_exterior hcont hK hR₁ φ
  have hsplit_int :
      (∫ x in cube R₂, K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)) =
        (∫ x in cube R₁, K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)) +
        ∫ x in cube R₂ \ cube R₁, K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x) := by
    conv_lhs => rw [← hunion1]
    exact setIntegral_union hdisj1 hdiff_meas (hInt2.mono_set hsub)
      (hInt2.mono_set Set.sdiff_subset)
  have hsplit_ext :
      (∫ x in (cube R₁)ᶜ, K x * (φ : E4 → 𝕜) x) =
        (∫ x in cube R₂ \ cube R₁, K x * (φ : E4 → 𝕜) x) +
        ∫ x in (cube R₂)ᶜ, K x * (φ : E4 → 𝕜) x := by
    conv_lhs => rw [← hunion2]
    exact setIntegral_union hdisj2 (measurableSet_cube R₂).compl
      (hExt1.mono_set fun x hx => hx.2) (hExt1.mono_set fun x hx h1 => hx (hsub h1))
  have hdiff_eq : taylorExtension hcont hK hR₁ hkm φ - taylorExtension hcont hK hR₂ hkm φ =
      (∫ x in cube R₂ \ cube R₁, K x * (φ : E4 → 𝕜) x) -
      (∫ x in cube R₂ \ cube R₁, K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)) := by
    dsimp only [taylorExtension, LinearMap.coe_mk, AddHom.coe_mk, taylorExtensionVal]
    rw [hsplit_int, hsplit_ext]
    ring
  rw [hdiff_eq]
  have hIntA_ext : IntegrableOn (fun x : E4 => K x * (φ : E4 → 𝕜) x) (cube R₂ \ cube R₁) volume :=
    hExt1.mono_set fun x hx => hx.2
  have hIntA_rem : IntegrableOn
      (fun x : E4 => K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x))
      (cube R₂ \ cube R₁) volume :=
    hInt2.mono_set Set.sdiff_subset
  rw [← integral_sub hIntA_ext hIntA_rem]
  have hsub_fn : (fun x : E4 => K x * (φ : E4 → 𝕜) x -
        K x * ((φ : E4 → 𝕜) x - taylorPolyLt k (φ : E4 → 𝕜) x)) =
      fun x : E4 => ∑ α ∈ multiIdxLt k,
        (K x * (monomial α x : 𝕜)) * partialDeriv α (φ : E4 → 𝕜) 0 := by
    funext x
    unfold taylorPolyLt
    rw [← mul_sub, sub_sub_cancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [hsub_fn]
  -- Each monomial `K * monomial α` is bounded and continuous on the bounded annulus `cube R₂ \ cube R₁`.
  have hInt_mon : ∀ α ∈ multiIdxLt k,
      IntegrableOn (fun x : E4 => (K x * (monomial α x : 𝕜)) * partialDeriv α (φ : E4 → 𝕜) 0)
        (cube R₂ \ cube R₁) volume := fun α _ => by
    have hsub_punc : cube R₂ \ cube R₁ ⊆ punctured := fun x hx h0 => by
      subst h0; exact hx.2 (by simpa [cube, cubedist] using hR₁)
    have hcont_m : ContinuousOn (fun x : E4 => K x * (monomial α x : 𝕜)) (cube R₂ \ cube R₁) :=
      (hcont.mono hsub_punc).mul (contDiff_monomial_ofReal α).continuous.continuousOn
    have hfin_vol : volume (cube R₂ \ cube R₁) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.sdiff_subset) (by rw [volume_cube hR₂]; exact ENNReal.ofReal_lt_top)
    have hmon_bd : ∀ x ∈ cube R₂ \ cube R₁, ‖(monomial α x : 𝕜)‖ ≤ ∏ a : Axis, R₂ ^ (α a) := by
      intro x hx
      rw [RCLike.norm_ofReal, monomial, Finset.abs_prod]
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun a _ => ?_
      rw [abs_div, abs_pow, Nat.abs_cast]
      have hfac1 : (1 : ℝ) ≤ ((α a).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_pos (α a)
      calc
        |x a| ^ α a / ((α a).factorial : ℝ) ≤ |x a| ^ α a := div_le_self (by positivity) hfac1
        _ ≤ R₂ ^ α a := pow_le_pow_left₀ (abs_nonneg _)
          ((abs_apply_le_cubedist_zero x a).trans hx.1.le) _
    have hdom : IntegrableOn
        (fun _ : E4 => (A * (min R₁ 1)⁻¹ ^ m) * (∏ a : Axis, R₂ ^ (α a)))
        (cube R₂ \ cube R₁) volume := integrableOn_const (hs := hfin_vol.ne)
    refine (hdom.mono' (hcont_m.aestronglyMeasurable hdiff_meas) ?_).mul_const _
    filter_upwards [ae_restrict_mem hdiff_meas] with x hx
    rw [norm_mul]
    have hA : 0 ≤ A := hK.1
    exact mul_le_mul (norm_le_exterior_cube hK hR₁ hx.2) (hmon_bd x hx) (norm_nonneg _)
      (by positivity)
  rw [integral_finsetSum _ hInt_mon]
  refine Finset.sum_congr rfl fun α _ => by rw [integral_mul_const]

/-- **Application to `Fields.Euclidean`:** for every `h : Fields.Euclidean S` and any two field
insertions `v₁ v₂ : F.W`, there exists `m : ℕ` (coming from `h.capped`) such that for every
`k : ℕ` with `m ≤ k + 3`, `twoPointKernel S v₁ v₂` admits an order-`≤ k` complex extension `T`,
and any two order-`≤ k` extensions differ uniquely by a linear combination of `partialDeriv α · 0`
(`|α| ≤ k`). -/
theorem exists_extension_of_euclidean_twoPointKernel {F : Fields} {S : F.Kernel}
    (h : Euclidean S) (v₁ v₂ : F.W) :
    ∃ m : ℕ, ∀ k : ℕ, m ≤ k + 3 →
      (∃ T : TestFn ℂ →ₗ[ℂ] ℂ, IsExtensionOfOrder (twoPointKernel S v₁ v₂) k T) ∧
      (∀ T₁ T₂ : TestFn ℂ →ₗ[ℂ] ℂ,
        IsExtensionOfOrder (twoPointKernel S v₁ v₂) k T₁ →
        IsExtensionOfOrder (twoPointKernel S v₁ v₂) k T₂ →
        ∃! c : {α : MultiIdx // α ∈ multiIdxLe k} → ℂ,
          ∀ φ : TestFn ℂ, T₁ φ - T₂ φ = ∑ α : {α : MultiIdx // α ∈ multiIdxLe k},
            c α * partialDeriv α.1 (φ : E4 → ℂ) 0) := by
  obtain ⟨m, A, hK⟩ := twoPointKernel_hasInversePolyBound h v₁ v₂
  refine ⟨m, fun k hkm => ⟨?_, fun T₁ T₂ h₁ h₂ => extension_sub_exists_unique_coeffs h₁ h₂⟩⟩
  exact exists_extension_of_inversePolyBound (twoPointKernel_continuousOn_punctured h v₁ v₂) hK hkm

end ExistenceAndThreshold

/-! ## 6. Where `T002-17` changes the admissible kernels (contrast with `T002-09`) -/

section T002_17AdmissibilityContrast

/-- **Local negativity excludes all positive Borel measures:**
if `K : E4 → ℂ` is continuous on `punctured` and satisfies `(K x₀).re < 0` at some `x₀ ∈ punctured`,
then **no** positive Borel measure `μ : Measure E4` (finite or infinite) agrees with `(K ·).re`
on real smooth compactly supported test functions supported away from `0`. -/
theorem no_positive_measure_of_neg_re_point {K : E4 → ℂ}
    (hcont : ContinuousOn K punctured) {x₀ : E4} (hx₀ : x₀ ∈ punctured)
    (hneg : (K x₀).re < 0) :
    ¬ ∃ μ : Measure E4, ∀ φ : TestFn ℝ, (0 : E4) ∉ tsupport (φ : E4 → ℝ) →
      ∫ x : E4, (φ : E4 → ℝ) x ∂μ = ∫ x : E4, (K x).re * (φ : E4 → ℝ) x := by
  rintro ⟨μ, hμ⟩
  have hcont_re : ContinuousOn (fun x : E4 => (K x).re) punctured :=
    Complex.continuous_re.comp_continuousOn hcont
  have hopen : IsOpen (punctured ∩ {x : E4 | (K x).re < (K x₀).re / 2}) := by
    have h1 : IsOpen punctured := isClosed_singleton.isOpen_compl
    have hlt : ContinuousAt (fun x : E4 => (K x).re) x₀ :=
      hcont_re.continuousAt (h1.mem_nhds hx₀)
    have h2 : ∀ x ∈ punctured, ContinuousAt (fun y : E4 => (K y).re) x := fun x hx =>
      hcont_re.continuousAt (h1.mem_nhds hx)
    rw [isOpen_iff_mem_nhds]
    intro x ⟨hxp, hxlt⟩
    exact Filter.inter_mem (h1.mem_nhds hxp)
      ((h2 x hxp).eventually (isOpen_Iio.mem_nhds hxlt))
  have hx₀_mem : x₀ ∈ punctured ∩ {x : E4 | (K x).re < (K x₀).re / 2} :=
    ⟨hx₀, show (K x₀).re < (K x₀).re / 2 by linarith⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀_mem
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φ : TestFn ℝ :=
    ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hsupp_sub : tsupport (φ : E4 → ℝ) ⊆ Metric.ball x₀ r := by
    change tsupport (b : E4 → ℝ) ⊆ Metric.ball x₀ r
    rw [b.tsupport_eq]
    exact closedBall_subset_ball (by change r / 2 < r; linarith)
  have h0_not : (0 : E4) ∉ tsupport (φ : E4 → ℝ) := fun h0 =>
    (hr_sub (hsupp_sub h0)).1 rfl
  have heq := hμ φ h0_not
  -- LHS is `≥ 0` because `φ ≥ 0` everywhere (including if non-integrable under Bochner convention).
  have hlhs_nn : 0 ≤ ∫ x : E4, (φ : E4 → ℝ) x ∂μ :=
    integral_nonneg fun x => b.nonneg
  -- RHS is strictly `< 0` because `(K x).re * φ x ≤ 0` everywhere and `< (K x₀).re / 2 < 0` on `ball x₀ (r / 4)`.
  have hint : Integrable (fun x : E4 => (K x).re * (φ : E4 → ℝ) x) volume := by
    have hcont_c : Continuous (fun x : E4 => (K x).re * (φ : E4 → ℝ) x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ Metric.ball x₀ r
      · exact (hcont_re.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds
          (hr_sub hx).1)).mul φ.continuous.continuousAt
      · have hnot : x ∉ tsupport (φ : E4 → ℝ) := fun hm => hx (hsupp_sub hm)
        have hev : (fun y : E4 => (K y).re * (φ : E4 → ℝ) y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with y hy
          simp [hy]
        exact continuousAt_const.congr hev.symm
    exact hcont_c.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hle_zero : ∀ x : E4, (K x).re * (φ : E4 → ℝ) x ≤ 0 := fun x => by
    by_cases hx : x ∈ Metric.ball x₀ r
    · have hlt : (K x).re < (K x₀).re / 2 := (hr_sub hx).2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) b.nonneg
    · have hnot : x ∉ tsupport (φ : E4 → ℝ) := fun hm => hx (hsupp_sub hm)
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hball_int : IntegrableOn (fun x : E4 => (K x).re * (φ : E4 → ℝ) x)
      (Metric.ball x₀ (r / 4)) volume := hint.integrableOn
  have hconst_int : IntegrableOn (fun _ : E4 => (K x₀).re / 2)
      (Metric.ball x₀ (r / 4)) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hball_pos : 0 < (volume (Metric.ball x₀ (r / 4))).toReal :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ <| by
      rw [Metric.isOpen_ball.interior_eq]; exact ⟨x₀, mem_ball_self (by positivity)⟩).ne'
      measure_ball_lt_top.ne
  have hrhs_neg : ∫ x : E4, (K x).re * (φ : E4 → ℝ) x < 0 := by
    have h1 : (∫ x : E4, (K x).re * (φ : E4 → ℝ) x) ≤
        ∫ x in Metric.ball x₀ (r / 4), (K x).re * (φ : E4 → ℝ) x := by
      rw [← integral_add_compl measurableSet_ball hint]
      have hcompl_le : (∫ x in (Metric.ball x₀ (r / 4))ᶜ, (K x).re * (φ : E4 → ℝ) x) ≤ 0 :=
        integral_nonpos hle_zero
      linarith
    have h2 : (∫ x in Metric.ball x₀ (r / 4), (K x).re * (φ : E4 → ℝ) x) ≤
        ∫ _x in Metric.ball x₀ (r / 4), (K x₀).re / 2 := by
      refine setIntegral_mono_on hball_int hconst_int measurableSet_ball fun x hx => ?_
      have h1_eq : (φ : E4 → ℝ) x = 1 :=
        b.one_of_mem_closedBall (ball_subset_closedBall hx)
      have hlt : (K x).re < (K x₀).re / 2 :=
        (hr_sub (Metric.ball_subset_ball (by linarith) hx)).2
      rw [h1_eq, mul_one]
      exact hlt.le
    have h3 : (∫ _x in Metric.ball x₀ (r / 4), (K x₀).re / 2) < 0 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      exact mul_neg_of_pos_of_neg hball_pos (by linarith)
    linarith
  linarith

/-- **Prescribing an arbitrary value `z : 𝕜` on `ψ ≡ 1` near `0`:**
given ANY order-`≤ k` extension `T₀` of `K` (`[RCLike 𝕜]`), any `ψ` with `IsOneNearOrigin ψ`, and
ANY target `z : 𝕜`, adding `(z - T₀ ψ) • deltaZero 𝕜` produces an order-`≤ k` extension `T` with
`T ψ = z` (contrasting with the positive-measure lower bound `μ.real punctured ≤ t` of `T002-09`). -/
theorem exists_extension_with_prescribed_pairing {𝕜 : Type*} [RCLike 𝕜] {K : E4 → 𝕜} {k : ℕ}
    {T₀ : TestFn 𝕜 →ₗ[𝕜] 𝕜} (hT₀ : IsExtensionOfOrder K k T₀)
    {ψ : TestFn 𝕜} (hψ : IsOneNearOrigin ψ) (z : 𝕜) :
    ∃ T : TestFn 𝕜 →ₗ[𝕜] 𝕜, IsExtensionOfOrder K k T ∧ T ψ = z := by
  let c : MultiIdx → 𝕜 := fun α => if α = 0 then z - T₀ ψ else 0
  refine ⟨T₀ + deltaCombo k c, isExtensionOfOrder_add_deltaCombo hT₀ c, ?_⟩
  change T₀ ψ + deltaCombo k c ψ = z
  rw [deltaCombo_apply_isOneNearOrigin k c hψ]
  simp [c]

/-- **How `T002-17` changes the admissible kernels (main synthesis theorem):**
for any Euclidean field system `h : Fields.Euclidean S` and any nonzero time-reflection-odd
insertion `v : F.W` (`hv : F.adj timeAxis v = -v`, `hn : v ≠ 0`), let
`K := twoPointKernel S v v : E4 → ℂ` and `K_re := fun x => (K x).re : E4 → ℝ`. Then:
1. (`T002-17` excludes `T002-09`'s positive-measure class): **no** positive Borel measure `μ` on `E4`
   agrees with `K_re` on real test functions supported away from `0` (complementing
   `ReflectionOdd.not_ae_nonneg` in `T002_17` at the distributional-pairing level).
2. (Finite-order signed/complex extensions remain admissible and unconstrained on `ψ ≡ 1` near `0`):
   there exists `m : ℕ` (from `Fields.Euclidean.capped`) such that for every `k : ℕ` with
   `m ≤ k + 3`:
   - both `K` (over `ℂ`) and `K_re` (over `ℝ`) admit order-`≤ k` extensions,
   - any two order-`≤ k` complex extensions of `K` differ uniquely by `∑ α : {α // α ∈ multiIdxLe k}, c α * partialDeriv α.1 · 0`,
   - for any `ψ : TestFn ℂ` with `IsOneNearOrigin ψ` and any `z : ℂ`, there exists an order-`≤ k`
     extension `T` of `K` with `T ψ = z`,
   - for any `ψ_r : TestFn ℝ` with `IsOneNearOrigin ψ_r` and any `t : ℝ` (positive, zero, or
     negative), there exists an order-`≤ k` real extension `T_r` of `K_re` with `T_r ψ_r = t`. -/
theorem t002_17_changes_admissible_kernels {F : Fields} {S : F.Kernel}
    (h : Euclidean S) {v : F.W} (hv : F.adj timeAxis v = -v) (hn : v ≠ 0) :
    let K : E4 → ℂ := twoPointKernel S v v
    let K_re : E4 → ℝ := fun x => (K x).re
    (¬ ∃ μ : Measure E4, ∀ φ : TestFn ℝ, (0 : E4) ∉ tsupport (φ : E4 → ℝ) →
      ∫ x : E4, (φ : E4 → ℝ) x ∂μ = ∫ x : E4, K_re x * (φ : E4 → ℝ) x) ∧
    (∃ m : ℕ, ∀ k : ℕ, m ≤ k + 3 →
      (∀ (ψ : TestFn ℂ), IsOneNearOrigin ψ → ∀ z : ℂ,
        ∃ T : TestFn ℂ →ₗ[ℂ] ℂ, IsExtensionOfOrder K k T ∧ T ψ = z) ∧
      (∀ (ψ_r : TestFn ℝ), IsOneNearOrigin ψ_r → ∀ t : ℝ,
        ∃ T_r : TestFn ℝ →ₗ[ℝ] ℝ, IsExtensionOfOrder K_re k T_r ∧ T_r ψ_r = t) ∧
      (∀ T₁ T₂ : TestFn ℂ →ₗ[ℂ] ℂ,
        IsExtensionOfOrder K k T₁ → IsExtensionOfOrder K k T₂ →
        ∃! c : {α : MultiIdx // α ∈ multiIdxLe k} → ℂ,
          ∀ φ : TestFn ℂ, T₁ φ - T₂ φ = ∑ α : {α : MultiIdx // α ∈ multiIdxLe k},
            c α * partialDeriv α.1 (φ : E4 → ℂ) 0)) := by
  intro K K_re
  have hcont : ContinuousOn K punctured := twoPointKernel_continuousOn_punctured h v v
  obtain ⟨r, hr, hlt⟩ := exists_time_neg h hv hn
  have hx₀_mem : r • basis timeAxis ∈ punctured := time_ne_zero hr
  have hx₀_neg : (K (r • basis timeAxis)).re < 0 := (Complex.lt_def.mp hlt).1
  refine ⟨no_positive_measure_of_neg_re_point hcont hx₀_mem hx₀_neg, ?_⟩
  obtain ⟨m, A, hK⟩ := twoPointKernel_hasInversePolyBound h v v
  refine ⟨m, fun k hkm => ⟨?_, ?_, fun T₁ T₂ h₁ h₂ => extension_sub_exists_unique_coeffs h₁ h₂⟩⟩
  · intro ψ hψ z
    obtain ⟨T₀, hT₀⟩ := exists_extension_of_inversePolyBound hcont hK hkm
    exact exists_extension_with_prescribed_pairing hT₀ hψ z
  · intro ψ_r hψ_r t
    have hcont_re : ContinuousOn K_re punctured := Complex.continuous_re.comp_continuousOn hcont
    obtain ⟨T₀, hT₀⟩ := exists_extension_of_inversePolyBound hcont_re hK.re hkm
    exact exists_extension_with_prescribed_pairing hT₀ hψ_r t

/-- **Independent obstruction 1 (pure sign obstruction at order `0`):**
the bounded smooth negative kernel `K_neg x := -(1 : ℂ)` (`m = 0 ≤ 3`) is excluded from all
positive Borel measures, yet admits order-`0` signed extensions achieving ANY real value `t : ℝ`
(positive, zero, or negative) on any `ψ ≡ 1` near `0`. -/
theorem sign_obstruction_example :
    let K_neg : E4 → ℂ := fun _ => (-1 : ℂ)
    (¬ ∃ μ : Measure E4, ∀ φ : TestFn ℝ, (0 : E4) ∉ tsupport (φ : E4 → ℝ) →
      ∫ x : E4, (φ : E4 → ℝ) x ∂μ = ∫ x : E4, (K_neg x).re * (φ : E4 → ℝ) x) ∧
    (∀ ψ : TestFn ℝ, IsOneNearOrigin ψ → ∀ t : ℝ,
      ∃ T : TestFn ℝ →ₗ[ℝ] ℝ, IsExtensionOfOrder (fun x => (K_neg x).re) 0 T ∧ T ψ = t) := by
  intro K_neg
  have hcont : ContinuousOn K_neg punctured := continuousOn_const
  have h0_mem : basis timeAxis ∈ punctured := by
    intro h0
    have := congrArg (fun x : E4 => x timeAxis) h0
    simp at this
  have hneg : (K_neg (basis timeAxis)).re < 0 := by simp [K_neg]
  have hK_re : HasInversePolyBound (fun x => (K_neg x).re) 0 1 :=
    ⟨zero_le_one, fun _ _ _ _ _ => by simp [K_neg]⟩
  refine ⟨no_positive_measure_of_neg_re_point hcont h0_mem hneg, fun ψ hψ t => ?_⟩
  obtain ⟨T₀, hT₀⟩ := exists_extension_of_inversePolyBound
    (Complex.continuous_re.comp_continuousOn hcont) hK_re (by omega : 0 ≤ 0 + 3)
  exact exists_extension_with_prescribed_pairing hT₀ hψ t

/-- **Independent obstruction 2 (pure singularity obstruction at `m = 4`):**
the strictly positive singular kernel `K_sing x := ‖x‖⁻¹ ^ 4` on `punctured` is non-integrable on
`Metric.ball 0 1` (ruling out any finite positive measure with density `K_sing`), yet admits
order-`1` extensions (forming a `5`-dimensional affine space, `(1 + 4).choose 4 = 5`) achieving
arbitrary pairings on any `ψ ≡ 1` near `0`. -/
theorem singularity_obstruction_example :
    let K_sing : E4 → ℝ := fun x => ‖x‖⁻¹ ^ 4
    (¬ IntegrableOn K_sing (Metric.ball (0 : E4) 1) volume) ∧
    (multiIdxLe 1).card = 5 ∧
    (∀ ψ : TestFn ℝ, IsOneNearOrigin ψ → ∀ t : ℝ,
      ∃ T : TestFn ℝ →ₗ[ℝ] ℝ, IsExtensionOfOrder K_sing 1 T ∧ T ψ = t) := by
  intro K_sing
  have hcont : ContinuousOn K_sing punctured :=
    ((continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.mpr hx).pow 4)
  have hK := norm_inv_pow_hasInversePolyBound 4
  refine ⟨not_integrableOn_norm_inv_pow_of_four_le le_rfl, ?_, fun ψ hψ t => ?_⟩
  · rw [card_multiIdxLe 1]; decide
  · obtain ⟨T₀, hT₀⟩ := exists_extension_of_inversePolyBound hcont hK (by omega : 4 ≤ 1 + 3)
    exact exists_extension_with_prescribed_pairing hT₀ hψ t

end T002_17AdmissibilityContrast

/-! ## 7. Signed upstream provenance record -/

/-- Pinned upstream declarations cited and used in `T002_23`. -/
def t002_23_sources : LeanProvenance where
  localDecl := ``t002_17_changes_admissible_kernels
  sources := [
    { moduleName := `YM.Space.Configurations, declaration := ``YM.E4 },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.Points },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.points },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.conf },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.cubedist },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.continuous_cubedist },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.spaced },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.basis },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.basis_eq },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.basis_inner },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.basis_norm },
    { moduleName := `YM.Space.Index, declaration := ``YM.Axis },
    { moduleName := `YM.Space.Index, declaration := ``YM.timeAxis },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Kernel },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Euclidean },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Euclidean.smooth },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Euclidean.capped },
    { moduleName := `YM.Analysis.SmoothJets, declaration := ``YM.Analysis.D },
    { moduleName := `YM.Analysis.SmoothJets, declaration := ``YM.Analysis.cons_jet },
    { moduleName := `YM.Analysis.SmoothJets, declaration := ``YM.Analysis.sym_Jet }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_23_sources.sources do checkSource source

end

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_23
