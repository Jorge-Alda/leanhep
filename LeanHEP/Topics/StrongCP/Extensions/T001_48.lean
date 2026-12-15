/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_36
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Integer Weights Compatible with Finite Cluster Cancellation (`T001-48`)

Follow-up to `T001-36` (`LeanHEP.Topics.StrongCP.Extensions.T001_36`).

In `Ai:2024cnp` (`cpconservation.tex:L606-L613`), the authors motivate the
multiplicative functional equation `f(Δn₁ + Δn₂) = f(Δn₁) f(Δn₂)` (`#EQ-10`)
by requiring that the expectation value of a local observable in a subvolume
`Ω₁` be independent of the exterior subvolume `Ω₂` (`#ASSUMP-04`), and then
invoke unit modulus (`#ASSUMP-05`) to write `f(Δn) = e^{i Δn θ}`.

This file isolates and completely classifies the **purely finite algebraic
cancellation property** on integer sector weights `f : ℤ → ℂ`, keeping the
finite test-weight family strictly separate from physical cluster decomposition,
continuum/infinite-volume limits (`Ω → ∞`, `N₁, N₂ → ∞`), and non-integer
boundary windings (`L606`):

For finitely supported complex test weights `a, b : ℤ →₀ ℂ` and an observable
`O : ℤ → ℂ`, define
- `clusterNum f a b O = ∑_n ∑_m f(n + m) a(n) b(m) O(n)`,
- `clusterDen f a b   = ∑_n ∑_m f(n + m) a(n) b(m)`.

We say `FiniteClusterCancellable f` holds iff for every `a`, `O`, and every
pair `b₁, b₂ : ℤ →₀ ℂ` with `clusterDen f a b₁ ≠ 0` and `clusterDen f a b₂ ≠ 0`,
`clusterNum f a b₁ O / clusterDen f a b₁ = clusterNum f a b₂ O / clusterDen f a b₂`.

### Main Results
1. **Avoiding vanishing denominators.** Naive fixed test weights (e.g.
   `a = δ₀ + δ_n`) can hit a vanishing denominator when `f(n + m) = -f(m)`.
   For `a = c • δ₀ + δ_n` and `b = δ_m`, the denominator is `c f(m) + f(n+m)`.
   When the slopes `f(m)` are nonzero, the proofs choose `c` from `{1, 2}`
   for one constraint or `{1, 2, 3}` for two constraints
   (`exists_coeff_avoiding_root`, `exists_coeff_avoiding_two_roots`).
   If a slope vanishes, the denominator is constant. In
   `ne_zero_of_ne_zero` the shift makes that constant nonzero. If both
   terms vanish, no coefficient works for that probe. Hence one nonzero `c`
   serves two exterior points `m₁, m₂` iff neither has
   `f(mᵢ) = f(n+mᵢ) = 0` (`exists_two_point_dens_ne_zero_iff`).
2. **Complete classification (both directions).** `FiniteClusterCancellable f`
   holds iff `f = 0` or `∃ c₀ r : ℂ, c₀ ≠ 0 ∧ r ≠ 0 ∧ ∀ k : ℤ, f k = c₀ * r ^ k`
   (`finiteClusterCancellable_iff`), equivalently `f = 0` or
   `f k = c₀ * exp (I * k * θ)` with `c₀ ≠ 0` and complex `θ`
   (`finiteClusterCancellable_iff_exists_complex_angle`).
3. **Zero family and normalization at zero.**
   - `f = 0` satisfies `FiniteClusterCancellable` vacuously because every
     denominator vanishes (`zero_cancellable`, `clusterDen_zero`).
   - Unlike `SectorMultiplicative`, `FiniteClusterCancellable` is invariant
     under nonzero scalar rescaling `f ↦ c₀ • f` (`cancellable_smul_iff`).
   - Requiring `f 0 ≠ 0` removes only the zero family, leaving the free scale
     `c₀ = f 0 ≠ 0` (`finiteClusterCancellable_and_map_zero_ne_zero_iff`).
   - Requiring `f 0 = 1` removes both `f = 0` and the scale factor, making
     `FiniteClusterCancellable f ∧ f 0 = 1` equivalent to
     `SectorMultiplicative f ∧ f ≠ 0`
     (`finiteClusterCancellable_and_map_zero_eq_one_iff_multiplicative`).
4. **Real phase via `T001-36`.**
   - Unit modulus alone (`∀ k, ‖f k‖ = 1`) leaves an arbitrary unit-modulus
     global phase `c₀` (`finiteClusterCancellable_unit_iff_exists_real_phase_with_offset`),
     witnessed by `f = -1` (`const_neg_one_cancellable_unit_not_exp`).
   - Combining `FiniteClusterCancellable f`, `f 0 = 1`, and unit modulus
     (or `‖f k₀‖ = 1` at a single `k₀ ≠ 0`, or boundedness on `ℤ`) is
     equivalent to `∃ θ : ℝ, ∀ k : ℤ, f k = exp (I * k * θ)` via `T001-36`
     (`finiteClusterCancellable_normalized_unit_iff_exists_real_angle`,
     `exists_real_angle_of_cancellable_normalized_norm_one`,
     `finiteClusterCancellable_normalized_bounded_iff_exists_real_angle`).
5. **Separating witnesses and non-examples.**
   - `f = 2` is cancellable and nonzero but not multiplicative
     (`const_two_cancellable_not_multiplicative`).
   - `f = -1` is cancellable and unit-modulus but not `exp (i k θ)`
     (`const_neg_one_cancellable_unit_not_exp`).
   - `f k = 2 ^ k` is cancellable with `f 0 = 1` but not `exp (i k θ)` for
     real `θ` (`two_zpow_cancellable_normalized_not_real_phase`).
   - Point-supported (`δ₀`) and half-line (`1_{k ≥ 0}`) weights fail
     `FiniteClusterCancellable` (`single_point_not_cancellable`,
     `half_line_not_cancellable`).

**Scope honesty.** This file formalizes only the finite-support algebraic
cancellation test over `ℤ →₀ ℂ` and its connection to `T001-36`. It does NOT
formalize physical cluster decomposition in continuum QFT (`ASSUMP-04`),
infinite-volume or charge-cutoff limits, or non-integer boundary windings.

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L606-L613` (`Ai:2024cnp#ASSUMP-04`,
  `#ASSUMP-05`, `#EQ-10`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: medium`
-/

namespace LeanHEP.Topics.StrongCP.ClusterCancellation

open Complex
open LeanHEP.Topics.StrongCP.SectorWeights

/-- Numerator of the finite cluster-cancellation ratio:
`∑_n ∑_m f(n + m) a(n) b(m) O(n)` over finitely supported `a, b : ℤ →₀ ℂ`. -/
noncomputable def clusterNum (f : ℤ → ℂ) (a b : ℤ →₀ ℂ) (O : ℤ → ℂ) : ℂ :=
  a.sum fun n an => b.sum fun m bm => f (n + m) * an * bm * O n

/-- Denominator of the finite cluster-cancellation ratio:
`∑_n ∑_m f(n + m) a(n) b(m)` over finitely supported `a, b : ℤ →₀ ℂ`. -/
noncomputable def clusterDen (f : ℤ → ℂ) (a b : ℤ →₀ ℂ) : ℂ :=
  a.sum fun n an => b.sum fun m bm => f (n + m) * an * bm

/-- Finite algebraic cluster-cancellation property: for every fixed finitely
supported `a : ℤ →₀ ℂ` and observable `O : ℤ → ℂ`, the ratio
`clusterNum f a b O / clusterDen f a b` is independent of the finitely
supported test weight `b : ℤ →₀ ℂ` across all `b` with nonzero denominator. -/
def FiniteClusterCancellable (f : ℤ → ℂ) : Prop :=
  ∀ (a b₁ b₂ : ℤ →₀ ℂ) (O : ℤ → ℂ),
    clusterDen f a b₁ ≠ 0 →
    clusterDen f a b₂ ≠ 0 →
    clusterNum f a b₁ O / clusterDen f a b₁ = clusterNum f a b₂ O / clusterDen f a b₂

/-! ### 1. Basic evaluation lemmas and denominator avoidance -/

/-- The zero weight makes every denominator vanish identically. -/
theorem clusterDen_zero (a b : ℤ →₀ ℂ) : clusterDen (0 : ℤ → ℂ) a b = 0 := by
  simp [clusterDen]

/-- The zero weight satisfies `FiniteClusterCancellable` vacuously. -/
theorem zero_cancellable : FiniteClusterCancellable (0 : ℤ → ℂ) := by
  intro a b₁ b₂ O h₁ _
  exact absurd (clusterDen_zero a b₁) h₁

/-- Scaling `f` by a constant scales `clusterNum` by the same constant. -/
theorem clusterNum_smul (c : ℂ) (f : ℤ → ℂ) (a b : ℤ →₀ ℂ) (O : ℤ → ℂ) :
    clusterNum (fun k => c * f k) a b O = c * clusterNum f a b O := by
  unfold clusterNum
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- Scaling `f` by a constant scales `clusterDen` by the same constant. -/
theorem clusterDen_smul (c : ℂ) (f : ℤ → ℂ) (a b : ℤ →₀ ℂ) :
    clusterDen (fun k => c * f k) a b = c * clusterDen f a b := by
  unfold clusterDen
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- `FiniteClusterCancellable` is invariant under nonzero scalar rescaling. -/
theorem cancellable_smul_iff {c : ℂ} (hc : c ≠ 0) (f : ℤ → ℂ) :
    FiniteClusterCancellable (fun k => c * f k) ↔ FiniteClusterCancellable f := by
  constructor
  · intro hf a b₁ b₂ O h₁ h₂
    have hc₁ : clusterDen (fun k => c * f k) a b₁ ≠ 0 := by
      rw [clusterDen_smul]; exact mul_ne_zero hc h₁
    have hc₂ : clusterDen (fun k => c * f k) a b₂ ≠ 0 := by
      rw [clusterDen_smul]; exact mul_ne_zero hc h₂
    have heq := hf a b₁ b₂ O hc₁ hc₂
    rw [clusterNum_smul, clusterDen_smul, clusterNum_smul, clusterDen_smul,
      mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc] at heq
    exact heq
  · intro hf a b₁ b₂ O h₁ h₂
    rw [clusterDen_smul] at h₁ h₂
    have hb₁ : clusterDen f a b₁ ≠ 0 := right_ne_zero_of_mul h₁
    have hb₂ : clusterDen f a b₂ ≠ 0 := right_ne_zero_of_mul h₂
    rw [clusterNum_smul, clusterDen_smul, clusterNum_smul, clusterDen_smul,
      mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]
    exact hf a b₁ b₂ O hb₁ hb₂

/-- Evaluating `clusterDen` with a single-point `b = δ_m`. -/
theorem clusterDen_single_right (f : ℤ → ℂ) (a : ℤ →₀ ℂ) (m : ℤ) :
    clusterDen f a (Finsupp.single m 1) = a.sum fun n an => f (n + m) * an := by
  unfold clusterDen
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only
  rw [Finsupp.sum_single_index (by simp)]
  ring

/-- Evaluating `clusterNum` with a single-point `b = δ_m`. -/
theorem clusterNum_single_right (f : ℤ → ℂ) (a : ℤ →₀ ℂ) (m : ℤ) (O : ℤ → ℂ) :
    clusterNum f a (Finsupp.single m 1) O = a.sum fun n an => f (n + m) * an * O n := by
  unfold clusterNum
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only
  rw [Finsupp.sum_single_index (by simp)]
  ring

/-- Evaluating `clusterDen` on the two-point test weight `a = c • δ₀ + δ_n`
and `b = δ_m`. -/
theorem clusterDen_two_point (f : ℤ → ℂ) (c : ℂ) (n m : ℤ) :
    clusterDen f (Finsupp.single 0 c + Finsupp.single n 1) (Finsupp.single m 1) =
      c * f m + f (n + m) := by
  rw [clusterDen_single_right]
  rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; ring)]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp; ring

/-- Evaluating `clusterNum` on `a = c • δ₀ + δ_n` (`n ≠ 0`), `b = δ_m`, and the
indicator observable `O = δ₀`. -/
theorem clusterNum_two_point_delta0 (f : ℤ → ℂ) (c : ℂ) {n : ℤ} (hn : n ≠ 0) (m : ℤ) :
    clusterNum f (Finsupp.single 0 c + Finsupp.single n 1) (Finsupp.single m 1)
      (fun k => if k = 0 then 1 else 0) = c * f m := by
  rw [clusterNum_single_right]
  rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; ring)]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp [hn]; ring

/-- **Single-root denominator avoidance.** Given `u ≠ 0` and any `v`, at least
one `c ∈ {1, 2}` satisfies `c * u + v ≠ 0`. Fixing `c = 1` would fail when
`v = -u`. -/
theorem exists_coeff_avoiding_root {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ c * u + v ≠ 0 := by
  by_cases h1 : (1 : ℂ) * u + v = 0
  · refine ⟨2, two_ne_zero, ?_⟩
    intro h2
    have : u = 0 := by linear_combination h2 - h1
    exact hu this
  · exact ⟨1, one_ne_zero, h1⟩

/-- **Two-root denominator avoidance.** Given `u₁ ≠ 0`, `u₂ ≠ 0` and any
`v₁, v₂`, at least one `c ∈ {1, 2, 3}` makes both `c * u₁ + v₁` and
`c * u₂ + v₂` nonzero. Each linear equation has at most one root, so three
distinct nonzero choices suffice by pigeonhole. -/
theorem exists_coeff_avoiding_two_roots {u₁ u₂ : ℂ} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (v₁ v₂ : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ c * u₁ + v₁ ≠ 0 ∧ c * u₂ + v₂ ≠ 0 := by
  by_cases h11 : (1 : ℂ) * u₁ + v₁ = 0
  · by_cases h22 : (2 : ℂ) * u₂ + v₂ = 0
    · refine ⟨3, by norm_num, ?_, ?_⟩
      · intro h31
        have : (2 : ℂ) * u₁ = 0 := by linear_combination h31 - h11
        exact hu₁ ((mul_eq_zero.mp this).resolve_left (by norm_num))
      · intro h32
        have : u₂ = 0 := by linear_combination h32 - h22
        exact hu₂ this
    · refine ⟨2, by norm_num, ?_, h22⟩
      intro h21
      have : u₁ = 0 := by linear_combination h21 - h11
      exact hu₁ this
  · by_cases h12 : (1 : ℂ) * u₂ + v₂ = 0
    · by_cases h21 : (2 : ℂ) * u₁ + v₁ = 0
      · refine ⟨3, by norm_num, ?_, ?_⟩
        · intro h31
          have : u₁ = 0 := by linear_combination h31 - h21
          exact hu₁ this
        · intro h32
          have : (2 : ℂ) * u₂ = 0 := by linear_combination h32 - h12
          exact hu₂ ((mul_eq_zero.mp this).resolve_left (by norm_num))
      · refine ⟨2, by norm_num, h21, ?_⟩
        intro h22
        have : u₂ = 0 := by linear_combination h22 - h12
        exact hu₂ this
    · exact ⟨1, one_ne_zero, h11, h12⟩

/-- **Exact scope of denominator avoidance (`F001-48`).** For `a = c • δ₀ + δ_n`
and two exterior points `m₁, m₂`, one nonzero `c` makes both denominators nonzero
iff at each point `f mᵢ` and `f (n + mᵢ)` do not both vanish. If both vanish at
`mᵢ`, that denominator is zero for every `c`. Setting `m₁ = m₂` gives the
criterion for a single exterior point.
- **Signed-By:** `@philip-soerensen-physics` | `model: claude-opus-5-5` | `effort: max` -/
theorem exists_two_point_dens_ne_zero_iff (f : ℤ → ℂ) (n m₁ m₂ : ℤ) :
    (∃ c : ℂ, c ≠ 0 ∧
      clusterDen f (Finsupp.single 0 c + Finsupp.single n 1) (Finsupp.single m₁ 1) ≠ 0 ∧
      clusterDen f (Finsupp.single 0 c + Finsupp.single n 1) (Finsupp.single m₂ 1) ≠ 0) ↔
      (f m₁ ≠ 0 ∨ f (n + m₁) ≠ 0) ∧ (f m₂ ≠ 0 ∨ f (n + m₂) ≠ 0) := by
  simp only [clusterDen_two_point]
  constructor
  · rintro ⟨c, -, h₁, h₂⟩
    have key {u v : ℂ} (h : c * u + v ≠ 0) : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! hz
      exact h (by rw [hz.1, hz.2, mul_zero, add_zero])
    exact ⟨key h₁, key h₂⟩
  · rintro ⟨h₁, h₂⟩
    have flat {u v : ℂ} (hu : u = 0) (h : u ≠ 0 ∨ v ≠ 0) (c : ℂ) : c * u + v ≠ 0 := by
      rw [hu, mul_zero, zero_add]
      exact h.resolve_left (not_not.mpr hu)
    by_cases hu₁ : f m₁ = 0
    · by_cases hu₂ : f m₂ = 0
      · exact ⟨1, one_ne_zero, flat hu₁ h₁ 1, flat hu₂ h₂ 1⟩
      · obtain ⟨c, hc, h⟩ := exists_coeff_avoiding_root hu₂ (f (n + m₂))
        exact ⟨c, hc, flat hu₁ h₁ c, h⟩
    · by_cases hu₂ : f m₂ = 0
      · obtain ⟨c, hc, h⟩ := exists_coeff_avoiding_root hu₁ (f (n + m₁))
        exact ⟨c, hc, h, flat hu₂ h₂ c⟩
      · exact exists_coeff_avoiding_two_roots hu₁ hu₂ _ _

/-! ### 2. Factorization sufficiency and necessity -/

/-- Factorization of `clusterNum` when `f k = c₀ * r ^ k` (`r ≠ 0`). -/
theorem clusterNum_scaled_zpow (c₀ : ℂ) {r : ℂ} (hr : r ≠ 0)
    (a b : ℤ →₀ ℂ) (O : ℤ → ℂ) :
    clusterNum (fun k => c₀ * r ^ k) a b O =
      c₀ * (a.sum fun n an => r ^ n * an * O n) * (b.sum fun m bm => r ^ m * bm) := by
  unfold clusterNum
  simp only [Finsupp.sum]
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [zpow_add₀ hr]
  ring

/-- Factorization of `clusterDen` when `f k = c₀ * r ^ k` (`r ≠ 0`). -/
theorem clusterDen_scaled_zpow (c₀ : ℂ) {r : ℂ} (hr : r ≠ 0)
    (a b : ℤ →₀ ℂ) :
    clusterDen (fun k => c₀ * r ^ k) a b =
      c₀ * (a.sum fun n an => r ^ n * an) * (b.sum fun m bm => r ^ m * bm) := by
  unfold clusterDen
  simp only [Finsupp.sum]
  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [zpow_add₀ hr]
  ring

/-- **Sufficiency:** every scaled geometric weight `k ↦ c₀ * r ^ k` (`r ≠ 0`)
satisfies `FiniteClusterCancellable` (including `c₀ = 0` vacuously). -/
theorem cancellable_of_scaled_zpow (c₀ : ℂ) {r : ℂ} (hr : r ≠ 0) :
    FiniteClusterCancellable (fun k : ℤ => c₀ * r ^ k) := by
  intro a b₁ b₂ O h₁ h₂
  rw [clusterDen_scaled_zpow c₀ hr] at h₁ h₂
  have hb₁ : (b₁.sum fun m bm => r ^ m * bm) ≠ 0 := right_ne_zero_of_mul h₁
  have hb₂ : (b₂.sum fun m bm => r ^ m * bm) ≠ 0 := right_ne_zero_of_mul h₂
  rw [clusterNum_scaled_zpow c₀ hr, clusterDen_scaled_zpow c₀ hr,
      clusterNum_scaled_zpow c₀ hr, clusterDen_scaled_zpow c₀ hr]
  rw [mul_div_mul_right _ _ hb₁, mul_div_mul_right _ _ hb₂]

/-- **Nowhere-vanishing lemma:** a nonzero weight satisfying
`FiniteClusterCancellable` cannot vanish at any integer `k₂`. -/
theorem ne_zero_of_ne_zero {f : ℤ → ℂ} (hf : FiniteClusterCancellable f)
    {k₁ : ℤ} (hk₁ : f k₁ ≠ 0) (k₂ : ℤ) : f k₂ ≠ 0 := by
  intro hk₂
  have hne : k₁ - k₂ ≠ 0 := by
    intro h
    have heq : k₁ = k₂ := sub_eq_zero.mp h
    exact hk₁ (heq ▸ hk₂)
  obtain ⟨c, hc, hden₁⟩ := exists_coeff_avoiding_root hk₁ (f ((k₁ - k₂) + k₁))
  let a : ℤ →₀ ℂ := Finsupp.single 0 c + Finsupp.single (k₁ - k₂) 1
  let b₁ : ℤ →₀ ℂ := Finsupp.single k₁ 1
  let b₂ : ℤ →₀ ℂ := Finsupp.single k₂ 1
  let O : ℤ → ℂ := fun k => if k = 0 then 1 else 0
  have hd₁ : clusterDen f a b₁ ≠ 0 := by
    dsimp [a, b₁]
    rw [clusterDen_two_point f c (k₁ - k₂) k₁]
    exact hden₁
  have hd₂ : clusterDen f a b₂ ≠ 0 := by
    dsimp [a, b₂]
    rw [clusterDen_two_point f c (k₁ - k₂) k₂, hk₂, mul_zero, zero_add, sub_add_cancel]
    exact hk₁
  have heq := hf a b₁ b₂ O hd₁ hd₂
  dsimp [a, b₁, b₂, O] at heq
  rw [clusterNum_two_point_delta0 f c hne k₁, clusterDen_two_point f c (k₁ - k₂) k₁,
      clusterNum_two_point_delta0 f c hne k₂, clusterDen_two_point f c (k₁ - k₂) k₂] at heq
  rw [hk₂, mul_zero, zero_div] at heq
  have hnum : c * f k₁ = 0 := (div_eq_zero_iff.mp heq).resolve_right hden₁
  exact mul_ne_zero hc hk₁ hnum

/-- **Scaled multiplicativity:** every weight satisfying `FiniteClusterCancellable`
obeys `f 0 * f (n + m) = f n * f m` for all `n, m : ℤ`. -/
theorem map_zero_mul_add {f : ℤ → ℂ} (hf : FiniteClusterCancellable f) (n m : ℤ) :
    f 0 * f (n + m) = f n * f m := by
  by_cases h0 : f 0 = 0
  · have hfn : f n = 0 := by
      by_contra hn
      exact ne_zero_of_ne_zero hf hn 0 h0
    simp [h0, hfn]
  · by_cases hn : n = 0
    · subst hn; simp
    · have hm : f m ≠ 0 := ne_zero_of_ne_zero hf h0 m
      obtain ⟨c, hc, hd₁_val, hd₂_val⟩ :=
        exists_coeff_avoiding_two_roots h0 hm (f n) (f (n + m))
      let a : ℤ →₀ ℂ := Finsupp.single 0 c + Finsupp.single n 1
      let b₁ : ℤ →₀ ℂ := Finsupp.single 0 1
      let b₂ : ℤ →₀ ℂ := Finsupp.single m 1
      let O : ℤ → ℂ := fun k => if k = 0 then 1 else 0
      have hd₁ : clusterDen f a b₁ ≠ 0 := by
        dsimp [a, b₁]
        rw [clusterDen_two_point f c n 0, add_zero]
        exact hd₁_val
      have hd₂ : clusterDen f a b₂ ≠ 0 := by
        dsimp [a, b₂]
        rw [clusterDen_two_point f c n m]
        exact hd₂_val
      have heq := hf a b₁ b₂ O hd₁ hd₂
      dsimp [a, b₁, b₂, O] at heq
      rw [clusterNum_two_point_delta0 f c hn 0, clusterDen_two_point f c n 0,
          clusterNum_two_point_delta0 f c hn m, clusterDen_two_point f c n m,
          add_zero] at heq
      rw [div_eq_div_iff hd₁_val hd₂_val] at heq
      have hmul : c * (f 0 * f (n + m) - f n * f m) = 0 := by
        linear_combination heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc)

/-- Normalizing a nonzero cancellable weight by `f 0` produces a
`SectorMultiplicative` weight in the sense of `T001-36`. -/
theorem div_map_zero_multiplicative {f : ℤ → ℂ} (hf : FiniteClusterCancellable f)
    (h0 : f 0 ≠ 0) : SectorMultiplicative (fun k => f k / f 0) := by
  intro n m
  have h := map_zero_mul_add hf n m
  field_simp [h0]
  linear_combination h

/-! ### 3. Complete classifications (both directions) -/

/-- **Main classification (`FiniteClusterCancellable` in both directions).**
`f : ℤ → ℂ` is compatible with finite cluster cancellation iff `f = 0` or
`f k = c₀ * r ^ k` for some nonzero `c₀, r : ℂ`. -/
theorem finiteClusterCancellable_iff (f : ℤ → ℂ) :
    FiniteClusterCancellable f ↔
      f = 0 ∨ ∃ c₀ r : ℂ, c₀ ≠ 0 ∧ r ≠ 0 ∧ ∀ k : ℤ, f k = c₀ * r ^ k := by
  constructor
  · intro hf
    by_cases h0 : f 0 = 0
    · left
      funext k
      by_contra hk
      exact ne_zero_of_ne_zero hf hk 0 h0
    · right
      have hmult := div_map_zero_multiplicative hf h0
      have hdiv0 : (fun k => f k / f 0) 0 = 1 := div_self h0
      obtain ⟨hr, hpow⟩ := hmult.eq_zpow_of_map_zero hdiv0
      refine ⟨f 0, f 1 / f 0, h0, hr, fun k => ?_⟩
      have hk := hpow k
      rw [← hk, mul_div_cancel₀ _ h0]
  · rintro (rfl | ⟨c₀, r, _, hr, hform⟩)
    · exact zero_cancellable
    · have heq : f = fun k : ℤ => c₀ * r ^ k := funext hform
      rw [heq]
      exact cancellable_of_scaled_zpow c₀ hr

/-- **Complex-angle classification:** `FiniteClusterCancellable f` holds iff
`f = 0` or `f k = c₀ * exp (I * k * θ)` for some `c₀ ≠ 0` and complex `θ`. -/
theorem finiteClusterCancellable_iff_exists_complex_angle (f : ℤ → ℂ) :
    FiniteClusterCancellable f ↔
      f = 0 ∨ ∃ c₀ θ : ℂ, c₀ ≠ 0 ∧ ∀ k : ℤ, f k = c₀ * Complex.exp (Complex.I * k * θ) := by
  rw [finiteClusterCancellable_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨c₀, r, hc₀, hr, hform⟩
    refine ⟨c₀, -Complex.I * Complex.log r, hc₀, fun k => ?_⟩
    rw [hform k, exp_I_int_mul]
    congr 2
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hr]
  · rintro ⟨c₀, θ, hc₀, hform⟩
    refine ⟨c₀, Complex.exp (Complex.I * θ), hc₀, Complex.exp_ne_zero _, fun k => ?_⟩
    rw [hform k, exp_I_int_mul]

/-- Requiring `f 0 ≠ 0` excludes only the vacuous zero family, leaving the
nonzero scale `c₀ = f 0` free. -/
theorem finiteClusterCancellable_and_map_zero_ne_zero_iff (f : ℤ → ℂ) :
    (FiniteClusterCancellable f ∧ f 0 ≠ 0) ↔
      ∃ c₀ r : ℂ, c₀ ≠ 0 ∧ r ≠ 0 ∧ ∀ k : ℤ, f k = c₀ * r ^ k := by
  constructor
  · rintro ⟨hf, h0⟩
    rcases (finiteClusterCancellable_iff f).mp hf with rfl | h
    · exact absurd rfl h0
    · exact h
  · rintro ⟨c₀, r, hc₀, hr, hform⟩
    refine ⟨(finiteClusterCancellable_iff f).mpr (Or.inr ⟨c₀, r, hc₀, hr, hform⟩), ?_⟩
    rw [hform 0, zpow_zero, mul_one]
    exact hc₀

/-- **Normalization at zero (`f 0 = 1`) bridges to `T001-36`.**
`FiniteClusterCancellable f ∧ f 0 = 1` is equivalent to nonzero
`SectorMultiplicative f`. -/
theorem finiteClusterCancellable_and_map_zero_eq_one_iff_multiplicative (f : ℤ → ℂ) :
    (FiniteClusterCancellable f ∧ f 0 = 1) ↔ (SectorMultiplicative f ∧ f ≠ 0) := by
  constructor
  · rintro ⟨hf, h0⟩
    refine ⟨fun n m => ?_, fun hz => by rw [hz, Pi.zero_apply] at h0; exact zero_ne_one h0⟩
    have h := map_zero_mul_add hf n m
    rw [h0, one_mul] at h
    exact h
  · rintro ⟨hmult, hne⟩
    have h0 : f 0 = 1 := hmult.map_zero_eq_one_of_ne_zero hne
    obtain ⟨hr, hpow⟩ := hmult.eq_zpow_of_map_zero h0
    refine ⟨(finiteClusterCancellable_iff f).mpr (Or.inr ⟨1, f 1, one_ne_zero, hr, ?_⟩), h0⟩
    intro k
    rw [one_mul, hpow k]

/-! ### 4. Real phase via `T001-36` (`ASSUMP-05` and normalization at zero) -/

/-- Unit modulus everywhere together with `FiniteClusterCancellable` leaves an
unfixed unit-modulus global phase `c₀ = f 0`. -/
theorem finiteClusterCancellable_unit_iff_exists_real_phase_with_offset (f : ℤ → ℂ) :
    (FiniteClusterCancellable f ∧ ∀ k : ℤ, ‖f k‖ = 1) ↔
      ∃ c₀ : ℂ, ‖c₀‖ = 1 ∧ ∃ θ : ℝ, ∀ k : ℤ, f k = c₀ * Complex.exp (Complex.I * k * θ) := by
  constructor
  · rintro ⟨hf, hunit⟩
    have h0 : f 0 ≠ 0 := by
      intro hz
      have := hunit 0
      rw [hz, norm_zero] at this
      exact zero_ne_one this
    have hmult : SectorMultiplicative (fun k => f k / f 0) :=
      div_map_zero_multiplicative hf h0
    have hdiv_unit : ∀ k : ℤ, ‖f k / f 0‖ = 1 := by
      intro k
      rw [norm_div, hunit k, hunit 0, div_one]
    obtain ⟨θ, hθ⟩ := (multiplicative_unit_iff_exists_real_angle _).mp ⟨hmult, hdiv_unit⟩
    refine ⟨f 0, hunit 0, θ, fun k => ?_⟩
    have hk := hθ k
    rw [← hk, mul_div_cancel₀ _ h0]
  · rintro ⟨c₀, hc₀_norm, θ, hform⟩
    have hc₀ : c₀ ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hc₀_norm
      exact zero_ne_one hc₀_norm
    refine ⟨(finiteClusterCancellable_iff_exists_complex_angle f).mpr
      (Or.inr ⟨c₀, (θ : ℂ), hc₀, hform⟩), fun k => ?_⟩
    rw [hform k, norm_mul, hc₀_norm, one_mul]
    exact (complex_angle_unit_iff (θ : ℂ)).mpr (Complex.ofReal_im θ) k

/-- **Real phase (`Ai:2024cnp#EQ-10` with `#ASSUMP-05` and `f 0 = 1`).**
Finite cluster cancellation, normalization `f 0 = 1`, and unit modulus hold
iff `f k = exp (i k θ)` for some real `θ`. -/
theorem finiteClusterCancellable_normalized_unit_iff_exists_real_angle (f : ℤ → ℂ) :
    (FiniteClusterCancellable f ∧ f 0 = 1 ∧ ∀ k : ℤ, ‖f k‖ = 1) ↔
      ∃ θ : ℝ, ∀ k : ℤ, f k = Complex.exp (Complex.I * k * θ) := by
  constructor
  · rintro ⟨hf, h0, hunit⟩
    have hmult : SectorMultiplicative f :=
      ((finiteClusterCancellable_and_map_zero_eq_one_iff_multiplicative f).mp ⟨hf, h0⟩).1
    exact (multiplicative_unit_iff_exists_real_angle f).mp ⟨hmult, hunit⟩
  · rintro ⟨θ, hθ⟩
    obtain ⟨hmult, hunit⟩ := (multiplicative_unit_iff_exists_real_angle f).mpr ⟨θ, hθ⟩
    have hne : f ≠ 0 := by
      intro hz
      have := hunit 0
      rw [hz, Pi.zero_apply, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨hf, h0⟩ :=
      (finiteClusterCancellable_and_map_zero_eq_one_iff_multiplicative f).mpr ⟨hmult, hne⟩
    exact ⟨hf, h0, hunit⟩

/-- Single-point unit modulus suffices once `f 0 = 1` (via `T001-36`). -/
theorem exists_real_angle_of_cancellable_normalized_norm_one {f : ℤ → ℂ}
    (hf : FiniteClusterCancellable f) (h0 : f 0 = 1)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (hn : ‖f k₀‖ = 1) :
    ∃ θ : ℝ, ∀ k : ℤ, f k = Complex.exp (Complex.I * k * θ) := by
  have hmult : SectorMultiplicative f :=
    ((finiteClusterCancellable_and_map_zero_eq_one_iff_multiplicative f).mp ⟨hf, h0⟩).1
  exact exists_real_angle_of_norm_one hmult hk₀ hn

/-- Equivalently, boundedness on `ℤ` replaces unit modulus once `f 0 = 1`
(via `T001-36`). -/
theorem finiteClusterCancellable_normalized_bounded_iff_exists_real_angle (f : ℤ → ℂ) :
    (FiniteClusterCancellable f ∧ f 0 = 1 ∧ ∃ B : ℝ, ∀ k : ℤ, ‖f k‖ ≤ B) ↔
      ∃ θ : ℝ, ∀ k : ℤ, f k = Complex.exp (Complex.I * k * θ) := by
  constructor
  · rintro ⟨hf, h0, hbdd⟩
    obtain ⟨hmult, hne⟩ :=
      (finiteClusterCancellable_and_map_zero_eq_one_iff_multiplicative f).mp ⟨hf, h0⟩
    have hunit : ∀ k : ℤ, ‖f k‖ = 1 := (hmult.norm_eq_one_iff_bounded hne).mpr hbdd
    exact (multiplicative_unit_iff_exists_real_angle f).mp ⟨hmult, hunit⟩
  · rintro ⟨θ, hθ⟩
    obtain ⟨hf, h0, hunit⟩ :=
      (finiteClusterCancellable_normalized_unit_iff_exists_real_angle f).mpr ⟨θ, hθ⟩
    exact ⟨hf, h0, ⟨1, fun k => (hunit k).le⟩⟩

/-! ### 5. Separating witnesses and non-examples -/

/-- The constant weight `f k = 2` is cancellable and nonzero, but not
`SectorMultiplicative`: normalization `f 0 = 1` is necessary to recover
multiplicativity from finite cluster cancellation. -/
theorem const_two_cancellable_not_multiplicative :
    FiniteClusterCancellable (fun _ : ℤ => (2 : ℂ)) ∧
      (fun _ : ℤ => (2 : ℂ)) ≠ 0 ∧
      ¬ SectorMultiplicative (fun _ : ℤ => (2 : ℂ)) := by
  refine ⟨(finiteClusterCancellable_iff _).mpr
    (Or.inr ⟨2, 1, two_ne_zero, one_ne_zero, fun _ => by simp⟩), ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num at this
  · intro h
    have := h 0 0
    norm_num at this

/-- The constant weight `f k = -1` is cancellable and unit-modulus everywhere,
yet not `exp (i k θ)` for any real `θ`: unit modulus alone does not fix `f 0 = 1`. -/
theorem const_neg_one_cancellable_unit_not_exp :
    FiniteClusterCancellable (fun _ : ℤ => (-1 : ℂ)) ∧
      (∀ k : ℤ, ‖(fun _ : ℤ => (-1 : ℂ)) k‖ = 1) ∧
      ¬ ∃ θ : ℝ, ∀ k : ℤ, (-1 : ℂ) = Complex.exp (Complex.I * k * θ) := by
  refine ⟨(finiteClusterCancellable_iff _).mpr
    (Or.inr ⟨-1, 1, neg_ne_zero.mpr one_ne_zero, one_ne_zero, fun _ => by simp⟩),
    fun _ => by simp, ?_⟩
  rintro ⟨θ, hθ⟩
  have h0 := hθ 0
  simp at h0
  norm_num at h0

/-- Dropping unit modulus (`ASSUMP-05`): `k ↦ 2 ^ k` satisfies
`FiniteClusterCancellable` and `f 0 = 1`, yet is not `exp (i k θ)` for any
real `θ` (reusing `T001-36`). -/
theorem two_zpow_cancellable_normalized_not_real_phase :
    FiniteClusterCancellable (fun k : ℤ => (2 : ℂ) ^ k) ∧
      (2 : ℂ) ^ (0 : ℤ) = 1 ∧
      ¬ ∃ θ : ℝ, ∀ k : ℤ, (2 : ℂ) ^ k = Complex.exp (Complex.I * k * θ) := by
  refine ⟨(finiteClusterCancellable_iff _).mpr
    (Or.inr ⟨1, 2, one_ne_zero, two_ne_zero, fun _ => by simp⟩), by simp,
    two_zpow_not_real_phase.2.2⟩

/-- Point-supported weight `δ₀` fails `FiniteClusterCancellable`. -/
theorem single_point_not_cancellable :
    ¬ FiniteClusterCancellable (fun k : ℤ => if k = 0 then (1 : ℂ) else 0) := by
  intro hf
  have h0 : (if (0 : ℤ) = 0 then (1 : ℂ) else 0) ≠ 0 := by simp
  have h1 := ne_zero_of_ne_zero hf h0 1
  simp at h1

/-- Half-line weight `1_{k ≥ 0}` fails `FiniteClusterCancellable`. -/
theorem half_line_not_cancellable :
    ¬ FiniteClusterCancellable (fun k : ℤ => if 0 ≤ k then (1 : ℂ) else 0) := by
  intro hf
  have h0 : (if (0 : ℤ) ≤ 0 then (1 : ℂ) else 0) ≠ 0 := by simp
  have hm1 := ne_zero_of_ne_zero hf h0 (-1)
  simp at hm1

def t001_48_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-10"
  leanDecl :=
    "LeanHEP.Topics.StrongCP.ClusterCancellation.finiteClusterCancellable_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 613
    latexLabel := some "eq:ftheta"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-04", "Ai:2024cnp#ASSUMP-05"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

end LeanHEP.Topics.StrongCP.ClusterCancellation
