/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_63
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# T001-72: Joint `(N, β)` scaling and degenerate half-shift regimes for rotor susceptibilities

The signed records cite the discussion in `Ai:2024cnp` (`arXiv:2404.16026v2`),
`reply_to_recents.tex` lines 84–92. The local definition is on lines 85–87 (`#DEF-02`),
the global definition on lines 89–91 (`#DEF-03`) and the order-of-limits claim on line 92
(`#CLAIM-03`). This rotor analysis extends `T001-63` (`LocalGlobalLimits`) and `R001-63`
beyond iterated limits.

## Results

**Conventions.** `χ_loc` is the window integral on `[a, b]`, and `a ≤ 0 ≤ b` is a hypothesis of
every theorem below that concerns `χ_loc`. The theorems of items 2 and 3 also assume `m > 0`
(item 2's intermediate ray also `0 < lam`). Those of item 1 hold for every real `m`, and its
volume-first limits are taken at a fixed cutoff `N`. At `m = 0`, Lean assigns `c(0) = 0`
by total division. The full-sum identity alone does not assert summability.

1. **Degenerate endpoint-shift locus `s ∈ ℤ + 1/2` at half-integer twist `t ∈ ℤ + 1/2`**:
   - Reflection antisymmetry `weight a (p + 1/2) (r + 1/2) (-(k + 2p + 1)) = -weight a (p + 1/2) (r + 1/2) k`
     forces the full-sum denominator `moment 0 m β (p + 1/2) (r + 1/2) = 0` identically for all
     `m > 0, β > 0`, so `connected m β (p + 1/2) (r + 1/2) = 0` is purely a Mathlib `a / 0 = 0`
     totalization artifact (`moment_zero_halfShift_eq_zero`).
   - On the reflection-invariant finite window `Icc (-N - 2p - 1) N`, the zeroth cutoff moment vanishes
     identically (`shiftedWindow_cutoff_zero`).
   - By contrast, on the standard symmetric window `sectorWindow N = [-N, N]` at `s = 1/2`, all
     terms in `[-N, N - 1]` cancel in pairs leaving the single nonzero boundary term
     `(-1)^N * exp(-(2π²m/β)(N + 1/2)²)` (`symmetricWindow_halfShift_eq`), so the denominator is
     strictly nonzero for all `N, β` and the volume-first limits `χ_glob → 0`, `χ_loc → c(m)` are
     genuine finite limits (`symmetricWindow_halfShift_volumeFirst`).
2. **Joint scaling `N(β) / √β → lam ∈ [0, ∞]` at integer twist `t = 0, s = 0`**:
   - **Slow regime (`lam = 0`)**: `χ_glob → 0` and `χ_loc → c(m)` (`joint_slow_integer_twist`).
   - **Intermediate ray (`0 < lam < ∞`)**: By Lipschitz Riemann-sum convergence,
     `χ_glob → truncSusc m lam = (∫_{-lam}^lam u² e^{-2π²mu²} du) / (∫_{-lam}^lam e^{-2π²mu²} du)`,
     which lies strictly between the volume-first limit `0` and the cutoff-first limit `c(m)`
     (`truncSusc_bounds`), while `χ_loc → c(m)` (`joint_intermediate_integer_twist`).
   - **Fast regime (`lam = ∞`)**: Gaussian tail decay recovers the cutoff-first limit
     `χ_glob → c(m)` and `χ_loc → c(m)` (`joint_fast_integer_twist`).
3. **Arithmetic-class contrast for non-integer twists**:
   - **Half-integer twist (`t = 1/2, s = 0`)** with `m > 0`, `a ≤ 0 ≤ b` and
     `(N(β)³ + 1) / β → 0`: the cutoff moment `M₀^N(β)` is eventually nonzero, `χ_glob → 0`,
     and `χ_loc → c(m)` (`joint_slow_half_integer`). The slow condition `N(β) / √β → 0` of the
     integer case (`joint_slow_integer_twist`) does not imply this hypothesis: along `N = n²`,
     `β = n⁶` one has `N / √β → 0` but `(N³ + 1) / β → 1` (`R001-72`'s `slow_but_not_subcubic`).
   - **Odd-denominator rational (`t = 1/3, s = 0`)**, `m > 0`, `a ≤ 0 ≤ b`, `a ≠ b`, two constant
     cutoffs only (`joint_odd_root_slow_contrast`): the cancelling cutoff `N = 1` (which satisfies
     `N / √β → 0`) gives `‖χ_glob‖ → ∞` and
     `χ_loc → c(m) + (b - a) * zeroCoefficient m 0 (1/3) ≠ c(m)`, whereas the regular cutoff
     `N = 0` gives `χ_glob → 0` and `χ_loc → c(m)`. Other cutoff sequences, such as
     unbounded multiples of three, are not covered by this theorem.

**Scope.** These results concern the 1D quantum-rotor topological-charge model of `T001-16`/`T001-57`/`T001-63`.
Four-dimensional Yang–Mills correlators and renormalization remain separate.

- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: medium`
- Scope corrections for `R001-72` (`F001-72`) signed by `@arossia94` |
  `model: claude-opus-5-5` | `effort: high`
-/

namespace LeanHEP.Topics.StrongCP.RotorJointScaling

open Filter Topology Set
open LeanHEP LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.LocalGlobal
open LeanHEP.Topics.StrongCP.LocalGlobalLimits

noncomputable section

/-! ## Part 1: Degenerate half-shift / half-integer locus (`s ∈ ℤ + 1/2`, `t ∈ ℤ + 1/2`) -/

/-- At `s = p + 1/2` and `t = r + 1/2`, the rotor weight is antisymmetric under the involution
`k ↦ -(k + 2p + 1)`. -/
lemma weight_halfShift_antisym (a : ℝ) (p r k : ℤ) :
    weight a ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) (-(k + 2 * p + 1)) =
      -weight a ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) k := by
  unfold weight
  have hsq : ((-(k + 2 * p + 1) : ℤ) + ((p : ℝ) + 1 / 2 : ℝ) : ℂ) ^ 2 =
      ((k : ℂ) + ((p : ℝ) + 1 / 2 : ℝ)) ^ 2 := by
    push_cast
    ring
  have hphase : Complex.exp (2 * ↑Real.pi * Complex.I * ↑((r : ℝ) + 1 / 2) * (-(k + 2 * p + 1) : ℤ)) =
      -Complex.exp (2 * ↑Real.pi * Complex.I * ↑((r : ℝ) + 1 / 2) * (k : ℤ)) := by
    have h1 : ∀ n : ℤ, Complex.exp (2 * ↑Real.pi * Complex.I * ↑((r : ℝ) + 1 / 2) * (n : ℂ)) =
        (-1 : ℂ) ^ n := by
      intro n
      have harg : 2 * ↑Real.pi * Complex.I * ↑((r : ℝ) + 1 / 2) * (n : ℂ) =
          ((r * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (n : ℂ) * (Real.pi * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
        Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    rw [h1 (-(k + 2 * p + 1)), h1 k]
    have h2 : (-1 : ℂ) ^ (-(k + 2 * p + 1)) = (-1 : ℂ) ^ (-(k + 2 * p)) * (-1 : ℂ) ^ (-1 : ℤ) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      congr 1; ring
    rw [h2, zpow_neg_one, inv_neg, inv_one, mul_neg_one]
    have heven : (-1 : ℂ) ^ (-(k + 2 * p)) = (-1 : ℂ) ^ k := by
      have hsub : -(k + 2 * p) = k + 2 * (-k - p) := by ring
      rw [hsub, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
      norm_num
    rw [heven]
  rw [Complex.exp_add, Complex.exp_add, hsq, hphase]
  ring

/-- **Exact full-sum denominator zero:** For all `m > 0, β > 0` and all `p, r : ℤ`, the full
partition sum `moment 0 m β (p + 1/2) (r + 1/2)` vanishes identically, so
`connected m β (p + 1/2) (r + 1/2) = 0` purely by Mathlib's `a / 0 = 0` totalization. -/
theorem moment_zero_halfShift_eq_zero (m β : ℝ) (p r : ℤ) :
    moment 0 m β ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) = 0 ∧
    connected m β ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) = 0 := by
  have hm0 : moment 0 m β ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) = 0 := by
    unfold moment
    let e : ℤ ≃ ℤ := {
      toFun := fun k => -(k + 2 * p + 1)
      invFun := fun k => -(k + 2 * p + 1)
      left_inv := fun k => by ring
      right_inv := fun k => by ring
    }
    let f : ℤ → ℂ := fun k => (k : ℂ) ^ 0 * weight (2 * Real.pi * m / β) ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) k
    have h1 : (∑' k : ℤ, f (e k)) = ∑' k : ℤ, f k := e.tsum_eq f
    have h2 : (∑' k : ℤ, f (e k)) = -(∑' k : ℤ, f k) := by
      rw [← tsum_neg]
      refine tsum_congr fun k => ?_
      simp only [f, pow_zero, one_mul, e, Equiv.coe_fn_mk]
      exact weight_halfShift_antisym _ p r k
    have h3 : (2 : ℂ) * (∑' k : ℤ, f k) = 0 := by linear_combination h1.symm.trans h2
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  exact ⟨hm0, by rw [connected, hm0]; simp⟩

/-- At `s = p + 1/2` and `t = r + 1/2` for integers `p, r`, the zeroth cutoff moment
vanishes on the reflection-invariant window `Icc (-N - 2p - 1) N` for all `N, m, β`. -/
theorem shiftedWindow_cutoff_zero (N : ℕ) (m β : ℝ) (p r : ℤ) :
    cutoffMoment (Finset.Icc (-(N : ℤ) - 2 * p - 1) (N : ℤ)) 0
      (2 * Real.pi * m / β) ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) = 0 := by
  unfold cutoffMoment
  have heq : (∑ k ∈ Finset.Icc (-(N : ℤ) - 2 * p - 1) (N : ℤ),
      (k : ℂ) ^ 0 * weight (2 * Real.pi * m / β) ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) k) =
      -(∑ k ∈ Finset.Icc (-(N : ℤ) - 2 * p - 1) (N : ℤ),
      (k : ℂ) ^ 0 * weight (2 * Real.pi * m / β) ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => -(k + 2 * p + 1)) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a _ b _ h; omega
    · intro b hb
      refine ⟨-(b + 2 * p + 1), ?_, by ring⟩
      simp only [Finset.mem_Icc] at hb ⊢
      omega
    · intro k _
      simp only [pow_zero, one_mul]
      rw [weight_halfShift_antisym]
      ring
  have h2 : (2 : ℂ) * (∑ k ∈ Finset.Icc (-(N : ℤ) - 2 * p - 1) (N : ℤ),
      (k : ℂ) ^ 0 * weight (2 * Real.pi * m / β) ((p : ℝ) + 1 / 2) ((r : ℝ) + 1 / 2) k) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Symmetric-window non-vanishing at `s = 1/2`, `t = r + 1/2`:**
On `sectorWindow N = [-N, N]`, all terms in `[-N, N - 1]` cancel in pairs under `k ↦ -k - 1`,
leaving the single strictly nonzero boundary term `weight a (1/2) (r + 1/2) N`. -/
theorem symmetricWindow_halfShift_eq (N : ℕ) (a : ℝ) (r : ℤ) :
    cutoffMoment (sectorWindow N) 0 a (1 / 2) ((r : ℝ) + 1 / 2) =
      weight a (1 / 2) ((r : ℝ) + 1 / 2) (N : ℤ) ∧
    cutoffMoment (sectorWindow N) 0 a (1 / 2) ((r : ℝ) + 1 / 2) ≠ 0 := by
  have hval : cutoffMoment (sectorWindow N) 0 a (1 / 2) ((r : ℝ) + 1 / 2) =
      weight a (1 / 2) ((r : ℝ) + 1 / 2) (N : ℤ) := by
    unfold cutoffMoment sectorWindow
    have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert (N : ℤ) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : (N : ℤ) ∉ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem]
    have hpair : ∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1),
        (k : ℂ) ^ 0 * weight a (1 / 2) ((r : ℝ) + 1 / 2) k = 0 := by
      have heq : (∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1),
          (k : ℂ) ^ 0 * weight a (1 / 2) ((r : ℝ) + 1 / 2) k) =
          -(∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1),
          (k : ℂ) ^ 0 * weight a (1 / 2) ((r : ℝ) + 1 / 2) k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun k _ => -(k + 1)) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a _ b _ h; omega
        · intro b hb; refine ⟨-(b + 1), ?_, by ring⟩; simp only [Finset.mem_Icc] at hb ⊢; omega
        · intro k _
          simp only [pow_zero, one_mul]
          have h0 := weight_halfShift_antisym a 0 r k
          simp only [Int.cast_zero, zero_add, mul_zero, add_zero] at h0
          rw [h0]
          ring
      have h2 : (2 : ℂ) * (∑ k ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1),
          (k : ℂ) ^ 0 * weight a (1 / 2) ((r : ℝ) + 1 / 2) k) = 0 := by linear_combination heq
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hpair, add_zero, pow_zero, one_mul]
  refine ⟨hval, ?_⟩
  rw [hval]
  unfold weight
  exact Complex.exp_ne_zero _

/-- Fix `N`, real `m`, integer `r` and `a ≤ 0 ≤ b`. At `s = 1/2, t = r + 1/2` the symmetric
window has nonzero denominator, and as `β → +∞` we get `χ_glob → 0` and `χ_loc → c(m)`. -/
theorem symmetricWindow_halfShift_volumeFirst (N : ℕ) (m : ℝ) (r : ℤ)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m (1 / 2) ((r : ℝ) + 1 / 2) β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow N) m (1 / 2) ((r : ℝ) + 1 / 2) β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have hK : cutoffMoment (sectorWindow N) 0 0 (1 / 2) ((r : ℝ) + 1 / 2) ≠ 0 :=
    (symmetricWindow_halfShift_eq N 0 r).2
  have hv := cutoffVar_tendsto_zero (sectorWindow N) m (1 / 2) ((r : ℝ) + 1 / 2) hK
  exact ⟨globalSusc_tendsto _ hv, localWindow_tendsto _ (scaled_tendsto_zero hv) ha hb⟩

/-! ## Part 2: Joint scaling `N(β) / √β → lam ∈ [0, ∞]` at integer twist (`t = 0, s = 0`) -/

/-- Real Gaussian weight at integer twist `t = 0, s = 0`: `exp (-2π²m k² / β)`. -/
def gaussW (m β : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-(2 * Real.pi ^ 2 * m / β) * (k : ℝ) ^ 2)

lemma weight_zero_eq_gaussW (m β : ℝ) (k : ℤ) :
    weight (2 * Real.pi * m / β) 0 0 k = (gaussW m β k : ℂ) := by
  unfold weight gaussW
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma cutoffMoment_zero_odd_eq_zero (N : ℕ) (m β : ℝ) :
    cutoffMoment (sectorWindow N) 1 (2 * Real.pi * m / β) 0 0 = 0 := by
  unfold cutoffMoment
  have heq : (∑ k ∈ sectorWindow N, (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 0 k) =
      -(∑ k ∈ sectorWindow N, (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 0 k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [sectorWindow, Finset.mem_Icc] at hk ⊢; omega
    · intro a _ b _ h; omega
    · intro b hb; refine ⟨-b, ?_, neg_neg b⟩; simp only [sectorWindow, Finset.mem_Icc] at hb ⊢; omega
    · intro k _
      rw [weight_zero_eq_gaussW, weight_zero_eq_gaussW]
      simp only [gaussW, pow_one, Int.cast_neg, neg_sq]
      ring
  have h2 : (2 : ℂ) * (∑ k ∈ sectorWindow N, (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 0 k) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

lemma gaussW_sum_pos (N : ℕ) (m β : ℝ) :
    0 < ∑ k ∈ sectorWindow N, gaussW m β k := by
  have h0 : (0 : ℤ) ∈ sectorWindow N := by simp [sectorWindow]
  have hle : gaussW m β 0 ≤ ∑ k ∈ sectorWindow N, gaussW m β k :=
    Finset.single_le_sum (fun k _ => (Real.exp_pos _).le) h0
  have hpos : 0 < gaussW m β 0 := Real.exp_pos _
  linarith

lemma cutoffVar_zero_eq (N : ℕ) (m β : ℝ) :
    cutoffVar (sectorWindow N) m 0 0 β =
      (((∑ k ∈ sectorWindow N, (k : ℝ) ^ 2 * gaussW m β k) /
        (β * ∑ k ∈ sectorWindow N, gaussW m β k) : ℝ) : ℂ) := by
  unfold cutoffVar normVar
  rw [cutoffMoment_zero_odd_eq_zero, zero_div, zero_pow two_ne_zero, sub_zero]
  have hm0 : cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) 0 0 =
      ((∑ k ∈ sectorWindow N, gaussW m β k : ℝ) : ℂ) := by
    unfold cutoffMoment
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_zero, one_mul, weight_zero_eq_gaussW]
  have hm2 : cutoffMoment (sectorWindow N) 2 (2 * Real.pi * m / β) 0 0 =
      ((∑ k ∈ sectorWindow N, (k : ℝ) ^ 2 * gaussW m β k : ℝ) : ℂ) := by
    unfold cutoffMoment
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [weight_zero_eq_gaussW]
    push_cast
    rfl
  rw [hm0, hm2, Complex.ofReal_div, Complex.ofReal_mul, div_div, mul_comm (β : ℂ)]

/-- **Slow joint scaling (`N(β) / √β → 0`) at integer twist `t = 0, s = 0`:**
For `m > 0` and `a ≤ 0 ≤ b`, the denominator is nonzero for every real `β`, and as
`β → +∞` we have `χ_glob → 0` and `χ_loc → c(m)`. -/
theorem joint_slow_integer_twist {m : ℝ} (_hm : 0 < m) (N : ℝ → ℕ)
    (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ β : ℝ, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 0 ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 0 β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 0 β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have hden : ∀ β : ℝ, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 0 ≠ 0 := by
    intro β
    have hm0 : cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 0 =
        ((∑ k ∈ sectorWindow (N β), gaussW m β k : ℝ) : ℂ) := by
      unfold cutoffMoment
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_zero, one_mul, weight_zero_eq_gaussW]
    rw [hm0]
    exact Complex.ofReal_ne_zero.mpr (gaussW_sum_pos (N β) m β).ne'
  have hreal : Tendsto (fun β => (∑ k ∈ sectorWindow (N β), (k : ℝ) ^ 2 * gaussW m β k) /
      (β * ∑ k ∈ sectorWindow (N β), gaussW m β k)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun β => ((N β : ℝ) / Real.sqrt β) ^ 2) atTop (𝓝 0) := by
      simpa using hN.pow 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hpos := gaussW_sum_pos (N β) m β
      exact div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        (mul_nonneg hβ.le hpos.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hpos := gaussW_sum_pos (N β) m β
      have hnum : ∑ k ∈ sectorWindow (N β), (k : ℝ) ^ 2 * gaussW m β k ≤
          (N β : ℝ) ^ 2 * ∑ k ∈ sectorWindow (N β), gaussW m β k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [sectorWindow, Finset.mem_Icc] at hk
        have hksq : (k : ℝ) ^ 2 ≤ (N β : ℝ) ^ 2 := by
          have habs : |(k : ℝ)| ≤ (N β : ℝ) := by
            rw [abs_le]
            exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
          nlinarith [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
        exact mul_le_mul_of_nonneg_right hksq (Real.exp_pos _).le
      rw [div_pow, Real.sq_sqrt hβ.le, div_le_div_iff₀ (mul_pos hβ hpos) hβ]
      nlinarith
  have hv : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 0 β) atTop (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
    simpa [Function.comp_def, cutoffVar_zero_eq] using hc
  exact ⟨hden, globalSusc_tendsto _ hv, localWindow_tendsto _ (scaled_tendsto_zero hv) ha hb⟩

/-- Truncated Gaussian susceptibility `∫_{-lam}^lam u² e^{-2π²mu²} du / ∫_{-lam}^lam e^{-2π²mu²} du`
for the intermediate ray `N(β) / √β → lam ∈ (0, ∞)` with `m > 0` and `s = t = 0`. -/
def truncSusc (m lam : ℝ) : ℝ :=
  (∫ u in (-lam)..lam, u ^ 2 * Real.exp (-(2 * Real.pi ^ 2 * m) * u ^ 2)) /
    (∫ u in (-lam)..lam, Real.exp (-(2 * Real.pi ^ 2 * m) * u ^ 2))

/-- For `m > 0` and `lam > 0`, the intermediate-ray limit `truncSusc m lam` lies strictly
between zero and `rotorContactSusceptibility m`. -/
theorem truncSusc_bounds {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    0 < truncSusc m lam ∧ truncSusc m lam < rotorContactSusceptibility m := by
  set α := 2 * Real.pi ^ 2 * m
  have hα : 0 < α := by positivity
  have hden_pos : 0 < ∫ u in (-lam)..lam, Real.exp (-α * u ^ 2) := by
    have hcont : Continuous (fun u : ℝ => Real.exp (-α * u ^ 2)) := by fun_prop
    exact intervalIntegral.integral_pos (by linarith) hcont.continuousOn
      (fun u _ => (Real.exp_pos _).le) ⟨0, ⟨by linarith, by linarith⟩, Real.exp_pos _⟩
  have hnum_pos : 0 < ∫ u in (-lam)..lam, u ^ 2 * Real.exp (-α * u ^ 2) := by
    have hcont : Continuous (fun u : ℝ => u ^ 2 * Real.exp (-α * u ^ 2)) := by fun_prop
    exact intervalIntegral.integral_pos (by linarith) hcont.continuousOn
      (fun u _ => mul_nonneg (sq_nonneg u) (Real.exp_pos _).le)
      ⟨lam / 2, ⟨by linarith, by linarith⟩, mul_pos (by positivity) (Real.exp_pos _)⟩
  have hibp : ∫ u in (-lam)..lam, (1 - 2 * α * u ^ 2) * Real.exp (-α * u ^ 2) =
      2 * lam * Real.exp (-α * lam ^ 2) := by
    have hd (u : ℝ) : HasDerivAt (fun s => s * Real.exp (-α * s ^ 2))
        ((1 - 2 * α * u ^ 2) * Real.exp (-α * u ^ 2)) u := by
      have h1 : HasDerivAt (fun s : ℝ => -α * s ^ 2) (-2 * α * u) u :=
        ((hasDerivAt_pow 2 u).const_mul (-α)).congr_deriv (by ring)
      have h2 := (hasDerivAt_id u).mul h1.exp
      exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by
        simp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [neg_sq]
    ring
  have hlin : (∫ u in (-lam)..lam, Real.exp (-α * u ^ 2)) -
      2 * α * (∫ u in (-lam)..lam, u ^ 2 * Real.exp (-α * u ^ 2)) =
      2 * lam * Real.exp (-α * lam ^ 2) := by
    have i1 : IntervalIntegrable (fun u : ℝ => Real.exp (-α * u ^ 2)) MeasureTheory.volume (-lam) lam :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun u : ℝ => u ^ 2 * Real.exp (-α * u ^ 2)) MeasureTheory.volume (-lam) lam :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 (i2.const_mul _)]
    rw [← hibp]
    refine intervalIntegral.integral_congr fun u _ => by ring
  constructor
  · exact div_pos hnum_pos hden_pos
  · unfold truncSusc rotorContactSusceptibility
    rw [div_lt_div_iff₀ hden_pos (by positivity : 0 < 4 * Real.pi ^ 2 * m)]
    have h2α : 4 * Real.pi ^ 2 * m = 2 * α := by ring
    rw [h2α, one_mul]
    have hpos_rhs : 0 < 2 * lam * Real.exp (-α * lam ^ 2) := mul_pos (by positivity) (Real.exp_pos _)
    linarith

/-- For a `C¹` function on ℝ and `N(β) / √β → lam > 0`, the left Riemann sum with
mesh `1 / √β` and indices `0 ≤ k < N(β)` tends to the integral over `[0, lam]`. -/
lemma riemann_sum_sqrt_tendsto {f f' : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    {N : ℝ → ℕ} (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam)) :
    Tendsto (fun β => (Real.sqrt β)⁻¹ * ∑ k ∈ Finset.range (N β), f ((k : ℝ) / Real.sqrt β))
      atTop (𝓝 (∫ u in (0 : ℝ)..lam, f u)) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (lam + 1)) hf'.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  set L := max M 0
  have hLip : ∀ x ∈ Icc (0 : ℝ) (lam + 1), ∀ y ∈ Icc (0 : ℝ) (lam + 1),
      |f x - f y| ≤ L * |x - y| := by
    intro x hx y hy
    have hbound : ∀ z ∈ Icc (0 : ℝ) (lam + 1), ‖f' z‖ ≤ L := fun z hz =>
      (hM z hz).trans (le_max_left _ _)
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (s := Icc (0 : ℝ) (lam + 1)) (C := L)
      (fun z _ => (hf z).hasDerivWithinAt) hbound (convex_Icc _ _) hy hx
    simpa [Real.norm_eq_abs] using hmv
  have hint_lim : Tendsto (fun β => ∫ u in (0 : ℝ)..((N β : ℝ) / Real.sqrt β), f u)
      atTop (𝓝 (∫ u in (0 : ℝ)..lam, f u)) := by
    have hcont_int : Continuous (fun b : ℝ => ∫ u in (0 : ℝ)..b, f u) :=
      intervalIntegral.continuous_primitive (fun a b => hf_cont.intervalIntegrable a b) 0
    exact (hcont_int.tendsto lam).comp hN
  have herr : Tendsto (fun β =>
      (Real.sqrt β)⁻¹ * (∑ k ∈ Finset.range (N β), f ((k : ℝ) / Real.sqrt β)) -
        ∫ u in (0 : ℝ)..((N β : ℝ) / Real.sqrt β), f u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun β => ((N β : ℝ) / Real.sqrt β) * (L / Real.sqrt β)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun β : ℝ => L / Real.sqrt β) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul L
      simpa using hN.mul hinv
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hN.eventually (Ioo_mem_nhds (by linarith : (0 : ℝ) < lam) (by linarith : lam < lam + 1))]
      with β hβ hNβ
    have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hsplit : (∫ u in (0 : ℝ)..((N β : ℝ) / Real.sqrt β), f u) =
        ∑ k ∈ Finset.range (N β),
          ∫ u in ((k : ℝ) / Real.sqrt β)..(((k + 1 : ℕ) : ℝ) / Real.sqrt β), f u := by
      have haux : ∀ n : ℕ, (∫ u in (0 : ℝ)..((n : ℝ) / Real.sqrt β), f u) =
          ∑ k ∈ Finset.range n,
            ∫ u in ((k : ℝ) / Real.sqrt β)..(((k + 1 : ℕ) : ℝ) / Real.sqrt β), f u := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ← ih, intervalIntegral.integral_add_adjacent_intervals
            (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)]
      exact haux (N β)
    rw [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hstep : ∀ k ∈ Finset.range (N β),
        ‖(Real.sqrt β)⁻¹ * f ((k : ℝ) / Real.sqrt β) -
          ∫ u in ((k : ℝ) / Real.sqrt β)..(((k + 1 : ℕ) : ℝ) / Real.sqrt β), f u‖ ≤
          L / β := by
      intro k hk
      have hkn : k < N β := Finset.mem_range.mp hk
      have hle : (k : ℝ) / Real.sqrt β ≤ ((k + 1 : ℕ) : ℝ) / Real.sqrt β := by
        gcongr; omega
      have hlen : ((k + 1 : ℕ) : ℝ) / Real.sqrt β - (k : ℝ) / Real.sqrt β = (Real.sqrt β)⁻¹ := by
        push_cast; field_simp; ring
      have hconst : (Real.sqrt β)⁻¹ * f ((k : ℝ) / Real.sqrt β) =
          ∫ _ in ((k : ℝ) / Real.sqrt β)..(((k + 1 : ℕ) : ℝ) / Real.sqrt β),
            f ((k : ℝ) / Real.sqrt β) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hf_cont.intervalIntegrable _ _)]
      have hbound_int : ‖∫ u in ((k : ℝ) / Real.sqrt β)..(((k + 1 : ℕ) : ℝ) / Real.sqrt β),
          (f ((k : ℝ) / Real.sqrt β) - f u)‖ ≤
          (L * (Real.sqrt β)⁻¹) * |((k + 1 : ℕ) : ℝ) / Real.sqrt β - (k : ℝ) / Real.sqrt β| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
        rw [Set.uIoc_of_le hle] at hu
        have hu0 : 0 ≤ u := le_trans (by positivity) hu.1.le
        have hu1 : u ≤ lam + 1 := by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N β : ℝ) := by exact_mod_cast hkn
          have h1 : ((k + 1 : ℕ) : ℝ) / Real.sqrt β ≤ (N β : ℝ) / Real.sqrt β := by gcongr
          linarith [hu.2, hNβ.2]
        have hk0 : (k : ℝ) / Real.sqrt β ∈ Icc (0 : ℝ) (lam + 1) :=
          ⟨by positivity, le_trans hle (by
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N β : ℝ) := by exact_mod_cast hkn
            have h1 : ((k + 1 : ℕ) : ℝ) / Real.sqrt β ≤ (N β : ℝ) / Real.sqrt β := by gcongr
            linarith [hNβ.2])⟩
        rw [Real.norm_eq_abs]
        have hdiff : |(k : ℝ) / Real.sqrt β - u| ≤ (Real.sqrt β)⁻¹ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
          linarith [hu.2, hlen]
        calc |f ((k : ℝ) / Real.sqrt β) - f u| ≤ L * |(k : ℝ) / Real.sqrt β - u| :=
              hLip _ hk0 u ⟨hu0, hu1⟩
          _ ≤ L * (Real.sqrt β)⁻¹ := mul_le_mul_of_nonneg_left hdiff hM0
      calc ‖∫ u in ((k : ℝ) / Real.sqrt β)..(((k + 1 : ℕ) : ℝ) / Real.sqrt β),
              (f ((k : ℝ) / Real.sqrt β) - f u)‖
          ≤ (L * (Real.sqrt β)⁻¹) * |((k + 1 : ℕ) : ℝ) / Real.sqrt β - (k : ℝ) / Real.sqrt β| :=
            hbound_int
        _ = (L * (Real.sqrt β)⁻¹) * (Real.sqrt β)⁻¹ := by
            rw [hlen, abs_of_pos (inv_pos.mpr hsβ)]
        _ = L / β := by
            rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt hβ.le, div_eq_mul_inv]
    calc ‖∑ k ∈ Finset.range (N β), ((Real.sqrt β)⁻¹ * f ((k : ℝ) / Real.sqrt β) -
            ∫ u in ((k : ℝ) / Real.sqrt β)..(((k + 1 : ℕ) : ℝ) / Real.sqrt β), f u)‖
        ≤ ∑ k ∈ Finset.range (N β), ‖(Real.sqrt β)⁻¹ * f ((k : ℝ) / Real.sqrt β) -
            ∫ u in ((k : ℝ) / Real.sqrt β)..(((k + 1 : ℕ) : ℝ) / Real.sqrt β), f u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range (N β), (L / β) := Finset.sum_le_sum hstep
      _ = (N β : ℝ) * (L / β) := by simp
      _ = ((N β : ℝ) / Real.sqrt β) * (L / Real.sqrt β) := by
          rw [div_mul_div_comm, Real.mul_self_sqrt hβ.le]
          ring
  simpa using herr.add hint_lim

/-- **Intermediate ray (`N(β) / √β → lam ∈ (0, ∞)`) at integer twist `t = 0, s = 0`:**
For fixed `m > 0` and `a ≤ 0 ≤ b`, we have `χ_glob → truncSusc m lam ∈ (0, c(m))`
and `χ_loc → c(m)` as `β → +∞`. -/
theorem joint_intermediate_integer_twist {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) (N : ℝ → ℕ)
    (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 0 β) β) atTop (𝓝 (truncSusc m lam : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 0 β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  set α := 2 * Real.pi ^ 2 * m
  have hα : 0 < α := by positivity
  let f0 : ℝ → ℝ := fun u => Real.exp (-α * u ^ 2)
  let f2 : ℝ → ℝ := fun u => u ^ 2 * Real.exp (-α * u ^ 2)
  have hf0 : ∀ x, HasDerivAt f0 (-2 * α * x * Real.exp (-α * x ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun s : ℝ => -α * s ^ 2) (-2 * α * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (-α)).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)
  have hf2 : ∀ x, HasDerivAt f2 ((2 * x - 2 * α * x ^ 3) * Real.exp (-α * x ^ 2)) x := fun x => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact ((h1.mul (hf0 x)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
  have hr0 := riemann_sum_sqrt_tendsto hlam hf0 (by fun_prop) hN
  have hr2 := riemann_sum_sqrt_tendsto hlam hf2 (by fun_prop) hN
  have hsymm_sum : ∀ (g : ℝ → ℝ) (n : ℕ) (β : ℝ), (∀ u, g (-u) = g u) →
      (∑ k ∈ sectorWindow n, g ((k : ℝ) / Real.sqrt β)) =
        2 * (∑ k ∈ Finset.range n, g ((k : ℝ) / Real.sqrt β)) - g 0 +
          2 * g ((n : ℝ) / Real.sqrt β) := by
    intro g n β hg
    have hsplit : ∑ k ∈ sectorWindow n, g ((k : ℝ) / Real.sqrt β) =
        g 0 + ∑ k ∈ Finset.Icc 1 (n : ℤ), g ((k : ℝ) / Real.sqrt β) +
          ∑ k ∈ Finset.Icc (-(n : ℤ)) (-1), g ((k : ℝ) / Real.sqrt β) := by
      have h1 : sectorWindow n = insert (0 : ℤ) (Finset.Icc 1 (n : ℤ) ∪ Finset.Icc (-(n : ℤ)) (-1)) := by
        ext k; simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
      have h0not : (0 : ℤ) ∉ Finset.Icc 1 (n : ℤ) ∪ Finset.Icc (-(n : ℤ)) (-1) := by
        simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (n : ℤ)) (Finset.Icc (-(n : ℤ)) (-1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [h1, Finset.sum_insert h0not, Finset.sum_union hdisj]
      ring
    have hneg_eq : ∑ k ∈ Finset.Icc (-(n : ℤ)) (-1), g ((k : ℝ) / Real.sqrt β) =
        ∑ k ∈ Finset.Icc 1 (n : ℤ), g ((k : ℝ) / Real.sqrt β) := by
      refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; refine ⟨-b, ?_, neg_neg b⟩; simp only [Finset.mem_Icc] at hb ⊢; omega
      · intro k _
        rw [Int.cast_neg, neg_div, hg]
    have hpos_eq : ∑ k ∈ Finset.Icc 1 (n : ℤ), g ((k : ℝ) / Real.sqrt β) =
        (∑ k ∈ Finset.range n, g ((k : ℝ) / Real.sqrt β)) - g 0 + g ((n : ℝ) / Real.sqrt β) := by
      have hsucc : ∑ k ∈ Finset.range (n + 1), g ((k : ℝ) / Real.sqrt β) =
          g 0 + ∑ k ∈ Finset.Icc 1 (n : ℤ), g ((k : ℝ) / Real.sqrt β) := by
        rw [Finset.sum_range_succ', Nat.cast_zero, zero_div, add_comm]
        congr 1
        refine Finset.sum_bij (fun k _ => ((k + 1 : ℕ) : ℤ)) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro b hb
          simp only [Finset.mem_Icc] at hb
          exact ⟨(b - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; simp
      rw [Finset.sum_range_succ] at hsucc
      linarith
    rw [hsplit, hneg_eq, hpos_eq]
    ring
  have hsum0 : Tendsto (fun β => (Real.sqrt β)⁻¹ * ∑ k ∈ sectorWindow (N β), gaussW m β k)
      atTop (𝓝 (∫ u in (-lam)..lam, f0 u)) := by
    have hbd : Tendsto (fun β => (Real.sqrt β)⁻¹ * (2 * f0 ((N β : ℝ) / Real.sqrt β) - f0 0))
        atTop (𝓝 0) := by
      have hf0_lim : Tendsto (fun β => 2 * f0 ((N β : ℝ) / Real.sqrt β) - f0 0)
          atTop (𝓝 (2 * f0 lam - f0 0)) :=
        (((show Continuous f0 by fun_prop).tendsto lam).comp hN).const_mul 2 |>.sub_const (f0 0)
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).mul hf0_lim
    have htot := (hr0.const_mul 2).add hbd
    have hint0 : 2 * (∫ u in (0 : ℝ)..lam, f0 u) + 0 = ∫ u in (-lam)..lam, f0 u := by
      rw [add_zero]
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        ((show Continuous f0 by fun_prop).intervalIntegrable (-lam) 0 (μ := MeasureTheory.volume))
        ((show Continuous f0 by fun_prop).intervalIntegrable 0 lam (μ := MeasureTheory.volume))).symm
      have hneg : ∫ u in (-lam)..(0 : ℝ), f0 u = ∫ u in (0 : ℝ)..lam, f0 u := by
        have hc := intervalIntegral.integral_comp_neg f0 (a := (0 : ℝ)) (b := lam)
        simp only [neg_zero] at hc
        have hcongr : ∫ x in (0 : ℝ)..lam, f0 (-x) = ∫ x in (0 : ℝ)..lam, f0 x :=
          intervalIntegral.integral_congr fun x _ => by simp [f0]
        linarith
      linarith
    rw [hint0] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have heq : ∑ k ∈ sectorWindow (N β), gaussW m β k =
        ∑ k ∈ sectorWindow (N β), f0 ((k : ℝ) / Real.sqrt β) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [gaussW, f0, div_pow, Real.sq_sqrt hβ.le]
      congr 1; ring
    rw [heq, hsymm_sum f0 (N β) β (fun u => by simp [f0])]
    ring
  have hsum2 : Tendsto (fun β => (Real.sqrt β)⁻¹ *
      ∑ k ∈ sectorWindow (N β), ((k : ℝ) / Real.sqrt β) ^ 2 * gaussW m β k)
      atTop (𝓝 (∫ u in (-lam)..lam, f2 u)) := by
    have hbd : Tendsto (fun β => (Real.sqrt β)⁻¹ * (2 * f2 ((N β : ℝ) / Real.sqrt β) - f2 0))
        atTop (𝓝 0) := by
      have hf2_lim : Tendsto (fun β => 2 * f2 ((N β : ℝ) / Real.sqrt β) - f2 0)
          atTop (𝓝 (2 * f2 lam - f2 0)) :=
        (((show Continuous f2 by fun_prop).tendsto lam).comp hN).const_mul 2 |>.sub_const (f2 0)
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).mul hf2_lim
    have htot := (hr2.const_mul 2).add hbd
    have hint2 : 2 * (∫ u in (0 : ℝ)..lam, f2 u) + 0 = ∫ u in (-lam)..lam, f2 u := by
      rw [add_zero]
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        ((show Continuous f2 by fun_prop).intervalIntegrable (-lam) 0 (μ := MeasureTheory.volume))
        ((show Continuous f2 by fun_prop).intervalIntegrable 0 lam (μ := MeasureTheory.volume))).symm
      have hneg : ∫ u in (-lam)..(0 : ℝ), f2 u = ∫ u in (0 : ℝ)..lam, f2 u := by
        have hc := intervalIntegral.integral_comp_neg f2 (a := (0 : ℝ)) (b := lam)
        simp only [neg_zero] at hc
        have hcongr : ∫ x in (0 : ℝ)..lam, f2 (-x) = ∫ x in (0 : ℝ)..lam, f2 x :=
          intervalIntegral.integral_congr fun x _ => by simp [f2]
        linarith
      linarith
    rw [hint2] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have heq : ∑ k ∈ sectorWindow (N β), ((k : ℝ) / Real.sqrt β) ^ 2 * gaussW m β k =
        ∑ k ∈ sectorWindow (N β), f2 ((k : ℝ) / Real.sqrt β) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [gaussW, f2, div_pow, Real.sq_sqrt hβ.le]
      congr 2; ring
    rw [heq, hsymm_sum f2 (N β) β (fun u => by simp [f2])]
    ring
  have hden_ne : (∫ u in (-lam)..lam, f0 u) ≠ 0 := by
    have hpos : 0 < ∫ u in (-lam)..lam, f0 u :=
      intervalIntegral.integral_pos (by linarith) (show Continuous f0 by fun_prop).continuousOn
        (fun u _ => (Real.exp_pos _).le) ⟨0, ⟨by linarith, by linarith⟩, Real.exp_pos _⟩
    exact hpos.ne'
  have hreal : Tendsto (fun β => (∑ k ∈ sectorWindow (N β), (k : ℝ) ^ 2 * gaussW m β k) /
      (β * ∑ k ∈ sectorWindow (N β), gaussW m β k)) atTop (𝓝 (truncSusc m lam)) := by
    refine (hsum2.div hsum0 hden_ne).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    dsimp only [Pi.div_apply]
    have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hnum : ∑ k ∈ sectorWindow (N β), ((k : ℝ) / Real.sqrt β) ^ 2 * gaussW m β k =
        β⁻¹ * ∑ k ∈ sectorWindow (N β), (k : ℝ) ^ 2 * gaussW m β k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow, Real.sq_sqrt hβ.le]
      ring
    rw [hnum]
    field_simp [hsβ, hβ.ne']
  have hv : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 0 β) atTop (𝓝 (truncSusc m lam : ℂ)) := by
    have hc := (Complex.continuous_ofReal.tendsto (truncSusc m lam)).comp hreal
    simpa [Function.comp_def, cutoffVar_zero_eq] using hc
  exact ⟨globalSusc_tendsto _ hv, localWindow_tendsto _ (scaled_tendsto_zero hv) ha hb⟩

/-- Monotonicity of the symmetric Gaussian variance in the cutoff `N`. -/
lemma gaussW_var_mono (m β : ℝ) {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    (∑ k ∈ sectorWindow n₁, (k : ℝ) ^ 2 * gaussW m β k) / (∑ k ∈ sectorWindow n₁, gaussW m β k) ≤
    (∑ k ∈ sectorWindow n₂, (k : ℝ) ^ 2 * gaussW m β k) / (∑ k ∈ sectorWindow n₂, gaussW m β k) := by
  have hsub : sectorWindow n₁ ⊆ sectorWindow n₂ := Finset.Icc_subset_Icc (by omega) (by omega)
  have hp1 := gaussW_sum_pos n₁ m β
  have hp2 := gaussW_sum_pos n₂ m β
  rw [div_le_div_iff₀ hp1 hp2]
  have hsplit0 : ∑ k ∈ sectorWindow n₂, gaussW m β k =
      (∑ k ∈ sectorWindow n₁, gaussW m β k) +
        ∑ k ∈ sectorWindow n₂ \ sectorWindow n₁, gaussW m β k :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have hsplit2 : ∑ k ∈ sectorWindow n₂, (k : ℝ) ^ 2 * gaussW m β k =
      (∑ k ∈ sectorWindow n₁, (k : ℝ) ^ 2 * gaussW m β k) +
        ∑ k ∈ sectorWindow n₂ \ sectorWindow n₁, (k : ℝ) ^ 2 * gaussW m β k :=
    (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  rw [hsplit0, hsplit2]
  have hle1 : ∑ k ∈ sectorWindow n₁, (k : ℝ) ^ 2 * gaussW m β k ≤
      (n₁ : ℝ) ^ 2 * ∑ k ∈ sectorWindow n₁, gaussW m β k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [sectorWindow, Finset.mem_Icc] at hk
    have hksq : (k : ℝ) ^ 2 ≤ (n₁ : ℝ) ^ 2 := by
      have habs : |(k : ℝ)| ≤ (n₁ : ℝ) := by
        rw [abs_le]; exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      nlinarith [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
    exact mul_le_mul_of_nonneg_right hksq (Real.exp_pos _).le
  have hge2 : (n₁ : ℝ) ^ 2 * ∑ k ∈ sectorWindow n₂ \ sectorWindow n₁, gaussW m β k ≤
      ∑ k ∈ sectorWindow n₂ \ sectorWindow n₁, (k : ℝ) ^ 2 * gaussW m β k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    simp only [Finset.mem_sdiff, sectorWindow, Finset.mem_Icc] at hk
    have hksq : (n₁ : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have hgt : (n₁ : ℝ) < |(k : ℝ)| := by
        rw [lt_abs]
        have : (n₁ : ℤ) < k ∨ k < -(n₁ : ℤ) := by omega
        rcases this with h | h
        · exact Or.inl (by exact_mod_cast h)
        · exact Or.inr (by exact_mod_cast (show (n₁ : ℤ) < -k by omega))
      nlinarith [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
    exact mul_le_mul_of_nonneg_right hksq (Real.exp_pos _).le
  have hnn : 0 ≤ ∑ k ∈ sectorWindow n₂ \ sectorWindow n₁, gaussW m β k :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  nlinarith

/-- For `m > 0` and `β > 0`, the Gaussian second moment divided by β on any symmetric
window `[-n, n]` is at most the corresponding normalized quantity on all integers. -/
lemma gaussW_var_le_tsum {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (n : ℕ) :
    (∑ k ∈ sectorWindow n, (k : ℝ) ^ 2 * gaussW m β k) / (β * ∑ k ∈ sectorWindow n, gaussW m β k) ≤
    (∑' k : ℤ, (k : ℝ) ^ 2 * gaussW m β k) / (β * ∑' k : ℤ, gaussW m β k) := by
  have hs0 : Summable fun k : ℤ => gaussW m β k := by
    have h := summable_centered_gaussian (2 * Real.pi ^ 2 * m / β) (by positivity) 0 0
    refine h.congr fun k => ?_
    simp only [pow_zero, one_mul, Int.cast_zero, sub_zero, gaussW]
  have hs2 : Summable fun k : ℤ => (k : ℝ) ^ 2 * gaussW m β k := by
    have h := summable_centered_gaussian (2 * Real.pi ^ 2 * m / β) (by positivity) 0 2
    refine h.congr fun k => ?_
    simp only [Int.cast_zero, sub_zero, gaussW, sq_abs]
  have hfin : Tendsto (fun K : ℕ => sectorWindow K) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun K hK j hj => ?_⟩
    have hle : j.natAbs ≤ K := (Finset.le_sup (f := Int.natAbs) hj).trans hK
    simp only [sectorWindow, Finset.mem_Icc]; omega
  have hlim0 : Tendsto (fun K => ∑ k ∈ sectorWindow K, gaussW m β k) atTop
      (𝓝 (∑' k : ℤ, gaussW m β k)) := hs0.hasSum.comp hfin
  have hlim2 : Tendsto (fun K => ∑ k ∈ sectorWindow K, (k : ℝ) ^ 2 * gaussW m β k) atTop
      (𝓝 (∑' k : ℤ, (k : ℝ) ^ 2 * gaussW m β k)) := hs2.hasSum.comp hfin
  have hp_inf : 0 < ∑' k : ℤ, gaussW m β k :=
    lt_of_lt_of_le (gaussW_sum_pos n m β)
      (hs0.sum_le_tsum (sectorWindow n) fun _ _ => (Real.exp_pos _).le)
  have hlim_ratio : Tendsto (fun K => (∑ k ∈ sectorWindow K, (k : ℝ) ^ 2 * gaussW m β k) /
      (β * ∑ k ∈ sectorWindow K, gaussW m β k)) atTop
      (𝓝 ((∑' k : ℤ, (k : ℝ) ^ 2 * gaussW m β k) / (β * ∑' k : ℤ, gaussW m β k))) :=
    hlim2.div (hlim0.const_mul β) (mul_pos hβ hp_inf).ne'
  exact ge_of_tendsto hlim_ratio (eventually_ge_atTop n |>.mono fun K hK => by
    rw [mul_comm β, mul_comm β, div_mul_eq_div_div, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (gaussW_var_mono m β hK) hβ.le)

/-- For `m > 0` and any `ε > 0`, there exists `lam0 > 0` with `c(m) - truncSusc m lam0 < ε`. -/
lemma exists_truncSusc_close {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ rotorContactSusceptibility m - truncSusc m lam0 < ε := by
  set α := 2 * Real.pi ^ 2 * m
  have hα : 0 < α := by positivity
  have htail_lim : Tendsto (fun lam : ℝ => lam * Real.exp (-α * lam ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun lam : ℝ => lam ^ 1 * Real.exp (-lam)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun lam : ℝ => (α * lam) ^ 1 * Real.exp (-(α * lam)) / α) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (h1.comp (Filter.Tendsto.const_mul_atTop hα tendsto_id)).div_const α
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
      exact mul_nonneg hlam (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam
      have hsq : lam ≤ lam ^ 2 := by nlinarith
      have hexp : Real.exp (-α * lam ^ 2) ≤ Real.exp (-(α * lam)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      rw [pow_one, le_div_iff₀ hα]
      calc lam * Real.exp (-α * lam ^ 2) * α = (α * lam) * Real.exp (-α * lam ^ 2) := by ring
        _ ≤ (α * lam) * Real.exp (-(α * lam)) := mul_le_mul_of_nonneg_left hexp (by positivity)
  have hden1 : 0 < ∫ u in (-1 : ℝ)..1, Real.exp (-α * u ^ 2) :=
    intervalIntegral.integral_pos (by norm_num)
      (show Continuous (fun u => Real.exp (-α * u ^ 2)) by fun_prop).continuousOn
      (fun u _ => (Real.exp_pos _).le) ⟨0, ⟨by norm_num, by norm_num⟩, Real.exp_pos _⟩
  have hgap_lim : Tendsto (fun lam : ℝ =>
      (lam * Real.exp (-α * lam ^ 2)) / (α * ∫ u in (-1 : ℝ)..1, Real.exp (-α * u ^ 2)))
      atTop (𝓝 0) := by
    have h := htail_lim.div_const (α * ∫ u in (-1 : ℝ)..1, Real.exp (-α * u ^ 2))
    rw [zero_div] at h
    exact h
  obtain ⟨lam0, hlam0_gap, hlam0_ge1⟩ :=
    ((hgap_lim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop (1 : ℝ))).exists
  refine ⟨lam0, by linarith, ?_⟩
  have hibp : (∫ u in (-lam0)..lam0, Real.exp (-α * u ^ 2)) -
      2 * α * (∫ u in (-lam0)..lam0, u ^ 2 * Real.exp (-α * u ^ 2)) =
      2 * lam0 * Real.exp (-α * lam0 ^ 2) := by
    have hd (u : ℝ) : HasDerivAt (fun s => s * Real.exp (-α * s ^ 2))
        ((1 - 2 * α * u ^ 2) * Real.exp (-α * u ^ 2)) u := by
      have h1 : HasDerivAt (fun s : ℝ => -α * s ^ 2) (-2 * α * u) u :=
        ((hasDerivAt_pow 2 u).const_mul (-α)).congr_deriv (by ring)
      exact (((hasDerivAt_id u).mul h1.exp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)).congr_deriv (by simp only [id_eq]; ring)
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      (Continuous.intervalIntegrable (by fun_prop) (-lam0) lam0)
    have i1 : IntervalIntegrable (fun u : ℝ => Real.exp (-α * u ^ 2)) MeasureTheory.volume (-lam0) lam0 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun u : ℝ => u ^ 2 * Real.exp (-α * u ^ 2)) MeasureTheory.volume (-lam0) lam0 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 (i2.const_mul _)]
    have hc : (∫ u in (-lam0)..lam0, (Real.exp (-α * u ^ 2) - 2 * α * (u ^ 2 * Real.exp (-α * u ^ 2)))) =
        ∫ u in (-lam0)..lam0, (1 - 2 * α * u ^ 2) * Real.exp (-α * u ^ 2) :=
      intervalIntegral.integral_congr fun u _ => by ring
    rw [hc, hI]; simp only [neg_sq]; ring
  have hden_ge : ∫ u in (-1 : ℝ)..1, Real.exp (-α * u ^ 2) ≤
      ∫ u in (-lam0)..lam0, Real.exp (-α * u ^ 2) := by
    have hcont : Continuous (fun u : ℝ => Real.exp (-α * u ^ 2)) := by fun_prop
    have h1 : ∫ u in (-lam0)..lam0, Real.exp (-α * u ^ 2) =
        (∫ u in (-lam0)..(-1 : ℝ), Real.exp (-α * u ^ 2)) +
        (∫ u in (-1 : ℝ)..1, Real.exp (-α * u ^ 2)) +
        (∫ u in (1 : ℝ)..lam0, Real.exp (-α * u ^ 2)) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hl : 0 ≤ ∫ u in (-lam0)..(-1 : ℝ), Real.exp (-α * u ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => (Real.exp_pos _).le
    have hr : 0 ≤ ∫ u in (1 : ℝ)..lam0, Real.exp (-α * u ^ 2) :=
      intervalIntegral.integral_nonneg hlam0_ge1 fun _ _ => (Real.exp_pos _).le
    linarith
  have hden_pos : 0 < ∫ u in (-lam0)..lam0, Real.exp (-α * u ^ 2) := lt_of_lt_of_le hden1 hden_ge
  have hdiff_eq : rotorContactSusceptibility m - truncSusc m lam0 =
      (lam0 * Real.exp (-α * lam0 ^ 2)) / (α * ∫ u in (-lam0)..lam0, Real.exp (-α * u ^ 2)) := by
    unfold rotorContactSusceptibility truncSusc
    have h2α : 4 * Real.pi ^ 2 * m = 2 * α := by ring
    rw [h2α]
    set D := ∫ u in (-lam0)..lam0, Real.exp (-α * u ^ 2)
    set N2 := ∫ u in (-lam0)..lam0, u ^ 2 * Real.exp (-α * u ^ 2)
    have hD : D ≠ 0 := hden_pos.ne'
    change 1 / (2 * α) - N2 / D = (lam0 * Real.exp (-α * lam0 ^ 2)) / (α * D)
    field_simp [hα.ne', hD]
    rw [neg_mul] at hibp
    linarith
  rw [hdiff_eq]
  calc (lam0 * Real.exp (-α * lam0 ^ 2)) / (α * ∫ u in (-lam0)..lam0, Real.exp (-α * u ^ 2))
      ≤ (lam0 * Real.exp (-α * lam0 ^ 2)) / (α * ∫ u in (-1 : ℝ)..1, Real.exp (-α * u ^ 2)) := by
        gcongr
    _ < ε := hlam0_gap

/-- **Fast joint scaling (`N(β) / √β → +∞`) at integer twist `t = 0, s = 0`:**
For fixed `m > 0` and `a ≤ 0 ≤ b`, both `χ_glob` and `χ_loc` tend to `c(m)` as `β → +∞`. -/
theorem joint_fast_integer_twist {m : ℝ} (hm : 0 < m) (N : ℝ → ℕ)
    (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop atTop)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 0 β) β) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 0 β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  set c := rotorContactSusceptibility m
  have hfull : Tendsto (fun β => (∑' k : ℤ, (k : ℝ) ^ 2 * gaussW m β k) /
      (β * ∑' k : ℤ, gaussW m β k)) atTop (𝓝 c) := by
    have hconn := (connected_tendsto_contact_off_half_integer m 0 0 hm
      (fun r h => by
        have h2 : (2 : ℝ) * (r : ℝ) = -1 := by linarith
        have h2z : (2 : ℤ) * r = -1 := by exact_mod_cast h2
        omega)).2
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hconn
    rw [Function.comp_def, Complex.ofReal_re] at hre
    refine hre.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hm1 : moment 1 m β 0 0 = 0 := by
      unfold moment
      let f : ℤ → ℂ := fun k => (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 0 k
      let e : ℤ ≃ ℤ := Equiv.neg ℤ
      have h1 : (∑' k : ℤ, f (e k)) = ∑' k : ℤ, f k := e.tsum_eq f
      have h2 : (∑' k : ℤ, f (e k)) = -(∑' k : ℤ, f k) := by
        rw [← tsum_neg]
        refine tsum_congr fun k => ?_
        simp only [f, e, Equiv.neg_apply, weight_zero_eq_gaussW, gaussW, pow_one, Int.cast_neg, neg_sq]
        ring
      have h3 : (2 : ℂ) * (∑' k : ℤ, f k) = 0 := by linear_combination h1.symm.trans h2
      exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
    have hm0 : moment 0 m β 0 0 = ((∑' k : ℤ, gaussW m β k : ℝ) : ℂ) := by
      unfold moment
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => by rw [pow_zero, one_mul, weight_zero_eq_gaussW]
    have hm2 : moment 2 m β 0 0 = ((∑' k : ℤ, (k : ℝ) ^ 2 * gaussW m β k : ℝ) : ℂ) := by
      unfold moment
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => by rw [weight_zero_eq_gaussW]; push_cast; rfl
    simp only [connected, hm1, hm0, hm2, zero_div, zero_pow two_ne_zero, sub_zero]
    rw [← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re, div_div, mul_comm β]
  have hreal : Tendsto (fun β => (∑ k ∈ sectorWindow (N β), (k : ℝ) ^ 2 * gaussW m β k) /
      (β * ∑ k ∈ sectorWindow (N β), gaussW m β k)) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨lam0, hlam0_pos, htrunc_close⟩ := exists_truncSusc_close hm (half_pos hε)
    let M : ℝ → ℕ := fun β => Nat.floor (lam0 * Real.sqrt β)
    have hM_tendsto : Tendsto (fun β => (M β : ℝ) / Real.sqrt β) atTop (𝓝 lam0) := by
      have hinv : Tendsto (fun β : ℝ => lam0 - (Real.sqrt β)⁻¹) atTop (𝓝 lam0) := by
        simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_sub lam0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
        have hfl := Nat.sub_one_lt_floor (lam0 * Real.sqrt β)
        rw [le_div_iff₀ hs]
        nlinarith [inv_mul_cancel₀ hs.ne']
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
        rw [div_le_iff₀ hs]
        exact Nat.floor_le (by positivity)
    have hM_susc := (joint_intermediate_integer_twist hm hlam0_pos M hM_tendsto ha hb).1
    have hM_real : Tendsto (fun β => (∑ k ∈ sectorWindow (M β), (k : ℝ) ^ 2 * gaussW m β k) /
        (β * ∑ k ∈ sectorWindow (M β), gaussW m β k)) atTop (𝓝 (truncSusc m lam0)) := by
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hM_susc
      rw [Function.comp_def, Complex.ofReal_re] at hre
      refine hre.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      simp only [globalSusc_eq _ _ hβ, cutoffVar_zero_eq, Complex.ofReal_re]
    have hev_M_le_N : ∀ᶠ β in atTop, M β ≤ N β := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hN.eventually_ge_atTop lam0] with β hβ hge
      have h1 : lam0 * Real.sqrt β ≤ (N β : ℝ) := (le_div_iff₀ (Real.sqrt_pos.mpr hβ)).mp hge
      exact Nat.floor_le_of_le h1
    have hev_M := hM_real.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have hev_full := hfull.eventually (Metric.ball_mem_nhds _ hε)
    obtain ⟨B, hB⟩ := eventually_atTop.mp (eventually_gt_atTop (0 : ℝ) |>.and
      (hev_M_le_N.and (hev_M.and hev_full)))
    refine ⟨B, fun β hβB => ?_⟩
    obtain ⟨hβ, hMN, hM_dist, hF_dist⟩ := hB β hβB
    rw [Real.dist_eq] at hM_dist hF_dist
    rw [Real.dist_eq, abs_lt]
    have hlo : (∑ k ∈ sectorWindow (M β), (k : ℝ) ^ 2 * gaussW m β k) /
        (β * ∑ k ∈ sectorWindow (M β), gaussW m β k) ≤
        (∑ k ∈ sectorWindow (N β), (k : ℝ) ^ 2 * gaussW m β k) /
        (β * ∑ k ∈ sectorWindow (N β), gaussW m β k) := by
      rw [mul_comm β, mul_comm β, div_mul_eq_div_div, div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (gaussW_var_mono m β hMN) hβ.le
    have hhi := gaussW_var_le_tsum hm hβ (N β)
    have hM_lo : truncSusc m lam0 - ε / 2 <
        (∑ k ∈ sectorWindow (M β), (k : ℝ) ^ 2 * gaussW m β k) /
        (β * ∑ k ∈ sectorWindow (M β), gaussW m β k) := by linarith [(abs_lt.mp hM_dist).1]
    have hF_hi : (∑' k : ℤ, (k : ℝ) ^ 2 * gaussW m β k) / (β * ∑' k : ℤ, gaussW m β k) < c + ε := by
      linarith [(abs_lt.mp hF_dist).2]
    exact ⟨by linarith, by linarith⟩
  have hv : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 0 β) atTop (𝓝 (c : ℂ)) := by
    have hc := (Complex.continuous_ofReal.tendsto c).comp hreal
    simpa [Function.comp_def, cutoffVar_zero_eq] using hc
  exact ⟨globalSusc_tendsto _ hv, localWindow_tendsto _ (scaled_tendsto_zero hv) ha hb⟩

/-! ## Part 3: Arithmetic-class contrast for non-integer twists -/

/-- **Half-integer twist (`t = 1/2, s = 0`) with cutoff growth `(N(β)³ + 1) / β → 0`:**
for `m > 0` and `a ≤ 0 ≤ b`, `M₀^N(β)` is eventually nonzero, `χ_glob → 0`, and
`χ_loc → c(m)`. The proof uses that `phaseWindowSum π N = (-1)^N` has unit modulus. The
condition `N(β) / √β → 0` alone does not imply the hypothesis (`R001-72`). -/
theorem joint_slow_half_integer {m : ℝ} (hm : 0 < m) (N : ℝ → ℕ)
    (hN : Tendsto (fun β => ((N β : ℝ) ^ 3 + 1) / β) atTop (𝓝 0))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have hweight : ∀ β (k : ℤ), weight (2 * Real.pi * m / β) 0 (1 / 2) k =
      ((-1 : ℂ) ^ k) * (gaussW m β k : ℂ) := by
    intro β k
    unfold weight gaussW
    rw [Complex.exp_add, Complex.ofReal_exp]
    have hph : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(1 / 2 : ℝ) * (k : ℂ)) = (-1 : ℂ) ^ k := by
      rw [show 2 * ↑Real.pi * Complex.I * ↑(1 / 2 : ℝ) * (k : ℂ) = (k : ℂ) * (Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
    rw [hph, mul_comm]
    congr 2
    push_cast
    ring
  have hsum_alt : ∀ n : ℕ, (∑ k ∈ sectorWindow n, (-1 : ℂ) ^ k) = (-1 : ℂ) ^ n := by
    intro n
    induction n with
    | zero => simp [sectorWindow]
    | succ n ih =>
      have hsplit : sectorWindow (n + 1) =
          insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (sectorWindow n)) := by
        ext k; simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert]; omega
      have h1 : ((n + 1 : ℕ) : ℤ) ∉ insert (-((n + 1 : ℕ) : ℤ)) (sectorWindow n) := by
        simp only [Finset.mem_insert, sectorWindow, Finset.mem_Icc]; omega
      have h2 : -((n + 1 : ℕ) : ℤ) ∉ sectorWindow n := by
        simp only [sectorWindow, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2, ih]
      have hneg : (-1 : ℂ) ^ (-((n + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ ((n + 1 : ℕ) : ℤ) := by
        rw [zpow_neg, zpow_natCast, neg_one_pow_eq_pow_mod_two, ← inv_pow]
        simp
      rw [hneg, zpow_natCast, pow_succ]
      ring
  have hm0_diff : ∀ᶠ β in atTop,
      ‖cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) - (-1 : ℂ) ^ (N β)‖ ≤
        (2 * Real.pi ^ 2 * m) * ((2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2 / β) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [← hsum_alt (N β)]
    unfold cutoffMoment
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ sectorWindow (N β),
            ((k : ℂ) ^ 0 * weight (2 * Real.pi * m / β) 0 (1 / 2) k - (-1 : ℂ) ^ k)‖
        ≤ ∑ k ∈ sectorWindow (N β),
            ‖(k : ℂ) ^ 0 * weight (2 * Real.pi * m / β) 0 (1 / 2) k - (-1 : ℂ) ^ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ sectorWindow (N β), (2 * Real.pi ^ 2 * m) * ((N β : ℝ) ^ 2 / β) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [pow_zero, one_mul, hweight,
            show (-1 : ℂ) ^ k * (gaussW m β k : ℂ) - (-1 : ℂ) ^ k =
              (-1 : ℂ) ^ k * ((gaussW m β k - 1 : ℝ) : ℂ) by push_cast; ring,
            norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
            Complex.norm_real, Real.norm_eq_abs]
          have hle1 : gaussW m β k ≤ 1 := Real.exp_le_one_iff.mpr (by
            have : 0 ≤ (2 * Real.pi ^ 2 * m / β) * (k : ℝ) ^ 2 := by positivity
            linarith)
          have hge : 1 - (2 * Real.pi ^ 2 * m / β) * (k : ℝ) ^ 2 ≤ gaussW m β k := by
            unfold gaussW
            linarith [Real.add_one_le_exp (-(2 * Real.pi ^ 2 * m / β) * (k : ℝ) ^ 2)]
          rw [abs_of_nonpos (by linarith)]
          simp only [sectorWindow, Finset.mem_Icc] at hk
          have hksq : (k : ℝ) ^ 2 ≤ (N β : ℝ) ^ 2 := by
            have habs : |(k : ℝ)| ≤ (N β : ℝ) := by
              rw [abs_le]; exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
            nlinarith [sq_abs (k : ℝ), abs_nonneg (k : ℝ)]
          have hpos_c : 0 ≤ 2 * Real.pi ^ 2 * m / β := by positivity
          calc -(gaussW m β k - 1) ≤ (2 * Real.pi ^ 2 * m / β) * (k : ℝ) ^ 2 := by linarith
            _ ≤ (2 * Real.pi ^ 2 * m / β) * (N β : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hksq hpos_c
            _ = (2 * Real.pi ^ 2 * m) * ((N β : ℝ) ^ 2 / β) := by ring
      _ = (2 * Real.pi ^ 2 * m) * ((2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2 / β) := by
          have hcard : (sectorWindow (N β)).card = 2 * N β + 1 := by
            simp only [sectorWindow, Int.card_Icc]; omega
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          push_cast; ring
  have hcubic : Tendsto (fun β => (2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2 / β) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hN.const_mul 3)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hle : (2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2 ≤ 3 * ((N β : ℝ) ^ 3 + 1) := by
        have h1 : (N β : ℝ) ^ 2 ≤ (N β : ℝ) ^ 3 + 1 := by
          by_cases h : (N β : ℝ) ≤ 1
          · nlinarith [Nat.cast_nonneg (α := ℝ) (N β)]
          · nlinarith [Nat.cast_nonneg (α := ℝ) (N β)]
        nlinarith
      rw [show 3 * (((N β : ℝ) ^ 3 + 1) / β) = 3 * ((N β : ℝ) ^ 3 + 1) / β by ring]
      exact div_le_div_of_nonneg_right hle hβ.le
  have hden_ge : ∀ᶠ β in atTop,
      (1 / 2 : ℝ) ≤ ‖cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2)‖ := by
    have hcm : Tendsto (fun β => (2 * Real.pi ^ 2 * m) * ((2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2 / β))
        atTop (𝓝 0) := by simpa using hcubic.const_mul (2 * Real.pi ^ 2 * m)
    filter_upwards [hm0_diff, hcm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with β hdiff hsmall
    have hnorm1 : ‖(-1 : ℂ) ^ (N β)‖ = 1 := by simp
    have htri := norm_sub_norm_le ((-1 : ℂ) ^ (N β))
      (cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2))
    rw [norm_sub_rev, hnorm1] at htri
    linarith
  have hden_ne : ∀ᶠ β in atTop,
      cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0 :=
    hden_ge.mono fun β hβ hz => by rw [hz, norm_zero] at hβ; linarith
  have hm1_zero : ∀ β, cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 (1 / 2) = 0 := by
    intro β
    unfold cutoffMoment
    have heq : (∑ k ∈ sectorWindow (N β), (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 (1 / 2) k) =
        -(∑ k ∈ sectorWindow (N β), (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 (1 / 2) k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [sectorWindow, Finset.mem_Icc] at hk ⊢; omega
      · intro a _ b _ h; omega
      · intro b hb; refine ⟨-b, ?_, neg_neg b⟩; simp only [sectorWindow, Finset.mem_Icc] at hb ⊢; omega
      · intro k _
        rw [hweight, hweight, zpow_neg]
        have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
          rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rw [show j + j = 2 * j by ring, zpow_mul]; norm_num
          · rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
        rw [hinv]
        simp only [gaussW, pow_one, Int.cast_neg, neg_sq]
        ring
    have h2 : (2 : ℂ) * (∑ k ∈ sectorWindow (N β),
        (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 (1 / 2) k) = 0 := by linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hv : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using hcubic.const_mul 2)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hden_ge] with β hβ hge
    unfold cutoffVar normVar
    rw [hm1_zero, zero_div, zero_pow two_ne_zero, sub_zero, norm_div, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
    have hm2_le : ‖cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 (1 / 2)‖ ≤
        (2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2 := by
      unfold cutoffMoment
      calc ‖∑ k ∈ sectorWindow (N β), (k : ℂ) ^ 2 * weight (2 * Real.pi * m / β) 0 (1 / 2) k‖
          ≤ ∑ k ∈ sectorWindow (N β), ‖(k : ℂ) ^ 2 * weight (2 * Real.pi * m / β) 0 (1 / 2) k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ sectorWindow (N β), (N β : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [hweight, norm_mul, norm_mul, norm_pow, Complex.norm_intCast, norm_zpow,
              norm_neg, norm_one, one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs]
            have hpos_g : 0 < gaussW m β k := Real.exp_pos _
            rw [abs_of_pos hpos_g]
            have hle1 : gaussW m β k ≤ 1 := Real.exp_le_one_iff.mpr (by
              nlinarith [show 0 ≤ 2 * Real.pi ^ 2 * m / β by positivity, sq_nonneg (k : ℝ)])
            simp only [sectorWindow, Finset.mem_Icc] at hk
            have hksq : |(k : ℝ)| ^ 2 ≤ (N β : ℝ) ^ 2 := by
              have habs : |(k : ℝ)| ≤ (N β : ℝ) := by
                rw [abs_le]; exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
              nlinarith [abs_nonneg (k : ℝ)]
            nlinarith [sq_nonneg |(k : ℝ)|]
        _ = (2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2 := by
            have hcard : (sectorWindow (N β)).card = 2 * N β + 1 := by
              simp only [sectorWindow, Int.card_Icc]; omega
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
    have hdiv1 : ‖cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 (1 / 2)‖ /
        ‖cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2)‖ ≤
        2 * ((2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2) := by
      have hpos_d : 0 < ‖cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2)‖ := by
        linarith
      rw [div_le_iff₀ hpos_d]
      nlinarith [norm_nonneg (cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 (1 / 2))]
    calc ‖cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 (1 / 2)‖ /
            ‖cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2)‖ / β
        ≤ (2 * ((2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2)) / β :=
          div_le_div_of_nonneg_right hdiv1 hβ.le
      _ = 2 * ((2 * (N β : ℝ) + 1) * (N β : ℝ) ^ 2 / β) := by ring
  exact ⟨hden_ne, globalSusc_tendsto _ hv, localWindow_tendsto _ (scaled_tendsto_zero hv) ha hb⟩

/-- **Odd-denominator rational (`t = 1/3, s = 0`) contrast in the `lam = 0` regime:**
Fix `m > 0` and `a ≤ 0 ≤ b` with `a ≠ b`. For the constant cutoff `N(β) = 1`, the limiting phase
sum cancels. We have `N(β) / √β → 0`, `‖χ_glob‖ → ∞` and
`χ_loc → c(m) + (b - a) * zeroCoefficient m 0 (1/3) ≠ c(m)`, whereas along
constant regular cutoff `N(β) = 0` (`N(β) / √β → 0`), `χ_glob → 0` and `χ_loc → c(m)`. -/
theorem joint_odd_root_slow_contrast {m : ℝ} (hm : 0 < m) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hab : a ≠ b) :
    Tendsto (fun β => (1 : ℝ) / Real.sqrt β) atTop (𝓝 0) ∧
    Tendsto (fun β => ‖globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow 1) m 0 (1 / 3) β) β‖) atTop atTop ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow 1) m 0 (1 / 3) β) β a b) atTop
      (𝓝 ((rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 (1 / 3))) ∧
    (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 (1 / 3) ≠
      (rotorContactSusceptibility m : ℂ) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow 0) m 0 (1 / 3) β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow 0) m 0 (1 / 3) β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have hS1 : phaseWindowSum (2 * Real.pi * (1 / 3 : ℝ)) 1 = 0 := by
    have h := (phaseWindowSum_odd_rat_eq_zero_iff (1 : ℤ) (q := 3) ⟨1, rfl⟩ (by decide)
      (by decide) 1).mpr ⟨0, by decide⟩
    rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) / (3 : ℕ) = 2 * Real.pi * (1 / 3 : ℝ) by push_cast; ring] at h
    exact h
  have hS0 : phaseWindowSum (2 * Real.pi * (1 / 3 : ℝ)) 0 ≠ 0 := by
    simp [phaseWindowSum, sectorWindow]
  have hsqrt0 : Tendsto (fun β => (1 : ℝ) / Real.sqrt β) atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hloc1 := volumeFirst_local_limit 1 0 (1 / 3) hm.ne' ha hb
  simp only [volLocalLimit, hS1, ↓reduceIte] at hloc1
  have hglob1 : Tendsto (fun β => ‖globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow 1) m 0 (1 / 3) β) β‖) atTop atTop := by
    have hlin : Tendsto (fun β => cutoffVar (sectorWindow 1) m 0 (1 / 3) β / (β : ℂ)) atTop
        (𝓝 (zeroCoefficient m 0 (1 / 3))) := by
      rw [← coefficient_eq_zeroCoefficient 0 (1 / 3) hm.ne' hS1]
      simp only [cutoffVar_eq_susceptibility]
      exact FixedCutoff.linear_limit 1 m 0 (1 / 3) hm.ne' hS1
    have hcoeff_ne : zeroCoefficient m 0 (1 / 3) ≠ 0 := zeroCoefficient_ne_zero 0 (1 / 3) hm.ne' hS1
    have hnorm : Tendsto (fun β => ‖cutoffVar (sectorWindow 1) m 0 (1 / 3) β / (β : ℂ)‖ * β)
        atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (norm_pos_iff.mpr hcoeff_ne) hlin.norm tendsto_id
    refine hnorm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [globalSusc_eq _ _ hβ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
      div_mul_cancel₀ _ hβ.ne']
  have hne : (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 (1 / 3) ≠
      (rotorContactSusceptibility m : ℂ) := by
    intro h
    have h0 : ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 (1 / 3) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with hba | hzc
    · exact hab (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hba)).symm
    · exact zeroCoefficient_ne_zero 0 (1 / 3) hm.ne' hS1 hzc
  have hglob0 : Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow 0) m 0 (1 / 3) β) β) atTop (𝓝 0) :=
    volumeFirst_global (sectorWindow 0) m 0 (1 / 3) (by simp [cutoffMoment, weight, sectorWindow])
  have hloc0 := volumeFirst_local_limit 0 0 (1 / 3) hm.ne' ha hb
  simp only [volLocalLimit, hS0, ↓reduceIte, mul_zero, add_zero] at hloc0
  exact ⟨hsqrt0, hglob1, hloc1, hne, hglob0, hloc0⟩

/-! ## Part 4: Provenance -/

/-- The intermediate ray extends the rotor discussion of limit order in `Ai:2024cnp#CLAIM-03`
(line 92 of the cited passage). -/
def t001_72_joint_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorJointScaling.joint_intermediate_integer_twist"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 84
    lineEnd := 92
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

/-- The rotor extension of the global definition `Ai:2024cnp#DEF-03` (lines 89–91)
has zero full-sum denominator at half-integer shift and twist. The surrounding passage
also gives the local definition `#DEF-02` (lines 85–87). -/
def t001_72_halfShift_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#DEF-03"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorJointScaling.moment_zero_halfShift_eq_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 84
    lineEnd := 92
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

end

end LeanHEP.Topics.StrongCP.RotorJointScaling
