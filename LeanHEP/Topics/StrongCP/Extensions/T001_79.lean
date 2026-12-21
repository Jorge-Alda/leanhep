/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_72
import Mathlib.Analysis.Calculus.MeanValue

/-!
# T001-79: Joint `(N, β)` rotor scaling at non-integer twists beyond sub-cubic and constant cutoffs

The signed records cite lines 84–92 of `reply_to_recents.tex` in `Ai:2024cnp`
(`arXiv:2404.16026v2`). The local and global definitions occupy lines 85–87 (`#DEF-02`)
and 89–91 (`#DEF-03`). Line 92 discusses the order of limits (`#CLAIM-03`).
This extends `T001-72` (`RotorJointScaling`) in the cutoff regimes described below.

The susceptibility limits below take `β → +∞` in the 1D quantum rotor at `s = 0`, `m > 0`,
with window integral `χ_loc` on `[a, b]` (`a ≤ 0 ≤ b`). Four-dimensional Yang–Mills correlators
and renormalization remain separate. On the singleton window `[0, 0]`, the local integral
equals the contact term `c(m)` at every volume. At a zero of the finite denominator,
Lean assigns zero to both moment ratios by total division. In the limit statements,
eventual nonvanishing allows zeros at individual positive volumes.

## Summary of proved results
1. **Half-integer twist (`t = 1/2, s = 0`):**
   - `halfInt_even_denominator_pos`, `halfInt_odd_exists_denominator_zero`: even `N = 2M` has
     `Re M₀ > 0` for all `β > 0`. For each odd `N = 2M + 1` some `β > 0` gives `M₀ = 0`.
   - `halfInt_joint_slow_and_intermediate`, `halfInt_slow_nonSubcubic_witness`: removes
     `T001-72`'s sub-cubic hypothesis `(N³ + 1)/β → 0` for all `N(β)/√β → lam ∈ [0, ∞)`
     (`χ_glob → lam²`, `χ_loc → c(m)`, with witness `N(β) = ⌊β^{1/3}⌋`).
   - Under the sufficient conditions `N/√β → ∞` and `N/β → 0`,
     `halfInt_joint_fast_subthreshold` gives
     `Re χ_glob → +∞` and `χ_loc → c(m)`.
   - If `N/β ≥ κ` eventually for some `κ > 1/(4πm)`, `halfInt_joint_fast_superthreshold`
     gives `cutoffVar/β → halfCoefficient m 0` and `Re χ_glob → -∞`. On a fixed window
     of positive length containing zero, `χ_loc → c(m) + (b - a) * halfCoefficient m 0 ≠ c(m)`.
     These two theorems do not determine the sharp threshold. For example, when
     `N(β) = ⌊ρβ⌋` and `0 < ρ ≤ 1/(4πm)`, both fast theorems leave the susceptibilities
     undetermined. The cutoff has `N/√β → ∞` and `N/β → ρ` (see `R001_79`).
     For these linear floor paths and positive-length windows containing zero, see the
     later result `LinearCut.linear_orders` in `T001_86.lean`.
2. **Non-integer twists (`sin(πt) ≠ 0`)**
   - `joint_nonint_bounded_away_asymp`, `joint_nonint_slow_bounded_away`: unified bounded-away
     asymptotic `cutoffVar - lam² / sin²(πt(2N(β)+1)) → 0` for `N(β)/√β → lam`
     when `|sin(πt(2N(β)+1))| ≥ δ` eventually for some fixed `δ > 0`.
   - `cancelling_unbounded_joint`, `oddRat_cancelling_unbounded_joint`, `rat_nonCancelling_residue_joint`,
     `oddRat_third_unbounded_oscillation`: for odd-denominator rationals `t = p/q` (`q ≥ 3`),
     cutoffs tending to infinity with `N ≡ (q-1)/2 (mod q)` eventually and
     `N/√β → lam` finite satisfy
     `cutoffVar/β → zeroCoefficient m 0 t ≠ 0`, `‖χ_glob‖ → ∞`, and
     `χ_loc → c(m) + (b - a) * zeroCoefficient m 0 t ≠ c(m)` on windows of positive length
     containing zero. If instead `N ≡ r (mod q)` eventually, `sin(πt(2r+1)) ≠ 0` and
     `N/√β → lam` finite, the limits of `χ_glob` and `χ_loc` are
     `lam² / sin²(πt(2r+1))` and `c(m)`. Along `N(β) = ⌊β^{1/3}⌋` at `t = 1/3`, `χ_glob`
     has no finite limit. The same holds for `χ_loc` on each fixed window with `a ≤ 0 ≤ b` and `a < b`.
   - `evenRat_slow_unconditional`, `evenRat_quarter_vs_sixth_contrast`: rationals with even denominator
     in lowest terms give `χ_glob → 0` and `χ_loc → c(m)` in the slow regime `N/√β → 0`.
     On intermediate rays `lam > 0`,
     `t = 1/4` gives unconditional `χ_glob → 2 lam²`. At `t = 1/6` on the path
     `N(β) = ⌊lam √β⌋`, the global observable has subsequential limits `lam²` and `4 lam²`,
     and `χ_loc → c(m)`.
   - `irrational_slow_bounded_away`, `irrational_intermediate_oscillation`: irrational `t`
     gives `χ_glob → 0` and `χ_loc → c(m)` when `N/√β → 0` with the eventual uniform
     sine bound above. The global observable has no finite limit along
     `N(β) = ⌊lam √β⌋` (`lam > 0`).
   - `nonHalfInt_fast_superthreshold`: for every non-half-integer twist (`|t - r| < 1/2`),
     an eventual bound `N/β ≥ κ` with `κ > |r - t|/(2πm)` gives `χ_glob → c(m)` and
     `χ_loc → c(m)`.

- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: high`
- **F001-79 scope correction:** `@arossia94` | `model: gpt-6.2-astra` | `effort: ultra`
-/

namespace LeanHEP.Topics.StrongCP.RotorJointNonInteger

open Filter Topology Set
open LeanHEP LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.LocalGlobal
open LeanHEP.Topics.StrongCP.LocalGlobalLimits
open LeanHEP.Topics.StrongCP.RotorJointScaling

noncomputable section

/-! ## Section 1: Exact Abel Summation & Finite-Difference Bounds -/

/-- Generic summation by parts on `Finset.range (M + 1)`. -/
lemma abel_sum_range (u c : ℕ → ℝ) (B : ℤ → ℝ)
    (hB : ∀ k : ℕ, B (k : ℤ) - B ((k : ℤ) - 1) = c k) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), u k * c k =
      u M * B (M : ℤ) - u 0 * B (-1) +
        ∑ k ∈ Finset.range M, (u k - u (k + 1)) * B (k : ℤ) := by
  induction M with
  | zero =>
    rw [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, add_zero]
    have h0 := hB 0
    simp only [Nat.cast_zero, zero_sub] at h0 ⊢
    rw [← h0]; ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hm := hB (m + 1)
    push_cast at hm ⊢
    rw [show (m : ℤ) + 1 - 1 = (m : ℤ) by ring] at hm
    rw [← hm]; ring

/-- For `sin(π t) ≠ 0` this quotient is the Dirichlet kernel at natural cutoffs.
At integer `t` the quotient is zero by total division, while the phase sum is `2N + 1`. -/
def dirichletK (t : ℝ) (n : ℤ) : ℝ :=
  Real.sin (Real.pi * t * (2 * (n : ℝ) + 1)) / Real.sin (Real.pi * t)

/-- For `sin(π t) ≠ 0`, shifted Fejér antiderivative `Q_n(t) = -cos(2π t (n + 1)) / (2 sin²(π t))`. -/
def fejerQ (t : ℝ) (n : ℤ) : ℝ :=
  -Real.cos (2 * Real.pi * t * ((n : ℝ) + 1)) / (2 * Real.sin (Real.pi * t) ^ 2)

/-- For `sin(π t) ≠ 0`, second antiderivative `T_n(t) = -sin(π t (2n + 3)) / (4 sin³(π t))` for `Q_n(t)`. -/
def fejerT (t : ℝ) (n : ℤ) : ℝ :=
  -Real.sin (Real.pi * t * (2 * (n : ℝ) + 3)) / (4 * Real.sin (Real.pi * t) ^ 3)

/-- For `sin(π t) ≠ 0`, antiderivative `B_n(t) = -cos(π t (2n + 1)) / (2 sin(π t))` for `sin(2π t n)`. -/
def sinKernelB (t : ℝ) (n : ℤ) : ℝ :=
  -Real.cos (Real.pi * t * (2 * (n : ℝ) + 1)) / (2 * Real.sin (Real.pi * t))

/-- For `sin(π t) ≠ 0`, antiderivative `R_n(t) = -sin(2π t (n + 1)) / (4 sin²(π t))` for `B_n(t)`. -/
def sinKernelR (t : ℝ) (n : ℤ) : ℝ :=
  -Real.sin (2 * Real.pi * t * ((n : ℝ) + 1)) / (4 * Real.sin (Real.pi * t) ^ 2)

lemma dirichletK_step (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) (k : ℤ) :
    dirichletK t k - dirichletK t (k - 1) = 2 * Real.cos (2 * Real.pi * t * (k : ℝ)) := by
  unfold dirichletK
  rw [← sub_div, div_eq_iff ht]
  have h1 : Real.pi * t * (2 * (k : ℝ) + 1) = 2 * Real.pi * t * (k : ℝ) + Real.pi * t := by ring
  have h2 : Real.pi * t * (2 * ((k - 1 : ℤ) : ℝ) + 1) = 2 * Real.pi * t * (k : ℝ) - Real.pi * t := by
    push_cast; ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]; ring

lemma fejerQ_step (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) (k : ℤ) :
    fejerQ t k - fejerQ t (k - 1) = dirichletK t k := by
  unfold fejerQ dirichletK
  have h2 : 2 * Real.sin (Real.pi * t) ^ 2 ≠ 0 := by positivity
  rw [← sub_div, div_eq_iff h2]
  have h1 : 2 * Real.pi * t * ((k : ℝ) + 1) = Real.pi * t * (2 * (k : ℝ) + 1) + Real.pi * t := by ring
  have h0 : 2 * Real.pi * t * (((k - 1 : ℤ) : ℝ) + 1) =
      Real.pi * t * (2 * (k : ℝ) + 1) - Real.pi * t := by push_cast; ring
  rw [h1, h0, Real.cos_add, Real.cos_sub]
  field_simp [ht]; ring

lemma fejerT_step (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) (k : ℤ) :
    fejerT t k - fejerT t (k - 1) = fejerQ t k := by
  unfold fejerT fejerQ
  have h4 : 4 * Real.sin (Real.pi * t) ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 ht)
  rw [← sub_div, div_eq_iff h4]
  have h1 : Real.pi * t * (2 * (k : ℝ) + 3) = 2 * Real.pi * t * ((k : ℝ) + 1) + Real.pi * t := by ring
  have h0 : Real.pi * t * (2 * ((k - 1 : ℤ) : ℝ) + 3) =
      2 * Real.pi * t * ((k : ℝ) + 1) - Real.pi * t := by push_cast; ring
  rw [h1, h0, Real.sin_add, Real.sin_sub]
  field_simp [ht]; ring

lemma sinKernelB_step (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) (k : ℤ) :
    sinKernelB t k - sinKernelB t (k - 1) = Real.sin (2 * Real.pi * t * (k : ℝ)) := by
  unfold sinKernelB
  have h2 : 2 * Real.sin (Real.pi * t) ≠ 0 := mul_ne_zero two_ne_zero ht
  rw [← sub_div, div_eq_iff h2]
  have h1 : Real.pi * t * (2 * (k : ℝ) + 1) = 2 * Real.pi * t * (k : ℝ) + Real.pi * t := by ring
  have h0 : Real.pi * t * (2 * ((k - 1 : ℤ) : ℝ) + 1) =
      2 * Real.pi * t * (k : ℝ) - Real.pi * t := by push_cast; ring
  rw [h1, h0, Real.cos_add, Real.cos_sub]; ring

lemma sinKernelR_step (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) (k : ℤ) :
    sinKernelR t k - sinKernelR t (k - 1) = sinKernelB t k := by
  unfold sinKernelR sinKernelB
  have h4 : 4 * Real.sin (Real.pi * t) ^ 2 ≠ 0 := by positivity
  rw [← sub_div, div_eq_iff h4]
  have h1 : 2 * Real.pi * t * ((k : ℝ) + 1) = Real.pi * t * (2 * (k : ℝ) + 1) + Real.pi * t := by ring
  have h0 : 2 * Real.pi * t * (((k - 1 : ℤ) : ℝ) + 1) =
      Real.pi * t * (2 * (k : ℝ) + 1) - Real.pi * t := by push_cast; ring
  rw [h1, h0, Real.sin_add, Real.sin_sub]
  field_simp [ht]; ring

lemma abs_fejerQ_le (t : ℝ) (n : ℤ) :
    |fejerQ t n| ≤ 1 / (2 * Real.sin (Real.pi * t) ^ 2) := by
  unfold fejerQ
  rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sin (Real.pi * t) ^ 2)]
  exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)

lemma abs_fejerT_le (t : ℝ) (n : ℤ) :
    |fejerT t n| ≤ 1 / (4 * |Real.sin (Real.pi * t)| ^ 3) := by
  unfold fejerT
  rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

lemma abs_sinKernelR_le (t : ℝ) (n : ℤ) :
    |sinKernelR t n| ≤ 1 / (4 * Real.sin (Real.pi * t) ^ 2) := by
  unfold sinKernelR
  rw [abs_div, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.sin (Real.pi * t) ^ 2)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

lemma exp_add_exp_neg_eq_two_cos (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) + Complex.exp (-((x : ℂ) * Complex.I)) =
      ((2 * Real.cos x : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

lemma exp_sub_exp_neg_eq_two_I_sin (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-((x : ℂ) * Complex.I)) =
      2 * Complex.I * ((Real.sin x : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, show -((x : ℂ) * Complex.I) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

lemma gaussW_neg (m β : ℝ) (k : ℤ) : gaussW m β (-k) = gaussW m β k := by
  unfold gaussW; simp

lemma gaussW_pos (m β : ℝ) (k : ℤ) : 0 < gaussW m β k := Real.exp_pos _

lemma sum_sectorWindow_eq_zero_add_pairs {α : Type*} [AddCommMonoid α] (f : ℤ → α) (N : ℕ) :
    ∑ k ∈ sectorWindow N, f k =
      f 0 + ∑ k ∈ Finset.range N, (f ((k + 1 : ℕ) : ℤ) + f (-((k + 1 : ℕ) : ℤ))) := by
  induction N with
  | zero => simp [sectorWindow]
  | succ n ih =>
    have hsplit : sectorWindow (n + 1) =
        insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (sectorWindow n)) := by
      ext k; simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : ((n + 1 : ℕ) : ℤ) ∉ insert (-((n + 1 : ℕ) : ℤ)) (sectorWindow n) := by
      simp only [Finset.mem_insert, sectorWindow, Finset.mem_Icc]; omega
    have h2 : -((n + 1 : ℕ) : ℤ) ∉ sectorWindow n := by
      simp only [sectorWindow, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert h1, Finset.sum_insert h2, ih, Finset.sum_range_succ]
    abel

lemma weight_s0_eq (m β t : ℝ) (k : ℤ) :
    weight (2 * Real.pi * m / β) 0 t k =
      (gaussW m β k : ℂ) * Complex.exp (2 * Real.pi * Complex.I * t * (k : ℂ)) := by
  unfold weight gaussW
  rw [Complex.exp_add, Complex.ofReal_exp]
  congr 2; push_cast; ring

lemma cutoffMoment_s0_0_eq (N : ℕ) (m β t : ℝ) :
    cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) 0 t =
      ((gaussW m β 0 + ∑ k ∈ Finset.range N,
          gaussW m β ((k + 1 : ℕ) : ℤ) * (2 * Real.cos (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ))) : ℝ) : ℂ) := by
  unfold cutoffMoment
  rw [sum_sectorWindow_eq_zero_add_pairs, Complex.ofReal_add, Complex.ofReal_sum]
  simp only [pow_zero, one_mul, weight_s0_eq, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [gaussW_neg, ← mul_add]
  have h1 : 2 * ↑Real.pi * Complex.I * ↑t * (((k + 1 : ℕ) : ℤ) : ℂ) =
      ((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * ↑Real.pi * Complex.I * ↑t * ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) =
      -(((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, exp_add_exp_neg_eq_two_cos]; push_cast; ring

lemma cutoffMoment_s0_2_eq (N : ℕ) (m β t : ℝ) :
    cutoffMoment (sectorWindow N) 2 (2 * Real.pi * m / β) 0 t =
      ((∑ k ∈ Finset.range N,
          ((k + 1 : ℕ) : ℝ) ^ 2 * gaussW m β ((k + 1 : ℕ) : ℤ) *
            (2 * Real.cos (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ))) : ℝ) : ℂ) := by
  unfold cutoffMoment
  rw [sum_sectorWindow_eq_zero_add_pairs, Complex.ofReal_sum]
  simp only [Int.cast_zero, zero_pow two_ne_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weight_s0_eq, weight_s0_eq, gaussW_neg]
  have hsq : (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ)) ^ 2 = (((k + 1 : ℕ) : ℤ) : ℂ) ^ 2 := by
    push_cast; ring
  rw [hsq]
  have h1 : 2 * ↑Real.pi * Complex.I * ↑t * (((k + 1 : ℕ) : ℤ) : ℂ) =
      ((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * ↑Real.pi * Complex.I * ↑t * ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) =
      -(((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2]
  calc (((k + 1 : ℕ) : ℤ) : ℂ) ^ 2 * ((gaussW m β ((k + 1 : ℕ) : ℤ) : ℂ) *
          Complex.exp (((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) +
        (((k + 1 : ℕ) : ℤ) : ℂ) ^ 2 * ((gaussW m β ((k + 1 : ℕ) : ℤ) : ℂ) *
          Complex.exp (-(((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)))
      = (((k + 1 : ℕ) : ℤ) : ℂ) ^ 2 * (gaussW m β ((k + 1 : ℕ) : ℤ) : ℂ) *
          (Complex.exp (((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) +
           Complex.exp (-(((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))) := by ring
    _ = (((k + 1 : ℕ) : ℤ) : ℂ) ^ 2 * (gaussW m β ((k + 1 : ℕ) : ℤ) : ℂ) *
          ((2 * Real.cos (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        rw [exp_add_exp_neg_eq_two_cos]
    _ = _ := by push_cast; ring

lemma cutoffMoment_s0_1_eq (N : ℕ) (m β t : ℝ) :
    cutoffMoment (sectorWindow N) 1 (2 * Real.pi * m / β) 0 t =
      Complex.I * ((2 * ∑ k ∈ Finset.range N,
          ((k + 1 : ℕ) : ℝ) * gaussW m β ((k + 1 : ℕ) : ℤ) *
            Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
  unfold cutoffMoment
  rw [sum_sectorWindow_eq_zero_add_pairs]
  simp only [Int.cast_zero, pow_one, zero_mul, zero_add]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weight_s0_eq, weight_s0_eq, gaussW_neg]
  have h1 : 2 * ↑Real.pi * Complex.I * ↑t * (((k + 1 : ℕ) : ℤ) : ℂ) =
      ((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * ↑Real.pi * Complex.I * ↑t * ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) =
      -(((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2]
  calc (((k + 1 : ℕ) : ℤ) : ℂ) * ((gaussW m β ((k + 1 : ℕ) : ℤ) : ℂ) *
          Complex.exp (((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) +
        ((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * ((gaussW m β ((k + 1 : ℕ) : ℤ) : ℂ) *
          Complex.exp (-(((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)))
      = (((k + 1 : ℕ) : ℤ) : ℂ) * (gaussW m β ((k + 1 : ℕ) : ℤ) : ℂ) *
          (Complex.exp (((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) -
           Complex.exp (-(((2 * Real.pi * t * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))) := by
        push_cast; ring
    _ = (((k + 1 : ℕ) : ℤ) : ℂ) * (gaussW m β ((k + 1 : ℕ) : ℤ) : ℂ) *
          (2 * Complex.I * ((Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
        rw [exp_sub_exp_neg_eq_two_I_sin]
    _ = _ := by push_cast; ring

/-- For `sin(π t) ≠ 0`, first Abel summation for any real even sum `g(0) + ∑_{k=1}^N 2 g(k) cos(2π t k)`. -/
lemma even_cos_abel1 (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) (g : ℕ → ℝ) (N : ℕ) :
    g 0 + ∑ k ∈ Finset.range N, g (k + 1) * (2 * Real.cos (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ))) =
      g N * dirichletK t (N : ℤ) +
        ∑ k ∈ Finset.range N, (g k - g (k + 1)) * dirichletK t (k : ℤ) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.cast_zero]
    unfold dirichletK
    simp [div_self ht]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ]
    have hstep := dirichletK_step t ht ((n + 1 : ℕ) : ℤ)
    push_cast at hstep ⊢
    rw [show (n : ℤ) + 1 - 1 = (n : ℤ) by ring] at hstep
    rw [← hstep]; ring

/-- Closed form of `phaseWindowSum (2π t) N = (dirichletK t N : ℂ)` when `sin(π t) ≠ 0`. -/
lemma phaseWindowSum_eq_dirichletK (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) (N : ℕ) :
    phaseWindowSum (2 * Real.pi * t) N = (dirichletK t (N : ℤ) : ℂ) := by
  have h := cutoffMoment_s0_0_eq N 0 1 t
  have h1 : cutoffMoment (sectorWindow N) 0 (2 * Real.pi * 0 / 1) 0 t =
      phaseWindowSum (2 * Real.pi * t) N := by
    unfold cutoffMoment phaseWindowSum weight
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [pow_zero, one_mul, mul_zero, zero_div, Complex.ofReal_zero, zero_mul, zero_add]
    congr 1; push_cast; ring
  rw [h1] at h
  rw [h]
  congr 1
  have hg : ∀ k : ℤ, gaussW 0 1 k = 1 := fun k => by simp [gaussW]
  simp_rw [hg]
  simpa using even_cos_abel1 t ht (fun _ => 1) N

/-- For `sin(π t) ≠ 0`, first Abel summation for the real sine sum `∑_{k=1}^N h(k) sin(2π t k)`. -/
lemma odd_sin_abel1 (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) (h : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, h (k + 1) * Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) =
      (if N = 0 then 0 else
        h N * sinKernelB t (N : ℤ) - h 1 * sinKernelB t 0 +
          ∑ k ∈ Finset.range (N - 1), (h (k + 1) - h (k + 2)) * sinKernelB t ((k + 1 : ℕ) : ℤ)) := by
  cases N with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hab := abel_sum_range (fun k => h (k + 1))
      (fun k => Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)))
      (fun z => sinKernelB t (z + 1)) (fun k => by
        have hs := sinKernelB_step t ht ((k + 1 : ℕ) : ℤ)
        push_cast at hs ⊢
        rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring] at hs
        rw [show (k : ℤ) - 1 + 1 = (k : ℤ) by ring]
        exact hs) m
    simpa [Nat.cast_add] using hab

/-- First-difference MVT bound. -/
lemma abs_diff1_le {f f' : ℝ → ℝ} {a M : ℝ}
    (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Icc a (a + 1), |f' x| ≤ M) :
    |f a - f (a + 1)| ≤ M := by
  have hcont : ContinuousOn f (Icc a (a + 1)) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Ioo a (a + 1)) := fun x hx =>
    (hf x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f (by linarith : a < a + 1) hcont hdiff
  have hfc : deriv f c = f' c := (hf c (Ioo_subset_Icc_self hc)).deriv
  rw [hfc, show a + 1 - a = 1 by ring, div_one] at hslope
  rw [abs_sub_comm, ← hslope]
  exact hb c (Ioo_subset_Icc_self hc)

/-- Second-difference MVT bound. -/
lemma abs_diff2_le {f f' f'' : ℝ → ℝ} {a M : ℝ}
    (hf : ∀ x ∈ Icc a (a + 2), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a (a + 2), HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ Icc a (a + 2), |f'' x| ≤ M) :
    |f a - 2 * f (a + 1) + f (a + 2)| ≤ M := by
  have hg : ∀ x ∈ Icc a (a + 1), HasDerivAt (fun s => f s - f (s + 1)) (f' x - f' (x + 1)) x := by
    intro x hx
    have h1 := hf x ⟨hx.1, by linarith [hx.2]⟩
    have h2 : HasDerivAt (fun s => f (s + 1)) (f' (x + 1)) x := by
      have hc := (hf (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp x
        ((hasDerivAt_id x).add_const (1 : ℝ))
      simpa only [Function.comp_def, id_eq, mul_one] using hc
    exact h1.sub h2
  have hbound : ∀ x ∈ Icc a (a + 1), |f' x - f' (x + 1)| ≤ M := fun x hx =>
    abs_diff1_le (fun y hy => hf' y ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
      (fun y hy => hb y ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
  have hres := abs_diff1_le hg hbound
  have heq : f a - f (a + 1) - (f (a + 1) - f (a + 1 + 1)) = f a - 2 * f (a + 1) + f (a + 2) := by ring
  rwa [heq] at hres

/-- Third-difference MVT bound. -/
lemma abs_diff3_le {f f' f'' f''' : ℝ → ℝ} {a M : ℝ}
    (hf : ∀ x ∈ Icc a (a + 3), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Icc a (a + 3), HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Icc a (a + 3), HasDerivAt f'' (f''' x) x)
    (hb : ∀ x ∈ Icc a (a + 3), |f''' x| ≤ M) :
    |f a - 3 * f (a + 1) + 3 * f (a + 2) - f (a + 3)| ≤ M := by
  have h2d : ∀ x ∈ Icc a (a + 1),
      HasDerivAt (fun s => f s - 2 * f (s + 1) + f (s + 2))
        (f' x - 2 * f' (x + 1) + f' (x + 2)) x := fun x hx => by
    have h0 := hf x ⟨hx.1, by linarith [hx.2]⟩
    have h1 : HasDerivAt (fun s => 2 * f (s + 1)) (2 * f' (x + 1)) x :=
      ((hf (x + 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp_add_const x (1 : ℝ)).const_mul 2
    have h2 : HasDerivAt (fun s => f (s + 2)) (f' (x + 2)) x :=
      (hf (x + 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp_add_const x (2 : ℝ)
    exact (h0.sub h1).add h2
  have hb2 : ∀ x ∈ Icc a (a + 1), |f' x - 2 * f' (x + 1) + f' (x + 2)| ≤ M := fun x hx =>
    abs_diff2_le
      (fun y hy => hf' y ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
      (fun y hy => hf'' y ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
      (fun y hy => hb y ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩)
  have hres := abs_diff1_le h2d hb2
  have heq : (f a - 2 * f (a + 1) + f (a + 2)) - (f (a + 1) - 2 * f (a + 1 + 1) + f (a + 1 + 2)) =
      f a - 3 * f (a + 1) + 3 * f (a + 2) - f (a + 3) := by ring_nf
  rwa [heq] at hres

/-! ## Section 2: Gaussian Derivative Bounds and Unified Non-Integer Asymptotics -/

def g0 (a x : ℝ) : ℝ := Real.exp (-a * x ^ 2)
def g1 (a x : ℝ) : ℝ := x * Real.exp (-a * x ^ 2)
def g2 (a x : ℝ) : ℝ := x ^ 2 * Real.exp (-a * x ^ 2)

lemma g0_eq_gaussW (m β : ℝ) (k : ℕ) :
    g0 (2 * Real.pi ^ 2 * m / β) (k : ℝ) = gaussW m β (k : ℤ) := by
  unfold g0 gaussW; push_cast; ring_nf

lemma hasDerivAt_g0 (a x : ℝ) :
    HasDerivAt (g0 a) ((-2 * a * x) * Real.exp (-a * x ^ 2)) x := by
  have h1 : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-2 * a * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (-a)).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by ring)

lemma hasDerivAt_g0_d1 (a x : ℝ) :
    HasDerivAt (fun s => (-2 * a * s) * Real.exp (-a * s ^ 2))
      ((-2 * a + 4 * a ^ 2 * x ^ 2) * Real.exp (-a * x ^ 2)) x := by
  have h1 : HasDerivAt (fun s : ℝ => -2 * a * s) (-2 * a) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * a)
  exact (h1.mul (hasDerivAt_g0 a x)).congr_deriv (by unfold g0; ring)

lemma hasDerivAt_g0_d2 (a x : ℝ) :
    HasDerivAt (fun s => (-2 * a + 4 * a ^ 2 * s ^ 2) * Real.exp (-a * s ^ 2))
      ((12 * a ^ 2 * x - 8 * a ^ 3 * x ^ 3) * Real.exp (-a * x ^ 2)) x := by
  have h1 : HasDerivAt (fun s : ℝ => -2 * a + 4 * a ^ 2 * s ^ 2) (8 * a ^ 2 * x) x :=
    (((hasDerivAt_pow 2 x).const_mul (4 * a ^ 2)).const_add (-2 * a)).congr_deriv (by ring)
  exact (h1.mul (hasDerivAt_g0 a x)).congr_deriv (by unfold g0; ring)

lemma hasDerivAt_g1 (a x : ℝ) :
    HasDerivAt (g1 a) ((1 - 2 * a * x ^ 2) * Real.exp (-a * x ^ 2)) x :=
  ((hasDerivAt_id x).mul (hasDerivAt_g0 a x)).congr_deriv (by unfold g0; simp; ring)

lemma hasDerivAt_g1_d1 (a x : ℝ) :
    HasDerivAt (fun s => (1 - 2 * a * s ^ 2) * Real.exp (-a * s ^ 2))
      ((-6 * a * x + 4 * a ^ 2 * x ^ 3) * Real.exp (-a * x ^ 2)) x := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * a * s ^ 2) (-4 * a * x) x :=
    (((hasDerivAt_pow 2 x).const_mul (2 * a)).const_sub 1).congr_deriv (by ring)
  exact (h1.mul (hasDerivAt_g0 a x)).congr_deriv (by unfold g0; ring)

lemma hasDerivAt_g2 (a x : ℝ) :
    HasDerivAt (g2 a) ((2 * x - 2 * a * x ^ 3) * Real.exp (-a * x ^ 2)) x :=
  ((hasDerivAt_pow 2 x).mul (hasDerivAt_g0 a x)).congr_deriv (by unfold g0; ring)

lemma hasDerivAt_g2_d1 (a x : ℝ) :
    HasDerivAt (fun s => (2 * s - 2 * a * s ^ 3) * Real.exp (-a * s ^ 2))
      ((2 - 10 * a * x ^ 2 + 4 * a ^ 2 * x ^ 4) * Real.exp (-a * x ^ 2)) x := by
  have h1 : HasDerivAt (fun s : ℝ => 2 * s - 2 * a * s ^ 3) (2 - 6 * a * x ^ 2) x :=
    (((hasDerivAt_id x).const_mul 2).sub ((hasDerivAt_pow 3 x).const_mul (2 * a))).congr_deriv
      (by simp; ring)
  exact (h1.mul (hasDerivAt_g0 a x)).congr_deriv (by unfold g0; ring)

lemma exp_neg_sq_le_one {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : Real.exp (-a * x ^ 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])

/-- Double Abel remainder bound for `g0` when `sin(π t) ≠ 0` and `a ≥ 0`. -/
lemma g0_abel_rem_bound (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    |∑ k ∈ Finset.range N, (g0 a k - g0 a (k + 1 : ℕ)) * dirichletK t (k : ℤ)| ≤
      (1 / (2 * Real.sin (Real.pi * t) ^ 2)) *
        (2 * a * ((N : ℝ) + 1) + 2 * a + (N : ℝ) * (2 * a + 4 * a ^ 2 * ((N : ℝ) + 2) ^ 2)) := by
  set C := 1 / (2 * Real.sin (Real.pi * t) ^ 2)
  have hC : 0 ≤ C := by positivity
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, abs_zero, Nat.cast_zero, zero_mul, add_zero]
    positivity
  | succ m =>
    have hab := abel_sum_range (fun k => g0 a k - g0 a ((k + 1 : ℕ) : ℝ))
      (fun k => dirichletK t (k : ℤ)) (fejerQ t) (fun k => fejerQ_step t ht k) m
    rw [hab]
    have hdiff1 : ∀ k ≤ m, |g0 a k - g0 a ((k + 1 : ℕ) : ℝ)| ≤ 2 * a * ((k : ℝ) + 1) := fun k _ => by
      have h := abs_diff1_le (a := (k : ℝ)) (M := 2 * a * ((k : ℝ) + 1))
        (fun x _ => hasDerivAt_g0 a x) (fun x hx => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
            abs_of_nonneg ha, abs_of_nonneg (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k])]
          have he := exp_neg_sq_le_one ha x
          have hxle : 2 * a * x ≤ 2 * a * ((k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hx.2 (by positivity)
          calc 2 * a * x * Real.exp (-a * x ^ 2)
              ≤ (2 * a * ((k : ℝ) + 1)) * 1 :=
                mul_le_mul hxle he (Real.exp_pos _).le (by positivity)
            _ = 2 * a * ((k : ℝ) + 1) := mul_one _)
      simpa [Nat.cast_add] using h
    have hdiff2 : ∀ k < m,
        |(g0 a k - g0 a ((k + 1 : ℕ) : ℝ)) - (g0 a ((k + 1 : ℕ) : ℝ) - g0 a ((k + 2 : ℕ) : ℝ))| ≤
          2 * a + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 := fun k hk => by
      have h := abs_diff2_le (a := (k : ℝ))
        (M := 2 * a + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 2)
        (fun x _ => hasDerivAt_g0 a x) (fun x _ => hasDerivAt_g0_d1 a x) (fun x hx => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have he := exp_neg_sq_le_one ha x
          have hx0 : 0 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
          have hxm : x ≤ ((m + 1 : ℕ) : ℝ) + 2 := by
            have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.le
            push_cast; linarith [hx.2]
          have hsq : x ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + 2) ^ 2 := pow_le_pow_left₀ hx0 hxm 2
          have habs : |-2 * a + 4 * a ^ 2 * x ^ 2| ≤ 2 * a + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 := by
            calc |-2 * a + 4 * a ^ 2 * x ^ 2| ≤ |-2 * a| + |4 * a ^ 2 * x ^ 2| := abs_add_le _ _
              _ = 2 * a + 4 * a ^ 2 * x ^ 2 := by
                  rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg ha,
                    abs_of_nonneg (by positivity)]
              _ ≤ 2 * a + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg a]
          calc |-2 * a + 4 * a ^ 2 * x ^ 2| * Real.exp (-a * x ^ 2)
              ≤ (2 * a + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 2) * 1 :=
                mul_le_mul habs he (Real.exp_pos _).le (by positivity)
            _ = _ := mul_one _)
      have heq : (g0 a k - g0 a ((k + 1 : ℕ) : ℝ)) - (g0 a ((k + 1 : ℕ) : ℝ) - g0 a ((k + 2 : ℕ) : ℝ)) =
          g0 a (k : ℝ) - 2 * g0 a ((k : ℝ) + 1) + g0 a ((k : ℝ) + 2) := by push_cast; ring
      rw [heq]; exact h
    have ht1 : |(g0 a m - g0 a ((m + 1 : ℕ) : ℝ)) * fejerQ t (m : ℤ)| ≤
        C * (2 * a * (((m + 1 : ℕ) : ℝ) + 1)) := by
      rw [abs_mul, mul_comm C]
      have h1 : |g0 a m - g0 a ((m + 1 : ℕ) : ℝ)| ≤ 2 * a * (((m + 1 : ℕ) : ℝ) + 1) :=
        (hdiff1 m le_rfl).trans (by push_cast; nlinarith)
      exact mul_le_mul h1 (abs_fejerQ_le t _) (abs_nonneg _) (by positivity)
    have ht0 : |(g0 a ((0 : ℕ) : ℝ) - g0 a ((0 + 1 : ℕ) : ℝ)) * fejerQ t (-1)| ≤ C * (2 * a) := by
      rw [abs_mul, mul_comm C]
      have h0 := hdiff1 0 (Nat.zero_le m)
      simp only [Nat.cast_zero, zero_add, mul_one] at h0
      exact mul_le_mul h0 (abs_fejerQ_le t _) (abs_nonneg _) (by positivity)
    have hts : |∑ k ∈ Finset.range m,
          ((g0 a k - g0 a ((k + 1 : ℕ) : ℝ)) - (g0 a ((k + 1 : ℕ) : ℝ) - g0 a ((k + 1 + 1 : ℕ) : ℝ))) *
            fejerQ t (k : ℤ)| ≤
        C * (((m + 1 : ℕ) : ℝ) * (2 * a + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 2)) := by
      calc _ ≤ ∑ k ∈ Finset.range m,
              |((g0 a k - g0 a ((k + 1 : ℕ) : ℝ)) -
                (g0 a ((k + 1 : ℕ) : ℝ) - g0 a ((k + 1 + 1 : ℕ) : ℝ))) * fejerQ t (k : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range m, (2 * a + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 2) * C := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul]
            exact mul_le_mul (hdiff2 k (Finset.mem_range.mp hk)) (abs_fejerQ_le t _)
              (abs_nonneg _) (by positivity)
        _ = C * ((m : ℝ) * (2 * a + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)) hC
    calc _ ≤ |(g0 a m - g0 a ((m + 1 : ℕ) : ℝ)) * fejerQ t (m : ℤ) -
              (g0 a ((0 : ℕ) : ℝ) - g0 a ((0 + 1 : ℕ) : ℝ)) * fejerQ t (-1)| +
            |∑ k ∈ Finset.range m,
              ((g0 a k - g0 a ((k + 1 : ℕ) : ℝ)) -
                (g0 a ((k + 1 : ℕ) : ℝ) - g0 a ((k + 1 + 1 : ℕ) : ℝ))) * fejerQ t (k : ℤ)| :=
          abs_add_le _ _
      _ ≤ |(g0 a m - g0 a ((m + 1 : ℕ) : ℝ)) * fejerQ t (m : ℤ)| +
          |(g0 a ((0 : ℕ) : ℝ) - g0 a ((0 + 1 : ℕ) : ℝ)) * fejerQ t (-1)| +
          |∑ k ∈ Finset.range m,
            ((g0 a k - g0 a ((k + 1 : ℕ) : ℝ)) -
              (g0 a ((k + 1 : ℕ) : ℝ) - g0 a ((k + 1 + 1 : ℕ) : ℝ))) * fejerQ t (k : ℤ)| := by
          linarith [abs_sub ((g0 a m - g0 a ((m + 1 : ℕ) : ℝ)) * fejerQ t (m : ℤ))
            ((g0 a ((0 : ℕ) : ℝ) - g0 a ((0 + 1 : ℕ) : ℝ)) * fejerQ t (-1))]
      _ ≤ _ := by linarith

/-- Double Abel remainder bound for `g2` when `sin(π t) ≠ 0` and `a ≥ 0`. -/
lemma g2_abel_rem_bound (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    |∑ k ∈ Finset.range N, (g2 a k - g2 a ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ)| ≤
      (1 / (2 * Real.sin (Real.pi * t) ^ 2)) *
        ((2 * ((N : ℝ) + 1) + 2 * a * ((N : ℝ) + 1) ^ 3) + (2 + 2 * a) +
          (N : ℝ) * (2 + 10 * a * ((N : ℝ) + 2) ^ 2 + 4 * a ^ 2 * ((N : ℝ) + 2) ^ 4)) := by
  set C := 1 / (2 * Real.sin (Real.pi * t) ^ 2)
  have hC : 0 ≤ C := by positivity
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, abs_zero, Nat.cast_zero, zero_mul, add_zero]
    positivity
  | succ m =>
    have hab := abel_sum_range (fun k => g2 a k - g2 a ((k + 1 : ℕ) : ℝ))
      (fun k => dirichletK t (k : ℤ)) (fejerQ t) (fun k => fejerQ_step t ht k) m
    rw [hab]
    have hdiff1 : ∀ k ≤ m, |g2 a k - g2 a ((k + 1 : ℕ) : ℝ)| ≤
        2 * ((k : ℝ) + 1) + 2 * a * ((k : ℝ) + 1) ^ 3 := fun k _ => by
      have h := abs_diff1_le (a := (k : ℝ))
        (M := 2 * ((k : ℝ) + 1) + 2 * a * ((k : ℝ) + 1) ^ 3)
        (fun x _ => hasDerivAt_g2 a x) (fun x hx => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have he := exp_neg_sq_le_one ha x
          have hx0 : 0 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
          have hpow : x ^ 3 ≤ ((k : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hx0 hx.2 3
          have habs : |2 * x - 2 * a * x ^ 3| ≤ 2 * ((k : ℝ) + 1) + 2 * a * ((k : ℝ) + 1) ^ 3 := by
            calc |2 * x - 2 * a * x ^ 3| ≤ |2 * x| + |2 * a * x ^ 3| := abs_sub _ _
              _ = 2 * x + 2 * a * x ^ 3 := by
                  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
              _ ≤ 2 * ((k : ℝ) + 1) + 2 * a * ((k : ℝ) + 1) ^ 3 := by nlinarith [hx.2]
          calc |2 * x - 2 * a * x ^ 3| * Real.exp (-a * x ^ 2)
              ≤ (2 * ((k : ℝ) + 1) + 2 * a * ((k : ℝ) + 1) ^ 3) * 1 :=
                mul_le_mul habs he (Real.exp_pos _).le (by positivity)
            _ = _ := mul_one _)
      simpa [Nat.cast_add] using h
    have hdiff2 : ∀ k < m,
        |(g2 a k - g2 a ((k + 1 : ℕ) : ℝ)) - (g2 a ((k + 1 : ℕ) : ℝ) - g2 a ((k + 2 : ℕ) : ℝ))| ≤
          2 + 10 * a * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 4 := fun k hk => by
      have h := abs_diff2_le (a := (k : ℝ))
        (M := 2 + 10 * a * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 4)
        (fun x _ => hasDerivAt_g2 a x) (fun x _ => hasDerivAt_g2_d1 a x) (fun x hx => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have he := exp_neg_sq_le_one ha x
          have hx0 : 0 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
          have hxm : x ≤ ((m + 1 : ℕ) : ℝ) + 2 := by
            have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.le
            push_cast; linarith [hx.2]
          have hsq : x ^ 2 ≤ (((m + 1 : ℕ) : ℝ) + 2) ^ 2 := pow_le_pow_left₀ hx0 hxm 2
          have h4 : x ^ 4 ≤ (((m + 1 : ℕ) : ℝ) + 2) ^ 4 := pow_le_pow_left₀ hx0 hxm 4
          have habs : |2 - 10 * a * x ^ 2 + 4 * a ^ 2 * x ^ 4| ≤
              2 + 10 * a * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 + 4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 4 := by
            calc |2 - 10 * a * x ^ 2 + 4 * a ^ 2 * x ^ 4|
                ≤ |2 - 10 * a * x ^ 2| + |4 * a ^ 2 * x ^ 4| := abs_add_le _ _
              _ ≤ |2| + |10 * a * x ^ 2| + |4 * a ^ 2 * x ^ 4| := by
                  linarith [abs_sub (2 : ℝ) (10 * a * x ^ 2)]
              _ = 2 + 10 * a * x ^ 2 + 4 * a ^ 2 * x ^ 4 := by
                  rw [abs_of_pos two_pos, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
              _ ≤ _ := by nlinarith [sq_nonneg a]
          calc |2 - 10 * a * x ^ 2 + 4 * a ^ 2 * x ^ 4| * Real.exp (-a * x ^ 2)
              ≤ (2 + 10 * a * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 +
                  4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 4) * 1 :=
                mul_le_mul habs he (Real.exp_pos _).le (by positivity)
            _ = _ := mul_one _)
      have heq : (g2 a k - g2 a ((k + 1 : ℕ) : ℝ)) - (g2 a ((k + 1 : ℕ) : ℝ) - g2 a ((k + 2 : ℕ) : ℝ)) =
          g2 a (k : ℝ) - 2 * g2 a ((k : ℝ) + 1) + g2 a ((k : ℝ) + 2) := by push_cast; ring
      rw [heq]; exact h
    have ht1 : |(g2 a m - g2 a ((m + 1 : ℕ) : ℝ)) * fejerQ t (m : ℤ)| ≤
        C * (2 * (((m + 1 : ℕ) : ℝ) + 1) + 2 * a * (((m + 1 : ℕ) : ℝ) + 1) ^ 3) := by
      rw [abs_mul, mul_comm C]
      have hpow : ((m : ℝ) + 1) ^ 3 ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3
      have h1 : |g2 a m - g2 a ((m + 1 : ℕ) : ℝ)| ≤
          2 * (((m + 1 : ℕ) : ℝ) + 1) + 2 * a * (((m + 1 : ℕ) : ℝ) + 1) ^ 3 :=
        (hdiff1 m le_rfl).trans (by push_cast at hpow ⊢; nlinarith)
      exact mul_le_mul h1 (abs_fejerQ_le t _) (abs_nonneg _) (by positivity)
    have ht0 : |(g2 a ((0 : ℕ) : ℝ) - g2 a ((0 + 1 : ℕ) : ℝ)) * fejerQ t (-1)| ≤ C * (2 + 2 * a) := by
      rw [abs_mul, mul_comm C]
      have h0 := hdiff1 0 (Nat.zero_le m)
      simp only [Nat.cast_zero, zero_add, mul_one, one_pow] at h0
      exact mul_le_mul h0 (abs_fejerQ_le t _) (abs_nonneg _) (by positivity)
    have hts : |∑ k ∈ Finset.range m,
          ((g2 a k - g2 a ((k + 1 : ℕ) : ℝ)) - (g2 a ((k + 1 : ℕ) : ℝ) - g2 a ((k + 1 + 1 : ℕ) : ℝ))) *
            fejerQ t (k : ℤ)| ≤
        C * (((m + 1 : ℕ) : ℝ) * (2 + 10 * a * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 +
          4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 4)) := by
      calc _ ≤ ∑ k ∈ Finset.range m,
              |((g2 a k - g2 a ((k + 1 : ℕ) : ℝ)) -
                (g2 a ((k + 1 : ℕ) : ℝ) - g2 a ((k + 1 + 1 : ℕ) : ℝ))) * fejerQ t (k : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range m, (2 + 10 * a * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 +
              4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 4) * C := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul]
            exact mul_le_mul (hdiff2 k (Finset.mem_range.mp hk)) (abs_fejerQ_le t _)
              (abs_nonneg _) (by positivity)
        _ = C * ((m : ℝ) * (2 + 10 * a * (((m + 1 : ℕ) : ℝ) + 2) ^ 2 +
              4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 4)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)) hC
    calc _ ≤ |(g2 a m - g2 a ((m + 1 : ℕ) : ℝ)) * fejerQ t (m : ℤ) -
              (g2 a ((0 : ℕ) : ℝ) - g2 a ((0 + 1 : ℕ) : ℝ)) * fejerQ t (-1)| +
            |∑ k ∈ Finset.range m,
              ((g2 a k - g2 a ((k + 1 : ℕ) : ℝ)) -
                (g2 a ((k + 1 : ℕ) : ℝ) - g2 a ((k + 1 + 1 : ℕ) : ℝ))) * fejerQ t (k : ℤ)| :=
          abs_add_le _ _
      _ ≤ |(g2 a m - g2 a ((m + 1 : ℕ) : ℝ)) * fejerQ t (m : ℤ)| +
          |(g2 a ((0 : ℕ) : ℝ) - g2 a ((0 + 1 : ℕ) : ℝ)) * fejerQ t (-1)| +
          |∑ k ∈ Finset.range m,
            ((g2 a k - g2 a ((k + 1 : ℕ) : ℝ)) -
              (g2 a ((k + 1 : ℕ) : ℝ) - g2 a ((k + 1 + 1 : ℕ) : ℝ))) * fejerQ t (k : ℤ)| := by
          linarith [abs_sub ((g2 a m - g2 a ((m + 1 : ℕ) : ℝ)) * fejerQ t (m : ℤ))
            ((g2 a ((0 : ℕ) : ℝ) - g2 a ((0 + 1 : ℕ) : ℝ)) * fejerQ t (-1))]
      _ ≤ _ := by linarith

/-- Double Abel remainder bound for `g1` when `sin(π t) ≠ 0` and `a ≥ 0`. -/
lemma g1_sin_abel_rem_bound (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    |∑ k ∈ Finset.range N, g1 a ((k + 1 : ℕ) : ℝ) * Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) -
      g1 a N * sinKernelB t (N : ℤ)| ≤
      1 / (2 * |Real.sin (Real.pi * t)|) +
      (1 / (4 * Real.sin (Real.pi * t) ^ 2)) *
        ((1 + 2 * a * ((N : ℝ) + 1) ^ 2) + (1 + 2 * a * 4) +
          (N : ℝ) * (6 * a * ((N : ℝ) + 2) + 4 * a ^ 2 * ((N : ℝ) + 2) ^ 3)) := by
  set C1 := 1 / (2 * |Real.sin (Real.pi * t)|)
  set C2 := 1 / (4 * Real.sin (Real.pi * t) ^ 2)
  have hC1 : 0 ≤ C1 := by positivity
  have hC2 : 0 ≤ C2 := by positivity
  cases N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, g1, Nat.cast_zero, zero_mul, sub_zero,
      abs_zero, add_zero]
    positivity
  | succ m =>
    rw [odd_sin_abel1 t ht (fun k => g1 a (k : ℝ)) (m + 1)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hsub : g1 a ((m + 1 : ℕ) : ℝ) * sinKernelB t ((m + 1 : ℕ) : ℤ) -
        g1 a ((1 : ℕ) : ℝ) * sinKernelB t 0 +
        (∑ k ∈ Finset.range m, (g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)) *
          sinKernelB t ((k + 1 : ℕ) : ℤ)) -
        g1 a ((m + 1 : ℕ) : ℝ) * sinKernelB t ((m + 1 : ℕ) : ℤ) =
        -(g1 a 1 * sinKernelB t 0) +
          ∑ k ∈ Finset.range m, (g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)) *
            sinKernelB t ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub]
    have hfirst : |-(g1 a 1 * sinKernelB t 0)| ≤ C1 := by
      rw [abs_neg, abs_mul]
      have hg1 : |g1 a 1| ≤ 1 := by
        unfold g1; rw [abs_mul, abs_one, one_mul, abs_of_pos (Real.exp_pos _)]
        exact exp_neg_sq_le_one ha 1
      have hB0 : |sinKernelB t 0| ≤ C1 := by
        unfold sinKernelB
        rw [abs_div, abs_neg, abs_mul, abs_two]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
      calc |g1 a 1| * |sinKernelB t 0| ≤ 1 * C1 := mul_le_mul hg1 hB0 (abs_nonneg _) zero_le_one
        _ = C1 := one_mul C1
    have hrem : |∑ k ∈ Finset.range m, (g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)) *
          sinKernelB t ((k + 1 : ℕ) : ℤ)| ≤
        C2 * ((1 + 2 * a * (((m + 1 : ℕ) : ℝ) + 1) ^ 2) + (1 + 2 * a * 4) +
          ((m + 1 : ℕ) : ℝ) * (6 * a * (((m + 1 : ℕ) : ℝ) + 2) +
            4 * a ^ 2 * (((m + 1 : ℕ) : ℝ) + 2) ^ 3)) := by
      cases m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
        positivity
      | succ r =>
        have hab := abel_sum_range (fun k => g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ))
          (fun k => sinKernelB t ((k + 1 : ℕ) : ℤ))
          (fun z => sinKernelR t (z + 1)) (fun k => by
            have hs := sinKernelR_step t ht ((k + 1 : ℕ) : ℤ)
            push_cast at hs ⊢
            rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring] at hs
            rw [show (k : ℤ) - 1 + 1 = (k : ℤ) by ring]
            exact hs) r
        rw [hab]
        have hdiff1 : ∀ k ≤ r, |g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)| ≤
            1 + 2 * a * ((k : ℝ) + 2) ^ 2 := fun k _ => by
          have h := abs_diff1_le (a := (k : ℝ) + 1) (M := 1 + 2 * a * ((k : ℝ) + 2) ^ 2)
            (fun x _ => hasDerivAt_g1 a x) (fun x hx => by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have he := exp_neg_sq_le_one ha x
              have hx0 : 0 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
              have hsq : x ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := pow_le_pow_left₀ hx0 (by linarith [hx.2]) 2
              have habs : |1 - 2 * a * x ^ 2| ≤ 1 + 2 * a * ((k : ℝ) + 2) ^ 2 := by
                calc |1 - 2 * a * x ^ 2| ≤ |1| + |2 * a * x ^ 2| := abs_sub _ _
                  _ = 1 + 2 * a * x ^ 2 := by rw [abs_one, abs_of_nonneg (by positivity)]
                  _ ≤ _ := by nlinarith
              calc |1 - 2 * a * x ^ 2| * Real.exp (-a * x ^ 2)
                  ≤ (1 + 2 * a * ((k : ℝ) + 2) ^ 2) * 1 :=
                    mul_le_mul habs he (Real.exp_pos _).le (by positivity)
                _ = _ := mul_one _)
          have heq : g1 a ((k : ℝ) + 1) - g1 a (((k : ℝ) + 1) + 1) =
              g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ) := by push_cast; ring_nf
          rwa [← heq]
        have hdiff2 : ∀ k < r,
            |(g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)) -
              (g1 a ((k + 2 : ℕ) : ℝ) - g1 a ((k + 3 : ℕ) : ℝ))| ≤
            6 * a * (((r + 2 : ℕ) : ℝ) + 2) + 4 * a ^ 2 * (((r + 2 : ℕ) : ℝ) + 2) ^ 3 := fun k hk => by
          have h := abs_diff2_le (a := (k : ℝ) + 1)
            (M := 6 * a * (((r + 2 : ℕ) : ℝ) + 2) + 4 * a ^ 2 * (((r + 2 : ℕ) : ℝ) + 2) ^ 3)
            (fun x _ => hasDerivAt_g1 a x) (fun x _ => hasDerivAt_g1_d1 a x)
            (fun x hx => by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              have he := exp_neg_sq_le_one ha x
              have hx0 : 0 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
              have hxm : x ≤ ((r + 2 : ℕ) : ℝ) + 2 := by
                have : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk.le
                push_cast; linarith [hx.2]
              have h3 : x ^ 3 ≤ (((r + 2 : ℕ) : ℝ) + 2) ^ 3 := pow_le_pow_left₀ hx0 hxm 3
              have habs : |-6 * a * x + 4 * a ^ 2 * x ^ 3| ≤
                  6 * a * (((r + 2 : ℕ) : ℝ) + 2) + 4 * a ^ 2 * (((r + 2 : ℕ) : ℝ) + 2) ^ 3 := by
                calc |-6 * a * x + 4 * a ^ 2 * x ^ 3|
                    ≤ |-6 * a * x| + |4 * a ^ 2 * x ^ 3| := abs_add_le _ _
                  _ = 6 * a * x + 4 * a ^ 2 * x ^ 3 := by
                      rw [show -6 * a * x = -(6 * a * x) by ring, abs_neg,
                        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
                  _ ≤ _ := by nlinarith [sq_nonneg a]
              calc |-6 * a * x + 4 * a ^ 2 * x ^ 3| * Real.exp (-a * x ^ 2)
                  ≤ (6 * a * (((r + 2 : ℕ) : ℝ) + 2) +
                      4 * a ^ 2 * (((r + 2 : ℕ) : ℝ) + 2) ^ 3) * 1 :=
                    mul_le_mul habs he (Real.exp_pos _).le (by positivity)
                _ = _ := mul_one _)
          have heq : (g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)) -
              (g1 a ((k + 2 : ℕ) : ℝ) - g1 a ((k + 3 : ℕ) : ℝ)) =
              g1 a ((k : ℝ) + 1) - 2 * g1 a (((k : ℝ) + 1) + 1) + g1 a (((k : ℝ) + 1) + 2) := by
            push_cast; ring_nf
          rw [heq]; exact h
        have ht1 : |(g1 a ((r + 1 : ℕ) : ℝ) - g1 a ((r + 2 : ℕ) : ℝ)) * sinKernelR t ((r : ℤ) + 1)| ≤
            C2 * (1 + 2 * a * (((r + 2 : ℕ) : ℝ) + 1) ^ 2) := by
          rw [abs_mul, mul_comm C2]
          have hsq : ((r : ℝ) + 2) ^ 2 ≤ (((r + 2 : ℕ) : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
          exact mul_le_mul ((hdiff1 r le_rfl).trans (by nlinarith)) (abs_sinKernelR_le t _)
            (abs_nonneg _) (by positivity)
        have ht0 : |(g1 a ((0 + 1 : ℕ) : ℝ) - g1 a ((0 + 2 : ℕ) : ℝ)) * sinKernelR t (-1 + 1)| ≤
            C2 * (1 + 2 * a * 4) := by
          rw [abs_mul, mul_comm C2]
          have h0 : |g1 a ((0 + 1 : ℕ) : ℝ) - g1 a ((0 + 2 : ℕ) : ℝ)| ≤ 1 + 2 * a * 4 := by
            have := hdiff1 0 (Nat.zero_le r)
            norm_num at this ⊢; linarith
          exact mul_le_mul h0 (abs_sinKernelR_le t _) (abs_nonneg _) (by positivity)
        have hts : |∑ k ∈ Finset.range r,
              ((g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)) -
                (g1 a ((k + 1 + 1 : ℕ) : ℝ) - g1 a ((k + 1 + 2 : ℕ) : ℝ))) *
                sinKernelR t ((k : ℤ) + 1)| ≤
            C2 * (((r + 2 : ℕ) : ℝ) * (6 * a * (((r + 2 : ℕ) : ℝ) + 2) +
              4 * a ^ 2 * (((r + 2 : ℕ) : ℝ) + 2) ^ 3)) := by
          calc _ ≤ ∑ k ∈ Finset.range r,
                  |((g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)) -
                    (g1 a ((k + 1 + 1 : ℕ) : ℝ) - g1 a ((k + 1 + 2 : ℕ) : ℝ))) *
                    sinKernelR t ((k : ℤ) + 1)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ Finset.range r, (6 * a * (((r + 2 : ℕ) : ℝ) + 2) +
                  4 * a ^ 2 * (((r + 2 : ℕ) : ℝ) + 2) ^ 3) * C2 := by
                refine Finset.sum_le_sum fun k hk => ?_
                rw [abs_mul]
                exact mul_le_mul (hdiff2 k (Finset.mem_range.mp hk)) (abs_sinKernelR_le t _)
                  (abs_nonneg _) (by positivity)
            _ = C2 * ((r : ℝ) * (6 * a * (((r + 2 : ℕ) : ℝ) + 2) +
                  4 * a ^ 2 * (((r + 2 : ℕ) : ℝ) + 2) ^ 3)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)) hC2
        have htri := abs_add_le
          ((g1 a ((r + 1 : ℕ) : ℝ) - g1 a ((r + 2 : ℕ) : ℝ)) * sinKernelR t ((r : ℤ) + 1) -
           (g1 a ((0 + 1 : ℕ) : ℝ) - g1 a ((0 + 2 : ℕ) : ℝ)) * sinKernelR t (-1 + 1))
          (∑ k ∈ Finset.range r,
            ((g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)) -
              (g1 a ((k + 1 + 1 : ℕ) : ℝ) - g1 a ((k + 1 + 2 : ℕ) : ℝ))) *
              sinKernelR t ((k : ℤ) + 1))
        have hsub2 := abs_sub
          ((g1 a ((r + 1 : ℕ) : ℝ) - g1 a ((r + 2 : ℕ) : ℝ)) * sinKernelR t ((r : ℤ) + 1))
          ((g1 a ((0 + 1 : ℕ) : ℝ) - g1 a ((0 + 2 : ℕ) : ℝ)) * sinKernelR t (-1 + 1))
        have hcast : ((r + 1 + 1 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) := rfl
        rw [hcast]
        linarith
    calc _ ≤ |-(g1 a 1 * sinKernelB t 0)| +
          |∑ k ∈ Finset.range m, (g1 a ((k + 1 : ℕ) : ℝ) - g1 a ((k + 2 : ℕ) : ℝ)) *
            sinKernelB t ((k + 1 : ℕ) : ℤ)| := abs_add_le _ _
      _ ≤ _ := by linarith

/-- **Leading `M₀^N` asymptotic at `m > 0`, `sin(πt) ≠ 0` and `N(β)/√β → lam ∈ [0, ∞)`.** -/
theorem moment0_asymp_nonint {m t lam : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam)) :
    Tendsto (fun β => cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t -
        ((dirichletK t (N β : ℤ) * Real.exp (-(2 * Real.pi ^ 2 * m) * ((N β : ℝ) / Real.sqrt β) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hbound_N : ∀ᶠ β in atTop, (N β : ℝ) ≤ (|lam| + 1) * Real.sqrt β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hN.eventually (Metric.ball_mem_nhds lam zero_lt_one)] with β hβ hball
    rw [Real.dist_eq] at hball
    have hle : (N β : ℝ) / Real.sqrt β ≤ |lam| + 1 := by
      have := (abs_lt.mp hball).2; linarith [le_abs_self lam]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hβ)).mp hle
  set α := 2 * Real.pi ^ 2 * m
  have hα : 0 < α := by positivity
  set C := 1 / (2 * Real.sin (Real.pi * t) ^ 2)
  set K := |lam| + 1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim_rhs : Tendsto (fun β : ℝ => C * (2 * (α / β) * (K * Real.sqrt β + 1) + 2 * (α / β) +
      (K * Real.sqrt β) * (2 * (α / β) + 4 * (α / β) ^ 2 * (K * Real.sqrt β + 2) ^ 2))) atTop (𝓝 0) := by
    have hinv_s : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have hinv_b : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun β : ℝ => 2 * α * K * (Real.sqrt β)⁻¹ + 4 * α * β⁻¹) atTop (𝓝 0) := by
      simpa using (hinv_s.const_mul (2 * α * K)).add (hinv_b.const_mul (4 * α))
    have h2 : Tendsto (fun β : ℝ => 2 * α * K * (Real.sqrt β)⁻¹ +
        4 * α ^ 2 * K * (K + 2 * (Real.sqrt β)⁻¹) ^ 2 * (Real.sqrt β)⁻¹) atTop (𝓝 0) := by
      have hsq : Tendsto (fun β : ℝ => (K + 2 * (Real.sqrt β)⁻¹) ^ 2) atTop (𝓝 (K ^ 2)) := by
        simpa using ((hinv_s.const_mul 2).const_add K).pow 2
      simpa using (hinv_s.const_mul (2 * α * K)).add ((hsq.const_mul (4 * α ^ 2 * K)).mul hinv_s)
    have htot := (h1.add h2).const_mul C
    rw [add_zero, mul_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    set s := Real.sqrt β
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hβeq : β = s ^ 2 := (Real.sq_sqrt hβ.le).symm
    rw [hβeq]; field_simp [hs]; ring
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_rhs
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbound_N] with β hβ hNle
  rw [cutoffMoment_s0_0_eq]
  have heq : gaussW m β 0 + ∑ k ∈ Finset.range (N β),
      gaussW m β ((k + 1 : ℕ) : ℤ) * (2 * Real.cos (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ))) =
      g0 (α / β) (N β) * dirichletK t (N β : ℤ) +
        ∑ k ∈ Finset.range (N β), (g0 (α / β) k - g0 (α / β) ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ) := by
    have ha := even_cos_abel1 t ht (fun k => g0 (α / β) (k : ℝ)) (N β)
    have h0 : g0 (α / β) ((0 : ℕ) : ℝ) = gaussW m β 0 := g0_eq_gaussW m β 0
    have h1 : ∀ k, g0 (α / β) ((k + 1 : ℕ) : ℝ) = gaussW m β ((k + 1 : ℕ) : ℤ) :=
      fun k => g0_eq_gaussW m β (k + 1)
    simpa only [h0, h1] using ha
  rw [heq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hexp : g0 (α / β) (N β) = Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) := by
    unfold g0; rw [div_pow, Real.sq_sqrt hβ.le]; congr 1; ring
  rw [hexp, show Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) * dirichletK t (N β : ℤ) +
      (∑ k ∈ Finset.range (N β), (g0 (α / β) k - g0 (α / β) ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ)) -
      dirichletK t (N β : ℤ) * Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) =
      ∑ k ∈ Finset.range (N β), (g0 (α / β) k - g0 (α / β) ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ) by ring]
  refine (g0_abel_rem_bound t ht (by positivity : 0 ≤ α / β) (N β)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : 2 * (α / β) * ((N β : ℝ) + 1) ≤ 2 * (α / β) * (K * Real.sqrt β + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : ((N β : ℝ) + 2) ^ 2 ≤ (K * Real.sqrt β + 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 : (N β : ℝ) * (2 * (α / β) + 4 * (α / β) ^ 2 * ((N β : ℝ) + 2) ^ 2) ≤
      (K * Real.sqrt β) * (2 * (α / β) + 4 * (α / β) ^ 2 * (K * Real.sqrt β + 2) ^ 2) :=
    mul_le_mul hNle (by nlinarith [sq_nonneg (α / β)]) (by positivity) (by positivity)
  linarith

/-- **Leading `M₂^N / β` asymptotic at `m > 0`, `sin(πt) ≠ 0` and `N(β)/√β → lam ∈ [0, ∞)`.** -/
theorem moment2_asymp_nonint {m t lam : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam)) :
    Tendsto (fun β => cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t / (β : ℂ) -
        ((dirichletK t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) ^ 2 *
          Real.exp (-(2 * Real.pi ^ 2 * m) * ((N β : ℝ) / Real.sqrt β) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hbound_N : ∀ᶠ β in atTop, (N β : ℝ) ≤ (|lam| + 1) * Real.sqrt β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hN.eventually (Metric.ball_mem_nhds lam zero_lt_one)] with β hβ hball
    rw [Real.dist_eq] at hball
    have hle : (N β : ℝ) / Real.sqrt β ≤ |lam| + 1 := by
      have := (abs_lt.mp hball).2; linarith [le_abs_self lam]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hβ)).mp hle
  set α := 2 * Real.pi ^ 2 * m
  have hα : 0 < α := by positivity
  set C := 1 / (2 * Real.sin (Real.pi * t) ^ 2)
  set K := |lam| + 1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim_rhs : Tendsto (fun β : ℝ => C * ((2 * (K * Real.sqrt β + 1) +
      2 * (α / β) * (K * Real.sqrt β + 1) ^ 3) + (2 + 2 * (α / β)) +
      (K * Real.sqrt β) * (2 + 10 * (α / β) * (K * Real.sqrt β + 2) ^ 2 +
        4 * (α / β) ^ 2 * (K * Real.sqrt β + 2) ^ 4)) / β) atTop (𝓝 0) := by
    have hinv_s : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have hinv_b : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hK1 : Tendsto (fun β : ℝ => K + (Real.sqrt β)⁻¹) atTop (𝓝 K) := by
      simpa using hinv_s.const_add K
    have hK2 : Tendsto (fun β : ℝ => K + 2 * (Real.sqrt β)⁻¹) atTop (𝓝 K) := by
      simpa using (hinv_s.const_mul 2).const_add K
    have hB : Tendsto (fun β : ℝ =>
        2 * (K + (Real.sqrt β)⁻¹) + 2 * α * (K + (Real.sqrt β)⁻¹) ^ 3 +
        (2 + 2 * α * β⁻¹) * (Real.sqrt β)⁻¹ +
        K * (2 + 10 * α * (K + 2 * (Real.sqrt β)⁻¹) ^ 2 +
          4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 4)) atTop
        (𝓝 (2 * K + 2 * α * K ^ 3 + (2 + 2 * α * 0) * 0 +
          K * (2 + 10 * α * K ^ 2 + 4 * α ^ 2 * K ^ 4))) :=
      (((hK1.const_mul 2).add ((hK1.pow 3).const_mul (2 * α))).add
        (((hinv_b.const_mul (2 * α)).const_add 2).mul hinv_s)).add
        ((((((hK2.pow 2).const_mul (10 * α)).const_add 2).add
          ((hK2.pow 4).const_mul (4 * α ^ 2)))).const_mul K)
    have htot := (hB.mul hinv_s).const_mul C
    rw [mul_zero, mul_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    set s := Real.sqrt β
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hβeq : β = s ^ 2 := (Real.sq_sqrt hβ.le).symm
    rw [hβeq]; field_simp [hs]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_rhs
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbound_N] with β hβ hNle
  rw [cutoffMoment_s0_2_eq]
  have heq : ∑ k ∈ Finset.range (N β), ((k + 1 : ℕ) : ℝ) ^ 2 * gaussW m β ((k + 1 : ℕ) : ℤ) *
      (2 * Real.cos (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ))) =
      g2 (α / β) (N β) * dirichletK t (N β : ℤ) +
        ∑ k ∈ Finset.range (N β), (g2 (α / β) k - g2 (α / β) ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ) := by
    have ha := even_cos_abel1 t ht (fun k => g2 (α / β) (k : ℝ)) (N β)
    have h0 : g2 (α / β) 0 = 0 := by simp [g2]
    rw [Nat.cast_zero, h0, zero_add] at ha
    convert ha using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold g2
    rw [show Real.exp (-(α / β) * ((k + 1 : ℕ) : ℝ) ^ 2) = gaussW m β ((k + 1 : ℕ) : ℤ) by
      have := g0_eq_gaussW m β (k + 1); unfold g0 at this; exact this]
  rw [heq, ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hexp : g2 (α / β) (N β) / β =
      ((N β : ℝ) / Real.sqrt β) ^ 2 * Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) := by
    unfold g2; rw [div_pow, Real.sq_sqrt hβ.le]
    rw [show -(α / β) * (N β : ℝ) ^ 2 = -α * ((N β : ℝ) ^ 2 / β) by ring]; ring
  rw [add_div, mul_div_right_comm, hexp,
    show ((N β : ℝ) / Real.sqrt β) ^ 2 * Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) *
        dirichletK t (N β : ℤ) +
      (∑ k ∈ Finset.range (N β), (g2 (α / β) k - g2 (α / β) ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ)) / β -
      dirichletK t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) ^ 2 *
        Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) =
      (∑ k ∈ Finset.range (N β), (g2 (α / β) k - g2 (α / β) ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ)) / β by ring,
    abs_div, abs_of_pos hβ]
  apply div_le_div_of_nonneg_right _ hβ.le
  refine (g2_abel_rem_bound t ht (by positivity : 0 ≤ α / β) (N β)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 : ((N β : ℝ) + 1) ^ 3 ≤ (K * Real.sqrt β + 1) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : ((N β : ℝ) + 2) ^ 2 ≤ (K * Real.sqrt β + 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h4 : ((N β : ℝ) + 2) ^ 4 ≤ (K * Real.sqrt β + 2) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h3 : (N β : ℝ) * (2 + 10 * (α / β) * ((N β : ℝ) + 2) ^ 2 +
        4 * (α / β) ^ 2 * ((N β : ℝ) + 2) ^ 4) ≤
      (K * Real.sqrt β) * (2 + 10 * (α / β) * (K * Real.sqrt β + 2) ^ 2 +
        4 * (α / β) ^ 2 * (K * Real.sqrt β + 2) ^ 4) :=
    mul_le_mul hNle (by gcongr) (by positivity) (by positivity)
  have hlin1 : 2 * ((N β : ℝ) + 1) + 2 * (α / β) * ((N β : ℝ) + 1) ^ 3 ≤
      2 * (K * Real.sqrt β + 1) + 2 * (α / β) * (K * Real.sqrt β + 1) ^ 3 := by
    have : 2 * (α / β) * ((N β : ℝ) + 1) ^ 3 ≤ 2 * (α / β) * (K * Real.sqrt β + 1) ^ 3 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  linarith

/-- **Leading `M₁^N / √β` asymptotic at `m > 0`, `sin(πt) ≠ 0` and `N(β)/√β → lam ∈ [0, ∞)`.** -/
theorem moment1_asymp_nonint {m t lam : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam)) :
    Tendsto (fun β => cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t /
          (Real.sqrt β : ℂ) -
        Complex.I * ((2 * sinKernelB t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) *
          Real.exp (-(2 * Real.pi ^ 2 * m) * ((N β : ℝ) / Real.sqrt β) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hbound_N : ∀ᶠ β in atTop, (N β : ℝ) ≤ (|lam| + 1) * Real.sqrt β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hN.eventually (Metric.ball_mem_nhds lam zero_lt_one)] with β hβ hball
    rw [Real.dist_eq] at hball
    have hle : (N β : ℝ) / Real.sqrt β ≤ |lam| + 1 := by
      have := (abs_lt.mp hball).2; linarith [le_abs_self lam]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hβ)).mp hle
  set α := 2 * Real.pi ^ 2 * m
  have hα : 0 < α := by positivity
  set C1 := 1 / (2 * |Real.sin (Real.pi * t)|)
  set C2 := 1 / (4 * Real.sin (Real.pi * t) ^ 2)
  set K := |lam| + 1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim_rhs : Tendsto (fun β : ℝ => 2 * (C1 + C2 * ((1 + 2 * (α / β) * (K * Real.sqrt β + 1) ^ 2) +
      (1 + 2 * (α / β) * 4) + (K * Real.sqrt β) * (6 * (α / β) * (K * Real.sqrt β + 2) +
        4 * (α / β) ^ 2 * (K * Real.sqrt β + 2) ^ 3))) / Real.sqrt β) atTop (𝓝 0) := by
    have hinv_s : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have hinv_b : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hK1 : Tendsto (fun β : ℝ => K + (Real.sqrt β)⁻¹) atTop (𝓝 K) := by
      simpa using hinv_s.const_add K
    have hK2 : Tendsto (fun β : ℝ => K + 2 * (Real.sqrt β)⁻¹) atTop (𝓝 K) := by
      simpa using (hinv_s.const_mul 2).const_add K
    have hinner : Tendsto (fun β : ℝ =>
        2 * (C1 + C2 * ((1 + 2 * α * (K + (Real.sqrt β)⁻¹) ^ 2) + (1 + 8 * α * β⁻¹) +
          K * (6 * α * (K + 2 * (Real.sqrt β)⁻¹) + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 3))))
        atTop (𝓝 (2 * (C1 + C2 * ((1 + 2 * α * K ^ 2) + (1 + 8 * α * 0) +
          K * (6 * α * K + 4 * α ^ 2 * K ^ 3))))) := by
      refine (((((((hK1.pow 2).const_mul (2 * α)).const_add 1).add
        ((hinv_b.const_mul (8 * α)).const_add 1)).add
        (((hK2.const_mul (6 * α)).add ((hK2.pow 3).const_mul (4 * α ^ 2))).const_mul K)).const_mul C2).const_add C1).const_mul 2
    have htot := hinner.mul hinv_s
    rw [mul_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    set s := Real.sqrt β
    have hs : s ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    have hβeq : β = s ^ 2 := (Real.sq_sqrt hβ.le).symm
    rw [hβeq]; field_simp [hs]; ring
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_rhs
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbound_N] with β hβ hNle
  rw [cutoffMoment_s0_1_eq]
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have hsum_eq : ∑ k ∈ Finset.range (N β), ((k + 1 : ℕ) : ℝ) * gaussW m β ((k + 1 : ℕ) : ℤ) *
      Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range (N β), g1 (α / β) ((k + 1 : ℕ) : ℝ) *
        Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold g1
    rw [show Real.exp (-(α / β) * ((k + 1 : ℕ) : ℝ) ^ 2) = gaussW m β ((k + 1 : ℕ) : ℤ) by
      have := g0_eq_gaussW m β (k + 1); unfold g0 at this; exact this]
  rw [hsum_eq, mul_div_assoc, ← Complex.ofReal_div, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hlead : 2 * sinKernelB t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) *
      Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) =
      2 * (g1 (α / β) (N β) * sinKernelB t (N β : ℤ)) / Real.sqrt β := by
    unfold g1
    rw [div_pow, Real.sq_sqrt hβ.le,
      show -(α / β) * (N β : ℝ) ^ 2 = -α * ((N β : ℝ) ^ 2 / β) by ring]; ring
  rw [hlead, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hs_pos]
  apply div_le_div_of_nonneg_right _ hs_pos.le
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine (g1_sin_abel_rem_bound t ht (by positivity : 0 ≤ α / β) (N β)).trans ?_
  have h1 : ((N β : ℝ) + 1) ^ 2 ≤ (K * Real.sqrt β + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 : ((N β : ℝ) + 2) ^ 3 ≤ (K * Real.sqrt β + 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hm : (N β : ℝ) * (6 * (α / β) * ((N β : ℝ) + 2) + 4 * (α / β) ^ 2 * ((N β : ℝ) + 2) ^ 3) ≤
      (K * Real.sqrt β) * (6 * (α / β) * (K * Real.sqrt β + 2) +
        4 * (α / β) ^ 2 * (K * Real.sqrt β + 2) ^ 3) :=
    mul_le_mul hNle (by gcongr) (by positivity) (by positivity)
  have hlin1 : 1 + 2 * (α / β) * ((N β : ℝ) + 1) ^ 2 ≤ 1 + 2 * (α / β) * (K * Real.sqrt β + 1) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (α / β)); linarith
  have hC2 : 0 ≤ C2 := by positivity
  nlinarith

/-- For `m > 0`, `sin(πt) ≠ 0` and a finite limit of `N/√β`, an eventual bound
`|sin(πt(2N+1))| ≥ δ > 0` gives an eventual positive lower bound on `‖M₀^N‖`. -/
lemma moment0_norm_ge_of_sin_ge {m t lam δ : ℝ} (hm : 0 < m)
    (ht : Real.sin (Real.pi * t) ≠ 0) (hδ : 0 < δ)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam))
    (hsin : ∀ᶠ β in atTop, δ ≤ |Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))|) :
    ∃ c0 : ℝ, 0 < c0 ∧
      ∀ᶠ β in atTop, c0 ≤ ‖cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ := by
  set α := 2 * Real.pi ^ 2 * m
  have hM0 := moment0_asymp_nonint hm ht N hN
  have hE_lim : Tendsto (fun β => Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2)) atTop
      (𝓝 (Real.exp (-α * lam ^ 2))) :=
    ((show Continuous (fun u : ℝ => Real.exp (-α * u ^ 2)) by fun_prop).tendsto lam).comp hN
  have hE_pos : 0 < Real.exp (-α * lam ^ 2) := Real.exp_pos _
  have hs_pos : 0 < |Real.sin (Real.pi * t)| := abs_pos.mpr ht
  refine ⟨δ / |Real.sin (Real.pi * t)| * Real.exp (-α * lam ^ 2) / 4, by positivity, ?_⟩
  set c0 := δ / |Real.sin (Real.pi * t)| * Real.exp (-α * lam ^ 2) / 4
  filter_upwards [hsin,
    hE_lim.eventually (lt_mem_nhds (half_lt_self hE_pos)),
    (tendsto_zero_iff_norm_tendsto_zero.mp hM0).eventually (gt_mem_nhds (by positivity : 0 < c0))]
    with β hβs hE hdiff
  have hD : δ / |Real.sin (Real.pi * t)| ≤ |dirichletK t (N β : ℤ)| := by
    unfold dirichletK; rw [abs_div]; exact div_le_div_of_nonneg_right hβs hs_pos.le
  have hlead : 2 * c0 ≤ ‖((dirichletK t (N β : ℤ) *
      Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := mul_le_mul hD hE.le (by positivity) (abs_nonneg _)
    dsimp only [c0]; linarith
  have htri := norm_sub_norm_le ((dirichletK t (N β : ℤ) *
      Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) : ℝ) : ℂ)
    (cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t)
  rw [norm_sub_rev] at htri
  linarith

/-- **Unified bounded-away-from-zero joint asymptotic (`sin(πt) ≠ 0`, `N(β)/√β → lam ∈ [0, ∞)`):**
For `m > 0`, if `|sin(πt(2N(β)+1))| ≥ δ > 0` eventually, `M₀^N` is eventually nonzero and
`cutoffVar (sectorWindow (N β)) m 0 t β - (lam² / sin²(πt(2N(β)+1)) : ℂ) → 0`. -/
theorem joint_nonint_bounded_away_asymp {m t lam δ : ℝ} (hm : 0 < m)
    (ht : Real.sin (Real.pi * t) ≠ 0) (hδ : 0 < δ)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam))
    (hsin : ∀ᶠ β in atTop, δ ≤ |Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))|) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t ≠ 0) ∧
    Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 t β -
        ((lam ^ 2 / Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1)) ^ 2 : ℝ) : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨c0, hc0, hM0_ge⟩ := moment0_norm_ge_of_sin_ge hm ht hδ N hN hsin
  have hM0_ne : ∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t ≠ 0 :=
    hM0_ge.mono fun β hβ hz => by rw [hz, norm_zero] at hβ; linarith
  refine ⟨hM0_ne, ?_⟩
  set α := 2 * Real.pi ^ 2 * m
  set E : ℝ → ℝ := fun β => Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2)
  set M0 : ℝ → ℂ := fun β => cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t
  set M1 : ℝ → ℂ := fun β => cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t
  set M2 : ℝ → ℂ := fun β => cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t
  have hM0 := moment0_asymp_nonint hm ht N hN
  have hM1 := moment1_asymp_nonint hm ht N hN
  have hM2 := moment2_asymp_nonint hm ht N hN
  have hN2 : Tendsto (fun β => (((N β : ℝ) / Real.sqrt β) ^ 2 : ℂ)) atTop (𝓝 ((lam ^ 2 : ℝ) : ℂ)) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (lam ^ 2)).comp (hN.pow 2)
  have hratio2 : Tendsto (fun β => M2 β / ((β : ℂ) * M0 β) - ((lam ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hstep : Tendsto (fun β => M2 β / ((β : ℂ) * M0 β) - (((N β : ℝ) / Real.sqrt β) ^ 2 : ℂ))
        atTop (𝓝 0) := by
      have hnum : Tendsto (fun β =>
          (M2 β / (β : ℂ) - ((dirichletK t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) ^ 2 * E β : ℝ) : ℂ)) -
          (((N β : ℝ) / Real.sqrt β) ^ 2 : ℂ) *
            (M0 β - ((dirichletK t (N β : ℤ) * E β : ℝ) : ℂ))) atTop (𝓝 0) := by
        have h := hM2.sub (hN2.mul hM0)
        rw [mul_zero, sub_zero] at h
        exact h
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdiv : Tendsto (fun β =>
          ‖(M2 β / (β : ℂ) - ((dirichletK t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) ^ 2 * E β : ℝ) : ℂ)) -
          (((N β : ℝ) / Real.sqrt β) ^ 2 : ℂ) *
            (M0 β - ((dirichletK t (N β : ℤ) * E β : ℝ) : ℂ))‖ / c0) atTop (𝓝 0) := by
        have h := (tendsto_zero_iff_norm_tendsto_zero.mp hnum).div_const c0
        rw [zero_div] at h; exact h
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdiv
      filter_upwards [eventually_gt_atTop (0 : ℝ), hM0_ge, hM0_ne] with β hβ hge hne
      have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      have hne' : M0 β ≠ 0 := hne
      have halg : M2 β / ((β : ℂ) * M0 β) - (((N β : ℝ) / Real.sqrt β) ^ 2 : ℂ) =
          ((M2 β / (β : ℂ) - ((dirichletK t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) ^ 2 * E β : ℝ) : ℂ)) -
          (((N β : ℝ) / Real.sqrt β) ^ 2 : ℂ) *
            (M0 β - ((dirichletK t (N β : ℤ) * E β : ℝ) : ℂ))) / M0 β := by
        field_simp [hβC, hne']; push_cast; ring
      rw [halg, norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hc0 hge
    have hdiff_N : Tendsto (fun β => (((N β : ℝ) / Real.sqrt β) ^ 2 : ℂ) - ((lam ^ 2 : ℝ) : ℂ))
        atTop (𝓝 0) := by
      have h := hN2.sub_const ((lam ^ 2 : ℝ) : ℂ)
      rw [sub_self] at h; exact h
    have hcomb := hstep.add hdiff_N
    rw [add_zero] at hcomb
    exact hcomb.congr fun β => sub_add_sub_cancel _ _ _
  set cotTerm : ℝ → ℂ := fun β =>
    -Complex.I * (((Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) /
      Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))) * ((N β : ℝ) / Real.sqrt β) : ℝ) : ℂ)
  have hcot_bdd : ∀ᶠ β in atTop, ‖cotTerm β‖ ≤ (|lam| + 1) / δ := by
    filter_upwards [hsin, hN.eventually (Metric.ball_mem_nhds lam zero_lt_one)] with β hβ hball
    rw [Real.dist_eq] at hball
    have hNle : |(N β : ℝ) / Real.sqrt β| ≤ |lam| + 1 := by
      have := abs_sub_abs_le_abs_sub ((N β : ℝ) / Real.sqrt β) lam; linarith
    dsimp only [cotTerm]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div]
    have h1 : |Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1))| /
        |Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))| ≤ 1 / δ :=
      div_le_div₀ zero_le_one (Real.abs_cos_le_one _) hδ hβ
    calc _ ≤ (1 / δ) * (|lam| + 1) := mul_le_mul h1 hNle (abs_nonneg _) (by positivity)
      _ = (|lam| + 1) / δ := by ring
  have hratio1 : Tendsto (fun β => M1 β / ((Real.sqrt β : ℂ) * M0 β) - cotTerm β) atTop (𝓝 0) := by
    have hprod0 : Tendsto (fun β => cotTerm β * (M0 β - ((dirichletK t (N β : ℤ) * E β : ℝ) : ℂ)))
        atTop (𝓝 0) := by
      have hM0_n : Tendsto (fun β => ((|lam| + 1) / δ) *
          ‖M0 β - ((dirichletK t (N β : ℤ) * E β : ℝ) : ℂ)‖) atTop (𝓝 0) := by
        have h := (tendsto_zero_iff_norm_tendsto_zero.mp hM0).const_mul ((|lam| + 1) / δ)
        rw [mul_zero] at h; exact h
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hM0_n
      filter_upwards [hcot_bdd] with β hcb
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hcb (norm_nonneg _)
    have hnum := hM1.sub hprod0
    rw [sub_zero] at hnum
    have hnum_d : Tendsto (fun β =>
        ‖(M1 β / (Real.sqrt β : ℂ) -
            Complex.I * ((2 * sinKernelB t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) * E β : ℝ) : ℂ)) -
          cotTerm β * (M0 β - ((dirichletK t (N β : ℤ) * E β : ℝ) : ℂ))‖ / c0) atTop (𝓝 0) := by
      have h := (tendsto_zero_iff_norm_tendsto_zero.mp hnum).div_const c0
      rw [zero_div] at h; exact h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hnum_d
    filter_upwards [eventually_gt_atTop (0 : ℝ), hsin, hM0_ge, hM0_ne] with β hβ hβs hge hne
    have hne' : M0 β ≠ 0 := hne
    have hsin_ne : Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1)) ≠ 0 :=
      fun hz => by rw [hz, abs_zero] at hβs; linarith
    have hmatch : cotTerm β * ((dirichletK t (N β : ℤ) * E β : ℝ) : ℂ) =
        Complex.I * ((2 * sinKernelB t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) * E β : ℝ) : ℂ) := by
      dsimp only [cotTerm, dirichletK, sinKernelB]
      have h1 : -(Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) /
          Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))) * ((N β : ℝ) / Real.sqrt β) *
          (Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1)) / Real.sin (Real.pi * t) * E β) =
          2 * (-Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) / (2 * Real.sin (Real.pi * t))) *
            ((N β : ℝ) / Real.sqrt β) * E β := by field_simp [hsin_ne, ht]
      have h2 := congrArg (fun r : ℝ => Complex.I * (r : ℂ)) h1
      have hcast : ((N β : ℤ) : ℝ) = (N β : ℝ) := Int.cast_natCast (N β)
      rw [hcast]
      simpa only [Complex.ofReal_mul, Complex.ofReal_neg, mul_neg, neg_mul, mul_assoc] using h2
    have hsC : (Real.sqrt β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
    have halg : M1 β / ((Real.sqrt β : ℂ) * M0 β) - cotTerm β =
        ((M1 β / (Real.sqrt β : ℂ) -
            Complex.I * ((2 * sinKernelB t (N β : ℤ) * ((N β : ℝ) / Real.sqrt β) * E β : ℝ) : ℂ)) -
          cotTerm β * (M0 β - ((dirichletK t (N β : ℤ) * E β : ℝ) : ℂ))) / M0 β := by
      rw [← hmatch]; field_simp [hsC, hne']; ring
    rw [halg, norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hc0 hge
  have hsq1 : Tendsto (fun β => -(M1 β / ((Real.sqrt β : ℂ) * M0 β)) ^ 2 -
      ((lam ^ 2 * (Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) /
        Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))) ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    have huv : Tendsto (fun β => -((M1 β / ((Real.sqrt β : ℂ) * M0 β)) ^ 2 - cotTerm β ^ 2))
        atTop (𝓝 0) := by
      have hsum_bdd : ∀ᶠ β in atTop,
          ‖M1 β / ((Real.sqrt β : ℂ) * M0 β) + cotTerm β‖ ≤ 2 * ((|lam| + 1) / δ) + 1 := by
        filter_upwards [hcot_bdd,
          (tendsto_zero_iff_norm_tendsto_zero.mp hratio1).eventually (gt_mem_nhds zero_lt_one)]
          with β hv hdu
        have hu : ‖M1 β / ((Real.sqrt β : ℂ) * M0 β)‖ ≤ ‖cotTerm β‖ + 1 := by
          linarith [norm_sub_norm_le (M1 β / ((Real.sqrt β : ℂ) * M0 β)) (cotTerm β)]
        calc _ ≤ ‖M1 β / ((Real.sqrt β : ℂ) * M0 β)‖ + ‖cotTerm β‖ := norm_add_le _ _
          _ ≤ _ := by linarith
      rw [tendsto_zero_iff_norm_tendsto_zero]
      set Mbdd := 2 * ((|lam| + 1) / δ) + 1
      have hlim_m : Tendsto (fun β => Mbdd * ‖M1 β / ((Real.sqrt β : ℂ) * M0 β) - cotTerm β‖)
          atTop (𝓝 0) := by
        have h := (tendsto_zero_iff_norm_tendsto_zero.mp hratio1).const_mul Mbdd
        rw [mul_zero] at h; exact h
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_m
      filter_upwards [hsum_bdd] with β hsb
      rw [norm_neg, show (M1 β / ((Real.sqrt β : ℂ) * M0 β)) ^ 2 - cotTerm β ^ 2 =
        (M1 β / ((Real.sqrt β : ℂ) * M0 β) - cotTerm β) *
        (M1 β / ((Real.sqrt β : ℂ) * M0 β) + cotTerm β) by ring, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hsb (norm_nonneg _)
    have hv_diff : Tendsto (fun β => -cotTerm β ^ 2 -
        ((lam ^ 2 * (Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) /
          Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))) ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hNsq : Tendsto (fun β => ((N β : ℝ) / Real.sqrt β) ^ 2 - lam ^ 2) atTop (𝓝 0) := by
        have h := (hN.pow 2).sub_const (lam ^ 2)
        rw [sub_self] at h; exact h
      have hNsq_m : Tendsto (fun β => (1 / δ ^ 2) * ‖((N β : ℝ) / Real.sqrt β) ^ 2 - lam ^ 2‖)
          atTop (𝓝 0) := by
        have h := (tendsto_zero_iff_norm_tendsto_zero.mp hNsq).const_mul (1 / δ ^ 2)
        rw [mul_zero] at h; exact h
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hNsq_m
      filter_upwards [hsin] with β hβ
      have hv2 : -cotTerm β ^ 2 = ((((N β : ℝ) / Real.sqrt β) ^ 2 *
          (Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) /
            Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))) ^ 2 : ℝ) : ℂ) := by
        dsimp only [cotTerm]; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hv2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul,
        abs_pow, abs_div]
      have hcot2 : (|Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1))| /
          |Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))|) ^ 2 ≤ 1 / δ ^ 2 := by
        have h1 := div_le_div₀ zero_le_one (Real.abs_cos_le_one (Real.pi * t * (2 * (N β : ℝ) + 1)))
          hδ hβ
        calc _ ≤ (1 / δ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = 1 / δ ^ 2 := by ring
      rw [mul_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hcot2 (abs_nonneg _)
    have hcomb := huv.add hv_diff
    rw [add_zero] at hcomb
    exact hcomb.congr fun β => by ring
  have htot := hratio2.add hsq1
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsin] with β hβ hβs
  have hsin_ne : Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1)) ≠ 0 :=
    fun hz => by rw [hz, abs_zero] at hβs; linarith
  have htrig : lam ^ 2 + lam ^ 2 * (Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) /
      Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))) ^ 2 =
      lam ^ 2 / Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1)) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t * (2 * (N β : ℝ) + 1))
    field_simp [hsin_ne]; nlinarith
  have hvar : cutoffVar (sectorWindow (N β)) m 0 t β =
      M2 β / ((β : ℂ) * M0 β) - (M1 β / ((Real.sqrt β : ℂ) * M0 β)) ^ 2 := by
    unfold cutoffVar normVar
    change (M2 β / M0 β - (M1 β / M0 β) ^ 2) / (β : ℂ) = _
    have hsq : ((Real.sqrt β : ℂ)) ^ 2 = (β : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hβ.le]
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    have hsC : (Real.sqrt β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
    by_cases hM : M0 β = 0
    · simp [hM]
    · field_simp [hβC, hsC, hM]; rw [hsq]; ring
  rw [hvar, ← htrig]; push_cast; ring

/-- For `m > 0`, `sin(πt) ≠ 0` and `a ≤ 0 ≤ b`, take `N/√β → 0` with
`|sin(πt(2N+1))| ≥ δ > 0` eventually. Then `M₀^N ≠ 0` eventually, `χ_glob → 0` and `χ_loc → c(m)`. -/
theorem joint_nonint_slow_bounded_away {m t δ : ℝ} (hm : 0 < m)
    (ht : Real.sin (Real.pi * t) ≠ 0) (hδ : 0 < δ)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0))
    (hsin : ∀ᶠ β in atTop, δ ≤ |Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))|)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  obtain ⟨hne, hv⟩ := joint_nonint_bounded_away_asymp hm ht hδ N hN hsin
  simp only [zero_pow two_ne_zero, zero_div, Complex.ofReal_zero, sub_zero] at hv
  exact ⟨hne, globalSusc_tendsto _ hv, localWindow_tendsto _ (scaled_tendsto_zero hv) ha hb⟩

/-! ## Section 3: Half-Integer Twist (`t = 1/2, s = 0`) at Finite and Fast Cutoff Ratios -/

lemma halfInt_weight_eq (m β : ℝ) (k : ℤ) :
    weight (2 * Real.pi * m / β) 0 (1 / 2) k = ((-1 : ℂ) ^ k) * (gaussW m β k : ℂ) := by
  unfold weight gaussW
  rw [Complex.exp_add, Complex.ofReal_exp]
  have hph : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(1 / 2 : ℝ) * (k : ℂ)) = (-1 : ℂ) ^ k := by
    rw [show 2 * ↑Real.pi * Complex.I * ↑(1 / 2 : ℝ) * (k : ℂ) = (k : ℂ) * (Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [hph, mul_comm]; congr 2; push_cast; ring

lemma halfInt_moment0_real (N : ℕ) (m β : ℝ) :
    cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) 0 (1 / 2) =
      ((1 + 2 * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * gaussW m β ((k + 1 : ℕ) : ℤ) : ℝ) : ℂ) := by
  rw [cutoffMoment_s0_0_eq]
  congr 1
  have h0 : gaussW m β 0 = 1 := by simp [gaussW]
  rw [h0, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcos : Real.cos (2 * Real.pi * (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ (k + 1) := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.pi by ring]
    exact Real.cos_nat_mul_pi (k + 1)
  rw [hcos]; ring

lemma halfInt_moment2_real (N : ℕ) (m β : ℝ) :
    cutoffMoment (sectorWindow N) 2 (2 * Real.pi * m / β) 0 (1 / 2) =
      ((2 * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 *
          gaussW m β ((k + 1 : ℕ) : ℤ) : ℝ) : ℂ) := by
  rw [cutoffMoment_s0_2_eq]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcos : Real.cos (2 * Real.pi * (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ (k + 1) := by
    rw [show 2 * Real.pi * (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.pi by ring]
    exact Real.cos_nat_mul_pi (k + 1)
  rw [hcos]; ring

lemma halfInt_moment1_zero (N : ℕ) (m β : ℝ) :
    cutoffMoment (sectorWindow N) 1 (2 * Real.pi * m / β) 0 (1 / 2) = 0 := by
  rw [cutoffMoment_s0_1_eq]
  have hsum : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) * gaussW m β ((k + 1 : ℕ) : ℤ) *
      Real.sin (2 * Real.pi * (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show 2 * Real.pi * (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.pi by ring,
      Real.sin_nat_mul_pi, mul_zero]
  rw [hsum, mul_zero, Complex.ofReal_zero, mul_zero]

/-- Full-sum `moment 0 m β 0 t` is strictly positive real for all `m > 0, β > 0, t : ℝ`. -/
lemma full_moment0_s0_pos {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (t : ℝ) (r : ℤ) :
    ∃ R : ℝ, moment 0 m β 0 t = (R : ℂ) ∧
      Real.sqrt (β / (2 * Real.pi * m)) * Real.exp (-β / (2 * m) * ((r : ℝ) - t) ^ 2) ≤ R := by
  set a := 2 * Real.pi * m / β
  have ha : 0 < a := by positivity
  have hp := poisson a 0 t ha
  have hm0 : moment 0 m β 0 t = ∑' k : ℤ, weight a 0 t k := by
    dsimp only [a]; unfold moment; simp
  rw [hm0, hp]
  have himg : ∀ n : ℤ, imageWeight a 0 t n =
      ((Real.exp (-β / (2 * m) * ((n : ℝ) - t) ^ 2) : ℝ) : ℂ) := fun n => by
    unfold imageWeight
    rw [Complex.ofReal_exp]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, a]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    push_cast; field_simp [hπ, hmC, hβC]
  simp_rw [himg]
  rw [← Complex.ofReal_tsum]
  have hpre : (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (β / (2 * Real.pi * m)) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ha.le,
      ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [Real.sqrt_eq_rpow, show β / (2 * Real.pi * m) = a⁻¹ by dsimp [a]; field_simp,
      Real.inv_rpow ha.le, one_div]
  rw [hpre, ← Complex.ofReal_mul]
  refine ⟨Real.sqrt (β / (2 * Real.pi * m)) * ∑' n : ℤ, Real.exp (-β / (2 * m) * ((n : ℝ) - t) ^ 2),
    rfl, ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hsum : Summable (fun n : ℤ => Real.exp (-β / (2 * m) * ((n : ℝ) - t) ^ 2)) := by
    have h2 : Summable (fun n : ℤ => Real.exp (β / (2 * m) * t ^ 2) *
        Real.exp (-(β / (4 * m)) * (n : ℝ) ^ 2)) := by
      have hg := (summable_centered_gaussian (β / (4 * m)) (by positivity) 0 0).mul_left
        (Real.exp (β / (2 * m) * t ^ 2))
      exact hg.congr fun n => by simp [pow_zero]
    refine Summable.of_norm_bounded h2 fun n => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : ((n : ℝ) - 2 * t) ^ 2 ≥ 0 := sq_nonneg _
    have hbm : 0 < β / (4 * m) := by positivity
    have hbm2 : β / (2 * m) = 2 * (β / (4 * m)) := by ring
    rw [show -β / (2 * m) * ((n : ℝ) - t) ^ 2 = -(β / (2 * m)) * ((n : ℝ) - t) ^ 2 by ring, hbm2]
    nlinarith
  exact hsum.le_tsum r (fun _ _ => (Real.exp_pos _).le)

/-- For summable, nonnegative, nonincreasing `u`, we have `0 ≤ ∑' n, (-1)^n u n ≤ u 0`. -/
lemma tsum_alternating_nonneg_le {u : ℕ → ℝ} (hu_pos : ∀ n, 0 ≤ u n)
    (hu_anti : Antitone u) (hsum : Summable u) :
    0 ≤ (∑' n : ℕ, (-1 : ℝ) ^ n * u n) ∧ (∑' n : ℕ, (-1 : ℝ) ^ n * u n) ≤ u 0 := by
  have hsum_alt : Summable (fun n : ℕ => (-1 : ℝ) ^ n * u n) :=
    Summable.of_norm_bounded hsum fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (hu_pos n)]
  have hlim : Tendsto (fun M => ∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ n * u n) atTop
      (𝓝 (∑' n : ℕ, (-1 : ℝ) ^ n * u n)) :=
    hsum_alt.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩)
  have hpair : ∀ M : ℕ, ∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ n * u n =
      ∑ j ∈ Finset.range M, (u (2 * j) - u (2 * j + 1)) := by
    intro M; induction M with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      simp [pow_mul, pow_succ]; ring
  have hge0 : ∀ M : ℕ, 0 ≤ ∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ n * u n := fun M => by
    rw [hpair]; exact Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hu_anti (by omega))
  have hle0 : ∀ M : ℕ, ∑ n ∈ Finset.range (2 * (M + 1)), (-1 : ℝ) ^ n * u n ≤ u 0 := fun M => by
    have hsplit : ∀ k : ℕ, ∑ n ∈ Finset.range (2 * (k + 1)), (-1 : ℝ) ^ n * u n =
        u 0 - (∑ j ∈ Finset.range k, (u (2 * j + 1) - u (2 * j + 2))) - u (2 * k + 1) := by
      intro k; induction k with
      | zero => simp [Finset.sum_range_succ]; ring
      | succ r ihr =>
        rw [show 2 * (r + 1 + 1) = 2 * (r + 1) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ihr, Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * (r + 1)) = 1 := by rw [pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ (2 * (r + 1) + 1) = -1 := by rw [pow_succ, h1]; ring
        rw [h1, h2]; ring
    rw [hsplit]
    have hs : 0 ≤ ∑ j ∈ Finset.range M, (u (2 * j + 1) - u (2 * j + 2)) :=
      Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hu_anti (by omega))
    linarith [hu_pos (2 * M + 1)]
  exact ⟨ge_of_tendsto' hlim hge0, le_of_tendsto' (hlim.comp (tendsto_add_atTop_nat 1)) hle0⟩

lemma tsum_alternating_ge_sub {u : ℕ → ℝ} (hu_pos : ∀ n, 0 ≤ u n)
    (hu_anti : Antitone u) (hsum : Summable u) :
    u 0 - u 1 ≤ ∑' n : ℕ, (-1 : ℝ) ^ n * u n := by
  have hsum_alt : Summable (fun n : ℕ => (-1 : ℝ) ^ n * u n) :=
    Summable.of_norm_bounded hsum fun n => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (hu_pos n)]
  rw [hsum_alt.tsum_eq_zero_add]
  have h1 : (∑' b : ℕ, (-1 : ℝ) ^ (b + 1) * u (b + 1)) =
      (-1 : ℝ) ^ 1 * u 1 + ∑' b : ℕ, (-1 : ℝ) ^ (b + 2) * u (b + 2) :=
    (hsum_alt.comp_injective Nat.succ_injective).tsum_eq_zero_add
  rw [h1]
  simp only [pow_zero, one_mul, pow_one, neg_mul]
  have hshift : (∑' b : ℕ, (-1 : ℝ) ^ (b + 2) * u (b + 2)) =
      ∑' b : ℕ, (-1 : ℝ) ^ b * u (b + 2) :=
    tsum_congr fun b => by rw [pow_succ, pow_succ]; ring
  rw [hshift]
  have hnn := (tsum_alternating_nonneg_le (u := fun b => u (b + 2))
    (fun n => hu_pos _) (fun a b hab => hu_anti (by omega))
    (hsum.comp_injective (add_left_injective 2))).1
  linarith

lemma tendsto_sectorWindow_atTop : Tendsto (fun M : ℕ => sectorWindow M) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup Int.natAbs, fun K hK j hj => ?_⟩
  have hle : j.natAbs ≤ K := (Finset.le_sup (f := Int.natAbs) hj).trans hK
  simp only [sectorWindow, Finset.mem_Icc]; omega

lemma halfInt_full_eq_cutoff_add_tail (N : ℕ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    moment 0 m β 0 (1 / 2) =
      cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) 0 (1 / 2) +
        ((2 * (-1 : ℝ) ^ (N + 1) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * gaussW m β ((N + 1 + j : ℕ) : ℤ) : ℝ) : ℂ) := by
  have hs_real : Summable (fun n : ℕ => gaussW m β (n : ℤ)) := by
    have h := (summable_centered_gaussian (2 * Real.pi ^ 2 * m / β) (by positivity) 0 0).comp_injective
      Int.ofNat_injective
    exact h.congr fun n => by simp [gaussW]
  have hs_z : Summable (fun k : ℤ => (k : ℂ) ^ 0 * weight (2 * Real.pi * m / β) 0 (1 / 2) k) := by
    have h := summable_centered_gaussian (2 * Real.pi ^ 2 * m / β) (by positivity) 0 0
    refine Summable.of_norm_bounded h fun k => ?_
    rw [pow_zero, one_mul, halfInt_weight_eq, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gaussW_pos _ _ _)]
    simp [gaussW]
  have htsum_lim : Tendsto (fun M => cutoffMoment (sectorWindow M) 0 (2 * Real.pi * m / β) 0 (1 / 2))
      atTop (𝓝 (moment 0 m β 0 (1 / 2))) := hs_z.hasSum.comp tendsto_sectorWindow_atTop
  have hs_shift : Summable (fun j : ℕ => gaussW m β ((N + 1 + j : ℕ) : ℤ)) := by
    refine (hs_real.comp_injective (add_left_injective (N + 1))).congr fun j => ?_
    simp only [Function.comp_def, add_comm j (N + 1)]
  have hs_alt : Summable (fun j : ℕ => (-1 : ℝ) ^ j * gaussW m β ((N + 1 + j : ℕ) : ℤ)) :=
    Summable.of_norm_bounded hs_shift fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (gaussW_pos _ _ _)]
  have htail_lim : Tendsto (fun K => cutoffMoment (sectorWindow (K + N)) 0 (2 * Real.pi * m / β) 0 (1 / 2))
      atTop (𝓝 (cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) 0 (1 / 2) +
        ((2 * (-1 : ℝ) ^ (N + 1) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * gaussW m β ((N + 1 + j : ℕ) : ℤ) : ℝ) : ℂ))) := by
    have h1 := (Complex.continuous_ofReal.tendsto _).comp
      (hs_alt.hasSum.tendsto_sum_nat.const_mul (2 * (-1 : ℝ) ^ (N + 1)))
    have h2 := h1.const_add (cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) 0 (1 / 2))
    refine h2.congr fun K => ?_
    simp only [Function.comp_def, halfInt_moment0_real, ← Complex.ofReal_add]
    congr 1
    rw [add_comm K N, Finset.sum_range_add]
    have hshift : ∑ x ∈ Finset.range K, (-1 : ℝ) ^ (N + x + 1) * gaussW m β ((N + x + 1 : ℕ) : ℤ) =
        (-1 : ℝ) ^ (N + 1) * ∑ x ∈ Finset.range K, (-1 : ℝ) ^ x * gaussW m β ((N + 1 + x : ℕ) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show N + x + 1 = N + 1 + x by omega, pow_add]; ring
    rw [hshift]; ring
  exact tendsto_nhds_unique (htsum_lim.comp (tendsto_add_atTop_nat N)) htail_lim

/-- **Strict positivity of even-cutoff half-integer denominators:** For every even `N = 2M` and
all `m > 0, β > 0`, `M₀^{2M}(β)` is strictly positive real (never vanishes). -/
theorem halfInt_even_denominator_pos (M : ℕ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    0 < (cutoffMoment (sectorWindow (2 * M)) 0 (2 * Real.pi * m / β) 0 (1 / 2)).re ∧
    cutoffMoment (sectorWindow (2 * M)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0 := by
  obtain ⟨R, hR_eq, hR_ge⟩ := full_moment0_s0_pos hm hβ (1 / 2) 0
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  have hfull := halfInt_full_eq_cutoff_add_tail (2 * M) hm hβ
  have hpow : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have hu_anti : Antitone (fun j : ℕ => gaussW m β ((2 * M + 1 + j : ℕ) : ℤ)) := fun a b hab => by
    unfold gaussW; apply Real.exp_le_exp.mpr
    have hle : ((2 * M + 1 + a : ℕ) : ℝ) ^ 2 ≤ ((2 * M + 1 + b : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * M + 1 + a ≤ 2 * M + 1 + b)) 2
    push_cast at hle ⊢; nlinarith [show 0 < 2 * Real.pi ^ 2 * m / β by positivity]
  have hs_real : Summable (fun j : ℕ => gaussW m β ((2 * M + 1 + j : ℕ) : ℤ)) := by
    have h := (summable_centered_gaussian (2 * Real.pi ^ 2 * m / β) (by positivity) 0 0).comp_injective
      (Int.ofNat_injective.comp (add_left_injective (2 * M + 1)))
    exact h.congr fun n => by
      simp only [Function.comp_def, gaussW, Int.cast_zero, sub_zero, pow_zero, one_mul,
        Int.ofNat_eq_natCast, Int.cast_natCast, add_comm n (2 * M + 1)]
  have htail_nn : 0 ≤ ∑' j : ℕ, (-1 : ℝ) ^ j * gaussW m β ((2 * M + 1 + j : ℕ) : ℤ) :=
    (tsum_alternating_nonneg_le (fun _ => (Real.exp_pos _).le) hu_anti hs_real).1
  have hre := congrArg Complex.re hfull
  rw [hR_eq, Complex.ofReal_re, Complex.add_re, Complex.ofReal_re, hpow] at hre
  have hpos : 0 < (cutoffMoment (sectorWindow (2 * M)) 0 (2 * Real.pi * m / β) 0 (1 / 2)).re := by
    linarith
  exact ⟨hpos, fun hz => by rw [hz, Complex.zero_re] at hpos; linarith⟩

/-- For `m > 0` and each odd cutoff at `t = 1/2, s = 0`, some `β > 0` gives a zero
denominator. The variance at that volume is zero by total division. -/
theorem halfInt_odd_exists_denominator_zero (M : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ β_star : ℝ, 0 < β_star ∧
      cutoffMoment (sectorWindow (2 * M + 1)) 0 (2 * Real.pi * m / β_star) 0 (1 / 2) = 0 ∧
      cutoffVar (sectorWindow (2 * M + 1)) m 0 (1 / 2) β_star = 0 := by
  let f : ℝ → ℝ := fun β =>
    1 + 2 * ∑ k ∈ Finset.range (2 * M + 1), (-1 : ℝ) ^ (k + 1) * gaussW m β ((k + 1 : ℕ) : ℤ)
  have hf_eq : ∀ β, cutoffMoment (sectorWindow (2 * M + 1)) 0 (2 * Real.pi * m / β) 0 (1 / 2) =
      (f β : ℂ) := fun β => halfInt_moment0_real (2 * M + 1) m β
  have hf_cont : ContinuousOn f (Ioi 0) := by
    have hS : ∀ s : Finset ℕ, ContinuousOn (fun β : ℝ =>
        ∑ k ∈ s, (-1 : ℝ) ^ (k + 1) * gaussW m β ((k + 1 : ℕ) : ℤ)) (Ioi 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | insert a s ha ih =>
        have hterm : ContinuousOn (fun β : ℝ =>
            (-1 : ℝ) ^ (a + 1) * gaussW m β ((a + 1 : ℕ) : ℤ)) (Ioi 0) := by
          change ContinuousOn (fun β : ℝ =>
            (-1 : ℝ) ^ (a + 1) * Real.exp (-(2 * Real.pi ^ 2 * m / β) * (((a + 1 : ℕ) : ℤ) : ℝ) ^ 2))
            (Ioi 0)
          exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
            ((continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx)).neg.mul continuousOn_const))
        exact (hterm.add ih).congr fun β _ => by
          change ∑ k ∈ insert a s, (-1 : ℝ) ^ (k + 1) * gaussW m β ((k + 1 : ℕ) : ℤ) =
            (-1 : ℝ) ^ (a + 1) * gaussW m β ((a + 1 : ℕ) : ℤ) +
              ∑ k ∈ s, (-1 : ℝ) ^ (k + 1) * gaussW m β ((k + 1 : ℕ) : ℤ)
          exact Finset.sum_insert ha
    exact continuousOn_const.add (continuousOn_const.mul (hS (Finset.range (2 * M + 1))))
  have hf_zero : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    have hterm : ∀ k ∈ Finset.range (2 * M + 1),
        Tendsto (fun β : ℝ => (-1 : ℝ) ^ (k + 1) * gaussW m β ((k + 1 : ℕ) : ℤ)) (𝓝[>] 0) (𝓝 0) := by
      intro k _
      have hpos : 0 < 2 * Real.pi ^ 2 * m * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2 := by positivity
      have harg : Tendsto (fun β : ℝ => -(2 * Real.pi ^ 2 * m / β) * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 2)
          (𝓝[>] 0) atBot :=
        (tendsto_inv_nhdsGT_zero.atTop_mul_const_of_neg (neg_lt_zero.mpr hpos)).congr fun β => by ring
      have h1 := (Real.tendsto_exp_atBot.comp harg).const_mul ((-1 : ℝ) ^ (k + 1))
      rw [mul_zero] at h1
      exact h1
    have hsum : Tendsto (fun β => ∑ k ∈ Finset.range (2 * M + 1),
        (-1 : ℝ) ^ (k + 1) * gaussW m β ((k + 1 : ℕ) : ℤ)) (𝓝[>] 0) (𝓝 0) := by
      have hS : ∀ s : Finset ℕ, (∀ k ∈ s, Tendsto (fun β : ℝ =>
          (-1 : ℝ) ^ (k + 1) * gaussW m β ((k + 1 : ℕ) : ℤ)) (𝓝[>] 0) (𝓝 0)) →
          Tendsto (fun β => ∑ k ∈ s, (-1 : ℝ) ^ (k + 1) * gaussW m β ((k + 1 : ℕ) : ℤ))
            (𝓝[>] 0) (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro h
          have h1 := (h a (Finset.mem_insert_self _ _)).add
            (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
          rw [add_zero] at h1
          exact h1.congr fun β => (Finset.sum_insert ha).symm
      exact hS _ hterm
    simpa [f] using (hsum.const_mul 2).const_add 1
  have hf_inf : Tendsto f atTop (𝓝 (-1)) := by
    have hcm := cutoffMoment_tendsto (sectorWindow (2 * M + 1)) 0 m 0 (1 / 2)
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hcm
    have hval : (cutoffMoment (sectorWindow (2 * M + 1)) 0 0 0 (1 / 2)).re = -1 := by
      have h0 : cutoffMoment (sectorWindow (2 * M + 1)) 0 0 0 (1 / 2) =
          phaseWindowSum (2 * Real.pi * (1 / 2)) (2 * M + 1) := by
        unfold cutoffMoment phaseWindowSum weight
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [pow_zero, one_mul, Complex.ofReal_zero]
        congr 1; push_cast; ring
      rw [h0, phaseWindowSum_eq_dirichletK (1 / 2) (by
        rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num),
        Complex.ofReal_re]
      unfold dirichletK
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, div_one]
      have harg : Real.pi / 2 * (2 * ((((2 * M + 1 : ℕ) : ℤ) : ℝ)) + 1) =
          Real.pi / 2 + ((2 * M + 1 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, pow_succ, pow_mul]; norm_num
    rw [hval] at hre
    refine hre.congr fun β => by
      change (cutoffMoment (sectorWindow (2 * M + 1)) 0 (2 * Real.pi * m / β) 0 (1 / 2)).re = f β
      rw [hf_eq, Complex.ofReal_re]
  obtain ⟨β₁, hβ₁_pos, hβ₁_gt⟩ : ∃ β₁ > 0, 0 < f β₁ := by
    obtain ⟨β₁, h1, h2⟩ := ((hf_zero.eventually (lt_mem_nhds zero_lt_one)).and self_mem_nhdsWithin).exists
    exact ⟨β₁, h2, h1⟩
  obtain ⟨β₂, hβ₂_gt, hβ₂_lt⟩ : ∃ β₂ > β₁, f β₂ < 0 := by
    obtain ⟨β₂, h1, h2⟩ := ((hf_inf.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).and
      (eventually_gt_atTop β₁)).exists
    exact ⟨β₂, h2, h1⟩
  have hcont_Icc : ContinuousOn f (Icc β₁ β₂) := hf_cont.mono fun x hx => lt_of_lt_of_le hβ₁_pos hx.1
  obtain ⟨β_star, hβs_mem, hβs_zero⟩ :=
    intermediate_value_Icc' hβ₂_gt.le hcont_Icc ⟨hβ₂_lt.le, hβ₁_gt.le⟩
  have hM0 : cutoffMoment (sectorWindow (2 * M + 1)) 0 (2 * Real.pi * m / β_star) 0 (1 / 2) = 0 := by
    rw [hf_eq, hβs_zero, Complex.ofReal_zero]
  refine ⟨β_star, lt_of_lt_of_le hβ₁_pos hβs_mem.1, hM0, ?_⟩
  unfold cutoffVar normVar
  rw [hM0]; simp

/-- At `t = 1/2, s = 0`, fix `m > 0` and `a ≤ 0 ≤ b`. If `N/√β → lam` is finite, the
denominator is eventually nonzero, `χ_glob → lam²` and `χ_loc → c(m)`. -/
theorem halfInt_joint_slow_and_intermediate {m lam : ℝ} (hm : 0 < m)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β) atTop (𝓝 ((lam ^ 2 : ℝ) : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have ht : Real.sin (Real.pi * (1 / 2 : ℝ)) ≠ 0 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
  have hsin_eq : ∀ n : ℕ, |Real.sin (Real.pi * (1 / 2 : ℝ) * (2 * (n : ℝ) + 1))| = 1 := fun n => by
    rw [show Real.pi * (1 / 2 : ℝ) * (2 * (n : ℝ) + 1) = Real.pi / 2 + (n : ℝ) * Real.pi by ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      mul_one]
  obtain ⟨hne, hasymp⟩ := joint_nonint_bounded_away_asymp hm ht zero_lt_one N hN
    (Eventually.of_forall fun β => (hsin_eq (N β)).ge)
  have h1 : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β -
      ((lam ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine hasymp.congr fun β => ?_
    have hsq : Real.sin (Real.pi * (1 / 2 : ℝ) * (2 * (N β : ℝ) + 1)) ^ 2 = 1 := by
      rw [← sq_abs, hsin_eq, one_pow]
    rw [hsq, div_one]
  have hv : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) atTop
      (𝓝 ((lam ^ 2 : ℝ) : ℂ)) := by
    have h2 := h1.add_const ((lam ^ 2 : ℝ) : ℂ)
    rw [zero_add] at h2
    exact h2.congr fun β => sub_add_cancel _ _
  exact ⟨hne, globalSusc_tendsto _ hv, localWindow_tendsto _ (scaled_tendsto_zero hv) ha hb⟩

/-- At `m > 0, t = 1/2, s = 0` with `a ≤ 0 ≤ b`, the cutoff `N = ⌊β^{1/3}⌋` gives
`N/√β → 0` and `(N³+1)/β → 1`. -/
theorem halfInt_slow_nonSubcubic_witness {m : ℝ} (hm : 0 < m)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    let N : ℝ → ℕ := fun β => Nat.floor (β ^ ((1 : ℝ) / 3))
    Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0) ∧
    Tendsto (fun β => ((N β : ℝ) ^ 3 + 1) / β) atTop (𝓝 1) ∧
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  intro N
  have hN_slow : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0) := by
    have hpow : Tendsto (fun β : ℝ => β ^ (-(1 : ℝ) / 6)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).congr fun x => by
        rw [show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring]
    refine squeeze_zero' ?_ ?_ hpow
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hfl : (N β : ℝ) ≤ β ^ ((1 : ℝ) / 3) := Nat.floor_le (Real.rpow_nonneg hβ.le _)
      rw [Real.sqrt_eq_rpow]
      calc (N β : ℝ) / β ^ ((1 : ℝ) / 2) ≤ β ^ ((1 : ℝ) / 3) / β ^ ((1 : ℝ) / 2) :=
            div_le_div_of_nonneg_right hfl (Real.rpow_nonneg hβ.le _)
        _ = β ^ (-(1 : ℝ) / 6) := by rw [← Real.rpow_sub hβ]; congr 1; norm_num
  have hN_cubic : Tendsto (fun β => ((N β : ℝ) ^ 3 + 1) / β) atTop (𝓝 1) := by
    have hratio : Tendsto (fun β : ℝ => (N β : ℝ) / β ^ ((1 : ℝ) / 3)) atTop (𝓝 1) := by
      have hlo : Tendsto (fun β : ℝ => 1 - β ^ (-(1 : ℝ) / 3)) atTop (𝓝 1) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_sub 1).congr
          fun x => by rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        have hp : 0 < β ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hβ _
        have hfl := Nat.sub_one_lt_floor (β ^ ((1 : ℝ) / 3))
        rw [le_div_iff₀ hp, sub_mul, one_mul, ← Real.rpow_add hβ]; norm_num; linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        rw [div_le_one (Real.rpow_pos_of_pos hβ _)]
        exact Nat.floor_le (Real.rpow_nonneg hβ.le _)
    have hcube := (hratio.pow 3).add tendsto_inv_atTop_zero
    rw [one_pow, add_zero] at hcube
    refine hcube.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hp3 : (β ^ ((1 : ℝ) / 3)) ^ 3 = β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβ.le]; norm_num
    rw [div_pow, hp3, add_div, one_div]
  obtain ⟨hne, hg, hl⟩ := halfInt_joint_slow_and_intermediate hm N hN_slow ha hb
  simp only [zero_pow two_ne_zero, Complex.ofReal_zero] at hg
  exact ⟨hN_slow, hN_cubic, hne, hg, hl⟩

lemma halfInt_full_m2_eq_cutoff_add_tail (N : ℕ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    moment 2 m β 0 (1 / 2) =
      cutoffMoment (sectorWindow N) 2 (2 * Real.pi * m / β) 0 (1 / 2) +
        ((2 * (-1 : ℝ) ^ (N + 1) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * ((N + 1 + j : ℕ) : ℝ) ^ 2 *
            gaussW m β ((N + 1 + j : ℕ) : ℤ) : ℝ) : ℂ) := by
  have hs_real : Summable (fun n : ℕ => (n : ℝ) ^ 2 * gaussW m β (n : ℤ)) := by
    have h := (summable_centered_gaussian (2 * Real.pi ^ 2 * m / β) (by positivity) 0 2).comp_injective
      Int.ofNat_injective
    exact h.congr fun n => by simp [gaussW, sq_abs]
  have hs_z : Summable (fun k : ℤ => (k : ℂ) ^ 2 * weight (2 * Real.pi * m / β) 0 (1 / 2) k) := by
    have h := summable_centered_gaussian (2 * Real.pi ^ 2 * m / β) (by positivity) 0 2
    refine Summable.of_norm_bounded h fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_intCast, halfInt_weight_eq, norm_mul, norm_zpow, norm_neg,
      norm_one, one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < gaussW m β k := Real.exp_pos _
    rw [abs_of_pos hpos]; simp [gaussW]
  have htsum_lim : Tendsto (fun M => cutoffMoment (sectorWindow M) 2 (2 * Real.pi * m / β) 0 (1 / 2))
      atTop (𝓝 (moment 2 m β 0 (1 / 2))) := hs_z.hasSum.comp tendsto_sectorWindow_atTop
  have hs_shift : Summable (fun j : ℕ => ((N + 1 + j : ℕ) : ℝ) ^ 2 *
      gaussW m β ((N + 1 + j : ℕ) : ℤ)) := by
    refine (hs_real.comp_injective (add_left_injective (N + 1))).congr fun j => ?_
    simp only [Function.comp_def, add_comm j (N + 1)]
  have hs_alt : Summable (fun j : ℕ => (-1 : ℝ) ^ j * ((N + 1 + j : ℕ) : ℝ) ^ 2 *
      gaussW m β ((N + 1 + j : ℕ) : ℤ)) :=
    Summable.of_norm_bounded hs_shift fun j => by
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussW_pos _ _ _).le)]
  have htail_lim : Tendsto (fun K => cutoffMoment (sectorWindow (K + N)) 2 (2 * Real.pi * m / β) 0 (1 / 2))
      atTop (𝓝 (cutoffMoment (sectorWindow N) 2 (2 * Real.pi * m / β) 0 (1 / 2) +
        ((2 * (-1 : ℝ) ^ (N + 1) *
          ∑' j : ℕ, (-1 : ℝ) ^ j * ((N + 1 + j : ℕ) : ℝ) ^ 2 *
            gaussW m β ((N + 1 + j : ℕ) : ℤ) : ℝ) : ℂ))) := by
    have h1 := (Complex.continuous_ofReal.tendsto _).comp
      (hs_alt.hasSum.tendsto_sum_nat.const_mul (2 * (-1 : ℝ) ^ (N + 1)))
    have h2 := h1.const_add (cutoffMoment (sectorWindow N) 2 (2 * Real.pi * m / β) 0 (1 / 2))
    refine h2.congr fun K => ?_
    simp only [Function.comp_def, halfInt_moment2_real, ← Complex.ofReal_add]
    congr 1
    rw [add_comm K N, Finset.sum_range_add]
    have hshift : ∑ x ∈ Finset.range K, (-1 : ℝ) ^ (N + x + 1) * ((N + x + 1 : ℕ) : ℝ) ^ 2 *
          gaussW m β ((N + x + 1 : ℕ) : ℤ) =
        (-1 : ℝ) ^ (N + 1) * ∑ x ∈ Finset.range K, (-1 : ℝ) ^ x * ((N + 1 + x : ℕ) : ℝ) ^ 2 *
          gaussW m β ((N + 1 + x : ℕ) : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show N + x + 1 = N + 1 + x by omega, pow_add]; ring
    rw [hshift]; ring
  exact tendsto_nhds_unique (htsum_lim.comp (tendsto_add_atTop_nat N)) htail_lim

lemma inv_cpow_half_eq_sqrt {a : ℝ} (ha : 0 < a) :
    (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt a⁻¹ : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow ha.le,
    ← Complex.ofReal_one, ← Complex.ofReal_div]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.inv_rpow ha.le, one_div]

lemma halfInt_m0_eq_image {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    moment 0 m β 0 (1 / 2) =
      ((Real.sqrt (β / (2 * Real.pi * m)) * Real.exp (-β / (8 * m)) : ℝ) : ℂ) *
        imageMoment 0 m β 0 (1 / 2) 0 := by
  have ha : 0 < 2 * Real.pi * m / β := by positivity
  have hm0 : moment 0 m β 0 (1 / 2) = ∑' k : ℤ, weight (2 * Real.pi * m / β) 0 (1 / 2) k := by
    unfold moment; simp
  have hpre : (1 : ℂ) / ((2 * Real.pi * m / β : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (β / (2 * Real.pi * m)) : ℝ) : ℂ) := by
    rw [inv_cpow_half_eq_sqrt ha]; congr 2; field_simp
  have hdiv : -(Real.pi : ℂ) / ((2 * Real.pi * m / β : ℝ) : ℂ) = -(β : ℂ) / (2 * (m : ℂ)) := by
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    push_cast; field_simp [hπ, hmC, hβC]
  have hterm : ∀ n : ℤ, imageWeight (2 * Real.pi * m / β) 0 (1 / 2) n =
      ((Real.exp (-β / (8 * m)) : ℝ) : ℂ) *
        (((n : ℂ) - (0 : ℤ)) ^ 0 * Complex.exp (-(β : ℂ) / (2 * (m : ℂ)) *
          (((n : ℂ) - (1 / 2 : ℝ)) ^ 2 - ((0 : ℤ) - (1 / 2 : ℝ)) ^ 2) +
          2 * ↑Real.pi * Complex.I * (0 : ℝ) * ((n : ℂ) - (0 : ℤ)))) := fun n => by
    unfold imageWeight
    rw [hdiv, pow_zero, one_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, Int.cast_zero, zero_sub]
    push_cast; ring
  calc moment 0 m β 0 (1 / 2)
      = (1 : ℂ) / ((2 * Real.pi * m / β : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
          ∑' n : ℤ, imageWeight (2 * Real.pi * m / β) 0 (1 / 2) n := by
        rw [hm0]; exact poisson (2 * Real.pi * m / β) 0 (1 / 2) ha
    _ = ((Real.sqrt (β / (2 * Real.pi * m)) : ℝ) : ℂ) *
          (((Real.exp (-β / (8 * m)) : ℝ) : ℂ) * imageMoment 0 m β 0 (1 / 2) 0) := by
        rw [hpre]; congr 1
        unfold imageMoment
        rw [← tsum_mul_left]
        exact tsum_congr hterm
    _ = _ := by rw [Complex.ofReal_mul, ← mul_assoc]

/-- Eventual norm bounds for full moments zero and two at `m > 0, t = 1/2, s = 0`. -/
lemma halfInt_full_moments_ub {m : ℝ} (hm : 0 < m) :
    (∀ᶠ β in atTop,
      ‖moment 0 m β 0 (1 / 2)‖ ≤ 4 * Real.sqrt (β / (2 * Real.pi * m)) * Real.exp (-β / (8 * m))) ∧
    (∀ᶠ β in atTop,
      ‖moment 2 m β 0 (1 / 2)‖ ≤
        (1 / (Real.pi ^ 2 * m ^ 2)) * β ^ 2 * ‖moment 0 m β 0 (1 / 2)‖) := by
  constructor
  · have h0 := image_moment_tendsto_half_integer m 0 0 hm 0
    simp only [pow_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h0
    have hnorm := h0.norm
    rw [show ‖(1 : ℂ) + 1‖ = 2 by norm_num] at hnorm
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hnorm.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < 4))] with β hβ h4
    rw [halfInt_m0_eq_image hm hβ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    nlinarith [show 0 < Real.sqrt (β / (2 * Real.pi * m)) * Real.exp (-β / (8 * m)) by positivity]
  · have hsc := (connected_scaled_tendsto_half_integer m 0 0 hm (by norm_num)).2
    have hnorm := hsc.norm
    have hval : ‖-(Complex.exp (2 * ↑Real.pi * Complex.I * ↑(0 : ℝ)) /
        (1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑(0 : ℝ))) ^ 2) /
        (4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2)‖ = 1 / (16 * Real.pi ^ 2 * m ^ 2) := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_div, norm_neg, norm_one,
        norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        abs_of_pos hm]
      norm_num; ring
    rw [hval] at hnorm
    have hlt : 1 / (16 * Real.pi ^ 2 * m ^ 2) < 1 / (Real.pi ^ 2 * m ^ 2) := by
      have hp : 0 < Real.pi ^ 2 * m ^ 2 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hp]; nlinarith
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (connected_scaled_tendsto_half_integer m 0 0 hm (by norm_num)).1,
      hnorm.eventually (gt_mem_nhds hlt)] with β hβ hm0_ne hle
    have hm1 : moment 1 m β 0 (1 / 2) = 0 := by
      unfold moment
      let f : ℤ → ℂ := fun k => (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 (1 / 2) k
      let e : ℤ ≃ ℤ := Equiv.neg ℤ
      have h1 : (∑' k : ℤ, f (e k)) = ∑' k : ℤ, f k := e.tsum_eq f
      have h2 : (∑' k : ℤ, f (e k)) = -(∑' k : ℤ, f k) := by
        rw [← tsum_neg]
        refine tsum_congr fun k => ?_
        simp only [f, e, Equiv.neg_apply, halfInt_weight_eq, gaussW, pow_one, Int.cast_neg, neg_sq]
        have hinv : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
          rw [zpow_neg]
          rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rw [show j + j = 2 * j by ring, zpow_mul]; norm_num
          · rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
        rw [hinv]; ring
      exact (mul_eq_zero.mp (by linear_combination h1.symm.trans h2 :
        (2 : ℂ) * (∑' k : ℤ, f k) = 0)).resolve_left two_ne_zero
    simp only [Int.cast_zero, zero_add] at hle hm0_ne
    have hconn : connected m β 0 (1 / 2) / (β : ℂ) =
        moment 2 m β 0 (1 / 2) / ((β : ℂ) ^ 2 * moment 0 m β 0 (1 / 2)) := by
      unfold connected
      rw [hm1, zero_div, zero_pow two_ne_zero, sub_zero]
      have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      field_simp [hβC, hm0_ne]
    rw [hconn, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hβ] at hle
    have hden_pos : 0 < β ^ 2 * ‖moment 0 m β 0 (1 / 2)‖ :=
      mul_pos (sq_pos_of_pos hβ) (norm_pos_iff.mpr hm0_ne)
    rw [div_lt_iff₀ hden_pos] at hle
    linarith

/-- For `m > 0` and `β > 0`, put `a = 2π²m/β`. The alternating tails at half twist
satisfy these bounds under `N ≥ 9`, `a (2N+3) ≤ 1` and `a N² ≥ 4`. -/
lemma halfInt_subthreshold_tail_ineqs {m β : ℝ} {N : ℕ} (hm : 0 < m) (hβ : 0 < β)
    (hN9 : 9 ≤ N) (hsm : (2 * Real.pi ^ 2 * m / β) * (2 * (N : ℝ) + 3) ≤ 1)
    (hfb : 4 ≤ (2 * Real.pi ^ 2 * m / β) * (N : ℝ) ^ 2) :
    let T0 := ∑' j : ℕ, (-1 : ℝ) ^ j * gaussW m β ((N + 1 + j : ℕ) : ℤ)
    let T2 := ∑' j : ℕ, (-1 : ℝ) ^ j * ((N + 1 + j : ℕ) : ℝ) ^ 2 *
        gaussW m β ((N + 1 + j : ℕ) : ℤ)
    (2 * Real.pi ^ 2 * m / β) * (N : ℝ) * gaussW m β ((N + 1 : ℕ) : ℤ) ≤ T0 ∧
    T0 ≤ gaussW m β ((N + 1 : ℕ) : ℤ) ∧
    0 ≤ T2 ∧
    T2 ≤ ((N : ℝ) + 1) ^ 2 * gaussW m β ((N + 1 : ℕ) : ℤ) ∧
    ((N : ℝ) ^ 2 / 2) * T0 ≤ T2 := by
  intro T0 T2
  set a := 2 * Real.pi ^ 2 * m / β
  have ha_pos : 0 < a := by positivity
  have hu0_anti : Antitone (fun j : ℕ => gaussW m β ((N + 1 + j : ℕ) : ℤ)) := fun i j hij => by
    unfold gaussW; apply Real.exp_le_exp.mpr
    have hle : ((N + 1 + i : ℕ) : ℝ) ^ 2 ≤ ((N + 1 + j : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : N + 1 + i ≤ N + 1 + j)) 2
    push_cast at hle ⊢; nlinarith [ha_pos]
  have hs0 : Summable (fun j : ℕ => gaussW m β ((N + 1 + j : ℕ) : ℤ)) := by
    have h := (summable_centered_gaussian a ha_pos 0 0).comp_injective
      (Int.ofNat_injective.comp (add_left_injective (N + 1)))
    exact h.congr fun n => by
      simp only [Function.comp_def, gaussW, Int.cast_zero, sub_zero, pow_zero, one_mul,
        Int.ofNat_eq_natCast, Int.cast_natCast, add_comm n (N + 1), a]
  have hT0_b := tsum_alternating_nonneg_le (fun _ => (gaussW_pos _ _ _).le) hu0_anti hs0
  have hT0_lo : a * (N : ℝ) * gaussW m β ((N + 1 : ℕ) : ℤ) ≤ T0 := by
    have hsub := tsum_alternating_ge_sub (fun _ => (gaussW_pos _ _ _).le) hu0_anti hs0
    set u := a * (2 * (N : ℝ) + 3)
    have hu0 : 0 ≤ u := by positivity
    have hexp_le : Real.exp (-u) ≤ 1 - u / 2 := by
      have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      rw [Real.exp_neg]
      have h3 : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith) h1
      have h4 : (1 + u)⁻¹ ≤ 1 - u / 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      exact h3.trans h4
    have hrat : gaussW m β ((N + 1 + 1 : ℕ) : ℤ) =
        gaussW m β ((N + 1 : ℕ) : ℤ) * Real.exp (-u) := by
      unfold gaussW; rw [← Real.exp_add]; congr 1; dsimp only [u, a]; push_cast; ring
    have hgpos : 0 < gaussW m β ((N + 1 : ℕ) : ℤ) := gaussW_pos _ _ _
    simp only [Nat.add_zero] at hsub
    rw [hrat] at hsub
    have h1 : (u / 2) * gaussW m β ((N + 1 : ℕ) : ℤ) ≤ T0 := by nlinarith
    have h2 : a * (N : ℝ) ≤ u / 2 := by dsimp only [u]; nlinarith
    nlinarith
  have hu2_anti : Antitone (fun j : ℕ => ((N + 1 + j : ℕ) : ℝ) ^ 2 *
      gaussW m β ((N + 1 + j : ℕ) : ℤ)) := fun i j hij => by
    have hmono : AntitoneOn (g2 a) (Ici (N : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (N : ℝ))
        (fun x _ => (hasDerivAt_g2 a x).continuousAt.continuousWithinAt)
        (fun x _ => (hasDerivAt_g2 a x).differentiableAt.differentiableWithinAt)
        (fun x hx => ?_)
      rw [(hasDerivAt_g2 a x).deriv]
      rw [interior_Ici] at hx
      have hxN : (N : ℝ) ≤ x := le_of_lt hx
      have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) N]
      have hax2 : 1 ≤ a * x ^ 2 := by
        have : (N : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hxN 2
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le
    have hi : ((N + 1 + i : ℕ) : ℝ) ∈ Ici (N : ℝ) := by simp only [mem_Ici]; push_cast; linarith
    have hj : ((N + 1 + j : ℕ) : ℝ) ∈ Ici (N : ℝ) := by simp only [mem_Ici]; push_cast; linarith
    have hijR : ((N + 1 + i : ℕ) : ℝ) ≤ ((N + 1 + j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N + 1 + i ≤ N + 1 + j)
    have hle := hmono hi hj hijR
    simpa [g2, gaussW, a] using hle
  have hs2 : Summable (fun j : ℕ => ((N + 1 + j : ℕ) : ℝ) ^ 2 *
      gaussW m β ((N + 1 + j : ℕ) : ℤ)) := by
    have h := (summable_centered_gaussian a ha_pos 0 2).comp_injective
      (Int.ofNat_injective.comp (add_left_injective (N + 1)))
    exact h.congr fun n => by
      simp only [Function.comp_def, gaussW, Int.cast_zero, sub_zero, sq_abs,
        Int.ofNat_eq_natCast, Int.cast_natCast, add_comm n (N + 1), a]
  have hT2_b := tsum_alternating_nonneg_le
    (fun j => mul_nonneg (sq_nonneg _) (gaussW_pos _ _ _).le) hu2_anti hs2
  have hT2_ge : ((N : ℝ) ^ 2 / 2) * T0 ≤ T2 := by
    have hpair_ge : ∀ j : ℕ,
        ((N : ℝ) ^ 2 / 2) * (gaussW m β ((N + 1 + 2 * j : ℕ) : ℤ) -
            gaussW m β ((N + 1 + (2 * j + 1) : ℕ) : ℤ)) ≤
        ((N + 1 + 2 * j : ℕ) : ℝ) ^ 2 * gaussW m β ((N + 1 + 2 * j : ℕ) : ℤ) -
        ((N + 1 + (2 * j + 1) : ℕ) : ℝ) ^ 2 * gaussW m β ((N + 1 + (2 * j + 1) : ℕ) : ℤ) := by
      intro j
      set k : ℝ := ((N + 1 + 2 * j : ℕ) : ℝ)
      have hkN : (N : ℝ) ≤ k := by dsimp [k]; push_cast; linarith
      have hk9 : (9 : ℝ) ≤ k := by
        have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN9
        linarith
      set fk := gaussW m β ((N + 1 + 2 * j : ℕ) : ℤ)
      set fk1 := gaussW m β ((N + 1 + (2 * j + 1) : ℕ) : ℤ)
      have hfk_pos : 0 < fk := gaussW_pos _ _ _
      have hrat : fk1 = fk * Real.exp (-(a * (2 * k + 1))) := by
        dsimp only [fk, fk1, gaussW, k, a]; rw [← Real.exp_add]; congr 1
        push_cast; ring
      have hdiff_eq : (1 - Real.exp (-(a * (2 * k + 1)))) * fk = fk - fk1 := by rw [hrat]; ring
      have hkey : 2 * k + 1 ≤ (k ^ 2 / 2) * (1 - Real.exp (-(a * (2 * k + 1)))) := by
        set u := a * (2 * k + 1)
        have hu0 : 0 ≤ u := by positivity
        by_cases hu1 : u ≤ 1
        · have h1 : u / 2 ≤ 1 - Real.exp (-u) := by
            have : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
            rw [Real.exp_neg]
            have hinv : (Real.exp u)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith) this
            have h4 : (1 + u)⁻¹ ≤ 1 - u / 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
            linarith
          have hka : 4 ≤ a * k ^ 2 := by
            have : (N : ℝ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hkN 2
            nlinarith
          nlinarith [show (k ^ 2 / 2) * (u / 2) = (a * k ^ 2) * (2 * k + 1) / 4 by dsimp [u]; ring]
        · push Not at hu1
          have h1 : 1 / 2 ≤ 1 - Real.exp (-u) := by
            have : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
            rw [Real.exp_neg]
            have hinv : (Real.exp u)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two this
            linarith
          nlinarith
      have hN_le_k : (N : ℝ) ^ 2 ≤ k ^ 2 := pow_le_pow_left₀ (by positivity) hkN 2
      have hf_sub_nn : 0 ≤ fk - fk1 := sub_nonneg.mpr (hu0_anti (by omega))
      have hcast : ((N + 1 + (2 * j + 1) : ℕ) : ℝ) = k + 1 := by dsimp [k]; push_cast; ring
      rw [hcast]
      have h1 : (2 * k + 1) * fk ≤ (k ^ 2 / 2) * (fk - fk1) := by
        rw [← hdiff_eq]; nlinarith
      have h2 : k ^ 2 * fk - (k + 1) ^ 2 * fk1 = (k + 1) ^ 2 * (fk - fk1) - (2 * k + 1) * fk := by ring
      have h3 : (N : ℝ) ^ 2 / 2 * (fk - fk1) ≤ (k ^ 2 / 2) * (fk - fk1) := by nlinarith
      have h4 : (k ^ 2 / 2) * (fk - fk1) ≤ (k + 1) ^ 2 * (fk - fk1) - (k ^ 2 / 2) * (fk - fk1) := by
        nlinarith [sq_nonneg k, hk9]
      linarith
    have hs0_alt : Summable (fun j : ℕ => (-1 : ℝ) ^ j * gaussW m β ((N + 1 + j : ℕ) : ℤ)) :=
      Summable.of_norm_bounded hs0 fun j => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (gaussW_pos _ _ _)]
    have hs2_alt : Summable (fun j : ℕ => (-1 : ℝ) ^ j * ((N + 1 + j : ℕ) : ℝ) ^ 2 *
        gaussW m β ((N + 1 + j : ℕ) : ℤ)) :=
      Summable.of_norm_bounded hs2 fun j => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussW_pos _ _ _).le)]
    have h2nat : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have hlim0 := (hs0_alt.hasSum.tendsto_sum_nat.comp h2nat).const_mul ((N : ℝ) ^ 2 / 2)
    have hlim2 := hs2_alt.hasSum.tendsto_sum_nat.comp h2nat
    refine le_of_tendsto_of_tendsto hlim0 hlim2 (Eventually.of_forall fun M => ?_)
    have hp0 : ∀ K : ℕ, ∑ n ∈ Finset.range (2 * K),
          (-1 : ℝ) ^ n * gaussW m β ((N + 1 + n : ℕ) : ℤ) =
        ∑ j ∈ Finset.range K, (gaussW m β ((N + 1 + 2 * j : ℕ) : ℤ) -
          gaussW m β ((N + 1 + (2 * j + 1) : ℕ) : ℤ)) := by
      intro K; induction K with
      | zero => simp
      | succ r ihr =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          ihr, Finset.sum_range_succ]; simp [pow_mul, pow_succ]; ring
    have hp2 : ∀ K : ℕ, ∑ n ∈ Finset.range (2 * K),
          (-1 : ℝ) ^ n * ((N + 1 + n : ℕ) : ℝ) ^ 2 * gaussW m β ((N + 1 + n : ℕ) : ℤ) =
        ∑ j ∈ Finset.range K,
          (((N + 1 + 2 * j : ℕ) : ℝ) ^ 2 * gaussW m β ((N + 1 + 2 * j : ℕ) : ℤ) -
           ((N + 1 + (2 * j + 1) : ℕ) : ℝ) ^ 2 * gaussW m β ((N + 1 + (2 * j + 1) : ℕ) : ℤ)) := by
      intro K; induction K with
      | zero => simp
      | succ r ihr =>
        rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          ihr, Finset.sum_range_succ]; simp [pow_mul, pow_succ]; ring
    dsimp only [Function.comp_def]
    rw [hp0, hp2, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hpair_ge j
  have hT2_eq : T2 = ∑' n : ℕ, (-1 : ℝ) ^ n * (((N + 1 + n : ℕ) : ℝ) ^ 2 *
      gaussW m β ((N + 1 + n : ℕ) : ℤ)) :=
    tsum_congr fun n => by ring
  refine ⟨hT0_lo, ?_, ?_, ?_, hT2_ge⟩
  · simpa only [Nat.add_zero] using hT0_b.2
  · rw [hT2_eq]; exact hT2_b.1
  · rw [hT2_eq]; simpa only [Nat.add_zero, Nat.cast_add, Nat.cast_one] using hT2_b.2

set_option maxHeartbeats 400000 in
/-- At `t = 1/2, s = 0`, fix `m > 0` and `a ≤ 0 ≤ b`. If `N/√β → +∞` and `N/β → 0`,
the denominator is eventually nonzero, `Re χ_glob → +∞` and `χ_loc → c(m)`. -/
theorem halfInt_joint_fast_subthreshold {m : ℝ} (hm : 0 < m) (N : ℝ → ℕ)
    (hfast : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop atTop)
    (hsub : Tendsto (fun β => (N β : ℝ) / β) atTop (𝓝 0))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0) ∧
    Tendsto (fun β => (globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β).re) atTop atTop ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  set α := 2 * Real.pi ^ 2 * m
  have hα : 0 < α := by positivity
  obtain ⟨hM0_full_ub, hM2_full_ub⟩ := halfInt_full_moments_ub hm
  have hN_ge9 : ∀ᶠ β in atTop, 9 ≤ N β := by
    filter_upwards [eventually_gt_atTop (1 : ℝ), hfast.eventually_ge_atTop 9] with β hβ hf
    have h9 : (9 : ℝ) ≤ (N β : ℝ) := by
      have hs : 1 ≤ Real.sqrt β := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ.le
      nlinarith [(le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))).mp hf]
    exact_mod_cast h9
  have hsmall_g : ∀ᶠ β in atTop, α * (((N β : ℝ) + 1) / β) ^ 2 ≤ 1 / (16 * m) := by
    have h1 : Tendsto (fun β => ((N β : ℝ) + 1) / β) atTop (𝓝 0) := by
      have h := hsub.add tendsto_inv_atTop_zero
      rw [add_zero] at h
      exact h.congr fun β => by rw [add_div, one_div]
    have h2 := (h1.pow 2).const_mul α
    rw [zero_pow two_ne_zero, mul_zero] at h2
    exact h2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (16 * m)))
  have hexp_beat : ∀ᶠ β in atTop,
      8 * Real.sqrt (β / (2 * Real.pi * m)) * Real.exp (-β / (16 * m)) ≤ α / β ∧
      (4 / (Real.pi ^ 2 * m ^ 2)) * β ^ 2 * Real.sqrt (β / (2 * Real.pi * m)) *
        Real.exp (-β / (16 * m)) ≤ α / (4 * β) := by
    have hlim : Tendsto (fun β : ℝ => β ^ 4 * Real.exp (-β / (16 * m))) atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
      have h2 := (h1.comp (tendsto_id.atTop_mul_const (by positivity : 0 < 1 / (16 * m)))).const_mul
        ((16 * m) ^ 4)
      rw [mul_zero] at h2
      refine h2.congr fun β => by
        simp only [Function.comp_def, id_eq]
        have hm0 : (16 * m) ≠ 0 := by positivity
        rw [show -(β * (1 / (16 * m))) = -β / (16 * m) by ring]
        field_simp [hm0]
    have h1_lim : Tendsto (fun β : ℝ =>
        (8 / Real.sqrt (2 * Real.pi * m)) * (β ^ 4 * Real.exp (-β / (16 * m)))) atTop (𝓝 0) := by
      have h := hlim.const_mul (8 / Real.sqrt (2 * Real.pi * m)); rw [mul_zero] at h; exact h
    have h2_lim : Tendsto (fun β : ℝ =>
        (16 / (Real.pi ^ 2 * m ^ 2 * Real.sqrt (2 * Real.pi * m))) *
          (β ^ 4 * Real.exp (-β / (16 * m)))) atTop (𝓝 0) := by
      have h := hlim.const_mul (16 / (Real.pi ^ 2 * m ^ 2 * Real.sqrt (2 * Real.pi * m)))
      rw [mul_zero] at h; exact h
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      h1_lim.eventually (ge_mem_nhds hα),
      h2_lim.eventually (ge_mem_nhds hα)] with β hβ h1 h2
    have hβp : 0 < β := by linarith
    have hsqrt_le : Real.sqrt β ≤ β := by rw [Real.sqrt_le_left hβp.le]; nlinarith
    have hsr : Real.sqrt (β / (2 * Real.pi * m)) = Real.sqrt β / Real.sqrt (2 * Real.pi * m) :=
      Real.sqrt_div hβp.le _
    have hb1 : β * Real.sqrt β ≤ β ^ 4 := by
      have h1' : 1 ≤ β ^ 2 := by nlinarith
      have h2' : β ^ 2 ≤ β ^ 4 := by nlinarith
      nlinarith [Real.sqrt_nonneg β]
    have hb2 : β ^ 3 * Real.sqrt β ≤ β ^ 4 := by
      have h3 : 0 ≤ β ^ 3 := by positivity
      nlinarith [Real.sqrt_nonneg β]
    constructor
    · rw [le_div_iff₀ hβp, hsr]
      have heq : 8 * (Real.sqrt β / Real.sqrt (2 * Real.pi * m)) * Real.exp (-β / (16 * m)) * β =
          (8 / Real.sqrt (2 * Real.pi * m)) * ((β * Real.sqrt β) * Real.exp (-β / (16 * m))) := by ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb1 (Real.exp_pos _).le) (by positivity)).trans h1
    · rw [le_div_iff₀ (by positivity : 0 < 4 * β), hsr]
      have heq : 4 / (Real.pi ^ 2 * m ^ 2) * β ^ 2 * (Real.sqrt β / Real.sqrt (2 * Real.pi * m)) *
          Real.exp (-β / (16 * m)) * (4 * β) =
          (16 / (Real.pi ^ 2 * m ^ 2 * Real.sqrt (2 * Real.pi * m))) *
            ((β ^ 3 * Real.sqrt β) * Real.exp (-β / (16 * m))) := by ring
      rw [heq]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hb2 (Real.exp_pos _).le) (by positivity)).trans h2
  have hstep_small : ∀ᶠ β in atTop, (α / β) * (2 * (N β : ℝ) + 3) ≤ 1 := by
    have h1 : Tendsto (fun β => 2 * ((N β : ℝ) / β) + 3 * β⁻¹) atTop (𝓝 0) := by
      have h := (hsub.const_mul 2).add (tendsto_inv_atTop_zero.const_mul 3)
      rw [mul_zero, mul_zero, add_zero] at h; exact h
    have h2 : Tendsto (fun β => (α / β) * (2 * (N β : ℝ) + 3)) atTop (𝓝 0) := by
      have h := h1.const_mul α; rw [mul_zero] at h
      exact h.congr fun β => by ring
    exact h2.eventually (ge_mem_nhds zero_lt_one)
  have hfast_big : ∀ᶠ β in atTop, 4 ≤ (α / β) * (N β : ℝ) ^ 2 := by
    have hsq_lim : Tendsto (fun β => ((N β : ℝ) / Real.sqrt β) ^ 2) atTop atTop :=
      (hfast.atTop_mul_atTop₀ hfast).congr fun β => (sq _).symm
    have hlim : Tendsto (fun β => α * ((N β : ℝ) / Real.sqrt β) ^ 2) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hα hsq_lim
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually_ge_atTop 4] with β hβ h4
    rw [div_pow, Real.sq_sqrt hβ.le] at h4
    linarith [show α * ((N β : ℝ) ^ 2 / β) = (α / β) * (N β : ℝ) ^ 2 by ring]
  have hmain : ∀ᶠ β in atTop,
      cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0 ∧
      (N β : ℝ) ^ 2 / (8 * β) ≤
        (globalSusc (rotorContactSusceptibility m)
          (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β).re ∧
      ‖cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β / (β : ℂ)‖ ≤
        (4 / α) * (((N β : ℝ) + 1) ^ 2 / ((N β : ℝ) * β)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hN_ge9, hM0_full_ub, hM2_full_ub,
      hsmall_g, hexp_beat, hstep_small, hfast_big]
      with β hβ hN9 hM0u hM2u hsmg ⟨hb1, hb2⟩ hsm hfb
    obtain ⟨hT0_lo, hT0_hi, hT2_nn, hT2_hi, hT2_ge⟩ :=
      halfInt_subthreshold_tail_ineqs hm hβ hN9 hsm hfb
    set T0 := ∑' j : ℕ, (-1 : ℝ) ^ j * gaussW m β ((N β + 1 + j : ℕ) : ℤ)
    set T2 := ∑' j : ℕ, (-1 : ℝ) ^ j * ((N β + 1 + j : ℕ) : ℝ) ^ 2 *
        gaussW m β ((N β + 1 + j : ℕ) : ℤ)
    have hgw_ge : Real.exp (-β / (16 * m)) ≤ gaussW m β ((N β + 1 : ℕ) : ℤ) := by
      unfold gaussW; apply Real.exp_le_exp.mpr
      have h1 : α * (((N β : ℝ) + 1) / β) ^ 2 * β ≤ β / (16 * m) := by
        have := mul_le_mul_of_nonneg_right hsmg hβ.le
        linarith [show 1 / (16 * m) * β = β / (16 * m) by ring]
      have h2 : -(2 * Real.pi ^ 2 * m / β) * (((N β + 1 : ℕ) : ℤ) : ℝ) ^ 2 =
          -(α * (((N β : ℝ) + 1) / β) ^ 2 * β) := by dsimp only [α]; push_cast; field_simp [hβ.ne']
      rw [h2, show -β / (16 * m) = -(β / (16 * m)) by ring]; linarith
    have hexp_split : Real.exp (-β / (8 * m)) = Real.exp (-β / (16 * m)) * Real.exp (-β / (16 * m)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hN9R : (9 : ℝ) ≤ (N β : ℝ) := by exact_mod_cast hN9
    have hdom0 : 2 * ‖moment 0 m β 0 (1 / 2)‖ ≤ T0 := by
      calc 2 * ‖moment 0 m β 0 (1 / 2)‖
          ≤ 8 * Real.sqrt (β / (2 * Real.pi * m)) * Real.exp (-β / (8 * m)) := by linarith
        _ = (8 * Real.sqrt (β / (2 * Real.pi * m)) * Real.exp (-β / (16 * m))) *
              Real.exp (-β / (16 * m)) := by rw [hexp_split]; ring
        _ ≤ (α / β) * gaussW m β ((N β + 1 : ℕ) : ℤ) :=
            mul_le_mul hb1 hgw_ge (Real.exp_pos _).le (by positivity)
        _ ≤ (α / β) * (N β : ℝ) * gaussW m β ((N β + 1 : ℕ) : ℤ) := by
            have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (N β : ℝ)) (by positivity : 0 ≤ α / β)
            nlinarith [gaussW_pos m β ((N β + 1 : ℕ) : ℤ)]
        _ ≤ T0 := hT0_lo
    have hdom2 : ‖moment 2 m β 0 (1 / 2)‖ ≤ ((N β : ℝ) ^ 2 / 4) * T0 := by
      have hnn : 0 ≤ (1 / (Real.pi ^ 2 * m ^ 2)) * β ^ 2 := by positivity
      calc ‖moment 2 m β 0 (1 / 2)‖
          ≤ (1 / (Real.pi ^ 2 * m ^ 2)) * β ^ 2 * ‖moment 0 m β 0 (1 / 2)‖ := hM2u
        _ ≤ (1 / (Real.pi ^ 2 * m ^ 2)) * β ^ 2 *
              (4 * Real.sqrt (β / (2 * Real.pi * m)) * Real.exp (-β / (8 * m))) :=
            mul_le_mul_of_nonneg_left hM0u hnn
        _ = ((4 / (Real.pi ^ 2 * m ^ 2)) * β ^ 2 * Real.sqrt (β / (2 * Real.pi * m)) *
              Real.exp (-β / (16 * m))) * Real.exp (-β / (16 * m)) := by rw [hexp_split]; ring
        _ ≤ (α / (4 * β)) * gaussW m β ((N β + 1 : ℕ) : ℤ) :=
            mul_le_mul hb2 hgw_ge (Real.exp_pos _).le (by positivity)
        _ ≤ ((N β : ℝ) ^ 2 / 4) * ((α / β) * (N β : ℝ) * gaussW m β ((N β + 1 : ℕ) : ℤ)) := by
            have h1 : 1 ≤ (N β : ℝ) ^ 2 * (N β : ℝ) := by nlinarith
            have h2 : α / (4 * β) ≤ ((N β : ℝ) ^ 2 / 4) * ((α / β) * (N β : ℝ)) := by
              have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α / (4 * β))
              linarith [show α / (4 * β) * ((N β : ℝ) ^ 2 * (N β : ℝ)) =
                ((N β : ℝ) ^ 2 / 4) * ((α / β) * (N β : ℝ)) by ring]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h2 (gaussW_pos _ _ _).le
        _ ≤ ((N β : ℝ) ^ 2 / 4) * T0 := mul_le_mul_of_nonneg_left hT0_lo (by positivity)
    set M0f := (moment 0 m β 0 (1 / 2)).re
    set M2f := (moment 2 m β 0 (1 / 2)).re
    set sgn : ℝ := (-1 : ℝ) ^ (N β)
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; rw [abs_pow, abs_neg, abs_one, one_pow]
    have hM0_re : (cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2)).re =
        M0f + 2 * sgn * T0 := by
      have h := congrArg Complex.re (halfInt_full_eq_cutoff_add_tail (N β) hm hβ)
      rw [Complex.add_re, Complex.ofReal_re, pow_succ] at h
      dsimp only [M0f, sgn, T0]; linarith
    have hM2_re : (cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 (1 / 2)).re =
        M2f + 2 * sgn * T2 := by
      have h := congrArg Complex.re (halfInt_full_m2_eq_cutoff_add_tail (N β) hm hβ)
      rw [Complex.add_re, Complex.ofReal_re, pow_succ] at h
      dsimp only [M2f, sgn, T2]; linarith
    have hT0_pos : 0 < T0 := lt_of_lt_of_le (by have := gaussW_pos m β ((N β + 1 : ℕ) : ℤ); positivity) hT0_lo
    have hM0f_abs : |M0f| ≤ T0 / 2 := (Complex.abs_re_le_norm _).trans (by linarith)
    have hM2f_abs : |M2f| ≤ ((N β : ℝ) ^ 2 / 4) * T0 := (Complex.abs_re_le_norm _).trans hdom2
    have hM0_signed_eq : sgn * (M0f + 2 * sgn * T0) = sgn * M0f + 2 * T0 := by
      calc sgn * (M0f + 2 * sgn * T0) = sgn * M0f + 2 * sgn ^ 2 * T0 := by ring
        _ = sgn * M0f + 2 * T0 := by rw [hsgn_sq]; ring
    have hM2_signed_eq : sgn * (M2f + 2 * sgn * T2) = sgn * M2f + 2 * T2 := by
      calc sgn * (M2f + 2 * sgn * T2) = sgn * M2f + 2 * sgn ^ 2 * T2 := by ring
        _ = sgn * M2f + 2 * T2 := by rw [hsgn_sq]; ring
    have hsM0_b : |sgn * M0f| ≤ T0 / 2 := by rw [abs_mul, hsgn_abs, one_mul]; exact hM0f_abs
    have hsM2_b : |sgn * M2f| ≤ ((N β : ℝ) ^ 2 / 4) * T0 := by
      rw [abs_mul, hsgn_abs, one_mul]; exact hM2f_abs
    have hM0_lo : T0 ≤ sgn * (M0f + 2 * sgn * T0) := by linarith [(abs_le.mp hsM0_b).1]
    have hM0_hi : sgn * (M0f + 2 * sgn * T0) ≤ 3 * T0 := by linarith [(abs_le.mp hsM0_b).2]
    have hM2_lo : (3 / 4) * (N β : ℝ) ^ 2 * T0 ≤ sgn * (M2f + 2 * sgn * T2) := by
      linarith [(abs_le.mp hsM2_b).1]
    have hM0_ne : cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0 := by
      intro hz; have := congrArg Complex.re hz; rw [Complex.zero_re, hM0_re] at this
      rw [this, mul_zero] at hM0_lo; linarith
    have hvar_real : cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β =
        (((M2f + 2 * sgn * T2) / (β * (M0f + 2 * sgn * T0)) : ℝ) : ℂ) := by
      unfold cutoffVar normVar
      rw [halfInt_moment1_zero, zero_div, zero_pow two_ne_zero, sub_zero]
      have h0c : cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) =
          ((M0f + 2 * sgn * T0 : ℝ) : ℂ) := by
        rw [halfInt_moment0_real] at hM0_re ⊢; rw [Complex.ofReal_re] at hM0_re; rw [hM0_re]
      have h2c : cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 (1 / 2) =
          ((M2f + 2 * sgn * T2 : ℝ) : ℂ) := by
        rw [halfInt_moment2_real] at hM2_re ⊢; rw [Complex.ofReal_re] at hM2_re; rw [hM2_re]
      rw [h0c, h2c, Complex.ofReal_div, Complex.ofReal_mul, div_div, mul_comm (β : ℂ)]
    refine ⟨hM0_ne, ?_, ?_⟩
    · rw [globalSusc_eq _ _ hβ, hvar_real, Complex.ofReal_re]
      have hsgn_ne : sgn ≠ 0 := fun h => by rw [h] at hsgn_sq; norm_num at hsgn_sq
      have hmul : (M2f + 2 * sgn * T2) / (β * (M0f + 2 * sgn * T0)) =
          (sgn * (M2f + 2 * sgn * T2)) / (β * (sgn * (M0f + 2 * sgn * T0))) := by
        field_simp [hsgn_ne]
      rw [hmul, div_le_div_iff₀ (by positivity) (by nlinarith)]
      have hA : (N β : ℝ) ^ 2 * (β * (sgn * (M0f + 2 * sgn * T0))) ≤
          (N β : ℝ) ^ 2 * (β * (3 * T0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM0_hi hβ.le) (sq_nonneg _)
      have hB : ((3 / 4) * (N β : ℝ) ^ 2 * T0) * (8 * β) ≤
          (sgn * (M2f + 2 * sgn * T2)) * (8 * β) :=
        mul_le_mul_of_nonneg_right hM2_lo (by positivity)
      linarith [show ((3 / 4) * (N β : ℝ) ^ 2 * T0) * (8 * β) =
        2 * ((N β : ℝ) ^ 2 * (β * (3 * T0))) by ring,
        show 0 ≤ (N β : ℝ) ^ 2 * (β * (3 * T0)) by positivity]
    · rw [hvar_real, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, div_div, abs_div,
        abs_mul, abs_mul, abs_of_pos hβ]
      have hM0_abs : T0 ≤ |M0f + 2 * sgn * T0| := by
        have h1 : |sgn * (M0f + 2 * sgn * T0)| = |M0f + 2 * sgn * T0| := by
          rw [abs_mul, hsgn_abs, one_mul]
        linarith [le_abs_self (sgn * (M0f + 2 * sgn * T0))]
      have hM2_abs : |M2f + 2 * sgn * T2| ≤ 4 * ((N β : ℝ) + 1) ^ 2 * gaussW m β ((N β + 1 : ℕ) : ℤ) := by
        have hNle : (N β : ℝ) ^ 2 ≤ ((N β : ℝ) + 1) ^ 2 := by nlinarith
        have h4 : |M2f + 2 * sgn * T2| ≤ |M2f| + 2 * T2 := by
          have hadd := abs_add_le M2f (2 * sgn * T2)
          have h2t : |2 * sgn * T2| = 2 * T2 := by
            rw [abs_mul, abs_mul, abs_two, hsgn_abs, mul_one, abs_of_nonneg hT2_nn]
          linarith
        have hT0_m : ((N β : ℝ) ^ 2 / 4) * T0 ≤ ((N β : ℝ) + 1) ^ 2 * gaussW m β ((N β + 1 : ℕ) : ℤ) := by
          have := mul_le_mul hNle hT0_hi (by positivity) (by positivity)
          nlinarith [gaussW_pos m β ((N β + 1 : ℕ) : ℤ)]
        linarith
      have hden_pos : 0 < β * ((α / β) * (N β : ℝ) * gaussW m β ((N β + 1 : ℕ) : ℤ)) * β := by
        have := gaussW_pos m β ((N β + 1 : ℕ) : ℤ); positivity
      have hden_ge : β * ((α / β) * (N β : ℝ) * gaussW m β ((N β + 1 : ℕ) : ℤ)) * β ≤
          β * |M0f + 2 * sgn * T0| * β := by
        have h1 : (α / β) * (N β : ℝ) * gaussW m β ((N β + 1 : ℕ) : ℤ) ≤ |M0f + 2 * sgn * T0| :=
          hT0_lo.trans hM0_abs
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hβ.le) hβ.le
      calc |M2f + 2 * sgn * T2| / (β * |M0f + 2 * sgn * T0| * β)
          ≤ (4 * ((N β : ℝ) + 1) ^ 2 * gaussW m β ((N β + 1 : ℕ) : ℤ)) /
              (β * ((α / β) * (N β : ℝ) * gaussW m β ((N β + 1 : ℕ) : ℤ)) * β) :=
            div_le_div₀ (mul_nonneg (by positivity) (gaussW_pos _ _ _).le) hM2_abs hden_pos hden_ge
        _ = (4 / α) * (((N β : ℝ) + 1) ^ 2 / ((N β : ℝ) * β)) := by
            have hg_ne : gaussW m β ((N β + 1 : ℕ) : ℤ) ≠ 0 := (gaussW_pos _ _ _).ne'
            have hN_ne : (N β : ℝ) ≠ 0 := by linarith
            field_simp [hβ.ne', hα.ne', hg_ne, hN_ne]
  refine ⟨hmain.mono fun _ h => h.1, ?_, ?_⟩
  · have hgrow : Tendsto (fun β => (N β : ℝ) ^ 2 / (8 * β)) atTop atTop := by
      have h1 := (hfast.atTop_mul_atTop₀ hfast).atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 8)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hβ.le]; ring
    exact tendsto_atTop_mono' atTop (hmain.mono fun _ h => h.2.1) hgrow
  · have hscaled : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β / (β : ℂ))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinvN : Tendsto (fun β => ((N β : ℝ) * β)⁻¹) atTop (𝓝 0) := by
        refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ; positivity
        · filter_upwards [eventually_gt_atTop (0 : ℝ), hN_ge9] with β hβ hN9
          have hN1 : (1 : ℝ) ≤ (N β : ℝ) := by exact_mod_cast (by omega : 1 ≤ N β)
          exact inv_anti₀ hβ (by nlinarith)
      have h1 : Tendsto (fun β => (N β : ℝ) / β + 2 * β⁻¹ + ((N β : ℝ) * β)⁻¹) atTop (𝓝 0) := by
        have h := (hsub.add (tendsto_inv_atTop_zero.const_mul 2)).add hinvN
        rw [mul_zero, add_zero, add_zero] at h; exact h
      have hlim : Tendsto (fun β => (4 / α) * (((N β : ℝ) + 1) ^ 2 / ((N β : ℝ) * β))) atTop (𝓝 0) := by
        have h2 := h1.const_mul (4 / α); rw [mul_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ), hN_ge9] with β hβ hN9
        have hN_ne : (N β : ℝ) ≠ 0 := by exact_mod_cast (by omega : N β ≠ 0)
        field_simp [hβ.ne', hN_ne]; ring
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (hmain.mono fun _ h => h.2.2) hlim
    exact localWindow_tendsto _ hscaled ha hb

/-! ## Section 4: Super-Threshold Fast Cutoffs (`N(β)/β ≥ κ > |r - t| / (2πm)`) -/

/-- Norm bound on the moment tail beyond the symmetric cutoff for `s = 0, m > 0, β > 0`. -/
lemma cutoff_tail_norm_le (j N : ℕ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (t : ℝ) :
    ‖moment j m β 0 t - cutoffMoment (sectorWindow N) j (2 * Real.pi * m / β) 0 t‖ ≤
      2 * ∑' n : ℕ, ((N + 1 + n : ℕ) : ℝ) ^ j * gaussW m β ((N + 1 + n : ℕ) : ℤ) := by
  have hs_z : Summable (fun k : ℤ => (k : ℂ) ^ j * weight (2 * Real.pi * m / β) 0 t k) := by
    have h := summable_centered_gaussian (2 * Real.pi ^ 2 * m / β) (by positivity) 0 j
    refine Summable.of_norm_bounded h fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_intCast, weight_s0_eq, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (gaussW_pos _ _ _)]
    have hph : ‖Complex.exp (2 * Real.pi * Complex.I * t * (k : ℂ))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * t * (k : ℂ) = ((2 * Real.pi * t * (k : ℝ) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hph, mul_one]; simp [gaussW]
  have hs_nat : Summable (fun n : ℕ => ((N + 1 + n : ℕ) : ℝ) ^ j *
      gaussW m β ((N + 1 + n : ℕ) : ℤ)) := by
    have h := (summable_centered_gaussian (2 * Real.pi ^ 2 * m / β) (by positivity) 0 j).comp_injective
      (Int.ofNat_injective.comp (add_left_injective (N + 1)))
    exact h.congr fun n => by
      simp only [Function.comp_def, gaussW, Int.cast_zero, sub_zero,
        Int.ofNat_eq_natCast, Int.cast_natCast, add_comm n (N + 1)]
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hlim_lhs : Tendsto (fun K =>
      ‖cutoffMoment (sectorWindow (K + N)) j (2 * Real.pi * m / β) 0 t -
        cutoffMoment (sectorWindow N) j (2 * Real.pi * m / β) 0 t‖) atTop
      (𝓝 ‖moment j m β 0 t - cutoffMoment (sectorWindow N) j (2 * Real.pi * m / β) 0 t‖) := by
    have h1 : Tendsto (fun M => cutoffMoment (sectorWindow M) j (2 * Real.pi * m / β) 0 t)
        atTop (𝓝 (moment j m β 0 t)) := hs_z.hasSum.comp tendsto_sectorWindow_atTop
    exact ((h1.comp (tendsto_add_atTop_nat N)).sub_const _).norm
  have hlim_rhs : Tendsto (fun K =>
      2 * ∑ n ∈ Finset.range K, ((N + 1 + n : ℕ) : ℝ) ^ j * gaussW m β ((N + 1 + n : ℕ) : ℤ))
      atTop (𝓝 (2 * ∑' n : ℕ, ((N + 1 + n : ℕ) : ℝ) ^ j * gaussW m β ((N + 1 + n : ℕ) : ℤ))) :=
    hs_nat.hasSum.tendsto_sum_nat.const_mul 2
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun K => ?_)
  dsimp only
  unfold cutoffMoment
  rw [sum_sectorWindow_eq_zero_add_pairs _ (K + N), sum_sectorWindow_eq_zero_add_pairs _ N,
    add_comm K N, Finset.sum_range_add, add_sub_add_left_eq_sub, add_sub_cancel_left, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hterm : ∀ k : ℤ, ‖(k : ℂ) ^ j * weight (2 * Real.pi * m / β) 0 t k‖ =
      |(k : ℝ)| ^ j * gaussW m β k := fun k => by
    rw [norm_mul, norm_pow, Complex.norm_intCast, weight_s0_eq, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (gaussW_pos _ _ _)]
    have hph : ‖Complex.exp (2 * Real.pi * Complex.I * t * (k : ℂ))‖ = 1 := by
      rw [show 2 * Real.pi * Complex.I * t * (k : ℂ) = ((2 * Real.pi * t * (k : ℝ) : ℝ) : ℂ) * Complex.I
        by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hph, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [hterm, hterm, gaussW_neg, Int.cast_neg, abs_neg]
  have hcast : N + x + 1 = N + 1 + x := by omega
  rw [hcast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  ring_nf; exact le_rfl

/-- Geometric majorant for Gaussian tails when `a > 0` and `0 < c_step ≤ 2 a N`. -/
lemma geom_tail_bound (j N : ℕ) {a c_step : ℝ} (ha : 0 < a) (hc : 0 < c_step)
    (hstep : c_step ≤ 2 * a * (N : ℝ)) :
    ∑' n : ℕ, ((N + 1 + n : ℕ) : ℝ) ^ j * Real.exp (-a * ((N + 1 + n : ℕ) : ℝ) ^ 2) ≤
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ j * Real.exp (-c_step * (n : ℝ))) *
        (((N : ℝ) + 1) ^ j * Real.exp (-a * (N : ℝ) ^ 2)) := by
  have hsum_geom : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ j * Real.exp (-c_step * (n : ℝ))) := by
    have hpow : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ j * Real.exp (-(c_step / 2) * (n : ℝ)))
        atTop (𝓝 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j
      have hlin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (c_step / 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
          (by positivity : 0 < c_step / 2)
      have h2 := (h1.comp hlin).const_mul ((2 / c_step) ^ j * Real.exp (c_step / 2))
      rw [mul_zero] at h2
      refine h2.congr fun n => ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      have hne : c_step ≠ 0 := hc.ne'
      have hc1 : (2 / c_step) ^ j * (c_step / 2) ^ j = 1 := by
        rw [← mul_pow]; field_simp [hne]; norm_num
      have hexp : Real.exp (c_step / 2) * Real.exp (-(((n : ℝ) + 1) * (c_step / 2))) =
          Real.exp (-(c_step / 2) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      rw [mul_pow]
      calc (2 / c_step) ^ j * Real.exp (c_step / 2) *
            (((n : ℝ) + 1) ^ j * (c_step / 2) ^ j * Real.exp (-(((n : ℝ) + 1) * (c_step / 2))))
          = ((2 / c_step) ^ j * (c_step / 2) ^ j) * ((n : ℝ) + 1) ^ j *
              (Real.exp (c_step / 2) * Real.exp (-(((n : ℝ) + 1) * (c_step / 2)))) := by ring
        _ = _ := by rw [hc1, hexp, one_mul]
    have hgeom : Summable (fun n : ℕ => Real.exp (-(c_step / 2)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine Summable.of_norm_bounded_eventually hgeom ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hpow.eventually (ge_mem_nhds zero_lt_one)] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_natCast_mul]
    have hsplit : Real.exp (-c_step * (n : ℝ)) =
        Real.exp (-(c_step / 2) * (n : ℝ)) * Real.exp ((n : ℝ) * -(c_step / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    calc ((n + 1 : ℕ) : ℝ) ^ j * Real.exp (-(c_step / 2) * (n : ℝ)) * Real.exp ((n : ℝ) * -(c_step / 2))
        ≤ 1 * Real.exp ((n : ℝ) * -(c_step / 2)) := mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
      _ = _ := one_mul _
  have hsum_lhs : Summable (fun n : ℕ => ((N + 1 + n : ℕ) : ℝ) ^ j *
      Real.exp (-a * ((N + 1 + n : ℕ) : ℝ) ^ 2)) := by
    have h := (summable_centered_gaussian a ha 0 j).comp_injective
      (Int.ofNat_injective.comp (add_left_injective (N + 1)))
    exact h.congr fun n => by
      simp only [Function.comp_def, Int.cast_zero, sub_zero,
        Int.ofNat_eq_natCast, Int.cast_natCast, add_comm n (N + 1)]
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [← tsum_mul_right]
  refine hsum_lhs.tsum_le_tsum (fun n => ?_) (hsum_geom.mul_right _)
  have hbase : ((N + 1 + n : ℕ) : ℝ) ^ j ≤ ((n + 1 : ℕ) : ℝ) ^ j * ((N : ℝ) + 1) ^ j := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) n]) j
  have hexp : Real.exp (-a * ((N + 1 + n : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-c_step * (n : ℝ)) * Real.exp (-a * (N : ℝ) ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : (N : ℝ) ^ 2 + 2 * (N : ℝ) * (n : ℝ) ≤ ((N + 1 + n : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) n]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc ((N + 1 + n : ℕ) : ℝ) ^ j * Real.exp (-a * ((N + 1 + n : ℕ) : ℝ) ^ 2)
      ≤ (((n + 1 : ℕ) : ℝ) ^ j * ((N : ℝ) + 1) ^ j) *
          (Real.exp (-c_step * (n : ℝ)) * Real.exp (-a * (N : ℝ) ^ 2)) :=
        mul_le_mul hbase hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- **Universal super-threshold tail decay:** For any `m > 0`, `t : ℝ`, `r : ℤ`, and
`κ > |r - t| / (2π m)`, if `N(β) / β ≥ κ` eventually, then for every `j, p : ℕ`,
`β^p * ‖moment j - cutoffMoment (sectorWindow (N β)) j‖ / ‖moment 0‖ → 0`. -/
theorem superthreshold_tail_ratio_tendsto_zero {m t κ : ℝ} {r : ℤ} (hm : 0 < m)
    (hκ : |(r : ℝ) - t| / (2 * Real.pi * m) < κ) (N : ℝ → ℕ)
    (hN : ∀ᶠ β in atTop, κ ≤ (N β : ℝ) / β) (j p : ℕ) :
    Tendsto (fun β => β ^ p *
      ‖moment j m β 0 t - cutoffMoment (sectorWindow (N β)) j (2 * Real.pi * m / β) 0 t‖ /
      ‖moment 0 m β 0 t‖) atTop (𝓝 0) := by
  have hκ_pos : 0 < κ := lt_of_le_of_lt (by positivity) hκ
  have hα : 0 < 2 * Real.pi ^ 2 * m := by positivity
  have hgap : ((r : ℝ) - t) ^ 2 / (2 * m) < 2 * Real.pi ^ 2 * m * κ ^ 2 := by
    have h1 : |(r : ℝ) - t| < κ * (2 * Real.pi * m) := (div_lt_iff₀ (by positivity)).mp hκ
    have h2 : |(r : ℝ) - t| ^ 2 < (κ * (2 * Real.pi * m)) ^ 2 :=
      pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
    rw [sq_abs] at h2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  set η := (2 * Real.pi ^ 2 * m * κ ^ 2 - ((r : ℝ) - t) ^ 2 / (2 * m)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  set c2 := η / (2 * κ ^ 2)
  have hc2 : 0 < c2 := by positivity
  set c1 := 2 * Real.pi ^ 2 * m - c2
  have hc1_gap : ((r : ℝ) - t) ^ 2 / (2 * m) + η ≤ c1 * κ ^ 2 := by
    have hmul : c2 * κ ^ 2 = η / 2 := by dsimp only [c2]; field_simp [hκ_pos.ne']
    dsimp only [c1, η] at hmul ⊢; linarith
  have hc1 : 0 < c1 := by
    have : 0 < c1 * κ ^ 2 := lt_of_lt_of_le (by positivity) hc1_gap
    exact pos_of_mul_pos_left this (sq_nonneg κ)
  set c_step := 4 * Real.pi ^ 2 * m * κ
  have hc_step : 0 < c_step := by positivity
  set G := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ j * Real.exp (-c_step * (n : ℝ))
  have hG_nn : 0 ≤ G := tsum_nonneg fun _ => by positivity
  -- Bound `(x + 1)^j * exp(-c2 * κ * x)` uniformly for `x ≥ 0`
  have hpoly_lim : Tendsto (fun x : ℝ => (x + 1) ^ j * Real.exp (-(c2 * κ) * x)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j
    have hlin : Tendsto (fun x : ℝ => (x + 1) * (c2 * κ)) atTop atTop :=
      (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const (by positivity)
    have h2 := (h1.comp hlin).const_mul ((c2 * κ)⁻¹ ^ j * Real.exp (c2 * κ))
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp_def]
    have hne : c2 * κ ≠ 0 := by positivity
    have hc : (c2 * κ)⁻¹ ^ j * (c2 * κ) ^ j = 1 := by rw [← mul_pow, inv_mul_cancel₀ hne, one_pow]
    have he : Real.exp (c2 * κ) * Real.exp (-((x + 1) * (c2 * κ))) = Real.exp (-(c2 * κ) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_pow]
    calc (c2 * κ)⁻¹ ^ j * Real.exp (c2 * κ) *
          ((x + 1) ^ j * (c2 * κ) ^ j * Real.exp (-((x + 1) * (c2 * κ))))
        = ((c2 * κ)⁻¹ ^ j * (c2 * κ) ^ j) * (x + 1) ^ j *
            (Real.exp (c2 * κ) * Real.exp (-((x + 1) * (c2 * κ)))) := by ring
      _ = _ := by rw [hc, he, one_mul]
  obtain ⟨B0, hB0⟩ := eventually_atTop.mp (hpoly_lim.eventually (ge_mem_nhds zero_lt_one))
  set M_poly := max 1 ((max B0 0 + 1) ^ j)
  have hpoly_ub : ∀ x : ℝ, 0 ≤ x → (x + 1) ^ j * Real.exp (-(c2 * κ) * x) ≤ M_poly := fun x hx => by
    by_cases h : B0 ≤ x
    · exact (hB0 x h).trans (le_max_left _ _)
    · push Not at h
      have h1 : (x + 1) ^ j ≤ (max B0 0 + 1) ^ j :=
        pow_le_pow_left₀ (by linarith) (by linarith [le_max_left B0 0]) j
      have h2 : Real.exp (-(c2 * κ) * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
      calc (x + 1) ^ j * Real.exp (-(c2 * κ) * x)
          ≤ (max B0 0 + 1) ^ j * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
        _ = (max B0 0 + 1) ^ j := mul_one _
        _ ≤ M_poly := le_max_right _ _
  -- Final squeeze against `C_tot * β^p * exp(-η * β) → 0`
  set C_tot := 2 * G * M_poly / Real.sqrt (1 / (2 * Real.pi * m))
  have hlim_rhs : Tendsto (fun β : ℝ => C_tot * (β ^ p * Real.exp (-η * β))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
    have h2 := (h1.comp (tendsto_id.atTop_mul_const hη)).const_mul (C_tot * η⁻¹ ^ p)
    rw [mul_zero] at h2
    refine h2.congr fun β => ?_
    simp only [Function.comp_def, id_eq, mul_pow]
    have h1' : η⁻¹ ^ p * η ^ p = 1 := by rw [← mul_pow, inv_mul_cancel₀ hη.ne', one_pow]
    calc C_tot * η⁻¹ ^ p * (β ^ p * η ^ p * Real.exp (-(β * η)))
        = C_tot * (η⁻¹ ^ p * η ^ p) * (β ^ p * Real.exp (-η * β)) := by
          rw [show -(β * η) = -η * β by ring]; ring
      _ = _ := by rw [h1', mul_one]
  refine squeeze_zero' ?_ ?_ hlim_rhs
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1; positivity
  filter_upwards [eventually_ge_atTop (1 : ℝ), hN] with β hβ1 hNκ
  have hβ : 0 < β := by linarith
  have hN_ge : κ * β ≤ (N β : ℝ) := (le_div_iff₀ hβ).mp hNκ
  have hstep : c_step ≤ 2 * (2 * Real.pi ^ 2 * m / β) * (N β : ℝ) := by
    dsimp only [c_step]
    have h1 : 2 * (2 * Real.pi ^ 2 * m / β) * (κ * β) = 4 * Real.pi ^ 2 * m * κ := by
      field_simp [hβ.ne']; ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hN_ge (by positivity)
  have htail := (cutoff_tail_norm_le j (N β) hm hβ t).trans
    (mul_le_mul_of_nonneg_left (geom_tail_bound j (N β) (by positivity) hc_step hstep) zero_le_two)
  obtain ⟨R, hR_eq, hR_ge⟩ := full_moment0_s0_pos hm hβ t r
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge
  have hden_ge : Real.sqrt (1 / (2 * Real.pi * m)) * Real.exp (-β / (2 * m) * ((r : ℝ) - t) ^ 2) ≤
      ‖moment 0 m β 0 t‖ := by
    rw [hR_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.exp_pos _).le).trans hR_ge
    exact div_le_div_of_nonneg_right hβ1 (by positivity)
  -- Split `exp(-(2π²m/β) N²) = exp(-c1 N²/β) * exp(-c2 N²/β)`
  have hexp_bound : ((N β : ℝ) + 1) ^ j * Real.exp (-(2 * Real.pi ^ 2 * m / β) * (N β : ℝ) ^ 2) ≤
      M_poly * Real.exp (-c1 * κ ^ 2 * β) := by
    have hsplit : -(2 * Real.pi ^ 2 * m / β) * (N β : ℝ) ^ 2 =
        -(c2 * ((N β : ℝ) ^ 2 / β)) + -(c1 * ((N β : ℝ) ^ 2 / β)) := by dsimp only [c1]; ring
    rw [hsplit, Real.exp_add, ← mul_assoc]
    have hN2_lin : κ * (N β : ℝ) ≤ (N β : ℝ) ^ 2 / β := by
      rw [le_div_iff₀ hβ]; nlinarith [Nat.cast_nonneg (α := ℝ) (N β)]
    have hN2_quad : κ ^ 2 * β ≤ (N β : ℝ) ^ 2 / β := by
      rw [le_div_iff₀ hβ]
      have hsq : (κ * β) ^ 2 ≤ (N β : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hN_ge 2
      linarith
    have he1 : Real.exp (-(c2 * ((N β : ℝ) ^ 2 / β))) ≤ Real.exp (-(c2 * κ) * (N β : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have he2 : Real.exp (-(c1 * ((N β : ℝ) ^ 2 / β))) ≤ Real.exp (-c1 * κ ^ 2 * β) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : ((N β : ℝ) + 1) ^ j * Real.exp (-(c2 * ((N β : ℝ) ^ 2 / β))) ≤ M_poly :=
      (mul_le_mul_of_nonneg_left he1 (by positivity)).trans
        (hpoly_ub (N β : ℝ) (Nat.cast_nonneg _))
    exact mul_le_mul h1 he2 (Real.exp_pos _).le (by positivity)
  have hnum_ub : ‖moment j m β 0 t - cutoffMoment (sectorWindow (N β)) j (2 * Real.pi * m / β) 0 t‖ ≤
      2 * G * M_poly * Real.exp (-c1 * κ ^ 2 * β) := by
    calc _ ≤ 2 * (G * (((N β : ℝ) + 1) ^ j * Real.exp (-(2 * Real.pi ^ 2 * m / β) * (N β : ℝ) ^ 2))) :=
          htail
      _ ≤ 2 * (G * (M_poly * Real.exp (-c1 * κ ^ 2 * β))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_bound hG_nn) zero_le_two
      _ = _ := by ring
  have hden_pos : 0 < Real.sqrt (1 / (2 * Real.pi * m)) * Real.exp (-β / (2 * m) * ((r : ℝ) - t) ^ 2) :=
    by positivity
  calc β ^ p * ‖moment j m β 0 t - cutoffMoment (sectorWindow (N β)) j (2 * Real.pi * m / β) 0 t‖ /
        ‖moment 0 m β 0 t‖
      ≤ (β ^ p * (2 * G * M_poly * Real.exp (-c1 * κ ^ 2 * β))) /
        (Real.sqrt (1 / (2 * Real.pi * m)) * Real.exp (-β / (2 * m) * ((r : ℝ) - t) ^ 2)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_ub (by positivity)) hden_pos hden_ge
    _ = C_tot * (β ^ p * Real.exp (-(c1 * κ ^ 2 - ((r : ℝ) - t) ^ 2 / (2 * m)) * β)) := by
        dsimp only [C_tot]
        rw [show -(c1 * κ ^ 2 - ((r : ℝ) - t) ^ 2 / (2 * m)) * β =
          (-c1 * κ ^ 2 * β) - (-β / (2 * m) * ((r : ℝ) - t) ^ 2) by ring, Real.exp_sub]
        ring
    _ ≤ C_tot * (β ^ p * Real.exp (-η * β)) := by
        have hC_nn : 0 ≤ C_tot := by positivity
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (by positivity)) hC_nn
        nlinarith

/-- At `t = 1/2, s = 0` fix `m > 0` and `a ≤ 0 ≤ b` with `a < b`. If `N/β ≥ κ` eventually
for a fixed `κ > 1/(4πm)`, the denominator is eventually nonzero, `cutoffVar/β → halfCoefficient m 0`,
`Re χ_glob → -∞` and `χ_loc → c(m) + (b - a) * halfCoefficient m 0 ≠ c(m)`. -/
theorem halfInt_joint_fast_superthreshold {m κ : ℝ} (hm : 0 < m)
    (hκ : 1 / (4 * Real.pi * m) < κ) (N : ℝ → ℕ)
    (hN : ∀ᶠ β in atTop, κ ≤ (N β : ℝ) / β)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a ≠ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0) ∧
    Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β / (β : ℂ)) atTop
      (𝓝 (halfCoefficient m 0)) ∧
    Tendsto (fun β => (globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β).re) atTop atBot ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β a b) atTop
      (𝓝 ((rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * halfCoefficient m 0)) ∧
    (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * halfCoefficient m 0 ≠
      (rotorContactSusceptibility m : ℂ) := by
  have hκ' : |((0 : ℤ) : ℝ) - (1 / 2 : ℝ)| / (2 * Real.pi * m) < κ := by
    rw [Int.cast_zero, zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [show (1 / 2 : ℝ) / (2 * Real.pi * m) = 1 / (4 * Real.pi * m) by ring]
  have hd0 := superthreshold_tail_ratio_tendsto_zero hm hκ' N hN 0 0
  have hd2 := superthreshold_tail_ratio_tendsto_zero hm hκ' N hN 2 0
  simp only [pow_zero, one_mul] at hd0 hd2
  have hM0_ne_full := (connected_scaled_tendsto_half_integer m 0 0 hm (by norm_num)).1
  have hconn_sc := (connected_scaled_tendsto_half_integer m 0 0 hm (by norm_num)).2
  simp only [Int.cast_zero, zero_add] at hM0_ne_full hconn_sc
  have hrat0 : Tendsto (fun β =>
      cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) /
        moment 0 m β 0 (1 / 2)) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun β =>
        (moment 0 m β 0 (1 / 2) -
          cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2)) /
        moment 0 m β 0 (1 / 2)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hd0.congr fun β => (norm_div _ _).symm
    have h1 := hdiff.const_sub (1 : ℂ)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hM0_ne_full] with β hm0
    field_simp [hm0]; ring
  have hM0_ne : ∀ᶠ β in atTop,
      cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 2) ≠ 0 := by
    filter_upwards [hM0_ne_full, hrat0.eventually_ne one_ne_zero] with β hm0 hne hz
    rw [hz, zero_div] at hne; exact hne rfl
  have hm1_full : ∀ β, moment 1 m β 0 (1 / 2) = 0 := fun β => by
    unfold moment
    let f : ℤ → ℂ := fun k => (k : ℂ) ^ 1 * weight (2 * Real.pi * m / β) 0 (1 / 2) k
    let e : ℤ ≃ ℤ := Equiv.neg ℤ
    have h1 : (∑' k : ℤ, f (e k)) = ∑' k : ℤ, f k := e.tsum_eq f
    have h2 : (∑' k : ℤ, f (e k)) = -(∑' k : ℤ, f k) := by
      rw [← tsum_neg]
      refine tsum_congr fun k => ?_
      simp only [f, e, Equiv.neg_apply, halfInt_weight_eq, gaussW, pow_one, Int.cast_neg, neg_sq]
      have hinv : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
        rw [zpow_neg]
        rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show j + j = 2 * j by ring, zpow_mul]; norm_num
        · rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
      rw [hinv]; ring
    exact (mul_eq_zero.mp (by linear_combination h1.symm.trans h2 :
      (2 : ℂ) * (∑' k : ℤ, f k) = 0)).resolve_left two_ne_zero
  have hscaled : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β / (β : ℂ))
      atTop (𝓝 (halfCoefficient m 0)) := by
    have hd2_b : Tendsto (fun β =>
        (moment 2 m β 0 (1 / 2) -
          cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 (1 / 2)) /
        ((β : ℂ) ^ 2 * moment 0 m β 0 (1 / 2))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hd2
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hsq : (1 : ℝ) ≤ β ^ 2 := by nlinarith
      by_cases h0 : ‖moment 0 m β 0 (1 / 2)‖ = 0
      · simp only [h0, mul_zero, div_zero, le_rfl]
      · have hp : 0 < ‖moment 0 m β 0 (1 / 2)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        exact div_le_div_of_nonneg_left (norm_nonneg _) hp (by nlinarith)
    have hnum : Tendsto (fun β =>
        cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 (1 / 2) /
          ((β : ℂ) ^ 2 * moment 0 m β 0 (1 / 2))) atTop (𝓝 (halfCoefficient m 0)) := by
      have h := hconn_sc.sub hd2_b
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hM0_ne_full] with β hβ hm0
      have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      unfold connected
      rw [hm1_full, zero_div, zero_pow two_ne_zero, sub_zero]
      field_simp [hβC, hm0]; ring
    have hq := hnum.div hrat0 one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hM0_ne_full, hM0_ne] with β hβ hm0 hmn
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    dsimp only [Pi.div_apply]
    unfold cutoffVar normVar
    rw [halfInt_moment1_zero, zero_div, zero_pow two_ne_zero, sub_zero]
    field_simp [hβC, hm0, hmn]
  have hre_neg : (halfCoefficient m 0).re < 0 := by
    have heq : halfCoefficient m 0 = ((-((1 / 4 : ℝ) / (4 * Real.pi ^ 2 * m ^ 2)) : ℝ) : ℂ) := by
      unfold halfCoefficient
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      push_cast; ring
    rw [heq, Complex.ofReal_re]
    have : 0 < (1 / 4 : ℝ) / (4 * Real.pi ^ 2 * m ^ 2) := by positivity
    linarith
  have hglob_bot : Tendsto (fun β => (globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β) β).re) atTop atBot := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hscaled
    have hmul : Tendsto (fun β : ℝ =>
        (cutoffVar (sectorWindow (N β)) m 0 (1 / 2) β / (β : ℂ)).re * β) atTop atBot :=
      Filter.Tendsto.neg_mul_atTop hre_neg hre tendsto_id
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [globalSusc_eq _ _ hβ, Complex.div_ofReal_re, div_mul_cancel₀ _ hβ.ne']
  have hloc := localWindow_tendsto_of_scaled (rotorContactSusceptibility m) hscaled ha hb
  have hne : (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * halfCoefficient m 0 ≠
      (rotorContactSusceptibility m : ℂ) := by
    intro h
    have h0 : ((b - a : ℝ) : ℂ) * halfCoefficient m 0 = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with hba | hhc
    · exact hab (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hba)).symm
    · exact sumFirst_half_coefficient_ne_zero m 0 hm (by norm_num) hhc
  exact ⟨hM0_ne, hscaled, hglob_bot, hloc, hne⟩

/-- For `m > 0` and `|t - r| < 1/2` with integer `r`, some `C > 0` gives the eventual bound
`‖moment 1 m β 0 t / moment 0 m β 0 t‖ ≤ C * β`. -/
lemma moment1_div_moment0_bound {m t : ℝ} {r : ℤ} (hm : 0 < m) (ht : |t - (r : ℝ)| < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β in atTop,
      ‖moment 1 m β 0 t / moment 0 m β 0 t‖ ≤ C * β := by
  have himg := image_moment_limits m 0 t r hm ht
  have h0_lim := himg.1
  have h1_lim := himg.2.1
  refine ⟨(|(r : ℝ) - t| + 1) / (2 * Real.pi * m), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    h0_lim.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
    (tendsto_zero_iff_norm_tendsto_zero.mp h1_lim).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with β hβ h0b h1b
  have h0_ge : (1 / 2 : ℝ) ≤ ‖imageMoment 0 m β 0 t r‖ := by
    rw [dist_eq_norm] at h0b
    have htri := norm_sub_norm_le (1 : ℂ) (imageMoment 0 m β 0 t r)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have h0_ne : imageMoment 0 m β 0 t r ≠ 0 := fun hz => by rw [hz, norm_zero] at h0_ge; linarith
  set a := 2 * Real.pi * m / β
  have ha : 0 < a := by positivity
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hπC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  -- Relate `moment j m β 0 t` to `thetaMoment j t (I * a)` and `imageMoment j` to dual `thetaMoment`
  have hwind : ∀ j : ℕ, moment j m β 0 t = thetaMoment j (t : ℂ) (Complex.I * (a : ℂ)) := fun j => by
    unfold moment thetaMoment jacobiTheta₂_term weight
    refine tsum_congr fun k => ?_
    congr 2; dsimp only [a]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have himage : ∀ j : ℕ, imageMoment j m β 0 t r =
      thetaMoment j (-Complex.I / (a : ℂ) * ((t : ℂ) - (r : ℂ))) (Complex.I / (a : ℂ)) := fun j => by
    unfold imageMoment thetaMoment
    let e : ℤ ≃ ℤ := Equiv.addRight r
    rw [← e.tsum_eq]
    refine tsum_congr fun n => ?_
    change (((n + r : ℤ) : ℂ) - (r : ℂ)) ^ j * _ = (n : ℂ) ^ j * jacobiTheta₂_term n _ _
    unfold jacobiTheta₂_term
    push_cast
    rw [add_sub_cancel_right]
    congr 2
    have hdiv : (Real.pi : ℂ) / (a : ℂ) = (β : ℂ) / (2 * (m : ℂ)) := by
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
      have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
      dsimp only [a]; push_cast; field_simp [hπC, hmC, hβC]
    simp only [mul_zero, zero_mul, add_zero]
    have h1 : (2 * ↑Real.pi * Complex.I * ↑n * (-Complex.I / ↑a * (↑t - ↑r)) +
        ↑Real.pi * Complex.I * ↑n ^ 2 * (Complex.I / ↑a)) =
        -((Real.pi : ℂ) / ↑a) * ((n : ℂ) ^ 2 + 2 * (n : ℂ) * ((r : ℂ) - ↑t)) := by
      field_simp [haC]; ring_nf; rw [Complex.I_sq]; ring
    rw [h1, hdiv]
    have he_n : (e n : ℤ) = n + r := rfl
    rw [he_n]; push_cast; ring
  -- Differentiate `theta_transform_centered` at `w = (t : ℂ)` (following T001_16's `let`-structure)
  let D : ℂ := 2 * ↑Real.pi * Complex.I
  let v : ℂ := -Complex.I / (a : ℂ)
  let q : ℂ := -↑Real.pi / (a : ℂ)
  let c : ℂ := 1 / (a : ℂ) ^ (1 / 2 : ℂ)
  let L (w : ℂ) : ℂ := 2 * q * (w - (r : ℂ))
  let P (w : ℂ) : ℂ := c * Complex.exp (q * (w - (r : ℂ)) ^ 2)
  let T (j : ℕ) (w : ℂ) : ℂ := thetaMoment j w (Complex.I * (a : ℂ))
  let U (j : ℕ) (w : ℂ) : ℂ := thetaMoment j (v * (w - (r : ℂ))) (Complex.I / (a : ℂ))
  have hτ1 : 0 < (Complex.I * (a : ℂ)).im := by simp [ha]
  have hτ2 : 0 < (Complex.I / (a : ℂ)).im := by simpa using one_div_pos.mpr ha
  have hT0 : HasDerivAt (T 0) (D * T 1 (t : ℂ)) (t : ℂ) := hasDerivAt_thetaMoment 0 (t : ℂ) _ hτ1
  have hU0 : HasDerivAt (U 0) (v * D * U 1 (t : ℂ)) (t : ℂ) := by
    have hw : HasDerivAt (fun y : ℂ => v * (y - (r : ℂ))) v (t : ℂ) := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id (t : ℂ)).sub_const (r : ℂ)).const_mul v)
    have h := (hasDerivAt_thetaMoment 0 (v * ((t : ℂ) - (r : ℂ))) _ hτ2).comp (t : ℂ) hw
    exact h.congr_deriv (by dsimp only [D, U]; ring)
  have hP : HasDerivAt P (P (t : ℂ) * L (t : ℂ)) (t : ℂ) := by
    have h : HasDerivAt (fun y : ℂ => q * (y - (r : ℂ)) ^ 2) (L (t : ℂ)) (t : ℂ) := by
      refine ((((hasDerivAt_id (t : ℂ)).sub_const (r : ℂ)).pow 2).const_mul q).congr_deriv ?_
      simp only [L, id_eq, Nat.reduceSub, pow_one, mul_one]; ring
    exact (h.cexp.const_mul c).congr_deriv (by dsimp only [P]; ring)
  have h0_eq : ∀ w : ℂ, T 0 w = P w * U 0 w := fun w => by
    have hsq : ((r : ℂ) - w) ^ 2 = (w - (r : ℂ)) ^ 2 := by ring
    simpa only [T, U, P, c, q, v, hsq] using theta_transform_centered a ha w r
  have h1_eq : D * T 1 (t : ℂ) = P (t : ℂ) * (L (t : ℂ) * U 0 (t : ℂ) + v * D * U 1 (t : ℂ)) := by
    have he := hT0.unique ((hP.mul hU0).congr_of_eventuallyEq (Eventually.of_forall h0_eq))
    linear_combination he
  have hP_ne : P (t : ℂ) ≠ 0 :=
    mul_ne_zero (one_div_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl haC))) (Complex.exp_ne_zero _)
  have hU0_ne : U 0 (t : ℂ) ≠ 0 := by dsimp only [U, v]; rwa [← himage 0]
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπC) Complex.I_ne_zero
  have hratio_eq : moment 1 m β 0 t / moment 0 m β 0 t =
      -Complex.I / (a : ℂ) * (((r : ℂ) - (t : ℂ)) + imageMoment 1 m β 0 t r / imageMoment 0 m β 0 t r) := by
    rw [hwind 1, hwind 0, himage 1, himage 0]
    change T 1 (t : ℂ) / T 0 (t : ℂ) = v * (((r : ℂ) - (t : ℂ)) + U 1 (t : ℂ) / U 0 (t : ℂ))
    have h1norm : D * (T 1 (t : ℂ) / T 0 (t : ℂ)) = L (t : ℂ) + v * D * (U 1 (t : ℂ) / U 0 (t : ℂ)) := by
      rw [← mul_div_assoc, h1_eq, h0_eq (t : ℂ)]
      field_simp [hP_ne, hU0_ne]
    apply mul_left_cancel₀ hD_ne
    rw [h1norm]
    have hLD : L (t : ℂ) = D * v * ((r : ℂ) - (t : ℂ)) := by
      dsimp only [L, D, v, q]; field_simp [haC]; ring_nf; rw [Complex.I_sq]; ring
    rw [hLD]; ring
  rw [hratio_eq, norm_mul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ha]
  have hsum_le : ‖((r : ℂ) - (t : ℂ)) + imageMoment 1 m β 0 t r / imageMoment 0 m β 0 t r‖ ≤
      |(r : ℝ) - t| + 1 := by
    calc _ ≤ ‖((r : ℂ) - (t : ℂ))‖ + ‖imageMoment 1 m β 0 t r / imageMoment 0 m β 0 t r‖ :=
          norm_add_le _ _
      _ = |(r : ℝ) - t| + ‖imageMoment 1 m β 0 t r‖ / ‖imageMoment 0 m β 0 t r‖ := by
          rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            norm_div]
      _ ≤ |(r : ℝ) - t| + (1 / 2) / (1 / 2) :=
          add_le_add le_rfl (div_le_div₀ (by positivity) h1b.le (by norm_num) h0_ge)
      _ = |(r : ℝ) - t| + 1 := by norm_num
  calc 1 / a * ‖((r : ℂ) - (t : ℂ)) + imageMoment 1 m β 0 t r / imageMoment 0 m β 0 t r‖
      ≤ 1 / a * (|(r : ℝ) - t| + 1) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (|(r : ℝ) - t| + 1) / (2 * Real.pi * m) * β := by dsimp only [a]; field_simp [hβ.ne']

/-- Fix `m > 0`, `a ≤ 0 ≤ b` and an integer `r` with `|t - r| < 1/2`. If `N/β ≥ κ`
eventually for a fixed `κ > |r-t|/(2πm)` at zero shift, the denominator is eventually
nonzero and both susceptibilities tend to `c(m)`. -/
theorem nonHalfInt_fast_superthreshold {m t κ : ℝ} {r : ℤ} (hm : 0 < m)
    (ht : |t - (r : ℝ)| < 1 / 2) (hκ : |(r : ℝ) - t| / (2 * Real.pi * m) < κ)
    (N : ℝ → ℕ) (hN : ∀ᶠ β in atTop, κ ≤ (N β : ℝ) / β)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have hfull_conn := connected_tendsto_contact m 0 t r hm ht
  have hM0_full_ne := hfull_conn.1
  have hconn_lim := hfull_conn.2
  obtain ⟨C1, hC1, hM1_ub⟩ := moment1_div_moment0_bound hm ht
  have hd0 := superthreshold_tail_ratio_tendsto_zero hm hκ N hN 0 2
  have hd1 := superthreshold_tail_ratio_tendsto_zero hm hκ N hN 1 1
  have hd2 := superthreshold_tail_ratio_tendsto_zero hm hκ N hN 2 0
  simp only [pow_zero, one_mul, pow_one] at hd1 hd2
  -- `Δ₀ / M₀ → 0`, `β * Δ₀ / M₀ → 0`, `β² * Δ₀ / M₀ → 0`
  have hD0_0 : Tendsto (fun β =>
      (moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t) /
        moment 0 m β 0 t) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hd0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
    rw [norm_div]
    have h1 : 1 ≤ β ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (moment 0 m β 0 t -
      cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t)]) (norm_nonneg _)
  have hrat0 : Tendsto (fun β =>
      cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t / moment 0 m β 0 t)
      atTop (𝓝 1) := by
    have h1 := hD0_0.const_sub (1 : ℂ); rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hM0_full_ne] with β hm0; field_simp [hm0]; ring
  have hM0_ne : ∀ᶠ β in atTop,
      cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t ≠ 0 := by
    filter_upwards [hM0_full_ne, hrat0.eventually_ne one_ne_zero] with β hm0 hne hz
    rw [hz, zero_div] at hne; exact hne rfl
  -- Show `cutoffVar - connected → 0`
  have hdiff_var : Tendsto (fun β =>
      cutoffVar (sectorWindow (N β)) m 0 t β - connected m β 0 t) atTop (𝓝 0) := by
    -- `M₂/M₀ = β * connected + (M₁/M₀)²` is `O(β²)`
    have hM2_ub : ∀ᶠ β in atTop, ‖moment 2 m β 0 t / moment 0 m β 0 t‖ ≤
        (rotorContactSusceptibility m + 1 + C1 ^ 2) * β ^ 2 := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), hM0_full_ne, hM1_ub,
        hconn_lim.eventually (Metric.ball_mem_nhds (rotorContactSusceptibility m : ℂ) zero_lt_one)]
        with β hβ1 hm0 hm1 hcb
      have hβ : 0 < β := by linarith
      have hc_le : ‖connected m β 0 t‖ ≤ rotorContactSusceptibility m + 1 := by
        rw [dist_eq_norm] at hcb
        have htri := norm_sub_norm_le (connected m β 0 t) (rotorContactSusceptibility m : ℂ)
        have hcpos : 0 < rotorContactSusceptibility m := by unfold rotorContactSusceptibility; positivity
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos] at htri; linarith
      have hrel : moment 2 m β 0 t / moment 0 m β 0 t =
          (β : ℂ) * connected m β 0 t + (moment 1 m β 0 t / moment 0 m β 0 t) ^ 2 := by
        unfold connected
        have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
        field_simp [hβC, hm0]; ring
      rw [hrel]
      calc _ ≤ ‖(β : ℂ) * connected m β 0 t‖ + ‖(moment 1 m β 0 t / moment 0 m β 0 t) ^ 2‖ :=
            norm_add_le _ _
        _ = β * ‖connected m β 0 t‖ + ‖moment 1 m β 0 t / moment 0 m β 0 t‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, norm_pow]
        _ ≤ β * (rotorContactSusceptibility m + 1) + (C1 * β) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hc_le hβ.le
            have h2 := pow_le_pow_left₀ (norm_nonneg _) hm1 2
            linarith
        _ ≤ (rotorContactSusceptibility m + 1 + C1 ^ 2) * β ^ 2 := by
            have hsq : β ≤ β ^ 2 := by nlinarith
            have hcp : 0 ≤ rotorContactSusceptibility m + 1 := by
              unfold rotorContactSusceptibility; positivity
            nlinarith
    -- Part A: `(M₂^N / M₀^N - M₂ / M₀) / β → 0`
    have hpart2 : Tendsto (fun β =>
        (cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t /
          cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t -
         moment 2 m β 0 t / moment 0 m β 0 t) / (β : ℂ)) atTop (𝓝 0) := by
      set C2 := rotorContactSusceptibility m + 1 + C1 ^ 2
      have hC2_nn : 0 ≤ C2 := by dsimp only [C2]; unfold rotorContactSusceptibility; positivity
      have hlim_ub : Tendsto (fun β => 2 * (β ^ 0 * ‖moment 2 m β 0 t -
          cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖ +
          C2 * (β ^ 2 * ‖moment 0 m β 0 t -
          cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖)))
          atTop (𝓝 0) := by
        have h := (hd2.add (hd0.const_mul C2)).const_mul 2
        rw [mul_zero, add_zero, mul_zero] at h
        simpa only [pow_zero, one_mul] using h
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_ub
      filter_upwards [eventually_ge_atTop (1 : ℝ), hM0_full_ne, hM0_ne, hM2_ub,
        hrat0.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
        with β hβ1 hm0 hmn hm2 hrb
      have hβ : 0 < β := by linarith
      have hrat_ge : (1 / 2 : ℝ) ≤ ‖cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t /
          moment 0 m β 0 t‖ := by
        rw [dist_eq_norm] at hrb
        have htri := norm_sub_norm_le (1 : ℂ)
          (cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t / moment 0 m β 0 t)
        rw [norm_one, norm_sub_rev] at htri; linarith
      have halg : (cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t /
            cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t -
            moment 2 m β 0 t / moment 0 m β 0 t) / (β : ℂ) =
          (-(moment 2 m β 0 t - cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t) /
              moment 0 m β 0 t +
            (moment 2 m β 0 t / moment 0 m β 0 t) *
              ((moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t) /
                moment 0 m β 0 t)) /
          ((β : ℂ) * (cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t /
            moment 0 m β 0 t)) := by
        have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
        field_simp [hβC, hm0, hmn]; ring
      rw [halg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
      have hden_ge : (1 / 2 : ℝ) ≤ β * ‖cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t /
          moment 0 m β 0 t‖ := by nlinarith
      have hnum_le : ‖-(moment 2 m β 0 t - cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t) /
            moment 0 m β 0 t +
          (moment 2 m β 0 t / moment 0 m β 0 t) *
            ((moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t) /
              moment 0 m β 0 t)‖ ≤
          ‖moment 2 m β 0 t - cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t‖ /
            ‖moment 0 m β 0 t‖ +
          C2 * (β ^ 2 * ‖moment 0 m β 0 t -
            cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖) := by
        calc _ ≤ ‖-(moment 2 m β 0 t - cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t) /
              moment 0 m β 0 t‖ +
            ‖(moment 2 m β 0 t / moment 0 m β 0 t) *
              ((moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t) /
                moment 0 m β 0 t)‖ := norm_add_le _ _
          _ = ‖moment 2 m β 0 t - cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t‖ /
                ‖moment 0 m β 0 t‖ +
              ‖moment 2 m β 0 t / moment 0 m β 0 t‖ *
                (‖moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ /
                  ‖moment 0 m β 0 t‖) := by rw [norm_div, norm_neg, norm_mul]; congr 2; exact norm_div _ _
          _ ≤ _ := by
              have h1 : ‖moment 2 m β 0 t / moment 0 m β 0 t‖ *
                  (‖moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ /
                    ‖moment 0 m β 0 t‖) ≤
                  (C2 * β ^ 2) *
                  (‖moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ /
                    ‖moment 0 m β 0 t‖) :=
                mul_le_mul_of_nonneg_right hm2 (div_nonneg (norm_nonneg _) (norm_nonneg _))
              linarith [show C2 * β ^ 2 * (‖moment 0 m β 0 t -
                cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖) =
                C2 * (β ^ 2 * ‖moment 0 m β 0 t -
                cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖) by ring]
      calc _ ≤ (‖moment 2 m β 0 t - cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t‖ /
              ‖moment 0 m β 0 t‖ +
            C2 * (β ^ 2 * ‖moment 0 m β 0 t -
              cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖)) /
            (1 / 2) := div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
        _ = _ := by simp only [pow_zero, one_mul]; ring
    -- Part B: `β * ‖M₁^N / M₀^N - M₁ / M₀‖ → 0` ⇒ `((M₁^N/M₀^N)² - (M₁/M₀)²) / β → 0`
    have hdiff1_b : Tendsto (fun β => β *
        ‖cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t /
          cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t -
         moment 1 m β 0 t / moment 0 m β 0 t‖) atTop (𝓝 0) := by
      have hlim_ub : Tendsto (fun β => 2 * (β * ‖moment 1 m β 0 t -
          cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖ +
          C1 * (β ^ 2 * ‖moment 0 m β 0 t -
          cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖)))
          atTop (𝓝 0) := by
        have h := (hd1.add (hd0.const_mul C1)).const_mul 2
        rw [mul_zero, add_zero, mul_zero] at h; exact h
      refine squeeze_zero' ?_ ?_ hlim_ub
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1; positivity
      filter_upwards [eventually_ge_atTop (1 : ℝ), hM0_full_ne, hM0_ne, hM1_ub,
        hrat0.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
        with β hβ1 hm0 hmn hm1 hrb
      have hβ : 0 < β := by linarith
      have hrat_ge : (1 / 2 : ℝ) ≤ ‖cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t /
          moment 0 m β 0 t‖ := by
        rw [dist_eq_norm] at hrb
        have htri := norm_sub_norm_le (1 : ℂ)
          (cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t / moment 0 m β 0 t)
        rw [norm_one, norm_sub_rev] at htri; linarith
      have halg : cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t /
            cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t -
            moment 1 m β 0 t / moment 0 m β 0 t =
          (-(moment 1 m β 0 t - cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t) /
              moment 0 m β 0 t +
            (moment 1 m β 0 t / moment 0 m β 0 t) *
              ((moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t) /
                moment 0 m β 0 t)) /
          (cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t / moment 0 m β 0 t) := by
        field_simp [hm0, hmn]; ring
      rw [halg, norm_div]
      have hnum_le : ‖-(moment 1 m β 0 t - cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t) /
            moment 0 m β 0 t +
          (moment 1 m β 0 t / moment 0 m β 0 t) *
            ((moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t) /
              moment 0 m β 0 t)‖ ≤
          ‖moment 1 m β 0 t - cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t‖ /
            ‖moment 0 m β 0 t‖ +
          (C1 * β) * (‖moment 0 m β 0 t -
            cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖) := by
        calc _ ≤ ‖-(moment 1 m β 0 t - cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t) /
              moment 0 m β 0 t‖ +
            ‖(moment 1 m β 0 t / moment 0 m β 0 t) *
              ((moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t) /
                moment 0 m β 0 t)‖ := norm_add_le _ _
          _ = ‖moment 1 m β 0 t - cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t‖ /
                ‖moment 0 m β 0 t‖ +
              ‖moment 1 m β 0 t / moment 0 m β 0 t‖ *
                (‖moment 0 m β 0 t - cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ /
                  ‖moment 0 m β 0 t‖) := by rw [norm_div, norm_neg, norm_mul]; congr 2; exact norm_div _ _
          _ ≤ _ := by
              have hdiv_nn : 0 ≤ ‖moment 0 m β 0 t -
                  cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ /
                  ‖moment 0 m β 0 t‖ := by positivity
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hm1 hdiv_nn)
      have hdiv_le := div_le_div₀ (by positivity) hnum_le (by norm_num) hrat_ge
      calc β * _ ≤ β * ((‖moment 1 m β 0 t - cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t‖ /
              ‖moment 0 m β 0 t‖ +
            (C1 * β) * (‖moment 0 m β 0 t -
              cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t‖ / ‖moment 0 m β 0 t‖)) /
            (1 / 2)) := mul_le_mul_of_nonneg_left hdiv_le hβ.le
        _ = _ := by ring
    have hpart1 : Tendsto (fun β =>
        ((cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t /
            cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t) ^ 2 -
          (moment 1 m β 0 t / moment 0 m β 0 t) ^ 2) / (β : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun β => (2 * C1 + 1) * (β *
          ‖cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t /
            cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t -
           moment 1 m β 0 t / moment 0 m β 0 t‖)) atTop (𝓝 0) := by
        have h := hdiff1_b.const_mul (2 * C1 + 1); rw [mul_zero] at h; exact h
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [eventually_ge_atTop (1 : ℝ), hM1_ub,
        hdiff1_b.eventually (ge_mem_nhds zero_lt_one)] with β hβ1 hm1 hd1le
      have hβ : 0 < β := by linarith
      set u := cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t /
        cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t
      set v := moment 1 m β 0 t / moment 0 m β 0 t
      have huv_le : ‖u - v‖ ≤ 1 := by nlinarith [norm_nonneg (u - v)]
      have hsum_le : ‖u + v‖ ≤ (2 * C1 + 1) * β := by
        have hu : ‖u‖ ≤ ‖v‖ + 1 := by linarith [norm_sub_norm_le u v]
        calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le _ _
          _ ≤ 2 * (C1 * β) + 1 := by linarith
          _ ≤ (2 * C1 + 1) * β := by nlinarith
      rw [show (u ^ 2 - v ^ 2) / (β : ℂ) = ((u - v) * (u + v)) / (β : ℂ) by ring,
        norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ]
      calc ‖u - v‖ * ‖u + v‖ / β ≤ ‖u - v‖ * ((2 * C1 + 1) * β) / β :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)) hβ.le
        _ = (2 * C1 + 1) * ‖u - v‖ := by field_simp [hβ.ne']
        _ ≤ (2 * C1 + 1) * (β * ‖u - v‖) := by
            have : ‖u - v‖ ≤ β * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
            nlinarith
    have hcomb := hpart2.sub hpart1
    rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hM0_full_ne, hM0_ne] with β hβ hm0 hmn
    unfold cutoffVar normVar connected
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    field_simp [hβC, hm0, hmn]; ring
  have hv : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 t β) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
    have h := hdiff_var.add hconn_lim
    rw [zero_add] at h
    exact h.congr fun β => sub_add_cancel _ _
  exact ⟨hM0_ne, globalSusc_tendsto _ hv, localWindow_tendsto _ (scaled_tendsto_zero hv) ha hb⟩

/-! ## Section 5: Unbounded Non-Integer Cutoffs (Odd/Even Rationals & Irrationals) -/

/-- If `sin(π t (2N + 1)) = 0`, then `cos(π t) ≠ 0` (since `cos(π t) = 0` forces `|sin(π t (2N+1))| = 1`). -/
lemma cos_pi_mul_ne_zero_of_sin_odd_eq_zero {t : ℝ} {N : ℕ}
    (hsin : Real.sin (Real.pi * t * (2 * (N : ℝ) + 1)) = 0) :
    Real.cos (Real.pi * t) ≠ 0 := by
  intro hc
  have hsq : Real.sin (Real.pi * t) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (Real.pi * t); rw [hc] at this; linarith
  have hs_ne : Real.sin (Real.pi * t) ≠ 0 := fun hz => by rw [hz] at hsq; norm_num at hsq
  have h2c : Real.cos (2 * Real.pi * t) = -1 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul, hc]; ring
  have h2s : Real.sin (2 * Real.pi * t) = 0 := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.sin_two_mul, hc]; ring
  have hind : ∀ k : ℕ, Real.sin (Real.pi * t * (2 * (k : ℝ) + 1)) =
      (-1 : ℝ) ^ k * Real.sin (Real.pi * t) := fun k => by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [show Real.pi * t * (2 * ((n + 1 : ℕ) : ℝ) + 1) =
        Real.pi * t * (2 * (n : ℝ) + 1) + 2 * Real.pi * t by push_cast; ring,
        Real.sin_add, h2c, h2s, ih, pow_succ]; ring
  have hN := hind N
  rw [hsin] at hN
  have hpow_ne : (-1 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  exact (mul_ne_zero hpow_ne hs_ne) hN.symm

/-- Triple Abel summation bound for the `g0` remainder when `N = m + 2 ≥ 2`, `a ≥ 0` and `sin(π t) ≠ 0`. -/
lemma g0_abel_rem_triple_bound (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) {a : ℝ} (ha : 0 ≤ a)
    (m : ℕ) :
    |∑ k ∈ Finset.range (m + 2),
        (g0 a (k : ℝ) - g0 a ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ) -
      (g0 a ((m + 1 : ℕ) : ℝ) - g0 a ((m + 2 : ℕ) : ℝ)) * fejerQ t ((m + 1 : ℕ) : ℤ)| ≤
      (1 / (2 * Real.sin (Real.pi * t) ^ 2)) * (2 * a) +
      (1 / (4 * |Real.sin (Real.pi * t)| ^ 3)) *
        (2 * (2 * a + 4 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 2) ^ 2) +
          ((m + 2 : ℕ) : ℝ) * (12 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 3) +
            8 * a ^ 3 * (((m + 2 : ℕ) : ℝ) + 3) ^ 3)) := by
  set CQ := 1 / (2 * Real.sin (Real.pi * t) ^ 2)
  set CT := 1 / (4 * |Real.sin (Real.pi * t)| ^ 3)
  have hCQ : 0 ≤ CQ := by positivity
  have hCT : 0 ≤ CT := by positivity
  set d1 : ℕ → ℝ := fun k => g0 a (k : ℝ) - g0 a ((k + 1 : ℕ) : ℝ)
  set d2 : ℕ → ℝ := fun k => d1 k - d1 (k + 1)
  have hab1 := abel_sum_range d1 (fun k => dirichletK t (k : ℤ)) (fejerQ t)
    (fun k => fejerQ_step t ht k) (m + 1)
  have hab2 := abel_sum_range d2 (fun k => fejerQ t (k : ℤ)) (fejerT t)
    (fun k => fejerT_step t ht k) m
  have hsum_eq : ∑ k ∈ Finset.range (m + 2), d1 k * dirichletK t (k : ℤ) -
      d1 (m + 1) * fejerQ t ((m + 1 : ℕ) : ℤ) =
      -d1 0 * fejerQ t (-1) +
        (d2 m * fejerT t (m : ℤ) - d2 0 * fejerT t (-1) +
          ∑ k ∈ Finset.range m, (d2 k - d2 (k + 1)) * fejerT t (k : ℤ)) := by
    rw [hab1, hab2]; ring
  rw [show ∑ k ∈ Finset.range (m + 2),
        (g0 a (k : ℝ) - g0 a ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ) -
      (g0 a ((m + 1 : ℕ) : ℝ) - g0 a ((m + 2 : ℕ) : ℝ)) * fejerQ t ((m + 1 : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (m + 2), d1 k * dirichletK t (k : ℤ) -
      d1 (m + 1) * fejerQ t ((m + 1 : ℕ) : ℤ) from rfl, hsum_eq]
  have hd1_0 : |d1 0| ≤ 2 * a := by
    have h := abs_diff1_le (a := (0 : ℝ)) (M := 2 * a) (fun x _ => hasDerivAt_g0 a x) (fun x hx => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
        abs_of_nonneg ha, abs_of_nonneg hx.1]
      calc 2 * a * x * Real.exp (-a * x ^ 2) ≤ (2 * a * 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity))
              (exp_neg_sq_le_one ha x) (Real.exp_pos _).le (by positivity)
        _ = 2 * a := by ring)
    simpa [d1] using h
  have hd2_le : ∀ k ≤ m, |d2 k| ≤ 2 * a + 4 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 2) ^ 2 := fun k hk => by
    have h := abs_diff2_le (a := (k : ℝ))
      (M := 2 * a + 4 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 2) ^ 2)
      (fun x _ => hasDerivAt_g0 a x) (fun x _ => hasDerivAt_g0_d1 a x) (fun x hx => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hx0 : 0 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
        have hxm : x ≤ ((m + 2 : ℕ) : ℝ) + 2 := by
          have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
          push_cast; linarith [hx.2]
        have hsq : x ^ 2 ≤ (((m + 2 : ℕ) : ℝ) + 2) ^ 2 := pow_le_pow_left₀ hx0 hxm 2
        have habs : |-2 * a + 4 * a ^ 2 * x ^ 2| ≤ 2 * a + 4 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 2) ^ 2 := by
          calc _ ≤ |-2 * a| + |4 * a ^ 2 * x ^ 2| := abs_add_le _ _
            _ = 2 * a + 4 * a ^ 2 * x ^ 2 := by
                rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg ha, abs_of_nonneg (by positivity)]
            _ ≤ _ := by nlinarith [sq_nonneg a]
        calc _ ≤ (2 * a + 4 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 2) ^ 2) * 1 :=
              mul_le_mul habs (exp_neg_sq_le_one ha x) (Real.exp_pos _).le (by positivity)
          _ = _ := mul_one _)
    have heq : d2 k = g0 a (k : ℝ) - 2 * g0 a ((k : ℝ) + 1) + g0 a ((k : ℝ) + 2) := by
      dsimp only [d2, d1]; push_cast; ring
    rw [heq]; exact h
  have hd3_le : ∀ k < m, |d2 k - d2 (k + 1)| ≤
      12 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 3) + 8 * a ^ 3 * (((m + 2 : ℕ) : ℝ) + 3) ^ 3 := fun k hk => by
    have h := abs_diff3_le (a := (k : ℝ))
      (M := 12 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 3) + 8 * a ^ 3 * (((m + 2 : ℕ) : ℝ) + 3) ^ 3)
      (fun x _ => hasDerivAt_g0 a x) (fun x _ => hasDerivAt_g0_d1 a x)
      (fun x _ => hasDerivAt_g0_d2 a x) (fun x hx => by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have hx0 : 0 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
        have hxm : x ≤ ((m + 2 : ℕ) : ℝ) + 3 := by
          have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.le
          push_cast; linarith [hx.2]
        have h3 : x ^ 3 ≤ (((m + 2 : ℕ) : ℝ) + 3) ^ 3 := pow_le_pow_left₀ hx0 hxm 3
        have habs : |12 * a ^ 2 * x - 8 * a ^ 3 * x ^ 3| ≤
            12 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 3) + 8 * a ^ 3 * (((m + 2 : ℕ) : ℝ) + 3) ^ 3 := by
          calc _ ≤ |12 * a ^ 2 * x| + |8 * a ^ 3 * x ^ 3| := abs_sub _ _
            _ = 12 * a ^ 2 * x + 8 * a ^ 3 * x ^ 3 := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
            _ ≤ _ := by
                have h1' : 12 * a ^ 2 * x ≤ 12 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 3) :=
                  mul_le_mul_of_nonneg_left hxm (by positivity)
                have h2' : 8 * a ^ 3 * x ^ 3 ≤ 8 * a ^ 3 * (((m + 2 : ℕ) : ℝ) + 3) ^ 3 :=
                  mul_le_mul_of_nonneg_left h3 (by positivity)
                linarith
        calc _ ≤ (12 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 3) +
                8 * a ^ 3 * (((m + 2 : ℕ) : ℝ) + 3) ^ 3) * 1 :=
              mul_le_mul habs (exp_neg_sq_le_one ha x) (Real.exp_pos _).le (by positivity)
          _ = _ := mul_one _)
    have heq : d2 k - d2 (k + 1) =
        g0 a (k : ℝ) - 3 * g0 a ((k : ℝ) + 1) + 3 * g0 a ((k : ℝ) + 2) - g0 a ((k : ℝ) + 3) := by
      dsimp only [d2, d1]; push_cast; ring
    rw [heq]; exact h
  have ht0 : |-d1 0 * fejerQ t (-1)| ≤ CQ * (2 * a) := by
    rw [abs_mul, abs_neg, mul_comm CQ]
    exact mul_le_mul hd1_0 (abs_fejerQ_le t _) (abs_nonneg _) (by positivity)
  have htm : |d2 m * fejerT t (m : ℤ)| ≤ CT * (2 * a + 4 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 2) ^ 2) := by
    rw [abs_mul, mul_comm CT]
    exact mul_le_mul (hd2_le m le_rfl) (abs_fejerT_le t _) (abs_nonneg _) (by positivity)
  have ht20 : |d2 0 * fejerT t (-1)| ≤ CT * (2 * a + 4 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 2) ^ 2) := by
    rw [abs_mul, mul_comm CT]
    exact mul_le_mul (hd2_le 0 (Nat.zero_le m)) (abs_fejerT_le t _) (abs_nonneg _) (by positivity)
  have hts : |∑ k ∈ Finset.range m, (d2 k - d2 (k + 1)) * fejerT t (k : ℤ)| ≤
      CT * (((m + 2 : ℕ) : ℝ) * (12 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 3) +
        8 * a ^ 3 * (((m + 2 : ℕ) : ℝ) + 3) ^ 3)) := by
    calc _ ≤ ∑ k ∈ Finset.range m, |(d2 k - d2 (k + 1)) * fejerT t (k : ℤ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range m,
            (12 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 3) + 8 * a ^ 3 * (((m + 2 : ℕ) : ℝ) + 3) ^ 3) * CT := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul]
          exact mul_le_mul (hd3_le k (Finset.mem_range.mp hk)) (abs_fejerT_le t _)
            (abs_nonneg _) (by positivity)
      _ = CT * ((m : ℝ) * (12 * a ^ 2 * (((m + 2 : ℕ) : ℝ) + 3) +
            8 * a ^ 3 * (((m + 2 : ℕ) : ℝ) + 3) ^ 3)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)) hCT
  have h1 := abs_add_le (-d1 0 * fejerQ t (-1))
    (d2 m * fejerT t (m : ℤ) - d2 0 * fejerT t (-1) +
      ∑ k ∈ Finset.range m, (d2 k - d2 (k + 1)) * fejerT t (k : ℤ))
  have h2 := abs_add_le (d2 m * fejerT t (m : ℤ) - d2 0 * fejerT t (-1))
    (∑ k ∈ Finset.range m, (d2 k - d2 (k + 1)) * fejerT t (k : ℤ))
  have h3 := abs_sub (d2 m * fejerT t (m : ℤ)) (d2 0 * fejerT t (-1))
  linarith

/-- Leading term of `M₁^N / N` for `m > 0`, `sin(πt) ≠ 0`, `N → ∞`
and a finite limit of `N/√β`, including zero. -/
lemma moment1_div_N_asymp_nonint {m t lam : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hN_inf : Tendsto N atTop atTop)
    (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam)) :
    Tendsto (fun β => cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t / (N β : ℂ) -
        Complex.I * ((2 * sinKernelB t (N β : ℤ) *
          Real.exp (-(2 * Real.pi ^ 2 * m) * ((N β : ℝ) / Real.sqrt β) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hbound_N : ∀ᶠ β in atTop, (N β : ℝ) ≤ (|lam| + 1) * Real.sqrt β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hN.eventually (Metric.ball_mem_nhds lam zero_lt_one)] with β hβ hball
    rw [Real.dist_eq] at hball
    have hle : (N β : ℝ) / Real.sqrt β ≤ |lam| + 1 := by
      have := (abs_lt.mp hball).2; linarith [le_abs_self lam]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hβ)).mp hle
  set α := 2 * Real.pi ^ 2 * m
  have hα : 0 < α := by positivity
  set C1 := 1 / (2 * |Real.sin (Real.pi * t)|)
  set C2 := 1 / (4 * Real.sin (Real.pi * t) ^ 2)
  set K := |lam| + 1
  have hN_inv : Tendsto (fun β => ((N β : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_inf)
  have hinv_s : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hinv_b : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hK1 : Tendsto (fun β : ℝ => K + (Real.sqrt β)⁻¹) atTop (𝓝 K) := by
    simpa using hinv_s.const_add K
  have hK2 : Tendsto (fun β : ℝ => K + 2 * (Real.sqrt β)⁻¹) atTop (𝓝 K) := by
    simpa using (hinv_s.const_mul 2).const_add K
  have hlim_rhs : Tendsto (fun β : ℝ =>
      2 * ((C1 + C2 * ((1 + 2 * α * (K + (Real.sqrt β)⁻¹) ^ 2) + (1 + 8 * α * β⁻¹))) * ((N β : ℝ))⁻¹ +
        C2 * (6 * α * (K + 2 * (Real.sqrt β)⁻¹) + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 3) *
          (Real.sqrt β)⁻¹)) atTop (𝓝 0) := by
    have hA : Tendsto (fun β : ℝ => C1 + C2 * ((1 + 2 * α * (K + (Real.sqrt β)⁻¹) ^ 2) + (1 + 8 * α * β⁻¹)))
        atTop (𝓝 (C1 + C2 * ((1 + 2 * α * K ^ 2) + (1 + 8 * α * 0)))) :=
      ((((((hK1.pow 2).const_mul (2 * α)).const_add 1).add
        ((hinv_b.const_mul (8 * α)).const_add 1)).const_mul C2).const_add C1)
    have hB : Tendsto (fun β : ℝ => C2 * (6 * α * (K + 2 * (Real.sqrt β)⁻¹) +
        4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 3))
        atTop (𝓝 (C2 * (6 * α * K + 4 * α ^ 2 * K ^ 3))) :=
      (((hK2.const_mul (6 * α)).add ((hK2.pow 3).const_mul (4 * α ^ 2))).const_mul C2)
    have h := ((hA.mul hN_inv).add (hB.mul hinv_s)).const_mul 2
    rw [mul_zero, mul_zero, add_zero, mul_zero] at h; exact h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_rhs
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbound_N, hN_inf.eventually_ge_atTop 1]
    with β hβ hNle hN1
  have hNpos : (0 : ℝ) < (N β : ℝ) := by exact_mod_cast (by omega : 0 < N β)
  rw [cutoffMoment_s0_1_eq]
  have hsum_eq : ∑ k ∈ Finset.range (N β), ((k + 1 : ℕ) : ℝ) * gaussW m β ((k + 1 : ℕ) : ℤ) *
      Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range (N β), g1 (α / β) ((k + 1 : ℕ) : ℝ) *
        Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold g1
    rw [show Real.exp (-(α / β) * ((k + 1 : ℕ) : ℝ) ^ 2) = gaussW m β ((k + 1 : ℕ) : ℤ) by
      have := g0_eq_gaussW m β (k + 1); unfold g0 at this; exact this]
  rw [hsum_eq, mul_div_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← mul_sub,
    norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hlead : 2 * sinKernelB t (N β : ℤ) * Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2) =
      2 * (g1 (α / β) (N β) * sinKernelB t (N β : ℤ)) / (N β : ℝ) := by
    unfold g1
    rw [div_pow, Real.sq_sqrt hβ.le,
      show -(α / β) * (N β : ℝ) ^ 2 = -α * ((N β : ℝ) ^ 2 / β) by ring]
    field_simp [hNpos.ne']
  rw [hlead, ← sub_div, ← mul_sub, abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hNpos]
  have hrem := g1_sin_abel_rem_bound t ht (by positivity : 0 ≤ α / β) (N β)
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  have h1 : ((N β : ℝ) + 1) ^ 2 ≤ (K * Real.sqrt β + 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h3 : ((N β : ℝ) + 2) ^ 3 ≤ (K * Real.sqrt β + 2) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 3
  have htermA : 1 + 2 * (α / β) * ((N β : ℝ) + 1) ^ 2 ≤ 1 + 2 * α * (K + (Real.sqrt β)⁻¹) ^ 2 := by
    have heq : 2 * (α / β) * (K * Real.sqrt β + 1) ^ 2 = 2 * α * (K + (Real.sqrt β)⁻¹) ^ 2 := by
      set s := Real.sqrt β
      have hs : s ≠ 0 := hs_pos.ne'
      have hβeq : β = s ^ 2 := (Real.sq_sqrt hβ.le).symm
      rw [hβeq]; field_simp [hs]
    rw [← heq]
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (α / β)); linarith
  have htermB : 6 * (α / β) * ((N β : ℝ) + 2) + 4 * (α / β) ^ 2 * ((N β : ℝ) + 2) ^ 3 ≤
      (6 * α * (K + 2 * (Real.sqrt β)⁻¹) + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹ := by
    have heq : 6 * (α / β) * (K * Real.sqrt β + 2) + 4 * (α / β) ^ 2 * (K * Real.sqrt β + 2) ^ 3 =
        (6 * α * (K + 2 * (Real.sqrt β)⁻¹) + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹ := by
      set s := Real.sqrt β
      have hs : s ≠ 0 := hs_pos.ne'
      have hβeq : β = s ^ 2 := (Real.sq_sqrt hβ.le).symm
      rw [hβeq]; field_simp [hs]
    rw [← heq]
    have ha1 := mul_le_mul_of_nonneg_left (by linarith : (N β : ℝ) + 2 ≤ K * Real.sqrt β + 2)
      (by positivity : 0 ≤ 6 * (α / β))
    have ha2 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * (α / β) ^ 2)
    linarith
  have hC2 : 0 ≤ C2 := by positivity
  have hstep : |∑ k ∈ Finset.range (N β), g1 (α / β) ((k + 1 : ℕ) : ℝ) *
        Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) -
      g1 (α / β) (N β) * sinKernelB t (N β : ℤ)| ≤
      (C1 + C2 * ((1 + 2 * α * (K + (Real.sqrt β)⁻¹) ^ 2) + (1 + 8 * α * β⁻¹))) +
      (N β : ℝ) * (C2 * (6 * α * (K + 2 * (Real.sqrt β)⁻¹) +
        4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹) := by
    have hrem' : |∑ k ∈ Finset.range (N β), g1 (α / β) ((k + 1 : ℕ) : ℝ) *
          Real.sin (2 * Real.pi * t * ((k + 1 : ℕ) : ℝ)) -
        g1 (α / β) (N β) * sinKernelB t (N β : ℤ)| ≤
        C1 + C2 * ((1 + 2 * (α / β) * ((N β : ℝ) + 1) ^ 2) + (1 + 2 * (α / β) * 4) +
          (N β : ℝ) * (6 * (α / β) * ((N β : ℝ) + 2) + 4 * (α / β) ^ 2 * ((N β : ℝ) + 2) ^ 3)) := hrem
    have hmulN := mul_le_mul_of_nonneg_left htermB hNpos.le
    have hmulC2 := mul_le_mul_of_nonneg_left hmulN hC2
    have hmulA := mul_le_mul_of_nonneg_left htermA hC2
    have h4 : C2 * (1 + 2 * (α / β) * 4) = C2 * (1 + 8 * α * β⁻¹) := by ring
    linarith [hrem', h4,
      show C2 * ((1 + 2 * (α / β) * ((N β : ℝ) + 1) ^ 2) + (1 + 2 * (α / β) * 4) +
          (N β : ℝ) * (6 * (α / β) * ((N β : ℝ) + 2) + 4 * (α / β) ^ 2 * ((N β : ℝ) + 2) ^ 3)) =
        C2 * (1 + 2 * (α / β) * ((N β : ℝ) + 1) ^ 2) + C2 * (1 + 2 * (α / β) * 4) +
        C2 * ((N β : ℝ) * (6 * (α / β) * ((N β : ℝ) + 2) + 4 * (α / β) ^ 2 * ((N β : ℝ) + 2) ^ 3)) by ring,
      show C2 * ((1 + 2 * α * (K + (Real.sqrt β)⁻¹) ^ 2) + (1 + 8 * α * β⁻¹)) =
        C2 * (1 + 2 * α * (K + (Real.sqrt β)⁻¹) ^ 2) + C2 * (1 + 8 * α * β⁻¹) by ring,
      show C2 * ((N β : ℝ) * ((6 * α * (K + 2 * (Real.sqrt β)⁻¹) +
          4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹)) =
        (N β : ℝ) * (C2 * (6 * α * (K + 2 * (Real.sqrt β)⁻¹) +
          4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹) by ring]
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep zero_le_two) hNpos.le
  refine hdiv.trans_eq ?_
  field_simp [hNpos.ne']

set_option maxHeartbeats 400000 in
/-- Fix `m > 0`, `sin(πt) ≠ 0` and `a ≤ 0 ≤ b` with `a < b`. Suppose `N → ∞`, `N/√β`
has a finite limit and `sin(πt(2N+1)) = 0` eventually. Then `M₀^N ≠ 0` eventually,
`cutoffVar / β → zeroCoefficient m 0 t = tan²(πt) / (4π⁴m²) ≠ 0`, `‖χ_glob‖ → ∞`
and `χ_loc → c(m) + (b - a) * zeroCoefficient m 0 t ≠ c(m)`. -/
theorem cancelling_unbounded_joint {m t lam : ℝ} (hm : 0 < m)
    (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hN_inf : Tendsto N atTop atTop)
    (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam))
    (hcancel : ∀ᶠ β in atTop, Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1)) = 0)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a ≠ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t ≠ 0) ∧
    Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 t β / (β : ℂ)) atTop
      (𝓝 (zeroCoefficient m 0 t)) ∧
    zeroCoefficient m 0 t ≠ 0 ∧
    Tendsto (fun β => ‖globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β‖) atTop atTop ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β a b) atTop
      (𝓝 ((rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 t)) ∧
    (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 t ≠
      (rotorContactSusceptibility m : ℂ) := by
  -- Extract `cos(π t) ≠ 0` from any cancelling point
  have hcos_ne : Real.cos (Real.pi * t) ≠ 0 := by
    obtain ⟨β₀, hβ₀⟩ := hcancel.exists
    exact cos_pi_mul_ne_zero_of_sin_odd_eq_zero hβ₀
  have hbound_N : ∀ᶠ β in atTop, (N β : ℝ) ≤ (|lam| + 1) * Real.sqrt β := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hN.eventually (Metric.ball_mem_nhds lam zero_lt_one)] with β hβ hball
    rw [Real.dist_eq] at hball
    have hle : (N β : ℝ) / Real.sqrt β ≤ |lam| + 1 := by
      have := (abs_lt.mp hball).2; linarith [le_abs_self lam]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hβ)).mp hle
  set α := 2 * Real.pi ^ 2 * m
  have hα : 0 < α := by positivity
  set σ : ℝ → ℝ := fun β => Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1))
  set E : ℝ → ℝ := fun β => Real.exp (-α * ((N β : ℝ) / Real.sqrt β) ^ 2)
  have hE_lim : Tendsto E atTop (𝓝 (Real.exp (-α * lam ^ 2))) :=
    ((show Continuous (fun u : ℝ => Real.exp (-α * u ^ 2)) by fun_prop).tendsto lam).comp hN
  have hE_pos : 0 < Real.exp (-α * lam ^ 2) := Real.exp_pos _
  -- Step 1: Signed rescaled `M₀^N`: `σ(β) * M₀^N / (N(β)/β) → -α * (cos(πt)/sin²(πt)) * exp(-α lam²) ≠ 0`
  set L0 : ℝ := -α * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2) * Real.exp (-α * lam ^ 2)
  have hL0_ne : L0 ≠ 0 := by
    dsimp only [L0]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα.ne')
      (div_ne_zero hcos_ne (pow_ne_zero 2 ht))) hE_pos.ne'
  have hM0_scaled : Tendsto (fun β =>
      (σ β : ℂ) * cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t /
        (((N β : ℝ) / β : ℝ) : ℂ)) atTop (𝓝 (L0 : ℂ)) := by
    -- Show difference from `-α * (cos(πt)/sin²(πt)) * E β` tends to 0
    have hdiff : Tendsto (fun β =>
        (σ β : ℂ) * cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t /
          (((N β : ℝ) / β : ℝ) : ℂ) -
        ((-α * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2) * E β : ℝ) : ℂ))
        atTop (𝓝 0) := by
      set CQ := 1 / (2 * Real.sin (Real.pi * t) ^ 2)
      set CT := 1 / (4 * |Real.sin (Real.pi * t)| ^ 3)
      set K := |lam| + 1
      have hN_inv : Tendsto (fun β => ((N β : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_inf)
      have hinv_s : Tendsto (fun β : ℝ => (Real.sqrt β)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      have hK2 : Tendsto (fun β : ℝ => K + 2 * (Real.sqrt β)⁻¹) atTop (𝓝 K) := by
        simpa using (hinv_s.const_mul 2).const_add K
      have hK3 : Tendsto (fun β : ℝ => K + 3 * (Real.sqrt β)⁻¹) atTop (𝓝 K) := by
        simpa using (hinv_s.const_mul 3).const_add K
      have hlim_rhs : Tendsto (fun β : ℝ =>
          (CQ * (2 * α + 4 * α ^ 2 * K ^ 2) + CQ * (2 * α) +
            CT * (2 * (2 * α + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 2))) * ((N β : ℝ))⁻¹ +
          CT * (12 * α ^ 2 * (K + 3 * (Real.sqrt β)⁻¹) +
            8 * α ^ 3 * (K + 3 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹) atTop (𝓝 0) := by
        have hA : Tendsto (fun β : ℝ =>
            CQ * (2 * α + 4 * α ^ 2 * K ^ 2) + CQ * (2 * α) +
              CT * (2 * (2 * α + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 2)))
            atTop (𝓝 (CQ * (2 * α + 4 * α ^ 2 * K ^ 2) + CQ * (2 * α) +
              CT * (2 * (2 * α + 4 * α ^ 2 * K ^ 2)))) :=
          ((((((hK2.pow 2).const_mul (4 * α ^ 2)).const_add (2 * α)).const_mul 2).const_mul CT).const_add _)
        have hB : Tendsto (fun β : ℝ =>
            CT * (12 * α ^ 2 * (K + 3 * (Real.sqrt β)⁻¹) +
              8 * α ^ 3 * (K + 3 * (Real.sqrt β)⁻¹) ^ 3))
            atTop (𝓝 (CT * (12 * α ^ 2 * K + 8 * α ^ 3 * K ^ 3))) :=
          (((hK3.const_mul (12 * α ^ 2)).add ((hK3.pow 3).const_mul (8 * α ^ 3))).const_mul CT)
        have h := (hA.mul hN_inv).add (hB.mul hinv_s)
        rw [mul_zero, mul_zero, add_zero] at h; exact h
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_rhs
      filter_upwards [eventually_gt_atTop (0 : ℝ), hbound_N, hN_inf.eventually_ge_atTop 2, hcancel]
        with β hβ hNle hN2 hsc
      have hNpos : (0 : ℝ) < (N β : ℝ) := by exact_mod_cast (by omega : 0 < N β)
      have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
      have hσ_sq : σ β ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (Real.pi * t * (2 * (N β : ℝ) + 1))
        rw [hsc] at this; dsimp only [σ]; linarith
      have hσ_abs : |σ β| = 1 := by
        have : |σ β| ^ 2 = 1 := by rw [sq_abs, hσ_sq]
        nlinarith [abs_nonneg (σ β)]
      obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, N β = m0 + 2 := ⟨N β - 2, by omega⟩
      -- Exact `M₀^N` via `even_cos_abel1` with `dirichletK t N = 0`
      have hD0 : dirichletK t (N β : ℤ) = 0 := by
        unfold dirichletK; rw [Int.cast_natCast, hsc, zero_div]
      have hM0_eq : cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t =
          ((∑ k ∈ Finset.range (m0 + 2),
              (g0 (α / β) (k : ℝ) - g0 (α / β) ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ) : ℝ) : ℂ) := by
        rw [cutoffMoment_s0_0_eq]
        congr 1
        have ha := even_cos_abel1 t ht (fun k => g0 (α / β) (k : ℝ)) (N β)
        have h0 : g0 (α / β) ((0 : ℕ) : ℝ) = gaussW m β 0 := g0_eq_gaussW m β 0
        have h1 : ∀ k, g0 (α / β) ((k + 1 : ℕ) : ℝ) = gaussW m β ((k + 1 : ℕ) : ℤ) :=
          fun k => g0_eq_gaussW m β (k + 1)
        simp only [h0, h1, hD0, mul_zero, zero_add] at ha
        rw [← hm0]; exact ha
      -- Exact `σ(β) * fejerQ t (m0 + 1) = -cos(πt) / (2 sin²(πt))`
      have hσQ : σ β * fejerQ t ((m0 + 1 : ℕ) : ℤ) =
          -Real.cos (Real.pi * t) / (2 * Real.sin (Real.pi * t) ^ 2) := by
        unfold fejerQ
        have hang : 2 * Real.pi * t * ((((m0 + 1 : ℕ) : ℤ) : ℝ) + 1) =
            Real.pi * t * (2 * (N β : ℝ) + 1) - Real.pi * t := by rw [hm0]; push_cast; ring
        rw [hang, Real.cos_sub, hsc, zero_mul, add_zero]
        dsimp only [σ] at hσ_sq ⊢
        have hnum : Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) *
            (-(Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) * Real.cos (Real.pi * t))) =
            -Real.cos (Real.pi * t) := by
          calc _ = -(Real.cos (Real.pi * t * (2 * (N β : ℝ) + 1)) ^ 2) * Real.cos (Real.pi * t) := by ring
            _ = -1 * Real.cos (Real.pi * t) := by rw [hσ_sq]
            _ = _ := by ring
        rw [mul_div_assoc', hnum]
      -- MVT approximation of `g0(a, m0+1) - g0(a, m0+2) ≈ 2 a N exp(-a N²)`
      have hmvt : |(g0 (α / β) ((m0 + 1 : ℕ) : ℝ) - g0 (α / β) ((m0 + 2 : ℕ) : ℝ)) -
          2 * (α / β) * (N β : ℝ) * E β| ≤ 2 * (α / β) + 4 * (α / β) ^ 2 * (N β : ℝ) ^ 2 := by
        set a' := α / β
        have ha' : 0 ≤ a' := by positivity
        have hcont : ContinuousOn (g0 a') (Icc ((m0 + 1 : ℕ) : ℝ) ((m0 + 2 : ℕ) : ℝ)) :=
          fun x _ => (hasDerivAt_g0 a' x).continuousAt.continuousWithinAt
        have hdiff : DifferentiableOn ℝ (g0 a') (Ioo ((m0 + 1 : ℕ) : ℝ) ((m0 + 2 : ℕ) : ℝ)) :=
          fun x _ => (hasDerivAt_g0 a' x).differentiableAt.differentiableWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (g0 a')
          (by push_cast; linarith : ((m0 + 1 : ℕ) : ℝ) < ((m0 + 2 : ℕ) : ℝ)) hcont hdiff
        rw [(hasDerivAt_g0 a' c).deriv, show ((m0 + 2 : ℕ) : ℝ) - ((m0 + 1 : ℕ) : ℝ) = 1 by push_cast; ring,
          div_one] at hslope
        have hd_eq : g0 a' ((m0 + 1 : ℕ) : ℝ) - g0 a' ((m0 + 2 : ℕ) : ℝ) =
            2 * a' * c * Real.exp (-a' * c ^ 2) := by linarith
        have hE_eq : E β = Real.exp (-a' * (N β : ℝ) ^ 2) := by
          dsimp only [E, a']; rw [div_pow, Real.sq_sqrt hβ.le]; congr 1; ring
        rw [hd_eq, hE_eq]
        -- Apply MVT to `f'(x) = (-2 a' x) exp(-a' x²)` on `[c, N β]`
        have hc_lt : c < (N β : ℝ) := by rw [hm0]; exact hc.2
        have hcont' : ContinuousOn (fun s => (-2 * a' * s) * Real.exp (-a' * s ^ 2)) (Icc c (N β : ℝ)) :=
          fun x _ => (hasDerivAt_g0_d1 a' x).continuousAt.continuousWithinAt
        have hdiff' : DifferentiableOn ℝ (fun s => (-2 * a' * s) * Real.exp (-a' * s ^ 2)) (Ioo c (N β : ℝ)) :=
          fun x _ => (hasDerivAt_g0_d1 a' x).differentiableAt.differentiableWithinAt
        obtain ⟨d, hd, hslope'⟩ := exists_deriv_eq_slope _ hc_lt hcont' hdiff'
        rw [(hasDerivAt_g0_d1 a' d).deriv] at hslope'
        have hsub_eq : 2 * a' * c * Real.exp (-a' * c ^ 2) - 2 * a' * (N β : ℝ) * Real.exp (-a' * (N β : ℝ) ^ 2) =
            ((-2 * a' + 4 * a' ^ 2 * d ^ 2) * Real.exp (-a' * d ^ 2) * ((N β : ℝ) - c)) := by
          have := (eq_div_iff (by linarith : (N β : ℝ) - c ≠ 0)).mp hslope'
          linear_combination -this
        rw [hsub_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hlen : |(N β : ℝ) - c| ≤ 1 := by
          rw [abs_of_pos (by linarith)]
          have : ((m0 + 1 : ℕ) : ℝ) < c := hc.1
          rw [hm0]; push_cast at this ⊢; linarith
        have hd0 : 0 ≤ d := by linarith [hc.1, hd.1, Nat.cast_nonneg (α := ℝ) (m0 + 1)]
        have hdN : d ≤ (N β : ℝ) := hd.2.le
        have hdsq : d ^ 2 ≤ (N β : ℝ) ^ 2 := pow_le_pow_left₀ hd0 hdN 2
        have hb2 : |-2 * a' + 4 * a' ^ 2 * d ^ 2| ≤ 2 * a' + 4 * a' ^ 2 * (N β : ℝ) ^ 2 := by
          calc _ ≤ |-2 * a'| + |4 * a' ^ 2 * d ^ 2| := abs_add_le _ _
            _ = 2 * a' + 4 * a' ^ 2 * d ^ 2 := by
                rw [abs_mul, abs_neg, abs_of_pos two_pos, abs_of_nonneg ha', abs_of_nonneg (by positivity)]
            _ ≤ _ := by nlinarith [sq_nonneg a']
        calc _ ≤ ((2 * a' + 4 * a' ^ 2 * (N β : ℝ) ^ 2) * 1) * 1 :=
              mul_le_mul (mul_le_mul hb2 (exp_neg_sq_le_one ha' d) (Real.exp_pos _).le (by positivity))
                hlen (abs_nonneg _) (by positivity)
          _ = _ := by ring
      -- Combine triple Abel bound + MVT bound
      rw [hM0_eq, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      set S_sum := ∑ k ∈ Finset.range (m0 + 2),
        (g0 (α / β) (k : ℝ) - g0 (α / β) ((k + 1 : ℕ) : ℝ)) * dirichletK t (k : ℤ)
      set d_last := g0 (α / β) ((m0 + 1 : ℕ) : ℝ) - g0 (α / β) ((m0 + 2 : ℕ) : ℝ)
      have hdecomp : σ β * S_sum / ((N β : ℝ) / β) -
          (-α * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2) * E β) =
          (σ β * (S_sum - d_last * fejerQ t ((m0 + 1 : ℕ) : ℤ)) +
            (d_last - 2 * (α / β) * (N β : ℝ) * E β) * (σ β * fejerQ t ((m0 + 1 : ℕ) : ℤ))) /
          ((N β : ℝ) / β) := by
        have hnb : (N β : ℝ) / β ≠ 0 := by positivity
        have hnum_eq : σ β * (S_sum - d_last * fejerQ t ((m0 + 1 : ℕ) : ℤ)) +
            (d_last - 2 * (α / β) * (N β : ℝ) * E β) * (σ β * fejerQ t ((m0 + 1 : ℕ) : ℤ)) =
            σ β * S_sum - 2 * (α / β) * (N β : ℝ) * E β * (σ β * fejerQ t ((m0 + 1 : ℕ) : ℤ)) := by ring
        rw [hnum_eq, hσQ]
        field_simp [hnb, hβ.ne', ht]
      rw [hdecomp, abs_div, abs_of_pos (by positivity : 0 < (N β : ℝ) / β)]
      have htrip := g0_abel_rem_triple_bound t ht (by positivity : 0 ≤ α / β) m0
      have hQ_abs : |σ β * fejerQ t ((m0 + 1 : ℕ) : ℤ)| ≤ CQ := by
        rw [abs_mul, hσ_abs, one_mul]; exact abs_fejerQ_le t _
      have hnum : |σ β * (S_sum - d_last * fejerQ t ((m0 + 1 : ℕ) : ℤ)) +
            (d_last - 2 * (α / β) * (N β : ℝ) * E β) * (σ β * fejerQ t ((m0 + 1 : ℕ) : ℤ))| ≤
          |S_sum - d_last * fejerQ t ((m0 + 1 : ℕ) : ℤ)| +
          CQ * (2 * (α / β) + 4 * (α / β) ^ 2 * (N β : ℝ) ^ 2) := by
        calc _ ≤ |σ β * (S_sum - d_last * fejerQ t ((m0 + 1 : ℕ) : ℤ))| +
              |(d_last - 2 * (α / β) * (N β : ℝ) * E β) * (σ β * fejerQ t ((m0 + 1 : ℕ) : ℤ))| :=
              abs_add_le _ _
          _ = |S_sum - d_last * fejerQ t ((m0 + 1 : ℕ) : ℤ)| +
              |d_last - 2 * (α / β) * (N β : ℝ) * E β| * |σ β * fejerQ t ((m0 + 1 : ℕ) : ℤ)| := by
              rw [abs_mul, hσ_abs, one_mul, abs_mul]
          _ ≤ |S_sum - d_last * fejerQ t ((m0 + 1 : ℕ) : ℤ)| +
              (2 * (α / β) + 4 * (α / β) ^ 2 * (N β : ℝ) ^ 2) * CQ := by
              have := mul_le_mul hmvt hQ_abs (abs_nonneg _) (by positivity); linarith
          _ = _ := by ring
      have hNsq : (N β : ℝ) ^ 2 ≤ (K * Real.sqrt β) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNle 2
      have hterm1 : 2 * (α / β) + 4 * (α / β) ^ 2 * (N β : ℝ) ^ 2 ≤
          (2 * α + 4 * α ^ 2 * K ^ 2) / β := by
        have heq : 2 * (α / β) + 4 * (α / β) ^ 2 * (K * Real.sqrt β) ^ 2 =
            (2 * α + 4 * α ^ 2 * K ^ 2) / β := by
          rw [mul_pow, Real.sq_sqrt hβ.le]; field_simp [hβ.ne']
        rw [← heq]
        have := mul_le_mul_of_nonneg_left hNsq (by positivity : 0 ≤ 4 * (α / β) ^ 2); linarith
      have hterm2 : 2 * (α / β) + 4 * (α / β) ^ 2 * (((m0 + 2 : ℕ) : ℝ) + 2) ^ 2 ≤
          (2 * α + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 2) / β := by
        have hsq : (((m0 + 2 : ℕ) : ℝ) + 2) ^ 2 ≤ (K * Real.sqrt β + 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by rw [← hm0]; linarith) 2
        have heq : 2 * (α / β) + 4 * (α / β) ^ 2 * (K * Real.sqrt β + 2) ^ 2 =
            (2 * α + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 2) / β := by
          set s := Real.sqrt β
          have hs : s ≠ 0 := hs_pos.ne'
          have hβeq : β = s ^ 2 := (Real.sq_sqrt hβ.le).symm
          rw [hβeq]; field_simp [hs]
        rw [← heq]
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * (α / β) ^ 2); linarith
      have hterm3 : 12 * (α / β) ^ 2 * (((m0 + 2 : ℕ) : ℝ) + 3) +
          8 * (α / β) ^ 3 * (((m0 + 2 : ℕ) : ℝ) + 3) ^ 3 ≤
          (12 * α ^ 2 * (K + 3 * (Real.sqrt β)⁻¹) +
            8 * α ^ 3 * (K + 3 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹ / β := by
        have h1' : ((m0 + 2 : ℕ) : ℝ) + 3 ≤ K * Real.sqrt β + 3 := by rw [← hm0]; linarith
        have h3' : (((m0 + 2 : ℕ) : ℝ) + 3) ^ 3 ≤ (K * Real.sqrt β + 3) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h1' 3
        have heq : 12 * (α / β) ^ 2 * (K * Real.sqrt β + 3) +
            8 * (α / β) ^ 3 * (K * Real.sqrt β + 3) ^ 3 =
            (12 * α ^ 2 * (K + 3 * (Real.sqrt β)⁻¹) +
              8 * α ^ 3 * (K + 3 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹ / β := by
          set s := Real.sqrt β
          have hs : s ≠ 0 := hs_pos.ne'
          have hβeq : β = s ^ 2 := (Real.sq_sqrt hβ.le).symm
          rw [hβeq]; field_simp [hs]
        rw [← heq]
        have ha1 := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 12 * (α / β) ^ 2)
        have ha2 := mul_le_mul_of_nonneg_left h3' (by positivity : 0 ≤ 8 * (α / β) ^ 3)
        linarith
      have hCQ_nn : 0 ≤ CQ := by positivity
      have hCT_nn : 0 ≤ CT := by positivity
      have htot_num : |σ β * (S_sum - d_last * fejerQ t ((m0 + 1 : ℕ) : ℤ)) +
            (d_last - 2 * (α / β) * (N β : ℝ) * E β) * (σ β * fejerQ t ((m0 + 1 : ℕ) : ℤ))| ≤
          (CQ * (2 * α + 4 * α ^ 2 * K ^ 2) + CQ * (2 * α) +
            CT * (2 * (2 * α + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 2))) / β +
          ((N β : ℝ) / β) * (CT * (12 * α ^ 2 * (K + 3 * (Real.sqrt β)⁻¹) +
            8 * α ^ 3 * (K + 3 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹) := by
        have hA := mul_le_mul_of_nonneg_left hterm1 hCQ_nn
        have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm2 zero_le_two) hCT_nn
        have hC := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm3 (Nat.cast_nonneg (m0 + 2))) hCT_nn
        have htrip' : |S_sum - d_last * fejerQ t ((m0 + 1 : ℕ) : ℤ)| ≤
            CQ * (2 * (α / β)) +
            CT * (2 * (2 * (α / β) + 4 * (α / β) ^ 2 * (((m0 + 2 : ℕ) : ℝ) + 2) ^ 2) +
              ((m0 + 2 : ℕ) : ℝ) * (12 * (α / β) ^ 2 * (((m0 + 2 : ℕ) : ℝ) + 3) +
                8 * (α / β) ^ 3 * (((m0 + 2 : ℕ) : ℝ) + 3) ^ 3)) := htrip
        rw [← hm0] at hC
        have hCT_dist : CT * (2 * (2 * (α / β) + 4 * (α / β) ^ 2 * (((m0 + 2 : ℕ) : ℝ) + 2) ^ 2) +
              ((m0 + 2 : ℕ) : ℝ) * (12 * (α / β) ^ 2 * (((m0 + 2 : ℕ) : ℝ) + 3) +
                8 * (α / β) ^ 3 * (((m0 + 2 : ℕ) : ℝ) + 3) ^ 3)) =
            CT * (2 * (2 * (α / β) + 4 * (α / β) ^ 2 * (((m0 + 2 : ℕ) : ℝ) + 2) ^ 2)) +
            CT * ((N β : ℝ) * (12 * (α / β) ^ 2 * ((N β : ℝ) + 3) +
              8 * (α / β) ^ 3 * ((N β : ℝ) + 3) ^ 3)) := by rw [hm0]; ring
        have hring1 : CQ * ((2 * α + 4 * α ^ 2 * K ^ 2) / β) + CQ * (2 * (α / β)) +
            CT * (2 * ((2 * α + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 2) / β)) =
            (CQ * (2 * α + 4 * α ^ 2 * K ^ 2) + CQ * (2 * α) +
              CT * (2 * (2 * α + 4 * α ^ 2 * (K + 2 * (Real.sqrt β)⁻¹) ^ 2))) / β := by ring
        have hring2 : CT * ((N β : ℝ) * ((12 * α ^ 2 * (K + 3 * (Real.sqrt β)⁻¹) +
              8 * α ^ 3 * (K + 3 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹ / β)) =
            ((N β : ℝ) / β) * (CT * (12 * α ^ 2 * (K + 3 * (Real.sqrt β)⁻¹) +
              8 * α ^ 3 * (K + 3 * (Real.sqrt β)⁻¹) ^ 3) * (Real.sqrt β)⁻¹) := by ring
        linarith [hnum, htrip', hCT_dist, hA, hB, hC, hring1, hring2]
      refine (div_le_div_of_nonneg_right htot_num (by positivity)).trans_eq ?_
      field_simp [hβ.ne', hNpos.ne']
    have hlead : Tendsto (fun β => ((-α * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2) * E β : ℝ) : ℂ))
        atTop (𝓝 (L0 : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto L0).comp
        (hE_lim.const_mul (-α * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2)))
      exact h
    have hcomb := hdiff.add hlead
    rw [zero_add] at hcomb
    exact hcomb.congr fun β => sub_add_cancel _ _
  -- Step 2: `M₀^N ≠ 0` eventually
  have hM0_ne : ∀ᶠ β in atTop,
      cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t ≠ 0 := by
    filter_upwards [hM0_scaled.eventually_ne (Complex.ofReal_ne_zero.mpr hL0_ne)] with β hne hz
    rw [hz, mul_zero, zero_div] at hne; exact hne rfl
  -- Step 3: Signed rescaled `M₁^N`: `σ(β) * M₁^N / N(β) → I * (-1 / sin(πt) * exp(-α lam²))`
  set L1 : ℂ := Complex.I * ((-1 / Real.sin (Real.pi * t) * Real.exp (-α * lam ^ 2) : ℝ) : ℂ)
  have hM1_scaled : Tendsto (fun β =>
      (σ β : ℂ) * cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t / (N β : ℂ))
      atTop (𝓝 L1) := by
    have h1 := moment1_div_N_asymp_nonint hm ht N hN_inf hN
    have hdiff : Tendsto (fun β =>
        (σ β : ℂ) * (cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t / (N β : ℂ) -
          Complex.I * ((2 * sinKernelB t (N β : ℤ) * E β : ℝ) : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (tendsto_zero_iff_norm_tendsto_zero.mp h1)
      filter_upwards with β
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |σ β| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
        _ = _ := one_mul _
    have hlead : Tendsto (fun β => Complex.I * ((-1 / Real.sin (Real.pi * t) * E β : ℝ) : ℂ))
        atTop (𝓝 L1) := by
      have h := (Complex.continuous_ofReal.tendsto (-1 / Real.sin (Real.pi * t) * Real.exp (-α * lam ^ 2))).comp
        (hE_lim.const_mul (-1 / Real.sin (Real.pi * t)))
      exact h.const_mul Complex.I
    have hcomb := hdiff.add hlead
    rw [zero_add] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hcancel] with β hsc
    have hσ_sq : σ β ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * t * (2 * (N β : ℝ) + 1))
      rw [hsc] at this; dsimp only [σ]; linarith
    have hσB : σ β * (2 * sinKernelB t (N β : ℤ)) = -1 / Real.sin (Real.pi * t) := by
      unfold sinKernelB; rw [Int.cast_natCast]; dsimp only [σ]
      field_simp [ht]; nlinarith [hσ_sq]
    have hmatch : (σ β : ℂ) * (Complex.I * ((2 * sinKernelB t (N β : ℤ) * E β : ℝ) : ℂ)) =
        Complex.I * ((-1 / Real.sin (Real.pi * t) * E β : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_comm (σ β : ℂ) Complex.I, mul_assoc, ← Complex.ofReal_mul]
      congr 2; rw [← mul_assoc, hσB]
    rw [mul_sub, hmatch, mul_div_assoc]; ring
  -- Step 4: `M₁^N / (β * M₀^N) → L1 / L0 = I * tan(πt) / (2π²m)`
  have hrat1 : Tendsto (fun β =>
      cutoffMoment (sectorWindow (N β)) 1 (2 * Real.pi * m / β) 0 t /
        ((β : ℂ) * cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t))
      atTop (𝓝 (L1 / (L0 : ℂ))) := by
    have hq := hM1_scaled.div hM0_scaled (Complex.ofReal_ne_zero.mpr hL0_ne)
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hN_inf.eventually_ge_atTop 1, hcancel, hM0_ne]
      with β hβ hN1 hsc hmn
    have hσ_ne : (σ β : ℂ) ≠ 0 := by
      have hsq : σ β ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (Real.pi * t * (2 * (N β : ℝ) + 1))
        rw [hsc] at this; dsimp only [σ]; linarith
      exact Complex.ofReal_ne_zero.mpr (fun hz => by rw [hz] at hsq; norm_num at hsq)
    have hN_ne : (N β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    dsimp only [Pi.div_apply]
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp [hσ_ne, hN_ne, hβ_ne, hmn]
  -- Step 5: `M₂^N / (β² * M₀^N) → 0` (using `moment2_asymp_nonint` + `dirichletK = 0` + `N → ∞`)
  have hrat2 : Tendsto (fun β =>
      cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t /
        ((β : ℂ) ^ 2 * cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t))
      atTop (𝓝 0) := by
    have hM2_0 : Tendsto (fun β => cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t / (β : ℂ))
        atTop (𝓝 0) := by
      have h := moment2_asymp_nonint hm ht N hN
      refine h.congr' ?_
      filter_upwards [hcancel] with β hsc
      have hD : dirichletK t (N β : ℤ) = 0 := by unfold dirichletK; rw [Int.cast_natCast, hsc, zero_div]
      simp [hD]
    have hM2_s : Tendsto (fun β =>
        (σ β : ℂ) * (cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t / (β : ℂ)) / (N β : ℂ))
        atTop (𝓝 0) := by
      have hN_inv : Tendsto (fun β => ((N β : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_inf)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun β => ‖cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t / (β : ℂ)‖ *
          ((N β : ℝ))⁻¹) atTop (𝓝 0) := by
        have h := (tendsto_zero_iff_norm_tendsto_zero.mp hM2_0).mul hN_inv
        rw [mul_zero] at h; exact h
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [hN_inf.eventually_ge_atTop 1] with β hN1
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, div_eq_mul_inv]
      have h1 : |σ β| * ‖cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t / (β : ℂ)‖ ≤
          1 * ‖cutoffMoment (sectorWindow (N β)) 2 (2 * Real.pi * m / β) 0 t / (β : ℂ)‖ :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hq := hM2_s.div hM0_scaled (Complex.ofReal_ne_zero.mpr hL0_ne)
    rw [zero_div] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hN_inf.eventually_ge_atTop 1, hcancel, hM0_ne]
      with β hβ hN1 hsc hmn
    have hσ_ne : (σ β : ℂ) ≠ 0 := by
      have hsq : σ β ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq (Real.pi * t * (2 * (N β : ℝ) + 1))
        rw [hsc] at this; dsimp only [σ]; linarith
      exact Complex.ofReal_ne_zero.mpr (fun hz => by rw [hz] at hsq; norm_num at hsq)
    have hN_ne : (N β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    dsimp only [Pi.div_apply]
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp [hσ_ne, hN_ne, hβ_ne, hmn]
  -- Step 6: Identify `-(L1 / L0)² = zeroCoefficient m 0 t ≠ 0`
  have hzc_eq : -(L1 / (L0 : ℂ)) ^ 2 = zeroCoefficient m 0 t := by
    have hrat_val : L1 / (L0 : ℂ) =
        Complex.I * ((Real.tan (Real.pi * t) / (2 * Real.pi ^ 2 * m) : ℝ) : ℂ) := by
      dsimp only [L1, L0]
      rw [mul_div_assoc, ← Complex.ofReal_div]
      congr 2
      rw [Real.tan_eq_sin_div_cos]
      dsimp only [α]
      field_simp [ht, hcos_ne, hE_pos.ne', hm.ne', Real.pi_ne_zero]
    rw [hrat_val, mul_pow, Complex.I_sq, neg_one_mul, neg_neg]
    unfold zeroCoefficient
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, one_pow, mul_one]
    push_cast; ring
  have hzc_ne : zeroCoefficient m 0 t ≠ 0 := by
    rw [← hzc_eq]
    have hL1_ne : L1 ≠ 0 := by
      dsimp only [L1]
      exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (div_ne_zero (by norm_num) ht) hE_pos.ne'))
    exact neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hL1_ne (Complex.ofReal_ne_zero.mpr hL0_ne)))
  have hscaled : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 t β / (β : ℂ))
      atTop (𝓝 (zeroCoefficient m 0 t)) := by
    have h := hrat2.sub (hrat1.pow 2)
    rw [zero_sub, hzc_eq] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hM0_ne] with β hβ hmn
    have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    unfold cutoffVar normVar
    field_simp [hβ_ne, hmn]
  have hglob_inf : Tendsto (fun β => ‖globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β‖) atTop atTop := by
    have hnorm_lim : Tendsto (fun β => ‖cutoffVar (sectorWindow (N β)) m 0 t β / (β : ℂ)‖)
        atTop (𝓝 ‖zeroCoefficient m 0 t‖) := hscaled.norm
    have hpos : 0 < ‖zeroCoefficient m 0 t‖ := norm_pos_iff.mpr hzc_ne
    have hmul : Tendsto (fun β : ℝ => ‖cutoffVar (sectorWindow (N β)) m 0 t β / (β : ℂ)‖ * β)
        atTop atTop := Filter.Tendsto.pos_mul_atTop hpos hnorm_lim tendsto_id
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [globalSusc_eq _ _ hβ, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ,
      div_mul_cancel₀ _ hβ.ne']
  have hloc := localWindow_tendsto_of_scaled (rotorContactSusceptibility m) hscaled ha hb
  have hne : (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 t ≠
      (rotorContactSusceptibility m : ℂ) := by
    intro h
    have h0 : ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 t = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with hba | hzc
    · exact hab (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hba)).symm
    · exact hzc_ne hzc
  exact ⟨hM0_ne, hscaled, hzc_ne, hglob_inf, hloc, hne⟩

/-- **Odd-denominator rational cancelling residue class (`N(β) % q = (q - 1) / 2`, `N(β) → ∞`):**
For `m > 0`, odd `q ≥ 3`, `t = p / q` with `sin(π t) ≠ 0`, and any unbounded cutoff `N(β) → ∞`
with `N(β)/√β → lam ∈ [0, ∞)` eventually in the cancelling class `N(β) % q = (q - 1) / 2`,
`cutoffVar / β → zeroCoefficient m 0 t ≠ 0`, `‖χ_glob‖ → ∞`, and, for `a ≤ 0 ≤ b` and `a < b`,
`χ_loc → c(m) + (b - a) * zeroCoefficient m 0 t ≠ c(m)`. -/
theorem oddRat_cancelling_unbounded_joint {m lam : ℝ} {p : ℤ} {q : ℕ} (hm : 0 < m)
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (ht : Real.sin (Real.pi * ((p : ℝ) / q)) ≠ 0)
    (N : ℝ → ℕ) (hN_inf : Tendsto N atTop atTop)
    (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam))
    (hres : ∀ᶠ β in atTop, N β % q = (q - 1) / 2)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a ≠ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 ((p : ℝ) / q) ≠ 0) ∧
    Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 ((p : ℝ) / q) β / (β : ℂ)) atTop
      (𝓝 (zeroCoefficient m 0 ((p : ℝ) / q))) ∧
    zeroCoefficient m 0 ((p : ℝ) / q) ≠ 0 ∧
    Tendsto (fun β => ‖globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 ((p : ℝ) / q) β) β‖) atTop atTop ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 ((p : ℝ) / q) β) β a b) atTop
      (𝓝 ((rotorContactSusceptibility m : ℂ) +
        ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 ((p : ℝ) / q))) ∧
    (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 ((p : ℝ) / q) ≠
      (rotorContactSusceptibility m : ℂ) := by
  have hcancel : ∀ᶠ β in atTop, Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (N β : ℝ) + 1)) = 0 := by
    filter_upwards [hres] with β hr
    obtain ⟨k, rfl⟩ := hq_odd
    have hq_ne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    set qN : ℕ := N β / (2 * k + 1)
    have hdiv : N β = (2 * k + 1) * qN + k := by
      have hmod := Nat.div_add_mod (N β) (2 * k + 1)
      have hsub : (2 * k + 1 - 1) / 2 = k := by omega
      rw [hr, hsub] at hmod; dsimp only [qN]; omega
    set j : ℤ := p * ((2 * qN + 1 : ℕ) : ℤ)
    have hang : Real.pi * ((p : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) * (2 * (N β : ℝ) + 1) =
        (j : ℝ) * Real.pi := by
      have h2N : (2 * (N β : ℝ) + 1) =
          (((2 * qN + 1 : ℕ) : ℝ)) * ((2 * k + 1 : ℕ) : ℝ) := by
        have : 2 * N β + 1 = (2 * qN + 1) * (2 * k + 1) := by rw [hdiv]; ring
        exact_mod_cast this
      rw [h2N]; dsimp only [j]; push_cast; field_simp [hq_ne]
    rw [hang]
    exact Real.sin_int_mul_pi j
  exact cancelling_unbounded_joint hm ht N hN_inf hN hcancel ha hb hab

/-- Fix `m > 0`, `a ≤ 0 ≤ b` and `t = p/q` with `q > 0`, `sin(πt) ≠ 0` and
`sin(πt(2r+1)) ≠ 0`. If `N % q = r` eventually and `N/√β → lam` is finite,
`M₀^N ≠ 0` eventually, `χ_glob → lam² / sin²(πt(2r + 1))` and `χ_loc → c(m)`. -/
theorem rat_nonCancelling_residue_joint {m lam : ℝ} {p : ℤ} {q r : ℕ} (hm : 0 < m)
    (hq : 0 < q) (ht : Real.sin (Real.pi * ((p : ℝ) / q)) ≠ 0)
    (hr : Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (r : ℝ) + 1)) ≠ 0)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam))
    (hres : ∀ᶠ β in atTop, N β % q = r)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 ((p : ℝ) / q) ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 ((p : ℝ) / q) β) β) atTop
      (𝓝 ((lam ^ 2 / Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (r : ℝ) + 1)) ^ 2 : ℝ) : ℂ)) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 ((p : ℝ) / q) β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have hsin_eq : ∀ᶠ β in atTop,
      Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (N β : ℝ) + 1)) =
      Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (r : ℝ) + 1)) := by
    filter_upwards [hres] with β hmod
    set qN : ℕ := N β / q
    have hN_eq : (N β : ℝ) = (q : ℝ) * (qN : ℝ) + (r : ℝ) := by
      have := Nat.div_add_mod (N β) q; rw [hmod] at this; dsimp only [qN]; exact_mod_cast this.symm
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hang : Real.pi * ((p : ℝ) / q) * (2 * (N β : ℝ) + 1) =
        Real.pi * ((p : ℝ) / q) * (2 * (r : ℝ) + 1) +
          ((p * (qN : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hN_eq]; push_cast; field_simp [hq_ne]; ring
    rw [hang]
    exact Real.sin_add_int_mul_two_pi _ _
  have hδ : 0 < |Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (r : ℝ) + 1))| := abs_pos.mpr hr
  have hsin_ge : ∀ᶠ β in atTop,
      |Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (r : ℝ) + 1))| ≤
      |Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (N β : ℝ) + 1))| :=
    hsin_eq.mono fun β h => by rw [h]
  obtain ⟨hne, hdiff⟩ := joint_nonint_bounded_away_asymp hm ht hδ N hN hsin_ge
  have hvar : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 ((p : ℝ) / q) β) atTop
      (𝓝 ((lam ^ 2 / Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (r : ℝ) + 1)) ^ 2 : ℝ) : ℂ)) := by
    have h1 := hdiff.add_const
      ((lam ^ 2 / Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (r : ℝ) + 1)) ^ 2 : ℝ) : ℂ)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hsin_eq] with β h; rw [h, sub_add_cancel]
  exact ⟨hne, globalSusc_tendsto _ hvar, localWindow_tendsto _ (scaled_tendsto_zero hvar) ha hb⟩

/-- At `m > 0, t = 1/3` and `a ≤ 0 ≤ b` with `a < b`, take the step function
`N(β) = ⌊β^{1/3}⌋`. Then `N → ∞` and `N/√β → 0`. The residues 0 and 1 modulo 3
preclude a finite limit for either susceptibility. -/
theorem oddRat_third_unbounded_oscillation {m a b : ℝ} (hm : 0 < m)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    let N : ℝ → ℕ := fun β => Nat.floor (β ^ (1 / 3 : ℝ))
    Tendsto N atTop atTop ∧
    Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0) ∧
    (¬ ∃ L : ℂ, Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 3) β) β) atTop (𝓝 L)) ∧
    (¬ ∃ L : ℂ, Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 (1 / 3) β) β a b) atTop (𝓝 L)) := by
  intro N
  have hfloor_inf : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n : ℝ), fun x hx => Nat.le_floor hx⟩
  have hN_inf : Tendsto N atTop atTop :=
    hfloor_inf.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3))
  have hN_slow : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0) :=
    (halfInt_slow_nonSubcubic_witness hm ha hb).1
  -- Auxiliary residue-pinned cutoffs `N0 ≡ 0 (mod 3)` and `N1 ≡ 1 (mod 3)` agreeing with `N` on cubes
  have haux :
      (∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
        Tendsto (fun k => globalSusc (rotorContactSusceptibility m)
          (cutoffVar (sectorWindow (N (u k))) m 0 (1 / 3) (u k)) (u k)) atTop (𝓝 0) ∧
        Tendsto (fun k => localWindow (rotorContactSusceptibility m)
          (cutoffVar (sectorWindow (N (u k))) m 0 (1 / 3) (u k)) (u k) a b) atTop
          (𝓝 (rotorContactSusceptibility m : ℂ))) ∧
      (∃ v : ℕ → ℝ, Tendsto v atTop atTop ∧
        Tendsto (fun k => ‖globalSusc (rotorContactSusceptibility m)
          (cutoffVar (sectorWindow (N (v k))) m 0 (1 / 3) (v k)) (v k)‖) atTop atTop ∧
        Tendsto (fun k => localWindow (rotorContactSusceptibility m)
          (cutoffVar (sectorWindow (N (v k))) m 0 (1 / 3) (v k)) (v k) a b) atTop
          (𝓝 ((rotorContactSusceptibility m : ℂ) +
            ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 (1 / 3))) ∧
        (rotorContactSusceptibility m : ℂ) + ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 (1 / 3) ≠
          (rotorContactSusceptibility m : ℂ)) := by
    have ht3 : Real.sin (Real.pi * (((1 : ℤ) : ℝ) / (3 : ℕ))) ≠ 0 := by
      have : Real.pi * (((1 : ℤ) : ℝ) / (3 : ℕ)) = Real.pi / 3 := by norm_num; ring
      rw [this, Real.sin_pi_div_three]; positivity
    have hfloor_cube : ∀ n : ℕ, N (((n : ℝ)) ^ 3) = n := fun n => by
      dsimp only [N]
      have h1 : (((n : ℝ)) ^ 3) ^ (1 / 3 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg n)]
        norm_num
      rw [h1]; exact Nat.floor_natCast n
    set N0 : ℝ → ℕ := fun β => 3 * (N β / 3)
    set N1 : ℝ → ℕ := fun β => 3 * (N β / 3) + 1
    have hN0_slow : Tendsto (fun β => (N0 β : ℝ) / Real.sqrt β) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hN_slow
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_div_le (N β) 3) (Real.sqrt_nonneg β)
    have hN1_slow : Tendsto (fun β => (N1 β : ℝ) / Real.sqrt β) atTop (𝓝 0) := by
      have h1 := hN0_slow.add (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      simp only [Function.comp_def, N1, N0]; push_cast; rw [add_div, one_div]
    have hN1_inf : Tendsto N1 atTop atTop := by
      rw [tendsto_atTop_atTop] at hN_inf ⊢
      intro b0; obtain ⟨a0, ha0⟩ := hN_inf (3 * b0)
      exact ⟨a0, fun β hβ => by have := ha0 β hβ; dsimp only [N1]; omega⟩
    have hres0 : ∀ᶠ β in atTop, N0 β % 3 = 0 := Eventually.of_forall fun β => by dsimp only [N0]; omega
    have hres1 : ∀ᶠ β in atTop, N1 β % 3 = 1 := Eventually.of_forall fun β => by dsimp only [N1]; omega
    have hr0 : Real.sin (Real.pi * (((1 : ℤ) : ℝ) / (3 : ℕ)) * (2 * ((0 : ℕ) : ℝ) + 1)) ≠ 0 := by
      simpa using ht3
    have h0 := rat_nonCancelling_residue_joint (p := 1) (q := 3) (r := 0) hm (by omega) ht3 hr0 N0 hN0_slow
      hres0 ha hb
    have h1 := oddRat_cancelling_unbounded_joint (p := 1) (q := 3) hm ⟨1, rfl⟩ (by omega) ht3 N1 hN1_inf
      hN1_slow (by simpa using hres1) ha hb hab.ne
    have ht_eq : (((1 : ℤ) : ℝ) / (3 : ℕ)) = (1 / 3 : ℝ) := by norm_num
    rw [ht_eq, zero_pow two_ne_zero, zero_div, Complex.ofReal_zero] at h0
    rw [ht_eq] at h1
    have hu_inf : Tendsto (fun k : ℕ => ((3 * k : ℕ) : ℝ) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩ : Tendsto (fun k => 3 * k) atTop atTop))
    have hv_inf : Tendsto (fun k : ℕ => ((3 * k + 1 : ℕ) : ℝ) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩ : Tendsto (fun k => 3 * k + 1) atTop atTop))
    constructor
    · refine ⟨fun k => ((3 * k : ℕ) : ℝ) ^ 3, hu_inf, ?_, ?_⟩
      · refine (h0.2.1.comp hu_inf).congr fun k => ?_
        simp only [Function.comp_def, N0, hfloor_cube]
        rw [show 3 * (3 * k / 3) = 3 * k by omega]
      · refine (h0.2.2.comp hu_inf).congr fun k => ?_
        simp only [Function.comp_def, N0, hfloor_cube]
        rw [show 3 * (3 * k / 3) = 3 * k by omega]
    · refine ⟨fun k => ((3 * k + 1 : ℕ) : ℝ) ^ 3, hv_inf, ?_, ?_, h1.2.2.2.2.2⟩
      · refine (h1.2.2.2.1.comp hv_inf).congr fun k => ?_
        simp only [Function.comp_def, N1, hfloor_cube]
        rw [show 3 * ((3 * k + 1) / 3) + 1 = 3 * k + 1 by omega]
      · refine (h1.2.2.2.2.1.comp hv_inf).congr fun k => ?_
        simp only [Function.comp_def, N1, hfloor_cube]
        rw [show 3 * ((3 * k + 1) / 3) + 1 = 3 * k + 1 by omega]
  refine ⟨hN_inf, hN_slow, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    obtain ⟨_, ⟨v, hv_inf, hv_norm, _, _⟩⟩ := haux
    have hL_norm : Tendsto (fun k => ‖globalSusc (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow (N (v k))) m 0 (1 / 3) (v k)) (v k)‖) atTop (𝓝 ‖L‖) :=
      (hL.comp hv_inf).norm
    exact not_tendsto_atTop_of_tendsto_nhds hL_norm hv_norm
  · rintro ⟨L, hL⟩
    obtain ⟨⟨u, hu_inf, _, hu_loc⟩, ⟨v, hv_inf, _, hv_loc, hne⟩⟩ := haux
    have h1 := tendsto_nhds_unique (hL.comp hu_inf) hu_loc
    have h2 := tendsto_nhds_unique (hL.comp hv_inf) hv_loc
    exact hne (h2.symm.trans h1)

/-- For even `q ≥ 2` and coprime `p`, some `δ > 0` satisfies
`|sin(π (p/q) (2n + 1))| ≥ δ` for every `n : ℕ`. In particular, `sin(π (p/q)) ≠ 0`. -/
lemma evenRat_sin_odd_uniform_lower {p : ℤ} {q : ℕ} (hq_even : Even q) (hq2 : 2 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) :
    Real.sin (Real.pi * ((p : ℝ) / q)) ≠ 0 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ |Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (n : ℝ) + 1))| := by
  have hq_pos : 0 < q := by omega
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hsin_pi : Real.sin (Real.pi * ((p : ℝ) / q)) ≠ 0 := by
    intro hz
    rw [Real.sin_eq_zero_iff] at hz
    obtain ⟨j, hj⟩ := hz
    have h1 : (p : ℝ) = (j : ℝ) * (q : ℝ) := by
      have : (p : ℝ) / q = j := by nlinarith [Real.pi_pos]
      exact (div_eq_iff hq_ne).mp this
    have h2 : p = j * (q : ℤ) := by exact_mod_cast h1
    have hdvd : (q : ℕ) ∣ p.natAbs := by
      refine ⟨j.natAbs, ?_⟩
      have := congrArg Int.natAbs h2
      rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at this
      exact this
    have hg : Nat.gcd p.natAbs q = q := Nat.gcd_eq_right hdvd
    rw [hcop.gcd_eq_one] at hg; omega
  have hsin_odd : ∀ n : ℕ, Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (n : ℝ) + 1)) ≠ 0 := fun n hz => by
    rw [Real.sin_eq_zero_iff] at hz
    obtain ⟨j, hj⟩ := hz
    have h1 : (p : ℝ) * (2 * (n : ℝ) + 1) = (j : ℝ) * (q : ℝ) := by
      have : ((p : ℝ) / q) * (2 * (n : ℝ) + 1) = j := by nlinarith [Real.pi_pos]
      have h2 := (div_eq_iff hq_ne).mp (by linarith [show ((p : ℝ) / q) * (2 * (n : ℝ) + 1) =
        ((p : ℝ) * (2 * (n : ℝ) + 1)) / q by ring] : ((p : ℝ) * (2 * (n : ℝ) + 1)) / q = j)
      exact h2
    have h2 : p * (2 * (n : ℤ) + 1) = j * (q : ℤ) := by exact_mod_cast h1
    obtain ⟨k, rfl⟩ := hq_even
    have h2dvd_lhs : 2 ∣ (p.natAbs * (2 * n + 1)) := by
      refine ⟨j.natAbs * k, ?_⟩
      have := congrArg Int.natAbs h2
      rw [Int.natAbs_mul, Int.natAbs_mul] at this
      have hcast1 : (2 * (n : ℤ) + 1).natAbs = 2 * n + 1 := by exact_mod_cast Int.natAbs_natCast (2 * n + 1)
      have hcast2 : ((k + k : ℕ) : ℤ).natAbs = 2 * k := by rw [Int.natAbs_natCast]; omega
      rw [hcast1, hcast2] at this; linarith
    have h2dvd_p : 2 ∣ p.natAbs := by
      rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2dvd_lhs with h | h
      · exact h
      · omega
    have h2dvd_q : 2 ∣ (k + k) := ⟨k, by omega⟩
    have h2dvd_gcd : 2 ∣ Nat.gcd p.natAbs (k + k) := Nat.dvd_gcd h2dvd_p h2dvd_q
    rw [hcop.gcd_eq_one] at h2dvd_gcd; omega
  -- Take minimum over the finite residue set `Finset.range q`
  have hne : (Finset.range q).Nonempty := Finset.nonempty_range_iff.mpr hq_pos.ne'
  obtain ⟨r0, hr0_mem, hr0_min⟩ := Finset.exists_min_image (Finset.range q)
    (fun r : ℕ => |Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (r : ℝ) + 1))|) hne
  refine ⟨hsin_pi, |Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (r0 : ℝ) + 1))|,
    abs_pos.mpr (hsin_odd r0), fun n => ?_⟩
  have hmod_eq : Real.sin (Real.pi * ((p : ℝ) / q) * (2 * (n : ℝ) + 1)) =
      Real.sin (Real.pi * ((p : ℝ) / q) * (2 * ((n % q : ℕ) : ℝ) + 1)) := by
    set qn : ℕ := n / q
    have hn_eq : (n : ℝ) = (q : ℝ) * (qn : ℝ) + ((n % q : ℕ) : ℝ) := by
      have := Nat.div_add_mod n q; dsimp only [qn]; exact_mod_cast this.symm
    have hang : Real.pi * ((p : ℝ) / q) * (2 * (n : ℝ) + 1) =
        Real.pi * ((p : ℝ) / q) * (2 * ((n % q : ℕ) : ℝ) + 1) +
          ((p * (qn : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hn_eq]; push_cast; field_simp [hq_ne]; ring
    rw [hang]; exact Real.sin_add_int_mul_two_pi _ _
  rw [hmod_eq]
  exact hr0_min (n % q) (Finset.mem_range.mpr (Nat.mod_lt n hq_pos))

/-- For `m > 0`, `a ≤ 0 ≤ b` and `t = p/q` in lowest terms with even `q ≥ 2`, every
cutoff with `N/√β → 0` gives eventual `M₀^N ≠ 0`, `χ_glob → 0` and `χ_loc → c(m)`. -/
theorem evenRat_slow_unconditional {m : ℝ} {p : ℤ} {q : ℕ} (hm : 0 < m)
    (hq_even : Even q) (hq2 : 2 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0))
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 ((p : ℝ) / q) ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 ((p : ℝ) / q) β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 ((p : ℝ) / q) β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  obtain ⟨ht, δ, hδ, hge⟩ := evenRat_sin_odd_uniform_lower hq_even hq2 hcop
  exact joint_nonint_slow_bounded_away hm ht hδ N hN (Eventually.of_forall fun β => hge (N β)) ha hb

/-- Fix `m > 0`, `lam > 0` and `a ≤ 0 ≤ b`. At `t = 1/4`, every cutoff with
`N/√β → lam` gives eventual nonvanishing, `χ_glob → 2 lam²` and `χ_loc → c(m)`.
At `t = 1/6` and `N(β) = ⌊lam √β⌋`, the local limit is `c(m)` while the global observable
has no finite limit. The proof uses subsequences with `N = 6k` and `N = 6k+1`. -/
theorem evenRat_quarter_vs_sixth_contrast {m lam a b : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ N : ℝ → ℕ, Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam) →
      (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 (1 / 4) ≠ 0) ∧
      Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow (N β)) m 0 (1 / 4) β) β) atTop (𝓝 ((2 * lam ^ 2 : ℝ) : ℂ)) ∧
      Tendsto (fun β => localWindow (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow (N β)) m 0 (1 / 4) β) β a b) atTop
        (𝓝 (rotorContactSusceptibility m : ℂ))) ∧
    (let N : ℝ → ℕ := fun β => Nat.floor (lam * Real.sqrt β);
      Tendsto N atTop atTop ∧
      Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam) ∧
      Tendsto (fun β => localWindow (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow (N β)) m 0 (1 / 6) β) β a b) atTop
        (𝓝 (rotorContactSusceptibility m : ℂ)) ∧
      ¬ ∃ L : ℂ, Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow (N β)) m 0 (1 / 6) β) β) atTop (𝓝 L)) := by
  constructor
  · intro N hN
    have ht4 : Real.sin (Real.pi * (1 / 4 : ℝ)) ≠ 0 := by
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four]; positivity
    have hsq4 : ∀ n : ℕ, Real.sin (Real.pi * (1 / 4 : ℝ) * (2 * (n : ℝ) + 1)) ^ 2 = 1 / 2 := fun n => by
      have hcos : Real.cos (2 * (Real.pi * (1 / 4 : ℝ) * (2 * (n : ℝ) + 1))) = 0 := by
        rw [show 2 * (Real.pi * (1 / 4 : ℝ) * (2 * (n : ℝ) + 1)) =
          Real.pi / 2 + (n : ℝ) * Real.pi by ring]
        rw [Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
      have := Real.cos_two_mul' (Real.pi * (1 / 4 : ℝ) * (2 * (n : ℝ) + 1))
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * (1 / 4 : ℝ) * (2 * (n : ℝ) + 1))
      linarith
    have hge4 : ∀ᶠ β in atTop, (1 / 2 : ℝ) ≤ |Real.sin (Real.pi * (1 / 4 : ℝ) * (2 * (N β : ℝ) + 1))| :=
      Eventually.of_forall fun β => by
        have h1 := hsq4 (N β)
        nlinarith [sq_abs (Real.sin (Real.pi * (1 / 4 : ℝ) * (2 * (N β : ℝ) + 1))),
          abs_nonneg (Real.sin (Real.pi * (1 / 4 : ℝ) * (2 * (N β : ℝ) + 1)))]
    obtain ⟨hne, hdiff⟩ := joint_nonint_bounded_away_asymp hm ht4 (by norm_num) N hN hge4
    have hvar : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 (1 / 4) β) atTop
        (𝓝 ((2 * lam ^ 2 : ℝ) : ℂ)) := by
      have h1 := hdiff.add_const ((2 * lam ^ 2 : ℝ) : ℂ)
      rw [zero_add] at h1
      refine h1.congr fun β => ?_
      rw [hsq4 (N β), show lam ^ 2 / (1 / 2 : ℝ) = 2 * lam ^ 2 by ring, sub_add_cancel]
    exact ⟨hne, globalSusc_tendsto _ hvar, localWindow_tendsto _ (scaled_tendsto_zero hvar) ha hb⟩
  · intro N
    have hfloor_inf : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
      tendsto_atTop_atTop.mpr fun n => ⟨(n : ℝ), fun x hx => Nat.le_floor hx⟩
    have hN_inf : Tendsto N atTop atTop :=
      hfloor_inf.comp (Filter.Tendsto.const_mul_atTop hlam Real.tendsto_sqrt_atTop)
    have hN_lim : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam) := by
      have hinv : Tendsto (fun β => lam - (Real.sqrt β)⁻¹) atTop (𝓝 lam) := by
        simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_sub lam
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
        have hlt := Nat.sub_one_lt_floor (lam * Real.sqrt β)
        rw [le_div_iff₀ hs]
        have heq : (lam - (Real.sqrt β)⁻¹) * Real.sqrt β = lam * Real.sqrt β - 1 := by
          field_simp [hs.ne']
        linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
        rw [div_le_iff₀ hs]
        exact Nat.floor_le (by positivity)
    have ht6 : Real.sin (Real.pi * (((1 : ℤ) : ℝ) / (6 : ℕ))) ≠ 0 := by
      have : Real.pi * (((1 : ℤ) : ℝ) / (6 : ℕ)) = Real.pi / 6 := by norm_num; ring
      rw [this, Real.sin_pi_div_six]; norm_num
    have ht6_eq : (((1 : ℤ) : ℝ) / (6 : ℕ)) = (1 / 6 : ℝ) := by norm_num
    obtain ⟨_, δ6, hδ6, hge6⟩ := evenRat_sin_odd_uniform_lower (p := 1) (q := 6) ⟨3, rfl⟩ (by omega)
      (by norm_num)
    rw [ht6_eq] at hge6
    have ht6' : Real.sin (Real.pi * (1 / 6 : ℝ)) ≠ 0 := by rwa [ht6_eq] at ht6
    -- Local window still converges to `c(m)` because `cutoffVar` stays bounded!
    have hloc6 : Tendsto (fun β => localWindow (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow (N β)) m 0 (1 / 6) β) β a b) atTop
        (𝓝 (rotorContactSusceptibility m : ℂ)) := by
      obtain ⟨_, hdiff⟩ := joint_nonint_bounded_away_asymp hm ht6' hδ6 N hN_lim
        (Eventually.of_forall fun β => hge6 (N β))
      have hsc : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 (1 / 6) β / (β : ℂ)) atTop (𝓝 0) := by
        have hrem : Tendsto (fun β => ((lam ^ 2 / Real.sin (Real.pi * (1 / 6 : ℝ) *
            (2 * (N β : ℝ) + 1)) ^ 2 : ℝ) : ℂ) / (β : ℂ)) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hlim : Tendsto (fun β : ℝ => (lam ^ 2 / δ6 ^ 2) * β⁻¹) atTop (𝓝 0) := by
            have h := tendsto_inv_atTop_zero.const_mul (lam ^ 2 / δ6 ^ 2); rw [mul_zero] at h; exact h
          refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
          rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hβ, abs_of_nonneg (by positivity), div_eq_mul_inv]
          have hsq : δ6 ^ 2 ≤ Real.sin (Real.pi * (1 / 6 : ℝ) * (2 * (N β : ℝ) + 1)) ^ 2 := by
            have := pow_le_pow_left₀ hδ6.le (hge6 (N β)) 2; rwa [sq_abs] at this
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq) (by positivity)
        have h1 := (scaled_tendsto_zero hdiff).add hrem
        rw [add_zero] at h1
        exact h1.congr fun β => by rw [sub_div, sub_add_cancel]
      exact localWindow_tendsto _ hsc ha hb
    refine ⟨hN_inf, hN_lim, hloc6, ?_⟩
    -- Oscillation of `χ_glob`: `N0(β) = 6 * (N β / 6)` gives `4 lam²`, `N1(β) = 6 * (N β / 6) + 1` gives `lam²`
    rintro ⟨L, hL⟩
    set N0 : ℝ → ℕ := fun β => 6 * (N β / 6)
    set N1 : ℝ → ℕ := fun β => 6 * (N β / 6) + 1
    have hN0_lim : Tendsto (fun β => (N0 β : ℝ) / Real.sqrt β) atTop (𝓝 lam) := by
      have hlo : Tendsto (fun β => (N β : ℝ) / Real.sqrt β - 6 * (Real.sqrt β)⁻¹) atTop (𝓝 lam) := by
        have h := hN_lim.sub ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul 6)
        rw [mul_zero, sub_zero] at h; exact h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hN_lim ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
        have h1 : (N β : ℝ) - 6 ≤ (N0 β : ℝ) := by
          have : N β ≤ 6 * (N β / 6) + 6 := by omega
          have : (N β : ℝ) ≤ (N0 β : ℝ) + 6 := by exact_mod_cast this
          linarith
        rw [show (N β : ℝ) / Real.sqrt β - 6 * (Real.sqrt β)⁻¹ = ((N β : ℝ) - 6) / Real.sqrt β by
          field_simp [hs.ne']]
        exact div_le_div_of_nonneg_right h1 hs.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_div_le (N β) 6) (Real.sqrt_nonneg β)
    have hN1_lim : Tendsto (fun β => (N1 β : ℝ) / Real.sqrt β) atTop (𝓝 lam) := by
      have h := hN0_lim.add (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      simp only [Function.comp_def, N1, N0]; push_cast; rw [add_div, one_div]
    have hr0 : Real.sin (Real.pi * (((1 : ℤ) : ℝ) / (6 : ℕ)) * (2 * ((0 : ℕ) : ℝ) + 1)) ≠ 0 := by
      simpa using ht6
    have hr1 : Real.sin (Real.pi * (((1 : ℤ) : ℝ) / (6 : ℕ)) * (2 * ((1 : ℕ) : ℝ) + 1)) ≠ 0 := by
      rw [show Real.pi * (((1 : ℤ) : ℝ) / (6 : ℕ)) * (2 * ((1 : ℕ) : ℝ) + 1) = Real.pi / 2 by
        norm_num; ring, Real.sin_pi_div_two]; norm_num
    have h0 := (rat_nonCancelling_residue_joint (p := 1) (q := 6) (r := 0) hm (by omega) ht6 hr0 N0 hN0_lim
      (Eventually.of_forall fun _ => by dsimp only [N0]; omega) ha hb).2.1
    have h1 := (rat_nonCancelling_residue_joint (p := 1) (q := 6) (r := 1) hm (by omega) ht6 hr1 N1 hN1_lim
      (Eventually.of_forall fun _ => by dsimp only [N1]; omega) ha hb).2.1
    have hval0 : Real.sin (Real.pi * (((1 : ℤ) : ℝ) / (6 : ℕ)) * (2 * ((0 : ℕ) : ℝ) + 1)) ^ 2 = 1 / 4 := by
      rw [show Real.pi * (((1 : ℤ) : ℝ) / (6 : ℕ)) * (2 * ((0 : ℕ) : ℝ) + 1) = Real.pi / 6 by
        norm_num; ring, Real.sin_pi_div_six]; norm_num
    have hval1 : Real.sin (Real.pi * (((1 : ℤ) : ℝ) / (6 : ℕ)) * (2 * ((1 : ℕ) : ℝ) + 1)) ^ 2 = 1 := by
      rw [show Real.pi * (((1 : ℤ) : ℝ) / (6 : ℕ)) * (2 * ((1 : ℕ) : ℝ) + 1) = Real.pi / 2 by
        norm_num; ring, Real.sin_pi_div_two]; norm_num
    rw [hval0, ht6_eq, show lam ^ 2 / (1 / 4 : ℝ) = 4 * lam ^ 2 by ring] at h0
    rw [hval1, ht6_eq, div_one] at h1
    have hfloor_sq : ∀ n : ℕ, N (((n : ℝ) / lam) ^ 2) = n := fun n => by
      dsimp only [N]
      rw [Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) / lam), mul_div_cancel₀ _ hlam.ne']
      exact Nat.floor_natCast n
    have hu_inf : Tendsto (fun k : ℕ => (((6 * k : ℕ) : ℝ) / lam) ^ 2) atTop atTop := by
      have h := (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩ : Tendsto (fun k => 6 * k) atTop atTop)).atTop_div_const hlam
      exact (tendsto_pow_atTop two_ne_zero).comp h
    have hv_inf : Tendsto (fun k : ℕ => (((6 * k + 1 : ℕ) : ℝ) / lam) ^ 2) atTop atTop := by
      have h := (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩ : Tendsto (fun k => 6 * k + 1) atTop atTop)).atTop_div_const hlam
      exact (tendsto_pow_atTop two_ne_zero).comp h
    have hlim0 : Tendsto (fun k : ℕ => globalSusc (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow (N ((((6 * k : ℕ) : ℝ) / lam) ^ 2))) m 0 (1 / 6)
          ((((6 * k : ℕ) : ℝ) / lam) ^ 2)) ((((6 * k : ℕ) : ℝ) / lam) ^ 2))
        atTop (𝓝 ((4 * lam ^ 2 : ℝ) : ℂ)) := by
      refine (h0.comp hu_inf).congr fun k => ?_
      simp only [Function.comp_def, N0, hfloor_sq]
      rw [show 6 * (6 * k / 6) = 6 * k by omega]
    have hlim1 : Tendsto (fun k : ℕ => globalSusc (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow (N ((((6 * k + 1 : ℕ) : ℝ) / lam) ^ 2))) m 0 (1 / 6)
          ((((6 * k + 1 : ℕ) : ℝ) / lam) ^ 2)) ((((6 * k + 1 : ℕ) : ℝ) / lam) ^ 2))
        atTop (𝓝 ((lam ^ 2 : ℝ) : ℂ)) := by
      refine (h1.comp hv_inf).congr fun k => ?_
      simp only [Function.comp_def, N1, hfloor_sq]
      rw [show 6 * ((6 * k + 1) / 6) + 1 = 6 * k + 1 by omega]
    have heqL := (tendsto_nhds_unique (hL.comp hu_inf) hlim0).symm.trans
      (tendsto_nhds_unique (hL.comp hv_inf) hlim1)
    have hR : 4 * lam ^ 2 = lam ^ 2 := Complex.ofReal_injective heqL
    nlinarith

/-- For any irrational `t` and positive integer `k`, `sin(k π t) ≠ 0`. -/
lemma irrational_sin_nat_mul_pi_ne_zero {t : ℝ} (ht : Irrational t) {k : ℕ} (hk : 0 < k) :
    Real.sin ((k : ℝ) * Real.pi * t) ≠ 0 := by
  intro hz
  rw [Real.sin_eq_zero_iff] at hz
  obtain ⟨j, hj⟩ := hz
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have ht_eq : t = ((j : ℚ) / (k : ℚ) : ℚ) := by
    push_cast
    have : (k : ℝ) * t = j := by nlinarith [Real.pi_pos]
    exact (eq_div_iff hk_ne).mpr (by linarith)
  exact ht ⟨(j : ℚ) / (k : ℚ), ht_eq.symm⟩

/-- Fix irrational `t`, `m > 0` and `a ≤ 0 ≤ b`. With `N/√β → 0` and
`|sin(πt(2N+1))| ≥ δ > 0` eventually, `M₀^N ≠ 0` eventually, `χ_glob → 0` and `χ_loc → c(m)`. -/
theorem irrational_slow_bounded_away {m t δ : ℝ} (hm : 0 < m) (ht : Irrational t) (hδ : 0 < δ)
    (N : ℝ → ℕ) (hN : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0))
    (hsin : ∀ᶠ β in atTop, δ ≤ |Real.sin (Real.pi * t * (2 * (N β : ℝ) + 1))|)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ᶠ β in atTop, cutoffMoment (sectorWindow (N β)) 0 (2 * Real.pi * m / β) 0 t ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β a b) atTop
      (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  have hs : Real.sin (Real.pi * t) ≠ 0 := by
    have := irrational_sin_nat_mul_pi_ne_zero ht one_pos; simpa using this
  exact joint_nonint_slow_bounded_away hm hs hδ N hN hsin ha hb

set_option maxHeartbeats 400000 in
/-- For irrational `t`, `m > 0` and `lam > 0`, the cutoff `N = ⌊lam √β⌋` tends to
infinity with `N/√β → lam`. The global observable has no finite complex limit. -/
theorem irrational_intermediate_oscillation {m t lam : ℝ} (hm : 0 < m)
    (ht : Irrational t) (hlam : 0 < lam) :
    let N : ℝ → ℕ := fun β => Nat.floor (lam * Real.sqrt β)
    Tendsto N atTop atTop ∧
    Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam) ∧
    ¬ ∃ L : ℂ, Tendsto (fun β => globalSusc (rotorContactSusceptibility m)
      (cutoffVar (sectorWindow (N β)) m 0 t β) β) atTop (𝓝 L) := by
  intro N
  have hfloor_inf : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨(n : ℝ), fun x hx => Nat.le_floor hx⟩
  have hN_inf : Tendsto N atTop atTop :=
    hfloor_inf.comp (Filter.Tendsto.const_mul_atTop hlam Real.tendsto_sqrt_atTop)
  have hN_lim : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 lam) := by
    have hinv : Tendsto (fun β => lam - (Real.sqrt β)⁻¹) atTop (𝓝 lam) := by
      simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_sub lam
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
      have hlt := Nat.sub_one_lt_floor (lam * Real.sqrt β)
      rw [le_div_iff₀ hs]
      have heq : (lam - (Real.sqrt β)⁻¹) * Real.sqrt β = lam * Real.sqrt β - 1 := by field_simp [hs.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hs : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
      rw [div_le_iff₀ hs]; exact Nat.floor_le (by positivity)
  refine ⟨hN_inf, hN_lim, ?_⟩
  rintro ⟨L, hL⟩
  have hs1 : Real.sin (Real.pi * t) ≠ 0 := by
    have := irrational_sin_nat_mul_pi_ne_zero ht one_pos; simpa using this
  have hs2 : Real.sin (2 * Real.pi * t) ≠ 0 := by
    have := irrational_sin_nat_mul_pi_ne_zero ht (by omega : 0 < 2); simpa using this
  have hs4 : Real.sin (4 * Real.pi * t) ≠ 0 := by
    have := irrational_sin_nat_mul_pi_ne_zero ht (by omega : 0 < 4); simpa using this
  have hs6 : Real.sin (6 * Real.pi * t) ≠ 0 := by
    have := irrational_sin_nat_mul_pi_ne_zero ht (by omega : 0 < 6); simpa using this
  set φ : ℕ → ℝ := fun n => Real.pi * t * (2 * (n : ℝ) + 1)
  have hfloor_sq : ∀ n : ℕ, N (((n : ℝ) / lam) ^ 2) = n := fun n => by
    dsimp only [N]
    rw [Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ) / lam), mul_div_cancel₀ _ hlam.ne']
    exact Nat.floor_natCast n
  have hβ_inf : Tendsto (fun n : ℕ => ((n : ℝ) / lam) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.atTop_div_const hlam)
  by_cases hbdd : ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ n ≥ N0, δ ≤ |Real.sin (φ n)|
  · -- Case 1: `|sin(φ n)|` stays bounded below ⇒ `cos(2 φ n)` converges, contradicting irrationality
    obtain ⟨δ, hδ, N0, hge⟩ := hbdd
    have hsin_ev : ∀ᶠ β in atTop, δ ≤ |Real.sin (φ (N β))| :=
      (hN_inf.eventually_ge_atTop N0).mono fun β h => hge (N β) h
    obtain ⟨_, hdiff⟩ := joint_nonint_bounded_away_asymp hm hs1 hδ N hN_lim hsin_ev
    have hseq : Tendsto (fun n : ℕ => ((lam ^ 2 / Real.sin (φ n) ^ 2 : ℝ) : ℂ)) atTop (𝓝 L) := by
      have h1 : Tendsto (fun β => ((lam ^ 2 / Real.sin (φ (N β)) ^ 2 : ℝ) : ℂ)) atTop (𝓝 L) := by
        have hsub := hL.sub hdiff
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        rw [globalSusc_eq _ _ hβ]; ring
      exact (h1.comp hβ_inf).congr fun n => by simp only [Function.comp_def, hfloor_sq]
    have hseq_re : Tendsto (fun n : ℕ => lam ^ 2 / Real.sin (φ n) ^ 2) atTop (𝓝 L.re) :=
      (Complex.continuous_re.continuousAt.tendsto.comp hseq).congr fun n => by
        simp only [Function.comp_def, Complex.ofReal_re]
    have hLre_ge : lam ^ 2 ≤ L.re := by
      refine ge_of_tendsto hseq_re ?_
      filter_upwards [eventually_ge_atTop N0] with n hn
      have hsp : 0 < Real.sin (φ n) ^ 2 := by
        have h1 := pow_le_pow_left₀ hδ.le (hge n hn) 2
        rw [sq_abs] at h1
        exact lt_of_lt_of_le (sq_pos_of_pos hδ) h1
      rw [le_div_iff₀ hsp]
      have hle1 : Real.sin (φ n) ^ 2 ≤ 1 := by
        have := Real.sin_sq_add_cos_sq (φ n); nlinarith [sq_nonneg (Real.cos (φ n))]
      nlinarith
    have hLre_pos : 0 < L.re := lt_of_lt_of_le (by positivity) hLre_ge
    have hsin2 : Tendsto (fun n : ℕ => Real.sin (φ n) ^ 2) atTop (𝓝 (lam ^ 2 / L.re)) := by
      have h := (hseq_re.inv₀ hLre_pos.ne').const_mul (lam ^ 2)
      rw [← div_eq_mul_inv] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop N0] with n hn
      have hsn : Real.sin (φ n) ^ 2 ≠ 0 := by
        have := hge n hn; intro hz; rw [sq_eq_zero_iff] at hz; rw [hz, abs_zero] at this; linarith
      field_simp [hlam.ne', hsn]
    set c := 1 - 2 * (lam ^ 2 / L.re)
    have hcos2 : Tendsto (fun n : ℕ => Real.cos (2 * φ n)) atTop (𝓝 c) := by
      have h := (hsin2.const_mul 2).const_sub 1
      refine h.congr fun n => ?_
      have := Real.cos_two_mul' (φ n)
      have := Real.sin_sq_add_cos_sq (φ n); linarith
    -- `cos(2 φ (n+2)) + cos(2 φ n) = 2 cos(4π t) cos(2 φ (n+1))`
    have hrec_lhs : Tendsto (fun n : ℕ => Real.cos (2 * φ (n + 2)) + Real.cos (2 * φ n)) atTop (𝓝 (2 * c)) := by
      have h := (hcos2.comp (tendsto_add_atTop_nat 2)).add hcos2
      rw [show c + c = 2 * c by ring] at h; exact h
    have hrec_rhs : Tendsto (fun n : ℕ => 2 * Real.cos (4 * Real.pi * t) * Real.cos (2 * φ (n + 1)))
        atTop (𝓝 (2 * Real.cos (4 * Real.pi * t) * c)) :=
      (hcos2.comp (tendsto_add_atTop_nat 1)).const_mul _
    have hrec_eq : (fun n : ℕ => Real.cos (2 * φ (n + 2)) + Real.cos (2 * φ n)) =
        (fun n : ℕ => 2 * Real.cos (4 * Real.pi * t) * Real.cos (2 * φ (n + 1))) := by
      funext n
      have h1 : 2 * φ (n + 2) = 2 * φ (n + 1) + 4 * Real.pi * t := by dsimp only [φ]; push_cast; ring
      have h2 : 2 * φ n = 2 * φ (n + 1) - 4 * Real.pi * t := by dsimp only [φ]; push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
    rw [hrec_eq] at hrec_lhs
    have hc_eq : 2 * c = 2 * Real.cos (4 * Real.pi * t) * c :=
      tendsto_nhds_unique hrec_lhs hrec_rhs
    have hcos4_ne : Real.cos (4 * Real.pi * t) ≠ 1 := by
      intro h1
      have hsq := Real.sin_sq_add_cos_sq (4 * Real.pi * t)
      rw [h1] at hsq
      have : Real.sin (4 * Real.pi * t) = 0 := by nlinarith
      exact hs4 this
    have hc0 : c = 0 := by
      have hmul : (1 - Real.cos (4 * Real.pi * t)) * c = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hcos4_ne.symm)
    rw [hc0] at hcos2
    -- Then `sin(2 φ n) → 0`, contradicting `sin² + cos² = 1`
    have hsin2_0 : Tendsto (fun n : ℕ => Real.sin (2 * φ n)) atTop (𝓝 0) := by
      have h := ((hcos2.const_mul (Real.cos (4 * Real.pi * t))).sub
        (hcos2.comp (tendsto_add_atTop_nat 1))).div_const (Real.sin (4 * Real.pi * t))
      rw [mul_zero, sub_self, zero_div] at h
      refine h.congr fun n => ?_
      dsimp only [Function.comp_def]
      have h1 : 2 * φ (n + 1) = 2 * φ n + 4 * Real.pi * t := by dsimp only [φ]; push_cast; ring
      rw [h1, Real.cos_add]; field_simp [hs4]; ring
    have h1_eq_0 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      have h := (hsin2_0.pow 2).add (hcos2.pow 2)
      rw [zero_pow two_ne_zero, add_zero] at h
      exact h.congr fun n => Real.sin_sq_add_cos_sq (2 * φ n)
    have : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h1_eq_0
    norm_num at this
  · -- Case 2: `∃ n_k → ∞` with `sin(φ (n_k)) → 0`; compare `n_k + 1` and `n_k + 2` via `N_good`
    push Not at hbdd
    have hex : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ |Real.sin (φ n)| < 1 / ((k : ℝ) + 1) :=
      fun k => hbdd (1 / ((k : ℝ) + 1)) (by positivity) k
    choose nk hnk_ge hnk_lt using hex
    have hnk_inf : Tendsto nk atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => hk.trans (hnk_ge k)⟩
    have hsin_nk0 : Tendsto (fun k => Real.sin (φ (nk k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
          fun k => by simp [one_div]
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact (hnk_lt k).le) hinv
    -- Set `δ := min (|sin(2πt)| / 4) (|sin(4πt)| / 4) > 0` and build `N_good`
    set δ := min (|Real.sin (2 * Real.pi * t)| / 4) (|Real.sin (4 * Real.pi * t)| / 4)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    set N_good : ℝ → ℕ := fun β => if δ ≤ |Real.sin (φ (N β))| then N β else N β + 1
    have hNgood_lim : Tendsto (fun β => (N_good β : ℝ) / Real.sqrt β) atTop (𝓝 lam) := by
      have hhi : Tendsto (fun β => (N β : ℝ) / Real.sqrt β + (Real.sqrt β)⁻¹) atTop (𝓝 lam) := by
        simpa using hN_lim.add (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hN_lim hhi ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg β)
        dsimp only [N_good]; split_ifs <;> [exact le_rfl; (push_cast; linarith)]
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        rw [show (N β : ℝ) / Real.sqrt β + (Real.sqrt β)⁻¹ = ((N β : ℝ) + 1) / Real.sqrt β by
          rw [add_div, one_div]]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg β)
        dsimp only [N_good]; split_ifs <;> [linarith; (push_cast; exact le_rfl)]
    have hNgood_sin : ∀ β : ℝ, δ ≤ |Real.sin (φ (N_good β))| := fun β => by
      dsimp only [N_good]
      split_ifs with h
      · exact h
      · push Not at h
        have hdiff_ang : φ (N β + 1) - φ (N β) = 2 * Real.pi * t := by
          dsimp only [φ]; push_cast; ring
        have htri : |Real.sin (2 * Real.pi * t)| ≤ |Real.sin (φ (N β + 1))| + |Real.sin (φ (N β))| := by
          rw [← hdiff_ang, Real.sin_sub]
          calc _ ≤ |Real.sin (φ (N β + 1)) * Real.cos (φ (N β))| +
                |Real.cos (φ (N β + 1)) * Real.sin (φ (N β))| := abs_sub _ _
            _ ≤ |Real.sin (φ (N β + 1))| * 1 + 1 * |Real.sin (φ (N β))| := by
                rw [abs_mul, abs_mul]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
            _ = _ := by ring
        have hδ_le : δ ≤ |Real.sin (2 * Real.pi * t)| / 4 := min_le_left _ _
        linarith
    obtain ⟨_, hdiff_good⟩ := joint_nonint_bounded_away_asymp hm hs1 hδ N_good hNgood_lim
      (Eventually.of_forall hNgood_sin)
    -- Show `sin²(φ(nk k + 1)) → sin²(2π t)` and `sin²(φ(nk k + 2)) → sin²(4π t)`
    have hshift_sq : ∀ (j : ℕ), Tendsto (fun k => Real.sin (φ (nk k + j)) ^ 2) atTop
        (𝓝 (Real.sin ((2 * (j : ℝ)) * Real.pi * t) ^ 2)) := fun j => by
      have hcos2_1 : Tendsto (fun k => Real.cos (φ (nk k)) ^ 2) atTop (𝓝 1) := by
        have h := (hsin_nk0.pow 2).const_sub 1
        rw [zero_pow two_ne_zero, sub_zero] at h
        exact h.congr fun k => by have := Real.sin_sq_add_cos_sq (φ (nk k)); linarith
      have hcross0 : Tendsto (fun k => 2 * Real.sin (φ (nk k)) * Real.cos (φ (nk k)) *
          Real.sin ((2 * (j : ℝ)) * Real.pi * t) * Real.cos ((2 * (j : ℝ)) * Real.pi * t))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hlim : Tendsto (fun k => 2 * ‖Real.sin (φ (nk k))‖) atTop (𝓝 0) := by
          have h := (tendsto_zero_iff_norm_tendsto_zero.mp hsin_nk0).const_mul 2
          rw [mul_zero] at h; exact h
        refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) hlim
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have h1 : 2 * |Real.sin (φ (nk k))| * |Real.cos (φ (nk k))| ≤ 2 * |Real.sin (φ (nk k))| := by
          have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (φ (nk k)))
            (by positivity : 0 ≤ 2 * |Real.sin (φ (nk k))|)
          linarith
        have h2 : 2 * |Real.sin (φ (nk k))| * |Real.cos (φ (nk k))| *
            |Real.sin (2 * (j : ℝ) * Real.pi * t)| ≤ 2 * |Real.sin (φ (nk k))| := by
          have := mul_le_mul h1 (Real.abs_sin_le_one (2 * (j : ℝ) * Real.pi * t))
            (abs_nonneg _) (by positivity)
          linarith
        have h3 := mul_le_mul h2 (Real.abs_cos_le_one (2 * (j : ℝ) * Real.pi * t))
          (abs_nonneg _) (by positivity)
        linarith
      have hcomb := (((hsin_nk0.pow 2).mul_const (Real.cos ((2 * (j : ℝ)) * Real.pi * t) ^ 2)).add
        (hcos2_1.mul_const (Real.sin ((2 * (j : ℝ)) * Real.pi * t) ^ 2))).add hcross0
      rw [zero_pow two_ne_zero, zero_mul, one_mul, zero_add, add_zero] at hcomb
      refine hcomb.congr fun k => ?_
      have hang : φ (nk k + j) = φ (nk k) + (2 * (j : ℝ)) * Real.pi * t := by
        dsimp only [φ]; push_cast; ring
      rw [hang, Real.sin_add]; ring
    have hs1_lim : Tendsto (fun k => Real.sin (φ (nk k + 1)) ^ 2) atTop
        (𝓝 (Real.sin (2 * Real.pi * t) ^ 2)) := by simpa using hshift_sq 1
    have hs2_lim : Tendsto (fun k => Real.sin (φ (nk k + 2)) ^ 2) atTop
        (𝓝 (Real.sin (4 * Real.pi * t) ^ 2)) := by
      have h := hshift_sq 2
      simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 = 4 by norm_num] using h
    -- Extract limit `L` along `β₁ k = ((nk k + 1) / lam)²` and `β₂ k = ((nk k + 2) / lam)²`
    have hβ1_inf : Tendsto (fun k => (((nk k + 1 : ℕ) : ℝ) / lam) ^ 2) atTop atTop :=
      hβ_inf.comp ((tendsto_add_atTop_nat 1).comp hnk_inf)
    have hβ2_inf : Tendsto (fun k => (((nk k + 2 : ℕ) : ℝ) / lam) ^ 2) atTop atTop :=
      hβ_inf.comp ((tendsto_add_atTop_nat 2).comp hnk_inf)
    have hL1 : L = ((lam ^ 2 / Real.sin (2 * Real.pi * t) ^ 2 : ℝ) : ℂ) := by
      have hev_good : ∀ᶠ k in atTop, N_good ((((nk k + 1 : ℕ) : ℝ) / lam) ^ 2) = nk k + 1 := by
        have hlt : δ ^ 2 < Real.sin (2 * Real.pi * t) ^ 2 := by
          have h1 : δ ≤ |Real.sin (2 * Real.pi * t)| / 4 := min_le_left _ _
          have h2 : δ < |Real.sin (2 * Real.pi * t)| := by linarith [abs_pos.mpr hs2]
          have := pow_lt_pow_left₀ h2 hδ.le two_ne_zero; rwa [sq_abs] at this
        filter_upwards [hs1_lim.eventually (lt_mem_nhds hlt)] with k hk
        dsimp only [N_good]
        rw [hfloor_sq]
        have hge : δ ≤ |Real.sin (φ (nk k + 1))| := by
          nlinarith [sq_abs (Real.sin (φ (nk k + 1))), abs_nonneg (Real.sin (φ (nk k + 1)))]
        simp [hge]
      have hval_lim : Tendsto (fun k => ((lam ^ 2 / Real.sin (φ (nk k + 1)) ^ 2 : ℝ) : ℂ))
          atTop (𝓝 ((lam ^ 2 / Real.sin (2 * Real.pi * t) ^ 2 : ℝ) : ℂ)) := by
        have hr : Tendsto (fun k => lam ^ 2 / Real.sin (φ (nk k + 1)) ^ 2) atTop
            (𝓝 (lam ^ 2 / Real.sin (2 * Real.pi * t) ^ 2)) := by
          have h := (hs1_lim.inv₀ (pow_ne_zero 2 hs2)).const_mul (lam ^ 2)
          rw [← div_eq_mul_inv] at h
          exact h.congr fun k => (div_eq_mul_inv _ _).symm
        exact (Complex.continuous_ofReal.tendsto _).comp hr
      have hglob_eq : Tendsto (fun k => globalSusc (rotorContactSusceptibility m)
          (cutoffVar (sectorWindow (N ((((nk k + 1 : ℕ) : ℝ) / lam) ^ 2))) m 0 t
            ((((nk k + 1 : ℕ) : ℝ) / lam) ^ 2)) ((((nk k + 1 : ℕ) : ℝ) / lam) ^ 2))
          atTop (𝓝 ((lam ^ 2 / Real.sin (2 * Real.pi * t) ^ 2 : ℝ) : ℂ)) := by
        have h := (hdiff_good.comp hβ1_inf).add hval_lim
        rw [zero_add] at h
        refine h.congr' ?_
        filter_upwards [hβ1_inf.eventually_gt_atTop 0, hev_good] with k hkpos hkg
        simp only [Function.comp_def]
        rw [globalSusc_eq _ _ hkpos, hkg, hfloor_sq, sub_add_cancel]
      exact tendsto_nhds_unique (hL.comp hβ1_inf) hglob_eq
    have hL2 : L = ((lam ^ 2 / Real.sin (4 * Real.pi * t) ^ 2 : ℝ) : ℂ) := by
      have hev_good : ∀ᶠ k in atTop, N_good ((((nk k + 2 : ℕ) : ℝ) / lam) ^ 2) = nk k + 2 := by
        have hlt : δ ^ 2 < Real.sin (4 * Real.pi * t) ^ 2 := by
          have h1 : δ ≤ |Real.sin (4 * Real.pi * t)| / 4 := min_le_right _ _
          have h2 : δ < |Real.sin (4 * Real.pi * t)| := by linarith [abs_pos.mpr hs4]
          have := pow_lt_pow_left₀ h2 hδ.le two_ne_zero; rwa [sq_abs] at this
        filter_upwards [hs2_lim.eventually (lt_mem_nhds hlt)] with k hk
        dsimp only [N_good]
        rw [hfloor_sq]
        have hge : δ ≤ |Real.sin (φ (nk k + 2))| := by
          nlinarith [sq_abs (Real.sin (φ (nk k + 2))), abs_nonneg (Real.sin (φ (nk k + 2)))]
        simp [hge]
      have hval_lim : Tendsto (fun k => ((lam ^ 2 / Real.sin (φ (nk k + 2)) ^ 2 : ℝ) : ℂ))
          atTop (𝓝 ((lam ^ 2 / Real.sin (4 * Real.pi * t) ^ 2 : ℝ) : ℂ)) := by
        have hr : Tendsto (fun k => lam ^ 2 / Real.sin (φ (nk k + 2)) ^ 2) atTop
            (𝓝 (lam ^ 2 / Real.sin (4 * Real.pi * t) ^ 2)) := by
          have h := (hs2_lim.inv₀ (pow_ne_zero 2 hs4)).const_mul (lam ^ 2)
          rw [← div_eq_mul_inv] at h
          exact h.congr fun k => (div_eq_mul_inv _ _).symm
        exact (Complex.continuous_ofReal.tendsto _).comp hr
      have hglob_eq : Tendsto (fun k => globalSusc (rotorContactSusceptibility m)
          (cutoffVar (sectorWindow (N ((((nk k + 2 : ℕ) : ℝ) / lam) ^ 2))) m 0 t
            ((((nk k + 2 : ℕ) : ℝ) / lam) ^ 2)) ((((nk k + 2 : ℕ) : ℝ) / lam) ^ 2))
          atTop (𝓝 ((lam ^ 2 / Real.sin (4 * Real.pi * t) ^ 2 : ℝ) : ℂ)) := by
        have h := (hdiff_good.comp hβ2_inf).add hval_lim
        rw [zero_add] at h
        refine h.congr' ?_
        filter_upwards [hβ2_inf.eventually_gt_atTop 0, hev_good] with k hkpos hkg
        simp only [Function.comp_def]
        rw [globalSusc_eq _ _ hkpos, hkg, hfloor_sq, sub_add_cancel]
      exact tendsto_nhds_unique (hL.comp hβ2_inf) hglob_eq
    have hsin_eq : Real.sin (2 * Real.pi * t) ^ 2 = Real.sin (4 * Real.pi * t) ^ 2 := by
      have hR := Complex.ofReal_injective (hL1.symm.trans hL2)
      have hne2 : Real.sin (2 * Real.pi * t) ^ 2 ≠ 0 := pow_ne_zero 2 hs2
      have hne4 : Real.sin (4 * Real.pi * t) ^ 2 ≠ 0 := pow_ne_zero 2 hs4
      have hmul : lam ^ 2 * Real.sin (4 * Real.pi * t) ^ 2 = lam ^ 2 * Real.sin (2 * Real.pi * t) ^ 2 := by
        exact (div_eq_div_iff hne2 hne4).mp hR
      exact (mul_left_cancel₀ (pow_ne_zero 2 hlam.ne') hmul).symm
    -- `sin²(4πt) = 4 sin²(2πt) cos²(2πt) = sin²(2πt)` ⇒ `4 cos²(2πt) = 1` ⇒ `sin(6πt) = 0`, contradiction!
    have h4cos2 : 4 * Real.cos (2 * Real.pi * t) ^ 2 = 1 := by
      have h2 := Real.sin_two_mul (2 * Real.pi * t)
      rw [show 2 * (2 * Real.pi * t) = 4 * Real.pi * t by ring] at h2
      have hsq : Real.sin (4 * Real.pi * t) ^ 2 = 4 * Real.sin (2 * Real.pi * t) ^ 2 *
          Real.cos (2 * Real.pi * t) ^ 2 := by rw [h2]; ring
      have hmul : Real.sin (2 * Real.pi * t) ^ 2 * (4 * Real.cos (2 * Real.pi * t) ^ 2) =
          Real.sin (2 * Real.pi * t) ^ 2 * 1 := by linarith
      exact mul_left_cancel₀ (pow_ne_zero 2 hs2) hmul
    have hcos6 : Real.cos (6 * Real.pi * t) ^ 2 = 1 := by
      have h3 : Real.cos (6 * Real.pi * t) =
          Real.cos (2 * Real.pi * t) * (4 * Real.cos (2 * Real.pi * t) ^ 2 - 3) := by
        rw [show 6 * Real.pi * t = 3 * (2 * Real.pi * t) by ring, Real.cos_three_mul]; ring
      rw [h3, h4cos2]; nlinarith
    have hsin6_sq : Real.sin (6 * Real.pi * t) ^ 2 = 0 := by
      have := Real.sin_sq_add_cos_sq (6 * Real.pi * t); linarith
    exact hs6 (sq_eq_zero_iff.mp hsin6_sq)

/-! ## Section 6: Provenance Records -/

def t001_79_halfInt_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorJointNonInteger.halfInt_joint_slow_and_intermediate"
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
    reasoningEffort := .high
  }

def t001_79_nonint_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#DEF-03"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorJointNonInteger.oddRat_cancelling_unbounded_joint"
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
    reasoningEffort := .high
  }

end

end LeanHEP.Topics.StrongCP.RotorJointNonInteger
