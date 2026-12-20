import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_27
import LeanHEP.Topics.StrongCP.Extensions.T001_60
import LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Conditioned Poisson–Bessel moments and the corrected EQ-19 asymptotic (T001-92)

Resolves `ANOM-001-11` for Ai:2020ptm (arXiv:2001.07152v5, `CPlimits.tex` L2176–2183,
`Ai:2020ptm#EQ-19`).

For integer topological charge `d ∈ ℤ` and `t = κ Ω > 0`, consider pairs `(n, n̄) ∈ ℕ²`
with `n - n̄ = d` weighted by `t^(n + n̄) / (n! n̄!)`. We prove in Lean 4 (using
`LeanHEP.Topics.StrongCP.AnalyticInsertion.besselI` from `T001_27.lean`, also used in `T001_42.lean`):

1. Exact partition sum `Z_d(t) = I_d(2t)` (for all `t : ℝ`), first moment
   `E[n | d] = t I_{d-1}(2t) / I_d(2t)` (for `t > 0`, formula holds for all `t : ℝ`),
   unnormalized mixed moment `∑_{n - n̄ = d} n n̄ w(n, n̄) = t² I_d(2t)` (for all `t : ℝ`),
   second moment `E[n² | d] = t² + d t I_{d-1}(2t) / I_d(2t)` (for `t > 0`),
   and relative variance `relVar d t = r_d(2t)² + (d / t) r_d(2t) - 1` (for `t > 0`), where
   `r_d(x) = I_d(x) / I_{d-1}(x)`.
2. Exact Riccati ODE `r_d'(x) = 1 - ((2d - 1) / x) r_d(x) - r_d(x)²` for `x > 0`, yielding
   `relVar d t = r_d(2t) / (2t) - r_d'(2t)` for `t > 0`.
3. Strict positivity `0 < relVar d t` for all `d ∈ ℤ` and `t > 0`, giving the global lower
   bound `1 - d / x < r_d(x)` for all `x > 0`.
4. Quantitative `O(x⁻³)` expansion of `r_d(x)` (for `x ≥ 6`) via an elementary barrier lemma, yielding
   - `relVar d t = 1/(2t) - (2d - 1)/(4t²) + O(t⁻³)` (for `t ≥ 3`),
   - `relStd d t = 1/√(2t) - (2d - 1)/(4√2 · t^(3/2)) + O(t⁻⁵/²)` (for `t ≥ 3`),
   - `√(2t) · relStd d t → 1` and `t√t · (relStd d t - 1/√(2t)) → -(2d - 1)/(4√2)` as `t → ∞`,
   for every fixed `d ∈ ℤ`.
5. Formal refutation `paper_sqrt_false_for_all_d`: the printed large-`t` asymptotic
   `√(d / t)` fails for every integer `d ∈ ℤ` (since `√t · relStd d t → 1/√2`, whereas
   `√t · √(d / t) = √d ≠ 1/√2` for all `d ∈ ℤ`, with `Real.sqrt` returning `0` when `d < 0, t > 0`).

Note: `LeanHEP.Topics.StrongCP.AnalyticInsertion.besselI` is defined in `T001_27.lean` and
imported directly here (`T001_42.lean` also imports and uses it, but does not re-export it).

Signed-By: @Jorge-Alda | model: gemini-4-helium | effort: xhigh
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_92

noncomputable section

open Real Filter Topology Set
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10

/-! ## Basic positivity and derivative identities for `besselI` -/

theorem besselI_pos (d : ℤ) {x : ℝ} (hx : 0 < x) : 0 < besselI d x := by
  rw [← besselI_natAbs d x]
  exact order_positive d.natAbs hx

lemma besselI_recurrence (d : ℤ) {x : ℝ} (hx : 0 < x) :
    besselI (d - 1) x - besselI (d + 1) x = 2 * (d : ℝ) / x * besselI d x := by
  have h := coeff_recurrence d x
  unfold besselI
  field_simp [hx.ne', pi_ne_zero]
  linarith

lemma besselI_deriv_sub (d : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselI d) (besselI (d - 1) x - (d : ℝ) / x * besselI d x) x := by
  have h := besselI_deriv d x
  have hr : (d : ℝ) / x * besselI d x = (besselI (d - 1) x - besselI (d + 1) x) / 2 := by
    have := besselI_recurrence d hx
    linarith [show 2 * (d : ℝ) / x * besselI d x = 2 * ((d : ℝ) / x * besselI d x) by ring]
  convert h using 1
  linarith

lemma besselI_deriv_add (d : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselI d) (besselI (d + 1) x + (d : ℝ) / x * besselI d x) x := by
  have h := besselI_deriv d x
  have hr : (d : ℝ) / x * besselI d x = (besselI (d - 1) x - besselI (d + 1) x) / 2 := by
    have := besselI_recurrence d hx
    linarith [show 2 * (d : ℝ) / x * besselI d x = 2 * ((d : ℝ) / x * besselI d x) by ring]
  convert h using 1
  linarith

/-! ## Conditioned Poisson–Bessel weights and exact moments -/

/-- Index `k ↦ (n, n̄) ∈ ℕ²` enumerating all pairs with `n - n̄ = d`. -/
def instantonPair (d : ℤ) (k : ℕ) : ℕ × ℕ :=
  if 0 ≤ d then (d.toNat + k, k) else (k, (-d).toNat + k)

lemma instantonPair_sub (d : ℤ) (k : ℕ) :
    ((instantonPair d k).1 : ℤ) - ((instantonPair d k).2 : ℤ) = d := by
  unfold instantonPair
  split_ifs with h <;> push_cast <;> omega

lemma instantonPair_injective (d : ℤ) : Function.Injective (instantonPair d) := by
  intro a b h
  unfold instantonPair at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

lemma instantonPair_mem_iff (d : ℤ) (p : ℕ × ℕ) :
    (p.1 : ℤ) - (p.2 : ℤ) = d ↔ ∃ k : ℕ, instantonPair d k = p := by
  constructor
  · intro hp
    unfold instantonPair
    split_ifs with h
    · exact ⟨p.2, Prod.ext (by omega) rfl⟩
    · exact ⟨p.1, Prod.ext rfl (by omega)⟩
  · rintro ⟨k, rfl⟩
    exact instantonPair_sub d k

/-- Unnormalized weight `t^(n + n̄) / (n! n̄!)` of a pair `(n, n̄)`. -/
def poissonWeight (t : ℝ) (p : ℕ × ℕ) : ℝ :=
  t ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))

lemma poissonWeight_pos {t : ℝ} (ht : 0 < t) (p : ℕ × ℕ) : 0 < poissonWeight t p := by
  unfold poissonWeight
  positivity

lemma term_eq_series (m k : ℕ) (t : ℝ) :
    t ^ (m + k + k) / (((m + k).factorial : ℝ) * (k.factorial : ℝ)) =
      ((2 * t) / 2) ^ (m + k) / ((m + k).factorial : ℝ) *
        (((2 * t) / 2) ^ k / (k.factorial : ℝ)) := by
  have h2 : (2 * t) / 2 = t := by ring
  rw [h2, div_mul_div_comm, ← pow_add]

lemma summable_bessel_series (m : ℕ) (t : ℝ) :
    Summable (fun k : ℕ =>
      t ^ (m + k + k) / (((m + k).factorial : ℝ) * (k.factorial : ℝ))) := by
  have hbound : Summable (fun k : ℕ => (|t| ^ m * exp |t|) * (|t| ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial |t|).mul_left (|t| ^ m * exp |t|)
  refine Summable.of_norm_bounded hbound fun k => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (m + k).factorial * k.factorial)]
  have hfac : (k.factorial : ℝ) ≤ ((m + k).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_left k m)
  have hpow : |t| ^ k / ((m + k).factorial : ℝ) ≤ |t| ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have hexp : |t| ^ k / (k.factorial : ℝ) ≤ exp |t| := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial |t|).le_tsum k (fun j _ => by positivity)
  calc
    |t| ^ (m + k + k) / (((m + k).factorial : ℝ) * (k.factorial : ℝ))
      = |t| ^ m * (|t| ^ k / ((m + k).factorial : ℝ)) * (|t| ^ k / (k.factorial : ℝ)) := by
        rw [pow_add, pow_add]; ring
    _ ≤ |t| ^ m * exp |t| * (|t| ^ k / (k.factorial : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpow.trans hexp) (by positivity)) (by positivity)

lemma hasSum_bessel_series (m : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ =>
      t ^ (m + k + k) / (((m + k).factorial : ℝ) * (k.factorial : ℝ))) (besselI (m : ℤ) (2 * t)) := by
  have heq : besselI (m : ℤ) (2 * t) =
      ∑' k : ℕ, t ^ (m + k + k) / (((m + k).factorial : ℝ) * (k.factorial : ℝ)) := by
    rw [besselI_natCast_eq_tsum (2 * t) m]
    exact tsum_congr fun k => (term_eq_series m k t).symm
  rw [heq]
  exact (summable_bessel_series m t).hasSum

/-- Partition sum in fixed sector `n - n̄ = d`: `Z_d(t) = I_d(2t)`. -/
theorem hasSum_poissonWeight (d : ℤ) (t : ℝ) :
    HasSum (fun k : ℕ => poissonWeight t (instantonPair d k)) (besselI d (2 * t)) := by
  rw [← besselI_natAbs d (2 * t)]
  have h := hasSum_bessel_series d.natAbs t
  refine h.congr_fun fun k => ?_
  unfold poissonWeight instantonPair
  split_ifs with hd
  · have hm : d.natAbs = d.toNat := by omega
    rw [hm]
  · have hm : d.natAbs = (-d).toNat := by omega
    rw [hm]
    simp only [add_comm, mul_comm]

/-- First unnormalized moment: `∑_{n - n̄ = d} n · w(n, n̄) = t · I_{d - 1}(2t)`. -/
theorem hasSum_first_moment (d : ℤ) (t : ℝ) :
    HasSum (fun k : ℕ => ((instantonPair d k).1 : ℝ) * poissonWeight t (instantonPair d k))
      (t * besselI (d - 1) (2 * t)) := by
  by_cases hd : 0 < d
  · set m : ℕ := (d - 1).toNat
    have hdm : d = (m : ℤ) + 1 := by omega
    have hsub : d - 1 = (m : ℤ) := by omega
    rw [hsub]
    have h := (hasSum_bessel_series m t).mul_left t
    refine h.congr_fun fun k => ?_
    unfold poissonWeight instantonPair
    have hd0 : 0 ≤ d := by omega
    have hdt : d.toNat = m + 1 := by omega
    simp only [hd0, ↓reduceIte, hdt]
    have hfac : ((m + 1 + k).factorial : ℝ) = ((m + 1 + k : ℕ) : ℝ) * ((m + k).factorial : ℝ) := by
      have : m + 1 + k = (m + k) + 1 := by omega
      rw [this, Nat.factorial_succ]
      push_cast; ring
    have hne : ((m + 1 + k : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, show m + 1 + k + k = (m + k + k) + 1 by omega, pow_succ]
    field_simp [hne]
  · set m : ℕ := (-d).toNat
    have hsub : d - 1 = -((m + 1 : ℕ) : ℤ) := by omega
    rw [hsub, besselI_neg]
    have h := (hasSum_bessel_series (m + 1) t).mul_left t
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton]
    have hz : ((instantonPair d 0).1 : ℝ) * poissonWeight t (instantonPair d 0) = 0 := by
      unfold instantonPair
      by_cases h0 : 0 ≤ d
      · have hd0 : d = 0 := by omega
        simp [hd0]
      · simp [h0]
    rw [hz, sub_zero]
    refine h.congr_fun fun k => ?_
    unfold poissonWeight instantonPair
    by_cases h0 : 0 ≤ d
    · have hd0 : d = 0 := by omega
      have hm0 : m = 0 := by omega
      rw [hd0, hm0]
      simp only [le_refl, ↓reduceIte, Int.toNat_zero, zero_add]
      rw [Nat.factorial_succ]
      have hfac1 : ((1 + k).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [add_comm 1 k, Nat.factorial_succ]; push_cast; ring
      push_cast
      have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [hfac1, show k + 1 + (k + 1) = (1 + k + k) + 1 by omega, pow_succ]
      field_simp [hne]
    · simp only [h0, ↓reduceIte]
      have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hfac1, show k + 1 + (m + (k + 1)) = (m + 1 + k + k) + 1 by omega,
        show m + (k + 1) = m + 1 + k by omega, pow_succ]
      field_simp [hne]

/-- Mixed unnormalized moment: `∑_{n - n̄ = d} n · n̄ · w(n, n̄) = t² · I_d(2t)`. -/
theorem hasSum_mixed_moment (d : ℤ) (t : ℝ) :
    HasSum (fun k : ℕ =>
      ((instantonPair d k).1 : ℝ) * ((instantonPair d k).2 : ℝ) * poissonWeight t (instantonPair d k))
      (t ^ 2 * besselI d (2 * t)) := by
  have h := (hasSum_poissonWeight d t).mul_left (t ^ 2)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton]
  have hz : ((instantonPair d 0).1 : ℝ) * ((instantonPair d 0).2 : ℝ) *
      poissonWeight t (instantonPair d 0) = 0 := by
    unfold instantonPair
    split_ifs <;> simp
  rw [hz, sub_zero]
  refine h.congr_fun fun k => ?_
  unfold poissonWeight instantonPair
  split_ifs with hd
  · have hfac1 : ((d.toNat + (k + 1)).factorial : ℝ) =
        ((d.toNat + (k + 1) : ℕ) : ℝ) * ((d.toNat + k).factorial : ℝ) := by
      rw [show d.toNat + (k + 1) = (d.toNat + k) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne1 : ((d.toNat + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac1, hfac2, show d.toNat + (k + 1) + (k + 1) = (d.toNat + k + k) + 2 by omega, pow_add]
    field_simp [hne1, hne2]
  · have hfac1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac2 : (((-d).toNat + (k + 1)).factorial : ℝ) =
        (((-d).toNat + (k + 1) : ℕ) : ℝ) * (((-d).toNat + k).factorial : ℝ) := by
      rw [show (-d).toNat + (k + 1) = ((-d).toNat + k) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
    have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (((-d).toNat + (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac1, hfac2, show k + 1 + ((-d).toNat + (k + 1)) = (k + ((-d).toNat + k)) + 2 by omega,
      pow_add]
    field_simp [hne1, hne2]

/-- Second unnormalized moment: `∑_{n - n̄ = d} n² · w(n, n̄) = t² I_d(2t) + d t I_{d-1}(2t)`. -/
theorem hasSum_second_moment (d : ℤ) (t : ℝ) :
    HasSum (fun k : ℕ =>
      ((instantonPair d k).1 : ℝ) ^ 2 * poissonWeight t (instantonPair d k))
      (t ^ 2 * besselI d (2 * t) + (d : ℝ) * t * besselI (d - 1) (2 * t)) := by
  have h := (hasSum_mixed_moment d t).add ((hasSum_first_moment d t).mul_left (d : ℝ))
  have hfun : (fun k : ℕ =>
      ((instantonPair d k).1 : ℝ) ^ 2 * poissonWeight t (instantonPair d k)) =
      fun k : ℕ =>
        ((instantonPair d k).1 : ℝ) * ((instantonPair d k).2 : ℝ) * poissonWeight t (instantonPair d k) +
          (d : ℝ) * (((instantonPair d k).1 : ℝ) * poissonWeight t (instantonPair d k)) := by
    funext k
    have hsub : ((instantonPair d k).1 : ℝ) - ((instantonPair d k).2 : ℝ) = (d : ℝ) := by
      exact_mod_cast instantonPair_sub d k
    have hsq : ((instantonPair d k).1 : ℝ) ^ 2 =
        ((instantonPair d k).1 : ℝ) * ((instantonPair d k).2 : ℝ) +
          (d : ℝ) * ((instantonPair d k).1 : ℝ) := by
      nlinarith [hsub]
    rw [hsq]; ring
  rw [hfun, mul_assoc (d : ℝ)]
  exact h

/-- Sector partition function `Z_d(t) = ∑_{n - n̄ = d} t^(n + n̄) / (n! n̄!)`. -/
def sectorZ (d : ℤ) (t : ℝ) : ℝ := ∑' k : ℕ, poissonWeight t (instantonPair d k)

/-- Conditional expectation `E[n | n - n̄ = d]` (for `t > 0`, where `sectorZ d t > 0`). -/
def meanInstanton (d : ℤ) (t : ℝ) : ℝ :=
  (∑' k : ℕ, ((instantonPair d k).1 : ℝ) * poissonWeight t (instantonPair d k)) / sectorZ d t

/-- Conditional second moment `E[n² | n - n̄ = d]` (for `t > 0`, where `sectorZ d t > 0`). -/
def meanInstantonSq (d : ℤ) (t : ℝ) : ℝ :=
  (∑' k : ℕ, ((instantonPair d k).1 : ℝ) ^ 2 * poissonWeight t (instantonPair d k)) / sectorZ d t

/-- Conditional variance `Var(n | n - n̄ = d)` (for `t > 0`, where `sectorZ d t > 0`). -/
def varInstanton (d : ℤ) (t : ℝ) : ℝ := meanInstantonSq d t - meanInstanton d t ^ 2

/-- Conditional relative variance `R_d(t)² = Var(n | d) / E[n | d]²`
(for `t > 0`, where `meanInstanton d t > 0` and `relVar d t > 0`). -/
def relVar (d : ℤ) (t : ℝ) : ℝ := varInstanton d t / meanInstanton d t ^ 2

/-- Conditional relative standard deviation `R_d(t) = √(relVar d t)`
(for `t > 0`, where `relVar d t > 0`). -/
def relStd (d : ℤ) (t : ℝ) : ℝ := √(relVar d t)

/-- Bessel ratio `r_d(x) = I_d(x) / I_{d - 1}(x)`. -/
def besselRatio (d : ℤ) (x : ℝ) : ℝ := besselI d x / besselI (d - 1) x

lemma besselRatio_pos (d : ℤ) {x : ℝ} (hx : 0 < x) : 0 < besselRatio d x :=
  div_pos (besselI_pos d hx) (besselI_pos (d - 1) hx)

lemma sectorZ_eq_besselI (d : ℤ) (t : ℝ) : sectorZ d t = besselI d (2 * t) :=
  (hasSum_poissonWeight d t).tsum_eq

theorem meanInstanton_eq (d : ℤ) (t : ℝ) :
    meanInstanton d t = t * besselI (d - 1) (2 * t) / besselI d (2 * t) := by
  unfold meanInstanton
  rw [(hasSum_first_moment d t).tsum_eq, sectorZ_eq_besselI]

theorem meanInstanton_pos (d : ℤ) {t : ℝ} (ht : 0 < t) : 0 < meanInstanton d t := by
  rw [meanInstanton_eq d t]
  have h2t : 0 < 2 * t := by linarith
  exact div_pos (mul_pos ht (besselI_pos (d - 1) h2t)) (besselI_pos d h2t)

theorem meanInstantonSq_eq (d : ℤ) {t : ℝ} (ht : 0 < t) :
    meanInstantonSq d t = t ^ 2 + (d : ℝ) * t * besselI (d - 1) (2 * t) / besselI d (2 * t) := by
  unfold meanInstantonSq
  rw [(hasSum_second_moment d t).tsum_eq, sectorZ_eq_besselI]
  have hZ : besselI d (2 * t) ≠ 0 := (besselI_pos d (by linarith)).ne'
  rw [add_div, mul_div_cancel_right₀ _ hZ]

/-- Exact Bessel formula for the square (radicand) of `Ai:2020ptm#EQ-19` (`CPlimits.tex` L2181);
taking `√` recovers L2181 since `0 < relVar d t` for `t > 0`. -/
theorem relVar_eq_ratio (d : ℤ) {t : ℝ} (ht : 0 < t) :
    relVar d t = besselRatio d (2 * t) ^ 2 + ((d : ℝ) / t) * besselRatio d (2 * t) - 1 := by
  have h2t : 0 < 2 * t := by linarith
  have hId : besselI d (2 * t) ≠ 0 := (besselI_pos d h2t).ne'
  have hId1 : besselI (d - 1) (2 * t) ≠ 0 := (besselI_pos (d - 1) h2t).ne'
  unfold relVar varInstanton besselRatio
  rw [meanInstantonSq_eq d ht, meanInstanton_eq d t]
  set A := besselI d (2 * t)
  set B := besselI (d - 1) (2 * t)
  field_simp [hId, hId1, ht.ne']

/-! ## Exact Riccati ODE and derivative identity -/

/-- Exact Riccati ODE: `r_d'(x) = 1 - ((2d - 1) / x) r_d(x) - r_d(x)²` for all `d ∈ ℤ, x > 0`. -/
theorem hasDerivAt_besselRatio (d : ℤ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselRatio d)
      (1 - (2 * (d : ℝ) - 1) / x * besselRatio d x - besselRatio d x ^ 2) x := by
  have hd1 := besselI_deriv_sub d hx
  have hd2 := besselI_deriv_add (d - 1) hx
  rw [show (d - 1 : ℤ) + 1 = d by omega] at hd2
  have hne : besselI (d - 1) x ≠ 0 := (besselI_pos (d - 1) hx).ne'
  have hdiv : HasDerivAt (besselRatio d)
      (((besselI (d - 1) x - (d : ℝ) / x * besselI d x) * besselI (d - 1) x -
          besselI d x * (besselI d x + ((d - 1 : ℤ) : ℝ) / x * besselI (d - 1) x)) /
        besselI (d - 1) x ^ 2) x := hd1.div hd2 hne
  convert hdiv using 1
  unfold besselRatio
  push_cast
  field_simp [hne, hx.ne']
  ring

/-- Exact Riccati identity: `R_d(t)² = r_d(2t) / (2t) - r_d'(2t)` for all `d ∈ ℤ, t > 0`. -/
theorem relVar_eq_riccati (d : ℤ) {t : ℝ} (ht : 0 < t) :
    relVar d t = besselRatio d (2 * t) / (2 * t) - deriv (besselRatio d) (2 * t) := by
  have h2t : 0 < 2 * t := by linarith
  rw [relVar_eq_ratio d ht, (hasDerivAt_besselRatio d h2t).deriv]
  field_simp [ht.ne']
  ring

/-! ## Strict positivity and global lower bound -/

theorem varInstanton_pos (d : ℤ) {t : ℝ} (ht : 0 < t) : 0 < varInstanton d t := by
  set μ := meanInstanton d t
  have hsumZ := hasSum_poissonWeight d t
  have hsum1 := hasSum_first_moment d t
  have hsum2 := hasSum_second_moment d t
  have hZpos : 0 < besselI d (2 * t) := besselI_pos d (by linarith)
  have hvar_sum : HasSum (fun k : ℕ =>
      (((instantonPair d k).1 : ℝ) - μ) ^ 2 * poissonWeight t (instantonPair d k))
      (varInstanton d t * besselI d (2 * t)) := by
    have hcomb := (hsum2.sub (hsum1.mul_left (2 * μ))).add (hsumZ.mul_left (μ ^ 2))
    have hfun : (fun k : ℕ =>
        (((instantonPair d k).1 : ℝ) - μ) ^ 2 * poissonWeight t (instantonPair d k)) =
        fun k : ℕ =>
          (((instantonPair d k).1 : ℝ) ^ 2 * poissonWeight t (instantonPair d k) -
              2 * μ * (((instantonPair d k).1 : ℝ) * poissonWeight t (instantonPair d k))) +
            μ ^ 2 * poissonWeight t (instantonPair d k) := by
      funext k; ring
    have hsum_eq :
        (t ^ 2 * besselI d (2 * t) + (d : ℝ) * t * besselI (d - 1) (2 * t) -
            2 * μ * (t * besselI (d - 1) (2 * t)) + μ ^ 2 * besselI d (2 * t)) =
          varInstanton d t * besselI d (2 * t) := by
      unfold varInstanton
      rw [meanInstantonSq_eq d ht, meanInstanton_eq d t]
      have hne : besselI d (2 * t) ≠ 0 := hZpos.ne'
      dsimp [μ]
      rw [meanInstanton_eq d t]
      set A := besselI d (2 * t)
      set B := besselI (d - 1) (2 * t)
      field_simp [hne]
      ring
    rw [hfun, ← hsum_eq]
    exact hcomb
  have hnonneg : ∀ k : ℕ, 0 ≤ (((instantonPair d k).1 : ℝ) - μ) ^ 2 * poissonWeight t (instantonPair d k) :=
    fun k => mul_nonneg (sq_nonneg _) (poissonWeight_pos ht _).le
  have hne01 : ((instantonPair d 0).1 : ℝ) ≠ ((instantonPair d 1).1 : ℝ) := by
    unfold instantonPair
    split_ifs <;> push_cast <;> linarith
  have hpos_term : 0 < (((instantonPair d 0).1 : ℝ) - μ) ^ 2 * poissonWeight t (instantonPair d 0) ∨
      0 < (((instantonPair d 1).1 : ℝ) - μ) ^ 2 * poissonWeight t (instantonPair d 1) := by
    by_cases h0 : ((instantonPair d 0).1 : ℝ) = μ
    · right
      have h1 : ((instantonPair d 1).1 : ℝ) - μ ≠ 0 := sub_ne_zero.mpr (by rw [← h0]; exact hne01.symm)
      exact mul_pos (sq_pos_of_ne_zero h1) (poissonWeight_pos ht _)
    · left
      exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h0)) (poissonWeight_pos ht _)
  have hprod_pos : 0 < varInstanton d t * besselI d (2 * t) := by
    rcases hpos_term with h0 | h1
    · exact lt_of_lt_of_le h0 (hvar_sum.tsum_eq ▸ hvar_sum.summable.le_tsum 0 fun k _ => hnonneg k)
    · exact lt_of_lt_of_le h1 (hvar_sum.tsum_eq ▸ hvar_sum.summable.le_tsum 1 fun k _ => hnonneg k)
  exact (mul_pos_iff_of_pos_right hZpos).mp hprod_pos

theorem relVar_pos (d : ℤ) {t : ℝ} (ht : 0 < t) : 0 < relVar d t :=
  div_pos (varInstanton_pos d ht) (sq_pos_of_pos (meanInstanton_pos d ht))

theorem relStd_pos (d : ℤ) {t : ℝ} (ht : 0 < t) : 0 < relStd d t :=
  Real.sqrt_pos.mpr (relVar_pos d ht)

/-- Global lower bound `1 - d / x < r_d(x)` for all `d ∈ ℤ` and `x > 0`. -/
theorem besselRatio_gt_one_sub (d : ℤ) {x : ℝ} (hx : 0 < x) :
    1 - (d : ℝ) / x < besselRatio d x := by
  have ht : 0 < x / 2 := by linarith
  have hpos := relVar_pos d ht
  rw [relVar_eq_ratio d ht, show 2 * (x / 2) = x by ring,
    show (d : ℝ) / (x / 2) = 2 * (d : ℝ) / x by field_simp [hx.ne']] at hpos
  have hr : 0 < besselRatio d x := besselRatio_pos d hx
  set r := besselRatio d x
  set q := (d : ℝ) / x
  have hsq : 1 + q ^ 2 < (r + q) ^ 2 := by
    have hmul : 2 * (d : ℝ) / x * r = 2 * q * r := by dsimp [q]; ring
    nlinarith [hpos, hmul]
  by_contra hle
  push Not at hle
  by_cases hsign : 0 ≤ r + q
  · nlinarith [sq_nonneg q, hsign, hle, hsq]
  · nlinarith [hr, hsign, hsq]

/-! ## Elementary barrier lemma and `O(t⁻⁵/²)` asymptotics -/

lemma nonpos_of_barrier {f f' : ℝ → ℝ} {x₀ : ℝ}
    (hderiv : ∀ x ≥ x₀, HasDerivAt f (f' x) x)
    (h0 : f x₀ ≤ 0)
    (hneg : ∀ x ≥ x₀, 0 ≤ f x → f' x < 0) :
    ∀ x ≥ x₀, f x ≤ 0 := by
  intro y hy
  by_contra hpos
  push Not at hpos
  let S : Set ℝ := {x | x ∈ Icc x₀ y ∧ f x ≤ 0}
  have hne : S.Nonempty := ⟨x₀, ⟨le_rfl, hy⟩, h0⟩
  have hbdd : BddAbove S := ⟨y, fun _ hx => hx.1.2⟩
  set a := sSup S
  have ha_ge : x₀ ≤ a := le_csSup hbdd ⟨⟨le_rfl, hy⟩, h0⟩
  have ha_le : a ≤ y := csSup_le hne fun _ hx => hx.1.2
  have hcont : ContinuousOn f (Icc x₀ y) := fun x hx =>
    (hderiv x hx.1).continuousAt.continuousWithinAt
  have ha_mem : a ∈ S := by
    have hcl : IsClosed (Icc x₀ y ∩ f ⁻¹' Iic 0) :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    exact hcl.csSup_mem hne hbdd
  have ha_lt : a < y := lt_of_le_of_ne ha_le fun heq => by linarith [ha_mem.2, heq ▸ hpos]
  have hfa_ge : 0 ≤ f a := by
    by_contra hlt
    push Not at hlt
    have hev := (hderiv a ha_ge).continuousAt.eventually (gt_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let z := min y (a + δ / 2)
    have hza : a < z := lt_min ha_lt (by linarith)
    have hz_mem : z ∈ S := ⟨⟨by linarith, min_le_left _ _⟩,
      (hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right y (a + δ / 2)])).le⟩
    linarith [le_csSup hbdd hz_mem]
  have hfa : f a = 0 := le_antisymm ha_mem.2 hfa_ge
  have hd : HasDerivAt f (f' a) a := hderiv a ha_ge
  have hslope : Tendsto (fun x => (f x - f a) / (x - a)) (𝓝[>] a) (𝓝 (f' a)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono a (show Ioi a ⊆ ({a} : Set ℝ)ᶜ from fun _ hx => ne_of_gt hx))
    exact h.congr fun x => by rw [slope_def_field]
  have hev_neg : ∀ᶠ x in 𝓝[>] a, (f x - f a) / (x - a) < 0 :=
    hslope.eventually (gt_mem_nhds (hneg a ha_ge hfa_ge))
  have hev_Ioo : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a y := Ioo_mem_nhdsGT ha_lt
  obtain ⟨z, hz_neg, hz_ioo⟩ := (hev_neg.and hev_Ioo).exists
  have hf_z_neg : f z < 0 := by
    rw [hfa, sub_zero] at hz_neg
    exact (div_neg_iff.mp hz_neg).resolve_left (fun h => by linarith [h.2, hz_ioo.1]) |>.1
  have hz_mem : z ∈ S := ⟨⟨by linarith [hz_ioo.1], hz_ioo.2.le⟩, hf_z_neg.le⟩
  linarith [le_csSup hbdd hz_mem, hz_ioo.1]

/-- First asymptotic coefficient `c1(d) = -(2d - 1) / 2` in `r_d(x) = 1 + c1/x + c2/x² + O(x⁻³)`. -/
def c1 (d : ℤ) : ℝ := -(2 * (d : ℝ) - 1) / 2

/-- Second asymptotic coefficient `c2(d) = (2d - 1)(2d - 3) / 8`. -/
def c2 (d : ℤ) : ℝ := (2 * (d : ℝ) - 1) * (2 * (d : ℝ) - 3) / 8

/-- Quantitative `O(x⁻³)` expansion of `r_d(x) = I_d(x) / I_{d - 1}(x)` for all `d ∈ ℤ, x ≥ 6`. -/
theorem besselRatio_asymp_bound (d : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 6 ≤ x →
      |besselRatio d x - (1 + c1 d / x + c2 d / x ^ 2)| ≤ C / x ^ 3 := by
  let p (x : ℝ) : ℝ := 1 + c1 d / x + c2 d / x ^ 2
  let e (x : ℝ) : ℝ := besselRatio d x - p x
  let A (x : ℝ) : ℝ := besselRatio d x + p x + (2 * (d : ℝ) - 1) / x
  let g (x : ℝ) : ℝ := 2 * c2 d / x ^ 3 - c2 d ^ 2 / x ^ 4
  let M : ℝ := 2 * |c2 d| + c2 d ^ 2
  let C : ℝ := max (2 * M + 1) (6 ^ 3 * |e 6|)
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hA_gt (x : ℝ) (hx : 1 ≤ x) : 1 < A x := by
    have hlow := besselRatio_gt_one_sub d (by linarith : 0 < x)
    have hc2_ge : -(1 : ℝ) / 8 ≤ c2 d := by
      unfold c2
      nlinarith [sq_nonneg (2 * (d : ℝ) - 2)]
    dsimp only [A, p, c1]
    have hinv : 0 < x⁻¹ := inv_pos.mpr (by linarith)
    have hinv_le : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    have hinv2_le : (x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have h1 : 1 - (d : ℝ) / x + (1 + -(2 * (d : ℝ) - 1) / 2 / x + c2 d / x ^ 2) +
        (2 * (d : ℝ) - 1) / x = 2 - 1 / (2 * x) + c2 d / x ^ 2 := by
      field_simp [show x ≠ 0 by linarith]; ring
    have h2 : 1 / (2 * x) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : -(1 : ℝ) / 8 ≤ c2 d / x ^ 2 := by
      rw [le_div_iff₀ (by positivity : 0 < x ^ 2)]
      nlinarith [sq_nonneg x, hx, hc2_ge]
    linarith [hlow, h1, h2, h3]
  have hg_bound (x : ℝ) (hx : 1 ≤ x) : |g x| ≤ M / x ^ 3 := by
    have hxpos : 0 < x := by linarith
    have hx3 : 0 < x ^ 3 := by positivity
    have hx4 : 0 < x ^ 4 := by positivity
    calc
      |g x| = |2 * c2 d / x ^ 3 - c2 d ^ 2 / x ^ 4| := rfl
      _ ≤ |2 * c2 d / x ^ 3| + |c2 d ^ 2 / x ^ 4| := abs_sub _ _
      _ = 2 * |c2 d| / x ^ 3 + c2 d ^ 2 / x ^ 4 := by
          rw [abs_div, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_nonneg (sq_nonneg (c2 d)), abs_of_pos hx3, abs_of_pos hx4]
      _ ≤ 2 * |c2 d| / x ^ 3 + c2 d ^ 2 / x ^ 3 := by
          gcongr
          nlinarith
      _ = M / x ^ 3 := by dsimp [M]; ring
  have he_deriv (x : ℝ) (hx : 6 ≤ x) : HasDerivAt e (g x - A x * e x) x := by
    have hxne : x ≠ 0 := by linarith
    have hd_r := hasDerivAt_besselRatio d (by linarith : 0 < x)
    have hd_p : HasDerivAt p (-c1 d / x ^ 2 - 2 * c2 d / x ^ 3) x := by
      have h1 : HasDerivAt (fun y : ℝ => c1 d / y) (-c1 d / x ^ 2) x := by
        convert (hasDerivAt_inv hxne).const_mul (c1 d) using 1
        · funext y; simp [div_eq_mul_inv]
        · ring
      have h2 : HasDerivAt (fun y : ℝ => c2 d / y ^ 2) (-2 * c2 d / x ^ 3) x := by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        convert (hsq.inv (pow_ne_zero 2 hxne)).const_mul (c2 d) using 1
        · funext y; simp [div_eq_mul_inv]
        · field_simp [hxne]
      convert ((hasDerivAt_const x (1 : ℝ)).add h1).add h2 using 1
      ring
    convert hd_r.sub hd_p using 1
    dsimp [e, A, g, p, c1, c2]
    field_simp [hxne]
    ring
  have hdC_fn (x : ℝ) (hx : 6 ≤ x) : HasDerivAt (fun y : ℝ => C / y ^ 3) (-3 * C / x ^ 4) x := by
    have hxne : x ≠ 0 := by linarith
    have hc3 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    convert (hc3.inv (pow_ne_zero 3 hxne)).const_mul C using 1
    · funext y; simp [div_eq_mul_inv]
    · field_simp [hxne]
  have hupper : ∀ x ≥ (6 : ℝ), e x - C / x ^ 3 ≤ 0 := by
    refine nonpos_of_barrier (f := fun x => e x - C / x ^ 3)
      (f' := fun x => g x - A x * e x + 3 * C / x ^ 4) (x₀ := 6) ?_ ?_ ?_
    · intro x hx
      convert (he_deriv x hx).sub (hdC_fn x hx) using 1; ring
    · have hle : 6 ^ 3 * |e 6| ≤ C := le_max_right _ _
      have hdiv : e 6 ≤ C / 6 ^ 3 := (le_abs_self (e 6)).trans
        ((le_div_iff₀ (by norm_num : (0 : ℝ) < 6 ^ 3)).mpr (by linarith))
      linarith
    · intro x hx hf
      have hx1 : 1 ≤ x := by linarith
      have hx3 : 0 < x ^ 3 := by positivity
      have hA := hA_gt x hx1
      have hg := (le_abs_self (g x)).trans (hg_bound x hx1)
      have hCge : 2 * M + 1 ≤ C := le_max_left _ _
      have he_ge : C / x ^ 3 ≤ e x := by linarith
      have hAe : C / x ^ 3 ≤ A x * e x := by
        nlinarith [div_pos hCpos hx3, hA, he_ge]
      have h3C : 3 * C / x ^ 4 ≤ C / (2 * x ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), show x ^ 4 = x * x ^ 3 by ring]
        nlinarith [mul_le_mul_of_nonneg_right hx (mul_nonneg hCpos.le hx3.le)]
      have hcomb : g x - A x * e x + 3 * C / x ^ 4 ≤ (M - C / 2) / x ^ 3 := by
        have : M / x ^ 3 - C / x ^ 3 + C / (2 * x ^ 3) = (M - C / 2) / x ^ 3 := by
          field_simp [hx3.ne']; ring
        linarith
      exact lt_of_le_of_lt hcomb (div_neg_of_neg_of_pos (by linarith) hx3)
  have hlower : ∀ x ≥ (6 : ℝ), -e x - C / x ^ 3 ≤ 0 := by
    refine nonpos_of_barrier (f := fun x => -e x - C / x ^ 3)
      (f' := fun x => -(g x - A x * e x) + 3 * C / x ^ 4) (x₀ := 6) ?_ ?_ ?_
    · intro x hx
      convert (he_deriv x hx).neg.sub (hdC_fn x hx) using 1; ring
    · have hle : 6 ^ 3 * |e 6| ≤ C := le_max_right _ _
      have hdiv : -e 6 ≤ C / 6 ^ 3 := (neg_le_abs (e 6)).trans
        ((le_div_iff₀ (by norm_num : (0 : ℝ) < 6 ^ 3)).mpr (by linarith))
      linarith
    · intro x hx hf
      have hx1 : 1 ≤ x := by linarith
      have hx3 : 0 < x ^ 3 := by positivity
      have hA := hA_gt x hx1
      have hg := (neg_le_abs (g x)).trans (hg_bound x hx1)
      have hCge : 2 * M + 1 ≤ C := le_max_left _ _
      have he_ge : C / x ^ 3 ≤ -e x := by linarith
      have hAe : C / x ^ 3 ≤ A x * (-e x) := by
        nlinarith [div_pos hCpos hx3, hA, he_ge]
      have h3C : 3 * C / x ^ 4 ≤ C / (2 * x ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), show x ^ 4 = x * x ^ 3 by ring]
        nlinarith [mul_le_mul_of_nonneg_right hx (mul_nonneg hCpos.le hx3.le)]
      have hcomb : -(g x - A x * e x) + 3 * C / x ^ 4 ≤ (M - C / 2) / x ^ 3 := by
        have : M / x ^ 3 - C / x ^ 3 + C / (2 * x ^ 3) = (M - C / 2) / x ^ 3 := by
          field_simp [hx3.ne']; ring
        linarith
      exact lt_of_le_of_lt hcomb (div_neg_of_neg_of_pos (by linarith) hx3)
  refine ⟨C, hCpos, fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hlower x hx]
  · linarith [hupper x hx]

/-- Quantitative `O(t⁻³)` expansion of the relative variance `relVar d t` for all `d ∈ ℤ, t ≥ 3`. -/
theorem relVar_asymp_bound (d : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 3 ≤ t →
      |relVar d t - (1 / (2 * t) - (2 * (d : ℝ) - 1) / (4 * t ^ 2))| ≤ K / t ^ 3 := by
  obtain ⟨C, hCpos, hbound⟩ := besselRatio_asymp_bound d
  let p (x : ℝ) : ℝ := 1 + c1 d / x + c2 d / x ^ 2
  let K : ℝ := C * (2 + 1 / 6 + 2 * |c2 d| / 36 + C) + (|c2 d| + c2 d ^ 2) + 1
  have hKpos : 0 < K := by positivity
  refine ⟨K, hKpos, fun t ht => ?_⟩
  have h2t : 6 ≤ 2 * t := by linarith
  have htpos : 0 < t := by linarith
  set x := 2 * t
  set e := besselRatio d x - p x
  have he : |e| ≤ C / x ^ 3 := hbound x h2t
  rw [relVar_eq_ratio d htpos, show (d : ℝ) / t = 2 * (d : ℝ) / x by dsimp [x]; field_simp [htpos.ne']]
  have hident : (besselRatio d x ^ 2 + 2 * (d : ℝ) / x * besselRatio d x - 1) -
      (1 / (2 * t) - (2 * (d : ℝ) - 1) / (4 * t ^ 2)) =
      e * (2 * p x + e + 2 * (d : ℝ) / x) + (c2 d / x ^ 3 + c2 d ^ 2 / x ^ 4) := by
    have hr : besselRatio d x = p x + e := by dsimp [e]; ring
    rw [hr]
    dsimp [p, c1, c2, x]
    field_simp [htpos.ne']
    ring
  have hp_bound : |2 * p x + 2 * (d : ℝ) / x| ≤ 2 + 1 / 6 + 2 * |c2 d| / 36 := by
    have hxne : x ≠ 0 := by linarith
    have heq : 2 * p x + 2 * (d : ℝ) / x = 2 + 1 / x + 2 * c2 d / x ^ 2 := by
      dsimp [p, c1]; field_simp [hxne]; ring
    rw [heq]
    have h1 : |1 / x| ≤ 1 / 6 := by
      rw [abs_of_pos (by positivity : 0 < 1 / x)]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2t
    have h2 : |2 * c2 d / x ^ 2| ≤ 2 * |c2 d| / 36 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity : 0 < x ^ 2)]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    have ht1 := abs_add_le (2 + 1 / x) (2 * c2 d / x ^ 2)
    have ht2 := abs_add_le (2 : ℝ) (1 / x)
    have h2abs : |(2 : ℝ)| = 2 := by norm_num
    linarith
  have he_le_C : |e| ≤ C := he.trans (div_le_self hCpos.le (by nlinarith))
  have hterm1 : |e * (2 * p x + e + 2 * (d : ℝ) / x)| ≤
      C / x ^ 3 * (2 + 1 / 6 + 2 * |c2 d| / 36 + C) := by
    rw [abs_mul]
    have hfac : |2 * p x + e + 2 * (d : ℝ) / x| ≤ 2 + 1 / 6 + 2 * |c2 d| / 36 + C := by
      have : 2 * p x + e + 2 * (d : ℝ) / x = (2 * p x + 2 * (d : ℝ) / x) + e := by ring
      rw [this]
      linarith [abs_add_le (2 * p x + 2 * (d : ℝ) / x) e, hp_bound, he_le_C]
    exact mul_le_mul he hfac (abs_nonneg _) (by positivity)
  have hterm2 : |c2 d / x ^ 3 + c2 d ^ 2 / x ^ 4| ≤ (|c2 d| + c2 d ^ 2) / x ^ 3 := by
    have hx3 : 0 < x ^ 3 := by positivity
    have hx4 : 0 < x ^ 4 := by positivity
    have h1 := abs_add_le (c2 d / x ^ 3) (c2 d ^ 2 / x ^ 4)
    have h3 : |c2 d / x ^ 3| = |c2 d| / x ^ 3 := by rw [abs_div, abs_of_pos hx3]
    have h5 : |c2 d ^ 2 / x ^ 4| ≤ c2 d ^ 2 / x ^ 3 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos hx4]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hx3 (by nlinarith)
    have hsum : |c2 d| / x ^ 3 + c2 d ^ 2 / x ^ 3 = (|c2 d| + c2 d ^ 2) / x ^ 3 := by ring
    linarith
  rw [hident]
  have hcomb : |e * (2 * p x + e + 2 * (d : ℝ) / x) + (c2 d / x ^ 3 + c2 d ^ 2 / x ^ 4)| ≤
      (C * (2 + 1 / 6 + 2 * |c2 d| / 36 + C) + (|c2 d| + c2 d ^ 2)) / x ^ 3 := by
    have := abs_add_le (e * (2 * p x + e + 2 * (d : ℝ) / x)) (c2 d / x ^ 3 + c2 d ^ 2 / x ^ 4)
    have hrew : C / x ^ 3 * (2 + 1 / 6 + 2 * |c2 d| / 36 + C) + (|c2 d| + c2 d ^ 2) / x ^ 3 =
        (C * (2 + 1 / 6 + 2 * |c2 d| / 36 + C) + (|c2 d| + c2 d ^ 2)) / x ^ 3 := by ring
    linarith
  refine hcomb.trans ?_
  have hx3_eq : x ^ 3 = 8 * t ^ 3 := by dsimp [x]; ring
  rw [hx3_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hKnn : 0 ≤ C * (2 + 1 / 6 + 2 * |c2 d| / 36 + C) + (|c2 d| + c2 d ^ 2) := by positivity
  dsimp [K]
  nlinarith [pow_pos htpos 3, hKnn]

/-- Helper inequality: `|√(1 + η) - (1 + η / 2)| ≤ η² / 2` for all `η ≥ -1`. -/
lemma abs_sqrt_one_add_sub_linear {η : ℝ} (hη : -1 ≤ η) :
    |√(1 + η) - (1 + η / 2)| ≤ η ^ 2 / 2 := by
  have h1 : 0 ≤ 1 + η := by linarith
  have hu : 0 ≤ √(1 + η) := Real.sqrt_nonneg _
  have hv : 1 / 2 ≤ 1 + η / 2 := by linarith
  have hdiff_sq : (1 + η / 2) ^ 2 - (√(1 + η)) ^ 2 = η ^ 2 / 4 := by
    rw [Real.sq_sqrt h1]; ring
  have hle : √(1 + η) ≤ 1 + η / 2 := by nlinarith [sq_nonneg η, hu, hv, hdiff_sq]
  rw [abs_of_nonpos (by linarith), neg_sub]
  nlinarith [hdiff_sq, hu, hv, hle, sq_nonneg η]

/-- Quantitative `O(t⁻⁵/²)` expansion of `relStd d t`:
`R_d(t) = 1/√(2t) - (2d - 1)/(4√2 · t√t) + O(t⁻⁵/²)` for all `d ∈ ℤ`. -/
theorem relStd_asymp_bound (d : ℤ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 3 ≤ t →
      |relStd d t - (1 / √(2 * t) - (2 * (d : ℝ) - 1) / (4 * √2 * t * √t))| ≤
        K / (t ^ 2 * √t) := by
  obtain ⟨Kv, hKvpos, hbound⟩ := relVar_asymp_bound d
  let B : ℝ := |2 * (d : ℝ) - 1| / 2 + 2 * Kv / 3
  let K : ℝ := (B ^ 2 / 2 + Kv) / √2 + 1
  have hKpos : 0 < K := by positivity
  refine ⟨K, hKpos, fun t ht => ?_⟩
  have htpos : 0 < t := by linarith
  have h2tpos : 0 < 2 * t := by linarith
  set η : ℝ := 2 * t * relVar d t - 1
  have hη_ge : -1 ≤ η := by
    have := relVar_pos d htpos
    dsimp [η]; nlinarith
  have hη_err : |η - (-(2 * (d : ℝ) - 1) / (2 * t))| ≤ 2 * Kv / t ^ 2 := by
    have heq : η - (-(2 * (d : ℝ) - 1) / (2 * t)) =
        2 * t * (relVar d t - (1 / (2 * t) - (2 * (d : ℝ) - 1) / (4 * t ^ 2))) := by
      dsimp [η]; field_simp [htpos.ne']; ring
    rw [heq, abs_mul, abs_of_pos h2tpos]
    calc
      2 * t * |relVar d t - (1 / (2 * t) - (2 * (d : ℝ) - 1) / (4 * t ^ 2))|
        ≤ 2 * t * (Kv / t ^ 3) := mul_le_mul_of_nonneg_left (hbound t ht) h2tpos.le
      _ = 2 * Kv / t ^ 2 := by field_simp [htpos.ne']
  have hη_abs : |η| ≤ (|2 * (d : ℝ) - 1| / 2 + 2 * Kv / 3) / t := by
    have h1 : |-(2 * (d : ℝ) - 1) / (2 * t)| = (|2 * (d : ℝ) - 1| / 2) / t := by
      rw [abs_div, abs_neg, abs_of_pos h2tpos]; ring
    have h2 : 2 * Kv / t ^ 2 ≤ (2 * Kv / 3) / t := by
      rw [div_le_div_iff₀ (by positivity) htpos]
      nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hKvpos.le htpos.le)]
    have htri := abs_add_le (η - (-(2 * (d : ℝ) - 1) / (2 * t))) (-(2 * (d : ℝ) - 1) / (2 * t))
    simp only [sub_add_cancel] at htri
    rw [add_div]
    linarith [hη_err, h1, h2, htri]
  have hsqrt_eq : relStd d t = √(1 + η) / √(2 * t) := by
    unfold relStd
    rw [← Real.sqrt_div (by linarith : 0 ≤ 1 + η)]
    congr 1
    dsimp [η]
    field_simp [htpos.ne']
    ring
  have hlin_eq : (1 + η / 2) / √(2 * t) -
      (1 / √(2 * t) - (2 * (d : ℝ) - 1) / (4 * √2 * t * √t)) =
      (η - (-(2 * (d : ℝ) - 1) / (2 * t))) / (2 * √(2 * t)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) t]
    have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hst : √t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
    field_simp [hs2, hst, htpos.ne']
    ring
  have hsplit : relStd d t - (1 / √(2 * t) - (2 * (d : ℝ) - 1) / (4 * √2 * t * √t)) =
      (√(1 + η) - (1 + η / 2)) / √(2 * t) +
        (η - (-(2 * (d : ℝ) - 1) / (2 * t))) / (2 * √(2 * t)) := by
    rw [hsqrt_eq, ← hlin_eq]; ring
  rw [hsplit]
  set Mη : ℝ := |2 * (d : ℝ) - 1| / 2 + 2 * Kv / 3
  have hMη_le : Mη ^ 2 / 2 + Kv ≤ √2 * K := by
    have h1 : (B ^ 2 / 2 + Kv) / √2 ≤ K := by dsimp [K]; linarith
    have hs2 : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have h2 : B ^ 2 / 2 + Kv ≤ √2 * K := by
      have := (div_le_iff₀ hs2).mp h1
      linarith
    simpa [Mη, B] using h2
  have hstep1 : |(√(1 + η) - (1 + η / 2)) / √(2 * t)| ≤ (Mη ^ 2 / 2) / (√2 * t ^ 2 * √t) := by
    rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr h2tpos)]
    have hnum : |√(1 + η) - (1 + η / 2)| ≤ (Mη / t) ^ 2 / 2 :=
      (abs_sqrt_one_add_sub_linear hη_ge).trans (by
        have hsq : η ^ 2 ≤ (Mη / t) ^ 2 := by
          have := mul_self_le_mul_self (abs_nonneg η) hη_abs
          simpa only [← sq, sq_abs] using this
        linarith)
    have hden : √(2 * t) = √2 * √t := Real.sqrt_mul (by norm_num) t
    rw [hden]
    calc
      |√(1 + η) - (1 + η / 2)| / (√2 * √t)
        ≤ (Mη / t) ^ 2 / 2 / (√2 * √t) := div_le_div_of_nonneg_right hnum (by positivity)
      _ = (Mη ^ 2 / 2) / (√2 * t ^ 2 * √t) := by
          have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hst : √t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
          field_simp [hs2, hst, htpos.ne']
  have hstep2 : |(η - (-(2 * (d : ℝ) - 1) / (2 * t))) / (2 * √(2 * t))| ≤
      Kv / (√2 * t ^ 2 * √t) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * √(2 * t))]
    have hden : √(2 * t) = √2 * √t := Real.sqrt_mul (by norm_num) t
    rw [hden]
    calc
      |η - (-(2 * (d : ℝ) - 1) / (2 * t))| / (2 * (√2 * √t))
        ≤ (2 * Kv / t ^ 2) / (2 * (√2 * √t)) := div_le_div_of_nonneg_right hη_err (by positivity)
      _ = Kv / (√2 * t ^ 2 * √t) := by
          have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hst : √t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
          field_simp [hs2, hst, htpos.ne']
  calc
    |(√(1 + η) - (1 + η / 2)) / √(2 * t) +
        (η - (-(2 * (d : ℝ) - 1) / (2 * t))) / (2 * √(2 * t))|
      ≤ (Mη ^ 2 / 2) / (√2 * t ^ 2 * √t) + Kv / (√2 * t ^ 2 * √t) :=
        (abs_add_le _ _).trans (add_le_add hstep1 hstep2)
    _ = ((Mη ^ 2 / 2 + Kv) / √2) / (t ^ 2 * √t) := by ring
    _ ≤ K / (t ^ 2 * √t) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : (Mη ^ 2 / 2 + Kv) / √2 ≤ K := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          linarith [hMη_le]
        exact h1

/-- Universal leading asymptotic: `√(2t) · R_d(t) → 1` as `t → ∞` for every `d ∈ ℤ`. -/
theorem tendsto_relStd_leading (d : ℤ) :
    Tendsto (fun t : ℝ => √(2 * t) * relStd d t) atTop (𝓝 1) := by
  obtain ⟨K, hKpos, hbound⟩ := relStd_asymp_bound d
  have hsub : Tendsto (fun t : ℝ => √(2 * t) * relStd d t - 1) atTop (𝓝 0) := by
    let M : ℝ := |2 * (d : ℝ) - 1| / 4 + √2 * K
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := M)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have htpos : 0 < t := by linarith
    have h2tpos : 0 < 2 * t := by linarith
    have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hst : √t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
    have hrew : √(2 * t) * relStd d t - 1 =
        √(2 * t) * (relStd d t - (1 / √(2 * t) - (2 * (d : ℝ) - 1) / (4 * √2 * t * √t))) -
          (2 * (d : ℝ) - 1) / (4 * t) := by
      rw [Real.sqrt_mul (by norm_num) t]
      field_simp [hs2, hst, htpos.ne']
      ring
    change |√(2 * t) * relStd d t - 1| ≤ M / t
    rw [hrew]
    calc
      |√(2 * t) * (relStd d t - (1 / √(2 * t) - (2 * (d : ℝ) - 1) / (4 * √2 * t * √t))) -
          (2 * (d : ℝ) - 1) / (4 * t)|
        ≤ |√(2 * t) * (relStd d t - (1 / √(2 * t) - (2 * (d : ℝ) - 1) / (4 * √2 * t * √t)))| +
            |(2 * (d : ℝ) - 1) / (4 * t)| := abs_sub _ _
      _ = √(2 * t) * |relStd d t - (1 / √(2 * t) - (2 * (d : ℝ) - 1) / (4 * √2 * t * √t))| +
            |2 * (d : ℝ) - 1| / (4 * t) := by
            rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr h2tpos), abs_div,
              abs_of_pos (by positivity : 0 < 4 * t)]
      _ ≤ √(2 * t) * (K / (t ^ 2 * √t)) + |2 * (d : ℝ) - 1| / (4 * t) := by
            gcongr; exact hbound t ht
      _ = (√2 * K) / t ^ 2 + (|2 * (d : ℝ) - 1| / 4) / t := by
            rw [Real.sqrt_mul (by norm_num) t]
            field_simp [hst, htpos.ne']
      _ ≤ (√2 * K) / t + (|2 * (d : ℝ) - 1| / 4) / t := by
            gcongr
            nlinarith
      _ = M / t := by dsimp [M]; ring
  simpa using hsub.add_const 1

/-- Exact subleading `O(t⁻³/²)` coefficient for every `d ∈ ℤ`. -/
theorem tendsto_relStd_subleading (d : ℤ) :
    Tendsto (fun t : ℝ => t * √t * (relStd d t - 1 / √(2 * t))) atTop
      (𝓝 (-(2 * (d : ℝ) - 1) / (4 * √2))) := by
  obtain ⟨K, hKpos, hbound⟩ := relStd_asymp_bound d
  have hsub : Tendsto (fun t : ℝ =>
      t * √t * (relStd d t - 1 / √(2 * t)) - (-(2 * (d : ℝ) - 1) / (4 * √2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := K)).div_atTop tendsto_id)
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have htpos : 0 < t := by linarith
    have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hst : √t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
    have hrew : t * √t * (relStd d t - 1 / √(2 * t)) - (-(2 * (d : ℝ) - 1) / (4 * √2)) =
        t * √t * (relStd d t - (1 / √(2 * t) - (2 * (d : ℝ) - 1) / (4 * √2 * t * √t))) := by
      field_simp [hs2, hst, htpos.ne']
      ring
    change |t * √t * (relStd d t - 1 / √(2 * t)) - (-(2 * (d : ℝ) - 1) / (4 * √2))| ≤ K / t
    rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < t * √t)]
    calc
      t * √t * |relStd d t - (1 / √(2 * t) - (2 * (d : ℝ) - 1) / (4 * √2 * t * √t))|
        ≤ t * √t * (K / (t ^ 2 * √t)) := mul_le_mul_of_nonneg_left (hbound t ht) (by positivity)
      _ = K / t := by field_simp [hst, htpos.ne']
  simpa using hsub.add_const (-(2 * (d : ℝ) - 1) / (4 * √2))

/-- Formal refutation of the printed large-volume asymptotic `√(d / t)` in `Ai:2020ptm#EQ-19`:
it fails for **every** integer `d ∈ ℤ` (with Lean's `Real.sqrt ((d : ℝ) / t)` returning `0`
when `d < 0` and `t > 0`, so the `d < 0` case refutes `0` as the asymptotic). -/
theorem paper_sqrt_false_for_all_d (d : ℤ) :
    ¬ Tendsto (fun t : ℝ => √t * (relStd d t - √((d : ℝ) / t))) atTop (𝓝 0) := by
  intro hbad
  have hlead : Tendsto (fun t : ℝ => √t * relStd d t) atTop (𝓝 (1 / √2)) := by
    have h := (tendsto_relStd_leading d).div_const √2
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.sqrt_mul (by norm_num) t]
    have hs2 : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]
  have hpaper : Tendsto (fun t : ℝ => √t * √((d : ℝ) / t)) atTop (𝓝 (√(d : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.sqrt_mul ht.le, mul_div_cancel₀ _ ht.ne']
  have hdiff : Tendsto (fun t : ℝ => √t * (relStd d t - √((d : ℝ) / t))) atTop
      (𝓝 (1 / √2 - √(d : ℝ))) := by
    have h := hlead.sub hpaper
    refine h.congr fun t => by ring
  have heq : 1 / √2 - √(d : ℝ) = 0 := tendsto_nhds_unique hdiff hbad
  have hsq_eq : √(d : ℝ) = 1 / √2 := by linarith
  by_cases hd : 0 ≤ d
  · have hcast : (d : ℝ) = 1 / 2 := by
      have h1 := congrArg (fun u : ℝ => u ^ 2) hsq_eq
      rw [Real.sq_sqrt (by exact_mod_cast hd), div_pow, one_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
      exact h1
    have h2d : 2 * d = 1 := by
      have : ((2 * d : ℤ) : ℝ) = 1 := by push_cast; linarith
      exact_mod_cast this
    omega
  · have hzero : √(d : ℝ) = 0 := Real.sqrt_eq_zero_of_nonpos (by exact_mod_cast (show d ≤ 0 by omega))
    rw [hzero] at hsq_eq
    have : (0 : ℝ) < 1 / √2 := by positivity
    linarith

/-! ## Provenance record -/

def relVar_eq_riccati_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_92.relVar_eq_riccati"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2176
    lineEnd := 2183
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .xhigh
  }

def paper_sqrt_false_for_all_d_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_92.paper_sqrt_false_for_all_d"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2176
    lineEnd := 2183
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .xhigh
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_92
