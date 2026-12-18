/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_73
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# R001-73. Non-vacuity and denominator checks for real and coupled tests

Signed-By: @philip-soerensen-physics | model: mistral-5-flash | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_73

open LeanHEP.Topics.StrongCP.ClusterCancellation
open LeanHEP.Topics.StrongCP.ClusterCancellation.Charges
open scoped NNReal

noncomputable section

/-- A continuous character family used as a concrete real-charge witness.
It is nonconstant when `θ ≠ 0`, but the formal theorems allow every `θ`. -/
def realPhase (θ x : ℝ) : ℂ := Complex.exp (↑(θ * x) * Complex.I)

theorem realPhase_character (θ : ℝ) : Character (realPhase θ) := by
  constructor
  · simp [realPhase]
  · intro x y
    simp [realPhase, mul_add, add_mul, Complex.exp_add]

theorem realPhase_cancels (θ : ℝ) : Cancels (realPhase θ) := by
  apply (real_classification _).mpr
  refine Or.inr ⟨1, realPhase θ, one_ne_zero, realPhase_character θ, ?_⟩
  intro x
  simp [realPhase]

theorem realPhase_denominator (θ : ℝ) :
    moment (realPhase θ) {0} (fun _ => 1) {0} (fun _ => 1) 1 = 1 := by
  simp [moment, realPhase]

/-- The real classification has non-vacuous instances with nonzero denominators. -/
theorem realPhase_nonvacuous (θ : ℝ) :
    Cancels (realPhase θ) ∧
      moment (realPhase θ) {0} (fun _ => 1) {0} (fun _ => 1) 1 ≠ 0 := by
  refine ⟨realPhase_cancels θ, ?_⟩
  rw [realPhase_denominator]
  exact one_ne_zero

/-- The coupled integer classification also has a nonzero-denominator instance. -/
def integerOne : ℤ → ℂ := fun _ => 1

def probe : ℤ →₀ ℂ := Finsupp.single 0 1

theorem integerOne_coupled : Coupled integerOne := by
  apply (coupled_iff _).mpr
  exact Or.inr ⟨1, 1, one_ne_zero, one_ne_zero, by intro k; simp [integerOne]⟩

theorem integerOne_pair_denominator :
    pair integerOne probe probe 1 = 1 := by
  rw [(finite_pair integerOne probe probe 1).2]
  simp [probe, clusterDen, integerOne]

theorem integerOne_nonvacuous :
    Coupled integerOne ∧ pair integerOne probe probe 1 ≠ 0 := by
  refine ⟨integerOne_coupled, ?_⟩
  rw [integerOne_pair_denominator]
  exact one_ne_zero

/-- At the alternating weight, this finite coupled probe has zero denominator.
The `Coupled` ratio hypothesis excludes this case rather than assigning it a
physical value through totalized division. -/
def alternating (k : ℤ) : ℂ := (-1 : ℂ) ^ k

def twoSites : ℤ →₀ ℂ := Finsupp.single 0 1 + Finsupp.single 1 1

def exterior (m : ℤ) : ℤ →₀ ℂ := Finsupp.single m 1

theorem alternating_zero_denominator (m : ℤ) :
    pair alternating twoSites (exterior m) 1 = 0 := by
  rw [(finite_pair alternating twoSites (exterior m) 1).2]
  rw [twoSites, exterior, clusterDen_two_point]
  simp [alternating, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)]

/-- An explicit primitive cube root of unity. -/
def cubeRoot : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

theorem cubeRoot_quadratic : cubeRoot ^ 2 + cubeRoot + 1 = 0 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = (3 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  dsimp [cubeRoot]
  ring_nf
  rw [hI, h3]
  ring

theorem cubeRoot_ne_zero : cubeRoot ≠ 0 := by
  intro h
  have hq := cubeRoot_quadratic
  rw [h] at hq
  norm_num at hq

theorem cubeRoot_cubed : cubeRoot ^ 3 = 1 := by
  linear_combination (cubeRoot - 1) * cubeRoot_quadratic

theorem cubeRoot_ne_one : cubeRoot ≠ 1 := by
  intro h
  have hq := cubeRoot_quadratic
  rw [h] at hq
  norm_num at hq

theorem cubeRoot_inv_add_one_add : cubeRoot⁻¹ + 1 + cubeRoot = 0 := by
  have h := cubeRoot_quadratic
  field_simp [cubeRoot_ne_zero] at h ⊢
  linear_combination h

/-- At a primitive cube root of unity, the symmetric window sum at
`N = 1 = 3*0+1` vanishes. Multiplication by `cubeRoot ^ m` gives the
corresponding vanishing `clusterDen`; nonzero-denominator hypotheses exclude
that case from the compared ratios. -/
theorem cubeRoot_symmetric_zero :
    (∑ n ∈ Finset.Icc (-1 : ℤ) 1, cubeRoot ^ n) = 0 := by
  have hwindow : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hwindow]
  norm_num [zpow_neg, zpow_one]
  simpa only [add_assoc] using cubeRoot_inv_add_one_add

/-- A two-sided geometric sequence, with value `q ^ n` at nonnegative `n`
and `q ^ (n+1)` at `-(n+1)`. For `0 < q < 1` it has infinite support. -/
def geomReal (q : ℝ) : ℤ → ℝ :=
  Int.rec (fun n : ℕ => q ^ n) (fun n : ℕ => q ^ (n + 1))

def geomComplex (q : ℝ) (n : ℤ) : ℂ := (geomReal q n : ℂ)

theorem summable_geomReal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (geomReal q) := by
  unfold geomReal
  apply Summable.int_rec
  · exact summable_geometric_of_lt_one hq0 hq1
  · exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0 hq1)

theorem geomReal_nonneg {q : ℝ} (hq : 0 ≤ q) (n : ℤ) : 0 ≤ geomReal q n := by
  cases n with
  | ofNat n => exact pow_nonneg hq n
  | negSucc n => exact pow_nonneg hq (n + 1)

theorem geomReal_ne_zero {q : ℝ} (hq : 0 < q) (n : ℤ) : geomReal q n ≠ 0 := by
  cases n with
  | ofNat n => exact pow_ne_zero n (ne_of_gt hq)
  | negSucc n => exact pow_ne_zero (n + 1) (ne_of_gt hq)

theorem positive_geomComplex {q : ℝ} (hq : 0 ≤ q) : Positive (geomComplex q) := by
  intro n
  let t : ℝ≥0 := ⟨geomReal q n, geomReal_nonneg hq n⟩
  refine ⟨t, ?_⟩
  rfl

theorem summable_norm_geomComplex {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n => ‖geomComplex q n‖ := by
  have hnorm : Summable (fun n => ‖geomReal q n‖) :=
    (summable_geomReal hq0 hq1).congr fun n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (geomReal_nonneg hq0 n)]
  simpa [geomComplex] using hnorm

theorem summable_geomComplex {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (geomComplex q) :=
  (summable_norm_geomComplex hq0 hq1).of_norm

theorem tsum_geomReal_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < ∑' n, geomReal q n := by
  refine (summable_geomReal hq0 hq1).tsum_pos (geomReal_nonneg hq0) 0 ?_
  change 0 < q ^ (0 : ℕ)
  simp

theorem tsum_geomComplex_ne_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n, geomComplex q n) ≠ 0 := by
  change (∑' n, (geomReal q n : ℂ)) ≠ 0
  rw [← Complex.ofReal_tsum]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (tsum_geomReal_pos hq0 hq1))

theorem geomComplex_ne_zero {q : ℝ} (hq : 0 < q) (n : ℤ) : geomComplex q n ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact geomReal_ne_zero hq n

theorem integerOne_admissible_tests {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tests.Admissible integerOne (geomComplex q) := by
  apply Tests.admissible_bounded (C := 1)
  · intro i
    simp [integerOne]
  · exact summable_norm_geomComplex hq0 hq1

theorem integerOne_infinite_pair_denominator {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    pair integerOne (geomComplex q) (geomComplex q) 1 =
      (∑' n, geomComplex q n) * (∑' n, geomComplex q n) := by
  have hb := integerOne_admissible_tests hq0 hq1
  have hf : ∀ k, integerOne k = integerOne 0 * (1 : ℂ) ^ k := by
    intro k
    simp [integerOne]
  rw [pair_factor (f := integerOne) (b := geomComplex q) (r := 1) one_ne_zero hf hb]
  simp [Tests.row, integerOne]

theorem integerOne_infinite_admissible {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Admissible integerOne (geomComplex q) (geomComplex q) 1 := by
  have ha := summable_norm_geomComplex hq0 hq1
  have hO : Summable (fun n => ‖geomComplex q n‖ * ‖(1 : ℤ → ℂ) n‖) := by
    simpa using ha
  change Admissible (fun _ : ℤ => (1 : ℂ)) (geomComplex q) (geomComplex q) 1
  simpa using
    (unit_admissible (a := geomComplex q) (b := geomComplex q) (O := 1)
      1 1 (by simp) ha ha hO)

/-- A genuinely infinite-support, absolutely summable coupled test with a
strictly nonzero denominator. -/
theorem integerOne_infinite_nonvacuous {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hqpos : 0 < q) :
    Coupled integerOne ∧ Positive (geomComplex q) ∧ (∀ n, geomComplex q n ≠ 0) ∧
      Admissible integerOne (geomComplex q) (geomComplex q) 1 ∧
      pair integerOne (geomComplex q) (geomComplex q) 1 ≠ 0 := by
  refine ⟨integerOne_coupled, positive_geomComplex hq0, geomComplex_ne_zero hqpos,
    integerOne_infinite_admissible hq0 hq1, ?_⟩
  rw [integerOne_infinite_pair_denominator hq0 hq1]
  exact mul_ne_zero (tsum_geomComplex_ne_zero hq0 hq1) (tsum_geomComplex_ne_zero hq0 hq1)

/-- `Admissible` bounds the norm of every outer `pair` summand by its fourth
summability majorant. Thus the totalized `tsum` is an honestly convergent sum. -/
theorem summable_pair_of_admissible {f a b O : ℤ → ℂ}
    (h : Admissible f a b O) :
    Summable (fun n => Tests.row f b n * a n * O n) := by
  refine Summable.of_norm_bounded h.2.2.2 fun n => ?_
  conv_lhs => rw [norm_mul, norm_mul]
  have hrow : ‖Tests.row f b n‖ ≤ ∑' m, ‖f (n + m) * b m‖ := by
    unfold Tests.row
    exact norm_tsum_le_tsum_norm (h.2.1.2 n)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hrow (norm_nonneg (a n))) (norm_nonneg (O n))

/-- Under `Admissible`, `pair` is the sum of a genuinely summable family,
not merely a totalized value assigned to a divergent series. -/
theorem hasSum_pair_of_admissible {f a b O : ℤ → ℂ}
    (h : Admissible f a b O) :
    HasSum (fun n => Tests.row f b n * a n * O n) (pair f a b O) := by
  simpa [pair] using (summable_pair_of_admissible h).hasSum

end

end LeanHEP.Topics.StrongCP.Audits.R001_73
