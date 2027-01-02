import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
import LeanHEP.Topics.StrongCP.Extensions.T001_229

/-!
# Adversarial Audit Witness for `R001-229` (Reviewing `T001-229`)

Independent, sorry-free audit witness for `LeanHEP.Topics.StrongCP.T001_229` (`T001-229`,
testing finite-sector algebraic factorization related to `Benabou:2025viy#EQ-28..#EQ-31` and
`Bhattacharya:2025qsk#EQ-02, #EQ-03`).

This audit certifies `T001-229` and proves six audit theorems covering concrete non-vacuity and
boundary witnesses, an equal-pair zero-locus equivalence, and the general normalized
weighted-covariance identity:
1. `nonvacuity_equal_pair_witness`: concrete equal-weight unit vector `v = (1/√2, 1/√2)` on
   `Fin 2` with `a = b = ![1, -1]` satisfies `∀ i, Complex.normSq (v i) = 1 / 2`,
   `∑ i, Complex.normSq (v i) = 1`, `expectation v (diag a) = 0`,
   `expectation v (diag a * diag b) = 1`, nonzero factorization defect `1 ≠ 0` (via
   `equal_pair_defect`), and fails universal diagonal factorization (via `factorizes_all_iff`).
2. `single_sector_factorization_witness`: the single-sector unit vector `e₀ = (1, 0)` on `Fin 2`
   factorizes across all pairs of diagonal matrices (via `factorizes_all_iff`), yet fails
   factorization for the self-commuting non-diagonal pair `(pauliX, pauliX)` with
   `pauliX = !![0, 1; 1, 0]` (`Commute pauliX pauliX`, `1 ≠ 0 * 0`), confirming that restricting
   to diagonal matrices is essential.
3. `phase_distinct_and_2pi_boundary`: `t = ![0, π]` yields distinct phases `1 ≠ -1` forcing
   `A 0 1 = A 1 0 = 0` for every `2 × 2` complex matrix `A` commuting with
   `Matrix.diagonal (fun j => Complex.exp (Complex.I * t j))` (via `offDiagonal_eq_zero`),
   whereas `t = ![0, 2π]` has `t 0 ≠ t 1` yet identical phases `exp(0) = exp(2πi) = 1`, allowing
   the non-diagonal matrix `!![0, 1; 1, 0]` to commute with
   `Matrix.diagonal (fun j => Complex.exp (Complex.I * t j))`.
4. `equal_pair_defect_eq_zero_iff`: on `Fin 2` with `∀ i, Complex.normSq (v i) = 1 / 2`,
   the factorization defect vanishes **iff** `a 0 = a 1 ∨ b 0 = b 1`, so sector-distinguishing
   observables are required for `eq:D4` and `eq:D5` to differ.
5. `normalized_defect_eq_weighted_covariance`: for every finite `ι`, normalized `v`
   (`∑ i, Complex.normSq (v i) = 1`), and `a, b : ι → ℂ`, the factorization defect equals the
   doubly centered weighted covariance `∑ i, |v i|² * (a i - m_a) * (b i - m_b)`.
6. `unnormalized_vector_boundary`: at `v = 0` on `Fin 2`, universal diagonal factorization holds
   trivially while single-sector unit-weight support fails (showing `hn` in `factorizes_all_iff`
   cannot be dropped); at `v = (2, 0)` (`∑ |v i|² = 4 ≠ 1`) and `a = b = const 1`, the
   factorization defect is `-12 ≠ 0` whereas the doubly centered sum is `36 ≠ -12`.

Signed-By: `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_229

open scoped BigOperators Matrix
open LeanHEP.Topics.StrongCP.T001_229

/-- Equal-weight normalized superposition `(1/√2, 1/√2)` on `Fin 2`. -/
noncomputable def equalPairVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (fun _ : Fin 2 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))

/-- Single-sector unit basis vector `(1, 0)` on `Fin 2`. -/
noncomputable def basisZeroVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (![(1 : ℂ), 0])

/-- Unnormalized single-sector vector `(2, 0)` on `Fin 2` (`∑ |v i|² = 4`). -/
noncomputable def scaledZeroVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 (![(2 : ℂ), 0])

/-- Pauli-X off-diagonal matrix `!![0, 1; 1, 0]` on `Fin 2`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 1; 1, 0]

lemma equalPairVec_weights (i : Fin 2) : Complex.normSq (equalPairVec i) = 1 / 2 := by
  change Complex.normSq (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2
  rw [Complex.normSq_ofReal]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, hsq]
  norm_num

lemma equalPairVec_norm : ∑ i : Fin 2, Complex.normSq (equalPairVec i) = 1 := by
  simp [equalPairVec_weights]

/-- **Witness 1 (Non-vacuity of `equal_pair_defect` and failure side of `factorizes_all_iff`):**
on `Fin 2`, `equalPairVec` has weights `1 / 2` summing to `1`, and for `a = b = ![1, -1]`
gives one-point average `0`, diagonal product expectation `1`, nonzero defect `1 ≠ 0`,
and fails universal diagonal factorization. -/
theorem nonvacuity_equal_pair_witness :
    (∀ i : Fin 2, Complex.normSq (equalPairVec i) = 1 / 2) ∧
    (∑ i : Fin 2, Complex.normSq (equalPairVec i) = 1) ∧
    expectation equalPairVec (Matrix.diagonal ![(1 : ℂ), -1]) = 0 ∧
    expectation equalPairVec (Matrix.diagonal ![(1 : ℂ), -1] * Matrix.diagonal ![(1 : ℂ), -1]) = 1 ∧
    expectation equalPairVec (Matrix.diagonal ![(1 : ℂ), -1] * Matrix.diagonal ![(1 : ℂ), -1]) -
      expectation equalPairVec (Matrix.diagonal ![(1 : ℂ), -1]) *
        expectation equalPairVec (Matrix.diagonal ![(1 : ℂ), -1]) = 1 ∧
    ¬ (∀ a b : Fin 2 → ℂ,
      expectation equalPairVec (Matrix.diagonal a * Matrix.diagonal b) =
        expectation equalPairVec (Matrix.diagonal a) *
          expectation equalPairVec (Matrix.diagonal b)) := by
  have hw := equalPairVec_weights
  have hn := equalPairVec_norm
  have h1 : expectation equalPairVec (Matrix.diagonal ![(1 : ℂ), -1]) = 0 := by
    rw [expectation_eq_sum]
    simp [Fin.sum_univ_two, hw]
  have h2 : expectation equalPairVec
      (Matrix.diagonal ![(1 : ℂ), -1] * Matrix.diagonal ![(1 : ℂ), -1]) = 1 := by
    rw [product_expectation_eq_sum]
    simp [Fin.sum_univ_two, hw]
    norm_num
  have hdef : expectation equalPairVec
      (Matrix.diagonal ![(1 : ℂ), -1] * Matrix.diagonal ![(1 : ℂ), -1]) -
      expectation equalPairVec (Matrix.diagonal ![(1 : ℂ), -1]) *
        expectation equalPairVec (Matrix.diagonal ![(1 : ℂ), -1]) = 1 := by
    rw [equal_pair_defect equalPairVec ![(1 : ℂ), -1] ![(1 : ℂ), -1] hw]
    norm_num
  have hnot : ¬ (∀ a b : Fin 2 → ℂ,
      expectation equalPairVec (Matrix.diagonal a * Matrix.diagonal b) =
        expectation equalPairVec (Matrix.diagonal a) *
          expectation equalPairVec (Matrix.diagonal b)) := by
    rw [factorizes_all_iff equalPairVec hn]
    rintro ⟨j, hj, _⟩
    have hhalf := hw j
    linarith
  exact ⟨hw, hn, h1, h2, hdef, hnot⟩

/-- **Witness 2 (Single-sector diagonal factorization vs. non-diagonal commuting failure):**
on `Fin 2`, `basisZeroVec = (1, 0)` is unit-normalized and factorizes for all pairs of diagonal
matrices, yet for the self-commuting non-diagonal pair `(pauliX, pauliX)` (`Commute pauliX pauliX`,
`pauliX = !![0, 1; 1, 0]`) satisfies
`expectation basisZeroVec (pauliX * pauliX) = 1 ≠ 0 = expectation basisZeroVec pauliX * expectation basisZeroVec pauliX`. -/
theorem single_sector_factorization_witness :
    (∑ i : Fin 2, Complex.normSq (basisZeroVec i) = 1) ∧
    (∀ a b : Fin 2 → ℂ,
      expectation basisZeroVec (Matrix.diagonal a * Matrix.diagonal b) =
        expectation basisZeroVec (Matrix.diagonal a) *
          expectation basisZeroVec (Matrix.diagonal b)) ∧
    Commute pauliX pauliX ∧
    expectation basisZeroVec (pauliX * pauliX) = 1 ∧
    expectation basisZeroVec pauliX = 0 ∧
    expectation basisZeroVec (pauliX * pauliX) ≠
      expectation basisZeroVec pauliX * expectation basisZeroVec pauliX := by
  have h0 : Complex.normSq (basisZeroVec 0) = 1 := by
    change Complex.normSq (1 : ℂ) = 1
    simp
  have h1 : Complex.normSq (basisZeroVec 1) = 0 := by
    change Complex.normSq (0 : ℂ) = 0
    simp
  have hn : ∑ i : Fin 2, Complex.normSq (basisZeroVec i) = 1 := by
    simp [Fin.sum_univ_two, h0, h1]
  have hfac : ∀ a b : Fin 2 → ℂ,
      expectation basisZeroVec (Matrix.diagonal a * Matrix.diagonal b) =
        expectation basisZeroVec (Matrix.diagonal a) *
          expectation basisZeroVec (Matrix.diagonal b) := by
    rw [factorizes_all_iff basisZeroVec hn]
    refine ⟨0, h0, fun i hi => ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · exact h1
  have hxx : pauliX * pauliX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hexp_sq : expectation basisZeroVec (pauliX * pauliX) = 1 := by
    rw [hxx, ← Matrix.diagonal_one, expectation_eq_sum]
    simp [Fin.sum_univ_two, h0, h1]
  have hexp_x : expectation basisZeroVec pauliX = 0 := by
    rw [expectation, EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ i : Fin 2, (pauliX *ᵥ basisZeroVec.ofLp) i * star (basisZeroVec i) = 0
    simp [Fin.sum_univ_two, pauliX, basisZeroVec, Matrix.mulVec, dotProduct]
  refine ⟨hn, hfac, Commute.refl pauliX, hexp_sq, hexp_x, ?_⟩
  rw [hexp_sq, hexp_x]
  norm_num

/-- **Witness 3 (Phase-action distinctness vs. `2π`-periodic degeneracy in `offDiagonal_eq_zero`):**
(1) for `t = ![0, π]`, the diagonal phase operator has distinct entries `1 ≠ -1`, so any
commuting `2 × 2` matrix has zero off-diagonal entries;
(2) for `t = ![0, 2π]`, `t 0 ≠ t 1` yet `exp(i t 0) = exp(i t 1) = 1`, so `pauliX` commutes with
the phase operator despite `pauliX 0 1 = 1 ≠ 0`. -/
theorem phase_distinct_and_2pi_boundary :
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      Commute (Matrix.diagonal (fun j : Fin 2 => Complex.exp (Complex.I * (![0, Real.pi] j : ℝ)))) A →
      A 0 1 = 0 ∧ A 1 0 = 0) ∧
    ((![(0 : ℝ), 2 * Real.pi] 0) ≠ (![(0 : ℝ), 2 * Real.pi] 1) ∧
      Commute (Matrix.diagonal (fun j : Fin 2 =>
        Complex.exp (Complex.I * (![(0 : ℝ), 2 * Real.pi] j : ℝ)))) pauliX ∧
      pauliX 0 1 ≠ 0) := by
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
    rw [show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring]
    exact Complex.exp_two_pi_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hcomm
    have h01 : Complex.exp (Complex.I * (![(0 : ℝ), Real.pi] 0 : ℝ)) ≠
        Complex.exp (Complex.I * (![(0 : ℝ), Real.pi] 1 : ℝ)) := by
      simp [hpi]
      norm_num
    exact ⟨offDiagonal_eq_zero _ A hcomm h01, offDiagonal_eq_zero _ A hcomm h01.symm⟩
  · simp [Real.pi_ne_zero]
  · have hdiag : Matrix.diagonal (fun j : Fin 2 =>
        Complex.exp (Complex.I * (![(0 : ℝ), 2 * Real.pi] j : ℝ))) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1
      ext j
      fin_cases j
      · simp
      · simp [h2pi]
    rw [hdiag]
    exact Commute.one_left pauliX
  · simp [pauliX]

/-- **Witness 4 (Zero-locus of the equal-weight 2-sector defect):**
on `Fin 2` with `∀ i, Complex.normSq (v i) = 1 / 2`, the factorization defect vanishes
**if and only if** `a 0 = a 1 ∨ b 0 = b 1`. -/
theorem equal_pair_defect_eq_zero_iff (v : EuclideanSpace ℂ (Fin 2)) (a b : Fin 2 → ℂ)
    (hw : ∀ i : Fin 2, Complex.normSq (v i) = 1 / 2) :
    expectation v (Matrix.diagonal a * Matrix.diagonal b) -
      expectation v (Matrix.diagonal a) * expectation v (Matrix.diagonal b) = 0 ↔
      a 0 = a 1 ∨ b 0 = b 1 := by
  rw [equal_pair_defect v a b hw]
  simp [div_eq_zero_iff, mul_eq_zero, sub_eq_zero]

/-- **Witness 5 (Exact covariance identity for normalized weights):**
for any finite index type `ι`, any normalized `v : EuclideanSpace ℂ ι`
(`∑ i, Complex.normSq (v i) = 1`), and any `a, b : ι → ℂ`, the factorization defect equals the
doubly centered weighted covariance `∑ i, |v i|² * (a i - m_a) * (b i - m_b)`. -/
theorem normalized_defect_eq_weighted_covariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (hn : ∑ i, Complex.normSq (v i) = 1) (a b : ι → ℂ) :
    expectation v (Matrix.diagonal a * Matrix.diagonal b) -
      expectation v (Matrix.diagonal a) * expectation v (Matrix.diagonal b) =
      ∑ i, (Complex.normSq (v i) : ℂ) *
        (a i - expectation v (Matrix.diagonal a)) *
        (b i - expectation v (Matrix.diagonal b)) := by
  set ma := expectation v (Matrix.diagonal a)
  set mb := expectation v (Matrix.diagonal b)
  have hsum1 : (∑ i : ι, (Complex.normSq (v i) : ℂ)) = 1 := by
    exact_mod_cast hn
  have hma : ∑ i : ι, (Complex.normSq (v i) : ℂ) * a i = ma :=
    (expectation_eq_sum v a).symm
  have hmb : ∑ i : ι, (Complex.normSq (v i) : ℂ) * b i = mb :=
    (expectation_eq_sum v b).symm
  have hexpand : ∑ i : ι, (Complex.normSq (v i) : ℂ) * (a i - ma) * (b i - mb) =
      (∑ i : ι, (Complex.normSq (v i) : ℂ) * (a i * b i)) -
      ma * (∑ i : ι, (Complex.normSq (v i) : ℂ) * b i) -
      mb * (∑ i : ι, (Complex.normSq (v i) : ℂ) * a i) +
      ma * mb * (∑ i : ι, (Complex.normSq (v i) : ℂ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexpand, hma, hmb, hsum1, product_expectation_eq_sum]
  ring

/-- **Witness 6 (Unnormalized vector boundary cases):**
(1) at `v = 0` on `Fin 2`, universal diagonal factorization holds trivially while single-sector
unit-weight support fails (showing `hn` in `factorizes_all_iff` cannot be omitted);
(2) at `scaledZeroVec = (2, 0)` (`∑ |v i|² = 4 ≠ 1`) with `a = b = fun _ => 1`, the factorization
defect is `-12 ≠ 0` whereas the doubly centered sum is `36 ≠ -12`. -/
theorem unnormalized_vector_boundary :
    ((∀ a b : Fin 2 → ℂ,
      expectation (0 : EuclideanSpace ℂ (Fin 2)) (Matrix.diagonal a * Matrix.diagonal b) =
        expectation (0 : EuclideanSpace ℂ (Fin 2)) (Matrix.diagonal a) *
          expectation (0 : EuclideanSpace ℂ (Fin 2)) (Matrix.diagonal b)) ∧
      ¬ ∃ j : Fin 2, Complex.normSq ((0 : EuclideanSpace ℂ (Fin 2)) j) = 1 ∧
        ∀ i : Fin 2, i ≠ j → Complex.normSq ((0 : EuclideanSpace ℂ (Fin 2)) i) = 0) ∧
    (expectation scaledZeroVec
        (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) * Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ))) -
      expectation scaledZeroVec (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ))) *
        expectation scaledZeroVec (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ))) = -12 ∧
      (∑ i : Fin 2, (Complex.normSq (scaledZeroVec i) : ℂ) *
        (1 - expectation scaledZeroVec (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)))) *
        (1 - expectation scaledZeroVec (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ))))) = 36) := by
  have hs0 : Complex.normSq (scaledZeroVec 0) = 4 := by
    change Complex.normSq (2 : ℂ) = 4
    norm_num
  have hs1 : Complex.normSq (scaledZeroVec 1) = 0 := by
    change Complex.normSq (0 : ℂ) = 0
    simp
  have hm : expectation scaledZeroVec (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ))) = 4 := by
    rw [expectation_eq_sum]
    simp [Fin.sum_univ_two, hs0, hs1]
  have hprod : expectation scaledZeroVec
      (Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ)) *
        Matrix.diagonal (fun _ : Fin 2 => (1 : ℂ))) = 4 := by
    rw [product_expectation_eq_sum]
    simp [Fin.sum_univ_two, hs0, hs1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b
    simp [expectation_eq_sum]
  · rintro ⟨j, hj, _⟩
    have hzero : Complex.normSq ((0 : EuclideanSpace ℂ (Fin 2)) j) = 0 := by
      change Complex.normSq (0 : ℂ) = 0
      simp
    linarith
  · rw [hprod, hm]
    norm_num
  · rw [hm]
    simp [Fin.sum_univ_two, hs0, hs1]
    norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_229
