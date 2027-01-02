import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import LeanHEP.Common.Provenance

/-!
# Factorization in a finite superposition of sectors

In the orthonormal coordinate basis of a finite complex Hilbert space, each sector is a
line. A diagonal observable is specified by its scalar value on each line. These values
may be chosen independently, in particular for the coordinate projections.

Benabou:2025viy, main.tex L1053–1082 (EQ-28 through EQ-31), compares the product of two
one-point averages with the average of the sectorwise products. Bhattacharya:2025qsk,
main.tex L57–59 (EQ-02 and EQ-03), describes the characters and the selection rule.
We test the algebraic equality in the finite model. A continuum sector resolution and
a spacelike cluster limit would require additional hypotheses.

Signed by @arossia94 | model: gpt-6.2-astra | effort: ultra.
-/

namespace LeanHEP.Topics.StrongCP.T001_229

open scoped BigOperators InnerProductSpace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Action of a diagonal character on the coefficients of a superposition (EQ-28). -/
theorem phase_action_apply (t : ι → ℝ) (v : EuclideanSpace ℂ ι) (i : ι) :
    ((Matrix.diagonal (fun j => Complex.exp (Complex.I * t j))).toEuclideanLin v) i =
      Complex.exp (Complex.I * t i) * v i :=
  Matrix.mulVec_diagonal _ _ _

/-- Commutation with a diagonal action kills entries between unequal eigenvalues (EQ-03). -/
theorem offDiagonal_eq_zero (u : ι → ℂ) (A : Matrix ι ι ℂ)
    (h : Commute (Matrix.diagonal u) A) {i j : ι} (hij : u i ≠ u j) : A i j = 0 := by
  have he := congrArg (fun M : Matrix ι ι ℂ => M i j) h.eq
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  exact (mul_eq_zero.mp (show (u i - u j) * A i j = 0 by linear_combination he)).resolve_left
    (sub_ne_zero.mpr hij)

/-- The quadratic form evaluated in the state with sector coefficients `v`. -/
noncomputable def expectation (v : EuclideanSpace ℂ ι) (A : Matrix ι ι ℂ) : ℂ :=
  inner ℂ v (A.toEuclideanLin v)

/-- The weights in the one-point average are the squared moduli of the coefficients. -/
theorem expectation_eq_sum (v : EuclideanSpace ℂ ι) (a : ι → ℂ) :
    expectation v (Matrix.diagonal a) = ∑ i, (Complex.normSq (v i) : ℂ) * a i := by
  rw [expectation, EuclideanSpace.inner_eq_star_dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Matrix.diagonal a *ᵥ v.ofLp) i * star (v i) = _
  rw [Matrix.mulVec_diagonal, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  ring

/-- Inserting the coordinate resolution leaves only products within the same sector. -/
theorem product_expectation_eq_sum (v : EuclideanSpace ℂ ι) (a b : ι → ℂ) :
    expectation v (Matrix.diagonal a * Matrix.diagonal b) =
      ∑ i, (Complex.normSq (v i) : ℂ) * (a i * b i) := by
  rw [Matrix.diagonal_mul_diagonal, expectation_eq_sum]

/-- For a specified pair the obstruction is the weighted covariance, linear in each
observable. Centering the first observable suffices. -/
theorem factorizes_iff_centered_sum_zero (v : EuclideanSpace ℂ ι) (a b : ι → ℂ) :
    expectation v (Matrix.diagonal a * Matrix.diagonal b) =
        expectation v (Matrix.diagonal a) * expectation v (Matrix.diagonal b) ↔
      ∑ i, (Complex.normSq (v i) : ℂ) * (a i - expectation v (Matrix.diagonal a)) * b i = 0 := by
  let m := expectation v (Matrix.diagonal a)
  change _ = m * _ ↔ ∑ i, (Complex.normSq (v i) : ℂ) * (a i - m) * b i = 0
  rw [product_expectation_eq_sum, expectation_eq_sum v b, ← sub_eq_zero, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Iff.of_eq
  apply congrArg (· = 0)
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A fixed diagonal observable factorizes against every diagonal test exactly when its
sector values agree with its mean on the support. Coordinate projections suffice as tests. -/
theorem factorizes_against_all_iff (v : EuclideanSpace ℂ ι) (a : ι → ℂ) :
    (∀ b : ι → ℂ, expectation v (Matrix.diagonal a * Matrix.diagonal b) =
      expectation v (Matrix.diagonal a) * expectation v (Matrix.diagonal b)) ↔
    ∀ i, Complex.normSq (v i) ≠ 0 → a i = expectation v (Matrix.diagonal a) := by
  simp only [factorizes_iff_centered_sum_zero]
  constructor
  · intro h i hi
    have test := h (fun j => if j = i then 1 else 0)
    simp [mul_ite] at test
    exact sub_eq_zero.mp (test.resolve_left (by simpa using hi))
  · intro h b
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : Complex.normSq (v i) = 0
    · simp [hi]
    · simp [h i hi]

/-- For normalized coefficients, factorization for the full diagonal algebra is
equivalent to unit weight on a single sector. -/
theorem factorizes_all_iff (v : EuclideanSpace ℂ ι)
    (hn : ∑ i, Complex.normSq (v i) = 1) :
    (∀ a b : ι → ℂ, expectation v (Matrix.diagonal a * Matrix.diagonal b) =
      expectation v (Matrix.diagonal a) * expectation v (Matrix.diagonal b)) ↔
    ∃ j, Complex.normSq (v j) = 1 ∧ ∀ i, i ≠ j → Complex.normSq (v i) = 0 := by
  simp only [factorizes_against_all_iff]
  constructor
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, Complex.normSq (v j) ≠ 0 := by
      by_contra! hz
      simp [hz] at hn
    let a : ι → ℂ := fun i => if i = j then 1 else 0
    have hj' := h a j hj
    have hz : ∀ i, i ≠ j → Complex.normSq (v i) = 0 := by
      intro i hij
      by_contra hi
      have he := (h a i hi).trans hj'.symm
      simp [a, hij] at he
    exact ⟨j, (Finset.sum_eq_single j (fun i _ hij => hz i hij) (by simp)).symm.trans hn, hz⟩
  · rintro ⟨j, hj, hz⟩ a i hi
    have hij : i = j := by
      by_contra h
      exact hi (hz i h)
    subst i
    rw [expectation_eq_sum, Finset.sum_eq_single j]
    · simp [hj]
    · intro k _ hkj
      simp [hz k hkj]
    · simp

/-- The factorization defect for the two equal weights of EQ-29 through EQ-31. -/
theorem equal_pair_defect (v : EuclideanSpace ℂ (Fin 2)) (a b : Fin 2 → ℂ)
    (hw : ∀ i, Complex.normSq (v i) = 1 / 2) :
    expectation v (Matrix.diagonal a * Matrix.diagonal b) -
      expectation v (Matrix.diagonal a) * expectation v (Matrix.diagonal b) =
      (a 0 - a 1) * (b 0 - b 1) / 4 := by
  simp only [product_expectation_eq_sum, expectation_eq_sum, hw, Fin.sum_univ_two]
  push_cast
  ring

/-- Finite-sector algebraic test associated with Benabou:2025viy#EQ-30. -/
def factorization_provenance : ProvenanceRecord where
  registryId := "Benabou:2025viy#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.T001_229.factorizes_all_iff"
  kind := .equation
  source := { inspireKey := "Benabou:2025viy", arxivEprint := "2510.18951v1",
              file := "main.tex", lineStart := 1064, lineEnd := 1072, latexLabel := some "eq:D4" }
  assumptions := ["Benabou:2025viy#ASSUMP-17", "Benabou:2025viy#ASSUMP-19"]
  validityLimits := ["Benabou:2025viy#LIMIT-08"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.T001_229
