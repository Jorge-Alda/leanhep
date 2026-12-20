import LeanHEP.Topics.StrongCP.Extensions.T001_88

/-! # Review R001-88: a nontrivial instance of the two-insertion vacuum limit

Take the equally spaced spectrum E n = n. Its Gibbs sum is finite at time 1, and its
ground level 0 is simple. Use two copies of the constant matrix with every entry 1, which
has polynomial degree 0 and bound 1. For every separation τ > 0 all hypotheses of
`twoPoint_vacuum_projection` hold, with reserve r = 1 and boundary vectors x = y = e 0.
The resulting limit is the geometric series Σₖ exp(−kτ) = (1 − exp(−τ))⁻¹. It is real
and strictly greater than one, so it is not a zero or junk value. The intermediate
propagator therefore survives the exterior limit in a nondegenerate case.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_88

noncomputable section

open Filter Topology
open scoped InnerProductSpace NNReal
open LeanHEP.Topics.StrongCP.Insertion.Gibbs

/-- Equally spaced spectrum. -/
def Elin (n : ℕ) : ℝ := n

lemma Elin_ground (n : ℕ) : Elin 0 ≤ Elin n := by
  simp [Elin]

lemma Elin_simple (n : ℕ) (h : Elin n = Elin 0) : n = 0 := by
  simpa [Elin] using h

/-- The Gibbs sum of the equally spaced spectrum is finite at time 1. -/
lemma Elin_gibbs : Summable (damp Elin 1) := by
  refine Real.summable_exp_neg_nat.congr fun n => ?_
  simp only [damp, Elin, Nat.cast_zero, sub_zero, mul_one]

/-- The constant matrix with all entries 1, of degree 0 and bound 1. -/
def ones : PolyMatrix Elin where
  entry := fun _ _ => 1
  degree := 0
  bound := 1
  nonneg := zero_le_one
  growth := by
    intro m n
    simp only [weightPoly, pow_zero, norm_one]
    norm_num

lemma exp_geom (τ : ℝ) (k : ℕ) : Real.exp (-((k : ℝ) * τ)) = Real.exp (-τ) ^ k := by
  rw [← Real.exp_natCast_mul]
  ring_nf

lemma geom_summable {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun k : ℕ => Real.exp (-((k : ℝ) * τ))) := by
  simp_rw [exp_geom]
  exact summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith)) |>.congr fun _ => rfl

/-- The weighted Gibbs condition at separation τ holds for every τ > 0. -/
lemma ones_gibbs {τ : ℝ≥0} (hτ : 0 < τ) :
    Summable (gibbsTerm (fun k => Elin k - Elin 0) τ
      (weightPoly Elin ones.degree) (weightPoly Elin ones.degree)) := by
  have hs := (geom_summable (τ := (τ : ℝ)) (by exact_mod_cast hτ)).mul_left (2 * 2)
  refine hs.congr fun k => ?_
  simp [gibbsTerm, weightPoly, ones, Elin]
  norm_num

/-- The ground-to-ground intermediate entry is the geometric series (1 − exp(−τ))⁻¹. -/
lemma ones_middle {τ : ℝ≥0} (hτ : 0 < τ) :
    middleEntry (fun k => Elin k - Elin 0) τ ones.entry ones.entry 0 0 =
      (((1 - Real.exp (-(τ : ℝ)))⁻¹ : ℝ) : ℂ) := by
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hterm : ∀ k : ℕ, middleTerm (fun k => Elin k - Elin 0) τ ones.entry ones.entry 0 0 k =
      ((Real.exp (-τ : ℝ) ^ k : ℝ) : ℂ) := by
    intro k
    simp only [middleTerm, ones, Elin, Nat.cast_zero, sub_zero, one_mul, mul_one]
    rw [exp_geom]
  unfold middleEntry
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))]

lemma limit_gt_one {τ : ℝ} (hτ : 0 < τ) : 1 < (1 - Real.exp (-τ))⁻¹ := by
  have h1 : Real.exp (-τ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 : 0 < Real.exp (-τ) := Real.exp_pos _
  rw [lt_inv_comm₀ one_pos (by linarith)]
  simpa using h0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Non-vacuity of `twoPoint_vacuum_projection`: in every Hilbert space with a basis indexed
by ℕ, the hypotheses hold for E n = n, the constant matrices, τ > 0, r = 1 and x = y = e 0.
The normalized two-insertion ratio tends to (1 − exp(−τ))⁻¹, which is strictly greater
than one. -/
theorem twoPoint_nontrivial (e : HilbertBasis ℕ ℂ H) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ F : H →L[ℂ] H,
      Represents e Elin F 1 (middleEntry (fun k => Elin k - Elin 0) τ ones.entry ones.entry) ∧
      HilbertSchmidtIn e F ∧
      Tendsto (insertionRatio e Elin Elin_ground F τ 1 (e 0) (e 0)) atTop
        (𝓝 (((1 - Real.exp (-(τ : ℝ)))⁻¹ : ℝ) : ℂ)) ∧
      1 < (1 - Real.exp (-(τ : ℝ)))⁻¹ := by
  obtain ⟨F, hF, hHS, hlim⟩ := twoPoint_vacuum_projection e Elin Elin_ground ones ones
    Elin_gibbs τ 1 (by norm_num) (ones_gibbs hτ)
  have h0 : e 0 ≠ 0 := e.orthonormal.ne_zero 0
  have hl := hlim (e 0) (e 0) Elin_simple (by simp [h0])
  rw [ones_middle hτ] at hl
  exact ⟨F, hF, hHS, hl, limit_gt_one (by exact_mod_cast hτ)⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_88
