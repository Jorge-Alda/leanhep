/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_109

/-!
# Resolvent of a finite chiral block

We study the dyad approximation in Ai:2024cnp, `cpconservation.tex` L404–430,
and Ai:2020ptm, `CPlimits.tex` L945–958, on two finite chiral spaces.
The operator has a rectangular mixing block and a mass with opposite phases
on the two chiralities. We compare its inverse with a reference kernel plus
one weighted dyad for each chosen centre. The reference kernel enters as
data. Its accuracy on the complement is a separate term in the estimate.

For a pair of opposite chirality with mixing amplitude t, the massless
eigenvalues are ±i‖t‖. At positive mass m the relative error in either
diagonal entry is ‖t‖²/(m²+‖t‖²). For a finite family of independent massless pairs,
the characteristic roots are the union of the roots of the pairs. The calculation precedes
sector weighting. Matching the reference kernel to a continuum Green
function requires further input.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_163

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

section Schur

variable {s c : Type*} [Fintype s] [Fintype c] [DecidableEq s] [DecidableEq c]

/-- Effective small block after eliminating the complement. -/
def smallSchur (A : Matrix s s ℂ) (B : Matrix s c ℂ) (C : Matrix c s ℂ)
    (F : Matrix c c ℂ) : Matrix s s ℂ := A - B * F⁻¹ * C

/-- Once the complementary block is invertible, invertibility of the full operator
is equivalent to invertibility of its Schur complement. -/
theorem isUnit_chiral_blocks_iff (A : Matrix s s ℂ) (B : Matrix s c ℂ)
    (C : Matrix c s ℂ) (F : Matrix c c ℂ) (hF : IsUnit F) :
    IsUnit (fromBlocks A B C F) ↔ IsUnit (smallSchur A B C F) := by
  let := hF.invertible
  simpa only [invOf_eq_nonsing_inv, smallSchur] using
    (isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := C) (D := F))

/-- All four propagator blocks, assuming invertibility of the complementary and effective
small operators. -/
theorem inverse_chiral_blocks (A : Matrix s s ℂ) (B : Matrix s c ℂ) (C : Matrix c s ℂ)
    (F : Matrix c c ℂ) (hF : IsUnit F) (hS : IsUnit (smallSchur A B C F)) :
    (fromBlocks A B C F)⁻¹ =
      fromBlocks (smallSchur A B C F)⁻¹
        (-((smallSchur A B C F)⁻¹ * B * F⁻¹))
        (-(F⁻¹ * C * (smallSchur A B C F)⁻¹))
        (F⁻¹ + F⁻¹ * C * (smallSchur A B C F)⁻¹ * (B * F⁻¹)) := by
  let := hF.invertible
  have hS' : IsUnit (A - B * ⅟F * C) := by
    simpa only [invOf_eq_nonsing_inv, smallSchur] using hS
  let := hS'.invertible
  let := fromBlocks₂₂Invertible A B C F
  simpa only [invOf_eq_nonsing_inv, smallSchur, Matrix.mul_assoc] using
    invOf_fromBlocks₂₂_eq A B C F

/-- For invertible complementary and Schur blocks, the complementary block error is bounded by the two propagated mixing norms
times the norm of the inverse Schur complement. -/
theorem complementary_inverse_error_le (A : Matrix s s ℂ) (B : Matrix s c ℂ)
    (C : Matrix c s ℂ) (F : Matrix c c ℂ) (hF : IsUnit F)
    (hS : IsUnit (smallSchur A B C F)) :
    ‖((fromBlocks A B C F)⁻¹).toBlocks₂₂ - F⁻¹‖ ≤
      ‖F⁻¹ * C‖ * ‖(smallSchur A B C F)⁻¹‖ * ‖B * F⁻¹‖ := by
  rw [inverse_chiral_blocks A B C F hF hS, toBlocks_fromBlocks₂₂, add_sub_cancel_left]
  exact (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

/-- With invertible complementary and Schur blocks, the selected complementary entry equals its free value precisely when the Schur
correction at that entry vanishes. An independent reference propagator must agree with
the complementary inverse at that entry. -/
theorem away_entry_eq_iff (A : Matrix s s ℂ) (B : Matrix s c ℂ) (C : Matrix c s ℂ)
    (F : Matrix c c ℂ) (hF : IsUnit F) (hS : IsUnit (smallSchur A B C F))
    (i j : c) :
    (fromBlocks A B C F)⁻¹ (.inr i) (.inr j) = F⁻¹ i j ↔
      (F⁻¹ * C * (smallSchur A B C F)⁻¹ * (B * F⁻¹)) i j = 0 := by
  rw [inverse_chiral_blocks A B C F hF hS, fromBlocks_apply₂₂, Matrix.add_apply]
  exact add_eq_left

/-- With invertible complementary and Schur blocks, exact reduction holds when either observation point has zero propagated mixing
with the small sector. -/
theorem away_entry_of_vanishing_mixing (A : Matrix s s ℂ) (B : Matrix s c ℂ)
    (C : Matrix c s ℂ) (F : Matrix c c ℂ) (hF : IsUnit F)
    (hS : IsUnit (smallSchur A B C F)) (i j : c)
    (h : (∀ k, (F⁻¹ * C) i k = 0) ∨ (∀ k, (B * F⁻¹) k j = 0)) :
    (fromBlocks A B C F)⁻¹ (.inr i) (.inr j) = F⁻¹ i j := by
  apply (away_entry_eq_iff A B C F hF hS i j).2
  rcases h with hr | hc
  · rw [Matrix.mul_assoc (F⁻¹ * C)]
    simp only [Matrix.mul_apply, hr, zero_mul, Finset.sum_const_zero]
  · simp only [Matrix.mul_apply, hc, mul_zero, Finset.sum_const_zero]

end Schur

section InverseResidual

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Right residual identity for any proposed approximation to the inverse of an invertible matrix. -/
theorem inverse_error_eq_residual (M K : Matrix n n ℂ) (hM : IsUnit M) :
    M⁻¹ - K = M⁻¹ * (1 - M * K) := by
  rw [Matrix.mul_sub, Matrix.mul_one,
    Matrix.nonsing_inv_mul_cancel_left M K (M.isUnit_iff_isUnit_det.mp hM)]

/-- A posteriori error bound for an invertible matrix in the Euclidean operator norm. -/
theorem inverse_error_le_residual (M K : Matrix n n ℂ) (hM : IsUnit M) :
    ‖M⁻¹ - K‖ ≤ ‖M⁻¹‖ * ‖1 - M * K‖ := by
  rw [inverse_error_eq_residual M K hM]
  exact Matrix.l2_opNorm_mul _ _

end InverseResidual

/-- If the perturbation of an invertible complementary block is sufficiently small,
its inverse differs from the massless inverse by the following Euclidean operator bound. -/
theorem complementary_inverse_perturbation {c : Type*} [Fintype c] [DecidableEq c]
    (D E : Matrix c c ℂ) (hD : IsUnit D) (hsmall : ‖D⁻¹‖ * ‖E‖ < 1) :
    IsUnit (D + E) ∧
      ‖(D + E)⁻¹ - D⁻¹‖ ≤ ‖D⁻¹‖ ^ 2 * ‖E‖ / (1 - ‖D⁻¹‖ * ‖E‖) := by
  let F := D + E
  have hd := D.isUnit_iff_isUnit_det.mp hD
  have hDE := Matrix.l2_opNorm_mul D⁻¹ E
  have hneg : ‖-(D⁻¹ * E)‖ < 1 := by rw [norm_neg]; exact hDE.trans_lt hsmall
  have hu : IsUnit (1 + D⁻¹ * E) := by
    simpa only [sub_neg_eq_add] using IsUnit.one_sub_of_norm_lt_one hneg
  have hF : IsUnit F := by
    simpa only [F, Matrix.mul_add, Matrix.mul_one, D.mul_nonsing_inv_cancel_left E hd]
      using hD.mul hu
  refine ⟨hF, ?_⟩
  have hf := F.isUnit_iff_isUnit_det.mp hF
  have hres : D⁻¹ * E * F⁻¹ = D⁻¹ - F⁻¹ := by
    calc
      _ = D⁻¹ * (F - D) * F⁻¹ := by rw [show F - D = E by simp [F]]
      _ = _ := by rw [Matrix.mul_sub, Matrix.sub_mul, F.mul_nonsing_inv_cancel_right _ hf,
                       D.nonsing_inv_mul hd, Matrix.one_mul]
  have herr : ‖F⁻¹ - D⁻¹‖ ≤ (‖D⁻¹‖ * ‖E‖) * ‖F⁻¹‖ := by
    rw [norm_sub_rev, ← hres]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hDE (norm_nonneg _))
  have hsum : ‖F⁻¹‖ ≤ ‖F⁻¹ - D⁻¹‖ + ‖D⁻¹‖ := by
    simpa only [sub_add_cancel] using norm_add_le (F⁻¹ - D⁻¹) D⁻¹
  change ‖F⁻¹ - D⁻¹‖ ≤ _
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  nlinarith only [herr.trans (mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (norm_nonneg D⁻¹) (norm_nonneg E)))]

section Coercive

open Matrix T001_109
open scoped ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator

variable {a b : ℕ}

theorem block_mass_gram (W : Matrix (Fin a) (Fin b) ℂ) (m α : ℝ) :
    (block W (mass m α))ᴴ * block W (mass m α) =
      (m : ℂ)^2 • 1 + (block W 0)ᴴ * block W 0 := by
  let z := mass m α
  have hz : z * conj z = (m : ℂ)^2 := mass_sq m α
  have hz' : conj z * z = (m : ℂ)^2 := (mul_comm ..).trans hz
  change (block W z)ᴴ * block W z = _
  rw [← fromBlocks_one (l := Fin a) (m := Fin b), fromBlocks_smul]
  simp [block, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, hz, hz', add_comm]

/-- For nonzero real mass and every mass phase, the inverse has Euclidean operator norm at most the reciprocal mass magnitude. -/
theorem norm_block_mass_inv_le (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    ‖(block W (mass m α))⁻¹‖ ≤ 1 / |m| := by
  let B := block W (mass m α)
  let U := B⁻¹
  have hBU : B * U = 1 := mul_nonsing_inv B (isUnit_iff_ne_zero.mpr (det_mass_ne W hm α))
  have hg : (m : ℂ)^2 • (1 : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ) ≤ Bᴴ * B := by
    rw [show Bᴴ * B = _ from block_mass_gram W m α]
    exact le_add_of_nonneg_right (posSemidef_conjTranspose_mul_self _).nonneg
  have hcon := star_left_conjugate_le_conjugate hg U
  have hcontract : ((m : ℂ) • U)ᴴ * ((m : ℂ) • U) ≤ 1 := by
    calc
      _ = star U * ((m : ℂ)^2 • 1) * U := by
        simp only [star_eq_conjTranspose, conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one, sq]
      _ ≤ star U * (Bᴴ * B) * U := hcon
      _ = (B * U)ᴴ * (B * U) := by simp [star_eq_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hBU]; simp
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_conjTranspose_mul_self _).nonneg).mpr hcontract
  rw [l2_opNorm_conjTranspose_mul_self, norm_smul, Complex.norm_real, Real.norm_eq_abs] at hn
  apply (le_div_iff₀ (abs_pos.mpr hm)).mpr
  change ‖U‖ * |m| ≤ 1
  nlinarith [mul_self_nonneg (|m| * ‖U‖ - 1)]

end Coercive

section Frame
variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- Orthogonal projection onto independent columns, written using their Gram matrix.
If the Gram determinant is a unit, this matrix fixes each column of U. -/
def centreProjection (U : Matrix n k ℂ) : Matrix n n ℂ :=
  U * (Uᴴ * U)⁻¹ * Uᴴ

omit [DecidableEq n] in
theorem centreProjection_hermitian (U : Matrix n k ℂ) :
    (centreProjection U).IsHermitian := by
  simp [centreProjection, Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]

omit [DecidableEq n] in
theorem centreProjection_fixes (U : Matrix n k ℂ) (hG : IsUnit (Uᴴ * U).det) :
    centreProjection U * U = U := by
  simp [centreProjection, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG]

omit [DecidableEq n] in
theorem centreProjection_idempotent (U : Matrix n k ℂ) (hG : IsUnit (Uᴴ * U).det) :
    centreProjection U * centreProjection U = centreProjection U := by
  conv_lhs => rhs; unfold centreProjection
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, centreProjection_fixes U hG]
  rfl

/-- For a nonsingular Gram matrix the following estimate bounds the frame defect.
For unit columns, the off-diagonal entries of the Gram matrix are the pairwise
overlaps. The norm of the inverse Gram matrix enters the upper bound. -/
theorem frameDefect_le (U : Matrix n k ℂ) (hG : IsUnit (Uᴴ * U).det) :
    ‖centreProjection U - U * Uᴴ‖ ≤
      ‖U‖ * ‖(Uᴴ * U)⁻¹‖ * ‖1 - Uᴴ * U‖ * ‖U‖ := by
  let G := Uᴴ * U
  have hid : centreProjection U - U * Uᴴ = U * G⁻¹ * (1 - G) * Uᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_right G U hG,
      Matrix.sub_mul]
    rfl
  rw [hid]
  calc
    _ ≤ ‖U * G⁻¹ * (1 - G)‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖U * G⁻¹‖ * ‖1 - G‖) * ‖U‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
      exact Matrix.l2_opNorm_mul _ _
    _ ≤ _ := by
      gcongr
      exact Matrix.l2_opNorm_mul _ _

/-- For invertible M and columns satisfying M U R = U + V R, the inverse norm times the sum
of the three residual terms bounds the inverse error. When P projects onto the centre space, these terms measure the
background residual, the frame defect and the failure of the columns to be exact modes. -/
theorem dyadError_le (M S₀ P : Matrix n n ℂ) (U V : Matrix n k ℂ)
    (R : Matrix k k ℂ) (hM : IsUnit M.det) (hcols : M * U * R = U + V * R) :
    ‖M⁻¹ - (S₀ + U * R * Uᴴ)‖ ≤ ‖M⁻¹‖ *
      (‖1 - M * S₀ - P‖ + ‖P - U * Uᴴ‖ + ‖V‖ * ‖R‖ * ‖U‖) := by
  have hmass : M * (U * R * Uᴴ) = U * Uᴴ + V * R * Uᴴ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcols, Matrix.add_mul]
  have hr : 1 - M * (S₀ + U * R * Uᴴ) =
      (1 - M * S₀ - P) + (P - U * Uᴴ) - V * R * Uᴴ := by
    rw [Matrix.mul_add, hmass]
    abel
  apply (inverse_error_le_residual M _ (M.isUnit_iff_isUnit_det.mpr hM)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [hr]
  calc
    _ ≤ ‖(1 - M * S₀ - P) + (P - U * Uᴴ)‖ + ‖V * R * Uᴴ‖ := norm_sub_le _ _
    _ ≤ _ := by
      apply add_le_add (norm_add_le _ _)
      calc
        _ ≤ ‖V * R‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ _ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          gcongr
          exact Matrix.l2_opNorm_mul _ _

omit [Fintype n] [DecidableEq n] in
/-- Entry of a weighted dyad sum on a finite set of centres. -/
theorem weightedDyads_apply (U : Matrix n k ℂ) (r : k → ℂ) (x y : n) :
    (U * diagonal r * Uᴴ) x y = ∑ j, U x j * r j * conj (U y j) := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal]

omit [Fintype n] [DecidableEq n] in
theorem weightedDyads_vanish (U : Matrix n k ℂ) (r : k → ℂ) (x y : n)
    (hxy : ∀ j, U x j = 0 ∨ U y j = 0) :
    (U * diagonal r * Uᴴ) x y = 0 := by
  rw [weightedDyads_apply]
  apply Finset.sum_eq_zero
  intro j _
  rcases hxy j with hx | hy <;> simp [*]

end Frame

section ChiralFrame

open LeanHEP.Topics.StrongCP.Extensions.T001_109

variable {a b : ℕ} {l r : Type*} [Fintype l] [Fintype r] [DecidableEq l] [DecidableEq r]

theorem massless_chiral_structure (W : Matrix (Fin a) (Fin b) ℂ) :
    (block W 0)ᴴ = -(block W 0) ∧
      grading a b * block W 0 + block W 0 * grading a b = 0 := by
  constructor
  · simp [block, fromBlocks_conjTranspose, fromBlocks_neg]
  · simpa [axial] using grading_anticommutator W 0

/-- Columns of negative chirality are supported in the first summand. -/
def chiralFrame (L : Matrix (Fin a) l ℂ) (R : Matrix (Fin b) r ℂ) :
    Matrix (Fin a ⊕ Fin b) (l ⊕ r) ℂ := fromBlocks L 0 0 R

/-- Reciprocal mass on each chirality, in the convention of T001-109. -/
def inverseWeights (z : ℂ) : Matrix (l ⊕ r) (l ⊕ r) ℂ :=
  fromBlocks ((conj z)⁻¹ • (1 : Matrix l l ℂ)) 0 0 (z⁻¹ • (1 : Matrix r r ℂ))

omit [Fintype l] [Fintype r] in
theorem inverseWeights_diagonal (z : ℂ) :
    inverseWeights (l := l) (r := r) z =
      diagonal (Sum.elim (fun _ => (conj z)⁻¹) (fun _ => z⁻¹)) := by
  simp only [inverseWeights, Matrix.smul_one_eq_diagonal, Matrix.fromBlocks_diagonal]

omit [Fintype l] [Fintype r] in
/-- At nonzero real mass and fixed mass phase the first (left) and second (right) summands carry
opposite inverse phases. These weights are evaluated before any sector sum. -/
theorem inverseWeights_phases {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    IsUnit (mass m α) ∧ inverseWeights (l := l) (r := r) (mass m α) =
      diagonal (Sum.elim (fun _ => Complex.exp ((α : ℂ) * Complex.I) / m)
        (fun _ => Complex.exp (-((α : ℂ) * Complex.I)) / m)) := by
  refine ⟨isUnit_iff_ne_zero.mpr (mass_ne hm α), ?_⟩
  rw [inverseWeights_diagonal]
  congr 1
  funext j
  rcases j with j | j <;>
    simp [mass, ← Complex.exp_conj, Complex.exp_neg, div_eq_mul_inv, mul_comm]

theorem norm_inverseWeights_le {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    ‖inverseWeights (l := l) (r := r) (mass m α)‖ ≤ 1 / |m| := by
  rw [inverseWeights_diagonal, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (one_div_pos.mpr (abs_pos.mpr hm)).le).2
  rintro (j | j) <;> simp [mass, norm_inv, Complex.norm_exp_ofReal_mul_I, one_div]

theorem chiralFrame_residual (W : Matrix (Fin a) (Fin b) ℂ) (z : ℂ) (hz : z ≠ 0)
    (L : Matrix (Fin a) l ℂ) (R : Matrix (Fin b) r ℂ) :
    block W z * chiralFrame L R * inverseWeights (l := l) (r := r) z =
      chiralFrame L R + (block W 0 * chiralFrame L R) * inverseWeights (l := l) (r := r) z := by
  have hc : conj z ≠ 0 := by simpa using hz
  simp [block, chiralFrame, inverseWeights, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hz, hc]

/-- Finite chiral analogue of the dilute sum for nonzero real mass, a nonsingular
centre Gram matrix and an arbitrary background kernel.
The splitting term measures the action of the massless operator on the chosen
columns. The Gram and background terms can be tested independently. -/
theorem chiral_dyad_error (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) (α : ℝ)
    (L : Matrix (Fin a) l ℂ) (R : Matrix (Fin b) r ℂ)
    (S₀ : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ)
    (hG : IsUnit ((chiralFrame L R)ᴴ * chiralFrame L R).det) :
    let U := chiralFrame L R
    let G := Uᴴ * U
    let M := block W (mass m α)
    ‖M⁻¹ - (S₀ + U * inverseWeights (l := l) (r := r) (mass m α) * Uᴴ)‖ ≤
      (1 / |m|) * (‖1 - M * S₀ - centreProjection U‖ +
        ‖U‖ * ‖G⁻¹‖ * ‖1 - G‖ * ‖U‖ + ‖block W 0 * U‖ * (1 / |m|) * ‖U‖) := by
  dsimp only
  apply (dyadError_le _ _ _ _ _ _ (isUnit_iff_ne_zero.mpr (det_mass_ne W hm α))
    (chiralFrame_residual W _ (mass_ne hm α) L R)).trans
  gcongr
  · exact norm_block_mass_inv_le W hm α
  · exact frameDefect_le _ hG
  · exact norm_inverseWeights_le hm α

/-- At nonzero mass, with orthonormal exact zero modes and an exact complementary inverse, the sum is exact. -/
theorem exact_chiral_dyads (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) (α : ℝ)
    (L : Matrix (Fin a) l ℂ) (R : Matrix (Fin b) r ℂ)
    (S₀ : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ)
    (horth : (chiralFrame L R)ᴴ * chiralFrame L R = 1)
    (hzero : block W 0 * chiralFrame L R = 0)
    (hcomp : block W (mass m α) * S₀ = 1 - chiralFrame L R * (chiralFrame L R)ᴴ) :
    (block W (mass m α))⁻¹ =
      S₀ + chiralFrame L R * inverseWeights (l := l) (r := r) (mass m α) * (chiralFrame L R)ᴴ := by
  have hG : IsUnit ((chiralFrame L R)ᴴ * chiralFrame L R).det := by simp [horth]
  have h := chiral_dyad_error W hm α L R S₀ hG
  dsimp only at h
  simp [centreProjection, hcomp, horth, hzero] at h
  exact sub_eq_zero.mp h

/-- At nonzero mass with orthonormal exact zero modes and an exact complementary inverse,
the entry reduces to the background. Each centre may vanish
at either endpoint, independently of the other centres. -/
theorem exact_chiral_entry_away (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) (α : ℝ)
    (L : Matrix (Fin a) l ℂ) (R : Matrix (Fin b) r ℂ)
    (S₀ : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ)
    (horth : (chiralFrame L R)ᴴ * chiralFrame L R = 1)
    (hzero : block W 0 * chiralFrame L R = 0)
    (hcomp : block W (mass m α) * S₀ = 1 - chiralFrame L R * (chiralFrame L R)ᴴ)
    (x y : Fin a ⊕ Fin b)
    (hxy : ∀ j, chiralFrame L R x j = 0 ∨ chiralFrame L R y j = 0) :
    (block W (mass m α))⁻¹ x y = S₀ x y := by
  rw [exact_chiral_dyads W hm α L R S₀ horth hzero hcomp, inverseWeights_diagonal,
    Matrix.add_apply, weightedDyads_vanish _ _ x y hxy, add_zero]

end ChiralFrame

section Pair

/-- The positive chirality mass phase. Replacing `a` by `-a` gives the other phase. -/
def pairPhase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

theorem pairPhase_cancel (a : ℝ) : pairPhase a * pairPhase (-a) = 1 := by
  simp [pairPhase, ← Complex.exp_add]

theorem pairPhase_norm (a : ℝ) : ‖pairPhase a‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I a

/-- Massive operator on a pair of opposite chirality centres, with mixing amplitude `t`. -/
def splitPair (m a : ℝ) (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(m : ℂ) * pairPhase a, t; -conj t, (m : ℂ) * pairPhase (-a)]

/-- Squared mass plus squared splitting. -/
def pairDen (m : ℝ) (t : ℂ) : ℝ := m ^ 2 + ‖t‖ ^ 2

theorem splitPair_det (m a : ℝ) (t : ℂ) : (splitPair m a t).det = (pairDen m t : ℂ) := by
  rw [Matrix.det_fin_two]
  change ((m : ℂ) * pairPhase a) * (m * pairPhase (-a)) - t * (-conj t) = _
  calc
    _ = (m : ℂ) ^ 2 * (pairPhase a * pairPhase (-a)) + t * conj t := by ring
    _ = _ := by simp [pairPhase_cancel, Complex.mul_conj', pairDen]

/-- The exact inverse on the split subspace. At the singular origin this is Lean's total inverse. -/
theorem splitPair_inv (m a : ℝ) (t : ℂ) :
    (splitPair m a t)⁻¹ = (pairDen m t : ℂ)⁻¹ •
      !![(m : ℂ) * pairPhase (-a), -t; conj t, (m : ℂ) * pairPhase a] := by
  rw [Matrix.inv_def, splitPair_det, Ring.inverse_eq_inv]
  simp [splitPair]

theorem pairDen_pos {m : ℝ} {t : ℂ} (h : m ≠ 0 ∨ t ≠ 0) : 0 < pairDen m t := by
  rcases h with hm | ht
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hm) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr ht))

theorem splitPair_mul_inv {m : ℝ} (a : ℝ) {t : ℂ} (h : m ≠ 0 ∨ t ≠ 0) :
    splitPair m a t * (splitPair m a t)⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  rw [splitPair_det, isUnit_iff_ne_zero, Complex.ofReal_ne_zero]
  exact (pairDen_pos h).ne'

/-- For positive mass this is the relative loss in either diagonal entry with respect
to the corresponding unsplit dyad. -/
def pairDiagDefect (m : ℝ) (t : ℂ) : ℝ := ‖t‖ ^ 2 / pairDen m t

/-- Mass-normalized norm of a mixed inverse entry for positive mass. -/
def pairMixSize (m : ℝ) (t : ℂ) : ℝ := m * ‖t‖ / pairDen m t

theorem pairPhase_defect_norm {m : ℝ} {t : ℂ} (h : 0 < pairDen m t) (b : ℝ) :
    ‖(m : ℂ) * ((pairDen m t : ℂ)⁻¹ * (m * pairPhase b)) - pairPhase b‖ =
      pairDiagDefect m t := by
  have hc : (pairDen m t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  have he : (m : ℂ) * ((pairDen m t : ℂ)⁻¹ * (m * pairPhase b)) - pairPhase b =
      -(pairDiagDefect m t : ℂ) * pairPhase b := by
    unfold pairDiagDefect
    push_cast
    field_simp [hc]
    simp [pairDen]
  rw [he, norm_mul, norm_neg, pairPhase_norm, mul_one, Complex.norm_of_nonneg]
  exact div_nonneg (sq_nonneg _) h.le

theorem splitPair_diag_defects {m : ℝ} (a : ℝ) {t : ℂ} (hm : 0 < m) :
    ‖(m : ℂ) * (splitPair m a t)⁻¹ 0 0 - pairPhase (-a)‖ = pairDiagDefect m t ∧
    ‖(m : ℂ) * (splitPair m a t)⁻¹ 1 1 - pairPhase a‖ = pairDiagDefect m t := by
  rw [splitPair_inv]
  exact ⟨pairPhase_defect_norm (pairDen_pos (.inl hm.ne')) (-a),
    pairPhase_defect_norm (pairDen_pos (.inl hm.ne')) a⟩

theorem splitPair_mixed_sizes {m : ℝ} (a : ℝ) {t : ℂ} (hm : 0 < m) :
    m * ‖(splitPair m a t)⁻¹ 0 1‖ = pairMixSize m t ∧
    m * ‖(splitPair m a t)⁻¹ 1 0‖ = pairMixSize m t := by
  rw [splitPair_inv]
  change m * ‖(pairDen m t : ℂ)⁻¹ * -t‖ = _ ∧ m * ‖(pairDen m t : ℂ)⁻¹ * conj t‖ = _
  have hd : 0 ≤ pairDen m t := (pairDen_pos (.inl hm.ne')).le
  simp [hd, pairMixSize, div_eq_mul_inv, mul_comm, mul_assoc]

/-- For positive mass and ε ≥ 0, if the splitting is at most ε times the mass, the relative diagonal error is at most
ε² and the mixed entries, measured in units of 1/m, are at most ε. -/
theorem splitPair_small_splitting {m ε : ℝ} {t : ℂ} (hm : 0 < m) (hε : 0 ≤ ε)
    (ht : ‖t‖ ≤ ε * m) :
    pairDiagDefect m t ≤ ε ^ 2 ∧ pairMixSize m t ≤ ε := by
  have hd := pairDen_pos (t := t) (.inl hm.ne')
  have hs := mul_self_le_mul_self (norm_nonneg t) ht
  constructor
  · apply (div_le_iff₀ hd).mpr
    unfold pairDen
    nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg ‖t‖)]
  · apply (div_le_iff₀ hd).mpr
    unfold pairDen
    nlinarith [mul_le_mul_of_nonneg_left ht hm.le, mul_nonneg hε (sq_nonneg ‖t‖)]

/-- For positive mass, if the splitting reaches or exceeds the mass, the relative diagonal loss is at least one half.
At this threshold and beyond, each mixed entry is at least as large as a diagonal entry. -/
theorem splitPair_large_splitting {m : ℝ} (a : ℝ) {t : ℂ} (hm : 0 < m) (ht : m ≤ ‖t‖) :
    1 / 2 ≤ pairDiagDefect m t ∧ ‖(splitPair m a t)⁻¹ 0 0‖ ≤ ‖(splitPair m a t)⁻¹ 0 1‖ := by
  have hd := pairDen_pos (t := t) (.inl hm.ne')
  constructor
  · apply (le_div_iff₀ hd).mpr
    unfold pairDen
    nlinarith [mul_self_le_mul_self hm.le ht]
  · rw [splitPair_inv]
    change ‖(pairDen m t : ℂ)⁻¹ * ((m : ℂ) * pairPhase (-a))‖ ≤ ‖(pairDen m t : ℂ)⁻¹ * -t‖
    simp only [norm_mul, norm_neg, pairPhase_norm, mul_one, Complex.norm_of_nonneg hm.le]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem splitPair_no_splitting {m : ℝ} (a : ℝ) (hm : m ≠ 0) :
    (splitPair m a 0)⁻¹ =
      !![pairPhase (-a) / m, 0; 0, pairPhase a / m] := by
  rw [splitPair_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairDen, pow_two, hm, div_eq_mul_inv, mul_assoc,
    mul_comm, mul_left_comm]

theorem splitPair_massless (a : ℝ) (t : ℂ) :
    (splitPair 0 a t)⁻¹ =
      ((‖t‖ : ℂ) ^ 2)⁻¹ • !![0, -t; conj t, 0] := by
  simp [splitPair_inv, pairDen]

/-- The massless part has vanishing diagonal and is anti-Hermitian. -/
theorem splitPair_massless_structure (a : ℝ) (t : ℂ) :
    (splitPair 0 a t) 0 0 = 0 ∧ (splitPair 0 a t) 1 1 = 0 ∧
      (splitPair 0 a t)ᴴ = -(splitPair 0 a t) := by
  refine ⟨by simp [splitPair], by simp [splitPair], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [splitPair, Matrix.conjTranspose_apply]

/-- The characteristic determinant of the massless pair. Its roots are ±i‖t‖, coinciding at zero splitting. -/
theorem splitPair_massless_char_det (a : ℝ) (t z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - splitPair 0 a t).det = z ^ 2 + (‖t‖ : ℂ) ^ 2 := by
  simp [Matrix.det_fin_two, splitPair, Complex.mul_conj', pow_two]

theorem splitPair_massless_spectral_roots (a : ℝ) (t z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - splitPair 0 a t).det = 0 ↔
      z = Complex.I * ‖t‖ ∨ z = -(Complex.I * ‖t‖) := by
  rw [splitPair_massless_char_det]
  have h : z ^ 2 + (‖t‖ : ℂ) ^ 2 = (z - Complex.I * ‖t‖) * (z + Complex.I * ‖t‖) := by
    linear_combination (‖t‖ : ℂ) ^ 2 * Complex.I_sq
  rw [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

end Pair

/-- At the joint origin the total matrix inverse has no resolvent interpretation. -/
theorem splitPair_zero_singular (a : ℝ) : ¬ IsUnit (splitPair 0 a 0) := by
  rw [Matrix.isUnit_iff_isUnit_det, splitPair_det]
  simp [pairDen]

section FinitePairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A finite family of independent pairs, indexed by chirality and pair label. -/
def splitFamily (m a : ℝ) (t : ι → ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.blockDiagonal fun j => splitPair m a (t j)

/-- Inverting each independent pair gives a right inverse throughout the massive regime. -/
theorem splitFamily_mul_inv {m : ℝ} (a : ℝ) (t : ι → ℂ) (hm : m ≠ 0) :
    splitFamily m a t * Matrix.blockDiagonal (fun j => (splitPair m a (t j))⁻¹) = 1 := by
  unfold splitFamily
  rw [← Matrix.blockDiagonal_mul]
  have blocks : (fun j => splitPair m a (t j) * (splitPair m a (t j))⁻¹) =
      (1 : ι → Matrix (Fin 2) (Fin 2) ℂ) := by
    funext j
    exact splitPair_mul_inv a (.inl hm)
  rw [blocks, Matrix.blockDiagonal_one]

theorem splitFamily_inv {m : ℝ} (a : ℝ) (t : ι → ℂ) (hm : m ≠ 0) :
    (splitFamily m a t)⁻¹ = Matrix.blockDiagonal (fun j => (splitPair m a (t j))⁻¹) :=
  Matrix.inv_eq_right_inv (splitFamily_mul_inv a t hm)

/-- The roots of the massless characteristic determinant are the roots of its individual pairs. -/
theorem splitFamily_massless_spectral_roots (a : ℝ) (t : ι → ℂ) (z : ℂ) :
    (z • (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) - splitFamily 0 a t).det = 0 ↔
      ∃ j, z = Complex.I * ‖t j‖ ∨ z = -(Complex.I * ‖t j‖) := by
  have shift : z • (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) - splitFamily 0 a t =
      Matrix.blockDiagonal (fun j => z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        splitPair 0 a (t j)) := by
    change _ = Matrix.blockDiagonal (z • (1 : ι → Matrix (Fin 2) (Fin 2) ℂ) -
      fun j => splitPair 0 a (t j))
    rw [Matrix.blockDiagonal_sub, Matrix.blockDiagonal_smul, Matrix.blockDiagonal_one]
    rfl
  simp only [shift, Matrix.det_blockDiagonal, Finset.prod_eq_zero_iff, Finset.mem_univ,
    true_and, splitPair_massless_spectral_roots]

end FinitePairs

def provenance_Ai_2024cnp_EQ_03 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_163.exact_chiral_dyads"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 410
    lineEnd := 415
  }
  validityLimits := ["Ai:2024cnp#LIMIT-02"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def provenance_Ai_2024cnp_EQ_04 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_163.chiral_dyad_error"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 419
    lineEnd := 422
    latexLabel := some "Greens:functions"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-01"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def provenance_Ai_2024cnp_EQ_05 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_163.exact_chiral_entry_away"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 424
    lineEnd := 427
    latexLabel := some "S0inst"
  }
  validityLimits := ["Ai:2024cnp#LIMIT-01"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def provenance_Ai_2024cnp_CLAIM_02 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_163.inverseWeights_phases"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 428
    lineEnd := 428
  }
  assumptions := ["Ai:2024cnp#ASSUMP-01"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def provenance_Ai_2020ptm_EQ_01 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_163.chiral_dyad_error"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 953
    lineEnd := 956
    latexLabel := some "eq:proptotal"
  }
  validityLimits := ["Ai:2020ptm#LIMIT-01"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_163
