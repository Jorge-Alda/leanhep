import LeanHEP.Common.Provenance
import Mathlib

/-!
# Finite chiral blocks

Ai:2020ptm, CPlimits.tex L719–755, 959–973, 1375–1381 and 1772–1790.
Here the two spaces are finite and the grading is negative on the first.
There is no index theorem or time continuation in this model.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
-/

open Matrix LeanHEP
open scoped ComplexOrder ComplexConjugate

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_109

variable {a b : ℕ}

def block (W : Matrix (Fin a) (Fin b) ℂ) (z : ℂ) :=
  Matrix.fromBlocks ((conj z) • (1 : Matrix (Fin a) (Fin a) ℂ)) W
    (-Wᴴ) (z • (1 : Matrix (Fin b) (Fin b) ℂ))

def mass (m α : ℝ) : ℂ := m * Complex.exp (α * Complex.I)

def gram (W : Matrix (Fin a) (Fin b) ℂ) (m : ℝ) :=
  ((m : ℂ)^2 • (1 : Matrix (Fin a) (Fin a) ℂ)) + W * Wᴴ

theorem gram_pos (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) :
    0 < (gram W m).det := by
  have hp : (0 : ℂ) < (m : ℂ)^2 := by exact_mod_cast sq_pos_of_ne_zero hm
  exact PosDef.det_pos ((PosDef.one.smul hp).add_posSemidef (posSemidef_self_mul_conjTranspose W))

theorem det_clear (W : Matrix (Fin a) (Fin b) ℂ) (z : ℂ) :
    (block W z).det * z^a =
      ((z * conj z) • (1 : Matrix (Fin a) (Fin a) ℂ) + W * Wᴴ).det * z^b := by
  let B := fromBlocks (z • (1 : Matrix (Fin a) (Fin a) ℂ)) (0 : Matrix (Fin a) (Fin b) ℂ)
    Wᴴ (1 : Matrix (Fin b) (Fin b) ℂ)
  have he := (det_mul (block W z) B).symm
  unfold block B at he
  rw [fromBlocks_multiply, det_fromBlocks_zero₁₂] at he
  simpa [block, Matrix.mul_smul, Matrix.smul_mul, smul_smul, det_smul, det_fromBlocks_zero₂₁,
    mul_comm (conj z) z] using he

theorem mass_ne {m : ℝ} (hm : m ≠ 0) (α : ℝ) : mass m α ≠ 0 :=
  mul_ne_zero (by exact_mod_cast hm) (Complex.exp_ne_zero _)

theorem mass_sq (m α : ℝ) : mass m α * conj (mass m α) = (m : ℂ)^2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [mass, Complex.norm_exp_ofReal_mul_I, sq_abs]

/-- At fixed nonzero m the whole angular dependence is a single character. -/
theorem det_mass (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    (block W (mass m α)).det =
      ((gram W m).det * ((m : ℂ)^b / (m : ℂ)^a)) *
        Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a)) := by
  have h := det_clear W (mass m α)
  rw [mass_sq] at h
  rw [← eq_div_iff (pow_ne_zero a (mass_ne hm α))] at h
  rw [h, mul_sub, Complex.exp_sub, mul_comm _ (b : ℂ), mul_comm _ (a : ℂ),
    Complex.exp_natCast_mul, Complex.exp_natCast_mul]
  simp only [gram, mass, mul_pow, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

theorem det_mass_ne (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    (block W (mass m α)).det ≠ 0 := by
  rw [det_mass W hm]
  exact mul_ne_zero (mul_ne_zero (gram_pos W hm).ne'
    (div_ne_zero (pow_ne_zero _ (by exact_mod_cast hm)) (pow_ne_zero _ (by exact_mod_cast hm))))
      (Complex.exp_ne_zero _)

theorem det_minus (W : Matrix (Fin a) (Fin b) ℂ) (z : ℂ) :
    (-(block W z)).det = (-1 : ℂ)^(a+b) * (block W z).det := by simp [det_neg]

theorem det_swap (W : Matrix (Fin a) (Fin b) ℂ) (z : ℂ) :
    (block Wᴴ z).det = conj (block W z).det := by
  rw [← Complex.star_def, ← det_conjTranspose, ← det_submatrix_equiv_self (Equiv.sumComm (Fin b) (Fin a))]
  simp [block, fromBlocks_conjTranspose, Equiv.sumComm_apply]

theorem real_mass_pos (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : 0 < m) :
    0 < (block W m).det := by
  have h := det_mass W hm.ne' 0
  simp [mass] at h
  rw [h]
  have hp : (0 : ℂ) < m := by exact_mod_cast hm
  exact mul_pos (gram_pos W hm.ne') (div_pos (pow_pos hp _) (pow_pos hp _))

theorem det_phase (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : 0 < m) (α : ℝ) :
    (block W (mass m α)).det =
      ↑‖(block W (mass m α)).det‖ *
        Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a)) := by
  have h := det_mass W hm.ne' 0
  simp [mass] at h
  have he : ‖Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a))‖ = 1 := by
    rw [mul_right_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [det_mass W hm.ne', ← h, norm_mul, he, mul_one]
  exact congrArg (· * _) (Complex.eq_coe_norm_of_nonneg (real_mass_pos W hm).le)

theorem neg_mass (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    (block W (mass (-m) α)).det = (-1 : ℂ)^(a+b) * (block W (mass m α)).det := by
  rw [det_mass W (neg_ne_zero.mpr hm), det_mass W hm]
  simp only [gram, Complex.ofReal_neg, neg_sq, neg_eq_neg_one_mul (m : ℂ), mul_pow,
    pow_add, div_eq_mul_inv, _root_.mul_inv_rev, ← inv_pow, inv_neg, inv_one]
  ring

theorem one_plus (W : Matrix (Fin a) (Fin (a+1)) ℂ) {m : ℝ} (hm : 0 < m) (α : ℝ) :
    (-(block W (mass m α))).det =
      -Complex.exp (α * Complex.I) * ↑‖(block W (mass m α)).det‖ := by
  rw [det_minus, show a + (a + 1) = 2*a + 1 by omega, pow_succ, pow_mul]
  nth_rw 1 [det_phase W hm α]
  push_cast
  ring_nf

theorem matched (W : Matrix (Fin a) (Fin a) ℂ) {m : ℝ} (hm : 0 < m) (α : ℝ) :
    (-(block W (mass m α))).det = ↑‖(block W (mass m α)).det‖ := by
  rw [det_minus, ← two_mul, pow_mul, det_phase W hm α]
  simp

theorem angular_deriv (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    HasDerivAt (fun t => (block W (mass m t)).det)
      ((block W (mass m α)).det * (Complex.I * ((b : ℂ) - a))) α := by
  simp_rw [det_mass W hm]
  have hd := ((((hasDerivAt_id' α).ofReal_comp.mul_const Complex.I).mul_const
    ((b : ℂ) - a)).cexp).const_mul ((gram W m).det * ((m : ℂ)^b / (m : ℂ)^a))
  simpa [mul_assoc] using hd

/-- The grading acts by −1 on the first summand and +1 on the second. -/
def grading (a b : ℕ) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ :=
  fromBlocks (-1) 0 0 1

/-- Grading times the diagonal mass matrix. -/
def axial (a b : ℕ) (z : ℂ) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ :=
  fromBlocks (-(conj z • (1 : Matrix (Fin a) (Fin a) ℂ))) 0 0
    (z • (1 : Matrix (Fin b) (Fin b) ℂ))

theorem grading_anticommutator (W : Matrix (Fin a) (Fin b) ℂ) (z : ℂ) :
    grading a b * block W z + block W z * grading a b = axial a b z + axial a b z := by
  simp [grading, block, axial, fromBlocks_multiply, fromBlocks_add]

/-- Cyclicity cancels both copies of the invertible block. -/
theorem trace_inverse_axial (W : Matrix (Fin a) (Fin b) ℂ) (z : ℂ)
    (h : (block W z).det ≠ 0) :
    trace ((block W z)⁻¹ * axial a b z) = (b : ℂ) - a := by
  have ht := congrArg (fun X => trace ((block W z)⁻¹ * X)) (grading_anticommutator W z)
  rw [Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, ← Matrix.mul_assoc,
    trace_mul_cycle, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul,
    ← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul] at ht
  have hg : trace (grading a b) = (b : ℂ) - a := by
    simp [grading, trace_fromBlocks, sub_eq_neg_add]
  rw [hg] at ht
  linear_combination -ht / 2

theorem axial_eq (a b : ℕ) (z : ℂ) :
    axial a b z = (z.re : ℂ) • grading a b + ((z.im : ℂ) * Complex.I) • 1 := by
  have hc : -conj z = -(z.re : ℂ) + z.im * Complex.I := by
    apply Complex.ext <;> simp
  unfold axial grading
  rw [← fromBlocks_one, fromBlocks_smul, fromBlocks_smul, fromBlocks_add]
  simp only [smul_zero, zero_add, smul_neg, ← neg_smul, ← add_smul, hc, Complex.re_add_im]

/-- For an invertible block at nonreal mass the identity includes an ordinary inverse trace term. -/
theorem trace_inverse_grading (W : Matrix (Fin a) (Fin b) ℂ) (z : ℂ)
    (h : (block W z).det ≠ 0) :
    (z.re : ℂ) * trace ((block W z)⁻¹ * grading a b) +
      (z.im : ℂ) * Complex.I * trace (block W z)⁻¹ = (b : ℂ) - a := by
  simpa only [axial_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add,
    trace_smul, smul_eq_mul] using trace_inverse_axial W z h

/-- The two summands of the massless kernel have opposite chirality. -/
theorem block_zero_ker_iff (W : Matrix (Fin a) (Fin b) ℂ) (v : Fin a ⊕ Fin b → ℂ) :
    (block W 0) *ᵥ v = 0 ↔
      Wᴴ *ᵥ (v ∘ Sum.inl) = 0 ∧ W *ᵥ (v ∘ Sum.inr) = 0 := by
  simp only [block, map_zero, zero_smul, fromBlocks_mulVec, zero_mulVec, zero_add,
    add_zero, neg_mulVec]
  constructor
  · intro h
    exact ⟨neg_eq_zero.mp (funext fun i => congrFun h (.inr i)),
      funext fun i => congrFun h (.inl i)⟩
  · rintro ⟨hl, hr⟩
    rw [hl, hr, neg_zero]
    funext i
    cases i <;> rfl

theorem block_zero_nullities (W : Matrix (Fin a) (Fin b) ℂ) :
    Module.finrank ℂ (LinearMap.ker Wᴴ.mulVecLin) = a - W.rank ∧
    Module.finrank ℂ (LinearMap.ker W.mulVecLin) = b - W.rank := by
  have hl := Wᴴ.mulVecLin.finrank_range_add_finrank_ker
  have hr := W.mulVecLin.finrank_range_add_finrank_ker
  simp only [finrank_range_mulVecLin, rank_conjTranspose, Module.finrank_pi,
    Fintype.card_fin] at hl hr
  omega

theorem block_zero_index (W : Matrix (Fin a) (Fin b) ℂ) :
    (Module.finrank ℂ (LinearMap.ker W.mulVecLin) : ℤ) -
      Module.finrank ℂ (LinearMap.ker Wᴴ.mulVecLin) = (b : ℤ) - a := by
  have h := block_zero_nullities W
  have ha := W.rank_le_height
  have hb := W.rank_le_width
  omega

/-- Two determinant-one column operations reduce the balanced massless block to
a triangular matrix with diagonal blocks W and Wᴴ. -/
theorem block_zero_det (W : Matrix (Fin a) (Fin a) ℂ) :
    (block W 0).det = (↑(Complex.normSq W.det) : ℂ) := by
  let Iₐ := (1 : Matrix (Fin a) (Fin a) ℂ)
  let L := fromBlocks Iₐ 0 Iₐ Iₐ
  let U := fromBlocks Iₐ (-Iₐ) 0 Iₐ
  have hL : L.det = 1 := by simp [L, Iₐ]
  have hU : U.det = 1 := by simp [U, Iₐ]
  have ht : block W 0 * L * U = fromBlocks W 0 (-Wᴴ) Wᴴ := by
    simp [block, L, U, Iₐ, fromBlocks_multiply]
  have hd := congrArg det ht
  rw [det_mul, det_mul, hL, hU, mul_one, mul_one, det_fromBlocks_zero₁₂,
    det_conjTranspose] at hd
  exact hd.trans (Complex.mul_conj W.det)

theorem block_zero_det_ne_zero_iff (W : Matrix (Fin a) (Fin b) ℂ) :
    (block W 0).det ≠ 0 ↔ a = b ∧ W.rank = a := by
  have hbal : (block W 0).det ≠ 0 → a = b := by
    intro h
    have ht := trace_inverse_axial W 0 h
    have hz : axial a b 0 = 0 := by simp [axial_eq]
    rw [hz, Matrix.mul_zero, trace_zero] at ht
    exact_mod_cast (sub_eq_zero.mp ht.symm).symm
  by_cases hab : a = b
  · subst b
    have hr : W.det ≠ 0 ↔ W.rank = a := by
      rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
        mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    simp [block_zero_det, ← hr]
  · exact iff_of_false (mt hbal hab) (fun h => hab h.1)

/-- Splitting a massless zero mode into its two components gives a linear equivalence. -/
def kernelSplit (W : Matrix (Fin a) (Fin b) ℂ) :
    LinearMap.ker (block W 0).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker Wᴴ.mulVecLin × LinearMap.ker W.mulVecLin where
  toFun v :=
    (⟨v.val ∘ Sum.inl, ((block_zero_ker_iff W v.val).mp v.property).1⟩,
     ⟨v.val ∘ Sum.inr, ((block_zero_ker_iff W v.val).mp v.property).2⟩)
  invFun p := ⟨Sum.elim p.1.val p.2.val, (block_zero_ker_iff W _).mpr
    ⟨p.1.property, p.2.property⟩⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Grading on the zero modes via the two component kernels. -/
def kernelGrading (W : Matrix (Fin a) (Fin b) ℂ) :
    Module.End ℂ (LinearMap.ker (block W 0).mulVecLin) :=
  (kernelSplit W).symm.conj (LinearMap.prodMap (-LinearMap.id) LinearMap.id)

theorem kernelGrading_apply (W : Matrix (Fin a) (Fin b) ℂ)
    (v : LinearMap.ker (block W 0).mulVecLin) :
    (kernelGrading W v).val = (grading a b) *ᵥ v.val := by
  simp only [grading, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero, neg_mulVec, one_mulVec]
  rfl

/-- Extra zero modes enter as pairs and cancel in the kernel trace. -/
theorem kernelGrading_trace (W : Matrix (Fin a) (Fin b) ℂ) :
    LinearMap.trace ℂ _ (kernelGrading W) = (b : ℂ) - a := by
  rw [kernelGrading, LinearMap.trace_conj', LinearMap.trace_prodMap']
  refine (congrArg (· + _) (_root_.map_neg (LinearMap.trace ℂ (LinearMap.ker Wᴴ.mulVecLin))
    LinearMap.id)).trans ?_
  rw [LinearMap.trace_id, LinearMap.trace_id, ← sub_eq_neg_add]
  exact_mod_cast block_zero_index W


theorem one_minus (W : Matrix (Fin (b+1)) (Fin b) ℂ) {m : ℝ} (hm : 0 < m) (α : ℝ) :
    (-(block W (mass m α))).det =
      -Complex.exp (-(α * Complex.I)) * ↑‖(block W (mass m α)).det‖ := by
  rw [det_minus, show b + 1 + b = 2*b + 1 by omega, pow_succ, pow_mul]
  nth_rw 1 [det_phase W hm α]
  push_cast
  rw [show (b : ℂ) - (b + 1) = -1 by ring, mul_neg_one]
  simp
  ring

theorem det_ratio {c : ℕ} (W : Matrix (Fin a) (Fin b) ℂ) (V : Matrix (Fin c) (Fin c) ℂ)
    {m : ℝ} (hm : 0 < m) (α : ℝ) :
    (-(block W (mass m α))).det / (-(block V (mass m α))).det =
      (-1 : ℂ)^(a+b) * Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a)) *
        ↑‖(block W (mass m α)).det / (block V (mass m α)).det‖ := by
  rw [matched V hm, det_minus, norm_div, Complex.ofReal_div]
  nth_rw 1 [det_phase W hm]
  ring

theorem log_deriv (W : Matrix (Fin a) (Fin b) ℂ) (m α : ℝ)
    (h : (block W (mass m α)).det ≠ 0) :
    deriv (fun t => (block W (mass m t)).det) α / (block W (mass m α)).det =
      Complex.I * trace ((block W (mass m α))⁻¹ * axial a b (mass m α)) := by
  rw [trace_inverse_axial W _ h]
  by_cases hm : m = 0
  · subst m
    simp [mass] at h ⊢
    rw [((block_zero_det_ne_zero_iff W).mp h).1]
    simp
  rw [(angular_deriv W hm α).deriv, mul_div_cancel_left₀ _ h]

def alphaBar {n : ℕ} (α : Fin n → ℝ) := ∑ j, α j

def thetaBar {n : ℕ} (θ : Fin n → ℝ) := ∏ j, θ j

theorem diagonal_flavours {n : ℕ} (W : Matrix (Fin a) (Fin b) ℂ)
    (m α : Fin n → ℝ) (hm : ∀ j, m j ≠ 0) :
    ∏ j, (block W (mass (m j) (α j))).det =
      (∏ j, (block W (m j)).det) *
        Complex.exp ((alphaBar α : ℂ) * Complex.I * ((b : ℂ) - a)) := by
  simp only [alphaBar, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h := det_mass W (hm j) 0
  simp [mass] at h
  rw [h, det_mass W (hm j)]

theorem positive_real_swap (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : 0 < m) :
    (block Wᴴ m).det = (block W m).det := by
  rw [det_swap, Complex.eq_coe_norm_of_nonneg (real_mass_pos W hm).le, Complex.conj_ofReal]


section GeneralFlavour
open Matrix Filter Topology
open scoped Kronecker ComplexOrder

variable {n : ℕ} (W : Matrix (Fin a) (Fin b) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)

/-- The two chiral spaces carry opposite mass blocks. The flavour matrix need
not be diagonal, normal, or invertible. -/
def flavourBlock :=
  fromBlocks ((1 : Matrix (Fin a) (Fin a) ℂ) ⊗ₖ Mᴴ)
    (W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))
    (-(Wᴴ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)))
    ((1 : Matrix (Fin b) (Fin b) ℂ) ⊗ₖ M)

/-- The paired contribution on the second chiral space. -/
def flavourGram :=
  (Wᴴ * W) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) +
    (1 : Matrix (Fin b) (Fin b) ℂ) ⊗ₖ (M * Mᴴ)

theorem flavourGram_det_nonneg : 0 ≤ (flavourGram W M).det :=
  PosSemidef.det_nonneg <| PosSemidef.add
    ((posSemidef_conjTranspose_mul_self W).kronecker PosSemidef.one)
    (PosSemidef.one.kronecker (posSemidef_self_mul_conjTranspose M))

theorem flavourGram_det_pos (hM : M.det ≠ 0) : 0 < (flavourGram W M).det := by
  have hu := (isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM)
  exact PosDef.det_pos <| PosDef.posSemidef_add
    ((posSemidef_conjTranspose_mul_self W).kronecker PosSemidef.one)
    (PosDef.one.kronecker (PosDef.mul_conjTranspose_self M (vecMul_injective_of_isUnit hu)))

/-- Right multiplication by an upper triangular block matrix eliminates the
upper cross term because the kinetic and mass matrices act on separate factors. -/
theorem flavourBlock_det_scaled :
    (flavourBlock W M).det * (star M.det) ^ b =
      (star M.det) ^ a * (flavourGram W M).det := by
  let T := fromBlocks (1 : Matrix (Fin a × Fin n) (Fin a × Fin n) ℂ)
    (-(W ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))) 0
    ((1 : Matrix (Fin b) (Fin b) ℂ) ⊗ₖ Mᴴ)
  have ht : T.det = (star M.det) ^ b := by
    simp only [T, det_fromBlocks_zero₂₁, det_one, one_mul, det_kronecker,
      det_conjTranspose, one_pow, Fintype.card_fin]
  rw [← ht, ← det_mul]
  simp only [flavourBlock, T, fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul,
    neg_neg, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
    add_zero, neg_add_cancel, det_fromBlocks_zero₁₂, det_kronecker, det_one,
    det_conjTranspose, one_pow, one_mul, Fintype.card_fin, flavourGram]

/-- Every square complex matrix is a limit of invertible scalar shifts, since
only the finitely many spectral values can obstruct invertibility. -/
theorem extend_flavour_identity
    {f g : Matrix (Fin n) (Fin n) ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ X, X.det ≠ 0 → f X = g X) : f M = g M := by
  let shift := fun z : ℂ => z • (1 : Matrix (Fin n) (Fin n) ℂ) - (-M)
  have hc : Continuous shift := (continuous_id.smul continuous_const).sub continuous_const
  have ht : Tendsto shift (𝓝[≠] (0 : ℂ)) (𝓝 M) := by
    simpa [shift] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply (isClosed_eq hf hg).mem_of_tendsto ht
  filter_upwards [(-M).finite_spectrum.eventually_cofinite_notMem.filter_mono
    (nhdsNE_le_cofinite 0)] with z hz
  have hu := spectrum.notMem_iff.mp hz
  rw [Algebra.algebraMap_eq_smul_one] at hu
  exact h (shift z) (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hu))

/-- The extra first-chirality modes supply the conjugated mass determinant,
including when the mass is singular. -/
theorem flavourBlock_det_of_ge (hab : b ≤ a) :
    (flavourBlock W M).det = (star M.det) ^ (a - b) * (flavourGram W M).det := by
  refine extend_flavour_identity M (f := fun X => (flavourBlock W X).det)
    (g := fun X => (star X.det) ^ (a - b) * (flavourGram W X).det) ?_ ?_ ?_
  · apply Continuous.matrix_det
    apply continuous_matrix
    rintro (i | i) (j | j) <;> simp only [flavourBlock, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, kroneckerMap_apply,
      conjTranspose_apply] <;> fun_prop
  · apply Continuous.mul ((continuous_id.matrix_det.star).pow _)
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    unfold flavourGram
    exact continuous_const.add (continuous_const.mul
      ((continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_elem _ _))
  · intro X hX
    apply mul_right_cancel₀ (pow_ne_zero b (star_ne_zero.mpr hX))
    rw [flavourBlock_det_scaled, mul_right_comm, ← pow_add, Nat.sub_add_cancel hab]

/-- Swapping both rows and columns interchanges the chiralities without a sign. -/
theorem flavourBlock_det_swap :
    (flavourBlock W M).det = (flavourBlock (-Wᴴ) Mᴴ).det := by
  let e := Equiv.sumComm (Fin b × Fin n) (Fin a × Fin n)
  rw [← det_submatrix_equiv_self e (flavourBlock W M)]
  congr 1
  ext i j
  cases i <;> cases j <;> simp [e, flavourBlock, kroneckerMap_apply]

/-- With extra second-chirality modes the unconjugated determinant appears. -/
theorem flavourBlock_det_of_le (hab : a ≤ b) :
    (flavourBlock W M).det = M.det ^ (b - a) * (flavourGram (-Wᴴ) Mᴴ).det := by
  rw [flavourBlock_det_swap, flavourBlock_det_of_ge _ _ hab, det_conjTranspose, star_star]

theorem flavourBlock_det_zero_of_singular (hab : a ≠ b) (hM : M.det = 0) :
    (flavourBlock W M).det = 0 := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [flavourBlock_det_of_le W M h.le, hM, zero_pow (Nat.sub_pos_of_lt h).ne', zero_mul]
  · rw [flavourBlock_det_of_ge W M h.le, hM, star_zero, zero_pow (Nat.sub_pos_of_lt h).ne',
      zero_mul]

theorem flavourBlock_det_ne_zero (hM : M.det ≠ 0) : (flavourBlock W M).det ≠ 0 := by
  rcases le_total b a with h | h
  · rw [flavourBlock_det_of_ge W M h]
    exact mul_ne_zero (pow_ne_zero _ (star_ne_zero.mpr hM)) (flavourGram_det_pos W M hM).ne'
  · rw [flavourBlock_det_of_le W M h]
    exact mul_ne_zero (pow_ne_zero _ hM)
      (flavourGram_det_pos (-Wᴴ) Mᴴ (by rw [det_conjTranspose]; exact star_ne_zero.mpr hM)).ne'

theorem arg_mul_pos_factor (x y : ℂ) (hy : 0 < y) :
    Complex.arg (x * y) = Complex.arg x := by
  obtain ⟨hp, hi⟩ := Complex.pos_iff.mp hy
  have he : (y.re : ℂ) = y := Complex.ext rfl hi
  exact he ▸ Complex.arg_mul_ofReal x hp

/-- The determinant phase is the signed dimension imbalance times the mass phase
modulo a full turn. Invertibility guarantees a well-defined phase on both sides. -/
theorem flavourBlock_det_phase (hM : M.det ≠ 0) :
    (Complex.arg (flavourBlock W M).det : Real.Angle) =
      ((b : ℤ) - a) • (Complex.arg M.det : Real.Angle) := by
  rcases le_total b a with h | h
  · rw [flavourBlock_det_of_ge W M h, arg_mul_pos_factor _ _ (flavourGram_det_pos W M hM),
      Complex.arg_pow_coe_angle]
    change (a - b) • (Complex.arg (starRingEnd ℂ M.det) : Real.Angle) = _
    rw [Complex.arg_conj_coe_angle, ← natCast_zsmul, Int.ofNat_sub h, smul_neg,
      ← neg_smul, neg_sub]
  · have hm : Mᴴ.det ≠ 0 := by rw [det_conjTranspose]; exact star_ne_zero.mpr hM
    rw [flavourBlock_det_of_le W M h, arg_mul_pos_factor _ _ (flavourGram_det_pos (-Wᴴ) Mᴴ hm),
      Complex.arg_pow_coe_angle, ← natCast_zsmul, Int.ofNat_sub h]

end GeneralFlavour

def det_mass_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-24"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.det_mass"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 719
    lineEnd := 755
    latexLabel := some "eq:EuclideanDet0"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def det_phase_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-24"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.det_phase"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 719
    lineEnd := 755
    latexLabel := some "eq:EuclideanDet0"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def det_minus_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-24"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.det_minus"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 719
    lineEnd := 755
    latexLabel := some "eq:EuclideanDet0"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def log_deriv_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-24"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.log_deriv"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 719
    lineEnd := 755
    latexLabel := some "eq:EuclideanDet0"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def kernelGrading_trace_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-24"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.kernelGrading_trace"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 719
    lineEnd := 755
    latexLabel := some "eq:EuclideanDet0"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def det_ratio_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-28"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.det_ratio"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 959
    lineEnd := 973
    latexLabel := some "eq:MinkowskiDet"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def alphaBar_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.alphaBar"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1375
    lineEnd := 1381
    latexLabel := some "eq:alphabar"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def thetaBar_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.thetaBar"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1375
    lineEnd := 1381
    latexLabel := some "eq:alphabar"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def positive_real_swap_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.positive_real_swap"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1772
    lineEnd := 1790
    latexLabel := some "eq:parity"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def diagonal_flavours_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.diagonal_flavours"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1772
    lineEnd := 1790
    latexLabel := some "eq:parity"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def flavourBlock_det_phase_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_109.flavourBlock_det_phase"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1772
    lineEnd := 1790
    latexLabel := some "eq:parity"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩
end LeanHEP.Topics.StrongCP.Extensions.T001_109
