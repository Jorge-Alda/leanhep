import LeanHEP.Topics.StrongCP.Extensions.T001_109
import LeanHEP.Topics.StrongCP.Extensions.T001_115

/-!
# Finite determinant phases and both orders of the insertion limits

The block results concern finite matrices. The insertion theorems use
the strict window |n| < N and a single nonzero complex mass. All other
phases are absorbed into θ. The cutoff-first proof starts with finite
derivatives and uses the order recurrence even at zero scale.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_127
noncomputable section
open LeanHEP

section Scalar

open Matrix T001_109
open scoped ComplexOrder ComplexConjugate

variable {a b : ℕ}

/-! ### Angular derivative and scalar mass signs (Ai:2020ptm, CPlimits.tex L719–755, L959–973) -/

/-- The logarithmic derivative is the quotient of derivative by determinant.
This formula uses the bare grading and requires no division by the cosine. -/
theorem log_deriv_grading (W : Matrix (Fin a) (Fin b) ℂ) (m α : ℝ)
    (h : (block W (mass m α)).det ≠ 0) :
    deriv (fun t => (block W (mass m t)).det) α / (block W (mass m α)).det =
      Complex.I * m * Real.cos α * trace ((block W (mass m α))⁻¹ * grading a b) -
        m * (Real.sin α : ℂ) * trace (block W (mass m α))⁻¹ := by
  have hr : (mass m α).re = m * Real.cos α := by
    simp [mass, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  have hi : (mass m α).im = m * Real.sin α := by
    simp [mass, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
  rw [log_deriv W m α h, trace_inverse_axial W _ h, ← trace_inverse_grading W _ h,
    hr, hi, Complex.ofReal_mul, Complex.ofReal_mul]
  linear_combination ↑m * (Real.sin α : ℂ) * trace (block W (mass m α))⁻¹ * Complex.I_sq

/-- At nonzero mass the grading term suffices exactly at integer multiples of π
or when the ordinary inverse trace vanishes. -/
theorem log_deriv_grading_iff (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    deriv (fun t => (block W (mass m t)).det) α / (block W (mass m α)).det =
      Complex.I * m * Real.cos α * trace ((block W (mass m α))⁻¹ * grading a b) ↔
      (∃ n : ℤ, (n : ℝ) * Real.pi = α) ∨ trace (block W (mass m α))⁻¹ = 0 := by
  rw [log_deriv_grading W m α (det_mass_ne W hm α), sub_eq_self, mul_eq_zero,
    mul_eq_zero, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero, Real.sin_eq_zero_iff]
  simp [hm]

/-- At π/2 and nonzero mass the angular derivative quotient is entirely due
to the second term. It is nonzero for unequal dimensions. -/
theorem log_deriv_quarter_turn (W : Matrix (Fin a) (Fin b) ℂ) {m : ℝ} (hm : m ≠ 0) :
    -(m : ℂ) * trace (block W (mass m (Real.pi / 2)))⁻¹ =
      Complex.I * ((b : ℂ) - a) := by
  have h := det_mass_ne W hm (Real.pi / 2)
  have he := (log_deriv_grading W _ _ h).symm.trans (log_deriv W _ _ h)
  simpa [Real.cos_pi_div_two, Real.sin_pi_div_two, trace_inverse_axial W _ h] using he

/-- One modulus formula and one guarded phase formula for all three mass
signs. At zero mass, a balanced block has modulus ‖det W‖² by
`block_zero_det`. A massless block admits a phase exactly when balanced
and full rank in W. The quotient is only asserted off the zero locus. -/
theorem det_modulus_phase (W : Matrix (Fin a) (Fin b) ℂ) (m α : ℝ) :
    let d := (block W (mass m α)).det
    ‖d‖ = (if m = 0 then if a = b then ‖(T001_109.gram W 0).det‖ else 0
      else ‖(T001_109.gram W m).det‖ * (|m|^b / |m|^a)) ∧
    (d ≠ 0 ↔ m ≠ 0 ∨ (a = b ∧ W.rank = a)) ∧
    (d ≠ 0 → d / (‖d‖ : ℂ) =
      (if m < 0 then (-1 : ℂ)^(a+b) else 1) *
        Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a))) := by
  dsimp only
  constructor
  · by_cases hm : m = 0
    · subst m
      rw [ite_eq_left rfl, show mass 0 α = 0 by simp [mass]]
      by_cases hab : a = b
      · subst b
        rw [ite_eq_left rfl, block_zero_det]
        rw [T001_109.gram, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_smul,
          zero_add, det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj]
      · have hz := not_ne_iff.mp (mt (block_zero_det_ne_zero_iff W).mp (fun h => hab h.1))
        rw [ite_eq_right hab, hz, norm_zero]
    · have he : ‖Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a))‖ = 1 := by
        rw [mul_right_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
      rw [ite_eq_right hm, det_mass W hm, norm_mul, he, mul_one, norm_mul, norm_div, norm_pow,
        norm_pow, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · by_cases hm : m = 0
    · simpa [hm, mass] using block_zero_det_ne_zero_iff W
    · simp [hm, det_mass_ne W hm α]
  intro hd
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd))]
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have hp := neg_pos.mpr hm
    have hu := neg_mass W hp.ne' α
    rw [neg_neg] at hu
    rw [ite_eq_left hm, hu, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    nth_rw 1 [det_phase W hp α]
    ring
  · subst m
    rw [show mass 0 α = 0 by simp [mass]] at hd ⊢
    obtain ⟨rfl, _⟩ := (block_zero_det_ne_zero_iff W).mp hd
    simp [block_zero_det, abs_of_nonneg (Complex.normSq_nonneg _)]
  · rw [ite_eq_right hm.not_gt, one_mul, mul_comm]
    exact det_phase W hm α

end Scalar

section Balanced

open Matrix T001_109
open scoped Kronecker ComplexOrder

variable {a n : ℕ}

/-- If both factors are singular, a tensor product of null vectors of W
and Mᴴ lies in the kernel of the paired Gram matrix. -/
lemma flavourGram_singular (W : Matrix (Fin a) (Fin a) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (hW : W.det = 0) (hM : M.det = 0) :
    (flavourGram W M).det = 0 := by
  obtain ⟨x, hx, hw⟩ := exists_mulVec_eq_zero_iff.mpr hW
  obtain ⟨y, hy, hm⟩ := exists_mulVec_eq_zero_iff.mpr
    (show Mᴴ.det = 0 by rw [det_conjTranspose, hM, star_zero])
  apply exists_mulVec_eq_zero_iff.mp
  refine ⟨vec (vecMulVec y x), by simp [hx, hy], ?_⟩
  rw [flavourGram, add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec,
    Matrix.one_mul, transpose_one, Matrix.mul_one, vecMulVec_mul, vecMul_transpose,
    ← mulVec_mulVec, hw, mul_vecMulVec, ← mulVec_mulVec, hm]
  simp

/-- For equal chiral dimensions and singular M, the factor raised to the
zeroth power contributes one. The determinant is nonnegative and is
strictly positive precisely when W is invertible. No phase of M is used. -/
theorem balanced_singular (W : Matrix (Fin a) (Fin a) ℂ)
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.det = 0) :
    (flavourBlock W M).det = (flavourGram W M).det ∧
    0 ≤ (flavourBlock W M).det ∧
    ((flavourBlock W M).det = 0 ↔ W.det = 0) ∧
    (0 < (flavourBlock W M).det ↔ W.det ≠ 0) := by
  rw [flavourBlock_det_of_ge W M le_rfl, Nat.sub_self, pow_zero, one_mul]
  have hp (hw : W.det ≠ 0) : 0 < (flavourGram W M).det := by
    have hu := (isUnit_iff_isUnit_det W).mpr (isUnit_iff_ne_zero.mpr hw)
    exact PosDef.det_pos <| PosDef.add_posSemidef
      ((PosDef.conjTranspose_mul_self W (mulVec_injective_of_isUnit hu)).kronecker PosDef.one)
      (PosSemidef.one.kronecker (posSemidef_self_mul_conjTranspose M))
  exact ⟨rfl, flavourGram_det_nonneg W M,
    ⟨fun h => by_contra fun hw => (hp hw).ne' h, fun hw => flavourGram_singular W M hw hM⟩,
    ⟨fun h hw => h.ne' (flavourGram_singular W M hw hM), hp⟩⟩

/-- With one massless flavour both outcomes occur already at dimension one. -/
theorem balanced_examples :
    let O : Matrix (Fin 1) (Fin 1) ℂ := 0
    O.det = 0 ∧ (flavourBlock O O).det = 0 ∧ 0 < (flavourBlock (1 : Matrix (Fin 1) (Fin 1) ℂ) O).det := by
  intro O
  have h : O.det = 0 := by simp [O]
  exact ⟨h, (balanced_singular O O h).2.2.1.mpr h,
    (balanced_singular (1 : Matrix (Fin 1) (Fin 1) ℂ) O h).2.2.2.mpr (by simp)⟩

/-- Ai:2020ptm, CPlimits.tex L1380–1382. The positivity of each real
factor is an input. The product for an empty family is one. -/
def positiveThetaBar (θ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j) : {r : ℝ // 0 < r} :=
  ⟨thetaBar θ, Finset.prod_pos fun i _ => hθ i⟩

theorem positiveThetaBar_spec (θ : Fin n → ℝ) (hθ : ∀ j, 0 < θ j) :
    (positiveThetaBar θ hθ).val = (∏ j, θ j) ∧ 0 < thetaBar θ :=
  ⟨rfl, (positiveThetaBar θ hθ).property⟩

end Balanced

section Ratios

open T001_109

/-- Finite analogue of the factors in L971–973, with a square reference
block. The product at L1380 has strictly positive modulus for positive
masses. No analytic continuation in time is used. -/
theorem finite_ratio_product {a b c n : ℕ} (W : Matrix (Fin a) (Fin b) ℂ)
    (V : Matrix (Fin c) (Fin c) ℂ) (m α : Fin n → ℝ) (hm : ∀ j, 0 < m j) :
    let θ := fun j => ‖(block W (mass (m j) (α j))).det /
      (block V (mass (m j) (α j))).det‖
    (∀ j, 0 < θ j) ∧ 0 < thetaBar θ ∧
    (∏ j, (-(block W (mass (m j) (α j)))).det / (-(block V (mass (m j) (α j)))).det) =
      ((-1 : ℂ)^(a+b))^n *
        Complex.exp ((alphaBar α : ℂ) * Complex.I * ((b : ℂ) - a)) * (thetaBar θ : ℂ) := by
  intro θ
  have ht (j : Fin n) : 0 < θ j := norm_pos_iff.mpr (div_ne_zero
    (det_mass_ne W (hm j).ne' _) (det_mass_ne V (hm j).ne' _))
  refine ⟨ht, (positiveThetaBar_spec θ ht).2, ?_⟩
  simp_rw [det_ratio W V (hm _)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, alphaBar,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, thetaBar, Complex.ofReal_prod, θ]

end Ratios

section Left

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open T001_115
open scoped ComplexConjugate

/-! ### Nonpositive scales in the strict window (Ai:2020ptm#EQ-13, CPlimits.tex L1908–1912)

Here Ω tends to positive infinity at fixed positive cutoff N. The denominator
is common to both insertions, including at a cancellation of the shifted
phase sum. A zero of β at the evaluation point need not be a zero of β′. -/

variable {β : ℝ → ℝ} {z : ℂ} {b' : ℝ}

theorem nonpositive_denominator (θ : ℝ) (hz : z ≠ 0) (hn : β (Complex.normSq z) ≤ 0)
    {N : ℕ} (hN : 0 < N) : ∀ᶠ Ω : ℝ in atTop, (Ω : ℂ) * partition β θ N Ω z ≠ 0 := by
  rcases hn.eq_or_lt with h0 | h
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
    rw [partition_zero_scale θ h0 hN Ω, mul_one]
    exact Complex.ofReal_ne_zero.mpr hΩ.ne'
  · exact negative_denominator θ hz h hN

theorem left_negative_regular (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hn : β (Complex.normSq z) < 0) {N : ℕ} (hN : 0 < N)
    (hs : strictSum (θ + Real.pi + z.arg) N ≠ 0) :
    Tendsto (leftInsertion β θ z N) atTop (𝓝 (2 * z * (b' : ℂ))) := by
  simpa [map_ofNat] using conjugate_limit (right_negative_regular θ hz hb hn hN hs)

/-- At a zero of the shifted phase sum, conjugation reverses the sign
of the imaginary coefficient of the tangent term. -/
theorem left_negative_exceptional (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hn : β (Complex.normSq z) < 0) {N : ℕ} (hN : 0 < N)
    (hs : strictSum (θ + Real.pi + z.arg) N = 0) :
    Tendsto (leftInsertion β θ z N) atTop
      (𝓝 (2 * z * (b' : ℂ) + 2 * Complex.I * ((-β (Complex.normSq z) : ℝ) / conj z) *
        (Real.tan ((θ + Real.pi + z.arg) / 2) : ℂ))) := by
  simpa only [map_sub, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    starRingEnd_self_apply, mul_neg, neg_mul, sub_neg_eq_add] using
    conjugate_limit (right_negative_exceptional θ hz hb hn hN hs)

theorem left_negative_limit_iff (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hn : β (Complex.normSq z) < 0) (L : ℂ) :
    IteratedLimit (leftInsertion β θ z) atTop atTop L ↔
      (∀ N : ℕ, 0 < N → strictSum (θ + Real.pi + z.arg) N ≠ 0) ∧
        L = 2 * z * (b' : ℂ) := by
  rw [left_iff, right_negative_limit_iff θ hz hb hn]
  exact and_congr_right fun _ =>
    ⟨fun h => by simpa [map_ofNat] using congrArg (conj : ℂ → ℂ) h,
      fun h => by simp [h, map_ofNat]⟩

/-- At scale zero the singleton contains only index zero. -/
theorem left_zero_singleton (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (h0 : β (Complex.normSq z) = 0) {Ω : ℝ} (_hΩ : 0 < Ω) :
    leftInsertion β θ z 1 Ω = 0 := by
  rw [left_eq, right_zero_singleton θ hz hb h0, map_zero]

theorem left_zero_scale (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (h0 : β (Complex.normSq z) = 0) {N : ℕ} (hN : 2 ≤ N) {Ω : ℝ} (hΩ : 0 < Ω) :
    leftInsertion β θ z N Ω =
      -2 * z * (b' : ℂ) * (Real.cos (θ + z.arg) : ℂ) := by
  rw [left_eq, right_zero_scale θ hz hb h0 hN hΩ]
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, starRingEnd_self_apply]

/-- At zero scale the strict windows N = 1 and N ≥ 2 have different formulas. -/
theorem left_zero_limit (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (h0 : β (Complex.normSq z) = 0) {N : ℕ} (hN : 0 < N) :
    Tendsto (leftInsertion β θ z N) atTop
      (𝓝 (if N = 1 then 0 else -2 * z * (b' : ℂ) * (Real.cos (θ + z.arg) : ℂ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
  split
  · rename_i h
    subst N
    exact (left_zero_singleton θ hz hb h0 hΩ).symm
  · exact (left_zero_scale θ hz hb h0 (by omega : 2 ≤ N) hΩ).symm

theorem left_zero_limit_iff (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (h0 : β (Complex.normSq z) = 0) (L : ℂ) :
    IteratedLimit (leftInsertion β θ z) atTop atTop L ↔
      L = -2 * z * (b' : ℂ) * (Real.cos (θ + z.arg) : ℂ) := by
  rw [left_iff, right_zero_limit_iff θ hz hb h0]
  exact ⟨fun h => by simpa only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
      starRingEnd_self_apply] using congrArg (conj : ℂ → ℂ) h,
    fun h => by simp only [h, map_mul, map_neg, map_ofNat, Complex.conj_ofReal]⟩

end Left

section Cutoff
open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open scoped ComplexConjugate
open T001_115

/-! ### Taking the cutoff to infinity at fixed positive volume

The derivative is evaluated on each finite sum. Its series is then summed
by two translations of the absolutely convergent generating series. -/

variable {β : ℝ → ℝ} {z : ℂ} {b' Ω : ℝ}

lemma strictWindow_atTop : Tendsto strictWindow atTop atTop := by
  refine tendsto_atTop_finset_of_monotone
    (fun a b hab => Finset.Ioo_subset_Ioo (by omega) (by omega))
    (fun n => ⟨n.natAbs + 1, ?_⟩)
  rw [strictWindow, Finset.mem_Ioo]
  omega

theorem partition_cutoff (β : ℝ → ℝ) (θ Ω : ℝ) (hz : z ≠ 0) :
    Tendsto (fun N => partition β θ N Ω z) atTop (𝓝 (fullZ β θ Ω z)) :=
  (fullZ_sum β θ Ω hz).comp strictWindow_atTop

theorem cutoff_denominator (β : ℝ → ℝ) (θ : ℝ) (hz : z ≠ 0) (hΩ : 0 < Ω) :
    ∀ᶠ N in atTop, (Ω : ℂ) * partition β θ N Ω z ≠ 0 :=
  ((partition_cutoff β θ Ω hz).const_mul (Ω : ℂ)).eventually_ne
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr hΩ.ne') (fullZ_ne_zero β θ Ω z))

/-- The order recurrence without division by the scale, including x = 0. -/
lemma order_mul (n : ℤ) (x : ℝ) :
    (n : ℂ) * ↑(besselI n x) = (x : ℂ) / 2 *
      (↑(besselI (n - 1) x) - ↑(besselI (n + 1) x)) := by
  have hr : (n : ℝ) * besselI n x =
      x / 2 * (besselI (n - 1) x - besselI (n + 1) x) := by
    unfold besselI
    rw [← mul_div_assoc, coeff_recurrence, ← sub_div, mul_div_assoc]
  exact_mod_cast hr

lemma shifted_sums (β : ℝ → ℝ) (θ Ω : ℝ) (hz : z ≠ 0) :
    HasSum (fun n : ℤ => phase θ z ^ n * ↑(besselI (n - 1) (2 * β (Complex.normSq z) * Ω)))
      (phase θ z * fullZ β θ Ω z) ∧
    HasSum (fun n : ℤ => phase θ z ^ n * ↑(besselI (n + 1) (2 * β (Complex.normSq z) * Ω)))
      ((phase θ z)⁻¹ * fullZ β θ Ω z) := by
  have h := fullZ_sum β θ Ω hz
  have hq : phase θ z ≠ 0 := by rw [phase_eq θ hz]; exact phaseExp_ne_zero _
  constructor
  · refine (((Equiv.subRight (1 : ℤ)).hasSum_iff.mpr h).mul_left (phase θ z)).congr_fun ?_
    intro n
    simp only [Function.comp_apply, Equiv.subRight_apply, zpow_sub₀ hq, zpow_one]
    field_simp
  · refine (((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr h).mul_left (phase θ z)⁻¹).congr_fun ?_
    intro n
    simp only [Function.comp_apply, show Equiv.addRight (1 : ℤ) n = n + 1 from rfl, zpow_add₀ hq, zpow_one]
    field_simp

theorem wirtinger_cutoff (θ Ω : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z)) :
    Tendsto (fun N => wirtinger (partition β θ N Ω) z) atTop
      (𝓝 (-(value z (β (Complex.normSq z)) b' (θ + z.arg)) * (Ω * fullZ β θ Ω z))) := by
  obtain ⟨hm, hp⟩ := shifted_sums β θ Ω hz
  have hs := ((hm.sub hp).mul_right
    (((2 * β (Complex.normSq z) * Ω : ℝ) : ℂ) / 2 / (2 * z))).add
      ((hm.add hp).mul_right ((b' : ℂ) * Ω * conj z))
  rw [← sub_mul, ← add_mul, (phase_pair θ hz).1, (phase_pair θ hz).2] at hs
  have ht := hs.comp strictWindow_atTop
  convert ht using 1
  · funext N
    rw [partition_wirtinger hz hb]
    apply Finset.sum_congr rfl
    intro n _
    rw [order_mul]
    unfold avg
    push_cast
    ring
  · congr 1
    unfold value
    push_cast
    ring

/-- At fixed positive volume division is eventually ordinary. Both signs
of the scale, its zeros and all phases are allowed. -/
theorem right_cutoff (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hΩ : 0 < Ω) :
    Tendsto (fun N => rightInsertion β θ z N Ω) atTop (𝓝 (fullRight β θ z Ω)) := by
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hΩ.ne') (fullZ_ne_zero β θ Ω z)
  have ht := (wirtinger_cutoff θ Ω hz hb).neg.div
    ((partition_cutoff β θ Ω hz).const_mul (Ω : ℂ)) hn
  rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hn] at ht
  rw [fullRight_eq θ hz hb hΩ]
  exact ht

theorem left_cutoff (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hΩ : 0 < Ω) :
    Tendsto (fun N => leftInsertion β θ z N Ω) atTop (𝓝 (fullLeft β θ z Ω)) := by
  simp_rw [left_eq, fullLeft_eq θ hz hb hΩ, ← fullRight_eq θ hz hb hΩ]
  exact (Complex.continuous_conj.tendsto _).comp (right_cutoff θ hz hb hΩ)

theorem right_cutoff_first (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z)) :
    IteratedLimit (fun Ω N => rightInsertion β θ z N Ω) atTop atTop
      (value z (β (Complex.normSq z)) b' (θ + z.arg)) :=
  ⟨fullRight β θ z, (eventually_gt_atTop 0).mono fun _ hv => right_cutoff θ hz hb hv,
    fullRight_limit θ hz hb⟩

theorem left_cutoff_first (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z)) :
    IteratedLimit (fun Ω N => leftInsertion β θ z N Ω) atTop atTop
      (conj (value z (β (Complex.normSq z)) b' (θ + z.arg))) :=
  ⟨fullLeft β θ z, (eventually_gt_atTop 0).mono fun _ hv => left_cutoff θ hz hb hv,
    fullLeft_limit θ hz hb⟩

/-- Agreement of the two actual iterated limits. Either insertion suffices
to test the condition. Failure can also mean that one order has no limit. -/
theorem insertion_commutation (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z)) :
    let b := β (Complex.normSq z)
    let L := value z b b' (θ + z.arg)
    let C := (b = 0 ∨
      (0 < b ∧ (phase θ z = 1 ∨ (phase θ z = -1 ∧ b' = 0))) ∨
      (b < 0 ∧ (phase θ z = -1 ∨ (phase θ z = 1 ∧ b' = 0))))
    (LimitsCommuteAt (rightInsertion β θ z) atTop atTop L ↔ C) ∧
    (LimitsCommuteAt (leftInsertion β θ z) atTop atTop (conj L) ↔ C) := by
  intro b L C
  have he : agrees β θ z b' ↔ C := by
    rcases lt_trichotomy (β (Complex.normSq z)) 0 with hn | h0 | hp
    · simp [C, b, agrees_negative θ hz hb hn, hn.ne, hn, hn.not_gt]
    · exact iff_of_true (agrees_zero θ hz hb h0) (.inl h0)
    · simp [C, b, agrees_positive θ hz hb hp, hp.ne', hp, hp.not_gt]
  unfold LimitsCommuteAt
  rw [and_iff_left (right_cutoff_first θ hz hb), and_iff_left (left_cutoff_first θ hz hb)]
  exact ⟨he, (agrees_left θ).trans he⟩

end Cutoff

/-! ### Source records -/

def log_deriv_grading_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-24"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.log_deriv_grading"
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

def log_deriv_grading_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-24"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.log_deriv_grading_iff"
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

def log_deriv_quarter_turn_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-24"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.log_deriv_quarter_turn"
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

def det_modulus_phase_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-24"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.det_modulus_phase"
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

def finite_ratio_product_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-28"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.finite_ratio_product"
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

def positiveThetaBar_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.positiveThetaBar"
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

def positiveThetaBar_spec_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.positiveThetaBar_spec"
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

def balanced_singular_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.balanced_singular"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1772
    lineEnd := 1776
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def balanced_examples_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.balanced_examples"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1772
    lineEnd := 1776
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def order_mul_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.order_mul"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1872
    lineEnd := 1898
    latexLabel := some "eq:nuI"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def wirtinger_cutoff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.wirtinger_cutoff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1872
    lineEnd := 1898
    latexLabel := some "eq:nuI"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def nonpositive_denominator_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.nonpositive_denominator"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_negative_regular_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.left_negative_regular"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_negative_exceptional_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.left_negative_exceptional"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_negative_limit_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.left_negative_limit_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_zero_singleton_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.left_zero_singleton"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_zero_scale_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.left_zero_scale"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_zero_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.left_zero_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_zero_limit_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.left_zero_limit_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def partition_cutoff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.partition_cutoff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def cutoff_denominator_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.cutoff_denominator"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def right_cutoff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.right_cutoff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_cutoff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.left_cutoff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def right_cutoff_first_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.right_cutoff_first"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_cutoff_first_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.left_cutoff_first"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def insertion_commutation_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_127.insertion_commutation"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_127
