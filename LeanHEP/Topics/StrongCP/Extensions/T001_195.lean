/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_102
import LeanHEP.Topics.StrongCP.Extensions.T001_103
import LeanHEP.Topics.StrongCP.Extensions.T001_109

/-!
# Regulated Determinant Signs, Phases, and Reference Angles (`T001-195`)

Formalizes the finite-dimensional sign and phase analysis of regulated determinant ratios for
both **finite chiral block matrices** and **finite Ginsparg–Wilson (GW) matrices**, together with
the resulting **sum-first reference angle** and **volume-first sensitivity classification**,
addressing `ANOM-001-20` (`Ai:2020ptm#EQ-02`, `#EQ-06`, `#DEF-03`; `Ai:2024cnp#EQ-06`).

- **LaTeX sources:** `CPlimits.tex` L1085–1095, L1141, L1371, L1385–1393, L2123–2130;
  `cpconservation.tex` L440–480, L539–542.
- **Scope disclaimer:** All determinant results are proved for finite-dimensional matrices
  (finite chiral blocks and finite Ginsparg–Wilson matrices), and all sector-sum / correlator
  results are proved in the explicit dilute-gas Bessel models of `T001_102` and `T001_103`.
  **No continuum claim, index theorem, or 4D Yang–Mills / QCD statement is made.**

### Summary of Formalized Parts
- **Section 1 — Finite chiral block matrices (`chiralBlock`, `hermChiralBlock`):**
  - Arbitrary operator sign `sA : ℤˣ`, mass sign `sm : ℤˣ`, nonzero real mass `m ≠ 0`, phase
    `α : ℝ`, and overall sign `ε : ℤˣ` on `Fin a ⊕ Fin b` (`G = diag(-I_a, +I_b)`, index
    `ν = (b : ℤ) - a`, total dimension `N = a + b ≡ ν (mod 2)`).
  - Exact determinant independence of `sA` (`chiralBlock_det_indep_sA`), universal invertibility
    for `m ≠ 0` (`chiralBlock_det_ne_zero`), polar form (`chiralBlock_det_polar`), and regulated
    same-operator ratio (`chiralBlock_regulated_ratio`): for `ε₁ = ε₂`, `sm = sM`, `0 < m * M`,
    `α = β = 0`, the ratio is strictly real and positive for every index `ν` and both overall
    signs (`chiralBlock_regulated_ratio_same_sign_pos`), whereas opposite regulator mass sign
    `sm = -sM` with `ε₁ = ε₂`, `0 < m`, `0 < M`, `β = 0` produces `(-1)^ν * exp(i α ν)` times a
    strictly positive real modulus (`chiralBlock_regulated_ratio_opposite_mass_sign`).
  - $N_f$-flavour products (`chiralBlock_regulated_product_nf`), dimension-parity obstruction for
    unregularized ratios across different-parity indices (`chiralBlock_dim_parity`,
    `chiralBlock_reference_ratio_same_dim`, `chiralBlock_reference_ratio_diff_parity`), and
    Hermitian failure-locus witness (`hermChiralBlock_singular_witness`) exhibiting vanishing at
    `|m| = σ` and negative nonzero-mode ratio for `0 < m < σ < M` even at `ν = 0, α = 0`.
- **Section 2 — Finite Ginsparg–Wilson matrices (`GWData`):**
  - For arbitrary dimension `N : ℕ`, `a > 0`, `Gᴴ = G`, `G * G = 1`, `G * D * G = Dᴴ`, and
    `G * D + D * G = a • (D * G * D)`: proves unitarity of `U = 1 - a • D`, normality of `D`,
    `Ghat = G * U` involution and `D * Ghat + G * D = 0`, exact orthogonal block decomposition
    into `E₀ ⊕ E_{2/a} ⊕ E_rest`, exact trace/index identities (`trace G = ν₀ + ν₂`,
    `trace Ghat = ν₀ - ν₂`, `(a / 2) * trace (G * D) = ν₂ = trace G - ν₀`), and `Even N` when
    `trace G = 0` (allowing odd `ν₀` with `ν₂ = -ν₀`).
  - **Form B1 (projected mass):** `gwOp1a`, `gwOp1b`, `gwOp1c` (`gwOp1c = gwOp1a` identically;
    all three share the exact same determinant `gwOp1_det_polar`, strictly invertible for every
    `m ≠ 0`, `a > 0`, `α`, `sD`, `sm`). Exact regulated ratios (`gwOp1_regulated_ratio`,
    `gwOp1_regulated_product_nf`, `gwOp1_reference_ratio`): for `m ≠ 0`, `M ≠ 0`, same-operator
    ratio cancels `ν₂` when `sD₁ = sD₂` and `ε₁ = ε₂` to give
    `(sm * sM * sgn(m*M))^ν₀ * exp(i(α-β)ν₀)` times a strictly positive real modulus, overall sign
    flip `ε₁ = -ε₂` contributes `(-1)^(ν₀ + ν₂)` (`+1` whenever `trace G = 0`), operator sign flip
    `sD₁ = -sD₂` contributes `(-1)^ν₂`, and dividing by a reference `gw₀` (`ν₀(gw₀) = 0`, matching
    `trace G`) with shared `ε`, `sD`, `sm`, `m ≠ 0`, `α` retains `ν₂(gw) - ν₂(gw₀) = -ν₀(gw)` to
    give `(sD * sm * sgn m)^ν₀ * exp(i α ν₀)` times a strictly positive real modulus.
  - **Form B2 (unprojected mass `gwOp2`):** exact determinant on `E₀ ⊕ E_{2/a} ⊕ E_rest`
    (`gwOp2_det_and_singular_iff`), exact singular locus for `m ≠ 0`
    (`n₂ > 0 ∧ sD * (2/a) + sm * m * exp(i α) = 0`), positivity of `det(ε • gwOp2 1 1 m 0)` for
    `0 < m` at `α = 0`, `sD = sm = 1`, `trace G = 0` for both overall signs `ε = ±1`, and for the
    ratio against `gwOp2 1 (-1) M 0`, sign `(-1)^ν₀` times a strictly positive real for
    `0 < M < 2/a`, zero denominator at `M = 2/a` when `n₂ > 0`, and positivity for `M > 2/a`
    (`gwOp2_pos_and_sign_jump`). Concrete non-vacuous
    witnesses (`gwWitness_balanced_index_one`, `gwWitness_nonreal_block`).
- **Section 3 — Sum-first reference angle & volume-first sensitivity:**
  - Signed fixed-sector Bessel resummation (`hasSum_signedSectorZ`, `hasSum_signedSectorCorr`),
    sum-first reference angle classification (`sumFirst_reference_angle_iff`,
    `sumFirst_same_sign_vs_printed_contrast`), and volume-first invariance vs. sign-dependence
    (`volumeFirst_regularLimit_indep_sign`, `sumFirstValue_and_orders_agree_signed`,
    `outer_limit_exists_signed_iff`, `exceptional_angles_disjoint`,
    `fixed_sector_neighbor_ratio_tendsto`, `local_phase_caseI_vs_caseII`).
- **Section 4 — Headline `ProvenanceRecord`s** linked to `Ai:2020ptm#EQ-02`, `#EQ-06`, `#DEF-03`,
  and `Ai:2024cnp#EQ-06`.

Signed by @Jorge-Alda | model: gemini-4-neon | effort: xhigh.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_195

noncomputable section

open Matrix Complex Real Filter Topology LeanHEP
open scoped ComplexOrder ComplexConjugate InnerProductSpace
open LeanHEP.Topics.StrongCP.Extensions.T001_109
open LeanHEP.Topics.StrongCP.Extensions.T001_103
open LeanHEP.Topics.StrongCP.Extensions.T001_102
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion

/-! ## Section 0: Sign Helpers & Scalar-Block Determinant Identity -/

/-- Complex realization of a sign `s : ℤˣ` (`±1`). -/
def signC (s : ℤˣ) : ℂ := ((s : ℤ) : ℂ)

/-- Real realization of a sign `s : ℤˣ` (`±1`). -/
def signR (s : ℤˣ) : ℝ := ((s : ℤ) : ℝ)

/-- Real sign of a nonzero real number as `ℤˣ` (`+1` if `0 < x`, `-1` otherwise). -/
def realSignUnit (x : ℝ) : ℤˣ := if 0 < x then 1 else -1

/-- Angle shift `0` for `σ = 1` and `π` for `σ = -1`, so `exp(i * signShift σ) = signC σ`. -/
def signShift (σ : ℤˣ) : ℝ := if σ = 1 then 0 else Real.pi

lemma signC_eq_one_or_neg_one (s : ℤˣ) : signC s = 1 ∨ signC s = -1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [signC]

lemma signC_ne_zero (s : ℤˣ) : signC s ≠ 0 := by
  rcases signC_eq_one_or_neg_one s with h | h <;> simp [h]

lemma signC_sq (s : ℤˣ) : signC s ^ 2 = 1 := by
  rcases signC_eq_one_or_neg_one s with h | h <;> simp [h]

lemma signC_mul_self (s : ℤˣ) : signC s * signC s = 1 := by
  rcases signC_eq_one_or_neg_one s with h | h <;> simp [h]

lemma signC_mul (s t : ℤˣ) : signC (s * t) = signC s * signC t := by
  simp [signC]

lemma signC_prod {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    signC (∏ i ∈ s, f i) = ∏ i ∈ s, signC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signC]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, signC_mul, ih]

lemma signC_neg (s : ℤˣ) : signC (-s) = -signC s := by
  simp [signC]

lemma signC_conj (s : ℤˣ) : conj (signC s) = signC s := by
  rcases signC_eq_one_or_neg_one s with h | h <;> simp [h]

lemma signC_norm (s : ℤˣ) : ‖signC s‖ = 1 := by
  rcases signC_eq_one_or_neg_one s with h | h <;> simp [h]

lemma signR_ofReal (s : ℤˣ) : (signR s : ℂ) = signC s := by
  simp [signR, signC]

lemma signC_zpow_eq_of_even_sub (s : ℤˣ) {n m : ℤ} (h : Even (n - m)) :
    signC s ^ n = signC s ^ m := by
  obtain ⟨k, hk⟩ := h
  have hnm : n = m + 2 * k := by linarith
  rw [hnm, zpow_add₀ (signC_ne_zero s), _root_.zpow_mul, zpow_two, signC_mul_self, _root_.one_zpow,
    mul_one]

lemma signC_zpow_inv (s : ℤˣ) (n : ℤ) : (signC s ^ n)⁻¹ = signC s ^ n := by
  rw [← _root_.zpow_neg]
  exact signC_zpow_eq_of_even_sub s ⟨-n, by ring⟩

lemma signC_pow_eq_zpow_sub (s : ℤˣ) (a b : ℕ) :
    signC s ^ (a + b) = signC s ^ ((b : ℤ) - a) := by
  rw [← zpow_natCast]
  apply signC_zpow_eq_of_even_sub s
  exact ⟨(a : ℤ), by push_cast; ring⟩

lemma signC_zpow_neg (s : ℤˣ) (n : ℤ) : signC s ^ (-n) = signC s ^ n := by
  apply signC_zpow_eq_of_even_sub s
  exact ⟨-n, by ring⟩

lemma signC_zpow_norm (s : ℤˣ) (n : ℤ) : ‖signC s ^ n‖ = 1 := by
  rw [norm_zpow, signC_norm, _root_.one_zpow]

lemma realSignUnit_mul_abs {x : ℝ} (hx : x ≠ 0) : signR (realSignUnit x) * |x| = x := by
  unfold realSignUnit signR
  split_ifs with h
  · simp [abs_of_pos h]
  · have hneg : x < 0 := lt_of_le_of_ne (not_lt.mp h) hx
    simp [abs_of_neg hneg]

lemma realSignUnit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    realSignUnit (x * y) = realSignUnit x * realSignUnit y := by
  unfold realSignUnit
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · have hxy : 0 < x * y := mul_pos_of_neg_of_neg hx' hy'
    simp [hxy, not_lt.mpr hx'.le, not_lt.mpr hy'.le]
  · have hxy : ¬ 0 < x * y := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hx'.le hy'.le)
    simp [hxy, not_lt.mpr hx'.le, hy']
  · have hxy : ¬ 0 < x * y := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hx'.le hy'.le)
    simp [hxy, hx', not_lt.mpr hy'.le]
  · have hxy : 0 < x * y := mul_pos hx' hy'
    simp [hxy, hx', hy']

lemma phaseExp_signShift (σ : ℤˣ) : phaseExp (signShift σ) = signC σ := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp [signShift, phaseExp, signC]
  · simp only [signShift, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, phaseExp, signC,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rw [mul_comm, Complex.exp_pi_mul_I]

lemma exp_I_mul_signShift (σ : ℤˣ) :
    Complex.exp (Complex.I * (signShift σ : ℂ)) = signC σ := by
  simpa [phaseExp] using phaseExp_signShift σ

lemma matrix_mul_eq_one_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (h : A * B = 1) :
    B * A = 1 := by
  have hA : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← det_mul, h, det_one]))
  have hB : B = A⁻¹ := by
    rw [← Matrix.one_mul B, ← Matrix.nonsing_inv_mul A hA, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul A hA]

/-- Pure block-matrix determinant formula when the `(1,2)` block is a scalar multiple `c • 1`
and the diagonal blocks `A` and `D` commute: `(fromBlocks A (c • 1) C D).det = (A * D - c • C).det`.
Holds for all `p : ℕ` and all `c : ℂ` (zero or nonzero), without requiring `A` or `D` invertible. -/
lemma det_fromBlocks_scalar12 {p : ℕ} (A C D : Matrix (Fin p) (Fin p) ℂ) (c : ℂ)
    (hAD : A * D = D * A) :
    (Matrix.fromBlocks A (c • (1 : Matrix (Fin p) (Fin p) ℂ)) C D).det =
      (A * D - c • C).det := by
  by_cases hc : c = 0
  · subst hc
    simp [det_fromBlocks_zero₁₂, det_mul]
  · let Iₚ : Matrix (Fin p) (Fin p) ℂ := 1
    let L : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := fromBlocks Iₚ 0 (-(c⁻¹ • D)) Iₚ
    let J : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := fromBlocks 0 Iₚ (-Iₚ) 0
    have hL : L.det = 1 := by simp [L, Iₚ]
    have hJ : J.det = 1 := by
      have hJ_fac : J = fromBlocks Iₚ Iₚ 0 Iₚ * fromBlocks Iₚ 0 (-Iₚ) Iₚ * fromBlocks Iₚ Iₚ 0 Iₚ := by
        simp [J, Iₚ, fromBlocks_multiply]
      rw [hJ_fac, det_mul, det_mul]
      simp [Iₚ]
    have hprod : L * fromBlocks A (c • Iₚ) C D * J =
        fromBlocks (-(c • Iₚ)) A 0 (C - c⁻¹ • (D * A)) := by
      have h1 : L * fromBlocks A (c • Iₚ) C D =
          fromBlocks A (c • Iₚ) (C - c⁻¹ • (D * A)) 0 := by
        simp only [L, Iₚ, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
          Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_neg, smul_smul,
          mul_inv_cancel₀ hc, one_smul, neg_add_cancel]
        congr 1
        abel
      rw [h1]
      simp only [J, Iₚ, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg,
        add_zero, zero_add, neg_zero]
    have hdet := congrArg Matrix.det hprod
    rw [det_mul, det_mul, hL, hJ, one_mul, mul_one, det_fromBlocks_zero₂₁, ← det_mul] at hdet
    rw [hdet]
    congr 1
    simp only [Iₚ, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
      smul_smul, mul_inv_cancel₀ hc, one_smul, hAD]
    abel

/-! ## Section 1: Finite Chiral Block Matrices — General Sign/Phase Classification -/

section ChiralBlocks

variable {a b : ℕ}

/-- Chiral block operator `sA • A + sm • m • exp(i α G)` with anti-Hermitian off-diagonal part
on `Fin a ⊕ Fin b`,
with grading `G = T001_109.grading a b = diag(-I_a, +I_b)` and index `ν = (b : ℤ) - a`.
When `sA = sm = 1`, this coincides identically with `T001_109.block W (mass m α)`. -/
def chiralBlock (W : Matrix (Fin a) (Fin b) ℂ) (sA sm : ℤˣ) (m α : ℝ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ :=
  fromBlocks ((signC sm * conj (mass m α)) • (1 : Matrix (Fin a) (Fin a) ℂ))
    (signC sA • W) (-(signC sA • Wᴴ))
    ((signC sm * mass m α) • (1 : Matrix (Fin b) (Fin b) ℂ))

lemma chiralBlock_one_one (W : Matrix (Fin a) (Fin b) ℂ) (m α : ℝ) :
    chiralBlock W 1 1 m α = T001_109.block W (mass m α) := by
  simp [chiralBlock, T001_109.block, signC]

lemma chiralBlock_eq_block (W : Matrix (Fin a) (Fin b) ℂ) (sA sm : ℤˣ) (m α : ℝ) :
    chiralBlock W sA sm m α = T001_109.block (signC sA • W) (mass (signR sm * m) α) := by
  unfold chiralBlock T001_109.block mass
  have hconj : conj ((signR sm * m : ℝ) * Complex.exp (↑α * Complex.I)) =
      signC sm * conj (↑m * Complex.exp (↑α * Complex.I)) := by
    rw [Complex.ofReal_mul, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      signR_ofReal]
    ring
  have hmass : ((signR sm * m : ℝ) : ℂ) * Complex.exp (↑α * Complex.I) =
      signC sm * (↑m * Complex.exp (↑α * Complex.I)) := by
    rw [Complex.ofReal_mul, signR_ofReal]; ring
  rw [hconj, hmass, conjTranspose_smul, Complex.star_def, signC_conj]

/-- **Independence of operator sign `sA`:** flipping `A ↦ -A` leaves `det(sA • A + sm • m • e^{iαG})`
strictly invariant for every `W, sm, m, α` (conjugation by `grading a b`). -/
theorem chiralBlock_det_indep_sA (W : Matrix (Fin a) (Fin b) ℂ) (sA sm : ℤˣ) (m α : ℝ) :
    (chiralBlock W sA sm m α).det = (chiralBlock W 1 sm m α).det := by
  rcases Int.units_eq_one_or sA with rfl | rfl
  · rfl
  · have hG : grading a b * chiralBlock W (-1) sm m α * grading a b = chiralBlock W 1 sm m α := by
      simp [grading, chiralBlock, signC, fromBlocks_multiply]
    have hG2 : (grading a b).det * (grading a b).det = 1 := by
      rw [← det_mul]
      have : grading a b * grading a b = 1 := by
        simp [grading, fromBlocks_multiply, fromBlocks_one]
      rw [this, det_one]
    have hd := congrArg Matrix.det hG
    rw [det_mul, det_mul, mul_right_comm, hG2, one_mul] at hd
    exact hd

/-- **Exact determinant formula for `chiralBlock`** (for any `m ≠ 0`, arbitrary `sA, sm : ℤˣ`, `α : ℝ`):
the operator sign `sA` drops out completely, `det ≠ 0` always, and the phase/sign is
`(sm * realSignUnit m)^ν * exp(i α ν)` times the strictly positive modulus. -/
theorem chiralBlock_det_polar (W : Matrix (Fin a) (Fin b) ℂ) (sA sm : ℤˣ)
    {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    (chiralBlock W sA sm m α).det =
      signC (sm * realSignUnit m) ^ ((b : ℤ) - a) *
        Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a)) *
        (‖(chiralBlock W 1 1 |m| 0).det‖ : ℂ) ∧
    0 < ‖(chiralBlock W 1 1 |m| 0).det‖ := by
  rw [chiralBlock_det_indep_sA, chiralBlock_eq_block]
  simp only [signC, Units.val_one, Int.cast_one, one_smul]
  have habs_pos : 0 < |m| := abs_pos.mpr hm
  have hsm_eq : signR sm * m = signR (sm * realSignUnit m) * |m| := by
    have h := realSignUnit_mul_abs hm
    have hmul : signR (sm * realSignUnit m) = signR sm * signR (realSignUnit m) := by
      simp [signR]
    rw [hmul, mul_assoc, h]
  rw [hsm_eq]
  have hnorm_pos : 0 < ‖(chiralBlock W 1 1 |m| 0).det‖ := by
    rw [chiralBlock_one_one]
    exact norm_pos_iff.mpr (det_mass_ne W habs_pos.ne' 0)
  refine ⟨?_, hnorm_pos⟩
  have hpos_det : (T001_109.block W (mass |m| α)).det =
      Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a)) *
        (‖(chiralBlock W 1 1 |m| 0).det‖ : ℂ) := by
    rw [det_phase W habs_pos α, chiralBlock_one_one]
    have hnorm_eq : ‖(T001_109.block W (mass |m| α)).det‖ = ‖(T001_109.block W (mass |m| 0)).det‖ := by
      rw [det_mass W habs_pos.ne' α, det_mass W habs_pos.ne' 0]
      have he : ‖Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a))‖ = 1 := by
        rw [mul_right_comm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
      simp [he]
    rw [hnorm_eq, mul_comm]
  rcases Int.units_eq_one_or (sm * realSignUnit m) with hs | hs
  · rw [hs]
    simp only [signR, Units.val_one, Int.cast_one, one_mul, _root_.one_zpow]
    exact hpos_det
  · rw [hs]
    simp only [signR, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul]
    rw [neg_mass W habs_pos.ne' α, hpos_det]
    have hpow : (-1 : ℂ) ^ (a + b) = (-1 : ℂ) ^ ((b : ℤ) - a) := by
      simpa [signC] using signC_pow_eq_zpow_sub (-1) a b
    rw [hpow]
    ring

/-- For nonzero mass, the determinant of `chiralBlock` is nonzero for every angle and sign choice. -/
theorem chiralBlock_det_ne_zero (W : Matrix (Fin a) (Fin b) ℂ) (sA sm : ℤˣ)
    {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    (chiralBlock W sA sm m α).det ≠ 0 := by
  obtain ⟨hpol, hpos⟩ := chiralBlock_det_polar W sA sm hm α
  rw [hpol]
  exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (signC_ne_zero _)) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr hpos.ne')

/-- **Overall sign multiplier on `chiralBlock`:** multiplying the entire operator by `ε : ℤˣ`
contributes `ε^(a + b) = ε^(b - a) = ε^ν`. -/
theorem chiralBlock_overall_sign (W : Matrix (Fin a) (Fin b) ℂ) (ε sA sm : ℤˣ) (m α : ℝ) :
    (signC ε • chiralBlock W sA sm m α).det =
      signC ε ^ ((b : ℤ) - a) * (chiralBlock W sA sm m α).det := by
  rw [det_smul, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, signC_pow_eq_zpow_sub]

/-- **Regulated same-operator determinant ratio (`Ratio A1`):**
for any `m ≠ 0`, `M ≠ 0`, arbitrary signs `ε₁, ε₂, sA₁, sA₂, sm, sM : ℤˣ`, and phases `α, β : ℝ`:
the operator signs `sA₁, sA₂` drop out, the denominator is nonzero, and the exact ratio equals
`(ε₁ ε₂ sm sM sgn(m M))^ν * exp(i (α - β) ν)` times a strictly positive real modulus. -/
theorem chiralBlock_regulated_ratio (W : Matrix (Fin a) (Fin b) ℂ)
    (ε₁ ε₂ sA₁ sA₂ sm sM : ℤˣ) {m M : ℝ} (hm : m ≠ 0) (hM : M ≠ 0) (α β : ℝ) :
    (signC ε₁ • chiralBlock W sA₁ sm m α).det /
        (signC ε₂ • chiralBlock W sA₂ sM M β).det =
      signC (ε₁ * ε₂ * sm * sM * realSignUnit (m * M)) ^ ((b : ℤ) - a) *
        Complex.exp (((α - β : ℝ) : ℂ) * Complex.I * ((b : ℂ) - a)) *
        ((‖(chiralBlock W 1 1 |m| 0).det‖ / ‖(chiralBlock W 1 1 |M| 0).det‖ : ℝ) : ℂ) ∧
    0 < ‖(chiralBlock W 1 1 |m| 0).det‖ / ‖(chiralBlock W 1 1 |M| 0).det‖ := by
  obtain ⟨hm_pol, hm_pos⟩ := chiralBlock_det_polar W sA₁ sm hm α
  obtain ⟨hM_pol, hM_pos⟩ := chiralBlock_det_polar W sA₂ sM hM β
  refine ⟨?_, div_pos hm_pos hM_pos⟩
  rw [chiralBlock_overall_sign, chiralBlock_overall_sign, hm_pol, hM_pol]
  have hexp : Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a)) /
      Complex.exp ((β : ℂ) * Complex.I * ((b : ℂ) - a)) =
      Complex.exp (((α - β : ℝ) : ℂ) * Complex.I * ((b : ℂ) - a)) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have hsgn : signC ε₁ ^ ((b : ℤ) - a) * signC (sm * realSignUnit m) ^ ((b : ℤ) - a) /
      (signC ε₂ ^ ((b : ℤ) - a) * signC (sM * realSignUnit M) ^ ((b : ℤ) - a)) =
      signC (ε₁ * ε₂ * sm * sM * realSignUnit (m * M)) ^ ((b : ℤ) - a) := by
    rw [div_eq_mul_inv, mul_inv, signC_zpow_inv, signC_zpow_inv,
      realSignUnit_mul hm hM]
    simp only [signC_mul, mul_zpow]
    ring
  rw [Complex.ofReal_div]
  calc (signC ε₁ ^ ((b : ℤ) - a) *
        (signC (sm * realSignUnit m) ^ ((b : ℤ) - a) *
          Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a)) *
          (‖(chiralBlock W 1 1 |m| 0).det‖ : ℂ))) /
      (signC ε₂ ^ ((b : ℤ) - a) *
        (signC (sM * realSignUnit M) ^ ((b : ℤ) - a) *
          Complex.exp ((β : ℂ) * Complex.I * ((b : ℂ) - a)) *
          (‖(chiralBlock W 1 1 |M| 0).det‖ : ℂ)))
      = (signC ε₁ ^ ((b : ℤ) - a) * signC (sm * realSignUnit m) ^ ((b : ℤ) - a) /
          (signC ε₂ ^ ((b : ℤ) - a) * signC (sM * realSignUnit M) ^ ((b : ℤ) - a))) *
        (Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a)) /
          Complex.exp ((β : ℂ) * Complex.I * ((b : ℂ) - a))) *
        ((‖(chiralBlock W 1 1 |m| 0).det‖ : ℂ) / (‖(chiralBlock W 1 1 |M| 0).det‖ : ℂ)) := by ring
    _ = _ := by rw [hsgn, hexp]

/-- **Same-sign regulator corollary:** when `ε₁ = ε₂`, `sm = sM`, `0 < m * M`, and `α = β = 0`,
the regulated determinant ratio is strictly real and positive for EVERY index `ν = b - a` and
BOTH overall signs `ε₁ = ±1` and BOTH operator signs `sA₁, sA₂ = ±1`. -/
theorem chiralBlock_regulated_ratio_same_sign_pos (W : Matrix (Fin a) (Fin b) ℂ)
    (ε sA₁ sA₂ sm : ℤˣ) {m M : ℝ} (hmM : 0 < m * M) :
    let R := (signC ε • chiralBlock W sA₁ sm m 0).det /
      (signC ε • chiralBlock W sA₂ sm M 0).det
    R.im = 0 ∧ 0 < R.re := by
  have hm : m ≠ 0 := fun h => by simp [h] at hmM
  have hM : M ≠ 0 := fun h => by simp [h] at hmM
  obtain ⟨hrat, hpos⟩ := chiralBlock_regulated_ratio W ε ε sA₁ sA₂ sm sm hm hM 0 0
  have hunit : ε * ε * sm * sm * realSignUnit (m * M) = 1 := by
    have hε : ε * ε = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
    have hsm : sm * sm = 1 := by rcases Int.units_eq_one_or sm with rfl | rfl <;> decide
    have hrs : realSignUnit (m * M) = 1 := by simp [realSignUnit, hmM]
    rw [hε, one_mul, hrs, mul_one, hsm]
  dsimp only
  rw [hrat, hunit]
  simp only [signC, Units.val_one, Int.cast_one, _root_.one_zpow, sub_self, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_mul]
  exact ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩

/-- **Opposite-sign regulator corollary:** when `ε₁ = ε₂`, `sm = -sM`, `0 < m`, `0 < M`, `β = 0`,
the regulated determinant ratio carries `(-1)^ν * exp(i α ν)` times a strictly positive real modulus. -/
theorem chiralBlock_regulated_ratio_opposite_mass_sign (W : Matrix (Fin a) (Fin b) ℂ)
    (ε sA₁ sA₂ sm : ℤˣ) {m M : ℝ} (hm : 0 < m) (hM : 0 < M) (α : ℝ) :
    (signC ε • chiralBlock W sA₁ sm m α).det /
        (signC ε • chiralBlock W sA₂ (-sm) M 0).det =
      (-1 : ℂ) ^ ((b : ℤ) - a) * Complex.exp ((α : ℂ) * Complex.I * ((b : ℂ) - a)) *
        ((‖(chiralBlock W 1 1 |m| 0).det‖ / ‖(chiralBlock W 1 1 |M| 0).det‖ : ℝ) : ℂ) ∧
    0 < ‖(chiralBlock W 1 1 |m| 0).det‖ / ‖(chiralBlock W 1 1 |M| 0).det‖ := by
  obtain ⟨hrat, hpos⟩ := chiralBlock_regulated_ratio W ε ε sA₁ sA₂ sm (-sm) hm.ne' hM.ne' α 0
  refine ⟨?_, hpos⟩
  have hunit : ε * ε * sm * (-sm) * realSignUnit (m * M) = -1 := by
    have hε : ε * ε = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
    have hsm : sm * (-sm) = -1 := by rcases Int.units_eq_one_or sm with rfl | rfl <;> decide
    have hrs : realSignUnit (m * M) = 1 := by simp [realSignUnit, mul_pos hm hM]
    rw [hε, one_mul, hrs, mul_one, hsm]
  rw [hrat, hunit]
  simp [signC]

/-- **$N_f$-flavour product of regulated chiral block ratios:**
for nonzero real masses `m j ≠ 0` and `M j ≠ 0`, the product over `j : Fin nf` of regulated ratios
with per-flavour sign factor `s j : ℤˣ`
(`s j = ε₁ j * ε₂ j * sm j * sM j * realSignUnit (m j * M j)`) has total sign
`(∏ j, s j)^ν`, total phase `exp(i (∑ j, (α j - β j)) ν)`, and strictly positive real modulus.
In particular, if all flavours have uniform relative sign `σ₀ : ℤˣ`, the total sign is
`σ₀^(nf * ν)` (always `+1` when `σ₀ = 1` or `Even nf`, and `(-1)^ν` when `σ₀ = -1` and `Odd nf`). -/
theorem chiralBlock_regulated_product_nf (W : Matrix (Fin a) (Fin b) ℂ) (nf : ℕ)
    (ε₁ ε₂ sA₁ sA₂ sm sM : Fin nf → ℤˣ) (m M α β : Fin nf → ℝ)
    (hm : ∀ j, m j ≠ 0) (hM : ∀ j, M j ≠ 0) :
    (∏ j : Fin nf,
      (signC (ε₁ j) • chiralBlock W (sA₁ j) (sm j) (m j) (α j)).det /
      (signC (ε₂ j) • chiralBlock W (sA₂ j) (sM j) (M j) (β j)).det) =
      signC (∏ j : Fin nf, ε₁ j * ε₂ j * sm j * sM j * realSignUnit (m j * M j)) ^ ((b : ℤ) - a) *
        Complex.exp (((∑ j : Fin nf, (α j - β j) : ℝ) : ℂ) * Complex.I * ((b : ℂ) - a)) *
        ((∏ j : Fin nf, ‖(chiralBlock W 1 1 |m j| 0).det‖ /
          ‖(chiralBlock W 1 1 |M j| 0).det‖ : ℝ) : ℂ) ∧
    0 < ∏ j : Fin nf, ‖(chiralBlock W 1 1 |m j| 0).det‖ / ‖(chiralBlock W 1 1 |M j| 0).det‖ := by
  have hterm : ∀ j : Fin nf,
      (signC (ε₁ j) • chiralBlock W (sA₁ j) (sm j) (m j) (α j)).det /
      (signC (ε₂ j) • chiralBlock W (sA₂ j) (sM j) (M j) (β j)).det =
        signC (ε₁ j * ε₂ j * sm j * sM j * realSignUnit (m j * M j)) ^ ((b : ℤ) - a) *
        Complex.exp (((α j - β j : ℝ) : ℂ) * Complex.I * ((b : ℂ) - a)) *
        ((‖(chiralBlock W 1 1 |m j| 0).det‖ / ‖(chiralBlock W 1 1 |M j| 0).det‖ : ℝ) : ℂ) :=
    fun j => (chiralBlock_regulated_ratio W (ε₁ j) (ε₂ j) (sA₁ j) (sA₂ j) (sm j) (sM j)
      (hm j) (hM j) (α j) (β j)).1
  have hpos : ∀ j : Fin nf,
      0 < ‖(chiralBlock W 1 1 |m j| 0).det‖ / ‖(chiralBlock W 1 1 |M j| 0).det‖ :=
    fun j => (chiralBlock_regulated_ratio W (ε₁ j) (ε₂ j) (sA₁ j) (sA₂ j) (sm j) (sM j)
      (hm j) (hM j) (α j) (β j)).2
  refine ⟨?_, Finset.prod_pos fun j _ => hpos j⟩
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hsgn : (∏ j : Fin nf, signC (ε₁ j * ε₂ j * sm j * sM j * realSignUnit (m j * M j)) ^ ((b : ℤ) - a)) =
      signC (∏ j : Fin nf, ε₁ j * ε₂ j * sm j * sM j * realSignUnit (m j * M j)) ^ ((b : ℤ) - a) := by
    rw [signC_prod, Finset.prod_zpow]
  have hexp : (∏ j : Fin nf, Complex.exp (((α j - β j : ℝ) : ℂ) * Complex.I * ((b : ℂ) - a))) =
      Complex.exp (((∑ j : Fin nf, (α j - β j) : ℝ) : ℂ) * Complex.I * ((b : ℂ) - a)) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hsgn, hexp, Complex.ofReal_prod]

/-- **Dimension-parity lock in finite chiral blocks:** `a + b` and the index `ν = b - a` always
have the same parity (`a + b ≡ b - a (mod 2)`), so two finite chiral blocks whose indices differ
in parity (such as `ν = 0` and `ν = 1`) cannot have the same total dimension. -/
theorem chiralBlock_dim_parity (a b : ℕ) : Even (a + b) ↔ Even ((b : ℤ) - a) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ) - a, ?_⟩
    have : (a : ℤ) + b = k + k := by exact_mod_cast hk
    omega
  · rintro ⟨k, hk⟩
    refine ⟨(k + a).toNat, ?_⟩
    have hnonneg : 0 ≤ k + a := by omega
    omega

/-- **Reference-operator ratio (`Ratio A2`) with equal total dimension (`a₁ + b₁ = a₂ + b₂`):**
because `b₁ - a₁ ≡ a₁ + b₁ = a₂ + b₂ ≡ b₂ - a₂ (mod 2)`, for shared nonzero real mass `m ≠ 0` and
phase `α`, any shared overall sign `ε` and shared mass sign `sm * sgn m` cancel identically (`+1`
sign); no `(-1)^ν` factor can occur. -/
theorem chiralBlock_reference_ratio_same_dim {a₁ b₁ a₂ b₂ : ℕ} (hdim : a₁ + b₁ = a₂ + b₂)
    (W₁ : Matrix (Fin a₁) (Fin b₁) ℂ) (W₂ : Matrix (Fin a₂) (Fin b₂) ℂ)
    (ε sA₁ sA₂ sm : ℤˣ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    (signC ε • chiralBlock W₁ sA₁ sm m α).det /
        (signC ε • chiralBlock W₂ sA₂ sm m α).det =
      Complex.exp ((α : ℂ) * Complex.I * (((b₁ : ℤ) - a₁) - ((b₂ : ℤ) - a₂))) *
        ((‖(chiralBlock W₁ 1 1 |m| 0).det‖ / ‖(chiralBlock W₂ 1 1 |m| 0).det‖ : ℝ) : ℂ) ∧
    0 < ‖(chiralBlock W₁ 1 1 |m| 0).det‖ / ‖(chiralBlock W₂ 1 1 |m| 0).det‖ := by
  obtain ⟨h1, hp1⟩ := chiralBlock_det_polar W₁ sA₁ sm hm α
  obtain ⟨h2, hp2⟩ := chiralBlock_det_polar W₂ sA₂ sm hm α
  refine ⟨?_, div_pos hp1 hp2⟩
  rw [chiralBlock_overall_sign, chiralBlock_overall_sign, h1, h2]
  have heven : Even (((b₁ : ℤ) - a₁) - ((b₂ : ℤ) - a₂)) := by
    refine ⟨(b₁ : ℤ) - b₂, ?_⟩
    have : (a₁ : ℤ) + b₁ = a₂ + b₂ := by exact_mod_cast hdim
    omega
  have hε_eq : signC ε ^ ((b₁ : ℤ) - a₁) = signC ε ^ ((b₂ : ℤ) - a₂) :=
    signC_zpow_eq_of_even_sub ε heven
  have hsm_eq : signC (sm * realSignUnit m) ^ ((b₁ : ℤ) - a₁) =
      signC (sm * realSignUnit m) ^ ((b₂ : ℤ) - a₂) :=
    signC_zpow_eq_of_even_sub (sm * realSignUnit m) heven
  have h1ne : signC ε ^ ((b₂ : ℤ) - a₂) ≠ 0 := zpow_ne_zero _ (signC_ne_zero _)
  have h2ne : signC (sm * realSignUnit m) ^ ((b₂ : ℤ) - a₂) ≠ 0 := zpow_ne_zero _ (signC_ne_zero _)
  rw [hε_eq, hsm_eq, Complex.ofReal_div]
  have hexp : Complex.exp ((α : ℂ) * Complex.I * ((b₁ : ℂ) - a₁)) /
      Complex.exp ((α : ℂ) * Complex.I * ((b₂ : ℂ) - a₂)) =
      Complex.exp ((α : ℂ) * Complex.I * (((b₁ : ℤ) - a₁) - ((b₂ : ℤ) - a₂))) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  rw [← hexp]
  field_simp [h1ne, h2ne]

/-- **Unregularized different-parity ratio (`ν = 1` vs `ν = 0`):**
for `W : Fin a × Fin (a + 1)` (`N = 2a + 1` odd, `ν = 1`) and `V : Fin c × Fin c` (`N₀ = 2c` even,
`ν₀ = 0`), with `m > 0`, the ratio of `det(-D - m e^{iαG})` to `det(-D₀ - m e^{iαG₀})` has a `-1`
factor coming strictly from the extra odd dimension `(-1)^(2a + 1) = -1` (reproducing
`T001_109.det_ratio`), whereas with `det(+D + m e^{iαG})` (`ε = 1, sm = 1`) the sign is `+1`. -/
theorem chiralBlock_reference_ratio_diff_parity {c : ℕ}
    (W : Matrix (Fin a) (Fin (a + 1)) ℂ) (V : Matrix (Fin c) (Fin c) ℂ)
    (ε sA₁ sA₂ sm : ℤˣ) {m : ℝ} (hm : 0 < m) (α : ℝ) :
    (signC ε • chiralBlock W sA₁ sm m α).det /
        (signC ε • chiralBlock V sA₂ sm m α).det =
      signC (ε * sm) * Complex.exp ((α : ℂ) * Complex.I) *
        ((‖(chiralBlock W 1 1 m 0).det‖ / ‖(chiralBlock V 1 1 m 0).det‖ : ℝ) : ℂ) := by
  obtain ⟨h1, _⟩ := chiralBlock_det_polar W sA₁ sm hm.ne' α
  obtain ⟨h2, _⟩ := chiralBlock_det_polar V sA₂ sm hm.ne' α
  rw [chiralBlock_overall_sign, chiralBlock_overall_sign, h1, h2]
  have hrs : realSignUnit m = 1 := by simp [realSignUnit, hm]
  rw [hrs, mul_one, abs_of_pos hm]
  have hν1 : ((a + 1 : ℕ) : ℤ) - a = 1 := by omega
  have hν0 : (c : ℤ) - c = 0 := sub_self _
  have hν1C : ((a + 1 : ℕ) : ℂ) - a = 1 := by push_cast; ring
  have hν0C : (c : ℂ) - c = 0 := sub_self _
  rw [hν1, hν0, hν1C, hν0C, zpow_one, zpow_one, zpow_zero, zpow_zero, mul_one, mul_zero,
    Complex.exp_zero, one_mul, one_mul, signC_mul, Complex.ofReal_div]
  ring

/-- Hermitian (instead of anti-Hermitian) off-diagonal chiral block operator
`sA • A_herm + sm • m • exp(i α G)` where `A_herm = fromBlocks 0 W Wᴴ 0` satisfies `A_hermᴴ = A_herm`. -/
def hermChiralBlock (W : Matrix (Fin a) (Fin b) ℂ) (sA sm : ℤˣ) (m α : ℝ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℂ :=
  fromBlocks ((signC sm * conj (mass m α)) • (1 : Matrix (Fin a) (Fin a) ℂ))
    (signC sA • W) (signC sA • Wᴴ)
    ((signC sm * mass m α) • (1 : Matrix (Fin b) (Fin b) ℂ))

/-- **Hermitian failure-locus witness (Part A.2):**
for `a = b = 1` (`ν = 0`) and Hermitian off-diagonal block `W = (σ : ℂ) • 1` (`σ : ℝ`):
1. `det(hermChiralBlock W sA sm m α) = (m^2 - σ^2 : ℂ)` for ALL `sA, sm : ℤˣ` and ALL `α : ℝ`;
2. the determinant **vanishes identically** at `|m| = σ` (every `α, sA, sm`);
3. for `0 < m < σ < M` (even at `ν = 0, α = 0, sm = sM = 1`), the regulated ratio is **strictly
   negative** (`(m^2 - σ^2) / (M^2 - σ^2) < 0`). -/
theorem hermChiralBlock_singular_witness (σ : ℝ) (sA sm sM : ℤˣ) (m M α : ℝ) :
    let W : Matrix (Fin 1) (Fin 1) ℂ := (σ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    (hermChiralBlock W sA sm m α).det = ((m ^ 2 - σ ^ 2 : ℝ) : ℂ) ∧
    (|m| = σ → (hermChiralBlock W sA sm m α).det = 0) ∧
    (0 < m → m < σ → σ < M →
      ((hermChiralBlock W sA sm m α).det / (hermChiralBlock W sA sM M 0).det).re < 0 ∧
      ((hermChiralBlock W sA sm m α).det / (hermChiralBlock W sA sM M 0).det).im = 0) := by
  intro W
  have hdet_gen : ∀ (s1 s2 : ℤˣ) (x t : ℝ),
      (hermChiralBlock W s1 s2 x t).det = ((x ^ 2 - σ ^ 2 : ℝ) : ℂ) := by
    intro s1 s2 x t
    have hblock : hermChiralBlock W s1 s2 x t =
        fromBlocks ((signC s2 * conj (mass x t)) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          ((signC s1 * (σ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          ((signC s1 * (σ : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
          ((signC s2 * mass x t) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      unfold hermChiralBlock
      dsimp only [W]
      rw [smul_smul, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal,
        smul_smul]
    have hcomm : ((signC s2 * conj (mass x t)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          ((signC s2 * mass x t) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        ((signC s2 * mass x t) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
          ((signC s2 * conj (mass x t)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]
    rw [hblock, det_fromBlocks_scalar12 _ _ _ _ hcomm]
    simp only [Matrix.mul_smul, smul_smul, ← sub_smul,
      det_smul, det_one, Fintype.card_fin, pow_one, mul_one]
    have hm2 : (signC s2 * mass x t) * (signC s2 * conj (mass x t)) = (x : ℂ) ^ 2 := by
      have hms := mass_sq x t
      calc (signC s2 * mass x t) * (signC s2 * conj (mass x t))
          = (signC s2 * signC s2) * (mass x t * conj (mass x t)) := by ring
        _ = 1 * (x : ℂ) ^ 2 := by rw [signC_mul_self, hms]
        _ = (x : ℂ) ^ 2 := one_mul _
    have hs2 : (signC s1 * σ) * (signC s1 * σ) = (σ : ℂ) ^ 2 := by
      calc (signC s1 * σ) * (signC s1 * σ) = (signC s1 * signC s1) * (σ : ℂ) ^ 2 := by ring
        _ = (σ : ℂ) ^ 2 := by rw [signC_mul_self, one_mul]
    rw [hm2, hs2]
    push_cast; ring
  refine ⟨hdet_gen sA sm m α, fun habs => ?_, fun hm0 hmσ hσM => ?_⟩
  · rw [hdet_gen sA sm m α, ← habs, sq_abs, sub_self, Complex.ofReal_zero]
  · rw [hdet_gen sA sm m α, hdet_gen sA sM M 0, ← Complex.ofReal_div,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_neg_of_neg_of_pos (by nlinarith) (by nlinarith), rfl⟩

end ChiralBlocks

/-! ## Section 2: Finite Ginsparg–Wilson Matrices (`GWData`) -/

section GinspargWilson

/-- Data of a finite-dimensional Ginsparg–Wilson operator `D` with Hermitian involution `G`
and lattice spacing parameter `a > 0` on `ℂ^N`. -/
structure GWData (N : ℕ) where
  a : ℝ
  ha : 0 < a
  G : Matrix (Fin N) (Fin N) ℂ
  D : Matrix (Fin N) (Fin N) ℂ
  hG_herm : Gᴴ = G
  hG_sq : G * G = 1
  hGD_herm : G * D * G = Dᴴ
  hGW : G * D + D * G = (a : ℂ) • (D * G * D)

namespace GWData

variable {N : ℕ} (gw : GWData N)

/-- Unitary Cayley partner `U := 1 - a • D`. -/
def U : Matrix (Fin N) (Fin N) ℂ := 1 - (gw.a : ℂ) • gw.D

/-- Modified grading `Ghat := G * (1 - a • D)`. -/
def Ghat : Matrix (Fin N) (Fin N) ℂ := gw.G * gw.U

/-- Exponential of `i α G`: `exp(i α G) = cos α • 1 + (i sin α) • G` (exact for `G² = 1`). -/
def expIG (α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (Real.cos α : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) + (Complex.I * (Real.sin α : ℂ)) • gw.G

/-- Form B1a (projected mass, left phase): `sD • D + sm • m • exp(i α G) * (1 - (a/2) • D)`. -/
def gwOp1a (sD sm : ℤˣ) (m α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  signC sD • gw.D + (signC sm * (m : ℂ)) • (gw.expIG α * (1 - ((gw.a / 2 : ℝ) : ℂ) • gw.D))

/-- Form B1b (projected mass, right phase): `sD • D + sm • m • (1 - (a/2) • D) * exp(i α G)`. -/
def gwOp1b (sD sm : ℤˣ) (m α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  signC sD • gw.D + (signC sm * (m : ℂ)) • ((1 - ((gw.a / 2 : ℝ) : ℂ) • gw.D) * gw.expIG α)

/-- Form B1c (chiral projector form): `sD • D + sm • m • (e^{iα} P_+ P̂_+ + e^{-iα} P_- P̂_-)`. -/
def gwOp1c (sD sm : ℤˣ) (m α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  let Pplus : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℂ)) • (1 + gw.G)
  let Pminus : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℂ)) • (1 - gw.G)
  let PhatPlus : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℂ)) • (1 + gw.Ghat)
  let PhatMinus : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℂ)) • (1 - gw.Ghat)
  signC sD • gw.D + (signC sm * (m : ℂ)) •
    (Complex.exp (Complex.I * (α : ℂ)) • (Pplus * PhatPlus) +
     Complex.exp (-(Complex.I * (α : ℂ))) • (Pminus * PhatMinus))

/-- Form B2 (unprojected mass): `sD • D + sm • m • exp(i α G)`. -/
def gwOp2 (sD sm : ℤˣ) (m α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  signC sD • gw.D + (signC sm * (m : ℂ)) • gw.expIG α

/-! ### B.1 Algebraic Identities -/

lemma G_mul_D_eq_D_conjTranspose_mul_G : gw.G * gw.D = gw.Dᴴ * gw.G := by
  calc gw.G * gw.D = gw.G * gw.D * (gw.G * gw.G) := by rw [gw.hG_sq, Matrix.mul_one]
    _ = (gw.G * gw.D * gw.G) * gw.G := by simp [Matrix.mul_assoc]
    _ = gw.Dᴴ * gw.G := by rw [gw.hGD_herm]

lemma D_mul_G_eq_G_mul_D_conjTranspose : gw.D * gw.G = gw.G * gw.Dᴴ := by
  calc gw.D * gw.G = (gw.G * gw.G) * gw.D * gw.G := by rw [gw.hG_sq, Matrix.one_mul]
    _ = gw.G * (gw.G * gw.D * gw.G) := by simp [Matrix.mul_assoc]
    _ = gw.G * gw.Dᴴ := by rw [gw.hGD_herm]

lemma D_add_D_conjTranspose_eq_left : gw.D + gw.Dᴴ = (gw.a : ℂ) • (gw.Dᴴ * gw.D) := by
  have h := congrArg (gw.G * ·) gw.hGW
  simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, gw.hG_sq, Matrix.one_mul] at h
  rw [gw.hGD_herm] at h
  exact h

lemma D_add_D_conjTranspose_eq_right : gw.D + gw.Dᴴ = (gw.a : ℂ) • (gw.D * gw.Dᴴ) := by
  have h := congrArg (· * gw.G) gw.hGW
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, gw.hG_sq, Matrix.mul_one] at h
  rw [← Matrix.mul_assoc gw.G gw.D gw.G, gw.hGD_herm, add_comm] at h
  exact h

lemma D_normal : gw.Dᴴ * gw.D = gw.D * gw.Dᴴ := by
  have h1 := gw.D_add_D_conjTranspose_eq_left
  have h2 := gw.D_add_D_conjTranspose_eq_right
  have haC : (gw.a : ℂ) ≠ 0 := by exact_mod_cast gw.ha.ne'
  exact smul_right_injective _ haC (h1.symm.trans h2)

lemma G_U_G : gw.G * gw.U * gw.G = gw.Uᴴ := by
  unfold U
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, gw.hG_sq,
    Matrix.mul_smul, Matrix.smul_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal]
  rw [gw.hGD_herm]

lemma U_unitary_left : gw.Uᴴ * gw.U = 1 := by
  unfold U
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_smul]
  have h := gw.D_add_D_conjTranspose_eq_left
  calc 1 - (gw.a : ℂ) • gw.Dᴴ - ((gw.a : ℂ) • gw.D - ((gw.a : ℂ) * (gw.a : ℂ)) • (gw.Dᴴ * gw.D))
      = 1 - (gw.a : ℂ) • (gw.D + gw.Dᴴ) + (gw.a : ℂ) • ((gw.a : ℂ) • (gw.Dᴴ * gw.D)) := by
        simp only [smul_add, smul_smul]; abel
    _ = 1 := by rw [h]; abel

lemma U_unitary_right : gw.U * gw.Uᴴ = 1 :=
  matrix_mul_eq_one_comm gw.U_unitary_left

lemma Ghat_herm : gw.Ghatᴴ = gw.Ghat := by
  unfold Ghat
  rw [conjTranspose_mul, gw.hG_herm, ← gw.G_U_G, Matrix.mul_assoc, gw.hG_sq, Matrix.mul_one]

lemma Ghat_sq : gw.Ghat * gw.Ghat = 1 := by
  unfold Ghat
  calc gw.G * gw.U * (gw.G * gw.U) = (gw.G * gw.U * gw.G) * gw.U := by simp [Matrix.mul_assoc]
    _ = gw.Uᴴ * gw.U := by rw [gw.G_U_G]
    _ = 1 := gw.U_unitary_left

lemma D_Ghat_anticomm : gw.D * gw.Ghat + gw.G * gw.D = 0 := by
  unfold Ghat U
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc]
  rw [add_comm, sub_eq_add_neg, ← add_assoc, gw.hGW, add_neg_cancel]

/-- Exact matrix identity `gwOp1c = gwOp1a` on all of `ℂ^N`. -/
theorem gwOp1c_eq_gwOp1a (sD sm : ℤˣ) (m α : ℝ) :
    gw.gwOp1c sD sm m α = gw.gwOp1a sD sm m α := by
  unfold gwOp1c gwOp1a expIG
  have hGGhat : gw.G * gw.Ghat = 1 - (gw.a : ℂ) • gw.D := by
    unfold Ghat U; rw [← Matrix.mul_assoc, gw.hG_sq, Matrix.one_mul]
  have hhalf_id : ((1 / 2 : ℂ)) • (1 + gw.G * gw.Ghat) = 1 - ((gw.a / 2 : ℝ) : ℂ) • gw.D := by
    rw [hGGhat]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hhalf_G : ((1 / 2 : ℂ)) • (gw.G + gw.Ghat) =
      gw.G * (1 - ((gw.a / 2 : ℝ) : ℂ) • gw.D) := by
    unfold Ghat U
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hpp : ((1 / 2 : ℂ) • (1 + gw.G)) * ((1 / 2 : ℂ) • (1 + gw.Ghat)) =
      (1 / 4 : ℂ) • (1 + gw.G + gw.Ghat + gw.G * gw.Ghat) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hmm : ((1 / 2 : ℂ) • (1 - gw.G)) * ((1 / 2 : ℂ) • (1 - gw.Ghat)) =
      (1 / 4 : ℂ) • (1 - gw.G - gw.Ghat + gw.G * gw.Ghat) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  dsimp only
  rw [hpp, hmm]
  have hcos : Complex.exp (Complex.I * (α : ℂ)) + Complex.exp (-(Complex.I * (α : ℂ))) =
      2 * (Real.cos α : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, mul_comm (α : ℂ) Complex.I,
      show -(Complex.I * (α : ℂ)) = -((α : ℂ) * Complex.I) by ring]; ring
  have hsin : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (-(Complex.I * (α : ℂ))) =
      2 * (Complex.I * (Real.sin α : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin, mul_comm (α : ℂ) Complex.I,
      show -(Complex.I * (α : ℂ)) = -((α : ℂ) * Complex.I) by ring]
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  have hexp_lhs :
      Complex.exp (Complex.I * (α : ℂ)) • ((1 / 4 : ℂ) • (1 + gw.G + gw.Ghat + gw.G * gw.Ghat)) +
      Complex.exp (-(Complex.I * (α : ℂ))) • ((1 / 4 : ℂ) • (1 - gw.G - gw.Ghat + gw.G * gw.Ghat)) =
      (Real.cos α : ℂ) • ((1 / 2 : ℂ) • (1 + gw.G * gw.Ghat)) +
      (Complex.I * (Real.sin α : ℂ)) • ((1 / 2 : ℂ) • (gw.G + gw.Ghat)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination
      ((1 : Matrix (Fin N) (Fin N) ℂ) i j + (gw.G * gw.Ghat) i j) / 4 * hcos +
      (gw.G i j + gw.Ghat i j) / 4 * hsin
  rw [hexp_lhs, hhalf_id, hhalf_G]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]

/-- Exact adjoint-conjugacy relation `(gwOp1b sD sm m α)ᴴ = G * gwOp1a sD sm m (-α) * G`. -/
theorem gwOp1b_conjTranspose (sD sm : ℤˣ) (m α : ℝ) :
    (gw.gwOp1b sD sm m α)ᴴ = gw.G * gw.gwOp1a sD sm m (-α) * gw.G := by
  unfold gwOp1b gwOp1a
  set B : Matrix (Fin N) (Fin N) ℂ := 1 - ((gw.a / 2 : ℝ) : ℂ) • gw.D
  have hsm_conj : conj (signC sm * (m : ℂ)) = signC sm * (m : ℂ) := by
    rw [map_mul, signC_conj, Complex.conj_ofReal]
  have hB : Bᴴ = gw.G * B * gw.G := by
    simp only [B, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, gw.hG_sq,
      Matrix.mul_smul, Matrix.smul_mul, gw.hGD_herm]
  have hA : (gw.expIG α)ᴴ = gw.expIG (-α) := by
    unfold expIG
    simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_one, gw.hG_herm,
      Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    congr 2; ring
  have hAG : gw.G * gw.expIG (-α) = gw.expIG (-α) * gw.G := by
    unfold expIG
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  calc (signC sD • gw.D + (signC sm * (m : ℂ)) • (B * gw.expIG α))ᴴ
      = signC sD • gw.Dᴴ + (signC sm * (m : ℂ)) • ((gw.expIG α)ᴴ * Bᴴ) := by
        simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_mul, Complex.star_def,
          signC_conj, hsm_conj]
    _ = signC sD • (gw.G * gw.D * gw.G) +
          (signC sm * (m : ℂ)) • (gw.expIG (-α) * (gw.G * B * gw.G)) := by
        rw [← gw.hGD_herm, hA, hB]
    _ = signC sD • (gw.G * gw.D * gw.G) +
          (signC sm * (m : ℂ)) • (gw.G * (gw.expIG (-α) * B) * gw.G) := by
        congr 2
        rw [← Matrix.mul_assoc (gw.expIG (-α)) (gw.G * B) gw.G,
          ← Matrix.mul_assoc (gw.expIG (-α)) gw.G B, ← hAG,
          Matrix.mul_assoc gw.G (gw.expIG (-α)) B]
    _ = gw.G * (signC sD • gw.D + (signC sm * (m : ℂ)) • (gw.expIG (-α) * B)) * gw.G := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-! ### B.2 Exact Orthogonal Decomposition `E₀ ⊕ E_{2/a} ⊕ E_rest` & Trace/Index Identities -/

/-- The `λ = 0` eigenspace `ker D` inside `EuclideanSpace ℂ (Fin N)`. -/
def E0 : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  LinearMap.ker gw.D.toEuclideanLin

/-- The `λ = 2 / a` eigenspace `ker (D - (2 / a) • 1)` inside `EuclideanSpace ℂ (Fin N)`. -/
def E2 : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  LinearMap.ker (gw.D - ((2 / gw.a : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).toEuclideanLin

/-- Orthogonal complement of `E₀ ⊔ E_{2/a}` (the non-real spectral subspace). -/
def Erest : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := (gw.E0 ⊔ gw.E2)ᗮ

/-- The `+1` and `-1` eigenspaces of `G` inside `EuclideanSpace ℂ (Fin N)`. -/
def Gplus : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  LinearMap.ker (gw.G - 1).toEuclideanLin

def Gminus : Submodule ℂ (EuclideanSpace ℂ (Fin N)) :=
  LinearMap.ker (gw.G + 1).toEuclideanLin

/-- Zero-mode chirality counts `n_+(0)`, `n_-(0)`, total `n_0`, and index `ν_0 = n_+(0) - n_-(0)`. -/
def n0p : ℕ := Module.finrank ℂ ↥(gw.E0 ⊓ gw.Gplus)
def n0m : ℕ := Module.finrank ℂ ↥(gw.E0 ⊓ gw.Gminus)
def n0 : ℕ := gw.n0p + gw.n0m
def nu0 : ℤ := (gw.n0p : ℤ) - gw.n0m

/-- Doubler-mode (`λ = 2/a`) chirality counts `n_+(2/a)`, `n_-(2/a)`, total `n_{2/a}`, and index `ν_{2/a}`. -/
def n2p : ℕ := Module.finrank ℂ ↥(gw.E2 ⊓ gw.Gplus)
def n2m : ℕ := Module.finrank ℂ ↥(gw.E2 ⊓ gw.Gminus)
def n2 : ℕ := gw.n2p + gw.n2m
def nu2 : ℤ := (gw.n2p : ℤ) - gw.n2m

lemma toEuclideanLin_ofLp (M : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    (M.toEuclideanLin x).ofLp i = (M *ᵥ x.ofLp) i := by
  simp [Matrix.toEuclideanLin]

lemma inner_toEuclideanLin (M : Matrix (Fin N) (Fin N) ℂ)
    (x y : EuclideanSpace ℂ (Fin N)) :
    ⟪x, M.toEuclideanLin y⟫_ℂ = ⟪Mᴴ.toEuclideanLin x, y⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    toEuclideanLin_ofLp, Matrix.mulVec, Matrix.conjTranspose_apply, Complex.star_def,
    Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma toEuclideanLin_mul (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [toEuclideanLin_ofLp, Matrix.mulVec_mulVec]

lemma toEuclideanLin_one (x : EuclideanSpace ℂ (Fin N)) :
    (1 : Matrix (Fin N) (Fin N) ℂ).toEuclideanLin x = x := by
  ext i; simp

lemma toEuclideanLin_add (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  ext i; simp [toEuclideanLin_ofLp]

lemma toEuclideanLin_sub (A B : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  ext i; simp [toEuclideanLin_ofLp]

lemma toEuclideanLin_smul (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (x : EuclideanSpace ℂ (Fin N)) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  ext i; simp [toEuclideanLin_ofLp]

lemma mem_E0_iff (x : EuclideanSpace ℂ (Fin N)) :
    x ∈ gw.E0 ↔ gw.D.toEuclideanLin x = 0 := Iff.rfl

lemma mem_E2_iff (x : EuclideanSpace ℂ (Fin N)) :
    x ∈ gw.E2 ↔ gw.D.toEuclideanLin x = ((2 / gw.a : ℝ) : ℂ) • x := by
  simp only [E2, LinearMap.mem_ker, toEuclideanLin_sub, toEuclideanLin_smul,
    toEuclideanLin_one, sub_eq_zero]

lemma mem_Gplus_iff (x : EuclideanSpace ℂ (Fin N)) :
    x ∈ gw.Gplus ↔ gw.G.toEuclideanLin x = x := by
  simp only [Gplus, LinearMap.mem_ker, toEuclideanLin_sub, toEuclideanLin_one, sub_eq_zero]

lemma mem_Gminus_iff (x : EuclideanSpace ℂ (Fin N)) :
    x ∈ gw.Gminus ↔ gw.G.toEuclideanLin x = -x := by
  simp only [Gminus, LinearMap.mem_ker, toEuclideanLin_add, toEuclideanLin_one,
    add_eq_zero_iff_eq_neg]

lemma D_conjTranspose_eq_zero_of_mem_E0 {x : EuclideanSpace ℂ (Fin N)} (hx : x ∈ gw.E0) :
    gw.Dᴴ.toEuclideanLin x = 0 := by
  have h := congrArg (fun M => M.toEuclideanLin x) gw.D_add_D_conjTranspose_eq_left
  rw [toEuclideanLin_add, toEuclideanLin_smul, toEuclideanLin_mul,
    (gw.mem_E0_iff x).mp hx, zero_add, map_zero, smul_zero] at h
  exact h

lemma D_conjTranspose_eq_of_mem_E2 {x : EuclideanSpace ℂ (Fin N)} (hx : x ∈ gw.E2) :
    gw.Dᴴ.toEuclideanLin x = ((2 / gw.a : ℝ) : ℂ) • x := by
  have h := congrArg (fun M => M.toEuclideanLin x) gw.D_add_D_conjTranspose_eq_left
  rw [toEuclideanLin_add, toEuclideanLin_smul, toEuclideanLin_mul,
    (gw.mem_E2_iff x).mp hx, map_smul, smul_smul] at h
  have haC : (gw.a : ℂ) ≠ 0 := by exact_mod_cast gw.ha.ne'
  have hmul : (gw.a : ℂ) * ((2 / gw.a : ℝ) : ℂ) = 2 := by
    push_cast; field_simp [haC]
  rw [hmul] at h
  have h3 : (2 : ℂ) • gw.Dᴴ.toEuclideanLin x - gw.Dᴴ.toEuclideanLin x = gw.Dᴴ.toEuclideanLin x := by
    rw [two_smul, add_sub_cancel_right]
  rw [← h3, ← h, add_sub_cancel_right]

lemma E0_G_inv {x : EuclideanSpace ℂ (Fin N)} (hx : x ∈ gw.E0) :
    gw.G.toEuclideanLin x ∈ gw.E0 := by
  rw [gw.mem_E0_iff, ← toEuclideanLin_mul, gw.D_mul_G_eq_G_mul_D_conjTranspose,
    toEuclideanLin_mul, gw.D_conjTranspose_eq_zero_of_mem_E0 hx, map_zero]

lemma E2_G_inv {x : EuclideanSpace ℂ (Fin N)} (hx : x ∈ gw.E2) :
    gw.G.toEuclideanLin x ∈ gw.E2 := by
  rw [gw.mem_E2_iff, ← toEuclideanLin_mul, gw.D_mul_G_eq_G_mul_D_conjTranspose,
    toEuclideanLin_mul, gw.D_conjTranspose_eq_of_mem_E2 hx, map_smul]

lemma E0_ortho_E2 : ∀ x ∈ gw.E0, ∀ y ∈ gw.E2, ⟪x, y⟫_ℂ = 0 := by
  intro x hx y hy
  have h2a : ((2 / gw.a : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos two_pos gw.ha).ne'
  have h1 : ((2 / gw.a : ℝ) : ℂ) * ⟪x, y⟫_ℂ = 0 := by
    rw [← inner_smul_right, ← (gw.mem_E2_iff y).mp hy, inner_toEuclideanLin,
      gw.D_conjTranspose_eq_zero_of_mem_E0 hx, inner_zero_left]
  exact (mul_eq_zero.mp h1).resolve_left h2a

lemma Erest_D_inv {x : EuclideanSpace ℂ (Fin N)} (hx : x ∈ gw.Erest) :
    gw.D.toEuclideanLin x ∈ gw.Erest := by
  rw [Erest, Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [Submodule.mem_sup] at hu
  rcases hu with ⟨u0, hu0, u2, hu2, rfl⟩
  rw [inner_toEuclideanLin]
  have hDhu : gw.Dᴴ.toEuclideanLin (u0 + u2) ∈ gw.E0 ⊔ gw.E2 := by
    rw [map_add, gw.D_conjTranspose_eq_zero_of_mem_E0 hu0, zero_add,
      gw.D_conjTranspose_eq_of_mem_E2 hu2]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ hu2)
  exact hx _ hDhu

lemma Erest_G_inv {x : EuclideanSpace ℂ (Fin N)} (hx : x ∈ gw.Erest) :
    gw.G.toEuclideanLin x ∈ gw.Erest := by
  rw [Erest, Submodule.mem_orthogonal] at hx ⊢
  intro u hu
  rw [Submodule.mem_sup] at hu
  rcases hu with ⟨u0, hu0, u2, hu2, rfl⟩
  rw [inner_toEuclideanLin, gw.hG_herm]
  have hGu : gw.G.toEuclideanLin (u0 + u2) ∈ gw.E0 ⊔ gw.E2 := by
    rw [map_add]
    exact Submodule.add_mem_sup (gw.E0_G_inv hu0) (gw.E2_G_inv hu2)
  exact hx _ hGu

lemma Gplus_ortho_Gminus : ∀ x ∈ gw.Gplus, ∀ y ∈ gw.Gminus, ⟪x, y⟫_ℂ = 0 := by
  intro x hx y hy
  have h1 : ⟪x, y⟫_ℂ = -⟪x, y⟫_ℂ := by
    calc ⟪x, y⟫_ℂ = ⟪gw.G.toEuclideanLin x, y⟫_ℂ := by rw [(gw.mem_Gplus_iff x).mp hx]
      _ = ⟪x, gw.G.toEuclideanLin y⟫_ℂ := by
        rw [← gw.hG_herm, ← inner_toEuclideanLin, gw.hG_herm]
      _ = ⟪x, -y⟫_ℂ := by rw [(gw.mem_Gminus_iff y).mp hy]
      _ = -⟪x, y⟫_ℂ := inner_neg_right x y
  linear_combination h1 / 2

lemma submodule_split_G (S : Submodule ℂ (EuclideanSpace ℂ (Fin N)))
    (hS : ∀ x ∈ S, gw.G.toEuclideanLin x ∈ S) :
    (S ⊓ gw.Gplus) ⊔ (S ⊓ gw.Gminus) = S := by
  apply le_antisymm
  · exact sup_le inf_le_left inf_le_left
  · intro x hx
    have hGx : gw.G.toEuclideanLin x ∈ S := hS x hx
    have hGGx : gw.G.toEuclideanLin (gw.G.toEuclideanLin x) = x := by
      rw [← toEuclideanLin_mul, gw.hG_sq, toEuclideanLin_one]
    have hp : ((1 / 2 : ℂ)) • (x + gw.G.toEuclideanLin x) ∈ S ⊓ gw.Gplus := by
      refine ⟨S.smul_mem _ (S.add_mem hx hGx), ?_⟩
      change _ ∈ gw.Gplus
      rw [gw.mem_Gplus_iff, map_smul, map_add, hGGx, add_comm]
    have hm : ((1 / 2 : ℂ)) • (x - gw.G.toEuclideanLin x) ∈ S ⊓ gw.Gminus := by
      refine ⟨S.smul_mem _ (S.sub_mem hx hGx), ?_⟩
      change _ ∈ gw.Gminus
      rw [gw.mem_Gminus_iff, map_smul, map_sub, hGGx, ← smul_neg, neg_sub]
    have hsum : ((1 / 2 : ℂ)) • (x + gw.G.toEuclideanLin x) +
        ((1 / 2 : ℂ)) • (x - gw.G.toEuclideanLin x) = x := by
      ext i; simp; ring
    rw [← hsum]
    exact Submodule.add_mem_sup hp hm

lemma conj_one {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix (Fin N) ι ℂ}
    (hQl : Qᴴ * Q = 1) : Qᴴ * (1 : Matrix (Fin N) (Fin N) ℂ) * Q = 1 := by
  rw [Matrix.mul_one, hQl]

lemma conj_add {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix (Fin N) ι ℂ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    Qᴴ * (A + B) * Q = Qᴴ * A * Q + Qᴴ * B * Q := by
  rw [Matrix.mul_add, Matrix.add_mul]

lemma conj_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix (Fin N) ι ℂ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    Qᴴ * (A - B) * Q = Qᴴ * A * Q - Qᴴ * B * Q := by
  rw [Matrix.mul_sub, Matrix.sub_mul]

lemma conj_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix (Fin N) ι ℂ)
    (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Qᴴ * (c • A) * Q = c • (Qᴴ * A * Q) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

lemma conj_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix (Fin N) ι ℂ}
    (hQr : Q * Qᴴ = 1) (A B : Matrix (Fin N) (Fin N) ℂ) :
    Qᴴ * (A * B) * Q = (Qᴴ * A * Q) * (Qᴴ * B * Q) := by
  calc Qᴴ * (A * B) * Q = Qᴴ * (A * (1 * B)) * Q := by rw [Matrix.one_mul]
    _ = Qᴴ * (A * ((Q * Qᴴ) * B)) * Q := by rw [hQr]
    _ = (Qᴴ * A * Q) * (Qᴴ * B * Q) := by simp only [Matrix.mul_assoc]

lemma conj_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix (Fin N) ι ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    Qᴴ * Aᴴ * Q = (Qᴴ * A * Q)ᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma fromBlocks_diag_one {α β : Type*} [DecidableEq α] [DecidableEq β] :
    (1 : Matrix (α ⊕ β) (α ⊕ β) ℂ) = fromBlocks 1 0 0 1 :=
  fromBlocks_one.symm

lemma fromBlocks_diag_mul {α β : Type*} [Fintype α] [Fintype β]
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    fromBlocks A₁ 0 0 B₁ * fromBlocks A₂ 0 0 B₂ = fromBlocks (A₁ * A₂) 0 0 (B₁ * B₂) := by
  simp [fromBlocks_multiply]

lemma fromBlocks_diag_add {α β : Type*}
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    fromBlocks A₁ 0 0 B₁ + fromBlocks A₂ 0 0 B₂ = fromBlocks (A₁ + A₂) 0 0 (B₁ + B₂) := by
  simp [fromBlocks_add]

lemma fromBlocks_sub_eq {α β : Type*}
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix α β ℂ)
    (C₁ C₂ : Matrix β α ℂ) (D₁ D₂ : Matrix β β ℂ) :
    fromBlocks A₁ B₁ C₁ D₁ - fromBlocks A₂ B₂ C₂ D₂ =
      fromBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext (i | i) (j | j) <;> simp

lemma fromBlocks_diag_sub {α β : Type*}
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    fromBlocks A₁ 0 0 B₁ - fromBlocks A₂ 0 0 B₂ = fromBlocks (A₁ - A₂) 0 0 (B₁ - B₂) := by
  rw [fromBlocks_sub_eq, sub_zero, sub_zero]

lemma dotProduct_star_conjTranspose_mul {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℂ) (v : β → ℂ) :
    star v ⬝ᵥ ((Aᴴ * A) *ᵥ v) = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec]
  congr 1
  ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]

lemma posDef_of_dotProduct_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hH : M.IsHermitian) (hpos : ∀ v : Fin n → ℂ, v ≠ 0 → 0 < star v ⬝ᵥ (M *ᵥ v)) :
    M.PosDef := by
  refine ⟨hH, fun u hu => ?_⟩
  have hv : (u : Fin n → ℂ) ≠ 0 := fun h0 => hu (Finsupp.ext fun k => congrFun h0 k)
  have hsum : (u.sum fun i xi => u.sum fun j xj => star xi * M i j * xj) =
      star (u : Fin n → ℂ) ⬝ᵥ (M *ᵥ (u : Fin n → ℂ)) := by
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun j => by simp)]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  exact hpos u hv

/-- Algebraic extraction of `Z0 = -Y0ᴴ`, `X0.PosDef`, `(1 - X0).PosDef`, `X0 * Y0 = Y0 * W0`,
`Y0 * Y0ᴴ = X0 * (1 - X0)`, and `p = q` on the non-real GW block `Prest`. -/
lemma gw_rest_block_props {p q : ℕ}
    (X0 : Matrix (Fin p) (Fin p) ℂ) (Y0 : Matrix (Fin p) (Fin q) ℂ)
    (Z0 : Matrix (Fin q) (Fin p) ℂ) (W0 : Matrix (Fin q) (Fin q) ℂ)
    (hPrest_G : fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ) *
      fromBlocks X0 Y0 Z0 W0 *
      fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ) =
      (fromBlocks X0 Y0 Z0 W0)ᴴ)
    (hPrest_quad : fromBlocks X0 Y0 Z0 W0 + (fromBlocks X0 Y0 Z0 W0)ᴴ =
      (2 : ℂ) • ((fromBlocks X0 Y0 Z0 W0)ᴴ * fromBlocks X0 Y0 Z0 W0))
    (hPrest_quad_r : fromBlocks X0 Y0 Z0 W0 + (fromBlocks X0 Y0 Z0 W0)ᴴ =
      (2 : ℂ) • (fromBlocks X0 Y0 Z0 W0 * (fromBlocks X0 Y0 Z0 W0)ᴴ))
    (hPrest_ker : ∀ u : Fin p ⊕ Fin q → ℂ, fromBlocks X0 Y0 Z0 W0 *ᵥ u = 0 → u = 0)
    (hOneSubPrest_ker : ∀ u : Fin p ⊕ Fin q → ℂ, (1 - fromBlocks X0 Y0 Z0 W0) *ᵥ u = 0 → u = 0) :
    Z0 = -Y0ᴴ ∧ X0.PosDef ∧ (1 - X0).PosDef ∧ X0 * Y0 = Y0 * W0 ∧
      Y0 * Y0ᴴ = X0 * (1 - X0) ∧ p = q := by
  let Prest := fromBlocks X0 Y0 Z0 W0
  have hX0_herm : X0ᴴ = X0 := by
    ext i j
    have hij := congrFun (congrFun hPrest_G (.inl i)) (.inl j)
    simpa [fromBlocks_multiply, fromBlocks_conjTranspose] using hij.symm
  have hW0_herm : W0ᴴ = W0 := by
    ext i j
    have hij := congrFun (congrFun hPrest_G (.inr i)) (.inr j)
    simpa [fromBlocks_multiply, fromBlocks_conjTranspose] using hij.symm
  have hZ0_eq : Z0 = -Y0ᴴ := by
    ext i j
    have hij := congrFun (congrFun hPrest_G (.inr i)) (.inl j)
    simp only [fromBlocks_multiply, fromBlocks_conjTranspose,
      Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, fromBlocks_apply₂₁, Matrix.neg_apply] at hij
    exact neg_eq_iff_eq_neg.mp hij
  have hX0_quad : X0 = X0 * X0 + Y0 * Y0ᴴ := by
    have h11 : X0 + X0ᴴ = (2 : ℂ) • (X0 * X0ᴴ + Y0 * Y0ᴴ) := by
      ext i j
      have hij := congrFun (congrFun hPrest_quad_r (.inl i)) (.inl j)
      simpa [fromBlocks_add, fromBlocks_conjTranspose, fromBlocks_multiply,
        fromBlocks_smul] using hij
    rw [hX0_herm] at h11
    ext i j
    have hij := congrFun (congrFun h11 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination hij / 2
  have hW0_quad : W0 = W0 * W0 + Y0ᴴ * Y0 := by
    have h22 : W0 + W0ᴴ = (2 : ℂ) • (Y0ᴴ * Y0 + W0ᴴ * W0) := by
      ext i j
      have hij := congrFun (congrFun hPrest_quad (.inr i)) (.inr j)
      simpa [hZ0_eq, fromBlocks_add, fromBlocks_conjTranspose, fromBlocks_multiply,
        fromBlocks_smul] using hij
    rw [hW0_herm] at h22
    ext i j
    have hij := congrFun (congrFun h22 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    linear_combination hij / 2
  have hXY_eq : X0 * Y0 = Y0 * W0 := by
    have h12 : Y0 + Z0ᴴ = (2 : ℂ) • (X0ᴴ * Y0 + Z0ᴴ * W0) := by
      ext i j
      have hij := congrFun (congrFun hPrest_quad (.inl i)) (.inr j)
      simpa [fromBlocks_add, fromBlocks_conjTranspose, fromBlocks_multiply,
        fromBlocks_smul] using hij
    rw [hZ0_eq, conjTranspose_neg, conjTranspose_conjTranspose, add_neg_cancel, hX0_herm,
      Matrix.neg_mul] at h12
    ext i j
    have hij := congrFun (congrFun h12 i) j
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply,
      smul_eq_mul] at hij
    linear_combination -hij / 2
  have hPP_diag : Prestᴴ * Prest = fromBlocks X0 0 0 W0 := by
    have h2 : (2 : ℂ) • (Prestᴴ * Prest) = (2 : ℂ) • fromBlocks X0 0 0 W0 := by
      rw [← hPrest_quad]
      simp only [fromBlocks_conjTranspose, fromBlocks_add, hX0_herm, hW0_herm, hZ0_eq,
        conjTranspose_neg, conjTranspose_conjTranspose, add_neg_cancel, neg_add_cancel]
      ext (i | i) (j | j) <;> simp [two_mul]
    exact smul_right_injective _ two_ne_zero h2
  have h1PP_diag : (1 - Prest)ᴴ * (1 - Prest) = fromBlocks (1 - X0) 0 0 (1 - W0) := by
    calc (1 - Prest)ᴴ * (1 - Prest)
        = 1 - (Prest + Prestᴴ) + Prestᴴ * Prest := by
          simp only [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one]
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
      _ = 1 - (2 : ℂ) • (Prestᴴ * Prest) + Prestᴴ * Prest := by rw [hPrest_quad]
      _ = 1 - Prestᴴ * Prest := by
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = fromBlocks (1 - X0) 0 0 (1 - W0) := by
          rw [hPP_diag, fromBlocks_diag_one, fromBlocks_diag_sub]
  have hX0_posDef : X0.PosDef := by
    refine posDef_of_dotProduct_pos hX0_herm fun u hu => ?_
    have hne : Prest *ᵥ Sum.elim u (0 : Fin q → ℂ) ≠ 0 := fun h0 =>
      hu (by have := hPrest_ker _ h0; ext k; exact congrFun this (.inl k))
    have hdot : star u ⬝ᵥ (X0 *ᵥ u) =
        star (Prest *ᵥ Sum.elim u (0 : Fin q → ℂ)) ⬝ᵥ (Prest *ᵥ Sum.elim u (0 : Fin q → ℂ)) := by
      rw [← dotProduct_star_conjTranspose_mul, hPP_diag, fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    exact Matrix.dotProduct_star_self_pos_iff.mpr hne
  have hOneSubX0_posDef : (1 - X0).PosDef := by
    refine posDef_of_dotProduct_pos
      (by simp only [IsHermitian, conjTranspose_sub, conjTranspose_one, hX0_herm]) fun u hu => ?_
    have hne : (1 - Prest) *ᵥ Sum.elim u (0 : Fin q → ℂ) ≠ 0 := fun h0 =>
      hu (by have := hOneSubPrest_ker _ h0; ext k; exact congrFun this (.inl k))
    have hdot : star u ⬝ᵥ ((1 - X0) *ᵥ u) =
        star ((1 - Prest) *ᵥ Sum.elim u (0 : Fin q → ℂ)) ⬝ᵥ
          ((1 - Prest) *ᵥ Sum.elim u (0 : Fin q → ℂ)) := by
      rw [← dotProduct_star_conjTranspose_mul, h1PP_diag, fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    exact Matrix.dotProduct_star_self_pos_iff.mpr hne
  have hW0_posDef : W0.PosDef := by
    refine posDef_of_dotProduct_pos hW0_herm fun u hu => ?_
    have hne : Prest *ᵥ Sum.elim (0 : Fin p → ℂ) u ≠ 0 := fun h0 =>
      hu (by have := hPrest_ker _ h0; ext k; exact congrFun this (.inr k))
    have hdot : star u ⬝ᵥ (W0 *ᵥ u) =
        star (Prest *ᵥ Sum.elim (0 : Fin p → ℂ) u) ⬝ᵥ (Prest *ᵥ Sum.elim (0 : Fin p → ℂ) u) := by
      rw [← dotProduct_star_conjTranspose_mul, hPP_diag, fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    exact Matrix.dotProduct_star_self_pos_iff.mpr hne
  have hOneSubW0_posDef : (1 - W0).PosDef := by
    refine posDef_of_dotProduct_pos
      (by simp only [IsHermitian, conjTranspose_sub, conjTranspose_one, hW0_herm]) fun u hu => ?_
    have hne : (1 - Prest) *ᵥ Sum.elim (0 : Fin p → ℂ) u ≠ 0 := fun h0 =>
      hu (by have := hOneSubPrest_ker _ h0; ext k; exact congrFun this (.inr k))
    have hdot : star u ⬝ᵥ ((1 - W0) *ᵥ u) =
        star ((1 - Prest) *ᵥ Sum.elim (0 : Fin p → ℂ) u) ⬝ᵥ
          ((1 - Prest) *ᵥ Sum.elim (0 : Fin p → ℂ) u) := by
      rw [← dotProduct_star_conjTranspose_mul, h1PP_diag, fromBlocks_mulVec]
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    exact Matrix.dotProduct_star_self_pos_iff.mpr hne
  have hYYh : Y0 * Y0ᴴ = X0 * (1 - X0) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    exact eq_sub_of_add_eq' hX0_quad.symm
  have hYhY : Y0ᴴ * Y0 = W0 * (1 - W0) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    exact eq_sub_of_add_eq' hW0_quad.symm
  have hYYh_det : (Y0 * Y0ᴴ).det ≠ 0 := by
    rw [hYYh, det_mul]
    exact mul_ne_zero (ne_of_gt hX0_posDef.det_pos) (ne_of_gt hOneSubX0_posDef.det_pos)
  have hYhY_det : (Y0ᴴ * Y0).det ≠ 0 := by
    rw [hYhY, det_mul]
    exact mul_ne_zero (ne_of_gt hW0_posDef.det_pos) (ne_of_gt hOneSubW0_posDef.det_pos)
  have hpq : p = q := by
    have hle1 : p ≤ q := by
      have h1 : (Y0 * Y0ᴴ).rank = p := by
        simpa only [Fintype.card_fin] using
          Matrix.mulVec_surjective_iff_rank_eq_card.mp
            (Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
              (isUnit_iff_ne_zero.mpr hYYh_det)))
      have h2 := Matrix.rank_mul_le_left Y0 Y0ᴴ
      have h3 := Y0.rank_le_width
      omega
    have hle2 : q ≤ p := by
      have h1 : (Y0ᴴ * Y0).rank = q := by
        simpa only [Fintype.card_fin] using
          Matrix.mulVec_surjective_iff_rank_eq_card.mp
            (Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
              (isUnit_iff_ne_zero.mpr hYhY_det)))
      have h2 := Matrix.rank_mul_le_left Y0ᴴ Y0
      have h3 := Y0ᴴ.rank_le_width
      omega
    omega
  exact ⟨hZ0_eq, hX0_posDef, hOneSubX0_posDef, hXY_eq, hYYh, hpq⟩

lemma fromBlocks_diag_smul {α β : Type*} (c : ℂ)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    c • fromBlocks A 0 0 B = fromBlocks (c • A) 0 0 (c • B) := by
  simp [fromBlocks_smul]

lemma fromBlocks_diag_conjTranspose {α β : Type*}
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (fromBlocks A 0 0 B)ᴴ = fromBlocks Aᴴ 0 0 Bᴴ := by
  simp [fromBlocks_conjTranspose]

/-- Unitary block-diagonalization of a finite Ginsparg–Wilson pair `(G, D)`:
there exist `p : ℕ` (half-dimension of `E_rest`), a unitary matrix
`Q : Matrix (Fin N) (((Fin n0p ⊕ Fin n0m) ⊕ (Fin n2p ⊕ Fin n2m)) ⊕ (Fin p ⊕ Fin p)) ℂ`
(with `Qᴴ * Q = 1` and `Q * Qᴴ = 1`), and an invertible Hermitian matrix `X : Matrix (Fin p) (Fin p) ℂ`
with `X.PosDef` and `(1 - X).PosDef` together with an invertible `Y : Matrix (Fin p) (Fin p) ℂ`
such that `Qᴴ * G * Q` and `Qᴴ * D * Q` take exact block-diagonal form on `E₀ ⊕ E_{2/a} ⊕ E_rest`. -/
theorem block_diagonalize :
    ∃ (p : ℕ) (_eIdx : Fin N ≃ (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin p)))
      (Q : Matrix (Fin N) (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin p)) ℂ)
      (X Y W : Matrix (Fin p) (Fin p) ℂ),
      Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
      X.PosDef ∧ (1 - X).PosDef ∧
      X * Y = Y * W ∧ Y * Yᴴ = X * (1 - X) ∧ Y.det ≠ 0 ∧
      Qᴴ * gw.G * Q = fromBlocks
        (fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (fromBlocks 1 0 0 (-1))) 0 0
        (fromBlocks 1 0 0 (-1)) ∧
      Qᴴ * gw.D * Q = fromBlocks
        (fromBlocks 0 0 0 (((2 / gw.a : ℝ) : ℂ) • (1 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ))) 0 0
        (((2 / gw.a : ℝ) : ℂ) • fromBlocks (1 - X) (-Y) (Yᴴ) (1 - W)) := by
  let S0p := gw.E0 ⊓ gw.Gplus
  let S0m := gw.E0 ⊓ gw.Gminus
  let S2p := gw.E2 ⊓ gw.Gplus
  let S2m := gw.E2 ⊓ gw.Gminus
  let Srp := gw.Erest ⊓ gw.Gplus
  let Srm := gw.Erest ⊓ gw.Gminus
  let p : ℕ := Module.finrank ℂ ↥Srp
  let q : ℕ := Module.finrank ℂ ↥Srm
  let b0p := stdOrthonormalBasis ℂ ↥S0p
  let b0m := stdOrthonormalBasis ℂ ↥S0m
  let b2p := stdOrthonormalBasis ℂ ↥S2p
  let b2m := stdOrthonormalBasis ℂ ↥S2m
  let brp := stdOrthonormalBasis ℂ ↥Srp
  let brm := stdOrthonormalBasis ℂ ↥Srm
  let ι := (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin q))
  let v : ι → EuclideanSpace ℂ (Fin N) :=
    Sum.elim
      (Sum.elim (Sum.elim (fun i => (b0p i : _)) (fun i => (b0m i : _)))
                (Sum.elim (fun i => (b2p i : _)) (fun i => (b2m i : _))))
      (Sum.elim (fun i => (brp i : _)) (fun i => (brm i : _)))
  have hE0_Erest : ∀ x ∈ gw.E0, ∀ y ∈ gw.Erest, ⟪x, y⟫_ℂ = 0 := fun x hx y hy =>
    (Submodule.mem_orthogonal _ _).mp hy x (Submodule.mem_sup_left hx)
  have hE2_Erest : ∀ x ∈ gw.E2, ∀ y ∈ gw.Erest, ⟪x, y⟫_ℂ = 0 := fun x hx y hy =>
    (Submodule.mem_orthogonal _ _).mp hy x (Submodule.mem_sup_right hx)
  have hsym : ∀ {x y : EuclideanSpace ℂ (Fin N)}, ⟪x, y⟫_ℂ = 0 → ⟪y, x⟫_ℂ = 0 := fun h => by
    rw [← inner_conj_symm, h, map_zero]
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i with ((i | i) | (i | i)) | (i | i) <;>
    rcases j with ((j | j) | (j | j)) | (j | j) <;>
    dsimp only [ι, v, Sum.elim_inl, Sum.elim_inr] <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
    · exact (orthonormal_iff_ite.mp b0p.orthonormal) i j
    · exact gw.Gplus_ortho_Gminus _ (b0p i).2.2 _ (b0m j).2.2
    · exact gw.E0_ortho_E2 _ (b0p i).2.1 _ (b2p j).2.1
    · exact gw.E0_ortho_E2 _ (b0p i).2.1 _ (b2m j).2.1
    · exact hE0_Erest _ (b0p i).2.1 _ (brp j).2.1
    · exact hE0_Erest _ (b0p i).2.1 _ (brm j).2.1
    · exact hsym (gw.Gplus_ortho_Gminus _ (b0p j).2.2 _ (b0m i).2.2)
    · exact (orthonormal_iff_ite.mp b0m.orthonormal) i j
    · exact gw.E0_ortho_E2 _ (b0m i).2.1 _ (b2p j).2.1
    · exact gw.E0_ortho_E2 _ (b0m i).2.1 _ (b2m j).2.1
    · exact hE0_Erest _ (b0m i).2.1 _ (brp j).2.1
    · exact hE0_Erest _ (b0m i).2.1 _ (brm j).2.1
    · exact hsym (gw.E0_ortho_E2 _ (b0p j).2.1 _ (b2p i).2.1)
    · exact hsym (gw.E0_ortho_E2 _ (b0m j).2.1 _ (b2p i).2.1)
    · exact (orthonormal_iff_ite.mp b2p.orthonormal) i j
    · exact gw.Gplus_ortho_Gminus _ (b2p i).2.2 _ (b2m j).2.2
    · exact hE2_Erest _ (b2p i).2.1 _ (brp j).2.1
    · exact hE2_Erest _ (b2p i).2.1 _ (brm j).2.1
    · exact hsym (gw.E0_ortho_E2 _ (b0p j).2.1 _ (b2m i).2.1)
    · exact hsym (gw.E0_ortho_E2 _ (b0m j).2.1 _ (b2m i).2.1)
    · exact hsym (gw.Gplus_ortho_Gminus _ (b2p j).2.2 _ (b2m i).2.2)
    · exact (orthonormal_iff_ite.mp b2m.orthonormal) i j
    · exact hE2_Erest _ (b2m i).2.1 _ (brp j).2.1
    · exact hE2_Erest _ (b2m i).2.1 _ (brm j).2.1
    · exact hsym (hE0_Erest _ (b0p j).2.1 _ (brp i).2.1)
    · exact hsym (hE0_Erest _ (b0m j).2.1 _ (brp i).2.1)
    · exact hsym (hE2_Erest _ (b2p j).2.1 _ (brp i).2.1)
    · exact hsym (hE2_Erest _ (b2m j).2.1 _ (brp i).2.1)
    · exact (orthonormal_iff_ite.mp brp.orthonormal) i j
    · exact gw.Gplus_ortho_Gminus _ (brp i).2.2 _ (brm j).2.2
    · exact hsym (hE0_Erest _ (b0p j).2.1 _ (brm i).2.1)
    · exact hsym (hE0_Erest _ (b0m j).2.1 _ (brm i).2.1)
    · exact hsym (hE2_Erest _ (b2p j).2.1 _ (brm i).2.1)
    · exact hsym (hE2_Erest _ (b2m j).2.1 _ (brm i).2.1)
    · exact hsym (gw.Gplus_ortho_Gminus _ (brp j).2.2 _ (brm i).2.2)
    · exact (orthonormal_iff_ite.mp brm.orthonormal) i j
  have hv_span : Submodule.span ℂ (Set.range v) = ⊤ := by
    have hsub : ∀ (S : Submodule ℂ (EuclideanSpace ℂ (Fin N)))
        (bS : OrthonormalBasis (Fin (Module.finrank ℂ ↥S)) ℂ ↥S)
        (f : Fin (Module.finrank ℂ ↥S) → ι) (hf : ∀ i, v (f i) = (bS i : _)),
        S ≤ Submodule.span ℂ (Set.range v) := by
      intro S bS f hf x hx
      have hmem : (⟨x, hx⟩ : ↥S) ∈ Submodule.span ℂ (Set.range bS) := by
        rw [show Set.range (⇑bS) = Set.range (⇑bS.toBasis) from rfl, bS.toBasis.span_eq]; trivial
      have hmap := Submodule.apply_mem_span_image_of_mem_span S.subtype hmem
      refine Submodule.span_mono ?_ hmap
      rintro y ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨f i, hf i⟩
    have h0p : S0p ≤ Submodule.span ℂ (Set.range v) :=
      hsub S0p b0p (fun i => .inl (.inl (.inl i))) (fun _ => rfl)
    have h0m : S0m ≤ Submodule.span ℂ (Set.range v) :=
      hsub S0m b0m (fun i => .inl (.inl (.inr i))) (fun _ => rfl)
    have h2p : S2p ≤ Submodule.span ℂ (Set.range v) :=
      hsub S2p b2p (fun i => .inl (.inr (.inl i))) (fun _ => rfl)
    have h2m : S2m ≤ Submodule.span ℂ (Set.range v) :=
      hsub S2m b2m (fun i => .inl (.inr (.inr i))) (fun _ => rfl)
    have hrp : Srp ≤ Submodule.span ℂ (Set.range v) :=
      hsub Srp brp (fun i => .inr (.inl i)) (fun _ => rfl)
    have hrm : Srm ≤ Submodule.span ℂ (Set.range v) :=
      hsub Srm brm (fun i => .inr (.inr i)) (fun _ => rfl)
    have hE0 : gw.E0 ≤ Submodule.span ℂ (Set.range v) := by
      rw [← gw.submodule_split_G gw.E0 (fun _ => gw.E0_G_inv)]; exact sup_le h0p h0m
    have hE2 : gw.E2 ≤ Submodule.span ℂ (Set.range v) := by
      rw [← gw.submodule_split_G gw.E2 (fun _ => gw.E2_G_inv)]; exact sup_le h2p h2m
    have hEr : gw.Erest ≤ Submodule.span ℂ (Set.range v) := by
      rw [← gw.submodule_split_G gw.Erest (fun _ => gw.Erest_G_inv)]; exact sup_le hrp hrm
    have htop : (gw.E0 ⊔ gw.E2) ⊔ gw.Erest = ⊤ := Submodule.sup_orthogonal_of_hasOrthogonalProjection
    rw [eq_top_iff, ← htop]
    exact sup_le (sup_le hE0 hE2) hEr
  have hcard : Fintype.card ι = N := by
    have hli := hv_ortho.linearIndependent
    have hbasis := Module.Basis.mk hli hv_span.ge
    have hfr := Module.finrank_eq_card_basis hbasis
    simpa [finrank_euclideanSpace_fin] using hfr.symm
  let eIdx0 : Fin N ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let Q0 : Matrix (Fin N) ι ℂ := Matrix.of fun i j => (v j).ofLp i
  have hQ0_left : Q0ᴴ * Q0 = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q0, Matrix.of_apply, Complex.star_def,
      Matrix.one_apply]
    have h1 : ∑ x : Fin N, conj ((v j₁).ofLp x) * (v j₂).ofLp x = ⟪v j₁, v j₂⟫_ℂ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [h1, (orthonormal_iff_ite.mp hv_ortho) j₁ j₂]
  have hQ0_right : Q0 * Q0ᴴ = 1 := by
    let Qsq : Matrix (Fin N) (Fin N) ℂ := Q0.submatrix id eIdx0
    have hsq_left : Qsqᴴ * Qsq = 1 := by
      ext i j
      have h := congrFun (congrFun hQ0_left (eIdx0 i)) (eIdx0 j)
      simpa [Qsq, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, eIdx0.injective.eq_iff] using h
    have hsq_right : Qsq * Qsqᴴ = 1 := matrix_mul_eq_one_comm hsq_left
    ext i j
    have h := congrFun (congrFun hsq_right i) j
    simp only [Matrix.mul_apply] at h ⊢
    rw [← eIdx0.sum_comp]
    simpa [Qsq, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using h
  have hconj_entry : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (j₁ j₂ : ι),
      (Q0ᴴ * M * Q0) j₁ j₂ = ⟪v j₁, M.toEuclideanLin (v j₂)⟫_ℂ := by
    intro M j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q0, Matrix.of_apply, Complex.star_def,
      EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct, Pi.star_apply,
      Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  have hG_blk : Q0ᴴ * gw.G * Q0 = fromBlocks
      (fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (fromBlocks 1 0 0 (-1))) 0 0
      (fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1 : Matrix (Fin q) (Fin q) ℂ)) := by
    let sgnIdx : ι → ℂ :=
      Sum.elim (Sum.elim (Sum.elim (fun _ => 1) (fun _ => -1))
                         (Sum.elim (fun _ => 1) (fun _ => -1)))
               (Sum.elim (fun _ => 1) (fun _ => -1))
    have hGv : ∀ j : ι, gw.G.toEuclideanLin (v j) = sgnIdx j • v j := by
      rintro (((j | j) | (j | j)) | (j | j)) <;>
        simp only [v, sgnIdx, Sum.elim_inl, Sum.elim_inr, one_smul, neg_smul]
      · exact (gw.mem_Gplus_iff _).mp (b0p j).2.2
      · exact (gw.mem_Gminus_iff _).mp (b0m j).2.2
      · exact (gw.mem_Gplus_iff _).mp (b2p j).2.2
      · exact (gw.mem_Gminus_iff _).mp (b2m j).2.2
      · exact (gw.mem_Gplus_iff _).mp (brp j).2.2
      · exact (gw.mem_Gminus_iff _).mp (brm j).2.2
    have hQ0G : Q0ᴴ * gw.G * Q0 = Matrix.diagonal sgnIdx := by
      ext j₁ j₂
      rw [hconj_entry, hGv j₂, inner_smul_right, (orthonormal_iff_ite.mp hv_ortho) j₁ j₂,
        Matrix.diagonal_apply]
      split_ifs with h <;> simp [h]
    rw [hQ0G]
    have hdiag_blk : ∀ (k₁ k₂ : ℕ),
        Matrix.diagonal (Sum.elim (fun _ : Fin k₁ => (1 : ℂ)) (fun _ : Fin k₂ => (-1 : ℂ))) =
          fromBlocks (1 : Matrix (Fin k₁) (Fin k₁) ℂ) 0 0 (-1 : Matrix (Fin k₂) (Fin k₂) ℂ) :=
      fun k₁ k₂ => by
        ext (i | i) (j | j) <;>
          simp only [Matrix.diagonal_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
            fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
            Matrix.neg_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
            Sum.elim_inl, Sum.elim_inr]
        split_ifs <;> simp
    ext ((j₁ | j₁) | j₁) ((j₂ | j₂) | j₂) <;>
      dsimp only [ι] <;>
      simp only [Matrix.diagonal_apply, sgnIdx, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte, ← hdiag_blk, Sum.elim_inl, Sum.elim_inr]
  -- Extract the `Erest` block of `P := 1 - (a/2) • D`
  let Pfull : Matrix (Fin N) (Fin N) ℂ := 1 - ((gw.a / 2 : ℝ) : ℂ) • gw.D
  let X0 : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun i j => (Q0ᴴ * Pfull * Q0) (.inr (.inl i)) (.inr (.inl j))
  let Y0 : Matrix (Fin p) (Fin q) ℂ := Matrix.of fun i j => (Q0ᴴ * Pfull * Q0) (.inr (.inl i)) (.inr (.inr j))
  let Z0 : Matrix (Fin q) (Fin p) ℂ := Matrix.of fun i j => (Q0ᴴ * Pfull * Q0) (.inr (.inr i)) (.inr (.inl j))
  let W0 : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => (Q0ᴴ * Pfull * Q0) (.inr (.inr i)) (.inr (.inr j))
  let Prest : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := fromBlocks X0 Y0 Z0 W0
  have hPfull_blk : Q0ᴴ * Pfull * Q0 = fromBlocks
      (fromBlocks 1 0 0 (0 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ)) 0 0 Prest := by
    have haC : (gw.a : ℂ) ≠ 0 := by exact_mod_cast gw.ha.ne'
    have hP0 : ∀ x ∈ gw.E0, Pfull.toEuclideanLin x = x := fun x hx => by
      simp [Pfull, (gw.mem_E0_iff x).mp hx]
    have hP2 : ∀ x ∈ gw.E2, Pfull.toEuclideanLin x = 0 := fun x hx => by
      simp only [Pfull, toEuclideanLin_sub, toEuclideanLin_one, toEuclideanLin_smul,
        (gw.mem_E2_iff x).mp hx, smul_smul]
      have h1 : ((gw.a / 2 : ℝ) : ℂ) * ((2 / gw.a : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [haC]
      rw [h1, one_smul, sub_self]
    have hPr : ∀ x ∈ gw.Erest, Pfull.toEuclideanLin x ∈ gw.Erest := fun x hx => by
      simp only [Pfull, toEuclideanLin_sub, toEuclideanLin_one, toEuclideanLin_smul]
      exact gw.Erest.sub_mem hx (gw.Erest.smul_mem _ (gw.Erest_D_inv hx))
    have hv_E0 : ∀ k : Fin gw.n0p ⊕ Fin gw.n0m, v (.inl (.inl k)) ∈ gw.E0 := by
      rintro (k | k); exact (b0p k).2.1; exact (b0m k).2.1
    have hv_E2 : ∀ k : Fin gw.n2p ⊕ Fin gw.n2m, v (.inl (.inr k)) ∈ gw.E2 := by
      rintro (k | k); exact (b2p k).2.1; exact (b2m k).2.1
    have hv_Er : ∀ k : Fin p ⊕ Fin q, v (.inr k) ∈ gw.Erest := by
      rintro (k | k); exact (brp k).2.1; exact (brm k).2.1
    ext ((j₁ | j₁) | j₁) ((j₂ | j₂) | j₂)
    · rw [hconj_entry, hP0 _ (hv_E0 j₂), (orthonormal_iff_ite.mp hv_ortho)]
      dsimp only [ι]
      simp only [fromBlocks_apply₁₁, Matrix.one_apply, Sum.inl.injEq]
    · rw [hconj_entry, hP2 _ (hv_E2 j₂), inner_zero_right]; rfl
    · rw [hconj_entry]; exact hE0_Erest _ (hv_E0 j₁) _ (hPr _ (hv_Er j₂))
    · rw [hconj_entry, hP0 _ (hv_E0 j₂)]; exact hsym (gw.E0_ortho_E2 _ (hv_E0 j₂) _ (hv_E2 j₁))
    · rw [hconj_entry, hP2 _ (hv_E2 j₂), inner_zero_right]; rfl
    · rw [hconj_entry]; exact hE2_Erest _ (hv_E2 j₁) _ (hPr _ (hv_Er j₂))
    · rw [hconj_entry, hP0 _ (hv_E0 j₂)]; exact hsym (hE0_Erest _ (hv_E0 j₂) _ (hv_Er j₁))
    · rw [hconj_entry, hP2 _ (hv_E2 j₂), inner_zero_right]; rfl
    · rcases j₁ with j₁ | j₁ <;> rcases j₂ with j₂ | j₂ <;> simp [Prest, X0, Y0, Z0, W0]
  -- Algebraic identities on `Prest` from `G * Pfull * G = Pfullᴴ` and `Pfull + Pfullᴴ = 2 * Pfullᴴ * Pfull`
  have hPfull_G : gw.G * Pfull * gw.G = Pfullᴴ := by
    simp only [Pfull, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, gw.hG_sq,
      Matrix.mul_smul, Matrix.smul_mul, gw.hGD_herm, conjTranspose_sub, conjTranspose_one,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  have hPfull_quad : Pfull + Pfullᴴ = (2 : ℂ) • (Pfullᴴ * Pfull) := by
    simp only [Pfull, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    have hD := gw.D_add_D_conjTranspose_eq_left
    ext i j
    have hij := congrFun (congrFun hD i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at hij ⊢
    linear_combination (gw.a : ℂ) / 2 * hij
  have hPfull_quad_r : Pfull + Pfullᴴ = (2 : ℂ) • (Pfull * Pfullᴴ) := by
    rw [hPfull_quad]
    congr 1
    simp only [Pfull, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, gw.D_normal]
    abel
  -- Transport both identities through unitary `Q0` onto `Prest`:
  let Grest : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := fromBlocks 1 0 0 (-1)
  have hPrest_G : Grest * Prest * Grest = Prestᴴ := by
    have h := congrArg (fun M => Q0ᴴ * M * Q0) hPfull_G
    rw [conj_mul hQ0_right, conj_mul hQ0_right, conj_conjTranspose, hG_blk, hPfull_blk,
      fromBlocks_diag_mul, fromBlocks_diag_mul, fromBlocks_diag_conjTranspose] at h
    ext i j
    simpa only [Grest, fromBlocks_apply₂₂] using congrFun (congrFun h (.inr i)) (.inr j)
  have hPrest_quad : Prest + Prestᴴ = (2 : ℂ) • (Prestᴴ * Prest) := by
    have h := congrArg (fun M => Q0ᴴ * M * Q0) hPfull_quad
    rw [conj_add, conj_conjTranspose, conj_smul, conj_mul hQ0_right, conj_conjTranspose,
      hPfull_blk, fromBlocks_diag_conjTranspose, fromBlocks_diag_add, fromBlocks_diag_mul,
      fromBlocks_diag_smul] at h
    ext i j
    simpa only [fromBlocks_apply₂₂] using congrFun (congrFun h (.inr i)) (.inr j)
  have hPrest_quad_r : Prest + Prestᴴ = (2 : ℂ) • (Prest * Prestᴴ) := by
    have h := congrArg (fun M => Q0ᴴ * M * Q0) hPfull_quad_r
    rw [conj_add, conj_conjTranspose, conj_smul, conj_mul hQ0_right, conj_conjTranspose,
      hPfull_blk, fromBlocks_diag_conjTranspose, fromBlocks_diag_add, fromBlocks_diag_mul,
      fromBlocks_diag_smul] at h
    ext i j
    simpa only [fromBlocks_apply₂₂] using congrFun (congrFun h (.inr i)) (.inr j)
  -- Prove `Prest` and `1 - Prest` are injective, then invoke `gw_rest_block_props`:
  have hx_rest_mem : ∀ u : Fin p ⊕ Fin q → ℂ, WithLp.toLp 2 (Q0 *ᵥ Sum.elim 0 u) ∈ gw.Erest := by
    intro u
    have hof_sum : ∀ {α : Type} (s : Finset α) (f : α → EuclideanSpace ℂ (Fin N)) (i : Fin N),
        (∑ k ∈ s, f k).ofLp i = ∑ k ∈ s, (f k).ofLp i := fun s f i => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [ih]
    have hx_eq : WithLp.toLp 2 (Q0 *ᵥ Sum.elim 0 u) =
        ∑ k : Fin p, u (.inl k) • (brp k : EuclideanSpace ℂ (Fin N)) +
        ∑ k : Fin q, u (.inr k) • (brm k : EuclideanSpace ℂ (Fin N)) := by
      ext i
      have h1 := hof_sum Finset.univ (fun k : Fin p => u (.inl k) • (brp k : EuclideanSpace ℂ (Fin N))) i
      have h2 := hof_sum Finset.univ (fun k : Fin q => u (.inr k) • (brm k : EuclideanSpace ℂ (Fin N))) i
      change (Q0 *ᵥ Sum.elim 0 u) i =
        (∑ k : Fin p, u (.inl k) • (brp k : EuclideanSpace ℂ (Fin N))).ofLp i +
        (∑ k : Fin q, u (.inr k) • (brm k : EuclideanSpace ℂ (Fin N))).ofLp i
      rw [h1, h2]
      simp only [Matrix.mulVec, dotProduct, Q0, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [ι]
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add]
      rw [Fintype.sum_sum_type]
      simp only [v, Sum.elim_inl, Sum.elim_inr]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => mul_comm _ _)
        (Finset.sum_congr rfl fun k _ => mul_comm _ _)
    rw [hx_eq]
    exact gw.Erest.add_mem
      (Submodule.sum_mem _ fun k _ => gw.Erest.smul_mem _ (brp k).2.1)
      (Submodule.sum_mem _ fun k _ => gw.Erest.smul_mem _ (brm k).2.1)
  have hPrest_ker : ∀ u : Fin p ⊕ Fin q → ℂ, Prest *ᵥ u = 0 → u = 0 := by
    intro u hu
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Q0 *ᵥ Sum.elim 0 u)
    have hx_rest : x ∈ gw.Erest := hx_rest_mem u
    have hPx : Pfull.toEuclideanLin x = 0 := by
      have h1 : (Q0ᴴ * Pfull * Q0) *ᵥ Sum.elim 0 u = 0 := by
        rw [hPfull_blk, fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, add_zero, hu]
        ext (i | i) <;> rfl
      have h2 : Pfull *ᵥ (Q0 *ᵥ Sum.elim 0 u) = 0 := by
        calc Pfull *ᵥ (Q0 *ᵥ Sum.elim 0 u)
            = (Q0 * Q0ᴴ) *ᵥ (Pfull *ᵥ (Q0 *ᵥ Sum.elim 0 u)) := by rw [hQ0_right, one_mulVec]
          _ = Q0 *ᵥ ((Q0ᴴ * Pfull * Q0) *ᵥ Sum.elim 0 u) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [h1, mulVec_zero]
      ext i; exact congrFun h2 i
    have hx_E2 : x ∈ gw.E2 := by
      rw [gw.mem_E2_iff]
      simp only [Pfull, toEuclideanLin_sub, toEuclideanLin_one, toEuclideanLin_smul,
        sub_eq_zero] at hPx
      have haC : (gw.a : ℂ) ≠ 0 := by exact_mod_cast gw.ha.ne'
      have hmul := congrArg (((2 / gw.a : ℝ) : ℂ) • ·) hPx
      rw [smul_smul] at hmul
      have h1 : ((2 / gw.a : ℝ) : ℂ) * ((gw.a / 2 : ℝ) : ℂ) = 1 := by
        push_cast; field_simp [haC]
      rw [h1, one_smul] at hmul
      exact hmul.symm
    have hx0 : x = 0 := by
      have h0 := hE2_Erest x hx_E2 x hx_rest
      exact inner_self_eq_zero.mp h0
    have hQu : Q0 *ᵥ Sum.elim 0 u = 0 := by ext i; exact congrFun (congrArg WithLp.ofLp hx0) i
    have hsu : Sum.elim (0 : ((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) → ℂ) u = 0 := by
      calc _ = (Q0ᴴ * Q0) *ᵥ _ := by rw [hQ0_left, one_mulVec]
        _ = Q0ᴴ *ᵥ (Q0 *ᵥ _) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hQu, mulVec_zero]
    ext k; exact congrFun hsu (.inr k)
  have hOneSubPrest_ker : ∀ u : Fin p ⊕ Fin q → ℂ, (1 - Prest) *ᵥ u = 0 → u = 0 := by
    intro u hu
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Q0 *ᵥ Sum.elim 0 u)
    have hx_rest : x ∈ gw.Erest := hx_rest_mem u
    have h1Px : (1 - Pfull).toEuclideanLin x = 0 := by
      have h1 : (Q0ᴴ * (1 - Pfull) * Q0) *ᵥ Sum.elim 0 u = 0 := by
        rw [conj_sub, conj_one hQ0_left, hPfull_blk, fromBlocks_diag_one, fromBlocks_diag_sub,
          fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, add_zero, hu]
        ext (i | i) <;> rfl
      have h2 : (1 - Pfull) *ᵥ (Q0 *ᵥ Sum.elim 0 u) = 0 := by
        calc (1 - Pfull) *ᵥ (Q0 *ᵥ Sum.elim 0 u)
            = (Q0 * Q0ᴴ) *ᵥ ((1 - Pfull) *ᵥ (Q0 *ᵥ Sum.elim 0 u)) := by rw [hQ0_right, one_mulVec]
          _ = Q0 *ᵥ ((Q0ᴴ * (1 - Pfull) * Q0) *ᵥ Sum.elim 0 u) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [h1, mulVec_zero]
      ext i; exact congrFun h2 i
    have hx_E0 : x ∈ gw.E0 := by
      rw [gw.mem_E0_iff]
      have h1P_eq : 1 - Pfull = ((gw.a / 2 : ℝ) : ℂ) • gw.D := by simp [Pfull]
      rw [h1P_eq, toEuclideanLin_smul] at h1Px
      have ha2 : ((gw.a / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (half_pos gw.ha).ne'
      exact (smul_eq_zero.mp h1Px).resolve_left ha2
    have hx0 : x = 0 := inner_self_eq_zero.mp (hE0_Erest x hx_E0 x hx_rest)
    have hQu : Q0 *ᵥ Sum.elim 0 u = 0 := by ext i; exact congrFun (congrArg WithLp.ofLp hx0) i
    have hsu : Sum.elim (0 : ((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) → ℂ) u = 0 := by
      calc _ = (Q0ᴴ * Q0) *ᵥ _ := by rw [hQ0_left, one_mulVec]
        _ = Q0ᴴ *ᵥ (Q0 *ᵥ _) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hQu, mulVec_zero]
    ext k; exact congrFun hsu (.inr k)
  obtain ⟨hZ0_eq, hX0_posDef, hOneSubX0_posDef, hXY_eq, hYYh, hpq⟩ :=
    gw_rest_block_props X0 Y0 Z0 W0 hPrest_G hPrest_quad hPrest_quad_r hPrest_ker hOneSubPrest_ker
  have hfinish : ∀ {q' : ℕ} (_hq : p = q')
      (e0 : Fin N ≃ (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin q')))
      (Q' : Matrix (Fin N) (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin q')) ℂ)
      (X' : Matrix (Fin p) (Fin p) ℂ) (Y' : Matrix (Fin p) (Fin q') ℂ)
      (Z' : Matrix (Fin q') (Fin p) ℂ) (W' : Matrix (Fin q') (Fin q') ℂ),
      Q'ᴴ * Q' = 1 → Q' * Q'ᴴ = 1 →
      X'.PosDef → (1 - X').PosDef →
      X' * Y' = Y' * W' → Y' * Y'ᴴ = X' * (1 - X') → Z' = -Y'ᴴ →
      Q'ᴴ * gw.G * Q' = fromBlocks
        (fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (fromBlocks 1 0 0 (-1))) 0 0
        (fromBlocks 1 0 0 (-1)) →
      Q'ᴴ * Pfull * Q' = fromBlocks
        (fromBlocks 1 0 0 (0 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ)) 0 0
        (fromBlocks X' Y' Z' W') →
      ∃ (p : ℕ) (eIdx : Fin N ≃ (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin p)))
        (Q : Matrix (Fin N) (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin p)) ℂ)
        (X Y W : Matrix (Fin p) (Fin p) ℂ),
        Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧
        X.PosDef ∧ (1 - X).PosDef ∧
        X * Y = Y * W ∧ Y * Yᴴ = X * (1 - X) ∧ Y.det ≠ 0 ∧
        Qᴴ * gw.G * Q = fromBlocks
          (fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (fromBlocks 1 0 0 (-1))) 0 0
          (fromBlocks 1 0 0 (-1)) ∧
        Qᴴ * gw.D * Q = fromBlocks
          (fromBlocks 0 0 0 (((2 / gw.a : ℝ) : ℂ) • (1 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ))) 0 0
          (((2 / gw.a : ℝ) : ℂ) • fromBlocks (1 - X) (-Y) (Yᴴ) (1 - W)) := by
    rintro q' rfl e0 Q' X' Y' Z' W' hQl' hQr' hX' h1X' hXY' hYYh' hZ' hG' hP'
    have hY_det : Y'.det ≠ 0 := by
      intro h0
      have hYYh_det : (Y' * Y'ᴴ).det ≠ 0 := by
        rw [hYYh', det_mul]
        exact mul_ne_zero (ne_of_gt hX'.det_pos) (ne_of_gt h1X'.det_pos)
      apply hYYh_det
      rw [det_mul, h0, zero_mul]
    have hD_blk : Q'ᴴ * gw.D * Q' = fromBlocks
        (fromBlocks 0 0 0 (((2 / gw.a : ℝ) : ℂ) • (1 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ))) 0 0
        (((2 / gw.a : ℝ) : ℂ) • fromBlocks (1 - X') (-Y') (Y'ᴴ) (1 - W')) := by
      have haC : (gw.a : ℂ) ≠ 0 := by exact_mod_cast gw.ha.ne'
      have hD_eq : gw.D = ((2 / gw.a : ℝ) : ℂ) • (1 - Pfull) := by
        simp only [Pfull, sub_sub_cancel, smul_smul]
        have h1 : ((2 / gw.a : ℝ) : ℂ) * ((gw.a / 2 : ℝ) : ℂ) = 1 := by push_cast; field_simp [haC]
        rw [h1, one_smul]
      rw [hD_eq, conj_smul, conj_sub, conj_one hQl', hP', fromBlocks_diag_one,
        fromBlocks_diag_sub, fromBlocks_diag_smul, fromBlocks_diag_one, fromBlocks_diag_sub,
        fromBlocks_diag_smul]
      simp only [hZ', sub_self, sub_zero, zero_sub, smul_zero, fromBlocks_diag_one,
        fromBlocks_sub_eq, neg_neg]
    exact ⟨p, e0, Q', X', Y', W', hQl', hQr', hX', h1X', hXY', hYYh', hY_det, hG', hD_blk⟩
  exact hfinish hpq eIdx0 Q0 X0 Y0 Z0 W0 hQ0_left hQ0_right hX0_posDef hOneSubX0_posDef
    hXY_eq hYYh hZ0_eq hG_blk hPfull_blk

/-- **Exact GW trace & index identities:**
`trace G = ν₀ + ν₂`, `trace Ghat = ν₀ - ν₂`, `(a / 2) * trace (G * D) = ν₂ = trace G - ν₀`,
and `((1 : ℂ) / 2) * trace (G - Ghat) = ν₂`. Moreover, `trace G = 0` implies `ν₂ = -ν₀`,
`-(a / 2) * trace (G * D) = ν₀`, and `Even N`. -/
theorem trace_identities :
    Matrix.trace gw.G = (gw.nu0 : ℂ) + (gw.nu2 : ℂ) ∧
    Matrix.trace gw.Ghat = (gw.nu0 : ℂ) - (gw.nu2 : ℂ) ∧
    ((gw.a / 2 : ℝ) : ℂ) * Matrix.trace (gw.G * gw.D) = (gw.nu2 : ℂ) ∧
    ((1 / 2 : ℂ)) * Matrix.trace (gw.G - gw.Ghat) = (gw.nu2 : ℂ) ∧
    (Matrix.trace gw.G = 0 →
      gw.nu2 = -gw.nu0 ∧
      -((gw.a / 2 : ℝ) : ℂ) * Matrix.trace (gw.G * gw.D) = (gw.nu0 : ℂ) ∧
      Even N) := by
  obtain ⟨p, eIdx, Q, X, Y, W, hQl, hQr, _, _, hXY, _, hYdet, hGblk, hDblk⟩ := gw.block_diagonalize
  have htr_conj : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.trace M = Matrix.trace (Qᴴ * M * Q) := by
    intro M
    rw [Matrix.trace_mul_comm (Qᴴ * M) Q, ← Matrix.mul_assoc, hQr, Matrix.one_mul]
  have htrW : Matrix.trace W = Matrix.trace X := by
    have hY_unit : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hYdet)
    have hW_eq : W = Y⁻¹ * X * Y := by
      rw [Matrix.mul_assoc, hXY, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hYdet),
        Matrix.one_mul]
    rw [hW_eq, Matrix.trace_mul_comm (Y⁻¹ * X) Y, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hYdet), Matrix.one_mul]
  have htrG : Matrix.trace gw.G = (gw.nu0 : ℂ) + (gw.nu2 : ℂ) := by
    rw [htr_conj, hGblk]
    simp only [trace_fromBlocks, Matrix.trace_one, Matrix.trace_neg, Fintype.card_fin,
      nu0, nu2, Int.cast_sub, Int.cast_natCast]
    ring
  have htrGD : ((gw.a / 2 : ℝ) : ℂ) * Matrix.trace (gw.G * gw.D) = (gw.nu2 : ℂ) := by
    have haC : (gw.a : ℂ) ≠ 0 := by exact_mod_cast gw.ha.ne'
    rw [htr_conj]
    have hprod : Qᴴ * (gw.G * gw.D) * Q = (Qᴴ * gw.G * Q) * (Qᴴ * gw.D * Q) := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q Qᴴ, hQr, Matrix.one_mul]
    rw [hprod, hGblk, hDblk, fromBlocks_diag_mul, fromBlocks_diag_mul]
    simp only [fromBlocks_multiply, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul, trace_fromBlocks,
      Matrix.trace_zero, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_neg,
      smul_eq_mul, Fintype.card_fin, htrW, mul_zero]
    have h1 : ((gw.a / 2 : ℝ) : ℂ) * ((2 / gw.a : ℝ) : ℂ) = 1 := by push_cast; field_simp [haC]
    simp only [nu2, Int.cast_sub, Int.cast_natCast]
    linear_combination ((gw.n2p : ℂ) - gw.n2m) * h1
  have htrGhat : Matrix.trace gw.Ghat = (gw.nu0 : ℂ) - (gw.nu2 : ℂ) := by
    have hgh : gw.Ghat = gw.G - (gw.a : ℂ) • (gw.G * gw.D) := by
      simp [Ghat, U, Matrix.mul_sub]
    rw [hgh, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htrG]
    have h2 : (gw.a : ℂ) * Matrix.trace (gw.G * gw.D) = 2 * (gw.nu2 : ℂ) := by
      have : (gw.a : ℂ) = 2 * ((gw.a / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, mul_assoc, htrGD]
    rw [h2]; ring
  have htrDiff : (1 / 2 : ℂ) * Matrix.trace (gw.G - gw.Ghat) = (gw.nu2 : ℂ) := by
    rw [Matrix.trace_sub, htrG, htrGhat]; ring
  refine ⟨htrG, htrGhat, htrGD, htrDiff, fun htr0 => ?_⟩
  have hnu_eq : gw.nu2 = -gw.nu0 := by
    have h0 : ((gw.nu0 + gw.nu2 : ℤ) : ℂ) = 0 := by push_cast; rw [← htrG, htr0]
    have hZ : gw.nu0 + gw.nu2 = 0 := by exact_mod_cast h0
    omega
  have hcardN : N = gw.n0p + gw.n0m + gw.n2p + gw.n2m + 2 * p := by
    have h := Fintype.card_congr eIdx
    simp only [Fintype.card_fin, Fintype.card_sum] at h
    omega
  have hEvenN : Even N := by
    have hsum : (gw.n0p : ℤ) - gw.n0m + ((gw.n2p : ℤ) - gw.n2m) = 0 := by
      unfold nu0 nu2 at hnu_eq; omega
    refine ⟨gw.n0p + gw.n2p + p, ?_⟩
    omega
  refine ⟨hnu_eq, ?_, hEvenN⟩
  rw [neg_mul, htrGD, hnu_eq, Int.cast_neg, neg_neg]

/-! ### B.3 Exact Determinant Formulas for Form B1 (`gwOp1a/1b/1c`) and Form B2 (`gwOp2`) -/

/-- Helper: `det(Qᴴ * M * Q) = det M` for unitary `Q : Fin N × ι` with `eIdx : Fin N ≃ ι`. -/
lemma det_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (eIdx : Fin N ≃ ι) (Q : Matrix (Fin N) ι ℂ)
    (hQl : Qᴴ * Q = 1) (M : Matrix (Fin N) (Fin N) ℂ) :
    (Qᴴ * M * Q).det = M.det := by
  let Qsq : Matrix (Fin N) (Fin N) ℂ := Q.submatrix id eIdx
  have hsub : (Qᴴ * M * Q).submatrix eIdx eIdx = Qsqᴴ * M * Qsq := by
    ext i j
    simp [Qsq, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hsq_l : Qsqᴴ * Qsq = 1 := by
    ext i j
    have h := congrFun (congrFun hQl (eIdx i)) (eIdx j)
    simpa [Qsq, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, eIdx.injective.eq_iff] using h
  rw [← Matrix.det_submatrix_equiv_self eIdx, hsub, Matrix.det_mul, Matrix.det_mul,
    mul_right_comm, ← Matrix.det_mul, hsq_l, Matrix.det_one, one_mul]

/-- **Exact determinant formula for Form B1 (`gwOp1a`, `gwOp1b`, `gwOp1c`):**
for EVERY `m ≠ 0`, `α : ℝ`, `sD, sm : ℤˣ`, all three projected-mass variants share the exact same
nonzero determinant, equal to
`(sm * realSignUnit m)^ν₀ * sD^ν₂ * exp(i α ν₀)` times a strictly positive real modulus
(independent of `α, sD, sm, sgn m`!). -/
theorem gwOp1_det_polar (sD sm : ℤˣ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      (gw.gwOp1a sD sm m α).det =
        signC (sm * realSignUnit m) ^ gw.nu0 * signC sD ^ gw.nu2 *
          Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) * (r : ℂ) ∧
      (gw.gwOp1b sD sm m α).det = (gw.gwOp1a sD sm m α).det ∧
      (gw.gwOp1c sD sm m α).det = (gw.gwOp1a sD sm m α).det ∧
      r = ‖(gw.gwOp1a 1 1 |m| 0).det‖ := by
  obtain ⟨p, eIdx, Q, X, Y, W, hQl, hQr, hXpd, h1Xpd, hXY, hYYh, hYdet, hGblk, hDblk⟩ :=
    gw.block_diagonalize
  have haC : (gw.a : ℂ) ≠ 0 := by exact_mod_cast gw.ha.ne'
  have h2a_pos : (0 : ℝ) < 2 / gw.a := div_pos two_pos gw.ha
  -- Compute `(gwOp1a s1 s2 x t).det` for arbitrary `s1, s2, x ≠ 0, t`:
  have hdet_formula : ∀ (s1 s2 : ℤˣ) {x : ℝ} (hx : x ≠ 0) (t : ℝ),
      (gw.gwOp1a s1 s2 x t).det =
        signC (s2 * realSignUnit x) ^ gw.nu0 * signC s1 ^ gw.nu2 *
          Complex.exp ((t : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
          ((|x| ^ gw.n0 * (2 / gw.a) ^ gw.n2 *
            (((4 / gw.a ^ 2 : ℝ) : ℂ) • (1 - X) + ((x ^ 2 : ℝ) : ℂ) • X).det.re : ℝ) : ℂ) ∧
      0 < |x| ^ gw.n0 * (2 / gw.a) ^ gw.n2 *
            (((4 / gw.a ^ 2 : ℝ) : ℂ) • (1 - X) + ((x ^ 2 : ℝ) : ℂ) • X).det.re := by
    intro s1 s2 x hx t
    -- First show `Mrest := (4 / a^2) • (1 - X) + x^2 • X` is `PosDef`
    let Mrest : Matrix (Fin p) (Fin p) ℂ :=
      ((4 / gw.a ^ 2 : ℝ) : ℂ) • (1 - X) + ((x ^ 2 : ℝ) : ℂ) • X
    have hMrest_pd : Mrest.PosDef := by
      have hc1 : (0 : ℂ) < ((4 / gw.a ^ 2 : ℝ) : ℂ) :=
        Complex.lt_def.mpr ⟨div_pos (by norm_num) (pow_pos gw.ha 2), rfl⟩
      have hc2 : (0 : ℂ) < ((x ^ 2 : ℝ) : ℂ) :=
        Complex.lt_def.mpr ⟨sq_pos_of_ne_zero hx, rfl⟩
      exact (h1Xpd.smul hc1).add (hXpd.smul hc2)
    have hMrest_det_pos : 0 < Mrest.det.re := by
      have h := hMrest_pd.det_pos
      exact (Complex.lt_def.mp h).1
    have hMrest_det_im : Mrest.det.im = 0 := ((Complex.lt_def.mp hMrest_pd.det_pos).2).symm
    have hMrest_det_eq : Mrest.det = (Mrest.det.re : ℂ) := Complex.ext rfl (by simp [hMrest_det_im])
    have hr_pos : 0 < |x| ^ gw.n0 * (2 / gw.a) ^ gw.n2 * Mrest.det.re :=
      mul_pos (mul_pos (pow_pos (abs_pos.mpr hx) _) (pow_pos h2a_pos _)) hMrest_det_pos
    refine ⟨?_, hr_pos⟩
    rw [← det_conj_unitary eIdx Q hQl]
    -- Expand `Qᴴ * gwOp1a s1 s2 x t * Q` into blocks
    have hQ_prod : Qᴴ * gw.gwOp1a s1 s2 x t * Q =
        signC s1 • (Qᴴ * gw.D * Q) +
          (signC s2 * (x : ℂ)) •
            (((Real.cos t : ℂ) • 1 + (Complex.I * (Real.sin t : ℂ)) • (Qᴴ * gw.G * Q)) *
              (1 - ((gw.a / 2 : ℝ) : ℂ) • (Qᴴ * gw.D * Q))) := by
      unfold gwOp1a expIG
      rw [conj_add, conj_smul, conj_smul, conj_mul hQr, conj_add, conj_smul, conj_one hQl,
        conj_smul, conj_sub, conj_one hQl, conj_smul]
    rw [hQ_prod, hGblk, hDblk]
    have ha2_mul : ((gw.a / 2 : ℝ) : ℂ) * ((2 / gw.a : ℝ) : ℂ) = 1 := by
      push_cast; field_simp [haC]
    have hcos_add : (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have hcos_sub : (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) =
        Complex.exp (-((t : ℂ) * Complex.I)) := by
      rw [← neg_mul, Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
    let ePos := Complex.exp ((t : ℂ) * Complex.I)
    let eNeg := Complex.exp (-((t : ℂ) * Complex.I))
    let cD : ℂ := signC s1 * ((2 / gw.a : ℝ) : ℂ)
    let cM : ℂ := signC s2 * (x : ℂ)
    let B0 : Matrix (Fin gw.n0p ⊕ Fin gw.n0m) (Fin gw.n0p ⊕ Fin gw.n0m) ℂ :=
      fromBlocks ((cM * ePos) • 1) 0 0 ((cM * eNeg) • 1)
    let B2 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ := cD • 1
    let A11 : Matrix (Fin p) (Fin p) ℂ := cD • (1 - X) + (cM * ePos) • X
    let A12 : Matrix (Fin p) (Fin p) ℂ := (-cD + cM * ePos) • Y
    let A21 : Matrix (Fin p) (Fin p) ℂ := (cD - cM * eNeg) • Yᴴ
    let A22 : Matrix (Fin p) (Fin p) ℂ := cD • (1 - W) + (cM * eNeg) • W
    let Brest : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := fromBlocks A11 A12 A21 A22
    have hbig : signC s1 • fromBlocks
          (fromBlocks 0 0 0 (((2 / gw.a : ℝ) : ℂ) • (1 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ))) 0 0
          (((2 / gw.a : ℝ) : ℂ) • fromBlocks (1 - X) (-Y) Yᴴ (1 - W)) +
        (signC s2 * (x : ℂ)) •
          (((Real.cos t : ℂ) • 1 + (Complex.I * (Real.sin t : ℂ)) •
              fromBlocks (fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (fromBlocks 1 0 0 (-1))) 0 0 (fromBlocks 1 0 0 (-1))) *
            (1 - ((gw.a / 2 : ℝ) : ℂ) • fromBlocks
              (fromBlocks 0 0 0 (((2 / gw.a : ℝ) : ℂ) • 1)) 0 0
              (((2 / gw.a : ℝ) : ℂ) • fromBlocks (1 - X) (-Y) Yᴴ (1 - W)))) =
        fromBlocks (fromBlocks B0 0 0 B2) 0 0 Brest := by
      have hexp_blk : ∀ (k1 k2 : ℕ),
          (Real.cos t : ℂ) • (1 : Matrix (Fin k1 ⊕ Fin k2) (Fin k1 ⊕ Fin k2) ℂ) +
            (Complex.I * (Real.sin t : ℂ)) • fromBlocks (1 : Matrix (Fin k1) (Fin k1) ℂ) 0 0 (-1) =
          fromBlocks (ePos • 1) 0 0 (eNeg • 1) := fun k1 k2 => by
        rw [fromBlocks_diag_one, fromBlocks_diag_smul, fromBlocks_diag_smul, fromBlocks_diag_add]
        simp only [smul_neg, ← add_smul, ← sub_eq_add_neg, ← sub_smul, hcos_add, hcos_sub,
          ePos, eNeg]
      have h1mP : (1 : Matrix _ _ ℂ) - ((gw.a / 2 : ℝ) : ℂ) • fromBlocks
            (fromBlocks (0 : Matrix (Fin gw.n0p ⊕ Fin gw.n0m) (Fin gw.n0p ⊕ Fin gw.n0m) ℂ) 0 0
              (((2 / gw.a : ℝ) : ℂ) • (1 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ))) 0 0
            (((2 / gw.a : ℝ) : ℂ) • fromBlocks (1 - X) (-Y) Yᴴ (1 - W)) =
          fromBlocks (fromBlocks 1 0 0 0) 0 0 (fromBlocks X Y (-Yᴴ) W) := by
        rw [fromBlocks_diag_one, fromBlocks_diag_smul, fromBlocks_diag_sub]
        congr 1
        · rw [fromBlocks_diag_one, fromBlocks_diag_smul, fromBlocks_diag_sub, smul_zero, sub_zero,
            smul_smul, ha2_mul, one_smul, sub_self]
        · rw [smul_smul, ha2_mul, one_smul, fromBlocks_diag_one, fromBlocks_sub_eq]
          simp [sub_sub_cancel]
      rw [h1mP]
      have hGexp : (Real.cos t : ℂ) •
            (1 : Matrix (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin p))
              (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin p)) ℂ) +
            (Complex.I * (Real.sin t : ℂ)) •
              fromBlocks (fromBlocks (fromBlocks (1 : Matrix (Fin gw.n0p) (Fin gw.n0p) ℂ) 0 0 (-1)) 0 0
                (fromBlocks (1 : Matrix (Fin gw.n2p) (Fin gw.n2p) ℂ) 0 0 (-1))) 0 0
                (fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1)) =
          fromBlocks (fromBlocks (fromBlocks (ePos • 1) 0 0 (eNeg • 1)) 0 0
            (fromBlocks (ePos • 1) 0 0 (eNeg • 1))) 0 0 (fromBlocks (ePos • 1) 0 0 (eNeg • 1)) := by
        rw [fromBlocks_diag_one, fromBlocks_diag_smul, fromBlocks_diag_smul, fromBlocks_diag_add,
          fromBlocks_diag_one, fromBlocks_diag_smul, fromBlocks_diag_smul, fromBlocks_diag_add]
        simp only [hexp_blk]
      rw [hGexp, fromBlocks_diag_mul, fromBlocks_diag_smul (signC s1),
        fromBlocks_diag_smul (signC s2 * (x : ℂ)), fromBlocks_diag_add]
      congr 1
      · rw [fromBlocks_diag_mul, fromBlocks_diag_smul, fromBlocks_diag_smul, fromBlocks_diag_add]
        simp only [Matrix.mul_one, Matrix.mul_zero, smul_zero, add_zero, zero_add, smul_smul,
          fromBlocks_diag_smul, B0, B2, cD, cM]
      · simp only [fromBlocks_multiply, fromBlocks_smul, fromBlocks_add,
          Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add, Matrix.smul_mul,
          smul_smul, smul_neg, Brest, A11, A12, A21, A22, cD, cM]
        congr 1 <;>
          (ext i j; simp only [Matrix.add_apply, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul]; ring)
    rw [hbig, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]
    -- Compute `B0.det`, `B2.det`, and `Brest.det`:
    have hB0 : B0.det = signC (s2 * realSignUnit x) ^ gw.nu0 *
        Complex.exp ((t : ℂ) * Complex.I * (gw.nu0 : ℂ)) * ((|x| ^ gw.n0 : ℝ) : ℂ) := by
      simp only [B0, det_fromBlocks_zero₁₂, det_smul, det_one, Fintype.card_fin, mul_one,
        cM, ePos, eNeg, mul_pow, ← Complex.exp_natCast_mul]
      have hx_eq : (x : ℂ) = signC (realSignUnit x) * ((|x| : ℝ) : ℂ) := by
        rw [← signR_ofReal, ← Complex.ofReal_mul, realSignUnit_mul_abs hx]
      rw [hx_eq]
      have hsgn0 : (signC s2 * signC (realSignUnit x)) ^ gw.n0p *
          (signC s2 * signC (realSignUnit x)) ^ gw.n0m =
          signC (s2 * realSignUnit x) ^ gw.nu0 := by
        rw [← signC_mul, ← pow_add, ← zpow_natCast]
        apply signC_zpow_eq_of_even_sub
        exact ⟨(gw.n0m : ℤ), by unfold nu0; push_cast; ring⟩
      have hexp0 : Complex.exp (↑gw.n0p * ((t : ℂ) * Complex.I)) *
          Complex.exp (↑gw.n0m * -((t : ℂ) * Complex.I)) =
          Complex.exp ((t : ℂ) * Complex.I * (gw.nu0 : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; unfold nu0; push_cast; ring
      have hpow0 : ((|x| : ℝ) : ℂ) ^ gw.n0p * ((|x| : ℝ) : ℂ) ^ gw.n0m =
          ((|x| ^ gw.n0 : ℝ) : ℂ) := by
        rw [← pow_add]; simp [n0]
      calc signC s2 ^ gw.n0p * (signC (realSignUnit x) * ((|x| : ℝ) : ℂ)) ^ gw.n0p *
            Complex.exp (↑gw.n0p * ((t : ℂ) * Complex.I)) *
            (signC s2 ^ gw.n0m * (signC (realSignUnit x) * ((|x| : ℝ) : ℂ)) ^ gw.n0m *
              Complex.exp (↑gw.n0m * -((t : ℂ) * Complex.I)))
          = ((signC s2 * signC (realSignUnit x)) ^ gw.n0p *
              (signC s2 * signC (realSignUnit x)) ^ gw.n0m) *
            (Complex.exp (↑gw.n0p * ((t : ℂ) * Complex.I)) *
              Complex.exp (↑gw.n0m * -((t : ℂ) * Complex.I))) *
            (((|x| : ℝ) : ℂ) ^ gw.n0p * ((|x| : ℝ) : ℂ) ^ gw.n0m) := by
            simp only [mul_pow]; ring
        _ = _ := by rw [hsgn0, hexp0, hpow0]
    have hB2 : B2.det = signC s1 ^ gw.nu2 * (((2 / gw.a) ^ gw.n2 : ℝ) : ℂ) := by
      simp only [B2, det_smul, det_one, Fintype.card_sum, Fintype.card_fin, mul_one, cD, mul_pow,
        Complex.ofReal_pow, n2]
      have hsgn2 : signC s1 ^ (gw.n2p + gw.n2m) = signC s1 ^ gw.nu2 := by
        rw [← zpow_natCast]
        apply signC_zpow_eq_of_even_sub
        exact ⟨(gw.n2m : ℤ), by unfold nu2; push_cast; ring⟩
      rw [hsgn2]
    have hBrest : Brest.det = (Mrest.det.re : ℂ) := by
      -- Conjugate `Brest` by `fromBlocks 1 0 0 Y` and `fromBlocks 1 0 0 Y⁻¹`!
      have hY_mul_inv : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hYdet)
      have hYWY : Y * W * Y⁻¹ = X := by
        rw [← hXY, Matrix.mul_assoc, hY_mul_inv, Matrix.mul_one]
      let S_l : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := fromBlocks 1 0 0 Y
      let S_r : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := fromBlocks 1 0 0 Y⁻¹
      have hSdet : S_l.det * S_r.det = 1 := by
        rw [← det_mul]
        have : S_l * S_r = 1 := by simp [S_l, S_r, fromBlocks_multiply, hY_mul_inv, fromBlocks_one]
        rw [this, det_one]
      have hconj : S_l * Brest * S_r =
          fromBlocks (cD • (1 - X) + (cM * ePos) • X)
            ((-cD + cM * ePos) • (1 : Matrix (Fin p) (Fin p) ℂ))
            ((cD - cM * eNeg) • (X * (1 - X)))
            (cD • (1 - X) + (cM * eNeg) • X) := by
        simp only [S_l, S_r, Brest, A11, A12, A21, A22, fromBlocks_multiply, Matrix.one_mul,
          Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          smul_zero, sub_self, hY_mul_inv, hYYh, hYWY]
      have hdet_eq : Brest.det = (S_l * Brest * S_r).det := by
        rw [det_mul, det_mul, mul_right_comm, hSdet, one_mul]
      rw [hdet_eq, hconj]
      have hX1X_comm : (1 - X) * X = X * (1 - X) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
      have hcomm : (cD • (1 - X) + (cM * ePos) • X) * (cD • (1 - X) + (cM * eNeg) • X) =
          (cD • (1 - X) + (cM * eNeg) • X) * (cD • (1 - X) + (cM * ePos) • X) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hX1X_comm]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [det_fromBlocks_scalar12 _ _ _ _ hcomm, ← hMrest_det_eq]
      congr 1
      have he_prod : ePos * eNeg = 1 := by
        dsimp only [ePos, eNeg]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hcD2 : cD * cD = ((4 / gw.a ^ 2 : ℝ) : ℂ) := by
        dsimp only [cD]
        calc signC s1 * ((2 / gw.a : ℝ) : ℂ) * (signC s1 * ((2 / gw.a : ℝ) : ℂ))
            = (signC s1 * signC s1) * (((2 / gw.a : ℝ) : ℂ) ^ 2) := by ring
          _ = ((4 / gw.a ^ 2 : ℝ) : ℂ) := by rw [signC_mul_self, one_mul]; push_cast; ring
      have hcM2 : cM * cM = ((x ^ 2 : ℝ) : ℂ) := by
        dsimp only [cM]
        calc signC s2 * (x : ℂ) * (signC s2 * (x : ℂ))
            = (signC s2 * signC s2) * (x : ℂ) ^ 2 := by ring
          _ = ((x ^ 2 : ℝ) : ℂ) := by rw [signC_mul_self, one_mul]; push_cast; ring
      have h1X_sq : (1 - X) * (1 - X) + X * (1 - X) = 1 - X := by
        rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
      have hX_sq : X * X + X * (1 - X) = X := by
        rw [Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]
      calc (cD • (1 - X) + (cM * ePos) • X) * (cD • (1 - X) + (cM * eNeg) • X) -
            (-cD + cM * ePos) • ((cD - cM * eNeg) • (X * (1 - X)))
          = (cD * cD) • ((1 - X) * (1 - X) + X * (1 - X)) +
            (cM * cM) • (X * X + X * (1 - X)) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              hX1X_comm, smul_add]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            linear_combination
              ((X * X) i j + (X * (1 - X)) i j) * cM * cM * he_prod
        _ = Mrest := by rw [h1X_sq, hX_sq, hcD2, hcM2]
    rw [hB0, hB2, hBrest]
    simp only [Complex.ofReal_mul]
    ring
  obtain ⟨hmain, hpos⟩ := hdet_formula sD sm hm α
  obtain ⟨habs_eq, _⟩ := hdet_formula 1 1 (abs_pos.mpr hm).ne' 0
  have hnorm_eq : ‖(gw.gwOp1a 1 1 |m| 0).det‖ =
      |m| ^ gw.n0 * (2 / gw.a) ^ gw.n2 *
        (((4 / gw.a ^ 2 : ℝ) : ℂ) • (1 - X) + ((m ^ 2 : ℝ) : ℂ) • X).det.re := by
    rw [habs_eq, abs_abs, sq_abs]
    simp only [realSignUnit, abs_pos.mpr hm, ↓reduceIte, mul_one, signC, Units.val_one,
      Int.cast_one, _root_.one_zpow, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have h1b : (gw.gwOp1b sD sm m α).det = (gw.gwOp1a sD sm m α).det := by
    have hconj := congrArg Matrix.det (gw.gwOp1b_conjTranspose sD sm m α)
    rw [det_conjTranspose, det_mul, det_mul, mul_right_comm, ← det_mul, gw.hG_sq, det_one,
      one_mul] at hconj
    obtain ⟨hneg, _⟩ := hdet_formula sD sm hm (-α)
    rw [hneg] at hconj
    have hstar : star (signC (sm * realSignUnit m) ^ gw.nu0 * signC sD ^ gw.nu2 *
        Complex.exp (((-α : ℝ) : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
        ((|m| ^ gw.n0 * (2 / gw.a) ^ gw.n2 *
          (((4 / gw.a ^ 2 : ℝ) : ℂ) • (1 - X) + ((m ^ 2 : ℝ) : ℂ) • X).det.re : ℝ) : ℂ)) =
        signC (sm * realSignUnit m) ^ gw.nu0 * signC sD ^ gw.nu2 *
        Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
        ((|m| ^ gw.n0 * (2 / gw.a) ^ gw.n2 *
          (((4 / gw.a ^ 2 : ℝ) : ℂ) • (1 - X) + ((m ^ 2 : ℝ) : ℂ) • X).det.re : ℝ) : ℂ) := by
      simp only [Complex.star_def, map_mul, map_zpow₀, signC_conj, Complex.conj_ofReal,
        ← Complex.exp_conj, Complex.conj_I, Complex.ofReal_neg, map_neg, map_intCast]
      congr 2; congr 1; ring
    have h := congrArg star hconj
    rw [star_star, hstar] at h
    rw [h, hmain]
  exact ⟨_, hpos, hmain, h1b, by rw [gw.gwOp1c_eq_gwOp1a], hnorm_eq.symm⟩

/-- **Universal invertibility of Form B1 (`gwOp1a/1b/1c`):**
for all `m ≠ 0`, `α : ℝ`, `sD, sm : ℤˣ`, `det(gwOp1a sD sm m α) ≠ 0` (no singular locus for real `m ≠ 0`). -/
theorem gwOp1_det_ne_zero (sD sm : ℤˣ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    (gw.gwOp1a sD sm m α).det ≠ 0 := by
  obtain ⟨r, hr, hdet, _, _, _⟩ := gw.gwOp1_det_polar sD sm hm α
  rw [hdet]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (signC_ne_zero _))
    (zpow_ne_zero _ (signC_ne_zero _))) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr hr.ne')

/-- **Overall sign multiplier on a GW matrix:** multiplying by `ε : ℤˣ` contributes
`ε^N = ε^(ν₀ + ν₂)` (equals `+1` whenever `trace G = 0`, even when `ν₀` is odd!). -/
theorem gw_overall_sign (ε : ℤˣ) (M : Matrix (Fin N) (Fin N) ℂ) :
    (signC ε • M).det = signC ε ^ (gw.nu0 + gw.nu2) * M.det := by
  obtain ⟨p, eIdx, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := gw.block_diagonalize
  rw [det_smul, Fintype.card_fin, ← zpow_natCast]
  congr 1
  apply signC_zpow_eq_of_even_sub
  have hcard : N = gw.n0p + gw.n0m + gw.n2p + gw.n2m + 2 * p := by
    have h := Fintype.card_congr eIdx
    simp only [Fintype.card_fin, Fintype.card_sum] at h
    omega
  refine ⟨(gw.n0m : ℤ) + gw.n2m + p, ?_⟩
  unfold nu0 nu2
  omega

/-- **Complete Form B1 regulated same-operator ratio (`gwOp1_regulated_ratio`):**
for any `m ≠ 0`, `M ≠ 0`, arbitrary signs `ε₁, ε₂, sD₁, sD₂, sm, sM : ℤˣ`, and phases `α, β : ℝ`:
$$\frac{\det(\varepsilon_1 D^{(1)}(s_{D,1}, s_m, m, \alpha))}{\det(\varepsilon_2 D^{(1)}(s_{D,2}, s_M, M, \beta))}
  = (\varepsilon_1 \varepsilon_2)^{\nu_0 + \nu_2} (s_{D,1} s_{D,2})^{\nu_2}
    (s_m s_M \operatorname{sgn}(m M))^{\nu_0} e^{i(\alpha - \beta)\nu_0} \cdot R_{\text{mod}}$$
with `R_mod > 0`. In particular:
1. When `sD₁ = sD₂` and `ε₁ = ε₂`, `ν₂` cancels completely (for `0 < m * M`, same-sign regulator
   `sm = sM` gives sign factor `+1` and opposite-sign regulator `sm = -sM` gives sign factor
   `(-1)^ν₀`, times `e^{i(α - β)ν₀} * R_mod`, even for odd `ν₀` with `trace G = 0`).
2. When `trace G = 0`, flipping the overall sign (`ε₁ = -ε₂`) contributes `(-1)^(ν₀ + ν₂) = +1`.
3. Flipping `sD` alone (`sD₁ = -sD₂`, `ε₁ = ε₂`, `sm = sM`, `0 < m * M`) gives sign factor
   `(-1)^ν₂` (times `e^{i(α - β)ν₀} * R_mod`). -/
theorem gwOp1_regulated_ratio (ε₁ ε₂ sD₁ sD₂ sm sM : ℤˣ)
    {m M : ℝ} (hm : m ≠ 0) (hM : M ≠ 0) (α β : ℝ) :
    (signC ε₁ • gw.gwOp1a sD₁ sm m α).det / (signC ε₂ • gw.gwOp1a sD₂ sM M β).det =
      signC (ε₁ * ε₂) ^ (gw.nu0 + gw.nu2) *
        signC (sD₁ * sD₂) ^ gw.nu2 *
        signC (sm * sM * realSignUnit (m * M)) ^ gw.nu0 *
        Complex.exp (((α - β : ℝ) : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
        ((‖(gw.gwOp1a 1 1 |m| 0).det‖ / ‖(gw.gwOp1a 1 1 |M| 0).det‖ : ℝ) : ℂ) ∧
    0 < ‖(gw.gwOp1a 1 1 |m| 0).det‖ / ‖(gw.gwOp1a 1 1 |M| 0).det‖ := by
  obtain ⟨r1, hr1, hdet1, _, _, hnorm1⟩ := gw.gwOp1_det_polar sD₁ sm hm α
  obtain ⟨r2, hr2, hdet2, _, _, hnorm2⟩ := gw.gwOp1_det_polar sD₂ sM hM β
  rw [← hnorm1, ← hnorm2]
  refine ⟨?_, div_pos hr1 hr2⟩
  rw [gw.gw_overall_sign, gw.gw_overall_sign, hdet1, hdet2, Complex.ofReal_div]
  have hε : signC ε₁ ^ (gw.nu0 + gw.nu2) / signC ε₂ ^ (gw.nu0 + gw.nu2) =
      signC (ε₁ * ε₂) ^ (gw.nu0 + gw.nu2) := by
    rw [div_eq_mul_inv, signC_zpow_inv, signC_mul, mul_zpow]
  have hsD : signC sD₁ ^ gw.nu2 / signC sD₂ ^ gw.nu2 = signC (sD₁ * sD₂) ^ gw.nu2 := by
    rw [div_eq_mul_inv, signC_zpow_inv, signC_mul, mul_zpow]
  have hsm : signC (sm * realSignUnit m) ^ gw.nu0 / signC (sM * realSignUnit M) ^ gw.nu0 =
      signC (sm * sM * realSignUnit (m * M)) ^ gw.nu0 := by
    rw [div_eq_mul_inv, signC_zpow_inv, realSignUnit_mul hm hM]
    simp only [signC_mul, mul_zpow]; ring
  have hexp : Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) /
      Complex.exp ((β : ℂ) * Complex.I * (gw.nu0 : ℂ)) =
      Complex.exp (((α - β : ℝ) : ℂ) * Complex.I * (gw.nu0 : ℂ)) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  calc (signC ε₁ ^ (gw.nu0 + gw.nu2) *
        (signC (sm * realSignUnit m) ^ gw.nu0 * signC sD₁ ^ gw.nu2 *
          Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) * (r1 : ℂ))) /
      (signC ε₂ ^ (gw.nu0 + gw.nu2) *
        (signC (sM * realSignUnit M) ^ gw.nu0 * signC sD₂ ^ gw.nu2 *
          Complex.exp ((β : ℂ) * Complex.I * (gw.nu0 : ℂ)) * (r2 : ℂ)))
      = (signC ε₁ ^ (gw.nu0 + gw.nu2) / signC ε₂ ^ (gw.nu0 + gw.nu2)) *
        (signC sD₁ ^ gw.nu2 / signC sD₂ ^ gw.nu2) *
        (signC (sm * realSignUnit m) ^ gw.nu0 / signC (sM * realSignUnit M) ^ gw.nu0) *
        (Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) /
          Complex.exp ((β : ℂ) * Complex.I * (gw.nu0 : ℂ))) *
        ((r1 : ℂ) / (r2 : ℂ)) := by ring
    _ = _ := by rw [hε, hsD, hsm, hexp]

/-- **$N_f$-flavour product of Form B1 regulated same-operator ratios** (with matching `ε₁ = ε₂`,
`sD₁ = sD₂`, `β = 0`, and nonzero real masses `m j ≠ 0`, `M j ≠ 0`): equals
`(∏ j, sm j * sM j * realSignUnit (m j * M j))^ν₀ * exp(i (∑ α_j) ν₀)` times a strictly positive
real modulus. -/
theorem gwOp1_regulated_product_nf (nf : ℕ) (ε sD sm sM : Fin nf → ℤˣ) (m M α : Fin nf → ℝ)
    (hm : ∀ j, m j ≠ 0) (hM : ∀ j, M j ≠ 0) :
    (∏ j : Fin nf,
      (signC (ε j) • gw.gwOp1a (sD j) (sm j) (m j) (α j)).det /
      (signC (ε j) • gw.gwOp1a (sD j) (sM j) (M j) 0).det) =
      signC (∏ j : Fin nf, sm j * sM j * realSignUnit (m j * M j)) ^ gw.nu0 *
        Complex.exp (((∑ j : Fin nf, α j : ℝ) : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
        ((∏ j : Fin nf, ‖(gw.gwOp1a 1 1 |m j| 0).det‖ /
          ‖(gw.gwOp1a 1 1 |M j| 0).det‖ : ℝ) : ℂ) ∧
    0 < ∏ j : Fin nf, ‖(gw.gwOp1a 1 1 |m j| 0).det‖ / ‖(gw.gwOp1a 1 1 |M j| 0).det‖ := by
  have hterm : ∀ j : Fin nf,
      (signC (ε j) • gw.gwOp1a (sD j) (sm j) (m j) (α j)).det /
      (signC (ε j) • gw.gwOp1a (sD j) (sM j) (M j) 0).det =
        signC (sm j * sM j * realSignUnit (m j * M j)) ^ gw.nu0 *
        Complex.exp ((α j : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
        ((‖(gw.gwOp1a 1 1 |m j| 0).det‖ / ‖(gw.gwOp1a 1 1 |M j| 0).det‖ : ℝ) : ℂ) := by
    intro j
    have h := (gw.gwOp1_regulated_ratio (ε j) (ε j) (sD j) (sD j) (sm j) (sM j)
      (hm j) (hM j) (α j) 0).1
    have hε : ε j * ε j = 1 := by rcases Int.units_eq_one_or (ε j) with h1 | h1 <;> simp [h1]
    have hsD : sD j * sD j = 1 := by rcases Int.units_eq_one_or (sD j) with h1 | h1 <;> simp [h1]
    rw [hε, hsD] at h
    simpa [signC] using h
  refine ⟨?_, Finset.prod_pos fun j _ =>
    (gw.gwOp1_regulated_ratio (ε j) (ε j) (sD j) (sD j) (sm j) (sM j) (hm j) (hM j) (α j) 0).2⟩
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hsgn : (∏ j : Fin nf, signC (sm j * sM j * realSignUnit (m j * M j)) ^ gw.nu0) =
      signC (∏ j : Fin nf, sm j * sM j * realSignUnit (m j * M j)) ^ gw.nu0 := by
    rw [signC_prod, Finset.prod_zpow]
  have hexp : (∏ j : Fin nf, Complex.exp ((α j : ℂ) * Complex.I * (gw.nu0 : ℂ))) =
      Complex.exp (((∑ j : Fin nf, α j : ℝ) : ℂ) * Complex.I * (gw.nu0 : ℂ)) := by
    rw [← Complex.exp_sum]; congr 1; rw [Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hsgn, hexp, Complex.ofReal_prod]

/-- **Form B1 ratio against a zero-index reference GW operator `gw₀` (`nu0 = 0`, matching `trace G`):**
for shared `ε`, `sD`, `sm`, nonzero real mass `m ≠ 0`, and phase `α`, unlike the same-operator
ratio, `ν₂(gw) - ν₂(gw₀) = -ν₀(gw)` **survives** and combines with `(sm * sgn m)^ν₀` to produce
`(sD * sm * sgn m)^ν₀ * exp(i α ν₀)` times a strictly positive real modulus (including when
`trace G = 0`). -/
theorem gwOp1_reference_ratio {N₀ : ℕ} (gw₀ : GWData N₀)
    (hnu0 : gw₀.nu0 = 0) (htr : Matrix.trace gw.G = Matrix.trace gw₀.G)
    (ε sD sm : ℤˣ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    (signC ε • gw.gwOp1a sD sm m α).det / (signC ε • gw₀.gwOp1a sD sm m α).det =
      signC (sD * sm * realSignUnit m) ^ gw.nu0 *
        Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
        ((‖(gw.gwOp1a 1 1 |m| 0).det‖ / ‖(gw₀.gwOp1a 1 1 |m| 0).det‖ : ℝ) : ℂ) ∧
    0 < ‖(gw.gwOp1a 1 1 |m| 0).det‖ / ‖(gw₀.gwOp1a 1 1 |m| 0).det‖ := by
  obtain ⟨r1, hr1, hdet1, _, _, hnorm1⟩ := gw.gwOp1_det_polar sD sm hm α
  obtain ⟨r2, hr2, hdet2, _, _, hnorm2⟩ := gw₀.gwOp1_det_polar sD sm hm α
  rw [← hnorm1, ← hnorm2]
  refine ⟨?_, div_pos hr1 hr2⟩
  have htr1 := gw.trace_identities.1
  have htr2 := gw₀.trace_identities.1
  have hsum_eq : gw.nu0 + gw.nu2 = gw₀.nu0 + gw₀.nu2 := by
    have hC : ((gw.nu0 + gw.nu2 : ℤ) : ℂ) = ((gw₀.nu0 + gw₀.nu2 : ℤ) : ℂ) := by
      push_cast; rw [← htr1, ← htr2, htr]
    exact_mod_cast hC
  have hnu2_diff : gw.nu2 - gw₀.nu2 = -gw.nu0 := by omega
  rw [gw.gw_overall_sign, gw₀.gw_overall_sign, hdet1, hdet2, hsum_eq, hnu0,
    zpow_zero, one_mul, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_div]
  have hε_ne : signC ε ^ (0 + gw₀.nu2) ≠ 0 := zpow_ne_zero _ (signC_ne_zero _)
  have hsD_ratio : signC sD ^ gw.nu2 / signC sD ^ gw₀.nu2 = signC sD ^ gw.nu0 := by
    rw [← zpow_sub₀ (signC_ne_zero sD), hnu2_diff, signC_zpow_neg]
  calc (signC ε ^ (0 + gw₀.nu2) *
        (signC (sm * realSignUnit m) ^ gw.nu0 * signC sD ^ gw.nu2 *
          Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) * (r1 : ℂ))) /
      (signC ε ^ (0 + gw₀.nu2) * (signC sD ^ gw₀.nu2 * (r2 : ℂ)))
      = (signC sD ^ gw.nu2 / signC sD ^ gw₀.nu2) *
        signC (sm * realSignUnit m) ^ gw.nu0 *
        Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) * ((r1 : ℂ) / (r2 : ℂ)) := by
        field_simp [hε_ne]
    _ = _ := by
        rw [hsD_ratio, ← mul_zpow, ← signC_mul, ← mul_assoc sD sm]

/-- **Exact determinant and singular locus of Form B2 (unprojected mass `gwOp2`):**
for all `m ≠ 0`, `α : ℝ`, `sD, sm : ℤˣ`, letting `z_+ := sD * (2/a) + sm * m * exp(i α)`:
1. `det(gwOp2 sD sm m α) = (sm * sgn m)^ν₀ * exp(i α ν₀) * |m|^n₀ * z_+^{n2p} * (conj z_+)^{n2m} * r_rest`
   with `r_rest > 0` strictly real and positive for all `m, α`;
2. `det(gwOp2 sD sm m α) = 0 ↔ n2 > 0 ∧ sD * (2/a) + sm * m * exp(i α) = 0`. -/
theorem gwOp2_det_and_singular_iff (sD sm : ℤˣ) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    let zP : ℂ := signC sD * ((2 / gw.a : ℝ) : ℂ) +
      signC sm * (m : ℂ) * Complex.exp ((α : ℂ) * Complex.I)
    (∃ rRest : ℝ, 0 < rRest ∧
      (gw.gwOp2 sD sm m α).det =
        signC (sm * realSignUnit m) ^ gw.nu0 *
          Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
          ((|m| ^ gw.n0 : ℝ) : ℂ) *
          (zP ^ gw.n2p * (conj zP) ^ gw.n2m) * (rRest : ℂ)) ∧
    ((gw.gwOp2 sD sm m α).det = 0 ↔ 0 < gw.n2 ∧ zP = 0) := by
  intro zP
  obtain ⟨p, eIdx, Q, X, Y, W, hQl, hQr, hXpd, h1Xpd, hXY, hYYh, hYdet, hGblk, hDblk⟩ :=
    gw.block_diagonalize
  let cD : ℂ := signC sD * ((2 / gw.a : ℝ) : ℂ)
  let cM : ℂ := signC sm * (m : ℂ)
  let ePos := Complex.exp ((α : ℂ) * Complex.I)
  let eNeg := Complex.exp (-((α : ℂ) * Complex.I))
  have hcos_add : (Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ) = ePos := by
    dsimp only [ePos]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hcos_sub : (Real.cos α : ℂ) - Complex.I * (Real.sin α : ℂ) = eNeg := by
    dsimp only [eNeg]
    rw [← neg_mul, Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  -- Define the `PosDef` Hermitian matrix `M2rest` for the non-real block determinant!
  let L0 : Matrix (Fin p) (Fin p) ℂ :=
    (m : ℂ) • (1 : Matrix (Fin p) (Fin p) ℂ) +
      ((signR (sD * sm) * (2 / gw.a) * Real.cos α : ℝ) : ℂ) • (1 - X)
  let M2rest : Matrix (Fin p) (Fin p) ℂ :=
    L0ᴴ * L0 + (((4 / gw.a ^ 2 * Real.sin α ^ 2 : ℝ) : ℂ) • ((1 - X) * (1 - X)) +
      ((4 / gw.a ^ 2 : ℝ) : ℂ) • (Y * Yᴴ))
  have hM2_pd : M2rest.PosDef := by
    have hL0_psd : (L0ᴴ * L0).PosSemidef := posSemidef_conjTranspose_mul_self L0
    have h1X_sq_psd : ((1 - X) * (1 - X)).PosSemidef := by
      have h := posSemidef_conjTranspose_mul_self (1 - X)
      have h1Xh : (1 - X)ᴴ = 1 - X := h1Xpd.1
      rwa [h1Xh] at h
    have hsin_nn : (0 : ℂ) ≤ ((4 / gw.a ^ 2 * Real.sin α ^ 2 : ℝ) : ℂ) :=
      Complex.le_def.mpr ⟨mul_nonneg (div_nonneg (by norm_num) (sq_nonneg gw.a)) (sq_nonneg _), rfl⟩
    have hYY_pd : (Y * Yᴴ).PosDef := by
      refine posDef_of_dotProduct_pos
        (by simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]) fun u hu => ?_
      have hne : Yᴴ *ᵥ u ≠ 0 := by
        intro h0
        have hYhd : Yᴴ.det ≠ 0 := by rw [det_conjTranspose]; exact star_ne_zero.mpr hYdet
        have hinv : Yᴴ⁻¹ *ᵥ (Yᴴ *ᵥ u) = u := by
          rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hYhd), one_mulVec]
        rw [h0, mulVec_zero] at hinv
        exact hu hinv.symm
      have hdot : star u ⬝ᵥ ((Y * Yᴴ) *ᵥ u) = star (Yᴴ *ᵥ u) ⬝ᵥ (Yᴴ *ᵥ u) := by
        have hYeq : Y * Yᴴ = (Yᴴ)ᴴ * Yᴴ := by rw [conjTranspose_conjTranspose]
        rw [hYeq]
        exact dotProduct_star_conjTranspose_mul Yᴴ u
      rw [hdot]
      exact Matrix.dotProduct_star_self_pos_iff.mpr hne
    have h4a_pos : (0 : ℂ) < ((4 / gw.a ^ 2 : ℝ) : ℂ) :=
      Complex.lt_def.mpr ⟨div_pos (by norm_num) (pow_pos gw.ha 2), rfl⟩
    have hpd := (hYY_pd.smul h4a_pos).add_posSemidef (hL0_psd.add (h1X_sq_psd.smul hsin_nn))
    have heq : ((4 / gw.a ^ 2 : ℝ) : ℂ) • (Y * Yᴴ) +
        (L0ᴴ * L0 + ((4 / gw.a ^ 2 * Real.sin α ^ 2 : ℝ) : ℂ) • ((1 - X) * (1 - X))) = M2rest := by
      dsimp only [M2rest]
      ext i j; simp only [Matrix.add_apply]; ring
    rwa [heq] at hpd
  have hM2_pos : 0 < M2rest.det.re := (Complex.lt_def.mp hM2_pd.det_pos).1
  have hM2_eq : M2rest.det = (M2rest.det.re : ℂ) :=
    Complex.ext rfl (by simp [((Complex.lt_def.mp hM2_pd.det_pos).2).symm])
  have hdet_eq : (gw.gwOp2 sD sm m α).det =
      signC (sm * realSignUnit m) ^ gw.nu0 *
        Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
        ((|m| ^ gw.n0 : ℝ) : ℂ) *
        (zP ^ gw.n2p * (conj zP) ^ gw.n2m) * (M2rest.det.re : ℂ) := by
    rw [← det_conj_unitary eIdx Q hQl]
    have hQ_prod : Qᴴ * gw.gwOp2 sD sm m α * Q =
        signC sD • (Qᴴ * gw.D * Q) +
          (signC sm * (m : ℂ)) •
            ((Real.cos α : ℂ) • 1 + (Complex.I * (Real.sin α : ℂ)) • (Qᴴ * gw.G * Q)) := by
      unfold gwOp2 expIG
      rw [conj_add, conj_smul, conj_smul, conj_add, conj_smul, conj_one hQl, conj_smul]
    rw [hQ_prod, hGblk, hDblk]
    have hconj_zP : conj zP = cD + cM * eNeg := by
      dsimp only [zP, cD, cM, eNeg]
      rw [map_add, map_mul, map_mul, map_mul, signC_conj, signC_conj, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg]
    let B0 : Matrix (Fin gw.n0p ⊕ Fin gw.n0m) (Fin gw.n0p ⊕ Fin gw.n0m) ℂ :=
      fromBlocks ((cM * ePos) • 1) 0 0 ((cM * eNeg) • 1)
    let B2 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ :=
      fromBlocks (zP • 1) 0 0 ((conj zP) • 1)
    let Brest : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ :=
      fromBlocks (cD • (1 - X) + (cM * ePos) • 1) ((-cD) • Y) (cD • Yᴴ)
        (cD • (1 - W) + (cM * eNeg) • 1)
    have hbig : signC sD • fromBlocks
          (fromBlocks 0 0 0 (((2 / gw.a : ℝ) : ℂ) • (1 : Matrix (Fin gw.n2p ⊕ Fin gw.n2m) (Fin gw.n2p ⊕ Fin gw.n2m) ℂ))) 0 0
          (((2 / gw.a : ℝ) : ℂ) • fromBlocks (1 - X) (-Y) Yᴴ (1 - W)) +
        (signC sm * (m : ℂ)) •
          ((Real.cos α : ℂ) • 1 + (Complex.I * (Real.sin α : ℂ)) •
            fromBlocks (fromBlocks (fromBlocks 1 0 0 (-1)) 0 0 (fromBlocks 1 0 0 (-1))) 0 0 (fromBlocks 1 0 0 (-1))) =
        fromBlocks (fromBlocks B0 0 0 B2) 0 0 Brest := by
      have hexp_blk : ∀ (k1 k2 : ℕ),
          (Real.cos α : ℂ) • (1 : Matrix (Fin k1 ⊕ Fin k2) (Fin k1 ⊕ Fin k2) ℂ) +
            (Complex.I * (Real.sin α : ℂ)) • fromBlocks (1 : Matrix (Fin k1) (Fin k1) ℂ) 0 0 (-1) =
          fromBlocks (ePos • 1) 0 0 (eNeg • 1) := fun k1 k2 => by
        rw [fromBlocks_diag_one, fromBlocks_diag_smul, fromBlocks_diag_smul, fromBlocks_diag_add]
        simp only [smul_neg, ← add_smul, ← sub_eq_add_neg, ← sub_smul, hcos_add, hcos_sub,
          ePos, eNeg]
      have hGexp : (Real.cos α : ℂ) •
            (1 : Matrix (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin p))
              (((Fin gw.n0p ⊕ Fin gw.n0m) ⊕ (Fin gw.n2p ⊕ Fin gw.n2m)) ⊕ (Fin p ⊕ Fin p)) ℂ) +
            (Complex.I * (Real.sin α : ℂ)) •
              fromBlocks (fromBlocks (fromBlocks (1 : Matrix (Fin gw.n0p) (Fin gw.n0p) ℂ) 0 0 (-1)) 0 0
                (fromBlocks (1 : Matrix (Fin gw.n2p) (Fin gw.n2p) ℂ) 0 0 (-1))) 0 0
                (fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) 0 0 (-1)) =
          fromBlocks (fromBlocks (fromBlocks (ePos • 1) 0 0 (eNeg • 1)) 0 0
            (fromBlocks (ePos • 1) 0 0 (eNeg • 1))) 0 0 (fromBlocks (ePos • 1) 0 0 (eNeg • 1)) := by
        rw [fromBlocks_diag_one, fromBlocks_diag_smul, fromBlocks_diag_smul, fromBlocks_diag_add,
          fromBlocks_diag_one, fromBlocks_diag_smul, fromBlocks_diag_smul, fromBlocks_diag_add]
        simp only [hexp_blk]
      rw [hGexp, fromBlocks_diag_smul (signC sD), fromBlocks_diag_smul (signC sm * (m : ℂ)),
        fromBlocks_diag_add]
      congr 1
      · rw [fromBlocks_diag_smul, fromBlocks_diag_smul, fromBlocks_diag_add]
        congr 1
        · rw [smul_zero, zero_add, fromBlocks_diag_smul]
          simp only [smul_smul, B0, cM]
        · rw [fromBlocks_diag_one, fromBlocks_diag_smul, fromBlocks_diag_smul, fromBlocks_diag_smul,
            fromBlocks_diag_add]
          dsimp only [B2]
          rw [hconj_zP]
          simp only [smul_smul, ← add_smul, zP, cD, cM, ePos, eNeg, mul_assoc]
      · simp only [fromBlocks_smul, fromBlocks_add, smul_zero, add_zero, smul_smul,
          smul_neg, neg_smul, Brest, cD, cM]
    rw [hbig, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂]
    have hB0 : B0.det = signC (sm * realSignUnit m) ^ gw.nu0 *
        Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) * ((|m| ^ gw.n0 : ℝ) : ℂ) := by
      simp only [B0, det_fromBlocks_zero₁₂, det_smul, det_one, Fintype.card_fin, mul_one,
        cM, ePos, eNeg, mul_pow, ← Complex.exp_natCast_mul]
      have hx_eq : (m : ℂ) = signC (realSignUnit m) * ((|m| : ℝ) : ℂ) := by
        rw [← signR_ofReal, ← Complex.ofReal_mul, realSignUnit_mul_abs hm]
      rw [hx_eq]
      have hsgn0 : (signC sm * signC (realSignUnit m)) ^ gw.n0p *
          (signC sm * signC (realSignUnit m)) ^ gw.n0m =
          signC (sm * realSignUnit m) ^ gw.nu0 := by
        rw [← signC_mul, ← pow_add, ← zpow_natCast]
        apply signC_zpow_eq_of_even_sub
        exact ⟨(gw.n0m : ℤ), by unfold nu0; push_cast; ring⟩
      have hexp0 : Complex.exp (↑gw.n0p * ((α : ℂ) * Complex.I)) *
          Complex.exp (↑gw.n0m * -((α : ℂ) * Complex.I)) =
          Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; unfold nu0; push_cast; ring
      have hpow0 : ((|m| : ℝ) : ℂ) ^ gw.n0p * ((|m| : ℝ) : ℂ) ^ gw.n0m =
          ((|m| ^ gw.n0 : ℝ) : ℂ) := by
        rw [← pow_add]; simp [n0]
      calc signC sm ^ gw.n0p * (signC (realSignUnit m) * ((|m| : ℝ) : ℂ)) ^ gw.n0p *
            Complex.exp (↑gw.n0p * ((α : ℂ) * Complex.I)) *
            (signC sm ^ gw.n0m * (signC (realSignUnit m) * ((|m| : ℝ) : ℂ)) ^ gw.n0m *
              Complex.exp (↑gw.n0m * -((α : ℂ) * Complex.I)))
          = ((signC sm * signC (realSignUnit m)) ^ gw.n0p *
              (signC sm * signC (realSignUnit m)) ^ gw.n0m) *
            (Complex.exp (↑gw.n0p * ((α : ℂ) * Complex.I)) *
              Complex.exp (↑gw.n0m * -((α : ℂ) * Complex.I))) *
            (((|m| : ℝ) : ℂ) ^ gw.n0p * ((|m| : ℝ) : ℂ) ^ gw.n0m) := by
            simp only [mul_pow]; ring
        _ = _ := by rw [hsgn0, hexp0, hpow0]
    have hB2 : B2.det = zP ^ gw.n2p * (conj zP) ^ gw.n2m := by
      simp [B2]
    have hBrest : Brest.det = (M2rest.det.re : ℂ) := by
      have hY_mul_inv : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hYdet)
      have hYWY : Y * W * Y⁻¹ = X := by
        rw [← hXY, Matrix.mul_assoc, hY_mul_inv, Matrix.mul_one]
      let S_l : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := fromBlocks 1 0 0 Y
      let S_r : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ := fromBlocks 1 0 0 Y⁻¹
      have hSdet : S_l.det * S_r.det = 1 := by
        rw [← det_mul]
        have : S_l * S_r = 1 := by simp [S_l, S_r, fromBlocks_multiply, hY_mul_inv, fromBlocks_one]
        rw [this, det_one]
      have hconj : S_l * Brest * S_r =
          fromBlocks (cD • (1 - X) + (cM * ePos) • 1)
            ((-cD) • (1 : Matrix (Fin p) (Fin p) ℂ))
            (cD • (Y * Yᴴ))
            (cD • (1 - X) + (cM * eNeg) • 1) := by
        simp only [S_l, S_r, Brest, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
          Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, smul_zero, sub_self,
          hY_mul_inv, hYWY]
      have hdet_eq : Brest.det = (S_l * Brest * S_r).det := by
        rw [det_mul, det_mul, mul_right_comm, hSdet, one_mul]
      rw [hdet_eq, hconj]
      have hcomm : (cD • (1 - X) + (cM * ePos) • 1) * (cD • (1 - X) + (cM * eNeg) • 1) =
          (cD • (1 - X) + (cM * eNeg) • 1) * (cD • (1 - X) + (cM * ePos) • 1) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [det_fromBlocks_scalar12 _ _ _ _ hcomm, ← hM2_eq]
      congr 1
      have hL0h : L0ᴴ = L0 := by
        have h1Xh : (1 - X)ᴴ = 1 - X := h1Xpd.1
        simp only [L0, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
          Complex.star_def, Complex.conj_ofReal, h1Xh]
      have he_prod : ePos * eNeg = 1 := by
        dsimp only [ePos, eNeg]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have he_sum : ePos + eNeg = 2 * (Real.cos α : ℂ) := by
        rw [← hcos_add, ← hcos_sub]; ring
      have hcD2 : cD * cD = ((4 / gw.a ^ 2 : ℝ) : ℂ) := by
        dsimp only [cD]
        calc signC sD * ((2 / gw.a : ℝ) : ℂ) * (signC sD * ((2 / gw.a : ℝ) : ℂ))
            = (signC sD * signC sD) * (((2 / gw.a : ℝ) : ℂ) ^ 2) := by ring
          _ = ((4 / gw.a ^ 2 : ℝ) : ℂ) := by rw [signC_mul_self, one_mul]; push_cast; ring
      have hcM2 : cM * cM = ((m ^ 2 : ℝ) : ℂ) := by
        dsimp only [cM]
        calc signC sm * (m : ℂ) * (signC sm * (m : ℂ))
            = (signC sm * signC sm) * (m : ℂ) ^ 2 := by ring
          _ = ((m ^ 2 : ℝ) : ℂ) := by rw [signC_mul_self, one_mul]; push_cast; ring
      have hcs : cD * cM = ((signR (sD * sm) * (2 / gw.a) * m : ℝ) : ℂ) := by
        dsimp only [cD, cM]
        rw [Complex.ofReal_mul, Complex.ofReal_mul, signR_ofReal, signC_mul]
        ring
      have hcs2 : ((signR (sD * sm) * (2 / gw.a) * Real.cos α : ℝ) : ℂ) ^ 2 +
          ((4 / gw.a ^ 2 * Real.sin α ^ 2 : ℝ) : ℂ) = ((4 / gw.a ^ 2 : ℝ) : ℂ) := by
        have hsc : (Real.cos α) ^ 2 + (Real.sin α) ^ 2 = 1 := Real.cos_sq_add_sin_sq α
        have hsr : (signR (sD * sm)) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (sD * sm) with h | h <;> simp [signR, h]
        have hr : (signR (sD * sm) * (2 / gw.a) * Real.cos α) ^ 2 +
            4 / gw.a ^ 2 * Real.sin α ^ 2 = 4 / gw.a ^ 2 := by
          calc (signR (sD * sm) * (2 / gw.a) * Real.cos α) ^ 2 + 4 / gw.a ^ 2 * Real.sin α ^ 2
              = (signR (sD * sm)) ^ 2 * (4 / gw.a ^ 2) * (Real.cos α) ^ 2 +
                4 / gw.a ^ 2 * (Real.sin α) ^ 2 := by ring
            _ = 4 / gw.a ^ 2 * ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) := by rw [hsr]; ring
            _ = 4 / gw.a ^ 2 := by rw [hsc, mul_one]
        exact_mod_cast hr
      have hcross : cD * cM * (ePos + eNeg) =
          2 * (m : ℂ) * ((signR (sD * sm) * (2 / gw.a) * Real.cos α : ℝ) : ℂ) := by
        rw [he_sum, hcs]; push_cast; ring
      have hcM_sq : cM * cM = (m : ℂ) ^ 2 := by rw [hcM2]; push_cast; ring
      dsimp only [M2rest]
      rw [hL0h]
      dsimp only [L0]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul, Matrix.mul_one]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination
        ((1 - X) * (1 - X)) i j * (hcD2 - hcs2) +
        ((1 : Matrix (Fin p) (Fin p) ℂ) i j - X i j) * hcross +
        (1 : Matrix (Fin p) (Fin p) ℂ) i j * (cM * cM * he_prod + hcM_sq) +
        (Y * Yᴴ) i j * hcD2
    rw [hB0, hB2, hBrest]
  refine ⟨⟨M2rest.det.re, hM2_pos, hdet_eq⟩, ?_⟩
  rw [hdet_eq]
  have hpref : signC (sm * realSignUnit m) ^ gw.nu0 *
      Complex.exp ((α : ℂ) * Complex.I * (gw.nu0 : ℂ)) *
      ((|m| ^ gw.n0 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (signC_ne_zero _)) (Complex.exp_ne_zero _))
      (Complex.ofReal_ne_zero.mpr (pow_pos (abs_pos.mpr hm) _).ne')
  have hrest_ne : (M2rest.det.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM2_pos.ne'
  simp only [mul_eq_zero, hpref, hrest_ne, false_or, or_false, pow_eq_zero_iff',
    map_eq_zero, n2]
  constructor
  · rintro (⟨hz, h1⟩ | ⟨hz, h2⟩)
    · exact ⟨by omega, hz⟩
    · exact ⟨by omega, hz⟩
  · rintro ⟨hpos, hz⟩
    by_cases h1 : gw.n2p = 0
    · right; exact ⟨hz, by omega⟩
    · left; exact ⟨hz, h1⟩

/-- **Form B2 positivity for `0 < m` at `α = 0, trace G = 0` (for BOTH overall signs `ε = ±1`)
and sign jump across `M = 2/a` when `sM = -sD`:**
when `trace G = 0` (`ν₂ = -ν₀`, `Even N`), `α = 0`, `sD = sm = 1`, `0 < m`:
1. `det(ε • gwOp2 1 1 m 0)` is strictly real and positive for BOTH `ε = ±1` and EVERY index `ν₀`;
2. With opposite-sign unprojected regulator `gwOp2 1 (-1) M 0` (`M > 0`):
   - for `0 < M < 2 / a`, the ratio has sign **`(-1)^ν₀`**;
   - at `M = 2 / a` (when `n2 > 0`), the denominator **vanishes (`det = 0`)**;
   - for `M > 2 / a`, the sign of `2/a - M` flips on `E_{2/a}`, cancelling `(-1)^ν₀` so the ratio
     becomes **strictly positive (`+1`) for EVERY `ν₀`**! -/
theorem gwOp2_pos_and_sign_jump (htr : Matrix.trace gw.G = 0)
    (ε : ℤˣ) {m : ℝ} (hm0 : 0 < m) :
    let D_m := (signC ε • gw.gwOp2 1 1 m 0).det
    (D_m.im = 0 ∧ 0 < D_m.re) ∧
    (∀ {M : ℝ}, 0 < M → M < 2 / gw.a →
      ∃ r : ℝ, 0 < r ∧
        (gw.gwOp2 1 1 m 0).det / (gw.gwOp2 1 (-1) M 0).det = (-1 : ℂ) ^ gw.nu0 * (r : ℂ)) ∧
    (0 < gw.n2 → (gw.gwOp2 1 (-1) (2 / gw.a) 0).det = 0) ∧
    (∀ {M : ℝ}, 2 / gw.a < M →
      ((gw.gwOp2 1 1 m 0).det / (gw.gwOp2 1 (-1) M 0).det).im = 0 ∧
      0 < ((gw.gwOp2 1 1 m 0).det / (gw.gwOp2 1 (-1) M 0).det).re) := by
  have hnu2 : gw.nu2 = -gw.nu0 := (gw.trace_identities.2.2.2.2 htr).1
  have hsum0 : gw.nu0 + gw.nu2 = 0 := by omega
  obtain ⟨⟨r_m, hr_m, hdet_m⟩, _⟩ := gw.gwOp2_det_and_singular_iff 1 1 hm0.ne' 0
  have hdet_m_pos : (gw.gwOp2 1 1 m 0).det =
      ((m ^ gw.n0 * (2 / gw.a + m) ^ gw.n2 * r_m : ℝ) : ℂ) ∧
      0 < m ^ gw.n0 * (2 / gw.a + m) ^ gw.n2 * r_m := by
    have h2am : 0 < 2 / gw.a + m := add_pos (div_pos two_pos gw.ha) hm0
    refine ⟨?_, mul_pos (mul_pos (pow_pos hm0 _) (pow_pos h2am _)) hr_m⟩
    rw [hdet_m]
    have hrs : realSignUnit m = 1 := by simp [realSignUnit, hm0]
    rw [hrs, mul_one, abs_of_pos hm0]
    simp only [signC, Units.val_one, Int.cast_one, _root_.one_zpow, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul, mul_one, ← Complex.ofReal_add, Complex.conj_ofReal, ← pow_add,
      n2, Complex.ofReal_mul, Complex.ofReal_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gw.gw_overall_sign, hsum0, zpow_zero, one_mul, hdet_m_pos.1,
      Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, hdet_m_pos.2⟩
  · intro M hM0 hMa
    obtain ⟨⟨r_M, hr_M, hdet_M⟩, _⟩ := gw.gwOp2_det_and_singular_iff 1 (-1) hM0.ne' 0
    have h2aM : 0 < 2 / gw.a - M := sub_pos.mpr hMa
    have hdet_M' : (gw.gwOp2 1 (-1) M 0).det =
        (-1 : ℂ) ^ gw.nu0 * ((M ^ gw.n0 * (2 / gw.a - M) ^ gw.n2 * r_M : ℝ) : ℂ) := by
      rw [hdet_M]
      have hrs : realSignUnit M = 1 := by simp [realSignUnit, hM0]
      rw [hrs, mul_one, abs_of_pos hM0]
      simp only [signC, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul, mul_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        ← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.conj_ofReal, ← pow_add, n2,
        Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    have hMpos : 0 < M ^ gw.n0 * (2 / gw.a - M) ^ gw.n2 * r_M :=
      mul_pos (mul_pos (pow_pos hM0 _) (pow_pos h2aM _)) hr_M
    refine ⟨(m ^ gw.n0 * (2 / gw.a + m) ^ gw.n2 * r_m) /
        (M ^ gw.n0 * (2 / gw.a - M) ^ gw.n2 * r_M), div_pos hdet_m_pos.2 hMpos, ?_⟩
    rw [hdet_m_pos.1, hdet_M', Complex.ofReal_div]
    have hinv : ((-1 : ℂ) ^ gw.nu0)⁻¹ = (-1 : ℂ) ^ gw.nu0 := by
      simpa [signC] using signC_zpow_inv (-1) gw.nu0
    rw [div_eq_mul_inv, mul_inv, hinv]; ring
  · intro hn2
    have h2a_pos : (0 : ℝ) < 2 / gw.a := div_pos two_pos gw.ha
    rw [(gw.gwOp2_det_and_singular_iff 1 (-1) h2a_pos.ne' 0).2]
    refine ⟨hn2, ?_⟩
    simp [signC]
  · intro M hMa
    have hM0 : 0 < M := lt_trans (div_pos two_pos gw.ha) hMa
    obtain ⟨⟨r_M, hr_M, hdet_M⟩, _⟩ := gw.gwOp2_det_and_singular_iff 1 (-1) hM0.ne' 0
    have hM2a : 0 < M - 2 / gw.a := sub_pos.mpr hMa
    have hdet_M' : (gw.gwOp2 1 (-1) M 0).det =
        ((M ^ gw.n0 * (M - 2 / gw.a) ^ gw.n2 * r_M : ℝ) : ℂ) := by
      rw [hdet_M]
      have hrs : realSignUnit M = 1 := by simp [realSignUnit, hM0]
      rw [hrs, mul_one, abs_of_pos hM0]
      have hz : signC 1 * ((2 / gw.a : ℝ) : ℂ) +
          signC (-1) * (M : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) =
          (-1 : ℂ) * ((M - 2 / gw.a : ℝ) : ℂ) := by
        simp [signC]; ring
      rw [hz, map_mul, map_neg, map_one, Complex.conj_ofReal, mul_pow, mul_pow]
      have hsgn_cancel : (-1 : ℂ) ^ gw.nu0 * ((-1 : ℂ) ^ gw.n2p * (-1 : ℂ) ^ gw.n2m) = 1 := by
        rw [← pow_add, ← zpow_natCast]
        have h1 : (-1 : ℂ) ^ ((gw.n2p + gw.n2m : ℕ) : ℤ) = (-1 : ℂ) ^ gw.nu2 := by
          simpa [signC] using (signC_zpow_eq_of_even_sub (-1) (n := (gw.n2p + gw.n2m : ℕ)) (m := gw.nu2)
            ⟨(gw.n2m : ℤ), by unfold nu2; push_cast; ring⟩)
        rw [h1, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hsum0, zpow_zero]
      simp only [signC, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_mul,
        Complex.ofReal_pow]
      calc (-1 : ℂ) ^ gw.nu0 * (M : ℂ) ^ gw.n0 *
            ((-1 : ℂ) ^ gw.n2p * ((M - 2 / gw.a : ℝ) : ℂ) ^ gw.n2p *
              ((-1 : ℂ) ^ gw.n2m * ((M - 2 / gw.a : ℝ) : ℂ) ^ gw.n2m)) * (r_M : ℂ)
          = ((-1 : ℂ) ^ gw.nu0 * ((-1 : ℂ) ^ gw.n2p * (-1 : ℂ) ^ gw.n2m)) *
            ((M : ℂ) ^ gw.n0 * (((M - 2 / gw.a : ℝ) : ℂ) ^ gw.n2p *
              ((M - 2 / gw.a : ℝ) : ℂ) ^ gw.n2m) * (r_M : ℂ)) := by ring
        _ = _ := by rw [hsgn_cancel, one_mul, ← pow_add]; simp [n2]
    have hMpos : 0 < M ^ gw.n0 * (M - 2 / gw.a) ^ gw.n2 * r_M :=
      mul_pos (mul_pos (pow_pos hM0 _) (pow_pos hM2a _)) hr_M
    rw [hdet_m_pos.1, hdet_M', ← Complex.ofReal_div, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, div_pos hdet_m_pos.2 hMpos⟩

end GWData

/-- **Non-vacuity witness for `GWData` (balanced `N = 2`, `trace G = 0`, odd index `ν₀ = 1`):**
`G = diag(1, -1)` and `D = diag(0, 2 / a)` satisfy all `GWData 2` axioms with `trace G = 0`,
`nu0 = 1`, `nu2 = -1`, demonstrating that balanced even-dimensional GW spaces admit odd indices. -/
def gwWitness_balanced_index_one {a : ℝ} (ha : 0 < a) : GWData 2 where
  a := a
  ha := ha
  G := !![1, 0; 0, -1]
  D := !![0, 0; 0, ((2 / a : ℝ) : ℂ)]
  hG_herm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  hG_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  hGD_herm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  hGW := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp
    field_simp [haC]; ring

theorem gwWitness_balanced_index_one_props {a : ℝ} (ha : 0 < a) :
    let gw := gwWitness_balanced_index_one ha
    Matrix.trace gw.G = 0 ∧ gw.nu0 = 1 ∧ gw.nu2 = -1 := by
  intro gw
  have htr : Matrix.trace gw.G = 0 := by
    simp [gw, gwWitness_balanced_index_one, Matrix.trace, Fin.sum_univ_two]
  have htrGD : ((gw.a / 2 : ℝ) : ℂ) * Matrix.trace (gw.G * gw.D) = -1 := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    simp only [gw, gwWitness_balanced_index_one, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add, neg_mul, one_mul]
    push_cast; field_simp [haC]
  have hnu2 : gw.nu2 = -1 := by
    have h := gw.trace_identities.2.2.1
    rw [htrGD] at h
    exact_mod_cast h.symm
  have hnu0 : gw.nu0 = 1 := by
    have h := (gw.trace_identities.2.2.2.2 htr).1
    omega
  exact ⟨htr, hnu0, hnu2⟩

/-- **Non-vacuity witness for `GWData 2` with off-diagonal `D`:**
for `a > 0`, `G = diag(1, -1)` and `D = (1/a) !![1, -1; 1, 1]` satisfy all `GWData 2` fields. -/
def gwWitness_nonreal_block {a : ℝ} (ha : 0 < a) : GWData 2 where
  a := a
  ha := ha
  G := !![1, 0; 0, -1]
  D := ((1 / a : ℝ) : ℂ) • !![1, -1; 1, 1]
  hG_herm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  hG_sq := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  hGD_herm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  hGW := by
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [haC]

end GinspargWilson

/-! ## Section 3: Sum-First Reference Angle & Volume-First Sensitivity -/

section ReferenceAnglesAndLimits

/-- Effective phase angle `effAngle σ θbar := θbar + signShift σ` combining a physical angle
`θbar` with the per-unit-index determinant sign `σ : ℤˣ` (`σ = 1` gives `+0`, `σ = -1` gives `+π`). -/
def effAngle (σ : ℤˣ) (θbar : ℝ) : ℝ := θbar + signShift σ

/-- Signed twist per unit topological charge: `signedTwist σ α θ := signC σ * exp(i (α + θ))`.
When `σ = -1`, this coincides identically with `T001_102.twist α θ`.
When `σ = 1`, this coincides identically with `T001_102.twist α (θ + π)`. -/
def signedTwist (σ : ℤˣ) (α θ : ℝ) : ℂ :=
  signC σ * Complex.exp (Complex.I * ((α : ℂ) + θ))

lemma signedTwist_eq_T001_102_twist (σ : ℤˣ) (α θ : ℝ) :
    signedTwist σ α θ = T001_102.twist α (θ + signShift (-σ)) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [signedTwist, T001_102.twist, signC, signShift, Units.val_one, Int.cast_one, one_mul,
      show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, Complex.ofReal_add]
    rw [show Complex.I * ((α : ℂ) + ((θ : ℂ) + Real.pi)) =
        Complex.I * ((α : ℂ) + θ) + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  · simp [signedTwist, T001_102.twist, signC, signShift]

lemma signedTwist_eq_phaseExp (σ : ℤˣ) (α θ : ℝ) :
    signedTwist σ α θ = phaseExp (effAngle σ (α + θ)) := by
  unfold signedTwist effAngle phaseExp
  rw [← exp_I_mul_signShift, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Signed fixed-sector partition-function summand (`(σ * y * V)^{n + n̄} e^{i(n - n̄)(α + θ)} / (n! n̄!)`). -/
def signedZTerm (σ : ℤˣ) (y V : ℂ) (α θ : ℝ) (p : ℕ × ℕ) : ℂ :=
  1 / ((p.2.factorial : ℂ) * (p.1.factorial : ℂ)) * V ^ (p.1 + p.2) * y ^ (p.1 + p.2) *
    signC σ ^ (p.1 + p.2) * Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ))

/-- Closed form of the signed fixed-sector partition function `σ^d e^{id(α+θ)} I_d(2 y V)`. -/
def signedSectorZ (σ : ℤˣ) (y V : ℂ) (α θ : ℝ) (d : ℤ) : ℂ :=
  signedTwist σ α θ ^ d * besselIC d (2 * (y * V))

lemma signedZTerm_eq_T001_102 (σ : ℤˣ) (y V : ℂ) (α θ : ℝ) (p : ℕ × ℕ) :
    signedZTerm σ y V α θ p = T001_102.zTerm y V α (θ + signShift (-σ)) p := by
  unfold signedZTerm T001_102.zTerm
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [signC, signShift, Units.val_one, Int.cast_one, one_pow,
      show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, Complex.ofReal_add]
    have hexp : Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + ((θ : ℂ) + Real.pi))) =
        (-1 : ℂ) ^ (p.1 + p.2) * Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ)) := by
      have harg : Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + ((θ : ℂ) + Real.pi)) =
          (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * (Real.pi * Complex.I) +
            Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
      have hpow : (-1 : ℂ) ^ ((p.1 : ℤ) - p.2) = (-1 : ℂ) ^ (p.1 + p.2) := by
        have h1 := (signC_pow_eq_zpow_sub (-1) p.2 p.1).symm
        rw [add_comm] at h1
        simpa [signC] using h1
      rw [hpow]
    rw [hexp]
    have hneg2 : (-1 : ℂ) ^ (p.1 + p.2) * (-1 : ℂ) ^ (p.1 + p.2) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination -(1 / ((p.2.factorial : ℂ) * (p.1.factorial : ℂ)) * V ^ (p.1 + p.2) *
      y ^ (p.1 + p.2) * Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ))) * hneg2
  · simp [signC, signShift]

lemma signedSectorZ_eq_T001_102 (σ : ℤˣ) (y V : ℂ) (α θ : ℝ) (d : ℤ) :
    signedSectorZ σ y V α θ d = T001_102.sectorZ y V α (θ + signShift (-σ)) d := by
  simp only [signedSectorZ, T001_102.sectorZ, signedTwist_eq_T001_102_twist]

/-- **Multi-flavour / general-sign fixed-sector Bessel resummation (`Ai:2020ptm#EQ-06`,
`Ai:2024cnp#EQ-06`):** for ANY complex `y, V`, any sign `σ : ℤˣ` (e.g. `σ = 1` for a same-sign
regulator, or `σ = (-1)^nf` for an opposite-sign regulator), and any integer charge `d : ℤ`:
$$\sum_{n - \bar n = d} \frac{(\sigma y V)^{n + \bar n}}{n!\,\bar n!} e^{i d (\alpha + \theta)}
  = \sigma^d e^{i d (\alpha + \theta)} I_d(2 y V).$$ -/
theorem hasSum_signedSectorZ (σ : ℤˣ) (y V : ℂ) (α θ : ℝ) (d : ℤ) :
    HasSum (fun k : ℕ => signedZTerm σ y V α θ (T001_92.instantonPair d k))
      (signedSectorZ σ y V α θ d) := by
  simp_rw [signedZTerm_eq_T001_102, signedSectorZ_eq_T001_102]
  exact T001_102.hasSum_sectorZ y V α (θ + signShift (-σ)) d

/-- **Sum-first reference angle classification (`Ai:2020ptm#DEF-03`):**
for `κ > 0`, `Ω > 0`, per-unit-index sign `σ : ℤˣ`, and physical angle `θbar : ℝ`, setting
`φ = effAngle σ θbar`:
1. `partition (κ * Ω) φ = exp(2 κ Ω σ cos θbar)` and
   `susceptibility κ Ω φ = 2 κ σ cos θbar - 4 κ^2 Ω sin^2 θbar`, with connected variance
   `susceptibility - mean^2 / Ω = 2 κ σ cos θbar`;
2. the following four conditions are equivalent:
   - (a) `phaseExp φ = 1` (all sector weights are real and positive),
   - (b) `partition (κ * Ω) φ = Real.exp (2 * κ * Ω)` (sum-first global maximum of `Z`),
   - (c) `susceptibility κ Ω φ = 2 * (κ : ℂ) ∧ mean (κ * Ω) φ = 0`,
   - (d) `∃ k : ℤ, θbar = signShift σ + 2 * k * Real.pi`! -/
theorem sumFirst_reference_angle_iff {κ Ω : ℝ} (hκ : 0 < κ) (hΩ : 0 < Ω)
    (σ : ℤˣ) (θbar : ℝ) :
    let φ := effAngle σ θbar
    (T001_103.partition (κ * Ω) φ = Real.exp (2 * κ * Ω * signR σ * Real.cos θbar)) ∧
    (T001_103.susceptibility κ Ω φ =
      ((2 * κ * signR σ * Real.cos θbar - 4 * κ ^ 2 * Ω * (Real.sin θbar) ^ 2 : ℝ) : ℂ)) ∧
    (T001_103.susceptibility κ Ω φ - (T001_103.mean (κ * Ω) φ) ^ 2 / (Ω : ℂ) =
      ((2 * κ * signR σ * Real.cos θbar : ℝ) : ℂ)) ∧
    (phaseExp φ = 1 ↔ T001_103.partition (κ * Ω) φ = Real.exp (2 * κ * Ω)) ∧
    (phaseExp φ = 1 ↔
      T001_103.susceptibility κ Ω φ = 2 * (κ : ℂ) ∧ T001_103.mean (κ * Ω) φ = 0) ∧
    (phaseExp φ = 1 ↔ ∃ k : ℤ, θbar = signShift σ + 2 * (k : ℝ) * Real.pi) := by
  intro φ
  have hcos : Real.cos φ = signR σ * Real.cos θbar := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [φ, effAngle, signShift, signR]
    · simp only [φ, effAngle, signShift, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte,
        Real.cos_add_pi, signR, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul]
  have hsin : Real.sin φ = signR σ * Real.sin θbar := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp [φ, effAngle, signShift, signR]
    · simp only [φ, effAngle, signShift, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte,
        Real.sin_add_pi, signR, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_mul, one_mul]
  have hsin_sq : (Real.sin φ) ^ 2 = (Real.sin θbar) ^ 2 := by
    rw [hsin, mul_pow]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [signR]
  have hpart : T001_103.partition (κ * Ω) φ = Real.exp (2 * κ * Ω * signR σ * Real.cos θbar) := by
    unfold T001_103.partition; rw [hcos]; congr 1; ring
  have hsusc : T001_103.susceptibility κ Ω φ =
      ((2 * κ * signR σ * Real.cos θbar - 4 * κ ^ 2 * Ω * (Real.sin θbar) ^ 2 : ℝ) : ℂ) := by
    rw [T001_103.phased_moment κ φ hΩ, hcos, hsin_sq]; congr 1; ring
  have hconn : T001_103.susceptibility κ Ω φ - (T001_103.mean (κ * Ω) φ) ^ 2 / (Ω : ℂ) =
      ((2 * κ * signR σ * Real.cos θbar : ℝ) : ℂ) := by
    have h := T001_103.connected_moment κ φ hΩ
    rw [h.1, h.2, hcos]; congr 1; ring
  have hph_iff_cos : phaseExp φ = 1 ↔ Real.cos φ = 1 := by
    unfold phaseExp
    rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, Complex.ext_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    constructor
    · exact And.left
    · intro hc
      have hsq : Real.sin φ ^ 2 = 0 := by
        have := Real.sin_sq_add_cos_sq φ; rw [hc] at this; linarith
      exact ⟨hc, sq_eq_zero_iff.mp hsq⟩
  have hiff1 : phaseExp φ = 1 ↔ T001_103.partition (κ * Ω) φ = Real.exp (2 * κ * Ω) := by
    rw [hph_iff_cos]
    unfold T001_103.partition
    rw [Real.exp_eq_exp]
    have h2kΩ : 2 * (κ * Ω) ≠ 0 := by positivity
    constructor
    · intro hc; rw [hc, mul_one]; ring
    · intro heq
      have : 2 * (κ * Ω) * Real.cos φ = 2 * (κ * Ω) * 1 := by linarith
      exact mul_left_cancel₀ h2kΩ this
  have hiff2 : phaseExp φ = 1 ↔
      T001_103.susceptibility κ Ω φ = 2 * (κ : ℂ) ∧ T001_103.mean (κ * Ω) φ = 0 := by
    rw [hph_iff_cos]
    have hmean_val : T001_103.mean (κ * Ω) φ = ((2 * (κ * Ω) * Real.sin φ : ℝ) : ℂ) * Complex.I := by
      have hz : (T001_103.partition (κ * Ω) φ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      rw [T001_103.mean, (T001_103.full_first _ _).tsum_eq, (T001_103.full_sum _ _).tsum_eq,
        mul_div_cancel_right₀ _ hz]
    constructor
    · intro hc
      have hs0 : Real.sin φ = 0 := by
        have := Real.sin_sq_add_cos_sq φ; rw [hc] at this; nlinarith
      refine ⟨?_, ?_⟩
      · rw [T001_103.phased_moment κ φ hΩ, hc, hs0]; push_cast; ring
      · rw [hmean_val, hs0]; simp
    · rintro ⟨hs_eq, hm_eq⟩
      rw [hmean_val] at hm_eq
      have hsin0 : Real.sin φ = 0 := by
        have h1 : ((2 * (κ * Ω) * Real.sin φ : ℝ) : ℂ) = 0 :=
          (mul_eq_zero.mp hm_eq).resolve_right Complex.I_ne_zero
        have h2 : 2 * (κ * Ω) * Real.sin φ = 0 := Complex.ofReal_eq_zero.mp h1
        exact (mul_eq_zero.mp h2).resolve_left (by positivity)
      rw [T001_103.phased_moment κ φ hΩ, hsin0] at hs_eq
      have hreal : 2 * κ * Real.cos φ - 4 * κ ^ 2 * Ω * 0 ^ 2 = 2 * κ := by
        exact_mod_cast hs_eq
      nlinarith
  have hiff3 : phaseExp φ = 1 ↔ ∃ k : ℤ, θbar = signShift σ + 2 * (k : ℝ) * Real.pi := by
    rw [phaseExp_eq_one_iff]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [φ, effAngle, signShift, ↓reduceIte, add_zero, zero_add]
      constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩
    · simp only [φ, effAngle, signShift, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte]
      constructor
      · rintro ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; push_cast; linarith
      · rintro ⟨k, hk⟩; refine ⟨k + 1, ?_⟩; push_cast; linarith
  exact ⟨hpart, hsusc, hconn, hiff1, hiff2, hiff3⟩

/-- **Direct contrast between same-sign regulator (`σ = 1`) and printed/opposite-sign convention
(`σ = (-1)^nf`) for odd `nf` at `θbar = 0` and `θbar = π`:**
for `κ > 0`, `Ω > 0`, and odd `nf : ℕ`:
- With `σ = 1` (same-sign regulator): `susceptibility = +2κ` at `θbar = 0` and `-2κ` at
  `θbar = π`.
- With `σ_printed = (-1)^nf` (printed convention, where `T001_103.theta0 nf = π`): the two values
  **swap** — `susceptibility = -2κ` at `θbar = 0` and `+2κ` at `θbar = π` (with `Z = exp(±2κΩ)`
  following from `sumFirst_reference_angle_iff`). -/
theorem sumFirst_same_sign_vs_printed_contrast {κ Ω : ℝ} (hκ : 0 < κ) (hΩ : 0 < Ω)
    {nf : ℕ} (hnf : Odd nf) :
    let σ_printed : ℤˣ := (-1 : ℤˣ) ^ nf
    T001_103.theta0 nf = Real.pi ∧
    T001_103.susceptibility κ Ω (effAngle 1 0) = 2 * (κ : ℂ) ∧
    T001_103.susceptibility κ Ω (effAngle 1 Real.pi) = -(2 * (κ : ℂ)) ∧
    T001_103.susceptibility κ Ω (effAngle σ_printed 0) = -(2 * (κ : ℂ)) ∧
    T001_103.susceptibility κ Ω (effAngle σ_printed Real.pi) = 2 * (κ : ℂ) := by
  intro σ_printed
  have hσ : σ_printed = -1 := by
    dsimp only [σ_printed]
    obtain ⟨k, hk⟩ := hnf
    rw [hk, pow_succ, pow_mul]
    simp
  have hθ0 : T001_103.theta0 nf = Real.pi := by
    unfold T001_103.theta0
    rw [hnf.neg_one_pow]
    ring
  have h1 := (sumFirst_reference_angle_iff hκ hΩ 1 0).2.1
  have h2 := (sumFirst_reference_angle_iff hκ hΩ 1 Real.pi).2.1
  have h3 := (sumFirst_reference_angle_iff hκ hΩ σ_printed 0).2.1
  have h4 := (sumFirst_reference_angle_iff hκ hΩ σ_printed Real.pi).2.1
  refine ⟨hθ0, ?_, ?_, ?_, ?_⟩
  · rw [h1]; simp [signR]
  · rw [h2]; simp [signR]
  · rw [h3, hσ]; simp [signR]
  · rw [h4, hσ]; simp [signR]

/-! ### Volume-First Correlator Invariance vs. Sign Dependence (`T001_102` Bridge) -/

section SignedCorrelator

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Signed correlator summand (`σ^{n + n̄}` in place of `(-1)^{n + n̄}` in `T001_102.corrTerm`). -/
def signedCorrTerm (σ : ℤˣ) (g5 : R) (h S y V : ℂ) (m α θ : ℝ) (p : ℕ × ℕ) : R :=
  (1 / ((p.2.factorial : ℂ) * (p.1.factorial : ℂ)) * y ^ (p.1 + p.2) * signC σ ^ (p.1 + p.2) *
      Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ))) •
    ((h * V ^ (p.1 + p.2 - 1)) •
        T001_102.chi g5 (p.2 / (m * Complex.exp (-(Complex.I * α))))
          (p.1 / (m * Complex.exp (Complex.I * α)))
      + (S * V ^ (p.1 + p.2)) • (1 : R))

/-- Closed form of the signed fixed-sector correlator. -/
def signedSectorCorr (σ : ℤˣ) (g5 : R) (h S y V : ℂ) (m α θ : ℝ) (d : ℤ) : R :=
  signedTwist σ α θ ^ d •
    ((h / m * y) • T001_102.chi g5 (Complex.exp (Complex.I * α) * besselIC (d + 1) (2 * (y * V)))
        (Complex.exp (-(Complex.I * α)) * besselIC (d - 1) (2 * (y * V)))
      + (S * besselIC d (2 * (y * V))) • (1 : R))

/-- Signed cutoff partition function `∑_{|d| ≤ N} signedSectorZ σ y V α θ d`. -/
def signedTruncZ (σ : ℤˣ) (N : ℕ) (y V : ℂ) (α θ : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), signedSectorZ σ y V α θ d

/-- Signed cutoff-normalized correlator. If `signedTruncZ = 0`, totalized inversion gives zero.
At a regular cutoff, `volumeFirst_regularLimit_indep_sign` gives eventual nonvanishing
on the Euclidean and tilted rays. -/
def signedNormCorr (σ : ℤˣ) (g5 : R) (N : ℕ) (h S y V : ℂ) (m α θ : ℝ) : R :=
  (signedTruncZ σ N y V α θ)⁻¹ •
    ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), signedSectorCorr σ g5 h S y V m α θ d

/-- Volume-first expression at cutoff `N`, obtained from `T001_102.volumeLimit`
by shifting the angle by `signShift (-σ)`. -/
def signedVolumeLimit (σ : ℤˣ) (g5 : R) (h S y : ℂ) (m α θ : ℝ) (N : ℕ) : R :=
  T001_102.volumeLimit g5 h S y m α (θ + signShift (-σ)) N

/-- The signed sum-first value is `S • 1 + (signC σ * (h / m * y)) • chiralPhase g5 (-θ)`.
For arbitrary `g5`, the phase is `exp(-iθ) • projL g5 + exp(iθ) • projR g5`.
For a complex matrix with `g5 * g5 = 1`, this phase equals the matrix exponential
`exp(iθ g5)`. -/
def signedSumFirstValue (σ : ℤˣ) (g5 : R) (h S y : ℂ) (m θ : ℝ) : R :=
  T001_102.sumFirstValue g5 h S y m (θ + signShift (-σ))

lemma signedCorrTerm_eq_T001_102 (σ : ℤˣ) (g5 : R) (h S y V : ℂ) (m α θ : ℝ) (p : ℕ × ℕ) :
    signedCorrTerm σ g5 h S y V m α θ p =
      T001_102.corrTerm g5 h S y V m α (θ + signShift (-σ)) p := by
  unfold signedCorrTerm T001_102.corrTerm
  congr 1
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [signC, signShift, Units.val_one, Int.cast_one, one_pow,
      show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, Complex.ofReal_add]
    have hexp : Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + ((θ : ℂ) + Real.pi))) =
        (-1 : ℂ) ^ (p.1 + p.2) * Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ)) := by
      have harg : Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + ((θ : ℂ) + Real.pi)) =
          (((p.1 : ℤ) - p.2 : ℤ) : ℂ) * (Real.pi * Complex.I) +
            Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
      have hpow : (-1 : ℂ) ^ ((p.1 : ℤ) - p.2) = (-1 : ℂ) ^ (p.1 + p.2) := by
        have h1 := (signC_pow_eq_zpow_sub (-1) p.2 p.1).symm
        rw [add_comm] at h1
        simpa [signC] using h1
      rw [hpow]
    rw [hexp]
    have hneg2 : (-1 : ℂ) ^ (p.1 + p.2) * (-1 : ℂ) ^ (p.1 + p.2) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination -(1 / ((p.2.factorial : ℂ) * (p.1.factorial : ℂ)) * y ^ (p.1 + p.2) *
      Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ))) * hneg2
  · simp [signC, signShift]

lemma signedSectorCorr_eq_T001_102 (σ : ℤˣ) (g5 : R) (h S y V : ℂ) (m α θ : ℝ) (d : ℤ) :
    signedSectorCorr σ g5 h S y V m α θ d =
      T001_102.sectorCorr g5 h S y V m α (θ + signShift (-σ)) d := by
  simp only [signedSectorCorr, T001_102.sectorCorr, signedTwist_eq_T001_102_twist]

lemma signedTruncZ_eq_T001_102 (σ : ℤˣ) (N : ℕ) (y V : ℂ) (α θ : ℝ) :
    signedTruncZ σ N y V α θ = T001_102.truncZ N y V α (θ + signShift (-σ)) := by
  simp only [signedTruncZ, T001_102.truncZ, signedSectorZ_eq_T001_102]

lemma signedNormCorr_eq_T001_102 (σ : ℤˣ) (g5 : R) (N : ℕ) (h S y V : ℂ) (m α θ : ℝ) :
    signedNormCorr σ g5 N h S y V m α θ =
      T001_102.normCorr g5 N h S y V m α (θ + signShift (-σ)) := by
  simp only [signedNormCorr, T001_102.normCorr, signedTruncZ_eq_T001_102,
    signedSectorCorr_eq_T001_102]

/-- **Signed fixed-sector correlator resummation (`Ai:2020ptm#EQ-02`):**
for ANY sign `σ : ℤˣ`, `V ≠ 0`, `m ≠ 0`, the relative `+` sign between the zero-mode and free
terms inside the bracket is IDENTICAL for `σ = +1` and `σ = -1` (since `σ * σ^{d ± 1} = σ^d`). -/
theorem hasSum_signedSectorCorr [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (σ : ℤˣ) (g5 : R) (h S y : ℂ) {V : ℂ} (hV : V ≠ 0) {m : ℝ} (hm : m ≠ 0)
    (α θ : ℝ) (d : ℤ) :
    HasSum (fun k : ℕ => signedCorrTerm σ g5 h S y V m α θ (T001_92.instantonPair d k))
      (signedSectorCorr σ g5 h S y V m α θ d) := by
  simp_rw [signedCorrTerm_eq_T001_102, signedSectorCorr_eq_T001_102]
  exact T001_102.hasSum_sectorCorr g5 h S y hV hm α (θ + signShift (-σ)) d

/-- At fixed cutoff `N` with `dirichletSum N (signedTwist σ α θ) ≠ 0`, the denominator is
eventually nonzero and the normalized correlator tends to `regularLimit g5 h S y m α`.
This holds on the Euclidean ray `y = κ > 0` and the tilted ray `y = iκ`,
`V = x exp(-iε)` with `κ > 0` and `0 < ε < π` as `x → ∞` (`Ai:2020ptm#EQ-02`).

The limit is `S • 1 + (h / m * y) • chiralPhase g5 α`, independent of `σ` and `θ`.
For arbitrary `g5`, the phase is `exp(iα) • projL g5 + exp(-iα) • projR g5`.
For a complex matrix with `g5 * g5 = 1`, this phase equals `exp(-iα g5)`.
At `m = 0` totalized division gives the limit `S • 1`. The sector series identification
in `hasSum_signedSectorCorr` requires `V ≠ 0` and `m ≠ 0`. -/
theorem volumeFirst_regularLimit_indep_sign [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousSMul ℂ R] (σ : ℤˣ) (g5 : R) (N : ℕ) (h S : ℂ) (m α θ : ℝ)
    (hreg : T001_97.dirichletSum N (signedTwist σ α θ) ≠ 0) :
    (∀ {κ : ℝ}, 0 < κ →
      (∀ᶠ x : ℝ in atTop, signedTruncZ σ N κ x α θ ≠ 0) ∧
      Tendsto (fun x : ℝ => signedNormCorr σ g5 N h S κ x m α θ) atTop
        (𝓝 (T001_102.regularLimit g5 h S κ m α))) ∧
    (∀ {κ ε : ℝ}, 0 < κ → 0 < ε → ε < Real.pi →
      (∀ᶠ x : ℝ in atTop,
        signedTruncZ σ N (Complex.I * κ) (x * Complex.exp (-(Complex.I * ε))) α θ ≠ 0) ∧
      Tendsto (fun x : ℝ =>
          signedNormCorr σ g5 N h S (Complex.I * κ) (x * Complex.exp (-(Complex.I * ε))) m α θ)
        atTop (𝓝 (T001_102.regularLimit g5 h S (Complex.I * κ) m α))) := by
  have hreg' : T001_97.dirichletSum N (T001_102.twist α (θ + signShift (-σ))) ≠ 0 := by
    rwa [← signedTwist_eq_T001_102_twist]
  refine ⟨fun hκ => ?_, fun hκ hε hεπ => ?_⟩
  · have ht := T001_102.tendsto_normCorr_euclidean g5 N h S m α (θ + signShift (-σ)) hκ
    rw [T001_102.volumeLimit_of_regular _ _ _ _ _ _ _ hreg'] at ht
    simpa only [signedTruncZ_eq_T001_102, signedNormCorr_eq_T001_102] using ht
  · have ht := T001_102.tendsto_normCorr_minkowski g5 N h S m α (θ + signShift (-σ)) hκ hε hεπ
    rw [T001_102.volumeLimit_of_regular _ _ _ _ _ _ _ hreg'] at ht
    simpa only [signedTruncZ_eq_T001_102, signedNormCorr_eq_T001_102] using ht

/-- **Sum-first correlator formula and order-agreement angle DEPEND on `σ`:**
1. `signedSumFirstValue σ g5 h S y m θ = S • 1 + (signC σ * (h / m * y)) • chiralPhase g5 (-θ)`
   (the zero-mode term flips sign between `σ = -1` and `σ = +1`!).
2. In a nontrivial algebra with `g5^2 = 1` and `h, y, m ≠ 0`, `signedSumFirstValue σ` agrees with
   the volume-first `regularLimit` iff `exp(i (α + θ)) = signC σ` (i.e. precisely at the sum-first
   energy-minimizing reference angle `α + θ ≡ signShift σ (mod 2π)`!). -/
theorem sumFirstValue_and_orders_agree_signed [Nontrivial R] {g5 : R} (hg : g5 * g5 = 1)
    {h y : ℂ} (hh : h ≠ 0) (hy : y ≠ 0) (S : ℂ) {m : ℝ} (hm : m ≠ 0) (σ : ℤˣ) (α θ : ℝ) :
    signedSumFirstValue σ g5 h S y m θ =
      S • (1 : R) + (signC σ * (h / m * y)) • T001_102.chiralPhase g5 (-θ) ∧
    (signedSumFirstValue σ g5 h S y m θ = T001_102.regularLimit g5 h S y m α ↔
      Complex.exp (Complex.I * ((α : ℂ) + θ)) = signC σ) := by
  refine ⟨?_, ?_⟩
  · unfold signedSumFirstValue T001_102.sumFirstValue
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [signShift, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, signC, Units.val_one,
        Int.cast_one, one_mul]
      have hcp : T001_102.chiralPhase g5 (-(θ + Real.pi)) = -T001_102.chiralPhase g5 (-θ) := by
        unfold T001_102.chiralPhase T001_102.chi
        have h1 : Complex.exp (Complex.I * ((-(θ + Real.pi) : ℝ) : ℂ)) =
            -Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
          rw [show Complex.I * ((-(θ + Real.pi) : ℝ) : ℂ) =
              Complex.I * ((-θ : ℝ) : ℂ) - Real.pi * Complex.I by push_cast; ring,
            Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
        have h2 : Complex.exp (-(Complex.I * ((-(θ + Real.pi) : ℝ) : ℂ))) =
            -Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ))) := by
          rw [show -(Complex.I * ((-(θ + Real.pi) : ℝ) : ℂ)) =
              -(Complex.I * ((-θ : ℝ) : ℂ)) + Real.pi * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_pi_mul_I]; ring
        rw [h1, h2, neg_smul, neg_smul, ← neg_add]
      rw [hcp, smul_neg, sub_neg_eq_add]
    · simp [signShift, signC, sub_eq_add_neg, neg_smul]
  · unfold signedSumFirstValue
    rw [T001_102.orders_agree_iff hg hh hy S hm α (θ + signShift (-σ))]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [signShift, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, signC, Units.val_one,
        Int.cast_one, Complex.ofReal_add]
      rw [show Complex.I * ((α : ℂ) + ((θ : ℂ) + Real.pi)) =
          Complex.I * ((α : ℂ) + θ) + Real.pi * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, neg_eq_iff_eq_neg, neg_neg]
    · simp [signShift, signC]

/-- **Outer `N → ∞` convergence criterion DEPENDS on `σ`:**
in a nontrivial Hausdorff algebra with `g5^2 = 1` and `h, y, m ≠ 0`, the outer `N → ∞` limit of
`signedVolumeLimit σ` exists iff no cutoff `N` hits a zero of `dirichletSum N (signedTwist σ α θ)`. -/
theorem outer_limit_exists_signed_iff [Nontrivial R] [TopologicalSpace R] [T2Space R]
    {g5 : R} (hg : g5 * g5 = 1) {h y : ℂ} (hh : h ≠ 0) (hy : y ≠ 0) (S : ℂ)
    {m : ℝ} (hm : m ≠ 0) (σ : ℤˣ) (α θ : ℝ) :
    (∃ L : R, Tendsto (signedVolumeLimit σ g5 h S y m α θ) atTop (𝓝 L)) ↔
      ∀ N : ℕ, T001_97.dirichletSum N (signedTwist σ α θ) ≠ 0 := by
  unfold signedVolumeLimit
  rw [T001_102.outer_limit_exists_iff hg hh hy S hm α (θ + signShift (-σ))]
  simp only [signedTwist_eq_T001_102_twist]

end SignedCorrelator

/-- **Volume-first sharp-cutoff exceptional/oscillation angle sets for `σ = +1` and `σ = -1` are
COMPLETELY DISJOINT (shifted by `π`):**
1. No angle `φ = α + θ` is exceptional for BOTH `σ = +1` and `σ = -1`.
2. `φ = 2 π / 3` has some cutoff `N : ℕ` with `dirichletSum N (signedTwist 1 (2π/3) 0) = 0`
   (`N = 1` in the proof) and is nonzero for EVERY `N` when `σ = -1`.
3. `φ = π / 3` has some cutoff `N : ℕ` with `dirichletSum N (signedTwist (-1) (π/3) 0) = 0`
   (`N = 1` in the proof) and is nonzero for EVERY `N` when `σ = +1`. -/
theorem exceptional_angles_disjoint :
    (∀ φ : ℝ, ¬((∃ N : ℕ, T001_97.dirichletSum N (signedTwist 1 φ 0) = 0) ∧
                (∃ N : ℕ, T001_97.dirichletSum N (signedTwist (-1) φ 0) = 0))) ∧
    ((∃ N : ℕ, T001_97.dirichletSum N (signedTwist 1 (2 * Real.pi / 3) 0) = 0) ∧
     (∀ N : ℕ, T001_97.dirichletSum N (signedTwist (-1) (2 * Real.pi / 3) 0) ≠ 0)) ∧
    ((∃ N : ℕ, T001_97.dirichletSum N (signedTwist (-1) (Real.pi / 3) 0) = 0) ∧
     (∀ N : ℕ, T001_97.dirichletSum N (signedTwist 1 (Real.pi / 3) 0) ≠ 0)) := by
  have hdisj : ∀ φ : ℝ, ¬((∃ N : ℕ, T001_97.dirichletSum N (signedTwist 1 φ 0) = 0) ∧
      (∃ N : ℕ, T001_97.dirichletSum N (signedTwist (-1) φ 0) = 0)) := by
    intro φ ⟨hpos, hneg⟩
    rw [show (∃ N : ℕ, T001_97.dirichletSum N (signedTwist 1 φ 0) = 0) ↔
        ∃ N : ℕ, T001_97.dirichletSum N (T001_102.twist φ Real.pi) = 0 by
      simp [signedTwist_eq_T001_102_twist, signShift]] at hpos
    rw [show (∃ N : ℕ, T001_97.dirichletSum N (signedTwist (-1) φ 0) = 0) ↔
        ∃ N : ℕ, T001_97.dirichletSum N (T001_102.twist φ 0) = 0 by
      simp [signedTwist_eq_T001_102_twist, signShift]] at hneg
    obtain ⟨p₁, r₁, hp₁, hr₁, _, hφ₁⟩ := (T001_102.exists_exceptional_iff φ Real.pi).mp hpos
    obtain ⟨p₂, r₂, hp₂, hr₂, _, hφ₂⟩ := (T001_102.exists_exceptional_iff φ 0).mp hneg
    have hr₁_pos : (0 : ℝ) < r₁ := by
      have : 0 < r₁ := by rcases hr₁ with ⟨k, rfl⟩; omega
      exact_mod_cast this
    have hr₂_pos : (0 : ℝ) < r₂ := by
      have : 0 < r₂ := by rcases hr₂ with ⟨k, rfl⟩; omega
      exact_mod_cast this
    have hrelR : (p₂ : ℝ) * r₁ + (r₁ : ℝ) * r₂ = (p₁ : ℝ) * r₂ := by
      have h1 : φ = Real.pi * p₂ / r₂ := by simpa using hφ₂
      rw [h1] at hφ₁
      have h2 : Real.pi * ((p₂ : ℝ) / r₂ + 1) = Real.pi * ((p₁ : ℝ) / r₁) := by
        calc Real.pi * ((p₂ : ℝ) / r₂ + 1) = Real.pi * p₂ / r₂ + Real.pi := by ring
          _ = Real.pi * p₁ / r₁ := hφ₁
          _ = Real.pi * ((p₁ : ℝ) / r₁) := by ring
      have h3 := mul_left_cancel₀ Real.pi_ne_zero h2
      field_simp [hr₁_pos.ne', hr₂_pos.ne'] at h3
      linarith
    have hrelZ : p₂ * (r₁ : ℤ) + (r₁ : ℤ) * r₂ = p₁ * (r₂ : ℤ) := by exact_mod_cast hrelR
    have hodd_cast : ∀ {n : ℕ}, Odd n → Odd (n : ℤ) := fun ⟨k, hk⟩ => ⟨k, by exact_mod_cast hk⟩
    have hodd_l1 : Odd (p₂ * (r₁ : ℤ)) := hp₂.mul (hodd_cast hr₁)
    have hodd_l2 : Odd ((r₁ : ℤ) * (r₂ : ℤ)) := (hodd_cast hr₁).mul (hodd_cast hr₂)
    have heven_lhs : Even (p₂ * (r₁ : ℤ) + (r₁ : ℤ) * r₂) := hodd_l1.add_odd hodd_l2
    have hodd_rhs : Odd (p₁ * (r₂ : ℤ)) := hp₁.mul (hodd_cast hr₂)
    rw [hrelZ] at heven_lhs
    exact (Int.not_even_iff_odd.mpr hodd_rhs) heven_lhs
  have h2pi3_pos : ∃ N : ℕ, T001_97.dirichletSum N (signedTwist 1 (2 * Real.pi / 3) 0) = 0 := by
    simp only [signedTwist_eq_T001_102_twist, signShift, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte,
      zero_add]
    rw [T001_102.exists_exceptional_iff]
    exact ⟨5, 3, ⟨2, rfl⟩, ⟨1, rfl⟩, by decide, by ring⟩
  have hpi3_neg : ∃ N : ℕ, T001_97.dirichletSum N (signedTwist (-1) (Real.pi / 3) 0) = 0 := by
    simp only [signedTwist_eq_T001_102_twist, signShift, neg_neg, ↓reduceIte, add_zero]
    rw [T001_102.exists_exceptional_iff]
    exact ⟨1, 3, ⟨0, rfl⟩, ⟨1, rfl⟩, by decide, by ring⟩
  refine ⟨hdisj, ⟨h2pi3_pos, fun N hN => hdisj _ ⟨h2pi3_pos, ⟨N, hN⟩⟩⟩,
    ⟨hpi3_neg, fun N hN => hdisj _ ⟨⟨N, hN⟩, hpi3_neg⟩⟩⟩

/-- **Fixed-sector neighbor ratio DEPENDS directly on `σ`:**
for `κ > 0` and every fixed integer charge `d : ℤ`, as `Ω → ∞`,
`signedSectorZ σ κ Ω α θ (d + 1) / signedSectorZ σ κ Ω α θ d → signC σ * exp(i (α + θ))`. -/
theorem fixed_sector_neighbor_ratio_tendsto {κ : ℝ} (hκ : 0 < κ) (σ : ℤˣ) (α θ : ℝ) (d : ℤ) :
    Tendsto (fun Ω : ℝ =>
        signedSectorZ σ κ Ω α θ (d + 1) / signedSectorZ σ κ Ω α θ d) atTop
      (𝓝 (signedTwist σ α θ)) := by
  have hnorm_d := (normalized_asymptotic.tendsto_one d).comp (scale_tendsto hκ)
  have hnorm_d1 := (normalized_asymptotic.tendsto_one (d + 1)).comp (scale_tendsto hκ)
  have hdiv : Tendsto (fun Ω : ℝ =>
      normalized (d + 1) (2 * κ * Ω) / normalized d (2 * κ * Ω)) atTop (𝓝 1) := by
    have h1 := hnorm_d1.div hnorm_d one_ne_zero
    rw [div_one] at h1
    exact h1
  have hmul := hdiv.const_mul (signedTwist σ α θ)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
  have h2kΩ_pos : 0 < 2 * κ * Ω := by positivity
  have hI0_ne : (besselI 0 (2 * κ * Ω) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (besselI_zero_pos _).ne'
  have hId_ne : (besselI d (2 * κ * Ω) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (T001_92.besselI_pos d h2kΩ_pos).ne'
  have htw_ne : signedTwist σ α θ ≠ 0 := by
    unfold signedTwist; exact mul_ne_zero (signC_ne_zero _) (Complex.exp_ne_zero _)
  have h2C : (2 : ℂ) * ((κ : ℂ) * (Ω : ℂ)) = ((2 * κ * Ω : ℝ) : ℂ) := by push_cast; ring
  unfold signedSectorZ normalized
  rw [h2C, besselIC_ofReal, besselIC_ofReal, zpow_add_one₀ htw_ne, Complex.ofReal_div,
    Complex.ofReal_div, div_div_div_cancel_right₀ hI0_ne]
  have hpow_ne : signedTwist σ α θ ^ d ≠ 0 := zpow_ne_zero d htw_ne
  field_simp [hpow_ne, hId_ne]

/-- **Local-subvolume factorization contrast (Case I vs. Case II):**
1. When both local (`j`) and exterior (`d - j`) weights carry the same multiplicative determinant
   sign `σ`, the factor combines into `σ^d` outside the convolution (Case I, termwise algebraic
   identity: `(σ^j * u0 j) * (σ^(d - j) * g (d - j)) = σ^d * (u0 j * g (d - j))`).
2. Given the even and odd numerator and denominator coefficients (Case II), the difference
   between `(U_even + σ U_odd) / (V_even + σ V_odd)` at `σ = +1` and at `σ = -1` is
   `2 * (U_odd * V_even - U_even * V_odd) / (V_even^2 - V_odd^2)` (given `V_even + V_odd ≠ 0`
   and `V_even - V_odd ≠ 0`). -/
theorem local_phase_caseI_vs_caseII (σ : ℤˣ) (d : ℤ) (u0 : ℤ → ℂ) (g : ℤ → ℂ)
    (U_even U_odd V_even V_odd : ℂ)
    (hV_plus : V_even + V_odd ≠ 0) (hV_minus : V_even - V_odd ≠ 0) :
    (∀ j : ℤ, (signC σ ^ j * u0 j) * (signC σ ^ (d - j) * g (d - j)) =
      signC σ ^ d * (u0 j * g (d - j))) ∧
    ((U_even + signC 1 * U_odd) / (V_even + signC 1 * V_odd) -
     (U_even + signC (-1) * U_odd) / (V_even + signC (-1) * V_odd) =
     2 * (U_odd * V_even - U_even * V_odd) / (V_even ^ 2 - V_odd ^ 2)) := by
  refine ⟨fun j => ?_, ?_⟩
  · have hpow : signC σ ^ j * signC σ ^ (d - j) = signC σ ^ d := by
      rw [← zpow_add₀ (signC_ne_zero σ), add_sub_cancel]
    calc (signC σ ^ j * u0 j) * (signC σ ^ (d - j) * g (d - j))
        = (signC σ ^ j * signC σ ^ (d - j)) * (u0 j * g (d - j)) := by ring
      _ = signC σ ^ d * (u0 j * g (d - j)) := by rw [hpow]
  · simp only [signC, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
      ← sub_eq_add_neg]
    have hsq : V_even ^ 2 - V_odd ^ 2 = (V_even + V_odd) * (V_even - V_odd) := by ring
    rw [hsq]
    field_simp [hV_plus, hV_minus]
    ring

end ReferenceAnglesAndLimits

/-! ## Section 4: Headline Literature Provenance Records -/

/-- Headline provenance record linking `volumeFirst_regularLimit_indep_sign` to `Ai:2020ptm#EQ-02`
(partial formalization in the signed dilute-gas correlator model; no continuum QCD claim). -/
def eq02_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_195.volumeFirst_regularLimit_indep_sign"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  assumptions := [
    "Ai:2020ptm#ASSUMP-01",
    "Ai:2020ptm#ASSUMP-02"
  ]
  validityLimits := [
    "Ai:2020ptm#LIMIT-01"
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `chiralBlock_regulated_product_nf` to `Ai:2020ptm#EQ-06`
(partial formalization in finite chiral block matrices; no continuum QCD claim). -/
def eq06_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_195.chiralBlock_regulated_product_nf"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1385
    lineEnd := 1393
    latexLabel := some "eq:ZNf"
  }
  assumptions := [
    "Ai:2020ptm#ASSUMP-01"
  ]
  validityLimits := [
    "Ai:2020ptm#LIMIT-01"
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `sumFirst_reference_angle_iff` to `Ai:2020ptm#DEF-03`
(sum-first reference angle classification in the signed dilute-gas model; no continuum QCD claim). -/
def def03_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_195.sumFirst_reference_angle_iff"
  kind := .definition
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2123
    lineEnd := 2130
    latexLabel := some "topological:susceptibility"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `GWData.gwOp1_regulated_ratio` to `Ai:2024cnp#EQ-06`
(finite Ginsparg–Wilson regulated determinant sign/phase classification; no continuum QCD claim). -/
def cnp_eq06_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_195.GWData.gwOp1_regulated_ratio"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 539
    lineEnd := 542
    latexLabel := some "Z:Bessel"
  }
  assumptions := [
    "Ai:2024cnp#ASSUMP-01"
  ]
  validityLimits := [
    "Ai:2024cnp#LIMIT-01",
    "Ai:2024cnp#LIMIT-03"
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_195
