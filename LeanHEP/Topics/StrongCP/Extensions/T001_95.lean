import LeanHEP.Common.Provenance
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Euclidean complex-mass eigenvectors and omitted Pauli curvature term (T001-95)

We consider two steps in §3.2 of Ai:2020ptm (arXiv:2001.07152v5, `ANOM-001-14`).
The paired eigenvectors occur in `Ai:2020ptm#EQ-23` (`CPlimits.tex` L668–695).
The squared-operator step occurs at L768–775 within `Ai:2020ptm#EQ-25` (L762–800).
The first calculation concerns one two-dimensional block. The source sums such blocks over
positive frequencies at L694 and treats the chiral zero mode separately at L693.
The second calculation uses four matrices over an associative unital complex algebra.
The spacetime Green function and the continuum spectrum lie outside these finite-matrix results.

1. **2×2 complex-mass block (`blockA_normal_and_inv`, `block_mu_eq`, `printed_v_properties`, `printed_v_unconj_defect`, `printed_v_b_zero`, `witness_3_1_4`):**
   For real `ω, a, b`, put `R = √(ω^2 + b^2)`, `λ = i ω`, and
   `A = [[i ω + a, i b], [i b, -i ω + a]]` (`Dirac:pair`, L675):
   - if `ω^2 + b^2 > 0`, `A` is normal and invertible (`A† A = A A† = (a^2 + ω^2 + b^2) I_2`, `A⁻¹ = A† / (a^2 + ω^2 + b^2)`);
   - under the principal complex square root `csqrt z = z^(1/2 : ℂ)` (branch cut `(-∞, 0]`),
     `ω^2 + b^2 > 0` gives `μ = csqrt (λ^2 - b^2) = i R` and `ξ_± = a ± i R` (`eq:xipm`, L680);
   - for all `ω ≠ 0` and `b ≠ 0`, the printed vectors `v_±` (`eq:eigenv`, L686) with prefactor
     `1 / csqrt (2 λ)` satisfy `A v_± = ξ_± v_±`, `A† v_± = conj(ξ_±) v_±`, and `v_+† v_- = 0`,
     **but** have Hermitian norm squared
     `v_±† v_± = R / |ω| = √(1 + b^2 / |λ|^2) > 1`. The reciprocal-eigenvalue sum `S`
     for this pair obeys `S A = (R / |ω|) I_2 ≠ I_2`;
   - for `ω ≠ 0` and `b ≠ 0`, the unconjugated pairings satisfy `v_+^T v_+ = R / ω`,
     `v_-^T v_- = -R / ω`, and `v_+^T v_- = 0`;
   - at `b = 0` and `ω ≠ 0` (under Mathlib's totalized `x / 0 = 0`), one printed vector collapses to `0`
     (`v_+ = 0` for `ω > 0`, `v_- = 0` for `ω < 0`) and `S A = diag(0, 1) ≠ I_2`;
   - at `ω = 0` the totalized common prefactor vanishes, and hence `S = 0` for all real `a, b`.
     Together the three cases give `S A ≠ I_2` for every real `ω, a, b`, as proved in
     `Audits.R001_95.printed_sum_zero_frequency` and `Audits.R001_95.printed_sum_ne_left_inverse`;
   - explicit numerical witness at `ω = 3, a = 1, b = 4`: `R = 5`, `||v_±||^2 = 5/3`, `S A = (5/3) I_2`,
     and corrected unit vectors `u_+ = [2/√5, 1/√5]`, `u_- = [-1/√5, 2/√5]`.
2. **Corrected unit-norm eigenbases (`corrected_u_orthonormal_spectral`, `corrected_v_prefactor`):**
   - A singularity-free real orthonormal basis `u_+, u_-` with prefactor `1 / √(2 R)` works for all
     `ω, a, b : ℝ` with `ω^2 + b^2 > 0` (including `b = 0`, `ω < 0`, and `ω = 0, b ≠ 0`),
     giving `A u_± = ξ_± u_±`, `u_i† u_j = δ_{ij}`, `u_+ u_+† + u_- u_-† = I_2`,
     `ξ_+ u_+ u_+† + ξ_- u_- u_-† = A`, and `(ξ_+⁻¹ u_+ u_+† + ξ_-⁻¹ u_- u_-†) A = I_2`.
   - For `ω ≠ 0` and `b ≠ 0`, replacing `1 / csqrt (2 λ)` by `1 / csqrt (2 μ)` (modulus `1 / √(2 R)`)
     in `eq:eigenv` restores unit norm and `S_fix A = I_2`.
3. **Finite-matrix non-Abelian Clifford & Pauli curvature identity (`gammaE_*`, `dirac_product_eq`, `dirac_pauli_identity`, `curvature_gauge_eq`, `pauli_eq_zero_iff`, `pauli_chiral_selfDual`, `pauli_witness_k2`):**
   For the Hermitian Euclidean chiral matrices `γ^E_m = [[0, -i σ^E_m], [i σ̄^E_m, 0]]` with
   `σ^E = (I_2, -i τ_1, -i τ_2, -i τ_3)` and `σ̄^E = (I_2, i τ_1, i τ_2, i τ_3)`
   (`γ^E_0 γ^E_1 γ^E_2 γ^E_3 = +γ^5`, `γ^5 = diag(-I_2, I_2)`),
   over **any** associative unital `ℂ`-algebra `R` and any `D : Fin 4 → R` with curvature
   `F_{mn} = i (D_m D_n - D_n D_m)` (`[D_m, D_n] = -i F_{mn}`):
   - `M_+(m, α) M_-(m, α) = M_-(m, α) M_+(m, α) = -Dslash^2 + m^2 I_4` for all `m, α : ℂ`;
   - `-Dslash^2 = -(∑_m D_m^2) I_4 + (i/4) ∑_{m,n} [γ^E_m, γ^E_n] ⊗ F_{mn} = -(∑_m D_m^2) I_4 + (i/2) ∑_{m,n} (γ^E_m γ^E_n) ⊗ F_{mn}`;
   - `F_{mn} = ∂_m A_n - ∂_n A_m - i [A_m, A_n]` follows from `D_m = ∂_m - i A_m`, `[∂_m, ∂_n] = 0`, and the identification of the derivative of `A_n` with `[∂_m, A_n]`;
   - for antisymmetric `F`, `pauliProd F = 0 ↔ ∀ m n, F m n = 0`;
   - in the ordered coordinates `(0,1,2,3)`, for antisymmetric self-dual (`F_{01}=F_{23}, F_{02}=-F_{13}, F_{03}=F_{12}`) / anti-self-dual
     curvature, the `P_+ = (1 + γ^5)/2` / `P_- = (1 - γ^5)/2` block of `pauliProd F` vanishes;
   - moving from the source order `(1,2,3,4)` to `(4,1,2,3)` is an odd permutation.
     A form with `E₁₄ = E₂₃ = 1` and all other independent entries zero becomes
     `F₀₁ = −1, F₂₃ = 1`. Its Pauli contraction `B` has positive chiral block `−2 τ₁`
     and vanishing negative chiral block (`Audits.R001_95.reordered_pauli_blocks`);
   - explicit witness over `R = M_2(ℂ)` (smallest full matrix algebra `M_k(ℂ)`, since
     `M_1(ℂ) = ℂ` is commutative; minimality not proved in Lean; `D_0 = -i τ_1, D_1 = -i τ_2, D_2 = D_3 = 0`):
     `F_{01} = 2 τ_3`, `pauliProd F ≠ 0`, and `M_+(m, α) M_-(m, α) ≠ (-(∑_m D_m^2) + m^2) I` for all `m, α : ℂ`.

Original formalization: @Jorge-Alda | model: gemini-4-helium | effort: xhigh
F001-95 provenance and source comparison. Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_95

noncomputable section

open Complex Matrix
open scoped BigOperators

/-! ## Principal complex square root helpers -/

/-- Principal complex square root `z ^ (1/2 : ℂ)` (branch cut along `(-∞, 0]`). -/
def csqrt (z : ℂ) : ℂ := z ^ ((1 : ℂ) / 2)

lemma csqrt_zero : csqrt 0 = 0 := by
  unfold csqrt
  exact Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0)

lemma csqrt_sq (z : ℂ) : csqrt z ^ 2 = z := by
  unfold csqrt
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0)]
    norm_num
  · rw [sq, ← Complex.cpow_add _ _ hz]
    norm_num

lemma csqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : csqrt z ≠ 0 := by
  intro h
  have := csqrt_sq z
  rw [h] at this
  exact hz (by simpa using this.symm)

lemma csqrt_eq_of_sq_eq {z w : ℂ} (hsq : w ^ 2 = z) (hre : 0 < w.re) : csqrt z = w := by
  have hz : z ≠ 0 := by
    intro h; rw [h] at hsq
    have hw : w = 0 := sq_eq_zero_iff.mp hsq
    rw [hw] at hre; simp at hre
  have h1 : (csqrt z - w) * (csqrt z + w) = 0 := by
    calc (csqrt z - w) * (csqrt z + w) = csqrt z ^ 2 - w ^ 2 := by ring
      _ = z - z := by rw [csqrt_sq, hsq]
      _ = 0 := sub_self z
  have hne : csqrt z + w ≠ 0 := by
    intro h
    have hre_s : (csqrt z).re = -w.re := by
      have := congrArg Complex.re h; simp at this; linarith
    have hpos_re : 0 ≤ (csqrt z).re := by
      unfold csqrt
      rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
      apply mul_nonneg (Real.exp_nonneg _)
      have him : (Complex.log z * ((1 : ℂ) / 2)).im = z.arg / 2 := by
        simp [Complex.log_im]; ring
      rw [him]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Complex.neg_pi_lt_arg z],
        by linarith [Complex.arg_le_pi z]⟩
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne)

lemma csqrt_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : csqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [csqrt_zero]
  · refine csqrt_eq_of_sq_eq ?_ (by simp [Real.sqrt_pos.mpr hpos])
    exact_mod_cast Real.sq_sqrt hpos.le

lemma csqrt_ofReal_neg {r : ℝ} (hr : 0 < r) : csqrt (-(r : ℂ)) = Complex.I * (Real.sqrt r : ℂ) := by
  unfold csqrt
  have hne : (-(r : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [Complex.cpow_def_of_ne_zero hne]
  have hlog : Complex.log (-(r : ℂ)) = ((Real.log r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le]
      ring
    · rw [Complex.log_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
        ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hr)]
      ring
  rw [hlog,
    show (((Real.log r : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 2) =
        ((Real.log r / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
  have hsqrt : Real.exp (Real.log r / 2) = Real.sqrt r := by
    symm
    rw [Real.sqrt_eq_iff_eq_sq hr.le (Real.exp_nonneg _), sq, ← Real.exp_add,
      show Real.log r / 2 + Real.log r / 2 = Real.log r by ring, Real.exp_log hr]
  rw [hsqrt, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [mul_comm]

lemma csqrt_pure_imag_pos {y : ℝ} (hy : 0 < y) :
    csqrt (Complex.I * (y : ℂ)) = ((Real.sqrt (y / 2) : ℝ) : ℂ) * (1 + Complex.I) := by
  refine csqrt_eq_of_sq_eq ?_ ?_
  · have hsq : (Real.sqrt (y / 2) : ℂ) ^ 2 = ((y / 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ y / 2)
    calc (((Real.sqrt (y / 2) : ℝ) : ℂ) * (1 + Complex.I)) ^ 2
      = (Real.sqrt (y / 2) : ℂ) ^ 2 * (1 + 2 * Complex.I + Complex.I ^ 2) := by ring
      _ = ((y / 2 : ℝ) : ℂ) * (2 * Complex.I) := by rw [hsq, Complex.I_sq]; ring
      _ = Complex.I * (y : ℂ) := by push_cast; ring
  · simp; linarith

lemma csqrt_pure_imag_neg {y : ℝ} (hy : y < 0) :
    csqrt (Complex.I * (y : ℂ)) = ((Real.sqrt ((-y) / 2) : ℝ) : ℂ) * (1 - Complex.I) := by
  refine csqrt_eq_of_sq_eq ?_ ?_
  · have hsq : (Real.sqrt ((-y) / 2) : ℂ) ^ 2 = (((-y) / 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ (-y) / 2)
    calc (((Real.sqrt ((-y) / 2) : ℝ) : ℂ) * (1 - Complex.I)) ^ 2
      = (Real.sqrt ((-y) / 2) : ℂ) ^ 2 * (1 - 2 * Complex.I + Complex.I ^ 2) := by ring
      _ = (((-y) / 2 : ℝ) : ℂ) * (-2 * Complex.I) := by rw [hsq, Complex.I_sq]; ring
      _ = Complex.I * (y : ℂ) := by push_cast; ring
  · simp; linarith

lemma normSq_csqrt (z : ℂ) : Complex.normSq (csqrt z) = ‖z‖ := by
  have h := congrArg Complex.normSq (csqrt_sq z)
  rw [sq, map_mul, ← sq, Complex.normSq_eq_norm_sq z] at h
  have h1 : Complex.normSq (csqrt z) ^ 2 = ‖z‖ ^ 2 := h
  exact (sq_eq_sq₀ (Complex.normSq_nonneg _) (norm_nonneg _)).mp h1

/-! ## Part 1: Exact 2×2 Euclidean complex-mass block -/

/-- The 2×2 complex-mass Dirac block `A = [[i ω + a, i b], [i b, -i ω + a]]` (`Dirac:pair`, L675). -/
def blockA (ω a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * (ω : ℂ) + (a : ℂ), Complex.I * (b : ℂ);
     Complex.I * (b : ℂ), -Complex.I * (ω : ℂ) + (a : ℂ)]

/-- Hermitian inner product `v† w = ∑_i conj(v_i) w_i` on `ℂ^2`. -/
def hdot (v w : Fin 2 → ℂ) : ℂ :=
  ∑ i : Fin 2, starRingEnd ℂ (v i) * w i

/-- Unconjugated bilinear pairing `v^T w = ∑_i v_i w_i` on `ℂ^2`. -/
def bdot (v w : Fin 2 → ℂ) : ℂ :=
  ∑ i : Fin 2, v i * w i

/-- Outer product `v w†` with conjugation in the second argument. -/
def houter (v w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => v i * starRingEnd ℂ (w j)

/-- Eigenvalues `ξ_± = a ± csqrt ((i ω)^2 - b^2)` (`eq:xipm`, L680). -/
def xiE (ω a b : ℝ) (plus : Bool) : ℂ :=
  let μ := csqrt ((Complex.I * (ω : ℂ)) ^ 2 - (b : ℂ) ^ 2)
  if plus then (a : ℂ) + μ else (a : ℂ) - μ

/-- Columns `v_±` from the printed formula (`eq:eigenv`, L686) with prefactor `1 / csqrt (2 λ)`, `λ = i ω`. -/
def vPrinted (ω b : ℝ) (plus : Bool) : Fin 2 → ℂ :=
  let lam := Complex.I * (ω : ℂ)
  let μ := csqrt (lam ^ 2 - (b : ℂ) ^ 2)
  let w := if plus then lam - μ else lam + μ
  let pref := (csqrt (2 * lam))⁻¹
  ![pref * ((b : ℂ) / csqrt w), pref * (Complex.I * csqrt w)]

/-- Two-column sum for one paired block of `spectralsum:complexmass` (L694), with totalized inverses. -/
def specSumPrinted (ω a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (xiE ω a b true)⁻¹ • houter (vPrinted ω b true) (vPrinted ω b true) +
    (xiE ω a b false)⁻¹ • houter (vPrinted ω b false) (vPrinted ω b false)

/-- Corrected prefactor version of `eq:eigenv`: replace `1 / csqrt (2 λ)` by `1 / csqrt (2 μ)`. -/
def vFixedPref (ω b : ℝ) (plus : Bool) : Fin 2 → ℂ :=
  let lam := Complex.I * (ω : ℂ)
  let μ := csqrt (lam ^ 2 - (b : ℂ) ^ 2)
  let w := if plus then lam - μ else lam + μ
  let pref := (csqrt (2 * μ))⁻¹
  ![pref * ((b : ℂ) / csqrt w), pref * (Complex.I * csqrt w)]

/-- Singularity-free real orthonormal eigenbasis `u_+, u_-` valid for all `ω^2 + b^2 > 0`. -/
def uReal (ω b : ℝ) (plus : Bool) : Fin 2 → ℂ :=
  let R := Real.sqrt (ω ^ 2 + b ^ 2)
  let s : ℝ := if b < 0 then -1 else 1
  let pref : ℂ := ((Real.sqrt (2 * R))⁻¹ : ℝ)
  if plus then
    ![pref * ((s * Real.sqrt (R + ω) : ℝ) : ℂ), pref * ((Real.sqrt (R - ω) : ℝ) : ℂ)]
  else
    ![pref * ((-s * Real.sqrt (R - ω) : ℝ) : ℂ), pref * ((Real.sqrt (R + ω) : ℝ) : ℂ)]

/-- Under the principal branch, `csqrt ((i ω)^2 - b^2) = i √(ω^2 + b^2)` when `ω^2 + b^2 > 0`. -/
lemma block_mu_eq {ω b : ℝ} (hpos : 0 < ω ^ 2 + b ^ 2) :
    csqrt ((Complex.I * (ω : ℂ)) ^ 2 - (b : ℂ) ^ 2) =
      Complex.I * (Real.sqrt (ω ^ 2 + b ^ 2) : ℂ) := by
  have heq : (Complex.I * (ω : ℂ)) ^ 2 - (b : ℂ) ^ 2 = -((ω ^ 2 + b ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]
  rw [heq]
  exact csqrt_ofReal_neg hpos

/-- For `ω^2 + b^2 > 0`, `blockA` is normal and invertible, and its adjoint equals
`[[-λ + a, -i b], [-i b, λ + a]]` (L710). -/
theorem blockA_normal_and_inv {ω a b : ℝ} (hpos : 0 < ω ^ 2 + b ^ 2) :
    let A := blockA ω a b
    let d : ℝ := a ^ 2 + ω ^ 2 + b ^ 2
    Aᴴ = !![-Complex.I * (ω : ℂ) + (a : ℂ), -Complex.I * (b : ℂ);
            -Complex.I * (b : ℂ), Complex.I * (ω : ℂ) + (a : ℂ)] ∧
    Aᴴ * A = (d : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    A * Aᴴ = (d : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    ((d : ℂ)⁻¹ • Aᴴ) * A = 1 ∧
    A * ((d : ℂ)⁻¹ • Aᴴ) = 1 := by
  intro A d
  have hd_pos : 0 < d := by dsimp [d]; linarith [sq_nonneg a]
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hAdj : Aᴴ = !![-Complex.I * (ω : ℂ) + (a : ℂ), -Complex.I * (b : ℂ);
      -Complex.I * (b : ℂ), Complex.I * (ω : ℂ) + (a : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, blockA, Matrix.conjTranspose_apply, Complex.conj_ofReal, Complex.conj_I]
  have hL : Aᴴ * A = (d : ℂ) • 1 := by
    rw [hAdj]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, blockA, d, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  have hR : A * Aᴴ = (d : ℂ) • 1 := by
    rw [hAdj]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, blockA, d, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  refine ⟨hAdj, hL, hR, ?_, ?_⟩
  · rw [Matrix.smul_mul, hL, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rw [Matrix.mul_smul, hR, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- Key principal-branch product for `w_+ = i(ω - R)` and `w_- = i(ω + R)` when `b ≠ 0`. -/
lemma csqrt_w_prod {ω b : ℝ} (hb : b ≠ 0) :
    let R := Real.sqrt (ω ^ 2 + b ^ 2)
    csqrt (Complex.I * ((ω - R : ℝ) : ℂ)) * csqrt (Complex.I * ((ω + R : ℝ) : ℂ)) =
      ((|b| : ℝ) : ℂ) ∧
    Complex.normSq (csqrt (Complex.I * ((ω - R : ℝ) : ℂ))) = R - ω ∧
    Complex.normSq (csqrt (Complex.I * ((ω + R : ℝ) : ℂ))) = R + ω ∧
    starRingEnd ℂ (csqrt (Complex.I * ((ω - R : ℝ) : ℂ))) *
      csqrt (Complex.I * ((ω + R : ℝ) : ℂ)) = Complex.I * ((|b| : ℝ) : ℂ) := by
  intro R
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hR2 : R ^ 2 = ω ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have habs_lt : |ω| < R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg ω) (by linarith)
  have hwm : ω - R < 0 := by linarith [(abs_lt.mp habs_lt).2]
  have hwp : 0 < ω + R := by linarith [(abs_lt.mp habs_lt).1]
  have hcm := csqrt_pure_imag_neg hwm
  have hcp := csqrt_pure_imag_pos hwp
  have hprod_r : Real.sqrt ((R - ω) / 2) * Real.sqrt ((R + ω) / 2) = |b| / 2 := by
    rw [← Real.sqrt_mul (by linarith : 0 ≤ (R - ω) / 2),
      show (R - ω) / 2 * ((R + ω) / 2) = (|b| / 2) ^ 2 by
        rw [div_pow, sq_abs]; nlinarith [hR2],
      Real.sqrt_sq (by positivity)]
  have hprod_c :
      csqrt (Complex.I * ((ω - R : ℝ) : ℂ)) * csqrt (Complex.I * ((ω + R : ℝ) : ℂ)) =
        ((|b| : ℝ) : ℂ) := by
    rw [hcm, hcp, show -(ω - R) = R - ω by ring, show ω + R = R + ω by ring]
    have hmul :
        (((Real.sqrt ((R - ω) / 2) : ℝ) : ℂ) * (1 - Complex.I)) *
          (((Real.sqrt ((R + ω) / 2) : ℝ) : ℂ) * (1 + Complex.I)) =
        ((Real.sqrt ((R - ω) / 2) * Real.sqrt ((R + ω) / 2) : ℝ) : ℂ) *
          (1 - Complex.I ^ 2) := by push_cast; ring
    rw [hmul, hprod_r, Complex.I_sq]; push_cast; ring
  have hn1 : Complex.normSq (csqrt (Complex.I * ((ω - R : ℝ) : ℂ))) = R - ω := by
    rw [normSq_csqrt, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonpos hwm.le]
    ring
  have hn2 : Complex.normSq (csqrt (Complex.I * ((ω + R : ℝ) : ℂ))) = R + ω := by
    rw [normSq_csqrt, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hwp.le]
    ring
  have hcp_prod :
      starRingEnd ℂ (csqrt (Complex.I * ((ω - R : ℝ) : ℂ))) *
        csqrt (Complex.I * ((ω + R : ℝ) : ℂ)) = Complex.I * ((|b| : ℝ) : ℂ) := by
    rw [hcm, hcp, show -(ω - R) = R - ω by ring, show ω + R = R + ω by ring]
    simp only [map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I]
    have hmul :
        (((Real.sqrt ((R - ω) / 2) : ℝ) : ℂ) * (1 - -Complex.I)) *
          (((Real.sqrt ((R + ω) / 2) : ℝ) : ℂ) * (1 + Complex.I)) =
        ((Real.sqrt ((R - ω) / 2) * Real.sqrt ((R + ω) / 2) : ℝ) : ℂ) *
          (1 + 2 * Complex.I + Complex.I ^ 2) := by push_cast; ring
    rw [hmul, hprod_r, Complex.I_sq]; push_cast; ring
  exact ⟨hprod_c, hn1, hn2, hcp_prod⟩

/-- **Main Defect 1 theorem (`ANOM-001-14`):** for all `ω, a, b : ℝ` with `ω ≠ 0` and `b ≠ 0`,
the printed vectors `vPrinted` (`eq:eigenv`, L686) are exact orthogonal eigenvectors of `blockA`
and `blockAᴴ`, **but** their Hermitian norm squared equals `R / |ω| = √(1 + b^2 / |i ω|^2) > 1`,
and the block sum obeys `specSumPrinted ω a b * blockA ω a b = (R / |ω|) I_2`. -/
theorem printed_v_properties {ω a b : ℝ} (hω : ω ≠ 0) (hb : b ≠ 0) :
    let R := Real.sqrt (ω ^ 2 + b ^ 2)
    let factor : ℝ := Real.sqrt (1 + b ^ 2 / ‖Complex.I * (ω : ℂ)‖ ^ 2)
    factor = R / |ω| ∧
    1 < factor ∧
    (∀ p : Bool, blockA ω a b *ᵥ vPrinted ω b p = xiE ω a b p • vPrinted ω b p) ∧
    (∀ p : Bool, (blockA ω a b)ᴴ *ᵥ vPrinted ω b p =
      starRingEnd ℂ (xiE ω a b p) • vPrinted ω b p) ∧
    hdot (vPrinted ω b true) (vPrinted ω b false) = 0 ∧
    hdot (vPrinted ω b false) (vPrinted ω b true) = 0 ∧
    hdot (vPrinted ω b true) (vPrinted ω b true) = (factor : ℂ) ∧
    hdot (vPrinted ω b false) (vPrinted ω b false) = (factor : ℂ) ∧
    houter (vPrinted ω b true) (vPrinted ω b true) +
      houter (vPrinted ω b false) (vPrinted ω b false) =
        (factor : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    specSumPrinted ω a b * blockA ω a b =
      (factor : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    specSumPrinted ω a b * blockA ω a b ≠ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro R factor
  have hpos : 0 < ω ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero hω, sq_nonneg b]
  have hRpos : 0 < R := Real.sqrt_pos.mpr hpos
  have hR2 : R ^ 2 = ω ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hωabs : 0 < |ω| := abs_pos.mpr hω
  have hnorm_lam : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hfac_eq : factor = R / |ω| := by
    dsimp [factor, R]
    rw [hnorm_lam, sq_abs]
    have h1 : 1 + b ^ 2 / ω ^ 2 = (ω ^ 2 + b ^ 2) / ω ^ 2 := by field_simp [hω]
    rw [h1, Real.sqrt_div hpos.le, Real.sqrt_sq_eq_abs]
  have hfac_gt : 1 < factor := by
    rw [hfac_eq, one_lt_div hωabs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg ω) (by linarith [sq_pos_of_ne_zero hb])
  have hmu : csqrt ((Complex.I * (ω : ℂ)) ^ 2 - (b : ℂ) ^ 2) = Complex.I * (R : ℂ) :=
    block_mu_eq hpos
  have hwm_eq : Complex.I * (ω : ℂ) - Complex.I * (R : ℂ) = Complex.I * ((ω - R : ℝ) : ℂ) := by
    push_cast; ring
  have hwp_eq : Complex.I * (ω : ℂ) + Complex.I * (R : ℂ) = Complex.I * ((ω + R : ℝ) : ℂ) := by
    push_cast; ring
  have habs_lt : |ω| < R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg ω) (by linarith [sq_pos_of_ne_zero hb])
  have hwm_lt : ω - R < 0 := by linarith [(abs_lt.mp habs_lt).2]
  have hwp_gt : 0 < ω + R := by linarith [(abs_lt.mp habs_lt).1]
  have hwm_ne : Complex.I * ((ω - R : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hwm_lt.ne)
  have hwp_ne : Complex.I * ((ω + R : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hwp_gt.ne')
  set cm := csqrt (Complex.I * ((ω - R : ℝ) : ℂ))
  set cp := csqrt (Complex.I * ((ω + R : ℝ) : ℂ))
  have hcm_ne : cm ≠ 0 := csqrt_ne_zero hwm_ne
  have hcp_ne : cp ≠ 0 := csqrt_ne_zero hwp_ne
  have hcm_sq : cm ^ 2 = Complex.I * ((ω - R : ℝ) : ℂ) := csqrt_sq _
  have hcp_sq : cp ^ 2 = Complex.I * ((ω + R : ℝ) : ℂ) := csqrt_sq _
  have ⟨_, hnm, hnp, hcp_prod⟩ := csqrt_w_prod (ω := ω) hb
  have hR2_c : (R : ℂ) ^ 2 = (ω : ℂ) ^ 2 + (b : ℂ) ^ 2 := by exact_mod_cast hR2
  have hωa_c : ((|ω| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hωabs.ne'
  have hRm_c : ((R - ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hRp_c : ((R + ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have habs_b_ne : ((|b| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hb)
  have hpref_nsq : Complex.normSq ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹) = (2 * |ω|)⁻¹ := by
    rw [map_inv₀, normSq_csqrt, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    simp [mul_comm]
  have hpref_mul :
      starRingEnd ℂ ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹) *
        (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ = (((2 * |ω|)⁻¹ : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, hpref_nsq]
  have hpref_mul' :
      (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ *
        starRingEnd ℂ ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹) = (((2 * |ω|)⁻¹ : ℝ) : ℂ) := by
    rw [mul_comm]; exact hpref_mul
  have hcm_sq' : csqrt (Complex.I * ((ω - R : ℝ) : ℂ)) ^ 2 = Complex.I * ((ω - R : ℝ) : ℂ) := hcm_sq
  have hcp_sq' : csqrt (Complex.I * ((ω + R : ℝ) : ℂ)) ^ 2 = Complex.I * ((ω + R : ℝ) : ℂ) := hcp_sq
  have hcm_ne' : csqrt (Complex.I * ((ω - R : ℝ) : ℂ)) ≠ 0 := hcm_ne
  have hcp_ne' : csqrt (Complex.I * ((ω + R : ℝ) : ℂ)) ≠ 0 := hcp_ne
  have heig : ∀ p : Bool, blockA ω a b *ᵥ vPrinted ω b p = xiE ω a b p • vPrinted ω b p := by
    intro p; cases p <;> ext r <;> fin_cases r
    · simp only [blockA, vPrinted, xiE, hmu, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Bool.false_eq_true, ite_false]
      rw [hwp_eq]; field_simp [hcp_ne']
      rw [hcp_sq']; push_cast; ring_nf; simp [Complex.I_sq]
    · simp only [blockA, vPrinted, xiE, hmu, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Bool.false_eq_true, ite_false]
      rw [hwp_eq]; field_simp [hcp_ne']
      rw [hcp_sq']; push_cast; ring_nf; simp only [Complex.I_sq]
      rw [hR2_c]; ring
    · simp only [blockA, vPrinted, xiE, hmu, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true]
      rw [hwm_eq]; field_simp [hcm_ne']
      rw [hcm_sq']; push_cast; ring_nf; simp [Complex.I_sq]
    · simp only [blockA, vPrinted, xiE, hmu, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ite_true]
      rw [hwm_eq]; field_simp [hcm_ne']
      rw [hcm_sq']; push_cast; ring_nf; simp only [Complex.I_sq]
      rw [hR2_c]; ring
  have hAdj_eig : ∀ p : Bool, (blockA ω a b)ᴴ *ᵥ vPrinted ω b p =
      starRingEnd ℂ (xiE ω a b p) • vPrinted ω b p := by
    intro p
    have ⟨hAdj, _, _, _, _⟩ := blockA_normal_and_inv (a := a) hpos
    have hrel : (blockA ω a b)ᴴ = (2 * (a : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - blockA ω a b := by
      rw [hAdj]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockA] <;> ring
    rw [hrel, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig p]
    cases p <;> ext r <;> simp [xiE, hmu, Complex.conj_ofReal, Complex.conj_I] <;> ring
  have hcm_conj_ne : starRingEnd ℂ cm ≠ 0 := fun h =>
    hcm_ne (by simpa using congrArg (starRingEnd ℂ) h)
  have hcp_conj_ne : starRingEnd ℂ cp ≠ 0 := fun h =>
    hcp_ne (by simpa using congrArg (starRingEnd ℂ) h)
  have hcm_m : starRingEnd ℂ cm * cm = ((R - ω : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, hnm]
  have hcp_m : starRingEnd ℂ cp * cp = ((R + ω : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, hnp]
  have hcm_cp_c : cm * starRingEnd ℂ cp = -Complex.I * ((|b| : ℝ) : ℂ) := by
    have := congrArg (starRingEnd ℂ) hcp_prod
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.conj_I, Complex.conj_ofReal] at this
    linear_combination this
  have horth_tf : hdot (vPrinted ω b true) (vPrinted ω b false) = 0 := by
    simp only [hdot, vPrinted, hmu, hwm_eq, hwp_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, ite_true, Bool.false_eq_true, ite_false,
      map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I]
    set pf := (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹
    have hpull :
        starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cm) * (pf * ((b : ℂ) / cp)) +
        starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cm) * (pf * (Complex.I * cp)) =
        (starRingEnd ℂ pf * pf) *
          ((b : ℂ) ^ 2 / (starRingEnd ℂ cm * cp) + starRingEnd ℂ cm * cp) := by
      field_simp [hcm_conj_ne, hcp_ne]; ring_nf; simp [Complex.I_sq]
    change starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cm) * (pf * ((b : ℂ) / cp)) +
        starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cm) * (pf * (Complex.I * cp)) = 0
    rw [hpull, hcp_prod]
    have hzero : (b : ℂ) ^ 2 / (Complex.I * ((|b| : ℝ) : ℂ)) + Complex.I * ((|b| : ℝ) : ℂ) = 0 := by
      field_simp [Complex.I_ne_zero, habs_b_ne]
      have hsqb : ((|b| : ℝ) : ℂ) ^ 2 = (b : ℂ) ^ 2 := by exact_mod_cast sq_abs b
      ring_nf; simp only [Complex.I_sq]; linear_combination -hsqb
    rw [hzero, mul_zero]
  have horth_ft : hdot (vPrinted ω b false) (vPrinted ω b true) = 0 := by
    have : hdot (vPrinted ω b false) (vPrinted ω b true) =
        starRingEnd ℂ (hdot (vPrinted ω b true) (vPrinted ω b false)) := by
      simp [hdot, Fin.sum_univ_two, map_add, map_mul, mul_comm]
    rw [this, horth_tf, map_zero]
  have hnorm_t : hdot (vPrinted ω b true) (vPrinted ω b true) = (factor : ℂ) := by
    rw [hfac_eq]
    simp only [hdot, vPrinted, hmu, hwm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, ite_true,
      map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I]
    set pf := (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹
    have hpull :
        starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cm) * (pf * ((b : ℂ) / cm)) +
        starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cm) * (pf * (Complex.I * cm)) =
        (starRingEnd ℂ pf * pf) *
          ((b : ℂ) ^ 2 / (starRingEnd ℂ cm * cm) + starRingEnd ℂ cm * cm) := by
      field_simp [hcm_conj_ne, hcm_ne]; ring_nf; simp [Complex.I_sq]
    change starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cm) * (pf * ((b : ℂ) / cm)) +
        starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cm) * (pf * (Complex.I * cm)) =
        ((R / |ω| : ℝ) : ℂ)
    rw [hpull, hpref_mul, hcm_m]
    push_cast at hRm_c hωa_c ⊢; field_simp [hRm_c, hωa_c]
    linear_combination -hR2_c
  have hnorm_f : hdot (vPrinted ω b false) (vPrinted ω b false) = (factor : ℂ) := by
    rw [hfac_eq]
    simp only [hdot, vPrinted, hmu, hwp_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Bool.false_eq_true, ite_false,
      map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I]
    set pf := (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹
    have hpull :
        starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cp) * (pf * ((b : ℂ) / cp)) +
        starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cp) * (pf * (Complex.I * cp)) =
        (starRingEnd ℂ pf * pf) *
          ((b : ℂ) ^ 2 / (starRingEnd ℂ cp * cp) + starRingEnd ℂ cp * cp) := by
      field_simp [hcp_conj_ne, hcp_ne]; ring_nf; simp [Complex.I_sq]
    change starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cp) * (pf * ((b : ℂ) / cp)) +
        starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cp) * (pf * (Complex.I * cp)) =
        ((R / |ω| : ℝ) : ℂ)
    rw [hpull, hpref_mul, hcp_m]
    push_cast at hRp_c hωa_c ⊢; field_simp [hRp_c, hωa_c]
    linear_combination -hR2_c
  have hcomp : houter (vPrinted ω b true) (vPrinted ω b true) +
      houter (vPrinted ω b false) (vPrinted ω b false) =
        (factor : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hfac_eq]
    set pf := (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [houter, vPrinted, hmu, hwm_eq, hwp_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        ite_true, Bool.false_eq_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I,
        mul_one, mul_zero]
    · have : pf * ((b : ℂ) / cm) * (starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cm)) +
          pf * ((b : ℂ) / cp) * (starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cp)) =
          (pf * starRingEnd ℂ pf) *
            ((b : ℂ) ^ 2 / (starRingEnd ℂ cm * cm) + (b : ℂ) ^ 2 / (starRingEnd ℂ cp * cp)) := by
        field_simp [hcm_ne, hcm_conj_ne, hcp_ne, hcp_conj_ne]
      change pf * ((b : ℂ) / cm) * (starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cm)) +
          pf * ((b : ℂ) / cp) * (starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cp)) =
          ((R / |ω| : ℝ) : ℂ)
      rw [this, hpref_mul', hcm_m, hcp_m]
      push_cast at hRm_c hRp_c hωa_c ⊢; field_simp [hRm_c, hRp_c, hωa_c]
      linear_combination -2 * (R : ℂ) * hR2_c
    · have : pf * ((b : ℂ) / cm) * (starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cm)) +
          pf * ((b : ℂ) / cp) * (starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cp)) =
          (pf * starRingEnd ℂ pf) *
            (-Complex.I * (b : ℂ) * (starRingEnd ℂ cm / cm + starRingEnd ℂ cp / cp)) := by
        field_simp [hcm_ne, hcp_ne]; ring
      change pf * ((b : ℂ) / cm) * (starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cm)) +
          pf * ((b : ℂ) / cp) * (starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cp)) = 0
      rw [this]
      have h0 : starRingEnd ℂ cm / cm + starRingEnd ℂ cp / cp = 0 := by
        field_simp [hcm_ne, hcp_ne]; linear_combination hcp_prod + hcm_cp_c
      rw [h0, mul_zero, mul_zero]
    · have : pf * (Complex.I * cm) * (starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cm)) +
          pf * (Complex.I * cp) * (starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cp)) =
          (pf * starRingEnd ℂ pf) *
            (Complex.I * (b : ℂ) * (cm / starRingEnd ℂ cm + cp / starRingEnd ℂ cp)) := by
        field_simp [hcm_conj_ne, hcp_conj_ne]
      change pf * (Complex.I * cm) * (starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cm)) +
          pf * (Complex.I * cp) * (starRingEnd ℂ pf * ((b : ℂ) / starRingEnd ℂ cp)) = 0
      rw [this]
      have h0 : cm / starRingEnd ℂ cm + cp / starRingEnd ℂ cp = 0 := by
        field_simp [hcm_conj_ne, hcp_conj_ne]; linear_combination hcm_cp_c + hcp_prod
      rw [h0, mul_zero, mul_zero]
    · have : pf * (Complex.I * cm) * (starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cm)) +
          pf * (Complex.I * cp) * (starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cp)) =
          (pf * starRingEnd ℂ pf) * (starRingEnd ℂ cm * cm + starRingEnd ℂ cp * cp) := by
        ring_nf; simp [Complex.I_sq]
      change pf * (Complex.I * cm) * (starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cm)) +
          pf * (Complex.I * cp) * (starRingEnd ℂ pf * (-Complex.I * starRingEnd ℂ cp)) =
          ((R / |ω| : ℝ) : ℂ)
      rw [this, hpref_mul', hcm_m, hcp_m]
      push_cast at hωa_c ⊢; field_simp [hωa_c]; ring
  have hxi_t_ne : xiE ω a b true ≠ 0 := by
    intro h; simp [xiE, hmu] at h
    have := congrArg Complex.im h; simp at this; linarith
  have hxi_f_ne : xiE ω a b false ≠ 0 := by
    intro h; simp [xiE, hmu] at h
    have := congrArg Complex.im h; simp at this; linarith
  have hSA : specSumPrinted ω a b * blockA ω a b =
      (factor : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul_out : ∀ p : Bool,
        houter (vPrinted ω b p) (vPrinted ω b p) * blockA ω a b =
          xiE ω a b p • houter (vPrinted ω b p) (vPrinted ω b p) := by
      intro p; ext i j
      simp only [Matrix.mul_apply, houter, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
      have hsum :
          vPrinted ω b p i * starRingEnd ℂ (vPrinted ω b p 0) * blockA ω a b 0 j +
            vPrinted ω b p i * starRingEnd ℂ (vPrinted ω b p 1) * blockA ω a b 1 j =
          vPrinted ω b p i * starRingEnd ℂ (((blockA ω a b)ᴴ *ᵥ vPrinted ω b p) j) := by
        simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          map_add, map_mul]; ring
      rw [hsum, hAdj_eig p]; simp [mul_left_comm, mul_comm]
    unfold specSumPrinted
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hmul_out true, hmul_out false,
      smul_smul, smul_smul, inv_mul_cancel₀ hxi_t_ne, inv_mul_cancel₀ hxi_f_ne,
      one_smul, one_smul, hcomp]
  have hSA_ne : specSumPrinted ω a b * blockA ω a b ≠ 1 := by
    rw [hSA]; intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
    have : factor = 1 := by exact_mod_cast h00
    linarith
  exact ⟨hfac_eq, hfac_gt, heig, hAdj_eig, horth_tf, horth_ft, hnorm_t, hnorm_f, hcomp, hSA, hSA_ne⟩

/-- For `ω ≠ 0` and `b ≠ 0`, the unconjugated self-pairings of the printed columns are
`v_+^T v_+ = R/ω` and `v_-^T v_- = -R/ω`. The cross-pairing vanishes. -/
theorem printed_v_unconj_defect {ω b : ℝ} (hω : ω ≠ 0) (hb : b ≠ 0) :
    let R := Real.sqrt (ω ^ 2 + b ^ 2)
    bdot (vPrinted ω b true) (vPrinted ω b true) = ((R / ω : ℝ) : ℂ) ∧
    bdot (vPrinted ω b false) (vPrinted ω b false) = ((-(R / ω) : ℝ) : ℂ) ∧
    bdot (vPrinted ω b true) (vPrinted ω b false) = 0 := by
  intro R
  have hpos : 0 < ω ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero hω, sq_nonneg b]
  have hR2 : R ^ 2 = ω ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have hR2_c : (R : ℂ) ^ 2 = (ω : ℂ) ^ 2 + (b : ℂ) ^ 2 := by exact_mod_cast hR2
  have hmu : csqrt ((Complex.I * (ω : ℂ)) ^ 2 - (b : ℂ) ^ 2) = Complex.I * (R : ℂ) :=
    block_mu_eq hpos
  have hwm_eq : Complex.I * (ω : ℂ) - Complex.I * (R : ℂ) = Complex.I * ((ω - R : ℝ) : ℂ) := by
    push_cast; ring
  have hwp_eq : Complex.I * (ω : ℂ) + Complex.I * (R : ℂ) = Complex.I * ((ω + R : ℝ) : ℂ) := by
    push_cast; ring
  have habs_lt : |ω| < R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg ω) (by linarith [sq_pos_of_ne_zero hb])
  have hwm_lt : ω - R < 0 := by linarith [(abs_lt.mp habs_lt).2]
  have hwp_gt : 0 < ω + R := by linarith [(abs_lt.mp habs_lt).1]
  have hcm_sq : csqrt (Complex.I * ((ω - R : ℝ) : ℂ)) ^ 2 = Complex.I * ((ω - R : ℝ) : ℂ) :=
    csqrt_sq _
  have hcp_sq : csqrt (Complex.I * ((ω + R : ℝ) : ℂ)) ^ 2 = Complex.I * ((ω + R : ℝ) : ℂ) :=
    csqrt_sq _
  have hcm_ne : csqrt (Complex.I * ((ω - R : ℝ) : ℂ)) ≠ 0 :=
    csqrt_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hwm_lt.ne))
  have hcp_ne : csqrt (Complex.I * ((ω + R : ℝ) : ℂ)) ≠ 0 :=
    csqrt_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hwp_gt.ne'))
  have hpref_sq : ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹) ^ 2 = (2 * Complex.I * (ω : ℂ))⁻¹ := by
    rw [inv_pow, csqrt_sq]; ring
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hRm_c : ((ω - R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwm_lt.ne
  have hRp_c : ((ω + R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hwp_gt.ne'
  have ⟨hprod_c, _, _, _⟩ := csqrt_w_prod (ω := ω) hb
  refine ⟨?_, ?_, ?_⟩
  · simp only [bdot, vPrinted, hmu, hwm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, ite_true]
    set pf := (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹
    set cm := csqrt (Complex.I * ((ω - R : ℝ) : ℂ))
    have hpull : pf * ((b : ℂ) / cm) * (pf * ((b : ℂ) / cm)) +
        pf * (Complex.I * cm) * (pf * (Complex.I * cm)) =
        pf ^ 2 * ((b : ℂ) ^ 2 / cm ^ 2 - cm ^ 2) := by ring_nf; simp [Complex.I_sq]; ring
    change pf * ((b : ℂ) / cm) * (pf * ((b : ℂ) / cm)) +
        pf * (Complex.I * cm) * (pf * (Complex.I * cm)) = ((R / ω : ℝ) : ℂ)
    rw [hpull, hpref_sq, hcm_sq]
    push_cast at hRm_c ⊢; field_simp [Complex.I_ne_zero, hω_c, hRm_c]
    ring_nf; simp only [Complex.I_sq]; linear_combination -hR2_c
  · simp only [bdot, vPrinted, hmu, hwp_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Bool.false_eq_true, ite_false]
    set pf := (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹
    set cp := csqrt (Complex.I * ((ω + R : ℝ) : ℂ))
    have hpull : pf * ((b : ℂ) / cp) * (pf * ((b : ℂ) / cp)) +
        pf * (Complex.I * cp) * (pf * (Complex.I * cp)) =
        pf ^ 2 * ((b : ℂ) ^ 2 / cp ^ 2 - cp ^ 2) := by ring_nf; simp [Complex.I_sq]; ring
    change pf * ((b : ℂ) / cp) * (pf * ((b : ℂ) / cp)) +
        pf * (Complex.I * cp) * (pf * (Complex.I * cp)) = ((-(R / ω) : ℝ) : ℂ)
    rw [hpull, hpref_sq, hcp_sq]
    push_cast at hRp_c ⊢; field_simp [Complex.I_ne_zero, hω_c, hRp_c]
    ring_nf; simp only [Complex.I_sq]; linear_combination -hR2_c
  · simp only [bdot, vPrinted, hmu, hwm_eq, hwp_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, ite_true, Bool.false_eq_true, ite_false]
    set pf := (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹
    set cm := csqrt (Complex.I * ((ω - R : ℝ) : ℂ))
    set cp := csqrt (Complex.I * ((ω + R : ℝ) : ℂ))
    have hpull : pf * ((b : ℂ) / cm) * (pf * ((b : ℂ) / cp)) +
        pf * (Complex.I * cm) * (pf * (Complex.I * cp)) =
        pf ^ 2 * ((b : ℂ) ^ 2 / (cm * cp) - cm * cp) := by
      field_simp [hcm_ne, hcp_ne]; ring_nf; simp [Complex.I_sq]; ring
    change pf * ((b : ℂ) / cm) * (pf * ((b : ℂ) / cp)) +
        pf * (Complex.I * cm) * (pf * (Complex.I * cp)) = 0
    rw [hpull, hprod_c]
    have habs_ne : ((|b| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hb)
    have h0 : (b : ℂ) ^ 2 / ((|b| : ℝ) : ℂ) - ((|b| : ℝ) : ℂ) = 0 := by
      field_simp [habs_ne]; ring_nf; exact_mod_cast (sub_eq_zero.mpr (sq_abs b).symm)
    rw [h0, mul_zero]

/-- For `ω ≠ 0` and `b = 0`, under Mathlib's totalized `x / 0 = 0`, one printed vector collapses to `0`
(`v_+ = 0` for `ω > 0`, `v_- = 0` for `ω < 0`), and `S A = diag(0, 1) ≠ I_2`. -/
theorem printed_v_b_zero {ω a : ℝ} (hω : ω ≠ 0) :
    ((0 < ω → vPrinted ω 0 true = 0) ∧ (ω < 0 → vPrinted ω 0 false = 0)) ∧
    specSumPrinted ω a 0 * blockA ω a 0 = !![0, 0; 0, 1] ∧
    specSumPrinted ω a 0 * blockA ω a 0 ≠ 1 := by
  have hpos : 0 < ω ^ 2 + 0 ^ 2 := by nlinarith [sq_pos_of_ne_zero hω]
  have hmu : csqrt ((Complex.I * (ω : ℂ)) ^ 2 - (0 : ℂ) ^ 2) = Complex.I * ((|ω| : ℝ) : ℂ) := by
    simpa [Real.sqrt_sq_eq_abs] using block_mu_eq hpos
  have hmu0 : csqrt ((Complex.I * (ω : ℂ)) ^ 2) = Complex.I * ((|ω| : ℝ) : ℂ) := by
    simpa using hmu
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hdenom : (a : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; exact hω this
  have hsq1 :
      (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ *
        starRingEnd ℂ ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹) *
        (csqrt (2 * (Complex.I * (ω : ℂ))) * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))) =
      1 := by
    have hnz : csqrt (2 * (Complex.I * (ω : ℂ))) ≠ 0 :=
      csqrt_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero hω_c))
    have hnz' : starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))) ≠ 0 := fun h =>
      hnz (by simpa using congrArg (starRingEnd ℂ) h)
    calc
      (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ *
          starRingEnd ℂ ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹) *
          (csqrt (2 * (Complex.I * (ω : ℂ))) * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))
        = ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ * csqrt (2 * (Complex.I * (ω : ℂ)))) *
          ((starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))⁻¹ *
            starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))) := by
              rw [map_inv₀]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hnz, inv_mul_cancel₀ hnz', mul_one]
  have hv_pos : 0 < ω → vPrinted ω 0 true = 0 := by
    intro hp; ext r; fin_cases r <;> simp [vPrinted, hmu0, abs_of_pos hp, csqrt_zero]
  have hv_neg : ω < 0 → vPrinted ω 0 false = 0 := by
    intro hn; ext r; fin_cases r <;> simp [vPrinted, hmu0, abs_of_neg hn, csqrt_zero]
  have hSA : specSumPrinted ω a 0 * blockA ω a 0 = !![0, 0; 0, 1] := by
    rcases lt_or_gt_of_ne hω with hn | hp
    · rw [specSumPrinted, hv_neg hn]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [houter, vPrinted, xiE, hmu0, abs_of_neg hn, blockA, Matrix.mul_apply,
          Fin.sum_univ_two, Complex.conj_I]
      rw [show (Complex.I * (ω : ℂ) + Complex.I * (ω : ℂ)) = 2 * (Complex.I * (ω : ℂ)) by ring]
      have hre :
          -((a : ℂ) + -(Complex.I * (ω : ℂ)))⁻¹ *
              ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ * (Complex.I * csqrt (2 * (Complex.I * (ω : ℂ)))) *
                ((starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))⁻¹ *
                  (Complex.I * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))))) *
              (-(Complex.I * (ω : ℂ)) + (a : ℂ)) =
          ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ *
              starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ *
              (csqrt (2 * (Complex.I * (ω : ℂ))) * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))) *
            (((a : ℂ) - Complex.I * (ω : ℂ))⁻¹ * ((a : ℂ) - Complex.I * (ω : ℂ))) := by
        rw [map_inv₀]; ring_nf; simp [Complex.I_sq]; ring
      rw [show -(((a : ℂ) + -(Complex.I * (ω : ℂ)))⁻¹ *
              ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ * (Complex.I * csqrt (2 * (Complex.I * (ω : ℂ)))) *
                ((starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))⁻¹ *
                  (Complex.I * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))))) *
              (-(Complex.I * (ω : ℂ)) + (a : ℂ))) =
            -((a : ℂ) + -(Complex.I * (ω : ℂ)))⁻¹ *
              ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ * (Complex.I * csqrt (2 * (Complex.I * (ω : ℂ)))) *
                ((starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))⁻¹ *
                  (Complex.I * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))))) *
              (-(Complex.I * (ω : ℂ)) + (a : ℂ)) by ring, hre, hsq1, inv_mul_cancel₀ hdenom, mul_one]
    · rw [specSumPrinted, hv_pos hp]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [houter, vPrinted, xiE, hmu0, abs_of_pos hp, blockA, Matrix.mul_apply,
          Fin.sum_univ_two, Complex.conj_I]
      rw [show (Complex.I * (ω : ℂ) + Complex.I * (ω : ℂ)) = 2 * (Complex.I * (ω : ℂ)) by ring]
      have hre :
          -((a : ℂ) - Complex.I * (ω : ℂ))⁻¹ *
              ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ * (Complex.I * csqrt (2 * (Complex.I * (ω : ℂ)))) *
                ((starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))⁻¹ *
                  (Complex.I * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))))) *
              (-(Complex.I * (ω : ℂ)) + (a : ℂ)) =
          ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ *
              starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ *
              (csqrt (2 * (Complex.I * (ω : ℂ))) * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))) *
            (((a : ℂ) - Complex.I * (ω : ℂ))⁻¹ * ((a : ℂ) - Complex.I * (ω : ℂ))) := by
        rw [map_inv₀]; ring_nf; simp [Complex.I_sq]; ring
      rw [show -(((a : ℂ) - Complex.I * (ω : ℂ))⁻¹ *
              ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ * (Complex.I * csqrt (2 * (Complex.I * (ω : ℂ)))) *
                ((starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))⁻¹ *
                  (Complex.I * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))))) *
              (-(Complex.I * (ω : ℂ)) + (a : ℂ))) =
            -((a : ℂ) - Complex.I * (ω : ℂ))⁻¹ *
              ((csqrt (2 * (Complex.I * (ω : ℂ))))⁻¹ * (Complex.I * csqrt (2 * (Complex.I * (ω : ℂ)))) *
                ((starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ)))))⁻¹ *
                  (Complex.I * starRingEnd ℂ (csqrt (2 * (Complex.I * (ω : ℂ))))))) *
              (-(Complex.I * (ω : ℂ)) + (a : ℂ)) by ring, hre, hsq1, inv_mul_cancel₀ hdenom, mul_one]
  refine ⟨⟨hv_pos, hv_neg⟩, hSA, ?_⟩
  rw [hSA]; intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

/-- **Singularity-free corrected orthonormal spectral resolution** valid for all `ω, a, b : ℝ`
with `ω^2 + b^2 > 0` (including `b = 0`, `ω < 0`, and `ω = 0, b ≠ 0`). -/
theorem corrected_u_orthonormal_spectral {ω a b : ℝ} (hpos : 0 < ω ^ 2 + b ^ 2) :
    (∀ p : Bool, blockA ω a b *ᵥ uReal ω b p = xiE ω a b p • uReal ω b p) ∧
    (∀ p q : Bool, hdot (uReal ω b p) (uReal ω b q) = if p = q then 1 else 0) ∧
    houter (uReal ω b true) (uReal ω b true) + houter (uReal ω b false) (uReal ω b false) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    xiE ω a b true • houter (uReal ω b true) (uReal ω b true) +
      xiE ω a b false • houter (uReal ω b false) (uReal ω b false) = blockA ω a b ∧
    ((xiE ω a b true)⁻¹ • houter (uReal ω b true) (uReal ω b true) +
      (xiE ω a b false)⁻¹ • houter (uReal ω b false) (uReal ω b false)) * blockA ω a b =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  set R : ℝ := Real.sqrt (ω ^ 2 + b ^ 2)
  set s : ℝ := if b < 0 then -1 else 1
  have hRpos : 0 < R := Real.sqrt_pos.mpr hpos
  have hR2 : R ^ 2 = ω ^ 2 + b ^ 2 := Real.sq_sqrt hpos.le
  have habs_le : |ω| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  have hRp_nn : 0 ≤ R + ω := by linarith [(abs_le.mp habs_le).1]
  have hRm_nn : 0 ≤ R - ω := by linarith [(abs_le.mp habs_le).2]
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsb : s * |b| = b := by
    dsimp [s]; split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have hprod_r : Real.sqrt (R + ω) * Real.sqrt (R - ω) = |b| := by
    rw [← Real.sqrt_mul hRp_nn,
      show (R + ω) * (R - ω) = |b| ^ 2 by rw [sq_abs]; linarith [hR2],
      Real.sqrt_sq (abs_nonneg b)]
  have hsprod : s * (Real.sqrt (R + ω) * Real.sqrt (R - ω)) = b := by rw [hprod_r, hsb]
  have hsq_p : Real.sqrt (R + ω) ^ 2 = R + ω := Real.sq_sqrt hRp_nn
  have hsq_m : Real.sqrt (R - ω) ^ 2 = R - ω := Real.sq_sqrt hRm_nn
  have hsq_2R : Real.sqrt (2 * R) ^ 2 = 2 * R := Real.sq_sqrt (by linarith)
  have h2R_ne : (Real.sqrt (2 * R) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hmu : csqrt ((Complex.I * (ω : ℂ)) ^ 2 - (b : ℂ) ^ 2) = Complex.I * (R : ℂ) :=
    block_mu_eq hpos
  have hsq_p_c : (Real.sqrt (R + ω) : ℂ) ^ 2 = (R : ℂ) + (ω : ℂ) := by exact_mod_cast hsq_p
  have hsq_m_c : (Real.sqrt (R - ω) : ℂ) ^ 2 = (R : ℂ) - (ω : ℂ) := by exact_mod_cast hsq_m
  have hsq_2R_c : (Real.sqrt (2 * R) : ℂ) ^ 2 = 2 * (R : ℂ) := by exact_mod_cast hsq_2R
  have hs_sq_c : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs_sq
  have hsprod_c : (s : ℂ) * ((Real.sqrt (R + ω) : ℂ) * (Real.sqrt (R - ω) : ℂ)) = (b : ℂ) := by
    exact_mod_cast hsprod
  have hofR : ∀ x y : ℝ, ((x + y : ℝ) : ℂ) = (x : ℂ) + (y : ℂ) := Complex.ofReal_add
  have heig : ∀ p : Bool, blockA ω a b *ᵥ uReal ω b p = xiE ω a b p • uReal ω b p := by
    intro p; cases p <;> ext r <;> fin_cases r <;>
      simp only [blockA, uReal, xiE, hmu, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        ite_true, Bool.false_eq_true, ite_false, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_inv, show Real.sqrt (ω ^ 2 + b ^ 2) = R from rfl,
        show (if b < 0 then (-1 : ℝ) else 1) = s from rfl] <;>
      field_simp [h2R_ne]
    · have h1 : (b : ℂ) * (Real.sqrt (R + ω) : ℂ) =
          (s : ℂ) * ((R : ℂ) + (ω : ℂ)) * (Real.sqrt (R - ω) : ℂ) := by
        rw [← hsprod_c, ← hsq_p_c]; ring
      linear_combination Complex.I * h1
    · have h1 : (b : ℂ) * ((s : ℂ) * (Real.sqrt (R - ω) : ℂ)) =
          ((R : ℂ) - (ω : ℂ)) * (Real.sqrt (R + ω) : ℂ) := by
        rw [← hsprod_c, ← hsq_m_c]
        linear_combination (Real.sqrt (R - ω) : ℂ) ^ 2 * (Real.sqrt (R + ω) : ℂ) * hs_sq_c
      linear_combination -Complex.I * h1
    · have h1 : (b : ℂ) * (Real.sqrt (R - ω) : ℂ) =
          (s : ℂ) * ((R : ℂ) - (ω : ℂ)) * (Real.sqrt (R + ω) : ℂ) := by
        rw [← hsprod_c, ← hsq_m_c]; ring
      linear_combination Complex.I * h1
    · have h1 : (b : ℂ) * ((s : ℂ) * (Real.sqrt (R + ω) : ℂ)) =
          ((R : ℂ) + (ω : ℂ)) * (Real.sqrt (R - ω) : ℂ) := by
        rw [← hsprod_c, ← hsq_p_c]
        linear_combination (Real.sqrt (R + ω) : ℂ) ^ 2 * (Real.sqrt (R - ω) : ℂ) * hs_sq_c
      linear_combination Complex.I * h1
  have horth : ∀ p q : Bool, hdot (uReal ω b p) (uReal ω b q) = if p = q then 1 else 0 := by
    intro p q; cases p <;> cases q <;>
      simp only [hdot, uReal, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, ite_true, Bool.false_eq_true, ite_false,
        map_mul, map_inv₀, map_neg, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_inv, one_div, Bool.true_eq_false, show Real.sqrt (ω ^ 2 + b ^ 2) = R from rfl,
        show (if b < 0 then (-1 : ℝ) else 1) = s from rfl] <;>
      field_simp [h2R_ne]
    · linear_combination (Real.sqrt (R - ω) : ℂ) ^ 2 * hs_sq_c + hsq_p_c + hsq_m_c - hsq_2R_c
    · linear_combination -((Real.sqrt (R + ω) : ℂ) * (Real.sqrt (R - ω) : ℂ)) * hs_sq_c
    · linear_combination -((Real.sqrt (R + ω) : ℂ) * (Real.sqrt (R - ω) : ℂ)) * hs_sq_c
    · linear_combination (Real.sqrt (R + ω) : ℂ) ^ 2 * hs_sq_c + hsq_p_c + hsq_m_c - hsq_2R_c
  have hcomp :
      houter (uReal ω b true) (uReal ω b true) + houter (uReal ω b false) (uReal ω b false) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [houter, uReal, Matrix.add_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq, ite_true, Bool.false_eq_true, ite_false,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        map_mul, map_inv₀, map_neg, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_inv, one_div, show Real.sqrt (ω ^ 2 + b ^ 2) = R from rfl,
        show (if b < 0 then (-1 : ℝ) else 1) = s from rfl] <;>
      field_simp [h2R_ne]
    · linear_combination ((Real.sqrt (R + ω) : ℂ) ^ 2 + (Real.sqrt (R - ω) : ℂ) ^ 2) * hs_sq_c +
        hsq_p_c + hsq_m_c - hsq_2R_c
    · ring
    · ring
    · linear_combination hsq_p_c + hsq_m_c - hsq_2R_c
  have hspec :
      xiE ω a b true • houter (uReal ω b true) (uReal ω b true) +
        xiE ω a b false • houter (uReal ω b false) (uReal ω b false) = blockA ω a b := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [houter, uReal, xiE, hmu, blockA, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        ite_true, Bool.false_eq_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, map_mul, map_inv₀, map_neg, Complex.conj_ofReal, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_inv, one_div, show Real.sqrt (ω ^ 2 + b ^ 2) = R from rfl,
        show (if b < 0 then (-1 : ℝ) else 1) = s from rfl] <;>
      field_simp [h2R_ne]
    · linear_combination
        (((a : ℂ) + Complex.I * (R : ℂ)) * (Real.sqrt (R + ω) : ℂ) ^ 2 +
         ((a : ℂ) - Complex.I * (R : ℂ)) * (Real.sqrt (R - ω) : ℂ) ^ 2) * hs_sq_c +
        ((a : ℂ) + Complex.I * (R : ℂ)) * hsq_p_c +
        ((a : ℂ) - Complex.I * (R : ℂ)) * hsq_m_c -
        ((a : ℂ) + Complex.I * (ω : ℂ)) * hsq_2R_c
    · linear_combination 2 * Complex.I * (R : ℂ) * hsprod_c - Complex.I * (b : ℂ) * hsq_2R_c
    · linear_combination 2 * Complex.I * (R : ℂ) * hsprod_c - Complex.I * (b : ℂ) * hsq_2R_c
    · linear_combination
        ((a : ℂ) + Complex.I * (R : ℂ)) * hsq_m_c +
        ((a : ℂ) - Complex.I * (R : ℂ)) * hsq_p_c -
        ((a : ℂ) - Complex.I * (ω : ℂ)) * hsq_2R_c
  have hxi_t_ne : xiE ω a b true ≠ 0 := by
    intro h; simp [xiE, hmu] at h
    have := congrArg Complex.im h; simp at this; linarith
  have hxi_f_ne : xiE ω a b false ≠ 0 := by
    intro h; simp [xiE, hmu] at h
    have := congrArg Complex.im h; simp at this; linarith
  have hinv :
      ((xiE ω a b true)⁻¹ • houter (uReal ω b true) (uReal ω b true) +
        (xiE ω a b false)⁻¹ • houter (uReal ω b false) (uReal ω b false)) * blockA ω a b = 1 := by
    have hmul : ∀ p : Bool, houter (uReal ω b p) (uReal ω b p) * blockA ω a b =
        xiE ω a b p • houter (uReal ω b p) (uReal ω b p) := by
      intro p
      have hA_symm : (blockA ω a b)ᴴ = (2 * (a : ℂ)) • 1 - blockA ω a b := by
        have ⟨hAdj, _, _, _, _⟩ := blockA_normal_and_inv (a := a) hpos
        rw [hAdj]; ext i j; fin_cases i <;> fin_cases j <;> simp [blockA] <;> ring
      have hAdj_u : (blockA ω a b)ᴴ *ᵥ uReal ω b p = starRingEnd ℂ (xiE ω a b p) • uReal ω b p := by
        rw [hA_symm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig p]
        cases p <;> ext r <;> simp [xiE, hmu, Complex.conj_ofReal, Complex.conj_I] <;> ring
      ext i j
      simp only [Matrix.mul_apply, houter, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
      have hsum :
          uReal ω b p i * starRingEnd ℂ (uReal ω b p 0) * blockA ω a b 0 j +
            uReal ω b p i * starRingEnd ℂ (uReal ω b p 1) * blockA ω a b 1 j =
          uReal ω b p i * starRingEnd ℂ (((blockA ω a b)ᴴ *ᵥ uReal ω b p) j) := by
        simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          map_add, map_mul]; ring
      rw [hsum, hAdj_u]; simp [mul_left_comm, mul_comm]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hmul true, hmul false,
      smul_smul, smul_smul, inv_mul_cancel₀ hxi_t_ne, inv_mul_cancel₀ hxi_f_ne,
      one_smul, one_smul, hcomp]
  exact ⟨heig, horth, hcomp, hspec, hinv⟩

/-- Replacing `1 / csqrt (2 λ)` by `1 / csqrt (2 μ)` (modulus `1 / √(2 R)`) in `eq:eigenv`
restores exact unit norm and makes each nonzero-mode 2×2 block of `spectralsum:complexmass`
an exact inverse (`S_fix * blockA = 1`) for all `ω ≠ 0, b ≠ 0`. -/
theorem corrected_v_prefactor {ω a b : ℝ} (hω : ω ≠ 0) (hb : b ≠ 0) :
    let S_fix :=
      (xiE ω a b true)⁻¹ • houter (vFixedPref ω b true) (vFixedPref ω b true) +
      (xiE ω a b false)⁻¹ • houter (vFixedPref ω b false) (vFixedPref ω b false)
    hdot (vFixedPref ω b true) (vFixedPref ω b true) = 1 ∧
    hdot (vFixedPref ω b false) (vFixedPref ω b false) = 1 ∧
    hdot (vFixedPref ω b true) (vFixedPref ω b false) = 0 ∧
    S_fix * blockA ω a b = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro S_fix
  have hpos : 0 < ω ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero hω, sq_nonneg b]
  set R : ℝ := Real.sqrt (ω ^ 2 + b ^ 2)
  have hRpos : 0 < R := Real.sqrt_pos.mpr hpos
  have hωabs : 0 < |ω| := abs_pos.mpr hω
  have hmu : csqrt ((Complex.I * (ω : ℂ)) ^ 2 - (b : ℂ) ^ 2) = Complex.I * (R : ℂ) :=
    block_mu_eq hpos
  set c : ℂ := csqrt (2 * (Complex.I * (ω : ℂ))) / csqrt (2 * (Complex.I * (R : ℂ)))
  have hrel : ∀ p : Bool, vFixedPref ω b p = c • vPrinted ω b p := by
    intro p
    have hcs : csqrt (2 * (Complex.I * (ω : ℂ))) ≠ 0 :=
      csqrt_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)))
    have hcm_r : csqrt (2 * (Complex.I * (R : ℂ))) ≠ 0 :=
      csqrt_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hRpos.ne')))
    rw [← mul_assoc] at hcs hcm_r
    ext r; fin_cases r <;>
      simp only [vFixedPref, vPrinted, c, hmu, Pi.smul_apply, smul_eq_mul,
        Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_assoc] <;>
      field_simp [hcs, hcm_r]
  have hc_nsq : Complex.normSq c = |ω| / R := by
    dsimp [c]
    rw [map_div₀, normSq_csqrt, normSq_csqrt, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hRpos.le]
    simp [mul_div_mul_left]
  have hc_mul : starRingEnd ℂ c * c = ((|ω| / R : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, hc_nsq]
  have ⟨hfac_eq, _, _, _, horth_tf, _, hnorm_t, hnorm_f, _, hSA, _⟩ :=
    printed_v_properties (a := a) hω hb
  have hscale : ∀ p q : Bool,
      hdot (vFixedPref ω b p) (vFixedPref ω b q) =
        ((|ω| / R : ℝ) : ℂ) * hdot (vPrinted ω b p) (vPrinted ω b q) := by
    intro p q; rw [hrel p, hrel q]
    simp only [hdot, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, map_mul]
    linear_combination (starRingEnd ℂ (vPrinted ω b p 0) * vPrinted ω b q 0 +
      starRingEnd ℂ (vPrinted ω b p 1) * vPrinted ω b q 1) * hc_mul
  have hcancel : ((|ω| / R : ℝ) : ℂ) * ((R / |ω| : ℝ) : ℂ) = 1 := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hωabs.ne', Complex.ofReal_ne_zero.mpr hRpos.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hscale, hnorm_t, hfac_eq, hcancel]
  · rw [hscale, hnorm_f, hfac_eq, hcancel]
  · rw [hscale, horth_tf, mul_zero]
  · have hS_rel : S_fix = ((|ω| / R : ℝ) : ℂ) • specSumPrinted ω a b := by
      dsimp [S_fix, specSumPrinted]
      have ho : ∀ p : Bool,
          houter (vFixedPref ω b p) (vFixedPref ω b p) =
            ((|ω| / R : ℝ) : ℂ) • houter (vPrinted ω b p) (vPrinted ω b p) := by
        intro p; rw [hrel p]; ext i j
        simp only [houter, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, map_mul]
        linear_combination (vPrinted ω b p i * starRingEnd ℂ (vPrinted ω b p j)) * hc_mul
      rw [ho true, ho false]
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    rw [hS_rel, Matrix.smul_mul, hSA, hfac_eq, smul_smul, hcancel, one_smul]

/-- Explicit numerical witness at `ω = 3, a = 1, b = 4` (`R = 5`, `||v_±||^2 = 5/3`,
`S A = (5/3) I_2`, and corrected `u_+ = [2/√5, 1/√5], u_- = [-1/√5, 2/√5]`). -/
theorem witness_3_1_4 :
    hdot (vPrinted 3 4 true) (vPrinted 3 4 true) = (5 : ℂ) / 3 ∧
    hdot (vPrinted 3 4 false) (vPrinted 3 4 false) = (5 : ℂ) / 3 ∧
    hdot (vPrinted 3 4 true) (vPrinted 3 4 false) = 0 ∧
    specSumPrinted 3 1 4 * blockA 3 1 4 = ((5 : ℂ) / 3) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    uReal 3 4 true = ![2 / (Real.sqrt 5 : ℂ), 1 / (Real.sqrt 5 : ℂ)] ∧
    uReal 3 4 false = ![-1 / (Real.sqrt 5 : ℂ), 2 / (Real.sqrt 5 : ℂ)] := by
  have ⟨hfac, _, _, _, horth, _, hnt, hnf, _, hSA, _⟩ :=
    printed_v_properties (ω := 3) (a := 1) (b := 4) (by norm_num) (by norm_num)
  have h5 : Real.sqrt ((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfac_val : Real.sqrt (1 + (4 : ℝ) ^ 2 / ‖Complex.I * ((3 : ℝ) : ℂ)‖ ^ 2) = 5 / 3 := by
    rw [hfac, h5]; norm_num
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr5 : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h10 : Real.sqrt (2 * 5) = Real.sqrt 2 * Real.sqrt 5 := Real.sqrt_mul (by norm_num) 5
  have h8 : Real.sqrt (5 + 3) = 2 * Real.sqrt 2 := by
    rw [show (5 : ℝ) + 3 = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt (5 - 3) = Real.sqrt 2 := by norm_num
  refine ⟨?_, ?_, horth, ?_, ?_, ?_⟩
  · rw [hnt, hfac_val]; norm_num
  · rw [hnf, hfac_val]; norm_num
  · rw [hSA, hfac_val]; norm_num
  · ext r; fin_cases r <;>
      simp [uReal, h5, h10, h8, h2] <;> norm_num <;> field_simp [hr2, hr5]
  · ext r; fin_cases r <;>
      simp [uReal, h5, h10, h8, h2] <;> norm_num <;> field_simp [hr2, hr5]

/-! ## Part 2: Euclidean chiral Clifford matrices and non-Abelian Pauli curvature term -/

/-- Hermitian Euclidean chiral gamma matrices `γ^E_m = [[0, -i σ^E_m], [i σ̄^E_m, 0]]` with
`σ^E = (I_2, -i τ_1, -i τ_2, -i τ_3)` and `σ̄^E = (I_2, i τ_1, i τ_2, i τ_3)` (unitarily
equivalent to `CPlimits.tex` L478–487, which uses `σ^E = (τ⃗, i I_2)` and `σ̄^E = (τ⃗, -i I_2)`,
via `γ_here = U† γ_source U` with `U = diag(I_2, -i I_2)` and relabeling `(4, 1, 2, 3) ↦ (0, 1, 2, 3)`). -/
def gammaE : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, -Complex.I, 0; 0, 0, 0, -Complex.I; Complex.I, 0, 0, 0; 0, Complex.I, 0, 0]
  | 1 => !![0, 0, 0, -1; 0, 0, -1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
  | 2 => !![0, 0, 0, Complex.I; 0, 0, -Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
  | 3 => !![0, 0, -1, 0; 0, 0, 0, 1; -1, 0, 0, 0; 0, 1, 0, 0]

/-- Chiral matrix `γ^5 = diag(-I_2, I_2)` (`L482–485`). -/
def gamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

lemma gammaE_herm (m : Fin 4) : (gammaE m)ᴴ = gammaE m := by
  fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gammaE, Matrix.conjTranspose_apply, Complex.conj_I]

lemma gamma5_herm : gamma5ᴴ = gamma5 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gamma5, Matrix.conjTranspose_apply]

lemma gammaE_anticomm (m n : Fin 4) :
    gammaE m * gammaE n + gammaE n * gammaE m =
      if m = n then (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0 := by
  fin_cases m <;> fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [gammaE, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_four, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
      ite_true, ite_false, smul_eq_mul] <;>
    norm_num [Complex.I_sq]

lemma gamma5_anticomm (m : Fin 4) : gammaE m * gamma5 + gamma5 * gammaE m = 0 := by
  fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gammaE, gamma5, Matrix.mul_apply, Fin.sum_univ_four]

lemma gamma5_sq : gamma5 * gamma5 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [gamma5, Matrix.mul_apply, Fin.sum_univ_four]

lemma gammaE_prod_eq_gamma5 : gammaE 0 * gammaE 1 * gammaE 2 * gammaE 3 = gamma5 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [gammaE, gamma5, Matrix.mul_apply, Fin.sum_univ_four, Complex.I_sq]

section AlgebraCurvature

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Tensor embedding `M ⊗ r` in `Matrix (Fin 4) (Fin 4) R`. -/
def tens (M : Matrix (Fin 4) (Fin 4) ℂ) (r : R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => M i j • r

lemma tens_mul (M N : Matrix (Fin 4) (Fin 4) ℂ) (r s : R) :
    tens M r * tens N s = tens (M * N) (r * s) := by
  ext i j
  simp only [tens, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => smul_mul_smul_comm _ _ _ _

lemma tens_add_left (M N : Matrix (Fin 4) (Fin 4) ℂ) (r : R) :
    tens (M + N) r = tens M r + tens N r := by
  ext i j; simp [tens, add_smul]

lemma tens_sub_left (M N : Matrix (Fin 4) (Fin 4) ℂ) (r : R) :
    tens (M - N) r = tens M r - tens N r := by
  ext i j; simp [tens, sub_smul]

lemma tens_smul_left (c : ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) (r : R) :
    tens (c • M) r = c • tens M r := by
  ext i j; simp [tens, smul_smul]

lemma tens_smul_right (M : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ) (r : R) :
    tens M (c • r) = c • tens M r := by
  ext i j; simp [tens, smul_smul, mul_comm]

lemma tens_one : tens (1 : Matrix (Fin 4) (Fin 4) ℂ) (1 : R) = 1 := by
  ext i j; by_cases h : i = j <;> simp [tens, Matrix.one_apply, h]

/-- Abstract Euclidean Dirac slash `Dslash = ∑_m γ^E_m ⊗ D_m` over any associative `ℂ`-algebra `R`. -/
def diracSlash (D : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  ∑ m : Fin 4, tens (gammaE m) (D m)

/-- Curvature `F_{mn} = i (D_m D_n - D_n D_m)` corresponding to `[D_m, D_n] = -i F_{mn}`. -/
def curvF (D : Fin 4 → R) (m n : Fin 4) : R :=
  Complex.I • (D m * D n - D n * D m)

/-- Commutator form of the Pauli term: `(i/4) ∑_{m,n} [γ^E_m, γ^E_n] ⊗ F_{mn}`. -/
def pauliComm (F : Fin 4 → Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  (Complex.I / 4) • ∑ m : Fin 4, ∑ n : Fin 4,
    tens (gammaE m * gammaE n - gammaE n * gammaE m) (F m n)

/-- Product form of the Pauli term: `(i/2) ∑_{m,n} (γ^E_m γ^E_n) ⊗ F_{mn}`. -/
def pauliProd (F : Fin 4 → Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  (Complex.I / 2) • ∑ m : Fin 4, ∑ n : Fin 4,
    tens (gammaE m * gammaE n) (F m n)

/-- Chiral mass operator `M_+(m, α) = Dslash + m (cos α I_4 + i sin α γ^5) ⊗ 1`. -/
def massOpPlus (D : Fin 4 → R) (m α : ℂ) : Matrix (Fin 4) (Fin 4) R :=
  diracSlash D + tens (m • (Complex.cos α • 1 + (Complex.I * Complex.sin α) • gamma5)) 1

/-- Algebraic partner `M_-(m, α) = -Dslash + m (cos α I_4 - i sin α γ^5) ⊗ 1`. -/
def massOpMinus (D : Fin 4 → R) (m α : ℂ) : Matrix (Fin 4) (Fin 4) R :=
  -diracSlash D + tens (m • (Complex.cos α • 1 - (Complex.I * Complex.sin α) • gamma5)) 1

/-- Exact factorization for all `m, α : ℂ`:
`M_+(m, α) M_-(m, α) = M_-(m, α) M_+(m, α) = -Dslash^2 + m^2 I_4`. -/
theorem dirac_product_eq (D : Fin 4 → R) (m α : ℂ) :
    massOpPlus D m α * massOpMinus D m α =
      -(diracSlash D * diracSlash D) + (m ^ 2) • (1 : Matrix (Fin 4) (Fin 4) R) ∧
    massOpMinus D m α * massOpPlus D m α =
      -(diracSlash D * diracSlash D) + (m ^ 2) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  set Ep : Matrix (Fin 4) (Fin 4) ℂ := Complex.cos α • 1 + (Complex.I * Complex.sin α) • gamma5
  set Em : Matrix (Fin 4) (Fin 4) ℂ := Complex.cos α • 1 - (Complex.I * Complex.sin α) • gamma5
  have hEpm : Ep * Em = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ep, Em, gamma5, Matrix.mul_apply, Fin.sum_univ_four] <;>
      try (ring_nf; simp only [Complex.I_sq]; linear_combination Complex.cos_sq_add_sin_sq α)
  have hEmp : Em * Ep = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ep, Em, gamma5, Matrix.mul_apply, Fin.sum_univ_four] <;>
      try (ring_nf; simp only [Complex.I_sq]; linear_combination Complex.cos_sq_add_sin_sq α)
  have hswap_p : ∀ k : Fin 4, gammaE k * Ep = Em * gammaE k := by
    intro k; have ha := gamma5_anticomm k
    have hga : gammaE k * gamma5 = -(gamma5 * gammaE k) := eq_neg_of_add_eq_zero_left ha
    dsimp [Ep, Em]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hga, smul_neg, sub_eq_add_neg]
  have hswap_m : ∀ k : Fin 4, gammaE k * Em = Ep * gammaE k := by
    intro k; have ha := gamma5_anticomm k
    have hga : gammaE k * gamma5 = -(gamma5 * gammaE k) := eq_neg_of_add_eq_zero_left ha
    dsimp [Ep, Em]
    simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, hga, smul_neg, sub_neg_eq_add]
  have hDswap_p : diracSlash D * tens (m • Em) 1 = tens (m • Ep) 1 * diracSlash D := by
    unfold diracSlash
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tens_mul, tens_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, hswap_m k]
  have hDswap_m : diracSlash D * tens (m • Ep) 1 = tens (m • Em) 1 * diracSlash D := by
    unfold diracSlash
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tens_mul, tens_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, hswap_p k]
  have ht_pm : tens (m • Ep) (1 : R) * tens (m • Em) 1 = (m ^ 2) • 1 := by
    rw [tens_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEpm, ← sq,
      tens_smul_left, tens_one]
  have ht_mp : tens (m • Em) (1 : R) * tens (m • Ep) 1 = (m ^ 2) • 1 := by
    rw [tens_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hEmp, ← sq,
      tens_smul_left, tens_one]
  constructor
  · change (diracSlash D + tens (m • Ep) 1) * (-diracSlash D + tens (m • Em) 1) = _
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_neg,
      hDswap_p, ht_pm]
    abel
  · change (-diracSlash D + tens (m • Em) 1) * (diracSlash D + tens (m • Ep) 1) = _
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.neg_mul, Matrix.neg_mul,
      hDswap_m, ht_mp]
    abel

/-- For any antisymmetric `F`, `pauliComm F = pauliProd F`. -/
lemma pauliComm_eq_pauliProd {F : Fin 4 → Fin 4 → R} (hanti : ∀ m n, F m n = -F n m) :
    pauliComm F = pauliProd F := by
  unfold pauliComm pauliProd
  have hsum :
      ∑ m : Fin 4, ∑ n : Fin 4, tens (gammaE m * gammaE n - gammaE n * gammaE m) (F m n) =
        (2 : ℂ) • ∑ m : Fin 4, ∑ n : Fin 4, tens (gammaE m * gammaE n) (F m n) := by
    have hsplit :
        ∑ m : Fin 4, ∑ n : Fin 4, tens (gammaE m * gammaE n - gammaE n * gammaE m) (F m n) =
          (∑ m : Fin 4, ∑ n : Fin 4, tens (gammaE m * gammaE n) (F m n)) -
          (∑ m : Fin 4, ∑ n : Fin 4, tens (gammaE n * gammaE m) (F m n)) := by
      simp_rw [tens_sub_left, Finset.sum_sub_distrib]
    rw [hsplit]
    have hswap :
        ∑ m : Fin 4, ∑ n : Fin 4, tens (gammaE n * gammaE m) (F m n) =
          -(∑ m : Fin 4, ∑ n : Fin 4, tens (gammaE m * gammaE n) (F m n)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hanti m n]; ext i j; simp [tens]
    rw [hswap, sub_neg_eq_add, two_smul]
  rw [hsum, smul_smul]; congr 1; ring

/-- **Exact Pauli / chromomagnetic curvature identity (`ANOM-001-14`, defect 2):**
`-(Dslash^2) = -(∑_m D_m^2) I_4 + (i/4) ∑_{m,n} [γ^E_m, γ^E_n] ⊗ F_{mn}`
`            = -(∑_m D_m^2) I_4 + (i/2) ∑_{m,n} (γ^E_m γ^E_n) ⊗ F_{mn}`. -/
theorem dirac_pauli_identity (D : Fin 4 → R) :
    -(diracSlash D * diracSlash D) =
      tens 1 (-(∑ m : Fin 4, D m * D m)) + pauliComm (curvF D) ∧
    -(diracSlash D * diracSlash D) =
      tens 1 (-(∑ m : Fin 4, D m * D m)) + pauliProd (curvF D) := by
  have hanti : ∀ m n, curvF D m n = -curvF D n m := by
    intro m n; unfold curvF; rw [← smul_neg]; congr 1; abel
  have hcomm_sum :
      diracSlash D * diracSlash D =
        tens 1 (∑ m : Fin 4, D m * D m) - pauliComm (curvF D) := by
    have hexp : diracSlash D * diracSlash D =
        ∑ m : Fin 4, ∑ n : Fin 4, tens (gammaE m * gammaE n) (D m * D n) := by
      unfold diracSlash
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => tens_mul _ _ _ _
    have hsplit : ∀ m n : Fin 4,
        gammaE m * gammaE n =
          (if m = n then (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0) +
          ((1 : ℂ) / 2) • (gammaE m * gammaE n - gammaE n * gammaE m) := by
      intro m n
      have ha := gammaE_anticomm m n
      by_cases h : m = n
      · subst h; simp only [if_true] at ha ⊢
        ext i j; have hij := congrFun (congrFun ha i) j; simp at hij ⊢; linear_combination hij / 2
      · simp only [if_neg h] at ha ⊢
        ext i j; have hij := congrFun (congrFun ha i) j; simp at hij ⊢; linear_combination hij / 2
    rw [hexp]
    have hdiag :
        ∑ m : Fin 4, ∑ n : Fin 4,
          tens (if m = n then (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0) (D m * D n) =
        tens 1 (∑ m : Fin 4, D m * D m) := by
      ext i j
      simp only [Matrix.sum_apply, tens, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm; simp [hnm.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    have hoff :
        ∑ m : Fin 4, ∑ n : Fin 4,
          tens (((1 : ℂ) / 2) • (gammaE m * gammaE n - gammaE n * gammaE m)) (D m * D n) =
        -pauliComm (curvF D) := by
      have hswap :
          ∑ m : Fin 4, ∑ n : Fin 4,
            tens (gammaE m * gammaE n - gammaE n * gammaE m) (D n * D m) =
          -(∑ m : Fin 4, ∑ n : Fin 4,
            tens (gammaE m * gammaE n - gammaE n * gammaE m) (D m * D n)) := by
        rw [Finset.sum_comm]
        ext i j
        simp only [Matrix.sum_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
        simp only [tens, Matrix.sub_apply, sub_smul, neg_sub]
      have h2 :
          ∑ m : Fin 4, ∑ n : Fin 4,
            tens (gammaE m * gammaE n - gammaE n * gammaE m) (D m * D n - D n * D m) =
          (2 : ℂ) • ∑ m : Fin 4, ∑ n : Fin 4,
            tens (gammaE m * gammaE n - gammaE n * gammaE m) (D m * D n) := by
        have hsub :
            ∑ m : Fin 4, ∑ n : Fin 4,
              tens (gammaE m * gammaE n - gammaE n * gammaE m) (D m * D n - D n * D m) =
            (∑ m : Fin 4, ∑ n : Fin 4,
              tens (gammaE m * gammaE n - gammaE n * gammaE m) (D m * D n)) -
            (∑ m : Fin 4, ∑ n : Fin 4,
              tens (gammaE m * gammaE n - gammaE n * gammaE m) (D n * D m)) := by
          ext i j; simp [tens, smul_sub, Finset.sum_sub_distrib]
        rw [hsub, hswap, sub_neg_eq_add, two_smul]
      have h1 :
          ∑ m : Fin 4, ∑ n : Fin 4,
            tens (((1 : ℂ) / 2) • (gammaE m * gammaE n - gammaE n * gammaE m)) (D m * D n) =
          ((1 : ℂ) / 4) • ∑ m : Fin 4, ∑ n : Fin 4,
            tens (gammaE m * gammaE n - gammaE n * gammaE m) (D m * D n - D n * D m) := by
        rw [h2, smul_smul]
        simp_rw [tens_smul_left, ← Finset.smul_sum]
        norm_num
      rw [h1]; unfold pauliComm curvF
      simp_rw [tens_smul_right, ← Finset.smul_sum, smul_smul]
      rw [← neg_smul]; congr 1
      ring_nf; simp [Complex.I_sq]; ring
    have hsplit_sum :
        ∑ m : Fin 4, ∑ n : Fin 4, tens (gammaE m * gammaE n) (D m * D n) =
          (∑ m : Fin 4, ∑ n : Fin 4,
            tens (if m = n then (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0) (D m * D n)) +
          (∑ m : Fin 4, ∑ n : Fin 4,
            tens (((1 : ℂ) / 2) • (gammaE m * gammaE n - gammaE n * gammaE m)) (D m * D n)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← tens_add_left, ← hsplit m n]
    rw [hsplit_sum, hdiag, hoff, sub_eq_add_neg]
  have h1 : -(diracSlash D * diracSlash D) =
      tens 1 (-(∑ m : Fin 4, D m * D m)) + pauliComm (curvF D) := by
    rw [hcomm_sum, neg_sub, sub_eq_add_neg, add_comm]
    congr 1; ext i j; simp [tens]
  exact ⟨h1, by rwa [pauliComm_eq_pauliProd hanti] at h1⟩

/-- Gauge-field curvature sign check: for `D_m = ∂_m - i A_m` with `[∂_m, ∂_n] = 0` and
`[∂_m, A_n] = dA_{mn}`, we get `i [D_m, D_n] = dA_{mn} - dA_{nm} - i [A_m, A_n]`. -/
theorem curvature_gauge_eq (d A : Fin 4 → R) (dA : Fin 4 → Fin 4 → R)
    (hdd : ∀ m n, d m * d n - d n * d m = 0)
    (hdA : ∀ m n, d m * A n - A n * d m = dA m n) :
    ∀ m n : Fin 4,
      curvF (fun k => d k - Complex.I • A k) m n =
        dA m n - dA n m - Complex.I • (A m * A n - A n * A m) := by
  intro m n
  unfold curvF
  have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
  have hcomm :
      (d m - Complex.I • A m) * (d n - Complex.I • A n) -
        (d n - Complex.I • A n) * (d m - Complex.I • A m) =
      (d m * d n - d n * d m) -
        Complex.I • ((d m * A n - A n * d m) - (d n * A m - A m * d n)) +
        (Complex.I * Complex.I) • (A m * A n - A n * A m) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    abel
  rw [hcomm, hdd m n, hdA m n, hdA n m, hI2]
  simp only [zero_sub, neg_one_smul, smul_add, smul_neg, smul_smul, hI2]
  abel

/-- Explicit 6-pair reduction of `pauliProd F` for antisymmetric `F`. -/
lemma pauliProd_eq_six {F : Fin 4 → Fin 4 → R} (hanti : ∀ m n, F m n = -F n m) :
    pauliProd F =
      Complex.I • (tens (gammaE 0 * gammaE 1) (F 0 1) + tens (gammaE 0 * gammaE 2) (F 0 2) +
        tens (gammaE 0 * gammaE 3) (F 0 3) + tens (gammaE 1 * gammaE 2) (F 1 2) +
        tens (gammaE 1 * gammaE 3) (F 1 3) + tens (gammaE 2 * gammaE 3) (F 2 3)) := by
  have hdiag : ∀ m : Fin 4, F m m = 0 := fun m => by
    have : (2 : ℂ) • F m m = 0 := by rw [two_smul]; nth_rw 1 [hanti m m]; exact neg_add_cancel _
    have := congrArg (fun x : R => ((2 : ℂ)⁻¹) • x) this
    simpa [smul_smul] using this
  have hpair : ∀ m n : Fin 4, tens (gammaE n * gammaE m) (F n m) = tens (gammaE m * gammaE n) (F m n) := by
    intro m n
    by_cases h : m = n
    · subst h; rfl
    · have ha : gammaE n * gammaE m = -(gammaE m * gammaE n) := by
        have := gammaE_anticomm m n; simp [h] at this; exact eq_neg_of_add_eq_zero_right this
      rw [ha, hanti n m]; ext i j; simp [tens]
  unfold pauliProd
  simp only [Fin.sum_univ_four, hdiag, tens, smul_zero]
  change (Complex.I / 2) • _ = _
  ext i j
  have h01 := congrFun (congrFun (hpair 0 1) i) j
  have h02 := congrFun (congrFun (hpair 0 2) i) j
  have h03 := congrFun (congrFun (hpair 0 3) i) j
  have h12 := congrFun (congrFun (hpair 1 2) i) j
  have h13 := congrFun (congrFun (hpair 1 3) i) j
  have h23 := congrFun (congrFun (hpair 2 3) i) j
  simp only [tens] at h01 h02 h03 h12 h13 h23 ⊢
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, h01, h02, h03, h12, h13, h23,
    tens, smul_zero]
  have htwo : ∀ x : R, (Complex.I / 2 : ℂ) • (x + x) = Complex.I • x := fun x => by
    rw [← two_smul ℂ x, smul_smul]; congr 1; ring
  rw [← htwo]; congr 1; abel

/-- For any antisymmetric curvature `F`, `pauliProd F = 0 ↔ ∀ m n, F m n = 0`. -/
theorem pauli_eq_zero_iff {F : Fin 4 → Fin 4 → R} (hanti : ∀ m n, F m n = -F n m) :
    pauliProd F = 0 ↔ ∀ m n : Fin 4, F m n = 0 := by
  have hdiag : ∀ m : Fin 4, F m m = 0 := fun m => by
    have : (2 : ℂ) • F m m = 0 := by rw [two_smul]; nth_rw 1 [hanti m m]; exact neg_add_cancel _
    have := congrArg (fun x : R => ((2 : ℂ)⁻¹) • x) this
    simpa [smul_smul] using this
  constructor
  · intro h0
    rw [pauliProd_eq_six hanti] at h0
    have he := fun a b : Fin 4 => congrFun (congrFun h0 a) b
    have h00 := he 0 0; have h22 := he 2 2
    have h01 := he 0 1; have h10 := he 1 0
    have h23 := he 2 3; have h32 := he 3 2
    simp [tens, gammaE, Matrix.mul_apply, Fin.sum_univ_four, Complex.I_sq, smul_add, smul_smul]
      at h00 h22 h01 h10 h23 h32
    have hf03 : F 0 3 = 0 := by
      have hsub := congrArg₂ (· - ·) h22 h00
      simp only [sub_self] at hsub
      have : (2 : ℂ) • F 0 3 = 0 := by
        rw [two_smul]
        calc F 0 3 + F 0 3 = (F 0 3 + -F 1 2) - (-F 0 3 + -F 1 2) := by abel
          _ = 0 := hsub
      simpa [smul_smul] using congrArg (fun x : R => ((2 : ℂ)⁻¹) • x) this
    have hf12 : F 1 2 = 0 := by
      have hadd := congrArg₂ (· + ·) h22 h00
      simp only [add_zero] at hadd
      have : (2 : ℂ) • F 1 2 = 0 := by
        rw [two_smul]
        calc F 1 2 + F 1 2 = -((F 0 3 + -F 1 2) + (-F 0 3 + -F 1 2)) := by abel
          _ = 0 := by rw [hadd, neg_zero]
      simpa [smul_smul] using congrArg (fun x : R => ((2 : ℂ)⁻¹) • x) this
    have hs1_01 : -(F 0 1) - F 2 3 = 0 := by
      have hadd := congrArg₂ (· + ·) h01 h10
      simp only [add_zero] at hadd
      have : (2 : ℂ) • (-(F 0 1) - F 2 3) = 0 := by
        rw [two_smul]
        calc (-(F 0 1) - F 2 3) + (-(F 0 1) - F 2 3)
          = (-F 0 1 + Complex.I • F 0 2 + -(Complex.I • F 1 3) + -F 2 3) +
            (-F 0 1 + -(Complex.I • F 0 2) + Complex.I • F 1 3 + -F 2 3) := by abel
          _ = 0 := hadd
      simpa [smul_smul] using congrArg (fun x : R => ((2 : ℂ)⁻¹) • x) this
    have hs2_01 : F 0 1 - F 2 3 = 0 := by
      have hadd := congrArg₂ (· + ·) h23 h32
      simp only [add_zero] at hadd
      have : (2 : ℂ) • (F 0 1 - F 2 3) = 0 := by
        rw [two_smul]
        calc (F 0 1 - F 2 3) + (F 0 1 - F 2 3)
          = (F 0 1 + -(Complex.I • F 0 2) + -(Complex.I • F 1 3) + -F 2 3) +
            (F 0 1 + Complex.I • F 0 2 + Complex.I • F 1 3 + -F 2 3) := by abel
          _ = 0 := hadd
      simpa [smul_smul] using congrArg (fun x : R => ((2 : ℂ)⁻¹) • x) this
    have hf01 : F 0 1 = 0 := by
      have : (2 : ℂ) • F 0 1 = 0 := by
        rw [two_smul]
        calc F 0 1 + F 0 1 = (F 0 1 - F 2 3) - (-(F 0 1) - F 2 3) := by abel
          _ = 0 := by rw [hs2_01, hs1_01, sub_self]
      simpa [smul_smul] using congrArg (fun x : R => ((2 : ℂ)⁻¹) • x) this
    have hf23 : F 2 3 = 0 := by
      rw [hf01, zero_sub, neg_eq_zero] at hs2_01; exact hs2_01
    have hs1_02 : F 0 2 - F 1 3 = 0 := by
      have hsub := congrArg₂ (· - ·) h01 h10
      simp only [sub_self] at hsub
      have : (2 * Complex.I) • (F 0 2 - F 1 3) = 0 := by
        rw [mul_smul, two_smul, smul_sub]
        calc (Complex.I • F 0 2 - Complex.I • F 1 3) + (Complex.I • F 0 2 - Complex.I • F 1 3)
          = (-F 0 1 + Complex.I • F 0 2 + -(Complex.I • F 1 3) + -F 2 3) -
            (-F 0 1 + -(Complex.I • F 0 2) + Complex.I • F 1 3 + -F 2 3) := by abel
          _ = 0 := hsub
      simpa [smul_smul, Complex.I_ne_zero] using
        congrArg (fun x : R => ((2 * Complex.I)⁻¹) • x) this
    have hs2_02 : -(F 0 2) - F 1 3 = 0 := by
      have hsub := congrArg₂ (· - ·) h23 h32
      simp only [sub_self] at hsub
      have : (2 * Complex.I) • (-(F 0 2) - F 1 3) = 0 := by
        rw [mul_smul, two_smul, smul_sub, smul_neg]
        calc (-(Complex.I • F 0 2) - Complex.I • F 1 3) + (-(Complex.I • F 0 2) - Complex.I • F 1 3)
          = (F 0 1 + -(Complex.I • F 0 2) + -(Complex.I • F 1 3) + -F 2 3) -
            (F 0 1 + Complex.I • F 0 2 + Complex.I • F 1 3 + -F 2 3) := by abel
          _ = 0 := hsub
      simpa [smul_smul, Complex.I_ne_zero] using
        congrArg (fun x : R => ((2 * Complex.I)⁻¹) • x) this
    have hf02 : F 0 2 = 0 := by
      have : (2 : ℂ) • F 0 2 = 0 := by
        rw [two_smul]
        calc F 0 2 + F 0 2 = (F 0 2 - F 1 3) - (-(F 0 2) - F 1 3) := by abel
          _ = 0 := by rw [hs1_02, hs2_02, sub_self]
      simpa [smul_smul] using congrArg (fun x : R => ((2 : ℂ)⁻¹) • x) this
    have hf13 : F 1 3 = 0 := by
      rw [hf02, zero_sub, neg_eq_zero] at hs1_02; exact hs1_02
    intro m n; fin_cases m <;> fin_cases n <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact hdiag 0
    · exact hf01
    · exact hf02
    · exact hf03
    · rw [hanti 1 0, hf01, neg_zero]
    · exact hdiag 1
    · exact hf12
    · exact hf13
    · rw [hanti 2 0, hf02, neg_zero]
    · rw [hanti 2 1, hf12, neg_zero]
    · exact hdiag 2
    · exact hf23
    · rw [hanti 3 0, hf03, neg_zero]
    · rw [hanti 3 1, hf13, neg_zero]
    · rw [hanti 3 2, hf23, neg_zero]
    · exact hdiag 3
  · intro hF; ext i j; simp [pauliProd, tens, hF]

/-- Chirality projectors `P_+ = (1 + γ^5)/2`, `P_- = (1 - γ^5)/2`. -/
def projPlus : Matrix (Fin 4) (Fin 4) ℂ := ((1 : ℂ) / 2) • (1 + gamma5)
def projMinus : Matrix (Fin 4) (Fin 4) ℂ := ((1 : ℂ) / 2) • (1 - gamma5)

/-- **Self-duality chirality projection:** for any antisymmetric `F` (`∀ m n, F m n = -F n m`)
in the coordinate order `(0,1,2,3)` with `σ^E = (I_2, -i τ)` and `σ̄^E = (I_2, i τ)` (`γ^E_0 γ^E_1 γ^E_2 γ^E_3 = +γ^5`),
self-dual `F` (`F_{01}=F_{23}, F_{02}=-F_{13}, F_{03}=F_{12}`) gives `P_+ * pauliProd F = 0`, and
anti-self-dual `F` (`F_{01}=-F_{23}, F_{02}=F_{13}, F_{03}=-F_{12}`) gives `P_- * pauliProd F = 0`. -/
theorem pauli_chiral_selfDual {F : Fin 4 → Fin 4 → R} (hanti : ∀ m n, F m n = -F n m) :
    (F 0 1 = F 2 3 ∧ F 0 2 = -F 1 3 ∧ F 0 3 = F 1 2 →
      tens projPlus (1 : R) * pauliProd F = 0) ∧
    (F 0 1 = -F 2 3 ∧ F 0 2 = F 1 3 ∧ F 0 3 = -F 1 2 →
      tens projMinus (1 : R) * pauliProd F = 0) := by
  constructor
  · rintro ⟨hs1, hs2, hs3⟩
    rw [pauliProd_eq_six hanti, Matrix.mul_smul]
    suffices tens projPlus (1 : R) *
        (tens (gammaE 0 * gammaE 1) (F 0 1) + tens (gammaE 0 * gammaE 2) (F 0 2) +
         tens (gammaE 0 * gammaE 3) (F 0 3) + tens (gammaE 1 * gammaE 2) (F 1 2) +
         tens (gammaE 1 * gammaE 3) (F 1 3) + tens (gammaE 2 * gammaE 3) (F 2 3)) = 0 by
      rw [this, smul_zero]
    simp only [Matrix.mul_add, tens_mul, one_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tens, projPlus, gamma5, gammaE, Matrix.mul_apply, Fin.sum_univ_four,
        hs1, hs2, hs3] <;> module
  · rintro ⟨hs1, hs2, hs3⟩
    rw [pauliProd_eq_six hanti, Matrix.mul_smul]
    suffices tens projMinus (1 : R) *
        (tens (gammaE 0 * gammaE 1) (F 0 1) + tens (gammaE 0 * gammaE 2) (F 0 2) +
         tens (gammaE 0 * gammaE 3) (F 0 3) + tens (gammaE 1 * gammaE 2) (F 1 2) +
         tens (gammaE 1 * gammaE 3) (F 1 3) + tens (gammaE 2 * gammaE 3) (F 2 3)) = 0 by
      rw [this, smul_zero]
    simp only [Matrix.mul_add, tens_mul, one_mul]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tens, projMinus, gamma5, gammaE, Matrix.mul_apply, Fin.sum_univ_four,
        hs1, hs2, hs3] <;> module

end AlgebraCurvature

/-- **Explicit finite-matrix witness (`R = M_2(ℂ)`; minimality not proved in Lean):**
`D_0 = -i τ_1`, `D_1 = -i τ_2`, `D_2 = D_3 = 0` give `F_{01} = 2 τ_3`, `pauliProd F ≠ 0`,
and `M_+(m, α) M_-(m, α) ≠ (-(∑_m D_m^2) + m^2) I` for **all** `m, α : ℂ`. -/
theorem pauli_witness_k2 :
    let D : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
      | 0 => !![0, -Complex.I; -Complex.I, 0]
      | 1 => !![0, -1; 1, 0]
      | 2 => 0
      | 3 => 0
    curvF D 0 1 = !![2, 0; 0, -2] ∧
    pauliProd (curvF D) ≠ 0 ∧
    ∀ m α : ℂ,
      massOpPlus D m α * massOpMinus D m α ≠
        tens 1 (-(∑ k : Fin 4, D k * D k)) +
          (m ^ 2) • (1 : Matrix (Fin 4) (Fin 4) (Matrix (Fin 2) (Fin 2) ℂ)) := by
  intro D
  have hF01 : curvF D 0 1 = !![2, 0; 0, -2] := by
    unfold curvF
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  have hP_ne : pauliProd (curvF D) ≠ 0 := by
    intro h0
    have hanti : ∀ m n, curvF D m n = -curvF D n m := fun m n => by
      unfold curvF; rw [← smul_neg]; congr 1; abel
    have h := (pauli_eq_zero_iff hanti).mp h0 0 1
    rw [hF01] at h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  refine ⟨hF01, hP_ne, ?_⟩
  intro m α heq
  rw [(dirac_product_eq D m α).1, (dirac_pauli_identity D).2] at heq
  have : pauliProd (curvF D) = 0 := by
    have := congrArg (fun X => X - (tens 1 (-(∑ k : Fin 4, D k * D k)) + (m ^ 2) • 1)) heq
    simpa [add_assoc, add_comm, add_left_comm] using this
  exact hP_ne this

/-! ## Provenance record -/

/-- The eigenvector and normalization calculation for one block of EQ-23. -/
def section32_anomaly_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-23"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_95.printed_v_properties"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 668
    lineEnd := 695
    latexLabel := some "eq:eigenv"
  }
  signedBy := {
    github := "arossia94"
    model := "gpt-6.2-astra"
    reasoningEffort := .ultra
  }

/-- Algebraic curvature correction to the squared-operator step of EQ-25. -/
def squared_operator_provenance : ProvenanceRecord :=
  { section32_anomaly_provenance with
    registryId := "Ai:2020ptm#EQ-25"
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_95.dirac_pauli_identity"
    source := { section32_anomaly_provenance.source with
      lineStart := 768, lineEnd := 775, latexLabel := none } }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_95
