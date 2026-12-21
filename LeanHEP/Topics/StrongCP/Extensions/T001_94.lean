import LeanHEP.Common.Provenance
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Free Minkowski Dirac spectral decomposition defects & biorthogonal resolution (T001-94)

Addresses `ANOM-001-13` for Ai:2020ptm (arXiv:2001.07152v5, `CPlimits.tex` Appendix A,
with chiral conventions from L478–486 and L540–557). The eigenvalue equation and the printed
spinors are registered as `Ai:2020ptm#EQ-35` (L2351–2421), and the propagator sum as
`Ai:2020ptm#EQ-36` (L2441–2474).

In the paper's chiral representation
`γ^0 = [[0, I_2], [I_2, 0]]`, `γ^j = [[0, τ^j], [-τ^j, 0]]`, `γ^5 = [[-I_2, 0], [0, I_2]]`,
with `kslash = k^0 γ^0 - k^j γ^j = [[0, A_+], [A_-, 0]]` (`A_± = k^0 I_2 ∓ k·τ`) and
`M(k) = kslash - m e^{i α γ^5} = kslash - m_R I_4 - i m_I γ^5` (where `m e^{i α} = m_R + i m_I`),
we prove in Lean 4 using 4×4 complex matrices:

1. **Spatial sign mismatch for the column template (`spatial_mismatch_general`, `Mflip_eq_M_at_zero_spatial`):**
   The printed vectors `f_1..f_4` (`eq:fs` at L2362–2388 and the following unlabelled display at
   L2389–2421) use `i A_- d_p` instead of `i A_+ d_p`. `spatial_mismatch_general` proves on an
   abstract template `v = (α i A_- d_p, β d_p)` (not instantiated directly on `fVec`) that for
   `(k 1, k 2, k 3) ≠ (0, 0, 0)`, `β ≠ 0`, `ε ∈ {1, -1}`, `s ≠ 0`, `s^2 = m_I^2 - k^2`, and
   `β = α (m_I + ε s)` (or `k^0 ≠ 0 ∧ β = -α (m_I + ε s)`), `M(k) v ≠ (-m_R - ε i s) v`. (On
   the totalized definition `fVec`, Lean's `x / 0 = 0` yields `fVec = 0` at `k^2 = m_I^2` and at
   the singular pair at `k^2 = 0` for `m_I ≠ 0`.) At `k⃗ = 0`, `M(k) = Mflip(k)` (`Mflip_eq_M_at_zero_spatial`).
2. **Principal-branch flip in `k^2 > m_I^2` (`branch_cut_flip_e_pos`, `branch_cut_flip_e_neg`):**
   Using the principal complex square root `csqrt z = z ^ (1/2 : ℂ)`, whenever `k^2 > m_I^2`:
   - for `m_I > 0`, `csqrt((s - m_I)/s) * csqrt(s*(s - m_I)) = -(s - m_I)`, so `f_3, f_4` fail
     even for `Mflip(k)` (and for `M(k)` even at `k⃗ = 0`), while `Mflip f_{1,2} = ξ_{1,2} f_{1,2}`;
   - for `m_I < 0`, `csqrt((s + m_I)/s) * csqrt(s*(s + m_I)) = -(s + m_I)`, so `f_1, f_2` fail
     even for `Mflip(k)`, while `Mflip f_{3,4} = ξ_{3,4} f_{3,4}`.
3. **Gram matrix `G_{ij} = f̃_i f_j` & completeness trace (`gram_e_general`, `witness_spacelike_a`, `witness_timelike_c_pos`, `witness_timelike_c_neg`):**
   Because `f̃_i(k) = f_i(-k^0, k⃗)†` conjugates square roots:
   - in `k^2 > m_I^2` with `m_I ≠ 0`, **every** diagonal entry vanishes (`G_{ii} = 0`),
     `G = (i m_I / √(k^2 - m_I^2)) [[0, I_2], [-I_2, 0]]`, and `Tr(∑_i f_i f̃_i) = 0 ≠ 4`;
   - at exact witness points in `0 < k^2 < m_I^2`, `G = diag(1, 1, -1, -1)` (`m_I > 0`,
     `witness_timelike_c_pos`) or `diag(-1, -1, 1, 1)` (`m_I < 0`, `witness_timelike_c_neg`) with
     `Tr(P) = 0` (and for `m_I > 0`, `f̄_i f_i = 0`, `Mflip f_i = ξ_i f_i`, `M f_i ≠ ξ_i f_i`);
   - at an exact spacelike witness (`k = (1, 2, 0, 0)`, `k^2 = -3 < 0`, `m_R = 3`, `m_I = 1`,
     `s = 2`), `G = I_4`, `P = I_4`, `Tr(P) = 4`, `f̄_i f_i = 0`, `Mflip f_i = ξ_i f_i`, yet
     `M f_i ≠ ξ_i f_i` for all `i : Fin 4` (since `k⃗ ≠ 0`).
4. **Nonzero Dirac-adjoint norm in `k^2 > m_I^2` (`dirac_norm_e_general`):**
   For all `k : Fin 4 → ℝ`, `m_I : ℝ` with `m_I ≠ 0` and `k^2 > m_I^2`,
   `f̄_1 f_1 = f̄_3 f_3 = sgn(m_I) * (k^0 - k^3) / √(k^2) ≠ 0` and
   `f̄_2 f_2 = f̄_4 f_4 = sgn(m_I) * (k^0 + k^3) / √(k^2) ≠ 0`.
5. **Singular loci & Jordan-block defect (`singular_kSq_zero_pos`, `singular_kSq_zero_neg`, `diracN_sq_eq`, `jordan_defect_at_degenerate`, `degenerate_trivial`):**
   At `k^2 = 0` with `m_I ≠ 0`, the denominator `s(s - m_I)` (`m_I > 0`) or `s(s + m_I)` (`m_I < 0`)
   vanishes. For all `k, m_R, m_I`, `(M(k) + m_R I_4)^2 = (k^2 - m_I^2) I_4`. At `k^2 = m_I^2` with
   `(k, m_I) ≠ (0, 0)`, `N = M(k) + m_R I_4` satisfies `N^2 = 0` and `N ≠ 0`, and `M(k)` is not
   diagonalizable over `ℂ` (no invertible `S` makes `S⁻¹ M(k) S` diagonal). At `k = 0, m_I = 0`,
   `M(0) = -m_R I_4`.
6. **Corrected branch-cut-free unconjugated biorthogonal spectral resolution (`projector_properties`, `biorth_resolution`, `resolvent_eq_inv`):**
   For all `k : Fin 4 → ℝ`, `m_R, m_I : ℝ`, and any `s : ℂ` with `s ≠ 0` and `s^2 = m_I^2 - k^2`,
   the spectral projectors are `P_± = (1/2)(I_4 ∓ (i/s) N)`. Both the right columns `u_i`
   and the left rows `v_i` use the `s + m_I` formula when this sum is nonzero and the
   `s - m_I` formula otherwise. On each branch the columns are polynomial, and the rows
   contain the factor `(2 s (s ± m_I))⁻¹`. They satisfy `v_i^T u_j = δ_{ij}`, `u_0 v_0^T + u_1 v_1^T = P_-`, `u_2 v_2^T + u_3 v_3^T = P_+`,
   `∑_i u_i v_i^T = I_4`, `M u_i = ξ_i u_i`, `v_i^T M = ξ_i v_i^T`, and `∑_i ξ_i u_i v_i^T = M`.
   Whenever additionally `k^2 ≠ m_R^2 + m_I^2`, `resolvent_eq_inv` proves
   `(-m_R - i s)⁻¹ P_- + (-m_R + i s)⁻¹ P_+ = (kslash + m_R I_4 - i m_I γ^5) / (k^2 - m_R^2 - m_I^2) = M(k)⁻¹`
   (which equals `∑_i ξ_i⁻¹ u_i v_i^T` by combining with `biorth_resolution`).
   The rational matrix itself is a two-sided inverse for every `k^2 ≠ m_R^2 + m_I^2`,
   including the repeated root `k^2 = m_I^2` when `m_R ≠ 0` (`dirac_inverse_off_pole`).
   At unit rest momentum with `m_R = m_I = 1`, the totalized projector sum at `s = 0`
   gives `-I_4`, whereas the inverse is `-(N + I_4)` with `N ≠ 0`
   (audit `R001_94.repeated_root_off_pole`).

The numerator at L2458 requires `m exp(-i α γ^5) = m_R I_4 - i m_I γ^5`.
The matrix identities here leave the position-space integral and the pole
prescription open. The Appendix A correction in `reports/audit-Ai-2020ptm.md`
gives replacement LaTeX for a working copy.

Signed-By: @Jorge-Alda | model: gemini-4-helium | effort: xhigh
F001-94 correction by @arossia94 | model: gpt-6.2-astra | effort: ultra
R-F001-94 source annotations by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_94

noncomputable section

open Complex Matrix
open scoped BigOperators

/-! ## Principal complex square root helpers -/

/-- Principal complex square root `z ^ (1/2 : ℂ)` (branch cut along `(-∞, 0]`). -/
def csqrt (z : ℂ) : ℂ := z ^ ((1 : ℂ) / 2)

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
  have hsq := csqrt_sq z
  rw [h] at hsq
  exact hz (by simpa using hsq.symm)

lemma csqrt_eq_of_sq_eq {z w : ℂ} (hsq : w ^ 2 = z) (hre : 0 < w.re) : csqrt z = w := by
  have hw : w ≠ 0 := by intro h; rw [h] at hre; norm_num at hre
  have hz : z ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hw
  have harg_lt : |w.arg| < Real.pi / 2 := by
    rw [abs_lt]
    exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
  have h2im_gt : -Real.pi < (2 * Complex.log w).im := by
    have : (2 * Complex.log w).im = 2 * w.arg := by
      simp [Complex.mul_im, Complex.log_im]
    linarith [(abs_lt.mp harg_lt).1]
  have h2im_le : (2 * Complex.log w).im ≤ Real.pi := by
    have : (2 * Complex.log w).im = 2 * w.arg := by
      simp [Complex.mul_im, Complex.log_im]
    linarith [(abs_lt.mp harg_lt).2]
  have hlog_z : Complex.log z = 2 * Complex.log w := by
    rw [← hsq]
    have hexp : Complex.exp (2 * Complex.log w) = w ^ 2 := by
      rw [two_mul, Complex.exp_add, Complex.exp_log hw, sq]
    rw [← hexp, Complex.log_exp h2im_gt h2im_le]
  unfold csqrt
  rw [Complex.cpow_def_of_ne_zero hz, hlog_z]
  have : 2 * Complex.log w * ((1 : ℂ) / 2) = Complex.log w := by ring
  rw [this, Complex.exp_log hw]

lemma I_cube : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

lemma I_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Complex.I_sq]; ring

lemma csqrt_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : csqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rcases hr.eq_or_lt with rfl | hpos
  · unfold csqrt; simp
  · refine csqrt_eq_of_sq_eq ?_ ?_
    · rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
    · simp [Real.sqrt_pos.mpr hpos]

lemma csqrt_ofReal_neg {r : ℝ} (hr : 0 < r) : csqrt (-(r : ℂ)) = Complex.I * (Real.sqrt r : ℂ) := by
  have hz : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')
  have harg : (-(r : ℂ)).arg = Real.pi := by
    rw [Complex.arg_eq_pi_iff]
    exact ⟨by simp [hr], by simp⟩
  have hnorm : ‖-(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have hlog : Complex.log (-(r : ℂ)) = (Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I := by
    rw [Complex.log, hnorm, harg]
  unfold csqrt
  rw [Complex.cpow_def_of_ne_zero hz, hlog]
  have hmul : ((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * ((1 : ℂ) / 2) =
      ((Real.log r / 2 : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hmul, Complex.exp_add, Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  have hsin : Complex.sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  have hexp : Complex.exp ((Real.log r / 2 : ℝ) : ℂ) = (Real.sqrt r : ℂ) := by
    rw [← Complex.ofReal_exp]
    congr 1
    symm
    rw [Real.sqrt_eq_iff_eq_sq hr.le (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    rw [show ((2 : ℕ) : ℝ) * (Real.log r / 2) = Real.log r by push_cast; ring, Real.exp_log hr]
  rw [hcos, hsin, hexp]
  ring

lemma csqrt_polar {z : ℂ} (hz : z ≠ 0) :
    (csqrt z).re = Real.exp (Real.log ‖z‖ / 2) * Real.cos (z.arg / 2) ∧
    (csqrt z).im = Real.exp (Real.log ‖z‖ / 2) * Real.sin (z.arg / 2) := by
  have hw : csqrt z =
      ((Real.exp (Real.log ‖z‖ / 2) : ℝ) : ℂ) *
        (((Real.cos (z.arg / 2) : ℝ) : ℂ) + ((Real.sin (z.arg / 2) : ℝ) : ℂ) * Complex.I) := by
    unfold csqrt
    rw [Complex.cpow_def_of_ne_zero hz, Complex.log]
    have hmul : (((Real.log ‖z‖ : ℝ) : ℂ) + ((z.arg : ℝ) : ℂ) * Complex.I) * ((1 : ℂ) / 2) =
        ((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((z.arg / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_add, Complex.exp_mul_I, Complex.ofReal_exp, Complex.ofReal_cos,
      Complex.ofReal_sin]
  rw [hw]
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

lemma csqrt_re_pos_of_ne_nonpos {z : ℂ} (h : 0 < z.re ∨ z.im ≠ 0) : 0 < (csqrt z).re := by
  have hz : z ≠ 0 := by
    intro h0; subst h0; rcases h with h1 | h2 <;> simp at *
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have harg_lt : z.arg < Real.pi := by
    rcases lt_or_eq_of_le (Complex.arg_le_pi z) with hlt | heq
    · exact hlt
    · exfalso
      have ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp heq
      rcases h with h1 | h2
      · linarith
      · exact h2 him
  rw [(csqrt_polar hz).1]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

lemma csqrt_im_sign_of_im_pos {z : ℂ} (him : 0 < z.im) : 0 < (csqrt z).im := by
  have hz : z ≠ 0 := by intro h0; subst h0; simp at him
  have harg_pos : 0 < z.arg := by
    by_contra hle; push Not at hle
    have h1 : Real.sin z.arg ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg z).le
    have h2 : 0 < Real.sin z.arg := by
      rw [Complex.sin_arg]; exact div_pos him (norm_pos_iff.mpr hz)
    linarith
  have harg_lt : z.arg < Real.pi := by
    rcases lt_or_eq_of_le (Complex.arg_le_pi z) with hlt | heq
    · exact hlt
    · exfalso; have := (Complex.arg_eq_pi_iff.mp heq).2; linarith
  rw [(csqrt_polar hz).2]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

lemma csqrt_im_sign_of_im_neg {z : ℂ} (him : z.im < 0) : (csqrt z).im < 0 := by
  have hz : z ≠ 0 := by intro h0; subst h0; simp at him
  have harg_neg : z.arg < 0 := Complex.arg_neg_iff.mpr him
  have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  rw [(csqrt_polar hz).2]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _)
    (by
      have := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(z.arg / 2) by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith)

lemma csqrt_conj_of_ne_nonpos {z : ℂ} (h : 0 < z.re ∨ z.im ≠ 0) :
    starRingEnd ℂ (csqrt z) = csqrt (starRingEnd ℂ z) := by
  symm
  refine csqrt_eq_of_sq_eq ?_ ?_
  · rw [← map_pow, csqrt_sq]
  · simpa using csqrt_re_pos_of_ne_nonpos h

lemma normSq_csqrt (z : ℂ) : Complex.normSq (csqrt z) = ‖z‖ := by
  have hsq : Complex.normSq (csqrt z ^ 2) = Complex.normSq z := by rw [csqrt_sq]
  rw [map_pow, sq] at hsq
  have hnorm : Complex.normSq z = ‖z‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
  rw [hnorm, sq] at hsq
  nlinarith [Complex.normSq_nonneg (csqrt z), norm_nonneg z]

/-- In `k^2 > m_I^2` (`s = i σ`, `σ > 0`), for `a > 0`:
`csqrt ((s - a) / s) * csqrt (s * (s - a)) = -(s - a)` (branch-cut flip!). -/
lemma csqrt_branch_flip {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    let s : ℂ := Complex.I * (σ : ℂ)
    csqrt ((s - (a : ℂ)) / s) * csqrt (s * (s - (a : ℂ))) = -(s - (a : ℂ)) := by
  intro s
  have hdiv : (s - (a : ℂ)) / s = 1 + ((a / σ : ℝ) : ℂ) * Complex.I := by
    dsimp [s]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast
    field_simp [hσc, Complex.I_ne_zero]
    ring_nf; simp only [Complex.I_sq]; ring
  have hmul : s * (s - (a : ℂ)) = ((-(σ ^ 2) : ℝ) : ℂ) + ((-(a * σ) : ℝ) : ℂ) * Complex.I := by
    dsimp [s]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hw1_re : 0 < (csqrt ((s - (a : ℂ)) / s)).re :=
    csqrt_re_pos_of_ne_nonpos (Or.inl (by rw [hdiv]; simp))
  have hw1_im : 0 < (csqrt ((s - (a : ℂ)) / s)).im :=
    csqrt_im_sign_of_im_pos (by rw [hdiv]; simp [div_pos ha hσ])
  have hw2_re : 0 < (csqrt (s * (s - (a : ℂ)))).re :=
    csqrt_re_pos_of_ne_nonpos (Or.inr (by
      rw [hmul, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith))
  have hw2_im : (csqrt (s * (s - (a : ℂ)))).im < 0 :=
    csqrt_im_sign_of_im_neg (by
      rw [hmul, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith)
  have hprod_sq : (csqrt ((s - (a : ℂ)) / s) * csqrt (s * (s - (a : ℂ)))) ^ 2 =
      (s - (a : ℂ)) ^ 2 := by
    rw [mul_pow, csqrt_sq, csqrt_sq]
    have hs : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne')
    field_simp [hs]
  have hfac : (csqrt ((s - (a : ℂ)) / s) * csqrt (s * (s - (a : ℂ))) - (s - (a : ℂ))) *
      (csqrt ((s - (a : ℂ)) / s) * csqrt (s * (s - (a : ℂ))) + (s - (a : ℂ))) = 0 := by
    linear_combination hprod_sq
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · exfalso
    have heq : csqrt ((s - (a : ℂ)) / s) * csqrt (s * (s - (a : ℂ))) = s - (a : ℂ) :=
      sub_eq_zero.mp hpos
    have hre_pos : 0 < (csqrt ((s - (a : ℂ)) / s) * csqrt (s * (s - (a : ℂ)))).re := by
      simp only [Complex.mul_re]; nlinarith
    have hre_neg : (s - (a : ℂ)).re = -a := by simp [s]
    linarith [congrArg Complex.re heq]
  · exact eq_neg_of_add_eq_zero_left hneg

/-- In `k^2 > m_I^2` (`s = i σ`, `σ > 0`), for `a > 0`:
`csqrt ((s + a) / s) * csqrt (s * (s + a)) = +(s + a)` (no branch-cut flip). -/
lemma csqrt_no_flip {σ a : ℝ} (hσ : 0 < σ) (ha : 0 < a) :
    let s : ℂ := Complex.I * (σ : ℂ)
    csqrt ((s + (a : ℂ)) / s) * csqrt (s * (s + (a : ℂ))) = s + (a : ℂ) := by
  intro s
  have hdiv : (s + (a : ℂ)) / s = 1 + ((-(a / σ) : ℝ) : ℂ) * Complex.I := by
    dsimp [s]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    push_cast
    field_simp [hσc, Complex.I_ne_zero]
    ring_nf; simp only [Complex.I_sq]; ring
  have hmul : s * (s + (a : ℂ)) = ((-(σ ^ 2) : ℝ) : ℂ) + (((a * σ) : ℝ) : ℂ) * Complex.I := by
    dsimp [s]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hw1_re : 0 < (csqrt ((s + (a : ℂ)) / s)).re :=
    csqrt_re_pos_of_ne_nonpos (Or.inl (by rw [hdiv]; simp))
  have hw1_im : (csqrt ((s + (a : ℂ)) / s)).im < 0 :=
    csqrt_im_sign_of_im_neg (by rw [hdiv]; simp; exact div_pos ha hσ)
  have hw2_re : 0 < (csqrt (s * (s + (a : ℂ)))).re :=
    csqrt_re_pos_of_ne_nonpos (Or.inr (by
      rw [hmul, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith))
  have hw2_im : 0 < (csqrt (s * (s + (a : ℂ)))).im :=
    csqrt_im_sign_of_im_pos (by
      rw [hmul, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith)
  have hprod_sq : (csqrt ((s + (a : ℂ)) / s) * csqrt (s * (s + (a : ℂ)))) ^ 2 =
      (s + (a : ℂ)) ^ 2 := by
    rw [mul_pow, csqrt_sq, csqrt_sq]
    have hs : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne')
    field_simp [hs]
  have hfac : (csqrt ((s + (a : ℂ)) / s) * csqrt (s * (s + (a : ℂ))) - (s + (a : ℂ))) *
      (csqrt ((s + (a : ℂ)) / s) * csqrt (s * (s + (a : ℂ))) + (s + (a : ℂ))) = 0 := by
    linear_combination hprod_sq
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · exact sub_eq_zero.mp hpos
  · exfalso
    have heq : csqrt ((s + (a : ℂ)) / s) * csqrt (s * (s + (a : ℂ))) = -(s + (a : ℂ)) :=
      eq_neg_of_add_eq_zero_left hneg
    have hre_pos : 0 < (csqrt ((s + (a : ℂ)) / s) * csqrt (s * (s + (a : ℂ)))).re := by
      simp only [Complex.mul_re]; nlinarith
    have hre_neg : (-(s + (a : ℂ))).re = -a := by simp [s]
    linarith [congrArg Complex.re heq]

/-! ## Chiral Dirac matrices and momentum operators -/

def gamma0 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
def gamma1 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]
def gamma2 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0]
def gamma3 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]
def gamma5 : Matrix (Fin 4) (Fin 4) ℂ := !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Minkowski invariant `k^2 = (k^0)^2 - (k^1)^2 - (k^2)^2 - (k^3)^2`. -/
def kSq (k : Fin 4 → ℝ) : ℝ := k 0 ^ 2 - k 1 ^ 2 - k 2 ^ 2 - k 3 ^ 2

/-- Feynman slash `kslash = k^0 γ^0 - k^1 γ^1 - k^2 γ^2 - k^3 γ^3`. -/
def kslash (k : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (k 0 : ℂ) • gamma0 - (k 1 : ℂ) • gamma1 - (k 2 : ℂ) • gamma2 - (k 3 : ℂ) • gamma3

/-- Flipped spatial-sign slash `k^0 γ^0 + k^1 γ^1 + k^2 γ^2 + k^3 γ^3`. -/
def kslashFlip (k : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (k 0 : ℂ) • gamma0 + (k 1 : ℂ) • gamma1 + (k 2 : ℂ) • gamma2 + (k 3 : ℂ) • gamma3

/-- `M(k) = kslash - m_R I_4 - i m_I γ^5 = kslash - m e^{i α γ^5}` with `m e^{i α} = m_R + i m_I`. -/
def diracM (k : Fin 4 → ℝ) (mR mI : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  kslash k - (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * (mI : ℂ)) • gamma5

/-- `Mflip(k) = k^0 γ^0 + k·γ - m_R I_4 - i m_I γ^5`. -/
def diracMflip (k : Fin 4 → ℝ) (mR mI : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  kslashFlip k - (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * (mI : ℂ)) • gamma5

/-- Chiral phase matrix identity: `m (cos α I_4 + i sin α γ^5) = m_R I_4 + i m_I γ^5`
with `m_R = m cos α`, `m_I = m sin α` (for all `m, α : ℝ`). -/
lemma chiral_mass_eq (m α : ℝ) :
    (m : ℂ) • ((Complex.cos α : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (Complex.I * Complex.sin α) • gamma5) =
      ((m * Real.cos α : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (Complex.I * ((m * Real.sin α : ℝ) : ℂ)) • gamma5 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma5, Complex.ofReal_cos, Complex.ofReal_sin] <;> ring

lemma Mflip_eq_M_at_zero_spatial {k : Fin 4 → ℝ} (h1 : k 1 = 0) (h2 : k 2 = 0) (h3 : k 3 = 0)
    (mR mI : ℝ) : diracMflip k mR mI = diracM k mR mI := by
  simp [diracMflip, diracM, kslashFlip, kslash, h1, h2, h3]

lemma gamma5_eq_product :
    gamma5 = Complex.I • (gamma0 * gamma1 * gamma2 * gamma3) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gamma0, gamma1, gamma2, gamma3, gamma5, Matrix.mul_apply, Fin.sum_univ_four,
      Complex.I_sq]

/-- Shift operator `N(k) = M(k) + m_R I_4`. -/
def diracN (k : Fin 4 → ℝ) (mI : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  kslash k - (Complex.I * (mI : ℂ)) • gamma5

lemma diracM_eq_diracN (k : Fin 4 → ℝ) (mR mI : ℝ) :
    diracM k mR mI = diracN k mI - (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; simp [diracM, diracN]; ring

/-- Fundamental square identity: `(M(k) + m_R I_4)^2 = (k^2 - m_I^2) I_4` for all `k, m_I`. -/
theorem diracN_sq_eq (k : Fin 4 → ℝ) (mI : ℝ) :
    diracN k mI * diracN k mI = ((kSq k - mI ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracN, kslash, kSq, gamma0, gamma1, gamma2, gamma3, gamma5,
      Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-! ## Printed Appendix A eigenvectors `f_1..f_4`, `θ`-adjoints `f̃_i`, and Dirac adjoints `f̄_i` -/

/-- Principal square root `s(k, m_I) = √(m_I^2 - k^2)`. -/
def sVal (k : Fin 4 → ℝ) (mI : ℝ) : ℂ := csqrt ((mI ^ 2 - kSq k : ℝ) : ℂ)

/-- Eigenvalues `ξ_{1,2} = -m_R - i s`, `ξ_{3,4} = -m_R + i s` (`eq:xiM`). -/
def xiVal (k : Fin 4 → ℝ) (mR mI : ℝ) (i : Fin 4) : ℂ :=
  if i.val < 2 then -(mR : ℂ) - Complex.I * sVal k mI else -(mR : ℂ) + Complex.I * sVal k mI

/-- Printed column vectors `f_1..f_4` from `CPlimits.tex` `eq:fs` (L2362–2388) and the
following unlabelled display (L2389–2421). -/
def fVec (k : Fin 4 → ℝ) (mI : ℝ) (i : Fin 4) : Fin 4 → ℂ :=
  let s := sVal k mI
  let r2 : ℂ := (Real.sqrt 2 : ℂ)
  let w1 := (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹
  let c1 := csqrt ((s + (mI : ℂ)) / s) / r2
  let w3 := (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹
  let c3 := csqrt ((s - (mI : ℂ)) / s) / r2
  match i with
  | 0 => ![(k 2 + Complex.I * k 1) * w1, Complex.I * (k 0 - k 3) * w1, 0, c1]
  | 1 => ![Complex.I * (k 0 + k 3) * w1, (-k 2 + Complex.I * k 1) * w1, c1, 0]
  | 2 => ![-(k 2 + Complex.I * k 1) * w3, -Complex.I * (k 0 - k 3) * w3, 0, c3]
  | 3 => ![-Complex.I * (k 0 + k 3) * w3, -(-k 2 + Complex.I * k 1) * w3, c3, 0]

/-- Time-reflected momentum `(-k^0, k^1, k^2, k^3)`. -/
def flipK0 (k : Fin 4 → ℝ) : Fin 4 → ℝ := ![-(k 0), k 1, k 2, k 3]

/-- Printed `θ`-adjoint row vector `f̃_i(k) = f_i(-k^0, k⃗)†` (`eq:tildef`, L2430). -/
def fTilde (k : Fin 4 → ℝ) (mI : ℝ) (i : Fin 4) : Fin 4 → ℂ :=
  fun a => starRingEnd ℂ (fVec (flipK0 k) mI i a)

/-- Printed Gram matrix `G_{ij} = f̃_i(k) f_j(k)`. -/
def gramMatrix (k : Fin 4 → ℝ) (mI : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => ∑ a : Fin 4, fTilde k mI i a * fVec k mI j a

/-- Printed completeness matrix `P = ∑_i f_i(k) f̃_i(k)`. -/
def projSum (k : Fin 4 → ℝ) (mI : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => ∑ i : Fin 4, fVec k mI i a * fTilde k mI i b

/-- Dirac-adjoint diagonal norm `f̄_i(k) f_i(k) = f_i(k)† γ^0 f_i(k)`. -/
def diracNorm (k : Fin 4 → ℝ) (mI : ℝ) (i : Fin 4) : ℂ :=
  ∑ a : Fin 4, ∑ b : Fin 4, starRingEnd ℂ (fVec k mI i a) * gamma0 a b * fVec k mI i b

lemma kSq_flipK0 (k : Fin 4 → ℝ) : kSq (flipK0 k) = kSq k := by
  simp [kSq, flipK0]

lemma sVal_flipK0 (k : Fin 4 → ℝ) (mI : ℝ) : sVal (flipK0 k) mI = sVal k mI := by
  simp [sVal, kSq_flipK0]

lemma trace_projSum_eq_trace_gram (k : Fin 4 → ℝ) (mI : ℝ) :
    Matrix.trace (projSum k mI) = Matrix.trace (gramMatrix k mI) := by
  simp only [Matrix.trace, Matrix.diag, projSum, gramMatrix]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => mul_comm _ _

/-! ## Defect 1: Spatial sign mismatch for all `k⃗ ≠ 0` -/

/-- General spatial-sign mismatch: for any `k⃗ ≠ 0`, `α, β : ℂ` with `β ≠ 0`,
`p ∈ Fin 2` (`d_0 = (0,1)`, `d_1 = (1,0)`), `ε ∈ {1, -1}`, and `s ≠ 0` with `s^2 = m_I^2 - k^2`,
the vector `v = (α i A_- d_p, β d_p)` cannot satisfy `M(k) v = (-m_R - ε i s) v` whenever
`β = α (m_I + ε s)` or `(k^0 ≠ 0 ∧ β = -α (m_I + ε s))`. -/
theorem spatial_mismatch_general {k : Fin 4 → ℝ} (hsp : k 1 ≠ 0 ∨ k 2 ≠ 0 ∨ k 3 ≠ 0)
    (mR mI : ℝ) {s α β : ℂ} (hs : s ≠ 0) (hs2 : s ^ 2 = (mI ^ 2 - kSq k : ℝ))
    (hβ : β ≠ 0) (p : Fin 2)
    (eps : ℤ) (heps : eps = 1 ∨ eps = -1)
    (hrel : β = α * ((mI : ℂ) + (eps : ℂ) * s) ∨
      (k 0 ≠ 0 ∧ β = -α * ((mI : ℂ) + (eps : ℂ) * s))) :
    let v : Fin 4 → ℂ := match p with
      | 0 => ![(k 2 + Complex.I * k 1) * α, Complex.I * (k 0 - k 3) * α, 0, β]
      | 1 => ![Complex.I * (k 0 + k 3) * α, (-k 2 + Complex.I * k 1) * α, β, 0]
    diracM k mR mI *ᵥ v ≠ (-(mR : ℂ) - (eps : ℂ) * Complex.I * s) • v := by
  intro v heq
  have hrow := fun r : Fin 4 => congrFun heq r
  have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2; have hr3 := hrow 3
  rcases hrel with hgood | ⟨hk0, hbad⟩
  · fin_cases p
    · have h0 : (-2 * (k 1 : ℂ) + 2 * Complex.I * (k 2 : ℂ)) * β = 0 := by
        simp [v, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hr0
        rw [hgood] at hr0 ⊢
        ring_nf at hr0 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr0 ⊢
        linear_combination hr0
      have h1 : (2 * (k 3 : ℂ)) * β = 0 := by
        simp [v, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hr1
        rw [hgood] at hr1 ⊢
        ring_nf at hr1 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr1 ⊢
        linear_combination hr1
      have hk12 : (-2 * (k 1 : ℂ) + 2 * Complex.I * (k 2 : ℂ)) = 0 :=
        (mul_eq_zero.mp h0).resolve_right hβ
      have hk3c : (2 * (k 3 : ℂ)) = 0 := (mul_eq_zero.mp h1).resolve_right hβ
      have hk1 : k 1 = 0 := by have := congrArg Complex.re hk12; simp at this; linarith
      have hk2 : k 2 = 0 := by have := congrArg Complex.im hk12; simp at this; linarith
      have hk3 : k 3 = 0 := by have := congrArg Complex.re hk3c; simp at this; linarith
      rcases hsp with h | h | h <;> contradiction
    · have h0 : (-2 * (k 3 : ℂ)) * β = 0 := by
        simp [v, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hr0
        rw [hgood] at hr0 ⊢
        ring_nf at hr0 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr0 ⊢
        linear_combination hr0
      have h1 : (-2 * (k 1 : ℂ) - 2 * Complex.I * (k 2 : ℂ)) * β = 0 := by
        simp [v, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hr1
        rw [hgood] at hr1 ⊢
        ring_nf at hr1 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr1 ⊢
        linear_combination hr1
      have hk3c : (-2 * (k 3 : ℂ)) = 0 := (mul_eq_zero.mp h0).resolve_right hβ
      have hk12 : (-2 * (k 1 : ℂ) - 2 * Complex.I * (k 2 : ℂ)) = 0 :=
        (mul_eq_zero.mp h1).resolve_right hβ
      have hk1 : k 1 = 0 := by have := congrArg Complex.re hk12; simp at this; linarith
      have hk2 : k 2 = 0 := by have := congrArg Complex.im hk12; simp at this; linarith
      have hk3 : k 3 = 0 := by have := congrArg Complex.re hk3c; simp at this; linarith
      rcases hsp with h | h | h <;> contradiction
  · have hα : α ≠ 0 := by intro h; rw [h] at hbad; simp at hbad; exact hβ hbad
    fin_cases p
    · have h1 : (2 * (k 0 : ℂ)) * β = 0 := by
        simp [v, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hr1
        rw [hbad] at hr1 ⊢
        ring_nf at hr1 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr1 ⊢
        linear_combination hr1
      exact hk0 (by
        have := congrArg Complex.re ((mul_eq_zero.mp h1).resolve_right hβ)
        simp at this; linarith)
    · have h0 : (2 * (k 0 : ℂ)) * β = 0 := by
        simp [v, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hr0
        rw [hbad] at hr0 ⊢
        ring_nf at hr0 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr0 ⊢
        linear_combination hr0
      exact hk0 (by
        have := congrArg Complex.re ((mul_eq_zero.mp h0).resolve_right hβ)
        simp at this; linarith)

/-! ## Exact eigenvalue, Gram, and Dirac-norm evaluations in `k^2 > m_I^2` -/

lemma sVal_timelike {k : Fin 4 → ℝ} {mI : ℝ} (hgt : mI ^ 2 < kSq k) :
    sVal k mI = Complex.I * (Real.sqrt (kSq k - mI ^ 2) : ℂ) := by
  unfold sVal
  rw [show (mI ^ 2 - kSq k : ℝ) = -(kSq k - mI ^ 2) by ring, Complex.ofReal_neg]
  exact csqrt_ofReal_neg (sub_pos.mpr hgt)

/-- **Defect 2 & 3 (Gram matrix and completeness trace in `k^2 > m_I^2`, `m_I ≠ 0`):**
All diagonal entries vanish identically (`G_{ii} = 0`),
`G = (i m_I / √(k^2 - m_I^2)) [[0, I_2], [-I_2, 0]]`, and `Tr(∑_i f_i f̃_i) = 0 ≠ 4`. -/
theorem gram_e_general {k : Fin 4 → ℝ} {mI : ℝ} (hmI : mI ≠ 0) (hgt : mI ^ 2 < kSq k) :
    let σ : ℝ := Real.sqrt (kSq k - mI ^ 2)
    let γ : ℂ := Complex.I * (mI : ℂ) / (σ : ℂ)
    gramMatrix k mI = !![0, 0, γ, 0; 0, 0, 0, γ; -γ, 0, 0, 0; 0, -γ, 0, 0] ∧
    Matrix.trace (projSum k mI) = 0 := by
  set σ : ℝ := Real.sqrt (kSq k - mI ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
  have hσ2 : σ ^ 2 = kSq k - mI ^ 2 := Real.sq_sqrt (sub_pos.mpr hgt).le
  have hkpos : 0 < kSq k := lt_of_le_of_lt (sq_nonneg mI) hgt
  set s : ℂ := Complex.I * (σ : ℂ)
  have hs : sVal k mI = s := sVal_timelike hgt
  have hs_ne : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne')
  have hnorm_p : ‖s + (mI : ℂ)‖ = Real.sqrt (kSq k) := by
    have hnsq : Complex.normSq (s + (mI : ℂ)) = kSq k := by
      simp [s, Complex.normSq_apply]; linarith
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hnsq]
  have hnorm_m : ‖s - (mI : ℂ)‖ = Real.sqrt (kSq k) := by
    have hnsq : Complex.normSq (s - (mI : ℂ)) = kSq k := by
      simp [s, Complex.normSq_apply]; linarith
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hnsq]
  have hnorm_s : ‖s‖ = σ := by simp [s, abs_of_pos hσ]
  have hconj_s : starRingEnd ℂ s = -s := by simp [s]
  have hdiv_p : (s + (mI : ℂ)) / s = 1 - Complex.I * (mI : ℂ) / (σ : ℂ) := by
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    dsimp [s]; field_simp [hσc, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
  have hdiv_m : (s - (mI : ℂ)) / s = 1 + Complex.I * (mI : ℂ) / (σ : ℂ) := by
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    dsimp [s]; field_simp [hσc, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
  have hmul_p : s * (s + (mI : ℂ)) = ((-(σ ^ 2) : ℝ) : ℂ) + (((mI * σ) : ℝ) : ℂ) * Complex.I := by
    dsimp [s]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hmul_m : s * (s - (mI : ℂ)) = ((-(σ ^ 2) : ℝ) : ℂ) + ((-(mI * σ) : ℝ) : ℂ) * Complex.I := by
    dsimp [s]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hconj_div : starRingEnd ℂ ((s + (mI : ℂ)) / s) = (s - (mI : ℂ)) / s := by
    rw [hdiv_p, hdiv_m]; simp; ring
  have hconj_mul : starRingEnd ℂ (s * (s + (mI : ℂ))) = s * (s - (mI : ℂ)) := by
    rw [hmul_p, hmul_m]; simp
  set r2 : ℂ := (Real.sqrt 2 : ℂ)
  set w1 := (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹
  set c1 := csqrt ((s + (mI : ℂ)) / s) / r2
  set w3 := (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹
  set c3 := csqrt ((s - (mI : ℂ)) / s) / r2
  have hcw1 : starRingEnd ℂ w1 = w3 := by
    dsimp [w1, w3]
    rw [map_inv₀, map_mul, show starRingEnd ℂ r2 = r2 by simp [r2]]
    rw [csqrt_conj_of_ne_nonpos (Or.inr (by
      rw [hmul_p, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      simpa using mul_ne_zero hmI hσ.ne'))]
    rw [hconj_mul]
  have hcc1 : starRingEnd ℂ c1 = c3 := by
    dsimp [c1, c3]
    rw [map_div₀, show starRingEnd ℂ r2 = r2 by simp [r2]]
    rw [csqrt_conj_of_ne_nonpos (Or.inl (by rw [hdiv_p]; simp))]
    rw [hconj_div]
  have hcw3 : starRingEnd ℂ w3 = w1 := by rw [← hcw1, starRingEnd_self_apply]
  have hcc3 : starRingEnd ℂ c3 = c1 := by rw [← hcc1, starRingEnd_self_apply]
  have hnsq_w1 : w3 * w1 = (2 * σ * Real.sqrt (kSq k) : ℂ)⁻¹ := by
    rw [← hcw1]
    have hmul_c : starRingEnd ℂ w1 * w1 = (Complex.normSq w1 : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hmul_c]
    have hns : Complex.normSq w1 = (2 * σ * Real.sqrt (kSq k))⁻¹ := by
      dsimp [w1, r2]
      rw [map_inv₀, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        normSq_csqrt, norm_mul, hnorm_s, hnorm_p]
      ring
    rw [hns]; push_cast; rfl
  have hnsq_c1 : c3 * c1 = ((Real.sqrt (kSq k) / (2 * σ) : ℝ) : ℂ) := by
    rw [← hcc1]
    have hmul_c : starRingEnd ℂ c1 * c1 = (Complex.normSq c1 : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    rw [hmul_c]
    have hns : Complex.normSq c1 = Real.sqrt (kSq k) / (2 * σ) := by
      dsimp [c1, r2]
      rw [map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        normSq_csqrt, norm_div, hnorm_s, hnorm_p]
      ring
    rw [hns]
  have hdiag : c3 * c1 - (kSq k : ℂ) * (w3 * w1) = 0 := by
    rw [hnsq_c1, hnsq_w1]
    have hsqk : (Real.sqrt (kSq k) : ℂ) ^ 2 = (kSq k : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hkpos.le]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hsk : (Real.sqrt (kSq k) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hkpos).ne'
    push_cast
    rw [← hsqk]
    field_simp [hσc, hsk]
    ring
  have hoff : c3 * c3 + (kSq k : ℂ) * (w3 * w3) = Complex.I * (mI : ℂ) / (σ : ℂ) := by
    have hc3sq : c3 * c3 = ((s - (mI : ℂ)) / s) / 2 := by
      dsimp [c3, r2]
      rw [← sq, div_pow, csqrt_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; ring
    have hw3sq : w3 * w3 = (2 * s * (s - (mI : ℂ)))⁻¹ := by
      dsimp [w3, r2]
      rw [← sq, inv_pow, mul_pow, csqrt_sq, ← Complex.ofReal_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; ring
    have hσ2c : ((σ ^ 2 : ℝ) : ℂ) = (kSq k : ℂ) - (mI : ℂ) ^ 2 := by exact_mod_cast hσ2
    have hksq_eq : (kSq k : ℂ) = -(s + (mI : ℂ)) * (s - (mI : ℂ)) := by
      have hs2c : s ^ 2 = -((σ ^ 2 : ℝ) : ℂ) := by
        dsimp [s]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]; ring
      linear_combination hs2c - hσ2c
    have hsm_ne : s - (mI : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [s] at this; exact hmI this
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    rw [hc3sq, hw3sq, hksq_eq]
    field_simp [hs_ne, hsm_ne, hσc]
    dsimp [s]; ring_nf; simp only [Complex.I_sq, I_cube, I_four]; ring
  have hoff_conj : c1 * c1 + (kSq k : ℂ) * (w1 * w1) = -(Complex.I * (mI : ℂ) / (σ : ℂ)) := by
    have h := congrArg (starRingEnd ℂ) hoff
    simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, hcc3, hcw3] at h
    linear_combination h
  have hgram : gramMatrix k mI =
      !![0, 0, Complex.I * (mI : ℂ) / (σ : ℂ), 0;
         0, 0, 0, Complex.I * (mI : ℂ) / (σ : ℂ);
         -(Complex.I * (mI : ℂ) / (σ : ℂ)), 0, 0, 0;
         0, -(Complex.I * (mI : ℂ) / (σ : ℂ)), 0, 0] := by
    have hk_eq : (kSq k : ℂ) = (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 := by
      simp [kSq]
    have h00 : c3 * c1 + ((-(k 2 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2) + ((k 0 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2)) *
        (-(w3 * w1)) = 0 := by
      linear_combination hdiag + hk_eq * (w3 * w1)
    have h02 : c3 * c3 + ((k 2 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 3 : ℂ) ^ 2 - (k 0 : ℂ) ^ 2) *
        (-(w3 * w3)) = Complex.I * (mI : ℂ) / (σ : ℂ) := by
      linear_combination hoff - hk_eq * (w3 * w3)
    have h20 : c1 * c1 + ((k 2 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 3 : ℂ) ^ 2 - (k 0 : ℂ) ^ 2) *
        (-(w1 * w1)) = -(Complex.I * (mI : ℂ) / (σ : ℂ)) := by
      linear_combination hoff_conj - hk_eq * (w1 * w1)
    have hs_flip : sVal (flipK0 k) mI = s := by rw [sVal_flipK0, hs]
    have hw1_def : (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹ = w1 := rfl
    have hc1_def : csqrt ((s + (mI : ℂ)) / s) / r2 = c1 := rfl
    have hw3_def : (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹ = w3 := rfl
    have hc3_def : csqrt ((s - (mI : ℂ)) / s) / r2 = c3 := rfl
    have hr2_def : (Real.sqrt 2 : ℂ) = r2 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [gramMatrix, fTilde, fVec, hs_flip, hs, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.cons_val_fin_one, Matrix.of_apply,
        Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.tail_cons, Matrix.vecHead, Matrix.vecTail,
        hr2_def, hw1_def, hc1_def, hw3_def, hc3_def,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
      simp only [flipK0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Complex.ofReal_neg,
        map_mul, map_add, map_sub, map_neg, map_zero, Complex.conj_ofReal, Complex.conj_I,
        hcw1, hcc1, hcw3, hcc3,
        mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
      (try ring_nf; try simp only [Complex.I_sq]; try ring)
    all_goals first | ring | linear_combination h00 | linear_combination -h00 |
      linear_combination h02 | linear_combination -h02 |
      linear_combination h20 | linear_combination -h20
  refine ⟨hgram, ?_⟩
  rw [trace_projSum_eq_trace_gram, hgram]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four]

/-- **Defect 3 (branch-cut flip in `k^2 > m_I^2`, `m_I > 0`):**
Even at `k⃗ = 0` (where `M = Mflip`), `f_3` and `f_4` fail `Mflip f_i = ξ_i f_i` because of the
principal square-root branch cut, whereas `f_1` and `f_2` succeed. -/
theorem branch_cut_flip_e_pos {k : Fin 4 → ℝ} {mR mI : ℝ} (hmI : 0 < mI) (hgt : mI ^ 2 < kSq k) :
    diracMflip k mR mI *ᵥ fVec k mI 0 = xiVal k mR mI 0 • fVec k mI 0 ∧
    diracMflip k mR mI *ᵥ fVec k mI 1 = xiVal k mR mI 1 • fVec k mI 1 ∧
    diracMflip k mR mI *ᵥ fVec k mI 2 ≠ xiVal k mR mI 2 • fVec k mI 2 ∧
    diracMflip k mR mI *ᵥ fVec k mI 3 ≠ xiVal k mR mI 3 • fVec k mI 3 := by
  set σ : ℝ := Real.sqrt (kSq k - mI ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
  have hσ2 : σ ^ 2 = kSq k - mI ^ 2 := Real.sq_sqrt (sub_pos.mpr hgt).le
  have hkpos : 0 < kSq k := lt_of_le_of_lt (sq_nonneg mI) hgt
  set s : ℂ := Complex.I * (σ : ℂ)
  have hs : sVal k mI = s := sVal_timelike hgt
  have hs_ne : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne')
  have hsp_ne : s + (mI : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hsm_ne : s - (mI : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hnoflip : csqrt ((s + (mI : ℂ)) / s) * csqrt (s * (s + (mI : ℂ))) = s + (mI : ℂ) :=
    csqrt_no_flip hσ hmI
  have hflip : csqrt ((s - (mI : ℂ)) / s) * csqrt (s * (s - (mI : ℂ))) = -(s - (mI : ℂ)) :=
    csqrt_branch_flip hσ hmI
  have hksq_s : (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 =
      (mI : ℂ) ^ 2 - s ^ 2 := by
    have hs2c : s ^ 2 = -((σ ^ 2 : ℝ) : ℂ) := by
      dsimp [s]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]; ring
    have hσ2c : ((σ ^ 2 : ℝ) : ℂ) = (kSq k : ℂ) - (mI : ℂ) ^ 2 := by exact_mod_cast hσ2
    have h2 : (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 = (kSq k : ℂ) := by
      simp [kSq]
    rw [h2]; linear_combination hs2c - hσ2c
  set r2 : ℂ := (Real.sqrt 2 : ℂ)
  set w1 : ℂ := (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹
  set c1 : ℂ := csqrt ((s + (mI : ℂ)) / s) / r2
  set w3 : ℂ := (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹
  set c3 : ℂ := csqrt ((s - (mI : ℂ)) / s) / r2
  have hc1_eq : c1 = (s + (mI : ℂ)) * w1 := by
    dsimp [c1, w1, r2]
    have hne := csqrt_ne_zero (mul_ne_zero hs_ne hsp_ne)
    have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne, hr2]; exact hnoflip
  have hc3_eq : c3 = -(s - (mI : ℂ)) * w3 := by
    dsimp [c3, w3, r2]
    have hne := csqrt_ne_zero (mul_ne_zero hs_ne hsm_ne)
    have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne, hr2]; exact hflip
  have hw3_ne : w3 ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
      (csqrt_ne_zero (mul_ne_zero hs_ne hsm_ne)))
  have hk_ne : (kSq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext r; fin_cases r <;>
      simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        show (Real.sqrt 2 : ℂ) * csqrt (s * (s + (mI : ℂ))) = r2 * csqrt (s * (s + (mI : ℂ))) from rfl,
        show csqrt ((s + (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c1 from rfl,
        show (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹ = w1 from rfl, hc1_eq] <;>
      (ring_nf; simp only [Complex.I_sq, I_cube, I_four]; try ring)
    linear_combination Complex.I * w1 * hksq_s
  · ext r; fin_cases r <;>
      simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        show (Real.sqrt 2 : ℂ) * csqrt (s * (s + (mI : ℂ))) = r2 * csqrt (s * (s + (mI : ℂ))) from rfl,
        show csqrt ((s + (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c1 from rfl,
        show (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹ = w1 from rfl, hc1_eq] <;>
      (ring_nf; simp only [Complex.I_sq, I_cube, I_four]; try ring)
    linear_combination Complex.I * w1 * hksq_s
  · intro heq
    have hr3 := congrFun heq 3
    simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      show (Real.sqrt 2 : ℂ) * csqrt (s * (s - (mI : ℂ))) = r2 * csqrt (s * (s - (mI : ℂ))) from rfl,
      show csqrt ((s - (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c3 from rfl,
      show (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹ = w3 from rfl, hc3_eq] at hr3
    have hbad : (-2 * Complex.I) * (kSq k : ℂ) * w3 = 0 := by
      have hk_eq : (kSq k : ℂ) = (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 := by
        simp [kSq]
      rw [hk_eq]
      ring_nf at hr3 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr3 ⊢
      linear_combination hr3 - Complex.I * w3 * hksq_s
    exact mul_ne_zero (mul_ne_zero (by simp [Complex.I_ne_zero]) hk_ne) hw3_ne hbad
  · intro heq
    have hr2 := congrFun heq 2
    simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      show (Real.sqrt 2 : ℂ) * csqrt (s * (s - (mI : ℂ))) = r2 * csqrt (s * (s - (mI : ℂ))) from rfl,
      show csqrt ((s - (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c3 from rfl,
      show (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹ = w3 from rfl, hc3_eq] at hr2
    have hbad : (-2 * Complex.I) * (kSq k : ℂ) * w3 = 0 := by
      have hk_eq : (kSq k : ℂ) = (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 := by
        simp [kSq]
      rw [hk_eq]
      ring_nf at hr2 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr2 ⊢
      linear_combination hr2 - Complex.I * w3 * hksq_s
    exact mul_ne_zero (mul_ne_zero (by simp [Complex.I_ne_zero]) hk_ne) hw3_ne hbad

/-- **Defect 3 (branch-cut flip in `k^2 > m_I^2`, `m_I < 0`):**
For `m_I < 0`, `f_1` and `f_2` fail even for `Mflip(k)`, while `f_3` and `f_4` succeed. -/
theorem branch_cut_flip_e_neg {k : Fin 4 → ℝ} {mR mI : ℝ} (hmI : mI < 0) (hgt : mI ^ 2 < kSq k) :
    diracMflip k mR mI *ᵥ fVec k mI 0 ≠ xiVal k mR mI 0 • fVec k mI 0 ∧
    diracMflip k mR mI *ᵥ fVec k mI 1 ≠ xiVal k mR mI 1 • fVec k mI 1 ∧
    diracMflip k mR mI *ᵥ fVec k mI 2 = xiVal k mR mI 2 • fVec k mI 2 ∧
    diracMflip k mR mI *ᵥ fVec k mI 3 = xiVal k mR mI 3 • fVec k mI 3 := by
  set a : ℝ := -mI
  have ha : 0 < a := by linarith
  set σ : ℝ := Real.sqrt (kSq k - mI ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
  have hσ2 : σ ^ 2 = kSq k - mI ^ 2 := Real.sq_sqrt (sub_pos.mpr hgt).le
  have hkpos : 0 < kSq k := lt_of_le_of_lt (sq_nonneg mI) hgt
  set s : ℂ := Complex.I * (σ : ℂ)
  have hs : sVal k mI = s := sVal_timelike hgt
  have hs_ne : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne')
  have hsp_eq : s + (mI : ℂ) = s - (a : ℂ) := by dsimp [a]; push_cast; ring
  have hsm_eq : s - (mI : ℂ) = s + (a : ℂ) := by dsimp [a]; push_cast; ring
  have hsp_ne : s + (mI : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hsm_ne : s - (mI : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hflip : csqrt ((s + (mI : ℂ)) / s) * csqrt (s * (s + (mI : ℂ))) = -(s + (mI : ℂ)) := by
    rw [hsp_eq]; exact csqrt_branch_flip hσ ha
  have hnoflip : csqrt ((s - (mI : ℂ)) / s) * csqrt (s * (s - (mI : ℂ))) = s - (mI : ℂ) := by
    rw [hsm_eq]; exact csqrt_no_flip hσ ha
  have hksq_s : (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 =
      (mI : ℂ) ^ 2 - s ^ 2 := by
    have hs2c : s ^ 2 = -((σ ^ 2 : ℝ) : ℂ) := by
      dsimp [s]; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]; ring
    have hσ2c : ((σ ^ 2 : ℝ) : ℂ) = (kSq k : ℂ) - (mI : ℂ) ^ 2 := by exact_mod_cast hσ2
    have h2 : (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 = (kSq k : ℂ) := by
      simp [kSq]
    rw [h2]; linear_combination hs2c - hσ2c
  set r2 : ℂ := (Real.sqrt 2 : ℂ)
  set w1 : ℂ := (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹
  set c1 : ℂ := csqrt ((s + (mI : ℂ)) / s) / r2
  set w3 : ℂ := (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹
  set c3 : ℂ := csqrt ((s - (mI : ℂ)) / s) / r2
  have hc1_eq : c1 = -(s + (mI : ℂ)) * w1 := by
    dsimp [c1, w1, r2]
    have hne := csqrt_ne_zero (mul_ne_zero hs_ne hsp_ne)
    have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne, hr2]; exact hflip
  have hc3_eq : c3 = (s - (mI : ℂ)) * w3 := by
    dsimp [c3, w3, r2]
    have hne := csqrt_ne_zero (mul_ne_zero hs_ne hsm_ne)
    have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne, hr2]; exact hnoflip
  have hw1_ne : w1 ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
      (csqrt_ne_zero (mul_ne_zero hs_ne hsp_ne)))
  have hk_ne : (kSq k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkpos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hr3 := congrFun heq 3
    simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      show (Real.sqrt 2 : ℂ) * csqrt (s * (s + (mI : ℂ))) = r2 * csqrt (s * (s + (mI : ℂ))) from rfl,
      show csqrt ((s + (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c1 from rfl,
      show (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹ = w1 from rfl, hc1_eq] at hr3
    have hbad : (2 * Complex.I) * (kSq k : ℂ) * w1 = 0 := by
      have hk_eq : (kSq k : ℂ) = (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 := by
        simp [kSq]
      rw [hk_eq]
      ring_nf at hr3 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr3 ⊢
      linear_combination hr3 + Complex.I * w1 * hksq_s
    exact mul_ne_zero (mul_ne_zero (by simp [Complex.I_ne_zero]) hk_ne) hw1_ne hbad
  · intro heq
    have hr2 := congrFun heq 2
    simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      show (Real.sqrt 2 : ℂ) * csqrt (s * (s + (mI : ℂ))) = r2 * csqrt (s * (s + (mI : ℂ))) from rfl,
      show csqrt ((s + (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c1 from rfl,
      show (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹ = w1 from rfl, hc1_eq] at hr2
    have hbad : (2 * Complex.I) * (kSq k : ℂ) * w1 = 0 := by
      have hk_eq : (kSq k : ℂ) = (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 := by
        simp [kSq]
      rw [hk_eq]
      ring_nf at hr2 ⊢; simp only [Complex.I_sq, I_cube, I_four] at hr2 ⊢
      linear_combination hr2 + Complex.I * w1 * hksq_s
    exact mul_ne_zero (mul_ne_zero (by simp [Complex.I_ne_zero]) hk_ne) hw1_ne hbad
  · ext r; fin_cases r <;>
      simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        show (Real.sqrt 2 : ℂ) * csqrt (s * (s - (mI : ℂ))) = r2 * csqrt (s * (s - (mI : ℂ))) from rfl,
        show csqrt ((s - (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c3 from rfl,
        show (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹ = w3 from rfl, hc3_eq] <;>
      (ring_nf; simp only [Complex.I_sq, I_cube, I_four]; try ring)
    linear_combination -Complex.I * w3 * hksq_s
  · ext r; fin_cases r <;>
      simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        show (Real.sqrt 2 : ℂ) * csqrt (s * (s - (mI : ℂ))) = r2 * csqrt (s * (s - (mI : ℂ))) from rfl,
        show csqrt ((s - (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c3 from rfl,
        show (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹ = w3 from rfl, hc3_eq] <;>
      (ring_nf; simp only [Complex.I_sq, I_cube, I_four]; try ring)
    linear_combination -Complex.I * w3 * hksq_s

/-! ## Defect 4: Nonzero Dirac-adjoint norm in `k^2 > m_I^2` -/

/-- For all `k : Fin 4 → ℝ`, `m_I ≠ 0`, and `k^2 > m_I^2`:
`f̄_1 f_1 = f̄_3 f_3 = sgn(m_I) * (k^0 - k^3) / √(k^2) ≠ 0`,
`f̄_2 f_2 = f̄_4 f_4 = sgn(m_I) * (k^0 + k^3) / √(k^2) ≠ 0`. -/
theorem dirac_norm_e_general {k : Fin 4 → ℝ} {mI : ℝ} (hmI : mI ≠ 0) (hgt : mI ^ 2 < kSq k) :
    let sgn : ℝ := if 0 < mI then 1 else -1
    let r : ℝ := Real.sqrt (kSq k)
    diracNorm k mI 0 = ((sgn * (k 0 - k 3) / r : ℝ) : ℂ) ∧
    diracNorm k mI 1 = ((sgn * (k 0 + k 3) / r : ℝ) : ℂ) ∧
    diracNorm k mI 2 = ((sgn * (k 0 - k 3) / r : ℝ) : ℂ) ∧
    diracNorm k mI 3 = ((sgn * (k 0 + k 3) / r : ℝ) : ℂ) ∧
    ∀ i : Fin 4, diracNorm k mI i ≠ 0 := by
  intro sgn r
  have hkpos : 0 < kSq k := lt_of_le_of_lt (sq_nonneg mI) hgt
  have hrpos : 0 < r := Real.sqrt_pos.mpr hkpos
  set σ : ℝ := Real.sqrt (kSq k - mI ^ 2)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hgt)
  set s : ℂ := Complex.I * (σ : ℂ)
  have hs : sVal k mI = s := sVal_timelike hgt
  have hs_ne : s ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne')
  have hsp_ne : s + (mI : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; exact hmI this
  have hsm_ne : s - (mI : ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; exact hmI this
  have hnorm_p : ‖s + (mI : ℂ)‖ = r := by
    have hσ2 : σ ^ 2 = kSq k - mI ^ 2 := Real.sq_sqrt (sub_pos.mpr hgt).le
    have hnsq : Complex.normSq (s + (mI : ℂ)) = kSq k := by
      simp [s, Complex.normSq_apply]; linarith
    dsimp [r]; rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hnsq]
  have hnorm_m : ‖s - (mI : ℂ)‖ = r := by
    have hσ2 : σ ^ 2 = kSq k - mI ^ 2 := Real.sq_sqrt (sub_pos.mpr hgt).le
    have hnsq : Complex.normSq (s - (mI : ℂ)) = kSq k := by
      simp [s, Complex.normSq_apply]; linarith
    dsimp [r]; rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hnsq]
  set r2 : ℂ := (Real.sqrt 2 : ℂ)
  set w1 : ℂ := (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹
  set c1 : ℂ := csqrt ((s + (mI : ℂ)) / s) / r2
  set w3 : ℂ := (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹
  set c3 : ℂ := csqrt ((s - (mI : ℂ)) / s) / r2
  have hw1_nsq : Complex.normSq w1 = (2 * σ * r)⁻¹ := by
    dsimp [w1, r2]
    rw [map_inv₀, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      normSq_csqrt, norm_mul, show ‖s‖ = σ by simp [s, abs_of_pos hσ], hnorm_p]
    ring
  have hw3_nsq : Complex.normSq w3 = (2 * σ * r)⁻¹ := by
    dsimp [w3, r2]
    rw [map_inv₀, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      normSq_csqrt, norm_mul, show ‖s‖ = σ by simp [s, abs_of_pos hσ], hnorm_m]
    ring
  have hc1_rel : c1 = ((sgn : ℂ) * (s + (mI : ℂ))) * w1 := by
    dsimp [c1, w1, r2, sgn]
    have hne := csqrt_ne_zero (mul_ne_zero hs_ne hsp_ne)
    have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    split_ifs with hpos
    · field_simp [hne, hr2]
      have h := csqrt_no_flip hσ hpos
      push_cast; linear_combination h
    · have hneg : 0 < -mI := by linarith [lt_of_le_of_ne (not_lt.mp hpos) hmI]
      field_simp [hne, hr2]
      have h := csqrt_branch_flip hσ hneg
      have h' : csqrt ((s + (mI : ℂ)) / s) * csqrt (s * (s + (mI : ℂ))) = -(s + (mI : ℂ)) := by
        simpa [s, Complex.ofReal_neg, sub_neg_eq_add] using h
      rw [h']
      push_cast; ring
  have hc3_rel : c3 = -((sgn : ℂ) * (s - (mI : ℂ))) * w3 := by
    dsimp [c3, w3, r2, sgn]
    have hne := csqrt_ne_zero (mul_ne_zero hs_ne hsm_ne)
    have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    split_ifs with hpos
    · field_simp [hne, hr2]
      have h := csqrt_branch_flip hσ hpos
      push_cast; linear_combination h
    · have hneg : 0 < -mI := by linarith [lt_of_le_of_ne (not_lt.mp hpos) hmI]
      field_simp [hne, hr2]
      have h := csqrt_no_flip hσ hneg
      have h' : csqrt ((s - (mI : ℂ)) / s) * csqrt (s * (s - (mI : ℂ))) = s - (mI : ℂ) := by
        simpa [s, Complex.ofReal_neg, sub_eq_add_neg] using h
      rw [h']
      push_cast; ring
  have hterm1 : -Complex.I * starRingEnd ℂ w1 * c1 + Complex.I * w1 * starRingEnd ℂ c1 =
      ((sgn / r : ℝ) : ℂ) := by
    rw [hc1_rel, map_mul, map_mul, map_add, Complex.conj_ofReal, Complex.conj_ofReal]
    have hcw : starRingEnd ℂ w1 * w1 = (Complex.normSq w1 : ℂ) := by rw [mul_comm, Complex.mul_conj]
    have hcs : starRingEnd ℂ s = -s := by simp [s]
    rw [hcs]
    have hcalc : -Complex.I * starRingEnd ℂ w1 * ((sgn : ℂ) * (s + (mI : ℂ)) * w1) +
        Complex.I * w1 * ((sgn : ℂ) * (-s + (mI : ℂ)) * starRingEnd ℂ w1) =
        (-2 * Complex.I * (sgn : ℂ) * s) * (starRingEnd ℂ w1 * w1) := by ring
    rw [hcalc, hcw, hw1_nsq]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    dsimp [s]; push_cast; field_simp [hσc, hrc]; ring_nf; simp only [Complex.I_sq]; ring
  have hterm3 : Complex.I * starRingEnd ℂ w3 * c3 - Complex.I * w3 * starRingEnd ℂ c3 =
      ((sgn / r : ℝ) : ℂ) := by
    rw [hc3_rel, map_mul, map_neg, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
    have hcw : starRingEnd ℂ w3 * w3 = (Complex.normSq w3 : ℂ) := by rw [mul_comm, Complex.mul_conj]
    have hcs : starRingEnd ℂ s = -s := by simp [s]
    rw [hcs]
    have hcalc : Complex.I * starRingEnd ℂ w3 * (-((sgn : ℂ) * (s - (mI : ℂ))) * w3) -
        Complex.I * w3 * (-((sgn : ℂ) * (-s - (mI : ℂ))) * starRingEnd ℂ w3) =
        (-2 * Complex.I * (sgn : ℂ) * s) * (starRingEnd ℂ w3 * w3) := by ring
    rw [hcalc, hcw, hw3_nsq]
    have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    dsimp [s]; push_cast; field_simp [hσc, hrc]; ring_nf; simp only [Complex.I_sq]; ring
  have h0 : diracNorm k mI 0 = ((sgn * (k 0 - k 3) / r : ℝ) : ℂ) := by
    simp only [diracNorm, fVec, hs, gamma0, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Matrix.tail_cons, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      map_mul, map_sub, map_zero, Complex.conj_ofReal, Complex.conj_I,
      show (Real.sqrt 2 : ℂ) * csqrt (s * (s + (mI : ℂ))) = r2 * csqrt (s * (s + (mI : ℂ))) from rfl,
      show csqrt ((s + (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c1 from rfl,
      show (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹ = w1 from rfl]
    calc
      _ = (-Complex.I * starRingEnd ℂ w1 * c1 + Complex.I * w1 * starRingEnd ℂ c1) *
            ((k 0 : ℂ) - (k 3 : ℂ)) := by ring
      _ = ((sgn / r : ℝ) : ℂ) * ((k 0 : ℂ) - (k 3 : ℂ)) := by rw [hterm1]
      _ = ((sgn * (k 0 - k 3) / r : ℝ) : ℂ) := by push_cast; ring
  have h1 : diracNorm k mI 1 = ((sgn * (k 0 + k 3) / r : ℝ) : ℂ) := by
    simp only [diracNorm, fVec, hs, gamma0, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Matrix.tail_cons, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      map_mul, map_add, map_zero, Complex.conj_ofReal, Complex.conj_I,
      show (Real.sqrt 2 : ℂ) * csqrt (s * (s + (mI : ℂ))) = r2 * csqrt (s * (s + (mI : ℂ))) from rfl,
      show csqrt ((s + (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c1 from rfl,
      show (r2 * csqrt (s * (s + (mI : ℂ))))⁻¹ = w1 from rfl]
    calc
      _ = (-Complex.I * starRingEnd ℂ w1 * c1 + Complex.I * w1 * starRingEnd ℂ c1) *
            ((k 0 : ℂ) + (k 3 : ℂ)) := by ring
      _ = ((sgn / r : ℝ) : ℂ) * ((k 0 : ℂ) + (k 3 : ℂ)) := by rw [hterm1]
      _ = ((sgn * (k 0 + k 3) / r : ℝ) : ℂ) := by push_cast; ring
  have h2 : diracNorm k mI 2 = ((sgn * (k 0 - k 3) / r : ℝ) : ℂ) := by
    simp only [diracNorm, fVec, hs, gamma0, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Matrix.tail_cons, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      map_mul, map_neg, map_sub, map_zero, Complex.conj_ofReal, Complex.conj_I,
      show (Real.sqrt 2 : ℂ) * csqrt (s * (s - (mI : ℂ))) = r2 * csqrt (s * (s - (mI : ℂ))) from rfl,
      show csqrt ((s - (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c3 from rfl,
      show (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹ = w3 from rfl]
    calc
      _ = (Complex.I * starRingEnd ℂ w3 * c3 - Complex.I * w3 * starRingEnd ℂ c3) *
            ((k 0 : ℂ) - (k 3 : ℂ)) := by ring
      _ = ((sgn / r : ℝ) : ℂ) * ((k 0 : ℂ) - (k 3 : ℂ)) := by rw [hterm3]
      _ = ((sgn * (k 0 - k 3) / r : ℝ) : ℂ) := by push_cast; ring
  have h3 : diracNorm k mI 3 = ((sgn * (k 0 + k 3) / r : ℝ) : ℂ) := by
    simp only [diracNorm, fVec, hs, gamma0, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Matrix.tail_cons, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      map_mul, map_neg, map_add, map_zero, Complex.conj_ofReal, Complex.conj_I,
      show (Real.sqrt 2 : ℂ) * csqrt (s * (s - (mI : ℂ))) = r2 * csqrt (s * (s - (mI : ℂ))) from rfl,
      show csqrt ((s - (mI : ℂ)) / s) / (Real.sqrt 2 : ℂ) = c3 from rfl,
      show (r2 * csqrt (s * (s - (mI : ℂ))))⁻¹ = w3 from rfl]
    calc
      _ = (Complex.I * starRingEnd ℂ w3 * c3 - Complex.I * w3 * starRingEnd ℂ c3) *
            ((k 0 : ℂ) + (k 3 : ℂ)) := by ring
      _ = ((sgn / r : ℝ) : ℂ) * ((k 0 : ℂ) + (k 3 : ℂ)) := by rw [hterm3]
      _ = ((sgn * (k 0 + k 3) / r : ℝ) : ℂ) := by push_cast; ring
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  have hdiff_ne : k 0 - k 3 ≠ 0 := by
    intro hd; have hk03 : k 0 = k 3 := by linarith
    rw [kSq, hk03] at hkpos; nlinarith [sq_nonneg (k 1), sq_nonneg (k 2)]
  have hsum_ne : k 0 + k 3 ≠ 0 := by
    intro hs0; have hk03 : k 0 = -k 3 := by linarith
    rw [kSq, hk03] at hkpos; nlinarith [sq_nonneg (k 1), sq_nonneg (k 2)]
  refine ⟨h0, h1, h2, h3, fun i => ?_⟩
  fin_cases i
  · change diracNorm k mI 0 ≠ 0; rw [h0]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero hsgn_ne hdiff_ne) hrpos.ne')
  · change diracNorm k mI 1 ≠ 0; rw [h1]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero hsgn_ne hsum_ne) hrpos.ne')
  · change diracNorm k mI 2 ≠ 0; rw [h2]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero hsgn_ne hdiff_ne) hrpos.ne')
  · change diracNorm k mI 3 ≠ 0; rw [h3]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero hsgn_ne hsum_ne) hrpos.ne')

/-! ## Defect 5: Singular loci at `k^2 = 0` and Jordan-block defect at `k^2 = m_I^2` -/

theorem singular_kSq_zero_pos {k : Fin 4 → ℝ} {mI : ℝ} (hmI : 0 < mI) (hk0 : kSq k = 0) :
    sVal k mI * (sVal k mI - (mI : ℂ)) = 0 := by
  unfold sVal
  rw [hk0, sub_zero, csqrt_ofReal_nonneg (sq_nonneg mI), Real.sqrt_sq hmI.le]
  ring

theorem singular_kSq_zero_neg {k : Fin 4 → ℝ} {mI : ℝ} (hmI : mI < 0) (hk0 : kSq k = 0) :
    sVal k mI * (sVal k mI + (mI : ℂ)) = 0 := by
  unfold sVal
  rw [hk0, sub_zero, csqrt_ofReal_nonneg (sq_nonneg mI), Real.sqrt_sq_eq_abs, abs_of_neg hmI]
  push_cast; ring

/-- At `k^2 = m_I^2` with `(k, m_I) ≠ (0, 0)`, `N = M(k) + m_R I_4` satisfies `N^2 = 0` and
`N ≠ 0`, so `M(k)` is **not diagonalizable** over `ℂ` (no invertible `S` makes `S⁻¹ M S`
diagonal). -/
theorem jordan_defect_at_degenerate {k : Fin 4 → ℝ} {mR mI : ℝ}
    (hdeg : kSq k = mI ^ 2) (hne : k ≠ 0 ∨ mI ≠ 0) :
    diracN k mI * diracN k mI = 0 ∧
    diracN k mI ≠ 0 ∧
    ¬ ∃ (S : Matrix (Fin 4) (Fin 4) ℂ) (d : Fin 4 → ℂ),
        IsUnit S.det ∧ S⁻¹ * diracM k mR mI * S = Matrix.diagonal d := by
  have hN2 : diracN k mI * diracN k mI = 0 := by
    rw [diracN_sq_eq, hdeg, sub_self]
    simp
  have hNne : diracN k mI ≠ 0 := by
    intro h0
    have hentry := fun a b : Fin 4 => congrFun (congrFun h0 a) b
    have h00 := hentry 0 0; have h02 := hentry 0 2; have h03 := hentry 0 3
    have h12 := hentry 1 2; have h13 := hentry 1 3
    simp [diracN, kslash, gamma0, gamma1, gamma2, gamma3, gamma5] at h00 h02 h03 h12 h13
    have hm0 : mI = 0 := h00
    have hk0 : k 0 = 0 := by
      have h1 : k 0 - k 3 = 0 := by have := congrArg Complex.re h02; simp at this; linarith
      have h2 : k 0 + k 3 = 0 := by have := congrArg Complex.re h13; simp at this; linarith
      linarith
    have hk3 : k 3 = 0 := by
      have h1 : k 0 - k 3 = 0 := by have := congrArg Complex.re h02; simp at this; linarith
      linarith
    have hk1 : k 1 = 0 := by have := congrArg Complex.re h03; simp at this; exact this
    have hk2 : k 2 = 0 := by have := congrArg Complex.im h03; simp at this; exact this
    rcases hne with hk | hm
    · apply hk; funext i; fin_cases i <;> assumption
    · exact hm hm0
  refine ⟨hN2, hNne, ?_⟩
  rintro ⟨S, d, hSdet, hdiag⟩
  have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hSdet
  have hmul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSdet
  have hNdiag : S⁻¹ * diracN k mI * S = Matrix.diagonal (fun i => d i + (mR : ℂ)) := by
    have hM : diracN k mI = diracM k mR mI + (mR : ℂ) • 1 := by
      rw [diracM_eq_diracN]; abel
    rw [hM, Matrix.mul_add, Matrix.add_mul, hdiag, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hinv_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have hD2 : Matrix.diagonal (fun i => (d i + (mR : ℂ)) ^ 2) = 0 := by
    have hsq : (S⁻¹ * diracN k mI * S) * (S⁻¹ * diracN k mI * S) = 0 := by
      calc
        (S⁻¹ * diracN k mI * S) * (S⁻¹ * diracN k mI * S)
          = S⁻¹ * diracN k mI * (S * S⁻¹) * diracN k mI * S := by simp [Matrix.mul_assoc]
        _ = S⁻¹ * (diracN k mI * diracN k mI) * S := by rw [hmul_inv]; simp [Matrix.mul_assoc]
        _ = 0 := by rw [hN2]; simp
    rw [hNdiag, Matrix.diagonal_mul_diagonal] at hsq
    simpa [sq] using hsq
  have hD0 : Matrix.diagonal (fun i => d i + (mR : ℂ)) = 0 := by
    ext i j
    have hij := congrFun (congrFun hD2 i) j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] at hij ⊢
    all_goals exact hij
  rw [hD0] at hNdiag
  have hN0 : diracN k mI = 0 := by
    calc
      diracN k mI = (S * S⁻¹) * diracN k mI * (S * S⁻¹) := by rw [hmul_inv]; simp
      _ = S * (S⁻¹ * diracN k mI * S) * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [hNdiag]; simp
  exact hNne hN0

theorem degenerate_trivial (mR : ℝ) :
    diracM 0 mR 0 = (-(mR : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5]

/-! ## Corrected branch-cut-free unconjugated biorthogonal spectral resolution (`k^2 ≠ m_I^2`) -/

/-- For a nonzero root `s^2 = m_I^2 - k^2`, the matrix `P_- = (1/2)(I_4 + (i/s) N)`
is the spectral projector for eigenvalue `-m_R - i s`. -/
def Pminus (k : Fin 4 → ℝ) (mI : ℝ) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 : ℂ) / 2) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (Complex.I / s) • diracN k mI)

/-- For a nonzero root `s^2 = m_I^2 - k^2`, the matrix `P_+ = (1/2)(I_4 - (i/s) N)`
is the spectral projector for eigenvalue `-m_R + i s`. -/
def Pplus (k : Fin 4 → ℝ) (mI : ℝ) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 : ℂ) / 2) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I / s) • diracN k mI)

theorem projector_properties (k : Fin 4 → ℝ) (mR mI : ℝ) {s : ℂ}
    (hs : s ≠ 0) (hs2 : s ^ 2 = ((mI ^ 2 - kSq k : ℝ) : ℂ)) :
    Pminus k mI s + Pplus k mI s = 1 ∧
    Pminus k mI s * Pminus k mI s = Pminus k mI s ∧
    Pplus k mI s * Pplus k mI s = Pplus k mI s ∧
    Pminus k mI s * Pplus k mI s = 0 ∧
    Matrix.trace (Pminus k mI s) = 2 ∧
    Matrix.trace (Pplus k mI s) = 2 ∧
    (-(mR : ℂ) - Complex.I * s) • Pminus k mI s +
      (-(mR : ℂ) + Complex.I * s) • Pplus k mI s = diracM k mR mI := by
  have hQ2 : ((Complex.I / s) • diracN k mI) * ((Complex.I / s) • diracN k mI) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, diracN_sq_eq, smul_smul]
    have hcoeff : Complex.I / s * (Complex.I / s) * ((kSq k - mI ^ 2 : ℝ) : ℂ) = 1 := by
      have hsub : ((kSq k - mI ^ 2 : ℝ) : ℂ) = -s ^ 2 := by
        have h2 : ((mI ^ 2 - kSq k : ℝ) : ℂ) = (mI : ℂ) ^ 2 - (kSq k : ℂ) := by push_cast; rfl
        rw [h2] at hs2; push_cast; linear_combination hs2
      rw [hsub]; field_simp [hs]; simp [Complex.I_sq]
    rw [hcoeff, one_smul]
  have htrN : Matrix.trace (diracN k mI) = 0 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, diracN, kslash,
      gamma0, gamma1, gamma2, gamma3, gamma5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; simp [Pminus, Pplus]; ring
  · unfold Pminus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQ2]
    ext i j; simp; ring
  · unfold Pplus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQ2]
    ext i j; simp; ring
  · unfold Pminus Pplus
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQ2]
    ext i j; simp
  · simp [Pminus, Matrix.trace_smul, Matrix.trace_add, htrN]; norm_num
  · simp [Pplus, Matrix.trace_smul, Matrix.trace_sub, htrN]; norm_num
  · unfold Pminus Pplus
    rw [diracM_eq_diracN]
    ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
    field_simp [hs]; ring_nf; simp only [Complex.I_sq]; ring

/-- Off the pole `k^2 = m_R^2 + m_I^2`, the rational matrix is a two-sided inverse.
The result includes the repeated root `k^2 = m_I^2` whenever `m_R ≠ 0`. -/
theorem dirac_inverse_off_pole (k : Fin 4 → ℝ) (mR mI : ℝ)
    (hns : kSq k ≠ mR ^ 2 + mI ^ 2) :
    let invM : Matrix (Fin 4) (Fin 4) ℂ :=
      ((kSq k - mR ^ 2 - mI ^ 2 : ℝ) : ℂ)⁻¹ •
        (kslash k + (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * (mI : ℂ)) • gamma5)
    diracM k mR mI * invM = 1 ∧ invM * diracM k mR mI = 1 := by
  intro invM
  have hden_ne : ((kSq k - mR ^ 2 - mI ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun h => hns (by linarith))
  have hanticomm : kslash k * gamma5 = -(gamma5 * kslash k) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kslash, gamma0, gamma1, gamma2, gamma3, gamma5, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring
  have hgamma5_sq : gamma5 * gamma5 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gamma5, Matrix.mul_apply, Fin.sum_univ_four]
  have hkslash_sq : kslash k * kslash k = ((kSq k : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kslash, kSq, gamma0, gamma1, gamma2, gamma3, Matrix.mul_apply, Fin.sum_univ_four] <;>
      ring_nf <;> simp only [Complex.I_sq] <;> ring
  constructor
  · have hprod_m : diracM k mR mI * (kslash k + (mR : ℂ) • 1 - (Complex.I * (mI : ℂ)) • gamma5) =
        ((kSq k - mR ^ 2 - mI ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      unfold diracM
      calc
        (kslash k - (mR : ℂ) • 1 - (Complex.I * (mI : ℂ)) • gamma5) *
            (kslash k + (mR : ℂ) • 1 - (Complex.I * (mI : ℂ)) • gamma5)
          = kslash k * kslash k - (Complex.I * (mI : ℂ)) • (kslash k * gamma5) -
              (Complex.I * (mI : ℂ)) • (gamma5 * kslash k) -
              ((mR : ℂ) ^ 2) • 1 + ((Complex.I * (mI : ℂ)) ^ 2) • (gamma5 * gamma5) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
            ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
        _ = ((kSq k - mR ^ 2 - mI ^ 2 : ℝ) : ℂ) • 1 := by
            rw [hkslash_sq, hgamma5_sq, hanticomm]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul]
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
    unfold invM
    rw [Matrix.mul_smul, hprod_m, smul_smul, inv_mul_cancel₀ hden_ne, one_smul]
  · have hprod_m : (kslash k + (mR : ℂ) • 1 - (Complex.I * (mI : ℂ)) • gamma5) * diracM k mR mI =
        ((kSq k - mR ^ 2 - mI ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      unfold diracM
      calc
        (kslash k + (mR : ℂ) • 1 - (Complex.I * (mI : ℂ)) • gamma5) *
            (kslash k - (mR : ℂ) • 1 - (Complex.I * (mI : ℂ)) • gamma5)
          = kslash k * kslash k - (Complex.I * (mI : ℂ)) • (kslash k * gamma5) -
              (Complex.I * (mI : ℂ)) • (gamma5 * kslash k) -
              ((mR : ℂ) ^ 2) • 1 + ((Complex.I * (mI : ℂ)) ^ 2) • (gamma5 * gamma5) := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
            ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
        _ = ((kSq k - mR ^ 2 - mI ^ 2 : ℝ) : ℂ) • 1 := by
            rw [hkslash_sq, hgamma5_sq, hanticomm]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
              smul_eq_mul]
            push_cast; ring_nf; simp only [Complex.I_sq]; ring
    unfold invM
    rw [Matrix.smul_mul, hprod_m, smul_smul, inv_mul_cancel₀ hden_ne, one_smul]

/-- For either nonzero root `s^2 = m_I^2 - k^2`, the reciprocal-eigenvalue sum
agrees with the two-sided inverse whenever `k^2 ≠ m_R^2 + m_I^2`. -/
theorem resolvent_eq_inv (k : Fin 4 → ℝ) (mR mI : ℝ) {s : ℂ}
    (hs : s ≠ 0) (hs2 : s ^ 2 = ((mI ^ 2 - kSq k : ℝ) : ℂ))
    (hns : kSq k ≠ mR ^ 2 + mI ^ 2) :
    let invM : Matrix (Fin 4) (Fin 4) ℂ :=
      ((kSq k - mR ^ 2 - mI ^ 2 : ℝ) : ℂ)⁻¹ •
        (kslash k + (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * (mI : ℂ)) • gamma5)
    (-(mR : ℂ) - Complex.I * s)⁻¹ • Pminus k mI s +
      (-(mR : ℂ) + Complex.I * s)⁻¹ • Pplus k mI s = invM ∧
    diracM k mR mI * invM = 1 ∧
    invM * diracM k mR mI = 1 := by
  intro invM
  have hden_ne : ((kSq k - mR ^ 2 - mI ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fun h => hns (by linarith))
  have hprod : (-(mR : ℂ) - Complex.I * s) * (-(mR : ℂ) + Complex.I * s) =
      -((kSq k - mR ^ 2 - mI ^ 2 : ℝ) : ℂ) := by
    push_cast at hs2 ⊢
    linear_combination (-s ^ 2) * (by simp [Complex.I_sq] : Complex.I ^ 2 + 1 = 0) + hs2
  have hxm : (-(mR : ℂ) - Complex.I * s) ≠ 0 := fun h => hden_ne (by
    rw [h, zero_mul] at hprod; exact neg_eq_zero.mp hprod.symm)
  have hxp : (-(mR : ℂ) + Complex.I * s) ≠ 0 := fun h => hden_ne (by
    rw [h, mul_zero] at hprod; exact neg_eq_zero.mp hprod.symm)
  refine ⟨?_, dirac_inverse_off_pole k mR mI hns⟩
  unfold Pminus Pplus invM diracN
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hxm, hxp, hs, hden_ne]
  have hmul_eq : (-(mR : ℂ) - Complex.I * s) * (-(mR : ℂ) + Complex.I * s) =
      -((kSq k : ℂ) - (mR : ℂ) ^ 2 - (mI : ℂ) ^ 2) := by
    push_cast at hprod; exact hprod
  rw [show s * (-(mR : ℂ) - Complex.I * s) * 2 * (-(mR : ℂ) + Complex.I * s) =
      2 * s * ((-(mR : ℂ) - Complex.I * s) * (-(mR : ℂ) + Complex.I * s)) by ring, hmul_eq]
  push_cast; ring_nf; simp only [Complex.I_sq, I_cube, I_four]; ring

/-- For either nonzero root `s^2 = m_I^2 - k^2`, these columns form the right eigenvectors
in `biorth_resolution`. Their entries are polynomial on each of the two branches selected
by `s + m_I ≠ 0`. -/
def uVec (k : Fin 4 → ℝ) (mI : ℝ) (s : ℂ) (i : Fin 4) : Fin 4 → ℂ :=
  if s + (mI : ℂ) ≠ 0 then
    match i with
    | 0 => ![-(k 2 : ℂ) - Complex.I * k 1, Complex.I * (k 0 + k 3 : ℂ), 0, s + (mI : ℂ)]
    | 1 => ![Complex.I * (k 0 - k 3 : ℂ), (k 2 : ℂ) - Complex.I * k 1, s + (mI : ℂ), 0]
    | 2 => ![0, s + (mI : ℂ), -(k 2 : ℂ) - Complex.I * k 1, -Complex.I * (k 0 - k 3 : ℂ)]
    | 3 => ![s + (mI : ℂ), 0, -Complex.I * (k 0 + k 3 : ℂ), (k 2 : ℂ) - Complex.I * k 1]
  else
    match i with
    | 0 => ![0, s - (mI : ℂ), (k 2 : ℂ) + Complex.I * k 1, Complex.I * (k 0 - k 3 : ℂ)]
    | 1 => ![s - (mI : ℂ), 0, Complex.I * (k 0 + k 3 : ℂ), -(k 2 : ℂ) + Complex.I * k 1]
    | 2 => ![(k 2 : ℂ) + Complex.I * k 1, -Complex.I * (k 0 + k 3 : ℂ), 0, s - (mI : ℂ)]
    | 3 => ![-Complex.I * (k 0 - k 3 : ℂ), -(k 2 : ℂ) + Complex.I * k 1, s - (mI : ℂ), 0]

/-- Corrected unconjugated left dual row vectors `v_0..v_3` (rational, carrying
`(2 s (s ± m_I))⁻¹`; for `s ≠ 0` and `s^2 = m_I^2 - k^2`, satisfying `v_i^T u_j = δ_{ij}`
by `biorth_resolution`). -/
def vVec (k : Fin 4 → ℝ) (mI : ℝ) (s : ℂ) (i : Fin 4) : Fin 4 → ℂ :=
  if s + (mI : ℂ) ≠ 0 then
    let c := (2 * s * (s + (mI : ℂ)))⁻¹
    match i with
    | 0 => ![c * (-(k 2 : ℂ) + Complex.I * k 1), c * (Complex.I * (k 0 - k 3 : ℂ)), 0, c * (s + (mI : ℂ))]
    | 1 => ![c * (Complex.I * (k 0 + k 3 : ℂ)), c * ((k 2 : ℂ) + Complex.I * k 1), c * (s + (mI : ℂ)), 0]
    | 2 => ![0, c * (s + (mI : ℂ)), c * (-(k 2 : ℂ) + Complex.I * k 1), c * (-Complex.I * (k 0 + k 3 : ℂ))]
    | 3 => ![c * (s + (mI : ℂ)), 0, c * (-Complex.I * (k 0 - k 3 : ℂ)), c * ((k 2 : ℂ) + Complex.I * k 1)]
  else
    let c := (2 * s * (s - (mI : ℂ)))⁻¹
    match i with
    | 0 => ![0, c * (s - (mI : ℂ)), c * ((k 2 : ℂ) - Complex.I * k 1), c * (Complex.I * (k 0 + k 3 : ℂ))]
    | 1 => ![c * (s - (mI : ℂ)), 0, c * (Complex.I * (k 0 - k 3 : ℂ)), c * (-(k 2 : ℂ) - Complex.I * k 1)]
    | 2 => ![c * ((k 2 : ℂ) - Complex.I * k 1), c * (-Complex.I * (k 0 - k 3 : ℂ)), 0, c * (s - (mI : ℂ))]
    | 3 => ![c * (-Complex.I * (k 0 + k 3 : ℂ)), c * (-(k 2 : ℂ) - Complex.I * k 1), c * (s - (mI : ℂ)), 0]

/-- Outer product `u v^T`. -/
def outer (u v : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := fun a b => u a * v b

lemma biorth_pair_case1 (k : Fin 4 → ℝ) (mI : ℝ) {s : ℂ}
    (hs : s ≠ 0) (hs2 : s ^ 2 = ((mI ^ 2 - kSq k : ℝ) : ℂ)) (hsp : s + (mI : ℂ) ≠ 0) :
    (∀ i j : Fin 4, ∑ a : Fin 4, vVec k mI s i a * uVec k mI s j a = if i = j then 1 else 0) ∧
    outer (uVec k mI s 0) (vVec k mI s 0) + outer (uVec k mI s 1) (vVec k mI s 1) = Pminus k mI s ∧
    outer (uVec k mI s 2) (vVec k mI s 2) + outer (uVec k mI s 3) (vVec k mI s 3) = Pplus k mI s := by
  have hk0_sq : (k 0 : ℂ) ^ 2 =
      (mI : ℂ) ^ 2 - s ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 + (k 3 : ℂ) ^ 2 := by
    have hs2' : s ^ 2 = (mI : ℂ) ^ 2 - (kSq k : ℂ) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_pow] using hs2
    have h2 : (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 = (kSq k : ℂ) := by
      simp [kSq]
    linear_combination h2 + hs2'
  have hP1 : outer (uVec k mI s 0) (vVec k mI s 0) + outer (uVec k mI s 1) (vVec k mI s 1) =
      Pminus k mI s := by
    ext a b; fin_cases a <;> fin_cases b <;>
      (simp only [outer, uVec, vVec, if_pos hsp, Pminus, diracN, kslash,
        gamma0, gamma1, gamma2, gamma3, gamma5, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
       try field_simp [hs, hsp] <;>
       ring_nf <;>
       try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
       ring)
  have hP2 : outer (uVec k mI s 2) (vVec k mI s 2) + outer (uVec k mI s 3) (vVec k mI s 3) =
      Pplus k mI s := by
    ext a b; fin_cases a <;> fin_cases b <;>
      (simp only [outer, uVec, vVec, if_pos hsp, Pplus, diracN, kslash,
        gamma0, gamma1, gamma2, gamma3, gamma5, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
       try field_simp [hs, hsp] <;>
       ring_nf <;>
       try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
       ring)
  refine ⟨?_, hP1, hP2⟩
  intro i j; fin_cases i <;> fin_cases j <;>
    (simp only [uVec, vVec, if_pos hsp, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] <;>
     try field_simp [hs, hsp] <;>
     ring_nf <;>
     try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
     ring)

lemma biorth_eig_case1 (k : Fin 4 → ℝ) (mR mI : ℝ) {s : ℂ}
    (hs2 : s ^ 2 = ((mI ^ 2 - kSq k : ℝ) : ℂ)) (hsp : s + (mI : ℂ) ≠ 0) :
    let ξ : Fin 4 → ℂ := fun i =>
      if i.val < 2 then -(mR : ℂ) - Complex.I * s else -(mR : ℂ) + Complex.I * s
    (∀ i : Fin 4, diracM k mR mI *ᵥ uVec k mI s i = ξ i • uVec k mI s i) ∧
    (∀ i : Fin 4, vVec k mI s i ᵥ* diracM k mR mI = ξ i • vVec k mI s i) := by
  intro ξ
  have hk0_sq : (k 0 : ℂ) ^ 2 =
      (mI : ℂ) ^ 2 - s ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 + (k 3 : ℂ) ^ 2 := by
    have hs2' : s ^ 2 = (mI : ℂ) ^ 2 - (kSq k : ℂ) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_pow] using hs2
    have h2 : (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 = (kSq k : ℂ) := by
      simp [kSq]
    linear_combination h2 + hs2'
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> ext r <;> fin_cases r <;>
      (simp only [uVec, if_pos hsp, ξ, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 by rfl,
        show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
        show ¬ (2 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 2 by decide,
        ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
       ring_nf <;>
       try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
       ring)
  · intro i; fin_cases i <;> ext r <;> fin_cases r <;>
      (simp only [vVec, if_pos hsp, ξ, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
        Matrix.vecMul, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 by rfl,
        show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
        show ¬ (2 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 2 by decide,
        ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
       ring_nf <;>
       try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
       ring)

lemma biorth_pair_case2 (k : Fin 4 → ℝ) (mI : ℝ) {s : ℂ}
    (hs : s ≠ 0) (hs2 : s ^ 2 = ((mI ^ 2 - kSq k : ℝ) : ℂ)) (hsp : ¬ s + (mI : ℂ) ≠ 0) :
    (∀ i j : Fin 4, ∑ a : Fin 4, vVec k mI s i a * uVec k mI s j a = if i = j then 1 else 0) ∧
    outer (uVec k mI s 0) (vVec k mI s 0) + outer (uVec k mI s 1) (vVec k mI s 1) = Pminus k mI s ∧
    outer (uVec k mI s 2) (vVec k mI s 2) + outer (uVec k mI s 3) (vVec k mI s 3) = Pplus k mI s := by
  have hsm : s - (mI : ℂ) ≠ 0 := by
    have : s + (mI : ℂ) = 0 := not_not.mp hsp
    intro h; exact hs (by linear_combination (this + h) / 2)
  have hk0_sq : (k 0 : ℂ) ^ 2 =
      (mI : ℂ) ^ 2 - s ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 + (k 3 : ℂ) ^ 2 := by
    have hs2' : s ^ 2 = (mI : ℂ) ^ 2 - (kSq k : ℂ) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_pow] using hs2
    have h2 : (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 = (kSq k : ℂ) := by
      simp [kSq]
    linear_combination h2 + hs2'
  have hP1 : outer (uVec k mI s 0) (vVec k mI s 0) + outer (uVec k mI s 1) (vVec k mI s 1) =
      Pminus k mI s := by
    ext a b; fin_cases a <;> fin_cases b <;>
      (simp only [outer, uVec, vVec, if_neg hsp, Pminus, diracN, kslash,
        gamma0, gamma1, gamma2, gamma3, gamma5, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
       try field_simp [hs, hsm] <;>
       ring_nf <;>
       try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
       ring)
  have hP2 : outer (uVec k mI s 2) (vVec k mI s 2) + outer (uVec k mI s 3) (vVec k mI s 3) =
      Pplus k mI s := by
    ext a b; fin_cases a <;> fin_cases b <;>
      (simp only [outer, uVec, vVec, if_neg hsp, Pplus, diracN, kslash,
        gamma0, gamma1, gamma2, gamma3, gamma5, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
       try field_simp [hs, hsm] <;>
       ring_nf <;>
       try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
       ring)
  refine ⟨?_, hP1, hP2⟩
  intro i j; fin_cases i <;> fin_cases j <;>
    (simp only [uVec, vVec, if_neg hsp, Fin.sum_univ_four,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add] <;>
     try field_simp [hs, hsm] <;>
     ring_nf <;>
     try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
     ring)

lemma biorth_eig_case2 (k : Fin 4 → ℝ) (mR mI : ℝ) {s : ℂ}
    (hs2 : s ^ 2 = ((mI ^ 2 - kSq k : ℝ) : ℂ)) (hsp : ¬ s + (mI : ℂ) ≠ 0) :
    let ξ : Fin 4 → ℂ := fun i =>
      if i.val < 2 then -(mR : ℂ) - Complex.I * s else -(mR : ℂ) + Complex.I * s
    (∀ i : Fin 4, diracM k mR mI *ᵥ uVec k mI s i = ξ i • uVec k mI s i) ∧
    (∀ i : Fin 4, vVec k mI s i ᵥ* diracM k mR mI = ξ i • vVec k mI s i) := by
  intro ξ
  have hk0_sq : (k 0 : ℂ) ^ 2 =
      (mI : ℂ) ^ 2 - s ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 + (k 3 : ℂ) ^ 2 := by
    have hs2' : s ^ 2 = (mI : ℂ) ^ 2 - (kSq k : ℂ) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_pow] using hs2
    have h2 : (k 0 : ℂ) ^ 2 - (k 1 : ℂ) ^ 2 - (k 2 : ℂ) ^ 2 - (k 3 : ℂ) ^ 2 = (kSq k : ℂ) := by
      simp [kSq]
    linear_combination h2 + hs2'
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> ext r <;> fin_cases r <;>
      (simp only [uVec, if_neg hsp, ξ, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 by rfl,
        show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
        show ¬ (2 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 2 by decide,
        ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
       ring_nf <;>
       try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
       ring)
  · intro i; fin_cases i <;> ext r <;> fin_cases r <;>
      (simp only [vVec, if_neg hsp, ξ, diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5,
        Matrix.vecMul, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 4).val = 3 by rfl,
        show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide,
        show ¬ (2 : ℕ) < 2 by decide, show ¬ (3 : ℕ) < 2 by decide,
        ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_zero, neg_zero] <;>
       ring_nf <;>
       try simp only [Complex.I_sq, I_cube, I_four, hk0_sq] <;>
       ring)

/-- **Complete corrected unconjugated biorthogonal spectral resolution** valid for **all**
`k : Fin 4 → ℝ`, `m_R, m_I : ℝ`, and either root `s : ℂ` of `s^2 = m_I^2 - k^2` with `s ≠ 0`
(no principal branch cut, no square roots of `s ± m_I`). -/
theorem biorth_resolution (k : Fin 4 → ℝ) (mR mI : ℝ) {s : ℂ}
    (hs : s ≠ 0) (hs2 : s ^ 2 = ((mI ^ 2 - kSq k : ℝ) : ℂ)) :
    let ξ : Fin 4 → ℂ := fun i =>
      if i.val < 2 then -(mR : ℂ) - Complex.I * s else -(mR : ℂ) + Complex.I * s
    (∀ i j : Fin 4, ∑ a : Fin 4, vVec k mI s i a * uVec k mI s j a = if i = j then 1 else 0) ∧
    outer (uVec k mI s 0) (vVec k mI s 0) + outer (uVec k mI s 1) (vVec k mI s 1) = Pminus k mI s ∧
    outer (uVec k mI s 2) (vVec k mI s 2) + outer (uVec k mI s 3) (vVec k mI s 3) = Pplus k mI s ∧
    (∑ i : Fin 4, outer (uVec k mI s i) (vVec k mI s i)) = 1 ∧
    (∀ i : Fin 4, diracM k mR mI *ᵥ uVec k mI s i = ξ i • uVec k mI s i) ∧
    (∀ i : Fin 4, vVec k mI s i ᵥ* diracM k mR mI = ξ i • vVec k mI s i) ∧
    (∑ i : Fin 4, ξ i • outer (uVec k mI s i) (vVec k mI s i)) = diracM k mR mI := by
  intro ξ
  have ⟨hadd, _, _, _, _, _, hspec⟩ := projector_properties k mR mI hs hs2
  have ⟨hb, hP1, hP2⟩ :
      (∀ i j : Fin 4, ∑ a : Fin 4, vVec k mI s i a * uVec k mI s j a = if i = j then 1 else 0) ∧
      outer (uVec k mI s 0) (vVec k mI s 0) + outer (uVec k mI s 1) (vVec k mI s 1) = Pminus k mI s ∧
      outer (uVec k mI s 2) (vVec k mI s 2) + outer (uVec k mI s 3) (vVec k mI s 3) = Pplus k mI s :=
    if hsp : s + (mI : ℂ) ≠ 0 then biorth_pair_case1 k mI hs hs2 hsp
    else biorth_pair_case2 k mI hs hs2 hsp
  have ⟨hu, hv⟩ :
      (∀ i : Fin 4, diracM k mR mI *ᵥ uVec k mI s i = ξ i • uVec k mI s i) ∧
      (∀ i : Fin 4, vVec k mI s i ᵥ* diracM k mR mI = ξ i • vVec k mI s i) :=
    if hsp : s + (mI : ℂ) ≠ 0 then biorth_eig_case1 k mR mI hs2 hsp
    else biorth_eig_case2 k mR mI hs2 hsp
  refine ⟨hb, hP1, hP2, ?_, hu, hv, ?_⟩
  · rw [Fin.sum_univ_four]
    have : outer (uVec k mI s 0) (vVec k mI s 0) + outer (uVec k mI s 1) (vVec k mI s 1) +
        outer (uVec k mI s 2) (vVec k mI s 2) + outer (uVec k mI s 3) (vVec k mI s 3) =
        (outer (uVec k mI s 0) (vVec k mI s 0) + outer (uVec k mI s 1) (vVec k mI s 1)) +
        (outer (uVec k mI s 2) (vVec k mI s 2) + outer (uVec k mI s 3) (vVec k mI s 3)) := by abel
    rw [this, hP1, hP2, hadd]
  · rw [Fin.sum_univ_four]
    simp only [ξ, show (0 : Fin 4).val < 2 by decide, show (1 : Fin 4).val < 2 by decide,
      show ¬ (2 : Fin 4).val < 2 by decide, show ¬ (3 : Fin 4).val < 2 by decide, ↓reduceIte]
    rw [← smul_add, add_assoc, ← smul_add, hP1, hP2, hspec]

/-! ## Exact rational witness theorems -/

/-- Spacelike witness `k = (1, 2, 0, 0)`, `m_R = 3`, `m_I = 1` (`k^2 = -3 < 0`, `s = 2`):
`G = I_4`, `P = I_4`, `Tr(P) = 4`, `f̄_i f_i = 0`, `Mflip f_i = ξ_i f_i`, yet `M f_i ≠ ξ_i f_i`
for all `i : Fin 4`. -/
theorem witness_spacelike_a :
    let k : Fin 4 → ℝ := ![1, 2, 0, 0]
    gramMatrix k 1 = 1 ∧
    projSum k 1 = 1 ∧
    Matrix.trace (projSum k 1) = 4 ∧
    (∀ i : Fin 4, diracNorm k 1 i = 0) ∧
    (∀ i : Fin 4, diracMflip k 3 1 *ᵥ fVec k 1 i = xiVal k 3 1 i • fVec k 1 i) ∧
    (∀ i : Fin 4, diracM k 3 1 *ᵥ fVec k 1 i ≠ xiVal k 3 1 i • fVec k 1 i) := by
  intro k
  have hs : sVal k 1 = 2 := by
    unfold sVal
    rw [show ((1 : ℝ) ^ 2 - kSq k) = 4 by norm_num [k, kSq], csqrt_ofReal_nonneg (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hs_flip : sVal (flipK0 k) 1 = 2 := by rw [sVal_flipK0, hs]
  have hc1 : csqrt (((2 : ℂ) + 1) / 2) = (Real.sqrt (3 / 2) : ℂ) := by
    rw [show ((2 : ℂ) + 1) / 2 = ((3 / 2 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hw1 : csqrt ((2 : ℂ) * (2 + 1)) = (Real.sqrt 6 : ℂ) := by
    rw [show (2 : ℂ) * (2 + 1) = ((6 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hc3 : csqrt (((2 : ℂ) - 1) / 2) = (Real.sqrt (1 / 2) : ℂ) := by
    rw [show ((2 : ℂ) - 1) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hw3 : csqrt ((2 : ℂ) * (2 - 1)) = (Real.sqrt 2 : ℂ) := by
    rw [show (2 : ℂ) * (2 - 1) = ((2 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsq6 : (Real.sqrt 6 : ℝ) = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq32 : (Real.sqrt (3 / 2) : ℝ) = Real.sqrt 3 / Real.sqrt 2 :=
    Real.sqrt_div (by norm_num) 2
  have hsq12 : (Real.sqrt (1 / 2) : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num) 2, Real.sqrt_one]
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq2_4 : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq2]; norm_num
  have hsq3_4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3]; norm_num
  have hgram : gramMatrix k 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [gramMatrix, fTilde, fVec, hs_flip, hs, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.one_apply,
        Function.comp_apply, Fin.succ_zero_eq_one,
        map_mul, map_add, map_sub, map_neg, map_zero, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        starRingEnd_apply, star_ofNat] <;>
      simp [hc1, hw1, hc3, hw3, hsq6, hsq32, hsq12, flipK0, k] <;>
      field_simp [hr2, hr3] <;>
      ring_nf <;>
      simp only [Complex.I_sq, I_cube, I_four, hsq2, hsq3, hsq2_4, hsq3_4] <;>
      ring
  refine ⟨hgram, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp only [projSum, fTilde, fVec, hs_flip, hs, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.one_apply,
        Function.comp_apply, Fin.succ_zero_eq_one,
        map_mul, map_add, map_sub, map_neg, map_zero, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        starRingEnd_apply, star_ofNat] <;>
      simp [hc1, hw1, hc3, hw3, hsq6, hsq32, hsq12, flipK0, k] <;>
      field_simp [hr2, hr3] <;>
      ring_nf <;>
      simp only [Complex.I_sq, I_cube, I_four, hsq2, hsq3, hsq2_4, hsq3_4] <;>
      ring
  · rw [trace_projSum_eq_trace_gram, hgram]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  · intro i; fin_cases i <;>
      simp [diracNorm, fVec, hs, k, hc1, hw1, hc3, hw3, gamma0, Fin.sum_univ_four] <;> ring
  · intro i; fin_cases i <;> ext r <;> fin_cases r <;>
      simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc1, hw1, hc3, hw3, hsq6, hsq32, hsq12, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      field_simp [hr2, hr3] <;>
      ring_nf <;>
      simp only [Complex.I_sq, I_cube, I_four, hsq2, hsq3, hsq2_4, hsq3_4] <;>
      ring
  · intro i heq
    fin_cases i
    · have h0 := congrFun heq 0
      simp [diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc1, hw1, hsq6, hsq32, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
      field_simp [hr2, hr3] at h0
      ring_nf at h0; simp only [Complex.I_sq, I_cube, I_four, hsq2, hsq3] at h0
      apply_fun Complex.re at h0; norm_num at h0
    · have h1 := congrFun heq 1
      simp [diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc1, hw1, hsq6, hsq32, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1
      field_simp [hr2, hr3] at h1
      ring_nf at h1; simp only [Complex.I_sq, I_cube, I_four, hsq2, hsq3] at h1
      apply_fun Complex.re at h1; norm_num at h1
    · have h0 := congrFun heq 0
      simp [diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc3, hw3, hsq12, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
      field_simp [hr2] at h0
      ring_nf at h0; simp only [Complex.I_sq, I_cube, I_four, hsq2] at h0
      norm_num at h0
    · have h1 := congrFun heq 1
      simp [diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc3, hw3, hsq12, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1
      field_simp [hr2] at h1
      ring_nf at h1; simp only [Complex.I_sq, I_cube, I_four, hsq2] at h1
      norm_num at h1

/-- Timelike witness in `0 < k^2 < m_I^2` with `m_I > 0`:
`k = (2, 1, 0, 0)`, `m_R = 3`, `m_I = 2` (`k^2 = 3`, `s = 1`).
Gives `G = diag(1, 1, -1, -1)`, `Tr(P) = 0`, `f̄_i f_i = 0`, `Mflip f_i = ξ_i f_i`,
and `M f_i ≠ ξ_i f_i` for all `i : Fin 4`. -/
theorem witness_timelike_c_pos :
    let k : Fin 4 → ℝ := ![2, 1, 0, 0]
    gramMatrix k 2 = Matrix.diagonal ![1, 1, -1, -1] ∧
    Matrix.trace (projSum k 2) = 0 ∧
    (∀ i : Fin 4, diracNorm k 2 i = 0) ∧
    (∀ i : Fin 4, diracMflip k 3 2 *ᵥ fVec k 2 i = xiVal k 3 2 i • fVec k 2 i) ∧
    (∀ i : Fin 4, diracM k 3 2 *ᵥ fVec k 2 i ≠ xiVal k 3 2 i • fVec k 2 i) := by
  intro k
  have hs : sVal k 2 = 1 := by
    unfold sVal
    rw [show ((2 : ℝ) ^ 2 - kSq k) = 1 by norm_num [k, kSq], csqrt_ofReal_nonneg (by norm_num)]
    norm_num
  have hs_flip : sVal (flipK0 k) 2 = 1 := by rw [sVal_flipK0, hs]
  have hc1 : csqrt (((1 : ℂ) + 2) / 1) = (Real.sqrt 3 : ℂ) := by
    rw [show ((1 : ℂ) + 2) / 1 = ((3 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hw1 : csqrt ((1 : ℂ) * (1 + 2)) = (Real.sqrt 3 : ℂ) := by
    rw [show (1 : ℂ) * (1 + 2) = ((3 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hc3 : csqrt (((1 : ℂ) - 2) / 1) = Complex.I := by
    rw [show ((1 : ℂ) - 2) / 1 = -((1 : ℝ) : ℂ) by norm_num, csqrt_ofReal_neg (by norm_num)]
    simp
  have hw3 : csqrt ((1 : ℂ) * (1 - 2)) = Complex.I := by
    rw [show (1 : ℂ) * (1 - 2) = -((1 : ℝ) : ℂ) by norm_num, csqrt_ofReal_neg (by norm_num)]
    simp
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hc1' : csqrt ((1 : ℂ) + 2) = (Real.sqrt 3 : ℂ) := by simpa using hc1
  have hc3' : csqrt ((1 : ℂ) - 2) = Complex.I := by simpa using hc3
  have hcs3 : csqrt (3 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hcsm1 : csqrt (-1 : ℂ) = Complex.I := by
    rw [show (-1 : ℂ) = -((1 : ℝ) : ℂ) by norm_num, csqrt_ofReal_neg (by norm_num)]; simp
  have hsq3_4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3]; norm_num
  have hgram : gramMatrix k 2 = Matrix.diagonal ![1, 1, -1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [gramMatrix, fTilde, fVec, hs_flip, hs, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_fin_one, Matrix.diagonal_apply,
        Function.comp_apply, Fin.succ_zero_eq_one,
        map_mul, map_add, map_sub, map_neg, map_zero, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        starRingEnd_apply, star_ofNat] <;>
      simp [hc1', hw1, hc3', hw3, hcs3, hcsm1, flipK0, k] <;>
      field_simp [hr2, hr3, Complex.I_ne_zero] <;>
      ring_nf <;>
      simp only [Complex.I_sq, I_cube, I_four, hsq2, hsq3, hsq3_4] <;>
      ring
  refine ⟨hgram, ?_, ?_, ?_, ?_⟩
  · rw [trace_projSum_eq_trace_gram, hgram]
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal, Fin.sum_univ_four]
  · intro i; fin_cases i <;>
      (simp [diracNorm, fVec, hs, k, hc1', hw1, hc3', hw3, hcs3, hcsm1, gamma0,
        Fin.sum_univ_four, map_ofNat, Complex.conj_ofReal, Complex.conj_I];
       ring_nf; try simp only [Complex.I_sq, I_cube, I_four]; ring)
  · intro i; fin_cases i <;> ext r <;> fin_cases r <;>
      simp [diracMflip, kslashFlip, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc1', hw1, hc3', hw3, hcs3, hcsm1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
      field_simp [hr2, hr3, Complex.I_ne_zero] <;>
      ring_nf <;> simp only [Complex.I_sq, I_cube, I_four, hsq3] <;> ring
  · intro i heq
    fin_cases i
    · have h0 := congrFun heq 0
      simp [diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc1', hw1, hcs3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
      field_simp [hr2, hr3] at h0
      ring_nf at h0; simp only [Complex.I_sq, I_cube, I_four, hsq3] at h0
      apply_fun Complex.re at h0; norm_num at h0
    · have h1 := congrFun heq 1
      simp [diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc1', hw1, hcs3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1
      field_simp [hr2, hr3] at h1
      ring_nf at h1; simp only [Complex.I_sq, I_cube, I_four, hsq3] at h1
      apply_fun Complex.re at h1; norm_num at h1
    · have h0 := congrFun heq 0
      simp [diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc3', hw3, hcsm1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
      field_simp [hr2, Complex.I_ne_zero] at h0
      ring_nf at h0; simp only [Complex.I_sq, I_cube, I_four] at h0
      apply_fun Complex.re at h0; norm_num at h0
    · have h1 := congrFun heq 1
      simp [diracM, kslash, gamma0, gamma1, gamma2, gamma3, gamma5, fVec, xiVal, hs, k,
        hc3', hw3, hcsm1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1
      field_simp [hr2, Complex.I_ne_zero] at h1
      ring_nf at h1; simp only [Complex.I_sq, I_cube, I_four] at h1
      apply_fun Complex.re at h1; norm_num at h1

/-- Timelike witness in `0 < k^2 < m_I^2` with `m_I < 0`:
`k = (2, 1, 0, 0)`, `m_I = -2` (`k^2 = 3`, `s = 1`).
Gives `G = diag(-1, -1, 1, 1)` and `Tr(P) = 0`. -/
theorem witness_timelike_c_neg :
    let k : Fin 4 → ℝ := ![2, 1, 0, 0]
    gramMatrix k (-2) = Matrix.diagonal ![-1, -1, 1, 1] ∧
    Matrix.trace (projSum k (-2)) = 0 := by
  intro k
  have hs : sVal k (-2) = 1 := by
    unfold sVal
    rw [show ((-2 : ℝ) ^ 2 - kSq k) = 1 by norm_num [k, kSq], csqrt_ofReal_nonneg (by norm_num)]
    norm_num
  have hs_flip : sVal (flipK0 k) (-2) = 1 := by rw [sVal_flipK0, hs]
  have hc1 : csqrt (((1 : ℂ) + (-2 : ℝ)) / 1) = Complex.I := by
    rw [show ((1 : ℂ) + (-2 : ℝ)) / 1 = -((1 : ℝ) : ℂ) by norm_num, csqrt_ofReal_neg (by norm_num)]
    simp
  have hw1 : csqrt ((1 : ℂ) * (1 + (-2 : ℝ))) = Complex.I := by
    rw [show (1 : ℂ) * (1 + (-2 : ℝ)) = -((1 : ℝ) : ℂ) by norm_num, csqrt_ofReal_neg (by norm_num)]
    simp
  have hc3 : csqrt (((1 : ℂ) - (-2 : ℝ)) / 1) = (Real.sqrt 3 : ℂ) := by
    rw [show ((1 : ℂ) - (-2 : ℝ)) / 1 = ((3 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hw3 : csqrt ((1 : ℂ) * (1 - (-2 : ℝ))) = (Real.sqrt 3 : ℂ) := by
    rw [show (1 : ℂ) * (1 - (-2 : ℝ)) = ((3 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hr2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hcs3 : csqrt (3 : ℂ) = (Real.sqrt 3 : ℂ) := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, csqrt_ofReal_nonneg (by norm_num)]
  have hcsm1 : csqrt (-1 : ℂ) = Complex.I := by
    rw [show (-1 : ℂ) = -((1 : ℝ) : ℂ) by norm_num, csqrt_ofReal_neg (by norm_num)]; simp
  have hsq3_4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq3]; norm_num
  have hgram : gramMatrix k (-2) = Matrix.diagonal ![-1, -1, 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [gramMatrix, fTilde, fVec, hs_flip, hs, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Matrix.diagonal_apply,
        map_mul, map_add, map_sub, map_neg, map_zero, map_ofNat, Complex.conj_ofReal, Complex.conj_I] <;>
      (norm_num [flipK0, k];
       simp only [hcs3, hcsm1, Complex.conj_I, Complex.conj_ofReal, map_ofNat];
       try field_simp [hr2, hr3, Complex.I_ne_zero];
       try ring_nf;
       try simp only [Complex.I_sq, I_cube, I_four, hsq2, hsq3, hsq3_4];
       try ring)
    all_goals first | ring | linear_combination hsq3 | linear_combination Complex.I * hsq3 |
      linear_combination -hsq3 | linear_combination -Complex.I * hsq3 |
      linear_combination hsq2 | linear_combination -hsq2
  refine ⟨hgram, ?_⟩
  rw [trace_projSum_eq_trace_gram, hgram]
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal, Fin.sum_univ_four]

/-! ## Provenance record -/

def dirac_spectral_anomaly_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-35"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_94.jordan_defect_at_degenerate"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2351
    lineEnd := 2421
    latexLabel := some "eq:fs"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .xhigh
  }

def dirac_inverse_off_pole_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-36"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_94.dirac_inverse_off_pole"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2441
    lineEnd := 2474
  }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_94
