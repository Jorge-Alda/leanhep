/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Two-flavour Chiral EFT Masses, Coupling Hierarchy, and Three-Form Correlator (`T001-198`)

Tests `Ai:2024cnp` (`arXiv:2404.16026v2`), `cpconservation.tex` L757–785 (`#EQ-60`, `#EQ-61`,
`#EQ-62`), L853–862 (`#LIMIT-37`, `#EQ-70`, `#CLAIM-104`), and L1039–1080 (`#EQ-88`, `#EQ-89`,
`#EQ-92`, `#EQ-93`, `#EQ-94`) directly from the printed actions, fields, and normalizations:

1. **Two-flavour chiral EFT expansion, pseudoscalar masses, stability, and vacuum (`#EQ-60`,
   `#EQ-61`, `#EQ-62`, `#EQ-70`, `#CLAIM-104`):**
   - With `U = U_0 exp((i / f) Φ)` (`U_0 = diag(e^{i φ_u}, e^{i φ_d})`,
     `Φ = [[π⁰ + η', √2 π⁺], [√2 π⁻, -π⁰ + η']]` where `π⁺ = (p₁ - i p₂)/√2`, `π⁻ = (p₁ + i p₂)/√2`),
     proves the exact 2×2 Jacobi determinant `det(exp(t X)) = exp(t Tr X)`, and for every `f ≠ 0`
     proves the exact kinetic normalization
     `(f² / 4) Tr(U'(0) (U†)'(0)) = (1/2)(v₁² + v₂² + v₃² + v_q²)`, exact first-order stationarity
     condition `B m_u sin(α_u + φ_u) = B m_d sin(α_d + φ_d) = 2 c f² sin(ξ - φ_u - φ_d)`, and
     exact second-order Hessian `M² = diag(A, A) ⊕ [[A, D], [D, A + K]]` where
     `A = B (m_u cos(α_u + φ_u) + m_d cos(α_d + φ_d))`,
     `D = B (m_u cos(α_u + φ_u) - m_d cos(α_d + φ_d))`, and
     `K = 8 c f² cos(ξ - φ_u - φ_d)` (**factor `8`, not `16`** printed in `#EQ-62` L784!).
   - Proves exact eigenvalues `m_±² = A` and `λ_± = A + K/2 ± √((K/2)² + D²)`, exact `K > 0`
     bounds (`0 ≤ λ_+ - (K + A)`, `A - λ_- ≤ D² / K`) and large-`c` asymptotics (for `f ≠ 0`,
     `cos γ > 0`: `λ_+ / (c f² cos γ) → 8` and `λ_- → A`; for `f ≠ 0`, `cos γ < 0`,
     `c > A / (8 f² (-cos γ))`: tachyonic failure `λ_- < 0`; and `K = 0` at `cos γ = 0`),
     Sylvester positive-definiteness classification (`A > 0 ∧ 4 a_u a_d + A K > 0`, including
     opposite-sign stabilization and failure of positive definiteness for `A ≤ 0`), hard-constraint
     (`φ_u + φ_d = ξ`) vacuum `#EQ-70` for `f, B, m_u, m_d > 0` and `R(Θ) > 0`, with quadrant
     sign-flip failure (`m_u, m_d > 0, m_u ≠ m_d`) of `cos β_j* = +√(1 - sin² β_j*)` when
     `cos Θ < -min(m_u, m_d) / max(m_u, m_d)`, degeneracy locus
     `R(Θ) = 0 ↔ m_u = m_d ∧ cos Θ = -1` (`m_u, m_d > 0`), at `m_u = m_d = m > 0, Θ = π`
     (`f, B, c > 0`) a flat hard-constraint circle vs an explicit finite-`c` symmetric Dashen
     minimum for `4 c f² > B m`, and exact `π⁰`-`η'` mixing criterion (`D = 0 ↔ a_u = a_d`).
2. **Mass dimensions and coupling hierarchy (`#LIMIT-37`, `#EQ-60`, `#CLAIM-104`):**
   - From `[L] = 4`, `[∂] = 1`, `[U] = 0`, `[f] = 1`, `[m] = 1` in `eq:LC`, proves uniquely
     `[B_0] = 1` and `[|λ|] = 0` (dimensionless).
   - Proves the printed L858 condition `|λ| ≫ B_0 m_d / f_π⁴` is dimensionally inconsistent
     (`0` vs `-2`), whereas `|λ| ≫ B_0 m_d / f_π²` (equivalently `|λ| f_π² ≫ B_0 m_d`, dimension `0`
     vs `0` or `2` vs `2`) is consistent, and for `f ≠ 0`, `c ≥ 0` gives the exact dimensionless
     dominance ratios in the potential (`2 c f² |cos γ| / |A|` for `A ≠ 0`), mass entry
     (`8 c f² |cos γ| / |A|` for `A ≠ 0`), and mixing suppression (`4 c f² |cos γ| / |D|` for
     `D ≠ 0`).
3. **Distributional solvability of the three-form correlator PDE (`#EQ-92`, `#EQ-93`):**
   - On genuine smooth compactly supported test functions `TestFun d` (`C_c^∞(ℝ^d)`), proves Schwarz
     commutativity of distributional partial derivatives `dDeriv i (dDeriv j T) = dDeriv j (dDeriv i T)`
     and constructs a `ContDiffBump`-based test function proving `dDeriv i (diracDelta d) ≠ 0`.
   - Proves **no distributional solution exists in any dimension `d ≥ 2`** for
     `∂_μ ∂_ν G_{νρ} = C δ_{μρ} δ^{(d)}` whenever `C ≠ 0` (in particular `#EQ-92` with `d = 4, C = -1`),
     proves distributional existence (`∃ G`) in `d = 1` for every `C ∈ ℝ` (witnessed in the proof by
     the continuous/locally integrable family `g(x) = (C/2)|x| + a x + b` for arbitrary
     `a, b ∈ ℝ`), and exhibits the formal contraction contradiction `-C d ≠ -C` for `d ≥ 2, C ≠ 0`.
4. **Finite-dimensional regularized Gaussian correlator, momentum-space check, and implied rescaling
   (`#EQ-88`, `#EQ-89`, `#EQ-93`, `#EQ-94`):**
   - Computes genuine multidimensional Lebesgue Gaussian integrals on `Fin M → ℝ` for
     `S_ε(L) = ΔV ‖D L‖² + ε ‖L‖²` (`ΔV > 0, ε > 0`) for any `D : Matrix (Fin N) (Fin M) ℝ`, proving
     `⟨(D L)_x (D L)_y⟩_ε → (1 / (2 ΔV)) (P_{im D})_{xy}` as `ε → 0⁺`.
   - Specializes for `N > 0, ΔV > 0` (`Ω = N ΔV`) to periodic/zero-flux (`im D = 1^⊥`, giving
     `(1/2)(δ_{xy}/ΔV) - 1/(2Ω)` as `ε → 0⁺`), constructs an explicit `d`-dimensional periodic
     lattice divergence operator with `im D = 1^⊥` for every `d : ℕ, L ≥ 1`, derives fixed-flux
     (`(1/2)(δ_{xy}/ΔV) + θ_L² - 1/(2Ω)` as `ε → 0⁺`) and free-flux cancellation (`Ω > 0`, leaving
     `(1/2)(δ_{xy}/ΔV)`), and verifies the momentum-space regulated propagator gives universal
     `ε → 0⁺` contact coefficient `1/2` for every `p ≠ 0` (independent of `d`), refuting the
     printed `4` in `#EQ-93`.
   - Proves the implied rescaling for `L_μ = α K_μ` (`α > 0, χ > 0`) is `α = 1 / √(2 χ)` (not
     `2 / √χ` printed in `#EQ-94`, which for `χ > 0` gives contact coefficient `χ / 8 ≠ χ`, off by
     factor `8` in the correlator and `2 √2` in `α`), and gives the algebraic rescaling equivalence
     `1 / α² = χ ↔ α = 1 / √χ` (`α > 0, χ > 0`) for the alternative contact coefficient `1` of
     `S_alt = (1/2) ∫ (∂·L)²`.

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L757-L785,L853-L862,L1039-L1080`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_198

noncomputable section

open Real Filter Topology Set Finset Matrix MeasureTheory
open scoped Real BigOperators Matrix ComplexConjugate ContDiff

/-! ============================================================================
## Section 1: Two-Flavour Chiral EFT Quadratic Expansion, Masses, and Vacuum
============================================================================ -/

/-- `2 × 2` complex matrices used in the two-flavour chiral EFT (`cpconservation.tex` L759, L773). -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Parameters of the two-flavour chiral EFT Lagrangian `eq:LC` and condensate `chiral:condensate`:
`f = f_π`, `B = B_0`, `c = |λ|`, quark mass magnitudes `m_u, m_d`, quark mass phases
`alpha_u, alpha_d`, condensate phases `phi_u, phi_d`, and determinant phase `xi`. -/
structure ChiralParams where
  f : ℝ
  B : ℝ
  c : ℝ
  m_u : ℝ
  m_d : ℝ
  alpha_u : ℝ
  alpha_d : ℝ
  phi_u : ℝ
  phi_d : ℝ
  xi : ℝ

/-- Diagonal complex quark mass matrix `M = diag(m_u e^{i α_u}, m_d e^{i α_d})`. -/
def massMatrix (p : ChiralParams) : Mat2 :=
  Matrix.diagonal ![(p.m_u : ℂ) * Complex.exp (Complex.I * p.alpha_u),
    (p.m_d : ℂ) * Complex.exp (Complex.I * p.alpha_d)]

/-- Diagonal unitary chiral condensate `U_0 = diag(e^{i φ_u}, e^{i φ_d})` (`chiral:condensate`). -/
def condensateU0 (p : ChiralParams) : Mat2 :=
  Matrix.diagonal ![Complex.exp (Complex.I * p.phi_u), Complex.exp (Complex.I * p.phi_d)]

/-- Complex charged pion combinations `π⁺ = (p₁ - i p₂)/√2`, `π⁻ = (p₁ + i p₂)/√2`. -/
def piPlus (p1 p2 : ℝ) : ℂ := ((p1 : ℂ) - Complex.I * (p2 : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Conjugate charged pion field `π⁻ = (p₁ + i p₂)/√2 = conj(π⁺)`. -/
def piMinus (p1 p2 : ℝ) : ℂ := ((p1 : ℂ) + Complex.I * (p2 : ℂ)) / (Real.sqrt 2 : ℂ)

/-- Hermitian two-flavour meson matrix `Φ` of `chiral:condensate` (L773–777) in real components
`(p1, p2, p3, q) = (π₁, π₂, π⁰, η')`, where `√2 π⁺ = p₁ - i p₂` and `√2 π⁻ = p₁ + i p₂`. -/
def mesonPhi (p1 p2 p3 q : ℝ) : Mat2 :=
  !![((p3 + q : ℝ) : ℂ), (p1 : ℂ) - Complex.I * (p2 : ℂ);
     (p1 : ℂ) + Complex.I * (p2 : ℂ), ((-p3 + q : ℝ) : ℂ)]

/-- `mesonPhi` matches the printed matrix with off-diagonals `√2 π⁺` and `√2 π⁻`. -/
lemma mesonPhi_eq_charged (p1 p2 p3 q : ℝ) :
    mesonPhi p1 p2 p3 q =
      !![((p3 + q : ℝ) : ℂ), (Real.sqrt 2 : ℂ) * piPlus p1 p2;
         (Real.sqrt 2 : ℂ) * piMinus p1 p2, ((-p3 + q : ℝ) : ℂ)] := by
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mesonPhi, piPlus, piMinus, mul_div_cancel₀ _ hsq]

/-- `2 π⁺ π⁻ = p₁² + p₂²` and `conj(π⁺) = π⁻`. -/
lemma piPlus_mul_piMinus (p1 p2 : ℝ) :
    2 * piPlus p1 p2 * piMinus p1 p2 = ((p1 ^ 2 + p2 ^ 2 : ℝ) : ℂ) ∧
    star (piPlus p1 p2) = piMinus p1 p2 := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  constructor
  · unfold piPlus piMinus
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by rw [← sq, hsq]
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne]
    rw [hsq]
    push_cast
    linear_combination -((p2 : ℂ) ^ 2 * 2) * Complex.I_sq
  · unfold piPlus piMinus
    simp

/-- `mesonPhi` is Hermitian for all real `(p1, p2, p3, q)`. -/
lemma mesonPhi_isHermitian (p1 p2 p3 q : ℝ) : (mesonPhi p1 p2 p3 q).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, mesonPhi, sub_eq_add_neg]

/-- Exact trace `Tr(Φ) = 2 η'`. -/
lemma mesonPhi_trace (p1 p2 p3 q : ℝ) :
    (mesonPhi p1 p2 p3 q).trace = 2 * (q : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, mesonPhi,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- Real-scalar linearity of `mesonPhi`. -/
lemma mesonPhi_smul (t v1 v2 v3 vq : ℝ) :
    mesonPhi (t * v1) (t * v2) (t * v3) (t * vq) = t • mesonPhi v1 v2 v3 vq := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mesonPhi, Complex.real_smul] <;> ring

/-- Exact diagonal entries of `Φ²`. -/
lemma mesonPhi_sq_diag (p1 p2 p3 q : ℝ) :
    ((mesonPhi p1 p2 p3 q) ^ 2) 0 0 = ((p1 ^ 2 + p2 ^ 2 + (p3 + q) ^ 2 : ℝ) : ℂ) ∧
    ((mesonPhi p1 p2 p3 q) ^ 2) 1 1 = ((p1 ^ 2 + p2 ^ 2 + (-p3 + q) ^ 2 : ℝ) : ℂ) := by
  constructor <;>
  · simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, mesonPhi,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination -((p2 : ℂ) ^ 2) * Complex.I_sq

/-- Exact trace `Tr(Φ²) = 2 (p₁² + p₂² + p₃² + q²)`. -/
lemma mesonPhi_sq_trace (p1 p2 p3 q : ℝ) :
    ((mesonPhi p1 p2 p3 q) ^ 2).trace = 2 * ((p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + q ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  rcases mesonPhi_sq_diag p1 p2 p3 q with ⟨h0, h1⟩
  rw [h0, h1]
  push_cast
  ring

/-- `condensateU0` is unitary: `U_0ᴴ * U_0 = 1` and `U_0 * U_0ᴴ = 1`. -/
lemma condensateU0_unitary (p : ChiralParams) :
    (condensateU0 p)ᴴ * condensateU0 p = 1 ∧ condensateU0 p * (condensateU0 p)ᴴ = 1 := by
  have hexp (φ : ℝ) :
      (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    simp
  have hexp' (φ : ℝ) :
      Complex.exp (Complex.I * (φ : ℂ)) * (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) = 1 := by
    rw [mul_comm]; exact hexp φ
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [condensateU0, Matrix.mul_apply, Fin.sum_univ_two, hexp, hexp']

/-- Exact determinant of `condensateU0`: `det U_0 = exp(i (φ_u + φ_d))`. -/
lemma condensateU0_det (p : ChiralParams) :
    (condensateU0 p).det = Complex.exp (Complex.I * ((p.phi_u + p.phi_d : ℝ) : ℂ)) := by
  simp only [condensateU0, Matrix.det_diagonal, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Exact unitary chiral field `U = U_0 exp((i / f) Φ)` of `chiral:condensate` (L773). -/
def unitaryU (f : ℝ) (U0 : Mat2) (p1 p2 p3 q : ℝ) : Mat2 :=
  U0 * NormedSpace.exp ((Complex.I / (f : ℂ)) • mesonPhi p1 p2 p3 q)

set_option backward.isDefEq.respectTransparency false in
/-- Entrywise derivative of `t ↦ (A * exp(t • X)) i j` in `ℂ`. -/
lemma mat2_entry_exp_smul_hasDerivAt (A X : Mat2) (i j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (A * NormedSpace.exp (s • X)) i j)
      ((A * X * NormedSpace.exp (t • X)) i j) t := by
  open scoped Matrix.Norms.Operator in
  let L : Mat2 →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  open scoped Matrix.Norms.Operator in
  have h := L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_exp_smul_const' X t).const_mul A)
  simpa only [Function.comp_def, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, mul_assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- Entrywise derivative of `t ↦ (exp(t • X) * B) i j` in `ℂ`. -/
lemma mat2_entry_exp_smul_mul_hasDerivAt (X B : Mat2) (i j : Fin 2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • X) * B) i j)
      ((X * NormedSpace.exp (t • X) * B) i j) t := by
  open scoped Matrix.Norms.Operator in
  let L : Mat2 →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => (M * B) i j
        map_add' := fun M N => by simp [add_mul]
        map_smul' := fun r M => by simp }
  open scoped Matrix.Norms.Operator in
  have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' X t)
  simpa only [Function.comp_def, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk] using h

set_option backward.isDefEq.respectTransparency false in
/-- Real-trace derivative of `t ↦ (A * exp(t • X)).trace.re` in `ℝ`. -/
lemma mat2_trace_re_exp_smul_hasDerivAt (A X : Mat2) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (A * NormedSpace.exp (s • X)).trace.re)
      ((A * X * NormedSpace.exp (t • X)).trace.re) t := by
  open scoped Matrix.Norms.Operator in
  let L : Mat2 →L[ℝ] ℝ :=
    Complex.reCLM.comp (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
  open scoped Matrix.Norms.Operator in
  have h := L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_exp_smul_const' X t).const_mul A)
  simpa only [Function.comp_def, L, ContinuousLinearMap.coe_comp,
    LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, Complex.reCLM_apply,
    mul_assoc] using h

/-- Conjugate transpose commutes with real-scalar matrix exponential for `Mat2`:
`(NormedSpace.exp (t • X))ᴴ = NormedSpace.exp (t • Xᴴ)`. -/
lemma conjTranspose_exp_smul (X : Mat2) (t : ℝ) :
    (NormedSpace.exp (t • X))ᴴ = NormedSpace.exp (t • Xᴴ) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, star_trivial]

/-- Exact Jacobi determinant identity for `2 × 2` complex matrices:
`det (exp (t • X)) = exp (t * Tr X)` for every `X : Mat2` and `t : ℝ`. -/
theorem det_exp_smul_mat2 (X : Mat2) (t : ℝ) :
    (NormedSpace.exp (t • X)).det = Complex.exp ((t : ℂ) * X.trace) := by
  let E : ℝ → Mat2 := fun s => NormedSpace.exp (s • X)
  have hentry : ∀ (i j : Fin 2) (s : ℝ), HasDerivAt (fun r => E r i j) ((X * E s) i j) s := by
    intro i j s
    simpa [E, one_mul] using mat2_entry_exp_smul_hasDerivAt 1 X i j s
  have hdet : ∀ s : ℝ, HasDerivAt (fun r => (E r).det) (X.trace * (E s).det) s := by
    intro s
    have h00 := hentry 0 0 s
    have h11 := hentry 1 1 s
    have h01 := hentry 0 1 s
    have h10 := hentry 1 0 s
    have hsub := (h00.fun_mul h11).fun_sub (h01.fun_mul h10)
    have hfun : (fun r => (E r).det) = fun r => E r 0 0 * E r 1 1 - E r 0 1 * E r 1 0 := by
      funext r; exact Matrix.det_fin_two (E r)
    rw [hfun]
    convert hsub using 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.det_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]
    ring
  have hprod : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ => Complex.exp (-((r : ℂ) * X.trace)) * (E r).det) 0 s := by
    intro s
    have hexp_arg : HasDerivAt (fun r : ℝ => -((r : ℂ) * X.trace)) (-X.trace) s := by
      have h1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const X.trace).fun_neg
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp (-((r : ℂ) * X.trace)))
        (Complex.exp (-((s : ℂ) * X.trace)) * (-X.trace)) s :=
      (Complex.hasDerivAt_exp _).comp s hexp_arg
    convert hexp.fun_mul (hdet s) using 1
    ring
  have hconst : Complex.exp (-((t : ℂ) * X.trace)) * (E t).det = 1 := by
    have heq := is_const_of_deriv_eq_zero (fun r => (hprod r).differentiableAt)
      (fun r => (hprod r).deriv) t 0
    simpa [E] using heq
  calc
    (E t).det = Complex.exp ((t : ℂ) * X.trace) *
        (Complex.exp (-((t : ℂ) * X.trace)) * (E t).det) := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp ((t : ℂ) * X.trace) := by rw [hconst, mul_one]

/-- Exact determinant of `unitaryU` along `t • (v1, v2, v3, vq)`:
`det (U(t v)) = exp(i (φ_u + φ_d + 2 t v_q / f))`. -/
theorem det_unitaryU_line (p : ChiralParams) (v1 v2 v3 vq t : ℝ) :
    (unitaryU p.f (condensateU0 p) (t * v1) (t * v2) (t * v3) (t * vq)).det =
      Complex.exp (Complex.I * ((p.phi_u + p.phi_d + 2 * t * vq / p.f : ℝ) : ℂ)) := by
  unfold unitaryU
  rw [mesonPhi_smul, smul_comm, Matrix.det_mul, condensateU0_det, det_exp_smul_mat2,
    Matrix.trace_smul, mesonPhi_trace, ← Complex.exp_add]
  congr 1
  simp only [smul_eq_mul]
  push_cast
  ring

/-- Exact kinetic term normalization at `Φ = 0` (`eq:LC` L759, `chiral:condensate` L773):
for `f ≠ 0`, differentiating the entries of `U(t) = U_0 exp(t (i/f) Φ(v))` and `U(t)ᴴ` at `t = 0`
yields `(f² / 4) Tr(dU(0) d(U†)(0)) = (1/2) (v₁² + v₂² + v₃² + v_q²)`.
Hence all four real fields `(π₁, π₂, π⁰, η')` are canonically normalized with coefficient `+1/2`
(and the complex charged field `π⁺ = (π₁ - i π₂)/√2` with coefficient `+1`). -/
theorem kinetic_normalization_exact (p : ChiralParams) (hf : p.f ≠ 0) (v1 v2 v3 vq : ℝ) :
    let Uline : ℝ → Mat2 := fun t =>
      unitaryU p.f (condensateU0 p) (t * v1) (t * v2) (t * v3) (t * vq)
    let dU : Mat2 := Matrix.of fun i j => deriv (fun t => Uline t i j) 0
    let dUH : Mat2 := Matrix.of fun i j => deriv (fun t => (Uline t)ᴴ i j) 0
    ((p.f : ℂ) ^ 2 / 4) * (dU * dUH).trace =
      ((1 / 2 : ℝ) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2 + vq ^ 2) : ℂ) := by
  intro Uline dU dUH
  let X : Mat2 := (Complex.I / (p.f : ℂ)) • mesonPhi v1 v2 v3 vq
  have hUline : Uline = fun t : ℝ => condensateU0 p * NormedSpace.exp (t • X) := by
    funext t
    simp only [Uline, unitaryU, X]
    rw [mesonPhi_smul, smul_comm]
  have hdU : dU = condensateU0 p * X := by
    ext i j
    simp only [dU, Matrix.of_apply, hUline]
    have h := mat2_entry_exp_smul_hasDerivAt (condensateU0 p) X i j 0
    simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using h.deriv
  have hUlineH : (fun t : ℝ => (Uline t)ᴴ) =
      fun t : ℝ => NormedSpace.exp (t • Xᴴ) * (condensateU0 p)ᴴ := by
    funext t
    rw [hUline, Matrix.conjTranspose_mul, conjTranspose_exp_smul]
  have hdUH : dUH = Xᴴ * (condensateU0 p)ᴴ := by
    ext i j
    simp only [dUH, Matrix.of_apply]
    have hfun : (fun t : ℝ => (Uline t)ᴴ i j) =
        fun t : ℝ => (NormedSpace.exp (t • Xᴴ) * (condensateU0 p)ᴴ) i j := by
      funext t; rw [congrFun hUlineH t]
    rw [hfun]
    have h := mat2_entry_exp_smul_mul_hasDerivAt Xᴴ (condensateU0 p)ᴴ i j 0
    simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using h.deriv
  rw [hdU, hdUH]
  have hXH : Xᴴ = (-(Complex.I / (p.f : ℂ))) • mesonPhi v1 v2 v3 vq := by
    simp only [X, Matrix.conjTranspose_smul, (mesonPhi_isHermitian v1 v2 v3 vq).eq,
      star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_ofReal, neg_div]
  have htr : ((condensateU0 p * X) * (Xᴴ * (condensateU0 p)ᴴ)).trace = (X * Xᴴ).trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, mul_assoc Xᴴ, (condensateU0_unitary p).1, mul_one,
      Matrix.trace_mul_comm]
  rw [htr, hXH]
  have hXX : X * (-(Complex.I / (p.f : ℂ))) • mesonPhi v1 v2 v3 vq =
      (1 / ((p.f : ℂ) ^ 2)) • (mesonPhi v1 v2 v3 vq) ^ 2 := by
    simp only [X, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
    congr 1
    have hfC : (p.f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
    field_simp [hfC]
    simp [Complex.I_sq]
  rw [hXX, Matrix.trace_smul, mesonPhi_sq_trace]
  simp only [smul_eq_mul]
  have hfC : (p.f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  field_simp [hfC]
  push_cast
  ring

/-- Complex static potential `V_ℂ = -L_pot` from `eq:LC` (L759), prior to taking `.re`. -/
def chiralPotentialC (p : ChiralParams) (p1 p2 p3 q : ℝ) : ℂ :=
  let U := unitaryU p.f (condensateU0 p) p1 p2 p3 q;
  -(((p.f : ℂ) ^ 2 * (p.B : ℂ) / 2) * (massMatrix p * U + Uᴴ * (massMatrix p)ᴴ).trace +
    (p.c : ℂ) * (p.f : ℂ) ^ 4 *
      (Complex.exp (-Complex.I * (p.xi : ℂ)) * U.det +
        Complex.exp (Complex.I * (p.xi : ℂ)) * (Uᴴ).det))

/-- Real static potential `V(p₁, p₂, p₃, q) = -L_pot` from `eq:LC` (L759). -/
def chiralPotential (p : ChiralParams) (p1 p2 p3 q : ℝ) : ℝ :=
  (chiralPotentialC p p1 p2 p3 q).re

/-- `chiralPotentialC` is identically real (its imaginary part vanishes identically). -/
lemma chiralPotentialC_im_zero (p : ChiralParams) (p1 p2 p3 q : ℝ) :
    (chiralPotentialC p p1 p2 p3 q).im = 0 := by
  unfold chiralPotentialC
  set U := unitaryU p.f (condensateU0 p) p1 p2 p3 q
  have htr_conj : (Uᴴ * (massMatrix p)ᴴ).trace = star ((massMatrix p * U).trace) := by
    rw [← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose]
  have hdet_conj : (Uᴴ).det = star U.det := by
    rw [Matrix.det_conjTranspose]
  have h1 : ((massMatrix p * U + Uᴴ * (massMatrix p)ᴴ).trace).im = 0 := by
    rw [Matrix.trace_add, htr_conj, Complex.add_im, Complex.star_def, Complex.conj_im,
      add_neg_cancel]
  have h2 : (Complex.exp (-Complex.I * (p.xi : ℂ)) * U.det +
      Complex.exp (Complex.I * (p.xi : ℂ)) * (Uᴴ).det).im = 0 := by
    have he : Complex.exp (Complex.I * (p.xi : ℂ)) =
        star (Complex.exp (-Complex.I * (p.xi : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg]
    rw [he, hdet_conj, ← star_mul', Complex.add_im, Complex.star_def, Complex.conj_im,
      add_neg_cancel]
  have hc1 : (((p.f : ℂ) ^ 2 * (p.B : ℂ) / 2)).im = 0 := by
    have : ((p.f : ℂ) ^ 2 * (p.B : ℂ) / 2) = ((p.f ^ 2 * p.B / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_im]
  have hc2 : (((p.c : ℂ) * (p.f : ℂ) ^ 4)).im = 0 := by
    have : ((p.c : ℂ) * (p.f : ℂ) ^ 4) = ((p.c * p.f ^ 4 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_im]
  simp only [Complex.neg_im, Complex.add_im, Complex.mul_im, h1, h2, hc1, hc2,
    mul_zero, zero_mul, add_zero, neg_zero]

/-- Exact split of `chiralPotential` along a ray `t ↦ t • (v1, v2, v3, vq)` into the quark-mass
trace term and the explicit cosine determinant term `-2 c f⁴ cos(φ_u + φ_d - ξ + 2 t v_q / f)`. -/
lemma chiralPotential_line_eq (p : ChiralParams) (v1 v2 v3 vq t : ℝ) :
    chiralPotential p (t * v1) (t * v2) (t * v3) (t * vq) =
      -(p.f ^ 2 * p.B) *
        (massMatrix p * condensateU0 p *
          NormedSpace.exp (t • ((Complex.I / (p.f : ℂ)) • mesonPhi v1 v2 v3 vq))).trace.re -
      2 * p.c * p.f ^ 4 * Real.cos (p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f) := by
  unfold chiralPotential chiralPotentialC
  set U := unitaryU p.f (condensateU0 p) (t * v1) (t * v2) (t * v3) (t * vq)
  have htr : (massMatrix p * U + Uᴴ * (massMatrix p)ᴴ).trace.re =
      2 * (massMatrix p * U).trace.re := by
    rw [Matrix.trace_add, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose,
      Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have hU_eq : massMatrix p * U =
      massMatrix p * condensateU0 p *
        NormedSpace.exp (t • ((Complex.I / (p.f : ℂ)) • mesonPhi v1 v2 v3 vq)) := by
    simp only [U, unitaryU]
    rw [mesonPhi_smul, smul_comm (t : ℝ), mul_assoc]
  have hdet_re : (Complex.exp (-Complex.I * (p.xi : ℂ)) * U.det +
      Complex.exp (Complex.I * (p.xi : ℂ)) * (Uᴴ).det).re =
      2 * Real.cos (p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f) := by
    have he : Complex.exp (Complex.I * (p.xi : ℂ)) =
        star (Complex.exp (-Complex.I * (p.xi : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal, neg_neg]
    rw [he, Matrix.det_conjTranspose, ← star_mul', Complex.add_re, Complex.star_def,
      Complex.conj_re, det_unitaryU_line, ← Complex.exp_add]
    have harg : -Complex.I * (p.xi : ℂ) +
        Complex.I * ((p.phi_u + p.phi_d + 2 * t * vq / p.f : ℝ) : ℂ) =
        ((p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
    ring
  have hc1 : ((p.f : ℂ) ^ 2 * (p.B : ℂ) / 2) = ((p.f ^ 2 * p.B / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hc2 : ((p.c : ℂ) * (p.f : ℂ) ^ 4) = ((p.c * p.f ^ 4 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hc1, hc2, Complex.neg_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    htr, hU_eq, hdet_re]
  ring

/-- Iterated `n`-th derivative of `t ↦ (A * exp(t • X)).trace.re` for `Mat2`. -/
lemma trace_exp_iterated_mat2 (A X : Mat2) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (A * NormedSpace.exp (t • X)).trace.re) =
      fun t => (A * X ^ n * NormedSpace.exp (t • X)).trace.re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [pow_succ, ← mul_assoc A]
    exact (mat2_trace_re_exp_smul_hasDerivAt (A * X ^ n) X t).deriv

/-- Diagonal product `M * U_0 = diag(m_u e^{i(α_u+φ_u)}, m_d e^{i(α_d+φ_d)})`. -/
lemma massMatrix_mul_condensateU0 (p : ChiralParams) :
    massMatrix p * condensateU0 p =
      Matrix.diagonal ![(p.m_u : ℂ) * Complex.exp (Complex.I * ((p.alpha_u + p.phi_u : ℝ) : ℂ)),
        (p.m_d : ℂ) * Complex.exp (Complex.I * ((p.alpha_d + p.phi_d : ℝ) : ℂ))] := by
  unfold massMatrix condensateU0
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i
  · change ((p.m_u : ℂ) * Complex.exp (Complex.I * p.alpha_u)) *
        Complex.exp (Complex.I * p.phi_u) =
      (p.m_u : ℂ) * Complex.exp (Complex.I * ((p.alpha_u + p.phi_u : ℝ) : ℂ))
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · change ((p.m_d : ℂ) * Complex.exp (Complex.I * p.alpha_d)) *
        Complex.exp (Complex.I * p.phi_d) =
      (p.m_d : ℂ) * Complex.exp (Complex.I * ((p.alpha_d + p.phi_d : ℝ) : ℂ))
    rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- Individual quark-mass curvature parameters `a_u`, `a_d`, their sum `A` (`m_π²`),
their difference `D` (`π⁰`-`η'` mixing), and the exact determinant curvature `K` (`8 |λ| f_π² cos γ`). -/
def massCurvU (p : ChiralParams) : ℝ := p.B * p.m_u * Real.cos (p.alpha_u + p.phi_u)

/-- Down-quark mass curvature `a_d = B_0 m_d cos(α_d + φ_d)`. -/
def massCurvD (p : ChiralParams) : ℝ := p.B * p.m_d * Real.cos (p.alpha_d + p.phi_d)

/-- Exact squared pion mass `A = a_u + a_d = B_0 (m_u cos(α_u + φ_u) + m_d cos(α_d + φ_d))`. -/
def massSumA (p : ChiralParams) : ℝ := massCurvU p + massCurvD p

/-- Exact off-diagonal `π⁰`-`η'` mass-squared mixing `D = a_u - a_d`. -/
def massDiffD (p : ChiralParams) : ℝ := massCurvU p - massCurvD p

/-- Exact determinant contribution to `m_{η'}²`: `K = 8 |λ| f_π² cos(ξ - φ_u - φ_d)`. -/
def detMassK (p : ChiralParams) : ℝ := 8 * p.c * p.f ^ 2 * Real.cos (p.xi - p.phi_u - p.phi_d)

/-- Exact first-order trace moment `(M U_0 ((i/f) Φ)).trace.re`. -/
lemma trace_moment_one (p : ChiralParams) (v1 v2 v3 vq : ℝ) :
    (massMatrix p * condensateU0 p * ((Complex.I / (p.f : ℂ)) • mesonPhi v1 v2 v3 vq)).trace.re =
      -(1 / p.f) * (p.m_u * Real.sin (p.alpha_u + p.phi_u) * (v3 + vq) +
        p.m_d * Real.sin (p.alpha_d + p.phi_d) * (-v3 + vq)) := by
  rw [massMatrix_mul_condensateU0]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, mesonPhi, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.reduceEq, ite_true, ite_false, zero_mul, add_zero, zero_add]
  have hterm (m β x : ℝ) :
      ((m : ℂ) * Complex.exp (Complex.I * (β : ℂ)) *
        (Complex.I / (p.f : ℂ) * (x : ℂ))).re = -(1 / p.f) * (m * Real.sin β * x) := by
    have hre : ((m : ℂ) * Complex.exp (Complex.I * (β : ℂ)) *
        (Complex.I / (p.f : ℂ) * (x : ℂ))) =
        ((m * x / p.f : ℝ) : ℂ) * (Complex.exp ((β : ℂ) * Complex.I) * Complex.I) := by
      rw [mul_comm Complex.I (β : ℂ)]; push_cast; ring
    rw [hre, Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.exp_ofReal_mul_I_im]
    ring
  rw [Complex.add_re, hterm, hterm]
  ring

/-- Exact second-order trace moment `(M U_0 ((i/f) Φ)²).trace.re`. -/
lemma trace_moment_two (p : ChiralParams) (v1 v2 v3 vq : ℝ) :
    (massMatrix p * condensateU0 p *
      ((Complex.I / (p.f : ℂ)) • mesonPhi v1 v2 v3 vq) ^ 2).trace.re =
      -(1 / p.f ^ 2) *
        (p.m_u * Real.cos (p.alpha_u + p.phi_u) * (v1 ^ 2 + v2 ^ 2 + (v3 + vq) ^ 2) +
         p.m_d * Real.cos (p.alpha_d + p.phi_d) * (v1 ^ 2 + v2 ^ 2 + (-v3 + vq) ^ 2)) := by
  rw [massMatrix_mul_condensateU0, smul_pow]
  have hc : (Complex.I / (p.f : ℂ)) ^ 2 = ((-(1 / p.f ^ 2) : ℝ) : ℂ) := by
    rw [div_pow, Complex.I_sq]; push_cast; ring
  rw [hc]
  rcases mesonPhi_sq_diag v1 v2 v3 vq with ⟨h0, h1⟩
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.reduceEq, ite_true, ite_false, zero_mul, add_zero, zero_add, h0, h1]
  have hterm (m β x : ℝ) :
      ((m : ℂ) * Complex.exp (Complex.I * (β : ℂ)) *
        (((-(1 / p.f ^ 2) : ℝ) : ℂ) * (x : ℂ))).re = -(1 / p.f ^ 2) * (m * Real.cos β * x) := by
    have hre : ((m : ℂ) * Complex.exp (Complex.I * (β : ℂ)) *
        (((-(1 / p.f ^ 2) : ℝ) : ℂ) * (x : ℂ))) =
        ((-(1 / p.f ^ 2) * m * x : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I) := by
      rw [mul_comm Complex.I (β : ℂ)]; push_cast; ring
    rw [hre, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  rw [Complex.add_re, hterm, hterm]
  ring

/-- Exact first derivative of `chiralPotential` along any direction `v = (v₁, v₂, v₃, v_q)` at `0`
when `p.f ≠ 0`. -/
theorem chiralPotential_hasDerivAt_zero (p : ChiralParams) (hf : p.f ≠ 0) (v1 v2 v3 vq : ℝ) :
    HasDerivAt (fun t : ℝ => chiralPotential p (t * v1) (t * v2) (t * v3) (t * vq))
      (p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) -
          p.m_d * Real.sin (p.alpha_d + p.phi_d)) * v3 +
       (p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) +
          p.m_d * Real.sin (p.alpha_d + p.phi_d)) -
        4 * p.c * p.f ^ 3 * Real.sin (p.xi - p.phi_u - p.phi_d)) * vq) 0 := by
  have heq : (fun t : ℝ => chiralPotential p (t * v1) (t * v2) (t * v3) (t * vq)) =
      fun t => -(p.f ^ 2 * p.B) *
        (massMatrix p * condensateU0 p *
          NormedSpace.exp (t • ((Complex.I / (p.f : ℂ)) • mesonPhi v1 v2 v3 vq))).trace.re -
      2 * p.c * p.f ^ 4 * Real.cos (p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f) := by
    funext t; exact chiralPotential_line_eq p v1 v2 v3 vq t
  rw [heq]
  let X : Mat2 := (Complex.I / (p.f : ℂ)) • mesonPhi v1 v2 v3 vq
  have hd1 : HasDerivAt
      (fun t : ℝ => (massMatrix p * condensateU0 p * NormedSpace.exp (t • X)).trace.re)
      (massMatrix p * condensateU0 p * X).trace.re 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using
      mat2_trace_re_exp_smul_hasDerivAt (massMatrix p * condensateU0 p) X 0
  have hd2_arg : HasDerivAt (fun t : ℝ => p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f)
      (2 * vq / p.f) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => (2 * vq / p.f) * t) (2 * vq / p.f) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * vq / p.f)
    have hfun : (fun t : ℝ => p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f) =
        fun t => (p.phi_u + p.phi_d - p.xi) + (2 * vq / p.f) * t := by
      funext t; ring
    rw [hfun]
    exact hlin.const_add _
  have hd2 : HasDerivAt
      (fun t : ℝ => Real.cos (p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f))
      (-Real.sin (p.phi_u + p.phi_d - p.xi) * (2 * vq / p.f)) 0 := by
    have hc := hd2_arg.cos
    have h0 : p.phi_u + p.phi_d - p.xi + 2 * 0 * vq / p.f = p.phi_u + p.phi_d - p.xi := by ring
    exact hc.congr_deriv (by rw [h0])
  have hd_sub := (hd1.const_mul (-(p.f ^ 2 * p.B))).fun_sub (hd2.const_mul (2 * p.c * p.f ^ 4))
  have hval : -(p.f ^ 2 * p.B) * (massMatrix p * condensateU0 p * X).trace.re -
      2 * p.c * p.f ^ 4 * (-Real.sin (p.phi_u + p.phi_d - p.xi) * (2 * vq / p.f)) =
      p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) -
          p.m_d * Real.sin (p.alpha_d + p.phi_d)) * v3 +
        (p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) +
          p.m_d * Real.sin (p.alpha_d + p.phi_d)) -
        4 * p.c * p.f ^ 3 * Real.sin (p.xi - p.phi_u - p.phi_d)) * vq := by
    rw [trace_moment_one]
    have hsin : Real.sin (p.phi_u + p.phi_d - p.xi) = -Real.sin (p.xi - p.phi_u - p.phi_d) := by
      have : p.phi_u + p.phi_d - p.xi = -(p.xi - p.phi_u - p.phi_d) := by ring
      rw [this, Real.sin_neg]
    rw [hsin]
    field_simp [hf]
    ring
  exact hd_sub.congr_deriv hval

/-- Exact first-order stationarity characterization at `Φ = 0` for `f ≠ 0`:
all directional first derivatives vanish iff
`B_0 m_u sin(α_u + φ_u) = B_0 m_d sin(α_d + φ_d) = 2 |λ| f_π² sin(ξ - φ_u - φ_d)`. -/
theorem chiralPotential_stationary_iff (p : ChiralParams) (hf : p.f ≠ 0) :
    (∀ v1 v2 v3 vq : ℝ,
      deriv (fun t : ℝ => chiralPotential p (t * v1) (t * v2) (t * v3) (t * vq)) 0 = 0) ↔
      (p.B * p.m_u * Real.sin (p.alpha_u + p.phi_u) =
          p.B * p.m_d * Real.sin (p.alpha_d + p.phi_d) ∧
       p.B * p.m_u * Real.sin (p.alpha_u + p.phi_u) =
          2 * p.c * p.f ^ 2 * Real.sin (p.xi - p.phi_u - p.phi_d)) := by
  have hderiv : ∀ v1 v2 v3 vq : ℝ,
      deriv (fun t : ℝ => chiralPotential p (t * v1) (t * v2) (t * v3) (t * vq)) 0 =
        p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) -
          p.m_d * Real.sin (p.alpha_d + p.phi_d)) * v3 +
        (p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) +
          p.m_d * Real.sin (p.alpha_d + p.phi_d)) -
          4 * p.c * p.f ^ 3 * Real.sin (p.xi - p.phi_u - p.phi_d)) * vq :=
    fun v1 v2 v3 vq => (chiralPotential_hasDerivAt_zero p hf v1 v2 v3 vq).deriv
  constructor
  · intro h
    have h3 := h 0 0 1 0
    have hq := h 0 0 0 1
    rw [hderiv] at h3 hq
    simp only [mul_one, mul_zero, add_zero, zero_add] at h3 hq
    have h3' : p.f * (p.B * p.m_u * Real.sin (p.alpha_u + p.phi_u) -
        p.B * p.m_d * Real.sin (p.alpha_d + p.phi_d)) = 0 := by linarith
    have heq1 : p.B * p.m_u * Real.sin (p.alpha_u + p.phi_u) =
        p.B * p.m_d * Real.sin (p.alpha_d + p.phi_d) :=
      sub_eq_zero.mp ((mul_eq_zero.mp h3').resolve_left hf)
    have hq' : p.f * (2 * (p.B * p.m_u * Real.sin (p.alpha_u + p.phi_u) -
        2 * p.c * p.f ^ 2 * Real.sin (p.xi - p.phi_u - p.phi_d))) = 0 := by linarith
    have heq2 : p.B * p.m_u * Real.sin (p.alpha_u + p.phi_u) =
        2 * p.c * p.f ^ 2 * Real.sin (p.xi - p.phi_u - p.phi_d) := by
      have h0 := (mul_eq_zero.mp hq').resolve_left hf
      linarith
    exact ⟨heq1, heq2⟩
  · rintro ⟨h1, h2⟩ v1 v2 v3 vq
    rw [hderiv]
    have hdiff : p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) -
        p.m_d * Real.sin (p.alpha_d + p.phi_d)) = 0 := by
      calc p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) -
              p.m_d * Real.sin (p.alpha_d + p.phi_d))
          = p.f * (p.B * p.m_u * Real.sin (p.alpha_u + p.phi_u) -
              p.B * p.m_d * Real.sin (p.alpha_d + p.phi_d)) := by ring
        _ = 0 := by rw [h1, sub_self, mul_zero]
    have hsum : p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) +
        p.m_d * Real.sin (p.alpha_d + p.phi_d)) -
        4 * p.c * p.f ^ 3 * Real.sin (p.xi - p.phi_u - p.phi_d) = 0 := by
      calc p.f * p.B * (p.m_u * Real.sin (p.alpha_u + p.phi_u) +
              p.m_d * Real.sin (p.alpha_d + p.phi_d)) -
            4 * p.c * p.f ^ 3 * Real.sin (p.xi - p.phi_u - p.phi_d)
          = p.f * (p.B * p.m_u * Real.sin (p.alpha_u + p.phi_u) +
              p.B * p.m_d * Real.sin (p.alpha_d + p.phi_d) -
              2 * (2 * p.c * p.f ^ 2 * Real.sin (p.xi - p.phi_u - p.phi_d))) := by ring
        _ = 0 := by rw [← h1, ← h2]; ring
    rw [hdiff, hsum]; ring

/-- Exact second derivative of `chiralPotential` along any direction `v = (v₁, v₂, v₃, v_q)` at `0`
when `p.f ≠ 0`:
`V''(0) = A (v₁² + v₂² + v₃²) + 2 D v₃ v_q + (A + K) v_q²`,
where `A = B_0 (m_u cos(α_u + φ_u) + m_d cos(α_d + φ_d))`,
`D = B_0 (m_u cos(α_u + φ_u) - m_d cos(α_d + φ_d))`, and
`K = 8 |λ| f_π² cos(ξ - φ_u - φ_d)`. -/
theorem chiralPotential_secondDeriv_zero (p : ChiralParams) (hf : p.f ≠ 0) (v1 v2 v3 vq : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => chiralPotential p (t * v1) (t * v2) (t * v3) (t * vq)) 0 =
      massSumA p * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) +
      2 * massDiffD p * v3 * vq +
      (massSumA p + detMassK p) * vq ^ 2 := by
  have heq : (fun t : ℝ => chiralPotential p (t * v1) (t * v2) (t * v3) (t * vq)) =
      fun t => -(p.f ^ 2 * p.B) *
        (massMatrix p * condensateU0 p *
          NormedSpace.exp (t • ((Complex.I / (p.f : ℂ)) • mesonPhi v1 v2 v3 vq))).trace.re -
      2 * p.c * p.f ^ 4 * Real.cos (p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f) := by
    funext t; exact chiralPotential_line_eq p v1 v2 v3 vq t
  rw [heq]
  let X : Mat2 := (Complex.I / (p.f : ℂ)) • mesonPhi v1 v2 v3 vq
  let f1 : ℝ → ℝ := fun t => (massMatrix p * condensateU0 p * NormedSpace.exp (t • X)).trace.re
  let f2 : ℝ → ℝ := fun t => Real.cos (p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f)
  have hf1_d1 : ∀ t : ℝ, HasDerivAt f1
      (massMatrix p * condensateU0 p * X * NormedSpace.exp (t • X)).trace.re t :=
    fun t => mat2_trace_re_exp_smul_hasDerivAt (massMatrix p * condensateU0 p) X t
  have hf1_d2 : ∀ t : ℝ, HasDerivAt
      (fun r => (massMatrix p * condensateU0 p * X * NormedSpace.exp (r • X)).trace.re)
      (massMatrix p * condensateU0 p * X ^ 2 * NormedSpace.exp (t • X)).trace.re t := by
    intro t
    simpa only [sq, mul_assoc] using
      mat2_trace_re_exp_smul_hasDerivAt (massMatrix p * condensateU0 p * X) X t
  have harg : ∀ t : ℝ, HasDerivAt (fun r : ℝ => p.phi_u + p.phi_d - p.xi + 2 * r * vq / p.f)
      (2 * vq / p.f) t := by
    intro t
    have hlin : HasDerivAt (fun r : ℝ => (2 * vq / p.f) * r) (2 * vq / p.f) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * vq / p.f)
    have hfun : (fun r : ℝ => p.phi_u + p.phi_d - p.xi + 2 * r * vq / p.f) =
        fun r => (p.phi_u + p.phi_d - p.xi) + (2 * vq / p.f) * r := by
      funext r; ring
    rw [hfun]
    exact hlin.const_add _
  have hf2_d1 : ∀ t : ℝ, HasDerivAt f2
      (-Real.sin (p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f) * (2 * vq / p.f)) t := by
    intro t
    exact (Real.hasDerivAt_cos _).comp t (harg t)
  have hf2_d2 : ∀ t : ℝ, HasDerivAt
      (fun r => -Real.sin (p.phi_u + p.phi_d - p.xi + 2 * r * vq / p.f) * (2 * vq / p.f))
      (-(Real.cos (p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f) * (2 * vq / p.f)) *
        (2 * vq / p.f)) t := by
    intro t
    exact (((Real.hasDerivAt_sin _).comp t (harg t)).fun_neg).mul_const (2 * vq / p.f)
  have hd_first : deriv (fun t => -(p.f ^ 2 * p.B) * f1 t - 2 * p.c * p.f ^ 4 * f2 t) =
      fun t => -(p.f ^ 2 * p.B) *
        (massMatrix p * condensateU0 p * X * NormedSpace.exp (t • X)).trace.re -
      2 * p.c * p.f ^ 4 *
        (-Real.sin (p.phi_u + p.phi_d - p.xi + 2 * t * vq / p.f) * (2 * vq / p.f)) := by
    funext t
    exact ((hf1_d1 t).const_mul (-(p.f ^ 2 * p.B)) |>.fun_sub
      ((hf2_d1 t).const_mul (2 * p.c * p.f ^ 4))).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (deriv (fun t => -(p.f ^ 2 * p.B) * f1 t - 2 * p.c * p.f ^ 4 * f2 t)) 0 = _
  rw [hd_first]
  have hd_second := ((hf1_d2 0).const_mul (-(p.f ^ 2 * p.B))).fun_sub
    ((hf2_d2 0).const_mul (2 * p.c * p.f ^ 4))
  rw [hd_second.deriv]
  simp only [zero_smul, NormedSpace.exp_zero, mul_one, mul_zero, zero_mul, zero_div, add_zero]
  rw [trace_moment_two]
  have hcos : Real.cos (p.phi_u + p.phi_d - p.xi) = Real.cos (p.xi - p.phi_u - p.phi_d) := by
    have : p.phi_u + p.phi_d - p.xi = -(p.xi - p.phi_u - p.phi_d) := by ring
    rw [this, Real.cos_neg]
  rw [hcos]
  unfold massSumA massDiffD massCurvU massCurvD detMassK
  field_simp [hf]
  ring

/-- For `f ≠ 0`, the exact `η'` diagonal curvature (`v = (0, 0, 0, 1)`) equals
`m_π² + 8 |λ| f_π² cos(ξ - φ_u - φ_d)` (and reduces to `8 |λ| f_π² cos(ξ - φ_u - φ_d)` in the
chiral limit `m_u = m_d = 0`). -/
theorem etaPrime_curv_eq (p : ChiralParams) (hf : p.f ≠ 0) :
    iteratedDeriv 2 (fun t : ℝ => chiralPotential p 0 0 0 t) 0 =
      massSumA p + 8 * p.c * p.f ^ 2 * Real.cos (p.xi - p.phi_u - p.phi_d) := by
  have h := chiralPotential_secondDeriv_zero p hf 0 0 0 1
  simp only [mul_zero, mul_one, sq, add_zero, zero_add] at h
  simpa [detMassK] using h

/-- Refutation of the printed factor `16` in `Ai:2024cnp#EQ-62` (L784):
the exact determinant mass-squared contribution `detMassK p = 8 c f² cos(ξ - φ_u - φ_d)` is
identically half of the printed `16 c f² cos(ξ - φ_u - φ_d)`, and differs from it whenever
`c > 0`, `f ≠ 0`, and `cos(ξ - φ_u - φ_d) ≠ 0`. -/
theorem etaPrime_det_factor_is_eight_not_sixteen (p : ChiralParams) :
    detMassK p = (1 / 2 : ℝ) * (16 * p.c * p.f ^ 2 * Real.cos (p.xi - p.phi_u - p.phi_d)) ∧
    (0 < p.c → p.f ≠ 0 → Real.cos (p.xi - p.phi_u - p.phi_d) ≠ 0 →
      detMassK p ≠ 16 * p.c * p.f ^ 2 * Real.cos (p.xi - p.phi_u - p.phi_d)) := by
  refine ⟨by unfold detMassK; ring, ?_⟩
  intro hc hf hcos heq
  unfold detMassK at heq
  have hnz : p.c * p.f ^ 2 * Real.cos (p.xi - p.phi_u - p.phi_d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc.ne' (pow_ne_zero 2 hf)) hcos
  have h8 : (8 : ℝ) * (p.c * p.f ^ 2 * Real.cos (p.xi - p.phi_u - p.phi_d)) = 0 := by linarith
  exact absurd ((mul_eq_zero.mp h8).resolve_left (by norm_num)) hnz

/-- Exact `2 × 2` neutral squared-mass matrix in the `(π⁰, η')` basis. -/
def neutralMassMatrix (A D K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A, D; D, A + K]

/-- Exact `4 × 4` squared-mass Hessian matrix in the canonically normalized `(π₁, π₂, π⁰, η')` basis. -/
def fullMassMatrix (p : ChiralParams) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A := massSumA p
  let D := massDiffD p
  let K := detMassK p
  !![A, 0, 0, 0;
     0, A, 0, 0;
     0, 0, A, D;
     0, 0, D, A + K]

/-- The quadratic form `vᵀ M² v` of `fullMassMatrix p` equals the exact second derivative of
`chiralPotential` along `v` at `0` for `f ≠ 0`. -/
theorem fullMassMatrix_eq_secondDeriv (p : ChiralParams) (hf : p.f ≠ 0) (v : Fin 4 → ℝ) :
    dotProduct v (fullMassMatrix p *ᵥ v) =
      iteratedDeriv 2 (fun t : ℝ => chiralPotential p (t * v 0) (t * v 1) (t * v 2) (t * v 3)) 0 := by
  rw [chiralPotential_secondDeriv_zero p hf]
  simp only [fullMassMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Upper neutral squared-mass eigenvalue `λ_+ = A + K/2 + √((K/2)² + D²)`. -/
def neutralEigPlus (A D K : ℝ) : ℝ := A + K / 2 + Real.sqrt ((K / 2) ^ 2 + D ^ 2)

/-- Lower neutral squared-mass eigenvalue `λ_- = A + K/2 - √((K/2)² + D²)`. -/
def neutralEigMinus (A D K : ℝ) : ℝ := A + K / 2 - Real.sqrt ((K / 2) ^ 2 + D ^ 2)

/-- Exact trace, determinant, and characteristic polynomial factorization of `neutralMassMatrix`. -/
theorem neutralMassMatrix_eigenvalues_algebra (A D K : ℝ) :
    neutralEigPlus A D K + neutralEigMinus A D K = (neutralMassMatrix A D K).trace ∧
    neutralEigPlus A D K * neutralEigMinus A D K = (neutralMassMatrix A D K).det ∧
    (neutralMassMatrix A D K).det = A * (A + K) - D ^ 2 ∧
    ∀ lam : ℝ, (neutralMassMatrix A D K - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (lam - neutralEigPlus A D K) * (lam - neutralEigMinus A D K) := by
  have hsq : Real.sqrt ((K / 2) ^ 2 + D ^ 2) ^ 2 = (K / 2) ^ 2 + D ^ 2 :=
    Real.sq_sqrt (by positivity)
  have htr : (neutralMassMatrix A D K).trace = 2 * A + K := by
    simp [neutralMassMatrix, Matrix.trace, Fin.sum_univ_two]; ring
  have hdet : (neutralMassMatrix A D K).det = A * (A + K) - D ^ 2 := by
    simp [neutralMassMatrix, Matrix.det_fin_two]; ring
  refine ⟨?_, ?_, hdet, ?_⟩
  · rw [htr]; unfold neutralEigPlus neutralEigMinus; ring
  · rw [hdet]; unfold neutralEigPlus neutralEigMinus; nlinarith [hsq]
  · intro lam
    simp only [neutralMassMatrix, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, ite_false, Fin.reduceEq, mul_one, mul_zero, sub_zero]
    unfold neutralEigPlus neutralEigMinus
    nlinarith [hsq]

/-- Exact determinant factorization `A(A + K) - D² = 4 a_u a_d + A K` for `ChiralParams`. -/
lemma neutral_det_factor (p : ChiralParams) :
    (neutralMassMatrix (massSumA p) (massDiffD p) (detMassK p)).det =
      4 * massCurvU p * massCurvD p + massSumA p * detMassK p := by
  rw [(neutralMassMatrix_eigenvalues_algebra _ _ _).2.2.1]
  unfold massSumA massDiffD
  ring

/-- Exact diagonal neutral eigenvalues when `D = 0` (`a_u = a_d`):
`λ_+ = max(A, A + K)` and `λ_- = min(A, A + K)`. -/
theorem neutralEig_of_D_zero (A K : ℝ) :
    neutralEigPlus A 0 K = max A (A + K) ∧ neutralEigMinus A 0 K = min A (A + K) := by
  unfold neutralEigPlus neutralEigMinus
  simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
  by_cases hK : 0 ≤ K
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
    constructor <;> ring
  · rw [abs_of_neg (by linarith), max_eq_left (by linarith), min_eq_right (by linarith)]
    constructor <;> ring

/-- Nonzero eigenvector verification for both `neutralEigPlus` and `neutralEigMinus`. -/
theorem neutralMassMatrix_eigenvectors (A D K : ℝ) :
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ neutralMassMatrix A D K *ᵥ v = neutralEigPlus A D K • v) ∧
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ neutralMassMatrix A D K *ᵥ v = neutralEigMinus A D K • v) := by
  set r := Real.sqrt ((K / 2) ^ 2 + D ^ 2)
  have hr_sq : r ^ 2 = (K / 2) ^ 2 + D ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · by_cases hD : D = 0
    · by_cases hK : 0 ≤ K
      · refine ⟨![0, 1], fun h => by simpa using congrFun h 1, ?_⟩
        have heig : neutralEigPlus A D K = A + K := by
          rw [hD, (neutralEig_of_D_zero A K).1, max_eq_right (by linarith)]
        rw [heig]
        ext i; fin_cases i <;>
          simp [neutralMassMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD]
      · refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ?_⟩
        have heig : neutralEigPlus A D K = A := by
          rw [hD, (neutralEig_of_D_zero A K).1, max_eq_left (by linarith)]
        rw [heig]
        ext i; fin_cases i <;>
          simp [neutralMassMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD]
    · refine ⟨![D, K / 2 + r], fun h => hD (by simpa using congrFun h 0), ?_⟩
      ext i; fin_cases i <;>
        simp [neutralMassMatrix, neutralEigPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · nlinarith [hr_sq]
  · by_cases hD : D = 0
    · by_cases hK : 0 ≤ K
      · refine ⟨![1, 0], fun h => by simpa using congrFun h 0, ?_⟩
        have heig : neutralEigMinus A D K = A := by
          rw [hD, (neutralEig_of_D_zero A K).2, min_eq_left (by linarith)]
        rw [heig]
        ext i; fin_cases i <;>
          simp [neutralMassMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD]
      · refine ⟨![0, 1], fun h => by simpa using congrFun h 1, ?_⟩
        have heig : neutralEigMinus A D K = A + K := by
          rw [hD, (neutralEig_of_D_zero A K).2, min_eq_right (by linarith)]
        rw [heig]
        ext i; fin_cases i <;>
          simp [neutralMassMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD]
    · refine ⟨![D, K / 2 - r], fun h => hD (by simpa using congrFun h 0), ?_⟩
      ext i; fin_cases i <;>
        simp [neutralMassMatrix, neutralEigMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · nlinarith [hr_sq]

/-- Exact asymptotic error bounds in the large-`K` regime (`K > 0`):
`0 ≤ λ_+ - (K + A) ≤ D² / K` and `0 ≤ A - λ_- ≤ D² / K` (level repulsion). -/
theorem neutralEig_large_K_pos_bounds {A D K : ℝ} (hK : 0 < K) :
    0 ≤ neutralEigPlus A D K - (K + A) ∧
    neutralEigPlus A D K - (K + A) ≤ D ^ 2 / K ∧
    0 ≤ A - neutralEigMinus A D K ∧
    A - neutralEigMinus A D K ≤ D ^ 2 / K := by
  set r := Real.sqrt ((K / 2) ^ 2 + D ^ 2)
  have hr_ge : K / 2 ≤ r := by
    have h1 : Real.sqrt ((K / 2) ^ 2) ≤ r := Real.sqrt_le_sqrt (by linarith [sq_nonneg D])
    rwa [Real.sqrt_sq (by linarith)] at h1
  have hr_le : r ≤ K / 2 + D ^ 2 / K := by
    have hpos : 0 ≤ K / 2 + D ^ 2 / K := by positivity
    rw [← Real.sqrt_sq hpos]
    apply Real.sqrt_le_sqrt
    have hcalc : (K / 2 + D ^ 2 / K) ^ 2 = (K / 2) ^ 2 + D ^ 2 + (D ^ 2 / K) ^ 2 := by
      field_simp [hK.ne']; ring
    rw [hcalc]
    linarith [sq_nonneg (D ^ 2 / K)]
  unfold neutralEigPlus neutralEigMinus
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Large-`c` limit of the heavy and light neutral eigenvalues when `f ≠ 0` and `cos γ > 0`:
`λ_+ / (c f² cos γ) → 8` (not `16`!) and `λ_- → A` as `c → +∞`. -/
theorem neutralEig_large_c_tendsto {A D f gam : ℝ} (hf : f ≠ 0) (hcos : 0 < Real.cos gam) :
    Tendsto (fun c : ℝ =>
      neutralEigPlus A D (8 * c * f ^ 2 * Real.cos gam) / (c * f ^ 2 * Real.cos gam))
      atTop (𝓝 8) ∧
    Tendsto (fun c : ℝ => neutralEigMinus A D (8 * c * f ^ 2 * Real.cos gam))
      atTop (𝓝 A) := by
  have hfc : 0 < f ^ 2 * Real.cos gam := mul_pos (sq_pos_of_ne_zero hf) hcos
  have hinv : Tendsto (fun c : ℝ => c⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun c : ℝ => (c ^ 2)⁻¹) atTop (𝓝 0) := by
    have h := hinv.mul hinv
    simpa [sq, _root_.mul_inv_rev] using h
  constructor
  · have hlo : Tendsto (fun c : ℝ => (8 : ℝ) + A / (f ^ 2 * Real.cos gam) * c⁻¹) atTop (𝓝 8) := by
      simpa using (hinv.const_mul (A / (f ^ 2 * Real.cos gam))).const_add (8 : ℝ)
    have hhi : Tendsto (fun c : ℝ =>
        (8 : ℝ) + A / (f ^ 2 * Real.cos gam) * c⁻¹ +
          (D ^ 2 / (8 * (f ^ 2 * Real.cos gam) ^ 2)) * (c ^ 2)⁻¹) atTop (𝓝 8) := by
      simpa using hlo.add (hinv2.const_mul (D ^ 2 / (8 * (f ^ 2 * Real.cos gam) ^ 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      have hK : 0 < 8 * c * f ^ 2 * Real.cos gam := by positivity
      have hb := (neutralEig_large_K_pos_bounds (A := A) (D := D) hK).1
      have hden : 0 < c * f ^ 2 * Real.cos gam := by positivity
      rw [le_div_iff₀ hden]
      have hrew : (8 + A / (f ^ 2 * Real.cos gam) * c⁻¹) * (c * f ^ 2 * Real.cos gam) =
          8 * c * f ^ 2 * Real.cos gam + A := by
        field_simp [hc.ne', hfc.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      have hK : 0 < 8 * c * f ^ 2 * Real.cos gam := by positivity
      have hb := (neutralEig_large_K_pos_bounds (A := A) (D := D) hK).2.1
      have hden : 0 < c * f ^ 2 * Real.cos gam := by positivity
      rw [div_le_iff₀ hden]
      have hrew : (8 + A / (f ^ 2 * Real.cos gam) * c⁻¹ +
          D ^ 2 / (8 * (f ^ 2 * Real.cos gam) ^ 2) * (c ^ 2)⁻¹) *
            (c * f ^ 2 * Real.cos gam) =
          8 * c * f ^ 2 * Real.cos gam + A + D ^ 2 / (8 * c * f ^ 2 * Real.cos gam) := by
        field_simp [hc.ne', hfc.ne']
      linarith
  · have hlo : Tendsto (fun c : ℝ =>
        A - (D ^ 2 / (8 * f ^ 2 * Real.cos gam)) * c⁻¹) atTop (𝓝 A) := by
      simpa using tendsto_const_nhds.sub (hinv.const_mul (D ^ 2 / (8 * f ^ 2 * Real.cos gam)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      have hK : 0 < 8 * c * f ^ 2 * Real.cos gam := by positivity
      have hb := (neutralEig_large_K_pos_bounds (A := A) (D := D) hK).2.2.2
      have hrew : D ^ 2 / (8 * f ^ 2 * Real.cos gam) * c⁻¹ =
          D ^ 2 / (8 * c * f ^ 2 * Real.cos gam) := by
        field_simp [hc.ne', hfc.ne']
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      have hK : 0 < 8 * c * f ^ 2 * Real.cos gam := by positivity
      have hb := (neutralEig_large_K_pos_bounds (A := A) (D := D) hK).2.2.1
      linarith

/-- Failure regimes for the large-`c` positive-mass approximation:
(1) when `cos γ < 0` and `f ≠ 0`, `λ_- < 0` for all `c > A / (8 f² (-cos γ))`
    (tachyonic; proved via `λ_- ≤ K + A < 0`);
(2) when `cos γ = 0`, `K = 0` identically for every `c`, leaving exact eigenvalues `2 a_u` and `2 a_d`
(written via `A ± |D|`). -/
theorem neutralEig_failure_regimes (A D f gam : ℝ) :
    (f ≠ 0 → Real.cos gam < 0 → ∀ c : ℝ,
      A / (8 * f ^ 2 * (-Real.cos gam)) < c →
      neutralEigMinus A D (8 * c * f ^ 2 * Real.cos gam) < 0) ∧
    (Real.cos gam = 0 → ∀ c : ℝ,
      neutralEigPlus A D (8 * c * f ^ 2 * Real.cos gam) = A + |D| ∧
      neutralEigMinus A D (8 * c * f ^ 2 * Real.cos gam) = A - |D|) := by
  constructor
  · intro hf hcos c hc
    have hpos : 0 < 8 * f ^ 2 * (-Real.cos gam) := by
      have : 0 < f ^ 2 := sq_pos_of_ne_zero hf
      have : 0 < -Real.cos gam := neg_pos.mpr hcos
      positivity
    have hKA : 8 * c * f ^ 2 * Real.cos gam + A < 0 := by
      have hmul := (div_lt_iff₀ hpos).mp hc
      nlinarith
    unfold neutralEigMinus
    have hr : -(8 * c * f ^ 2 * Real.cos gam / 2) ≤
        Real.sqrt ((8 * c * f ^ 2 * Real.cos gam / 2) ^ 2 + D ^ 2) := by
      have h1 := Real.sqrt_le_sqrt (show (8 * c * f ^ 2 * Real.cos gam / 2) ^ 2 ≤
        (8 * c * f ^ 2 * Real.cos gam / 2) ^ 2 + D ^ 2 by linarith [sq_nonneg D])
      rw [Real.sqrt_sq_eq_abs] at h1
      exact (neg_le_abs _).trans h1
    linarith
  · intro hcos c
    simp only [hcos, mul_zero, neutralEigPlus, neutralEigMinus, zero_div, add_zero, sq, zero_add]
    rw [← sq, Real.sqrt_sq_eq_abs]
    exact ⟨rfl, rfl⟩

/-- Complete Sylvester positive-definiteness classification of the `4 × 4` squared-mass matrix
`fullMassMatrix p`: `M² ≻ 0` iff `A > 0` and `4 a_u a_d + A K > 0`. -/
theorem fullMassMatrix_posDef_iff (p : ChiralParams) :
    (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (fullMassMatrix p *ᵥ v)) ↔
      0 < massSumA p ∧ 0 < 4 * massCurvU p * massCurvD p + massSumA p * detMassK p := by
  have hquad : ∀ v : Fin 4 → ℝ, dotProduct v (fullMassMatrix p *ᵥ v) =
      massSumA p * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
      2 * massDiffD p * v 2 * v 3 +
      (massSumA p + detMassK p) * v 3 ^ 2 := by
    intro v
    simp only [fullMassMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hdet_eq : massSumA p * (massSumA p + detMassK p) - massDiffD p ^ 2 =
      4 * massCurvU p * massCurvD p + massSumA p * detMassK p := by
    unfold massSumA massDiffD; ring
  constructor
  · intro hpos
    have hA : 0 < massSumA p := by
      have h0 := hpos ![1, 0, 0, 0] (fun h => by simpa using congrFun h 0)
      rw [hquad] at h0
      simpa using h0
    have hdet : 0 < 4 * massCurvU p * massCurvD p + massSumA p * detMassK p := by
      let v : Fin 4 → ℝ := ![0, 0, -massDiffD p, massSumA p]
      have hv : v ≠ 0 := fun h => hA.ne' (by simpa [v] using congrFun h 3)
      have hval := hpos v hv
      rw [hquad] at hval
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hval
      have hfac : massSumA p * (0 ^ 2 + 0 ^ 2 + (-massDiffD p) ^ 2) +
          2 * massDiffD p * -massDiffD p * massSumA p +
          (massSumA p + detMassK p) * massSumA p ^ 2 =
          massSumA p * (4 * massCurvU p * massCurvD p + massSumA p * detMassK p) := by
        unfold massSumA massDiffD; ring
      rw [hfac] at hval
      exact pos_of_mul_pos_right hval hA.le
    exact ⟨hA, hdet⟩
  · rintro ⟨hA, hdet⟩ v hv
    rw [hquad]
    have hcs : massSumA p * (massSumA p * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
        2 * massDiffD p * v 2 * v 3 + (massSumA p + detMassK p) * v 3 ^ 2) =
        massSumA p ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
        (massSumA p * v 2 + massDiffD p * v 3) ^ 2 +
        (4 * massCurvU p * massCurvD p + massSumA p * detMassK p) * v 3 ^ 2 := by
      rw [← hdet_eq]; ring
    suffices hpos_mul : 0 < massSumA p * (massSumA p * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) +
        2 * massDiffD p * v 2 * v 3 + (massSumA p + detMassK p) * v 3 ^ 2) by
      exact pos_of_mul_pos_right hpos_mul hA.le
    rw [hcs]
    by_cases hv3 : v 3 ≠ 0
    · have h1 : 0 ≤ massSumA p ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by positivity
      have h2 : 0 ≤ (massSumA p * v 2 + massDiffD p * v 3) ^ 2 := sq_nonneg _
      have h3 : 0 < (4 * massCurvU p * massCurvD p + massSumA p * detMassK p) * v 3 ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero hv3)
      linarith
    · push Not at hv3
      rw [hv3]
      simp only [mul_zero, add_zero, sq]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv
        ext i; fin_cases i
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2
        · exact hv3
      rcases hne with h0 | h1 | h2
      · have : 0 < massSumA p ^ 2 * (v 0 * v 0 + v 1 * v 1) :=
          mul_pos (sq_pos_of_ne_zero hA.ne') (by nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (v 1)])
        nlinarith [mul_self_nonneg (massSumA p * v 2)]
      · have : 0 < massSumA p ^ 2 * (v 0 * v 0 + v 1 * v 1) :=
          mul_pos (sq_pos_of_ne_zero hA.ne') (by nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (v 0)])
        nlinarith [mul_self_nonneg (massSumA p * v 2)]
      · have : 0 < (massSumA p * v 2) * (massSumA p * v 2) :=
          mul_self_pos.mpr (mul_ne_zero hA.ne' h2)
        have : 0 ≤ massSumA p ^ 2 * (v 0 * v 0 + v 1 * v 1) := by
          nlinarith [sq_nonneg (massSumA p), mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
        linarith

/-- Stability corollaries:
(1) `A ≤ 0` implies `M²` is not positive definite (`¬ M² ≻ 0`);
(2) with one negative quark-mass curvature (`a_u > 0 > a_d` and `a_u + a_d > 0`), `M² ≻ 0` iff
    `K > -4 a_u a_d / (a_u + a_d) > 0` (finite-`c` stabilization threshold);
(3) when `cos(ξ - φ_u - φ_d) = -1` (e.g., `φ_u + φ_d = ξ + π`) with `A > 0`, `M² ≻ 0` fails
    whenever `8 c f² ≥ 4 a_u a_d / A`. -/
theorem fullMassMatrix_stability_corollaries (p : ChiralParams) :
    (massSumA p ≤ 0 → ¬ ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (fullMassMatrix p *ᵥ v)) ∧
    (0 < massCurvU p → massCurvD p < 0 → 0 < massSumA p →
      ((∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (fullMassMatrix p *ᵥ v)) ↔
        -(4 * massCurvU p * massCurvD p) / massSumA p < detMassK p)) ∧
    (0 < massSumA p → Real.cos (p.xi - p.phi_u - p.phi_d) = -1 →
      4 * massCurvU p * massCurvD p / massSumA p ≤ 8 * p.c * p.f ^ 2 →
      ¬ ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (fullMassMatrix p *ᵥ v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hA hpos
    exact hA.not_gt ((fullMassMatrix_posDef_iff p).mp hpos).1
  · intro _ _ hA
    rw [fullMassMatrix_posDef_iff p, and_iff_right hA, div_lt_iff₀ hA]
    constructor <;> intro h <;> linarith
  · intro hA hcos hge hpos
    have hdet := ((fullMassMatrix_posDef_iff p).mp hpos).2
    have hK : detMassK p = -(8 * p.c * p.f ^ 2) := by
      unfold detMassK; rw [hcos]; ring
    have hmul := (div_le_iff₀ hA).mp hge
    nlinarith

/-- Hard-constraint vacuum radius `R(Θ) = √(m_u² + m_d² + 2 m_u m_d cos Θ)` for `Θ = ξ + α_u + α_d`. -/
def vacuumRadius (m_u m_d Theta : ℝ) : ℝ :=
  Real.sqrt (m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos Theta)

/-- `m_u² + m_d² + 2 m_u m_d cos Θ = (m_u - m_d)² + 2 m_u m_d (1 + cos Θ) ≥ 0` for `m_u, m_d ≥ 0`. -/
lemma vacuumRadius_sq_nonneg {m_u m_d : ℝ} (hmu : 0 ≤ m_u) (hmd : 0 ≤ m_d) (Theta : ℝ) :
    0 ≤ m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos Theta := by
  have hcos : 0 ≤ 1 + Real.cos Theta := by linarith [Real.neg_one_le_cos Theta]
  have h1 : 0 ≤ (m_u - m_d) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * m_u * m_d * (1 + Real.cos Theta) := by positivity
  linarith

/-- Degeneracy locus of `#EQ-70`: for `m_u > 0, m_d > 0`, `R(Θ) = 0 ↔ m_u = m_d ∧ cos Θ = -1`. -/
theorem vacuumRadius_eq_zero_iff {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d) (Theta : ℝ) :
    vacuumRadius m_u m_d Theta = 0 ↔ m_u = m_d ∧ Real.cos Theta = -1 := by
  unfold vacuumRadius
  rw [Real.sqrt_eq_zero (vacuumRadius_sq_nonneg hmu.le hmd.le Theta)]
  have hrew : m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos Theta =
      (m_u - m_d) ^ 2 + 2 * m_u * m_d * (1 + Real.cos Theta) := by ring
  rw [hrew]
  have hcos : 0 ≤ 1 + Real.cos Theta := by linarith [Real.neg_one_le_cos Theta]
  constructor
  · intro h
    have h1 : (m_u - m_d) ^ 2 = 0 := by nlinarith [sq_nonneg (m_u - m_d), mul_pos hmu hmd]
    have h2 : 2 * m_u * m_d * (1 + Real.cos Theta) = 0 := by linarith
    have heq : m_u = m_d := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hc : Real.cos Theta = -1 := by
      have : 1 + Real.cos Theta = 0 :=
        (mul_eq_zero.mp h2).resolve_left (by positivity)
      linarith
    exact ⟨heq, hc⟩
  · rintro ⟨rfl, hc⟩
    rw [hc]; ring

/-- Exact `c → ∞` hard-constraint (`φ_u + φ_d = ξ`, so `β_u + β_d = Θ := ξ + α_u + α_d`)
global vacuum solution (`Ai:2024cnp#EQ-70`): whenever `f > 0`, `B > 0`, `m_u > 0`, `m_d > 0`, and
`R(Θ) > 0`, the unit-circle point `(c_u, s_u), (c_d, s_d) = ((m_u + m_d cos Θ)/R, m_d sin Θ/R),
((m_d + m_u cos Θ)/R, m_u sin Θ/R)` satisfies the exact printed weighted-sine formula
`m_u s_u = m_d s_d = sin Θ / √(m_u⁻² + m_d⁻² + 2 cos Θ / (m_u m_d))`,
achieves the global lower bound of `W(β_u) = -f² B (m_u cos β_u + m_d cos(Θ - β_u))` with value
`-f² B R(Θ)`, and satisfies `B (m_u c_u + m_d c_d) = B R(Θ)` and
`B (m_u c_u - m_d c_d) = B (m_u² - m_d²) / R(Θ)`. -/
theorem vacuumCHPT_exact {f B m_u m_d Theta : ℝ}
    (hf : 0 < f) (hB : 0 < B) (hmu : 0 < m_u) (hmd : 0 < m_d)
    (hR : 0 < vacuumRadius m_u m_d Theta) :
    let R := vacuumRadius m_u m_d Theta
    let c_u := (m_u + m_d * Real.cos Theta) / R
    let s_u := (m_d * Real.sin Theta) / R
    let c_d := (m_d + m_u * Real.cos Theta) / R
    let s_d := (m_u * Real.sin Theta) / R
    c_u ^ 2 + s_u ^ 2 = 1 ∧
    c_d ^ 2 + s_d ^ 2 = 1 ∧
    m_u * s_u = Real.sin Theta /
      Real.sqrt (m_u⁻¹ ^ 2 + m_d⁻¹ ^ 2 + 2 * Real.cos Theta / (m_u * m_d)) ∧
    m_d * s_d = m_u * s_u ∧
    B * (m_u * c_u + m_d * c_d) = B * R ∧
    B * (m_u * c_u - m_d * c_d) = B * (m_u ^ 2 - m_d ^ 2) / R ∧
    (∀ bu : ℝ, -f ^ 2 * B * R ≤ -f ^ 2 * B * (m_u * Real.cos bu + m_d * Real.cos (Theta - bu))) := by
  intro R c_u s_u c_d s_d
  have hRsq : R ^ 2 = m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos Theta :=
    Real.sq_sqrt (vacuumRadius_sq_nonneg hmu.le hmd.le Theta)
  have htrig : Real.cos Theta ^ 2 + Real.sin Theta ^ 2 = 1 := Real.cos_sq_add_sin_sq Theta
  have hRne : R ≠ 0 := hR.ne'
  have hcu : c_u ^ 2 + s_u ^ 2 = 1 := by
    simp only [c_u, s_u]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hRne)]
    nlinarith [hRsq, htrig]
  have hcd : c_d ^ 2 + s_d ^ 2 = 1 := by
    simp only [c_d, s_d]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hRne)]
    nlinarith [hRsq, htrig]
  have hsqrt_inv :
      Real.sqrt (m_u⁻¹ ^ 2 + m_d⁻¹ ^ 2 + 2 * Real.cos Theta / (m_u * m_d)) = R / (m_u * m_d) := by
    have hrew : m_u⁻¹ ^ 2 + m_d⁻¹ ^ 2 + 2 * Real.cos Theta / (m_u * m_d) =
        (m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos Theta) / (m_u * m_d) ^ 2 := by
      have hmune : m_u ≠ 0 := hmu.ne'
      have hmdne : m_d ≠ 0 := hmd.ne'
      field_simp
      ring
    rw [hrew, Real.sqrt_div (vacuumRadius_sq_nonneg hmu.le hmd.le Theta),
      Real.sqrt_sq (mul_pos hmu hmd).le]
    rfl
  have hsin_eq : m_u * s_u = Real.sin Theta /
      Real.sqrt (m_u⁻¹ ^ 2 + m_d⁻¹ ^ 2 + 2 * Real.cos Theta / (m_u * m_d)) := by
    rw [hsqrt_inv]
    simp only [s_u]
    have hmune : m_u ≠ 0 := hmu.ne'
    have hmdne : m_d ≠ 0 := hmd.ne'
    field_simp
  have hmin : ∀ bu : ℝ,
      -f ^ 2 * B * R ≤ -f ^ 2 * B * (m_u * Real.cos bu + m_d * Real.cos (Theta - bu)) := by
    intro bu
    have hlin : m_u * Real.cos bu + m_d * Real.cos (Theta - bu) =
        R * (c_u * Real.cos bu + s_u * Real.sin bu) := by
      rw [Real.cos_sub]
      simp only [c_u, s_u]
      field_simp
      ring
    have hcs : c_u * Real.cos bu + s_u * Real.sin bu ≤ 1 := by
      have hsq : (c_u * Real.cos bu + s_u * Real.sin bu) ^ 2 ≤ 1 := by
        have h1 : (c_u * Real.cos bu + s_u * Real.sin bu) ^ 2 +
            (c_u * Real.sin bu - s_u * Real.cos bu) ^ 2 =
            (c_u ^ 2 + s_u ^ 2) * (Real.cos bu ^ 2 + Real.sin bu ^ 2) := by ring
        rw [hcu, Real.cos_sq_add_sin_sq, mul_one] at h1
        nlinarith [sq_nonneg (c_u * Real.sin bu - s_u * Real.cos bu)]
      nlinarith
    have hbound : m_u * Real.cos bu + m_d * Real.cos (Theta - bu) ≤ R := by
      rw [hlin]; nlinarith
    have hfB : 0 < f ^ 2 * B := by positivity
    nlinarith
  refine ⟨hcu, hcd, hsin_eq, ?_, ?_, ?_, hmin⟩
  · simp only [s_u, s_d]; ring
  · simp only [c_u, c_d]
    have hnum : m_u * (m_u + m_d * Real.cos Theta) + m_d * (m_d + m_u * Real.cos Theta) = R ^ 2 := by
      linarith [hRsq]
    calc B * (m_u * ((m_u + m_d * Real.cos Theta) / R) +
            m_d * ((m_d + m_u * Real.cos Theta) / R))
        = B * ((m_u * (m_u + m_d * Real.cos Theta) + m_d * (m_d + m_u * Real.cos Theta)) / R) := by
          ring
      _ = B * (R ^ 2 / R) := by rw [hnum]
      _ = B * R := by rw [sq, mul_div_cancel_right₀ R hRne]
  · simp only [c_u, c_d]; field_simp; ring

/-- Quadrant failure of naive `cos β_j* = +√(1 - sin² β_j*)` outside the first quadrant:
whenever `0 < m_u < m_d` and `cos Θ < -m_u / m_d`, the true minimum cosine `c_u` is strictly
negative (`c_u < 0`, so any angle `β_u*` with `cos β_u* = c_u` lies in `(π/2, 3π/2) (mod 2π)`
and `c_u ≠ +√(1 - s_u²)`), and symmetrically for `c_d`
when `0 < m_d < m_u` and `cos Θ < -m_d / m_u`. -/
theorem vacuumCHPT_quadrant_sign_flip {m_u m_d Theta : ℝ}
    (hmu : 0 < m_u) (hmd : 0 < m_d) :
    (m_u < m_d → Real.cos Theta < -(m_u / m_d) →
      (m_u + m_d * Real.cos Theta) / vacuumRadius m_u m_d Theta < 0) ∧
    (m_d < m_u → Real.cos Theta < -(m_d / m_u) →
      (m_d + m_u * Real.cos Theta) / vacuumRadius m_u m_d Theta < 0) := by
  have hcos_ge : 0 ≤ 1 + Real.cos Theta := by linarith [Real.neg_one_le_cos Theta]
  have h2m : 0 ≤ 2 * m_u * m_d * (1 + Real.cos Theta) := by positivity
  constructor
  · intro hlt hcos
    have hR : 0 < vacuumRadius m_u m_d Theta := by
      unfold vacuumRadius
      apply Real.sqrt_pos.mpr
      have hsq : 0 < (m_u - m_d) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne)
      linarith
    apply div_neg_of_neg_of_pos _ hR
    rw [← neg_div] at hcos
    have hmul := (lt_div_iff₀ hmd).mp hcos
    linarith
  · intro hlt hcos
    have hR : 0 < vacuumRadius m_u m_d Theta := by
      unfold vacuumRadius
      apply Real.sqrt_pos.mpr
      have hsq : 0 < (m_u - m_d) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hlt.ne')
      linarith
    apply div_neg_of_neg_of_pos _ hR
    rw [← neg_div] at hcos
    have hmul := (lt_div_iff₀ hmu).mp hcos
    linarith

/-- Degenerate locus `m_u = m_d = m > 0`, `Θ = π` (`cos Θ = -1`) with `f, B, c > 0`:
(1) on the hard constraint `φ_u + φ_d = ξ`, `R(π) = 0` and the quark potential vanishes identically
    for every `β_u` (flat circle; `R(π) = 0` is excluded by `hR` in `vacuumCHPT_exact`, since at
    `m_u = m_d = m > 0, Θ = π` both numerator `sin π = 0` and denominator `R(π) / m² = 0` vanish in
    a non-removable `0/0` jump discontinuity with one-sided limits `±m`, where Lean's totalized
    `0 / 0 = 0` is a junk value);
(2) at `(A, D, K) = (0, 2 B m, 8 c f²)` (corresponding to `(β_u, β_d) = (0, π)` on
    `φ_u + φ_d = ξ`), `λ_- < 0`;
(3) for `4 c f² > B m`, the explicit symmetric Dashen minimum `cos β = B m / (4 c f²)`
    (`β_u = β_d = β`) solves the exact stationarity equations with diagonal strictly
    positive-definite masses `m_π² = B² m² / (2 c f²)` and
    `m_{η'}² = 8 c f² - B² m² / (2 c f²)`. -/
theorem vacuumCHPT_degenerate_and_dashen {f B c m : ℝ}
    (hf : 0 < f) (hB : 0 < B) (hc : 0 < c) (hm : 0 < m) :
    (vacuumRadius m m Real.pi = 0 ∧
      ∀ bu : ℝ, m * Real.cos bu + m * Real.cos (Real.pi - bu) = 0) ∧
    (neutralEigMinus 0 (2 * B * m) (8 * c * f ^ 2) < 0) ∧
    (B * m < 4 * c * f ^ 2 →
      let beta := Real.arccos (B * m / (4 * c * f ^ 2))
      let p : ChiralParams :=
        { f := f, B := B, c := c, m_u := m, m_d := m,
          alpha_u := 0, alpha_d := 0, phi_u := beta, phi_d := beta, xi := Real.pi }
      (∀ v1 v2 v3 vq : ℝ,
        deriv (fun t : ℝ => chiralPotential p (t * v1) (t * v2) (t * v3) (t * vq)) 0 = 0) ∧
      massDiffD p = 0 ∧
      massSumA p = B ^ 2 * m ^ 2 / (2 * c * f ^ 2) ∧
      massSumA p + detMassK p = 8 * c * f ^ 2 - B ^ 2 * m ^ 2 / (2 * c * f ^ 2) ∧
      (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (fullMassMatrix p *ᵥ v))) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (vacuumRadius_eq_zero_iff hm hm Real.pi).mpr ⟨rfl, Real.cos_pi⟩
  · intro bu; rw [Real.cos_pi_sub]; ring
  · unfold neutralEigMinus
    have hD : 0 < (2 * B * m) ^ 2 := by positivity
    have hlt : 8 * c * f ^ 2 / 2 < Real.sqrt ((8 * c * f ^ 2 / 2) ^ 2 + (2 * B * m) ^ 2) := by
      have h1 : Real.sqrt ((8 * c * f ^ 2 / 2) ^ 2) <
          Real.sqrt ((8 * c * f ^ 2 / 2) ^ 2 + (2 * B * m) ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
      rwa [Real.sqrt_sq (by positivity)] at h1
    linarith
  · intro hthresh beta p
    have hden : 0 < 4 * c * f ^ 2 := by positivity
    have harg_pos : 0 < B * m / (4 * c * f ^ 2) := div_pos (mul_pos hB hm) hden
    have harg_lt : B * m / (4 * c * f ^ 2) < 1 := (div_lt_one hden).mpr hthresh
    have hcos_b : Real.cos beta = B * m / (4 * c * f ^ 2) :=
      Real.cos_arccos (by linarith) harg_lt.le
    have hsin_2b : Real.sin (Real.pi - beta - beta) = 2 * Real.sin beta * Real.cos beta := by
      have h1 : Real.pi - beta - beta = Real.pi - 2 * beta := by ring
      rw [h1, Real.sin_pi_sub, Real.sin_two_mul]
    have hcos_2b : Real.cos (Real.pi - beta - beta) = 1 - 2 * Real.cos beta ^ 2 := by
      have h1 : Real.pi - beta - beta = Real.pi - 2 * beta := by ring
      rw [h1, Real.cos_pi_sub, Real.cos_two_mul]
      ring
    have hstat : ∀ v1 v2 v3 vq : ℝ,
        deriv (fun t : ℝ => chiralPotential p (t * v1) (t * v2) (t * v3) (t * vq)) 0 = 0 := by
      rw [chiralPotential_stationary_iff p hf.ne']
      refine ⟨rfl, ?_⟩
      simp only [p, zero_add]
      rw [hsin_2b, hcos_b]
      field_simp [hden.ne']
      ring
    have hD : massDiffD p = 0 := by
      simp [massDiffD, massCurvU, massCurvD, p]
    have hA : massSumA p = B ^ 2 * m ^ 2 / (2 * c * f ^ 2) := by
      simp only [massSumA, massCurvU, massCurvD, p, zero_add, hcos_b]
      field_simp [hc.ne', hf.ne']; ring
    have hAK : massSumA p + detMassK p = 8 * c * f ^ 2 - B ^ 2 * m ^ 2 / (2 * c * f ^ 2) := by
      rw [hA]
      simp only [detMassK, p, hcos_2b, hcos_b]
      field_simp [hc.ne', hf.ne']; ring
    have hpos : ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (fullMassMatrix p *ᵥ v) := by
      rw [fullMassMatrix_posDef_iff p]
      have hA_pos : 0 < massSumA p := by rw [hA]; positivity
      have hdet_eq : 4 * massCurvU p * massCurvD p + massSumA p * detMassK p =
          massSumA p * (massSumA p + detMassK p) - massDiffD p ^ 2 := by
        unfold massSumA massDiffD; ring
      refine ⟨hA_pos, ?_⟩
      rw [hdet_eq, hD, sq, mul_zero, sub_zero, hAK]
      apply mul_pos hA_pos
      have hsq : B ^ 2 * m ^ 2 < 16 * c ^ 2 * f ^ 4 := by
        have h1 : (B * m) ^ 2 < (4 * c * f ^ 2) ^ 2 :=
          sq_lt_sq' (by nlinarith [mul_pos hB hm, hden]) hthresh
        nlinarith
      rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 2 * c * f ^ 2)]
      nlinarith
    exact ⟨hstat, hD, hA, hAK, hpos⟩

/-- Exact `π⁰`-`η'` flavour mixing criterion (`Ai:2024cnp#CLAIM-104`):
(1) off-diagonal mixing vanishes iff `B_0 m_u cos(α_u + φ_u) = B_0 m_d cos(α_d + φ_d)`;
(2) an orthogonal rotation `R(θ) = [[cos θ, sin θ], [-sin θ, cos θ]]` removes the off-diagonal
    entry of `neutralMassMatrix A D K` iff `K sin(2θ) = 2 D cos(2θ)` (i.e., `tan(2θ) = 2 D / K`
    whenever `K ≠ 0` and `cos(2θ) ≠ 0`). -/
theorem neutral_mixing_criterion (p : ChiralParams) (A D K theta : ℝ) :
    (massDiffD p = 0 ↔ massCurvU p = massCurvD p) ∧
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos theta,  Real.sin theta;
                                          -Real.sin theta, Real.cos theta]
    ((Rᵀ * neutralMassMatrix A D K * R) 0 1 = 0 ↔
      K * Real.sin (2 * theta) = 2 * D * Real.cos (2 * theta)) := by
  refine ⟨sub_eq_zero, ?_⟩
  intro R
  have hentry : (Rᵀ * neutralMassMatrix A D K * R) 0 1 =
      (2 * D * Real.cos (2 * theta) - K * Real.sin (2 * theta)) / 2 := by
    simp only [R, neutralMassMatrix, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sin_two_mul, Real.cos_two_mul']
    ring
  rw [hentry]
  constructor <;> intro h <;> linarith

/-! ============================================================================
## Section 2: Mass Dimensions and Coupling Hierarchy (`#LIMIT-37`, `#EQ-60`)
============================================================================ -/

/-- Integer mass-dimension assignment for every symbol in `eq:LC` (`cpconservation.tex` L759):
`[L] = 4`, `[∂_μ] = 1`, `[U] = 0`, `[f_π] = 1`, `[m_q] = 1`, plus term-homogeneity of the
kinetic, quark-mass, and determinant terms. -/
structure ChiralDimAssignment where
  d_L : ℤ
  d_deriv : ℤ
  d_U : ℤ
  d_f : ℤ
  d_m : ℤ
  d_B : ℤ
  d_lam : ℤ
  h_L : d_L = 4
  h_deriv : d_deriv = 1
  h_U : d_U = 0
  h_f : d_f = 1
  h_m : d_m = 1
  h_kin : 2 * d_f + 2 * d_deriv + 2 * d_U = d_L
  h_mass : 2 * d_f + d_B + d_m + d_U = d_L
  h_det : d_lam + 4 * d_f + 2 * d_U = d_L

/-- Canonical mass-dimension assignment realizing `eq:LC`. -/
def canonicalChiralDim : ChiralDimAssignment where
  d_L := 4
  d_deriv := 1
  d_U := 0
  d_f := 1
  d_m := 1
  d_B := 1
  d_lam := 0
  h_L := rfl
  h_deriv := rfl
  h_U := rfl
  h_f := rfl
  h_m := rfl
  h_kin := rfl
  h_mass := rfl
  h_det := rfl

/-- Uniqueness of mass dimensions from `eq:LC`: `[B_0] = 1` and `[|λ|] = 0` (dimensionless). -/
theorem chiralDim_unique (D : ChiralDimAssignment) :
    D.d_B = 1 ∧ D.d_lam = 0 := by
  constructor <;> linarith [D.h_L, D.h_U, D.h_f, D.h_m, D.h_mass, D.h_det]

/-- Dimensional inconsistency of the printed hierarchy `|λ| ≫ B_0 m_d / f_π⁴` at
`cpconservation.tex` L858 (`Ai:2024cnp#LIMIT-37`) and L862 (`#CLAIM-104`), and dimensional
consistency of the corrected dimensionless ratio `|λ| ≫ B_0 m_d / f_π²` (i.e., `|λ| f_π² ≫ B_0 m_d`):
- `[|λ|] = 0 ≠ -2 = [B_0 m_d / f_π⁴]`,
- `[|λ|] = 0 = [B_0 m_d / f_π²]`,
- `[|λ| f_π²] = 2 = [B_0 m_d]`. -/
theorem hierarchy_dimensional_consistency (D : ChiralDimAssignment) :
    D.d_lam = 0 ∧
    D.d_B + D.d_m - 4 * D.d_f = -2 ∧
    D.d_lam ≠ D.d_B + D.d_m - 4 * D.d_f ∧
    D.d_B + D.d_m - 2 * D.d_f = D.d_lam ∧
    D.d_lam + 2 * D.d_f = D.d_B + D.d_m ∧
    D.d_lam + 2 * D.d_f = 2 := by
  rcases chiralDim_unique D with ⟨hB, hlam⟩
  refine ⟨hlam, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [D.h_f, D.h_m]

/-- For `f ≠ 0` and `c ≥ 0`, exact dimensionless ratios governing determinant dominance over the
quark-mass term in:
(1) (for `A ≠ 0`) the static condensate potential `|V_c^(0)| / |V_M^(0)| = 2 c f² |cos γ| / |A|`,
(2) (for `A ≠ 0`) the `η'` squared-mass entry `|K| / |A| = 8 c f² |cos γ| / |A|`, and
(3) (for `D ≠ 0`) `π⁰`-`η'` mixing suppression `|K| / (2 |D|) = 4 c f² |cos γ| / |D|`.
Here `V_M^(0) = -f² A` and `V_c^(0) = -2 c f⁴ cos γ`. -/
theorem determinant_dominance_ratios (p : ChiralParams) (hf : p.f ≠ 0) (hc : 0 ≤ p.c) :
    let V_M0 := -(p.f ^ 2) * massSumA p
    let V_c0 := -2 * p.c * p.f ^ 4 * Real.cos (p.xi - p.phi_u - p.phi_d)
    (massSumA p ≠ 0 →
      |V_c0| / |V_M0| =
        2 * p.c * p.f ^ 2 * |Real.cos (p.xi - p.phi_u - p.phi_d)| / |massSumA p| ∧
      |detMassK p| / |massSumA p| =
        8 * p.c * p.f ^ 2 * |Real.cos (p.xi - p.phi_u - p.phi_d)| / |massSumA p|) ∧
    (massDiffD p ≠ 0 →
      |detMassK p| / (2 * |massDiffD p|) =
        4 * p.c * p.f ^ 2 * |Real.cos (p.xi - p.phi_u - p.phi_d)| / |massDiffD p|) := by
  intro V_M0 V_c0
  have hf2 : 0 < p.f ^ 2 := sq_pos_of_ne_zero hf
  have hKabs : |detMassK p| = 8 * p.c * p.f ^ 2 * |Real.cos (p.xi - p.phi_u - p.phi_d)| := by
    unfold detMassK
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * p.c * p.f ^ 2)]
  refine ⟨?_, ?_⟩
  · intro hA
    have hVM : |V_M0| = p.f ^ 2 * |massSumA p| := by
      simp only [V_M0, neg_mul, abs_neg, abs_mul, abs_of_pos hf2]
    have hVc : |V_c0| = 2 * p.c * p.f ^ 4 * |Real.cos (p.xi - p.phi_u - p.phi_d)| := by
      simp only [V_c0, neg_mul, abs_neg]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * p.c * p.f ^ 4)]
    constructor
    · rw [hVc, hVM]
      have hAabs : |massSumA p| ≠ 0 := abs_ne_zero.mpr hA
      field_simp [hf2.ne', hAabs]
    · rw [hKabs]
  · intro hD
    rw [hKabs]
    have hDabs : |massDiffD p| ≠ 0 := abs_ne_zero.mpr hD
    field_simp [hDabs]
    ring

/-! ============================================================================
## Section 3: Distributional Solvability of the Three-Form Correlator PDE
============================================================================ -/

/-- Smooth compactly supported real test functions `C_c^∞(ℝ^d)`. -/
structure TestFun (d : ℕ) where
  toFun : (Fin d → ℝ) → ℝ
  smooth : ContDiff ℝ ∞ toFun
  compact : HasCompactSupport toFun

@[ext]
lemma TestFun.ext {d : ℕ} {f g : TestFun d} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [TestFun.mk.injEq]; exact funext h

instance {d : ℕ} : Zero (TestFun d) where
  zero := ⟨0, contDiff_const, HasCompactSupport.zero⟩

instance {d : ℕ} : Add (TestFun d) where
  add f g := ⟨f.toFun + g.toFun, f.smooth.add g.smooth, f.compact.add g.compact⟩

instance {d : ℕ} : Neg (TestFun d) where
  neg f := ⟨-f.toFun, f.smooth.neg, f.compact.neg⟩

instance {d : ℕ} : Sub (TestFun d) where
  sub f g := ⟨f.toFun - g.toFun, f.smooth.sub g.smooth, f.compact.sub g.compact⟩

instance {d : ℕ} : SMul ℝ (TestFun d) where
  smul c f := ⟨c • f.toFun, contDiff_const.smul f.smooth, f.compact.smul_left⟩

instance {d : ℕ} : AddCommGroup (TestFun d) where
  add_assoc a b c := TestFun.ext fun x => add_assoc (a.toFun x) (b.toFun x) (c.toFun x)
  zero_add a := TestFun.ext fun x => zero_add (a.toFun x)
  add_zero a := TestFun.ext fun x => add_zero (a.toFun x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := TestFun.ext fun x => neg_add_cancel (a.toFun x)
  add_comm a b := TestFun.ext fun x => add_comm (a.toFun x) (b.toFun x)
  sub_eq_add_neg a b := TestFun.ext fun x => sub_eq_add_neg (a.toFun x) (b.toFun x)

instance {d : ℕ} : Module ℝ (TestFun d) where
  one_smul a := TestFun.ext fun x => one_smul ℝ (a.toFun x)
  mul_smul r s a := TestFun.ext fun x => mul_smul r s (a.toFun x)
  smul_zero r := TestFun.ext fun _ => smul_zero r
  smul_add r a b := TestFun.ext fun x => smul_add r (a.toFun x) (b.toFun x)
  add_smul r s a := TestFun.ext fun x => add_smul r s (a.toFun x)
  zero_smul a := TestFun.ext fun x => zero_smul ℝ (a.toFun x)

/-- Coordinate partial derivative `∂_i φ` of a smooth compactly supported test function. -/
def TestFun.partialDeriv {d : ℕ} (i : Fin d) (φ : TestFun d) : TestFun d where
  toFun := fun x => fderiv ℝ φ.toFun x (Pi.single i (1 : ℝ) : Fin d → ℝ)
  smooth := by
    let e : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin d → ℝ)
    exact e.contDiff.comp (φ.smooth.fderiv_right (m := ∞) (by simp))
  compact := by
    let e : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ) : Fin d → ℝ)
    exact (φ.compact.fderiv ℝ).comp_left (map_zero e)

lemma TestFun.partialDeriv_add {d : ℕ} (i : Fin d) (f g : TestFun d) :
    (f + g).partialDeriv i = f.partialDeriv i + g.partialDeriv i := by
  ext x
  show fderiv ℝ (f.toFun + g.toFun) x (Pi.single i 1) =
    fderiv ℝ f.toFun x (Pi.single i 1) + fderiv ℝ g.toFun x (Pi.single i 1)
  rw [fderiv_add (f.smooth.differentiable (by simp) x) (g.smooth.differentiable (by simp) x)]
  rfl

lemma TestFun.partialDeriv_smul {d : ℕ} (i : Fin d) (c : ℝ) (f : TestFun d) :
    (c • f).partialDeriv i = c • f.partialDeriv i := by
  ext x
  show fderiv ℝ (c • f.toFun) x (Pi.single i 1) = c * fderiv ℝ f.toFun x (Pi.single i 1)
  rw [fderiv_const_smul (f.smooth.differentiable (by simp) x)]
  rfl

/-- Schwarz symmetry of coordinate partial derivatives on `TestFun d`:
`∂_j (∂_i φ) = ∂_i (∂_j φ)`. -/
theorem TestFun.partialDeriv_comm {d : ℕ} (i j : Fin d) (φ : TestFun d) :
    (φ.partialDeriv i).partialDeriv j = (φ.partialDeriv j).partialDeriv i := by
  ext x
  have hstep : ∀ a b : Fin d,
      ((φ.partialDeriv a).partialDeriv b).toFun x =
        fderiv ℝ (fderiv ℝ φ.toFun) x (Pi.single b 1) (Pi.single a 1) := by
    intro a b
    have hfd_smooth : ContDiff ℝ ∞ (fderiv ℝ φ.toFun) :=
      φ.smooth.fderiv_right (m := ∞) (by simp)
    have hd : DifferentiableAt ℝ (fderiv ℝ φ.toFun) x :=
      hfd_smooth.differentiable (by simp) x
    let e : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ) : Fin d → ℝ)
    have hf : HasFDerivAt (fun y => fderiv ℝ φ.toFun y (Pi.single a (1 : ℝ) : Fin d → ℝ))
        (e.comp (fderiv ℝ (fderiv ℝ φ.toFun) x)) x :=
      e.hasFDerivAt.comp x hd.hasFDerivAt
    change fderiv ℝ (fun y => fderiv ℝ φ.toFun y (Pi.single a (1 : ℝ) : Fin d → ℝ)) x
      (Pi.single b (1 : ℝ) : Fin d → ℝ) = _
    rw [hf.fderiv]
    rfl
  rw [hstep i j, hstep j i]
  exact (φ.smooth.contDiffAt.isSymmSndFDerivAt (by simp)) (Pi.single j 1) (Pi.single i 1)

/-- Linear functionals on `C_c^∞(ℝ^d)` (algebraic distributions; all continuity-free obstructions
apply a fortiori to Schwartz distributions `𝒟'(ℝ^d)`). -/
abbrev Dist (d : ℕ) := TestFun d →ₗ[ℝ] ℝ

/-- Distributional partial derivative `⟨∂_i T, φ⟩ = -⟨T, ∂_i φ⟩`. -/
def dDeriv {d : ℕ} (i : Fin d) (T : Dist d) : Dist d where
  toFun φ := -T (φ.partialDeriv i)
  map_add' f g := by rw [TestFun.partialDeriv_add, map_add, neg_add]
  map_smul' c f := by
    simp only [TestFun.partialDeriv_smul, map_smul, RingHom.id_apply, smul_eq_mul, mul_neg]

/-- Dirac delta distribution `⟨δ^(d), φ⟩ = φ(0)`. -/
def diracDelta (d : ℕ) : Dist d where
  toFun φ := φ.toFun 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dDeriv_zero {d : ℕ} (i : Fin d) : dDeriv i (0 : Dist d) = 0 := by
  ext φ; simp [dDeriv]

lemma dDeriv_smul {d : ℕ} (i : Fin d) (c : ℝ) (T : Dist d) :
    dDeriv i (c • T) = c • dDeriv i T := by
  ext φ; simp [dDeriv]

/-- Commutativity of distributional partial derivatives `∂_i ∂_j T = ∂_j ∂_i T`. -/
theorem dDeriv_comm {d : ℕ} (i j : Fin d) (T : Dist d) :
    dDeriv i (dDeriv j T) = dDeriv j (dDeriv i T) := by
  ext φ
  simp only [dDeriv, LinearMap.coe_mk, AddHom.coe_mk, neg_neg]
  rw [TestFun.partialDeriv_comm]

/-- Non-vanishing of `∂_i δ^(d)` in every dimension `d ≥ 1`, witnessed by the explicit
`ContDiffBump`-based test function `φ(x) = x_i * bump(x)` with `∂_i φ(0) = 1`. -/
theorem dDeriv_diracDelta_ne_zero {d : ℕ} (i : Fin d) :
    dDeriv i (diracDelta d) ≠ 0 := by
  intro hzero
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : TestFun d :=
    { toFun := fun x => x i * b x
      smooth := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff.mul b.contDiff
      compact := b.hasCompactSupport.mul_left }
  have hev : φ.toFun =ᶠ[𝓝 (0 : Fin d → ℝ)] (fun x => x i) := by
    filter_upwards [b.eventuallyEq_one] with x hx
    simp only [φ, hx, Pi.one_apply, mul_one]
  have hderiv : fderiv ℝ φ.toFun 0 =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i := by
    rw [hev.fderiv_eq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.fderiv
  have heval : dDeriv i (diracDelta d) φ = -1 := by
    simp only [dDeriv, diracDelta, TestFun.partialDeriv, LinearMap.coe_mk, AddHom.coe_mk,
      hderiv, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
  have h0 : dDeriv i (diracDelta d) φ = 0 := by rw [hzero]; rfl
  linarith

/-- Non-existence of distributional solutions to `∂_μ ∂_ν G_{νρ} = C δ_{μρ} δ^(d)` in every
dimension `d ≥ 2` whenever `C ≠ 0` (curl / Schwarz obstruction):
defining `h_ρ = ∑_ν ∂_ν G_{νρ}`, for distinct `α ≠ β` we have `∂_α h_α = C δ^(d)` and
`∂_β h_α = 0`, whence `C ∂_β δ^(d) = ∂_β ∂_α h_α = ∂_α ∂_β h_α = 0`, contradicting
`∂_β δ^(d) ≠ 0`. -/
theorem no_distributional_solution_ge_two {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : C ≠ 0) :
    ¬ ∃ G : Fin d → Fin d → Dist d,
        ∀ μ ρ : Fin d,
          dDeriv μ (∑ ν : Fin d, dDeriv ν (G ν ρ)) =
            C • (if μ = ρ then diracDelta d else 0) := by
  rintro ⟨G, hG⟩
  let α : Fin d := ⟨0, by omega⟩
  let β : Fin d := ⟨1, by omega⟩
  have hne : β ≠ α := by
    intro h
    have : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  let h : Dist d := ∑ ν : Fin d, dDeriv ν (G ν α)
  have h1 : dDeriv α h = C • diracDelta d := by simpa [h] using hG α α
  have h2 : dDeriv β h = 0 := by simpa [h, hne] using hG β α
  have hzero : C • dDeriv β (diracDelta d) = 0 := by
    calc
      C • dDeriv β (diracDelta d) = dDeriv β (C • diracDelta d) := (dDeriv_smul β C _).symm
      _ = dDeriv β (dDeriv α h) := by rw [h1]
      _ = dDeriv α (dDeriv β h) := dDeriv_comm β α h
      _ = dDeriv α 0 := by rw [h2]
      _ = 0 := dDeriv_zero α
  have hdd : dDeriv β (diracDelta d) = 0 := (smul_eq_zero.mp hzero).resolve_left hC
  exact dDeriv_diracDelta_ne_zero β hdd

/-- Direct refutation of the printed four-dimensional correlator equation `Ai:2024cnp#EQ-92`
(`eq:100`, `cpconservation.tex` L1065): `∂_μ ∂_ν G_{νρ} = -δ_{μρ} δ⁴` admits no distributional
solution. -/
theorem no_distributional_solution_printed_eq92 :
    ¬ ∃ G : Fin 4 → Fin 4 → Dist 4,
        ∀ μ ρ : Fin 4,
          dDeriv μ (∑ ν : Fin 4, dDeriv ν (G ν ρ)) =
            (-1 : ℝ) • (if μ = ρ then diracDelta 4 else 0) :=
  no_distributional_solution_ge_two (d := 4) (by norm_num) (by norm_num)

/-- Existence of distributional solutions in dimension `d = 1`:
proves `∃ G` satisfying `∂₀² G₀₀ = C δ¹` for every `C ∈ ℝ`, witnessed in the proof by the
continuous/locally integrable family `T_g(φ) = ∫ ((C / 2) |t| + a t + b) φ(t) dt` for arbitrary
`a, b ∈ ℝ`. -/
theorem distributional_solution_dim_one (C a b : ℝ) :
    ∃ G : Fin 1 → Fin 1 → Dist 1,
      ∀ μ ρ : Fin 1,
        dDeriv μ (∑ ν : Fin 1, dDeriv ν (G ν ρ)) =
          C • (if μ = ρ then diracDelta 1 else 0) := by
  let g : ℝ → ℝ := fun t => (C / 2) * |t| + a * t + b
  have hg_cont : Continuous g :=
    ((continuous_const.mul continuous_abs).add (continuous_const.mul continuous_id)).add
      continuous_const
  let e1 : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have he1_symm : ∀ t : ℝ, e1.symm t = fun _ => t := fun _ => rfl
  have h_int : ∀ φ : TestFun 1, Integrable (fun t : ℝ => g t * φ.toFun (e1.symm t)) := by
    intro φ
    have hcomp : HasCompactSupport (fun t : ℝ => φ.toFun (e1.symm t)) :=
      φ.compact.comp_homeomorph e1.symm
    exact (hg_cont.mul (φ.smooth.continuous.comp e1.symm.continuous)).integrable_of_hasCompactSupport
      hcomp.mul_left
  let T : Dist 1 :=
    { toFun := fun φ => ∫ t : ℝ, g t * φ.toFun (e1.symm t)
      map_add' := fun φ₁ φ₂ => by
        have hrew : (fun t : ℝ => g t * (φ₁ + φ₂).toFun (e1.symm t)) =
            fun t => g t * φ₁.toFun (e1.symm t) + g t * φ₂.toFun (e1.symm t) := by
          funext t; change g t * (φ₁.toFun _ + φ₂.toFun _) = _; ring
        rw [hrew, integral_add (h_int φ₁) (h_int φ₂)]
      map_smul' := fun r φ => by
        change ∫ t : ℝ, g t * (r * φ.toFun (e1.symm t)) = r * ∫ t : ℝ, g t * φ.toFun (e1.symm t)
        have hrew : (fun t : ℝ => g t * (r * φ.toFun (e1.symm t))) =
            fun t => r * (g t * φ.toFun (e1.symm t)) := by
          funext t; ring
        rw [hrew, integral_const_mul] }
  refine ⟨fun _ _ => T, fun μ ρ => ?_⟩
  have hμ : μ = 0 := Subsingleton.elim μ 0
  have hρ : ρ = 0 := Subsingleton.elim ρ 0
  subst hμ; subst hρ
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ite_true]
  ext φ
  simp only [dDeriv, diracDelta, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    smul_eq_mul, neg_neg]
  let ψ : ℝ → ℝ := φ.toFun ∘ e1.symm
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    have hlin : ContDiff ℝ ∞ (fun t : ℝ => e1.symm t) :=
      contDiff_pi.mpr fun _ => contDiff_id
    exact φ.smooth.comp hlin
  have hsingle1 : (fun _ : Fin 1 => (1 : ℝ)) = Pi.single (0 : Fin 1) (1 : ℝ) := by
    funext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; simp
  have hlin_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => e1.symm s) (Pi.single (0 : Fin 1) (1 : ℝ)) t := by
    intro t
    rw [← hsingle1]
    exact hasDerivAt_pi.mpr fun _ => hasDerivAt_id t
  have hψ_d1 : ∀ t : ℝ, (φ.partialDeriv 0).toFun (e1.symm t) = deriv ψ t := by
    intro t
    have hcomp := (φ.smooth.differentiable (by simp) (e1.symm t)).hasFDerivAt.comp_hasDerivAt t
      (hlin_deriv t)
    exact hcomp.deriv.symm
  have hψ_d2 : ∀ t : ℝ,
      ((φ.partialDeriv 0).partialDeriv 0).toFun (e1.symm t) = deriv (deriv ψ) t := by
    intro t
    have hcomp :=
      ((φ.partialDeriv 0).smooth.differentiable (by simp) (e1.symm t)).hasFDerivAt.comp_hasDerivAt
        t (hlin_deriv t)
    have hfun : (φ.partialDeriv 0).toFun ∘ e1.symm = deriv ψ := funext hψ_d1
    rw [hfun] at hcomp
    exact hcomp.deriv.symm
  have hψ_comp : HasCompactSupport ψ := φ.compact.comp_homeomorph e1.symm
  obtain ⟨R0, hR0⟩ := hψ_comp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R0 0 + 1
  have hR_pos : 0 < R := by positivity
  have hψ_zero_out : ∀ t : ℝ, R ≤ |t| → ψ t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ tsupport ψ := subset_tsupport ψ hne
    have hle : |t| ≤ R0 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR0 hmem
    have : R0 < R := by simp only [R]; linarith [le_max_left R0 0]
    linarith
  have hψ'_zero_out : ∀ t : ℝ, R ≤ |t| → deriv ψ t = 0 := by
    intro t ht
    have hopen : ∀ᶠ s in 𝓝 t, ψ s = 0 := by
      have hgt : R0 < |t| := by
        have : R0 < R := by simp only [R]; linarith [le_max_left R0 0]
        linarith
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
      have hs' : R0 < |s| := hs
      by_contra hne
      have hle : |s| ≤ R0 := by
        simpa [Metric.mem_closedBall, Real.dist_eq] using hR0 (subset_tsupport ψ hne)
      linarith
    have hd : HasDerivAt ψ 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hopen
    exact hd.deriv
  have hψ''_zero_out : ∀ t : ℝ, R ≤ |t| → deriv (deriv ψ) t = 0 := by
    intro t ht
    have hopen : ∀ᶠ s in 𝓝 t, deriv ψ s = 0 := by
      have hgt : max R0 0 + (1 / 2 : ℝ) < |t| := by simp only [R] at ht; linarith
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with s hs
      have hs_gt : max R0 0 + (1 / 2 : ℝ) < |s| := hs
      have hopen2 : ∀ᶠ u in 𝓝 s, ψ u = 0 := by
        have hs' : R0 < |s| := by linarith [le_max_left R0 0]
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs'] with u hu
        have hu' : R0 < |u| := hu
        by_contra hne
        have hle : |u| ≤ R0 := by
          simpa [Metric.mem_closedBall, Real.dist_eq] using hR0 (subset_tsupport ψ hne)
        linarith
      exact ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hopen2).deriv
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hopen).deriv
  have hT_eq : T ((φ.partialDeriv 0).partialDeriv 0) = ∫ t : ℝ, g t * deriv (deriv ψ) t := by
    change ∫ t : ℝ, g t * ((φ.partialDeriv 0).partialDeriv 0).toFun (e1.symm t) = _
    congr 1; funext t; rw [hψ_d2]
  rw [hT_eq]
  have hsupp_Icc : ∫ t : ℝ, g t * deriv (deriv ψ) t =
      ∫ t in (-R)..R, g t * deriv (deriv ψ) t := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
    symm
    rw [← integral_indicator measurableSet_Ioc]
    congr 1
    funext t
    by_cases ht : t ∈ Set.Ioc (-R) R
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt
      · have : R ≤ |t| := by rw [abs_of_nonpos (by linarith)]; linarith
        rw [hψ''_zero_out t this, mul_zero]
      · have : R ≤ |t| := by rw [abs_of_nonneg (by linarith)]; linarith
        rw [hψ''_zero_out t this, mul_zero]
  rw [hsupp_Icc]
  have hψ'_smooth : ContDiff ℝ ∞ (deriv ψ) := by
    have heq : deriv ψ = (φ.partialDeriv 0).toFun ∘ e1.symm := (funext hψ_d1).symm
    rw [heq]
    exact (φ.partialDeriv 0).smooth.comp (contDiff_pi.mpr fun _ => contDiff_id)
  have hψ_d1_cont : Continuous (deriv ψ) :=
    hψ_smooth.continuous_deriv (by simp)
  have hψ_d2_cont : Continuous (deriv (deriv ψ)) :=
    hψ'_smooth.continuous_deriv (by simp)
  have h_split : ∫ t in (-R)..R, g t * deriv (deriv ψ) t =
      (∫ t in (-R)..0, g t * deriv (deriv ψ) t) + (∫ t in (0 : ℝ)..R, g t * deriv (deriv ψ) t) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mul hψ_d2_cont).intervalIntegrable (-R) 0)
      ((hg_cont.mul hψ_d2_cont).intervalIntegrable 0 R)).symm
  rw [h_split]
  have h_left_eq : ∫ t in (-R)..0, g t * deriv (deriv ψ) t =
      ∫ t in (-R)..0, ((-(C / 2) + a) * t + b) * deriv (deriv ψ) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : -R ≤ 0)] at ht
    simp only [g, abs_of_nonpos ht.2]
    ring
  have h_right_eq : ∫ t in (0 : ℝ)..R, g t * deriv (deriv ψ) t =
      ∫ t in (0 : ℝ)..R, ((C / 2 + a) * t + b) * deriv (deriv ψ) t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hR_pos.le] at ht
    simp only [g, abs_of_nonneg ht.1]
    ring
  rw [h_left_eq, h_right_eq]
  have h_ibp : ∀ (k : ℝ) (u v : ℝ),
      ∫ t in u..v, (k * t + b) * deriv (deriv ψ) t =
        ((k * v + b) * deriv ψ v - k * ψ v) - ((k * u + b) * deriv ψ u - k * ψ u) := by
    intro k u v
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      have hd_lin : HasDerivAt (fun s => k * s + b) k t := by
        simpa using ((hasDerivAt_id t).const_mul k).add_const b
      have hd_ψ : HasDerivAt ψ (deriv ψ t) t :=
        (hψ_smooth.differentiable (by simp) t).hasDerivAt
      have hd_ψ' : HasDerivAt (deriv ψ) (deriv (deriv ψ) t) t :=
        (hψ'_smooth.differentiable (by simp) t).hasDerivAt
      have hsub := (hd_lin.fun_mul hd_ψ').fun_sub (hd_ψ.const_mul k)
      exact hsub.congr_deriv (by ring)
    · exact (((continuous_const.mul continuous_id).add continuous_const).mul
        hψ_d2_cont).intervalIntegrable u v
  rw [h_ibp (-(C / 2) + a) (-R) 0, h_ibp (C / 2 + a) 0 R]
  have hψ_negR : ψ (-R) = 0 := hψ_zero_out (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  have hψ'_negR : deriv ψ (-R) = 0 := hψ'_zero_out (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  have hψ_R : ψ R = 0 := hψ_zero_out R (by rw [abs_of_pos hR_pos])
  have hψ'_R : deriv ψ R = 0 := hψ'_zero_out R (by rw [abs_of_pos hR_pos])
  rw [hψ_negR, hψ'_negR, hψ_R, hψ'_R]
  have hψ0 : ψ 0 = φ.toFun 0 := by
    change φ.toFun (fun _ => 0) = φ.toFun 0
    congr 1
  rw [hψ0]
  ring

/-- Formal contraction contradiction in `d ≥ 2` for `∂_μ^x ∂_ν^x G_{νρ}(x - y) = C δ_{μρ} δ^(d)`
(`C ≠ 0`): contracting `μ = ρ` gives coefficient `-C * d` whereas applying `∂_ρ^y` gives `-C`,
which disagree for every `d ≥ 2`. -/
theorem formal_contraction_contradiction {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : C ≠ 0) :
    -C * (d : ℝ) ≠ -C := by
  intro heq
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h0 : (-C) * ((d : ℝ) - 1) = 0 := by linarith
  exact (mul_ne_zero (neg_ne_zero.mpr hC) hd1) h0

/-! ============================================================================
## Section 4: Finite-Dimensional Regularized Gaussian Correlator and Rescaling
============================================================================ -/

/-- Integrability of `x ↦ x * exp(-b x²)` for `b > 0`. -/
lemma integrable_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) := by
  have hdom : Integrable (fun x : ℝ => (1 + 2 / b) * Real.exp (-(b / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hb)).const_mul _
  refine hdom.mono' ((continuous_id.mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_le : (b / 2) * x ^ 2 ≤ Real.exp ((b / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((b / 2) * x ^ 2)]
  have hx_le : |x| ≤ 1 + x ^ 2 := by
    have h1 : 0 ≤ (|x| - 1 / 2) ^ 2 := sq_nonneg _
    have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  have hx2_le : x ^ 2 * Real.exp (-b * x ^ 2) ≤ (2 / b) * Real.exp (-(b / 2) * x ^ 2) := by
    have h1 : Real.exp (-b * x ^ 2) =
        Real.exp (-(b / 2) * x ^ 2) * Real.exp (-((b / 2) * x ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h1, Real.exp_neg]
    have hmul : (b / 2) * x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹ ≤ 1 := by
      rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      exact hexp_le
    have hdiv : x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹ ≤ 2 / b := by
      have : (2 / b) * ((b / 2) * x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹) ≤ (2 / b) * 1 :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      have hlhs : (2 / b) * ((b / 2) * x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹) =
          x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹ := by
        field_simp [hb.ne']
      linarith
    have hpos : 0 < Real.exp (-(b / 2) * x ^ 2) := Real.exp_pos _
    nlinarith
  have h1_le : Real.exp (-b * x ^ 2) ≤ Real.exp (-(b / 2) * x ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg x]
  nlinarith [Real.exp_pos (-b * x ^ 2)]

/-- Integrability of `x ↦ x² * exp(-b x²)` for `b > 0`. -/
lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
  have hdom : Integrable (fun x : ℝ => (2 / b) * Real.exp (-(b / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hb)).const_mul _
  refine hdom.mono' (((continuous_pow 2).mul (Real.continuous_exp.comp
    (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
  have hexp_le : (b / 2) * x ^ 2 ≤ Real.exp ((b / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((b / 2) * x ^ 2)]
  have h1 : Real.exp (-b * x ^ 2) =
      Real.exp (-(b / 2) * x ^ 2) * Real.exp (-((b / 2) * x ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, Real.exp_neg]
  have hmul : (b / 2) * x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact hexp_le
  have hdiv : x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹ ≤ 2 / b := by
    have : (2 / b) * ((b / 2) * x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹) ≤ (2 / b) * 1 :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    have hlhs : (2 / b) * ((b / 2) * x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹) =
        x ^ 2 * (Real.exp ((b / 2) * x ^ 2))⁻¹ := by
      field_simp [hb.ne']
    linarith
  have hpos : 0 < Real.exp (-(b / 2) * x ^ 2) := Real.exp_pos _
  nlinarith

/-- Odd reflection identity `∫ x exp(-b x²) dx = 0` for all `b : ℝ` (a genuine integrable
Gaussian first moment for `b > 0` via `integrable_mul_exp_neg_mul_sq`, and Lean's non-integrable
Bochner default `0` for `b ≤ 0`). -/
theorem integral_mul_exp_neg_mul_sq_zero (b : ℝ) :
    ∫ x : ℝ, x * Real.exp (-b * x ^ 2) = 0 := by
  have hme : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hneg : ∫ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) =
      ∫ x : ℝ, x * Real.exp (-b * x ^ 2) := by
    have h1 := hme.integral_map (μ := (volume : Measure ℝ))
      (fun x : ℝ => x * Real.exp (-b * x ^ 2))
    rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at h1
    exact h1.symm
  have hrew : (fun x : ℝ => (-x) * Real.exp (-b * (-x) ^ 2)) =
      fun x => -(x * Real.exp (-b * x ^ 2)) := by
    funext x; rw [neg_sq]; ring
  rw [hrew, integral_neg] at hneg
  linarith

/-- Exact 1D Gaussian second moment: for `b > 0`,
`∫ x² exp(-b x²) dx = (1 / (2 b)) √(π / b)` (hence variance `1 / (2 b)`). -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  let g : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-b * x ^ 2) - Real.exp (-b * x ^ 2) / (2 * b)
  let F : ℝ → ℝ := fun x => -x * Real.exp (-b * x ^ 2) / (2 * b)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (g x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -b * t ^ 2) (-2 * b * x) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      exact (hsq.const_mul (-b)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-b * t ^ 2))
        (Real.exp (-b * x ^ 2) * (-2 * b * x)) x :=
      h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -t * Real.exp (-b * t ^ 2))
        (-1 * Real.exp (-b * x ^ 2) + -x * (Real.exp (-b * x ^ 2) * (-2 * b * x))) x :=
      (hasDerivAt_id x).fun_neg.fun_mul h2
    exact (h3.div_const (2 * b)).congr_deriv (by
      simp only [g]
      field_simp [hb.ne']
      ring)
  have hg_cont : Continuous g :=
    ((continuous_pow 2).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).sub
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).div_const _)
  have hg_int : Integrable g :=
    (integrable_sq_mul_exp_neg_mul_sq hb).sub
      ((integrable_exp_neg_mul_sq hb).div_const _)
  have h_tend_lhs : Tendsto (fun R : ℝ => ∫ x in (-R)..R, g x) atTop (𝓝 (∫ x : ℝ, g x)) :=
    intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
  have h_ftc : ∀ R : ℝ, ∫ x in (-R)..R, g x = -R * Real.exp (-b * R ^ 2) / b := by
    intro R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
      (hg_cont.intervalIntegrable (-R) R)]
    simp only [F, neg_sq]
    field_simp [hb.ne']
    ring
  have h_tend_rhs : Tendsto (fun R : ℝ => -R * Real.exp (-b * R ^ 2) / b) atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ => (1 / b ^ 2) * R⁻¹) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.const_mul (1 / b ^ 2)
      rwa [mul_zero] at h
    have h0_neg : Tendsto (fun R : ℝ => -((1 / b ^ 2) * R⁻¹)) atTop (𝓝 0) := by
      have h := h0.neg
      rwa [neg_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0_neg tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have hexp : b * R ^ 2 ≤ Real.exp (b * R ^ 2) := by
        linarith [Real.add_one_le_exp (b * R ^ 2)]
      have hbd : R * Real.exp (-b * R ^ 2) ≤ (1 / b) * R⁻¹ := by
        rw [show -b * R ^ 2 = -(b * R ^ 2) by ring, Real.exp_neg]
        have h1 : R * (Real.exp (b * R ^ 2))⁻¹ ≤ R * (b * R ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp) hR.le
        have h2 : R * (b * R ^ 2)⁻¹ = (1 / b) * R⁻¹ := by field_simp [hb.ne', hR.ne']
        linarith
      have hbd2 : -((1 / b ^ 2) * R⁻¹) ≤ -(R * Real.exp (-b * R ^ 2) / b) := by
        rw [neg_le_neg_iff, div_le_iff₀ hb]
        have : (1 / b ^ 2) * R⁻¹ * b = (1 / b) * R⁻¹ := by field_simp [hb.ne']
        linarith
      have hrew : -R * Real.exp (-b * R ^ 2) / b = -(R * Real.exp (-b * R ^ 2) / b) := by ring
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have : 0 ≤ R * Real.exp (-b * R ^ 2) / b := by positivity
      have hrew : -R * Real.exp (-b * R ^ 2) / b = -(R * Real.exp (-b * R ^ 2) / b) := by ring
      linarith
  have hg_zero : ∫ x : ℝ, g x = 0 := by
    have h_lhs' : Tendsto (fun R : ℝ => -R * Real.exp (-b * R ^ 2) / b) atTop
        (𝓝 (∫ x : ℝ, g x)) := by
      simpa only [h_ftc] using h_tend_lhs
    exact tendsto_nhds_unique h_lhs' h_tend_rhs
  have hsplit : ∫ x : ℝ, g x =
      (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) -
        (1 / (2 * b)) * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
    simp only [g]
    rw [integral_sub (integrable_sq_mul_exp_neg_mul_sq hb)
      ((integrable_exp_neg_mul_sq hb).div_const _)]
    congr 1
    have : (fun x : ℝ => Real.exp (-b * x ^ 2) / (2 * b)) =
        fun x => (1 / (2 * b)) * Real.exp (-b * x ^ 2) := by funext x; ring
    rw [this, integral_const_mul]
  rw [hsplit, integral_gaussian] at hg_zero
  linarith

/-- Finite-sum integrability helper for lambda-represented sums. -/
lemma integrable_sum_fin {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum linearity of Bochner integral for lambda-represented sums. -/
lemma integral_sum_fin {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fin s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Helper rewriting `y_i * exp(-∑ λ_k y_k²)` as a coordinate product `∏_k f k (y k)`. -/
lemma diag_gaussian_one_eq_prod {M : ℕ} (lam : Fin M → ℝ) (i : Fin M) (y : Fin M → ℝ) :
    y i * Real.exp (-∑ k, lam k * y k ^ 2) =
      ∏ k : Fin M, (if k = i then y k * Real.exp (-lam k * y k ^ 2)
        else Real.exp (-lam k * y k ^ 2)) := by
  have hexp : Real.exp (-∑ k, lam k * y k ^ 2) = ∏ k : Fin M, Real.exp (-lam k * y k ^ 2) := by
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hexp, ← Finset.mul_prod_erase Finset.univ (fun k => Real.exp (-lam k * y k ^ 2))
    (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true]
  have herase : ∏ k ∈ Finset.univ.erase i,
      (if k = i then y k * Real.exp (-lam k * y k ^ 2) else Real.exp (-lam k * y k ^ 2)) =
      ∏ k ∈ Finset.univ.erase i, Real.exp (-lam k * y k ^ 2) :=
    Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [herase, mul_assoc]

/-- Helper rewriting `y_i² * exp(-∑ λ_k y_k²)` as a coordinate product `∏_k f k (y k)`. -/
lemma diag_gaussian_sq_eq_prod {M : ℕ} (lam : Fin M → ℝ) (i : Fin M) (y : Fin M → ℝ) :
    y i * y i * Real.exp (-∑ k, lam k * y k ^ 2) =
      ∏ k : Fin M, (if k = i then y k ^ 2 * Real.exp (-lam k * y k ^ 2)
        else Real.exp (-lam k * y k ^ 2)) := by
  have hexp : Real.exp (-∑ k, lam k * y k ^ 2) = ∏ k : Fin M, Real.exp (-lam k * y k ^ 2) := by
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hexp, ← Finset.mul_prod_erase Finset.univ (fun k => Real.exp (-lam k * y k ^ 2))
    (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [ite_true]
  have herase : ∏ k ∈ Finset.univ.erase i,
      (if k = i then y k ^ 2 * Real.exp (-lam k * y k ^ 2) else Real.exp (-lam k * y k ^ 2)) =
      ∏ k ∈ Finset.univ.erase i, Real.exp (-lam k * y k ^ 2) :=
    Finset.prod_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
  rw [herase]; ring

/-- Helper rewriting `y_i * y_j * exp(-∑ λ_k y_k²)` (`i ≠ j`) as a coordinate product `∏_k f k (y k)`. -/
lemma diag_gaussian_off_eq_prod {M : ℕ} (lam : Fin M → ℝ) {i j : Fin M} (hij : i ≠ j)
    (y : Fin M → ℝ) :
    y i * y j * Real.exp (-∑ k, lam k * y k ^ 2) =
      ∏ k : Fin M, (if k = i ∨ k = j then y k * Real.exp (-lam k * y k ^ 2)
        else Real.exp (-lam k * y k ^ 2)) := by
  have hexp : Real.exp (-∑ k, lam k * y k ^ 2) = ∏ k : Fin M, Real.exp (-lam k * y k ^ 2) := by
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  have hj_mem : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  rw [hexp, ← Finset.mul_prod_erase Finset.univ (fun k => Real.exp (-lam k * y k ^ 2))
      (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => Real.exp (-lam k * y k ^ 2)) hj_mem,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
  simp only [true_or, or_true, ite_true]
  have herase : ∏ k ∈ (Finset.univ.erase i).erase j,
      (if k = i ∨ k = j then y k * Real.exp (-lam k * y k ^ 2)
        else Real.exp (-lam k * y k ^ 2)) =
      ∏ k ∈ (Finset.univ.erase i).erase j, Real.exp (-lam k * y k ^ 2) := by
    apply Finset.prod_congr rfl
    intro k hk
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [hki, hkj]
  rw [herase]; ring

/-- Partition function of a diagonal `M`-dimensional Gaussian `exp(-∑_k λ_k y_k²)` (`λ_k > 0`). -/
lemma integral_diag_gaussian_Z {M : ℕ} {lam : Fin M → ℝ} (_hlam : ∀ k, 0 < lam k) :
    ∫ y : Fin M → ℝ, Real.exp (-∑ k, lam k * y k ^ 2) =
      ∏ k : Fin M, Real.sqrt (Real.pi / lam k) := by
  let f : Fin M → ℝ → ℝ := fun k t => Real.exp (-lam k * t ^ 2)
  have hrew : (fun y : Fin M → ℝ => Real.exp (-∑ k, lam k * y k ^ 2)) =
      fun y => ∏ k : Fin M, f k (y k) := by
    funext y
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hrew, integral_fintype_prod_volume_eq_prod f]
  apply Finset.prod_congr rfl
  intro k _
  exact integral_gaussian (lam k)

/-- Odd reflection identity for the diagonal `M`-dimensional first moment (a genuine integrable
Gaussian first moment when `∀ k, 0 < lam k` via `integrable_diag_gaussian_one`, and Lean's
non-integrable Bochner default `0` otherwise). -/
lemma integral_diag_gaussian_linear_zero {M : ℕ} {lam : Fin M → ℝ} (i : Fin M) :
    ∫ y : Fin M → ℝ, y i * Real.exp (-∑ k, lam k * y k ^ 2) = 0 := by
  let f : Fin M → ℝ → ℝ := fun k t =>
    if k = i then t * Real.exp (-lam k * t ^ 2) else Real.exp (-lam k * t ^ 2)
  have hrew : (fun y : Fin M → ℝ => y i * Real.exp (-∑ k, lam k * y k ^ 2)) =
      fun y => ∏ k : Fin M, f k (y k) :=
    funext fun y => diag_gaussian_one_eq_prod lam i y
  rw [hrew, integral_fintype_prod_volume_eq_prod f]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [f, ite_true]
  exact integral_mul_exp_neg_mul_sq_zero (lam i)

/-- Exact second-moment covariance of a diagonal `M`-dimensional Gaussian (`λ_k > 0`):
`⟨y_i y_j⟩ = δ_{ij} / (2 λ_i)`. -/
lemma integral_diag_gaussian_cov {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, 0 < lam k)
    (i j : Fin M) :
    (∫ y : Fin M → ℝ, y i * y j * Real.exp (-∑ k, lam k * y k ^ 2)) /
      (∫ y : Fin M → ℝ, Real.exp (-∑ k, lam k * y k ^ 2)) =
      if i = j then 1 / (2 * lam i) else 0 := by
  rw [integral_diag_gaussian_Z hlam]
  have hZpos : 0 < ∏ k : Fin M, Real.sqrt (Real.pi / lam k) :=
    Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (div_pos Real.pi_pos (hlam k))
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    let f : Fin M → ℝ → ℝ := fun k t =>
      if k = i then t ^ 2 * Real.exp (-lam k * t ^ 2) else Real.exp (-lam k * t ^ 2)
    have hrew : (fun y : Fin M → ℝ => y i * y i * Real.exp (-∑ k, lam k * y k ^ 2)) =
        fun y => ∏ k : Fin M, f k (y k) :=
      funext fun y => diag_gaussian_sq_eq_prod lam i y
    rw [hrew, integral_fintype_prod_volume_eq_prod f]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ∫ t, f k t) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun k => Real.sqrt (Real.pi / lam k))
        (Finset.mem_univ i)]
    have hi_val : ∫ t : ℝ, f i t = (1 / (2 * lam i)) * Real.sqrt (Real.pi / lam i) := by
      simp only [f, ite_true]
      exact integral_sq_mul_exp_neg_mul_sq (hlam i)
    have herase : ∏ k ∈ Finset.univ.erase i, ∫ t : ℝ, f k t =
        ∏ k ∈ Finset.univ.erase i, Real.sqrt (Real.pi / lam k) := by
      apply Finset.prod_congr rfl
      intro k hk
      simp only [f, Finset.ne_of_mem_erase hk, ite_false]
      exact integral_gaussian (lam k)
    rw [hi_val, herase, mul_assoc]
    have hden_ne : Real.sqrt (Real.pi / lam i) *
        ∏ k ∈ Finset.univ.erase i, Real.sqrt (Real.pi / lam k) ≠ 0 := by
      rw [Finset.mul_prod_erase Finset.univ (fun k => Real.sqrt (Real.pi / lam k))
        (Finset.mem_univ i)]
      exact hZpos.ne'
    exact mul_div_cancel_right₀ _ hden_ne
  · simp only [hij, ite_false]
    let f : Fin M → ℝ → ℝ := fun k t =>
      if k = i ∨ k = j then t * Real.exp (-lam k * t ^ 2) else Real.exp (-lam k * t ^ 2)
    have hrew : (fun y : Fin M → ℝ => y i * y j * Real.exp (-∑ k, lam k * y k ^ 2)) =
        fun y => ∏ k : Fin M, f k (y k) :=
      funext fun y => diag_gaussian_off_eq_prod lam hij y
    rw [hrew, integral_fintype_prod_volume_eq_prod f]
    have hzero : ∏ k : Fin M, ∫ t : ℝ, f k t = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [f, true_or, ite_true]
      exact integral_mul_exp_neg_mul_sq_zero (lam i)
    rw [hzero, zero_div]

/-- Integrability of `y ↦ exp(-∑_k λ_k y_k²)` for `λ_k > 0`. -/
lemma integrable_diag_gaussian_zero {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, 0 < lam k) :
    Integrable (fun y : Fin M → ℝ => Real.exp (-∑ k, lam k * y k ^ 2)) := by
  let f : Fin M → ℝ → ℝ := fun k t => Real.exp (-lam k * t ^ 2)
  have hrew : (fun y : Fin M → ℝ => Real.exp (-∑ k, lam k * y k ^ 2)) =
      fun y => ∏ k : Fin M, f k (y k) := by
    funext y; rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hrew]
  exact Integrable.fintype_prod (f := f) fun k => integrable_exp_neg_mul_sq (hlam k)

/-- Integrability of `y ↦ y_i * exp(-∑_k λ_k y_k²)` for `λ_k > 0`. -/
lemma integrable_diag_gaussian_one {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, 0 < lam k) (i : Fin M) :
    Integrable (fun y : Fin M → ℝ => y i * Real.exp (-∑ k, lam k * y k ^ 2)) := by
  let f : Fin M → ℝ → ℝ := fun k t =>
    if k = i then t * Real.exp (-lam k * t ^ 2) else Real.exp (-lam k * t ^ 2)
  have hrew : (fun y : Fin M → ℝ => y i * Real.exp (-∑ k, lam k * y k ^ 2)) =
      fun y => ∏ k : Fin M, f k (y k) :=
    funext fun y => diag_gaussian_one_eq_prod lam i y
  rw [hrew]
  refine Integrable.fintype_prod (f := f) fun k => ?_
  by_cases hk : k = i
  · subst hk; simpa [f] using integrable_mul_exp_neg_mul_sq (hlam k)
  · simpa [f, hk] using integrable_exp_neg_mul_sq (hlam k)

/-- Integrability of `y ↦ y_i * y_j * exp(-∑_k λ_k y_k²)` for `λ_k > 0`. -/
lemma integrable_diag_gaussian_two {M : ℕ} {lam : Fin M → ℝ} (hlam : ∀ k, 0 < lam k)
    (i j : Fin M) :
    Integrable (fun y : Fin M → ℝ => y i * y j * Real.exp (-∑ k, lam k * y k ^ 2)) := by
  by_cases hij : i = j
  · subst hij
    let f : Fin M → ℝ → ℝ := fun k t =>
      if k = i then t ^ 2 * Real.exp (-lam k * t ^ 2) else Real.exp (-lam k * t ^ 2)
    have hrew : (fun y : Fin M → ℝ => y i * y i * Real.exp (-∑ k, lam k * y k ^ 2)) =
        fun y => ∏ k : Fin M, f k (y k) :=
      funext fun y => diag_gaussian_sq_eq_prod lam i y
    rw [hrew]
    refine Integrable.fintype_prod (f := f) fun k => ?_
    by_cases hk : k = i
    · subst hk; simpa [f] using integrable_sq_mul_exp_neg_mul_sq (hlam k)
    · simpa [f, hk] using integrable_exp_neg_mul_sq (hlam k)
  · let f : Fin M → ℝ → ℝ := fun k t =>
      if k = i ∨ k = j then t * Real.exp (-lam k * t ^ 2) else Real.exp (-lam k * t ^ 2)
    have hrew : (fun y : Fin M → ℝ => y i * y j * Real.exp (-∑ k, lam k * y k ^ 2)) =
        fun y => ∏ k : Fin M, f k (y k) :=
      funext fun y => diag_gaussian_off_eq_prod lam hij y
    rw [hrew]
    refine Integrable.fintype_prod (f := f) fun k => ?_
    by_cases hk : k = i ∨ k = j
    · simpa [f, hk] using integrable_mul_exp_neg_mul_sq (hlam k)
    · simpa [f, hk] using integrable_exp_neg_mul_sq (hlam k)

/-- Measurable equivalence `y ↦ Q *ᵥ y` induced by an orthogonal matrix (`Qᵀ * Q = 1, Q * Qᵀ = 1`). -/
def orthogonalMeasurableEquiv {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℝ}
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) : (Fin M → ℝ) ≃ᵐ (Fin M → ℝ) where
  toFun y := Q *ᵥ y
  invFun L := Qᵀ *ᵥ L
  left_inv y := by simp [Matrix.mulVec_mulVec, hQtQ]
  right_inv L := by simp [Matrix.mulVec_mulVec, hQQt]
  measurable_toFun := (Matrix.toLin' Q).continuous_on_pi.measurable
  measurable_invFun := (Matrix.toLin' Qᵀ).continuous_on_pi.measurable

/-- Orthogonal matrices (`Qᵀ * Q = 1`) preserve Lebesgue measure `volume` on `Fin M → ℝ`. -/
lemma measurePreserving_mulVec_orthogonal {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℝ}
    (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun y : Fin M → ℝ => Q *ᵥ y) volume volume := by
  have hdet_sq : Q.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    simpa [sq] using h1
  have habs : |Q.det| = 1 := by
    rw [← sq_abs] at hdet_sq
    nlinarith [abs_nonneg Q.det]
  have hdet_ne : Q.det ≠ 0 := by
    intro h0; rw [h0, abs_zero] at habs; norm_num at habs
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne
  rw [abs_inv, habs, inv_one, ENNReal.ofReal_one, one_smul] at hmap
  exact ⟨(Matrix.toLin' Q).continuous_on_pi.measurable, hmap⟩

/-- Quadratic form diagonalization in an orthogonal eigenbasis:
for real symmetric `A` (`hH : A.IsHermitian`) with `Q = hH.eigenvectorUnitary`,
`dotProduct (Q *ᵥ y) (A *ᵥ (Q *ᵥ y)) = ∑ k, hH.eigenvalues k * y k ^ 2`. -/
lemma quad_form_eigenbasis {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hH : A.IsHermitian) (y : Fin M → ℝ) :
    let Q : Matrix (Fin M) (Fin M) ℝ := hH.eigenvectorUnitary
    dotProduct (Q *ᵥ y) (A *ᵥ (Q *ᵥ y)) = ∑ k, hH.eigenvalues k * y k ^ 2 := by
  intro Q
  have hdiag : Qᵀ * A * Q = Matrix.diagonal hH.eigenvalues := by
    have hd := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Q, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hd
  have h1 : dotProduct (Q *ᵥ y) (A *ᵥ (Q *ᵥ y)) = dotProduct y ((Qᵀ * A * Q) *ᵥ y) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, dotProduct_comm, Matrix.mul_assoc]
  rw [h1, hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal, sq]
  apply Finset.sum_congr rfl; intro k _; ring

/-- Spectral inverse of a real symmetric positive-definite matrix `A`:
`A * (Q * diag(λ⁻¹) * Qᵀ) = 1` and `(Q * diag(λ⁻¹) * Qᵀ) * A = 1`. -/
lemma spectral_inverse_mul {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hH : A.IsHermitian) (hpos : ∀ k, 0 < hH.eigenvalues k) :
    let Q : Matrix (Fin M) (Fin M) ℝ := hH.eigenvectorUnitary
    let Ainv : Matrix (Fin M) (Fin M) ℝ := Q * Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹) * Qᵀ
    A * Ainv = 1 ∧ Ainv * A = 1 := by
  intro Q Ainv
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : A = Q * Matrix.diagonal hH.eigenvalues * Qᵀ := by
    have hs := hH.spectral_theorem
    simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hdiag1 : Matrix.diagonal hH.eigenvalues * Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k; exact mul_inv_cancel₀ (hpos k).ne'
  have hdiag2 : Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹) * Matrix.diagonal hH.eigenvalues = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k; exact inv_mul_cancel₀ (hpos k).ne'
  constructor
  · calc A * Ainv
        = (Q * Matrix.diagonal hH.eigenvalues * Qᵀ) *
            (Q * Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹) * Qᵀ) := by
          conv_lhs => rw [hspec]
      _ = Q * (Matrix.diagonal hH.eigenvalues *
            ((Qᵀ * Q) * Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹))) * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal hH.eigenvalues *
            Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹)) * Qᵀ := by
          rw [hQtQ, Matrix.one_mul]
      _ = Q * Qᵀ := by rw [hdiag1, Matrix.mul_one]
      _ = 1 := hQQt
  · calc Ainv * A
        = (Q * Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹) * Qᵀ) *
            (Q * Matrix.diagonal hH.eigenvalues * Qᵀ) := by
          conv_lhs => rw [hspec]
      _ = Q * (Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹) *
            ((Qᵀ * Q) * Matrix.diagonal hH.eigenvalues)) * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹) *
            Matrix.diagonal hH.eigenvalues) * Qᵀ := by
          rw [hQtQ, Matrix.one_mul]
      _ = Q * Qᵀ := by rw [hdiag2, Matrix.mul_one]
      _ = 1 := hQQt

/-- Exact multidimensional Gaussian integral identities for any real symmetric positive-definite
matrix `A` (`hH : A.IsHermitian`, `∀ k, 0 < hH.eigenvalues k`):
(1) `Z = ∫ exp(-⟨L, A L⟩) dL = ∏ k, √(π / λ_k) > 0`;
(2) `∫ L_a exp(-⟨L, A L⟩) dL = 0`;
(3) `(∫ L_a L_b exp(-⟨L, A L⟩) dL) / Z = (1 / 2) (Q diag(λ⁻¹) Qᵀ)_{ab} = (1 / 2) (A⁻¹)_{ab}`. -/
theorem gaussian_moments_posDef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hH : A.IsHermitian) (hpos : ∀ k, 0 < hH.eigenvalues k) :
    let Q : Matrix (Fin M) (Fin M) ℝ := hH.eigenvectorUnitary
    let Ainv : Matrix (Fin M) (Fin M) ℝ := Q * Matrix.diagonal (fun k => (hH.eigenvalues k)⁻¹) * Qᵀ
    (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (A *ᵥ L))) =
      ∏ k : Fin M, Real.sqrt (Real.pi / hH.eigenvalues k) ∧
    (0 < ∫ L : Fin M → ℝ, Real.exp (-dotProduct L (A *ᵥ L))) ∧
    (∀ a : Fin M, ∫ L : Fin M → ℝ, L a * Real.exp (-dotProduct L (A *ᵥ L)) = 0) ∧
    (∀ a b : Fin M,
      (∫ L : Fin M → ℝ, L a * L b * Real.exp (-dotProduct L (A *ᵥ L))) /
        (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (A *ᵥ L))) = (1 / 2) * Ainv a b) ∧
    (A * Ainv = 1 ∧ Ainv * A = 1) := by
  intro Q Ainv
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hmp : MeasurePreserving (fun y : Fin M → ℝ => Q *ᵥ y) volume volume :=
    measurePreserving_mulVec_orthogonal hQtQ
  let hme := orthogonalMeasurableEquiv hQtQ hQQt
  have hquad : ∀ y : Fin M → ℝ,
      dotProduct (Q *ᵥ y) (A *ᵥ (Q *ᵥ y)) = ∑ k, hH.eigenvalues k * y k ^ 2 :=
    quad_form_eigenbasis hH
  have hZ : ∫ L : Fin M → ℝ, Real.exp (-dotProduct L (A *ᵥ L)) =
      ∏ k : Fin M, Real.sqrt (Real.pi / hH.eigenvalues k) := by
    have hch := hmp.integral_comp hme.measurableEmbedding
      (fun L : Fin M → ℝ => Real.exp (-dotProduct L (A *ᵥ L)))
    change ∫ y : Fin M → ℝ, Real.exp (-dotProduct (Q *ᵥ y) (A *ᵥ (Q *ᵥ y))) =
      ∫ L : Fin M → ℝ, Real.exp (-dotProduct L (A *ᵥ L)) at hch
    rw [← hch]
    simp_rw [hquad]
    exact integral_diag_gaussian_Z hpos
  have hZpos : 0 < ∫ L : Fin M → ℝ, Real.exp (-dotProduct L (A *ᵥ L)) := by
    rw [hZ]
    exact Finset.prod_pos fun k _ => Real.sqrt_pos.mpr (div_pos Real.pi_pos (hpos k))
  have hlin : ∀ a : Fin M, ∫ L : Fin M → ℝ, L a * Real.exp (-dotProduct L (A *ᵥ L)) = 0 := by
    intro a
    have hch := hmp.integral_comp hme.measurableEmbedding
      (fun L : Fin M → ℝ => L a * Real.exp (-dotProduct L (A *ᵥ L)))
    change ∫ y : Fin M → ℝ, (Q *ᵥ y) a * Real.exp (-dotProduct (Q *ᵥ y) (A *ᵥ (Q *ᵥ y))) =
      ∫ L : Fin M → ℝ, L a * Real.exp (-dotProduct L (A *ᵥ L)) at hch
    rw [← hch]
    simp_rw [hquad, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [integral_sum_fin Finset.univ]
    · apply Finset.sum_eq_zero
      intro k _
      have hrew : (fun y : Fin M → ℝ => Q a k * y k * Real.exp (-∑ j, hH.eigenvalues j * y j ^ 2)) =
          fun y => Q a k * (y k * Real.exp (-∑ j, hH.eigenvalues j * y j ^ 2)) := by
        funext y; ring
      rw [hrew, integral_const_mul, integral_diag_gaussian_linear_zero, mul_zero]
    · intro k _
      have hrew : (fun y : Fin M → ℝ => Q a k * y k * Real.exp (-∑ j, hH.eigenvalues j * y j ^ 2)) =
          fun y => Q a k * (y k * Real.exp (-∑ j, hH.eigenvalues j * y j ^ 2)) := by
        funext y; ring
      rw [hrew]
      exact (integrable_diag_gaussian_one hpos k).const_mul (Q a k)
  have hcov : ∀ a b : Fin M,
      (∫ L : Fin M → ℝ, L a * L b * Real.exp (-dotProduct L (A *ᵥ L))) /
        (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (A *ᵥ L))) = (1 / 2) * Ainv a b := by
    intro a b
    have hch := hmp.integral_comp hme.measurableEmbedding
      (fun L : Fin M → ℝ => L a * L b * Real.exp (-dotProduct L (A *ᵥ L)))
    change ∫ y : Fin M → ℝ,
        (Q *ᵥ y) a * (Q *ᵥ y) b * Real.exp (-dotProduct (Q *ᵥ y) (A *ᵥ (Q *ᵥ y))) =
      ∫ L : Fin M → ℝ, L a * L b * Real.exp (-dotProduct L (A *ᵥ L)) at hch
    rw [← hch]
    simp_rw [hquad]
    have hexpand : (fun y : Fin M → ℝ =>
        (Q *ᵥ y) a * (Q *ᵥ y) b * Real.exp (-∑ k, hH.eigenvalues k * y k ^ 2)) =
        fun y => ∑ i : Fin M, ∑ j : Fin M,
          (Q a i * Q b j) * (y i * y j * Real.exp (-∑ k, hH.eigenvalues k * y k ^ 2)) := by
      funext y
      change (∑ i : Fin M, Q a i * y i) * (∑ j : Fin M, Q b j * y j) *
          Real.exp (-∑ k, hH.eigenvalues k * y k ^ 2) = _
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _
      ring
    rw [hexpand, integral_sum_fin Finset.univ]
    · simp_rw [integral_sum_fin Finset.univ fun j _ =>
        (integrable_diag_gaussian_two hpos _ j).const_mul _,
        integral_const_mul]
      rw [Finset.sum_div]
      have hterm : ∀ i : Fin M,
          (∑ j : Fin M, Q a i * Q b j *
            ∫ y : Fin M → ℝ, y i * y j * Real.exp (-∑ k, hH.eigenvalues k * y k ^ 2)) /
            (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (A *ᵥ L))) =
          (1 / 2) * (Q a i * (hH.eigenvalues i)⁻¹ * Q b i) := by
        intro i
        rw [Finset.sum_div]
        have hinner : ∀ j : Fin M,
            (Q a i * Q b j *
              ∫ y : Fin M → ℝ, y i * y j * Real.exp (-∑ k, hH.eigenvalues k * y k ^ 2)) /
              (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (A *ᵥ L))) =
            if i = j then (1 / 2) * (Q a i * (hH.eigenvalues i)⁻¹ * Q b i) else 0 := by
          intro j
          rw [mul_div_assoc, hZ, ← integral_diag_gaussian_Z hpos,
            integral_diag_gaussian_cov hpos i j]
          split_ifs with hij
          · subst hij; ring
          · simp
        simp_rw [hinner]
        simp
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      simp only [Ainv, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply]
    · intro i _
      exact integrable_sum_fin Finset.univ fun j _ =>
        (integrable_diag_gaussian_two hpos i j).const_mul _
  exact ⟨hZ, hZpos, hlin, hcov, spectral_inverse_mul hH hpos⟩

/-- Regularized finite-dimensional Euclidean three-form action (`#EQ-88`):
`S_ε(L) = ΔV ‖D L‖² + ε ‖L‖²` for `D : Matrix (Fin N) (Fin M) ℝ`, cell volume `ΔV`, and
transverse regulator `ε`. -/
def divActionEps {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) (L : Fin M → ℝ) : ℝ :=
  dV * dotProduct (D *ᵥ L) (D *ᵥ L) + eps * dotProduct L L

/-- Exact first variation of the unregularized action `S(L) = ΔV ‖D L‖²` (`#EQ-89` L1046):
`d/dt|_{t=0} S(L + t δL) = 2 ΔV ⟨Dᵀ D L, δL⟩` (carrying the explicit factor of `2`). -/
theorem divAction_first_variation {N M : ℕ} (dV : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (L dL : Fin M → ℝ) :
    HasDerivAt (fun t : ℝ => divActionEps dV 0 D (L + t • dL))
      (2 * dV * dotProduct (Dᵀ *ᵥ (D *ᵥ L)) dL) 0 := by
  have hpoly : (fun t : ℝ => divActionEps dV 0 D (L + t • dL)) =
      fun t => dV * dotProduct (D *ᵥ L) (D *ᵥ L) +
        (2 * dV * dotProduct (Dᵀ *ᵥ (D *ᵥ L)) dL) * t +
        (dV * dotProduct (D *ᵥ dL) (D *ᵥ dL)) * t ^ 2 := by
    funext t
    simp only [divActionEps, zero_mul, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have hsym : dotProduct (D *ᵥ dL) (D *ᵥ L) = dotProduct (D *ᵥ L) (D *ᵥ dL) :=
      dotProduct_comm _ _
    have hadj : dotProduct (D *ᵥ L) (D *ᵥ dL) = dotProduct (Dᵀ *ᵥ (D *ᵥ L)) dL := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hsym, hadj]
    ring
  rw [hpoly]
  have hd1 : HasDerivAt (fun t : ℝ => dV * dotProduct (D *ᵥ L) (D *ᵥ L) +
      (2 * dV * dotProduct (Dᵀ *ᵥ (D *ᵥ L)) dL) * t)
      (2 * dV * dotProduct (Dᵀ *ᵥ (D *ᵥ L)) dL) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
      (2 * dV * dotProduct (Dᵀ *ᵥ (D *ᵥ L)) dL)).const_add (dV * dotProduct (D *ᵥ L) (D *ᵥ L))
  have hd2 : HasDerivAt (fun t : ℝ => (dV * dotProduct (D *ᵥ dL) (D *ᵥ dL)) * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (dV * dotProduct (D *ᵥ dL) (D *ᵥ dL))
  simpa using hd1.fun_add hd2

/-- Symmetric positive-definite operator `A_ε = ΔV Dᵀ D + ε I_M` underlying `divActionEps`. -/
def divOpEps {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  dV • (Dᵀ * D) + eps • (1 : Matrix (Fin M) (Fin M) ℝ)

/-- Symmetric positive-semidefinite cell-space operator `S = ΔV D Dᵀ`. -/
def cellOp {N M : ℕ} (dV : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  dV • (D * Dᵀ)

lemma divOpEps_isHermitian {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) :
    (divOpEps dV eps D).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [divOpEps, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_one]

lemma cellOp_isHermitian {N M : ℕ} (dV : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) :
    (cellOp dV D).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [cellOp, Matrix.transpose_smul, Matrix.transpose_mul]

lemma divActionEps_eq_quad {N M : ℕ} (dV eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) (L : Fin M → ℝ) :
    divActionEps dV eps D L = dotProduct L (divOpEps dV eps D *ᵥ L) := by
  simp only [divActionEps, divOpEps, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

lemma divOpEps_eigenvalues_pos {N M : ℕ} {dV eps : ℝ} (hdV : 0 ≤ dV) (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ) (k : Fin M) :
    0 < (divOpEps_isHermitian dV eps D).eigenvalues k := by
  have hev := (divOpEps_isHermitian dV eps D).eigenvalues_eq k
  set v : Fin M → ℝ := ⇑((divOpEps_isHermitian dV eps D).eigenvectorBasis k)
  have hv_norm : dotProduct v v = 1 := by
    have h1 := (divOpEps_isHermitian dV eps D).eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (fun x => x ^ 2) h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
    simpa [dotProduct, v, sq, Real.norm_eq_abs, sq_abs] using hsq
  have hquad : dotProduct v (divOpEps dV eps D *ᵥ v) =
      dV * dotProduct (D *ᵥ v) (D *ᵥ v) + eps * dotProduct v v :=
    (divActionEps_eq_quad dV eps D v).symm
  have hnonneg : 0 ≤ dotProduct (D *ᵥ v) (D *ᵥ v) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hev' : (divOpEps_isHermitian dV eps D).eigenvalues k =
      dotProduct v (divOpEps dV eps D *ᵥ v) := by
    simpa [v] using hev
  rw [hev', hquad, hv_norm, mul_one]
  nlinarith

lemma cellOp_eigenvalues_nonneg {N M : ℕ} {dV : ℝ} (hdV : 0 ≤ dV)
    (D : Matrix (Fin N) (Fin M) ℝ) (k : Fin N) :
    0 ≤ (cellOp_isHermitian dV D).eigenvalues k := by
  have hev := (cellOp_isHermitian dV D).eigenvalues_eq k
  set u : Fin N → ℝ := ⇑((cellOp_isHermitian dV D).eigenvectorBasis k)
  have hev' : (cellOp_isHermitian dV D).eigenvalues k = dotProduct u (cellOp dV D *ᵥ u) := by
    simpa [u] using hev
  rw [hev']
  have hquad : dotProduct u (cellOp dV D *ᵥ u) = dV * dotProduct (Dᵀ *ᵥ u) (Dᵀ *ᵥ u) := by
    simp only [cellOp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
    congr 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hquad]
  exact mul_nonneg hdV (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-- Exact finite-dimensional Gaussian two-point correlator of `D L` at regulator `ε > 0`
(`ΔV > 0`):
`⟨(D L)_x (D L)_y⟩_ε = (1 / (2 ΔV)) ∑_k (μ_k / (μ_k + ε)) U_{xk} U_{yk}`,
where `μ_k ≥ 0` and `U` are the eigenvalues and orthonormal eigenvectors of `S = ΔV D Dᵀ`. -/
theorem gaussian_div_correlator_eps {N M : ℕ} {dV eps : ℝ} (hdV : 0 < dV) (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ) (x y : Fin N) :
    (∫ L : Fin M → ℝ, (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) /
      (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L)) =
      (1 / (2 * dV)) *
        ∑ k : Fin N,
          ((cellOp_isHermitian dV D).eigenvalues k /
            ((cellOp_isHermitian dV D).eigenvalues k + eps)) *
          ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) x k *
          ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) y k := by
  set hS := cellOp_isHermitian dV D
  set U : Matrix (Fin N) (Fin N) ℝ := ↑hS.eigenvectorUnitary
  have hA := divOpEps_isHermitian dV eps D
  have hApos := divOpEps_eigenvalues_pos hdV.le heps D
  have hSnonneg := cellOp_eigenvalues_nonneg hdV.le D
  obtain ⟨_, hZpos, _, hcov, hAinv_l, hAinv_r⟩ := gaussian_moments_posDef hA hApos
  set Ainv : Matrix (Fin M) (Fin M) ℝ :=
    (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) *
      Matrix.diagonal (fun k => (hA.eigenvalues k)⁻¹) *
      (hA.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)ᵀ
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hSspec : cellOp dV D = U * Matrix.diagonal hS.eigenvalues * Uᵀ := by
    have hs := hS.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  -- Step 1: Express LHS via Gaussian covariance `(1/2) (D * Ainv * Dᵀ)_{xy}`.
  have hLHS :
      (∫ L : Fin M → ℝ, (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) /
        (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L)) =
      (1 / 2) * (D * Ainv * Dᵀ) x y := by
    simp_rw [divActionEps_eq_quad]
    have hexpand : (fun L : Fin M → ℝ =>
        (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) =
        fun L => ∑ a : Fin M, ∑ b : Fin M,
          (D x a * D y b) * (L a * L b * Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) := by
      funext L
      change (∑ a : Fin M, D x a * L a) * (∑ b : Fin M, D y b * L b) *
          Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L)) = _
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      ring
    have hint : ∀ a b : Fin M,
        Integrable (fun L : Fin M → ℝ =>
          L a * L b * Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) := by
      intro a b
      let Q : Matrix (Fin M) (Fin M) ℝ := hA.eigenvectorUnitary
      have hQtQ : Qᵀ * Q = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self hA.eigenvectorUnitary
      have hQQt : Q * Qᵀ = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hA.eigenvectorUnitary
      have hmp := measurePreserving_mulVec_orthogonal hQtQ
      let hme := orthogonalMeasurableEquiv hQtQ hQQt
      rw [← hmp.integrable_comp_emb hme.measurableEmbedding]
      have hquad := quad_form_eigenbasis hA
      have hcomp : ((fun L : Fin M → ℝ =>
          L a * L b * Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) ∘ fun u => Q *ᵥ u) =
          fun u => ∑ i : Fin M, ∑ j : Fin M,
            (Q a i * Q b j) * (u i * u j * Real.exp (-∑ k, hA.eigenvalues k * u k ^ 2)) := by
        funext u
        change (∑ i : Fin M, Q a i * u i) * (∑ j : Fin M, Q b j * u j) *
            Real.exp (-dotProduct (Q *ᵥ u) (divOpEps dV eps D *ᵥ (Q *ᵥ u))) = _
        rw [hquad u, Finset.sum_mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        ring
      rw [hcomp]
      exact integrable_sum_fin Finset.univ fun i _ =>
        integrable_sum_fin Finset.univ fun j _ =>
          (integrable_diag_gaussian_two hApos i j).const_mul _
    rw [hexpand, integral_sum_fin Finset.univ fun a _ =>
      integrable_sum_fin Finset.univ fun b _ => (hint a b).const_mul _]
    simp_rw [integral_sum_fin Finset.univ fun b _ => (hint _ b).const_mul _, integral_const_mul]
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div, mul_div_assoc, hcov]
    have hmat : (D * Ainv * Dᵀ) x y = ∑ a : Fin M, ∑ b : Fin M, D x a * D y b * Ainv a b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      trans ∑ b : Fin M, ∑ a : Fin M, D x a * Ainv a b * D y b
      · apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _; ring
    rw [hmat, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    ring
  -- Step 2: Push-through identity `D * Ainv * Dᵀ = (1/ΔV) * (U * diag(μ_k / (μ_k + ε)) * Uᵀ)`.
  set R : Matrix (Fin N) (Fin N) ℝ :=
    U * Matrix.diagonal (fun k => (hS.eigenvalues k + eps)⁻¹) * Uᵀ
  have hSeps_inv : R * (cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) = 1 := by
    have hadd : cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ) =
        U * Matrix.diagonal (fun k => hS.eigenvalues k + eps) * Uᵀ := by
      have hdiag_eps : Matrix.diagonal (fun _ : Fin N => eps) =
          eps • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      have h1 : eps • (1 : Matrix (Fin N) (Fin N) ℝ) =
          U * Matrix.diagonal (fun _ : Fin N => eps) * Uᵀ := by
        rw [hdiag_eps, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUt]
      calc cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ)
          = U * Matrix.diagonal hS.eigenvalues * Uᵀ +
              U * Matrix.diagonal (fun _ : Fin N => eps) * Uᵀ := by
            conv_lhs => rw [hSspec]
            rw [h1]
        _ = U * (Matrix.diagonal hS.eigenvalues + Matrix.diagonal (fun _ : Fin N => eps)) * Uᵀ := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
        _ = U * Matrix.diagonal (fun k => hS.eigenvalues k + eps) * Uᵀ := by
            rw [Matrix.diagonal_add]
    rw [hadd]
    calc R * (U * Matrix.diagonal (fun k => hS.eigenvalues k + eps) * Uᵀ)
        = U * (Matrix.diagonal (fun k => (hS.eigenvalues k + eps)⁻¹) *
            ((Uᵀ * U) * Matrix.diagonal (fun k => hS.eigenvalues k + eps))) * Uᵀ := by
          simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (hS.eigenvalues k + eps)⁻¹) *
            Matrix.diagonal (fun k => hS.eigenvalues k + eps)) * Uᵀ := by
          rw [hUtU, Matrix.one_mul]
      _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext k
          exact inv_mul_cancel₀ (by linarith [hSnonneg k])
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hpush : D * divOpEps dV eps D =
      (cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) * D := by
    simp only [divOpEps, cellOp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hmat_eq : D * Ainv * Dᵀ =
      (1 / dV) • (U * Matrix.diagonal (fun k => hS.eigenvalues k / (hS.eigenvalues k + eps)) * Uᵀ) := by
    have h1 : R * D = D * Ainv := by
      have hassoc : R * (((cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) * D) * Ainv) =
          (R * (cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ))) * (D * Ainv) := by
        rw [Matrix.mul_assoc (cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) D Ainv,
          ← Matrix.mul_assoc R (cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) (D * Ainv)]
      calc R * D = R * (D * (divOpEps dV eps D * Ainv)) := by rw [hAinv_l, Matrix.mul_one]
        _ = R * ((D * divOpEps dV eps D) * Ainv) := by rw [Matrix.mul_assoc D]
        _ = R * (((cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) * D) * Ainv) := by
            rw [hpush]
        _ = (R * (cellOp dV D + eps • (1 : Matrix (Fin N) (Fin N) ℝ))) * (D * Ainv) := hassoc
        _ = D * Ainv := by rw [hSeps_inv, Matrix.one_mul]
    have h2 : D * Ainv * Dᵀ = (1 / dV) • (R * cellOp dV D) := by
      rw [← h1, Matrix.mul_assoc, cellOp, Matrix.mul_smul, smul_smul, one_div_mul_cancel hdV.ne',
        one_smul]
    rw [h2]
    congr 1
    calc R * cellOp dV D
        = (U * Matrix.diagonal (fun k => (hS.eigenvalues k + eps)⁻¹) * Uᵀ) *
            (U * Matrix.diagonal hS.eigenvalues * Uᵀ) := by
          conv_lhs => rw [hSspec]
      _ = U * (Matrix.diagonal (fun k => (hS.eigenvalues k + eps)⁻¹) *
            ((Uᵀ * U) * Matrix.diagonal hS.eigenvalues)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (hS.eigenvalues k + eps)⁻¹) *
            Matrix.diagonal hS.eigenvalues) * Uᵀ := by
          rw [hUtU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun k => hS.eigenvalues k / (hS.eigenvalues k + eps)) * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; funext k; ring
  rw [hLHS, hmat_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply]
  rw [← mul_assoc, show (1 / 2 : ℝ) * (1 / dV) = 1 / (2 * dV) by ring]
  congr 1
  apply Finset.sum_congr rfl; intro k _; ring

/-- Spectral orthogonal projector onto `im D` in `Fin N → ℝ` (defined via the nonzero eigenspace
of `S = ΔV D Dᵀ`). -/
def projImDiv {N M : ℕ} (dV : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
    Matrix.diagonal (fun k => if (cellOp_isHermitian dV D).eigenvalues k = 0 then (0 : ℝ) else 1) *
    ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ

/-- For `ΔV > 0`, exact `ε → 0⁺` limit of the finite-dimensional Gaussian correlator of `D L`:
`⟨(D L)_x (D L)_y⟩_ε → (1 / (2 ΔV)) (P_{im D})_{xy}` as `ε → 0⁺`. -/
theorem gaussian_div_correlator_tendsto {N M : ℕ} {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ) (x y : Fin N) :
    Tendsto
      (fun eps : ℝ =>
        (∫ L : Fin M → ℝ, (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) /
          (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L)))
      (𝓝[>] 0)
      (𝓝 ((1 / (2 * dV)) * projImDiv dV D x y)) := by
  have hev : (fun eps : ℝ =>
      (∫ L : Fin M → ℝ, (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) /
        (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L))) =ᶠ[𝓝[>] 0]
      (fun eps : ℝ => (1 / (2 * dV)) *
        ∑ k : Fin N,
          ((cellOp_isHermitian dV D).eigenvalues k /
            ((cellOp_isHermitian dV D).eigenvalues k + eps)) *
          ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) x k *
          ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) y k) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact gaussian_div_correlator_eps hdV heps D x y
  unfold projImDiv
  set μ : Fin N → ℝ := (cellOp_isHermitian dV D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian dV D).eigenvectorUnitary
  have htarget : (U * Matrix.diagonal (fun k => if μ k = 0 then (0 : ℝ) else 1) * Uᵀ) x y =
      ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * U x k * U y k := by
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply]
    apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
  rw [htarget]
  have hmain : Tendsto
      (fun eps : ℝ => (1 / (2 * dV)) *
        ∑ k : Fin N, (μ k / (μ k + eps)) * U x k * U y k)
      (𝓝[>] 0)
      (𝓝 ((1 / (2 * dV)) *
        ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * U x k * U y k)) := by
    apply Tendsto.const_mul
    have hterm : ∀ k : Fin N,
        Tendsto (fun eps : ℝ => (μ k / (μ k + eps)) * U x k * U y k)
          (𝓝[>] 0) (𝓝 ((if μ k = 0 then (0 : ℝ) else 1) * U x k * U y k)) := by
      intro k
      by_cases hμ : μ k = 0
      · simp only [hμ, ite_true, zero_div, zero_mul]
        exact tendsto_const_nhds
      · simp only [hμ, ite_false, one_mul]
        have hden0 : μ k + 0 ≠ 0 := by rw [add_zero]; exact hμ
        have hcont : Tendsto (fun eps : ℝ => μ k / (μ k + eps))
            (𝓝[>] 0) (𝓝 (μ k / (μ k + 0))) :=
          Tendsto.mono_left (ContinuousAt.tendsto (continuousAt_const.div
            (continuousAt_const.add continuousAt_id) hden0)) nhdsWithin_le_nhds
        rw [add_zero, div_self hμ] at hcont
        have hprod := (hcont.mul_const (U x k)).mul_const (U y k)
        simpa only [one_mul] using hprod
    have hsum_tend : ∀ s : Finset (Fin N),
        Tendsto (fun eps : ℝ =>
          ∑ k ∈ s, (μ k / (μ k + eps)) * U x k * U y k)
          (𝓝[>] 0) (𝓝 (∑ k ∈ s, (if μ k = 0 then (0 : ℝ) else 1) * U x k * U y k)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    exact hsum_tend Finset.univ
  exact (tendsto_congr' hev).mpr hmain

/-- Uniqueness characterization of `projImDiv dV D` (`ΔV > 0`):
any matrix `Q` acting as the identity on `im D` (`∀ L, Q *ᵥ (D *ᵥ L) = D *ᵥ L`) and annihilating
`ker Dᵀ` (`∀ w, Dᵀ *ᵥ w = 0 → Q *ᵥ w = 0`) equals `projImDiv dV D`. -/
theorem projImDiv_unique {N M : ℕ} {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (hIm : ∀ L : Fin M → ℝ, Q *ᵥ (D *ᵥ L) = D *ᵥ L)
    (hKer : ∀ w : Fin N → ℝ, Dᵀ *ᵥ w = 0 → Q *ᵥ w = 0) :
    projImDiv dV D = Q := by
  unfold projImDiv
  have hSspec : cellOp dV D =
      ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal (cellOp_isHermitian dV D).eigenvalues *
        ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
    have hs := (cellOp_isHermitian dV D).spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hUtU : ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ *
      ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self (cellOp_isHermitian dV D).eigenvectorUnitary
  have hUUt : ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
      ((cellOp_isHermitian dV D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self (cellOp_isHermitian dV D).eigenvectorUnitary
  set μ : Fin N → ℝ := (cellOp_isHermitian dV D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian dV D).eigenvectorUnitary
  set P : Matrix (Fin N) (Fin N) ℝ :=
    U * Matrix.diagonal (fun k => if μ k = 0 then (0 : ℝ) else 1) * Uᵀ
  have hcol : ∀ k : Fin N, P *ᵥ (U *ᵥ Pi.single k 1) = Q *ᵥ (U *ᵥ Pi.single k 1) := by
    intro k
    have hmulU : ∀ M : Matrix (Fin N) (Fin N) ℝ,
        (U * M * Uᵀ) *ᵥ (U *ᵥ Pi.single k 1) = U *ᵥ (M *ᵥ Pi.single k 1) := by
      intro M
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * M), hUtU,
        Matrix.mul_one]
    have hdiag_vec : ∀ d : Fin N → ℝ,
        (U * Matrix.diagonal d * Uᵀ) *ᵥ (U *ᵥ Pi.single k 1) = d k • (U *ᵥ Pi.single k 1) := by
      intro d
      rw [hmulU, ← Matrix.mulVec_smul]
      congr 1; funext j
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [Pi.single_eq_of_ne hjk]
    have hPcol : P *ᵥ (U *ᵥ Pi.single k 1) =
        (if μ k = 0 then (0 : ℝ) else 1) • (U *ᵥ Pi.single k 1) :=
      hdiag_vec (fun j => if μ j = 0 then (0 : ℝ) else 1)
    have hScol : cellOp dV D *ᵥ (U *ᵥ Pi.single k 1) =
        μ k • (U *ᵥ Pi.single k 1) := by
      conv_lhs => rw [hSspec]
      exact hdiag_vec μ
    rw [hPcol]
    by_cases hμ : μ k = 0
    · simp only [hμ, ite_true, zero_smul]
      rw [hμ, zero_smul] at hScol
      have hDt : Dᵀ *ᵥ (U *ᵥ Pi.single k 1) = 0 := by
        have hdot : dotProduct (U *ᵥ Pi.single k 1) (cellOp dV D *ᵥ (U *ᵥ Pi.single k 1)) = 0 := by
          rw [hScol, dotProduct_zero]
        have hquad : dotProduct (U *ᵥ Pi.single k 1) (cellOp dV D *ᵥ (U *ᵥ Pi.single k 1)) =
            dV * dotProduct (Dᵀ *ᵥ (U *ᵥ Pi.single k 1)) (Dᵀ *ᵥ (U *ᵥ Pi.single k 1)) := by
          simp only [cellOp, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            ← Matrix.mulVec_mulVec]
          congr 1
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [hquad] at hdot
        have hsum0 : ∑ i : Fin M, (Dᵀ *ᵥ (U *ᵥ Pi.single k 1)) i *
            (Dᵀ *ᵥ (U *ᵥ Pi.single k 1)) i = 0 :=
          (mul_eq_zero.mp hdot).resolve_left hdV.ne'
        funext i
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp hsum0 i
          (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hi0
      exact (hKer _ hDt).symm
    · simp only [hμ, ite_false, one_smul]
      have hin : U *ᵥ Pi.single k 1 =
          D *ᵥ ((dV / μ k) • (Dᵀ *ᵥ (U *ᵥ Pi.single k 1))) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        have hsc : dV • ((D * Dᵀ) *ᵥ (U *ᵥ Pi.single k 1)) =
            μ k • (U *ᵥ Pi.single k 1) := by
          simpa [cellOp, Matrix.smul_mulVec] using hScol
        have h1 : (dV / μ k) • ((D * Dᵀ) *ᵥ (U *ᵥ Pi.single k 1)) =
            (μ k)⁻¹ • (dV • ((D * Dᵀ) *ᵥ (U *ᵥ Pi.single k 1))) := by
          rw [smul_smul]; congr 1; ring
        rw [h1, hsc, smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [hin, hIm]
  have hPU : P * U = Q * U := by
    ext i k
    have hc := congrFun (hcol k) i
    have hlhs : (P * U) i k = (P *ᵥ (U *ᵥ Pi.single k 1)) i := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hrhs : (Q * U) i k = (Q *ᵥ (U *ᵥ Pi.single k 1)) i := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hlhs, hrhs, hc]
  calc P = P * (U * Uᵀ) := by rw [hUUt, Matrix.mul_one]
    _ = (P * U) * Uᵀ := by rw [← Matrix.mul_assoc P U Uᵀ]
    _ = (Q * U) * Uᵀ := by rw [hPU]
    _ = Q * (U * Uᵀ) := by rw [Matrix.mul_assoc Q U Uᵀ]
    _ = Q := by rw [hUUt, Matrix.mul_one]

/-- **Case I (Periodic / zero total boundary flux):** whenever `N ≥ 1`, `ΔV > 0`, `Ω = N ΔV`, and
`im D = {q : Fin N → ℝ | ∑ x, q x = 0}`, the regularized Gaussian correlator satisfies
`lim_{ε → 0⁺} ⟨(D L)_x (D L)_y⟩_ε = (1 / 2) (δ_{xy} / ΔV) - 1 / (2 Ω)`
(universal contact coefficient `1/2`, independent of spacetime dimension `d`). -/
theorem gaussian_div_correlator_zero_flux {N M : ℕ} (hN : 0 < N) {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (x y : Fin N) :
    let Omega := (N : ℝ) * dV
    Tendsto
      (fun eps : ℝ =>
        (∫ L : Fin M → ℝ, (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) /
          (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L)))
      (𝓝[>] 0)
      (𝓝 ((1 / 2) * ((if x = y then (1 : ℝ) else 0) / dV) - 1 / (2 * Omega))) := by
  intro Omega
  let Q : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) - 1 / (N : ℝ)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hP : projImDiv dV D = Q := by
    apply projImDiv_unique hdV D Q
    · intro L
      have hsum : ∑ z : Fin N, (D *ᵥ L) z = 0 := (hIm_eq (D *ᵥ L)).mp ⟨L, rfl⟩
      funext i
      change ∑ z : Fin N, ((if i = z then (1 : ℝ) else 0) - 1 / (N : ℝ)) * (D *ᵥ L) z = (D *ᵥ L) i
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [← Finset.mul_sum, hsum, mul_zero, sub_zero]
    · intro w hw
      have hconst : ∀ i j : Fin N, w i = w j := by
        intro i j
        let q : Fin N → ℝ := fun z => (if z = i then 1 else 0) - (if z = j then 1 else 0)
        have hq0 : ∑ z : Fin N, q z = 0 := by
          simp [q, Finset.sum_sub_distrib]
        obtain ⟨L, hL⟩ := (hIm_eq q).mpr hq0
        have h0 : dotProduct q w = 0 := by
          rw [← hL, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            hw, zero_dotProduct]
        have hval : dotProduct q w = w i - w j := by
          simp [q, dotProduct, sub_mul, Finset.sum_sub_distrib]
        linarith
      funext i
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hsumw : ∑ z : Fin N, 1 / (N : ℝ) * w z = w i := by
        have hcongr : ∑ z : Fin N, 1 / (N : ℝ) * w z = ∑ _z : Fin N, 1 / (N : ℝ) * w i := by
          apply Finset.sum_congr rfl; intro z _; rw [hconst z i]
        rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']
      rw [hsumw, sub_self]; rfl
  have ht := gaussian_div_correlator_tendsto hdV D x y
  rw [hP] at ht
  have heq : (1 / (2 * dV)) * Q x y =
      (1 / 2) * ((if x = y then (1 : ℝ) else 0) / dV) - 1 / (2 * Omega) := by
    simp only [Q, Matrix.of_apply, Omega]
    field_simp [hdV.ne', hNpos.ne']
  rwa [heq] at ht

/-- **Case II (Fixed boundary flux `θ_L`):** with `q_x(L) = θ_L + (D L)_x` on the zero-flux
fluctuation sector (`im D = 1^⊥`, `N ≥ 1`, `ΔV > 0`, `Ω = N ΔV`), and total action
`Ω θ_L² + ΔV ‖D L‖² + ε ‖L‖²`:
(1) exact mean `⟨q_x⟩_ε = θ_L` for every `ε > 0`;
(2) as `ε → 0⁺`, exact total two-point function `⟨q_x q_y⟩_ε → (1/2)(δ_{xy}/ΔV) + θ_L² - 1/(2Ω)`
    (using Case I `gaussian_div_correlator_zero_flux` for the fluctuation sector
    `q_x - θ_L = (D L)_x`). -/
theorem gaussian_div_correlator_fixed_flux {N M : ℕ} (hN : 0 < N) {dV : ℝ} (hdV : 0 < dV)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (thetaL : ℝ) (x y : Fin N) :
    let Omega := (N : ℝ) * dV
    let Sfixed := fun eps L => Omega * thetaL ^ 2 + divActionEps dV eps D L
    let qField := fun L z => thetaL + (D *ᵥ L) z
    (∀ eps : ℝ, 0 < eps →
      (∫ L : Fin M → ℝ, qField L x * Real.exp (-Sfixed eps L)) /
        (∫ L : Fin M → ℝ, Real.exp (-Sfixed eps L)) = thetaL) ∧
    Tendsto
      (fun eps : ℝ =>
        (∫ L : Fin M → ℝ, qField L x * qField L y * Real.exp (-Sfixed eps L)) /
          (∫ L : Fin M → ℝ, Real.exp (-Sfixed eps L)))
      (𝓝[>] 0)
      (𝓝 ((1 / 2) * ((if x = y then (1 : ℝ) else 0) / dV) + thetaL ^ 2 - 1 / (2 * Omega))) := by
  intro Omega Sfixed qField
  have hcancel : ∀ (eps : ℝ) (f : (Fin M → ℝ) → ℝ),
      (∫ L : Fin M → ℝ, f L * Real.exp (-Sfixed eps L)) /
        (∫ L : Fin M → ℝ, Real.exp (-Sfixed eps L)) =
      (∫ L : Fin M → ℝ, f L * Real.exp (-divActionEps dV eps D L)) /
        (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L)) := by
    intro eps f
    have he : ∀ L : Fin M → ℝ,
        Real.exp (-Sfixed eps L) =
          Real.exp (-(Omega * thetaL ^ 2)) * Real.exp (-divActionEps dV eps D L) := by
      intro L; simp only [Sfixed, neg_add, Real.exp_add]
    have hnum : (fun L : Fin M → ℝ => f L * Real.exp (-Sfixed eps L)) =
        fun L => Real.exp (-(Omega * thetaL ^ 2)) * (f L * Real.exp (-divActionEps dV eps D L)) := by
      funext L; rw [he L]; ring
    have hden : (fun L : Fin M → ℝ => Real.exp (-Sfixed eps L)) =
        fun L => Real.exp (-(Omega * thetaL ^ 2)) * Real.exp (-divActionEps dV eps D L) := by
      funext L; exact he L
    rw [hnum, hden, integral_const_mul, integral_const_mul,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hlin_zero : ∀ (eps : ℝ) (_ : 0 < eps) (z : Fin N),
      ∫ L : Fin M → ℝ, (D *ᵥ L) z * Real.exp (-divActionEps dV eps D L) = 0 := by
    intro eps heps z
    have hA := divOpEps_isHermitian dV eps D
    have hApos := divOpEps_eigenvalues_pos hdV.le heps D
    have hlin := (gaussian_moments_posDef hA hApos).2.2.1
    simp_rw [divActionEps_eq_quad]
    have hexp : (fun L : Fin M → ℝ =>
        (D *ᵥ L) z * Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) =
        fun L => ∑ a : Fin M, D z a * (L a * Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) := by
      funext L; simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; apply Finset.sum_congr rfl
      intro a _; ring
    have hint1 : ∀ a : Fin M,
        Integrable (fun L : Fin M → ℝ =>
          L a * Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) := by
      intro a
      let Q : Matrix (Fin M) (Fin M) ℝ := hA.eigenvectorUnitary
      have hQtQ : Qᵀ * Q = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_star_mul_self hA.eigenvectorUnitary
      have hQQt : Q * Qᵀ = 1 := by
        simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hA.eigenvectorUnitary
      have hmp := measurePreserving_mulVec_orthogonal hQtQ
      let hme := orthogonalMeasurableEquiv hQtQ hQQt
      rw [← hmp.integrable_comp_emb hme.measurableEmbedding]
      have hquad := quad_form_eigenbasis hA
      have hcomp : ((fun L : Fin M → ℝ =>
          L a * Real.exp (-dotProduct L (divOpEps dV eps D *ᵥ L))) ∘ fun u => Q *ᵥ u) =
          fun u => ∑ i : Fin M,
            Q a i * (u i * Real.exp (-∑ k, hA.eigenvalues k * u k ^ 2)) := by
        funext u
        change (∑ i : Fin M, Q a i * u i) *
            Real.exp (-dotProduct (Q *ᵥ u) (divOpEps dV eps D *ᵥ (Q *ᵥ u))) = _
        rw [hquad u, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hcomp]
      exact integrable_sum_fin Finset.univ fun i _ =>
        (integrable_diag_gaussian_one hApos i).const_mul _
    rw [hexp, integral_sum_fin Finset.univ fun a _ => (hint1 a).const_mul _]
    apply Finset.sum_eq_zero; intro a _
    rw [integral_const_mul, hlin a, mul_zero]
  have hint_all : ∀ (eps : ℝ) (_ : 0 < eps),
      Integrable (fun L : Fin M → ℝ => Real.exp (-divActionEps dV eps D L)) ∧
      (∀ z : Fin N, Integrable (fun L : Fin M → ℝ =>
        (D *ᵥ L) z * Real.exp (-divActionEps dV eps D L))) ∧
      (Integrable (fun L : Fin M → ℝ =>
        (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L))) := by
    intro eps heps
    have hA := divOpEps_isHermitian dV eps D
    have hApos := divOpEps_eigenvalues_pos hdV.le heps D
    let Q : Matrix (Fin M) (Fin M) ℝ := hA.eigenvectorUnitary
    have hQtQ : Qᵀ * Q = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hQQt : Q * Qᵀ = 1 := by
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hmp := measurePreserving_mulVec_orthogonal hQtQ
    let hme := orthogonalMeasurableEquiv hQtQ hQQt
    have hquad : ∀ u : Fin M → ℝ,
        divActionEps dV eps D (Q *ᵥ u) = ∑ k, hA.eigenvalues k * u k ^ 2 := by
      intro u
      rw [divActionEps_eq_quad]
      exact quad_form_eigenbasis hA u
    refine ⟨?_, ?_, ?_⟩
    · rw [← hmp.integrable_comp_emb hme.measurableEmbedding]
      have hcomp : ((fun L => Real.exp (-divActionEps dV eps D L)) ∘ fun u => Q *ᵥ u) =
          fun u => Real.exp (-∑ k, hA.eigenvalues k * u k ^ 2) := by
        funext u; simp [Function.comp_apply, hquad]
      rw [hcomp]; exact integrable_diag_gaussian_zero hApos
    · intro z
      rw [← hmp.integrable_comp_emb hme.measurableEmbedding]
      have hcomp : ((fun L => (D *ᵥ L) z * Real.exp (-divActionEps dV eps D L)) ∘
          fun u => Q *ᵥ u) =
          fun u => ∑ a : Fin M, ∑ i : Fin M,
            (D z a * Q a i) * (u i * Real.exp (-∑ k, hA.eigenvalues k * u k ^ 2)) := by
        funext u
        change (∑ a : Fin M, D z a * (∑ i : Fin M, Q a i * u i)) *
            Real.exp (-divActionEps dV eps D (Q *ᵥ u)) = _
        rw [hquad u, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hcomp]
      exact integrable_sum_fin Finset.univ fun a _ =>
        integrable_sum_fin Finset.univ fun i _ =>
          (integrable_diag_gaussian_one hApos i).const_mul _
    · rw [← hmp.integrable_comp_emb hme.measurableEmbedding]
      have hcomp : ((fun L => (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) ∘
          fun u => Q *ᵥ u) =
          fun u => ∑ a : Fin M, ∑ b : Fin M, ∑ i : Fin M, ∑ j : Fin M,
            (D x a * D y b * Q a i * Q b j) *
              (u i * u j * Real.exp (-∑ k, hA.eigenvalues k * u k ^ 2)) := by
        funext u
        change (∑ a : Fin M, D x a * (∑ i : Fin M, Q a i * u i)) *
            (∑ b : Fin M, D y b * (∑ j : Fin M, Q b j * u j)) *
            Real.exp (-divActionEps dV eps D (Q *ᵥ u)) = _
        rw [hquad u, Finset.sum_mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _
        have hinner : (D x a * ∑ i : Fin M, Q a i * u i) * (D y b * ∑ j : Fin M, Q b j * u j) =
            (D x a * D y b) * ((∑ i : Fin M, Q a i * u i) * (∑ j : Fin M, Q b j * u j)) := by ring
        rw [hinner, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hcomp]
      exact integrable_sum_fin Finset.univ fun a _ =>
        integrable_sum_fin Finset.univ fun b _ =>
          integrable_sum_fin Finset.univ fun i _ =>
            integrable_sum_fin Finset.univ fun j _ =>
              (integrable_diag_gaussian_two hApos i j).const_mul _
  constructor
  · intro eps heps
    rw [hcancel eps (fun L => qField L x)]
    obtain ⟨hI0, hI1, _⟩ := hint_all eps heps
    have hZpos : 0 < ∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L) := by
      simp_rw [divActionEps_eq_quad]
      exact (gaussian_moments_posDef (divOpEps_isHermitian dV eps D)
        (divOpEps_eigenvalues_pos hdV.le heps D)).2.1
    have hrew : (fun L : Fin M → ℝ => qField L x * Real.exp (-divActionEps dV eps D L)) =
        fun L => thetaL * Real.exp (-divActionEps dV eps D L) +
          (D *ᵥ L) x * Real.exp (-divActionEps dV eps D L) := by
      funext L; simp only [qField]; ring
    rw [hrew, integral_add (hI0.const_mul thetaL) (hI1 x), integral_const_mul,
      hlin_zero eps heps x, add_zero, mul_div_cancel_right₀ _ hZpos.ne']
  · have hev : (fun eps : ℝ =>
        (∫ L : Fin M → ℝ, qField L x * qField L y * Real.exp (-Sfixed eps L)) /
          (∫ L : Fin M → ℝ, Real.exp (-Sfixed eps L))) =ᶠ[𝓝[>] 0]
        fun eps : ℝ =>
          thetaL ^ 2 +
            (∫ L : Fin M → ℝ, (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) /
              (∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L)) := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      rw [hcancel eps (fun L => qField L x * qField L y)]
      obtain ⟨hI0, hI1, hI2⟩ := hint_all eps heps
      have hZpos : 0 < ∫ L : Fin M → ℝ, Real.exp (-divActionEps dV eps D L) := by
        simp_rw [divActionEps_eq_quad]
        exact (gaussian_moments_posDef (divOpEps_isHermitian dV eps D)
          (divOpEps_eigenvalues_pos hdV.le heps D)).2.1
      let g1 : (Fin M → ℝ) → ℝ := fun L => thetaL ^ 2 * Real.exp (-divActionEps dV eps D L)
      let g2 : (Fin M → ℝ) → ℝ := fun L => thetaL * ((D *ᵥ L) x * Real.exp (-divActionEps dV eps D L))
      let g3 : (Fin M → ℝ) → ℝ := fun L => thetaL * ((D *ᵥ L) y * Real.exp (-divActionEps dV eps D L))
      let g4 : (Fin M → ℝ) → ℝ := fun L =>
        (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)
      have hg1 : Integrable g1 := hI0.const_mul (thetaL ^ 2)
      have hg2 : Integrable g2 := (hI1 x).const_mul thetaL
      have hg3 : Integrable g3 := (hI1 y).const_mul thetaL
      have hg12 : Integrable (fun L => g1 L + g2 L) := hg1.add hg2
      have hg34 : Integrable (fun L => g3 L + g4 L) := hg3.add hI2
      have hrew : (fun L : Fin M → ℝ =>
          qField L x * qField L y * Real.exp (-divActionEps dV eps D L)) =
          fun L => (g1 L + g2 L) + (g3 L + g4 L) := by
        funext L; simp only [qField, g1, g2, g3, g4]; ring
      rw [hrew, integral_add hg12 hg34, integral_add hg1 hg2, integral_add hg3 hI2]
      have hi1 : ∫ L, g1 L = thetaL ^ 2 * ∫ L, Real.exp (-divActionEps dV eps D L) :=
        integral_const_mul _ _
      have hi2 : ∫ L, g2 L = 0 := by
        change ∫ L, thetaL * ((D *ᵥ L) x * Real.exp (-divActionEps dV eps D L)) = 0
        rw [integral_const_mul, hlin_zero eps heps x, mul_zero]
      have hi3 : ∫ L, g3 L = 0 := by
        change ∫ L, thetaL * ((D *ᵥ L) y * Real.exp (-divActionEps dV eps D L)) = 0
        rw [integral_const_mul, hlin_zero eps heps y, mul_zero]
      rw [hi1, hi2, hi3]
      simp only [add_zero, zero_add]
      rw [add_div, mul_div_cancel_right₀ _ hZpos.ne']
    refine (tendsto_congr' hev).mpr ?_
    have h0 := gaussian_div_correlator_zero_flux hN hdV D hIm_eq x y
    have hlim : thetaL ^ 2 +
        ((1 / 2) * ((if x = y then (1 : ℝ) else 0) / dV) - 1 / (2 * Omega)) =
        (1 / 2) * ((if x = y then (1 : ℝ) else 0) / dV) + thetaL ^ 2 - 1 / (2 * Omega) := by ring
    rw [← hlim]
    exact h0.const_add (thetaL ^ 2)

/-- **Case III (Free boundary flux integrated over `θ_L ∈ ℝ` with weight `exp(-Ω θ_L²)`):**
for `Ω > 0`, `⟨θ_L²⟩ = 1 / (2 Ω)`, cancelling `-1 / (2 Ω)` identically and leaving the pure
ultralocal correlator `(1 / 2) (δ_{xy} / ΔV)`. -/
theorem gaussian_free_flux_cancellation {N : ℕ} {Omega dV : ℝ} (hOm : 0 < Omega) (x y : Fin N) :
    (∫ t : ℝ, t ^ 2 * Real.exp (-Omega * t ^ 2)) / (∫ t : ℝ, Real.exp (-Omega * t ^ 2)) =
      1 / (2 * Omega) ∧
    (1 / 2) * ((if x = y then (1 : ℝ) else 0) / dV) +
      ((∫ t : ℝ, t ^ 2 * Real.exp (-Omega * t ^ 2)) / (∫ t : ℝ, Real.exp (-Omega * t ^ 2))) -
      1 / (2 * Omega) =
      (1 / 2) * ((if x = y then (1 : ℝ) else 0) / dV) := by
  have hvar : (∫ t : ℝ, t ^ 2 * Real.exp (-Omega * t ^ 2)) /
      (∫ t : ℝ, Real.exp (-Omega * t ^ 2)) = 1 / (2 * Omega) := by
    rw [integral_sq_mul_exp_neg_mul_sq hOm, integral_gaussian,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (div_pos Real.pi_pos hOm)).ne']
  exact ⟨hvar, by rw [hvar]; ring⟩

/-- Concrete non-vacuous `d`-dimensional periodic lattice divergence on `(Fin L)^d`:
for every `d : ℕ` and `L ≥ 1` (`[NeZero L]`), the forward-difference divergence
`(D_lat F)(x) = ∑_μ (F(μ, x + e_μ) - F(μ, x))` has image equal to the exact zero-sum hyperplane
`{q | ∑ x, q x = 0}` (`periodicLatticeDiv_range_iff`), realizing the `im D = 1^⊥` hypothesis of
Case I and Case II on `d`-dimensional periodic lattices (in particular `d = 4, L ≥ 2`). -/
def periodicLatticeDiv (d L : ℕ) [NeZero L]
    (F : Fin d × (Fin d → Fin L) → ℝ) (x : Fin d → Fin L) : ℝ :=
  ∑ μ : Fin d, (F (μ, Function.update x μ (x μ + 1)) - F (μ, x))

/-- Exact image characterization of `periodicLatticeDiv d L`:
for every `d : ℕ` and `L ≥ 1` (`[NeZero L]`), `q ∈ im(D_lat) ↔ ∑ x, q x = 0`. -/
theorem periodicLatticeDiv_range_iff (d L : ℕ) [NeZero L] :
    ∀ q : (Fin d → Fin L) → ℝ,
      (∃ F : Fin d × (Fin d → Fin L) → ℝ, periodicLatticeDiv d L F = q) ↔
        ∑ x : Fin d → Fin L, q x = 0 := by
  intro q
  constructor
  · rintro ⟨F, rfl⟩
    simp only [periodicLatticeDiv]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro μ _
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    let shift : (Fin d → Fin L) ≃ (Fin d → Fin L) :=
      { toFun := fun x => Function.update x μ (x μ + 1)
        invFun := fun x => Function.update x μ (x μ - 1)
        left_inv := fun x => by
          ext ν; by_cases h : ν = μ
          · subst h; simp
          · simp [Function.update_of_ne h]
        right_inv := fun x => by
          ext ν; by_cases h : ν = μ
          · subst h; simp
          · simp [Function.update_of_ne h] }
    exact Fintype.sum_equiv shift _ _ fun _ => rfl
  · intro hsum
    -- Every single-step dipole `δ_y - δ_{y + e_μ}` lies in `im(D_lat)` via `F = -δ_{(μ, y)}`.
    have hstep : ∀ (μ : Fin d) (y : Fin d → Fin L),
        ∃ F : Fin d × (Fin d → Fin L) → ℝ,
          periodicLatticeDiv d L F =
            fun x => (if x = y then (1 : ℝ) else 0) -
              (if x = Function.update y μ (y μ - 1) then 1 else 0) := by
      intro μ y
      let F : Fin d × (Fin d → Fin L) → ℝ := fun p => if p = (μ, y) then -1 else 0
      refine ⟨F, funext fun x => ?_⟩
      simp only [periodicLatticeDiv, F]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      have hrest : ∑ ν ∈ Finset.univ.erase μ,
          ((if (ν, Function.update x ν (x ν + 1)) = (μ, y) then (-1 : ℝ) else 0) -
            (if (ν, x) = (μ, y) then -1 else 0)) = 0 := by
        apply Finset.sum_eq_zero
        intro ν hν
        have hne : ν ≠ μ := Finset.ne_of_mem_erase hν
        simp [Prod.mk.injEq, hne]
      rw [hrest, add_zero]
      have h1 : (Function.update x μ (x μ + 1) = y) ↔ (x = Function.update y μ (y μ - 1)) := by
        constructor
        · intro h; funext ν
          by_cases hν : ν = μ
          · subst hν
            have hval := congrFun h ν
            simp only [Function.update_self] at hval ⊢
            rw [← hval, add_sub_cancel_right]
          · have hval := congrFun h ν
            simp only [Function.update_of_ne hν] at hval ⊢
            exact hval
        · intro h; subst h; funext ν
          by_cases hν : ν = μ
          · subst hν; simp
          · simp [Function.update_of_ne hν]
      simp only [Prod.mk.injEq, true_and, h1]
      split_ifs <;> ring
    -- Any site `x` is connected to `0` by finitely many coordinate steps, so `δ_x - δ_0 ∈ im(D_lat)`.
    have hdipole : ∀ x : Fin d → Fin L,
        ∃ F : Fin d × (Fin d → Fin L) → ℝ,
          periodicLatticeDiv d L F =
            fun z => (if z = x then (1 : ℝ) else 0) - (if z = 0 then 1 else 0) := by
      have hlin_add : ∀ {f1 f2 : (Fin d → Fin L) → ℝ},
          (∃ F, periodicLatticeDiv d L F = f1) →
          (∃ F, periodicLatticeDiv d L F = f2) →
          ∃ F, periodicLatticeDiv d L F = fun z => f1 z + f2 z := by
        rintro f1 f2 ⟨F1, h1⟩ ⟨F2, h2⟩
        refine ⟨fun p => F1 p + F2 p, funext fun z => ?_⟩
        rw [← h1, ← h2]
        simp only [periodicLatticeDiv, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro μ _; ring
      -- Induction on total `Fin.val` sum `∑ μ, (x μ).val`.
      have haux : ∀ (n : ℕ) (x : Fin d → Fin L), (∑ μ : Fin d, (x μ).val) = n →
          ∃ F : Fin d × (Fin d → Fin L) → ℝ,
            periodicLatticeDiv d L F =
              fun z => (if z = x then (1 : ℝ) else 0) - (if z = 0 then 1 else 0) := by
        intro n
        induction n with
        | zero =>
          intro x hx
          have hx0 : x = 0 := by
            funext μ
            have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hx μ
              (Finset.mem_univ μ)
            exact Fin.ext (by simpa using h0)
          subst hx0
          refine ⟨0, funext fun z => ?_⟩
          simp [periodicLatticeDiv]
        | succ n ih =>
          intro x hx
          have hex : ∃ μ : Fin d, 0 < (x μ).val := by
            by_contra hall
            push Not at hall
            have h0 : ∑ μ : Fin d, (x μ).val = 0 :=
              Finset.sum_eq_zero fun μ _ => Nat.eq_zero_of_le_zero (hall μ)
            omega
          obtain ⟨μ, hμ⟩ := hex
          let x' : Fin d → Fin L := Function.update x μ (x μ - 1)
          have hx'val : (x' μ).val = (x μ).val - 1 := by
            simp only [x', Function.update_self]
            have hlt : 1 < L := by
              have := (x μ).isLt; omega
            have h1' : (1 : Fin L).val = 1 := Nat.mod_eq_of_lt hlt
            rw [Fin.sub_def]
            change ((L - (1 : Fin L).val) + (x μ).val) % L = (x μ).val - 1
            rw [h1']
            have hrew : L - 1 + (x μ).val = ((x μ).val - 1) + L := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := (x μ).isLt; omega)]
          have hsum' : ∑ ν : Fin d, (x' ν).val = n := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)] at hx ⊢
            have herase : ∑ ν ∈ Finset.univ.erase μ, (x' ν).val =
                ∑ ν ∈ Finset.univ.erase μ, (x ν).val := by
              apply Finset.sum_congr rfl
              intro ν hν
              simp only [x', Function.update_of_ne (Finset.ne_of_mem_erase hν)]
            rw [herase, hx'val]
            omega
          obtain ⟨F1, hF1⟩ := hstep μ x
          obtain ⟨F2, hF2⟩ := ih x' hsum'
          obtain ⟨F, hF⟩ := hlin_add ⟨F1, hF1⟩ ⟨F2, hF2⟩
          refine ⟨F, ?_⟩
          rw [hF]; funext z; simp only [x']; ring
      intro x
      exact haux (∑ μ : Fin d, (x μ).val) x rfl
    choose Fdip hFdip using hdipole
    refine ⟨fun p => ∑ x : Fin d → Fin L, q x * Fdip x p, funext fun z => ?_⟩
    simp only [periodicLatticeDiv]
    have hswap : ∑ μ : Fin d,
        ((∑ x : Fin d → Fin L, q x * Fdip x (μ, Function.update z μ (z μ + 1))) -
          (∑ x : Fin d → Fin L, q x * Fdip x (μ, z))) =
        ∑ x : Fin d → Fin L, q x * periodicLatticeDiv d L (Fdip x) z := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      simp only [periodicLatticeDiv, Finset.mul_sum]
    rw [hswap]
    simp_rw [hFdip, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hz : z = 0
    · subst hz; simp [hsum]
    · simp [hz]

/-- Continuum momentum-space transverse-regulated quadratic operator
`2 (p_μ p_ν + ε δ_{μν})` for `S_ε[L] = ∫ d^d x [(∂_μ L_μ)² + ε L²]` in any dimension `d : ℕ`. -/
def momOpEps {d : ℕ} (p : Fin d → ℝ) (eps : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun μ ν => 2 * (p μ * p ν + if μ = ν then eps else 0)

/-- Continuum momentum-space propagator
`Ĝ^(ε)_{νρ}(p) = (1 / (2 ε)) (δ_{νρ} - p_ν p_ρ / (‖p‖² + ε))`. -/
def momPropEps {d : ℕ} (p : Fin d → ℝ) (eps : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun ν ρ =>
    (1 / (2 * eps)) * ((if ν = ρ then (1 : ℝ) else 0) - p ν * p ρ / (dotProduct p p + eps))

/-- Exact momentum-space inverse and `d`-independent longitudinal contact term (`1/2`):
for every dimension `d : ℕ`, every `p : Fin d → ℝ`, and `ε > 0`:
(1) `momOpEps p ε * momPropEps p ε = 1`;
(2) `∑_{ν,ρ} p_ν p_ρ Ĝ^(ε)_{νρ}(p) = (1 / 2) (‖p‖² / (‖p‖² + ε))`;
(3) for every `p ≠ 0` (non-vacuous for `d ≥ 1`), `lim_{ε → 0⁺} ∑_{ν,ρ} p_ν p_ρ Ĝ^(ε)_{νρ}(p) = 1 / 2`,
    completely independent of dimension `d` (refuting the dimension-dependent factor `4` in `#EQ-93`). -/
theorem momPropEps_inverse_and_limit {d : ℕ} (p : Fin d → ℝ) :
    (∀ eps : ℝ, 0 < eps →
      momOpEps p eps * momPropEps p eps = 1 ∧
      ∑ ν : Fin d, ∑ ρ : Fin d, p ν * p ρ * momPropEps p eps ν ρ =
        (1 / 2) * (dotProduct p p / (dotProduct p p + eps))) ∧
    (p ≠ 0 →
      Tendsto
        (fun eps : ℝ => ∑ ν : Fin d, ∑ ρ : Fin d, p ν * p ρ * momPropEps p eps ν ρ)
        (𝓝[>] 0)
        (𝓝 (1 / 2 : ℝ))) := by
  have hpp_nonneg : 0 ≤ dotProduct p p := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h1 : ∀ eps : ℝ, 0 < eps →
      momOpEps p eps * momPropEps p eps = 1 ∧
      ∑ ν : Fin d, ∑ ρ : Fin d, p ν * p ρ * momPropEps p eps ν ρ =
        (1 / 2) * (dotProduct p p / (dotProduct p p + eps)) := by
    intro eps heps
    have hden : 0 < dotProduct p p + eps := by linarith
    constructor
    · ext μ ρ
      simp only [momOpEps, momPropEps, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
      have hsum : ∑ ν : Fin d,
          2 * (p μ * p ν + if μ = ν then eps else 0) *
            ((1 / (2 * eps)) * ((if ν = ρ then 1 else 0) - p ν * p ρ / (dotProduct p p + eps))) =
          (1 / eps) * (p μ * p ρ - p μ * p ρ * dotProduct p p / (dotProduct p p + eps) +
            (if μ = ρ then eps else 0) - eps * p μ * p ρ / (dotProduct p p + eps)) := by
        have hrew : ∀ ν : Fin d,
            2 * (p μ * p ν + if μ = ν then eps else 0) *
              ((1 / (2 * eps)) * ((if ν = ρ then 1 else 0) - p ν * p ρ / (dotProduct p p + eps))) =
            (1 / eps) * ((p μ * p ν * (if ν = ρ then 1 else 0) -
              p μ * p ρ * (p ν * p ν) / (dotProduct p p + eps)) +
              ((if μ = ν then eps else 0) * (if ν = ρ then 1 else 0) -
              (if μ = ν then eps else 0) * (p ν * p ρ) / (dotProduct p p + eps))) := by
          intro ν; field_simp [heps.ne']
        simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        have hs1 : ∑ ν : Fin d, p μ * p ν * (if ν = ρ then (1 : ℝ) else 0) = p μ * p ρ := by
          simp
        have hs2 : ∑ ν : Fin d, p μ * p ρ * (p ν * p ν) / (dotProduct p p + eps) =
            p μ * p ρ * dotProduct p p / (dotProduct p p + eps) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; rfl
        have hs3 : ∑ ν : Fin d, (if μ = ν then eps else 0) * (if ν = ρ then (1 : ℝ) else 0) =
            if μ = ρ then eps else 0 := by
          simp
        have hs4 : ∑ ν : Fin d, (if μ = ν then eps else 0) * (p ν * p ρ) / (dotProduct p p + eps) =
            eps * p μ * p ρ / (dotProduct p p + eps) := by
          rw [← Finset.sum_div]
          have : ∑ ν : Fin d, (if μ = ν then eps else 0) * (p ν * p ρ) = eps * (p μ * p ρ) := by
            simp
          rw [this]; ring
        rw [hs1, hs2, hs3, hs4]; ring
      rw [hsum]
      split_ifs with hmr
      · field_simp [heps.ne', hden.ne']; ring
      · field_simp [heps.ne', hden.ne']; ring
    · simp only [momPropEps, Matrix.of_apply]
      have hinner : ∀ ν : Fin d,
          ∑ ρ : Fin d, p ν * p ρ *
            ((1 / (2 * eps)) * ((if ν = ρ then (1 : ℝ) else 0) -
              p ν * p ρ / (dotProduct p p + eps))) =
          (1 / (2 * eps)) * (p ν * p ν - (p ν * p ν) * dotProduct p p / (dotProduct p p + eps)) := by
        intro ν
        have hrew : ∀ ρ : Fin d,
            p ν * p ρ * ((1 / (2 * eps)) *
              ((if ν = ρ then (1 : ℝ) else 0) - p ν * p ρ / (dotProduct p p + eps))) =
            (1 / (2 * eps)) * (p ν * p ρ * (if ν = ρ then 1 else 0) -
              (p ν * p ν) * (p ρ * p ρ) / (dotProduct p p + eps)) := by
          intro ρ; ring
        simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1
        have hs1 : ∑ ρ : Fin d, p ν * p ρ * (if ν = ρ then (1 : ℝ) else 0) = p ν * p ν := by
          simp
        have hs2 : ∑ ρ : Fin d, (p ν * p ν) * (p ρ * p ρ) / (dotProduct p p + eps) =
            (p ν * p ν) * dotProduct p p / (dotProduct p p + eps) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; rfl
        rw [hs1, hs2]
      simp_rw [hinner, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.sum_mul]
      change (1 / (2 * eps)) * (dotProduct p p - dotProduct p p * dotProduct p p / (dotProduct p p + eps)) = _
      field_simp [heps.ne', hden.ne']
      ring
  refine ⟨h1, ?_⟩
  intro hp
  have hpp_pos : 0 < dotProduct p p := by
    have hex : ∃ i : Fin d, p i ≠ 0 := by
      by_contra hall; push Not at hall; exact hp (funext hall)
    obtain ⟨i, hi⟩ := hex
    calc 0 < p i * p i := mul_self_pos.mpr hi
      _ ≤ ∑ j : Fin d, p j * p j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (p j)) (Finset.mem_univ i)
  have hev : (fun eps : ℝ => ∑ ν : Fin d, ∑ ρ : Fin d, p ν * p ρ * momPropEps p eps ν ρ) =ᶠ[𝓝[>] 0]
      fun eps : ℝ => (1 / 2) * (dotProduct p p / (dotProduct p p + eps)) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact (h1 eps heps).2
  refine (tendsto_congr' hev).mpr ?_
  have hden0 : dotProduct p p + 0 ≠ 0 := by rw [add_zero]; exact hpp_pos.ne'
  have hcont : Tendsto (fun eps : ℝ => (1 / 2) * (dotProduct p p / (dotProduct p p + eps)))
      (𝓝[>] 0) (𝓝 ((1 / 2) * (dotProduct p p / (dotProduct p p + 0)))) :=
    Tendsto.mono_left
      (ContinuousAt.tendsto (continuousAt_const.mul
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) hden0)))
      nhdsWithin_le_nhds
  rw [add_zero, div_self hpp_pos.ne', mul_one] at hcont
  exact hcont

/-- Exact field rescaling implied by `S[L] = ∫ (∂_μ L_μ)²` (`#EQ-94`):
since `⟨(∂·L)(x)(∂·L)(y)⟩` has universal contact coefficient `1/2`, setting `L_μ = α K_μ` (`α > 0`)
gives contact coefficient `1 / (2 α²)` for `∂·K`; matching `χ > 0` yields `α = 1 / √(2 χ)`. -/
theorem rescaling_iff_from_true_correlator {alpha chi : ℝ} (ha : 0 < alpha) (hc : 0 < chi) :
    1 / (2 * alpha ^ 2) = chi ↔ alpha = 1 / Real.sqrt (2 * chi) := by
  have h2c : 0 < 2 * chi := by positivity
  have hsq : Real.sqrt (2 * chi) ^ 2 = 2 * chi := Real.sq_sqrt h2c.le
  constructor
  · intro h
    have hsq_a : alpha ^ 2 = (1 / Real.sqrt (2 * chi)) ^ 2 := by
      rw [div_pow, one_pow, hsq]
      have hmul : 1 = chi * (2 * alpha ^ 2) := (div_eq_iff (by positivity)).mp h
      field_simp [hc.ne']
      linarith
    have hpos_r : 0 < 1 / Real.sqrt (2 * chi) := by positivity
    nlinarith [sq_abs alpha, sq_abs (1 / Real.sqrt (2 * chi))]
  · intro h
    rw [h, div_pow, one_pow, hsq]
    field_simp [hc.ne']

/-- Refutation of the printed rescaling `L_μ = 2 K_μ / √χ` (`Ai:2024cnp#EQ-94`, L1079) and
contact coefficient `4` (`#EQ-93`, L1070):
for `χ > 0`, inserting `α_paper = 2 / √χ` into the exact Gaussian contact coefficient `1 / (2 α²)`
gives `χ / 8 ≠ χ` (factor-of-`8` discrepancy matching `4 / (1/2) = 8`, and
`α_paper / α_true = 2 √2`). -/
theorem printed_rescaling_discrepancy {chi : ℝ} (hc : 0 < chi) :
    let alpha_paper := 2 / Real.sqrt chi
    let alpha_true := 1 / Real.sqrt (2 * chi)
    1 / (2 * alpha_paper ^ 2) = chi / 8 ∧
    1 / (2 * alpha_paper ^ 2) ≠ chi ∧
    alpha_paper / alpha_true = 2 * Real.sqrt 2 ∧
    (4 : ℝ) / (1 / 2) = 8 := by
  intro alpha_paper alpha_true
  have hsq_c : Real.sqrt chi ^ 2 = chi := Real.sq_sqrt hc.le
  have hsq_2c : Real.sqrt (2 * chi) = Real.sqrt 2 * Real.sqrt chi :=
    Real.sqrt_mul (by norm_num) chi
  have h1 : 1 / (2 * alpha_paper ^ 2) = chi / 8 := by
    simp only [alpha_paper, div_pow, hsq_c]
    field_simp [hc.ne']
    ring
  have h2 : 1 / (2 * alpha_paper ^ 2) ≠ chi := by
    rw [h1]; intro h; linarith
  have h3 : alpha_paper / alpha_true = 2 * Real.sqrt 2 := by
    simp only [alpha_paper, alpha_true, hsq_2c]
    have hsc : Real.sqrt chi ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    field_simp [hsc]
  exact ⟨h1, h2, h3, by norm_num⟩

/-- Algebraic rescaling equivalence for the alternative normalization
`S_alt[L] = (1/2) ∫ (∂_μ L_μ)²` (which corresponds to contact coefficient `1`):
for `α > 0` and `χ > 0`, `1 / α² = χ ↔ α = 1 / √χ`. -/
theorem alt_action_rescaling_iff {alpha chi : ℝ} (ha : 0 < alpha) (hc : 0 < chi) :
    1 / alpha ^ 2 = chi ↔ alpha = 1 / Real.sqrt chi := by
  have hsq : Real.sqrt chi ^ 2 = chi := Real.sq_sqrt hc.le
  constructor
  · intro h
    have hsq_a : alpha ^ 2 = (1 / Real.sqrt chi) ^ 2 := by
      rw [div_pow, one_pow, hsq]
      have hmul : 1 = chi * alpha ^ 2 := (div_eq_iff (by positivity)).mp h
      field_simp [hc.ne']
      linarith
    have hpos_r : 0 < 1 / Real.sqrt chi := by positivity
    nlinarith
  · intro h
    rw [h, div_pow, one_pow, hsq]
    field_simp [hc.ne']

/-! ============================================================================
## Section 5: Headline `ProvenanceRecord`s (verbatim match to `claims.yaml`)
============================================================================ -/

/-- Headline provenance record for `Ai:2024cnp#EQ-60` (`eq:LC`, `cpconservation.tex` L757–760). -/
def eq60_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-60"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.chiralPotential_secondDeriv_zero"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 757
    lineEnd := 760
    latexLabel := some "eq:LC"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-47"]
  validityLimits := ["Ai:2024cnp#LIMIT-33"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-61` (`chiral:condensate`, L771–778). -/
def eq61_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-61"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.kinetic_normalization_exact"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 771
    lineEnd := 778
    latexLabel := some "chiral:condensate"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-49"]
  validityLimits := ["Ai:2024cnp#LIMIT-32"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-62` (`eq:meson:masses`, L780–785). -/
def eq62_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-62"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.etaPrime_det_factor_is_eight_not_sixteen"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 780
    lineEnd := 785
    latexLabel := some "eq:meson:masses"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-49"]
  validityLimits := ["Ai:2024cnp#LIMIT-33", "Ai:2024cnp#LIMIT-34"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#LIMIT-37` (`cpconservation.tex` L858). -/
def limit37_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-37"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.hierarchy_dimensional_consistency"
  kind := .validityLimit
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 858
    lineEnd := 858
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-49"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-70` (`eq:VacuumCHPT`, L853–861). -/
def eq70_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-70"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.vacuumCHPT_exact"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 853
    lineEnd := 861
    latexLabel := some "eq:VacuumCHPT"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-49"]
  validityLimits := ["Ai:2024cnp#LIMIT-37"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#CLAIM-104` (`cpconservation.tex` L862). -/
def claim104_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-104"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.neutral_mixing_criterion"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 862
    lineEnd := 862
    latexLabel := none
  }
  assumptions := []
  validityLimits := ["Ai:2024cnp#LIMIT-37"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-88` (`S:KL`, L1039–1043). -/
def eq88_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-88"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.gaussian_div_correlator_tendsto"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1039
    lineEnd := 1043
    latexLabel := some "S:KL"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-68"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-89` (`cpconservation.tex` L1044–1048). -/
def eq89_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-89"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.divAction_first_variation"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1044
    lineEnd := 1048
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-68"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-92` (`eq:100`, L1062–1066). -/
def eq92_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-92"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.no_distributional_solution_ge_two"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1062
    lineEnd := 1066
    latexLabel := some "eq:100"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-69"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-93` (`qq:EFT`, L1067–1073). -/
def eq93_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-93"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.gaussian_div_correlator_fixed_flux"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1067
    lineEnd := 1073
    latexLabel := some "qq:EFT"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-69", "Ai:2024cnp#ASSUMP-70"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record for `Ai:2024cnp#EQ-94` (`cpconservation.tex` L1077–1080). -/
def eq94_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-94"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_198.rescaling_iff_from_true_correlator"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1077
    lineEnd := 1080
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-71"]
  validityLimits := ["Ai:2024cnp#LIMIT-46"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }


end
end LeanHEP.Topics.StrongCP.Extensions.T001_198
