/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_160
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# BPST zero mode against the Euclidean Dirac operator and finite-dimensional complex-mass resolvent

Formalizes the four checks of `T001-162` against Ai:2020ptm (`CPlimits.tex` L475–510,
L580–630, `Ai:2020ptm#EQ-22`) and Ai:2024cnp (`cpconservation.tex` L409–416,
`Ai:2024cnp#EQ-03`):

1. **Euclidean Weyl-basis Dirac matrices** (`CPlimits.tex` L478–487): verifies
   `{γ_m, γ_n} = 2 δ_{mn} I₄`, Hermiticity `γ_m† = γ_m`, anticommutation with
   `γ⁵ = diag(-I₂, I₂)`, chiral projectors `P_L = (1 - γ⁵)/2`, `P_R = (1 + γ⁵)/2`,
   and the ordered product `γ₁ γ₂ γ₃ γ₄ = -γ⁵` (opposite sign to `CPlimits.tex` L542).
2. **Pointwise Dirac equation in both BPST symbol backgrounds** (`T001_160.potential`
   with `s = true` for `η` and `s = false` for `η̄`, covariant derivative `∂_m + c i A_m`):
   for `ρ > 0` and the printed radial spinors `χ₀(x) = ρ u / (π (x² + ρ²)^(3/2))`
   (`u_{α b} = ε_{α b}`), the matched pairs `(η̄, left)` and `(η, right)` solve
   `D̸ Ψ = 0` pointwise for the source coupling `c = -1`, while for `c = +1` the Dirac
   action on the printed `(η̄, left)` profile fails to vanish (at `x = e₀`), and
   although the growing profile `(x² + ρ²)^(3/2)` solves both matched Dirac equations
   pointwise, its left-handed spinor is not in `L²(ℝ⁴)`. For `ρ > 0`, the printed
   left-handed spinor is square-integrable on `ℝ⁴` and its 4D radial integral with
   `‖u‖_F² = 2` equals `1`.
3. **Absence of opposite-chirality radial solutions**: for `ρ > 0`, any nonzero
   coupling `c ≠ 0` (including both `c = -1` and `c = +1`), and any `f : ℝ → ℂ`
   differentiable on `(0, ∞)`, a mismatched radial spinor (`(η, left)` or `(η̄, right)`)
   solving `D̸ Ψ = 0` on `ℝ⁴` satisfies `f u = 0` for all `u > 0`.
4. **Finite-dimensional complex-mass resolvent** (`ChiralDiracModel`): for an
   anti-Hermitian `D` anticommuting with a self-adjoint involution `G` on a complete
   finite-dimensional complex inner product space with 1D chiral kernel
   `ker D = span{v₀}` (`‖v₀‖ = 1`), `G v₀ = s v₀` (`s = ±1`), for all real `m, α ∈ ℝ`
   the operator `M(m, α) = D + m (cos α · 1 + i sin α · G)` satisfies
   `‖M(m, α) x‖² = ‖D x‖² + m² ‖x‖²` and is bijective iff `m ≠ 0`. For all real
   `m ≠ 0` and `α ∈ ℝ`, `massInv` isolates the genuine simple pole `(m e^{i s α})⁻¹ P₀`
   (nonzero numerator `P₀` since `‖v₀‖ = 1`; `(m e^{-i α})⁻¹ P₀` for `s = -1`, matching
   `Ai:2024cnp#EQ-03` and `Ai:2020ptm#EQ-22`; note totalized `poleTerm 0 α = 0` via
   `0⁻¹ = 0`) and satisfies the uniform error bound
   `‖M(m, α)⁻¹ - (m e^{i s α})⁻¹ P₀ - D_⊥⁻¹‖ ≤ |m| ‖D_⊥⁻¹‖²`. Non-vacuity is witnessed
   by an explicit 3D instance (for `ω ≠ 0`).

The continuum index count of zero modes and the nonzero continuum Dirac spectrum remain
outside this formalization.

Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_162

noncomputable section

open Complex Matrix MeasureTheory Filter Topology Set
open scoped BigOperators InnerProductSpace
open LeanHEP.Topics.StrongCP.Extensions.T001_160

/-! ## Part 1: Euclidean Weyl-basis Dirac matrices -/

/-- The three `2 × 2` Pauli matrices `τ₁, τ₂, τ₃`. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -I; I, 0]
  | 2 => !![1, 0; 0, -1]

/-- Euclidean `σ_m = (τ₁, τ₂, τ₃, i I₂)` (`CPlimits.tex` L487). -/
def sigmaE : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauli 0
  | 1 => pauli 1
  | 2 => pauli 2
  | 3 => !![I, 0; 0, I]

/-- Euclidean `σ̄_m = (τ₁, τ₂, τ₃, -i I₂)` (`CPlimits.tex` L487). -/
def sigmaBarE : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauli 0
  | 1 => pauli 1
  | 2 => pauli 2
  | 3 => !![-I, 0; 0, -I]

/-- Build a `4 × 4` block matrix from four `2 × 2` blocks. -/
def block4 (A B C D : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else B ⟨i.val, hi⟩ ⟨j.val - 2, by omega⟩
    else
      if hj : j.val < 2 then C ⟨i.val - 2, by omega⟩ ⟨j.val, hj⟩
      else D ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

theorem block4_mul (A B C D E F G H : Matrix (Fin 2) (Fin 2) ℂ) :
    block4 A B C D * block4 E F G H =
      block4 (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

theorem block4_add (A B C D E F G H : Matrix (Fin 2) (Fin 2) ℂ) :
    block4 A B C D + block4 E F G H = block4 (A + E) (B + F) (C + G) (D + H) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4]

theorem block4_conjTranspose (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (block4 A B C D)ᴴ = block4 Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4, Matrix.conjTranspose_apply]

theorem block4_neg (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    -block4 A B C D = block4 (-A) (-B) (-C) (-D) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4]

theorem block4_smul (z : ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    z • block4 A B C D = block4 (z • A) (z • B) (z • C) (z • D) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4]

theorem block4_one : block4 1 0 0 1 = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4]

theorem block4_zero : block4 0 0 0 0 = (0 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block4]

/-- Euclidean Weyl-basis Dirac matrices `γ_m^E` (`CPlimits.tex` L478–481). -/
def gammaE (m : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  block4 0 ((-I) • sigmaE m) (I • sigmaBarE m) 0

/-- Chiral matrix `γ⁵ = diag(-I₂, I₂)` (`CPlimits.tex` L482–485). -/
def gamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  block4 (-1) 0 0 1

/-- Left- and right-handed chiral projectors `P_L = (1 - γ⁵)/2`, `P_R = (1 + γ⁵)/2`. -/
def projL : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (1 - gamma5)
def projR : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (1 + gamma5)

/-- Fundamental `SU(2)` generators `T^a = τ^a / 2` (`CPlimits.tex` L496). -/
def su2Gen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • pauli a

theorem pauli_hermitian (a : Fin 3) : (pauli a)ᴴ = pauli a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.conjTranspose_apply]

theorem sigmaE_conjTranspose (m : Fin 4) : (sigmaE m)ᴴ = sigmaBarE m := by
  fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigmaE, sigmaBarE, pauli, Matrix.conjTranspose_apply]

theorem sigmaBarE_conjTranspose (m : Fin 4) : (sigmaBarE m)ᴴ = sigmaE m := by
  fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigmaE, sigmaBarE, pauli, Matrix.conjTranspose_apply]

theorem sigmaE_mul_sigmaBarE_add (m n : Fin 4) :
    sigmaE m * sigmaBarE n + sigmaE n * sigmaBarE m =
      (2 : ℂ) • (if m = n then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) := by
  fin_cases m <;> fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigmaE, sigmaBarE, pauli] <;> norm_num

theorem sigmaBarE_mul_sigmaE_add (m n : Fin 4) :
    sigmaBarE m * sigmaE n + sigmaBarE n * sigmaE m =
      (2 : ℂ) • (if m = n then (1 : Matrix (Fin 2) (Fin 2) ℂ) else 0) := by
  fin_cases m <;> fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigmaE, sigmaBarE, pauli] <;> norm_num

theorem su2Gen_comm (a b : Fin 3) :
    su2Gen a * su2Gen b - su2Gen b * su2Gen a =
      I • ∑ c : Fin 3, (epsilon3 a b c : ℂ) • su2Gen c := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Gen, pauli, epsilon3, spatialEntry, Fin.sum_univ_three] <;> ring_nf <;> norm_num [I_sq]

theorem su2Gen_trace (a b : Fin 3) :
    Matrix.trace (su2Gen a * su2Gen b) = if a = b then (1 / 2 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [su2Gen, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      mul_left_comm, mul_assoc] <;>
    norm_num

theorem gammaE_mul (m n : Fin 4) :
    gammaE m * gammaE n = block4 (sigmaE m * sigmaBarE n) 0 0 (sigmaBarE m * sigmaE n) := by
  simp only [gammaE, block4_mul, mul_zero, zero_mul, add_zero, zero_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : (-I : ℂ) * I = 1 := by simp
  have h2 : (I : ℂ) * (-I) = 1 := by simp
  rw [h1, h2, one_smul, one_smul]

theorem gammaE_clifford (m n : Fin 4) :
    gammaE m * gammaE n + gammaE n * gammaE m =
      (2 : ℂ) • (if m = n then (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0) := by
  rw [gammaE_mul, gammaE_mul, block4_add, zero_add,
    sigmaE_mul_sigmaBarE_add, sigmaBarE_mul_sigmaE_add]
  split_ifs
  · rw [← block4_one, block4_smul, smul_zero]
  · rw [smul_zero, block4_zero, smul_zero]

theorem gammaE_hermitian (m : Fin 4) : (gammaE m)ᴴ = gammaE m := by
  rw [gammaE, block4_conjTranspose, conjTranspose_zero, conjTranspose_smul, conjTranspose_smul,
    sigmaE_conjTranspose, sigmaBarE_conjTranspose]
  simp

theorem gamma5_hermitian : gamma5ᴴ = gamma5 := by
  rw [gamma5, block4_conjTranspose, conjTranspose_zero, conjTranspose_neg, conjTranspose_one]

theorem gamma5_sq : gamma5 * gamma5 = 1 := by
  rw [gamma5, block4_mul]
  simp [block4_one]

theorem gammaE_anticomm_gamma5 (m : Fin 4) :
    gammaE m * gamma5 + gamma5 * gammaE m = 0 := by
  rw [gammaE, gamma5, block4_mul, block4_mul, block4_add]
  simp [block4_zero]

/-- Ordered product of the printed Euclidean matrices equals `-γ⁵` (opposite sign to `CPlimits.tex` L542). -/
theorem gammaE_ordered_prod :
    gammaE 0 * gammaE 1 * gammaE 2 * gammaE 3 = -gamma5 := by
  rw [mul_assoc (gammaE 0 * gammaE 1), gammaE_mul, gammaE_mul, block4_mul]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  rw [gamma5, block4_neg]
  congr 1 <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaE, sigmaBarE, pauli, Matrix.mul_apply, Fin.sum_univ_two])

theorem projL_eq_block4 : projL = block4 1 0 0 0 := by
  rw [projL, ← block4_one, gamma5, sub_eq_add_neg, block4_neg, block4_add, block4_smul]
  congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)

theorem projR_eq_block4 : projR = block4 0 0 0 1 := by
  rw [projR, ← block4_one, gamma5, block4_add, block4_smul]
  congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num)

theorem projL_sq : projL * projL = projL := by
  rw [projL_eq_block4, block4_mul]; simp

theorem projR_sq : projR * projR = projR := by
  rw [projR_eq_block4, block4_mul]; simp

theorem projL_add_projR : projL + projR = 1 := by
  simp [projL_eq_block4, projR_eq_block4, block4_add, block4_one]

theorem projL_mul_projR : projL * projR = 0 := by
  rw [projL_eq_block4, projR_eq_block4, block4_mul]; simp [block4_zero]

theorem gamma5_mul_projL : gamma5 * projL = -projL := by
  rw [gamma5, projL_eq_block4, block4_mul, block4_neg]; simp

theorem gamma5_mul_projR : gamma5 * projR = projR := by
  rw [gamma5, projR_eq_block4, block4_mul]; simp

/-! ## Part 2 & 3: Pointwise Dirac operator on radial chiral spinors in BPST backgrounds -/

/-- Antisymmetric spinor-colour coupling matrix `u^{α b} = ε^{α b}` with `u^{0 1} = 1` (`CPlimits.tex` L598). -/
def uMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Fundamental-representation `SU(2)` BPST gauge potential `A_m(x) = ∑_a A_m^a(x) (τ^a / 2)`
for symbol `s` (`true` = unbarred `η`, `false` = barred `η̄`) and size `ρ`. -/
def gaugeField (s : Bool) (ρ : ℝ) (m : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, (T001_160.potential s ρ a m x : ℂ) • su2Gen a

/-- Factor out `(x² + ρ²)⁻¹` from `gaugeField` to expose the linear polynomial numerator. -/
theorem gaugeField_eq (s : Bool) (ρ : ℝ) (m : Fin 4) (x : Fin 4 → ℝ) :
    gaugeField s ρ m x =
      (((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)⁻¹) •
        ∑ a : Fin 3, (T001_160.symbolRow s a m x : ℂ) • pauli a := by
  unfold gaugeField su2Gen T001_160.potential T001_160.rowPotential T001_160.symbolRow
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- Entrywise partial derivative of a `4 × 2` spinor-colour field along coordinate `m`. -/
def partialSpinor (Ψ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 2) ℂ) (m : Fin 4)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun α b => deriv (fun t : ℝ => Ψ (x + t • Pi.single m 1) α b) 0

/-- Euclidean Dirac operator `∑_m γ_m (∂_m Ψ + c i A_m · Ψ)` acting on a `4 × 2`
fundamental-colour spinor field (`A_m` acts on the colour index via right multiplication by `A_mᵀ`).
The source convention `D_m = ∂_m - i A_m` (`CPlimits.tex` L490, L580) is `c = -1`. -/
def diracOp (s : Bool) (c : ℂ) (ρ : ℝ)
    (Ψ : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 2) ℂ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  ∑ m : Fin 4, gammaE m * (partialSpinor Ψ m x + (c * I) • (Ψ x * (gaugeField s ρ m x)ᵀ))

/-- Embed a `2 × 2` matrix into the upper (left-handed) or lower (right-handed) block of a `4 × 2` spinor. -/
def upperSpinor (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun α b => if h : α.val < 2 then X ⟨α.val, h⟩ b else 0

def lowerSpinor (Y : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun α b => if h : α.val < 2 then 0 else Y ⟨α.val - 2, by omega⟩ b

/-- Left-handed and right-handed radial spinors of the printed form `f(x²) u`. -/
def leftSpinor (f : ℝ → ℂ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  upperSpinor (f (T001_160.normSq x) • uMat)

def rightSpinor (f : ℝ → ℂ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 2) ℂ :=
  lowerSpinor (f (T001_160.normSq x) • uMat)

/-- Printed radial profile `ρ / (π (u + ρ²)^(3/2))` (`CPlimits.tex` L596) and general power `(u + ρ²)^p`. -/
def printedProfile (ρ : ℝ) (u : ℝ) : ℂ :=
  ((ρ / (Real.pi * (u + ρ ^ 2) ^ (3 / 2 : ℝ)) : ℝ) : ℂ)

def powerProfile (p ρ : ℝ) (u : ℝ) : ℂ :=
  (((u + ρ ^ 2) ^ p : ℝ) : ℂ)

theorem projL_leftSpinor (f : ℝ → ℂ) (x : Fin 4 → ℝ) :
    projL * leftSpinor f x = leftSpinor f x := by
  rw [projL_eq_block4]
  ext α b; fin_cases α <;> fin_cases b <;>
    simp [block4, leftSpinor, upperSpinor, uMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem projR_rightSpinor (f : ℝ → ℂ) (x : Fin 4 → ℝ) :
    projR * rightSpinor f x = rightSpinor f x := by
  rw [projR_eq_block4]
  ext α b; fin_cases α <;> fin_cases b <;>
    simp [block4, rightSpinor, lowerSpinor, uMat, Matrix.mul_apply, Fin.sum_univ_four]

theorem uMat_mul_pauli_transpose (a : Fin 3) :
    uMat * (pauli a)ᵀ = -(pauli a * uMat) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [uMat, pauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- Contraction of `∑_m σ̄_m u A_mᵀ` in the barred (`s = false`, `η̄`) background:
an exact scalar multiple `(3 i / (x² + ρ²)) (x · σ̄) u`. -/
theorem gauge_contraction_barred_left (ρ : ℝ) (x : Fin 4 → ℝ) :
    (∑ m : Fin 4, sigmaBarE m * (uMat * (gaugeField false ρ m x)ᵀ)) =
      ((3 * I) / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) •
        ((∑ m : Fin 4, (x m : ℂ) • sigmaBarE m) * uMat) := by
  simp_rw [gaugeField_eq, Matrix.transpose_smul, Matrix.mul_smul, ← Finset.smul_sum]
  rw [div_eq_inv_mul, mul_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      T001_160.symbolRow, T001_160.rowEval, T001_160.symbol, T001_160.mixedSign,
      T001_160.spatialEntry, sigmaBarE, pauli, uMat, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] <;>
    norm_num <;> ring_nf <;> simp only [I_sq] <;> ring

/-- Contraction of `∑_m σ_m u A_mᵀ` in the unbarred (`s = true`, `η`) background:
an exact scalar multiple `(3 i / (x² + ρ²)) (x · σ) u`. -/
theorem gauge_contraction_unbarred_right (ρ : ℝ) (x : Fin 4 → ℝ) :
    (∑ m : Fin 4, sigmaE m * (uMat * (gaugeField true ρ m x)ᵀ)) =
      ((3 * I) / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) •
        ((∑ m : Fin 4, (x m : ℂ) • sigmaE m) * uMat) := by
  simp_rw [gaugeField_eq, Matrix.transpose_smul, Matrix.mul_smul, ← Finset.smul_sum]
  rw [div_eq_inv_mul, mul_smul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
      T001_160.symbolRow, T001_160.rowEval, T001_160.symbol, T001_160.mixedSign,
      T001_160.spatialEntry, sigmaE, pauli, uMat, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] <;>
    norm_num <;> ring_nf <;> simp only [I_sq] <;> ring

/-- Mismatched contraction (`s = true`, unbarred `η`, acting via `σ̄_m`): spatial components
carry factor `+i` while the `x₃` (`x₄`) component carries `-3` (not proportional to `x · σ̄`). -/
theorem gauge_contraction_unbarred_left (ρ : ℝ) (x : Fin 4 → ℝ) :
    (∑ m : Fin 4, sigmaBarE m * (uMat * (gaugeField true ρ m x)ᵀ)) =
      (1 / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) •
        (((I * (x 0 : ℂ)) • pauli 0 + (I * (x 1 : ℂ)) • pauli 1 + (I * (x 2 : ℂ)) • pauli 2 -
          (3 * (x 3 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * uMat) := by
  simp_rw [gaugeField_eq, Matrix.transpose_smul, Matrix.mul_smul, ← Finset.smul_sum]
  rw [one_div]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      T001_160.symbolRow, T001_160.rowEval, T001_160.symbol, T001_160.mixedSign,
      T001_160.spatialEntry, sigmaBarE, pauli, uMat, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue] <;>
    norm_num <;> ring_nf <;> simp only [I_sq] <;> ring

/-- Mismatched contraction (`s = false`, barred `η̄`, acting via `σ_m`): spatial components
carry factor `+i` while the `x₃` (`x₄`) component carries `+3` (not proportional to `x · σ`). -/
theorem gauge_contraction_barred_right (ρ : ℝ) (x : Fin 4 → ℝ) :
    (∑ m : Fin 4, sigmaE m * (uMat * (gaugeField false ρ m x)ᵀ)) =
      (1 / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) •
        (((I * (x 0 : ℂ)) • pauli 0 + (I * (x 1 : ℂ)) • pauli 1 + (I * (x 2 : ℂ)) • pauli 2 +
          (3 * (x 3 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * uMat) := by
  simp_rw [gaugeField_eq, Matrix.transpose_smul, Matrix.mul_smul, ← Finset.smul_sum]
  rw [one_div]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      T001_160.symbolRow, T001_160.rowEval, T001_160.symbol, T001_160.mixedSign,
      T001_160.spatialEntry, sigmaE, pauli, uMat, Fin.sum_univ_four, Fin.sum_univ_three,
      Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue];
     norm_num; ring_nf; simp only [I_sq]; ring)

/-- Chain rule for the coordinate derivative of a radial function `x ↦ f (T001_160.normSq x)`. -/
theorem radial_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (T001_160.normSq x)) (m : Fin 4) :
    HasDerivAt (fun t : ℝ => f (T001_160.normSq (x + t • Pi.single m 1)))
      ((2 * (x m : ℂ)) * f') 0 := by
  let e : Fin 4 → ℝ := Pi.single m 1
  have hc (k : Fin 4) : HasDerivAt (fun t : ℝ => (x + t • e) k) (e k) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (e k)).const_add (x k))
  have hq : HasDerivAt (fun t : ℝ => T001_160.normSq (x + t • e)) (2 * x m) 0 := by
    have H := HasDerivAt.fun_sum (u := Finset.univ)
      (fun (k : Fin 4) _ => (hc k).fun_pow 2)
    simpa [T001_160.normSq, e, Pi.single_apply, mul_ite] using H
  have h0 : T001_160.normSq (x + (0 : ℝ) • e) = T001_160.normSq x := by simp
  have hcomp : HasDerivAt (fun t : ℝ => f (T001_160.normSq (x + t • e))) ((2 * x m) • f') 0 :=
    HasDerivAt.scomp (0 : ℝ) (h0 ▸ hf) hq
  convert hcomp using 1
  rw [Complex.real_smul]
  push_cast
  ring

theorem partialSpinor_left {f : ℝ → ℂ} {f' : ℂ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (T001_160.normSq x)) (m : Fin 4) :
    partialSpinor (leftSpinor f) m x = upperSpinor (((2 * (x m : ℂ)) * f') • uMat) := by
  ext α b
  simp only [partialSpinor, leftSpinor, upperSpinor, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs with hα
  · have hd := (radial_hasDerivAt hf m).mul_const (uMat ⟨α.val, hα⟩ b)
    simpa [mul_assoc] using hd.deriv
  · simp

theorem partialSpinor_right {f : ℝ → ℂ} {f' : ℂ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (T001_160.normSq x)) (m : Fin 4) :
    partialSpinor (rightSpinor f) m x = lowerSpinor (((2 * (x m : ℂ)) * f') • uMat) := by
  ext α b
  simp only [partialSpinor, rightSpinor, lowerSpinor, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs with hα
  · simp
  · have hd := (radial_hasDerivAt hf m).mul_const (uMat ⟨α.val - 2, by omega⟩ b)
    simpa [mul_assoc] using hd.deriv

theorem gammaE_mul_upper (m : Fin 4) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    gammaE m * upperSpinor X = lowerSpinor (I • (sigmaBarE m * X)) := by
  ext α b; fin_cases α <;> fin_cases b <;>
    simp [gammaE, block4, upperSpinor, lowerSpinor, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

theorem gammaE_mul_lower (m : Fin 4) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    gammaE m * lowerSpinor Y = upperSpinor ((-I) • (sigmaE m * Y)) := by
  ext α b; fin_cases α <;> fin_cases b <;>
    simp [gammaE, block4, upperSpinor, lowerSpinor, Matrix.mul_apply, Fin.sum_univ_four,
      Fin.sum_univ_two] <;> ring

theorem upperSpinor_mul_right (X A : Matrix (Fin 2) (Fin 2) ℂ) :
    upperSpinor X * A = upperSpinor (X * A) := by
  ext α b; fin_cases α <;> fin_cases b <;>
    simp [upperSpinor, Matrix.mul_apply, Fin.sum_univ_two]

theorem lowerSpinor_mul_right (Y A : Matrix (Fin 2) (Fin 2) ℂ) :
    lowerSpinor Y * A = lowerSpinor (Y * A) := by
  ext α b; fin_cases α <;> fin_cases b <;>
    simp [lowerSpinor, Matrix.mul_apply, Fin.sum_univ_two]

theorem upperSpinor_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    upperSpinor X + upperSpinor Y = upperSpinor (X + Y) := by
  ext α b; fin_cases α <;> fin_cases b <;> simp [upperSpinor]

theorem lowerSpinor_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    lowerSpinor X + lowerSpinor Y = lowerSpinor (X + Y) := by
  ext α b; fin_cases α <;> fin_cases b <;> simp [lowerSpinor]

theorem upperSpinor_smul (z : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    z • upperSpinor X = upperSpinor (z • X) := by
  ext α b; fin_cases α <;> fin_cases b <;> simp [upperSpinor]

theorem lowerSpinor_smul (z : ℂ) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    z • lowerSpinor Y = lowerSpinor (z • Y) := by
  ext α b; fin_cases α <;> fin_cases b <;> simp [lowerSpinor]

theorem upperSpinor_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ k ∈ s, upperSpinor (F k)) = upperSpinor (∑ k ∈ s, F k) := by
  ext α b; fin_cases α <;> fin_cases b <;> simp [upperSpinor]

theorem lowerSpinor_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ k ∈ s, lowerSpinor (F k)) = lowerSpinor (∑ k ∈ s, F k) := by
  ext α b; fin_cases α <;> fin_cases b <;> simp [lowerSpinor]

/-- Exact Dirac action on a left-handed radial spinor in the barred (`η̄`) background. -/
theorem diracOp_left_barred {f : ℝ → ℂ} {f' : ℂ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (T001_160.normSq x)) (c : ℂ) (ρ : ℝ) :
    diracOp false c ρ (leftSpinor f) x =
      lowerSpinor ((I * (2 * f' - (3 * c / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) *
          f (T001_160.normSq x))) •
        ((∑ m : Fin 4, (x m : ℂ) • sigmaBarE m) * uMat)) := by
  unfold diracOp
  simp only [partialSpinor_left hf, leftSpinor, upperSpinor_mul_right, upperSpinor_smul,
    upperSpinor_add, gammaE_mul_upper, lowerSpinor_sum]
  rw [← Finset.smul_sum]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib]
  apply congrArg lowerSpinor
  have h1 : (∑ m : Fin 4, (2 * (x m : ℂ) * f') • (sigmaBarE m * uMat)) =
      (2 * f') • ((∑ m : Fin 4, (x m : ℂ) • sigmaBarE m) * uMat) := by
    rw [Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Matrix.smul_mul, smul_smul]
    congr 1
    ring
  have h2 : (∑ m : Fin 4, (c * I) • (f (T001_160.normSq x) •
      (sigmaBarE m * (uMat * (gaugeField false ρ m x)ᵀ)))) =
      (c * I * f (T001_160.normSq x)) •
        (∑ m : Fin 4, sigmaBarE m * (uMat * (gaugeField false ρ m x)ᵀ)) := by
    simp_rw [smul_smul, ← Finset.smul_sum]
  rw [h1, h2, gauge_contraction_barred_left, smul_smul, ← add_smul, smul_smul]
  congr 1
  have hI : I * I = -1 := Complex.I_mul_I
  calc
    I * (2 * f' + c * I * f (T001_160.normSq x) * (3 * I / ↑(T001_160.normSq x + ρ ^ 2)))
        = I * (2 * f' + 3 * (I * I) * c / ↑(T001_160.normSq x + ρ ^ 2) * f (T001_160.normSq x)) := by
            ring
    _ = _ := by rw [hI]; ring

/-- Exact Dirac action on a right-handed radial spinor in the unbarred (`η`) background. -/
theorem diracOp_right_unbarred {f : ℝ → ℂ} {f' : ℂ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (T001_160.normSq x)) (c : ℂ) (ρ : ℝ) :
    diracOp true c ρ (rightSpinor f) x =
      upperSpinor (((-I) * (2 * f' - (3 * c / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) *
          f (T001_160.normSq x))) •
        ((∑ m : Fin 4, (x m : ℂ) • sigmaE m) * uMat)) := by
  unfold diracOp
  simp only [partialSpinor_right hf, rightSpinor, lowerSpinor_mul_right, lowerSpinor_smul,
    lowerSpinor_add, gammaE_mul_lower, upperSpinor_sum]
  rw [← Finset.smul_sum]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib]
  apply congrArg upperSpinor
  have h1 : (∑ m : Fin 4, (2 * (x m : ℂ) * f') • (sigmaE m * uMat)) =
      (2 * f') • ((∑ m : Fin 4, (x m : ℂ) • sigmaE m) * uMat) := by
    rw [Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Matrix.smul_mul, smul_smul]
    congr 1
    ring
  have h2 : (∑ m : Fin 4, (c * I) • (f (T001_160.normSq x) •
      (sigmaE m * (uMat * (gaugeField true ρ m x)ᵀ)))) =
      (c * I * f (T001_160.normSq x)) •
        (∑ m : Fin 4, sigmaE m * (uMat * (gaugeField true ρ m x)ᵀ)) := by
    simp_rw [smul_smul, ← Finset.smul_sum]
  rw [h1, h2, gauge_contraction_unbarred_right, smul_smul, ← add_smul, smul_smul]
  congr 1
  have hI : I * I = -1 := Complex.I_mul_I
  calc
    -I * (2 * f' + c * I * f (T001_160.normSq x) * (3 * I / ↑(T001_160.normSq x + ρ ^ 2)))
        = -I * (2 * f' + 3 * (I * I) * c / ↑(T001_160.normSq x + ρ ^ 2) * f (T001_160.normSq x)) := by
            ring
    _ = _ := by rw [hI]; ring

/-- Exact Dirac action on a left-handed radial spinor in the mismatched unbarred (`η`) background. -/
theorem diracOp_left_unbarred {f : ℝ → ℂ} {f' : ℂ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (T001_160.normSq x)) (c : ℂ) (ρ : ℝ) :
    diracOp true c ρ (leftSpinor f) x =
      lowerSpinor (I •
        (((2 * f' - (c / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) * f (T001_160.normSq x)) •
            ((x 0 : ℂ) • pauli 0 + (x 1 : ℂ) • pauli 1 + (x 2 : ℂ) • pauli 2) +
          (2 * f' + (3 * c / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) * f (T001_160.normSq x)) •
            ((-I * (x 3 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) * uMat)) := by
  unfold diracOp
  simp only [partialSpinor_left hf, leftSpinor, upperSpinor_mul_right, upperSpinor_smul,
    upperSpinor_add, gammaE_mul_upper, lowerSpinor_sum]
  rw [← Finset.smul_sum]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib]
  apply congrArg lowerSpinor
  have h1 : (∑ m : Fin 4, (2 * (x m : ℂ) * f') • (sigmaBarE m * uMat)) =
      (2 * f') • ((∑ m : Fin 4, (x m : ℂ) • sigmaBarE m) * uMat) := by
    rw [Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Matrix.smul_mul, smul_smul]
    congr 1
    ring
  have h2 : (∑ m : Fin 4, (c * I) • (f (T001_160.normSq x) •
      (sigmaBarE m * (uMat * (gaugeField true ρ m x)ᵀ)))) =
      (c * I * f (T001_160.normSq x)) •
        (∑ m : Fin 4, sigmaBarE m * (uMat * (gaugeField true ρ m x)ᵀ)) := by
    simp_rw [smul_smul, ← Finset.smul_sum]
  rw [h1, h2, gauge_contraction_unbarred_left]
  apply congrArg (I • ·)
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Fin.sum_univ_four, sigmaBarE, pauli, uMat, Matrix.mul_apply, Fin.sum_univ_two];
     ring_nf; simp only [I_sq, Complex.I_pow_three]; ring)

/-- Exact Dirac action on a right-handed radial spinor in the mismatched barred (`η̄`) background. -/
theorem diracOp_right_barred {f : ℝ → ℂ} {f' : ℂ} {x : Fin 4 → ℝ}
    (hf : HasDerivAt f f' (T001_160.normSq x)) (c : ℂ) (ρ : ℝ) :
    diracOp false c ρ (rightSpinor f) x =
      upperSpinor ((-I) •
        (((2 * f' - (c / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) * f (T001_160.normSq x)) •
            ((x 0 : ℂ) • pauli 0 + (x 1 : ℂ) • pauli 1 + (x 2 : ℂ) • pauli 2) +
          (2 * f' + (3 * c / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) * f (T001_160.normSq x)) •
            ((I * (x 3 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) * uMat)) := by
  unfold diracOp
  simp only [partialSpinor_right hf, rightSpinor, lowerSpinor_mul_right, lowerSpinor_smul,
    lowerSpinor_add, gammaE_mul_lower, upperSpinor_sum]
  rw [← Finset.smul_sum]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib]
  apply congrArg upperSpinor
  have h1 : (∑ m : Fin 4, (2 * (x m : ℂ) * f') • (sigmaE m * uMat)) =
      (2 * f') • ((∑ m : Fin 4, (x m : ℂ) • sigmaE m) * uMat) := by
    rw [Finset.sum_mul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Matrix.smul_mul, smul_smul]
    congr 1
    ring
  have h2 : (∑ m : Fin 4, (c * I) • (f (T001_160.normSq x) •
      (sigmaE m * (uMat * (gaugeField false ρ m x)ᵀ)))) =
      (c * I * f (T001_160.normSq x)) •
        (∑ m : Fin 4, sigmaE m * (uMat * (gaugeField false ρ m x)ᵀ)) := by
    simp_rw [smul_smul, ← Finset.smul_sum]
  rw [h1, h2, gauge_contraction_barred_right]
  apply congrArg ((-I) • ·)
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Fin.sum_univ_four, sigmaE, pauli, uMat, Matrix.mul_apply, Fin.sum_univ_two];
     ring_nf; simp only [I_sq, Complex.I_pow_three]; ring)

/-- Derivative of `u ↦ (u + ρ²)^p` at `u ≥ 0` for `ρ > 0`. -/
theorem powerProfile_hasDerivAt (p ρ : ℝ) (hρ : 0 < ρ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (powerProfile p ρ)
      ((p : ℂ) * powerProfile p ρ u / ((u + ρ ^ 2 : ℝ) : ℂ)) u := by
  have hpos : 0 < u + ρ ^ 2 := add_pos_of_nonneg_of_pos hu (sq_pos_of_pos hρ)
  have hd : HasDerivAt (fun t : ℝ => (t + ρ ^ 2) ^ p) (p * (u + ρ ^ 2) ^ (p - 1)) u := by
    have h1 : HasDerivAt (fun t : ℝ => t + ρ ^ 2) 1 u := (hasDerivAt_id u).add_const (ρ ^ 2)
    simpa using h1.rpow_const (Or.inl hpos.ne')
  have hdC : HasDerivAt (powerProfile p ρ) (((p * (u + ρ ^ 2) ^ (p - 1) : ℝ) : ℂ)) u :=
    hd.ofReal_comp
  convert hdC using 1
  unfold powerProfile
  rw [Real.rpow_sub hpos, Real.rpow_one]
  push_cast
  ring

/-- Derivative of the printed profile `u ↦ ρ / (π (u + ρ²)^(3/2))` at `u ≥ 0` for `ρ > 0`. -/
theorem printedProfile_hasDerivAt (ρ : ℝ) (hρ : 0 < ρ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (printedProfile ρ)
      ((-(3 / 2 : ℂ)) * printedProfile ρ u / ((u + ρ ^ 2 : ℝ) : ℂ)) u := by
  have hpos : 0 < u + ρ ^ 2 := add_pos_of_nonneg_of_pos hu (sq_pos_of_pos hρ)
  have hev : printedProfile ρ =ᶠ[𝓝 u]
      fun t => ((ρ / Real.pi : ℝ) : ℂ) * powerProfile (-(3 / 2 : ℝ)) ρ t := by
    have hopen : IsOpen {t : ℝ | 0 < t + ρ ^ 2} :=
      isOpen_lt continuous_const (continuous_id.add continuous_const)
    filter_upwards [hopen.mem_nhds hpos] with t ht
    unfold printedProfile powerProfile
    rw [Real.rpow_neg ht.le]
    push_cast
    ring
  have hd := (powerProfile_hasDerivAt (-(3 / 2 : ℝ)) ρ hρ hu).const_mul ((ρ / Real.pi : ℝ) : ℂ)
  have hd' := hd.congr_of_eventuallyEq hev
  convert hd' using 1
  have heq : printedProfile ρ u = ((ρ / Real.pi : ℝ) : ℂ) * powerProfile (-(3 / 2 : ℝ)) ρ u :=
    hev.self_of_nhds
  rw [heq]
  push_cast
  ring

theorem normSq_nonneg (x : Fin 4 → ℝ) : 0 ≤ T001_160.normSq x :=
  Finset.sum_nonneg fun k _ => sq_nonneg (x k)

/-- **Matched zero mode (`η̄`, left-handed, `c = -1`)**: the printed left-handed spinor
`CPlimits.tex` L595–597 satisfies the Euclidean Dirac equation pointwise for `ρ > 0`. -/
theorem diracOp_printed_left_barred (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    diracOp false (-1) ρ (leftSpinor (printedProfile ρ)) x = 0 := by
  rw [diracOp_left_barred (printedProfile_hasDerivAt ρ hρ (normSq_nonneg x))]
  have hzero : 2 * (-(3 / 2 : ℂ) * printedProfile ρ (T001_160.normSq x) /
      ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) -
      3 * (-1) / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ) * printedProfile ρ (T001_160.normSq x) = 0 := by
    ring
  rw [hzero, mul_zero, zero_smul]
  ext α b; fin_cases α <;> fin_cases b <;> simp [lowerSpinor]

/-- **Matched zero mode (`η`, right-handed, `c = -1`)**: switching the chiral block gives
a pointwise solution in the unbarred (`η`) background for `ρ > 0` (`CPlimits.tex` L600). -/
theorem diracOp_printed_right_unbarred (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    diracOp true (-1) ρ (rightSpinor (printedProfile ρ)) x = 0 := by
  rw [diracOp_right_unbarred (printedProfile_hasDerivAt ρ hρ (normSq_nonneg x))]
  have hzero : 2 * (-(3 / 2 : ℂ) * printedProfile ρ (T001_160.normSq x) /
      ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) -
      3 * (-1) / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ) * printedProfile ρ (T001_160.normSq x) = 0 := by
    ring
  rw [hzero, mul_zero, zero_smul]
  ext α b; fin_cases α <;> fin_cases b <;> simp [upperSpinor]

/-- For `ρ > 0` and the opposite coupling sign `c = +1`, the printed left-handed profile does NOT
solve the Dirac equation in the `η̄` background (witnessed at `x = e₀`). -/
theorem diracOp_printed_left_barred_pos_coupling_ne_zero (ρ : ℝ) (hρ : 0 < ρ) :
    diracOp false 1 ρ (leftSpinor (printedProfile ρ)) (Pi.single 0 1) ≠ 0 := by
  let x : Fin 4 → ℝ := Pi.single 0 1
  have hnx : T001_160.normSq x = 1 := by
    simp [x, T001_160.normSq, Pi.single_apply]
  have hd : 0 < 1 + ρ ^ 2 := by positivity
  have hp_pos : 0 < ρ / (Real.pi * (1 + ρ ^ 2) ^ (3 / 2 : ℝ)) :=
    div_pos hρ (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hd _))
  intro h
  rw [diracOp_left_barred (printedProfile_hasDerivAt ρ hρ (normSq_nonneg x)), hnx] at h
  have h20 := congrFun (congrFun h 2) 0
  simp [lowerSpinor, x, Pi.single_apply, sigmaBarE, pauli, uMat] at h20
  have hcoeff : (6 : ℂ) * printedProfile ρ 1 / (1 + (ρ : ℂ) ^ 2) = 0 := by
    linear_combination -h20
  have hne : (6 : ℂ) * printedProfile ρ 1 / (1 + (ρ : ℂ) ^ 2) ≠ 0 := by
    have h2 : printedProfile ρ 1 ≠ 0 := by
      unfold printedProfile
      exact_mod_cast hp_pos.ne'
    have h3 : (1 + (ρ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hd.ne'
    exact div_ne_zero (mul_ne_zero (by norm_num) h2) h3
  exact hne hcoeff

/-- For `ρ > 0` and `c = +1`, the growing power `(x² + ρ²)^(3/2)` solves the matched Dirac equations
pointwise (here `(η̄, left)`; below `(η, right)`). -/
theorem diracOp_power_pos_coupling_left_barred (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    diracOp false 1 ρ (leftSpinor (powerProfile (3 / 2) ρ)) x = 0 := by
  rw [diracOp_left_barred (powerProfile_hasDerivAt (3 / 2) ρ hρ (normSq_nonneg x))]
  have hzero : 2 * (((3 / 2 : ℝ) : ℂ) * powerProfile (3 / 2) ρ (T001_160.normSq x) /
      ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) -
      3 * 1 / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ) * powerProfile (3 / 2) ρ (T001_160.normSq x) = 0 := by
    push_cast; ring
  rw [hzero, mul_zero, zero_smul]
  ext α b; fin_cases α <;> fin_cases b <;> simp [lowerSpinor]

theorem diracOp_power_pos_coupling_right_unbarred (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    diracOp true 1 ρ (rightSpinor (powerProfile (3 / 2) ρ)) x = 0 := by
  rw [diracOp_right_unbarred (powerProfile_hasDerivAt (3 / 2) ρ hρ (normSq_nonneg x))]
  have hzero : 2 * (((3 / 2 : ℝ) : ℂ) * powerProfile (3 / 2) ρ (T001_160.normSq x) /
      ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ)) -
      3 * 1 / ((T001_160.normSq x + ρ ^ 2 : ℝ) : ℂ) * powerProfile (3 / 2) ρ (T001_160.normSq x) = 0 := by
    push_cast; ring
  rw [hzero, mul_zero, zero_smul]
  ext α b; fin_cases α <;> fin_cases b <;> simp [upperSpinor]

/-- **No opposite-chirality radial solution (`η`, left-handed)**: for `ρ > 0`, any nonzero
coupling `c ≠ 0` (including both `c = -1` and `c = +1`), and any `f : ℝ → ℂ` differentiable
on `(0, ∞)`, if `leftSpinor f` solves `diracOp true c ρ = 0` pointwise on `ℝ⁴`, then `f u = 0`
for all `u > 0`. -/
theorem no_radial_left_in_unbarred {f : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hdiff : ∀ u > 0, DifferentiableAt ℝ f u)
    (hsol : ∀ x : Fin 4 → ℝ, diracOp true c ρ (leftSpinor f) x = 0) :
    ∀ u > 0, f u = 0 := by
  intro u hu
  let r : ℝ := Real.sqrt u
  have hr : 0 < r := Real.sqrt_pos.mpr hu
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu.le
  let x₀ : Fin 4 → ℝ := ![r, 0, 0, 0]
  let x₃ : Fin 4 → ℝ := ![0, 0, 0, r]
  have hx₀ : T001_160.normSq x₀ = u := by
    simp [x₀, T001_160.normSq, Fin.sum_univ_four, hr2]
  have hx₃ : T001_160.normSq x₃ = u := by
    simp [x₃, T001_160.normSq, Fin.sum_univ_four, hr2]
  have hf : HasDerivAt f (deriv f u) u := (hdiff u hu).hasDerivAt
  have h0 := hsol x₀
  rw [diracOp_left_unbarred (hx₀ ▸ hf) c ρ, hx₀] at h0
  have e0 := congrFun (congrFun h0 2) 0
  simp [lowerSpinor, x₀, pauli, uMat] at e0
  have h3 := hsol x₃
  rw [diracOp_left_unbarred (hx₃ ▸ hf) c ρ, hx₃] at h3
  have e3 := congrFun (congrFun h3 2) 1
  simp [lowerSpinor, x₃, pauli, uMat] at e3
  have eq1 : 2 * deriv f u - c / ((u : ℂ) + (ρ : ℂ) ^ 2) * f u = 0 := e0.resolve_right hr.ne'
  have eq2 : 2 * deriv f u + 3 * c / ((u : ℂ) + (ρ : ℂ) ^ 2) * f u = 0 := e3.resolve_right hr.ne'
  have h4 : (4 * c / ((u : ℂ) + (ρ : ℂ) ^ 2)) * f u = 0 := by linear_combination eq2 - eq1
  have hden : ((u : ℂ) + (ρ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (add_pos hu (sq_pos_of_pos hρ)).ne'
  exact (mul_eq_zero.mp h4).resolve_left (div_ne_zero (mul_ne_zero (by norm_num) hc) hden)

/-- **No opposite-chirality radial solution (`η̄`, right-handed)**: for `ρ > 0`, every `c ≠ 0`,
and any `f : ℝ → ℂ` differentiable on `(0, ∞)`, if `rightSpinor f` solves `diracOp false c ρ = 0`
pointwise on `ℝ⁴`, then `f u = 0` for all `u > 0`. -/
theorem no_radial_right_in_barred {f : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hdiff : ∀ u > 0, DifferentiableAt ℝ f u)
    (hsol : ∀ x : Fin 4 → ℝ, diracOp false c ρ (rightSpinor f) x = 0) :
    ∀ u > 0, f u = 0 := by
  intro u hu
  let r : ℝ := Real.sqrt u
  have hr : 0 < r := Real.sqrt_pos.mpr hu
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu.le
  let x₀ : Fin 4 → ℝ := ![r, 0, 0, 0]
  let x₃ : Fin 4 → ℝ := ![0, 0, 0, r]
  have hx₀ : T001_160.normSq x₀ = u := by
    simp [x₀, T001_160.normSq, Fin.sum_univ_four, hr2]
  have hx₃ : T001_160.normSq x₃ = u := by
    simp [x₃, T001_160.normSq, Fin.sum_univ_four, hr2]
  have hf : HasDerivAt f (deriv f u) u := (hdiff u hu).hasDerivAt
  have h0 := hsol x₀
  rw [diracOp_right_barred (hx₀ ▸ hf) c ρ, hx₀] at h0
  have e0 := congrFun (congrFun h0 0) 0
  simp [upperSpinor, x₀, pauli, uMat] at e0
  have h3 := hsol x₃
  rw [diracOp_right_barred (hx₃ ▸ hf) c ρ, hx₃] at h3
  have e3 := congrFun (congrFun h3 0) 1
  simp [upperSpinor, x₃, pauli, uMat] at e3
  have eq1 : 2 * deriv f u - c / ((u : ℂ) + (ρ : ℂ) ^ 2) * f u = 0 := e0.resolve_right hr.ne'
  have eq2 : 2 * deriv f u + 3 * c / ((u : ℂ) + (ρ : ℂ) ^ 2) * f u = 0 := e3.resolve_right hr.ne'
  have h4 : (4 * c / ((u : ℂ) + (ρ : ℂ) ^ 2)) * f u = 0 := by linear_combination eq2 - eq1
  have hden : ((u : ℂ) + (ρ : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (add_pos hu (sq_pos_of_pos hρ)).ne'
  exact (mul_eq_zero.mp h4).resolve_left (div_ne_zero (mul_ne_zero (by norm_num) hc) hden)

/-! ### Normalizability and exact `L²` radial normalization -/

/-- Squared Frobenius norm of a `4 × 2` spinor-colour matrix. -/
def frobeniusNormSq (M : Matrix (Fin 4) (Fin 2) ℂ) : ℝ :=
  ∑ α : Fin 4, ∑ b : Fin 2, ‖M α b‖ ^ 2

theorem frobeniusNormSq_leftSpinor (f : ℝ → ℂ) (x : Fin 4 → ℝ) :
    frobeniusNormSq (leftSpinor f x) = 2 * ‖f (T001_160.normSq x)‖ ^ 2 := by
  simp only [frobeniusNormSq, leftSpinor, upperSpinor, uMat, Fin.sum_univ_four, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  norm_num
  ring

theorem frobeniusNormSq_rightSpinor (f : ℝ → ℂ) (x : Fin 4 → ℝ) :
    frobeniusNormSq (rightSpinor f x) = 2 * ‖f (T001_160.normSq x)‖ ^ 2 := by
  simp only [frobeniusNormSq, rightSpinor, lowerSpinor, uMat, Fin.sum_univ_four, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  norm_num
  ring

theorem frobeniusNormSq_printed_left (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ) :
    frobeniusNormSq (leftSpinor (printedProfile ρ) x) =
      2 * ρ ^ 2 / (Real.pi ^ 2 * (T001_160.normSq x + ρ ^ 2) ^ 3) := by
  rw [frobeniusNormSq_leftSpinor]
  have hd : 0 < T001_160.normSq x + ρ ^ 2 := denom_pos x hρ
  unfold printedProfile
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    ← Real.rpow_natCast ((T001_160.normSq x + ρ ^ 2) ^ (3 / 2 : ℝ)) 2,
    ← Real.rpow_mul hd.le]
  norm_num
  ring

/-- For `ρ > 0`, the growing `c = +1` left-handed solution `(x² + ρ²)^(3/2)` is NOT
square-integrable on `ℝ⁴`. -/
theorem power_pos_coupling_not_integrable (ρ : ℝ) (hρ : 0 < ρ) :
    ¬ Integrable (fun x : Fin 4 → ℝ => frobeniusNormSq (leftSpinor (powerProfile (3 / 2) ρ) x))
      (volume : Measure (Fin 4 → ℝ)) := by
  intro hint
  have hlb : ∀ x : Fin 4 → ℝ, 2 * ρ ^ 6 ≤
      frobeniusNormSq (leftSpinor (powerProfile (3 / 2) ρ) x) := by
    intro x
    rw [frobeniusNormSq_leftSpinor]
    have hd : 0 < T001_160.normSq x + ρ ^ 2 := denom_pos x hρ
    unfold powerProfile
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← Real.rpow_natCast ((T001_160.normSq x + ρ ^ 2) ^ (3 / 2 : ℝ)) 2,
      ← Real.rpow_mul hd.le]
    norm_num
    have hle : ρ ^ 2 ≤ T001_160.normSq x + ρ ^ 2 := le_add_of_nonneg_left (normSq_nonneg x)
    have hpow : (ρ ^ 2) ^ (3 : ℕ) ≤ (T001_160.normSq x + ρ ^ 2) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (sq_nonneg ρ) hle 3
    nlinarith
  have hconst : Integrable (fun _ : Fin 4 → ℝ => (2 * ρ ^ 6 : ℝ)) (volume : Measure (Fin 4 → ℝ)) :=
    hint.mono' (aestronglyMeasurable_const) (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hlb x)
  have hfin : IsFiniteMeasure (volume : Measure (Fin 4 → ℝ)) :=
    (integrable_const_iff.mp hconst).resolve_left (by positivity)
  have hlt : (volume : Measure (Fin 4 → ℝ)) Set.univ < ⊤ := hfin.measure_univ_lt_top
  have hinf : (volume : Measure (Fin 4 → ℝ)) Set.univ = ⊤ := by
    have huniv : (Set.univ : Set (Fin 4 → ℝ)) = Set.univ.pi (fun _ : Fin 4 => (Set.univ : Set ℝ)) := by
      ext; simp
    rw [huniv]
    change Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) _ = ⊤
    rw [Measure.pi_pi]
    simp
  exact hlt.ne hinf

/-- For `ρ > 0`, exact 4D radial `L²` normalization integral: `Vol(S³) · ∫₀^∞ (2 ρ² / (π² (r² + ρ²)³)) r³ dr = 1`. -/
theorem printed_radial_L2_norm_eq_one (ρ : ℝ) (hρ : 0 < ρ) :
    (2 * Real.pi ^ 2) * ∫ r in Set.Ioi (0 : ℝ),
      (2 * ρ ^ 2 / (Real.pi ^ 2 * (r ^ 2 + ρ ^ 2) ^ 3)) * r ^ 3 = 1 := by
  let F : ℝ → ℝ := fun r => -(2 * r ^ 2 + ρ ^ 2) / (4 * (r ^ 2 + ρ ^ 2) ^ 2)
  have hF_deriv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (r ^ 3 / (r ^ 2 + ρ ^ 2) ^ 3) r := by
    intro r _
    have hd : 0 < r ^ 2 + ρ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos hρ)
    have hnum : HasDerivAt (fun t : ℝ => -(2 * t ^ 2 + ρ ^ 2)) (-(4 * r)) r := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2 + ρ ^ 2) (2 * (2 * r)) r := by
        simpa using ((hasDerivAt_pow 2 r).const_mul 2).add_const (ρ ^ 2)
      convert h1.fun_neg using 1
      ring
    have hden : HasDerivAt (fun t : ℝ => 4 * (t ^ 2 + ρ ^ 2) ^ 2)
        (4 * (2 * (r ^ 2 + ρ ^ 2) * (2 * r))) r := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + ρ ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).add_const (ρ ^ 2)
      have h2 := (hsq.pow 2).const_mul 4
      convert h2 using 1
      ring
    have hquot := hnum.div hden (by positivity)
    convert hquot using 1
    field_simp [hd.ne']
    ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hrew : ∀ᶠ r : ℝ in atTop,
        F r = (-(2 + ρ ^ 2 / r ^ 2)) / (4 * r ^ 2 * (1 + ρ ^ 2 / r ^ 2) ^ 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      unfold F
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
      field_simp [hr2]
    rw [tendsto_congr' hrew]
    have hinv : Tendsto (fun r : ℝ => ρ ^ 2 / r ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hnum : Tendsto (fun r : ℝ => -(2 + ρ ^ 2 / r ^ 2)) atTop (𝓝 (-2)) := by
      simpa using (tendsto_const_nhds.add hinv).neg
    have hden : Tendsto (fun r : ℝ => 4 * r ^ 2 * (1 + ρ ^ 2 / r ^ 2) ^ 2) atTop atTop := by
      have h1 : Tendsto (fun r : ℝ => (1 + ρ ^ 2 / r ^ 2) ^ 2) atTop (𝓝 1) := by
        have h1' : Tendsto (fun r : ℝ => (1 + ρ ^ 2 / r ^ 2) ^ 2) atTop (𝓝 ((1 + 0 : ℝ) ^ 2)) :=
          (tendsto_const_nhds.add hinv).pow 2
        simpa using h1'
      have h2 : Tendsto (fun r : ℝ => 4 * r ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by decide : 2 ≠ 0))
      exact h2.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) h1
    exact hnum.div_atTop hden
  have hint_core : ∫ r in Set.Ioi (0 : ℝ), r ^ 3 / (r ^ 2 + ρ ^ 2) ^ 3 = 1 / (4 * ρ ^ 2) := by
    have h := integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv
      (fun r hr => by
        have hr0 : 0 ≤ r := hr.le
        have hd : 0 < r ^ 2 + ρ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos hρ)
        positivity)
      hF_tendsto
    rw [h]
    simp only [F, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    field_simp [hρ.ne']
    ring
  have hfactor : ∀ r : ℝ,
      (2 * ρ ^ 2 / (Real.pi ^ 2 * (r ^ 2 + ρ ^ 2) ^ 3)) * r ^ 3 =
        (2 * ρ ^ 2 / Real.pi ^ 2) * (r ^ 3 / (r ^ 2 + ρ ^ 2) ^ 3) := by
    intro r
    have hd : 0 < r ^ 2 + ρ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos hρ)
    field_simp [Real.pi_ne_zero, hd.ne']
  simp_rw [hfactor, integral_const_mul, hint_core]
  field_simp [Real.pi_ne_zero, hρ.ne']
  ring

lemma integrable_one_add_sq_neg_three_fourths :
    Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
  have hcont : Continuous (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) :=
    Continuous.rpow_const (continuous_const.add (continuous_id.pow 2)) fun t =>
      Or.inl (by positivity)
  have hpos : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Ioi (1 : ℝ)) volume := by
    have hp : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine hp.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hle : t ^ 2 ≤ 1 + t ^ 2 := by linarith
    calc (1 + t ^ 2) ^ (-(3 / 4 : ℝ))
        ≤ (t ^ 2) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) hle (by norm_num)
      _ = t ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
          norm_num
  have hneg : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Iio (-1 : ℝ)) volume := by
    have hpre : (Neg.neg ⁻¹' Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
      ext t; simp [lt_neg]
    simpa [hpre] using hpos.comp_neg
  have hmid : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Set.Icc (-1 : ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hunion : (Set.univ : Set ℝ) = Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    rcases lt_or_ge t (-1) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, hunion]
  exact (hneg.union hmid).union hpos

lemma integrable_sq_add_pos_neg_three_fourths (ρ : ℝ) (hρ : 0 < ρ) :
    Integrable (fun t : ℝ => (t ^ 2 + ρ ^ 2 / 4) ^ (-(3 / 4 : ℝ))) volume := by
  have hcont : Continuous (fun t : ℝ => (t ^ 2 + ρ ^ 2 / 4) ^ (-(3 / 4 : ℝ))) :=
    Continuous.rpow_const ((continuous_id.pow 2).add continuous_const) fun t =>
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg t) (by positivity)).ne'
  let c : ℝ := max 1 (4 / ρ ^ 2)
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (integrable_one_add_sq_neg_three_fourths.const_mul (c ^ (3 / 4 : ℝ))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have htd : 0 < t ^ 2 + ρ ^ 2 / 4 := add_pos_of_nonneg_of_pos (sq_nonneg t) (by positivity)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg htd.le _)]
  have hineq : (1 + t ^ 2) / c ≤ t ^ 2 + ρ ^ 2 / 4 := by
    rw [div_le_iff₀ hc]
    have h1 : (1 : ℝ) ≤ c := le_max_left _ _
    have h2 : 4 / ρ ^ 2 ≤ c := le_max_right _ _
    have h3 : 1 ≤ (ρ ^ 2 / 4) * c := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ρ ^ 2 / 4)
      have hcancel : (ρ ^ 2 / 4) * (4 / ρ ^ 2) = 1 := by field_simp [hρ.ne']
      linarith
    nlinarith [sq_nonneg t]
  calc (t ^ 2 + ρ ^ 2 / 4) ^ (-(3 / 4 : ℝ))
      ≤ ((1 + t ^ 2) / c) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (div_pos (by positivity) hc) hineq (by norm_num)
    _ = c ^ (3 / 4 : ℝ) * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
        rw [Real.div_rpow (by positivity) hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le]
        ring_nf

lemma amgm_four_le (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h3 : 4 * ((a + b) * (c + d)) ≤ ((a + b) + (c + d)) ^ 2 := by
    nlinarith [sq_nonneg ((a + b) - (c + d))]
  have h12 : 16 * (a * b * c * d) ≤ ((a + b) * (c + d)) ^ 2 := by
    nlinarith [mul_le_mul h1 h2 (by positivity) (sq_nonneg (a + b))]
  have h3sq : 16 * ((a + b) * (c + d)) ^ 2 ≤ ((a + b) + (c + d)) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    linarith
  have hsum : (a + b) + (c + d) = a + b + c + d := by ring
  rw [hsum] at h3sq
  nlinarith

/-- The printed zero mode is square-integrable on all of `ℝ⁴` for every `ρ > 0`. -/
theorem printed_left_integrable (ρ : ℝ) (hρ : 0 < ρ) :
    Integrable (fun x : Fin 4 → ℝ => frobeniusNormSq (leftSpinor (printedProfile ρ) x))
      (volume : Measure (Fin 4 → ℝ)) := by
  have hprod : Integrable (fun x : Fin 4 → ℝ => ∏ i : Fin 4, (x i ^ 2 + ρ ^ 2 / 4) ^ (-(3 / 4 : ℝ)))
      (volume : Measure (Fin 4 → ℝ)) := by
    change Integrable (fun x : Fin 4 → ℝ => ∏ i : Fin 4, (x i ^ 2 + ρ ^ 2 / 4) ^ (-(3 / 4 : ℝ)))
      (Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)))
    exact MeasureTheory.Integrable.fintype_prod
      (μ := fun _ : Fin 4 => (volume : Measure ℝ))
      (f := fun (_ : Fin 4) (t : ℝ) => (t ^ 2 + ρ ^ 2 / 4) ^ (-(3 / 4 : ℝ)))
      fun _ => integrable_sq_add_pos_neg_three_fourths ρ hρ
  have hcont4 : Continuous (fun x : Fin 4 → ℝ => frobeniusNormSq (leftSpinor (printedProfile ρ) x)) := by
    have heq : (fun x : Fin 4 → ℝ => frobeniusNormSq (leftSpinor (printedProfile ρ) x)) =
        fun x => 2 * ρ ^ 2 / (Real.pi ^ 2 * (T001_160.normSq x + ρ ^ 2) ^ 3) :=
      funext (frobeniusNormSq_printed_left ρ hρ)
    rw [heq]
    have hnormSq_cont : Continuous T001_160.normSq := by
      unfold T001_160.normSq
      fun_prop
    refine Continuous.div continuous_const
      (continuous_const.mul ((hnormSq_cont.add continuous_const).pow 3)) fun x => ?_
    exact (mul_pos (sq_pos_of_pos Real.pi_pos) (pow_pos (denom_pos x hρ) 3)).ne'
  refine (hprod.const_mul (2 * ρ ^ 2 / (Real.pi ^ 2 * 64))).mono' hcont4.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [frobeniusNormSq_printed_left ρ hρ x,
    Real.norm_of_nonneg (div_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (pow_nonneg (denom_pos x hρ).le 3)))]
  let a : Fin 4 → ℝ := fun i => x i ^ 2 + ρ ^ 2 / 4
  have ha_pos : ∀ i, 0 < a i := fun i => add_pos_of_nonneg_of_pos (sq_nonneg (x i)) (by positivity)
  have hsum : a 0 + a 1 + a 2 + a 3 = T001_160.normSq x + ρ ^ 2 := by
    simp only [a, T001_160.normSq, Fin.sum_univ_four]
    ring
  have hamgm : 256 * (a 0 * a 1 * a 2 * a 3) ≤ (T001_160.normSq x + ρ ^ 2) ^ 4 := by
    rw [← hsum]
    exact amgm_four_le (a 0) (a 1) (a 2) (a 3) (ha_pos 0).le (ha_pos 1).le (ha_pos 2).le (ha_pos 3).le
  have hprod_pos : 0 < a 0 * a 1 * a 2 * a 3 := by positivity
  have hrpow : (T001_160.normSq x + ρ ^ 2) ^ (-3 : ℝ) ≤
      (1 / 64 : ℝ) * (a 0 * a 1 * a 2 * a 3) ^ (-(3 / 4 : ℝ)) := by
    have hstep := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 256 * (a 0 * a 1 * a 2 * a 3))
      hamgm (by norm_num : (-(3 / 4 : ℝ)) ≤ 0)
    have hlhs : ((T001_160.normSq x + ρ ^ 2) ^ (4 : ℕ)) ^ (-(3 / 4 : ℝ)) =
        (T001_160.normSq x + ρ ^ 2) ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (denom_pos x hρ).le]
      norm_num
    have h256 : (256 : ℝ) ^ (-(3 / 4 : ℝ)) = 1 / 64 := by
      have h4 : (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h4, ← Real.rpow_natCast (4 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hlhs, Real.mul_rpow (by norm_num) hprod_pos.le, h256] at hstep
    exact hstep
  have hprod_rpow : (a 0 * a 1 * a 2 * a 3) ^ (-(3 / 4 : ℝ)) =
      ∏ i : Fin 4, (x i ^ 2 + ρ ^ 2 / 4) ^ (-(3 / 4 : ℝ)) := by
    simp only [Fin.prod_univ_four, a]
    rw [Real.mul_rpow (by positivity) (ha_pos 3).le,
      Real.mul_rpow (by positivity) (ha_pos 2).le,
      Real.mul_rpow (ha_pos 0).le (ha_pos 1).le]
  have hden_rew : 2 * ρ ^ 2 / (Real.pi ^ 2 * (T001_160.normSq x + ρ ^ 2) ^ 3) =
      (2 * ρ ^ 2 / Real.pi ^ 2) * (T001_160.normSq x + ρ ^ 2) ^ (-3 : ℝ) := by
    rw [Real.rpow_neg (denom_pos x hρ).le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    field_simp [Real.pi_ne_zero, (denom_pos x hρ).ne']
  rw [hden_rew, ← hprod_rpow]
  have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ 2 * ρ ^ 2 / Real.pi ^ 2)
  have hrhs : (2 * ρ ^ 2 / Real.pi ^ 2) * ((1 / 64 : ℝ) * (a 0 * a 1 * a 2 * a 3) ^ (-(3 / 4 : ℝ))) =
      2 * ρ ^ 2 / (Real.pi ^ 2 * 64) * (a 0 * a 1 * a 2 * a 3) ^ (-(3 / 4 : ℝ)) := by
    field_simp [Real.pi_ne_zero]
  linarith

/-! ## Part 4: Finite-dimensional complex-mass Dirac resolvent (`Ai:2024cnp#EQ-03`, `Ai:2020ptm#EQ-22`) -/

/-- Abstract finite-dimensional model of an anti-Hermitian Dirac operator `D` anticommuting
with a self-adjoint chiral involution `G`, having a one-dimensional chiral kernel `span{v₀}`
with eigenvalue `s ∈ {-1, 1}` under `G`. -/
structure ChiralDiracModel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] where
  D : H →L[ℂ] H
  G : H →L[ℂ] H
  v₀ : H
  s : ℝ
  antiHermitian : ContinuousLinearMap.adjoint D = -D
  gamma5_selfAdjoint : ContinuousLinearMap.adjoint G = G
  gamma5_sq : G * G = 1
  anticomm : D * G + G * D = 0
  v₀_norm : ‖v₀‖ = 1
  v₀_ker : D v₀ = 0
  v₀_chiral : G v₀ = (s : ℂ) • v₀
  s_sign : s = -1 ∨ s = 1
  ker_eq_span : ∀ x, D x = 0 → ∃ c : ℂ, x = c • v₀

namespace ChiralDiracModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
variable (M : ChiralDiracModel H)

/-- Chiral phase operator `U(α) = cos α · 1 + i sin α · G = exp(i α G)`. -/
def chiralExp (α : ℝ) : H →L[ℂ] H :=
  (Real.cos α : ℂ) • (1 : H →L[ℂ] H) + (I * (Real.sin α : ℂ)) • M.G

/-- Massive Euclidean Dirac operator `D + m (cos α · 1 + i sin α · G)` (`CPlimits.tex` L561, L574). -/
def massOp (m α : ℝ) : H →L[ℂ] H :=
  M.D + (m : ℂ) • M.chiralExp α

/-- Orthogonal projection `P₀ x = ⟪v₀, x⟫ v₀` onto the chiral zero-mode line. -/
def zeroProj : H →L[ℂ] H :=
  (ContinuousLinearMap.toSpanSingleton ℂ M.v₀).comp (InnerProductSpace.toDual ℂ H M.v₀)

/-- Orthogonal projection `P_⊥ = 1 - P₀` onto `(ker D)⊥`. -/
def perpProj : H →L[ℂ] H := 1 - M.zeroProj

/-- Leading singular zero-mode pole `(m e^{i s α})⁻¹ P₀` for real `m ≠ 0`
(nonzero numerator `P₀` since `‖v₀‖ = 1`; at `m = 0`, totalized to `0` via Lean's `0⁻¹ = 0`). -/
def poleTerm (m α : ℝ) : H →L[ℂ] H :=
  (((m : ℂ) * Complex.exp (I * (M.s : ℂ) * (α : ℂ)))⁻¹) • M.zeroProj

theorem zeroProj_apply (x : H) : M.zeroProj x = ⟪M.v₀, x⟫_ℂ • M.v₀ := by
  simp [zeroProj]

theorem perpProj_apply (x : H) : M.perpProj x = x - ⟪M.v₀, x⟫_ℂ • M.v₀ := by
  simp [perpProj, zeroProj_apply]

theorem inner_v0_self : ⟪M.v₀, M.v₀⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, M.v₀_norm]
  norm_num

theorem zeroProj_v0 : M.zeroProj M.v₀ = M.v₀ := by
  rw [zeroProj_apply, inner_v0_self, one_smul]

theorem perpProj_v0 : M.perpProj M.v₀ = 0 := by
  rw [perpProj_apply, inner_v0_self, one_smul, sub_self]

theorem inner_v0_perpProj (x : H) : ⟪M.v₀, M.perpProj x⟫_ℂ = 0 := by
  rw [perpProj_apply, inner_sub_right, inner_smul_right, inner_v0_self, mul_one, sub_self]

theorem zeroProj_of_perp {x : H} (hx : ⟪M.v₀, x⟫_ℂ = 0) : M.zeroProj x = 0 := by
  rw [zeroProj_apply, hx, zero_smul]

theorem perpProj_of_perp {x : H} (hx : ⟪M.v₀, x⟫_ℂ = 0) : M.perpProj x = x := by
  rw [perpProj_apply, hx, zero_smul, sub_zero]

theorem D_inner_left (x y : H) : ⟪M.D x, y⟫_ℂ = -⟪x, M.D y⟫_ℂ := by
  have h := (ContinuousLinearMap.adjoint_inner_right M.D x y).symm
  rw [M.antiHermitian] at h
  simpa using h

theorem G_inner_left (x y : H) : ⟪M.G x, y⟫_ℂ = ⟪x, M.G y⟫_ℂ := by
  have h := (ContinuousLinearMap.adjoint_inner_right M.G x y).symm
  rw [M.gamma5_selfAdjoint] at h
  exact h

theorem G_sq_apply (x : H) : M.G (M.G x) = x := by
  have := congrArg (fun T : H →L[ℂ] H => T x) M.gamma5_sq
  simpa using this

theorem anticomm_apply (x : H) : M.D (M.G x) + M.G (M.D x) = 0 := by
  have := congrArg (fun T : H →L[ℂ] H => T x) M.anticomm
  simpa using this

theorem inner_v0_D (x : H) : ⟪M.v₀, M.D x⟫_ℂ = 0 := by
  have h := M.D_inner_left M.v₀ x
  rw [M.v₀_ker, inner_zero_left] at h
  exact neg_eq_zero.mp h.symm

theorem inner_v0_G_of_perp {x : H} (hx : ⟪M.v₀, x⟫_ℂ = 0) : ⟪M.v₀, M.G x⟫_ℂ = 0 := by
  rw [← M.G_inner_left, M.v₀_chiral, inner_smul_left, hx, mul_zero]

theorem inner_v0_massOp_of_perp (m α : ℝ) {x : H} (hx : ⟪M.v₀, x⟫_ℂ = 0) :
    ⟪M.v₀, M.massOp m α x⟫_ℂ = 0 := by
  simp only [massOp, chiralExp, add_apply, smul_apply, one_apply_eq_self, inner_add_right,
    inner_smul_right, M.inner_v0_D, M.inner_v0_G_of_perp hx, hx, mul_zero, add_zero]

/-- `U(α)` is isometric (`‖chiralExp α x‖ = ‖x‖`) for all real `α`. -/
theorem chiralExp_norm (α : ℝ) (x : H) : ‖M.chiralExp α x‖ = ‖x‖ := by
  have hsq : ‖M.chiralExp α x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hinner : ⟪M.chiralExp α x, M.chiralExp α x⟫_ℂ = ⟪x, x⟫_ℂ := by
      simp only [chiralExp, add_apply, smul_apply, one_apply_eq_self, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right]
      have hGG : ⟪M.G x, M.G x⟫_ℂ = ⟪x, x⟫_ℂ := by rw [M.G_inner_left, M.G_sq_apply]
      have hGx : ⟪M.G x, x⟫_ℂ = ⟪x, M.G x⟫_ℂ := M.G_inner_left x x
      rw [hGG, hGx]
      simp only [map_mul, conj_I, Complex.conj_ofReal]
      have hcs : ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq α
      calc
        _ = ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) * ⟪x, x⟫_ℂ := by
          ring_nf; simp only [I_sq]; ring
        _ = ⟪x, x⟫_ℂ := by rw [hcs, one_mul]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  nlinarith [norm_nonneg (M.chiralExp α x), norm_nonneg x]

/-- Exact Pythagorean identity: `‖M(m, α) x‖² = ‖D x‖² + m² ‖x‖²` for all real `m, α` and `x ∈ H`. -/
theorem massOp_norm_sq (m α : ℝ) (x : H) :
    ‖M.massOp m α x‖ ^ 2 = ‖M.D x‖ ^ 2 + m ^ 2 * ‖x‖ ^ 2 := by
  have hcross : ⟪M.D x, M.chiralExp α x⟫_ℂ + ⟪M.chiralExp α x, M.D x⟫_ℂ = 0 := by
    simp only [chiralExp, add_apply, smul_apply, one_apply_eq_self, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, map_mul, conj_I, Complex.conj_ofReal]
    have h1 : ⟪M.D x, x⟫_ℂ + ⟪x, M.D x⟫_ℂ = 0 := by rw [M.D_inner_left]; ring
    have h2 : ⟪M.D x, M.G x⟫_ℂ = ⟪M.G x, M.D x⟫_ℂ := by
      have hDG : M.D (M.G x) = -M.G (M.D x) := eq_neg_of_add_eq_zero_left (M.anticomm_apply x)
      rw [M.D_inner_left, hDG, inner_neg_right, neg_neg, M.G_inner_left]
    rw [h2]
    linear_combination (Real.cos α : ℂ) * h1
  have hinner : ⟪M.massOp m α x, M.massOp m α x⟫_ℂ =
      ⟪M.D x, M.D x⟫_ℂ + ((m : ℂ) ^ 2) * ⟪M.chiralExp α x, M.chiralExp α x⟫_ℂ := by
    simp only [massOp, add_apply, smul_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    linear_combination (m : ℂ) * hcross
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    M.chiralExp_norm α x] at hinner
  have hcast : ((‖M.massOp m α x‖ ^ 2 : ℝ) : ℂ) = ((‖M.D x‖ ^ 2 + m ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact hinner
  exact Complex.ofReal_injective hcast

/-- For all real `m, α ∈ ℝ`, `M(m, α)` is bijective if and only if `m ≠ 0`. -/
theorem massOp_bijective_iff (m α : ℝ) :
    Function.Bijective (M.massOp m α) ↔ m ≠ 0 := by
  constructor
  · intro hbij hm
    subst hm
    have hv0 : M.massOp 0 α M.v₀ = 0 := by
      simp [massOp, M.v₀_ker]
    have hvne : M.v₀ ≠ 0 := by
      intro h
      have hn := M.v₀_norm
      rw [h, norm_zero] at hn
      norm_num at hn
    exact hvne (hbij.1 (hv0.trans (map_zero _).symm))
  · intro hm
    have hinj : Function.Injective (M.massOp m α).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : M.massOp m α x = 0 := hx
      have hsq : ‖M.massOp m α x‖ ^ 2 = 0 := by simp [hx']
      rw [M.massOp_norm_sq] at hsq
      have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
      have hnx2 : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖M.D x‖, sq_nonneg ‖x‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnx2)
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Action of `M(m, α)` on the chiral zero mode: `M(m, α) v₀ = (m e^{i s α}) v₀`. -/
theorem massOp_v0 (m α : ℝ) :
    M.massOp m α M.v₀ = ((m : ℂ) * Complex.exp (I * (M.s : ℂ) * (α : ℂ))) • M.v₀ := by
  simp only [massOp, chiralExp, add_apply, smul_apply, one_apply_eq_self, M.v₀_ker, zero_add,
    M.v₀_chiral, smul_smul, ← add_smul]
  congr 1
  have hexp : Complex.exp (I * (M.s : ℂ) * (α : ℂ)) =
      (Real.cos α : ℂ) + I * (Real.sin α : ℂ) * (M.s : ℂ) := by
    have hmul : I * (M.s : ℂ) * (α : ℂ) = ((M.s * α : ℝ) : ℂ) * I := by push_cast; ring
    rw [hmul, Complex.exp_mul_I]
    rcases M.s_sign with hs | hs
    · rw [hs]; simp; ring
    · rw [hs]; simp; ring
  rw [hexp]

/-- Exact inverse of `M(m, α)` for `m ≠ 0`. -/
def massInv (m α : ℝ) (hm : m ≠ 0) : H →L[ℂ] H :=
  ((LinearEquiv.ofBijective (M.massOp m α).toLinearMap (M.massOp_bijective_iff m α |>.mpr hm)).symm.toLinearMap).toContinuousLinearMap

theorem massOp_massInv (m α : ℝ) (hm : m ≠ 0) (x : H) :
    M.massOp m α (M.massInv m α hm x) = x :=
  (LinearEquiv.ofBijective (M.massOp m α).toLinearMap
    (M.massOp_bijective_iff m α |>.mpr hm)).apply_symm_apply x

theorem massInv_massOp (m α : ℝ) (hm : m ≠ 0) (x : H) :
    M.massInv m α hm (M.massOp m α x) = x :=
  (LinearEquiv.ofBijective (M.massOp m α).toLinearMap
    (M.massOp_bijective_iff m α |>.mpr hm)).symm_apply_apply x

theorem massInv_v0 (m α : ℝ) (hm : m ≠ 0) :
    M.massInv m α hm M.v₀ = M.poleTerm m α M.v₀ := by
  let lam : ℂ := (m : ℂ) * Complex.exp (I * (M.s : ℂ) * (α : ℂ))
  have hne : lam ≠ 0 := mul_ne_zero (by exact_mod_cast hm) (Complex.exp_ne_zero _)
  have h := congrArg (M.massInv m α hm) (M.massOp_v0 m α)
  rw [M.massInv_massOp, map_smul] at h
  change M.massInv m α hm M.v₀ = (lam⁻¹ • M.zeroProj) M.v₀
  rw [smul_apply, M.zeroProj_v0]
  calc
    M.massInv m α hm M.v₀ = (lam⁻¹ * lam) • M.massInv m α hm M.v₀ := by
      rw [inv_mul_cancel₀ hne, one_smul]
    _ = lam⁻¹ • (lam • M.massInv m α hm M.v₀) := by rw [smul_smul]
    _ = lam⁻¹ • M.v₀ := by rw [← h]

theorem inner_v0_massInv_of_perp (m α : ℝ) (hm : m ≠ 0) {x : H} (hx : ⟪M.v₀, x⟫_ℂ = 0) :
    ⟪M.v₀, M.massInv m α hm x⟫_ℂ = 0 := by
  let y := M.massInv m α hm x
  have hy : M.massOp m α y = x := M.massOp_massInv m α hm x
  have hsplit : y = ⟪M.v₀, y⟫_ℂ • M.v₀ + M.perpProj y := by
    rw [perpProj_apply]; abel
  have hinner : ⟪M.v₀, M.massOp m α y⟫_ℂ =
      ⟪M.v₀, y⟫_ℂ * ((m : ℂ) * Complex.exp (I * (M.s : ℂ) * (α : ℂ))) := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_smul, M.massOp_v0, inner_add_right,
      M.inner_v0_massOp_of_perp m α (M.inner_v0_perpProj y), add_zero,
      inner_smul_right, inner_smul_right, M.inner_v0_self, mul_one]
  rw [hy, hx] at hinner
  have hne : (m : ℂ) * Complex.exp (I * (M.s : ℂ) * (α : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hm) (Complex.exp_ne_zero _)
  exact (mul_eq_zero.mp hinner.symm).resolve_right hne

/-- The operator `D + P₀` is bijective, yielding the exact pseudoinverse `D_⊥⁻¹ = (D + P₀)⁻¹ P_⊥`
on `(ker D)⊥` that vanishes on `v₀`. -/
theorem D_add_zeroProj_bijective : Function.Bijective (M.D + M.zeroProj).toLinearMap := by
  have hinj : Function.Injective (M.D + M.zeroProj).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : M.D x + M.zeroProj x = 0 := hx
    have h0 : ⟪M.v₀, M.D x + M.zeroProj x⟫_ℂ = 0 := by rw [hx', inner_zero_right]
    rw [inner_add_right, M.inner_v0_D, zero_add, zeroProj_apply, inner_smul_right,
      M.inner_v0_self, mul_one] at h0
    have hDx : M.D x = 0 := by
      rw [M.zeroProj_of_perp h0, add_zero] at hx'
      exact hx'
    obtain ⟨c, rfl⟩ := M.ker_eq_span x hDx
    rw [inner_smul_right, M.inner_v0_self, mul_one] at h0
    rw [h0, zero_smul]
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Pseudoinverse `D_⊥⁻¹` of `D`: vanishes on `ker D = span{v₀}` and inverts `D` on `(ker D)⊥`. -/
def diracPerpInv : H →L[ℂ] H :=
  (((LinearEquiv.ofBijective (M.D + M.zeroProj).toLinearMap M.D_add_zeroProj_bijective).symm.toLinearMap).toContinuousLinearMap).comp M.perpProj

theorem diracPerpInv_v0 : M.diracPerpInv M.v₀ = 0 := by
  simp [diracPerpInv, M.perpProj_v0]

theorem inner_v0_diracPerpInv (x : H) : ⟪M.v₀, M.diracPerpInv x⟫_ℂ = 0 := by
  let e := LinearEquiv.ofBijective (M.D + M.zeroProj).toLinearMap M.D_add_zeroProj_bijective
  let y := e.symm (M.perpProj x)
  have hy : M.D y + M.zeroProj y = M.perpProj x := e.apply_symm_apply (M.perpProj x)
  have hinner := congrArg (fun z => ⟪M.v₀, z⟫_ℂ) hy
  simp only [inner_add_right, M.inner_v0_D, zero_add, zeroProj_apply, inner_smul_right,
    M.inner_v0_self, mul_one, M.inner_v0_perpProj] at hinner
  exact hinner

theorem D_diracPerpInv (x : H) : M.D (M.diracPerpInv x) = M.perpProj x := by
  let e := LinearEquiv.ofBijective (M.D + M.zeroProj).toLinearMap M.D_add_zeroProj_bijective
  have hy : M.D (M.diracPerpInv x) + M.zeroProj (M.diracPerpInv x) = M.perpProj x :=
    e.apply_symm_apply (M.perpProj x)
  rw [M.zeroProj_of_perp (M.inner_v0_diracPerpInv x), add_zero] at hy
  exact hy

theorem diracPerpInv_D (x : H) : M.diracPerpInv (M.D x) = M.perpProj x := by
  let e := LinearEquiv.ofBijective (M.D + M.zeroProj).toLinearMap M.D_add_zeroProj_bijective
  have hp : M.perpProj (M.D x) = M.D x := M.perpProj_of_perp (M.inner_v0_D x)
  have hD : (M.D + M.zeroProj) (M.perpProj x) = M.D x := by
    rw [add_apply, M.zeroProj_of_perp (M.inner_v0_perpProj x), add_zero,
      perpProj_apply, map_sub, map_smul, M.v₀_ker, smul_zero, sub_zero]
  change e.symm (M.perpProj (M.D x)) = M.perpProj x
  rw [hp, ← hD]
  exact e.symm_apply_apply (M.perpProj x)

/-- **Uniform `O(m)` resolvent approximation (`Ai:2024cnp#EQ-03`, `Ai:2020ptm#EQ-22`)**:
for ALL nonzero real `m ≠ 0` and ALL real `α`, subtracting the chiral zero-mode pole
`(m e^{i s α})⁻¹ P₀` leaves `D_⊥⁻¹` up to operator norm `|m| · ‖D_⊥⁻¹‖²`. -/
theorem resolvent_error_bound (m α : ℝ) (hm : m ≠ 0) :
    ‖M.massInv m α hm - M.poleTerm m α - M.diracPerpInv‖ ≤ |m| * ‖M.diracPerpInv‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let y : H := (M.massInv m α hm - M.poleTerm m α - M.diracPerpInv) x
  have hx_split : x = ⟪M.v₀, x⟫_ℂ • M.v₀ + M.perpProj x := by
    rw [perpProj_apply]; abel
  have hpole_perp : M.poleTerm m α (M.perpProj x) = 0 := by
    rw [poleTerm, smul_apply, M.zeroProj_of_perp (M.inner_v0_perpProj x), smul_zero]
  have hy_eq : y = M.massInv m α hm (M.perpProj x) - M.diracPerpInv x := by
    dsimp only [y]
    rw [sub_apply, sub_apply]
    have hdiff : M.massInv m α hm x - M.poleTerm m α x = M.massInv m α hm (M.perpProj x) := by
      conv_lhs => rw [hx_split]
      rw [map_add, map_smul, map_add, map_smul, M.massInv_v0, hpole_perp, add_zero]
      abel
    rw [hdiff]
  have hy_perp : ⟪M.v₀, y⟫_ℂ = 0 := by
    rw [hy_eq, inner_sub_right,
      M.inner_v0_massInv_of_perp m α hm (M.inner_v0_perpProj x),
      M.inner_v0_diracPerpInv, sub_zero]
  have hMy : M.massOp m α y = -(m : ℂ) • M.chiralExp α (M.diracPerpInv x) := by
    rw [hy_eq, map_sub, M.massOp_massInv]
    simp only [massOp, add_apply, smul_apply, M.D_diracPerpInv, sub_add_eq_sub_sub, sub_self,
      zero_sub, neg_smul]
  have hDy_le : ‖M.D y‖ ≤ ‖M.massOp m α y‖ := by
    have hsq := M.massOp_norm_sq m α y
    nlinarith [norm_nonneg (M.D y), norm_nonneg (M.massOp m α y), sq_nonneg m, sq_nonneg ‖y‖]
  have hy_rec : M.diracPerpInv (M.D y) = y := by
    rw [M.diracPerpInv_D, M.perpProj_of_perp hy_perp]
  calc
    ‖y‖ = ‖M.diracPerpInv (M.D y)‖ := by rw [hy_rec]
    _ ≤ ‖M.diracPerpInv‖ * ‖M.D y‖ := M.diracPerpInv.le_opNorm (M.D y)
    _ ≤ ‖M.diracPerpInv‖ * ‖M.massOp m α y‖ :=
      mul_le_mul_of_nonneg_left hDy_le (norm_nonneg _)
    _ = ‖M.diracPerpInv‖ * (|m| * ‖M.diracPerpInv x‖) := by
      rw [hMy, norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, M.chiralExp_norm]
    _ ≤ ‖M.diracPerpInv‖ * (|m| * (‖M.diracPerpInv‖ * ‖x‖)) := by
      gcongr
      exact M.diracPerpInv.le_opNorm x
    _ = |m| * ‖M.diracPerpInv‖ ^ 2 * ‖x‖ := by ring

/-- As `m → 0` (`m ≠ 0`), `M(m, α)⁻¹ - (m e^{i s α})⁻¹ P₀ → D_⊥⁻¹` in operator norm. -/
theorem tendsto_resolvent_sub_pole (α : ℝ) :
    Tendsto (fun m : ℝ => if hm : m ≠ 0 then M.massInv m α hm - M.poleTerm m α else 0)
      (𝓝[≠] (0 : ℝ)) (𝓝 M.diracPerpInv) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := ‖M.diracPerpInv‖ ^ 2 + 1
  have hC : 0 < C := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hC))] with m hm hball
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hm
  rw [dist_eq_norm]
  split_ifs
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    have hbd := M.resolvent_error_bound m α hm
    have hlt : |m| * ‖M.diracPerpInv‖ ^ 2 < ε := by
      have h1 : |m| * ‖M.diracPerpInv‖ ^ 2 ≤ |m| * C := by
        gcongr; dsimp [C]; linarith
      have h2 : |m| * C < ε := (lt_div_iff₀ hC).mp hball
      linarith
    exact lt_of_le_of_lt hbd hlt
  · contradiction

/-- For a left-handed zero mode (`s = -1`) and all real `m, α`, `poleTerm m α = (m e^{-i α})⁻¹ P₀`
(a genuine simple pole for `m ≠ 0` matching `Ai:2024cnp#EQ-03` and `Ai:2020ptm#EQ-22`;
totalized to `0` at `m = 0` via `0⁻¹ = 0`). -/
theorem poleTerm_left (hs : M.s = -1) (m α : ℝ) :
    M.poleTerm m α = (((m : ℂ) * Complex.exp (-(I * (α : ℂ))))⁻¹) • M.zeroProj := by
  simp [poleTerm, hs]

/-- For a right-handed zero mode (`s = +1`) and all real `m, α`, `poleTerm m α = (m e^{i α})⁻¹ P₀`
(a genuine simple pole for `m ≠ 0`; totalized to `0` at `m = 0` via `0⁻¹ = 0`). -/
theorem poleTerm_right (hs : M.s = 1) (m α : ℝ) :
    M.poleTerm m α = (((m : ℂ) * Complex.exp (I * (α : ℂ)))⁻¹) • M.zeroProj := by
  simp [poleTerm, hs]

end ChiralDiracModel

/-! ### Non-vacuity witness: explicit 3D `ChiralDiracModel` -/

/-- Explicit 3-dimensional anti-Hermitian operator `D` on `ℂ³`; for `ω ≠ 0` (enforced in
`sampleChiralDiracModel`), it has 1D left-handed kernel `span{e₀}` and a nonzero chiral pair
on `{e₁, e₂}` (at `ω = 0`, `sampleD 0 = 0`). -/
def sampleD (ω : ℝ) : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![0, (ω : ℂ) * x 2, -(ω : ℂ) * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring })

def sampleG : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![-x 0, x 1, -x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp })

def sampleV0 : EuclideanSpace ℂ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℂ)).symm ![1, 0, 0]

/-- Non-vacuity witness for `ChiralDiracModel` with `s = -1` and nonzero frequency `ω ≠ 0`. -/
def sampleChiralDiracModel (ω : ℝ) (hω : ω ≠ 0) :
    ChiralDiracModel (EuclideanSpace ℂ (Fin 3)) where
  D := sampleD ω
  G := sampleG
  v₀ := sampleV0
  s := -1
  antiHermitian := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, sampleD,
      Complex.conj_ofReal]
    ring
  gamma5_selfAdjoint := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, sampleG]
  gamma5_sq := by
    ext x i
    fin_cases i <;> simp [sampleG]
  anticomm := by
    ext x i
    fin_cases i <;> simp [sampleD, sampleG]
  v₀_norm := by
    rw [EuclideanSpace.norm_eq]
    simp [sampleV0, Fin.sum_univ_three]
  v₀_ker := by
    ext i
    fin_cases i <;> simp [sampleD, sampleV0]
  v₀_chiral := by
    ext i
    fin_cases i <;> simp [sampleG, sampleV0]
  s_sign := Or.inl rfl
  ker_eq_span := by
    intro x hx
    refine ⟨x 0, ?_⟩
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 1) hx
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v 2) hx
    simp only [sampleD, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.zero_apply, Fin.isValue] at h1 h2
    have h1' : (ω : ℂ) * x 2 = 0 := by simpa using h1
    have h2' : -(ω : ℂ) * x 1 = 0 := by simpa using h2
    have hωC : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    have hx2 : x 2 = 0 := (mul_eq_zero.mp h1').resolve_left hωC
    have hx1 : x 1 = 0 := (mul_eq_zero.mp h2').resolve_left (neg_ne_zero.mpr hωC)
    ext i
    fin_cases i <;> simp [sampleV0, hx1, hx2]

/-! ## Headline Provenance Records -/

/-- Headline provenance for the printed BPST zero mode (`Ai:2020ptm#EQ-22`). -/
def zeroMode_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-22"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_162.diracOp_printed_left_barred"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 593
    lineEnd := 629
    latexLabel := some "eq:masspertE"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-09"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

/-- Headline provenance for the complex-mass zero-mode resolvent expansion (`Ai:2024cnp#EQ-03`). -/
def resolvent_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_162.ChiralDiracModel.resolvent_error_bound"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 410
    lineEnd := 415
  }
  validityLimits := ["Ai:2024cnp#LIMIT-02"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_162
