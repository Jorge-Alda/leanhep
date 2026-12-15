/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Nucleon mass-spurion couplings under the chiral field redefinition (`T001-35`)

`Ai:2025quf` (`clearingcomment.tex`) considers the spurion-consistent nucleon
terms `-c₁ N̄ (M† P_L + M P_R) N - c₂ N̄ (U M U P_L + U† M† U† P_R) N`
(`#EQ-07`, L211-L213) and `-c₃ Tr[MU + M†U†] N̄ (U P_L + U† P_R) N` (`#EQ-08`,
L215-L217). It states that after `N = (u† P_L + u P_R) 𝒩` with `U = u²` the
`c₁, c₂` terms give `L_{πpn} ∼ (θ̄ + ξ) π⁺ p̄ n` (`#CLAIM-01`, L214), and that the
same redefinition removes the CP-odd charged-pion couplings of `c₃`
(`#CLAIM-02`, L218).

A bilinear `N̄ (L P_L + R P_R) N` is recorded by the flavour pair `(L, R)`
(`ChiralPair`). The redefinition acts as `(L, R) ↦ (u† L u†, u R u)`
(`redef`). This is the chiral-component rule `N_L = u† 𝒩_L`, `N_R = u 𝒩_R`; it
is taken as the definition here, not derived from Dirac matrices. The scalar
(CP-odd for pions) part is `(L + R)/2` and the pseudoscalar part is
`(R - L)/2`. Flavour index `0` is `u`/`p` and `1` is `d`/`n`, so the `(0,1)`
entry is the `p̄ n` coupling.

1. **Exact, all orders in the pion fields** (unitary `u`, `U = u²`, any
   flavour number). `c₁ ↦ (X†, X)` and `c₂ ↦ (X, X†)` with `X = u M u`
   (`redef_c1`, `redef_c2`). So `c₁` and `c₂` have the same scalar part and
   opposite pseudoscalar parts (`scalarPart_c1_eq_c2`,
   `pseudoPart_c1_eq_neg_c2`). The `c₃` nucleon structure becomes `(1, 1)`
   (`redef_c3`), so every off-diagonal (charge-changing, `p̄ n`) entry of its
   scalar and pseudoscalar parts vanishes (`c3_offDiag_zero`). The `c₃` term
   then has no `π⁺ p̄ n` coupling at any order.
2. **First order around `U₀ = diag(e^{iφ₁}, e^{iφ₂})`** (two flavours,
   `M = diag(m₁ e^{iβ/2}, m₂ e^{iβ/2})` with `β = θ̄`). The parametrization is
   `U = u₀ e^{iP} u₀` with `u₀ = diag(e^{iφ₁/2}, e^{iφ₂/2})`, and `P` Hermitian
   carries the pion fields. The first-order objects are **defined** by the
   standard first-order formulas: `δU = i u₀ P u₀` (`dU`); `δu = sylv δU`,
   which solves `u₀ δu + δu u₀ = δU` when `a, b, a + b ≠ 0` (`sylv_solves`);
   and `δX = δu M u₀ + u₀ M δu` (`dX`). Both off-diagonal entries of `δX`
   carry the same factor `K = i a b (a μ₁ + b μ₂)/(a + b)` (`dX_01`,
   `dX_10`). For Hermitian `P`, the `p̄ n` entry of the scalar part of the
   first-order `c₁` pair `(δX†, δX)` is `Re K · P₀₁`, and that of its
   pseudoscalar part is `i Im K · P₀₁` (`scalar_offDiag`, `pseudo_offDiag`).
   The first-order `c₂` pair `(δX, δX†)` has the same scalar entry
   (`scalar_offDiag_c2`).
3. **Exact trigonometric form.** With `Σ = β + φ₁ + φ₂`,
   `δ = (φ₁ - φ₂)/4` and `cos δ ≠ 0`:
   `Re K = -(m₁ sin(Σ/2 + δ) + m₂ sin(Σ/2 - δ))/(2 cos δ)` (`Kang_eq`,
   `Kang_re`).
4. **Vacuum conditions.** The relations used are (C1) `φ₁ + φ₂ = ξ`, the
   large-`|λ|` relation printed as approximate at L206, and here assumed
   exactly, and (C2) `m₁ sin(β/2 + φ₁) = m₂ sin(β/2 + φ₂)`. Assume
   `m₁, m₂ > 0` and `|φ₁ - φ₂| < 2π`. Under these, `β + ξ = 0` forces
   `φ₁ = φ₂` and `Re K = 0` exactly (`Kang_re_eq_zero_of_sum_zero`). For equal
   masses with `cos((β + ξ)/2) ≠ 0`, `Re K = -m sin((β + ξ)/2)` exactly
   (`Kang_re_equal_mass`). For `ξ = 0`, the vacuum `φ₁ = φ₂ = 0` with equal
   masses gives `Re K = -m sin(β/2)`, which is nonzero when `sin(β/2) ≠ 0`
   (`Kang_re_xi_zero`). In the small-angle linearization (sin → argument,
   cos → 1, (C2) linearized), the linearized coefficient
   `κ_lin = -(m₁(Σ/2 + δ) + m₂(Σ/2 - δ))/2` satisfies
   `8(m₁ + m₂) κ_lin = -(β + ξ)(m₁² + 6m₁m₂ + m₂²)` (`smallAngle_coefficient`).
5. **`c₃` neutral pion.** `Tr(M δU)` contains only the diagonal entries of
   `P` (`trace_M_dU`). For `P₀₀ = p`, `P₁₁ = -p`, the first-order variation
   of `Tr(MU + M†U†)`, defined as `t + conj t` with `t = Tr(M δU)`, is
   `-2p (m₁ sin(β/2 + φ₁) - m₂ sin(β/2 + φ₂))` (`c3_neutral_tadpole`), which
   vanishes under (C2) (`c3_neutral_tadpole_zero`).

**Scope honesty.** The chiral-pair rule for the redefinition is a definition.
`δU`, `δu`, `δX` and the `c₃` variation `t + conj t` are defined by the
first-order formulas above. That they are the first-order expansions of
`e^{iP}`, of the matrix square root and of `Tr(MU + M†U†)` is not proved here.
The coefficients refer to the symmetric parametrization `U = u₀ e^{iP} u₀`;
rephasing the charged pion field multiplies the `P₀₁` coefficients by a common
phase, and this is not formalized. (C1) is an approximation in the paper, used
here as an exact hypothesis. The small-angle statement is about the
linearized expressions, not a limit theorem. The neutron-EDM conclusion of
`#CLAIM-02` and loop effects are not formalized.

- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L201-L218` (`Ai:2025quf#EQ-07`,
  `#EQ-08`, `#CLAIM-01`, `#CLAIM-02`)
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.NucleonSpurion

open Matrix Complex

variable {n : Type*} [Fintype n]

/-- A chiral nucleon bilinear `N̄ (L P_L + R P_R) N` is recorded by its pair of
flavour matrices `(L, R)`. -/
structure ChiralPair (n : Type*) [Fintype n] where
  L : Matrix n n ℂ
  R : Matrix n n ℂ

/-- Effect of the field redefinition `N = (u† P_L + u P_R) 𝒩` on the flavour
matrices: `N̄ L P_L N = 𝒩̄ (u† L u†) P_L 𝒩` and
`N̄ R P_R N = 𝒩̄ (u R u) P_R 𝒩`. -/
def redef (u : Matrix n n ℂ) (B : ChiralPair n) : ChiralPair n :=
  ⟨uᴴ * B.L * uᴴ, u * B.R * u⟩

/-- Scalar (`𝒩̄ S 𝒩`) part: `S = (L + R) / 2`. -/
noncomputable def scalarPart (B : ChiralPair n) : Matrix n n ℂ := (1 / 2 : ℂ) • (B.L + B.R)

/-- Pseudoscalar (`𝒩̄ P γ₅ 𝒩`) part: `P = (R - L) / 2`. -/
noncomputable def pseudoPart (B : ChiralPair n) : Matrix n n ℂ := (1 / 2 : ℂ) • (B.R - B.L)

/-- `c₁` structure `M† P_L + M P_R`. -/
def c1Pair (M : Matrix n n ℂ) : ChiralPair n := ⟨Mᴴ, M⟩

/-- `c₂` structure `U M U P_L + U† M† U† P_R`. -/
def c2Pair (M U : Matrix n n ℂ) : ChiralPair n := ⟨U * M * U, Uᴴ * Mᴴ * Uᴴ⟩

/-- `c₃` nucleon structure `U P_L + U† P_R` (the trace prefactor is a scalar). -/
def c3Pair (U : Matrix n n ℂ) : ChiralPair n := ⟨U, Uᴴ⟩

variable {u : Matrix n n ℂ}

/-- **`c₁` after the redefinition.** With `X = u M u`: `(X†, X)`. -/
theorem redef_c1 (M : Matrix n n ℂ) :
    redef u (c1Pair M) = ⟨(u * M * u)ᴴ, u * M * u⟩ := by
  simp [redef, c1Pair, conjTranspose_mul, Matrix.mul_assoc]

/-- **`c₂` after the redefinition**, for unitary `u` and `U = u²`: `(X, X†)`. -/
theorem redef_c2 [DecidableEq n] (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) (M : Matrix n n ℂ) :
    redef u (c2Pair M (u * u)) = ⟨u * M * u, (u * M * u)ᴴ⟩ := by
  simp only [redef, c2Pair, conjTranspose_mul, ChiralPair.mk.injEq]
  constructor
  · calc uᴴ * (u * u * M * (u * u)) * uᴴ
        = (uᴴ * u) * u * M * u * (u * uᴴ) := by simp only [Matrix.mul_assoc]
      _ = u * M * u := by rw [hu, hu']; simp [Matrix.mul_assoc]
  · calc u * (uᴴ * uᴴ * Mᴴ * (uᴴ * uᴴ)) * u
        = (u * uᴴ) * uᴴ * Mᴴ * uᴴ * (uᴴ * u) := by simp only [Matrix.mul_assoc]
      _ = uᴴ * (Mᴴ * uᴴ) := by rw [hu, hu']; simp [Matrix.mul_assoc]

/-- **`c₃` after the redefinition**, for unitary `u` and `U = u²`: the nucleon
structure becomes the identity `(1, 1)`, at all orders in the pion fields. -/
theorem redef_c3 [DecidableEq n] (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) :
    redef u (c3Pair (u * u)) = ⟨1, 1⟩ := by
  simp only [redef, c3Pair, conjTranspose_mul, ChiralPair.mk.injEq]
  constructor
  · calc uᴴ * (u * u) * uᴴ = (uᴴ * u) * (u * uᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu, hu', Matrix.one_mul]
  · calc u * (uᴴ * uᴴ) * u = (u * uᴴ) * (uᴴ * u) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hu, hu', Matrix.one_mul]

/-- `c₁` and `c₂` have the same scalar part `(X + X†)/2` after the redefinition. -/
theorem scalarPart_c1_eq_c2 [DecidableEq n] (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) (M : Matrix n n ℂ) :
    scalarPart (redef u (c1Pair M)) = scalarPart (redef u (c2Pair M (u * u))) := by
  rw [redef_c1, redef_c2 hu hu']
  simp [scalarPart, add_comm]

/-- `c₁` and `c₂` have opposite pseudoscalar parts after the redefinition. -/
theorem pseudoPart_c1_eq_neg_c2 [DecidableEq n] (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) (M : Matrix n n ℂ) :
    pseudoPart (redef u (c1Pair M)) = -pseudoPart (redef u (c2Pair M (u * u))) := by
  rw [redef_c1, redef_c2 hu hu']
  simp only [pseudoPart, ← smul_neg, neg_sub]

/-- **No charge-changing `c₃` coupling.** After the redefinition, every
off-diagonal flavour entry (such as `p̄ n`) of the `c₃` scalar and pseudoscalar
parts vanishes, to all orders in the pion fields. -/
theorem c3_offDiag_zero [DecidableEq n] (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) {i j : n} (hij : i ≠ j) :
    scalarPart (redef u (c3Pair (u * u))) i j = 0 ∧
      pseudoPart (redef u (c3Pair (u * u))) i j = 0 := by
  rw [redef_c3 hu hu']
  simp [scalarPart, pseudoPart, one_apply_ne hij]

section FirstOrder

/-- Diagonal vacuum square root `u₀ = diag(a, b)`. -/
def u0 (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![a, b]

/-- First-order variation of `U = u₀ exp(iP) u₀` (pion fields absorbed in `P`):
`δU = i u₀ P u₀`. -/
def dU (a b : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (I : ℂ) • (u0 a b * P * u0 a b)

/-- Solution of the Sylvester equation `u₀ δu + δu u₀ = D` for diagonal
`u₀ = diag(a, b)`: `δu_{jk} = D_{jk} / (u₀_j + u₀_k)`. -/
noncomputable def sylv (a b : ℂ) (D : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => D i j / (![a, b] i + ![a, b] j)

/-- `sylv` solves `u₀ δu + δu u₀ = D` when all `u₀_j + u₀_k ≠ 0`. -/
theorem sylv_solves {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (D : Matrix (Fin 2) (Fin 2) ℂ) :
    u0 a b * sylv a b D + sylv a b D * u0 a b = D := by
  have h2a : a + a ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero ha
  have h2b : b + b ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hb
  have hba : b + a ≠ 0 := by rwa [add_comm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u0, sylv, diagonal_mul, mul_diagonal] <;> field_simp

/-- First-order variation of `X = u M u`: `δX = δu M u₀ + u₀ M δu`. -/
noncomputable def dX (a b μ₁ μ₂ : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let du := sylv a b (dU a b P)
  du * diagonal ![μ₁, μ₂] * u0 a b + u0 a b * diagonal ![μ₁, μ₂] * du

/-- The common off-diagonal coefficient `K = i a b (a μ₁ + b μ₂) / (a + b)`. -/
noncomputable def Kcoef (a b μ₁ μ₂ : ℂ) : ℂ := I * a * b * (a * μ₁ + b * μ₂) / (a + b)

theorem dX_01 (a b μ₁ μ₂ : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    dX a b μ₁ μ₂ P 0 1 = Kcoef a b μ₁ μ₂ * P 0 1 := by
  simp [dX, dU, sylv, u0, Kcoef, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem dX_10 (a b μ₁ μ₂ : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    dX a b μ₁ μ₂ P 1 0 = Kcoef a b μ₁ μ₂ * P 1 0 := by
  simp [dX, dU, sylv, u0, Kcoef, Matrix.mul_apply, Fin.sum_univ_two]
  rw [add_comm b a]
  ring

theorem scalarPart_apply (B : ChiralPair n) (i j : n) :
    scalarPart B i j = (1 / 2 : ℂ) * (B.L i j + B.R i j) := rfl

theorem pseudoPart_apply (B : ChiralPair n) (i j : n) :
    pseudoPart B i j = (1 / 2 : ℂ) * (B.R i j - B.L i j) := rfl

/-- **First-order `p̄ n` scalar coupling of `c₁`.** For Hermitian `P`, the
`(0,1)` entry of the scalar part of the first-order `c₁` pair `(δX†, δX)` is
`Re K · P₀₁`. -/
theorem scalar_offDiag (a b μ₁ μ₂ : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : Pᴴ = P) :
    scalarPart ⟨(dX a b μ₁ μ₂ P)ᴴ, dX a b μ₁ μ₂ P⟩ 0 1 =
      ((Kcoef a b μ₁ μ₂).re : ℂ) * P 0 1 := by
  have h10 : star (P 1 0) = P 0 1 := by
    have := congrFun (congrFun hP 0) 1
    simpa [conjTranspose_apply] using this
  rw [scalarPart_apply]
  simp only [conjTranspose_apply, dX_01, dX_10, star_mul', h10]
  rw [show star (Kcoef a b μ₁ μ₂) = (starRingEnd ℂ) (Kcoef a b μ₁ μ₂) from rfl,
    Complex.re_eq_add_conj]
  ring

/-- **First-order `p̄ n` scalar coupling of `c₂`.** The first-order `c₂` pair is
`(δX, δX†)`; its scalar `(0,1)` entry is the same `Re K · P₀₁`. -/
theorem scalar_offDiag_c2 (a b μ₁ μ₂ : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : Pᴴ = P) :
    scalarPart ⟨dX a b μ₁ μ₂ P, (dX a b μ₁ μ₂ P)ᴴ⟩ 0 1 =
      ((Kcoef a b μ₁ μ₂).re : ℂ) * P 0 1 := by
  rw [← scalar_offDiag a b μ₁ μ₂ P hP, scalarPart_apply, scalarPart_apply, add_comm]

/-- First-order pseudoscalar `(0,1)` entry of the `c₁` pair: `i Im K · P₀₁`. -/
theorem pseudo_offDiag (a b μ₁ μ₂ : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : Pᴴ = P) :
    pseudoPart ⟨(dX a b μ₁ μ₂ P)ᴴ, dX a b μ₁ μ₂ P⟩ 0 1 =
      (I * (Kcoef a b μ₁ μ₂).im : ℂ) * P 0 1 := by
  have h10 : star (P 1 0) = P 0 1 := by
    have := congrFun (congrFun hP 0) 1
    simpa [conjTranspose_apply] using this
  rw [pseudoPart_apply]
  simp only [conjTranspose_apply, dX_01, dX_10, star_mul', h10]
  rw [show star (Kcoef a b μ₁ μ₂) = (starRingEnd ℂ) (Kcoef a b μ₁ μ₂) from rfl,
    Complex.im_eq_sub_conj]
  field_simp

end FirstOrder

section Angles

/-- Vacuum data in angles: `a = e^{iφ₁/2}`, `b = e^{iφ₂/2}`,
`μⱼ = mⱼ e^{iβ/2}` (`β = θ̄`). -/
noncomputable def Kang (m₁ m₂ β φ₁ φ₂ : ℝ) : ℂ :=
  Kcoef (exp ((φ₁ / 2 : ℝ) * I)) (exp ((φ₂ / 2 : ℝ) * I))
    ((m₁ : ℂ) * exp ((β / 2 : ℝ) * I)) ((m₂ : ℂ) * exp ((β / 2 : ℝ) * I))

/-- **Exact angle form of `K`.** With `Σ = β + φ₁ + φ₂` and
`δ = (φ₁ - φ₂)/4`, and `cos δ ≠ 0`:
`K = i (m₁ e^{i(Σ/2+δ)} + m₂ e^{i(Σ/2-δ)}) / (2 cos δ)`. -/
theorem Kang_eq (m₁ m₂ β φ₁ φ₂ : ℝ) (hc : Real.cos ((φ₁ - φ₂) / 4) ≠ 0) :
    Kang m₁ m₂ β φ₁ φ₂ =
      I * ((m₁ : ℂ) * exp ((((β + φ₁ + φ₂) / 2 + (φ₁ - φ₂) / 4 : ℝ)) * I) +
        (m₂ : ℂ) * exp ((((β + φ₁ + φ₂) / 2 - (φ₁ - φ₂) / 4 : ℝ)) * I)) /
        (2 * (Real.cos ((φ₁ - φ₂) / 4) : ℂ)) := by
  set σ : ℝ := (φ₁ + φ₂) / 4
  set δ : ℝ := (φ₁ - φ₂) / 4
  set x := exp ((σ : ℂ) * I)
  set y := exp ((δ : ℂ) * I)
  set z := exp (((β / 2 : ℝ) : ℂ) * I)
  have hy : y ≠ 0 := exp_ne_zero _
  have ha : exp ((φ₁ / 2 : ℝ) * I) = x * y := by
    rw [← exp_add]; congr 1; simp only [σ, δ]; push_cast; ring
  have hb : exp ((φ₂ / 2 : ℝ) * I) = x * y⁻¹ := by
    rw [← exp_neg, ← exp_add]; congr 1; simp only [σ, δ]; push_cast; ring
  have h1 : exp ((((β + φ₁ + φ₂) / 2 + δ : ℝ)) * I) = z * x ^ 2 * y := by
    rw [sq, ← exp_add, ← exp_add, ← exp_add]; congr 1; simp only [σ, δ]; push_cast; ring
  have h2 : exp ((((β + φ₁ + φ₂) / 2 - δ : ℝ)) * I) = z * x ^ 2 * y⁻¹ := by
    rw [sq, ← exp_neg, ← exp_add, ← exp_add, ← exp_add]; congr 1; simp only [σ, δ]
    push_cast; ring
  have hcos : (2 * (Real.cos δ : ℂ)) = y + y⁻¹ := by
    rw [Complex.ofReal_cos, Complex.cos, ← exp_neg]
    simp only [y]
    ring_nf
  have hcos' : y + y⁻¹ ≠ 0 := by
    rw [← hcos]
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  have hx : x ≠ 0 := exp_ne_zero _
  have hxy : x * y + x * y⁻¹ ≠ 0 := by
    rw [← mul_add]; exact mul_ne_zero hx hcos'
  have hz : exp (((β / 2 : ℝ) : ℂ) * I) = z := rfl
  unfold Kang Kcoef
  rw [ha, hb, h1, h2, hcos, hz]
  field_simp

/-- **Exact CP-odd (scalar) coefficient.** `Re K = -(m₁ sin(Σ/2+δ) +
m₂ sin(Σ/2-δ)) / (2 cos δ)`. -/
theorem Kang_re (m₁ m₂ β φ₁ φ₂ : ℝ) (hc : Real.cos ((φ₁ - φ₂) / 4) ≠ 0) :
    (Kang m₁ m₂ β φ₁ φ₂).re =
      -(m₁ * Real.sin ((β + φ₁ + φ₂) / 2 + (φ₁ - φ₂) / 4) +
        m₂ * Real.sin ((β + φ₁ + φ₂) / 2 - (φ₁ - φ₂) / 4)) /
        (2 * Real.cos ((φ₁ - φ₂) / 4)) := by
  rw [Kang_eq m₁ m₂ β φ₁ φ₂ hc]
  rw [show (2 * (Real.cos ((φ₁ - φ₂) / 4) : ℂ)) = ((2 * Real.cos ((φ₁ - φ₂) / 4) : ℝ) : ℂ) by
    push_cast; ring, Complex.div_ofReal_re]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.add_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  ring

/-- **Vanishing for `θ̄ + ξ = 0` (`Ai:2025quf#CLAIM-01`).** Assume the
large-`|λ|` vacuum relation (C1) `φ₁ + φ₂ = ξ`, the stationarity relation
(C2) `m₁ sin(β/2 + φ₁) = m₂ sin(β/2 + φ₂)`, positive masses,
`|φ₁ - φ₂| < 2π`, and `β + ξ = 0`. Then `φ₁ = φ₂` and the CP-odd coefficient
`Re K` vanishes exactly. -/
theorem Kang_re_eq_zero_of_sum_zero {m₁ m₂ β φ₁ φ₂ ξ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hφ : |φ₁ - φ₂| < 2 * Real.pi) (hC1 : φ₁ + φ₂ = ξ)
    (hC2 : m₁ * Real.sin (β / 2 + φ₁) = m₂ * Real.sin (β / 2 + φ₂)) (hsum : β + ξ = 0) :
    φ₁ = φ₂ ∧ (Kang m₁ m₂ β φ₁ φ₂).re = 0 := by
  have e1 : β / 2 + φ₁ = (φ₁ - φ₂) / 2 := by linarith
  have e2 : β / 2 + φ₂ = -((φ₁ - φ₂) / 2) := by linarith
  rw [e1, e2, Real.sin_neg] at hC2
  have hs : Real.sin ((φ₁ - φ₂) / 2) = 0 := by
    have : (m₁ + m₂) * Real.sin ((φ₁ - φ₂) / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hlt := abs_lt.mp hφ
  have h0 : (φ₁ - φ₂) / 2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs
  have heq : φ₁ = φ₂ := by linarith
  refine ⟨heq, ?_⟩
  subst heq
  rw [Kang_re _ _ _ _ _ (by simp)]
  have : (β + φ₁ + φ₁) / 2 = 0 := by linarith
  simp [this]

/-- **Equal masses: exact trigonometric dependence.** For `m₁ = m₂ = m > 0`,
(C1), (C2), `|φ₁ - φ₂| < 2π` and `cos((β + ξ)/2) ≠ 0`:
`Re K = -m sin((β + ξ)/2)` exactly. -/
theorem Kang_re_equal_mass {m β φ₁ φ₂ ξ : ℝ} (hm : 0 < m)
    (hφ : |φ₁ - φ₂| < 2 * Real.pi) (hC1 : φ₁ + φ₂ = ξ)
    (hC2 : m * Real.sin (β / 2 + φ₁) = m * Real.sin (β / 2 + φ₂))
    (hcos : Real.cos ((β + ξ) / 2) ≠ 0) :
    (Kang m m β φ₁ φ₂).re = -(m * Real.sin ((β + ξ) / 2)) := by
  have e1 : β / 2 + φ₁ = (β + ξ) / 2 + (φ₁ - φ₂) / 2 := by linarith
  have e2 : β / 2 + φ₂ = (β + ξ) / 2 - (φ₁ - φ₂) / 2 := by linarith
  rw [e1, e2, Real.sin_add, Real.sin_sub] at hC2
  have hs : Real.sin ((φ₁ - φ₂) / 2) = 0 := by
    have h2 : 2 * m * Real.cos ((β + ξ) / 2) * Real.sin ((φ₁ - φ₂) / 2) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · linarith
      · exact absurd h' hcos
    · exact h
  have hlt := abs_lt.mp hφ
  have h0 : (φ₁ - φ₂) / 2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs
  have heq : φ₁ = φ₂ := by linarith
  subst heq
  rw [Kang_re _ _ _ _ _ (by simp)]
  have : (β + φ₁ + φ₁) / 2 = (β + ξ) / 2 := by rw [← hC1]; ring
  simp only [sub_self, zero_div, add_zero, sub_zero, Real.cos_zero, this]
  ring

/-- **Nonvanishing for `ξ = 0`.** With `m₁ = m₂ = m > 0` and the vacuum
`φ₁ = φ₂ = 0` (which satisfies (C1) with `ξ = 0` and (C2)), the CP-odd
coefficient is `Re K = -m sin(β/2)`, nonzero whenever `sin(β/2) ≠ 0`. -/
theorem Kang_re_xi_zero {m β : ℝ} (hm : 0 < m) (hβ : Real.sin (β / 2) ≠ 0) :
    (0 : ℝ) + 0 = 0 ∧ m * Real.sin (β / 2 + 0) = m * Real.sin (β / 2 + 0) ∧
      (Kang m m β 0 0).re = -(m * Real.sin (β / 2)) ∧ (Kang m m β 0 0).re ≠ 0 := by
  have hre : (Kang m m β 0 0).re = -(m * Real.sin (β / 2)) := by
    rw [Kang_re _ _ _ _ _ (by simp)]
    simp only [sub_self, zero_div, add_zero, sub_zero, Real.cos_zero]
    ring
  refine ⟨by ring, rfl, hre, ?_⟩
  rw [hre, neg_ne_zero]
  exact mul_ne_zero hm.ne' hβ

/-- **`c₃` trace at first order.** `Tr(M δU) = i (μ₁ a² P₀₀ + μ₂ b² P₁₁)`:
only the diagonal (neutral) pion entries enter at first order. -/
theorem trace_M_dU (a b μ₁ μ₂ : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (diagonal ![μ₁, μ₂] * dU a b P) = I * (μ₁ * a ^ 2 * P 0 0 + μ₂ * b ^ 2 * P 1 1) := by
  simp [trace, dU, u0, Fin.sum_univ_two, Matrix.mul_apply]
  ring

/-- **`c₃` neutral-pion term vanishes at a stationary point.** For `P₀₀ = p`,
`P₁₁ = -p`, the first-order variation of `Tr(MU + M†U†)`, defined here as
`Tr(M δU) + conj Tr(M δU)` with `δU = dU`, equals
`-2p (m₁ sin(β/2 + φ₁) - m₂ sin(β/2 + φ₂))`, which vanishes under (C2). -/
theorem c3_neutral_tadpole (m₁ m₂ β φ₁ φ₂ p : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (h00 : P 0 0 = p) (h11 : P 1 1 = -p) :
    let t := trace (diagonal ![(m₁ : ℂ) * exp ((β / 2 : ℝ) * I), (m₂ : ℂ) * exp ((β / 2 : ℝ) * I)] *
      dU (exp ((φ₁ / 2 : ℝ) * I)) (exp ((φ₂ / 2 : ℝ) * I)) P)
    t + star t = ((-2 * p * (m₁ * Real.sin (β / 2 + φ₁) - m₂ * Real.sin (β / 2 + φ₂)) : ℝ) : ℂ) := by
  intro t
  have ht : t = I * (((m₁ * p : ℝ) : ℂ) * exp (((β / 2 + φ₁ : ℝ)) * I) -
      ((m₂ * p : ℝ) : ℂ) * exp (((β / 2 + φ₂ : ℝ)) * I)) := by
    simp only [t, trace_M_dU, h00, h11]
    rw [sq, sq, ← exp_add, ← exp_add, mul_assoc (m₁ : ℂ), ← exp_add, mul_assoc (m₂ : ℂ),
      ← exp_add]
    push_cast
    ring_nf
  rw [ht, Complex.ext_iff]
  constructor
  · simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  · simp only [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.ofReal_im]
    ring

theorem c3_neutral_tadpole_zero (m₁ m₂ β φ₁ φ₂ p : ℝ)
    (hC2 : m₁ * Real.sin (β / 2 + φ₁) = m₂ * Real.sin (β / 2 + φ₂)) :
    -2 * p * (m₁ * Real.sin (β / 2 + φ₁) - m₂ * Real.sin (β / 2 + φ₂)) = 0 := by
  rw [hC2, sub_self, mul_zero]

/-- **Small-angle (linearized) form.** Replace `sin t` by `t` and `cos δ` by `1`
in `Re K` (`Kang_re`), and linearize (C2) to `m₁ (β/2 + φ₁) = m₂ (β/2 + φ₂)`.
With (C1), the linearized coefficient `κ_lin` satisfies
`8 (m₁ + m₂) κ_lin = -(β + ξ)(m₁² + 6 m₁ m₂ + m₂²)`, i.e. it is proportional to
`θ̄ + ξ` with a mass-dependent factor. -/
theorem smallAngle_coefficient (m₁ m₂ β φ₁ φ₂ ξ : ℝ) (hC1 : φ₁ + φ₂ = ξ)
    (hC2lin : m₁ * (β / 2 + φ₁) = m₂ * (β / 2 + φ₂)) :
    8 * (m₁ + m₂) * (-(m₁ * ((β + φ₁ + φ₂) / 2 + (φ₁ - φ₂) / 4) +
        m₂ * ((β + φ₁ + φ₂) / 2 - (φ₁ - φ₂) / 4)) / 2) =
      -(β + ξ) * (m₁ ^ 2 + 6 * m₁ * m₂ + m₂ ^ 2) := by
  linear_combination (-(m₁ ^ 2 + 6 * m₁ * m₂ + m₂ ^ 2)) * hC1 + (-2 * (m₁ - m₂)) * hC2lin

end Angles

def t001_35_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.NucleonSpurion.Kang_re_eq_zero_of_sum_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 214
    lineEnd := 214
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

def t001_35_c3_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.NucleonSpurion.c3_offDiag_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 218
    lineEnd := 218
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.NucleonSpurion
