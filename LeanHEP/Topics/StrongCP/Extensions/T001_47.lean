/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_35
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The chiral-pair redefinition from complementary projectors (`T001-47`)

`Ai:2025quf` (`clearingcomment.tex`) writes the nucleon terms
`N̄ (M† P_L + M P_R) N`, `N̄ (U M U P_L + U† M† U† P_R) N` (`#EQ-07`, L211-L213)
and `Tr[MU + M†U†] N̄ (U P_L + U† P_R) N` (`#EQ-08`, L215-L217), and redefines
`N = (u† P_L + u P_R) 𝒩` with `U = u²` (L214, L218, `#CLAIM-02`). `T001-35`
took the effect on the flavour pair `(L, R)` of `N̄ (L P_L + R P_R) N` as the
definition `redef u (L, R) = (u† L u†, u R u)`. Here it is derived.

**Model.** A spin space `s` and a flavour space `n` (finite types); operators
on `s × n` are matrices, and `A ⊗ₖ B` is the Kronecker product. On the spin
space take `P_L, P_R, G` and the hypotheses
(H1) `P_L + P_R = 1`, (H2) `P_L P_R = P_R P_L = 0`, (H3) `P_L† = P_L`,
`P_R† = P_R`, (H4) `G² = 1`, (H5) `G P_L G = P_R`. The metric is `Γ = G ⊗ 1`,
the Dirac adjoint of `v` is the row vector `v̄ = v† Γ` (`bar`), and the bilinear
with kernel `K` is `v̄ K v` (`bilin`). The bilinear `N̄ (L P_L + R P_R) N` has
kernel `P_L ⊗ L + P_R ⊗ R` (`chiralOp`), and the redefinition is
`T = P_L ⊗ u† + P_R ⊗ u` (`redefOp`).

1. **Barred transformation.** For any `T`, (H4) alone gives
   `bar(T v) = bar(v) · Γ T† Γ` (`bar_mulVec`), so
   `bilin K (T v) = bilin (Γ T† Γ K T) v` (`bilin_mulVec`). With (H3), (H4),
   (H5): `Γ T† Γ = T` (`barT_eq`), i.e. `N̄ = 𝒩̄ (u† P_L + u P_R)`.
2. **Transformed bilinear.** (H2) and idempotence (which follows from (H1),
   (H2): `idem_left`, `idem_right`) give
   `T (P_L ⊗ L + P_R ⊗ R) T = P_L ⊗ (u† L u†) + P_R ⊗ (u R u)`, the kernel of
   `redef u (L, R)` (`kernel_eq_redef`); unitarity of `u` is not used. With
   (H1)-(H5): `bilin (chiralOp B) (T v) = bilin (chiralOp (redef u B)) v` for
   every `v` (`transformed_bilinear`). For unitary `u`, `T` is invertible with
   inverse `P_L ⊗ u + P_R ⊗ u†` (`redefOp_mul_inv`, `inv_mul_redefOp`).
3. **Identifying the coefficients.** If `P_L ≠ 0` and `P_R ≠ 0`, the kernel
   determines `(L, R)` (`chiralOp_injective`). For a nonempty spin space,
   (H1), (H4), (H5) force `P_L ≠ 0` and `P_R ≠ 0` (`projectors_ne_zero`). Without
   (H5), identification can fail: `P_L = 1`, `P_R = 0`, `G = 1` on a
   one-dimensional spin space satisfy (H1)-(H4), and the kernel does not see `R`
   (`not_identified_without_exchange`).
4. **The exchange (H5) matters.** If instead `G` commutes with `P_L, P_R`, the
   same computation gives `Γ T† Γ = P_L ⊗ u + P_R ⊗ u†` and the kernel of
   `(u L u†, u† R u)` (`barT_commuting`, `kernel_commuting`). For one flavour,
   `u = i` and `L = R = 1`, this is `(1, 1)`, while `redef` gives `(-1, -1)`
   (`commuting_differs`).
5. **Realization.** In the chiral (Weyl) basis of a four-dimensional spin
   space, `P_L = diag(1,1,0,0)`, `P_R = diag(0,0,1,1)` and `G` the block swap
   satisfy (H1)-(H5) and `G† = G` (`weyl_hypotheses`), so
   `transformed_bilinear` applies (`weyl_transformed_bilinear`).
6. **A nontrivial unitary.** `u = [[3/5, 4i/5], [4i/5, 3/5]]` is unitary
   (`u35_unitary`). For `M = diag(m₁, m₂)` with real `mⱼ`, the redefined `c₁`
   pair `(u† M† u†, u M u)` has `(u M u)₀₁ = (12/25) i (m₁ + m₂)` and
   `(u M u)₀₀ = (9/25) m₁ - (16/25) m₂` (`u35_c1_entries`).

**Scope honesty.** This is finite-dimensional linear algebra on spin ⊗ flavour.
The fields are vectors, not operator-valued fields; there is no Lorentz
structure beyond (H1)-(H5), and Grassmann signs are not modelled (the bilinear
is a sesquilinear form on vectors). Nothing here computes a loop effect or an
observable such as the neutron EDM; the statements are algebraic.

- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L211-L218` (`Ai:2025quf#EQ-07`,
  `#EQ-08`, `#CLAIM-02`)
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.ChiralProjectors

open Matrix Complex
open scoped Kronecker
open LeanHEP.Topics.StrongCP.NucleonSpurion

variable {s n : Type*} [Fintype s] [DecidableEq s] [Fintype n] [DecidableEq n]

/-! ## Definitions -/

/-- The redefinition operator `T = P_L ⊗ u† + P_R ⊗ u` on spin ⊗ flavour. -/
def redefOp (PL PR : Matrix s s ℂ) (u : Matrix n n ℂ) : Matrix (s × n) (s × n) ℂ :=
  PL ⊗ₖ uᴴ + PR ⊗ₖ u

/-- The kernel `P_L ⊗ L + P_R ⊗ R` of `N̄ (L P_L + R P_R) N`. -/
def chiralOp (PL PR : Matrix s s ℂ) (B : ChiralPair n) : Matrix (s × n) (s × n) ℂ :=
  PL ⊗ₖ B.L + PR ⊗ₖ B.R

/-- The metric `Γ = G ⊗ 1`. -/
def metric (G : Matrix s s ℂ) : Matrix (s × n) (s × n) ℂ := G ⊗ₖ (1 : Matrix n n ℂ)

/-- Dirac adjoint `v̄ = v† Γ` (a row vector). -/
def bar (Γ : Matrix (s × n) (s × n) ℂ) (v : s × n → ℂ) : s × n → ℂ := star v ᵥ* Γ

/-- The bilinear `v̄ K v`. -/
def bilin (Γ K : Matrix (s × n) (s × n) ℂ) (v : s × n → ℂ) : ℂ := bar Γ v ⬝ᵥ (K *ᵥ v)

/-! ## The barred transformation -/

/-- **Barred transformation from the unbarred one.** If `Γ² = 1`, then
`bar(T v) = bar(v) · (Γ T† Γ)`. -/
theorem bar_mulVec {Γ : Matrix (s × n) (s × n) ℂ} (hΓ : Γ * Γ = 1)
    (T : Matrix (s × n) (s × n) ℂ) (v : s × n → ℂ) :
    bar Γ (T *ᵥ v) = bar Γ v ᵥ* (Γ * Tᴴ * Γ) := by
  have h : Γ * (Γ * Tᴴ * Γ) = Tᴴ * Γ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hΓ, Matrix.one_mul]
  simp only [bar, star_mulVec, vecMul_vecMul, h]

/-- **Transformed bilinear, general `T`.** If `Γ² = 1`, then
`bilin K (T v) = bilin (Γ T† Γ · K · T) v`. -/
theorem bilin_mulVec {Γ : Matrix (s × n) (s × n) ℂ} (hΓ : Γ * Γ = 1)
    (T K : Matrix (s × n) (s × n) ℂ) (v : s × n → ℂ) :
    bilin Γ K (T *ᵥ v) = bilin Γ (Γ * Tᴴ * Γ * K * T) v := by
  simp only [bilin]
  rw [bar_mulVec hΓ, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

/-! ## Projector algebra -/

variable {PL PR G : Matrix s s ℂ}

theorem idem_left (hcomp : PL + PR = 1) (hLR : PL * PR = 0) : PL * PL = PL := by
  have h := congrArg (fun X => PL * X) hcomp
  simp only [Matrix.mul_add, hLR, add_zero, Matrix.mul_one] at h
  exact h

theorem idem_right (hcomp : PL + PR = 1) (hRL : PR * PL = 0) : PR * PR = PR := by
  have h := congrArg (fun X => PR * X) hcomp
  simp only [Matrix.mul_add, hRL, zero_add, Matrix.mul_one] at h
  exact h

/-- (H4) and (H5) give `G P_R G = P_L`. -/
theorem exchange_symm (hG : G * G = 1) (hex : G * PL * G = PR) : G * PR * G = PL := by
  rw [← hex]
  calc G * (G * PL * G) * G = (G * G) * PL * (G * G) := by simp only [Matrix.mul_assoc]
    _ = PL := by rw [hG, Matrix.one_mul, Matrix.mul_one]

theorem metric_sq (hG : G * G = 1) : metric (n := n) G * metric G = 1 := by
  rw [metric, ← mul_kronecker_mul, hG, Matrix.one_mul, one_kronecker_one]

/-- **`Γ T† Γ = T`.** With Hermitian projectors, `G² = 1` and `G P_L G = P_R`,
the barred transformation is `N̄ = 𝒩̄ (P_L ⊗ u† + P_R ⊗ u)`. -/
theorem barT_eq (hLh : PLᴴ = PL) (hRh : PRᴴ = PR) (hG : G * G = 1) (hex : G * PL * G = PR)
    (u : Matrix n n ℂ) :
    metric G * (redefOp PL PR u)ᴴ * metric G = redefOp PL PR u := by
  simp only [redefOp, metric, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_conjTranspose, hLh, hRh, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hex, exchange_symm hG hex]
  exact add_comm _ _

/-! ## The transformed bilinear -/

omit [DecidableEq s] [DecidableEq n] in
/-- **Transformed kernel.** With `P_L P_R = P_R P_L = 0` and idempotent
projectors, `T (P_L ⊗ L + P_R ⊗ R) T = P_L ⊗ (u† L u†) + P_R ⊗ (u R u)`. No
unitarity of `u` is used. -/
theorem kernel_eq_redef (hLL : PL * PL = PL) (hRR : PR * PR = PR) (hLR : PL * PR = 0)
    (hRL : PR * PL = 0) (u : Matrix n n ℂ) (B : ChiralPair n) :
    redefOp PL PR u * chiralOp PL PR B * redefOp PL PR u = chiralOp PL PR (redef u B) := by
  simp only [redefOp, chiralOp, redef, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, hLL,
    hRR, hLR, hRL, zero_kronecker, add_zero, zero_add]

/-- **The bilinear after the redefinition is `redef`.** Under (H1)-(H5), for
every `v`, `N̄ (L P_L + R P_R) N` with `N = T v` equals the bilinear of
`redef u (L, R)` in `v`. -/
theorem transformed_bilinear (hcomp : PL + PR = 1) (hLR : PL * PR = 0) (hRL : PR * PL = 0)
    (hLh : PLᴴ = PL) (hRh : PRᴴ = PR) (hG : G * G = 1) (hex : G * PL * G = PR)
    (u : Matrix n n ℂ) (B : ChiralPair n) (v : s × n → ℂ) :
    bilin (metric G) (chiralOp PL PR B) (redefOp PL PR u *ᵥ v) =
      bilin (metric G) (chiralOp PL PR (redef u B)) v := by
  rw [bilin_mulVec (metric_sq hG), barT_eq hLh hRh hG hex,
    kernel_eq_redef (idem_left hcomp hLR) (idem_right hcomp hRL) hLR hRL]

/-- **`T` is invertible for unitary `u`:** `T (P_L ⊗ u + P_R ⊗ u†) = 1`. -/
theorem redefOp_mul_inv (hcomp : PL + PR = 1) (hLR : PL * PR = 0) (hRL : PR * PL = 0)
    {u : Matrix n n ℂ} (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) :
    redefOp PL PR u * (PL ⊗ₖ u + PR ⊗ₖ uᴴ) = 1 := by
  simp only [redefOp, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, idem_left hcomp hLR,
    idem_right hcomp hRL, hLR, hRL, zero_kronecker, add_zero, zero_add, hu, hu']
  rw [← add_kronecker, hcomp, one_kronecker_one]

theorem inv_mul_redefOp (hcomp : PL + PR = 1) (hLR : PL * PR = 0) (hRL : PR * PL = 0)
    {u : Matrix n n ℂ} (hu : uᴴ * u = 1) (hu' : u * uᴴ = 1) :
    (PL ⊗ₖ u + PR ⊗ₖ uᴴ) * redefOp PL PR u = 1 := by
  simp only [redefOp, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, idem_left hcomp hLR,
    idem_right hcomp hRL, hLR, hRL, zero_kronecker, add_zero, zero_add, hu, hu']
  rw [← add_kronecker, hcomp, one_kronecker_one]

/-! ## Identifying the coefficients -/

omit [Fintype s] [DecidableEq s] [Fintype n] [DecidableEq n] in
theorem kron_left_cancel {A : Matrix s s ℂ} (hA : A ≠ 0) {X Y : Matrix n n ℂ}
    (h : A ⊗ₖ X = A ⊗ₖ Y) : X = Y := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra hc
    simp only [not_exists, ne_eq, not_not] at hc
    exact hA (Matrix.ext hc)
  ext k l
  have := congrFun (congrFun h (i, k)) (j, l)
  simp only [kronecker_apply] at this
  exact mul_left_cancel₀ hij this

omit [DecidableEq s] in
/-- **The kernel determines `(L, R)` when both projectors are nonzero.** -/
theorem chiralOp_injective (hLL : PL * PL = PL) (hRR : PR * PR = PR) (hLR : PL * PR = 0)
    (hRL : PR * PL = 0) (hL0 : PL ≠ 0) (hR0 : PR ≠ 0) {B B' : ChiralPair n}
    (h : chiralOp PL PR B = chiralOp PL PR B') : B = B' := by
  have hL := congrArg (fun X => (PL ⊗ₖ (1 : Matrix n n ℂ)) * X) h
  have hR := congrArg (fun X => (PR ⊗ₖ (1 : Matrix n n ℂ)) * X) h
  simp only [chiralOp, Matrix.mul_add, ← mul_kronecker_mul, hLL, hRR, hLR, hRL, zero_kronecker,
    add_zero, zero_add, Matrix.one_mul] at hL hR
  obtain ⟨L, R⟩ := B
  obtain ⟨L', R'⟩ := B'
  simp only [ChiralPair.mk.injEq]
  exact ⟨kron_left_cancel hL0 hL, kron_left_cancel hR0 hR⟩

/-- **(H1), (H4), (H5) force nonzero projectors** on a nonempty spin space. -/
theorem projectors_ne_zero [Nonempty s] (hcomp : PL + PR = 1) (hG : G * G = 1)
    (hex : G * PL * G = PR) : PL ≠ 0 ∧ PR ≠ 0 := by
  constructor
  · intro h0
    have hR : PR = 0 := by rw [← hex, h0, Matrix.mul_zero, Matrix.zero_mul]
    rw [h0, hR, add_zero] at hcomp
    exact zero_ne_one hcomp
  · intro h0
    have hL : PL = 0 := by rw [← exchange_symm hG hex, h0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hL, h0, add_zero] at hcomp
    exact zero_ne_one hcomp

omit [DecidableEq n] in
/-- **Without the exchange (H5) the coefficients need not be identified.** On a
one-dimensional spin space, `P_L = 1`, `P_R = 0`, `G = 1` satisfy (H1)-(H4) but
not (H5), and the kernel does not depend on `R`. -/
theorem not_identified_without_exchange (L R R' : Matrix n n ℂ) :
    ((1 : Matrix (Fin 1) (Fin 1) ℂ) + 0 = 1) ∧ ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 0 = 0) ∧
      ((0 : Matrix (Fin 1) (Fin 1) ℂ) * 1 = 0) ∧ ((1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = 1) ∧
      ((0 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ = 0) ∧ ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 = 1) ∧
      ((1 : Matrix (Fin 1) (Fin 1) ℂ) * 1 * 1 ≠ 0) ∧
      chiralOp (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 ⟨L, R⟩ = chiralOp 1 0 ⟨L, R'⟩ := by
  refine ⟨add_zero _, Matrix.mul_zero _, Matrix.zero_mul _, conjTranspose_one,
    conjTranspose_zero, Matrix.mul_one _, by simp, ?_⟩
  simp [chiralOp]

/-! ## A commuting metric gives a different rule -/

omit [DecidableEq s] in
/-- If `G` commutes with the projectors (`G P G = P`), then
`Γ T† Γ = P_L ⊗ u + P_R ⊗ u†`. -/
theorem barT_commuting (hLh : PLᴴ = PL) (hRh : PRᴴ = PR) (hcL : G * PL * G = PL)
    (hcR : G * PR * G = PR) (u : Matrix n n ℂ) :
    metric G * (redefOp PL PR u)ᴴ * metric G = PL ⊗ₖ u + PR ⊗ₖ uᴴ := by
  simp only [redefOp, metric, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_conjTranspose, hLh, hRh, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, hcL, hcR]

omit [DecidableEq s] [DecidableEq n] in
/-- With a commuting metric the transformed kernel is that of `(u L u†, u† R u)`. -/
theorem kernel_commuting (hLL : PL * PL = PL) (hRR : PR * PR = PR) (hLR : PL * PR = 0)
    (hRL : PR * PL = 0) (u : Matrix n n ℂ) (B : ChiralPair n) :
    (PL ⊗ₖ u + PR ⊗ₖ uᴴ) * chiralOp PL PR B * redefOp PL PR u =
      chiralOp PL PR ⟨u * B.L * uᴴ, uᴴ * B.R * u⟩ := by
  simp only [redefOp, chiralOp, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, hLL, hRR, hLR,
    hRL, zero_kronecker, add_zero, zero_add]

/-- **The two rules differ.** One flavour, `u = i`, `L = R = 1`: the commuting
rule gives `(1, 1)` and `redef` gives `(-1, -1)`. -/
theorem commuting_differs :
    let u : Matrix (Fin 1) (Fin 1) ℂ := (I : ℂ) • 1
    uᴴ * u = 1 ∧ u * uᴴ = 1 ∧
      (u * 1 * uᴴ = 1 ∧ uᴴ * 1 * u = 1) ∧
      (redef u ⟨1, 1⟩).L = -1 ∧ (redef u ⟨1, 1⟩).R = -1 := by
  intro u
  have hs : star (I : ℂ) * I = 1 := by
    rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  have hs' : I * star (I : ℂ) = 1 := by rw [mul_comm, hs]
  have hII : star (I : ℂ) * star I = -1 := by
    rw [Complex.star_def, Complex.conj_I, neg_mul_neg, Complex.I_mul_I]
  simp only [u, redef, conjTranspose_smul, conjTranspose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul, hs, hs', hII, Complex.I_mul_I, one_smul,
    neg_smul, and_self]

/-! ## Realization in the chiral (Weyl) basis -/

/-- `P_L = diag(1, 1, 0, 0)`. -/
def PL4 : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, 1, 0, 0]
/-- `P_R = diag(0, 0, 1, 1)`. -/
def PR4 : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![0, 0, 1, 1]
/-- `G = γ⁰` in the chiral basis: the block swap. -/
def G4 : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- The Weyl-basis matrices satisfy (H1)-(H5), and `G† = G`. -/
theorem weyl_hypotheses :
    PL4 + PR4 = 1 ∧ PL4 * PR4 = 0 ∧ PR4 * PL4 = 0 ∧ PL4ᴴ = PL4 ∧ PR4ᴴ = PR4 ∧
      G4 * G4 = 1 ∧ G4 * PL4 * G4 = PR4 ∧ G4ᴴ = G4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [PL4, PR4, G4, Matrix.mul_apply, Fin.sum_univ_four, vecMul, dotProduct, diagonal_apply]

/-- `transformed_bilinear` in the Weyl basis. -/
theorem weyl_transformed_bilinear (u : Matrix n n ℂ) (B : ChiralPair n) (v : Fin 4 × n → ℂ) :
    bilin (metric G4) (chiralOp PL4 PR4 B) (redefOp PL4 PR4 u *ᵥ v) =
      bilin (metric G4) (chiralOp PL4 PR4 (redef u B)) v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := weyl_hypotheses
  exact transformed_bilinear h1 h2 h3 h4 h5 h6 h7 u B v

/-! ## A nontrivial unitary example -/

/-- `u = [[3/5, 4i/5], [4i/5, 3/5]]`. -/
noncomputable def u35 : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, 4 / 5 * I; 4 / 5 * I, 3 / 5]

theorem u35_unitary : u35ᴴ * u35 = 1 ∧ u35 * u35ᴴ = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [u35, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, map_ofNat,
      map_div₀] <;>
    norm_num

/-- **Redefined `c₁` pair for `u35`.** For `M = diag(m₁, m₂)` with real `mⱼ`,
`redef u35 (c1Pair M) = ((u M u)†, u M u)` with `(u M u)₀₁ = (12/25) i (m₁ + m₂)`
and `(u M u)₀₀ = (9/25) m₁ - (16/25) m₂`. -/
theorem u35_c1_entries (m₁ m₂ : ℝ) :
    redef u35 (c1Pair (diagonal ![(m₁ : ℂ), m₂])) =
        ⟨(u35 * diagonal ![(m₁ : ℂ), m₂] * u35)ᴴ, u35 * diagonal ![(m₁ : ℂ), m₂] * u35⟩ ∧
      (u35 * diagonal ![(m₁ : ℂ), m₂] * u35) 0 1 = 12 / 25 * I * (m₁ + m₂) ∧
      (u35 * diagonal ![(m₁ : ℂ), m₂] * u35) 0 0 = 9 / 25 * m₁ - 16 / 25 * m₂ := by
  refine ⟨redef_c1 _, ?_, ?_⟩
  · simp [u35, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, diagonal_apply]
    ring
  · simp [u35, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, diagonal_apply]
    linear_combination (16 / 25 * (m₂ : ℂ)) * Complex.I_sq

def t001_47_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.ChiralProjectors.transformed_bilinear"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 211
    lineEnd := 213
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.ChiralProjectors
