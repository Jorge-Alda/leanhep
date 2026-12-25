/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Chern-Simons gauge shift, winding additivity and periodic SU(2) maps (T001-152)

Ai:2024vfa (arXiv:2403.00747v1), `torus.tex` L194-195, L204, L239-260, L373-389.

Conventions. Space is `Fin 3 → ℝ` with orientation dx ∧ dy ∧ dz. A one-form is a
triple of x, y, z components; a two-form is a triple of yz, zx, xy components.
`cs τ A dA = τ(A ∧ dA) - (2i/3) τ(A ∧ A ∧ A)`, `csFunctional` is its box integral
divided by 8π², `winding` is the box integral of `τ((U⁻¹dU)³)` divided by 24π².
The algebra `R` is a complete normed unital ℂ-algebra and `τ` a continuous
ℂ-linear functional with `τ (a * b) = τ (b * a)`; N × N complex matrices with
the usual trace are an instance.

The inverse `U⁻¹` is `Ring.inverse (U x)`, used only where `U x` is a unit.
-/
namespace LeanHEP.Topics.StrongCP.Extensions.T001_152

-- some lemmas do not use every ambient instance of their section
set_option linter.unusedSectionVars false

open MeasureTheory Matrix
open Complex (I)
open scoped Matrix.Norms.Operator ContDiff Real

noncomputable section

abbrev Space := Fin 3 → ℝ

/-! ## Forms with values in an algebra -/

section Algebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

abbrev Form (R : Type*) := R × R × R

def wedge (A B : Form R) : Form R :=
  (A.2.1 * B.2.2 - A.2.2 * B.2.1, A.2.2 * B.1 - A.1 * B.2.2,
    A.1 * B.2.1 - A.2.1 * B.1)

def pair (τ : R →L[ℂ] ℂ) (A D : Form R) : ℂ :=
  τ (A.1 * D.1) + τ (A.2.1 * D.2.1) + τ (A.2.2 * D.2.2)

def cube (τ : R →L[ℂ] ℂ) (A : Form R) : ℂ := pair τ A (wedge A A)

def cs (τ : R →L[ℂ] ℂ) (A D : Form R) : ℂ := pair τ A D - 2 * I / 3 * cube τ A

def conj (V U : R) (X : Form R) : Form R := (V * X.1 * U, V * X.2.1 * U, V * X.2.2 * U)

variable (τ : R →L[ℂ] ℂ) (X Y Z : Form R) (c : ℂ)

theorem pair_add_left : pair τ (X + Y) Z = pair τ X Z + pair τ Y Z := by
  simp [pair, add_mul]
  ring

theorem pair_add_right : pair τ X (Y + Z) = pair τ X Y + pair τ X Z := by
  simp [pair, mul_add]
  ring

theorem pair_sub_right : pair τ X (Y - Z) = pair τ X Y - pair τ X Z := by
  simp [pair, mul_sub]
  ring

theorem pair_neg_right : pair τ X (-Y) = -pair τ X Y := by
  simp [pair]
  ring

theorem pair_smul_left : pair τ (c • X) Z = c * pair τ X Z := by
  simp [pair, mul_add]

theorem pair_smul_right : pair τ X (c • Z) = c * pair τ X Z := by
  simp [pair, mul_add]

theorem wedge_add_left : wedge (X + Y) Z = wedge X Z + wedge Y Z := by
  simp [wedge, add_mul, sub_add_sub_comm, Prod.mk_add_mk]

theorem wedge_add_right : wedge X (Y + Z) = wedge X Y + wedge X Z := by
  simp [wedge, mul_add, sub_add_sub_comm, Prod.mk_add_mk]

theorem wedge_smul_left : wedge (c • X) Z = c • wedge X Z := by
  simp [wedge, smul_sub, Prod.smul_mk]

theorem wedge_smul_right : wedge X (c • Z) = c • wedge X Z := by
  simp [wedge, smul_sub, Prod.smul_mk]

theorem cyclic (hτ : ∀ a b : R, τ (a * b) = τ (b * a)) :
    pair τ X (wedge Y Z) = pair τ Y (wedge Z X) := by
  have h (a b d : R) : τ (a * (b * d)) = τ (b * (d * a)) := by
    rw [hτ, mul_assoc]
  simp only [pair, wedge, mul_sub, map_sub]
  rw [h X.1 Y.2.1, h X.1 Y.2.2, h X.2.1 Y.2.2, h X.2.1 Y.1, h X.2.2 Y.1, h X.2.2 Y.2.1]
  ring

theorem cube_add_smul (hτ : ∀ a b : R, τ (a * b) = τ (b * a)) :
    cube τ (X + c • Y) =
      cube τ X + 3 * c * pair τ Y (wedge X X) + 3 * c ^ 2 * pair τ X (wedge Y Y) +
        c ^ 3 * cube τ Y := by
  simp only [cube, wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right,
    pair_add_left, pair_add_right, pair_smul_left, pair_smul_right]
  rw [cyclic τ X X Y hτ, cyclic τ X Y X hτ, cyclic τ Y Y X hτ, cyclic τ Y X Y hτ]
  ring

variable {V U : R}

theorem conj_mul (h : U * V = 1) (a b : R) :
    V * a * U * (V * b * U) = V * (a * b) * U := by
  simp only [mul_assoc, ← mul_assoc U V, h, one_mul]

theorem trace_conj (hτ : ∀ a b : R, τ (a * b) = τ (b * a)) (h : U * V = 1) (a : R) :
    τ (V * a * U) = τ a := by
  rw [hτ, ← mul_assoc, h, one_mul]

theorem pair_conj (hτ : ∀ a b : R, τ (a * b) = τ (b * a)) (h : U * V = 1) :
    pair τ (conj V U X) (conj V U Y) = pair τ X Y := by
  simp only [pair, conj, conj_mul h, trace_conj τ hτ h]

theorem cube_conj (hτ : ∀ a b : R, τ (a * b) = τ (b * a)) (h : U * V = 1) :
    cube τ (conj V U X) = cube τ X := by
  have hw : wedge (conj V U X) (conj V U X) = conj V U (wedge X X) := by
    simp only [wedge, conj, conj_mul h, mul_sub, sub_mul]
  rw [cube, hw, pair_conj τ _ _ hτ h, cube]

end Algebra

/-! ## Partial derivatives -/

section Deriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The i-th partial derivative. -/
def pd (i : Fin 3) (F : Space → E) (x : Space) : E := fderiv ℝ F x (Pi.single i 1)

/-- The curl of a triple of fields: the exterior derivative of the one-form. -/
def curl (P : Fin 3 → Space → E) (x : Space) : E × E × E :=
  (pd 1 (P 2) x - pd 2 (P 1) x, pd 2 (P 0) x - pd 0 (P 2) x, pd 0 (P 1) x - pd 1 (P 0) x)

def val (P : Fin 3 → Space → E) (x : Space) : E × E × E := (P 0 x, P 1 x, P 2 x)

def divergence (F : Space → Fin 3 → ℂ) (x : Space) : ℂ := ∑ i, pd i (fun y => F y i) x

theorem pd_sub {i : Fin 3} {F G : Space → E} {x : Space} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    pd i (fun y => F y - G y) x = pd i F x - pd i G x := by
  simp only [pd]
  rw [fderiv_fun_sub hF hG]
  rfl

theorem pd_add {i : Fin 3} {F G : Space → E} {x : Space} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    pd i (fun y => F y + G y) x = pd i F x + pd i G x := by
  simp only [pd]
  rw [fderiv_fun_add hF hG]
  rfl

theorem pd_const (i : Fin 3) (a : E) (x : Space) : pd i (fun _ => a) x = 0 := by
  simp [pd]

/-- If `F` is differentiable at `x` and `t ↦ F (Function.update x i t)` has derivative `d` at
`x i`, then `pd i F x = d`. -/
theorem pd_eq_of_line {i : Fin 3} {F : Space → E} {x : Space} {d : E}
    (hF : DifferentiableAt ℝ F x) (h : HasDerivAt (fun t => F (Function.update x i t)) d (x i)) :
    pd i F x = d := by
  have hu := hasDerivAt_update x i (x i)
  have hF' : HasFDerivAt F (fderiv ℝ F x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]
    exact hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (x i) hu).unique h

end Deriv

section Calculus

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

theorem pd_mul {i : Fin 3} {F G : Space → R} {x : Space} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    pd i (fun y => F y * G y) x = pd i F x * G x + F x * pd i G x := by
  simp only [pd]
  rw [fderiv_fun_mul' hF hG]
  exact add_comm _ _

theorem pd_const_smul {i : Fin 3} {F : Space → R} {x : Space} (c : ℂ)
    (hF : DifferentiableAt ℝ F x) : pd i (fun y => c • F y) x = c • pd i F x := by
  simp only [pd]
  rw [fderiv_fun_const_smul hF]
  rfl

theorem pd_trace (τ : R →L[ℂ] ℂ) {i : Fin 3} {F : Space → R} {x : Space}
    (hF : DifferentiableAt ℝ F x) : pd i (fun y => τ (F y)) x = τ (pd i F x) := by
  have h := (τ.restrictScalars ℝ).hasFDerivAt.comp x hF.hasFDerivAt
  simp only [pd]
  rw [show (fun y => τ (F y)) = (τ.restrictScalars ℝ) ∘ F from rfl, h.fderiv]
  rfl

/-- Components of the two-form `τ(P ∧ Q)`, used as a flux. -/
def flux (τ : R →L[ℂ] ℂ) (P Q : Fin 3 → Space → R) (x : Space) : Fin 3 → ℂ :=
  ![τ (wedge (val P x) (val Q x)).1, τ (wedge (val P x) (val Q x)).2.1,
    τ (wedge (val P x) (val Q x)).2.2]

/-- For cyclic `τ` and `P i`, `Q i` differentiable at `x`: `d τ(P ∧ Q) = τ(Q ∧ dP) - τ(P ∧ dQ)`
at `x`. -/
theorem divergence_flux (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {P Q : Fin 3 → Space → R} {x : Space} (hP : ∀ i, DifferentiableAt ℝ (P i) x)
    (hQ : ∀ i, DifferentiableAt ℝ (Q i) x) :
    divergence (flux τ P Q) x =
      pair τ (val Q x) (curl P x) - pair τ (val P x) (curl Q x) := by
  have key (i a b d e : Fin 3) :
      pd i (fun y => τ (P a y * Q b y - P d y * Q e y)) x =
        τ (pd i (P a) x * Q b x) + τ (P a x * pd i (Q b) x) -
          (τ (pd i (P d) x * Q e x) + τ (P d x * pd i (Q e) x)) := by
    have h₁ : DifferentiableAt ℝ (fun y => P a y * Q b y) x := (hP a).mul (hQ b)
    have h₂ : DifferentiableAt ℝ (fun y => P d y * Q e y) x := (hP d).mul (hQ e)
    rw [pd_trace τ (by exact h₁.sub h₂), pd_sub h₁ h₂, pd_mul (hP a) (hQ b), pd_mul (hP d) (hQ e)]
    simp only [map_sub, map_add]
  simp only [divergence, Fin.sum_univ_three, flux, wedge, val, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [key, key, key]
  simp only [pair, curl, mul_sub, map_sub]
  rw [hτ (pd 0 (P 1) x), hτ (pd 0 (P 2) x), hτ (pd 1 (P 0) x), hτ (pd 1 (P 2) x),
    hτ (pd 2 (P 0) x), hτ (pd 2 (P 1) x)]
  ring

/-! ## Inverses, logarithmic derivatives and the Maurer-Cartan equation -/

/-- The pointwise inverse. -/
def inv (U : Space → R) (x : Space) : R := Ring.inverse (U x)

/-- `U⁻¹ dU`. -/
def leftLog (U : Space → R) (i : Fin 3) (x : Space) : R := inv U x * pd i U x

/-- `dU U⁻¹`. -/
def rightLog (U : Space → R) (i : Fin 3) (x : Space) : R := pd i U x * inv U x

/-- `U⁻¹ A U`. -/
def adjoint (U : Space → R) (A : Fin 3 → Space → R) (i : Fin 3) (x : Space) : R :=
  inv U x * A i x * U x

/-- `U A U⁻¹`. -/
def adjointRev (U : Space → R) (A : Fin 3 → Space → R) (i : Fin 3) (x : Space) : R :=
  U x * A i x * inv U x

/-- `U⁻¹ A U + c U⁻¹ dU`. The consistent rule for `F = dA - i A ∧ A` is `c = i`. -/
def gauge (c : ℂ) (U : Space → R) (A : Fin 3 → Space → R) (i : Fin 3) (x : Space) : R :=
  adjoint U A i x + c • leftLog U i x

/-- `U A U⁻¹ + c U⁻¹ dU` (conjugation order opposite to the derivative). -/
def mixedGauge (c : ℂ) (U : Space → R) (A : Fin 3 → Space → R) (i : Fin 3) (x : Space) : R :=
  adjointRev U A i x + c • leftLog U i x

variable {U : Space → R}

theorem mul_inv (hu : ∀ x, IsUnit (U x)) (x : Space) : U x * inv U x = 1 :=
  Ring.mul_inverse_cancel _ (hu x)

theorem inv_mul (hu : ∀ x, IsUnit (U x)) (x : Space) : inv U x * U x = 1 :=
  Ring.inverse_mul_cancel _ (hu x)

variable [CompleteSpace R]

theorem contDiff_inv {n : ℕ∞ω} (hU : ContDiff ℝ n U) (hu : ∀ x, IsUnit (U x)) :
    ContDiff ℝ n (inv U) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have h := contDiffAt_ringInverse ℝ (n := n) (hu x).unit
  rw [(hu x).unit_spec] at h
  exact h.comp x hU.contDiffAt

theorem contDiff_pd (hU : ContDiff ℝ 2 U) (i : Fin 3) : ContDiff ℝ 1 (pd i U) :=
  (hU.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem pd_comm (hU : ContDiff ℝ 2 U) (i j : Fin 3) (x : Space) :
    pd i (pd j U) x = pd j (pd i U) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ U) x :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h (a b : Fin 3) : pd a (pd b U) x =
      fderiv ℝ (fderiv ℝ U) x (Pi.single a 1) (Pi.single b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ U y (Pi.single b 1)) x (Pi.single a 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hU.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

theorem pd_inv (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x)) (i : Fin 3) (x : Space) :
    pd i (inv U) x = -(inv U x * pd i U x * inv U x) := by
  have hV := (contDiff_inv hU hu).differentiable two_ne_zero x
  have h := pd_mul (i := i) (hU.differentiable two_ne_zero x) hV
  have h1 : (fun y => U y * inv U y) = fun _ => 1 := funext (mul_inv hu)
  rw [h1, pd_const] at h
  have h2 := congrArg (inv U x * ·) h.symm
  simp only [mul_add, mul_zero, ← mul_assoc, inv_mul hu, one_mul] at h2
  exact eq_neg_of_add_eq_zero_right h2

theorem contDiff_leftLog (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x)) (i : Fin 3) :
    ContDiff ℝ 1 (leftLog U i) :=
  ((contDiff_inv hU hu).of_le one_le_two).mul (contDiff_pd hU i)

theorem contDiff_rightLog (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x)) (i : Fin 3) :
    ContDiff ℝ 1 (rightLog U i) :=
  (contDiff_pd hU i).mul ((contDiff_inv hU hu).of_le one_le_two)

theorem contDiff_adjoint (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (i : Fin 3) :
    ContDiff ℝ 1 (adjoint U A i) :=
  (((contDiff_inv hU hu).of_le one_le_two).mul (hA i)).mul (hU.of_le one_le_two)

theorem contDiff_adjointRev (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (i : Fin 3) :
    ContDiff ℝ 1 (adjointRev U A i) :=
  ((hU.of_le one_le_two).mul (hA i)).mul ((contDiff_inv hU hu).of_le one_le_two)

/-- For `U` C² and pointwise invertible: `d(U⁻¹dU) = -(U⁻¹dU) ∧ (U⁻¹dU)`. -/
theorem curl_leftLog (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x)) (x : Space) :
    curl (leftLog U) x = -wedge (val (leftLog U) x) (val (leftLog U) x) := by
  have key (i j : Fin 3) : pd i (leftLog U j) x =
      inv U x * pd i (pd j U) x - leftLog U i x * leftLog U j x := by
    have hV := (contDiff_inv hU hu).differentiable two_ne_zero x
    have hD := (contDiff_pd hU j).differentiable one_ne_zero x
    change pd i (fun y => inv U y * pd j U y) x = _
    rw [pd_mul hV hD, pd_inv hU hu]
    simp only [leftLog, neg_mul, mul_assoc]
    abel
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    simp only [curl, key, wedge, val, Prod.fst_neg, Prod.snd_neg]
    rw [pd_comm hU]
    abel

theorem curl_adjoint (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (x : Space) :
    curl (adjoint U A) x = conj (inv U x) (U x) (curl A x) -
      wedge (val (leftLog U) x) (val (adjoint U A) x) -
      wedge (val (adjoint U A) x) (val (leftLog U) x) := by
  have key (i j : Fin 3) : pd i (adjoint U A j) x =
      inv U x * pd i (A j) x * U x - leftLog U i x * adjoint U A j x +
        adjoint U A j x * leftLog U i x := by
    have hV := (contDiff_inv hU hu).differentiable two_ne_zero x
    have hAj := (hA j).differentiable one_ne_zero x
    have h1 : DifferentiableAt ℝ (fun y => inv U y * A j y) x := hV.mul hAj
    change pd i (fun y => inv U y * A j y * U y) x = _
    rw [pd_mul h1 (hU.differentiable two_ne_zero x), pd_mul hV hAj, pd_inv hU hu]
    simp only [leftLog, adjoint, add_mul, neg_mul, mul_assoc]
    rw [← mul_assoc (U x) (inv U x), mul_inv hu, one_mul]
    abel
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    simp only [curl, key, conj, wedge, val, Prod.fst_sub, Prod.snd_sub, mul_sub, sub_mul]
    abel

theorem curl_adjointRev (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (x : Space) :
    curl (adjointRev U A) x = conj (U x) (inv U x) (curl A x) +
      wedge (val (rightLog U) x) (val (adjointRev U A) x) +
      wedge (val (adjointRev U A) x) (val (rightLog U) x) := by
  have key (i j : Fin 3) : pd i (adjointRev U A j) x =
      U x * pd i (A j) x * inv U x + rightLog U i x * adjointRev U A j x -
        adjointRev U A j x * rightLog U i x := by
    have hV := (contDiff_inv hU hu).differentiable two_ne_zero x
    have hAj := (hA j).differentiable one_ne_zero x
    have hUx := hU.differentiable two_ne_zero x
    have h1 : DifferentiableAt ℝ (fun y => U y * A j y) x := hUx.mul hAj
    change pd i (fun y => U y * A j y * inv U y) x = _
    rw [pd_mul h1 hV, pd_mul hUx hAj, pd_inv hU hu]
    simp only [rightLog, adjointRev, add_mul, mul_neg, mul_assoc]
    rw [← mul_assoc (inv U x) (U x), inv_mul hu, one_mul]
    abel
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    simp only [curl, key, conj, wedge, val, Prod.fst_add, Prod.snd_add, mul_sub, sub_mul]
    abel

theorem curl_add_smul {P Q : Fin 3 → Space → R} (c : ℂ) {x : Space}
    (hP : ∀ i, DifferentiableAt ℝ (P i) x) (hQ : ∀ i, DifferentiableAt ℝ (Q i) x) :
    curl (fun i y => P i y + c • Q i y) x = curl P x + c • curl Q x := by
  have key (i j : Fin 3) : pd i (fun y => P j y + c • Q j y) x =
      pd i (P j) x + c • pd i (Q j) x := by
    rw [pd_add (hP j) (by exact (hQ j).const_smul c), pd_const_smul c (hQ j)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    simp only [curl, key, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_sub]
    abel

/-! ## Goal 1: the pointwise gauge shift -/

/-- **Pointwise gauge shift for every coefficient `c`** of the inhomogeneous term.
Hypotheses: `U` is C² and pointwise invertible, every `A i` is C¹, `τ` is a
continuous cyclic trace. Here `X = U⁻¹AU` and `Y = U⁻¹dU`. -/
theorem cs_gauge (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (c : ℂ) (x : Space) :
    let X := val (adjoint U A) x
    let Y := val (leftLog U) x
    cs τ (val (gauge c U A) x) (curl (gauge c U A) x) - cs τ (val A x) (curl A x) =
      c * divergence (flux τ (adjoint U A) (leftLog U)) x
        - 2 * (1 + I * c) * pair τ Y (wedge X X)
        - 2 * c * (1 + I * c) * pair τ X (wedge Y Y)
        - c ^ 2 * (1 + 2 * I * c / 3) * cube τ Y := by
  intro X Y
  have hXd (i : Fin 3) : DifferentiableAt ℝ (adjoint U A i) x :=
    (contDiff_adjoint hU hu hA i).differentiable one_ne_zero x
  have hYd (i : Fin 3) : DifferentiableAt ℝ (leftLog U i) x :=
    (contDiff_leftLog hU hu i).differentiable one_ne_zero x
  have hv : val (gauge c U A) x = X + c • Y := rfl
  have hc : curl (gauge c U A) x = curl (adjoint U A) x + c • curl (leftLog U) x :=
    curl_add_smul c hXd hYd
  have hXv : X = conj (inv U x) (U x) (val A x) := rfl
  have hinv : cs τ (val A x) (curl A x) =
      cs τ X (conj (inv U x) (U x) (curl A x)) := by
    rw [cs, cs, hXv, pair_conj τ _ _ hτ (mul_inv hu x), cube_conj τ _ hτ (mul_inv hu x)]
  rw [hv, hc, hinv, divergence_flux τ hτ hXd hYd, curl_leftLog hU hu, curl_adjoint hU hu hA]
  change cs τ (X + c • Y)
        (conj (inv U x) (U x) (curl A x) - wedge Y X - wedge X Y + c • -wedge Y Y) -
      cs τ X (conj (inv U x) (U x) (curl A x)) =
    c * (pair τ Y (conj (inv U x) (U x) (curl A x) - wedge Y X - wedge X Y) -
        pair τ X (-wedge Y Y)) - _ - _ - _
  generalize conj (inv U x) (U x) (curl A x) = G
  simp only [cs, cube_add_smul τ X Y c hτ, pair_add_left, pair_add_right, pair_sub_right,
    pair_neg_right, pair_smul_left, pair_smul_right]
  rw [cyclic τ X X Y hτ, cyclic τ X Y X hτ, cyclic τ Y Y X hτ, cyclic τ Y X Y hτ]
  unfold cube
  ring

/-- **Gauge shift for `A' = U⁻¹AU + i U⁻¹dU`**:
`cs(A') - cs(A) = τ((U⁻¹dU)³)/3 + i d τ(A ∧ dU U⁻¹)`. The divergence term has
coefficient `+i`. Same hypotheses as `cs_gauge`. -/
theorem cs_gauge_consistent (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (x : Space) :
    cs τ (val (gauge I U A) x) (curl (gauge I U A) x) - cs τ (val A x) (curl A x) =
      cube τ (val (leftLog U) x) / 3 + I * divergence (flux τ A (rightLog U)) x := by
  have hf : flux τ (adjoint U A) (leftLog U) = flux τ A (rightLog U) := by
    funext y
    have h (a b : R) : τ (inv U y * a * U y * (inv U y * b)) = τ (a * (b * inv U y)) := by
      rw [mul_assoc (inv U y * a), ← mul_assoc (U y), mul_inv hu, one_mul,
        mul_assoc, hτ, mul_assoc]
    simp only [flux, wedge, val, adjoint, leftLog, rightLog, map_sub, h]
  rw [cs_gauge τ hτ hU hu hA I x, hf, Complex.I_mul_I]
  have e : (2 : ℂ) * I * I / 3 = -2 / 3 := by rw [mul_assoc, Complex.I_mul_I]; ring
  rw [e, Complex.I_sq]
  ring

/-- **Wrong sign of the inhomogeneous term**, `A' = U⁻¹AU - i U⁻¹dU` with the
same field strength convention: the exact result, with `X = U⁻¹AU`, `Y = U⁻¹dU`. -/
theorem cs_gauge_wrong_sign (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (x : Space) :
    let X := val (adjoint U A) x
    let Y := val (leftLog U) x
    cs τ (val (gauge (-I) U A) x) (curl (gauge (-I) U A) x) - cs τ (val A x) (curl A x) =
      -I * divergence (flux τ (adjoint U A) (leftLog U)) x
        - 4 * pair τ Y (wedge X X) + 4 * I * pair τ X (wedge Y Y) + 5 / 3 * cube τ Y := by
  intro X Y
  have h₁ : (1 : ℂ) + I * -I = 2 := by rw [mul_neg, Complex.I_mul_I]; ring
  have h₂ : (1 : ℂ) + 2 * I * -I / 3 = 5 / 3 := by
    rw [mul_neg, mul_assoc, Complex.I_mul_I]; ring
  rw [cs_gauge τ hτ hU hu hA (-I) x, h₁, h₂, neg_sq, Complex.I_sq]
  ring

/-- **Conjugation order opposite to the derivative**, `A' = U A U⁻¹ + c U⁻¹dU`,
for every `c`. Here `X = UAU⁻¹`, `Y = U⁻¹dU`, `Z = dU U⁻¹`. -/
theorem cs_mixedGauge (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (c : ℂ) (x : Space) :
    let X := val (adjointRev U A) x
    let Y := val (leftLog U) x
    let Z := val (rightLog U) x
    cs τ (val (mixedGauge c U A) x) (curl (mixedGauge c U A) x) - cs τ (val A x) (curl A x) =
      c * divergence (flux τ (adjointRev U A) (leftLog U)) x
        + 2 * pair τ Z (wedge X X)
        - 2 * I * c * pair τ Y (wedge X X)
        - 2 * c * (1 + I * c) * pair τ X (wedge Y Y)
        - c ^ 2 * (1 + 2 * I * c / 3) * cube τ Y := by
  intro X Y Z
  have hXd (i : Fin 3) : DifferentiableAt ℝ (adjointRev U A i) x :=
    (contDiff_adjointRev hU hu hA i).differentiable one_ne_zero x
  have hYd (i : Fin 3) : DifferentiableAt ℝ (leftLog U i) x :=
    (contDiff_leftLog hU hu i).differentiable one_ne_zero x
  have hv : val (mixedGauge c U A) x = X + c • Y := rfl
  have hc : curl (mixedGauge c U A) x = curl (adjointRev U A) x + c • curl (leftLog U) x :=
    curl_add_smul c hXd hYd
  have hXv : X = conj (U x) (inv U x) (val A x) := rfl
  have hinv : cs τ (val A x) (curl A x) =
      cs τ X (conj (U x) (inv U x) (curl A x)) := by
    rw [cs, cs, hXv, pair_conj τ _ _ hτ (inv_mul hu x), cube_conj τ _ hτ (inv_mul hu x)]
  rw [hv, hc, hinv, divergence_flux τ hτ hXd hYd, curl_leftLog hU hu, curl_adjointRev hU hu hA]
  change cs τ (X + c • Y)
        (conj (U x) (inv U x) (curl A x) + wedge Z X + wedge X Z + c • -wedge Y Y) -
      cs τ X (conj (U x) (inv U x) (curl A x)) =
    c * (pair τ Y (conj (U x) (inv U x) (curl A x) + wedge Z X + wedge X Z) -
        pair τ X (-wedge Y Y)) + _ - _ - _ - _
  generalize conj (U x) (inv U x) (curl A x) = G
  simp only [cs, cube_add_smul τ X Y c hτ, pair_add_left, pair_add_right,
    pair_neg_right, pair_smul_left, pair_smul_right]
  rw [cyclic τ X X Z hτ, cyclic τ X Z X hτ]
  unfold cube
  ring

/-- The `c = i` case of `cs_mixedGauge` (rule `A' = UAU⁻¹ + i U⁻¹dU`), for cyclic `τ`, C² pointwise
invertible `U` and C¹ `A`. With `X = UAU⁻¹`, `Y = U⁻¹dU`, `Z = dU U⁻¹`:
`cs(A') - cs(A) = τ(Y ∧ Y ∧ Y)/3 + i d τ(X ∧ Y) + 2 τ((Y + Z) ∧ X ∧ X)`. The divergence term pairs
`UAU⁻¹` with `U⁻¹dU`, unlike `cs_gauge_consistent`, which pairs `A` with `dU U⁻¹`. -/
theorem cs_mixedGauge_I (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (x : Space) :
    let X := val (adjointRev U A) x
    let Y := val (leftLog U) x
    let Z := val (rightLog U) x
    cs τ (val (mixedGauge I U A) x) (curl (mixedGauge I U A) x) - cs τ (val A x) (curl A x) =
      cube τ Y / 3 + I * divergence (flux τ (adjointRev U A) (leftLog U)) x
        + 2 * pair τ (Y + Z) (wedge X X) := by
  intro X Y Z
  rw [cs_mixedGauge τ hτ hU hu hA I x, pair_add_left]
  have h₁ : (2 : ℂ) * I * I = -2 := by rw [mul_assoc, Complex.I_mul_I]; ring
  rw [h₁, Complex.I_mul_I, Complex.I_sq]
  ring

/-! ## Goal 3: additivity of the winding integral -/

set_option maxHeartbeats 1000000 in
-- elaboration of the noncommutative rewrites is slow
/-- For cyclic `τ` and C², pointwise invertible `U₁`, `U₂`, pointwise:
`τ(((U₁U₂)⁻¹d(U₁U₂))³) = τ((U₁⁻¹dU₁)³) + τ((U₂⁻¹dU₂)³) - 3 d τ(U₁⁻¹dU₁ ∧ dU₂ U₂⁻¹)`. -/
theorem cube_leftLog_mul (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {U₁ U₂ : Space → R} (h₁ : ContDiff ℝ 2 U₁) (h₂ : ContDiff ℝ 2 U₂)
    (u₁ : ∀ x, IsUnit (U₁ x)) (u₂ : ∀ x, IsUnit (U₂ x)) (x : Space) :
    cube τ (val (leftLog (fun y => U₁ y * U₂ y)) x) =
      cube τ (val (leftLog U₁) x) + cube τ (val (leftLog U₂) x) -
        3 * divergence (flux τ (leftLog U₁) (rightLog U₂)) x := by
  have hL (i : Fin 3) : leftLog (fun y => U₁ y * U₂ y) i x =
      inv U₂ x * leftLog U₁ i x * U₂ x + leftLog U₂ i x := by
    have hi : inv (fun y => U₁ y * U₂ y) x = inv U₂ x * inv U₁ x := by
      obtain ⟨a, ha⟩ := u₁ x
      obtain ⟨b, hb⟩ := u₂ x
      simp only [inv, ← ha, ← hb, ← Units.val_mul, Ring.inverse_unit, _root_.mul_inv_rev]
    simp only [leftLog, hi]
    rw [pd_mul (h₁.differentiable two_ne_zero x) (h₂.differentiable two_ne_zero x), mul_add]
    congr 1
    · simp only [mul_assoc]
    · rw [mul_assoc, ← mul_assoc (inv U₁ x), inv_mul u₁, one_mul]
  set X := val (adjoint U₂ (leftLog U₁)) x with hX
  set Y := val (leftLog U₂) x with hY
  have hv : val (leftLog (fun y => U₁ y * U₂ y)) x = X + (1 : ℂ) • Y := by
    rw [one_smul]
    simp only [val, hL]
    rfl
  have hA := contDiff_leftLog h₁ u₁
  have hXd (i : Fin 3) : DifferentiableAt ℝ (adjoint U₂ (leftLog U₁) i) x :=
    (contDiff_adjoint h₂ u₂ hA i).differentiable one_ne_zero x
  have hYd (i : Fin 3) : DifferentiableAt ℝ (leftLog U₂ i) x :=
    (contDiff_leftLog h₂ u₂ i).differentiable one_ne_zero x
  have hf : flux τ (adjoint U₂ (leftLog U₁)) (leftLog U₂) =
      flux τ (leftLog U₁) (rightLog U₂) := by
    funext y
    have h (a b : R) : τ (inv U₂ y * a * U₂ y * (inv U₂ y * b)) = τ (a * (b * inv U₂ y)) := by
      rw [mul_assoc (inv U₂ y * a), ← mul_assoc (U₂ y), mul_inv u₂, one_mul,
        mul_assoc, hτ, mul_assoc]
    have e (i : Fin 3) : adjoint U₂ (leftLog U₁) i y = inv U₂ y * leftLog U₁ i y * U₂ y := rfl
    have e' (i : Fin 3) : leftLog U₂ i y = inv U₂ y * pd i U₂ y := rfl
    have e'' (i : Fin 3) : rightLog U₂ i y = pd i U₂ y * inv U₂ y := rfl
    simp only [flux, wedge, val, e, e', e'', map_sub, h]
  have hX' : X = conj (inv U₂ x) (U₂ x) (val (leftLog U₁) x) := rfl
  have hw : conj (inv U₂ x) (U₂ x) (curl (leftLog U₁) x) = -wedge X X := by
    rw [curl_leftLog h₁ u₁, hX']
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals
      simp only [conj, wedge, Prod.fst_neg, Prod.snd_neg, conj_mul (mul_inv u₂ x), mul_neg,
        neg_mul, mul_sub, sub_mul]
  rw [hv, cube_add_smul τ X Y 1 hτ, ← hf, divergence_flux τ hτ hXd hYd,
    curl_adjoint h₂ u₂ hA, curl_leftLog h₂ u₂, hw, ← hX, ← hY,
    show cube τ X = cube τ (val (leftLog U₁) x) from cube_conj τ (val (leftLog U₁) x) hτ (mul_inv u₂ x)]
  simp only [pair_sub_right, pair_neg_right]
  rw [cyclic τ Y Y X hτ, cyclic τ Y X Y hτ]
  unfold cube
  ring

/-! ## Box integrals -/

/-- `winding` and `csFunctional` on the box `[a, b]`. -/
def winding (τ : R →L[ℂ] ℂ) (U : Space → R) (a b : Space) : ℂ :=
  (∫ x in Set.Icc a b, cube τ (val (leftLog U) x)) / (24 * (π : ℂ) ^ 2)

def csFunctional (τ : R →L[ℂ] ℂ) (A : Fin 3 → Space → R) (a b : Space) : ℂ :=
  (∫ x in Set.Icc a b, cs τ (val A x) (curl A x)) / (8 * (π : ℂ) ^ 2)

theorem continuous_cube (τ : R →L[ℂ] ℂ) {P : Fin 3 → Space → R} (hP : ∀ i, Continuous (P i)) :
    Continuous fun x => cube τ (val P x) := by
  have h0 := hP 0
  have h1 := hP 1
  have h2 := hP 2
  unfold cube pair wedge val
  fun_prop

theorem continuous_cs (τ : R →L[ℂ] ℂ) {P : Fin 3 → Space → R} (hP : ∀ i, ContDiff ℝ 1 (P i)) :
    Continuous fun x => cs τ (val P x) (curl P x) := by
  have h0 := (hP 0).continuous
  have h1 := (hP 1).continuous
  have h2 := (hP 2).continuous
  have hd (i j : Fin 3) : Continuous (pd i (P j)) :=
    ((hP j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have := hd 0 1
  have := hd 0 2
  have := hd 1 0
  have := hd 1 2
  have := hd 2 0
  have := hd 2 1
  unfold cs cube pair wedge val curl
  fun_prop

theorem contDiff_flux (τ : R →L[ℂ] ℂ) {P Q : Fin 3 → Space → R}
    (hP : ∀ i, ContDiff ℝ 1 (P i)) (hQ : ∀ i, ContDiff ℝ 1 (Q i)) :
    ContDiff ℝ 1 (flux τ P Q) := by
  have h (a b c d : Fin 3) : ContDiff ℝ 1 fun x => τ (P a x * Q b x - P c x * Q d x) :=
    (τ.restrictScalars ℝ).contDiff.comp (((hP a).mul (hQ b)).sub ((hP c).mul (hQ d)))
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  exacts [h 1 2 2 1, h 2 0 0 2, h 0 1 1 0]

theorem continuous_divergence {F : Space → Fin 3 → ℂ} (hF : ContDiff ℝ 1 F) :
    Continuous (divergence F) := by
  unfold divergence pd
  exact continuous_finsetSum _ fun i _ =>
    ((contDiff_pi.mp hF i).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Divergence theorem: for `F` C¹ and `a ≤ b`, the integral of `div F` over `[a, b]` vanishes
if, for each `i`, the i-th component of `F` agrees at `x i = a i` and `x i = b i` for all
transverse coordinates. -/
theorem integral_divergence_zero {F : Space → Fin 3 → ℂ} (hF : ContDiff ℝ 1 F)
    (a b : Space) (hab : a ≤ b)
    (hp : ∀ (i : Fin 3) (y : Fin 2 → ℝ), F (i.insertNth (b i) y) i = F (i.insertNth (a i) y) i) :
    ∫ x in Set.Icc a b, divergence F x = 0 := by
  have hd : ∀ x, HasFDerivAt F (fderiv ℝ F x) x := fun x =>
    (hF.differentiable one_ne_zero x).hasFDerivAt
  have he : divergence F = fun x => ∑ i, fderiv ℝ F x (Pi.single i 1) i := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    change fderiv ℝ (fun y => F y i) x (Pi.single i 1) = _
    rw [fderiv_apply (hF.differentiable one_ne_zero x)]
    rfl
  have hi := (continuous_divergence hF).integrableOn_Icc (a := a) (b := b) (μ := volume)
  rw [he] at hi ⊢
  rw [integral_divergence_of_hasFDerivAt_off_countable a b hab F (fderiv ℝ F) ∅
    Set.countable_empty hF.continuous.continuousOn (fun x _ => hd x) hi]
  simp only [hp, sub_self, Finset.sum_const_zero]

/-- **Additivity with its boundary term** on any box: C², pointwise invertible maps. -/
theorem winding_mul_boundary (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {U₁ U₂ : Space → R} (h₁ : ContDiff ℝ 2 U₁) (h₂ : ContDiff ℝ 2 U₂)
    (u₁ : ∀ x, IsUnit (U₁ x)) (u₂ : ∀ x, IsUnit (U₂ x)) (a b : Space) :
    winding τ (fun y => U₁ y * U₂ y) a b = winding τ U₁ a b + winding τ U₂ a b -
      (∫ x in Set.Icc a b, divergence (flux τ (leftLog U₁) (rightLog U₂)) x) /
        (8 * (π : ℂ) ^ 2) := by
  have hc₁ := (continuous_cube τ fun i => (contDiff_leftLog h₁ u₁ i).continuous)
  have hc₂ := (continuous_cube τ fun i => (contDiff_leftLog h₂ u₂ i).continuous)
  have hc₃ := continuous_divergence
    (contDiff_flux τ (contDiff_leftLog h₁ u₁) (contDiff_rightLog h₂ u₂))
  have i₁ := hc₁.integrableOn_Icc (a := a) (b := b) (μ := volume)
  have i₂ := hc₂.integrableOn_Icc (a := a) (b := b) (μ := volume)
  have i₃ : IntegrableOn (fun x => 3 * divergence (flux τ (leftLog U₁) (rightLog U₂)) x)
      (Set.Icc a b) := (hc₃.integrableOn_Icc (a := a) (b := b) (μ := volume)).const_mul 3
  simp only [winding, cube_leftLog_mul τ hτ h₁ h₂ u₁ u₂]
  rw [integral_sub (by exact i₁.add i₂) i₃, integral_add i₁ i₂, integral_const_mul]
  ring

/-- **Gauge shift of the Chern-Simons functional with its boundary term** on any box, for cyclic
`τ`, C² pointwise invertible `U`, C¹ `A` and `A' = U⁻¹AU + i U⁻¹dU`. -/
theorem csFunctional_gauge_boundary (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (a b : Space) :
    csFunctional τ (gauge I U A) a b - csFunctional τ A a b = winding τ U a b +
      I * (∫ x in Set.Icc a b, divergence (flux τ A (rightLog U)) x) / (8 * (π : ℂ) ^ 2) := by
  have hg : ∀ i, ContDiff ℝ 1 (gauge I U A i) := fun i =>
    (contDiff_adjoint hU hu hA i).add ((contDiff_leftLog hU hu i).const_smul I)
  have i₁ := (continuous_cs τ hg).integrableOn_Icc (a := a) (b := b) (μ := volume)
  have i₂ := (continuous_cs τ hA).integrableOn_Icc (a := a) (b := b) (μ := volume)
  have i₃ := (continuous_cube τ fun i => (contDiff_leftLog hU hu i).continuous).integrableOn_Icc
    (a := a) (b := b) (μ := volume)
  have i₄ := (continuous_divergence (contDiff_flux τ hA
    (contDiff_rightLog hU hu))).integrableOn_Icc (a := a) (b := b) (μ := volume)
  have i₃' : IntegrableOn (fun x => cube τ (val (leftLog U) x) / 3) (Set.Icc a b) :=
    i₃.div_const 3
  have i₄' : IntegrableOn (fun x => I * divergence (flux τ A (rightLog U)) x) (Set.Icc a b) :=
    i₄.const_mul I
  have h := integral_congr_ae (μ := volume.restrict (Set.Icc a b))
    (Filter.Eventually.of_forall (cs_gauge_consistent τ hτ hU hu hA))
  rw [integral_sub i₁ i₂, integral_add i₃' i₄', integral_div, integral_const_mul] at h
  simp only [csFunctional, winding]
  rw [← sub_div, h]
  ring

/-! ## The periodic unit cube -/

/-- Period one in each of the three coordinates. -/
def Periodic3 {E : Type*} (F : Space → E) : Prop := ∀ i x, F (x + Pi.single i 1) = F x

theorem insertNth_one (i : Fin 3) (y : Fin 2 → ℝ) :
    (i.insertNth (1 : ℝ) y : Space) = i.insertNth 0 y + Pi.single i 1 := by
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j
  · simp
  · simp [Fin.succAbove_ne]

theorem periodic_pd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space → E}
    (hF : Periodic3 F) (j : Fin 3) : Periodic3 (pd j F) := by
  intro i x
  have h : (fun y => F (y + Pi.single i 1)) = F := funext (hF i)
  simp only [pd]
  rw [← fderiv_comp_add_right, h]

theorem periodic_logs (hp : Periodic3 U) (j : Fin 3) :
    Periodic3 (leftLog U j) ∧ Periodic3 (rightLog U j) := by
  constructor <;> intro i x <;> simp only [leftLog, rightLog, inv, hp i x, periodic_pd hp j i x]

theorem integral_divergence_flux_periodic (τ : R →L[ℂ] ℂ) {P Q : Fin 3 → Space → R}
    (hP : ∀ i, ContDiff ℝ 1 (P i)) (hQ : ∀ i, ContDiff ℝ 1 (Q i))
    (pP : ∀ i, Periodic3 (P i)) (pQ : ∀ i, Periodic3 (Q i)) :
    ∫ x in Set.Icc (0 : Space) 1, divergence (flux τ P Q) x = 0 := by
  refine integral_divergence_zero (contDiff_flux τ hP hQ) 0 1 zero_le_one fun i y => ?_
  simp only [Pi.one_apply, Pi.zero_apply]
  rw [insertNth_one]
  simp only [flux, val, pP _ i, pQ _ i]

/-- **Additivity of the winding integral** on the unit cube, for cyclic `τ` and C², pointwise
invertible, period-one `U₁`, `U₂`. -/
theorem winding_mul (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {U₁ U₂ : Space → R} (h₁ : ContDiff ℝ 2 U₁) (h₂ : ContDiff ℝ 2 U₂)
    (u₁ : ∀ x, IsUnit (U₁ x)) (u₂ : ∀ x, IsUnit (U₂ x))
    (p₁ : Periodic3 U₁) (p₂ : Periodic3 U₂) :
    winding τ (fun y => U₁ y * U₂ y) 0 1 = winding τ U₁ 0 1 + winding τ U₂ 0 1 := by
  rw [winding_mul_boundary τ hτ h₁ h₂ u₁ u₂, integral_divergence_flux_periodic τ
    (contDiff_leftLog h₁ u₁) (contDiff_rightLog h₂ u₂) (fun i => (periodic_logs p₁ i).1)
    (fun i => (periodic_logs p₂ i).2), zero_div, sub_zero]

/-- **Gauge shift of the Chern-Simons functional** on the unit cube: `W[A'] - W[A]` equals the
winding integral of `U`, where `A' = U⁻¹AU + i U⁻¹dU`, for cyclic `τ`, C² pointwise invertible
period-one `U` and C¹ period-one `A`. -/
theorem csFunctional_gauge_periodic (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x)) (pU : Periodic3 U)
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) (pA : ∀ i, Periodic3 (A i)) :
    csFunctional τ (gauge I U A) 0 1 - csFunctional τ A 0 1 = winding τ U 0 1 := by
  rw [csFunctional_gauge_boundary τ hτ hU hu hA, integral_divergence_flux_periodic τ hA
    (contDiff_rightLog hU hu) pA (fun i => (periodic_logs pU i).2), mul_zero, zero_div, add_zero]

end Calculus

/-! ## N × N matrices -/

/-- Continuous linear functionals for the norm topology of a normed algebra. -/
abbrev Functional (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] := R →L[ℂ] ℂ

/-- The matrix trace as a continuous linear map. -/
def traceCLM (N : ℕ) : Functional (Matrix (Fin N) (Fin N) ℂ) where
  toLinearMap := traceLinearMap (Fin N) ℂ ℂ
  cont := LinearMap.continuous_of_finiteDimensional _

theorem traceCLM_apply (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : traceCLM N M = trace M := rfl

theorem traceCLM_comm (N : ℕ) (a b : Matrix (Fin N) (Fin N) ℂ) :
    traceCLM N (a * b) = traceCLM N (b * a) := trace_mul_comm a b

/-- **The N × N pointwise identity** with hypotheses `det U ≠ 0`, `U` C², `A` C¹. -/
theorem matrix_cs_gauge (N : ℕ) {U : Space → Matrix (Fin N) (Fin N) ℂ}
    (hU : ContDiff ℝ 2 U) (hu : ∀ x, (U x).det ≠ 0)
    {A : Fin 3 → Space → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ i, ContDiff ℝ 1 (A i)) (x : Space) :
    cs (traceCLM N) (val (gauge I U A) x) (curl (gauge I U A) x) -
        cs (traceCLM N) (val A x) (curl A x) =
      cube (traceCLM N) (val (leftLog U) x) / 3 +
        I * divergence (flux (traceCLM N) A (rightLog U)) x :=
  cs_gauge_consistent (traceCLM N) (traceCLM_comm N) hU
    (fun y => (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hu y))) hA x

/-! ## Goal 2: periodic SU(2) maps of winding number k -/

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Polar angle `π σ(1/2 - cos 2πx)`, with `σ = Real.smoothTransition`. -/
def theta (x : ℝ) : ℝ := π * Real.smoothTransition (1 / 2 - Real.cos (2 * π * x))

/-- Switch function `σ(sin 2πx + 1/2)`. -/
def chi (x : ℝ) : ℝ := Real.smoothTransition (Real.sin (2 * π * x) + 1 / 2)

def nvecx (k : ℤ) (x y : ℝ) : ℝ :=
  Real.sin (theta x) * (chi x * Real.cos (2 * π * k * y) + 1 - chi x)

def nvecy (k : ℤ) (x y : ℝ) : ℝ := Real.sin (theta x) * chi x * Real.sin (2 * π * k * y)

def nvecz (x : ℝ) : ℝ := Real.cos (theta x)

/-- `a σ₁ + b σ₂ + c σ₃`. -/
def pauli (a b c : ℂ) : Mat := !![c, a - I * b; a + I * b, -c]

def nhat (k : ℤ) (x y : ℝ) : Mat := pauli (nvecx k x y) (nvecy k x y) (nvecz x)

/-- `cos(πz) + i sin(πz) n_k(x,y)·σ`. -/
def gMap (k : ℤ) (v : Space) : Mat :=
  (Real.cos (π * v 2) : ℂ) • 1 + (I * Real.sin (π * v 2)) • nhat k (v 0) (v 1)

/-- `cos(πz) + i sin(πz) σ₃`. -/
def hMap (v : Space) : Mat :=
  (Real.cos (π * v 2) : ℂ) • 1 + (I * Real.sin (π * v 2)) • pauli 0 0 1

/-- The SU(2) map of winding number `k`. -/
def Uk (k : ℤ) (v : Space) : Mat := gMap k v * hMap v

theorem pauli_sq (a b c : ℂ) : pauli a b c * pauli a b c = (a ^ 2 + b ^ 2 + c ^ 2) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals linear_combination (-b ^ 2) * Complex.I_sq

theorem pauli_anticomm (a b c d e f : ℂ) :
    pauli a b c * pauli d e f + pauli d e f * pauli a b c =
      (2 * (a * d + b * e + c * f)) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli]
  all_goals ring_nf
  all_goals linear_combination (-2 * b * e) * Complex.I_sq

theorem pauli_triple (a b c d e f g h l : ℂ) :
    trace (pauli a b c * (pauli d e f * pauli g h l - pauli g h l * pauli d e f)) =
      4 * I * (a * (e * l - f * h) + b * (f * g - d * l) + c * (d * h - e * g)) := by
  simp [pauli, trace_fin_two]
  ring

theorem n_unit_aux (x : ℝ) :
    (Real.sin (theta x) = 0 ∧ deriv theta x = 0) ∨
      (deriv chi x = 0 ∧ (chi x = 0 ∨ chi x = 1)) := by
  have hmin : ∀ t : ℝ, t ≤ 0 ∨ 1 ≤ t → deriv Real.smoothTransition t = 0 := by
    intro t ht
    rcases ht with ht | ht
    · apply IsLocalMin.deriv_eq_zero
      refine Filter.Eventually.of_forall fun s => ?_
      rw [Real.smoothTransition.zero_of_nonpos ht]
      exact Real.smoothTransition.nonneg s
    · apply IsLocalMax.deriv_eq_zero
      refine Filter.Eventually.of_forall fun s => ?_
      rw [Real.smoothTransition.one_of_one_le ht]
      exact Real.smoothTransition.le_one s
  have hd : ∀ t : ℝ, DifferentiableAt ℝ Real.smoothTransition t := fun t =>
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t
  have hθ : deriv theta x = π * (deriv Real.smoothTransition (1 / 2 - Real.cos (2 * π * x)) *
      (Real.sin (2 * π * x) * (2 * π))) := by
    refine HasDerivAt.deriv (((hd _).hasDerivAt.comp x ?_).const_mul π)
    have := (((hasDerivAt_id x).const_mul (2 * π)).cos).const_sub (1 / 2 : ℝ)
    simpa using this
  have hχ : deriv chi x = deriv Real.smoothTransition (Real.sin (2 * π * x) + 1 / 2) *
      (Real.cos (2 * π * x) * (2 * π)) := by
    refine HasDerivAt.deriv ((hd _).hasDerivAt.comp x ?_)
    have := (((hasDerivAt_id x).const_mul (2 * π)).sin).add_const (1 / 2 : ℝ)
    simpa using this
  have hsq := Real.sin_sq_add_cos_sq (2 * π * x)
  by_cases hc : 1 / 2 ≤ |Real.cos (2 * π * x)|
  · left
    have ht : 1 / 2 - Real.cos (2 * π * x) ≤ 0 ∨ 1 ≤ 1 / 2 - Real.cos (2 * π * x) := by
      rcases le_abs.mp hc with h | h
      · left; linarith
      · right; linarith
    refine ⟨?_, by rw [hθ, hmin _ ht, zero_mul, mul_zero]⟩
    rcases ht with h | h
    · rw [theta, Real.smoothTransition.zero_of_nonpos h, mul_zero, Real.sin_zero]
    · rw [theta, Real.smoothTransition.one_of_one_le h, mul_one, Real.sin_pi]
  · right
    have hc' := abs_lt.mp (not_le.mp hc)
    have ht : Real.sin (2 * π * x) + 1 / 2 ≤ 0 ∨ 1 ≤ Real.sin (2 * π * x) + 1 / 2 := by
      rcases le_total (Real.sin (2 * π * x)) 0 with h | h
      · left; nlinarith [hc'.1, hc'.2]
      · right; nlinarith [hc'.1, hc'.2]
    refine ⟨by rw [hχ, hmin _ ht, zero_mul], ?_⟩
    rcases ht with h | h
    · left; exact Real.smoothTransition.zero_of_nonpos h
    · right; exact Real.smoothTransition.one_of_one_le h

theorem n_unit (k : ℤ) (x y : ℝ) : nvecx k x y ^ 2 + nvecy k x y ^ 2 + nvecz x ^ 2 = 1 := by
  have h1 := Real.sin_sq_add_cos_sq (theta x)
  have h2 := Real.sin_sq_add_cos_sq (2 * π * k * y)
  unfold nvecx nvecy nvecz
  rcases n_unit_aux x with ⟨hs, _⟩ | ⟨_, h | h⟩
  · rw [hs] at h1 ⊢
    linear_combination h1
  · rw [h]
    linear_combination h1
  · rw [h]
    linear_combination h1 + Real.sin (theta x) ^ 2 * h2

theorem contDiff_theta : ContDiff ℝ ∞ theta := by
  unfold theta
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))

theorem contDiff_chi : ContDiff ℝ ∞ chi := by
  unfold chi
  exact Real.smoothTransition.contDiff.comp
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).add contDiff_const)

theorem contDiff_pauli {a b c : Space → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ fun v => pauli (a v) (b v) (c v) := by
  have h : (fun v => pauli (a v) (b v) (c v)) =
      fun v => a v • pauli 1 0 0 + b v • pauli 0 1 0 + c v • pauli 0 0 1 := by
    funext v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli, mul_comm, sub_eq_add_neg]
  rw [h]
  exact ((ha.smul contDiff_const).add (hb.smul contDiff_const)).add (hc.smul contDiff_const)

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun v : Space => v i := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff

theorem contDiff_cz : ContDiff ℝ ∞ fun v : Space => (Real.cos (π * v 2) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_coord 2)))

theorem contDiff_sz : ContDiff ℝ ∞ fun v : Space => I * (Real.sin (π * v 2) : ℂ) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 2))))

theorem contDiff_gMap (k : ℤ) : ContDiff ℝ ∞ (gMap k) := by
  have hθ : ContDiff ℝ ∞ fun v : Space => theta (v 0) := contDiff_theta.comp (contDiff_coord 0)
  have hχ : ContDiff ℝ ∞ fun v : Space => chi (v 0) := contDiff_chi.comp (contDiff_coord 0)
  have hy : ContDiff ℝ ∞ fun v : Space => 2 * π * k * v 1 := contDiff_const.mul (contDiff_coord 1)
  have hn : ContDiff ℝ ∞ fun v : Space => nhat k (v 0) (v 1) :=
    contDiff_pauli
      (hθ.sin.mul (((hχ.mul hy.cos).add contDiff_const).sub hχ))
      ((hθ.sin.mul hχ).mul hy.sin) hθ.cos
  exact (contDiff_cz.smul contDiff_const).add (contDiff_sz.smul hn)

theorem contDiff_hMap : ContDiff ℝ ∞ hMap :=
  (contDiff_cz.smul contDiff_const).add (contDiff_sz.smul contDiff_const)

/-- `U_k` is smooth. -/
theorem contDiff_Uk (k : ℤ) : ContDiff ℝ ∞ (Uk k) := (contDiff_gMap k).mul contDiff_hMap

/-- `c + i s N` and `c - i s N` are mutually inverse when `N² = 1` and `c² + s² = 1`. -/
theorem inverse_pair (c s : ℂ) (hcs : c ^ 2 + s ^ 2 = 1) (N : Mat) (hN : N * N = 1) :
    (c • (1 : Mat) - (I * s) • N) * (c • 1 + (I * s) • N) = 1 ∧
      (c • (1 : Mat) + (I * s) • N) * (c • 1 - (I * s) • N) = 1 := by
  constructor
  all_goals
    simp only [sub_mul, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
      mul_one, hN]
    match_scalars
    · linear_combination hcs - s ^ 2 * Complex.I_sq
    · ring

/-- `c + i s N` is in SU(2) when `c² + s² = 1` and `N = n·σ` with a unit vector `n`. -/
theorem su2_mem (c s a b d : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (hn : a ^ 2 + b ^ 2 + d ^ 2 = 1) :
    (c : ℂ) • (1 : Mat) + (I * s) • pauli a b d ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hcs' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  have hn' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  have hst : star ((c : ℂ) • (1 : Mat) + (I * s) • pauli a b d) =
      (c : ℂ) • (1 : Mat) - (I * s) • pauli a b d := by
    rw [star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli, conjTranspose_apply, sub_eq_add_neg]
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, hst]
  constructor
  · exact (inverse_pair c s hcs' _ (by rw [pauli_sq, hn', one_smul])).2
  · simp [det_fin_two, pauli]
    linear_combination hcs' + (s : ℂ) ^ 2 * hn' +
      (-((s : ℂ) ^ 2 * d ^ 2) - (s : ℂ) ^ 2 * a ^ 2 + (s : ℂ) ^ 2 * b ^ 2 * (I ^ 2 - 1)) *
        Complex.I_sq

theorem gMap_su (k : ℤ) (v : Space) : gMap k v ∈ specialUnitaryGroup (Fin 2) ℂ :=
  su2_mem _ _ _ _ _ (Real.cos_sq_add_sin_sq _) (n_unit k _ _)

theorem hMap_su (v : Space) : hMap v ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h := su2_mem (Real.cos (π * v 2)) (Real.sin (π * v 2)) 0 0 1
    (Real.cos_sq_add_sin_sq _) (by norm_num)
  simpa [hMap] using h

/-- `U_k` takes values in SU(2). -/
theorem Uk_su (k : ℤ) (v : Space) : Uk k v ∈ specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem (gMap_su k v) (hMap_su v)

theorem isUnit_of_su {M : Mat} (h : M ∈ specialUnitaryGroup (Fin 2) ℂ) : IsUnit M := by
  rw [mem_specialUnitaryGroup_iff] at h
  exact (isUnit_iff_isUnit_det _).mpr (h.2 ▸ isUnit_one)

theorem periodic_data (k : ℤ) (x y : ℝ) :
    nhat k (x + 1) y = nhat k x y ∧ nhat k x (y + 1) = nhat k x y := by
  have hx : 2 * π * (x + 1) = 2 * π * x + 2 * π := by ring
  have hy : 2 * π * k * (y + 1) = 2 * π * k * y + k * (2 * π) := by ring
  constructor
  · simp only [nhat, nvecx, nvecy, nvecz, theta, chi, hx, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp only [nhat, nvecx, nvecy, hy, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem periodic_gMap_xy (k : ℤ) (v : Space) :
    gMap k (v + Pi.single 0 1) = gMap k v ∧ gMap k (v + Pi.single 1 1) = gMap k v := by
  constructor <;> simp [gMap, (periodic_data k (v 0) (v 1))]

/-- `U_k` has period 1 in each coordinate. -/
theorem periodic_Uk (k : ℤ) : Periodic3 (Uk k) := by
  intro i v
  fin_cases i
  · simp [Uk, (periodic_gMap_xy k v).1, hMap]
  · simp [Uk, (periodic_gMap_xy k v).2, hMap]
  · have h : π * (v 2 + 1) = π * v 2 + π := by ring
    have hg : gMap k (v + Pi.single 2 1) = -gMap k v := by
      simp only [gMap, Pi.add_apply, Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true,
        Pi.single_eq_of_ne, add_zero, h, Real.cos_add_pi, Real.sin_add_pi]
      push_cast
      module
    have hh : hMap (v + Pi.single 2 1) = -hMap v := by
      simp only [hMap, Pi.add_apply, Pi.single_eq_same, h, Real.cos_add_pi, Real.sin_add_pi]
      push_cast
      module
    change Uk k (v + Pi.single 2 1) = Uk k v
    rw [Uk, Uk, hg, hh, neg_mul_neg]

/-! ### Derivatives of `gMap` -/

def nx (k : ℤ) (x y : ℝ) : Mat :=
  pauli (deriv (fun t => nvecx k t y) x : ℝ) (deriv (fun t => nvecy k t y) x : ℝ) (deriv nvecz x : ℝ)

def ny (k : ℤ) (x y : ℝ) : Mat :=
  pauli (deriv (fun t => nvecx k x t) y : ℝ) (deriv (fun t => nvecy k x t) y : ℝ) 0

theorem differentiable_theta : Differentiable ℝ theta :=
  contDiff_theta.differentiable (by simp)

theorem differentiable_chi : Differentiable ℝ chi :=
  contDiff_chi.differentiable (by simp)

theorem hasDerivAt_pauli {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => pauli (a s) (b s) (c s)) (pauli a' b' c') t := by
  have h (p q r : ℝ) : pauli p q r = p • pauli 1 0 0 + q • pauli 0 1 0 + r • pauli 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli, mul_comm, sub_eq_add_neg]
  simp only [h]
  exact ((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)

theorem n_derivs (k : ℤ) (x y : ℝ) :
    let a := Real.sin (theta x)
    let a' := Real.cos (theta x) * deriv theta x
    let w := 2 * π * k
    HasDerivAt (fun t => nvecx k t y)
      (a' * (chi x * Real.cos (w * y) + 1 - chi x) +
        a * (deriv chi x * Real.cos (w * y) - deriv chi x)) x ∧
    HasDerivAt (fun t => nvecy k t y)
      ((a' * chi x + a * deriv chi x) * Real.sin (w * y)) x ∧
    HasDerivAt nvecz (-a * deriv theta x) x ∧
    HasDerivAt (fun t => nvecx k x t) (a * (chi x * (-Real.sin (w * y) * w))) y ∧
    HasDerivAt (fun t => nvecy k x t) (a * chi x * (Real.cos (w * y) * w)) y := by
  intro a a' w
  have hθ := (differentiable_theta x).hasDerivAt
  have hχ := (differentiable_chi x).hasDerivAt
  have hy : HasDerivAt (fun t => w * t) w y := by
    simpa using (hasDerivAt_id y).const_mul w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hθ.sin.mul (((hχ.mul_const _).add_const 1).sub hχ)
  · exact (hθ.sin.mul hχ).mul_const _
  · have h := hθ.cos
    exact h
  · exact ((hy.cos.const_mul _).add_const 1).sub_const _ |>.const_mul _
  · exact hy.sin.const_mul _

theorem gMap_derivs (k : ℤ) (v : Space) :
    pd 0 (gMap k) v = (I * Real.sin (π * v 2)) • nx k (v 0) (v 1) ∧
    pd 1 (gMap k) v = (I * Real.sin (π * v 2)) • ny k (v 0) (v 1) ∧
    pd 2 (gMap k) v = (π : ℂ) • ((-Real.sin (π * v 2) : ℂ) • 1 +
      (I * Real.cos (π * v 2)) • nhat k (v 0) (v 1)) := by
  have hd : DifferentiableAt ℝ (gMap k) v := (contDiff_gMap k).differentiable (by simp) v
  obtain ⟨d1, d2, d3, d4, d5⟩ := n_derivs k (v 0) (v 1)
  refine ⟨?_, ?_, ?_⟩
  · refine pd_eq_of_line hd ?_
    have h := hasDerivAt_pauli d1.differentiableAt.hasDerivAt d2.differentiableAt.hasDerivAt
      d3.differentiableAt.hasDerivAt
    have := (h.const_smul (I * Real.sin (π * v 2))).const_add
      ((Real.cos (π * v 2) : ℂ) • (1 : Mat))
    simpa [gMap, nhat, nx, Function.update] using this
  · refine pd_eq_of_line hd ?_
    have h := hasDerivAt_pauli d4.differentiableAt.hasDerivAt d5.differentiableAt.hasDerivAt
      (hasDerivAt_const (v 1) (nvecz (v 0)))
    have := (h.const_smul (I * Real.sin (π * v 2))).const_add
      ((Real.cos (π * v 2) : ℂ) • (1 : Mat))
    simpa [gMap, nhat, ny, Function.update] using this
  · refine pd_eq_of_line hd ?_
    have hz : HasDerivAt (fun t => π * t) π (v 2) := by
      simpa using (hasDerivAt_id (v 2)).const_mul π
    have hc := (hz.cos.ofReal_comp).smul_const (1 : Mat)
    have hs := (hz.sin.ofReal_comp.const_mul I).smul_const (nhat k (v 0) (v 1))
    have := hc.add hs
    have e : (π : ℂ) • ((-Real.sin (π * v 2) : ℂ) • (1 : Mat) +
          (I * Real.cos (π * v 2)) • nhat k (v 0) (v 1)) =
        ((-Real.sin (π * v 2) * π : ℝ) : ℂ) • (1 : Mat) +
          (I * ((Real.cos (π * v 2) * π : ℝ) : ℂ)) • nhat k (v 0) (v 1) := by
      push_cast
      module
    rw [e]
    simpa [gMap, Function.update, Pi.add_def] using this

/-- The sphere area density `n · (∂ₓn × ∂ᵧn)`. -/
theorem sphere_density (k : ℤ) (x y : ℝ) :
    trace (nhat k x y * (nx k x y * ny k x y - ny k x y * nx k x y)) =
      4 * I * ((Real.sin (theta x) * deriv theta x * chi x * (2 * π * k) : ℝ) : ℂ) := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := n_derivs k x y
  rw [nhat, nx, ny, pauli_triple, d1.deriv, d2.deriv, d3.deriv, d4.deriv, d5.deriv]
  congr 1
  rw [← Complex.ofReal_zero]
  norm_cast
  unfold nvecx nvecy nvecz
  have h1 := Real.sin_sq_add_cos_sq (theta x)
  have h2 := Real.sin_sq_add_cos_sq (2 * π * k * y)
  rcases n_unit_aux x with ⟨hs, ht⟩ | ⟨hc, h | h⟩
  · rw [hs, ht]; ring
  · rw [hc, h]; ring
  · rw [hc, h]
    linear_combination (2 * π * k * Real.sin (theta x) * deriv theta x *
        (Real.sin (theta x) ^ 2 + Real.cos (theta x) ^ 2)) * h2 +
      (2 * π * k * Real.sin (theta x) * deriv theta x) * h1

/-- The winding density of `gMap k`. -/
theorem cube_gMap (k : ℤ) (v : Space) :
    cube (traceCLM 2) (val (leftLog (gMap k)) v) =
      ((12 * π ^ 2 * k * (Real.sin (theta (v 0)) * deriv theta (v 0) * chi (v 0)) *
        (2 * Real.sin (π * v 2) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨d0, d1, d2⟩ := gMap_derivs k v
  set c : ℂ := (Real.cos (π * v 2) : ℂ) with hc
  set s : ℂ := (Real.sin (π * v 2) : ℂ) with hs
  set N := nhat k (v 0) (v 1) with hN
  set P := nx k (v 0) (v 1) with hP
  set Q := ny k (v 0) (v 1) with hQ
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [hc, hs]
    exact_mod_cast Real.cos_sq_add_sin_sq (π * v 2)
  have hNN : N * N = 1 := by
    have h : (nvecx k (v 0) (v 1) : ℂ) ^ 2 + (nvecy k (v 0) (v 1) : ℂ) ^ 2 +
        (nvecz (v 0) : ℂ) ^ 2 = 1 := by exact_mod_cast n_unit k (v 0) (v 1)
    rw [hN, nhat, pauli_sq, h, one_smul]
  have hg : gMap k v = c • 1 + (I * s) • N := rfl
  have hinv : inv (gMap k) v = c • 1 - (I * s) • N := by
    have h : gMap k v * (c • (1 : Mat) - (I * s) • N) = 1 := by
      rw [hg]
      exact (inverse_pair c s hcs N hNN).2
    have h' := congrArg (inv (gMap k) v * ·) h
    have hm : inv (gMap k) v * gMap k v = 1 :=
      Ring.inverse_mul_cancel _ (isUnit_of_su (gMap_su k v))
    simp only [← mul_assoc, hm, one_mul, mul_one] at h'
    exact h'.symm
  -- anticommutation of `N` with its derivatives
  have anti : ∀ M : Mat, N * M + M * N = 0 →
      M * (c • 1 - (I * s) • N) = (c • 1 + (I * s) • N) * M := by
    intro M hM
    have h : M * N = -(N * M) := eq_neg_of_add_eq_zero_right hM
    simp only [mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h, smul_neg,
      sub_neg_eq_add]
  have hunit : ∀ t : ℝ, nvecx k t (v 1) ^ 2 + nvecy k t (v 1) ^ 2 + nvecz t ^ 2 = 1 :=
    fun t => n_unit k t (v 1)
  have hunit' : ∀ t : ℝ, nvecx k (v 0) t ^ 2 + nvecy k (v 0) t ^ 2 + nvecz (v 0) ^ 2 = 1 :=
    fun t => n_unit k (v 0) t
  obtain ⟨e1, e2, e3, e4, e5⟩ := n_derivs k (v 0) (v 1)
  have orth1 : nvecx k (v 0) (v 1) * deriv (fun t => nvecx k t (v 1)) (v 0) +
      nvecy k (v 0) (v 1) * deriv (fun t => nvecy k t (v 1)) (v 0) +
      nvecz (v 0) * deriv nvecz (v 0) = 0 := by
    have h := ((e1.differentiableAt.hasDerivAt.pow 2).add
      (e2.differentiableAt.hasDerivAt.pow 2)).add (e3.differentiableAt.hasDerivAt.pow 2)
    have h' := h.unique ((hasDerivAt_const (v 0) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hunit))
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h'
    linarith
  have orth2 : nvecx k (v 0) (v 1) * deriv (fun t => nvecx k (v 0) t) (v 1) +
      nvecy k (v 0) (v 1) * deriv (fun t => nvecy k (v 0) t) (v 1) + nvecz (v 0) * 0 = 0 := by
    have h := ((e4.differentiableAt.hasDerivAt.pow 2).add
      (e5.differentiableAt.hasDerivAt.pow 2)).add_const (nvecz (v 0) ^ 2)
    have h' := h.unique ((hasDerivAt_const (v 1) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hunit'))
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h'
    linarith
  have hNP : N * P + P * N = 0 := by
    rw [hN, hP, nhat, nx, pauli_anticomm]
    have h := congrArg (fun r : ℝ => (r : ℂ)) orth1
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero] at h
    rw [h, mul_zero, zero_smul]
  have hNQ : N * Q + Q * N = 0 := by
    rw [hN, hQ, nhat, ny, pauli_anticomm]
    have h := congrArg (fun r : ℝ => (r : ℂ)) orth2
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero] at h
    rw [h, mul_zero, zero_smul]
  have hplus := (inverse_pair c s hcs N hNN).1
  have prod : ∀ M M' : Mat, N * M + M * N = 0 →
      ((c • (1 : Mat) - (I * s) • N) * ((I * s) • M)) *
        ((c • 1 - (I * s) • N) * ((I * s) • M')) = (-(s ^ 2)) • (M * M') := by
    intro M M' hM
    have h1 : ((c • (1 : Mat) - (I * s) • N) * ((I * s) • M)) *
        ((c • 1 - (I * s) • N) * ((I * s) • M')) =
        ((I * s) * (I * s)) • ((c • 1 - (I * s) • N) *
          (M * (c • 1 - (I * s) • N)) * M') := by
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    have e : (I * s) * (I * s) = -(s ^ 2) := by
      linear_combination s ^ 2 * Complex.I_sq
    rw [h1, anti M hM, ← mul_assoc (c • (1 : Mat) - (I * s) • N), hplus, one_mul, e]
  have L0 : leftLog (gMap k) 0 v = (c • 1 - (I * s) • N) * ((I * s) • P) := by
    rw [leftLog, hinv, d0]
  have L1 : leftLog (gMap k) 1 v = (c • 1 - (I * s) • N) * ((I * s) • Q) := by
    rw [leftLog, hinv, d1]
  have L2 : leftLog (gMap k) 2 v = ((π : ℂ) * I) • N := by
    rw [leftLog, hinv, d2]
    simp only [mul_smul_comm, sub_mul, mul_add, smul_mul_assoc, one_mul, mul_one, hNN]
    have e : ((π : ℂ) * I) • N = (π : ℂ) • ((I * (c ^ 2 + s ^ 2)) • N) := by
      rw [hcs, mul_one, smul_smul]
    rw [e]
    match_scalars
    · linear_combination (-(π : ℂ) * c * s) * Complex.I_sq
    · ring
  have hcube : cube (traceCLM 2) (val (leftLog (gMap k)) v) =
      3 * traceCLM 2 (leftLog (gMap k) 2 v *
        (leftLog (gMap k) 0 v * leftLog (gMap k) 1 v -
          leftLog (gMap k) 1 v * leftLog (gMap k) 0 v)) := by
    have hτ := traceCLM_comm 2
    have h (a b d : Mat) : traceCLM 2 (a * (b * d)) = traceCLM 2 (d * (a * b)) := by
      rw [← mul_assoc, hτ]
    have h' (a b d : Mat) : traceCLM 2 (a * (b * d)) = traceCLM 2 (b * (d * a)) := by
      rw [hτ, mul_assoc]
    simp only [cube, pair, wedge, val, mul_sub, map_sub]
    rw [h (leftLog (gMap k) 0 v) (leftLog (gMap k) 1 v) (leftLog (gMap k) 2 v),
      h' (leftLog (gMap k) 0 v) (leftLog (gMap k) 2 v) (leftLog (gMap k) 1 v),
      h' (leftLog (gMap k) 1 v) (leftLog (gMap k) 2 v) (leftLog (gMap k) 0 v),
      h (leftLog (gMap k) 1 v) (leftLog (gMap k) 0 v) (leftLog (gMap k) 2 v)]
    ring
  rw [hcube, L0, L1, L2, prod P Q hNP, prod Q P hNQ, ← smul_sub, smul_mul_smul_comm, map_smul,
    traceCLM_apply, hN, hP, hQ, sphere_density, hs]
  push_cast
  simp only [smul_eq_mul]
  linear_combination (-(24 : ℂ) * (π : ℂ) ^ 2 * (k : ℂ) * Complex.sin (theta (v 0) : ℂ) *
    ((deriv theta (v 0) : ℝ) : ℂ) * (chi (v 0) : ℂ) * Complex.sin (π * v 2) ^ 2) * Complex.I_sq

theorem integral_theta :
    ∫ x in (0:ℝ)..1, Real.sin (theta x) * deriv theta x * chi x = 2 := by
  have hdθ : Continuous (deriv theta) := contDiff_theta.continuous_deriv (by simp)
  have hc : Continuous fun x => Real.sin (theta x) * deriv theta x * chi x :=
    ((Real.continuous_sin.comp differentiable_theta.continuous).mul hdθ).mul
      differentiable_chi.continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have key : ∀ x : ℝ, Real.sin (theta x) = 0 ∨
      (0 ≤ Real.sin (2 * π * x) → chi x = 1) ∧ (Real.sin (2 * π * x) ≤ 0 → chi x = 0) := by
    intro x
    by_cases h : 1 / 2 ≤ |Real.cos (2 * π * x)|
    · left
      rcases le_abs.mp h with h | h
      · rw [theta, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, Real.sin_zero]
      · rw [theta, Real.smoothTransition.one_of_one_le (by linarith), mul_one, Real.sin_pi]
    · right
      have h' := abs_lt.mp (not_le.mp h)
      have hsq := Real.sin_sq_add_cos_sq (2 * π * x)
      constructor
      · intro hs
        exact Real.smoothTransition.one_of_one_le (by nlinarith [h'.1, h'.2])
      · intro hs
        exact Real.smoothTransition.zero_of_nonpos (by nlinarith [h'.1, h'.2])
  have h1 : ∫ x in (0:ℝ)..1 / 2, Real.sin (theta x) * deriv theta x * chi x =
      ∫ x in (0:ℝ)..1 / 2, Real.sin (theta x) * deriv theta x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rcases key x with h | ⟨h, _⟩
    · simp [h]
    · have hs : 0 ≤ Real.sin (2 * π * x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by have := hx.1; positivity)
          (by nlinarith [hx.2, Real.pi_pos])
      simp [h hs]
  have h2 : ∫ x in (1 / 2 : ℝ)..1, Real.sin (theta x) * deriv theta x * chi x = 0 := by
    have : ∫ x in (1 / 2 : ℝ)..1, Real.sin (theta x) * deriv theta x * chi x =
        ∫ _ in (1 / 2 : ℝ)..1, (0:ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hx
      rcases key x with h | ⟨_, h⟩
      · simp [h]
      · have hs : Real.sin (2 * π * x) ≤ 0 := by
          have : 0 ≤ Real.sin (2 * π * x - π) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hx.1, Real.pi_pos])
              (by nlinarith [hx.2, Real.pi_pos])
          rw [Real.sin_sub_pi] at this
          linarith
        simp [h hs]
    rw [this, intervalIntegral.integral_zero]
  have h3 : ∫ x in (0:ℝ)..1 / 2, Real.sin (theta x) * deriv theta x =
      -Real.cos (theta (1 / 2)) - -Real.cos (theta 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -Real.cos (theta x))
      (fun x _ => ?_) (((Real.continuous_sin.comp differentiable_theta.continuous).mul
        hdθ).intervalIntegrable _ _)
    have := (differentiable_theta x).hasDerivAt.cos.fun_neg
    simpa using this
  have t0 : theta 0 = 0 := by
    rw [theta, mul_zero, Real.cos_zero, Real.smoothTransition.zero_of_nonpos (by norm_num),
      mul_zero]
  have t1 : theta (1 / 2) = π := by
    have h : 2 * π * (1 / 2) = π := by ring
    rw [theta, h, Real.cos_pi, Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  rw [h1, h2, h3, t0, t1, Real.cos_pi, Real.cos_zero]
  norm_num

theorem integral_sin_pi_sq : ∫ z in (0:ℝ)..1, 2 * Real.sin (π * z) ^ 2 = 1 := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun t => Real.sin t ^ 2) Real.pi_ne_zero,
    mul_zero, mul_one, integral_sin_sq]
  simp
  field_simp

theorem integral_cube_gMap (k : ℤ) :
    ∫ v in Set.Icc (0 : Space) 1, cube (traceCLM 2) (val (leftLog (gMap k)) v) =
      24 * (π : ℂ) ^ 2 * k := by
  let f : Fin 3 → ℝ → ℝ :=
    ![fun x => Real.sin (theta x) * deriv theta x * chi x, fun _ => 1,
      fun z => 2 * Real.sin (π * z) ^ 2]
  have h : ∀ v : Space, cube (traceCLM 2) (val (leftLog (gMap k)) v) =
      ((12 * π ^ 2 * k * ∏ i, f i (v i) : ℝ) : ℂ) := by
    intro v
    rw [cube_gMap, Fin.prod_univ_three]
    simp [f]
    ring
  have hbox : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0:ℝ) 1 := by
    rw [Set.pi_univ_Icc]
    rfl
  have hint : ∫ v in Set.Icc (0 : Space) 1, ∏ i, f i (v i) = 2 := by
    rw [hbox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
      Fin.prod_univ_three]
    have e (g : ℝ → ℝ) : ∫ x in Set.Icc (0:ℝ) 1, g x = ∫ x in (0:ℝ)..1, g x := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    simp only [e, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, integral_theta, integral_sin_pi_sq]
    simp
  simp only [h]
  rw [integral_complex_ofReal, integral_const_mul, hint]
  push_cast
  ring

/-! ### The winding number and the Chern-Simons shift -/

/-- The boundary term in `U_k = g h` vanishes on the unit cube. -/
theorem integral_boundary_Uk (k : ℤ) :
    ∫ v in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) (leftLog (gMap k)) (rightLog hMap)) v = 0 := by
  have hg : ContDiff ℝ 2 (gMap k) := (contDiff_gMap k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hh : ContDiff ℝ 2 hMap := contDiff_hMap.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have ug : ∀ v, IsUnit (gMap k v) := fun v => isUnit_of_su (gMap_su k v)
  have uh : ∀ v, IsUnit (hMap v) := fun v => isUnit_of_su (hMap_su v)
  refine integral_divergence_zero
    (contDiff_flux _ (contDiff_leftLog hg ug) (contDiff_rightLog hh uh)) 0 1 zero_le_one
    fun i y => ?_
  simp only [Pi.one_apply, Pi.zero_apply]
  rw [insertNth_one]
  set w : Space := i.insertNth 0 y
  have hz (j : Fin 3) (hj : j ≠ 2) (v : Space) : rightLog hMap j v = 0 := by
    have h : pd j hMap v = 0 := by
      refine pd_eq_of_line (contDiff_hMap.differentiable (by simp) v) ?_
      have e : (fun t => hMap (Function.update v j t)) = fun _ => hMap v := by
        funext t
        simp [hMap, Function.update_of_ne (Ne.symm hj)]
      rw [e]
      exact hasDerivAt_const _ _
    rw [rightLog, h, zero_mul]
  have hg' (j : Fin 3) (hj : j ≠ 2) (l : Fin 3) :
      leftLog (gMap k) l (w + Pi.single j 1) = leftLog (gMap k) l w := by
    have p : gMap k (w + Pi.single j 1) = gMap k w := by
      fin_cases j
      exacts [(periodic_gMap_xy k w).1, (periodic_gMap_xy k w).2, absurd rfl hj]
    have q : pd l (gMap k) (w + Pi.single j 1) = pd l (gMap k) w := by
      have h : (fun x => gMap k (x + Pi.single j 1)) = gMap k := by
        funext x
        fin_cases j
        exacts [(periodic_gMap_xy k x).1, (periodic_gMap_xy k x).2, absurd rfl hj]
      simp only [pd]
      rw [← fderiv_comp_add_right, h]
    simp only [leftLog, inv, p, q]
  fin_cases i
  · simp [flux, wedge, val, hz 0 (by decide), hz 1 (by decide), hg' 0 (by decide)]
    have e : rightLog hMap 2 (w + Pi.single 0 1) = rightLog hMap 2 w := by
      have p : ∀ x, hMap (x + Pi.single 0 1) = hMap x := fun x => by simp [hMap]
      have q := periodic_pd (F := fun x : Space => hMap x)
      have r : pd 2 hMap (w + Pi.single 0 1) = pd 2 hMap w := by
        simp only [pd]
        rw [← fderiv_comp_add_right, funext p]
      simp only [rightLog, inv, p, r]
    rw [e]
  · simp [flux, wedge, val, hz 0 (by decide), hz 1 (by decide), hg' 1 (by decide)]
    have e : rightLog hMap 2 (w + Pi.single 1 1) = rightLog hMap 2 w := by
      have p : ∀ x, hMap (x + Pi.single 1 1) = hMap x := fun x => by simp [hMap]
      have r : pd 2 hMap (w + Pi.single 1 1) = pd 2 hMap w := by
        simp only [pd]
        rw [← fderiv_comp_add_right, funext p]
      simp only [rightLog, inv, p, r]
    rw [e]
  · simp [flux, wedge, val, hz 0 (by decide), hz 1 (by decide)]

theorem cube_hMap (v : Space) : cube (traceCLM 2) (val (leftLog hMap) v) = 0 := by
  have hz (j : Fin 3) (hj : j ≠ 2) : leftLog hMap j v = 0 := by
    have h : pd j hMap v = 0 := by
      refine pd_eq_of_line (contDiff_hMap.differentiable (by simp) v) ?_
      have e : (fun t => hMap (Function.update v j t)) = fun _ => hMap v := by
        funext t
        simp [hMap, Function.update_of_ne (Ne.symm hj)]
      rw [e]
      exact hasDerivAt_const _ _
    rw [leftLog, h, mul_zero]
  simp only [cube, pair, wedge, val, hz 0 (by decide), hz 1 (by decide), zero_mul, mul_zero,
    sub_zero, map_zero, add_zero]

/-- **The winding integral of `U_k` over the unit cube equals `k`.** -/
theorem winding_Uk (k : ℤ) : winding (traceCLM 2) (Uk k) 0 1 = k := by
  have hg : ContDiff ℝ 2 (gMap k) := (contDiff_gMap k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hh : ContDiff ℝ 2 hMap := contDiff_hMap.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have ug : ∀ v, IsUnit (gMap k v) := fun v => isUnit_of_su (gMap_su k v)
  have uh : ∀ v, IsUnit (hMap v) := fun v => isUnit_of_su (hMap_su v)
  change winding (traceCLM 2) (fun v => gMap k v * hMap v) 0 1 = k
  rw [winding_mul_boundary _ (traceCLM_comm 2) hg hh ug uh, integral_boundary_Uk, zero_div,
    sub_zero]
  simp only [winding, cube_hMap, integral_zero, zero_div, add_zero]
  rw [integral_cube_gMap]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- **`W[A'] - W[A] = k`** for periodic C¹ potentials and `A' = U_k⁻¹AU_k + i U_k⁻¹dU_k`. -/
theorem csFunctional_shift_Uk (k : ℤ) {A : Fin 3 → Space → Mat}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (pA : ∀ i, Periodic3 (A i)) :
    csFunctional (traceCLM 2) (gauge I (Uk k) A) 0 1 - csFunctional (traceCLM 2) A 0 1 = k := by
  rw [csFunctional_gauge_periodic _ (traceCLM_comm 2)
    ((contDiff_Uk k).of_le (by exact WithTop.coe_le_coe.mpr le_top))
    (fun v => isUnit_of_su (Uk_su k v)) (periodic_Uk k) hA pA, winding_Uk]

end

/-! ## Provenance -/

def cs_gauge_consistent_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_152.cs_gauge_consistent"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 256
    lineEnd := 259
  }
  signedBy := ⟨"Jorge-Alda", "claude-sonnet-5-6", .medium⟩

def cs_mixedGauge_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_152.cs_mixedGauge"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 256
    lineEnd := 259
  }
  signedBy := ⟨"Jorge-Alda", "claude-sonnet-5-6", .medium⟩

def cs_gauge_wrong_sign_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_152.cs_gauge_wrong_sign"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 256
    lineEnd := 259
  }
  signedBy := ⟨"Jorge-Alda", "claude-sonnet-5-6", .medium⟩

def winding_mul_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_152.winding_mul"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 260
    lineEnd := 260
  }
  signedBy := ⟨"Jorge-Alda", "claude-sonnet-5-6", .medium⟩

def winding_Uk_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_152.winding_Uk"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 260
    lineEnd := 260
  }
  signedBy := ⟨"Jorge-Alda", "claude-sonnet-5-6", .medium⟩

def csFunctional_shift_Uk_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_152.csFunctional_shift_Uk"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 260
    lineEnd := 260
  }
  signedBy := ⟨"Jorge-Alda", "claude-sonnet-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_152
