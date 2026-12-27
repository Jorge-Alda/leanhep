/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_169
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# First variation of the Chern–Simons functional on a cube

We use the orientation dx ∧ dy ∧ dz and the cyclic trace convention of T001-152.
For a C¹ matrix potential A and a C¹ direction a, the variation of the Chern–Simons
functional contains the bulk pairing of a with F = dA − i A ∧ A and the surface
integral of −tr(A ∧ a). Opposite faces cancel for periodic data. The surface
term also vanishes when the variation holds the boundary values fixed.

With trace metric δ/2, the commutator convention fixes the sign of the cubic
term in real components. For generators with [T_b,T_c] = −i Σ_a f^{abc} T_a,
we obtain the component functional of CPlimits.tex L2277–2279. For periodic data
or a variation that vanishes on the faces, its derivative pairs the variation
with gB/(8π²), where gB denotes the curl minus one half of
the colour cross product. Here a is the free colour index and b,c are summed.
The relation is stated for the product gB and involves no division by g.

We then evaluate the variation in a gauge direction and conjugate the momentum
and its ordered square on cylinder functionals. We use a finite family of real
configuration lines. The winding calculation uses the explicit periodic SU(2)
transformations of T001-152 in the convention U⁻¹ A U + i U⁻¹ dU.

Source coordinates are Ai:2024vfa#DEF-05 (torus.tex L246–249), #EQ-08
(L314–321), #EQ-10 (L379–386), #EQ-12 (L484–492), #EQ-14 (L571–574), and
Ai:2020ptm#DEF-06 (CPlimits.tex L2273–2279).
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_173

noncomputable section MatrixVariation

open T001_152 MeasureTheory
open Complex (I)
open scoped Real ContDiff Matrix.Norms.Operator


section FirstVariation

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- Curvature components in the order yz, zx, xy for the Hermitian potential. -/
def magneticForm (A : Fin 3 → Space → R) (x : Space) : Form R :=
  curl A x - I • wedge (val A x) (val A x)

omit [NormedAlgebra ℂ R] in
theorem continuous_val_form {A : Fin 3 → Space → R} (hA : ∀ i, Continuous (A i)) :
    Continuous (val A) :=
  (hA 0).prodMk ((hA 1).prodMk (hA 2))

theorem continuous_curl_form {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) :
    Continuous (curl A) := by
  have hd (i j : Fin 3) : Continuous (pd i (A j)) :=
    ((hA j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((hd 1 2).sub (hd 2 1)).prodMk
    (((hd 2 0).sub (hd 0 2)).prodMk ((hd 0 1).sub (hd 1 0)))

omit [NormedAlgebra ℂ R] in
theorem continuous_wedge_form {P Q : Space → Form R} (hP : Continuous P)
    (hQ : Continuous Q) : Continuous fun x => wedge (P x) (Q x) := by
  unfold wedge
  fun_prop

theorem continuous_pair_form (τ : R →L[ℂ] ℂ) {P Q : Space → Form R}
    (hP : Continuous P) (hQ : Continuous Q) : Continuous fun x => pair τ (P x) (Q x) := by
  unfold pair
  fun_prop

/-- The oriented sum of the six face integrals, with the upper face positive. -/
def cubeFlux (F : Space → Fin 3 → ℂ) : ℂ :=
  T001_169.outwardFlux (fun i x => F x i)

theorem integral_divergence_cube {F : Space → Fin 3 → ℂ} (hF : ContDiff ℝ 1 F) :
    (∫ x in Set.Icc (0 : Space) 1, divergence F x) = cubeFlux F := by
  have he : divergence F = fun x => ∑ i, fderiv ℝ F x (Pi.single i 1) i := by
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    change fderiv ℝ (fun y => F y i) x (Pi.single i 1) = _
    rw [fderiv_apply (hF.differentiable one_ne_zero x)]
    rfl
  have hi := (continuous_divergence hF).integrableOn_Icc (a := 0) (b := 1) (μ := volume)
  rw [he] at hi ⊢
  exact integral_divergence_of_hasFDerivAt_off_countable (0 : Space) 1 zero_le_one F
    (fderiv ℝ F) ∅ Set.countable_empty hF.continuous.continuousOn
    (fun x _ => (hF.differentiable one_ne_zero x).hasFDerivAt) hi

/-- A fixed-boundary direction vanishes on all six closed faces. -/
def FixedCubeFaces (a : Fin 3 → Space → R) : Prop :=
  ∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ Set.Icc 0 1 → ∀ j,
    a j (i.insertNth 0 y) = 0 ∧ a j (i.insertNth 1 y) = 0

theorem cubeFlux_fixed (τ : R →L[ℂ] ℂ) (A : Fin 3 → Space → R)
    {a : Fin 3 → Space → R} (ha : FixedCubeFaces a) : cubeFlux (flux τ A a) = 0 := by
  unfold cubeFlux T001_169.outwardFlux
  refine Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr ?_
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  have h₀ (j : Fin 3) := (ha i y hy j).1
  have h₁ (j : Fin 3) := (ha i y hy j).2
  simp [flux, wedge, val, h₀, h₁]

variable [CompleteSpace R]

theorem cs_line_polynomial (τ : R →L[ℂ] ℂ) (hτ : ∀ p q : R, τ (p * q) = τ (q * p))
    {A a : Fin 3 → Space → R} {x : Space} (hA : ∀ i, DifferentiableAt ℝ (A i) x)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (t : ℂ) :
    cs τ (val (fun i y => A i y + t • a i y) x) (curl (fun i y => A i y + t • a i y) x) =
      cs τ (val A x) (curl A x) +
        t * (2 * pair τ (val a x) (magneticForm A x) - divergence (flux τ A a) x) +
        t ^ 2 * (pair τ (val a x) (curl a x) - 2 * I * pair τ (val A x) (wedge (val a x) (val a x))) +
        t ^ 3 * (-(2 * I / 3) * cube τ (val a x)) := by
  have hv : val (fun i y => A i y + t • a i y) x = val A x + t • val a x := rfl
  rw [hv, curl_add_smul t hA ha, divergence_flux τ hτ hA ha]
  simp only [cs, magneticForm, cube_add_smul τ _ _ t hτ, pair_add_left, pair_add_right,
    pair_smul_left, pair_smul_right, pair_sub_right]
  ring

/-- First variation of the cube functional, including the oriented surface term. -/
theorem csFunctional_hasDerivAt_boundary (τ : R →L[ℂ] ℂ)
    (hτ : ∀ p q : R, τ (p * q) = τ (q * p)) {A a : Fin 3 → Space → R}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (ha : ∀ i, ContDiff ℝ 1 (a i)) :
    HasDerivAt (fun t : ℝ => csFunctional τ (fun i x => A i x + (t : ℂ) • a i x) 0 1)
      ((2 * (∫ x in Set.Icc (0 : Space) 1, pair τ (val a x) (magneticForm A x)) -
        cubeFlux (flux τ A a)) / (8 * (π : ℂ) ^ 2)) 0 := by
  let S := Set.Icc (0 : Space) 1
  let f₀ := fun x => cs τ (val A x) (curl A x)
  let b := fun x => pair τ (val a x) (magneticForm A x)
  let d := divergence (flux τ A a)
  let f₁ := fun x => 2 * b x - d x
  let f₂ := fun x => pair τ (val a x) (curl a x) -
    2 * I * pair τ (val A x) (wedge (val a x) (val a x))
  let f₃ := fun x => -(2 * I / 3) * cube τ (val a x)
  have vA := continuous_val_form fun i => (hA i).continuous
  have va := continuous_val_form fun i => (ha i).continuous
  have h₀ : IntegrableOn f₀ S := (continuous_cs τ hA).integrableOn_Icc
  have hb : IntegrableOn b S :=
    (continuous_pair_form τ va ((continuous_curl_form hA).sub
      ((continuous_wedge_form vA vA).const_smul I))).integrableOn_Icc
  have hd : IntegrableOn d S := (continuous_divergence (contDiff_flux τ hA ha)).integrableOn_Icc
  have h₁ : IntegrableOn f₁ S := (hb.const_mul 2).sub hd
  have h₂ : IntegrableOn f₂ S := ((continuous_pair_form τ va (continuous_curl_form ha)).sub
    (continuous_const.mul (continuous_pair_form τ vA (continuous_wedge_form va va)))).integrableOn_Icc
  have h₃ : IntegrableOn f₃ S :=
    (continuous_const.mul (continuous_cube τ fun i => (ha i).continuous)).integrableOn_Icc
  have hline (t : ℝ) : csFunctional τ (fun i x => A i x + (t : ℂ) • a i x) 0 1 =
      ((∫ x in S, f₀ x) + (t : ℂ) * (∫ x in S, f₁ x) + (t : ℂ) ^ 2 * (∫ x in S, f₂ x) +
       (t : ℂ) ^ 3 * (∫ x in S, f₃ x)) / (8 * (π : ℂ) ^ 2) := by
    unfold csFunctional
    simp only [cs_line_polynomial τ hτ (fun i => (hA i).differentiable one_ne_zero _)
      (fun i => (ha i).differentiable one_ne_zero _)]
    change (∫ x in S, f₀ x + (t : ℂ) * f₁ x + (t : ℂ) ^ 2 * f₂ x + (t : ℂ) ^ 3 * f₃ x) / _ = _
    have hi₁ := h₁.const_mul (t : ℂ)
    have hi₂ := h₂.const_mul ((t : ℂ) ^ 2)
    have hi₃ := h₃.const_mul ((t : ℂ) ^ 3)
    have h₀₁ : IntegrableOn (fun x => f₀ x + (t : ℂ) * f₁ x) S := h₀.add hi₁
    have h₀₁₂ : IntegrableOn (fun x => f₀ x + (t : ℂ) * f₁ x + (t : ℂ) ^ 2 * f₂ x) S :=
      h₀₁.add hi₂
    rw [integral_add h₀₁₂ hi₃, integral_add h₀₁ hi₂, integral_add h₀ hi₁]
    simp only [integral_const_mul]
  have hreal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hlin : (∫ x in S, f₁ x) = 2 * (∫ x in S, b x) - cubeFlux (flux τ A a) := by
    change (∫ x in S, 2 * b x - d x) = _
    rw [integral_sub (hb.const_mul 2) hd, integral_const_mul, integral_divergence_cube (contDiff_flux τ hA ha)]
  simp_rw [hline]
  have hp := ((((hasDerivAt_const (0 : ℝ) (∫ x in S, f₀ x)).add
    (hreal.mul_const (∫ x in S, f₁ x))).add
      ((hreal.pow 2).mul_const (∫ x in S, f₂ x))).add
      ((hreal.pow 3).mul_const (∫ x in S, f₃ x))).div_const (8 * (π : ℂ) ^ 2)
  simpa [hlin, S, b] using hp

/-- Periodic fields give pairwise cancellation of opposite faces. -/
theorem csFunctional_hasDerivAt_periodic (τ : R →L[ℂ] ℂ)
    (hτ : ∀ p q : R, τ (p * q) = τ (q * p)) {A a : Fin 3 → Space → R}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (ha : ∀ i, ContDiff ℝ 1 (a i))
    (pA : ∀ i, Periodic3 (A i)) (pa : ∀ i, Periodic3 (a i)) :
    HasDerivAt (fun t : ℝ => csFunctional τ (fun i x => A i x + (t : ℂ) • a i x) 0 1)
      ((∫ x in Set.Icc (0 : Space) 1, pair τ (val a x) (magneticForm A x)) /
        (4 * (π : ℂ) ^ 2)) 0 := by
  have h := csFunctional_hasDerivAt_boundary τ hτ hA ha
  rw [← integral_divergence_cube (contDiff_flux τ hA ha),
    integral_divergence_flux_periodic τ hA ha pA pa, sub_zero] at h
  convert h using 1
  ring

/-- The same bulk derivative holds for directions vanishing on the boundary. -/
theorem csFunctional_hasDerivAt_fixed (τ : R →L[ℂ] ℂ)
    (hτ : ∀ p q : R, τ (p * q) = τ (q * p)) {A a : Fin 3 → Space → R}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (ha : ∀ i, ContDiff ℝ 1 (a i))
    (hfix : FixedCubeFaces a) :
    HasDerivAt (fun t : ℝ => csFunctional τ (fun i x => A i x + (t : ℂ) • a i x) 0 1)
      ((∫ x in Set.Icc (0 : Space) 1, pair τ (val a x) (magneticForm A x)) /
        (4 * (π : ℂ) ^ 2)) 0 := by
  have h := csFunctional_hasDerivAt_boundary τ hτ hA ha
  rw [cubeFlux_fixed τ A hfix, sub_zero] at h
  convert h using 1
  ring

end FirstVariation
end MatrixVariation

noncomputable section RealComponents

open T001_152 Complex Matrix MeasureTheory
open scoped Matrix.Norms.Operator Real


/-! ### Real colour components and the commutator convention

For real coefficients in generators with trace metric δ/2, let the sign in
`[T_b,T_c] = i s f^{abc} T_a` be explicit. The Chern–Simons density in
`torus.tex` L248 then has cubic coefficient `s/6` after the spatial and
colour antisymmetrizations. The component expression in `CPlimits.tex` L2278
uses `s = -1` when the two sets of spatial coefficients are identified. -/

abbrev Color (n : ℕ) := Fin n → ℝ
abbrev ColorVec (n : ℕ) := Fin 3 → Color n

variable {n : ℕ}

def colorDot (u v : Color n) : ℝ := ∑ a, u a * v a

def colorProduct (f : Fin n → Fin n → Fin n → ℝ) (u v : Color n) : Color n :=
  fun a => ∑ b, ∑ c, f a b c * u b * v c

/-- The order of the three components is yz, zx, xy. Each difference gives
the two nonzero Levi-Civita terms for its fixed spatial index. -/
def colorCross (f : Fin n → Fin n → Fin n → ℝ) (A : ColorVec n) : ColorVec n :=
  ![colorProduct f (A 1) (A 2) - colorProduct f (A 2) (A 1),
    colorProduct f (A 2) (A 0) - colorProduct f (A 0) (A 2),
    colorProduct f (A 0) (A 1) - colorProduct f (A 1) (A 0)]

def componentPair (A D : ColorVec n) : ℝ := ∑ i, colorDot (A i) (D i)

/-- The density before multiplication by 1/(8π²). -/
def componentDensity (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (A D : ColorVec n) : ℝ :=
  componentPair A D / 2 + s / 6 * componentPair A (colorCross f A)

/-- For s = −1 this is the component expression for g B, with its free
colour index on the left of f and its two contracted indices on the right. -/
def componentMagnetic (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (A D : ColorVec n) : ColorVec n :=
  fun i a => D i a + s / 2 * colorCross f A i a

theorem colorProduct_swap {f : Fin n → Fin n → Fin n → ℝ}
    (hf : ∀ a b c, f a b c = -f a c b) (u v : Color n) (a : Fin n) :
    colorProduct f v u a = -colorProduct f u v a := by
  unfold colorProduct
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
    rw [hf a c b]
    ring

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- Expansion of real components in a family of complex algebra generators. -/
def colorLift (T : Fin n → R) (u : Color n) : R := ∑ a, (u a : ℂ) • T a

def liftColorVec (T : Fin n → R) (A : ColorVec n) : Form R :=
  (colorLift T (A 0), colorLift T (A 1), colorLift T (A 2))

/-- The trace metric on generators fixes the factor 1/2 for arbitrary
component vectors. -/
theorem trace_colorLift_mul (τ : R →L[ℂ] ℂ) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (u v : Color n) : τ (colorLift T u * colorLift T v) = (colorDot u v : ℂ) / 2 := by
  classical
  simp only [colorLift, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum,
    map_smul, smul_eq_mul, hT, colorDot, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [mul_ite, mul_zero]
  simp [div_eq_mul_inv, Finset.sum_mul]

theorem trace_generator_bracket (τ : R →L[ℂ] ℂ) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ)
    (hbr : ∀ b c, T b * T c - T c * T b = (I * (s : ℂ)) • colorLift T (fun a => f a b c))
    (a b c : Fin n) : τ (T a * (T b * T c - T c * T b)) = I * s / 2 * f a b c := by
  classical
  rw [hbr]
  simp only [mul_smul_comm, colorLift, Finset.mul_sum, map_smul, map_sum,
    smul_eq_mul, hT, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

theorem trace_colorLift_bracket (τ : R →L[ℂ] ℂ) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ)
    (hbr : ∀ b c, T b * T c - T c * T b = (I * (s : ℂ)) • colorLift T (fun a => f a b c))
    (u v w : Color n) :
    τ (colorLift T u * (colorLift T v * colorLift T w - colorLift T w * colorLift T v)) =
      I * s / 2 * (colorDot u (colorProduct f v w) : ℝ) := by
  classical
  have expand (v w : Color n) : colorLift T v * colorLift T w =
      ∑ b, ∑ c, ((v b : ℂ) * w c) • (T b * T c) := by
    unfold colorLift
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm]
  have swap : colorLift T w * colorLift T v =
      ∑ b, ∑ c, ((v b : ℂ) * w c) • (T c * T b) := by
    rw [expand, Finset.sum_comm]
    simp only [mul_comm (w _ : ℂ)]
  have comm : colorLift T v * colorLift T w - colorLift T w * colorLift T v =
      ∑ b, ∑ c, ((v b : ℂ) * w c) • (T b * T c - T c * T b) := by
    rw [swap, expand]
    simp only [smul_sub, Finset.sum_sub_distrib]
  rw [comm, colorLift, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, trace_generator_bracket τ T hT s f hbr, colorDot, colorProduct,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

theorem colorDot_cross_component {f : Fin n → Fin n → Fin n → ℝ}
    (hf : ∀ a b c, f a b c = -f a c b) (u v w : Color n) :
    colorDot u (colorProduct f v w - colorProduct f w v) = 2 * colorDot u (colorProduct f v w) := by
  simp only [colorDot, Pi.sub_apply, colorProduct_swap hf w v, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem pair_color_components (τ : R →L[ℂ] ℂ) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (A D : ColorVec n) :
    pair τ (liftColorVec T A) (liftColorVec T D) = (componentPair A D : ℂ) / 2 := by
  simp only [pair, liftColorVec, trace_colorLift_mul τ T hT, componentPair, Fin.sum_univ_three,
    Complex.ofReal_add]
  ring

theorem pair_color_commutator (τ : R →L[ℂ] ℂ) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (hf : ∀ a b c, f a b c = -f a c b)
    (hbr : ∀ b c, T b * T c - T c * T b = (I * (s : ℂ)) • colorLift T (fun a => f a b c))
    (V A : ColorVec n) :
    pair τ (liftColorVec T V) (wedge (liftColorVec T A) (liftColorVec T A)) =
      I * s / 4 * (componentPair V (colorCross f A) : ℝ) := by
  simp only [pair, liftColorVec, wedge, trace_colorLift_bracket τ T hT s f hbr,
    componentPair, Fin.sum_univ_three, colorCross, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, colorDot_cross_component hf,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Comparison of the traced density with the real polynomial, including the
sign of the generator commutator. -/
theorem cs_color_components (τ : R →L[ℂ] ℂ) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (hf : ∀ a b c, f a b c = -f a c b)
    (hbr : ∀ b c, T b * T c - T c * T b = (I * (s : ℂ)) • colorLift T (fun a => f a b c))
    (A D : ColorVec n) :
    cs τ (liftColorVec T A) (liftColorVec T D) = (componentDensity s f A D : ℝ) := by
  simp only [cs, cube, pair_color_components τ T hT, pair_color_commutator τ T hT s f hf hbr,
    componentDensity, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  linear_combination (-s * (componentPair A (colorCross f A) : ℂ) / 6) * Complex.I_sq

theorem componentPair_magnetic (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ)
    (V A D : ColorVec n) :
    componentPair V (componentMagnetic s f A D) =
      componentPair V D + s / 2 * componentPair V (colorCross f A) := by
  simp only [componentPair, componentMagnetic, colorDot, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring

/-- The factor 2 in the matrix first variation cancels the trace metric δ/2. -/
theorem curvature_color_components (τ : R →L[ℂ] ℂ) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (hf : ∀ a b c, f a b c = -f a c b)
    (hbr : ∀ b c, T b * T c - T c * T b = (I * (s : ℂ)) • colorLift T (fun a => f a b c))
    (V A D : ColorVec n) :
    pair τ (liftColorVec T V) (liftColorVec T D - I • wedge (liftColorVec T A) (liftColorVec T A)) =
      (componentPair V (componentMagnetic s f A D) : ℂ) / 2 := by
  simp only [pair_sub_right, pair_smul_right, pair_color_components τ T hT,
    pair_color_commutator τ T hT s f hf hbr, componentPair_magnetic, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination (-s * (componentPair V (colorCross f A) : ℂ) / 4) * Complex.I_sq

abbrev ColorField (n : ℕ) := Fin 3 → Space → Color n

def componentValues (A : ColorField n) (x : Space) : ColorVec n := fun i => A i x

/-- The oriented spatial curl applied to the coefficient functions. -/
def componentCurl (A : ColorField n) (x : Space) : ColorVec n :=
  ![(curl A x).1, (curl A x).2.1, (curl A x).2.2]

def colorLiftMap (T : Fin n → R) : Color n →L[ℝ] R :=
  ∑ a, (ContinuousLinearMap.proj a : Color n →L[ℝ] ℝ).smulRight (T a)

theorem colorLiftMap_apply (T : Fin n → R) (u : Color n) :
    colorLiftMap T u = colorLift T u := by
  simp only [colorLiftMap, colorLift, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  exact Finset.sum_congr rfl fun a _ => (IsScalarTower.algebraMap_smul ℂ (u a) (T a)).symm

def liftColorField (T : Fin n → R) (A : ColorField n) (i : Fin 3) (x : Space) : R :=
  colorLift T (A i x)

theorem contDiff_liftColorField (T : Fin n → R) {A : ColorField n} {i : Fin 3}
    (h : ContDiff ℝ 1 (A i)) : ContDiff ℝ 1 (liftColorField T A i) := by
  rw [show liftColorField T A i = colorLiftMap T ∘ A i from
    funext fun _ => (colorLiftMap_apply _ _).symm]
  exact (colorLiftMap T).contDiff.comp h

theorem curl_liftColorField (T : Fin n → R) {A : ColorField n} {x : Space}
    (h : ∀ i, DifferentiableAt ℝ (A i) x) :
    curl (liftColorField T A) x = liftColorVec T (componentCurl A x) := by
  have hp (i j : Fin 3) : pd i (liftColorField T A j) x = colorLiftMap T (pd i (A j) x) := by
    have d := (colorLiftMap T).hasFDerivAt.comp x (h j).hasFDerivAt
    have eqj : liftColorField T A j = colorLiftMap T ∘ A j :=
      funext fun _ => (colorLiftMap_apply _ _).symm
    rw [eqj, pd, d.fderiv]
    rfl
  simp only [curl, hp, liftColorVec, componentCurl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ← colorLiftMap_apply, map_sub]

def componentFunctional (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (A : ColorField n) : ℝ :=
  (∫ x in Set.Icc (0 : Space) 1, componentDensity s f (componentValues A x) (componentCurl A x)) /
    (8 * π ^ 2)

theorem csFunctional_color_components (τ : R →L[ℂ] ℂ) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (hf : ∀ a b c, f a b c = -f a c b)
    (hbr : ∀ b c, T b * T c - T c * T b = (I * (s : ℂ)) • colorLift T (fun a => f a b c))
    {A : ColorField n} (hA : ∀ i, Differentiable ℝ (A i)) :
    csFunctional τ (liftColorField T A) 0 1 = (componentFunctional s f A : ℂ) := by
  have e (x : Space) : cs τ (val (liftColorField T A) x) (curl (liftColorField T A) x) =
      (componentDensity s f (componentValues A x) (componentCurl A x) : ℂ) := by
    rw [curl_liftColorField T (fun i => hA i x)]
    exact cs_color_components τ T hT s f hf hbr (componentValues A x) (componentCurl A x)
  simp only [csFunctional, e, integral_complex_ofReal, componentFunctional, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]

/-- The component first variation on the cube, for either periodic data or a
direction vanishing on its six closed faces. For s = −1 the field paired
with the direction in the numerator is g B. The argument applies to
matrices with τ = traceCLM and a trace-normalized generator family. -/
theorem componentFunctional_hasDerivAt [CompleteSpace R] (τ : R →L[ℂ] ℂ)
    (hτ : ∀ p q : R, τ (p * q) = τ (q * p)) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (s : ℝ) (f : Fin n → Fin n → Fin n → ℝ) (hf : ∀ a b c, f a b c = -f a c b)
    (hbr : ∀ b c, T b * T c - T c * T b = (I * (s : ℂ)) • colorLift T (fun a => f a b c))
    {A a : ColorField n} (hA : ∀ i, ContDiff ℝ 1 (A i)) (ha : ∀ i, ContDiff ℝ 1 (a i))
    (hfaces : ((∀ i, Periodic3 (A i)) ∧ (∀ i, Periodic3 (a i))) ∨
      (∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ Set.Icc 0 1 → ∀ j,
        a j (i.insertNth 0 y) = 0 ∧ a j (i.insertNth 1 y) = 0)) :
    HasDerivAt (fun t : ℝ => componentFunctional s f (fun i x => A i x + t • a i x))
      ((∫ x in Set.Icc (0 : Space) 1, componentPair (componentValues a x)
        (componentMagnetic s f (componentValues A x) (componentCurl A x))) / (8 * π ^ 2)) 0 := by
  let G := liftColorField T A
  let H := liftColorField T a
  have hG (i) : ContDiff ℝ 1 (G i) := contDiff_liftColorField T (hA i)
  have hH (i) : ContDiff ℝ 1 (H i) := contDiff_liftColorField T (ha i)
  have hd : HasDerivAt (fun t : ℝ => csFunctional τ (fun i x => G i x + (t : ℂ) • H i x) 0 1)
      ((∫ x in Set.Icc (0 : Space) 1, pair τ (val H x) (magneticForm G x)) /
        (4 * (π : ℂ) ^ 2)) 0 := by
    rcases hfaces with ⟨pA, pa⟩ | fixed
    · exact csFunctional_hasDerivAt_periodic τ hτ hG hH
        (fun i j x => congrArg (colorLift T) (pA i j x))
        (fun i j x => congrArg (colorLift T) (pa i j x))
    · apply csFunctional_hasDerivAt_fixed τ hτ hG hH
      intro i y hy j
      simp only [H, liftColorField, (fixed i y hy j).1, (fixed i y hy j).2,
        colorLift, Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, and_self]
  let b := fun x => componentPair (componentValues a x)
    (componentMagnetic s f (componentValues A x) (componentCurl A x))
  have eb (x : Space) : pair τ (val H x) (magneticForm G x) = (b x : ℂ) / 2 := by
    unfold magneticForm G
    rw [curl_liftColorField T (fun i => (hA i).differentiable one_ne_zero x)]
    exact curvature_color_components τ T hT s f hf hbr
      (componentValues a x) (componentValues A x) (componentCurl A x)
  have el (t : ℝ) : (fun i x => G i x + (t : ℂ) • H i x) =
      liftColorField T (fun i x => A i x + t • a i x) := by
    funext i x
    simp only [G, H, liftColorField, ← colorLiftMap_apply, map_add, map_smul]
    rw [← IsScalarTower.algebraMap_smul ℂ t (colorLiftMap T (a i x))]
    rfl
  have ef (t : ℝ) : csFunctional τ (fun i x => G i x + (t : ℂ) • H i x) 0 1 =
      (componentFunctional s f (fun i x => A i x + t • a i x) : ℂ) := by
    rw [el]
    exact csFunctional_color_components τ T hT s f hf hbr
      (fun i => ((hA i).add ((ha i).const_smul t)).differentiable one_ne_zero)
  simp_rw [ef, eb] at hd
  rw [integral_div, integral_complex_ofReal] at hd
  have dr : ((∫ x in Set.Icc (0 : Space) 1, b x : ℝ) : ℂ) / 2 / (4 * (π : ℂ)^2) =
      (((∫ x in Set.Icc (0 : Space) 1, b x) / (8 * π^2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [dr] at hd
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, b] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd

/-- The ordered Hermitian Pauli generators σ₁/2, σ₂/2, σ₃/2 give +i/2
in the traced commutator. Reversing the three axes gives −i/2. -/
theorem pauli_component_sign :
    let trBracket (r : ℂ) := trace (pauli r 0 0 *
      (pauli 0 r 0 * pauli 0 0 r - pauli 0 0 r * pauli 0 r 0))
    trBracket (1 / 2) = I / 2 ∧ trBracket (-(1 / 2)) = -I / 2 := by
  dsimp only
  rw [pauli_triple, pauli_triple]
  constructor <;> ring

end RealComponents

noncomputable section GaugeDirections

open T001_152 T001_168 T001_169 MeasureTheory Set Matrix
open Complex (I)
open scoped ContDiff Matrix.Norms.Operator Real


section GaugeBoundary

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- In the gauge direction the bulk curvature pairing is the flux of the
magnetic field against the gauge parameter on the six oriented faces. -/
theorem gaugeMagneticPair_integral (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : ℂ) {A : Fin 3 → Space → R} {h : Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hh : ContDiff ℝ 1 h) :
    (∫ x in Icc (0 : Space) 1,
      pair τ (val (fun i => covD c A i h) x) (val (magneticField c A) x)) =
      faceFlux τ (magneticField c A) h := by
  have hb (x : Space) : (∑ i, covD c A i (magneticField c A i) x) = 0 := by
    rw [Fin.sum_univ_three]
    exact magnetic_bianchi c hA x
  have hi := covariant_integration_by_parts τ hτ c (fun i => (hA i).continuous)
    (magneticField_regular c hA) hh
  simp only [smearedBulk, hb, zero_mul, map_zero, integral_zero, sub_zero] at hi
  refine Eq.trans ?_ hi
  unfold smearedGradient
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [Fin.sum_univ_three, pair, val, hτ (covD c A _ h x)]

theorem gaugeDirection_regular (c : ℂ) {A : Fin 3 → Space → R} {h : Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hh : ContDiff ℝ 2 h) (i : Fin 3) :
    ContDiff ℝ 1 (covD c A i h) := by
  have ha₁ : ContDiff ℝ 1 (A i) := (hA i).of_le (by norm_num)
  have hh₁ : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  exact (contDiff_pd hh i).add (((ha₁.mul hh₁).sub (hh₁.mul ha₁)).const_smul c)

/-- The unnormalized gauge variation on a box consists of the fluxes of
`2 tr(h F)` and `−tr(A ∧ D h)`, in the spatial orientation 012. -/
def gaugeBoundaryVariation (τ : R →L[ℂ] ℂ) (A : Fin 3 → Space → R) (h : Space → R) : ℂ :=
  2 * faceFlux τ (magneticField (-I) A) h -
    outwardFlux (fun i x => flux τ A (fun j => covD (-I) A j h) x i)

theorem outwardFlux_eq_zero_of_matching (f : Fin 3 → Space → ℂ)
    (hm : ∀ i y, y ∈ Icc (0 : Fin 2 → ℝ) 1 →
      f i (i.insertNth 1 y) = f i (i.insertNth 0 y)) : outwardFlux f = 0 := by
  unfold outwardFlux
  exact Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc (hm i))

omit [CompleteSpace R] in
theorem gaugeBoundaryVariation_periodic (τ : R →L[ℂ] ℂ)
    {A : Fin 3 → Space → R} {h : Space → R}
    (pA : ∀ i, Periodic3 (A i)) (ph : Periodic3 h) : gaugeBoundaryVariation τ A h = 0 := by
  have pm (j k : Fin 3) : Periodic3 (curvatureComponent (-I) A j k) := by
    intro i x
    simp only [curvatureComponent, linearCurvature, periodic_pd (pA _) _ i, pA _ i]
  have pB (i : Fin 3) : Periodic3 (magneticField (-I) A i) := by fin_cases i <;> apply pm
  have pV (j : Fin 3) : Periodic3 (covD (-I) A j h) := by
    intro i x
    simp only [covD, periodic_pd ph j i, pA j i, ph i]
  have hf : outwardFlux (fun i x => flux τ A (fun j => covD (-I) A j h) x i) = 0 := by
    apply outwardFlux_eq_zero_of_matching
    intro i y _
    rw [insertNth_one]
    simp only [flux, val, pA _ i, pV _ i]
  rw [gaugeBoundaryVariation, faceFlux_periodic τ pB ph, hf, mul_zero, sub_zero]

omit [CompleteSpace R] in
/-- A gauge parameter zero on the closed faces has zero tangential covariant
derivatives there. Both fluxes in the first variation consequently vanish. -/
theorem gaugeBoundaryVariation_fixed (τ : R →L[ℂ] ℂ)
    (A : Fin 3 → Space → R) {h : Space → R}
    (hh : Differentiable ℝ h) (hfix : ∀ i x, OnBoxFace i x → h x = 0) :
    gaugeBoundaryVariation τ A h = 0 := by
  have hfaces : ConstantOnFaces h 0 := fun i y hy =>
    ⟨hfix _ _ (inserted_on_face i (Or.inr rfl) hy), hfix _ _ (inserted_on_face i (Or.inl rfl) hy)⟩
  have ht {i j : Fin 3} (hji : j ≠ i) {x : Space} (hx : OnBoxFace i x) :
      covD (-I) A j h x = 0 := by
    have hd := pd_eq_on_box_face (F := h) (G := fun _ => 0) hji (hfix i) hx (hh x)
      (differentiableAt_const _)
    rw [covD, hd, pd_const, hfix i x hx, mul_zero, zero_mul, sub_zero, smul_zero, add_zero]
  have hf (i : Fin 3) (x : Space) (hx : OnBoxFace i x) :
      flux τ A (fun j => covD (-I) A j h) x i = 0 := by
    fin_cases i
    · simp [flux, wedge, val, ht (j := 1) (by decide) hx, ht (j := 2) (by decide) hx]
    · simp [flux, wedge, val, ht (j := 2) (by decide) hx, ht (j := 0) (by decide) hx]
    · simp [flux, wedge, val, ht (j := 0) (by decide) hx, ht (j := 1) (by decide) hx]
  have hz : outwardFlux (fun i x => flux τ A (fun j => covD (-I) A j h) x i) = 0 := by
    apply outwardFlux_eq_zero_of_matching
    intro i y hy
    exact (hf _ _ (inserted_on_face i (Or.inr rfl) hy)).trans
      (hf _ _ (inserted_on_face i (Or.inl rfl) hy)).symm
  rw [gaugeBoundaryVariation, faceFlux_zero_boundary τ _ hfaces, hz, mul_zero, sub_zero]

/-- In the consistent finite action `U⁻¹ A U + i U⁻¹ dU`, an invertible
path through the identity with velocity `−i h` induces the direction `D h`. -/
theorem gaugePath_tangent {U : ℝ → Space → R} {h : Space → R}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (hu : ∀ t x, IsUnit (U t x))
    (h₀ : U 0 = fun _ => 1) (hd : ∀ x, HasDerivAt (fun t => U t x) ((-I) • h x) 0)
    (hh : Differentiable ℝ h) (A : Fin 3 → Space → R) (i : Fin 3) (x : Space) :
    HasDerivAt (fun t => gauge I (U t) A i x) (covD (-I) A i h x) 0 := by
  have ht : T001_159.pdt U 0 = fun y => (-I) • h y := funext fun y => (hd y).deriv
  have hv := T001_159.hasDerivAt_inv_homotopy hU hu 0 x
  have hp := T001_159.pdt_pd_comm hU i 0 x
  have hi : T001_152.inv (U 0) x = 1 := by simp [T001_152.inv, h₀]
  simp only [ht, hi, one_mul, mul_one, neg_smul, neg_neg] at hv
  rw [ht, pd_const_smul (-I) (hh x)] at hp
  have he := ((hv.mul_const (A i x)).mul (hd x)).add ((hv.mul hp).const_smul I)
  convert he using 1
  · rfl
  · simp [covD, T001_152.inv, h₀, pd_const, smul_smul, sub_eq_add_neg, add_comm]

/-- Directional derivative of W along the tangent of an infinitesimal gauge
transformation. All spatial integrations are over the six oriented faces. -/
theorem csFunctional_hasDerivAt_gauge (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {A : Fin 3 → Space → R} {h : Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hh : ContDiff ℝ 2 h) :
    HasDerivAt (fun t : ℝ => csFunctional τ
      (fun i x => A i x + (t : ℂ) • covD (-I) A i h x) 0 1)
      (gaugeBoundaryVariation τ A h / (8 * (π : ℂ) ^ 2)) 0 := by
  have hB (x : Space) : magneticForm A x = val (magneticField (-I) A) x := by
    ext <;> simp [magneticForm, val, magneticField, curvatureComponent, linearCurvature, curl,
      wedge, neg_smul, sub_eq_add_neg, add_comm]
  have hd := csFunctional_hasDerivAt_boundary τ hτ (fun i => (hA i).of_le (by norm_num))
    (gaugeDirection_regular (-I) hA hh)
  simp_rw [hB] at hd
  rw [gaugeMagneticPair_integral τ hτ (-I) hA (hh.of_le (by norm_num))] at hd
  exact hd

end GaugeBoundary

end GaugeDirections

noncomputable section PhaseMultiplication

open Complex
open T001_152
open scoped Matrix.Norms.Operator ContDiff Real

/-- Multiplication by the basis factor along a real line in configuration space.
The formula also makes sense for complex `w`; for real `w` and real `c` it is a phase. -/
def multiplyPhase (c : ℝ) (w ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.exp (I * (c : ℂ) * w t) * ψ t

/-- The directional operator `g(-i d/dt) - b(t)`, including its multiplication term. -/
def lineMomentum (g : ℝ) (b ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  -(g : ℂ) * I * deriv ψ t - b t * ψ t

/-- Under multiplication by the basis factor the magnetic coefficient increases by
`g c w'`. This is an identity of directional differential operators on their stated domain. -/
theorem lineMomentum_rephase (g c : ℝ) (b w ψ : ℝ → ℂ) (t : ℝ)
    (hw : DifferentiableAt ℝ w t) (hψ : DifferentiableAt ℝ ψ t) :
    lineMomentum g (fun s => b s + (g : ℂ) * c * deriv w s) (multiplyPhase c w ψ) t =
      multiplyPhase c w (lineMomentum g b ψ) t := by
  have hd := (((hw.hasDerivAt.const_mul (I * (c : ℂ))).cexp).fun_mul hψ.hasDerivAt).deriv
  change deriv (multiplyPhase c w ψ) t = _ at hd
  simp only [lineMomentum, hd, multiplyPhase]
  linear_combination -(g : ℂ) * (c : ℂ) * deriv w t *
    Complex.exp (I * (c : ℂ) * w t) * ψ t * Complex.I_sq

/-- One ordered kinetic square and its multiplication potential along a configuration line. -/
def lineHamiltonian (g : ℝ) (b v ψ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (lineMomentum g b (lineMomentum g b ψ) t + v t * ψ t) / 2

/-- Conjugation of the ordered square includes the derivative of its inner momentum.
For the magnetic shift in Eq. 12 one takes `b = 0` and `c = θ - θ_Π`. -/
theorem lineHamiltonian_rephase (g c : ℝ) (b v w ψ : ℝ → ℂ)
    (hw : Differentiable ℝ w) (hψ : Differentiable ℝ ψ) (t : ℝ)
    (hP : DifferentiableAt ℝ (lineMomentum g b ψ) t) :
    lineHamiltonian g (fun s => b s + (g : ℂ) * c * deriv w s) v (multiplyPhase c w ψ) t =
      multiplyPhase c w (lineHamiltonian g b v ψ) t := by
  have hfirst := funext (fun s => lineMomentum_rephase g c b w ψ s (hw s) (hψ s))
  unfold lineHamiltonian
  rw [hfirst, lineMomentum_rephase g c b w (lineMomentum g b ψ) t (hw t) hP]
  unfold multiplyPhase
  ring

/-- Restriction of a cylinder functional with linear coordinates to the line `A + t a`. -/
def cylinderLine {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (coords : V →ₗ[ℝ] (Fin n → ℝ)) (profile : (Fin n → ℝ) → ℂ) (A a : V) (t : ℝ) : ℂ :=
  profile (coords (A + t • a))

theorem cylinderLine_contDiff {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (coords : V →ₗ[ℝ] (Fin n → ℝ)) (profile : (Fin n → ℝ) → ℂ) (A a : V)
    (h : ContDiff ℝ 2 profile) : ContDiff ℝ 2 (cylinderLine coords profile A a) := by
  change ContDiff ℝ 2 (fun t : ℝ => profile (coords (A + t • a)))
  simp only [map_add, map_smul]
  exact h.comp (contDiff_const.add (contDiff_id.smul contDiff_const))

/-- Each cylinder direction has its own coefficient and phase derivative. Summing the
ordered directional Hamiltonians implements the rephasing on a finite family of directions. -/
theorem cylinderHamiltonian_rephase {V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}
    (coords : V →ₗ[ℝ] (Fin n → ℝ)) (profile : (Fin n → ℝ) → ℂ) (h : ContDiff ℝ 2 profile)
    (A : V) (a : Fin m → V) (W : V → ℂ) (g c : ℝ) (b v : Fin m → ℝ → ℂ)
    (hw : ∀ j, Differentiable ℝ (fun t : ℝ => W (A + t • a j)))
    (hb : ∀ j, DifferentiableAt ℝ (b j) 0) :
    (∑ j, lineHamiltonian g
      (fun s => b j s + (g : ℂ) * c * deriv (fun t : ℝ => W (A + t • a j)) s)
      (v j) (multiplyPhase c (fun t => W (A + t • a j)) (cylinderLine coords profile A (a j))) 0) =
      Complex.exp (I * (c : ℂ) * W A) *
        ∑ j, lineHamiltonian g (b j) (v j) (cylinderLine coords profile A (a j)) 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let ψ := cylinderLine coords profile A (a j)
  have hc : ContDiff ℝ 2 ψ := cylinderLine_contDiff coords profile A (a j) h
  have hd : Differentiable ℝ ψ := hc.differentiable (by decide)
  have hder : Differentiable ℝ (deriv ψ) := hc.differentiable_deriv_two
  have hP : DifferentiableAt ℝ (lineMomentum g (b j) ψ) 0 :=
    ((hder 0).const_mul (-(g : ℂ) * I)).sub ((hb j).mul (hd 0))
  simpa only [multiplyPhase, zero_smul, add_zero] using
    lineHamiltonian_rephase g c (b j) (v j) (fun t => W (A + t • a j)) ψ (hw j) hd 0 hP

/-- The Chern-Simons multiplier for a complex trace functional. -/
def csMultiplier (c : ℝ) (W : ℂ) : ℂ := Complex.exp (I * (c : ℂ) * W)

theorem csMultiplier_shift (c : ℝ) {W W' n : ℂ} (h : W' - W = n) :
    csMultiplier c W' = Complex.exp (I * (c : ℂ) * n) * csMultiplier c W := by
  rw [show W' = n + W by linear_combination h]
  simp [csMultiplier, mul_add, Complex.exp_add]

/-- For a periodic C¹ potential and a periodic C² pointwise invertible transformation,
the winding integral determines the multiplier in the consistent gauge action. -/
theorem csMultiplier_gauge_periodic {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {U : Space → R} (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x)) (pU : Periodic3 U)
    {A : Fin 3 → Space → R} (hA : ∀ j, ContDiff ℝ 1 (A j)) (pA : ∀ j, Periodic3 (A j))
    (c : ℝ) : csMultiplier c (csFunctional τ (gauge I U A) 0 1) =
      Complex.exp (I * (c : ℂ) * winding τ U 0 1) * csMultiplier c (csFunctional τ A 0 1) :=
  csMultiplier_shift c (csFunctional_gauge_periodic τ hτ hU hu pU hA pA)

/-- On the explicit family of periodic SU(2) transformations of every integer winding,
use the consistent convention `U⁻¹ A U + i U⁻¹ dU` of T001-152. -/
theorem csMultiplier_Uk (c : ℝ) (k : ℤ) {A : Fin 3 → Space → Mat}
    (hA : ∀ j, ContDiff ℝ 1 (A j)) (pA : ∀ j, Periodic3 (A j)) :
    csMultiplier c (csFunctional (traceCLM 2) (gauge I (Uk k) A) 0 1) =
      Complex.exp (I * (c : ℂ) * (k : ℂ)) * csMultiplier c (csFunctional (traceCLM 2) A 0 1) :=
  csMultiplier_shift c (csFunctional_shift_Uk k hA pA)

/-- For a periodic C¹ potential, `Uk 1` preserves the multiplier precisely when
its real parameter is an integer multiple of `2π`. -/
theorem csMultiplier_U1_invariant_iff (c : ℝ) {A : Fin 3 → Space → Mat}
    (hA : ∀ j, ContDiff ℝ 1 (A j)) (pA : ∀ j, Periodic3 (A j)) :
    csMultiplier c (csFunctional (traceCLM 2) (gauge I (Uk 1) A) 0 1) =
      csMultiplier c (csFunctional (traceCLM 2) A 0 1) ↔ ∃ k : ℤ, c = k * (2 * Real.pi) := by
  rw [csMultiplier_Uk c 1 hA pA]
  simp only [Int.cast_one, mul_one]
  rw [mul_eq_right₀ (show csMultiplier c (csFunctional (traceCLM 2) A 0 1) ≠ 0 from
    Complex.exp_ne_zero _), Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [← mul_assoc] at hk
    exact ⟨k, by simpa [Complex.mul_re] using congrArg Complex.im hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- For a periodic C¹ field and periodic C¹ variation, the coefficient shift in
`gP − b` is `g c/(4π²)` times the integrated trace pairing with the magnetic curvature. -/
theorem periodic_cs_lineMomentum {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (τ : R →L[ℂ] ℂ) (hτ : ∀ p q : R, τ (p * q) = τ (q * p)) {A a : Fin 3 → Space → R}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (ha : ∀ i, ContDiff ℝ 1 (a i))
    (pA : ∀ i, Periodic3 (A i)) (pa : ∀ i, Periodic3 (a i))
    (g c : ℝ) (b ψ : ℝ → ℂ) (hψ : DifferentiableAt ℝ ψ 0) :
    let w := fun t : ℝ => csFunctional τ (fun i x => A i x + (t : ℂ) • a i x) 0 1
    let dw := (∫ x in Set.Icc (0 : Space) 1, pair τ (val a x) (magneticForm A x)) /
      (4 * (Real.pi : ℂ) ^ 2)
    lineMomentum g (fun s => b s + (g : ℂ) * c * dw) (multiplyPhase c w ψ) 0 =
      multiplyPhase c w (lineMomentum g b ψ) 0 := by
  intro w dw
  have hw : HasDerivAt w dw 0 := csFunctional_hasDerivAt_periodic τ hτ hA ha pA pa
  simpa only [lineMomentum, hw.deriv] using
    lineMomentum_rephase g c b w ψ 0 hw.differentiableAt hψ

/-- A zero directional momentum in the rephased basis is equivalent to the
covariant constraint in the original basis along the same line. -/
theorem rephased_constraint_iff (c : ℝ) (w ψ : ℝ → ℂ) (t : ℝ)
    (hw : DifferentiableAt ℝ w t) (hψ : DifferentiableAt ℝ ψ t) :
    lineMomentum 1 (fun s => (c : ℂ) * deriv w s) (multiplyPhase c w ψ) t = 0 ↔
      lineMomentum 1 (fun _ => 0) ψ t = 0 := by
  have h := lineMomentum_rephase 1 c (fun _ => 0) w ψ t hw hψ
  simp only [Complex.ofReal_one, one_mul, zero_add] at h
  rw [h]
  simp [multiplyPhase, Complex.exp_ne_zero]

end PhaseMultiplication

noncomputable section CylinderOperator

open T001_152 MeasureTheory Complex
open scoped Real


/-- Pair a configuration direction with the component field gB at the given base point. -/
def componentMagneticVariation {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ)
    (A a : ColorField n) : ℝ :=
  (∫ x in Set.Icc (0 : Space) 1, componentPair (componentValues a x)
    (componentMagnetic (-1) f (componentValues A x) (componentCurl A x))) / (8 * π ^ 2)

set_option maxHeartbeats 800000 in
/-- The ordered directional kinetic squares for the real component functional W.
Along each line the magnetic coefficient is evaluated at A + t aⱼ, including
inside the inner momentum. The equality is pointwise on cylinder profiles. -/
theorem component_cylinderHamiltonian_rephase {R : Type*} [NormedRing R]
    [NormedAlgebra ℂ R] [CompleteSpace R] {n k m : ℕ}
    (τ : R →L[ℂ] ℂ) (hτ : ∀ p q : R, τ (p * q) = τ (q * p)) (T : Fin n → R)
    (hT : ∀ a b, τ (T a * T b) = if a = b then 1 / 2 else 0)
    (f : Fin n → Fin n → Fin n → ℝ) (hf : ∀ a b c, f a b c = -f a c b)
    (hbr : ∀ b c, T b * T c - T c * T b = (-I) • colorLift T (fun a => f a b c))
    (coords : ColorField n →ₗ[ℝ] (Fin k → ℝ)) (profile : (Fin k → ℝ) → ℂ)
    (h : ContDiff ℝ 2 profile) (A : ColorField n) (a : Fin m → ColorField n)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (ha : ∀ j i, ContDiff ℝ 1 (a j i))
    (hfaces : ∀ j, ((∀ i, Periodic3 (A i)) ∧ (∀ i, Periodic3 (a j i))) ∨
      (∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ Set.Icc 0 1 → ∀ l,
        a j l (i.insertNth 0 y) = 0 ∧ a j l (i.insertNth 1 y) = 0))
    (g c : ℝ) (b v : Fin m → ℝ → ℂ) (hb : ∀ j, DifferentiableAt ℝ (b j) 0) :
    let W := fun B : ColorField n => (componentFunctional (-1) f B : ℂ)
    (∑ j, lineHamiltonian g
      (fun t => b j t + (g : ℂ) * c * componentMagneticVariation f (A + t • a j) (a j))
      (v j) (multiplyPhase c (fun t => W (A + t • a j)) (cylinderLine coords profile A (a j))) 0) =
      Complex.exp (I * (c : ℂ) * W A) *
        ∑ j, lineHamiltonian g (b j) (v j) (cylinderLine coords profile A (a j)) 0 := by
  intro W
  have hd (j : Fin m) (t : ℝ) : HasDerivAt (fun u : ℝ => W (A + u • a j))
      (componentMagneticVariation f (A + t • a j) (a j) : ℂ) t := by
    have hAt (i) : ContDiff ℝ 1 ((A + t • a j) i) := by
      change ContDiff ℝ 1 (fun x => A i x + t • a j i x)
      exact (hA i).add ((contDiff_const (c := t)).smul (ha j i))
    have hbt : ((∀ i, Periodic3 ((A + t • a j) i)) ∧ (∀ i, Periodic3 (a j i))) ∨
        (∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ Set.Icc 0 1 → ∀ l,
          a j l (i.insertNth 0 y) = 0 ∧ a j l (i.insertNth 1 y) = 0) := by
      rcases hfaces j with ⟨pA, pa⟩ | fixed
      · refine Or.inl ⟨?_, pa⟩
        intro l i x
        change A l _ + t • a j l _ = A l x + t • a j l x
        rw [pA l i x, pa l i x]
      · exact Or.inr fixed
    have hzero := componentFunctional_hasDerivAt τ hτ T hT (-1) f hf
      (by simpa using hbr) hAt (ha j) hbt
    let L := fun s : ℝ => componentFunctional (-1) f
      (fun i x => (A + t • a j) i x + s • a j i x)
    have hL : HasDerivAt L (componentMagneticVariation f (A + t • a j) (a j)) (t - t) := by
      simpa only [sub_self, L, componentMagneticVariation] using hzero
    have hshift : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
    have hline : (fun u : ℝ => componentFunctional (-1) f (A + u • a j)) =
        L ∘ (fun u : ℝ => u - t) := by
      funext u
      apply congrArg (componentFunctional (-1) f)
      funext i x
      change A i x + u • a j i x = (A i x + t • a j i x) + (u - t) • a j i x
      rw [add_assoc, ← add_smul, show t + (u - t) = u by ring]
    have hreal : HasDerivAt (fun u : ℝ => componentFunctional (-1) f (A + u • a j))
        (componentMagneticVariation f (A + t • a j) (a j)) t := by
      rw [hline]
      simpa only [mul_one] using hL.comp (h := fun u : ℝ => u - t) t hshift
    exact hreal.ofReal_comp
  have hop := cylinderHamiltonian_rephase coords profile h A a W g c b v
    (fun j t => (hd j t).differentiableAt) hb
  have hder (j : Fin m) (t : ℝ) := (hd j t).deriv
  simpa only [hder] using hop

end CylinderOperator

/-! ## Literature provenance -/

def componentFunctional_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_173.componentFunctional"
  kind := .definition
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2273
    lineEnd := 2279
    latexLabel := some "theta:rephasing"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-12"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def csFunctional_hasDerivAt_boundary_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#DEF-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_173.csFunctional_hasDerivAt_boundary"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 246
    lineEnd := 249
    latexLabel := some "CS:functional"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def periodic_cs_lineMomentum_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_173.periodic_cs_lineMomentum"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 314
    lineEnd := 321
    latexLabel := some "can:mom:gauge"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def csMultiplier_Uk_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_173.csMultiplier_Uk"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 379
    lineEnd := 386
    latexLabel := some "Psi:EV:U4"
  }
  validityLimits := ["Ai:2024vfa#LIMIT-01"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def component_cylinderHamiltonian_rephase_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_173.component_cylinderHamiltonian_rephase"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 484
    lineEnd := 492
    latexLabel := some "Psi:prime"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def csFunctional_hasDerivAt_gauge_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_173.csFunctional_hasDerivAt_gauge"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 571
    lineEnd := 574
    latexLabel := some "inv:Psi"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-09", "Ai:2024vfa#ASSUMP-10"]
  validityLimits := ["Ai:2024vfa#LIMIT-04"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_173
