/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_152
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The smeared Gauss generator on a box

We work on the closed unit cube, using the restrictions of smooth ambient matrix
fields. A covariant integration by parts relates the gradient pairing to a bulk
divergence and six signed face integrals. The smearing function and the normal
component of the momentum enter the surface term through their trace pairing.

The source equations are Ai:2024vfa, `torus.tex` L596–610, and Ai:2024cnp,
`reply_to_recents.tex` L120–129. We use Hermitian generators and distinguish
the coefficient of the curvature commutator from that of the covariant derivative.
Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_168

open MeasureTheory Set Matrix T001_152 Filter
open scoped Matrix.Norms.Operator ContDiff ComplexOrder Topology

noncomputable section

section Box

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- Covariant derivative with coefficient `c` multiplying the commutator. -/
def covD (c : ℂ) (A : Fin 3 → Space → R) (i : Fin 3) (u : Space → R) (x : Space) : R :=
  pd i u x + c • (A i x * u x - u x * A i x)

/-- Pairing with the covariant gradient of the smearing field on the unit cube. -/
def smearedGradient (τ : R →L[ℂ] ℂ) (c : ℂ) (A H : Fin 3 → Space → R) (u : Space → R) : ℂ :=
  ∫ x in Set.Icc (0 : Space) 1, ∑ i, τ (H i x * covD c A i u x)

/-- Bulk pairing of the covariant divergence with the smearing field. -/
def smearedBulk (τ : R →L[ℂ] ℂ) (c : ℂ) (A H : Fin 3 → Space → R) (u : Space → R) : ℂ :=
  ∫ x in Set.Icc (0 : Space) 1, τ ((∑ i, covD c A i (H i) x) * u x)

/-- Outward flux on the unit cube. In each coordinate the upper face enters with a
plus sign and the lower face with a minus sign. -/
def faceFlux (τ : R →L[ℂ] ℂ) (H : Fin 3 → Space → R) (u : Space → R) : ℂ :=
  ∑ i : Fin 3,
    ((∫ y in Set.Icc (0 : Fin 2 → ℝ) 1, τ (H i (i.insertNth 1 y) * u (i.insertNth 1 y))) -
      ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1, τ (H i (i.insertNth 0 y) * u (i.insertNth 0 y)))

/-- The trace of the product obeys an ordinary product rule in covariant derivatives. -/
theorem pd_trace_covD (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : ℂ) (A : Fin 3 → Space → R) (i : Fin 3) {v u : Space → R} {x : Space}
    (hv : DifferentiableAt ℝ v x) (hu : DifferentiableAt ℝ u x) :
    pd i (fun y => τ (v y * u y)) x =
      τ (covD c A i v x * u x) + τ (v x * covD c A i u x) := by
  rw [pd_trace τ (F := fun y => v y * u y) (hv.mul hu), pd_mul hv hu]
  simp only [covD, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    map_add, map_sub, map_smul, smul_eq_mul, mul_assoc]
  rw [← mul_assoc (v x) (u x) (A i x), hτ (v x * u x) (A i x)]
  ring

theorem continuous_covD (c : ℂ) {A : Fin 3 → Space → R} (hA : ∀ i, Continuous (A i))
    (i : Fin 3) {u : Space → R} (hu : ContDiff ℝ 1 u) : Continuous (covD c A i u) := by
  have hd : Continuous (pd i u) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact hd.add ((((hA i).mul hu.continuous).sub (hu.continuous.mul (hA i))).const_smul c)

/-- Covariant integration by parts on the unit cube. The connection is continuous,
the fields are C¹ on the ambient space, and the trace is continuous and cyclic. -/
theorem covariant_integration_by_parts (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : ℂ) {A H : Fin 3 → Space → R} {u : Space → R}
    (hA : ∀ i, Continuous (A i)) (hH : ∀ i, ContDiff ℝ 1 (H i)) (hu : ContDiff ℝ 1 u) :
    smearedGradient τ c A H u = faceFlux τ H u - smearedBulk τ c A H u := by
  let f (i : Fin 3) (x : Space) := τ (H i x * u x)
  have hf (i) : ContDiff ℝ 1 (f i) :=
    (τ.restrictScalars ℝ).contDiff.comp ((hH i).mul hu)
  have hd : Continuous fun x => ∑ i, pd i (f i) x :=
    continuous_finsetSum _ fun i _ =>
      ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdiv : (∫ x in Set.Icc (0 : Space) 1, ∑ i, pd i (f i) x) = faceFlux τ H u :=
    integral_divergence_of_hasFDerivAt_off_countable' (0 : Space) 1 zero_le_one
      f (fun i => fderiv ℝ (f i)) ∅ Set.countable_empty (fun i => (hf i).continuous.continuousOn)
      (fun x _ i => ((hf i).differentiable one_ne_zero x).hasFDerivAt) hd.integrableOn_Icc
  have hsum (x : Space) :
      ∑ i, pd i (f i) x =
        τ ((∑ i, covD c A i (H i) x) * u x) + ∑ i, τ (H i x * covD c A i u x) := by
    simp only [f, pd_trace_covD τ hτ c A _ ((hH _).differentiable one_ne_zero x)
      (hu.differentiable one_ne_zero x), Finset.sum_add_distrib, Finset.sum_mul, map_sum]
  have hb : Continuous fun x => τ ((∑ i, covD c A i (H i) x) * u x) :=
    τ.continuous.comp ((continuous_finsetSum _ fun i _ => continuous_covD c hA i (hH i)).mul
      hu.continuous)
  have hg : Continuous fun x => ∑ i, τ (H i x * covD c A i u x) :=
    continuous_finsetSum _ fun i _ =>
      τ.continuous.comp ((hH i).continuous.mul (continuous_covD c hA i hu))
  simp only [hsum] at hdiv
  rw [integral_add hb.integrableOn_Icc hg.integrableOn_Icc] at hdiv
  exact eq_sub_of_add_eq' hdiv

/-- Agreement of the normal traces on each pair of opposite faces suffices for
cancellation. Only points in the closed faces enter this condition. -/
theorem faceFlux_eq_zero_of_matching (τ : R →L[ℂ] ℂ) (H : Fin 3 → Space → R) (u : Space → R)
    (h : ∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ Set.Icc 0 1 →
      τ (H i (i.insertNth 1 y) * u (i.insertNth 1 y)) =
        τ (H i (i.insertNth 0 y) * u (i.insertNth 0 y))) : faceFlux τ H u = 0 := by
  unfold faceFlux
  exact Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc (h i))

/-- Periodic normal fields and periodic smearing give zero net flux. -/
theorem faceFlux_periodic (τ : R →L[ℂ] ℂ) {H : Fin 3 → Space → R} {u : Space → R}
    (hH : ∀ i, Periodic3 (H i)) (hu : Periodic3 u) : faceFlux τ H u = 0 := by
  apply faceFlux_eq_zero_of_matching
  intro i y _
  rw [insertNth_one, hH i i, hu i]

/-- The smearing field takes a prescribed common value on every face. -/
def ConstantOnFaces (u : Space → R) (k : R) : Prop :=
  ∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ Set.Icc 0 1 →
    u (i.insertNth 1 y) = k ∧ u (i.insertNth 0 y) = k

/-- With boundary value `k` the flux still depends on the normal field on each face. -/
theorem faceFlux_constant (τ : R →L[ℂ] ℂ) (H : Fin 3 → Space → R) {u : Space → R} {k : R}
    (hu : ConstantOnFaces u k) : faceFlux τ H u = faceFlux τ H (fun _ => k) := by
  unfold faceFlux
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) ?_ ?_
  · exact setIntegral_congr_fun measurableSet_Icc fun y hy => by rw [(hu i y hy).1]
  · exact setIntegral_congr_fun measurableSet_Icc fun y hy => by rw [(hu i y hy).2]

theorem faceFlux_zero_boundary (τ : R →L[ℂ] ℂ) (H : Fin 3 → Space → R) {u : Space → R}
    (hu : ConstantOnFaces u 0) : faceFlux τ H u = 0 := by
  rw [faceFlux_constant τ H hu]
  simp [faceFlux]

/-- Finite complex matrices with the ordinary trace give the smeared matrix identity. -/
theorem matrix_covariant_integration_by_parts (N : ℕ) (c : ℂ)
    {A H : Fin 3 → Space → Matrix (Fin N) (Fin N) ℂ} {u : Space → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i, Continuous (A i)) (hH : ∀ i, ContDiff ℝ 1 (H i)) (hu : ContDiff ℝ 1 u) :
    smearedGradient (traceCLM N) c A H u =
      faceFlux (traceCLM N) H u - smearedBulk (traceCLM N) c A H u :=
  covariant_integration_by_parts (traceCLM N) (traceCLM_comm N) c hA hH hu

end Box

section Bianchi

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- The derivative part of the spatial field strength. -/
def linearCurvature (A : Fin 3 → Space → R) (j k : Fin 3) (x : Space) : R :=
  pd j (A k) x - pd k (A j) x

/-- Curvature with coefficient `t` multiplying the ordinary matrix commutator. -/
def curvatureComponent (t : ℂ) (A : Fin 3 → Space → R) (j k : Fin 3) (x : Space) : R :=
  linearCurvature A j k x + t • (A j x * A k x - A k x * A j x)

/-- One cyclic summand of the covariant divergence of the magnetic field. -/
def magneticDerivative (s t : ℂ) (A : Fin 3 → Space → R) (i j k : Fin 3) (x : Space) : R :=
  covD s A i (curvatureComponent t A j k) x

/-- The commutator of a connection component with the derivative part of the curvature. -/
def linearCurvatureBracket (A : Fin 3 → Space → R) (i j k : Fin 3) (x : Space) : R :=
  A i x * linearCurvature A j k x - linearCurvature A j k x * A i x

variable [CompleteSpace R] {A : Fin 3 → Space → R}

/-- The cyclic sum for independent coefficients in the covariant derivative and curvature. -/
theorem magnetic_cyclic_residual (s t : ℂ) (hA : ∀ i, ContDiff ℝ 2 (A i))
    (i j k : Fin 3) (x : Space) :
    magneticDerivative s t A i j k x + magneticDerivative s t A j k i x +
        magneticDerivative s t A k i j x =
      (s - t) • (linearCurvatureBracket A i j k x + linearCurvatureBracket A j k i x +
        linearCurvatureBracket A k i j x) := by
  have hd (a : Fin 3) := (hA a).differentiable two_ne_zero x
  have hdd (a b : Fin 3) := (contDiff_pd (hA b) a).differentiable one_ne_zero x
  have expand (a b c : Fin 3) : pd a (curvatureComponent t A b c) x =
      (pd a (pd b (A c)) x - pd a (pd c (A b)) x) +
      t • ((pd a (A b) x * A c x + A b x * pd a (A c) x) -
          (pd a (A c) x * A b x + A c x * pd a (A b) x)) := by
    have hl : DifferentiableAt ℝ (fun y => pd b (A c) y - pd c (A b) y) x :=
      (hdd b c).sub (hdd c b)
    have hbc : DifferentiableAt ℝ (fun y => A b y * A c y) x := (hd b).mul (hd c)
    have hcb : DifferentiableAt ℝ (fun y => A c y * A b y) x := (hd c).mul (hd b)
    have hbr : DifferentiableAt ℝ (fun y => A b y * A c y - A c y * A b y) x :=
      hbc.sub hcb
    have ht : DifferentiableAt ℝ (fun y => t • (A b y * A c y - A c y * A b y)) x :=
      hbr.const_smul t
    change pd a (fun y => (pd b (A c) y - pd c (A b) y) +
      t • (A b y * A c y - A c y * A b y)) x = _
    rw [pd_add hl ht, pd_sub (hdd b c) (hdd c b),
      pd_const_smul t hbr, pd_sub hbc hcb, pd_mul (hd b) (hd c),
      pd_mul (hd c) (hd b)]
  simp only [magneticDerivative, covD, expand, linearCurvatureBracket, curvatureComponent,
    linearCurvature]
  rw [pd_comm (hA k) i j x, pd_comm (hA i) j k x, pd_comm (hA j) k i x]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
    sub_smul, smul_sub, smul_add]
  abel

/-- The spatial Bianchi identity holds for either consistent choice of coefficient. -/
theorem magnetic_bianchi (s : ℂ) (hA : ∀ i, ContDiff ℝ 2 (A i)) (x : Space) :
    magneticDerivative s s A 0 1 2 x + magneticDerivative s s A 1 2 0 x +
      magneticDerivative s s A 2 0 1 x = 0 := by
  rw [magnetic_cyclic_residual s s hA, sub_self, zero_smul]

/-- Spatial dual of the curvature in the orientation 012. In the normalization
of `torus.tex` the rescaled magnetic field is `g B`. -/
def magneticField (t : ℂ) (A : Fin 3 → Space → R) : Fin 3 → Space → R :=
  ![curvatureComponent t A 1 2, curvatureComponent t A 2 0, curvatureComponent t A 0 1]

/-- With Hermitian generators satisfying `[Tₐ,Tᵦ] = i fₐᵦᶜ T𝒸`, the convention
`[Dᵢ,Dⱼ] = −iFᵢⱼ` of `torus.tex` L124 and L275–286 gives coefficient `−i`
in both operators. Reversing both signs also gives a vanishing divergence.
L294 prints `f^{abc} A^a × A^b` in the formula for `g B^a`, with an inconsistent
colour contraction. The second equality uses an explicitly defined opposite
convention. It does not interpret the printed contraction. -/
theorem matrix_bianchi_both_signs (n : ℕ) {P : Fin 3 → Space → Matrix (Fin n) (Fin n) ℂ}
    (hP : ∀ i, ContDiff ℝ 2 (P i)) (x : Space) :
    (∑ i, covD (-Complex.I) P i (magneticField (-Complex.I) P i) x) = 0 ∧
    (∑ i, covD Complex.I P i (magneticField Complex.I P i) x) = 0 := by
  have eqn (c : ℂ) : (∑ i, covD c P i (magneticField c P i) x) = 0 := by
    rw [Fin.sum_univ_three]
    exact magnetic_bianchi c hP x
  exact ⟨eqn _, eqn _⟩

/-- Opposite coefficients leave twice the covariant-derivative coefficient. -/
theorem magnetic_opposite_sign (s : ℂ) (hA : ∀ i, ContDiff ℝ 2 (A i)) (x : Space) :
    magneticDerivative s (-s) A 0 1 2 x + magneticDerivative s (-s) A 1 2 0 x +
      magneticDerivative s (-s) A 2 0 1 x =
      (2 * s) • (linearCurvatureBracket A 0 1 2 x + linearCurvatureBracket A 1 2 0 x +
        linearCurvatureBracket A 2 0 1 x) := by
  rw [magnetic_cyclic_residual s (-s) hA, sub_neg_eq_add, two_mul]

/-- An affine family with two possibly noncommuting constant coefficients. -/
def affineTestPotential (X Y : R) : Fin 3 → Space → R :=
  ![fun _ => X, fun _ => 0, fun x => x 1 • Y]

omit [CompleteSpace R] in
theorem contDiff_affineTestPotential (X Y : R) (i : Fin 3) :
    ContDiff ℝ 2 (affineTestPotential X Y i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).smul contDiff_const

theorem affineTest_residual (s t : ℂ) (X Y : R) :
    magneticDerivative s t (affineTestPotential X Y) 0 1 2 0 +
      magneticDerivative s t (affineTestPotential X Y) 1 2 0 0 +
      magneticDerivative s t (affineTestPotential X Y) 2 0 1 0 = (s - t) • (X * Y - Y * X) := by
  have hd : pd 1 (affineTestPotential X Y 2) 0 = Y := by
    refine pd_eq_of_line ((contDiff_affineTestPotential X Y 2).differentiable two_ne_zero _) ?_
    change HasDerivAt (fun t : ℝ => Function.update (0 : Space) (1 : Fin 3) t 1 • Y) Y 0
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  rw [magnetic_cyclic_residual s t (contDiff_affineTestPotential X Y)]
  simp only [linearCurvatureBracket, linearCurvature, hd]
  simp [affineTestPotential, pd_const]

/-- A traceless Hermitian two-colour potential with components
`(σ₃, 0, x₁ σ₁)` in coordinates numbered 0, 1, 2. -/
def signTestPotential : Fin 3 → Space → Mat :=
  affineTestPotential (pauli 0 0 1) (pauli 1 0 0)

/-- At the origin, the (0,1) entry of the covariant divergence is `2(s−t)`. -/
theorem magnetic_sign_test_entry (s t : ℂ) :
    (magneticDerivative s t signTestPotential 0 1 2 0 +
      magneticDerivative s t signTestPotential 1 2 0 0 +
      magneticDerivative s t signTestPotential 2 0 1 0) 0 1 = 2 * (s - t) := by
  rw [signTestPotential, affineTest_residual]
  simp [pauli]
  ring

/-- For this single smooth potential every mismatch of the two coefficients violates Bianchi. -/
theorem magnetic_sign_test_nonzero {s t : ℂ} (hst : s ≠ t) :
    magneticDerivative s t signTestPotential 0 1 2 0 +
      magneticDerivative s t signTestPotential 1 2 0 0 +
      magneticDerivative s t signTestPotential 2 0 1 0 ≠ 0 := by
  intro h
  have hentry := magnetic_sign_test_entry s t
  rw [h] at hentry
  exact (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hst)) hentry.symm

end Bianchi


section Shift

open T001_152 MeasureTheory
open scoped Matrix.Norms.Operator ContDiff

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

theorem magneticField_regular (c : ℂ) {A : Fin 3 → Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (i : Fin 3) : ContDiff ℝ 1 (magneticField c A i) := by
  have hc (j k : Fin 3) : ContDiff ℝ 1 (curvatureComponent c A j k) := by
    have h₁ (l : Fin 3) : ContDiff ℝ 1 (A l) := (hA l).of_le (by norm_num)
    exact ((contDiff_pd (hA k) j).sub (contDiff_pd (hA j) k)).add
      ((((h₁ j).mul (h₁ k)).sub ((h₁ k).mul (h₁ j))).const_smul c)
  fin_cases i <;> apply hc

/-- Substituting the shifted momentum density −E+κB into the divergence leaves
−D·E, for constant κ and the same coefficient in the curvature and derivative. -/
theorem shifted_divergence (c κ : ℂ) {A E : Fin 3 → Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hE : ∀ i, ContDiff ℝ 1 (E i)) (x : Space) :
    (∑ i, covD c A i (fun y => -E i y + κ • magneticField c A i y) x) =
      -(∑ i, covD c A i (E i) x) := by
  have split (i : Fin 3) :
      covD c A i (fun y => -E i y + κ • magneticField c A i y) x =
      -covD c A i (E i) x + κ • covD c A i (magneticField c A i) x := by
    have he := (hE i).differentiable one_ne_zero x
    have hb := (magneticField_regular c hA i).differentiable one_ne_zero x
    have hn : pd i (fun y => -E i y) x = -pd i (E i) x := by
      simp only [pd, fderiv_fun_neg, neg_apply]
    unfold covD
    rw [pd_add (F := fun y => -E i y) (G := fun y => κ • magneticField c A i y)
      he.neg (hb.const_smul κ), hn, pd_const_smul κ hb]
    simp only [mul_add, add_mul, neg_mul, mul_neg, smul_add, smul_sub, smul_neg,
      mul_smul_comm, smul_mul_assoc, smul_comm c κ]
    abel
  have hb : (∑ i, covD c A i (magneticField c A i) x) = 0 := by
    rw [Fin.sum_univ_three]
    exact magnetic_bianchi c hA x
  simp_rw [split]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.smul_sum, hb, smul_zero, add_zero]

end Shift


/-- The open unit cube used as the support region for the test functions. -/
def openCube : Set (Fin 3 → ℝ) := univ.pi (fun _ => Ioo 0 1)

theorem closure_openCube : closure openCube = Icc 0 1 := by
  rw [openCube, closure_pi_set]
  simp only [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  ext x
  exact ⟨fun h => ⟨fun i => (h i trivial).1, fun i => (h i trivial).2⟩,
    fun h i _ => ⟨h.1 i, h.2 i⟩⟩

/-- For a continuous traceless Hermitian matrix field K, scalar interior bumps times
constant traceless Hermitian matrices separate K pointwise on the closed cube. -/
theorem smeared_bulk_iff_pointwise {n : ℕ}
    (K : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (hK : Continuous K)
    (htr : ∀ x ∈ Icc 0 1, (K x).trace = 0)
    (hherm : ∀ x ∈ Icc 0 1, (K x).IsHermitian) :
    (∀ (T : Matrix (Fin n) (Fin n) ℂ), T.trace = 0 → T.IsHermitian →
      ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ openCube →
        ∫ x in Icc (0 : Fin 3 → ℝ) 1, φ x • (T * K x).trace = 0) ↔
    ∀ x ∈ Icc 0 1, K x = 0 := by
  have hopen : IsOpen openCube := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hsub : openCube ⊆ Icc 0 1 := closure_openCube ▸ subset_closure
  constructor
  · intro test x hx
    let T := K x
    let f := fun y => (T * K y).trace
    have hc : Continuous f := by
      exact continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp (continuous_const.mul hK))
    have ha := hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      (hc.locallyIntegrable.locallyIntegrableOn openCube) (fun φ hφ hk hs => by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc 0 1) (fun y hy => ?_)]
        · exact test T (htr x hx) (hherm x hx) φ hφ hk hs
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hsub (hs h))), zero_smul])
    have he : EqOn f (fun _ => 0) openCube :=
      Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hopen.measurableSet).mpr ha)
        hopen hc.continuousOn continuousOn_const
    have hz : (T * K x).trace = 0 :=
      he.closure hc continuous_const (closure_openCube.symm ▸ hx)
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rwa [(hherm x hx).eq]
  · intro hz T _ _ φ _ _ _
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    simp [hz x hx]


section Generators

open MeasureTheory Set Matrix T001_152
open scoped Matrix.Norms.Operator ContDiff

/-- On bumps supported in the interior, the smeared generator is the negative of
the corresponding scalar component of the covariant divergence. -/
theorem generator_on_bump {n : ℕ} (c : ℂ)
    {A H : Fin 3 → Space → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i, Continuous (A i)) (hH : ∀ i, ContDiff ℝ 1 (H i))
    (T : Matrix (Fin n) (Fin n) ℂ) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ openCube) :
    smearedGradient (traceCLM n) c A H (fun x => φ x • T) =
      -(∫ x in Icc (0 : Space) 1, φ x • (T * (∑ i, covD c A i (H i) x)).trace) := by
  have hz : ConstantOnFaces (fun x => φ x • T) 0 := by
    intro i y _
    have hv (r : ℝ) (hr : r = 0 ∨ r = 1) : φ (i.insertNth r y) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hh := hs h i trivial
      simp only [Fin.insertNth_apply_same] at hh
      rcases hr with rfl | rfl <;> norm_num at hh
    simp [hv 1 (Or.inr rfl), hv 0 (Or.inl rfl)]
  rw [matrix_covariant_integration_by_parts n c (u := fun x => φ x • T) hA hH ((hφ.of_le (by simp)).smul contDiff_const),
    faceFlux_zero_boundary _ _ hz, zero_sub]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  simp only [traceCLM_apply, Matrix.trace_mul_comm _ (φ x • T), smul_mul_assoc, Matrix.trace_smul]

/-- For a continuous connection and C¹ momenta, assume the covariant divergence
is traceless Hermitian on the cube. Its vanishing is equivalent to the vanishing
of the generator on smooth interior bumps in every traceless Hermitian direction. -/
theorem gauss_generator_iff {n : ℕ} (c : ℂ)
    {A H : Fin 3 → Space → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i, Continuous (A i)) (hH : ∀ i, ContDiff ℝ 1 (H i))
    (htr : ∀ x ∈ Icc 0 1, (∑ i, covD c A i (H i) x).trace = 0)
    (hherm : ∀ x ∈ Icc 0 1, (∑ i, covD c A i (H i) x).IsHermitian) :
    (∀ T : Matrix (Fin n) (Fin n) ℂ, T.trace = 0 → T.IsHermitian →
      ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ openCube →
        smearedGradient (traceCLM n) c A H (fun x => φ x • T) = 0) ↔
      ∀ x ∈ Icc 0 1, ∑ i, covD c A i (H i) x = 0 := by
  rw [← smeared_bulk_iff_pointwise _ (continuous_finsetSum _ fun i _ =>
    continuous_covD c hA i (hH i)) htr hherm]
  constructor <;> intro h T ht hh φ hd hk hs
  · have eqn := h T ht hh φ hd hk hs
    simpa only [generator_on_bump c hA hH T hd hs, neg_eq_zero] using eqn
  · rw [generator_on_bump c hA hH T hd hs, h T ht hh φ hd hk hs, neg_zero]

end Generators


section BoundaryWitness

open MeasureTheory T001_152 Matrix
open scoped Matrix.Norms.Operator

/-- A constant flux in the first coordinate in the third Pauli direction. -/
def constantFlux (i : Fin 3) (_ : Space) : Mat :=
  if i = 0 then pauli 0 0 1 else 0

/-- A traceless test generator whose value changes across the first pair of faces. -/
def boundaryTest (x : Space) : Mat := (x 0 : ℂ) • pauli 0 0 1

/-- With zero connection the constant field has zero covariant divergence, but the
smeared gradient pairing with the specified nonperiodic test is exactly two. -/
theorem boundary_charge_without_bulk (c : ℂ) :
    (∀ x, (∑ i, covD c (fun _ _ => 0) i (constantFlux i) x) = 0) ∧
    smearedGradient (traceCLM 2) c (fun _ _ => 0) constantFlux boundaryTest = 2 := by
  have bulk (x : Space) : (∑ i, covD c (fun _ _ => 0) i (constantFlux i) x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    change pd i (fun _ : Space => if i = 0 then pauli 0 0 1 else 0) x + _ = 0
    simp [pd_const]
  refine ⟨bulk, ?_⟩
  have htest : ContDiff ℝ 1 boundaryTest := by
    unfold boundaryTest
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)).smul contDiff_const
  rw [matrix_covariant_integration_by_parts 2 c (A := fun _ _ => 0) (H := constantFlux)
    (fun _ => continuous_const) (fun _ => contDiff_const) htest]
  have noBulk : smearedBulk (traceCLM 2) c (fun _ _ => 0) constantFlux boundaryTest = 0 := by
    simp [smearedBulk, bulk]
  rw [noBulk, sub_zero, faceFlux, Fin.sum_univ_three]
  norm_num [constantFlux, boundaryTest, Fin.insertNth_apply_same, pauli_sq, traceCLM_apply,
    Matrix.trace_one, Real.volume_Icc_pi, Measure.real]

end BoundaryWitness

section ConstantBoundaryWitness

open Matrix T001_152 MeasureTheory
open Complex (I)
open scoped ContDiff Matrix.Norms.Operator

/-- Only the second spatial component of the connection is nonzero. -/
def chargeConnection (i : Fin 3) (_ : Space) : Mat :=
  if i = 1 then pauli 1 0 0 else 0

/-- The first flux varies linearly across the box and the second is constant. -/
def chargeField (i : Fin 3) (x : Space) : Mat :=
  if i = 0 then ((-2 : ℝ) * x 0) • pauli 0 0 1 else if i = 1 then pauli 0 1 0 else 0

/-- The constant smearing has a nonzero boundary value. -/
def chargeTest (_ : Space) : Mat := pauli 0 0 1

/-- These fields take values in the traceless Hermitian generators. -/
theorem chargeFields_hermitian_traceless (i : Fin 3) (x : Space) :
    (chargeConnection i x).IsHermitian ∧ (chargeConnection i x).trace = 0 ∧
    (chargeField i x).IsHermitian ∧ (chargeField i x).trace = 0 ∧
    (chargeTest x).IsHermitian ∧ (chargeTest x).trace = 0 := by
  fin_cases i <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | apply Matrix.ext; intro j k; fin_cases j <;> fin_cases k <;>
        simp [chargeConnection, chargeField, chargeTest, pauli, conjTranspose_apply, Matrix.smul_apply, Complex.real_smul]
    | simp [chargeConnection, chargeField, chargeTest, pauli, trace_fin_two]

theorem chargeField_smooth (i : Fin 3) : ContDiff ℝ ∞ (chargeField i) := by
  fin_cases i
  · change ContDiff ℝ ∞ fun y : Space => ((-2 : ℝ) * y 0) • pauli 0 0 1
    fun_prop
  · exact contDiff_const
  · exact contDiff_const

/-- At coefficient `-i` the first-coordinate derivative cancels the second-coordinate
commutator. The cancellation holds pointwise on the whole ambient space. -/
theorem chargeField_gauss (x : Space) : (∑ i, covD (-I) chargeConnection i (chargeField i) x) = 0 := by
  have hd : pd 0 (chargeField 0) x = (-2 : ℝ) • pauli 0 0 1 := by
    refine pd_eq_of_line ((chargeField_smooth 0).differentiable (by simp) x) ?_
    simpa [chargeField, Function.update] using (((hasDerivAt_id (x 0)).const_mul (-2)).smul_const (pauli 0 0 1))
  have hd₁ : pd 1 (chargeField 1) x = 0 := pd_const 1 (pauli 0 1 0) x
  have hd₂ : pd 2 (chargeField 2) x = 0 := pd_const 2 0 x
  rw [Fin.sum_univ_three]
  simp only [covD, hd, hd₁, hd₂]
  ext j k
  fin_cases j <;> fin_cases k <;>
    norm_num [chargeConnection, chargeField, pauli, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, Complex.real_smul, Complex.I_mul_I] <;> ring_nf <;> norm_num [Complex.I_sq]

/-- A constant, traceless Hermitian smearing has charge `-4` even with the pointwise
Gauss equation satisfied. The net flux through the first pair of faces supplies the charge. -/
theorem constant_boundary_charge :
    ConstantOnFaces chargeTest (pauli 0 0 1) ∧
    faceFlux (traceCLM 2) chargeField chargeTest = -4 ∧
    smearedBulk (traceCLM 2) (-I) chargeConnection chargeField chargeTest = 0 ∧
    smearedGradient (traceCLM 2) (-I) chargeConnection chargeField chargeTest = -4 := by
  have hf : faceFlux (traceCLM 2) chargeField chargeTest = -4 := by
    rw [faceFlux, Fin.sum_univ_three]
    norm_num [chargeField, chargeTest, Fin.insertNth_apply_same, smul_mul_assoc, pauli_sq,
      traceCLM_apply, Matrix.trace_one, Real.volume_Icc_pi, Measure.real]
  have hb : smearedBulk (traceCLM 2) (-I) chargeConnection chargeField chargeTest = 0 := by
    simp [smearedBulk, chargeField_gauss]
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, hf, hb, ?_⟩
  rw [matrix_covariant_integration_by_parts 2 (-I) (A := chargeConnection) (fun _ => continuous_const)
    (fun i => (chargeField_smooth i).of_le (by simp)) (show ContDiff ℝ 1 chargeTest from contDiff_const),
    hf, hb, sub_zero]

end ConstantBoundaryWitness

section ConstantColorRotation

open Matrix T001_152
open Complex (I)
open scoped Matrix.Norms.Operator

/-- The spatially constant color rotation generated by the third Pauli matrix. -/
def chargeRotation (t : ℝ) (_ : Space) : Mat :=
  (Real.cos t : ℂ) • (1 : Mat) + (I * Real.sin t) • pauli 0 0 1

theorem chargeRotation_mem (t : ℝ) (x : Space) :
    chargeRotation t x ∈ specialUnitaryGroup (Fin 2) ℂ := by
  simpa [chargeRotation] using su2_mem (Real.cos t) (Real.sin t) 0 0 1
    (Real.cos_sq_add_sin_sq t) (by norm_num)

@[simp] theorem chargeRotation_zero (x : Space) : chargeRotation 0 x = 1 := by
  simp [chargeRotation]

theorem chargeRotation_pi_div_two_ne_one (x : Space) : chargeRotation (Real.pi / 2) x ≠ 1 := by
  intro h
  have he := congrArg (fun M : Mat => (M 0 0).re) h
  norm_num [chargeRotation, pauli] at he

theorem chargeRotation_tangent (x : Space) :
    HasDerivAt (fun t => chargeRotation t x) (I • pauli 0 0 1) 0 := by
  have hc := (Real.hasDerivAt_cos 0).ofReal_comp.smul_const (1 : Mat)
  have hs := ((Real.hasDerivAt_sin 0).ofReal_comp.const_mul I).smul_const (pauli 0 0 1)
  simpa [chargeRotation, Pi.add_def] using! hc.add hs

/-- With the parameter reversed, the infinitesimal action of the constant rotation on
a connection component is the commutator with coefficient `-i`. -/
theorem chargeRotation_reverse_adjoint_tangent (M : Mat) (x : Space) :
    HasDerivAt (fun t => Ring.inverse (chargeRotation (-t) x) * M * chargeRotation (-t) x)
      ((-I) • (M * pauli 0 0 1 - pauli 0 0 1 * M)) 0 := by
  have hu : HasDerivAt (fun t => chargeRotation (-t) x) (-(I • pauli 0 0 1)) 0 := by
    simpa [Function.comp_def] using!
      (chargeRotation_tangent x).scomp_of_eq (0 : ℝ) (hasDerivAt_neg 0) (by simp)
  have hi : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ Mat 1 1) (chargeRotation (-(0 : ℝ)) x) := by
    simpa using! hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Matˣ)
  have hv : HasDerivAt (fun t => Ring.inverse (chargeRotation (-t) x)) (I • pauli 0 0 1) 0 := by
    simpa [ContinuousLinearMap.mulLeftRight_apply] using! hi.comp_hasDerivAt 0 hu
  simpa [Pi.mul_def, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, sub_eq_add_neg,
    add_comm] using!
    (hv.mul_const M).mul hu

end ConstantColorRotation

section Variation

local notation "X" => (Fin 3 → ℝ)
local notation "Q" => (Icc (0 : X) 1)

/-- On the cube, joint continuity of a path's derivative supplies a common
integrable bound in a neighbourhood of zero. -/
theorem hasDerivAt_cubeIntegral (F D : ℝ → X → ℂ)
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hline : ∀ x t, HasDerivAt (fun s => F s x) (D t x) t) :
    HasDerivAt (fun t => ∫ x in Q, F t x) (∫ x in Q, D 0 x) 0 := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1 : ℝ) 1 ×ˢ Q)).bddAbove_image hD.norm.continuousOn
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict Q) (F := F) (F' := D) (bound := fun _ => B) (x₀ := (0 : ℝ))
    (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (hF.uncurry_left t).aestronglyMeasurable)
    ((hF.uncurry_left 0).integrableOn_Icc)
    ((hD.uncurry_left 0).aestronglyMeasurable) ?_
    ((continuous_const : Continuous (fun _ : X => B)).integrableOn_Icc)
    (Eventually.of_forall fun x t _ => hline x t)).2
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
  intro t ht
  exact hB (mem_image_of_mem _ (show (t,x) ∈ Icc (-1 : ℝ) 1 ×ˢ Q from ⟨ht,hx⟩))

/-- The first variation of an integral of a local density.  Its differential is evaluated
only in the field variables, since the spatial argument is fixed along the variation.
Continuity of the fields and joint C¹ regularity of the density give a common integrable
bound on the parameter interval [-1,1] and the closed cube. -/
theorem firstVariation_localDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : X × E → ℂ) (A H : X → E) (hρ : ContDiff ℝ 1 ρ)
    (hA : Continuous A) (hH : Continuous H) :
    HasDerivAt (fun t : ℝ => ∫ x in Q, ρ (x, A x + t • H x))
      (∫ x in Q, fderiv ℝ ρ (x, A x) (0, H x)) 0 := by
  let p (z : ℝ × X) : X × E := (z.2, A z.2 + z.1 • H z.2)
  let v (z : ℝ × X) : X × E := (0, H z.2)
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hv : Continuous v := by dsimp [v]; fun_prop
  have hD := (hρ.continuous_fderiv_apply (by decide)).comp (hp.prodMk hv)
  have hl (x : X) (t : ℝ) : HasDerivAt (fun s => ρ (p (s,x)))
      (fderiv ℝ ρ (p (t,x)) (v (t,x))) t := by
    have hu : HasDerivAt (fun s : ℝ => A x + s • H x) (H x) t := by
      simpa using ((hasDerivAt_id t).smul_const (H x)).const_add (A x)
    have hpair := (hasDerivAt_const t x).prodMk hu
    exact (hρ.differentiable (by decide) (p (t,x))).hasFDerivAt.comp_hasDerivAt t hpair
  have hi := hasDerivAt_cubeIntegral (fun t x => ρ (p (t,x)))
    (fun t x => fderiv ℝ ρ (p (t,x)) (v (t,x))) (hρ.continuous.comp hp) hD hl
  simpa [p,v] using hi

/-- Pair the spatial Dirac kernel against two tests. The spatial and colour Kronecker
factors select the same component, and the Dirac measure evaluates the second test at
the point of the first. Continuous tests have integrable product on the closed cube. -/
theorem dirac_commutator_pairing {n : ℕ} (a b : Fin n) (i j : Fin 3)
    (g h : X → ℂ) (hg : Continuous g) (hh : Continuous h) :
    IntegrableOn (fun x => g x * h x) Q ∧
    (∫ x in Q, ∫ y, (if a = b ∧ i = j then Complex.I else 0) * (g x * h y)
      ∂Measure.dirac x) =
    (if a = b ∧ i = j then Complex.I else 0) * ∫ x in Q, g x * h x := by
  exact ⟨(hg.mul hh).integrableOn_Icc, by simp only [integral_dirac, integral_const_mul]⟩

/-- The smeared coordinate along a line in configuration space. -/
def smearedCoordinateLine (A g u : X → ℂ) (t : ℝ) : ℂ :=
  ∫ x in Q, g x * (A x + t • u x)

/-- A momentum acting on a wave functional restricted to a line at the base field.
The complex number v is the value of its multiplicative shift at that field. -/
def shiftedLineMomentum (v : ℂ) (ψ : ℝ → ℂ) : ℂ :=
  -Complex.I * deriv ψ 0 + v * ψ 0

/-- On differentiable restrictions of wave functionals to one field line, the commutator
of a smeared coordinate and shifted momentum acts by the Dirac pairing. -/
theorem smearedCoordinate_shiftedMomentum {n : ℕ} (a b : Fin n) (i j : Fin 3)
    (A g h : X → ℂ) (hA : Continuous A) (hg : Continuous g) (hh : Continuous h)
    (ψ : ℝ → ℂ) (hψ : DifferentiableAt ℝ ψ 0) (v : ℂ) :
    let M := smearedCoordinateLine A g (if a = b ∧ i = j then h else 0)
    M 0 * shiftedLineMomentum v ψ - shiftedLineMomentum v (fun t => M t * ψ t) =
      (∫ x in Q, ∫ y, (if a = b ∧ i = j then Complex.I else 0) * (g x * h y)
        ∂Measure.dirac x) * ψ 0 := by
  let u : X → ℂ := if a = b ∧ i = j then h else 0
  let M := smearedCoordinateLine A g u
  change M 0 * shiftedLineMomentum v ψ - shiftedLineMomentum v (fun t => M t * ψ t) = _
  have hu : Continuous u := by by_cases e : a = b ∧ i = j <;> simp [u, e, hh, continuous_zero]
  have hM : HasDerivAt M (∫ x in Q, g x * u x) 0 := by
    have line : M = fun t => (∫ x in Q, g x * A x) + t • (∫ x in Q, g x * u x) := by
      funext t
      simp only [M, smearedCoordinateLine, mul_add, mul_smul_comm]
      have h₁ : IntegrableOn (fun x => g x * A x) Q := (hg.mul hA).integrableOn_Icc
      have h₂ : IntegrableOn (fun x => t • (g x * u x)) Q :=
        ((hg.mul hu).const_smul t).integrableOn_Icc
      rw [integral_add h₁ h₂, integral_smul]
    rw [line]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (∫ x in Q, g x * u x)).const_add
      (∫ x in Q, g x * A x)
  rw [(dirac_commutator_pairing a b i j g h hg hh).2]
  have hprod : deriv (fun t => M t * ψ t) 0 =
      (∫ x in Q, g x * u x) * ψ 0 + M 0 * deriv ψ 0 := (hM.mul hψ.hasDerivAt).deriv
  simp only [shiftedLineMomentum, hprod]
  by_cases e : a = b ∧ i = j <;> simp [u,e] <;> ring

end Variation


section SourceForms

open MeasureTheory T001_152 Set

/-- If the momentum convention is gΠ = J with real nonzero g, the printed
prefactor 1/g multiplying the Π pairing gives the J pairing divided by g². -/
theorem momentum_normalization {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (τ : R →L[ℂ] ℂ) (c : ℂ) {g : ℝ} (hg : g ≠ 0)
    (A P J : Fin 3 → Space → R) (u : Space → R)
    (hJ : ∀ i x, (g : ℂ) • P i x = J i x) :
    (1 / (g : ℂ)) * smearedGradient τ c A P u = smearedGradient τ c A J u / (g : ℂ)^2 := by
  have eqn : smearedGradient τ c A J u = (g : ℂ) * smearedGradient τ c A P u := by
    simp only [smearedGradient, ← hJ, smul_mul_assoc, map_smul, smul_eq_mul,
      ← Finset.mul_sum, integral_const_mul]
  rw [eqn]
  field_simp [show (g : ℂ) ≠ 0 by exact_mod_cast hg]

/-- First directional variation of a smooth local density along the covariant
gradient of a C¹ generator. The cube carries Lebesgue measure. -/
theorem firstVariation_covariant {n : ℕ} (c : ℂ)
    (ρ : Space × (Fin 3 → Matrix (Fin n) (Fin n) ℂ) → ℂ)
    (A : Fin 3 → Space → Matrix (Fin n) (Fin n) ℂ) (u : Space → Matrix (Fin n) (Fin n) ℂ)
    (hρ : ContDiff ℝ 1 ρ) (hA : ∀ i, Continuous (A i)) (hu : ContDiff ℝ 1 u) :
    HasDerivAt (fun t : ℝ => ∫ x in Icc (0 : Space) 1,
      ρ (x, (fun i => A i x) + t • fun i => covD c A i u x))
      (∫ x in Icc (0 : Space) 1, fderiv ℝ ρ (x, fun i => A i x) (0, fun i => covD c A i u x)) 0 :=
  firstVariation_localDensity ρ _ _ hρ (continuous_pi hA)
    (continuous_pi fun i => continuous_covD c hA i hu)

end SourceForms

def gauss_generator_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-15"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_168.gauss_generator_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 596
    lineEnd := 599
    latexLabel := some "eq:Gauss:law"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def matrix_covariant_integration_by_parts_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_168.matrix_covariant_integration_by_parts"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 603
    lineEnd := 610
    latexLabel := some "Q:Omega"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def smearedCoordinate_shiftedMomentum_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_168.smearedCoordinate_shiftedMomentum"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 120
    lineEnd := 123
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def covariant_integration_by_parts_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_168.covariant_integration_by_parts"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 125
    lineEnd := 129
    latexLabel := some "eq:gauge:invariance:state"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end

end LeanHEP.Topics.StrongCP.Extensions.T001_168
