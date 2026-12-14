/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# A periodic test of the finite gauge rule (T001-29)

Ai:2024vfa (arXiv:2403.00747v1), `torus.tex` L194–195, L204, L239–260,
L373–378 and L389. See ANOM-001-09. The orientation is dx ∧ dy ∧ dz.
The mixed rule has the conjugation of L253 with the derivative of L204.
The corrected rule uses L204 throughout. The winding normalization and
Chern–Simons density are from L241 and L248.

Signed by @philip-soerensen-physics | model GPT-6.3-Astra | effort max.
-/
namespace LeanHEP.Topics.StrongCP.PeriodicPauli

open Real Matrix MeasureTheory
open Complex (I)

noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Components in x,y,z for one-forms and yz,zx,xy for two-forms. -/
abbrev Form := Mat × Mat × Mat

def wedge (A B : Form) : Form :=
  (A.2.1 * B.2.2 - A.2.2 * B.2.1, A.2.2 * B.1 - A.1 * B.2.2,
    A.1 * B.2.1 - A.2.1 * B.1)

/-- Coefficient of the positive volume form in tr(A ∧ D). -/
def pair (A D : Form) : ℂ :=
  trace (A.1 * D.1) + trace (A.2.1 * D.2.1) + trace (A.2.2 * D.2.2)

def cube (A : Form) := pair A (wedge A A)

def cs (A D : Form) := pair A D - 2 * I / 3 * cube A

/-- A traceless matrix, with the two off-diagonal entries kept separate.
The Pauli basis is P 0 1 1, P 0 (-I) I, P 1 0 0. -/
def P (d b c : ℂ) : Mat := !![d, b; c, -d]

theorem trace_pair (a b c d e g : ℂ) :
    trace (P a b c * P d e g) = 2 * a * d + b * g + c * e := by
  simp [P, trace_fin_two]
  ring

/-- The diagonal SU(2) element exp(i t σ₃). -/
def phase (t : ℝ) : ℂ := Complex.exp (t * I)

def U (t : ℝ) : Mat := !![phase t, 0; 0, phase (-t)]

theorem phase_cancel (t : ℝ) : phase t * phase (-t) = 1 := by
  simp [phase, ← Complex.exp_add]

theorem phase_double (t : ℝ) : phase (2 * t) = phase t * phase t := by
  rw [two_mul]
  simp [phase, add_mul, Complex.exp_add]

theorem U_inv (t : ℝ) : U t * U (-t) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, phase_cancel, mul_comm (phase (-t))]

theorem U_su (t : ℝ) : U t ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have hu : star (U t) = U (-t) := by
    change (U t)ᴴ = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, conjTranspose_apply, phase,
      ← Complex.exp_conj]
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, hu, U_inv]
  simp [U, det_fin_two, phase_cancel]

/-- Matrix differentiation is entrywise along a coordinate line. -/
def md (g : ℝ → Mat) (x : ℝ) : Mat := Matrix.of fun i j => deriv (fun s => g s i j) x

theorem md_P {a b c : ℝ → ℂ} {a' b' c' : ℂ} {t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) :
    md (fun x => P (a x) (b x) (c x)) t = P a' b' c' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [md, P, ha.deriv, hb.deriv, hc.deriv]

theorem phase_deriv {g : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt g a t) :
    HasDerivAt (fun x => phase (g x)) (phase (g t) * (a * I)) t :=
  (h.ofReal_comp.mul_const I).cexp

theorem log_deriv {g : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt g a t) :
    U (-(g t)) * md (fun x => U (g x)) t = P (a * I) 0 0 := by
  have h₁ := (phase_deriv h).deriv
  have h₂ := (phase_deriv h.neg).deriv
  simp only [Pi.neg_apply] at h₂
  have h₃ : phase (-(g t)) * phase (g t) = 1 := by rw [mul_comm, phase_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, md, P, Matrix.mul_apply, Fin.sum_univ_two,
    h₁, h₂, ← mul_assoc, phase_cancel, h₃]

def f (x y z : ℝ) := sin x * sin y * sin z
def fx (x y z : ℝ) := cos x * sin y * sin z
def fy (x y z : ℝ) := sin x * cos y * sin z
def fz (x y z : ℝ) := sin x * sin y * cos z

def A (l p : ℝ) : Form := (0, P 0 (l * p) (l * p), P 0 (-I) I)

def L (p q r : ℝ) : Form := (P (p * I) 0 0, P (q * I) 0 0, P (r * I) 0 0)

/-- k = 1 is the printed rule, k = -1 is the earlier transition.
Here t = f and (p,q,r) = ∇f. -/
def B (k l t p q r : ℝ) : Form :=
  let u := phase (2 * k * t)
  let v := phase (-(2 * k * t))
  (P (-p) 0 0, P (-q) (l * p * u) (l * p * v), P (-r) (-I * u) (I * v))

def adj (V W : Mat) (X : Form) : Form :=
  (V * X.1 * W, V * X.2.1 * W, V * X.2.2 * W)

theorem conjugate_P (t : ℝ) (b c : ℂ) :
    U t * P 0 b c * U (-t) = P 0 (b * phase (2*t)) (c * phase (-(2*t))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, P, phase_double, ← mul_neg] <;> ring

theorem finite_rule (k l t p q r : ℝ) :
    B k l t p q r = adj (U (k * t)) (U (-(k * t))) (A l p) + I • L p q r := by
  simp only [B, adj, A, L, mul_zero, zero_mul, conjugate_P, mul_assoc (2 : ℝ)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, mul_left_comm I, Complex.I_mul_I]

theorem winding_density (p q r : ℝ) : cube (L p q r) = 0 := by
  simp [cube, pair, wedge, L, P, trace_fin_two]

def potential (k l x y z : ℝ) : Form :=
  B k l (f x y z) (fx x y z) (fy x y z) (fz x y z)

def exterior (F : ℝ → ℝ → ℝ → Form) (x y z : ℝ) : Form :=
  (md (fun s => (F x s z).2.2) y - md (fun s => (F x y s).2.1) z,
   md (fun s => (F x y s).1) z - md (fun s => (F s y z).2.2) x,
   md (fun s => (F s y z).2.1) x - md (fun s => (F x s z).1) y)

theorem df (x y z : ℝ) :
    HasDerivAt (fun s => f s y z) (fx x y z) x ∧
    HasDerivAt (fun s => f x s z) (fy x y z) y ∧
    HasDerivAt (fun s => f x y s) (fz x y z) z :=
  ⟨((hasDerivAt_sin x).mul_const _).mul_const _,
   ((hasDerivAt_sin y).const_mul _).mul_const _, (hasDerivAt_sin z).const_mul _⟩

theorem left_form (x y z : ℝ) :
    let V := U (-(f x y z))
    (V * md (fun s => U (f s y z)) x, V * md (fun s => U (f x s z)) y,
      V * md (fun s => U (f x y s)) z) = L (fx x y z) (fy x y z) (fz x y z) := by
  obtain ⟨hx, hy, hz⟩ := df x y z
  simp only [log_deriv hx, log_deriv hy, log_deriv hz, L]

theorem dBx {p : ℝ → ℝ} {a s : ℝ} (hp : HasDerivAt p a s) :
    md (fun x => P (-(p x : ℂ)) 0 0) s = P (-a) 0 0 :=
  md_P hp.ofReal_comp.neg (hasDerivAt_const _ _) (hasDerivAt_const _ _)

theorem dBy (k l : ℝ) {t p q : ℝ → ℝ} {a b c s : ℝ}
    (ht : HasDerivAt t a s) (hp : HasDerivAt p b s) (hq : HasDerivAt q c s) :
    let u := phase (2 * k * t s)
    let v := phase (-(2 * k * t s))
    md (fun x => P (-q x) (l * (p x : ℂ) * phase (2 * k * t x))
      (l * (p x : ℂ) * phase (-(2 * k * t x)))) s =
      P (-c) (l * (b : ℂ) * u + l * (p s : ℂ) * (u * (↑(2 * k * a) * I)))
        (l * (b : ℂ) * v + l * (p s : ℂ) * (v * (↑(-(2 * k * a)) * I))) :=
  md_P hq.ofReal_comp.neg
    ((hp.ofReal_comp.const_mul (l : ℂ)).mul (phase_deriv (ht.const_mul (2*k))))
    ((hp.ofReal_comp.const_mul (l : ℂ)).mul (phase_deriv (ht.const_mul (2*k)).neg))

theorem dBz (k : ℝ) {t r : ℝ → ℝ} {a c s : ℝ}
    (ht : HasDerivAt t a s) (hr : HasDerivAt r c s) :
    md (fun x => P (-r x) (-I * phase (2 * k * t x)) (I * phase (-(2 * k * t x)))) s =
      P (-c) (-I * (phase (2*k*t s) * (↑(2*k*a) * I)))
        (I * (phase (-(2*k*t s)) * (↑(-(2*k*a)) * I))) :=
  md_P hr.ofReal_comp.neg
    ((phase_deriv (ht.const_mul (2*k))).const_mul (-I))
    ((phase_deriv (ht.const_mul (2*k)).neg).const_mul I)

/-- The diagonal phases cancel in the cubic coefficient. -/
theorem cubic_coeff (k l t p q r : ℝ) :
    cube (B k l t p q r) = -12 * I * l * p^2 := by
  simp [cube, pair, wedge, B, P, trace_fin_two]
  linear_combination (-12 * I * l * p^2) * phase_cancel (2*k*t)

theorem derivative_coeff (k l x y z : ℝ) :
    pair (potential k l x y z) (exterior (potential k l) x y z) =
      -8 * k * l * (fx x y z : ℂ)^2 := by
  obtain ⟨hx, hy, hz⟩ := df x y z
  have hxx : HasDerivAt (fun s => fx s y z) (-sin x * sin y * sin z) x :=
    ((hasDerivAt_cos x).mul_const _).mul_const _
  have hxy : HasDerivAt (fun s => fx x s z) (cos x * cos y * sin z) y :=
    ((hasDerivAt_sin y).const_mul _).mul_const _
  have hyx : HasDerivAt (fun s => fy s y z) (cos x * cos y * sin z) x :=
    ((hasDerivAt_sin x).mul_const _).mul_const _
  have hxz : HasDerivAt (fun s => fx x y s) (cos x * sin y * cos z) z :=
    (hasDerivAt_sin z).const_mul _
  have hzx : HasDerivAt (fun s => fz s y z) (cos x * sin y * cos z) x :=
    ((hasDerivAt_sin x).mul_const _).mul_const _
  have hyz : HasDerivAt (fun s => fy x y s) (sin x * cos y * cos z) z :=
    (hasDerivAt_sin z).const_mul _
  have hzy : HasDerivAt (fun s => fz x s z) (sin x * cos y * cos z) y :=
    ((hasDerivAt_sin y).const_mul _).mul_const _
  simp only [exterior, potential, B, dBx hxy, dBx hxz, dBy k l hx hxx hyx,
    dBy k l hz hxz hyz, dBz k hx hzx, dBz k hy hzy, pair, mul_sub, trace_sub,
    trace_pair]
  push_cast
  let c : ℂ := 8 * k * l * (fx x y z : ℂ)^2
  linear_combination c * I^2 * phase_cancel (2*k*f x y z) + c * Complex.I_sq

theorem density (k l x y z : ℝ) :
    cs (potential k l x y z) (exterior (potential k l) x y z) =
      ↑(-8 * (k + 1) * l * fx x y z ^ 2 : ℝ) := by
  rw [cs, derivative_coeff, potential, cubic_coeff]
  push_cast
  linear_combination (8 * l * (fx x y z : ℂ)^2) * Complex.I_sq

def initial (l x y z : ℝ) : Form := A l (fx x y z)

theorem md_const (M : Mat) (x : ℝ) : md (fun _ => M) x = 0 := by
  ext i j
  simp [md]

theorem initial_density (l x y z : ℝ) :
    cs (initial l x y z) (exterior (initial l) x y z) = 0 := by
  have hp : HasDerivAt (fun s => fx s y z) (-sin x * sin y * sin z) x :=
    ((hasDerivAt_cos x).mul_const _).mul_const _
  have hb := hp.ofReal_comp.const_mul (l : ℂ)
  have he := md_P (hasDerivAt_const x (0 : ℂ)) hb hb
  simp only [cs, cube, pair, exterior, initial, A, he, md_const, wedge, zero_mul, mul_zero,
    sub_zero, sub_self, trace_zero, zero_add, add_zero]
  simp [P, trace_fin_two]

def periodic {α : Type*} (F : ℝ → ℝ → ℝ → α) : Prop :=
  ∀ x y z, F (x + 2*π) y z = F x y z ∧ F x (y + 2*π) z = F x y z ∧
    F x y (z + 2*π) = F x y z

theorem periodic_data {α : Type*} (G : ℝ → ℝ → ℝ → ℝ → α) :
    periodic (fun x y z => G (f x y z) (fx x y z) (fy x y z) (fz x y z)) := by
  intro x y z
  simp [f, fx, fy, fz]

theorem periodic_fields (l k : ℝ) :
    periodic (fun x y z => U (f x y z)) ∧ periodic (initial l) ∧ periodic (potential k l) :=
  ⟨periodic_data (fun t _ _ _ => U t), periodic_data (fun _ p _ _ => A l p),
   periodic_data (B k l)⟩

theorem boundary (x y z : ℝ)
    (h : x = 0 ∨ x = 2*π ∨ y = 0 ∨ y = 2*π ∨ z = 0 ∨ z = 2*π) :
    U (f x y z) = 1 := by
  have hf : f x y z = 0 := by
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [f]
  rw [hf]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, phase]

/-- On the face y = 0, the periodic map U(sin x) can vary. -/
theorem periodic_nonconstant :
    periodic (fun x _ _ => U (sin x)) ∧ U (sin 0) ≠ U (sin (π/2)) := by
  refine ⟨fun x y z => by simp, ?_⟩
  intro h
  have h₀ := congrArg (fun M : Mat => (M 0 0).im) h
  simp [U, phase, Complex.exp_im] at h₀
  have h₁ := Real.sin_pos_of_pos_of_lt_pi (show (0:ℝ) < 1 by norm_num) (by linarith [Real.pi_gt_three])
  linarith

theorem integral_fx_sq :
    (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, ∫ z in (0:ℝ)..2*π, fx x y z ^ 2) = π^3 := by
  simp only [fx, mul_pow, intervalIntegral.integral_const_mul, integral_sin_sq,
    sin_two_pi, sin_zero, intervalIntegral.integral_mul_const, integral_cos_sq]
  ring

def volumeIntegral (g : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, ∫ z in (0:ℝ)..2*π, g x y z

def W (F : ℝ → ℝ → ℝ → Form) :=
  volumeIntegral (fun x y z => cs (F x y z) (exterior F x y z)) / (8 * (π : ℂ)^2)

theorem initial_zero (l : ℝ) : W (initial l) = 0 := by
  simp [W, volumeIntegral, initial_density]

theorem winding_zero :
    volumeIntegral (fun x y z => cube (L (fx x y z) (fy x y z) (fz x y z))) /
      (24 * (π : ℂ)^2) = 0 := by
  simp [volumeIntegral, winding_density]

/-- The shift for all amplitudes and conjugation exponents. -/
theorem shift (k l : ℝ) :
    W (potential k l) - W (initial l) = -(k + 1 : ℂ) * π * l := by
  rw [initial_zero, sub_zero, W, volumeIntegral]
  simp only [density, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    integral_fx_sq]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem counterexample :
    let l := 1 / (4 * π)
    W (potential 1 l) - W (initial l) = -1 / 2 ∧
    W (potential (-1) l) - W (initial l) = 0 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [shift]
  push_cast
  constructor <;> field_simp <;> ring

section Transgression

/-! The calculation below is pointwise. Products and traces are concrete
matrix operations. dX and dL are related to the input derivatives by the
Leibniz and Maurer–Cartan formulas in the transition convention. -/

variable (X Y Z : Form) (c : ℂ)

theorem pair_add_left : pair (X + Y) Z = pair X Z + pair Y Z := by
  simp [pair, add_mul, trace_add]
  ring

theorem pair_add_right : pair X (Y + Z) = pair X Y + pair X Z := by
  simp [pair, mul_add, trace_add]
  ring

theorem pair_sub_right : pair X (Y - Z) = pair X Y - pair X Z := by
  simp [pair, mul_sub, trace_sub]
  ring

theorem pair_smul_left : pair (c • X) Z = c * pair X Z := by
  simp [pair, trace_smul, mul_add]

theorem pair_smul_right : pair X (c • Z) = c * pair X Z := by
  simp [pair, trace_smul, mul_add]

theorem wedge_add_left : wedge (X + Y) Z = wedge X Z + wedge Y Z := by
  simp [wedge, add_mul, sub_add_sub_comm, Prod.mk_add_mk]

theorem wedge_add_right : wedge X (Y + Z) = wedge X Y + wedge X Z := by
  simp [wedge, mul_add, sub_add_sub_comm, Prod.mk_add_mk]

theorem wedge_smul_left : wedge (c • X) Z = c • wedge X Z := by
  simp [wedge, smul_sub, Prod.smul_mk]

theorem wedge_smul_right : wedge X (c • Z) = c • wedge X Z := by
  simp [wedge, smul_sub, Prod.smul_mk]

/-- Graded cyclicity for three one-forms, directly from matrix trace. -/
theorem cyclic : pair X (wedge Y Z) = pair Y (wedge Z X) := by
  simp only [pair, wedge, mul_sub, trace_sub]
  rw [trace_mul_cycle' Y.1 Z.2.1 X.2.2, trace_mul_cycle' Y.1 Z.2.2 X.2.1,
      trace_mul_cycle' Y.2.1 Z.2.2 X.1, trace_mul_cycle' Y.2.1 Z.1 X.2.2,
      trace_mul_cycle' Y.2.2 Z.1 X.2.1, trace_mul_cycle' Y.2.2 Z.2.1 X.1]
  ring

variable {V W : Mat}

theorem adj_mul (h : W * V = 1) (a b : Mat) :
    V * a * W * (V * b * W) = V * (a * b) * W := by
  simp only [mul_assoc, ← mul_assoc W V, h, one_mul]

theorem adj_pair (h : W * V = 1) (a b : Mat) :
    trace (V * a * W * (V * b * W)) = trace (a * b) := by
  rw [adj_mul h, trace_mul_cycle, h, one_mul]

theorem pair_invariant (h : W * V = 1) :
    pair (adj V W X) (adj V W Y) = pair X Y := by
  simp only [pair, adj, adj_pair h]

theorem cube_invariant (h : W * V = 1) :
    cube (adj V W X) = cube X := by
  have hw : wedge (adj V W X) (adj V W X) = adj V W (wedge X X) := by
    simp only [wedge, adj, adj_mul h, mul_sub, sub_mul]
  rw [cube, hw, pair_invariant _ _ h, cube]

theorem cube_sum :
    cube (X + I • Y) =
      cube X + 3 * I * pair Y (wedge X X) - 3 * pair X (wedge Y Y) - I * cube Y := by
  simp only [cube, wedge_add_left, wedge_add_right, wedge_smul_left, wedge_smul_right,
    pair_add_left, pair_add_right, pair_smul_left, pair_smul_right]
  rw [cyclic X X Y, cyclic X Y X, cyclic Y Y X, cyclic Y X Y]
  linear_combination (3 * pair X (wedge Y Y) + I * pair Y (wedge Y Y)) * Complex.I_sq

theorem cs_conjugate (h : W * V = 1) (L₀ D : Form)
    (hX : X = adj V W Z) (hD : D = adj V W Y - wedge L₀ X - wedge X L₀) :
    cs X D - cs Z Y = -2 * pair L₀ (wedge X X) := by
  rw [cs, cs, hD, pair_sub_right, pair_sub_right, cyclic X X L₀,
    cyclic X L₀ X, hX, cube_invariant _ h, pair_invariant _ _ h]
  ring

/-- The exterior derivative of tr(X ∧ Y) by the graded product rule. -/
def exactTerm (X Y DX DY : Form) := pair Y DX - pair X DY

theorem transgression {A D X Y DX DY : Form}
    (h : W * V = 1) (hX : X = adj V W A)
    (hdX : DX = adj V W D - wedge Y X - wedge X Y)
    (hdY : DY = -wedge Y Y) :
    cs (X + I • Y) (DX + I • DY) - cs A D =
      cube Y / 3 + I * exactTerm X Y DX DY := by
  have hc := cs_conjugate X D A h Y DX hX hdX
  rw [← sub_add_sub_cancel _ (cs X DX) _, hc, cs, cs, cube_sum, exactTerm, hdY,
    pair_add_left, pair_add_right, pair_add_right, pair_smul_left, pair_smul_left,
    pair_smul_right, pair_smul_right]
  have hneg (T : Form) : pair T (-wedge Y Y) = -pair T (wedge Y Y) := by
    simp [pair]
    ring
  rw [hneg, hneg]
  unfold cube
  linear_combination (-2 * pair Y (wedge X X) - pair Y (wedge Y Y) / 3) * Complex.I_sq

open scoped Matrix.Norms.Operator

abbrev Space := Fin 3 → ℝ
abbrev Tangent := Space →L[ℝ] Form

def curl (J : Tangent) : Form :=
  ((J (Pi.single 1 1)).2.2 - (J (Pi.single 2 1)).2.1,
   (J (Pi.single 2 1)).1 - (J (Pi.single 0 1)).2.2,
   (J (Pi.single 0 1)).2.1 - (J (Pi.single 1 1)).1)

/-- The three components of tr(X ∧ Y) in yz,zx,xy order. -/
def flux (X Y : Form) : Fin 3 → ℂ :=
  ![trace (wedge X Y).1, trace (wedge X Y).2.1, trace (wedge X Y).2.2]

theorem flux_transition : flux (adj V W X) Y = flux X (adj W V Y) := by
  have ht (a b : Mat) : trace (V * a * W * b) = trace (a * (W * b * V)) := by
    rw [mul_assoc, mul_assoc, trace_mul_comm V, mul_assoc, mul_assoc]
  simp only [flux, wedge, adj, trace_sub, ht]

def div (J : Space →L[ℝ] (Fin 3 → ℂ)) := ∑ i, J (Pi.single i 1) i

def productTraceJac (a b : Mat) (da db : Space →L[ℝ] Mat) : Space →L[ℝ] ℂ :=
  (traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.comp (a • db + MulOpposite.op b • da)

theorem productTraceJac_apply (a b : Mat) (da db : Space →L[ℝ] Mat) (v : Space) :
    productTraceJac a b da db v = trace (a * db v) + trace (b * da v) := by
  change trace (a * db v + da v * b) = _
  rw [trace_add, trace_mul_comm (da v)]

theorem trace_deriv {a b : Space → Mat} {da db : Space →L[ℝ] Mat} {x : Space}
    (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x) :
    HasFDerivAt (fun z => trace (a z * b z)) (productTraceJac (a x) (b x) da db) x :=
  (traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp x (ha.mul' hb)

theorem trace_difference_direction {a b c d : Space → Mat}
    {da db dc dd : Space →L[ℝ] Mat} {x : Space}
    (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x)
    (hc : HasFDerivAt c dc x) (hd : HasFDerivAt d dd x) (v : Space) :
    fderiv ℝ (fun z => trace (a z * b z - c z * d z)) x v =
      (trace (a x * db v) + trace (b x * da v)) -
      (trace (c x * dd v) + trace (d x * dc v)) := by
  have ht := (trace_deriv ha hb).sub (trace_deriv hc hd)
  simp only [trace_sub, ← Pi.sub_def]
  rw [ht.fderiv]
  exact congrArg₂ (· - ·) (productTraceJac_apply _ _ _ _ v) (productTraceJac_apply _ _ _ _ v)

theorem pair_curl_expansion (X Y a b c d e g : Form) :
    (trace (X.2.1 * d.2.2) + trace (Y.2.2 * a.2.1) -
      (trace (X.2.2 * d.2.1) + trace (Y.2.1 * a.2.2))) +
    (trace (X.2.2 * e.1) + trace (Y.1 * b.2.2) -
      (trace (X.1 * e.2.2) + trace (Y.2.2 * b.1))) +
    (trace (X.1 * g.2.1) + trace (Y.2.1 * c.1) -
      (trace (X.2.1 * g.1) + trace (Y.1 * c.2.1))) =
    exactTerm X Y (b.2.2 - c.2.1, c.1 - a.2.2, a.2.1 - b.1)
      (e.2.2 - g.2.1, g.1 - d.2.2, d.2.1 - e.1) := by
  simp only [exactTerm, pair, mul_sub, trace_sub]
  ring

/-- The signed product rule is the actual divergence, verified by real
differentiation of each complex matrix product and trace. -/
theorem div_flux {X Y : Space → Form} {DX DY : Tangent} {x : Space}
    (hX : HasFDerivAt X DX x) (hY : HasFDerivAt Y DY x) :
    ∃ J : Space →L[ℝ] (Fin 3 → ℂ),
      HasFDerivAt (fun z => flux (X z) (Y z)) J x ∧
      div J = exactTerm (X x) (Y x) (curl DX) (curl DY) := by
  have h₀ := (trace_deriv hX.snd.fst hY.snd.snd).sub (trace_deriv hX.snd.snd hY.snd.fst)
  have h₁ := (trace_deriv hX.snd.snd hY.fst).sub (trace_deriv hX.fst hY.snd.snd)
  have h₂ := (trace_deriv hX.fst hY.snd.fst).sub (trace_deriv hX.snd.fst hY.fst)
  let J : Space →L[ℝ] (Fin 3 → ℂ) :=
    ContinuousLinearMap.pi fun i => fderiv ℝ (fun z => flux (X z) (Y z) i) x
  refine ⟨J, hasFDerivAt_pi.mpr ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [J, flux, wedge, trace_sub, ← Pi.sub_def] using h₀.differentiableAt.hasFDerivAt
    · simpa [J, flux, wedge, trace_sub, ← Pi.sub_def] using h₁.differentiableAt.hasFDerivAt
    · simpa [J, flux, wedge, trace_sub, ← Pi.sub_def] using h₂.differentiableAt.hasFDerivAt
  · have eval (i : Fin 3) (v : Space) :
        J v i = fderiv ℝ (fun z => flux (X z) (Y z) i) x v := rfl
    simp only [div, Fin.sum_univ_three, eval]
    have t₀ := trace_difference_direction hX.snd.fst hY.snd.snd hX.snd.snd hY.snd.fst
      (Pi.single 0 1)
    have t₁ := trace_difference_direction hX.snd.snd hY.fst hX.fst hY.snd.snd (Pi.single 1 1)
    have t₂ := trace_difference_direction hX.fst hY.snd.fst hX.snd.fst hY.fst (Pi.single 2 1)
    exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) t₀ t₁) t₂).trans
      (pair_curl_expansion (X x) (Y x) (DX (Pi.single 0 1)) (DX (Pi.single 1 1))
        (DX (Pi.single 2 1)) (DY (Pi.single 0 1)) (DY (Pi.single 1 1)) (DY (Pi.single 2 1)))

/-- Opposite oriented faces of any rectangular box cancel pairwise.
Only matching normal components and the divergence theorem hypotheses
are needed. -/
theorem periodic_divergence (a b : Space) (hab : a ≤ b)
    (F : Space → Fin 3 → ℂ) (J : Space → Space →L[ℝ] (Fin 3 → ℂ))
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hi : IntegrableOn (fun x => div (J x)) (Set.Icc a b))
    (hp : ∀ (i : Fin 3) (y : Fin 2 → ℝ), F (i.insertNth (b i) y) i = F (i.insertNth (a i) y) i) :
    (∫ x in Set.Icc a b, div (J x)) = 0 := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
  unfold div
  rw [integral_divergence_of_hasFDerivAt_off_countable a b hab F J ∅
      Set.countable_empty hc.continuousOn (fun x _ => hF x) hi]
  simp only [hp, sub_self, Finset.sum_const_zero]

theorem exact_integral_zero (a b : Space) (hab : a ≤ b)
    {X Y : Space → Form} {DX DY : Space → Tangent}
    (hX : ∀ x, HasFDerivAt X (DX x) x) (hY : ∀ x, HasFDerivAt Y (DY x) x)
    (hi : IntegrableOn (fun x => exactTerm (X x) (Y x) (curl (DX x)) (curl (DY x))) (Set.Icc a b))
    (hp : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      flux (X (i.insertNth (b i) y)) (Y (i.insertNth (b i) y)) i =
      flux (X (i.insertNth (a i) y)) (Y (i.insertNth (a i) y)) i) :
    (∫ x in Set.Icc a b, exactTerm (X x) (Y x) (curl (DX x)) (curl (DY x))) = 0 := by
  choose J hJ he using fun x => div_flux (hX x) (hY x)
  simp_rw [← he] at hi ⊢
  exact periodic_divergence a b hab (fun x => flux (X x) (Y x)) J hJ hi hp

theorem curl_combination (J K : Tangent) :
    curl (J + I • K) = curl J + I • curl K := by
  have act (v : Space) : (J + I • K) v = J v + I • K v := rfl
  simp [curl, act, Prod.mk_add_mk, Prod.smul_mk, smul_sub]
  constructor
  · abel
  constructor <;> abel

abbrev MatrixJac := Space →L[ℝ] Mat

theorem mul_direction {A B C : Space → Mat} {DA DB DC : MatrixJac} {x : Space}
    (hA : HasFDerivAt A DA x) (hB : HasFDerivAt B DB x) (hC : HasFDerivAt C DC x)
    (h : ∀ z, C z = A z * B z) (v : Space) :
    DC v = A x * DB v + DA v * B x := by
  have he : C = A * B := funext h
  subst C
  rw [hC.unique (hA.mul' hB)]
  rfl

theorem inverse_direction {U V : Space → Mat} {DU DV : MatrixJac} {x : Space}
    (hU : HasFDerivAt U DU x) (hV : HasFDerivAt V DV x)
    (hUV : U x * V x = 1) (hVU : ∀ z, V z * U z = 1) (v : Space) :
    DV v = -(V x * DU v) * V x := by
  have hd := mul_direction hV hU (hasFDerivAt_const (1 : Mat) x) (fun z => (hVU z).symm) v
  have hm := congrArg (· * V x) hd
  simp only [zero_apply, zero_mul, add_mul, mul_assoc (DV v), hUV,
    mul_one] at hm
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_right hm.symm

theorem adj_direction {U V A X : Space → Mat} {DU DV DA DX : MatrixJac} {x : Space}
    (hU : HasFDerivAt U DU x) (hV : HasFDerivAt V DV x)
    (hA : HasFDerivAt A DA x) (hX : HasFDerivAt X DX x)
    (hUV : U x * V x = 1) (hVU : ∀ z, V z * U z = 1)
    (h : ∀ z, X z = V z * A z * U z) (v : Space) :
    DX v = V x * DA v * U x - V x * DU v * X x + X x * (V x * DU v) := by
  have e := mul_direction (hV.mul' hA) hU hX h v
  change DX v = V x * A x * DU v + (V x * DA v + DV v * A x) * U x at e
  rw [e, inverse_direction hU hV hUV hVU v, h x, add_mul, mul_assoc (V x * A x) (U x),
    ← mul_assoc (U x) (V x), hUV, one_mul]
  simp only [mul_assoc, neg_mul]
  abel

theorem left_direction {U V G Y : Space → Mat} {DU DV DG DY : MatrixJac} {x : Space}
    (hU : HasFDerivAt U DU x) (hV : HasFDerivAt V DV x)
    (hG : HasFDerivAt G DG x) (hY : HasFDerivAt Y DY x)
    (hUV : U x * V x = 1) (hVU : ∀ z, V z * U z = 1)
    (h : ∀ z, Y z = V z * G z) (v : Space) :
    DY v = V x * DG v - V x * DU v * Y x := by
  rw [mul_direction hV hG hY h v, inverse_direction hU hV hUV hVU v, h x,
    neg_mul, neg_mul, mul_assoc (V x * DU v), sub_eq_add_neg]

def gradient (DU : MatrixJac) : Form := (DU (Pi.single 0 1), DU (Pi.single 1 1), DU (Pi.single 2 1))

def leftLog (V : Mat) (DU : MatrixJac) : Form :=
  (V * (gradient DU).1, V * (gradient DU).2.1, V * (gradient DU).2.2)

/-- Differentiating X = U⁻¹ A U gives the two mixed wedge terms. -/
theorem curl_adjoint {U V : Space → Mat} {A X : Space → Form} {DU DV : MatrixJac}
    {DA DX : Tangent} {x : Space}
    (hU : HasFDerivAt U DU x) (hV : HasFDerivAt V DV x)
    (hA : HasFDerivAt A DA x) (hX : HasFDerivAt X DX x)
    (hUV : U x * V x = 1) (hVU : ∀ z, V z * U z = 1)
    (h : ∀ z, X z = adj (V z) (U z) (A z)) :
    curl DX = adj (V x) (U x) (curl DA) - wedge (leftLog (V x) DU) (X x) -
      wedge (X x) (leftLog (V x) DU) := by
  have h₁ (v : Space) : (DX v).1 = V x * (DA v).1 * U x -
      V x * DU v * (X x).1 + (X x).1 * (V x * DU v) :=
    adj_direction hU hV hA.fst hX.fst hUV hVU (fun z => congrArg Prod.fst (h z)) v
  have h₂ (v : Space) : (DX v).2.1 = V x * (DA v).2.1 * U x -
      V x * DU v * (X x).2.1 + (X x).2.1 * (V x * DU v) :=
    adj_direction hU hV hA.snd.fst hX.snd.fst hUV hVU
      (fun z => congrArg (fun m => m.2.1) (h z)) v
  have h₃ (v : Space) : (DX v).2.2 = V x * (DA v).2.2 * U x -
      V x * DU v * (X x).2.2 + (X x).2.2 * (V x * DU v) :=
    adj_direction hU hV hA.snd.snd hX.snd.snd hUV hVU
      (fun z => congrArg (fun m => m.2.2) (h z)) v
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals
    simp only [curl, h₁, h₂, h₃, adj, leftLog, gradient, wedge, Prod.fst_sub, Prod.snd_sub,
      mul_sub, sub_mul]
    abel

/-- Maurer–Cartan from the inverse product rule and equality of the
mixed second partials of U, written curl(dU) = 0. -/
theorem maurer_cartan {U V : Space → Mat} {Y : Space → Form} {DU : Space → MatrixJac}
    {DV : MatrixJac} {DG DY : Tangent} {x : Space}
    (hU : ∀ z, HasFDerivAt U (DU z) z) (hV : HasFDerivAt V DV x)
    (hG : HasFDerivAt (fun z => gradient (DU z)) DG x) (hmix : curl DG = 0)
    (hY : HasFDerivAt Y DY x)
    (hUV : U x * V x = 1) (hVU : ∀ z, V z * U z = 1)
    (h : ∀ z, Y z = leftLog (V z) (DU z)) :
    curl DY = -wedge (Y x) (Y x) := by
  have h₁ (v : Space) : (DY v).1 = V x * (DG v).1 - V x * DU x v * (Y x).1 :=
    left_direction (hU x) hV hG.fst hY.fst hUV hVU (fun z => congrArg Prod.fst (h z)) v
  have h₂ (v : Space) : (DY v).2.1 = V x * (DG v).2.1 - V x * DU x v * (Y x).2.1 :=
    left_direction (hU x) hV hG.snd.fst hY.snd.fst hUV hVU
      (fun z => congrArg (fun m => m.2.1) (h z)) v
  have h₃ (v : Space) : (DY v).2.2 = V x * (DG v).2.2 - V x * DU x v * (Y x).2.2 :=
    left_direction (hU x) hV hG.snd.snd hY.snd.snd hUV hVU
      (fun z => congrArg (fun m => m.2.2) (h z)) v
  have h₀ : curl DY = (V x * (curl DG).1, V x * (curl DG).2.1, V x * (curl DG).2.2)
      - wedge (Y x) (Y x) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    all_goals
      simp only [curl, h₁, h₂, h₃, h x, leftLog, gradient, wedge, Prod.fst_sub, Prod.snd_sub,
        mul_sub]
      abel
  rw [h₀, hmix]
  simp

theorem transition_flux {U V : Mat} (h : U * V = 1) (A : Form) (DU : MatrixJac) :
    flux (adj V U A) (leftLog V DU) =
      flux A ((gradient DU).1 * V, (gradient DU).2.1 * V, (gradient DU).2.2 * V) := by
  rw [flux_transition]
  simp only [adj, leftLog, ← mul_assoc, h, one_mul]

/-- The box integral of the corrected shift is exactly the winding integral.
V = U⁻¹, X = V A U and Y = V dU. We require differentiability, equal
mixed partials of U, integrability, and matching normal fluxes on
opposite faces. No integrality assumption enters this identity. -/
theorem periodic_shift (a b : Space) (hab : a ≤ b)
    {A X Y : Space → Form} {DA DX DY : Space → Tangent} {U V : Space → Mat}
    {DU DV : Space → MatrixJac} {DG : Space → Tangent}
    (hU : ∀ x, HasFDerivAt U (DU x) x) (hV : ∀ x, HasFDerivAt V (DV x) x)
    (hG : ∀ x, HasFDerivAt (fun z => gradient (DU z)) (DG x) x)
    (hmix : ∀ x, curl (DG x) = 0)
    (hA : ∀ x, HasFDerivAt A (DA x) x)
    (hX : ∀ x, HasFDerivAt X (DX x) x) (hY : ∀ x, HasFDerivAt Y (DY x) x)
    (hinv : ∀ x, U x * V x = 1) (hVU : ∀ x, V x * U x = 1)
    (hconj : ∀ x, X x = adj (V x) (U x) (A x)) (hlog : ∀ x, Y x = leftLog (V x) (DU x))
    (hp : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      flux (X (i.insertNth (b i) y)) (Y (i.insertNth (b i) y)) i =
      flux (X (i.insertNth (a i) y)) (Y (i.insertNth (a i) y)) i)
    (hi : IntegrableOn (fun x => exactTerm (X x) (Y x) (curl (DX x)) (curl (DY x))) (Set.Icc a b))
    (hw : IntegrableOn (fun x => cube (Y x)) (Set.Icc a b))
    (hf : IntegrableOn (fun x => cs (X x + I • Y x) (curl (DX x) + I • curl (DY x))) (Set.Icc a b))
    (hg : IntegrableOn (fun x => cs (A x) (curl (DA x))) (Set.Icc a b)) :
    (∫ x in Set.Icc a b, cs (X x + I • Y x) (curl (fderiv ℝ (X + I • Y) x))) /
        (8 * (π : ℂ)^2) -
      (∫ x in Set.Icc a b, cs (A x) (curl (fderiv ℝ A x))) / (8 * (π : ℂ)^2) =
      (∫ x in Set.Icc a b, cube (Y x)) / (24 * (π : ℂ)^2) := by
  have hdX (x : Space) : curl (DX x) =
      adj (V x) (U x) (curl (DA x)) - wedge (Y x) (X x) - wedge (X x) (Y x) := by
    rw [hlog]
    exact curl_adjoint (hU x) (hV x) (hA x) (hX x) (hinv x) hVU hconj
  have hdY := fun x => maurer_cartan hU (hV x) (hG x) (hmix x) (hY x) (hinv x) hVU hlog
  have he := exact_integral_zero a b hab hX hY hi hp
  have ht := fun x => transgression (hinv x) (hconj x) (hdX x) (hdY x)
  have hc : ∀ x, curl (fderiv ℝ (X + I • Y) x) = curl (DX x) + I • curl (DY x) := by
    intro x
    exact (congrArg curl ((hX x).add ((hY x).const_smul I)).fderiv).trans
      (curl_combination (DX x) (DY x))
  simp_rw [hc, fun x => (hA x).fderiv]
  rw [← sub_div, ← integral_sub hf hg]
  simp_rw [ht]
  rw [integral_add (Integrable.div_const hw _) (Integrable.const_mul hi _),
    integral_div, integral_const_mul, he, mul_zero, add_zero]
  ring

end Transgression

def rightLog (x y z : ℝ) : Form :=
  let V := U (-(f x y z))
  (md (fun s => U (f s y z)) x * V, md (fun s => U (f x s z)) y * V,
    md (fun s => U (f x y s)) z * V)

theorem right_log_deriv {g : ℝ → ℝ} {a t : ℝ} (h : HasDerivAt g a t) :
    md (fun x => U (g x)) t * U (-(g t)) = P (a * I) 0 0 := by
  have m := congrArg (fun M => U (g t) * M * U (-(g t))) (log_deriv h)
  simp only [← mul_assoc, U_inv, one_mul] at m
  rw [m]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, P] <;> ring_nf
  all_goals linear_combination (a * I) * phase_cancel (g t)

theorem right_form (x y z : ℝ) : rightLog x y z = L (fx x y z) (fy x y z) (fz x y z) := by
  obtain ⟨hx, hy, hz⟩ := df x y z
  simp only [rightLog, right_log_deriv hx, right_log_deriv hy, right_log_deriv hz, L]

/-- Every component of the displayed flux vanishes here, before integration. -/
theorem example_flux (l x y z : ℝ) :
    flux (initial l x y z) (rightLog x y z) = 0 := by
  rw [right_form]
  ext i
  fin_cases i <;> simp [flux, initial, A, L, wedge, P, trace_fin_two]

theorem example_divergence_zero (l : ℝ) :
    let F : Space → Fin 3 → ℂ := fun t =>
      flux (initial l (t 0) (t 1) (t 2)) (rightLog (t 0) (t 1) (t 2))
    volumeIntegral (fun x y z => div (fderiv ℝ F ![x, y, z])) = 0 := by
  simp [example_flux, volumeIntegral, div]

theorem noninteger_shift :
    let l := 1 / (4 * π)
    ¬ ∃ n : ℤ, W (potential 1 l) - W (initial l) = (n : ℂ) := by
  dsimp only
  rintro ⟨n, hn⟩
  have h : (-1 : ℂ) = n * 2 := (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mp
    (counterexample.1.symm.trans hn)
  have hz : (-1 : ℤ) = n * 2 := by exact_mod_cast h
  omega

/-- A separate sign check for a nonperiodic field. At any point of the
unit cube take A = y σ₃ dz and L = i σ₃ dx, so dA = σ₃ dy ∧ dz and dL = 0. -/
theorem open_density (y : ℝ) :
    let X : Form := (0, 0, P y 0 0)
    let Y : Form := (P I 0 0, 0, 0)
    let D : Form := (P 1 0 0, 0, 0)
    cs (X + I • Y) D - cs X D = -2 ∧ cube Y = 0 ∧ exactTerm X Y D 0 = 2 * I := by
  simp [cs, exactTerm, cube, pair, wedge, P, trace_fin_two, Complex.I_mul_I]
  constructor <;> ring

end

/-- Signed extension of Ai:2024vfa `torus.tex:L256–259` testing the
printed rule at L253 and the earlier transition at L204. -/
def counterexample_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.PeriodicPauli.counterexample"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 256
    lineEnd := 259
    latexLabel := some "CS:diff"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

/-- The periodic cancellation in Ai:2024vfa `torus.tex:L260`.
Integrality of the degree and four-dimensional topology are outside this result. -/
def periodic_shift_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.PeriodicPauli.periodic_shift"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 260
    lineEnd := 260
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP.PeriodicPauli
