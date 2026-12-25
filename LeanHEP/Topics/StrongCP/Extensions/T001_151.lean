/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_25
import LeanHEP.Topics.StrongCP.Extensions.T001_34
import LeanHEP.Topics.StrongCP.Extensions.T001_96
import LeanHEP.Topics.StrongCP.Extensions.T001_110
import LeanHEP.Topics.StrongCP.Extensions.T001_140

/-!
# Diagonal auxiliary field and the minimum over real phase lifts

T001-151. Ai:2025quf, arXiv:2511.04216v1, clearingcomment.tex L222–249.
Signed by philip-soerensen-physics, GPT-6.3-Astra, max.

We use the diagonal phase chart and a constant axial rotation. In `lag`, v is
the vector of phase velocities in one kinetic direction and D = N_c/(a f²).
The sign s multiplies q Σφ. The printed logarithms give s = −1 by
`AuxiliaryPhase.printed_log`. Both assignments for ξ transform by the
same shift. With at least one flavour the full diagonal Lagrangian is
invariant for all rotations and q exactly at s = +1.

Set Aᵢ = f² B mᵢ, C = a f²/(2 N_c), xᵢ = αᵢ + φᵢ and t = s ξ + Σα.
Elimination uses positive f, a and N_c and s² = 1. The periodic comparison
has C = 2 |λ| f⁴ at matching. `error_bound` removes the constant offset.
The Hessian is diagonal plus a common rank-one term. The normalized common
phase is an eigenmode at alignment only for equal Aᵢ. Its squared mass for
equal masses is 2 B m + n a/N_c. Only the second term scales as 1/N_c for
fixed n, a, B and m. Take m = 0 for the chiral limit.

For n ≥ 1 the quadratic minimum exists exactly for C ≥ 0. The cosine model
always has a minimum. The infimum in `energy` is used as a physical energy
only in these regimes. Minimizing over all real lifts already absorbs every
integer branch shift. This does not make the fixed quadratic chart periodic
when C ≠ 0.

For positive Aᵢ and C ≥ 0, `relaxed` computes the classical second derivative
of the global minimum at t = 0. It uses a scalar inverse near alignment after
proving that global minimizers can be chosen near the origin. A zero mass
coefficient allows the target to be absorbed freely. At t = π, `quadratic_at_pi`
and `cosine_at_pi` compare the exact thresholds for three positive mass
coefficients and C > 0. For the covariant sign, t = ξ + Σα. This is a
calculation in the stated potentials. It does not choose a microscopic
prescription for ξ or assume that a single phase chart covers the group.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_151
open AuxiliaryPhase Filter Topology Set
noncomputable section
variable {n : ℕ}

/-- The Boolean selects the periodic cosine (true) or a single quadratic chart (false). -/
def term (p : Bool) (z : ℝ) : ℝ := if p then -Real.cos z else z^2 / 2

def force (p : Bool) (z : ℝ) : ℝ := if p then Real.sin z else z

def stiffness (p : Bool) (z : ℝ) : ℝ := if p then Real.cos z else 1

theorem term_deriv (p : Bool) (z : ℝ) : HasDerivAt (term p) (force p z) z := by
  unfold term force
  cases p
  · simpa using (((hasDerivAt_id' z).pow 2).div_const 2)
  · change HasDerivAt (-Real.cos) (Real.sin z) z
    simpa using (Real.hasDerivAt_cos z).neg

theorem force_deriv (p : Bool) (z : ℝ) :
    HasDerivAt (force p) (stiffness p z) z := by
  cases p
  · exact hasDerivAt_id' z
  · exact Real.hasDerivAt_sin z

/-- Shifted phases xᵢ = αᵢ + φᵢ and target t = s ξ + Σ αᵢ. -/
def V (p : Bool) (A : Fin n → ℝ) (C t : ℝ) (x : Fin n → ℝ) : ℝ :=
  -(∑ i, A i * Real.cos (x i)) + C * term p (t - ∑ i, x i)

def energy (p : Bool) (A : Fin n → ℝ) (C t : ℝ) := ⨅ x, V p A C t x

def masses (f B : ℝ) (m : Fin n → ℝ) := fun i => f^2 * B * m i

def kinetic (f : ℝ) (v : Fin n → ℝ) := f^2 / 4 * ∑ i, v i ^ 2

/-- Diagonal kinetic coefficient, mass term and local auxiliary sector. -/
def lag (f B D s ξ q : ℝ) (m α φ v : Fin n → ℝ) :=
  kinetic f v + (∑ i, masses f B m i * Real.cos (α i + φ i)) +
    sector D s (∑ i, φ i) ξ q

theorem q_deriv (f B D s ξ q : ℝ) (m α φ v : Fin n → ℝ) :
    HasDerivAt (fun r => lag f B D s ξ r m α φ v)
      (2 * D * q + s * (∑ i, φ i) - ξ) q := by
  unfold lag sector
  have H := ((((hasDerivAt_id' q).pow 2).const_mul D).add
    (((hasDerivAt_id' q).const_mul s).mul_const (∑ i, φ i))).sub
      ((hasDerivAt_id' q).const_mul ξ)
  convert H.const_add (kinetic f v + ∑ i, masses f B m i * Real.cos (α i + φ i)) using 1
  ring

theorem stationary_q {D : ℝ} (hD : D ≠ 0) (s P ξ q : ℝ) :
    2 * D * q + s * P - ξ = 0 ↔ q = (ξ - s * P) / (2 * D) := by
  rw [eq_div_iff (by positivity : 2 * D ≠ 0)]
  constructor <;> intro h <;> linarith

theorem shifted (p : Bool) (A α φ : Fin n → ℝ) (C s ξ : ℝ) :
    V p A C (s * ξ + ∑ i, α i) (α + φ) =
      -(∑ i, A i * Real.cos (α i + φ i)) + C * term p ((∑ i, φ i) - s * ξ) := by
  simp only [V, Pi.add_apply, Finset.sum_add_distrib]
  rw [show s * ξ + ∑ i, α i - ((∑ i, α i) + ∑ i, φ i) =
    -((∑ i, φ i) - s * ξ) by ring]
  cases p <;> simp only [term, neg_sq, Real.cos_neg]

/-- At stationary q the Lagrangian is the kinetic term minus the quadratic potential. -/
theorem eliminate {f N a s : ℝ} (hf : 0 < f) (hN : 0 < N) (ha : 0 < a)
    (hs : s^2 = 1) (B ξ : ℝ) (m α φ v : Fin n → ℝ) :
    let D := N / (a * f^2)
    let q := (ξ - s * ∑ i, φ i) / (2 * D)
    lag f B D s ξ q m α φ v = kinetic f v -
      V false (masses f B m) (a * f^2 / (2*N)) (s * ξ + ∑ i, α i) (α + φ) := by
  dsimp only [lag]
  rw [shifted, complete_square _ _ _ _ _ (by positivity) hs, sub_self]
  simp [term]
  field_simp
  ring

theorem coupling {f N a : ℝ} (hf : 0 < f) (hN : 0 < N) (l : ℝ) :
    2 * |l| * f^4 = a * f^2 / (2*N) ↔ |l| = a / (4*N*f^2) := by
  field_simp
  ring_nf

/-- Compare after removing the constant offset at zero residual. -/
theorem error_bound (A x : Fin n → ℝ) (C t : ℝ) (h : |t - ∑ i, x i| ≤ 1) :
    |V true A C t x + C - V false A C t x| ≤
      |C| * (|t - ∑ i, x i|^4 * (5/96)) := by
  let z := t - ∑ i, x i
  rw [show V true A C t x + C - V false A C t x =
    -C * (Real.cos z - (1 - z^2/2)) by simp [V, term, z]; ring, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (Real.cos_bound h) (abs_nonneg _)

/-- The two prescriptions for ξ, in the general diagonal basis. -/
def option (b : Bool) (θ : ℝ) (α : Fin n → ℝ) := if b then θ else -∑ i, α i

theorem option_change (b : Bool) (θ r : ℝ) (α : Fin n → ℝ) :
    option b (θ + 2*n*r) (fun i => α i - 2*r) = option b θ α + 2*n*r := by
  cases b <;> simp [option, Finset.sum_sub_distrib]
  ring

/-- A constant rotation leaves the velocity and the entire mass term unchanged. -/
theorem rotation (b : Bool) (f B D s θ q r : ℝ) (m α φ v : Fin n → ℝ) :
    lag f B D s (option b (θ + 2*n*r) (fun i => α i - 2*r)) q m
      (fun i => α i - 2*r) (fun i => φ i + 2*r) v -
      lag f B D s (option b θ α) q m α φ v = 2*n*r*q*(s-1) := by
  have E (i : Fin n) : α i - 2*r + (φ i + 2*r) = α i + φ i := by ring
  simp only [option_change, lag, E, add_sub_add_left_eq_sub]
  exact AuxiliaryPhase.change φ D s (option b θ α) q r

theorem covariant_iff (hn : 0 < n) (b : Bool) (f B D s θ : ℝ) (m α φ v : Fin n → ℝ) :
    (∀ r q, lag f B D s (option b (θ + 2*n*r) (fun i => α i - 2*r)) q m
      (fun i => α i - 2*r) (fun i => φ i + 2*r) v =
      lag f B D s (option b θ α) q m α φ v) ↔ s = 1 := by
  constructor
  · intro h
    have H := rotation b f B D s θ 1 1 m α φ v
    rw [h 1 1, sub_self] at H
    exact sub_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left (by positivity))
  · rintro rfl r q
    apply sub_eq_zero.mp
    rw [rotation, sub_self, mul_zero]

theorem real_basis (b : Bool) (θ : ℝ) (α : Fin n → ℝ) :
    option b θ α + (∑ i, α i) = if b then θ + (∑ i, α i) else 0 := by
  cases b <;> simp [option]

section Calculus
variable (p : Bool) (A : Fin n → ℝ) (C t : ℝ) (x v : Fin n → ℝ)

def variation : ℝ :=
  (∑ i, A i * Real.sin (x i) * v i) -
    C * force p (t - ∑ i, x i) * ∑ i, v i

/-- The diagonal plus rank-one Hessian, evaluated on v twice. -/
def second : ℝ :=
  (∑ i, A i * Real.cos (x i) * (v i)^2) +
    C * stiffness p (t - ∑ i, x i) * (∑ i, v i)^2

theorem point_deriv (i : Fin n) (r : ℝ) :
    HasDerivAt (fun u : ℝ => (x + u • v) i) (v i) r := by
  simpa using ((hasDerivAt_id' r).mul_const (v i)).const_add (x i)

theorem residual_deriv (r : ℝ) :
    HasDerivAt (fun u : ℝ => t - ∑ i, (x + u • v) i) (-(∑ i, v i)) r :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => point_deriv x v i r)).const_sub _

theorem first_line (r : ℝ) :
    HasDerivAt (fun u : ℝ => V p A C t (x + u • v))
      (variation p A C t (x + r • v) v) r := by
  have H := (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (point_deriv x v i r).cos.const_mul (A i))).neg
  have D := ((term_deriv p _).comp r (residual_deriv t x v r)).const_mul C
  convert H.add D using 1
  · rfl
  · simp [variation, Finset.sum_neg_distrib, mul_assoc, sub_eq_add_neg]

theorem second_line (r : ℝ) :
    HasDerivAt (fun u : ℝ => variation p A C t (x + u • v) v)
      (second p A C t (x + r • v) v) r := by
  have H := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((point_deriv x v i r).sin.const_mul (A i)).mul_const (v i))
  have D := (((force_deriv p _).comp r (residual_deriv t x v r)).const_mul C).mul_const
    (∑ i, v i)
  convert H.sub D using 1
  · rfl
  · simp [second, sq, mul_assoc]

def axis (i : Fin n) : Fin n → ℝ := fun j => if j = i then 1 else 0

theorem axis_sum (i : Fin n) : (∑ j, axis i j) = 1 := by simp [axis]

theorem stationary (h : ∀ y, V p A C t x ≤ V p A C t y) (i : Fin n) :
    A i * Real.sin (x i) = C * force p (t - ∑ j, x j) := by
  have hm : IsLocalMin (fun u : ℝ => V p A C t (x + u • axis i)) 0 := by
    exact Filter.Eventually.of_forall fun u => by simpa using h (x + u • axis i)
  have he := hm.hasDerivAt_eq_zero (first_line p A C t x (axis i) 0)
  simpa [variation, axis, sub_eq_zero] using he

/-- The normalized velocity along the common phase. -/
def speed (n : ℕ) (f : ℝ) := Real.sqrt (2 / ((n : ℝ) * f^2))

theorem speed_sq (hn : 0 < n) (f : ℝ) :
    speed n f ^ 2 = 2 / ((n:ℝ) * f^2) := Real.sq_sqrt (by positivity)

theorem kinetic_unit (hn : 0 < n) {f : ℝ} (hf : f ≠ 0) :
    kinetic f (fun _ : Fin n => speed n f) = 1/2 := by
  simp [kinetic, speed_sq hn]
  field_simp
  norm_num

theorem singlet (hn : 0 < n) {f : ℝ} (hf : f ≠ 0) :
    second p A C 0 0 (fun _ : Fin n => speed n f) =
      2 / f^2 * ((∑ i, A i) / n + n*C) := by
  simp [second, stiffness, ← Finset.sum_mul, mul_pow, speed_sq hn]
  field_simp

theorem physical_mass (hn : 0 < n) {f N : ℝ} (hf : 0 < f) (hN : 0 < N)
    (a B m : ℝ) :
    second p (masses f B (fun _ : Fin n => m)) (a*f^2/(2*N)) 0 0
      (fun _ => speed n f) = 2*B*m + n*a/N := by
  rw [singlet p _ _ hn hf.ne']
  simp [masses]
  field_simp

/-- At alignment the common direction is an eigenvector exactly for equal
diagonal entries. With unequal entries the singlet formula is a projection. -/
theorem equal_mode (C : ℝ) :
    (∃ μ : ℝ, ∀ i, A i + n*C = μ) ↔ ∀ i j, A i = A j := by
  constructor
  · rintro ⟨μ,h⟩ i j
    exact add_right_cancel ((h i).trans (h j).symm)
  · intro h
    cases n with
    | zero => exact ⟨0,fun i => Fin.elim0 i⟩
    | succ k => exact ⟨A 0 + (↑(k+1 : ℕ))*C, fun i => by rw [h i 0]⟩

end Calculus

open scoped Real
open Real.Angle

def wrap (x : ℝ) : ℝ := (x : Real.Angle).toReal

theorem wrap_small {x : ℝ} (h : |x| < π) : wrap x = x :=
  toReal_coe_eq_self_iff.mpr ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩

theorem wrap_le (x : ℝ) : |wrap x| ≤ |x| := by
  rcases lt_or_ge |x| π with h|h
  · exact (congrArg abs (wrap_small h)).le
  · exact (abs_toReal_le_pi _).trans h

theorem angle_sum (x : Fin n → ℝ) :
    ((∑ i, x i : ℝ) : Real.Angle) = ∑ i, (x i : Real.Angle) :=
  map_sum coeHom x Finset.univ

def bump (i : Fin n) (x : Fin n → ℝ) (r : ℝ) := x + r • axis i

theorem bump_sum (i : Fin n) (x : Fin n → ℝ) (r : ℝ) :
    ∑ j, bump i x r j = (∑ j, x j) + r := by
  simp [bump, Finset.sum_add_distrib, ← Finset.mul_sum, axis_sum]

theorem bump_cos (i : Fin n) (x : Fin n → ℝ) {r : ℝ}
    (hr : (r : Real.Angle) = 0) (j : Fin n) :
    Real.cos (bump i x r j) = Real.cos (x j) := by
  by_cases h : j = i
  · simp only [bump, Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis, ite_eq_left h, mul_one]
    rw [← cos_coe, coe_add, hr, add_zero, cos_coe]
  · simp [bump, axis, h]

theorem continuous_V (p : Bool) (A : Fin n → ℝ) (C t : ℝ) : Continuous (V p A C t) := by
  unfold V
  have H : Continuous (term p) := continuous_iff_continuousAt.mpr fun z =>
    (term_deriv p z).continuousAt
  fun_prop

theorem wrap_cost (p : Bool) (C z : ℝ) (h : p = true ∨ 0 ≤ C) :
    C * term p (wrap z) ≤ C * term p z := by
  cases p
  · have hc : 0 ≤ C := h.resolve_left (by decide)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (sq_le_sq.mpr (wrap_le z)) (by norm_num : (0:ℝ) ≤ 2)) hc
  · simp [term, wrap, cos_toReal]

/-- Minimize over all real lifts. Only the adjustment in one component has
to absorb the mismatch between the bounded representatives. -/
theorem minimum (i : Fin n) (p : Bool) (A : Fin n → ℝ) (C t : ℝ)
    (h : p = true ∨ 0 ≤ C) : ∃ x, ∀ y, V p A C t x ≤ V p A C t y := by
  let box : Set (Fin n → ℝ) := Icc (fun _ => -π) (fun _ => π)
  let pair := box ×ˢ Icc (-π) π
  let lift := fun u : (Fin n → ℝ) × ℝ => bump i u.1 (t - ∑ j, u.1 j - u.2)
  have hc : IsCompact pair := isCompact_Icc.prod isCompact_Icc
  have boxmem (y : Fin n → ℝ) : (fun j => wrap (y j)) ∈ box :=
    ⟨fun j => (abs_le.mp (abs_toReal_le_pi (y j : Real.Angle))).1,
     fun j => (abs_le.mp (abs_toReal_le_pi (y j : Real.Angle))).2⟩
  have hn : pair.Nonempty := ⟨((fun j => wrap ((0 : Fin n → ℝ) j)),0),
    boxmem 0,neg_nonpos.mpr Real.pi_pos.le,Real.pi_pos.le⟩
  have hl : Continuous lift := by unfold lift bump; fun_prop
  obtain ⟨u,_,hu⟩ := hc.exists_isMinOn hn ((continuous_V p A C t).comp hl).continuousOn
  refine ⟨lift u, fun y => ?_⟩
  let b := fun j => wrap (y j)
  let z := t - ∑ j, y j
  have hb : (b, wrap z) ∈ pair :=
    ⟨boxmem y,abs_le.mp (abs_toReal_le_pi (z : Real.Angle))⟩
  refine (hu hb).trans ?_
  have ea : ((t - (∑ j, b j) - wrap z : ℝ) : Real.Angle) = 0 := by
    simp [b, wrap, z, coe_sub, angle_sum]
  change V p A C t (bump i b (t - (∑ j, b j) - wrap z)) ≤ _
  simp only [V, bump_sum, bump_cos i b ea]
  rw [show t - ((∑ j, b j) + (t - (∑ j, b j) - wrap z)) = wrap z by ring]
  have eq (j : Fin n) : Real.cos (b j) = Real.cos (y j) := by simp [b, wrap]
  simp only [eq]
  exact add_le_add (le_refl _) (wrap_cost p C z h)

section Lifts
variable (i : Fin n) (p : Bool) (A : Fin n → ℝ) (C t : ℝ)
include i in
theorem realize (h : p = true ∨ 0 ≤ C) :
    ∃ x, energy p A C t = V p A C t x ∧ ∀ y, V p A C t x ≤ V p A C t y := by
  obtain ⟨x,hx⟩ := minimum i p A C t h
  exact ⟨x,le_antisymm (ciInf_le ⟨_,Set.forall_mem_range.mpr hx⟩ x)
    (le_ciInf hx),hx⟩

include i in
theorem energy_le (h : p = true ∨ 0 ≤ C) (x : Fin n → ℝ) :
    energy p A C t ≤ V p A C t x := by
  obtain ⟨y,e,hy⟩ := realize i p A C t h
  exact e.le.trans (hy x)

theorem shift_lift (x : Fin n → ℝ) {r : ℝ} (hr : (r : Real.Angle) = 0) :
    V p A C (t+r) (bump i x r) = V p A C t x := by
  simp only [V, bump_sum, bump_cos i x hr, add_sub_add_right_eq_sub]

include i in
theorem energy_period (h : p = true ∨ 0 ≤ C) :
    Function.Periodic (energy p A C) (2*π) := by
  intro u
  obtain ⟨x,e,_⟩ := realize i p A C u h
  obtain ⟨y,d,_⟩ := realize i p A C (u+2*π) h
  apply le_antisymm
  · rw [e, ← shift_lift i p A C u x coe_two_pi]
    exact energy_le i p A C _ h _
  · rw [d, ← shift_lift i p A C (u+2*π) y
      (show ((-(2*π):ℝ) : Real.Angle) = 0 by rw [coe_neg, coe_two_pi, neg_zero]),
      add_neg_cancel_right]
    exact energy_le i p A C _ h _

theorem cosine_period (x : Fin n → ℝ) :
    Function.Periodic (fun u => V true A C u x) (2*π) := by
  intro u
  simp [V,term,show u + 2*π - ∑ i, x i = u - ∑ i, x i + 2*π by ring]

theorem fixed_chart (x : Fin n → ℝ) :
    Function.Periodic (fun u => V false A C u x) (2*π) ↔ C = 0 := by
  constructor
  · intro H
    have e := H (∑ j, x j)
    simp [V,term] at e
    exact e
  · rintro rfl u
    simp [V]

include i in
theorem minimum_iff :
    (∃ x, ∀ y, V false A C t x ≤ V false A C t y) ↔ 0 ≤ C := by
  refine ⟨?_,fun h => minimum i false A C t (.inr h)⟩
  rintro ⟨x,hx⟩
  have hp := hx (bump i x (2*π))
  have hm := hx (bump i x (-(2*π)))
  have he : ((-(2*π):ℝ) : Real.Angle) = 0 := by rw [coe_neg,coe_two_pi,neg_zero]
  simp only [V, bump_sum, bump_cos i x coe_two_pi, bump_cos i x he,
    term, Bool.false_eq_true, ite_false, add_le_add_iff_left] at hp hm
  have h : 0 ≤ C * π^2 := by linarith
  exact nonneg_of_mul_nonneg_left h (by positivity)

theorem flat_mass (h : A i = 0) (u : ℝ) (x : Fin n → ℝ) :
    V p A C u (bump i x (u-t)) = V p A C t x := by
  have eq (j : Fin n) : A j * Real.cos (bump i x (u-t) j) = A j * Real.cos (x j) := by
    by_cases hj : j = i
    · simp [hj,h]
    · simp [bump,axis,hj]
  simp only [V,eq,bump_sum]
  rw [show u - ((∑ j, x j) + (u-t)) = t - ∑ j, x j by ring]

theorem zero_mass (h : p = true ∨ 0 ≤ C) (h0 : A i = 0) (u : ℝ) :
    energy p A C t = energy p A C u := by
  obtain ⟨x,e,_⟩ := realize i p A C t h
  obtain ⟨y,d,_⟩ := realize i p A C u h
  exact le_antisymm ((energy_le i p A C t h (bump i y (t-u))).trans
    ((flat_mass i p A C u h0 t y).le.trans d.ge))
    ((energy_le i p A C u h (bump i x (u-t))).trans
      ((flat_mass i p A C t h0 u x).le.trans e.ge))

theorem zero_strength (u : ℝ) : energy p A 0 t = energy p A 0 u := by
  simp [energy, V]

end Lifts

section Relaxation
variable {A : Fin n → ℝ} {C : ℝ} (p : Bool)

theorem term_floor (z : ℝ) : term p 0 ≤ term p z := by
  cases p
  · simp [term]
    positivity
  · simpa [term] using Real.cos_le_one z

theorem squeeze_mass (ha : ∀ i, 0 < A i) (hc : 0 ≤ C)
    (x : ℝ → Fin n → ℝ) (hx : ∀ t y, V p A C t (x t) ≤ V p A C t y) (i : Fin n) :
    Tendsto (fun t => wrap (x t i)) (𝓝 0) (𝓝 0) := by
  have B (t : ℝ) : A i * (1 - Real.cos (x t i)) ≤
      C * term p t - C * term p 0 := by
    have hu := Finset.single_le_sum (f := fun j => A j * (1 - Real.cos (x t j)))
      (fun j _ => mul_nonneg (ha j).le (sub_nonneg.mpr (Real.cos_le_one _)))
      (Finset.mem_univ i)
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at hu
    have H := hx t 0
    simp only [V, Pi.zero_apply, Real.cos_zero, mul_one, Finset.sum_const_zero, sub_zero] at H
    linarith [mul_le_mul_of_nonneg_left (term_floor p (t - ∑ j, x t j)) hc]
  have z : Tendsto (fun t => C * term p t - C * term p 0) (𝓝 0) (𝓝 0) := by
    simpa using (((term_deriv p 0).continuousAt.tendsto.const_mul C).sub_const (C * term p 0))
  have small : Tendsto (fun t => 1 - Real.cos (x t i)) (𝓝 0) (𝓝 0) := by
    have top := z.div_const (A i)
    rw [zero_div] at top
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
      (fun _ => sub_nonneg.mpr (Real.cos_le_one _)) (fun t =>
        (le_div_iff₀' (ha i)).mpr (B t))
  have coslim : Tendsto (fun t => Real.cos (x t i)) (𝓝 0) (𝓝 1) := by
    simpa using small.const_sub 1
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have h := (Real.continuous_arccos.tendsto 1).comp coslim
  rw [Real.arccos_one] at h
  exact h.congr fun t => by
    change Real.arccos (Real.cos (x t i)) = |wrap (x t i)|
    suffices ∀ z, Real.arccos (Real.cos z) = |wrap z| from this _
    intro z
    have H := Real.arccos_cos (abs_nonneg _) (abs_toReal_le_pi (z : Real.Angle))
    simpa [wrap] using H

/-- Near zero a global minimizer can be chosen with every coordinate tending
to zero. This statement concerns the global infimum over all lifts. -/
theorem local_minimizers (i : Fin n) (ha : ∀ j, 0 < A j) (hc : 0 ≤ C) :
    ∃ x : ℝ → Fin n → ℝ, (∀ j, Tendsto (fun t => x t j) (𝓝 0) (𝓝 0)) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, V p A C t (x t) ≤ V p A C t y := by
  choose y hy using fun t => minimum i p A C t (Or.inr hc)
  let x := fun t j => wrap (y t j)
  have ht (j) : Tendsto (fun t => x t j) (𝓝 0) (𝓝 0) := squeeze_mass p ha hc y hy j
  refine ⟨x, ht, ?_⟩
  have H : Tendsto (fun t => t - ∑ j, x t j) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).sub
      (tendsto_finsetSum Finset.univ (fun j _ => ht j))
  filter_upwards [H.abs.eventually (gt_mem_nhds (by simpa using Real.pi_pos :
    |(0:ℝ)| < π))] with t hs
  have E : wrap (t - ∑ j, y t j) = t - ∑ j, x t j := by
    refine Eq.trans ?_ (wrap_small hs)
    simp only [wrap, coe_sub, angle_sum, x, coe_toReal]
  have F (j) : Real.cos (x t j) = Real.cos (y t j) := by simp [x, wrap]
  intro z
  refine le_trans ?_ (hy t z)
  simp only [V, F, ← E]
  exact add_le_add (le_refl _) (wrap_cost p C _ (Or.inr hc))

def phase (a C z : ℝ) := Real.arcsin (C * force p z / a)

def chart (A : Fin n → ℝ) (C z : ℝ) := z + ∑ j, phase p (A j) C z

def response (A : Fin n → ℝ) (C : ℝ) := 1 + C * ∑ j, (A j)⁻¹

theorem force_zero : force p 0 = 0 := by cases p <;> simp [force]

theorem force_at : HasDerivAt (force p) 1 0 := by
  simpa [stiffness] using force_deriv p 0

theorem phase_regular (a C : ℝ) :
    ContDiffAt ℝ 1 (phase p a C) 0 ∧ HasDerivAt (phase p a C) (C / a) 0 := by
  let u := fun z => C * force p z / a
  have E : u 0 = 0 := by simp [u,force_zero]
  have F : ContDiffAt ℝ 1 (force p) 0 := by
    cases p
    · exact contDiffAt_id
    · exact Real.contDiff_sin.contDiffAt
  have H : ContDiffAt ℝ 1 u 0 := (contDiffAt_const.mul F).div_const _
  have K : HasDerivAt Real.arcsin 1 (u 0) := by
    rw [E]
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  refine ⟨(Real.contDiffAt_arcsin (x := u 0) (by simp [E]) (by simp [E])).comp 0 H, ?_⟩
  have D : HasDerivAt u (C/a) 0 := by
    simpa [u] using ((force_at p).const_mul C).div_const a
  exact (K.comp 0 D).congr_deriv (one_mul _)

theorem chart_strict (A : Fin n → ℝ) (C : ℝ) :
    HasStrictDerivAt (chart p A C) (response A C) 0 := by
  let v := fun i z => phase p (A i) C z
  have H : ContDiffAt ℝ 1 (chart p A C) 0 :=
    contDiffAt_id.add (ContDiffAt.sum (f := v) (s := Finset.univ)
      fun i _ => (phase_regular p (A i) C).1)
  apply H.hasStrictDerivAt _ one_ne_zero
  unfold response
  rw [Finset.mul_sum]
  simp only [← div_eq_mul_inv]
  exact (hasDerivAt_id' (0:ℝ)).add (HasDerivAt.fun_sum
    (u := Finset.univ) (A := v) (A' := fun i => C / A i)
    fun i _ => (phase_regular p (A i) C).2)

theorem small_chart (i : Fin n) (ha : ∀ j, 0 < A j) (hc : 0 ≤ C) :
    ∃ r : ℝ → ℝ, r 0 = 0 ∧ HasDerivAt r (response A C)⁻¹ 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ r t ∧
        chart p A C (r t) = t ∧
        ∀ y, V p A C t (fun j => phase p (A j) C (r t)) ≤ V p A C t y := by
  obtain ⟨x,xt,hm⟩ := local_minimizers p i ha hc
  let z := fun t => t - ∑ j, x t j
  have Z : Tendsto z (𝓝 0) (𝓝 0) := by
    simpa [z] using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).sub
      (tendsto_finsetSum Finset.univ (fun j _ => xt j))
  have small : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, |x t j| < π/2 := by
    rw [Filter.eventually_all]
    exact fun j => (xt j).abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
  have pos : 0 < response A C :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hc (Finset.sum_nonneg fun j _ => (inv_pos.mpr (ha j)).le))
  have H := chart_strict p A C
  let r := H.localInverse _ _ _ pos.ne'
  have orig : chart p A C 0 = 0 := by simp [chart, phase, force_zero]
  have L : ∀ᶠ u in 𝓝 (0:ℝ), r (chart p A C u) = u :=
    H.eventually_left_inverse pos.ne'
  have r0 := L.self_of_nhds
  rw [orig] at r0
  have dr : HasDerivAt r (response A C)⁻¹ 0 := by
    rw [← orig]
    exact (H.to_localInverse pos.ne').hasDerivAt
  have dc : ContDiffAt ℝ 1 (chart p A C) 0 :=
    contDiffAt_id.add (ContDiffAt.sum (f := fun i z => phase p (A i) C z) (s := Finset.univ)
      fun j _ => (phase_regular p (A j) C).1)
  have rc : ContDiffAt ℝ 1 r (chart p A C 0) :=
    dc.to_localInverse (H.hasStrictFDerivAt_equiv pos.ne').hasFDerivAt one_ne_zero
  rw [orig] at rc
  refine ⟨r,r0,dr,?_⟩
  filter_upwards [rc.eventually (by simp), hm, small, Z.eventually L] with t hd h ht hl
  have ex (j) : phase p (A j) C (z t) = x t j := by
    have e : C * force p (z t) / A j = Real.sin (x t j) :=
      (div_eq_iff (ha j).ne').mpr (by rw [mul_comm _ (A j)]; exact (stationary p A C t (x t) h j).symm)
    rw [phase,e,Real.arcsin_sin (abs_lt.mp (ht j)).1.le (abs_lt.mp (ht j)).2.le]
  have ee : chart p A C (z t) = t := by simp only [chart,ex]; exact sub_add_cancel _ _
  rw [ee] at hl
  refine ⟨hd.differentiableAt one_ne_zero,hl.symm ▸ ee,?_⟩
  rw [hl,show (fun j => phase p (A j) C (z t)) = x t from funext ex]
  exact h

theorem envelope {t : ℝ} (x : ℝ → Fin n → ℝ)
    (hd : ∀ j, DifferentiableAt ℝ (fun u => x u j) t)
    (hm : ∀ y, V p A C t (x t) ≤ V p A C t y) :
    HasDerivAt (fun u => V p A C u (x u)) (C * force p (t - ∑ j, x t j)) t := by
  let v := fun j => deriv (fun u => x u j) t
  have H (j) : HasDerivAt (fun u => x u j) (v j) t := (hd j).hasDerivAt
  have hsum : HasDerivAt (fun u => ∑ j, x u j) (∑ j, v j) t :=
    HasDerivAt.fun_sum fun j _ => H j
  have hc : HasDerivAt (fun u => ∑ j, A j * Real.cos (x u j))
      (∑ j, -(C * force p (t - ∑ k, x t k)) * v j) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    rw [← stationary p A C t (x t) hm j, neg_mul, mul_assoc, ← mul_neg, ← neg_mul]
    exact (H j).cos.const_mul _
  have h := hc.neg.add (((term_deriv p _).comp t ((hasDerivAt_id' t).sub hsum)).const_mul C)
  convert h using 1
  · rfl
  · rw [← Finset.mul_sum, Pi.sub_apply]
    ring

/-- The derivative of the minimized energy exists on a neighbourhood.
Its derivative at zero is the relaxed susceptibility for either potential. -/
theorem relaxed (i : Fin n) (ha : ∀ j, 0 < A j) (hc : 0 ≤ C) :
    (∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ (energy p A C) t) ∧
    HasDerivAt (energy p A C) 0 0 ∧
    HasDerivAt (deriv (energy p A C)) (C / (1 + C * ∑ j, (A j)⁻¹)) 0 := by
  obtain ⟨r,r0,dr,h⟩ := small_chart p i ha hc
  let x := fun t j => phase p (A j) C (r t)
  have ex : energy p A C =ᶠ[𝓝 0] fun t => V p A C t (x t) := by
    filter_upwards [h] with t H
    exact le_antisymm (energy_le i p A C t (.inr hc) (x t)) (le_ciInf H.2.2)
  have sm : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, DifferentiableAt ℝ (phase p (A j) C) (r t) := by
    rw [Filter.eventually_all]
    intro j
    apply dr.continuousAt.eventually
    rw [r0]
    exact ((phase_regular p (A j) C).1.eventually (by simp)).mono fun _ hz =>
      hz.differentiableAt one_ne_zero
  have he : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (energy p A C) (C * force p (r t)) t := by
    filter_upwards [h,sm,eventually_eventually_nhds.mpr ex] with t H hs eq
    have d (j) : DifferentiableAt ℝ (fun u => x u j) t := (hs j).comp t H.1
    have e : t - (∑ j, x t j) = r t := sub_eq_iff_eq_add.mpr H.2.1.symm
    rw [← e]
    exact (envelope p x d H.2.2).congr_of_eventuallyEq eq
  refine ⟨he.mono (fun _ k => k.differentiableAt), by simpa [r0,force_zero] using he.self_of_nhds, ?_⟩
  have F : HasDerivAt (force p) 1 (r 0) := by rw [r0]; exact force_at p
  have D := (F.comp 0 dr).const_mul C
  rw [one_mul,← div_eq_mul_inv] at D
  exact D.congr_of_eventuallyEq (he.mono fun _ k => k.deriv)

/-- Conversion back to ξ for a fixed choice of mass phases, at alignment. -/
theorem aligned {s u b : ℝ} (hs : s^2 = 1) (hu : s*u+b = 0)
    (i : Fin n) (ha : ∀ j, 0 < A j) (hc : 0 ≤ C) :
    HasDerivAt (deriv (fun ξ => energy p A C (s*ξ+b)))
      (C / (1 + C * ∑ j, (A j)⁻¹)) u := by
  have d (t : ℝ) : HasDerivAt (fun ξ => s*ξ+b) s t := by
    simpa using ((hasDerivAt_id' t).const_mul s).add_const b
  have H := (relaxed p i ha hc).2.2
  have E := (relaxed p i ha hc).1
  have H' : HasDerivAt (deriv (energy p A C)) (C / (1 + C * ∑ j, (A j)⁻¹)) (s*u+b) :=
    hu.symm ▸ H
  have D := (H'.comp u (d u)).mul_const s
  rw [mul_assoc, ← sq,hs,mul_one] at D
  apply D.congr_of_eventuallyEq
  have T : Tendsto (fun ξ => s*ξ+b) (𝓝 u) (𝓝 0) := hu ▸ (d u).continuousAt
  filter_upwards [T.eventually E] with t ht
  exact (ht.hasDerivAt.comp t (d t)).deriv

end Relaxation

section Corners
variable (i : Fin n) (p : Bool) (A : Fin n → ℝ) {C : ℝ}

include i in
theorem reflection (hc : 0 ≤ C) (t : ℝ) :
    energy p A C (2*π-t) = energy p A C t := by
  have E (u : ℝ) (x : Fin n → ℝ) : V p A C (-u) (-x) = V p A C u x := by
    have H (z : ℝ) : term p (-z) = term p z := by cases p <;> simp [term]
    simp only [V, Pi.neg_apply, Real.cos_neg, Finset.sum_neg_distrib,
      show -u - -(∑ j, x j) = -(u - ∑ j, x j) by ring, H]
  rw [sub_eq_neg_add, energy_period i p A C (.inr hc)]
  obtain ⟨x,e,_⟩ := realize i p A C t (.inr hc)
  obtain ⟨y,d,_⟩ := realize i p A C (-t) (.inr hc)
  apply le_antisymm
  · rw [e,← E]
    exact energy_le i p A C _ (.inr hc) _
  · rw [d,← E, neg_neg]
    exact energy_le i p A C _ (.inr hc) _

include i in
theorem flat_if_diff (hc : 0 ≤ C) (hd : DifferentiableAt ℝ (energy p A C) π) :
    HasDerivAt (energy p A C) 0 π := by
  have f : HasDerivAt (fun t => 2*π-t) (-1) π := (hasDerivAt_id' π).const_sub _
  have g : HasDerivAt (energy p A C) (deriv (energy p A C) π) (2*π-π) := by
    rw [show 2*π-π = π by ring]; exact hd.hasDerivAt
  have d := (g.comp π f).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (reflection i p A hc t).symm)
  exact hd.hasDerivAt.congr_deriv (by linarith [hd.hasDerivAt.unique d])

include i in
/-- Subtracting the quadratic energy from C t²/2 gives a supremum of affine functions. -/
theorem convex_adjustment (hc : 0 ≤ C) :
    ConvexOn ℝ univ (fun t => C*t^2/2 - energy false A C t) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨x,e,_⟩ := realize i false A C (a*u+b*v) (.inr hc)
  rw [e]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (energy_le i false A C u (.inr hc) x)
      (C*u^2/2)) ha)
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (energy_le i false A C v (.inr hc) x)
      (C*v^2/2)) hb))
  apply le_of_eq
  rw [show b = 1-a by linarith]
  simp only [V,term,Bool.false_eq_true,ite_false]
  ring

include i in
theorem right_slope (hc : 0 ≤ C) :
    ∃ r, HasDerivWithinAt (energy false A C) r (Ici π) π := by
  have h := (convex_adjustment i A hc).differentiableWithinAt_Ioi_of_mem_interior
    (x := π) (by simp)
  have f : DifferentiableWithinAt ℝ (fun t => C*t^2/2) (Ioi π) π := by fun_prop
  have e : DifferentiableWithinAt ℝ (energy false A C) (Ioi π) π := by
    simpa only [Pi.sub_def, sub_sub_cancel] using f.sub h
  exact ⟨_,hasDerivWithinAt_Ioi_iff_Ici.mp e.hasDerivWithinAt⟩

theorem right_compare {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivWithinAt f a (Ici π) π) (hg : HasDerivWithinAt g b (Ici π) π)
    (he : f π = g π) (hle : ∀ t, f t ≤ g t) : a ≤ b := by
  apply le_of_tendsto_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivWithinAt_Ioi_iff_Ici.mpr hf))
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivWithinAt_Ioi_iff_Ici.mpr hg))
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [slope_def_field, he]
  exact div_le_div_of_nonneg_right (sub_le_sub (hle t) le_rfl) (sub_nonneg.mpr (le_of_lt ht))

include i in
theorem reflected_slope (hc : 0 ≤ C) {r : ℝ}
    (h : HasDerivWithinAt (energy p A C) r (Ici π) π) :
    HasDerivWithinAt (energy p A C) (-r) (Iic π) π := by
  have g : HasDerivWithinAt (energy p A C) r (Ici π) (2*π-π) := by
    rw [show 2*π-π = π by ring]; exact h
  have f : HasDerivAt (fun t => 2*π-t) (-1) π := (hasDerivAt_id' π).const_sub _
  have e : MapsTo (fun t => 2*π-t) (Iic π) (Ici π) := fun t ht => by
    change t ≤ π at ht
    change π ≤ 2*π-t
    linarith
  have d := g.comp π f.hasDerivWithinAt e
  rw [mul_neg_one,show energy p A C ∘ (fun t => 2*π-t) = energy p A C from
    funext (reflection i p A hc)] at d
  exact d

theorem join_zero {f : ℝ → ℝ} (hl : HasDerivWithinAt f 0 (Iic π) π)
    (hr : HasDerivWithinAt f 0 (Ici π) π) : DifferentiableAt ℝ f π := by
  have H := hl.union hr
  rw [Iic_union_Ici,hasDerivWithinAt_univ] at H
  exact H.differentiableAt

end Corners

section Quadratic
variable {A : Fin n → ℝ} {C : ℝ} (i : Fin n)

theorem frozen (A x : Fin n → ℝ) (C : ℝ) :
    HasDerivAt (fun t => V false A C t x) (C*(π-∑ j, x j)) π := by
  have H := ((term_deriv false _).comp π
    ((hasDerivAt_id' π).sub_const (∑ j, x j))).const_mul C
  have d := H.const_add (-(∑ j, A j * Real.cos (x j)))
  rw [mul_one] at d
  exact d

include i in
theorem slope_bound (hc : 0 ≤ C) (x : Fin n → ℝ)
    (e : energy false A C π = V false A C π x) {r : ℝ}
    (hr : HasDerivWithinAt (energy false A C) r (Ici π) π) :
    r ≤ C*(π-∑ j, x j) ∧ r ≤ -(C*(π-∑ j, x j)) := by
  refine ⟨right_compare hr (frozen A x C).hasDerivWithinAt e
    (fun t => energy_le i false A C t (.inr hc) x),?_⟩
  have g : HasDerivAt (fun t => V false A C t x) (C*(π-∑ j, x j)) (2*π-π) := by
    rw [show 2*π-π = π by ring]; exact frozen A x C
  have f : HasDerivAt (fun t => 2*π-t) (-1) π := (hasDerivAt_id' π).const_sub _
  have d := g.comp π f
  rw [mul_neg_one] at d
  refine right_compare hr d.hasDerivWithinAt ?_ ?_
  · simpa only [Function.comp_apply, show 2*π-π = π by ring] using e
  · intro t
    rw [← reflection i false A hc t]
    exact energy_le i false A C _ (.inr hc) x

include i in
theorem quadratic_corner (hc : 0 ≤ C) (hd : ¬ DifferentiableAt ℝ (energy false A C) π) :
    ∃ r : ℝ, r < 0 ∧ HasDerivWithinAt (energy false A C) (-r) (Iic π) π ∧
      HasDerivWithinAt (energy false A C) r (Ici π) π := by
  obtain ⟨r,h⟩ := right_slope i A hc
  obtain ⟨x,e,_⟩ := realize i false A C π (.inr hc)
  obtain ⟨h₁,h₂⟩ := slope_bound i hc x e h
  have k := reflected_slope i false A hc h
  refine ⟨r,lt_of_le_of_ne (by linarith) ?_,k,h⟩
  intro h0
  subst r
  rw [neg_zero] at k
  exact hd (join_zero k h)

end Quadratic

section Three
open T001_132
variable {A : Fin 3 → ℝ} {C : ℝ}

theorem determinant_energy (A : Fin 3 → ℝ) (C : ℝ) :
    energy true A C = minEnergy A C := by
  funext t
  simp [energy,V,term,minEnergy,T001_110.potential,sub_eq_add_neg]

theorem compare_minima (hc : 0 < C) (t : ℝ) :
    energy true A C t + C ≤ energy false A C t := by
  obtain ⟨x, e,_⟩ := realize 0 false A C t (.inr hc.le)
  rw [e]
  refine le_trans (add_le_add (energy_le 0 true A C t (.inl rfl) x) le_rfl) ?_
  simp only [V,term,ite_true,Bool.false_eq_true,ite_false]
  linarith [mul_le_mul_of_nonneg_left
    (Real.one_sub_sq_div_two_le_cos (x := t - ∑ j, x j)) hc.le]

theorem threshold_lower {a y : Fin 4 → ℝ} (ha : ∀ j, 0 < a j) (i : Fin 4)
    (h : a i * ∑ j ∈ Finset.univ.erase i, (a j)⁻¹ ≤ 1) (hy : ∑ j, y j = π) :
    2 * a i ≤ ∑ j, a j * (1 - Real.cos (y j)) := by
  let S := Finset.univ.erase i
  have B := cost_lower S ha y
  have q : 0 ≤ ∑ j ∈ S, a j * (1 - Real.cos (y j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha j).le (sub_nonneg.mpr (Real.cos_le_one _))
  have K := (mul_le_mul_of_nonneg_left B (ha i).le)
  rw [← mul_assoc] at K
  have D := K.trans ((mul_le_mul_of_nonneg_right h q).trans (one_mul _).le)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hy ⊢
  rw [show y i = π - ∑ j ∈ S, y j from eq_sub_of_add_eq hy,Real.cos_pi_sub]
  dsimp [S] at D ⊢
  linarith

theorem vertex (A : Fin 3 → ℝ) (C : ℝ) (i : Fin 3) :
    V false A C π (π • axis i) + ∑ j, A j = 2 * A i := by
  have e : (∑ j, (π • axis i) j) = π := by
    simp [← Finset.mul_sum, axis_sum]
  rw [V,e,sub_self]
  rw [show term false 0 = 0 by norm_num [term],mul_zero,add_zero,neg_add_eq_sub]
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [axis]; ring
  · intro j _ hj
    simp [axis,hj]
  · simp

theorem light_mass (ha : ∀ j, 0 < A j) (hc : 0 < C) (i : Fin 3)
    (hi : A i ≤ 2 * T001_110.susceptibility A C) :
    DifferentiableAt ℝ (energy false A C) π := by
  have t : weight A C i.succ ≤ 2 * T001_110.susceptibility A C := by simpa [weight] using hi
  have hd := (differentiableAt_pi ha hc).mpr ⟨i.succ,t⟩
  rw [← determinant_energy] at hd
  have ht := (threshold ha hc i.succ).mp t
  obtain ⟨x,e,_⟩ := realize 0 true A C π (.inl rfl)
  have he := threshold_lower (weight_pos ha hc) i.succ ht (four_sum π x)
  rw [← cost_eq] at he
  have hx : V true A C π x = T001_110.potential A C π x := by
    simp [V,term,T001_110.potential,sub_eq_add_neg]
  simp only [weight,Fin.cons_succ] at he
  have v := vertex A C i
  have hu := energy_le i false A C π (.inr hc.le) (π • axis i)
  have hl : energy true A C π + C = energy false A C π := by
    refine le_antisymm (compare_minima hc π) ?_
    rw [e,hx]
    linarith
  obtain ⟨r,h⟩ := right_slope i A hc.le
  have hr := right_compare ((flat_if_diff i true A hc.le hd).add_const C).hasDerivWithinAt
    h hl (compare_minima hc)
  obtain ⟨y,d,_⟩ := realize i false A C π (.inr hc.le)
  obtain ⟨ha',hb'⟩ := slope_bound i hc.le y d h
  have hz : r = 0 := by linarith
  subst r
  exact join_zero (by simpa using reflected_slope i false A hc.le h) h

/-- A zero-residual minimum at π must put an odd multiple of π on at least
one mass coordinate. -/
theorem flipped (ha : ∀ j, 0 < A j) (x : Fin 3 → ℝ)
    (hx : ∀ y, V false A C π x ≤ V false A C π y) (hs : π - ∑ j, x j = 0) :
    ∃ i, Real.cos (x i) = -1 := by
  by_contra! h
  have z (j) : (x j : Real.Angle) = 0 := by
    have H := stationary false A C π x hx j
    rw [hs,force_zero,mul_zero] at H
    have E := (mul_eq_zero.mp H).resolve_left (ha j).ne'
    have P := Real.sin_sq_add_cos_sq (x j)
    rw [E] at P
    have F : (Real.cos (x j) - 1) * (Real.cos (x j) + 1) = 0 := by nlinarith
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_right (by
      intro e; exact h j (by linarith)))
    obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp h1
    exact coe_eq_zero_iff.mpr ⟨k,by rw [zsmul_eq_mul,hk]⟩
  have e : (π : Real.Angle) = 0 := by
    rw [sub_eq_zero.mp hs,angle_sum]
    simp [z]
  have a := congrArg Real.Angle.cos e
  norm_num at a

theorem light_necessary (ha : ∀ j, 0 < A j) (hc : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ y, V false A C π x ≤ V false A C π y) (i : Fin 3)
    (hi : Real.cos (x i) = -1) :
    A i ≤ 2 * T001_110.susceptibility A C := by
  let S := Finset.univ.erase i
  let T := C⁻¹ + ∑ j ∈ S, (A j)⁻¹
  have pos : 0 < T := add_pos_of_pos_of_nonneg (inv_pos.mpr hc)
    (Finset.sum_nonneg fun j _ => (inv_pos.mpr (ha j)).le)
  let v := fun j => if j = i then -T else (A j)⁻¹
  have vs : (∑ j, v j) = -C⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have cut : ∑ j ∈ S, v j = ∑ j ∈ S, (A j)⁻¹ :=
      Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
    change v i + (∑ j ∈ S, v j) = _
    rw [cut, show v i = -T by simp [v]]
    dsimp [T]
    ring
  have bound : ∑ j ∈ S, A j * Real.cos (x j) * v j ^ 2 ≤ ∑ j ∈ S, (A j)⁻¹ := by
    refine Finset.sum_le_sum fun j hj => ?_
    have h := ha j
    rw [show v j = (A j)⁻¹ from ite_eq_right (Finset.mem_erase.mp hj).1]
    field_simp
    exact Real.cos_le_one _
  have min : IsLocalMin (V false A C π) x := Eventually.of_forall hx
  have P := T001_99.secondVariation_nonneg_of_isLocalMin
    (first_line false A C π) (second_line false A C π) min v
  rw [second,vs,← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi,
    show v i = -T by simp [v],show stiffness false (π - ∑ j, x j) = 1 by rfl,
    mul_one,show C * (-C⁻¹)^2 = C⁻¹ by field_simp] at P
  have B : A i * T ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ pos
    dsimp [T,S] at *
    linarith
  have bi : A i * (C⁻¹ + ∑ j, (A j)⁻¹) ≤ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),add_left_comm, mul_add,
      mul_inv_cancel₀ (ha i).ne']
    change 1 + A i * T ≤ 2
    linarith
  rw [susceptibility_weight ha hc, Fin.sum_univ_succ]
  simp only [weight,Fin.cons_zero,Fin.cons_succ]
  rw [← div_eq_mul_inv, le_div_iff₀ (add_pos_of_pos_of_nonneg (inv_pos.mpr hc)
    (Finset.sum_nonneg fun j _ => (inv_pos.mpr (ha j)).le))]
  exact bi

/-- For three positive mass coefficients and C > 0, the quadratic model
can collapse at π only onto a mass coordinate. -/
theorem quadratic_at_pi (ha : ∀ j, 0 < A j) (hc : 0 < C) :
    DifferentiableAt ℝ (energy false A C) π ↔
      ∃ i, A i ≤ 2 * T001_110.susceptibility A C := by
  constructor
  · intro hd
    obtain ⟨x,e,hx⟩ := realize 0 false A C π (.inr hc.le)
    obtain ⟨L,R⟩ := slope_bound 0 hc.le x e
      (flat_if_diff 0 false A hc.le hd).hasDerivWithinAt
    have hs : π - ∑ j, x j = 0 :=
      (mul_eq_zero.mp (show C*(π - ∑ j, x j) = 0 by linarith)).resolve_left hc.ne'
    obtain ⟨i,hi⟩ := flipped ha x hx hs
    exact ⟨i,light_necessary ha hc x hx i hi⟩
  · rintro ⟨i,h⟩
    exact light_mass ha hc i h

/-- The determinant model also allows the anomalous cosine to be the light term. -/
theorem cosine_at_pi (ha : ∀ j, 0 < A j) (hc : 0 < C) :
    DifferentiableAt ℝ (energy true A C) π ↔
      C ≤ 2 * T001_110.susceptibility A C ∨ DifferentiableAt ℝ (energy false A C) π := by
  rw [determinant_energy, differentiableAt_pi ha hc, quadratic_at_pi ha hc]
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.cases with
    | zero => exact Or.inl (by simpa [weight] using h)
    | succ j => exact Or.inr ⟨j,by simpa [weight] using h⟩
  · rintro (h|⟨j,h⟩)
    · exact ⟨0,by simpa [weight] using h⟩
    · exact ⟨j.succ,by simpa [weight] using h⟩

theorem corner (ha : ∀ j, 0 < A j) (hc : 0 < C) (p : Bool)
    (hd : ¬ DifferentiableAt ℝ (energy p A C) π) :
    ∃ r : ℝ, r < 0 ∧ HasDerivWithinAt (energy p A C) (-r) (Iic π) π ∧
      HasDerivWithinAt (energy p A C) r (Ici π) π := by
  cases p
  · exact quadratic_corner 0 hc.le hd
  · rw [determinant_energy] at hd ⊢
    obtain ⟨x,_,_,_,hn,hl,hr⟩ := T001_140.cusp_derivatives (fun i => (ha i).le) hc.le hd
    exact ⟨_,hn,hl,hr⟩

theorem different_corners :
    DifferentiableAt ℝ (energy true (fun _ : Fin 3 => 1) (1/4)) π ∧
    ¬ DifferentiableAt ℝ (energy false (fun _ : Fin 3 => 1) (1/4)) π := by
  have ha (j : Fin 3) : (0:ℝ) < (fun _ : Fin 3 => (1:ℝ)) j := zero_lt_one
  have h : (0:ℝ) < 1/4 := by norm_num
  rw [cosine_at_pi ha h, quadratic_at_pi ha h]
  norm_num [T001_110.susceptibility]

end Three

/-- Either sign of the physical target gives the same period in ξ.
Optimizing over all real lifts already includes every translated branch. -/
theorem branches (i : Fin n) (p : Bool) (A : Fin n → ℝ) {C s : ℝ}
    (hc : p = true ∨ 0 ≤ C) (hs : s^2 = 1) (b ξ : ℝ) (k : ℤ) :
    energy p A C (s * (ξ + k • (2*π)) + b) = energy p A C (s*ξ+b) := by
  have H := energy_period i p A C hc
  rcases sq_eq_one_iff.mp hs with h|h
  · rw [h,show 1 * (ξ + k • (2*π)) + b = 1*ξ + b + k • (2*π) by ring]
    exact H.zsmul k _
  · rw [h,show -1 * (ξ + k • (2*π)) + b = -1*ξ + b + (-k) • (2*π) by
      rw [neg_smul]; ring]
    exact H.zsmul (-k) _

/-- At fixed phases, the quadratic potential is periodic in ξ exactly at zero strength. -/
theorem fixed_physical (A x : Fin n → ℝ) (C b : ℝ) {s : ℝ} (hs : s^2 = 1) :
    Function.Periodic (fun ξ => V false A C (s * ξ + b) x) (2*π) ↔ C = 0 := by
  constructor
  · intro h
    have e := h (s * ((∑ j, x j) - b))
    dsimp only at e
    have z : s * (s * ((∑ j, x j) - b)) + b = ∑ j, x j := by
      rw [← mul_assoc, ← sq,hs,one_mul,sub_add_cancel]
    rw [show s * (s * ((∑ j, x j) - b) + 2*π) + b = (∑ j, x j) + s*(2*π) by
      rw [mul_add]; linarith,z] at e
    simpa [V,term,mul_pow,hs] using e
  · rintro rfl u
    simp [V]

/-- The nonzero-coupling formula for the susceptibility needs positive
mass coefficients. A zero coefficient instead makes both derivatives zero. -/
theorem massless_response (p : Bool) (A : Fin n → ℝ) (i : Fin n) (hi : A i = 0)
    {C : ℝ} (hc : 0 ≤ C) (t : ℝ) :
    HasDerivAt (energy p A C) 0 t ∧ HasDerivAt (deriv (energy p A C)) 0 t := by
  have E : energy p A C = fun _ => energy p A C 0 :=
    funext fun u => zero_mass i p A C u (.inr hc) hi 0
  rw [E]
  simp
  exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

/-- At the cancelling prescription on the covariant branch, varying θ
at fixed α does not change the argument of the minimized potential. -/
theorem cancelling (p : Bool) (A α : Fin n → ℝ) (C θ : ℝ) :
    energy p A C (option false θ α + ∑ j, α j) = energy p A C 0 := by
  rw [real_basis]
  rfl

/-- The negative sign from the printed logarithmic coupling. -/
theorem negative_change (b : Bool) (f B D θ q r : ℝ) (m α φ v : Fin n → ℝ) :
    lag f B D (-1) (option b (θ + 2*n*r) (fun i => α i - 2*r)) q m
      (fun i => α i - 2*r) (fun i => φ i + 2*r) v -
      lag f B D (-1) (option b θ α) q m α φ v = -4*n*r*q := by
  rw [rotation]
  ring

end

def eliminate_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_151.eliminate"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 222
    lineEnd := 226
    latexLabel := some "eq:Vecchia-Veneziano" }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def covariant_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_151.covariant_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 232
    lineEnd := 241
    latexLabel := some "eq:options2" }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def real_basis_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_151.real_basis"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 243
    lineEnd := 248
    latexLabel := some "eq:options3" }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def relaxed_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_151.relaxed"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 222
    lineEnd := 226
    latexLabel := some "eq:Vecchia-Veneziano" }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def cosine_at_pi_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_151.cosine_at_pi"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 222
    lineEnd := 226
    latexLabel := some "eq:Vecchia-Veneziano" }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_151
