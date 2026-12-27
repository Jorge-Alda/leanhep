/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constant commuting fluxes on a rectangular four-torus

We work on a fundamental box of positive side lengths, with orientation 0123.
For a linear Abelian potential we evaluate the curvature, the two compositions
of the face transitions and the integrated charge. The diagonal extension uses
the ordinary fundamental trace. Requiring the two compositions to agree gives
the strict cocycle. Allowing them to differ by a scalar in the centre gives
projective gluing. The latter is a separate choice of boundary conditions.

The source is Ai:2024vfa (arXiv:2403.00747v1), `torus.tex` lines 165–207
and 260. The calculation concerns constant diagonal curvatures.
Signed by @arossia94 | model: gpt-6.2-astra | effort: ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_172

noncomputable section
open MeasureTheory
open scoped BigOperators

/-- Independent components ordered as 01, 02, 03, 12, 13, 23. -/
def pf (x : Fin 6 → ℝ) : ℝ := x 0 * x 5 - x 1 * x 4 + x 2 * x 3

def charge {d : ℕ} (x : Fin d → Fin 6 → ℝ) : ℝ := ∑ a, pf (x a)

def TraceZero {d : ℕ} (x : Fin d → Fin 6 → ℝ) : Prop := ∀ j, ∑ a, x a j = 0

def IntegralFlux {d : ℕ} (x : Fin d → Fin 6 → ℝ) : Prop :=
  ∀ a j, ∃ z : ℤ, x a j = z

def CentralFlux {d : ℕ} (x : Fin d → Fin 6 → ℝ) : Prop :=
  ∃ (t : Fin 6 → ℤ) (n : Fin d → Fin 6 → ℤ),
    ∀ a j, x a j = (n a j : ℝ) + (t j : ℝ) / d

def twoPlanes {R : Type*} [Zero R] (l r : R) (j : Fin 6) : R :=
  if j = 0 then l else if j = 5 then r else 0

theorem twoPlanes_pf (l r : ℝ) : pf (twoPlanes l r) = l * r := by
  norm_num [pf, twoPlanes]

theorem twoPlanes_trace {d : ℕ} (l r : Fin d → ℝ)
    (hl : ∑ a, l a = 0) (hr : ∑ a, r a = 0) :
    TraceZero (fun a => twoPlanes (l a) (r a)) := by
  intro j
  by_cases hj : j = 0
  · simpa [twoPlanes, hj] using hl
  · by_cases hk : j = 5
    · simpa [twoPlanes, hj, hk] using hr
    · simp [twoPlanes, hj, hk]

theorem twoPlanes_integral {d : ℕ} (l r : Fin d → ℤ) :
    IntegralFlux (fun a => twoPlanes (l a : ℝ) (r a : ℝ)) := by
  intro a j
  refine ⟨twoPlanes (l a) (r a) j, ?_⟩
  simp only [twoPlanes]
  split <;> simp_all

theorem twoPlanes_charge {d : ℕ} (l r : Fin d → ℝ) :
    charge (fun a => twoPlanes (l a) (r a)) = ∑ a, l a * r a := by
  simp [charge, twoPlanes_pf]

theorem pf_integral (x : Fin 6 → ℝ) (hx : ∀ j, ∃ z : ℤ, x j = z) :
    ∃ k : ℤ, pf x = k := by
  choose z hz using hx
  refine ⟨z 0 * z 5 - z 1 * z 4 + z 2 * z 3, ?_⟩
  simp [pf, hz]

theorem strict_charge_integral {d : ℕ} (x : Fin d → Fin 6 → ℝ) (hi : IntegralFlux x) :
    ∃ k : ℤ, charge x = k := by
  choose k hk using fun a => pf_integral (x a) (hi a)
  exact ⟨∑ a, k a, by simp [charge, hk]⟩

theorem trace_one_charge (x : Fin 1 → Fin 6 → ℝ) (hx : TraceZero x) : charge x = 0 := by
  have h (j : Fin 6) : x 0 j = 0 := by simpa using hx j
  simp [charge, pf, h]

theorem strict_two_charge_even (x : Fin 2 → Fin 6 → ℝ) (hx : TraceZero x)
    (hi : IntegralFlux x) : ∃ k : ℤ, charge x = 2 * (k : ℝ) := by
  have h (j : Fin 6) : x 1 j = -x 0 j := by
    have := hx j
    rw [Fin.sum_univ_two] at this
    linarith
  obtain ⟨k, hk⟩ := pf_integral (x 0) (hi 0)
  refine ⟨k, ?_⟩
  rw [← hk, charge, Fin.sum_univ_two]
  simp [pf, h]
  ring

def unitEntry {d : ℕ} (i a : Fin d) : ℤ := if a = i then 1 else 0

theorem unitEntry_sum {d : ℕ} (i : Fin d) :
    ∑ a, (unitEntry i a : ℝ) = 1 := by
  simp [unitEntry]

theorem unitEntry_pair {d : ℕ} (i j : Fin d) :
    ∑ a, (unitEntry i a : ℝ) * (unitEntry j a : ℝ) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [unitEntry]
  · simp [unitEntry, h, Ne.symm h]

/-- At rank three or greater, two differences of coordinate vectors with a single
common entry realize charge one. Scaling the second gives every integer. -/
theorem strict_charge_realize {d : ℕ} (hd : 3 ≤ d) (k : ℤ) :
    ∃ x : Fin d → Fin 6 → ℝ, TraceZero x ∧ IntegralFlux x ∧ charge x = k := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  let b : Fin d := ⟨2, by omega⟩
  let l := fun a => unitEntry i a - unitEntry j a
  let r := fun a => k * (unitEntry i a - unitEntry b a)
  refine ⟨fun a => twoPlanes (l a : ℝ) (r a : ℝ), ?_, twoPlanes_integral l r, ?_⟩
  · apply twoPlanes_trace
    · simp [l, Finset.sum_sub_distrib, unitEntry_sum]
    · simp [r, ← Finset.mul_sum, Finset.sum_sub_distrib, unitEntry_sum]
  · rw [twoPlanes_charge]
    simp only [l, r, Int.cast_mul, Int.cast_sub, mul_left_comm _ (k : ℝ),
      ← Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib, unitEntry_pair]
    simp [i, j, b]

theorem strict_two_realize (k : ℤ) :
    ∃ x : Fin 2 → Fin 6 → ℝ, TraceZero x ∧ IntegralFlux x ∧ charge x = 2 * (k : ℝ) := by
  let l := fun a : Fin 2 => unitEntry 0 a - unitEntry 1 a
  let r := fun a => k * l a
  refine ⟨fun a => twoPlanes (l a : ℝ) (r a : ℝ), ?_, twoPlanes_integral l r, ?_⟩
  · apply twoPlanes_trace <;> norm_num [l, r, Fin.sum_univ_two, unitEntry]
  · rw [twoPlanes_charge]
    norm_num [l, r, Fin.sum_univ_two, unitEntry]
    ring

theorem twoPlanes_central {d : ℕ} (l r : Fin d → ℤ) (u v : ℤ) :
    CentralFlux (fun a => twoPlanes ((l a : ℝ) + (u : ℝ) / d) ((r a : ℝ) + (v : ℝ) / d)) := by
  refine ⟨twoPlanes u v, fun a => twoPlanes (l a) (r a), ?_⟩
  intro a j
  by_cases hj : j = 0 <;> by_cases hk : j = 5 <;> simp [twoPlanes, hj, hk]

/-- Two distinct centered coordinate vectors have scalar product `-1 / d`.
    Scaling one vector gives every charge with denominator dividing `d`. -/
theorem central_charge_realize {d : ℕ} (hd : 2 ≤ d) (k : ℤ) :
    ∃ x : Fin d → Fin 6 → ℝ, TraceZero x ∧ CentralFlux x ∧ charge x = (k : ℝ) / d := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  let l := fun a => unitEntry i a
  let r := fun a => -k * unitEntry j a
  let p := fun a => (l a : ℝ) + ((-1 : ℤ) : ℝ) / d
  let q := fun a => (r a : ℝ) + (k : ℝ) / d
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  refine ⟨fun a => twoPlanes (p a) (q a), ?_, twoPlanes_central l r (-1) k, ?_⟩
  · apply twoPlanes_trace
    · simp [p, l, Finset.sum_add_distrib, unitEntry_sum]
      field_simp [hd']
      ring
    · simp [q, r, Finset.sum_add_distrib, ← Finset.mul_sum, unitEntry_sum]
      field_simp [hd']
      ring
  · rw [twoPlanes_charge]
    simp only [p, q, l, r, Int.cast_mul, Int.cast_neg, Int.cast_one, add_mul, mul_add,
      Finset.sum_add_distrib, mul_left_comm _ (-(k : ℝ)), ← Finset.mul_sum,
      ← Finset.sum_mul, unitEntry_sum, unitEntry_pair]
    simp [i, j]
    field_simp
    ring

/-- The traceless rank-one case admits the zero array in either sector. -/
theorem one_charge_realize :
    ∃ x : Fin 1 → Fin 6 → ℝ, TraceZero x ∧ IntegralFlux x ∧ CentralFlux x ∧ charge x = 0 := by
  refine ⟨fun _ _ => 0, ?_, ?_, ?_, ?_⟩
  · intro j
    simp
  · exact fun _ _ => ⟨0, by simp⟩
  · exact ⟨fun _ => 0, fun _ _ => 0, by simp⟩
  · simp [charge, pf]

/-- Upper triangle in the face order 01, 02, 03, 12, 13, 23. -/
def upper (f : Fin 6 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, f 0, f 1, f 2], ![0, 0, f 3, f 4], ![0, 0, 0, f 5], ![0, 0, 0, 0]]

def skewField (f : Fin 6 → ℝ) (i j : Fin 4) : ℝ := upper f i j - upper f j i

theorem skewField_swap (f : Fin 6 → ℝ) (i j : Fin 4) :
    skewField f j i = -skewField f i j := by simp [skewField]

/-- Translation along a single coordinate axis on the covering space. -/
def along (x : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) : Fin 4 → ℝ :=
  fun k => x k + if i = k then t else 0

def linearValue (c x : Fin 4 → ℝ) : ℝ := ∑ k, c k * x k

theorem linearValue_along (c x : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    linearValue c (along x i t) = linearValue c x + c i * t := by
  simp [linearValue, along, mul_add, Finset.sum_add_distrib, mul_ite]

theorem linearValue_deriv (c x : Fin 4 → ℝ) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => linearValue c (along x i s)) (c i) t := by
  simp_rw [linearValue_along]
  simpa using (hasDerivAt_id t).const_mul (c i) |>.const_add (linearValue c x)

/-- Triangular gauge on the universal cover. -/
def connectionComponent (f : Fin 6 → ℝ) (j : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  linearValue (fun i => upper f i j) x

theorem connection_curvature (f : Fin 6 → ℝ) (i j : Fin 4) (x : Fin 4 → ℝ) :
    deriv (fun s => connectionComponent f j (along x i s)) 0 -
      deriv (fun s => connectionComponent f i (along x j s)) 0 = skewField f i j := by
  exact congrArg₂ (· - ·) (linearValue_deriv _ _ _ _).deriv (linearValue_deriv _ _ _ _).deriv

/-- A real lift of the transition angle, with A(x+Lᵢeᵢ) = A(x)+dχᵢ. -/
def transitionAngle (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  linearValue (fun j => L i * upper f i j) x

theorem transition_compensates (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) (i j : Fin 4) :
    HasDerivAt (fun s => transitionAngle f L (along x j s) i)
      (connectionComponent f j (along x i (L i)) - connectionComponent f j x) 0 := by
  simp only [connectionComponent, linearValue_along, add_sub_cancel_left]
  simpa [transitionAngle, mul_comm] using linearValue_deriv (fun j => L i * upper f i j) x j 0

def unitPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
def transitionPhase (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) (i : Fin 4) : ℂ :=
  unitPhase (transitionAngle f L x i)

theorem transitionPhase_unit (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) (i : Fin 4) :
    ‖transitionPhase f L x i‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem transitionPhase_derivative (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) (i j : Fin 4) :
    HasDerivAt (fun s => transitionPhase f L (along x j s) i)
      (transitionPhase f L x i *
        (((connectionComponent f j (along x i (L i)) - connectionComponent f j x : ℝ) : ℂ) *
          Complex.I)) 0 := by
  have h0 : along x j 0 = x := by ext k; simp [along]
  simpa only [transitionPhase, unitPhase, h0] using
    ((transition_compensates f L x i j).ofReal_comp.mul_const Complex.I).cexp

/-- Oriented corner ratio, with the transition in direction i evaluated at x + Lⱼeⱼ
in the numerator. The denominator is a product of complex exponentials. -/
def cornerRatio (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) (i j : Fin 4) : ℂ :=
  (transitionPhase f L (along x j (L j)) i * transitionPhase f L x j) /
  (transitionPhase f L (along x i (L i)) j * transitionPhase f L x i)

theorem corner_denominator_ne_zero (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) (i j : Fin 4) :
    transitionPhase f L (along x i (L i)) j * transitionPhase f L x i ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem cornerRatio_eq (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) (i j : Fin 4) :
    cornerRatio f L x i j = unitPhase (L i * L j * skewField f i j) := by
  unfold cornerRatio transitionPhase unitPhase transitionAngle
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  simp only [linearValue_along, skewField]
  push_cast
  ring

theorem unitPhase_one_iff (t : ℝ) :
    unitPhase t = 1 ↔ ∃ z : ℤ, t / (2 * Real.pi) = z := by
  rw [unitPhase, Complex.exp_eq_one_iff]
  have hp := Real.two_pi_pos.ne'
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, (div_eq_iff hp).2 ?_⟩
    simpa using congrArg Complex.im hz
  · rintro ⟨z, hz⟩
    rw [(div_eq_iff hp).1 hz]
    refine ⟨z, ?_⟩
    push_cast
    ring

def faceLo : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def faceHi : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
/-- Flux through a positively oriented coordinate face, measured in units of 2π. -/
def normalizedFlux (f : Fin 6 → ℝ) (L : Fin 4 → ℝ) (a : Fin 6) : ℝ :=
  L (faceLo a) * L (faceHi a) * f a / (2 * Real.pi)

theorem skewField_face (f : Fin 6 → ℝ) (a : Fin 6) :
    skewField f (faceLo a) (faceHi a) = f a := by
  fin_cases a <;> simp [faceLo, faceHi, skewField, upper]

/-- Realise arbitrary face fluxes on a box with positive edge lengths. -/
def curvatureOfFlux (q : Fin 6 → ℝ) (L : Fin 4 → ℝ) (a : Fin 6) : ℝ :=
  (2 * Real.pi) * q a / (L (faceLo a) * L (faceHi a))

theorem normalizedFlux_of_flux (q : Fin 6 → ℝ) (L : Fin 4 → ℝ) (hL : ∀ i, 0 < L i) :
    normalizedFlux (curvatureOfFlux q L) L = q := by
  funext a
  unfold normalizedFlux curvatureOfFlux
  field_simp [(hL _).ne', Real.pi_ne_zero]

theorem cornerRatio_face_eq (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) (a : Fin 6) :
    cornerRatio f L x (faceLo a) (faceHi a) =
      unitPhase (2 * Real.pi * normalizedFlux f L a) := by
  rw [cornerRatio_eq, skewField_face]
  congr 1
  unfold normalizedFlux
  field_simp [Real.pi_ne_zero]

/-- The measured flux is the surface integral of the oriented curvature component
on the coordinate rectangle of a positive box, divided by 2π. -/
theorem face_integral_eq_normalizedFlux (f : Fin 6 → ℝ) (L : Fin 4 → ℝ)
    (hL : ∀ i, 0 < L i) (a : Fin 6) :
    (∫ _ : Fin 2 → ℝ in Set.Icc 0 ![L (faceLo a), L (faceHi a)],
      skewField f (faceLo a) (faceHi a)) / (2 * Real.pi) = normalizedFlux f L a := by
  have hside : (0 : Fin 2 → ℝ) ≤ ![L (faceLo a), L (faceHi a)] := by
    intro i
    fin_cases i <;> exact (hL _).le
  rw [setIntegral_const, measureReal_def, Real.volume_Icc_pi_toReal hside, smul_eq_mul,
    skewField_face]
  simp [Fin.prod_univ_succ, normalizedFlux]

/-- Strict corner compatibility on all six faces is equivalent to integer flux on each. -/
theorem six_corner_quantization (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) :
    (∀ a, cornerRatio f L x (faceLo a) (faceHi a) = 1) ↔
      ∀ a, ∃ z : ℤ, normalizedFlux f L a = z := by
  simp only [cornerRatio_eq, skewField_face, unitPhase_one_iff, normalizedFlux]

/-- In transition-function form the strict cocycle compares the two products around
the corner. Nonvanishing of the return path follows from the exponential formula. -/
theorem transition_cocycle_iff_integer_flux (f : Fin 6 → ℝ) (L x : Fin 4 → ℝ) :
    (∀ a, transitionPhase f L (along x (faceHi a) (L (faceHi a))) (faceLo a) *
            transitionPhase f L x (faceHi a) =
          transitionPhase f L (along x (faceLo a) (L (faceLo a))) (faceHi a) *
            transitionPhase f L x (faceLo a)) ↔
      ∀ a, ∃ z : ℤ, normalizedFlux f L a = z := by
  rw [← six_corner_quantization f L x]
  simp only [cornerRatio, div_eq_one_iff_eq (corner_denominator_ne_zero f L x _ _)]

/-- Euclidean Hodge star on the six upper components with ε₀₁₂₃ = +1. -/
def hodgeComponents (f : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![f 5, -f 4, f 3, f 2, -f 1, f 0]

def orderedContraction (f : Fin 6 → ℝ) : ℝ :=
  ∑ i, ∑ j, skewField f i j * skewField (hodgeComponents f) i j

theorem orderedContraction_eq (f : Fin 6 → ℝ) :
    orderedContraction f = 4 * pf f := by
  simp [orderedContraction, Fin.sum_univ_succ, skewField, upper, hodgeComponents, pf]
  ring

theorem contraction_integrableOn (f : Fin 6 → ℝ) (L : Fin 4 → ℝ) :
    IntegrableOn (fun _ : Fin 4 → ℝ => orderedContraction f) (Set.Icc 0 L) volume := by
  exact integrableOn_const isCompact_Icc.measure_ne_top

/-- Integral of the ordered component contraction on the positive box, with Abelian
normalization 1/(16π²) and no trace factor. The coordinate order is 0,1,2,3. -/
theorem box_charge_eq_pf (f : Fin 6 → ℝ) (L : Fin 4 → ℝ) (hL : ∀ i, 0 < L i) :
    (∫ _ : Fin 4 → ℝ in Set.Icc 0 L, orderedContraction f) / (16 * Real.pi ^ 2) =
      pf (normalizedFlux f L) := by
  have hside : (0 : Fin 4 → ℝ) ≤ L := fun i => (hL i).le
  rw [setIntegral_const, measureReal_def, Real.volume_Icc_pi_toReal hside,
    smul_eq_mul, orderedContraction_eq]
  simp [Fin.prod_univ_succ, pf, normalizedFlux, faceLo, faceHi]
  field_simp [Real.pi_ne_zero]
  ring

/-- Integer Pfaffian in the same ordered coordinate basis. -/
def pfInt (t : Fin 6 → ℤ) : ℤ := t 0 * t 5 - t 1 * t 4 + t 2 * t 3

theorem pfInt_cast (t : Fin 6 → ℤ) :
    (pfInt t : ℝ) = pf (fun j => (t j : ℝ)) := by
  simp [pfInt, pf]

theorem centered_product {d : ℕ} (hd : 0 < d) (x : Fin d → Fin 6 → ℝ)
    (hx : TraceZero x) (t : Fin 6 → ℤ) (n : Fin d → Fin 6 → ℤ)
    (hn : ∀ a j, x a j = (n a j : ℝ) + (t j : ℝ) / d) (i j : Fin 6) :
    ∑ a, ((n a i : ℝ) * (n a j : ℝ)) =
      (∑ a, x a i * x a j) + (t i : ℝ) * t j / d := by
  have hr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he (a : Fin d) : (n a i : ℝ) * (n a j : ℝ) =
      x a i * x a j - x a i * ((t j : ℝ) / d) - x a j * ((t i : ℝ) / d) +
        ((t i : ℝ) / d) * ((t j : ℝ) / d) := by
    rw [hn a i, hn a j]
    ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hx i, hx j,
    zero_mul, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- For a traceless array x = n + t/d of positive rank d with integral n and t,
the charge equals the sum of the row Pfaffians of n minus Pf(t)/d. -/
theorem charge_fixed_class_exact {d : ℕ} (hd : 0 < d) (x : Fin d → Fin 6 → ℝ)
    (hx : TraceZero x) (t : Fin 6 → ℤ) (n : Fin d → Fin 6 → ℤ)
    (hn : ∀ a j, x a j = (n a j : ℝ) + (t j : ℝ) / d) :
    charge x = ((∑ a, pfInt (n a) : ℤ) : ℝ) - pf (fun j => (t j : ℝ)) / d := by
  have hp := centered_product hd x hx t n hn
  simp only [charge, pfInt, pf, Int.cast_sum, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hp]
  ring

theorem charge_fixed_class {d : ℕ} (hd : 0 < d) (x : Fin d → Fin 6 → ℝ)
    (hx : TraceZero x) (t : Fin 6 → ℤ) (n : Fin d → Fin 6 → ℤ)
    (hn : ∀ a j, x a j = (n a j : ℝ) + (t j : ℝ) / d) :
    ∃ k : ℤ, charge x = (k : ℝ) - pf (fun j => (t j : ℝ)) / d :=
  ⟨_, charge_fixed_class_exact hd x hx t n hn⟩

/-- For a positive rank d and traceless x = n + t/d with integral n and t,
the charge is integral precisely when d divides the Pfaffian of t. -/
theorem fixed_class_integral_iff {d : ℕ} (hd : 0 < d) (x : Fin d → Fin 6 → ℝ)
    (hx : TraceZero x) (t : Fin 6 → ℤ) (n : Fin d → Fin 6 → ℤ)
    (hn : ∀ a j, x a j = (n a j : ℝ) + (t j : ℝ) / d) :
    (∃ z : ℤ, charge x = (z : ℝ)) ↔ (d : ℤ) ∣ pfInt t := by
  let k := ∑ a, pfInt (n a)
  have he : charge x = (k : ℝ) - (pfInt t : ℝ) / d := by
    rw [pfInt_cast]
    exact charge_fixed_class_exact hd x hx t n hn
  have hr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · rintro ⟨z, hz⟩
    have hdiv : (pfInt t : ℝ) / d = (k : ℝ) - z := by
      rw [← hz, he]
      ring
    refine ⟨k - z, ?_⟩
    rw [mul_comm]
    exact_mod_cast (div_eq_iff hr).mp hdiv
  · rintro ⟨m, hm⟩
    refine ⟨k - m, ?_⟩
    rw [he, hm, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
    field_simp

theorem central_charge_integral_multiple {d : ℕ} (hd : 0 < d) (x : Fin d → Fin 6 → ℝ)
    (hx : TraceZero x) (hc : CentralFlux x) : ∃ k : ℤ, charge x = (k : ℝ) / d := by
  obtain ⟨t, n, hn⟩ := hc
  obtain ⟨k, hk⟩ := charge_fixed_class hd x hx t n hn
  refine ⟨k * d - pfInt t, ?_⟩
  have hr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hk]
  push_cast
  rw [pfInt_cast]
  field_simp

/-- At positive rank, lifts with prescribed column sums −t and total row Pfaffian k
give traceless fluxes of charge k − Pf(t)/d. -/
theorem realize_from_lifts {d : ℕ} (hd : 0 < d) (t : Fin 6 → ℤ)
    (n : Fin d → Fin 6 → ℤ) (hs : ∀ j, ∑ a, n a j = -t j) (k : ℤ)
    (hk : ∑ a, pfInt (n a) = k) :
    ∃ (x : Fin d → Fin 6 → ℝ), TraceZero x ∧
      (∃ n' : Fin d → Fin 6 → ℤ, ∀ a j, x a j = (n' a j : ℝ) + (t j : ℝ) / d) ∧
      charge x = (k : ℝ) - pf (fun j => (t j : ℝ)) / d := by
  let x (a : Fin d) (j : Fin 6) : ℝ := n a j + (t j : ℝ) / d
  have hr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hx : TraceZero x := by
    intro j
    simp only [x, Finset.sum_add_distrib, ← Int.cast_sum, hs, Int.cast_neg,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  exact ⟨x, hx, ⟨n, fun _ _ => rfl⟩, hk ▸ charge_fixed_class_exact hd x hx t n (fun _ _ => rfl)⟩

/-- At every rank at least three, every integral translate occurs for each fixed class. -/
theorem fixed_class_realize_ge_three {d : ℕ} (hd : 3 ≤ d) (t : Fin 6 → ℤ) (k : ℤ) :
    ∃ (x : Fin d → Fin 6 → ℝ), TraceZero x ∧
      (∃ n : Fin d → Fin 6 → ℤ, ∀ a j, x a j = (n a j : ℝ) + (t j : ℝ) / d) ∧
      charge x = (k : ℝ) - pf (fun j => (t j : ℝ)) / d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 3 := ⟨d - 3, by omega⟩
  let u := k - pfInt t - t 5
  let n : Fin (m + 3) → Fin 6 → ℤ :=
    Fin.cons ![-t 0 - 1, -t 1, -t 2, -t 3, -t 4, -t 5]
      (Fin.cons ![1, 0, 0, 0, 0, u] (Fin.cons ![0, 0, 0, 0, 0, -u] (fun _ _ => 0)))
  refine realize_from_lifts (by omega) t n ?_ k ?_
  · intro j
    fin_cases j <;> simp [n, Fin.sum_univ_succ]
  · simp [n, pfInt, u, Fin.sum_univ_succ]
    ring

/-- If the rows differ by +1 in component i, transferring an integer between
the complementary components can shift the sum of Pfaffians by any integer. -/
theorem two_row_adjust (a b : Fin 6 → ℤ) (i : Fin 6) (hi : a i = b i + 1)
    (s : ℤ) : ∃ c : Fin 6 → ℤ,
      pfInt (fun j => a j + c j) + pfInt (fun j => b j - c j) = pfInt a + pfInt b + s := by
  fin_cases i
  · refine ⟨![0, 0, 0, 0, 0, s], ?_⟩
    change a 0 = b 0 + 1 at hi
    simp [pfInt, hi]
    ring
  · refine ⟨![0, 0, 0, 0, -s, 0], ?_⟩
    change a 1 = b 1 + 1 at hi
    simp [pfInt, hi]
    ring
  · refine ⟨![0, 0, 0, s, 0, 0], ?_⟩
    change a 2 = b 2 + 1 at hi
    simp [pfInt, hi]
    ring
  · refine ⟨![0, 0, s, 0, 0, 0], ?_⟩
    change a 3 = b 3 + 1 at hi
    simp [pfInt, hi]
    ring
  · refine ⟨![0, -s, 0, 0, 0, 0], ?_⟩
    change a 4 = b 4 + 1 at hi
    simp [pfInt, hi]
    ring
  · refine ⟨![s, 0, 0, 0, 0, 0], ?_⟩
    change a 5 = b 5 + 1 at hi
    simp [pfInt, hi]
    ring

/-- At rank two every integral translate occurs if the twist has an odd component. -/
theorem fixed_class_realize_two_odd (t : Fin 6 → ℤ) (ht : ∃ i, Odd (t i)) (k : ℤ) :
    ∃ (x : Fin 2 → Fin 6 → ℝ), TraceZero x ∧
      (∃ n : Fin 2 → Fin 6 → ℤ, ∀ a j, x a j = (n a j : ℝ) + (t j : ℝ) / 2) ∧
      charge x = (k : ℝ) - pf (fun j => (t j : ℝ)) / 2 := by
  obtain ⟨i, w, hw⟩ := ht
  let a (_ : Fin 6) := -w
  let b (j : Fin 6) := -t j - a j
  have hi : a i = b i + 1 := by dsimp [a, b]; omega
  obtain ⟨c, hc⟩ := two_row_adjust a b i hi (k - pfInt a - pfInt b)
  let n : Fin 2 → Fin 6 → ℤ := ![(fun j => a j + c j), (fun j => b j - c j)]
  apply realize_from_lifts (d := 2) (by decide) t n ?_ k ?_
  · intro j
    simp [n, Fin.sum_univ_two, b]
  · simp [n, Fin.sum_univ_two]
    omega

/-- Unit phase for an angle u measured in turns. -/
def fluxPhase (u : ℝ) : Circle := Circle.exp (u * (2 * Real.pi))

theorem fluxPhase_eq_iff (u v : ℝ) :
    fluxPhase u = fluxPhase v ↔ ∃ k : ℤ, u = (k : ℝ) + v := by
  rw [fluxPhase, fluxPhase, Circle.exp_eq_exp]
  apply exists_congr
  intro k
  rw [← add_mul, mul_left_inj' (show 2 * Real.pi ≠ 0 by positivity), add_comm]

theorem fluxPhase_one_iff (u : ℝ) : fluxPhase u = 1 ↔ ∃ k : ℤ, u = k := by
  simpa [fluxPhase] using fluxPhase_eq_iff u 0

theorem fluxPhase_pow (u : ℝ) (d : ℕ) :
    fluxPhase u ^ d = fluxPhase (d * u) := by
  rw [fluxPhase, fluxPhase, mul_assoc, Circle.exp_natCast_mul]

/-- Diagonal matrix of the transition phases for a real list of angles in radians. -/
def diagonalPhase {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun a => ((Circle.exp (v a) : Circle) : ℂ)

theorem diagonalPhase_mem_SU {d : ℕ} (v : Fin d → ℝ) (hv : ∑ a, v a = 0) :
    diagonalPhase v ∈ Matrix.specialUnitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff, diagonalPhase, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_one]
    funext a
    change (Circle.exp (v a) : ℂ) * (starRingEnd ℂ) (Circle.exp (v a) : ℂ) = 1
    simp [Complex.mul_conj']
  · rw [diagonalPhase, Matrix.det_diagonal]
    simp only [Circle.coe_exp, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum,
      hv, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- Fundamental-representation corner matrix on each of the six positive faces. -/
def cornerMatrix {d : ℕ} (x : Fin d → Fin 6 → ℝ) (j : Fin 6) :
    Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun a => (fluxPhase (x a j) : ℂ)

/-- The two orders of transition agree on every component exactly when
all the normalized fluxes are integers. -/
theorem cornerMatrix_one_iff {d : ℕ} (x : Fin d → Fin 6 → ℝ) :
    (∀ j, cornerMatrix x j = 1) ↔ IntegralFlux x := by
  have h (j : Fin 6) : cornerMatrix x j = 1 ↔ ∀ a, fluxPhase (x a j) = 1 := by
    rw [cornerMatrix, Matrix.diagonal_eq_one]
    constructor
    · exact fun he a => Circle.coe_eq_one.mp (congrFun he a)
    · exact fun he => funext fun a => Circle.coe_eq_one.mpr (he a)
  simp_rw [h, fluxPhase_one_iff]
  exact ⟨fun h a j => h j a, fun h j a => h a j⟩

/-- At positive rank d, scalar d-th-root defects on each face correspond to
a common shift t/d of the integral fluxes, with one integer t per face. -/
theorem cornerMatrix_central_iff {d : ℕ} (hd : 0 < d) (x : Fin d → Fin 6 → ℝ) :
    (∀ j, ∃ c : Circle, c ^ d = 1 ∧
      cornerMatrix x j = Matrix.diagonal (fun _ => (c : ℂ))) ↔ CentralFlux x := by
  classical
  have hne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · intro h
    choose c hc he using h
    let a₀ : Fin d := ⟨0, hd⟩
    have entry (a : Fin d) (j : Fin 6) : fluxPhase (x a j) = c j :=
      Circle.coe_injective (Matrix.diagonal_eq_diagonal_iff.mp (he j) a)
    have hsum (j : Fin 6) : ∃ t : ℤ, (d : ℝ) * x a₀ j = t :=
      (fluxPhase_one_iff _).mp (by rw [← fluxPhase_pow, entry, hc])
    choose t ht using hsum
    have hbase (j : Fin 6) : x a₀ j = (t j : ℝ) / d := by
      apply (eq_div_iff hne).mpr
      rw [mul_comm, ht]
    have hdiff (a : Fin d) (j : Fin 6) : ∃ k : ℤ, x a j = (k : ℝ) + x a₀ j :=
      (fluxPhase_eq_iff _ _).mp ((entry a j).trans (entry a₀ j).symm)
    choose n hn using hdiff
    exact ⟨t, n, fun a j => (hn a j).trans (by rw [hbase])⟩
  · rintro ⟨t, n, h⟩ j
    refine ⟨fluxPhase ((t j : ℝ) / d), ?_, Matrix.diagonal_eq_diagonal_iff.mpr ?_⟩
    · rw [fluxPhase_pow, fluxPhase_one_iff]
      exact ⟨t j, by field_simp⟩
    · intro a
      exact congrArg (fun c : Circle => (c : ℂ))
        ((fluxPhase_eq_iff _ _).mpr ⟨n a j, h a j⟩)

/-- The diagonal curvature in the fundamental representation has real eigenvalues.
Its ordinary trace contracts all ordered spacetime components. -/
def tracedContraction {d : ℕ} (f : Fin d → Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, Matrix.trace
    (Matrix.diagonal (fun a => skewField (f a) i j) *
      Matrix.diagonal (fun a => skewField (hodgeComponents (f a)) i j))

theorem tracedContraction_eq_sum {d : ℕ} (f : Fin d → Fin 6 → ℝ) :
    tracedContraction f = ∑ a, orderedContraction (f a) := by
  unfold tracedContraction orderedContraction
  simp only [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  calc
    _ = ∑ i : Fin 4, ∑ a : Fin d, ∑ j : Fin 4,
        skewField (f a) i j * skewField (hodgeComponents (f a)) i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Topological charge on the rectangular fundamental domain, with the ordinary
trace and orientation 0123. -/
def boxCharge {d : ℕ} (f : Fin d → Fin 6 → ℝ) (L : Fin 4 → ℝ) : ℝ :=
  (∫ _ : Fin 4 → ℝ in Set.Icc 0 L, tracedContraction f) / (16 * Real.pi ^ 2)

theorem boxCharge_eq_charge {d : ℕ} (f : Fin d → Fin 6 → ℝ) (L : Fin 4 → ℝ)
    (hL : ∀ i, 0 < L i) :
    boxCharge f L = charge (fun a => normalizedFlux (f a) L) := by
  unfold boxCharge charge
  rw [tracedContraction_eq_sum, integral_finsetSum Finset.univ
    (fun a _ => contraction_integrableOn (f a) L), Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => box_charge_eq_pf (f a) L hL

theorem normalizedFlux_trace {d : ℕ} (f : Fin d → Fin 6 → ℝ) (hf : TraceZero f)
    (L : Fin 4 → ℝ) : TraceZero (fun a => normalizedFlux (f a) L) := by
  intro j
  simp only [normalizedFlux, ← Finset.sum_div, ← Finset.mul_sum, hf j, mul_zero, zero_div]

theorem curvatureOfFlux_trace {d : ℕ} (x : Fin d → Fin 6 → ℝ) (hx : TraceZero x)
    (L : Fin 4 → ℝ) : TraceZero (fun a => curvatureOfFlux (x a) L) := by
  intro j
  simp only [curvatureOfFlux, ← Finset.sum_div, ← Finset.mul_sum, hx j, mul_zero, zero_div]

theorem upper_trace_zero {d : ℕ} (f : Fin d → Fin 6 → ℝ) (hf : TraceZero f)
    (i j : Fin 4) : ∑ a, upper (f a) i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [upper] <;> exact hf _

/-- At each face the diagonal matrix of actual transition functions lies in SU(d).
Tracelessness of every curvature component makes the sum of the angles vanish. -/
theorem transitionMatrix_mem_SU {d : ℕ} (f : Fin d → Fin 6 → ℝ) (hf : TraceZero f)
    (L y : Fin 4 → ℝ) (i : Fin 4) :
    Matrix.diagonal (fun a => transitionPhase (f a) L y i) ∈
      Matrix.specialUnitaryGroup (Fin d) ℂ := by
  apply diagonalPhase_mem_SU (fun a => transitionAngle (f a) L y i)
  unfold transitionAngle linearValue
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul, ← Finset.mul_sum, upper_trace_zero f hf, mul_zero, zero_mul]

/-- Corner comparison on the six pairs of positive faces for the actual transition
functions of the linear connection. -/
def boxCorners {d : ℕ} (f : Fin d → Fin 6 → ℝ) (L y : Fin 4 → ℝ) (j : Fin 6) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal (fun a => cornerRatio (f a) L y (faceLo j) (faceHi j))

theorem boxCorners_eq {d : ℕ} (f : Fin d → Fin 6 → ℝ) (L y : Fin 4 → ℝ) :
    boxCorners f L y = cornerMatrix (fun a => normalizedFlux (f a) L) := by
  funext j
  apply Matrix.diagonal_eq_diagonal_iff.mpr
  intro a
  rw [cornerRatio_face_eq, fluxPhase, Circle.coe_exp, mul_comm (normalizedFlux _ _ j)]
  rfl

/-- On every positive box one may pass in either direction between traceless
constant curvatures and traceless arrays of dimensionless face fluxes. This
preserves the integrated charge and every predicate on the six corner matrices. -/
theorem box_charge_range_iff {d : ℕ} (L y : Fin 4 → ℝ) (hL : ∀ i, 0 < L i)
    (P : (Fin 6 → Matrix (Fin d) (Fin d) ℂ) → Prop) (q : ℝ) :
    (∃ f, TraceZero f ∧ P (boxCorners f L y) ∧ boxCharge f L = q) ↔
      ∃ x, TraceZero x ∧ P (cornerMatrix x) ∧ charge x = q := by
  constructor
  · rintro ⟨f, hf, hc, hq⟩
    exact ⟨_, normalizedFlux_trace f hf L, boxCorners_eq f L y ▸ hc,
      (boxCharge_eq_charge f L hL).symm.trans hq⟩
  · rintro ⟨x, hx, hc, hq⟩
    refine ⟨fun a => curvatureOfFlux (x a) L, curvatureOfFlux_trace x hx L, ?_, ?_⟩
    · simpa only [boxCorners_eq, normalizedFlux_of_flux _ _ hL] using hc
    · simpa only [boxCharge_eq_charge _ _ hL, normalizedFlux_of_flux _ _ hL] using hq

/-- Single-colour unit-charge normalization, without imposing tracelessness.
Every integer is realized by a linear U(1) connection on every positive box. -/
theorem abelian_box_range (L y : Fin 4 → ℝ) (hL : ∀ i, 0 < L i) (q : ℝ) :
    (∃ f, (∀ j, cornerRatio f L y (faceLo j) (faceHi j) = 1) ∧
      (∫ _ : Fin 4 → ℝ in Set.Icc 0 L, orderedContraction f) / (16 * Real.pi ^ 2) = q) ↔
      ∃ k : ℤ, q = k := by
  constructor
  · rintro ⟨f, hc, hq⟩
    rw [box_charge_eq_pf f L hL] at hq
    exact hq ▸ pf_integral _ ((six_corner_quantization f L y).mp hc)
  · rintro ⟨k, rfl⟩
    let u : Fin 6 → ℝ := twoPlanes 1 (k : ℝ)
    let f := curvatureOfFlux u L
    have hu : normalizedFlux f L = u := normalizedFlux_of_flux u L hL
    refine ⟨f, (six_corner_quantization f L y).mpr ?_, ?_⟩
    · rw [hu]
      intro j
      refine ⟨twoPlanes (1 : ℤ) k j, ?_⟩
      by_cases hj : j = 0 <;> by_cases hj' : j = 5 <;> simp [u, twoPlanes, hj, hj']
    · rw [box_charge_eq_pf f L hL, hu, twoPlanes_pf, one_mul]

/-- Exact matching of the two orders around each positive corner. -/
def StrictCorners {d : ℕ} (C : Fin 6 → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ j, C j = 1

/-- Each corner discrepancy may be a scalar d-th root of unity. -/
def CentralCorners {d : ℕ} (C : Fin 6 → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ j, ∃ c : Circle, c ^ d = 1 ∧ C j = Matrix.diagonal (fun _ => (c : ℂ))

/-- On a box of positive side lengths, the integral for a traceless, diagonal,
strictly glued rank-two field takes precisely the even integers with the fundamental trace. -/
theorem strict_box_rank_two (L y : Fin 4 → ℝ) (hL : ∀ i, 0 < L i) (q : ℝ) :
    (∃ f : Fin 2 → Fin 6 → ℝ, TraceZero f ∧ StrictCorners (boxCorners f L y) ∧
      boxCharge f L = q) ↔ ∃ k : ℤ, q = 2 * (k : ℝ) := by
  rw [box_charge_range_iff L y hL StrictCorners q]
  simp only [StrictCorners, cornerMatrix_one_iff]
  constructor
  · rintro ⟨x, hx, hi, rfl⟩
    exact strict_two_charge_even x hx hi
  · rintro ⟨k, rfl⟩
    exact strict_two_realize k

/-- For traceless diagonal curvature on a positive box with at least three colours,
strict corner matching gives all integer charges. -/
theorem strict_box_rank_ge_three {d : ℕ} (hd : 3 ≤ d) (L y : Fin 4 → ℝ)
    (hL : ∀ i, 0 < L i) (q : ℝ) :
    (∃ f : Fin d → Fin 6 → ℝ, TraceZero f ∧ StrictCorners (boxCorners f L y) ∧
      boxCharge f L = q) ↔ ∃ k : ℤ, q = k := by
  rw [box_charge_range_iff L y hL StrictCorners q]
  simp only [StrictCorners, cornerMatrix_one_iff]
  constructor
  · rintro ⟨x, _, hi, rfl⟩
    exact strict_charge_integral x hi
  · rintro ⟨k, rfl⟩
    exact strict_charge_realize hd k

/-- For traceless diagonal curvature of rank d ≥ 2 on a positive box,
allowing scalar d-th-root corner defects gives precisely the multiples of 1/d. -/
theorem central_box_range {d : ℕ} (hd : 2 ≤ d) (L y : Fin 4 → ℝ)
    (hL : ∀ i, 0 < L i) (q : ℝ) :
    (∃ f : Fin d → Fin 6 → ℝ, TraceZero f ∧ CentralCorners (boxCorners f L y) ∧
      boxCharge f L = q) ↔ ∃ k : ℤ, q = (k : ℝ) / d := by
  have hd' : 0 < d := by omega
  rw [box_charge_range_iff L y hL CentralCorners q]
  simp only [CentralCorners, cornerMatrix_central_iff hd']
  constructor
  · rintro ⟨x, hx, hc, rfl⟩
    exact central_charge_integral_multiple hd' x hx hc
  · rintro ⟨k, rfl⟩
    exact central_charge_realize hd k

/-- On a positive box, a nonintegral charge forces failure of the strict corner condition. -/
theorem fractional_implies_corner_mismatch {d : ℕ} (f : Fin d → Fin 6 → ℝ)
    (L y : Fin 4 → ℝ) (hL : ∀ i, 0 < L i)
    (hq : ¬ ∃ k : ℤ, boxCharge f L = k) :
    ∃ j, boxCorners f L y j ≠ 1 := by
  by_contra! h
  rw [boxCorners_eq] at h
  apply hq
  rw [boxCharge_eq_charge f L hL]
  exact strict_charge_integral _ ((cornerMatrix_one_iff _).mp h)

/-- Matrices for translation across a face in the chosen diagonal gauge. -/
def faceMatrix {d : ℕ} (f : Fin d → Fin 6 → ℝ) (L y : Fin 4 → ℝ) (i : Fin 4) :
    Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun a => transitionPhase (f a) L y i

/-- The measured corner matrix relates the two ordered products in the
fundamental representation. The same relation holds on every translate of the cell. -/
theorem corner_path_products {d : ℕ} (f : Fin d → Fin 6 → ℝ) (L y : Fin 4 → ℝ)
    (j : Fin 6) :
    faceMatrix f L (along y (faceHi j) (L (faceHi j))) (faceLo j) * faceMatrix f L y (faceHi j) =
      boxCorners f L y j *
        (faceMatrix f L (along y (faceLo j) (L (faceLo j))) (faceHi j) *
          faceMatrix f L y (faceLo j)) := by
  simp only [faceMatrix, boxCorners, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_diagonal_iff]
  intro a
  exact (div_mul_cancel₀ _ (corner_denominator_ne_zero (f a) L y _ _)).symm

/-- On a positive box the only charge of a traceless rank-one field is zero. -/
theorem rank_one_box_range (L y : Fin 4 → ℝ) (hL : ∀ i, 0 < L i) (q : ℝ) :
    (∃ f : Fin 1 → Fin 6 → ℝ, TraceZero f ∧
      (StrictCorners (boxCorners f L y) ∧ CentralCorners (boxCorners f L y)) ∧
      boxCharge f L = q) ↔ q = 0 := by
  rw [box_charge_range_iff L y hL (fun C => StrictCorners C ∧ CentralCorners C) q]
  constructor
  · rintro ⟨x, hx, _, rfl⟩
    exact trace_one_charge x hx
  · rintro rfl
    obtain ⟨x, hx, hi, hc, hq⟩ := one_charge_realize
    exact ⟨x, hx, ⟨(cornerMatrix_one_iff _).mpr hi,
      (cornerMatrix_central_iff (by decide : 0 < 1) _).mpr hc⟩, hq⟩

/-- Source of the box-integral normalization. The calculation uses positive side
lengths and explicit constant diagonal curvatures. -/
def boxCharge_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_172.boxCharge_eq_charge"
  kind := .equation
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 170
    lineEnd := 173
    latexLabel := some "topo:quant:torus"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-04", "Ai:2024vfa#ASSUMP-05"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Source of the integrality claim. In the diagonal family one can test the
corner compatibility in the fundamental representation directly. -/
def cornerMismatch_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_172.fractional_implies_corner_mismatch"
  kind := .claim
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 260
    lineEnd := 260
  }
  assumptions := ["Ai:2024vfa#ASSUMP-04", "Ai:2024vfa#ASSUMP-05"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end
end LeanHEP.Topics.StrongCP.Extensions.T001_172
