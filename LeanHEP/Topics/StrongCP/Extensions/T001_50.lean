/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_49
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Derivatives and integer translations on the same smooth functions (T001-50)

Ai:2024vfa (arXiv:2403.00747v1, torus.tex L379–386, L484–492, L542–545,
L571–574) combines a change of basis with a winding law. We realize
T001-38 on the algebra of smooth functions ℝ → ℂ, with W(x) = x and
U(x) = x + 1. Differentiation, translation and both phase multipliers
act on this algebra. The derivative rule for the phase follows from
the chain rule.

Here the derivative and the discrete translation use the *same* real
coordinate. This is a choice of model. It does not identify a gauge
direction with a winding transformation in the field theory. We do
not construct gauge fields, a physical Hilbert space or a functional
Hamiltonian, or assume the constraint vanishes for arbitrary states.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.MomentumShift.RealLine

open Complex
open scoped ContDiff

/-- Smoothness keeps the domain fixed even for repeated derivatives. -/
def smoothAlg : Subalgebra ℂ (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  algebraMap_mem' c := (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => c))
  add_mem' {f g} hf hg := ContDiff.add (show ContDiff ℝ ∞ f from hf) (show ContDiff ℝ ∞ g from hg)
  mul_mem' {f g} hf hg := ContDiff.mul (show ContDiff ℝ ∞ f from hf) (show ContDiff ℝ ∞ g from hg)

abbrev Smooth := ↥smoothAlg

lemma smooth (f : Smooth) : ContDiff ℝ ∞ f.val := f.property

lemma differentiable (f : Smooth) : Differentiable ℝ f.val :=
  (contDiff_infty_iff_deriv.mp (smooth f)).1

/-- The real-variable derivative is linear over the constant complex scalars. -/
def D : Derivation ℂ Smooth Smooth :=
  Derivation.mk' {
    toFun := fun f => ⟨deriv f.val, (contDiff_infty_iff_deriv.mp (smooth f)).2⟩
    map_add' := fun f g => Subtype.ext (funext fun x =>
      deriv_add (differentiable f x) (differentiable g x))
    map_smul' := fun c f => Subtype.ext (funext fun x =>
      deriv_const_smul c (differentiable f x))
  } (by
    intro f g
    apply Subtype.ext
    funext x
    change deriv (f.val * g.val) x = f.val x * deriv g.val x + g.val x * deriv f.val x
    rw [deriv_mul (differentiable f x) (differentiable g x), add_comm, mul_comm (deriv f.val x)])

def W : Smooth := ⟨ofRealCLM, ofRealCLM.contDiff (n := ∞)⟩

lemma D_W : D W = 1 := by
  apply Subtype.ext
  funext x
  change deriv ofRealCLM x = 1
  rw [ofRealCLM.hasDerivAt.deriv]
  simp

def phase (c : ℝ) : Smooth :=
  ⟨fun x => exp (I * c * x), ((contDiff_const (c := I * (c : ℂ))).mul
    (ofRealCLM.contDiff (n := ∞))).cexp⟩

lemma phase_add (c d : ℝ) : phase (c + d) = phase c * phase d := by
  apply Subtype.ext
  funext x
  change exp (I * ((c + d : ℝ) : ℂ) * x) = exp (I * c * x) * exp (I * d * x)
  rw [ofReal_add, mul_add, add_mul, exp_add]

lemma phase_zero : phase 0 = 1 := by
  apply Subtype.ext
  funext x
  change exp (I * ((0 : ℝ) : ℂ) * x) = 1
  simp

def phaseUnit (c : ℝ) : Smoothˣ where
  val := phase c
  inv := phase (-c)
  val_inv := by rw [← phase_add, add_neg_cancel, phase_zero]
  inv_val := by rw [← phase_add, neg_add_cancel, phase_zero]

theorem D_phase (c : ℝ) : D (phase c) = (I * c) • phase c := by
  apply Subtype.ext
  funext x
  change deriv (fun y : ℝ => exp (I * c * y)) x = I * c * exp (I * c * x)
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using! (ofRealCLM.hasDerivAt (x := x))
  rw [(h.const_mul (I * c)).cexp.deriv, mul_one, mul_comm]

/-- Supply the analytic hypothesis of T001-38 on the very same domain as U. -/
theorem isPhase (c : ℝ) : IsPhase D W c (phaseUnit c) := by
  rw [IsPhase, D_W, one_mul]
  exact D_phase c

def twist (c : ℝ) (f : Smooth) : Smooth := phase c * f

lemma twist_twist (c d : ℝ) (f : Smooth) : twist c (twist d f) = twist (c + d) f := by
  rw [twist, twist, twist, phase_add, mul_assoc]

lemma twist_zero (f : Smooth) : twist 0 f = f := by rw [twist, phase_zero, one_mul]

/-- With W′ = 1 this is exactly f ↦ −i f′ − κ f. -/
def momentum (κ : ℝ) (f : Smooth) : Smooth := shiftedMomentum D W κ f

lemma momentum_eq (κ : ℝ) (f : Smooth) :
    momentum κ f = (-I) • D f - (κ : ℂ) • f := by
  rw [momentum, shiftedMomentum, D_W, one_mul]

/-- Conjugation uses the positive phase on the input. -/
theorem conj_momentum (κ c : ℝ) (f : Smooth) :
    twist (-c) (momentum κ (twist c f)) = momentum (κ - c) f := by
  unfold momentum
  rw [ofReal_sub]
  exact conj_shiftedMomentum (isPhase c) κ f

/-- The matching phase removes the shift also in T001-49's square with
an arbitrary smooth multiplication potential. -/
theorem conj_kinetic (κ : ℝ) (a : ℂ) (V f : Smooth) :
    twist (-κ) (a • momentum κ (momentum κ (twist κ f)) + V * twist κ f) =
      a • (-D (D f)) + V * f :=
  conj_matching_square (isPhase κ) a V f

/-- The derivative in EQ-14, before imposing any vanishing condition. -/
theorem D_primed (κ : ℝ) (f : Smooth) :
    D (twist (-κ) f) = twist (-κ) (D f - (I * κ) • f) := by
  have h := conj_deriv (isPhase (-κ)) f
  rw [D_W, one_mul, ofReal_neg, mul_neg, neg_smul, ← sub_eq_add_neg] at h
  have h' := congrArg (fun g : Smooth => (↑(phaseUnit (-κ)) : Smooth) * g) h
  rw [← mul_assoc, (phaseUnit (-κ)).mul_inv, one_mul] at h'
  exact h'

/-- EQ-13 and EQ-14 in one direction, with the negative phase on the state. -/
theorem constraint_iff (κ : ℝ) (f : Smooth) :
    D (twist (-κ) f) = 0 ↔ D f - (I * κ) • f = 0 := by
  have h := deriv_phase_eq_zero_iff (isPhase (-κ)) f
  rw [D_W, one_mul, ofReal_neg, mul_neg, neg_smul, ← sub_eq_add_neg] at h
  exact h

/-! ### Integer translations on the smooth algebra -/

def translate (a : ℝ) : Smooth →ₐ[ℂ] Smooth where
  toFun f := ⟨fun x => f.val (x + a), (smooth f).comp
    (contDiff_id.add (contDiff_const (c := a)))⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma D_translate (a : ℝ) (f : Smooth) : D (translate a f) = translate a (D f) :=
  Subtype.ext (funext fun x => deriv_comp_add_const f.val a x)

def U : Equiv.Perm ℝ := Equiv.addRight 1

/-- T001-38's winding law for the real coordinate, including negative powers. -/
theorem U_zpow (n : ℤ) (x : ℝ) : (U ^ n) x = x + n :=
  winding_zpow U id (fun _ => rfl) n x

def Bloch (t : ℝ) (f : Smooth) : Prop :=
  ∀ n : ℤ, translate n f = exp (I * n * t) • f

theorem bloch_iff_periodic (t : ℝ) (f : Smooth) :
    Bloch t f ↔ Function.Periodic (twist (-t) f).val 1 := by
  have h := bloch_iff U id (fun _ => rfl) t f.val
  simp only [U_zpow, id_eq] at h
  change (∀ n : ℤ, translate n f = exp (I * n * t) • f) ↔
    ∀ x : ℝ, exp (I * ((-t : ℝ) : ℂ) * (↑(x + 1 : ℝ))) * f.val (x + 1) =
      exp (I * ((-t : ℝ) : ℂ) * x) * f.val x
  simp only [Subtype.ext_iff, funext_iff, ofReal_neg, mul_neg, neg_mul]
  exact h

/-- Multiplication by the phase changes the character by +c. In particular
the primed state, obtained with c = −κ, has parameter t − κ. -/
theorem bloch_twist_iff (t c : ℝ) (f : Smooth) :
    Bloch (t + c) (twist c f) ↔ Bloch t f := by
  rw [bloch_iff_periodic, bloch_iff_periodic, twist_twist, neg_add, add_assoc,
    neg_add_cancel, add_zero]

theorem momentum_preserves_bloch (κ t : ℝ) (f : Smooth) (hf : Bloch t f) :
    Bloch t (momentum κ f) := by
  intro n
  rw [momentum_eq, map_sub, map_smul, map_smul, ← D_translate, hf n, D.map_smul,
    smul_sub, smul_comm (-I), smul_comm (κ : ℂ)]

/-! ### The simultaneous constraint and translation problem -/

lemma D_eq_zero_iff (g : Smooth) : D g = 0 ↔ ∃ z : ℂ, g = z • (1 : Smooth) := by
  constructor
  · intro h
    have hz : ∀ x, deriv g.val x = 0 := fun x => congrArg (fun u : Smooth => u.val x) h
    refine ⟨g.val 0, Subtype.ext (funext fun x => ?_)⟩
    change g.val x = g.val 0 * 1
    rw [mul_one]
    exact is_const_of_deriv_eq_zero (differentiable g) hz x 0
  · rintro ⟨z, rfl⟩
    rw [D.map_smul, D.map_one_eq_zero, smul_zero]

/-- Classify all solutions, including the zero function, by undoing the phase. -/
theorem constraint_solutions (κ : ℝ) (f : Smooth) :
    D f - (I * κ) • f = 0 ↔ ∃ z : ℂ, f = z • phase κ := by
  rw [← constraint_iff, D_eq_zero_iff]
  refine exists_congr fun z => ?_
  constructor
  · intro h
    have hh := congrArg (twist κ) h
    rw [twist_twist, add_neg_cancel, twist_zero, twist, mul_smul_comm, mul_one] at hh
    exact hh
  · rintro rfl
    rw [twist, mul_smul_comm, ← phase_add, neg_add_cancel, phase_zero]

lemma phase_ne_zero (κ : ℝ) : phase κ ≠ 0 := by
  intro h
  exact exp_ne_zero (I * κ * ((0 : ℝ) : ℂ)) (congrArg (fun u : Smooth => u.val 0) h)

lemma phase_periodic_iff (b : ℝ) :
    Function.Periodic (phase b).val 1 ↔ exp (I * b) = 1 := by
  constructor
  · intro h
    have h0 := h 0
    change exp (I * b * (↑(0 + 1 : ℝ))) = exp (I * b * ((0 : ℝ) : ℂ)) at h0
    simpa using h0
  · intro h x
    change exp (I * b * (↑(x + 1 : ℝ))) = exp (I * b * x)
    rw [ofReal_add, ofReal_one, mul_add, mul_one, exp_add, h, mul_one]

/-- A character determines an angle modulo 2π. -/
theorem bloch_phase_iff (t κ : ℝ) :
    Bloch t (phase κ) ↔ ∃ n : ℤ, κ = t + n * (2 * Real.pi) := by
  rw [bloch_iff_periodic, twist, ← phase_add, phase_periodic_iff, ofReal_add, ofReal_neg,
    mul_add, mul_neg, add_comm, ← sub_eq_add_neg, ← exp_eq_exp_iff_exp_sub_eq_one,
    exp_eq_exp_iff_exists_int, mul_comm I, mul_comm I]
  refine exists_congr fun n => ?_
  rw [← mul_assoc, ← add_mul, mul_left_inj' I_ne_zero]
  norm_cast

/-- A nonzero joint solution exists exactly for compatible characters.
The zero state alone would give no information about t. -/
theorem exists_nonzero_iff (t κ : ℝ) :
    (∃ f : Smooth, f ≠ 0 ∧ Bloch t f ∧ D (twist (-κ) f) = 0) ↔
      ∃ n : ℤ, κ = t + n * (2 * Real.pi) := by
  rw [← bloch_phase_iff]
  constructor
  · rintro ⟨f, hf, hb, hd⟩
    obtain ⟨z, rfl⟩ := (constraint_solutions κ f).mp ((constraint_iff κ f).mp hd)
    have hz : z ≠ 0 := fun h => hf (by rw [h, zero_smul])
    intro n
    have hn := hb n
    rw [map_smul, smul_comm _ z] at hn
    exact smul_right_injective Smooth hz hn
  · intro hb
    refine ⟨phase κ, phase_ne_zero κ, hb, ?_⟩
    rw [twist, ← phase_add, neg_add_cancel, phase_zero, D.map_one_eq_zero]

/-- At every κ the nonzero phase meets the constraint in both bases.
Its primed representative is the constant one. -/
theorem phase_solution (κ : ℝ) :
    phase κ ≠ 0 ∧ Bloch κ (phase κ) ∧ twist (-κ) (phase κ) = 1 ∧
      D (twist (-κ) (phase κ)) = 0 ∧ D (phase κ) - (I * κ) • phase κ = 0 := by
  have h : twist (-κ) (phase κ) = 1 := by rw [twist, ← phase_add, neg_add_cancel, phase_zero]
  refine ⟨phase_ne_zero κ, (bloch_phase_iff κ κ).mpr ⟨0, by simp⟩, h, ?_, ?_⟩
  · rw [h, D.map_one_eq_zero]
  · rw [D_phase, sub_self]

/-- The same Bloch character also admits a state violating the derivative
constraint. Shifting the frequency by one full turn preserves the character. -/
theorem bloch_not_constraint (κ : ℝ) :
    let f := phase (κ + 2 * Real.pi)
    f ≠ 0 ∧ Bloch κ f ∧ D (twist (-κ) f) ≠ 0 := by
  intro f
  refine ⟨phase_ne_zero _, (bloch_phase_iff _ _).mpr ⟨1, by simp⟩, ?_⟩
  dsimp only [f]
  rw [twist, ← phase_add, neg_add_cancel_left, D_phase]
  exact smul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr (by positivity))) (phase_ne_zero _)

def bloch_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.MomentumShift.RealLine.bloch_twist_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 379
    lineEnd := 386
    latexLabel := some "Psi:EV:U4"
  }
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

def conjugation_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.MomentumShift.RealLine.conj_momentum"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 484
    lineEnd := 492
    latexLabel := some "Psi:prime"
  }
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

def constraint_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.MomentumShift.RealLine.D_primed"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 571
    lineEnd := 574
    latexLabel := some "inv:Psi"
  }
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

end LeanHEP.Topics.StrongCP.MomentumShift.RealLine

end
