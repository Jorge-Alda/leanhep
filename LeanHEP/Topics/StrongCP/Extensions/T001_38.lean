/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Group.End
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Canonical momentum shift, basis change and Bloch winding (`T001-38`)

An algebraic model of the canonical-momentum and basis-change steps of
`Ai:2024vfa` (`torus.tex`) and of the shifted momentum in `Ai:2024cnp#EQ-16`
(`reply_to_recents.tex:L120-L123`). Wave functionals are elements of a
commutative `ℂ`-algebra `A`, a gradient direction is a derivation
`D : Derivation ℂ A A`, and `W : A` plays the winding functional. The paper
uses `δW/δA = g B/(8π²)` (`torus.tex:L479-L482`), so the magnetic term
`g B/(8π²)` is modelled by `D W`. A unit `E` with `D E = (i c) (D W) E` models
`exp (i c W)` (`IsPhase`). This is a hypothesis: `exp` is not constructed
in a general `A`. It is satisfiable non-trivially. In the formal power
series `ℂ⟦X⟧` with the formal derivative and `W = X`, the unit
`exp (i c X)` satisfies `IsPhase` for every `c`, and `D W = 1 ≠ 0`
(`isPhase_powerSeries`).

1. **Conjugation shifts the derivative.** If `E = exp (i c W)`, then
   `E⁻¹ D (E Ψ) = D Ψ + i c (D W) Ψ` (`conj_deriv`). For the shifted momentum
   `P_κ Ψ = -i D Ψ - κ (D W) Ψ`, which models `-E/g` of `Ai:2024vfa#EQ-08`
   (`torus.tex:L314-L321`) with `κ = θ - θ_Π`, conjugation gives
   `E⁻¹ P_κ (E Ψ) = P_{κ - c} Ψ` (`conj_shiftedMomentum`). If `D W ≠ 0`, the
   conjugated operator is the unshifted `-i D` for every `Ψ` iff `c = κ`
   (`conj_removes_shift_iff`). This is the change of basis of
   `Ai:2024vfa#EQ-12` (`torus.tex:L484-L492`), where `H' = e^{-iκW} H e^{iκW}`
   removes the `θ - θ_Π` term. For every shift `κ` and every multiplication
   operator `a`, `P_κ (a Ψ) - a P_κ Ψ = -i (D a) Ψ`
   (`shiftedMomentum_commutator`). So a magnetic shift leaves the canonical
   commutator with multiplication operators unchanged, which is the content
   of `Ai:2024cnp#EQ-16`.
2. **Gauge constraint in both bases.** If `E = exp (i c W)`, then
   `D (E Ψ) = 0` iff the covariant derivative `D Ψ + i c (D W) Ψ` vanishes
   (`deriv_phase_eq_zero_iff`). With `c = -(θ - θ_Π)` and `D` a gauge
   direction, this is the equivalence between `Ai:2024vfa#EQ-13`
   (`torus.tex:L542-L545`, vanishing gauge derivative of `Ψ'`) and `#EQ-14`
   (`torus.tex:L571-L574`, covariant form in the original basis).
3. **Bloch form (`Ai:2024vfa#EQ-10`, `torus.tex:L379-L386`).** Let `U` be
   a bijection of configurations with `W (U a) = W a + 1`. Then
   `W (U^n a) = W a + n` for every `n : ℤ` (`winding_zpow`). Also,
   `Ψ (U^n a) = e^{i n θ} Ψ a` for every `n : ℤ` iff the periodic part
   `a ↦ e^{-i θ W a} Ψ a` is `U`-invariant (`bloch_iff`).

**Scope honesty.** All operators are abstract. Nothing here constructs
functional derivatives, the Yang–Mills Hamiltonian, `W` or `B`, or proves
`δW/δA = g B/(8π²)`. The phase `E` is assumed to satisfy `IsPhase`; the
power-series witness only shows that this hypothesis is consistent. The
commutator statement is about multiplication operators in `A`, not the
distributional `δ³(x - x')` relation. `G^a_i` projections onto gauge
directions are modelled by one derivation per direction.

- **Inspire Keys:** `Ai:2024vfa` (`arXiv:2403.00747v1`), `Ai:2024cnp`
  (`arXiv:2404.16026v2`)
- **LaTeX Sources:** `torus.tex:L314-L321`, `L379-L386`, `L484-L492`,
  `L542-L545`, `L571-L574`; `reply_to_recents.tex:L120-L123`
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.MomentumShift

open Complex

section Derivation

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- `E` models the phase `exp (i c W)`: a unit with `D E = (i c) • (D W * E)`. -/
def IsPhase (D : Derivation ℂ A A) (W : A) (c : ℂ) (E : Aˣ) : Prop :=
  D (E : A) = (I * c) • (D W * E)

/-- **Conjugated derivative.** If `E = exp (i c W)`, then
`E⁻¹ D (E Ψ) = D Ψ + (i c) (D W) Ψ`. -/
theorem conj_deriv {D : Derivation ℂ A A} {W : A} {c : ℂ} {E : Aˣ}
    (hE : IsPhase D W c E) (Ψ : A) :
    (↑E⁻¹ : A) * D ((E : A) * Ψ) = D Ψ + (I * c) • (D W * Ψ) := by
  rw [Derivation.leibniz, hE]
  simp only [smul_eq_mul, Algebra.smul_def]
  have hinv : (↑E⁻¹ : A) * (E : A) = 1 := E.inv_mul
  linear_combination (D Ψ + algebraMap ℂ A (I * c) * (D W * Ψ)) * hinv

/-- Momentum-type operator with a magnetic shift `κ`:
`P κ Ψ = -i D Ψ - κ (D W) Ψ`. -/
def shiftedMomentum (D : Derivation ℂ A A) (W : A) (κ : ℂ) (Ψ : A) : A :=
  (-I) • D Ψ - κ • (D W * Ψ)

/-- **Conjugation moves the magnetic shift.** With `E = exp (i c W)`,
`E⁻¹ P_κ (E Ψ) = P_{κ - c} Ψ`. -/
theorem conj_shiftedMomentum {D : Derivation ℂ A A} {W : A} {c : ℂ} {E : Aˣ}
    (hE : IsPhase D W c E) (κ : ℂ) (Ψ : A) :
    (↑E⁻¹ : A) * shiftedMomentum D W κ ((E : A) * Ψ) = shiftedMomentum D W (κ - c) Ψ := by
  unfold shiftedMomentum
  rw [Derivation.leibniz, hE]
  simp only [smul_eq_mul, Algebra.smul_def, map_sub, map_mul, map_neg]
  have hinv : (↑E⁻¹ : A) * (E : A) = 1 := E.inv_mul
  have hI : algebraMap ℂ A I * algebraMap ℂ A I = -1 := by
    rw [← map_mul, I_mul_I, map_neg, map_one]
  set a := algebraMap ℂ A I
  set γ := algebraMap ℂ A c
  set k := algebraMap ℂ A κ
  linear_combination (-a * D Ψ - a * a * γ * Ψ * D W - k * D W * Ψ) * hinv +
    (-γ * Ψ * D W) * hI

/-- **The magnetic shift is removed iff `c = κ`** (for `D W ≠ 0`). -/
theorem conj_removes_shift_iff {D : Derivation ℂ A A} {W : A} {c : ℂ} {E : Aˣ}
    [NoZeroSMulDivisors ℂ A] (hE : IsPhase D W c E) (hW : D W ≠ 0) (κ : ℂ) :
    (∀ Ψ : A, (↑E⁻¹ : A) * shiftedMomentum D W κ ((E : A) * Ψ) = (-I) • D Ψ) ↔ c = κ := by
  constructor
  · intro h
    have h1 := h 1
    rw [conj_shiftedMomentum hE, shiftedMomentum, Derivation.map_one_eq_zero, smul_zero,
      zero_sub, mul_one, neg_eq_zero, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact (sub_eq_zero.mp h1).symm
    · exact absurd h1 hW
  · rintro rfl Ψ
    rw [conj_shiftedMomentum hE, sub_self, shiftedMomentum, zero_smul, sub_zero]

/-- **Canonical commutator is unchanged by the shift.** For every shift `κ`
and multiplication operator `a`, `P_κ (a Ψ) - a P_κ Ψ = -i (D a) Ψ`. -/
theorem shiftedMomentum_commutator (D : Derivation ℂ A A) (W : A) (κ : ℂ) (a Ψ : A) :
    shiftedMomentum D W κ (a * Ψ) - a * shiftedMomentum D W κ Ψ = (-I) • (D a * Ψ) := by
  unfold shiftedMomentum
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  simp only [mul_sub, mul_smul_comm, smul_add]
  ring_nf

/-- **Gauge constraint: original vs. rotated basis.** If `E = exp (i c W)`, then
`D (E Ψ) = 0` iff the covariant derivative `D Ψ + (i c) (D W) Ψ` vanishes. -/
theorem deriv_phase_eq_zero_iff {D : Derivation ℂ A A} {W : A} {c : ℂ} {E : Aˣ}
    (hE : IsPhase D W c E) (Ψ : A) :
    D ((E : A) * Ψ) = 0 ↔ D Ψ + (I * c) • (D W * Ψ) = 0 := by
  rw [← conj_deriv hE]
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    have := congrArg (fun x => (E : A) * x) h
    simp only [← mul_assoc, E.mul_inv, one_mul, mul_zero] at this
    exact this

end Derivation

section Witness

open PowerSeries

/-- `exp (a X)` in `ℂ⟦X⟧`, as `rescale a (exp ℂ)`. -/
noncomputable def expAX (a : ℂ) : ℂ⟦X⟧ := rescale a (exp ℂ)

theorem derivative_expAX (a : ℂ) : derivative (R := ℂ) (expAX a) = a • expAX a := by
  ext n
  simp only [expAX, coeff_derivative, coeff_rescale, coeff_exp, map_smul, smul_eq_mul,
    map_div₀, map_one, map_natCast]
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

theorem isUnit_expAX (a : ℂ) : IsUnit (expAX a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, expAX,
    coeff_rescale, coeff_exp]
  simp

/-- **Non-vacuity of `IsPhase`.** In `ℂ⟦X⟧` with the formal derivative and
`W = X`, the unit `exp (i c X)` satisfies `IsPhase`, and `D W = 1 ≠ 0`. -/
theorem isPhase_powerSeries (c : ℂ) :
    IsPhase (derivative (R := ℂ)) (X : ℂ⟦X⟧) c (isUnit_expAX (I * c)).unit ∧
      derivative (R := ℂ) (X : ℂ⟦X⟧) ≠ 0 := by
  have hX : derivative (R := ℂ) (X : ℂ⟦X⟧) = 1 := by
    simp
  refine ⟨?_, by rw [hX]; exact one_ne_zero⟩
  unfold IsPhase
  rw [IsUnit.unit_spec, derivative_expAX, hX, one_mul]

end Witness

section Winding

variable {X : Type*}

theorem perm_apply_inv (U : Equiv.Perm X) (b : X) : U (U⁻¹ b) = b := by
  rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

/-- `W (U a) = W a + 1` implies `W (U^n a) = W a + n` for all `n : ℤ`. -/
theorem winding_zpow (U : Equiv.Perm X) (W : X → ℝ) (hW : ∀ a, W (U a) = W a + 1)
    (n : ℤ) (a : X) : W ((U ^ n) a) = W a + n := by
  induction n using Int.induction_on generalizing a with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hW]
    push_cast; ring
  | pred i ih =>
    have h := hW (U⁻¹ a)
    rw [perm_apply_inv] at h
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    push_cast
    linarith

/-- **Bloch form (`Ai:2024vfa#EQ-10`).** For a winding shift `U` with
`W (U a) = W a + 1`, `Ψ (U^n a) = e^{i n θ} Ψ a` for all `n : ℤ` iff
`a ↦ e^{-i θ W a} Ψ a` is `U`-invariant. -/
theorem bloch_iff (U : Equiv.Perm X) (W : X → ℝ) (hW : ∀ a, W (U a) = W a + 1)
    (θ : ℝ) (Ψ : X → ℂ) :
    (∀ (n : ℤ) (a : X), Ψ ((U ^ n) a) = exp (I * n * θ) * Ψ a) ↔
      ∀ a : X, exp (-(I * θ * W (U a))) * Ψ (U a) = exp (-(I * θ * W a)) * Ψ a := by
  constructor
  · intro h a
    have h1 := h 1 a
    rw [zpow_one] at h1
    rw [h1, hW, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro h n a
    -- the periodic part ψ a = exp(-iθW a) Ψ a is invariant under every U^n
    have hinv : ∀ (m : ℤ) (b : X),
        exp (-(I * θ * W ((U ^ m) b))) * Ψ ((U ^ m) b) = exp (-(I * θ * W b)) * Ψ b := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ i ih =>
        intro b
        rw [zpow_add_one, Equiv.Perm.mul_apply, ih (U b), h b]
      | pred i ih =>
        intro b
        have hb := h (U⁻¹ b)
        rw [perm_apply_inv] at hb
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih (U⁻¹ b), ← hb]
    have key := hinv n a
    rw [winding_zpow U W hW n a] at key
    have hne : exp (-(I * θ * ((W a + n : ℝ) : ℂ))) ≠ 0 := Complex.exp_ne_zero _
    have : Ψ ((U ^ n) a) = exp (I * θ * ((W a + n : ℝ) : ℂ)) *
        (exp (-(I * θ * W a)) * Ψ a) := by
      rw [← key, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
    rw [this, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

end Winding

def t001_38_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.MomentumShift.conj_removes_shift_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 484
    lineEnd := 492
    latexLabel := some "Psi:prime"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

def t001_38_bloch_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.MomentumShift.bloch_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 379
    lineEnd := 386
    latexLabel := some "Psi:EV:U4"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.MomentumShift
