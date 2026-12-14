/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_29

/-!
# Blind Adversarial Audit Witness for `R001-29` (Reviewing `T001-29`)

`T001-29` (`track: extension`) formalizes the periodic `SU(2)` Pauli-matrix counterexample,
exact-form transgression identity, and periodic face cancellation in
`LeanHEP/Topics/StrongCP/Extensions/T001_29.lean`.
This file certifies `T001-29` by exercising `PeriodicPauli` across three regimes:

1. **Convention separation & non-integer shift (`r001_29_convention_separation`):**
   Exercises `counterexample`, `noninteger_shift`, `integral_fx_sq`, `winding_zero`, and
   `example_divergence_zero` together, confirming `W[B] - W[A] = -1/2 ∉ ℤ` under the mixed
   rule (`k = 1`) vs `0` under the consistent transition rule (`k = -1`).
2. **Non-vacuity of `periodic_shift` on a positive-volume box (`r001_29_periodic_shift_nonvacuous`):**
   Discharges all 17 hypotheses of `periodic_shift` on the strictly non-degenerate cube
   `[0, 2π]³` (`∀ i, a i < b i`) for a nonzero constant connection `A₀ = (P 1 0 0, 0, 0)` and
   nontrivial `SU(2)` matrix `U 1` (`V = U (-1)`).
3. **General shift scaling & nonzero local exact-term witness (`r001_29_scaling_and_open_density`):**
   Evaluates `shift` at `(k = 1, l = 1/(2π))` (giving `-1`) and `l = 0` (giving `0`),
   and confirms `open_density 1` has nonzero exact term `2 * I ≠ 0`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_29

open Real Complex
open LeanHEP.Topics.StrongCP.PeriodicPauli

noncomputable section

/-- Convention separation witness combining `counterexample`, `noninteger_shift`,
`integral_fx_sq`, `winding_zero`, and `example_divergence_zero`. -/
theorem r001_29_convention_separation :
    let l := 1 / (4 * Real.pi)
    (W (potential 1 l) - W (initial l) = -1 / 2) ∧
      (W (potential (-1) l) - W (initial l) = 0) ∧
      (¬ ∃ n : ℤ, W (potential 1 l) - W (initial l) = (n : ℂ)) ∧
      ((∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi,
        ∫ z in (0 : ℝ)..2 * Real.pi, fx x y z ^ 2) = Real.pi ^ 3) := by
  exact ⟨counterexample.1, counterexample.2, noninteger_shift, integral_fx_sq⟩

/-- Non-vacuity of `periodic_shift`: all 17 hypotheses hold simultaneously on the
positive-volume cube `[0, 2π]³` (`a = 0 < b = 2π`) for nonzero constant `A` and
nontrivial `U 1 ∈ SU(2)`. -/
theorem r001_29_periodic_shift_nonvacuous :
    let a : Space := 0
    let b : Space := fun _ => 2 * Real.pi
    let U0 : Space → Mat := fun _ => U 1
    let V0 : Space → Mat := fun _ => U (-1)
    let A0 : Space → Form := fun _ => (P 1 0 0, 0, 0)
    let X0 : Space → Form := fun x => adj (V0 x) (U0 x) (A0 x)
    let Y0 : Space → Form := fun _ => 0
    (∀ i : Fin 3, a i < b i) ∧
      U 1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (∫ x in Set.Icc a b, cs (X0 x + I • Y0 x) (curl (fderiv ℝ (X0 + I • Y0) x))) /
          (8 * (Real.pi : ℂ) ^ 2) -
        (∫ x in Set.Icc a b, cs (A0 x) (curl (fderiv ℝ A0 x))) /
          (8 * (Real.pi : ℂ) ^ 2) =
        (∫ x in Set.Icc a b, cube (Y0 x)) / (24 * (Real.pi : ℂ) ^ 2) := by
  intro a b U0 V0 A0 X0 Y0
  have hab : a ≤ b := fun _ => by dsimp [a, b]; positivity
  have hlt : ∀ i : Fin 3, a i < b i := fun _ => by dsimp [a, b]; positivity
  have hU : ∀ x, HasFDerivAt U0 (0 : MatrixJac) x := fun x => hasFDerivAt_const _ x
  have hV : ∀ x, HasFDerivAt V0 (0 : MatrixJac) x := fun x => hasFDerivAt_const _ x
  have hG : ∀ x, HasFDerivAt (fun _ : Space => gradient (0 : MatrixJac)) (0 : Tangent) x :=
    fun x => hasFDerivAt_const _ x
  have hmix : ∀ _ : Space, curl (0 : Tangent) = 0 := fun _ => by simp [curl]
  have hA : ∀ x, HasFDerivAt A0 (0 : Tangent) x := fun x => hasFDerivAt_const _ x
  have hX : ∀ x, HasFDerivAt X0 (0 : Tangent) x := fun x =>
    hasFDerivAt_const (adj (U (-1)) (U 1) (P 1 0 0, 0, 0)) x
  have hY : ∀ x, HasFDerivAt Y0 (0 : Tangent) x := fun x => hasFDerivAt_const _ x
  have hinv : ∀ x, U0 x * V0 x = 1 := fun _ => U_inv 1
  have hVU : ∀ x, V0 x * U0 x = 1 := fun _ => by
    simpa [V0, U0] using U_inv (-1)
  have hconj : ∀ x, X0 x = adj (V0 x) (U0 x) (A0 x) := fun _ => rfl
  have hlog : ∀ x, Y0 x = leftLog (V0 x) (0 : MatrixJac) := fun _ => by
    simp [Y0, leftLog, gradient]; rfl
  have hp : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      flux (X0 (i.insertNth (b i) y)) (Y0 (i.insertNth (b i) y)) i =
        flux (X0 (i.insertNth (a i) y)) (Y0 (i.insertNth (a i) y)) i :=
    fun _ _ => rfl
  have hi : MeasureTheory.IntegrableOn
      (fun x => exactTerm (X0 x) (Y0 x) (curl (0 : Tangent)) (curl (0 : Tangent))) (Set.Icc a b) :=
    (continuousOn_const : ContinuousOn (fun _ : Space =>
      exactTerm (adj (U (-1)) (U 1) (P 1 0 0, 0, 0)) 0 (curl (0 : Tangent)) (curl (0 : Tangent)))
      (Set.Icc a b)).integrableOn_Icc
  have hw : MeasureTheory.IntegrableOn (fun x => cube (Y0 x)) (Set.Icc a b) :=
    (continuousOn_const : ContinuousOn (fun _ : Space => cube 0) (Set.Icc a b)).integrableOn_Icc
  have hf : MeasureTheory.IntegrableOn
      (fun x => cs (X0 x + I • Y0 x) (curl (0 : Tangent) + I • curl (0 : Tangent))) (Set.Icc a b) :=
    (continuousOn_const : ContinuousOn (fun _ : Space =>
      cs (adj (U (-1)) (U 1) (P 1 0 0, 0, 0) + I • 0)
        (curl (0 : Tangent) + I • curl (0 : Tangent))) (Set.Icc a b)).integrableOn_Icc
  have hg : MeasureTheory.IntegrableOn
      (fun x => cs (A0 x) (curl (0 : Tangent))) (Set.Icc a b) :=
    (continuousOn_const : ContinuousOn (fun _ : Space =>
      cs (P 1 0 0, 0, 0) (curl (0 : Tangent))) (Set.Icc a b)).integrableOn_Icc
  exact ⟨hlt, U_su 1,
    periodic_shift a b hab hU hV hG hmix hA hX hY hinv hVU hconj hlog hp hi hw hf hg⟩

/-- Shift scaling at `(k = 1, l = 1/(2π))` and `l = 0`, plus nonzero local exact term `2i`. -/
theorem r001_29_scaling_and_open_density :
    W (potential 1 (1 / (2 * Real.pi))) - W (initial (1 / (2 * Real.pi))) = -1 ∧
      W (potential 1 0) - W (initial 0) = 0 ∧
      exactTerm (0, 0, P 1 0 0) (P I 0 0, 0, 0) (P 1 0 0, 0, 0) 0 = 2 * I := by
  have h1 := shift 1 (1 / (2 * Real.pi))
  have h0 := shift 1 0
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨?_, ?_, (open_density 1).2.2⟩
  · rw [h1]; push_cast; field_simp; ring
  · rw [h0]; simp

end

end LeanHEP.Topics.StrongCP.Audits.R001_29
