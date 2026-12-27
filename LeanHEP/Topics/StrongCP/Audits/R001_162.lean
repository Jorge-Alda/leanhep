/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_162

/-!
# Checks of the radial mode and the chiral pole

The matrices of Ai:2020ptm, CPlimits.tex lines 478–487 and 540, give the sign
in `gammaE_ordered_prod`. Moving the fourth Euclidean matrix past the three
spatial matrices changes the sign. In a working copy of 2001.07152v5 replace
the equation on line 542 by
```latex
$\gamma^5={\rm i}\gamma^0\gamma^1\gamma^2\gamma^3
=-\gamma^\E_1\gamma^\E_2\gamma^\E_3\gamma^\E_4$.
```

The tests below use the spinor at lines 595–599 and the phase of the first
term at line 608, also printed in Ai:2024cnp, cpconservation.tex line 413.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_162

open LeanHEP.Topics.StrongCP.Extensions
open T001_162

/-- At unit size and unit squared radius the left spinor has positive
density. Reversing the coupling changes whether its Dirac image vanishes. -/
theorem unit_radius_sign_test :
    let x : Fin 4 → ℝ := Pi.single 0 1
    let ψ := leftSpinor (printedProfile 1)
    frobeniusNormSq (ψ x) = 1 / (4 * Real.pi ^ 2) ∧
    0 < frobeniusNormSq (ψ x) ∧
    diracOp false (-1) 1 ψ x = 0 ∧ diracOp false 1 1 ψ x ≠ 0 := by
  intro x ψ
  have hx : T001_160.normSq x = 1 := by
    simp [x, T001_160.normSq, Pi.single_apply]
  have hd : frobeniusNormSq (ψ x) = 1 / (4 * Real.pi ^ 2) := by
    rw [frobeniusNormSq_printed_left 1 one_pos x, hx]
    ring
  exact ⟨hd, by rw [hd]; positivity,
    diracOp_printed_left_barred 1 one_pos x,
    diracOp_printed_left_barred_pos_coupling_ne_zero 1 one_pos⟩

/-- In the sample with ω = 1, the left pole at m = 1 and α = π/2 acts by +i
on the unit kernel vector.
At mass zero the totalized pole vanishes and the operator is singular. -/
theorem quarter_turn_pole :
    let M := sampleChiralDiracModel 1 one_ne_zero
    let α := Real.pi / 2
    M.massInv 1 α one_ne_zero M.v₀ = Complex.I • M.v₀ ∧
    M.poleTerm 0 α = 0 ∧ ¬ Function.Bijective (M.massOp 0 α) := by
  intro M α
  refine ⟨?_, by simp [ChiralDiracModel.poleTerm], by simp [M.massOp_bijective_iff]⟩
  have hs : M.s = -1 := rfl
  rw [M.massInv_v0, M.poleTerm_left hs, smul_apply, M.zeroProj_v0]
  have he : Complex.exp (Complex.I * (α : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [α]
  rw [Complex.exp_neg, he]
  simp

end LeanHEP.Topics.StrongCP.Audits.R001_162
