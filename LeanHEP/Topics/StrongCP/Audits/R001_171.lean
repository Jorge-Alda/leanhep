/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_171

/-!
# Gauge transitions and the scalar edge contribution on the unit box

The polynomial potential below satisfies the full face equations with zero transitions.
At the upper corner its normal component is one. On the opposite face it is zero.
An invertible scalar transition cannot identify these values.

For the constant-curvature scalar family, we compute the density from its four
curvature entries and compare the bulk integral with the ordered edge sum.
The comparison retains both flux indices and their signs.

Signed by @arossia94 | gpt-6.2-astra | ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_171

open MeasureTheory
open scoped Real
open LeanHEP.Topics.StrongCP.Extensions.T001_152
open LeanHEP.Topics.StrongCP.Extensions.T001_171

/-- Each component vanishes on all lower coordinate faces and equals one at the upper corner. -/
noncomputable def polynomialPotential (_ : Fin 4) (x : Spacetime) : ℂ := ∏ i : Fin 4, (x i : ℂ)

theorem polynomialPotential_C2 (μ : Fin 4) : ContDiff ℝ 2 (polynomialPotential μ) :=
  contDiff_prod fun i _ => Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i)

lemma lowerFace (l μ : Fin 4) (y : Space) :
    polynomialPotential μ (ins4 l 0 y) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ l)
  simp [ins4]

theorem singularTransitions :
    FaceGluedAll 0 1 polynomialPotential (fun _ _ => 0) ∧
    CocycleStrict 0 1 (fun _ _ => (0 : ℂ)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro l j y
    simp [faceField, LeanHEP.Topics.StrongCP.Extensions.T001_152.gauge, adjoint, leftLog, inv, lowerFace]
  · intro l y
    simp [inv, lowerFace]
  · intro l s h
    exact ⟨one_ne_zero, fun w => by simp [Omega, uFace]⟩

theorem noInvertibleTransitions (U : Fin 4 → Space → ℂ) (hu : ∀ l y, IsUnit (U l y)) :
    ¬ FaceGluedAll 0 1 polynomialPotential U := by
  intro h
  have hnormal := h.2 0 (1 : Space)
  have hc : ins4 0 1 (1 : Space) = 1 := by
    funext j
    refine Fin.succAboveCases 0 ?_ (fun _ => ?_) j <;> simp [ins4]
  change polynomialPotential 0 (ins4 0 0 1) =
    inv (U 0) 1 * polynomialPotential 0 (ins4 0 1 1) * U 0 1 at hnormal
  rw [lowerFace, hc] at hnormal
  have hupper : polynomialPotential 0 1 = 1 := by simp [polynomialPotential]
  rw [hupper, mul_one, inv_mul (hu 0)] at hnormal
  exact zero_ne_one hnormal

theorem pd4_affine_component (μ k : Fin 4) (c : ℂ) (x : Spacetime) :
    pd4 μ (fun y : Spacetime => c * (y k : ℂ)) x = if μ = k then c else 0 := by
  have hd : ContDiff ℝ 1 (fun y : Spacetime => c * (y k : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) k))
  apply pd4_eq_of_line (hd.differentiable one_ne_zero x)
  by_cases h : μ = k
  · subst k
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x μ)).const_mul c
  · simp only [h, ↓reduceIte, Function.update_of_ne (Ne.symm h)]
    exact hasDerivAt_const _ _

/-- The four potentially nonzero curvature entries of the scalar linear potential. -/
theorem abelian_fieldStrength_components (m n : ℤ) (μ ν : Fin 4) (x : Spacetime) :
    fieldStrength (-Complex.I) (abelianPot m n) μ ν x =
      if μ = 0 ∧ ν = 1 then 2 * (π : ℂ) * m
      else if μ = 1 ∧ ν = 0 then -(2 * (π : ℂ) * m)
      else if μ = 2 ∧ ν = 3 then 2 * (π : ℂ) * n
      else if μ = 3 ∧ ν = 2 then -(2 * (π : ℂ) * n)
      else 0 := by
  unfold fieldStrength
  rw [mul_comm (abelianPot m n μ x) (abelianPot m n ν x), sub_self, smul_zero, add_zero]
  fin_cases μ <;> fin_cases ν <;>
    norm_num [abelianPot, pd4_const, pd4_affine_component, Fin.reduceFinMk]

/-- Direct contraction of the curvature with its dual gives a constant charge density. -/
theorem abelian_printedTopoDensity_pointwise (m n : ℤ) (x : Spacetime) :
    printedTopoDensity (ContinuousLinearMap.id ℂ ℂ) (abelianPot m n) x =
      (m : ℂ) * (n : ℂ) := by
  unfold printedTopoDensity topoDensity
  simp [Fin.sum_univ_four, abelian_fieldStrength_components]
  norm_num [dualField, Fin.sum_univ_four, abelian_fieldStrength_components,
    eps4, eps4Int, cmpSign4, smul_eq_mul, Fin.reduceLT]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Integration of the pointwise density over the unit four-dimensional box. -/
theorem abelian_unitBox_integral_direct (m n : ℤ) :
    (∫ x in Set.Icc (0 : Spacetime) 1,
      printedTopoDensity (ContinuousLinearMap.id ℂ ℂ) (abelianPot m n) x) =
      (m : ℂ) * (n : ℂ) := by
  have hvol : volume.real (Set.Icc (0 : Spacetime) 1) = 1 := by
    rw [Measure.real, ← Set.pi_univ_Icc]
    change (Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ))
      (Set.univ.pi fun _ : Fin 4 => Set.Icc (0 : ℝ) 1)).toReal = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Icc]
  simp_rw [abelian_printedTopoDensity_pointwise]
  rw [setIntegral_const, hvol, one_smul]

/-- The normalized sum over ordered pairs of distinct faces for the scalar transitions. -/
noncomputable def abelianEdgeIntegral (m n : ℤ) : ℂ :=
  (1 / (8 * (π : ℂ) ^ 2)) *
    ∑ l : Fin 4, ∑ s : Fin 4,
      if h : l ≠ s then
        ∫ w in edgeSet 0 1 l s h,
          edgeDensity (ContinuousLinearMap.id ℂ ℂ) 0 1 (abelianTrans m n) l s h w
      else 0

/-- The two-dimensional edge term in the box formula equals the product of the flux indices. -/
theorem abelianEdgeIntegral_eq_mul (m n : ℤ) :
    abelianEdgeIntegral m n = (m : ℂ) * (n : ℂ) := by
  let τ := ContinuousLinearMap.id ℂ ℂ
  obtain ⟨hglue, hcoc, hwind, hcharge⟩ := abelian_constCurvature_vanBaal_witness m n
  have hbox := box_topoCharge_vanBaal τ (fun a b => mul_comm a b) (contDiff_abelianPot m n)
    (contDiff_abelianTrans m n) (isUnit_abelianTrans m n) 0 1 zero_le_one hglue hcoc
  change _ = -(∑ l : Fin 4, (-1 : ℂ) ^ (l : ℕ) * winding τ (abelianTrans m n l) 0 1) +
    abelianEdgeIntegral m n at hbox
  have hsum : (∑ l : Fin 4, (-1 : ℂ) ^ (l : ℕ) * winding τ (abelianTrans m n l) 0 1) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    have hw : winding τ (abelianTrans m n l) 0 1 = 0 := hwind l
    rw [hw, mul_zero]
  rw [hsum, neg_zero, zero_add] at hbox
  exact hbox.symm.trans hcharge

/-- Flux indices 2 and −3 give charge and edge term both equal to minus six. -/
theorem opposite_sign_witness :
    CocycleStrict 0 1 (abelianTrans 2 (-3)) ∧
    (∀ l, winding (ContinuousLinearMap.id ℂ ℂ) (abelianTrans 2 (-3) l) 0 1 = 0) ∧
    (∫ x in Set.Icc (0 : Spacetime) 1,
      printedTopoDensity (ContinuousLinearMap.id ℂ ℂ) (abelianPot 2 (-3)) x) = -6 ∧
    abelianEdgeIntegral 2 (-3) = -6 := by
  obtain ⟨_, hcoc, hwind, hcharge⟩ := abelian_constCurvature_vanBaal_witness 2 (-3)
  refine ⟨hcoc, hwind, ?_, ?_⟩
  · rw [hcharge]
    norm_num
  · rw [abelianEdgeIntegral_eq_mul]
    norm_num

/-- Setting the second flux index to zero makes the ordered edge sum vanish. -/
theorem abelianEdgeIntegral_zero_right (m : ℤ) : abelianEdgeIntegral m 0 = 0 := by
  simp [abelianEdgeIntegral_eq_mul]

end LeanHEP.Topics.StrongCP.Audits.R001_171
