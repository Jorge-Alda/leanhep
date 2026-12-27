import LeanHEP.Topics.StrongCP.Extensions.T001_168

/-!
# Interior tests and the normalization of a boundary charge

For the same smooth two-by-two data, all interior tests vanish while the constant
test detects a nonzero flux. This distinguishes the two prefactors in
Ai:2024vfa, `torus.tex` lines 300 and 605–606, even on the Gauss constraint.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_168

open LeanHEP.Topics.StrongCP.Extensions.T001_152
open LeanHEP.Topics.StrongCP.Extensions.T001_168
open Complex (I)
open scoped Matrix.Norms.Operator ContDiff

/-- The nonzero boundary pairing coexists with vanishing of every interior test,
even without a tracelessness or Hermiticity restriction on the test matrix. -/
theorem interior_and_boundary :
    (∀ T : Mat, ∀ φ : Space → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ openCube →
      smearedGradient (traceCLM 2) (-I) chargeConnection chargeField
        (fun x => φ x • T) = 0) ∧
    smearedGradient (traceCLM 2) (-I) chargeConnection chargeField chargeTest = -4 := by
  refine ⟨?_, constant_boundary_charge.2.2.2⟩
  intro T φ hφ hs
  have ha : ∀ i, Continuous (chargeConnection i) := fun _ => continuous_const
  have hh : ∀ i, ContDiff ℝ 1 (chargeField i) :=
    fun i => (chargeField_smooth i).of_le (by simp)
  rw [generator_on_bump (-I) ha hh T hφ hs]
  simp [chargeField_gauss]

/-- At g = 2 take Π = J/2 for the same J and the same constant smearing.
The printed prefactor gives −1 while direct pairing with J gives −4. -/
theorem charge_at_two :
    let P := fun i x => (2 : ℂ)⁻¹ • chargeField i x
    (∀ i x, (2 : ℂ) • P i x = chargeField i x) ∧
    (1 / (2 : ℂ)) * smearedGradient (traceCLM 2) (-I) chargeConnection P chargeTest = -1 ∧
    smearedGradient (traceCLM 2) (-I) chargeConnection chargeField chargeTest = -4 := by
  intro P
  have hj : ∀ i x, ((2 : ℝ) : ℂ) • P i x = chargeField i x := by
    intro i x
    simp [P, smul_smul]
  refine ⟨by simpa using hj, ?_, interior_and_boundary.2⟩
  have h := momentum_normalization (traceCLM 2) (-I) (g := 2) (by norm_num)
    chargeConnection P chargeField chargeTest hj
  rw [interior_and_boundary.2] at h
  norm_num at h ⊢
  exact h

end LeanHEP.Topics.StrongCP.Audits.R001_168
