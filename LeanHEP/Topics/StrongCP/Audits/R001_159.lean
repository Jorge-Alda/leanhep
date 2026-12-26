import LeanHEP.Topics.StrongCP.Extensions.T001_159

/-!
# Review of the boundary and homotopy hypotheses in T001-159

We compare two gauge transformations on the same linear potential
(Ai:2024vfa#EQ-06) and test periodic homotopy invariance on representatives
of winding −1 and +1 (Ai:2024vfa#CLAIM-01).

@arossia94 | gpt-6.2-astra | ultra
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_159

open Complex (I)
open scoped Real
open LeanHEP.Topics.StrongCP.Extensions.T001_152
open LeanHEP.Topics.StrongCP.Extensions.T001_159
open scoped Matrix.Norms.Operator ContDiff

/-- On the linear potential, whose first component changes under a unit
translation, the face-constant representative of winding −1 shifts the
functional by −1. The periodic flux example shifts it by −1/(2π). -/
theorem linear_potential_two_shifts :
    ¬ Periodic3 (A_lin_flux 0) ∧
    csFunctional (traceCLM 2) (gauge I (Vk (-1)) A_lin_flux) 0 1 -
      csFunctional (traceCLM 2) A_lin_flux 0 1 = -1 ∧
    csFunctional (traceCLM 2) (gauge I U_per_flux A_lin_flux) 0 1 -
      csFunctional (traceCLM 2) A_lin_flux 0 1 = -(1 / (2 * (π : ℂ))) := by
  refine ⟨?_, ?_, boundary_flux_cs_nonperiodic_A.2.2.2.2.1⟩
  · intro h
    have hentry := congrArg (fun M : Mat => (M 1 0).im) (h 2 0)
    norm_num [A_lin_flux, pauli, Matrix.smul_apply] at hentry
  · have hA (i : Fin 3) : ContDiff ℝ 1 (A_lin_flux i) := by
      fin_cases i
      · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_coord 2)).smul contDiff_const).of_le
          (by exact WithTop.coe_le_coe.mpr le_top)
      · exact contDiff_const
      · exact contDiff_const
    simpa using csFunctional_shift_Vk (-1) hA

/-- A jointly C² homotopy from the negative unit representative to the
positive one must pass through a singular matrix at a parameter in [0,1]
if its slices are spatially periodic throughout that interval. -/
theorem opposite_windings_force_singular_matrix
    {H : ℝ → Space → Mat} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (pH : ∀ s ∈ Set.Icc (0 : ℝ) 1, Periodic3 (H s))
    (h0 : H 0 = Vk (-1)) (h1 : H 1 = Vk 1) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ x, (H s x).det = 0 := by
  by_contra! hdet
  let G (t : ℝ) := H (Real.smoothTransition t)
  have ht (t : ℝ) : Real.smoothTransition t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hG : ContDiff ℝ 2 (Function.uncurry G) :=
    hH.comp (((Real.smoothTransition.contDiff (n := 2)).comp contDiff_fst).prodMk contDiff_snd)
  have heq := matrix_winding_homotopy_invariant_periodic 2 hG
    (fun t x => hdet _ (ht t) x) (fun t _ => pH _ (ht t))
  simp only [G, Real.smoothTransition.one_of_one_le le_rfl,
    Real.smoothTransition.zero_of_nonpos le_rfl, h1, h0, winding_Vk] at heq
  norm_num at heq

end LeanHEP.Topics.StrongCP.Audits.R001_159
