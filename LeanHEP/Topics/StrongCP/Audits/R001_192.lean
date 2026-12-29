import LeanHEP.Topics.StrongCP.Extensions.T001_192
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# R001-192. Nonzero response near zero coupling

For directions 0 and 1 in dimension two, all sufficiently small nonzero
real couplings give a nonzero limiting face mean. The boundary prescription
and exterior links may change at every size. The finite partition functions
and the one-face denominator are nonzero in this regime.
-/

open Filter MeasureTheory
open scoped Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_192

namespace LeanHEP.Topics.StrongCP.Audits.R001_192

/-- The nonzero slope at zero rules out zeros of the one-face mean in a
punctured neighborhood. A zero denominator would force the mean to vanish. -/
theorem punctured_face :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), ‖(t : ℂ)‖ ≤ gaugeCubeRadius ∧
      gaugeFaceMean t ≠ 0 ∧ (∫ v, gaugeFaceWeight t v ∂linkHaar) ≠ 0 := by
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), gaugeFaceMean t ≠ 0 :=
    gaugeFaceMean_response.eventually_ne (by exact div_ne_zero Complex.I_ne_zero (by norm_num))
  have hr : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ‖(t : ℂ)‖ < gaugeCubeRadius :=
    (Complex.continuous_ofReal.norm.continuousAt).eventually
      (gt_mem_nhds (by simpa using gaugeCubeRadius_pos))
  filter_upwards [hn, hr.filter_mono nhdsWithin_le_nhds] with t ht ht'
  refine ⟨ht'.le, ht, fun hd => ht ?_⟩
  simp [gaugeFaceMean, hd]

/-- Every finite cube has a nonzero partition function and all boundary
sequences converge to the same nonzero value for these couplings. -/
theorem mixed_boundary_response :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      gaugeFaceMean t ≠ 0 ∧
      ∀ (mode : ℕ → CubeBoundary) (e : ℕ → CubeSite 2 → Fin 2 → Circle),
        (∀ n, let H := gaugeCubeTable (0 : Fin 2) 1 t
              (H.localSystem (mode n) n (e n)).partition (H.activeLabels n) ≠ 0) ∧
        Tendsto (fun n => (gaugeCubeTable (0 : Fin 2) 1 t).cubeExpectation (mode n) n (e n))
          atTop (𝓝 (gaugeFaceMean t)) := by
  filter_upwards [punctured_face] with t ht
  refine ⟨ht.2.1, fun mode e => ⟨?_, gaugeCube_tendsto_faceMean (by decide) ht.1 mode e⟩⟩
  intro n
  let H := gaugeCubeTable (0 : Fin 2) 1 t
  have h := (H.cubePartition_log_bounds (gaugeCube_small _ _ ht.1) (mode n) n (e n)).1
  exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h)

end LeanHEP.Topics.StrongCP.Audits.R001_192
