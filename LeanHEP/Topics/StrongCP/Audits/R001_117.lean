import LeanHEP.Topics.StrongCP.Extensions.T001_117

/-!
# The exceptional third turn in the winding-density mean

Audit of T001-117 for Ai:2024cnp, cpconservation.tex L190–201 and L257.
At unit scale the leading phase sum vanishes on one residue class of cutoffs.
The weighted quotient is still defined on each fixed cutoff's volume tail.
-/

open Filter Topology LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_117

noncomputable section
namespace LeanHEP.Topics.StrongCP.Audits.R001_117

def angle : ℝ := 2 * Real.pi / 3

theorem cancellation (N : ℕ) :
    phaseWindowSum angle N = 0 ↔ ∃ k : ℕ, N = 3*k+1 := by
  simpa [angle] using
    phaseWindowSum_odd_rat_eq_zero_iff (1 : ℤ) (q := 3) (by decide) le_rfl (by decide) N

theorem residue_limits (k : ℕ) :
    (∀ᶠ Ω : ℝ in atTop, (Ω : ℂ) * ∑ j ∈ sectorWindow (3*k+1),
      phaseExp angle ^ j * (Extensions.T001_92.sectorZ j Ω : ℂ) ≠ 0) ∧
    Tendsto (meanDensity 1 angle (3*k+1)) atTop
      (𝓝 (4 * Complex.I * (Real.tan (angle / 2) : ℂ))) ∧
    Tendsto (meanDensity 1 angle (3*k)) atTop (𝓝 0) := by
  refine ⟨?_, ?_, mean_regular_window zero_lt_one ?_⟩
  · simpa only [one_mul] using sector_denominator_on_tail zero_lt_one angle (3*k+1)
  · simpa using mean_cancelling_window zero_lt_one ((cancellation _).mpr ⟨k, rfl⟩)
  · rw [ne_eq, cancellation]
    omega

theorem order_contrast :
    (¬ ∃ L, IteratedLimit (meanDensity 1 angle) atTop atTop L) ∧
    IteratedLimit (fun Ω N => meanDensity 1 angle N Ω) atTop atTop
      (((2 * Real.sin angle : ℝ) : ℂ) * Complex.I) ∧
    ((2 * Real.sin angle : ℝ) : ℂ) * Complex.I ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨L, h⟩
    exact ((mean_volume_first_iff zero_lt_one angle L).mp h).1 1
      ((cancellation 1).mpr ⟨0, rfl⟩)
  · simpa only [mul_one] using mean_cutoff_first zero_lt_one angle
  · have hs : 0 < Real.sin angle := Real.sin_pos_of_pos_of_lt_pi
      (by unfold angle; positivity) (by unfold angle; linarith [Real.pi_pos])
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero

end LeanHEP.Topics.StrongCP.Audits.R001_117
