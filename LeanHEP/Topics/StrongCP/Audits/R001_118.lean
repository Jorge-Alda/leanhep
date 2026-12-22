import LeanHEP.Topics.StrongCP.Extensions.T001_118

/-!
# Linear response along a regular sequence of angles

For the gas with κ = 1, set h_N = π/(2N+1). Every h_N is positive and its
leading phase sum is nonzero. We evaluate the same mean density divided by
h_N in the two orders of limits.

R001-118 review of T001-118. Signed by @arossia94 | gpt-6.2-astra | ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_118

open Filter Topology
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_117
open LeanHEP.Topics.StrongCP.Extensions.T001_118

noncomputable section

/-- The angular increment and the leading phase sum are nonzero at every cutoff. -/
theorem regular_half_angle (N : ℕ) :
    0 < movingAngle N / 2 ∧ phaseWindowSum (movingAngle N / 2) N ≠ 0 := by
  constructor
  · unfold movingAngle
    positivity
  · rw [movingAngle, div_div, mul_comm (2 * (N : ℝ) + 1) 2]
    simpa using phaseWindowSum_ne_zero_of_even_denom 1 (by omega : 0 < 2*(2*N+1))
      (Int.gcd_one_left _) (even_two_mul _) N

/-- At unit scale, removing the cutoff first gives slope 2i. Taking the
volume to infinity first gives slope zero along the same sequence. -/
theorem regular_half_angle_limits :
    let slope := fun (N : ℕ) (Ω : ℝ) =>
      meanDensity 1 (movingAngle N / 2) N Ω / ((movingAngle N / 2 : ℝ) : ℂ)
    IteratedLimit (fun Ω N => slope N Ω) atTop atTop (2 * Complex.I) ∧
    IteratedLimit slope atTop atTop 0 := by
  dsimp only
  constructor
  · refine ⟨fun _ => 2 * Complex.I, ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
    simpa using finite_moving_slope (κ := 1) (by norm_num) hΩ _ moving_angles.2
  · refine ⟨fun _ => 0, Eventually.of_forall fun N => ?_, tendsto_const_nhds⟩
    have h := (fixed_limits (κ := 1) (by norm_num) (movingAngle N / 2) N).2.1
      (regular_half_angle N).2
    simpa using h.1.div_const ((movingAngle N / 2 : ℝ) : ℂ)

def regularHalfAngleLimitsProvenance : ProvenanceRecord :=
  { full_response_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Audits.R001_118.regular_half_angle_limits"
    signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩ }

end

end LeanHEP.Topics.StrongCP.Audits.R001_118
