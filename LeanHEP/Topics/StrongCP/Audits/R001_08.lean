/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.OrderOfLimits

/-!
# Blind Adversarial Audit Witness for `R001-08` (Reviewing `T001-08`)

Certifies `LeanHEP.Topics.StrongCP.fixed_cutoff_infinite_volume_theta_independent` by proving:
1. **Non-vacuity & non-degeneracy (`r001_08_nonvacuity_and_theta_independence`):**
   On a strictly positive, parity-even, non-constant sector model
   `g n Ω = 1 / (1 + n^2 / (Ω^2 + 1))` (with `g 1 0 = 1/2 ≠ 1 = g 0 0`) and a sector-dependent
   observable `obsWeight n Ω = (2 + I) + n / (Ω^2 + 1)` converging to the nonzero complex limit
   `c = 2 + I`, all hypotheses of `fixed_cutoff_infinite_volume_theta_independent` hold
   simultaneously at `N = 1` for both `θbar = 0` and `θbar = π/2`, yielding the same limit
   `2 + I` at both distinct angles.
2. **Root-of-unity boundary check (`r001_08_third_root_phase_sum_vanishes`):**
   At `θbar = 2π/3` and `N = 1`, `phaseWindowSum (2π/3) 1 = 0`, confirming that the theorem's
   `hPhase : phaseWindowSum θbar N ≠ 0` hypothesis is essential and genuinely excludes the
   degenerate root-of-unity cutoffs where the leading partition denominator vanishes.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_08

/-- Non-constant, strictly positive, parity-even sector partition model for audit testing. -/
noncomputable def auditModel : PhaseFactorizedSectorModel where
  g n Ω := 1 / (1 + (n : ℝ) ^ 2 / (Ω ^ 2 + 1))
  g_neg n Ω := by simp

/-- Non-trivial sector-dependent observable converging to `2 + I` as `Ω → ∞`. -/
noncomputable def auditObs (n : ℤ) (Ω : ℝ) : ℂ :=
  (2 + Complex.I) + ((n : ℂ) / ((Ω : ℂ) ^ 2 + 1))

lemma tendsto_inv_sq_add_one :
    Filter.Tendsto (fun Ω : ℝ => (Ω ^ 2 + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
  have hsq : Filter.Tendsto (fun Ω : ℝ => Ω ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hadd : Filter.Tendsto (fun Ω : ℝ => Ω ^ 2 + 1) Filter.atTop Filter.atTop :=
    hsq.atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp hadd

lemma auditModel_asymp : UniformSectorRatioAsymptotic auditModel where
  g0_eventually_ne_zero := by
    refine Filter.Eventually.of_forall fun Ω => ?_
    simp [auditModel]
  ratio_tendsto_one n := by
    have h0 : ∀ Ω : ℝ, auditModel.g n Ω / auditModel.g 0 Ω =
        1 / (1 + (n : ℝ) ^ 2 * (Ω ^ 2 + 1)⁻¹) := by
      intro Ω
      simp [auditModel, div_eq_mul_inv]
    simp_rw [h0]
    have hden : Filter.Tendsto (fun Ω : ℝ => (1 : ℝ) + (n : ℝ) ^ 2 * (Ω ^ 2 + 1)⁻¹)
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_sq_add_one.const_mul ((n : ℝ) ^ 2))
    simpa [one_div] using hden.inv₀ one_ne_zero

lemma auditObs_tendsto (n : ℤ) :
    Filter.Tendsto (fun Ω : ℝ => auditObs n Ω / (auditModel.g 0 Ω : ℂ))
      Filter.atTop (nhds (2 + Complex.I)) := by
  have h0 : ∀ Ω : ℝ, auditObs n Ω / (auditModel.g 0 Ω : ℂ) =
      (2 + Complex.I) + (n : ℂ) * (((Ω ^ 2 + 1)⁻¹ : ℝ) : ℂ) := by
    intro Ω
    simp [auditObs, auditModel, div_eq_mul_inv]
  simp_rw [h0]
  have hinvC : Filter.Tendsto (fun Ω : ℝ => (((Ω ^ 2 + 1)⁻¹ : ℝ) : ℂ))
      Filter.atTop (nhds (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_sq_add_one
  simpa using tendsto_const_nhds.add (hinvC.const_mul (n : ℂ))

lemma phaseWindowSum_one (θ : ℝ) :
    PhaseFactorizedSectorModel.phaseWindowSum θ 1 =
      Complex.exp (-(Complex.I * (θ : ℂ))) + 1 + Complex.exp (Complex.I * (θ : ℂ)) := by
  unfold PhaseFactorizedSectorModel.phaseWindowSum PhaseFactorizedSectorModel.sectorWindow
  have hset : (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)) = {-1, 0, 1} := by decide
  rw [hset]
  simp [add_assoc]

lemma phaseWindowSum_zero_one_ne_zero :
    PhaseFactorizedSectorModel.phaseWindowSum 0 1 ≠ 0 := by
  rw [phaseWindowSum_one]
  norm_num

lemma phaseWindowSum_pi_div_two_one_ne_zero :
    PhaseFactorizedSectorModel.phaseWindowSum (Real.pi / 2) 1 ≠ 0 := by
  rw [phaseWindowSum_one]
  have h1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat]
    exact Complex.exp_pi_div_two_mul_I
  have h2 : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.exp_neg, h1, Complex.inv_I]
  rw [h1, h2]
  norm_num

/-- Concrete non-vacuity and non-degeneracy witness for
`fixed_cutoff_infinite_volume_theta_independent`: on a non-constant positive parity-even model
and non-trivial observable, the theorem yields the nonzero limit `2 + I` at both `θbar = 0`
and `θbar = π/2` for fixed cutoff `N = 1`. -/
theorem r001_08_nonvacuity_and_theta_independence :
    auditModel.g 1 0 ≠ auditModel.g 0 0 ∧
    Filter.Tendsto (fun Ω => auditModel.truncatedCorrelatorRatio auditObs 0 1 Ω)
      Filter.atTop (nhds (2 + Complex.I)) ∧
    Filter.Tendsto (fun Ω => auditModel.truncatedCorrelatorRatio auditObs (Real.pi / 2) 1 Ω)
      Filter.atTop (nhds (2 + Complex.I)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [auditModel]
  · exact fixed_cutoff_infinite_volume_theta_independent
      auditModel auditModel_asymp auditObs (2 + Complex.I) 0 1
      phaseWindowSum_zero_one_ne_zero (fun n _ => auditObs_tendsto n)
  · exact fixed_cutoff_infinite_volume_theta_independent
      auditModel auditModel_asymp auditObs (2 + Complex.I) (Real.pi / 2) 1
      phaseWindowSum_pi_div_two_one_ne_zero (fun n _ => auditObs_tendsto n)

/-- Boundary-case check at the cube root of unity `θbar = 2π/3` and cutoff `N = 1`:
`phaseWindowSum (2π/3) 1 = 0`, confirming that `hPhase` is essential and excludes the
degenerate root-of-unity cutoffs. -/
theorem r001_08_third_root_phase_sum_vanishes :
    PhaseFactorizedSectorModel.phaseWindowSum (2 * Real.pi / 3) 1 = 0 := by
  rw [phaseWindowSum_one]
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsum :
      Complex.exp (-(Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) +
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
      2 * (Real.cos (2 * Real.pi / 3) : ℂ) := by
    have h1 : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
        (Real.cos (2 * Real.pi / 3) : ℂ) + (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : Complex.exp (-(Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) =
        (Real.cos (2 * Real.pi / 3) : ℂ) - (Real.sin (2 * Real.pi / 3) : ℂ) * Complex.I := by
      have hneg : -(Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
          ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hneg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [h1, h2]
    ring
  calc
    Complex.exp (-(Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) + 1 +
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))
      = (Complex.exp (-(Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) +
          Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) + 1 := by ring
    _ = 2 * (Real.cos (2 * Real.pi / 3) : ℂ) + 1 := by rw [hsum]
    _ = 2 * ((-(1 / 2 : ℝ) : ℝ) : ℂ) + 1 := by rw [hcos]
    _ = 0 := by push_cast; ring

end LeanHEP.Topics.StrongCP.Audits.R001_08
