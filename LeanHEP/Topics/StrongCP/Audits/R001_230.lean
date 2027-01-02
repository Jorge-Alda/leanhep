import LeanHEP.Topics.StrongCP.Extensions.T001_230

/-! # Independent checks of the lowest-band pendulum

At angle π the two free-energy limits can be distinguished at positive coupling.
The spectral examples test matching at a strict deficit and the role of
summability in the equality case of the free-rotor bound.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_230

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_230

/-- At E* = 3, Δ = 1 and θ = π the cutoff traces converge to Z at fixed β.
As β → +∞, −log Z / β tends to 5, and −log |Z_N| / β tends to 1 at each
fixed cutoff N (Aghaie:2026pkf#CLAIM-26). -/
theorem rates_at_pi (N : ℕ) :
    (∀ β : ℝ, Tendsto (fun M : ℕ => pendulumTruncatedTrace M 3 1 Real.pi β)
      atTop (𝓝 (pendulumTrace 3 1 Real.pi β))) ∧
    Tendsto (fun β : ℝ => -(1 / β) * Real.log (pendulumTrace 3 1 Real.pi β))
      atTop (𝓝 5) ∧
    Tendsto (fun β : ℝ => -Real.log |pendulumTruncatedTrace N 3 1 Real.pi β| / β)
      atTop (𝓝 1) := by
  obtain ⟨hcut, hfull, hfixed, _⟩ :=
    pendulum_order_of_limits_freeEnergy N Real.pi 1 0 6 (by norm_num)
  norm_num only [neg_zero, Real.exp_zero, mul_one, pendulumEnergy, Real.cos_pi,
    Real.cos_zero] at hcut hfull hfixed
  exact ⟨hcut, hfull, hfixed⟩

/-- A single level of gap 1 and weight 1/4 at inertia 1 matches twice the
positive hopping amplitude 1/(16π²), strictly below the contact term
(Aghaie:2026pkf#EQ-47). -/
theorem one_level_matching :
    let χ := pendulumSpectralSusceptibility 1 (fun _ : Unit => 1/4) (fun _ => 1)
    χ = 2 * (1 / (16 * Real.pi ^ 2)) ∧ 0 < χ ∧ χ < 1 / (4 * Real.pi ^ 2) := by
  dsimp only
  have heq : pendulumSpectralSusceptibility 1 (fun _ : Unit => 1/4) (fun _ => 1) =
      1 / (8 * Real.pi ^ 2) := by
    simp [pendulumSpectralSusceptibility, tsum_fintype]
    field_simp [Real.pi_ne_zero]
    ring
  rw [heq]
  refine ⟨by ring, by positivity, ?_⟩
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [Real.pi_pos, sq_pos_of_pos Real.pi_pos]

/-- For unit weights and gaps indexed by ℕ, the real series diverges. Lean
assigns it a tsum of zero, so the susceptibility at inertia 1 equals the
contact term (Aghaie:2026pkf#EQ-47). -/
theorem divergent_unit_weights :
    ¬ Summable (fun _ : ℕ => (1 : ℝ)) ∧
    pendulumSpectralSusceptibility 1 (fun _ : ℕ => 1) (fun _ => 1) =
      1 / (4 * Real.pi ^ 2) := by
  have h : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by simp [summable_const_iff]
  exact ⟨h, by simp [pendulumSpectralSusceptibility, tsum_eq_zero_of_not_summable h]⟩

end LeanHEP.Topics.StrongCP.Audits.R001_230
