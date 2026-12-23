import LeanHEP.Topics.StrongCP.Extensions.T001_125

/-!
# An endpoint pairing and a nonremovable normalization pole

For a pair of scalar Gaussian packets we choose unequal widths and a purely
imaginary amplitude in the first slot. This tests conjugation of that slot in
the improper integral. We also examine the first Fourier pairing on the two
imaginary half-axes near a zero of its normalizing coefficient.

Ai:2020ptm#ASSUMP-10 and #EQ-07. Signed by arossia94 / gpt-6.2-astra / ultra.
-/

open Filter MeasureTheory Topology

namespace LeanHEP.Topics.StrongCP.Audits.R001_125

open Extensions.T001_97 Extensions.T001_106 Extensions.T001_125 Audits.R001_107

noncomputable section

/-- At widths π/2 and 3π/2 with amplitudes i and 1, the improper pairing
on the π/4 contour is −i. The totalized Lebesgue integral is zero. -/
theorem unequal_width_pairing :
    let F := pairingIntegrand (contour (Real.pi / 4)) (Real.pi / 2) (3 * Real.pi / 2)
      (Polynomial.C Complex.I) (Polynomial.C 1)
    Ordinary F (-Complex.I) ∧ ¬ Integrable F ∧ (∫ t, F t) = 0 := by
  dsimp only
  obtain ⟨h, he, hi⟩ := packet_constant_fresnel
    (a := Real.pi / 2) (b := 3 * Real.pi / 2) (by positivity) (by positivity) Complex.I 1
  rw [he, show (Real.pi / 2 + 3 * Real.pi / 2) / 2 = Real.pi by ring,
    div_self Real.pi_pos.ne'] at h
  have hn := mt hi.mp (by simp : ¬ (Complex.I = 0 ∨ (1 : ℂ) = 0))
  exact ⟨by simpa using h, hn, integral_undef hn⟩

/-- Arbitrarily far up either imaginary half-axis there are radii at which
all positive cutoffs return zero while no finite punctured limit exists. -/
theorem no_removable_value {σ : ℂ} (hσ : σ = Complex.I ∨ σ = -Complex.I) (R : ℝ) :
    ∃ a : ℝ, R < a ∧ besselIC 0 (σ * a) = 0 ∧ besselIC 1 (σ * a) ≠ 0 ∧
      ∀ N : ℕ, 1 ≤ N → firstPair N (σ * a) = 0 ∧
        ∀ L : ℂ, ¬ Tendsto (fun x : ℝ => firstPair N (σ * x)) (𝓝[≠] a) (𝓝 L) := by
  obtain ⟨a, ha, _, _, hden, hnum, hz, hlarge⟩ := axis_poles hσ R
  refine ⟨a, ha, hden, hnum, fun N hN => ⟨hz N hN, ?_⟩⟩
  intro L h
  have hsmall : ∀ᶠ x : ℝ in 𝓝[≠] a, ‖firstPair N (σ * x)‖ < ‖L‖ + 1 :=
    h.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨x, hx, _, hx'⟩ := (hsmall.and (hlarge (‖L‖ + 1))).exists
  exact (not_lt_of_ge hx.le) (hx' N hN)

end
end LeanHEP.Topics.StrongCP.Audits.R001_125
