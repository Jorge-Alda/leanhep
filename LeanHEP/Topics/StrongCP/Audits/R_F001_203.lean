import LeanHEP.Topics.StrongCP.Extensions.T001_203

/-! Complementary windows on a three-site open chain at cell volume two. -/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_203

open Filter Topology Matrix MeasureTheory
open LeanHEP.Topics.StrongCP.Extensions.T001_198
open LeanHEP.Topics.StrongCP.Extensions.T001_203

/-- The regulator gives a positive Gaussian denominator at every positive value. -/
theorem chain_normalization {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ L : Fin (3 - 1) → ℝ, Real.exp (-divActionEps 2 ε (chainDiv 3) L) := by
  simp_rw [divActionEps_eq_quad]
  exact (gaussian_moments_posDef (divOpEps_isHermitian 2 ε (chainDiv 3))
    (divOpEps_eigenvalues_pos (by norm_num) hε (chainDiv 3))).2.1

/-- The singleton and its complement have different positive susceptibilities.
Their sum is strictly below one half at positive regulator and approaches it from below. -/
theorem unequal_windows :
    let W : Finset (Fin 3) := {0}
    let χ := fun ε : ℝ => windowSuscEps 2 ε (chainDiv 3)
    (∀ ε : ℝ, 0 < ε → 0 < χ ε Wᶜ ∧ χ ε W = 2 * χ ε Wᶜ ∧
      χ ε W + χ ε Wᶜ < 1 / 2) ∧
    Tendsto (fun ε => χ ε W + χ ε Wᶜ) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  intro W χ
  have hw : W.card = 1 := Finset.card_singleton _
  have hc : Wᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hw]
  have him := chainDiv_range_iff (N := 3) (by decide)
  have hz : ∀ L, ∑ i, (chainDiv 3 *ᵥ L) i = 0 := fun L => (him _).mp ⟨L, rfl⟩
  have hv : (0 : ℝ) < 2 := by norm_num
  obtain ⟨_, hpair, hsize⟩ :=
    complementary_window_identities (by decide) hv (chainDiv 3) hz W
  constructor
  · intro ε hε
    have hu := (windowSuscEps_strictAnti_and_bounds (by decide) hv (chainDiv 3)
      him W (by omega) (by omega)).1 ε hε
    have hv' := (windowSuscEps_strictAnti_and_bounds (by decide) hv (chainDiv 3)
      him Wᶜ (by omega) (by omega)).1 ε hε
    refine ⟨hv'.1, ?_, ?_⟩
    · simpa only [hw, hc, Nat.cast_one, Nat.cast_ofNat, one_mul] using
        (hpair ε).2.2 (by omega) (by omega)
    · rw [← hsize]
      exact add_lt_add hu.2 hv'.2
  · rw [← hsize]
    exact ((windowSuscEps_tendsto (by decide) hv (chainDiv 3) him W (by omega)).2).add
      (windowSuscEps_tendsto (by decide) hv (chainDiv 3) him Wᶜ (by omega)).2

/-- An empty window has a zero divisor. Its totalized value and the full-window
value both vanish, although the two size formulas still add to one half. -/
theorem empty_and_full (ε : ℝ) :
    windowSuscEps 2 ε (chainDiv 3) ∅ = 0 ∧
    windowSuscEps 2 ε (chainDiv 3) Finset.univ = 0 ∧
    windowSuscLim 3 0 + windowSuscLim 3 3 = 1 / 2 := by
  refine ⟨by simp [windowSuscEps], ?_, by norm_num [windowSuscLim]⟩
  exact (fullVolume_windowSuscEps_eq_zero 2 ε (chainDiv 3)
    (fun L => (chainDiv_range_iff (by decide) _).mp ⟨L, rfl⟩)).2.2

end LeanHEP.Topics.StrongCP.Audits.R_F001_203
