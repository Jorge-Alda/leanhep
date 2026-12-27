import LeanHEP.Topics.StrongCP.Extensions.T001_166

/-!
# Vanishing subleading overlaps in the open rotor

The open amplitude in T001-166 allows arbitrary absolutely summable overlaps.
For positive coupling, an overlap supported at mode three gives a nonzero amplitude even when
both the ground coefficient and the first subleading coefficient vanish.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_166

open LeanHEP.Topics.StrongCP.Extensions.T001_166 Filter Topology

noncomputable section

def thirdMode (n : ℤ) : ℂ := if n = 3 then 1 else 0

lemma thirdMode_summable : Summable (fun n : ℤ => ‖thirdMode n‖) := by
  apply summable_of_ne_finset_zero (s := {3})
  intro n hn
  simp [thirdMode, Finset.mem_singleton.mpr.mt hn]

/-- At every time the only contribution comes from mode three. -/
theorem thirdMode_amplitude (β γ : ℝ) (T : ℕ) :
    ZOpen β γ thirdMode T = (rotorEig β γ 3 : ℂ) ^ T := by
  unfold ZOpen
  rw [tsum_eq_single 3]
  · simp [thirdMode]
  · intro n hn
    simp [thirdMode, hn]

theorem thirdMode_amplitude_ne_zero {β : ℝ} (hβ : 0 < β) (γ : ℝ) (T : ℕ) :
    ZOpen β γ thirdMode T ≠ 0 := by
  rw [thirdMode_amplitude]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (rotorEig_pos hβ γ 3).ne')

/-- Both subleading normalizations tend to zero for the same nonzero overlap. -/
theorem thirdMode_subleading_limits {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hπ : γ < Real.pi) :
    Tendsto (fun T : ℕ => ZOpen β γ thirdMode T / (rotorEig β γ 1 : ℂ) ^ T) atTop (𝓝 0) ∧
    Tendsto (fun T : ℕ => ZOpen β Real.pi thirdMode T / (rotorEig β Real.pi (-1) : ℂ) ^ T)
      atTop (𝓝 0) := by
  constructor
  · simpa [thirdMode] using tendsto_ZOpen_subleading_of_vanishing_ground hβ hγ hπ
      thirdMode_summable (by norm_num [thirdMode])
  · simpa [thirdMode] using tendsto_ZOpen_subleading_pi hβ thirdMode_summable
      (by norm_num [thirdMode])

end

end LeanHEP.Topics.StrongCP.Audits.R001_166
