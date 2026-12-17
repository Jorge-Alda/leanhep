/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_56

/-!
# A positive two-sector test for the independent cutoff denominator

Ai:2024cnp, cpconservation.tex L599–605 (EQ-09). Keep the same two positive
local coefficients and the same insertion at sector zero. Changing θ from zero
to π kills the local denominator even where the exterior sum is nonzero.
The last two statements quantify over the abstract kernel of T001-28.

Review R-F001-56 by @philip-soerensen-physics, GPT-6.3-Astra, Ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_56

open Filter ChargeCutoff ExteriorRemoval OddRootOfUnityClassification

noncomputable section

def pairWeight (j : ℤ) := delta0 j + delta1 j

theorem pair_window (θ : ℝ) {M : ℕ} (h : 1 ≤ M) :
    window θ M pairWeight = 1 + phaseExp θ := by
  rw [← window_delta0 θ M, ← window_delta1 θ h]
  simp only [window, pairWeight, mul_add, Finset.sum_add_distrib]

theorem opposite_signs {M : ℕ} (h : 1 ≤ M) :
    window 0 M pairWeight = 2 ∧ window Real.pi M pairWeight = 0 := by
  rw [pair_window _ h, pair_window _ h]
  simp [phaseExp, mul_comm Complex.I, Complex.exp_pi_mul_I]
  norm_num

theorem singular (K : Kernel) (f M N : ℕ) (α : ℝ) (h : 1 ≤ M) :
    ∀ᶠ x in atTop,
      eq09Sum K f Real.pi α M N x delta0 ≠ 0 ∧
      eq09Sum K f Real.pi α M N x pairWeight = 0 ∧
      eq09Sum K f Real.pi α M N x delta0 / eq09Sum K f Real.pi α M N x pairWeight = 0 := by
  filter_upwards [(eq09_denominator_eventually_ne_zero_iff K f Real.pi α M N delta0).mpr
    (by rw [window_delta0]; exact one_ne_zero)] with x hx
  have hz : eq09Sum K f Real.pi α M N x pairWeight = 0 := by
    rw [eq09Sum_eq_mul, (opposite_signs h).2, zero_mul]
  exact ⟨hx, hz, by rw [hz, div_zero]⟩

theorem regular (K : Kernel) (f M N : ℕ) (α : ℝ) (h : 1 ≤ M) :
    ∀ᶠ x in atTop,
      eq09Sum K f 0 α M N x pairWeight ≠ 0 ∧
      eq09Sum K f 0 α M N x delta0 / eq09Sum K f 0 α M N x pairWeight = 1 / 2 := by
  filter_upwards [(eq09_denominator_eventually_ne_zero_iff K f 0 α M N pairWeight).mpr
    (by rw [(opposite_signs h).1]; norm_num),
    eq09_ratio_eventually_eq K f 0 α M N delta0 pairWeight] with x hx he
  exact ⟨hx, by rw [he, window_delta0, (opposite_signs h).1]⟩

end
end LeanHEP.Topics.StrongCP.Audits.R_F001_56
