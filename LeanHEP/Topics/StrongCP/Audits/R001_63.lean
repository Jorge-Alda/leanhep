/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_63
import LeanHEP.Topics.StrongCP.Extensions.T001_28

/-!
# Testing the cutoff orders and the singleton window in T001-63

Ai:2024cnp, reply_to_recents.tex L84–92 (DEF-02, DEF-03 and CLAIM-03).
T001-63 takes the full integer series as the sectors-first observable.
For positive mass the moments converge at every positive volume, for any shift.
When 1 + exp(2πis) ≠ 0, at each sufficiently large volume both observables
converge as the symmetric cutoff grows. The cutoff threshold may depend on volume.
At twist 1/3 and shift 0, reversing the limits changes existence for [0,1].
The singleton [0,0] retains its atom even at cancelling cutoffs.

R001-63 by @philip-soerensen-physics, GPT-6.3-Astra, Ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_63

open Filter Topology RotorPoisson PhaseFactorizedSectorModel LocalGlobal LocalGlobalLimits
noncomputable section

/-- Absorb the shift with (k+s)² ≥ k²/2 − s². -/
lemma shifted_summable (j : ℕ) {a : ℝ} (ha : 0 < a) (s t : ℝ) :
    Summable (fun k : ℤ => (k : ℂ)^j * weight a s t k) := by
  have h := (summable_centered_gaussian (Real.pi*a/2) (by positivity) 0 j).mul_right
    (Real.exp (Real.pi*a*s^2))
  refine Summable.of_norm_bounded h fun k => ?_
  simp only [norm_mul, norm_pow, Complex.norm_intCast, weight, Complex.norm_exp,
    Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re,
    Complex.mul_im, Complex.neg_im, Complex.ofReal_im, Complex.I_im, Complex.add_im,
    Complex.intCast_re, Complex.intCast_im, sq, Int.cast_zero]
  simp only [show (2 : ℂ).im = 0 by norm_num, mul_zero, zero_mul, sub_zero, zero_add, add_zero, neg_zero]
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonneg (mul_pos Real.pi_pos ha).le (sq_nonneg ((k : ℝ) + 2*s))]

lemma moment_limit (j : ℕ) (s t : ℝ) {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    Tendsto (fun N => cutoffMoment (sectorWindow N) j (2*Real.pi*m/β) s t)
      atTop (𝓝 (moment j m β s t)) := by
  let a := 2*Real.pi*m/β
  have h := (shifted_summable j (a := a) (by unfold a; positivity) s t).hasSum
  change Tendsto (fun K : Finset ℤ => ∑ k ∈ K, (k : ℂ)^j * weight a s t k)
    atTop (𝓝 (moment j m β s t)) at h
  exact h.comp ChargeCutoff.windows_tendsto

/-- The order of the two eventual quantifiers matters. -/
theorem remove_cutoff {m : ℝ} (hm : 0 < m) (s t : ℝ)
    (hs : 1 + Complex.exp (2 * ↑Real.pi * Complex.I * ↑s) ≠ 0)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∀ᶠ β : ℝ in atTop, moment 0 m β s t ≠ 0 ∧
      (∀ᶠ N in atTop, FixedCutoff.Z N 0 m s t β ≠ 0) ∧
      Tendsto (fun N => localWindow (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow N) m s t β) β a b) atTop
        (𝓝 (localWindow (rotorContactSusceptibility m) (connected m β s t) β a b)) ∧
      Tendsto (fun N => globalSusc (rotorContactSusceptibility m)
        (cutoffVar (sectorWindow N) m s t β) β) atTop
        (𝓝 (globalSusc (rotorContactSusceptibility m) (connected m β s t) β)) := by
  have hz : ∀ᶠ β in atTop, moment 0 m β s t ≠ 0 := by
    by_cases h : ∀ r : ℤ, t ≠ (r : ℝ) + 1/2
    · exact (connected_tendsto_contact_off_half_integer m s t hm h).1
    push Not at h
    obtain ⟨r, rfl⟩ := h
    exact (connected_scaled_tendsto_half_integer m s r hm hs).1
  filter_upwards [hz, eventually_gt_atTop 0] with β h0 hβ
  have h := fun j => moment_limit j s t hm hβ
  have hv : Tendsto (fun N => cutoffVar (sectorWindow N) m s t β)
      atTop (𝓝 (connected m β s t)) :=
    (((h 2).div (h 0) h0).sub (((h 1).div (h 0) h0).pow 2)).div_const (β : ℂ)
  refine ⟨h0, (h 0).eventually_ne h0, ?_, ?_⟩
  · simp only [localWindow_eq _ _ _ ha hb]
    exact (((hv.sub_const _).div_const _).const_mul _).const_add _
  · simpa only [globalSusc_eq _ _ hβ] using hv

def test (b : ℝ) (N : ℕ) (β : ℝ) :=
  localWindow (rotorContactSusceptibility 1)
    (cutoffVar (sectorWindow N) 1 0 (1/3) β) β 0 b

theorem third_turn :
    IteratedLimit (fun β N => test 1 N β) atTop atTop (rotorContactSusceptibility 1 : ℂ) ∧
    ¬ ∃ A, IteratedLimit (test 1) atTop atTop A := by
  constructor
  · refine ⟨_, ?_, (sumFirst_agree 1 0 (1/3) (by norm_num) ?_
      (le_refl 0) zero_le_one).2⟩
    · exact (remove_cutoff (m := 1) (by norm_num) 0 (1/3) (by norm_num)
        (le_refl 0) zero_le_one).mono fun _ h => h.2.2.1
    · intro r
      simpa using odd_denom_ne_half 1 (q := 3) (by decide) r
  · have h := volumeFirst_outer_rat_local_iff (m := 1) 0 one_ne_zero
      (le_refl 0) zero_le_one zero_ne_one 1 (q := 3) (by decide) (by decide)
    push_cast at h
    exact mt h.mp (by decide)

theorem singleton_window :
    IteratedLimit (test 0) atTop atTop (rotorContactSusceptibility 1 : ℂ) := by
  refine ⟨fun _ => (rotorContactSusceptibility 1 : ℂ), ?_, tendsto_const_nhds⟩
  exact Eventually.of_forall fun N => by
    simp only [test, localWindow_eq _ _ _ (le_refl 0) (le_refl 0), sub_self,
      Complex.ofReal_zero, zero_mul, add_zero]
    exact tendsto_const_nhds

end
end LeanHEP.Topics.StrongCP.Audits.R001_63
