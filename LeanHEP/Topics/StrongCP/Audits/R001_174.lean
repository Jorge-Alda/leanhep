/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_174

/-!
# A half-turn on the unit interval

A periodic constant in potential 2 acquires antiperiodic traces. The transported
momentum vanishes at the left endpoint for exactly one coefficient. The final
lemma checks the momentum intertwining identity for differentiable states and
profiles at a node of the state or a stationary point of the profile.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_174

open MeasureTheory Set Real
open LeanHEP.Topics.StrongCP.Extensions.T001_174
open LeanHEP.Topics.StrongCP.BlochBoundary
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions
open LeanHEP.Topics.StrongCP.BlochBoundary.RephasedHilbert

/-- The state has unit modulus everywhere. Both traces obey the shifted condition,
and the value at the right endpoint rules out the original periodic condition. -/
theorem half_turn_traces :
    let u := rephase π id (fun _ => 1)
    (∀ x, ‖u x‖ = 1) ∧ smoothDomain 1 (-π) u ∧ ¬ smoothDomain 1 0 u := by
  dsimp only
  have hc : smoothDomain 1 0 (fun _ => 1) := by
    exact ⟨contDiff_const, by simp [phase], by simp⟩
  refine ⟨fun x => by rw [norm_rephase, norm_one], ?_, ?_⟩
  · simpa only [zero_sub] using
      smoothDomain_rephase π (W := id) contDiff_id (fun _ => rfl) hc
  · intro h
    have he := h.2.1
    rw [rephase, rephase, wave_eq_phase, wave_eq_phase] at he
    simp [phase, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I] at he
    norm_num at he

/-- The forward sign is determined already at the left endpoint. -/
theorem half_turn_coefficient (c : ℝ) :
    momentum c id (rephase π id (fun _ => 1)) 0 = 0 ↔ c = π := by
  simpa [momentum, rephase] using
    (momentum_shift_unique 0 π c (W := id) (f := fun _ => 1)
      differentiable_id (differentiable_const _) 0 (by simp) one_ne_zero)

/-- For the constant potential 2 the transported state and twice that state
represent an actual pair in the interval graph. -/
theorem half_turn_graph :
    ∃ p : Pair 1,
      magneticGraph 1 (ContinuousMap.id ℝ) (ContinuousMap.const ℝ 2) π (-π) p ∧
      p.1 =ᵐ[volume.restrict (Ioc 0 1)] rephase π id (fun _ => 1) ∧
      p.2 =ᵐ[volume.restrict (Ioc 0 1)] fun x => 2 * p.1 x := by
  obtain ⟨p, hx, hy, hg⟩ := smooth_graph_representatives (L := 1) zero_lt_one
    (ContinuousMap.id ℝ) (ContinuousMap.const ℝ 2) π (-π) (f := fun _ => 1)
    contDiff_id contDiff_const
  refine ⟨p, hg.mpr (by simp [phase]), hx, ?_⟩
  have hi := hamiltonian_intertwines 0 π (fun _ => 2) (W := id) (f := fun _ => 1)
    contDiff_id contDiff_const
  rw [zero_add] at hi
  filter_upwards [hx, hy] with x h₁ h₂
  rw [h₂, h₁]
  simp only [ContinuousMap.coe_id, ContinuousMap.const_apply, Complex.ofReal_ofNat, hi]
  unfold rephase
  rw [hamiltonian_zero_apply id _ contDiff_const]
  simp [mul_comm]

/-- For differentiable W and f, the momentum intertwining identity at x holds for
every trial coefficient if W′ or f vanishes there. -/
theorem coefficient_at_zero (a b c : ℝ) {W : ℝ → ℝ} {f : ℝ → ℂ}
    (hW : Differentiable ℝ W) (hf : Differentiable ℝ f) (x : ℝ)
    (h : deriv W x = 0 ∨ f x = 0) :
    momentum c W (rephase b W f) x = rephase b W (momentum a W f) x := by
  rw [← momentum_intertwines a b hW hf]
  rcases h with h | h <;> simp [momentum, rephase, h]

end LeanHEP.Topics.StrongCP.Audits.R001_174
