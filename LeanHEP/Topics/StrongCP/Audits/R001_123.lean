import LeanHEP.Topics.StrongCP.Extensions.T001_123

/-!
# Endpoint phases on a one-step closed path

We take the configuration space to be a singleton and the group to be the fourth
roots of unity. The constant kernel has value one. Both endpoints therefore
represent the same configuration for every choice of frames. The inclusion
character distinguishes a change of frame at the initial end from one at the final end.

Finite witness for T001-123, linked to Ai:2024cnp#EQ-19
(reply_to_recents.tex, lines 144–151). Signed by arossia94 / gpt-6.2-astra / ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_123

open Extensions.T001_113 Extensions.T001_123

noncomputable section

private abbrev K := rootsOfUnity 4 ℂ

local instance : Fintype K := Fintype.ofFinite _

private def quarterTurn : K :=
  ⟨Units.mk0 Complex.I Complex.I_ne_zero, (mem_rootsOfUnity' ..).mpr (by
    change Complex.I ^ 4 = 1
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num)⟩

def inclusion : rootsOfUnity 4 ℂ →* ℂ := (Units.coeHom ℂ).comp (rootsOfUnity 4 ℂ).subtype

/-- Weight of the identity-labelled path in frames `a` and `b` at its two ends. -/
def framedWeight (a b : rootsOfUnity 4 ℂ) : ℂ :=
  let action : K →* Equiv.Perm Unit := 1
  let frames : ℕ → K := fun j => if j = 0 then a else b
  pathWeight (linkFactor action inclusion (fun _ _ => 1)) 1 () ()
    (gaugePath action frames (fun _ => ((), 1)))

lemma framedWeight_eq (a b : rootsOfUnity 4 ℂ) :
    framedWeight a b = (4 : ℂ)⁻¹ * (inclusion b * (inclusion a)⁻¹)⁻¹ := by
  have hc : Fintype.card K = 4 := Nat.card_eq_fintype_card.symm.trans (Complex.card_rootsOfUnity 4)
  simp [framedWeight, pathWeight, gaugePath, linkFactor, hc, map_inv]

/-- At the final end the quarter turn contributes its inverse. At the initial
end it contributes its value. Applying it at both ends recovers the original weight. -/
theorem one_step_endpoint_weights :
    ∃ q : rootsOfUnity 4 ℂ, ((q : ℂˣ) : ℂ) = Complex.I ∧
      framedWeight 1 1 = 1 / 4 ∧ framedWeight 1 q = -Complex.I / 4 ∧
      framedWeight q 1 = Complex.I / 4 ∧ framedWeight q q = 1 / 4 := by
  have hq : inclusion quarterTurn = Complex.I := rfl
  refine ⟨quarterTurn, hq, ?_⟩
  simp [framedWeight_eq, hq, Complex.inv_I, div_eq_mul_inv, mul_comm]

end
end LeanHEP.Topics.StrongCP.Audits.R001_123
