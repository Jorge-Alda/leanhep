/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_79
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# R-F001-79. Finite zeros and a linear cutoff at half twist

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_79

open Filter Topology
open LeanHEP LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.LocalGlobal LeanHEP.Topics.StrongCP.LocalGlobalLimits
open LeanHEP.Topics.StrongCP.RotorJointNonInteger

/-- At mass one, zero shift, half twist and cutoff one, some positive volume
gives a zero denominator and a totalized variance of zero. The same denominator
is eventually nonzero as the volume grows. -/
theorem finite_zero_and_eventual_nonzero :
    (∃ β : ℝ, 0 < β ∧
      cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * 1 / β) 0 (1 / 2) = 0 ∧
      cutoffVar (sectorWindow 1) 1 0 (1 / 2) β = 0) ∧
    (∀ᶠ β : ℝ in atTop,
      cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * 1 / β) 0 (1 / 2) ≠ 0) := by
  have hslow : Tendsto (fun β : ℝ => ((1 : ℕ) : ℝ) / Real.sqrt β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  exact ⟨halfInt_odd_exists_denominator_zero 0 one_pos,
    (evenRat_slow_unconditional (p := 1) (q := 2) one_pos ⟨1, rfl⟩ (by decide)
      (by decide) (fun _ => 1) hslow le_rfl (show (0 : ℝ) ≤ 1 by norm_num)).1⟩

/-- For mass one, zero shift, half twist and N = ⌊β⌋, the global real part
tends to −∞. The local limit on [0,1] differs from the contact term.
On [0,0] the contact term survives at every volume. -/
theorem linear_cutoff_windows :
    let V := fun β : ℝ => cutoffVar (sectorWindow ⌊β⌋₊) 1 0 (1 / 2) β
    let c := rotorContactSusceptibility 1
    Tendsto (fun β => (globalSusc c (V β) β).re) atTop atBot ∧
    Tendsto (fun β => localWindow c (V β) β 0 1) atTop (𝓝 ((c : ℂ) + halfCoefficient 1 0)) ∧
    (c : ℂ) + halfCoefficient 1 0 ≠ (c : ℂ) ∧
    ∀ β, localWindow c (V β) β 0 0 = (c : ℂ) := by
  intro V c
  have hκ : 1 / (4 * Real.pi * 1) < (1 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Real.pi_gt_three]
  have hN : ∀ᶠ β : ℝ in atTop, 1 / 2 ≤ (⌊β⌋₊ : ℝ) / β :=
    (tendsto_nat_floor_div_atTop.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨_, _, hglob, hloc, hne⟩ := halfInt_joint_fast_superthreshold one_pos hκ
    (fun β => ⌊β⌋₊) hN le_rfl (show (0 : ℝ) ≤ 1 by norm_num) (by norm_num)
  refine ⟨hglob, ?_, ?_, fun β => ?_⟩
  · simpa [V, c] using hloc
  · simpa [c] using hne
  · simp [localWindow_eq c (V β) β le_rfl le_rfl]

end LeanHEP.Topics.StrongCP.Audits.R_F001_79
