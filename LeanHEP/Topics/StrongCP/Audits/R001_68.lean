/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_68

/-!
# Blind Adversarial Review Witness for T001-68 (`R001-68`)

Concrete non-vacuity (`t = 0`), odd-root (`t = 1/3`) failure, `R = 0` boundary degeneracy,
and half-integer (`t = 1/2`) contrast witnesses certifying
`LeanHEP.Topics.StrongCP.Gapped` (`T001-68`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_68

open Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.Gapped
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification

noncomputable section

lemma zero_not_half_int : ∀ r : ℤ, (0 : ℝ) ≠ (r : ℝ) + 1 / 2 := by
  intro r hr
  have h2 : (2 : ℝ) * (r : ℝ) = -1 := by linarith
  have h2z : (2 : ℤ) * r = -1 := by exact_mod_cast h2
  omega

lemma zero_not_oddRoot : ¬ oddRoot 0 := by
  intro h
  exact h.1 (by simp [phaseExp])

lemma one_third_oddRoot : oddRoot (1 / 3) := by
  refine ⟨?_, 1, ?_⟩
  · intro h
    rw [phaseExp, Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hreal : (2 * Real.pi * (1 / 3 : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
      apply Complex.ofReal_injective
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [hk]
      push_cast
      ring
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have h3 : (1 : ℝ) = 3 * (k : ℝ) := by
      apply mul_right_cancel₀ hpi
      linarith
    have h3z : (1 : ℤ) = 3 * k := by exact_mod_cast h3
    omega
  · rw [phaseExp, ← Complex.exp_natCast_mul]
    have hexp : ((2 * 1 + 1 : ℕ) : ℂ) * (Complex.I * ((2 * Real.pi * (1 / 3 : ℝ) : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [hexp]
    exact Complex.exp_two_pi_mul_I

/-- Non-vacuity witness at `A = D = m = 1, t = 0`: local limits agree at `core 1 1 R → 2`,
while global limits disagree by `1 / (4π²)`. -/
theorem zero_twist_order_discrepancy_witness :
    (∀ R : ℝ, 0 ≤ R →
      IteratedLimit (win 1 1 1 0 R) atTop atTop (core 1 1 R) ∧
      IteratedLimit (fun β N => win 1 1 1 0 R N β) atTop atTop (core 1 1 R)) ∧
    IteratedLimit (glob 1 1 1 0) atTop atTop (bulk 1 1 - rotorContactSusceptibility 1) ∧
    IteratedLimit (fun β N => glob 1 1 1 0 N β) atTop atTop (bulk 1 1) ∧
    bulk 1 1 - rotorContactSusceptibility 1 ≠ bulk 1 1 := by
  have h := order_comparison 1 0 one_pos one_pos zero_not_half_int zero_not_oddRoot
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Concrete odd-root obstruction at `t = 1/3, A = D = m = R = 1`: neither `win` nor `glob`
admits a volume-first iterated limit along the full symmetric cutoff sequence. -/
theorem odd_root_one_third_failure_witness :
    (¬ ∃ L, IteratedLimit (win 1 1 1 (1 / 3) 1) atTop atTop L) ∧
    (¬ ∃ L, IteratedLimit (glob 1 1 1 (1 / 3)) atTop atTop L) := by
  have hs := symmetric_iff 1 (1 / 3) one_pos one_pos one_pos
  exact ⟨fun h => hs.1.mp h one_third_oddRoot, fun h => hs.2.mp h one_third_oddRoot⟩

/-- Boundary check at `R = 0` for the same odd root `t = 1/3`: `win` vanishes identically,
confirming why strict `0 < R` is necessary in `symmetric_iff`. -/
theorem zero_radius_degenerate_witness (N : ℕ) (β : ℝ) :
    win 1 1 1 (1 / 3) 0 N β = 0 := by
  simp [win, localAt]

/-- Half-integer contrast at `t = 1/2`: `¬ oddRoot (1/2)`, so both volume-first iterated
limits exist along the full symmetric sequence (`symmetric_iff`). -/
theorem half_integer_volume_first_exists_witness :
    (∃ L, IteratedLimit (win 1 1 1 (1 / 2) 1) atTop atTop L) ∧
    (∃ L, IteratedLimit (glob 1 1 1 (1 / 2)) atTop atTop L) := by
  have hreg : ¬ oddRoot (1 / 2) := by
    simpa using half_regular 0
  have hs := symmetric_iff 1 (1 / 2) one_pos one_pos one_pos
  exact ⟨hs.1.mpr hreg, hs.2.mpr hreg⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_68
