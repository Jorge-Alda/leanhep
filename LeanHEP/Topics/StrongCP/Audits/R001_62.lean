/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_61
import LeanHEP.Topics.StrongCP.Extensions.T001_62

/-!
# Adversarial Review Witness for `T001-62` (`R001-62`)

Certifying non-vacuity and boundary witnesses for `LeanHEP.Topics.StrongCP.ExteriorRemoval.Moments`:
1. Instantiates `ChargeCutoff.Kernel` concretely with `BesselKernel.besselKernel` (`T001-61`) and
   verifies all main regimes of `T001-62` simultaneously:
   - Universal convergence to `1/4` with eventually nonzero denominator at the odd root `θ = 2π/3`.
   - Resonant non-convergence of `(delta1, probe 0)` at `θ = 2π/3` (`effAngle = 2π * 4 / 3`, `q = 3`).
   - Linear blowup `ratio / x → 1`, failure of the four-moment criterion (`a = 0` vs `a = 1/4`),
     and distinct finite subleading limits `1` and `0` with a common eventually nonzero denominator.
2. Exhibits a concrete finitely supported `Z` on `sectorWindow 1` with `localMoment0 0 0 1 Z = 1 ≠ 0`
   whose corrected denominator `corrected 0 0 (2π/3) 1 Z` vanishes at the cancelling window
   `phaseWindowSum (2π/3) 1 = 0`, confirming that the `corrected ≠ 0` hypothesis in `diagonal_iff`
   and `odd_root_iff` is genuinely non-redundant.

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_62

open Filter Topology
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.ChargeCutoff
open LeanHEP.Topics.StrongCP.BesselKernel
open LeanHEP.Topics.StrongCP.ExteriorRemoval
open LeanHEP.Topics.StrongCP.ExteriorRemoval.Moments

noncomputable section

/-- Non-vacuity witness on `besselKernel`: at the odd-order angle `θ = 2π/3` (`m = 2`, `α = 0`),
the denominator of `(delta0, probe 0)` is eventually nonzero and the diagonal iterated limit is `1/4`. -/
theorem bessel_convergence_and_nonvanishing :
    (∀ᶠ N in atTop, ∀ᶠ x in atTop,
      eq12Sum besselKernel 2 (2 * Real.pi / 3) 0 N N x (probe 0) ≠ 0) ∧
    IteratedLimit (ratio besselKernel 2 (2 * Real.pi / 3) 0 delta0 (probe 0)) atTop atTop (1 / 4) := by
  have hz : localMoment0 2 0 2 (probe 0) ≠ 0 := by
    rw [even_probe.1]; norm_num
  exact ⟨defined_on_tail besselKernel (supported_probe 0) hz (fun _ _ => even_corrected _),
    convergence_example besselKernel (2 * Real.pi / 3)⟩

/-- Non-vacuity witness on `besselKernel`: at `θ = 2π/3` (`effAngle (2π/3) 0 2 = 2π * 4 / 3`,
odd denominator `q = 3`, `gcd(4, 3) = 1`), `(delta1, probe 0)` has no diagonal iterated limit. -/
theorem bessel_oscillation_odd_root :
    ¬ ∃ L, IteratedLimit (ratio besselKernel 2 (2 * Real.pi / 3) 0 delta1 (probe 0)) atTop atTop L := by
  have hψ : effAngle (2 * Real.pi / 3) 0 2 = 2 * Real.pi * ((4 : ℤ) : ℝ) / (3 : ℕ) := by
    unfold effAngle
    push_cast
    ring
  exact oscillation_example besselKernel (4 : ℤ) (q := 3) ⟨1, rfl⟩ (by decide) (by decide) hψ

/-- Non-vacuity witness on `besselKernel` for the `M₀(Z) = 0` regime: linear blowup `ratio / x → 1`,
four-moment insufficiency (`a = 0` vs `a = 1/4`), and two distinct finite subleading limits (`1` and `0`)
with the same vanishing `(M₀, M₁)` and a common eventually nonzero denominator. -/
theorem bessel_subleading_regimes :
    Tendsto (fun x : ℝ => ratio besselKernel 1 (-Real.pi) 0 delta0 (probe 0) 2 x / (x : ℂ)) atTop (𝓝 1) ∧
    ((∀ᶠ x in atTop, eq12Sum besselKernel 1 (-Real.pi) 0 2 2 x (probe 0) ≠ 0) ∧
      ratio besselKernel 1 (-Real.pi) 0 delta0 (probe 0) 2 =O[atTop] (fun x : ℝ => (x : ℂ))) ∧
    ¬ ((∀ᶠ x in atTop, eq12Sum besselKernel 1 (-Real.pi) 0 2 2 x (probe (1 / 4)) ≠ 0) ∧
      ratio besselKernel 1 (-Real.pi) 0 delta0 (probe (1 / 4)) 2 =O[atTop] (fun x : ℝ => (x : ℂ))) ∧
    IteratedLimit (ratio besselKernel 1 (-Real.pi) 0 (probe 0) (probe 0)) atTop atTop 1 ∧
    IteratedLimit (ratio besselKernel 1 (-Real.pi) 0 (probe (1 / 4)) (probe 0)) atTop atTop 0 := by
  have hfour := (four_moments_insufficient besselKernel (N := 2) le_rfl).2.2
  have h0 := (common_denominator_example besselKernel 0).2
  have hq := (common_denominator_example besselKernel (1 / 4)).2
  norm_num at h0 hq
  refine ⟨growth_example besselKernel le_rfl, (hfour 0).mpr (by norm_num), ?_, h0, hq⟩
  rw [hfour (1 / 4)]
  exact not_not.mpr rfl

/-- Boundary witness showing that `corrected ≠ 0` is genuinely non-redundant even when `M₀(Z) ≠ 0`:
at the cancelling window `phaseWindowSum (2π/3) 1 = 0`, there exists a finitely supported `Z` on
`sectorWindow 1` with `localMoment0 0 0 1 Z = 1 ≠ 0` and `corrected 0 0 (2π/3) 1 Z = 0`. -/
theorem corrected_can_vanish_at_odd_root :
    phaseWindowSum (2 * Real.pi / 3) 1 = 0 ∧
    ∃ Z : ℤ → ℂ, Supported 1 Z ∧ localMoment0 0 0 1 Z = 1 ∧
      corrected 0 0 (2 * Real.pi / 3) 1 Z = 0 := by
  have hS : phaseWindowSum (2 * Real.pi / 3) 1 = 0 := by
    have h := (phaseWindowSum_odd_rat_eq_zero_iff (1 : ℤ) (q := 3) ⟨1, rfl⟩ (by decide)
      (by decide) 1).mpr ⟨0, by decide⟩
    simpa [show 2 * Real.pi * ((1 : ℤ) : ℝ) / (3 : ℕ) = 2 * Real.pi / 3 by push_cast; ring] using h
  have hc_ne : correction (2 * Real.pi / 3) ≠ 0 := by
    unfold correction
    have htan : Real.tan (2 * Real.pi / 3 / 2) = Real.sqrt 3 := by
      rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three]
    rw [htan]
    have hsq : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsq
  let Z' : ℤ → ℂ := fun j =>
    if j = 0 then 1
    else if j = 1 then -(2 * correction (2 * Real.pi / 3))⁻¹
    else if j = -1 then (2 * correction (2 * Real.pi / 3))⁻¹
    else 0
  have hw1 : sectorWindow 1 = ({-1, 0, 1} : Finset ℤ) := by decide
  refine ⟨hS, Z', ?_, ?_, ?_⟩
  · intro j hj
    simp only [sectorWindow, Finset.mem_Icc] at hj
    have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    have hm1 : j ≠ -1 := by omega
    simp [Z', h0, h1, hm1]
  · simp [localMoment0, localWeighted, localPhase, extPhaseBase, hw1, Z']
  · have hM0 : localMoment0 0 0 1 Z' = 1 := by
      simp [localMoment0, localWeighted, localPhase, extPhaseBase, hw1, Z']
    have hM1 : localMoment1 0 0 1 Z' = -(correction (2 * Real.pi / 3))⁻¹ := by
      simp only [localMoment1, localWeighted, localPhase, extPhaseBase, hw1, Z']
      norm_num
      field_simp [hc_ne]
      ring
    rw [corrected, hM0, hM1, mul_neg, mul_inv_cancel₀ hc_ne, add_neg_cancel]

end

end LeanHEP.Topics.StrongCP.Audits.R001_62
