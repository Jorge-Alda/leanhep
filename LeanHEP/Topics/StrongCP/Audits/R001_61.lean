/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_61

/-!
# Blind Adversarial Review Witness for T001-61 (`R001-61`)

Concrete non-vacuity and root-of-unity boundary witnesses certifying
`LeanHEP.Topics.StrongCP.BesselKernel` (`T001-61`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_61

open Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.BesselKernel
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.ChargeCutoff
open LeanHEP.Topics.StrongCP.ExteriorRemoval
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.SubleadingRootOfUnity

noncomputable section

/-- Non-vacuity witness at `b = 1` showing `besselKernel` yields distinct iterated limits
for independent vs. total cutoffs at `θ = π / 3`. -/
theorem besselKernel_cutoff_disagreement_witness :
    let θ := Real.pi / 3
    let u := inserted besselKernel 1 1 0
    let v := besselKernel.w (1 + 1)
    IteratedLimit (fun N x => independent θ N N u (besselKernel.w x) /
      independent θ N N v (besselKernel.w x)) atTop atTop
      ((besselI 0 1 : ℂ) * (Real.exp (-(1/2)) : ℂ)) ∧
    IteratedLimit (fun N x => total θ N u (besselKernel.w x) /
      total θ N v (besselKernel.w x)) atTop atTop
      ((besselI 0 1 : ℂ) * (Real.exp (-1) : ℂ)) ∧
    (besselI 0 1 : ℂ) * (Real.exp (-(1/2)) : ℂ) ≠
      (besselI 0 1 : ℂ) * (Real.exp (-1) : ℂ) :=
  cutoff_disagreement 1 one_pos

/-- Concrete odd-root obstruction witness at `f = 0, θ = 2π/3, α = 0` (`p = 1, q = 3`):
the `eq12Sum` iterated limit for `(delta1, delta0)` does not exist. -/
theorem besselKernel_odd_root_witness :
    ¬ ∃ L, IteratedLimit (fun N x => eq12Sum besselKernel 0 (2 * Real.pi / 3) 0 N N x delta1 /
      eq12Sum besselKernel 0 (2 * Real.pi / 3) 0 N N x delta0) atTop atTop L := by
  refine odd_root_obstruction 0 (2 * Real.pi / 3) 0 1 (q := 3)
    (by decide) (by decide) (by decide) ?_
  simp [effAngle]

/-- Contrast at the exact same odd root `θ = 2π/3, α = 0, f = 0`: `eq09Sum` converges in
iterated limit to `phaseExp (2π/3)` without any non-vanishing hypothesis on `phaseWindowSum`. -/
theorem besselKernel_independent_at_odd_root_witness :
    IteratedLimit (fun N x => eq09Sum besselKernel 0 (2 * Real.pi / 3) 0 N N x delta1 /
      eq09Sum besselKernel 0 (2 * Real.pi / 3) 0 N N x delta0) atTop atTop
      (phaseExp (2 * Real.pi / 3)) := by
  have h1 : HasSum (fun j => phaseExp (2 * Real.pi / 3) ^ j * delta1 j)
      (phaseExp (2 * Real.pi / 3)) := by
    have : (fun j : ℤ => phaseExp (2 * Real.pi / 3) ^ j * delta1 j) =
        fun j => if j = 1 then phaseExp (2 * Real.pi / 3) else 0 := by
      funext j
      by_cases hj : j = 1 <;> simp [delta1, hj]
    rw [this]
    exact hasSum_ite_eq (1 : ℤ) (phaseExp (2 * Real.pi / 3))
  have h0 : HasSum (fun j => phaseExp (2 * Real.pi / 3) ^ j * delta0 j) 1 := by
    have : (fun j : ℤ => phaseExp (2 * Real.pi / 3) ^ j * delta0 j) =
        fun j => if j = 0 then (1 : ℂ) else 0 := by
      funext j
      by_cases hj : j = 0 <;> simp [delta0, hj]
    rw [this]
    exact hasSum_ite_eq (0 : ℤ) (1 : ℂ)
  simpa using independent_diagonal 0 (2 * Real.pi / 3) 0 delta1 delta0 h1 h0 one_ne_zero

/-- Concrete regular-angle witness at `f = 0, θ = 0, α = 0`: `phaseWindowSum 0 N = 2N + 1 ≠ 0`
for all `N`, so `eq12Sum` converges to `1` for `(delta1, delta0)`. -/
theorem besselKernel_regular_zero_angle_witness :
    IteratedLimit (fun N x => eq12Sum besselKernel 0 0 0 N N x delta1 /
      eq12Sum besselKernel 0 0 0 N N x delta0) atTop atTop 1 := by
  have hr : ∀ᶠ N in atTop, phaseWindowSum (effAngle 0 0 0) N ≠ 0 := by
    refine Filter.Eventually.of_forall fun N => ?_
    have hsum : phaseWindowSum (effAngle 0 0 0) N = ((2 * N + 1 : ℕ) : ℂ) := by
      simp only [phaseWindowSum, effAngle, sectorWindow, Nat.cast_zero, zero_mul, add_zero,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
        Int.card_Icc]
      have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [hcard]
    rw [hsum]
    exact Nat.cast_ne_zero.mpr (by omega)
  have h1 : HasSum (localWeighted 0 0 delta1) 1 := by
    have : localWeighted 0 0 delta1 = fun j => if j = 1 then (1 : ℂ) else 0 := by
      funext j
      by_cases hj : j = 1 <;> simp [localWeighted, localPhase, extPhaseBase, delta1, hj]
    rw [this]
    exact hasSum_ite_eq (1 : ℤ) (1 : ℂ)
  have h0 : HasSum (localWeighted 0 0 delta0) 1 := by
    have : localWeighted 0 0 delta0 = fun j => if j = 0 then (1 : ℂ) else 0 := by
      funext j
      by_cases hj : j = 0 <;> simp [localWeighted, localPhase, extPhaseBase, delta0, hj]
    rw [this]
    exact hasSum_ite_eq (0 : ℤ) (1 : ℂ)
  simpa using regular_diagonal 0 0 0 delta1 delta0 hr h1 h0 one_ne_zero

end

end LeanHEP.Topics.StrongCP.Audits.R001_61
