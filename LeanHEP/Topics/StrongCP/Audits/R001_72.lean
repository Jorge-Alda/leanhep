/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_72
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# R001-72. Cutoff and shift dependence of the rotor limits

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_72

open Filter Topology
open LeanHEP LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.LocalGlobal LeanHEP.Topics.StrongCP.LocalGlobalLimits
open LeanHEP.Topics.StrongCP.RotorJointScaling

noncomputable section

/-- At the same half shift and twist, deleting the leftmost sector of the paired
window changes a zero denominator into a nonzero one. -/
theorem halfShift_windows (m β : ℝ) :
    moment 0 m β (1 / 2) (1 / 2) = 0 ∧
    cutoffMoment (Finset.Icc (-2) 1) 0 (2 * Real.pi * m / β) (1 / 2) (1 / 2) = 0 ∧
    cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * m / β) (1 / 2) (1 / 2) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (moment_zero_halfShift_eq_zero m β 0 0).1
  · have h := shiftedWindow_cutoff_zero 1 m β 0 0
    norm_num at h
    exact h
  · simpa using (symmetricWindow_halfShift_eq 1 (2 * Real.pi * m / β) 0).2

/-- Without the shift, the denominator at half twist can vanish at positive
finite volume, even though it is eventually nonzero for the same cutoff. -/
theorem halfTwist_finite_zero :
    (∃ β : ℝ, 0 < β ∧ cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * 1 / β) 0 (1 / 2) = 0) ∧
    (∀ᶠ β : ℝ in atTop, cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * 1 / β) 0 (1 / 2) ≠ 0) := by
  constructor
  · have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨2 * Real.pi ^ 2 / Real.log 2, by positivity, ?_⟩
    rw [show 2 * Real.pi * 1 / (2 * Real.pi ^ 2 / Real.log 2) = Real.log 2 / Real.pi by
      field_simp [Real.pi_ne_zero, hlog.ne']]
    have hw (k : ℤ) : weight (Real.log 2 / Real.pi) 0 (1 / 2) k =
        ((-1 : ℂ) ^ k) * (Real.exp (-(Real.log 2) * (k : ℝ) ^ 2) : ℂ) := by
      unfold weight
      rw [Complex.exp_add, Complex.ofReal_exp]
      have hph : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(1 / 2 : ℝ) * (k : ℂ)) =
          (-1 : ℂ) ^ k := by
        rw [show 2 * ↑Real.pi * Complex.I * ↑(1 / 2 : ℝ) * (k : ℂ) =
            (k : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
      rw [hph, mul_comm]
      congr 2
      push_cast
      field_simp [Real.pi_ne_zero]
      ring
    have hK : sectorWindow 1 = ({-1, 0, 1} : Finset ℤ) := by
      ext k
      simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    unfold cutoffMoment
    rw [hK]
    norm_num [hw, Real.exp_neg, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
  · have hN : Tendsto (fun β : ℝ => (((1 : ℕ) : ℝ) ^ 3 + 1) / β) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact (joint_slow_half_integer one_pos (fun _ => 1) hN
      (show (-1 : ℝ) ≤ 0 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)).1

/-- A growing integer cutoff realizes a genuine interior limit on the local
interval [-1,1]. -/
theorem sqrt_ray :
    (0 < truncSusc 1 1 ∧ truncSusc 1 1 < rotorContactSusceptibility 1) ∧
    Tendsto (fun β : ℝ => globalSusc (rotorContactSusceptibility 1)
      (cutoffVar (sectorWindow ⌊Real.sqrt β⌋₊) 1 0 0 β) β) atTop (𝓝 (truncSusc 1 1 : ℂ)) ∧
    Tendsto (fun β : ℝ => localWindow (rotorContactSusceptibility 1)
      (cutoffVar (sectorWindow ⌊Real.sqrt β⌋₊) 1 0 0 β) β (-1) 1) atTop
      (𝓝 (rotorContactSusceptibility 1 : ℂ)) := by
  exact ⟨truncSusc_bounds one_pos one_pos,
    joint_intermediate_integer_twist one_pos one_pos (fun β => ⌊Real.sqrt β⌋₊)
      (tendsto_nat_floor_div_atTop.comp Real.tendsto_sqrt_atTop) (by norm_num) (by norm_num)⟩

/-- The sub-cubic hypothesis at half twist is stronger than the slow
scaling condition. Take N = n² and β = n⁶. -/
theorem slow_but_not_subcubic :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 6) atTop atTop ∧
    Tendsto (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ) / Real.sqrt ((n : ℝ) ^ 6)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (((n ^ 2 : ℕ) : ℝ) ^ 3 + 1) / (n : ℝ) ^ 6) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hβ : Tendsto (fun n : ℕ => (n : ℝ) ^ 6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp hn
  refine ⟨hβ, (tendsto_inv_atTop_zero.comp hn).congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn'
    change (n : ℝ)⁻¹ = _
    push_cast
    rw [show (n : ℝ) ^ 6 = ((n : ℝ) ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  · have hlim : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ) ^ 6) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hβ)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn'
    push_cast
    field_simp

/-- A regular cutoff congruent to zero modulo three can grow without bound. -/
def regularPath (β : ℝ) : ℕ := 3 * ⌊Real.sqrt (Real.sqrt β)⌋₊

/-- The sub-cubic regular class of the module overview contains paths beyond
the constant cutoffs compared in `joint_odd_root_slow_contrast`. -/
theorem unbounded_regular_cutoff :
    (∀ β, 3 ∣ regularPath β) ∧
    (∀ β, phaseWindowSum (2 * Real.pi * (1 / 3 : ℝ)) (regularPath β) ≠ 0) ∧
    Tendsto regularPath atTop atTop ∧
    Tendsto (fun β => (regularPath β : ℝ) ^ 3 / β) atTop (𝓝 0) := by
  have hroot := Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  refine ⟨fun β => ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · intro β
    have h := phaseWindowSum_odd_rat_eq_zero_iff (1 : ℤ) (q := 3) ⟨1, rfl⟩
      (by decide) (by decide) (regularPath β)
    rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) / (3 : ℕ) = 2 * Real.pi * (1 / 3 : ℝ) by
      push_cast; ring] at h
    rw [Ne, h]
    rintro ⟨k, hk⟩
    unfold regularPath at hk
    omega
  · refine tendsto_atTop_mono ?_ (tendsto_nat_floor_atTop.comp hroot)
    intro β
    change ⌊Real.sqrt (Real.sqrt β)⌋₊ ≤ regularPath β
    unfold regularPath
    omega
  · have hupper : Tendsto (fun β => 27 / Real.sqrt (Real.sqrt β)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hroot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      exact div_nonneg (by positivity) hβ.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hx : 0 < Real.sqrt (Real.sqrt β) := by positivity
      have he : Real.sqrt (Real.sqrt β) ^ 4 = β := by
        rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hβ.le]
      have H : (regularPath β : ℝ) ≤ 3 * Real.sqrt (Real.sqrt β) := by
        unfold regularPath
        push_cast
        exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _)) (by norm_num)
      calc
        _ ≤ (3 * Real.sqrt (Real.sqrt β)) ^ 3 / β :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) H 3) hβ.le
        _ = 27 / Real.sqrt (Real.sqrt β) := by
          rw [div_eq_div_iff hβ.ne' hx.ne']
          linear_combination 27 * he

end
end LeanHEP.Topics.StrongCP.Audits.R001_72
