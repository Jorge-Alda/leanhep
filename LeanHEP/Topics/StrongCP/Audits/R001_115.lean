/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_115

/-!
# Concrete witnesses and boundary checks for left-handed, sectors-first, and zero/negative-scale condensates

R001-115, auditing T001-115 for Ai:2020ptm (`CPlimits.tex` L1858–1862, L1872–1898, L1908–1912;
`Ai:2020ptm#ASSUMP-08`, `#EQ-12`, `#EQ-13`).
Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.

We verify concrete non-vacuous instances across all regimes of T001-115 at `z = 1` (`|z|² = 1`,
`arg z = 0`):
1. Positive scale (`β = id`, `b = 1, b' = 1`, and constant `β = fun _ => 1`, `b = 1, b' = 0`):
   - At `θ = 0`, `N = 2` (`strictSum 0 2 = 3 ≠ 0`), `left_regular` gives limit `-2` and both
     `agrees` and the left-handed iterated-limit agreement (`agrees_left`) hold.
   - At the cancelling window `θ = 2π / 3`, `N = 2` (`strictSum (2π/3) 2 = 0`), `left_exceptional`
     gives limit `-2 + 2i√3` (confirming the nonzero tangent jump).
   - At `θ = π` (`phase π 1 = -1`), `agrees` holds for `b' = 0` (`β = fun _ => 1`) and fails for
     `b' = 1` (`β = id`).
2. Negative scale (`β = fun s => -s`, `b = -1, b' = -1`):
   - At `θ = π`, `N = 2`, `right_negative_regular` gives limit `-2` and `agrees` holds
     (`phase π 1 = -1`).
   - At `θ = 0`, `fullRight` at `Ω = 1` equals `2` while `agrees` fails (`phase 0 1 = 1, b' ≠ 0`).
   - At `θ = -π / 3` (`θ + π = 2π / 3`, so `strictSum (θ + π) 2 = 0`), `right_negative_limit_iff`
     excludes any iterated limit `L`.
3. Zero scale (`β = fun s => s - 1`, `b = 0, b' = 1`) at `θ = π / 3`, `Ω = 1`:
   - `partition` equals `1` at `N = 2`, `rightInsertion` jumps from `0` at `N = 1`
     (`right_zero_singleton`) to `-1` at `N = 2` (`right_zero_scale`), matching `fullRight = -1`,
     `fullLeft = -1`, and phase- and slope-unconditional `agrees` (`agrees_zero`, holding for all `θ`
     and `b'` given `z ≠ 0`, `HasDerivAt β b' |z|²`, and `β(|z|²) = 0`).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_115

noncomputable section

open Filter Topology Complex
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_115

lemma strictWindow_two_eq : strictWindow 2 = {-1, 0, 1} := by
  ext j
  rw [mem_strictWindow, abs_lt]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

lemma strictSum_zero_two_ne : strictSum 0 2 ≠ 0 := by
  unfold strictSum
  rw [strictWindow_two_eq]
  simp [phaseExp]

lemma strictSum_two_pi_div_three_two : strictSum (2 * Real.pi / 3) 2 = 0 := by
  unfold strictSum
  rw [strictWindow_two_eq]
  have hsum : ∑ n ∈ ({-1, 0, 1} : Finset ℤ), phaseExp (2 * Real.pi / 3) ^ n =
      (phaseExp (2 * Real.pi / 3))⁻¹ + 1 + phaseExp (2 * Real.pi / 3) := by
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  have hp : phaseExp (2 * Real.pi / 3) + (phaseExp (2 * Real.pi / 3))⁻¹ =
      2 * (Real.cos (2 * Real.pi / 3) : ℂ) := by
    simpa [phase, Complex.arg_one] using (phase_pair (2 * Real.pi / 3) one_ne_zero).1
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  rw [hcos] at hp
  push_cast at hp
  linear_combination hp

/-- Concrete positive-scale witnesses at `z = 1` (`β = id` with `b = 1, b' = 1`, and constant
`β = fun _ => 1` with `b = 1, b' = 0`):
1. Regular window `θ = 0, N = 2`: `leftInsertion` tends to `-2` and both `agrees` and the
   left-handed iterated-limit agreement hold.
2. Cancelling window `θ = 2π / 3, N = 2`: `leftInsertion` tends to `-2 + 2i√3`.
3. Anti-aligned angle `θ = π`: `agrees` holds when `b' = 0` and fails when `b' = 1`. -/
theorem witness_left_regular_and_exceptional :
    Tendsto (leftInsertion id 0 1 2) atTop (𝓝 (-2 : ℂ)) ∧
    agrees id 0 1 1 ∧
    IteratedLimit (leftInsertion id 0 1) atTop atTop
      (starRingEnd ℂ (value 1 (id (Complex.normSq 1)) 1 (0 + (1 : ℂ).arg))) ∧
    Tendsto (leftInsertion id (2 * Real.pi / 3) 1 2) atTop
      (𝓝 (-2 + 2 * I * (Real.sqrt 3 : ℂ))) ∧
    agrees (fun _ => 1) Real.pi 1 0 ∧
    ¬ agrees id Real.pi 1 1 := by
  have hz : (1 : ℂ) ≠ 0 := one_ne_zero
  have hid : HasDerivAt (id : ℝ → ℝ) 1 (Complex.normSq 1) := hasDerivAt_id _
  have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 (Complex.normSq 1) := hasDerivAt_const _ _
  have hpos_id : 0 < id (Complex.normSq (1 : ℂ)) := by simp
  have hpos_c : 0 < (fun _ : ℝ => (1 : ℝ)) (Complex.normSq (1 : ℂ)) := by norm_num
  have harg : (1 : ℂ).arg = 0 := Complex.arg_one
  have hreg : Tendsto (leftInsertion id 0 1 2) atTop (𝓝 (-2 : ℂ)) := by
    have h := left_regular (β := id) (z := 1) (b' := 1) 0 hz hid hpos_id
      (by decide : 0 < 2) (by simpa [harg] using strictSum_zero_two_ne)
    simpa using h
  have hex : Tendsto (leftInsertion id (2 * Real.pi / 3) 1 2) atTop
      (𝓝 (-2 + 2 * I * (Real.sqrt 3 : ℂ))) := by
    have h := left_exceptional (β := id) (z := 1) (b' := 1) (2 * Real.pi / 3) hz hid hpos_id
      (by decide : 0 < 2) (by simpa [harg] using strictSum_two_pi_div_three_two)
    have htan : Real.tan ((2 * Real.pi / 3 + (1 : ℂ).arg) / 2) = Real.sqrt 3 := by
      rw [harg, add_zero, show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three]
    rw [htan] at h
    simpa using h
  have hag0 : agrees id 0 1 1 := by
    rw [agrees_positive 0 hz hid hpos_id]
    left
    simp [phase, phaseExp]
  have hagpi_c : agrees (fun _ => 1) Real.pi 1 0 := by
    rw [agrees_positive Real.pi hz hconst hpos_c]
    right
    refine ⟨?_, rfl⟩
    simp [phase, phaseExp, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  have hnagpi_id : ¬ agrees id Real.pi 1 1 := by
    rw [agrees_positive Real.pi hz hid hpos_id]
    have hp : phase Real.pi 1 = -1 := by
      simp [phase, phaseExp, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    rw [hp]
    norm_num
  exact ⟨hreg, hag0, (agrees_left 0).mpr hag0, hex, hagpi_c, hnagpi_id⟩

/-- Concrete negative-scale witnesses at `z = 1` (`β = fun s => -s`, `b = -1, b' = -1`):
1. At `θ = π, N = 2`, `rightInsertion` tends to `-2` and `agrees` holds.
2. At `θ = 0`, `fullRight` at `Ω = 1` equals `2` while `agrees` fails (`phase 0 1 = 1, b' = -1 ≠ 0`).
3. At `θ = -π / 3`, `strictSum (θ + π) 2 = 0`, so no iterated limit `L` exists. -/
theorem witness_negative_scale :
    let β : ℝ → ℝ := fun s => -s
    Tendsto (rightInsertion β Real.pi 1 2) atTop (𝓝 (-2 : ℂ)) ∧
    agrees β Real.pi 1 (-1) ∧
    fullRight β 0 1 1 = 2 ∧
    ¬ agrees β 0 1 (-1) ∧
    ¬ ∃ L : ℂ, IteratedLimit (rightInsertion β (-Real.pi / 3) 1) atTop atTop L := by
  intro β
  have hz : (1 : ℂ) ≠ 0 := one_ne_zero
  have hb : HasDerivAt β (-1) (Complex.normSq 1) := (hasDerivAt_id _).neg
  have hneg : β (Complex.normSq (1 : ℂ)) < 0 := by simp [β]
  have harg : (1 : ℂ).arg = 0 := Complex.arg_one
  have hsum_2pi : strictSum (Real.pi + Real.pi + (1 : ℂ).arg) 2 ≠ 0 := by
    unfold strictSum
    rw [strictWindow_two_eq, harg, add_zero]
    have h2 : phaseExp (Real.pi + Real.pi) = 1 := by
      rw [phaseExp, show I * ↑(Real.pi + Real.pi) = 2 * Real.pi * I by push_cast; ring,
        Complex.exp_two_pi_mul_I]
    simp [h2]
  have hreg : Tendsto (rightInsertion β Real.pi 1 2) atTop (𝓝 (-2 : ℂ)) := by
    have h := right_negative_regular (β := β) (z := 1) (b' := -1) Real.pi hz hb hneg
      (by decide : 0 < 2) hsum_2pi
    simpa using h
  have hagpi : agrees β Real.pi 1 (-1) := by
    rw [agrees_negative Real.pi hz hb hneg]
    left
    simp [phase, phaseExp, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  have hfull0 : fullRight β 0 1 1 = 2 := by
    rw [fullRight_eq 0 hz hb one_pos]
    simp [value, β, harg]
  have hnag0 : ¬ agrees β 0 1 (-1) := by
    rw [agrees_negative 0 hz hb hneg]
    have hp : phase 0 1 = 1 := by simp [phase, phaseExp]
    rw [hp]
    norm_num
  have hnolim : ¬ ∃ L : ℂ, IteratedLimit (rightInsertion β (-Real.pi / 3) 1) atTop atTop L := by
    rintro ⟨L, hL⟩
    have h1 := ((right_negative_limit_iff (-Real.pi / 3) hz hb hneg L).mp hL).1 2 (by decide)
    have h0 : strictSum (-Real.pi / 3 + Real.pi + (1 : ℂ).arg) 2 = 0 := by
      rw [harg, add_zero, show -Real.pi / 3 + Real.pi = 2 * Real.pi / 3 by ring]
      exact strictSum_two_pi_div_three_two
    exact h1 h0
  exact ⟨hreg, hagpi, hfull0, hnag0, hnolim⟩

/-- Concrete zero-scale witness at `z = 1` (`β = fun s => s - 1`, `b = 0, b' = 1`), `θ = π / 3`,
`Ω = 1`: `partition` equals `1` at `N = 2`, `rightInsertion` jumps from `0` at `N = 1`
(`right_zero_singleton`) to `-1` at `N = 2` (`right_zero_scale`), matching `fullRight = -1`,
`fullLeft = -1`, and phase- and slope-unconditional `agrees` (via `agrees_zero`). -/
theorem witness_zero_scale_and_singleton_jump :
    let β : ℝ → ℝ := fun s => s - 1
    partition β (Real.pi / 3) 2 1 1 = 1 ∧
    rightInsertion β (Real.pi / 3) 1 1 1 = 0 ∧
    rightInsertion β (Real.pi / 3) 1 2 1 = -1 ∧
    fullRight β (Real.pi / 3) 1 1 = -1 ∧
    fullLeft β (Real.pi / 3) 1 1 = -1 ∧
    agrees β (Real.pi / 3) 1 1 := by
  intro β
  have hz : (1 : ℂ) ≠ 0 := one_ne_zero
  have hb : HasDerivAt β 1 (Complex.normSq 1) := (hasDerivAt_id _).sub_const 1
  have h0 : β (Complex.normSq (1 : ℂ)) = 0 := by simp [β]
  have harg : (1 : ℂ).arg = 0 := Complex.arg_one
  refine ⟨partition_zero_scale (Real.pi / 3) h0 (by decide : 0 < 2) 1,
    right_zero_singleton (Real.pi / 3) hz hb h0 1, ?_, ?_, ?_,
    agrees_zero (Real.pi / 3) hz hb h0⟩
  · rw [right_zero_scale (Real.pi / 3) hz hb h0 (by decide : 2 ≤ 2) one_pos, harg, add_zero,
      Real.cos_pi_div_three]
    norm_num
  · rw [fullRight_eq (Real.pi / 3) hz hb one_pos, h0, harg, add_zero, value, Real.cos_pi_div_three]
    norm_num
  · rw [fullLeft_eq (Real.pi / 3) hz hb one_pos, h0, harg, add_zero, value, Real.cos_pi_div_three]
    norm_num

end
end LeanHEP.Topics.StrongCP.Audits.R001_115
