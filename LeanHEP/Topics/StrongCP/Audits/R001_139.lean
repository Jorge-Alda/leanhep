/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_139

/-!
# Concrete witnesses and boundary checks for rotor cutoff-period and thermal winding limits

R001-139, auditing T001-139 for Ai:2025quf (`clearingcomment.tex` L146–164,
`Ai:2025quf#EQ-01` and `Ai:2025quf#EQ-02`).
Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.

We construct concrete non-vacuous instances on `atTop` over `ℕ` for:
1. `fixed_centered_boundary` (`γ = 1`, `r = 1`, `δ = 0`, `m = 1`),
2. `fixed_centered_interior` (`min(u, β - u) / L → ∞`, `r = 1`, `δ = 0`, `m = 1`),
3. `thermalWindow_fraction` (`ρ = 1/4 ∈ (0, 1)`) and `thermalWindow_full_tendsto` (`L = β/2`, `N = 0`),
4. The sharpness of `ρ < 1` in `thermalWindow_fraction`: at `L = β` (`ρ = 1`) for `m > 0` and
   `β > 0`, `thermalWindow m β u β N = 2 * thermalVariance m β` for every `u : ℝ` and `N : ℕ`
   (`thermalWindow_double_period`), and at `m = 1`, `u = 0`, `N = 0` as `β_n = n + 1 → ∞` it tends
   to `2 * rotorContactSusceptibility 1` (`witness_thermalWindow_double_period_limit`),
5. Non-vacuity and exact endpoint discrimination for `fixed_pairing_on`, `periodic_pairing_on`,
   and `pairing_limits_agree_iff` on `[0, 1]` with `u = 0`, `d = 0`, and `f = id` (`f 0 = 0 ≠ 1 = f 1`).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_139

noncomputable section

open Filter Real LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.Extensions.T001_120
open LeanHEP.Topics.StrongCP.Extensions.T001_131
open LeanHEP.Topics.StrongCP.Extensions.T001_139
open scoped Topology

/-- Concrete non-vacuous witness for `fixed_centered_boundary` with `m = 1`, `β_n = n + 2`,
`L_n = 1`, `u_n = 1` (`γ = 1`), `d_n = 0` (`δ = 0`), and `N_n = n + 2` (`r = 1`). -/
theorem witness_fixed_centered_boundary :
    Tendsto
      (fun n : ℕ =>
        ∫ t in (1 : ℝ) - 1..(1 : ℝ) + 1,
          fixedCorrelator 1 ((n : ℝ) + 2) 0 (n + 2) t 1)
      atTop
      (𝓝 (rotorContactSusceptibility 1 *
        (share (1 / 2) + (share ((1 + 1 / 2) * 1) - share ((1 - 1 / 2) * 1)) / 2) +
        0 / (2 * π ^ 2))) := by
  have hβ : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  have hL : ∀ n : ℕ, (0 : ℝ) < 1 := fun _ => by norm_num
  have hw : ∀ n : ℕ, (1 : ℝ) ≤ min 1 (((n : ℝ) + 2) - 1) := fun n =>
    le_min le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hx : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ)) * ((1 : ℝ) / ((n : ℝ) + 2))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have hne : (n : ℝ) + 2 ≠ 0 := (hβ n).ne'
    push_cast
    field_simp [hne]
  have hg : Tendsto (fun n : ℕ => min (1 : ℝ) (((n : ℝ) + 2) - 1) / 1) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => ?_
    rw [div_one, min_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  have hd : Tendsto (fun n : ℕ => (0 : ℝ) ^ 2 * 1 / ((n : ℝ) + 2) ^ 2) atTop (𝓝 0) := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      tendsto_const_nhds]
  exact fixed_centered_boundary (by norm_num) hβ hL hw hx hr hg hd

/-- Concrete non-vacuous witness for `fixed_centered_interior` with `m = 1`, `β_n = 2(n + 2)`,
`L_n = 1`, `u_n = n + 2` (midpoint, so `min(u_n, β_n - u_n) / L_n = n + 2 → +∞`),
`d_n = 0` (`δ = 0`), and `N_n = 2(n + 2)` (`r = 1`). -/
theorem witness_fixed_centered_interior :
    Tendsto
      (fun n : ℕ =>
        ∫ t in ((n : ℝ) + 2) - 1..((n : ℝ) + 2) + 1,
          fixedCorrelator 1 (2 * ((n : ℝ) + 2)) 0 (2 * (n + 2)) t ((n : ℝ) + 2))
      atTop
      (𝓝 (rotorContactSusceptibility 1 * share (1 / 2) + 0 / (2 * π ^ 2))) := by
  have hβ : ∀ n : ℕ, (0 : ℝ) < 2 * ((n : ℝ) + 2) := fun n => by positivity
  have hL : ∀ n : ℕ, (0 : ℝ) < 1 := fun _ => by norm_num
  have hw : ∀ n : ℕ, (1 : ℝ) ≤ min ((n : ℝ) + 2) (2 * ((n : ℝ) + 2) - ((n : ℝ) + 2)) := fun n => by
    have hsub : 2 * ((n : ℝ) + 2) - ((n : ℝ) + 2) = (n : ℝ) + 2 := by ring
    rw [hsub, min_self]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
  have hr : Tendsto (fun n : ℕ => (((2 * (n + 2) : ℕ) : ℝ)) * ((1 : ℝ) / (2 * ((n : ℝ) + 2))))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have hne : 2 * ((n : ℝ) + 2) ≠ 0 := (hβ n).ne'
    push_cast
    field_simp [hne]
  have hg : Tendsto (fun n : ℕ => min ((n : ℝ) + 2) (2 * ((n : ℝ) + 2) - ((n : ℝ) + 2)) / 1)
      atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))).congr fun n => ?_
    have hsub : 2 * ((n : ℝ) + 2) - ((n : ℝ) + 2) = (n : ℝ) + 2 := by ring
    rw [hsub, min_self, div_one]
  have hd : Tendsto (fun n : ℕ => (0 : ℝ) ^ 2 * 1 / (2 * ((n : ℝ) + 2)) ^ 2) atTop (𝓝 0) := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      tendsto_const_nhds]
  exact fixed_centered_interior (by norm_num) hβ hL hw hx hr hg hd

/-- Concrete non-vacuous witness for `thermalWindow_fraction` at `ρ = 1/4 ∈ (0, 1)` and `m = 1`. -/
theorem witness_thermalWindow_fraction :
    Tendsto (fun n : ℕ => thermalWindow 1 ((n : ℝ) + 1) 0 (((n : ℝ) + 1) / 4) (n + 1))
      atTop (𝓝 (rotorContactSusceptibility 1)) := by
  have hβ : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hb : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hy : Tendsto (fun n : ℕ => (((n : ℝ) + 1) / 4) / ((n : ℝ) + 1)) atTop (𝓝 (1 / 4 : ℝ)) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have hne : (n : ℝ) + 1 ≠ 0 := (hβ n).ne'
    field_simp [hne]
  have hr : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) * ((((n : ℝ) + 1) / 4) / ((n : ℝ) + 1)))
      atTop atTop := by
    refine (hb.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 4)).congr fun n => ?_
    have hne : (n : ℝ) + 1 ≠ 0 := (hβ n).ne'
    push_cast
    field_simp [hne]
  exact thermalWindow_fraction (by norm_num) hβ hb (by norm_num) (by norm_num) hy hr

/-- Concrete witness for `thermalWindow_full_tendsto` at `L = β / 2` with trivial cutoff `N ≡ 0`,
confirming cutoff independence at one full period. -/
theorem witness_thermalWindow_full_zero_cutoff :
    Tendsto (fun n : ℕ => thermalWindow 1 ((n : ℝ) + 1) 0 (((n : ℝ) + 1) / 2) 0)
      atTop (𝓝 (rotorContactSusceptibility 1)) :=
  thermalWindow_full_tendsto (by norm_num) (fun n => by positivity)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) (fun _ => 0)

/-- Boundary sharpness at `L = β` (`ρ = 1`): for `m > 0` and `β > 0`, the window `[u - β, u + β]`
spans two full periods, so `thermalWindow m β u β N = 2 * thermalVariance m β` for every `u : ℝ`
and every cutoff `N : ℕ` (combining with `thermalVariance_tendsto hm` as `β → ∞` to give limit
`2 * rotorContactSusceptibility m ≠ rotorContactSusceptibility m`, showing why `ρ < 1` in
`thermalWindow_fraction` is strictly necessary). -/
theorem thermalWindow_double_period {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (u : ℝ) (N : ℕ) :
    thermalWindow m β u β N = 2 * thermalVariance m β := by
  rw [(thermalWindow_exact hm hβ u β N).2, div_self hβ.ne']
  have hm1 : mass N 1 = 2 := by
    have h := mass_nat_add N 1 0
    have hm0 : mass N 0 = 0 := by simp [mass]
    simpa [hm0] using h
  rw [hm1]
  ring

theorem witness_thermalWindow_double_period_limit :
    Tendsto (fun n : ℕ => thermalWindow 1 ((n : ℝ) + 1) 0 ((n : ℝ) + 1) 0)
      atTop (𝓝 (2 * rotorContactSusceptibility 1)) := by
  have hEq : (fun n : ℕ => thermalWindow 1 ((n : ℝ) + 1) 0 ((n : ℝ) + 1) 0) =
      fun n : ℕ => 2 * thermalVariance 1 ((n : ℝ) + 1) := by
    funext n
    exact thermalWindow_double_period (by norm_num) (by positivity) 0 0
  rw [hEq]
  have hb : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact ((thermalVariance_tendsto (by norm_num : (0 : ℝ) < 1)).comp hb).const_mul 2

/-- Concrete endpoint pairing witness on `[0, 1]` with `u = 0`, `f = id` (`f 0 = 0 ≠ 1 = f 1`):
both `fixed_pairing_on` and `periodic_pairing_on` apply non-vacuously, and `pairing_limits_agree_iff`
confirms their limits strictly disagree. -/
theorem witness_endpoint_pairing_disagree :
    Tendsto (fun N => ∫ t in (0 : ℝ)..1, fixedCorrelator 1 1 0 N t 0 * t) atTop
      (𝓝 (rotorContactSusceptibility 1 * (fixedWeight 1 0 0 1 * 0) +
        rotorSmoothTerm 1 1 0 * ∫ t in (0 : ℝ)..1, t)) ∧
    Tendsto (fun N => ∫ t in (0 : ℝ)..1, modeVelocity 1 1 0 N t 0 * t) atTop
      (𝓝 (rotorContactSusceptibility 1 * periodicTerm 1 0 0 1 id +
        rotorSmoothTerm 1 1 0 * ∫ t in (0 : ℝ)..1, t)) ∧
    rotorContactSusceptibility 1 * (fixedWeight 1 0 0 1 * (id 0)) +
        rotorSmoothTerm 1 1 0 * (∫ t in (0 : ℝ)..1, id t) ≠
      rotorContactSusceptibility 1 * periodicTerm 1 0 0 1 id +
        rotorSmoothTerm 1 1 0 * (∫ t in (0 : ℝ)..1, id t) := by
  have hf : ContDiffOn ℝ 1 (id : ℝ → ℝ) (Set.Icc 0 1) := contDiff_id.contDiffOn
  have h1 := fixed_pairing_on (m := 1) (β := 1) (u := 0) (a := 0) (b := 1)
    (by norm_num) (by norm_num) 0 ⟨le_rfl, by norm_num⟩ le_rfl (by norm_num) le_rfl hf
  have h2 := periodic_pairing_on (m := 1) (β := 1) (u := 0) (a := 0) (b := 1)
    (by norm_num) (by norm_num) 0 ⟨le_rfl, by norm_num⟩ le_rfl (by norm_num) le_rfl hf
  have hne : rotorContactSusceptibility 1 * (fixedWeight 1 0 0 1 * (id 0)) +
      rotorSmoothTerm 1 1 0 * (∫ t in (0 : ℝ)..1, id t) ≠
      rotorContactSusceptibility 1 * periodicTerm 1 0 0 1 id +
        rotorSmoothTerm 1 1 0 * (∫ t in (0 : ℝ)..1, id t) := by
    rw [ne_eq, pairing_limits_agree_iff (by norm_num : (0 : ℝ) < 1) 0 id]
    simp
  exact ⟨h1, h2, hne⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_139
