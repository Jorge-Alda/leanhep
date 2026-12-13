/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.RotorAndChiralEFT

/-!
# Blind Adversarial Audit Witness for `R001-10` (Reviewing `T001-10`)

Certifies `LeanHEP.Topics.StrongCP.rotor_finite_beta_integral_eq_and_tendsto_zero` by proving:
1. **Non-vacuity & non-degeneracy (`r001_10_nonvacuity_nontrivial_cancellation`):**
   At `(m, β, Δn) = (1, 2, 1)` the hypotheses hold, the contact term `1 / (4 π² m)` that is
   cancelled is strictly positive, the smooth background contributes exactly its negative, and the
   finite-`β` integral equals `1 / 2 ≠ 0` (so the theorem is not a `0 = 0` identity).
2. **Necessity of the `β ≠ 0` guard (`r001_10_beta_zero_guard_needed`):**
   With Lean's `x / 0 = 0`, `rotorFiniteBetaIntegral m 0 Δn` is the bare contact term
   `1 / (4 π² m) > 0` for `m > 0`, while `Δn² / 0 = 0`; the identity genuinely fails at `β = 0`.
3. **General endpoint offset (`r001_10_general_endpoint_offset`):**
   For *any* real endpoint difference `Δφ = φ₊ - φ₋` (not only `2 π Δn`), contact plus `β` times
   the smooth term equals `Δφ² / (4 π² β)` for `β ≠ 0` and tends to `0` as `β → ∞`. This is the
   displayed formula of `Ai:2025quf#EQ-02` (`clearingcomment.tex:L161-L162`) under the same
   definitional encoding of the `τ`-integral that `rotorFiniteBetaIntegral` uses.
4. **Periodic specialisation and an off-lattice check
   (`r001_10_periodic_specialisation_and_offset_instance`):**
   Setting `Δφ = 2 π Δn` reproduces `T001-10`'s `Δn² / β`, while the non-periodic offset
   `Δφ = π / 2` at `β = 1` gives `1 / 16`, a value the integer-winding formula `Δn² / β` cannot take.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_10

/-- Concrete non-vacuity and non-degeneracy witness for
`rotor_finite_beta_integral_eq_and_tendsto_zero` at `m = 1`, `β = 2`, `Δn = 1`. -/
theorem r001_10_nonvacuity_nontrivial_cancellation :
    0 < rotorContactSusceptibility 1 ∧
      (2 : ℝ) * (-(1 / (4 * Real.pi ^ 2 * 2 * 1))) = -rotorContactSusceptibility 1 ∧
      rotorFiniteBetaIntegral 1 2 1 = 1 / 2 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · unfold rotorContactSusceptibility
    positivity
  · unfold rotorContactSusceptibility
    field_simp
  · have h := (rotor_finite_beta_integral_eq_and_tendsto_zero 1 one_ne_zero 1).1 2 two_ne_zero
    rw [h]
    norm_num

/-- The guard `β ≠ 0` in `rotor_finite_beta_integral_eq_and_tendsto_zero` is necessary: at `β = 0`
the integral is the bare contact term, which is nonzero for `m > 0`, whereas `Δn² / 0 = 0`. -/
theorem r001_10_beta_zero_guard_needed (m : ℝ) (hm : 0 < m) (Δn : ℤ) :
    rotorFiniteBetaIntegral m 0 Δn = rotorContactSusceptibility m ∧
      rotorFiniteBetaIntegral m 0 Δn ≠ (Δn : ℝ) ^ 2 / 0 := by
  have h0 : rotorFiniteBetaIntegral m 0 Δn = rotorContactSusceptibility m := by
    unfold rotorFiniteBetaIntegral
    simp
  refine ⟨h0, ?_⟩
  rw [h0, div_zero]
  unfold rotorContactSusceptibility
  positivity

/-- General endpoint offset: for every real `Δφ = φ₊ - φ₋` and `m ≠ 0`, contact plus `β` times the
smooth term equals `Δφ² / (4 π² β)` for `β ≠ 0`, and tends to `0` as `β → ∞`
(`Ai:2025quf#EQ-02`, displayed equation). -/
theorem r001_10_general_endpoint_offset (m : ℝ) (hm : m ≠ 0) (Δφ : ℝ) :
    (∀ β : ℝ, β ≠ 0 →
      rotorContactSusceptibility m + β * rotorSmoothTerm m β Δφ =
        Δφ ^ 2 / (4 * Real.pi ^ 2 * β)) ∧
      Filter.Tendsto (fun β : ℝ => rotorContactSusceptibility m + β * rotorSmoothTerm m β Δφ)
        Filter.atTop (nhds 0) := by
  have key : ∀ β : ℝ, β ≠ 0 →
      rotorContactSusceptibility m + β * rotorSmoothTerm m β Δφ =
        Δφ ^ 2 / (4 * Real.pi ^ 2 * β) := by
    intro β hβ
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    unfold rotorContactSusceptibility rotorSmoothTerm
    field_simp
    ring
  refine ⟨key, ?_⟩
  have hden : Filter.Tendsto (fun β : ℝ => 4 * Real.pi ^ 2 * β) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
  have h : Filter.Tendsto (fun β : ℝ => Δφ ^ 2 / (4 * Real.pi ^ 2 * β)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (key β hβ.ne').symm

/-- The periodic case `Δφ = 2 π Δn` of the general formula is `T001-10`'s `Δn² / β`, while the
non-periodic offset `Δφ = π / 2` at `m = β = 1` gives `1 / 16`. -/
theorem r001_10_periodic_specialisation_and_offset_instance :
    (∀ (Δn : ℤ) (β : ℝ),
      (2 * Real.pi * (Δn : ℝ)) ^ 2 / (4 * Real.pi ^ 2 * β) = (Δn : ℝ) ^ 2 / β) ∧
      rotorContactSusceptibility 1 + 1 * rotorSmoothTerm 1 1 (Real.pi / 2) = 1 / 16 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · intro Δn β
    by_cases hβ : β = 0
    · simp [hβ]
    · field_simp
      ring
  · rw [(r001_10_general_endpoint_offset 1 one_ne_zero (Real.pi / 2)).1 1 one_ne_zero]
    field_simp
    ring

end LeanHEP.Topics.StrongCP.Audits.R001_10
