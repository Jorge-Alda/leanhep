/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_35
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Minimal angle conditions for the two-flavour scalar coefficient (`T001-45`)

`Ai:2025quf` (`clearingcomment.tex`, L214, `#CLAIM-01`) states that after the
nucleon redefinition the `c₁, c₂` terms give `L_{πpn} ∼ (θ̄ + ξ) π⁺ p̄ n`.
`T001-35` reduced the `p̄ n` scalar (CP-odd) coefficient at first order in the
symmetric pion parametrization to `Re K`, with
`K = Kang m₁ m₂ β φ₁ φ₂ = i a b (a μ₁ + b μ₂)/(a + b)`, `a = e^{iφ₁/2}`,
`b = e^{iφ₂/2}`, `μⱼ = mⱼ e^{iβ/2}` (`β = θ̄`). This file sorts out which
hypotheses of the `T001-35` angle theorems are needed for what. Throughout,
`p = (β + φ₁ + φ₂)/2` and `d = (φ₁ - φ₂)/4`; the vacuum relations are
(C1) `φ₁ + φ₂ = ξ` and (C2) `m₁ sin(β/2 + φ₁) = m₂ sin(β/2 + φ₂)`.

1. **Mass-sum and mass-difference form.** On `cos d ≠ 0`,
   `Re K = -(m₁ + m₂) sin p / 2 - (m₁ - m₂) cos p sin d / (2 cos d)`
   (`Kang_re_sum_diff`). (C2) is equivalent to
   `(m₁ - m₂) sin p cos 2d + (m₁ + m₂) cos p sin 2d = 0` (`C2_iff_sum_diff`).
2. **Equal masses: the coefficient.** For `m₁ = m₂ = m`, `cos d ≠ 0` alone gives
   `Re K = -m sin((β + φ₁ + φ₂)/2)` (`Kang_re_equal_mass_coeff`); no sign of
   `m`, no (C2) and no condition on `cos p` is used. With (C1) this is
   `-m sin((β + ξ)/2)` (`Kang_re_equal_mass_C1`). The window
   `|φ₁ - φ₂| < 2π` implies `cos d > 0` (`cos_quarter_pos_of_window`), so the
   window and (C1) alone give the `T001-35` value
   `Re K = -m sin((β + ξ)/2)` (`Kang_re_equal_mass_of_window`). The hypotheses
   `m > 0`, (C2) and `cos((β + ξ)/2) ≠ 0` of `Kang_re_equal_mass` are not needed
   for this value.
3. **Equal masses: equality of the vacuum angles.** For equal masses (C2) is
   equivalent to `m cos p sin(2d) = 0` (`equal_mass_C2_iff`). Then `m ≠ 0`,
   (C2), `cos p ≠ 0` and the window give `φ₁ = φ₂`, without (C1)
   (`equal_mass_angles_eq`). With (C1), `cos p = cos((β + ξ)/2)`. Each of these
   hypotheses is needed, by explicit data with `φ₁ ≠ φ₂` and the other
   hypotheses holding: `cos p = 0` (`stationary_cos_p_zero`, which works for all
   `m₁, m₂` and also satisfies (C1) and the window), `m = 0`
   (`angles_ne_of_mass_zero`), the window (`angles_ne_outside_window`), and
   (C2) (`angles_ne_without_C2`). At the `cos p = 0` data,
   `Re K = -(m₁ + m₂)/2`, which for equal masses is `-m sin((β + ξ)/2)`.
4. **`β + ξ` versus `β + φ₁ + φ₂`.** Without (C1) the coefficient depends on
   `β + φ₁ + φ₂`, not on `β + ξ`: with `m > 0`, `β = 0`, `φ₁ = φ₂ = π/2` and
   `ξ = 0`, (C2) and the window hold and `β + ξ = 0`, but `Re K = -m ≠ 0`
   (`without_C1_counterexample`).
5. **`cos d = 0`.** Then `a + b = 0` (`exp_add_exp_half`), and Lean's total
   division gives `K = 0`, so `Re K = 0` (`Kang_eq_zero_of_cos_eq_zero`). This
   value is a convention, not a limit. Along the path `β = B - s`, `φ₁ = s`,
   `φ₂` fixed (so `p = (B + φ₂)/2` is constant), approach
   `s₀ = φ₂ + 2π`, where `d = π/2`. If `(m₁ - m₂) cos p = 0`, the scalar
   coefficient has the finite limit `-(m₁ + m₂) sin p / 2` from both sides
   (`Kang_re_removable`); it differs from the Lean value `0` exactly when
   `(m₁ + m₂) sin p ≠ 0` (`Kang_re_removable_ne_value`). If
   `(m₁ - m₂) cos p ≠ 0`, then `|Re K| → ∞` (`Kang_re_abs_tendsto_atTop`).

**Scope honesty.** Everything here is about the `T001-35` coefficient `Re K`,
which refers to the first-order objects and the symmetric pion parametrization
defined there; the chiral-pair redefinition rule is a definition. (C1) is an
approximate relation in the paper (L206), used here as an exact hypothesis
where stated. The `cos d = 0` limits are along the one-parameter path above,
not in all directions of `(β, φ₁, φ₂)`.

- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L214` (`Ai:2025quf#CLAIM-01`)
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.ScalarAngles

open Complex Filter Topology Set
open LeanHEP.Topics.StrongCP.NucleonSpurion

/-! ## Mass-sum and mass-difference form -/

/-- **Mass-sum / mass-difference form of `Re K`.** On `cos d ≠ 0`,
`Re K = -(m₁ + m₂) sin p / 2 - (m₁ - m₂) cos p sin d / (2 cos d)`, with
`p = (β + φ₁ + φ₂)/2` and `d = (φ₁ - φ₂)/4`. -/
theorem Kang_re_sum_diff (m₁ m₂ β φ₁ φ₂ : ℝ) (hc : Real.cos ((φ₁ - φ₂) / 4) ≠ 0) :
    (Kang m₁ m₂ β φ₁ φ₂).re =
      -((m₁ + m₂) * Real.sin ((β + φ₁ + φ₂) / 2)) / 2 -
        (m₁ - m₂) * Real.cos ((β + φ₁ + φ₂) / 2) * Real.sin ((φ₁ - φ₂) / 4) /
          (2 * Real.cos ((φ₁ - φ₂) / 4)) := by
  rw [Kang_re _ _ _ _ _ hc, Real.sin_add, Real.sin_sub]
  field_simp
  ring

/-- **(C2) in mass-sum / mass-difference form.** With `p = (β + φ₁ + φ₂)/2` and
`2d = (φ₁ - φ₂)/2`: `m₁ sin(β/2 + φ₁) = m₂ sin(β/2 + φ₂)` iff
`(m₁ - m₂) sin p cos 2d + (m₁ + m₂) cos p sin 2d = 0`. -/
theorem C2_iff_sum_diff (m₁ m₂ β φ₁ φ₂ : ℝ) :
    m₁ * Real.sin (β / 2 + φ₁) = m₂ * Real.sin (β / 2 + φ₂) ↔
      (m₁ - m₂) * Real.sin ((β + φ₁ + φ₂) / 2) * Real.cos ((φ₁ - φ₂) / 2) +
        (m₁ + m₂) * Real.cos ((β + φ₁ + φ₂) / 2) * Real.sin ((φ₁ - φ₂) / 2) = 0 := by
  have e1 : β / 2 + φ₁ = (β + φ₁ + φ₂) / 2 + (φ₁ - φ₂) / 2 := by ring
  have e2 : β / 2 + φ₂ = (β + φ₁ + φ₂) / 2 - (φ₁ - φ₂) / 2 := by ring
  rw [e1, e2, Real.sin_add, Real.sin_sub]
  constructor <;> intro h <;> linarith

/-! ## Equal masses -/

/-- **Equal masses: the coefficient needs only `cos d ≠ 0`.**
`Re K = -m sin((β + φ₁ + φ₂)/2)` for every real `m` (no sign condition), with no
(C1), no (C2) and no condition on `cos p`. -/
theorem Kang_re_equal_mass_coeff (m β φ₁ φ₂ : ℝ) (hc : Real.cos ((φ₁ - φ₂) / 4) ≠ 0) :
    (Kang m m β φ₁ φ₂).re = -(m * Real.sin ((β + φ₁ + φ₂) / 2)) := by
  rw [Kang_re_sum_diff _ _ _ _ _ hc]
  ring

/-- **Equal masses with (C1).** `cos d ≠ 0` and `φ₁ + φ₂ = ξ` give
`Re K = -m sin((β + ξ)/2)`. -/
theorem Kang_re_equal_mass_C1 {m β φ₁ φ₂ ξ : ℝ} (hc : Real.cos ((φ₁ - φ₂) / 4) ≠ 0)
    (hC1 : φ₁ + φ₂ = ξ) :
    (Kang m m β φ₁ φ₂).re = -(m * Real.sin ((β + ξ) / 2)) := by
  rw [Kang_re_equal_mass_coeff _ _ _ _ hc, ← hC1, add_assoc]

/-- The window `|φ₁ - φ₂| < 2π` gives `cos((φ₁ - φ₂)/4) > 0`. -/
theorem cos_quarter_pos_of_window {φ₁ φ₂ : ℝ} (hφ : |φ₁ - φ₂| < 2 * Real.pi) :
    0 < Real.cos ((φ₁ - φ₂) / 4) := by
  have h := abs_lt.mp hφ
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith

/-- **The `T001-35` equal-mass value from the window and (C1) alone.**
`|φ₁ - φ₂| < 2π` and `φ₁ + φ₂ = ξ` give `Re K = -m sin((β + ξ)/2)`; no sign of
`m`, no (C2) and no `cos((β + ξ)/2) ≠ 0` is needed. -/
theorem Kang_re_equal_mass_of_window {m β φ₁ φ₂ ξ : ℝ} (hφ : |φ₁ - φ₂| < 2 * Real.pi)
    (hC1 : φ₁ + φ₂ = ξ) :
    (Kang m m β φ₁ φ₂).re = -(m * Real.sin ((β + ξ) / 2)) :=
  Kang_re_equal_mass_C1 (cos_quarter_pos_of_window hφ).ne' hC1

/-- **Equal-mass (C2).** `m sin(β/2 + φ₁) = m sin(β/2 + φ₂)` iff
`m cos p sin((φ₁ - φ₂)/2) = 0` with `p = (β + φ₁ + φ₂)/2`. -/
theorem equal_mass_C2_iff (m β φ₁ φ₂ : ℝ) :
    m * Real.sin (β / 2 + φ₁) = m * Real.sin (β / 2 + φ₂) ↔
      m * Real.cos ((β + φ₁ + φ₂) / 2) * Real.sin ((φ₁ - φ₂) / 2) = 0 := by
  rw [C2_iff_sum_diff]
  constructor <;> intro h <;> linarith

/-- **Equal masses: equality of the vacuum angles.** `m ≠ 0`, (C2),
`cos((β + φ₁ + φ₂)/2) ≠ 0` and `|φ₁ - φ₂| < 2π` give `φ₁ = φ₂`. (C1) is not
used. -/
theorem equal_mass_angles_eq {m β φ₁ φ₂ : ℝ} (hm : m ≠ 0)
    (hC2 : m * Real.sin (β / 2 + φ₁) = m * Real.sin (β / 2 + φ₂))
    (hp : Real.cos ((β + φ₁ + φ₂) / 2) ≠ 0) (hφ : |φ₁ - φ₂| < 2 * Real.pi) :
    φ₁ = φ₂ := by
  have h := (equal_mass_C2_iff m β φ₁ φ₂).mp hC2
  have hs : Real.sin ((φ₁ - φ₂) / 2) = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hm
      · exact absurd h'' hp
    · exact h'
  have hlt := abs_lt.mp hφ
  have h0 : (φ₁ - φ₂) / 2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp hs
  linarith

/-- **`cos p = 0`: explicit stationary data with unequal angles, for all masses.**
`β = 0`, `φ₁ = π`, `φ₂ = 0`, `ξ = π` satisfy (C1), (C2) for every `m₁, m₂`,
and the window; `cos p = 0`, `φ₁ ≠ φ₂`, and `Re K = -(m₁ + m₂)/2`. For
`m₁ = m₂ = m` this is `-m sin((β + ξ)/2)`. -/
theorem stationary_cos_p_zero (m₁ m₂ : ℝ) :
    Real.pi + 0 = Real.pi ∧
      m₁ * Real.sin (0 / 2 + Real.pi) = m₂ * Real.sin (0 / 2 + 0) ∧
      |Real.pi - 0| < 2 * Real.pi ∧
      Real.cos ((0 + Real.pi + 0) / 2) = 0 ∧ Real.pi ≠ 0 ∧
      (Kang m₁ m₂ 0 Real.pi 0).re = -(m₁ + m₂) / 2 ∧
      (Kang m₁ m₁ 0 Real.pi 0).re = -(m₁ * Real.sin ((0 + Real.pi) / 2)) := by
  have hc : Real.cos ((Real.pi - 0) / 4) ≠ 0 := by
    apply (cos_quarter_pos_of_window _).ne'
    rw [sub_zero, abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  have hp : (0 + Real.pi + 0) / 2 = Real.pi / 2 := by ring
  refine ⟨add_zero _, by simp, ?_, by rw [hp, Real.cos_pi_div_two], Real.pi_ne_zero, ?_, ?_⟩
  · rw [sub_zero, abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  · rw [Kang_re_sum_diff _ _ _ _ _ hc, hp, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  · rw [Kang_re_equal_mass_coeff _ _ _ _ hc, hp, zero_add]

/-- **`m ≠ 0` is needed.** `m = 0`, `β = 0`, `φ₁ = 1`, `φ₂ = 0`: (C2), the
window and `cos p ≠ 0` hold, and `φ₁ ≠ φ₂`. -/
theorem angles_ne_of_mass_zero :
    (0 : ℝ) * Real.sin (0 / 2 + 1) = 0 * Real.sin (0 / 2 + 0) ∧
      |(1 : ℝ) - 0| < 2 * Real.pi ∧ Real.cos ((0 + 1 + 0) / 2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨by simp, ?_, ?_, one_ne_zero⟩
  · rw [sub_zero, abs_one]; linarith [Real.two_le_pi]
  · apply (Real.cos_pos_of_mem_Ioo _).ne'
    constructor <;> linarith [Real.two_le_pi]

/-- **The window is needed.** For every `m` and `β`, `φ₁ = 4π`, `φ₂ = 0`
satisfy (C2) and violate the window, with `cos p = cos(β/2)` and
`cos d = -1 ≠ 0`, but `φ₁ ≠ φ₂`. For `m ≠ 0` and `cos(β/2) ≠ 0` (e.g. `β = 0`)
all other hypotheses of `equal_mass_angles_eq` hold. Here
`Re K = -m sin((β + 4π)/2)`, the value given by (C1) with `ξ = 4π`. -/
theorem angles_ne_outside_window (m β : ℝ) :
    m * Real.sin (β / 2 + 4 * Real.pi) = m * Real.sin (β / 2 + 0) ∧
      2 * Real.pi ≤ |4 * Real.pi - 0| ∧
      Real.cos ((β + 4 * Real.pi + 0) / 2) = Real.cos (β / 2) ∧
      Real.cos ((4 * Real.pi - 0) / 4) = -1 ∧ 4 * Real.pi ≠ 0 ∧
      (Kang m m β (4 * Real.pi) 0).re = -(m * Real.sin ((β + 4 * Real.pi) / 2)) := by
  have hd : Real.cos ((4 * Real.pi - 0) / 4) = -1 := by
    rw [show (4 * Real.pi - 0) / 4 = Real.pi by ring, Real.cos_pi]
  refine ⟨?_, ?_, ?_, hd, by positivity, ?_⟩
  · rw [add_zero, show β / 2 + 4 * Real.pi = β / 2 + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi]
  · rw [sub_zero, abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  · rw [show (β + 4 * Real.pi + 0) / 2 = β / 2 + (1 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi]
  · rw [Kang_re_equal_mass_coeff _ _ _ _ (by rw [hd]; norm_num), add_zero]

/-- **(C2) is needed.** `m = 1`, `β = 0`, `φ₁ = 1`, `φ₂ = 0`: `m > 0`, the
window and `cos p ≠ 0` hold, `φ₁ ≠ φ₂`, and (C2) fails. -/
theorem angles_ne_without_C2 :
    (0 : ℝ) < 1 ∧ |(1 : ℝ) - 0| < 2 * Real.pi ∧ Real.cos ((0 + 1 + 0) / 2 : ℝ) ≠ 0 ∧
      (1 : ℝ) ≠ 0 ∧ (1 : ℝ) * Real.sin (0 / 2 + 1) ≠ 1 * Real.sin (0 / 2 + 0) := by
  obtain ⟨-, h2, h3, -⟩ := angles_ne_of_mass_zero
  refine ⟨one_pos, h2, h3, one_ne_zero, ?_⟩
  rw [zero_div, zero_add, zero_add, Real.sin_zero, one_mul, mul_zero]
  exact (Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.two_le_pi])).ne'

/-- **Without (C1), `β + ξ = 0` does not force `Re K = 0`.** For `m > 0`,
`β = 0`, `φ₁ = φ₂ = π/2`, `ξ = 0`: (C2) and the window hold and `β + ξ = 0`, but
`φ₁ + φ₂ ≠ ξ` and `Re K = -m ≠ 0`. -/
theorem without_C1_counterexample {m : ℝ} (hm : 0 < m) :
    m * Real.sin (0 / 2 + Real.pi / 2) = m * Real.sin (0 / 2 + Real.pi / 2) ∧
      |Real.pi / 2 - Real.pi / 2| < 2 * Real.pi ∧ (0 : ℝ) + 0 = 0 ∧
      Real.pi / 2 + Real.pi / 2 ≠ 0 ∧
      (Kang m m 0 (Real.pi / 2) (Real.pi / 2)).re = -m ∧
      (Kang m m 0 (Real.pi / 2) (Real.pi / 2)).re ≠ 0 := by
  have hre : (Kang m m 0 (Real.pi / 2) (Real.pi / 2)).re = -m := by
    rw [Kang_re_equal_mass_coeff _ _ _ _ (by simp),
      show (0 + Real.pi / 2 + Real.pi / 2) / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two,
      mul_one]
  refine ⟨rfl, by simp [Real.pi_pos], add_zero _, by linarith [Real.pi_pos], hre, ?_⟩
  rw [hre]
  exact neg_ne_zero.mpr hm.ne'

/-! ## The degenerate set `cos d = 0` -/

/-- `a + b = 2 cos d · e^{i(φ₁ + φ₂)/4}` for `a = e^{iφ₁/2}`, `b = e^{iφ₂/2}`. -/
theorem exp_add_exp_half (φ₁ φ₂ : ℝ) :
    exp ((φ₁ / 2 : ℝ) * I) + exp ((φ₂ / 2 : ℝ) * I) =
      2 * (Real.cos ((φ₁ - φ₂) / 4) : ℂ) * exp (((φ₁ + φ₂) / 4 : ℝ) * I) := by
  rw [Complex.ofReal_cos, Complex.cos, mul_div_cancel₀ _ (two_ne_zero' ℂ), add_mul,
    ← exp_add, ← exp_add]
  congr 2 <;> push_cast <;> ring

/-- **Lean's total division at `cos d = 0`.** Then `a + b = 0` and
`Kang m₁ m₂ β φ₁ φ₂ = 0`. -/
theorem Kang_eq_zero_of_cos_eq_zero (m₁ m₂ β φ₁ φ₂ : ℝ)
    (hc : Real.cos ((φ₁ - φ₂) / 4) = 0) : Kang m₁ m₂ β φ₁ φ₂ = 0 := by
  unfold Kang Kcoef
  rw [exp_add_exp_half, hc]
  simp

/-- Near `s₀ = φ₂ + 2π` (punctured), `cos((s - φ₂)/4) ≠ 0`. -/
theorem eventually_cos_ne_zero (φ₂ : ℝ) :
    ∀ᶠ s in 𝓝[≠] (φ₂ + 2 * Real.pi), Real.cos ((s - φ₂) / 4) ≠ 0 := by
  have hI : Ioo (φ₂ + 2 * Real.pi - 2 * Real.pi) (φ₂ + 2 * Real.pi + 2 * Real.pi) ∈
      𝓝 (φ₂ + 2 * Real.pi) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hI] with s hs hs'
  have hs0 : s - φ₂ - 2 * Real.pi ≠ 0 := fun h =>
    hs (Set.mem_singleton_iff.mpr (by linarith))
  have e : (s - φ₂) / 4 = (s - φ₂ - 2 * Real.pi) / 4 + Real.pi / 2 := by ring
  rw [e, Real.cos_add_pi_div_two, neg_ne_zero]
  intro h
  have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hs'.1, hs'.2, Real.pi_pos])
    (by linarith [hs'.1, hs'.2, Real.pi_pos])).mp h
  exact hs0 (by linarith)

/-- At `s₀ = φ₂ + 2π`, `cos((s₀ - φ₂)/4) = 0`. -/
theorem cos_at_s0 (φ₂ : ℝ) : Real.cos ((φ₂ + 2 * Real.pi - φ₂) / 4) = 0 := by
  rw [show (φ₂ + 2 * Real.pi - φ₂) / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- **Removable limit when `(m₁ - m₂) cos p = 0`.** Along `β = B - s`, `φ₁ = s`
(so `p = (B + φ₂)/2` is fixed), as `s → φ₂ + 2π` with `s ≠ φ₂ + 2π`, `Re K`
tends to `-(m₁ + m₂) sin p / 2`, while the Lean value at `s = φ₂ + 2π` is `0`. -/
theorem Kang_re_removable (m₁ m₂ B φ₂ : ℝ) (hD : (m₁ - m₂) * Real.cos ((B + φ₂) / 2) = 0) :
    Tendsto (fun s => (Kang m₁ m₂ (B - s) s φ₂).re) (𝓝[≠] (φ₂ + 2 * Real.pi))
        (𝓝 (-((m₁ + m₂) * Real.sin ((B + φ₂) / 2)) / 2)) ∧
      (Kang m₁ m₂ (B - (φ₂ + 2 * Real.pi)) (φ₂ + 2 * Real.pi) φ₂).re = 0 := by
  refine ⟨?_, by rw [Kang_eq_zero_of_cos_eq_zero _ _ _ _ _ (cos_at_s0 φ₂), zero_re]⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cos_ne_zero φ₂] with s hc
  rw [Kang_re_sum_diff _ _ _ _ _ hc, show (B - s + s + φ₂) / 2 = (B + φ₂) / 2 by ring, hD,
    zero_mul, zero_div, sub_zero]

/-- The removable limit differs from the Lean value `0` iff
`(m₁ + m₂) sin p ≠ 0`. -/
theorem Kang_re_removable_ne_value (m₁ m₂ B φ₂ : ℝ) :
    -((m₁ + m₂) * Real.sin ((B + φ₂) / 2)) / 2 ≠
        (Kang m₁ m₂ (B - (φ₂ + 2 * Real.pi)) (φ₂ + 2 * Real.pi) φ₂).re ↔
      (m₁ + m₂) * Real.sin ((B + φ₂) / 2) ≠ 0 := by
  rw [Kang_eq_zero_of_cos_eq_zero _ _ _ _ _ (cos_at_s0 φ₂), zero_re]
  constructor <;> intro h h' <;> apply h <;> linarith

/-- **Divergence when `(m₁ - m₂) cos p ≠ 0`.** Along the same path,
`|Re K| → ∞` as `s → φ₂ + 2π` with `s ≠ φ₂ + 2π`. -/
theorem Kang_re_abs_tendsto_atTop (m₁ m₂ B φ₂ : ℝ)
    (hD : (m₁ - m₂) * Real.cos ((B + φ₂) / 2) ≠ 0) :
    Tendsto (fun s => |(Kang m₁ m₂ (B - s) s φ₂).re|) (𝓝[≠] (φ₂ + 2 * Real.pi)) atTop := by
  set s₀ := φ₂ + 2 * Real.pi
  set C := (m₁ - m₂) * Real.cos ((B + φ₂) / 2)
  set A := -((m₁ + m₂) * Real.sin ((B + φ₂) / 2)) / 2
  -- numerator factor `|C sin d| / 2 → |C| / 2 > 0`
  have hg : Tendsto (fun s => |C * Real.sin ((s - φ₂) / 4)| / 2) (𝓝[≠] s₀) (𝓝 (|C| / 2)) := by
    have hcont : Continuous fun s => |C * Real.sin ((s - φ₂) / 4)| / 2 := by fun_prop
    have h : Tendsto _ (𝓝[≠] s₀) _ := (hcont.tendsto s₀).mono_left nhdsWithin_le_nhds
    rwa [show (s₀ - φ₂) / 4 = Real.pi / 2 by simp only [s₀]; ring, Real.sin_pi_div_two,
      mul_one] at h
  -- `|cos d| → 0⁺`
  have hcos : Tendsto (fun s => |Real.cos ((s - φ₂) / 4)|) (𝓝[≠] s₀) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous fun s => |Real.cos ((s - φ₂) / 4)| := by fun_prop
      have h : Tendsto _ (𝓝[≠] s₀) _ := (hcont.tendsto s₀).mono_left nhdsWithin_le_nhds
      rwa [cos_at_s0, abs_zero] at h
    · filter_upwards [eventually_cos_ne_zero φ₂] with s hc
      exact abs_pos.mpr hc
  have hprod : Tendsto (fun s => |C * Real.sin ((s - φ₂) / 4)| / 2 *
      |Real.cos ((s - φ₂) / 4)|⁻¹) (𝓝[≠] s₀) atTop :=
    hg.pos_mul_atTop (by positivity) (tendsto_inv_nhdsGT_zero.comp hcos)
  have hlow : Tendsto (fun s => |C * Real.sin ((s - φ₂) / 4)| / 2 *
      |Real.cos ((s - φ₂) / 4)|⁻¹ + -|A|) (𝓝[≠] s₀) atTop :=
    hprod.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [eventually_cos_ne_zero φ₂] with s hc
  rw [Kang_re_sum_diff _ _ _ _ _ hc, show (B - s + s + φ₂) / 2 = (B + φ₂) / 2 by ring]
  have hX : |C * Real.sin ((s - φ₂) / 4) / (2 * Real.cos ((s - φ₂) / 4))| =
      |C * Real.sin ((s - φ₂) / 4)| / 2 * |Real.cos ((s - φ₂) / 4)|⁻¹ := by
    rw [abs_div, abs_mul 2, abs_two]
    field_simp
  have htri := abs_sub_abs_le_abs_sub (C * Real.sin ((s - φ₂) / 4) /
    (2 * Real.cos ((s - φ₂) / 4))) A
  rw [abs_sub_comm] at htri
  simp only [C, A] at hX htri ⊢
  linarith

def t001_45_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.ScalarAngles.Kang_re_sum_diff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 214
    lineEnd := 214
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.ScalarAngles
