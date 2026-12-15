/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Multiplicative sector weights on `ℤ` (`T001-36`)

`Ai:2024cnp#EQ-10` (`cpconservation.tex:L609-L612`, label `eq:ftheta`)
reads

  `f(Δn₁ + Δn₂) = f(Δn₁) f(Δn₂)  ⇒  f(Δn) = e^{i Δn θ}`.

This file classifies every solution `f : ℤ → ℂ` of the functional equation
and finds which extra hypothesis gives the printed form with real `θ`
(`Ai:2024cnp#ASSUMP-05`):

1. **Classification.** `f` is multiplicative iff `f = 0` or there is
   `c ≠ 0` with `f k = c ^ k` for all `k` (`sectorMultiplicative_iff`).
   Equivalently, `f = 0` or `f k = exp (i k θ)` for some **complex** `θ`
   (`sectorMultiplicative_iff_exists_complex_angle`). Each multiplicative
   `f` has `f 0 = 0` (and then `f = 0`) or `f 0 = 1`. The formula `0 ^ k`
   is *not* a solution under Mathlib's `0⁻¹ = 0` convention
   (`zero_zpow_not_multiplicative`).
2. **Unit modulus.** For multiplicative `f`, `‖f k‖ = 1` for all `k` iff
   `‖f k₀‖ = 1` for a single `k₀ ≠ 0` (`norm_eq_one_iff_exists`), in
   particular iff `‖f 1‖ = 1` (`norm_eq_one_iff_norm_one`). Asking also
   for `f 0 ≠ 0` adds nothing, since `‖f 1‖ = 1` already forces `f 0 = 1`
   (`map_zero_eq_one_of_norm_one`). Multiplicativity plus unit modulus
   holds iff `f k = exp (i k θ)` with **real** `θ`
   (`multiplicative_unit_iff_exists_real_angle`). That `θ` is unique
   modulo `2π` (`exp_phase_eq_iff`, `exp_phase_eq_iff_angle`). For
   nonzero multiplicative `f`, unit modulus is equivalent to
   boundedness of `f` on `ℤ` (`norm_eq_one_iff_bounded`).
3. **Dropping `ASSUMP-05`.** The weight `k ↦ 2 ^ k` is multiplicative but
   not unit-modulus, and it is not `exp (i k θ)` for any real `θ`
   (`two_zpow_multiplicative`, `two_zpow_not_real_phase`). In general
   `‖exp (i k θ)‖ = exp (-k · Im θ)` (`norm_exp_complex_angle`), so a
   complex angle gives a unit-modulus weight iff `Im θ = 0`
   (`complex_angle_unit_iff`). The zero weight is multiplicative but not
   unit-modulus (`zero_multiplicative`), and it is not `exp (i k θ)` for
   any complex `θ` (`zero_not_exp_form`).

**Scope honesty.** This file proves only the functional-equation step of
EQ-10, with `ℤ`-valued sector labels and complex weights. It does not
formalize the cluster-decomposition argument (`Ai:2024cnp#ASSUMP-04`,
L608) that leads to multiplicativity. Nor does it formalize the
non-integer boundary windings mentioned at L606.

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L609-L612` (`Ai:2024cnp#EQ-10`,
  `#ASSUMP-05`)
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.SectorWeights

open Complex

/-- The multiplicativity hypothesis of `Ai:2024cnp#EQ-10`:
`f (k + l) = f k * f l` for all integer sector labels. -/
def SectorMultiplicative (f : ℤ → ℂ) : Prop :=
  ∀ k l : ℤ, f (k + l) = f k * f l

namespace SectorMultiplicative

variable {f : ℤ → ℂ}

/-- A multiplicative weight has `f 0 = 0` or `f 0 = 1`. -/
theorem map_zero_eq_zero_or_one (hf : SectorMultiplicative f) :
    f 0 = 0 ∨ f 0 = 1 := by
  have h := hf 0 0
  rw [add_zero] at h
  have h' : f 0 * (f 0 - 1) = 0 := by
    rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- If `f 0 = 0`, a multiplicative weight vanishes identically. -/
theorem eq_zero_of_map_zero (hf : SectorMultiplicative f) (h0 : f 0 = 0) :
    f = 0 := by
  funext k
  have h := hf k 0
  rw [add_zero, h0, mul_zero] at h
  exact h

/-- If `f 0 = 1`, then `f 1 ≠ 0` and `f k = (f 1) ^ k` for every `k : ℤ`. -/
theorem eq_zpow_of_map_zero (hf : SectorMultiplicative f) (h0 : f 0 = 1) :
    f 1 ≠ 0 ∧ ∀ k : ℤ, f k = f 1 ^ k := by
  have hc : f 1 ≠ 0 := by
    intro h1
    have h := hf 1 (-1)
    rw [add_neg_cancel, h0, h1, zero_mul] at h
    exact one_ne_zero h
  refine ⟨hc, fun k => ?_⟩
  induction k using Int.induction_on with
  | zero => simp [h0]
  | succ i ih => rw [hf, ih, zpow_add_one₀ hc]
  | pred i ih =>
    have h := hf (-(i : ℤ) - 1) 1
    rw [sub_add_cancel, ih] at h
    rw [zpow_sub_one₀ hc, h, mul_inv_cancel_right₀ hc]

/-- A nonzero multiplicative weight has `f 0 = 1`. -/
theorem map_zero_eq_one_of_ne_zero (hf : SectorMultiplicative f) (hne : f ≠ 0) :
    f 0 = 1 :=
  hf.map_zero_eq_zero_or_one.resolve_left fun h0 => hne (hf.eq_zero_of_map_zero h0)

/-- `‖f 1‖ = 1` alone forces `f 0 = 1`: the extra normalization `f 0 ≠ 0`
is redundant. -/
theorem map_zero_eq_one_of_norm_one (hf : SectorMultiplicative f)
    (h1 : ‖f 1‖ = 1) : f 0 = 1 := by
  refine hf.map_zero_eq_one_of_ne_zero fun hz => ?_
  rw [hz, Pi.zero_apply, norm_zero] at h1
  exact zero_ne_one h1

/-- Single-point unit modulus: if `‖f k₀‖ = 1` for one `k₀ ≠ 0`, then
`‖f k‖ = 1` for every `k`. -/
theorem norm_eq_one_iff_exists (hf : SectorMultiplicative f) :
    (∀ k : ℤ, ‖f k‖ = 1) ↔ ∃ k₀ : ℤ, k₀ ≠ 0 ∧ ‖f k₀‖ = 1 := by
  constructor
  · intro h
    exact ⟨1, one_ne_zero, h 1⟩
  · rintro ⟨k₀, hk₀, hn⟩
    have hne : f ≠ 0 := by
      intro hz
      rw [hz, Pi.zero_apply, norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨hc, hpow⟩ := hf.eq_zpow_of_map_zero (hf.map_zero_eq_one_of_ne_zero hne)
    have hr : ‖f 1‖ = 1 := by
      rw [hpow k₀, norm_zpow] at hn
      rw [← one_zpow (α := ℝ) k₀] at hn
      exact (zpow_left_inj₀ (norm_nonneg _) zero_le_one hk₀).mp hn
    intro k
    rw [hpow k, norm_zpow, hr, one_zpow]

/-- Unit modulus everywhere iff `‖f 1‖ = 1`. -/
theorem norm_eq_one_iff_norm_one (hf : SectorMultiplicative f) :
    (∀ k : ℤ, ‖f k‖ = 1) ↔ ‖f 1‖ = 1 := by
  refine ⟨fun h => h 1, fun h1 => ?_⟩
  exact hf.norm_eq_one_iff_exists.mpr ⟨1, one_ne_zero, h1⟩

/-- For a nonzero multiplicative weight, unit modulus is equivalent to
boundedness on `ℤ`. -/
theorem norm_eq_one_iff_bounded (hf : SectorMultiplicative f) (hne : f ≠ 0) :
    (∀ k : ℤ, ‖f k‖ = 1) ↔ ∃ B : ℝ, ∀ k : ℤ, ‖f k‖ ≤ B := by
  constructor
  · intro h
    exact ⟨1, fun k => (h k).le⟩
  · rintro ⟨B, hB⟩
    obtain ⟨hc, hpow⟩ := hf.eq_zpow_of_map_zero (hf.map_zero_eq_one_of_ne_zero hne)
    have hr0 : 0 < ‖f 1‖ := norm_pos_iff.mpr hc
    refine hf.norm_eq_one_iff_norm_one.mpr ?_
    rcases lt_trichotomy ‖f 1‖ 1 with hlt | heq | hgt
    · exfalso
      have hinv : 1 < ‖f 1‖⁻¹ := one_lt_inv₀ hr0 |>.mpr hlt
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hinv
      have hk := hB (-(n : ℤ))
      rw [hpow, norm_zpow, zpow_neg, zpow_natCast, ← inv_pow] at hk
      linarith
    · exact heq
    · exfalso
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hgt
      have hk := hB (n : ℤ)
      rw [hpow, norm_zpow, zpow_natCast] at hk
      linarith

end SectorMultiplicative

open SectorMultiplicative

/-- **Classification (`Ai:2024cnp#EQ-10`, functional-equation step).**
`f : ℤ → ℂ` is multiplicative iff it is identically zero or `f k = c ^ k`
for some nonzero `c`. -/
theorem sectorMultiplicative_iff (f : ℤ → ℂ) :
    SectorMultiplicative f ↔ f = 0 ∨ ∃ c : ℂ, c ≠ 0 ∧ ∀ k : ℤ, f k = c ^ k := by
  constructor
  · intro hf
    rcases hf.map_zero_eq_zero_or_one with h0 | h0
    · exact Or.inl (hf.eq_zero_of_map_zero h0)
    · obtain ⟨hc, hpow⟩ := hf.eq_zpow_of_map_zero h0
      exact Or.inr ⟨f 1, hc, hpow⟩
  · rintro (rfl | ⟨c, hc, hpow⟩)
    · intro k l
      simp
    · intro k l
      rw [hpow, hpow, hpow, zpow_add₀ hc]

/-- The zero weight is multiplicative but not unit-modulus. -/
theorem zero_multiplicative :
    SectorMultiplicative (0 : ℤ → ℂ) ∧ ¬ ∀ k : ℤ, ‖(0 : ℤ → ℂ) k‖ = 1 := by
  refine ⟨fun k l => by simp, fun h => ?_⟩
  have := h 0
  simp at this

/-- The zero weight is not of the form `exp (i k θ)` for any complex `θ`. -/
theorem zero_not_exp_form :
    ¬ ∃ θ : ℂ, ∀ k : ℤ, (0 : ℤ → ℂ) k = Complex.exp (Complex.I * k * θ) := by
  rintro ⟨θ, hθ⟩
  exact Complex.exp_ne_zero _ (hθ 0).symm

/-- Edge case: with Mathlib's convention `0⁻¹ = 0`, the formula `k ↦ 0 ^ k`
is *not* multiplicative (`0 ^ 0 = 1` but `0 ^ 1 * 0 ^ (-1) = 0`), so the
zero solution must be listed separately from the `c ^ k` family. -/
theorem zero_zpow_not_multiplicative :
    ¬ SectorMultiplicative (fun k : ℤ => (0 : ℂ) ^ k) := by
  intro h
  have := h 1 (-1)
  simp at this

/-- `exp (i k θ) = (exp (i θ)) ^ k` for complex `θ` and integer `k`. -/
theorem exp_I_int_mul (θ : ℂ) (k : ℤ) :
    Complex.exp (Complex.I * k * θ) = Complex.exp (Complex.I * θ) ^ k := by
  rw [← Complex.exp_intCast_mul]
  ring_nf

/-- **Complex-angle form.** `f` is multiplicative iff `f = 0` or
`f k = exp (i k θ)` for some complex `θ`. -/
theorem sectorMultiplicative_iff_exists_complex_angle (f : ℤ → ℂ) :
    SectorMultiplicative f ↔
      f = 0 ∨ ∃ θ : ℂ, ∀ k : ℤ, f k = Complex.exp (Complex.I * k * θ) := by
  rw [sectorMultiplicative_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨c, hc, hpow⟩
    refine ⟨-Complex.I * Complex.log c, fun k => ?_⟩
    rw [hpow, exp_I_int_mul]
    congr 1
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log hc]
  · rintro ⟨θ, hθ⟩
    refine ⟨Complex.exp (Complex.I * θ), Complex.exp_ne_zero _, fun k => ?_⟩
    rw [hθ, exp_I_int_mul]

/-- `‖exp (i k θ)‖ = exp (-k · Im θ)` for complex `θ`. -/
theorem norm_exp_complex_angle (θ : ℂ) (k : ℤ) :
    ‖Complex.exp (Complex.I * k * θ)‖ = Real.exp (-(k * θ.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- A complex-angle weight is unit-modulus iff its angle is real. -/
theorem complex_angle_unit_iff (θ : ℂ) :
    (∀ k : ℤ, ‖Complex.exp (Complex.I * k * θ)‖ = 1) ↔ θ.im = 0 := by
  constructor
  · intro h
    have h1 := h 1
    rw [norm_exp_complex_angle, Real.exp_eq_one_iff] at h1
    simpa using h1
  · intro h k
    rw [norm_exp_complex_angle, h, mul_zero, neg_zero, Real.exp_zero]

/-- **Unit-modulus form (`Ai:2024cnp#EQ-10` with `#ASSUMP-05`).** `f` is
multiplicative with `‖f k‖ = 1` for every `k` iff `f k = exp (i k θ)` for
some **real** `θ`. -/
theorem multiplicative_unit_iff_exists_real_angle (f : ℤ → ℂ) :
    (SectorMultiplicative f ∧ ∀ k : ℤ, ‖f k‖ = 1) ↔
      ∃ θ : ℝ, ∀ k : ℤ, f k = Complex.exp (Complex.I * k * θ) := by
  constructor
  · rintro ⟨hf, hunit⟩
    have hne : f ≠ 0 := by
      intro hz
      have := hunit 0
      rw [hz, Pi.zero_apply, norm_zero] at this
      exact zero_ne_one this
    obtain ⟨-, hpow⟩ := hf.eq_zpow_of_map_zero (hf.map_zero_eq_one_of_ne_zero hne)
    refine ⟨Complex.arg (f 1), fun k => ?_⟩
    rw [hpow, exp_I_int_mul]
    congr 1
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (f 1)]
    rw [hunit 1, Complex.ofReal_one, one_mul, mul_comm]
  · rintro ⟨θ, hθ⟩
    have hf : SectorMultiplicative f :=
      (sectorMultiplicative_iff_exists_complex_angle f).mpr (Or.inr ⟨θ, hθ⟩)
    refine ⟨hf, fun k => ?_⟩
    rw [hθ]
    exact (complex_angle_unit_iff (θ : ℂ)).mpr (Complex.ofReal_im θ) k

/-- The printed conclusion of EQ-10 from the weakest hypothesis found here:
multiplicativity plus `‖f k₀‖ = 1` at a single `k₀ ≠ 0`. -/
theorem exists_real_angle_of_norm_one {f : ℤ → ℂ} (hf : SectorMultiplicative f)
    {k₀ : ℤ} (hk₀ : k₀ ≠ 0) (hn : ‖f k₀‖ = 1) :
    ∃ θ : ℝ, ∀ k : ℤ, f k = Complex.exp (Complex.I * k * θ) :=
  (multiplicative_unit_iff_exists_real_angle f).mp
    ⟨hf, hf.norm_eq_one_iff_exists.mpr ⟨k₀, hk₀, hn⟩⟩

/-- **Uniqueness of `θ` modulo `2π`.** Two real angles give the same weight
iff they differ by an integer multiple of `2π`. -/
theorem exp_phase_eq_iff (θ θ' : ℝ) :
    (∀ k : ℤ, Complex.exp (Complex.I * k * θ) = Complex.exp (Complex.I * k * θ')) ↔
      ∃ m : ℤ, θ' = θ + m * (2 * Real.pi) := by
  constructor
  · intro h
    have h1 := h 1
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1.symm
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp [Complex.mul_im] at him
    linarith
  · rintro ⟨m, rfl⟩ k
    rw [exp_I_int_mul, exp_I_int_mul]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-m, by push_cast; ring⟩

/-- Uniqueness of `θ`, stated with `Real.Angle = ℝ / 2πℤ`. -/
theorem exp_phase_eq_iff_angle (θ θ' : ℝ) :
    (∀ k : ℤ, Complex.exp (Complex.I * k * θ) = Complex.exp (Complex.I * k * θ')) ↔
      (θ : Real.Angle) = (θ' : Real.Angle) := by
  rw [exp_phase_eq_iff, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨-m, by push_cast; ring⟩
  · rintro ⟨m, hm⟩
    exact ⟨-m, by push_cast; linarith⟩

/-- **Dropping `ASSUMP-05`: explicit witness.** `k ↦ 2 ^ k` is multiplicative. -/
theorem two_zpow_multiplicative : SectorMultiplicative (fun k : ℤ => (2 : ℂ) ^ k) :=
  (sectorMultiplicative_iff _).mpr (Or.inr ⟨2, two_ne_zero, fun _ => rfl⟩)

/-- `k ↦ 2 ^ k` has `‖f 0‖ = 1` but `‖f 1‖ = 2`: unit modulus at `k₀ = 0`
alone does not suffice, and the weight is not of the printed form with real
`θ`. -/
theorem two_zpow_not_real_phase :
    ‖(2 : ℂ) ^ (0 : ℤ)‖ = 1 ∧ ‖(2 : ℂ) ^ (1 : ℤ)‖ = 2 ∧
      ¬ ∃ θ : ℝ, ∀ k : ℤ, (2 : ℂ) ^ k = Complex.exp (Complex.I * k * θ) := by
  refine ⟨by simp, by simp, ?_⟩
  intro h
  obtain ⟨-, hunit⟩ := (multiplicative_unit_iff_exists_real_angle _).mpr h
  have := hunit 1
  norm_num at this

/-- Non-unit-modulus witnesses in general: for `r > 0`, `r ≠ 1` and real
`φ`, the weight `k ↦ (r e^{iφ}) ^ k` is multiplicative with
`‖f k‖ = r ^ k`, and is not unit-modulus. -/
theorem scaled_phase_multiplicative (r φ : ℝ) (hr : 0 < r) (hr1 : r ≠ 1) :
    SectorMultiplicative (fun k : ℤ => ((r : ℂ) * Complex.exp (φ * Complex.I)) ^ k) ∧
      (∀ k : ℤ, ‖((r : ℂ) * Complex.exp (φ * Complex.I)) ^ k‖ = r ^ k) ∧
      ¬ ∀ k : ℤ, ‖((r : ℂ) * Complex.exp (φ * Complex.I)) ^ k‖ = 1 := by
  have hc : (r : ℂ) * Complex.exp (φ * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hnorm : ∀ k : ℤ, ‖((r : ℂ) * Complex.exp (φ * Complex.I)) ^ k‖ = r ^ k := by
    intro k
    rw [norm_zpow, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_of_nonneg hr.le]
  refine ⟨(sectorMultiplicative_iff _).mpr (Or.inr ⟨_, hc, fun _ => rfl⟩), hnorm, ?_⟩
  intro h
  have := h 1
  rw [hnorm, zpow_one] at this
  exact hr1 this

def t001_36_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-10"
  leanDecl :=
    "LeanHEP.Topics.StrongCP.SectorWeights.multiplicative_unit_iff_exists_real_angle"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 609
    lineEnd := 612
    latexLabel := some "eq:ftheta"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-05"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.SectorWeights
