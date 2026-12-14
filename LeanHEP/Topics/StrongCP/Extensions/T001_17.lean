/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Claims.RotorAndChiralEFT
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Exact Vacuum Structure & `η'` Hessian of the Two-Flavour Chiral Potential (`T001-17`)

Resolves the extension target of `ANOM-001-03` for the two-flavour chiral potential
`chiralCondensatePotential` (`Ai:2025quf#EQ-03`, `clearingcomment.tex:L200-L202`)
```
V(φ_u, φ_d) = -f_π² B₀ [m_u cos(θ̄/2 + φ_u) + m_d cos(θ̄/2 + φ_d)] - 2 |λ| f_π⁴ cos(ξ - φ_u - φ_d).
```
Throughout we use the shifted phases `u = θ̄/2 + φ_u`, `v = θ̄/2 + φ_d`, `s = ξ + θ̄` and the
couplings `a = f_π² B₀ m_u`, `b = f_π² B₀ m_d`, `c = 2 |λ| f_π⁴`, in which
`V = -(a cos u + b cos v) - c cos(s - u - v)` (`chiralCondensatePotential_eq_reduced`).

**Main Results (`0 sorryAx`, no large-`|λ|` approximation anywhere):**
1. **Exact uniqueness at `ξ = -θ̄` (`s = 0`).** For `a, b, c ≥ 0` the minimum is
   `-(a + b + c)`. It occurs exactly when `a (1 - cos u) = b (1 - cos v) =
   c (1 - cos (u + v)) = 0`. The minimizer is unique modulo `2π` **iff at least two
   coefficients are positive**. With `c > 0`, a single positive mass term suffices for
   uniqueness. If only `c` is positive the condition is `cos(u + v) = 1`.
   If `f_π = 0` the potential vanishes identically.
2. **Dashen point `m_u = m_d = m`, `ξ + θ̄ = π`.** Assume `f_π ≠ 0`, `B₀, m > 0` and `|λ| ≥ 0`.
   - The identity `2cV + 2c² + a² = (c (cos u + cos v) - a)² + c² (sin u - sin v)²`
     expresses the shifted potential as a sum of squares.
   - If `B₀ m < 4|λ| f_π²`, set `r = B₀ m / (4|λ| f_π²)`. The minimum is
     `-2|λ| f_π⁴ - B₀² m² / (4|λ|)`, attained
     **exactly** at the two points `φ_u = φ_d = -θ̄/2 ± arccos r (mod 2π)`. These are distinct
     modulo `2π`, and both are CP-violating (`sin(θ̄/2 + φ_u) ≠ 0`, `sin(θ̄ + φ_u + φ_d) ≠ 0`).
   - If `4|λ| f_π² ≤ B₀ m`, including equality and `|λ| = 0`, the unique minimum modulo
     `2π` is aligned (`cos u = cos v = 1`) with value `2|λ| f_π⁴ - 2 f_π² B₀ m`.
3. **Canonical Hessian & `m_{η'}²` (`Ai:2025quf#CLAIM-02`):**
   - The second derivative of `V` at `τ = 0` along `τ ↦ (φ_u + τ x, φ_d + τ y)` is the quadratic
     form `(f_π² / 2) ⟨(x, y), M² (x, y)⟩` of the canonical mass matrix
     `M² = [[2B₀m_u cos u + K, K], [K, 2B₀m_d cos v + K]]`, `K = 4|λ| f_π² cos(ξ - φ_u - φ_d)`.
   - For `f_π ≠ 0`, the curvature along the canonical `Φ₊ = (f_π/2)(φ_u + φ_d)` direction is
     `C₊ = d²V/dΦ₊² = 8|λ| f_π² cos(ξ - φ_u - φ_d) + B₀ (m_u cos u + m_d cos v)` (`etaPrimeMassSq`).
     It scales as a **mass squared** (`etaPrimeMassSq_scaling`). The leading term on
     `clearingcomment.tex:L218` therefore has the dimensions of `m_{η'}²`.
   - Write `S = B₀(m_u cos u + m_d cos v)` and `D = B₀(m_u cos u - m_d cos v)`.
     The eigenvalues are `μ_± = S + K ± √(D² + K²)`. The common direction is an
     eigenvector iff `D = 0`. Its curvature `S + 2K` then equals `μ_+` for `K ≥ 0`
     and `μ_-` for `K < 0`. **Correction to the T001-17 summary (F001-17).** The gap is
     `√(D² + K²) - K`. For nonzero `K`, the bound `0 ≤ μ_+ - C₊ ≤ D² / (2K)` holds
     iff `K > 0`. At `K = 0` the gap is `|D|` and the quotient is undefined.
4. **Dashen-point discontinuity of the large-`|λ|` formula (`Ai:2025quf#EQ-06`):** for
   `m_u, m_d > 0` the radicand of `sin s / √(1/m_u² + 1/m_d² + 2 cos s/(m_u m_d))` is
   `(1/m_u - 1/m_d)² + 2 (1 + cos s)/(m_u m_d) ≥ 0` and vanishes iff `m_u = m_d ∧ cos s = -1`. On
   the line `m_u = m_d = m` the formula tends to `+m` as `s → π⁻` and to `-m` as `s → π⁺`, so it
   admits **no** limit at `s = π` (non-removable `0/0`). The two one-sided values `±m` are exactly
   the `|λ| → ∞` limits of `m sin(θ̄/2 + φ_u) = ±m √(1 - r²)` on the two degenerate canted vacua of
   item 2. Note that the source states `EQ-06` only for `ξ + θ̄` in the first quadrant
   (`Ai:2025quf#LIMIT-01`); the Dashen point lies outside that stated range, and these results
   show the formula cannot be continued to it.
-/

namespace LeanHEP.Topics.StrongCP.ChiralVacuumClassification

open Real Filter Topology
open LeanHEP.Topics.StrongCP

noncomputable section

/-! ### Part 0: Reduced potential in shifted phases -/

/-- Reduced potential `W(u, v) = -(a cos u + b cos v) - c cos(s - u - v)`. -/
def reducedPotential (a b c s u v : ℝ) : ℝ :=
  -(a * cos u + b * cos v) - c * cos (s - u - v)

/-- `V(φ_u, φ_d)` in the shifted phases `u = θ̄/2 + φ_u`, `v = θ̄/2 + φ_d`, `s = ξ + θ̄`. -/
lemma chiralCondensatePotential_eq_reduced (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) :
    chiralCondensatePotential f_pi B0 m_u m_d lam θbar ξ φ_u φ_d =
      reducedPotential (f_pi ^ 2 * B0 * m_u) (f_pi ^ 2 * B0 * m_d) (2 * lam * f_pi ^ 4)
        (ξ + θbar) (θbar / 2 + φ_u) (θbar / 2 + φ_d) := by
  unfold chiralCondensatePotential reducedPotential
  have h : ξ + θbar - (θbar / 2 + φ_u) - (θbar / 2 + φ_d) = ξ - φ_u - φ_d := by ring
  rw [h]
  ring

/-- `(u, v)` is a global minimizer of `W(·, ·)`. -/
def IsGlobalMinimizer (W : ℝ → ℝ → ℝ) (u v : ℝ) : Prop :=
  ∀ u' v' : ℝ, W u v ≤ W u' v'

/-- Global minimizers of `V(φ_u, φ_d)` correspond to global minimizers of the reduced potential
under the shift `(φ_u, φ_d) ↦ (θ̄/2 + φ_u, θ̄/2 + φ_d)`. -/
lemma isGlobalMinimizer_chiral_iff (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) :
    IsGlobalMinimizer (chiralCondensatePotential f_pi B0 m_u m_d lam θbar ξ) φ_u φ_d ↔
      IsGlobalMinimizer
        (reducedPotential (f_pi ^ 2 * B0 * m_u) (f_pi ^ 2 * B0 * m_d) (2 * lam * f_pi ^ 4)
          (ξ + θbar)) (θbar / 2 + φ_u) (θbar / 2 + φ_d) := by
  unfold IsGlobalMinimizer
  simp only [chiralCondensatePotential_eq_reduced]
  constructor
  · intro h u' v'
    have := h (u' - θbar / 2) (v' - θbar / 2)
    simpa using this
  · intro h ψ_u ψ_d
    exact h _ _

lemma sin_eq_zero_of_cos_eq_one {x : ℝ} (h : cos x = 1) : sin x = 0 := by
  have hx := sin_sq_add_cos_sq x
  rw [h] at hx
  have h2 : sin x ^ 2 = 0 := by linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2

/-! ### Part 1: Exact uniqueness classification at `ξ = -θ̄` (`s = 0`) -/

/-- At `s = 0`, `W + (a + b + c)` is the sum of the three non-negative cosine defects. -/
lemma reducedPotential_aligned_add (a b c u v : ℝ) :
    reducedPotential a b c 0 u v + (a + b + c) =
      a * (1 - cos u) + b * (1 - cos v) + c * (1 - cos (u + v)) := by
  unfold reducedPotential
  have h : (0 : ℝ) - u - v = -(u + v) := by ring
  rw [h, cos_neg]
  ring

/-- At `s = 0` the global minimum value of `W` is `-(a + b + c)` for non-negative couplings. -/
theorem reducedPotential_aligned_lower_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (u v : ℝ) : -(a + b + c) ≤ reducedPotential a b c 0 u v := by
  have h := reducedPotential_aligned_add a b c u v
  have h1 : 0 ≤ a * (1 - cos u) := mul_nonneg ha (sub_nonneg.mpr (cos_le_one u))
  have h2 : 0 ≤ b * (1 - cos v) := mul_nonneg hb (sub_nonneg.mpr (cos_le_one v))
  have h3 : 0 ≤ c * (1 - cos (u + v)) := mul_nonneg hc (sub_nonneg.mpr (cos_le_one _))
  linarith

/-- **Exact minimizer set at `s = 0`:** `(u, v)` is a global minimizer iff all three cosine defects
vanish (each weighted by its coupling). -/
theorem reducedPotential_aligned_isGlobalMinimizer_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (u v : ℝ) :
    IsGlobalMinimizer (reducedPotential a b c 0) u v ↔
      a * (1 - cos u) = 0 ∧ b * (1 - cos v) = 0 ∧ c * (1 - cos (u + v)) = 0 := by
  have hsum := reducedPotential_aligned_add a b c u v
  have h1 : 0 ≤ a * (1 - cos u) := mul_nonneg ha (sub_nonneg.mpr (cos_le_one u))
  have h2 : 0 ≤ b * (1 - cos v) := mul_nonneg hb (sub_nonneg.mpr (cos_le_one v))
  have h3 : 0 ≤ c * (1 - cos (u + v)) := mul_nonneg hc (sub_nonneg.mpr (cos_le_one _))
  constructor
  · intro h
    have h0 := h 0 0
    have hz := reducedPotential_aligned_add a b c 0 0
    simp only [cos_zero, sub_self, mul_zero, add_zero] at hz
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨e1, e2, e3⟩ u' v'
    have := reducedPotential_aligned_lower_bound ha hb hc u' v'
    linarith

/-- **Exact uniqueness classification at `s = 0`:** every global minimizer satisfies
`cos u = cos v = 1` (uniqueness modulo `2π`) **iff** at least two of `a, b, c` are positive. -/
theorem reducedPotential_aligned_unique_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (∀ u v : ℝ, IsGlobalMinimizer (reducedPotential a b c 0) u v → cos u = 1 ∧ cos v = 1) ↔
      (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c) := by
  constructor
  · intro huniq
    by_contra hcon
    push Not at hcon
    obtain ⟨hab, hac, hbc⟩ := hcon
    -- At least two couplings vanish; exhibit a minimizer with `cos u ≠ 1` or `cos v ≠ 1`.
    have hmin : ∀ u v : ℝ, a * (1 - cos u) = 0 → b * (1 - cos v) = 0 →
        c * (1 - cos (u + v)) = 0 → cos u = 1 ∧ cos v = 1 := fun u v e1 e2 e3 =>
      huniq u v ((reducedPotential_aligned_isGlobalMinimizer_iff ha hb hc u v).mpr ⟨e1, e2, e3⟩)
    rcases ha.eq_or_lt with ha0 | hapos
    · rcases hb.eq_or_lt with hb0 | hbpos
      · have := hmin π (-π) (by rw [← ha0]; ring) (by rw [← hb0]; ring)
          (by rw [add_neg_cancel, cos_zero]; ring)
        rw [cos_pi] at this
        norm_num at this
      · have hc0 : c = 0 := le_antisymm (hbc hbpos) hc
        have := hmin π 0 (by rw [← ha0]; ring) (by rw [cos_zero]; ring) (by rw [hc0]; ring)
        rw [cos_pi] at this
        norm_num at this
    · have hb0 : b = 0 := le_antisymm (hab hapos) hb
      have hc0 : c = 0 := le_antisymm (hac hapos) hc
      have := hmin 0 π (by rw [cos_zero]; ring) (by rw [hb0]; ring) (by rw [hc0]; ring)
      rw [cos_pi] at this
      norm_num at this
  · intro hpos u v hmin
    obtain ⟨e1, e2, e3⟩ := (reducedPotential_aligned_isGlobalMinimizer_iff ha hb hc u v).mp hmin
    have cu_of : 0 < a → cos u = 1 := fun h => by
      have := (mul_eq_zero.mp e1).resolve_left h.ne'
      linarith
    have cv_of : 0 < b → cos v = 1 := fun h => by
      have := (mul_eq_zero.mp e2).resolve_left h.ne'
      linarith
    have cuv_of : 0 < c → cos (u + v) = 1 := fun h => by
      have := (mul_eq_zero.mp e3).resolve_left h.ne'
      linarith
    rcases hpos with ⟨pa, pb⟩ | ⟨pa, pc⟩ | ⟨pb, pc⟩
    · exact ⟨cu_of pa, cv_of pb⟩
    · have hcu := cu_of pa
      have hsu := sin_eq_zero_of_cos_eq_one hcu
      have hcuv := cuv_of pc
      rw [cos_add, hcu, hsu] at hcuv
      exact ⟨hcu, by linarith⟩
    · have hcv := cv_of pb
      have hsv := sin_eq_zero_of_cos_eq_one hcv
      have hcuv := cuv_of pc
      rw [cos_add, hcv, hsv] at hcuv
      exact ⟨by linarith, hcv⟩

/-- **Physical form of the `ξ = -θ̄` classification:** with non-negative `B₀, m_u, m_d, |λ|`, every
global minimizer of `V` is `φ_u ≡ φ_d ≡ -θ̄/2 (mod 2π)` iff at least two of
`f_π² B₀ m_u`, `f_π² B₀ m_d`, `2|λ| f_π⁴` are strictly positive. -/
theorem chiral_aligned_xi_minimizer_unique_iff (f_pi B0 m_u m_d lam θbar : ℝ)
    (hB0 : 0 ≤ B0) (hmu : 0 ≤ m_u) (hmd : 0 ≤ m_d) (hlam : 0 ≤ lam) :
    (∀ φ_u φ_d : ℝ,
        IsGlobalMinimizer (chiralCondensatePotential f_pi B0 m_u m_d lam θbar (-θbar)) φ_u φ_d →
          cos (θbar / 2 + φ_u) = 1 ∧ cos (θbar / 2 + φ_d) = 1) ↔
      (0 < f_pi ^ 2 * B0 * m_u ∧ 0 < f_pi ^ 2 * B0 * m_d) ∨
        (0 < f_pi ^ 2 * B0 * m_u ∧ 0 < 2 * lam * f_pi ^ 4) ∨
        (0 < f_pi ^ 2 * B0 * m_d ∧ 0 < 2 * lam * f_pi ^ 4) := by
  have ha : 0 ≤ f_pi ^ 2 * B0 * m_u := by positivity
  have hb : 0 ≤ f_pi ^ 2 * B0 * m_d := by positivity
  have hc : 0 ≤ 2 * lam * f_pi ^ 4 := by positivity
  rw [← reducedPotential_aligned_unique_iff ha hb hc]
  have hs : -θbar + θbar = 0 := by ring
  constructor
  · intro h u v hmin
    have := h (u - θbar / 2) (v - θbar / 2)
      (by rw [isGlobalMinimizer_chiral_iff, hs]; simpa using hmin)
    simpa using this
  · intro h φ_u φ_d hmin
    rw [isGlobalMinimizer_chiral_iff, hs] at hmin
    exact h _ _ hmin

/-- Non-degenerate corollary: for `f_π ≠ 0`, `B₀ > 0` and `m_u, m_d > 0`, the aligned vacuum
`φ_u ≡ φ_d ≡ -θ̄/2 (mod 2π)` is the **unique** global minimum at `ξ = -θ̄` for every `|λ| ≥ 0`;
the same holds with one massless quark provided `|λ| > 0`. -/
theorem chiral_aligned_xi_unique_of_pos (f_pi B0 m_u m_d lam θbar : ℝ) (hf : f_pi ≠ 0)
    (hB0 : 0 < B0) (hmu : 0 ≤ m_u) (hmd : 0 ≤ m_d) (hlam : 0 ≤ lam)
    (hcase : (0 < m_u ∧ 0 < m_d) ∨ (0 < lam ∧ (0 < m_u ∨ 0 < m_d))) (φ_u φ_d : ℝ)
    (hmin : IsGlobalMinimizer (chiralCondensatePotential f_pi B0 m_u m_d lam θbar (-θbar))
      φ_u φ_d) :
    ∃ k l : ℤ, φ_u = -θbar / 2 + k * (2 * π) ∧ φ_d = -θbar / 2 + l * (2 * π) := by
  have hf2 : 0 < f_pi ^ 2 := by positivity
  have hf4 : 0 < f_pi ^ 4 := by positivity
  have hpos : (0 < f_pi ^ 2 * B0 * m_u ∧ 0 < f_pi ^ 2 * B0 * m_d) ∨
      (0 < f_pi ^ 2 * B0 * m_u ∧ 0 < 2 * lam * f_pi ^ 4) ∨
      (0 < f_pi ^ 2 * B0 * m_d ∧ 0 < 2 * lam * f_pi ^ 4) := by
    rcases hcase with ⟨pu, pd⟩ | ⟨pl, pu | pd⟩
    · exact Or.inl ⟨by positivity, by positivity⟩
    · exact Or.inr (Or.inl ⟨by positivity, by positivity⟩)
    · exact Or.inr (Or.inr ⟨by positivity, by positivity⟩)
  obtain ⟨hu, hv⟩ :=
    (chiral_aligned_xi_minimizer_unique_iff f_pi B0 m_u m_d lam θbar hB0.le hmu hmd hlam).mpr
      hpos φ_u φ_d hmin
  obtain ⟨k, hk⟩ := cos_eq_one_iff _ |>.mp hu
  obtain ⟨l, hl⟩ := cos_eq_one_iff _ |>.mp hv
  exact ⟨k, l, by linarith, by linarith⟩

/-! ### Part 2: Dashen point `m_u = m_d`, `ξ + θ̄ = π` -/

/-- **Exact sum-of-squares identity at the Dashen point** (`b = a`, `s = π`). -/
lemma reducedPotential_dashen_sos (a c u v : ℝ) :
    2 * c * reducedPotential a a c π u v + 2 * c ^ 2 + a ^ 2 =
      (c * (cos u + cos v) - a) ^ 2 + c ^ 2 * (sin u - sin v) ^ 2 := by
  unfold reducedPotential
  have h1 : π - u - v = π - (u + v) := by ring
  rw [h1, cos_pi_sub, cos_add]
  linear_combination (-c ^ 2) * sin_sq_add_cos_sq u + (-c ^ 2) * sin_sq_add_cos_sq v

/-- Lower bound `W ≥ -c - a² / (2c)` at the Dashen point, for `c > 0`. -/
theorem reducedPotential_dashen_lower_bound {a c : ℝ} (hc : 0 < c) (u v : ℝ) :
    -c - a ^ 2 / (2 * c) ≤ reducedPotential a a c π u v := by
  have h := reducedPotential_dashen_sos a c u v
  have hnn : 0 ≤ (c * (cos u + cos v) - a) ^ 2 + c ^ 2 * (sin u - sin v) ^ 2 := by positivity
  have he : -c - a ^ 2 / (2 * c) = (-2 * c ^ 2 - a ^ 2) / (2 * c) := by
    field_simp
  rw [he, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * c)]
  linarith

/-- **Exact minimizer characterization at the Dashen point** (`a > 0`, `c > 0`): `W` attains the
bound `-c - a²/(2c)` iff `cos u = cos v = a/(2c)` and `sin u = sin v`. -/
theorem reducedPotential_dashen_eq_bound_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (u v : ℝ) :
    reducedPotential a a c π u v = -c - a ^ 2 / (2 * c) ↔
      cos u = a / (2 * c) ∧ cos v = a / (2 * c) ∧ sin u = sin v := by
  have h := reducedPotential_dashen_sos a c u v
  have hval : 2 * c * (-c - a ^ 2 / (2 * c)) = -2 * c ^ 2 - a ^ 2 := by
    field_simp
  constructor
  · intro hW
    rw [hW, hval] at h
    have hA0 := sq_nonneg (c * (cos u + cos v) - a)
    have hB0 : 0 ≤ c ^ 2 * (sin u - sin v) ^ 2 := by positivity
    have hA : (c * (cos u + cos v) - a) ^ 2 = 0 := by linarith
    have hB : c ^ 2 * (sin u - sin v) ^ 2 = 0 := by linarith
    have hsum : c * (cos u + cos v) = a := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hA
      linarith
    have hsin : sin u = sin v := by
      have h2 : (sin u - sin v) ^ 2 = 0 := (mul_eq_zero.mp hB).resolve_left (by positivity)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      linarith
    have hsq : (cos u - cos v) * (cos u + cos v) = 0 := by
      have hu := sin_sq_add_cos_sq u
      have hv := sin_sq_add_cos_sq v
      rw [hsin] at hu
      linear_combination hu - hv
    have hpos : 0 < cos u + cos v := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hcc : cos u = cos v := by
      have := (mul_eq_zero.mp hsq).resolve_right hpos.ne'
      linarith
    have hcu : cos u = a / (2 * c) := by
      rw [eq_div_iff (by positivity), ← hsum, hcc]
      ring
    exact ⟨hcu, hcc ▸ hcu, hsin⟩
  · rintro ⟨hu, hv, hs⟩
    have hz : c * (cos u + cos v) - a = 0 := by
      rw [hu, hv]
      field_simp
      ring
    rw [hz, hs, sub_self] at h
    have h2 : 2 * c * reducedPotential a a c π u v = 2 * c * (-c - a ^ 2 / (2 * c)) := by
      rw [hval]
      linarith
    exact mul_left_cancel₀ (by positivity) h2

/-- For `0 < a ≤ 2c`, the ratio lies in `(0, 1]`. At equality the two branches coincide. -/
lemma canting_ratio_mem {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a ≤ 2 * c) :
    0 < a / (2 * c) ∧ a / (2 * c) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr hac⟩

/-- **Global minimizers at the Dashen point for `0 < a ≤ 2c`:** exactly the points with
`cos u = cos v = a/(2c)` and `sin u = sin v`; the minimum value is `-c - a²/(2c)`. -/
theorem reducedPotential_dashen_isGlobalMinimizer_iff {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a ≤ 2 * c) (u v : ℝ) :
    IsGlobalMinimizer (reducedPotential a a c π) u v ↔
      cos u = a / (2 * c) ∧ cos v = a / (2 * c) ∧ sin u = sin v := by
  obtain ⟨hr0, hr1⟩ := canting_ratio_mem ha hc hac
  have hα : cos (arccos (a / (2 * c))) = a / (2 * c) := cos_arccos (by linarith) hr1
  have hWα := (reducedPotential_dashen_eq_bound_iff ha hc (arccos (a / (2 * c)))
    (arccos (a / (2 * c)))).mpr ⟨hα, hα, rfl⟩
  rw [← reducedPotential_dashen_eq_bound_iff ha hc u v]
  constructor
  · intro hmin
    have h1 := hmin (arccos (a / (2 * c))) (arccos (a / (2 * c)))
    have h2 := reducedPotential_dashen_lower_bound (a := a) hc u v
    linarith
  · intro hW u' v'
    rw [hW]
    exact reducedPotential_dashen_lower_bound hc u' v'

/-- From `cos u = cos α` and `sin u = ± sin α`, recover `u ≡ ± α (mod 2π)`. -/
lemma eq_add_int_mul_two_pi_of_cos_sin {u α : ℝ} (hc : cos u = cos α) (hs : sin u = sin α) :
    ∃ k : ℤ, u = α + k * (2 * π) := by
  have h1 : cos (u - α) = 1 := by
    rw [cos_sub, hc, hs]
    linear_combination sin_sq_add_cos_sq α
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp h1
  exact ⟨k, by linarith⟩

lemma eq_neg_add_int_mul_two_pi_of_cos_sin {u α : ℝ} (hc : cos u = cos α)
    (hs : sin u = -sin α) : ∃ k : ℤ, u = -α + k * (2 * π) := by
  have h1 : cos (u + α) = 1 := by
    rw [cos_add, hc, hs]
    linear_combination sin_sq_add_cos_sq α
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp h1
  exact ⟨k, by linarith⟩

/-- **Canted regime `0 < a < 2c`: exactly two degenerate vacua.** With `α = arccos (a/(2c))`,
the global minimizers are exactly `(u, v) ≡ (α, α)` or `(u, v) ≡ (-α, -α)` modulo `2π`. -/
theorem reducedPotential_dashen_canted_minimizers {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a < 2 * c) (u v : ℝ) :
    IsGlobalMinimizer (reducedPotential a a c π) u v ↔
      ∃ k l : ℤ,
        (u = arccos (a / (2 * c)) + k * (2 * π) ∧ v = arccos (a / (2 * c)) + l * (2 * π)) ∨
        (u = -arccos (a / (2 * c)) + k * (2 * π) ∧ v = -arccos (a / (2 * c)) + l * (2 * π)) := by
  obtain ⟨hr0, hr1⟩ := canting_ratio_mem ha hc hac.le
  have hr1' : a / (2 * c) < 1 := (div_lt_one (by positivity)).mpr hac
  set r := a / (2 * c) with hr
  set α := arccos r with hαdef
  have hcα : cos α = r := cos_arccos (by linarith) hr1
  have hsα : 0 < sin α := by
    rw [hαdef, sin_arccos]
    apply sqrt_pos.mpr
    nlinarith
  rw [reducedPotential_dashen_isGlobalMinimizer_iff ha hc hac.le]
  constructor
  · rintro ⟨hu, hv, hs⟩
    have hsq : (sin u - sin α) * (sin u + sin α) = 0 := by
      have h1 := sin_sq_add_cos_sq u
      have h2 := sin_sq_add_cos_sq α
      rw [hu] at h1
      rw [hcα] at h2
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hsq with h | h
    · have hsu : sin u = sin α := by linarith
      obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_cos_sin (hu.trans hcα.symm) hsu
      obtain ⟨l, hl⟩ := eq_add_int_mul_two_pi_of_cos_sin (hv.trans hcα.symm) (hs.symm.trans hsu)
      exact ⟨k, l, Or.inl ⟨hk, hl⟩⟩
    · have hsu : sin u = -sin α := by linarith
      obtain ⟨k, hk⟩ := eq_neg_add_int_mul_two_pi_of_cos_sin (hu.trans hcα.symm) hsu
      obtain ⟨l, hl⟩ := eq_neg_add_int_mul_two_pi_of_cos_sin (hv.trans hcα.symm) (hs.symm.trans hsu)
      exact ⟨k, l, Or.inr ⟨hk, hl⟩⟩
  · rintro ⟨k, l, ⟨hk, hl⟩ | ⟨hk, hl⟩⟩
    · subst hk hl
      exact ⟨by rw [cos_add_int_mul_two_pi, hcα], by rw [cos_add_int_mul_two_pi, hcα],
        by rw [sin_add_int_mul_two_pi, sin_add_int_mul_two_pi]⟩
    · subst hk hl
      exact ⟨by rw [cos_add_int_mul_two_pi, cos_neg, hcα],
        by rw [cos_add_int_mul_two_pi, cos_neg, hcα],
        by rw [sin_add_int_mul_two_pi, sin_add_int_mul_two_pi]⟩

/-- **The two canted vacua are distinct and CP-violating.** For `0 < a < 2c`, every global
minimizer has `sin u ≠ 0` and `sin (u + v) ≠ 0`, and `(α, α) ≢ (-α, -α) (mod 2π)`. -/
theorem reducedPotential_dashen_canted_cp_odd {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hac : a < 2 * c) :
    (∀ u v : ℝ, IsGlobalMinimizer (reducedPotential a a c π) u v →
        sin u ≠ 0 ∧ sin (u + v) ≠ 0) ∧
      ¬ ∃ k : ℤ, arccos (a / (2 * c)) = -arccos (a / (2 * c)) + k * (2 * π) := by
  obtain ⟨hr0, hr1⟩ := canting_ratio_mem ha hc hac.le
  have hr1' : a / (2 * c) < 1 := (div_lt_one (by positivity)).mpr hac
  have hsα : 0 < sin (arccos (a / (2 * c))) := by
    rw [sin_arccos]
    apply sqrt_pos.mpr
    nlinarith
  refine ⟨fun u v hmin => ?_, ?_⟩
  · obtain ⟨hu, hv, hs⟩ := (reducedPotential_dashen_isGlobalMinimizer_iff ha hc hac.le u v).mp hmin
    have hsu : sin u ≠ 0 := by
      intro h0
      have := sin_sq_add_cos_sq u
      rw [h0, hu] at this
      nlinarith
    refine ⟨hsu, ?_⟩
    rw [sin_add, ← hs, hu, hv]
    have : sin u * (a / (2 * c)) + a / (2 * c) * sin u = 2 * (a / (2 * c)) * sin u := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hr0.ne') hsu
  · rintro ⟨k, hk⟩
    have := congrArg sin hk
    rw [sin_add_int_mul_two_pi, sin_neg] at this
    linarith

/-- Exact identity behind the **aligned regime** at the Dashen point (valid for all `a, c`):
`2 (W - (c - 2a)) = (X - 2)(c X + 2c - 2a) + c (sin u - sin v)²`, `X = cos u + cos v`. -/
lemma reducedPotential_dashen_aligned_identity (a c u v : ℝ) :
    2 * (reducedPotential a a c π u v - (c - 2 * a)) =
      (cos u + cos v - 2) * (c * (cos u + cos v) + 2 * c - 2 * a) + c * (sin u - sin v) ^ 2 := by
  unfold reducedPotential
  have h1 : π - u - v = π - (u + v) := by ring
  rw [h1, cos_pi_sub, cos_add]
  linear_combination (-c) * sin_sq_add_cos_sq u + (-c) * sin_sq_add_cos_sq v

/-- **Aligned regime `2c ≤ a` at the Dashen point:** the minimum value is `c - 2a`, attained
exactly at `cos u = cos v = 1` (unique modulo `2π`, CP-conserving). -/
theorem reducedPotential_dashen_aligned {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hac : 2 * c ≤ a)
    (u v : ℝ) :
    c - 2 * a ≤ reducedPotential a a c π u v ∧
      (reducedPotential a a c π u v = c - 2 * a ↔ cos u = 1 ∧ cos v = 1) := by
  have hid := reducedPotential_dashen_aligned_identity a c u v
  have hcu := cos_le_one u
  have hcv := cos_le_one v
  have hX : cos u + cos v - 2 ≤ 0 := by linarith
  have hY : c * (cos u + cos v) + 2 * c - 2 * a ≤ 0 := by nlinarith
  have hP : 0 ≤ (cos u + cos v - 2) * (c * (cos u + cos v) + 2 * c - 2 * a) :=
    mul_nonneg_of_nonpos_of_nonpos hX hY
  have hS : 0 ≤ c * (sin u - sin v) ^ 2 := by positivity
  refine ⟨by linarith, ⟨fun hW => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · have hP0 : (cos u + cos v - 2) * (c * (cos u + cos v) + 2 * c - 2 * a) = 0 := by
      rw [hW, sub_self, mul_zero] at hid
      linarith
    have hX2 : cos u + cos v = 2 := by
      rcases mul_eq_zero.mp hP0 with h | h
      · linarith
      · rcases hc.eq_or_lt with hc0 | hcpos
        · rw [← hc0] at h
          linarith
        · have : c * (cos u + cos v) = c * 2 := by nlinarith
          exact mul_left_cancel₀ hcpos.ne' this
    exact ⟨by linarith, by linarith⟩
  · have hsu := sin_eq_zero_of_cos_eq_one h1
    have hsv := sin_eq_zero_of_cos_eq_one h2
    rw [h1, h2, hsu, hsv] at hid
    linarith

/-! #### Physical form of the Dashen-point results -/

/-- Use the canting ratio for `|λ| > 0` and `f_π ≠ 0`. At zero coupling use the undivided inequality. -/
def dashenCantingRatio (f_pi B0 m lam : ℝ) : ℝ :=
  B0 * m / (4 * lam * f_pi ^ 2)

lemma dashenCantingRatio_eq (f_pi B0 m lam : ℝ) (hf : f_pi ≠ 0) (hlam : lam ≠ 0) :
    f_pi ^ 2 * B0 * m / (2 * (2 * lam * f_pi ^ 4)) = dashenCantingRatio f_pi B0 m lam := by
  unfold dashenCantingRatio
  field_simp
  ring

lemma chiral_dashen_eq_reduced (f_pi B0 m lam θbar φ_u φ_d : ℝ) :
    chiralCondensatePotential f_pi B0 m m lam θbar (π - θbar) φ_u φ_d =
      reducedPotential (f_pi ^ 2 * B0 * m) (f_pi ^ 2 * B0 * m) (2 * lam * f_pi ^ 4) π
        (θbar / 2 + φ_u) (θbar / 2 + φ_d) := by
  rw [chiralCondensatePotential_eq_reduced, sub_add_cancel]

/-- **Dashen-point canted vacua (physical form).** For `f_π ≠ 0`, `B₀, m, |λ| > 0`,
`m_u = m_d = m`, `ξ + θ̄ = π` and `B₀ m < 4 |λ| f_π²` (i.e. `r < 1`):
1. `V ≥ -2 |λ| f_π⁴ - B₀² m² / (4 |λ|)` everywhere;
2. the global minimizers are **exactly** `φ_u = φ_d = -θ̄/2 ± arccos r (mod 2π)`;
3. at every global minimizer `sin(θ̄/2 + φ_u) ≠ 0` and the CP-odd phase sum satisfies
   `sin(θ̄ + φ_u + φ_d) ≠ 0`;
4. the canting angle satisfies `0 < arccos r < π/2`, so the two vacua are distinct mod `2π`. -/
theorem chiral_dashen_canted_vacua (f_pi B0 m lam θbar : ℝ) (hf : f_pi ≠ 0) (hB0 : 0 < B0)
    (hm : 0 < m) (hlam : 0 < lam) (hcant : B0 * m < 4 * lam * f_pi ^ 2) :
    (∀ φ_u φ_d : ℝ, -2 * lam * f_pi ^ 4 - B0 ^ 2 * m ^ 2 / (4 * lam) ≤
        chiralCondensatePotential f_pi B0 m m lam θbar (π - θbar) φ_u φ_d) ∧
      (∀ φ_u φ_d : ℝ,
        IsGlobalMinimizer (chiralCondensatePotential f_pi B0 m m lam θbar (π - θbar)) φ_u φ_d ↔
          ∃ k l : ℤ,
            (φ_u = -θbar / 2 + arccos (dashenCantingRatio f_pi B0 m lam) + k * (2 * π) ∧
              φ_d = -θbar / 2 + arccos (dashenCantingRatio f_pi B0 m lam) + l * (2 * π)) ∨
            (φ_u = -θbar / 2 - arccos (dashenCantingRatio f_pi B0 m lam) + k * (2 * π) ∧
              φ_d = -θbar / 2 - arccos (dashenCantingRatio f_pi B0 m lam) + l * (2 * π))) ∧
      (∀ φ_u φ_d : ℝ,
        IsGlobalMinimizer (chiralCondensatePotential f_pi B0 m m lam θbar (π - θbar)) φ_u φ_d →
          sin (θbar / 2 + φ_u) ≠ 0 ∧ sin (θbar + φ_u + φ_d) ≠ 0) ∧
      0 < arccos (dashenCantingRatio f_pi B0 m lam) ∧
        arccos (dashenCantingRatio f_pi B0 m lam) < π / 2 := by
  have hf2 : 0 < f_pi ^ 2 := by positivity
  set a := f_pi ^ 2 * B0 * m with ha_def
  set c := 2 * lam * f_pi ^ 4 with hc_def
  have ha : 0 < a := by positivity
  have hc : 0 < c := by positivity
  have hac : a < 2 * c := by
    have : a = f_pi ^ 2 * (B0 * m) := by ring
    have h2 : 2 * c = f_pi ^ 2 * (4 * lam * f_pi ^ 2) := by ring
    rw [this, h2]
    exact mul_lt_mul_of_pos_left hcant hf2
  have hr : a / (2 * c) = dashenCantingRatio f_pi B0 m lam :=
    dashenCantingRatio_eq f_pi B0 m lam hf hlam.ne'
  have hr0 : 0 < dashenCantingRatio f_pi B0 m lam := by rw [← hr]; positivity
  have hr1 : dashenCantingRatio f_pi B0 m lam < 1 := by
    rw [← hr]; exact (div_lt_one (by positivity)).mpr hac
  refine ⟨fun φ_u φ_d => ?_, fun φ_u φ_d => ?_, fun φ_u φ_d hmin => ?_,
    arccos_pos.mpr hr1, arccos_lt_pi_div_two.mpr hr0⟩
  · rw [chiral_dashen_eq_reduced]
    have hval : -c - a ^ 2 / (2 * c) = -2 * lam * f_pi ^ 4 - B0 ^ 2 * m ^ 2 / (4 * lam) := by
      rw [ha_def, hc_def]
      field_simp
      ring
    rw [← hval]
    exact reducedPotential_dashen_lower_bound hc _ _
  · rw [isGlobalMinimizer_chiral_iff, sub_add_cancel,
      reducedPotential_dashen_canted_minimizers ha hc hac, hr]
    constructor
    · rintro ⟨k, l, ⟨hk, hl⟩ | ⟨hk, hl⟩⟩
      · exact ⟨k, l, Or.inl ⟨by linarith, by linarith⟩⟩
      · exact ⟨k, l, Or.inr ⟨by linarith, by linarith⟩⟩
    · rintro ⟨k, l, ⟨hk, hl⟩ | ⟨hk, hl⟩⟩
      · exact ⟨k, l, Or.inl ⟨by linarith, by linarith⟩⟩
      · exact ⟨k, l, Or.inr ⟨by linarith, by linarith⟩⟩
  · rw [isGlobalMinimizer_chiral_iff, sub_add_cancel] at hmin
    obtain ⟨h1, h2⟩ := (reducedPotential_dashen_canted_cp_odd ha hc hac).1 _ _ hmin
    refine ⟨h1, ?_⟩
    have : θbar + φ_u + φ_d = θbar / 2 + φ_u + (θbar / 2 + φ_d) := by ring
    rw [this]
    exact h2

/-- **Dashen-point aligned regime (physical form).** For `f_π ≠ 0`, `B₀, m > 0`, `|λ| ≥ 0`,
`m_u = m_d = m`, `ξ + θ̄ = π` and `4 |λ| f_π² ≤ B₀ m`, including `|λ| = 0`, we have `V ≥ 2|λ| f_π⁴ - 2 f_π² B₀ m`
with equality iff `φ_u ≡ φ_d ≡ -θ̄/2 (mod 2π)`. -/
theorem chiral_dashen_aligned_vacuum (f_pi B0 m lam θbar : ℝ) (hf : f_pi ≠ 0) (hB0 : 0 < B0)
    (hm : 0 < m) (hlam : 0 ≤ lam) (hal : 4 * lam * f_pi ^ 2 ≤ B0 * m) (φ_u φ_d : ℝ) :
    2 * lam * f_pi ^ 4 - 2 * (f_pi ^ 2 * B0 * m) ≤
        chiralCondensatePotential f_pi B0 m m lam θbar (π - θbar) φ_u φ_d ∧
      (chiralCondensatePotential f_pi B0 m m lam θbar (π - θbar) φ_u φ_d =
          2 * lam * f_pi ^ 4 - 2 * (f_pi ^ 2 * B0 * m) ↔
        ∃ k l : ℤ, φ_u = -θbar / 2 + k * (2 * π) ∧ φ_d = -θbar / 2 + l * (2 * π)) := by
  have hf2 : 0 < f_pi ^ 2 := by positivity
  have ha : 0 < f_pi ^ 2 * B0 * m := by positivity
  have hc : 0 ≤ 2 * lam * f_pi ^ 4 := by positivity
  have hac : 2 * (2 * lam * f_pi ^ 4) ≤ f_pi ^ 2 * B0 * m := by
    have h1 : 2 * (2 * lam * f_pi ^ 4) = f_pi ^ 2 * (4 * lam * f_pi ^ 2) := by ring
    have h2 : f_pi ^ 2 * B0 * m = f_pi ^ 2 * (B0 * m) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hal hf2.le
  obtain ⟨hlow, hiff⟩ := reducedPotential_dashen_aligned ha hc hac (θbar / 2 + φ_u) (θbar / 2 + φ_d)
  rw [chiral_dashen_eq_reduced]
  refine ⟨hlow, hiff.trans ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨k, l, hk, hl⟩ => ?_⟩⟩
  · obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp h1
    obtain ⟨l, hl⟩ := (cos_eq_one_iff _).mp h2
    exact ⟨k, l, by linarith, by linarith⟩
  · refine ⟨(cos_eq_one_iff _).mpr ⟨k, by linarith⟩, (cos_eq_one_iff _).mpr ⟨l, by linarith⟩⟩

/-- At an equal-mass Dashen minimum of the exact potential (`Ai:2025quf#EQ-03`,
`clearingcomment.tex:L200-L202`), a nonzero shifted sine characterizes the two canted
branches. The undivided test includes the transition and zero coupling. -/
theorem chiral_dashen_sin_ne_zero_iff (f_pi B0 m lam θbar φ_u φ_d : ℝ)
    (hf : f_pi ≠ 0) (hB0 : 0 < B0) (hm : 0 < m) (hlam : 0 ≤ lam)
    (hmin : IsGlobalMinimizer (chiralCondensatePotential f_pi B0 m m lam θbar (π - θbar))
      φ_u φ_d) :
    sin (θbar / 2 + φ_u) ≠ 0 ↔ B0 * m < 4 * lam * f_pi ^ 2 := by
  rcases lt_or_ge (B0 * m) (4 * lam * f_pi ^ 2) with hc | ha
  · have hl : 0 < lam := lt_of_le_of_ne hlam (by
      rintro rfl
      simp at hc
      exact (mul_pos hB0 hm).asymm hc)
    have h := chiral_dashen_canted_vacua f_pi B0 m lam θbar hf hB0 hm hl hc
    exact iff_of_true (h.2.2.1 φ_u φ_d hmin).1 hc
  · have bound := chiral_dashen_aligned_vacuum f_pi B0 m lam θbar hf hB0 hm hlam ha
    have hat := (bound (-θbar / 2) (-θbar / 2)).2.mpr ⟨0, 0, by simp, by simp⟩
    have heq := le_antisymm ((hmin _ _).trans hat.le) (bound φ_u φ_d).1
    obtain ⟨k, _, hu, _⟩ := (bound φ_u φ_d).2.mp heq
    have hs : sin (θbar / 2 + φ_u) = 0 := by
      rw [hu, ← add_assoc, sin_add_int_mul_two_pi, show θbar / 2 + -θbar / 2 = 0 by ring, sin_zero]
    exact iff_of_false (not_not.mpr hs) (not_lt.mpr ha)

/-! ### Part 3: Canonical Hessian and `m_{η'}²` (`Ai:2025quf#CLAIM-02`) -/

/-- First derivative of `τ ↦ V(φ_u + τ x, φ_d + τ y)`. -/
def lineSlope (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d x y τ : ℝ) : ℝ :=
  f_pi ^ 2 * B0 *
      (m_u * x * sin (θbar / 2 + (φ_u + τ * x)) + m_d * y * sin (θbar / 2 + (φ_d + τ * y))) -
    2 * lam * f_pi ^ 4 * (x + y) * sin (ξ - (φ_u + τ * x) - (φ_d + τ * y))

/-- Second derivative of `τ ↦ V(φ_u + τ x, φ_d + τ y)`. -/
def lineCurvature (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d x y τ : ℝ) : ℝ :=
  f_pi ^ 2 * B0 *
      (m_u * x ^ 2 * cos (θbar / 2 + (φ_u + τ * x)) +
        m_d * y ^ 2 * cos (θbar / 2 + (φ_d + τ * y))) +
    2 * lam * f_pi ^ 4 * (x + y) ^ 2 * cos (ξ - (φ_u + τ * x) - (φ_d + τ * y))

theorem hasDerivAt_potential_line (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d x y τ : ℝ) :
    HasDerivAt
      (fun τ => chiralCondensatePotential f_pi B0 m_u m_d lam θbar ξ (φ_u + τ * x) (φ_d + τ * y))
      (lineSlope f_pi B0 m_u m_d lam θbar ξ φ_u φ_d x y τ) τ := by
  have hu : HasDerivAt (fun τ : ℝ => θbar / 2 + (φ_u + τ * x)) x τ := by
    simpa using (((hasDerivAt_id τ).mul_const x).const_add φ_u).const_add (θbar / 2)
  have hv : HasDerivAt (fun τ : ℝ => θbar / 2 + (φ_d + τ * y)) y τ := by
    simpa using (((hasDerivAt_id τ).mul_const y).const_add φ_d).const_add (θbar / 2)
  have h1 : HasDerivAt (fun τ : ℝ => φ_u + τ * x) x τ := by
    simpa using ((hasDerivAt_id τ).mul_const x).const_add φ_u
  have h2 : HasDerivAt (fun τ : ℝ => φ_d + τ * y) y τ := by
    simpa using ((hasDerivAt_id τ).mul_const y).const_add φ_d
  have hw : HasDerivAt (fun τ : ℝ => ξ - (φ_u + τ * x) - (φ_d + τ * y)) (-(x + y)) τ := by
    rw [show -(x + y) = -x - y by ring]
    exact (h1.const_sub ξ).sub h2
  have H := (((hu.cos.const_mul m_u).add (hv.cos.const_mul m_d)).const_mul
    (-(f_pi ^ 2 * B0))).sub (hw.cos.const_mul (2 * lam * f_pi ^ 4))
  unfold chiralCondensatePotential lineSlope
  convert H using 1
  ring

theorem hasDerivAt_lineSlope (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d x y τ : ℝ) :
    HasDerivAt (fun τ => lineSlope f_pi B0 m_u m_d lam θbar ξ φ_u φ_d x y τ)
      (lineCurvature f_pi B0 m_u m_d lam θbar ξ φ_u φ_d x y τ) τ := by
  have hu : HasDerivAt (fun τ : ℝ => θbar / 2 + (φ_u + τ * x)) x τ := by
    simpa using (((hasDerivAt_id τ).mul_const x).const_add φ_u).const_add (θbar / 2)
  have hv : HasDerivAt (fun τ : ℝ => θbar / 2 + (φ_d + τ * y)) y τ := by
    simpa using (((hasDerivAt_id τ).mul_const y).const_add φ_d).const_add (θbar / 2)
  have h1 : HasDerivAt (fun τ : ℝ => φ_u + τ * x) x τ := by
    simpa using ((hasDerivAt_id τ).mul_const x).const_add φ_u
  have h2 : HasDerivAt (fun τ : ℝ => φ_d + τ * y) y τ := by
    simpa using ((hasDerivAt_id τ).mul_const y).const_add φ_d
  have hw : HasDerivAt (fun τ : ℝ => ξ - (φ_u + τ * x) - (φ_d + τ * y)) (-(x + y)) τ := by
    rw [show -(x + y) = -x - y by ring]
    exact (h1.const_sub ξ).sub h2
  have H := (((hu.sin.const_mul (m_u * x)).add (hv.sin.const_mul (m_d * y))).const_mul
    (f_pi ^ 2 * B0)).sub (hw.sin.const_mul (2 * lam * f_pi ^ 4 * (x + y)))
  unfold lineSlope lineCurvature
  convert H using 1
  ring

/-- For `f_π ≠ 0`, the canonical coordinates `χ_i = (f_π/√2) φ_i` give
the mass matrix `M² = (2/f_π²) ∂²V/∂φ_i∂φ_j`. -/
def canonicalMassMatrix (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * B0 * m_u * cos (θbar / 2 + φ_u) + 4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d),
      4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d);
    4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d),
      2 * B0 * m_d * cos (θbar / 2 + φ_d) + 4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d)]

/-- **Hessian = canonical mass matrix:** along every line `τ ↦ (φ_u + τ x, φ_d + τ y)` the second
derivative of `V` at `τ = 0` is `(f_π²/2) ⟨(x, y), M² (x, y)⟩`. -/
theorem lineCurvature_eq_massMatrix_form (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d x y : ℝ) :
    lineCurvature f_pi B0 m_u m_d lam θbar ξ φ_u φ_d x y 0 =
      f_pi ^ 2 / 2 *
        (![x, y] ⬝ᵥ (canonicalMassMatrix f_pi B0 m_u m_d lam θbar ξ φ_u φ_d).mulVec ![x, y]) := by
  simp [lineCurvature, canonicalMassMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- For `f_π ≠ 0`, the curvature `d²V/dΦ₊²` along `Φ₊ = (f_π/2)(φ_u + φ_d)`.
See `etaPrime_eigenvector_iff` for the condition under which this direction is a mass eigenstate. -/
def etaPrimeMassSq (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) : ℝ :=
  8 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d) +
    B0 * (m_u * cos (θbar / 2 + φ_u) + m_d * cos (θbar / 2 + φ_d))

/-- For `f_π ≠ 0`, the second derivative of `V` along the canonical `Φ₊` direction satisfies
`d²/dΦ² V(φ_u + Φ/f_π, φ_d + Φ/f_π) |_{Φ=0} = 8|λ| f_π² cos(ξ - φ_u - φ_d) + B₀(m_u cos u + m_d cos v)`.
-/
theorem etaPrime_second_derivative (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) (hf : f_pi ≠ 0) :
    deriv (deriv fun Φ : ℝ =>
        chiralCondensatePotential f_pi B0 m_u m_d lam θbar ξ (φ_u + Φ / f_pi) (φ_d + Φ / f_pi)) 0 =
      etaPrimeMassSq f_pi B0 m_u m_d lam θbar ξ φ_u φ_d := by
  have h1 : (deriv fun Φ : ℝ =>
      chiralCondensatePotential f_pi B0 m_u m_d lam θbar ξ (φ_u + Φ / f_pi) (φ_d + Φ / f_pi)) =
      fun Φ => lineSlope f_pi B0 m_u m_d lam θbar ξ φ_u φ_d f_pi⁻¹ f_pi⁻¹ Φ := by
    funext Φ
    have := hasDerivAt_potential_line f_pi B0 m_u m_d lam θbar ξ φ_u φ_d f_pi⁻¹ f_pi⁻¹ Φ
    simp only [← div_eq_mul_inv] at this
    exact this.deriv
  rw [h1, (hasDerivAt_lineSlope f_pi B0 m_u m_d lam θbar ξ φ_u φ_d f_pi⁻¹ f_pi⁻¹ 0).deriv]
  simp only [lineCurvature, etaPrimeMassSq, zero_mul, add_zero]
  field_simp
  ring

/-- The same quantity as the Rayleigh quotient of `M²` along the unit vector `(1, 1)/√2`. -/
theorem etaPrimeMassSq_eq_rayleigh (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) :
    etaPrimeMassSq f_pi B0 m_u m_d lam θbar ξ φ_u φ_d =
      (![1, 1] ⬝ᵥ (canonicalMassMatrix f_pi B0 m_u m_d lam θbar ξ φ_u φ_d).mulVec ![1, 1]) / 2 := by
  simp [etaPrimeMassSq, canonicalMassMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Under `(f_π, B₀, m_u, m_d) ↦ κ (f_π, B₀, m_u, m_d)` at fixed `|λ|` and phases,
`V` scales as `κ⁴`. The curvature `C₊` and the term `8|λ| f_π² cos(…)` in `CLAIM-02`
both scale as `κ²`, the scaling of mass squared. -/
theorem etaPrimeMassSq_scaling (κ f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) :
    chiralCondensatePotential (κ * f_pi) (κ * B0) (κ * m_u) (κ * m_d) lam θbar ξ φ_u φ_d =
        κ ^ 4 * chiralCondensatePotential f_pi B0 m_u m_d lam θbar ξ φ_u φ_d ∧
      etaPrimeMassSq (κ * f_pi) (κ * B0) (κ * m_u) (κ * m_d) lam θbar ξ φ_u φ_d =
        κ ^ 2 * etaPrimeMassSq f_pi B0 m_u m_d lam θbar ξ φ_u φ_d ∧
      8 * lam * (κ * f_pi) ^ 2 * cos (ξ - φ_u - φ_d) =
        κ ^ 2 * (8 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d)) := by
  refine ⟨by unfold chiralCondensatePotential; ring, by unfold etaPrimeMassSq; ring, by ring⟩

/-- The common direction `(1, 1)` is an eigenvector of `M²` with eigenvalue
`C₊` iff `B₀ (m_u cos u - m_d cos v) = 0`. -/
theorem etaPrime_eigenvector_iff (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) :
    (canonicalMassMatrix f_pi B0 m_u m_d lam θbar ξ φ_u φ_d).mulVec ![1, 1] =
        etaPrimeMassSq f_pi B0 m_u m_d lam θbar ξ φ_u φ_d • ![1, 1] ↔
      B0 * (m_u * cos (θbar / 2 + φ_u) - m_d * cos (θbar / 2 + φ_d)) = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp [canonicalMassMatrix, etaPrimeMassSq, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h0
    linarith
  · intro h
    ext i
    fin_cases i <;>
      simp [canonicalMassMatrix, etaPrimeMassSq, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith

/-- Upper eigenvalue `μ₊ = S + K + √(D² + K²)` of `M²`. -/
def heavyEigenvalue (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) : ℝ :=
  B0 * (m_u * cos (θbar / 2 + φ_u) + m_d * cos (θbar / 2 + φ_d)) +
      4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d) +
    √((B0 * (m_u * cos (θbar / 2 + φ_u) - m_d * cos (θbar / 2 + φ_d))) ^ 2 +
      (4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d)) ^ 2)

/-- Lower eigenvalue `μ₋ = S + K - √(D² + K²)` of `M²`. -/
def lightEigenvalue (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) : ℝ :=
  B0 * (m_u * cos (θbar / 2 + φ_u) + m_d * cos (θbar / 2 + φ_d)) +
      4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d) -
    √((B0 * (m_u * cos (θbar / 2 + φ_u) - m_d * cos (θbar / 2 + φ_d))) ^ 2 +
      (4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d)) ^ 2)

/-- `μ₊` and `μ₋` are the exact eigenvalues of `M²`: `det (M² - μ₊ I) = det (M² - μ₋ I) = 0`. -/
theorem canonicalMassMatrix_eigenvalues (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) :
    (canonicalMassMatrix f_pi B0 m_u m_d lam θbar ξ φ_u φ_d -
        heavyEigenvalue f_pi B0 m_u m_d lam θbar ξ φ_u φ_d • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
          0 ∧
      (canonicalMassMatrix f_pi B0 m_u m_d lam θbar ξ φ_u φ_d -
        lightEigenvalue f_pi B0 m_u m_d lam θbar ξ φ_u φ_d • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
          0 := by
  set D := B0 * (m_u * cos (θbar / 2 + φ_u) - m_d * cos (θbar / 2 + φ_d))
  set K := 4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d)
  have hsq : √(D ^ 2 + K ^ 2) ^ 2 = D ^ 2 + K ^ 2 := sq_sqrt (by positivity)
  constructor <;>
    simp [Matrix.det_fin_two, canonicalMassMatrix, heavyEigenvalue, lightEigenvalue] <;>
    linear_combination hsq

/-- The gap has a division-free expression for every sign of `K`. -/
lemma heavyEigenvalue_sub_etaPrimeMassSq (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) :
    let D := B0 * (m_u * cos (θbar / 2 + φ_u) - m_d * cos (θbar / 2 + φ_d))
    let K := 4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d)
    heavyEigenvalue f_pi B0 m_u m_d lam θbar ξ φ_u φ_d -
      etaPrimeMassSq f_pi B0 m_u m_d lam θbar ξ φ_u φ_d = √(D ^ 2 + K ^ 2) - K := by
  dsimp only [heavyEigenvalue, etaPrimeMassSq]
  ring

/-- For `K = 4|λ| f_π² cos(ξ - φ_u - φ_d) > 0`, the gap `√(D² + K²) - K` lies between
zero and `D² / (2K)`, where `D = B₀ (m_u cos u - m_d cos v)`. At `K = 0` the gap is `|D|`.
For `K < 0` the gap is strictly positive even when `D = 0`. -/
theorem heavyEigenvalue_sub_etaPrimeMassSq_bounds (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ)
    (hK : 0 < 4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d)) :
    0 ≤ heavyEigenvalue f_pi B0 m_u m_d lam θbar ξ φ_u φ_d -
          etaPrimeMassSq f_pi B0 m_u m_d lam θbar ξ φ_u φ_d ∧
      heavyEigenvalue f_pi B0 m_u m_d lam θbar ξ φ_u φ_d -
          etaPrimeMassSq f_pi B0 m_u m_d lam θbar ξ φ_u φ_d ≤
        (B0 * (m_u * cos (θbar / 2 + φ_u) - m_d * cos (θbar / 2 + φ_d))) ^ 2 /
          (2 * (4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d))) := by
  rw [heavyEigenvalue_sub_etaPrimeMassSq]
  set D := B0 * (m_u * cos (θbar / 2 + φ_u) - m_d * cos (θbar / 2 + φ_d))
  set K := 4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d)
  constructor
  · have : K ≤ √(D ^ 2 + K ^ 2) := (le_sqrt hK.le (by positivity)).mpr (by nlinarith)
    linarith
  · have hb : 0 ≤ K + D ^ 2 / (2 * K) := by positivity
    have : √(D ^ 2 + K ^ 2) ≤ K + D ^ 2 / (2 * K) := by
      rw [sqrt_le_left hb]
      have : (K + D ^ 2 / (2 * K)) ^ 2 = K ^ 2 + D ^ 2 + (D ^ 2 / (2 * K)) ^ 2 := by
        field_simp
        ring
      rw [this]
      nlinarith [sq_nonneg (D ^ 2 / (2 * K))]
    linarith

/-- F001-17 correction to the mass estimate (`Ai:2025quf#CLAIM-02`, `clearingcomment.tex:L218`).
For negative `K` the proposed upper bound is nonpositive while the gap is positive.
At zero use the exact gap, independently of Lean's convention for division by zero. -/
theorem heavyEigenvalue_sub_etaPrimeMassSq_regimes (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) :
    let D := B0 * (m_u * cos (θbar / 2 + φ_u) - m_d * cos (θbar / 2 + φ_d))
    let K := 4 * lam * f_pi ^ 2 * cos (ξ - φ_u - φ_d)
    let gap := heavyEigenvalue f_pi B0 m_u m_d lam θbar ξ φ_u φ_d -
      etaPrimeMassSq f_pi B0 m_u m_d lam θbar ξ φ_u φ_d
    (0 < K → 0 ≤ gap ∧ gap ≤ D ^ 2 / (2 * K)) ∧
      (K = 0 → gap = |D|) ∧
      (K < 0 → D ^ 2 / (2 * K) ≤ 0 ∧ 0 < gap) := by
  intro D K gap
  have hgap : gap = √(D ^ 2 + K ^ 2) - K :=
    heavyEigenvalue_sub_etaPrimeMassSq f_pi B0 m_u m_d lam θbar ξ φ_u φ_d
  refine ⟨heavyEigenvalue_sub_etaPrimeMassSq_bounds f_pi B0 m_u m_d lam θbar ξ φ_u φ_d, ?_, ?_⟩
  · intro hK
    simp [hgap, hK, sqrt_sq_eq_abs]
  · intro hK
    rw [hgap]
    exact ⟨div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith),
      sub_pos.mpr (hK.trans_le (sqrt_nonneg _))⟩

/-- At `ξ = -θ̄`, `φ_u = φ_d = -θ̄/2`, the common direction is an eigenvector iff
`B₀ (m_u - m_d) = 0`. For `f_π ≠ 0` its curvature is `C₊ = 8|λ| f_π² + B₀ (m_u + m_d)`.
For unequal masses and `B₀ > 0` the upper eigenvalue exceeds this curvature. -/
theorem etaPrime_eigenvector_at_aligned_vacuum_iff (f_pi B0 m_u m_d lam θbar : ℝ) :
    (canonicalMassMatrix f_pi B0 m_u m_d lam θbar (-θbar) (-θbar / 2) (-θbar / 2)).mulVec
          ![1, 1] =
        etaPrimeMassSq f_pi B0 m_u m_d lam θbar (-θbar) (-θbar / 2) (-θbar / 2) • ![1, 1] ↔
      B0 * (m_u - m_d) = 0 := by
  rw [etaPrime_eigenvector_iff]
  have h : θbar / 2 + -θbar / 2 = 0 := by ring
  rw [h, cos_zero, mul_one, mul_one]

/-! ### Part 4: The Dashen-point `0/0` of the large-`|λ|` formula (`Ai:2025quf#EQ-06`) -/

/-- Right-hand side of `Ai:2025quf#EQ-06`:
`sin s / √(1/m_u² + 1/m_d² + 2 cos s/(m_u m_d))`, with `s = ξ + θ̄`. -/
def largeLambdaSineFormula (m_u m_d s : ℝ) : ℝ :=
  sin s / √(1 / m_u ^ 2 + 1 / m_d ^ 2 + 2 * cos s / (m_u * m_d))

lemma largeLambda_radicand_eq {m_u m_d : ℝ} (hmu : m_u ≠ 0) (hmd : m_d ≠ 0) (s : ℝ) :
    1 / m_u ^ 2 + 1 / m_d ^ 2 + 2 * cos s / (m_u * m_d) =
      (1 / m_u - 1 / m_d) ^ 2 + 2 * (1 + cos s) / (m_u * m_d) := by
  field_simp
  ring

/-- The radicand of `EQ-06` is never negative for positive masses. -/
theorem largeLambda_radicand_nonneg {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d) (s : ℝ) :
    0 ≤ 1 / m_u ^ 2 + 1 / m_d ^ 2 + 2 * cos s / (m_u * m_d) := by
  rw [largeLambda_radicand_eq hmu.ne' hmd.ne']
  have : 0 ≤ 1 + cos s := by linarith [neg_one_le_cos s]
  positivity

/-- For positive masses the radicand of `EQ-06` vanishes iff `m_u = m_d` and `cos s = -1`. -/
theorem largeLambda_radicand_eq_zero_iff {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d) (s : ℝ) :
    1 / m_u ^ 2 + 1 / m_d ^ 2 + 2 * cos s / (m_u * m_d) = 0 ↔ m_u = m_d ∧ cos s = -1 := by
  rw [largeLambda_radicand_eq hmu.ne' hmd.ne']
  have h1 : 0 ≤ 1 + cos s := by linarith [neg_one_le_cos s]
  have hA := sq_nonneg (1 / m_u - 1 / m_d)
  have hB : 0 ≤ 2 * (1 + cos s) / (m_u * m_d) := by positivity
  constructor
  · intro h
    have hA0 : (1 / m_u - 1 / m_d) ^ 2 = 0 := by linarith
    have hB0 : 2 * (1 + cos s) / (m_u * m_d) = 0 := by linarith
    have hinv : 1 / m_u = 1 / m_d := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hA0
      linarith
    refine ⟨?_, ?_⟩
    · field_simp at hinv
      linarith
    · rcases div_eq_zero_iff.mp hB0 with h2 | h2
      · linarith
      · exact absurd h2 (by positivity)
  · rintro ⟨rfl, hc⟩
    rw [hc]
    ring

/-- Lean returns zero at `s = π` for every mass pair. For unequal positive masses
the denominator is positive. For equal positive masses Lean uses `0 / 0 = 0` and
the real quotient has no two-sided limit (`largeLambdaSineFormula_no_limit_at_pi`).
A zero mass already makes an inverse mass undefined in `EQ-06` (`LIMIT-02`). -/
theorem largeLambdaSineFormula_at_pi (m_u m_d : ℝ) : largeLambdaSineFormula m_u m_d π = 0 := by
  simp [largeLambdaSineFormula]

lemma largeLambdaSineFormula_diag_of_cos_pos {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : 0 < cos t) :
    largeLambdaSineFormula m m (2 * t) = m * sin t := by
  unfold largeLambdaSineFormula
  have hrad : 1 / m ^ 2 + 1 / m ^ 2 + 2 * cos (2 * t) / (m * m) = (2 * cos t / m) ^ 2 := by
    rw [cos_two_mul]
    field_simp
    ring
  have hc0 : cos t ≠ 0 := ht.ne'
  rw [hrad, sqrt_sq_eq_abs, abs_of_pos (by positivity), sin_two_mul]
  field_simp

lemma largeLambdaSineFormula_diag_of_cos_neg {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : cos t < 0) :
    largeLambdaSineFormula m m (2 * t) = -(m * sin t) := by
  unfold largeLambdaSineFormula
  have hrad : 1 / m ^ 2 + 1 / m ^ 2 + 2 * cos (2 * t) / (m * m) = (2 * cos t / m) ^ 2 := by
    rw [cos_two_mul]
    field_simp
    ring
  have hneg : 2 * cos t / m < 0 := div_neg_of_neg_of_pos (by linarith) hm
  have hc0 : cos t ≠ 0 := ht.ne
  rw [hrad, sqrt_sq_eq_abs, abs_of_neg hneg, sin_two_mul]
  field_simp

/-- **Left limit `+m`** on the symmetric line `m_u = m_d = m` as `s → π⁻`. -/
theorem largeLambdaSineFormula_tendsto_left {m : ℝ} (hm : 0 < m) :
    Tendsto (largeLambdaSineFormula m m) (𝓝[<] π) (𝓝 m) := by
  have hcont : Tendsto (fun s : ℝ => m * sin (s / 2)) (𝓝[<] π) (𝓝 m) := by
    have h : Continuous (fun s : ℝ => m * sin (s / 2)) := by fun_prop
    have := h.tendsto π
    rw [sin_pi_div_two, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT pi_pos] with s hs
  have hc : 0 < cos (s / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hs.1, pi_pos], by linarith [hs.2]⟩
  have := largeLambdaSineFormula_diag_of_cos_pos hm hc
  rw [show 2 * (s / 2) = s by ring] at this
  exact this.symm

/-- **Right limit `-m`** on the symmetric line `m_u = m_d = m` as `s → π⁺`. -/
theorem largeLambdaSineFormula_tendsto_right {m : ℝ} (hm : 0 < m) :
    Tendsto (largeLambdaSineFormula m m) (𝓝[>] π) (𝓝 (-m)) := by
  have hcont : Tendsto (fun s : ℝ => -(m * sin (s / 2))) (𝓝[>] π) (𝓝 (-m)) := by
    have h : Continuous (fun s : ℝ => -(m * sin (s / 2))) := by fun_prop
    have := h.tendsto π
    rw [sin_pi_div_two, mul_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show π < 2 * π by linarith [pi_pos])] with s hs
  have hc : cos (s / 2) < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt (by linarith [hs.1]) (by linarith [hs.2, pi_pos])
  have := largeLambdaSineFormula_diag_of_cos_neg hm hc
  rw [show 2 * (s / 2) = s by ring] at this
  exact this.symm

/-- **Non-removable discontinuity:** on `m_u = m_d = m > 0` the `EQ-06` formula has **no** limit
as `s → π` (punctured), so it cannot be continuously extended to the Dashen point. -/
theorem largeLambdaSineFormula_no_limit_at_pi {m : ℝ} (hm : 0 < m) :
    ¬ ∃ L : ℝ, Tendsto (largeLambdaSineFormula m m) (𝓝[≠] π) (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hl : Tendsto (largeLambdaSineFormula m m) (𝓝[<] π) (𝓝 L) :=
    hL.mono_left (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  have hr : Tendsto (largeLambdaSineFormula m m) (𝓝[>] π) (𝓝 L) :=
    hL.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have h1 := tendsto_nhds_unique hl (largeLambdaSineFormula_tendsto_left hm)
  have h2 := tendsto_nhds_unique hr (largeLambdaSineFormula_tendsto_right hm)
  linarith

/-- When `B₀ m < 4|λ| f_π²`, the two canted minima give `m sin(θ̄/2 + φ_u) = ± m √(1 - r²)`
with `r = B₀ m / (4|λ| f_π²)`. The magnitudes tend to `m` as `|λ| → ∞`. -/
theorem chiral_dashen_canted_sine_branches (f_pi B0 m lam θbar : ℝ) (hf : f_pi ≠ 0)
    (hB0 : 0 < B0) (hm : 0 < m) (hlam : 0 < lam) (hcant : B0 * m < 4 * lam * f_pi ^ 2)
    (φ_u φ_d : ℝ)
    (hmin : IsGlobalMinimizer (chiralCondensatePotential f_pi B0 m m lam θbar (π - θbar))
      φ_u φ_d) :
    m * sin (θbar / 2 + φ_u) = m * √(1 - dashenCantingRatio f_pi B0 m lam ^ 2) ∨
      m * sin (θbar / 2 + φ_u) = -(m * √(1 - dashenCantingRatio f_pi B0 m lam ^ 2)) := by
  obtain ⟨-, hset, -, -, -⟩ := chiral_dashen_canted_vacua f_pi B0 m lam θbar hf hB0 hm hlam hcant
  obtain ⟨k, l, ⟨hk, -⟩ | ⟨hk, -⟩⟩ := (hset φ_u φ_d).mp hmin
  · left
    have : θbar / 2 + φ_u = arccos (dashenCantingRatio f_pi B0 m lam) + k * (2 * π) := by
      rw [hk]; ring
    rw [this, sin_add_int_mul_two_pi, sin_arccos]
  · right
    have : θbar / 2 + φ_u = -arccos (dashenCantingRatio f_pi B0 m lam) + k * (2 * π) := by
      rw [hk]; ring
    rw [this, sin_add_int_mul_two_pi, sin_neg, sin_arccos]
    ring

theorem canted_branch_tendsto (f_pi B0 m : ℝ) (hf : f_pi ≠ 0) :
    Tendsto (fun lam : ℝ => m * √(1 - dashenCantingRatio f_pi B0 m lam ^ 2)) atTop (𝓝 m) := by
  have hden : Tendsto (fun lam : ℝ => 4 * lam * f_pi ^ 2) atTop atTop := by
    have := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_mul_const
      (by positivity : (0 : ℝ) < f_pi ^ 2)
    simpa using this
  have hr : Tendsto (fun lam : ℝ => dashenCantingRatio f_pi B0 m lam) atTop (𝓝 0) := by
    unfold dashenCantingRatio
    exact tendsto_const_nhds.div_atTop hden
  have hg : Continuous (fun r : ℝ => m * √(1 - r ^ 2)) := by fun_prop
  have h0 : m * √(1 - (0 : ℝ) ^ 2) = m := by simp
  have := (hg.tendsto 0).comp hr
  rw [h0] at this
  exact this

/-! ### Provenance -/

def t001_17_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-03"
  leanDecl :=
    "LeanHEP.Topics.StrongCP.ChiralVacuumClassification.chiral_dashen_canted_vacua"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 200
    lineEnd := 218
  }
  assumptions := ["Ai:2025quf#ASSUMP-01", "Ai:2025quf#ASSUMP-02"]
  validityLimits := ["Ai:2025quf#LIMIT-01", "Ai:2025quf#LIMIT-02"]
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

def f001_17_gap_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.ChiralVacuumClassification.heavyEigenvalue_sub_etaPrimeMassSq_regimes"
  kind := .extension
  source := ⟨"Ai:2025quf", "2511.04216v1", "clearingcomment.tex", 218, 218, none⟩
  assumptions := ["Ai:2025quf#ASSUMP-01"]
  validityLimits := []
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def f001_17_dashen_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.ChiralVacuumClassification.chiral_dashen_sin_ne_zero_iff"
  kind := .extension
  source := ⟨"Ai:2025quf", "2511.04216v1", "clearingcomment.tex", 200, 202, none⟩
  assumptions := []
  validityLimits := []
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end

end LeanHEP.Topics.StrongCP.ChiralVacuumClassification
