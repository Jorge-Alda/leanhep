/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_150

/-!
# Classification of finite-coupling `Re K` across the 2D boundary layer, mirror minima, weak coupling, and singular locus (`T001-157`)

`Ai:2025quf` (`arXiv:2511.04216v1`), `clearingcomment.tex` L200–217 (`#CLAIM-01`, `#EQ-06`, `#LIMIT-01`).
Extends `T001_150` and `T001_142` in four directions:

1. **Shift lattice & mirror minima:** Exact behavior of `K a b (u + 2πj) (v + 2πk)` for even vs. odd
   `j - k`, explicit evaluation on constrained minimizers, mirror-minimum sign jumps at `s = π`, and
   strict violation of `|K| ≤ (a + b) / 2` on odd-difference lifts of constrained minimizers `(u, v)`
   (`u + v = t`, `a sin u = b sin v`, `a cos u + b cos v = radius a b t`) for all `a, b > 0` with `a ≠ b` and `t ∈ (-π, π) \ {0}`.
2. **Universal principal-box geometry, `s ∈ (-π, 0)`, and weak coupling `0 < c ≤ min a b`:**
   For every `a, b, c > 0` and `s ∈ ℝ`, every global minimizer `(u, v) ∈ (-π, π]²` satisfies
   `u + v ∈ (-π, π]`, `|u - v| ≤ π`, `cos ((u - v) / 4) ≥ √2 / 2 > 0`, `K = Kstar a b (u + v)`,
   and `|K| ≤ (a + b) / 2`. Exact classification of `cos ((u' - v') / 4) = 0` on all `2π`-lifts;
   negative-`s` error bounds (`s ∈ (-π, 0)` and `s = -π`); sharp weak-coupling bounds
   `|u|, |v| < π / 2`, `|u + v| ≤ 2π / 3`, `|K| ≤ (√3 / 4)(a + b) < (a + b) / 2` on `(-π, π]²`
   (attained at `a = b = c, s = π`), contrasted with an explicit odd-lift witness at `a = 1, b = 2, c = 1/2, s = π/2`.
3. **Full 2D boundary-layer classification (`b_n → a`, `s_n → π`, `c_n → ∞`):**
   Universal cluster-point classification `K ∈ {-a, +a}` on `(-π, π]²`, exact separation of
   `s_n ≤ π` (`sin u_n ≥ 0`), `s_n > π`, and the `s_n = π` bifurcation at `E_n = b_n / a`,
   improved `o(1 / c_n)` rate for `|K - Kstar(s_n)|` on the positive branch (`s_n ≤ π, sin u_n ≥ 0`
   eventually, `a, b_n, c_n > 0`) and for wrapped `|K - Kstar(s_n - 2π)|` on `s_n > π` (where
   unwrapped `|K - Kstar(s_n)| → 2a`), exact positive-branch `O(1 / c_n²)` rescaled error limit
   `c_n²(K - Kstar(s_n))` in `(E_n, D_n) → (E, D)`, and general `2π`-shifted lift classification.
4. **Singular locus `A + B = 0` in `U = U₀ exp(i P)` (`scalar_offDiag_right`):**
   Exact characterization `A + B = 0 ↔ cos ((φ₁ - φ₂) / 4) = 0 ↔ φ₁ - φ₂ ∈ (2 + 4ℤ)π`,
   unsolvability of the Sylvester equation when `P₀₁ ≠ 0` vs. Lean's totalized zero, and exact
   three-way classification of the punctured limit (genuine simple pole for `m₁ ≠ m₂, cos(t₀/2) ≠ 0`;
   2D removable singularity for `m₁ = m₂`; path-dependent 2D indeterminate point for
   `m₁ ≠ m₂, t₀ ∈ (2ℤ + 1)π`).

- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L200-L217` (`Ai:2025quf#CLAIM-01`, `#EQ-06`, `#LIMIT-01`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: high`
-/

open Real Matrix Filter Topology Set
open LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_116
open LeanHEP.Topics.StrongCP.Extensions.T001_134
open LeanHEP.Topics.StrongCP.Extensions.T001_142
open LeanHEP.Topics.StrongCP.Extensions.T001_150
open LeanHEP.Topics.StrongCP.NucleonSpurion
open LeanHEP.Topics.StrongCP.ScalarAngles

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_157

/-! ## Section 1: Shift lattice, odd-difference lifts, and mirror minima -/

/-- General trigonometric form of `K` on `cos((u - v)/4) ≠ 0`. -/
theorem K_trig (a b u v : ℝ) (hc : cos ((u - v) / 4) ≠ 0) :
    K a b u v =
      -((a + b) * sin ((u + v) / 2) + (a - b) * cos ((u + v) / 2) * tan ((u - v) / 4)) / 2 := by
  have h := K_eq_Kang a b 0 u v hc
  rw [zero_div, zero_add, zero_add] at h
  rw [← h, Kang_re_sum_diff a b 0 u v hc, zero_add, tan_eq_sin_div_cos]
  field_simp
  ring

/-- `K` is invariant under every `2π`-shift `(u + 2πj, v + 2πk)` with `j - k` even. -/
theorem K_shift_even (a b u v : ℝ) {j k : ℤ} (he : Even (j - k)) :
    K a b (u + j * (2 * π)) (v + k * (2 * π)) = K a b u v := by
  obtain ⟨l, hl⟩ := he
  have hk : (k : ℝ) = (j : ℝ) - 2 * (l : ℝ) := by
    have : k = j - 2 * l := by omega
    exact_mod_cast this
  have h1 : v + k * (2 * π) = v + j * (2 * π) + (-l : ℤ) * (4 * π) := by
    rw [hk]; push_cast; ring
  rw [h1]
  exact K_lattice a b u v j (-l)

/-- On odd-difference `2π`-shifts, the denominator cosine turns into `± sin((u - v) / 4)`. -/
theorem cos_quarter_shift_odd (u v : ℝ) {j k : ℤ} (ho : Odd (j - k)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      cos (((u + j * (2 * π)) - (v + k * (2 * π))) / 4) = s * sin ((u - v) / 4) := by
  obtain ⟨l, hl⟩ := ho
  have hjk : (j : ℝ) - (k : ℝ) = 2 * (l : ℝ) + 1 := by exact_mod_cast hl
  have heq : ((u + j * (2 * π)) - (v + k * (2 * π))) / 4 =
      (u - v) / 4 + π / 2 + (l : ℤ) * π := by
    calc ((u + j * (2 * π)) - (v + k * (2 * π))) / 4
        = (u - v) / 4 + ((j : ℝ) - (k : ℝ)) * (π / 2) := by ring
      _ = (u - v) / 4 + (2 * (l : ℝ) + 1) * (π / 2) := by rw [hjk]
      _ = (u - v) / 4 + π / 2 + (l : ℤ) * π := by ring
  rw [heq, cos_add_int_mul_pi, cos_add_pi_div_two]
  refine ⟨-((-1 : ℝ) ^ l), ?_, by ring⟩
  rcases Int.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · right
    have : ((-1 : ℝ) ^ (m + m)) = 1 := by
      rw [← two_mul, _root_.zpow_mul]; norm_num
    rw [this]
  · left
    have : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by
      rw [zpow_add₀ (by norm_num), _root_.zpow_mul]; norm_num
    rw [this]; norm_num

theorem cos_quarter_shift_odd_eq_zero_iff (u v : ℝ) {j k : ℤ} (ho : Odd (j - k)) :
    cos (((u + j * (2 * π)) - (v + k * (2 * π))) / 4) = 0 ↔ sin ((u - v) / 4) = 0 := by
  obtain ⟨s, hs, heq⟩ := cos_quarter_shift_odd u v ho
  rw [heq, mul_eq_zero]
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  simp [hs0]

/-- Exact value of `K` on any odd-difference `2π`-shift `(u + 2πj, v + 2πk)` when `sin((u-v)/4) ≠ 0`. -/
theorem K_shift_odd (a b u v : ℝ) {j k : ℤ} (ho : Odd (j - k)) (hs : sin ((u - v) / 4) ≠ 0) :
    K a b (u + j * (2 * π)) (v + k * (2 * π)) =
      (b * cos ((u + 3 * v) / 4) - a * cos ((3 * u + v) / 4)) / (2 * sin ((u - v) / 4)) := by
  obtain ⟨l, hl⟩ := ho
  have hred : K a b (u + j * (2 * π)) (v + k * (2 * π)) = K a b (u + 2 * π) v := by
    have he : Even ((j - 1) - k) := ⟨l, by omega⟩
    have hlat := K_shift_even a b (u + 2 * π) v (j := j - 1) (k := k) he
    have hu : u + 2 * π + ((j - 1 : ℤ) : ℝ) * (2 * π) = u + (j : ℝ) * (2 * π) := by
      push_cast; ring
    rw [hu] at hlat
    exact hlat
  rw [hred]
  unfold K
  rw [show (3 * (u + 2 * π) + v) / 4 = (3 * u + v) / 4 + π / 2 + π by ring,
    show ((u + 2 * π) + 3 * v) / 4 = (u + 3 * v) / 4 + π / 2 by ring,
    show ((u + 2 * π) - v) / 4 = (u - v) / 4 + π / 2 by ring,
    sin_add_pi, sin_add_pi_div_two, sin_add_pi_div_two, cos_add_pi_div_two]
  field_simp
  ring

/-- Odd-difference `2π`-shift value of `K` for `a, b > 0` at any constrained maximizer `(u, v)`
(`u + v = t ∈ [-π, π]`, `a sin u = b sin v`, `a cos u + b cos v = radius a b t`) with `a ≠ b`
and `sin(t/2) ≠ 0`. -/
theorem K_odd_constrained {a b u v t : ℝ} (ha : 0 < a) (hb : 0 < b) (_ht : |t| ≤ π)
    (hsum : u + v = t) (hst : a * sin u = b * sin v)
    (hmax : a * cos u + b * cos v = radius a b t)
    (hne : a ≠ b) (hsin : sin (t / 2) ≠ 0) {j k : ℤ} (ho : Odd (j - k)) :
    sin ((u - v) / 4) ≠ 0 ∧
      K a b (u + j * (2 * π)) (v + k * (2 * π)) =
        (a + b + radius a b t * cos (t / 2)) / (2 * sin (t / 2)) := by
  obtain ⟨p, m, rfl, rfl⟩ : ∃ p m : ℝ, u = p + m ∧ v = p - m :=
    ⟨(u + v) / 2, (u - v) / 2, by ring, by ring⟩
  have htp : t = 2 * p := by linarith
  subst htp
  rw [show 2 * p / 2 = p by ring] at hsin ⊢
  rw [show (p + m - (p - m)) / 4 = m / 2 by ring]
  have hRpos : 0 < radius a b (2 * p) := by
    rcases (radius_nonneg a b (2 * p)).eq_or_lt with h0 | hp
    · exact absurd ((radius_eq_zero_iff ha hb (2 * p)).mp h0.symm).1 hne
    · exact hp
  set R := radius a b (2 * p) with hRdef
  rw [cos_add p m, cos_sub p m] at hmax
  have hE : (a - b) * sin p * cos m + (a + b) * cos p * sin m = 0 := by
    rw [sin_add p m, sin_sub p m] at hst
    linear_combination hst
  have hC : R * cos m = (a + b) * cos p := by
    linear_combination (-cos m) * hmax - sin m * hE +
      (a + b) * cos p * sin_sq_add_cos_sq m
  have hS : R * sin m = (b - a) * sin p := by
    linear_combination (-sin m) * hmax + cos m * hE +
      (b - a) * sin p * sin_sq_add_cos_sq m
  have hsm_ne : sin m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hS
    have : b - a = 0 := (mul_eq_zero.mp hS.symm).resolve_right hsin
    exact hne (by linarith)
  have hsm2_ne : sin (m / 2) ≠ 0 := by
    intro h0
    have : sin m = 2 * sin (m / 2) * cos (m / 2) := by
      simpa [show 2 * (m / 2) = m by ring] using sin_two_mul (m / 2)
    rw [h0, mul_zero, zero_mul] at this
    exact hsm_ne this
  refine ⟨hsm2_ne, ?_⟩
  have hodd := K_shift_odd a b (p + m) (p - m) ho
    (by rwa [show (p + m - (p - m)) / 4 = m / 2 by ring])
  rw [hodd]
  have e1 : (3 * (p + m) + (p - m)) / 4 = p + m / 2 := by ring
  have e2 : ((p + m) + 3 * (p - m)) / 4 = p - m / 2 := by ring
  have e3 : (p + m - (p - m)) / 4 = m / 2 := by ring
  rw [e1, e2, e3, cos_add p (m / 2), cos_sub p (m / 2)]
  have hden1 : 2 * sin (m / 2) ≠ 0 := mul_ne_zero two_ne_zero hsm2_ne
  have hden2 : 2 * sin p ≠ 0 := mul_ne_zero two_ne_zero hsin
  rw [div_eq_div_iff hden1 hden2]
  have h1 : 2 * sin (m / 2) ^ 2 = 1 - cos m := by
    have := cos_two_mul' (m / 2)
    rw [show 2 * (m / 2) = m by ring] at this
    linarith [sin_sq_add_cos_sq (m / 2)]
  have h2 : 2 * sin (m / 2) * cos (m / 2) = sin m := by
    simpa [show 2 * (m / 2) = m by ring] using (sin_two_mul (m / 2)).symm
  have hcos2 : cos p ^ 2 = 1 - sin p ^ 2 := by linarith [sin_sq_add_cos_sq p]
  have hR2 : R ^ 2 = (a + b) ^ 2 * (1 - sin p ^ 2) + (a - b) ^ 2 * sin p ^ 2 := by
    rw [hRdef, radius_sq, cos_two_mul, hcos2]
    ring
  have hprod : R * ((b * (cos p * cos (m / 2) + sin p * sin (m / 2)) -
      a * (cos p * cos (m / 2) - sin p * sin (m / 2))) * (2 * sin p)) =
      R * ((a + b + R * cos p) * (2 * sin (m / 2))) := by
    apply mul_left_cancel₀ hden1
    have hL : 2 * sin (m / 2) *
        (R * ((b * (cos p * cos (m / 2) + sin p * sin (m / 2)) -
          a * (cos p * cos (m / 2) - sin p * sin (m / 2))) * (2 * sin p))) =
        (b - a) * cos p * (2 * sin p) * (R * (2 * sin (m / 2) * cos (m / 2))) +
        (a + b) * sin p * (2 * sin p) * (R * (2 * sin (m / 2) ^ 2)) := by ring
    have hRHS : 2 * sin (m / 2) * (R * ((a + b + R * cos p) * (2 * sin (m / 2)))) =
        2 * (a + b + R * cos p) * (R * (2 * sin (m / 2) ^ 2)) := by ring
    rw [hL, hRHS, h2, h1, mul_sub, mul_one, hS, hC]
    have hR2' : 2 * (a + b + R * cos p) * (R - (a + b) * cos p) =
        2 * (a + b) * R * (1 - cos p ^ 2) + 2 * cos p * (R ^ 2 - (a + b) ^ 2) := by ring
    rw [hR2', hR2, hcos2]
    ring
  exact mul_left_cancel₀ hRpos.ne' hprod

/-- For `a, b > 0` with `a ≠ b` and `0 < |t| < π`, on any odd-difference lift of a constrained
maximizer `(u, v)` (`u + v = t`, `a sin u = b sin v`, `a cos u + b cos v = radius a b t`), `|K|`
strictly exceeds `(a + b) / 2`. -/
theorem K_odd_constrained_abs_gt {a b u v t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : |t| < π)
    (hsum : u + v = t) (hst : a * sin u = b * sin v)
    (hmax : a * cos u + b * cos v = radius a b t)
    (hne : a ≠ b) (hsin : sin (t / 2) ≠ 0) {j k : ℤ} (ho : Odd (j - k)) :
    (a + b) / 2 < |K a b (u + j * (2 * π)) (v + k * (2 * π))| := by
  have hval := (K_odd_constrained ha hb ht.le hsum hst hmax hne hsin ho).2
  rw [hval, abs_div, abs_mul, abs_two]
  have hcp : 0 < cos (t / 2) := by
    have := abs_lt.mp ht
    exact cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hRpos : 0 < radius a b t := by
    rcases (radius_nonneg a b t).eq_or_lt with h0 | hp
    · exact absurd ((radius_eq_zero_iff ha hb t).mp h0.symm).1 hne
    · exact hp
  have hnum_pos : 0 < a + b + radius a b t * cos (t / 2) := by positivity
  have hsin_pos : 0 < |sin (t / 2)| := abs_pos.mpr hsin
  have hsin_le : |sin (t / 2)| ≤ 1 := abs_sin_le_one _
  rw [abs_of_pos hnum_pos, lt_div_iff₀ (by positivity)]
  have h1 : (a + b) / 2 * (2 * |sin (t / 2)|) ≤ a + b := by nlinarith
  nlinarith [mul_pos hRpos hcp]

/-- Explicit boundary/mirror values of `K` at `(0, π)`, `(-π, 0)`, `(0, -π)`, `(π, 2π)`. -/
theorem K_boundary_values (a b : ℝ) :
    K a b 0 π = -(a + b) / 2 ∧
    K a b (-π) 0 = (a + b) / 2 ∧
    K a b 0 (-π) = (a + b) / 2 ∧
    K a b π (2 * π) = (a + b) / 2 := by
  have hpi0 : K a b π 0 = -(a + b) / 2 := by
    unfold K
    rw [show (3 * π + 0) / 4 = π - π / 4 by ring, show (π + 3 * 0) / 4 = π / 4 by ring,
      show (π - 0) / 4 = π / 4 by ring, sin_pi_sub, sin_pi_div_four, cos_pi_div_four]
    have : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
  have h0pi : K a b 0 π = -(a + b) / 2 := by
    unfold K
    rw [show (3 * 0 + π) / 4 = π / 4 by ring, show (0 + 3 * π) / 4 = π - π / 4 by ring,
      show (0 - π) / 4 = -(π / 4) by ring, sin_pi_sub, cos_neg, sin_pi_div_four, cos_pi_div_four]
    have : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨h0pi, ?_, ?_, ?_⟩
  · have := K_neg a b π 0
    rw [neg_zero, hpi0] at this
    linarith
  · have := K_neg a b 0 π
    rw [neg_zero, h0pi] at this
    linarith
  · have hodd := K_shift_odd a b π 0 (j := 0) (k := 1) ⟨-1, by norm_num⟩ (by
      rw [show (π - 0) / 4 = π / 4 by ring, sin_pi_div_four]; positivity)
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, zero_add] at hodd
    rw [hodd, show (π + 3 * 0) / 4 = π / 4 by ring, show 3 * π / 4 = π - π / 4 by ring,
      show (π - 0) / 4 = π / 4 by ring, cos_pi_sub, cos_pi_div_four, sin_pi_div_four]
    have : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- Symmetric boundary minimum at `s = π` for `a, b, c > 0` with `a * b ≤ c * (a - b)`
(which forces `b < a`): `(0, π)` is a global minimizer with `K = -(a+b)/2`, while its mirror
`(0, -π)` is a global minimizer with `K = +(a+b)/2` (jump `a + b`). -/
theorem pi_boundary_min_swap {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * b ≤ c * (a - b)) :
    IsGlobalMinimizer (reducedPotential a b c π) 0 π ∧
    IsGlobalMinimizer (reducedPotential a b c π) 0 (-π) ∧
    K a b 0 π = -(a + b) / 2 ∧ K a b 0 (-π) = (a + b) / 2 := by
  have hba : b < a := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hc.le (show a - b ≤ 0 by linarith [not_lt.mp hcon])
    linarith [mul_pos ha hb]
  have h0pi : IsGlobalMinimizer (reducedPotential a b c π) 0 π := by
    rw [pi_global_min_iff ha hb hc]
    have hR : radius a b (0 + π) = a - b := by
      unfold radius
      rw [zero_add, cos_pi, show a ^ 2 + b ^ 2 + 2 * a * b * -1 = (a - b) ^ 2 by ring,
        sqrt_sq (by linarith)]
    refine ⟨by rw [hR, cos_zero, cos_pi]; ring, ?_⟩
    have hq : a * b / c ≤ a - b := by rw [div_le_iff₀ hc]; linarith
    have h1 : min (a + b) (a * b / c) ≤ a - b := le_trans (min_le_right _ _) hq
    rw [hR, abs_of_pos (by linarith), max_eq_left h1]
  have h0npi : IsGlobalMinimizer (reducedPotential a b c π) 0 (-π) := by
    have hneg := min_neg h0pi
    rw [neg_zero] at hneg
    have hsh := min_shift hneg 1
    rwa [show -π + (1 : ℤ) * (2 * π) = π by push_cast; ring] at hsh
  exact ⟨h0pi, h0npi, (K_boundary_values a b).1, (K_boundary_values a b).2.2.1⟩

/-- Helper: shift any real angle into `(-π, π]` by an integer multiple of `2π`. -/
lemma exists_shift_Ioc_pi (x : ℝ) : ∃ k : ℤ, x + k * (2 * π) ∈ Set.Ioc (-π) π := by
  have h2pi : 0 < 2 * π := by positivity
  let k : ℤ := -⌈(x - π) / (2 * π)⌉
  refine ⟨k, ?_, ?_⟩
  · have hlt : ((⌈(x - π) / (2 * π)⌉ : ℤ) : ℝ) < (x - π) / (2 * π) + 1 :=
      Int.ceil_lt_add_one _
    have h1 : ((⌈(x - π) / (2 * π)⌉ : ℤ) : ℝ) * (2 * π) < x - π + 2 * π := by
      have := (mul_lt_mul_iff_left₀ h2pi).mpr hlt
      rwa [add_mul, one_mul, div_mul_cancel₀ _ h2pi.ne'] at this
    change -π < x + ((-⌈(x - π) / (2 * π)⌉ : ℤ) : ℝ) * (2 * π)
    push_cast
    linarith
  · have hle : (x - π) / (2 * π) ≤ ((⌈(x - π) / (2 * π)⌉ : ℤ) : ℝ) := Int.le_ceil _
    have h1 : x - π ≤ ((⌈(x - π) / (2 * π)⌉ : ℤ) : ℝ) * (2 * π) :=
      (div_le_iff₀ h2pi).mp hle
    change x + ((-⌈(x - π) / (2 * π)⌉ : ℤ) : ℝ) * (2 * π) ≤ π
    push_cast
    linarith

lemma min_shift_angles {a b c s u v : ℝ}
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) (j k : ℤ) :
    IsGlobalMinimizer (reducedPotential a b c s) (u + j * (2 * π)) (v + k * (2 * π)) := by
  intro x y
  have e : reducedPotential a b c s (u + j * (2 * π)) (v + k * (2 * π)) =
      reducedPotential a b c s u v := by
    simp only [reducedPotential, cos_add_int_mul_two_pi]
    rw [show s - (u + j * (2 * π)) - (v + k * (2 * π)) =
        s - u - v + (-(j + k) : ℤ) * (2 * π) by push_cast; ring, cos_add_int_mul_two_pi]
  rw [e]
  exact h x y

lemma exists_min_Ioc_pi (a b c s : ℝ) :
    ∃ u v, u ∈ Set.Ioc (-π) π ∧ v ∈ Set.Ioc (-π) π ∧
      IsGlobalMinimizer (reducedPotential a b c s) u v := by
  obtain ⟨u0, v0, h0⟩ := T001_142.reduced_attained a b c s
  obtain ⟨j, hj⟩ := exists_shift_Ioc_pi u0
  obtain ⟨k, hk⟩ := exists_shift_Ioc_pi v0
  exact ⟨u0 + j * (2 * π), v0 + k * (2 * π), hj, hk, min_shift_angles h0 j k⟩

/-! ## Section 2: Universal principal-box geometry, `s ∈ (-π, 0)`, and weak coupling -/

/-- `Kstar` is odd in `t`. -/
theorem Kstar_neg (a b t : ℝ) : Kstar a b (-t) = -Kstar a b t := by
  unfold Kstar radius
  simp only [neg_div, sin_neg, cos_neg]
  ring

/-- Sharp sine envelope `|Kstar a b t| ≤ ((a + b) / 2) * |sin (t / 2)|` for `a, b > 0`, `|t| ≤ π`. -/
theorem Kstar_abs_le_sin {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : |t| ≤ π) :
    |Kstar a b t| ≤ (a + b) / 2 * |sin (t / 2)| := by
  have hc : 0 ≤ cos (t / 2) := by
    have := abs_le.mp ht
    exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hden : 0 < a + b + radius a b t * cos (t / 2) := by
    have := mul_nonneg (radius_nonneg a b t) hc; linarith
  have hN : 0 ≤ (a + b) ^ 2 + 4 * a * b * cos (t / 2) ^ 2 := by
    have := mul_nonneg (mul_pos ha hb).le (sq_nonneg (cos (t / 2)))
    nlinarith [sq_nonneg (a + b)]
  have hR2 : radius a b t ^ 2 =
      (a + b) ^ 2 * cos (t / 2) ^ 2 + (a - b) ^ 2 * (1 - cos (t / 2) ^ 2) := by
    have h : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
      rw [← cos_two_mul]; congr 1; ring
    rw [radius_sq, h]; ring
  have hkey : 4 * a * b * cos (t / 2) ≤ (a + b) * radius a b t := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (add_pos ha hb).le (radius_nonneg a b t)) ?_
    simp only [mul_pow, hR2]
    have h1 : 0 ≤ (a - b) ^ 2 * ((a + b) ^ 2 * (1 - cos (t / 2) ^ 2) + 4 * a * b * cos (t / 2) ^ 2) := by
      have : 0 ≤ 1 - cos (t / 2) ^ 2 := sub_nonneg.mpr (cos_sq_le_one _)
      positivity
    nlinarith
  have hmain : (a + b) ^ 2 + 4 * a * b * cos (t / 2) ^ 2 ≤
      (a + b) * (a + b + radius a b t * cos (t / 2)) := by
    have := mul_le_mul_of_nonneg_right hkey hc
    nlinarith
  unfold Kstar
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hN, abs_of_pos (mul_pos two_pos hden),
    div_le_iff₀ (mul_pos two_pos hden)]
  have := mul_le_mul_of_nonneg_left hmain (abs_nonneg (sin (t / 2)))
  nlinarith

/-- Sign of `Kstar` on `(0, π]`: strictly negative for `a, b > 0`. -/
theorem Kstar_neg_of_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht0 : 0 < t) (ht1 : t ≤ π) :
    Kstar a b t < 0 := by
  have hc : 0 ≤ cos (t / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hden : 0 < a + b + radius a b t * cos (t / 2) := by
    have := mul_nonneg (radius_nonneg a b t) hc; linarith
  have hs : 0 < sin (t / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hN : 0 < (a + b) ^ 2 + 4 * a * b * cos (t / 2) ^ 2 := by
    have := mul_nonneg (mul_pos ha hb).le (sq_nonneg (cos (t / 2)))
    nlinarith [sq_pos_of_pos (add_pos ha hb)]
  unfold Kstar
  rw [div_lt_iff₀ (mul_pos two_pos hden), zero_mul, neg_lt_zero]
  exact mul_pos hs hN

/-- Helper: `|sin x| = sin |x|` on `|x| ≤ π`. -/
lemma abs_sin_eq_sin_abs {x : ℝ} (hx : |x| ≤ π) : |sin x| = sin |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_mem_Icc ⟨h, by rwa [abs_of_nonneg h] at hx⟩)]
  · rw [abs_of_nonpos h, sin_neg]
    have hnn : 0 ≤ sin (-x) := sin_nonneg_of_mem_Icc ⟨by linarith, by rwa [abs_of_nonpos h] at hx⟩
    rw [sin_neg] at hnn
    rw [abs_of_nonpos (by linarith)]

/-- For every `a, b, c > 0` and `s ∈ ℝ`, every global minimizer `(u, v) ∈ (-π, π]²` has
`u + v ∈ (-π, π]`, `|u - v| ≤ π`, `cos ((u - v) / 4) ≥ √2 / 2 > 0`, `K = Kstar a b (u + v)`,
and `|K| ≤ (a + b) / 2`. -/
theorem principal_box_all_c {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hu : u ∈ Set.Ioc (-π) π) (hv : v ∈ Set.Ioc (-π) π)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    u + v ∈ Set.Ioc (-π) π ∧ |u - v| ≤ π ∧ √2 / 2 ≤ cos ((u - v) / 4) ∧
      K a b u v = Kstar a b (u + v) ∧ |K a b u v| ≤ (a + b) / 2 := by
  have hRpos : 0 < radius a b (u + v) := min_radius_pos ha h
  have hst := stationary_of_min h
  have hab : a * sin u = b * sin v := hst.1.trans hst.2.symm
  have hmax : a * cos u + b * cos v = radius a b (u + v) := ((global_min_iff_envelope ..).mp h).1
  have hcur : a * b * sin (u + v) = a * sin u * radius a b (u + v) := (min_current_radius h hab).symm
  have hsum_mem : u + v ∈ Set.Ioc (-π) π ∧ |u - v| ≤ π := by
    rcases lt_trichotomy (sin u) 0 with hsu | hsu | hsu
    · have hsv : sin v < 0 := by
        have : b * sin v < 0 := hab ▸ mul_neg_of_pos_of_neg ha hsu
        exact neg_of_mul_neg_right this hb.le
      have hu0 : u < 0 := by
        by_contra hge
        have := sin_nonneg_of_mem_Icc ⟨not_lt.mp hge, hu.2⟩
        linarith
      have hv0 : v < 0 := by
        by_contra hge
        have := sin_nonneg_of_mem_Icc ⟨not_lt.mp hge, hv.2⟩
        linarith
      have hsuv : sin (u + v) < 0 := by
        have : a * b * sin (u + v) < 0 := hcur ▸ mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha hsu) hRpos
        exact neg_of_mul_neg_right this (mul_pos ha hb).le
      have hgt : -π < u + v := by
        by_contra hle
        have h1 : -(2 * π) < u + v := by linarith [hu.1, hv.1]
        have h2 : 0 ≤ u + v + 2 * π := by linarith
        have h3 : u + v + 2 * π ≤ π := by linarith [not_lt.mp hle]
        have := sin_nonneg_of_mem_Icc ⟨h2, h3⟩
        rw [sin_add_two_pi] at this
        linarith
      exact ⟨⟨hgt, by linarith [pi_pos]⟩, abs_le.mpr ⟨by linarith [hu.1], by linarith [hv.1]⟩⟩
    · have hsv : sin v = 0 := by
        have : b * sin v = 0 := by rw [← hab, hsu, mul_zero]
        exact (mul_eq_zero.mp this).resolve_left hb.ne'
      have val (x : ℝ) (hx : x ∈ Set.Ioc (-π) π) (sx : sin x = 0) : x = 0 ∨ x = π := by
        rcases hx.2.eq_or_lt with h' | h'
        · exact Or.inr h'
        · exact Or.inl ((sin_eq_zero_iff_of_lt_of_lt hx.1 h').mp sx)
      rcases val u hu hsu with rfl | rfl <;> rcases val v hv hsv with rfl | rfl
      · exact ⟨⟨by linarith [pi_pos], by linarith [pi_pos]⟩, by simp [pi_pos.le]⟩
      · exact ⟨⟨by linarith [pi_pos], by linarith⟩, by rw [zero_sub, abs_neg, abs_of_pos pi_pos]⟩
      · exact ⟨⟨by linarith [pi_pos], by linarith⟩, by rw [sub_zero, abs_of_pos pi_pos]⟩
      · exfalso
        rw [cos_pi] at hmax
        linarith
    · have hsv : 0 < sin v := by
        have : 0 < b * sin v := hab ▸ mul_pos ha hsu
        exact pos_of_mul_pos_right this hb.le
      have hu0 : 0 < u ∧ u < π := by
        refine ⟨?_, lt_of_le_of_ne hu.2 fun e => by rw [e, sin_pi] at hsu; exact lt_irrefl _ hsu⟩
        by_contra hle
        have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) hu.1.le
        linarith
      have hv0 : 0 < v ∧ v < π := by
        refine ⟨?_, lt_of_le_of_ne hv.2 fun e => by rw [e, sin_pi] at hsv; exact lt_irrefl _ hsv⟩
        by_contra hle
        have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) hv.1.le
        linarith
      have hsuv : 0 < sin (u + v) := by
        have : 0 < a * b * sin (u + v) := hcur ▸ mul_pos (mul_pos ha hsu) hRpos
        exact pos_of_mul_pos_right this (mul_pos ha hb).le
      have hlt : u + v < π := by
        by_contra hge
        have h1 : u + v < 2 * π := by linarith [hu0.2, hv0.2]
        have h2 : -π ≤ u + v - 2 * π := by linarith [not_lt.mp hge]
        have h3 : u + v - 2 * π ≤ 0 := by linarith
        have := sin_nonpos_of_nonpos_of_neg_pi_le h3 h2
        rw [sin_sub_two_pi] at this
        linarith
      exact ⟨⟨by linarith [pi_pos], hlt.le⟩, abs_le.mpr ⟨by linarith [hv0.2], by linarith [hu0.2]⟩⟩
  have hcos_ge : √2 / 2 ≤ cos ((u - v) / 4) := by
    have hq : |(u - v) / 4| ≤ π / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [hsum_mem.2]
    have hmon := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [pi_pos]) hq
    rw [cos_abs, cos_pi_div_four] at hmon
    exact hmon
  have hcos_ne : cos ((u - v) / 4) ≠ 0 := by
    have : (0 : ℝ) < √2 / 2 := by positivity
    linarith
  have htabs : |u + v| ≤ π := abs_le.mpr ⟨hsum_mem.1.1.le, hsum_mem.1.2⟩
  have hK : K a b u v = Kstar a b (u + v) := K_constrained ha hb htabs rfl hab hmax hcos_ne
  exact ⟨hsum_mem.1, hsum_mem.2, hcos_ge, hK, hK ▸ Kstar_abs_le ha hb htabs⟩

/-- Helper: two angles in `(-π, π]` with equal sine and cosine are equal. -/
lemma eq_of_cos_sin_Ioc {x y : ℝ} (hx : x ∈ Set.Ioc (-π) π) (hy : y ∈ Set.Ioc (-π) π)
    (hc : cos x = cos y) (hs : sin x = sin y) : x = y := by
  have hsub : sin ((x - y) / 2) = 0 := by
    have h2 : cos (x - y) = 1 := by
      rw [cos_sub, hc, hs]; exact sin_sq_add_cos_sq y |> fun e => by linarith
    have h3 := cos_two_mul' ((x - y) / 2)
    rw [show 2 * ((x - y) / 2) = x - y by ring, h2] at h3
    have h4 := sin_sq_add_cos_sq ((x - y) / 2)
    exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have hlt1 : -π < (x - y) / 2 := by linarith [hx.1, hy.2]
  have hlt2 : (x - y) / 2 < π := by linarith [hx.2, hy.1]
  have h0 := (sin_eq_zero_iff_of_lt_of_lt hlt1 hlt2).mp hsub
  linarith

/-- Exact characterization of `cos((u' - v')/4) = 0` at any `2π`-shifted lift of any
principal-box global minimizer `(u, v) ∈ (-π, π]²`. -/
theorem min_cos_quarter_eq_zero_iff {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : u ∈ Set.Ioc (-π) π) (hv : v ∈ Set.Ioc (-π) π)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) (j k : ℤ) :
    cos (((u + j * (2 * π)) - (v + k * (2 * π))) / 4) = 0 ↔
      Odd (j - k) ∧ (a = b ∨ cos s = 1 ∨ (cos s = -1 ∧ c * (a + b) ≤ a * b)) := by
  have hbox := principal_box_all_c ha hb hc hu hv h
  have hcos_pos : 0 < cos ((u - v) / 4) := lt_of_lt_of_le (by positivity) hbox.2.2.1
  rcases Int.even_or_odd (j - k) with he | ho
  · obtain ⟨l, hl⟩ := he
    have hjk : (j : ℝ) - (k : ℝ) = 2 * (l : ℝ) := by
      exact_mod_cast (show j - k = 2 * l by omega)
    have heq : ((u + j * (2 * π)) - (v + k * (2 * π))) / 4 = (u - v) / 4 + (l : ℤ) * π := by
      calc ((u + j * (2 * π)) - (v + k * (2 * π))) / 4
          = (u - v) / 4 + ((j : ℝ) - (k : ℝ)) * (π / 2) := by ring
        _ = (u - v) / 4 + (2 * (l : ℝ)) * (π / 2) := by rw [hjk]
        _ = (u - v) / 4 + (l : ℤ) * π := by ring
    rw [heq, cos_add_int_mul_pi, mul_eq_zero]
    have hne1 : cos ((u - v) / 4) ≠ 0 := hcos_pos.ne'
    have hne2 : ((-1 : ℝ) ^ l) ≠ 0 := zpow_ne_zero _ (by norm_num)
    simp [hne1, hne2, Int.not_odd_iff_even.mpr ⟨l, hl⟩]
  · rw [cos_quarter_shift_odd_eq_zero_iff u v ho]
    simp only [ho, true_and]
    have hq_iff : sin ((u - v) / 4) = 0 ↔ u = v := by
      have h1 : -(π / 4) ≤ (u - v) / 4 ∧ (u - v) / 4 ≤ π / 4 := by
        have := abs_le.mp hbox.2.1
        constructor <;> linarith
      constructor
      · intro hs
        have h0 := (sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp hs
        linarith
      · intro e; rw [e, sub_self, zero_div, sin_zero]
    rw [hq_iff, ← aligned_min_iff ha hb hc h]
    have hRpos : 0 < radius a b (u + v) := min_radius_pos ha h
    obtain ⟨c1, c2⟩ := angle_of_sum h
    have hst := stationary_of_min h
    have hab : a * sin u = b * sin v := hst.1.trans hst.2.symm
    constructor
    · intro huv
      rw [huv] at hab
      by_cases hsin : sin v = 0
      · right
        have hv0 : v = 0 := by
          rcases hv.2.eq_or_lt with rfl | hlt
          · exfalso
            have := hbox.1.2
            rw [huv] at this
            linarith [pi_pos]
          · exact (sin_eq_zero_iff_of_lt_of_lt hv.1 hlt).mp hsin
        rw [huv, hv0, cos_zero]
        exact ⟨rfl, rfl⟩
      · left
        exact mul_right_cancel₀ hsin hab
    · rintro (rfl | ⟨cu, cv⟩)
      · have hcos : cos u = cos v := mul_right_cancel₀ hRpos.ne' (c1.trans c2.symm)
        have hsin : sin u = sin v := mul_left_cancel₀ ha.ne' hab
        exact eq_of_cos_sin_Ioc hu hv hcos hsin
      · have hzero (x : ℝ) (hx : x ∈ Set.Ioc (-π) π) (hcx : cos x = 1) : x = 0 := by
          have hsx : sin x = 0 := by
            have := sin_sq_add_cos_sq x; rw [hcx] at this
            exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
          exact eq_of_cos_sin_Ioc hx ⟨by linarith [pi_pos], pi_pos.le⟩ (by rwa [cos_zero])
            (by rwa [sin_zero])
        rw [hzero u hu cu, hzero v hv cv]

/-- Mirror-pair bifurcation at `s = π` for `a, b, c > 0` when `ab < c(a + b)` and `c |b - a| < ab`:
there exist mirror global minimizers `(u, v) ∈ (0, π)²` and `(-u, -v) ∈ (-π, 0)²` with opposite
nonzero `K` values (`K(u, v) < 0`), so `|K(-u, -v) - Kstar a b π| > (a + b) / 2`. -/
theorem K_pi_mirror_pair {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlo : a * b < c * (a + b)) (hhi : c * |b - a| < a * b) :
    ∃ u v, u ∈ Set.Ioo 0 π ∧ v ∈ Set.Ioo 0 π ∧
      IsGlobalMinimizer (reducedPotential a b c π) u v ∧
      IsGlobalMinimizer (reducedPotential a b c π) (-u) (-v) ∧
      K a b u v < 0 ∧ K a b (-u) (-v) = -K a b u v ∧
      (a + b) / 2 < |K a b (-u) (-v) - Kstar a b π| := by
  obtain ⟨u0, v0, hu0, hv0, hm0⟩ := exists_min_Ioc_pi a b c π
  have hpi := (pi_global_min_iff ha hb hc u0 v0).mp hm0
  have hRval : radius a b (u0 + v0) = a * b / c := by
    have h1 : a * b / c < a + b := (div_lt_iff₀ hc).mpr (by linarith)
    have h2 : |a - b| < a * b / c := by
      rw [lt_div_iff₀ hc, abs_sub_comm]; linarith
    rw [hpi.2, min_eq_right h1.le, max_eq_right h2.le]
  have hsin_ne : sin (u0 + v0) ≠ 0 := by
    intro hs0
    rcases sin_eq_zero_iff_cos_eq.mp hs0 with hc1 | hc1
    · have hR1 : radius a b (u0 + v0) = a + b := by
        unfold radius; rw [hc1, show a ^ 2 + b ^ 2 + 2 * a * b * 1 = (a + b) ^ 2 by ring,
          sqrt_sq (add_pos ha hb).le]
      rw [hR1] at hRval
      have : a * b / c < a + b := (div_lt_iff₀ hc).mpr (by linarith)
      linarith
    · have hR1 : radius a b (u0 + v0) = |a - b| := by
        unfold radius; rw [hc1, show a ^ 2 + b ^ 2 + 2 * a * b * -1 = (a - b) ^ 2 by ring,
          sqrt_sq_eq_abs]
      rw [hR1] at hRval
      have : |a - b| < a * b / c := by rw [lt_div_iff₀ hc, abs_sub_comm]; linarith
      linarith
  have hsu_ne : sin u0 ≠ 0 := by
    have hcur := (sine_of_sum (min_radius_pos ha hm0) hm0).1
    intro h0
    rw [h0, mul_zero] at hcur
    have : a * b * sin (u0 + v0) = 0 :=
      (div_eq_zero_iff.mp hcur.symm).resolve_right (min_radius_pos ha hm0).ne'
    exact hsin_ne ((mul_eq_zero.mp this).resolve_left (mul_pos ha hb).ne')
  have hneg_min : IsGlobalMinimizer (reducedPotential a b c π) (-u0) (-v0) := by
    have hsh := min_shift (min_neg hm0) 1
    rwa [show -π + (1 : ℤ) * (2 * π) = π by push_cast; ring] at hsh
  have pick : ∃ u v, u ∈ Set.Ioo 0 π ∧ v ∈ Set.Ioo 0 π ∧
      IsGlobalMinimizer (reducedPotential a b c π) u v ∧
      IsGlobalMinimizer (reducedPotential a b c π) (-u) (-v) := by
    have from_pos : ∀ {x y : ℝ}, x ∈ Set.Ioc (-π) π → y ∈ Set.Ioc (-π) π →
        IsGlobalMinimizer (reducedPotential a b c π) x y →
        IsGlobalMinimizer (reducedPotential a b c π) (-x) (-y) →
        0 < sin x →
        x ∈ Set.Ioo 0 π ∧ y ∈ Set.Ioo 0 π := by
      intro x y hx hy hm _ hsx
      have hab := (stationary_of_min hm).1.trans (stationary_of_min hm).2.symm
      have hsy : 0 < sin y := pos_of_mul_pos_right (hab ▸ mul_pos ha hsx) hb.le
      have in_pos (w : ℝ) (hw : w ∈ Set.Ioc (-π) π) (hsw : 0 < sin w) : w ∈ Set.Ioo 0 π := by
        refine ⟨?_, lt_of_le_of_ne hw.2 fun e => by rw [e, sin_pi] at hsw; exact lt_irrefl _ hsw⟩
        by_contra hle
        have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) hw.1.le
        linarith
      exact ⟨in_pos x hx hsx, in_pos y hy hsy⟩
    rcases lt_or_gt_of_ne hsu_ne with hlt | hgt
    · have hu_lt : u0 < 0 := by
        by_contra hge
        have := sin_nonneg_of_mem_Icc ⟨not_lt.mp hge, hu0.2⟩; linarith
      have hv_lt : v0 < 0 := by
        have hab := (stationary_of_min hm0).1.trans (stationary_of_min hm0).2.symm
        have hsv : sin v0 < 0 := neg_of_mul_neg_right (hab ▸ mul_neg_of_pos_of_neg ha hlt) hb.le
        by_contra hge
        have := sin_nonneg_of_mem_Icc ⟨not_lt.mp hge, hv0.2⟩; linarith
      have hnu : -u0 ∈ Set.Ioc (-π) π := ⟨by linarith [pi_pos], by linarith [hu0.1]⟩
      have hnv : -v0 ∈ Set.Ioc (-π) π := ⟨by linarith [pi_pos], by linarith [hv0.1]⟩
      have hnn : IsGlobalMinimizer (reducedPotential a b c π) (-(-u0)) (-(-v0)) := by
        simpa [neg_neg] using hm0
      have hi := from_pos hnu hnv hneg_min hnn (by rw [sin_neg]; linarith)
      exact ⟨-u0, -v0, hi.1, hi.2, hneg_min, hnn⟩
    · have hi := from_pos hu0 hv0 hm0 hneg_min hgt
      exact ⟨u0, v0, hi.1, hi.2, hm0, hneg_min⟩
  obtain ⟨u, v, hu, hv, hmu, hmn⟩ := pick
  have hbu := principal_box_all_c ha hb hc ⟨by linarith [hu.1, pi_pos], hu.2.le⟩
    ⟨by linarith [hv.1, pi_pos], hv.2.le⟩ hmu
  have hKlt : K a b u v < 0 := by
    rw [hbu.2.2.2.1]
    exact Kstar_neg_of_pos ha hb (add_pos hu.1 hv.1) hbu.1.2
  refine ⟨u, v, hu, hv, hmu, hmn, hKlt, K_neg a b u v, ?_⟩
  rw [K_neg, Kstar_pi ha hb]
  have hpos : 0 < -K a b u v - -(a + b) / 2 := by linarith [add_pos ha hb]
  rw [abs_of_pos hpos]
  linarith

/-- **Negative-`s` finite-coupling analysis (`s ∈ (-π, 0)`):**
For `a, b > 0`, `c > min a b`, `s ∈ (-π, 0)`, every global minimizer `(u, v) ∈ (-π, π]²`
lies strictly in `(-π, 0)²` with `K > 0`, `K = Kstar a b (u + v)`, and
`|K - Kstar a b s| ≤ (a + b) * arcsin (min a b / c)`. -/
theorem K_min_error_neg {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : min a b < c)
    (hs0 : -π < s) (hs1 : s < 0) (hu : u ∈ Set.Ioc (-π) π) (hv : v ∈ Set.Ioc (-π) π)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    sin u < 0 ∧ sin v < 0 ∧ u ∈ Set.Ioo (-π) 0 ∧ v ∈ Set.Ioo (-π) 0 ∧
      0 < K a b u v ∧ K a b u v = Kstar a b (u + v) ∧
      |K a b u v - Kstar a b s| ≤ (a + b) * arcsin (min a b / c) := by
  have hc0 : 0 < c := lt_trans (lt_min ha hb) hc
  have hneg : IsGlobalMinimizer (reducedPotential a b c (-s)) (-u) (-v) := min_neg h
  have hsin_nu : 0 < sin (-u) := sin_min_pos ha hb hc0 (by linarith) (by linarith) hneg
  have hsu : sin u < 0 := by rw [sin_neg] at hsin_nu; linarith
  have hab := (stationary_of_min h).1.trans (stationary_of_min h).2.symm
  have hsv : sin v < 0 := neg_of_mul_neg_right (hab ▸ mul_neg_of_pos_of_neg ha hsu) hb.le
  have hu0 : u ∈ Set.Ioo (-π) 0 := by
    refine ⟨hu.1, ?_⟩
    by_contra hge
    have := sin_nonneg_of_mem_Icc ⟨not_lt.mp hge, hu.2⟩; linarith
  have hv0 : v ∈ Set.Ioo (-π) 0 := by
    refine ⟨hv.1, ?_⟩
    by_contra hge
    have := sin_nonneg_of_mem_Icc ⟨not_lt.mp hge, hv.2⟩; linarith
  have hnu : -u ∈ Set.Ioc (-π) π := ⟨by linarith [pi_pos, hu0.2], by linarith [hu0.1]⟩
  have hnv : -v ∈ Set.Ioc (-π) π := ⟨by linarith [pi_pos, hv0.2], by linarith [hv0.1]⟩
  have herr := K_min_error ha hb hc (by linarith) (by linarith) hnu hnv hsin_nu.le hneg
  have hbox := principal_box_all_c ha hb hc0 hu hv h
  have hKpos : 0 < K a b u v := by
    have h1 := Kstar_neg_of_pos ha hb (by linarith [hu0.2, hv0.2] : 0 < -(u + v))
      (by linarith [hbox.1.1])
    rw [Kstar_neg] at h1
    rw [hbox.2.2.2.1]
    linarith
  refine ⟨hsu, hsv, hu0, hv0, hKpos, hbox.2.2.2.1, ?_⟩
  have e : |K a b u v - Kstar a b s| = |K a b (-u) (-v) - Kstar a b (-s)| := by
    rw [K_neg, Kstar_neg, show -K a b u v - -Kstar a b s = -(K a b u v - Kstar a b s) by ring,
      abs_neg]
  rw [e]
  exact herr.2

/-- **Boundary mismatch at `s = -π` in the half-open principal box `(-π, π]²`:**
For `a, b, c > 0`, if `a * b ≤ c * |b - a|` (which forces `a ≠ b`), every global minimizer
`(u, v) ∈ (-π, π]²` has `K = -(a + b) / 2` while `Kstar a b (-π) = +(a + b) / 2`, so
`|K - Kstar a b (-π)| = a + b`. -/
theorem K_min_neg_pi_box_mismatch {a b c u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * b ≤ c * |b - a|)
    (hu : u ∈ Set.Ioc (-π) π) (hv : v ∈ Set.Ioc (-π) π)
    (hm : IsGlobalMinimizer (reducedPotential a b c (-π)) u v) :
    K a b u v = -(a + b) / 2 ∧ |K a b u v - Kstar a b (-π)| = a + b := by
  have hm_pi : IsGlobalMinimizer (reducedPotential a b c π) u v := by
    have hsh := min_shift hm 1
    rwa [show -π + (1 : ℤ) * (2 * π) = π by push_cast; ring] at hsh
  have hpi := (pi_global_min_iff ha hb hc u v).mp hm_pi
  have hbox := principal_box_all_c ha hb hc hu hv hm_pi
  have hR : radius a b (u + v) = |a - b| := by
    have hq : a * b / c ≤ |a - b| := by rw [div_le_iff₀ hc, abs_sub_comm]; linarith
    have h1 : min (a + b) (a * b / c) ≤ |a - b| := le_trans (min_le_right _ _) hq
    rw [hpi.2, max_eq_left h1]
  have hcos : cos (u + v) = -1 := by
    have h1 := radius_sq a b (u + v)
    rw [hR, sq_abs] at h1
    have hab : 2 * a * b ≠ 0 := by positivity
    exact mul_left_cancel₀ hab (by linarith)
  have ht : u + v = π := by
    rcases hbox.1.2.eq_or_lt with h' | hlt
    · exact h'
    · exfalso
      have hs : sin (u + v) = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inr hcos)
      have h0 := (sin_eq_zero_iff_of_lt_of_lt hbox.1.1 hlt).mp hs
      rw [h0, cos_zero] at hcos; norm_num at hcos
  have hK : K a b u v = -(a + b) / 2 := by
    rw [hbox.2.2.2.1, ht, Kstar_pi ha hb]
  refine ⟨hK, ?_⟩
  rw [hK, Kstar_neg, Kstar_pi ha hb]
  have : -(a + b) / 2 - -(-(a + b) / 2) = -(a + b) := by ring
  rw [this, abs_neg, abs_of_pos (add_pos ha hb)]

/-- Helper: fixing `v`, optimality in `u` gives `cos u * radius a c (s - v) = a + c * cos (s - v)`. -/
lemma single_var_angle_cos {a b c s u v : ℝ}
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    cos u * radius a c (s - v) = a + c * cos (s - v) := by
  have hmax : a * cos u + c * cos (s - v - u) = radius a c (s - v) := by
    refine le_antisymm (fixedSum_le_radius a c (s - v) u) ?_
    obtain ⟨u', hu'⟩ := fixedSum_radius_attained a c (s - v)
    have hm := h u' v
    simp only [reducedPotential] at hm
    rw [show s - u - v = s - v - u by ring, show s - u' - v = s - v - u' by ring] at hm
    linarith
  have hst : a * sin u = c * sin (s - v - u) := by
    have := (stationary_of_min h).1
    rwa [show s - u - v = s - v - u by ring] at this
  rw [← hmax, cos_sub (s - v) u]
  have hsin := sin_sub (s - v) u
  have hst' : a * sin u = c * (sin (s - v) * cos u - cos (s - v) * sin u) := by rw [← hsin]; exact hst
  linear_combination (a + c * cos (s - v)) * sin_sq_add_cos_sq u - sin u * hst'

/-- Helper: when `a, b > 0` and `0 < c ≤ a`, `cos u > 0` strictly at every global minimizer. -/
lemma weak_coupling_cos_pos_left {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hca : c ≤ a) (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    0 < cos u := by
  have heq := single_var_angle_cos h
  have hRnn : 0 ≤ radius a c (s - v) := radius_nonneg _ _ _
  rcases lt_or_eq_of_le hca with hlt | hca_eq
  · have hpos : 0 < a + c * cos (s - v) := by
      have := neg_one_le_cos (s - v); nlinarith
    have hRpos : 0 < radius a c (s - v) := by
      rcases hRnn.eq_or_lt with h0 | hp
      · rw [← h0, mul_zero] at heq; linarith
      · exact hp
    exact pos_of_mul_pos_left (heq.symm ▸ hpos) hRpos.le
  · subst hca_eq
    have hne : cos (s - v) ≠ -1 := by
      intro hneg1
      have hR0 : radius c c (s - v) = 0 := by
        unfold radius; rw [hneg1, show c ^ 2 + c ^ 2 + 2 * c * c * -1 = 0 by ring, sqrt_zero]
      have hVu : reducedPotential c b c s u v = -b * cos v := by
        have hsum : c * cos u + c * cos (s - v - u) = 0 := by
          have hle := fixedSum_le_radius c c (s - v) u
          rw [hR0] at hle
          have hge : -(c * cos u + c * cos (s - v - u)) ≤ 0 := by
            have := fixedSum_le_radius c c (s - v) (u + π)
            rw [cos_add_pi, show s - v - (u + π) = s - v - u - π by ring, cos_sub_pi, hR0] at this
            linarith
          linarith
        simp only [reducedPotential]
        rw [show s - u - v = s - v - u by ring]
        linarith
      have hVge : -b ≤ reducedPotential c b c s u v := by
        rw [hVu]; nlinarith [cos_le_one v]
      have hmin_le (t : ℝ) : reducedPotential c b c s u v ≤ -(radius c b t + c * cos (s - t)) := by
        obtain ⟨x, hx⟩ := fixedSum_radius_attained c b t
        have hm := h x (t - x)
        simp only [reducedPotential] at hm ⊢
        rw [show s - x - (t - x) = s - t by ring] at hm
        linarith
      by_cases hcs : cos s = -1
      · have h1 := hmin_le (π / 2)
        have hs0 : sin s = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inr hcs)
        have hcos_shift : cos (s - π / 2) = 0 := by
          rw [cos_sub, cos_pi_div_two, sin_pi_div_two, hs0]; ring
        have hRpi2 : b < radius c b (π / 2) := by
          unfold radius
          rw [cos_pi_div_two, mul_zero, add_zero]
          have : b ^ 2 < c ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_pos hc]
          exact lt_sqrt_of_sq_lt this
        rw [hcos_shift, mul_zero, add_zero] at h1
        linarith
      · have h1 := hmin_le s
        have hRgt : |b - c| < radius c b s := by
          have hgt : -1 < cos s := lt_of_le_of_ne (neg_one_le_cos s) (Ne.symm hcs)
          unfold radius
          have : |b - c| ^ 2 < c ^ 2 + b ^ 2 + 2 * c * b * cos s := by
            rw [sq_abs]; nlinarith [mul_pos hc hb]
          exact lt_sqrt_of_sq_lt this
        have hba : b ≤ |b - c| + c := by
          have := le_abs_self (b - c); linarith
        rw [sub_self, cos_zero, mul_one] at h1
        linarith
    have hgt : -1 < cos (s - v) := lt_of_le_of_ne (neg_one_le_cos (s - v)) (Ne.symm hne)
    have hpos : 0 < c + c * cos (s - v) := by nlinarith
    have hRpos : 0 < radius c c (s - v) := by
      rcases hRnn.eq_or_lt with h0 | hp
      · rw [← h0, mul_zero] at heq; linarith
      · exact hp
    exact pos_of_mul_pos_left (heq.symm ▸ hpos) hRpos.le

/-- **Weak and intermediate coupling bounds (`0 < c ≤ min a b`):**
For every `a, b > 0`, `0 < c ≤ min a b`, `s ∈ ℝ`, and every principal-box global minimizer
`(u, v) ∈ (-π, π]²`:
- `|u| < π / 2` and `|v| < π / 2` strictly;
- `|u| ≤ arcsin (c / a)` and `|v| ≤ arcsin (c / b)`;
- `|u + v| ≤ 2 * π / 3`;
- `|K a b u v| ≤ (a + b) / 2 * |sin ((u + v) / 2)| ≤ √3 / 4 * (a + b) < (a + b) / 2`. -/
theorem weak_coupling_bounds {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcle : c ≤ min a b) (hu : u ∈ Set.Ioc (-π) π) (hv : v ∈ Set.Ioc (-π) π)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    |u| < π / 2 ∧ |v| < π / 2 ∧
      |u| ≤ arcsin (c / a) ∧ |v| ≤ arcsin (c / b) ∧
      |u + v| ≤ 2 * π / 3 ∧
      |K a b u v| ≤ (a + b) / 2 * |sin ((u + v) / 2)| ∧
      |K a b u v| ≤ √3 / 4 * (a + b) ∧
      |K a b u v| < (a + b) / 2 := by
  have hca : c ≤ a := le_trans hcle (min_le_left _ _)
  have hcb : c ≤ b := le_trans hcle (min_le_right _ _)
  have hcu : 0 < cos u := weak_coupling_cos_pos_left ha hb hc hca h
  have hswap : IsGlobalMinimizer (reducedPotential b a c s) v u := by
    intro x y
    have := h y x
    simp only [reducedPotential] at this ⊢
    rw [show s - v - u = s - u - v by ring, show s - x - y = s - y - x by ring]
    linarith
  have hcv : 0 < cos v := weak_coupling_cos_pos_left hb ha hc hcb hswap
  have abs_lt_pi2 (x : ℝ) (hx : x ∈ Set.Ioc (-π) π) (hcx : 0 < cos x) : |x| < π / 2 := by
    rw [abs_lt]
    constructor
    · by_contra hle
      have h1 : x ≤ -(π / 2) := not_lt.mp hle
      have : cos x ≤ 0 := by
        rw [← cos_neg]
        exact cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hx.1, pi_pos])
      linarith
    · by_contra hge
      have h1 : π / 2 ≤ x := not_lt.mp hge
      have : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [hx.2, pi_pos])
      linarith
  have hub : |u| < π / 2 := abs_lt_pi2 u hu hcu
  have hvb : |v| < π / 2 := abs_lt_pi2 v hv hcv
  have hst := stationary_of_min h
  have harc (x m : ℝ) (hm : 0 < m) (hxb : |x| < π / 2) (hsx : m * sin x = c * sin (s - u - v)) :
      |x| ≤ arcsin (c / m) := by
    have hsin_le : sin |x| ≤ c / m := by
      rw [← abs_sin_eq_sin_abs (hxb.le.trans (by linarith [pi_pos]))]
      have h1 : m * |sin x| ≤ c := by
        have := congrArg abs hsx
        rw [abs_mul, abs_mul, abs_of_pos hm, abs_of_pos hc] at this
        have h2 := abs_sin_le_one (s - u - v)
        nlinarith
      exact (le_div_iff₀ hm).mpr (by linarith)
    rw [← arcsin_sin (by linarith [abs_nonneg x, pi_pos]) hxb.le]
    exact arcsin_le_arcsin hsin_le
  have hua : |u| ≤ arcsin (c / a) := harc u a ha hub hst.1
  have hva : |v| ≤ arcsin (c / b) := harc v b hb hvb hst.2
  have hbox := principal_box_all_c ha hb hc hu hv h
  have hsum_le : |u + v| ≤ 2 * π / 3 := by
    have aux : ∀ {s' u' v' : ℝ}, s' ∈ Set.Ioc (-π) π →
        u' ∈ Set.Ioc (-π) π → v' ∈ Set.Ioc (-π) π →
        |u'| < π / 2 → |v'| < π / 2 →
        IsGlobalMinimizer (reducedPotential a b c s') u' v' →
        |u' + v'| ≤ 2 * π / 3 := by
      intro s' u' v' hs' hu' hv' hub' hvb' hm'
      have hR_lt_max : ∀ {t : ℝ}, 2 * π / 3 < |t| → |t| < π → radius a b t < max a b := by
        intro t ht1 ht2
        have hcos_lt : cos t < -1 / 2 := by
          have h1 : cos |t| < cos (2 * π / 3) :=
            Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ht2.le ht1
          rw [cos_abs, show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three] at h1
          linarith
        have hRsq : radius a b t ^ 2 < (max a b) ^ 2 := by
          rw [radius_sq]
          rcases le_total a b with hab | hba
          · rw [max_eq_right hab]
            nlinarith [mul_pos ha hb, mul_nonneg ha.le (sub_nonneg.mpr hab)]
          · rw [max_eq_left hba]
            nlinarith [mul_pos ha hb, mul_nonneg hb.le (sub_nonneg.mpr hba)]
        exact lt_of_pow_lt_pow_left₀ 2 (le_max_of_le_left ha.le) hRsq
      have hcmax : c * max a b ≤ a * b := by
        rcases le_total a b with hab | hba
        · rw [max_eq_right hab]; exact mul_le_mul_of_nonneg_right hca hb.le
        · rw [max_eq_left hba]; rw [mul_comm a b]; exact mul_le_mul_of_nonneg_right hcb ha.le
      have hlt_pi : |u' + v'| < π := by
        have := abs_add_le u' v'; linarith
      have case_pos : ∀ {s0 u0 v0 : ℝ}, 0 < s0 → s0 < π →
          |u0 + v0| < π → IsGlobalMinimizer (reducedPotential a b c s0) u0 v0 →
          |u0 + v0| ≤ 2 * π / 3 := by
        intro s0 u0 v0 hs0 hs1 hlt0 hm0
        obtain ⟨d, hd0, hds, _, _, hct, hst0, hbal⟩ := T001_134.interior ha hb hc hs0 hs1 hm0
        have heq_t : u0 + v0 = s0 - d := by
          have h1 : u0 + v0 ∈ Set.Ioc (-π) π := ⟨(abs_lt.mp hlt0).1, (abs_lt.mp hlt0).2.le⟩
          have h2 : s0 - d ∈ Set.Ioc (-π) π := ⟨by linarith [pi_pos], by linarith⟩
          exact eq_of_cos_sin_Ioc h1 h2 hct hst0
        by_contra hgt
        have hgt_lt : 2 * π / 3 < |u0 + v0| := not_le.mp hgt
        have hpos_t : 0 < u0 + v0 := by linarith
        have hgt' : 2 * π / 3 < u0 + v0 := by rwa [abs_of_pos hpos_t] at hgt_lt
        have hRlt : radius a b (s0 - d) < max a b := by
          rw [← heq_t]; exact hR_lt_max (by rwa [abs_of_pos hpos_t]) hlt0
        have hd_lt : d < π - (s0 - d) := by linarith
        have hsd_lt : sin d < sin (s0 - d) := by
          have hpi_sub : sin (s0 - d) = sin (π - (s0 - d)) := (sin_pi_sub _).symm
          rw [hpi_sub]
          exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) hd_lt
        have hsd_pos : 0 < sin d := sin_pos_of_pos_of_lt_pi hd0 (by linarith)
        have hcR : c * radius a b (s0 - d) < a * b :=
          (mul_lt_mul_of_pos_left hRlt hc).trans_le hcmax
        have hmul : c * sin d * radius a b (s0 - d) < a * b * sin (s0 - d) := by
          calc c * sin d * radius a b (s0 - d)
              = (c * radius a b (s0 - d)) * sin d := by ring
            _ < (a * b) * sin d := mul_lt_mul_of_pos_right hcR hsd_pos
            _ < (a * b) * sin (s0 - d) := mul_lt_mul_of_pos_left hsd_lt (mul_pos ha hb)
        linarith
      rcases lt_trichotomy s' 0 with hs_neg | rfl | hs_pos
      · have hneg := min_neg hm'
        have h1 := case_pos (by linarith) (by linarith [hs'.1])
          (by rw [show -u' + -v' = -(u' + v') by ring, abs_neg]; exact hlt_pi) hneg
        rwa [show -u' + -v' = -(u' + v') by ring, abs_neg] at h1
      · have h0 := T001_134.residual_zero ha hb hc hm'
        have hz (x : ℝ) (hx : x ∈ Set.Ioc (-π) π) (hcx : cos x = 1) : x = 0 := by
          have hsx : sin x = 0 := by
            have := sin_sq_add_cos_sq x; rw [hcx] at this
            exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
          exact eq_of_cos_sin_Ioc hx ⟨by linarith [pi_pos], pi_pos.le⟩ (by rwa [cos_zero])
            (by rwa [sin_zero])
        rw [hz u' hu' h0.1, hz v' hv' h0.2.1, add_zero, abs_zero]
        positivity
      · rcases hs'.2.eq_or_lt with rfl | hs_lt
        · by_contra hgt
          have hgt' := not_le.mp hgt
          have hRlt : radius a b (u' + v') < max a b := hR_lt_max hgt' hlt_pi
          have hcR : c * radius a b (u' + v') < a * b :=
            (mul_lt_mul_of_pos_left hRlt hc).trans_le hcmax
          have hRpos := min_radius_pos ha hm'
          have hsin_eq := (sine_of_sum hRpos hm').1
          have hst' := (stationary_of_min hm').1
          have hsin_pi : sin (π - u' - v') = sin (u' + v') := by
            rw [show π - u' - v' = π - (u' + v') by ring, sin_pi_sub]
          rw [hsin_pi] at hst'
          have hbal : c * radius a b (u' + v') * sin (u' + v') = a * b * sin (u' + v') := by
            have h1 := (eq_div_iff hRpos.ne').mp hsin_eq
            rw [hst'] at h1
            linarith
          have hsin_ne : sin (u' + v') ≠ 0 := by
            intro hz
            have h0 := (sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp hlt_pi).1 (abs_lt.mp hlt_pi).2).mp hz
            rw [h0, abs_zero] at hgt'
            linarith [pi_pos]
          have : c * radius a b (u' + v') = a * b := mul_right_cancel₀ hsin_ne hbal
          linarith
        · exact case_pos hs_pos hs_lt hlt_pi hm'
    obtain ⟨k, hk⟩ := exists_shift_Ioc_pi s
    exact aux hk hu hv hub hvb (min_shift h k)
  have htabs : |u + v| ≤ π := hsum_le.trans (by linarith [pi_pos])
  have hKsin : |K a b u v| ≤ (a + b) / 2 * |sin ((u + v) / 2)| := by
    rw [hbox.2.2.2.1]
    exact Kstar_abs_le_sin ha hb htabs
  have hsin_le : |sin ((u + v) / 2)| ≤ √3 / 2 := by
    have h1 : |(u + v) / 2| ≤ π / 3 := by
      rw [abs_div, abs_two]; linarith
    rw [abs_sin_eq_sin_abs (h1.trans (by linarith [pi_pos]))]
    have h2 := sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ((u + v) / 2), pi_pos])
      (by linarith [pi_pos]) h1
    rwa [sin_pi_div_three] at h2
  have hKrt3 : |K a b u v| ≤ √3 / 4 * (a + b) := by
    have := mul_le_mul_of_nonneg_left hsin_le (show (0 : ℝ) ≤ (a + b) / 2 by positivity)
    linarith
  have hrt3_lt : √3 < 2 := by
    have : (3 : ℝ) < 2 ^ 2 := by norm_num
    exact sqrt_lt' (by norm_num) |>.mpr this
  have hKlt : |K a b u v| < (a + b) / 2 := by
    have := mul_lt_mul_of_pos_right (show √3 / 4 < 1 / 2 by linarith) (add_pos ha hb)
    linarith
  exact ⟨hub, hvb, hua, hva, hsum_le, hKsin, hKrt3, hKlt⟩

/-- Sharpness witness for `weak_coupling_bounds`: at `a = b = c > 0`, `s = π`, `(π/3, π/3)` is a
global minimizer attaining `|u + v| = 2π/3` and `|K| = (√3 / 4) * (a + a)`. -/
theorem weak_coupling_sharp_witness {a : ℝ} (ha : 0 < a) :
    IsGlobalMinimizer (reducedPotential a a a π) (π / 3) (π / 3) ∧
      |π / 3 + π / 3| = 2 * π / 3 ∧
      |K a a (π / 3) (π / 3)| = √3 / 4 * (a + a) := by
  have hm : IsGlobalMinimizer (reducedPotential a a a π) (π / 3) (π / 3) := by
    rw [pi_global_min_iff ha ha ha]
    have hR : radius a a (π / 3 + π / 3) = a := by
      unfold radius
      rw [show (π / 3 + π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
      have : a ^ 2 + a ^ 2 + 2 * a * a * -(1 / 2) = a ^ 2 := by ring
      rw [this, sqrt_sq ha.le]
    refine ⟨?_, ?_⟩
    · rw [hR, cos_pi_div_three]; ring
    · rw [hR, sub_self, abs_zero, mul_div_cancel_right₀ a ha.ne',
        min_eq_right (by linarith : a ≤ a + a), max_eq_right ha.le]
  have hK : K a a (π / 3) (π / 3) = -(√3 / 4 * (a + a)) := by
    unfold K
    rw [show (3 * (π / 3) + π / 3) / 4 = π / 3 by ring,
      show (π / 3 + 3 * (π / 3)) / 4 = π / 3 by ring,
      show (π / 3 - π / 3) / 4 = 0 by ring, sin_pi_div_three, cos_zero]
    ring
  refine ⟨hm, ?_, ?_⟩
  · rw [show (π / 3 + π / 3 : ℝ) = 2 * π / 3 by ring, abs_of_pos (by positivity)]
  · rw [hK, abs_neg, abs_of_pos (by positivity)]

/-- Explicit weak-coupling odd-lift witness (`a = 1, b = 2, c = 1/2 ≤ min a b, s = π/2`):
there exists a principal-box global minimizer `(u, v) ∈ (-π, π]²` whose odd-shifted lift
`(u + 2π, v)` is a global minimizer with `cos(((u + 2π) - v)/4) ≠ 0` and
`(a + b) / 2 < |K 1 2 (u + 2π) v|`. -/
theorem weak_coupling_odd_lift_witness :
    ∃ u v, u ∈ Set.Ioc (-π) π ∧ v ∈ Set.Ioc (-π) π ∧
      IsGlobalMinimizer (reducedPotential 1 2 (1 / 2) (π / 2)) u v ∧
      IsGlobalMinimizer (reducedPotential 1 2 (1 / 2) (π / 2)) (u + 2 * π) v ∧
      cos (((u + 2 * π) - v) / 4) ≠ 0 ∧
      ((1 : ℝ) + 2) / 2 < |K 1 2 (u + 2 * π) v| := by
  obtain ⟨u, v, hu, hv, hm⟩ := exists_min_Ioc_pi 1 2 (1 / 2) (π / 2)
  have ha : (0 : ℝ) < 1 := by norm_num
  have hb : (0 : ℝ) < 2 := by norm_num
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hwk := weak_coupling_bounds ha hb hc (by norm_num) hu hv hm
  have ht_lt : |u + v| < π := hwk.2.2.2.2.1.trans_lt (by linarith [pi_pos])
  have hsu : 0 < sin u := sin_min_pos ha hb hc (by positivity) (by linarith [pi_pos]) hm
  have hsin_t : sin ((u + v) / 2) ≠ 0 := by
    have hcur := min_current_radius hm ((stationary_of_min hm).1.trans (stationary_of_min hm).2.symm)
    have hpos : 0 < sin (u + v) := by
      have : 0 < (1 : ℝ) * 2 * sin (u + v) := hcur ▸ mul_pos (mul_pos ha hsu) (min_radius_pos ha hm)
      linarith
    intro hz
    have : sin (u + v) = 2 * sin ((u + v) / 2) * cos ((u + v) / 2) := by
      simpa [show 2 * ((u + v) / 2) = u + v by ring] using sin_two_mul ((u + v) / 2)
    rw [hz, mul_zero, zero_mul] at this
    linarith
  have hst := (stationary_of_min hm).1.trans (stationary_of_min hm).2.symm
  have hmax := ((global_min_iff_envelope ..).mp hm).1
  have ho : Odd ((1 : ℤ) - 0) := ⟨0, by norm_num⟩
  have hodd := K_odd_constrained ha hb ht_lt.le rfl hst hmax (by norm_num) hsin_t ho
  have hgt := K_odd_constrained_abs_gt ha hb ht_lt rfl hst hmax (by norm_num) hsin_t ho
  have hm_sh := min_shift_angles hm 1 0
  simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at hodd hgt hm_sh
  have hcos_ne : cos (((u + 2 * π) - v) / 4) ≠ 0 := by
    have h1 := cos_quarter_shift_odd_eq_zero_iff u v ho
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1
    rw [ne_eq, h1]
    exact hodd.1
  exact ⟨u, v, hu, hv, hm, hm_sh, hcos_ne, hgt⟩

/-! ## Section 3: Full 2D boundary-layer classification (`b_n → a`, `s_n → π`, `c_n → ∞`) -/

/-- Dimensionless mass-splitting variable `E = c |b - a| / a²` of the 2D boundary layer. -/
def layerE (a b c : ℝ) : ℝ := c * |b - a| / a ^ 2

/-- Dimensionless angle-offset variable `D = c |π - s| / a` of the 2D boundary layer. -/
def layerD (a s c : ℝ) : ℝ := c * |π - s| / a

/-- Exact identity for `Kstar a b (π - θ) + (a + b) / 2` on `0 ≤ θ < π`. -/
theorem Kstar_near_pi_identity {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < π) :
    Kstar a b (π - θ) + (a + b) / 2 =
      (radius a b (π - θ) * sin (θ / 2) - (a + b) * (1 - cos (θ / 2))) / (2 * cos (θ / 2)) := by
  have ht : |π - θ| ≤ π := abs_le.mpr ⟨by linarith [pi_pos], by linarith⟩
  have hcos : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hs : sin ((π - θ) / 2) ≠ 0 := by
    rw [show (π - θ) / 2 = π / 2 - θ / 2 by ring, sin_pi_div_two_sub]
    exact hcos.ne'
  rw [Kstar_quotient ha hb ht hs]
  rw [show (π - θ) / 2 = π / 2 - θ / 2 by ring, sin_pi_div_two_sub, cos_pi_div_two_sub]
  field_simp [hcos.ne']
  ring

/-- Non-asymptotic local difference bound for `Kstar` near `t = π` on `0 ≤ θ₁, θ₂ ≤ π / 2`. -/
theorem Kstar_near_pi_diff_bound {a b θ₁ θ₂ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h10 : 0 ≤ θ₁) (h11 : θ₁ ≤ π / 2) (h20 : 0 ≤ θ₂) (h21 : θ₂ ≤ π / 2) :
    |Kstar a b (π - θ₁) - Kstar a b (π - θ₂)| ≤
      (radius a b (π - θ₁) / 2 + (a + b) * (θ₁ + θ₂)) * |θ₁ - θ₂| := by
  have hc1 : √2 / 2 ≤ cos (θ₁ / 2) := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
      (show θ₁ / 2 ≤ π / 4 by linarith)
    rwa [cos_pi_div_four] at this
  have hc2 : √2 / 2 ≤ cos (θ₂ / 2) := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
      (show θ₂ / 2 ≤ π / 4 by linarith)
    rwa [cos_pi_div_four] at this
  have hrt2 : (0 : ℝ) < √2 / 2 := by positivity
  have hc1_pos : 0 < cos (θ₁ / 2) := lt_of_lt_of_le hrt2 hc1
  have hc2_pos : 0 < cos (θ₂ / 2) := lt_of_lt_of_le hrt2 hc2
  have hprod : (1 / 2 : ℝ) ≤ cos (θ₁ / 2) * cos (θ₂ / 2) := by
    have := mul_le_mul hc1 hc2 hrt2.le hc1_pos.le
    have hsq : √2 / 2 * (√2 / 2) = 1 / 2 := by
      have : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
      linarith
    linarith
  have id1 := Kstar_near_pi_identity ha hb h10 (by linarith [pi_pos])
  have id2 := Kstar_near_pi_identity ha hb h20 (by linarith [pi_pos])
  have hdiff : Kstar a b (π - θ₁) - Kstar a b (π - θ₂) =
      (radius a b (π - θ₁) * sin ((θ₁ - θ₂) / 2) / (2 * cos (θ₁ / 2) * cos (θ₂ / 2)) +
        (radius a b (π - θ₁) - radius a b (π - θ₂)) * sin (θ₂ / 2) / (2 * cos (θ₂ / 2))) -
      (a + b) / 2 * ((cos (θ₂ / 2) - cos (θ₁ / 2)) / (cos (θ₁ / 2) * cos (θ₂ / 2))) := by
    have hsin_sub : sin ((θ₁ - θ₂) / 2) =
        sin (θ₁ / 2) * cos (θ₂ / 2) - cos (θ₁ / 2) * sin (θ₂ / 2) := by
      rw [show (θ₁ - θ₂) / 2 = θ₁ / 2 - θ₂ / 2 by ring, sin_sub]
    have e1 : Kstar a b (π - θ₁) - Kstar a b (π - θ₂) =
        (Kstar a b (π - θ₁) + (a + b) / 2) - (Kstar a b (π - θ₂) + (a + b) / 2) := by ring
    rw [e1, id1, id2, hsin_sub]
    field_simp [hc1_pos.ne', hc2_pos.ne']
    ring
  rw [hdiff]
  have hb1 : |radius a b (π - θ₁) * sin ((θ₁ - θ₂) / 2) / (2 * cos (θ₁ / 2) * cos (θ₂ / 2))| ≤
      radius a b (π - θ₁) / 2 * |θ₁ - θ₂| := by
    rw [abs_div, abs_mul, abs_of_nonneg (radius_nonneg ..),
      abs_of_pos (by positivity : 0 < 2 * cos (θ₁ / 2) * cos (θ₂ / 2))]
    have hs : |sin ((θ₁ - θ₂) / 2)| ≤ |θ₁ - θ₂| / 2 := by
      have := Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 2)
      rwa [abs_div, abs_two] at this
    have hden1 : (1 : ℝ) ≤ 2 * cos (θ₁ / 2) * cos (θ₂ / 2) := by linarith
    have hnn1 : 0 ≤ radius a b (π - θ₁) / 2 * |θ₁ - θ₂| :=
      mul_nonneg (div_nonneg (radius_nonneg ..) (by norm_num)) (abs_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    calc radius a b (π - θ₁) * |sin ((θ₁ - θ₂) / 2)|
        ≤ radius a b (π - θ₁) * (|θ₁ - θ₂| / 2) :=
          mul_le_mul_of_nonneg_left hs (radius_nonneg ..)
      _ = radius a b (π - θ₁) / 2 * |θ₁ - θ₂| * 1 := by ring
      _ ≤ radius a b (π - θ₁) / 2 * |θ₁ - θ₂| * (2 * cos (θ₁ / 2) * cos (θ₂ / 2)) :=
          mul_le_mul_of_nonneg_left hden1 hnn1
  have hRlip : |radius a b (π - θ₁) - radius a b (π - θ₂)| ≤ (a + b) * |θ₁ - θ₂| := by
    have h1 := error_radius_change (a := a) (b := b) (s := π - θ₁) (t := π - θ₂) hb.le
    have h2 := error_radius_change (a := b) (b := a) (s := π - θ₁) (t := π - θ₂) ha.le
    rw [error_radius_comm b a, error_radius_comm b a] at h2
    have hcs : |cos (π - θ₂) - cos (π - θ₁)| + |sin (π - θ₂) - sin (π - θ₁)| ≤ 2 * |θ₁ - θ₂| := by
      have hc_lip : |cos (π - θ₂) - cos (π - θ₁)| ≤ |θ₁ - θ₂| := by
        have h := lipschitzWith_cos.dist_le_mul (π - θ₂) (π - θ₁)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
        rwa [show (π - θ₂) - (π - θ₁) = θ₁ - θ₂ by ring] at h
      have hs_lip : |sin (π - θ₂) - sin (π - θ₁)| ≤ |θ₁ - θ₂| := by
        have h := lipschitzWith_sin.dist_le_mul (π - θ₂) (π - θ₁)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
        rwa [show (π - θ₂) - (π - θ₁) = θ₁ - θ₂ by ring] at h
      linarith
    rw [abs_sub_comm] at h1 h2
    have h1' := h1.trans (mul_le_mul_of_nonneg_left hcs hb.le)
    have h2' := h2.trans (mul_le_mul_of_nonneg_left hcs ha.le)
    linarith
  have hb2 : |(radius a b (π - θ₁) - radius a b (π - θ₂)) * sin (θ₂ / 2) / (2 * cos (θ₂ / 2))| ≤
      (a + b) / 2 * θ₂ * |θ₁ - θ₂| := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * cos (θ₂ / 2))]
    have hs : |sin (θ₂ / 2)| ≤ θ₂ / 2 := by
      have := Real.abs_sin_le_abs (x := θ₂ / 2)
      rw [abs_div, abs_two, abs_of_nonneg h20] at this
      exact this
    have h2c : (1 : ℝ) ≤ 2 * cos (θ₂ / 2) := by
      have : (1 : ℝ) ≤ √2 := by
        rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt (by norm_num)
      linarith
    have hnn2 : 0 ≤ (a + b) / 2 * θ₂ * |θ₁ - θ₂| := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc |radius a b (π - θ₁) - radius a b (π - θ₂)| * |sin (θ₂ / 2)|
        ≤ ((a + b) * |θ₁ - θ₂|) * (θ₂ / 2) :=
          mul_le_mul hRlip hs (abs_nonneg _) (by positivity)
      _ = ((a + b) / 2 * θ₂ * |θ₁ - θ₂|) * 1 := by ring
      _ ≤ ((a + b) / 2 * θ₂ * |θ₁ - θ₂|) * (2 * cos (θ₂ / 2)) :=
          mul_le_mul_of_nonneg_left h2c hnn2
  have hb3 : |(a + b) / 2 * ((cos (θ₂ / 2) - cos (θ₁ / 2)) / (cos (θ₁ / 2) * cos (θ₂ / 2)))| ≤
      (a + b) / 2 * (θ₁ + θ₂) * |θ₁ - θ₂| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (a + b) / 2), abs_div,
      abs_of_pos (mul_pos hc1_pos hc2_pos)]
    have hcos_sub : |cos (θ₂ / 2) - cos (θ₁ / 2)| ≤ (θ₁ + θ₂) / 2 * (|θ₁ - θ₂| / 2) := by
      have hid : cos (θ₂ / 2) - cos (θ₁ / 2) =
          2 * sin ((θ₁ + θ₂) / 4) * sin ((θ₁ - θ₂) / 4) := by
        rw [cos_sub_cos]
        rw [show (θ₂ / 2 + θ₁ / 2) / 2 = (θ₁ + θ₂) / 4 by ring,
          show (θ₂ / 2 - θ₁ / 2) / 2 = -((θ₁ - θ₂) / 4) by ring, sin_neg]
        ring
      rw [hid, abs_mul, abs_mul, abs_two]
      have ha1 : |sin ((θ₁ + θ₂) / 4)| ≤ (θ₁ + θ₂) / 4 := by
        have h := Real.abs_sin_le_abs (x := (θ₁ + θ₂) / 4)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
        rwa [show |θ₁ + θ₂| = θ₁ + θ₂ from abs_of_nonneg (by linarith)] at h
      have ha2 : |sin ((θ₁ - θ₂) / 4)| ≤ |θ₁ - θ₂| / 4 := by
        have h := Real.abs_sin_le_abs (x := (θ₁ - θ₂) / 4)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
        exact h
      have hmul := mul_le_mul ha1 ha2 (abs_nonneg _) (by positivity)
      have hnn : 0 ≤ (θ₁ + θ₂) * |θ₁ - θ₂| := mul_nonneg (by linarith) (abs_nonneg _)
      nlinarith
    have hdiv : |cos (θ₂ / 2) - cos (θ₁ / 2)| / (cos (θ₁ / 2) * cos (θ₂ / 2)) ≤
        (θ₁ + θ₂) * |θ₁ - θ₂| := by
      rw [div_le_iff₀ (mul_pos hc1_pos hc2_pos)]
      have hnn : 0 ≤ (θ₁ + θ₂) * |θ₁ - θ₂| := mul_nonneg (by linarith) (abs_nonneg _)
      calc |cos (θ₂ / 2) - cos (θ₁ / 2)|
          ≤ (θ₁ + θ₂) / 2 * (|θ₁ - θ₂| / 2) := hcos_sub
        _ ≤ ((θ₁ + θ₂) * |θ₁ - θ₂|) * (1 / 2) := by nlinarith
        _ ≤ ((θ₁ + θ₂) * |θ₁ - θ₂|) * (cos (θ₁ / 2) * cos (θ₂ / 2)) :=
            mul_le_mul_of_nonneg_left hprod hnn
    have := mul_le_mul_of_nonneg_left hdiv (show (0 : ℝ) ≤ (a + b) / 2 by positivity)
    linarith
  have htri : |radius a b (π - θ₁) * sin ((θ₁ - θ₂) / 2) / (2 * cos (θ₁ / 2) * cos (θ₂ / 2)) +
      (radius a b (π - θ₁) - radius a b (π - θ₂)) * sin (θ₂ / 2) / (2 * cos (θ₂ / 2)) -
      (a + b) / 2 * ((cos (θ₂ / 2) - cos (θ₁ / 2)) / (cos (θ₁ / 2) * cos (θ₂ / 2)))| ≤
      |radius a b (π - θ₁) * sin ((θ₁ - θ₂) / 2) / (2 * cos (θ₁ / 2) * cos (θ₂ / 2))| +
      |(radius a b (π - θ₁) - radius a b (π - θ₂)) * sin (θ₂ / 2) / (2 * cos (θ₂ / 2))| +
      |(a + b) / 2 * ((cos (θ₂ / 2) - cos (θ₁ / 2)) / (cos (θ₁ / 2) * cos (θ₂ / 2)))| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hsum_le : radius a b (π - θ₁) / 2 * |θ₁ - θ₂| + (a + b) / 2 * θ₂ * |θ₁ - θ₂| +
      (a + b) / 2 * (θ₁ + θ₂) * |θ₁ - θ₂| ≤
      (radius a b (π - θ₁) / 2 + (a + b) * (θ₁ + θ₂)) * |θ₁ - θ₂| := by
    nlinarith [add_pos ha hb, abs_nonneg (θ₁ - θ₂), mul_nonneg (add_pos ha hb).le (mul_nonneg h10 (abs_nonneg (θ₁ - θ₂)))]
  linarith

/-- **2D boundary-layer convergence on the positive branch (eventually `s_n ≤ π`, `sin u_n ≥ 0`):**
For `a, b_n, c_n > 0` with `b_n → a`, `s_n → π`, `c_n → ∞`, and principal-box global minimizers
`(u_n, v_n) ∈ (-π, π]²` across ALL `(E_n, D_n)` trajectories:
`K → -a`, `|K + a| → 0`, `|K - Kstar a (b n) (s n)| → 0`, and even `c_n * |K - Kstar| → 0`
(`o(1 / c_n)`, improving the `O(1 / c_n)` bound of `T001_150.K_min_error_linear`). -/
theorem layer_K_below {a : ℝ} {b c s u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (hs' : Tendsto s atTop (𝓝 π))
    (hu : ∀ n, u n ∈ Set.Ioc (-π) π) (hv : ∀ n, v n ∈ Set.Ioc (-π) π)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (s n)) (u n) (v n))
    (hbr : ∀ᶠ n in atTop, s n ≤ π ∧ 0 ≤ sin (u n)) :
    Tendsto (fun n => K a (b n) (u n) (v n)) atTop (𝓝 (-a)) ∧
    Tendsto (fun n => |K a (b n) (u n) (v n) + a|) atTop (𝓝 0) ∧
    Tendsto (fun n => |K a (b n) (u n) (v n) - Kstar a (b n) (s n)|) atTop (𝓝 0) ∧
    Tendsto (fun n => c n * |K a (b n) (u n) (v n) - Kstar a (b n) (s n)|) atTop (𝓝 0) := by
  have hmc : ∀ᶠ n in atTop, min a (b n) < c n := by
    filter_upwards [hc'.eventually_gt_atTop a] with n hn
    exact lt_of_le_of_lt (min_le_left _ _) hn
  have hs_pos : ∀ᶠ n in atTop, π / 2 ≤ s n :=
    hs'.eventually (Ici_mem_nhds (by linarith [pi_pos]))
  have hmin_lim : Tendsto (fun n => min a (b n)) atTop (𝓝 a) := by
    simpa [min_self] using (tendsto_const_nhds (x := a)).min hb'
  have hmin_div : Tendsto (fun n => min a (b n) / c n) atTop (𝓝 0) :=
    hmin_lim.div_atTop hc'
  have harc_lim : Tendsto (fun n => arcsin (min a (b n) / c n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, arcsin_zero] using (continuous_arcsin.tendsto 0).comp hmin_div
  have hsum_lim : Tendsto (fun n => u n + v n) atTop (𝓝 π) := by
    have hgap : Tendsto (fun n => (u n + v n) - s n) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ harc_lim
      filter_upwards [hmc, hs_pos, hbr] with n hmc_n hs_n hbr_n
      obtain ⟨w, w0, w1, hsum, -⟩ := principal_min ha (hb n) hmc_n
        (by linarith [pi_pos]) hbr_n.1 (hu n) (hv n) hbr_n.2 (hm n)
      rw [hsum, show s n - w - s n = -w by ring, Real.norm_eq_abs, abs_neg, abs_of_nonneg w0]
      exact w1
    simpa using hgap.add hs'
  have hK_a : Tendsto (fun n => |K a (b n) (u n) (v n) + a|) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n =>
        |b n - a| / 2 + (a + b n) * (π - s n) + (a + b n) * arcsin (min a (b n) / c n))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => |b n - a| / 2) atTop (𝓝 0) := by
        simpa using ((hb'.sub_const a).abs).div_const 2
      have h2 : Tendsto (fun n => (a + b n) * (π - s n)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := a)).add hb').mul ((tendsto_const_nhds (x := π)).sub hs')
      have h3 : Tendsto (fun n => (a + b n) * arcsin (min a (b n) / c n)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := a)).add hb').mul harc_lim
      simpa using (h1.add h2).add h3
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hrhs
    filter_upwards [hmc, hs_pos, hbr] with n hmc_n hs_n hbr_n
    exact K_min_near_pi ha (hb n) hmc_n (by linarith [pi_pos]) hbr_n.1 (hu n) (hv n) hbr_n.2 (hm n)
  have hK_lim : Tendsto (fun n => K a (b n) (u n) (v n)) atTop (𝓝 (-a)) := by
    have h0 : Tendsto (fun n => K a (b n) (u n) (v n) + a) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hK_a)
    simpa using h0.sub_const a
  have ho_c : Tendsto (fun n => c n * |K a (b n) (u n) (v n) - Kstar a (b n) (s n)|) atTop (𝓝 0) := by
    have hR_lim : Tendsto (fun n => radius a (b n) (u n + v n)) atTop (𝓝 0) := by
      unfold radius
      have hcos : Tendsto (fun n => cos (u n + v n)) atTop (𝓝 (-1)) := by
        simpa [Function.comp_def, cos_pi] using (continuous_cos.tendsto π).comp hsum_lim
      have h1 : Tendsto (fun n => a ^ 2 + b n ^ 2 + 2 * a * b n * cos (u n + v n)) atTop (𝓝 0) := by
        have := ((tendsto_const_nhds (x := a ^ 2)).add (hb'.pow 2)).add
          (((tendsto_const_nhds (x := 2 * a)).mul hb').mul hcos)
        convert this using 1
        ring
      simpa [Function.comp_def, sqrt_zero] using (continuous_sqrt.tendsto 0).comp h1
    have hθ1_lim : Tendsto (fun n => π - (u n + v n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := π)).sub hsum_lim
    have hθ2_lim : Tendsto (fun n => π - s n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := π)).sub hs'
    have hupper : Tendsto (fun n =>
        (radius a (b n) (u n + v n) / 2 + (a + b n) * ((π - (u n + v n)) + (π - s n))) *
          (π / 2 * min a (b n))) atTop (𝓝 0) := by
      have hfac : Tendsto (fun n =>
          radius a (b n) (u n + v n) / 2 + (a + b n) * ((π - (u n + v n)) + (π - s n)))
          atTop (𝓝 0) := by
        simpa using (hR_lim.div_const 2).add
          (((tendsto_const_nhds (x := a)).add hb').mul (hθ1_lim.add hθ2_lim))
      simpa using hfac.mul ((tendsto_const_nhds (x := π / 2)).mul hmin_lim)
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (hc n).le (abs_nonneg _)) ?_ hupper
    filter_upwards [hmc, hs_pos, hbr,
      hsum_lim.eventually (Ici_mem_nhds (show π / 2 < π by linarith [pi_pos]))] with
      n hmc_n hs_n hbr_n hsum_n
    obtain ⟨w, w0, w1, hsum_w, -⟩ := principal_min ha (hb n) hmc_n
      (by linarith [pi_pos]) hbr_n.1 (hu n) (hv n) hbr_n.2 (hm n)
    have hKeq := (K_min_error ha (hb n) hmc_n (by linarith [pi_pos]) hbr_n.1
      (hu n) (hv n) hbr_n.2 (hm n)).1
    have hθ1_0 : 0 ≤ π - (u n + v n) := by linarith [hsum_w, w0, hbr_n.1]
    have hθ1_1 : π - (u n + v n) ≤ π / 2 := by linarith
    have hθ2_0 : 0 ≤ π - s n := by linarith [hbr_n.1]
    have hθ2_1 : π - s n ≤ π / 2 := by linarith
    have hdb := Kstar_near_pi_diff_bound ha (hb n) hθ1_0 hθ1_1 hθ2_0 hθ2_1
    rw [sub_sub_cancel, sub_sub_cancel] at hdb
    rw [hKeq]
    have hdiff_eq : |(π - (u n + v n)) - (π - s n)| = w := by
      rw [show (π - (u n + v n)) - (π - s n) = w by linarith [hsum_w], abs_of_nonneg w0]
    rw [hdiff_eq] at hdb
    have hw_lin : w ≤ π / 2 * (min a (b n) / c n) := by
      refine w1.trans ?_
      have hx0 : 0 ≤ min a (b n) / c n := div_nonneg (le_min ha.le (hb n).le) (hc n).le
      have hx1 : min a (b n) / c n ≤ 1 := (div_le_one (hc n)).mpr hmc_n.le
      have h1 := mul_le_sin (arcsin_nonneg.mpr hx0) (arcsin_le_pi_div_two (min a (b n) / c n))
      rw [sin_arcsin (by linarith) hx1] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ π / 2)
      have e : π / 2 * (2 / π * arcsin (min a (b n) / c n)) = arcsin (min a (b n) / c n) := by
        field_simp
      linarith
    have hcoeff_nn : 0 ≤ radius a (b n) (u n + v n) / 2 + (a + b n) * ((π - (u n + v n)) + (π - s n)) :=
      add_nonneg (div_nonneg (radius_nonneg ..) (by norm_num))
        (mul_nonneg (add_pos ha (hb n)).le (add_nonneg hθ1_0 hθ2_0))
    have hmul := mul_le_mul_of_nonneg_left (hdb.trans (mul_le_mul_of_nonneg_left hw_lin hcoeff_nn)) (hc n).le
    have hc_ne : c n ≠ 0 := (hc n).ne'
    refine hmul.trans (le_of_eq ?_)
    field_simp [hc_ne]
  have herr_0 : Tendsto (fun n => |K a (b n) (u n) (v n) - Kstar a (b n) (s n)|) atTop (𝓝 0) := by
    have := ho_c.div_atTop hc'
    refine this.congr' ?_
    filter_upwards with n
    rw [mul_div_cancel_left₀ _ (hc n).ne']
  exact ⟨hK_lim, hK_a, herr_0, ho_c⟩

/-- **2D boundary-layer convergence from above (eventually `s_n > π`, `s_n → π`):**
For `a, b_n, c_n > 0` with `b_n → a`, `c_n → ∞`, and principal-box global minimizers
`(u_n, v_n) ∈ (-π, π]²`, `sin u_n < 0` eventually, `K → +a` (opposite sign!),
`|K + a| → 2a`, `|K - Kstar(s_n - 2π)| = o(1 / c_n)`, while the unwrapped `|K - Kstar(s_n)| → 2a`. -/
theorem layer_K_above {a : ℝ} {b c s u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (hs' : Tendsto s atTop (𝓝 π))
    (hu : ∀ n, u n ∈ Set.Ioc (-π) π) (hv : ∀ n, v n ∈ Set.Ioc (-π) π)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (s n)) (u n) (v n))
    (hgt : ∀ᶠ n in atTop, π < s n) :
    (∀ᶠ n in atTop, sin (u n) < 0) ∧
    Tendsto (fun n => K a (b n) (u n) (v n)) atTop (𝓝 a) ∧
    Tendsto (fun n => |K a (b n) (u n) (v n) + a|) atTop (𝓝 (2 * a)) ∧
    Tendsto (fun n => |K a (b n) (u n) (v n) - Kstar a (b n) (s n - 2 * π)|) atTop (𝓝 0) ∧
    Tendsto (fun n => c n * |K a (b n) (u n) (v n) - Kstar a (b n) (s n - 2 * π)|) atTop (𝓝 0) ∧
    Tendsto (fun n => |K a (b n) (u n) (v n) - Kstar a (b n) (s n)|) atTop (𝓝 (2 * a)) := by
  have hs_lt2 : ∀ᶠ n in atTop, s n < 2 * π :=
    hs'.eventually (Iio_mem_nhds (by linarith [pi_pos]))
  have hmc : ∀ᶠ n in atTop, min a (b n) < c n := by
    filter_upwards [hc'.eventually_gt_atTop a] with n hn
    exact lt_of_le_of_lt (min_le_left _ _) hn
  have hm_wrap (n : ℕ) : IsGlobalMinimizer (reducedPotential a (b n) (c n) (s n - 2 * π)) (u n) (v n) := by
    have := min_shift (hm n) (-1)
    rwa [show s n + (-1 : ℤ) * (2 * π) = s n - 2 * π by push_cast; ring] at this
  have hsu_neg : ∀ᶠ n in atTop, sin (u n) < 0 := by
    filter_upwards [hgt, hs_lt2, hmc] with n hgt_n hlt_n hmc_n
    exact (K_min_error_neg ha (hb n) hmc_n (by linarith) (by linarith) (hu n) (hv n) (hm_wrap n)).1
  have hev : ∀ᶠ n in atTop, π < s n ∧ s n < 2 * π ∧ min a (b n) < c n :=
    hgt.and (hs_lt2.and hmc)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hneg_props (n : ℕ) :
      π < s (n + N) ∧ 0 ≤ sin (-u (n + N)) ∧
      -u (n + N) ∈ Set.Ioc (-π) π ∧ -v (n + N) ∈ Set.Ioc (-π) π := by
    obtain ⟨h1, h2, h3⟩ := hN (n + N) (Nat.le_add_left N n)
    have hneg := K_min_error_neg ha (hb (n + N)) h3 (by linarith) (by linarith)
      (hu (n + N)) (hv (n + N)) (hm_wrap (n + N))
    refine ⟨h1, by rw [sin_neg]; linarith [hneg.1],
      ⟨by linarith [hneg.2.2.1.2, pi_pos], by linarith [hneg.2.2.1.1]⟩,
      ⟨by linarith [hneg.2.2.2.1.2, pi_pos], by linarith [hneg.2.2.2.1.1]⟩⟩
  have hs_shift : Tendsto (fun n => 2 * π - s (n + N)) atTop (𝓝 π) := by
    have h1 := (tendsto_const_nhds (x := 2 * π)).sub (hs'.comp (tendsto_add_atTop_nat N))
    simpa [Function.comp_def, show (2 * π - π : ℝ) = π by ring] using h1
  have hm_neg (n : ℕ) :
      IsGlobalMinimizer (reducedPotential a (b (n + N)) (c (n + N)) (2 * π - s (n + N)))
        (-u (n + N)) (-v (n + N)) := by
    have := min_neg (hm_wrap (n + N))
    rwa [show -(s (n + N) - 2 * π) = 2 * π - s (n + N) by ring] at this
  have hbel := layer_K_below ha (fun n => hb (n + N)) (fun n => hc (n + N))
    (hb'.comp (tendsto_add_atTop_nat N)) (hc'.comp (tendsto_add_atTop_nat N))
    hs_shift
    (fun n => (hneg_props n).2.2.1) (fun n => (hneg_props n).2.2.2) hm_neg
    (Eventually.of_forall fun n => ⟨by linarith [(hneg_props n).1], (hneg_props n).2.1⟩)
  have hK_tail : Tendsto (fun n => K a (b (n + N)) (u (n + N)) (v (n + N))) atTop (𝓝 a) := by
    have := hbel.1.neg
    rw [neg_neg] at this
    exact this.congr fun n => by rw [K_neg, neg_neg]
  have hK_lim : Tendsto (fun n => K a (b n) (u n) (v n)) atTop (𝓝 a) :=
    (tendsto_add_atTop_iff_nat N).mp hK_tail
  have hKa : Tendsto (fun n => |K a (b n) (u n) (v n) + a|) atTop (𝓝 (2 * a)) := by
    have := (hK_lim.add_const a).abs
    simpa [show a + a = 2 * a by ring, abs_of_pos (by positivity : 0 < 2 * a)] using this
  have ho_tail : Tendsto (fun n =>
      c (n + N) * |K a (b (n + N)) (u (n + N)) (v (n + N)) -
        Kstar a (b (n + N)) (s (n + N) - 2 * π)|) atTop (𝓝 0) := by
    refine hbel.2.2.2.congr fun n => ?_
    have hK_eq : K a (b (n + N)) (-u (n + N)) (-v (n + N)) = -K a (b (n + N)) (u (n + N)) (v (n + N)) :=
      K_neg ..
    have hKs_eq : Kstar a (b (n + N)) (2 * π - s (n + N)) = -Kstar a (b (n + N)) (s (n + N) - 2 * π) := by
      rw [show 2 * π - s (n + N) = -(s (n + N) - 2 * π) by ring, Kstar_neg]
    rw [hK_eq, hKs_eq,
      show -K a (b (n + N)) (u (n + N)) (v (n + N)) - -Kstar a (b (n + N)) (s (n + N) - 2 * π) =
        -(K a (b (n + N)) (u (n + N)) (v (n + N)) - Kstar a (b (n + N)) (s (n + N) - 2 * π)) by ring,
      abs_neg]
  have ho_lim : Tendsto (fun n =>
      c n * |K a (b n) (u n) (v n) - Kstar a (b n) (s n - 2 * π)|) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat N).mp ho_tail
  have herr_lim : Tendsto (fun n =>
      |K a (b n) (u n) (v n) - Kstar a (b n) (s n - 2 * π)|) atTop (𝓝 0) := by
    have := ho_lim.div_atTop hc'
    refine this.congr' ?_
    filter_upwards with n
    rw [mul_div_cancel_left₀ _ (hc n).ne']
  have hKstar_unwrapped : Tendsto (fun n => Kstar a (b n) (s n)) atTop (𝓝 (-a)) := by
    unfold Kstar
    have hs2 : Tendsto (fun n => sin (s n / 2)) atTop (𝓝 1) := by
      simpa [Function.comp_def, sin_pi_div_two] using
        (continuous_sin.tendsto (π / 2)).comp (hs'.div_const 2)
    have hc2 : Tendsto (fun n => cos (s n / 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def, cos_pi_div_two] using
        (continuous_cos.tendsto (π / 2)).comp (hs'.div_const 2)
    have hR : Tendsto (fun n => radius a (b n) (s n)) atTop (𝓝 0) := by
      unfold radius
      have hcos : Tendsto (fun n => cos (s n)) atTop (𝓝 (-1)) := by
        simpa [Function.comp_def, cos_pi] using (continuous_cos.tendsto π).comp hs'
      have h1 : Tendsto (fun n => a ^ 2 + b n ^ 2 + 2 * a * b n * cos (s n)) atTop (𝓝 0) := by
        have := ((tendsto_const_nhds (x := a ^ 2)).add (hb'.pow 2)).add
          (((tendsto_const_nhds (x := 2 * a)).mul hb').mul hcos)
        convert this using 1; ring
      simpa [Function.comp_def, sqrt_zero] using (continuous_sqrt.tendsto 0).comp h1
    have hnum : Tendsto (fun n =>
        -(sin (s n / 2) * ((a + b n) ^ 2 + 4 * a * b n * cos (s n / 2) ^ 2)))
        atTop (𝓝 (-(1 * ((a + a) ^ 2 + 4 * a * a * 0 ^ 2)))) :=
      (hs2.mul ((((tendsto_const_nhds (x := a)).add hb').pow 2).add
        ((((tendsto_const_nhds (x := 4 * a)).mul hb').mul (hc2.pow 2))))).neg
    have hden : Tendsto (fun n => 2 * (a + b n + radius a (b n) (s n) * cos (s n / 2)))
        atTop (𝓝 (2 * (a + a + 0 * 0))) :=
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        (((tendsto_const_nhds (x := a)).add hb').add (hR.mul hc2))
    have hq := hnum.div hden (by positivity)
    convert hq using 2
    field_simp [ha.ne']
    ring
  have hunwrap_diff : Tendsto (fun n => |K a (b n) (u n) (v n) - Kstar a (b n) (s n)|) atTop (𝓝 (2 * a)) := by
    have := (hK_lim.sub hKstar_unwrapped).abs
    simpa [show a - -a = 2 * a by ring, abs_of_pos (by positivity : 0 < 2 * a)] using this
  exact ⟨hsu_neg, hK_lim, hKa, herr_lim, ho_lim, hunwrap_diff⟩

/-- **Bifurcation at `s_n = π` in the large-`E` regime (`a, b_n, c_n > 0`, `b_n → a`, `E_n ≥ b_n / a` eventually):**
Without any sign condition on `sin u_n`, every principal-box global minimizer `(u_n, v_n) ∈ (-π, π]²`
has `K = -(a + b_n) / 2 = Kstar a (b_n) π` eventually, hence `K → -a` unconditionally. -/
theorem layer_K_pi_large_E {a : ℝ} {b c u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a))
    (hu : ∀ n, u n ∈ Set.Ioc (-π) π) (hv : ∀ n, v n ∈ Set.Ioc (-π) π)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) π) (u n) (v n))
    (hE : ∀ᶠ n in atTop, b n / a ≤ layerE a (b n) (c n)) :
    (∀ᶠ n in atTop, K a (b n) (u n) (v n) = -(a + b n) / 2 ∧
      K a (b n) (u n) (v n) = Kstar a (b n) π) ∧
    Tendsto (fun n => K a (b n) (u n) (v n)) atTop (𝓝 (-a)) := by
  have hev : ∀ᶠ n in atTop, K a (b n) (u n) (v n) = -(a + b n) / 2 ∧
      K a (b n) (u n) (v n) = Kstar a (b n) π := by
    filter_upwards [hE] with n hEn
    have hab_le : a * b n ≤ c n * |b n - a| := by
      unfold layerE at hEn
      rw [div_le_div_iff₀ ha (sq_pos_of_pos ha)] at hEn
      have : a * (a * b n) ≤ a * (c n * |b n - a|) := by nlinarith
      exact le_of_mul_le_mul_left this ha
    have hm_npi : IsGlobalMinimizer (reducedPotential a (b n) (c n) (-π)) (u n) (v n) := by
      have := min_shift (hm n) (-1)
      rwa [show π + (-1 : ℤ) * (2 * π) = -π by push_cast; ring] at this
    have hK := (K_min_neg_pi_box_mismatch ha (hb n) (hc n) hab_le (hu n) (hv n) hm_npi).1
    exact ⟨hK, by rw [hK, Kstar_pi ha (hb n)]⟩
  refine ⟨hev, ?_⟩
  have hlim : Tendsto (fun n => -(a + b n) / 2) atTop (𝓝 (-a)) := by
    have := (((tendsto_const_nhds (x := a)).add hb').neg).div_const 2
    convert this using 1; ring
  exact hlim.congr' (hev.mono fun n hn => hn.1.symm)

/-- **Bifurcation at `s_n = π` in the small-`E` regime (`a, b_n, c_n > 0`, `b_n → a`, `c_n → ∞`, `E_n < b_n / a` eventually):**
Both mirror branches of global minimizers exist in `(-π, π]²`, giving sequences with `K → -a` and `K → +a`. -/
theorem layer_K_pi_small_E_bifurcation {a : ℝ} {b c : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (hE : ∀ᶠ n in atTop, layerE a (b n) (c n) < b n / a) :
    ∃ (u₁ v₁ u₂ v₂ : ℕ → ℝ),
      (∀ n, u₁ n ∈ Set.Ioc (-π) π ∧ v₁ n ∈ Set.Ioc (-π) π ∧
        IsGlobalMinimizer (reducedPotential a (b n) (c n) π) (u₁ n) (v₁ n)) ∧
      (∀ n, u₂ n ∈ Set.Ioc (-π) π ∧ v₂ n ∈ Set.Ioc (-π) π ∧
        IsGlobalMinimizer (reducedPotential a (b n) (c n) π) (u₂ n) (v₂ n)) ∧
      Tendsto (fun n => K a (b n) (u₁ n) (v₁ n)) atTop (𝓝 (-a)) ∧
      Tendsto (fun n => K a (b n) (u₂ n) (v₂ n)) atTop (𝓝 a) := by
  have hlo : ∀ᶠ n in atTop, a * b n < c n * (a + b n) := by
    filter_upwards [hc'.eventually_gt_atTop a] with n hn
    nlinarith [hb n]
  have hboth : ∀ᶠ n in atTop, a * b n < c n * (a + b n) ∧ c n * |b n - a| < a * b n := by
    filter_upwards [hlo, hE] with n h1 h2
    refine ⟨h1, ?_⟩
    unfold layerE at h2
    rw [div_lt_div_iff₀ (sq_pos_of_pos ha) ha] at h2
    nlinarith
  have hchoice : ∀ n, ∃ p : (ℝ × ℝ) × (ℝ × ℝ),
      p.1.1 ∈ Set.Ioc (-π) π ∧ p.1.2 ∈ Set.Ioc (-π) π ∧
      p.2.1 ∈ Set.Ioc (-π) π ∧ p.2.2 ∈ Set.Ioc (-π) π ∧
      IsGlobalMinimizer (reducedPotential a (b n) (c n) π) p.1.1 p.1.2 ∧
      IsGlobalMinimizer (reducedPotential a (b n) (c n) π) p.2.1 p.2.2 ∧
      ((a * b n < c n * (a + b n) ∧ c n * |b n - a| < a * b n) →
        0 ≤ sin p.1.1 ∧ p.2.1 = -p.1.1 ∧ p.2.2 = -p.1.2) := by
    intro n
    by_cases hcond : a * b n < c n * (a + b n) ∧ c n * |b n - a| < a * b n
    · obtain ⟨u, v, hu, hv, hmu, hmn, -, -, -⟩ := K_pi_mirror_pair ha (hb n) (hc n) hcond.1 hcond.2
      refine ⟨((u, v), (-u, -v)),
        ⟨by linarith [hu.1, pi_pos], hu.2.le⟩, ⟨by linarith [hv.1, pi_pos], hv.2.le⟩,
        ⟨by linarith [hu.2], by linarith [hu.1, pi_pos]⟩,
        ⟨by linarith [hv.2], by linarith [hv.1, pi_pos]⟩,
        hmu, hmn, fun _ => ⟨(sin_pos_of_pos_of_lt_pi hu.1 hu.2).le, rfl, rfl⟩⟩
    · obtain ⟨u, v, hu, hv, hm⟩ := exists_min_Ioc_pi a (b n) (c n) π
      exact ⟨((u, v), (u, v)), hu, hv, hu, hv, hm, hm, fun h => absurd h hcond⟩
  choose p hp using hchoice
  refine ⟨fun n => (p n).1.1, fun n => (p n).1.2, fun n => (p n).2.1, fun n => (p n).2.2,
    fun n => ⟨(hp n).1, (hp n).2.1, (hp n).2.2.2.2.1⟩,
    fun n => ⟨(hp n).2.2.1, (hp n).2.2.2.1, (hp n).2.2.2.2.2.1⟩, ?_, ?_⟩
  · have hbr : ∀ᶠ n in atTop, (π : ℝ) ≤ π ∧ 0 ≤ sin (p n).1.1 := by
      filter_upwards [hboth] with n hn
      exact ⟨le_rfl, ((hp n).2.2.2.2.2.2 hn).1⟩
    exact (layer_K_below ha hb hc hb' hc' tendsto_const_nhds
      (fun n => (hp n).1) (fun n => (hp n).2.1) (fun n => (hp n).2.2.2.2.1) hbr).1
  · have h1 := (layer_K_below ha hb hc hb' hc' tendsto_const_nhds
      (fun n => (hp n).1) (fun n => (hp n).2.1) (fun n => (hp n).2.2.2.2.1)
      (hboth.mono fun n hn => ⟨le_rfl, ((hp n).2.2.2.2.2.2 hn).1⟩)).1.neg
    rw [neg_neg] at h1
    refine h1.congr' ?_
    filter_upwards [hboth] with n hn
    obtain ⟨-, e1, e2⟩ := (hp n).2.2.2.2.2.2 hn
    rw [e1, e2, K_neg]

/-- **Universal cluster-point classification on the principal box `(-π, π]²`:**
For any `a > 0` and unconstrained sequences `b_n > 0`, `c_n > 0`, `s_n` with `b_n → a`, `s_n → π`,
`c_n → ∞` and any global minimizers `(u_n, v_n) ∈ (-π, π]²`, every cluster point of
`K(a, b_n, u_n, v_n)` lies in `{-a, +a}`. -/
theorem layer_K_cluster_subset {a L : ℝ} {b c s u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (hs' : Tendsto s atTop (𝓝 π))
    (hu : ∀ n, u n ∈ Set.Ioc (-π) π) (hv : ∀ n, v n ∈ Set.Ioc (-π) π)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (s n)) (u n) (v n))
    (hL : MapClusterPt L atTop (fun n => K a (b n) (u n) (v n))) :
    L = -a ∨ L = a := by
  obtain ⟨φ, hφ, hlim⟩ := hL.tendsto_subseq
  have hφ' : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hcases : (∃ᶠ n in atTop, s (φ n) ≤ π ∧ 0 ≤ sin (u (φ n))) ∨
      (∃ᶠ n in atTop, π < s (φ n)) ∨ (∃ᶠ n in atTop, s (φ n) ≤ π ∧ sin (u (φ n)) < 0) := by
    by_contra hnone
    rw [not_or, not_or, Filter.not_frequently, Filter.not_frequently, Filter.not_frequently] at hnone
    obtain ⟨h1, h2, h3⟩ := hnone
    obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and h3)).exists
    rcases le_or_gt (s (φ n)) π with hle | hgt
    · rcases le_or_gt 0 (sin (u (φ n))) with hsu | hsu
      · exact hn1 ⟨hle, hsu⟩
      · exact hn3 ⟨hle, hsu⟩
    · exact hn2 hgt
  rcases hcases with h1 | h2 | h3
  · obtain ⟨ψ, hψ, hψ_mem⟩ := Filter.extraction_of_frequently_atTop h1
    let f := φ ∘ ψ
    have hf : Tendsto f atTop atTop := hφ'.comp hψ.tendsto_atTop
    have hbel := (layer_K_below ha (fun n => hb (f n)) (fun n => hc (f n))
      (hb'.comp hf) (hc'.comp hf) (hs'.comp hf) (fun n => hu (f n)) (fun n => hv (f n))
      (fun n => hm (f n)) (Eventually.of_forall hψ_mem)).1
    exact Or.inl (tendsto_nhds_unique (hlim.comp hψ.tendsto_atTop) hbel)
  · obtain ⟨ψ, hψ, hψ_mem⟩ := Filter.extraction_of_frequently_atTop h2
    let f := φ ∘ ψ
    have hf : Tendsto f atTop atTop := hφ'.comp hψ.tendsto_atTop
    have hab := (layer_K_above ha (fun n => hb (f n)) (fun n => hc (f n))
      (hb'.comp hf) (hc'.comp hf) (hs'.comp hf) (fun n => hu (f n)) (fun n => hv (f n))
      (fun n => hm (f n)) (Eventually.of_forall hψ_mem)).2.1
    exact Or.inr (tendsto_nhds_unique (hlim.comp hψ.tendsto_atTop) hab)
  · obtain ⟨ψ, hψ, hψ_mem⟩ := Filter.extraction_of_frequently_atTop h3
    let f := φ ∘ ψ
    have hf : Tendsto f atTop atTop := hφ'.comp hψ.tendsto_atTop
    have hs_pos : ∀ᶠ n in atTop, 0 < s (f n) :=
      (hs'.comp hf).eventually (Ioi_mem_nhds pi_pos)
    have hpi : ∀ᶠ n in atTop, s (f n) = π := by
      filter_upwards [hs_pos] with n hn
      rcases (hψ_mem n).1.eq_or_lt with he | hlt
      · exact he
      · exfalso
        have hpos := sin_min_pos ha (hb (f n)) (hc (f n)) hn hlt (hm (f n))
        have hneg : sin (u (f n)) < 0 := (hψ_mem n).2
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp hpi
    have hneg_mem (n : ℕ) : -u (f (n + N)) ∈ Set.Ioc (-π) π ∧ -v (f (n + N)) ∈ Set.Ioc (-π) π ∧
        0 ≤ sin (-u (f (n + N))) := by
      have hsu : sin (u (f (n + N))) < 0 := (hψ_mem (n + N)).2
      have hab_eq := (stationary_of_min (hm (f (n + N)))).1.trans
        (stationary_of_min (hm (f (n + N)))).2.symm
      have hsv : sin (v (f (n + N))) < 0 :=
        neg_of_mul_neg_right (hab_eq ▸ mul_neg_of_pos_of_neg ha hsu) (hb (f (n + N))).le
      have hu_lt : u (f (n + N)) < 0 := by
        by_contra hge
        have := sin_nonneg_of_mem_Icc ⟨not_lt.mp hge, (hu (f (n + N))).2⟩; linarith
      have hv_lt : v (f (n + N)) < 0 := by
        by_contra hge
        have := sin_nonneg_of_mem_Icc ⟨not_lt.mp hge, (hv (f (n + N))).2⟩; linarith
      refine ⟨⟨by linarith [pi_pos], by linarith [(hu (f (n + N))).1]⟩,
        ⟨by linarith [pi_pos], by linarith [(hv (f (n + N))).1]⟩,
        by rw [sin_neg]; linarith⟩
    have hbel := (layer_K_below ha (fun n => hb (f (n + N))) (fun n => hc (f (n + N)))
      (hb'.comp (hf.comp (tendsto_add_atTop_nat N)))
      (hc'.comp (hf.comp (tendsto_add_atTop_nat N)))
      tendsto_const_nhds
      (fun n => (hneg_mem n).1) (fun n => (hneg_mem n).2.1)
      (fun n => by
        have h1 := hm (f (n + N))
        rw [hN (n + N) (Nat.le_add_left N n)] at h1
        have h2 := min_shift (min_neg h1) 1
        rwa [show -π + (1 : ℤ) * (2 * π) = π by push_cast; ring] at h2)
      (Eventually.of_forall fun n => ⟨le_rfl, (hneg_mem n).2.2⟩)).1
    have hlim_a : Tendsto (fun n => K a (b (f (n + N))) (u (f (n + N))) (v (f (n + N))))
        atTop (𝓝 a) := by
      have := hbel.neg
      rw [neg_neg] at this
      exact this.congr fun n => by rw [K_neg, neg_neg]
    exact Or.inr (tendsto_nhds_unique ((hlim.comp hψ.tendsto_atTop).comp (tendsto_add_atTop_nat N)) hlim_a)

/-- **General `2π`-shifted lift classification in the 2D boundary layer:**
For `a, b_n, c_n > 0` with `b_n → a`, `s_n → π`, `c_n → ∞`, principal-box global minimizers
`(u_n, v_n) ∈ (-π, π]²`, and eventually `s_n ≤ π, sin u_n ≥ 0`:
- If `j_n - k_n` is even eventually, `K(u_n + 2π j_n, v_n + 2π k_n) → -a`.
- If `j_n - k_n` is odd and `b_n = a` eventually, the denominator `cos = 0` eventually (totalized `K = 0`).
- If `j_n - k_n` is odd and `b_n ≠ a` eventually, `K(u_n + 2π j_n, v_n + 2π k_n) → +a` (flips sign!). -/
theorem layer_K_general_lift {a : ℝ} {b c s u v : ℕ → ℝ} {j k : ℕ → ℤ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hb' : Tendsto b atTop (𝓝 a)) (hc' : Tendsto c atTop atTop)
    (hs' : Tendsto s atTop (𝓝 π))
    (hu : ∀ n, u n ∈ Set.Ioc (-π) π) (hv : ∀ n, v n ∈ Set.Ioc (-π) π)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (s n)) (u n) (v n))
    (hbr : ∀ᶠ n in atTop, s n ≤ π ∧ 0 ≤ sin (u n)) :
    ((∀ᶠ n in atTop, Even (j n - k n)) →
      Tendsto (fun n => K a (b n) (u n + j n * (2 * π)) (v n + k n * (2 * π))) atTop (𝓝 (-a))) ∧
    ((∀ᶠ n in atTop, Odd (j n - k n) ∧ b n = a) →
      ∀ᶠ n in atTop,
        cos (((u n + j n * (2 * π)) - (v n + k n * (2 * π))) / 4) = 0 ∧
        K a (b n) (u n + j n * (2 * π)) (v n + k n * (2 * π)) = 0) ∧
    ((∀ᶠ n in atTop, Odd (j n - k n) ∧ b n ≠ a) →
      Tendsto (fun n => K a (b n) (u n + j n * (2 * π)) (v n + k n * (2 * π))) atTop (𝓝 a)) := by
  have hbel := (layer_K_below ha hb hc hb' hc' hs' hu hv hm hbr).1
  refine ⟨?_, ?_, ?_⟩
  · intro hev
    exact hbel.congr' (hev.mono fun n hn => (K_shift_even a (b n) (u n) (v n) hn).symm)
  · intro hodd_eq
    filter_upwards [hodd_eq] with n ⟨ho, heq⟩
    have hcos0 : cos (((u n + j n * (2 * π)) - (v n + k n * (2 * π))) / 4) = 0 :=
      (min_cos_quarter_eq_zero_iff ha (hb n) (hc n) (hu n) (hv n) (hm n) (j n) (k n)).mpr
        ⟨ho, Or.inl heq.symm⟩
    refine ⟨hcos0, ?_⟩
    unfold K
    rw [hcos0, mul_zero, div_zero]
  · intro hodd_ne
    have hmc : ∀ᶠ n in atTop, min a (b n) < c n := by
      filter_upwards [hc'.eventually_gt_atTop a] with n hn
      exact lt_of_le_of_lt (min_le_left _ _) hn
    have hs_pos : ∀ᶠ n in atTop, π / 2 ≤ s n :=
      hs'.eventually (Ici_mem_nhds (by linarith [pi_pos]))
    have hmin_lim : Tendsto (fun n => min a (b n)) atTop (𝓝 a) := by
      simpa [min_self] using (tendsto_const_nhds (x := a)).min hb'
    have harc_lim : Tendsto (fun n => arcsin (min a (b n) / c n)) atTop (𝓝 0) := by
      simpa [Function.comp_def, arcsin_zero] using
        (continuous_arcsin.tendsto 0).comp (hmin_lim.div_atTop hc')
    have hsum_lim : Tendsto (fun n => u n + v n) atTop (𝓝 π) := by
      have hgap : Tendsto (fun n => (u n + v n) - s n) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ harc_lim
        filter_upwards [hmc, hs_pos, hbr] with n hmc_n hs_n hbr_n
        obtain ⟨w, w0, w1, hsum, -⟩ := principal_min ha (hb n) hmc_n
          (by linarith [pi_pos]) hbr_n.1 (hu n) (hv n) hbr_n.2 (hm n)
        rw [hsum, show s n - w - s n = -w by ring, Real.norm_eq_abs, abs_neg, abs_of_nonneg w0]
        exact w1
      simpa using hgap.add hs'
    have hR_lim : Tendsto (fun n => radius a (b n) (u n + v n)) atTop (𝓝 0) := by
      unfold radius
      have hcos : Tendsto (fun n => cos (u n + v n)) atTop (𝓝 (-1)) := by
        simpa [Function.comp_def, cos_pi] using (continuous_cos.tendsto π).comp hsum_lim
      have h1 : Tendsto (fun n => a ^ 2 + b n ^ 2 + 2 * a * b n * cos (u n + v n)) atTop (𝓝 0) := by
        have := ((tendsto_const_nhds (x := a ^ 2)).add (hb'.pow 2)).add
          (((tendsto_const_nhds (x := 2 * a)).mul hb').mul hcos)
        convert this using 1; ring
      simpa [Function.comp_def, sqrt_zero] using (continuous_sqrt.tendsto 0).comp h1
    have hlim_rhs : Tendsto (fun n =>
        (a + b n + radius a (b n) (u n + v n) * cos ((u n + v n) / 2)) /
          (2 * sin ((u n + v n) / 2))) atTop (𝓝 a) := by
      have hs2 : Tendsto (fun n => sin ((u n + v n) / 2)) atTop (𝓝 1) := by
        simpa [Function.comp_def, sin_pi_div_two] using
          (continuous_sin.tendsto (π / 2)).comp (hsum_lim.div_const 2)
      have hc2 : Tendsto (fun n => cos ((u n + v n) / 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, cos_pi_div_two] using
          (continuous_cos.tendsto (π / 2)).comp (hsum_lim.div_const 2)
      have hnum := ((tendsto_const_nhds (x := a)).add hb').add (hR_lim.mul hc2)
      have hden := (tendsto_const_nhds (x := (2 : ℝ))).mul hs2
      have := hnum.div hden (by norm_num)
      convert this using 1; ring
    refine hlim_rhs.congr' ?_
    filter_upwards [hodd_ne, hsum_lim.eventually (Ioi_mem_nhds (by positivity : (0 : ℝ) < π))] with
      n ⟨ho, hne⟩ hsum_pos
    have hbox := principal_box_all_c ha (hb n) (hc n) (hu n) (hv n) (hm n)
    have htabs : |u n + v n| ≤ π := abs_le.mpr ⟨hbox.1.1.le, hbox.1.2⟩
    have hsin_ne : sin ((u n + v n) / 2) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hbox.1.2, pi_pos])).ne'
    have hst := (stationary_of_min (hm n)).1.trans (stationary_of_min (hm n)).2.symm
    have hmax := ((global_min_iff_envelope ..).mp (hm n)).1
    exact (K_odd_constrained ha (hb n) htabs rfl hst hmax (Ne.symm hne) hsin_ne ho).2.symm

/-- Reduced 2D boundary-layer objective `F(E, D, y) = √(E² + y²) - (y - D)² / 2` on `y ≥ 0`. -/
def layerObj (E D y : ℝ) : ℝ := √(E ^ 2 + y ^ 2) - (y - D) ^ 2 / 2

/-- For every `E ≥ 0, D ≥ 0`, `layerObj E D` has a unique global maximizer on `[0, ∞)`. -/
theorem existsUnique_layerObj_max {E D : ℝ} (hE : 0 ≤ E) (hD : 0 ≤ D) :
    ∃! x, 0 ≤ x ∧ ∀ y, 0 ≤ y → layerObj E D y ≤ layerObj E D x := by
  have hcont : Continuous (layerObj E D) := by unfold layerObj; fun_prop
  obtain ⟨x, hx, hxmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : (0 : ℝ) ≤ D + 2)) hcont.continuousOn
  have hglobal : ∀ y, 0 ≤ y → layerObj E D y ≤ layerObj E D x := by
    intro y hy
    by_cases hle : y ≤ D + 2
    · exact isMaxOn_iff.mp hxmax y ⟨hy, hle⟩
    · have hlt : D + 2 < y := not_le.mp hle
      have hcomp : layerObj E D y < layerObj E D D := by
        unfold layerObj
        have hR : √(E ^ 2 + y ^ 2) ≤ √(E ^ 2 + D ^ 2) + (y - D) := by
          refine le_of_pow_le_pow_left₀ two_ne_zero
            (by linarith [sqrt_nonneg (E ^ 2 + D ^ 2)]) ?_
          rw [sq_sqrt (by positivity), add_sq, sq_sqrt (by positivity)]
          have h1 : D ≤ √(E ^ 2 + D ^ 2) :=
            (Real.le_sqrt hD (by positivity)).mpr (by nlinarith [sq_nonneg E])
          nlinarith
        nlinarith
      exact hcomp.le.trans (isMaxOn_iff.mp hxmax D ⟨hD, by linarith⟩)
  refine ⟨x, ⟨hx.1, hglobal⟩, ?_⟩
  intro z ⟨hz0, hzmax⟩
  have hderiv : ∀ y, 0 < y → HasDerivAt (layerObj E D) (y / √(E ^ 2 + y ^ 2) - (y - D)) y := by
    intro y hy
    have hsq_pos : 0 < E ^ 2 + y ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => E ^ 2 + t ^ 2) (2 * y) y :=
      ((hasDerivAt_const y (E ^ 2)).add ((hasDerivAt_id' y).pow 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => √(E ^ 2 + t ^ 2)) (y / √(E ^ 2 + y ^ 2)) y := by
      refine (h1.sqrt hsq_pos.ne').congr_deriv ?_
      field_simp [(sqrt_pos.mpr hsq_pos).ne']
    have h3 : HasDerivAt (fun t : ℝ => (t - D) ^ 2 / 2) (y - D) y := by
      have ha' : HasDerivAt (fun t : ℝ => t - D) 1 y := by
        simpa using (hasDerivAt_id' y).sub_const D
      exact ((ha'.pow 2).div_const 2).congr_deriv (by ring)
    exact h2.sub h3
  have hcrit : ∀ w, 0 ≤ w → (∀ y, 0 ≤ y → layerObj E D y ≤ layerObj E D w) →
      (w = 0 ∧ D = 0 ∧ 1 ≤ E) ∨ (0 < w ∧ w / √(E ^ 2 + w ^ 2) = w - D ∧ 1 ≤ √(E ^ 2 + w ^ 2)) := by
    intro w hw0 hwmax
    by_cases hw : w = 0
    · left
      subst hw
      have hD0 : D = 0 := by
        by_contra hne
        have hDp : 0 < D := lt_of_le_of_ne hD (Ne.symm hne)
        have hcomp := hwmax (min D 1) (by positivity)
        unfold layerObj at hcomp
        have hR : √(E ^ 2 + 0 ^ 2) ≤ √(E ^ 2 + (min D 1) ^ 2) :=
          sqrt_le_sqrt (by nlinarith [sq_nonneg (min D 1)])
        have hm : 0 < min D 1 := lt_min hDp one_pos
        have hleD : min D 1 ≤ D := min_le_left _ _
        have hquad : (min D 1 - D) ^ 2 < (0 - D) ^ 2 := by
          have : (0 - D) ^ 2 - (min D 1 - D) ^ 2 = min D 1 * (2 * D - min D 1) := by ring
          nlinarith [mul_pos hm (show 0 < 2 * D - min D 1 by linarith)]
        have hq2 : (min D 1 - D) ^ 2 / 2 < (0 - D) ^ 2 / 2 := div_lt_div_of_pos_right hquad two_pos
        have hlt_sub : √(E ^ 2 + 0 ^ 2) - (0 - D) ^ 2 / 2 <
            √(E ^ 2 + (min D 1) ^ 2) - (min D 1 - D) ^ 2 / 2 := by
          rw [sub_eq_add_neg, sub_eq_add_neg]
          exact add_lt_add_of_le_of_lt hR (neg_lt_neg hq2)
        exact not_le_of_gt hlt_sub hcomp
      subst hD0
      have hE1 : 1 ≤ E := by
        by_contra hlt
        have hE_lt : E < 1 := not_le.mp hlt
        let y0 : ℝ := √(1 - E ^ 2) / 2
        have h1mE : 0 < 1 - E ^ 2 := by nlinarith
        have hy0 : 0 < y0 := by positivity
        have hcomp := hwmax y0 hy0.le
        unfold layerObj at hcomp
        simp only [zero_pow two_ne_zero, add_zero, sub_zero, sqrt_sq hE] at hcomp
        have hRgt : E + y0 ^ 2 / 2 < √(E ^ 2 + y0 ^ 2) := by
          refine lt_sqrt_of_sq_lt ?_
          have hy0_sq : y0 ^ 2 = (1 - E ^ 2) / 4 := by
            dsimp [y0]; rw [div_pow, sq_sqrt h1mE.le]; norm_num
          have h1 : E + y0 ^ 2 / 4 < 1 := by nlinarith [sq_nonneg E, hy0_sq]
          have h2 : (E + y0 ^ 2 / 2) ^ 2 - (E ^ 2 + y0 ^ 2) = y0 ^ 2 * (E + y0 ^ 2 / 4 - 1) := by ring
          nlinarith [sq_pos_of_pos hy0, h1, h2]
        linarith
      exact ⟨rfl, rfl, hE1⟩
    · right
      have hwp : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw)
      have hloc : IsLocalMax (layerObj E D) w := by
        filter_upwards [Ioi_mem_nhds hwp] with y hy
        exact hwmax y hy.le
      have hdz : w / √(E ^ 2 + w ^ 2) - (w - D) = 0 :=
        (hderiv w hwp).deriv.symm.trans hloc.deriv_eq_zero
      have heq : w / √(E ^ 2 + w ^ 2) = w - D := sub_eq_zero.mp hdz
      have hRge1 : 1 ≤ √(E ^ 2 + w ^ 2) := by
        have hRpos : 0 < √(E ^ 2 + w ^ 2) := by positivity
        have hle : w / √(E ^ 2 + w ^ 2) ≤ w := by linarith
        exact (div_le_iff₀ hRpos).mp hle |> fun h1 => by nlinarith
      exact ⟨hwp, heq, hRge1⟩
  rcases hcrit x hx.1 hglobal with ⟨rfl, rfl, hE1⟩ | ⟨hxp, hxe, hxR⟩ <;>
    rcases hcrit z hz0 hzmax with ⟨rfl, hD0', hE1'⟩ | ⟨hzp, hze, hzR⟩
  · rfl
  · exfalso
    have hRgt : 1 < √(E ^ 2 + z ^ 2) := by
      have : 1 < E ^ 2 + z ^ 2 := by nlinarith [sq_pos_of_pos hzp]
      exact (lt_sqrt zero_le_one).mpr (by linarith)
    have hlt : z / √(E ^ 2 + z ^ 2) < z := div_lt_self hzp hRgt
    linarith
  · exfalso
    rw [hD0', sub_zero] at hxe
    have hRgt : 1 < √(E ^ 2 + x ^ 2) := by
      have : 1 < E ^ 2 + x ^ 2 := by nlinarith [sq_pos_of_pos hxp]
      exact (lt_sqrt zero_le_one).mpr (by linarith)
    have hlt : x / √(E ^ 2 + x ^ 2) < x := div_lt_self hxp hRgt
    linarith
  · by_contra hne
    have strict_h : ∀ {u1 u2 : ℝ}, 0 < u1 → u1 < u2 → 1 ≤ √(E ^ 2 + u1 ^ 2) →
        u1 - u1 / √(E ^ 2 + u1 ^ 2) < u2 - u2 / √(E ^ 2 + u2 ^ 2) := by
      intro u1 u2 hu1 hlt hR1
      set R1 := √(E ^ 2 + u1 ^ 2)
      set R2 := √(E ^ 2 + u2 ^ 2)
      have hsum1 : 0 < E ^ 2 + u1 ^ 2 := by nlinarith [sq_nonneg E, sq_pos_of_pos hu1]
      have hsum2 : 0 < E ^ 2 + u2 ^ 2 := by nlinarith [sq_nonneg E, sq_pos_of_pos (hu1.trans hlt)]
      have hR1_sq : R1 ^ 2 = E ^ 2 + u1 ^ 2 := sq_sqrt hsum1.le
      have hR2_sq : R2 ^ 2 = E ^ 2 + u2 ^ 2 := sq_sqrt hsum2.le
      have hR1_lt_R2 : R1 < R2 := sqrt_lt_sqrt hsum1.le (by nlinarith)
      have hR1_pos : 0 < R1 := sqrt_pos.mpr hsum1
      have hR2_pos : 0 < R2 := sqrt_pos.mpr hsum2
      have hR2_gt1 : 1 < R2 := hR1.trans_lt hR1_lt_R2
      have hdenom : 0 < R1 * R2 * (u2 * R1 + u1 * R2) :=
        mul_pos (mul_pos hR1_pos hR2_pos) (add_pos (mul_pos (hu1.trans hlt) hR1_pos) (mul_pos hu1 hR2_pos))
      have hid : (u2 / R2 - u1 / R1) * (R1 * R2 * (u2 * R1 + u1 * R2)) =
          E ^ 2 * (u2 - u1) * (u2 + u1) := by
        have h1 : (u2 / R2 - u1 / R1) * (R1 * R2) = u2 * R1 - u1 * R2 := by
          field_simp [hR1_pos.ne', hR2_pos.ne']
        calc (u2 / R2 - u1 / R1) * (R1 * R2 * (u2 * R1 + u1 * R2))
            = ((u2 / R2 - u1 / R1) * (R1 * R2)) * (u2 * R1 + u1 * R2) := by ring
          _ = (u2 * R1 - u1 * R2) * (u2 * R1 + u1 * R2) := by rw [h1]
          _ = u2 ^ 2 * R1 ^ 2 - u1 ^ 2 * R2 ^ 2 := by ring
          _ = E ^ 2 * (u2 - u1) * (u2 + u1) := by rw [hR1_sq, hR2_sq]; ring
      have hlt_num : E ^ 2 * (u2 + u1) < R1 * R2 * (u2 * R1 + u1 * R2) := by
        have h1 : E ^ 2 ≤ R1 ^ 2 := by nlinarith [sq_nonneg u1]
        have h2 : E ^ 2 ≤ R2 ^ 2 := by nlinarith [sq_nonneg u2]
        have h3 : E ^ 2 * u2 < R1 ^ 2 * R2 * u2 := by
          rcases hE.eq_or_lt with rfl | hEp
          · simp only [zero_pow two_ne_zero, zero_mul]
            exact mul_pos (mul_pos (sq_pos_of_pos hR1_pos) hR2_pos) (hu1.trans hlt)
          · have : E ^ 2 < R1 ^ 2 * R2 := by nlinarith [sq_pos_of_pos hEp]
            exact mul_lt_mul_of_pos_right this (hu1.trans hlt)
        have h4 : E ^ 2 * u1 ≤ R1 * R2 ^ 2 * u1 := by
          have : E ^ 2 ≤ R1 * R2 ^ 2 := by nlinarith [sq_nonneg E]
          exact mul_le_mul_of_nonneg_right this hu1.le
        nlinarith
      have hlt_frac : u2 / R2 - u1 / R1 < u2 - u1 := by
        refine (mul_lt_mul_iff_left₀ hdenom).mp ?_
        rw [hid]
        have := mul_lt_mul_of_pos_left hlt_num (sub_pos.mpr hlt)
        linarith
      linarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := strict_h hzp hlt hzR; linarith
    · have := strict_h hxp hgt hxR; linarith

/-- Helper: `sinc t = if t = 0 then 1 else sin t / t` is continuous at `0`. -/
lemma tendsto_sinc_zero :
    Tendsto (fun t : ℝ => if t = 0 then (1 : ℝ) else sin t / t) (𝓝 0) (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => sin t / t) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (hasDerivAt_sin 0).tendsto_slope_zero
    rw [cos_zero] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [smul_eq_mul, zero_add, sin_zero, sub_zero]
    field_simp [ht]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp h1 ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0, hε]
  · simp only [hx0, ↓reduceIte]
    exact h hx0 hx

/-- Helper: `sin (c * x) / x → c` as `x → 0, x ≠ 0`. -/
lemma tendsto_sin_mul_div (c : ℝ) :
    Tendsto (fun x : ℝ => sin (c * x) / x) (𝓝[≠] 0) (𝓝 c) := by
  by_cases hc0 : c = 0
  · subst hc0
    simp
  · have hlin : Tendsto (fun x : ℝ => c * x) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun x : ℝ => c * x) := continuous_const.mul continuous_id
      simpa [mul_zero] using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ)) (hcont.tendsto 0)
    have hs := (tendsto_sinc_zero.comp hlin).const_mul c
    rw [mul_one] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Function.comp_def, Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
    have hcx : c * x ≠ 0 := mul_ne_zero hc0 hx
    simp only [hcx, ↓reduceIte]
    field_simp [hc0, hx]

/-- **Exact `O(1 / c_n²)` rescaled error limit inside the 2D boundary layer:**
For `a, b_n, c_n > 0` with `c_n → ∞`, principal-box global minimizers `(u_n, v_n) ∈ (-π, π]²`,
and eventually `s_n ≤ π, sin u_n ≥ 0`: if `E_n = c_n |b_n - a| / a² → E ≥ 0` and
`D_n = c_n |π - s_n| / a → D ≥ 0`, and `x ≥ 0` is the unique global maximizer of
`layerObj E D y = √(E² + y²) - (y - D)² / 2` on `[0, ∞)`, then:
`c_n² * (K(a, b_n, u_n, v_n) - Kstar(a, b_n, s_n))` converges to
`(a³ / 8) * (x * (2 * √(E² + x²) - x) - D * (2 * √(E² + D²) - D))`. -/
theorem layer_K_scaled_limit {a E D x : ℝ} {b c s u v : ℕ → ℝ}
    (ha : 0 < a) (hb : ∀ n, 0 < b n) (hc : ∀ n, 0 < c n)
    (hc' : Tendsto c atTop atTop)
    (hE0 : 0 ≤ E) (hD0 : 0 ≤ D)
    (hE : Tendsto (fun n => layerE a (b n) (c n)) atTop (𝓝 E))
    (hD : Tendsto (fun n => layerD a (s n) (c n)) atTop (𝓝 D))
    (hu : ∀ n, u n ∈ Set.Ioc (-π) π) (hv : ∀ n, v n ∈ Set.Ioc (-π) π)
    (hm : ∀ n, IsGlobalMinimizer (reducedPotential a (b n) (c n) (s n)) (u n) (v n))
    (hbr : ∀ᶠ n in atTop, s n ≤ π ∧ 0 ≤ sin (u n))
    (hx0 : 0 ≤ x) (hxmax : ∀ y, 0 ≤ y → layerObj E D y ≤ layerObj E D x) :
    Tendsto (fun n => c n ^ 2 * (K a (b n) (u n) (v n) - Kstar a (b n) (s n))) atTop
      (𝓝 (a ^ 3 / 8 * (x * (2 * √(E ^ 2 + x ^ 2) - x) - D * (2 * √(E ^ 2 + D ^ 2) - D)))) := by
  have hb' : Tendsto b atTop (𝓝 a) := by
    have h1 : Tendsto (fun n => |b n - a|) atTop (𝓝 0) := by
      have h2 := (hE.const_mul (a ^ 2)).div_atTop hc'
      refine h2.congr' ?_
      filter_upwards with n
      unfold layerE
      field_simp [(hc n).ne', ha.ne']
    have h0 : Tendsto (fun n => b n - a) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h1)
    simpa using h0.add_const a
  have hs' : Tendsto s atTop (𝓝 π) := by
    have h1 : Tendsto (fun n => |π - s n|) atTop (𝓝 0) := by
      have h2 := (hD.const_mul a).div_atTop hc'
      refine h2.congr' ?_
      filter_upwards with n
      unfold layerD
      field_simp [(hc n).ne', ha.ne']
    have h0 : Tendsto (fun n => π - s n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h1)
    simpa using (tendsto_const_nhds (x := π)).sub h0
  have hD_signed : Tendsto (fun n => c n * (π - s n) / a) atTop (𝓝 D) := by
    refine hD.congr' ?_
    filter_upwards [hbr] with n hbr_n
    unfold layerD
    rw [abs_of_nonneg (sub_nonneg.mpr hbr_n.1)]
  -- Scaled sine and cosine helpers along any subsequence `φ`
  have hsin_scaled : ∀ {φ : ℕ → ℕ} {z : ℕ → ℝ} {L : ℝ},
      Tendsto φ atTop atTop →
      Tendsto (fun n => c (φ n) * z n) atTop (𝓝 L) →
      Tendsto (fun n => c (φ n) * sin (z n)) atTop (𝓝 L) := by
    intro φ z L hφ hz
    have hcφ : Tendsto (c ∘ φ) atTop atTop := hc'.comp hφ
    have hz0 : Tendsto z atTop (𝓝 0) := by
      have := hz.div_atTop hcφ
      refine this.congr' ?_
      filter_upwards with n
      exact mul_div_cancel_left₀ (z n) (hc (φ n)).ne'
    have hsinc : Tendsto (fun n => if z n = 0 then (1 : ℝ) else sin (z n) / z n) atTop (𝓝 1) := by
      simpa [Function.comp_def] using tendsto_sinc_zero.comp hz0
    have hprod := hsinc.mul hz
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards with n
    by_cases hzn : z n = 0
    · simp [hzn]
    · simp only [hzn, ↓reduceIte]
      field_simp [hzn]
  have hR_scaled : ∀ {φ : ℕ → ℕ} {θ : ℕ → ℝ} {Y : ℝ},
      Tendsto φ atTop atTop →
      Tendsto (fun n => c (φ n) * θ n / a) atTop (𝓝 Y) →
      Tendsto (fun n => c (φ n) * radius a (b (φ n)) (π - θ n)) atTop (𝓝 (a ^ 2 * √(E ^ 2 + Y ^ 2))) := by
    intro φ θ Y hφ hθ
    have hsin_h : Tendsto (fun n => c (φ n) * sin (θ n / 2)) atTop (𝓝 (a * Y / 2)) := by
      apply hsin_scaled hφ
      have := (hθ.const_mul a).div_const 2
      refine this.congr' ?_
      filter_upwards with n
      field_simp [ha.ne']
    have hE_abs : Tendsto (fun n => c (φ n) * |b (φ n) - a|) atTop (𝓝 (a ^ 2 * E)) := by
      have := (hE.comp hφ).const_mul (a ^ 2)
      refine this.congr' ?_
      filter_upwards with n
      simp only [Function.comp_def, layerE]
      field_simp [ha.ne']
    have hsq : Tendsto (fun n =>
        (c (φ n) * |b (φ n) - a|) ^ 2 + 4 * a * b (φ n) * (c (φ n) * sin (θ n / 2)) ^ 2)
        atTop (𝓝 ((a ^ 2 * E) ^ 2 + 4 * a * a * (a * Y / 2) ^ 2)) :=
      (hE_abs.pow 2).add ((((tendsto_const_nhds (x := 4 * a)).mul (hb'.comp hφ)).mul (hsin_h.pow 2)))
    have hlim : Tendsto (fun n =>
        √((c (φ n) * |b (φ n) - a|) ^ 2 + 4 * a * b (φ n) * (c (φ n) * sin (θ n / 2)) ^ 2))
        atTop (𝓝 (a ^ 2 * √(E ^ 2 + Y ^ 2))) := by
      have h0 := (continuous_sqrt.tendsto _).comp hsq
      have heq : √((a ^ 2 * E) ^ 2 + 4 * a * a * (a * Y / 2) ^ 2) = a ^ 2 * √(E ^ 2 + Y ^ 2) := by
        rw [show (a ^ 2 * E) ^ 2 + 4 * a * a * (a * Y / 2) ^ 2 = (a ^ 2) ^ 2 * (E ^ 2 + Y ^ 2) by ring,
          sqrt_mul (by positivity), sqrt_sq (sq_nonneg a)]
      simpa [Function.comp_def, heq] using h0
    refine hlim.congr' ?_
    filter_upwards with n
    have hmul : c (φ n) * radius a (b (φ n)) (π - θ n) =
        √(c (φ n) ^ 2 * (a ^ 2 + b (φ n) ^ 2 + 2 * a * b (φ n) * cos (π - θ n))) := by
      unfold radius
      rw [sqrt_mul (sq_nonneg (c (φ n))), sqrt_sq (hc (φ n)).le]
    rw [hmul]
    congr 1
    rw [cos_pi_sub, show cos (θ n) = 1 - 2 * sin (θ n / 2) ^ 2 by
      have := cos_two_mul' (θ n / 2)
      rw [show 2 * (θ n / 2) = θ n by ring] at this
      linarith [sin_sq_add_cos_sq (θ n / 2)]]
    rw [mul_pow, mul_pow, sq_abs]
    ring
  -- Step 1: Prove `x_n = c n * (π - (u n + v n)) / a → x`
  have hx_lim : Tendsto (fun n => c n * (π - (u n + v n)) / a) atTop (𝓝 x) := by
    have hmc : ∀ᶠ n in atTop, min a (b n) < c n := by
      filter_upwards [hc'.eventually_gt_atTop a] with n hn
      exact lt_of_le_of_lt (min_le_left _ _) hn
    have hs_pos : ∀ᶠ n in atTop, π / 2 ≤ s n :=
      hs'.eventually (Ici_mem_nhds (by linarith [pi_pos]))
    have hxn_bdd : ∀ᶠ n in atTop, c n * (π - (u n + v n)) / a ∈ Set.Icc (0 : ℝ) (D + 3) := by
      filter_upwards [hmc, hs_pos, hbr, hD_signed.eventually (Iic_mem_nhds (by linarith : D < D + 1))] with
        n hmc_n hs_n hbr_n hDn
      obtain ⟨w, w0, w1, hsum_w, -⟩ := principal_min ha (hb n) hmc_n
        (by linarith [pi_pos]) hbr_n.1 (hu n) (hv n) hbr_n.2 (hm n)
      have hw_lin : w ≤ π / 2 * (min a (b n) / c n) := by
        refine w1.trans ?_
        have hx0' : 0 ≤ min a (b n) / c n := div_nonneg (le_min ha.le (hb n).le) (hc n).le
        have hx1' : min a (b n) / c n ≤ 1 := (div_le_one (hc n)).mpr hmc_n.le
        have h1 := mul_le_sin (arcsin_nonneg.mpr hx0') (arcsin_le_pi_div_two (min a (b n) / c n))
        rw [sin_arcsin (by linarith) hx1'] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ π / 2)
        have e : π / 2 * (2 / π * arcsin (min a (b n) / c n)) = arcsin (min a (b n) / c n) := by
          field_simp
        linarith
      have hcw : c n * w / a ≤ π / 2 := by
        have h1 : c n * w ≤ π / 2 * min a (b n) := by
          have := mul_le_mul_of_nonneg_left hw_lin (hc n).le
          have hc_ne := (hc n).ne'
          refine this.trans (le_of_eq ?_); field_simp [hc_ne]
        have h2 : c n * w ≤ π / 2 * a :=
          h1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
        exact (div_le_iff₀ ha).mpr (by linarith)
      have hdecomp : c n * (π - (u n + v n)) / a = c n * (π - s n) / a + c n * w / a := by
        rw [hsum_w]; ring
      rw [hdecomp]
      refine ⟨add_nonneg (div_nonneg (mul_nonneg (hc n).le (sub_nonneg.mpr hbr_n.1)) ha.le)
        (div_nonneg (mul_nonneg (hc n).le w0) ha.le), ?_⟩
      linarith [pi_lt_four]
    apply tendsto_of_subseq_tendsto
    intro φ hφ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ.eventually hxn_bdd)
    have hmem (n : ℕ) : c (φ (n + N)) * (π - (u (φ (n + N)) + v (φ (n + N)))) / a ∈
        Set.Icc (0 : ℝ) (D + 3) := hN (n + N) (Nat.le_add_left N n)
    obtain ⟨x', hx'_mem, ψ0, hψ0, hx'_lim⟩ := isCompact_Icc.tendsto_subseq hmem
    let ψ : ℕ → ℕ := fun n => ψ0 n + N
    have hψ : Tendsto ψ atTop atTop := (tendsto_add_atTop_nat N).comp hψ0.tendsto_atTop
    let f := φ ∘ ψ
    have hf : Tendsto f atTop atTop := hφ.comp hψ
    have hx'f : Tendsto (fun n => c (f n) * (π - (u (f n) + v (f n))) / a) atTop (𝓝 x') := hx'_lim
    -- Show `x'` maximizes `layerObj E D` on `[0, ∞)`
    have hx'_max : ∀ y, 0 ≤ y → layerObj E D y ≤ layerObj E D x' := by
      intro y hy
      have hLHS : Tendsto (fun n =>
          c (f n) / a ^ 2 * (radius a (b (f n)) (u (f n) + v (f n)) +
            c (f n) * (cos (s (f n) - (u (f n) + v (f n))) - 1)))
          atTop (𝓝 (layerObj E D x')) := by
        have hR : Tendsto (fun n => c (f n) / a ^ 2 * radius a (b (f n)) (u (f n) + v (f n)))
            atTop (𝓝 (√(E ^ 2 + x' ^ 2))) := by
          have h1 := (hR_scaled hf hx'f).div_const (a ^ 2)
          rw [mul_div_cancel_left₀ _ (sq_pos_of_pos ha).ne'] at h1
          refine h1.congr' ?_
          filter_upwards with n
          rw [sub_sub_cancel]; ring
        have hC : Tendsto (fun n =>
            c (f n) / a ^ 2 * (c (f n) * (cos (s (f n) - (u (f n) + v (f n))) - 1)))
            atTop (𝓝 (-((x' - D) ^ 2 / 2))) := by
          have hsin_d : Tendsto (fun n => c (f n) * sin ((s (f n) - (u (f n) + v (f n))) / 2))
              atTop (𝓝 (a * (x' - D) / 2)) := by
            apply hsin_scaled hf
            have h1 := ((hx'f.sub (hD_signed.comp hf)).const_mul a).div_const 2
            refine h1.congr' ?_
            filter_upwards with n
            simp only [Function.comp_def]
            field_simp [ha.ne']
            ring
          have h2 := ((hsin_d.pow 2).const_mul (-(2 / a ^ 2)))
          have hval : -(2 / a ^ 2) * (a * (x' - D) / 2) ^ 2 = -((x' - D) ^ 2 / 2) := by
            field_simp [ha.ne']
          rw [hval] at h2
          refine h2.congr' ?_
          filter_upwards with n
          have hcos_id : cos (s (f n) - (u (f n) + v (f n))) - 1 =
              -2 * sin ((s (f n) - (u (f n) + v (f n))) / 2) ^ 2 := by
            have := cos_two_mul' ((s (f n) - (u (f n) + v (f n))) / 2)
            rw [show 2 * ((s (f n) - (u (f n) + v (f n))) / 2) = s (f n) - (u (f n) + v (f n)) by ring] at this
            linarith [sin_sq_add_cos_sq ((s (f n) - (u (f n) + v (f n))) / 2)]
          rw [hcos_id]; ring
        have hsum := hR.add hC
        unfold layerObj
        rw [← sub_eq_add_neg] at hsum
        refine hsum.congr' ?_
        filter_upwards with n; ring
      have hRHS : Tendsto (fun n =>
          c (f n) / a ^ 2 * (radius a (b (f n)) (π - a * y / c (f n)) +
            c (f n) * (cos (s (f n) - (π - a * y / c (f n))) - 1)))
          atTop (𝓝 (layerObj E D y)) := by
        have hθy : Tendsto (fun n => c (f n) * (a * y / c (f n)) / a) atTop (𝓝 y) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards with n
          field_simp [(hc (f n)).ne', ha.ne']
        have hR : Tendsto (fun n => c (f n) / a ^ 2 * radius a (b (f n)) (π - a * y / c (f n)))
            atTop (𝓝 (√(E ^ 2 + y ^ 2))) := by
          have h1 := (hR_scaled hf hθy).div_const (a ^ 2)
          rw [mul_div_cancel_left₀ _ (sq_pos_of_pos ha).ne'] at h1
          refine h1.congr' ?_
          filter_upwards with n; ring
        have hC : Tendsto (fun n =>
            c (f n) / a ^ 2 * (c (f n) * (cos (s (f n) - (π - a * y / c (f n))) - 1)))
            atTop (𝓝 (-((y - D) ^ 2 / 2))) := by
          have hsin_d : Tendsto (fun n => c (f n) * sin ((s (f n) - (π - a * y / c (f n))) / 2))
              atTop (𝓝 (a * (y - D) / 2)) := by
            apply hsin_scaled hf
            have h1 := (((tendsto_const_nhds (x := y)).sub (hD_signed.comp hf)).const_mul a).div_const 2
            refine h1.congr' ?_
            filter_upwards with n
            simp only [Function.comp_def]
            field_simp [(hc (f n)).ne', ha.ne']
            ring
          have h2 := ((hsin_d.pow 2).const_mul (-(2 / a ^ 2)))
          have hval : -(2 / a ^ 2) * (a * (y - D) / 2) ^ 2 = -((y - D) ^ 2 / 2) := by
            field_simp [ha.ne']
          rw [hval] at h2
          refine h2.congr' ?_
          filter_upwards with n
          have hcos_id : cos (s (f n) - (π - a * y / c (f n))) - 1 =
              -2 * sin ((s (f n) - (π - a * y / c (f n))) / 2) ^ 2 := by
            have := cos_two_mul' ((s (f n) - (π - a * y / c (f n))) / 2)
            rw [show 2 * ((s (f n) - (π - a * y / c (f n))) / 2) =
              s (f n) - (π - a * y / c (f n)) by ring] at this
            linarith [sin_sq_add_cos_sq ((s (f n) - (π - a * y / c (f n))) / 2)]
          rw [hcos_id]; ring
        have hsum := hR.add hC
        unfold layerObj
        rw [← sub_eq_add_neg] at hsum
        refine hsum.congr' ?_
        filter_upwards with n; ring
      refine le_of_tendsto_of_tendsto hRHS hLHS ?_
      filter_upwards with n
      have hge := ((global_min_iff_envelope ..).mp (hm (f n))).2 (π - a * y / c (f n))
      have hpos : 0 < c (f n) / a ^ 2 := div_pos (hc (f n)) (sq_pos_of_pos ha)
      have h1 : radius a (b (f n)) (π - a * y / c (f n)) +
          c (f n) * (cos (s (f n) - (π - a * y / c (f n))) - 1) ≤
          radius a (b (f n)) (u (f n) + v (f n)) +
          c (f n) * (cos (s (f n) - (u (f n) + v (f n))) - 1) := by linarith
      exact mul_le_mul_of_nonneg_left h1 hpos.le
    have hx'_eq : x' = x :=
      (existsUnique_layerObj_max hE0 hD0).unique ⟨hx'_mem.1, hx'_max⟩ ⟨hx0, hxmax⟩
    exact ⟨ψ, hx'_eq ▸ hx'f⟩
  -- Step 2: Evaluate `c_n² * (Kstar a (b n) (π - θ_n) + (a + b n) / 2)` for `θ_n = π - (u n + v n)` and `π - s n`
  have hKstar_scaled : ∀ {θ : ℕ → ℝ} {Y : ℝ},
      (∀ᶠ n in atTop, 0 ≤ θ n ∧ θ n < π) →
      Tendsto (fun n => c n * θ n / a) atTop (𝓝 Y) →
      Tendsto (fun n => c n ^ 2 * (Kstar a (b n) (π - θ n) + (a + b n) / 2)) atTop
        (𝓝 (a ^ 3 / 8 * (Y * (2 * √(E ^ 2 + Y ^ 2) - Y)))) := by
    intro θ Y hθ_mem hθ
    have hθ0 : Tendsto θ atTop (𝓝 0) := by
      have := (hθ.const_mul a).div_atTop hc'
      refine this.congr' ?_
      filter_upwards with n; field_simp [(hc n).ne', ha.ne']
    have hR := hR_scaled tendsto_id hθ
    have hsin2 : Tendsto (fun n => c n * sin (θ n / 2)) atTop (𝓝 (a * Y / 2)) := by
      apply hsin_scaled tendsto_id
      have := (hθ.const_mul a).div_const 2
      refine this.congr' ?_
      filter_upwards with n; simp only [id_eq]; field_simp [ha.ne']
    have hsin4 : Tendsto (fun n => c n * sin (θ n / 4)) atTop (𝓝 (a * Y / 4)) := by
      apply hsin_scaled tendsto_id
      have := (hθ.const_mul a).div_const 4
      refine this.congr' ?_
      filter_upwards with n; simp only [id_eq]; field_simp [ha.ne']
    have hcos2 : Tendsto (fun n => 2 * cos (θ n / 2)) atTop (𝓝 2) := by
      have hθ02 : Tendsto (fun n => θ n / 2) atTop (𝓝 0) := by
        simpa [zero_div] using hθ0.div_const 2
      have h1 : Tendsto (fun n => cos (θ n / 2)) atTop (𝓝 1) := by
        simpa [Function.comp_def, cos_zero] using (continuous_cos.tendsto 0).comp hθ02
      simpa using h1.const_mul 2
    have hnum := (hR.mul hsin2).sub
      ((((tendsto_const_nhds (x := a)).add hb').mul ((hsin4.pow 2).const_mul 2)))
    have hq := hnum.div hcos2 two_ne_zero
    have hval : (a ^ 2 * √(E ^ 2 + Y ^ 2) * (a * Y / 2) - (a + a) * (2 * (a * Y / 4) ^ 2)) / 2 =
        a ^ 3 / 8 * (Y * (2 * √(E ^ 2 + Y ^ 2) - Y)) := by ring
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [hθ_mem] with n ⟨h0, h1⟩
    rw [Kstar_near_pi_identity ha (hb n) h0 h1]
    have hcos_id : 1 - cos (θ n / 2) = 2 * sin (θ n / 4) ^ 2 := by
      have := cos_two_mul' (θ n / 4)
      rw [show 2 * (θ n / 4) = θ n / 2 by ring] at this
      linarith [sin_sq_add_cos_sq (θ n / 4)]
    have hc_pos : 0 < cos (θ n / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    simp only [Pi.div_apply, id_eq]
    rw [hcos_id]
    field_simp [hc_pos.ne']
  have hθ1_mem : ∀ᶠ n in atTop, 0 ≤ π - (u n + v n) ∧ π - (u n + v n) < π := by
    have hθ1_lim : Tendsto (fun n => π - (u n + v n)) atTop (𝓝 0) := by
      have := (hx_lim.const_mul a).div_atTop hc'
      refine this.congr' ?_
      filter_upwards with n; field_simp [(hc n).ne', ha.ne']
    have hmc : ∀ᶠ n in atTop, min a (b n) < c n := by
      filter_upwards [hc'.eventually_gt_atTop a] with n hn
      exact lt_of_le_of_lt (min_le_left _ _) hn
    have hs_pos : ∀ᶠ n in atTop, 0 ≤ s n := hs'.eventually (Ici_mem_nhds pi_pos)
    filter_upwards [hmc, hs_pos, hbr, hθ1_lim.eventually (Iio_mem_nhds pi_pos)] with
      n hmc_n hs_n hbr_n hlt
    obtain ⟨w, w0, -, hsum_w, -⟩ := principal_min ha (hb n) hmc_n hs_n hbr_n.1
      (hu n) (hv n) hbr_n.2 (hm n)
    exact ⟨by linarith [hsum_w, w0, hbr_n.1], hlt⟩
  have hθ2_mem : ∀ᶠ n in atTop, 0 ≤ π - s n ∧ π - s n < π := by
    filter_upwards [hbr, hs'.eventually (Ioi_mem_nhds pi_pos)] with n hbr_n hpos
    exact ⟨sub_nonneg.mpr hbr_n.1, by linarith⟩
  have hL1 := hKstar_scaled hθ1_mem hx_lim
  have hL2 := hKstar_scaled hθ2_mem hD_signed
  have hsub := hL1.sub hL2
  have hval : a ^ 3 / 8 * (x * (2 * √(E ^ 2 + x ^ 2) - x)) -
      a ^ 3 / 8 * (D * (2 * √(E ^ 2 + D ^ 2) - D)) =
      a ^ 3 / 8 * (x * (2 * √(E ^ 2 + x ^ 2) - x) - D * (2 * √(E ^ 2 + D ^ 2) - D)) := by ring
  rw [hval] at hsub
  refine hsub.congr' ?_
  filter_upwards with n
  have hbox := principal_box_all_c ha (hb n) (hc n) (hu n) (hv n) (hm n)
  rw [sub_sub_cancel, sub_sub_cancel, hbox.2.2.2.1]
  ring

/-! ## Section 4: Singular locus `A + B = 0` in `U = U₀ exp(i P)` (`scalar_offDiag_right`) -/

/-- Exact characterization of the singular locus `A + B = 0` for `A = e^{i φ₁/2}`, `B = e^{i φ₂/2}`. -/
theorem singular_locus_iff (φ₁ φ₂ : ℝ) :
    (Complex.exp ((φ₁ / 2 : ℝ) * Complex.I) + Complex.exp ((φ₂ / 2 : ℝ) * Complex.I) = 0 ↔
      cos ((φ₁ - φ₂) / 4) = 0) ∧
    (cos ((φ₁ - φ₂) / 4) = 0 ↔ ∃ k : ℤ, φ₁ - φ₂ = 2 * π + k * (4 * π)) := by
  constructor
  · rw [exp_add_exp_half]
    have h1 : (2 : ℂ) ≠ 0 := two_ne_zero
    have h2 : Complex.exp ((((φ₁ + φ₂) / 4 : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    simp only [mul_eq_zero, h1, h2, false_or, or_false, Complex.ofReal_eq_zero]
  · rw [Real.cos_eq_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by linarith⟩

/-- At the singular locus `A + B = 0` (`A ≠ 0`), if `P 0 1 ≠ 0` then the Sylvester equation
`u0 A B * du + du * u0 A B = dUR A B P` has NO solution, while the `(0, 1)` entries of Lean's
totalized `dXR` and `scalarPart ⟨Xᴴ, X⟩` evaluate to `0`. -/
theorem sylvester_unsolvable_at_singular (A B μ₁ μ₂ : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hsum : A + B = 0) (hA : A ≠ 0) (hP01 : P 0 1 ≠ 0) :
    (¬ ∃ du : Matrix (Fin 2) (Fin 2) ℂ, u0 A B * du + du * u0 A B = dUR A B P) ∧
      dXR A B μ₁ μ₂ P 0 1 = 0 ∧
      scalarPart ⟨(dXR A B μ₁ μ₂ P)ᴴ, dXR A B μ₁ μ₂ P⟩ 0 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨du, hdu⟩
    have h01 := congrFun (congrFun hdu 0) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, u0, dUR,
      Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq, diagonal_apply_ne, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true,
      zero_mul, mul_zero, add_zero, zero_add] at h01
    have hL : A * du 0 1 + du 0 1 * B = (A + B) * du 0 1 := by ring
    rw [hL, hsum, zero_mul] at h01
    have hne : Complex.I * (A * A * P 0 1) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (mul_ne_zero (mul_ne_zero hA hA) hP01)
    exact hne h01.symm
  · simp [dXR, dUR, sylv, u0, Matrix.mul_apply, Fin.sum_univ_two, hsum]
  · rw [scalarPart_apply]
    simp [dXR, dUR, sylv, u0, Matrix.mul_apply, Fin.sum_univ_two, hsum, add_comm B A]

/-- The off-diagonal scalar coefficient in `T001_150.scalar_offDiag_right` for `U = U₀ exp(i P)`:
`offDiagCoeff m₁ m₂ β φ₁ φ₂ = exp(i(φ₁ - φ₂)/2) * (Kang m₁ m₂ β φ₁ φ₂).re`. -/
def offDiagCoeff (m₁ m₂ β φ₁ φ₂ : ℝ) : ℂ :=
  Complex.exp (((φ₁ - φ₂) / 2 : ℝ) * Complex.I) * ((Kang m₁ m₂ β φ₁ φ₂).re : ℂ)

/-- At `cos((φ₁ - φ₂)/4) = 0`, `offDiagCoeff` evaluates to `0` by Lean's totalized division. -/
theorem offDiagCoeff_eq_zero_at_singular (m₁ m₂ β φ₁ φ₂ : ℝ) (hc : cos ((φ₁ - φ₂) / 4) = 0) :
    offDiagCoeff m₁ m₂ β φ₁ φ₂ = 0 := by
  unfold offDiagCoeff
  rw [Kang_eq_zero_of_cos_eq_zero m₁ m₂ β φ₁ φ₂ hc, Complex.zero_re, Complex.ofReal_zero, mul_zero]

/-- Exact pole/cotangent decomposition near `φ₁ - φ₂ = 2π + 4πk`:
for `φ₁ - φ₂ = 2π + 4πk + ε` with `sin(ε/4) ≠ 0`, `cos((φ₁ - φ₂)/4) ≠ 0` and
`offDiagCoeff = -exp(i ε / 2) * (-(m₁ + m₂)/2 * sin(t/2) + (m₁ - m₂)/2 * cos(t/2) * cos(ε/4)/sin(ε/4))`. -/
theorem offDiagCoeff_pole_form (m₁ m₂ β φ₁ φ₂ ε : ℝ) (k : ℤ)
    (hφ : φ₁ - φ₂ = 2 * π + k * (4 * π) + ε) (hsin : sin (ε / 4) ≠ 0) :
    cos ((φ₁ - φ₂) / 4) ≠ 0 ∧
      offDiagCoeff m₁ m₂ β φ₁ φ₂ =
        -Complex.exp ((ε / 2 : ℝ) * Complex.I) *
          (((-((m₁ + m₂) / 2) * sin ((β + φ₁ + φ₂) / 2) +
            (m₁ - m₂) / 2 * cos ((β + φ₁ + φ₂) / 2) * (cos (ε / 4) / sin (ε / 4))) : ℝ) : ℂ) := by
  have hq : (φ₁ - φ₂) / 4 = ε / 4 + π / 2 + (k : ℤ) * π := by linarith
  have hcos : cos ((φ₁ - φ₂) / 4) = -sin (ε / 4) * (-1 : ℝ) ^ k := by
    rw [hq, cos_add_int_mul_pi, cos_add_pi_div_two]; ring
  have hsin_q : sin ((φ₁ - φ₂) / 4) = cos (ε / 4) * (-1 : ℝ) ^ k := by
    rw [hq, sin_add_int_mul_pi, sin_add_pi_div_two]; ring
  have hcos_ne : cos ((φ₁ - φ₂) / 4) ≠ 0 := by
    rw [hcos]
    exact mul_ne_zero (neg_ne_zero.mpr hsin) (zpow_ne_zero _ (by norm_num))
  refine ⟨hcos_ne, ?_⟩
  unfold offDiagCoeff
  have hexp : Complex.exp (((φ₁ - φ₂) / 2 : ℝ) * Complex.I) =
      -Complex.exp ((ε / 2 : ℝ) * Complex.I) := by
    have h1 : (((φ₁ - φ₂) / 2 : ℝ) : ℂ) * Complex.I =
        ((ε / 2 : ℝ) : ℂ) * Complex.I + (π : ℂ) * Complex.I + (k : ℤ) * (2 * π * Complex.I) := by
      have : (φ₁ - φ₂) / 2 = ε / 2 + π + (k : ℤ) * (2 * π) := by linarith
      rw [this]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I]
    ring
  rw [hexp, Kang_re_sum_diff m₁ m₂ β φ₁ φ₂ hcos_ne, hcos, hsin_q]
  have hpow_ne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero _ (by norm_num)
  congr 1
  congr 1
  field_simp [hsin, hpow_ne]
  ring

/-- **Case 1 (Genuine simple pole):** If `m₁ ≠ m₂` and `cos((β + φ₁⁰ + φ₂⁰)/2) ≠ 0` at a singular
point `φ₁⁰ - φ₂⁰ = 2π + 4πk`, then along the transverse slice `(φ₁⁰ + ε/2, φ₂⁰ - ε/2)` as `ε → 0, ε ≠ 0`,
`ε * offDiagCoeff` tends to the nonzero residue `-2(m₁ - m₂) cos(t₀/2)` and `‖offDiagCoeff‖ → +∞`. -/
theorem offDiagCoeff_pole {m₁ m₂ β φ₁ φ₂ : ℝ} {k : ℤ}
    (hφ : φ₁ - φ₂ = 2 * π + k * (4 * π))
    (hm : m₁ ≠ m₂) (hct : cos ((β + φ₁ + φ₂) / 2) ≠ 0) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * offDiagCoeff m₁ m₂ β (φ₁ + ε / 2) (φ₂ - ε / 2))
      (𝓝[≠] 0) (𝓝 ((-(2 * (m₁ - m₂) * cos ((β + φ₁ + φ₂) / 2)) : ℝ) : ℂ)) ∧
    Tendsto (fun ε : ℝ => ‖offDiagCoeff m₁ m₂ β (φ₁ + ε / 2) (φ₂ - ε / 2)‖)
      (𝓝[≠] 0) atTop := by
  have hsin_div : Tendsto (fun ε : ℝ => ε / sin (ε / 4)) (𝓝[≠] 0) (𝓝 4) := by
    have h1 := (tendsto_sin_mul_div (1 / 4)).inv₀ (by norm_num : (1 / 4 : ℝ) ≠ 0)
    have h4 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
    rw [h4] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    rw [show (1 / 4 : ℝ) * ε = ε / 4 by ring, inv_div]
  have hres : Tendsto (fun ε : ℝ => (ε : ℂ) * offDiagCoeff m₁ m₂ β (φ₁ + ε / 2) (φ₂ - ε / 2))
      (𝓝[≠] 0) (𝓝 ((-(2 * (m₁ - m₂) * cos ((β + φ₁ + φ₂) / 2)) : ℝ) : ℂ)) := by
    have hreal : Tendsto (fun ε : ℝ =>
        ε * (-((m₁ + m₂) / 2) * sin ((β + φ₁ + φ₂) / 2) +
          (m₁ - m₂) / 2 * cos ((β + φ₁ + φ₂) / 2) * (cos (ε / 4) / sin (ε / 4))))
        (𝓝[≠] 0) (𝓝 (2 * (m₁ - m₂) * cos ((β + φ₁ + φ₂) / 2))) := by
      have h1 : Tendsto (fun ε : ℝ => ε * (-((m₁ + m₂) / 2) * sin ((β + φ₁ + φ₂) / 2)))
          (𝓝[≠] 0) (𝓝 0) := by
        have hcont : Continuous (fun ε : ℝ => ε * (-((m₁ + m₂) / 2) * sin ((β + φ₁ + φ₂) / 2))) := by
          fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ)) (hcont.tendsto 0)
      have h2 : Tendsto (fun ε : ℝ =>
          (m₁ - m₂) / 2 * cos ((β + φ₁ + φ₂) / 2) * cos (ε / 4) * (ε / sin (ε / 4)))
          (𝓝[≠] 0) (𝓝 ((m₁ - m₂) / 2 * cos ((β + φ₁ + φ₂) / 2) * 1 * 4)) := by
        have hcos4 : Tendsto (fun ε : ℝ => cos (ε / 4)) (𝓝[≠] 0) (𝓝 1) := by
          have hcont : Continuous (fun ε : ℝ => cos (ε / 4)) := by fun_prop
          simpa [cos_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
        exact ((tendsto_const_nhds.mul hcos4).mul hsin_div)
      have hsum := h1.add h2
      have htarget : (0 : ℝ) + (m₁ - m₂) / 2 * cos ((β + φ₁ + φ₂) / 2) * 1 * 4 =
          2 * (m₁ - m₂) * cos ((β + φ₁ + φ₂) / 2) := by ring
      rw [htarget] at hsum
      refine hsum.congr' ?_
      filter_upwards with ε
      ring
    have hexp : Tendsto (fun ε : ℝ => -Complex.exp ((ε / 2 : ℝ) * Complex.I))
        (𝓝[≠] 0) (𝓝 (-1 : ℂ)) := by
      have hcont : Continuous (fun ε : ℝ => -Complex.exp ((ε / 2 : ℝ) * Complex.I)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    have hprod := hexp.mul (Complex.continuous_ofReal.tendsto _ |>.comp hreal)
    have hval : (-1 : ℂ) * ((2 * (m₁ - m₂) * cos ((β + φ₁ + φ₂) / 2) : ℝ) : ℂ) =
        ((-(2 * (m₁ - m₂) * cos ((β + φ₁ + φ₂) / 2)) : ℝ) : ℂ) := by push_cast; ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    have hsmall : ∀ᶠ ε : ℝ in 𝓝[≠] 0, 0 < |ε| ∧ |ε| < 4 * π := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 4 * π))] with ε hε hb
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
      exact ⟨abs_pos.mpr hε, hb⟩
    filter_upwards [hsmall] with ε ⟨hε0, hε4⟩
    have hsin_ne : sin (ε / 4) ≠ 0 := by
      intro hz
      have h0 := (sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.mp hε4).1])
        (by linarith [(abs_lt.mp hε4).2])).mp hz
      have : ε = 0 := by linarith
      rw [this, abs_zero] at hε0
      exact lt_irrefl 0 hε0
    have hpf := (offDiagCoeff_pole_form m₁ m₂ β (φ₁ + ε / 2) (φ₂ - ε / 2) ε k
      (by linarith) hsin_ne).2
    simp only [Function.comp_def]
    rw [hpf, show β + (φ₁ + ε / 2) + (φ₂ - ε / 2) = β + φ₁ + φ₂ by ring]
    push_cast
    ring
  refine ⟨hres, ?_⟩
  have hR_ne : ((-(2 * (m₁ - m₂) * cos ((β + φ₁ + φ₂) / 2)) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hm)) hct)
  have hnorm_res : Tendsto (fun ε : ℝ => ‖(ε : ℂ) * offDiagCoeff m₁ m₂ β (φ₁ + ε / 2) (φ₂ - ε / 2)‖)
      (𝓝[≠] 0) (𝓝 ‖((-(2 * (m₁ - m₂) * cos ((β + φ₁ + φ₂) / 2)) : ℝ) : ℂ)‖) :=
    hres.norm
  have hinv_abs : Tendsto (fun ε : ℝ => |ε|⁻¹) (𝓝[≠] 0) atTop := by
    have h1 : Tendsto (fun ε : ℝ => |ε|) (𝓝[≠] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa only [abs_zero] using tendsto_nhdsWithin_of_tendsto_nhds
          (s := ({0}ᶜ : Set ℝ)) (continuous_abs.tendsto (0 : ℝ))
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact abs_pos.mpr hε
    exact tendsto_inv_nhdsGT_zero.comp h1
  have hdiv := hnorm_res.pos_mul_atTop (norm_pos_iff.mpr hR_ne) hinv_abs
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |ε|, mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hε), mul_one]

/-- **Case 2 (Genuine 2D removable singularity for equal masses `m₁ = m₂ = m`):**
Off the singular locus, `offDiagCoeff m m β φ₁ φ₂ = -m exp(i(φ₁ - φ₂)/2) sin((β + φ₁ + φ₂)/2)`,
so on the punctured 2D neighborhood `{p : ℝ × ℝ | cos ((p.1 - p.2) / 4) ≠ 0}` of any singular
point `(φ₁⁰, φ₂⁰)` with `φ₁⁰ - φ₂⁰ = 2π + 4πk`, it has the finite 2D limit `m sin((β + φ₁⁰ + φ₂⁰)/2)`,
which differs from Lean's totalized `0` whenever `m ≠ 0` and `sin((β + φ₁⁰ + φ₂⁰)/2) ≠ 0`. -/
theorem offDiagCoeff_removable_equal_mass (m β φ₁ φ₂ : ℝ) {k : ℤ}
    (hφ : φ₁ - φ₂ = 2 * π + k * (4 * π)) :
    (∀ x y : ℝ, cos ((x - y) / 4) ≠ 0 →
      offDiagCoeff m m β x y =
        -(m : ℂ) * Complex.exp (((x - y) / 2 : ℝ) * Complex.I) *
          (sin ((β + x + y) / 2) : ℂ)) ∧
    Tendsto (fun p : ℝ × ℝ => offDiagCoeff m m β p.1 p.2)
      (𝓝[{p : ℝ × ℝ | cos ((p.1 - p.2) / 4) ≠ 0}] (φ₁, φ₂))
      (𝓝 ((m * sin ((β + φ₁ + φ₂) / 2) : ℝ) : ℂ)) ∧
    offDiagCoeff m m β φ₁ φ₂ = 0 := by
  have hformula : ∀ x y : ℝ, cos ((x - y) / 4) ≠ 0 →
      offDiagCoeff m m β x y =
        -(m : ℂ) * Complex.exp (((x - y) / 2 : ℝ) * Complex.I) *
          (sin ((β + x + y) / 2) : ℂ) := by
    intro x y hc
    unfold offDiagCoeff
    rw [Kang_re_equal_mass_coeff m β x y hc]
    push_cast; ring
  have hcos0 : cos ((φ₁ - φ₂) / 4) = 0 := (singular_locus_iff φ₁ φ₂).2.mpr ⟨k, hφ⟩
  refine ⟨hformula, ?_, offDiagCoeff_eq_zero_at_singular m m β φ₁ φ₂ hcos0⟩
  have hcont : Continuous (fun p : ℝ × ℝ =>
      -(m : ℂ) * Complex.exp (((p.1 - p.2) / 2 : ℝ) * Complex.I) *
        (sin ((β + p.1 + p.2) / 2) : ℂ)) := by fun_prop
  have hexp : Complex.exp (((φ₁ - φ₂) / 2 : ℝ) * Complex.I) = -1 := by
    have h1 : (((φ₁ - φ₂) / 2 : ℝ) : ℂ) * Complex.I =
        (π : ℂ) * Complex.I + (k : ℤ) * (2 * π * Complex.I) := by
      have : (φ₁ - φ₂) / 2 = π + (k : ℤ) * (2 * π) := by linarith
      rw [this]; push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_pi_mul_I]
  have hlim : Tendsto (fun p : ℝ × ℝ =>
      -(m : ℂ) * Complex.exp (((p.1 - p.2) / 2 : ℝ) * Complex.I) *
        (sin ((β + p.1 + p.2) / 2) : ℂ))
      (𝓝[{p : ℝ × ℝ | cos ((p.1 - p.2) / 4) ≠ 0}] (φ₁, φ₂))
      (𝓝 ((m * sin ((β + φ₁ + φ₂) / 2) : ℝ) : ℂ)) := by
    have h0 := tendsto_nhdsWithin_of_tendsto_nhds (s := {p : ℝ × ℝ | cos ((p.1 - p.2) / 4) ≠ 0})
      (hcont.tendsto (φ₁, φ₂))
    convert h0 using 2
    rw [hexp]; push_cast; ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (hformula p.1 p.2 hp).symm

/-- **Case 3 (Path-dependent 2D indeterminate point when `m₁ ≠ m₂` and `t₀ = (2n + 1)π`):**
Along straight-line approaches with slope `lam : ℝ` (`t = t₀ + lam * ε`, `φ₁ - φ₂ = 2π + 4πk + ε`),
`offDiagCoeff` tends to `(-1)^n * ((m₁ + m₂)/2 + (m₁ - m₂) * lam)` (covering every real value as
`lam` varies, including `(-1)^n (m₁ + m₂)/2` on the fixed-`t` slice `lam = 0`). -/
theorem offDiagCoeff_indeterminate_directional {m₁ m₂ β φ₁ φ₂ : ℝ} {k n : ℤ}
    (hφ : φ₁ - φ₂ = 2 * π + k * (4 * π))
    (ht : β + φ₁ + φ₂ = (2 * n + 1 : ℤ) * π)
    (lam : ℝ) :
    Tendsto (fun ε : ℝ =>
        offDiagCoeff m₁ m₂ β (φ₁ + (lam + 1) / 2 * ε) (φ₂ + (lam - 1) / 2 * ε))
      (𝓝[≠] 0)
      (𝓝 ((((-1 : ℝ) ^ n * ((m₁ + m₂) / 2 + (m₁ - m₂) * lam)) : ℝ) : ℂ)) := by
  have ht_half (ε : ℝ) :
      (β + (φ₁ + (lam + 1) / 2 * ε) + (φ₂ + (lam - 1) / 2 * ε)) / 2 =
        lam * ε / 2 + π / 2 + (n : ℤ) * π := by
    have ht' : β + φ₁ + φ₂ = (2 * (n : ℝ) + 1) * π := by exact_mod_cast ht
    linarith
  have hsin_div : Tendsto (fun ε : ℝ => sin (lam * ε / 2) / sin (ε / 4)) (𝓝[≠] 0) (𝓝 (2 * lam)) := by
    have hq := (tendsto_sin_mul_div (lam / 2)).div (tendsto_sin_mul_div (1 / 4))
      (by norm_num : (1 / 4 : ℝ) ≠ 0)
    have hval : (lam / 2) / (1 / 4 : ℝ) = 2 * lam := by ring
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Pi.div_apply, Set.mem_compl_iff, Set.mem_singleton_iff] at hε ⊢
    rw [show (lam / 2) * ε = lam * ε / 2 by ring, show (1 / 4 : ℝ) * ε = ε / 4 by ring]
    field_simp [hε]
  have hreal : Tendsto (fun ε : ℝ =>
      -((m₁ + m₂) / 2) * (cos (lam * ε / 2) * (-1 : ℝ) ^ n) +
        (m₁ - m₂) / 2 * (-sin (lam * ε / 2) * (-1 : ℝ) ^ n) * (cos (ε / 4) / sin (ε / 4)))
      (𝓝[≠] 0)
      (𝓝 (-((-1 : ℝ) ^ n * ((m₁ + m₂) / 2 + (m₁ - m₂) * lam)))) := by
    have hc1 : Tendsto (fun ε : ℝ => cos (lam * ε / 2)) (𝓝[≠] 0) (𝓝 1) := by
      have hcont : Continuous (fun ε : ℝ => cos (lam * ε / 2)) := by fun_prop
      simpa [cos_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    have hc4 : Tendsto (fun ε : ℝ => cos (ε / 4)) (𝓝[≠] 0) (𝓝 1) := by
      have hcont : Continuous (fun ε : ℝ => cos (ε / 4)) := by fun_prop
      simpa [cos_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    have h1 := (tendsto_const_nhds (x := -((m₁ + m₂) / 2))).mul
      (hc1.mul (tendsto_const_nhds (x := (-1 : ℝ) ^ n)))
    have h2 := ((tendsto_const_nhds (x := -((m₁ - m₂) / 2) * (-1 : ℝ) ^ n)).mul hc4).mul hsin_div
    have hsum := h1.add h2
    have htarget : -((m₁ + m₂) / 2) * (1 * (-1 : ℝ) ^ n) +
        -((m₁ - m₂) / 2) * (-1 : ℝ) ^ n * 1 * (2 * lam) =
        -((-1 : ℝ) ^ n * ((m₁ + m₂) / 2 + (m₁ - m₂) * lam)) := by ring
    rw [htarget] at hsum
    refine hsum.congr' ?_
    filter_upwards with ε
    ring
  have hexp : Tendsto (fun ε : ℝ => -Complex.exp ((ε / 2 : ℝ) * Complex.I))
      (𝓝[≠] 0) (𝓝 (-1 : ℂ)) := by
    have hcont : Continuous (fun ε : ℝ => -Complex.exp ((ε / 2 : ℝ) * Complex.I)) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hprod := hexp.mul (Complex.continuous_ofReal.tendsto _ |>.comp hreal)
  have hval : (-1 : ℂ) * ((-((-1 : ℝ) ^ n * ((m₁ + m₂) / 2 + (m₁ - m₂) * lam)) : ℝ) : ℂ) =
      ((((-1 : ℝ) ^ n * ((m₁ + m₂) / 2 + (m₁ - m₂) * lam)) : ℝ) : ℂ) := by push_cast; ring
  rw [hval] at hprod
  refine hprod.congr' ?_
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[≠] 0, 0 < |ε| ∧ |ε| < 4 * π := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 4 * π))] with ε hε hb
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
    exact ⟨abs_pos.mpr hε, hb⟩
  filter_upwards [hsmall] with ε ⟨hε0, hε4⟩
  have hsin_ne : sin (ε / 4) ≠ 0 := by
    intro hz
    have h0 := (sin_eq_zero_iff_of_lt_of_lt (by linarith [(abs_lt.mp hε4).1])
      (by linarith [(abs_lt.mp hε4).2])).mp hz
    have : ε = 0 := by linarith
    rw [this, abs_zero] at hε0
    exact lt_irrefl 0 hε0
  have hpf := (offDiagCoeff_pole_form m₁ m₂ β (φ₁ + (lam + 1) / 2 * ε) (φ₂ + (lam - 1) / 2 * ε) ε k
    (by linarith) hsin_ne).2
  simp only [Function.comp_def]
  rw [hpf, ht_half ε, sin_add_int_mul_pi, sin_add_pi_div_two, cos_add_int_mul_pi, cos_add_pi_div_two]
  push_cast
  ring

/-- Along the curved approach `t = t₀ + η, ε = η²` at a Case-3 indeterminate point (`m₁ ≠ m₂`,
`t₀ = (2n + 1)π`), `‖offDiagCoeff‖ → +∞` as `η → 0, η ≠ 0`. -/
theorem offDiagCoeff_indeterminate_diverges {m₁ m₂ β φ₁ φ₂ : ℝ} {k n : ℤ}
    (hφ : φ₁ - φ₂ = 2 * π + k * (4 * π))
    (ht : β + φ₁ + φ₂ = (2 * n + 1 : ℤ) * π)
    (hm : m₁ ≠ m₂) :
    Tendsto (fun η : ℝ =>
        ‖offDiagCoeff m₁ m₂ β (φ₁ + (η + η ^ 2) / 2) (φ₂ + (η - η ^ 2) / 2)‖)
      (𝓝[≠] 0) atTop := by
  have ht_half (η : ℝ) :
      (β + (φ₁ + (η + η ^ 2) / 2) + (φ₂ + (η - η ^ 2) / 2)) / 2 =
        η / 2 + π / 2 + (n : ℤ) * π := by
    have ht' : β + φ₁ + φ₂ = (2 * (n : ℝ) + 1) * π := by exact_mod_cast ht
    linarith
  have hprod_lim : Tendsto (fun η : ℝ =>
      (η : ℂ) * offDiagCoeff m₁ m₂ β (φ₁ + (η + η ^ 2) / 2) (φ₂ + (η - η ^ 2) / 2))
      (𝓝[≠] 0) (𝓝 ((((-1 : ℝ) ^ n * (m₁ - m₂)) : ℝ) : ℂ)) := by
    have hratio : Tendsto (fun η : ℝ => η * sin (η / 2) / sin (η ^ 2 / 4)) (𝓝[≠] 0) (𝓝 2) := by
      have h1 : Tendsto (fun η : ℝ => sin (η / 2) / η) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
        refine (tendsto_sin_mul_div (1 / 2)).congr' ?_
        filter_upwards with η; rw [show (1 / 2 : ℝ) * η = η / 2 by ring]
      have h2 : Tendsto (fun η : ℝ => sin (η ^ 2 / 4) / η ^ 2) (𝓝[≠] 0) (𝓝 (1 / 4)) := by
        have hsq : Tendsto (fun η : ℝ => η ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ))
              ((continuous_pow 2).tendsto (0 : ℝ))
          · filter_upwards [self_mem_nhdsWithin] with η hη
            exact pow_ne_zero 2 hη
        refine ((tendsto_sin_mul_div (1 / 4)).comp hsq).congr' ?_
        filter_upwards with η
        simp only [Function.comp_def]
        rw [show (1 / 4 : ℝ) * η ^ 2 = η ^ 2 / 4 by ring]
      have hq := h1.div h2 (by norm_num : (1 / 4 : ℝ) ≠ 0)
      have hval : (1 / 2 : ℝ) / (1 / 4 : ℝ) = 2 := by norm_num
      rw [hval] at hq
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      simp only [Pi.div_apply, Set.mem_compl_iff, Set.mem_singleton_iff] at hη ⊢
      field_simp [hη]
    have hreal : Tendsto (fun η : ℝ =>
        η * (-((m₁ + m₂) / 2) * (cos (η / 2) * (-1 : ℝ) ^ n) +
          (m₁ - m₂) / 2 * (-sin (η / 2) * (-1 : ℝ) ^ n) * (cos (η ^ 2 / 4) / sin (η ^ 2 / 4))))
        (𝓝[≠] 0) (𝓝 (-((-1 : ℝ) ^ n * (m₁ - m₂)))) := by
      have hc2 : Tendsto (fun η : ℝ => cos (η / 2)) (𝓝[≠] 0) (𝓝 1) := by
        have hcont : Continuous (fun η : ℝ => cos (η / 2)) := by fun_prop
        simpa [cos_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
      have hc4 : Tendsto (fun η : ℝ => cos (η ^ 2 / 4)) (𝓝[≠] 0) (𝓝 1) := by
        have hcont : Continuous (fun η : ℝ => cos (η ^ 2 / 4)) := by fun_prop
        simpa [cos_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
      have h1 : Tendsto (fun η : ℝ => η * (-((m₁ + m₂) / 2) * (cos (η / 2) * (-1 : ℝ) ^ n)))
          (𝓝[≠] 0) (𝓝 0) := by
        have hcont : Continuous (fun η : ℝ => η * (-((m₁ + m₂) / 2) * (cos (η / 2) * (-1 : ℝ) ^ n))) := by
          fun_prop
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ)) (hcont.tendsto 0)
      have h2 := ((tendsto_const_nhds (x := -((m₁ - m₂) / 2) * (-1 : ℝ) ^ n)).mul hc4).mul hratio
      have hsum := h1.add h2
      have htarget : (0 : ℝ) + -((m₁ - m₂) / 2) * (-1 : ℝ) ^ n * 1 * 2 =
          -((-1 : ℝ) ^ n * (m₁ - m₂)) := by ring
      rw [htarget] at hsum
      refine hsum.congr' ?_
      filter_upwards with η
      ring
    have hexp : Tendsto (fun η : ℝ => -Complex.exp ((η ^ 2 / 2 : ℝ) * Complex.I))
        (𝓝[≠] 0) (𝓝 (-1 : ℂ)) := by
      have hcont : Continuous (fun η : ℝ => -Complex.exp ((η ^ 2 / 2 : ℝ) * Complex.I)) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
    have hprod := hexp.mul (Complex.continuous_ofReal.tendsto _ |>.comp hreal)
    have hval : (-1 : ℂ) * ((-((-1 : ℝ) ^ n * (m₁ - m₂)) : ℝ) : ℂ) =
        ((((-1 : ℝ) ^ n * (m₁ - m₂)) : ℝ) : ℂ) := by push_cast; ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    have hsmall : ∀ᶠ η : ℝ in 𝓝[≠] 0, 0 < |η| ∧ |η| < 1 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with η hη hb
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hη
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
      exact ⟨abs_pos.mpr hη, hb⟩
    filter_upwards [hsmall] with η ⟨hη0, hη1⟩
    have hsq_pos : 0 < η ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hη0
    have hsq_lt : η ^ 2 < 4 * π := by
      have : η ^ 2 < 1 := by rw [← sq_abs]; nlinarith
      linarith [pi_gt_three]
    have hsin_ne : sin (η ^ 2 / 4) ≠ 0 :=
      (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
    have hpf := (offDiagCoeff_pole_form m₁ m₂ β (φ₁ + (η + η ^ 2) / 2) (φ₂ + (η - η ^ 2) / 2)
      (η ^ 2) k (by linarith) hsin_ne).2
    simp only [Function.comp_def]
    rw [hpf, ht_half η, sin_add_int_mul_pi, sin_add_pi_div_two, cos_add_int_mul_pi, cos_add_pi_div_two]
    push_cast
    ring
  have hne : ((((-1 : ℝ) ^ n * (m₁ - m₂)) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (sub_ne_zero.mpr hm)
  have hinv_abs : Tendsto (fun η : ℝ => |η|⁻¹) (𝓝[≠] 0) atTop := by
    have h1 : Tendsto (fun η : ℝ => |η|) (𝓝[≠] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa only [abs_zero] using tendsto_nhdsWithin_of_tendsto_nhds
          (s := ({0}ᶜ : Set ℝ)) (continuous_abs.tendsto (0 : ℝ))
      · filter_upwards [self_mem_nhdsWithin] with η hη
        exact abs_pos.mpr hη
    exact tendsto_inv_nhdsGT_zero.comp h1
  have hdiv := hprod_lim.norm.pos_mul_atTop (norm_pos_iff.mpr hne) hinv_abs
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hη
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |η|, mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hη), mul_one]

/-! ## Headline Provenance Records -/

def layer_K_below_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_157.layer_K_below"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def weak_coupling_bounds_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_157.weak_coupling_bounds"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def offDiagCoeff_pole_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_157.offDiagCoeff_pole"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 214
    lineEnd := 214
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_157
