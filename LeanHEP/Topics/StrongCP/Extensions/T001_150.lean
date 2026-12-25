import LeanHEP.Topics.StrongCP.Extensions.T001_45
import LeanHEP.Topics.StrongCP.Extensions.T001_142
import LeanHEP.Common.Provenance

/-!
# The first-order coefficient `K` at global minima of the finite-coupling potential

Ai:2025quf, arXiv:2511.04216v1, clearingcomment.tex lines 200-217.

`V(u,v) = -(a cos u + b cos v) - c cos(s-u-v)` is `reducedPotential a b c s`, and
`K a b u v = -(a sin((3u+v)/4) + b sin((u+3v)/4)) / (2 cos((u-v)/4))`.
`K` is `Re Kang a b 0 u v` of `T001_35` where `cos((u-v)/4) ≠ 0`.
Where that cosine vanishes Lean's division gives `K = 0`; no statement below
reads this value as physical, and vanishing statements assume the cosine is nonzero.

`K` is invariant under `(u,v) ↦ (u+2πj, v+2πj+4πl)` (`K_lattice`). By direct evaluation (not a
theorem here) it is not invariant under all `2π` shifts: `K(π,0) = -(a+b)/2`, `K(π,2π) = (a+b)/2`.

The last section concerns the choice between the first-order variations
`δU = i u₀ P u₀` and `δU = i U₀ P`, with `U₀ = u₀²`: for Hermitian `P` the `(0,1)` scalar
coefficients differ by the phase `exp(i(φ₁-φ₂)/2)`.
-/

open Real Matrix LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_116
open LeanHEP.Topics.StrongCP.NucleonSpurion

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_150

/-- The CP-odd first-order coefficient as a function of the two shifted phases. -/
def K (a b u v : ℝ) : ℝ :=
  -(a * sin ((3 * u + v) / 4) + b * sin ((u + 3 * v) / 4)) / (2 * cos ((u - v) / 4))

/-- `K` equals the real part of `Kang` of `T001_35`, for every split `β` of the
phases, when `cos((φ₁-φ₂)/4) ≠ 0`. -/
theorem K_eq_Kang (m₁ m₂ β φ₁ φ₂ : ℝ) (hc : cos ((φ₁ - φ₂) / 4) ≠ 0) :
    (Kang m₁ m₂ β φ₁ φ₂).re = K m₁ m₂ (β / 2 + φ₁) (β / 2 + φ₂) := by
  rw [Kang_re _ _ _ _ _ hc, K]
  rw [show (3 * (β / 2 + φ₁) + (β / 2 + φ₂)) / 4 = (β + φ₁ + φ₂) / 2 + (φ₁ - φ₂) / 4 by ring,
    show ((β / 2 + φ₁) + 3 * (β / 2 + φ₂)) / 4 = (β + φ₁ + φ₂) / 2 - (φ₁ - φ₂) / 4 by ring,
    show ((β / 2 + φ₁) - (β / 2 + φ₂)) / 4 = (φ₁ - φ₂) / 4 by ring]

/-- `K` is odd under simultaneous reversal of both phases. -/
theorem K_neg (a b u v : ℝ) : K a b (-u) (-v) = -K a b u v := by
  unfold K
  rw [show (3 * -u + -v) / 4 = -((3 * u + v) / 4) by ring,
    show (-u + 3 * -v) / 4 = -((u + 3 * v) / 4) by ring,
    show (-u - -v) / 4 = -((u - v) / 4) by ring, sin_neg, sin_neg, cos_neg]
  ring

/-- Invariance under the index-two lattice of `2π` shifts. -/
theorem K_lattice (a b u v : ℝ) (j l : ℤ) :
    K a b (u + j * (2 * π)) (v + j * (2 * π) + l * (4 * π)) = K a b u v := by
  unfold K
  rw [show (3 * (u + j * (2 * π)) + (v + j * (2 * π) + l * (4 * π))) / 4 =
      (3 * u + v) / 4 + (j : ℝ) * (2 * π) + (l : ℤ) * π by ring,
    show ((u + j * (2 * π)) + 3 * (v + j * (2 * π) + l * (4 * π))) / 4 =
      (u + 3 * v) / 4 + (j : ℝ) * (2 * π) + ((3 * l : ℤ) : ℝ) * π by push_cast; ring,
    show ((u + j * (2 * π)) - (v + j * (2 * π) + l * (4 * π))) / 4 =
      (u - v) / 4 - (l : ℤ) * π by ring]
  rw [sin_add_int_mul_pi, sin_add_int_mul_pi, cos_sub_int_mul_pi, sin_add_int_mul_two_pi,
    sin_add_int_mul_two_pi]
  have h3 : ((-1 : ℝ)) ^ (3 * l) = (-1) ^ l := by
    rw [_root_.zpow_mul]; norm_num
  have h1 : ((-1 : ℝ)) ^ l ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [h3]
  field_simp

/-- **Closed form at a stationary point.** Only `a sin u = b sin v` and
`cos((u-v)/4) ≠ 0` are used:
`K · 2(1+cos((u-v)/2)) = -((a+b) sin((u+v)/2) + 2 a sin u)`, and the factor on
the left is nonzero. -/
theorem K_closed {a b u v : ℝ} (h : a * sin u = b * sin v) (hc : cos ((u - v) / 4) ≠ 0) :
    2 * (1 + cos ((u - v) / 2)) ≠ 0 ∧
      K a b u v * (2 * (1 + cos ((u - v) / 2))) =
        -((a + b) * sin ((u + v) / 2) + 2 * (a * sin u)) := by
  obtain ⟨p, q, rfl, rfl⟩ : ∃ p q : ℝ, u = p + 2 * q ∧ v = p - 2 * q :=
    ⟨(u + v) / 2, (u - v) / 4, by ring, by ring⟩
  rw [show (p + 2 * q - (p - 2 * q)) / 4 = q by ring] at hc
  have h2 : 1 + cos (2 * q) = 2 * cos q ^ 2 := by rw [cos_two_mul]; ring
  unfold K
  rw [show (p + 2 * q - (p - 2 * q)) / 4 = q by ring,
    show (p + 2 * q - (p - 2 * q)) / 2 = 2 * q by ring,
    show (p + 2 * q + (p - 2 * q)) / 2 = p by ring,
    show (3 * (p + 2 * q) + (p - 2 * q)) / 4 = p + q by ring,
    show (p + 2 * q + 3 * (p - 2 * q)) / 4 = p - q by ring, h2]
  refine ⟨mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)), ?_⟩
  have hJ : 2 * (a * sin (p + 2 * q)) =
      a * sin (p + 2 * q) + b * sin (p - 2 * q) := by linarith
  rw [hJ, sin_add p q, sin_sub p q, sin_add p (2 * q), sin_sub p (2 * q), sin_two_mul,
    cos_two_mul]
  field_simp
  ring

/-- **Exact zero set at stationary points.** For `a,b > 0`, `a sin u = b sin v`
and `cos((u-v)/4) ≠ 0`, `K = 0` iff `sin u = 0` and `sin((u-v)/4) = 0`, that is,
`u ∈ πℤ` and `u - v ∈ 4πℤ`. Neither `c` nor minimality enters. -/
theorem K_eq_zero_iff {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a * sin u = b * sin v)
    (hc : cos ((u - v) / 4) ≠ 0) :
    K a b u v = 0 ↔ sin u = 0 ∧ sin ((u - v) / 4) = 0 := by
  obtain ⟨p, q, rfl, rfl⟩ : ∃ p q : ℝ, u = p + 2 * q ∧ v = p - 2 * q :=
    ⟨(u + v) / 2, (u - v) / 4, by ring, by ring⟩
  rw [show (p + 2 * q - (p - 2 * q)) / 4 = q by ring] at hc ⊢
  have hK : K a b (p + 2 * q) (p - 2 * q) = 0 ↔
      (a + b) * sin p * cos q + (a - b) * cos p * sin q = 0 := by
    unfold K
    rw [show (p + 2 * q - (p - 2 * q)) / 4 = q by ring,
      show (3 * (p + 2 * q) + (p - 2 * q)) / 4 = p + q by ring,
      show (p + 2 * q + 3 * (p - 2 * q)) / 4 = p - q by ring,
      div_eq_zero_iff, sin_add, sin_sub, neg_eq_zero]
    constructor
    · rintro (h' | h')
      · linear_combination h'
      · exact absurd h' (mul_ne_zero two_ne_zero hc)
    · intro h'; left; linear_combination h'
  have hE : (a - b) * sin p * cos (2 * q) + (a + b) * cos p * sin (2 * q) = 0 := by
    rw [sin_add p (2 * q), sin_sub p (2 * q)] at h
    linear_combination h
  have hsu : sin q = 0 → sin (p + 2 * q) = sin p := by
    intro hq
    rw [sin_add, sin_two_mul, cos_two_mul', hq]
    have : cos q ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq q]
    simp [this]
  rw [hK]
  constructor
  · intro hN
    have hD : 0 < (a + b) ^ 2 + 4 * a * b * cos (2 * q) := by
      rw [cos_two_mul]
      have : 0 < cos q ^ 2 := by positivity
      nlinarith [sq_nonneg (a - b), mul_pos (mul_pos ha hb) this]
    have e1 : sin p * (sin q * ((a + b) ^ 2 + 4 * a * b * cos (2 * q))) = 0 := by
      have : sin p * (sin q * ((a + b) ^ 2 + 4 * a * b * cos (2 * q))) =
          ((a + b) * sin p * cos q + (a - b) * cos p * sin q) * ((a + b) * sin (2 * q)) -
          ((a - b) * sin p * cos (2 * q) + (a + b) * cos p * sin (2 * q)) *
            ((a - b) * sin q) := by
        rw [sin_two_mul, cos_two_mul]
        ring
      rw [this, hN, hE]; ring
    have e2 : cos p * (sin q * ((a + b) ^ 2 + 4 * a * b * cos (2 * q))) = 0 := by
      have : cos p * (sin q * ((a + b) ^ 2 + 4 * a * b * cos (2 * q))) =
          ((a - b) * sin p * cos (2 * q) + (a + b) * cos p * sin (2 * q)) *
            ((a + b) * cos q) -
          ((a + b) * sin p * cos q + (a - b) * cos p * sin q) *
            ((a - b) * cos (2 * q)) := by
        rw [sin_two_mul, cos_two_mul]
        ring
      rw [this, hN, hE]; ring
    have hq : sin q = 0 := by
      have : sin q * ((a + b) ^ 2 + 4 * a * b * cos (2 * q)) = 0 := by
        linear_combination (sin p) * e1 + (cos p) * e2 -
          (sin q * ((a + b) ^ 2 + 4 * a * b * cos (2 * q))) * sin_sq_add_cos_sq p
      exact (mul_eq_zero.mp this).resolve_right hD.ne'
    have hp : sin p = 0 := by
      rw [hq, mul_zero, add_zero] at hN
      rcases mul_eq_zero.mp hN with h' | h'
      · exact (mul_eq_zero.mp h').resolve_left (by positivity)
      · exact absurd h' hc
    exact ⟨by rw [hsu hq, hp], hq⟩
  · rintro ⟨h1, hq⟩
    rw [hsu hq] at h1
    rw [h1, hq]; ring

/-- For `a,b,c > 0`, at a global minimum, `cos u = cos v = 1` occurs exactly for `s ∈ 2πℤ`, or
`s ∈ π + 2πℤ` with `c(a+b) ≤ ab`. -/
theorem aligned_min_iff {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    (cos u = 1 ∧ cos v = 1) ↔ (cos s = 1 ∨ (cos s = -1 ∧ c * (a + b) ≤ a * b)) := by
  have hsum : 0 < a + b := by positivity
  have congr_s (hs : sin s = 0) (hcs : cos s = -1) :
      reducedPotential a b c s = reducedPotential a b c π := by
    funext x y
    simp only [reducedPotential]
    rw [show s - x - y = s - (x + y) by ring, show π - x - y = π - (x + y) by ring,
      cos_sub s, cos_sub π, hs, hcs, cos_pi, sin_pi]
  have rad (x y : ℝ) (hx : radius a b (x + y) = a + b) (hmax : a + b ≤ a * b / c) :
      radius a b (x + y) = max |a - b| (min (a + b) (a * b / c)) := by
    rw [hx, min_eq_left hmax, max_eq_right]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · rintro ⟨hu, hv⟩
    have su : sin u = 0 := by
      have := sin_sq_add_cos_sq u
      rw [hu] at this
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have sv : sin v = 0 := by
      have := sin_sq_add_cos_sq v
      rw [hv] at this
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have hst := (stationary_of_min h).1
    rw [su, mul_zero] at hst
    have hsw : sin (s - u - v) = 0 := (mul_eq_zero.mp hst.symm).resolve_left hc.ne'
    have huv : cos (u + v) = 1 := by rw [cos_add, hu, hv, su]; ring
    have suv : sin (u + v) = 0 := by rw [sin_add, su, sv]; ring
    have hs : sin s = 0 := by
      have e : s = (s - u - v) + (u + v) := by ring
      rw [e, sin_add, hsw, suv]; ring
    rcases sin_eq_zero_iff_cos_eq.mp hs with h1 | h1
    · exact Or.inl h1
    · right
      refine ⟨h1, ?_⟩
      rw [congr_s hs h1] at h
      have hr := ((pi_global_min_iff ha hb hc u v).mp h).2
      have hR : radius a b (u + v) = a + b := by
        unfold radius
        rw [huv, show a ^ 2 + b ^ 2 + 2 * a * b * 1 = (a + b) ^ 2 by ring,
          sqrt_sq hsum.le]
      rw [hR] at hr
      have habs : |a - b| < a + b := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hm : a + b ≤ min (a + b) (a * b / c) := by
        rcases le_max_iff.mp hr.le with h' | h'
        · exact absurd h' (not_le.mpr habs)
        · exact h'
      have := (le_min_iff.mp hm).2
      rw [le_div_iff₀ hc] at this
      linarith
  · rintro (h1 | ⟨h1, hw⟩)
    · have hs : sin s = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inl h1)
      have h0 := h 0 0
      simp only [reducedPotential, cos_zero, sub_zero, h1] at h0
      have := neg_one_le_cos u
      have := neg_one_le_cos v
      have := cos_le_one u
      have := cos_le_one v
      have := cos_le_one (s - u - v)
      have p1 : 0 ≤ a * (1 - cos u) := mul_nonneg ha.le (by linarith)
      have p2 : 0 ≤ b * (1 - cos v) := mul_nonneg hb.le (by linarith)
      have p3 : 0 ≤ c * (1 - cos (s - u - v)) := mul_nonneg hc.le (by linarith)
      have q1 : a * (1 - cos u) = 0 := by linarith
      have q2 : b * (1 - cos v) = 0 := by linarith
      have r1 := (mul_eq_zero.mp q1).resolve_left ha.ne'
      have r2 := (mul_eq_zero.mp q2).resolve_left hb.ne'
      exact ⟨by linarith, by linarith⟩
    · have hs : sin s = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inr h1)
      rw [congr_s hs h1] at h
      obtain ⟨he, hr⟩ := (pi_global_min_iff ha hb hc u v).mp h
      have hmax : a + b ≤ a * b / c := by rw [le_div_iff₀ hc]; linarith
      have hR : radius a b (u + v) = a + b := by
        rw [hr, min_eq_left hmax, max_eq_right]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [hR] at he
      have p1 : 0 ≤ a * (1 - cos u) := mul_nonneg ha.le (by linarith [cos_le_one u])
      have p2 : 0 ≤ b * (1 - cos v) := mul_nonneg hb.le (by linarith [cos_le_one v])
      have r1 := (mul_eq_zero.mp (show a * (1 - cos u) = 0 by linarith)).resolve_left ha.ne'
      have r2 := (mul_eq_zero.mp (show b * (1 - cos v) = 0 by linarith)).resolve_left hb.ne'
      exact ⟨by linarith, by linarith⟩

/-- **When `K` vanishes at a global minimum.** For `a,b,c > 0`, a global minimum
`(u,v)` (any real lift) with `cos((u-v)/4) ≠ 0` has `K = 0` iff `s ∈ 2πℤ`, or
`s ∈ π + 2πℤ` and `c(a+b) ≤ ab`. -/
theorem K_min_eq_zero_iff {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) (hq : cos ((u - v) / 4) ≠ 0) :
    K a b u v = 0 ↔ (cos s = 1 ∨ (cos s = -1 ∧ c * (a + b) ≤ a * b)) := by
  have hst := stationary_of_min h
  have hab : a * sin u = b * sin v := hst.1.trans hst.2.symm
  rw [K_eq_zero_iff ha hb hab hq, ← aligned_min_iff ha hb hc h]
  constructor
  · rintro ⟨su, sq⟩
    have e : v = u - 2 * (2 * ((u - v) / 4)) := by ring
    have c4 : cos (2 * (2 * ((u - v) / 4))) = 1 := by
      rw [cos_two_mul, cos_two_mul', sq]
      have : cos ((u - v) / 4) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq ((u - v) / 4)]
      rw [this]; norm_num
    have s4 : sin (2 * (2 * ((u - v) / 4))) = 0 := by
      rw [sin_two_mul, sin_two_mul, sq]; ring
    have cv : cos v = cos u := by
      conv_lhs => rw [e]
      rw [cos_sub, c4, s4]; ring
    have sv : sin v = 0 := by
      conv_lhs => rw [e]
      rw [sin_sub, c4, s4, su]; ring
    rcases sin_eq_zero_iff_cos_eq.mp su with h1 | h1
    · exact ⟨h1, cv.trans h1⟩
    · exfalso
      have h0 := h 0 0
      simp only [reducedPotential, cos_zero, sub_zero, h1, cv] at h0
      have e2 : cos (s - u - v) = cos s := by
        rw [show s - u - v = s - (u + v) by ring, cos_sub, cos_add, sin_add, su, sv, h1, cv, h1]
        ring
      rw [e2] at h0
      linarith
  · rintro ⟨cu, cv⟩
    have su : sin u = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inl cu)
    have sv : sin v = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inl cv)
    refine ⟨su, ?_⟩
    have h2 : sin (2 * ((u - v) / 4)) = 0 := by
      rw [show 2 * ((u - v) / 4) = u / 2 - v / 2 by ring, sin_sub]
      have half (x : ℝ) (hx : cos x = 1) : sin (x / 2) = 0 := by
        have h3 := cos_two_mul' (x / 2)
        rw [show 2 * (x / 2) = x by ring, hx] at h3
        have := sin_sq_add_cos_sq (x / 2)
        exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
      rw [half u cu, half v cv]; ring
    rw [sin_two_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_right hq |> fun h3 =>
      (mul_eq_zero.mp h3).resolve_left two_ne_zero

/-- Some global minimum lift has `cos((u-v)/4) ≠ 0`, so `K` is defined there (all real `a,b,c,s`). -/
theorem exists_defined_min (a b c s : ℝ) :
    ∃ u v, IsGlobalMinimizer (reducedPotential a b c s) u v ∧ cos ((u - v) / 4) ≠ 0 := by
  obtain ⟨u, v, h⟩ := T001_142.reduced_attained a b c s
  by_cases hq : cos ((u - v) / 4) = 0
  · refine ⟨u + 2 * π, v, ?_, ?_⟩
    · intro x y
      have e : reducedPotential a b c s (u + 2 * π) v = reducedPotential a b c s u v := by
        simp only [reducedPotential]
        rw [cos_add_two_pi, show s - (u + 2 * π) - v = s - u - v - 2 * π by ring, cos_sub_two_pi]
      rw [e]; exact h x y
    · rw [show (u + 2 * π - v) / 4 = (u - v) / 4 + π / 2 by ring, cos_add_pi_div_two, neg_ne_zero]
      intro hs
      have := sin_sq_add_cos_sq ((u - v) / 4)
      rw [hs, hq] at this
      norm_num at this
  · exact ⟨u, v, h, hq⟩

/-- **Classification of the parameters.** For `a,b,c > 0`, `K` vanishes at every
global minimum lift with `cos((u-v)/4) ≠ 0` iff `s ∈ 2πℤ`, or `s ∈ π + 2πℤ` and
`c(a+b) ≤ ab`. Otherwise it vanishes at none of them (`K_min_eq_zero_iff`). -/
theorem K_all_min_zero_iff {a b c s : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ u v, IsGlobalMinimizer (reducedPotential a b c s) u v → cos ((u - v) / 4) ≠ 0 →
      K a b u v = 0) ↔ (cos s = 1 ∨ (cos s = -1 ∧ c * (a + b) ≤ a * b)) := by
  constructor
  · intro H
    obtain ⟨u, v, h, hq⟩ := exists_defined_min a b c s
    exact (K_min_eq_zero_iff ha hb hc h hq).mp (H u v h hq)
  · intro H u v h hq
    exact (K_min_eq_zero_iff ha hb hc h hq).mpr H

/-- For `s ∈ 2πℤ` the lift `(2π,0)` of the minimum is a global minimum at which
the denominator of `K` vanishes. Here `a,b,c ≥ 0`. -/
theorem singular_lift {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : cos s = 1) :
    IsGlobalMinimizer (reducedPotential a b c s) (2 * π) 0 ∧ cos ((2 * π - 0) / 4) = 0 := by
  constructor
  · intro x y
    simp only [reducedPotential, cos_two_pi, cos_zero, sub_zero, cos_sub_two_pi, hs]
    have h1 := mul_le_mul_of_nonneg_left (cos_le_one x) ha
    have h2 := mul_le_mul_of_nonneg_left (cos_le_one y) hb
    have h3 := mul_le_mul_of_nonneg_left (cos_le_one (s - x - y)) hc
    linarith
  · rw [show (2 * π - 0) / 4 = π / 2 by ring, cos_pi_div_two]

/-- At `s = π`, `0 < a`, `0 < b`, `0 < c` and `c(b-a) ≥ ab` (hence `a < b`), the
point `(π,0)` is a global minimum, and there `K = -(a+b)/2`. -/
theorem pi_boundary_min {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * b ≤ c * (b - a)) :
    IsGlobalMinimizer (reducedPotential a b c π) π 0 ∧ K a b π 0 = -(a + b) / 2 := by
  have hab : a < b := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hc.le (show b - a ≤ 0 by linarith [not_lt.mp hcon])
    linarith [mul_pos ha hb]
  constructor
  · rw [pi_global_min_iff ha hb hc]
    have hR : radius a b (π + 0) = b - a := by
      unfold radius
      rw [add_zero, cos_pi, show a ^ 2 + b ^ 2 + 2 * a * b * -1 = (b - a) ^ 2 by ring,
        sqrt_sq (by linarith)]
    refine ⟨by rw [hR, cos_pi, cos_zero]; ring, ?_⟩
    have hq : a * b / c ≤ b - a := by rw [div_le_iff₀ hc]; linarith
    have h1 : min (a + b) (a * b / c) ≤ b - a := le_trans (min_le_right _ _) hq
    rw [hR, abs_of_nonpos (by linarith), neg_sub, max_eq_left h1]
  · unfold K
    rw [show (3 * π + 0) / 4 = π - π / 4 by ring, show (π + 3 * 0) / 4 = π / 4 by ring,
      show (π - 0) / 4 = π / 4 by ring, sin_pi_sub, sin_pi_div_four, cos_pi_div_four]
    have : (√2 : ℝ) ≠ 0 := by positivity
    field_simp

/-! ## Large coupling -/

/-- For `a,b > 0`, the value of `K` at constrained maximisers of `a cos u + b cos v` with `u+v = t`
(`K_constrained`, on lifts with `cos((u-v)/4) ≠ 0`), written without removable singularities. It is used for `t ∈ [-π,π]`. -/
def Kstar (a b t : ℝ) : ℝ :=
  -(sin (t / 2) * ((a + b) ^ 2 + 4 * a * b * cos (t / 2) ^ 2)) /
    (2 * (a + b + radius a b t * cos (t / 2)))

lemma cos_half_nonneg {t : ℝ} (ht : |t| ≤ π) : 0 ≤ cos (t / 2) := by
  have h := abs_le.mp ht
  exact cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩

lemma Kstar_den_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : |t| ≤ π) :
    0 < a + b + radius a b t * cos (t / 2) := by
  have := mul_nonneg (radius_nonneg a b t) (cos_half_nonneg ht)
  linarith

lemma radius_sq_half (a b t : ℝ) :
    radius a b t ^ 2 = (a + b) ^ 2 * cos (t / 2) ^ 2 + (a - b) ^ 2 * (1 - cos (t / 2) ^ 2) := by
  have h : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; congr 1; ring
  rw [radius_sq, h]; ring

/-- **Constrained value.** For `a,b > 0`, `t ∈ [-π,π]`, any lift with `u+v = t`,
`a sin u = b sin v`, `a cos u + b cos v = R(t)` (a constrained minimiser) and
`cos((u-v)/4) ≠ 0` has `K = Kstar a b t`. This includes `a = b`, `t = ±π`. -/
theorem K_constrained {a b u v t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : |t| ≤ π)
    (hsum : u + v = t) (hst : a * sin u = b * sin v)
    (hmax : a * cos u + b * cos v = radius a b t) (hq : cos ((u - v) / 4) ≠ 0) :
    K a b u v = Kstar a b t := by
  obtain ⟨hne, hK⟩ := K_closed hst hq
  obtain ⟨p, m, rfl, rfl⟩ : ∃ p m : ℝ, u = p + m ∧ v = p - m :=
    ⟨(u + v) / 2, (u - v) / 2, by ring, by ring⟩
  have htp : t = 2 * p := by linarith
  subst htp
  rw [show (p + m - (p - m)) / 2 = m by ring] at hne hK
  rw [show (p + m + (p - m)) / 2 = p by ring] at hK
  have hcp : 0 ≤ cos p := by
    have := cos_half_nonneg ht
    rwa [show 2 * p / 2 = p by ring] at this
  have hden := Kstar_den_pos ha hb ht
  have hR2 := radius_sq_half a b (2 * p)
  unfold Kstar
  rw [show 2 * p / 2 = p by ring] at *
  rw [eq_div_iff (mul_ne_zero two_ne_zero hden.ne')]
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
  have hRJ : R * (a * sin (p + m)) = a * b * (2 * sin p * cos p) := by
    rw [sin_add]
    linear_combination (a * sin p) * hC + (a * cos p) * hS
  rcases (radius_nonneg a b (2 * p)).eq_or_lt with h0 | hpos
  · rw [← hRdef] at h0
    have hz := (radius_eq_zero_iff ha hb (2 * p)).mp h0.symm
    obtain ⟨hab, hc2⟩ := hz
    rw [cos_two_mul] at hc2
    have hcp0 : cos p = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have hu : sin (p + m) = sin p * cos m := by rw [sin_add, hcp0]; ring
    subst hab
    have : K a a (p + m) (p - m) = -(a * sin p) := by
      apply mul_right_cancel₀ hne
      rw [hK, hu]; ring
    rw [this, ← h0, hcp0]; ring
  · rw [← hRdef] at hpos
    apply mul_left_cancel₀ (mul_ne_zero hpos.ne' hne)
    have key : R * (K a b (p + m) (p - m) * (2 * (1 + cos m))) =
        -(R * ((a + b) * sin p) + 4 * a * b * (2 * sin p * cos p) / 2) := by
      rw [hK]; linear_combination (-2 : ℝ) * hRJ
    have hcm : R * (2 * (1 + cos m)) = 2 * (R + (a + b) * cos p) := by
      linear_combination (2 : ℝ) * hC
    have alg : (R * (a + b) + 4 * a * b * cos p) * (a + b + R * cos p) =
        ((a + b) ^ 2 + 4 * a * b * cos p ^ 2) * (R + (a + b) * cos p) := by
      linear_combination ((a + b) * cos p) * hR2
    linear_combination (2 * (a + b + R * cos p)) * key - (2 * sin p) * alg +
      (sin p * ((a + b) ^ 2 + 4 * a * b * cos p ^ 2)) * hcm

/-- `|Kstar| ≤ (a+b)/2` on `[-π,π]`. -/
theorem Kstar_abs_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : |t| ≤ π) :
    |Kstar a b t| ≤ (a + b) / 2 := by
  have hden := Kstar_den_pos ha hb ht
  have hc := cos_half_nonneg ht
  have hR := radius_nonneg a b t
  have hR2 := radius_sq_half a b t
  have hRge : (a + b) * cos (t / 2) ≤ radius a b t := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hR ?_
    have : cos (t / 2) ^ 2 ≤ 1 := cos_sq_le_one _
    nlinarith [mul_nonneg (sq_nonneg (a - b)) (sub_nonneg.mpr this)]
  have hN : 0 ≤ (a + b) ^ 2 + 4 * a * b * cos (t / 2) ^ 2 := by
    have := mul_nonneg (mul_pos ha hb).le (sq_nonneg (cos (t / 2)))
    nlinarith [sq_nonneg (a + b)]
  unfold Kstar
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg hN, abs_of_pos (mul_pos two_pos hden),
    div_le_iff₀ (mul_pos two_pos hden)]
  have h1 := mul_le_mul_of_nonneg_right (abs_sin_le_one (t / 2)) hN
  have h2 := mul_le_mul_of_nonneg_right hRge hc
  have h3 := mul_le_mul_of_nonneg_left h2 (add_pos ha hb).le
  have h4 := mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (cos (t / 2)))
  nlinarith

lemma radius_lipschitz_right {a b t t' : ℝ} (hb : 0 ≤ b) :
    |radius a b t - radius a b t'| ≤ b * |t - t'| := by
  have e (x : ℝ) : (⟨a + b * cos x, b * sin x⟩ : ℂ) = a + b * Complex.exp (Complex.I * x) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
  rw [radius_eq_norm, radius_eq_norm, e, e]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have f : (a : ℂ) + b * Complex.exp (Complex.I * t) - (a + b * Complex.exp (Complex.I * t')) =
      b * Complex.exp (Complex.I * t') * (Complex.exp (Complex.I * (t - t' : ℝ)) - 1) := by
    have : Complex.exp (Complex.I * t) =
        Complex.exp (Complex.I * t') * Complex.exp (Complex.I * (t - t' : ℝ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  rw [f, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
    Real.norm_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left
    ((Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)) hb

/-- **Uniform Lipschitz bound.** `|Kstar a b t - Kstar a b t'| ≤ (a+b)|t-t'|` for
`a,b > 0` and `t,t' ∈ [-π,π]`, including the neighbourhood of `a = b`, `t = ±π`. -/
theorem Kstar_lipschitz {a b t t' : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : |t| ≤ π)
    (ht' : |t'| ≤ π) : |Kstar a b t - Kstar a b t'| ≤ (a + b) * |t - t'| := by
  have hab : 0 < a + b := add_pos ha hb
  have half (x y : ℝ) : |x / 2 - y / 2| = |x - y| / 2 := by
    rw [show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div, abs_two]
  have hs : |sin (t / 2) - sin (t' / 2)| ≤ |t - t'| / 2 := by
    have := lipschitzWith_sin.dist_le_mul (t / 2) (t' / 2)
    simpa [Real.dist_eq, half] using this
  have hco : |cos (t / 2) - cos (t' / 2)| ≤ |t - t'| / 2 := by
    have := lipschitzWith_cos.dist_le_mul (t / 2) (t' / 2)
    simpa [Real.dist_eq, half] using this
  have hRl : |radius a b t - radius a b t'| ≤ (a + b) / 2 * |t - t'| := by
    have h1 := radius_lipschitz_right (a := a) (b := b) (t := t) (t' := t') hb.le
    have h2 := radius_lipschitz_right (a := b) (b := a) (t := t) (t' := t') ha.le
    rw [error_radius_comm b a, error_radius_comm b a] at h2
    linarith
  have hR' : radius a b t' ≤ a + b := (crossover_radius_bounds ha hb t').2
  have hR0 := radius_nonneg a b t'
  have hc := cos_half_nonneg ht
  have hc1 := cos_le_one (t / 2)
  let N (x : ℝ) := sin (x / 2) * ((a + b) ^ 2 + 4 * a * b * cos (x / 2) ^ 2)
  let D (x : ℝ) := 2 * (a + b + radius a b x * cos (x / 2))
  have hN : |N t - N t'| ≤ (a + b) ^ 2 * |t - t'| := by
    set x := sin (t / 2) with hx
    set y := sin (t' / 2) with hy
    have e : N t - N t' = (x - y) * ((a + b) ^ 2 + 4 * a * b - 4 * a * b * (x ^ 2 + x * y + y ^ 2)) := by
      simp only [N, ← hx, ← hy]
      rw [cos_sq', cos_sq', ← hx, ← hy]; ring
    have x1 : |x| ≤ 1 := abs_sin_le_one _
    have y1 : |y| ≤ 1 := abs_sin_le_one _
    have q0 : 0 ≤ x ^ 2 + x * y + y ^ 2 := by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    have q3 : x ^ 2 + x * y + y ^ 2 ≤ 3 := by
      have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) x1
      have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) y1
      nlinarith [sq_nonneg (x - y)]
    have hab4 : 4 * a * b ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have p0 := mul_nonneg (show 0 ≤ 4 * a * b by positivity) q0
    have p3 := mul_le_mul_of_nonneg_left q3 (show 0 ≤ 4 * a * b by positivity)
    have hM : |(a + b) ^ 2 + 4 * a * b - 4 * a * b * (x ^ 2 + x * y + y ^ 2)| ≤
        2 * (a + b) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b)]
    rw [e, abs_mul]
    have := mul_le_mul hs hM (abs_nonneg _) (by positivity)
    nlinarith
  have hD : |D t - D t'| ≤ 2 * (a + b) * |t - t'| := by
    have e : D t - D t' = 2 * ((radius a b t - radius a b t') * cos (t / 2) +
        radius a b t' * (cos (t / 2) - cos (t' / 2))) := by simp only [D]; ring
    have h1 : |(radius a b t - radius a b t') * cos (t / 2)| ≤ (a + b) / 2 * |t - t'| := by
      rw [abs_mul, abs_of_nonneg hc]
      exact (mul_le_of_le_one_right (abs_nonneg _) hc1).trans hRl
    have h2 : |radius a b t' * (cos (t / 2) - cos (t' / 2))| ≤ (a + b) * (|t - t'| / 2) := by
      rw [abs_mul, abs_of_nonneg hR0]
      exact mul_le_mul hR' hco (abs_nonneg _) hab.le
    rw [e, abs_mul, abs_two]
    have := abs_add_le ((radius a b t - radius a b t') * cos (t / 2))
      (radius a b t' * (cos (t / 2) - cos (t' / 2)))
    linarith
  have hDt : 2 * (a + b) ≤ D t := by
    have := mul_nonneg (radius_nonneg a b t) hc
    simp only [D]; linarith
  have hDpos : 0 < D t := by linarith
  have hDpos' : 0 < D t' := mul_pos two_pos (Kstar_den_pos ha hb ht')
  have hK' := Kstar_abs_le ha hb ht'
  have eK (x : ℝ) : Kstar a b x = -(N x / D x) := by simp only [Kstar, N, D, neg_div]
  have e : Kstar a b t - Kstar a b t' =
      (-(N t - N t') - Kstar a b t' * (D t - D t')) / D t := by
    rw [eK, eK]; field_simp; ring
  have hnum : |-(N t - N t') - Kstar a b t' * (D t - D t')| ≤
      (a + b) * |t - t'| * (2 * (a + b)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    have := mul_le_mul hK' hD (abs_nonneg _) (by positivity)
    nlinarith
  rw [e, abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
  exact hnum.trans (mul_le_mul_of_nonneg_left hDt (by positivity))

/-- **Location of the principal global minimum.** For `a,b > 0`, `c > min a b`,
`s ∈ [0,π]`, a global minimum with `u,v ∈ (-π,π]` and `sin u ≥ 0` satisfies
`u+v = s-w` exactly, with `0 ≤ w ≤ arcsin(min a b / c)` and `c sin w = a sin u`.
When `s = π` and two mirror minima exist, the sign condition selects one of them. -/
theorem principal_min {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : min a b < c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ π) (hu : u ∈ Set.Ioc (-π) π) (hv : v ∈ Set.Ioc (-π) π)
    (hsu : 0 ≤ sin u) (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    ∃ w, 0 ≤ w ∧ w ≤ arcsin (min a b / c) ∧ u + v = s - w ∧ c * sin w = a * sin u := by
  have hc0 : 0 < c := lt_trans (lt_min ha hb) hc
  have hst := stationary_of_min h
  have hab : a * sin u = b * sin v := hst.1.trans hst.2.symm
  obtain ⟨k, hk⟩ := min_near_even_period ha hb hc h
  set w := s - u - v - k * (2 * π) with hw
  have hwa : w ≤ π / 2 ∧ -(π / 2) ≤ w :=
    ⟨(abs_le.mp hk).2.trans (arcsin_le_pi_div_two _),
      (neg_le_neg (arcsin_le_pi_div_two _)).trans (abs_le.mp hk).1⟩
  have hsw : sin w = sin (s - u - v) := by rw [hw, sin_sub_int_mul_two_pi]
  have hcw : c * sin w = a * sin u := by rw [hsw]; exact hst.1.symm
  have hJ : 0 ≤ a * sin u := mul_nonneg ha.le hsu
  have hw0 : 0 ≤ w := by
    by_contra hn
    have hn := not_le.mp hn
    have := sin_neg_of_neg_of_neg_pi_lt hn (by linarith [pi_pos, hwa.2])
    have := mul_neg_of_pos_of_neg hc0 this
    linarith
  refine ⟨w, hw0, (abs_le.mp hk).2, ?_, hcw⟩
  have hsum : u + v = s - w - k * (2 * π) := by rw [hw]; ring
  have hk0 : k = 0 := by
    have pp := pi_pos
    have bound (x y : ℝ) (e : u + v - (s - w) = y - x) : u + v - (s - w) = -(k * (2 * π)) := by
      rw [hsum]; ring
    have key : -(2 * π) < u + v - (s - w) ∧ u + v - (s - w) < 2 * π := by
      rcases hJ.eq_or_lt with hz | hpos
      · have su : sin u = 0 := (mul_eq_zero.mp hz.symm).resolve_left ha.ne'
        have sv : sin v = 0 := by
          rw [← hz] at hab
          exact (mul_eq_zero.mp hab.symm).resolve_left hb.ne'
        have sw : sin w = 0 := by
          rw [← hz] at hcw
          exact (mul_eq_zero.mp hcw).resolve_left hc0.ne'
        have wz : w = 0 :=
          (sin_eq_zero_iff_of_lt_of_lt (by linarith [hwa.2]) (by linarith [hwa.1])).mp sw
        have vals (x : ℝ) (hx : x ∈ Set.Ioc (-π) π) (sx : sin x = 0) : x = 0 ∨ x = π := by
          rcases hx.2.eq_or_lt with h' | h'
          · exact Or.inr h'
          · exact Or.inl ((sin_eq_zero_iff_of_lt_of_lt hx.1 h').mp sx)
        rcases hs0.eq_or_lt with hs | hs
        · have h' : IsGlobalMinimizer (reducedPotential a b c 0) u v := by rw [hs]; exact h
          have hr := T001_134.residual_zero ha hb hc0 h'
          have z (x : ℝ) (hx : x = 0 ∨ x = π) (cx : cos x = 1) : x = 0 := by
            rcases hx with h' | h'
            · exact h'
            · rw [h', cos_pi] at cx; norm_num at cx
          have zu := z u (vals u hu su) hr.1
          have zv := z v (vals v hv sv) hr.2.1
          rw [zu, zv, wz, ← hs]
          constructor <;> linarith
        · rcases vals u hu su with h1 | h1 <;> rcases vals v hv sv with h2 | h2 <;>
            rw [h1, h2, wz] <;> constructor <;> linarith
      · have su : 0 < sin u := pos_of_mul_pos_right hpos ha.le
        have sv : 0 < sin v := pos_of_mul_pos_right (hab ▸ hpos) hb.le
        have inpos (x : ℝ) (hx : x ∈ Set.Ioc (-π) π) (sx : 0 < sin x) : 0 < x ∧ x < π := by
          constructor
          · by_contra hn
            have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hn) hx.1.le
            linarith
          · refine lt_of_le_of_ne hx.2 (fun e => ?_)
            rw [e, sin_pi] at sx
            exact lt_irrefl _ sx
        have iu := inpos u hu su
        have iv := inpos v hv sv
        have hR := min_radius_pos ha h
        have hJR := min_current_radius h hab
        have suv : 0 < sin (u + v) := by
          have : 0 < a * b * sin (u + v) := hJR ▸ mul_pos hpos hR
          exact pos_of_mul_pos_right this (mul_pos ha hb).le
        have e : sin (s - w) = sin (u + v) := by
          rw [show u + v = s - w - k * (2 * π) by exact hsum, sin_sub_int_mul_two_pi]
        have hsw0 : 0 < s - w := by
          by_contra hn
          have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hn)
            (by linarith [hwa.1] : -π ≤ s - w)
          linarith
        constructor <;> linarith [iu.1, iu.2, iv.1, iv.2, hwa.1, hwa.2]
    have e : u + v - (s - w) = -(k * (2 * π)) := by rw [hsum]; ring
    rw [e] at key
    have h1 : (k : ℝ) < 1 := by
      by_contra hn
      have := mul_le_mul_of_nonneg_right (not_lt.mp hn) (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith [key.1]
    have h2 : (-1 : ℝ) < k := by
      by_contra hn
      have := mul_le_mul_of_nonneg_right (not_lt.mp hn) (by positivity : (0 : ℝ) ≤ 2 * π)
      linarith [key.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    omega
  rw [hsum, hk0]; simp

/-- **Finite coupling against the constrained value.** Under the hypotheses of
`principal_min`, `K(u,v) = Kstar a b (u+v)` at the finite-`c` minimum, and
`|K(u,v) - Kstar a b s| ≤ (a+b) arcsin(min a b / c)`. -/
theorem K_min_error {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : min a b < c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ π) (hu : u ∈ Set.Ioc (-π) π) (hv : v ∈ Set.Ioc (-π) π)
    (hsu : 0 ≤ sin u) (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    K a b u v = Kstar a b (u + v) ∧
      |K a b u v - Kstar a b s| ≤ (a + b) * arcsin (min a b / c) := by
  obtain ⟨w, w0, w1, hsum, -⟩ := principal_min ha hb hc hs0 hs1 hu hv hsu h
  have hw2 : w ≤ π / 2 := w1.trans (arcsin_le_pi_div_two _)
  have ht : |u + v| ≤ π := by
    rw [hsum, abs_le]; constructor <;> linarith [pi_pos]
  have hq : cos ((u - v) / 4) ≠ 0 := by
    refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> linarith [hu.1, hu.2, hv.1, hv.2]
  have hst := stationary_of_min h
  have h1 : K a b u v = Kstar a b (u + v) :=
    K_constrained ha hb ht rfl (hst.1.trans hst.2.symm) ((global_min_iff_envelope ..).mp h).1 hq
  refine ⟨h1, ?_⟩
  rw [h1]
  refine (Kstar_lipschitz ha hb ht (abs_le.mpr ⟨by linarith [pi_pos], hs1⟩)).trans ?_
  rw [hsum, show s - w - s = -w by ring, abs_neg, abs_of_nonneg w0]
  exact mul_le_mul_of_nonneg_left w1 (add_pos ha hb).le

/-- The same error bound in algebraic form:
`|K - Kstar a b s| ≤ (a+b) (π/2) min a b / c`. -/
theorem K_min_error_linear {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : min a b < c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ π) (hu : u ∈ Set.Ioc (-π) π) (hv : v ∈ Set.Ioc (-π) π)
    (hsu : 0 ≤ sin u) (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    |K a b u v - Kstar a b s| ≤ (a + b) * (π / 2 * (min a b / c)) := by
  refine (K_min_error ha hb hc hs0 hs1 hu hv hsu h).2.trans
    (mul_le_mul_of_nonneg_left ?_ (add_pos ha hb).le)
  have hc0 : 0 < c := lt_trans (lt_min ha hb) hc
  have hx0 : 0 ≤ min a b / c := div_nonneg (le_min ha.le hb.le) hc0.le
  have hx1 : min a b / c ≤ 1 := (div_le_one hc0).mpr hc.le
  have h1 := mul_le_sin (arcsin_nonneg.mpr hx0) (arcsin_le_pi_div_two (min a b / c))
  rw [sin_arcsin (by linarith) hx1] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ π / 2)
  have e : π / 2 * (2 / π * arcsin (min a b / c)) = arcsin (min a b / c) := by
    field_simp
  linarith

/-- For `a,b,c > 0` and `0 < s < π`, `sin u > 0` at every global minimum. -/
theorem sin_min_pos {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs0 : 0 < s) (hs1 : s < π) (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    0 < sin u := by
  obtain ⟨d, d0, d1, -, hsin, -⟩ := T001_134.interior ha hb hc hs0 hs1 h
  have h1 := (stationary_of_min h).1
  rw [hsin] at h1
  have : 0 < a * sin u := by
    rw [h1]; exact mul_pos hc (sin_pos_of_pos_of_lt_pi d0 (by linarith))
  exact pos_of_mul_pos_right this ha.le

/-- Value of the constrained coefficient at `t = π`. -/
theorem Kstar_pi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Kstar a b π = -(a + b) / 2 := by
  have : a + b ≠ 0 := (add_pos ha hb).ne'
  have e : (a + b) ^ 2 = (a + b) * (a + b) := sq _
  rw [Kstar, sin_pi_div_two, cos_pi_div_two,
    show (1 : ℝ) * ((a + b) ^ 2 + 4 * a * b * 0 ^ 2) = (a + b) * (a + b) by ring,
    show 2 * (a + b + radius a b π * 0) = 2 * (a + b) by ring]
  field_simp

/-- Quotient form of `Kstar` for `a,b > 0`, `t ∈ [-π,π]` and `sin(t/2) ≠ 0`:
`Kstar = -(a+b - R(t) cos(t/2)) / (2 sin(t/2))`. -/
theorem Kstar_quotient {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : |t| ≤ π)
    (hs : sin (t / 2) ≠ 0) :
    Kstar a b t = -(a + b - radius a b t * cos (t / 2)) / (2 * sin (t / 2)) := by
  have hden := Kstar_den_pos ha hb ht
  have hR2 := radius_sq_half a b t
  unfold Kstar
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hden.ne') (mul_ne_zero two_ne_zero hs)]
  have h1 := sin_sq_add_cos_sq (t / 2)
  linear_combination (-2 * cos (t / 2) ^ 2) * hR2 -
    2 * ((a + b) ^ 2 + 4 * a * b * cos (t / 2) ^ 2) * h1

/-- **Near equal masses and total angle `π`.** Under the hypotheses of
`principal_min`,
`|K + a| ≤ |b-a|/2 + (a+b)(π-s) + (a+b) arcsin(min a b / c)`.
No relation between the rates of `b → a`, `s → π` and `c → ∞` is needed; this
covers `s = π - k(b-a)` whenever `0 ≤ s ≤ π`. -/
theorem K_min_near_pi {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : min a b < c)
    (hs0 : 0 ≤ s) (hs1 : s ≤ π) (hu : u ∈ Set.Ioc (-π) π) (hv : v ∈ Set.Ioc (-π) π)
    (hsu : 0 ≤ sin u) (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    |K a b u v + a| ≤ |b - a| / 2 + (a + b) * (π - s) + (a + b) * arcsin (min a b / c) := by
  have h1 := (K_min_error ha hb hc hs0 hs1 hu hv hsu h).2
  have h2 := Kstar_lipschitz ha hb (t := s) (t' := π)
    (abs_le.mpr ⟨by linarith [pi_pos], hs1⟩) (by rw [abs_of_pos pi_pos])
  rw [Kstar_pi ha hb, abs_sub_comm s π, abs_of_nonneg (by linarith : 0 ≤ π - s)] at h2
  have e : K a b u v + a =
      (K a b u v - Kstar a b s) + (Kstar a b s - -(a + b) / 2) + -((b - a) / 2) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_div, abs_two]
  linarith

/-! ## The two first-order parametrisations -/

/-- The variation `δU = i U₀ P` with `U₀ = u₀²`. -/
def dUR (a b : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.I • (u0 a b * u0 a b * P)

/-- `δX = δu M u₀ + u₀ M δu` for `δu = sylv (dUR)`. `sylv` solves the Sylvester
equation when `a, b, a+b` are nonzero (`sylv_solves`). -/
def dXR (a b μ₁ μ₂ : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let du := sylv a b (dUR a b P)
  du * diagonal ![μ₁, μ₂] * u0 a b + u0 a b * diagonal ![μ₁, μ₂] * du

/-- `(0,1)` entry of `dXR` for `b ≠ 0`: `a/b` times the `T001_35` coefficient. -/
theorem dXR_01 (a b μ₁ μ₂ : ℂ) (hb : b ≠ 0) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    dXR a b μ₁ μ₂ P 0 1 = a / b * Kcoef a b μ₁ μ₂ * P 0 1 := by
  simp [dXR, dUR, sylv, u0, Kcoef, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- `(1,0)` entry of `dXR` for `a ≠ 0`: `b/a` times the `T001_35` coefficient. -/
theorem dXR_10 (a b μ₁ μ₂ : ℂ) (ha : a ≠ 0) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    dXR a b μ₁ μ₂ P 1 0 = b / a * Kcoef a b μ₁ μ₂ * P 1 0 := by
  simp [dXR, dUR, sylv, u0, Kcoef, Matrix.mul_apply, Fin.sum_univ_two]
  rw [add_comm b a]
  field_simp

/-- **Parametrisation dependence.** For Hermitian `P`, the `(0,1)` entry of the
Hermitian part obtained from `δU = i U₀ P` is `exp(i(φ₁-φ₂)/2)` times the one
obtained from `δU = i u₀ P u₀` (`scalar_offDiag`: `Re Kang · P₀₁`). No
condition on `cos((φ₁-φ₂)/4)` enters the identity; where it vanishes both
coefficients are zero by Lean's division convention, and `sylv` does not solve
the Sylvester equation there unless `P₀₁ = P₁₀ = 0`. -/
theorem scalar_offDiag_right (m₁ m₂ β φ₁ φ₂ : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : Pᴴ = P) :
    let a := Complex.exp ((φ₁ / 2 : ℝ) * Complex.I)
    let b := Complex.exp ((φ₂ / 2 : ℝ) * Complex.I)
    let X := dXR a b ((m₁ : ℂ) * Complex.exp ((β / 2 : ℝ) * Complex.I))
      ((m₂ : ℂ) * Complex.exp ((β / 2 : ℝ) * Complex.I)) P
    scalarPart ⟨Xᴴ, X⟩ 0 1 =
      Complex.exp (((φ₁ - φ₂) / 2 : ℝ) * Complex.I) * ((Kang m₁ m₂ β φ₁ φ₂).re : ℂ) * P 0 1 := by
  intro a b X
  have ha : a ≠ 0 := Complex.exp_ne_zero _
  have hb : b ≠ 0 := Complex.exp_ne_zero _
  have h10 : star (P 1 0) = P 0 1 := by
    have := congrFun (congrFun hP 0) 1
    simpa [conjTranspose_apply] using this
  have hph : Complex.exp (((φ₁ - φ₂) / 2 : ℝ) * Complex.I) = a / b := by
    simp only [a, b]; rw [← Complex.exp_sub]; congr 1; push_cast; ring
  have hconj : star (b / a) = a / b := by
    have (x : ℝ) : (starRingEnd ℂ) (Complex.exp (x * Complex.I)) =
        (Complex.exp (x * Complex.I))⁻¹ := by
      rw [← Complex.exp_conj, ← Complex.exp_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg]
    simp only [a, b, Complex.star_def, map_div₀, this]
    field_simp
  rw [hph, scalarPart_apply]
  simp only [conjTranspose_apply, X, dXR_01 a b _ _ hb, dXR_10 a b _ _ ha, star_mul', h10, hconj]
  unfold Kang
  rw [Complex.re_eq_add_conj, Complex.star_def]
  simp only [a, b]
  ring

/-! ## Provenance -/

def K_all_min_zero_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_150.K_all_min_zero_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 214
    lineEnd := 214
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-sonnet-5-6", .medium⟩

def K_min_eq_zero_iff_provenance : ProvenanceRecord :=
  { K_all_min_zero_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_150.K_min_eq_zero_iff" }

def K_min_error_provenance : ProvenanceRecord :=
  { K_all_min_zero_iff_provenance with
    registryId := "Ai:2025quf#EQ-06"
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_150.K_min_error"
    source := { K_all_min_zero_iff_provenance.source with
      lineStart := 204, lineEnd := 209, latexLabel := some "eq:xi-varphiu-varphid" } }

def K_min_near_pi_provenance : ProvenanceRecord :=
  { K_all_min_zero_iff_provenance with
    registryId := "Ai:2025quf#LIMIT-01"
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_150.K_min_near_pi"
    source := { K_all_min_zero_iff_provenance.source with lineStart := 203, lineEnd := 203 } }

def K_closed_provenance : ProvenanceRecord :=
  { K_all_min_zero_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_150.K_closed" }

def scalar_offDiag_right_provenance : ProvenanceRecord :=
  { K_all_min_zero_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_150.scalar_offDiag_right" }

end LeanHEP.Topics.StrongCP.Extensions.T001_150
