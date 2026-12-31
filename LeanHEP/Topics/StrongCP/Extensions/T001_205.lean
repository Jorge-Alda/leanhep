/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Three-flavour phase allocation

The first-order allocation below extends the two-flavour calculation in
`Ai:2024cnp`, `arXiv:2404.16026v2`, `cpconservation.tex` lines 1164–1177
(EQ-105 and EQ-106). All three masses are positive. The common coefficient
multiplies each flavour with the same normalization.

The second calculation concerns the constrained cosine potential at total phase π.
The phases are given by real representatives. Two representatives of a phase are
identified by their cosine and sine. The third phase is fixed by the sum.
After a cyclic relabelling let `c` be a lightest mass. For `c * (a + b) ≤ a * b`
the minimum is represented by (0, 0, π), including at equality. For
`a * b < c * (a + b)` there are two distinct minima exchanged by phase negation.

Signed by @arossia94 | model: gpt-6.2-astra | effort: ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_205

noncomputable section

open Real

/-- Common first-order mass coefficient for three flavours with total phase `t`. -/
def linearCoeff (a b c t : ℝ) : ℝ := (a⁻¹ + b⁻¹ + c⁻¹)⁻¹ * t

/-- For three positive masses, a fixed sum and equal mass-weighted phases determine all three phases uniquely. -/
theorem linear_allocation_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y z t : ℝ) :
    (x + y + z = t ∧ a * x = b * y ∧ b * y = c * z) ↔
      x = linearCoeff a b c t / a ∧ y = linearCoeff a b c t / b ∧
        z = linearCoeff a b c t / c := by
  have hs : 0 < a⁻¹ + b⁻¹ + c⁻¹ := by positivity
  have hsum (k : ℝ) : k / a + k / b + k / c = (a⁻¹ + b⁻¹ + c⁻¹) * k := by
    simp only [div_eq_mul_inv]
    ring
  constructor
  · rintro ⟨ht, hxy, hyz⟩
    have hx : x = (b * y) / a := (eq_div_iff ha.ne').2 (by linarith)
    have hy : y = (b * y) / b := (eq_div_iff hb.ne').2 (by ring)
    have hz : z = (b * y) / c := (eq_div_iff hc.ne').2 (by linarith)
    have ht' : (a⁻¹ + b⁻¹ + c⁻¹) * (b * y) = t := by
      rw [← hsum]
      linarith only [hx, hy, hz, ht]
    have hk : b * y = linearCoeff a b c t := by
      unfold linearCoeff
      rw [← ht', inv_mul_cancel_left₀ hs.ne']
    rw [← hk]
    exact ⟨hx, hy, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩
    constructor
    · rw [hsum, linearCoeff, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    · field_simp
      simp

/-- For positive masses, phases with sum `t` and equal mass-weighted phases have
the same coefficient, the reciprocal-sum mass times `t`, for each flavour. -/
theorem common_coefficient {a b c x y z t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : x + y + z = t ∧ a * x = b * y ∧ b * y = c * z) :
    a * x = linearCoeff a b c t ∧ b * y = linearCoeff a b c t ∧ c * z = linearCoeff a b c t := by
  obtain ⟨hx, hy, hz⟩ := (linear_allocation_iff ha hb hc x y z t).1 h
  rw [hx, hy, hz]
  field_simp
  simp

/-- Eliminate the third phase using the exact real constraint `x + y + z = π`. -/
def potential (a b c x y : ℝ) : ℝ :=
  -(a * cos x + b * cos y + c * cos (π - (x + y)))

/-- Global minimality over the two free phase representatives. -/
def IsVacuum (a b c x y : ℝ) : Prop :=
  ∀ u v : ℝ, potential a b c x y ≤ potential a b c u v

/-- Cyclically relabel the three mass–phase pairs on the constraint plane. -/
theorem vacuum_cyclic (a b c x y : ℝ) :
    IsVacuum a b c x y ↔ IsVacuum b c a y (π - (x + y)) := by
  have cycle (a b c x y : ℝ) :
      potential a b c x y = potential b c a y (π - (x + y)) := by
    simp only [potential, show π - (y + (π - (x + y))) = x by ring]
    ring
  constructor
  · intro h u v
    rw [← cycle, ← show potential a b c (π - (u + v)) u = potential b c a u v by
      rw [cycle, show π - (π - (u + v) + u) = v by ring]]
    exact h _ _
  · intro h u v
    rw [cycle, cycle a b c u v]
    exact h _ _

/-- Squared distance between the sum of two circle vectors and the point (d,0). -/
def residual (a b d x y : ℝ) : ℝ :=
  (a * Real.cos x + b * Real.cos y - d) ^ 2 + (a * Real.sin x - b * Real.sin y) ^ 2

theorem residual_origin_min (a b d x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hd : a + b ≤ d) :
    residual a b d 0 0 ≤ residual a b d x y ∧
      (residual a b d x y = residual a b d 0 0 ↔
        Real.cos x = 1 ∧ Real.cos y = 1) := by
  let u := a * (1 - Real.cos x)
  let v := b * (1 - Real.cos y)
  have hu : 0 ≤ u := mul_nonneg ha.le (sub_nonneg.mpr (Real.cos_le_one _))
  have hv : 0 ≤ v := mul_nonneg hb.le (sub_nonneg.mpr (Real.cos_le_one _))
  have hcross : 0 ≤ 2 * (d - (a + b)) * (u + v) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hd)) (add_nonneg hu hv)
  have hident : residual a b d x y - residual a b d 0 0 =
      (u + v) ^ 2 + 2 * (d - (a + b)) * (u + v) + (a * Real.sin x - b * Real.sin y) ^ 2 := by
    simp [residual, u, v]
    ring
  have him := sq_nonneg (a * Real.sin x - b * Real.sin y)
  have hsum := sq_nonneg (u + v)
  constructor
  · linarith
  constructor
  · intro heq
    have hz : (u + v) ^ 2 = 0 := by linarith
    have hs : u + v = 0 := (sq_eq_zero_iff).mp hz
    have hux : a * (1 - Real.cos x) = 0 := show u = 0 by linarith
    have hvy : b * (1 - Real.cos y) = 0 := show v = 0 by linarith
    exact ⟨eq_of_sub_eq_zero ((mul_eq_zero.mp hux).resolve_left ha.ne') |>.symm,
      eq_of_sub_eq_zero ((mul_eq_zero.mp hvy).resolve_left hb.ne') |>.symm⟩
  · rintro ⟨hx, hy⟩
    have hsin (t : ℝ) (hcos : Real.cos t = 1) : Real.sin t = 0 := by
      have h := Real.sin_sq_add_cos_sq t
      rw [hcos] at h
      nlinarith [sq_nonneg (Real.sin t)]
    simp [residual, hx, hy, hsin x hx, hsin y hy]

/-- The two angles represent the same point on the unit circle. -/
def samePhase (x u : ℝ) : Prop := cos x = cos u ∧ sin x = sin u

/-- Negating the two free phases also conjugates the constrained third phase on the circle. -/
theorem conjugate_third_phase (x y : ℝ) :
    samePhase (π - (-x + -y)) (-(π - (x + y))) := by
  rw [show π - (-x + -y) = -(π - (x + y)) + 2 * π by ring]
  exact ⟨cos_add_two_pi _, sin_add_two_pi _⟩

theorem horizontalBounds {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (had : a ≤ d) (hbd : b ≤ d) (hlt : d < a + b) :
    0 < (d ^ 2 + a ^ 2 - b ^ 2) / (2 * d) ∧
      (d ^ 2 + a ^ 2 - b ^ 2) / (2 * d) < a := by
  have hd : 0 < d := lt_of_lt_of_le ha had
  constructor
  · apply div_pos _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hbd) (show 0 ≤ d + b by linarith),
      sq_pos_of_pos ha]
  · apply (div_lt_iff₀ (by positivity : 0 < 2 * d)).2
    nlinarith [mul_pos (show 0 < b - (d - a) by linarith)
      (show 0 < b + (d - a) by linarith)]

theorem horizontalProjection {a b d x y : ℝ} (hd : 0 < d)
    (hc : a * cos x + b * cos y = d) (hs : a * sin x - b * sin y = 0) :
    a * cos x = (d ^ 2 + a ^ 2 - b ^ 2) / (2 * d) := by
  apply (eq_div_iff (by positivity : 2 * d ≠ 0)).2
  have hx := Real.sin_sq_add_cos_sq x
  have hy := Real.sin_sq_add_cos_sq y
  linear_combination a ^ 2 * hx - b ^ 2 * hy + (d - a * cos x + b * cos y) * hc - (a * sin x + b * sin y) * hs

/-- For `0 < a`, `0 < b` and `max a b ≤ d < a + b`, the positive-sine representative
and its simultaneous negation exhaust the solutions on the pair of unit circles. -/
theorem interior_angles_classification {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmax : max a b ≤ d) (hlt : d < a + b) :
    ∃ u v : ℝ, 0 < sin u ∧ 0 < sin v ∧ ∀ x y : ℝ,
      (a * cos x + b * cos y = d ∧ a * sin x - b * sin y = 0) ↔
        (samePhase x u ∧ samePhase y v) ∨ (samePhase x (-u) ∧ samePhase y (-v)) := by
  obtain ⟨had, hbd⟩ := max_le_iff.mp hmax
  have hd := lt_of_lt_of_le ha had
  let p := (d ^ 2 + a ^ 2 - b ^ 2) / (2 * d)
  let q := (d ^ 2 + b ^ 2 - a ^ 2) / (2 * d)
  obtain ⟨hp0, hpa⟩ : 0 < p ∧ p < a := horizontalBounds ha hb had hbd hlt
  obtain ⟨hq0, hqb⟩ : 0 < q ∧ q < b := horizontalBounds hb ha hbd had (by linarith)
  have hpq : p + q = d := by
    dsimp [p, q]
    field_simp
    ring
  have hp_eq : p * (2 * d) = d ^ 2 + a ^ 2 - b ^ 2 := by
    dsimp [p]
    field_simp
  have makeAngle (r c : ℝ) (hr : 0 < r) (hc : 0 < c) (hcr : c < r) :
      r * cos (arccos (c / r)) = c ∧ 0 < sin (arccos (c / r)) := by
    have hl := div_pos hc hr
    have hh := (div_lt_one hr).2 hcr
    constructor
    · rw [cos_arccos (by linarith) hh.le]
      field_simp
    · exact sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hh) (arccos_lt_pi.mpr (by linarith))
  let u := arccos (p / a)
  let v := arccos (q / b)
  obtain ⟨hcu, hsu⟩ : a * cos u = p ∧ 0 < sin u := makeAngle a p ha hp0 hpa
  obtain ⟨hcv, hsv⟩ : b * cos v = q ∧ 0 < sin v := makeAngle b q hb hq0 hqb
  have hcos : a * cos u + b * cos v = d := by rwa [hcu, hcv]
  have hnorm (c t : ℝ) : (c * sin t) ^ 2 + (c * cos t) ^ 2 = c ^ 2 := by
    linear_combination c ^ 2 * Real.sin_sq_add_cos_sq t
  have hnu := hnorm a u
  have hnv := hnorm b v
  rw [hcu] at hnu
  rw [hcv] at hnv
  have hsq : (a * sin u) ^ 2 = (b * sin v) ^ 2 := by
    linear_combination hnu - hnv - hp_eq + (d - p + q) * hpq
  have hsin : a * sin u = b * sin v := by
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right
      (by linarith only [mul_pos ha hsu, mul_pos hb hsv])
  refine ⟨u, v, hsu, hsv, ?_⟩
  intro x y
  constructor
  · rintro ⟨hc, hs⟩
    have hpx := horizontalProjection hd hc hs
    have hcx : cos x = cos u := mul_left_cancel₀ ha.ne' (hpx.trans hcu.symm)
    have hcy : cos y = cos v := by
      apply mul_left_cancel₀ hb.ne'
      rw [hcx] at hc
      linarith only [hc, hcos]
    have hsx2 : sin x ^ 2 = sin u ^ 2 := by
      have hx := Real.sin_sq_add_cos_sq x
      rw [hcx] at hx
      linarith only [hx, Real.sin_sq_add_cos_sq u]
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsx2) with plus | minus
    · left
      refine ⟨⟨hcx, plus⟩, hcy, mul_left_cancel₀ hb.ne' ?_⟩
      rw [plus] at hs
      linarith only [hs, hsin]
    · right
      simp only [samePhase, cos_neg, sin_neg]
      refine ⟨⟨hcx, minus⟩, hcy, ?_⟩
      apply mul_left_cancel₀ hb.ne'
      rw [minus] at hs
      linarith only [hs, hsin]
  · rintro (⟨⟨hx, hxs⟩, hy, hys⟩ | ⟨⟨hx, hxs⟩, hy, hys⟩)
    · rw [hx, hxs, hy, hys]
      exact ⟨hcos, sub_eq_zero.mpr hsin⟩
    · rw [hx, hxs, hy, hys]
      simp only [cos_neg, sin_neg, mul_neg]
      exact ⟨hcos, by linarith only [hsin]⟩

/-- If `d * c = a * b`, the residual is affine in the energy, with slope `2 * d`
and constant term `a² + b² + d²`. -/
theorem residual_energy {a b c d : ℝ} (hd : d * c = a * b) (x y : ℝ) :
    residual a b d x y = a ^ 2 + b ^ 2 + d ^ 2 + 2 * d * potential a b c x y := by
  calc
    _ = a ^ 2 + b ^ 2 + d ^ 2 - 2 * d * (a * cos x + b * cos y) + 2 * (a * b) * cos (x + y) := by
      unfold residual
      rw [cos_add]
      linear_combination a ^ 2 * sin_sq_add_cos_sq x + b ^ 2 * sin_sq_add_cos_sq y
    _ = _ := by
      rw [← hd]
      simp only [potential, cos_pi_sub]
      ring

theorem vacuum_residual_iff {a b c d : ℝ} (hd : 0 < d) (he : d * c = a * b)
    (x y : ℝ) : IsVacuum a b c x y ↔
      ∀ u v, residual a b d x y ≤ residual a b d u v := by
  simp only [IsVacuum, residual_energy he, add_le_add_iff_left,
    mul_le_mul_iff_right₀ (show 0 < 2 * d by positivity)]

/-- For three positive masses with `c * (a + b) ≤ a * b`, all minima have phases (0,0,π) modulo periods.
This includes the transition itself. -/
theorem vacuum_at_pi_unique {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hout : c * (a + b) ≤ a * b) (x y : ℝ) :
    IsVacuum a b c x y ↔ cos x = 1 ∧ cos y = 1 := by
  let d := a * b / c
  have hd : 0 < d := div_pos (mul_pos ha hb) hc
  have he : d * c = a * b := div_mul_cancel₀ _ hc.ne'
  have hab : a + b ≤ d := (le_div_iff₀ hc).2 (by linarith)
  have bound := residual_origin_min a b d x y ha hb hab
  rw [vacuum_residual_iff hd he, ← bound.2]
  constructor
  · intro h
    exact le_antisymm (h 0 0) bound.1
  · intro h u v
    exact h.trans_le (residual_origin_min a b d u v ha hb hab).1

theorem residual_zero_iff (a b d x y : ℝ) :
    residual a b d x y = 0 ↔
      a * cos x + b * cos y = d ∧ a * sin x - b * sin y = 0 := by
  unfold residual
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [sub_eq_zero]

/-- For three positive masses, relabel the flavours so that `c` is a lightest mass. On the strict side
`a * b < c * (a + b)` there are exactly two minima in circle coordinates.
Positive sine distinguishes each displayed witness from its CP conjugate. -/
theorem vacuum_at_pi_pair {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hca : c ≤ a) (hcb : c ≤ b) (hin : a * b < c * (a + b)) :
    ∃ u v : ℝ, 0 < sin u ∧ 0 < sin v ∧ ∀ x y : ℝ, IsVacuum a b c x y ↔
      (samePhase x u ∧ samePhase y v) ∨ (samePhase x (-u) ∧ samePhase y (-v)) := by
  let d := a * b / c
  have hd : 0 < d := div_pos (mul_pos ha hb) hc
  have he : d * c = a * b := div_mul_cancel₀ _ hc.ne'
  have hmax : max a b ≤ d := by
    apply max_le
    · exact (le_div_iff₀ hc).2 (mul_le_mul_of_nonneg_left hcb ha.le)
    · apply (le_div_iff₀ hc).2
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hca hb.le
  have hlt : d < a + b := (div_lt_iff₀ hc).2 (by linarith)
  obtain ⟨u, v, hu, hv, classify⟩ := interior_angles_classification ha hb hmax hlt
  have hz : residual a b d u v = 0 :=
    (residual_zero_iff a b d u v).2 ((classify u v).2 (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
  refine ⟨u, v, hu, hv, ?_⟩
  intro x y
  rw [vacuum_residual_iff hd he, ← classify x y, ← residual_zero_iff]
  have nonneg (s t : ℝ) : 0 ≤ residual a b d s t :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · intro h
    exact le_antisymm ((h u v).trans_eq hz) (nonneg x y)
  · intro h s t
    exact h.trans_le (nonneg s t)


def eq105_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-105"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_205.linear_allocation_iff"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1164
    lineEnd := 1169
    latexLabel := some "eq:alphaud"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-85"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "gpt-6.2-astra"
    reasoningEffort := .ultra
  }

def eq106_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-106"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_205.common_coefficient"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1173
    lineEnd := 1177
    latexLabel := some "eq:DeltaLCP"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-83", "Ai:2024cnp#ASSUMP-85"]
  validityLimits := ["Ai:2024cnp#LIMIT-52"]
  signedBy := {
    github := "arossia94"
    model := "gpt-6.2-astra"
    reasoningEffort := .ultra
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_205
