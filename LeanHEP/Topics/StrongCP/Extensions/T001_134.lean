import LeanHEP.Topics.StrongCP.Extensions.T001_128
import LeanHEP.Common.Provenance

/-!
# Error of the two-flavour vacuum formula near `π`, and the residual branch

Ai:2025quf, clearingcomment.tex L200–209 (EQ-06 and LIMIT-01). This continues T001-116 and
T001-128. The reduced potential of T001-17 has coefficients `a, b, c > 0`, total angle `s` and
residual angle `s - u - v`.

* `residual_sign`: at every `s` the sign of the residual cosine at a global minimizer is decided by
  comparing `c` with `threshold a b s`.
* `unique_iff`: when the global minimizers agree modulo `2π`.
* `error_tendsto`, `error_zero_iff`, `error_large`: the limiting absolute error along
  `s = π - k (b - a)` as `b ↓ a` at fixed `c`, for `k > 0`.
* `joint_infinite`, `joint_error`: the same path with `c` varying. The product `c (b - a)` decides
  whether the error vanishes.

Limits are stated for arbitrary choices of global minimizers along a filter.

@Jorge-Alda | claude-opus-5-6 | medium
-/

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification LeanHEP.Topics.StrongCP.Extensions.T001_116
  LeanHEP.Topics.StrongCP.Extensions.T001_128
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_134

open Real

section Residual

variable {a b c s u v : ℝ}

theorem min_shift (h : IsGlobalMinimizer (reducedPotential a b c s) u v) (k : ℤ) :
    IsGlobalMinimizer (reducedPotential a b c (s + k * (2 * π))) u v := by
  have e (x y : ℝ) : reducedPotential a b c (s + k * (2 * π)) x y =
      reducedPotential a b c s x y := by
    simp only [reducedPotential]
    rw [show s + k * (2 * π) - x - y = s - x - y + k * (2 * π) by ring, cos_add_int_mul_two_pi]
  intro x y
  rw [e, e]
  exact h x y

theorem min_neg (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    IsGlobalMinimizer (reducedPotential a b c (-s)) (-u) (-v) := by
  have e (x y : ℝ) : reducedPotential a b c (-s) x y = reducedPotential a b c s (-x) (-y) := by
    simp only [reducedPotential, cos_neg]
    rw [show -s - x - y = -(s - -x - -y) by ring, cos_neg]
  intro x y
  rw [e, e, neg_neg, neg_neg]
  exact h _ _

/-- For `0 < s < π` and positive coefficients the residual angle of a global minimizer is, modulo
`2π`, a number `d` strictly between `0` and `s` that solves the balance equation. -/
theorem interior (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h0 : 0 < s) (h1 : s < π)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    ∃ d, 0 < d ∧ d < s ∧ cos (s - u - v) = cos d ∧ sin (s - u - v) = sin d ∧
      cos (u + v) = cos (s - d) ∧ sin (u + v) = sin (s - d) ∧
      c * sin d * radius a b (s - d) = a * b * sin (s - d) := by
  obtain ⟨st1, st2⟩ := stationary_of_min h
  have hR := min_radius_pos ha h
  have hcur := min_current_radius h (st1.trans st2.symm)
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have hab : 0 < a * b := mul_pos ha hb
  obtain ⟨D, hD⟩ : ∃ D, D = s - u - v := ⟨_, rfl⟩
  have huv : u + v = s - D := by rw [hD]; ring
  rw [← hD] at st1 st2 ⊢
  rw [huv] at hR hcur ⊢
  have hge : 0 ≤ sin D := by
    have h2 := ((global_min_iff_envelope a b c s u v).mp h).2 (s + D)
    rw [huv, show s - (s - D) = D by ring, show s - (s + D) = -D by ring, cos_neg] at h2
    have h3 : radius a b (s + D) ≤ radius a b (s - D) := by linarith
    have h4 := pow_le_pow_left₀ (radius_nonneg a b _) h3 2
    rw [radius_sq, radius_sq, cos_add, cos_sub] at h4
    by_contra hn
    nlinarith [mul_neg_of_pos_of_neg (mul_pos hab hs) (not_le.mp hn)]
  have hpos : 0 < sin D := by
    refine lt_of_le_of_ne hge fun h0 => ?_
    rw [← h0, mul_zero] at st1 st2
    rw [st1, zero_mul] at hcur
    have h5 : sin (s - D) = 0 := (mul_eq_zero.mp hcur.symm).resolve_left hab.ne'
    have h6 : sin s = 0 := by
      rw [show s = s - D + D by ring, sin_add, h5, ← h0]
      ring
    exact hs.ne' h6
  have ht : 0 < sin (s - D) := by
    have h5 : 0 < a * b * sin (s - D) := by
      rw [← hcur, st1]
      positivity
    exact pos_of_mul_pos_right h5 hab.le
  have rep {x : ℝ} (hx : 0 < sin x) : 0 < arccos (cos x) ∧ arccos (cos x) < π ∧
      sin (arccos (cos x)) = sin x ∧ cos (arccos (cos x)) = cos x := by
    have hc := cos_arccos (neg_one_le_cos x) (cos_le_one x)
    have hs' : sin (arccos (cos x)) = sin x := by
      rw [sin_arccos, ← abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_pos hx]
    refine ⟨lt_of_le_of_ne (arccos_nonneg _) fun h => ?_,
      lt_of_le_of_ne (arccos_le_pi _) fun h => ?_, hs', hc⟩
    · rw [← h, sin_zero] at hs'
      exact hx.ne hs'
    · rw [h, sin_pi] at hs'
      exact hx.ne hs'
  obtain ⟨d0, d1, ds, dc⟩ := rep hpos
  obtain ⟨t0, t1, ts, tc⟩ := rep ht
  set d := arccos (cos D)
  set t := arccos (cos (s - D))
  have hsum : t + d = s := by
    have e : cos (t + d - s) = 1 := by
      have e1 : cos (t + d) = cos s := by
        rw [cos_add, tc, dc, ts, ds, ← cos_add]
        congr 1
        ring
      have e2 : sin (t + d) = sin s := by
        rw [sin_add, tc, dc, ts, ds, ← sin_add]
        congr 1
        ring
      rw [cos_sub, e1, e2]
      nlinarith [sin_sq_add_cos_sq s]
    have := (cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).mp e
    linarith
  have etd : s - d = t := by linarith
  refine ⟨d, d0, by linarith, dc.symm, ds.symm, by rw [etd, tc], by rw [etd, ts], ?_⟩
  have hrr : radius a b t = radius a b (s - D) := by
    rw [radius, radius, tc]
  rw [etd, hrr, ts, ds, ← st1, hcur]

/-- For `a, b > 0`, `s < π` and `0 < d < e < s`: strict monotonicity, in cross-multiplied form, of
`sin d * radius a b (s - d) / sin (s - d)`. -/
theorem balance_mono (ha : 0 < a) (hb : 0 < b) (h1 : s < π) {d e : ℝ} (h0 : 0 < d) (hde : d < e)
    (he : e < s) : sin d * radius a b (s - d) * sin (s - e) <
      sin e * radius a b (s - e) * sin (s - d) := by
  have sd := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have se := sin_pos_of_pos_of_lt_pi (h0.trans hde) (by linarith)
  have te := sin_pos_of_pos_of_lt_pi (show 0 < s - e by linarith) (by linarith)
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < s by linarith) h1
  have hed := sin_pos_of_pos_of_lt_pi (show 0 < e - d by linarith) (by linarith)
  have id : sin e * sin (s - d) - sin d * sin (s - e) = sin s * sin (e - d) := by
    simp only [sin_sub]
    ring
  have hR : radius a b (s - d) ≤ radius a b (s - e) := by
    refine sqrt_le_sqrt ?_
    have := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ s - e by linarith) (by linarith)
      (show s - e ≤ s - d by linarith)
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * a * b by positivity)]
  have hRe : 0 < radius a b (s - e) := by
    refine lt_of_le_of_ne (radius_nonneg _ _ _) fun h => ?_
    have h2 := ((radius_eq_zero_iff ha hb _).mp h.symm).2
    nlinarith [sin_sq_add_cos_sq (s - e)]
  calc
    _ ≤ sin d * radius a b (s - e) * sin (s - e) := by gcongr
    _ = radius a b (s - e) * (sin d * sin (s - e)) := by ring
    _ < radius a b (s - e) * (sin e * sin (s - d)) :=
      mul_lt_mul_of_pos_left (by nlinarith [mul_pos hs hed]) hRe
    _ = _ := by ring

theorem balance_unique (ha : 0 < a) (hb : 0 < b) (h1 : s < π) {d e : ℝ} (d0 : 0 < d) (ds : d < s)
    (e0 : 0 < e) (es : e < s) (hd : c * sin d * radius a b (s - d) = a * b * sin (s - d))
    (he : c * sin e * radius a b (s - e) = a * b * sin (s - e)) (hc : 0 < c) : d = e := by
  have key {d e : ℝ} (d0 : 0 < d) (es : e < s)
      (hd : c * sin d * radius a b (s - d) = a * b * sin (s - d))
      (he : c * sin e * radius a b (s - e) = a * b * sin (s - e)) : ¬ d < e := fun hde => by
    have h := mul_lt_mul_of_pos_left (balance_mono ha hb h1 d0 hde es) hc
    have e1 : c * (sin d * radius a b (s - d) * sin (s - e)) =
        c * (sin e * radius a b (s - e) * sin (s - d)) := by
      linear_combination sin (s - e) * hd - sin (s - d) * he
    exact h.ne e1
  exact le_antisymm (not_lt.mp (key e0 ds he hd)) (not_lt.mp (key d0 es hd he))

/-- Threshold for `c` below which the residual cosine is negative, for positive coefficients
(`residual_sign`). -/
def threshold (a b s : ℝ) : ℝ := -(a * b * cos s) / √(a ^ 2 + b ^ 2 + 2 * a * b * |sin s|)

theorem threshold_root_pos (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    0 < √(a ^ 2 + b ^ 2 + 2 * a * b * |sin s|) := sqrt_pos.mpr (by positivity)

theorem projection_iff {l r x q : ℝ} (hl : l < r) (hu : r < x) :
    (r < max l (min x q) ↔ r < q) ∧ (max l (min x q) = r ↔ q = r) := by
  rcases le_total q x with hq | hq
  · rw [min_eq_right hq]
    rcases le_total q l with h | h
    · rw [max_eq_left h]
      exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩,
        ⟨fun h' => by linarith, fun h' => by linarith⟩⟩
    · rw [max_eq_right h]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [min_eq_left hq, max_eq_right (by linarith)]
    exact ⟨⟨fun h' => by linarith, fun h' => by linarith⟩,
      ⟨fun h' => by linarith, fun h' => by linarith⟩⟩

theorem residual_pi (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c π) u v) :
    (cos (π - u - v) < 0 ↔ c < threshold a b π) ∧
      (cos (π - u - v) = 0 ↔ c = threshold a b π) := by
  have hr := ((pi_global_min_iff ha hb hc u v).mp h).2
  have hab : 0 < a * b := mul_pos ha hb
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √(a ^ 2 + b ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ2 : ρ ^ 2 = a ^ 2 + b ^ 2 := by rw [hρ]; exact sq_sqrt (by positivity)
  have hthr : threshold a b π = a * b / ρ := by
    rw [threshold, cos_pi, sin_pi, abs_zero, mul_zero, add_zero, ← hρ]
    ring
  have hl : |a - b| < ρ := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hρ0.le, sq_abs, hρ2]
    nlinarith
  have hu : ρ < a + b := by
    rw [← sq_lt_sq₀ hρ0.le (by positivity), hρ2]
    nlinarith
  obtain ⟨p1, p2⟩ := projection_iff (q := a * b / c) hl hu
  rw [← hr] at p1 p2
  have hR := radius_nonneg a b (u + v)
  have hsq := radius_sq a b (u + v)
  have hcos : cos (π - u - v) = -cos (u + v) := by rw [sub_sub, cos_pi_sub]
  rw [hthr, hcos]
  constructor
  · rw [lt_div_iff₀ hρ0, mul_comm c ρ, ← lt_div_iff₀ hc, ← p1, ← sq_lt_sq₀ hρ0.le hR, hρ2, hsq]
    constructor <;> intro h
    · nlinarith [mul_pos hab (neg_neg_iff_pos.mp h)]
    · have : 0 < a * b * cos (u + v) := by linarith
      linarith [pos_of_mul_pos_right this hab.le]
  · rw [eq_div_iff hρ0.ne', mul_comm c ρ, ← eq_div_iff hc.ne', eq_comm (a := ρ), ← p2]
    rw [← sq_eq_sq₀ hR hρ0.le, hρ2, hsq]
    constructor <;> intro h
    · rw [neg_eq_zero.mp h]
      ring
    · have : a * b * cos (u + v) = 0 := by linarith
      rw [(mul_eq_zero.mp this).resolve_left hab.ne', neg_zero]

theorem residual_interior (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h0 : 0 < s) (h1 : s < π)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    (cos (s - u - v) < 0 ↔ c < threshold a b s) ∧
      (cos (s - u - v) = 0 ↔ c = threshold a b s) := by
  obtain ⟨d, d0, ds, dc, -, -, -, bal⟩ := interior ha hb hc h0 h1 h
  have hab : 0 < a * b := mul_pos ha hb
  have hroot := threshold_root_pos ha hb s
  have hp := pi_pos
  rw [dc]
  rcases le_or_gt s (π / 2) with hs | hs
  · have hcd : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hthr : threshold a b s ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ hroot.le
      have := cos_nonneg_of_neg_pi_div_two_le_of_le (x := s) (by linarith) hs
      linarith [mul_nonneg hab.le this]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  have hss := sin_pos_of_pos_of_lt_pi h0 h1
  have hcs : cos s < 0 := cos_neg_of_pi_div_two_lt_of_lt hs (by linarith)
  have hR : radius a b (s - π / 2) = √(a ^ 2 + b ^ 2 + 2 * a * b * |sin s|) := by
    rw [radius, cos_sub_pi_div_two, abs_of_pos hss]
  have hsn : sin (s - π / 2) = -cos s := sin_sub_pi_div_two s
  have hth : threshold a b s * radius a b (s - π / 2) = a * b * sin (s - π / 2) := by
    rw [threshold, hR, hsn, div_mul_cancel₀ _ hroot.ne']
    ring
  have hRp : 0 < radius a b (s - π / 2) := hR ▸ hroot
  have hsd := sin_pos_of_pos_of_lt_pi d0 (ds.trans h1)
  have hst := sin_pos_of_pos_of_lt_pi (show 0 < s - d by linarith) (by linarith)
  have hsp : 0 < sin (s - π / 2) := by rw [hsn]; linarith
  have hprod : c * (sin d * radius a b (s - d) * sin (s - π / 2)) =
      threshold a b s * (radius a b (s - π / 2) * sin (s - d)) := by
    linear_combination sin (s - π / 2) * bal - sin (s - d) * hth
  have hX : 0 < radius a b (s - π / 2) * sin (s - d) := mul_pos hRp hst
  rcases lt_trichotomy d (π / 2) with hd | hd | hd
  · have hcd : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith, hd⟩
    have m := balance_mono ha hb h1 d0 hd hs
    rw [sin_pi_div_two, one_mul] at m
    have : threshold a b s < c := by
      have := mul_lt_mul_of_pos_left m hc
      rw [hprod] at this
      exact lt_of_mul_lt_mul_right this hX.le
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · have : c = threshold a b s := by
      rw [hd, sin_pi_div_two, one_mul] at hprod
      rw [hd] at hX
      exact mul_right_cancel₀ hX.ne' hprod
    rw [hd, cos_pi_div_two]
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun _ => this, fun _ => rfl⟩⟩
  · have hcd : cos d < 0 := cos_neg_of_pi_div_two_lt_of_lt hd (by linarith)
    have m := balance_mono ha hb h1 (by positivity) hd ds
    rw [sin_pi_div_two, one_mul] at m
    have : c < threshold a b s := by
      have := mul_lt_mul_of_pos_left m hc
      rw [hprod] at this
      exact lt_of_mul_lt_mul_right this hX.le
    exact ⟨⟨fun _ => this, fun _ => hcd⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩

theorem residual_zero (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c 0) u v) :
    cos u = 1 ∧ cos v = 1 ∧ cos (0 - u - v) = 1 := by
  have h2 := h 0 0
  simp only [reducedPotential, sub_zero, cos_zero, mul_one] at h2
  have hu := cos_le_one u
  have hv := cos_le_one v
  have hd := cos_le_one (0 - u - v)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hu),
    mul_nonneg hb.le (sub_nonneg.mpr hv), mul_nonneg hc.le (sub_nonneg.mpr hd)]

/-- Every angle is, up to sign and a multiple of `2π`, a number in `[0,π]`. -/
theorem angle_cases (P : ℝ → Prop) (hs : ∀ s, ∀ k : ℤ, P (s + k * (2 * π)) → P s)
    (hn : ∀ s, P (-s) → P s) (h : ∀ s, 0 ≤ s → s ≤ π → P s) (s : ℝ) : P s := by
  have hp := two_pi_pos
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc hp s (-π)
  rw [zsmul_eq_mul] at hk
  refine hs s k ?_
  rcases le_total 0 (s + k * (2 * π)) with h0 | h0
  · exact h _ h0 (by linarith [hk.2])
  · exact hn _ (h _ (by linarith) (by linarith [hk.1]))

/-- For positive coefficients and every total angle, the residual cosine of any global minimizer is
negative, zero or positive according to whether `c` is below, at or above `threshold a b s`. -/
theorem residual_sign (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    (cos (s - u - v) < 0 ↔ c < threshold a b s) ∧
      (cos (s - u - v) = 0 ↔ c = threshold a b s) := by
  revert u v
  refine angle_cases (fun s => ∀ {u v : ℝ}, IsGlobalMinimizer (reducedPotential a b c s) u v →
    (cos (s - u - v) < 0 ↔ c < threshold a b s) ∧
      (cos (s - u - v) = 0 ↔ c = threshold a b s)) (fun s k hP u v h => ?_)
    (fun s hP u v h => ?_) (fun s h0 h1 u v h => ?_) s
  · have := hP (min_shift h k)
    rwa [threshold, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi,
      show s + k * (2 * π) - u - v = s - u - v + k * (2 * π) by ring,
      cos_add_int_mul_two_pi] at this
  · have := hP (min_neg h)
    rwa [threshold, cos_neg, sin_neg, abs_neg, show -s - -u - -v = -(s - u - v) by ring,
      cos_neg] at this
  · rcases h0.eq_or_lt with rfl | h0
    · have hneg : threshold a b 0 < 0 := by
        rw [threshold, cos_zero, mul_one]
        exact div_neg_of_neg_of_pos (by linarith [mul_pos ha hb]) (threshold_root_pos ha hb 0)
      rw [(residual_zero ha hb hc h).2.2]
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
        ⟨fun h => by linarith, fun h => by linarith⟩⟩
    · rcases h1.eq_or_lt with rfl | h1
      · exact residual_pi ha hb hc h
      · exact residual_interior ha hb hc h0 h1 h

/-- For `cos s ≥ 0` the residual cosine is positive at every `c > 0`. -/
theorem residual_pos_of_cos_nonneg (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 ≤ cos s)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) : 0 < cos (s - u - v) := by
  have ht : threshold a b s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by linarith [mul_nonneg (mul_pos ha hb).le hs]) (threshold_root_pos ha hb s).le
  obtain ⟨h1, h2⟩ := residual_sign ha hb hc h
  rcases lt_trichotomy (cos (s - u - v)) 0 with h3 | h3 | h3
  · linarith [h1.mp h3]
  · linarith [h2.mp h3]
  · exact h3

/-- For `a, b > 0` the threshold lies strictly below both `a` and `b`, in agreement with
`T001_116.cos_residual_pos`. -/
theorem threshold_lt (ha : 0 < a) (hb : 0 < b) (s : ℝ) : threshold a b s < min a b := by
  have hroot := threshold_root_pos ha hb s
  have hab : 0 < a * b := mul_pos ha hb
  have h2 : a * b * -cos s ≤ a * b := mul_le_of_le_one_right hab.le (by linarith [neg_one_le_cos s])
  have lb : a < √(a ^ 2 + b ^ 2 + 2 * a * b * |sin s|) ∧
      b < √(a ^ 2 + b ^ 2 + 2 * a * b * |sin s|) := by
    have : 0 ≤ 2 * a * b * |sin s| := by positivity
    exact ⟨lt_sqrt_of_sq_lt (by nlinarith), lt_sqrt_of_sq_lt (by nlinarith)⟩
  rw [threshold, div_lt_iff₀ hroot]
  rcases min_cases a b with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · nlinarith [mul_lt_mul_of_pos_left lb.2 ha]
  · nlinarith [mul_lt_mul_of_pos_left lb.1 hb]

/-- At `s = π` the threshold is `ab/√(a²+b²)`, the boundary in `T001_128.pi_odd_iff`. -/
theorem threshold_pi (a b : ℝ) : threshold a b π = a * b / √(a ^ 2 + b ^ 2) := by
  rw [threshold, cos_pi, sin_pi, abs_zero, mul_zero, add_zero]
  ring

/-- At a global minimizer the cosines of both angles, multiplied by the radius, are functions of the
sum `u + v`. -/
theorem angle_of_sum (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    cos u * radius a b (u + v) = a + b * cos (u + v) ∧
      cos v * radius a b (u + v) = b + a * cos (u + v) := by
  obtain ⟨st1, st2⟩ := stationary_of_min h
  have h1 := ((global_min_iff_envelope a b c s u v).mp h).1
  have h2 : a * sin u = b * sin v := st1.trans st2.symm
  rw [← h1, cos_add]
  constructor
  · linear_combination a * sin_sq_add_cos_sq u - sin u * h2
  · linear_combination b * sin_sq_add_cos_sq v + sin v * h2

theorem sine_of_sum (hR : 0 < radius a b (u + v))
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    a * sin u = a * b * sin (u + v) / radius a b (u + v) ∧
      b * sin v = a * b * sin (u + v) / radius a b (u + v) := by
  obtain ⟨st1, st2⟩ := stationary_of_min h
  have h2 := (eq_div_iff hR.ne').mpr (min_current_radius h (st1.trans st2.symm))
  exact ⟨h2, (st2.trans st1.symm).trans h2⟩

/-- Two pairs of angles that agree modulo `2π`. -/
def Same (u v x y : ℝ) : Prop := cos u = cos x ∧ sin u = sin x ∧ cos v = cos y ∧ sin v = sin y

theorem same_of_sum (ha : 0 < a) (hb : 0 < b) {x y : ℝ}
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v)
    (h' : IsGlobalMinimizer (reducedPotential a b c s) x y)
    (hc : cos (u + v) = cos (x + y)) (hs : sin (u + v) = sin (x + y)) : Same u v x y := by
  have hR := min_radius_pos ha h
  have hR' := min_radius_pos ha h'
  have e : radius a b (u + v) = radius a b (x + y) := by rw [radius, radius, hc]
  obtain ⟨c1, c2⟩ := angle_of_sum h
  obtain ⟨c3, c4⟩ := angle_of_sum h'
  obtain ⟨s1, s2⟩ := sine_of_sum hR h
  obtain ⟨s3, s4⟩ := sine_of_sum hR' h'
  rw [hc, e] at c1 c2
  rw [hs, e] at s1 s2
  exact ⟨mul_right_cancel₀ hR'.ne' (c1.trans c3.symm), mul_left_cancel₀ ha.ne' (s1.trans s3.symm),
    mul_right_cancel₀ hR'.ne' (c2.trans c4.symm), mul_left_cancel₀ hb.ne' (s2.trans s4.symm)⟩

/-- For positive coefficients at `s = π`, two global minimizers agree modulo `2π`, or agree after
reversing both angles of one of them. -/
theorem pi_same_or_opposite (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {x y : ℝ}
    (h : IsGlobalMinimizer (reducedPotential a b c π) u v)
    (h' : IsGlobalMinimizer (reducedPotential a b c π) x y) :
    Same u v x y ∨ Same u v (-x) (-y) := by
  have e := ((pi_global_min_iff ha hb hc u v).mp h).2.trans
    ((pi_global_min_iff ha hb hc x y).mp h').2.symm
  have hcos : cos (u + v) = cos (x + y) := by
    have h1 := radius_sq a b (u + v)
    rw [e, radius_sq] at h1
    have hab : 2 * a * b ≠ 0 := by positivity
    exact mul_left_cancel₀ hab (by linarith)
  have h2 : sin (u + v) ^ 2 = sin (x + y) ^ 2 := by rw [sin_sq, sin_sq, hcos]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h3 | h3
  · exact Or.inl (same_of_sum ha hb h h' hcos h3)
  · right
    have h4 : IsGlobalMinimizer (reducedPotential a b c π) (-x) (-y) := by
      have := min_shift (min_neg h') 1
      rwa [show -π + ((1 : ℤ) : ℝ) * (2 * π) = π by push_cast; ring] at this
    have e2 : -x + -y = -(x + y) := by ring
    exact same_of_sum ha hb h h4 (by rw [e2, cos_neg, hcos]) (by rw [e2, sin_neg, h3])

/-- For positive coefficients, global minimizers agree modulo `2π` in both angles unless
`s ≡ π` modulo `2π` and `|a-b| < ab/c < a+b`. In that case they do not all agree. -/
theorem unique_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (s : ℝ) :
    (∀ u v x y, IsGlobalMinimizer (reducedPotential a b c s) u v →
      IsGlobalMinimizer (reducedPotential a b c s) x y → Same u v x y) ↔
    ¬ (cos s = -1 ∧ |a - b| < a * b / c ∧ a * b / c < a + b) := by
  refine angle_cases (fun s => (∀ u v x y, IsGlobalMinimizer (reducedPotential a b c s) u v →
      IsGlobalMinimizer (reducedPotential a b c s) x y → Same u v x y) ↔
    ¬ (cos s = -1 ∧ |a - b| < a * b / c ∧ a * b / c < a + b)) (fun s k hP => ?_)
    (fun s hP => ?_) (fun s h0 h1 => ?_) s
  · rw [cos_add_int_mul_two_pi] at hP
    rw [← hP]
    refine ⟨fun H u v x y h h' => ?_, fun H u v x y h h' =>
      H u v x y (min_shift h k) (min_shift h' k)⟩
    have back {u v : ℝ} (h : IsGlobalMinimizer (reducedPotential a b c (s + k * (2 * π))) u v) :
        IsGlobalMinimizer (reducedPotential a b c s) u v := by
      have := min_shift h (-k)
      rwa [show s + k * (2 * π) + ((-k : ℤ) : ℝ) * (2 * π) = s by push_cast; ring] at this
    exact H u v x y (back h) (back h')
  · rw [cos_neg] at hP
    rw [← hP]
    have flip {u v x y : ℝ} (h : Same (-u) (-v) (-x) (-y)) : Same u v x y := by
      simpa only [Same, cos_neg, sin_neg, neg_inj] using h
    refine ⟨fun H u v x y h h' => ?_, fun H u v x y h h' =>
      flip (H _ _ _ _ (min_neg h) (min_neg h'))⟩
    have h2 := min_neg h
    have h3 := min_neg h'
    rw [neg_neg] at h2 h3
    exact flip (H _ _ _ _ h2 h3)
  · rcases h0.eq_or_lt with rfl | h0
    · rw [cos_zero]
      refine iff_of_true (fun u v x y h h' => ?_) (by norm_num)
      obtain ⟨c1, c2, -⟩ := residual_zero ha hb hc h
      obtain ⟨c3, c4, -⟩ := residual_zero ha hb hc h'
      have z {x : ℝ} (hx : cos x = 1) : sin x = 0 := sin_eq_zero_iff_cos_eq.mpr (Or.inl hx)
      exact ⟨c1.trans c3.symm, (z c1).trans (z c3).symm, c2.trans c4.symm,
        (z c2).trans (z c4).symm⟩
    rcases h1.eq_or_lt with rfl | h1
    · rw [cos_pi]
      constructor
      · rintro H ⟨-, hl, hu⟩
        obtain ⟨-, u, v, h, -⟩ := pi_interior_current ha hb hc hl.le hu.le
        have hJ := (pi_current_ne_zero_iff ha hb hc h).mpr ⟨hl, hu⟩
        have h2 := min_shift (min_neg h) 1
        rw [show -π + ((1 : ℤ) : ℝ) * (2 * π) = π by push_cast; ring] at h2
        have h3 := (H u v (-u) (-v) h h2).2.1
        rw [sin_neg] at h3
        have h4 : sin u = 0 := by linarith
        rw [← (stationary_of_min h).1, h4, mul_zero] at hJ
        exact hJ rfl
      · intro H u v x y h h'
        have J0 {u v : ℝ} (h : IsGlobalMinimizer (reducedPotential a b c π) u v) :
            sin u = 0 ∧ sin v = 0 := by
          obtain ⟨st1, st2⟩ := stationary_of_min h
          have hJ : c * sin (π - u - v) = 0 := by
            by_contra hn
            exact H ⟨rfl, (pi_current_ne_zero_iff ha hb hc h).mp hn⟩
          rw [hJ] at st1 st2
          exact ⟨(mul_eq_zero.mp st1).resolve_left ha.ne',
            (mul_eq_zero.mp st2).resolve_left hb.ne'⟩
        rcases pi_same_or_opposite ha hb hc h h' with h2 | ⟨e1, -, e3, -⟩
        · exact h2
        · rw [cos_neg] at e1 e3
          exact ⟨e1, (J0 h).1.trans (J0 h').1.symm, e3, (J0 h).2.trans (J0 h').2.symm⟩
    · refine iff_of_true (fun u v x y h h' => ?_) (fun H => ?_)
      · obtain ⟨d, d0, ds, -, -, tc, ts, bal⟩ := interior ha hb hc h0 h1 h
        obtain ⟨e, e0, es, -, -, tc', ts', bal'⟩ := interior ha hb hc h0 h1 h'
        have := balance_unique ha hb h1 d0 ds e0 es bal bal' hc
        subst this
        exact same_of_sum ha hb h h' (tc.trans tc'.symm) (ts.trans ts'.symm)
      · have := sin_pos_of_pos_of_lt_pi h0 h1
        nlinarith [sin_sq_add_cos_sq s, H.1]

/-- For `a, b > 0` the residual threshold at `s = π` lies strictly inside the range of `c` in
`unique_iff`, so uniqueness does not change there. -/
theorem threshold_inside (ha : 0 < a) (hb : 0 < b) :
    |a - b| < a * b / threshold a b π ∧ a * b / threshold a b π < a + b := by
  have hab : 0 < a * b := mul_pos ha hb
  have hr : 0 < √(a ^ 2 + b ^ 2) := by positivity
  rw [threshold_pi, div_div_cancel₀ hab.ne']
  constructor
  · refine lt_sqrt_of_sq_lt ?_
    rw [sq_abs]
    nlinarith
  · rw [sqrt_lt' (by positivity)]
    nlinarith

end Residual

section NearPi

variable {ι : Type*} {l : Filter ι}

/-- For `a > 0`, the limit of the printed formula along `s = π - k (b - a)` as `b ↓ a`
(`printed_tendsto`). -/
def printedLimit (a k : ℝ) : ℝ := a * (k * a) / √(1 + (k * a) ^ 2)

/-- For `a, c, k > 0`, the limit of the current at global minimizers along the same path
(`current_tendsto`). -/
def currentLimit (a c : ℝ) : ℝ :=
  2 * c * min 1 (a / (2 * c)) * √(1 - min 1 (a / (2 * c)) ^ 2)

theorem currentLimit_small {a c : ℝ} (hc : 0 < c) (h : a < 2 * c) :
    currentLimit a c = a * √(1 - a ^ 2 / (4 * c ^ 2)) := by
  have h1 : a / (2 * c) ≤ 1 := (div_le_one (by positivity)).mpr h.le
  rw [currentLimit, min_eq_right h1, mul_div_cancel₀ _ (by positivity), div_pow]
  ring_nf

theorem currentLimit_large {a c : ℝ} (hc : 0 < c) (h : 2 * c ≤ a) : currentLimit a c = 0 := by
  have h1 : 1 ≤ a / (2 * c) := (one_le_div (by positivity)).mpr h
  rw [currentLimit, min_eq_left h1]
  simp

theorem radius_flat {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (t : ℝ) :
    2 * a * |cos (t / 2)| ≤ radius a b t ∧
      radius a b t ≤ 2 * a * |cos (t / 2)| + 2 * (b - a) := by
  have hsq : radius a b t ^ 2 = (b - a) ^ 2 + 4 * a * b * |cos (t / 2)| ^ 2 := by
    rw [radius_sq, sq_abs, cos_sq (t / 2), mul_div_cancel₀ _ two_ne_zero]
    ring
  have h0 := abs_nonneg (cos (t / 2))
  have h1 := abs_cos_le_one (t / 2)
  set y := |cos (t / 2)|
  have hy : y ^ 2 ≤ y := by nlinarith
  have he : 0 ≤ b - a := by linarith
  constructor
  · rw [← sq_le_sq₀ (by positivity) (radius_nonneg _ _ _), hsq]
    nlinarith [mul_nonneg (mul_nonneg ha.le he) (sq_nonneg y), sq_nonneg (b - a)]
  · rw [← sq_le_sq₀ (radius_nonneg _ _ _) (by positivity), hsq]
    nlinarith [mul_nonneg (mul_nonneg ha.le he) (sub_nonneg.mpr hy),
      mul_nonneg (mul_nonneg ha.le he) h0, sq_nonneg (b - a)]

/-- Explicit localization near `s = π` for `a, c > 0`, `k ≥ 0` and `a ≤ b`. The half residual angle of
a global minimizer satisfies `(|sin(d/2)| - min 1 (a/(2c)))² ≤ (1 + ka)(b-a)/c`. -/
theorem half_residual {a b c k u v : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 ≤ k) (hab : a ≤ b)
    (h : IsGlobalMinimizer (reducedPotential a b c (π - k * (b - a))) u v) :
    (|sin ((π - k * (b - a) - u - v) / 2)| - min 1 (a / (2 * c))) ^ 2 ≤
      (1 + k * a) * (b - a) / c := by
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 (a / (2 * c)) := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have m1 : m ≤ 1 := hm ▸ min_le_left _ _
  have m2 : 2 * c * m ≤ a := by
    have : m ≤ a / (2 * c) := hm ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have key {x : ℝ} (hx : x ≤ 1) : 0 ≤ (a - 2 * c * m) * (m - x) := by
    rcases min_choice 1 (a / (2 * c)) with h1 | h1
    · rw [← hm] at h1
      rw [h1] at m2 ⊢
      exact mul_nonneg (by linarith) (by linarith)
    · rw [← hm] at h1
      rw [h1, mul_div_cancel₀ _ (by positivity), sub_self, zero_mul]
  rw [← hm]
  obtain ⟨e, he⟩ : ∃ e, e = b - a := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; linarith
  obtain ⟨D, hD⟩ : ∃ D, D = π - k * (b - a) - u - v := ⟨_, rfl⟩
  have shift (d : ℝ) : abs (|cos ((π - k * (b - a) - d) / 2)| - |sin (d / 2)|) ≤ k * e / 2 := by
    rw [show (π - k * (b - a) - d) / 2 = π / 2 - (d + k * e) / 2 by rw [he]; ring,
      cos_pi_div_two_sub]
    refine (abs_abs_sub_abs_le _ _).trans ((abs_sin_sub_sin_le _ _).trans ?_)
    rw [show (d + k * e) / 2 - d / 2 = k * e / 2 by ring, abs_of_nonneg (by positivity)]
  have hmin := ((global_min_iff_envelope a b c _ u v).mp h).2 (π - k * (b - a) - 2 * arcsin m)
  have huv : u + v = π - k * (b - a) - D := by rw [hD]; ring
  rw [huv, sub_sub_cancel, sub_sub_cancel] at hmin
  have hcos (d : ℝ) : cos d = 1 - 2 * |sin (d / 2)| ^ 2 := by
    rw [sq_abs, show d = 2 * (d / 2) by ring, cos_two_mul, mul_div_cancel_left₀ _ two_ne_zero]
    linarith [sin_sq_add_cos_sq (d / 2)]
  have hs : |sin (2 * arcsin m / 2)| = m := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, sin_arcsin (by linarith) m1, abs_of_pos m0]
  have s1 := shift D
  have s2 := shift (2 * arcsin m)
  have r1 := (radius_flat ha hab (π - k * (b - a) - D)).2
  have r2 := (radius_flat ha hab (π - k * (b - a) - 2 * arcsin m)).1
  rw [hcos D, hcos (2 * arcsin m), hs] at hmin
  rw [hs] at s2
  rw [← hD, ← he]
  have x1 := abs_sin_le_one (D / 2)
  set x := |sin (D / 2)|
  have a1 := (abs_le.mp s1).2
  have a2 := (abs_le.mp s2).1
  have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * a by positivity)
  have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 * a by positivity)
  rw [le_div_iff₀ hc]
  subst he
  nlinarith [key x1]

/-- For positive coefficients and `0 < s < π`, the current at a global minimizer is positive and is
given by the half residual angle. -/
theorem current_half {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h0 : 0 < s)
    (h1 : s < π) (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    0 < a * sin u ∧ a * sin u =
      2 * c * |sin ((s - u - v) / 2)| * √(1 - |sin ((s - u - v) / 2)| ^ 2) := by
  obtain ⟨d, d0, ds, -, sd, -⟩ := interior ha hb hc h0 h1 h
  have hd : 0 < sin (s - u - v) := by
    rw [sd]
    exact sin_pos_of_pos_of_lt_pi d0 (ds.trans h1)
  obtain ⟨t, ht⟩ : ∃ t, t = (s - u - v) / 2 := ⟨_, rfl⟩
  have e : s - u - v = 2 * t := by rw [ht]; ring
  have st := (stationary_of_min h).1
  rw [← ht]
  rw [e] at hd st
  have e2 : sin (2 * t) = 2 * |sin t| * |cos t| := by
    have h2 : sin (2 * t) = |2 * sin t * cos t| := by rw [← sin_two_mul, abs_of_pos hd]
    rw [h2, abs_mul, abs_mul, abs_two]
  have e3 : √(1 - |sin t| ^ 2) = |cos t| := by rw [sq_abs, ← abs_cos_eq_sqrt_one_sub_sin_sq]
  rw [st, e3]
  refine ⟨mul_pos hc hd, ?_⟩
  rw [e2]
  ring

/-- Let `a, c, k > 0`. Along `s = π - k (b - a)` with `b ↓ a`, any choice of global minimizers has
current tending to `currentLimit a c`. -/
theorem current_tendsto {a c k : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) {b u v : ι → ℝ}
    (hb : ∀ i, a < b i) (hl : Tendsto b l (𝓝 a))
    (h : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) c (π - k * (b i - a))) (u i) (v i)) :
    Tendsto (fun i => a * sin (u i)) l (𝓝 (currentLimit a c)) := by
  have he : Tendsto (fun i => b i - a) l (𝓝 0) := by simpa using hl.sub_const a
  have hx : Tendsto (fun i => |sin ((π - k * (b i - a) - u i - v i) / 2)|) l
      (𝓝 (min 1 (a / (2 * c)))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun i => √((1 + k * a) * (b i - a) / c)) l (𝓝 0) := by
      have := (((he.const_mul (1 + k * a)).div_const c).sqrt)
      simpa using this
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h2
    exact abs_le_sqrt (half_residual ha hc hk.le (hb i).le (h i))
  have hj : Continuous fun x : ℝ => 2 * c * x * √(1 - x ^ 2) := by fun_prop
  refine ((hj.tendsto _).comp hx).congr' ?_
  filter_upwards [he.eventually_lt_const (show 0 < π / k by positivity)] with i hi
  have h3 : k * (b i - a) < π := by
    rw [lt_div_iff₀ hk] at hi
    linarith
  have h4 : 0 < k * (b i - a) := mul_pos hk (by linarith [hb i])
  exact (current_half ha (ha.trans (hb i)) hc (by linarith) (by linarith) (h i)).2.symm

theorem printed_tendsto {a k : ℝ} (ha : 0 < a) {b : ι → ℝ} (hb : ∀ i, a < b i)
    (hl : Tendsto b l (𝓝 a)) :
    Tendsto (fun i => largeLambdaSineFormula a (b i) (π - k * (b i - a))) l
      (𝓝 (printedLimit a k)) :=
  (printed_scaling_limit ha).comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall fun i => hb i⟩)

/-- Let `a, c, k > 0`. Limit of the absolute error of the printed formula along the same path, for any
choice of global minimizers. -/
theorem error_tendsto {a c k : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) {b u v : ι → ℝ}
    (hb : ∀ i, a < b i) (hl : Tendsto b l (𝓝 a))
    (h : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) c (π - k * (b i - a))) (u i) (v i)) :
    Tendsto (fun i => |a * sin (u i) - largeLambdaSineFormula a (b i) (π - k * (b i - a))|) l
      (𝓝 |currentLimit a c - printedLimit a k|) :=
  ((current_tendsto ha hc hk hb hl h).sub (printed_tendsto ha hb hl)).abs

theorem printedLimit_bounds {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    0 < printedLimit a k ∧ printedLimit a k < a := by
  have hr : 0 < √(1 + (k * a) ^ 2) := by positivity
  refine ⟨by unfold printedLimit; positivity, ?_⟩
  rw [printedLimit, div_lt_iff₀ hr]
  exact mul_lt_mul_of_pos_left (lt_sqrt_of_sq_lt (by linarith)) ha

/-- For `a, c, k > 0` and `a < 2c` the limiting error vanishes at exactly one value of `k`. -/
theorem error_zero_iff {a c k : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (h : a < 2 * c) :
    |currentLimit a c - printedLimit a k| = 0 ↔ k = √(4 * c ^ 2 - a ^ 2) / a ^ 2 := by
  have hp : 0 < 4 * c ^ 2 - a ^ 2 := by nlinarith
  have hq : 0 < 1 + (k * a) ^ 2 := by positivity
  have h1 : 0 ≤ 1 - a ^ 2 / (4 * c ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  rw [abs_eq_zero, sub_eq_zero, currentLimit_small hc h, ← sq_eq_sq₀ (by positivity)
    (printedLimit_bounds ha hk).1.le, eq_div_iff (by positivity), ← sq_eq_sq₀ (by positivity)
    (sqrt_nonneg _), sq_sqrt hp.le, printedLimit, mul_pow, sq_sqrt h1, div_pow, sq_sqrt hq.le,
    eq_div_iff hq.ne']
  have e : a ^ 2 * (1 - a ^ 2 / (4 * c ^ 2)) * (1 + (k * a) ^ 2) - (a * (k * a)) ^ 2 =
      a ^ 2 / (4 * c ^ 2) * (4 * c ^ 2 - a ^ 2 - (k * a ^ 2) ^ 2) := by
    field_simp
    ring
  have hn : a ^ 2 / (4 * c ^ 2) ≠ 0 := by positivity
  constructor <;> intro h2
  · rw [← sub_eq_zero, e] at h2
    linarith [(mul_eq_zero.mp h2).resolve_left hn]
  · rw [← sub_eq_zero, e, h2, sub_self, mul_zero]

/-- For `a, c, k > 0` and `2c ≤ a` the limiting error equals `printedLimit a k`, which is positive. -/
theorem error_large {a c k : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (h : 2 * c ≤ a) :
    |currentLimit a c - printedLimit a k| = printedLimit a k ∧ 0 < printedLimit a k := by
  have hp := (printedLimit_bounds ha hk).1
  rw [currentLimit_large hc h, zero_sub, abs_neg, abs_of_pos hp]
  exact ⟨rfl, hp⟩

/-- For `a, k > 0`, the limiting error at fixed `c` tends to the positive number `a - printedLimit a k`
as `c → ∞`. This is the limit `b ↓ a` first and `c → ∞` second. -/
theorem error_iterated {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    Tendsto (fun c => |currentLimit a c - printedLimit a k|) atTop (𝓝 (a - printedLimit a k)) ∧
      0 < a - printedLimit a k := by
  have hb := (printedLimit_bounds ha hk).2
  have h1 : Tendsto (fun c : ℝ => a * √(1 - a ^ 2 / (4 * c ^ 2))) atTop (𝓝 a) := by
    have h2 : Tendsto (fun c : ℝ => a ^ 2 / (4 * c ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop four_pos)
    simpa using ((h2.const_sub 1).sqrt).const_mul a
  have h3 : Tendsto (fun c => currentLimit a c) atTop (𝓝 a) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop a] with c hc
    exact (currentLimit_small (ha.trans hc) (by linarith)).symm
  have h4 := (h3.sub_const (printedLimit a k)).abs
  rw [abs_of_pos (by linarith)] at h4
  exact ⟨h4, by linarith⟩

end NearPi

section Joint

variable {ι : Type*} {l : Filter ι}

/-- Equation for the limiting current when `c → ∞`, `b ↓ a` and `c (b - a) → r` with `r > 0`. -/
def JointRoot (a k r y : ℝ) : Prop :=
  0 ≤ y ∧ y * √(1 + (a * (k + y / r)) ^ 2) = a ^ 2 * (k + y / r)

theorem jointRoot_unique {a k r y z : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r)
    (hy : JointRoot a k r y) (hz : JointRoot a k r z) : y = z := by
  have key {y z : ℝ} (hy : JointRoot a k r y) (hz : JointRoot a k r z) : ¬ y < z := fun h => by
    obtain ⟨y0, ey⟩ := hy
    obtain ⟨z0, ez⟩ := hz
    have hw : k + y / r < k + z / r := by gcongr
    have w0 : 0 < k + y / r := by positivity
    have w1 : 0 < k + z / r := by positivity
    have hq : √(1 + (a * (k + y / r)) ^ 2) ≤ √(1 + (a * (k + z / r)) ^ 2) := by gcongr
    have hqp : 0 < √(1 + (a * (k + y / r)) ^ 2) := by positivity
    have cross : y * (k + z / r) < z * (k + y / r) := by
      have : y * (k + z / r) - z * (k + y / r) = k * (y - z) := by ring
      nlinarith
    have e : z * √(1 + (a * (k + z / r)) ^ 2) * (k + y / r) =
        y * √(1 + (a * (k + y / r)) ^ 2) * (k + z / r) := by
      rw [ey, ez]
      ring
    have h1 : y * (k + z / r) * √(1 + (a * (k + y / r)) ^ 2) <
        z * (k + y / r) * √(1 + (a * (k + y / r)) ^ 2) := mul_lt_mul_of_pos_right cross hqp
    have h2 : z * (k + y / r) * √(1 + (a * (k + y / r)) ^ 2) ≤
        z * (k + y / r) * √(1 + (a * (k + z / r)) ^ 2) := by gcongr
    linarith
  exact le_antisymm (not_lt.mp (key hz hy)) (not_lt.mp (key hy hz))

theorem jointRoot_exists {a k r : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r) :
    ∃ y, JointRoot a k r y := by
  have hc : Continuous fun y : ℝ =>
      a ^ 2 * (k + y / r) - y * √(1 + (a * (k + y / r)) ^ 2) := by fun_prop
  have h0 : 0 ≤ a ^ 2 * (k + 0 / r) - 0 * √(1 + (a * (k + 0 / r)) ^ 2) := by
    rw [zero_mul, sub_zero]
    positivity
  have h1 : a ^ 2 * (k + a / r) - a * √(1 + (a * (k + a / r)) ^ 2) ≤ 0 := by
    have : a * (k + a / r) ≤ √(1 + (a * (k + a / r)) ^ 2) := le_sqrt_of_sq_le (by linarith)
    nlinarith
  obtain ⟨y, hy, e⟩ := intermediate_value_Icc' ha.le hc.continuousOn ⟨h1, h0⟩
  exact ⟨y, hy.1, by linarith⟩

/-- For `a, k, r > 0` the solution of `JointRoot` exceeds the limit of the printed formula. -/
theorem jointRoot_gt {a k r y : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r)
    (hy : JointRoot a k r y) : printedLimit a k < y := by
  obtain ⟨y0, ey⟩ := hy
  have hyp : 0 < y := by
    refine lt_of_le_of_ne y0 fun h => ?_
    rw [← h, zero_mul] at ey
    have : 0 < a ^ 2 * (k + 0 / r) := by positivity
    linarith
  have hw : k < k + y / r := by linarith [div_pos hyp hr]
  have w1 : 0 < k + y / r := hk.trans hw
  have hq0 : 0 < √(1 + (k * a) ^ 2) := by positivity
  have hq1 : 0 < √(1 + (a * (k + y / r)) ^ 2) := by positivity
  rw [← mul_lt_mul_iff_left₀ hq1, ey, printedLimit, div_mul_eq_mul_div, div_lt_iff₀ hq0]
  have h2 : k * √(1 + (a * (k + y / r)) ^ 2) < (k + y / r) * √(1 + (k * a) ^ 2) := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow k, mul_pow (k + y / r),
      sq_sqrt (show 0 ≤ 1 + (a * (k + y / r)) ^ 2 by positivity),
      sq_sqrt (show 0 ≤ 1 + (k * a) ^ 2 by positivity)]
    nlinarith [mul_pos (sub_pos.mpr hw) (add_pos hk w1)]
  nlinarith [mul_lt_mul_of_pos_left h2 (show 0 < a ^ 2 by positivity)]

variable {a k : ℝ} {b c u v : ι → ℝ}

theorem residual_small (ha : 0 < a) (hk : 0 < k) (hb : ∀ i, a < b i) (hl : Tendsto b l (𝓝 a))
    (hc : Tendsto c l atTop)
    (h : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) (c i) (π - k * (b i - a))) (u i) (v i)) :
    ∃ d : ι → ℝ, Tendsto d l (𝓝 0) ∧ ∀ᶠ i in l, 0 < d i ∧ 0 < c i ∧
      a * sin (u i) = c i * sin (d i) ∧
      a * sin (u i) * √((b i - a) ^ 2 + 4 * a * b i * sin ((k * (b i - a) + d i) / 2) ^ 2) =
        a * b i * sin (k * (b i - a) + d i) := by
  have he : Tendsto (fun i => b i - a) l (𝓝 0) := by simpa using hl.sub_const a
  have ex (i : ι) : ∃ d : ℝ, (0 < c i → a < c i → k * (b i - a) < π → 0 < d ∧
      d ≤ π / 2 * (a / c i) ∧ a * sin (u i) = c i * sin d ∧
      a * sin (u i) * √((b i - a) ^ 2 + 4 * a * b i * sin ((k * (b i - a) + d) / 2) ^ 2) =
        a * b i * sin (k * (b i - a) + d)) := by
    by_cases H : 0 < c i ∧ a < c i ∧ k * (b i - a) < π
    · obtain ⟨c0, ac, hs⟩ := H
      have hbi := ha.trans (hb i)
      have h0 : 0 < k * (b i - a) := mul_pos hk (by linarith [hb i])
      obtain ⟨d, d0, ds, cd, sd, -, -, bal⟩ := interior ha hbi c0 (by linarith) (by linarith) (h i)
      have st := (stationary_of_min (h i)).1
      rw [sd] at st
      refine ⟨d, fun _ _ _ => ⟨d0, ?_, st, ?_⟩⟩
      · have hcos : 0 < cos d := cd ▸ cos_residual_pos ha.le hbi.le
          ((min_le_left _ _).trans_lt ac) (h i)
        have hd2 : d ≤ π / 2 := by
          by_contra hn
          exact hcos.not_ge (cos_nonpos_of_pi_div_two_le_of_le (not_le.mp hn).le (by linarith))
        have h2 := mul_le_sin d0.le hd2
        have h3 : sin d ≤ a / c i := by
          rw [le_div_iff₀ c0, mul_comm, ← st]
          exact mul_le_of_le_one_right ha.le (sin_le_one _)
        calc
          d = π / 2 * (2 / π * d) := by field_simp
          _ ≤ _ := by gcongr; exact h2.trans h3
      · have e1 : π - k * (b i - a) - d = π - (k * (b i - a) + d) := by ring
        have e2 : radius a (b i) (π - (k * (b i - a) + d)) =
            √((b i - a) ^ 2 + 4 * a * b i * sin ((k * (b i - a) + d) / 2) ^ 2) := by
          rw [← sqrt_sq (radius_nonneg a (b i) _), radius_near_pi]
          congr 1
          ring
        rw [e1, e2, sin_pi_sub, ← st] at bal
        exact bal
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ H⟩
  choose d hd using ex
  have ev : ∀ᶠ i in l, 0 < c i ∧ a < c i ∧ k * (b i - a) < π := by
    filter_upwards [hc.eventually_gt_atTop 0, hc.eventually_gt_atTop a,
      (he.const_mul k).eventually_lt_const (show k * 0 < π by rw [mul_zero]; exact pi_pos)]
      with i h1 h2 h3 using ⟨h1, h2, h3⟩
  refine ⟨d, ?_, ?_⟩
  · have h2 : Tendsto (fun i => π / 2 * (a / c i)) l (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hc : Tendsto (fun i => a / c i) l (𝓝 0)).const_mul
        (π / 2)
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [ev] with i hi using (hd i hi.1 hi.2.1 hi.2.2).1.le
    · filter_upwards [ev] with i hi using (hd i hi.1 hi.2.1 hi.2.2).2.1
  · filter_upwards [ev] with i hi
    obtain ⟨h1, -, h2, h3⟩ := hd i hi.1 hi.2.1 hi.2.2
    exact ⟨h1, hi.1, h2, h3⟩

/-- Let `a, k > 0`. If `c → ∞`, `b ↓ a` and `c (b - a) → r` with `0 < r < ∞`, then along
`s = π - k (b - a)` the current of any choice of global minimizers tends to the solution of
`JointRoot`. -/
theorem joint_finite {r y : ℝ} (ha : 0 < a) (hk : 0 < k) (hr : 0 < r) (hy : JointRoot a k r y)
    (hb : ∀ i, a < b i) (hl : Tendsto b l (𝓝 a)) (hc : Tendsto c l atTop)
    (hlam : Tendsto (fun i => c i * (b i - a)) l (𝓝 r))
    (h : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) (c i) (π - k * (b i - a))) (u i) (v i)) :
    Tendsto (fun i => a * sin (u i)) l (𝓝 y) := by
  obtain ⟨d, hd, ev⟩ := residual_small ha hk hb hl hc h
  rw [tendsto_iff_ultrafilter]
  intro g hg
  have he : Tendsto (fun i => b i - a) g (𝓝 0) := by simpa using (hl.mono_left hg).sub_const a
  have hd := hd.mono_left hg
  have hlam := hlam.mono_left hg
  have hbg := hl.mono_left hg
  have ev : ∀ᶠ i in (g : Filter ι), _ := ev.filter_mono hg
  obtain ⟨z, -, hz⟩ := (isCompact_Icc (a := -a) (b := a)).ultrafilter_le_nhds
    (g.map fun i => a * sin (u i)) (by
      rw [le_principal_iff]
      change ∀ᶠ i in (g : Filter ι), a * sin (u i) ∈ Set.Icc (-a) a
      refine Eventually.of_forall (fun i => ?_)
      have := abs_le.mp (abs_sin_le_one (u i))
      exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩)
  have hz : Tendsto (fun i => a * sin (u i)) g (𝓝 z) := hz
  have sinc1 {f : ι → ℝ} (hf : Tendsto f g (𝓝 0)) : Tendsto (fun i => sinc (f i)) g (𝓝 1) := by
    have := (continuous_sinc.tendsto 0).comp hf
    rwa [sinc_zero] at this
  have sinc_mul (x : ℝ) : sin x = sinc x * x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
  have hde : Tendsto (fun i => d i / (b i - a)) g (𝓝 (z / r)) := by
    have h2 := (hz.div hlam hr.ne').div (sinc1 hd) one_ne_zero
    rw [div_one] at h2
    refine h2.congr' ?_
    filter_upwards [ev, (sinc1 hd).eventually_ne one_ne_zero] with i hi hs
    have e0 : b i - a ≠ 0 := (sub_pos.mpr (hb i)).ne'
    have c0 := hi.2.1.ne'
    simp only [Pi.div_apply]
    rw [hi.2.2.1, sinc_mul (d i)]
    field_simp
  have hth : Tendsto (fun i => k * (b i - a) + d i) g (𝓝 0) := by
    simpa using (he.const_mul k).add hd
  have hrat : Tendsto (fun i => (k * (b i - a) + d i) / (b i - a)) g (𝓝 (k + z / r)) := by
    refine (hde.const_add k).congr fun i => ?_
    have e0 : b i - a ≠ 0 := (sub_pos.mpr (hb i)).ne'
    field_simp
  have hx : Tendsto (fun i => sin (k * (b i - a) + d i) / (b i - a)) g (𝓝 (k + z / r)) := by
    have := (sinc1 hth).mul hrat
    rw [one_mul] at this
    refine this.congr fun i => ?_
    rw [sinc_mul (k * (b i - a) + d i), mul_div_assoc]
  have hw : Tendsto (fun i => 2 * sin ((k * (b i - a) + d i) / 2) / (b i - a)) g
      (𝓝 (k + z / r)) := by
    have := (sinc1 (by simpa using hth.div_const 2)).mul hrat
    rw [one_mul] at this
    refine this.congr fun i => ?_
    rw [sinc_mul ((k * (b i - a) + d i) / 2)]
    ring
  have hL := hz.mul (((hbg.const_mul a).mul (hw.pow 2)).const_add 1).sqrt
  have hRt := (hbg.const_mul a).mul hx
  have heq : z * √(1 + a * a * (k + z / r) ^ 2) = a * a * (k + z / r) := by
    refine tendsto_nhds_unique (hL.congr' ?_) hRt
    filter_upwards [ev] with i hi
    have e0 : 0 < b i - a := sub_pos.mpr (hb i)
    have e1 : √(1 + a * b i * (2 * sin ((k * (b i - a) + d i) / 2) / (b i - a)) ^ 2) =
        √((b i - a) ^ 2 + 4 * a * b i * sin ((k * (b i - a) + d i) / 2) ^ 2) / (b i - a) := by
      rw [← sqrt_sq e0.le, ← sqrt_div (by have := ha.trans (hb i); positivity), sqrt_sq e0.le]
      congr 1
      field_simp
      ring
    rw [e1, ← mul_div_assoc, hi.2.2.2]
    ring
  have hz0 : 0 ≤ z := by
    refine ge_of_tendsto hz ?_
    filter_upwards [ev, hd.eventually_lt_const pi_pos] with i hi hi'
    rw [hi.2.2.1]
    exact mul_nonneg hi.2.1.le (sin_nonneg_of_nonneg_of_le_pi hi.1.le hi'.le)
  have hzy : z = y := jointRoot_unique ha hk hr ⟨hz0, by
    rw [show 1 + (a * (k + z / r)) ^ 2 = 1 + a * a * (k + z / r) ^ 2 by ring, heq]
    ring⟩ hy
  rw [← hzy]
  exact hz

/-- Let `a, k > 0`. If `c → ∞`, `b ↓ a` and `c (b - a) → 0`, then along `s = π - k (b - a)` the current
of any choice of global minimizers tends to `a`. -/
theorem joint_zero (ha : 0 < a) (hk : 0 < k) (hb : ∀ i, a < b i) (hl : Tendsto b l (𝓝 a))
    (hc : Tendsto c l atTop) (hlam : Tendsto (fun i => c i * (b i - a)) l (𝓝 0))
    (h : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) (c i) (π - k * (b i - a))) (u i) (v i)) :
    Tendsto (fun i => a * sin (u i)) l (𝓝 a) := by
  have he : Tendsto (fun i => b i - a) l (𝓝 0) := by simpa using hl.sub_const a
  have hinv : Tendsto (fun i => a * b i / c i) l (𝓝 0) := (hl.const_mul a).div_atTop hc
  have hP : Tendsto (fun i => √(((a + b i) ^ 2 - (a * b i / c i) ^ 2) *
      ((a * b i) ^ 2 - (c i * (b i - a)) ^ 2)) / (2 * a * b i)) l (𝓝 a) := by
    have h2 := ((((hl.const_add a).pow 2).sub (hinv.pow 2)).mul
      (((hl.const_mul a).pow 2).sub (hlam.pow 2))).sqrt.div (hl.const_mul (2 * a))
        (show 2 * a * a ≠ 0 by positivity)
    have e : √(((a + a) ^ 2 - 0 ^ 2) * ((a * a) ^ 2 - 0 ^ 2)) / (2 * a * a) = a := by
      rw [show ((a + a) ^ 2 - 0 ^ 2) * ((a * a) ^ 2 - 0 ^ 2) = (2 * a * a * a) ^ 2 by ring,
        sqrt_sq (by positivity)]
      field_simp
    rwa [e] at h2
  have hlow := hP.sub (hlam.const_mul k)
  rw [mul_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun i => mul_le_of_le_one_right ha.le (sin_le_one _))
  filter_upwards [hc.eventually_gt_atTop 0,
    (he.const_mul k).eventually_lt_const (show k * 0 < 2 * π by rw [mul_zero]; positivity),
    hlam.eventually_lt_const (show 0 < a * a by positivity),
    hinv.eventually_lt_const ha] with i c0 hs h1 h2
  have hbi := hb i
  have hb0 := ha.trans hbi
  have hl' : |a - b i| ≤ a * b i / c i := by
    rw [abs_sub_comm, abs_of_pos (by linarith), le_div_iff₀ c0]
    nlinarith
  obtain ⟨-, u₀, v₀, hm, e⟩ := pi_interior_current ha hb0 c0 hl' (by linarith)
  have h3 := current_exchange c0 (mul_pos hk (by linarith)) hs hm (h i)
  rw [← (stationary_of_min hm).1, ← (stationary_of_min (h i)).1, e] at h3
  have e2 : piCurrent a (b i) (c i) = √(((a + b i) ^ 2 - (a * b i / c i) ^ 2) *
      ((a * b i) ^ 2 - (c i * (b i - a)) ^ 2)) / (2 * a * b i) := by
    rw [piCurrent, show ((a + b i) ^ 2 * c i ^ 2 - (a * b i) ^ 2) *
        ((a * b i) ^ 2 - (a - b i) ^ 2 * c i ^ 2) = c i ^ 2 *
        (((a + b i) ^ 2 - (a * b i / c i) ^ 2) * ((a * b i) ^ 2 - (c i * (b i - a)) ^ 2)) by
      field_simp
      ring, sqrt_mul (by positivity), sqrt_sq c0.le]
    field_simp
  rw [e2] at h3
  linarith

/-- Let `a > 0` and `k` real. If `b ↓ a` and `c (b - a) → ∞`, the error of the printed formula along
`s = π - k (b - a)` tends to zero for any choice of global minimizers. -/
theorem joint_infinite (ha : 0 < a) (hb : ∀ i, a < b i) (hl : Tendsto b l (𝓝 a))
    (hlam : Tendsto (fun i => c i * (b i - a)) l atTop)
    (h : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) (c i) (π - k * (b i - a))) (u i) (v i)) :
    Tendsto (fun i => |a * sin (u i) - largeLambdaSineFormula a (b i) (π - k * (b i - a))|) l
      (𝓝 0) := by
  have he : Tendsto (fun i => b i - a) l (𝓝 0) := by simpa using hl.sub_const a
  have h2 : Tendsto (fun i => 6 * a * b i * a / (c i * (b i - a))) l (𝓝 0) :=
    ((hl.const_mul (6 * a)).mul_const a).div_atTop hlam
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h2
  filter_upwards [hlam.eventually_gt_atTop a, he.eventually_lt_const one_pos] with i h3 h4
  have e0 : 0 < b i - a := sub_pos.mpr (hb i)
  have hb0 := ha.trans (hb i)
  have c0 : 0 < c i := pos_of_mul_pos_left (ha.trans h3) e0.le
  have hac : a < c i := by nlinarith
  have hR : b i - a ≤ radius a (b i) (π - k * (b i - a)) := by
    have := (crossover_radius_bounds ha hb0 (π - k * (b i - a))).1
    rwa [abs_sub_comm, abs_of_pos e0] at this
  have hm : min a (b i) = a := min_eq_left (hb i).le
  have h5 := min_error_of_radius_pos ha hb0 (by rwa [hm]) (e0.trans_le hR) (h i)
  rw [hm] at h5
  exact h5.trans (by gcongr)

/-- Let `a, k > 0`. Limits of the error along `s = π - k (b - a)` when `c → ∞`, `b ↓ a` and `c (b - a)`
tends to zero or to a positive `r`. Both limits are positive. -/
theorem joint_error (ha : 0 < a) (hk : 0 < k) (hb : ∀ i, a < b i) (hl : Tendsto b l (𝓝 a))
    (hc : Tendsto c l atTop)
    (h : ∀ i, IsGlobalMinimizer (reducedPotential a (b i) (c i) (π - k * (b i - a))) (u i) (v i)) :
    (Tendsto (fun i => c i * (b i - a)) l (𝓝 0) →
      Tendsto (fun i => |a * sin (u i) - largeLambdaSineFormula a (b i) (π - k * (b i - a))|) l
        (𝓝 (a - printedLimit a k)) ∧ 0 < a - printedLimit a k) ∧
    ∀ r y, 0 < r → JointRoot a k r y → Tendsto (fun i => c i * (b i - a)) l (𝓝 r) →
      Tendsto (fun i => |a * sin (u i) - largeLambdaSineFormula a (b i) (π - k * (b i - a))|) l
        (𝓝 (y - printedLimit a k)) ∧ 0 < y - printedLimit a k := by
  have hp := printed_tendsto (k := k) ha hb hl
  constructor
  · intro hlam
    have hpos : 0 < a - printedLimit a k := by linarith [(printedLimit_bounds ha hk).2]
    have h2 := ((joint_zero ha hk hb hl hc hlam h).sub hp).abs
    rw [abs_of_pos hpos] at h2
    exact ⟨h2, hpos⟩
  · intro r y hr hy hlam
    have hpos : 0 < y - printedLimit a k := by linarith [jointRoot_gt ha hk hr hy]
    have h2 := ((joint_finite ha hk hr hy hb hl hc hlam h).sub hp).abs
    rw [abs_of_pos hpos] at h2
    exact ⟨h2, hpos⟩

end Joint

def residual_sign_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.residual_sign"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def residual_pos_of_cos_nonneg_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.residual_pos_of_cos_nonneg"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def threshold_lt_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.threshold_lt"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def threshold_pi_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.threshold_pi"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pi_same_or_opposite_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.pi_same_or_opposite"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def unique_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.unique_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def threshold_inside_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.threshold_inside"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def half_residual_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.half_residual"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def current_tendsto_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.current_tendsto"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def error_tendsto_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.error_tendsto"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def error_zero_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.error_zero_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def error_large_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.error_large"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def error_iterated_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.error_iterated"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def joint_infinite_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.joint_infinite"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def jointRoot_exists_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.jointRoot_exists"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def jointRoot_unique_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.jointRoot_unique"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def jointRoot_gt_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.jointRoot_gt"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def joint_finite_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.joint_finite"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def joint_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.joint_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def joint_error_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_134.joint_error"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_134
