/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_79
import LeanHEP.Topics.StrongCP.Extensions.T001_86

/-!
# Review R-F001-86: denominator scales of slowly growing rotor cutoffs

F001-86 corrects one overview bullet of T001-86. Let m > 0 and sin(πt) ≠ 0. Let Z be the
zero-shift partition sum `part m t N β`, let φ = πt(2N+1) and let N → ∞ with N/√β → 0. On a branch
where sin φ → 0, cos φ converges and Z is eventually nonzero, the global product contains the
square of (√β/N) Z. The local product, on a fixed interval of positive length containing zero,
contains the square of (β/N) Z. The transitions therefore lie at |Z| of order N/√β and N/β. The
results below test this for β → ∞ through all real values. The earlier audit R001-86 used sequences
with β = N⁴.

* `transition_scales` states both transitions of the bullet as one theorem. On each scale it covers
  a rescaled sum that tends to zero, has a nonzero limit or grows in norm.
* `global_scale_golden` attains the global scale at the inverse golden ratio. For every real κ ≠ 0
  some cutoffs give the global limit 1/κ², while the local susceptibility tends to the contact
  value.
* `local_scale` assumes that N/√β has a finite limit and that (β/N) |Z| stays bounded. Then the
  twist is rational, sin φ is eventually zero and (β/N) |Z| has a positive limit. These are the
  exactly cancelling paths of `cancelling_unbounded_joint` in T001-79. Hence (β/N) Z cannot tend
  to zero, by `local_sum_not_small`. `local_scale_third` is an instance at twist 1/3.
* `detuning_ne_zero` concerns the limit p of √β sin φ assumed in `signed_root`, `signed_scale`,
  `intermediate` and `shifted_intermediate`. These also assume that N/√β converges. For β → ∞
  through all real values p is then zero and the twist is rational, so the alternative d = 0 in
  `intermediate` does not occur. Along sequences of volumes both p ≠ 0 and d = 0 are possible, by
  `detuning_on_fibonacci`.

Source: Ai:2024cnp#DEF-02, #DEF-03, #CLAIM-03, as extended in T001-86.
Signed-By: @philip-soerensen-physics | model: claude-opus-5-6 | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_86

open Filter Topology
open LeanHEP.Topics.StrongCP.LinearCut LeanHEP.Topics.StrongCP.LocalGlobal
open LeanHEP.Topics.StrongCP.LocalGlobalLimits LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.RotorJointNonInteger

noncomputable section

/-- Global susceptibility of the zero-shift sum with cutoff `N β` at volume `β`. -/
def globalAt (m t : ℝ) (N : ℝ → ℕ) (β : ℝ) : ℂ :=
  globalSusc (rotorContactSusceptibility m) (cutoffVar (sectorWindow (N β)) m 0 t β) β

/-- Local susceptibility of the same sum on the interval `[a, b]`. -/
def localAt (m t a b : ℝ) (N : ℝ → ℕ) (β : ℝ) : ℂ :=
  localWindow (rotorContactSusceptibility m) (cutoffVar (sectorWindow (N β)) m 0 t β) β a b

/-- The partition sum multiplied by `W β / N β`. -/
def scaledSum (W : ℝ → ℝ) (m t : ℝ) (N : ℝ → ℕ) (β : ℝ) : ℂ :=
  ((W β / (N β : ℝ) : ℝ) : ℂ) * part m t (N β) β

/-! ## Both scales on a cancelling branch -/

lemma globalAt_eq (m t : ℝ) (N : ℝ → ℕ) {β : ℝ} (hβ : 0 < β) :
    globalAt m t N β = cutoffVar (sectorWindow (N β)) m 0 t β := globalSusc_eq _ _ hβ

lemma sq_scaledSum_sqrt (m t : ℝ) (N : ℝ → ℕ) {β : ℝ} (hβ : 0 < β) :
    scaledSum Real.sqrt m t N β ^ 2 = slowD m t N β := by
  have h : ((Real.sqrt β : ℝ) : ℂ) ^ 2 = β := by exact_mod_cast Real.sq_sqrt hβ.le
  rw [scaledSum, slowD, mul_pow, Complex.ofReal_div, div_pow, h, Complex.ofReal_natCast]
  ring

lemma scaledSum_id (m t : ℝ) (N : ℝ → ℕ) {β : ℝ} (hβ : 0 < β) :
    scaledSum id m t N β = Real.sqrt β * scaledSum Real.sqrt m t N β := by
  rw [scaledSum, scaledSum, ← mul_assoc, ← Complex.ofReal_mul, mul_div_assoc',
    Real.mul_self_sqrt hβ.le, id]

lemma scaledSum_sqrt_tendsto_zero {m t : ℝ} {N : ℝ → ℕ} {κ : ℂ}
    (h : Tendsto (scaledSum id m t N) atTop (𝓝 κ)) :
    Tendsto (scaledSum Real.sqrt m t N) atTop (𝓝 0) := by
  have h1 := h.mul ((Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop))
  rw [Complex.ofReal_zero, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have h2 : (Real.sqrt β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hβ).ne'
  simp only [Function.comp_apply, scaledSum_id m t N hβ, Complex.ofReal_inv]
  field_simp

lemma cos_limit_sq {φ : ℝ → ℝ} {c : ℝ}
    (hs : Tendsto (fun β => Real.sin (φ β)) atTop (𝓝 0))
    (hc : Tendsto (fun β => Real.cos (φ β)) atTop (𝓝 c)) : c ^ 2 = 1 := by
  refine tendsto_nhds_unique (hc.pow 2) ?_
  have h := (hs.pow 2).const_sub 1
  norm_num at h
  exact h.congr fun β => by rw [Real.cos_sq']

/-- Both transitions of the corrected overview bullet, under the hypotheses of `slow_product` and
for an interval of positive length containing zero. Let `g` and `l` be the partition sum times
`√β / N` and `β / N`. The global susceptibility tends to zero if `‖g‖ → ∞`, has a finite nonzero
limit if `g` has one, and diverges in norm if `g → 0`. The local one responds to `l` in the same
way, with the contact value in place of zero. It tends to the contact value if `g` has a nonzero
limit. -/
theorem transition_scales {m t c a b : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hi : Tendsto N atTop atTop)
    (hn : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0))
    (hs : Tendsto (fun β => Real.sin (phase t (N β))) atTop (𝓝 0))
    (hc : Tendsto (fun β => Real.cos (phase t (N β))) atTop (𝓝 c))
    (hz : ∀ᶠ β in atTop, part m t (N β) β ≠ 0)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    let B : ℂ := rotorContactSusceptibility m
    let A : ℂ := ((1 / Real.sin (Real.pi * t) ^ 2 : ℝ) : ℂ)
    let g := scaledSum Real.sqrt m t N
    let l := scaledSum id m t N
    (Tendsto (fun β => ‖g β‖) atTop atTop → Tendsto (globalAt m t N) atTop (𝓝 0)) ∧
    (∀ κ : ℂ, κ ≠ 0 → Tendsto g atTop (𝓝 κ) →
      Tendsto (globalAt m t N) atTop (𝓝 (A / κ ^ 2)) ∧
      Tendsto (localAt m t a b N) atTop (𝓝 B)) ∧
    (Tendsto g atTop (𝓝 0) → Tendsto (fun β => ‖globalAt m t N β‖) atTop atTop) ∧
    (Tendsto (fun β => ‖l β‖) atTop atTop → Tendsto (localAt m t a b N) atTop (𝓝 B)) ∧
    (∀ κ : ℂ, κ ≠ 0 → Tendsto l atTop (𝓝 κ) →
      Tendsto (localAt m t a b N) atTop (𝓝 (B + ((b - a : ℝ) : ℂ) * (A / κ ^ 2)))) ∧
    (Tendsto l atTop (𝓝 0) → Tendsto (fun β => ‖localAt m t a b N β‖) atTop atTop) := by
  intro B A g l
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 ht))
  have hpos := eventually_gt_atTop (0 : ℝ)
  have hG : Tendsto (fun β => cutoffVar (sectorWindow (N β)) m 0 t β * g β ^ 2) atTop (𝓝 A) := by
    have h := slow_product hm ht N hi hn hs hc hz
    rw [← Complex.ofReal_pow, div_pow, neg_sq, cos_limit_sq hs hc] at h
    exact h.congr' (hpos.mono fun β hβ => by simp only [g, sq_scaledSum_sqrt m t N hβ])
  have hl : (fun β : ℝ => (β : ℂ) * g β ^ 2) =ᶠ[atTop] fun β => l β ^ 2 := by
    filter_upwards [hpos] with β hβ
    have h : ((Real.sqrt β : ℝ) : ℂ) ^ 2 = β := by exact_mod_cast Real.sq_sqrt hβ.le
    simp only [g, l, scaledSum_id m t N hβ, mul_pow, h]
  have hL : Tendsto (fun β : ℝ => cutoffVar (sectorWindow (N β)) m 0 t β / β * l β ^ 2) atTop
      (𝓝 A) := by
    refine hG.congr' ?_
    filter_upwards [hpos, hl] with β hβ h
    have hβ' : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    rw [← h]; field_simp
  have hglobal {f : ℂ → ℂ} {F : Filter ℂ}
      (h : Tendsto (fun β => f (cutoffVar (sectorWindow (N β)) m 0 t β)) atTop F) :
      Tendsto (fun β => f (globalAt m t N β)) atTop F :=
    h.congr' (hpos.mono fun β hβ => by simp only [globalAt_eq m t N hβ])
  have hsq {f : ℝ → ℂ} (h : Tendsto (fun β => ‖f β‖) atTop atTop) :
      Tendsto (fun β => ‖f β ^ 2‖) atTop atTop := by
    simp_rw [norm_pow]
    exact (tendsto_pow_atTop two_ne_zero).comp h
  have hloc {L : ℂ} (h : Tendsto (fun β : ℝ => cutoffVar (sectorWindow (N β)) m 0 t β / β) atTop
      (𝓝 L)) := localWindow_tendsto_of_scaled (rotorContactSusceptibility m) h ha hb
  obtain ⟨g0, g1, g2⟩ := alternatives hA hG
  have hrates (h : Tendsto g atTop (𝓝 0)) := rates hA hG h (rotorContactSusceptibility m) ha hb hab
  refine ⟨fun h => hglobal (f := id) (g2 (hsq h)), fun κ hκ h => ?_, fun h => ?_, fun h => ?_,
    fun κ hκ h => ?_, fun h => ?_⟩
  · have h1 := g1 _ (pow_ne_zero 2 hκ) (h.pow 2)
    refine ⟨hglobal (f := id) h1, ?_⟩
    have h2 := hloc (L := 0) (by simpa [div_eq_mul_inv] using h1.mul tendsto_inv_ofReal)
    rwa [mul_zero, add_zero] at h2
  · exact (hrates h).1.congr' (hpos.mono fun β hβ => by simp only [globalAt_eq m t N hβ])
  · have h2 := hloc ((alternatives hA hL).2.2 (hsq h))
    rwa [mul_zero, add_zero] at h2
  · exact (hrates (scaledSum_sqrt_tendsto_zero h)).2.2.1 _ (pow_ne_zero 2 hκ)
      ((h.pow 2).congr' hl.symm)
  · refine (hrates (scaledSum_sqrt_tendsto_zero h)).2.1 ?_
    have h1 := h.pow 2
    rw [zero_pow two_ne_zero] at h1
    exact h1.congr' hl.symm

/-! ## Rational twists at the local scale -/

/-- Let `η, K ≥ 0` with `3 η K < 1`. Suppose that for all large `X` the integer `H X` is nonzero,
`|H X| ≤ η X` and `t * H X` lies within `K / X` of the integer `A X`. Then `t` is rational. -/
lemma rational_of_multiples {t η K : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K) (hsmall : 3 * (η * K) < 1)
    {H A : ℝ → ℤ} (h0 : ∀ᶠ X in atTop, H X ≠ 0)
    (h1 : ∀ᶠ X in atTop, |(H X : ℝ)| ≤ η * X)
    (h2 : ∀ᶠ X in atTop, |t * H X - A X| ≤ K / X) : ∃ q : ℚ, (q : ℝ) = t := by
  obtain ⟨X₀, hX⟩ := eventually_atTop.mp
    (h0.and (h1.and (h2.and (eventually_ge_atTop (1 : ℝ)))))
  have hX₀ : 1 ≤ X₀ := (hX X₀ le_rfl).2.2.2
  have hge (k : ℕ) : X₀ ≤ 2 ^ k * X₀ :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have step : ∀ X, X₀ ≤ X → (A (2 * X) : ℚ) / H (2 * X) = A X / H X := by
    intro X hXX
    obtain ⟨n1, b1, e1, p1⟩ := hX X hXX
    obtain ⟨n2, b2, e2, _⟩ := hX (2 * X) (by linarith)
    have hlt : |((A (2 * X) * H X - A X * H (2 * X) : ℤ) : ℝ)| < 1 := by
      have e : ((A (2 * X) * H X - A X * H (2 * X) : ℤ) : ℝ) =
          (t * H X - A X) * H (2 * X) - (t * H (2 * X) - A (2 * X)) * H X := by
        push_cast; ring
      rw [e]
      calc _ ≤ |(t * H X - A X) * H (2 * X)| + |(t * H (2 * X) - A (2 * X)) * H X| :=
            abs_sub _ _
        _ = |t * H X - A X| * |(H (2 * X) : ℝ)| +
            |t * H (2 * X) - A (2 * X)| * |(H X : ℝ)| := by rw [abs_mul, abs_mul]
        _ ≤ K / X * (η * (2 * X)) + K / (2 * X) * (η * X) := by gcongr
        _ = 5 / 2 * (η * K) := by field_simp; norm_num
        _ < 1 := by have h9 := mul_nonneg hη hK; linarith
    have hzero := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    rw [div_eq_div_iff (by exact_mod_cast n2) (by exact_mod_cast n1)]
    exact_mod_cast sub_eq_zero.mp hzero
  have hconst (k : ℕ) : (A (2 ^ k * X₀) : ℚ) / H (2 ^ k * X₀) = A X₀ / H X₀ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, step _ (hge k), ih]
  have hle (k : ℕ) : |t - ((A X₀ / H X₀ : ℚ) : ℝ)| ≤ K / X₀ * (1 / 2) ^ k := by
    obtain ⟨n1, _, e1, _⟩ := hX _ (hge k)
    have hH : (H (2 ^ k * X₀) : ℝ) ≠ 0 := by exact_mod_cast n1
    have hH1 : 1 ≤ |(H (2 ^ k * X₀) : ℝ)| := by exact_mod_cast Int.one_le_abs n1
    rw [← hconst k]
    push_cast
    rw [show t - (A (2 ^ k * X₀) : ℝ) / H (2 ^ k * X₀) =
      (t * H (2 ^ k * X₀) - A (2 ^ k * X₀)) / H (2 ^ k * X₀) by field_simp, abs_div]
    refine ((div_le_self (abs_nonneg _) hH1).trans e1).trans (le_of_eq ?_)
    rw [div_pow, one_pow]; field_simp
  have hlim : Tendsto (fun k : ℕ => K / X₀ * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (K / X₀)
  exact ⟨_, (sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto' hlim hle))).symm⟩

/-- `|sin (π x)|` is at least twice the distance from `x` to the nearest integer. -/
lemma two_mul_dist_round_le (x : ℝ) : 2 * |x - round x| ≤ |Real.sin (Real.pi * x)| := by
  have hpi := Real.pi_pos
  have h : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (x - round x))| := by
    rw [mul_sub, mul_comm Real.pi (round x : ℝ), Real.sin_sub_int_mul_pi, abs_mul, abs_zpow,
      abs_neg, abs_one, one_zpow, one_mul]
  have h1 := Real.mul_abs_le_abs_sin (x := Real.pi * (x - round x)) (by
    rw [abs_mul, abs_of_pos hpi]; nlinarith [abs_sub_round x])
  rw [h]
  refine (le_of_eq ?_).trans h1
  rw [abs_mul, abs_of_pos hpi]; field_simp

/-- If `N / √β` converges and `√β |sin φ|` stays bounded as `β → ∞` through all real values, then
the twist is rational. -/
theorem rational_twist {t r C : ℝ} (N : ℝ → ℕ)
    (hn : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 r))
    (hb : ∀ᶠ β in atTop, Real.sqrt β * |Real.sin (phase t (N β))| ≤ C) :
    ∃ q : ℚ, (q : ℝ) = t := by
  have hsq : Tendsto (fun X : ℝ => X ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℤ, ∀ X, h X = 2 * (N (X ^ 2) : ℤ) + 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℤ, ∀ X, a X = round (t * h X) := ⟨_, fun _ => rfl⟩
  obtain ⟨K, hK, hCK⟩ : ∃ K : ℝ, 0 < K ∧ C ≤ K := ⟨|C| + 1, by positivity, by
    linarith [le_abs_self C]⟩
  have hlim : Tendsto (fun X => (h X : ℝ) / X) atTop (𝓝 (2 * r)) := by
    have h1 := ((hn.comp hsq).const_mul 2).add tendsto_inv_atTop_zero
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    simp only [Function.comp_apply, Real.sqrt_sq hX.le, hh]
    push_cast; field_simp
  have hE : ∀ᶠ X in atTop, |t * h X - a X| ≤ K / (2 * X) := by
    filter_upwards [hsq.eventually hb, eventually_gt_atTop (0 : ℝ)] with X h1 hX
    have h2 := two_mul_dist_round_le (t * h X)
    rw [Real.sqrt_sq hX.le, show phase t (N (X ^ 2)) = Real.pi * (t * h X) by
      rw [hh]; unfold phase; push_cast; ring] at h1
    rw [ha, le_div_iff₀ (by positivity)]
    nlinarith
  have hr : 0 ≤ r := ge_of_tendsto hn (Eventually.of_forall fun β => by positivity)
  rcases hr.eq_or_lt with rfl | hr
  · -- slow cutoffs: use the odd integers themselves
    refine rational_of_multiples (η := 1 / (3 * K + 1)) (by positivity) hK.le ?_
      (H := h) (A := a) (Eventually.of_forall fun X => by rw [hh]; omega) ?_ ?_
    · rw [show 3 * (1 / (3 * K + 1) * K) = 3 * K / (3 * K + 1) by ring, div_lt_one (by positivity)]
      linarith
    · rw [mul_zero] at hlim
      filter_upwards [hlim.abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity :
        |(0 : ℝ)| < 1 / (3 * K + 1))), eventually_gt_atTop (0 : ℝ)] with X h1 hX
      rw [abs_div, abs_of_pos hX, div_lt_iff₀ hX] at h1
      exact h1.le
    · filter_upwards [hE, eventually_gt_atTop (0 : ℝ)] with X h1 hX
      exact h1.trans (div_le_div_of_nonneg_left hK.le hX (by linarith))
  · -- cutoffs of order `√β`: use increments over a slightly longer scale
    obtain ⟨e, he, hsmall⟩ : ∃ e : ℝ, 0 < e ∧ 3 * (3 * r * e * K) < 1 := by
      refine ⟨1 / (9 * r * K + 1), by positivity, ?_⟩
      rw [show 3 * (3 * r * (1 / (9 * r * K + 1)) * K) = 9 * r * K / (9 * r * K + 1) by ring,
        div_lt_one (by positivity)]
      linarith
    have hscale : Tendsto (fun X : ℝ => (1 + e) * X) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    have hd : Tendsto (fun X => ((h ((1 + e) * X) - h X : ℤ) : ℝ) / X) atTop
        (𝓝 (2 * r * e)) := by
      have h1 := ((hlim.comp hscale).const_mul (1 + e)).sub hlim
      rw [show (1 + e) * (2 * r) - 2 * r = 2 * r * e by ring] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
      simp only [Function.comp_apply]
      push_cast; field_simp
    have hre : 0 < r * e := by positivity
    refine rational_of_multiples (η := 3 * r * e) (by positivity) hK.le hsmall
      (H := fun X => h ((1 + e) * X) - h X) (A := fun X => a ((1 + e) * X) - a X) ?_ ?_ ?_
    · filter_upwards [hd.eventually_ne (by positivity : 2 * r * e ≠ 0)] with X h1 h2
      have h3 : h ((1 + e) * X) - h X = 0 := h2
      exact h1 (by rw [h3]; simp)
    · filter_upwards [hd.abs.eventually (gt_mem_nhds (by
        rw [abs_of_pos (by positivity)]; nlinarith : |2 * r * e| < 3 * r * e)),
        eventually_gt_atTop (0 : ℝ)] with X h1 hX
      rw [abs_div, abs_of_pos hX, div_lt_iff₀ hX] at h1
      exact h1.le
    · filter_upwards [hE, hscale.eventually hE, eventually_gt_atTop (0 : ℝ)] with X h1 h2 hX
      have h3 : K / (2 * ((1 + e) * X)) ≤ K / (2 * X) :=
        div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith)
      push_cast
      rw [show t * ((h ((1 + e) * X) : ℝ) - h X) - ((a ((1 + e) * X) : ℝ) - a X) =
        (t * h ((1 + e) * X) - a ((1 + e) * X)) - (t * h X - a X) by ring]
      calc _ ≤ _ := abs_sub _ _
        _ ≤ K / (2 * X) + K / (2 * X) := add_le_add (h2.trans h3) h1
        _ = K / X := by field_simp; norm_num

/-- Under the hypotheses of `rational_twist` the sine is zero for all large `β`. -/
theorem sine_eventually_zero {t r C : ℝ} (N : ℝ → ℕ)
    (hn : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 r))
    (hb : ∀ᶠ β in atTop, Real.sqrt β * |Real.sin (phase t (N β))| ≤ C) :
    ∀ᶠ β in atTop, Real.sin (phase t (N β)) = 0 := by
  obtain ⟨q, rfl⟩ := rational_twist N hn hb
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  filter_upwards [hb, Real.tendsto_sqrt_atTop.eventually_gt_atTop (C * q.den / 2),
    eventually_gt_atTop (0 : ℝ)] with β h1 h2 hβ
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = q * (2 * (N β : ℝ) + 1) := ⟨_, rfl⟩
  have hp : phase q (N β) = Real.pi * x := by rw [hx]; unfold phase; ring
  have hs := Real.sqrt_pos.mpr hβ
  rw [hp] at h1 ⊢
  have h3 := two_mul_dist_round_le x
  have hint : (q.den : ℝ) * (x - round x) =
      ((q.num * (2 * N β + 1) - q.den * round x : ℤ) : ℝ) := by
    have hq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    push_cast
    rw [hx, ← hq]; ring
  have hlt : |((q.num * (2 * N β + 1) - q.den * round x : ℤ) : ℝ)| < 1 := by
    rw [← hint, abs_mul, abs_of_pos hd]
    by_contra hcon
    push Not at hcon
    have h4 : Real.sqrt β * (2 * |x - round x|) ≤ C :=
      (mul_le_mul_of_nonneg_left h3 hs.le).trans h1
    have h5 : 2 * Real.sqrt β ≤ q.den * (Real.sqrt β * (2 * |x - round x|)) := by nlinarith
    nlinarith
  have h6 : q.num * (2 * N β + 1) - q.den * round x = 0 :=
    Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
  rw [h6, Int.cast_zero] at hint
  rw [show x = (round x : ℤ) by linarith [(mul_eq_zero.mp hint).resolve_left hd.ne'], mul_comm]
  exact Real.sin_int_mul_pi _

/-- The hypotheses below are shared by `signed_root`, `signed_scale`, `intermediate` and
`shifted_intermediate`. They force a rational twist and `p = 0`. For `r > 0` the number
`detuning m t r p c`, whose square is the constant `d` in `intermediate`, is then nonzero. -/
theorem detuning_ne_zero {m t r p c : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hn : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 r))
    (hs : Tendsto (fun β => Real.sqrt β * Real.sin (phase t (N β))) atTop (𝓝 p))
    (hc : Tendsto (fun β => Real.cos (phase t (N β))) atTop (𝓝 c)) :
    (∃ q : ℚ, (q : ℝ) = t) ∧ p = 0 ∧ (0 < r → detuning m t r p c ≠ 0) := by
  have hb : ∀ᶠ β in atTop, Real.sqrt β * |Real.sin (phase t (N β))| ≤ |p| + 1 := by
    filter_upwards [hs.abs.eventually (gt_mem_nhds (lt_add_one |p|))] with β h
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg β)] at h
    exact h.le
  have hzero := sine_eventually_zero N hn hb
  have hp : p = 0 := tendsto_nhds_unique hs (tendsto_const_nhds.congr'
    (hzero.mono fun β h => by simp only [h, mul_zero]))
  have hc2 := cos_limit_sq (tendsto_const_nhds.congr' (hzero.mono fun β h => h.symm)) hc
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc2
  have hcos := cos_pi_mul_ne_zero_of_sin_odd_eq_zero hzero.exists.choose_spec
  refine ⟨rational_twist N hn hb, hp, fun hr => ?_⟩
  simp only [detuning, hp, zero_div, zero_sub]
  exact mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.mpr (by positivity))

/-- Along the Fibonacci volumes `fibVol v` of T001-86, for every `v > 0`, the same limits exist with
`p > 0`, and the detuning vanishes exactly for `v = fibSlope m`. The restriction in
`detuning_ne_zero` therefore comes from taking `β → ∞` through all real values. -/
theorem detuning_on_fibonacci {m v : ℝ} (hv : 0 < v) :
    let p := Real.sqrt v * (Real.pi / (2 * Real.sqrt 5))
    Tendsto (fibVol v) atTop atTop ∧
    Tendsto (fun j => (fibCut j : ℝ) / Real.sqrt (fibVol v j)) atTop (𝓝 (1 / Real.sqrt v)) ∧
    Tendsto (fun j => Real.sqrt (fibVol v j) * Real.sin (phase gold (fibCut j))) atTop (𝓝 p) ∧
    Tendsto (fun j => Real.cos (phase gold (fibCut j))) atTop (𝓝 (-1)) ∧
    0 < p ∧ (detuning m gold (1 / Real.sqrt v) p (-1) = 0 ↔ v = fibSlope m) := by
  intro p
  have hn : Tendsto (fun j => (fibCut j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp fib_grows
  have hv0 := Real.sqrt_pos.mpr hv
  have hroot (j : ℕ) : Real.sqrt (fibVol v j) = Real.sqrt v * fibCut j := by
    rw [fibVol, Real.sqrt_mul hv.le, Real.sqrt_sq (Nat.cast_nonneg _)]
  have key {w A S C α : ℝ} (hw : 0 < w) (hA : 0 < A) (hS : 0 < S) :
      w * A / S - α * (1 / w) * (-1 * C) / S ^ 2 = 0 ↔ w ^ 2 = -α * C / (S * A) := by
    have e : w * A / S - α * (1 / w) * (-1 * C) / S ^ 2 =
        (w ^ 2 * (S * A) - -α * C) / (w * S ^ 2) := by field_simp
    rw [e, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero, eq_div_iff (by positivity)]
  refine ⟨((tendsto_pow_atTop two_ne_zero).comp hn).const_mul_atTop hv, ?_, ?_, fib_phase.2,
    by positivity, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with j hj
    rw [hroot]; field_simp
  · refine (fib_phase.1.const_mul (Real.sqrt v)).congr fun j => ?_
    rw [hroot, mul_assoc]
  · have h := key (α := 2 * Real.pi ^ 2 * m) (C := Real.cos angle) hv0
      (by positivity : 0 < Real.pi / (2 * Real.sqrt 5)) angle_signs.1
    rw [Real.sq_sqrt hv.le] at h
    simp only [detuning, mul_eq_zero, (Real.exp_pos _).ne', false_or]
    exact h

/-- The signed approximation of T001-86 rescaled by `W / N`. -/
lemma scaled_approx (m t W : ℝ) {N : ℕ} {β : ℝ} (hN : 0 < N) (hβ : 0 < β) :
    let α := 2 * Real.pi ^ 2 * m
    let x := Real.pi * t
    W / N * approx m t N β = Real.exp (-α * ((N : ℝ) / Real.sqrt β) ^ 2) *
      (W / N * Real.sin (phase t N) / Real.sin x -
        α * (W / β) * Real.cos (phase t N - x) / Real.sin x ^ 2) := by
  intro α x
  have h5 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [show phase t N - x = 2 * x * N by unfold phase; ring, div_pow, Real.sq_sqrt hβ.le]
  change _ * (Real.exp (-(α / β) * (N : ℝ) ^ 2) * (Real.sin (phase t N) / Real.sin x -
    α / β * N * Real.cos (2 * x * N) / Real.sin x ^ 2)) = _
  rw [show -(α / β) * (N : ℝ) ^ 2 = -α * ((N : ℝ) ^ 2 / β) by ring]
  field_simp

/-- `signed_rate` for the rescaled sum. -/
lemma scaledSum_sub_approx {m t r : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hi : Tendsto N atTop atTop)
    (hn : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 r))
    (W : ℝ → ℝ) (hW : ∀ᶠ β in atTop, 0 ≤ W β ∧ W β ≤ β) :
    Tendsto (fun β => scaledSum W m t N β - ((W β / N β * approx m t (N β) β : ℝ) : ℂ)) atTop
      (𝓝 0) := by
  refine (signed_rate hm ht N hi hn W hW).congr fun β => ?_
  rw [scaledSum, Complex.ofReal_mul]; ring

lemma exp_limit (m : ℝ) {r : ℝ} {N : ℝ → ℕ}
    (hn : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 r)) :
    Tendsto (fun β => Real.exp (-(2 * Real.pi ^ 2 * m) * ((N β : ℝ) / Real.sqrt β) ^ 2)) atTop
      (𝓝 (Real.exp (-(2 * Real.pi ^ 2 * m) * r ^ 2))) :=
  (Real.continuous_exp.tendsto _).comp ((hn.pow 2).const_mul _)

/-- Let `m > 0`, `sin (π t) ≠ 0` and `N → ∞`, and let `N / √β` have a finite limit. If the sine is
zero for all large `β`, the partition sum has order `N / β`. -/
lemma cancelling_sum_norm {m t r : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hi : Tendsto N atTop atTop)
    (hn : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 r))
    (h0 : ∀ᶠ β in atTop, Real.sin (phase t (N β)) = 0) :
    Tendsto (fun β => ‖scaledSum id m t N β‖) atTop (𝓝 (Real.exp (-(2 * Real.pi ^ 2 * m) * r ^ 2) *
      (2 * Real.pi ^ 2 * m * |Real.cos (Real.pi * t)| / Real.sin (Real.pi * t) ^ 2))) := by
  have h1 := (scaledSum_sub_approx hm ht N hi hn id
    ((eventually_ge_atTop (0 : ℝ)).mono fun β h => ⟨h, le_rfl⟩)).norm
  have h2 : Tendsto (fun β => ‖((id β / N β * approx m t (N β) β : ℝ) : ℂ)‖) atTop
      (𝓝 (Real.exp (-(2 * Real.pi ^ 2 * m) * r ^ 2) *
        (2 * Real.pi ^ 2 * m * |Real.cos (Real.pi * t)| / Real.sin (Real.pi * t) ^ 2))) := by
    refine ((exp_limit m hn).mul_const _).congr' ?_
    filter_upwards [h0, hi.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)] with β h3 h4 hβ
    have h5 : |Real.cos (phase t (N β))| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, Real.cos_sq', h3]; norm_num
    rw [scaled_approx m t _ h4 hβ, Real.cos_sub, h3, id, div_self hβ.ne', Complex.norm_real,
      Real.norm_eq_abs, abs_mul, Real.abs_exp]
    simp only [mul_zero, zero_div, zero_mul, add_zero, zero_sub, abs_neg, abs_div, abs_mul, h5,
      abs_pow, sq_abs, mul_one, one_mul, abs_of_pos hm, abs_of_pos Real.pi_pos, abs_two]
  rw [norm_zero] at h1
  refine tendsto_of_tendsto_of_dist h2 (squeeze_zero (fun _ => dist_nonneg) (fun β => ?_) h1)
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_norm_sub_norm_le _ _

/-- The local scale. Let `m > 0`, `sin (π t) ≠ 0` and `N → ∞`. Suppose `N / √β` has a finite limit
and `β / N` times the partition sum stays bounded as `β → ∞` through all real values. Then the
twist is rational, the sine is eventually zero and the norm of the rescaled sum has a positive
limit. By `cancelling_unbounded_joint` the local susceptibility on an interval of positive length
containing zero has a limit that differs from the contact value, and the global one diverges in
norm. -/
theorem local_scale {m t r C a b : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hi : Tendsto N atTop atTop)
    (hn : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 r))
    (hC : ∀ᶠ β in atTop, ‖scaledSum id m t N β‖ ≤ C)
    (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    (∃ q : ℚ, (q : ℝ) = t) ∧ (∀ᶠ β in atTop, Real.sin (phase t (N β)) = 0) ∧
    (∃ δ > 0, Tendsto (fun β => ‖scaledSum id m t N β‖) atTop (𝓝 δ)) ∧
    zeroCoefficient m 0 t ≠ 0 ∧
    Tendsto (localAt m t a b N) atTop (𝓝 ((rotorContactSusceptibility m : ℂ) +
      ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 t)) ∧
    Tendsto (fun β => ‖globalAt m t N β‖) atTop atTop := by
  obtain ⟨E, hE, hEr⟩ : ∃ E, 0 < E ∧ E < Real.exp (-(2 * Real.pi ^ 2 * m) * r ^ 2) :=
    exists_between (Real.exp_pos _)
  obtain ⟨α, hα⟩ : ∃ α, α = 2 * Real.pi ^ 2 * m := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hs0 := abs_pos.mpr ht
  obtain ⟨R, hR⟩ : ∃ R, R = |Real.sin (Real.pi * t)| * ((C + 1) / E +
    α / Real.sin (Real.pi * t) ^ 2) := ⟨_, rfl⟩
  -- a bounded sum bounds the rescaled sine
  have hsin : ∀ᶠ β in atTop, β / N β * |Real.sin (phase t (N β))| ≤ R := by
    have h1 := (scaledSum_sub_approx hm ht N hi hn id
      ((eventually_ge_atTop (0 : ℝ)).mono fun β h => ⟨h, le_rfl⟩)).norm
    rw [norm_zero] at h1
    filter_upwards [hC, h1.eventually (gt_mem_nhds zero_lt_one), hi.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ), (exp_limit m hn).eventually (lt_mem_nhds hEr)]
      with β h2 h3 h4 hβ h5
    have h6 : (0 : ℝ) < N β := by exact_mod_cast h4
    have h7 : |β / N β * approx m t (N β) β| ≤ C + 1 := by
      have h8 := norm_sub_norm_le ((id β / N β * approx m t (N β) β : ℝ) : ℂ)
        (scaledSum id m t N β)
      rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, id] at h8
      rw [id] at h3
      linarith
    rw [scaled_approx m t β h4 hβ, abs_mul, Real.abs_exp, div_self hβ.ne', mul_one, ← hα] at h7
    rw [← hα] at h5
    have h8 : |β / N β * Real.sin (phase t (N β)) / Real.sin (Real.pi * t) -
        α * Real.cos (phase t (N β) - Real.pi * t) / Real.sin (Real.pi * t) ^ 2| ≤
        (C + 1) / E := by
      rw [le_div_iff₀ hE, mul_comm]
      exact (mul_le_mul_of_nonneg_right h5.le (abs_nonneg _)).trans h7
    have h9 : |α * Real.cos (phase t (N β) - Real.pi * t) / Real.sin (Real.pi * t) ^ 2| ≤
        α / Real.sin (Real.pi * t) ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos hα0, abs_pow, sq_abs]
      gcongr
      exact mul_le_of_le_one_right hα0.le (Real.abs_cos_le_one _)
    have h10 := (abs_sub_abs_le_abs_sub _ _).trans h8
    have h11 : β / N β * |Real.sin (phase t (N β))| = |Real.sin (Real.pi * t)| *
        |β / N β * Real.sin (phase t (N β)) / Real.sin (Real.pi * t)| := by
      rw [abs_div, abs_mul, abs_of_pos (div_pos hβ h6)]; field_simp
    rw [h11, hR]
    exact mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have hroot : ∀ᶠ β in atTop, Real.sqrt β * |Real.sin (phase t (N β))| ≤ (|r| + 1) * |R| := by
    filter_upwards [hsin, hi.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ),
      hn.abs.eventually (gt_mem_nhds (lt_add_one |r|))] with β h1 h2 hβ h3
    have h4 : (0 : ℝ) < N β := by exact_mod_cast h2
    have hs := Real.sqrt_pos.mpr hβ
    have e : Real.sqrt β * |Real.sin (phase t (N β))| =
        (N β : ℝ) / Real.sqrt β * (β / N β * |Real.sin (phase t (N β))|) := by
      field_simp
      rw [Real.sq_sqrt hβ.le, mul_comm]
    rw [abs_of_nonneg (by positivity)] at h3
    rw [e]
    exact mul_le_mul h3.le (h1.trans (le_abs_self R)) (by positivity) (by positivity)
  have hzero := sine_eventually_zero N hn hroot
  have hcos := cos_pi_mul_ne_zero_of_sin_odd_eq_zero hzero.exists.choose_spec
  obtain ⟨-, -, h1, h2, h3, -⟩ := cancelling_unbounded_joint hm ht N hi hn hzero ha hb hab.ne
  exact ⟨rational_twist N hn hroot, hzero,
    ⟨_, by positivity, cancelling_sum_norm hm ht N hi hn hzero⟩, h1, h3, h2⟩

/-- Hence, for `m`, `t` and `N` as in `local_scale`, `β / N` times the partition sum does not tend
to zero as `β → ∞` through all real values. The last alternative of `transition_scales` does not
occur there. -/
theorem local_sum_not_small {m t r : ℝ} (hm : 0 < m) (ht : Real.sin (Real.pi * t) ≠ 0)
    (N : ℝ → ℕ) (hi : Tendsto N atTop atTop)
    (hn : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 r)) :
    ¬ Tendsto (scaledSum id m t N) atTop (𝓝 0) := by
  intro h
  have h1 := h.norm
  rw [norm_zero] at h1
  obtain ⟨-, -, ⟨δ, hδ, h2⟩, -⟩ := local_scale (C := 1) (a := -1) (b := 1) hm ht N hi hn
    (h1.eventually (ge_mem_nhds zero_lt_one)) (by norm_num) (by norm_num) (by norm_num)
  exact hδ.ne (tendsto_nhds_unique h1 h2)

/-- The cutoff `3 ⌊β^(1/4)⌋ + 1`, for `β ≥ 0`. -/
def thirdCut (β : ℝ) : ℕ := 3 * ⌊Real.sqrt (Real.sqrt β)⌋₊ + 1

/-- An instance at twist `1 / 3` for `m > 0`, with `N / √β → 0`. All hypotheses of `slow_product`
and `slow_local_product` hold, and `β / N` times the norm of the partition sum tends to
`4 π² m / 3`. The local susceptibility on an interval of positive length containing zero has a
finite limit that differs from the contact value. The global one diverges in norm. -/
theorem local_scale_third {m a b : ℝ} (hm : 0 < m) (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    Tendsto thirdCut atTop atTop ∧
    Tendsto (fun β => (thirdCut β : ℝ) / Real.sqrt β) atTop (𝓝 0) ∧
    (∀ β, Real.sin (phase (1 / 3) (thirdCut β)) = 0) ∧
    (∀ β, Real.cos (phase (1 / 3) (thirdCut β)) = -1) ∧
    (∀ᶠ β in atTop, part m (1 / 3) (thirdCut β) β ≠ 0) ∧
    Tendsto (fun β => ‖scaledSum id m (1 / 3) thirdCut β‖) atTop (𝓝 (4 * Real.pi ^ 2 * m / 3)) ∧
    zeroCoefficient m 0 (1 / 3) ≠ 0 ∧
    Tendsto (localAt m (1 / 3) a b thirdCut) atTop (𝓝 ((rotorContactSusceptibility m : ℂ) +
      ((b - a : ℝ) : ℂ) * zeroCoefficient m 0 (1 / 3))) ∧
    Tendsto (fun β => ‖globalAt m (1 / 3) thirdCut β‖) atTop atTop := by
  have hw : Tendsto (fun β : ℝ => Real.sqrt (Real.sqrt β)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  have hi : Tendsto thirdCut atTop atTop :=
    tendsto_atTop_mono (fun β => show ⌊Real.sqrt (Real.sqrt β)⌋₊ ≤ thirdCut β by
      unfold thirdCut; omega) (tendsto_nat_floor_atTop.comp hw)
  have hn : Tendsto (fun β => (thirdCut β : ℝ) / Real.sqrt β) atTop (𝓝 0) := by
    have hwi := tendsto_inv_atTop_zero.comp hw
    have h1 := (((tendsto_nat_floor_div_atTop (R := ℝ)).comp hw).const_mul 3 |>.add hwi).mul hwi
    norm_num at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have h2 := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hβ)
    obtain ⟨w, hwβ⟩ : ∃ w, w = Real.sqrt (Real.sqrt β) := ⟨_, rfl⟩
    have h3 : Real.sqrt β = w ^ 2 := by rw [hwβ, Real.sq_sqrt (Real.sqrt_nonneg β)]
    rw [thirdCut, ← hwβ, h3]
    rw [← hwβ] at h2
    push_cast; field_simp
  have harg (β : ℝ) : phase (1 / 3) (thirdCut β) =
      Real.pi + (⌊Real.sqrt (Real.sqrt β)⌋₊ : ℕ) * (2 * Real.pi) := by
    unfold phase thirdCut; push_cast; ring
  have hs (β : ℝ) : Real.sin (phase (1 / 3) (thirdCut β)) = 0 := by
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  have hc (β : ℝ) : Real.cos (phase (1 / 3) (thirdCut β)) = -1 := by
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hx : Real.pi * (1 / 3) = Real.pi / 3 := by ring
  have ht : Real.sin (Real.pi * (1 / 3)) ≠ 0 := by
    rw [hx, Real.sin_pi_div_three]; positivity
  have h0 : ∀ᶠ β in atTop, Real.sin (phase (1 / 3) (thirdCut β)) = 0 := Eventually.of_forall hs
  obtain ⟨h1, -, h2, h3, h4, -⟩ := cancelling_unbounded_joint hm ht thirdCut hi hn h0 ha hb hab.ne
  refine ⟨hi, hn, hs, hc, h1, ?_, h2, h4, h3⟩
  convert cancelling_sum_norm hm ht thirdCut hi hn h0 using 2
  rw [hx, Real.sin_pi_div_three, Real.cos_pi_div_three, div_pow, Real.sq_sqrt (by norm_num),
    zero_pow two_ne_zero, mul_zero, Real.exp_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring

/-! ## The global scale at the inverse golden ratio -/

/-- For every `X ≥ 1` there are coprime `p` and `q` with `X ≤ q ≤ 2 X` and `q |gold q - p| ≤ 1`.
The proof takes consecutive Fibonacci numbers. -/
lemma fibonacci_pair {X : ℝ} (hX : 1 ≤ X) : ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧ X ≤ q ∧
    (q : ℝ) ≤ 2 * X ∧ q * |gold * q - p| ≤ 1 := by
  have hex : ∃ k : ℕ, X ≤ Nat.fib (k + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_ge X
    exact ⟨k + 4, hk.trans (by
      exact_mod_cast (show k ≤ k + 5 by omega).trans (Nat.le_fib_self (by omega)))⟩
  obtain ⟨k, h1, h2⟩ : ∃ k : ℕ, X ≤ Nat.fib (k + 1) ∧ (Nat.fib (k + 1) : ℝ) ≤ 2 * X := by
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | j
    · norm_num; linarith
    · have h3 := Nat.find_min hex (m := j) (by omega)
      push Not at h3
      have h4 : (Nat.fib (j + 1 + 1) : ℝ) ≤ 2 * Nat.fib (j + 1) := by
        have h5 : Nat.fib (j + 1 + 1) ≤ 2 * Nat.fib (j + 1) := by
          have := Nat.fib_le_fib_succ (n := j)
          rw [Nat.fib_add_two]; omega
        exact_mod_cast h5
      linarith
  refine ⟨Nat.fib k, Nat.fib (k + 1), Nat.fib_pos.mpr (by omega), Nat.fib_coprime_fib_succ _,
    h1, h2, ?_⟩
  have e : gold * (Nat.fib (k + 1) : ℝ) - Nat.fib k = -Real.goldenConj ^ (k + 1) := by
    rw [← Real.goldenConj_mul_fib_succ_add_fib k, gold]; ring
  have h5 : (Nat.fib (k + 1) : ℝ) ≤ Real.goldenRatio ^ (k + 1) := by
    rw [← Real.goldenRatio_mul_fib_succ_add_fib k]
    nlinarith [Real.one_lt_goldenRatio, Nat.cast_nonneg (α := ℝ) (Nat.fib (k + 1)),
      Nat.cast_nonneg (α := ℝ) (Nat.fib k)]
  rw [e, abs_neg]
  calc _ ≤ Real.goldenRatio ^ (k + 1) * |Real.goldenConj ^ (k + 1)| :=
        mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
    _ = |(Real.goldenRatio * Real.goldenConj) ^ (k + 1)| := by
        rw [mul_pow, abs_mul, abs_of_pos (pow_pos Real.goldenRatio_pos _)]
    _ = 1 := by rw [Real.goldenRatio_mul_goldenConj]; simp

/-- For `X ≥ 1` and real `τ`, some natural `n ≤ 2 X` has `gold * n - τ` within `2 / X` of an
integer. -/
lemma golden_residue {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) :
    ∃ (n : ℕ) (j : ℤ), (n : ℝ) ≤ 2 * X ∧ |gold * n - τ - j| ≤ 2 / X := by
  obtain ⟨p, q, hq, hpq, h1, h2, h3⟩ := fibonacci_pair hX
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  obtain ⟨f, hf⟩ : ∃ f : ℤ, f = ⌊q * τ⌋ := ⟨_, rfl⟩
  obtain ⟨n, hn, hmod⟩ := Nat.exists_mul_mod_eq_of_coprime (f % q).toNat hpq hq.ne'
  obtain ⟨j, hj⟩ : (q : ℤ) ∣ p * n - f := by
    apply Int.ModEq.dvd
    have h4 : ((p * n : ℕ) : ℤ) ≡ ((f % q).toNat : ℤ) [ZMOD q] :=
      (Int.natCast_modEq_iff).mpr hmod
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')] at h4
    push_cast at h4
    exact (h4.trans (Int.mod_modEq _ _)).symm
  have hj' : (p : ℝ) * n - f = q * j := by exact_mod_cast hj
  have hnq : (n : ℝ) ≤ q := by exact_mod_cast hn.le
  refine ⟨n, j, hnq.trans h2, ?_⟩
  have e : gold * n - τ - j = (n * (gold * q - p) + (f - q * τ)) / q := by
    field_simp
    linear_combination hj'
  have h5 : |(f : ℝ) - q * τ| ≤ 1 := by
    rw [hf, abs_le]
    constructor <;> linarith [Int.floor_le (q * τ), Int.lt_floor_add_one (q * τ)]
  have h6 : |(n : ℝ) * (gold * q - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_right hnq (abs_nonneg _)).trans h3
  rw [e, abs_div, abs_of_pos hq']
  calc _ ≤ (1 + 1) / (q : ℝ) := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add h6 h5)
    _ ≤ 2 / X := by
        rw [show (1 : ℝ) + 1 = 2 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) h1

/-- The global scale is attained for `β → ∞` through all real values. For `m > 0` and every `κ ≠ 0`
there are cutoffs at the twist `t = gold` that satisfy all hypotheses of `slow_product` and for
which `√β / N` times the partition sum tends to `κ / sin (π t)`. The global susceptibility tends
to `1 / κ²`. The local one tends to the contact value on every interval of positive length
containing zero. -/
theorem global_scale_golden {m κ : ℝ} (hm : 0 < m) (hκ : κ ≠ 0) :
    ∃ N : ℝ → ℕ, Tendsto N atTop atTop ∧
      Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0) ∧
      Tendsto (fun β => Real.sin (phase gold (N β))) atTop (𝓝 0) ∧
      Tendsto (fun β => Real.cos (phase gold (N β))) atTop (𝓝 1) ∧
      (∀ᶠ β in atTop, part m gold (N β) β ≠ 0) ∧
      Tendsto (scaledSum Real.sqrt m gold N) atTop
        (𝓝 ((κ / Real.sin (Real.pi * gold) : ℝ) : ℂ)) ∧
      Tendsto (globalAt m gold N) atTop (𝓝 ((1 / κ ^ 2 : ℝ) : ℂ)) ∧
      ∀ a b, a ≤ 0 → 0 ≤ b → a < b →
        Tendsto (localAt m gold a b N) atTop (𝓝 (rotorContactSusceptibility m : ℂ)) := by
  obtain ⟨v, hvdef⟩ : ∃ v : ℝ → ℝ, ∀ β, v β = Real.sqrt (Real.sqrt (Real.sqrt β)) :=
    ⟨_, fun _ => rfl⟩
  have hv4 (β : ℝ) : Real.sqrt β = v β ^ 4 := by
    rw [hvdef, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hv : Tendsto v atTop atTop := by
    refine (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      Real.tendsto_sqrt_atTop)).congr fun β => (hvdef β).symm
  have hvi : Tendsto (fun β => (v β)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hv
  have hv1 := hv.eventually_ge_atTop 1
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℕ, ∀ β, L β = ⌊v β ^ 3⌋₊ := ⟨_, fun _ => rfl⟩
  choose n j hn hj using fun β : ℝ => golden_residue (le_max_left 1 (v β ^ 2))
    (κ * L β / (2 * Real.pi * Real.sqrt β) - gold / 2 - gold * L β)
  obtain ⟨err, herr⟩ : ∃ err : ℝ → ℝ, ∀ β, err β = gold * n β -
      (κ * L β / (2 * Real.pi * Real.sqrt β) - gold / 2 - gold * L β) - j β := ⟨_, fun _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ, ∀ β, d β = κ * L β / Real.sqrt β + 2 * Real.pi * err β :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℕ, ∀ β, N β = L β + n β := ⟨_, fun _ => rfl⟩
  -- sizes relative to `v = β^(1/8)`
  have hL3 : Tendsto (fun β => (L β : ℝ) / v β ^ 3) atTop (𝓝 1) := by
    have h := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      ((tendsto_pow_atTop three_ne_zero).comp hv)
    exact h.congr fun β => by simp only [Function.comp_apply, hL]
  have hn3 : Tendsto (fun β => (n β : ℝ) / v β ^ 3) atTop (𝓝 0) := by
    have h : Tendsto (fun β => 2 * (v β)⁻¹) atTop (𝓝 0) := by simpa using hvi.const_mul 2
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [hv1] with β h1; positivity
    · filter_upwards [hv1] with β h1
      have h2 := hn β
      rw [max_eq_right (one_le_pow₀ h1)] at h2
      rw [div_le_iff₀ (by positivity), show 2 * (v β)⁻¹ * v β ^ 3 = 2 * v β ^ 2 by field_simp]
      exact h2
  have hN3 : Tendsto (fun β => (N β : ℝ) / v β ^ 3) atTop (𝓝 1) := by
    have h := hL3.add hn3
    rw [add_zero] at h
    exact h.congr fun β => by rw [hN]; push_cast; ring
  have hNroot : Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop (𝓝 0) := by
    have h := hN3.mul hvi
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hv1] with β h1
    rw [hv4]; field_simp
  have hi : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono (fun β => show ⌊v β ^ 3⌋₊ ≤ N β by rw [hN, hL]; omega)
      (tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop three_ne_zero).comp hv))
  have hverr : Tendsto (fun β => v β * err β) atTop (𝓝 0) := by
    have h : Tendsto (fun β => 2 * (v β)⁻¹) atTop (𝓝 0) := by simpa using hvi.const_mul 2
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hv1] with β h1
    have h2 := hj β
    rw [max_eq_right (one_le_pow₀ h1), ← herr] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith)]
    calc _ ≤ v β * (2 / v β ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by field_simp
  have hvd : Tendsto (fun β => v β * d β) atTop (𝓝 κ) := by
    have h := (hL3.const_mul κ).add (hverr.const_mul (2 * Real.pi))
    rw [mul_one, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hv1] with β h1
    rw [hd, hv4]; field_simp
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have h := hvd.mul hvi
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hv1] with β h1
    field_simp
  have hphase : ∀ᶠ β in atTop, phase gold (N β) = d β + j β * (2 * Real.pi) := by
    filter_upwards [hv1] with β h1
    rw [hd, herr, hN, hv4]
    unfold phase
    push_cast
    have := Real.pi_pos
    field_simp
    ring
  have hsin : ∀ᶠ β in atTop, Real.sin (phase gold (N β)) = Real.sin (d β) :=
    hphase.mono fun β h => by rw [h, Real.sin_add_int_mul_two_pi]
  have hcos : ∀ᶠ β in atTop, Real.cos (phase gold (N β)) = Real.cos (d β) :=
    hphase.mono fun β h => by rw [h, Real.cos_add_int_mul_two_pi]
  have hs : Tendsto (fun β => Real.sin (phase gold (N β))) atTop (𝓝 0) := by
    have h := (Real.continuous_sin.tendsto 0).comp hd0
    rw [Real.sin_zero] at h
    exact h.congr' (hsin.mono fun β h => h.symm)
  have hc : Tendsto (fun β => Real.cos (phase gold (N β))) atTop (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp hd0
    rw [Real.cos_zero] at h
    exact h.congr' (hcos.mono fun β h => h.symm)
  have hrate : Tendsto (fun β => Real.sqrt β / N β * Real.sin (phase gold (N β))) atTop
      (𝓝 κ) := by
    have h := ((hN3.inv₀ one_ne_zero).mul hvd).mul ((Real.continuous_sinc.tendsto 0).comp hd0)
    rw [inv_one, one_mul, Real.sinc_zero, mul_one] at h
    refine h.congr' ?_
    filter_upwards [hv1, hsin, hi.eventually_gt_atTop 0] with β h1 h2 h3
    have h4 : (0 : ℝ) < N β := by exact_mod_cast h3
    rw [h2, hv4, Function.comp_apply]
    by_cases h5 : d β = 0
    · rw [h5]; simp
    · rw [Real.sinc_of_ne_zero h5]; field_simp
  have ht : Real.sin (Real.pi * gold) ≠ 0 := angle_signs.1.ne'
  have hsum : Tendsto (scaledSum Real.sqrt m gold N) atTop
      (𝓝 ((κ / Real.sin (Real.pi * gold) : ℝ) : ℂ)) := by
    have h1 := scaledSum_sub_approx hm ht N hi hNroot Real.sqrt (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
      exact ⟨Real.sqrt_nonneg β, Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩⟩)
    have h2 : Tendsto (fun β => Real.sqrt β / N β * approx m gold (N β) β) atTop
        (𝓝 (κ / Real.sin (Real.pi * gold))) := by
      have hw : Tendsto (fun β : ℝ => Real.sqrt β / β) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr fun β => by
          rw [Function.comp_apply, Real.sqrt_div_self', one_div]
      have h3 := (exp_limit m hNroot).mul ((hrate.div_const (Real.sin (Real.pi * gold))).sub
        (((hw.const_mul (2 * Real.pi ^ 2 * m)).mul ((hc.mul_const (Real.cos (Real.pi * gold))).add
          (hs.mul_const (Real.sin (Real.pi * gold))))).div_const (Real.sin (Real.pi * gold) ^ 2)))
      norm_num at h3
      refine h3.congr' ?_
      filter_upwards [hi.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℝ)] with β h4 hβ
      rw [scaled_approx m gold _ h4 hβ, Real.cos_sub, neg_mul]
    have h3 := h1.add ((Complex.continuous_ofReal.tendsto _).comp h2)
    rw [zero_add] at h3
    exact h3.congr fun β => by simp only [Function.comp_apply, sub_add_cancel]
  have hκ' : ((κ / Real.sin (Real.pi * gold) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero hκ ht)
  have hz : ∀ᶠ β in atTop, part m gold (N β) β ≠ 0 :=
    (hsum.eventually_ne hκ').mono fun β h => right_ne_zero_of_mul h
  have key (a b : ℝ) (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :=
    (transition_scales hm ht N hi hNroot hs hc hz ha hb hab).2.1 _ hκ' hsum
  refine ⟨N, hi, hNroot, hs, hc, hz, hsum, ?_, fun a b ha hb hab => (key a b ha hb hab).2⟩
  convert (key (-1) 1 (by norm_num) (by norm_num) (by norm_num)).1 using 2
  rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
  congr 1
  field_simp

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_86
