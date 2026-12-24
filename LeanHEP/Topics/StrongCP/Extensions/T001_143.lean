import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_69
import LeanHEP.Topics.StrongCP.Extensions.T001_107
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import LeanHEP.Topics.StrongCP.Extensions.T001_135

/-!
# Bessel quotients with separate summation windows

Ai:2020ptm, CPlimits.tex L2050–2079 (EQ-17 and LIMIT-04).
The tail terms in EQ-17 carry separate numerator and denominator cutoffs.
We use these radii for the two truncated Bessel sums.
We study their ratio for positive Bessel scales, first at sublinear exterior
index and then at positive charge density. In the flattened case the relevant
window scale is the square root of the interior scale. With the exterior
weight retained and at finite positive density, a window of radius comparable
to the interior scale can instead truncate the concentration point. The limits
below are statements about these Bessel sums. The physical limit in LIMIT-04
supplies the comparison with the source.

@arossia94 | gpt-6.2-astra | ultra
-/

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_143

open T001_119 T001_135 T001_93

/-- Single shifted coefficient with numerator radius A and denominator radius B. -/
def unequalRatio (keep : Bool) (a b : ℝ) (A B : ℕ) (d m : ℤ) : ℝ :=
  retained keep a b A d m / retained keep a b B d 0

/-- At positive scales the shifted unequal-window quotient factors into the
shifted equal-window quotient and the unshifted unequal-window quotient. -/
theorem unequal_factor (keep : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (A B : ℕ) (d m : ℤ) :
    unequalRatio keep a b A B d m =
      (retained keep a b A d m / retained keep a b A d 0) *
        unequalRatio keep a b A B d 0 := by
  unfold unequalRatio
  field_simp [(denominator_pos keep ha hb A d).ne', (denominator_pos keep ha hb B d).ne']

/-- Let a,b > 0, a+b → ∞ and |d|/(a+b) → 0. If max(A,a) escapes every
finite bound, the shifted and unshifted quotients have the same finite limits
for any denominator radius B and fixed shift. -/
theorem unequal_tendsto_iff_center (keep : Bool) {a b : ℕ → ℝ} {d : ℕ → ℤ}
    {A B : ℕ → ℕ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0))
    (he : ∀ K : ℕ, ∀ᶠ n in atTop, K < A n ∨ (K : ℝ) < a n) (m : ℤ) (L : ℝ) :
    Tendsto (fun n => unequalRatio keep (a n) (b n) (A n) (B n) (d n) m) atTop (𝓝 L) ↔
      Tendsto (fun n => unequalRatio keep (a n) (b n) (A n) (B n) (d n) 0) atTop (𝓝 L) := by
  have hs := retained_escape keep ha hb ht hd he m
  have hfac (n : ℕ) := unequal_factor keep (ha n) (hb n) (A n) (B n) (d n) m
  constructor
  · intro h
    have hne := hs.eventually_ne (by norm_num : (1 : ℝ) ≠ 0)
    have hdiv := h.div hs one_ne_zero
    rw [div_one] at hdiv
    apply hdiv.congr'
    filter_upwards [hne] with n hn
    dsimp only [Pi.div_apply]
    rw [hfac, mul_div_cancel_left₀ _ hn]
  · intro h
    simpa only [one_mul] using (hs.mul h).congr (fun n => (hfac n).symm)

def exteriorWeight (keep : Bool) (b : ℝ) (d k : ℤ) : ℝ :=
  if keep then besselI (d-k) (2*b) / besselI 0 (2*b) else 1

def exteriorSum (keep : Bool) (b : ℝ) (M : ℕ) (d : ℤ) : ℝ :=
  ∑ k ∈ sectorWindow M, exteriorWeight keep b d k

lemma exterior_pos (keep : Bool) {b : ℝ} (hb : 0 < b) (d k : ℤ) :
    0 < exteriorWeight keep b d k := by
  cases keep
  · exact zero_lt_one
  · exact div_pos (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity))

lemma exterior_sum_pos (keep : Bool) {b : ℝ} (hb : 0 < b) (M : ℕ) (d : ℤ) :
    0 < exteriorSum keep b M d :=
  Finset.sum_pos (fun k _ => exterior_pos keep hb d k) ⟨0, by simp [sectorWindow]⟩

lemma retained_as_sum (keep : Bool) (a b : ℝ) (M : ℕ) (d m : ℤ) :
    retained keep a b M d m =
      ∑ k ∈ sectorWindow M, prob a (k+m) * exteriorWeight keep b d k := by
  cases keep <;> simp [retained, flat, exteriorWeight]

/- Growing-window estimates. -/

/-- For a,b > 0, replacing the interior factor by its central value has
relative error at most (|m|+M)²/a, with either exterior weight. -/
theorem normalized_window_bound (keep : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (M : ℕ) (d m : ℤ) :
    |retained keep a b M d m / (prob a 0 * exteriorSum keep b M d) - 1| ≤
      (|(m : ℝ)| + M)^2 / a := by
  let w := exteriorWeight keep b d
  let W := exteriorSum keep b M d
  let E := (|(m : ℝ)| + M)^2 / a
  have hw : 0 < W := exterior_sum_pos keep hb M d
  have hp := prob_pos ha 0
  have hsumw : (∑ k ∈ sectorWindow M, w k / W) = 1 := by
    rw [← Finset.sum_div]
    exact div_self hw.ne'
  have hexpand : retained keep a b M d m / (prob a 0 * W) - 1 =
      ∑ k ∈ sectorWindow M, (prob a (k+m) / prob a 0 - 1) * (w k / W) := by
    conv_lhs => rw [retained_as_sum, Finset.sum_div, ← hsumw, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    change prob a (k+m) * w k / (prob a 0 * W) - w k / W = _
    ring
  change |_ / (_ * W) - 1| ≤ E
  rw [hexpand]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ sectorWindow M, E * (w k / W) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hkM : |k| ≤ (M : ℤ) := by simpa [sectorWindow, abs_le] using hk
      have h := T001_98.numerator_error_uniform m M (k := -k) (by rwa [abs_neg])
        (by positivity : 0 < 2*a)
      rw [sub_neg_eq_add, add_comm m k] at h
      rw [abs_mul, abs_of_nonneg (div_nonneg (exterior_pos keep hb d k).le hw.le)]
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (exterior_pos keep hb d k).le hw.le)
      unfold prob
      rw [div_div_div_cancel_right₀ (Real.exp_ne_zero _)]
      convert h using 1
      dsimp only [E]
      ring
    _ = E := by rw [← Finset.mul_sum, hsumw, mul_one]

/-- If a,b > 0, a → ∞ and M²/a → 0, dividing the shifted window sum by
its central interior probability and exterior weight sum gives a limit of one. -/
theorem narrow_window_normalized (keep : Bool) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (ht : Tendsto a atTop atTop)
    (hn : Tendsto (fun n => (M n : ℝ)^2 / a n) atTop (𝓝 0)) (m : ℤ) :
    Tendsto (fun n => retained keep (a n) (b n) (M n) (d n) m /
      (prob (a n) 0 * exteriorSum keep (b n) (M n) (d n))) atTop (𝓝 1) := by
  have h := (ht.const_div_atTop (2 * |(m : ℝ)|^2)).add (hn.const_mul 2)
  simp only [mul_zero, zero_add] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _) _ h
  intro n
  rw [Real.norm_eq_abs]
  apply (normalized_window_bound keep (ha n) (hb n) (M n) (d n) m).trans
  change _ ≤ 2 * |(m : ℝ)|^2 / a n + 2 * ((M n : ℝ)^2 / a n)
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (|(m : ℝ)| - (M n : ℝ))]) (ha n).le

/-- If a,b > 0, a → ∞ and both A²/a and B²/a tend to zero, the shifted
quotient is asymptotic to the ratio of the two exterior sums for each fixed m. -/
theorem narrow_unequal_relative (keep : Bool) {a b : ℕ → ℝ} {A B : ℕ → ℕ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (ht : Tendsto a atTop atTop)
    (hA : Tendsto (fun n => (A n : ℝ)^2 / a n) atTop (𝓝 0))
    (hB : Tendsto (fun n => (B n : ℝ)^2 / a n) atTop (𝓝 0)) (m : ℤ) :
    Tendsto (fun n => unequalRatio keep (a n) (b n) (A n) (B n) (d n) m /
      (exteriorSum keep (b n) (A n) (d n) / exteriorSum keep (b n) (B n) (d n))) atTop (𝓝 1) := by
  have h := (narrow_window_normalized (d := d) keep ha hb ht hA m).div
    (narrow_window_normalized (d := d) keep ha hb ht hB 0) one_ne_zero
  rw [div_one] at h
  apply h.congr
  intro n
  dsimp only [unequalRatio, Pi.div_apply]
  field_simp [(prob_pos (ha n) 0).ne', (exterior_sum_pos keep (hb n) (A n) (d n)).ne',
    (exterior_sum_pos keep (hb n) (B n) (d n)).ne', (denominator_pos keep (ha n) (hb n) (B n) (d n)).ne']


/-- For a,b > 0 and a → ∞, the quotient at fixed A,B and fixed shift is
asymptotic to the ratio of the exterior window masses, even when either mass
tends to zero. -/
theorem fixed_unequal_relative (keep : Bool) {a b : ℕ → ℝ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (ht : Tendsto a atTop atTop)
    (A B : ℕ) (m : ℤ) :
    Tendsto (fun n => unequalRatio keep (a n) (b n) A B (d n) m /
      (exteriorSum keep (b n) A (d n) / exteriorSum keep (b n) B (d n))) atTop (𝓝 1) :=
  narrow_unequal_relative (A := fun _ => A) (B := fun _ => B) keep ha hb ht
    (ht.const_div_atTop ((A : ℝ)^2)) (ht.const_div_atTop ((B : ℝ)^2)) m

/-- The extra central mass between two symmetric windows, normalized by the
mass at the denominator radius. -/
def shellFraction (keep : Bool) (a b : ℝ) (A B : ℕ) (d : ℤ) : ℝ :=
  (∑ k ∈ sectorWindow (max A B) \ sectorWindow (min A B),
    prob a k * exteriorWeight keep b d k) / retained keep a b B d 0

lemma sector_subset {A B : ℕ} (h : A ≤ B) : sectorWindow A ⊆ sectorWindow B := by
  intro k hk
  simp only [sectorWindow, Finset.mem_Icc] at hk ⊢
  omega

lemma difference_of_windows {A B : ℕ} (h : A ≤ B) (f : ℤ → ℝ) :
    (∑ k ∈ sectorWindow B, f k) - (∑ k ∈ sectorWindow A, f k) =
      ∑ k ∈ sectorWindow B \ sectorWindow A, f k := by
  have he := Finset.sum_sdiff (f := f) (sector_subset h)
  linarith

theorem shellFraction_eq_error (keep : Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (A B : ℕ) (d : ℤ) :
    shellFraction keep a b A B d = |unequalRatio keep a b A B d 0 - 1| := by
  let f (k : ℤ) := prob a k * exteriorWeight keep b d k
  have hsum (M : ℕ) : retained keep a b M d 0 = ∑ k ∈ sectorWindow M, f k := by
    simpa only [add_zero, f] using retained_as_sum keep a b M d 0
  have hpos (S : Finset ℤ) : 0 ≤ ∑ k ∈ S, f k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (prob_pos ha k).le (exterior_pos keep hb d k).le
  have hden := denominator_pos keep ha hb B d
  rw [unequalRatio, div_sub_one hden.ne', abs_div, abs_of_pos hden]
  unfold shellFraction
  congr 1
  rw [hsum A, hsum B]
  rcases le_total A B with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, difference_of_windows h,
      abs_of_nonneg (hpos _)]
  · rw [max_eq_left h, min_eq_right h, difference_of_windows h, abs_of_nonneg (hpos _)]

/-- Suppose a,b > 0, a+b → ∞, |d|/(a+b) → 0 and max(A,a) escapes every
finite bound. For each fixed shift the quotient tends to one precisely when
the extra unshifted mass between A and B, relative to the denominator mass,
tends to zero. -/
theorem unequal_tendsto_one_iff_shell (keep : Bool) {a b : ℕ → ℝ} {d : ℕ → ℤ}
    {A B : ℕ → ℕ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0))
    (he : ∀ K : ℕ, ∀ᶠ n in atTop, K < A n ∨ (K : ℝ) < a n) (m : ℤ) :
    Tendsto (fun n => unequalRatio keep (a n) (b n) (A n) (B n) (d n) m) atTop (𝓝 1) ↔
      Tendsto (fun n => shellFraction keep (a n) (b n) (A n) (B n) (d n)) atTop (𝓝 0) := by
  rw [unequal_tendsto_iff_center keep ha hb ht hd he m, tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs, shellFraction_eq_error keep (ha _) (hb _)]

lemma flat_exterior_sum (b : ℝ) (M : ℕ) (d : ℤ) :
    exteriorSum false b M d = 2 * (M : ℝ) + 1 := by
  have hc : (sectorWindow M).card = 2*M+1 := by
    rw [sectorWindow, Int.card_Icc]
    omega
  simp [exteriorSum, exteriorWeight, hc]

/-- At fixed cutoff and diverging positive interior scale, the flattened
quotient tends to the ratio of the two integer window lengths. -/
theorem unequal_flat_fixed (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop)
    (A B : ℕ) (m : ℤ) :
    Tendsto (fun n => flat (a n) A m / flat (a n) B 0) atTop
      (𝓝 ((2*(A:ℝ)+1)/(2*(B:ℝ)+1))) := by
  have h := fixed_unequal_relative (b := fun _ => 1) (d := fun _ => 0)
    false ha (fun _ => zero_lt_one) ht A B m
  let c : ℝ := (2*(A:ℝ)+1)/(2*(B:ℝ)+1)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  simp only [flat_exterior_sum, unequalRatio, retained, Bool.false_eq_true, ite_false] at h
  change Tendsto (fun n => (flat (a n) A m / flat (a n) B 0) / c) atTop (𝓝 1) at h
  have hlim := h.mul_const c
  simpa only [one_mul, div_mul_cancel₀ _ hc] using hlim

/-- For a,b > 0 and a → ∞, if the exterior masses at fixed radii have a
finite ratio limit, the unequal quotient has that limit at every fixed shift. -/
theorem fixed_unequal_of_exterior_limit (keep : Bool) {a b : ℕ → ℝ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (ht : Tendsto a atTop atTop)
    (A B : ℕ) (m : ℤ) {L : ℝ}
    (hL : Tendsto (fun n => exteriorSum keep (b n) A (d n) /
      exteriorSum keep (b n) B (d n)) atTop (𝓝 L)) :
    Tendsto (fun n => unequalRatio keep (a n) (b n) A B (d n) m) atTop (𝓝 L) := by
  have h := (fixed_unequal_relative (d := d) keep ha hb ht A B m).mul hL
  rw [one_mul] at h
  refine h.congr fun n => div_mul_cancel₀ _ ?_
  exact div_ne_zero (exterior_sum_pos keep (hb n) A _).ne' (exterior_sum_pos keep (hb n) B _).ne'

/-! ## A single fixed shift -/

open T001_119 T001_135

/-- For positive interior scale and a fixed symmetric window, the mass decreases strictly
as the nonnegative integer shift increases. -/
theorem flat_strictAnti_nat {a : ℝ} (ha : 0 < a) (M : ℕ) :
    StrictAnti (fun j : ℕ => flat a M (j : ℤ)) := by
  apply strictAnti_nat_of_succ_lt
  intro j
  let l : ℤ := -(M : ℤ) + (j : ℤ)
  let r : ℤ := (M : ℤ) + 1 + (j : ℤ)
  have hlr : l.natAbs < r.natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs,
      abs_of_nonneg (show 0 ≤ r by dsimp [r]; omega), abs_lt]
    dsimp [l,r]
    constructor <;> omega
  have hp : prob a r < prob a l := by
    unfold prob
    apply div_lt_div_of_pos_right _ (Real.exp_pos _)
    rw [← SmallVolumeConverse.besselI_natAbs r, ← SmallVolumeConverse.besselI_natAbs l]
    exact T001_81.besselI_strictAnti_nat (by positivity) hlr
  have hs := flat_step_sum (fun k => prob a (k+(j : ℤ))) M
  have hpos : 0 < (∑ k ∈ sectorWindow M, prob a (k+(j : ℤ))) -
      (∑ k ∈ sectorWindow M, prob a ((k+1)+(j : ℤ))) := hs.trans_gt (sub_pos.mpr hp)
  simpa only [flat, Nat.cast_succ, add_assoc, add_comm, add_left_comm] using sub_pos.mp hpos

/-- At positive scale any nonzero shift has strictly less window mass than
the central shift. -/
theorem flat_nonzero_lt {a : ℝ} (ha : 0 < a) (M : ℕ) {m : ℤ} (hm : m ≠ 0) :
    flat a M m < flat a M 0 := by
  have h := flat_strictAnti_nat ha M (Int.natAbs_pos.mpr hm)
  change flat a M (m.natAbs : ℤ) < flat a M 0 at h
  rw [Int.natCast_natAbs] at h
  rcases le_total 0 m with hp | hn
  · simpa only [abs_of_nonneg hp] using h
  · simpa only [abs_of_nonpos hn, flat_reflection] using h

/-- At finite nonnegative scale the quotient for a fixed nonzero shift equals
one precisely at zero scale when the window contains the shift. -/
theorem flat_nonzero_ratio_eq_one_iff {A : ℝ} (hA : 0 ≤ A) (L : ℕ) {m : ℤ} (hm : m ≠ 0) :
    flat A L m / flat A L 0 = 1 ↔ A = 0 ∧ m.natAbs ≤ L := by
  rcases hA.eq_or_lt with h | h
  · subst A
    by_cases hL : m.natAbs ≤ L <;> simp [flat_zero_scale, hL]
  · have hlt := (div_lt_one (flat_nonneg_scale_den h.le L)).mpr (flat_nonzero_lt h L hm)
    simp [hlt.ne, h.ne']

/-- For positive scales with diverging sum and sublinear exterior index, either
prescription gives a unit quotient for a fixed nonzero shift in the limit
exactly when every finite subsequential scale at constant cutoff is zero and
that cutoff contains the shift. -/
theorem fixed_shift_iff (keep : Bool) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0))
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun n => retained keep (a n) (b n) (M n) (d n) m /
      retained keep (a n) (b n) (M n) (d n) 0) atTop (𝓝 1) ↔
    ∀ (L : ℕ) (A : ℝ) (φ : ℕ → ℕ), StrictMono φ → (∀ n, M (φ n) = L) →
      Tendsto (a ∘ φ) atTop (𝓝 A) → A = 0 ∧ m.natAbs ≤ L := by
  let u := fun n => retained keep (a n) (b n) (M n) (d n) m /
    retained keep (a n) (b n) (M n) (d n) 0
  have hcrit := window_cluster_iff (M := M) (u := u) (y := 1)
    (F := fun A L => flat A L m / flat A L 0) (fun n => (ha n).le)
    (fun φ hφ he => retained_escape (M := M ∘ φ) (d := d ∘ φ) keep
      (fun n => ha (φ n)) (fun n => hb (φ n))
      (ht.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop) he m)
    (fun L A φ hφ hL hA => (retained_finite_scale (d := d ∘ φ) keep
      (fun n => ha (φ n)) (fun n => hb (φ n)) hA
      (ht.comp hφ.tendsto_atTop) (hd.comp hφ.tendsto_atTop) L m).congr
        fun n => by simp [u,hL])
  change Tendsto u atTop (𝓝 1) ↔ _
  rw [hcrit]
  constructor <;> intro H L A φ hφ hL hA
  · have hge : 0 ≤ A := le_of_tendsto_of_tendsto tendsto_const_nhds hA
      (.of_forall fun n => (ha (φ n)).le)
    exact (flat_nonzero_ratio_eq_one_iff hge L hm).mp (H L A φ hφ hL hA)
  · obtain ⟨rfl, hin⟩ := H L A φ hφ hL hA
    simp [flat_zero_scale, hin]

/-! ## The omitted convolution mass -/

open T001_135 T001_119 T001_93

/-- Weight in the finite window, normalized by the full unshifted convolution. -/
def windowMass (a b : ℝ) (M : ℕ) (d m : ℤ) : ℝ :=
  ∑ k ∈ sectorWindow M, weight a b d m k

/-- Second-moment upper bound on the omitted weight at shift m. -/
def momentTail (a b : ℝ) (M : ℕ) (d m : ℤ) : ℝ :=
  (2 * moment a b d m + 2 * (m : ℝ)^2 * mass a b d m) / ((M : ℝ) + 1)^2

lemma mass_zero_shift {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℤ) :
    mass a b d 0 = 1 := by
  simp [mass, (besselI_pos_int d (by positivity : 0 < 2*(a+b))).ne']

lemma weight_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d m k : ℤ) :
    0 < weight a b d m k :=
  div_pos (mul_pos (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity)))
    (besselI_pos_int _ (by positivity))

lemma central_weight_le_window {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) (d : ℤ) :
    weight a b d 0 0 ≤ windowMass a b M d 0 :=
  Finset.single_le_sum (fun k _ => weight_nonneg ha hb d 0 k)
    (show (0 : ℤ) ∈ sectorWindow M by simp [sectorWindow])

lemma windowMass_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) (d : ℤ) :
    0 < windowMass a b M d 0 :=
  (weight_pos ha hb d 0 0).trans_le (central_weight_le_window ha hb M d)

lemma retained_div_windowMass {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (L M : ℕ) (d m : ℤ) :
    retained true a b L d m / retained true a b M d 0 =
      windowMass a b L d m / windowMass a b M d 0 := by
  let F := besselI d (2*(a+b)) / (Real.exp (2*a)*besselI 0 (2*b))
  have htotal := besselI_pos_int d (show 0 < 2*(a+b) by positivity)
  have hb₀ := besselI_pos_int 0 (show 0 < 2*b by positivity)
  have hf : 0 < F := div_pos htotal (mul_pos (Real.exp_pos _) hb₀)
  have eqn (N : ℕ) (j : ℤ) :
      retained true a b N d j = windowMass a b N d j * F := by
    simp only [retained, ite_true, windowMass, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [weight, prob, F]
    field_simp [htotal.ne', hb₀.ne']
  rw [eqn, eqn, mul_div_mul_right _ _ hf.ne']

lemma windowMass_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) (d m : ℤ) :
    mass a b d m - momentTail a b M d m ≤ windowMass a b M d m ∧
      windowMass a b M d m ≤ mass a b d m :=
  weight_window ha hb M d m

/-- For positive scales the error at independent radii is bounded by the shifted numerator
tail bound plus the unshifted denominator tail bound times the full shifted mass, all
divided by the unshifted denominator window mass. -/
theorem retained_moment_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (L M : ℕ) (d m : ℤ) :
    |retained true a b L d m / retained true a b M d 0 - mass a b d m| ≤
      (momentTail a b L d m + mass a b d m * momentTail a b M d 0) /
        windowMass a b M d 0 := by
  rw [retained_div_windowMass ha hb]
  have hw := windowMass_bounds ha hb L d m
  have hz := windowMass_bounds ha hb M d 0
  rw [mass_zero_shift ha hb] at hz
  have hM := windowMass_pos ha hb M d
  have hmass : 0 ≤ mass a b d m :=
    (div_pos (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity))).le
  have hE : 0 ≤ momentTail a b L d m := by linarith [hw.1, hw.2]
  have hZ : 0 ≤ momentTail a b M d 0 := by linarith [hz.1, hz.2]
  rw [show windowMass a b L d m / windowMass a b M d 0 - mass a b d m =
      (windowMass a b L d m - mass a b d m * windowMass a b M d 0) /
        windowMass a b M d 0 by field_simp, abs_div, abs_of_pos hM]
  apply div_le_div_of_nonneg_right _ hM.le
  apply abs_le.mpr
  constructor
  · nlinarith only [hw.1, mul_le_mul_of_nonneg_left hz.2 hmass, mul_nonneg hmass hZ]
  · nlinarith only [hw.2, mul_le_mul_of_nonneg_left hz.1 hmass, hE]

/-- For a,b > 0 the central summand gives a strictly positive explicit
denominator in the retained error estimate at every finite cutoff. -/
theorem retained_central_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (L M : ℕ) (d m : ℤ) :
    |retained true a b L d m / retained true a b M d 0 - mass a b d m| ≤
      (momentTail a b L d m + mass a b d m * momentTail a b M d 0) / weight a b d 0 0 := by
  have h := retained_moment_bound ha hb L M d m
  have hn := (le_div_iff₀ (windowMass_pos ha hb M d)).mp ((abs_nonneg _).trans h)
  rw [zero_mul] at hn
  exact h.trans (div_le_div_of_nonneg_left hn (weight_pos ha hb d 0 0)
    (central_weight_le_window ha hb M d))

/-- The finite-family complex error at unit phase is bounded at every cutoff,
with arbitrary exterior index and positive interior and exterior scales. -/
theorem retained_family_bound {ι : Type*} (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ)
    {c : ℂ} (hc : ‖c‖ = 1) (d : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) :
    ‖approxRatio true s B m c d a b M - localRatio s B m c d a b‖ ≤
      ∑ r ∈ s, ‖B r‖ *
        ((momentTail a b M d (m r) + mass a b d (m r) * momentTail a b M d 0) /
          weight a b d 0 0) := by
  rw [localRatio_eq_neumann, approxRatio, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [← mul_sub, norm_mul, norm_mul, norm_zpow, hc, one_zpow, mul_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (retained_central_bound ha hb M M d (m r)) (norm_nonneg _)

/-- For a,b > 0, suppose both tail bounds and the denominator tail bound
multiplied by the full shifted mass tend to zero. Then the difference of the
retained and full coefficients tends to zero. -/
theorem retained_error_of_tails {a b : ℕ → ℝ} {d : ℕ → ℤ} {L M : ℕ → ℕ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (m : ℤ)
    (hL : Tendsto (fun n => momentTail (a n) (b n) (L n) (d n) m) atTop (𝓝 0))
    (hM : Tendsto (fun n => momentTail (a n) (b n) (M n) (d n) 0) atTop (𝓝 0))
    (hHM : Tendsto (fun n => mass (a n) (b n) (d n) m *
      momentTail (a n) (b n) (M n) (d n) 0) atTop (𝓝 0)) :
    Tendsto (fun n => retained true (a n) (b n) (L n) (d n) m /
      retained true (a n) (b n) (M n) (d n) 0 - mass (a n) (b n) (d n) m) atTop (𝓝 0) := by
  have hz (n : ℕ) := windowMass_bounds (ha n) (hb n) (M n) (d n) 0
  simp only [mass_zero_shift (ha _) (hb _)] at hz
  have hW : Tendsto (fun n => windowMass (a n) (b n) (M n) (d n) 0) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using hM.const_sub 1) tendsto_const_nhds
      (fun n => (hz n).1) (fun n => (hz n).2)
  have h := (hL.add hHM).div hW one_ne_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => (Real.norm_eq_abs _).le.trans (retained_moment_bound (ha n) (hb n) _ _ _ _))
  simpa only [Pi.div_def, zero_add, zero_div] using h

/-- Convergent full masses at fixed shifts control the moment tail if
the cutoff diverges and the interior scale divided by its radius tends to zero. -/
lemma momentTail_tendsto_zero {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    {H : ℤ → ℝ}
    (hH : ∀ j, Tendsto (fun n => mass (a n) (b n) (d n) j) atTop (𝓝 (H j)))
    (hM : Tendsto M atTop atTop)
    (haM : Tendsto (fun n => a n / ((M n : ℝ) + 1)) atTop (𝓝 0)) (m : ℤ) :
    Tendsto (fun n => momentTail (a n) (b n) (M n) (d n) m) atTop (𝓝 0) := by
  let R (n : ℕ) : ℝ := (M n : ℝ) + 1
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hM)
  have hi := hR.const_div_atTop (1 : ℝ)
  let A (n : ℕ) := a n / R n
  have hA : Tendsto A atTop (𝓝 0) := haM
  have hf := ((hA.mul hi).mul ((hH (m-1)).add (hH (m+1)))).add
    (((hA.pow 2).mul (((hH (m-2)).sub ((hH m).const_mul 2)).add (hH (m+2)))))
  have h := (hf.const_mul 2).add ((((hi.pow 2).mul (hH m))).const_mul (2 * (m : ℝ)^2))
  simp only [zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h
  apply h.congr
  intro n
  dsimp only [A, R, momentTail, moment]
  field_simp [(show 0 < (M n : ℝ) + 1 by positivity).ne']

/-- Let a,b > 0 and suppose the full mass at every fixed shift converges
to a finite value. Growing numerator and denominator radii both satisfying
a/(radius+1) → 0 recover the full shifted mass limit. -/
theorem retained_wide_mass_limit {a b : ℕ → ℝ} {L M : ℕ → ℕ} {d : ℕ → ℤ}
    {H : ℤ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hH : ∀ j, Tendsto (fun n => mass (a n) (b n) (d n) j) atTop (𝓝 (H j)))
    (hL : Tendsto L atTop atTop) (hM : Tendsto M atTop atTop)
    (haL : Tendsto (fun n => a n / ((L n : ℝ) + 1)) atTop (𝓝 0))
    (haM : Tendsto (fun n => a n / ((M n : ℝ) + 1)) atTop (𝓝 0)) (m : ℤ) :
    Tendsto (fun n => retained true (a n) (b n) (L n) (d n) m /
      retained true (a n) (b n) (M n) (d n) 0) atTop (𝓝 (H m)) := by
  have h₀ := momentTail_tendsto_zero hH hM haM 0
  have he := retained_error_of_tails ha hb m (momentTail_tendsto_zero hH hL haL m) h₀
    (by simpa only [mul_zero] using (hH m).mul h₀)
  simpa only [sub_add_cancel, zero_add] using he.add (hH m)

/-! ## Nonzero charge density -/

open T001_69 T001_93 T001_119

lemma rho_continuous : Continuous rho := by
  unfold rho
  exact continuous_id.div (continuous_const.add
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2))))
    (fun z => (one_add_sqrt_pos z).ne')

/-- For positive x and eventually positive integer order d, if both 2x/d and 2x/(d+1) tend
to y, the ratio of adjacent Bessel coefficients tends to ρ(y). -/
lemma adjacent_limit {x : ℕ → ℝ} {d : ℕ → ℤ} {y : ℝ} (hx : ∀ n, 0 < x n)
    (hd : ∀ᶠ n in atTop, 0 < d n)
    (h₀ : Tendsto (fun n => 2 * x n / (d n : ℝ)) atTop (𝓝 y))
    (h₁ : Tendsto (fun n => 2 * x n / ((d n : ℝ) + 1)) atTop (𝓝 y)) :
    Tendsto (fun n => besselI (d n + 1) (2 * x n) / besselI (d n) (2 * x n))
      atTop (𝓝 (rho y)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((rho_continuous.tendsto y).comp h₁) ((rho_continuous.tendsto y).comp h₀) ?_ ?_
  all_goals
    filter_upwards [hd] with n hn
    obtain ⟨k, hk⟩ : ∃ k : ℕ, d n = (k : ℤ) := ⟨(d n).toNat, by omega⟩
    rw [hk] at hn ⊢
    have H : 0 < 2 * x n := by linarith [hx n]
    first
    | simpa [Function.comp_def, besselRatio, hk] using (rho_lt_besselRatio k H).le
    | simpa [Function.comp_def, besselRatio, hk] using
        (besselRatio_lt_rho (M := k) (by omega) H).le

lemma telescope_adjacent {x : ℕ → ℝ} {d : ℕ → ℤ} {q : ℝ} (hx : ∀ n, 0 < x n)
    (h : ∀ j : ℤ, Tendsto (fun n => besselI (d n + j + 1) (2 * x n) /
      besselI (d n + j) (2 * x n)) atTop (𝓝 q)) (j : ℤ) (m : ℕ) :
    Tendsto (fun n => besselI (d n + j + (m : ℤ)) (2 * x n) /
      besselI (d n + j) (2 * x n)) atTop (𝓝 (q ^ m)) := by
  induction m with
  | zero =>
    simp [div_self, fun n k => (besselI_pos_int k (mul_pos (by norm_num : (0:ℝ) < 2) (hx n))).ne']
  | succ m ih =>
    rw [pow_succ]
    refine (ih.mul (h (j + (m : ℤ)))).congr fun n => ?_
    dsimp
    rw [← add_assoc (d n) j (m : ℤ)]
    field_simp [(besselI_pos_int (d n + j + (m : ℤ)) (by linarith [hx n] : 0 < 2 * x n)).ne']
    simp only [add_assoc]

lemma density_shifted {x : ℕ → ℝ} {d : ℕ → ℤ} {γ : ℝ}
    (hxt : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / x n) atTop (𝓝 γ)) (j : ℤ) :
    Tendsto (fun n => ((d n + j : ℤ) : ℝ) / x n) atTop (𝓝 γ) := by
  simpa only [Int.cast_add, add_div, add_zero] using hd.add (hxt.const_div_atTop (j : ℝ))

lemma infinite_density_shifted {x : ℕ → ℝ} {d : ℕ → ℤ}
    (hxt : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / x n) atTop atTop) (j : ℤ) :
    Tendsto (fun n => ((d n + j : ℤ) : ℝ) / x n) atTop atTop := by
  simpa only [Int.cast_add, add_div] using hd.atTop_add (hxt.const_div_atTop (j : ℝ))

lemma adjacent_from_shifted {x : ℕ → ℝ} {d : ℕ → ℤ} {y : ℝ} (hx : ∀ n, 0 < x n)
    (hp : ∀ j : ℤ, ∀ᶠ n in atTop, 0 < ((d n + j : ℤ) : ℝ) / x n)
    (hy : ∀ j : ℤ, Tendsto (fun n => 2 / (((d n + j : ℤ) : ℝ) / x n)) atTop (𝓝 y))
    (j : ℤ) : Tendsto (fun n => besselI (d n + j + 1) (2 * x n) /
      besselI (d n + j) (2 * x n)) atTop (𝓝 (rho y)) := by
  apply adjacent_limit hx
  · filter_upwards [hp j] with n hn
    exact_mod_cast (div_pos_iff_of_pos_right (hx n)).mp hn
  · simpa only [div_div_eq_mul_div] using hy j
  · simpa only [div_div_eq_mul_div, Int.cast_add, Int.cast_one, add_assoc] using hy (j+1)

/-- For x > 0 with x → ∞ and d/x → γ > 0 finite, the full coefficient at
each fixed signed shift m tends to ρ(2/γ)^m. -/
theorem exact_shift_finite_density {x : ℕ → ℝ} {d : ℕ → ℤ} {γ : ℝ}
    (hx : ∀ n, 0 < x n) (hxt : Tendsto x atTop atTop) (hγ : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ) / x n) atTop (𝓝 γ)) (m : ℤ) :
    Tendsto (fun n => besselI (d n + m) (2 * x n) / besselI (d n) (2 * x n))
      atTop (𝓝 ((rho (2 / γ)) ^ m)) := by
  have H := adjacent_from_shifted hx
    (fun j => (density_shifted hxt hd j).eventually (lt_mem_nhds hγ))
    (fun j => (tendsto_const_nhds (x := (2:ℝ))).div (density_shifted hxt hd j) hγ.ne')
  cases m with
  | ofNat m => simpa using telescope_adjacent hx H 0 m
  | negSucc m =>
    have h := (telescope_adjacent hx H (-((m+1 : ℕ) : ℤ)) (m+1)).inv₀
      (pow_ne_zero _ (rho_pos (div_pos (by norm_num) hγ)).ne')
    rw [zpow_negSucc]
    simpa [Int.negSucc_eq, inv_div, add_assoc] using h

lemma infinite_density_adjacent {x : ℕ → ℝ} {d : ℕ → ℤ}
    (hx : ∀ n, 0 < x n) (hxt : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / x n) atTop atTop) (j : ℤ) :
    Tendsto (fun n => besselI (d n + j + 1) (2 * x n) / besselI (d n + j) (2 * x n))
      atTop (𝓝 0) := by
  simpa [rho] using adjacent_from_shifted hx
    (fun k => (infinite_density_shifted hxt hd k).eventually_gt_atTop 0)
    (fun k => (infinite_density_shifted hxt hd k).const_div_atTop (2:ℝ)) j

/-- For x > 0 with x → ∞ and d/x → +∞, the full coefficient at each fixed
positive shift tends to zero. -/
theorem exact_shift_infinite_density_pos {x : ℕ → ℝ} {d : ℕ → ℤ}
    (hx : ∀ n, 0 < x n) (hxt : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / x n) atTop atTop) (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n => besselI (d n + (m : ℤ)) (2 * x n) / besselI (d n) (2 * x n))
      atTop (𝓝 0) := by
  simpa [zero_pow hm.ne'] using telescope_adjacent hx (infinite_density_adjacent hx hxt hd) 0 m

/-- For x > 0 with x → ∞ and d/x → +∞, the full coefficient at each fixed
negative shift tends to +∞. -/
theorem exact_shift_infinite_density_neg {x : ℕ → ℝ} {d : ℕ → ℤ}
    (hx : ∀ n, 0 < x n) (hxt : Tendsto x atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / x n) atTop atTop) (m : ℕ) (hm : 0 < m) :
    Tendsto (fun n => besselI (d n - (m : ℤ)) (2 * x n) / besselI (d n) (2 * x n))
      atTop atTop := by
  have H : Tendsto (fun n => besselI (d n) (2 * x n) / besselI (d n - (m : ℤ)) (2 * x n))
      atTop (𝓝 0) := by
    simpa [sub_eq_add_neg, add_assoc, zero_pow hm.ne'] using
      telescope_adjacent hx (infinite_density_adjacent hx hxt hd) (-(m : ℤ)) m
  have H' := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨H,
    Eventually.of_forall (fun n => div_pos (besselI_pos_int _ (by linarith [hx n]))
      (besselI_pos_int _ (by linarith [hx n])))⟩)
  simpa [Function.comp_def, inv_div] using H'

/-- For a,b > 0 with a+b → ∞, M → ∞ and d/(a+b) → γ > 0 finite,
the flat finite-family error has the displayed limit, allowing cancellations. -/
theorem flat_error_finite_density {ι : Type*} (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ)
    (c : ℂ) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ} {γ : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hM : Tendsto M atTop atTop)
    (ht : Tendsto (fun n => a n + b n) atTop atTop) (hγ : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ) / (a n + b n)) atTop (𝓝 γ)) :
    Tendsto (fun n => approxRatio false s B m c (d n) (a n) (b n) (M n) -
      localRatio s B m c (d n) (a n) (b n)) atTop
      (𝓝 (∑ r ∈ s, B r * c ^ m r * (1 - ((rho (2 / γ)) ^ m r : ℝ)))) := by
  simp only [approxRatio, retained, Bool.false_eq_true, ite_false, localRatio_eq_neumann,
    ← Finset.sum_sub_distrib, mul_sub, mul_one]
  refine tendsto_finsetSum _ fun r _ => ?_
  have h₁ := ((Complex.continuous_ofReal.tendsto _).comp
    (T001_135.flat_ratio_growing_window ha hM (m r))).const_mul (B r * c ^ m r)
  have h₂ := ((Complex.continuous_ofReal.tendsto _).comp
    (exact_shift_finite_density (fun n => add_pos (ha n) (hb n)) ht hγ hd (m r))).const_mul
      (B r * c ^ m r)
  simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using h₁.sub h₂

/-- For a=1, b=n+1, M=n and d=(n+1)²+n, the flat error tends to one
for a single fixed positive shift of unit coefficient and phase one. -/
theorem quadratic_flat_error (m : ℕ) (hm : 0 < m) :
    let b := fun n : ℕ => (n : ℝ) + 1
    let d := fun n : ℕ => ((n : ℤ) + 1)^2 + n
    Tendsto (fun n => approxRatio false ({()} : Finset Unit) (fun _ => 1)
      (fun _ => (m : ℤ)) 1 (d n) 1 (b n) n -
      localRatio ({()} : Finset Unit) (fun _ => 1) (fun _ => (m : ℤ)) 1 (d n) 1 (b n))
      atTop (𝓝 1) := by
  intro b d
  have ht : Tendsto (fun n => 1 + b n) atTop atTop := by
    simpa [b, add_comm, add_left_comm, add_assoc] using
      tendsto_atTop_add_const_right atTop (1+1 : ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n => (d n : ℝ) / (1 + b n)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    dsimp [d,b]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h₁ := (Complex.continuous_ofReal.tendsto _).comp
    (T001_135.flat_ratio_growing_window (a := fun _ => 1) (M := id) (fun _ => zero_lt_one)
      tendsto_id (m : ℤ))
  have h₂ := (Complex.continuous_ofReal.tendsto _).comp
    (exact_shift_infinite_density_pos (x := fun n => 1 + b n) (fun n => by dsimp [b]; positivity)
      ht hd m hm)
  simpa [approxRatio, retained, localRatio_eq_neumann, Function.comp_def] using h₁.sub h₂

open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel (sectorWindow)

lemma bessel_succ_upper {v : ℝ} (hv : 0 < v) {k : ℤ} (hk : 0 ≤ k) :
    besselI (k+1) (2*v) ≤ v / ((k:ℝ)+1) * besselI k (2*v) := by
  have hp : (0 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 0 < 2*v := by positivity
  have hr := besselI_recurrence_int (k+1) hx
  rw [add_sub_cancel_right] at hr
  push_cast at hr
  have hu := (besselI_pos_int (k+1+1) hx).le
  field_simp [hv.ne'] at hr
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hv.le hu]

/-- For positive scales, d ≥ M and a nonnegative shift j, reindexing one step bounds the
shifted numerator by b/(d−M+1) + a/(M+1) times the previous numerator. -/
theorem retained_positive_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (M : ℕ) {d : ℤ} (hd : (M : ℤ) ≤ d) (j : ℕ) :
    retained true a b M d ((j : ℤ)+1) ≤
      (b / ((d:ℝ)-M+1) + a / ((M:ℝ)+1)) * retained true a b M d j := by
  let W (k : ℤ) := prob a (k+j) * (besselI (d-k) (2*b) / besselI 0 (2*b))
  let V (k : ℤ) := prob a (k+j) * (besselI (d-k+1) (2*b) / besselI 0 (2*b))
  let u := b / ((d:ℝ)-M+1)
  let v := a / ((M:ℝ)+1)
  have hc : (M : ℝ) ≤ d := by exact_mod_cast hd
  have h₀ : 0 < besselI 0 (2*b) := besselI_pos_int _ (by positivity)
  have hW (k : ℤ) : 0 ≤ W k := mul_nonneg (prob_pos ha _).le
    (div_nonneg (besselI_pos_int _ (by positivity : 0 < 2*b)).le h₀.le)
  have hV (k : ℤ) : 0 ≤ V k := mul_nonneg (prob_pos ha _).le
    (div_nonneg (besselI_pos_int _ (by positivity : 0 < 2*b)).le h₀.le)
  have hsum : ∑ k ∈ sectorWindow M, V k ≤ u * ∑ k ∈ sectorWindow M, W k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkm := (Finset.mem_Icc.mp hk).2
    have hkr : (k : ℝ) ≤ M := by exact_mod_cast hkm
    have H := bessel_succ_upper hb (k := d-k) (by omega)
    have hcoef : b / (((d-k:ℤ):ℝ)+1) ≤ u := by
      unfold u
      rw [Int.cast_sub]
      exact div_le_div_of_nonneg_left hb.le (by linarith) (by linarith)
    have H' := H.trans (mul_le_mul_of_nonneg_right hcoef
      (besselI_pos_int (d-k) (by positivity : 0<2*b)).le)
    dsimp only [V,W]
    rw [mul_left_comm u, ← mul_div_assoc u]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H' h₀.le) (prob_pos ha _).le
  have hboundary : V ((M:ℤ)+1) ≤ v * W M := by
    have H := bessel_succ_upper ha (k := (M:ℤ)+j) (by positivity)
    have hc' : a / ((((M:ℤ)+j:ℤ):ℝ)+1) ≤ v := by
      dsimp [v]
      push_cast
      exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    have H' := H.trans (mul_le_mul_of_nonneg_right hc' (besselI_pos_int _ (by positivity : 0<2*a)).le)
    have Hp : prob a ((M:ℤ)+j+1) ≤ v * prob a ((M:ℤ)+j) := by
      unfold prob
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right H' (Real.exp_pos _).le
    dsimp only [V,W]
    rw [show (M:ℤ)+1+j = (M:ℤ)+j+1 by omega, show d-((M:ℤ)+1)+1 = d-M by omega,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right Hp
      (div_nonneg (besselI_pos_int _ (by positivity : 0<2*b)).le h₀.le)
  have hsingle : W (M:ℤ) ≤ ∑ k ∈ sectorWindow M, W k :=
    Finset.single_le_sum (fun k _ => hW k) (by simp [sectorWindow])
  have he := T001_135.flat_step_sum V M
  have heq : retained true a b M d ((j:ℤ)+1) = ∑ k ∈ sectorWindow M, V (k+1) := by
    simp only [retained, ite_true, V]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show k+1+(j:ℤ) = k+((j:ℤ)+1) by omega, show d-(k+1)+1 = d-k by omega]
  rw [heq]
  change _ ≤ (u+v) * ∑ k ∈ sectorWindow M, W k
  rw [add_mul]
  linarith [hV (-(M:ℤ)), mul_le_mul_of_nonneg_left hsingle (show 0 ≤ v by dsimp [v]; positivity)]

/-- For positive scales and d ≥ M, the retained quotient at a nonnegative shift is bounded
by the successive-step bound raised to that shift. -/
theorem retained_positive_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (M : ℕ) {d : ℤ} (hd : (M : ℤ) ≤ d) (m : ℕ) :
    retained true a b M d m / retained true a b M d 0 ≤
      (b / ((d:ℝ)-M+1) + a / ((M:ℝ)+1)) ^ m := by
  let c := b / ((d:ℝ)-M+1) + a / ((M:ℝ)+1)
  have hc : 0 ≤ c := by
    have H : (M:ℝ) ≤ d := by exact_mod_cast hd
    exact add_nonneg (div_nonneg hb.le (by linarith)) (div_nonneg ha.le (by positivity))
  rw [div_le_iff₀ (denominator_pos true ha hb M d)]
  change _ ≤ c ^ m * _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, pow_succ', mul_assoc]
    exact (retained_positive_step ha hb M hd m).trans (mul_le_mul_of_nonneg_left ih hc)

/-- For a=1, b=n+1, M=n and d=(n+1)²+n, the retained error tends to zero
for a single fixed positive shift of unit coefficient and phase one. -/
theorem quadratic_retained_error (m : ℕ) (hm : 0 < m) :
    let b := fun n : ℕ => (n : ℝ) + 1
    let d := fun n : ℕ => ((n : ℤ) + 1)^2 + n
    Tendsto (fun n => approxRatio true ({()} : Finset Unit) (fun _ => 1)
      (fun _ => (m : ℤ)) 1 (d n) 1 (b n) n -
      localRatio ({()} : Finset Unit) (fun _ => 1) (fun _ => (m : ℤ)) 1 (d n) 1 (b n))
      atTop (𝓝 0) := by
  intro b d
  have ht : Tendsto (fun n => 1 + b n) atTop atTop := by
    simpa [b, add_comm, add_left_comm, add_assoc] using
      tendsto_atTop_add_const_right atTop (1+1 : ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n => (d n : ℝ) / (1 + b n)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    dsimp [d,b]
    push_cast
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h₀ : Tendsto (fun n : ℕ => 2 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).const_div_atTop 2
  have h₁ : Tendsto (fun n => retained true 1 (b n) n (d n) m /
      retained true 1 (b n) n (d n) 0) atTop (𝓝 0) := by
    apply squeeze_zero _ _ (by simpa [zero_pow hm.ne'] using h₀.pow m)
    · intro n
      apply div_nonneg _ (denominator_pos true zero_lt_one (by dsimp [b]; positivity) n _).le
      unfold retained
      simp only [ite_true]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (prob_pos zero_lt_one _).le
        (div_nonneg (besselI_pos_int _ (by dsimp [b]; positivity)).le
          (besselI_pos_int _ (by dsimp [b]; positivity)).le)
    · intro n
      have hn : (n:ℤ) ≤ d n := by dsimp [d]; nlinarith [sq_nonneg ((n:ℤ)+1)]
      apply (retained_positive_power zero_lt_one (by dsimp [b]; positivity : 0 < b n) n hn m).trans
      apply pow_le_pow_left₀
      · have : (n:ℝ) ≤ d n := by exact_mod_cast hn
        exact add_nonneg (div_nonneg (by dsimp [b]; positivity) (by linarith))
          (div_nonneg (by norm_num) (by positivity))
      · dsimp [d,b]
        push_cast
        rw [show ((n:ℝ)+1)^2+n-n+1 = ((n:ℝ)+1)^2+1 by ring]
        have h : 0 < (n:ℝ)+1 := by positivity
        have hle : ((n:ℝ)+1) / (((n:ℝ)+1)^2+1) ≤ 1 / ((n:ℝ)+1) := by
          rw [div_le_div_iff₀ (by positivity) h]
          nlinarith
        calc
          _ ≤ 1 / ((n:ℝ)+1) + 1 / ((n:ℝ)+1) := add_le_add hle le_rfl
          _ = 2 / ((n:ℝ)+1) := by ring
  have h₂ := exact_shift_infinite_density_pos (x := fun n => 1 + b n)
    (fun n => by dsimp [b]; positivity) ht hd m hm
  have h := ((Complex.continuous_ofReal.tendsto _).comp h₁).sub
    ((Complex.continuous_ofReal.tendsto _).comp h₂)
  simpa [approxRatio, localRatio_eq_neumann, Function.comp_def] using h

/-- The order recurrence identifies the difference of the two unit shifts with the
first moment of the retained sector weights, divided by the interior scale. -/
theorem retained_unit_difference {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) (M : ℕ) (d : ℤ) :
    (retained true a b M d (-1) - retained true a b M d 1) / retained true a b M d 0 =
      (∑ k ∈ sectorWindow M, ((k:ℝ)/a) *
        (prob a k * (besselI (d-k) (2*b) / besselI 0 (2*b)))) / retained true a b M d 0 := by
  congr 1
  simp only [retained, ite_true, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := besselI_recurrence_int k (x := 2*a) (by positivity)
  have he : besselI (k+ -1) (2*a) - besselI (k+1) (2*a) = ((k:ℝ)/a) * besselI k (2*a) := by
    simpa only [show k+ -1 = k-1 by omega, show 2*(k:ℝ)/(2*a) = (k:ℝ)/a by field_simp] using h
  unfold prob
  rw [← sub_mul, ← sub_div, he]
  ring

lemma retained_unit_difference_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) (d : ℤ) :
    retained true a b M d (-1) / retained true a b M d 0 -
      retained true a b M d 1 / retained true a b M d 0 ≤ (M:ℝ)/a := by
  rw [← sub_div, retained_unit_difference ha hb, div_le_iff₀ (denominator_pos true ha hb M d)]
  simp only [retained, ite_true, add_zero, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hk).2) ha.le) ?_
  exact mul_nonneg (prob_pos ha k).le (div_nonneg (besselI_pos_int _ (by positivity : 0<2*b)).le
    (besselI_pos_int _ (by positivity : 0<2*b)).le)

lemma exact_unit_difference {x : ℝ} (hx : 0 < x) (d : ℤ) :
    besselI (d+ -1) (2*x) / besselI d (2*x) -
    besselI (d+1) (2*x) / besselI d (2*x) = (d:ℝ)/x := by
  rw [← sub_div, show d+ -1 = d-1 by omega, besselI_recurrence_int d (by positivity),
    mul_div_cancel_right₀ _ (besselI_pos_int _ (by positivity)).ne']
  field_simp

/-- On the quadratic sequence with one unit coefficient and phase one, the real part of
the retained-minus-full error at shift −1 is at most −1/2 for n ≥ 7. -/
theorem quadratic_retained_negative_gap (n : ℕ) (hn : 7 ≤ n) :
    let b := (n : ℝ) + 1
    let d := ((n : ℤ) + 1)^2 + n
    (approxRatio true ({()} : Finset Unit) (fun _ => 1) (fun _ => (-1:ℤ)) 1 d 1 b n -
      localRatio ({()} : Finset Unit) (fun _ => 1) (fun _ => (-1:ℤ)) 1 d 1 b).re ≤ -(1/2) := by
  intro b d
  have hb : 0 < b := by dsimp [b]; positivity
  have hx : 0 < 1+b := by positivity
  have hd : (n:ℤ) ≤ d := by dsimp [d]; nlinarith [sq_nonneg ((n:ℤ)+1)]
  have he := exact_unit_difference hx d
  have hw := retained_unit_difference_le zero_lt_one hb n d
  have hu := retained_positive_power zero_lt_one hb n hd 1
  have hl := (div_pos (besselI_pos_int (d+1) (by positivity : 0 < 2*(1+b)))
    (besselI_pos_int d (by positivity : 0 < 2*(1+b)))).le
  have H : b / ((d:ℝ)-n+1) ≤ 1 / b := by
    dsimp [b,d]
    push_cast
    rw [div_le_div_iff₀ (by nlinarith [sq_nonneg ((n:ℝ)+1)]) (by positivity)]
    nlinarith
  have He : (d:ℝ)/(1+b) = (n:ℝ) + 1 - 1/(1+b) := by
    dsimp [d,b]
    push_cast
    field_simp
    ring
  have hnr : 7 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 1/b ≤ 1/8 := (div_le_div_iff₀ hb (by norm_num)).mpr (by dsimp [b]; linarith)
  have h₂ : 1/(1+b) ≤ 1/8 := (div_le_div_iff₀ hx (by norm_num)).mpr (by dsimp [b]; linarith)
  simp only [Nat.cast_one, pow_one] at hu
  rw [div_one] at hw
  change _ ≤ b / _ + 1 / b at hu
  simp [approxRatio, localRatio_eq_neumann, Complex.sub_re]
  linarith

/-- For positive weights on [−n,n], if each fixed distance from the right
endpoint has weight asymptotic to the endpoint's weight, the mean distance
from the endpoint tends to infinity. -/
theorem mean_deficit_of_terminal_layers (W : ℕ → ℤ → ℝ) (hW : ∀ n k, 0 < W n k)
    (hlayer : ∀ j : ℕ, Tendsto (fun n : ℕ => W n ((n:ℤ)-(j:ℤ)) / W n n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (∑ k ∈ sectorWindow n, ((n:ℝ)-(k:ℝ)) * W n k) /
      ∑ k ∈ sectorWindow n, W n k) atTop atTop := by
  let T (n L : ℕ) := (Finset.range L).image (fun j : ℕ => (n:ℤ)-(j:ℤ))
  let B (n L : ℕ) := ∑ k ∈ T n L, W n k
  have hB (L : ℕ) : Tendsto (fun n => B n L / W n n) atTop (𝓝 (L:ℝ)) := by
    have H := tendsto_finsetSum (Finset.range L) (fun j _ => hlayer j)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at H
    refine H.congr fun n => ?_
    dsimp [B,T]
    rw [Finset.sum_div, Finset.sum_image]
    intro i _ j _ h
    dsimp at h
    omega
  have hsub {L n : ℕ} (h : L ≤ n) : T n L ⊆ sectorWindow n := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  apply tendsto_atTop.2
  intro r
  obtain ⟨N,hN⟩ := exists_nat_gt (2*r)
  let L := N+1
  have hL : 0 < (L:ℝ) := by dsimp [L]; positivity
  have hdiff := (hB (4*L)).sub ((hB L).const_mul 2)
  have hlim : 0 < ((4*L:ℕ):ℝ) - 2*L := by push_cast; linarith
  filter_upwards [hdiff.eventually (lt_mem_nhds hlim), eventually_ge_atTop (4*L)] with n hn hnL
  change 0 < B n (4*L) / W n n - 2 * (B n L / W n n) at hn
  rw [← mul_div_assoc, ← sub_div, div_pos_iff_of_pos_right (hW n n)] at hn
  let D := ∑ k ∈ sectorWindow n, W n k
  have hD : 0 < D := Finset.sum_pos (fun k _ => hW n k)
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hbig : B n (4*L) ≤ D := Finset.sum_le_sum_of_subset_of_nonneg
    (hsub hnL) (fun k _ _ => (hW n k).le)
  have hsplit := Finset.sum_sdiff (f := W n) (hsub (show L ≤ n by omega))
  change (∑ k ∈ sectorWindow n \ T n L, W n k) + B n L = D at hsplit
  have hmoment : (L:ℝ) * (∑ k ∈ sectorWindow n \ T n L, W n k) ≤
      ∑ k ∈ sectorWindow n, ((n:ℝ)-(k:ℝ)) * W n k := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ k ∈ sectorWindow n \ T n L, ((n:ℝ)-(k:ℝ)) * W n k := by
        apply Finset.sum_le_sum
        intro k hk
        have hnk := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).2
        have hu : (L:ℤ) ≤ n-k := by
          by_contra ht
          apply (Finset.mem_sdiff.mp hk).2
          exact Finset.mem_image.mpr ⟨(n-k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        apply mul_le_mul_of_nonneg_right _ (hW n k).le
        exact_mod_cast hu
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun k hk _ =>
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (Finset.mem_Icc.mp hk).2)) (hW n k).le)
  have hhalf : D / 2 ≤ ∑ k ∈ sectorWindow n \ T n L, W n k := by linarith
  have hscale : r ≤ (L:ℝ)/2 := by dsimp [L]; push_cast; linarith
  apply (le_div_iff₀ hD).mpr
  calc
    _ ≤ ((L:ℝ)/2)*D := mul_le_mul_of_nonneg_right hscale hD.le
    _ = (L:ℝ)*(D/2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hhalf hL.le).trans hmoment

/-- On the quadratic sequence with one unit coefficient and phase one, the right-endpoint
layer limits imply that the real part of the error at shift −1 tends to −∞. -/
theorem quadratic_retained_negative_of_layers :
    let b := fun n : ℕ => (n:ℝ)+1
    let d := fun n : ℕ => ((n:ℤ)+1)^2+n
    let W := fun (n : ℕ) (k : ℤ) => prob 1 k *
      (besselI (d n-k) (2*b n) / besselI 0 (2*b n))
    (∀ j : ℕ, Tendsto (fun n : ℕ => W n ((n:ℤ)-(j:ℤ)) / W n n) atTop (𝓝 1)) →
    Tendsto (fun n : ℕ => (approxRatio true ({()} : Finset Unit) (fun _ => 1)
      (fun _ => (-1:ℤ)) 1 (d n) 1 (b n) n -
      localRatio ({()} : Finset Unit) (fun _ => 1) (fun _ => (-1:ℤ)) 1 (d n) 1 (b n)).re)
      atTop atBot := by
  intro b d W hlayer
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hx (n : ℕ) : 0 < 1+b n := by linarith [hb n]
  have hW (n : ℕ) (k : ℤ) : 0 < W n k := mul_pos (prob_pos zero_lt_one _)
    (div_pos (besselI_pos_int _ (by linarith [hb n] : 0 < 2*b n)) (besselI_pos_int _ (by linarith [hb n])))
  let D := fun n : ℕ => ∑ k ∈ sectorWindow n, W n k
  let Δ := fun n : ℕ => (∑ k ∈ sectorWindow n, ((n:ℝ)-(k:ℝ))*W n k) / D n
  have hΔ : Tendsto Δ atTop atTop := mean_deficit_of_terminal_layers W hW hlayer
  have heq (n : ℕ) : retained true 1 (b n) n (d n) 0 = D n := by
    simp [retained,D,W]
  have hD (n : ℕ) : 0 < D n := heq n ▸ denominator_pos true zero_lt_one (hb n) n _
  let AP (n : ℕ) (m : ℤ) := retained true 1 (b n) n (d n) m / D n
  let EX (n : ℕ) (m : ℤ) := besselI (d n + m) (2*(1+b n)) / besselI (d n) (2*(1+b n))
  have happ (n : ℕ) : AP n (-1) - AP n 1 = (n:ℝ) - Δ n := by
    have H := retained_unit_difference zero_lt_one (hb n) n (d n)
    rw [heq n, sub_div] at H
    simp only [div_one] at H
    change AP n (-1) - AP n 1 = (∑ k ∈ sectorWindow n, (k:ℝ) * W n k) / D n at H
    rw [H]
    have hn' : ∑ k ∈ sectorWindow n, (k:ℝ) * W n k =
        (n:ℝ)*D n - ∑ k ∈ sectorWindow n, ((n:ℝ)-(k:ℝ))*W n k := by
      unfold D
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hn', sub_div, mul_div_cancel_right₀ _ (hD n).ne']
  have hex (n : ℕ) : EX n (-1) - EX n 1 = (d n:ℝ)/(1+b n) := exact_unit_difference (hx n) _
  have hpos : Tendsto (fun n => AP n 1 - EX n 1) atTop (𝓝 0) := by
    have H := (Complex.continuous_re.tendsto 0).comp (quadratic_retained_error 1 (by decide))
    simpa [AP, EX, ← heq, approxRatio, localRatio_eq_neumann, Function.comp_def, b,d] using H
  have hmain : Tendsto (fun n => AP n (-1) - EX n (-1)) atTop atBot := by
    apply tendsto_atBot.2
    intro r
    filter_upwards [hΔ.eventually_ge_atTop (1-r), hpos.eventually (gt_mem_nhds zero_lt_one)] with n hn hp
    have hdn : (n:ℝ) ≤ (d n:ℝ)/(1+b n) := by
      rw [le_div_iff₀ (hx n)]
      dsimp [d,b]
      push_cast
      nlinarith
    linarith [happ n, hex n]
  simpa [AP, EX, ← heq, approxRatio, localRatio_eq_neumann, Function.comp_def] using hmain

/-- For an arbitrary signed shift s, the adjacent two retained numerators satisfy
the recurrence upper bound obtained by replacing k with its maximum M. -/
lemma retained_recurrence_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (M : ℕ) (d s : ℤ) :
    retained true a b M d (s-1) - retained true a b M d (s+1) ≤
      (((M:ℝ)+(s:ℝ))/a) * retained true a b M d s := by
  simp only [retained, ite_true, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h := besselI_recurrence_int (k+s) (x := 2*a) (by positivity)
  have he : besselI (k+(s-1)) (2*a) - besselI (k+(s+1)) (2*a) =
      (((k:ℝ)+(s:ℝ))/a) * besselI (k+s) (2*a) := by
    rw [show k+(s-1) = k+s-1 by omega, ← add_assoc, h]
    push_cast
    field_simp
  have Hcoef : ((k:ℝ)+(s:ℝ))/a ≤ ((M:ℝ)+(s:ℝ))/a :=
    div_le_div_of_nonneg_right (by gcongr; exact_mod_cast (Finset.mem_Icc.mp hk).2) ha.le
  unfold prob
  rw [← sub_mul, ← sub_div, he, mul_div_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_right Hcoef
  exact mul_nonneg (prob_pos ha _).le
    (div_nonneg (besselI_pos_int _ (by positivity : 0<2*b)).le (besselI_pos_int _ (by positivity)).le)

/-- On the quadratic sequence with one unit coefficient and phase one, if every fixed
right-endpoint layer ratio tends to one, the real part of the error tends to −∞ at
each fixed negative shift. -/
theorem quadratic_retained_all_negative_of_layers :
    let b := fun n : ℕ => (n:ℝ)+1
    let d := fun n : ℕ => ((n:ℤ)+1)^2+n
    let W := fun (n : ℕ) (k : ℤ) => prob 1 k *
      (besselI (d n-k) (2*b n) / besselI 0 (2*b n))
    (∀ j : ℕ, Tendsto (fun n : ℕ => W n ((n:ℤ)-(j:ℤ)) / W n n) atTop (𝓝 1)) →
    ∀ m : ℕ, 0 < m →
      Tendsto (fun n : ℕ => (approxRatio true ({()} : Finset Unit) (fun _ => 1)
        (fun _ => -(m:ℤ)) 1 (d n) 1 (b n) n -
        localRatio ({()} : Finset Unit) (fun _ => 1) (fun _ => -(m:ℤ)) 1 (d n) 1 (b n)).re)
        atTop atBot := by
  intro b d W hlayer
  have hb (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hx (n : ℕ) : 0 < 1+b n := by linarith [hb n]
  let AP (n : ℕ) (s : ℤ) := retained true 1 (b n) n (d n) s / retained true 1 (b n) n (d n) 0
  let EX (n : ℕ) (s : ℤ) := besselI (d n + s) (2*(1+b n)) / besselI (d n) (2*(1+b n))
  let err (n j : ℕ) := AP n (-(j:ℤ)) - EX n (-(j:ℤ))
  have h₀ (n : ℕ) : err n 0 = 0 := by
    simp [err,AP,EX,(denominator_pos true zero_lt_one (hb n) n (d n)).ne',
      (besselI_pos_int (d n) (by positivity : 0<2*(1+b n))).ne']
  have h₁ : Tendsto (fun n => err n 1) atTop atBot := by
    simpa [err, AP, EX, approxRatio, localRatio_eq_neumann, b,d] using
      quadratic_retained_negative_of_layers hlayer
  have hstep (n j : ℕ) : err n (j+2) ≤ err n j + ((n:ℝ)-((j:ℝ)+1)) * err n (j+1) := by
    let s : ℤ := -((j:ℤ)+1)
    have hminus : s-1 = -((j+2:ℕ):ℤ) := by dsimp [s]; omega
    have hplus : s+1 = -(j:ℤ) := by dsimp [s]; omega
    have hr : AP n (s-1) - AP n (s+1) ≤ ((n:ℝ)+(s:ℝ)) * AP n s := by
      unfold AP
      rw [← sub_div, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (denominator_pos true zero_lt_one (hb n) n (d n)).le
      simpa only [div_one] using retained_recurrence_upper zero_lt_one (hb n) n (d n) s
    have he : EX n (s-1) - EX n (s+1) = (((d n:ℝ)+(s:ℝ))/(1+b n))*EX n s := by
      unfold EX
      rw [← sub_div, show d n + (s-1) = (d n+s)-1 by omega, ← add_assoc (d n) s 1,
        besselI_recurrence_int (d n+s) (by positivity)]
      push_cast
      rw [show 2*((d n:ℝ)+(s:ℝ))/(2*(1+b n)) = ((d n:ℝ)+(s:ℝ))/(1+b n) by field_simp]
      ring
    have hc : (n:ℝ)+(s:ℝ) ≤ ((d n:ℝ)+(s:ℝ))/(1+b n) := by
      rw [le_div_iff₀ (hx n)]
      dsimp [s,d,b]
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) n)]
    have hEX : 0 ≤ EX n s := div_nonneg (besselI_pos_int _ (by positivity : 0<2*(1+b n))).le
      (besselI_pos_int _ (by positivity)).le
    have H := mul_le_mul_of_nonneg_right hc hEX
    rw [hminus,hplus] at hr he
    change AP n (-((j+2:ℕ):ℤ)) - EX n (-((j+2:ℕ):ℤ)) ≤
      (AP n (-(j:ℤ)) - EX n (-(j:ℤ))) + ((n:ℝ)-((j:ℝ)+1))*(AP n s - EX n s)
    have hs : (s:ℝ) = -((j:ℝ)+1) := by simp [s]
    rw [hs] at hr he H
    linarith only [hr,he,H]
  have hind (j : ℕ) : (∀ᶠ n in atTop, err n j ≤ 0) ∧ Tendsto (fun n => err n (j+1)) atTop atBot := by
    induction j with
    | zero => exact ⟨Eventually.of_forall (fun n => (h₀ n).le), h₁⟩
    | succ j ih =>
      refine ⟨ih.2.eventually_le_atBot 0, tendsto_atBot.2 (fun r => ?_)⟩
      filter_upwards [ih.1, ih.2.eventually_le_atBot (min 0 r), eventually_ge_atTop (j+2)] with n hn he hnj
      have hnr : (j:ℝ)+2 ≤ (n:ℝ) := by exact_mod_cast hnj
      have hp := mul_le_mul_of_nonpos_right (show 1 ≤ (n:ℝ)-((j:ℝ)+1) by linarith)
        (he.trans (min_le_left 0 r))
      linarith [hstep n j, he.trans (min_le_right 0 r)]
  intro m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa [err,AP,EX,approxRatio,localRatio_eq_neumann] using (hind j).2

/-- For a,b > 0, a+b → ∞, M → ∞ and d/(a+b) → +∞, the flat error with
one unit coefficient at phase one tends to one for any fixed positive shift.
Its real part tends to −∞ for the opposite shift. -/
theorem flat_error_infinite_density {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hM : Tendsto M atTop atTop)
    (ht : Tendsto (fun n => a n + b n) atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ) / (a n + b n)) atTop atTop)
    (m : ℕ) (hm : 0 < m) :
    let E := fun (n : ℕ) (j : ℤ) =>
      approxRatio false ({()} : Finset Unit) (fun _ => 1) (fun _ => j) 1 (d n) (a n) (b n) (M n) -
      localRatio ({()} : Finset Unit) (fun _ => 1) (fun _ => j) 1 (d n) (a n) (b n)
    Tendsto (fun n => E n m) atTop (𝓝 1) ∧ Tendsto (fun n => (E n (-(m:ℤ))).re) atTop atBot := by
  intro E
  have hx (n : ℕ) := add_pos (ha n) (hb n)
  constructor
  · have H := (T001_135.flat_ratio_growing_window ha hM (m:ℤ)).sub
      (exact_shift_infinite_density_pos hx ht hd m hm)
    have H' := (Complex.continuous_ofReal.tendsto _).comp H
    simpa [E,approxRatio,retained,localRatio_eq_neumann,Function.comp_def] using H'
  · have H := (tendsto_neg_atTop_atBot.comp (exact_shift_infinite_density_neg hx ht hd m hm)).atBot_add
      (T001_135.flat_ratio_growing_window ha hM (-(m:ℤ)))
    simpa [E,approxRatio,retained,localRatio_eq_neumann,Function.comp_def,sub_eq_add_neg,add_comm]
      using H

/-! ## Fixed cutoffs at finite density -/

open T001_129 T001_135

/-- Finite interior mass weighted by the limiting ratios of exterior modes. -/
def tiltedMass (a q : ℝ) (M : ℕ) (m : ℤ) : ℝ :=
  ∑ k ∈ sectorWindow M, prob a (k+m) * q ^ (-k)

/-- For nonnegative interior scale and positive tilt q, the central summand gives a
positive denominator, including at zero interior scale. -/
theorem tiltedMass_den_pos {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (M : ℕ) :
    0 < tiltedMass a q M 0 := by
  have hn (k : ℤ) : 0 ≤ prob a k := by
    rcases ha.eq_or_lt with h | h
    · subst a
      simp only [prob, mul_zero, Real.exp_zero, div_one, GenFun.besselI_at_zero]
      split <;> norm_num
    · exact (prob_pos h k).le
  have hp : 0 < prob a 0 := by
    rcases ha.eq_or_lt with h | h
    · subst a
      simp [prob, GenFun.besselI_at_zero]
    · exact prob_pos h 0
  have h := Finset.single_le_sum (s := sectorWindow M)
    (f := fun k : ℤ => prob a (k+0) * q ^ (-k))
    (fun k _ => mul_nonneg (hn _) (zpow_pos hq _).le) (show (0 : ℤ) ∈ sectorWindow M by simp [sectorWindow])
  exact hp.trans_le (by simpa only [tiltedMass, add_zero, neg_zero, zpow_zero, mul_one] using h)

/-- Let a tend to a finite nonnegative limit, and suppose that at positive b the exterior
modes relative to the central sector tend to q^(−k) for some q > 0. At fixed shift,
the two fixed radii are independent and the limiting denominator is positive,
including at zero interior scale. -/
theorem fixed_tilted_ratio_of_mode_limits {a b : ℕ → ℝ} {d : ℕ → ℤ}
    {a₀ q : ℝ} (ha₀ : 0 ≤ a₀) (hlim : Tendsto a atTop (𝓝 a₀))
    (hb : ∀ n, 0 < b n) (hq : 0 < q)
    (hmode : ∀ k : ℤ, Tendsto (fun n => besselI (d n - k) (2 * b n) /
      besselI (d n) (2 * b n)) atTop (𝓝 (q ^ (-k)))) (A B : ℕ) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) A B (d n) m) atTop
      (𝓝 (tiltedMass a₀ q A m / tiltedMass a₀ q B 0)) := by
  have hmass (M : ℕ) (j : ℤ) : Tendsto (fun n => centred (a n) (b n) M (d n) j)
      atTop (𝓝 (tiltedMass a₀ q M j)) := by
    unfold centred tiltedMass
    apply tendsto_finsetSum
    intro k _
    have hi : Tendsto (fun n => prob (a n) (k+j)) atTop (𝓝 (prob a₀ (k+j))) := by
      unfold prob
      exact (((T001_81.besselI_continuous _).tendsto _).comp (hlim.const_mul 2)).div
        ((Real.continuous_exp.tendsto _).comp (hlim.const_mul 2)) (Real.exp_ne_zero _)
    exact hi.mul (hmode k)
  apply ((hmass A m).div (hmass B 0) (tiltedMass_den_pos ha₀ hq B).ne').congr
  intro n
  have hfactor : 0 < besselI (d n) (2 * b n) / besselI 0 (2 * b n) :=
    div_pos (besselI_pos_int _ (by linarith [hb n])) (besselI_pos_int _ (by linarith [hb n]))
  change centred (a n) (b n) A (d n) m / centred (a n) (b n) B (d n) 0 =
    retained true (a n) (b n) A (d n) m / retained true (a n) (b n) B (d n) 0
  rw [centred_eq (hb n), centred_eq (hb n), div_div_div_cancel_right₀ hfactor.ne']

/-- For a → a₀ ≥ 0, b > 0, b → ∞ and d/b → γ > 0 finite, each exterior
mode contributes the relative factor ρ(2/γ)^(−k) to the fixed windows. -/
theorem fixed_cutoffs_positive_density {a b : ℕ → ℝ} {d : ℕ → ℤ} {a₀ γ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha : Tendsto a atTop (𝓝 a₀))
    (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop) (hγ : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ) / b n) atTop (𝓝 γ))
    (A B : ℕ) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) A B (d n) m) atTop
      (𝓝 (tiltedMass a₀ (rho (2 / γ)) A m / tiltedMass a₀ (rho (2 / γ)) B 0)) := by
  apply fixed_tilted_ratio_of_mode_limits ha₀ ha hb (rho_pos (div_pos (by norm_num) hγ))
  intro k
  simpa only [sub_eq_add_neg] using exact_shift_finite_density hb ht hγ hd (-k)

/-- For a → a₀ ≥ 0, b > 0, b → ∞ and d/b → −γ < 0 finite, reflection
changes the relative exterior factor in the fixed windows to ρ(2/γ)^k. -/
theorem fixed_cutoffs_negative_density {a b : ℕ → ℝ} {d : ℕ → ℤ} {a₀ γ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha : Tendsto a atTop (𝓝 a₀))
    (hb : ∀ n, 0 < b n) (ht : Tendsto b atTop atTop) (hγ : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ) / b n) atTop (𝓝 (-γ)))
    (A B : ℕ) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) A B (d n) m) atTop
      (𝓝 (tiltedMass a₀ (rho (2 / γ))⁻¹ A m / tiltedMass a₀ (rho (2 / γ))⁻¹ B 0)) := by
  apply fixed_tilted_ratio_of_mode_limits ha₀ ha hb (inv_pos.mpr (rho_pos (div_pos (by norm_num) hγ)))
  have hreflect : Tendsto (fun n => ((-d n : ℤ) : ℝ) / b n) atTop (𝓝 γ) := by
    simpa only [Int.cast_neg, neg_div, neg_neg] using hd.neg
  intro k
  have h := exact_shift_finite_density (d := fun n => -d n) hb ht hγ hreflect k
  simpa only [show ∀ n, -d n + k = -(d n - k) by intro n; omega,
    SmallVolumeConverse.besselI_neg, inv_zpow, zpow_neg, inv_inv] using h

/-- For a tending to a finite nonnegative limit, the flattened quotient at fixed radii and
shift tends to its value at that limiting interior scale. -/
theorem flat_fixed_cutoffs_finite_scale {a b : ℕ → ℝ} {d : ℕ → ℤ} {a₀ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha : Tendsto a atTop (𝓝 a₀)) (A B : ℕ) (m : ℤ) :
    Tendsto (fun n => unequalRatio false (a n) (b n) A B (d n) m) atTop
      (𝓝 (flat a₀ A m / flat a₀ B 0)) :=
  (flat_tendsto_scale ha A m).div (flat_tendsto_scale ha B 0) (flat_nonneg_scale_den ha₀ B).ne'

/-! ## Comparison with the full convolution -/

open T001_69

/-- Fraction of the full shifted convolution lying inside the window. -/
def capturedShare (a b : ℝ) (M : ℕ) (d m : ℤ) : ℝ :=
  windowMass a b M d m / mass a b d m

lemma full_mass_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d m : ℤ) :
    0 < mass a b d m :=
  div_pos (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity))

/-- The signed truncation error is the exact coefficient multiplied by the
relative imbalance between the captured shares. This holds for arbitrary
positive scales, integer exterior index, and independent cutoffs. -/
theorem error_eq_share_imbalance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B : ℕ) (d m : ℤ) :
    unequalRatio true a b A B d m - mass a b d m =
      mass a b d m * (capturedShare a b A d m / capturedShare a b B d 0 - 1) := by
  rw [unequalRatio, retained_div_windowMass ha hb]
  simp only [capturedShare, mass_zero_shift ha hb, div_one]
  field_simp [(windowMass_pos ha hb B d).ne', (full_mass_pos ha hb d m).ne']

/-- For a,b > 0 with a+b → ∞ and d/(a+b) → γ > 0 finite, the full mass
has a positive finite limit at each fixed shift. Absolute approximation is
equivalent to the ratio of the captured shares tending to one. -/
theorem finite_density_error_iff_shares {a b : ℕ → ℝ} {d : ℕ → ℤ} {A B : ℕ → ℕ} {γ : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (ht : Tendsto (fun n => a n + b n) atTop atTop) (hg : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ) / (a n+b n)) atTop (𝓝 γ)) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) (A n) (B n) (d n) m -
      mass (a n) (b n) (d n) m) atTop (𝓝 0) ↔
    Tendsto (fun n => capturedShare (a n) (b n) (A n) (d n) m /
      capturedShare (a n) (b n) (B n) (d n) 0) atTop (𝓝 1) := by
  have hmass := exact_shift_finite_density (fun n => add_pos (ha n) (hb n)) ht hg hd m
  change Tendsto (fun n => mass (a n) (b n) (d n) m) atTop _ at hmass
  have hpos : (rho (2 / γ)) ^ m ≠ 0 := zpow_ne_zero _ (rho_pos (div_pos (by norm_num) hg)).ne'
  simp only [error_eq_share_imbalance (ha _) (hb _)]
  constructor
  · intro h
    have H := (h.div hmass hpos).add_const 1
    simpa only [zero_div, zero_add, Pi.div_apply, mul_div_cancel_left₀ _
      (full_mass_pos (ha _) (hb _) _ _).ne', sub_add_cancel] using H
  · intro h
    simpa only [sub_self, mul_zero] using hmass.mul (h.sub_const 1)

/-- For a,b > 0 with a+b → ∞ and d/(a+b) → γ > 0 finite, a common radius
satisfying M → ∞ and a/(M+1) → 0 gives vanishing finite-family retained error. -/
theorem retained_family_wide_density {ι : Type*} (s : Finset ι) (C : ι → ℂ) (m : ι → ℤ)
    (c : ℂ) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ} {γ : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hM : Tendsto M atTop atTop)
    (haM : Tendsto (fun n => a n / ((M n : ℝ)+1)) atTop (𝓝 0))
    (ht : Tendsto (fun n => a n+b n) atTop atTop) (hg : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ) / (a n+b n)) atTop (𝓝 γ)) :
    Tendsto (fun n => approxRatio true s C m c (d n) (a n) (b n) (M n) -
      localRatio s C m c (d n) (a n) (b n)) atTop (𝓝 0) := by
  have hmass (j : ℤ) : Tendsto (fun n => mass (a n) (b n) (d n) j) atTop
      (𝓝 (rho (2 / γ) ^ j)) := exact_shift_finite_density
        (fun n => add_pos (ha n) (hb n)) ht hg hd j
  simp only [approxRatio, localRatio_eq_neumann, ← Finset.sum_sub_distrib]
  have h (r : ι) := (retained_wide_mass_limit ha hb hmass hM hM haM haM (m r)).sub (hmass (m r))
  have hz (r : ι) := ((Complex.continuous_ofReal.tendsto _).comp (h r)).const_mul (C r * c ^ m r)
  simpa only [Function.comp_apply, mass, Complex.ofReal_sub, mul_sub, sub_self,
    Complex.ofReal_zero, mul_zero, Finset.sum_const_zero] using tendsto_finsetSum s (fun r _ => hz r)

/-- For positive a → ∞ with A²/a → 0 and B²/a → 0, the flattened quotient
at each fixed shift is asymptotic to (2A+1)/(2B+1). -/
theorem narrow_flat_length {a : ℕ → ℝ} {A B : ℕ → ℕ}
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop)
    (hA : Tendsto (fun n => (A n : ℝ)^2 / a n) atTop (𝓝 0))
    (hB : Tendsto (fun n => (B n : ℝ)^2 / a n) atTop (𝓝 0)) (m : ℤ) :
    Tendsto (fun n => (flat (a n) (A n) m / flat (a n) (B n) 0) /
      ((2 * (A n : ℝ) + 1) / (2 * (B n : ℝ) + 1))) atTop (𝓝 1) := by
  simpa only [flat_exterior_sum, unequalRatio, retained, Bool.false_eq_true, ite_false] using
    narrow_unequal_relative (d := fun _ => 0) false ha (fun _ => zero_lt_one) ht hA hB m

/-- A growing flat window whose squared radius dominates the interior scale
captures unit mass at every fixed shift. -/
theorem wide_flat_mass {a : ℕ → ℝ} {M : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    (hM : Tendsto M atTop atTop)
    (hw : Tendsto (fun n => a n / ((M n : ℝ) + 1)^2) atTop (𝓝 0)) (m : ℤ) :
    Tendsto (fun n => flat (a n) (M n) m) atTop (𝓝 1) := by
  have hR : Tendsto (fun n => ((M n : ℝ) + 1)^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hM))
  have h := (hw.const_mul 4).add (hR.const_div_atTop (2 * (m : ℝ)^2))
  rw [mul_zero, zero_add] at h
  have hc : Tendsto (fun n => tailCost (a n) (M n) m) atTop (𝓝 0) :=
    h.congr fun n => by unfold tailCost; ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [sub_zero] using hc.const_sub 1) tendsto_const_nhds
    (fun n => (window_mass (ha n) (M n) m).1) (fun n => (window_mass (ha n) (M n) m).2)

/-- For a > 0 and independently growing A,B with a/(A+1)² → 0 and
a/(B+1)² → 0, the flattened quotient tends to one at every fixed shift. -/
theorem wide_flat_unequal {a : ℕ → ℝ} {A B : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    (hA : Tendsto A atTop atTop) (hB : Tendsto B atTop atTop)
    (hwA : Tendsto (fun n => a n / ((A n : ℝ) + 1)^2) atTop (𝓝 0))
    (hwB : Tendsto (fun n => a n / ((B n : ℝ) + 1)^2) atTop (𝓝 0)) (m : ℤ) :
    Tendsto (fun n => flat (a n) (A n) m / flat (a n) (B n) 0) atTop (𝓝 1) := by
  simpa only [Pi.div_def, div_one] using
    (wide_flat_mass ha hA hwA m).div (wide_flat_mass ha hB hwB 0) one_ne_zero

open T001_119 T001_93

/-- Unshifted sector weight at the exterior scale n+1 and index (n+1)²+n. -/
def quadraticWeight (n : ℕ) (k : ℤ) : ℝ :=
  prob 1 k * (besselI (((n : ℤ)+1)^2+n-k) (2*((n:ℝ)+1)) / besselI 0 (2*((n:ℝ)+1)))

lemma quadraticWeight_pos (n : ℕ) (k : ℤ) : 0 < quadraticWeight n k :=
  mul_pos (prob_pos zero_lt_one _) (div_pos (besselI_pos_int _ (by positivity))
    (besselI_pos_int _ (by positivity)))

/-- Take positive x and s with s → ∞, eventually nonnegative orders k and (k/x)/s → 1. The
backward Bessel ratio divided by s tends to one. -/
lemma backward_ratio_scaled {x s : ℕ → ℝ} {k : ℕ → ℤ}
    (hx : ∀ n, 0 < x n) (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop atTop)
    (hk : ∀ᶠ n in atTop, 0 ≤ k n) (hr : Tendsto (fun n => (k n : ℝ) / x n / s n)
      atTop (𝓝 1)) :
    Tendsto (fun n => besselI (k n - 1) (2*x n) / besselI (k n) (2*x n) / s n)
      atTop (𝓝 1) := by
  let r := fun n => besselI (k n + 1) (2*x n) / besselI (k n) (2*x n)
  have hp (n : ℕ) (j : ℤ) := besselI_pos_int j (by linarith [hx n] : 0 < 2*x n)
  have hsmall : Tendsto (fun n => r n / s n) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => div_nonneg
      (div_pos (hp n _) (hp n _)).le (hs n).le) ?_ (ht.const_div_atTop (1:ℝ))
    filter_upwards [hk] with n hn
    apply div_le_div_of_nonneg_right _ (hs n).le
    apply (div_le_one (hp n _)).mpr
    have h := T001_81.besselI_succ_lt (k n).toNat (by linarith [hx n] : 0 < 2*x n)
    simpa only [Nat.cast_succ, Int.toNat_of_nonneg hn] using h.le
  have H := hr.add hsmall
  rw [add_zero] at H
  refine H.congr fun n => ?_
  have hrec := besselI_recurrence_int (k n) (by linarith [hx n] : 0 < 2*x n)
  have he : besselI (k n - 1) (2*x n) / besselI (k n) (2*x n) =
      (k n : ℝ) / x n + r n := by
    dsimp [r]
    rw [add_div' _ _ _ (hp n _).ne']
    apply congrArg (· / besselI (k n) (2*x n))
    rw [show 2 * (k n : ℝ) / (2 * x n) = (k n : ℝ) / x n by ring] at hrec
    linarith
  rw [he, add_div]

lemma quadratic_adjacent_layer (j : ℕ) :
    Tendsto (fun n : ℕ => quadraticWeight n ((n:ℤ)-j-1) / quadraticWeight n ((n:ℤ)-j))
      atTop (𝓝 1) := by
  let t (n : ℕ) := (n : ℝ)+1
  let k (n : ℕ) := (n : ℤ)-(j : ℤ)
  let l (n : ℕ) := ((n : ℤ)+1)^2+(j:ℤ)+1
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht' : Tendsto t atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hrem := ht'.const_div_atTop ((j : ℝ)+1)
  have h1 : Tendsto (fun n => ((k n : ℝ) / 1) / t n) atTop (𝓝 1) := by
    have H := hrem.const_sub 1
    rw [sub_zero] at H
    refine H.congr fun n => ?_
    dsimp [k,t]
    push_cast
    field_simp
    ring
  have h2 : Tendsto (fun n => ((l n : ℝ) / t n) / t n) atTop (𝓝 1) := by
    have H := (hrem.div_atTop ht').const_add 1
    rw [add_zero] at H
    refine H.congr fun n => ?_
    dsimp [l,t]
    push_cast
    field_simp
    ring
  have hI := backward_ratio_scaled (fun _ => zero_lt_one) ht ht'
    (show ∀ᶠ n in atTop, 0 ≤ k n from (eventually_ge_atTop j).mono (fun n hn => by dsimp [k]; omega)) h1
  have hE := backward_ratio_scaled ht ht ht'
    (.of_forall fun n => by dsimp [l]; positivity) h2
  have H := hI.div hE one_ne_zero
  rw [div_one] at H
  refine H.congr fun n => ?_
  let d := ((n : ℤ)+1)^2+n
  have hA : d-(k n-1) = l n := by dsimp [d,k,l]; ring
  have hB : d-k n = l n-1 := by dsimp [d,k,l]; ring
  have hi (i : ℤ) := (besselI_pos_int i (by norm_num : (0:ℝ)<2)).ne'
  have he (i : ℤ) := (besselI_pos_int i (by linarith [ht n] : 0 < 2*t n)).ne'
  change (besselI (k n-1) (2*1) / besselI (k n) (2*1) / t n) /
    (besselI (l n-1) (2*t n) / besselI (l n) (2*t n) / t n) =
    (besselI (k n-1) (2*1) / Real.exp (2*1) *
      (besselI (d-(k n-1)) (2*t n) / besselI 0 (2*t n))) /
    (besselI (k n) (2*1) / Real.exp (2*1) *
      (besselI (d-k n) (2*t n) / besselI 0 (2*t n)))
  rw [hA, hB]
  simp only [mul_one]
  have algebra (a b c d u v s : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
      (hu : u ≠ 0) (hv : v ≠ 0) (hs : s ≠ 0) :
      (a / b / s) / (c / d / s) = (a / u * (d / v)) / (b / u * (c / v)) := by
    field_simp
  exact algebra _ _ _ _ _ _ _ (hi _) (he _) (he _) (Real.exp_ne_zero _) (he 0) (ht n).ne'

/-- Every fixed leftward displacement from the right boundary has the same
asymptotic weight as the boundary in the quadratic example. -/
theorem quadratic_terminal_layer (j : ℕ) :
    Tendsto (fun n : ℕ => quadraticWeight n ((n:ℤ)-(j:ℤ)) / quadraticWeight n n) atTop (𝓝 1) := by
  induction j with
  | zero => simp [fun n k => (quadraticWeight_pos n k).ne']
  | succ j ih =>
    have H := (quadratic_adjacent_layer j).mul ih
    rw [one_mul] at H
    apply H.congr
    intro n
    simp only [Nat.cast_succ, ← sub_sub, div_mul_div_cancel₀ (quadraticWeight_pos n _).ne']

/-- For a=1, b=n+1, M=n and d=(n+1)²+n, the real part of the retained
error tends to −∞ for any single fixed negative shift of unit coefficient
and phase one. -/
theorem quadratic_retained_negative (m : ℕ) (hm : 0 < m) :
    let b := fun n : ℕ => (n:ℝ)+1
    let d := fun n : ℕ => ((n:ℤ)+1)^2+n
    Tendsto (fun n : ℕ => (approxRatio true ({()} : Finset Unit) (fun _ => 1)
      (fun _ => -(m:ℤ)) 1 (d n) 1 (b n) n -
      localRatio ({()} : Finset Unit) (fun _ => 1) (fun _ => -(m:ℤ)) 1 (d n) 1 (b n)).re)
      atTop atBot :=
  quadratic_retained_all_negative_of_layers quadratic_terminal_layer m hm

-- Crossing a sharply localized exterior index with adjacent windows.

/-- The larger window contains the index. The smaller window is separated
from it by at least one order, so its exterior weight is at most its length times b. -/
theorem exterior_crossing_bounds {b : ℝ} (hb : 0 < b) (n : ℕ) :
    1 ≤ exteriorSum true b (n+1) ((n:ℤ)+1) ∧
    exteriorSum true b n ((n:ℤ)+1) ≤ (2*(n:ℝ)+1) * b := by
  let d := (n : ℤ)+1
  have hpos := besselI_pos_int 0 (by positivity : 0 < 2*b)
  constructor
  · have h := Finset.single_le_sum (s := sectorWindow (n+1)) (f := exteriorWeight true b d)
      (fun k _ => (exterior_pos true hb d k).le)
      (show d ∈ sectorWindow (n+1) by simp [d, sectorWindow]; omega)
    simpa [exteriorWeight, d, hpos.ne', exteriorSum] using h
  · have hc : (sectorWindow n).card = 2*n+1 := by rw [sectorWindow, Int.card_Icc]; omega
    have hu : besselI 1 (2*b) ≤ b * besselI 0 (2*b) := by
      simpa using bessel_succ_upper hb (k := 0) le_rfl
    calc
      exteriorSum true b n d ≤ ∑ _k ∈ sectorWindow n, b := by
        apply Finset.sum_le_sum
        intro k hk
        have hkd : 1 ≤ d-k := by
          have h := (Finset.mem_Icc.mp hk).2
          dsimp [d]
          omega
        have hdec := (T001_81.besselI_strictAnti_nat (by positivity : 0 < 2*b)).antitone
          (show 1 ≤ (d-k).toNat by omega)
        have hle : besselI (d-k) (2*b) ≤ besselI 1 (2*b) := by
          simpa only [Int.toNat_of_nonneg (by omega : 0 ≤ d-k), Nat.cast_one] using hdec
        exact (div_le_iff₀ hpos).mpr (hle.trans hu)
      _ = _ := by simp [hc]

/-- For a=(n+1)⁴, b=(n+1)⁻² and d=n+1, the exterior index is sublinear.
With radii A=n+1 and B=n the flat quotient tends to one and the retained
quotient tends to +∞ at every fixed signed shift. -/
theorem crossing_window_contrast (m : ℤ) :
    let t := fun n : ℕ => (n : ℝ)+1
    let a := fun n => t n ^ 4
    let b := fun n => 1 / t n ^ 2
    let d := fun n : ℕ => (n : ℤ)+1
    Tendsto (fun n => a n + b n) atTop atTop ∧
    Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0) ∧
    Tendsto (fun n => unequalRatio false (a n) (b n) (n+1) n (d n) m) atTop (𝓝 1) ∧
    Tendsto (fun n => unequalRatio true (a n) (b n) (n+1) n (d n) m) atTop atTop := by
  intro t a b d
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ha (n : ℕ) : 0 < a n := pow_pos (ht n) _
  have hb (n : ℕ) : 0 < b n := one_div_pos.mpr (sq_pos_of_pos (ht n))
  have ht' : Tendsto t atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have ha' : Tendsto a atTop atTop := (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp ht'
  have hN : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)^2 / a n) atTop (𝓝 0) := by
    refine (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht').const_div_atTop (1:ℝ)).congr fun n => ?_
    change 1 / t n ^ 2 = ((n+1 : ℕ) : ℝ)^2 / t n ^ 4
    rw [Nat.cast_succ]
    change 1 / t n ^ 2 = t n ^ 2 / t n ^ 4
    field_simp
  have hB : Tendsto (fun n : ℕ => (n:ℝ)^2 / a n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (sq_nonneg _) (ha n).le) _ hN
    intro n
    apply div_le_div_of_nonneg_right _ (ha n).le
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by simp) _
  let E := fun keep n => exteriorSum keep (b n) (n+1) (d n) / exteriorSum keep (b n) n (d n)
  have he (keep : Bool) (n : ℕ) : 0 < E keep n :=
    div_pos (exterior_sum_pos keep (hb n) _ _) (exterior_sum_pos keep (hb n) _ _)
  have hrel (keep : Bool) : Tendsto (fun n => unequalRatio keep (a n) (b n) (n+1) n (d n) m /
      E keep n) atTop (𝓝 1) := narrow_unequal_relative keep ha hb ha' hN hB m
  have hflat : Tendsto (E false) atTop (𝓝 1) := by
    have hlen : Tendsto (fun n : ℕ => 2 * (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h := (hlen.const_div_atTop 2).const_add 1
    rw [add_zero] at h
    apply h.congr
    intro n
    simp only [E, flat_exterior_sum, Nat.cast_succ]
    field_simp
    ring
  have hret : Tendsto (E true) atTop atTop := by
    apply tendsto_atTop_mono _ (ht'.atTop_div_const (by norm_num : (0:ℝ)<2))
    intro n
    obtain ⟨hl,hu⟩ := exterior_crossing_bounds (hb n) n
    apply (le_div_iff₀ (exterior_sum_pos true (hb n) n (d n))).mpr
    apply le_trans _ hl
    calc
      t n / 2 * exteriorSum true (b n) n (d n) ≤ t n / 2 * ((2*(n:ℝ)+1) * b n) :=
        mul_le_mul_of_nonneg_left hu (by positivity [ht n])
      _ ≤ 1 := by
        change t n / 2 * ((2*(n:ℝ)+1) * (1 / t n ^ 2)) ≤ 1
        rw [show t n / 2 * ((2*(n:ℝ)+1) * (1 / t n ^ 2)) = (2*(n:ℝ)+1) / (2*t n)
          by field_simp [(ht n).ne']]
        apply (div_le_iff₀ (by linarith [ht n])).mpr
        dsimp [t]
        linarith
  have hD : Tendsto (fun n => |(d n : ℝ)| / (a n + b n)) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (abs_nonneg _) (add_pos (ha n) (hb n)).le) _
      (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp ht').const_div_atTop (1:ℝ))
    intro n
    have hcast : (d n : ℝ) = t n := by simp [t,d]
    rw [hcast, abs_of_pos (ht n)]
    calc
      t n / (a n + b n) ≤ t n / a n :=
        div_le_div_of_nonneg_left (ht n).le (ha n) (le_add_of_nonneg_right (hb n).le)
      _ = _ := by dsimp only [a, Function.comp_apply]; field_simp
  refine ⟨tendsto_atTop_mono (fun n => le_add_of_nonneg_right (hb n).le) ha', hD, ?_, ?_⟩
  · simpa only [one_mul, div_mul_cancel₀ _ (he false _).ne'] using (hrel false).mul hflat
  · apply ((hrel true).pos_mul_atTop zero_lt_one hret).congr
    intro n
    exact div_mul_cancel₀ _ (he true n).ne'

/-! ## Gaussian comparison for flat windows -/

open MeasureTheory ProbabilityTheory

/-- The probability on integer orders given by the normalized Bessel coefficients. -/
def besselPMF {a : ℝ} (ha : 0 < a) : PMF ℤ := by
  refine ⟨fun k => ENNReal.ofReal (prob a k), ?_⟩
  have h : HasSum (prob a) 1 := by simpa only [add_zero] using prob_shift_sum a 0
  rw [← ENNReal.ofReal_one, ← h.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k => (prob_pos ha k).le) h.summable]
  exact CompleteLattice.summable.hasSum

/-- Law on the real line of an integer order multiplied by a real scale. -/
def scaledBesselLaw {a : ℝ} (ha : 0 < a) (u : ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map (⟨(besselPMF ha).toMeasure, inferInstance⟩ : ProbabilityMeasure ℤ)
    (fun k : ℤ => (k : ℝ) * u)

/-- Exact characteristic function of the rescaled normalized Bessel law. -/
theorem charFun_scaledBessel {a : ℝ} (ha : 0 < a) (u t : ℝ) :
    charFun (scaledBesselLaw ha u) t = (Real.exp (2*a*(Real.cos (u*t)-1)) : ℂ) := by
  let f (k : ℤ) := (k : ℝ) * u
  let g (x : ℝ) := Complex.exp ((t : ℂ) * x * Complex.I)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hf : Measurable f := measurable_of_countable f
  have hInt : Integrable (fun k => g (f k)) (besselPMF ha).toMeasure := by
    refine (integrable_const (1 : ℝ)).mono' (hg.measurable.comp hf).aestronglyMeasurable ?_
    filter_upwards with k
    simp [g, Complex.norm_exp]
  rw [charFun_apply_real]
  change ∫ x, g x ∂((besselPMF ha).toMeasure.map f) = _
  rw [integral_map hf.aemeasurable hg.aestronglyMeasurable, PMF.integral_eq_tsum _ _ hInt]
  let F (k : ℤ) := (besselI k (2*a) : ℂ) *
    Complex.exp (Complex.I * (k : ℂ) * ((u*t : ℝ) : ℂ))
  calc
    _ = ∑' k : ℤ, F k / (Real.exp (2*a) : ℂ) := by
      apply tsum_congr
      intro k
      change (ENNReal.ofReal (prob a k)).toReal • g (f k) = _
      rw [ENNReal.toReal_ofReal (prob_pos ha k).le, Complex.real_smul]
      simp only [prob, f, g, F, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast]
      rw [show (t : ℂ) * ((k : ℂ) * u) * Complex.I = Complex.I * k * (u * t) by ring]
      ring
    _ = (Real.exp (2*a*Real.cos (u*t)) : ℂ) / (Real.exp (2*a) : ℂ) := by
      rw [tsum_div_const]
      exact congrArg (· / (Real.exp (2*a) : ℂ)) (Audits.R001_42.besselI_series (2*a) (u*t))
    _ = _ := by
      rw [← Complex.ofReal_div, ← Real.exp_sub]
      congr 2
      ring

lemma cos_sub_one_sinc (x : ℝ) :
    Real.cos x - 1 = -(x^2 / 2) * (Real.sinc (x/2))^2 := by
  by_cases hx : x = 0
  · simp [hx]
  have h := Real.cos_two_mul_eq_one_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  rw [h, Real.sinc_of_ne_zero (div_ne_zero hx two_ne_zero)]
  field_simp [hx]
  ring

/-- When the rescaling vanishes and the rescaled variance tends to one,
the normalized Bessel order converges weakly to the standard normal law. -/
theorem scaledBessel_standardNormal {a u : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hu : Tendsto u atTop (𝓝 0))
    (hv : Tendsto (fun n => 2 * a n * (u n)^2) atTop (𝓝 1)) :
    Tendsto (fun n => scaledBesselLaw (ha n) (u n)) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have hhalf : Tendsto (fun n => u n * t / 2) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div] using (hu.mul_const t).div_const 2
  have hs : Tendsto (fun n => Real.sinc (u n*t/2)) atTop (𝓝 1) := by
    simpa only [Real.sinc_zero, Function.comp_def] using
      (Real.continuous_sinc.tendsto 0).comp hhalf
  have he : Tendsto (fun n => 2*a n*(Real.cos (u n*t)-1)) atTop (𝓝 (-(t^2/2))) := by
    have h := ((hv.mul (hs.pow 2)).mul_const (-(t^2/2)))
    simp only [one_pow, one_mul] at h
    apply h.congr
    intro n
    rw [cos_sub_one_sinc]
    ring
  have hc := (Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp he)
  change Tendsto _ _ (𝓝 (charFun (gaussianReal 0 1) t))
  simp only [charFun_scaledBessel, charFun_gaussianReal]
  simpa [Function.comp_def, Complex.ofReal_exp] using hc


lemma scaled_window_measure {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {M : ℕ} (hM : 0 < M) :
    (scaledBesselLaw ha (r / M) : Measure ℝ) (Set.Icc (-r) r) =
      ENNReal.ofReal (flat a M 0) := by
  let u := r / (M : ℝ)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hu : 0 < u := div_pos hr hM'
  have hrw : (M : ℝ) * u = r := by dsimp [u]; field_simp
  have hpre : (fun k : ℤ => (k : ℝ) * u) ⁻¹' Set.Icc (-r) r = ↑(sectorWindow M) := by
    ext k
    simp only [Set.mem_preimage, Set.mem_Icc, Finset.mem_coe, sectorWindow, Finset.mem_Icc]
    calc
      _ ↔ -(M : ℝ) * u ≤ (k : ℝ) * u ∧ (k : ℝ) * u ≤ (M : ℝ) * u := by rw [neg_mul, hrw]
      _ ↔ -(M : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (M : ℝ) := by simp only [mul_le_mul_iff_left₀ hu]
      _ ↔ _ := by norm_cast
  change (Measure.map (fun k : ℤ => (k : ℝ) * u) (besselPMF ha).toMeasure) _ = _
  rw [Measure.map_apply (measurable_of_countable _) measurableSet_Icc, hpre,
    PMF.toMeasure_apply _ (Finset.measurableSet _)]
  rw [tsum_eq_sum (s := sectorWindow M) (fun k hk => Set.indicator_of_notMem hk _)]
  simp only [flat, add_zero, ENNReal.ofReal_sum_of_nonneg (fun k _ => (prob_pos ha k).le)]
  exact Finset.sum_congr rfl fun k hk => Set.indicator_of_mem hk _

/-- For positive a → ∞ and M/√(2a) → r > 0 finite, the unshifted flat mass
converges to the standard normal probability of [−r,r]. -/
theorem flat_gaussian_transition {a : ℕ → ℝ} {M : ℕ → ℕ} {r : ℝ}
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop) (hr : 0 < r)
    (hscale : Tendsto (fun n => (M n : ℝ) / Real.sqrt (2*a n)) atTop (𝓝 r)) :
    Tendsto (fun n => flat (a n) (M n) 0) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-r) r))) := by
  let S (n : ℕ) := Real.sqrt (2*a n)
  have hS (n : ℕ) : 0 < S n := by dsimp [S]; positivity [ha n]
  have hSt : Tendsto S atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hR : Tendsto (fun n => r / ((M n : ℝ) / S n)) atTop (𝓝 1) := by
    simpa only [Pi.div_def, div_self hr.ne'] using
      (tendsto_const_nhds (x := r)).div hscale hr.ne'
  have hpos : ∀ᶠ n in atTop, 0 < M n := by
    filter_upwards [hscale.eventually_const_lt hr] with n hn
    by_contra! h
    have hz : M n = 0 := by omega
    simp [hz] at hn
  have hu : Tendsto (fun n => r / (M n : ℝ)) atTop (𝓝 0) := by
    apply (hR.div_atTop hSt).congr
    intro n
    field_simp [(hS n).ne']
  have hv : Tendsto (fun n => 2 * a n * (r / (M n : ℝ))^2) atTop (𝓝 1) := by
    have hp := hR.pow 2
    rw [one_pow] at hp
    apply hp.congr
    intro n
    have hsq : (S n)^2 = 2*a n := Real.sq_sqrt (by positivity [ha n])
    rw [← hsq, div_div_eq_mul_div]
    ring
  have hw := scaledBessel_standardNormal ha hu hv
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hbd : gaussianReal 0 1 (frontier (Set.Icc (-r) r)) = 0 := by
    rw [frontier_Icc (by linarith : -r ≤ r)]
    exact (Set.finite_singleton r).insert (-r) |>.measure_zero _
  have hP := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hbd
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) _)).comp hP
  apply hreal.congr'
  filter_upwards [hpos] with n hn
  change ((scaledBesselLaw (ha n) (r / (M n : ℝ)) : Measure ℝ) _).toReal = _
  rw [scaled_window_measure (ha n) hr hn, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun k _ => (prob_pos (ha n) _).le

/-- For positive a → ∞ and M/√(2a) → r > 0 finite, a fixed integer shift
preserves the standard normal interval limit. -/
theorem flat_gaussian_shift {a : ℕ → ℝ} {M : ℕ → ℕ} {r : ℝ}
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop) (hr : 0 < r)
    (hscale : Tendsto (fun n => (M n : ℝ) / Real.sqrt (2*a n)) atTop (𝓝 r)) (m : ℤ) :
    Tendsto (fun n => flat (a n) (M n) m) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-r) r))) := by
  have hS : Tendsto (fun n => Real.sqrt (2*a n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hM : Tendsto M atTop atTop :=
    tendsto_natCast_atTop_iff.mp (Filter.Tendsto.num hS hr hscale)
  have h := (flat_ratio_growing_window ha hM m).mul (flat_gaussian_transition ha ht hr hscale)
  rw [one_mul] at h
  apply h.congr
  intro n
  exact div_mul_cancel₀ _ (flat_nonneg_scale_den (ha n).le (M n)).ne'

lemma gaussian_window_pos {r : ℝ} (hr : 0 < r) :
    0 < (gaussianReal 0 1).real (Set.Icc (-r) r) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hV := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hV
  linarith

/-- For positive a → ∞, if A/√(2a) and B/√(2a) tend to positive finite
radii, the flat quotient at a fixed shift tends to the ratio of the two
standard normal interval probabilities. -/
theorem flat_gaussian_unequal {a : ℕ → ℝ} {A B : ℕ → ℕ} {r s : ℝ}
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop) (hr : 0 < r) (hs : 0 < s)
    (hA : Tendsto (fun n => (A n : ℝ) / Real.sqrt (2*a n)) atTop (𝓝 r))
    (hB : Tendsto (fun n => (B n : ℝ) / Real.sqrt (2*a n)) atTop (𝓝 s)) (m : ℤ) :
    Tendsto (fun n => flat (a n) (A n) m / flat (a n) (B n) 0) atTop
      (𝓝 ((gaussianReal 0 1).real (Set.Icc (-r) r) /
        (gaussianReal 0 1).real (Set.Icc (-s) s))) := by
  simpa only [Pi.div_def] using (flat_gaussian_shift ha ht hr hA m).div
    (flat_gaussian_transition ha ht hs hB) (gaussian_window_pos hs).ne'

lemma gaussian_window_strictMono :
    StrictMonoOn (fun r : ℝ => (gaussianReal 0 1).real (Set.Icc (-r) r)) (Set.Ioi 0) := by
  intro r hr s _ hrs
  change 0 < r at hr
  let μ := gaussianReal 0 1
  have hp : 0 < μ.real (Set.Ioc r s) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h
    have hV := gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hV
    linarith
  have hsub : Set.Ioc r s ⊆ Set.Icc (-s) s \ Set.Icc (-r) r := by
    intro x hx
    exact ⟨⟨by linarith [hx.1], hx.2⟩, fun h => (not_lt_of_ge h.2) hx.1⟩
  have htot := measureReal_mono (μ := μ) hsub
  rw [measureReal_sdiff (Set.Icc_subset_Icc (neg_le_neg hrs.le) hrs.le) measurableSet_Icc] at htot
  exact sub_pos.mp (hp.trans_le htot)

/-- For positive a → ∞, if A/√(2a) and B/√(2a) tend to positive finite
radii, the flat quotient at a fixed shift tends to one exactly when those
limiting radii agree. -/
theorem flat_gaussian_unequal_iff {a : ℕ → ℝ} {A B : ℕ → ℕ} {r s : ℝ}
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop) (hr : 0 < r) (hs : 0 < s)
    (hA : Tendsto (fun n => (A n : ℝ) / Real.sqrt (2*a n)) atTop (𝓝 r))
    (hB : Tendsto (fun n => (B n : ℝ) / Real.sqrt (2*a n)) atTop (𝓝 s)) (m : ℤ) :
    Tendsto (fun n => flat (a n) (A n) m / flat (a n) (B n) 0) atTop (𝓝 1) ↔ r = s := by
  have h := flat_gaussian_unequal ha ht hr hs hA hB m
  constructor
  · intro h₁
    have he := (div_eq_one_iff_eq (gaussian_window_pos hs).ne').mp (tendsto_nhds_unique h h₁)
    exact gaussian_window_strictMono.injOn hr hs he
  · rintro rfl
    simpa only [div_self (gaussian_window_pos hr).ne'] using h

/- All-sequences Gaussian approximation. -/

def normalWindow (r : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Icc (-r) r)

def normalPrimitive (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, gaussianPDFReal 0 1 x

lemma continuous_normalPDF : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

lemma normalPrimitive_deriv (r : ℝ) :
    HasDerivAt normalPrimitive (gaussianPDFReal 0 1 r) r :=
  (continuous_normalPDF.integral_hasStrictDerivAt 0 r).hasDerivAt

lemma normalWindow_primitive {r : ℝ} (hr : 0 ≤ r) :
    normalWindow r = normalPrimitive r - normalPrimitive (-r) := by
  unfold normalWindow normalPrimitive Measure.real
  rw [gaussianReal_apply_eq_integral 0 (one_ne_zero : (1 : NNReal) ≠ 0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ => gaussianPDFReal_nonneg _ _ _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  exact (intervalIntegral.integral_interval_sub_left
    (continuous_normalPDF.intervalIntegrable 0 r) (continuous_normalPDF.intervalIntegrable 0 (-r))).symm

lemma normalWindow_finite {r : ℕ → ℝ} {x : ℝ} (hr : ∀ n, 0 ≤ r n)
    (hx : 0 ≤ x) (h : Tendsto r atTop (𝓝 x)) :
    Tendsto (fun n => normalWindow (r n)) atTop (𝓝 (normalWindow x)) := by
  simp only [normalWindow_primitive (hr _), normalWindow_primitive hx]
  exact ((normalPrimitive_deriv x).continuousAt.tendsto.comp h).sub
    ((normalPrimitive_deriv (-x)).continuousAt.tendsto.comp h.neg)

lemma normalWindow_small {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (h : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => normalWindow (r n) / (2 * r n)) atTop (𝓝 (gaussianPDFReal 0 1 0)) := by
  have hd := normalPrimitive_deriv 0
  have hn : HasDerivAt (fun x => normalPrimitive (-x)) (-(gaussianPDFReal 0 1 0)) 0 := by
    simpa [Function.comp_def] using (normalPrimitive_deriv (-(0 : ℝ))).comp 0 (hasDerivAt_id (0 : ℝ)).neg
  have hp := hasDerivAt_iff_tendsto_slope.mp (hd.sub hn)
  have hr' : Tendsto r atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, .of_forall fun n => (hr n).ne'⟩
  have hs := (hp.comp hr').div_const 2
  rw [show (gaussianPDFReal 0 1 0 - -(gaussianPDFReal 0 1 0)) / 2 =
    gaussianPDFReal 0 1 0 by ring] at hs
  apply hs.congr
  intro n
  rw [normalWindow_primitive (hr n).le]
  simp [slope, div_eq_inv_mul]
  ring

lemma normalWindow_infty : Tendsto normalWindow atTop (𝓝 1) := by
  let μ := gaussianReal 0 1
  have hmono : Monotone (fun r : ℝ => Set.Icc (-r) r) :=
    fun _ _ h => Set.Icc_subset_Icc (neg_le_neg h) h
  have he : (⋃ r : ℝ, Set.Icc (-r) r) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨|x|, neg_abs_le x, le_abs_self x⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [he, measure_univ] at h
  change Tendsto (fun r : ℝ => (μ (Set.Icc (-r) r)).toReal) atTop (𝓝 1)
  simpa only [ENNReal.toReal_one, Function.comp_def] using
    (ENNReal.tendsto_toReal (by simp : (1 : ENNReal) ≠ ⊤)).comp h

lemma prob_zero_gaussian {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop) :
    Tendsto (fun n => Real.sqrt (2*a n) * prob (a n) 0) atTop (𝓝 (gaussianPDFReal 0 1 0)) := by
  have h := (T001_107.norm_zero_asymp (φ := 0) (by simp [Real.pi_pos])).comp
    (ht.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have he : Real.sqrt (Real.pi / 2) / Real.pi = gaussianPDFReal 0 1 0 := by
    simp only [gaussianPDFReal, sub_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div,
      Real.exp_zero, NNReal.coe_one, mul_one]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hs := Real.sq_sqrt Real.pi_pos.le
    have h₁ := Real.sqrt_pos.mpr Real.pi_pos
    have h₂ : 0 < Real.sqrt 2 := by positivity
    field_simp
    nlinarith
  rw [he] at h
  apply h.congr
  intro n
  have hp := T001_93.besselI_pos_int 0 (by positivity [ha n] : 0 < 2*a n)
  simp only [Function.comp_apply, T001_102.ray, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, T001_97.besselIC_ofReal, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Real.cos_zero, Real.exp_neg, prob]
  ring

/-- Standard normal acceptance with a half-unit correction at both boundaries
of the integer window. -/
def gaussianAcceptance (a : ℝ) (M : ℕ) : ℝ :=
  (gaussianReal 0 1).real (Set.Icc (-(((M : ℝ)+1/2) / Real.sqrt (2*a)))
    (((M : ℝ)+1/2) / Real.sqrt (2*a)))

lemma gaussian_relative_finite {a : ℕ → ℝ} {M : ℕ → ℕ} {r : ℝ}
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop) (hr : 0 ≤ r)
    (hscale : Tendsto (fun n => (M n : ℝ) / Real.sqrt (2*a n)) atTop (𝓝 r)) (m : ℤ) :
    Tendsto (fun n => flat (a n) (M n) m / gaussianAcceptance (a n) (M n)) atTop (𝓝 1) := by
  let S n := Real.sqrt (2*a n)
  let W n := ((M n : ℝ)+1/2) / S n
  have hS (n : ℕ) : 0 < S n := by dsimp [S]; positivity [ha n]
  have hSt : Tendsto S atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hWp (n : ℕ) : 0 < W n := div_pos (by positivity) (hS n)
  have hW : Tendsto W atTop (𝓝 r) := by
    simpa only [W, S, add_div, add_zero] using hscale.add (hSt.const_div_atTop (1/2 : ℝ))
  change Tendsto (fun n => flat (a n) (M n) m / normalWindow (W n)) atTop (𝓝 1)
  rcases hr.eq_or_lt with he | hp
  · subst r
    have hsmall : Tendsto (fun n => (M n : ℝ)^2 / a n) atTop (𝓝 0) := by
      have hh := (hscale.pow 2).const_mul 2
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
      apply hh.congr
      intro n
      rw [div_pow, Real.sq_sqrt (by positivity [ha n])]
      ring
    have hN := narrow_window_normalized (d := fun _ => 0) false ha (fun _ => zero_lt_one) ht hsmall m
    simp only [flat_exterior_sum, retained, Bool.false_eq_true, ite_false] at hN
    have hleft := hN.mul (prob_zero_gaussian ha ht)
    rw [one_mul] at hleft
    have hG := normalWindow_small hWp hW
    have hh := hleft.div hG (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'
    rw [div_self (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne'] at hh
    apply hh.congr
    intro n
    change _ / (normalWindow (W n) / (2 * W n)) = _
    have hP := prob_pos (ha n) 0
    have hLen : 0 < 2*(M n : ℝ)+1 := by positivity
    have hE : 2 * W n = (2 * (M n : ℝ)+1) / S n := by dsimp [W]; ring
    rw [hE]
    change (flat (a n) (M n) m / (prob (a n) 0 * (2*(M n : ℝ)+1)) *
        (S n * prob (a n) 0)) / (normalWindow (W n) / ((2*(M n : ℝ)+1)/S n)) = _
    field_simp [hP.ne', hLen.ne', (hS n).ne', (gaussian_window_pos (hWp n)).ne']
  · have hh := (flat_gaussian_shift ha ht hp hscale m).div
      (normalWindow_finite (fun n => (hWp n).le) hp.le hW) (gaussian_window_pos hp).ne'
    simpa only [Pi.div_def, normalWindow, div_self (gaussian_window_pos hp).ne'] using hh

lemma gaussian_relative_infty {a : ℕ → ℝ} {M : ℕ → ℕ}
    (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop)
    (hscale : Tendsto (fun n => (M n : ℝ) / Real.sqrt (2*a n)) atTop atTop) (m : ℤ) :
    Tendsto (fun n => flat (a n) (M n) m / gaussianAcceptance (a n) (M n)) atTop (𝓝 1) := by
  let S n := Real.sqrt (2*a n)
  have hS (n : ℕ) : 0 < S n := by dsimp [S]; positivity [ha n]
  have hSt : Tendsto S atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hM : Tendsto M atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    exact (hscale.atTop_mul_atTop₀ hSt).congr fun n => div_mul_cancel₀ _ (hS n).ne'
  have hg (c : ℝ) (hc : 0 ≤ c) : Tendsto (fun n => ((M n : ℝ)+c)/S n) atTop atTop :=
    tendsto_atTop_mono (fun n => div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hc) (hS n).le) hscale
  have hw : Tendsto (fun n => a n / ((M n : ℝ)+1)^2) atTop (𝓝 0) := by
    have hh := (((hg 1 zero_le_one).const_div_atTop (1:ℝ)).pow 2).div_const 2
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div] at hh
    apply hh.congr
    intro n
    rw [one_div, inv_div, div_pow]
    have he : (S n)^2 = 2*a n := Real.sq_sqrt (by positivity [ha n])
    rw [he]
    ring
  simpa only [Function.comp_def, Pi.div_def, div_one, normalWindow, gaussianAcceptance, S] using (wide_flat_mass ha hM hw m).div
    (normalWindow_infty.comp (hg (1/2) (by norm_num))) one_ne_zero

/-- At every sequence of integer cutoffs and diverging positive interior
scale the flattened shifted window mass is asymptotic to the standard normal
probability of its half-unit-corrected interval. The shift is fixed. -/
theorem flat_gaussian_relative {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop)
    (M : ℕ → ℕ) (m : ℤ) :
    Tendsto (fun n => flat (a n) (M n) m / gaussianAcceptance (a n) (M n)) atTop (𝓝 1) := by
  let Z (n : ℕ) := (M n : ℝ) / Real.sqrt (2*a n)
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  by_cases hinf : Tendsto (Z ∘ σ) atTop atTop
  · exact ⟨id, gaussian_relative_infty (M := M ∘ σ) (fun n => ha (σ n)) (ht.comp hσ) hinf m⟩
  obtain ⟨C, hC⟩ := not_forall.mp (mt tendsto_atTop.mpr hinf)
  have hf : ∃ᶠ n in atTop, Z (σ n) ∈ Set.Icc 0 C := by
    apply (show ∃ᶠ n in atTop, ¬ C ≤ Z (σ n) from not_eventually.mp hC).mono
    intro n hn
    exact ⟨div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _), (lt_of_not_ge hn).le⟩
  obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq' hf
  exact ⟨φ, gaussian_relative_finite (M := M ∘ σ ∘ φ) (fun n => ha (σ (φ n)))
    ((ht.comp hσ).comp hφ.tendsto_atTop) hr.1 hlim m⟩

/-- For positive a → ∞ and arbitrary independent integer radii, the flat
quotient at a fixed shift is asymptotic to the ratio of the two Gaussian
acceptances with half-unit boundary correction. -/
theorem flat_gaussian_relative_unequal {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (ht : Tendsto a atTop atTop) (A B : ℕ → ℕ) (m : ℤ) :
    Tendsto (fun n => (flat (a n) (A n) m / flat (a n) (B n) 0) /
      (gaussianAcceptance (a n) (A n) / gaussianAcceptance (a n) (B n))) atTop (𝓝 1) := by
  have hh := (flat_gaussian_relative ha ht A m).div (flat_gaussian_relative ha ht B 0) one_ne_zero
  rw [div_one] at hh
  apply hh.congr
  intro n
  exact div_div_div_comm _ _ _ _

/-- For arbitrary independent cutoffs at diverging interior scale the
flattened quotient has a given finite limit exactly when the quotient of
Gaussian acceptances has the same limit. -/
theorem flat_gaussian_limit_iff {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ht : Tendsto a atTop atTop)
    (A B : ℕ → ℕ) (m : ℤ) (L : ℝ) :
    Tendsto (fun n => flat (a n) (A n) m / flat (a n) (B n) 0) atTop (𝓝 L) ↔
      Tendsto (fun n => gaussianAcceptance (a n) (A n) / gaussianAcceptance (a n) (B n))
        atTop (𝓝 L) := by
  let F n := flat (a n) (A n) m / flat (a n) (B n) 0
  let G n := gaussianAcceptance (a n) (A n) / gaussianAcceptance (a n) (B n)
  have h := flat_gaussian_relative_unequal ha ht A B m
  have hp (n : ℕ) (K : ℕ) : 0 < gaussianAcceptance (a n) K :=
    gaussian_window_pos (by positivity [ha n])
  have hg (n : ℕ) : G n ≠ 0 := (div_pos (hp n _) (hp n _)).ne'
  change Tendsto F atTop (𝓝 L) ↔ Tendsto G atTop (𝓝 L)
  change Tendsto (fun n => F n / G n) atTop (𝓝 1) at h
  constructor
  · intro hF
    have hh := hF.div h one_ne_zero
    rw [div_one] at hh
    apply hh.congr'
    filter_upwards [h.eventually_ne one_ne_zero] with n hn
    have hf : F n ≠ 0 := fun he => hn (by rw [he, zero_div])
    change F n / (F n / G n) = G n
    field_simp [hf, hg n]
  · intro hG
    have hh := h.mul hG
    rw [one_mul] at hh
    exact hh.congr fun n => div_mul_cancel₀ _ (hg n)

/-! ## Concentration of the retained sector weights -/

/-- Positive solution of the equation u − 1/u = x. -/
def slopeF (x : ℝ) : ℝ := (x + Real.sqrt (x^2 + 4)) / 2

lemma slopeF_pos (x : ℝ) : 0 < slopeF x := by
  have H : -x < Real.sqrt (x^2+4) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  unfold slopeF
  linarith

lemma slopeF_eq (x : ℝ) : slopeF x - (slopeF x)⁻¹ = x := by
  field_simp [(slopeF_pos x).ne']
  unfold slopeF
  nlinarith [Real.sq_sqrt (show 0 ≤ x^2+4 by positivity)]

lemma slope_diff_strict {u v : ℝ} (hu : 0 < u) (h : u < v) :
    u - u⁻¹ < v - v⁻¹ := by
  have hi := inv_anti₀ hu h.le
  linarith

lemma slopeF_strictMono : StrictMono slopeF := by
  intro x y h
  by_contra! h'
  have H : slopeF y - (slopeF y)⁻¹ ≤ slopeF x - (slopeF x)⁻¹ :=
    sub_le_sub h' (inv_anti₀ (slopeF_pos _) h')
  simp only [slopeF_eq, not_le.mpr h] at H

lemma slopeF_continuous : Continuous slopeF := by
  unfold slopeF
  fun_prop

def slopeR (t : ℝ) (j : ℤ) := besselI (j-1) (2*t) / besselI j (2*t)

lemma slopeR_pos {t : ℝ} (ht : 0 < t) (j : ℤ) : 0 < slopeR t j :=
  div_pos (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity))

lemma slope_turan {t : ℝ} (ht : 0 < t) (j : ℤ) :
    besselI (j-1) (2*t) * besselI (j+1) (2*t) ≤ (besselI j (2*t))^2 := by
  have hx : 0 < 2*t := by positivity
  have H (k : ℤ) (hk : 0 < k) :
      besselI (k-1) (2*t) * besselI (k+1) (2*t) ≤ (besselI k (2*t))^2 := by
    have h := (besselI_turan k.toNat (by omega) hx).le
    convert h using 2 <;> congr 1 <;> omega
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have h := H (-j) (by omega)
    rw [show -j-1 = -(j+1) by omega, show -j+1 = -(j-1) by omega] at h
    simpa only [LeanHEP.Topics.StrongCP.SmallVolumeConverse.besselI_neg, mul_comm] using h
  · have H0 := (T001_81.besselI_succ_lt 0 hx).le
    norm_num at H0 ⊢
    rw [show (-1:ℤ) = -(1:ℤ) by decide, LeanHEP.Topics.StrongCP.SmallVolumeConverse.besselI_neg]
    exact (mul_le_mul H0 H0 (besselI_pos_int _ hx).le (besselI_pos_int _ hx).le).trans_eq
      (sq _).symm
  · exact H j hj

lemma slopeR_mono {t : ℝ} (ht : 0 < t) : Monotone (slopeR t) := by
  apply monotone_int_of_le_succ
  intro j
  simp only [slopeR, add_sub_cancel_right]
  rw [div_le_div_iff₀ (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity))]
  simpa only [sq] using slope_turan ht j

lemma slopeR_rec {t : ℝ} (ht : 0 < t) (j : ℤ) :
    slopeR t j - (slopeR t (j+1))⁻¹ = (j:ℝ) / t := by
  have hr := besselI_recurrence_int j (by positivity : 0 < 2*t)
  rw [show 2*(j:ℝ)/(2*t) = (j:ℝ)/t by ring] at hr
  simp only [slopeR, add_sub_cancel_right, inv_div, ← sub_div, hr,
    mul_div_cancel_right₀ _ (besselI_pos_int j (by positivity : 0 < 2*t)).ne']

lemma slopeR_bounds {t : ℝ} (ht : 0 < t) (j : ℤ) :
    slopeF (((j:ℝ)-1)/t) ≤ slopeR t j ∧ slopeR t j ≤ slopeF ((j:ℝ)/t) := by
  have h₁ := slopeR_mono ht (show j-1 ≤ j by omega)
  have h₂ := inv_anti₀ (slopeR_pos ht j) (slopeR_mono ht (show j ≤ j+1 by omega))
  have hr₁ := slopeR_rec ht (j-1)
  simp only [sub_add_cancel, Int.cast_sub, Int.cast_one] at hr₁
  have hr₂ := slopeR_rec ht j
  constructor
  · by_contra! hh
    have H := slope_diff_strict (slopeR_pos ht j) hh
    rw [slopeF_eq] at H
    linarith
  · by_contra! hh
    have H := slope_diff_strict (slopeF_pos _) hh
    rw [slopeF_eq] at H
    linarith

/-- Weight of one unshifted retained summand. -/
def bridgeW (a b : ℝ) (d k : ℤ) := prob a k * exteriorWeight true b d k

lemma bridgeW_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d k : ℤ) :
    0 < bridgeW a b d k := mul_pos (prob_pos ha _) (div_pos
      (besselI_pos_int _ (by positivity)) (besselI_pos_int _ (by positivity)))

lemma bridge_ratio_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d k : ℤ) :
    bridgeW a b d (k+1) / bridgeW a b d k = slopeR b (d-k) / slopeR a (k+1) := by
  simp only [bridgeW, prob, exteriorWeight, ite_true, slopeR, add_sub_cancel_right,
    show d-(k+1) = d-k-1 by omega]
  field_simp [Real.exp_ne_zero, fun j => (besselI_pos_int j (by positivity : 0 < 2*b)).ne',
    fun j => (besselI_pos_int j (by positivity : 0 < 2*a)).ne']

theorem bridge_ratio_antitone {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℤ) :
    Antitone (fun k : ℤ => bridgeW a b d (k+1) / bridgeW a b d k) := by
  intro i j hij
  simp only [bridge_ratio_eq ha hb]
  exact div_le_div₀ (slopeR_pos hb _).le (slopeR_mono hb (by omega)) (slopeR_pos ha _)
    (slopeR_mono ha (by omega))

/-- For x > 0 the reciprocal of slopeF(x) equals ρ(2/x). -/
lemma slopeF_inv_eq_rho {x : ℝ} (hx : 0 < x) : (slopeF x)⁻¹ = rho (2/x) := by
  let r := rho (2/x)
  have hr : 0 < r := rho_pos (div_pos (by norm_num) hx)
  have h₁ := rho_sq_eq (div_pos (by norm_num : (0 : ℝ) < 2) hx)
  change r^2 + 2/(2/x) * r = 1 at h₁
  rw [show (2:ℝ)/(2/x) = x by field_simp] at h₁
  have h₂ := slopeF_eq x
  have hf := slopeF_pos x
  field_simp [hf.ne'] at h₂
  change (slopeF x)⁻¹ = r
  apply inv_injective
  rw [inv_inv]
  by_contra hne
  have hp : (slopeF x * r - 1) * (slopeF x + r) = 0 := by
    linear_combination r * h₂ + slopeF x * h₁
  rcases mul_eq_zero.mp hp with H | H
  · apply hne
    field_simp [hr.ne']
    linarith
  · linarith

lemma slopeR_tendsto {a : ℕ → ℝ} {l : ℕ → ℤ} {x : ℝ}
    (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop atTop)
    (hl : Tendsto (fun n => (l n : ℝ)/a n) atTop (𝓝 x)) :
    Tendsto (fun n => slopeR (a n) (l n)) atTop (𝓝 (slopeF x)) := by
  have H := (slopeF_continuous.tendsto x).comp (density_shifted hat hl (-1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' H ((slopeF_continuous.tendsto x).comp hl)
  · filter_upwards with n
    simpa only [Function.comp_apply, Int.cast_add, Int.cast_neg, Int.cast_sub, Int.cast_one, ← sub_eq_add_neg]
      using (slopeR_bounds (ha n) (l n)).1
  · exact .of_forall fun n => (slopeR_bounds (ha n) (l n)).2

/-- For positive a → ∞ and l/a → x with finite signed x, each fixed integer shift m gives
the limiting ratio slopeF(x)^(−m). -/
theorem signed_shift_density {a : ℕ → ℝ} {l : ℕ → ℤ} {x : ℝ}
    (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop atTop)
    (hl : Tendsto (fun n => (l n : ℝ)/a n) atTop (𝓝 x)) (m : ℤ) :
    Tendsto (fun n => besselI (l n + m) (2 * a n) / besselI (l n) (2 * a n))
      atTop (𝓝 ((slopeF x) ^ (-m))) := by
  have H (j : ℤ) : Tendsto (fun n => besselI (l n+j+1) (2*a n) / besselI (l n+j) (2*a n))
      atTop (𝓝 ((slopeF x)⁻¹)) := by
    have hh := (slopeR_tendsto ha hat (density_shifted hat hl (j+1))).inv₀ (slopeF_pos x).ne'
    simpa only [slopeR, ← add_assoc, add_sub_cancel_right, inv_div] using hh
  rw [← inv_zpow']
  cases m with
  | ofNat m => simpa using telescope_adjacent ha H 0 m
  | negSucc m =>
    have hh := (telescope_adjacent ha H (-((m+1 : ℕ) : ℤ)) (m+1)).inv₀
      (pow_ne_zero _ (inv_ne_zero (slopeF_pos x).ne'))
    rw [zpow_negSucc]
    simpa [Int.negSucc_eq, inv_div, add_assoc] using hh

/-- For a,b > 0, a → ∞, d/(a+b) → γ and l/a → x < γ, the adjacent
weight ratio at l is eventually bounded below by a constant greater than one. -/
theorem bridge_anchor_left {a b : ℕ → ℝ} {d l : ℕ → ℤ} {γ x : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop (𝓝 γ))
    (hl : Tendsto (fun n => (l n : ℝ)/a n) atTop (𝓝 x)) (h : x < γ) :
    ∃ q : ℝ, 1 < q ∧ ∀ᶠ n in atTop, q ≤
      bridgeW (a n) (b n) (d n) (l n+1) / bridgeW (a n) (b n) (d n) (l n) := by
  let δ := fun n => (d n : ℝ)/(a n + b n)
  have hδ (n : ℕ) : δ n * (a n + b n) = d n :=
    div_mul_cancel₀ _ (add_pos (ha n) (hb n)).ne'
  have hg : 1 < slopeF γ / slopeF x := (one_lt_div (slopeF_pos x)).mpr (slopeF_strictMono h)
  obtain ⟨q,hq,hq'⟩ := exists_between hg
  refine ⟨q,hq,?_⟩
  have hL := density_shifted hat hl 1
  have hQ := ((slopeF_continuous.tendsto γ).comp hd).div (slopeR_tendsto ha hat hL)
    (slopeF_pos x).ne'
  filter_upwards [hL.eventually_lt hd h, hQ.eventually (lt_mem_nhds hq')] with n hn hqn
  change (((l n + 1 : ℤ) : ℝ) / a n) < δ n at hn
  change q < slopeF (δ n) / slopeR (a n) (l n + 1) at hqn
  rw [div_lt_iff₀ (ha n), Int.cast_add, Int.cast_one] at hn
  have he : δ n ≤ (((d n-l n : ℤ) : ℝ)-1) / b n := by
    rw [le_div_iff₀ (hb n), Int.cast_sub]
    nlinarith [hδ n]
  rw [bridge_ratio_eq (ha n) (hb n)]
  exact hqn.le.trans (div_le_div_of_nonneg_right
    ((slopeF_strictMono.monotone he).trans (slopeR_bounds (hb n) (d n-l n)).1)
    (slopeR_pos (ha n) _).le)

/-- For a,b > 0, a → ∞, d/(a+b) → γ and l/a → x > γ, the adjacent
weight ratio at l is eventually bounded above by a constant less than one. -/
theorem bridge_anchor_right {a b : ℕ → ℝ} {d l : ℕ → ℤ} {γ x : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop (𝓝 γ))
    (hl : Tendsto (fun n => (l n : ℝ)/a n) atTop (𝓝 x)) (h : γ < x) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ n in atTop,
      bridgeW (a n) (b n) (d n) (l n+1) / bridgeW (a n) (b n) (d n) (l n) ≤ q := by
  let δ := fun n => (d n : ℝ)/(a n + b n)
  have hδ (n : ℕ) : δ n * (a n + b n) = d n :=
    div_mul_cancel₀ _ (add_pos (ha n) (hb n)).ne'
  have hg : slopeF γ / slopeF x < 1 := (div_lt_one (slopeF_pos x)).mpr (slopeF_strictMono h)
  obtain ⟨q,hq,hq'⟩ := exists_between hg
  refine ⟨q, (div_pos (slopeF_pos γ) (slopeF_pos x)).trans hq, hq',?_⟩
  have hQ := ((slopeF_continuous.tendsto γ).comp hd).div
    (slopeR_tendsto ha hat (density_shifted hat hl 1)) (slopeF_pos x).ne'
  filter_upwards [hd.eventually_lt hl h, hQ.eventually (gt_mem_nhds hq)] with n hn hqn
  change δ n < (l n : ℝ) / a n at hn
  change slopeF (δ n) / slopeR (a n) (l n + 1) < q at hqn
  rw [lt_div_iff₀ (ha n)] at hn
  have he : (((d n-l n : ℤ) : ℝ)) / b n ≤ δ n := by
    rw [div_le_iff₀ (hb n), Int.cast_sub]
    nlinarith [hδ n]
  rw [bridge_ratio_eq (ha n) (hb n)]
  exact (div_le_div_of_nonneg_right
    ((slopeR_bounds (hb n) (d n-l n)).2.trans (slopeF_strictMono.monotone he))
    (slopeR_pos (ha n) _).le).trans hqn.le

/-- For a,b > 0, a → ∞ and d/(a+b) → +∞, the adjacent weight ratio at l
tends to +∞ whenever l/a has a finite limit. -/
theorem bridge_anchor_infinite {a b : ℕ → ℝ} {d l : ℕ → ℤ} {x : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop atTop)
    (hl : Tendsto (fun n => (l n : ℝ)/a n) atTop (𝓝 x)) :
    Tendsto (fun n => bridgeW (a n) (b n) (d n) (l n+1) /
      bridgeW (a n) (b n) (d n) (l n)) atTop atTop := by
  let δ := fun n => (d n : ℝ)/(a n + b n)
  have hδ (n : ℕ) : δ n * (a n+b n) = d n :=
    div_mul_cancel₀ _ (add_pos (ha n) (hb n)).ne'
  have hL := density_shifted hat hl 1
  have hR := slopeR_tendsto ha hat hL
  have hC : 0 < slopeF x + 1 := by linarith [slopeF_pos x]
  apply tendsto_atTop_mono' _ _ (hd.atTop_div_const (show 0 < 2*(slopeF x+1) by positivity))
  filter_upwards [hd.eventually_ge_atTop (x+1), hL.eventually (gt_mem_nhds (lt_add_one x)),
    hR.eventually (gt_mem_nhds (lt_add_one (slopeF x)))] with n hd' hl' hr
  change x+1 ≤ δ n at hd'
  change (((l n+1 : ℤ) : ℝ)/a n) < x+1 at hl'
  have hh := (div_lt_iff₀ (ha n)).mp (hl'.trans_le hd')
  push_cast at hh
  have he : δ n ≤ (((d n-l n : ℤ) : ℝ)-1) / b n := by
    rw [le_div_iff₀ (hb n), Int.cast_sub]
    nlinarith [hδ n]
  have hF : δ n / 2 ≤ slopeF (δ n) := by
    unfold slopeF
    linarith [Real.sqrt_nonneg ((δ n)^2+4)]
  change δ n / (2*(slopeF x+1)) ≤ _
  rw [← div_div, bridge_ratio_eq (ha n) (hb n)]
  exact div_le_div₀ (slopeR_pos (hb n) _).le
    (hF.trans ((slopeF_strictMono.monotone he).trans (slopeR_bounds (hb n) (d n-l n)).1))
    (slopeR_pos (ha n) _) hr.le

lemma critical_up (w : ℤ → ℝ) {r : ℝ} (hr : 0 ≤ r) (j k : ℤ)
    (hs : ∀ i ≤ j, w i ≤ r * w (i+1)) (D : ℕ) (hk : k + D ≤ j) :
    w k ≤ r^D * w (k+D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h := ih (by omega)
    have hnext := mul_le_mul_of_nonneg_left (hs (k+D) (by omega)) (pow_nonneg hr D)
    convert h.trans hnext using 1
    push_cast
    ring_nf

lemma critical_down (w : ℤ → ℝ) {r : ℝ} (hr : 0 ≤ r) (j k : ℤ)
    (hs : ∀ i ≥ j, w (i+1) ≤ r * w i) (D : ℕ) (hk : j ≤ k - D) :
    w k ≤ r^D * w (k-D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h := ih (by omega)
    have hnext := hs (k-D-1) (by omega)
    rw [sub_add_cancel] at hnext
    have hh := h.trans (mul_le_mul_of_nonneg_left hnext (pow_nonneg hr D))
    convert hh using 1
    push_cast
    ring_nf

lemma critical_shift_bound (S U : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ i, 0 < w i)
    (t : ℤ) (r : ℝ) (hr : 0 ≤ r) (hm : ∀ k ∈ S, k+t ∈ U)
    (hs : ∀ k ∈ S, w k ≤ r * w (k+t)) (hU : U.Nonempty) :
    (∑ k ∈ S, w k) / (∑ k ∈ U, w k) ≤ r := by
  apply (div_le_iff₀ (Finset.sum_pos (fun i _ => hw i) hU)).2
  calc
    _ ≤ ∑ k ∈ S, r * w (k+t) := Finset.sum_le_sum hs
    _ = r * ∑ k ∈ S.image (fun k => k+t), w k := by
      rw [Finset.mul_sum, Finset.sum_image]
      intro i _ j _ hij
      exact add_right_cancel hij
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hr
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; exact (hw _).le)
      intro i hi
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      exact hm k hk


lemma critical_geo_zero {s : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hs : ∀ n, 0 ≤ s n) (hb : ∀ D : ℕ, ∀ᶠ n in atTop, s n ≤ r^D) :
    Tendsto s atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb'
    exact Filter.Eventually.of_forall (fun n => hb'.trans_le (hs n))
  · intro b hb'
    obtain ⟨D, hD⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually
      (gt_mem_nhds hb')).exists
    exact (hb D).mono fun n hn => hn.trans_lt hD

lemma critical_left_tail {W : ℕ → ℤ → ℝ} {a : ℕ → ℝ} {M : ℕ → ℕ}
    {L x t q : ℝ} {l : ℕ → ℤ} (hW : ∀ n k, 0 < W n k)
    (hmono : ∀ n, Antitone (fun k : ℤ => W n (k+1)/W n k))
    (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop atTop)
    (hM : Tendsto (fun n => (M n : ℝ)/a n) atTop (𝓝 L))
    (hl : Tendsto (fun n => (l n : ℝ)/a n) atTop (𝓝 x))
    (htx : t < x) (hxL : x < L) (hq : 1 < q)
    (hs : ∀ᶠ n in atTop, q ≤ W n (l n+1)/W n (l n)) :
    Tendsto (fun n => (∑ k ∈ (sectorWindow (M n)).filter (fun k : ℤ => (k:ℝ)/a n ≤ t), W n k) /
      (∑ k ∈ sectorWindow (M n), W n k)) atTop (𝓝 0) := by
  have hqp : 0 < q := zero_lt_one.trans hq
  apply critical_geo_zero (inv_nonneg.mpr hqp.le) ((inv_lt_one₀ hqp).mpr hq)
  · intro n
    exact div_nonneg (Finset.sum_nonneg fun k _ => (hW n k).le)
      (Finset.sum_nonneg fun k _ => (hW n k).le)
  intro D
  have hd : Tendsto (fun n => (D:ℝ)/a n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hat).const_mul (D:ℝ)
  have htD : Tendsto (fun n => t + (D:ℝ)/a n) atTop (𝓝 t) := by
    simpa using hd.const_add t
  filter_upwards [htD.eventually_lt hl htx, hl.eventually_lt hM hxL, hs] with n hgap hinside hs
  have hanchor : l n ≤ (M n : ℤ) := by
    exact_mod_cast (div_le_div_iff_of_pos_right (ha n)).mp hinside.le
  have hshift (k : ℤ) (hk : (k:ℝ)/a n ≤ t) : k + D ≤ l n := by
    have hh : ((k:ℝ) + D)/a n ≤ (l n : ℝ)/a n := by rw [add_div]; linarith
    exact_mod_cast (div_le_div_iff_of_pos_right (ha n)).mp hh
  apply critical_shift_bound _ _ _ (hW n) (D : ℤ) _ (by positivity)
  · intro k hk
    obtain ⟨hw, ht⟩ := Finset.mem_filter.mp hk
    have hw' := Finset.mem_Icc.mp hw
    have := hshift k ht
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    apply critical_up _ (inv_nonneg.mpr hqp.le) (l n) k _ D (hshift k (Finset.mem_filter.mp hk).2)
    intro i hi
    have hh := (le_div_iff₀ (hW n i)).mp (hs.trans (hmono n hi))
    calc
      W n i = q⁻¹ * (q * W n i) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hqp.le)
  · exact ⟨0, by simp [sectorWindow]⟩


lemma critical_right_tail {W : ℕ → ℤ → ℝ} {a : ℕ → ℝ} {M : ℕ → ℕ}
    {x t q : ℝ} {l : ℕ → ℤ} (hW : ∀ n k, 0 < W n k)
    (hmono : ∀ n, Antitone (fun k : ℤ => W n (k+1)/W n k))
    (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop atTop)
    (hl : Tendsto (fun n => (l n : ℝ)/a n) atTop (𝓝 x)) (hln : ∀ n, 0 ≤ l n)
    (hxt : x < t) (hqp : 0 < q) (hq : q < 1)
    (hs : ∀ᶠ n in atTop, W n (l n+1)/W n (l n) ≤ q) :
    Tendsto (fun n => (∑ k ∈ (sectorWindow (M n)).filter (fun k : ℤ => t ≤ (k:ℝ)/a n), W n k) /
      (∑ k ∈ sectorWindow (M n), W n k)) atTop (𝓝 0) := by
  apply critical_geo_zero hqp.le hq
  · intro n
    exact div_nonneg (Finset.sum_nonneg fun k _ => (hW n k).le)
      (Finset.sum_nonneg fun k _ => (hW n k).le)
  intro D
  have hd : Tendsto (fun n => (D:ℝ)/a n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hat).const_mul (D:ℝ)
  have htD : Tendsto (fun n => (l n : ℝ)/a n + (D:ℝ)/a n) atTop (𝓝 x) := by
    simpa using hl.add hd
  filter_upwards [htD.eventually (gt_mem_nhds hxt), hs] with n hgap hs
  have hshift (k : ℤ) (hk : t ≤ (k:ℝ)/a n) : l n ≤ k - D := by
    have hh : (l n : ℝ)/a n ≤ ((k:ℝ) - D)/a n := by rw [sub_div]; linarith
    exact_mod_cast (div_le_div_iff_of_pos_right (ha n)).mp hh
  apply critical_shift_bound _ _ _ (hW n) (-(D : ℤ)) _ (by positivity)
  · intro k hk
    obtain ⟨hw, ht⟩ := Finset.mem_filter.mp hk
    have hw' := Finset.mem_Icc.mp hw
    have := hshift k ht
    have := hln n
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk
    rw [← sub_eq_add_neg]
    apply critical_down _ hqp.le (l n) k _ D (hshift k (Finset.mem_filter.mp hk).2)
    intro i hi
    exact (div_le_iff₀ (hW n i)).mp ((hmono n hi).trans hs)
  · exact ⟨0, by simp [sectorWindow]⟩


/-- Strictly separated left and right ratio estimates localize a positive
log-concave array in a symmetric window whose radius grows linearly with
the scale. The right estimate is needed only for an interior peak. -/
theorem critical_window_concentrates {W : ℕ → ℤ → ℝ} {a : ℕ → ℝ} {M : ℕ → ℕ}
    {L g : ℝ} (hW : ∀ n k, 0 < W n k)
    (hmono : ∀ n, Antitone (fun k : ℤ => W n (k+1)/W n k))
    (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop atTop)
    (hM : Tendsto (fun n => (M n : ℝ)/a n) atTop (𝓝 L)) (hL : 0 < L) (hg : 0 < g)
    (hleft : ∀ x : ℝ, 0 < x → x < g → ∀ l : ℕ → ℤ,
      Tendsto (fun n => (l n : ℝ)/a n) atTop (𝓝 x) →
      ∃ q : ℝ, 1 < q ∧ ∀ᶠ n in atTop, q ≤ W n (l n+1)/W n (l n))
    (hright : g < L → ∀ x : ℝ, g < x → ∀ l : ℕ → ℤ,
      Tendsto (fun n => (l n : ℝ)/a n) atTop (𝓝 x) →
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ n in atTop, W n (l n+1)/W n (l n) ≤ q)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (∑ k ∈ (sectorWindow (M n)).filter
        (fun k : ℤ => ε ≤ |(k:ℝ)/a n-min L g|), W n k) /
      (∑ k ∈ sectorWindow (M n), W n k)) atTop (𝓝 0) := by
  let c := min L g
  have hc : 0 < c := lt_min hL hg
  have hcg : c ≤ g := min_le_right _ _
  have hcL : c ≤ L := min_le_left _ _
  let cut (x : ℝ) (n : ℕ) : ℤ := ⌊x * a n⌋₊
  have hcut (x : ℝ) (hx : 0 ≤ x) :
      Tendsto (fun n => (cut x n : ℝ)/a n) atTop (𝓝 x) := by
    simpa [cut, Function.comp_def] using (tendsto_nat_floor_mul_div_atTop hx).comp hat
  let U (n : ℕ) := sectorWindow (M n)
  let A (n : ℕ) := (U n).filter (fun k : ℤ => (k:ℝ)/a n ≤ c - ε)
  let B (n : ℕ) := (U n).filter (fun k : ℤ => c + ε ≤ (k:ℝ)/a n)
  let Z (n : ℕ) := ∑ k ∈ U n, W n k
  have hA : Tendsto (fun n => (∑ k ∈ A n, W n k)/Z n) atTop (𝓝 0) := by
    obtain ⟨x, htx, hxc⟩ := exists_between (max_lt hc (sub_lt_self c he))
    have hx : 0 < x := (le_max_left _ _).trans_lt htx
    obtain ⟨q, hq, hs⟩ := hleft x hx (hxc.trans_le hcg) (cut x) (hcut x hx.le)
    exact critical_left_tail hW hmono ha hat hM (hcut x hx.le)
      ((le_max_right _ _).trans_lt htx) (hxc.trans_le hcL) hq hs
  have hB : Tendsto (fun n => (∑ k ∈ B n, W n k)/Z n) atTop (𝓝 0) := by
    by_cases h : g < L
    · have hgc : c = g := min_eq_right h.le
      obtain ⟨x, hgx, hxt⟩ := exists_between (show g < c + ε by linarith)
      have hx := hg.trans hgx
      obtain ⟨q, hqp, hq, hs⟩ := hright h x hgx (cut x) (hcut x hx.le)
      exact critical_right_tail hW hmono ha hat (hcut x hx.le) (fun n => Int.natCast_nonneg _)
        hxt hqp hq hs
    · have hc' : c = L := min_eq_left (le_of_not_gt h)
      apply tendsto_const_nhds.congr'
      filter_upwards [hM.eventually (gt_mem_nhds (show L < c+ε by linarith))] with n hn
      have hb : B n = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨hm, hk⟩ := Finset.mem_filter.mp hk
        have hkm := (Finset.mem_Icc.mp hm).2
        have hkr : (k : ℝ) ≤ M n := by exact_mod_cast hkm
        have := div_le_div_of_nonneg_right hkr (ha n).le
        linarith
      simp [hb]
  have hsum := hA.add hB
  rw [zero_add] at hsum
  apply hsum.congr
  intro n
  have heq : (U n).filter (fun k : ℤ => ε ≤ |(k:ℝ)/a n-c|) = A n ∪ B n := by
    ext k
    simp only [A, B, Finset.mem_filter, Finset.mem_union, abs_eq_max_neg, le_max_iff]
    constructor
    · rintro ⟨hk, h | h⟩
      · exact Or.inr ⟨hk, by linarith⟩
      · exact Or.inl ⟨hk, by linarith⟩
    · rintro (⟨hk, h⟩ | ⟨hk, h⟩)
      · exact ⟨hk, Or.inr (by linarith)⟩
      · exact ⟨hk, Or.inl (by linarith)⟩
  have hdis : Disjoint (A n) (B n) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'
    have h₁ := (Finset.mem_filter.mp hk).2
    have h₂ := (Finset.mem_filter.mp hk').2
    linarith
  change _ = (∑ k ∈ (U n).filter (fun k : ℤ => ε ≤ |(k:ℝ)/a n-c|), W n k)/Z n
  rw [heq, Finset.sum_union hdis, add_div]

lemma uniform_local_from_sequences (z v : ℕ → ℤ → ℝ) (u L : ℝ)
    (hseq : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ k : ℕ → ℤ,
      Tendsto (fun j => z (φ j) (k j)) atTop (𝓝 u) →
      Tendsto (fun j => v (φ j) (k j)) atTop (𝓝 L)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ k, |z n k - u| < δ → |v n k - L| < ε := by
  by_contra hn
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hex (j : ℕ) : ∃ n ≥ j, ∃ k, |z n k-u| < r j ∧ ε ≤ |v n k-L| := by
    have H : ¬ (∀ᶠ n in atTop, ∀ k, |z n k-u| < r j → |v n k-L| < ε) :=
      fun h => hn ⟨_, hr j, h⟩
    obtain ⟨n, hn', h⟩ := frequently_atTop.mp (not_eventually.mp H) j
    push Not at h
    exact ⟨n, hn', h⟩
  choose φ hφ k hk hv using hex
  have htφ : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have ht : Tendsto (fun j => z (φ j) (k j)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun j => norm_nonneg _) (fun j => (Real.norm_eq_abs _).le.trans (hk j).le)
    exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop 1
  obtain ⟨j,hj⟩ := ((Metric.tendsto_nhds.mp (hseq φ htφ k ht)) ε he).exists
  exact (not_lt.mpr (hv j)) (by simpa only [Real.dist_eq] using hj)

lemma finite_average_error (S : Finset ℤ) (w v z : ℤ → ℝ) (u L e C δ : ℝ)
    (hw : ∀ k, 0 < w k) (hS : S.Nonempty) (he : 0 ≤ e)
    (hnear : ∀ k, |z k-u| < δ → |v k-L| ≤ e) (hbound : ∀ k ∈ S, |v k-L| ≤ C) :
    |(∑ k ∈ S, w k * v k)/(∑ k ∈ S, w k) - L| ≤ e +
      C * ((∑ k ∈ S.filter (fun k => δ ≤ |z k-u|), w k)/(∑ k ∈ S, w k)) := by
  have hD := Finset.sum_pos (fun k (_ : k ∈ S) => hw k) hS
  have hid : (∑ k ∈ S, w k * v k)/(∑ k ∈ S, w k) - L =
      (∑ k ∈ S, w k * (v k-L))/(∑ k ∈ S, w k) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_div, mul_div_cancel_left₀ _ hD.ne']
  rw [hid, abs_div, abs_of_pos hD, div_le_iff₀ hD, add_mul, mul_assoc,
    div_mul_cancel₀ _ hD.ne', Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [abs_mul, abs_of_pos (hw k)]
  split_ifs with h
  · have := mul_le_mul_of_nonneg_left (hbound k hk) (hw k).le
    nlinarith [mul_nonneg he (hw k).le]
  · have := mul_le_mul_of_nonneg_left (hnear k (lt_of_not_ge h)) (hw k).le
    linarith [mul_comm e (w k)]

/-- A uniformly bounded observable with a common local limit has that same
limit in the window average when the normalized mass concentrates there. -/
theorem window_average_of_concentration (W v z : ℕ → ℤ → ℝ) (M : ℕ → ℕ)
    (u L C : ℝ) (hw : ∀ n k, 0 < W n k)
    (hbound : ∀ᶠ n in atTop, ∀ k ∈ sectorWindow (M n), |v n k-L| ≤ C)
    (hseq : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ k : ℕ → ℤ,
      Tendsto (fun j => z (φ j) (k j)) atTop (𝓝 u) →
      Tendsto (fun j => v (φ j) (k j)) atTop (𝓝 L))
    (hconc : ∀ δ > 0, Tendsto (fun n =>
      (∑ k ∈ (sectorWindow (M n)).filter (fun k => δ ≤ |z n k-u|), W n k) /
        (∑ k ∈ sectorWindow (M n), W n k)) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ k ∈ sectorWindow (M n), W n k * v n k) /
      (∑ k ∈ sectorWindow (M n), W n k)) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,hlocal⟩ := uniform_local_from_sequences z v u L hseq (half_pos he)
  have hsmall := ((hconc δ hd).const_mul C).eventually_lt_const
    (by simpa using half_pos he : C * 0 < ε/2)
  filter_upwards [hlocal, hsmall, hbound] with n hn hs hb
  have H := finite_average_error (sectorWindow (M n)) (W n) (v n) (z n) u L (ε/2) C δ
    (hw n) ⟨0, by simp [sectorWindow]⟩ (half_pos he).le (fun k hk => (hn k hk).le) hb
  rw [Real.dist_eq]
  exact H.trans_lt (by linarith)

lemma bounded_shift_observable {a : ℕ → ℝ} {M : ℕ → ℕ} {width : ℝ}
    (ha : ∀ n, 0 < a n) (hat : Tendsto a atTop atTop)
    (hM : Tendsto (fun n => (M n : ℝ) / a n) atTop (𝓝 width)) (m : ℤ) (L : ℝ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ k ∈ sectorWindow (M n),
      |besselI (k+m) (2*a n) / besselI k (2*a n) - L| ≤ C := by
  refine ⟨(width+3)^m.natAbs + |1-L|, ?_⟩
  filter_upwards [hM.eventually_lt_const (show width < width+1 by linarith),
    (hat.const_div_atTop |(m : ℝ)|).eventually_lt_const (by norm_num : (0 : ℝ)<1)] with n h hn
  intro k hk
  have hkM : |k| ≤ (M n : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
  have hkR : |(k:ℝ)| ≤ (M n : ℝ) := by exact_mod_cast hkM
  have hcost := shift_bound (ha n) k m
  unfold shiftCost at hcost
  push_cast at hcost
  have eqn : 2 * ((|(k : ℝ)| + |(m : ℝ)|) / (2*a n)) = |(k : ℝ)|/a n + |(m : ℝ)|/a n := by ring
  rw [eqn] at hcost
  have upper : 1 + (|(k : ℝ)| / a n + |(m : ℝ)| / a n) ≤ width+3 := by
    linarith [div_le_div_of_nonneg_right hkR (ha n).le]
  have han := ha n
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (|(k : ℝ)| / a n + |(m : ℝ)| / a n))
    upper m.natAbs
  exact (abs_sub_le _ 1 L).trans (by linarith)

/- Critical retained-ratio limits. -/

lemma retained_eq_bridge_shift {a : ℝ} (ha : 0 < a) (b : ℝ) (M : ℕ) (d m : ℤ) :
    retained true a b M d m = ∑ k ∈ sectorWindow M, bridgeW a b d k *
      (besselI (k+m) (2*a) / besselI k (2*a)) := by
  rw [retained_as_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold bridgeW prob
  field_simp [(besselI_pos_int k (show 0 < 2*a by positivity)).ne']

lemma critical_retained_of_concentration {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    {L u : ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hM : Tendsto (fun n => (M n : ℝ)/a n) atTop (𝓝 L)) (m : ℤ)
    (hc : ∀ δ > 0, Tendsto (fun n => (∑ k ∈ (sectorWindow (M n)).filter
        (fun k : ℤ => δ ≤ |(k:ℝ)/a n-u|), bridgeW (a n) (b n) (d n) k) /
      (∑ k ∈ sectorWindow (M n), bridgeW (a n) (b n) (d n) k)) atTop (𝓝 0)) :
    Tendsto (fun n => unequalRatio true (a n) (b n) (M n) (M n) (d n) m)
      atTop (𝓝 (slopeF u ^ (-m))) := by
  obtain ⟨C, hC⟩ := bounded_shift_observable ha hat hM m (slopeF u ^ (-m))
  have H := window_average_of_concentration (fun n => bridgeW (a n) (b n) (d n))
    (fun n k => besselI (k+m) (2*a n) / besselI k (2*a n)) (fun n k => (k:ℝ)/a n)
    M u (slopeF u ^ (-m)) C (fun n => bridgeW_pos (ha n) (hb n) (d n)) hC
    (fun φ hφ k hk => signed_shift_density (fun j => ha (φ j)) (hat.comp hφ) hk m) hc
  refine H.congr fun n => ?_
  unfold unequalRatio
  rw [retained_eq_bridge_shift (ha n), retained_as_sum true]
  simp only [add_zero, bridgeW]

/-- For a,b > 0, a → ∞, M/a → L > 0 finite and d/(a+b) → γ > 0 finite,
the retained coefficient at fixed m tends to F(min(L,γ))^(−m), where F is slopeF. -/
theorem critical_retained_finite_density {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    {L γ : ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hM : Tendsto (fun n => (M n : ℝ)/a n) atTop (𝓝 L)) (hL : 0 < L) (hg : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop (𝓝 γ)) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) (M n) (M n) (d n) m)
      atTop (𝓝 (slopeF (min L γ) ^ (-m))) := by
  apply critical_retained_of_concentration ha hb hat hM
  intro δ hδ
  exact critical_window_concentrates (fun n => bridgeW_pos (ha n) (hb n) (d n))
    (fun n => bridge_ratio_antitone (ha n) (hb n) (d n)) ha hat hM hL hg
    (fun _ _ h _ hl => bridge_anchor_left ha hb hat hd hl h)
    (fun _ _ h _ hl => bridge_anchor_right ha hb hat hd hl h) hδ

/-- For a,b > 0, a → ∞, M/a → L > 0 finite and d/(a+b) → +∞,
the retained coefficient at fixed m tends to F(L)^(−m), where F is slopeF. -/
theorem critical_retained_infinite_density {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    {L : ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hM : Tendsto (fun n => (M n : ℝ)/a n) atTop (𝓝 L)) (hL : 0 < L)
    (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop atTop) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) (M n) (M n) (d n) m)
      atTop (𝓝 (slopeF L ^ (-m))) := by
  apply critical_retained_of_concentration ha hb hat hM
  intro δ hδ
  simpa only [min_self] using critical_window_concentrates
    (fun n => bridgeW_pos (ha n) (hb n) (d n))
    (fun n => bridge_ratio_antitone (ha n) (hb n) (d n)) ha hat hM hL hL
    (fun _ _ _ _ hl => ⟨2, by norm_num, (bridge_anchor_infinite ha hb hat hd hl).eventually_ge_atTop 2⟩)
    (fun h => (lt_irrefl L h).elim) hδ

/-- For a,b > 0, a → ∞, M/a → L > 0 finite and d/(a+b) → γ > 0 finite,
the retained error at each fixed nonzero shift vanishes exactly when γ ≤ L. -/
theorem critical_retained_exact_iff {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    {L γ : ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hM : Tendsto (fun n => (M n : ℝ)/a n) atTop (𝓝 L)) (hL : 0 < L) (hg : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop (𝓝 γ)) {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun n => unequalRatio true (a n) (b n) (M n) (M n) (d n) m -
      mass (a n) (b n) (d n) m) atTop (𝓝 0) ↔ γ ≤ L := by
  have ht : Tendsto (fun n => a n+b n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (hb n).le) hat
  have hfull := signed_shift_density (fun n => add_pos (ha n) (hb n)) ht hd m
  have hdiff := (critical_retained_finite_density ha hb hat hM hL hg hd m).sub hfull
  change Tendsto (fun n => unequalRatio true (a n) (b n) (M n) (M n) (d n) m -
    mass (a n) (b n) (d n) m) _ _ at hdiff
  constructor
  · intro h
    have hh := sub_eq_zero.mp (tendsto_nhds_unique hdiff h)
    have hbase := (zpow_left_inj₀ (slopeF_pos (min L γ)).le (slopeF_pos γ).le (neg_ne_zero.mpr hm)).mp hh
    exact min_eq_right_iff.mp (slopeF_strictMono.injective hbase)
  · intro h
    simpa only [min_eq_right h, sub_self] using hdiff

/-- For a,b > 0, a → ∞, M/a → L > 0 finite and d/(a+b) → γ > 0 finite,
the finite-family error tends to the displayed sum, including cancellations
for particular coefficients and phases. -/
theorem critical_retained_family_error {ι : Type*} (s : Finset ι) (C : ι → ℂ) (m : ι → ℤ)
    (c : ℂ) {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ} {L γ : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hM : Tendsto (fun n => (M n : ℝ)/a n) atTop (𝓝 L)) (hL : 0 < L) (hg : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop (𝓝 γ)) :
    Tendsto (fun n => approxRatio true s C m c (d n) (a n) (b n) (M n) -
      localRatio s C m c (d n) (a n) (b n)) atTop
      (𝓝 (∑ r ∈ s, C r * c ^ m r * ((slopeF (min L γ) ^ (-m r) - slopeF γ ^ (-m r) : ℝ) : ℂ))) := by
  have ht := tendsto_atTop_mono (fun n => le_add_of_nonneg_right (a := a n) (hb n).le) hat
  have hfull (j : ℤ) := signed_shift_density (fun n => add_pos (ha n) (hb n)) ht hd j
  simp only [approxRatio, localRatio_eq_neumann, ← Finset.sum_sub_distrib]
  refine tendsto_finsetSum _ fun r _ => ?_
  have he := (critical_retained_finite_density ha hb hat hM hL hg hd (m r)).sub (hfull (m r))
  have h := ((Complex.continuous_ofReal.tendsto _).comp he).const_mul (C r * c ^ m r)
  simpa only [Function.comp_def, unequalRatio, mass, Complex.ofReal_sub, mul_sub] using h

/-- The limiting exterior mass of a fixed symmetric window, measured relative
to the exterior mass at the central sector. -/
def fixedTiltSum (s : ℝ) (M : ℕ) : ℝ := ∑ k ∈ sectorWindow M, (slopeF s) ^ k

lemma fixedTiltSum_pos (s : ℝ) (M : ℕ) : 0 < fixedTiltSum s M :=
  Finset.sum_pos (fun _ _ => zpow_pos (slopeF_pos _) _) ⟨0, by simp [sectorWindow]⟩

lemma fixedTiltSum_strictMono (s : ℝ) : StrictMono (fixedTiltSum s) := by
  intro A B h
  have hb : (B : ℤ) ∈ sectorWindow B \ sectorWindow A := by
    simp only [Finset.mem_sdiff, sectorWindow, Finset.mem_Icc]
    omega
  have hp := Finset.sum_pos (s := sectorWindow B \ sectorWindow A)
    (f := fun k : ℤ => (slopeF s)^k) (fun _ _ => zpow_pos (slopeF_pos s) _) ⟨_, hb⟩
  rw [← difference_of_windows h.le] at hp
  exact sub_pos.mp hp

/-- At diverging interior and exterior scales with finite signed exterior
density, the quotient for two fixed radii tends to the ratio of their
geometrically weighted sector sums for every fixed signed shift. -/
theorem fixed_unequal_signed_tilt {a b : ℕ → ℝ} {d : ℕ → ℤ} {s : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hbt : Tendsto b atTop atTop) (hd : Tendsto (fun n => (d n : ℝ)/b n) atTop (𝓝 s))
    (A B : ℕ) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) A B (d n) m) atTop
      (𝓝 (fixedTiltSum s A / fixedTiltSum s B)) := by
  have hM (M : ℕ) : Tendsto (fun n => exteriorSum true (b n) M (d n) /
      exteriorWeight true (b n) (d n) 0) atTop (𝓝 (fixedTiltSum s M)) := by
    unfold exteriorSum fixedTiltSum
    simp only [Finset.sum_div]
    refine tendsto_finsetSum _ fun k _ => ?_
    have h := signed_shift_density hb hbt hd (-k)
    rw [neg_neg] at h
    apply h.congr
    intro n
    simp only [exteriorWeight, ite_true, neg_zero, add_zero, div_div_div_cancel_right₀
      (besselI_pos_int 0 (by linarith [hb n] : 0 < 2 * b n)).ne', sub_eq_add_neg]
  apply fixed_unequal_of_exterior_limit true ha hb hat A B m
  have h := (hM A).div (hM B) (fixedTiltSum_pos s B).ne'
  exact h.congr fun n => div_div_div_cancel_right₀ (exterior_pos true (hb n) (d n) 0).ne' _ _

/-- For positive a,b → ∞ and d/b tending to a finite signed density,
the retained quotient at fixed radii and fixed shift tends to one exactly
when the two radii are equal. -/
theorem fixed_unequal_signed_tilt_one_iff {a b : ℕ → ℝ} {d : ℕ → ℤ} {s : ℝ}
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hat : Tendsto a atTop atTop)
    (hbt : Tendsto b atTop atTop) (hd : Tendsto (fun n => (d n : ℝ)/b n) atTop (𝓝 s))
    (A B : ℕ) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) A B (d n) m) atTop (𝓝 1) ↔ A = B := by
  have H := fixed_unequal_signed_tilt ha hb hat hbt hd A B m
  constructor
  · intro h
    exact (fixedTiltSum_strictMono s).injective
      ((div_eq_one_iff_eq (fixedTiltSum_pos s B).ne').mp (tendsto_nhds_unique H h))
  · rintro rfl
    simpa only [div_self (fixedTiltSum_pos s A).ne'] using H

/- Growing-radius cluster criterion. -/

lemma growing_finite_radius_limit {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    {L γ : ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n) (hM : Tendsto M atTop atTop)
    (hL : Tendsto (fun n => (M n : ℝ)/a n) atTop (𝓝 L)) (hg : 0 < γ)
    (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop (𝓝 γ)) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) (M n) (M n) (d n) m)
      atTop (𝓝 (slopeF (min L γ) ^ (-m))) := by
  have hn : 0 ≤ L := ge_of_tendsto hL (.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (ha n).le)
  have hc : 0 < L+1 := by linarith
  have hat : Tendsto a atTop atTop := by
    apply tendsto_atTop_mono' _ _
      ((tendsto_natCast_atTop_atTop.comp hM).atTop_div_const hc)
    filter_upwards [hL.eventually_lt_const (lt_add_one L)] with n h
    change (M n : ℝ)/(L+1) ≤ a n
    exact (div_le_iff₀ hc).mpr (by linarith [(div_lt_iff₀ (ha n)).mp h])
  rcases hn.eq_or_lt with h | h
  · subst L
    have hh := hL.add (hat.const_div_atTop (1:ℝ))
    have hz : Tendsto (fun n => ((M n : ℝ)+1)/a n) atTop (𝓝 0) := by
      simpa only [add_div, zero_add] using hh
    have hp : ∀ᶠ n in atTop, ((M n : ℝ)+1)/a n ∈ Set.Ioi 0 :=
      .of_forall fun n => div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) (ha n)
    have hi := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, hp⟩)
    have hna : Tendsto (fun n => a n / ((M n : ℝ)+1)) atTop atTop := by
      simpa only [Function.comp_def, inv_div] using hi
    have hh := retained_narrow_tendsto (d := d) true ha hb hna m
    have h0 : slopeF 0 = 1 := by
      norm_num [slopeF]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_nonneg (4:ℝ)]
    simpa only [unequalRatio, min_eq_left hg.le, h0, one_zpow] using hh
  · exact critical_retained_finite_density ha hb hat hL h hg hd m

/-- For positive a,b with a+b → ∞, d/(a+b) → γ > 0 and M → ∞, the common-window error at a
fixed nonzero shift vanishes exactly when every finite subsequential limit of M/a is
at least γ. -/
theorem growing_retained_exact_iff_clusters {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    {γ : ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hM : Tendsto M atTop atTop) (ht : Tendsto (fun n => a n+b n) atTop atTop)
    (hg : 0 < γ) (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop (𝓝 γ))
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun n => unequalRatio true (a n) (b n) (M n) (M n) (d n) m -
      mass (a n) (b n) (d n) m) atTop (𝓝 0) ↔
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ L : ℝ,
      Tendsto (fun n => (M (φ n) : ℝ)/a (φ n)) atTop (𝓝 L) → γ ≤ L := by
  let R (n : ℕ) := (M n : ℝ)/a n
  let E (n : ℕ) := unequalRatio true (a n) (b n) (M n) (M n) (d n) m - mass (a n) (b n) (d n) m
  have hfull (j : ℤ) : Tendsto (fun n => mass (a n) (b n) (d n) j) atTop (𝓝 (slopeF γ ^ (-j))) :=
    signed_shift_density (fun n => add_pos (ha n) (hb n)) ht hd j
  have hfinite (φ : ℕ → ℕ) (hφ : StrictMono φ) (L : ℝ)
      (hL : Tendsto (R ∘ φ) atTop (𝓝 L)) : Tendsto (E ∘ φ) atTop
        (𝓝 (slopeF (min L γ) ^ (-m) - slopeF γ ^ (-m))) :=
    (growing_finite_radius_limit (fun n => ha (φ n)) (fun n => hb (φ n))
      (hM.comp hφ.tendsto_atTop) hL hg (hd.comp hφ.tendsto_atTop) m).sub ((hfull m).comp hφ.tendsto_atTop)
  constructor
  · intro h φ hφ L hL
    have hz : slopeF (min L γ) ^ (-m) - slopeF γ ^ (-m) = 0 :=
      tendsto_nhds_unique (hfinite φ hφ L hL) (h.comp hφ.tendsto_atTop)
    have hbase := (zpow_left_inj₀ (slopeF_pos (min L γ)).le (slopeF_pos γ).le
      (neg_ne_zero.mpr hm)).mp (sub_eq_zero.mp hz)
    exact min_eq_right_iff.mp (slopeF_strictMono.injective hbase)
  · intro h
    change Tendsto E atTop (𝓝 0)
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    by_contra hn
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    by_cases hinfty : Tendsto (R ∘ φ) atTop atTop
    · have hplus : Tendsto (fun n => ((M (φ n) : ℝ)+1)/a (φ n)) atTop atTop := by
        apply tendsto_atTop_mono _ hinfty
        intro n
        apply div_le_div_of_nonneg_right _ (ha _).le
        linarith
      have hsmall : Tendsto (fun n => a (φ n)/((M (φ n) : ℝ)+1)) atTop (𝓝 0) := by
        refine (hplus.const_div_atTop (1:ℝ)).congr (fun n => ?_)
        rw [one_div, inv_div]
      have hw := retained_wide_mass_limit (d := d ∘ φ) (fun n => ha (φ n)) (fun n => hb (φ n))
        (fun j => (hfull j).comp hφ.tendsto_atTop) (hM.comp hφ.tendsto_atTop)
        (hM.comp hφ.tendsto_atTop) hsmall hsmall m
      have he : Tendsto (E ∘ φ) atTop (𝓝 0) := by
        simpa only [sub_self, E, unequalRatio, Function.comp_def] using hw.sub ((hfull m).comp hφ.tendsto_atTop)
      obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
      exact hbad n hn
    · obtain ⟨C, hC⟩ := not_forall.mp (mt tendsto_atTop.mpr hinfty)
      have hf : ∃ᶠ n in atTop, R (φ n) ∈ Set.Icc 0 C := by
        apply (not_eventually.mp hC).mono
        intro n hn
        exact ⟨div_nonneg (Nat.cast_nonneg _) (ha _).le, (lt_of_not_ge hn).le⟩
      obtain ⟨L, _, ψ, hψ, hL⟩ := isCompact_Icc.tendsto_subseq' hf
      have hgL := h (φ ∘ ψ) (hφ.comp hψ) L hL
      have he := hfinite (φ ∘ ψ) (hφ.comp hψ) L hL
      rw [min_eq_right hgL, sub_self] at he
      obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp he ε hε).exists
      exact hbad (ψ n) hn

/-- For positive a,b with a+b → ∞, d/(a+b) → γ > 0 and M → ∞, the common-window error at a
fixed nonzero shift vanishes exactly when M/a is eventually at least t for each t < γ.
This includes M/a → ∞. -/
theorem growing_retained_exact_iff_thresholds {a b : ℕ → ℝ} {M : ℕ → ℕ} {d : ℕ → ℤ}
    {γ : ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hM : Tendsto M atTop atTop) (ht : Tendsto (fun n => a n+b n) atTop atTop)
    (hg : 0 < γ) (hd : Tendsto (fun n => (d n : ℝ)/(a n+b n)) atTop (𝓝 γ))
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun n => unequalRatio true (a n) (b n) (M n) (M n) (d n) m -
      mass (a n) (b n) (d n) m) atTop (𝓝 0) ↔
    ∀ t < γ, ∀ᶠ n in atTop, t ≤ (M n : ℝ)/a n := by
  rw [growing_retained_exact_iff_clusters ha hb hM ht hg hd hm]
  constructor
  · intro h t ht'
    by_contra hn
    have hf : ∃ᶠ n in atTop, (M n : ℝ)/a n ∈ Set.Icc 0 t := by
      exact (not_eventually.mp hn).mono (fun n hh =>
        ⟨div_nonneg (Nat.cast_nonneg _) (ha n).le, (lt_of_not_ge hh).le⟩)
    obtain ⟨L, hLt, φ, hφ, hL⟩ := isCompact_Icc.tendsto_subseq' hf
    exact ht'.not_ge ((h φ hφ L hL).trans hLt.2)
  · intro h φ hφ L hL
    by_contra! hsmall
    obtain ⟨t, hLt, ht'⟩ := exists_between hsmall
    have hb := hφ.tendsto_atTop.eventually (h t ht')
    obtain ⟨n, hn, hn'⟩ := (hb.and (hL.eventually_lt_const hLt)).exists
    exact hn'.not_ge hn

/- Vanishing exterior scale at fixed index. -/

lemma nearer_index {A B : ℕ} {d : ℤ} (hAB : A < B) (hdA : A < d.natAbs) :
    ∃ j ∈ sectorWindow B, ∀ k ∈ sectorWindow A, (d-j).natAbs < (d-k).natAbs := by
  have hd' : (A : ℤ) < |d| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hdA
  rcases le_or_gt 0 d with hd | hd
  · rw [abs_of_nonneg hd] at hd'
    refine ⟨(A : ℤ)+1, by simp only [sectorWindow, Finset.mem_Icc]; omega, ?_⟩
    intro k hk
    simp only [sectorWindow, Finset.mem_Icc] at hk
    apply (Nat.cast_lt (α := ℤ)).mp
    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (by omega : 0 ≤ d-((A:ℤ)+1)),
      abs_of_nonneg (by omega : 0 ≤ d-k)]
    omega
  · rw [abs_of_neg hd] at hd'
    refine ⟨-((A : ℤ)+1), by simp only [sectorWindow, Finset.mem_Icc]; omega, ?_⟩
    intro k hk
    simp only [sectorWindow, Finset.mem_Icc] at hk
    apply (Nat.cast_lt (α := ℤ)).mp
    rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonpos (by omega : d- -((A:ℤ)+1) ≤ 0),
      abs_of_nonpos (by omega : d-k ≤ 0)]
    omega

lemma exterior_order_gap {b : ℝ} (hb : 0 < b) (d j k : ℤ)
    (hjk : (d-j).natAbs < (d-k).natAbs) :
    exteriorWeight true b d k ≤ b * exteriorWeight true b d j := by
  let q := (d-j).natAbs
  have hx : 0 < 2*b := by positivity
  change besselI (d-k) (2*b) / besselI 0 (2*b) ≤ b * (besselI (d-j) (2*b) / besselI 0 (2*b))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (besselI_pos_int _ hx).le
  rw [← SmallVolumeConverse.besselI_natAbs (d-k), ← SmallVolumeConverse.besselI_natAbs (d-j)]
  calc
    _ ≤ besselI ((q : ℤ)+1) (2*b) := by
      simpa only [Nat.cast_succ] using (T001_81.besselI_strictAnti_nat hx).antitone
        (show q+1 ≤ (d-k).natAbs from hjk)
    _ ≤ b / ((q : ℝ)+1) * besselI (q : ℤ) (2*b) := by
      simpa using bessel_succ_upper hb (k := (q : ℤ)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_self hb.le (by linarith [Nat.cast_nonneg (α := ℝ) q])) (besselI_pos_int _ hx).le

lemma smaller_exterior_limit {A B : ℕ} {d : ℤ} {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (hb₀ : Tendsto b atTop (𝓝 0)) (hAB : A < B) (hdA : A < d.natAbs) :
    Tendsto (fun n => exteriorSum true (b n) A d / exteriorSum true (b n) B d) atTop (𝓝 0) := by
  obtain ⟨j, hj, hjk⟩ := nearer_index hAB hdA
  have h := hb₀.const_mul ((sectorWindow A).card : ℝ)
  rw [mul_zero] at h
  apply squeeze_zero (fun n => div_nonneg (exterior_sum_pos true (hb n) A d).le
    (exterior_sum_pos true (hb n) B d).le) _ h
  intro n
  apply (div_le_iff₀ (exterior_sum_pos true (hb n) B d)).mpr
  have hw : exteriorWeight true (b n) d j ≤ exteriorSum true (b n) B d :=
    Finset.single_le_sum (fun k _ => (exterior_pos true (hb n) d k).le) hj
  calc
    exteriorSum true (b n) A d ≤ ∑ _k ∈ sectorWindow A, b n * exteriorSum true (b n) B d :=
      Finset.sum_le_sum fun k hk => (exterior_order_gap (hb n) d j k (hjk k hk)).trans
        (mul_le_mul_of_nonneg_left hw (hb n).le)
    _ = _ := by simp [mul_assoc]

lemma exterior_capture_limit {b : ℕ → ℝ} (hb₀ : Tendsto b atTop (𝓝 0))
    (M : ℕ) (d : ℤ) (hd : d.natAbs ≤ M) :
    Tendsto (fun n => exteriorSum true (b n) M d) atTop (𝓝 1) := by
  have hdM : d ∈ sectorWindow M := by
    simp only [sectorWindow, Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast hd
  have harg : Tendsto (fun n => 2*b n) atTop (𝓝 0) := by simpa using hb₀.const_mul 2
  have h (k : ℤ) : Tendsto (fun n => exteriorWeight true (b n) d k) atTop
      (𝓝 (if k = d then 1 else 0)) := by
    have H := (((T001_81.besselI_continuous (d-k)).tendsto 0).comp harg).div
      (((T001_81.besselI_continuous 0).tendsto 0).comp harg)
      (by simp [GenFun.besselI_at_zero])
    simpa [exteriorWeight, GenFun.besselI_at_zero, sub_eq_zero, eq_comm,
      Function.comp_def, Pi.div_def] using H
  simpa [exteriorSum, hdM] using tendsto_finsetSum (sectorWindow M) (fun k _ => h k)

/-- With fixed index and cutoffs, diverging interior scale and vanishing
positive exterior scale, a narrower numerator which misses the index gives
a quotient tending to zero. -/
theorem small_exterior_zero {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hat : Tendsto a atTop atTop) (hb₀ : Tendsto b atTop (𝓝 0)) {A B : ℕ} {d : ℤ}
    (hAB : A < B) (hdA : A < d.natAbs) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) A B d m) atTop (𝓝 0) :=
  fixed_unequal_of_exterior_limit true ha hb hat A B m (smaller_exterior_limit hb hb₀ hAB hdA)

/-- In the same limit a narrower denominator which misses the fixed index
gives divergence to positive infinity. -/
theorem small_exterior_infty {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hat : Tendsto a atTop atTop) (hb₀ : Tendsto b atTop (𝓝 0)) {A B : ℕ} {d : ℤ}
    (hBA : B < A) (hdB : B < d.natAbs) (m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) A B d m) atTop atTop := by
  have he := smaller_exterior_limit hb hb₀ hBA hdB
  have hpos (n : ℕ) (J K : ℕ) :
      0 < exteriorSum true (b n) J d / exteriorSum true (b n) K d :=
    div_pos (exterior_sum_pos true (hb n) J d) (exterior_sum_pos true (hb n) K d)
  have hi := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨he, Eventually.of_forall fun n => hpos n B A⟩)
  have hE : Tendsto (fun n => exteriorSum true (b n) A d / exteriorSum true (b n) B d)
      atTop atTop := by simpa only [Function.comp_def, inv_div] using hi
  have H := (fixed_unequal_relative (d := fun _ => d) true ha hb hat A B m).pos_mul_atTop one_pos hE
  exact H.congr fun n => div_mul_cancel₀ _ (hpos n A B).ne'

/-- For diverging interior scale, vanishing positive exterior scale and
fixed index and shift, the retained quotient at fixed cutoffs tends to one
exactly when the cutoffs agree or their windows both contain the index. -/
theorem small_exterior_one_iff {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hat : Tendsto a atTop atTop) (hb₀ : Tendsto b atTop (𝓝 0)) (A B : ℕ) (d m : ℤ) :
    Tendsto (fun n => unequalRatio true (a n) (b n) A B d m) atTop (𝓝 1) ↔
      A = B ∨ (d.natAbs ≤ A ∧ d.natAbs ≤ B) := by
  constructor
  · intro h
    rcases lt_trichotomy A B with hAB | he | hBA
    · by_contra hn
      have hh : A < d.natAbs := by omega
      exact zero_ne_one (tendsto_nhds_unique (small_exterior_zero ha hb hat hb₀ hAB hh m) h)
    · exact Or.inl he
    · by_contra hn
      have hh : B < d.natAbs := by omega
      exact not_tendsto_nhds_of_tendsto_atTop (small_exterior_infty ha hb hat hb₀ hBA hh m) 1 h
  · intro h
    apply fixed_unequal_of_exterior_limit true ha hb hat A B m
    rcases h with rfl | ⟨hA,hB⟩
    · simpa only [div_self (exterior_sum_pos true (hb _) _ _).ne'] using
        (tendsto_const_nhds (x := (1 : ℝ)) : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · simpa only [Pi.div_def, div_one] using
        (exterior_capture_limit hb₀ A d hA).div (exterior_capture_limit hb₀ B d hB) one_ne_zero

/-! ## Literature provenance

The cutoff formula and the scaling argument are given in Ai:2020ptm,
`CPlimits.tex` L2050–2079. The following records link extensions proved
for the normalized Bessel model to those passages. -/

def fixed_unequal_relative_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-17"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.fixed_unequal_relative"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2050
    lineEnd := 2079
    latexLabel := some "eq:Ocluster_fixed_sector"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def flat_gaussian_limit_iff_provenance : ProvenanceRecord :=
  { fixed_unequal_relative_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.flat_gaussian_limit_iff" }

def retained_family_bound_provenance : ProvenanceRecord :=
  { fixed_unequal_relative_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.retained_family_bound" }

def flat_error_finite_density_provenance : ProvenanceRecord :=
  { fixed_unequal_relative_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.flat_error_finite_density" }

def finite_density_error_iff_shares_provenance : ProvenanceRecord :=
  { fixed_unequal_relative_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.finite_density_error_iff_shares" }

def retained_family_wide_density_provenance : ProvenanceRecord :=
  { fixed_unequal_relative_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.retained_family_wide_density" }

def flat_error_infinite_density_provenance : ProvenanceRecord :=
  { fixed_unequal_relative_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.flat_error_infinite_density" }

def unequal_tendsto_one_iff_shell_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.unequal_tendsto_one_iff_shell"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2069
    lineEnd := 2070
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def fixed_shift_iff_provenance : ProvenanceRecord :=
  { unequal_tendsto_one_iff_shell_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.fixed_shift_iff" }

def crossing_window_contrast_provenance : ProvenanceRecord :=
  { unequal_tendsto_one_iff_shell_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.crossing_window_contrast" }

def quadratic_retained_error_provenance : ProvenanceRecord :=
  { unequal_tendsto_one_iff_shell_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.quadratic_retained_error" }

def quadratic_retained_negative_provenance : ProvenanceRecord :=
  { unequal_tendsto_one_iff_shell_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.quadratic_retained_negative" }

def critical_retained_finite_density_provenance : ProvenanceRecord :=
  { unequal_tendsto_one_iff_shell_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.critical_retained_finite_density" }

def critical_retained_infinite_density_provenance : ProvenanceRecord :=
  { unequal_tendsto_one_iff_shell_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.critical_retained_infinite_density" }

def critical_retained_exact_iff_provenance : ProvenanceRecord :=
  { unequal_tendsto_one_iff_shell_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.critical_retained_exact_iff" }

def growing_retained_exact_iff_thresholds_provenance : ProvenanceRecord :=
  { unequal_tendsto_one_iff_shell_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.growing_retained_exact_iff_thresholds" }

def small_exterior_one_iff_provenance : ProvenanceRecord :=
  { fixed_unequal_relative_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_143.small_exterior_one_iff" }

end LeanHEP.Topics.StrongCP.Extensions.T001_143
