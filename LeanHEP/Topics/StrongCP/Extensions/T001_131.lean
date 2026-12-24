import LeanHEP.Topics.StrongCP.Extensions.T001_122

/-!
# Joint cutoff and period limits, and fixed endpoints

Ai:2025quf, clearingcomment.tex L146–164 (EQ-01 and EQ-02). This continues T001-120 and T001-122.
Here `m, β > 0`, `N` is the number of modes, `d` the displacement and `L` the half-length of a
window centred at the insertion.

* `window_exact`: the periodic window integral at every cutoff, in terms of `mass N (L/β)`.
* `mass_flat`, `mass_tail`: comparison of `mass` with the sine integral, and its distance to one.
* `window_joint`, `window_infinite`, `fixed_window_joint`, `fixed_window_infinite`, `iterated`:
  limits controlled by `N L/β`, `L/β` and `d² L/β²`.
* `share_crossings`: the finite ratios at which the contact coefficient is reproduced.
* `fixed_pairing`, `periodic_pairing`: cutoff limits on `[a,b] ⊆ [0,β]` with `a < b`, against `C¹`
  functions that need not be periodic, for insertions anywhere in `[0,β]`.
* `windows_agree_iff`, `tests_agree_iff`: when the two boundary conditions give the same weight.

The mode sums are the input. No path measure is constructed.

@Jorge-Alda | claude-opus-5-6 | medium
-/

open Filter MeasureTheory Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.Extensions.T001_120 LeanHEP.Topics.StrongCP.Extensions.T001_122
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_131

open Real

section SineIntegral

/-- The sine integral `Si`. -/
def sineIntegral (s : ℝ) : ℝ := ∫ t in (0:ℝ)..s, sinc t

/-- Mass of the periodic cutoff kernel in the symmetric window `[-y,y]`. -/
def mass (N : ℕ) (y : ℝ) : ℝ := ∫ x in -y..y, kernel N x

theorem sinc_int (a b : ℝ) : IntervalIntegrable sinc volume a b :=
  continuous_sinc.intervalIntegrable a b

theorem kernel_int (N : ℕ) (a b : ℝ) : IntervalIntegrable (kernel N) volume a b :=
  (kernel_cont N).intervalIntegrable a b

theorem mass_eq (N : ℕ) (y : ℝ) : mass N y = 2 * ∫ x in (0:ℝ)..y, kernel N x := by
  have h : (∫ x in -y..0, kernel N x) = ∫ x in (0:ℝ)..y, kernel N x := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := y) (kernel N)
    simp only [kernel_even, neg_zero] at h
    exact h.symm
  rw [mass, ← intervalIntegral.integral_add_adjacent_intervals (kernel_int N (-y) 0)
    (kernel_int N 0 y), h]
  ring

theorem sin_lower {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : 2 * y ≤ sin (π * y) := by
  have h := mul_le_sin (x := π * y) (by positivity) (by nlinarith [pi_pos])
  have e : 2 / π * (π * y) = 2 * y := by field_simp
  linarith

/-- For `0 ≤ x ≤ 1/2` the kernel differs from its flat-space form by at most one. -/
theorem kernel_flat (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    |kernel N x - (2 * N + 1) * sinc ((2 * N + 1) * π * x)| ≤ 1 := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [kernel_zero, mul_zero, sinc_zero]
    norm_num [add_comm]
  have hp := pi_pos
  set z := π * x
  have hz : 0 < z := by positivity
  have hz1 : z ≤ π / 2 := by
    simp only [z]
    nlinarith
  have hs : 0 < sin z := sin_pos_of_pos_of_lt_pi hz (by linarith)
  have e : kernel N x = sin ((2 * N + 1) * π * x) / sin z := (eq_div_iff hs.ne').mpr (kernel_sin N x)
  have hM : (0:ℝ) < 2 * N + 1 := by positivity
  have hsz : sin z ≤ z := sin_le hz.le
  have hlow : 2 / π * z ≤ sin z := mul_le_sin hz.le hz1
  have hcube := sin_gt_sub_cube hz
  have key : z - sin z ≤ z * sin z := by
    have h2 : z / 6 ≤ 2 / π := by
      rw [le_div_iff₀ hp]
      nlinarith [pi_lt_d2, pi_gt_three]
    have h3 : z ^ 3 / 6 ≤ z * (2 / π * z) := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg z)
      linarith
    have h4 := mul_le_mul_of_nonneg_left hlow hz.le
    linarith
  rw [e, sinc_of_ne_zero (by positivity)]
  have e2 : sin ((2 * N + 1) * π * x) / sin z -
      (2 * N + 1) * (sin ((2 * N + 1) * π * x) / ((2 * N + 1) * π * x)) =
      sin ((2 * N + 1) * π * x) * ((z - sin z) / (z * sin z)) := by
    simp only [z] at hs ⊢
    field_simp
  rw [e2, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans ?_
  rw [abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
  exact (div_le_one (by positivity)).mpr key

/-- For `0 ≤ y ≤ 1/2` the window mass follows the sine integral, with an error at most `2y`. -/
theorem mass_flat (N : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    |mass N y - 2 / π * sineIntegral ((2 * N + 1) * π * y)| ≤ 2 * y := by
  have hM : (0:ℝ) < (2 * N + 1) * π := by positivity
  have e : 1 / π * sineIntegral ((2 * N + 1) * π * y) =
      ∫ x in (0:ℝ)..y, (2 * N + 1) * sinc ((2 * N + 1) * π * x) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => sinc t) hM.ne', mul_zero, smul_eq_mul,
      sineIntegral]
    field_simp
  have hc : IntervalIntegrable (fun x => (2 * N + 1) * sinc ((2 * N + 1) * π * x)) volume 0 y :=
    (continuous_const.mul (continuous_sinc.comp (by fun_prop))).intervalIntegrable _ _
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (C := 1)
    (f := fun x => kernel N x - (2 * N + 1) * sinc ((2 * N + 1) * π * x)) fun x hx => by
      rw [Set.uIoc_of_le h0] at hx
      exact kernel_flat N hx.1.le (hx.2.trans h1)
  rw [intervalIntegral.integral_sub (kernel_int N 0 y) hc, ← e, norm_eq_abs, one_mul, sub_zero,
    abs_of_nonneg h0] at h
  rw [mass_eq, show 2 * (∫ x in (0:ℝ)..y, kernel N x) -
    2 / π * sineIntegral ((2 * N + 1) * π * y) = 2 * ((∫ x in (0:ℝ)..y, kernel N x) -
      1 / π * sineIntegral ((2 * N + 1) * π * y)) by ring, abs_mul, abs_two]
  linarith

/-- For `0 < y ≤ 1/2` the mass of `[-y,y]` differs from one by at most `2/((2N+1)πy)`. -/
theorem mass_tail (N : ℕ) {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) :
    |mass N y - 1| ≤ 2 / ((2 * N + 1) * π * y) := by
  have hp := pi_pos
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = 2 * N + 1 := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hMe]; positivity
  rw [← hMe]
  have hs {x : ℝ} (hx : x ∈ Set.Icc y (1 / 2)) : 0 < sin (π * x) := by
    have := sin_lower (h0.le.trans hx.1) hx.2
    linarith [hx.1]
  have hlin (r x : ℝ) : HasDerivAt (fun x => r * x) r x := by
    simpa using (hasDerivAt_id' x).const_mul r
  have hG (x : ℝ) (hx : x ∈ Set.uIcc y (1 / 2)) :
      HasDerivAt (fun x => -(cos (M * π * x) / (M * π * sin (π * x))))
        (kernel N x + cos (M * π * x) * (cos (π * x) / (M * sin (π * x) ^ 2))) x := by
    rw [Set.uIcc_of_le h1] at hx
    have hn := (hs hx).ne'
    have h := ((hlin (M * π) x).cos.div ((hlin π x).sin.const_mul (M * π))
      (mul_ne_zero (by positivity) hn)).neg
    have e : kernel N x = sin (M * π * x) / sin (π * x) := (eq_div_iff hn).mpr (by
      rw [hMe]; exact kernel_sin N x)
    convert h using 1
    rw [e]
    field_simp
    ring
  have hH (x : ℝ) (hx : x ∈ Set.uIcc y (1 / 2)) :
      HasDerivAt (fun x => -(1 / (M * π * sin (π * x))))
        (cos (π * x) / (M * sin (π * x) ^ 2)) x := by
    rw [Set.uIcc_of_le h1] at hx
    have hn := (hs hx).ne'
    have h := ((hasDerivAt_const x (1:ℝ)).div ((hlin π x).sin.const_mul (M * π))
      (mul_ne_zero (by positivity) hn)).neg
    convert h using 1
    field_simp
    ring
  have cS : Continuous fun x : ℝ => sin (π * x) :=
    continuous_sin.comp (continuous_const.mul continuous_id')
  have cC (r : ℝ) : Continuous fun x : ℝ => cos (r * x) :=
    continuous_cos.comp (continuous_const.mul continuous_id')
  have cD : Continuous fun x : ℝ => M * sin (π * x) ^ 2 := continuous_const.mul (cS.pow 2)
  have cH : ContinuousOn (fun x => cos (π * x) / (M * sin (π * x) ^ 2)) (Set.uIcc y (1 / 2)) := by
    refine (cC π).continuousOn.div cD.continuousOn fun x hx => ?_
    rw [Set.uIcc_of_le h1] at hx
    exact mul_ne_zero hM.ne' (pow_ne_zero _ (hs hx).ne')
  have cR : ContinuousOn (fun x => cos (M * π * x) * (cos (π * x) / (M * sin (π * x) ^ 2)))
      (Set.uIcc y (1 / 2)) := (cC (M * π)).continuousOn.mul cH
  have i1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((kernel_int N _ _).add cR.intervalIntegrable)
  have i2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hH cH.intervalIntegrable
  rw [intervalIntegral.integral_add (kernel_int N _ _) cR.intervalIntegrable] at i1
  have h3 : ‖∫ x in y..1 / 2, cos (M * π * x) * (cos (π * x) / (M * sin (π * x) ^ 2))‖ ≤
      ∫ x in y..1 / 2, cos (π * x) / (M * sin (π * x) ^ 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le h1 (Eventually.of_forall fun x hx => ?_)
      cH.intervalIntegrable
    have hx' : x ∈ Set.Icc y (1 / 2) := ⟨hx.1.le, hx.2⟩
    have hc : 0 ≤ cos (π * x) := cos_nonneg_of_neg_pi_div_two_le_of_le
      (by nlinarith [hx.1]) (by nlinarith [hx.2])
    have h4 : 0 ≤ cos (π * x) / (M * sin (π * x) ^ 2) := by positivity
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg h4]
    exact mul_le_of_le_one_left h4 (abs_cos_le_one _)
  have c0 : cos (M * π * (1 / 2)) = 0 := by
    rw [show M * π * (1 / 2) = π / 2 + N * π by rw [hMe]; ring, cos_add_nat_mul_pi,
      cos_pi_div_two, mul_zero]
  have s1 : sin (π * (1 / 2)) = 1 := by rw [mul_one_div, sin_pi_div_two]
  have hs0 := hs ⟨le_rfl, h1⟩
  rw [i2, s1, norm_eq_abs] at h3
  rw [c0, zero_div, neg_zero] at i1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (kernel_int N 0 y)
    (kernel_int N y (1 / 2))
  rw [half_mass] at hsplit
  have h5 : |cos (M * π * y) / (M * π * sin (π * y))| ≤ 1 / (M * π * sin (π * y)) := by
    rw [abs_div, abs_of_pos (show 0 < M * π * sin (π * y) by positivity)]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)
  have h6 : 1 / (M * π * sin (π * y)) ≤ 1 / (M * π * y) / 2 := by
    rw [div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have := mul_le_mul_of_nonneg_left (sin_lower h0.le h1) (show 0 ≤ M * π by positivity)
    linarith
  have h7 : 0 < 1 / (M * π * 1) := by positivity
  have h8 : 2 / (M * π * y) = 2 * (1 / (M * π * y)) := by ring
  have a1 := abs_le.mp h3
  have a2 := abs_le.mp h5
  rw [mass_eq, h8, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- For `s > 0` the sine integral is within `π/s` of `π/2`. -/
theorem sineIntegral_error {s : ℝ} (hs : 0 < s) : |sineIntegral s - π / 2| ≤ π / s := by
  have hp := pi_pos
  have ht : Tendsto (fun N : ℕ => (2 * N + 1) * π) atTop atTop :=
    (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).atTop_mul_const hp
  have hy : Tendsto (fun N : ℕ => s / ((2 * N + 1) * π)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hb : ∀ᶠ N : ℕ in atTop, |2 / π * sineIntegral s - 1| ≤
      2 / s + 2 * (s / ((2 * N + 1) * π)) := by
    filter_upwards [hy.eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num)] with N hN
    have hM : (0:ℝ) < (2 * N + 1) * π := by positivity
    have e : (2 * N + 1) * π * (s / ((2 * N + 1) * π)) = s := mul_div_cancel₀ _ hM.ne'
    have h1 := mass_flat N (by positivity) hN
    have h2 := mass_tail N (by positivity) hN
    rw [e] at h1 h2
    have a1 := abs_le.mp h1
    have a2 := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have h := ge_of_tendsto ((hy.const_mul 2).const_add (2 / s)) hb
  rw [mul_zero, add_zero] at h
  have e : sineIntegral s - π / 2 = π / 2 * (2 / π * sineIntegral s - 1) := by field_simp
  rw [e, abs_mul, abs_of_pos (half_pos hp)]
  calc
    _ ≤ π / 2 * (2 / s) := by gcongr
    _ = _ := by ring

theorem sineIntegral_tendsto : Tendsto sineIntegral atTop (𝓝 (π / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun s : ℝ => π / s) atTop (𝓝 0))
  filter_upwards [eventually_gt_atTop 0] with s hs using sineIntegral_error hs

theorem sineIntegral_deriv (s : ℝ) : HasDerivAt sineIntegral (sinc s) s :=
  intervalIntegral.integral_hasDerivAt_right (sinc_int _ _)
    (continuous_sinc.stronglyMeasurableAtFilter _ _) continuous_sinc.continuousAt

theorem sineIntegral_cont : Continuous sineIntegral :=
  continuous_iff_continuousAt.mpr fun s => (sineIntegral_deriv s).continuousAt

theorem sineIntegral_zero : sineIntegral 0 = 0 := intervalIntegral.integral_same

theorem sinc_sign (j : ℕ) {t : ℝ} (h : t ∈ Set.Ioo (j * π) ((j + 1) * π)) :
    0 < (-1) ^ j * sin t := by
  rw [← sin_sub_nat_mul_pi]
  exact sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])

theorem arch_step (j : ℕ) : (-1) ^ j * sineIntegral (j * π) <
    (-1) ^ j * sineIntegral ((j + 2 : ℕ) * π) := by
  have hp := pi_pos
  have hshift : (∫ t in (j + 1) * π..(j + 2) * π, sinc t) =
      ∫ t in j * π..(j + 1) * π, sinc (t + π) := by
    rw [intervalIntegral.integral_comp_add_right (fun t => sinc t)]
    congr 1 <;> ring
  have hci : IntervalIntegrable (fun t => sinc (t + π)) volume (j * π) ((j + 1) * π) :=
    (continuous_sinc.comp (continuous_id'.add continuous_const)).intervalIntegrable _ _
  have hs := intervalIntegral.integral_interval_sub_left (sinc_int 0 ((j + 2) * π))
    (sinc_int 0 (j * π))
  rw [← intervalIntegral.integral_add_adjacent_intervals (sinc_int (j * π) ((j + 1) * π))
    (sinc_int _ _), hshift, ← intervalIntegral.integral_add (sinc_int _ _) hci] at hs
  have hpos : 0 < ∫ t in j * π..(j + 1) * π, (-1) ^ j * (sinc t + sinc (t + π)) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_const.mul (continuous_sinc.add
        (continuous_sinc.comp (by fun_prop)))).intervalIntegrable _ _) (fun t ht => ?_)
      (by nlinarith)
    have h0 : 0 < t := lt_of_le_of_lt (by positivity) ht.1
    rw [sinc_of_ne_zero h0.ne', sinc_of_ne_zero (by positivity), sin_add_pi]
    have e : (-1) ^ j * (sin t / t + -sin t / (t + π)) =
        (-1) ^ j * sin t * (π / (t * (t + π))) := by
      field_simp
      ring
    rw [e]
    exact mul_pos (sinc_sign j ht) (by positivity)
  rw [intervalIntegral.integral_const_mul, ← hs] at hpos
  push_cast
  unfold sineIntegral
  linarith

/-- `Si(jπ)` lies below `π/2` for even `j` and above it for odd `j`. -/
theorem arch_sign (j : ℕ) : (-1) ^ j * (sineIntegral (j * π) - π / 2) < 0 := by
  let E (n : ℕ) : ℝ := (-1) ^ j * (sineIntegral ((j + 2 * n : ℕ) * π) - π / 2)
  have hm : StrictMono E := strictMono_nat_of_lt_succ fun n => by
    have h := arch_step (j + 2 * n)
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] at h
    simp only [E]
    rw [show j + 2 * (n + 1) = j + 2 * n + 2 by ring]
    linarith
  have ht : Tendsto E atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((j + 2 * n : ℕ) : ℝ) * π) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop_mono (fun n => (by omega : n ≤ j + 2 * n)) tendsto_id)).atTop_mul_const pi_pos
    have h := ((sineIntegral_tendsto.comp h1).sub_const (π / 2)).const_mul ((-1:ℝ) ^ j)
    rw [sub_self, mul_zero] at h
    exact h
  have h := (hm (Nat.lt_succ_self 0)).trans_le (hm.monotone.ge_of_tendsto ht 1)
  simpa [E] using h

/-- On `[0,∞)` the equation `Si(s) = π/2` has exactly one solution in each interval
`(jπ,(j+1)π)`, and none at the multiples of `π`. -/
theorem crossings (j : ℕ) :
    (∃! s, s ∈ Set.Ioo (j * π) ((j + 1) * π) ∧ sineIntegral s = π / 2) ∧
      sineIntegral (j * π) ≠ π / 2 := by
  have hp := pi_pos
  have hle : j * π ≤ (j + 1) * π := by nlinarith
  let T (s : ℝ) := (-1) ^ j * (sineIntegral s - π / 2)
  have hz (s : ℝ) : T s = 0 ↔ sineIntegral s = π / 2 := by
    simp only [T, mul_eq_zero, sub_eq_zero]
    exact or_iff_right (pow_ne_zero _ (by norm_num))
  have hc : Continuous T := continuous_const.mul (sineIntegral_cont.sub continuous_const)
  have hm : StrictMonoOn T (Set.Icc (j * π) ((j + 1) * π)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun s hs => ?_
    rw [interior_Icc] at hs
    have h0 : 0 < s := lt_of_le_of_lt (by positivity) hs.1
    rw [(((sineIntegral_deriv s).sub_const (π / 2)).const_mul ((-1:ℝ) ^ j)).deriv,
      sinc_of_ne_zero h0.ne', ← mul_div_assoc]
    exact div_pos (sinc_sign j hs) h0
  have h1 : T (j * π) < 0 := arch_sign j
  have h2 : 0 < T ((j + 1) * π) := by
    have h := arch_sign (j + 1)
    rw [pow_succ] at h
    push_cast at h
    simp only [T]
    linarith
  obtain ⟨s, hs, e⟩ := intermediate_value_Ioo hle hc.continuousOn ⟨h1, h2⟩
  refine ⟨⟨s, ⟨hs, (hz s).mp e⟩, fun t ht => ?_⟩, fun h => h1.ne ((hz _).mpr h)⟩
  exact hm.injOn (Set.Ioo_subset_Icc_self ht.1) (Set.Ioo_subset_Icc_self hs)
    (((hz t).mpr ht.2).trans e.symm)

end SineIntegral

section JointLimits

variable {ι : Type*} {l : Filter ι}

/-- Limit of the contact fraction for periodic modes when `L/β → 0` and `N L/β → r`, with `L` the
half-length of the window. It can exceed one. -/
def share (r : ℝ) : ℝ := 2 / π * sineIntegral (2 * π * r)

theorem share_zero : share 0 = 0 := by simp [share, sineIntegral_zero]

theorem share_cont : Continuous share :=
  continuous_const.mul (sineIntegral_cont.comp (by fun_prop))

theorem share_tendsto : Tendsto share atTop (𝓝 1) := by
  have h := (sineIntegral_tendsto.comp
    (tendsto_id.const_mul_atTop (show 0 < 2 * π by positivity))).const_mul (2 / π)
  rwa [show 2 / π * (π / 2) = 1 by field_simp] at h

theorem share_eq_one (r : ℝ) : share r = 1 ↔ sineIntegral (2 * π * r) = π / 2 := by
  have hp := pi_pos
  constructor
  · intro h
    have : sineIntegral (2 * π * r) = π / 2 * share r := by unfold share; field_simp
    rw [this, h, mul_one]
  · intro h
    rw [share, h]
    field_simp

/-- For `r ≥ 0`, `share r = 1` has exactly one solution in each interval `(j/2,(j+1)/2)` and none
at `r = j/2`, for `j = 0, 1, 2, …`. -/
theorem share_crossings (j : ℕ) :
    (∃! r, r ∈ Set.Ioo ((j:ℝ) / 2) ((j + 1) / 2) ∧ share r = 1) ∧ share (j / 2) ≠ 1 := by
  have hp := pi_pos
  obtain ⟨⟨s, ⟨hs, es⟩, us⟩, hn⟩ := crossings j
  have e : 2 * π * (s / (2 * π)) = s := by field_simp
  refine ⟨⟨s / (2 * π), ⟨⟨?_, ?_⟩, ?_⟩, fun r hr => ?_⟩, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith [hs.1]
  · rw [div_lt_iff₀ (by positivity)]
    linarith [hs.2]
  · rw [share_eq_one, e, es]
  · have h := us (2 * π * r) ⟨⟨by nlinarith [hr.1.1], by nlinarith [hr.1.2]⟩,
      (share_eq_one r).mp hr.2⟩
    rw [← h]
    field_simp
  · rw [Ne, share_eq_one, show 2 * π * ((j:ℝ) / 2) = j * π by ring]
    exact hn

/-- Joint limit of the mass when `y ≥ 0`, `y → 0` and `N y` tends to a finite `r`. -/
theorem mass_joint {N : ι → ℕ} {y : ι → ℝ} {r : ℝ} (h0 : ∀ i, 0 ≤ y i)
    (hy : Tendsto y l (𝓝 0)) (hr : Tendsto (fun i => N i * y i) l (𝓝 r)) :
    Tendsto (fun i => mass (N i) (y i)) l (𝓝 (share r)) := by
  have h1 : Tendsto (fun i => N i * y i + y i / 2) l (𝓝 r) := by
    simpa using hr.add (hy.div_const 2)
  have h2 := (share_cont.tendsto r).comp h1
  have h3 : Tendsto (fun i => mass (N i) (y i) - share (N i * y i + y i / 2)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hy.const_mul 2)
    filter_upwards [hy.eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num)] with i hi
    have h := mass_flat (N i) (h0 i) hi
    rwa [show (2 * (N i : ℝ) + 1) * π * y i = 2 * π * (N i * y i + y i / 2) by ring] at h
  simpa using h3.add h2

/-- If `N y → ∞` with `0 < y ≤ 1/2`, the mass tends to one. -/
theorem mass_infinite {N : ι → ℕ} {y : ι → ℝ} (h0 : ∀ i, 0 < y i) (h1 : ∀ i, y i ≤ 1 / 2)
    (hr : Tendsto (fun i => N i * y i) l atTop) :
    Tendsto (fun i => mass (N i) (y i)) l (𝓝 1) := by
  have hp := pi_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop hr : Tendsto (fun i => 1 / (N i * y i)) l (𝓝 0))
  filter_upwards [hr.eventually_gt_atTop 0] with i hi
  refine (mass_tail (N i) (h0 i) (h1 i)).trans ?_
  rw [div_le_div_iff₀ (by have := h0 i; positivity) hi]
  nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ π by linarith [pi_gt_three]) hi.le,
    mul_pos hp (h0 i)]

/-- Enlarging the half-length `y` by one period adds two to the mass. -/
theorem mass_add (N : ℕ) (y : ℝ) : mass N (y + 1) = mass N y + 2 := by
  have e (a : ℝ) : (∫ x in a..a + 1, kernel N x) = 1 := by
    rw [(kernel_periodic N).intervalIntegral_add_eq a (-(1 / 2)),
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, full_mass]
  have h1 := e (-(y + 1))
  have h2 := e y
  rw [show -(y + 1) + 1 = -y by ring] at h1
  rw [mass, ← intervalIntegral.integral_add_adjacent_intervals (kernel_int N _ (-y))
    (kernel_int N _ _), ← intervalIntegral.integral_add_adjacent_intervals (kernel_int N (-y) y)
    (kernel_int N _ _), h1, h2, mass]
  ring

theorem mass_reflect (N : ℕ) (y : ℝ) : mass N (1 - y) = 2 - mass N y := by
  have h := mass_add N (-y)
  have e : mass N (-y) = -mass N y := by
    rw [mass, neg_neg, mass, intervalIntegral.integral_symm]
  rw [e] at h
  rw [show 1 - y = -y + 1 by ring, h]
  ring

/-- For `m, β > 0`, the exact integral over a symmetric window of half-length `L` (any real `L`) at
every cutoff. -/
theorem window_exact {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u L : ℝ) (N : ℕ) :
    (∫ t in u - L..u + L, modeVelocity m β d N t u) =
      rotorContactSusceptibility m * (mass N (L / β) - 2 * (L / β)) +
        d ^ 2 * L / β ^ 2 / (2 * π ^ 2) := by
  have h (t : ℝ) : modeVelocity m β d N t u = modeVelocity m β d N (t - u) 0 := by
    simp only [modeVelocity_eq hm hβ, sub_zero]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_right (fun t => modeVelocity m β d N t 0),
    show u - L - u = -L by ring, show u + L - u = L by ring, physical_window hm hβ, neg_div,
    density_window, mass, rotorSmoothTerm, rotorContactSusceptibility]
  have hp := pi_pos
  field_simp
  ring

/-- For `m, β > 0`, at half-length `β/2` the contact term cancels against the constant term at every
cutoff. -/
theorem window_period {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u : ℝ) (N : ℕ) :
    (∫ t in u - β / 2..u + β / 2, modeVelocity m β d N t u) = d ^ 2 / (4 * π ^ 2 * β) := by
  rw [window_exact hm hβ, show β / 2 / β = 1 / 2 by field_simp, mass, full_mass]
  field_simp
  ring

variable {m u r δ : ℝ} {β L d : ι → ℝ} {N : ι → ℕ}

/-- For `m, β > 0` and `L ≥ 0`, the joint limit when `L/β → 0`, `N L/β → r` and `d² L/β² → δ` with
`r`, `δ` finite. -/
theorem window_joint (hm : 0 < m) (hβ : ∀ i, 0 < β i) (hL : ∀ i, 0 ≤ L i)
    (hy : Tendsto (fun i => L i / β i) l (𝓝 0))
    (hr : Tendsto (fun i => N i * (L i / β i)) l (𝓝 r))
    (hd : Tendsto (fun i => d i ^ 2 * L i / β i ^ 2) l (𝓝 δ)) :
    Tendsto (fun i => ∫ t in u - L i..u + L i, modeVelocity m (β i) (d i) (N i) t u) l
      (𝓝 (rotorContactSusceptibility m * share r + δ / (2 * π ^ 2))) := by
  simp_rw [fun i => window_exact hm (hβ i) (d i) u (L i) (N i)]
  have h := mass_joint (fun i => div_nonneg (hL i) (hβ i).le) hy hr
  simpa using ((h.sub (hy.const_mul 2)).const_mul (rotorContactSusceptibility m)).add
    (hd.div_const (2 * π ^ 2))

/-- For `m, β > 0` and `0 < L ≤ β/2`, the limit when `N L/β → ∞`, `L/β → ρ` and `d² L/β² → δ` with
`δ` finite. -/
theorem window_infinite {ρ : ℝ} (hm : 0 < m) (hβ : ∀ i, 0 < β i) (hL : ∀ i, 0 < L i)
    (hL' : ∀ i, L i ≤ β i / 2) (hy : Tendsto (fun i => L i / β i) l (𝓝 ρ))
    (hr : Tendsto (fun i => N i * (L i / β i)) l atTop)
    (hd : Tendsto (fun i => d i ^ 2 * L i / β i ^ 2) l (𝓝 δ)) :
    Tendsto (fun i => ∫ t in u - L i..u + L i, modeVelocity m (β i) (d i) (N i) t u) l
      (𝓝 (rotorContactSusceptibility m * (1 - 2 * ρ) + δ / (2 * π ^ 2))) := by
  simp_rw [fun i => window_exact hm (hβ i) (d i) u (L i) (N i)]
  have h := mass_infinite (fun i => div_pos (hL i) (hβ i))
    (fun i => (div_le_iff₀ (hβ i)).mpr (by linarith [hL' i])) hr
  exact ((h.sub (hy.const_mul 2)).const_mul (rotorContactSusceptibility m)).add
    (hd.div_const (2 * π ^ 2))

/-- Under the hypotheses of `window_joint` other than the one on `d`, the integral converges
exactly when `d² L/β²` does. -/
theorem drift_iff (hm : 0 < m) (hβ : ∀ i, 0 < β i) (hL : ∀ i, 0 ≤ L i)
    (hy : Tendsto (fun i => L i / β i) l (𝓝 0))
    (hr : Tendsto (fun i => N i * (L i / β i)) l (𝓝 r)) :
    (∃ c, Tendsto (fun i => ∫ t in u - L i..u + L i, modeVelocity m (β i) (d i) (N i) t u) l
      (𝓝 c)) ↔ ∃ δ, Tendsto (fun i => d i ^ 2 * L i / β i ^ 2) l (𝓝 δ) := by
  constructor
  · rintro ⟨c, hc⟩
    simp_rw [fun i => window_exact hm (hβ i) (d i) u (L i) (N i)] at hc
    have h := mass_joint (fun i => div_nonneg (hL i) (hβ i).le) hy hr
    have h2 := (hc.sub ((h.sub (hy.const_mul 2)).const_mul
      (rotorContactSusceptibility m))).mul_const (2 * π ^ 2)
    refine ⟨_, h2.congr fun i => ?_⟩
    have := pi_pos
    field_simp
    ring
  · rintro ⟨δ, hd⟩
    exact ⟨_, window_joint hm hβ hL hy hr hd⟩

/-- For `m, β > 0`, a fixed half-length `w ≥ 0` and a fixed displacement, the limit when `β → ∞` and
`N/β → r` finite. -/
theorem fixed_window_joint {w e : ℝ} (hm : 0 < m) (hw : 0 ≤ w) (hβ : ∀ i, 0 < β i)
    (hb : Tendsto β l atTop) (hr : Tendsto (fun i => N i / β i) l (𝓝 r)) :
    Tendsto (fun i => ∫ t in u - w..u + w, modeVelocity m (β i) e (N i) t u) l
      (𝓝 (rotorContactSusceptibility m * share (r * w))) := by
  have h1 : Tendsto (fun i => w / β i) l (𝓝 0) := tendsto_const_nhds.div_atTop hb
  have h2 : Tendsto (fun i => N i * (w / β i)) l (𝓝 (r * w)) :=
    (hr.mul_const w).congr fun i => by ring
  have h3 : Tendsto (fun i => e ^ 2 * w / β i ^ 2) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hb)
  simpa using window_joint (u := u) (L := fun _ => w) (d := fun _ => e) hm hβ (fun _ => hw) h1 h2 h3

/-- For `m, β > 0`, a fixed half-length `w > 0` and a fixed displacement, the limit when `β → ∞` and
`N/β → ∞`. -/
theorem fixed_window_infinite {w e : ℝ} (hm : 0 < m) (hw : 0 < w) (hβ : ∀ i, 0 < β i)
    (hb : Tendsto β l atTop) (hr : Tendsto (fun i => N i / β i) l atTop) :
    Tendsto (fun i => ∫ t in u - w..u + w, modeVelocity m (β i) e (N i) t u) l
      (𝓝 (rotorContactSusceptibility m)) := by
  have h1 : Tendsto (fun i => w / β i) l (𝓝 0) := tendsto_const_nhds.div_atTop hb
  have h2 : Tendsto (fun i => N i * (w / β i)) l atTop :=
    (hr.atTop_mul_const hw).congr fun i => by ring
  have h3 : Tendsto (fun i => e ^ 2 * w / β i ^ 2) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp hb)
  simp_rw [fun i => window_exact hm (hβ i) e u w (N i)]
  have h4 : Tendsto (fun i => mass (N i) (w / β i)) l (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_nhds.div_atTop h2 : Tendsto (fun i => 1 / (N i * (w / β i))) l (𝓝 0))
    filter_upwards [h2.eventually_gt_atTop 0,
      h1.eventually_le_const (show (0:ℝ) < 1 / 2 by norm_num)] with i hi hi'
    have hy := div_pos hw (hβ i)
    refine (mass_tail (N i) hy hi').trans ?_
    rw [div_le_div_iff₀ (by positivity) hi]
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ π by linarith [pi_gt_three]) hi.le,
      mul_pos pi_pos hy]
  simpa using ((h4.sub (h1.const_mul 2)).const_mul (rotorContactSusceptibility m)).add
    (h3.div_const (2 * π ^ 2))

/-- Iterated limits for `m > 0`, a fixed half-length `w > 0` and a fixed displacement. Cutoff first
gives the contact coefficient, period first gives zero at every cutoff. -/
theorem iterated {w : ℝ} (hm : 0 < m) (hw : 0 < w) (e : ℝ) :
    (∃ F : ℝ → ℝ, (∀ b, 2 * w < b → Tendsto (fun N => ∫ t in u - w..u + w,
        modeVelocity m b e N t u) atTop (𝓝 (F b))) ∧
      Tendsto F atTop (𝓝 (rotorContactSusceptibility m))) ∧
    ∀ N : ℕ, Tendsto (fun b => ∫ t in u - w..u + w, modeVelocity m b e N t u) atTop (𝓝 0) := by
  have h1 : Tendsto (fun b : ℝ => w / b) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun b : ℝ => e ^ 2 * w / b ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  refine ⟨⟨fun b => rotorContactSusceptibility m * (1 - 2 * (w / b)) +
    e ^ 2 * w / b ^ 2 / (2 * π ^ 2), fun b hb => ?_, ?_⟩, fun N => ?_⟩
  · have hb0 : 0 < b := by linarith
    exact window_infinite (β := fun _ : ℕ => b) (L := fun _ => w) (d := fun _ => e)
      (N := fun N => N) hm (fun _ => hb0) (fun _ => hw) (fun _ => by linarith)
      tendsto_const_nhds (tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos hw hb0))
      tendsto_const_nhds
  · simpa using (((h1.const_mul 2).const_sub 1).const_mul (rotorContactSusceptibility m)).add
      (h3.div_const (2 * π ^ 2))
  · have h : Tendsto (fun b => rotorContactSusceptibility m * (mass N (w / b) - 2 * (w / b)) +
        e ^ 2 * w / b ^ 2 / (2 * π ^ 2)) atTop (𝓝 0) := by
      have hM : Tendsto (fun b : ℝ => mass N (w / b)) atTop (𝓝 0) := by
        have hc : Continuous (mass N) := by
          simp_rw [funext (mass_eq N)]
          exact continuous_const.mul (intervalIntegral.continuous_primitive (kernel_int N) 0)
        have h := (hc.tendsto 0).comp h1
        rwa [mass_eq, intervalIntegral.integral_same, mul_zero] at h
      simpa using ((hM.sub (h1.const_mul 2)).const_mul (rotorContactSusceptibility m)).add
        (h3.div_const (2 * π ^ 2))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact (window_exact hm hb e u w N).symm

end JointLimits

section FixedEndpoints

theorem rescale {B : ℝ} (hB : 0 < B) (K : ℝ → ℝ) (u a b : ℝ) :
    (∫ t in a..b, K ((t - u) / B)) = B * ∫ x in (a - u) / B..(b - u) / B, K x := by
  simp_rw [sub_div]
  rw [intervalIntegral.integral_comp_div_sub K hB.ne' (u / B), smul_eq_mul]

/-- Cutoff limit against a `C¹` function on `[a,b]` when `-B < a - u` and `b - u < B`, so that no
contact point other than the insertion `u` can lie in `[a,b]`. -/
theorem pair_scaled {B u a b : ℝ} (hB : 0 < B) (ha : -B < a - u) (hab : a ≤ b) (hb : b - u < B)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun N => ∫ t in a..b, kernel N ((t - u) / B) * f t) atTop
      (𝓝 (B * ((edge ((b - u) / B) - edge ((a - u) / B)) * f u))) := by
  have a1 : -1 < (a - u) / B := by rw [lt_div_iff₀ hB]; linarith
  have b1 : (b - u) / B < 1 := by rw [div_lt_iff₀ hB]; linarith
  have ab : (a - u) / B ≤ (b - u) / B := by gcongr
  obtain ⟨g, hgd⟩ : ∃ g : ℝ → ℝ, ∀ x, g x = f (B * x + u) := ⟨_, fun _ => rfl⟩
  have hg : ContDiff ℝ 1 g := by
    rw [funext hgd]
    exact hf.comp (by fun_prop)
  have h1 := test_remainder kernel kernel_sin a1 ab b1 g hg
  have h2 := (window_mass a1 ab b1).mul_const (g 0)
  have h3 := (h1.add h2).const_mul B
  rw [zero_add] at h3
  have g0 : g 0 = f u := by simp [hgd]
  rw [g0] at h3
  refine h3.congr fun N => ?_
  have i1 : IntervalIntegrable (fun x => kernel N x * (g x - f u)) volume ((a - u) / B)
      ((b - u) / B) :=
    ((kernel_cont N).mul (hg.continuous.sub continuous_const)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => kernel N x * f u) volume ((a - u) / B) ((b - u) / B) :=
    ((kernel_cont N).mul continuous_const).intervalIntegrable _ _
  rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add i1 i2]
  have h4 := rescale hB (fun x => kernel N x * g x) u a b
  have h5 (x : ℝ) : kernel N x * (g x - f u) + kernel N x * f u = kernel N x * g x := by ring
  have h6 (t : ℝ) : g ((t - u) / B) = f t := by
    rw [hgd, mul_div_cancel₀ _ hB.ne', sub_add_cancel]
  simp only [h6] at h4
  simp only [h5]
  exact h4.symm

theorem edge_neg {x : ℝ} (h : x < 0) : edge x = -1 / 2 := ite_eq_left h
theorem edge_zero : edge 0 = 0 := by simp [edge]
theorem edge_pos {x : ℝ} (h : 0 < x) : edge x = 1 / 2 := by simp [edge, h.not_gt, h.ne']

theorem edge_div {B : ℝ} (hB : 0 < B) (x : ℝ) : edge (x / B) = edge x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [edge_neg h, edge_neg (div_neg_of_neg_of_pos h hB)]
  · rw [zero_div]
  · rw [edge_pos h, edge_pos (div_pos h hB)]

/-- Fixed-endpoint velocity kernel including the displacement contribution. -/
def fixedCorrelator (m β d : ℝ) (N : ℕ) (t u : ℝ) : ℝ :=
  fixedVelocity m β N t u + (d / β) ^ 2 / (4 * π ^ 2)

theorem periodic_kernel {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ) (N : ℕ) (t u : ℝ) :
    modeVelocity m β d N t u =
      rotorContactSusceptibility m / β * kernel N ((t - u) / β) + rotorSmoothTerm m β d := by
  rw [modeVelocity_eq hm hβ, density]
  field_simp

theorem fixed_kernel {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ) (N : ℕ) (t u : ℝ) :
    fixedCorrelator m β d N t u = rotorContactSusceptibility m / (2 * β) *
      (kernel N ((t - u) / (2 * β)) + kernel N ((t + u) / (2 * β))) + rotorSmoothTerm m β d := by
  have h2 : 0 < 2 * β := by positivity
  have e : 2 * rotorSmoothTerm m (2 * β) 0 + (d / β) ^ 2 / (4 * π ^ 2) = rotorSmoothTerm m β d := by
    simp only [rotorSmoothTerm]
    have := pi_pos
    field_simp
    ring
  rw [fixedCorrelator, fixedVelocity, periodic_kernel hm h2, periodic_kernel hm h2, sub_neg_eq_add,
    ← e]
  ring

/-- Weight of the insertion `u ∈ [0,β]` in the window `[a,b]` for fixed endpoints. An insertion at
an end of the interval has full weight in every window that reaches it. -/
def fixedWeight (β u a b : ℝ) : ℝ :=
  if u = 0 then (if a = 0 then 1 else 0)
  else if u = β then (if b = β then 1 else 0)
  else edge (b - u) - edge (a - u)

theorem kernel_pair_int (N : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun t => kernel N (g t) * f t) volume a b :=
  (((kernel_cont N).comp hg).mul hf).intervalIntegrable _ _

/-- For `m, β > 0` and `u ∈ [0,β]`, the cutoff limit of the fixed-endpoint kernel on a window
`0 ≤ a < b ≤ β` against a `C¹` function that need not be periodic. -/
theorem fixed_pairing {m β u a b : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ) (hu : u ∈ Set.Icc 0 β)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ β) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun N => ∫ t in a..b, fixedCorrelator m β d N t u * f t) atTop
      (𝓝 (rotorContactSusceptibility m * (fixedWeight β u a b * f u) +
        rotorSmoothTerm m β d * ∫ t in a..b, f t)) := by
  have h2 : 0 < 2 * β := by positivity
  have hc := hf.continuous
  have split (N : ℕ) : (∫ t in a..b, fixedCorrelator m β d N t u * f t) =
      rotorContactSusceptibility m / (2 * β) *
        ((∫ t in a..b, kernel N ((t - u) / (2 * β)) * f t) +
          ∫ t in a..b, kernel N ((t + u) / (2 * β)) * f t) +
        rotorSmoothTerm m β d * ∫ t in a..b, f t := by
    have i1 := kernel_pair_int N hc (g := fun t => (t - u) / (2 * β)) (by fun_prop) a b
    have i2 := kernel_pair_int N hc (g := fun t => (t + u) / (2 * β)) (by fun_prop) a b
    rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((i1.add i2).const_mul _)
        ((hc.intervalIntegrable _ _).const_mul _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [fixed_kernel hm hβ]
    ring
  simp_rw [split]
  have p1 := pair_scaled h2 (u := u) (by linarith [hu.2]) hab.le (by linarith [hu.1]) hf
  rw [edge_div h2, edge_div h2] at p1
  have fin {W : ℝ} (h : Tendsto (fun N => ∫ t in a..b, kernel N ((t + u) / (2 * β)) * f t) atTop
      (𝓝 (2 * β * W)))
      (e : (edge (b - u) - edge (a - u)) * f u + W = fixedWeight β u a b * f u) :
      Tendsto (fun N => rotorContactSusceptibility m / (2 * β) *
        ((∫ t in a..b, kernel N ((t - u) / (2 * β)) * f t) +
          ∫ t in a..b, kernel N ((t + u) / (2 * β)) * f t) +
        rotorSmoothTerm m β d * ∫ t in a..b, f t) atTop
        (𝓝 (rotorContactSusceptibility m * (fixedWeight β u a b * f u) +
          rotorSmoothTerm m β d * ∫ t in a..b, f t)) := by
    convert ((p1.add h).const_mul (rotorContactSusceptibility m / (2 * β))).add_const
      (rotorSmoothTerm m β d * ∫ t in a..b, f t) using 3
    rw [← e]
    field_simp
  by_cases u0 : u = 0
  · refine fin (W := (edge (b - u) - edge (a - u)) * f u) ?_ ?_
    · simpa [u0] using p1
    · rw [fixedWeight, ite_eq_left u0, u0, sub_zero, sub_zero, edge_pos (ha.trans_lt hab)]
      rcases ha.eq_or_lt with h | h
      · rw [← h, edge_zero, ite_eq_left rfl]
        ring
      · rw [edge_pos h, ite_eq_right h.ne']
        ring
  by_cases uβ : u = β
  · have per (N : ℕ) (t : ℝ) : kernel N ((t + u) / (2 * β)) = kernel N ((t - u) / (2 * β)) := by
      rw [← kernel_periodic N ((t - u) / (2 * β)), uβ]
      congr 1
      field_simp
      ring
    refine fin (W := (edge (b - u) - edge (a - u)) * f u) ?_ ?_
    · simp_rw [per]
      exact p1
    · rw [fixedWeight, ite_eq_right u0, ite_eq_left uβ, uβ, edge_neg (sub_neg.mpr (hab.trans_le hb))]
      rcases hb.eq_or_lt with h | h
      · rw [h, sub_self, edge_zero, ite_eq_left rfl]
        ring
      · rw [edge_neg (sub_neg.mpr h), ite_eq_right h.ne]
        ring
  · have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm u0)
    have hu1 : u < β := lt_of_le_of_ne hu.2 uβ
    refine fin (W := 0) ?_ ?_
    · have h := pair_scaled h2 (u := -u) (a := a) (b := b) (by linarith) hab.le (by linarith) hf
      rw [edge_div h2, edge_div h2, sub_neg_eq_add, sub_neg_eq_add, edge_pos (by linarith),
        edge_pos (by linarith), sub_self, zero_mul] at h
      simpa only [sub_neg_eq_add] using h
    · rw [fixedWeight, ite_eq_right u0, ite_eq_right uβ, add_zero]

/-- For `m, β > 0` and `u ∈ [0,β]`, the cutoff limit of the fixed-endpoint kernel over a window
`0 ≤ a < b ≤ β`. -/
theorem fixed_windows {m β u a b : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ) (hu : u ∈ Set.Icc 0 β)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ β) :
    Tendsto (fun N => ∫ t in a..b, fixedCorrelator m β d N t u) atTop
      (𝓝 (rotorContactSusceptibility m * fixedWeight β u a b +
        (b - a) * rotorSmoothTerm m β d)) := by
  simpa [mul_comm] using fixed_pairing hm hβ d hu ha hab hb (f := fun _ => 1) contDiff_const

theorem fixedWeight_full {β u : ℝ} (hu : u ∈ Set.Icc 0 β) : fixedWeight β u 0 β = 1 := by
  unfold fixedWeight
  by_cases h1 : u = 0
  · simp [h1]
  by_cases h2 : u = β
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left rfl]
  rw [ite_eq_right h1, ite_eq_right h2, edge_pos (sub_pos.mpr (lt_of_le_of_ne hu.2 h2)),
    edge_neg (by linarith [lt_of_le_of_ne hu.1 (Ne.symm h1)])]
  norm_num

/-- For `m, β > 0` and a `C¹` function `f`, the cutoff limit on the whole interval gives `f u` weight one
at every insertion `u ∈ [0,β]`, including both ends. -/
theorem fixed_test {m β u : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ) (hu : u ∈ Set.Icc 0 β)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (fun N => ∫ t in (0:ℝ)..β, fixedCorrelator m β d N t u * f t) atTop
      (𝓝 (rotorContactSusceptibility m * f u + rotorSmoothTerm m β d * ∫ t in (0:ℝ)..β, f t)) := by
  simpa [fixedWeight_full hu] using fixed_pairing hm hβ d hu le_rfl hβ le_rfl hf

/-- For `m, β > 0` the fixed-endpoint integral over `[0,β]` is independent of the cutoff and of the
insertion. -/
theorem fixed_full {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u : ℝ) (N : ℕ) :
    (∫ t in (0:ℝ)..β, fixedCorrelator m β d N t u) = d ^ 2 / (4 * π ^ 2 * β) := by
  have h2 : 0 < 2 * β := by positivity
  have ev (t : ℝ) : modeVelocity m (2 * β) 0 N t (-u) = modeVelocity m (2 * β) 0 N (-t) u := by
    rw [periodic_kernel hm h2, periodic_kernel hm h2, ← kernel_even]
    congr 3
    ring
  have hc (w : ℝ) : Continuous fun t => modeVelocity m (2 * β) 0 N t w := by
    unfold modeVelocity
    fun_prop
  have hr : (∫ t in (0:ℝ)..β, modeVelocity m (2 * β) 0 N t (-u)) =
      ∫ t in -β..0, modeVelocity m (2 * β) 0 N t u := by
    simp_rw [ev]
    rw [intervalIntegral.integral_comp_neg (fun t => modeVelocity m (2 * β) 0 N t u), neg_zero]
  have hp := period_integral hm h2 0 (-β) u N
  rw [RotorWindow.full_window _ _ _ hm h2, show -β + 2 * β = β by ring,
    ← intervalIntegral.integral_add_adjacent_intervals ((hc u).intervalIntegrable _ 0)
      ((hc u).intervalIntegrable _ _), ← hr] at hp
  simp only [fixedCorrelator, fixedVelocity]
  have hs : Continuous fun t => modeVelocity m (2 * β) 0 N t u + modeVelocity m (2 * β) 0 N t (-u) :=
    (hc u).add (hc (-u))
  rw [intervalIntegral.integral_add (hs.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add ((hc u).intervalIntegrable _ _)
      ((hc (-u)).intervalIntegrable _ _), intervalIntegral.integral_const,
    add_comm (∫ t in (0:ℝ)..β, modeVelocity m (2 * β) 0 N t u), hp, smul_eq_mul]
  have := pi_pos
  field_simp
  ring

/-- Contribution of the insertion to the periodic cutoff limit on `[a,b] ⊆ [0,β]`. At an end of
the interval it is shared between `f 0` and `f β`. -/
def periodicTerm (β u a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  if u = 0 ∨ u = β then (if a = 0 then f 0 / 2 else 0) + (if b = β then f β / 2 else 0)
  else (edge (b - u) - edge (a - u)) * f u

/-- Periodic-mode counterpart of `fixed_pairing` under the same hypotheses. -/
theorem periodic_pairing {m β u a b : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ)
    (hu : u ∈ Set.Icc 0 β) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ β) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) :
    Tendsto (fun N => ∫ t in a..b, modeVelocity m β d N t u * f t) atTop
      (𝓝 (rotorContactSusceptibility m * periodicTerm β u a b f +
        rotorSmoothTerm m β d * ∫ t in a..b, f t)) := by
  have hc := hf.continuous
  have split (N : ℕ) : (∫ t in a..b, modeVelocity m β d N t u * f t) =
      rotorContactSusceptibility m / β * (∫ t in a..b, kernel N ((t - u) / β) * f t) +
        rotorSmoothTerm m β d * ∫ t in a..b, f t := by
    have i1 := kernel_pair_int N hc (g := fun t => (t - u) / β) (by fun_prop) a b
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (i1.const_mul _) ((hc.intervalIntegrable _ _).const_mul _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [periodic_kernel hm hβ]
    ring
  simp_rw [split]
  suffices h : Tendsto (fun N => ∫ t in a..b, kernel N ((t - u) / β) * f t) atTop
      (𝓝 (β * periodicTerm β u a b f)) by
    convert (h.const_mul (rotorContactSusceptibility m / β)).add_const
      (rotorSmoothTerm m β d * ∫ t in a..b, f t) using 3
    field_simp
  by_cases h : u = 0 ∨ u = β
  · obtain ⟨p, hp1, hp2⟩ := exists_between hab
    have per (N : ℕ) (t : ℝ) : kernel N ((t - u) / β) = kernel N ((t - 0) / β) ∧
        kernel N ((t - u) / β) = kernel N ((t - β) / β) := by
      have e : kernel N ((t - β) / β) = kernel N ((t - 0) / β) := by
        rw [← kernel_periodic N ((t - β) / β)]
        congr 1
        field_simp
        ring
      rcases h with rfl | rfl
      · exact ⟨rfl, e.symm⟩
      · exact ⟨e, rfl⟩
    have h1 := pair_scaled hβ (u := 0) (a := a) (b := p) (by linarith) hp1.le (by linarith) hf
    have h2 := pair_scaled hβ (u := β) (a := p) (b := b) (by linarith) hp2.le (by linarith) hf
    rw [edge_div hβ, edge_div hβ] at h1 h2
    have e : β * periodicTerm β u a b f = β * ((edge (p - 0) - edge (a - 0)) * f 0) +
        β * ((edge (b - β) - edge (p - β)) * f β) := by
      rw [periodicTerm, ite_eq_left h, sub_zero, sub_zero, edge_pos (ha.trans_lt hp1),
        edge_neg (sub_neg.mpr (hp2.trans_le hb)), ← mul_add]
      congr 2
      · rcases ha.eq_or_lt with h | h
        · rw [← h, edge_zero, ite_eq_left rfl]
          ring
        · rw [edge_pos h, ite_eq_right h.ne']
          ring
      · rcases hb.eq_or_lt with h | h
        · rw [h, sub_self, edge_zero, ite_eq_left rfl]
          ring
        · rw [edge_neg (sub_neg.mpr h), ite_eq_right h.ne]
          ring
    rw [e]
    refine (h1.add h2).congr fun N => ?_
    simp_rw [← fun t => (per N t).1, ← fun t => (per N t).2]
    exact intervalIntegral.integral_add_adjacent_intervals
      (kernel_pair_int N hc (g := fun t => (t - u) / β) (by fun_prop) a p)
      (kernel_pair_int N hc (g := fun t => (t - u) / β) (by fun_prop) p b)
  · have h' := not_or.mp h
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h'.1)
    have hu1 : u < β := lt_of_le_of_ne hu.2 h'.2
    have h1 := pair_scaled hβ (u := u) (a := a) (b := b) (by linarith) hab.le (by linarith) hf
    rw [edge_div hβ, edge_div hβ] at h1
    rwa [periodicTerm, ite_eq_right h]

/-- For `β > 0` the contact weights of the two boundary conditions on `[a,b]` coincide exactly when
`u` is neither `0` nor `β`, or `a = 0` and `b = β` hold together or fail together. -/
theorem windows_agree_iff {β u a b : ℝ} (hβ : 0 < β) :
    fixedWeight β u a b = periodicTerm β u a b (fun _ => 1) ↔
      (u ≠ 0 ∧ u ≠ β) ∨ (a = 0 ↔ b = β) := by
  unfold fixedWeight periodicTerm
  by_cases h0 : u = 0
  · by_cases h1 : a = 0 <;> by_cases h2 : b = β <;> simp [h0, h1, h2]
    norm_num
  · by_cases h3 : u = β
    · by_cases h1 : a = 0 <;> by_cases h2 : b = β <;>
        simp [h3, h1, h2, hβ.ne']
      norm_num
    · simp [h0, h3]

/-- For `u ∈ [0,β]` and test functions on the whole interval the contact terms coincide exactly when
`u` is interior or `f 0 = f β`. -/
theorem tests_agree_iff {β u : ℝ} (hu : u ∈ Set.Icc 0 β) (f : ℝ → ℝ) :
    f u = periodicTerm β u 0 β f ↔ (u ≠ 0 ∧ u ≠ β) ∨ f 0 = f β := by
  unfold periodicTerm
  by_cases h0 : u = 0
  · simp only [h0, true_or, ite_true, ne_eq, not_true, false_and, false_or]
    constructor <;> intro h <;> linarith
  · by_cases h3 : u = β
    · simp only [h3, or_true, ite_true, ne_eq, not_true, and_false, false_or]
      constructor <;> intro h <;> linarith
    · rw [ite_eq_right (not_or.mpr ⟨h0, h3⟩), edge_pos (sub_pos.mpr (lt_of_le_of_ne hu.2 h3)),
        edge_neg (by linarith [lt_of_le_of_ne hu.1 (Ne.symm h0)])]
      simp only [ne_eq, h0, h3, not_false_eq_true, and_self, true_or, iff_true]
      ring

end FixedEndpoints

def window_exact_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.window_exact"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def window_joint_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.window_joint"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def window_infinite_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.window_infinite"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def drift_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.drift_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def fixed_window_joint_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.fixed_window_joint"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def fixed_window_infinite_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.fixed_window_infinite"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def iterated_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.iterated"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def share_crossings_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.share_crossings"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def fixed_full_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.fixed_full"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def fixed_pairing_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.fixed_pairing"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def fixed_windows_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.fixed_windows"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def fixed_test_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.fixed_test"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def periodic_pairing_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.periodic_pairing"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def windows_agree_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.windows_agree_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def tests_agree_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_131.tests_agree_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_131
