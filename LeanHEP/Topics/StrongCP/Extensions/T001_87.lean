import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_81

/-!
# Finite Bessel sums at the quarter turn

We specialize the sector weights of Ai:2022htq (arXiv:2205.15093v1,
`CP_proceedings_arxiv.tex` L147–149, EQ-02) to a symmetric finite
window and a phase of π/2. For every cutoff M there is a unique positive
point where the absolute deviation of the sum from one equals one.
There the sum vanishes for M ≡ 2, 3 mod 4 and equals two for M ≡ 0, 1.

Write λ for the positive root of Φ(λ) − λ = 0 and d = √(1 + λ²)/λ.
On each residue class the difference between the center and λM + log(M)/(2d)
converges to the explicit constant in `offset`. For unit mass z = 1 and
coupling β(s) = s/2, the complex right insertion at a fixed offset u from
the center tends to `insertionProfile r u`. This holds for every u on
residues r = 0, 1 and for u ≠ 0 on residues r = 2, 3. At phase π the
corresponding profiles in T001_69 are real and their denominators alternate between even and odd
cutoffs. Here the boundary contribution to the denominator changes sign in
pairs of cutoff classes, and the imaginary boundary term depends on parity.

The correlator in EQ-03 (L151–157) takes the volume limit at fixed cutoff
before removing the cutoff (LIMIT-03, L172). Our window varies both
parameters together with the Bessel argument per unit cutoff tending
to the critical slope.

Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_87

noncomputable section

open Real
open Set
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
open LeanHEP.Topics.StrongCP.Extensions.T001_74
open LeanHEP.Topics.StrongCP.Extensions.T001_81
open Filter
open Topology
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.Extensions.T001_69
open LeanHEP.Topics.StrongCP.Extensions.T001_74.Transition
open LeanHEP
open LeanHEP.Topics.StrongCP.SmallVolumeConverse

/-! ## Finite sums and their centers -/

/-- Adding an odd sector leaves the real quarter-angle sum unchanged. -/
theorem quarter_odd_eq_even (k : ℕ) :
    ZReal (π / 2) (2 * k + 1) = ZReal (π / 2) (2 * k) := by
  funext x
  rw [ZReal_succ]
  have harg : ((2 * k + 1 : ℕ) : ℝ) * (π / 2) = k * π + π / 2 := by push_cast; ring
  rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
  ring

lemma quarter_even_step (k : ℕ) (x : ℝ) :
    ZReal (π / 2) (2 * (k + 1)) x = ZReal (π / 2) (2 * k) x +
      2 * (-1 : ℝ) ^ (k + 1) * besselI ((2 * (k + 1) : ℕ) : ℤ) x := by
  have hn : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [hn, ZReal_succ, quarter_odd_eq_even]
  have harg : (((2 * k + 1 + 1 : ℕ) : ℝ)) * (π / 2) = ((k + 1 : ℕ) : ℝ) * π := by
    push_cast; ring
  rw [harg, Real.cos_nat_mul_pi]

lemma hasDerivAt_even_quarter (k : ℕ) (x : ℝ) :
    HasDerivAt (ZReal (π / 2) (2 * k))
      ((-1 : ℝ)^k * besselI ((2 * k + 1 : ℕ) : ℤ) x) x := by
  induction k with
  | zero =>
    have h := besselI_deriv 0 x
    have href : besselI (-1) x = besselI 1 x := by simpa using reflected (1 : ℕ) x
    simpa [funext (ZReal_zero_order (π / 2)), href, add_halves] using h
  | succ k ih =>
    rw [funext (quarter_even_step k)]
    have hd := besselI_deriv ((2 * (k + 1) : ℕ) : ℤ) x
    rw [show ((2 * (k + 1) : ℕ) : ℤ) - 1 = ((2 * k + 1 : ℕ) : ℤ) by omega,
      show ((2 * (k + 1) : ℕ) : ℤ) + 1 = ((2 * (k + 1) + 1 : ℕ) : ℤ) by omega] at hd
    convert ih.fun_add (hd.const_mul (2 * (-1 : ℝ)^(k + 1))) using 1
    rw [pow_succ]; ring

/-- The order of the single Bessel function in the differentiated finite sum. -/
def boundaryOrder (M : ℕ) : ℕ := 2 * (M / 2) + 1

theorem hasDerivAt_quarter (M : ℕ) (x : ℝ) :
    HasDerivAt (ZReal (π / 2) M)
      ((-1 : ℝ)^(M / 2) * besselI (boundaryOrder M) x) x := by
  have hpair : ZReal (π / 2) M = ZReal (π / 2) (2 * (M / 2)) := by
    rcases (show M = 2 * (M / 2) ∨ M = 2 * (M / 2) + 1 by omega) with he | ho
    · exact congrArg (ZReal (π / 2)) he
    · exact (congrArg (ZReal (π / 2)) ho).trans (quarter_odd_eq_even _)
  rw [hpair]
  exact hasDerivAt_even_quarter _ x

/-- The sign follows the pair of consecutive cutoffs that give the same finite sum. -/
def signedDeviation (M : ℕ) (x : ℝ) : ℝ := (-1 : ℝ)^(M / 2) * (ZReal (π / 2) M x - 1)

theorem hasDerivAt_signedDeviation (M : ℕ) (x : ℝ) :
    HasDerivAt (signedDeviation M) (besselI (boundaryOrder M) x) x := by
  have hd := ((hasDerivAt_quarter M x).sub_const 1).const_mul ((-1 : ℝ)^(M/2))
  change HasDerivAt (signedDeviation M)
    ((-1 : ℝ)^(M/2) * ((-1 : ℝ)^(M/2) * besselI (boundaryOrder M) x)) x at hd
  rcases neg_one_pow_eq_or ℝ (M / 2) with h | h <;> simpa only [h, one_mul, neg_one_mul, neg_neg] using hd

theorem signedDeviation_at_zero (M : ℕ) : signedDeviation M 0 = 0 := by
  simp [signedDeviation, ZReal_at_zero]

theorem signedDeviation_strictMonoOn (M : ℕ) : StrictMonoOn (signedDeviation M) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ =>
    (hasDerivAt_signedDeviation M x).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hasDerivAt_signedDeviation M x).deriv]
  exact order_positive _ hx

theorem besselI_succ_strictMonoOn (n : ℕ) :
    StrictMonoOn (besselI ((n + 1 : ℕ) : ℤ)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (besselI_continuous _).continuousOn
    fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(besselI_deriv _ x).deriv,
    show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega]
  exact div_pos (add_pos (order_positive n hx) (order_positive (n+2) hx)) (by norm_num)

/-- At fixed cutoff the accumulated boundary term reaches one at a unique positive argument. -/
theorem existsUnique_signedDeviation_eq_one (M : ℕ) :
    ∃! x : ℝ, 0 < x ∧ signedDeviation M x = 1 := by
  let c := besselI (boundaryOrder M) 1
  have hc : 0 < c := order_positive _ (by norm_num)
  let b := 1 + 2 / c
  have hb : 1 < b := lt_add_of_pos_right _ (div_pos (by norm_num) hc)
  have hcont : Continuous (signedDeviation M) := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_signedDeviation M x).continuousAt
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (signedDeviation M)
    (besselI (boundaryOrder M)) hb hcont.continuousOn (fun t _ => hasDerivAt_signedDeviation M t)
  have hct : c ≤ besselI (boundaryOrder M) t :=
    (besselI_succ_strictMonoOn (2*(M/2))).monotoneOn (by norm_num)
      (show 0 ≤ t by linarith [ht.1]) ht.1.le
  rw [eq_div_iff (sub_pos.mpr hb).ne'] at h
  have h2 : c * (b - 1) = 2 := by dsimp [b]; field_simp [hc.ne']; ring
  have h01 : signedDeviation M 0 < signedDeviation M 1 :=
    signedDeviation_strictMonoOn M (by simp) (by simp) (by norm_num)
  rw [signedDeviation_at_zero] at h01
  have hbound : 1 < signedDeviation M b := by
    linarith [mul_le_mul_of_nonneg_right hct (sub_nonneg.mpr hb.le)]
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Ioo (show 0 ≤ b by linarith)
    hcont.continuousOn (show 1 ∈ Ioo (signedDeviation M 0) (signedDeviation M b) from
      ⟨by rw [signedDeviation_at_zero]; norm_num, hbound⟩)
  exact ⟨x, ⟨hx.1, hxeq⟩, fun y hy =>
    (signedDeviation_strictMonoOn M).injOn hy.1.le hx.1.le (hy.2.trans hxeq.symm)⟩

/-- The unique positive argument at which the finite sum departs from one by one unit. -/
def center (M : ℕ) : ℝ := (existsUnique_signedDeviation_eq_one M).exists.choose

theorem center_pos (M : ℕ) : 0 < center M :=
  (existsUnique_signedDeviation_eq_one M).exists.choose_spec.1

theorem signedDeviation_center (M : ℕ) : signedDeviation M (center M) = 1 :=
  (existsUnique_signedDeviation_eq_one M).exists.choose_spec.2

theorem center_eq_iff (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x = center M ↔ signedDeviation M x = 1 := by
  constructor
  · rintro rfl; exact signedDeviation_center M
  · intro h
    exact (signedDeviation_strictMonoOn M).injOn hx (center_pos M).le
      (h.trans (signedDeviation_center M).symm)

theorem signedDeviation_eq_abs (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    signedDeviation M x = |ZReal (π / 2) M x - 1| := by
  have hn := (signedDeviation_strictMonoOn M).monotoneOn (a := 0) (b := x) (by simp) hx hx
  rw [signedDeviation_at_zero] at hn
  calc
    _ = |signedDeviation M x| := (abs_of_nonneg hn).symm
    _ = _ := by simp [signedDeviation, abs_mul, abs_pow]

theorem abs_sub_one_center (M : ℕ) : |ZReal (π / 2) M (center M) - 1| = 1 := by
  rw [← signedDeviation_eq_abs M (center_pos M).le, signedDeviation_center]

lemma quarter_sign_pos {M : ℕ} (h : M % 4 = 0 ∨ M % 4 = 1) :
    (-1 : ℝ)^(M/2) = 1 := by
  rw [neg_one_pow_eq_pow_mod_two, show M / 2 % 2 = 0 by omega, pow_zero]

lemma quarter_sign_neg {M : ℕ} (h : M % 4 = 2 ∨ M % 4 = 3) :
    (-1 : ℝ)^(M/2) = -1 := by
  rw [neg_one_pow_eq_pow_mod_two, show M / 2 % 2 = 1 by omega, pow_one]

theorem quarter_strictMonoOn {M : ℕ} (h : M % 4 = 0 ∨ M % 4 = 1) :
    StrictMonoOn (ZReal (π / 2) M) (Ici 0) := by
  intro a ha b hb hab
  simpa [signedDeviation, quarter_sign_pos h] using signedDeviation_strictMonoOn M ha hb hab

theorem quarter_strictAntiOn {M : ℕ} (h : M % 4 = 2 ∨ M % 4 = 3) :
    StrictAntiOn (ZReal (π / 2) M) (Ici 0) := by
  intro a ha b hb hab
  simpa [signedDeviation, quarter_sign_neg h] using signedDeviation_strictMonoOn M ha hb hab

theorem quarter_level_two_iff {M : ℕ} (h : M % 4 = 0 ∨ M % 4 = 1) {x : ℝ} (hx : 0 ≤ x) :
    ZReal (π / 2) M x = 2 ↔ x = center M := by
  rw [center_eq_iff M hx, signedDeviation, quarter_sign_pos h, one_mul]
  constructor <;> intro he <;> linarith

theorem quarter_zero_iff {M : ℕ} (h : M % 4 = 2 ∨ M % 4 = 3) {x : ℝ} (hx : 0 ≤ x) :
    Z (π / 2) M x = 0 ↔ x = center M := by
  rw [Z_eq_ofReal, Complex.ofReal_eq_zero, center_eq_iff M hx, signedDeviation, quarter_sign_neg h]
  constructor <;> intro he <;> linarith

/-! ## The Bessel coefficient in the moving window -/

/-- Unique positive zero of the absolute exponential rate. -/
def crit : ℝ := (unique_rate_zero (c := 0) (by norm_num) (by norm_num)).exists.choose

lemma crit_spec : 0 < crit ∧ rate 0 crit = 0 :=
  (unique_rate_zero (c := 0) (by norm_num) (by norm_num)).exists.choose_spec

lemma crit_pos : 0 < crit := crit_spec.1
lemma crit_rate : rate 0 crit = 0 := crit_spec.2

/-- Derivative of the absolute rate at its zero. -/
def speed : ℝ := PhiDeriv crit - 1

lemma speed_pos : 0 < speed := by
  unfold speed
  linarith [PhiDeriv_gt_two crit_pos]

def window (M : ℕ) (v : ℝ) : ℝ := crit * M + log M / (2 * speed) + v

def amplitude : ℝ := exp (-(log (√(1 + crit ^ 2)) / 2)) / (√2 * √π)

lemma amplitude_pos : 0 < amplitude := by unfold amplitude; positivity

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {u : ι → ℝ} {v : ℝ}

theorem window_div_tendsto (hN : Tendsto N l atTop) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => window (N i) (u i) / (N i : ℝ)) l (𝓝 crit) := by
  have hn : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h := ((log_div_nat_tendsto_zero.comp hN).div_const (2 * speed)).add (hu.div_atTop hn)
  have he := h.const_add crit
  rw [zero_div, add_zero, add_zero] at he
  refine he.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with i hi
  have hp : (0 : ℝ) < N i := Nat.cast_pos.mpr hi
  change crit + (log (N i) / N i / (2 * speed) + u i / N i) = _
  unfold window
  field_simp [hp.ne', speed_pos.ne']
  ring

lemma prefactor_moving {x : ι → ℝ}
    (hN : Tendsto N l atTop) (hx : Tendsto (fun i => x i / (N i : ℝ)) l (𝓝 crit))
    (hpos : ∀ᶠ i in l, 0 < x i) :
    Tendsto (fun i => log (besselNorm (N i) (x i)) - Psi (N i) (x i)) l
      (𝓝 (-(log (√(1 + crit ^ 2)) / 2))) := by
  have hM := hN.eventually (eventually_ge_atTop 1)
  have hn : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hrem : Tendsto (fun i => remainder (N i) (x i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hx.div_atTop hn)
    filter_upwards [hM, hpos] with i hi hi'
    rw [Real.norm_eq_abs]
    exact (remainder_bound hi hi').trans_eq (by ring)
  have hrad : Tendsto (fun i => radius (N i) (x i) / (N i : ℝ)) l
      (𝓝 (√(1 + crit ^ 2))) := by
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.add (hx.pow 2))).congr' ?_
    filter_upwards [hM] with i hi
    have hp : (0 : ℝ) < N i := Nat.cast_pos.mpr hi
    change √(1 + (x i / (N i : ℝ)) ^ 2) = _
    rw [show 1 + (x i / (N i : ℝ)) ^ 2 = ((N i : ℝ) ^ 2 + x i ^ 2) / (N i) ^ 2 by
          field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
    rfl
  have hslope : Tendsto (fun i => slopeTerm (N i) (x i) / radius (N i) (x i)) l
      (𝓝 1) := by
    have hh : Tendsto (fun i => 1 / (N i : ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn
    have hh' := (tendsto_const_nhds (x := (1 : ℝ))).sub hh
    rw [sub_zero] at hh'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh' tendsto_const_nhds ?_ ?_
    · filter_upwards [hM, hpos] with i hi hi'
      have hp : (0 : ℝ) < N i := Nat.cast_pos.mpr hi
      have hr := radius_pos hi (x i)
      have hR : (N i : ℝ) ≤ radius (N i) (x i) := Real.le_sqrt_of_sq_le (by nlinarith)
      have hgap := (gap_bounds hi hi').2.1
      rw [le_div_iff₀ hr]
      field_simp
      nlinarith
    · filter_upwards [hM, hpos] with i hi hi'
      exact (div_le_one (radius_pos hi _)).mpr (sub_nonneg.mp (gap_bounds hi hi').1)
  have h := hrem.sub (((hrad.log (sqrt_one_add_sq_pos _).ne').add
    (hslope.sub (tendsto_const_nhds (x := (1 : ℝ))))).div_const 2)
  simpa only [remainder, sub_self, add_zero, zero_sub, add_sub_cancel_right] using h

lemma exponent_moving (hN : Tendsto N l atTop) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => (N i : ℝ) * Phi (window (N i) (u i) / N i) -
      log (N i) / 2 - window (N i) (u i)) l (𝓝 (speed * v)) := by
  let d := fun i => log (N i) / (2 * speed) + u i
  have hn : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlog : Tendsto (fun i => log (N i)) l atTop := Real.tendsto_log_atTop.comp hn
  have hd : Tendsto (fun i => d i / log (N i)) l (𝓝 ((2 * speed)⁻¹)) := by
    have h := (hu.div_atTop hlog).const_add ((2 * speed)⁻¹)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with i hi
    change (2 * speed)⁻¹ + u i / log (N i) = _
    dsimp [d]
    field_simp [hi.ne', speed_pos.ne']
  have hquad : Tendsto (fun i => (d i) ^ 2 / (N i : ℝ) / crit ^ 2) l (𝓝 0) := by
    have h := ((hd.pow 2).mul (log_sq_div_nat_tendsto_zero.comp hN)).div_const (crit ^ 2)
    rw [mul_zero, zero_div] at h
    refine h.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with i hi
    change (d i / log (N i)) ^ 2 * (log (N i) ^ 2 / N i) / crit ^ 2 = _
    field_simp [hi.ne']
  have hdp : ∀ᶠ i in l, 0 < d i := by
    filter_upwards [hd.eventually_const_lt (inv_pos.mpr (mul_pos (by norm_num) speed_pos)),
      hlog.eventually_gt_atTop 0] with i h hi
    exact (div_pos_iff_of_pos_right hi).mp h
  have hp0 : Phi crit = crit := by apply sub_eq_zero.mp; simpa [rate] using crit_rate
  let x := fun i => window (N i) (u i)
  have heq (i : ι) : x i = crit * N i + d i := by dsimp [x, window, d]; ring
  have he : Tendsto (fun i => (N i : ℝ) * crit + PhiDeriv crit * d i -
      N i * Phi (x i / N i)) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hquad ?_ ?_
    · filter_upwards [hN.eventually (eventually_ge_atTop 1), hdp] with i hi hi'
      have hn' : (0 : ℝ) < N i := Nat.cast_pos.mpr hi
      have hy : 0 < x i := by rw [heq]; exact add_pos (mul_pos crit_pos hn') hi'
      have h := mul_le_mul_of_nonneg_left (Phi_le_tangent (div_pos hy hn') crit_pos) hn'.le
      rw [hp0] at h
      change 0 ≤ _
      apply sub_nonneg.mpr
      refine h.trans_eq ?_
      rw [heq]
      field_simp
      ring
    · filter_upwards [hN.eventually (eventually_ge_atTop 1), hdp] with i hi hi'
      have hn' : (0 : ℝ) < N i := Nat.cast_pos.mpr hi
      have hy : crit ≤ x i / N i := (le_div_iff₀ hn').mpr (by rw [heq]; linarith)
      have h := mul_le_mul_of_nonneg_left (Phi_ge_quad crit_pos hy) hn'.le
      rw [hp0] at h
      rw [sub_le_comm]
      refine le_trans (le_of_eq ?_) h
      rw [heq]
      field_simp [crit_pos.ne']
      ring
  have h := (hu.const_mul speed).sub he
  rw [sub_zero] at h
  refine h.congr fun i => ?_
  change speed * u i - ((N i : ℝ) * crit + PhiDeriv crit * d i -
    N i * Phi (x i / N i)) = N i * Phi (x i / N i) - log (N i) / 2 - x i
  rw [heq]
  dsimp [d]
  have hs : PhiDeriv crit = speed + 1 := by unfold speed; ring
  rw [hs]
  field_simp [speed_pos.ne']
  ring

/-- Bessel coefficient at a bounded, convergent offset from the logarithmic window. -/
theorem bessel_window_tendsto (hN : Tendsto N l atTop) (hu : Tendsto u l (𝓝 v)) :
    Tendsto (fun i => besselI (N i) (window (N i) (u i))) l (𝓝 (amplitude * exp (speed * v))) := by
  let x := fun i => window (N i) (u i)
  have hx := window_div_tendsto hN hu
  have hpos : ∀ᶠ i in l, 0 < x i := by
    filter_upwards [hx.eventually_const_lt crit_pos, hN.eventually (eventually_ge_atTop 1)] with i hi hMi
    exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hMi)).mp hi
  have hpf := Real.continuous_exp.continuousAt.tendsto.comp (prefactor_moving hN hx hpos)
  have hg := Real.continuous_exp.continuousAt.tendsto.comp (exponent_moving hN hu)
  have hs := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hN).const_mul (√(2 : ℝ))
  have h := (hg.mul hpf).div hs (by positivity)
  have he : exp (speed * v) * exp (-(log (√(1 + crit ^ 2)) / 2)) / (√2 * √π) =
      amplitude * exp (speed * v) := by unfold amplitude; ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 1), hpos] with i hi hi'
  have hb := balance hi hi'
  have hr := besselRatio_pos (N i) hi'
  have hs' : 0 < Stirling.stirlingSeq (N i) := by
    have hn' : (0 : ℝ) < N i := Nat.cast_pos.mpr hi
    unfold Stirling.stirlingSeq
    positivity
  have hq : 1 + besselRatio (N i) (x i) ≠ 0 := by positivity
  rw [h_eq_exp_mul_besselI_mul_one_add_ratio _ hi'] at hb
  change exp ((N i : ℝ) * Phi (x i / N i) - log (N i) / 2 - x i) *
    exp (log (besselNorm (N i) (x i)) - Psi (N i) (x i)) / (√2 * Stirling.stirlingSeq (N i))
      = besselI (N i) (x i)
  rw [Real.exp_sub, hb]
  field_simp [hq, hs'.ne', (exp_pos _).ne']

/-! ## Residue classes and boundary terms -/

/-- Sign of the endpoint contribution at the quarter turn, for representatives `r < 4`. -/
def residueSign (r : ℕ) : ℝ := if r < 2 then 1 else -1

/-- Magnitude of the endpoint coefficient in the partition function for
r < 4 and geometric ratio 0 ≤ q < 1. -/
def residueAmplitude (r : ℕ) (q : ℝ) : ℝ :=
  if r % 2 = 0 then 2 * q ^ 2 / (1 + q ^ 2) else 2 * q / (1 + q ^ 2)

/-- Endpoint coefficient in the numerator, before multiplication by the residue sign. -/
def residueEdge (r : ℕ) (q : ℝ) : ℂ :=
  if r % 2 = 0 then (q : ℂ) - Complex.I / 2 else 1 - Complex.I * q / 2

/-- For M = 4k+r with fixed r < 4, the quarter-turn sum tends to
`residuePartition r (rho y) B` when xₖ/M → y > 0 and the endpoint
Bessel coefficient of order M at xₖ tends to B. -/
def residuePartition (r : ℕ) (q B : ℝ) : ℝ := 1 + residueSign r * residueAmplitude r q * B

lemma quarter_coefficients (k r : ℕ) (hr : r < 4) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (v : ℝ) :
    tailCoeff (π / 2) (4 * k + r) q = ↑(-(residueSign r * residueAmplitude r q)) ∧
    edgeModel (π / 2) (4 * k + r) v = (residueSign r : ℂ) * residueEdge r v := by
  let c (j : ℕ) := cos (((4 * k + j : ℕ) : ℝ) * (π / 2))
  let s (j : ℕ) := sin (((4 * k + j : ℕ) : ℝ) * (π / 2))
  have base : ((4 * k + 0 : ℕ) : ℝ) * (π / 2) = 0 + (k : ℤ) * (2 * π) := by
    push_cast; ring
  have hc : c 0 = 1 := by change cos _ = 1; rw [base, Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hs : s 0 = 0 := by change sin _ = 0; rw [base, Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have step (j : ℕ) : ((4 * k + (j + 1) : ℕ) : ℝ) * (π / 2) =
      ((4 * k + j : ℕ) : ℝ) * (π / 2) + π / 2 := by push_cast; ring
  have hc' (j : ℕ) : c (j+1) = -s j := by change cos _ = -sin _; rw [step, Real.cos_add_pi_div_two]
  have hs' (j : ℕ) : s (j+1) = c j := by change sin _ = cos _; rw [step, Real.sin_add_pi_div_two]
  rw [tailCoeff_eq_trig _ _ hq0 hq1, edgeModel_eq_trig, Real.cos_pi_div_two]
  change ((2 * q * (c (r+1) - q * c r) / (1 - 2 * q * 0 + q ^ 2) : ℝ) : ℂ) = _ ∧
    ((v * c r - c (r+1) : ℝ) : ℂ) - Complex.I / 2 * ((s (r+1) + v * s r : ℝ) : ℂ) = _
  interval_cases r <;> constructor <;>
    norm_num [hc', hs', show c 1 = -s 0 from hc' 0, show s 1 = c 0 from hs' 0,
      show c 2 = -s 1 from hc' 1, show s 2 = c 1 from hs' 1,
      show c 3 = -s 2 from hc' 2, show s 3 = c 2 from hs' 2,
      show c 4 = -s 3 from hc' 3, show s 4 = c 3 from hs' 3, hc, hs,
      residueSign, residueAmplitude, residueEdge] <;> ring

lemma continuous_residueAmplitude (r : ℕ) : Continuous (residueAmplitude r) := by
  unfold residueAmplitude
  split_ifs <;> fun_prop (disch := intros; positivity)

lemma continuous_residueEdge (r : ℕ) : Continuous (residueEdge r) := by
  unfold residueEdge
  split_ifs <;> fun_prop

/-- Quarter-turn limits along M = 4k+r at fixed r < 4 when xₖ/M → y > 0
and the endpoint Bessel coefficient tends to B. The right insertion uses
strict cutoff M+1, z = 1 and β(s) = s/2 and requires a nonzero limiting partition sum. -/
theorem residue_sequence_profile {r : ℕ} (hr : r < 4) {x : ℕ → ℝ} {y B : ℝ} (hy : 0 < y)
    (hx : Tendsto (fun k : ℕ => x k / ((4*k+r : ℕ) : ℝ)) atTop (𝓝 y))
    (hB : Tendsto (fun k : ℕ => besselI (4*k+r : ℕ) (x k)) atTop (𝓝 B)) :
    Tendsto (fun k : ℕ => Z (π/2) (4*k+r) (x k)) atTop (𝓝 (residuePartition r (rho y) B : ℂ)) ∧
    (residuePartition r (rho y) B ≠ 0 →
      (∀ᶠ k : ℕ in atTop, partition coupling (π/2) (4*k+r+1) (x k) 1 ≠ 0) ∧
      Tendsto (fun k : ℕ => rightInsertion coupling (π/2) 1 (4*k+r+1) (x k)) atTop
        (𝓝 (-Complex.I/2 - (residueSign r : ℂ) * residueEdge r (rho y) * B /
          (residuePartition r (rho y) B : ℂ)))) := by
  let m (k : ℕ) := 4*k+r
  let q (k : ℕ) := rho (x k / m k)
  let b (k : ℕ) := besselI (m k) (x k)
  let z (k : ℕ) := Z (π/2) (m k) (x k)
  let d := residuePartition r (rho y) B
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 4*k+r by omega) tendsto_id
  have hmr := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hm
  have hmpos : ∀ᶠ k : ℕ in atTop, 1 ≤ m k := hm.eventually_ge_atTop 1
  have hxpos : ∀ᶠ k in atTop, 0 < x k := by
    filter_upwards [hx.eventually (lt_mem_nhds hy)] with k hk
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn (Nat.cast_nonneg _))) hk
  have hrhoc : Continuous rho := by unfold rho; fun_prop (disch := intros; positivity)
  have hq : Tendsto q atTop (𝓝 (rho y)) := hrhoc.continuousAt.tendsto.comp hx
  have hbr : Tendsto b atTop (𝓝 B) := hB
  have hbc : Tendsto (fun k => (b k : ℂ)) atTop (𝓝 (B : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hbr
  have hcoeff : Tendsto (fun k => residueSign r * residueAmplitude r (q k) * b k)
      atTop (𝓝 (residueSign r * residueAmplitude r (rho y) * B)) :=
    (((continuous_residueAmplitude r).continuousAt.tendsto.comp hq).const_mul _).mul hbr
  have hcoefc := Complex.continuous_ofReal.continuousAt.tendsto.comp hcoeff
  have hbound : Tendsto (fun k => 2 * q k / ((1-q k)^3 * (m k : ℝ)) * b k) atTop (𝓝 0) := by
    have hc := (hq.const_mul 2).div ((tendsto_const_nhds.sub hq).pow 3)
      (pow_ne_zero 3 (sub_ne_zero.mpr (rho_lt_one hy).ne'))
    simpa only [Pi.div_apply, Pi.sub_apply, Pi.pow_apply, div_div, Function.comp_apply, zero_mul] using! (hc.div_atTop hmr).mul hbr
  have herr : Tendsto (fun k => z k - ((residueSign r * residueAmplitude r (q k) * b k : ℝ) : ℂ) - 1)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hbound
    filter_upwards [hmpos, hxpos] with k hk hkx
    have hpos : 0 < x k / m k := div_pos hkx (Nat.cast_pos.mpr hk)
    have ht := corrected_tail (π/2) hk hkx
    change ‖z k + tailCoeff (π/2) (4*k+r) (q k) * (b k : ℂ) - (exp (x k * cos (π/2)) : ℂ)‖ ≤ _ at ht
    rw [(quarter_coefficients k r hr (rho_pos hpos).le (rho_lt_one hpos) 0).1] at ht
    simpa only [z, q, b, sub_eq_add_neg, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul,
      Real.cos_pi_div_two, mul_zero, Real.exp_zero, Complex.ofReal_one] using ht
  have hz : Tendsto z atTop (𝓝 (d : ℂ)) := by
    have hh := (herr.add_const 1).add hcoefc
    simpa [d, residuePartition, Function.comp_def, add_assoc] using! hh
  refine ⟨hz, fun hd => ?_⟩
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hnz := hz.eventually_ne hd'
  refine ⟨hnz.mono fun k h => by simpa only [partition_Z] using h, ?_⟩
  have hratio : Tendsto (fun k => besselRatio (m k) (x k)) atTop (𝓝 (rho y)) := by
    have herr' : Tendsto (fun k => besselRatio (m k) (x k) - q k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _)
        ((hmpos.and hxpos).mono fun k h => ratio_error h.1 h.2) (hq.div_atTop hmr)
    simpa using! herr'.add hq
  have hedge := (continuous_residueEdge r).continuousAt.tendsto.comp hratio
  have hcorrect : Tendsto (fun k => correction (π/2) (m k) (x k)) atTop
      (𝓝 ((residueSign r : ℂ) * residueEdge r (rho y) * B)) := by
    apply ((hedge.const_mul (residueSign r : ℂ)).mul hbc).congr' 
    filter_upwards [hxpos] with k hk
    have hmodel := (quarter_coefficients k r hr (show (0:ℝ) ≤ 0 by rfl)
      (show (0:ℝ) < 1 by norm_num) (besselRatio (m k) (x k))).2
    have he := scaled_correction (π/2) (m k) hk
    rw [hmodel] at he
    exact ((div_eq_iff (Complex.ofReal_ne_zero.mpr (order_positive (m k) hk).ne')).mp he).symm
  have hlim := tendsto_const_nhds (x := -Complex.I/2) |>.sub (hcorrect.div hz hd')
  apply hlim.congr'
  filter_upwards [hxpos, hnz] with k hk hkz
  rw [insertion_edge _ _ hk hkz, main_eq_trig, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [z, m, neg_div]

/-! ## Location and insertion at the exact center -/

lemma residue_atTop (r : ℕ) : Tendsto (fun k : ℕ => 4*k+r) atTop atTop :=
  tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩

lemma residueAmplitude_pos (r : ℕ) : 0 < residueAmplitude r (rho crit) := by
  have := rho_pos crit_pos
  unfold residueAmplitude
  split <;> positivity

/-- The constant term in the transition location on a fixed residue class. -/
def offset (r : ℕ) : ℝ := -log (residueAmplitude r (rho crit) * amplitude) / speed

lemma shifted_amplitude (r : ℕ) (u : ℝ) :
    amplitude * exp (speed * (offset r + u)) =
      exp (speed * u) / residueAmplitude r (rho crit) := by
  have ha := residueAmplitude_pos r
  have h := speed_pos.ne'
  rw [mul_add, exp_add, show speed * offset r = -log (residueAmplitude r (rho crit) * amplitude) by
    unfold offset; field_simp, Real.exp_neg, Real.exp_log (mul_pos ha amplitude_pos)]
  field_simp [ha.ne', amplitude_pos.ne']

lemma sign_four (k r : ℕ) (hr : r < 4) :
    (-1 : ℝ) ^ ((4*k+r)/2) = residueSign r := by
  rw [show (4*k+r)/2 = 2*k + r/2 by omega, pow_add, pow_mul]
  norm_num
  interval_cases r <;> norm_num [residueSign]

lemma sign_squared (r : ℕ) : residueSign r * residueSign r = 1 := by
  unfold residueSign
  split <;> norm_num

lemma deviation_window_limit (r : ℕ) (hr : r < 4) (u : ℝ) :
    Tendsto (fun k : ℕ => signedDeviation (4*k+r) (window (4*k+r) (offset r + u)))
      atTop (𝓝 (exp (speed*u))) := by
  have hN := residue_atTop r
  have hv := tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := offset r + u)
  have hz := (residue_sequence_profile hr crit_pos (window_div_tendsto hN hv)
    (bessel_window_tendsto hN hv)).1
  have hre := (Complex.continuous_re.tendsto _).comp hz
  have h := (hre.sub_const 1).const_mul (residueSign r)
  have he : residueSign r * (residuePartition r (rho crit)
      (amplitude * exp (speed * (offset r + u))) - 1) = exp (speed * u) := by
    rw [shifted_amplitude, residuePartition]
    have ha := (residueAmplitude_pos r).ne'
    calc
      _ = (residueSign r * residueSign r) * (residueAmplitude r (rho crit) *
            (exp (speed*u) / residueAmplitude r (rho crit))) := by ring
      _ = _ := by rw [sign_squared]; field_simp
  rw [← he]
  simpa only [signedDeviation, sign_four _ _ hr, Function.comp_apply, Z_eq_ofReal,
    Complex.ofReal_re] using h

lemma window_eventually_pos (r : ℕ) (v : ℝ) :
    ∀ᶠ k : ℕ in atTop, 0 < window (4*k+r) v := by
  have h := (window_div_tendsto (residue_atTop r) (tendsto_const_nhds (x := v))).eventually
    (lt_mem_nhds crit_pos)
  filter_upwards [h, eventually_ge_atTop 1] with k hk hk'
  have hm : 0 < ((4*k+r : ℕ) : ℝ) := by exact_mod_cast (show 0 < 4*k+r by omega)
  exact (div_pos_iff_of_pos_right hm).mp hk

/-- On each residue class the error after the linear and logarithmic terms
converges to a constant. For residues two and three this locates the unique positive zero. -/
theorem center_expansion (r : ℕ) (hr : r < 4) :
    Tendsto (fun k : ℕ => center (4*k+r) - window (4*k+r) 0) atTop (𝓝 (offset r)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hu : exp (speed * (b-offset r)) < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_pos_of_neg speed_pos (sub_neg.mpr hb))
    have hz := (deviation_window_limit r hr (b-offset r)).eventually (gt_mem_nhds hu)
    rw [show offset r + (b-offset r) = b by ring] at hz
    filter_upwards [hz, window_eventually_pos r b] with k hk hp
    have hlt : window (4*k+r) b < center (4*k+r) := by
      by_contra! hle
      have hh := (signedDeviation_strictMonoOn (4*k+r)).monotoneOn
        (mem_Ici.mpr (center_pos _).le) (mem_Ici.mpr hp.le) hle
      rw [signedDeviation_center] at hh
      linarith
    simp only [window, add_zero] at hlt ⊢
    linarith
  · intro b hb
    have hu : 1 < exp (speed * (b-offset r)) := Real.one_lt_exp_iff.mpr
      (mul_pos speed_pos (sub_pos.mpr hb))
    have hz := (deviation_window_limit r hr (b-offset r)).eventually (lt_mem_nhds hu)
    rw [show offset r + (b-offset r) = b by ring] at hz
    filter_upwards [hz, window_eventually_pos r b] with k hk hp
    have hlt : center (4*k+r) < window (4*k+r) b := by
      by_contra! hle
      have hh := (signedDeviation_strictMonoOn (4*k+r)).monotoneOn
        (mem_Ici.mpr hp.le) (mem_Ici.mpr (center_pos _).le) hle
      rw [signedDeviation_center] at hh
      linarith
    simp only [window, add_zero] at hlt ⊢
    linarith

lemma centered_denominator_ne (r : ℕ) {u : ℝ} (hu : r < 2 ∨ u ≠ 0) :
    1 + residueSign r * exp (speed*u) ≠ 0 := by
  by_cases hp : r < 2
  · simp only [residueSign, hp, ↓reduceIte, one_mul]
    positivity
  · have hn := hu.resolve_left hp
    simp only [residueSign, hp, ↓reduceIte, neg_one_mul]
    intro h
    have he : exp (speed*u) = 1 := by linarith
    exact (mul_ne_zero speed_pos.ne' hn) (by simpa only [Real.exp_eq_one_iff] using he)

/-- For z = 1 and β(s) = s/2 at phase π/2, the partition sum at the center
vanishes precisely for M ≡ 2, 3 mod 4. -/
theorem partition_at_center_eq_zero_iff (M : ℕ) :
    partition coupling (π / 2) (M+1) (center M) 1 = 0 ↔ M % 4 = 2 ∨ M % 4 = 3 := by
  rw [partition_Z]
  constructor
  · intro hz
    by_contra! h
    have hp : M % 4 = 0 ∨ M % 4 = 1 := by omega
    exact ((Z_pi_div_two_dichotomy M).1 hp _ (center_pos M)).2 hz
  · intro hr
    exact (quarter_zero_iff hr (center_pos M).le).mpr rfl

/-- Limit of the right insertion at phase π/2, z = 1 and β(s) = s/2, for a
fixed offset u from the center with nonzero limiting denominator.
The imaginary boundary term depends on the parity of the window radius. -/
def insertionProfile (r : ℕ) (u : ℝ) : ℂ :=
  -Complex.I/2 - (residueSign r : ℂ) * residueEdge r (rho crit) *
    ((exp (speed*u) / residueAmplitude r (rho crit) : ℝ) : ℂ) /
      ((1 + residueSign r * exp (speed*u) : ℝ) : ℂ)

/-- Fix r < 4 and u with r < 2 or u ≠ 0. At phase π/2, z = 1 and β(s) = s/2,
the right insertion converges to `insertionProfile r u` along M = 4k+r at
strict cutoff M+1 and volume `center M + u`. This volume is eventually
positive and the partition sum is eventually nonzero. -/
theorem insertion_at_center (r : ℕ) (hr : r < 4) (u : ℝ) (hu : r < 2 ∨ u ≠ 0) :
    (∀ᶠ k : ℕ in atTop, 0 < center (4*k+r)+u ∧
      partition coupling (π/2) ((4*k+r)+1) (center (4*k+r)+u) 1 ≠ 0) ∧
    Tendsto (fun k : ℕ => rightInsertion coupling (π/2) 1 ((4*k+r)+1) (center (4*k+r)+u))
      atTop (𝓝 (insertionProfile r u)) := by
  let v (k : ℕ) := center (4*k+r) - window (4*k+r) 0 + u
  have hv : Tendsto v atTop (𝓝 (offset r + u)) := (center_expansion r hr).add_const u
  have he (k : ℕ) : window (4*k+r) (v k) = center (4*k+r) + u := by
    unfold v window
    ring
  have hx := window_div_tendsto (residue_atTop r) hv
  have hb := bessel_window_tendsto (residue_atTop r) hv
  simp only [he] at hx hb
  rw [shifted_amplitude] at hb
  have hp := (residue_sequence_profile hr crit_pos hx hb).2
  have hd : residuePartition r (rho crit) (exp (speed*u) / residueAmplitude r (rho crit)) =
      1 + residueSign r * exp (speed*u) := by
    unfold residuePartition
    field_simp [(residueAmplitude_pos r).ne']
  rw [hd] at hp
  obtain ⟨hnz, hlim⟩ := hp (centered_denominator_ne r hu)
  refine ⟨?_, hlim⟩
  filter_upwards [hnz, hx.eventually (lt_mem_nhds crit_pos), eventually_ge_atTop 1] with k hk hxk hk'
  have hm : 0 < ((4*k+r : ℕ) : ℝ) := by exact_mod_cast (show 0 < 4*k+r by omega)
  exact ⟨(div_pos_iff_of_pos_right hm).mp hxk, hk⟩


/-- Finite-window extension of the Bessel weights in EQ-02. -/
def center_expansion_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_87.center_expansion"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 147
    lineEnd := 149
    latexLabel := some "eq:Zbeta0" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Joint cutoff and volume scaling for the right insertion of EQ-03 at
phase π/2, unit mass z = 1 and coupling β(s) = s/2. -/
def insertion_at_center_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_87.insertion_at_center"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 151
    lineEnd := 157
    latexLabel := some "eq:finalcorrelators" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_87
