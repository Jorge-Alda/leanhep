/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_155

/-!
# Threshold and domain witnesses for T001-155

Independent blind adversarial review `R001-155` of `T001-155`,
Ai:2020ptm (`CPlimits.tex` L1385–1393, EQ-06; L2176–2187, EQ-19).
At twist `exp(2πi/3)` and cutoff 1 the direct geometric sum cancels. The logarithmic
tilts `ε(x) = c log(x)/x` then reach both direct-root limits and the case without a limit.
Signed by @philip-soerensen-physics | claude-opus-5-6 | xhigh.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_155

noncomputable section

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions
open T001_92 T001_97 T001_102 T001_130 T001_148 T001_155

/-- The tilt `c log(x)/x`. -/
def logTilt (c x : ℝ) : ℝ := c * (Real.log x / x)

/-- The primitive cube root of unity `exp(2πi/3)`. -/
def cubeRoot : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

lemma cubeRoot_primitive : IsPrimitiveRoot cubeRoot 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)

lemma cubeRoot_ne_zero : cubeRoot ≠ 0 := Complex.exp_ne_zero _

lemma cubeRoot_eq : cubeRoot = -(1 / 2) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / 3) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [cubeRoot, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

lemma cubeRoot_phase : phase 0 (2 * Real.pi / 3) = cubeRoot := by
  rw [phase, pow_zero, one_mul, cubeRoot]
  congr 1
  push_cast; ring

/-- The direct geometric sum of the cube root cancels at cutoff 1. -/
lemma cubeRoot_cancels : dirichletSum 1 cubeRoot = 0 :=
  (dirichletSum_eq_zero_iff 1 cubeRoot_ne_zero).mpr
    ⟨cubeRoot_primitive.pow_eq_one, cubeRoot_primitive.ne_one (by decide)⟩

/-- At this root the direct-root volume limit is `y (1 + 2√3 i)`. -/
lemma cubeRoot_volumeLimit (y : ℂ) :
    cutoffVolumeLimit y cubeRoot 1 = y * (1 + 2 * (Real.sqrt 3 : ℝ) * Complex.I) := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hd : (1 : ℂ) + cubeRoot ≠ 0 := by
    rw [cubeRoot_eq]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  rw [cutoffVolumeLimit, ite_eq_left cubeRoot_cancels]
  congr 1
  rw [← sub_eq_zero]
  have : (1 - 2 * ((1 - cubeRoot) / (1 + cubeRoot)) - (1 + 2 * (Real.sqrt 3 : ℝ) * Complex.I)) *
      (1 + cubeRoot) = 0 := by
    field_simp
    rw [cubeRoot_eq]
    push_cast
    linear_combination (-1 : ℂ) * hs * Complex.I ^ 2 - 3 * Complex.I_sq
  exact (mul_eq_zero.mp this).resolve_right hd

lemma logTilt_tendsto (c : ℝ) : Tendsto (logTilt c) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' := h.const_mul c
  rw [mul_zero] at h'
  exact h'

lemma logTilt_nonneg {c : ℝ} (hc : 0 ≤ c) : ∀ᶠ x in atTop, 0 ≤ logTilt c x := by
  filter_upwards [eventually_ge_atTop 1] with x hx
  exact mul_nonneg hc (div_nonneg (Real.log_nonneg hx) (by linarith))

lemma logTilt_gap (c : ℝ) : (fun x => Real.log x - 2 * (x * logTilt c x)) =ᶠ[atTop]
    fun x => (1 - 2 * c) * Real.log x := by
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [logTilt]
  field_simp

lemma logTilt_gap_atBot (c : ℝ) :
    Tendsto (fun x => Real.log x - 2 * (x * logTilt c x)) atTop atBot ↔ 1 / 2 < c := by
  rw [tendsto_congr' (logTilt_gap c)]
  constructor
  · intro h
    by_contra hc
    obtain ⟨x, hx, h1⟩ := ((h.eventually_lt_atBot 0).and (eventually_ge_atTop 1)).exists
    exact absurd hx (not_lt.mpr (mul_nonneg (by linarith) (Real.log_nonneg h1)))
  · intro hc
    exact Real.tendsto_log_atTop.const_mul_atTop_of_neg (by linarith)

lemma logTilt_gap_atTop (c : ℝ) :
    Tendsto (fun x => Real.log x - 2 * (x * logTilt c x)) atTop atTop ↔ c < 1 / 2 := by
  rw [tendsto_congr' (logTilt_gap c)]
  constructor
  · intro h
    by_contra hc
    obtain ⟨x, hx, h1⟩ := ((h.eventually_gt_atTop 0).and (eventually_ge_atTop 1)).exists
    exact absurd hx (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (Real.log_nonneg h1)))
  · intro hc
    exact Real.tendsto_log_atTop.const_mul_atTop (by linarith)

/-- At cutoff 1 and twist `exp(2πi/3)`, take `y ≠ 0` and the tilt `c log(x)/x` with `c ≥ 0`.
The density converges with an eventually nonzero denominator exactly when `c ≠ 1/2`.
The limit is `y (1 + 2√3 i)` for `c > 1/2` and `−y` for `c < 1/2`. -/
theorem logTilt_transition {y : ℂ} (hy : y ≠ 0) {c : ℝ} (hc : 0 ≤ c) (L : ℂ) :
    ((∀ᶠ x in atTop, shiftSum 1 cubeRoot 0 (tilted x (logTilt c x)) ≠ 0) ∧
      Tendsto (fun x => cutoffDensity 1 y cubeRoot (tilted x (logTilt c x))) atTop (𝓝 L)) ↔
    (1 / 2 < c ∧ L = y * (1 + 2 * (Real.sqrt 3 : ℝ) * Complex.I)) ∨ (c < 1 / 2 ∧ L = -y) := by
  rw [tilted_density_classification (logTilt_tendsto c) (logTilt_nonneg hc) cubeRoot_ne_zero hy L,
    ite_eq_left cubeRoot_cancels, logTilt_gap_atBot, logTilt_gap_atTop, cubeRoot_volumeLimit]

/-- With `y ≠ 0`, the borderline tilt `log(x)/(2x)` at the same cutoff and twist gives no
finite density limit with an eventually nonzero denominator. -/
theorem logTilt_borderline {y : ℂ} (hy : y ≠ 0) :
    ¬ ∃ L, (∀ᶠ x in atTop, shiftSum 1 cubeRoot 0 (tilted x (logTilt (1 / 2) x)) ≠ 0) ∧
      Tendsto (fun x => cutoffDensity 1 y cubeRoot (tilted x (logTilt (1 / 2) x))) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  rcases (logTilt_transition hy (by norm_num) L).mp hL with h | h <;> exact absurd h.1 (lt_irrefl _)

/-- At cutoff 0 both geometric sums equal 1. For `y ≠ 0`, `c ≥ 0` and the same twist and tilts,
the density converges with an eventually nonzero denominator exactly when `c > 0`. The limit
is `y`. -/
theorem logTilt_cutoff_zero {y : ℂ} (hy : y ≠ 0) {c : ℝ} (hc : 0 ≤ c) (L : ℂ) :
    ((∀ᶠ x in atTop, shiftSum 0 cubeRoot 0 (tilted x (logTilt c x)) ≠ 0) ∧
      Tendsto (fun x => cutoffDensity 0 y cubeRoot (tilted x (logTilt c x))) atTop (𝓝 L)) ↔
    0 < c ∧ L = y := by
  have hD (u : ℂ) : dirichletSum 0 u ≠ 0 := by simp [dirichletSum]
  rw [tilted_density_classification (logTilt_tendsto c) (logTilt_nonneg hc) cubeRoot_ne_zero hy L,
    ite_eq_right (hD _), ite_eq_right (hD _)]
  have he : (fun x => x * logTilt c x) =ᶠ[atTop] fun x => c * Real.log x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [logTilt]
    field_simp
  rw [tendsto_congr' he]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => Real.tendsto_log_atTop.const_mul_atTop h⟩
  refine lt_of_le_of_ne hc fun h0 => ?_
  subst h0
  simp only [zero_mul] at h
  exact not_tendsto_const_atTop _ _ h

/-- The limit for `c > 1/2`, stated for the density built from the truncated pair weights with
`f = 0`, `N = 1` and `θ = 2π/3`. The complex volume is `V = i x exp(−i ε)/(2y)`, and `y ≠ 0`. -/
theorem weights_density_strong_tilt {y : ℂ} (hy : y ≠ 0) {c : ℝ} (hc : 1 / 2 < c) :
    let V := fun x : ℝ => tilted x (logTilt c x) / (2 * y)
    (∀ᶠ x in atTop, cutoffZ 1 0 y (V x) (2 * Real.pi / 3) ≠ 0) ∧
    Tendsto (fun x => cutoffFirst 1 0 y (V x) (2 * Real.pi / 3) /
      cutoffZ 1 0 y (V x) (2 * Real.pi / 3) / V x) atTop
      (𝓝 (y * (1 + 2 * (Real.sqrt 3 : ℝ) * Complex.I))) := by
  intro V
  have hz (x : ℝ) : 2 * (y * V x) = tilted x (logTilt c x) := by
    dsimp only [V]; field_simp
  obtain ⟨hn, hl⟩ := (logTilt_transition hy (by linarith : 0 ≤ c) _).mpr (Or.inl ⟨hc, rfl⟩)
  have hb : ∀ᶠ x in atTop, cutoffZ 1 0 y (V x) (2 * Real.pi / 3) ≠ 0 ∧
      cutoffFirst 1 0 y (V x) (2 * Real.pi / 3) / cutoffZ 1 0 y (V x) (2 * Real.pi / 3) / V x =
        cutoffDensity 1 y cubeRoot (tilted x (logTilt c x)) := by
    filter_upwards [hn, eventually_gt_atTop 0] with x hx h0
    have hV : V x ≠ 0 := by
      have ht : tilted x (logTilt c x) ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne'))
          (Complex.exp_ne_zero _)
      exact div_ne_zero ht (mul_ne_zero two_ne_zero hy)
    have h := cutoff_density_from_weights 1 0 y (2 * Real.pi / 3) hV
      (by rw [hz, cubeRoot_phase]; exact hx)
    rw [hz, cubeRoot_phase] at h
    exact h
  exact ⟨hb.mono fun x h => h.1, hl.congr' (hb.mono fun x h => h.2.symm)⟩

/-- The charge fluctuation is undefined at activities `(1,1)`, where its variance is 2.
At `(1,−1)` the variance vanishes while the mean is 2, so the relative fluctuation is 0. -/
theorem charge_fluctuation_degenerate :
    linearRelativeFluctuation 1 1 1 (-1) = none ∧ linearCovariance 1 1 1 (-1) 1 (-1) = 2 ∧
    linearMean 1 (-1) 1 (-1) = 2 ∧ linearCovariance 1 (-1) 1 (-1) 1 (-1) = 0 ∧
    linearRelativeFluctuation 1 (-1) 1 (-1) = some 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [relativeFluctuation_none_iff]; norm_num
  · rw [linearCovariance_eq]; norm_num
  · rw [linearMean_eq]; norm_num
  · rw [linearCovariance_eq]; norm_num
  · rw [relativeFluctuation_some (by norm_num)]; norm_num

/-- With `t = n → +∞`, the conditioned relative variance times `t` tends to 1/2 at charge 0.
It does not tend to 1/2 along the charges `d = n`. -/
theorem conditioned_variance_growth :
    Tendsto (fun n : ℕ => (n : ℝ) * relVar 0 (n : ℝ)) atTop (𝓝 (1 / 2)) ∧
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * relVar (n : ℤ) (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨(scaled_relative_variance_comparison (fun _ => 0) ht).2.mpr (by simp), fun h => ?_⟩
  have h0 := (scaled_relative_variance_comparison (fun n => (n : ℤ)) ht).2.mp h
  have h1 : Tendsto (fun n : ℕ => (((n : ℤ) : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [this]
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end

end LeanHEP.Topics.StrongCP.Audits.R001_155
