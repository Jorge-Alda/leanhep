import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_32
import Mathlib

/-!
# Symmetric rotor mode sums

Ai:2025quf, clearingcomment.tex L114–164. Use dimensionless time
x = (τ−τ′)/β. The variable x runs through one unit of length per
period. Normalization of each independent sine and cosine coefficient
is an input. We use m, β > 0 for the physical interpretation.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
-/

open Filter MeasureTheory Topology LeanHEP LeanHEP.Topics.StrongCP
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_120


def kernel (N : ℕ) (x : ℝ) :=
  1 + 2 * ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * ((k:ℝ)+1) * x)

theorem kernel_cont (N : ℕ) : Continuous (kernel N) := by unfold kernel; fun_prop

theorem kernel_step (N : ℕ) (x : ℝ) :
    kernel (N+1) x = kernel N x + 2 * Real.cos (2 * Real.pi * ((N:ℝ)+1) * x) := by
  rw [kernel, kernel, Finset.sum_range_succ]; ring

theorem kernel_sin (N : ℕ) (x : ℝ) :
    kernel N x * Real.sin (Real.pi*x) =
      Real.sin ((2*(N:ℝ)+1)*Real.pi*x) := by
  induction N with
  | zero => simp [kernel]
  | succ N ih =>
    rw [kernel_step, add_mul, ih, Nat.cast_succ]
    let t := 2 * Real.pi * ((N:ℝ)+1) * x
    rw [show (2*(N:ℝ)+1)*Real.pi*x = t - Real.pi*x by unfold t; ring,
      show (2*((N:ℝ)+1)+1)*Real.pi*x = t + Real.pi*x by unfold t; ring,
      Real.sin_sub, Real.sin_add]
    unfold t
    ring

theorem kernel_even (N : ℕ) (x : ℝ) : kernel N (-x) = kernel N x := by
  simp [kernel, Real.cos_neg]

theorem half_mass (N : ℕ) : (∫ x in (0:ℝ)..1/2, kernel N x) = 1/2 := by
  induction N with
  | zero => simp [kernel]
  | succ N ih =>
    let a := 2 * Real.pi * ((N:ℝ)+1)
    have ha : a ≠ 0 := by unfold a; positivity
    have hc : (∫ x in (0:ℝ)..1/2, Real.cos (a * x)) = 0 := by
      rw [intervalIntegral.integral_comp_mul_left Real.cos ha, integral_cos,
        show a * (1/2) = ((N+1:ℕ) : ℝ) * Real.pi by unfold a; push_cast; ring]
      rw [Real.sin_nat_mul_pi]
      simp
    simp_rw [kernel_step]
    rw [intervalIntegral.integral_add ((kernel_cont N).intervalIntegrable _ _)
      (by exact (show Continuous (fun x => 2 * Real.cos (a * x)) by fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, ih, hc]
    ring

theorem full_mass (N : ℕ) : (∫ x in (-(1/2):ℝ)..1/2, kernel N x) = 1 := by
  have hm := intervalIntegral.integral_comp_neg (a := 0) (b := 1/2) (kernel N)
  simp_rw [kernel_even, neg_zero, half_mass] at hm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((kernel_cont N).intervalIntegrable _ 0) ((kernel_cont N).intervalIntegrable 0 _),
    ← hm, half_mass]
  norm_num

theorem kernel_zero (N : ℕ) : kernel N 0 = 1 + 2 * N := by simp [kernel]

theorem kernel_no_limit (x l : ℝ) :
    ¬ Tendsto (fun N => kernel N x) atTop (𝓝 l) := by
  intro h
  have hh : Tendsto (fun n : ℕ => Real.cos (2 * Real.pi * ((n:ℝ)+1) * x)) atTop (𝓝 0) := by
    have hd := ((h.comp (tendsto_add_atTop_nat 1)).sub h).div_const 2
    simpa only [Function.comp_def, kernel_step, add_sub_cancel_left, mul_div_cancel_left₀ _
      (by norm_num : (2:ℝ) ≠ 0), sub_self, zero_div] using hd
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  have h2 := hh.comp ht
  have h3 := ((hh.pow 2).const_mul 2).sub_const 1
  have he : (fun n : ℕ => Real.cos (2 * Real.pi * (((2*n+1:ℕ):ℝ)+1) * x)) =
      (fun n : ℕ => 2 * Real.cos (2 * Real.pi * ((n:ℝ)+1) * x)^2 - 1) := by
    funext n
    rw [← Real.cos_two_mul]
    push_cast
    congr 1
    ring
  change Tendsto (fun n : ℕ => Real.cos (2 * Real.pi * (((2*n+1:ℕ):ℝ)+1) * x)) _ _ at h2
  rw [he] at h2
  have hf := tendsto_nhds_unique h2 h3
  norm_num at hf

/-- Density per unit normalized time, including the Jacobian β. -/
def density (m β d : ℝ) (N : ℕ) (x : ℝ) :=
  rotorContactSusceptibility m * kernel N x + β * rotorSmoothTerm m β d

theorem density_no_limit {m : ℝ} (hm : 0 < m) (β d x l : ℝ) :
    ¬ Tendsto (fun N => density m β d N x) atTop (𝓝 l) := by
  intro h
  have hn : rotorContactSusceptibility m ≠ 0 := by unfold rotorContactSusceptibility; positivity
  have ht := (h.sub_const (β * rotorSmoothTerm m β d)).div_const (rotorContactSusceptibility m)
  simp only [density, add_sub_cancel_right, mul_div_cancel_left₀ _ hn] at ht
  exact kernel_no_limit x _ ht

theorem density_contact {m : ℝ} (hm : 0 < m) (β d : ℝ) :
    Tendsto (fun N => density m β d N 0) atTop atTop := by
  have hp : 0 < rotorContactSusceptibility m := by unfold rotorContactSusceptibility; positivity
  simp only [density, kernel_zero]
  exact tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hp
    (tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))))

section PositionCovariance

/-- Dimensionless covariance after removal of the constant mode, with time in periods. -/
def position (N : ℕ) (x : ℝ) :=
  (∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * ((k:ℝ)+1) * x) / ((k:ℝ)+1)^2) /
    (2 * Real.pi^2)

/-- Polynomial representative on the closed unit interval. -/
def positionLimit (x : ℝ) := (x ^ 2 - x + 1/6) / 2

theorem position_sum {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k : ℕ => Real.cos (2 * Real.pi * ((k:ℝ)+1) * x) / ((k:ℝ)+1)^2)
      (Real.pi ^ 2 * (x ^ 2 - x + 1/6)) := by
  have h := (hasSum_nat_add_iff' 1).mpr
    (hasSum_one_div_nat_pow_mul_cos (by decide : (1 : ℕ) ≠ 0) hx)
  have hb := bernoulliFun_two x
  unfold bernoulliFun at hb
  simp only [mul_one, hb, show (1 : ℕ) + 1 = 2 from rfl, Finset.range_one,
    Finset.sum_singleton, Nat.cast_zero, Nat.cast_add, Nat.cast_one, zero_pow (by decide : 2 ≠ 0),
    div_zero, zero_mul, sub_zero] at h
  have hc : (-1 : ℝ)^2 * (2 * Real.pi)^2 / 2 / (Nat.factorial 2 : ℝ) *
      (x^2-x+6⁻¹) = Real.pi ^ 2 * (x ^ 2 - x + 1/6) := by
    rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]]
    ring
  rw [hc] at h
  exact h.congr_fun fun n => by ring

theorem position_limit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N => position N x) atTop (𝓝 (positionLimit x)) := by
  have h := (position_sum hx).tendsto_sum_nat.div_const (2 * Real.pi ^ 2)
  have he : Real.pi ^ 2 * (x ^ 2 - x + 1/6) / (2 * Real.pi ^ 2) = positionLimit x := by
    unfold positionLimit
    field_simp [Real.pi_ne_zero]
  rwa [he] at h

theorem position_deriv (x : ℝ) : HasDerivAt positionLimit (x - 1/2) x := by
  have h := ((((hasDerivAt_id' x).fun_pow 2).sub (hasDerivAt_id' x)).add_const (1/6)).div_const 2
  have hv : ((↑(2:ℕ) * x ^ (2 - 1 : ℕ) * 1 - 1) / 2) = x - 1/2 := by
    norm_num
    ring
  rw [hv] at h
  exact h

/-- Equal endpoint values, with the right slope at 0 minus the left slope at 1. -/
theorem position_jump :
    positionLimit 0 = positionLimit 1 ∧
    derivWithin positionLimit (Set.Ici 0) 0 - derivWithin positionLimit (Set.Iic 1) 1 = -1 := by
  constructor
  · norm_num [positionLimit]
  rw [(position_deriv 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
    (position_deriv 1).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)]
  norm_num

/-- Subtracting the value at the base point from both fields gives the bridge kernel. -/
theorem position_bridge (x y : ℝ) :
    positionLimit |x-y| - positionLimit x - positionLimit y + positionLimit 0 =
      min x y - x*y := by
  unfold positionLimit
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring

theorem position_bridge_limit {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun N => position N |x-y| - position N x - position N y + position N 0)
      atTop (𝓝 (min x y - x*y)) := by
  have hd : |x-y| ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩⟩
  have h := (((position_limit hd).sub (position_limit hx)).sub (position_limit hy)).add
    (position_limit (show (0 : ℝ) ∈ Set.Icc 0 1 by simp))
  rw [position_bridge] at h
  exact h

end PositionCovariance
section Oscillation

theorem rl_interval {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b) :
    Tendsto (fun N : ℕ => ∫ x in a..b, Real.sin ((2*(N:ℝ)+1)*Real.pi*x) * g x)
      atTop (𝓝 0) := by
  let G := (Set.Ioc a b).indicator (fun x => (g x : ℂ))
  have hG : Integrable G :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg).ofReal.integrable_indicator
      measurableSet_Ioc
  let w (n : ℕ) := -((n:ℝ) + 1/2)
  have hw : Tendsto w atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (tendsto_atTop_add_const_right atTop (1/2 : ℝ) tendsto_natCast_atTop_atTop)).mono_right
      atBot_le_cocompact
  have ht := (Complex.imCLM.continuous.tendsto 0).comp
    ((Real.tendsto_integral_exp_smul_cocompact G).comp hw)
  rw [map_zero] at ht
  refine ht.congr (fun N => ?_)
  let e (x : ℝ) := Complex.exp (↑((2*(N:ℝ)+1)*Real.pi*x)*Complex.I)
  have he (x : ℝ) : Real.fourierChar (-(x * w N)) • G x = e x * G x := by
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      show 2 * Real.pi * -(x * w N) = (2 * (N:ℝ)+1)*Real.pi*x by unfold w; ring]
  have hi : Integrable (fun x => e x * G x) :=
    hG.bdd_mul (by unfold e; fun_prop) (c := 1)
      (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  change Complex.imCLM (∫ x, Real.fourierChar (-(x*w N)) • G x) = _
  simp_rw [he]
  rw [← Complex.imCLM.integral_comp_comm hi, intervalIntegral.integral_of_le hab,
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Set.Ioc a b
  · rw [Set.indicator_of_mem hx]
    simp only [G, Set.indicator_of_mem hx, Complex.imCLM_apply, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
    rw [show (e x).im = _ from Complex.exp_ofReal_mul_I_im _]
  · simp [G, Set.indicator_of_notMem hx]

variable (D : ℕ → ℝ → ℝ) (hD : ∀ N x, D N x * Real.sin (Real.pi*x) =
    Real.sin ((2*(N:ℝ)+1)*Real.pi*x))
  {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1)

include ha hab hb in
theorem sinc_nonzero (x : ℝ) (hx : x ∈ Set.uIcc a b) :
    Real.sinc (Real.pi * x) ≠ 0 := by
  rw [Set.uIcc_of_le hab] at hx
  refine (Real.sinc_pos ?_).ne'
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact mul_lt_of_lt_one_right Real.pi_pos
    (abs_lt.mpr ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩)

theorem sinc_factor (x : ℝ) :
    x * (Real.pi * Real.sinc (Real.pi * x)) = Real.sin (Real.pi*x) := by
  have h := sub_smul_dslope Real.sin 0 (Real.pi*x)
  rw [sub_zero, smul_eq_mul, ← Real.sinc_eq_dslope, Real.sin_zero, sub_zero] at h
  rw [← h]
  ring

include hD ha hab hb in
theorem off_zero (h0 : b < 0 ∨ 0 < a) :
    Tendsto (fun N => ∫ x in a..b, D N x) atTop (𝓝 0) := by
  have hn (x : ℝ) (hx : x ∈ Set.uIcc a b) : Real.sin (Real.pi*x) ≠ 0 := by
    rw [← sinc_factor]
    refine mul_ne_zero ?_ (mul_ne_zero Real.pi_ne_zero (sinc_nonzero ha hab hb x hx))
    rw [Set.uIcc_of_le hab] at hx
    exact h0.elim (fun h => (hx.2.trans_lt h).ne) (fun h => (h.trans_le hx.1).ne')
  have hg : ContinuousOn (fun x => 1 / Real.sin (Real.pi*x)) (Set.uIcc a b) :=
    continuousOn_const.div (by fun_prop) hn
  refine (rl_interval hab _ hg.intervalIntegrable).congr (fun N => ?_)
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  rw [← hD, mul_assoc, mul_one_div, div_self (hn x hx), mul_one]

include hD ha hab hb in
theorem test_remainder (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    Tendsto (fun N => ∫ x in a..b, D N x * (f x - f 0)) atTop (𝓝 0) := by
  have hd : Continuous (dslope f 0) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases h : x = 0
    · subst x
      exact continuousAt_dslope_same.mpr (hf.differentiable one_ne_zero _)
    · exact (continuousAt_dslope_of_ne h).mpr hf.continuous.continuousAt
  have hg : ContinuousOn (fun x => dslope f 0 x / (Real.pi * Real.sinc (Real.pi*x)))
      (Set.uIcc a b) :=
    hd.continuousOn.div (continuousOn_const.mul
      ((Real.continuous_sinc.comp (continuous_const.mul continuous_id')).continuousOn))
      (fun x hx => mul_ne_zero Real.pi_ne_zero (sinc_nonzero ha hab hb x hx))
  refine (rl_interval hab _ hg.intervalIntegrable).congr (fun N => ?_)
  apply intervalIntegral.integral_congr
  intro x hx
  dsimp only
  have hv := sub_smul_dslope f 0 x
  rw [sub_zero, smul_eq_mul] at hv
  rw [← hD, ← sinc_factor, ← hv]
  have hn := mul_ne_zero Real.pi_ne_zero (sinc_nonzero ha hab hb x hx)
  rw [mul_assoc, mul_assoc x, mul_div_cancel₀ _ hn]

end Oscillation
section Modes

def frequency (β : ℝ) (k : ℕ) := 2 * Real.pi * ((k : ℝ) + 1) / β

/-- Input variance for each centered real cosine or sine coefficient. -/
def modeVariance (m β : ℝ) (k : ℕ) := 2 / (m * β * frequency β k ^ 2)

/-- Diagonal second moments of independent centered real modes.
The constant coefficient is omitted. -/
def modePosition (m β : ℝ) (N : ℕ) (t u : ℝ) :=
  ∑ k ∈ Finset.range N, modeVariance m β k / (4 * Real.pi ^ 2) *
    (Real.cos (frequency β k * t) * Real.cos (frequency β k * u) +
     Real.sin (frequency β k * t) * Real.sin (frequency β k * u))

/-- The derivative of the cosine contributes two minus signs.
The drift contributes the square of the constant velocity. -/
def modeVelocity (m β d : ℝ) (N : ℕ) (t u : ℝ) :=
  (d / β) ^ 2 / (4 * Real.pi ^ 2) +
    ∑ k ∈ Finset.range N, modeVariance m β k / (4 * Real.pi ^ 2) *
      ((-frequency β k * Real.sin (frequency β k * t)) *
       (-frequency β k * Real.sin (frequency β k * u)) +
       (frequency β k * Real.cos (frequency β k * t)) *
       (frequency β k * Real.cos (frequency β k * u)))

theorem frequency_difference (β t u : ℝ) (k : ℕ) :
    frequency β k * t - frequency β k * u =
      2 * Real.pi * ((k : ℝ) + 1) * ((t - u) / β) := by
  unfold frequency
  ring

theorem modePosition_eq {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (N : ℕ) (t u : ℝ) :
    modePosition m β N t u =
      rotorContactSusceptibility m * β * position N ((t - u) / β) := by
  rw [modePosition, position, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Real.cos_sub, frequency_difference]
  unfold modeVariance frequency rotorContactSusceptibility
  have hk : 0 < (k : ℝ) + 1 := by positivity
  field_simp

theorem modeVelocity_eq {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ) (N : ℕ) (t u : ℝ) :
    modeVelocity m β d N t u = density m β d N ((t - u) / β) / β := by
  have hd : density m β d N ((t - u) / β) / β =
      (d / β) ^ 2 / (4 * Real.pi ^ 2) +
      (2 * rotorContactSusceptibility m / β) *
        ∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * ((k:ℝ)+1) * ((t-u)/β)) := by
    unfold density kernel rotorSmoothTerm rotorContactSusceptibility
    generalize (∑ k ∈ Finset.range N, Real.cos (2 * Real.pi * ((k:ℝ)+1) * ((t-u)/β))) = S
    field_simp
    ring
  rw [hd, modeVelocity, Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [← frequency_difference, Real.cos_sub]
  have hw : 0 < frequency β k := by unfold frequency; positivity
  unfold modeVariance rotorContactSusceptibility
  field_simp
  ring

end Modes

theorem right_mass {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun N => ∫ x in (0:ℝ)..b, kernel N x) atTop (𝓝 (1/2)) := by
  have ht : Tendsto (fun N => ∫ x in (1/2:ℝ)..b, kernel N x) atTop (𝓝 0) := by
    rcases le_total (1/2 : ℝ) b with h | h
    · exact off_zero kernel kernel_sin (by norm_num) h hb' (Or.inr (by norm_num))
    · have h' := (off_zero kernel kernel_sin (by linarith) h (by norm_num) (Or.inr hb)).neg
      simpa only [← intervalIntegral.integral_symm, neg_zero] using h'
  have he (N : ℕ) : (∫ x in (0:ℝ)..b, kernel N x) =
      1/2 + ∫ x in (1/2:ℝ)..b, kernel N x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((kernel_cont N).intervalIntegrable _ (1/2)) ((kernel_cont N).intervalIntegrable _ _),
      half_mass]
  simp_rw [he]
  simpa only [add_zero] using ht.const_add (1/2)

def edge (x : ℝ) := if x < 0 then (-1/2:ℝ) else if x = 0 then 0 else 1/2

theorem primitive_limit {b : ℝ} (hb : -1 < b) (hb' : b < 1) :
    Tendsto (fun N => ∫ x in (0:ℝ)..b, kernel N x) atTop (𝓝 (edge b)) := by
  rcases lt_trichotomy b 0 with h|h|h
  · have hh := (right_mass (b := -b) (by linarith) (by linarith)).neg
    have e (N : ℕ) : (∫ x in (0:ℝ)..b, kernel N x) = -(∫ x in (0:ℝ)..-b, kernel N x) := by
      have hm := intervalIntegral.integral_comp_neg (a := 0) (b := -b) (kernel N)
      simp_rw [kernel_even, neg_neg, neg_zero] at hm
      rw [hm, intervalIntegral.integral_symm (f := kernel N) b 0]
    simp_rw [e]
    simpa [edge, h, neg_div] using hh
  · subst b
    simp [edge]
  · simpa [edge, h.not_gt, h.ne'] using right_mass h hb'

theorem window_mass {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    Tendsto (fun N => ∫ x in a..b, kernel N x) atTop (𝓝 (edge b - edge a)) := by
  have h := (primitive_limit (ha.trans_le hab) hb).sub (primitive_limit ha (hab.trans_lt hb))
  exact h.congr (fun N => sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_add_adjacent_intervals
      ((kernel_cont N).intervalIntegrable 0 a) ((kernel_cont N).intervalIntegrable a b)).symm)

theorem density_window (m β d a b : ℝ) (N : ℕ) :
    (∫ x in a..b, density m β d N x) =
      rotorContactSusceptibility m * (∫ x in a..b, kernel N x) +
        (b-a) * (β * rotorSmoothTerm m β d) := by
  unfold density
  rw [intervalIntegral.integral_add (f := fun x => rotorContactSusceptibility m * kernel N x)
      (g := fun _ => β * rotorSmoothTerm m β d)
      ((continuous_const.mul (kernel_cont N)).intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]

theorem density_window_limit (m β d : ℝ) {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    Tendsto (fun N => ∫ x in a..b, density m β d N x) atTop
      (𝓝 (rotorContactSusceptibility m * (edge b - edge a) +
        (b-a) * (β * rotorSmoothTerm m β d))) := by
  simp_rw [density_window]
  exact ((window_mass ha hab hb).const_mul _).add_const _

theorem full_period {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ) (N : ℕ) :
    (∫ x in (-(1/2):ℝ)..1/2, density m β d N x) = d^2 / (4 * Real.pi^2 * β) := by
  rw [density_window, full_mass, rotorContactSusceptibility, rotorSmoothTerm]
  field_simp [Real.pi_ne_zero]
  ring

theorem density_test (m β d : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    Tendsto (fun N => ∫ x in (-(1/2):ℝ)..1/2, density m β d N x * f x) atTop
      (𝓝 (rotorContactSusceptibility m * f 0 +
        β * rotorSmoothTerm m β d * ∫ x in (-(1/2):ℝ)..1/2, f x)) := by
  have ht := test_remainder kernel kernel_sin (a := -(1/2)) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num) f hf
  have he (N : ℕ) : (∫ x in (-(1/2):ℝ)..1/2, kernel N x * (f x - f 0)) =
      (∫ x in (-(1/2):ℝ)..1/2, kernel N x * f x) - f 0 := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (f := fun x => kernel N x * f x)
      (g := fun x => kernel N x * f 0)
      (((kernel_cont N).mul hf.continuous).intervalIntegrable _ _)
      (((kernel_cont N).mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, full_mass, one_mul]
  simp_rw [he] at ht
  have ht' := ht.add_const (f 0)
  simp only [sub_add_cancel, zero_add] at ht'
  have hd (N : ℕ) : (∫ x in (-(1/2):ℝ)..1/2, density m β d N x * f x) =
      rotorContactSusceptibility m * (∫ x in (-(1/2):ℝ)..1/2, kernel N x * f x) +
        β * rotorSmoothTerm m β d * (∫ x in (-(1/2):ℝ)..1/2, f x) := by
    simp only [density, add_mul, mul_assoc (rotorContactSusceptibility m)]
    rw [intervalIntegral.integral_add
      (f := fun x => rotorContactSusceptibility m * (kernel N x * f x))
      (g := fun x => β * rotorSmoothTerm m β d * f x)
      ((continuous_const.mul ((kernel_cont N).mul hf.continuous)).intervalIntegrable _ _)
      ((continuous_const.mul hf.continuous).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hd]
  exact (ht'.const_mul _).add_const _

theorem kernel_bound (N : ℕ) {x : ℝ} (hx : Real.sin (Real.pi*x) ≠ 0) :
    |kernel N x| ≤ 1 / |Real.sin (Real.pi*x)| := by
  rw [le_div_iff₀ (abs_pos.mpr hx), ← abs_mul, kernel_sin]
  exact Real.abs_sin_le_one _

theorem physical_window {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d a b : ℝ) (N : ℕ) :
    (∫ t in a..b, modeVelocity m β d N t 0) =
      ∫ x in a / β..b / β, density m β d N x := by
  simp_rw [modeVelocity_eq hm hβ, sub_zero, div_eq_mul_inv (density m β d N _)]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_comp_div _ hβ.ne',
    smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hβ.ne', one_mul]

theorem physical_period {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ) (N : ℕ) :
    (∫ t in -β/2..β/2, modeVelocity m β d N t 0) = d^2 / (4 * Real.pi^2 * β) := by
  rw [physical_window hm hβ, show -β/2/β = -(1/2) by field_simp,
    show β/2/β = 1/2 by field_simp, full_period hm hβ]

theorem window_iff {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (d : ℝ) {a b : ℝ} (ha : -β < a) (hab : a < b) (hb : b < β) :
    Tendsto (fun N => ∫ t in a..b, modeVelocity m β d N t 0) atTop
      (𝓝 (RotorWindow.integral m β d 0 a b)) ↔ a ≠ 0 ∧ b ≠ 0 := by
  have hh := density_window_limit m β d (a := a / β) (b := b / β)
    (by rw [lt_div_iff₀ hβ]; linarith) (div_le_div_of_nonneg_right hab.le hβ.le)
    ((div_lt_one hβ).mpr hb)
  have he : (b/β-a/β) * (β * rotorSmoothTerm m β d) =
      (b-a) * rotorSmoothTerm m β d := by field_simp
  rw [he] at hh
  simp_rw [physical_window hm hβ, RotorWindow.integral_eq m β d 0 _ _ hab.le]
  have hp : 0 < rotorContactSusceptibility m := by unfold rotorContactSusceptibility; positivity
  rw [show (Tendsto (fun N => ∫ x in a/β..b/β, density m β d N x) atTop
      (𝓝 ((if (0:ℝ) ∈ Set.Icc a b then rotorContactSusceptibility m else 0) +
        (b-a) * rotorSmoothTerm m β d))) ↔
      rotorContactSusceptibility m * (edge (b/β) - edge (a/β)) =
        (if (0:ℝ) ∈ Set.Icc a b then rotorContactSusceptibility m else 0) from
    ⟨fun h => add_right_cancel (tendsto_nhds_unique hh h), fun h => h ▸ hh⟩]
  have hneg (z : ℝ) : z / β < 0 ↔ z < 0 := by rw [div_lt_iff₀ hβ, zero_mul]
  have hz (z : ℝ) : z / β = 0 ↔ z = 0 := by simp [div_eq_zero_iff, hβ.ne']
  simp only [edge, hneg, hz, Set.mem_Icc]
  rcases lt_trichotomy a 0 with h|h|h
  · rcases lt_trichotomy b 0 with k|k|k
    · simp [h, k, h.ne, k.ne, k.not_ge]
    · subst b
      simp [h,h.le]
      linarith
    · simp [h,h.le,h.ne,k.not_gt,k.ne',k.le]
      ring
  · subst a
    simp [hab.not_gt,hab.ne',hab.le]
    linarith
  · have k := h.trans hab
    simp [h.not_gt,k.not_gt,h.ne',k.ne',h.not_ge]

theorem endpoint_half {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d : ℝ)
    {b : ℝ} (hb : 0 < b) (hb' : b < β) :
    Tendsto (fun N => ∫ t in (0:ℝ)..b, modeVelocity m β d N t 0) atTop
      (𝓝 (rotorContactSusceptibility m / 2 + b * rotorSmoothTerm m β d)) := by
  simp_rw [physical_window hm hβ, zero_div, density_window]
  have h := (right_mass (div_pos hb hβ) ((div_lt_one hβ).mpr hb')).const_mul
    (rotorContactSusceptibility m)
  convert h.add_const ((b/β-0) * (β * rotorSmoothTerm m β d)) using 2
  field_simp
  ring

def modePosition_eq_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.modePosition_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def modeVelocity_eq_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.modeVelocity_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def density_contact_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.density_contact"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def density_no_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.density_no_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def density_test_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.density_test"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def position_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.position_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def position_jump_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.position_jump"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def position_bridge_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.position_bridge_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def physical_period_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.physical_period"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def density_window_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.density_window_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def window_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.window_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def endpoint_half_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_120.endpoint_half"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩
end LeanHEP.Topics.StrongCP.Extensions.T001_120
