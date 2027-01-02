import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_161

/-!
# Bulk charge in a centred four-ball

We integrate the positive-orientation density of T001-161 with Lebesgue measure.
Kobakhidze:2026ymc, `strongCP.tex` L296–303 (EQ-10), gives two approximations
in terms of the displacement of the instanton from the centre. We compare the
first expression at zero displacement. Ai:2024cnp, `cpconservation.tex` L238
(CLAIM-14), discusses integer winding at infinity. Here the large-radius limit
concerns one explicit classical field.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace LeanHEP.Topics.StrongCP.Extensions.T001_224

open T001_161

/-- Bulk integral of the centred field with the positive orientation. -/
def ballCharge (R ρ : ℝ) : ℝ := ∫ x in Metric.ball (0 : E4) R, chargeDensity true ρ x

def profile (r ρ : ℝ) : ℝ := r ^ 4 * (r ^ 2 + 3 * ρ ^ 2) / (r ^ 2 + ρ ^ 2) ^ 3

lemma radial_integral (f : ℝ → ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ x in Metric.ball (0 : E4) R, f ‖x‖) = 2 * Real.pi ^ 2 *
      ∫ r in (0 : ℝ)..R, r ^ 3 * f r := by
  classical
  have cut (x : E4) : (Metric.ball (0 : E4) R).indicator (fun y => f ‖y‖) x =
      (Iio R).indicator f ‖x‖ := by
    by_cases h : ‖x‖ < R <;> simp [indicator, Metric.mem_ball, dist_zero_right, h]
  rw [← integral_indicator measurableSet_ball]
  simp_rw [cut]
  rw [integral_fun_norm_addHaar, unit_ball_volume_real]
  have hdim : Module.finrank ℝ E4 = 4 := by simp [E4]
  simp only [hdim, Nat.reduceSub, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have cut' (r : ℝ) : r ^ 3 * (Iio R).indicator f r =
      (Iio R).indicator (fun t => t ^ 3 * f t) r := by
    by_cases h : r < R <;> simp [indicator, h]
  simp_rw [cut']
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo]
  ring

/-- Exact bulk integral for every positive radius and size, at zero displacement. -/
theorem ballCharge_eq {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    ballCharge R ρ = R ^ 4 * (R ^ 2 + 3 * ρ ^ 2) / (R ^ 2 + ρ ^ 2) ^ 3 := by
  let f (r : ℝ) := 6 / Real.pi ^ 2 * (ρ ^ 4 / (r ^ 2 + ρ ^ 2) ^ 4)
  have he (x : E4) : chargeDensity true ρ x = f ‖x‖ := by
    simp [f, chargeDensity_eq true hρ, dilate_shape_four hρ, T001_160.mixedSign,
      add_comm (ρ ^ 2)]
  have hd (r : ℝ) : 0 < r ^ 2 + ρ ^ 2 := by positivity
  have deriv (r : ℝ) : HasDerivAt (fun t => profile t ρ / (2 * Real.pi ^ 2))
      (r ^ 3 * f r) r := by
    have hr := hasDerivAt_id r
    have num := (hr.pow 4).mul ((hr.pow 2).add_const (3 * ρ ^ 2))
    have den := ((hr.pow 2).add_const (ρ ^ 2)).pow 3
    apply (((num.div den (pow_ne_zero 3 (hd r).ne')).div_const (2 * Real.pi ^ 2))).congr_deriv
    dsimp [f]
    field_simp [(hd r).ne', Real.pi_ne_zero]
    ring
  have hc : Continuous (fun r : ℝ => r ^ 3 * f r) := by
    dsimp [f]
    fun_prop (disch := exact fun r => pow_ne_zero 4 (hd r).ne')
  unfold ballCharge
  simp_rw [he]
  rw [radial_integral f hR,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => deriv r) (hc.intervalIntegrable ..)]
  simp [profile]
  field_simp [Real.pi_ne_zero]

/-- The excess over the first printed branch of EQ-10 at the centre. -/
theorem centred_excess {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    ballCharge R ρ - R ^ 4 * (R ^ 2 + ρ ^ 2) / (R ^ 2 + ρ ^ 2) ^ 3 =
      2 * R ^ 4 * ρ ^ 2 / (R ^ 2 + ρ ^ 2) ^ 3 := by
  rw [ballCharge_eq hR hρ]
  ring

theorem printed_lt_ballCharge {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    R ^ 4 * (R ^ 2 + ρ ^ 2) / (R ^ 2 + ρ ^ 2) ^ 3 < ballCharge R ρ := by
  apply sub_pos.mp
  rw [centred_excess hR hρ]
  positivity

theorem fraction_tendsto_zero (a : ℝ) :
    Tendsto (fun r : ℝ => a ^ 2 / (a ^ 2 + r ^ 2)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop (a ^ 2) (tendsto_pow_atTop (n := 2) (by decide)))
  simpa [div_eq_mul_inv, Function.comp_def] using h.const_mul (a ^ 2)

/-- The whole charge is recovered as the radius increases at fixed positive size. -/
theorem tendsto_ballCharge_radius {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun R => ballCharge R ρ) atTop (𝓝 1) := by
  have h := fraction_tendsto_zero ρ
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((h.pow 2).const_mul 3)).add
    ((h.pow 3).const_mul 2)
  norm_num at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [ballCharge_eq hR hρ]
  have hd : 0 < R ^ 2 + ρ ^ 2 := by positivity
  rw [add_comm (ρ ^ 2) (R ^ 2)]
  field_simp [hd.ne']
  ring

/-- At fixed positive radius the bulk charge tends to zero as the field size increases. -/
theorem tendsto_ballCharge_size {R : ℝ} (hR : 0 < R) :
    Tendsto (ballCharge R) atTop (𝓝 0) := by
  have h := fraction_tendsto_zero R
  have hlim := ((h.pow 2).const_mul 3).sub ((h.pow 3).const_mul 2)
  norm_num at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  rw [ballCharge_eq hR hρ]
  have hd : 0 < R ^ 2 + ρ ^ 2 := by positivity
  field_simp [hd.ne']
  ring

/-- Source of the printed branch compared with the centred integral. -/
def ballCharge_provenance : LeanHEP.ProvenanceRecord where
  registryId := "Kobakhidze:2026ymc#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_224.ballCharge_eq"
  kind := .equation
  source := { inspireKey := "Kobakhidze:2026ymc", arxivEprint := "2604.02698v1",
              file := "strongCP.tex", lineStart := 296, lineEnd := 303 }
  assumptions := ["Kobakhidze:2026ymc#ASSUMP-01", "Kobakhidze:2026ymc#ASSUMP-04"]
  validityLimits := ["Kobakhidze:2026ymc#LIMIT-01"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_224
