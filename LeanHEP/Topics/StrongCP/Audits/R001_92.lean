import LeanHEP.Topics.StrongCP.Extensions.T001_92

/-!
# Charge dependence of the relative instanton fluctuation

At fixed integer charge, Ai:2020ptm (arXiv:2001.07152v5, `CPlimits.tex`
L2176–2183, `Ai:2020ptm#EQ-19`) gives a relative fluctuation in terms of
adjacent Bessel orders. The reviewed result gives a leading coefficient
independent of the fixed charge. The diagonal sequence below tests the
restriction to fixed charge directly in the same conditioned model.

R001-92 review of T001-92. Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_92

noncomputable section

open Real Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_92

/-- At zero time only the neutral sector has nonzero weight. Lean’s totalized
mean and relative standard deviation are zero in every sector. -/
theorem zero_time (d : ℤ) :
    sectorZ d 0 = (if d = 0 then 1 else 0) ∧
      meanInstanton d 0 = 0 ∧ relStd d 0 = 0 := by
  simp [sectorZ_eq_besselI, GenFun.besselI_at_zero, meanInstanton_eq, relStd, relVar]

/-- At unit time and charge minus one the first two pairs have distinct first
coordinates and positive weights. The relative fluctuation is positive. -/
theorem negative_charge_at_one :
    instantonPair (-1) 0 = (0, 1) ∧ instantonPair (-1) 1 = (1, 2) ∧
      poissonWeight 1 (0, 1) = 1 ∧ poissonWeight 1 (1, 2) = 1 / 2 ∧
      0 < relStd (-1) 1 := by
  have h := relStd_pos (-1) (show (0 : ℝ) < 1 by norm_num)
  norm_num [instantonPair, poissonWeight, Nat.factorial, h]

/-- For positive charge and positive time the relative standard deviation is at most `t / d`. -/
theorem relStd_le_div_charge {d : ℤ} {t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    relStd d t ≤ t / (d : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h2t : 0 < 2 * t := by positivity
  have hmean := meanInstanton_pos d ht
  have hdmean : (d : ℝ) < meanInstanton d t := by
    rw [meanInstanton_eq, lt_div_iff₀ (besselI_pos d h2t)]
    have hrec := besselI_recurrence d h2t
    field_simp [ht.ne'] at hrec
    nlinarith [mul_pos ht (besselI_pos (d + 1) h2t)]
  have hmoment : meanInstantonSq d t = t ^ 2 + (d : ℝ) * meanInstanton d t := by
    rw [meanInstantonSq_eq d ht, meanInstanton_eq]
    ring
  have hvar : varInstanton d t ≤ t ^ 2 := by
    rw [varInstanton, hmoment]
    nlinarith [mul_lt_mul_of_pos_right hdmean hmean]
  have hsqrt := Real.sqrt_le_sqrt hvar
  rw [Real.sqrt_sq ht.le] at hsqrt
  rw [relStd, relVar, Real.sqrt_div (varInstanton_pos d ht).le, Real.sqrt_sq hmean.le]
  exact (div_le_div_of_nonneg_right hsqrt hmean.le).trans
    (div_le_div_of_nonneg_left ht.le hd' hdmean.le)

/-- Along the sequence of charges `d = n²` at times `t = n`, the scaled fluctuation tends to zero. -/
theorem tendsto_relStd_quadratic_charge :
    Tendsto (fun n : ℕ => √(2 * (n : ℝ)) * relStd ((n : ℤ) ^ 2) n) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => √(2 : ℝ) / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hup
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < n := by omega
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hz : 0 < (n : ℤ) := by exact_mod_cast hn'
  have hbound := relStd_le_div_charge (sq_pos_of_pos hz) hN
  push_cast at hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (relStd_pos _ hN).le)]
  calc
    _ ≤ √(2 * (n : ℝ)) * ((n : ℝ) / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
    _ = √(2 : ℝ) / √(n : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      field_simp [hN.ne', (Real.sqrt_pos.mpr hN).ne']
      nlinarith [Real.sq_sqrt hN.le]

/-- Source of the fixed-sector expression tested by the growing-charge witness. -/
def quadraticChargeProvenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Audits.R001_92.tendsto_relStd_quadratic_charge"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2176
    lineEnd := 2183
    latexLabel := some "eq:deltanav"
  }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end

end LeanHEP.Topics.StrongCP.Audits.R001_92
