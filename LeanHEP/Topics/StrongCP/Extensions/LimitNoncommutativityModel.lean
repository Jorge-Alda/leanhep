/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Common.Regime
import LeanHEP.Topics.StrongCP.Defs.SectorPartition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A geometric model of the two orders of limits

This toy example tests the order of limits in Ai:2022htq, CP_proceedings_arxiv.tex
L151–159. It makes no assumption that the weights are those of QCD. With
`q = 1 - exp(-Ω)`, each sector weight `q^|n|` tends to one, yet the sum at
`θ = π` approaches zero when the cutoff is removed first. A zero-sector
insertion of weight `1 - q` detects this cancellation.

The cutoff is the symmetric integer window of `PhaseFactorizedSectorModel`.
The observable, phases and weights are the same in both orders of limits.
-/

namespace LeanHEP.Topics.StrongCP.GeometricSectors

open Filter Topology PhaseFactorizedSectorModel

noncomputable section

def q (Ω : ℝ) : ℝ := 1 - Real.exp (-Ω)

def model : PhaseFactorizedSectorModel where
  g n Ω := q Ω ^ n.natAbs
  g_neg n Ω := by simp

theorem weight_analytic (n : ℤ) (Ω : ℝ) : AnalyticAt ℝ (model.g n) Ω := by
  have h : AnalyticAt ℝ q Ω := analyticAt_const.sub (analyticAt_id.neg.rexp)
  exact h.fun_pow n.natAbs

lemma q_limit : Tendsto q atTop (𝓝 1) := by
  unfold q
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1

lemma q_range {Ω : ℝ} (h : 0 ≤ Ω) : 0 ≤ q Ω ∧ q Ω < 1 :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)),
    sub_lt_self _ (Real.exp_pos _)⟩

theorem sector_ratios : UniformSectorRatioAsymptotic model where
  g0_eventually_ne_zero := by simp [model]
  ratio_tendsto_one n := by simpa [model] using q_limit.pow n.natAbs

def insertion (n : ℤ) (Ω : ℝ) : ℂ := if n = 0 then ↑(1 - q Ω) else 0

def corr (θ : ℝ) (N : ℕ) (Ω : ℝ) : ℂ :=
  model.truncatedCorrelatorRatio insertion θ N Ω

lemma corr_eq (θ : ℝ) (N : ℕ) (Ω : ℝ) :
    corr θ N Ω = (↑(1 - q Ω) : ℂ) / model.truncatedPartition θ N Ω := by
  unfold corr truncatedCorrelatorRatio
  have h0 : (0 : ℤ) ∈ sectorWindow N := by simp [sectorWindow]
  rw [Finset.sum_eq_single_of_mem 0 h0 (by
    intro n _ hn
    simp [insertion, hn])]
  simp [insertion]

/-- At fixed cutoff, the insertion vanishes for every nondegenerate phase window. -/
theorem volume_first (θ : ℝ) (hθ : ∀ᶠ N in atTop, phaseWindowSum θ N ≠ 0) :
    IteratedLimit (corr θ) atTop atTop 0 := by
  refine ⟨fun _ => 0, ?_, tendsto_const_nhds⟩
  filter_upwards [hθ] with N hN
  have hZ : Tendsto (fun Ω => model.truncatedPartition θ N Ω)
      atTop (𝓝 (phaseWindowSum θ N)) := by
    unfold truncatedPartition sectorZ phaseWindowSum
    refine tendsto_finsetSum _ fun n _ => ?_
    simpa only [model, one_pow, Complex.ofReal_one, mul_one] using
      (q_limit.pow n.natAbs).ofReal.const_mul (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))
  simp_rw [corr_eq]
  simpa using! (q_limit.const_sub 1).ofReal.div hZ hN

/-- Symmetric geometric sum, counting the zero sector just once. -/
def window (r : ℝ) (N : ℕ) : ℝ :=
  2 * (∑ k ∈ Finset.range (N + 1), r ^ k) - 1

lemma window_succ (r : ℝ) (N : ℕ) :
    window r (N + 1) = window r N + 2 * r ^ (N + 1) := by
  unfold window
  rw [Finset.sum_range_succ _ (N + 1)]
  ring

lemma symmetric_sum (r : ℝ) (N : ℕ) :
    ∑ n ∈ sectorWindow N, r ^ n.natAbs = window r N := by
  induction N with
  | zero => simp [sectorWindow, window]; ring
  | succ N ih =>
    have step : sectorWindow (N + 1) =
        insert (-(↑(N + 1 : ℕ) : ℤ)) (insert (↑(N + 1 : ℕ) : ℤ) (sectorWindow N)) := by
      ext n
      simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [step, Finset.sum_insert, Finset.sum_insert, ih, window_succ]
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]
      ring
    · simp only [sectorWindow, Finset.mem_Icc]
      omega
    · simp only [sectorWindow, Finset.mem_insert, Finset.mem_Icc]
      omega

/-- The two real characters of the integer sectors are the trivial and alternating signs. -/
lemma signed_window (θ s : ℝ) (h : Complex.exp (Complex.I * (θ : ℂ)) = (s : ℂ))
    (hs : s⁻¹ = s) (r : ℝ) (N : ℕ) :
    (∑ n ∈ sectorWindow N, Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
      (↑(r ^ n.natAbs) : ℂ)) = (window (s * r) N : ℂ) := by
  rw [← symmetric_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow, Complex.ofReal_mul, Complex.ofReal_pow s]
  congr 1
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [Int.cast_natCast, mul_comm Complex.I, mul_assoc, Complex.exp_natCast_mul, h,
      Int.natAbs_natCast]
  · rw [Int.cast_neg, Int.cast_natCast, mul_neg, neg_mul, mul_comm Complex.I, mul_assoc,
      ← mul_neg, Complex.exp_natCast_mul, Complex.exp_neg, h, ← Complex.ofReal_inv, hs,
      Int.natAbs_neg, Int.natAbs_natCast]

lemma window_at_one (N : ℕ) : window 1 N = 2 * (N : ℝ) + 1 := by
  simp [window]
  ring

lemma window_at_neg_one (N : ℕ) : window (-1) N = (-1 : ℝ) ^ N := by
  induction N with
  | zero => simp [window]; ring
  | succ N ih => rw [window_succ, ih, pow_succ]; ring

lemma phase_window_nonzero (θ s : ℝ) (h : Complex.exp (Complex.I * (θ : ℂ)) = (s : ℂ))
    (hs : s⁻¹ = s) (hN : ∀ N, window s N ≠ 0) : ∀ᶠ N in atTop, phaseWindowSum θ N ≠ 0 := by
  refine Eventually.of_forall fun N => ?_
  have heq : phaseWindowSum θ N = (window s N : ℂ) := by
    simpa [phaseWindowSum] using signed_window θ s h hs 1 N
  exact heq ▸ Complex.ofReal_ne_zero.mpr (hN N)

lemma window_limit (r : ℝ) (hr : ‖r‖ < 1) :
    Tendsto (window r) atTop (𝓝 (2 * (1 - r)⁻¹ - 1)) := by
  have h := (hasSum_geometric_of_norm_lt_one hr).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact (h.const_mul 2).sub_const 1

/-- At fixed nonnegative volume the two real characters yield absolutely convergent sums. -/
theorem cutoff_limit (θ s : ℝ) (h : Complex.exp (Complex.I * (θ : ℂ)) = (s : ℂ))
    (hs : s⁻¹ = s) (hn : ‖s‖ = 1) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    Tendsto (fun N => corr θ N Ω) atTop
      (𝓝 (↑((1 - q Ω) * (1 - s * q Ω) / (1 + s * q Ω)) : ℂ)) := by
  obtain ⟨hq, hlt⟩ := q_range hΩ
  have hr : ‖s * q Ω‖ < 1 := by
    rw [norm_mul, hn, one_mul, Real.norm_eq_abs, abs_of_nonneg hq]
    exact hlt
  have hb := abs_lt.mp (show |s * q Ω| < 1 by simpa using hr)
  have hm : 1 - s * q Ω ≠ 0 := sub_ne_zero.mpr hb.2.ne'
  have hp : 1 + s * q Ω ≠ 0 := ne_of_gt (by rw [add_comm]; exact neg_lt_iff_pos_add.mp hb.1)
  have hd := window_limit _ hr
  have hform : 2 * (1 - s * q Ω)⁻¹ - 1 = (1 + s * q Ω) / (1 - s * q Ω) := by
    field_simp
    ring
  rw [hform] at hd
  have ht := (tendsto_const_nhds (x := 1 - q Ω)).div hd (div_ne_zero hp hm)
  rw [div_div_eq_mul_div] at ht
  refine ht.ofReal.congr' (Eventually.of_forall fun N => ?_)
  simp only [corr_eq, Pi.div_apply, Complex.ofReal_div]
  exact congrArg (fun z : ℂ => ↑(1 - q Ω) / z) (signed_window θ s h hs (q Ω) N).symm

lemma phase_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = ((-1 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.exp_pi_mul_I, Complex.ofReal_neg, Complex.ofReal_one]

theorem volume_first_zero : IteratedLimit (corr 0) atTop atTop 0 :=
  volume_first 0 (phase_window_nonzero 0 1 (by simp) (by simp) (by
    intro N
    rw [window_at_one]
    positivity))

theorem volume_first_pi : IteratedLimit (corr Real.pi) atTop atTop 0 :=
  volume_first _ (phase_window_nonzero _ (-1) phase_pi (by simp) (by
    intro N
    rw [window_at_neg_one]
    exact pow_ne_zero _ (by norm_num)))

theorem cutoff_first_zero :
    IteratedLimit (fun Ω N => corr 0 N Ω) atTop atTop 0 := by
  refine ⟨fun Ω => (↑((1 - q Ω) * (1 - q Ω) / (1 + q Ω)) : ℂ), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Ω hΩ
    simpa only [one_mul] using cutoff_limit 0 1 (by simp) (by simp) (by simp) hΩ
  · have h := q_limit.const_sub 1
    simpa using! ((h.mul h).div (q_limit.const_add 1) (by norm_num)).ofReal

theorem cutoff_first_pi :
    IteratedLimit (fun Ω N => corr Real.pi N Ω) atTop atTop 2 := by
  refine ⟨fun Ω => (↑(1 + q Ω) : ℂ), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Ω hΩ
    have hn : 1 - q Ω ≠ 0 := sub_ne_zero.mpr (q_range hΩ).2.ne'
    simpa only [neg_one_mul, sub_neg_eq_add, ← sub_eq_add_neg, mul_div_cancel_left₀ _ hn]
      using cutoff_limit _ (-1) phase_pi (by simp) (by simp) hΩ
  · simpa [one_add_one_eq_two] using (q_limit.const_add 1).ofReal

/--
**T001-13.** For the same analytic sector weights and insertion, volume first gives
zero at both angles. Cutoff first gives zero at θ = 0 and two at θ = π.
This is a toy extension of the limit ordering in Ai:2022htq, arXiv:2205.15093v1,
`CP_proceedings_arxiv.tex:L151-L157` (eq:finalcorrelators).
- **Proof by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem geometric_sector_limits :
    LimitsCommuteAt (corr 0) atTop atTop 0 ∧ LimitsDisagree (corr Real.pi) atTop atTop :=
  ⟨⟨volume_first_zero, cutoff_first_zero⟩, 0, 2, by norm_num, volume_first_pi, cutoff_first_pi⟩

def geometric_sector_limits_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EXT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.GeometricSectors.geometric_sector_limits"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 151
    lineEnd := 157
    latexLabel := some "eq:finalcorrelators"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end

end LeanHEP.Topics.StrongCP.GeometricSectors
