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
# Order of limits for two observables in a geometric sector model

This toy example tests the order of limits in Ai:2022htq, CP_proceedings_arxiv.tex
L151–159. It makes no assumption that the weights are those of QCD. With
`q = 1 - exp(-Ω)`, each sector weight `q^|n|` tends to one, yet the sum at
`θ = π` approaches zero when the cutoff is removed first. A zero-sector
insertion of weight `1 - q` detects this cancellation.

The cutoff is the symmetric integer window of `PhaseFactorizedSectorModel`.
Each comparison uses one observable, with identical phases and weights in both orders.

* `geometric_sector_limits` compares the zero-sector insertion at θ = 0 and π.
  `no_volume_first_at_third_angle` shows why this example cannot be generalized to all θ.
* `parity_sector_limits` uses a different insertion, (1 − q)² times charge parity.
  For every real θ, volume first gives zero. Summing first gives four if exp(iθ) = −1
  and zero otherwise (`parity_cutoff_first`). Both orders have eventually nonzero
  denominators by `square_over_partition` and `partition_cutoff_limit`.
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

lemma complex_q_limit : Tendsto (fun Ω => (q Ω : ℂ)) atTop (𝓝 1) := by
  simpa only [Complex.ofReal_one] using! q_limit.ofReal

lemma q_ne_one (Ω : ℝ) : 1 - (q Ω : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
  exact Complex.ofReal_ne_zero.mpr (by simp [q, Real.exp_ne_zero])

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

lemma partition_volume_limit (θ : ℝ) (N : ℕ) : Tendsto (fun Ω => model.truncatedPartition θ N Ω)
    atTop (𝓝 (phaseWindowSum θ N)) := by
  unfold truncatedPartition sectorZ phaseWindowSum
  refine tendsto_finsetSum _ fun n _ => ?_
  simpa only [model, one_pow, Complex.ofReal_one, mul_one] using
    (q_limit.pow n.natAbs).ofReal.const_mul (Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))

/-- At fixed cutoff, the insertion vanishes for every nondegenerate phase window. -/
theorem volume_first (θ : ℝ) (hθ : ∀ᶠ N in atTop, phaseWindowSum θ N ≠ 0) :
    IteratedLimit (corr θ) atTop atTop 0 := by
  refine ⟨fun _ => 0, ?_, tendsto_const_nhds⟩
  filter_upwards [hθ] with N hN
  have hZ := partition_volume_limit θ N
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

/-- Add just the two new charges when increasing the symmetric cutoff. -/
lemma sum_window_succ {A : Type*} [AddCommMonoid A] (f : ℤ → A) (N : ℕ) :
    ∑ n ∈ sectorWindow (N + 1), f n =
      f (-(↑(N + 1 : ℕ) : ℤ)) + (f (↑(N + 1 : ℕ) : ℤ) + ∑ n ∈ sectorWindow N, f n) := by
  have step : sectorWindow (N + 1) =
      insert (-(↑(N + 1 : ℕ) : ℤ)) (insert (↑(N + 1 : ℕ) : ℤ) (sectorWindow N)) := by
    ext n
    simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [step, Finset.sum_insert, Finset.sum_insert]
  · simp only [sectorWindow, Finset.mem_Icc]
    omega
  · simp only [sectorWindow, Finset.mem_insert, Finset.mem_Icc]
    omega

lemma symmetric_sum (r : ℝ) (N : ℕ) :
    ∑ n ∈ sectorWindow N, r ^ n.natAbs = window r N := by
  induction N with
  | zero => simp [sectorWindow, window]; ring
  | succ N ih =>
    rw [sum_window_succ, ih, window_succ]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    ring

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

/-! ### Why the volume-first result needs a hypothesis on the angle

At θ = 2π/3 the pairs of opposite charges contribute phase factors −1, −1, 2
in succession. When N = 3k + 1 the partition sum decays at the same rate as
the insertion. When N = 3k the partition sum tends to one.
-/

def thirdAngle : ℝ := 2 * Real.pi / 3

def phasePair (θ : ℝ) (n : ℕ) : ℂ :=
  let z := Complex.exp (Complex.I * (θ : ℂ)) ^ n
  z⁻¹ + z

lemma partition_succ (θ Ω : ℝ) (N : ℕ) :
    model.truncatedPartition θ (N + 1) Ω = model.truncatedPartition θ N Ω +
      phasePair θ (N + 1) * (q Ω : ℂ) ^ (N + 1) := by
  have hp : Complex.exp (Complex.I * (↑(N + 1 : ℕ) : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) ^ (N + 1) := by
    rw [mul_comm Complex.I, mul_assoc, Complex.exp_natCast_mul]
  unfold truncatedPartition
  rw [sum_window_succ]
  simp only [sectorZ, model, Int.cast_neg, Int.cast_natCast, mul_neg, neg_mul,
    Complex.exp_neg, hp, Int.natAbs_neg, Int.natAbs_natCast, Complex.ofReal_pow, phasePair]
  ring

lemma third_angle_pairs (k : ℕ) :
    phasePair thirdAngle (3 * k + 1) = -1 ∧ phasePair thirdAngle (3 * k + 2) = -1 ∧
    phasePair thirdAngle (3 * k + 3) = 2 := by
  let z := Complex.exp (Complex.I * (thirdAngle : ℂ))
  have cube : z ^ 3 = 1 := by
    unfold z
    rw [← Complex.exp_natCast_mul]
    convert Complex.exp_two_pi_mul_I using 2
    unfold thirdAngle
    push_cast
    ring
  have hz : z ≠ 1 := by
    have hr : z.re = -(1 / 2) := by
      unfold z
      rw [mul_comm, Complex.exp_ofReal_mul_I_re,
        show thirdAngle = Real.pi - Real.pi / 3 by unfold thirdAngle; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    intro he
    rw [he] at hr
    norm_num at hr
  have sq : z ^ 2 = -1 - z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
    linear_combination cube
  have hi : z⁻¹ = z ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', cube])
  have per (j : ℕ) : phasePair thirdAngle (3 * k + j) = (z ^ j)⁻¹ + z ^ j := by
    change (z ^ (3 * k + j))⁻¹ + z ^ (3 * k + j) = _
    rw [pow_add, pow_mul, cube, one_pow, one_mul]
  rw [per 1, per 2, per 3, pow_one, cube, ← hi, inv_inv, hi, sq]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Each new block of three pairs adds −q^(3k+2) (1−q)² to the exceptional window. -/
lemma partition_third_angle (k : ℕ) (Ω : ℝ) :
    model.truncatedPartition thirdAngle (3 * k + 1) Ω =
      (1 - (q Ω : ℂ)) * (1 - (1 - (q Ω : ℂ)) *
        ∑ j ∈ Finset.range k, (q Ω : ℂ) ^ (3 * j + 2)) := by
  induction k with
  | zero =>
    have h : model.truncatedPartition thirdAngle 0 Ω = 1 := by
      simp [truncatedPartition, sectorWindow, sectorZ, model]
    rw [partition_succ, (third_angle_pairs 0).1]
    simp [h, sub_eq_add_neg]
  | succ k ih =>
    obtain ⟨_, h2, h3⟩ := third_angle_pairs k
    rw [partition_succ, (third_angle_pairs (k + 1)).1, Nat.mul_succ,
      partition_succ _ _ (3 * k + 2), h3, partition_succ _ _ (3 * k + 1), h2, ih,
      Finset.sum_range_succ]
    ring

/-- Two subsequences have different inner limits. Their denominators are eventually
nonzero even along the subsequence with a vanishing limiting phase sum. -/
theorem third_angle_limits (k : ℕ) :
    Tendsto (corr thirdAngle (3 * k)) atTop (𝓝 0) ∧
    Tendsto (corr thirdAngle (3 * k + 1)) atTop (𝓝 1) ∧
    ∀ᶠ Ω in atTop, model.truncatedPartition thirdAngle (3 * k) Ω ≠ 0 ∧
      model.truncatedPartition thirdAngle (3 * k + 1) Ω ≠ 0 := by
  have hq := complex_q_limit
  have hs : Tendsto (fun Ω => ∑ j ∈ Finset.range k, (q Ω : ℂ) ^ (3 * j + 2)) atTop
      (𝓝 (∑ j ∈ Finset.range k, (1 : ℂ) ^ (3 * j + 2))) :=
    tendsto_finsetSum _ fun j _ => hq.pow _
  have hd : Tendsto (fun Ω => 1 - (1 - (q Ω : ℂ)) *
      ∑ j ∈ Finset.range k, (q Ω : ℂ) ^ (3 * j + 2)) atTop (𝓝 1) := by
    simpa using! ((hq.const_sub 1).mul hs).const_sub 1
  have hz : Tendsto (fun Ω => model.truncatedPartition thirdAngle (3 * k) Ω)
      atTop (𝓝 1) := by
    have h := ((hq.const_sub 1).mul hd).add (hq.pow (3 * k + 1))
    rw [sub_self, zero_mul, zero_add, one_pow] at h
    refine h.congr' (Eventually.of_forall fun Ω => ?_)
    dsimp only
    rw [← partition_third_angle, partition_succ, (third_angle_pairs k).1]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change Tendsto (fun Ω => corr thirdAngle (3 * k) Ω) atTop (𝓝 0)
    simp_rw [corr_eq]
    simpa using! (q_limit.const_sub 1).ofReal.div hz one_ne_zero
  · have h := hd.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr' (Eventually.of_forall fun Ω => ?_)
    rw [corr_eq, Complex.ofReal_sub, Complex.ofReal_one, partition_third_angle]
    exact (inv_eq_one_div _).trans ((mul_div_mul_left 1 _ (q_ne_one Ω)).symm.trans
      (by rw [mul_one]))
  · filter_upwards [hz.eventually_ne one_ne_zero, hd.eventually_ne one_ne_zero] with Ω h0 h1
    rw [partition_third_angle]
    exact ⟨h0, mul_ne_zero (q_ne_one Ω) h1⟩

/-- **T001-13, Ai:2022htq#EXT-01.** The two-angle example cannot be extended to
all θ. At 2π/3 there is no volume-first iterated limit for this toy observable.
- **Proof by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem no_volume_first_at_third_angle (a : ℂ) :
    ¬ IteratedLimit (corr (2 * Real.pi / 3)) atTop atTop a := by
  rintro ⟨g, hg, ha⟩
  have subseq (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (v : ℂ)
      (h : ∀ k, Tendsto (corr thirdAngle (f k)) atTop (𝓝 v)) : a = v := by
    apply tendsto_nhds_unique (ha.comp hf)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hf.eventually hg] with k hk
    exact tendsto_nhds_unique (h k) hk
  have h0 := subseq (fun k => 3 * k) (tendsto_atTop_mono (fun k => by dsimp; omega)
    tendsto_id) 0 (fun k => (third_angle_limits k).1)
  have h1 := subseq (fun k => 3 * k + 1) (tendsto_atTop_mono (fun k => by dsimp; omega)
    tendsto_id) 1 (fun k => (third_angle_limits k).2.1)
  exact zero_ne_one (h0.symm.trans h1)

/-! ### An observable with a volume-first limit at every angle

Keep the same sector weights and insert the parity of the charge multiplied
by (1 − q)². The parity shifts the numerator angle by π. The extra power of
1 − q suppresses even the exceptional windows, whose partition sum has only
a simple zero at q = 1. Both orders below use this one observable.
-/

def parityInsertion (n : ℤ) (Ω : ℝ) : ℂ :=
  (1 - (q Ω : ℂ)) ^ 2 * Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) * model.g n Ω

def parityCorr (θ : ℝ) (N : ℕ) (Ω : ℝ) : ℂ :=
  model.truncatedCorrelatorRatio parityInsertion θ N Ω

lemma parity_corr_eq (θ : ℝ) (N : ℕ) (Ω : ℝ) :
    parityCorr θ N Ω = (1 - (q Ω : ℂ)) ^ 2 * model.truncatedPartition (θ + Real.pi) N Ω /
      model.truncatedPartition θ N Ω := by
  unfold parityCorr truncatedCorrelatorRatio
  congr 1
  unfold truncatedPartition
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sectorZ, Complex.ofReal_add, mul_add, Complex.exp_add, parityInsertion]
  ring

/-- Multiplying by this factor cancels the denominators of both geometric sums. -/
def kernel (θ : ℝ) (t : ℂ) : ℂ := 1 - phasePair θ 1 * t + t ^ 2

lemma pair_step (θ : ℝ) (n : ℕ) :
    phasePair θ (n + 1 + 1) = phasePair θ (n + 1) * phasePair θ 1 - phasePair θ n := by
  let z := Complex.exp (Complex.I * (θ : ℂ))
  have hi : z⁻¹ * z = 1 := inv_mul_cancel₀ (Complex.exp_ne_zero _)
  simp only [phasePair, ← inv_pow, pow_succ, pow_zero, one_mul]
  linear_combination -(z⁻¹ ^ n + z ^ n) * hi

/-- A finite identity, valid also at the zeros of the partition sum. -/
lemma finite_kernel (θ Ω : ℝ) (N : ℕ) :
    model.truncatedPartition θ N Ω * kernel θ (q Ω) =
      1 - (q Ω : ℂ) ^ 2 - (q Ω : ℂ) ^ (N + 1) *
        (phasePair θ (N + 1) - (q Ω : ℂ) * phasePair θ N) := by
  induction N with
  | zero =>
    have hz : model.truncatedPartition θ 0 Ω = 1 := by
      simp [truncatedPartition, sectorWindow, sectorZ, model]
    rw [hz, kernel, show phasePair θ 0 = 2 by simp [phasePair, one_add_one_eq_two]]
    ring
  | succ N ih =>
    rw [partition_succ, add_mul, ih, kernel, pair_step θ N]
    ring

lemma pair_eq_two (θ : ℝ) (n : ℕ) :
    phasePair θ n = 2 ↔ Complex.exp (Complex.I * (θ : ℂ)) ^ n = 1 := by
  let z := Complex.exp (Complex.I * (θ : ℂ)) ^ n
  have hn : z ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  change z⁻¹ + z = 2 ↔ z = 1
  constructor
  · intro h
    apply sub_eq_zero.mp
    by_contra hnz
    apply pow_ne_zero 2 hnz
    linear_combination z * h - inv_mul_cancel₀ hn
  · rintro he
    norm_num [he]

lemma kernel_limit (θ : ℝ) :
    Tendsto (fun Ω => kernel θ (q Ω)) atTop (𝓝 (kernel θ 1)) :=
  ((complex_q_limit.const_mul (phasePair θ 1)).const_sub 1).add (complex_q_limit.pow 2)

/-- Rescale both terms of a quotient by the same factor. A nonzero scaled
denominator limit certifies eventual nonvanishing of the original denominator. -/
lemma scaled_ratio {f g s : ℝ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hf : Tendsto (fun Ω => f Ω * s Ω) atTop (𝓝 0))
    (hg : Tendsto (fun Ω => g Ω * s Ω) atTop (𝓝 a)) :
    Tendsto (fun Ω => f Ω / g Ω) atTop (𝓝 0) ∧ ∀ᶠ Ω in atTop, g Ω ≠ 0 := by
  have h := hg.eventually_ne ha
  have hr := hf.div hg ha
  rw [zero_div] at hr
  constructor
  · refine hr.congr' ?_
    filter_upwards [h] with Ω hΩ
    exact mul_div_mul_right _ _ (right_ne_zero_of_mul hΩ)
  · filter_upwards [h] with Ω hΩ
    exact left_ne_zero_of_mul hΩ

/-- The factor (1 − q)² beats the strongest possible cancellation at any fixed cutoff. -/
theorem square_over_partition (θ : ℝ) (N : ℕ) :
    Tendsto (fun Ω => (1 - (q Ω : ℂ)) ^ 2 / model.truncatedPartition θ N Ω) atTop (𝓝 0) ∧
    ∀ᶠ Ω in atTop, model.truncatedPartition θ N Ω ≠ 0 := by
  have hq := complex_q_limit
  have hsq := (hq.const_sub 1).pow 2
  rw [sub_self, zero_pow (by decide : 2 ≠ 0)] at hsq
  by_cases ht : Complex.exp (Complex.I * (θ : ℂ)) = 1
  · have hs : phaseWindowSum θ N ≠ 0 := by
      have hw : phaseWindowSum θ N = (window 1 N : ℂ) := by
        simpa [phaseWindowSum] using signed_window θ 1 (by simpa using ht) (by simp) 1 N
      rw [hw, window_at_one]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hz := partition_volume_limit θ N
    exact ⟨by simpa using! hsq.div hz hs, hz.eventually_ne hs⟩
  -- The boundary term in `finite_kernel` cancels at q = 1 exactly in this case.
  by_cases he : phasePair θ (N + 1) = phasePair θ N
  · have hn : 1 + (1 : ℂ) - 1 ^ (N + 1) * phasePair θ N ≠ 0 := by
      rw [one_pow, one_mul, one_add_one_eq_two]
      intro h
      have hp := (sub_eq_zero.mp h).symm
      have hnext := (pair_eq_two θ (N + 1)).mp (he.trans hp)
      rw [pow_succ, (pair_eq_two θ N).mp hp, one_mul] at hnext
      exact ht hnext
    -- Factor out the simple zero before passing to the limit.
    refine scaled_ratio (s := fun Ω => kernel θ (q Ω) / (1 - (q Ω : ℂ))) hn ?_ ?_
    · have h := (hq.const_sub 1).mul (kernel_limit θ)
      rw [sub_self, zero_mul] at h
      refine h.congr' (Eventually.of_forall fun Ω => ?_)
      dsimp only
      field_simp [q_ne_one Ω]
    · refine ((hq.const_add 1).sub ((hq.pow (N + 1)).mul_const (phasePair θ N))).congr'
        (Eventually.of_forall fun Ω => ?_)
      dsimp only
      rw [← mul_div_assoc, finite_kernel, he, eq_div_iff (q_ne_one Ω)]
      ring
  · -- Otherwise the unscaled boundary term has a nonzero limit.
    have hn : 1 - (1 : ℂ) ^ 2 - 1 ^ (N + 1) *
        (phasePair θ (N + 1) - 1 * phasePair θ N) ≠ 0 := by
      simpa [sub_eq_zero] using Ne.symm he
    refine scaled_ratio (s := fun Ω => kernel θ (q Ω)) hn ?_ ?_
    · simpa only [zero_mul] using! hsq.mul (kernel_limit θ)
    · simp_rw [finite_kernel]
      exact ((hq.pow 2).const_sub 1).sub ((hq.pow (N + 1)).mul
        ((hq.mul_const (phasePair θ N)).const_sub (phasePair θ (N + 1))))

theorem parity_volume_first (θ : ℝ) : IteratedLimit (parityCorr θ) atTop atTop 0 := by
  refine ⟨fun _ => 0, Eventually.of_forall fun N => ?_, tendsto_const_nhds⟩
  have h := (square_over_partition θ N).1.mul (partition_volume_limit (θ + Real.pi) N)
  rw [zero_mul] at h
  refine h.congr' (Eventually.of_forall fun Ω => ?_)
  dsimp only
  rw [parity_corr_eq, div_mul_eq_mul_div]

lemma q_square_ne_one {Ω : ℝ} (hΩ : 0 ≤ Ω) : 1 - (q Ω : ℂ) ^ 2 ≠ 0 := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  obtain ⟨hl, hu⟩ := q_range hΩ
  exact Complex.ofReal_ne_zero.mpr (by nlinarith)

lemma pair_decay (θ : ℝ) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    Tendsto (fun n : ℕ => (q Ω : ℂ) ^ n * phasePair θ n) atTop (𝓝 0) := by
  let z := Complex.exp (Complex.I * (θ : ℂ))
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
  have h (u : ℂ) (hu : ‖u‖ = 1) :
      Tendsto (fun n : ℕ => ((q Ω : ℂ) * u) ^ n) atTop (𝓝 0) := by
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (q_range hΩ).1]
    exact (q_range hΩ).2
  simpa only [phasePair, z, mul_add, mul_pow, inv_pow, add_zero] using!
    (h z⁻¹ (by simp [hz])).add (h z hz)

/-- Removing the symmetric cutoff gives the Poisson kernel. The second conjunct
makes explicit that the limit and the finite quotients on the tail are well-defined. -/
theorem partition_cutoff_limit (θ : ℝ) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    Tendsto (fun N => model.truncatedPartition θ N Ω) atTop
      (𝓝 ((1 - (q Ω : ℂ) ^ 2) / kernel θ (q Ω))) ∧
    kernel θ (q Ω) ≠ 0 ∧ ∀ᶠ N in atTop, model.truncatedPartition θ N Ω ≠ 0 := by
  have hn := q_square_ne_one hΩ
  have h := pair_decay θ hΩ
  have hl : Tendsto (fun N => model.truncatedPartition θ N Ω * kernel θ (q Ω))
      atTop (𝓝 (1 - (q Ω : ℂ) ^ 2)) := by
    have ha := ((h.comp (tendsto_add_atTop_nat 1)).sub (h.const_mul ((q Ω : ℂ) ^ 2))).const_sub
      (1 - (q Ω : ℂ) ^ 2)
    rw [mul_zero, sub_zero, sub_zero] at ha
    refine ha.congr' (Eventually.of_forall fun N => ?_)
    dsimp only [Function.comp_apply]
    rw [finite_kernel]
    ring
  have hne := hl.eventually_ne hn
  obtain ⟨_, hw⟩ := hne.exists
  have hk := right_ne_zero_of_mul hw
  refine ⟨?_, hk, hne.mono fun _ hN => left_ne_zero_of_mul hN⟩
  exact (hl.div_const _).congr' (Eventually.of_forall fun _ => mul_div_cancel_right₀ _ hk)

lemma parity_cutoff_limit (θ : ℝ) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    Tendsto (fun N => parityCorr θ N Ω) atTop
      (𝓝 ((1 - (q Ω : ℂ)) ^ 2 * kernel θ (q Ω) / kernel (θ + Real.pi) (q Ω))) := by
  obtain ⟨ha, hka, _⟩ := partition_cutoff_limit θ hΩ
  obtain ⟨hb, hkb, _⟩ := partition_cutoff_limit (θ + Real.pi) hΩ
  have hn := q_square_ne_one hΩ
  have h := (hb.const_mul ((1 - (q Ω : ℂ)) ^ 2)).div ha (div_ne_zero hn hka)
  simp_rw [parity_corr_eq]
  convert h using 2
  field_simp

/-- Cutoff first detects precisely the character exp(iθ) = −1. -/
theorem parity_cutoff_first (θ : ℝ) :
    IteratedLimit (fun Ω N => parityCorr θ N Ω) atTop atTop
      (if Complex.exp (Complex.I * (θ : ℂ)) = -1 then 4 else 0) := by
  refine ⟨fun Ω => (1 - (q Ω : ℂ)) ^ 2 * kernel θ (q Ω) / kernel (θ + Real.pi) (q Ω),
    (eventually_ge_atTop (0 : ℝ)).mono fun _ h => parity_cutoff_limit θ h, ?_⟩
  have shift : Complex.exp (Complex.I * (↑(θ + Real.pi) : ℂ)) =
      -Complex.exp (Complex.I * (θ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, phase_pi]
    simp
  by_cases h : Complex.exp (Complex.I * (θ : ℂ)) = -1
  · rw [ite_eq_left h]
    have hθ : kernel θ 1 = 4 := by norm_num [kernel, phasePair, h]
    have hs (t : ℂ) : kernel (θ + Real.pi) t = (1 - t) ^ 2 := by
      have hp := (pair_eq_two (θ + Real.pi) 1).mpr (by rw [pow_one, shift, h, neg_neg])
      rw [kernel, hp]
      ring
    have hl := kernel_limit θ
    rw [hθ] at hl
    refine hl.congr' (Eventually.of_forall fun Ω => ?_)
    dsimp only
    rw [hs, mul_div_cancel_left₀ _ (pow_ne_zero _ (q_ne_one Ω))]
  · rw [ite_eq_right h]
    have hk : kernel (θ + Real.pi) 1 ≠ 0 := by
      intro hz
      have hp : phasePair (θ + Real.pi) 1 = 2 := by
        unfold kernel at hz
        linear_combination -hz
      have he := (pair_eq_two _ _).mp hp
      rw [pow_one, shift, neg_eq_iff_eq_neg] at he
      exact h he
    simpa using! (((complex_q_limit.const_sub 1).pow 2).mul (kernel_limit θ)).div
      (kernel_limit (θ + Real.pi)) hk

/--
**T001-13, Ai:2022htq#EXT-01.** With the parity insertion the volume-first limit
is zero for every real angle. Cutoff first gives zero at θ = 0 and four at θ = π.
- **Proof by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem parity_sector_limits :
    (∀ θ, IteratedLimit (parityCorr θ) atTop atTop 0) ∧
    LimitsCommuteAt (parityCorr 0) atTop atTop 0 ∧
    LimitsDisagree (parityCorr Real.pi) atTop atTop := by
  refine ⟨parity_volume_first, ⟨parity_volume_first 0, ?_⟩, 0, 4, by norm_num,
    parity_volume_first Real.pi, ?_⟩
  · simpa [show (1 : ℂ) ≠ -1 by norm_num] using parity_cutoff_first 0
  · simpa [phase_pi] using parity_cutoff_first Real.pi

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

def no_volume_first_at_third_angle_provenance : ProvenanceRecord :=
  { geometric_sector_limits_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.GeometricSectors.no_volume_first_at_third_angle" }

def parity_sector_limits_provenance : ProvenanceRecord :=
  { geometric_sector_limits_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.GeometricSectors.parity_sector_limits" }

end

end LeanHEP.Topics.StrongCP.GeometricSectors
