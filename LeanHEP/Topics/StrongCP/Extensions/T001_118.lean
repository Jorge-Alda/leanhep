import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_117
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Linear response and the order of the sector and volume limits

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L2224–2228, LIMIT-06.
We use the gas of T001-103, a positive scale κ, and |j| ≤ N.
The phase increment h is measured from θ₀. The shift by the flavour sign
then drops out of every weight. The coefficient uses the global raw second
moment per volume at the reference angle. No subvolume enters here.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
-/

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_117

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_118

theorem reference_shift (nf : ℕ) (h : ℝ) :
    phaseExp (T001_103.theta0 nf + h + nf * Real.pi) = phaseExp h := by
  rw [add_right_comm]
  have hu := T001_103.unit_phase nf
  unfold phaseExp at *
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, hu, one_mul]

theorem reference_weights (nf : ℕ) (h t : ℝ) (N : ℕ) (Ω κ : ℝ) :
    T001_103.weighted t (T001_103.theta0 nf + h + nf * Real.pi) = T001_103.weighted t h ∧
    meanDensity κ (T001_103.theta0 nf + h + nf * Real.pi) N Ω = meanDensity κ h N Ω ∧
    T001_103.raw κ (T001_103.theta0 nf + h + nf * Real.pi) N Ω = T001_103.raw κ h N Ω := by
  refine ⟨?_, ?_, ?_⟩
  · funext p
    simp only [T001_103.weighted, reference_shift]
  · simp only [meanDensity, firstWindow, phaseWeightedDen, reference_shift]
  · simp only [T001_103.raw, T001_103.second, phaseWeightedDen, reference_shift]

/-- At every positive volume the unrestricted sum gives the same density. -/
theorem full_density (κ h : ℝ) {Ω : ℝ} (hv : 0 < Ω) :
    T001_103.mean (κ*Ω) h / (Ω : ℂ) = ((2*κ*Real.sin h : ℝ) : ℂ) * Complex.I := by
  rw [T001_103.mean_log_derivative, T001_103.log_slope]
  push_cast
  have hΩ := Complex.ofReal_ne_zero.mpr hv.ne'
  field_simp

/-- The uniform cubic bound strengthens the quadratic remainder in L2226. -/
theorem full_response {κ Ω : ℝ} (hk : 0 < κ) (hv : 0 < Ω) (h : ℝ) :
    T001_103.susceptibility κ Ω 0 = 2 * (κ : ℂ) ∧
    ‖T001_103.mean (κ*Ω) h / (Ω : ℂ) -
        Complex.I * (h : ℂ) * T001_103.susceptibility κ Ω 0‖ ≤ κ / 3 * |h|^3 := by
  have hc : T001_103.susceptibility κ Ω 0 = 2 * (κ : ℂ) := by
    simp [T001_103.phased_moment κ 0 hv]
  refine ⟨hc, ?_⟩
  rw [full_density κ h hv, hc, show ((2*κ*Real.sin h : ℝ) : ℂ) * Complex.I -
    Complex.I * h * (2 * (κ : ℂ)) = Complex.I * ((2*κ*(Real.sin h-h) : ℝ) : ℂ) by
      push_cast; ring]
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2*κ), abs_sub_comm]
  nlinarith [mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le h) hk.le]

/-- At a regular fixed cutoff the density and its reference coefficient both
vanish in the volume limit. At cancellation the raw moment at h also changes. -/
theorem fixed_limits {κ : ℝ} (hk : 0 < κ) (h : ℝ) (N : ℕ) :
    Tendsto (T001_103.raw κ 0 N) atTop (𝓝 0) ∧
    (phaseWindowSum h N ≠ 0 →
      Tendsto (meanDensity κ h N) atTop (𝓝 0) ∧
      Tendsto (T001_103.raw κ h N) atTop (𝓝 0)) ∧
    (phaseWindowSum h N = 0 →
      Tendsto (meanDensity κ h N) atTop
        (𝓝 (4 * (κ : ℂ) * Complex.I * (Real.tan (h / 2) : ℂ))) ∧
      Tendsto (T001_103.raw κ h N) atTop (𝓝 (-4 * (κ : ℂ)))) := by
  refine ⟨T001_103.regular_window hk ?_,
    fun hr => ⟨mean_regular_window hk hr, T001_103.regular_window hk hr⟩,
    fun hc => ⟨mean_cancelling_window hk hc, T001_103.cancelling_window hk hc⟩⟩
  rw [phaseWindowSum_of_phaseExp_eq_one N (by simp [phaseExp])]
  exact_mod_cast (show 2*N+1 ≠ 0 by omega)

/-- For fixed h both volume-first global moments have precisely the same
existence criterion. In particular the reference coefficient tends to zero. -/
theorem volume_response {κ : ℝ} (hk : 0 < κ) (h : ℝ) (L : ℂ) :
    IteratedLimit (T001_103.raw κ 0) atTop atTop 0 ∧
    (IteratedLimit (meanDensity κ h) atTop atTop L ↔
      (∀ N, phaseWindowSum h N ≠ 0) ∧ L = 0) ∧
    (IteratedLimit (T001_103.raw κ h) atTop atTop L ↔
      (∀ N, phaseWindowSum h N ≠ 0) ∧ L = 0) :=
  ⟨T001_103.reference_volume_first hk (by simp [phaseExp]), mean_volume_first_iff hk h L,
    T001_103.volume_first_iff hk h L⟩

/-- The second-moment recurrence reduces the reference sum to translates
of the partition function. -/
lemma second_series {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℤ => (j : ℂ)^2 * phaseExp 0 ^ j * (T001_92.sectorZ j t : ℂ))
      (2 * (t : ℂ) * (T001_103.partition t 0 : ℂ)) := by
  have shift (r : ℤ) : HasSum (fun j : ℤ => T001_103.kernel (j+r) t)
      (T001_103.partition t 0 : ℂ) := by
    simpa [Function.comp_def, phaseExp, T001_92.sectorZ_eq_besselI, T001_103.kernel] using
      (Equiv.addRight r).hasSum_iff.mpr (sector_sum t 0)
  have hs := (((shift (-1)).add (shift 1)).mul_left (t : ℂ)).add
    ((((shift (-2)).sub ((shift 0).mul_left 2)).add (shift 2)).mul_left ((t : ℂ)^2))
  convert hs.congr_fun (g := fun j : ℤ => (j : ℂ)^2 * phaseExp 0 ^ j *
    (T001_92.sectorZ j t : ℂ)) (fun j => ?_) using 1
  · ring
  · simpa [phaseExp, T001_92.sectorZ_eq_besselI, T001_103.kernel, sub_eq_add_neg] using
      T001_103.second_shift j ht

theorem cutoff_coefficient {κ Ω : ℝ} (hk : 0 < κ) (hv : 0 < Ω) :
    Tendsto (fun N => T001_103.raw κ 0 N Ω) atTop (𝓝 (2 * (κ : ℂ))) := by
  have hd := (sector_sum (κ*Ω) 0).comp ChargeCutoff.windows_tendsto
  have hn := (second_series (mul_pos hk hv)).comp ChargeCutoff.windows_tendsto
  have hZ : (T001_103.partition (κ*Ω) 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hΩ := Complex.ofReal_ne_zero.mpr hv.ne'
  simp only [T001_103.raw_eq_sector_ratio]
  convert hn.div (hd.const_mul (Ω : ℂ)) (mul_ne_zero hΩ hZ) using 1
  congr 1
  push_cast
  field_simp

theorem cutoff_response {κ : ℝ} (hk : 0 < κ) (h : ℝ) :
    IteratedLimit (fun Ω N => meanDensity κ h N Ω) atTop atTop
      (((2*κ*Real.sin h : ℝ) : ℂ) * Complex.I) ∧
    IteratedLimit (fun Ω N => T001_103.raw κ 0 N Ω) atTop atTop (2 * (κ : ℂ)) :=
  ⟨mean_cutoff_first hk h, fun _ => 2 * (κ : ℂ),
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hv => cutoff_coefficient hk hv,
    tendsto_const_nhds⟩

open LeanHEP.Topics.StrongCP.SmallVolumeConverse

/-! ### Uniform control in the symmetric cutoff at fixed volume -/

lemma weight_pos {t : ℝ} (ht : 0 < t) (j : ℤ) : 0 < T001_92.sectorZ j t := by
  rw [T001_92.sectorZ_eq_besselI]
  exact T001_92.besselI_pos _ (by positivity)

/-- Absolute moments before normalization. -/
def absMoment (t : ℝ) (n : ℕ) : ℝ :=
  ∑' j : ℤ, |(j : ℝ)|^n * T001_92.sectorZ j t

lemma moment_summable {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Summable (fun j : ℤ => |(j : ℝ)|^n * T001_92.sectorZ j t) := by
  have aux (m : ℕ) (r : ℤ) :
      Summable (fun j : ℤ => (j : ℂ)^m * T001_103.kernel (j+r) t) := by
    induction m generalizing r with
    | zero =>
      have h := (Equiv.addRight r).summable_iff.mpr (T001_117.sector_sum t 0).summable
      simpa [T001_103.kernel, T001_92.sectorZ_eq_besselI, phaseExp, Function.comp_def] using h
    | succ m ih =>
      refine ((((ih (r-1)).sub (ih (r+1))).mul_left (t : ℂ)).sub
        ((ih r).mul_left (r : ℂ))).congr fun j => ?_
      have h := T001_103.first_shift (j+r) ht
      rw [Int.cast_add, add_sub_assoc, add_assoc] at h
      rw [pow_succ]
      linear_combination -(j : ℂ)^m * h
  exact (aux n 0).norm.congr fun j => by
    simp only [add_zero, T001_103.kernel, norm_mul, norm_pow, Complex.norm_intCast,
      Complex.norm_real, Real.norm_eq_abs, ← T001_92.sectorZ_eq_besselI,
      abs_of_pos (weight_pos ht j)]

lemma moment_bound {t : ℝ} (ht : 0 < t) (N n : ℕ) :
    ∑ j ∈ sectorWindow N, |(j : ℝ)|^n * T001_92.sectorZ j t ≤ absMoment t n :=
  (moment_summable ht n).sum_le_tsum _ (fun j _ => mul_nonneg (by positivity) (weight_pos ht j).le)

def cosineSum (t h : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ sectorWindow N, Real.cos (j * h) * T001_92.sectorZ j t

def sineMoment (t h : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ sectorWindow N, (j : ℝ) * Real.sin (j * h) * T001_92.sectorZ j t

def secondSum (t : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ sectorWindow N, (j : ℝ)^2 * T001_92.sectorZ j t

lemma symmetrize (N : ℕ) (f : ℤ → ℂ) :
    ∑ j ∈ sectorWindow N, f j = ∑ j ∈ sectorWindow N, (f j + f (-j))/2 := by
  have hm (j : ℤ) (hj : j ∈ sectorWindow N) : -j ∈ sectorWindow N := by
    simp only [sectorWindow, Finset.mem_Icc] at hj ⊢
    omega
  have he : ∑ j ∈ sectorWindow N, f (-j) = ∑ j ∈ sectorWindow N, f j :=
    Finset.sum_nbij' Neg.neg Neg.neg hm hm (fun j _ => neg_neg j) (fun j _ => neg_neg j)
      (fun _ _ => rfl)
  rw [← Finset.sum_div, Finset.sum_add_distrib, he]
  ring

lemma phase_trig (h : ℝ) (j : ℤ) :
    phaseExp h ^ j = (Real.cos (j*h) : ℂ) + (Real.sin (j*h) : ℂ) * Complex.I := by
  rw [phaseExp, ← Complex.exp_intCast_mul, Complex.ofReal_cos, Complex.ofReal_sin,
      ← Complex.exp_mul_I]
  push_cast
  ring_nf

theorem window_cosine (t h : ℝ) (N : ℕ) :
    ∑ j ∈ sectorWindow N, phaseExp h ^ j * (T001_92.sectorZ j t : ℂ) = (cosineSum t h N : ℂ) := by
  rw [symmetrize, cosineSum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [phase_trig, Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    Complex.ofReal_mul, T001_92.sectorZ_eq_besselI, besselI_neg]
  ring

theorem window_sine (t h : ℝ) (N : ℕ) :
    ∑ j ∈ sectorWindow N, (j : ℂ) * phaseExp h ^ j * (T001_92.sectorZ j t : ℂ) =
      Complex.I * (sineMoment t h N : ℂ) := by
  rw [symmetrize, sineMoment, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [phase_trig, Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_intCast, T001_92.sectorZ_eq_besselI, besselI_neg]
  ring

lemma cosine_zero_bound {t : ℝ} (ht : 0 < t) (N : ℕ) :
    T001_92.sectorZ 0 t ≤ cosineSum t 0 N := by
  simp only [cosineSum, mul_zero, Real.cos_zero, one_mul]
  exact Finset.single_le_sum (f := fun j => T001_92.sectorZ j t)
    (fun j _ => (weight_pos ht j).le) (by simp [sectorWindow])

lemma cosine_error {t : ℝ} (ht : 0 < t) (h : ℝ) (N : ℕ) :
    |cosineSum t 0 N - cosineSum t h N| ≤ absMoment t 2 * h^2 / 2 := by
  have hc (x : ℝ) : |1 - Real.cos x| ≤ x^2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
    have he : Real.cos x = 2 * Real.cos (x/2)^2 - 1 := by
      rw [← Real.cos_two_mul, show 2 * (x / 2) = x by ring]
    linarith [Real.sin_sq_add_cos_sq (x/2), Real.sin_sq_le_sq (x := x/2)]
  simp only [cosineSum, mul_zero, Real.cos_zero, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (moment_bound ht N 2) (sq_nonneg h)) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← sub_mul, abs_mul, abs_of_pos (weight_pos ht j), sq_abs]
  exact (mul_le_mul_of_nonneg_right (hc _) (weight_pos ht j).le).trans_eq (by ring)

lemma sine_error {t : ℝ} (ht : 0 < t) (h : ℝ) (N : ℕ) :
    |sineMoment t h N - h * secondSum t N| ≤ absMoment t 4 * |h|^3 / 6 := by
  rw [sineMoment, secondSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (moment_bound ht N 4) (by positivity : 0 ≤ |h|^3))
      (by norm_num : (0:ℝ) ≤ 6))
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show (j : ℝ) * Real.sin (j*h) * T001_92.sectorZ j t -
      h * ((j : ℝ)^2 * T001_92.sectorZ j t) =
      (j : ℝ) * (Real.sin (j*h) - j*h) * T001_92.sectorZ j t by ring,
      abs_mul, abs_mul, abs_of_pos (weight_pos ht j), abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.abs_sub_sin_le _) (abs_nonneg _)) (weight_pos ht j).le).trans_eq ?_
  rw [abs_mul]
  ring

lemma second_bound {t : ℝ} (ht : 0 < t) (N : ℕ) : |secondSum t N| ≤ absMoment t 2 := by
  have hp : 0 ≤ secondSum t N :=
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (weight_pos ht j).le
  rw [abs_of_nonneg hp]
  simpa only [sq_abs, secondSum] using moment_bound ht N 2

lemma quotient_error {S C B P A V M Q h : ℝ}
    (hV : 0 < V) (hA : 0 < A) (hB : A ≤ B) (hC : A/2 ≤ C)
    (hP : |P| ≤ M) (hc : |B-C| ≤ M * h^2 / 2) (hs : |S-h*P| ≤ Q * |h|^3 / 6) :
    |S / (V*C) - h * (P / (V*B))| ≤
      ((Q/6 + M^2/(2*A)) / (V*(A/2))) * |h|^3 := by
  have hp := (abs_nonneg _).trans hP
  have hb := lt_of_lt_of_le hA hB
  have hcp : 0 < C := lt_of_lt_of_le (by positivity) hC
  have h₁ : |h * P * (B-C) / B| ≤ (M^2 / (2*A)) * |h|^3 := by
    rw [abs_div, abs_of_pos hb, abs_mul, abs_mul]
    have hn := mul_le_mul (mul_le_mul_of_nonneg_left hP (abs_nonneg h)) hc
      (abs_nonneg _) (mul_nonneg (abs_nonneg h) hp)
    refine (div_le_div₀ ((by positivity : 0 ≤ |h| * |P| * |B-C|).trans hn) hn hA hB).trans_eq ?_
    · rw [← sq_abs h]
      ring
  rw [show S / (V*C) - h * (P / (V*B)) =
        ((S-h*P) + h * P * (B-C) / B) / (V*C) by field_simp; ring,
    abs_div, abs_of_pos (mul_pos hV hcp)]
  have he := (abs_add_le (S-h*P) (h*P*(B-C)/B)).trans (add_le_add hs h₁)
  exact (div_le_div₀ ((abs_nonneg _).trans he) he (mul_pos hV (by positivity))
    (mul_le_mul_of_nonneg_left hC hV.le)).trans_eq (by ring)

/-- A cubic error constant independent of the cutoff. -/
def cutoffConstant (κ Ω : ℝ) : ℝ :=
  let t := κ*Ω
  let A := T001_92.sectorZ 0 t
  (absMoment t 4 / 6 + absMoment t 2 ^ 2 / (2*A)) / (Ω * (A/2))

/-- The window expansion at effective phase zero holds on a common neighborhood
for all cutoffs when the positive volume and scale are fixed. -/
theorem finite_response {κ Ω : ℝ} (hk : 0 < κ) (hv : 0 < Ω) (h : ℝ) (N : ℕ)
    (hh : absMoment (κ*Ω) 2 * h^2 ≤ T001_92.sectorZ 0 (κ*Ω)) :
    (Ω : ℂ) * ∑ j ∈ sectorWindow N, phaseExp h ^ j * (T001_92.sectorZ j (κ*Ω) : ℂ) ≠ 0 ∧
    ‖T001_117.meanDensity κ h N Ω - Complex.I * (h : ℂ) * T001_103.raw κ 0 N Ω‖ ≤
      cutoffConstant κ Ω * |h|^3 := by
  have ht := mul_pos hk hv
  have hb := cosine_zero_bound ht N
  have hc := cosine_error ht h N
  have hl : T001_92.sectorZ 0 (κ*Ω) / 2 ≤ cosineSum (κ*Ω) h N := by
    linarith [(le_abs_self _).trans hc]
  have hp := weight_pos ht 0
  rw [window_cosine]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne')
    (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le (by positivity) hl).ne'), ?_⟩
  have hs : ∑ j ∈ sectorWindow N, (j : ℂ)^2 * phaseExp 0 ^ j *
      (T001_92.sectorZ j (κ*Ω) : ℂ) = (secondSum (κ*Ω) N : ℂ) := by
    simp [phaseExp, secondSum, Complex.ofReal_sum]
  rw [T001_117.meanDensity_eq_sector_ratio, T001_103.raw_eq_sector_ratio, hs,
    window_cosine, window_cosine, window_sine]
  have he (S C P B : ℝ) :
      Complex.I * (S : ℂ) / (Ω * (C : ℂ)) -
        Complex.I * (h : ℂ) * ((P : ℂ) / (Ω * (B : ℂ))) =
      Complex.I * ((S / (Ω*C) - h * (P / (Ω*B)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact quotient_error hv hp hb hl (second_bound ht N) hc (sine_error ht h N)

theorem finite_response_uniform {κ Ω : ℝ} (hk : 0 < κ) (hv : 0 < Ω) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ N : ℕ,
      (Ω : ℂ) * ∑ j ∈ sectorWindow N, phaseExp h ^ j * (T001_92.sectorZ j (κ*Ω) : ℂ) ≠ 0 ∧
      ‖T001_117.meanDensity κ h N Ω - Complex.I * (h : ℂ) * T001_103.raw κ 0 N Ω‖ ≤
        cutoffConstant κ Ω * |h|^3 := by
  have hc : Continuous (fun h : ℝ => absMoment (κ*Ω) 2 * h^2) := by fun_prop
  have hb : absMoment (κ*Ω) 2 * (0 : ℝ)^2 < T001_92.sectorZ 0 (κ*Ω) := by
    simpa using weight_pos (mul_pos hk hv) 0
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hb)] with h hh N
  exact finite_response hk hv h N (le_of_lt hh)


/-- At fixed positive volume any nonzero increments approaching zero recover
the unrestricted response as the cutoff grows. -/
theorem finite_moving_slope {κ Ω : ℝ} (hk : 0 < κ) (hv : 0 < Ω)
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝[≠] 0)) :
    Tendsto (fun N => meanDensity κ (h N) N Ω / (h N : ℂ)) atTop
      (𝓝 (2 * (κ : ℂ) * Complex.I)) := by
  obtain ⟨hl, hn⟩ := tendsto_nhdsWithin_iff.mp hh
  have hc := (cutoff_coefficient hk hv).const_mul Complex.I
  rw [mul_comm Complex.I] at hc
  suffices he : Tendsto (fun N => meanDensity κ (h N) N Ω / (h N : ℂ) -
        Complex.I * T001_103.raw κ 0 N Ω) atTop (𝓝 0) by
    simpa only [zero_add, sub_add_cancel] using he.add hc
  apply squeeze_zero_norm' _ (show Tendsto (fun N => cutoffConstant κ Ω * |h N|^2)
      atTop (𝓝 0) by simpa using (hl.abs.pow 2).const_mul (cutoffConstant κ Ω))
  filter_upwards [hn, hl.eventually (finite_response_uniform hk hv)] with N hN hbound
  have hne : h N ≠ 0 := hN
  have hz := Complex.ofReal_ne_zero.mpr hne
  rw [div_sub' hz, norm_div, Complex.norm_real, Real.norm_eq_abs]
  apply (div_le_iff₀ (abs_pos.mpr hne)).mpr
  rw [← mul_assoc (h N : ℂ), mul_comm (h N : ℂ) Complex.I, mul_assoc (cutoffConstant κ Ω), ← pow_succ]
  exact (hbound N).2

/-! ### Shrinking angles after the volume limit -/

/-- The volume-first mean density divided by the nonzero phase increment h.
At zero we set the quotient to zero. -/
def windowSlope (κ h : ℝ) (N : ℕ) : ℂ :=
  if phaseWindowSum h N = 0 then
    2 * (κ : ℂ) * Complex.I * ((Real.tan (h / 2) / (h / 2) : ℝ) : ℂ)
  else 0

theorem volume_slope {κ : ℝ} (hk : 0 < κ) (h : ℝ) (N : ℕ) :
    Tendsto (fun Ω => meanDensity κ h N Ω / (h : ℂ)) atTop (𝓝 (windowSlope κ h N)) := by
  unfold windowSlope
  split
  next hc =>
    have hl := (mean_cancelling_window hk hc).div_const (h : ℂ)
    convert hl using 2
    push_cast
    ring
  next hr =>
    simpa only [zero_div] using (mean_regular_window hk hr).div_const (h : ℂ)

theorem fixed_window_slope (κ : ℝ) (N : ℕ) :
    ∀ᶠ h : ℝ in 𝓝 0, windowSlope κ h N = 0 := by
  have hc : Continuous (fun h => phaseWindowSum h N) := by
    unfold phaseWindowSum
    fun_prop
  have hz : phaseWindowSum 0 N ≠ 0 := by
    rw [phaseWindowSum_of_phaseExp_eq_one N (by simp [phaseExp])]
    exact_mod_cast (show 2*N+1 ≠ 0 by omega)
  filter_upwards [(hc.tendsto 0).eventually_ne hz] with h hh
  exact ite_eq_right hh

def movingAngle (N : ℕ) : ℝ := 2 * Real.pi / (2 * N + 1)

theorem moving_cancellation {N : ℕ} (hN : 0 < N) : phaseWindowSum (movingAngle N) N = 0 := by
  simpa [movingAngle] using (phaseWindowSum_rat_eq_zero_iff 1
    (by omega : 0 < 2*N+1) (Int.gcd_one_left _) N).mpr ⟨by omega, dvd_refl _⟩

theorem moving_angles :
    Tendsto movingAngle atTop (𝓝[≠] 0) ∧
    Tendsto (fun N => movingAngle N / 2) atTop (𝓝[≠] 0) := by
  have h : Tendsto movingAngle atTop (𝓝 0) := by
    unfold movingAngle
    apply Tendsto.const_div_atTop
    exact tendsto_atTop_mono (fun n => show (n : ℝ) ≤ 2*n+1 by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have hp (n : ℕ) : 0 < movingAngle n := by unfold movingAngle; positivity
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall fun n => (hp n).ne'⟩,
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using h.div_const 2,
      Eventually.of_forall fun n => (div_pos (hp n) (by norm_num : (0 : ℝ) < 2)).ne'⟩⟩

/-- After taking volume to infinity at positive scale, the slopes at 2π/(2N+1)
tend to 2iκ as N grows. The half-angle slopes vanish for every N. -/
theorem moving_window_slopes (κ : ℝ) :
    Tendsto (fun N => windowSlope κ (movingAngle N) N) atTop (𝓝 (2 * (κ : ℂ) * Complex.I)) ∧
    ∀ N, windowSlope κ (movingAngle N / 2) N = 0 := by
  constructor
  · have hl := (Complex.continuous_ofReal.tendsto _).comp
      (Real.tendsto_tan_div_nhdsNE_zero.comp moving_angles.2)
    have hm := hl.const_mul (2 * (κ : ℂ) * Complex.I)
    rw [Complex.ofReal_one, mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, windowSlope, ite_eq_left (moving_cancellation hn)]
  · intro N
    apply ite_eq_right
    rw [movingAngle, div_div, mul_comm (2 * (N : ℝ) + 1) 2]
    simpa using phaseWindowSum_ne_zero_of_even_denom 1 (by omega : 0 < 2*(2*N+1))
      (Int.gcd_one_left _) (even_two_mul _) N

theorem moving_iterated_slope {κ : ℝ} (hk : 0 < κ) :
    IteratedLimit (fun N Ω => meanDensity κ (movingAngle N) N Ω / (movingAngle N : ℂ))
      atTop atTop (2 * (κ : ℂ) * Complex.I) :=
  ⟨_, Eventually.of_forall fun N => volume_slope hk (movingAngle N) N, (moving_window_slopes κ).1⟩

theorem slope_no_joint_limit {κ : ℝ} (hk : 0 < κ) (L : ℂ) :
    ¬ Tendsto (fun p : ℕ × ℝ => windowSlope κ p.2 p.1) (atTop ×ˢ 𝓝[≠] 0) (𝓝 L) := by
  intro hl
  have h₁ := tendsto_nhds_unique (hl.comp (tendsto_id.prodMk moving_angles.1))
    (moving_window_slopes κ).1
  have h₂ : L = 0 := tendsto_nhds_unique (hl.comp (tendsto_id.prodMk moving_angles.2))
    (by simpa only [Function.comp_def, id_eq, (moving_window_slopes κ).2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hk.ne'))
    Complex.I_ne_zero) (h₁.symm.trans h₂)

def full_response_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_118.full_response"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2224
    lineEnd := 2228
    latexLabel := some "eq:Deltan_chi"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def finite_response_uniform_provenance : ProvenanceRecord :=
  { full_response_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_118.finite_response_uniform" }

def finite_moving_slope_provenance : ProvenanceRecord :=
  { full_response_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_118.finite_moving_slope" }

def cutoff_response_provenance : ProvenanceRecord :=
  { full_response_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_118.cutoff_response" }

def volume_response_provenance : ProvenanceRecord :=
  { full_response_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_118.volume_response" }

def slope_no_joint_limit_provenance : ProvenanceRecord :=
  { full_response_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_118.slope_no_joint_limit" }

end LeanHEP.Topics.StrongCP.Extensions.T001_118
