import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_117
import LeanHEP.Topics.StrongCP.Extensions.T001_102
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Both mass derivatives in the strict sector window

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L1858–1862,
L1872–1898 and L1908–1912. We vary one nonzero complex mass z at fixed θ,
with β real and differentiable at |z|². The finite window is |n| < N.
At N = 0 both sums are empty, so no physical quotient is defined.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
-/

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open scoped ComplexConjugate

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_115

def barWirtinger (f : ℂ → ℂ) (z : ℂ) :=
  (deriv (fun t : ℝ => f (z + ↑t * 1)) 0 +
    Complex.I * deriv (fun t : ℝ => f (z + ↑t * Complex.I)) 0) / 2

lemma real_deriv {f : ℝ → ℂ} (h : ∀ t, conj (f t) = f t) :
    conj (deriv f 0) = deriv f 0 := by
  have he : (fun t => star (f t)) = f := funext h
  change star (deriv f 0) = _
  rw [← deriv.star, he]

lemma real_bar {f : ℂ → ℂ} (h : ∀ w, conj (f w) = f w) (z : ℂ) :
    barWirtinger f z = conj (wirtinger f z) := by
  have hd (v : ℂ) := real_deriv (f := fun t => f (z + ↑t * v)) (fun t => h _)
  rw [barWirtinger, wirtinger, map_div₀, map_sub, map_mul, hd, hd, Complex.conj_I]
  simp [map_ofNat]

/-- At fixed mass and microscopic angle complex conjugation reverses the
effective phase. Reindexing n ↦ −n then restores the same sum. -/
lemma phase_star (θ : ℝ) (z : ℂ) : conj (phase θ z) = (phase θ z)⁻¹ := by
  by_cases hz : z = 0
  · simp [hz, phase]
  rw [phase_eq θ hz, phaseExp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, neg_mul, Complex.exp_neg]

lemma partition_star (β : ℝ → ℝ) (θ : ℝ) (N : ℕ) (Ω : ℝ) (z : ℂ) :
    conj (partition β θ N Ω z) = partition β θ N Ω z := by
  rw [partition, map_sum]
  have hw (n : ℤ) (hn : n ∈ strictWindow N) : -n ∈ strictWindow N := by
    simpa [mem_strictWindow] using hn
  refine Finset.sum_bij' (fun n _ => -n) (fun n _ => -n) hw hw
    (fun n _ => neg_neg n) (fun n _ => neg_neg n) fun n _ => ?_
  rw [map_mul, map_zpow₀, phase_star, Complex.conj_ofReal, inv_zpow, zpow_neg,
    SmallVolumeConverse.besselI_neg]

def leftInsertion (β : ℝ → ℝ) (θ : ℝ) (z : ℂ) (N : ℕ) (Ω : ℝ) :=
  -barWirtinger (partition β θ N Ω) z / ((Ω:ℂ) * partition β θ N Ω z)

theorem left_eq (β : ℝ → ℝ) (θ : ℝ) (z : ℂ) (N : ℕ) (Ω : ℝ) :
    leftInsertion β θ z N Ω = conj (rightInsertion β θ z N Ω) := by
  rw [leftInsertion, real_bar (partition_star β θ N Ω), rightInsertion, map_div₀,
    map_neg, map_mul, Complex.conj_ofReal, partition_star]

section Left
variable {β : ℝ → ℝ} {z : ℂ} {b' : ℝ}

lemma conjugate_limit {N : ℕ} {θ : ℝ} {L : ℂ}
    (h : Tendsto (rightInsertion β θ z N) atTop (𝓝 L)) :
    Tendsto (leftInsertion β θ z N) atTop (𝓝 (conj L)) :=
  ((Complex.continuous_conj.tendsto L).comp h).congr fun Ω => (left_eq β θ z N Ω).symm

lemma conjugate_iterated {f : ℕ → ℝ → ℂ} {L : ℂ}
    (h : IteratedLimit f atTop atTop L) :
    IteratedLimit (fun N Ω => conj (f N Ω)) atTop atTop (conj L) := by
  obtain ⟨g, hg, hl⟩ := h
  exact ⟨fun N => conj (g N), hg.mono (fun N hN =>
    (Complex.continuous_conj.tendsto _).comp hN), (Complex.continuous_conj.tendsto _).comp hl⟩

theorem left_iff (θ : ℝ) (L : ℂ) :
    IteratedLimit (leftInsertion β θ z) atTop atTop L ↔
    IteratedLimit (rightInsertion β θ z) atTop atTop (conj L) := by
  constructor <;> intro h
  · simpa only [left_eq, starRingEnd_self_apply] using conjugate_iterated h
  · simp only [show leftInsertion β θ z = fun N Ω => conj (rightInsertion β θ z N Ω) from
      funext fun N => funext (left_eq β θ z N)]
    simpa only [starRingEnd_self_apply] using conjugate_iterated h

theorem left_regular (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) {N : ℕ} (hN : 0 < N)
    (hs : strictSum (θ + z.arg) N ≠ 0) :
    Tendsto (leftInsertion β θ z N) atTop (𝓝 (-2 * z * ↑b')) := by
  simpa [map_ofNat] using conjugate_limit (regular_limit θ hz hb hp hN hs)

theorem left_exceptional (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) {N : ℕ} (hN : 0 < N)
    (hs : strictSum (θ + z.arg) N = 0) :
    Tendsto (leftInsertion β θ z N) atTop
      (𝓝 (-2 * z * ↑b' + 2 * Complex.I * (↑(β (Complex.normSq z)) / conj z) *
        (Real.tan ((θ + z.arg) / 2) : ℂ))) := by
  simpa only [map_sub, map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, starRingEnd_self_apply, mul_neg, neg_mul, sub_neg_eq_add] using conjugate_limit (exceptional_limit θ hz hb hp hN hs)

end Left

/-! ### Reversing the scale by a half turn -/

section NegativeScale

lemma phase_shift_pi (θ : ℝ) (z : ℂ) : phase (θ + Real.pi) z = phase θ z * (-1) := by
  unfold phase phaseExp
  rw [Complex.ofReal_add, mul_add, mul_comm Complex.I (Real.pi : ℂ),
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- Bessel parity changes the scale function and phase together. This equality
holds before taking either of the two real derivatives. -/
theorem partition_shift_pi (β : ℝ → ℝ) (θ : ℝ) :
    partition β θ = partition (-β) (θ + Real.pi) := by
  funext N Ω z
  unfold partition
  refine Finset.sum_congr rfl fun n _ => ?_
  have hi : (besselI n (2 * β (Complex.normSq z) * Ω) : ℂ) =
      (-1 : ℂ) ^ n * (besselI n (2 * (-β) (Complex.normSq z) * Ω) : ℂ) := by
    rw [← T001_97.besselIC_ofReal, ← T001_97.besselIC_ofReal,
      ← T001_102.besselIC_neg_arg_zpow]
    simp [mul_neg, neg_mul]
  rw [phase_shift_pi, mul_zpow, hi, ← mul_assoc (phase θ z ^ n)]

theorem right_shift_pi (β : ℝ → ℝ) (θ : ℝ) (z : ℂ) :
    rightInsertion β θ z = rightInsertion (-β) (θ + Real.pi) z := by
  funext N Ω
  rw [rightInsertion, rightInsertion, partition_shift_pi β θ]

variable {β : ℝ → ℝ} {z : ℂ} {b' : ℝ}

theorem negative_denominator (θ : ℝ) (hz : z ≠ 0) (hn : β (Complex.normSq z) < 0)
    {N : ℕ} (hN : 0 < N) : ∀ᶠ Ω : ℝ in atTop, (Ω : ℂ) * partition β θ N Ω z ≠ 0 := by
  rw [partition_shift_pi β θ]
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    partition_eventually_ne_zero (β := -β) (θ + Real.pi) hz (neg_pos.mpr hn) hN] with Ω hΩ h
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hΩ.ne') h

theorem right_negative_regular (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hn : β (Complex.normSq z) < 0) {N : ℕ} (hN : 0 < N)
    (hs : strictSum (θ + Real.pi + z.arg) N ≠ 0) :
    Tendsto (rightInsertion β θ z N) atTop (𝓝 (2 * conj z * (b' : ℂ))) := by
  rw [right_shift_pi β θ z]
  simpa only [Complex.ofReal_neg, neg_mul, mul_neg, neg_neg] using
    regular_limit (θ + Real.pi) hz hb.neg (neg_pos.mpr hn) hN hs

theorem right_negative_exceptional (θ : ℝ) (hz : z ≠ 0)
    (hb : HasDerivAt β b' (Complex.normSq z)) (hn : β (Complex.normSq z) < 0)
    {N : ℕ} (hN : 0 < N) (hs : strictSum (θ + Real.pi + z.arg) N = 0) :
    Tendsto (rightInsertion β θ z N) atTop
      (𝓝 (2 * conj z * (b' : ℂ) - 2 * Complex.I * ((-β (Complex.normSq z) : ℝ) / z) *
        (Real.tan ((θ + Real.pi + z.arg) / 2) : ℂ))) := by
  rw [right_shift_pi β θ z]
  simpa only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg] using
    exceptional_limit (θ + Real.pi) hz hb.neg (neg_pos.mpr hn) hN hs

theorem right_negative_limit_iff (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hn : β (Complex.normSq z) < 0) (L : ℂ) :
    IteratedLimit (rightInsertion β θ z) atTop atTop L ↔
      (∀ N : ℕ, 0 < N → strictSum (θ + Real.pi + z.arg) N ≠ 0) ∧
        L = 2 * conj z * (b' : ℂ) := by
  rw [right_shift_pi β θ z]
  simpa only [Complex.ofReal_neg, neg_mul, mul_neg, neg_neg] using
    rightInsertion_limit_iff (θ + Real.pi) hz hb.neg (neg_pos.mpr hn) L

end NegativeScale

/-! ### Zero scale -/

section ZeroScale

variable {β : ℝ → ℝ} {z : ℂ} {b' : ℝ}

theorem partition_zero_scale (θ : ℝ) (h0 : β (Complex.normSq z) = 0)
    {N : ℕ} (hN : 0 < N) (Ω : ℝ) : partition β θ N Ω z = 1 := by
  have hm : (0 : ℤ) ∈ strictWindow N := (mem_strictWindow _ _).mpr (by simp [hN])
  simp only [partition, h0, mul_zero, zero_mul, GenFun.besselI_at_zero]
  rw [Finset.sum_eq_single_of_mem 0 hm]
  · simp
  · intro j _ hj
    simp [hj]

/-- At scale zero the singleton window has no first-order contribution. -/
theorem right_zero_singleton (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (h0 : β (Complex.normSq z) = 0) (Ω : ℝ) :
    rightInsertion β θ z 1 Ω = 0 := by
  have hw : strictWindow 1 = {0} := by
    ext j
    rw [mem_strictWindow, abs_lt, Finset.mem_singleton]
    omega
  rw [rightInsertion, partition_wirtinger hz hb]
  norm_num [hw, h0, avg, GenFun.besselI_at_zero]

/-- Only indices ±1 survive differentiation at zero scale. -/
theorem zero_scale_derivative (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (h0 : β (Complex.normSq z) = 0) {N : ℕ} (hN : 2 ≤ N) (Ω : ℝ) :
    wirtinger (partition β θ N Ω) z =
      2 * conj z * (b' : ℂ) * (Real.cos (θ + z.arg) : ℂ) * (Ω : ℂ) := by
  rw [partition_wirtinger hz hb]
  simp only [h0, mul_zero, zero_mul, phase_eq θ hz]
  have hs : ({1, -1} : Finset ℤ) ⊆ strictWindow N := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [mem_strictWindow, abs_lt]
    omega
  rw [← Finset.sum_subset hs]
  · have hp : phaseExp (θ + z.arg) + (phaseExp (θ + z.arg))⁻¹ =
        2 * (Real.cos (θ + z.arg) : ℂ) := by
      simpa using (T001_103.phase_values 1 (θ + z.arg)).1
    norm_num [avg, GenFun.besselI_at_zero]
    norm_num at hp
    linear_combination (b' : ℂ) * (Ω : ℂ) * conj z * hp
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    have hm : j - 1 ≠ 0 := by omega
    have hp : j + 1 ≠ 0 := by omega
    by_cases hz' : j = 0 <;> simp [avg, GenFun.besselI_at_zero, hm, hp, hz']

theorem right_zero_scale (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (h0 : β (Complex.normSq z) = 0) {N : ℕ} (hN : 2 ≤ N) {Ω : ℝ} (hΩ : 0 < Ω) :
    rightInsertion β θ z N Ω =
      -2 * conj z * (b' : ℂ) * (Real.cos (θ + z.arg) : ℂ) := by
  rw [rightInsertion, zero_scale_derivative θ hz hb h0 hN,
    partition_zero_scale θ h0 (by omega : 0 < N) Ω, mul_one, div_eq_iff (Complex.ofReal_ne_zero.mpr hΩ.ne')]
  ring

theorem right_zero_limit_iff (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (h0 : β (Complex.normSq z) = 0) (L : ℂ) :
    IteratedLimit (rightInsertion β θ z) atTop atTop L ↔
      L = -2 * conj z * (b' : ℂ) * (Real.cos (θ + z.arg) : ℂ) := by
  have hl (N : ℕ) (hN : 2 ≤ N) : Tendsto (rightInsertion β θ z N) atTop
      (𝓝 (-2 * conj z * (b' : ℂ) * (Real.cos (θ + z.arg) : ℂ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
    exact (right_zero_scale θ hz hb h0 hN hΩ).symm
  constructor
  · intro h
    exact subsequence_value h 1 0 fun k => hl _ (by omega)
  · rintro rfl
    exact ⟨fun _ => _, (eventually_ge_atTop (2 : ℕ)).mono hl, tendsto_const_nhds⟩

end ZeroScale

/-! ### Summing all integer sectors before differentiating -/

def fullZ (β : ℝ → ℝ) (θ Ω : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((phase θ z + (phase θ z)⁻¹) * (β (Complex.normSq z) : ℂ) * (Ω : ℂ))

def fullRight (β : ℝ → ℝ) (θ : ℝ) (z : ℂ) (Ω : ℝ) : ℂ :=
  -wirtinger (fullZ β θ Ω) z / ((Ω:ℂ) * fullZ β θ Ω z)

def value (z : ℂ) (b b' φ : ℝ) : ℂ :=
  -2 * conj z * (b':ℂ) * (Real.cos φ : ℂ) - Complex.I * ((b:ℂ) / z) * (Real.sin φ : ℂ)

theorem fullZ_ne_zero (β : ℝ → ℝ) (θ Ω : ℝ) (z : ℂ) : fullZ β θ Ω z ≠ 0 :=
  Complex.exp_ne_zero _

lemma phase_pair (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    phase θ z + (phase θ z)⁻¹ = 2 * (Real.cos (θ + z.arg) : ℂ) ∧
    phase θ z - (phase θ z)⁻¹ = 2 * (Real.sin (θ + z.arg) : ℂ) * Complex.I := by
  rw [phase_eq θ hz]
  simpa only [Complex.ofReal_one, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    T001_103.phase_values 1 (θ + z.arg)

theorem fullZ_real (β : ℝ → ℝ) (θ Ω : ℝ) {z : ℂ} (hz : z ≠ 0) :
    fullZ β θ Ω z = ↑(Real.exp (2 * β (Complex.normSq z) * Ω * Real.cos (θ + z.arg))) := by
  rw [fullZ, (phase_pair θ hz).1, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem fullZ_conj (β : ℝ → ℝ) (θ Ω : ℝ) (z : ℂ) :
    conj (fullZ β θ Ω z) = fullZ β θ Ω z := by
  by_cases hz : z = 0
  · simp [hz, fullZ, phase]
  rw [fullZ_real β θ Ω hz, Complex.conj_ofReal]

theorem fullZ_sum (β : ℝ → ℝ) (θ Ω : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun n : ℤ => phase θ z ^ n * ↑(besselI n (2 * β (Complex.normSq z) * Ω)))
      (fullZ β θ Ω z) := by
  rw [fullZ_real β θ Ω hz, phase_eq θ hz]
  exact BesselKernel.transform _ _

/-- Differentiate the closed form without differentiating the infinite series
term by term. The reciprocal phase is taken as the power −1. -/
theorem fullZ_line (θ Ω : ℝ) {z : ℂ} {β : ℝ → ℝ} {b' : ℝ}
    (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z)) (v : ℂ) :
    HasDerivAt (fun t => fullZ β θ Ω (line z v t))
      (fullZ β θ Ω z *
        (((phase θ z - (phase θ z)⁻¹) * AnalyticInsertion.slope z v * ↑(β (Complex.normSq z)) +
          (phase θ z + (phase θ z)⁻¹) * (↑b' * ↑(du z v))) * ↑Ω)) 0 := by
  have hw := (phase_line θ hz v).fun_add (phase_pow_line θ (-1) hz v)
  have hu := (comp_zero (normSq_line z v) hb (by simp)).ofReal_comp
  have he := ((hw.fun_mul hu).mul_const (Ω:ℂ)).cexp
  simp only [zpow_neg_one, Int.cast_neg, Int.cast_one, line_zero, Complex.ofReal_mul] at he
  rw [sub_mul, show (phase θ z)⁻¹ * AnalyticInsertion.slope z v =
      -((phase θ z)⁻¹ * -1 * AnalyticInsertion.slope z v) by ring, sub_neg_eq_add]
  exact he

theorem fullRight_eq (θ : ℝ) {z : ℂ} {β : ℝ → ℝ} {b' Ω : ℝ}
    (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z)) (hΩ : 0 < Ω) :
    fullRight β θ z Ω = value z (β (Complex.normSq z)) b' (θ + z.arg) := by
  change -((deriv (fun t => fullZ β θ Ω (line z 1 t)) 0 -
    Complex.I * deriv (fun t => fullZ β θ Ω (line z Complex.I t)) 0) / 2) /
      ((Ω:ℂ) * fullZ β θ Ω z) = _
  rw [(fullZ_line θ Ω hz hb 1).deriv, (fullZ_line θ Ω hz hb Complex.I).deriv,
    (phase_pair θ hz).1, (phase_pair θ hz).2]
  have hw := fullZ_ne_zero β θ Ω z
  have hv := Complex.ofReal_ne_zero.mpr hΩ.ne'
  rw [div_eq_iff (mul_ne_zero hv hw), value]
  linear_combination
    -(fullZ β θ Ω z * (Ω:ℂ) * Real.sin (θ + z.arg) * Complex.I * ↑(β (Complex.normSq z))) *
      (slope_identity hz) -
    (fullZ β θ Ω z * (Ω:ℂ) * Real.cos (θ + z.arg) * (b':ℂ)) * (du_identity z)

theorem fullRight_limit (θ : ℝ) {z : ℂ} {β : ℝ → ℝ} {b' : ℝ}
    (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z)) :
    Tendsto (fullRight β θ z) atTop (𝓝 (value z (β (Complex.normSq z)) b' (θ + z.arg))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
  exact (fullRight_eq θ hz hb hΩ).symm


theorem fullZ_limit (β : ℝ → ℝ) (θ Ω : ℝ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun N => partition β θ N Ω z) atTop (𝓝 (fullZ β θ Ω z)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp only [partition, strictWindow_succ]
  exact (fullZ_sum β θ Ω hz).comp ChargeCutoff.windows_tendsto

/-! ### Comparing the two orders -/

lemma value_eq_iff {z : ℂ} {b : ℝ} (hz : z ≠ 0) (hb : b ≠ 0) (b' φ u : ℝ) :
    value z b b' φ = -2 * conj z * ↑u ↔ b' * Real.cos φ = u ∧ Real.sin φ = 0 := by
  have he : z * (value z b b' φ - -2 * conj z * ↑u) =
      ((2 * Complex.normSq z * (u - b' * Real.cos φ) : ℝ) : ℂ) -
        ((b * Real.sin φ : ℝ) : ℂ) * Complex.I := by
    unfold value
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, ← Complex.mul_conj]
    field_simp
    ring
  have hp : 2 * Complex.normSq z ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.normSq_pos.mpr hz).ne'
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left hz, he, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    sub_zero, Complex.zero_re, Complex.sub_im, Complex.mul_I_im, zero_sub, Complex.zero_im,
    neg_eq_zero, mul_eq_zero_iff_left hp, mul_eq_zero_iff_left hb, sub_eq_zero]
  rw [eq_comm (a := u)]

lemma phase_real_test (φ : ℝ) :
    (phaseExp φ = 1 ↔ Real.cos φ = 1 ∧ Real.sin φ = 0) ∧
    (phaseExp φ = -1 ↔ Real.cos φ = -1 ∧ Real.sin φ = 0) := by
  rw [phaseExp, mul_comm, Complex.exp_ofReal_mul_I]
  simp [Complex.ext_iff, -Complex.ofReal_cos, -Complex.ofReal_sin]

lemma cos_sign {φ : ℝ} (h : Real.sin φ = 0) :
    Real.cos φ = 1 ∨ Real.cos φ = -1 := by
  apply sq_eq_one_iff.mp
  simpa [h] using Real.sin_sq_add_cos_sq φ

theorem value_pos_iff {z : ℂ} {b : ℝ} (hz : z ≠ 0) (hp : 0 < b) (b' φ : ℝ) :
    value z b b' φ = -2 * conj z * ↑b' ↔
      phaseExp φ = 1 ∨ (phaseExp φ = -1 ∧ b' = 0) := by
  rw [value_eq_iff hz hp.ne', (phase_real_test φ).1, (phase_real_test φ).2]
  by_cases hs : Real.sin φ = 0
  · rcases cos_sign hs with hc | hc
    · simp [hs, hc]
    · simp only [hs, hc, mul_neg_one]
      constructor
      · rintro ⟨h, _⟩
        exact Or.inr ⟨⟨by trivial, by trivial⟩, by linarith⟩
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · linarith
        · simp [h]
  · simp [hs]

theorem value_neg_iff {z : ℂ} {b : ℝ} (hz : z ≠ 0) (hn : b < 0) (b' φ : ℝ) :
    value z b b' φ = -2 * conj z * ↑(-b') ↔
      phaseExp φ = -1 ∨ (phaseExp φ = 1 ∧ b' = 0) := by
  rw [value_eq_iff hz hn.ne, (phase_real_test φ).1, (phase_real_test φ).2]
  by_cases hs : Real.sin φ = 0
  · rcases cos_sign hs with hc | hc
    · simp only [hs, hc, mul_one]
      constructor
      · rintro ⟨h, _⟩
        exact Or.inr ⟨⟨by trivial, by trivial⟩, by linarith⟩
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · linarith
        · simp [h]
    · simp [hs, hc]
  · simp [hs]



def fullLeft (β : ℝ → ℝ) (θ : ℝ) (z : ℂ) (Ω : ℝ) :=
  -barWirtinger (fullZ β θ Ω) z / ((Ω:ℂ) * fullZ β θ Ω z)

section Agreement
variable {β : ℝ → ℝ} {z : ℂ} {b' : ℝ}

theorem fullLeft_eq (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    {Ω : ℝ} (hv : 0 < Ω) :
    fullLeft β θ z Ω = conj (value z (β (Complex.normSq z)) b' (θ+z.arg)) := by
  rw [← fullRight_eq θ hz hb hv, fullLeft, real_bar (fullZ_conj β θ Ω), fullRight,
    map_div₀, map_neg, map_mul, Complex.conj_ofReal, fullZ_conj]

theorem fullLeft_limit (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z)) :
    Tendsto (fullLeft β θ z) atTop (𝓝 (conj (value z (β (Complex.normSq z)) b' (θ+z.arg)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hv
  exact (fullLeft_eq θ hz hb hv).symm

lemma real_windows {φ : ℝ} (h : phaseExp φ = 1 ∨ phaseExp φ = -1) (N : ℕ) (hn : 0 < N) :
    strictSum φ N ≠ 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [strictSum_succ, ne_eq, phaseWindowSum_eq_zero_iff]
  rcases h with hp | hp
  · simp [hp]
  · norm_num [hp, pow_add, pow_mul]

/-- Agreement means that the volume-first limit exists and equals the value
found by differentiating the summed partition function. -/
def agrees (β : ℝ → ℝ) (θ : ℝ) (z : ℂ) (b' : ℝ) :=
  IteratedLimit (rightInsertion β θ z) atTop atTop (value z (β (Complex.normSq z)) b' (θ+z.arg))

theorem agrees_left (θ : ℝ) :
    IteratedLimit (leftInsertion β θ z) atTop atTop
      (conj (value z (β (Complex.normSq z)) b' (θ+z.arg))) ↔ agrees β θ z b' := by
  rw [left_iff, starRingEnd_self_apply]
  rfl

theorem agrees_positive (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) :
    agrees β θ z b' ↔ phase θ z = 1 ∨ (phase θ z = -1 ∧ b' = 0) := by
  rw [agrees, rightInsertion_limit_iff θ hz hb hp, value_pos_iff hz hp, phase_eq θ hz]
  exact ⟨And.right, fun h => ⟨real_windows (h.imp_right And.left), h⟩⟩

theorem agrees_negative (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hn : β (Complex.normSq z) < 0) :
    agrees β θ z b' ↔ phase θ z = -1 ∨ (phase θ z = 1 ∧ b' = 0) := by
  have he : (2 * conj z * (b':ℂ)) = -2 * conj z * ↑(-b') := by push_cast; ring
  rw [agrees, right_negative_limit_iff θ hz hb hn, he, value_neg_iff hz hn, phase_eq θ hz]
  refine ⟨And.right, fun h => ⟨real_windows ?_, h⟩⟩
  rw [← phase_eq _ hz, phase_shift_pi, phase_eq θ hz]
  rcases h with h | ⟨h, _⟩ <;> simp [h]

theorem agrees_zero (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (h0 : β (Complex.normSq z) = 0) : agrees β θ z b' := by
  rw [agrees, right_zero_limit_iff θ hz hb h0]
  simp [value, h0]

end Agreement

def left_eq_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.left_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1872
    lineEnd := 1898
    latexLabel := some "eq:nuI"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def fullZ_sum_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.fullZ_sum"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1858
    lineEnd := 1862
    latexLabel := some "eq:Znumm0"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def left_exceptional_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.left_exceptional"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def right_negative_limit_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.right_negative_limit_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def right_zero_limit_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.right_zero_limit_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def fullRight_eq_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.fullRight_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def fullLeft_eq_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.fullLeft_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def agrees_positive_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.agrees_positive"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def agrees_negative_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.agrees_negative"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def agrees_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_115.agrees_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_115
