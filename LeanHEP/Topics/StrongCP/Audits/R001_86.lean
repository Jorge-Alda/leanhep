/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_86

/-!
# Denominator scales for slowly growing rotor cutoffs

Write Z for the partition sum. In the slow-cutoff regime, the product in
`LinearCut.slow_product` contains (√β Z / N)². For a fixed interval of
positive length containing the contact point, `LinearCut.slow_local_product`
contains (β Z / N)². Hence the transition magnitudes of Z are N/√β and N / β,
respectively. The module overview of T001-86 gives their reciprocals.

We fix unit mass, zero shift and β = N⁴. At the inverse golden ratio the
Fibonacci cutoffs give a positive limit for NZ. At twist 1 / 3 and N = 3k + 1
the signed endpoint correction gives a positive limit for N³Z. In both
cases the sum is real by the symmetry of the cutoff. The normalized first
and second moments give a finite variance limit of 20 / π² on the Fibonacci
subsequence.

Source: Ai:2024cnp#DEF-02, #DEF-03, #CLAIM-03, as extended in T001-86.
Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.AuditR00186
open Filter Topology LinearCut RotorJointNonInteger

/-- The uniform endpoint error at volume N⁴ remains negligible after multiplication
by any natural power of N strictly below four. -/
lemma quartic_endpoint_error {t : ℝ} (ht : Real.sin (Real.pi * t) ≠ 0)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {p : ℕ} (hp : p < 4) :
    Tendsto (fun j => (N j : ℝ) ^ p * ((part 1 t (N j) ((N j : ℝ) ^ 4)).re -
      approx 1 t (N j) ((N j : ℝ) ^ 4))) atTop (𝓝 0) := by
  let C := errorBound (Real.pi * t) (2 * Real.pi ^ 2 * 1) 1
  have hn : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlim : Tendsto (fun j => C / (N j : ℝ) ^ (4 - p)) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (by omega : 4 - p ≠ 0)).comp hn).const_div_atTop C
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hN.eventually_ge_atTop 2] with j hj
  have h1 : 1 ≤ (N j : ℝ) := by exact_mod_cast (show 1 ≤ N j by omega)
  have hnpos : 0 < (N j : ℝ) := by linarith
  have hk : (N j : ℝ) ≤ 1 * Real.sqrt ((N j : ℝ) ^ 4) := by
    rw [show (N j : ℝ) ^ 4 = ((N j : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    nlinarith
  have H := uniform (m := 1) (by norm_num) ht hj (one_le_pow₀ h1) hk
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hnpos.le _)]
  refine (mul_le_mul_of_nonneg_left H (pow_nonneg hnpos.le p)).trans_eq ?_
  change (N j : ℝ) ^ p * (C / (N j : ℝ) ^ 4) = C / (N j : ℝ) ^ (4 - p)
  conv_lhs => rw [show 4 = p + (4 - p) by omega, pow_add]
  field_simp

/-- The unscaled sine vanishes along the same cutoffs for which N times
the sine has a nonzero limit. -/
lemma golden_phase_sine :
    Tendsto (fun j => Real.sin (phase gold (fibCut j))) atTop (𝓝 0) := by
  have hn : Tendsto (fun j => (fibCut j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp fib_grows
  have H := fib_phase.1.mul (tendsto_inv_atTop_zero.comp hn)
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with j hj
  change 0 < (fibCut j : ℝ) at hj
  change (fibCut j : ℝ) * _ * (fibCut j : ℝ)⁻¹ = _
  field_simp [hj.ne']

/-- On the Fibonacci cutoffs, the signed sum has order 1/N at volume N⁴. -/
theorem golden_global_scale :
    Tendsto (fun j => (fibCut j : ℝ) *
      (part 1 gold (fibCut j) ((fibCut j : ℝ) ^ 4)).re) atTop
      (𝓝 (Real.pi / (2 * Real.sqrt 5) / Real.sin angle)) := by
  let n := fun j => (fibCut j : ℝ)
  let α := 2 * Real.pi ^ 2
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp fib_grows
  have hi : Tendsto (fun j => (n j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have hq : Tendsto (fun j => α * (n j)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (hi.pow 2).const_mul α
  have hc := (fib_phase.2.mul_const (Real.cos angle)).add (golden_phase_sine.mul_const (Real.sin angle))
  have happ : Tendsto (fun j => n j * approx 1 gold (fibCut j) ((n j) ^ 4)) atTop
      (𝓝 (Real.pi / (2 * Real.sqrt 5) / Real.sin angle)) := by
    have H := (Real.continuous_exp.continuousAt.tendsto.comp hq.neg).mul
      ((fib_phase.1.div_const (Real.sin angle)).sub ((hq.mul hc).div_const (Real.sin angle ^ 2)))
    simp only [neg_zero, Real.exp_zero, zero_mul, zero_div, sub_zero, one_mul] at H
    refine H.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with j hj
    simp only [Function.comp_apply, ← Real.cos_sub]
    rw [show phase gold (fibCut j) - angle = 2 * angle * n j by unfold phase angle n; ring]
    change Real.exp (-(α * (n j)⁻¹ ^ 2)) *
      (n j * Real.sin (angle * (2 * n j + 1)) / _ - _) =
        n j * lead angle (α * 1 / (n j) ^ 4) (n j)
    unfold lead g0
    rw [show -(α * 1 / (n j) ^ 4) * n j ^ 2 = -(α * (n j)⁻¹ ^ 2) by field_simp]
    field_simp
  have herror := quartic_endpoint_error angle_signs.1.ne' fib_grows (p := 1) (by decide)
  simpa only [n, pow_one, zero_add, mul_sub, sub_add_cancel] using herror.add happ

/-- At twist 1/3 and cutoffs 3k+1 the Dirichlet term vanishes exactly.
The signed correction survives multiplication by β / N when β = N⁴. -/
theorem rational_endpoint_limit :
    Tendsto (fun k : ℕ =>
      let N := 3 * k + 1
      (N : ℝ) ^ 3 * (part 1 (1 / 3) N ((N : ℝ) ^ 4)).re)
      atTop (𝓝 (4 * Real.pi ^ 2 / 3)) := by
  let N (k : ℕ) := 3 * k + 1
  let n (k : ℕ) := (N k : ℝ)
  let x := Real.pi * (1 / 3)
  let α := 2 * Real.pi ^ 2 * 1
  have hn (k : ℕ) : 1 ≤ n k := by
    change (1 : ℝ) ≤ ((3 * k + 1 : ℕ) : ℝ)
    exact_mod_cast (by omega : 1 ≤ 3 * k + 1)
  have hn0 (k : ℕ) : n k ≠ 0 := by linarith [hn k]
  have hN : Tendsto N atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop b).mono fun k hk => show b ≤ 3 * k + 1 by omega
  have hi : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hi' : Tendsto (fun k => (n k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hi
  have hx : x = Real.pi / 3 := by dsimp [x]; ring
  have hs : Real.sin x ≠ 0 := by rw [hx, Real.sin_pi_div_three]; positivity
  have hs2 : Real.sin x ^ 2 = 3 / 4 := hx ▸ Real.sq_sin_pi_div_three
  have hlead (k : ℕ) : n k ^ 3 * approx 1 (1 / 3) (N k) (n k ^ 4) =
      Real.exp (-α * (n k)⁻¹ ^ 2) * (4 * Real.pi ^ 2 / 3) := by
    have hsin : Real.sin (x * (2 * n k + 1)) = 0 := by
      rw [show x * (2 * n k + 1) = Real.pi + k * (2 * Real.pi) by dsimp [x, n, N]; push_cast; ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi]
    have hcos : Real.cos (2 * x * n k) = -(1 / 2) := by
      rw [show 2 * x * n k = (Real.pi-Real.pi / 3) + k * (2 * Real.pi) by dsimp [x, n, N]; push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub, Real.cos_pi_div_three]
    change n k ^ 3 * (Real.exp (-(α / n k ^ 4) * n k ^ 2) *
      (Real.sin (x * (2 * n k + 1)) / Real.sin x - (α / n k ^ 4) * n k * Real.cos (2 * x * n k) / Real.sin x ^ 2)) = _
    rw [hsin, hcos, hs2, zero_div, zero_sub, show -(α / n k ^ 4) * n k ^ 2 = -α * (n k)⁻¹ ^ 2 by
      field_simp [hn0]]
    dsimp [α]
    field_simp [hn0]
  have hmain : Tendsto (fun k => n k ^ 3 * approx 1 (1 / 3) (N k) (n k ^ 4))
      atTop (𝓝 (4 * Real.pi ^ 2 / 3)) := by
    simp_rw [hlead]
    simpa [Function.comp_def] using (((Real.continuous_exp.tendsto _).comp
      ((hi'.pow 2).const_mul (-α))).mul_const (4 * Real.pi ^ 2 / 3))
  have herr := quartic_endpoint_error hs hN (p := 3) (by decide)
  simpa only [n, N, zero_add, mul_sub, sub_add_cancel] using herr.add hmain

open RotorJointScaling RotorPoisson LocalGlobal LocalGlobalLimits
open PhaseFactorizedSectorModel OddRootOfUnityClassification
noncomputable section

private abbrev goldenCutReal (j : ℕ) : ℝ := fibCut j
private abbrev goldenVolume (j : ℕ) : ℝ := goldenCutReal j ^ 4
private abbrev goldenPartition (j : ℕ) : ℂ := part 1 gold (fibCut j) (goldenVolume j)
private abbrev goldenAmplitude : ℝ := Real.pi / (2 * Real.sqrt 5) / Real.sin angle

lemma tendsto_of_moment_error {f g : ℕ → ℂ} {e : ℕ → ℝ} {a : ℂ}
    (hg : Tendsto g atTop (𝓝 a)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, ‖f j - g j‖ ≤ e j) : Tendsto f atTop (𝓝 a) := by
  have H : Tendsto (fun j => f j - g j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h he)
  simpa using H.add hg

/-- The first moment divided by N retains a nonzero imaginary part, while the
second moment divided by N² vanishes. -/
lemma golden_quartic_moments :
    Tendsto (fun j => M 1 0 gold (goldenVolume j) (fibCut j) 1 / (goldenCutReal j : ℂ)) atTop
      (𝓝 (Complex.I * ((1 / Real.sin angle : ℝ) : ℂ))) ∧
    Tendsto (fun j => M 1 0 gold (goldenVolume j) (fibCut j) 2 / (goldenCutReal j : ℂ) ^ 2) atTop (𝓝 0) := by
  let q := fun j => 2 * Real.pi ^ 2 * 1 / goldenVolume j * (goldenCutReal j) ^ 2
  have hn : Tendsto goldenCutReal atTop atTop := tendsto_natCast_atTop_atTop.comp fib_grows
  have hy : Tendsto (fun j => (goldenCutReal j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have hp := hn.eventually (eventually_gt_atTop 0)
  have hq : Tendsto q atTop (𝓝 0) := by
    have H := (hy.pow 2).const_mul (2 * Real.pi ^ 2)
    norm_num at H
    refine H.congr' ?_
    filter_upwards [hp] with j hj
    dsimp only [q, goldenVolume, Pi.mul_apply]
    field_simp
  have hE : Tendsto (fun j => Real.exp (-q j)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp hq.neg
  have hD : Tendsto (fun j => dirichletK gold (fibCut j : ℤ)) atTop (𝓝 0) := by
    simpa [dirichletK, phase, angle] using golden_phase_sine.div_const (Real.sin angle)
  have hB : Tendsto (fun j => 2 * sinKernelB gold (fibCut j : ℤ)) atTop
      (𝓝 (1 / Real.sin angle)) := by
    have H := (fib_phase.2.neg.div_const (2 * Real.sin angle)).const_mul 2
    simpa [sinKernelB, phase, angle, mul_div_assoc', mul_comm, mul_left_comm, mul_assoc]
      using H
  have he1 : Tendsto (fun j => e1 angle (q j) (goldenCutReal j)⁻¹) atTop (𝓝 0) := by
    have H : Continuous (fun p : ℝ × ℝ => e1 angle p.1 p.2) := by unfold e1; fun_prop
    simpa [Function.comp_def, e1] using (H.tendsto _).comp (hq.prodMk_nhds hy)
  have he2 : Tendsto (fun j => e2 angle (q j) (goldenCutReal j)⁻¹) atTop (𝓝 0) := by
    have H : Continuous (fun p : ℝ × ℝ => e2 angle p.1 p.2) := by unfold e2; fun_prop
    simpa [Function.comp_def, e2] using (H.tendsto _).comp (hq.prodMk_nhds hy)
  have h1 := (((Complex.continuous_ofReal.tendsto _).comp (hB.mul hE)).const_mul Complex.I)
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp (hD.mul hE))
  rw [mul_one] at h1
  rw [zero_mul, Complex.ofReal_zero] at h2
  have hpos := fib_grows.eventually (eventually_gt_atTop 0)
  have bounds := hpos.mono fun j hj => cut_errors (m := 1) (β := goldenVolume j)
    (by norm_num) (by exact pow_pos (by exact_mod_cast hj : 0 < goldenCutReal j) 4)
      angle_signs.1.ne' (fibCut j) hj
  exact ⟨tendsto_of_moment_error h1 he1 (bounds.mono fun _ h => h.1),
    tendsto_of_moment_error h2 he2 (bounds.mono fun _ h => h.2)⟩

/-- Along the quartic volume subsequence the global variance has a finite positive limit. -/
theorem golden_global_variance :
    Tendsto (fun j => cutoffVar (sectorWindow (fibCut j)) 1 0 gold ((fibCut j : ℝ) ^ 4))
      atTop (𝓝 (20 / (Real.pi : ℂ) ^ 2)) := by
  have hp : 0 < goldenAmplitude := div_pos (div_pos Real.pi_pos (by positivity)) angle_signs.1
  have hk : (goldenAmplitude : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hNZ : Tendsto (fun j => (goldenCutReal j : ℂ) * goldenPartition j) atTop (𝓝 (goldenAmplitude : ℂ)) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp golden_global_scale).congr fun j => ?_
    simp only [Function.comp_apply, Complex.ofReal_mul, goldenPartition, part, cutoffMoment_s0_0_eq,
      Complex.ofReal_re]
  have hC : Tendsto (fun j => (goldenCutReal j : ℂ)⁻¹) atTop (𝓝 0) := by
    have H : Tendsto (fun j => (goldenCutReal j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp fib_grows)
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp H
  obtain ⟨hU, hV⟩ := golden_quartic_moments
  have H := ((hV.mul hC).div hNZ hk).sub ((hU.div hNZ hk).pow 2)
  have hsin : (Real.sin angle : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr angle_signs.1.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  convert H.congr' (f₂ := fun j => cutoffVar (sectorWindow (fibCut j)) 1 0 gold (goldenVolume j)) ?_ using 2
  · simp only [zero_mul, zero_div, zero_sub, goldenAmplitude, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one, div_div_eq_mul_div, mul_pow, div_pow, Complex.I_sq]
    field_simp
    ring_nf
    rw [h5]
    norm_num
  filter_upwards [hNZ.eventually_ne hk] with j hj
  obtain ⟨hn, hz'⟩ := mul_ne_zero_iff.mp hj
  change (goldenCutReal j : ℂ) ≠ 0 at hn
  change goldenPartition j ≠ 0 at hz'
  dsimp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
  unfold M cutoffVar normVar goldenPartition part goldenVolume
  unfold goldenPartition part goldenVolume at hz'
  push_cast
  push_cast at hn hz'
  field_simp

end
end LeanHEP.Topics.StrongCP.AuditR00186
