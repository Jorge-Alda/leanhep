/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_148
import LeanHEP.Topics.StrongCP.Extensions.T001_138

/-!
# Fluctuations and density limits of the factorized two-count weight

We take the factorial weights in Ai:2020ptm, CPlimits.tex L1385–1393
(EQ-06), as input and study normalized insertions related to L2176–2187
(EQ-19). At fixed charge the two counts differ by a constant. Summing over
all charges at finite volume instead gives two independent factorial series.
The distinction affects the centered moments already at finite volume.

Signed by @arossia94 | gpt-6.2-astra | ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_155

noncomputable section

open T001_148
open T001_102 (hasSum_exp_series hasSum_exp_moment hasSum_prod_mul)

/-! ## Fluctuations with all charge sectors included -/

/-- The insertion with coefficients `r,s` on the two occupation numbers. -/
def linearCount (r s : ℂ) (p : ℕ × ℕ) : ℂ := r * p.1 + s * p.2

def linearMean (u v r s : ℂ) : ℂ := expectation u v (linearCount r s)

/-- Both centered insertions enter linearly, including for complex activities. -/
def linearCovariance (u v r s t z : ℂ) : ℂ :=
  expectation u v fun p =>
    (linearCount r s p - linearMean u v r s) * (linearCount t z p - linearMean u v t z)

theorem hasSum_linearCount (u v r s : ℂ) :
    HasSum (fun p => linearCount r s p * pairWeight u v p)
      ((r * u + s * v) * Complex.exp (u + v)) := by
  convert ((hasSum_firstNumerator u v).mul_left r).add
    ((hasSum_antiNumerator u v).mul_left s) using 1
  · funext p
    dsimp [linearCount]
    ring
  · ring

theorem linearMean_eq (u v r s : ℂ) : linearMean u v r s = r * u + s * v :=
  expectation_eq (hasSum_linearCount u v r s)

lemma hasSum_centered (u : ℂ) :
    HasSum (fun n : ℕ => ((n : ℂ) - u) * (u ^ n / (n.factorial : ℂ))) 0 := by
  simpa only [sub_mul, sub_self] using
    (hasSum_exp_moment u).sub ((hasSum_exp_series u).mul_left u)

lemma hasSum_centered_sq (u : ℂ) :
    HasSum (fun n : ℕ => ((n : ℂ) - u)^2 * (u ^ n / (n.factorial : ℂ)))
      (u * Complex.exp u) := by
  have h := ((hasSum_exp_factorialMoment u).add ((hasSum_exp_moment u).mul_left (1 - 2*u))).add
    ((hasSum_exp_series u).mul_left (u^2))
  convert h using 1
  · funext n
    ring
  · ring

/-- Absolute summability of the centered numerator follows from the factorial series in
each coordinate. The mixed term factors into two centered series of sum zero. -/
theorem hasSum_linearCovariance (u v r s t z : ℂ) :
    HasSum (fun p => ((linearCount r s p - linearMean u v r s) *
      (linearCount t z p - linearMean u v t z)) * pairWeight u v p)
      ((r*t*u + s*z*v) * Complex.exp (u+v)) := by
  have hn := hasSum_prod_mul (hasSum_centered_sq u) (hasSum_exp_series v)
  have ha := hasSum_prod_mul (hasSum_exp_series u) (hasSum_centered_sq v)
  have hm := hasSum_prod_mul (hasSum_centered u) (hasSum_centered v)
  have h := ((hn.mul_left (r*t)).add (ha.mul_left (s*z))).add (hm.mul_left (r*z+s*t))
  simp only [linearMean_eq]
  convert h using 1
  · funext p
    dsimp [linearCount, pairWeight]
    ring
  · rw [Complex.exp_add]
    ring

theorem linearCovariance_eq (u v r s t z : ℂ) :
    linearCovariance u v r s t z = r*t*u + s*z*v :=
  expectation_eq (hasSum_linearCovariance u v r s t z)

/-- The particle and antiparticle counts have zero covariance. The sum and difference have
the same bilinear variance, including for complex activities. -/
theorem sumFirst_variances (u v : ℂ) :
    linearCovariance u v 1 0 1 0 = u ∧ linearCovariance u v 0 1 0 1 = v ∧
    linearCovariance u v 1 0 0 1 = 0 ∧ linearCovariance u v 1 1 1 1 = u+v ∧
    linearCovariance u v 1 (-1) 1 (-1) = u+v := by
  simp [linearCovariance_eq]

/-- Relative fluctuation of a linear count with the principal complex square root. A
vanishing mean leaves the relative fluctuation undefined. -/
def linearRelativeFluctuation (u v r s : ℂ) : Option ℂ :=
  if linearMean u v r s = 0 then none
  else some ((linearCovariance u v r s r s) ^ ((2 : ℂ)⁻¹) / linearMean u v r s)

theorem relativeFluctuation_none_iff (u v r s : ℂ) :
    linearRelativeFluctuation u v r s = none ↔ r*u+s*v = 0 := by
  simp [linearRelativeFluctuation, linearMean_eq]

theorem relativeFluctuation_some {u v r s : ℂ} (h : r*u+s*v ≠ 0) :
    linearRelativeFluctuation u v r s =
      some ((r^2*u + s^2*v) ^ ((2 : ℂ)⁻¹) / (r*u+s*v)) := by
  simp [linearRelativeFluctuation, linearMean_eq, h, linearCovariance_eq, sq]

/-- The magnitude of the relative fluctuation is determined by the norm of the
bilinear variance and by the norm of the mean. -/
theorem norm_relativeFluctuation_some {u v r s : ℂ} (h : r*u+s*v ≠ 0) :
    (linearRelativeFluctuation u v r s).map norm =
      some (Real.sqrt ‖r^2*u+s^2*v‖ / ‖r*u+s*v‖) := by
  let a := r^2*u+s^2*v
  have hs : (a ^ ((2 : ℂ)⁻¹)) ^ (2 : ℕ) = a := Complex.cpow_ofNat_inv_pow a 2
  have hn := congrArg norm hs
  rw [norm_pow] at hn
  have he : ‖a ^ ((2 : ℂ)⁻¹)‖ = Real.sqrt ‖a‖ := by
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  rw [relativeFluctuation_some h]
  change some ‖a ^ ((2 : ℂ)⁻¹) / (r*u+s*v)‖ = _
  rw [norm_div, he]

lemma principal_half_div {a : ℂ} (ha : a ≠ 0) :
    a ^ ((2 : ℂ)⁻¹) / a = 1 / a ^ ((2 : ℂ)⁻¹) := by
  have hs := Complex.cpow_ofNat_inv_pow a 2
  have hn : a ^ ((2 : ℂ)⁻¹) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ha)
  rw [div_eq_div_iff ha hn, one_mul, ← sq, hs]

/-- Closed forms on the respective domains of the antiparticle, total-count and signed
charge relative fluctuations. The charge may have zero variance even at nonzero mean. -/
theorem sumFirst_relativeFluctuations (u v : ℂ) :
    (v ≠ 0 → linearRelativeFluctuation u v 0 1 = some (1 / v ^ ((2 : ℂ)⁻¹))) ∧
    (u+v ≠ 0 → linearRelativeFluctuation u v 1 1 = some (1 / (u+v) ^ ((2 : ℂ)⁻¹))) ∧
    (u-v ≠ 0 → linearRelativeFluctuation u v 1 (-1) =
      some ((u+v) ^ ((2 : ℂ)⁻¹) / (u-v))) := by
  constructor
  · intro hv
    simpa [principal_half_div hv] using
      (relativeFluctuation_some (u := u) (v := v) (r := 0) (s := 1) (by simpa using hv))
  constructor
  · intro hp
    simpa [principal_half_div hp] using
      (relativeFluctuation_some (u := u) (v := v) (r := 1) (s := 1) (by simpa using hp))
  · intro hm
    simpa [sub_eq_add_neg] using
      (relativeFluctuation_some (u := u) (v := v) (r := 1) (s := -1)
        (by simpa [sub_eq_add_neg] using hm))

/-- For nonzero q, the mean with activities c*q and c/q vanishes exactly when c=0 or r*q²+s=0. -/
lemma phase_mean_zero_iff (c : ℂ) {q : ℂ} (hq : q ≠ 0) (r s : ℂ) :
    linearMean (c*q) (c/q) r s = 0 ↔ c = 0 ∨ r*q^2+s = 0 := by
  have e : r*(c*q)+s*(c/q) = c*(r*q^2+s)/q := by field_simp
  simp [linearMean_eq, e, hq]

/-- Exact singular sets in the physical phase `q = (-1)^f exp(iθ)` with activity `yV`.
The two last conditions are independent of flavour parity since the phase is squared. -/
theorem gas_fluctuation_domains (f : ℕ) (y V : ℂ) (θ : ℝ) :
    let q := phase f θ
    let u := y*V*q
    let v := y*V/q
    (linearRelativeFluctuation u v 1 0 = none ↔ y = 0 ∨ V = 0) ∧
    (linearRelativeFluctuation u v 0 1 = none ↔ y = 0 ∨ V = 0) ∧
    (linearRelativeFluctuation u v 1 1 = none ↔ (y = 0 ∨ V = 0) ∨ q^2 = -1) ∧
    (linearRelativeFluctuation u v 1 (-1) = none ↔ (y = 0 ∨ V = 0) ∨ q^2 = 1) := by
  dsimp only
  have hq := phase_ne_zero f θ
  have h (r s : ℂ) : linearRelativeFluctuation (y*V*phase f θ) (y*V/phase f θ) r s = none ↔
      y*V = 0 ∨ r*(phase f θ)^2+s = 0 := by
    rw [relativeFluctuation_none_iff, ← linearMean_eq, phase_mean_zero_iff _ hq]
  simp [h, hq, add_eq_zero_iff_eq_neg]

/-- Transfer to the original gas insertion, whose pair-weight representation and
nonvanishing partition function are established in T001-148. -/
theorem gas_covariance (f : ℕ) (y V : ℂ) (θ : ℝ) (r s t z : ℂ) :
    gasMean f y V θ (fun p =>
      (linearCount r s p - gasMean f y V θ (linearCount r s)) *
      (linearCount t z p - gasMean f y V θ (linearCount t z))) =
      y*V * (r*t*phase f θ + s*z/(phase f θ)) := by
  change linearCovariance _ _ r s t z = _
  rw [linearCovariance_eq, div_eq_mul_inv]
  ring

/-- For nonnegative real activities the complex normalized weights are the casts of
nonnegative real masses. Their sum is one. -/
theorem real_normalized_weights {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    HasSum (fun p => pairWeight (u : ℂ) v p / partition u v) 1 ∧
    ∀ p, ∃ a : ℝ, 0 ≤ a ∧ pairWeight (u : ℂ) v p / partition u v = (a : ℂ) := by
  constructor
  · simpa only [partition_eq, div_self (Complex.exp_ne_zero _)] using
      (hasSum_pairWeight (u : ℂ) v).div_const (partition u v)
  · intro p
    refine ⟨(u^p.1 / p.1.factorial) * (v^p.2 / p.2.factorial) / Real.exp (u+v), by positivity, ?_⟩
    simp [pairWeight, partition_eq, Complex.ofReal_exp]

end

noncomputable section

open Filter Topology
open T001_92 T001_97 T001_102 T001_130 T001_138 T001_148

/-! ## Fixed charge and positive real activity -/

/-- Normalized insertion on the sector with signed count `d`. We use it at
positive real activity, where the normalizing Bessel function is positive. -/
def sectorInsertion (d : ℤ) (t : ℝ) (F : ℕ × ℕ → ℝ) : ℝ :=
  (∑' k, F (instantonPair d k) * poissonWeight t (instantonPair d k)) / T001_92.sectorZ d t

def sectorLinear (r s : ℝ) (p : ℕ × ℕ) : ℝ := r * p.1 + s * p.2

lemma sectorLinear_eq (d : ℤ) (k : ℕ) (r s : ℝ) :
    sectorLinear r s (instantonPair d k) = (r+s) * (instantonPair d k).1 - s * d := by
  have h : ((instantonPair d k).1 : ℝ) - (instantonPair d k).2 = d := by
    exact_mod_cast instantonPair_sub d k
  unfold sectorLinear
  linear_combination -s * h

theorem sectorLinear_mean (d : ℤ) {t : ℝ} (ht : 0 < t) (r s : ℝ) :
    sectorInsertion d t (sectorLinear r s) = (r+s) * meanInstanton d t - s*d := by
  have h := ((hasSum_first_moment d t).mul_left (r+s)).sub
    ((hasSum_poissonWeight d t).mul_left (s*d))
  have hs := h.congr_fun (g := fun k => sectorLinear r s (instantonPair d k) *
    poissonWeight t (instantonPair d k)) (by
      intro k
      rw [sectorLinear_eq]
      ring)
  rw [sectorInsertion, hs.tsum_eq, sectorZ_eq_besselI, meanInstanton_eq]
  have hZ := (besselI_pos d (by positivity : 0 < 2*t)).ne'
  generalize AnalyticInsertion.besselI d (2*t) = Z at hZ ⊢
  field_simp [hZ]

/-- At fixed integer charge and positive real activity, the centered counts coincide. Their
covariance is the positive particle variance. The signed and total variances are zero and
four times the particle variance, respectively. -/
theorem sectorLinear_covariance (d : ℤ) {t : ℝ} (ht : 0 < t) (r s a b : ℝ) :
    sectorInsertion d t (fun p =>
      (sectorLinear r s p - sectorInsertion d t (sectorLinear r s)) *
      (sectorLinear a b p - sectorInsertion d t (sectorLinear a b))) =
    (r+s)*(a+b)*varInstanton d t := by
  simp only [sectorLinear_mean d ht]
  let μ := meanInstanton d t
  have h := ((((hasSum_second_moment d t).sub ((hasSum_first_moment d t).mul_left (2*μ))).add
    ((hasSum_poissonWeight d t).mul_left (μ^2))).mul_left ((r+s)*(a+b)))
  have hs := h.congr_fun (g := fun k =>
    ((sectorLinear r s (instantonPair d k) - ((r+s)*μ - s*d)) *
      (sectorLinear a b (instantonPair d k) - ((a+b)*μ - b*d))) *
        poissonWeight t (instantonPair d k)) (by
          intro k
          rw [sectorLinear_eq, sectorLinear_eq]
          ring)
  rw [sectorInsertion, hs.tsum_eq, sectorZ_eq_besselI, varInstanton, meanInstantonSq_eq d ht]
  dsimp only [μ]
  rw [meanInstanton_eq]
  have hZ := (besselI_pos d (by positivity : 0 < 2*t)).ne'
  generalize AnalyticInsertion.besselI d (2*t) = Z at hZ ⊢
  field_simp [hZ]
  ring

end

/-! ## Fixed rays and the two imaginary axes -/

noncomputable section Axis

open Filter Topology
open T001_97 (dirichletSum dirichletSum_eq_zero_iff)
open T001_102 (shiftSum)
open T001_148 (axisScale cutoffDensity regularCutoffAxis)

/-- For a nonzero twist the two leading terms on the positive imaginary axis have coefficients
D(q) and (−1)^σ D(−q). -/
theorem axis_shiftSum_error_guarded (N : ℕ) {q : ℂ} (_hq : q ≠ 0) (σ : ℤ) :
    Tendsto (fun x : ℝ => axisScale x * shiftSum N q σ (Complex.I * x) -
      (dirichletSum N q + (-1 : ℂ) ^ σ * dirichletSum N (-q) * T001_130.second (Complex.I * x)))
      atTop (𝓝 0) :=
  T001_148.axis_shiftSum_error N q σ

/-- Reversing the argument reverses the twist and contributes the parity of the shift. -/
theorem shiftSum_neg_argument (N : ℕ) (q : ℂ) (σ : ℤ) (z : ℂ) :
    shiftSum N q σ (-z) = (-1 : ℂ)^σ * shiftSum N (-q) σ z := by
  unfold shiftSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [T001_102.besselIC_neg_arg_zpow, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show (-q)^d = (-1 : ℂ)^d * q^d by rw [← mul_zpow, neg_one_mul]]
  ring

lemma cutoffDensity_neg_argument (N : ℕ) (y q z : ℂ) :
    cutoffDensity N y q (-z) = cutoffDensity N (-y) (-q) z := by
  simp [cutoffDensity, shiftSum_neg_argument, neg_div]

/-- At fixed cutoff this predicate takes the positive imaginary-axis limit on the
domain of the normalized density, where its denominator is nonzero. -/
def axisDensityLimit (N : ℕ) (y q L : ℂ) : Prop :=
  Tendsto (fun x : ℝ => cutoffDensity N y q (Complex.I * x)) (regularCutoffAxis N q) (𝓝 L)

lemma axisDensityLimit_of_ratio {N : ℕ} {y q r : ℂ}
    (hne : ∀ᶠ x : ℝ in atTop, shiftSum N q 0 (Complex.I * x) ≠ 0)
    (ht : Tendsto (fun x : ℝ => shiftSum N q (-1) (Complex.I * x) /
      shiftSum N q 0 (Complex.I * x)) atTop (𝓝 r)) (L : ℂ) :
    axisDensityLimit N y q L ↔ L = y * r := by
  have he : regularCutoffAxis N q = atTop := inf_eq_left.mpr (le_principal_iff.mpr hne)
  rw [axisDensityLimit, he]
  exact ⟨fun h => tendsto_nhds_unique h (ht.const_mul y), fun h => h ▸ ht.const_mul y⟩

/-- For nonzero coupling and twist, the finite density limit on its domain is −y at a zero of
D(q) and y at a zero of D(−q). At other cutoffs it has no finite limit. -/
theorem axis_density_limit_iff (N : ℕ) {y q : ℂ} (hy : y ≠ 0) (hq : q ≠ 0) (L : ℂ) :
    axisDensityLimit N y q L ↔
      (dirichletSum N q = 0 ∧ L = -y) ∨ (dirichletSum N (-q) = 0 ∧ L = y) := by
  by_cases ha : dirichletSum N q = 0
  · have hb := T001_148.axis_dirichlet_disjoint N hq ha
    obtain ⟨hne, ht⟩ := T001_148.axis_cutoff_neg_one N q ha hb
    simpa only [ha, hb, true_and, false_and, or_false, mul_neg_one] using
      (axisDensityLimit_of_ratio (y := y) hne ht L)
  by_cases hb : dirichletSum N (-q) = 0
  · obtain ⟨hne, ht⟩ := T001_148.axis_cutoff_one N q ha hb
    simpa only [ha, hb, true_and, false_and, false_or, mul_one] using
      (axisDensityLimit_of_ratio (y := y) hne ht L)
  simp only [ha, hb, false_and, or_self, iff_false]
  intro hl
  have h := (show Tendsto _ _ _ from hl : Tendsto
    (fun x : ℝ => cutoffDensity N y q (Complex.I * x)) (regularCutoffAxis N q) (𝓝 L)).const_mul y⁻¹
  apply T001_148.axis_cutoff_no_limit N q ha hb
  exact ⟨y⁻¹ * L, by simpa only [cutoffDensity, ← mul_assoc, inv_mul_cancel₀ hy, one_mul] using h⟩

/-- For nonzero coupling and twist, the same classification holds on the negative imaginary axis
on the nonzero-denominator domain. -/
theorem negative_axis_density_limit_iff (N : ℕ) {y q : ℂ} (hy : y ≠ 0) (hq : q ≠ 0) (L : ℂ) :
    Tendsto (fun x : ℝ => cutoffDensity N y q (-(Complex.I * x)))
      (atTop ⊓ 𝓟 {x : ℝ | shiftSum N q 0 (-(Complex.I * x)) ≠ 0}) (𝓝 L) ↔
      (dirichletSum N q = 0 ∧ L = -y) ∨ (dirichletSum N (-q) = 0 ∧ L = y) := by
  simpa only [axisDensityLimit, regularCutoffAxis, shiftSum_neg_argument, zpow_zero, one_mul,
    cutoffDensity_neg_argument, neg_neg, or_comm] using
    (axis_density_limit_iff N (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hq) L)

/-- For nonzero y and q, a cancellation at either twist yields arbitrarily large cutoffs with a
finite positive-axis density limit. -/
theorem frequently_axis_density_limit {K : ℕ} {y q : ℂ} (hy : y ≠ 0) (hq : q ≠ 0)
    (hK : dirichletSum K q = 0 ∨ dirichletSum K (-q) = 0) :
    ∃ᶠ N : ℕ in atTop, ∃ L, axisDensityLimit N y q L := by
  rw [frequently_atTop]
  intro k
  let N := K + k * (2 * K + 1)
  have hk : k ≤ N := by dsimp [N]; nlinarith
  refine ⟨N, hk, ?_⟩
  rcases hK with ha | hb
  · exact ⟨-y, (axis_density_limit_iff N hy hq _).mpr
      (Or.inl ⟨(T001_102.exceptional_recur hq ha k).1, rfl⟩)⟩
  · exact ⟨y, (axis_density_limit_iff N hy hq _).mpr
      (Or.inr ⟨(T001_102.exceptional_recur (neg_ne_zero.mpr hq) hb k).1, rfl⟩)⟩

/-- For nonzero y and q, the inner limit fails for all sufficiently large cutoffs iff neither
twist has a cancelling cutoff. In that case it fails for every cutoff. -/
theorem eventually_no_axis_density_limit_iff {y q : ℂ} (hy : y ≠ 0) (hq : q ≠ 0) :
    (∀ᶠ N : ℕ in atTop, ¬ ∃ L, axisDensityLimit N y q L) ↔
      ∀ K, dirichletSum K q ≠ 0 ∧ dirichletSum K (-q) ≠ 0 := by
  constructor
  · intro hf K
    exact ⟨fun ha => frequently_axis_density_limit hy hq (Or.inl ha) hf,
      fun hb => frequently_axis_density_limit hy hq (Or.inr hb) hf⟩
  · intro h
    apply Eventually.of_forall
    rintro N ⟨L, hl⟩
    exact ((axis_density_limit_iff N hy hq L).mp hl).elim
      (fun a => (h N).1 a.1) (fun b => (h N).2 b.1)

/-- For nonzero coupling and twist there are arbitrarily large cutoffs with no finite axis
limit. -/
theorem frequently_no_axis_density_limit {y q : ℂ} (hy : y ≠ 0) (hq : q ≠ 0) :
    ∃ᶠ N : ℕ in atTop, ¬ ∃ L, axisDensityLimit N y q L := by
  refine (T001_148.axis_cutoff_frequently_no_limit hq).mono ?_
  rintro N hn ⟨L, hl⟩
  have h : Tendsto (fun x : ℝ => cutoffDensity N y q (Complex.I * x))
      (regularCutoffAxis N q) (𝓝 L) := hl
  exact hn ⟨y⁻¹ * L, by
    simpa only [cutoffDensity, ← mul_assoc, inv_mul_cancel₀ hy, one_mul] using h.const_mul y⁻¹⟩

/-- For nonzero coupling, at twist exp(2πi/3) both existence and failure of the finite axis
limit occur at arbitrarily large cutoffs. -/
theorem cube_root_axis_cutoffs {y : ℂ} (hy : y ≠ 0) :
    let q := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
    ‖q‖ = 1 ∧ (∃ᶠ N : ℕ in atTop, ∃ L, axisDensityLimit N y q L) ∧
      (∃ᶠ N : ℕ in atTop, ¬ ∃ L, axisDensityLimit N y q L) := by
  let q := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
  have hp : IsPrimitiveRoot q 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hq : q ≠ 0 := Complex.exp_ne_zero _
  have hc : dirichletSum 1 q = 0 :=
    (dirichletSum_eq_zero_iff 1 hq).mpr ⟨hp.pow_eq_one, hp.ne_one (by decide)⟩
  exact ⟨hp.norm'_eq_one (by decide), frequently_axis_density_limit hy hq (Or.inl hc),
    frequently_no_axis_density_limit hy hq⟩

end Axis

section LeftRay

open Filter Topology
open T001_102 T001_130 T001_148

lemma ray_plus_pi (φ R : ℝ) : ray (φ + Real.pi) R = -ray φ R := by
  simp only [ray, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  ring

/-- For a nonzero twist the reflected geometric sum controls the density on each open left-half-
plane ray, including the negative real axis. -/
theorem density_left_ray (N : ℕ) {q : ℂ} (hq : q ≠ 0) (y : ℂ)
    {φ : ℝ} (hφ : Real.pi/2 < |φ|) (hπ : |φ| ≤ Real.pi) :
    (∀ᶠ R : ℝ in atTop, shiftSum N q 0 (ray φ R) ≠ 0) ∧
    Tendsto (fun R : ℝ => cutoffDensity N y q (ray φ R)) atTop
      (𝓝 (cutoffVolumeLimit (-y) (-q) N)) := by
  obtain ⟨ψ, hψ, hflip⟩ : ∃ ψ : ℝ, |ψ| < Real.pi/2 ∧ ∀ R, ray φ R = -ray ψ R := by
    rcases le_or_gt 0 φ with h | h
    · rw [abs_of_nonneg h] at hφ hπ
      refine ⟨φ - Real.pi, abs_lt.mpr ⟨by linarith, by linarith [Real.pi_pos]⟩, ?_⟩
      intro R
      simpa only [sub_add_cancel] using ray_plus_pi (φ - Real.pi) R
    · rw [abs_of_neg h] at hφ hπ
      refine ⟨φ + Real.pi, abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
      intro R
      rw [ray_plus_pi, neg_neg]
  obtain ⟨hn, hl⟩ := shiftSum_ratio_tendsto hψ N (neg_ne_zero.mpr hq) (-1)
  constructor
  · filter_upwards [hn] with R hR
    simpa only [hflip, shiftSum_neg_argument, zpow_zero, one_mul] using hR
  · have hh := hl.const_mul (-y)
    have e : (-y) * (if T001_97.dirichletSum N (-q) = 0 then
        1 + 2 * ((-1 : ℤ) : ℂ) * ((1 - -q) / (1 + -q)) else 1) =
        cutoffVolumeLimit (-y) (-q) N := by
      unfold cutoffVolumeLimit
      split_ifs <;> push_cast <;> ring
    rw [e] at hh
    exact hh.congr fun R => by rw [hflip R, cutoffDensity_neg_argument]; rfl

end LeftRay

/-! ## Volume-dependent tilts at fixed cutoff -/

section VariableTilt

open Filter Topology T001_97 T001_102 T001_130 T001_138 T001_148

variable {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
  (he : Tendsto ε atTop (𝓝 0)) {N : ℕ} {q y : ℂ}

include h0 h1

/-- For nonzero coupling and twist with both geometric sums nonzero, and 0≤ε≤π/2, eventual
nonvanishing of the denominator together with a finite full-path density limit is equivalent
to xε→+∞. The limit is y. -/
theorem tilt_density_regular_iff (_hq : q ≠ 0) (hy : y ≠ 0)
    (hD : dirichletSum N q ≠ 0) (hQ : dirichletSum N (-q) ≠ 0) (L : ℂ) :
    ((∀ᶠ x in atTop, shiftSum N q 0 (tilted x (ε x)) ≠ 0) ∧
      Tendsto (fun x => cutoffDensity N y q (tilted x (ε x))) atTop (𝓝 L)) ↔
    Tendsto (fun x => x * ε x) atTop atTop ∧ L = y := by
  have hd (h : Tendsto (fun x => x * ε x) atTop atTop) := shift_regular
    (w := fun x => tilted x (ε x)) (by simpa only [tilted_re] using (tilt_iff h0 h1).mp h) hD (-1)
  have hl (h : Tendsto (fun x => x * ε x) atTop atTop) :
      Tendsto (fun x => cutoffDensity N y q (tilted x (ε x))) atTop (𝓝 y) := by
    simpa only [cutoffDensity, mul_one] using (hd h).2.const_mul y
  constructor
  · rintro ⟨hn, ht⟩
    have hr := (shift_regular_iff h0 h1 hD hQ (σ := -1) (by decide)).mp
      ⟨hn, L / y, (ht.div_const y).congr fun x => mul_div_cancel_left₀ _ hy⟩
    exact ⟨hr, tendsto_nhds_unique ht (hl hr)⟩
  · rintro ⟨h, rfl⟩
    exact ⟨(hd h).1, hl h⟩

/-- For a nonzero twist with D(−q)=0, every tilt in [0, π/2] gives an eventually nonzero
denominator and density limit y. -/
theorem tilt_density_mirrored_root (hq : q ≠ 0) (hQ : dirichletSum N (-q) = 0) :
    (∀ᶠ x in atTop, shiftSum N q 0 (tilted x (ε x)) ≠ 0) ∧
    Tendsto (fun x => cutoffDensity N y q (tilted x (ε x))) atTop (𝓝 y) := by
  obtain ⟨hn, ht⟩ := shift_mirrored_root (tilted_tendsto h0 h1) hq hQ (-1)
  exact ⟨hn, by simpa only [cutoffDensity, mul_one] using ht.const_mul y⟩

include he

/-- For a nonzero twist at a direct root and a first-quadrant tilt tending to zero, the finite
limit of the magnified reflected exponential fixes the subfilter density whenever its
leading denominator coefficient survives. -/
theorem tilt_density_root_phase {l : Filter ℝ} (hl : l ≤ atTop) (_hq : q ≠ 0)
    (hD : dirichletSum N q = 0) {B : ℂ}
    (hB : Tendsto (fun x => tilted x (ε x) * second (tilted x (ε x))) l (𝓝 B))
    (hn : rootTerm N q 1 B 0 ≠ 0) :
    (∀ᶠ x in l, shiftSum N q 0 (tilted x (ε x)) ≠ 0) ∧
    Tendsto (fun x => cutoffDensity N y q (tilted x (ε x))) l
      (𝓝 (y * (rootTerm N q 1 B (-1) / rootTerm N q 1 B 0))) := by
  have hw := (tilted_tendsto h0 h1).mono_left hl
  have ha : Tendsto (fun x => tilted x (ε x) / tilted x (ε x)) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hw.eventually ev_quadrant] with x hx using (div_self hx.1).symm
  obtain ⟨hz, ht⟩ := root_ratio hw ((grazing he).1.mono_left hl)
    ((grazing he).2.mono_left hl) ha hB hD hn (-1)
  exact ⟨hz, ht.const_mul y⟩

theorem tilt_density_root_singular {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop)
    (hq : q ≠ 0) (hy : y ≠ 0) (hD : dirichletSum N q = 0) {B : ℂ}
    (hB : Tendsto (fun x => tilted x (ε x) * second (tilted x (ε x))) l (𝓝 B))
    (hz : rootTerm N q 1 B 0 = 0)
    (hn : ∀ᶠ x in l, shiftSum N q 0 (tilted x (ε x)) ≠ 0) :
    ¬ ∃ L, Tendsto (fun x => cutoffDensity N y q (tilted x (ε x))) l (𝓝 L) := by
  rintro ⟨L, ht⟩
  apply transition_singular ((tilted_tendsto h0 h1).mono_left hl) ((grazing he).1.mono_left hl)
    ((grazing he).2.mono_left hl) hB hq hD hz hn (σ := -1) (Or.inr rfl)
  exact ⟨L / y, (ht.div_const y).congr fun x => mul_div_cancel_left₀ _ hy⟩

/-- For a nonzero twist at a direct root and a first-quadrant tilt tending to zero, the density
tends to the direct-root volume limit when the magnified reflected amplitude goes to zero. -/
theorem tilt_density_strong_root (hq : q ≠ 0) (hD : dirichletSum N q = 0)
    (hd : Tendsto (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x))))) atTop (𝓝 0)) :
    (∀ᶠ x in atTop, shiftSum N q 0 (tilted x (ε x)) ≠ 0) ∧
    Tendsto (fun x => cutoffDensity N y q (tilted x (ε x))) atTop (𝓝 (cutoffVolumeLimit y q N)) := by
  have hb : Tendsto (fun x => tilted x (ε x) * second (tilted x (ε x))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hd.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [norm_mul, norm_tilted hx, norm_second, tilted_re]
  obtain ⟨_, hm, hr⟩ := moments_of_root hq hD
  have hn : rootTerm N q 1 0 0 ≠ 0 := by simp [rootTerm, hm]
  have h := tilt_density_root_phase h0 h1 he le_rfl hq hD hb hn (y := y)
  have hr' : rootTerm N q 1 0 (-1) / rootTerm N q 1 0 0 = 1 - 2 * ((1 - q) / (1 + q)) := by
    rw [← hr]
    norm_num [rootTerm]
    field_simp
    ring
  simpa only [hr', cutoffVolumeLimit, ite_eq_left hD] using h

/-- For a nonzero twist at a direct root and a first-quadrant tilt tending to zero, the density
tends to −y when the magnified reflected amplitude tends to infinity. -/
theorem tilt_density_weak_root (hq : q ≠ 0) (hD : dirichletSum N q = 0)
    (hd : Tendsto (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x))))) atTop atTop) :
    (∀ᶠ x in atTop, shiftSum N q 0 (tilted x (ε x)) ≠ 0) ∧
    Tendsto (fun x => cutoffDensity N y q (tilted x (ε x))) atTop (𝓝 (-y)) := by
  obtain ⟨hz, ht⟩ := shift_weak_root (tilted_tendsto h0 h1) (grazing he).1 (grazing he).2
    (hd.congr' (by filter_upwards [eventually_ge_atTop 0] with x hx; rw [norm_tilted hx, tilted_re]))
    hq hD (-1)
  exact ⟨hz, by simpa [cutoffDensity] using ht.const_mul y⟩

omit h0 h1 he

/-- The logarithmic gap controls the size of the reflected term. -/
theorem tilt_log_thresholds (ε : ℝ → ℝ) :
    (Tendsto (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x))))) atTop (𝓝 0) ↔
      Tendsto (fun x => Real.log x - 2 * (x * Real.sin (ε x))) atTop atBot) ∧
    (Tendsto (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x))))) atTop atTop ↔
      Tendsto (fun x => Real.log x - 2 * (x * Real.sin (ε x))) atTop atTop) := by
  have e : (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x))))) =ᶠ[atTop]
      fun x => Real.exp (Real.log x - 2 * (x * Real.sin (ε x))) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx]
  simp only [tendsto_congr' e, Real.tendsto_exp_comp_nhds_zero, Real.tendsto_exp_comp_atTop, and_self]

/-- With nonzero y and q and both geometric sums nonzero, a strictly positive vanishing tilt can
have x²ε→+∞ while failing convergence with an eventually nonzero denominator. -/
theorem tilt_quadratic_insufficient (hq : q ≠ 0) (hy : y ≠ 0)
    (hD : dirichletSum N q ≠ 0) (hQ : dirichletSum N (-q) ≠ 0) :
    (∀ x, 0 < envelope x) ∧ Tendsto envelope atTop (𝓝 0) ∧
    Tendsto (fun x => x ^ 2 * envelope x) atTop atTop ∧
    ¬ ∃ L, (∀ᶠ x in atTop, shiftSum N q 0 (tilted x (envelope x)) ≠ 0) ∧
      Tendsto (fun x => cutoffDensity N y q (tilted x (envelope x))) atTop (𝓝 L) := by
  refine ⟨envelope_pos, envelope_zero, envelope_grows, ?_⟩
  rintro ⟨L, h⟩
  have hg := ((tilt_density_regular_iff (fun x => (envelope_pos x).le)
    envelope_le hq hy hD hQ L).mp h).1
  obtain ⟨x, hx, hp⟩ := ((hg.eventually_gt_atTop 1).and (eventually_ge_atTop 0)).exists
  simp only [envelope, abs_of_nonneg hp, ← mul_div_assoc, mul_one] at hx
  have := (lt_div_iff₀ (by linarith : 0 < 1 + x)).1 hx
  linarith


/-- Removing the radial attenuation leaves the axis phase and a correction arising
from the displacement of the imaginary part and the angle of the tilt. -/
theorem tilt_phase_factorization (x a : ℝ) :
    tilted x a * second (tilted x a) =
      -(↑(x * Real.exp (-(2 * (tilted x a).re))) : ℂ) *
        Complex.exp (Complex.I * ↑(2 * (x - (tilted x a).im) - a)) *
        Complex.exp (-(2 * (x : ℂ)) * Complex.I) := by
  let w := tilted x a
  have split : -(2 * w) = (↑(-(2 * w.re)) : ℂ) + ↑(-(2 * w.im)) * Complex.I := by
    apply Complex.ext <;> simp
  have eqexp : Complex.exp (-(Complex.I * ↑a)) * Complex.exp (↑(-(2 * w.im)) * Complex.I) =
      Complex.exp (Complex.I * ↑(2 * (x - w.im) - a)) * Complex.exp (-(2 * (x : ℂ)) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  change w * (Complex.I * Complex.exp (-(2 * w))) = _
  rw [split, Complex.exp_add, ← Complex.ofReal_exp]
  change Complex.I * ↑x * Complex.exp (-(Complex.I * ↑a)) *
    (Complex.I * (↑(Real.exp (-(2 * w.re))) * Complex.exp (↑(-(2 * w.im)) * Complex.I))) =
    -(↑(x * Real.exp (-(2 * w.re))) : ℂ) * _ * _
  rw [Complex.ofReal_mul, mul_assoc (-(↑x * ↑(Real.exp (-(2 * w.re)))) : ℂ), ← eqexp]
  linear_combination ↑x * ↑(Real.exp (-(2 * w.re))) * Complex.exp (-(Complex.I * ↑a)) *
    Complex.exp (↑(-(2 * w.im)) * Complex.I) * Complex.I_sq

include h0 h1 he

/-- For 0≤ε≤π/2 tending to zero, any finite limit of the magnified reflected exponential on the
full half-line is zero. -/
theorem tilt_phase_limit_zero {B : ℂ}
    (hB : Tendsto (fun x => tilted x (ε x) * second (tilted x (ε x))) atTop (𝓝 B)) : B = 0 := by
  by_contra hb
  let w (x : ℝ) := tilted x (ε x)
  let t (x : ℝ) := 2 * (w x).re
  let scale (x : ℝ) := x * Real.exp (-(t x))
  have hs : Tendsto scale atTop (𝓝 ‖B‖) := by
    refine hB.norm.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [norm_mul, norm_second, norm_tilted hx]
  have hρ : Tendsto (fun x => Real.exp (-(t x))) atTop (𝓝 0) := by
    refine (hs.div_atTop (tendsto_id (α := ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using mul_div_cancel_left₀ _ hx.ne'
  have ht : Tendsto t atTop atTop := by
    simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp (Real.tendsto_exp_comp_nhds_zero.mp hρ)
  have ht2 : Tendsto (fun x => t x ^ 2 / x) atTop (𝓝 0) := by
    have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).div hs (norm_ne_zero_iff.mpr hb)
    rw [zero_div] at hh
    exact hh.congr fun x => mul_div_mul_right _ _ (Real.exp_ne_zero _)
  have hδ : Tendsto (fun x => x - (w x).im) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ht2
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact sub_nonneg.mpr ((Complex.im_le_norm (w x)).trans_eq (norm_tilted hx _))
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hi := (tilted_quadrant h0 h1 hx.le).2
      have hd := (Complex.im_le_norm (w x)).trans_eq (norm_tilted hx.le _)
      have hh := Complex.sq_norm_sub_sq_im (w x)
      rw [show ‖w x‖ = x from norm_tilted hx.le _] at hh
      change 0 ≤ (w x).im at hi
      rw [le_div_iff₀ hx]
      dsimp only [t]
      nlinarith [mul_nonneg hi (sub_nonneg.mpr hd), sq_nonneg (w x).re]
  let F (x : ℝ) : ℂ := -(scale x : ℂ) * Complex.exp
    (Complex.I * ↑(2 * (x - (w x).im) - ε x))
  have hangle : Tendsto (fun x => 2 * (x - (w x).im) - ε x) atTop (𝓝 0) := by
    simpa using (hδ.const_mul 2).sub he
  have hF : Tendsto F atTop (𝓝 (-(‖B‖ : ℂ))) := by
    have hc := (Complex.continuous_exp.tendsto 0).comp
      (show Tendsto (fun x => Complex.I * ↑(2 * (x - (w x).im) - ε x)) atTop (𝓝 0) by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hangle).const_mul Complex.I)
    simpa [F] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hs).neg.mul hc
  have hfn : -(‖B‖ : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb))
  have hp : Tendsto (fun x : ℝ => Complex.exp (-(2 * (x : ℂ)) * Complex.I)) atTop
      (𝓝 (B / -(‖B‖ : ℂ))) := by
    refine (hB.div hF hfn).congr' ?_
    filter_upwards [hF.eventually_ne hfn] with x hx
    simp only [Pi.div_apply]
    rw [tilt_phase_factorization]
    exact mul_div_cancel_left₀ _ hx
  have hp' (a : ℝ) (s : ℂ)
      (h : ∀ k : ℕ, Complex.exp (-(2 * ((k * Real.pi + a : ℝ) : ℂ)) * Complex.I) = s) :
      B / -(‖B‖ : ℂ) = s := by
    exact tendsto_nhds_unique (hp.comp (seq_tendsto a)) (tendsto_const_nhds.congr fun k => (h k).symm)
  have hA := hp' 0 1 (fun k => by simpa only [add_zero] using exp_kpi k)
  have hB' := hp' (Real.pi / 2) (-1) exp_kpi_half
  exact (by norm_num : (1 : ℂ) ≠ -1) (hA.symm.trans hB')

end VariableTilt

noncomputable section
open Filter Topology
open T001_97 T001_102 T001_130 T001_138 T001_148

/-- A complex-valued function along an ultrafilter either converges in a
closed ball or escapes every bounded set. -/
lemma finite_or_escape {ι : Type*} (u : Ultrafilter ι) (f : ι → ℂ) :
    (∃ b : ℂ, Tendsto f u (𝓝 b)) ∨ Tendsto (fun i => ‖f i‖) u atTop := by
  by_cases h : Tendsto (fun i => ‖f i‖) u atTop
  · exact Or.inr h
  left
  rw [tendsto_atTop] at h
  obtain ⟨r, hr⟩ := Classical.not_forall.mp h
  have he := (u.em (fun i => r ≤ ‖f i‖)).resolve_left hr
  have hm : Metric.closedBall (0 : ℂ) r ∈ u.map f := by
    change ∀ᶠ i in u, f i ∈ Metric.closedBall 0 r
    filter_upwards [he] with i hi
    simpa [Metric.mem_closedBall] using (lt_of_not_ge hi).le
  obtain ⟨b, _, hb⟩ := (isCompact_closedBall (0 : ℂ) r).ultrafilter_le_nhds' (u.map f) hm
  exact ⟨b, hb⟩

/-- On a nontrivial grazing first-quadrant filter at a direct geometric root, suppose the
quotient has eventually nonzero denominator and converges. A finite transition parameter
then satisfies the affine relation even if its limiting denominator coefficient is zero. -/
lemma transition_relation {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → ℂ}
    (hw : Tendsto w l quadrant) (hi : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0)) {N : ℕ} {q L b : ℂ}
    (hD : dirichletSum N q = 0) (hne : ∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0)
    (hL : Tendsto (fun i => shiftSum N q (-1) (w i) / shiftSum N q 0 (w i)) l (𝓝 L))
    (hb : Tendsto (fun i => w i * second (w i)) l (𝓝 b)) :
    rootTerm N q 1 b (-1) = L * rootTerm N q 1 b 0 := by
  have ha : Tendsto (fun i => w i / w i) l (𝓝 1) :=
    tendsto_const_nhds.congr' ((hw.eventually ev_quadrant).mono fun i hi => (div_self hi.1).symm)
  have t := root_scaled hw hi hs ha hb hD
  apply tendsto_nhds_unique (t (-1))
  refine (hL.mul (t 0)).congr' ?_
  filter_upwards [hne] with i h
  rw [← mul_assoc, div_mul_cancel₀ _ h]

/-- Along a nontrivial grazing first-quadrant filter at a direct root of a nonzero twist,
convergence of the quotient with eventually nonzero denominator forces the transition
parameter either to converge in ℂ or to escape in norm. -/
theorem root_convergence_alternatives {ι : Type*} {l : Filter ι} [l.NeBot] {w : ι → ℂ}
    (hw : Tendsto w l quadrant) (hi : Tendsto (fun i => (w i).im) l atTop)
    (hs : Tendsto (fun i => (w i).re / (w i).im) l (𝓝 0)) {N : ℕ} {q L : ℂ}
    (hq : q ≠ 0) (hD : dirichletSum N q = 0)
    (hne : ∀ᶠ i in l, shiftSum N q 0 (w i) ≠ 0)
    (hL : Tendsto (fun i => shiftSum N q (-1) (w i) / shiftSum N q 0 (w i)) l (𝓝 L)) :
    (∃ b : ℂ, Tendsto (fun i => w i * second (w i)) l (𝓝 b)) ∨
      Tendsto (fun i => ‖w i * second (w i)‖) l atTop := by
  let f := fun i => w i * second (w i)
  have rel (u : Ultrafilter ι) (hu : ↑u ≤ l) {b : ℂ} (hb : Tendsto f u (𝓝 b)) :
      -(dirichletSum N (-q) * b) - (momentSum 2 N q - 2*momentSum 1 N q)/2 =
        L * (dirichletSum N (-q) * b - momentSum 2 N q / 2) := by
    have H := transition_relation (hw.mono_left hu) (hi.mono_left hu) (hs.mono_left hu)
      hD (hne.filter_mono hu) (hL.mono_left hu) hb
    convert H using 1 <;> norm_num [rootTerm]
    ring
  have escape (u : Ultrafilter ι) (hu : ↑u ≤ l) (h : Tendsto (fun i => ‖f i‖) u atTop) :
      L = -1 := by
    have hd : Tendsto (fun i => ‖w i‖ * Real.exp (-(2 * (w i).re))) u atTop := by
      simpa only [f, norm_mul, norm_second] using h
    have t := (shift_weak_root (hw.mono_left hu) (hi.mono_left hu) (hs.mono_left hu)
      hd hq hD (-1)).2
    exact tendsto_nhds_unique (hL.mono_left hu) (by simpa using t)
  by_cases h : L = -1
  · right
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    apply (finite_or_escape u f).resolve_left
    rintro ⟨b, hb⟩
    have H := rel u hu hb
    rw [h] at H
    obtain ⟨hp, hm, hr⟩ := moments_of_root hq hD
    have hm12 : momentSum 1 N q = momentSum 2 N q := by linear_combination H
    rw [hm12, div_self hm] at hr
    rw [add_comm] at hp
    have hr' := (eq_div_iff hp).mp hr
    apply hq
    linear_combination hr' / 2
  · left
    let u₀ := Ultrafilter.of l
    have hu₀ : (u₀ : Filter ι) ≤ l := Ultrafilter.of_le l
    obtain ⟨b, hb⟩ := (finite_or_escape u₀ f).resolve_right (fun he => h (escape u₀ hu₀ he))
    refine ⟨b, (tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
    intro u hu
    obtain ⟨c, hc⟩ := (finite_or_escape u f).resolve_right (fun he => h (escape u hu he))
    have hb' := rel u₀ hu₀ hb
    have hc' := rel u hu hc
    have hn : (1 + L) * dirichletSum N (-q) ≠ 0 := mul_ne_zero
      (fun hh => h (eq_neg_of_add_eq_zero_right hh)) (axis_dirichlet_disjoint N hq hD)
    have hcb : c = b := by
      apply mul_left_cancel₀ hn
      linear_combination hb' - hc'
    rwa [← hcb]

end

section Scale

open Filter Topology

/-- For x > 0 and 0 ≤ a ≤ π/2, replacing sin(a) by a in the magnified reflected exponential
changes its value by at most 2/x. -/
theorem tilt_damping_error {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hp : a ≤ Real.pi / 2) :
    0 ≤ x * Real.exp (-(2 * (x * Real.sin a))) - x * Real.exp (-(2 * (x*a))) ∧
    x * Real.exp (-(2 * (x * Real.sin a))) - x * Real.exp (-(2 * (x*a))) ≤ 2 / x := by
  let t := x * a
  let s := x * Real.sin a
  have ht : 0 ≤ t := mul_nonneg hx.le ha
  have hst : s ≤ t := mul_le_mul_of_nonneg_left (Real.sin_le ha) hx.le
  have ht2 : t ≤ 2*s := by
    have hc : (1:ℝ)/2 ≤ 2/Real.pi := (div_le_div_iff₀ (by norm_num) Real.pi_pos).mpr
      (by linarith [Real.pi_lt_four])
    have h := (mul_le_mul_of_nonneg_right hc ha).trans (Real.mul_le_sin ha hp)
    dsimp [t,s]
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr h)]
  have he : Real.exp (-(2*t)) = Real.exp (-(2*s)) * Real.exp (-(2*(t-s))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change 0 ≤ x * Real.exp (-(2*s)) - x * Real.exp (-(2*t)) ∧
    x * Real.exp (-(2*s)) - x * Real.exp (-(2*t)) ≤ 2/x
  constructor
  · apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx.le
  · have hc : 2*(t-s) ≤ x*a^3/3 := by
      dsimp [t,s]
      nlinarith [mul_nonneg hx.le (sub_nonneg.mpr (Real.sin_ge_sub_cube ha))]
    have hfac := Real.pow_div_factorial_le_exp t ht 3
    norm_num [Nat.factorial] at hfac
    calc
      _ = x * Real.exp (-(2*s)) * (1 - Real.exp (-(2*(t-s)))) := by rw [he]; ring
      _ ≤ x * Real.exp (-(2*s)) * (2*(t-s)) := by
        gcongr
        linarith [Real.add_one_le_exp (-(2*(t-s)))]
      _ ≤ x * Real.exp (-t) * (x*a^3/3) := by
        gcongr
      _ = (t^3 / Real.exp t) / (3*x) := by rw [Real.exp_neg]; dsimp [t]; field_simp
      _ ≤ 2/x := by
        rw [div_le_div_iff₀ (by positivity) hx, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
        nlinarith [mul_nonneg hx.le (show 0 ≤ 6 * Real.exp t - t^3 by linarith)]

theorem tilt_linear_damping_error {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x)
    (h1 : ∀ x, ε x ≤ Real.pi/2) :
    Tendsto (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x)))) -
      x * Real.exp (-(2*(x*ε x)))) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_id.const_div_atTop 2)
  · filter_upwards [eventually_gt_atTop 0] with x hx using (tilt_damping_error hx (h0 x) (h1 x)).1
  · filter_upwards [eventually_gt_atTop 0] with x hx using (tilt_damping_error hx (h0 x) (h1 x)).2


/-- For 0≤ε≤π/2, the two limiting regimes may equivalently be tested with ε in the logarithmic
gap. -/
theorem tilt_angle_thresholds {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi/2) :
    (Tendsto (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x))))) atTop (𝓝 0) ↔
      Tendsto (fun x => Real.log x - 2 * (x * ε x)) atTop atBot) ∧
    (Tendsto (fun x => x * Real.exp (-(2 * (x * Real.sin (ε x))))) atTop atTop ↔
      Tendsto (fun x => Real.log x - 2 * (x * ε x)) atTop atTop) := by
  let A (x : ℝ) := x * Real.exp (-(2 * (x * Real.sin (ε x))))
  let B (x : ℝ) := x * Real.exp (-(2 * (x * ε x)))
  have hd : Tendsto (fun x => A x - B x) atTop (𝓝 0) := tilt_linear_damping_error h0 h1
  have he : B =ᶠ[atTop] fun x => Real.exp (Real.log x - 2*(x*ε x)) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [B]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx]
  have hsmall : Tendsto A atTop (𝓝 0) ↔ Tendsto B atTop (𝓝 0) :=
    ⟨fun h => by simpa using h.sub hd, fun h => by simpa using hd.add h⟩
  have hlarge : Tendsto A atTop atTop ↔ Tendsto B atTop atTop := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa only [neg_sub, add_sub_cancel] using h.atTop_add hd.neg
    · simpa only [add_sub_cancel] using h.atTop_add hd
  refine ⟨hsmall.trans ?_, hlarge.trans ?_⟩ <;> rw [tendsto_congr' he]
  · exact Real.tendsto_exp_comp_nhds_zero
  · exact Real.tendsto_exp_comp_atTop

end Scale

section RootCriterion

open Filter Topology T001_97 T001_102 T001_130 T001_138 T001_148

/-- For nonzero y and q at a direct root, take 0≤ε≤π/2 tending to zero. A finite full-half-line
limit with eventually nonzero denominator exists iff the logarithmic gap tends to one of the
two infinities. -/
theorem tilt_density_root_iff {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x)
    (h1 : ∀ x, ε x ≤ Real.pi / 2) (he : Tendsto ε atTop (𝓝 0)) {N : ℕ} {q y : ℂ}
    (hq : q ≠ 0) (hy : y ≠ 0) (hD : dirichletSum N q = 0) (L : ℂ) :
    ((∀ᶠ x in atTop, shiftSum N q 0 (tilted x (ε x)) ≠ 0) ∧
      Tendsto (fun x => cutoffDensity N y q (tilted x (ε x))) atTop (𝓝 L)) ↔
    (Tendsto (fun x => Real.log x - 2 * (x * ε x)) atTop atBot ∧
      L = cutoffVolumeLimit y q N) ∨
    (Tendsto (fun x => Real.log x - 2 * (x * ε x)) atTop atTop ∧ L = -y) := by
  let w := fun x => tilted x (ε x)
  have e : (fun x => ‖w x * second (w x)‖) =ᶠ[atTop]
      fun x => x * Real.exp (-(2 * (x * Real.sin (ε x)))) := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    simp [w, norm_second, norm_tilted hx, tilted_re]
  obtain ⟨hsmall, hlarge⟩ := tilt_angle_thresholds h0 h1
  constructor
  · rintro ⟨hne, ht⟩
    have hl : Tendsto (fun x => shiftSum N q (-1) (w x) / shiftSum N q 0 (w x)) atTop
        (𝓝 (L/y)) := (ht.div_const y).congr fun x => mul_div_cancel_left₀ _ hy
    rcases root_convergence_alternatives (tilted_tendsto h0 h1) (grazing he).1 (grazing he).2
        hq hD hne hl with ⟨b, hb⟩ | hinf
    · have hzero := tilt_phase_limit_zero h0 h1 he hb
      subst b
      have hs := hb.norm.congr' e
      rw [norm_zero] at hs
      exact Or.inl ⟨hsmall.mp hs, tendsto_nhds_unique ht
        (tilt_density_strong_root h0 h1 he hq hD hs).2⟩
    · have hs := hinf.congr' e
      exact Or.inr ⟨hlarge.mp hs, tendsto_nhds_unique ht
        (tilt_density_weak_root h0 h1 he hq hD hs).2⟩
  · rintro (⟨hs, rfl⟩ | ⟨hs, rfl⟩)
    · exact tilt_density_strong_root h0 h1 he hq hD (hsmall.mpr hs)
    · exact tilt_density_weak_root h0 h1 he hq hD (hlarge.mpr hs)

end RootCriterion


section Comparison

open Filter Topology T001_92

/-- At equal positive activities the unconditioned relative variance of the first count is 1/t.
For t → +∞, its conditioned relative variance multiplied by t tends to 1/2 if and only if
the integer charge sequence satisfies d/t → 0. -/
theorem scaled_relative_variance_comparison (d : ℕ → ℤ) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) :
    (∀ᶠ n in atTop, linearMean (t n) (t n) 1 0 ≠ 0 ∧
      (t n : ℂ) * linearCovariance (t n) (t n) 1 0 1 0 / linearMean (t n) (t n) 1 0 ^ 2 = 1) ∧
    (Tendsto (fun n => t n * relVar (d n) (t n)) atTop (𝓝 (1/2)) ↔
      Tendsto (fun n => (d n : ℝ) / t n) atTop (𝓝 0)) := by
  refine ⟨?_, T001_100.fixed_law_iff d ht⟩
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  have hc : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  simp [linearMean_eq, linearCovariance_eq, hc, sq]

end Comparison

section Classification

open Filter Topology T001_97 T001_102 T001_130 T001_148

/-- Fix N and nonzero y and q. For an eventually nonnegative tilt tending to zero, the theorem
classifies finite limits on the full half-line with an eventually nonzero denominator. At a
direct zero the sign of divergence of log(x) − 2x ε(x) determines the limit. -/
theorem tilted_density_classification {ε : ℝ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (hpos : ∀ᶠ x in atTop, 0 ≤ ε x)
    {N : ℕ} {q y : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (L : ℂ) :
    ((∀ᶠ x in atTop, shiftSum N q 0 (tilted x (ε x)) ≠ 0) ∧
      Tendsto (fun x => cutoffDensity N y q (tilted x (ε x))) atTop (𝓝 L)) ↔
    (if dirichletSum N q = 0 then
      (Tendsto (fun x => Real.log x - 2 * (x * ε x)) atTop atBot ∧ L = cutoffVolumeLimit y q N) ∨
      (Tendsto (fun x => Real.log x - 2 * (x * ε x)) atTop atTop ∧ L = -y)
    else if dirichletSum N (-q) = 0 then L = y
    else Tendsto (fun x => x * ε x) atTop atTop ∧ L = y) := by
  let e (x : ℝ) := min (Real.pi / 2) (max 0 (ε x))
  have h0 (x : ℝ) : 0 ≤ e x := le_min (by positivity) (le_max_left _ _)
  have h1 (x : ℝ) : e x ≤ Real.pi / 2 := min_le_left _ _
  have eqtail : ε =ᶠ[atTop] e := by
    filter_upwards [hpos, he.eventually_le_const (by positivity : 0 < Real.pi/2)] with x hx hx'
    simp [e, max_eq_right hx, min_eq_right hx']
  have he' := he.congr' eqtail
  have hu : (fun x => x * ε x) =ᶠ[atTop] fun x => x * e x := by
    filter_upwards [eqtail] with x hx using congrArg (x * ·) hx
  have hg : (fun x => Real.log x - 2*(x*ε x)) =ᶠ[atTop] fun x => Real.log x - 2*(x*e x) := by
    filter_upwards [eqtail] with x hx using congrArg (fun a => Real.log x - 2*(x*a)) hx
  have hd : (fun x => cutoffDensity N y q (tilted x (ε x))) =ᶠ[atTop]
      fun x => cutoffDensity N y q (tilted x (e x)) := by
    filter_upwards [eqtail] with x hx using congrArg (fun a => cutoffDensity N y q (tilted x a)) hx
  have hn : (∀ᶠ x in atTop, shiftSum N q 0 (tilted x (ε x)) ≠ 0) ↔
      ∀ᶠ x in atTop, shiftSum N q 0 (tilted x (e x)) ≠ 0 := eventually_congr
    (eqtail.mono fun x hx => by rw [hx])
  rw [hn, tendsto_congr' hd, tendsto_congr' hu, tendsto_congr' hg, tendsto_congr' hg]
  split_ifs with hD hQ
  · exact tilt_density_root_iff h0 h1 he' hq hy hD L
  · obtain ⟨hn', hl⟩ := tilt_density_mirrored_root h0 h1 (y := y) hq hQ
    exact ⟨fun h => tendsto_nhds_unique h.2 hl, fun h => ⟨hn', h ▸ hl⟩⟩
  · exact tilt_density_regular_iff h0 h1 hq hy hD hQ L

end Classification

/-! ## Literature provenance -/

def gas_covariance_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_155.gas_covariance"
  kind := .extension
  source := { inspireKey := "Ai:2020ptm", arxivEprint := "2001.07152v5",
              file := "CPlimits.tex", lineStart := 1385, lineEnd := 1393,
              latexLabel := some "eq:ZNf" }
  assumptions := ["Ai:2020ptm#ASSUMP-01"]
  validityLimits := ["Ai:2020ptm#LIMIT-01"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def tilted_density_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_155.tilted_density_classification"
  kind := .extension
  source := { inspireKey := "Ai:2020ptm", arxivEprint := "2001.07152v5",
              file := "CPlimits.tex", lineStart := 2176, lineEnd := 2187,
              latexLabel := some "eq:deltanav" }
  assumptions := ["Ai:2020ptm#ASSUMP-01"]
  validityLimits := ["Ai:2020ptm#LIMIT-01"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_155
