/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_130
import LeanHEP.Topics.StrongCP.Extensions.T001_100

/-!
# Multi-flavour dilute-gas sector weights and densities

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L1385–1393 (EQ-06) and
L2176–2187 (EQ-19). The factorial weights are the input to the calculation.
Here `s` is the sum of the two real angles and `w = y V` is the complex activity.

The model uses ASSUMP-01 in the dilute-gas regime of LIMIT-01. The results start from the
explicit pair weight. In the fluctuation observable the insertion is bilinear and its square root is the principal
complex power.

Signed by @arossia94 | gpt-6.2-astra | ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_148

noncomputable section

open Filter Topology
open T001_92 (instantonPair instantonPair_sub)
open T001_97 (besselIC dirichletSum dirichletSum_eq_zero_iff)
open T001_102 (shiftSum)

open LeanHEP.Topics.StrongCP.Extensions.T001_102
  (hasSum_exp_series hasSum_exp_moment hasSum_prod_mul)

/-! ## Factorial series and normalized moments -/

/-- Joint unnormalized weight for the two occupation numbers. -/
def pairWeight (u v : ℂ) (p : ℕ × ℕ) : ℂ :=
  (u ^ p.1 / (p.1.factorial : ℂ)) * (v ^ p.2 / (p.2.factorial : ℂ))

def partition (u v : ℂ) : ℂ := ∑' p, pairWeight u v p

def expectation (u v : ℂ) (f : ℕ × ℕ → ℂ) : ℂ :=
  (∑' p, f p * pairWeight u v p) / partition u v

def meanN (u v : ℂ) : ℂ := expectation u v fun p => p.1
def meanAnti (u v : ℂ) : ℂ := expectation u v fun p => p.2
def meanDifference (u v : ℂ) : ℂ := expectation u v fun p => (p.1 : ℂ) - p.2

/-- Bilinear centered moment appearing under the square root in the fluctuation. -/
def varianceN (u v : ℂ) : ℂ := expectation u v fun p => ((p.1 : ℂ) - meanN u v) ^ 2

/-- The complex power with exponent 1/2 selects the principal square root. -/
def relativeFluctuation (u v : ℂ) : ℂ := (varianceN u v) ^ ((2 : ℂ)⁻¹) / meanN u v

theorem hasSum_pairWeight (u v : ℂ) : HasSum (pairWeight u v) (Complex.exp (u + v)) := by
  unfold pairWeight
  simpa only [Complex.exp_add] using
    hasSum_prod_mul (hasSum_exp_series u) (hasSum_exp_series v)

theorem partition_eq (u v : ℂ) : partition u v = Complex.exp (u + v) :=
  (hasSum_pairWeight u v).tsum_eq

theorem partition_ne_zero (u v : ℂ) : partition u v ≠ 0 := by
  rw [partition_eq]
  exact Complex.exp_ne_zero _

private lemma expectation_eq {u v a : ℂ} {f : ℕ × ℕ → ℂ}
    (h : HasSum (fun p => f p * pairWeight u v p) (a * Complex.exp (u + v))) :
    expectation u v f = a := by
  rw [expectation, h.tsum_eq, partition_eq, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

lemma hasSum_firstNumerator (u v : ℂ) :
    HasSum (fun p : ℕ × ℕ => (p.1 : ℂ) * pairWeight u v p) (u * Complex.exp (u + v)) := by
  simpa only [pairWeight, Complex.exp_add, mul_assoc] using
    hasSum_prod_mul (hasSum_exp_moment u) (hasSum_exp_series v)

lemma hasSum_antiNumerator (u v : ℂ) :
    HasSum (fun p : ℕ × ℕ => (p.2 : ℂ) * pairWeight u v p) (v * Complex.exp (u + v)) := by
  simpa only [pairWeight, Complex.exp_add, mul_left_comm, mul_assoc, mul_comm] using
    hasSum_prod_mul (hasSum_exp_series u) (hasSum_exp_moment v)

theorem meanN_eq (u v : ℂ) : meanN u v = u := expectation_eq (hasSum_firstNumerator u v)

theorem meanAnti_eq (u v : ℂ) : meanAnti u v = v := expectation_eq (hasSum_antiNumerator u v)

theorem meanDifference_eq (u v : ℂ) : meanDifference u v = u - v := by
  apply expectation_eq
  simpa only [sub_mul, Pi.sub_apply] using (hasSum_firstNumerator u v).sub (hasSum_antiNumerator u v)

/-- The second falling-factorial moment follows from a shift of the first moment. -/
private lemma hasSum_exp_factorialMoment (u : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) * (n - 1 : ℂ) * (u ^ n / (n.factorial : ℂ)))
      (u ^ 2 * Complex.exp u) := by
  let f := fun n : ℕ => (n : ℂ) * (n - 1 : ℂ) * (u ^ n / (n.factorial : ℂ))
  have hs : HasSum (fun n : ℕ => f (n + 1)) (u ^ 2 * Complex.exp u) := by
    rw [sq, mul_assoc]
    refine ((hasSum_exp_moment u).mul_left u).congr_fun fun k => ?_
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    field_simp
  simpa [f] using (hasSum_nat_add_iff (f := f) 1).1 hs

theorem varianceN_eq (u v : ℂ) : varianceN u v = u := by
  unfold varianceN
  rw [meanN_eq]
  apply expectation_eq
  have hf := hasSum_prod_mul (hasSum_exp_factorialMoment u) (hasSum_exp_series v)
  have hc := (hf.add ((hasSum_firstNumerator u v).mul_left (1 - 2 * u))).add
    ((hasSum_pairWeight u v).mul_left (u ^ 2))
  convert hc using 1
  · funext p
    simp only [pairWeight]
    ring
  · rw [Complex.exp_add]
    ring

theorem relativeFluctuation_eq {u : ℂ} (v : ℂ) (hu : u ≠ 0) :
    relativeFluctuation u v = 1 / u ^ ((2 : ℂ)⁻¹) := by
  have hs : (u ^ ((2 : ℂ)⁻¹)) ^ (2 : ℕ) = u := Complex.cpow_ofNat_inv_pow u 2
  have hn : u ^ ((2 : ℂ)⁻¹) ≠ 0 := (Complex.cpow_ne_zero_iff.mpr (Or.inl hu))
  rw [relativeFluctuation, varianceN_eq, meanN_eq, div_eq_div_iff hu hn, one_mul, ← sq, hs]

theorem norm_relativeFluctuation {u : ℂ} (v : ℂ) (hu : u ≠ 0) :
    ‖relativeFluctuation u v‖ = 1 / Real.sqrt ‖u‖ := by
  have hs : (u ^ ((2 : ℂ)⁻¹)) ^ (2 : ℕ) = u := Complex.cpow_ofNat_inv_pow u 2
  have he : ‖u ^ ((2 : ℂ)⁻¹)‖ = Real.sqrt ‖u‖ := by
    have h := congrArg norm hs
    rw [norm_pow] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  rw [relativeFluctuation_eq v hu, norm_div, norm_one, he]

/-! ## Flavour parity and fixed charge -/

/-- The phase per unit of signed charge, with `s = alphabar + theta`. -/
def phase (f : ℕ) (s : ℝ) : ℂ := (-1 : ℂ) ^ f * Complex.exp (Complex.I * s)

lemma phase_ne_zero (f : ℕ) (s : ℝ) : phase f s ≠ 0 := by
  unfold phase
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)

lemma phase_inv (f : ℕ) (s : ℝ) :
    (phase f s)⁻¹ = (-1 : ℂ) ^ f * Complex.exp (-(Complex.I * s)) := by
  simp [phase, ← inv_pow, ← Complex.exp_neg, mul_comm]

lemma phase_even {f : ℕ} (hf : Even f) (s : ℝ) :
    phase f s = Complex.exp (Complex.I * s) := by simp [phase, hf.neg_one_pow]

lemma phase_odd {f : ℕ} (hf : Odd f) (s : ℝ) :
    phase f s = -Complex.exp (Complex.I * s) := by simp [phase, hf.neg_one_pow]

lemma phase_as_angle (f : ℕ) (s : ℝ) :
    phase f s = Complex.exp (((s + f * Real.pi : ℝ) : ℂ) * Complex.I) := by
  unfold phase
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Weight of `p = (n, nbar)` in the input dilute gas of EQ-06. -/
def gasWeight (f : ℕ) (w : ℂ) (s : ℝ) (p : ℕ × ℕ) : ℂ :=
  w ^ (p.1 + p.2) / ((p.1.factorial : ℂ) * p.2.factorial) *
    (-1) ^ (f * (p.1 + p.2)) * Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * s)

theorem gasWeight_eq_pairWeight (f : ℕ) (w : ℂ) (s : ℝ) (p : ℕ × ℕ) :
    gasWeight f w s p = pairWeight (w * phase f s) (w * (phase f s)⁻¹) p := by
  have he : Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * s) =
      Complex.exp (Complex.I * s) ^ p.1 * Complex.exp (-(Complex.I * s)) ^ p.2 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    ring
  unfold gasWeight pairWeight
  rw [he, phase_inv]
  simp only [phase, pow_mul, pow_add, mul_pow, div_eq_mul_inv, mul_inv]
  ring

lemma pairWeight_charge (w : ℂ) {q : ℂ} (hq : q ≠ 0) (p : ℕ × ℕ) :
    pairWeight (w*q) (w*q⁻¹) p = q ^ ((p.1 : ℤ) - p.2) *
      (w ^ (p.1 + p.2) / ((p.1.factorial : ℂ) * p.2.factorial)) := by
  simp only [pairWeight, zpow_sub₀ hq, zpow_natCast, pow_add, mul_pow, inv_pow, div_eq_mul_inv,
    mul_inv]
  ring

lemma gasWeight_sector (f : ℕ) (w : ℂ) (s : ℝ) (d : ℤ) (k : ℕ) :
    gasWeight f w s (instantonPair d k) = (phase f s) ^ d *
      (w ^ ((instantonPair d k).1 + (instantonPair d k).2) /
      (((instantonPair d k).1.factorial : ℂ) * (instantonPair d k).2.factorial)) := by
  rw [gasWeight_eq_pairWeight, pairWeight_charge w (phase_ne_zero f s), instantonPair_sub]

/-- Fixed signed charge, parametrized bijectively by `instantonPair d` (T001-92). -/
theorem hasSum_sector (f : ℕ) (y V : ℂ) (s : ℝ) (d : ℤ) :
    HasSum (fun k => gasWeight f (y*V) s (instantonPair d k))
      ((phase f s) ^ d * besselIC d (2 * (y*V))) := by
  exact ((T001_102.hasSum_pair d (y*V)).mul_left ((phase f s) ^ d)).congr_fun
    fun k => gasWeight_sector f (y*V) s d k

lemma phase_add_inv (f : ℕ) (s : ℝ) :
    phase f s + (phase f s)⁻¹ = 2 * (-1 : ℂ)^f * (Real.cos s : ℂ) := by
  rw [phase_inv, phase, Complex.ofReal_cos, Complex.cos]
  rw [show (s : ℂ) * Complex.I = Complex.I * s by ring,
      show -(s : ℂ) * Complex.I = -(Complex.I * s) by ring]
  ring

/-- Unconditional summation of the sectors at finite complex volume. -/
theorem hasSum_sectors (f : ℕ) (y V : ℂ) (s : ℝ) :
    HasSum (fun d : ℤ => (phase f s)^d * besselIC d (2 * (y*V)))
      (Complex.exp (y*V * (2 * (-1 : ℂ)^f * (Real.cos s : ℂ)))) := by
  simpa only [phase_add_inv] using T001_102.hasSum_genFun (y*V) (phase_ne_zero f s)

/-- The partition function over the original pair of occupation numbers. -/
theorem hasSum_gasWeight (f : ℕ) (y V : ℂ) (s : ℝ) :
    HasSum (gasWeight f (y*V) s)
      (Complex.exp (y*V * (2 * (-1 : ℂ)^f * (Real.cos s : ℂ)))) := by
  have h := T001_102.hasSum_prod_mul (T001_102.hasSum_exp_series (y*V*phase f s))
    (T001_102.hasSum_exp_series (y*V*(phase f s)⁻¹))
  rw [← Complex.exp_add, ← mul_add, phase_add_inv] at h
  exact h.congr_fun fun p => gasWeight_eq_pairWeight f (y*V) s p

private lemma exp_angle_eq_one (s : ℝ) :
    Complex.exp ((s : ℂ) * Complex.I) = 1 ↔ ∃ k : ℤ, s = k * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  apply exists_congr
  intro k
  constructor
  · intro h
    apply Complex.ofReal_injective
    push_cast
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination h
  · intro h
    rw [h]
    push_cast
    ring

/-- At cutoff `N` the zeros are the shifted angles `s + fπ = 2πk/(2N+1)`, excluding
integer multiples of `2π`. Odd flavour count shifts the cancellation locus by `π`. -/
theorem cutoff_zero_iff (N f : ℕ) (s : ℝ) :
    dirichletSum N (phase f s) = 0 ↔
      (∃ k : ℤ, ((2*N+1 : ℕ) : ℝ) * (s + f*Real.pi) = k * (2*Real.pi)) ∧
      ¬ ∃ j : ℤ, s + f*Real.pi = j * (2*Real.pi) := by
  rw [dirichletSum_eq_zero_iff N (phase_ne_zero f s), phase_as_angle, ← Complex.exp_natCast_mul]
  have e (m : ℕ) (a : ℝ) : (m : ℂ) * ((a : ℂ) * Complex.I) = ((m * a : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, exp_angle_eq_one, ne_eq, exp_angle_eq_one]

lemma phase_charge (f : ℕ) (s : ℝ) (d : ℤ) :
    (phase f s)^d = ((-1 : ℂ)^f)^d * Complex.exp (Complex.I * d * s) := by
  rw [phase, mul_zpow, ← Complex.exp_intCast_mul]
  congr 2
  ring

/-- The factor of `n` lowers the Bessel index by one and preserves the sector phase. -/
theorem hasSum_sector_first (f : ℕ) (w : ℂ) (s : ℝ) (d : ℤ) :
    HasSum (fun k => ((instantonPair d k).1 : ℂ) * gasWeight f w s (instantonPair d k))
      ((phase f s)^d * (w * besselIC (d-1) (2*w))) := by
  refine ((T001_102.hasSum_pair_fst d w).mul_left ((phase f s)^d)).congr_fun fun k => ?_
  rw [gasWeight_sector]
  ring

/-- For `V ≠ 0` and `I_d(2yV) ≠ 0`, the sector partition function is nonzero and the
normalized first moment per volume equals `y I_{d-1}(2yV) / I_d(2yV)`. -/
theorem sector_density (f : ℕ) (y : ℂ) {V : ℂ} (hV : V ≠ 0) (s : ℝ) (d : ℤ)
    (hI : besselIC d (2*(y*V)) ≠ 0) :
    (∑' k, gasWeight f (y*V) s (instantonPair d k)) ≠ 0 ∧
    (∑' k, ((instantonPair d k).1 : ℂ) * gasWeight f (y*V) s (instantonPair d k)) /
      (∑' k, gasWeight f (y*V) s (instantonPair d k)) / V =
      y * (besselIC (d-1) (2*(y*V)) / besselIC d (2*(y*V))) := by
  rw [(hasSum_sector_first f (y*V) s d).tsum_eq, (hasSum_sector f y V s d).tsum_eq]
  have hq := zpow_ne_zero d (phase_ne_zero f s)
  refine ⟨mul_ne_zero hq hI, ?_⟩
  field_simp

/-- The cutoff partition function from the original pair weights. -/
def cutoffZ (N f : ℕ) (y V : ℂ) (s : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑' k, gasWeight f (y*V) s (instantonPair d k)

/-- Unnormalized first moment with the same symmetric cutoff. -/
def cutoffFirst (N f : ℕ) (y V : ℂ) (s : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑' k,
    ((instantonPair d k).1 : ℂ) * gasWeight f (y*V) s (instantonPair d k)

lemma cutoffZ_eq (N f : ℕ) (y V : ℂ) (s : ℝ) :
    cutoffZ N f y V s = shiftSum N (phase f s) 0 (2*(y*V)) := by
  simp only [cutoffZ, (hasSum_sector f y V s _).tsum_eq, shiftSum, add_zero]

lemma cutoffFirst_eq (N f : ℕ) (y V : ℂ) (s : ℝ) :
    cutoffFirst N f y V s = y*V * shiftSum N (phase f s) (-1) (2*(y*V)) := by
  simp only [cutoffFirst, (hasSum_sector_first f (y*V) s _).tsum_eq, shiftSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [sub_eq_add_neg]
  ring

/-- Finite-cutoff density wherever the volume and truncated partition function are nonzero. -/
theorem cutoff_density_from_weights (N f : ℕ) (y : ℂ) {V : ℂ} (s : ℝ)
    (hV : V ≠ 0) (hZ : shiftSum N (phase f s) 0 (2*(y*V)) ≠ 0) :
    cutoffZ N f y V s ≠ 0 ∧
    cutoffFirst N f y V s / cutoffZ N f y V s / V =
      y * (shiftSum N (phase f s) (-1) (2*(y*V)) / shiftSum N (phase f s) 0 (2*(y*V))) := by
  rw [cutoffFirst_eq, cutoffZ_eq]
  refine ⟨hZ, ?_⟩
  field_simp

private lemma tendsto_windows : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) fun z => ⟨z.natAbs, ?_⟩
  · exact Finset.Icc_subset_Icc (by omega) (by omega)
  · rw [Finset.mem_Icc]; omega

/-- At fixed `V ≠ 0` the cutoff partition function is eventually nonzero as `N → ∞`. The
density tends to `y q`, including at angles with a cancelling leading large-volume phase sum. -/
theorem tendsto_density_sum_first (f : ℕ) (y : ℂ) {V : ℂ} (hV : V ≠ 0) (s : ℝ) :
    (∀ᶠ N in atTop, cutoffZ N f y V s ≠ 0) ∧
    Tendsto (fun N => cutoffFirst N f y V s / cutoffZ N f y V s / V) atTop
      (𝓝 (y * phase f s)) := by
  let q := phase f s
  have hq : q ≠ 0 := phase_ne_zero f s
  let Z := Complex.exp (y*V * (q+q⁻¹))
  have hz : Z ≠ 0 := Complex.exp_ne_zero _
  have h0 : HasSum (fun d : ℤ => q^d * besselIC d (2*(y*V))) Z :=
    T001_102.hasSum_genFun (y*V) hq
  have h1 : HasSum (fun d : ℤ => q^d * besselIC (d-1) (2*(y*V))) (q*Z) := by
    refine (((Equiv.addRight (-1 : ℤ)).hasSum_iff.2 h0).mul_left q).congr_fun fun d => ?_
    have he : q ^ d = q * q ^ (d-1) := by
      conv_lhs => rw [show d = 1 + (d-1) by ring, zpow_add₀ hq, zpow_one]
    change q^d * _ = q * (q^(d-1) * _)
    rw [he, mul_assoc]
    simp [Equiv.coe_addRight, sub_eq_add_neg]
  have hzlim : Tendsto (fun N => cutoffZ N f y V s) atTop (𝓝 Z) := by
    simpa only [cutoffZ_eq, shiftSum, add_zero, q, Function.comp_def] using h0.comp tendsto_windows
  have hflim : Tendsto (fun N => cutoffFirst N f y V s) atTop (𝓝 (y*V*(q*Z))) := by
    simpa only [cutoffFirst_eq, shiftSum, sub_eq_add_neg, q, Function.comp_def] using
      (h1.comp tendsto_windows).const_mul (y*V)
  have he : y*V*(q*Z) / Z / V = y*q := by field_simp
  exact ⟨hzlim.eventually_ne hz, he ▸ ((hflim.div hzlim hz).div_const V)⟩

/-! ## Fixed-sector and volume-first comparisons -/

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_102

/-- With `z = 2yV`, nonzero volume and nonzero cutoff partition function, this quotient is
the symmetric finite-cutoff instanton density. Lean defines the quotient for every input. -/
def cutoffDensity (N : ℕ) (y q z : ℂ) : ℂ :=
  y * (shiftSum N q (-1) z / shiftSum N q 0 z)

/-- Candidate fixed-cutoff volume limit along rays of the Bessel argument in the open right
half-plane. At a cancelling cutoff it includes the first Bessel correction. -/
def cutoffVolumeLimit (y q : ℂ) (N : ℕ) : ℂ :=
  if dirichletSum N q = 0 then y * (1 - 2 * ((1 - q) / (1 + q))) else y

/-- For `q ≠ 0`, take `2yV` to infinity along a fixed ray with `|φ| < π/2`. The denominator
is eventually nonzero, including when the leading phase sum cancels. -/
theorem tendsto_cutoffDensity_of_ray (N : ℕ) (y : ℂ) {q : ℂ} (hq : q ≠ 0)
    {φ : ℝ} (hφ : |φ| < Real.pi / 2) {V : ℝ → ℂ} {ρ : ℝ → ℝ}
    (hρ : Tendsto ρ atTop atTop) (hV : ∀ x, 2 * (y * V x) = ray φ (ρ x)) :
    (∀ᶠ x in atTop, shiftSum N q 0 (2 * (y * V x)) ≠ 0) ∧
    Tendsto (fun x => cutoffDensity N y q (2 * (y * V x))) atTop (𝓝 (cutoffVolumeLimit y q N)) := by
  obtain ⟨hne, hlim⟩ := shiftSum_ratio_tendsto hφ N hq (-1)
  refine ⟨?_, ?_⟩
  · filter_upwards [hρ.eventually hne] with x hx
    rwa [hV]
  · have h := (hlim.comp hρ).const_mul y
    have e : y * (if dirichletSum N q = 0 then
        1 + 2 * ((-1 : ℤ) : ℂ) * ((1 - q) / (1 + q)) else 1) = cutoffVolumeLimit y q N := by
      unfold cutoffVolumeLimit
      split_ifs <;> push_cast <;> ring
    rw [e] at h
    exact h.congr fun x => by simp [cutoffDensity, hV]

/-- For `q ≠ 0` and `κ > 0`, take the real Euclidean volume to positive infinity at fixed cutoff. -/
theorem tendsto_cutoffDensity_euclidean (N : ℕ) {κ : ℝ} (hκ : 0 < κ) {q : ℂ} (hq : q ≠ 0) :
    (∀ᶠ x : ℝ in atTop, shiftSum N q 0 (2 * ((κ : ℂ) * x)) ≠ 0) ∧
    Tendsto (fun x : ℝ => cutoffDensity N κ q (2 * ((κ : ℂ) * x))) atTop
      (𝓝 (cutoffVolumeLimit κ q N)) := by
  refine tendsto_cutoffDensity_of_ray N κ hq (φ := 0) (V := fun x => (x : ℂ))
    (ρ := fun x => 2 * κ * x) (by simpa using by positivity)
    (tendsto_id.const_mul_atTop (by positivity)) fun x => ?_
  unfold ray
  push_cast
  simp
  ring

/-- At fixed cutoff and `q ≠ 0`, take coupling `iκ` with `κ > 0` and volume `x exp(-iε)`
with `0 < ε < π` fixed as `x → +∞`. -/
theorem tendsto_cutoffDensity_minkowski (N : ℕ) {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hεπ : ε < Real.pi) {q : ℂ} (hq : q ≠ 0) :
    (∀ᶠ x : ℝ in atTop,
      shiftSum N q 0 (2 * (Complex.I * κ * (x * Complex.exp (-(Complex.I * ε))))) ≠ 0) ∧
    Tendsto (fun x : ℝ => cutoffDensity N (Complex.I * κ) q
      (2 * (Complex.I * κ * (x * Complex.exp (-(Complex.I * ε)))))) atTop
      (𝓝 (cutoffVolumeLimit (Complex.I * κ) q N)) := by
  refine tendsto_cutoffDensity_of_ray N (Complex.I * κ) hq (φ := Real.pi / 2 - ε)
    (V := fun x => (x : ℂ) * Complex.exp (-(Complex.I * ε)))
    (ρ := fun x => 2 * κ * x) (abs_lt.2 ⟨by linarith, by linarith⟩)
    (tendsto_id.const_mul_atTop (by positivity)) fun x => ?_
  unfold ray
  rw [show Complex.I * ((Real.pi / 2 - ε : ℝ) : ℂ) =
    (Real.pi / 2 : ℂ) * Complex.I + -(Complex.I * ε) by push_cast; ring, Complex.exp_add,
    Complex.exp_pi_div_two_mul_I]
  push_cast
  ring

/-- For nonzero `y` and `q`, the volume-first value at a cancelling cutoff differs from `y`. -/
lemma cutoffVolumeLimit_ne_of_cancel {N : ℕ} {y q : ℂ} (hy : y ≠ 0) (hq : q ≠ 0)
    (hD : dirichletSum N q = 0) : cutoffVolumeLimit y q N ≠ y := by
  have hq1 := (moments_of_root hq hD).1
  have hne := ((dirichletSum_eq_zero_iff N hq).1 hD).2
  have hc : (1 - q) / (1 + q) ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 hne.symm) (by rwa [add_comm])
  intro he
  simp only [cutoffVolumeLimit, ite_eq_left hD] at he
  apply mul_ne_zero (mul_ne_zero hy (two_ne_zero : (2 : ℂ) ≠ 0)) hc
  linear_combination -he

/-- For nonzero `y` and `q`, the sequence of open right-half-plane ray volume limits
converges exactly when every cutoff is regular. Its limit is then `y`. -/
theorem cutoff_outer_tendsto_iff {q y : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) (L : ℂ) :
    Tendsto (cutoffVolumeLimit y q) atTop (𝓝 L) ↔
      (∀ N : ℕ, dirichletSum N q ≠ 0) ∧ L = y := by
  constructor
  · intro hL
    have hreg : ∀ N : ℕ, dirichletSum N q ≠ 0 := by
      intro N hD
      have ha : Tendsto (fun k : ℕ => N + k * (2 * N + 1)) atTop atTop :=
        tendsto_atTop_mono (fun k => by simp only [id]; nlinarith [Nat.zero_le (k * N)]) tendsto_id
      have e1 : L = cutoffVolumeLimit y q N := by
        refine tendsto_nhds_unique (hL.comp ha) (tendsto_const_nhds.congr fun k => ?_)
        simp [cutoffVolumeLimit, hD, (exceptional_recur hq hD k).1]
      have e2 : L = y := by
        refine tendsto_nhds_unique (hL.comp ((tendsto_add_atTop_nat 1).comp ha))
          (tendsto_const_nhds.congr fun k => ?_)
        simp [cutoffVolumeLimit, (exceptional_recur hq hD k).2]
      exact cutoffVolumeLimit_ne_of_cancel hy hq hD (e1.symm.trans e2)
    exact ⟨hreg, tendsto_nhds_unique hL (tendsto_const_nhds.congr fun N => by
      simp [cutoffVolumeLimit, hreg N])⟩
  · rintro ⟨hreg, rfl⟩
    exact tendsto_const_nhds.congr fun N => by simp [cutoffVolumeLimit, hreg N]

/-- For nonzero `y` and `q`, the open right-half-plane ray volume-first sequence converges
to the sum-first density exactly when `q = 1`. -/
theorem cutoff_orders_agree_iff {q y : ℂ} (hq : q ≠ 0) (hy : y ≠ 0) :
    Tendsto (cutoffVolumeLimit y q) atTop (𝓝 (y * q)) ↔ q = 1 := by
  rw [cutoff_outer_tendsto_iff hq hy]
  constructor
  · intro h
    exact mul_left_cancel₀ hy (h.2.trans (mul_one y).symm)
  · rintro rfl
    exact ⟨fun N hD => ((dirichletSum_eq_zero_iff N one_ne_zero).1 hD).2 rfl, mul_one y⟩

/-- At fixed charge the sector phase cancels. Along every fixed open right-half-plane ray
the adjacent-order density tends to the coupling. -/
theorem tendsto_fixedSector_density_of_ray (d : ℤ) (y : ℂ) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    {V : ℝ → ℂ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (hV : ∀ x, 2 * (y * V x) = ray φ (ρ x)) :
    (∀ᶠ x in atTop, besselIC d (2 * (y * V x)) ≠ 0) ∧
    Tendsto (fun x => y * (besselIC (d - 1) (2 * (y * V x)) / besselIC d (2 * (y * V x))))
      atTop (𝓝 y) := by
  obtain ⟨hne, hlim⟩ := besselIC_ratio_tendsto_one hφ d (-1)
  refine ⟨?_, ?_⟩
  · filter_upwards [hρ.eventually hne] with x hx
    rwa [hV]
  · have h := (hlim.comp hρ).const_mul y
    rw [mul_one] at h
    exact h.congr fun x => by simp [hV, ray, sub_eq_add_neg]

/-- At fixed charge the real-weight density is the inverse Bessel ratio used in T001-100,
multiplied by the coupling. Both the volume and the normalization are nonzero for positive input. -/
theorem fixedSector_density_eq {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) (d : ℤ) :
    T001_92.sectorZ d (κ * V) ≠ 0 ∧
    T001_92.meanInstanton d (κ * V) / V = κ / T001_100.ratio d (κ * V) := by
  have ht := mul_pos hκ hV
  refine ⟨?_, ?_⟩
  · rw [T001_92.sectorZ_eq_besselI]
    exact (T001_92.besselI_pos d (by positivity)).ne'
  · rw [T001_92.meanInstanton_eq]
    unfold T001_100.ratio T001_92.besselRatio
    have hnum := (T001_92.besselI_pos (d - 1) (show 0 < 2 * (κ * V) by positivity)).ne'
    have hden := (T001_92.besselI_pos d (show 0 < 2 * (κ * V) by positivity)).ne'
    field_simp

/-- At positive real coupling and volume, equality of the full density with the real fixed-sector
density selects the inverse adjacent-order Bessel ratio. -/
theorem fixedSector_sumFirst_agree_iff {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) (d : ℤ) (q : ℂ) :
    (κ : ℂ) * q = ((T001_92.meanInstanton d (κ * V) / V : ℝ) : ℂ) ↔
      q = ((T001_100.ratio d (κ * V) : ℂ))⁻¹ := by
  rw [(fixedSector_density_eq hκ hV d).2, Complex.ofReal_div, div_eq_mul_inv]
  exact mul_right_inj' (Complex.ofReal_ne_zero.mpr hκ.ne')

/-- For fixed charge and `κ > 0`, the real fixed-sector density tends to `κ` as
`V → +∞`, the regular volume-first value. -/
theorem tendsto_fixedSector_density {κ : ℝ} (hκ : 0 < κ) (d : ℤ) :
    Tendsto (fun V : ℝ => ((T001_92.meanInstanton d (κ * V) / V : ℝ) : ℂ)) atTop (𝓝 (κ : ℂ)) := by
  have hz : |(0 : ℝ)| < Real.pi / 2 := by simpa using by positivity
  have hscale : Tendsto (fun V : ℝ => 2 * κ * V) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have h := (((besselIC_ratio_tendsto_one hz d (-1)).2.comp hscale).const_mul (κ : ℂ))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  rw [(fixedSector_density_eq hκ hV d).2]
  simp [besselIC_ofReal, T001_100.ratio, T001_92.besselRatio,
    sub_eq_add_neg, mul_assoc, div_eq_mul_inv]

/-- At positive real Bessel argument the adjacent-order ratio crosses one strictly between
charges zero and one. -/
theorem fixedSector_ratio_order (d : ℤ) {t : ℝ} (ht : 0 < t) :
    (d ≤ 0 → 1 < T001_100.ratio d t) ∧ (1 ≤ d → T001_100.ratio d t < 1) := by
  have ha : StrictAnti (fun k : ℤ => T001_100.ratio k t) := by
    apply strictAnti_int_of_succ_lt
    intro k
    have hg := T001_100.gap_pos k ht
    rw [T001_100.gap_eq k ht] at hg
    exact sub_pos.mp (pos_of_mul_pos_right hg ht.le)
  have he : T001_100.ratio 0 t = (T001_100.ratio 1 t)⁻¹ := by
    simp [T001_100.ratio, T001_92.besselRatio, SmallVolumeConverse.besselI_neg]
  have h10 : T001_100.ratio 1 t < T001_100.ratio 0 t := ha (by decide : (0 : ℤ) < 1)
  have h1 : T001_100.ratio 1 t < 1 := by
    by_contra! h
    rw [he] at h10
    exact (not_lt_of_ge h) (h10.trans_le ((inv_le_one₀ (T001_100.ratio_pos 1 ht)).2 h))
  have h0 : 1 < T001_100.ratio 0 t := he ▸ (one_lt_inv₀ (T001_100.ratio_pos 1 ht)).2 h1
  exact ⟨fun hd => h0.trans_le (ha.antitone hd), fun hd => (ha.antitone hd).trans_lt h1⟩

/-- At every finite positive real volume and coupling and every charge, a unit sector phase
gives a sum-first density different from the fixed-sector density. -/
theorem fixedSector_sumFirst_ne_of_norm_one {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V)
    (d : ℤ) {q : ℂ} (hq : ‖q‖ = 1) :
    (κ : ℂ) * q ≠ ((T001_92.meanInstanton d (κ * V) / V : ℝ) : ℂ) := by
  intro h
  have ht := mul_pos hκ hV
  rw [(fixedSector_sumFirst_agree_iff hκ hV d q).1 h, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (T001_100.ratio_pos d ht).le, inv_eq_one] at hq
  obtain ⟨hneg, hpos⟩ := fixedSector_ratio_order d ht
  by_cases hd : d ≤ 0
  · exact (hneg hd).ne' hq
  · exact (hpos (by omega)).ne hq

/-! ## Observables with all sectors included at finite volume -/

/-- Normalized insertion for an observable with summable weighted numerator. For arbitrary
insertions the definition uses the total infinite sum of Mathlib. -/
def gasMean (f : ℕ) (y V : ℂ) (s : ℝ) (A : ℕ × ℕ → ℂ) : ℂ :=
  expectation (y*V*phase f s) (y*V*(phase f s)⁻¹) A

lemma gasMean_eq_weights (f : ℕ) (y V : ℂ) (s : ℝ) (A : ℕ × ℕ → ℂ) :
    gasMean f y V s A = (∑' p, A p * gasWeight f (y*V) s p) / ∑' p, gasWeight f (y*V) s p := by
  simp only [gasMean, expectation, partition, gasWeight_eq_pairWeight]

/-- At nonzero complex volume, the particle, antiparticle and signed charge densities.
For real coupling the first entry gives L2186 with `s = alphabar + theta`. -/
theorem sumFirst_densities (f : ℕ) (y : ℂ) {V : ℂ} (hV : V ≠ 0) (s : ℝ) :
    gasMean f y V s (fun p => p.1) / V = y * phase f s ∧
    gasMean f y V s (fun p => p.2) / V = y * (phase f s)⁻¹ ∧
    gasMean f y V s (fun p => (p.1 : ℂ) - p.2) / V = y * (phase f s - (phase f s)⁻¹) := by
  let u := y*V*phase f s
  let v := y*V*(phase f s)⁻¹
  change meanN u v / V = _ ∧ meanAnti u v / V = _ ∧ meanDifference u v / V = _
  rw [meanN_eq, meanAnti_eq, meanDifference_eq]
  dsimp only [u, v]
  constructor
  · field_simp
  constructor <;> field_simp

/-- At `V ≠ 0`, replacing real coupling `κ` by `iκ` multiplies the sum-first particle
density by `i`. -/
theorem density_real_and_imaginary (f : ℕ) (κ : ℝ) {V : ℂ} (hV : V ≠ 0) (s : ℝ) :
    gasMean f κ V s (fun p => p.1) / V =
      (-1 : ℂ)^f * κ * Complex.exp (Complex.I * s) ∧
    gasMean f (Complex.I*κ) V s (fun p => p.1) / V =
      Complex.I * ((-1 : ℂ)^f * κ * Complex.exp (Complex.I * s)) := by
  rw [(sumFirst_densities f κ hV s).1, (sumFirst_densities f (Complex.I*κ) hV s).1, phase]
  constructor <;> ring

lemma norm_phase (f : ℕ) (s : ℝ) : ‖phase f s‖ = 1 := by
  rw [phase_as_angle, Complex.norm_exp_ofReal_mul_I]

/-- The full partition function never vanishes. The mean in the relative fluctuation
vanishes precisely at zero activity or zero volume. -/
theorem fluctuation_domain (f : ℕ) (y V : ℂ) (s : ℝ) :
    (∑' p, gasWeight f (y*V) s p) ≠ 0 ∧
    (gasMean f y V s (fun p => p.1) ≠ 0 ↔ y ≠ 0 ∧ V ≠ 0) := by
  refine ⟨(hasSum_gasWeight f y V s).tsum_eq ▸ Complex.exp_ne_zero _, ?_⟩
  change meanN _ _ ≠ 0 ↔ _
  simp [meanN_eq, phase_ne_zero]

/-- For nonzero `y` and `V` the relative fluctuation uses the principal complex square root
of the bilinear centered moment. Its magnitude is independent of angle and flavour count. -/
theorem sumFirst_fluctuation (f : ℕ) {y V : ℂ} (hy : y ≠ 0) (hV : V ≠ 0) (s : ℝ) :
    let u := y*V*phase f s
    let v := y*V*(phase f s)⁻¹
    varianceN u v = u ∧ relativeFluctuation u v = 1 / u ^ ((2 : ℂ)⁻¹) ∧
      ‖relativeFluctuation u v‖ = 1 / Real.sqrt ‖y*V‖ := by
  dsimp only
  have hu := mul_ne_zero (mul_ne_zero hy hV) (phase_ne_zero f s)
  refine ⟨varianceN_eq _ _, relativeFluctuation_eq _ hu, ?_⟩
  rw [norm_relativeFluctuation _ hu, norm_mul (y*V), norm_phase, mul_one]

/-! ## Unrotated imaginary argument -/

open T001_130

/-- The normalization common to all shifted sums on the positive imaginary axis. -/
def axisScale (x : ℝ) : ℂ :=
  Real.pi * Complex.exp (-(Complex.I * x)) / root (Complex.I * x)

private lemma axis_mode (d : ℤ) :
    Tendsto (fun x : ℝ => axisScale x * besselIC d (Complex.I * x) -
      (1 + (-1 : ℂ) ^ d * second (Complex.I * x))) atTop (𝓝 0) := by
  have h := path_scaled (ε := fun _ => 0) (fun _ => le_rfl) (fun _ => by positivity) d.natAbs
  simp only [tilted, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h
  have hs : (-1 : ℂ) ^ d.natAbs = (-1 : ℂ) ^ d := by
    rcases d with d | d <;> simp [← inv_pow]
  refine h.congr fun x => ?_
  rw [hs, besselIC_natAbs d, scaled, axisScale]
  ring

/-- The two endpoint contributions have coefficients `D_N(q)` and
`(-1)^σ D_N(-q)` on the unrotated imaginary axis. -/
theorem axis_shiftSum_error (N : ℕ) (q : ℂ) (σ : ℤ) :
    Tendsto (fun x : ℝ => axisScale x * shiftSum N q σ (Complex.I * x) -
      (dirichletSum N q + (-1 : ℂ) ^ σ * dirichletSum N (-q) * second (Complex.I * x)))
      atTop (𝓝 0) := by
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have he (d : ℤ) (_ : d ∈ S) := (axis_mode (d + σ)).const_mul (q ^ d)
  have h := tendsto_sum_finset S _ _ he
  simp only [mul_zero, Finset.sum_const_zero] at h
  refine h.congr fun x => ?_
  unfold dirichletSum shiftSum
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← neg_one_mul q, mul_zpow]
  ring

/-- Sample the large-volume limit at phases separated by one period in the volume. -/
private lemma axis_sample (N : ℕ) (q : ℂ) (σ : ℤ) (a : ℝ) :
    Tendsto (fun k : ℕ => axisScale (k * Real.pi + a) *
      shiftSum N q σ (Complex.I * ((k * Real.pi + a : ℝ) : ℂ))) atTop
      (𝓝 (dirichletSum N q + (-1 : ℂ) ^ σ * dirichletSum N (-q) * second (Complex.I * a))) := by
  have h := (axis_shiftSum_error N q σ).comp (seq_tendsto a)
  have e (k : ℕ) : second (Complex.I * ((k * Real.pi + a : ℝ) : ℂ)) = second (Complex.I * a) := by
    unfold second
    rw [show -(2 * (Complex.I * ((k * Real.pi + a : ℝ) : ℂ))) =
      -(2 * ((k * Real.pi : ℝ) : ℂ)) * Complex.I + -(2 * (Complex.I * a)) by push_cast; ring,
      Complex.exp_add, exp_kpi, one_mul]
  simp only [Function.comp_def, e] at h
  simpa only [zero_add, sub_add_cancel] using h.add_const
    (dirichletSum N q + (-1 : ℂ) ^ σ * dirichletSum N (-q) * second (Complex.I * a))

/-- The large-volume filter on the domain of the fixed-cutoff normalized sum. -/
def regularCutoffAxis (N : ℕ) (q : ℂ) : Filter ℝ :=
  atTop ⊓ 𝓟 {x : ℝ | shiftSum N q 0 (Complex.I * x) ≠ 0}

/-- Every phase with nonvanishing leading denominator fixes the candidate limit. -/
private lemma axis_limit_at_phase (N : ℕ) (q L : ℂ) (a : ℝ)
    (hL : Tendsto (fun x : ℝ => shiftSum N q (-1) (Complex.I * x) /
      shiftSum N q 0 (Complex.I * x)) (regularCutoffAxis N q) (𝓝 L))
    (ha : dirichletSum N q + dirichletSum N (-q) * second (Complex.I * a) ≠ 0) :
    dirichletSum N q - dirichletSum N (-q) * second (Complex.I * a) =
      L * (dirichletSum N q + dirichletSum N (-q) * second (Complex.I * a)) := by
  let X (k : ℕ) : ℝ := k * Real.pi + a
  have h0 := axis_sample N q 0 a
  have h1 := axis_sample N q (-1) a
  simp only [zpow_zero, one_mul] at h0
  simp only [zpow_neg_one, inv_neg, inv_one, neg_mul, one_mul, ← sub_eq_add_neg] at h1
  have ev : ∀ᶠ k : ℕ in atTop, shiftSum N q 0 (Complex.I * (X k : ℂ)) ≠ 0 :=
    (h0.eventually_ne ha).mono fun k hk => (mul_ne_zero_iff.mp hk).2
  have hx : Tendsto X atTop (regularCutoffAxis N q) :=
    tendsto_inf.mpr ⟨seq_tendsto a, tendsto_principal.mpr ev⟩
  apply tendsto_nhds_unique h1
  refine ((hL.comp hx).mul h0).congr' ?_
  filter_upwards [ev] with k hk
  dsimp only [Function.comp_apply, X] at *
  field_simp

/-- With both endpoint coefficients nonzero, the unrotated cutoff ratio has no limit,
even after restricting to volumes at which the denominator is nonzero. -/
theorem axis_cutoff_no_limit (N : ℕ) (q : ℂ)
    (hA : dirichletSum N q ≠ 0) (hB : dirichletSum N (-q) ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (fun x : ℝ => shiftSum N q (-1) (Complex.I * x) /
      shiftSum N q 0 (Complex.I * x)) (regularCutoffAxis N q) (𝓝 L) := by
  rintro ⟨L, hL⟩
  let A := dirichletSum N q
  let B := dirichletSum N (-q)
  let t (a : ℝ) := second (Complex.I * a)
  have f (a : ℝ) (ha : A + B * t a ≠ 0) :
      A - B * t a = L * (A + B * t a) := axis_limit_at_phase N q L a hL ha
  have bad {a b : ℝ} (ht : t a ≠ t b) (ha : A + B * t a = 0) : A + B * t b ≠ 0 := by
    intro hb
    apply ht
    apply mul_left_cancel₀ hB
    linear_combination ha - hb
  have pair {a b : ℝ} (ht : t a ≠ t b) (ha : A + B * t a ≠ 0) (hb : A + B * t b ≠ 0) :
      False := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hA) hB)
      (sub_ne_zero.mpr ht)
    change 2 * A * B * (t a - t b) = 0
    linear_combination (A + B * t a) * f b hb - (A + B * t b) * f a ha
  have t0 : t 0 = Complex.I := by simp [t, second]
  have th : t (Real.pi / 2) = -Complex.I := by
    dsimp [t, second]
    rw [show -(2 * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -(Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp
  have tq : t (Real.pi / 4) = 1 := by
    dsimp [t, second]
    rw [show -(2 * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = -Real.pi / 2 * Complex.I
      by push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]
    simp
  have u : t 0 ≠ t (Real.pi / 2) := by
    rw [t0, th]
    intro h
    have hh := congrArg Complex.im h
    norm_num at hh
  have v : t 0 ≠ t (Real.pi / 4) := by
    rw [t0, tq]
    intro h
    have hh := congrArg Complex.im h
    norm_num at hh
  have w : t (Real.pi / 2) ≠ t (Real.pi / 4) := by
    rw [th, tq]
    intro h
    have hh := congrArg Complex.im h
    norm_num at hh
  by_cases a : A + B * t 0 = 0
  · exact pair w (bad u a) (bad v a)
  by_cases b : A + B * t (Real.pi / 2) = 0
  · exact pair v a (bad w b)
  exact pair u a b

private lemma axis_cancel_scale {N : ℕ} {q : ℂ} {s : ℝ → ℂ} {U V : ℂ} (hU : U ≠ 0)
    (hu : Tendsto (fun x : ℝ => s x * shiftSum N q 0 (Complex.I * x)) atTop (𝓝 U))
    (hv : Tendsto (fun x : ℝ => s x * shiftSum N q (-1) (Complex.I * x)) atTop (𝓝 V)) :
    (∀ᶠ x : ℝ in atTop, shiftSum N q 0 (Complex.I * x) ≠ 0) ∧
    Tendsto (fun x : ℝ => shiftSum N q (-1) (Complex.I * x) / shiftSum N q 0 (Complex.I * x))
      atTop (𝓝 (V / U)) := by
  have he := hu.eventually_ne hU
  refine ⟨he.mono fun _ h => (mul_ne_zero_iff.mp h).2, (hv.div hu hU).congr' ?_⟩
  filter_upwards [he] with x hx
  exact mul_div_mul_left _ _ (mul_ne_zero_iff.mp hx).1

/-- If the oscillatory contribution cancels, the fixed-cutoff ratio tends to one. -/
theorem axis_cutoff_one (N : ℕ) (q : ℂ)
    (hA : dirichletSum N q ≠ 0) (hB : dirichletSum N (-q) = 0) :
    (∀ᶠ x : ℝ in atTop, shiftSum N q 0 (Complex.I * x) ≠ 0) ∧
    Tendsto (fun x : ℝ => shiftSum N q (-1) (Complex.I * x) / shiftSum N q 0 (Complex.I * x))
      atTop (𝓝 1) := by
  have h (σ : ℤ) := (axis_shiftSum_error N q σ).add_const (dirichletSum N q)
  simp only [hB, mul_zero, zero_mul, add_zero, sub_add_cancel, zero_add] at h
  simpa only [div_self hA] using axis_cancel_scale hA (h 0) (h (-1))

/-- If the constant contribution cancels, division by the oscillatory phase recovers
the limit minus one. The denominator is eventually nonzero on the full axis. -/
theorem axis_cutoff_neg_one (N : ℕ) (q : ℂ)
    (hA : dirichletSum N q = 0) (hB : dirichletSum N (-q) ≠ 0) :
    (∀ᶠ x : ℝ in atTop, shiftSum N q 0 (Complex.I * x) ≠ 0) ∧
    Tendsto (fun x : ℝ => shiftSum N q (-1) (Complex.I * x) / shiftSum N q 0 (Complex.I * x))
      atTop (𝓝 (-1)) := by
  let e (x : ℝ) := second (Complex.I * x)
  have he (x : ℝ) : ‖e x‖ = 1 := by simp [e, norm_second]
  have he0 (x : ℝ) : e x ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; norm_num)
  have h (σ : ℤ) : Tendsto (fun x : ℝ => axisScale x / e x * shiftSum N q σ (Complex.I * x))
      atTop (𝓝 ((-1 : ℂ) ^ σ * dirichletSum N (-q))) := by
    have r := axis_shiftSum_error N q σ
    simp only [hA, zero_add] at r
    have u : Tendsto (fun x : ℝ => (axisScale x * shiftSum N q σ (Complex.I * x) -
        (-1 : ℂ) ^ σ * dirichletSum N (-q) * e x) / e x) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_div, he, div_one] using tendsto_zero_iff_norm_tendsto_zero.mp r
    have v := u.add_const ((-1 : ℂ) ^ σ * dirichletSum N (-q))
    rw [zero_add] at v
    refine v.congr fun x => ?_
    field_simp [he0]
    ring
  have h0 := h 0
  have h1 := h (-1)
  simp only [zpow_zero, one_mul] at h0
  simp only [zpow_neg_one, inv_neg, inv_one, neg_one_mul] at h1
  simpa only [neg_div, div_self hB] using axis_cancel_scale hB h0 h1

/-- The two endpoint coefficients cannot vanish together. -/
theorem axis_dirichlet_disjoint (N : ℕ) {q : ℂ} (hq : q ≠ 0) (hA : dirichletSum N q = 0) :
    dirichletSum N (-q) ≠ 0 := by
  intro hB
  have ha := ((dirichletSum_eq_zero_iff N hq).mp hA).1
  have hb := ((dirichletSum_eq_zero_iff N (neg_ne_zero.mpr hq)).mp hB).1
  rw [Odd.neg_pow ⟨N, rfl⟩, ha] at hb
  norm_num at hb

private lemma axis_good_multiple (K : ℕ) {s : ℂ} (hs : s ≠ 0)
    (h : dirichletSum K s = 0) : ∃ N ≥ K, dirichletSum N s ≠ 0 ∧ dirichletSum N (-s) ≠ 0 := by
  let m := 2 * K + 1
  let N := m * (K + 1)
  have hp : s ^ m = 1 := ((dirichletSum_eq_zero_iff K hs).mp h).1
  have hN : K ≤ N := by
    dsimp [N, m]
    nlinarith
  have h2 : s ^ (2 * N) = 1 := by
    rw [show 2 * N = m * (2 * (K + 1)) by dsimp [N]; ring, pow_mul, hp, one_pow]
  have signed : (-s) ^ (2 * N) = 1 := by
    rwa [Even.neg_pow (even_two_mul N)]
  have reg (z : ℂ) (hz : z ≠ 0) (hv : z ^ (2 * N) = 1) : dirichletSum N z ≠ 0 := by
    intro hD
    obtain ⟨hpow, hne⟩ := (dirichletSum_eq_zero_iff N hz).mp hD
    exact hne (by simpa only [pow_succ, hv, one_mul] using hpow)
  exact ⟨N, hN, reg s hs h2, reg (-s) (neg_ne_zero.mpr hs) signed⟩

/-- For every nonzero weight, arbitrarily large symmetric cutoffs have no finite
large-volume limit on the denominator-regular unrotated imaginary axis. -/
theorem axis_cutoff_frequently_no_limit {q : ℂ} (hq : q ≠ 0) :
    ∃ᶠ N : ℕ in atTop, ¬ ∃ L : ℂ,
      Tendsto (fun x : ℝ => shiftSum N q (-1) (Complex.I * x) / shiftSum N q 0 (Complex.I * x))
        (regularCutoffAxis N q) (𝓝 L) := by
  rw [frequently_atTop]
  intro K
  by_cases a : dirichletSum K q = 0
  · obtain ⟨N, hN, ha, hb⟩ := axis_good_multiple K hq a
    exact ⟨N, hN, axis_cutoff_no_limit N q ha hb⟩
  by_cases b : dirichletSum K (-q) = 0
  · obtain ⟨N, hN, hb, ha⟩ := axis_good_multiple K (neg_ne_zero.mpr hq) b
    exact ⟨N, hN, axis_cutoff_no_limit N q (by simpa using ha) hb⟩
  exact ⟨K, le_rfl, axis_cutoff_no_limit K q a b⟩

/-- For `κ > 0` and `q ≠ 0`, take coupling `iκ` and real volume tending to positive
infinity. The density tends to `-iκ` if `D_N(q)=0` and to `iκ` if `D_N(-q)=0`. -/
theorem axis_density_cancelling (N : ℕ) {κ : ℝ} (hκ : 0 < κ) {q : ℂ} (hq : q ≠ 0)
    (hc : dirichletSum N q = 0 ∨ dirichletSum N (-q) = 0) :
    (∀ᶠ V : ℝ in atTop, shiftSum N q 0 (2 * (Complex.I * κ * V)) ≠ 0) ∧
    Tendsto (fun V : ℝ => Complex.I * κ * (shiftSum N q (-1) (2 * (Complex.I * κ * V)) /
      shiftSum N q 0 (2 * (Complex.I * κ * V)))) atTop
      (𝓝 (if dirichletSum N q = 0 then -(Complex.I * κ) else Complex.I * κ)) := by
  let X (V : ℝ) := 2 * κ * V
  have ht : Tendsto X atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  have he (V : ℝ) : Complex.I * (X V : ℂ) = 2 * (Complex.I * κ * V) := by
    dsimp [X]
    push_cast
    ring
  by_cases ha : dirichletSum N q = 0
  · obtain ⟨hn, hl⟩ := axis_cutoff_neg_one N q ha (axis_dirichlet_disjoint N hq ha)
    refine ⟨?_, ?_⟩
    · simpa only [he] using ht.eventually hn
    · simpa only [he, ite_eq_left ha, Function.comp_apply, mul_neg_one] using
        (hl.comp ht).const_mul (Complex.I * κ)
  · obtain ⟨hn, hl⟩ := axis_cutoff_one N q ha (hc.resolve_left ha)
    refine ⟨?_, ?_⟩
    · simpa only [he] using ht.eventually hn
    · simpa only [he, ite_eq_right ha, Function.comp_apply, mul_one] using
        (hl.comp ht).const_mul (Complex.I * κ)

/-- For `κ > 0` and every nonzero phase weight, the instanton density with coupling
`iκ` has no inner volume limit for arbitrarily large symmetric cutoffs, even when the
large-volume limit omits all zeros of the finite-cutoff denominator. -/
theorem axis_density_frequently_no_limit {κ : ℝ} (hκ : 0 < κ) {q : ℂ} (hq : q ≠ 0) :
    ∃ᶠ N : ℕ in atTop, ¬ ∃ L : ℂ,
      Tendsto (fun V : ℝ => Complex.I * κ * (shiftSum N q (-1) (2 * (Complex.I * κ * V)) /
        shiftSum N q 0 (2 * (Complex.I * κ * V))))
        (atTop ⊓ 𝓟 {V : ℝ | shiftSum N q 0 (2 * (Complex.I * κ * V)) ≠ 0}) (𝓝 L) := by
  refine (axis_cutoff_frequently_no_limit hq).mono ?_
  rintro N hN ⟨L, hL⟩
  let V (x : ℝ) := x / (2 * κ)
  have hy : Complex.I * (κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ.ne')
  have he (x : ℝ) : 2 * (Complex.I * κ * V x) = Complex.I * x := by
    dsimp [V]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hκ.ne']
  have hv : Tendsto V (regularCutoffAxis N q)
      (atTop ⊓ 𝓟 {u : ℝ | shiftSum N q 0 (2 * (Complex.I * κ * u)) ≠ 0}) := by
    apply tendsto_inf.mpr
    refine ⟨(tendsto_id.atTop_div_const (by positivity : 0 < 2 * κ)).mono_left inf_le_left, ?_⟩
    apply tendsto_principal.mpr
    filter_upwards [mem_inf_of_right (mem_principal_self {x : ℝ | shiftSum N q 0 (Complex.I * x) ≠ 0})] with x hx
    simpa only [Set.mem_ofPred_eq, he] using hx
  apply hN
  refine ⟨(Complex.I * κ)⁻¹ * L, ?_⟩
  simpa only [Function.comp_apply, he, inv_mul_cancel_left₀ hy] using
    (hL.comp hv).const_mul (Complex.I * κ)⁻¹

/-! ## Literature provenance -/

/-- The one-instanton integral and the dilute-gas factorization enter through the input weight. -/
def sector_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_148.hasSum_sector"
  kind := .equation
  source := { inspireKey := "Ai:2020ptm", arxivEprint := "2001.07152v5",
              file := "CPlimits.tex", lineStart := 1385, lineEnd := 1393,
              latexLabel := some "eq:ZNf" }
  assumptions := ["Ai:2020ptm#ASSUMP-01"]
  validityLimits := ["Ai:2020ptm#LIMIT-01"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

/-- The sum-first finite-volume expression of L2186 and its continuation in the activity. -/
def density_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_148.density_real_and_imaginary"
  kind := .extension
  source := { inspireKey := "Ai:2020ptm", arxivEprint := "2001.07152v5",
              file := "CPlimits.tex", lineStart := 2176, lineEnd := 2187,
              latexLabel := some "eq:deltanav" }
  assumptions := ["Ai:2020ptm#ASSUMP-01"]
  validityLimits := ["Ai:2020ptm#LIMIT-01"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end

end LeanHEP.Topics.StrongCP.Extensions.T001_148
