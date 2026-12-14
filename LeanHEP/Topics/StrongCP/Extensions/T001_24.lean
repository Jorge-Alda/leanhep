/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_15
import LeanHEP.Topics.StrongCP.Extensions.T001_16

/-!
# Complete Classification of the Fixed-Cutoff (`β → +∞`) Rotor Susceptibility (`T001-24`)

Formalizes and proves the complete classification proposed in `ANOM-001-04`
(extending `T001-16` / `Ai:2025quf#EQ-02` and reusing the Dirichlet-kernel moment algebra
of `T001-15`).

For a symmetric winding-sector cutoff `K_N = {-N, …, N}`, mass `m : ℝ`, endpoint shift
`s = Δφ₀ / (2π)`, and normalized twist `t = θ / (2π)`, consider the fixed-cutoff connected
susceptibility as `β → +∞`:
```
cutoffConnected (sectorWindow N) m β s t =
  (Z_2(β) / Z_0(β) - (Z_1(β) / Z_0(β))^2) * β⁻¹
```
where `Z_j(β) = cutoffMoment (sectorWindow N) j (2πm/β) s t`.

**Main Results (`0 sorryAx`):**
1. **Exact `iff` Classification (`cutoffConnected_tendsto_zero_iff`):**
   For every `N : ℕ`, `m ≠ 0`, `s : ℝ`, and `t : ℝ`:
   `cutoffConnected (sectorWindow N) m β s t → 0` as `β → +∞` **if and only if**
   the limiting denominator `D_N(2πt) = cutoffMoment (sectorWindow N) 0 0 s t` is nonzero.
2. **Universal Non-Vanishing on the Zero Locus (`linear_coeff_ne_zero_of_phaseWindowSum_eq_zero`):**
   Whenever `D_N(θ) = 0`, we have `S_1 ≠ 0`, `S_2 ≠ 0`, and
   `S_2 + 2 s S_1 = S_2 * (1 - 2 i s tan(θ / 2)) ≠ 0` for **every** real `s : ℝ`.
3. **Subleading `O(1/β)` Denominator Asymptotic (`beta_mul_cutoffMoment_zero_tendsto`):**
   On `D_N(2πt) = 0`, `β * Z_0(β) → -2 π² m (S_2 + 2 s S_1)`. For `m ≠ 0`, `Z_0(β)` is
   eventually nonzero (avoiding Mathlib division-by-zero junk values).
4. **Linear Divergence & `N`-Independence (`cutoffConnected_div_beta_tendsto_on_zero_locus`,
   `linearDivergenceCoeff_eq_tan`, `cutoffConnected_norm_tendsto_atTop_on_zero_locus`):**
   On `D_N(2πt) = 0` with `m ≠ 0`, `cutoffConnected / β` converges to the nonzero,
   `N`-independent limit
   `-S_1^2 / (4 π^4 m^2 (S_2 + 2 s S_1)^2) = tan²(πt) / (4 π^4 m^2 (1 - 2 i s tan(πt))^2) ≠ 0`,
   so `‖cutoffConnected‖ → +∞` linearly in `β` for every real `s`.
   - At `s = 0`, the real part tends to `+∞` for every `(N, t)` on the zero locus.
   - When `2 * |s * tan(πt)| > 1`, the real part tends to `-∞`.
5. **Odd-Denominator Rational Locus (`cutoffConnected_odd_rat_diverges`):**
   For `t = p / q` in lowest terms with `q ≥ 3` odd (a dense set of angles), linear divergence
   occurs at the infinitely many cutoffs `N = q * k + (q - 1) / 2`.
6. **Zero-Mass Degeneracy (`cutoffConnected_zero_mass_degenerate`):**
   At `m = 0` on `D_N(2πt) = 0`, `Z_0(β) = 0` identically for all `β`, showing why `m ≠ 0`
   is strictly required in the biconditional under totalized division.
-/

namespace LeanHEP.Topics.StrongCP.FixedCutoffClassification

open Complex Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification

noncomputable section

/-! ### Definitions -/

/-- Fixed-cutoff connected winding susceptibility `(⟨k²⟩_K - ⟨k⟩_K²) / β` at inverse
temperature `β`, matching `RotorPoisson.cutoff_connected_tendsto_zero`. -/
def cutoffConnected (K : Finset ℤ) (m β s t : ℝ) : ℂ :=
  (cutoffMoment K 2 (2 * Real.pi * m / β) s t /
      cutoffMoment K 0 (2 * Real.pi * m / β) s t -
    (cutoffMoment K 1 (2 * Real.pi * m / β) s t /
      cutoffMoment K 0 (2 * Real.pi * m / β) s t) ^ 2) * (↑β : ℂ)⁻¹

/-- Limiting linear-divergence coefficient `-S_1^2 / (4 π^4 m^2 (S_2 + 2 s S_1)^2)` on the
zero locus `D_N(2πt) = 0`. -/
def linearDivergenceCoeff (N : ℕ) (m s t : ℝ) : ℂ :=
  -(moment1 (2 * Real.pi * t) N ^ 2 /
    (4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 *
      (moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N) ^ 2))

/-! ### Part 1: Linking `cutoffMoment` at `a = 0` to `T001_15` Moments -/

lemma weight_zero_eq_phaseExp_zpow (s t : ℝ) (k : ℤ) :
    weight 0 s t k = phaseExp (2 * Real.pi * t) ^ k := by
  rw [weight, phaseExp_zpow]
  congr 1
  push_cast
  ring

/-- The limiting cutoff denominator `Z_0(∞)` equals the pure phase sum `D_N(2πt)`. -/
theorem cutoffMoment_zero_eq_phaseWindowSum (N : ℕ) (s t : ℝ) :
    cutoffMoment (sectorWindow N) 0 0 s t = phaseWindowSum (2 * Real.pi * t) N := by
  rw [cutoffMoment, phaseWindowSum_eq_zpow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_zero, one_mul, weight_zero_eq_phaseExp_zpow]

/-- The limiting first moment `Z_1(∞)` equals `S_1 = moment1 (2πt) N`. -/
theorem cutoffMoment_one_eq_moment1 (N : ℕ) (s t : ℝ) :
    cutoffMoment (sectorWindow N) 1 0 s t = moment1 (2 * Real.pi * t) N := by
  rw [cutoffMoment, moment1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_one, weight_zero_eq_phaseExp_zpow]

/-- The limiting second moment `Z_2(∞)` equals `S_2 = moment2 (2πt) N`. -/
theorem cutoffMoment_two_eq_moment2 (N : ℕ) (s t : ℝ) :
    cutoffMoment (sectorWindow N) 2 0 s t = moment2 (2 * Real.pi * t) N := by
  rw [cutoffMoment, moment2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weight_zero_eq_phaseExp_zpow]

/-- Odd-denominator rational characterization of the zero locus of `cutoffMoment`. -/
theorem cutoffMoment_odd_rat_eq_zero_iff (p : ℤ) {q : ℕ} (hodd : Odd q) (hq3 : 3 ≤ q)
    (hcop : Int.gcd p q = 1) (N : ℕ) (s : ℝ) :
    cutoffMoment (sectorWindow N) 0 0 s ((p : ℝ) / (q : ℝ)) = 0 ↔
      ∃ k : ℕ, N = q * k + (q - 1) / 2 := by
  rw [cutoffMoment_zero_eq_phaseWindowSum, ← mul_div_assoc]
  exact phaseWindowSum_odd_rat_eq_zero_iff p hodd hq3 hcop N

/-- The set of angles `θ` for which the fixed-cutoff denominator vanishes at some symmetric
cutoff `N` is dense in `ℝ`. -/
theorem dense_cutoff_zero_locus_theta (s : ℝ) :
    Dense {θ : ℝ | ∃ N : ℕ, cutoffMoment (sectorWindow N) 0 0 s (θ / (2 * Real.pi)) = 0} := by
  have hset : {θ : ℝ | ∃ N : ℕ, cutoffMoment (sectorWindow N) 0 0 s (θ / (2 * Real.pi)) = 0} =
      {θ : ℝ | ∃ N : ℕ, phaseWindowSum θ N = 0} := by
    ext θ
    simp only [Set.mem_ofPred_eq, cutoffMoment_zero_eq_phaseWindowSum]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    simp [mul_div_cancel₀ θ h2pi]
  rw [hset]
  exact dense_phaseWindowSum_zero_locus

/-! ### Part 2: Non-Vanishing of `S_1`, `S_2`, and `S_2 + 2 s S_1` on `D_N(θ) = 0` -/

/-- On `D_N(θ) = 0`, `tan(θ / 2) ≠ 0`. -/
lemma tan_half_ne_zero_of_phaseWindowSum_eq_zero {θ : ℝ} {N : ℕ}
    (h0 : phaseWindowSum θ N = 0) :
    Real.tan (θ / 2) ≠ 0 := by
  intro htan
  have h1 := one_sub_two_I_tan_ne_one h0
  rw [htan, Complex.ofReal_zero, mul_zero, sub_zero] at h1
  exact h1 rfl

/-- Exact factorization `S_2 + 2 s S_1 = S_2 * (1 - 2 i s tan(θ / 2))` on `D_N(θ) = 0`. -/
lemma linear_coeff_eq_moment2_mul {θ : ℝ} {N : ℕ} (s : ℝ)
    (h0 : phaseWindowSum θ N = 0) :
    moment2 θ N + 2 * (s : ℂ) * moment1 θ N =
      moment2 θ N * (1 - 2 * Complex.I * (s : ℂ) * (Real.tan (θ / 2) : ℂ)) := by
  have hm2 : moment2 θ N ≠ 0 := moment2_ne_zero_of_phaseWindowSum_eq_zero h0
  have hrat := moment1_div_moment2_eq_neg_I_tan h0
  have hm1 : moment1 θ N = moment2 θ N * (-Complex.I * (Real.tan (θ / 2) : ℂ)) := by
    calc moment1 θ N = moment2 θ N * (moment1 θ N / moment2 θ N) := by
          rw [mul_div_cancel₀ _ hm2]
      _ = moment2 θ N * (-Complex.I * (Real.tan (θ / 2) : ℂ)) := by rw [hrat]
  rw [hm1]
  ring

/-- For every real `s : ℝ` and every `(θ, N)` on the zero locus `D_N(θ) = 0`, the complex
factor `1 - 2 i s tan(θ / 2)` is nonzero (its real part is `1`). -/
lemma one_sub_two_I_mul_tan_ne_zero (s θ : ℝ) :
    (1 : ℂ) - 2 * Complex.I * (s : ℂ) * (Real.tan (θ / 2) : ℂ) ≠ 0 := by
  intro h
  have h1 : (1 : ℂ) - ((2 * s * Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
    calc (1 : ℂ) - ((2 * s * Real.tan (θ / 2) : ℝ) : ℂ) * Complex.I
        = (1 : ℂ) - 2 * Complex.I * (s : ℂ) * (Real.tan (θ / 2) : ℂ) := by push_cast; ring
      _ = 0 := h
  generalize 2 * s * Real.tan (θ / 2) = v at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
  norm_num at hre

/-- **Universal Non-Vanishing of `S_2 + 2 s S_1`:** On the entire zero locus `D_N(θ) = 0`,
`S_2 + 2 s S_1 ≠ 0` for every real shift `s : ℝ`. -/
theorem linear_coeff_ne_zero_of_phaseWindowSum_eq_zero {θ : ℝ} {N : ℕ} (s : ℝ)
    (h0 : phaseWindowSum θ N = 0) :
    moment2 θ N + 2 * (s : ℂ) * moment1 θ N ≠ 0 := by
  rw [linear_coeff_eq_moment2_mul s h0]
  exact mul_ne_zero (moment2_ne_zero_of_phaseWindowSum_eq_zero h0)
    (one_sub_two_I_mul_tan_ne_zero s θ)

/-- Exact `N`-independent trigonometric form of the linear divergence coefficient on
`D_N(2πt) = 0`. -/
theorem linearDivergenceCoeff_eq_tan {N : ℕ} {m s t : ℝ}
    (h0 : phaseWindowSum (2 * Real.pi * t) N = 0) :
    linearDivergenceCoeff N m s t =
      (Real.tan (Real.pi * t) : ℂ) ^ 2 /
        (4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 *
          (1 - 2 * Complex.I * (s : ℂ) * (Real.tan (Real.pi * t) : ℂ)) ^ 2) := by
  have hm2 : moment2 (2 * Real.pi * t) N ≠ 0 := moment2_ne_zero_of_phaseWindowSum_eq_zero h0
  have hrat : moment1 (2 * Real.pi * t) N / moment2 (2 * Real.pi * t) N =
      -Complex.I * (Real.tan (Real.pi * t) : ℂ) := by
    have h := moment1_div_moment2_eq_neg_I_tan h0
    rwa [show 2 * Real.pi * t / 2 = Real.pi * t by ring] at h
  have hm1 : moment1 (2 * Real.pi * t) N =
      moment2 (2 * Real.pi * t) N * (-Complex.I * (Real.tan (Real.pi * t) : ℂ)) := by
    calc moment1 (2 * Real.pi * t) N
        = moment2 (2 * Real.pi * t) N *
            (moment1 (2 * Real.pi * t) N / moment2 (2 * Real.pi * t) N) := by
          rw [mul_div_cancel₀ _ hm2]
      _ = _ := by rw [hrat]
  have hlin : moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N =
      moment2 (2 * Real.pi * t) N *
        (1 - 2 * Complex.I * (s : ℂ) * (Real.tan (Real.pi * t) : ℂ)) := by
    have h := linear_coeff_eq_moment2_mul s h0
    rwa [show 2 * Real.pi * t / 2 = Real.pi * t by ring] at h
  unfold linearDivergenceCoeff
  rw [hlin, hm1]
  have hnum : (moment2 (2 * Real.pi * t) N * (-Complex.I * (Real.tan (Real.pi * t) : ℂ))) ^ 2 =
      -(moment2 (2 * Real.pi * t) N ^ 2 * (Real.tan (Real.pi * t) : ℂ) ^ 2) := by
    rw [mul_pow, mul_pow, neg_sq, Complex.I_sq]
    ring
  rw [hnum, mul_pow]
  have hden : 4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 *
      (moment2 (2 * Real.pi * t) N ^ 2 *
        (1 - 2 * Complex.I * (s : ℂ) * (Real.tan (Real.pi * t) : ℂ)) ^ 2) =
      moment2 (2 * Real.pi * t) N ^ 2 *
        (4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 *
          (1 - 2 * Complex.I * (s : ℂ) * (Real.tan (Real.pi * t) : ℂ)) ^ 2) := by
    ring
  rw [hden, neg_div, neg_neg, mul_div_mul_left _ _ (pow_ne_zero 2 hm2)]

/-- The linear divergence coefficient is strictly nonzero on `D_N(2πt) = 0` for every real
shift `s : ℝ` and every `m ≠ 0`. -/
theorem linearDivergenceCoeff_ne_zero {N : ℕ} {m s t : ℝ} (hm : m ≠ 0)
    (h0 : phaseWindowSum (2 * Real.pi * t) N = 0) :
    linearDivergenceCoeff N m s t ≠ 0 := by
  rw [linearDivergenceCoeff_eq_tan h0]
  have htan : Real.tan (Real.pi * t) ≠ 0 := by
    have h := tan_half_ne_zero_of_phaseWindowSum_eq_zero h0
    rwa [show 2 * Real.pi * t / 2 = Real.pi * t by ring] at h
  have hnum : (Real.tan (Real.pi * t) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr htan)
  have hfac : (1 : ℂ) - 2 * Complex.I * (s : ℂ) * (Real.tan (Real.pi * t) : ℂ) ≠ 0 := by
    have h := one_sub_two_I_mul_tan_ne_zero s (2 * Real.pi * t)
    rwa [show 2 * Real.pi * t / 2 = Real.pi * t by ring] at h
  have hden : 4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 *
      (1 - 2 * Complex.I * (s : ℂ) * (Real.tan (Real.pi * t) : ℂ)) ^ 2 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) ?_
    · exact pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hm)
    · exact pow_ne_zero 2 hfac
  exact div_ne_zero hnum hden

/-! ### Part 3: Subleading `O(1/β)` Expansion of `Z_0(β)` on `D_N(2πt) = 0` -/

/-- Elementary exponential slope limit: `β * (exp(c / β) - 1) → c` as `β → +∞`. -/
lemma tendsto_beta_mul_cexp_div_sub_one (c : ℂ) :
    Tendsto (fun β : ℝ => (β : ℂ) * (Complex.exp (c / (β : ℂ)) - 1)) atTop (𝓝 c) := by
  by_cases hc : c = 0
  · subst hc
    simp
  · have hderiv : HasDerivAt Complex.exp 1 0 := by
      simpa using Complex.hasDerivAt_exp 0
    rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
    have hinv : Tendsto (fun β : ℝ => c / (β : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h0 : Tendsto (fun β : ℝ => (β : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
          simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
        simpa only [div_eq_mul_inv, mul_zero] using h0.const_mul c
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        exact Set.mem_compl_singleton_iff.mpr
          (div_ne_zero hc (Complex.ofReal_ne_zero.mpr hβ.ne'))
    have hcomp := (hderiv.comp hinv).const_mul c
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    simp only [Function.comp_def, smul_eq_mul, zero_add, Complex.exp_zero]
    field_simp [hc, hβC]

/-- **Subleading Denominator Asymptotic on `D_N(2πt) = 0`:**
`β * Z_0(β) → -2 π² m (S_2 + 2 s S_1)` as `β → +∞`. -/
theorem beta_mul_cutoffMoment_zero_tendsto {N : ℕ} (m s t : ℝ)
    (h0 : phaseWindowSum (2 * Real.pi * t) N = 0) :
    Tendsto (fun β : ℝ => (β : ℂ) * cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) s t)
      atTop
      (𝓝 (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ)) *
        (moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N))) := by
  have hphase : ∑ k ∈ sectorWindow N, phaseExp (2 * Real.pi * t) ^ k = 0 := by
    rwa [← phaseWindowSum_eq_zpow]
  have hdecomp : ∀ β : ℝ,
      (β : ℂ) * cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) s t =
        ∑ k ∈ sectorWindow N,
          phaseExp (2 * Real.pi * t) ^ k *
            ((β : ℂ) *
              (Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * ((k : ℂ) + (s : ℂ)) ^ 2) /
                (β : ℂ)) - 1)) := by
    intro β
    have hsub : cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) s t =
        ∑ k ∈ sectorWindow N,
          phaseExp (2 * Real.pi * t) ^ k *
            (Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * ((k : ℂ) + (s : ℂ)) ^ 2) /
              (β : ℂ)) - 1) := by
      have hterm : ∀ k ∈ sectorWindow N,
          (k : ℂ) ^ 0 * weight (2 * Real.pi * m / β) s t k =
            phaseExp (2 * Real.pi * t) ^ k *
              Complex.exp (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * ((k : ℂ) + (s : ℂ)) ^ 2) /
                (β : ℂ)) := by
        intro k _
        rw [pow_zero, one_mul, weight, phaseExp_zpow, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [cutoffMoment, Finset.sum_congr rfl hterm]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hphase, sub_zero]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hdecomp]
  have hlim :
      -(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ)) *
          (moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N) =
        ∑ k ∈ sectorWindow N,
          phaseExp (2 * Real.pi * t) ^ k *
            (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * ((k : ℂ) + (s : ℂ)) ^ 2)) := by
    have hexpand :
        ∑ k ∈ sectorWindow N,
            phaseExp (2 * Real.pi * t) ^ k *
              (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * ((k : ℂ) + (s : ℂ)) ^ 2)) =
          -(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ)) *
            (moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N +
              (s : ℂ) ^ 2 * ∑ k ∈ sectorWindow N, phaseExp (2 * Real.pi * t) ^ k) := by
      unfold moment1 moment2
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hexpand, hphase, mul_zero, add_zero]
  rw [hlim]
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (tendsto_beta_mul_cexp_div_sub_one
    (-(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * ((k : ℂ) + (s : ℂ)) ^ 2))).const_mul
    (phaseExp (2 * Real.pi * t) ^ k)

/-- On `D_N(2πt) = 0` with `m ≠ 0`, the denominator `Z_0(β)` is eventually nonzero for large `β`. -/
theorem cutoffMoment_zero_eventually_ne_zero_of_zero_locus {N : ℕ} {m s t : ℝ} (hm : m ≠ 0)
    (h0 : phaseWindowSum (2 * Real.pi * t) N = 0) :
    ∀ᶠ β : ℝ in atTop, cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) s t ≠ 0 := by
  have hlim := beta_mul_cutoffMoment_zero_tendsto m s t h0
  have hc0 : -(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ)) *
      (moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr ?_)
      (linear_coeff_ne_zero_of_phaseWindowSum_eq_zero s h0)
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.ofReal_ne_zero.mpr hm)
  filter_upwards [hlim.eventually_ne hc0] with β hβ
  exact right_ne_zero_of_mul hβ

/-! ### Part 4: Linear Divergence on `D_N(2πt) = 0` and Complete `iff` Classification -/

/-- **Main Linear Divergence Theorem:**
On the zero locus `D_N(2πt) = 0` with `m ≠ 0` and ANY real shift `s : ℝ`, the fixed-cutoff
connected susceptibility diverges linearly in `β`:
`cutoffConnected (sectorWindow N) m β s t / β → -S_1^2 / (4 π^4 m^2 (S_2 + 2 s S_1)^2) ≠ 0`. -/
theorem cutoffConnected_div_beta_tendsto_on_zero_locus {N : ℕ} {m s t : ℝ} (hm : m ≠ 0)
    (h0 : phaseWindowSum (2 * Real.pi * t) N = 0) :
    Tendsto (fun β : ℝ => cutoffConnected (sectorWindow N) m β s t / (↑β : ℂ))
      atTop (𝓝 (linearDivergenceCoeff N m s t)) := by
  let c0 : ℂ := -(2 * (Real.pi : ℂ) ^ 2 * (m : ℂ)) *
    (moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N)
  have hc0 : c0 ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr ?_)
      (linear_coeff_ne_zero_of_phaseWindowSum_eq_zero s h0)
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.ofReal_ne_zero.mpr hm)
  have hZ0 : Tendsto
      (fun β : ℝ => (β : ℂ) * cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) s t)
      atTop (𝓝 c0) :=
    beta_mul_cutoffMoment_zero_tendsto m s t h0
  have hZ1 : Tendsto
      (fun β : ℝ => cutoffMoment (sectorWindow N) 1 (2 * Real.pi * m / β) s t)
      atTop (𝓝 (moment1 (2 * Real.pi * t) N)) := by
    simpa only [cutoffMoment_one_eq_moment1] using
      cutoffMoment_tendsto (sectorWindow N) 1 m s t
  have hZ2 : Tendsto
      (fun β : ℝ => cutoffMoment (sectorWindow N) 2 (2 * Real.pi * m / β) s t)
      atTop (𝓝 (moment2 (2 * Real.pi * t) N)) := by
    simpa only [cutoffMoment_two_eq_moment2] using
      cutoffMoment_tendsto (sectorWindow N) 2 m s t
  have hinv : Tendsto (fun β : ℝ => (↑β : ℂ)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hterm1 : Tendsto
      (fun β : ℝ =>
        (cutoffMoment (sectorWindow N) 2 (2 * Real.pi * m / β) s t /
          ((β : ℂ) * cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) s t)) *
          (↑β : ℂ)⁻¹)
      atTop (𝓝 (0 : ℂ)) := by
    simpa only [Pi.div_apply, mul_zero] using (hZ2.div hZ0 hc0).mul hinv
  have hterm2 : Tendsto
      (fun β : ℝ =>
        (cutoffMoment (sectorWindow N) 1 (2 * Real.pi * m / β) s t /
          ((β : ℂ) * cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m / β) s t)) ^ 2)
      atTop (𝓝 ((moment1 (2 * Real.pi * t) N / c0) ^ 2)) :=
    (hZ1.div hZ0 hc0).pow 2
  have hsub := hterm1.sub hterm2
  have hc0sq : c0 ^ 2 =
      4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 *
        (moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N) ^ 2 := by
    dsimp only [c0]
    generalize moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N = L
    ring
  have hcoeff : (0 : ℂ) - (moment1 (2 * Real.pi * t) N / c0) ^ 2 =
      linearDivergenceCoeff N m s t := by
    unfold linearDivergenceCoeff
    rw [zero_sub, div_pow, hc0sq]
  rw [hcoeff] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    cutoffMoment_zero_eventually_ne_zero_of_zero_locus hm h0] with β hβ hZ0ne
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  unfold cutoffConnected
  field_simp [hβC, hZ0ne]

/-- On `D_N(2πt) = 0` with `m ≠ 0`, `‖cutoffConnected (sectorWindow N) m β s t‖ → +∞`
for every real shift `s : ℝ`. -/
theorem cutoffConnected_norm_tendsto_atTop_on_zero_locus {N : ℕ} {m s t : ℝ} (hm : m ≠ 0)
    (h0 : phaseWindowSum (2 * Real.pi * t) N = 0) :
    Tendsto (fun β : ℝ => ‖cutoffConnected (sectorWindow N) m β s t‖) atTop atTop := by
  have hdiv := cutoffConnected_div_beta_tendsto_on_zero_locus (s := s) hm h0
  have hnorm : Tendsto (fun β : ℝ => ‖cutoffConnected (sectorWindow N) m β s t / (↑β : ℂ)‖)
      atTop (𝓝 ‖linearDivergenceCoeff N m s t‖) :=
    continuous_norm.continuousAt.tendsto.comp hdiv
  have hpos : 0 < ‖linearDivergenceCoeff N m s t‖ :=
    norm_pos_iff.mpr (linearDivergenceCoeff_ne_zero hm h0)
  have hmul : Tendsto
      (fun β : ℝ => β * ‖cutoffConnected (sectorWindow N) m β s t / (↑β : ℂ)‖)
      atTop atTop :=
    tendsto_id.atTop_mul_pos hpos hnorm
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ, mul_div_cancel₀ _ hβ.ne']

/-- At zero endpoint shift `s = 0`, the real part of `cutoffConnected` diverges to `+∞`
at EVERY `(N, t)` on the zero locus `D_N(2πt) = 0` and every `m ≠ 0` (generalizing the
`N = 1, t = 1/3` witness of `R001_16.lean`). -/
theorem cutoffConnected_re_tendsto_atTop_at_zero_shift {N : ℕ} {m t : ℝ} (hm : m ≠ 0)
    (h0 : phaseWindowSum (2 * Real.pi * t) N = 0) :
    Tendsto (fun β : ℝ => (cutoffConnected (sectorWindow N) m β 0 t).re) atTop atTop := by
  have hdiv := cutoffConnected_div_beta_tendsto_on_zero_locus (s := 0) hm h0
  have hre : Tendsto (fun β : ℝ => (cutoffConnected (sectorWindow N) m β 0 t / (↑β : ℂ)).re)
      atTop (𝓝 (linearDivergenceCoeff N m 0 t).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hdiv
  have htan : Real.tan (Real.pi * t) ≠ 0 := by
    have h := tan_half_ne_zero_of_phaseWindowSum_eq_zero h0
    rwa [show 2 * Real.pi * t / 2 = Real.pi * t by ring] at h
  have hcoeff_re : (linearDivergenceCoeff N m 0 t).re =
      Real.tan (Real.pi * t) ^ 2 / (4 * Real.pi ^ 4 * m ^ 2) := by
    rw [linearDivergenceCoeff_eq_tan h0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, one_pow, mul_one]
    rw [show (Real.tan (Real.pi * t) : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2) =
        ((Real.tan (Real.pi * t) ^ 2 / (4 * Real.pi ^ 4 * m ^ 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hpos : 0 < (linearDivergenceCoeff N m 0 t).re := by
    rw [hcoeff_re]
    exact div_pos (sq_pos_of_ne_zero htan)
      (mul_pos (mul_pos (by norm_num) (pow_pos Real.pi_pos 4)) (sq_pos_of_ne_zero hm))
  have hmul := tendsto_id.atTop_mul_pos hpos hre
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simp only [id_eq, Complex.div_ofReal_re]
  exact mul_div_cancel₀ _ hβ.ne'

lemma re_div_one_sub_mul_I_sq (a u : ℝ) :
    ((a : ℂ) / (1 - (u : ℂ) * Complex.I) ^ 2).re = a * (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by
  have hne : (1 - (u : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
    norm_num at hre
  have hden_ne : (1 : ℂ) + (u : ℂ) ^ 2 ≠ 0 := by
    have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
    exact_mod_cast hpos.ne'
  have hdiv : (a : ℂ) / (1 - (u : ℂ) * Complex.I) ^ 2 =
      (((a * (1 - u ^ 2) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ)) +
        (((a * (2 * u) / (1 + u ^ 2) ^ 2 : ℝ) : ℂ)) * Complex.I := by
    rw [div_eq_iff (pow_ne_zero 2 hne)]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hden_ne]
    ring_nf
    rw [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
    ring
  rw [hdiv]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

/-- When `1 < 2 * |s * tan(πt)|`, the real part of the linear divergence coefficient is
strictly negative, so `(cutoffConnected (sectorWindow N) m β s t).re → -∞`. -/
theorem cutoffConnected_re_tendsto_atBot_of_large_shift {N : ℕ} {m s t : ℝ} (hm : m ≠ 0)
    (h0 : phaseWindowSum (2 * Real.pi * t) N = 0)
    (hs : 1 < 2 * |s * Real.tan (Real.pi * t)|) :
    Tendsto (fun β : ℝ => (cutoffConnected (sectorWindow N) m β s t).re) atTop atBot := by
  have hdiv := cutoffConnected_div_beta_tendsto_on_zero_locus (s := s) hm h0
  have hre : Tendsto (fun β : ℝ => (cutoffConnected (sectorWindow N) m β s t / (↑β : ℂ)).re)
      atTop (𝓝 (linearDivergenceCoeff N m s t).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hdiv
  have htan : Real.tan (Real.pi * t) ≠ 0 := by
    have h := tan_half_ne_zero_of_phaseWindowSum_eq_zero h0
    rwa [show 2 * Real.pi * t / 2 = Real.pi * t by ring] at h
  let u : ℝ := 2 * s * Real.tan (Real.pi * t)
  let a : ℝ := Real.tan (Real.pi * t) ^ 2 / (4 * Real.pi ^ 4 * m ^ 2)
  have ha_pos : 0 < a :=
    div_pos (sq_pos_of_ne_zero htan)
      (mul_pos (mul_pos (by norm_num) (pow_pos Real.pi_pos 4)) (sq_pos_of_ne_zero hm))
  have hu_sq : 1 < u ^ 2 := by
    have h1 : 1 < |u| := by
      dsimp only [u]
      rw [show 2 * s * Real.tan (Real.pi * t) = 2 * (s * Real.tan (Real.pi * t)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact hs
    nlinarith [sq_abs u, abs_nonneg u]
  have hcoeff_eq : linearDivergenceCoeff N m s t =
      (a : ℂ) / (1 - (u : ℂ) * Complex.I) ^ 2 := by
    rw [linearDivergenceCoeff_eq_tan h0]
    dsimp only [a, u]
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [div_div]
    have hfac : (1 : ℂ) - 2 * Complex.I * (s : ℂ) * (Real.tan (Real.pi * t) : ℂ) =
        1 - 2 * (s : ℂ) * (Real.tan (Real.pi * t) : ℂ) * Complex.I := by ring
    rw [hfac]
  have hneg : (linearDivergenceCoeff N m s t).re < 0 := by
    rw [hcoeff_eq, re_div_one_sub_mul_I_sq]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ha_pos (by linarith)) (by positivity)
  have hmul := tendsto_id.atTop_mul_neg hneg hre
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simp only [id_eq, Complex.div_ofReal_re]
  exact mul_div_cancel₀ _ hβ.ne'

/-- **Complete `iff` Classification Theorem:**
For every symmetric cutoff `N : ℕ`, nonzero mass `m ≠ 0`, real endpoint shift `s : ℝ`, and
twist `t : ℝ`, the fixed-cutoff connected susceptibility vanishes as `β → +∞` **if and only if**
the limiting denominator `D_N(2πt) = cutoffMoment (sectorWindow N) 0 0 s t` is nonzero. -/
theorem cutoffConnected_tendsto_zero_iff (N : ℕ) {m : ℝ} (hm : m ≠ 0) (s t : ℝ) :
    Tendsto (fun β : ℝ => cutoffConnected (sectorWindow N) m β s t) atTop (𝓝 0) ↔
      cutoffMoment (sectorWindow N) 0 0 s t ≠ 0 := by
  constructor
  · intro hlim h0
    have h0' : phaseWindowSum (2 * Real.pi * t) N = 0 := by
      rwa [cutoffMoment_zero_eq_phaseWindowSum] at h0
    have hnorm0 : Tendsto (fun β : ℝ => ‖cutoffConnected (sectorWindow N) m β s t‖)
        atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, norm_zero] using continuous_norm.continuousAt.tendsto.comp hlim
    have hnormTop := cutoffConnected_norm_tendsto_atTop_on_zero_locus (s := s) hm h0'
    exact not_tendsto_nhds_of_tendsto_atTop hnormTop 0 hnorm0
  · intro hne
    exact cutoff_connected_tendsto_zero (sectorWindow N) m s t hne

/-- **Odd-Denominator Rational Divergence Corollary:**
For `t = p / q` in lowest terms with `q ≥ 3` odd, at every cutoff `N = q * k + (q - 1) / 2`
and every `m ≠ 0`, `s : ℝ`:
- the limiting denominator vanishes,
- `S_1 ≠ 0`, `S_2 ≠ 0`, and `S_2 + 2 s S_1 ≠ 0`,
- `cutoffConnected / β` converges to `linearDivergenceCoeff ≠ 0`, and
- `‖cutoffConnected‖ → +∞` (so `cutoffConnected` does not tend to `0`). -/
theorem cutoffConnected_odd_rat_diverges (p : ℤ) {q : ℕ} (hodd : Odd q) (hq3 : 3 ≤ q)
    (hcop : Int.gcd p q = 1) (k : ℕ) {m : ℝ} (hm : m ≠ 0) (s : ℝ) :
    let N : ℕ := q * k + (q - 1) / 2
    let t : ℝ := (p : ℝ) / (q : ℝ)
    cutoffMoment (sectorWindow N) 0 0 s t = 0 ∧
      moment1 (2 * Real.pi * t) N ≠ 0 ∧
      moment2 (2 * Real.pi * t) N ≠ 0 ∧
      moment2 (2 * Real.pi * t) N + 2 * (s : ℂ) * moment1 (2 * Real.pi * t) N ≠ 0 ∧
      Tendsto (fun β : ℝ => cutoffConnected (sectorWindow N) m β s t / (↑β : ℂ))
        atTop (𝓝 (linearDivergenceCoeff N m s t)) ∧
      linearDivergenceCoeff N m s t ≠ 0 ∧
      Tendsto (fun β : ℝ => ‖cutoffConnected (sectorWindow N) m β s t‖) atTop atTop ∧
      ¬ Tendsto (fun β : ℝ => cutoffConnected (sectorWindow N) m β s t) atTop (𝓝 0) := by
  intro N t
  have h0 : cutoffMoment (sectorWindow N) 0 0 s t = 0 :=
    (cutoffMoment_odd_rat_eq_zero_iff p hodd hq3 hcop N s).mpr ⟨k, rfl⟩
  have h0' : phaseWindowSum (2 * Real.pi * t) N = 0 := by
    rwa [cutoffMoment_zero_eq_phaseWindowSum] at h0
  refine ⟨h0,
    moment1_ne_zero_of_phaseWindowSum_eq_zero h0',
    moment2_ne_zero_of_phaseWindowSum_eq_zero h0',
    linear_coeff_ne_zero_of_phaseWindowSum_eq_zero s h0',
    cutoffConnected_div_beta_tendsto_on_zero_locus hm h0',
    linearDivergenceCoeff_ne_zero hm h0',
    cutoffConnected_norm_tendsto_atTop_on_zero_locus hm h0',
    ?_⟩
  rw [cutoffConnected_tendsto_zero_iff N hm s t]
  exact not_not.mpr h0

/-- **Zero-Mass Degeneracy (`m = 0`):**
At `m = 0` on the zero locus `D_N(2πt) = 0`, the denominator `Z_0(β)` is identically `0`
for every `β : ℝ` (so totalized division in Mathlib yields `cutoffConnected = 0` identically,
showing why `m ≠ 0` is essential in `cutoffConnected_tendsto_zero_iff`). -/
theorem cutoffConnected_zero_mass_degenerate {N : ℕ} {s t : ℝ}
    (h0 : cutoffMoment (sectorWindow N) 0 0 s t = 0) (β : ℝ) :
    cutoffMoment (sectorWindow N) 0 (2 * Real.pi * 0 / β) s t = 0 ∧
      cutoffConnected (sectorWindow N) 0 β s t = 0 := by
  have hz : 2 * Real.pi * (0 : ℝ) / β = 0 := by ring
  have hden : cutoffMoment (sectorWindow N) 0 (2 * Real.pi * 0 / β) s t = 0 := by
    rw [hz, h0]
  refine ⟨hden, ?_⟩
  unfold cutoffConnected
  rw [hden, div_zero, div_zero, zero_pow (by norm_num), sub_zero, zero_mul]

/-! ### Provenance Records -/

/--
**Summary:** Complete classification of the fixed-cutoff (`β → +∞`) connected rotor
susceptibility across all symmetric cutoffs `N`, twists `θ = 2πt`, shifts `s`, and `m ≠ 0`:
it vanishes iff `D_N(θ) ≠ 0`, and otherwise diverges linearly in `β` with nonzero,
`N`-independent coefficient `-S_1^2 / (4 π^4 m^2 (S_2 + 2 s S_1)^2)`.
- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L161-L164` (`Ai:2025quf#EQ-02`)
- **Extension Of:** `ANOM-001-04` / `T001-16`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: medium`
-/
def cutoffConnected_tendsto_zero_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.FixedCutoffClassification.cutoffConnected_tendsto_zero_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

def cutoffConnected_odd_rat_diverges_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.FixedCutoffClassification.cutoffConnected_odd_rat_diverges"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

end

end LeanHEP.Topics.StrongCP.FixedCutoffClassification
