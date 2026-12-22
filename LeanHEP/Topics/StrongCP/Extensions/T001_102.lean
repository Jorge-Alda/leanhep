/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Defs.SectorPartition
import LeanHEP.Topics.StrongCP.Extensions.T001_92
import LeanHEP.Topics.StrongCP.Extensions.T001_93
import LeanHEP.Topics.StrongCP.Extensions.T001_97

/-!
# One-flavour fermion correlator under both orders of limits (`T001-102`)

`Ai:2020ptm` (arXiv:2001.07152v5, `CPlimits.tex`), `EQ-02` (L1132-1151), `EQ-03` (L1159-1162),
`EQ-04` (L1193-1201), `EQ-05` (L1234-1254) and `CLAIM-01` (L1272-1307).

## Model

The instanton-gas sums over `(n, n̄)` are an input: `zTerm` and `corrTerm` are their summands.
Spacetime arguments are suppressed. `h` and `S` are complex numbers standing for `h̄(x,x')` and
`iS_{0inst}(x,x')`, and the correlator takes values in a complex algebra with `γ⁵² = 1`,
`P_L = (1 - γ⁵)/2`, `P_R = (1 + γ⁵)/2`. The Dirac structure of `iS_{0inst}` is not modelled.
`y` stands for the paper's `iκ` (or `κ` in Euclidean form) and `V` for `VT`; both may be complex.
`twist α θ = -e^{i(α+θ)}` is the phase per unit charge, so
`dirichletSum N (twist α θ) = ∑_{|d| ≤ N} (-1)^d e^{id(α+θ)}` is the leading phase sum. A cutoff is
called exceptional when this sum vanishes, and regular otherwise.

## Results

1. *Fixed sector.* `hasSum_sectorZ` (all complex `y`, `V`) and `hasSum_sectorCorr` (`V ≠ 0`,
   `m ≠ 0`) resum the double sums at fixed `n - n̄` into `besselIC`. `P_L` comes with order `d + 1`
   and `P_R` with order `d - 1`. For real `t` the weights `poissonWeight t` of
   `T001_92` sum to `besselIC d (2t)` (`hasSum_real_weights`), and for real `y`, `V`
   `sectorZ_eq_realSectorModel` identifies `sectorZ` with a `PhaseFactorizedSectorModel` at angle
   `α + θ + π`.
2. *Fixed cutoff, infinite volume.* `tendsto_normCorr_euclidean` takes `y = κ > 0` and real volume
   `x → +∞`. `tendsto_normCorr_minkowski` takes `y = iκ` and `V = x e^{-iε}` with fixed
   `0 < ε < π`: the volume is rotated in numerator and denominator alike, and the prefactor `y` is
   not. In both cases, at every cutoff and angle, the denominator is nonzero for all sufficiently
   large `x`, and the ratio tends to `volumeLimit`. This is
   `regularLimit = S + (h y/m) e^{-iαγ⁵}` at regular cutoffs. At exceptional cutoffs it is
   `exceptionalLimit`, where the `P_L` and `P_R` coefficients of the `h` term acquire the factors
   `1 + 2c` and `1 - 2c` with `c = (1 - twist)/(1 + twist)`. The factor `c` comes from the
   first correction to the Bessel ratios, `besselIC_correction`.
   `tendsto_normCorr_of_ray` covers any path `2yV = ρ e^{iφ}` with fixed `|φ| < π/2`, `ρ → +∞` and
   fixed `y`. The rays `ε = 0` and `ε = π` are not treated.
3. *Outer limit.* For `h = 0` every fixed-cutoff limit is `S` (`volumeLimit_zero`). For `h ≠ 0`,
   `y ≠ 0`, `m ≠ 0` in a nontrivial algebra with Hausdorff topology, the limit `N → ∞` exists
   exactly when `α + θ` is not of the form `πp/r` with `p`, `r` odd and `r ∤ p`
   (`outer_limit_exists_iff_angle`), and then equals `regularLimit`. At fixed `N` and `α`, all
   `θ'` in a punctured neighbourhood of a given `θ` give regular angles, so the prescription at
   L1219-1224 (volume limit at general angle, then `θ' → θ`) returns `regularLimit` at every angle
   (`generic_angle_prescription`). At exceptional cutoffs this differs from the limit at the fixed
   angle when `h`, `y`, `m ≠ 0` and the algebra is nontrivial
   (`exceptionalLimit_ne_regularLimit`).
4. *All sectors first.* `hasSum_double_Z` (all complex `y`, `V`) and `hasSum_double_corr`
   (`V ≠ 0`, `m ≠ 0`) evaluate the unrestricted double sums, and `hasSum_all_Z` and
   `hasSum_all_corr` the sums of the sector results. `tendsto_normCorr_cutoff` shows that at fixed
   `y`, `V` the normalized correlator tends, as `N → ∞`, to
   `sumFirstValue = S - (h y/m) e^{iθγ⁵}`, which does not depend on `V`. For `h`, `y`, `m ≠ 0` in a
   nontrivial algebra it equals `regularLimit` exactly when `e^{i(α+θ)} = -1` (`orders_agree_iff`).
5. *Chiral phases.* `rotate g5 g X = e^{-igγ⁵} X e^{-igγ⁵}` acts on propagator-type elements, and
   on mass-type elements it is the rotation by `-g`. "Removes the phase" means that the rotated
   element is a complex multiple of `1`. The statements below, except the first, assume that both
   projectors are nonzero and that `h`, `y`, `m ≠ 0`.
   * At regular cutoffs the `h` term has the phase of the inverse mass, and one rotation removes
     both at every angle (`volume_first_common_rotation`, for nonzero projectors).
   * At exceptional cutoffs no rotation removes both (`exceptional_no_common_rotation`).
   * With all sectors summed first, a common rotation exists exactly when `α + θ ∈ πℤ`
     (`sum_first_common_rotation_iff`).

   `EffectiveOperatorMatching` states the matching to an effective operator (L1272-1307) as a
   hypothesis, and `effective_mass_common_rotation_iff` uses it. The matching is not derived, and
   no statement about `CP` violation or any QCD observable is made.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_102

noncomputable section

open Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions.T001_92 (instantonPair instantonPair_sub poissonWeight)
open LeanHEP.Topics.StrongCP.Extensions.T001_93 (pairOfIntNat pairEquivIntNat)
open LeanHEP.Topics.StrongCP.Extensions.T001_97

/-- Remainder in `I₀ - I₁`. -/
def quadRem (z : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..Real.pi,
    Complex.exp (z * (Real.cos t : ℂ)) * ((1 - Real.cos t) ^ 2 : ℝ)

lemma besselIC_zero_sub_one (z : ℂ) :
    besselIC 0 z - besselIC 1 z = (besselIC 0 z - besselIC 2 z) / 4 + quadRem z / 2 := by
  have h : (4 : ℂ) * (besselIC 0 z - besselIC 1 z) - (besselIC 0 z - besselIC 2 z)
      - 2 * quadRem z = 0 := by
    unfold besselIC quadRem
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub, ← intervalIntegral.integral_sub,
      ← intervalIntegral.integral_sub]
    · convert intervalIntegral.integral_zero (a := (0:ℝ)) (b := Real.pi) (E := ℂ) using 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      have h2 : Real.cos (((2 : ℤ) : ℝ) * t) = 2 * Real.cos t ^ 2 - 1 := by
        push_cast; exact Real.cos_two_mul t
      simp only [h2]
      push_cast
      simp
      ring
    all_goals
      apply Continuous.intervalIntegrable
      fun_prop
  linear_combination h / 4

lemma quadRem_bound {z : ℂ} (hz : 0 < z.re) :
    ‖quadRem z‖ ≤ 16 / z.re ^ 2 * Real.exp z.re := by
  have hpt : ∀ t ∈ Set.uIoc 0 Real.pi,
      ‖Complex.exp (z * (Real.cos t : ℂ)) * (((1 - Real.cos t) ^ 2 : ℝ) : ℂ)‖ ≤
        16 / z.re ^ 2 * Real.exp z.re := by
    intro t _
    set a := 1 - Real.cos t with ha
    have ha0 : 0 ≤ a := by linarith [Real.cos_le_one t]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hre : (z * (Real.cos t : ℂ)).re = z.re - z.re * a := by
      rw [Complex.re_mul_ofReal, ha]; ring
    rw [hre, Real.exp_sub]
    have hx := Real.quadratic_le_exp_of_nonneg (x := z.re * a) (by positivity)
    have hx2 : (z.re * a) ^ 2 ≤ 16 * Real.exp (z.re * a) := by nlinarith [sq_nonneg (z.re * a)]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have := mul_le_mul_of_nonneg_left hx2 (Real.exp_pos z.re).le
    nlinarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  unfold quadRem
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [sub_zero, abs_of_pos Real.pi_pos] at h
  rw [inv_mul_le_iff₀ Real.pi_pos]
  linarith

def ray (φ R : ℝ) : ℂ := (R : ℂ) * Complex.exp (Complex.I * φ)

lemma ray_re (φ R : ℝ) : (ray φ R).re = R * Real.cos φ := by
  unfold ray
  rw [Complex.re_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

lemma norm_ray (φ : ℝ) {R : ℝ} (hR : 0 ≤ R) : ‖ray φ R‖ = R := by
  unfold ray
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hR]

lemma besselIC_recurrence (d : ℤ) (z : ℂ) :
    z * (besselIC (d - 1) z - besselIC (d + 1) z) = 2 * d * besselIC d z := by
  have hibp : ∫ t in (0 : ℝ)..Real.pi, (Complex.exp (z * (Real.cos t : ℂ)) * (Real.cos (d * t) : ℂ) * d
      - z * Real.sin t * Complex.exp (z * (Real.cos t : ℂ)) * (Real.sin (d * t) : ℂ)) = 0 := by
    have hd : ∀ t ∈ Set.uIcc 0 Real.pi, HasDerivAt
        (fun t : ℝ => Complex.exp (z * (Real.cos t : ℂ)) * (Real.sin (d * t) : ℂ))
        (Complex.exp (z * (Real.cos t : ℂ)) * (Real.cos (d * t) : ℂ) * d
      - z * Real.sin t * Complex.exp (z * (Real.cos t : ℂ)) * (Real.sin (d * t) : ℂ)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) ((-Real.sin t : ℝ) : ℂ) t :=
        (Real.hasDerivAt_cos t).ofReal_comp
      have h2 : HasDerivAt (fun t : ℝ => (Real.sin (d * t) : ℂ))
          ((Real.cos (d * t) * d : ℝ) : ℂ) t := by
        have h3 : HasDerivAt (fun t : ℝ => (d : ℝ) * t) d t := by
          simpa using (hasDerivAt_id t).const_mul (d : ℝ)
        exact h3.sin.ofReal_comp
      have h4 := ((h1.const_mul z).cexp).mul h2
      convert h4 using 1
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp [Real.sin_int_mul_pi]
  have h : z * (besselIC (d - 1) z - besselIC (d + 1) z) - 2 * d * besselIC d z = 0 := by
    have h0 := congrArg (fun w => -2 * (Real.pi : ℂ)⁻¹ * w) hibp
    simp only [mul_zero] at h0
    rw [← h0]
    unfold besselIC
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      have e1 : Real.cos (((d - 1 : ℤ) : ℝ) * t) =
          Real.cos (d * t) * Real.cos t + Real.sin (d * t) * Real.sin t := by
        push_cast; rw [sub_mul, one_mul, Real.cos_sub]
      have e2 : Real.cos (((d + 1 : ℤ) : ℝ) * t) =
          Real.cos (d * t) * Real.cos t - Real.sin (d * t) * Real.sin t := by
        push_cast; rw [add_mul, one_mul, Real.cos_add]
      simp only [e1, e2]
      push_cast
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  exact sub_eq_zero.1 h

/-- First correction along a ray in the open right half-plane. -/
theorem besselIC_correction {φ : ℝ} (hφ : |φ| < Real.pi / 2) (d : ℤ) :
    Tendsto (fun R : ℝ => ray φ R * (besselIC d (ray φ R) / besselIC 0 (ray φ R) - 1))
      atTop (𝓝 (-(d : ℂ) ^ 2 / 2)) := by
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hφ).1, (abs_lt.1 hφ).2⟩
  have hratio : ∀ s : ℤ, Tendsto (fun R : ℝ => besselIC s (ray φ R) / besselIC 0 (ray φ R))
      atTop (𝓝 1) := fun s => by
    simpa [ray] using (besselIC_ratio_tendsto_one hφ 0 s).2
  have hne : ∀ᶠ R : ℝ in atTop, besselIC 0 (ray φ R) ≠ 0 := (besselIC_ratio_tendsto_one hφ 0 0).1
  have hquad : Tendsto (fun R : ℝ => ray φ R * (quadRem (ray φ R) / besselIC 0 (ray φ R)))
      atTop (𝓝 0) := by
    have hg : 0 < ‖gaussRay φ‖ := norm_pos_iff.2 (gaussRay_ne_zero hφ)
    have has := (besselIC_asymp_ray hφ 0).norm
    have hlow := has.eventually_const_lt (show ‖gaussRay φ‖ / 2 < ‖gaussRay φ‖ by linarith)
    set K := Real.pi * 16 / Real.cos φ ^ 2 / (‖gaussRay φ‖ / 2) with hK
    have hKlim : Tendsto (fun R : ℝ => K / √R) atTop (𝓝 0) :=
      Real.tendsto_sqrt_atTop.const_div_atTop K
    refine squeeze_zero_norm' ?_ hKlim
    filter_upwards [hlow, eventually_gt_atTop 0, hne] with R hR hR0 hne0
    have hsq : 0 < √R := Real.sqrt_pos.2 hR0
    have hre : (ray φ R).re = R * Real.cos φ := ray_re φ R
    have hq := quadRem_bound (z := ray φ R) (by rw [hre]; positivity)
    have hexp : ‖Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ))‖ =
        (Real.exp (ray φ R).re)⁻¹ := by
      rw [Complex.norm_exp, ← Real.exp_neg, neg_mul, Complex.neg_re]; rfl
    rw [norm_mul, norm_mul, norm_mul, hexp, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hsq.le] at hR
    change ‖gaussRay φ‖ / 2 < Real.pi * √R * (Real.exp (ray φ R).re)⁻¹ * ‖besselIC 0 (ray φ R)‖ at hR
    have hI : 0 < ‖besselIC 0 (ray φ R)‖ := norm_pos_iff.2 hne0
    rw [norm_mul, norm_div, norm_ray φ hR0.le, ← mul_div_assoc, div_le_div_iff₀ hI hsq]
    have hE := Real.exp_pos (ray φ R).re
    have hR' : ‖gaussRay φ‖ / 2 * Real.exp (ray φ R).re <
        Real.pi * √R * ‖besselIC 0 (ray φ R)‖ := by
      have := mul_lt_mul_of_pos_right hR hE
      refine this.trans_eq ?_
      field_simp
    calc R * ‖quadRem (ray φ R)‖ * √R
        ≤ R * (16 / (ray φ R).re ^ 2 * Real.exp (ray φ R).re) * √R := by gcongr
      _ = 16 / Real.cos φ ^ 2 / (‖gaussRay φ‖ / 2) *
            (‖gaussRay φ‖ / 2 * Real.exp (ray φ R).re) * (√R / R) := by
          rw [hre]; field_simp
      _ ≤ 16 / Real.cos φ ^ 2 / (‖gaussRay φ‖ / 2) *
            (Real.pi * √R * ‖besselIC 0 (ray φ R)‖) * (√R / R) := by gcongr
      _ = K * ‖besselIC 0 (ray φ R)‖ := by
          have : √R * √R = R := Real.mul_self_sqrt hR0.le
          rw [hK]; field_simp; rw [Real.sq_sqrt hR0.le]
  -- two-step recurrence
  have hstep : ∀ s : ℤ, Tendsto (fun R : ℝ => ray φ R *
      ((besselIC (s - 1) (ray φ R) - besselIC (s + 1) (ray φ R)) / besselIC 0 (ray φ R)))
      atTop (𝓝 (2 * s)) := fun s => by
    have h := (hratio s).const_mul (2 * (s : ℂ))
    rw [mul_one] at h
    refine h.congr fun R => ?_
    rw [← mul_div_assoc, ← mul_div_assoc, besselIC_recurrence]
  have hzero : Tendsto (fun R : ℝ => ray φ R * (besselIC 0 (ray φ R) / besselIC 0 (ray φ R) - 1))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hne] with R hR
    rw [div_self hR]; ring
  have hone : Tendsto (fun R : ℝ => ray φ R * (besselIC 1 (ray φ R) / besselIC 0 (ray φ R) - 1))
      atTop (𝓝 (-(1 : ℂ) / 2)) := by
    have h := ((hstep 1).div_const 4).add (hquad.div_const 2) |>.neg
    norm_num at h
    refine (h.congr' ?_).trans (by norm_num)
    filter_upwards [hne] with R hR
    have h01 := besselIC_zero_sub_one (ray φ R)
    field_simp
    linear_combination (8 : ℂ) * ray φ R * h01
  have hnat : ∀ n : ℕ,
      Tendsto (fun R : ℝ => ray φ R * (besselIC (n : ℤ) (ray φ R) / besselIC 0 (ray φ R) - 1))
      atTop (𝓝 (-((n : ℤ) : ℂ) ^ 2 / 2)) := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa using hzero
    | one => simpa using hone
    | more n ih _ =>
      have h := ih.sub (hstep ((n : ℤ) + 1))
      have e1 : (n : ℤ) + 1 - 1 = n := by ring
      have e2 : (n : ℤ) + 1 + 1 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2] at h
      convert h using 1
      · funext R; ring
      · push_cast; ring_nf
  rcases le_total 0 d with h | h
  · lift d to ℕ using h
    exact hnat d
  · have h2 := hnat (-d).toNat
    have e : (((-d).toNat : ℕ) : ℤ) = -d := by omega
    rw [e] at h2
    simpa [besselIC_neg_order] using h2
/-! ## Fixed-cutoff ratios of Bessel sums along a ray -/

/-- `∑_{|d| ≤ N} q^d I_{d+σ}(z)`. -/
def shiftSum (N : ℕ) (q : ℂ) (σ : ℤ) (z : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), q ^ d * besselIC (d + σ) z

lemma shiftSum_div_tendsto {φ : ℝ} (hφ : |φ| < Real.pi / 2) (N : ℕ) (q : ℂ) (σ : ℤ) :
    Tendsto (fun R : ℝ => shiftSum N q σ (ray φ R) / besselIC 0 (ray φ R)) atTop
      (𝓝 (dirichletSum N q)) := by
  have h : ∀ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Tendsto (fun R : ℝ =>
      q ^ d * (besselIC (d + σ) (ray φ R) / besselIC 0 (ray φ R))) atTop (𝓝 (q ^ d)) := by
    intro d _
    have h := ((besselIC_ratio_tendsto_one hφ 0 (d + σ)).2).const_mul (q ^ d)
    simpa [ray] using h
  refine (tendsto_sum_finset _ _ _ h).congr fun R => ?_
  unfold shiftSum
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => (mul_div_assoc _ _ _).symm

lemma mul_shiftSum_div_tendsto {φ : ℝ} (hφ : |φ| < Real.pi / 2) (N : ℕ) (q : ℂ) (σ : ℤ)
    (hD : dirichletSum N q = 0) :
    Tendsto (fun R : ℝ => ray φ R * (shiftSum N q σ (ray φ R) / besselIC 0 (ray φ R))) atTop
      (𝓝 (-(momentSum 2 N q + 2 * σ * momentSum 1 N q) / 2)) := by
  have h : ∀ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Tendsto (fun R : ℝ =>
      q ^ d * (ray φ R * (besselIC (d + σ) (ray φ R) / besselIC 0 (ray φ R) - 1))) atTop
      (𝓝 (q ^ d * (-((d + σ : ℤ) : ℂ) ^ 2 / 2))) := fun d _ =>
    (besselIC_correction hφ (d + σ)).const_mul (q ^ d)
  have hsum := tendsto_sum_finset _ _ _ h
  have hval : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), q ^ d * (-((d + σ : ℤ) : ℂ) ^ 2 / 2) =
      -(momentSum 2 N q + 2 * σ * momentSum 1 N q) / 2 := by
    have e : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), q ^ d * (-((d + σ : ℤ) : ℂ) ^ 2 / 2) =
        -(momentSum 2 N q + 2 * σ * momentSum 1 N q + σ ^ 2 * dirichletSum N q) / 2 := by
      unfold momentSum dirichletSum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      push_cast; ring
    rw [e, hD]; ring
  rw [hval] at hsum
  refine hsum.congr fun R => ?_
  have e : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      q ^ d * (ray φ R * (besselIC (d + σ) (ray φ R) / besselIC 0 (ray φ R) - 1)) =
      ray φ R * (shiftSum N q σ (ray φ R) / besselIC 0 (ray φ R))
        - ray φ R * dirichletSum N q := by
    unfold shiftSum dirichletSum
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [e, hD]; ring

lemma moments_of_root {N : ℕ} {q : ℂ} (hq : q ≠ 0) (hD : dirichletSum N q = 0) :
    q + 1 ≠ 0 ∧ momentSum 2 N q ≠ 0 ∧
      momentSum 1 N q / momentSum 2 N q = (1 - q) / (1 + q) := by
  obtain ⟨hpow, hne⟩ := (dirichletSum_eq_zero_iff N hq).1 hD
  obtain ⟨h1, h2, h3⟩ := momentSum_at_root N hq hpow hne
  have hq1 : q + 1 ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h, Odd.neg_one_pow ⟨N, rfl⟩] at hpow
    norm_num at hpow
  have hsub : q - 1 ≠ 0 := sub_ne_zero.2 hne
  have hNq : (2 * N + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * N + 1 ≠ 0)
  have hz : q ^ (-(N : ℤ)) ≠ 0 := zpow_ne_zero _ hq
  have hq1' : 1 + q ≠ 0 := by rwa [add_comm]
  refine ⟨hq1, h3, ?_⟩
  rw [h1, h2]
  field_simp
  ring

/-- Limits of the truncated ratio along a ray in the open right half-plane, at every cutoff. -/
theorem shiftSum_ratio_tendsto {φ : ℝ} (hφ : |φ| < Real.pi / 2) (N : ℕ) {q : ℂ} (hq : q ≠ 0)
    (σ : ℤ) :
    (∀ᶠ R : ℝ in atTop, shiftSum N q 0 (ray φ R) ≠ 0) ∧
    Tendsto (fun R : ℝ => shiftSum N q σ (ray φ R) / shiftSum N q 0 (ray φ R)) atTop
      (𝓝 (if dirichletSum N q = 0 then 1 + 2 * σ * ((1 - q) / (1 + q)) else 1)) := by
  have hne : ∀ᶠ R : ℝ in atTop, besselIC 0 (ray φ R) ≠ 0 := (besselIC_ratio_tendsto_one hφ 0 0).1
  split_ifs with hD
  · obtain ⟨-, h2, h3⟩ := moments_of_root hq hD
    have hden := mul_shiftSum_div_tendsto hφ N q 0 hD
    have hnum := mul_shiftSum_div_tendsto hφ N q σ hD
    simp only [Int.cast_zero, mul_zero, zero_mul, add_zero] at hden
    have hdne : -(momentSum 2 N q) / 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 h2) two_ne_zero
    refine ⟨?_, ?_⟩
    · filter_upwards [hden.eventually_ne hdne] with R hR h0
      exact hR (by rw [h0]; simp)
    · have h := hnum.div hden hdne
      have hval : -(momentSum 2 N q + 2 * σ * momentSum 1 N q) / 2 / (-(momentSum 2 N q) / 2) =
          1 + 2 * σ * ((1 - q) / (1 + q)) := by
        rw [← h3]; field_simp
      rw [hval] at h
      refine h.congr' ?_
      filter_upwards [hne, eventually_gt_atTop 0] with R hR hR0
      have hray : ray φ R ≠ 0 := by rw [← norm_pos_iff, norm_ray φ hR0.le]; exact hR0
      simp only [Pi.div_apply]
      rw [mul_div_mul_left _ _ hray, div_div_div_cancel_right₀ hR]
  · have hden := shiftSum_div_tendsto hφ N q 0
    have hnum := shiftSum_div_tendsto hφ N q σ
    refine ⟨?_, ?_⟩
    · filter_upwards [hden.eventually_ne hD] with R hR h0
      exact hR (by rw [h0]; simp)
    · have h := hnum.div hden hD
      rw [div_self hD] at h
      refine h.congr' ?_
      filter_upwards [hne] with R hR
      simp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ hR]

/-! ## Sector sums for complex volume argument -/

lemma pair_term_eq (w : ℂ) (d : ℤ) (k : ℕ) :
    w ^ ((instantonPair d k).1 + (instantonPair d k).2) /
      (((instantonPair d k).1.factorial : ℂ) * ((instantonPair d k).2.factorial : ℂ)) =
    w ^ (d.natAbs + 2 * k) / ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)) := by
  unfold instantonPair
  split_ifs with h
  · have : d.toNat = d.natAbs := by omega
    simp only [this]
    rw [show d.natAbs + k + k = d.natAbs + 2 * k by ring, mul_comm (k.factorial : ℂ)]
  · have : (-d).toNat = d.natAbs := by omega
    simp only [this]
    rw [show k + (d.natAbs + k) = d.natAbs + 2 * k by ring]

/-- `∑_{n - n̄ = d} w^{n+n̄}/(n! n̄!) = I_d(2w)` for every complex `w`. -/
theorem hasSum_pair (d : ℤ) (w : ℂ) :
    HasSum (fun k : ℕ => w ^ ((instantonPair d k).1 + (instantonPair d k).2) /
      (((instantonPair d k).1.factorial : ℂ) * ((instantonPair d k).2.factorial : ℂ)))
      (besselIC d (2 * w)) := by
  have h := (summable_besselISer_term d (2 * w)).hasSum
  rw [besselIC_eq_besselISer]
  unfold besselISer
  refine h.congr_fun fun k => ?_
  rw [pair_term_eq, mul_div_cancel_left₀ w two_ne_zero]

/-- First moment in `n̄`: the index is raised by one. -/
theorem hasSum_pair_snd (d : ℤ) (w : ℂ) :
    HasSum (fun k : ℕ => ((instantonPair d k).2 : ℂ) *
      (w ^ ((instantonPair d k).1 + (instantonPair d k).2) /
      (((instantonPair d k).1.factorial : ℂ) * ((instantonPair d k).2.factorial : ℂ))))
      (w * besselIC (d + 1) (2 * w)) := by
  have h := (hasSum_pair (d + 1) w).mul_left w
  simp only [pair_term_eq] at h ⊢
  by_cases hd : 0 ≤ d
  · have hl : ∀ k, (instantonPair d k).2 = k := fun k => by simp [instantonPair, hd]
    simp only [hl]
    have h2 := (hasSum_nat_add_iff (f := fun k : ℕ => (k : ℂ) *
      (w ^ (d.natAbs + 2 * k) / ((k.factorial : ℂ) * ((d.natAbs + k).factorial : ℂ)))) 1
      (g := w * besselIC (d + 1) (2 * w))).1 ?_
    · simpa using h2
    · refine h.congr_fun fun k => ?_
      have e : (d + 1).natAbs = d.natAbs + 1 := by omega
      rw [e, Nat.factorial_succ, show d.natAbs + (k + 1) = d.natAbs + 1 + k by ring]
      have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
      have h2 : ((d.natAbs + 1 + k).factorial : ℂ) ≠ 0 := by
        exact_mod_cast (d.natAbs + 1 + k).factorial_ne_zero
      have h3 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      rw [Nat.cast_mul]
      field_simp
      ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, d = -((m : ℤ) + 1) := ⟨(-d - 1).toNat, by omega⟩
    have hl : ∀ k, (instantonPair d k).2 = m + 1 + k := fun k => by
      simp only [instantonPair, hd, ↓reduceIte]; omega
    simp only [hl]
    refine h.congr_fun fun k => ?_
    have e1 : (d + 1).natAbs = m := by omega
    have e2 : d.natAbs = m + 1 := by omega
    rw [e1, e2, show m + 1 + k = (m + k) + 1 by ring, Nat.factorial_succ]
    have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : ((m + k).factorial : ℂ) ≠ 0 := by exact_mod_cast (m + k).factorial_ne_zero
    have h3 : ((m + k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (m + k).succ_ne_zero
    rw [Nat.cast_mul]
    field_simp
    ring

/-- First moment in `n`: the index is lowered by one. -/
theorem hasSum_pair_fst (d : ℤ) (w : ℂ) :
    HasSum (fun k : ℕ => ((instantonPair d k).1 : ℂ) *
      (w ^ ((instantonPair d k).1 + (instantonPair d k).2) /
      (((instantonPair d k).1.factorial : ℂ) * ((instantonPair d k).2.factorial : ℂ))))
      (w * besselIC (d - 1) (2 * w)) := by
  have h := (hasSum_pair_snd d w).add ((hasSum_pair d w).mul_left (d : ℂ))
  have hval : w * besselIC (d + 1) (2 * w) + d * besselIC d (2 * w) =
      w * besselIC (d - 1) (2 * w) := by
    linear_combination -(1 / 2 : ℂ) * besselIC_recurrence d (2 * w)
  rw [hval] at h
  refine h.congr_fun fun k => ?_
  have e : ((instantonPair d k).1 : ℂ) = (instantonPair d k).2 + d := by
    have := instantonPair_sub d k
    have h2 : (((instantonPair d k).1 : ℤ) : ℂ) = (((instantonPair d k).2 : ℤ) : ℂ) + (d : ℂ) := by
      exact_mod_cast (by omega : ((instantonPair d k).1 : ℤ) = (instantonPair d k).2 + d)
    simpa using h2
  rw [e]; ring

lemma besselIC_neg_arg_zpow (d : ℤ) (z : ℂ) : besselIC d (-z) = (-1 : ℂ) ^ d * besselIC d z := by
  rw [besselIC_neg_arg]
  congr 1
  rcases Int.natAbs_eq d with h | h
  · conv_rhs => rw [h, zpow_natCast]
  · conv_rhs => rw [h, zpow_neg, zpow_natCast]
    rcases neg_one_pow_eq_or ℂ d.natAbs with h2 | h2 <;> rw [h2] <;> norm_num

/-- Complex bilateral generating function `∑_d q^d I_d(2w) = exp(w(q + q⁻¹))` for `q ≠ 0`. -/
theorem hasSum_genFun (w : ℂ) {q : ℂ} (hq : q ≠ 0) :
    HasSum (fun d : ℤ => q ^ d * besselIC d (2 * w)) (Complex.exp (w * (q + q⁻¹))) := by
  let a : ℕ → ℂ := fun n => (w * q) ^ n / (n.factorial : ℂ)
  let b : ℕ → ℂ := fun n => (w * q⁻¹) ^ n / (n.factorial : ℂ)
  have hs : ∀ u : ℂ, Summable fun n : ℕ => ‖u ^ n / (n.factorial : ℂ)‖ := fun u =>
    NormedSpace.norm_expSeries_div_summable u
  have he : ∀ u : ℂ, ∑' n : ℕ, u ^ n / (n.factorial : ℂ) = Complex.exp u := fun u => by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hab : HasSum (fun p : ℕ × ℕ => a p.1 * b p.2) (Complex.exp (w * (q + q⁻¹))) := by
    have h := (summable_mul_of_summable_norm (hs (w * q)) (hs (w * q⁻¹))).hasSum
    rw [← tsum_mul_tsum_of_summable_norm (hs (w * q)) (hs (w * q⁻¹)), he, he, ← Complex.exp_add,
      ← mul_add] at h
    exact h
  have h2 := (pairEquivIntNat.symm.hasSum_iff (f := fun p : ℕ × ℕ => a p.1 * b p.2)).2 hab
  refine HasSum.prod_fiberwise h2 fun d => ?_
  refine ((hasSum_pair d w).mul_left (q ^ d)).congr_fun fun k => ?_
  have hp : pairEquivIntNat.symm (d, k) = instantonPair d k := rfl
  simp only [Function.comp_apply, hp, a, b]
  have hsub := instantonPair_sub d k
  set n := (instantonPair d k).1
  set l := (instantonPair d k).2
  have hz : q ^ d = q ^ n * (q⁻¹) ^ l := by
    rw [← hsub, zpow_sub₀ hq, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  rw [hz, pow_add, mul_pow, mul_pow]
  ring

/-! ## Chiral algebra -/

section Chiral

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `P_L = (1 - γ⁵)/2`. -/
def projL (g5 : R) : R := (1 / 2 : ℂ) • (1 - g5)

/-- `P_R = (1 + γ⁵)/2`. -/
def projR (g5 : R) : R := (1 / 2 : ℂ) • (1 + g5)

/-- `a P_L + b P_R`. -/
def chi (g5 : R) (a b : ℂ) : R := a • projL g5 + b • projR g5

lemma projL_add_projR (g5 : R) : projL g5 + projR g5 = 1 := by
  unfold projL projR
  rw [← smul_add, show (1 - g5) + (1 + g5) = (2 : ℂ) • (1 : R) by rw [two_smul]; abel, smul_smul]
  norm_num

lemma projL_sq {g5 : R} (hg : g5 * g5 = 1) : projL g5 * projL g5 = projL g5 := by
  unfold projL
  rw [smul_mul_smul_comm, show (1 - g5) * (1 - g5) = (2 : ℂ) • (1 - g5) by
    rw [sub_mul, mul_sub, mul_sub, hg, two_smul]; simp; abel, smul_smul]
  norm_num

lemma projR_sq {g5 : R} (hg : g5 * g5 = 1) : projR g5 * projR g5 = projR g5 := by
  unfold projR
  rw [smul_mul_smul_comm, show (1 + g5) * (1 + g5) = (2 : ℂ) • (1 + g5) by
    rw [add_mul, mul_add, mul_add, hg, two_smul]; simp; abel, smul_smul]
  norm_num

lemma projL_mul_projR {g5 : R} (hg : g5 * g5 = 1) : projL g5 * projR g5 = 0 := by
  unfold projL projR
  rw [smul_mul_smul_comm, show (1 - g5) * (1 + g5) = 0 by
    rw [sub_mul, mul_add, mul_add, hg]; simp [add_comm], smul_zero]

lemma projR_mul_projL {g5 : R} (hg : g5 * g5 = 1) : projR g5 * projL g5 = 0 := by
  unfold projL projR
  rw [smul_mul_smul_comm, show (1 + g5) * (1 - g5) = 0 by
    rw [add_mul, mul_sub, mul_sub, hg]; simp, smul_zero]

lemma chi_same (g5 : R) (a : ℂ) : chi g5 a a = a • (1 : R) := by
  unfold chi; rw [← smul_add, projL_add_projR]

lemma chi_add (g5 : R) (a b c d : ℂ) : chi g5 a b + chi g5 c d = chi g5 (a + c) (b + d) := by
  unfold chi; rw [add_smul, add_smul]; abel

lemma smul_chi (g5 : R) (c a b : ℂ) : c • chi g5 a b = chi g5 (c * a) (c * b) := by
  unfold chi; rw [smul_add, smul_smul, smul_smul]

lemma chi_mul {g5 : R} (hg : g5 * g5 = 1) (a b c d : ℂ) :
    chi g5 a b * chi g5 c d = chi g5 (a * c) (b * d) := by
  unfold chi
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, projL_sq hg, projR_sq hg, projL_mul_projR hg, projR_mul_projL hg]
  simp

lemma chi_sum {ι : Type*} (g5 : R) (s : Finset ι) (a b : ι → ℂ) :
    ∑ i ∈ s, chi g5 (a i) (b i) = chi g5 (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  unfold chi; rw [Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_smul]

/-- When both projectors are nonzero, the two coefficients are determined by the element. -/
lemma chi_inj {g5 : R} (hg : g5 * g5 = 1) (hL : projL g5 ≠ 0) (hR : projR g5 ≠ 0)
    {a b c d : ℂ} : chi g5 a b = chi g5 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 := congrArg (· * projL g5) h
    have h2 := congrArg (· * projR g5) h
    simp only [chi, add_mul, smul_mul_assoc, projL_sq hg, projR_sq hg, projL_mul_projR hg,
      projR_mul_projL hg, smul_zero, add_zero, zero_add] at h1 h2
    exact ⟨smul_left_injective ℂ hL h1, smul_left_injective ℂ hR h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- `e^{ib} P_L + e^{-ib} P_R`, the matrix `e^{-ibγ⁵}`. -/
def chiralPhase (g5 : R) (b : ℝ) : R :=
  chi g5 (Complex.exp (Complex.I * b)) (Complex.exp (-(Complex.I * b)))

lemma chiralPhase_eq_cos_sin (g5 : R) (b : ℝ) :
    chiralPhase g5 b = (Real.cos b : ℂ) • (1 : R) - (Complex.I * Real.sin b) • g5 := by
  have h1 : Complex.exp (Complex.I * b) = Real.cos b + Complex.I * Real.sin b := by
    rw [mul_comm, Complex.exp_mul_I]; push_cast; ring
  have h2 : Complex.exp (-(Complex.I * b)) = Real.cos b - Complex.I * Real.sin b := by
    rw [show -(Complex.I * (b : ℂ)) = ((-b : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  unfold chiralPhase chi projL projR
  rw [h1, h2, smul_smul, smul_smul, smul_sub, smul_add]
  module

/-- Chiral rotation of a propagator-type element, `X ↦ e^{-igγ⁵} X e^{-igγ⁵}`. -/
def rotate (g5 : R) (g : ℝ) (X : R) : R := chiralPhase g5 g * X * chiralPhase g5 g

/-- `X` is a complex multiple of the identity, with no `γ⁵` part. -/
def IsScalar (X : R) : Prop := ∃ c : ℂ, X = c • (1 : R)

lemma isScalar_chi_iff {g5 : R} (hg : g5 * g5 = 1) (hL : projL g5 ≠ 0) (hR : projR g5 ≠ 0)
    (a b : ℂ) : IsScalar (chi g5 a b) ↔ a = b := by
  constructor
  · rintro ⟨c, hc⟩
    rw [← chi_same g5 c, chi_inj hg hL hR] at hc
    exact hc.1.trans hc.2.symm
  · rintro rfl
    exact ⟨a, chi_same g5 a⟩

lemma rotate_chi {g5 : R} (hg : g5 * g5 = 1) (g : ℝ) (a b : ℂ) :
    rotate g5 g (chi g5 a b) = chi g5 (Complex.exp (Complex.I * (2 * g)) * a)
      (Complex.exp (-(Complex.I * (2 * g))) * b) := by
  unfold rotate chiralPhase
  rw [chi_mul hg, chi_mul hg]
  congr 1
  · rw [show Complex.I * (2 * (g : ℂ)) = Complex.I * g + Complex.I * g by ring, Complex.exp_add]
    ring
  · rw [show -(Complex.I * (2 * (g : ℂ))) = -(Complex.I * g) + -(Complex.I * g) by ring,
      Complex.exp_add]
    ring

/-- For nonzero projectors and `c ≠ 0`, one rotation makes `c e^{-iαγ⁵}` and `a P_L + b P_R` both
scalar exactly when `a e^{-iα} = b e^{iα}`. -/
lemma common_rotation_chi_iff {g5 : R} (hg : g5 * g5 = 1) (hL : projL g5 ≠ 0)
    (hR : projR g5 ≠ 0) (α : ℝ) {c : ℂ} (hc : c ≠ 0) (a b : ℂ) :
    (∃ g : ℝ, IsScalar (rotate g5 g (c • chiralPhase g5 α)) ∧
      IsScalar (rotate g5 g (chi g5 a b))) ↔
    a * Complex.exp (-(Complex.I * α)) = b * Complex.exp (Complex.I * α) := by
  have hrot : ∀ g : ℝ, IsScalar (rotate g5 g (c • chiralPhase g5 α)) ↔
      Complex.exp (Complex.I * (2 * g)) * Complex.exp (Complex.I * α) =
        Complex.exp (-(Complex.I * (2 * g))) * Complex.exp (-(Complex.I * α)) := by
    intro g
    unfold chiralPhase
    rw [smul_chi, rotate_chi hg, isScalar_chi_iff hg hL hR]
    constructor
    · intro h
      apply mul_left_cancel₀ hc
      linear_combination h
    · intro h
      linear_combination c * h
  have hE : ∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1 := fun z => by
    rw [← Complex.exp_add]; simp
  constructor
  · rintro ⟨g, h1, h2⟩
    rw [hrot] at h1
    rw [rotate_chi hg, isScalar_chi_iff hg hL hR] at h2
    have hne := Complex.exp_ne_zero (Complex.I * (2 * (g : ℂ)))
    apply mul_left_cancel₀ hne
    linear_combination Complex.exp (-(Complex.I * α)) * h2 - b * h1
      + 0 * hE (Complex.I * (2 * (g : ℂ)))
  · intro h
    have e1 : Complex.I * (2 * ((-α / 2 : ℝ) : ℂ)) = -(Complex.I * α) := by push_cast; ring
    refine ⟨-α / 2, ?_, ?_⟩
    · rw [hrot, e1, neg_neg]; ring
    · rw [rotate_chi hg, isScalar_chi_iff hg hL hR, e1, neg_neg]
      linear_combination h

end Chiral

/-! ## One-flavour correlator -/

/-- Sector phase per unit charge, `-e^{i(α+θ)}`. -/
def twist (α θ : ℝ) : ℂ := -Complex.exp (Complex.I * ((α : ℂ) + θ))

lemma twist_ne_zero (α θ : ℝ) : twist α θ ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)

/-- Summand of the partition function for `p = (n, n̄)`. -/
def zTerm (y V : ℂ) (α θ : ℝ) (p : ℕ × ℕ) : ℂ :=
  1 / ((p.2.factorial : ℂ) * (p.1.factorial : ℂ)) * V ^ (p.1 + p.2) * y ^ (p.1 + p.2) *
    (-1) ^ (p.1 + p.2) * Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ))

/-- Closed form of the fixed-sector partition function. -/
def sectorZ (y V : ℂ) (α θ : ℝ) (d : ℤ) : ℂ := twist α θ ^ d * besselIC d (2 * (y * V))

lemma twist_zpow (α θ : ℝ) (d : ℤ) :
    twist α θ ^ d = (-1) ^ d * Complex.exp (Complex.I * d * ((α : ℂ) + θ)) := by
  unfold twist
  rw [neg_eq_neg_one_mul, mul_zpow, ← Complex.exp_intCast_mul]
  congr 2; ring

lemma pair_phase (α θ : ℝ) (d : ℤ) (k : ℕ) :
    Complex.exp (Complex.I * (((instantonPair d k).1 : ℂ) - (instantonPair d k).2) *
      ((α : ℂ) + θ)) = Complex.exp (Complex.I * d * ((α : ℂ) + θ)) := by
  have h : (((instantonPair d k).1 : ℂ) - (instantonPair d k).2) = d := by
    exact_mod_cast instantonPair_sub d k
  rw [h]

/-- The double sum at fixed charge equals `(-1)^d e^{id(α+θ)} I_d(2yV)`, for complex `y`, `V`. -/
theorem hasSum_sectorZ (y V : ℂ) (α θ : ℝ) (d : ℤ) :
    HasSum (fun k : ℕ => zTerm y V α θ (instantonPair d k)) (sectorZ y V α θ d) := by
  have h := (hasSum_pair d (-(y * V))).mul_left (Complex.exp (Complex.I * d * ((α : ℂ) + θ)))
  have hval : Complex.exp (Complex.I * d * ((α : ℂ) + θ)) * besselIC d (2 * -(y * V)) =
      sectorZ y V α θ d := by
    unfold sectorZ
    rw [twist_zpow, mul_neg, besselIC_neg_arg_zpow]; ring
  rw [hval] at h
  refine h.congr_fun fun k => ?_
  unfold zTerm
  rw [pair_phase, neg_pow (y * V), mul_pow]
  ring

/-- For real `t`, the real weights `poissonWeight t` of `T001_92` at fixed charge `d` sum to
`besselIC d (2t)`, which is the real Bessel function by `besselIC_ofReal`. -/
theorem hasSum_real_weights (d : ℤ) (t : ℝ) :
    HasSum (fun k : ℕ => ((poissonWeight t (instantonPair d k) : ℝ) : ℂ))
      (besselIC d (2 * (t : ℂ))) := by
  have h := Complex.hasSum_ofReal.2 (T001_92.hasSum_poissonWeight d t)
  rw [← besselIC_ofReal] at h
  simpa using h

lemma hasSum_exp_series (u : ℂ) :
    HasSum (fun n : ℕ => u ^ n / (n.factorial : ℂ)) (Complex.exp u) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp u

lemma hasSum_exp_moment (u : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) * (u ^ n / (n.factorial : ℂ))) (u * Complex.exp u) := by
  have h2 := (hasSum_nat_add_iff (f := fun n : ℕ => (n : ℂ) * (u ^ n / (n.factorial : ℂ))) 1
    (g := u * Complex.exp u)).1 ?_
  · simpa using h2
  · refine ((hasSum_exp_series u).mul_left u).congr_fun fun k => ?_
    have h1 : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h3 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
    ring

lemma hasSum_prod_mul {a b : ℕ → ℂ} {A B : ℂ} (ha : HasSum a A) (hb : HasSum b B) :
    HasSum (fun p : ℕ × ℕ => a p.1 * b p.2) (A * B) := by
  have hsa := summable_norm_iff.2 ha.summable
  have hsb := summable_norm_iff.2 hb.summable
  have h := (summable_mul_of_summable_norm hsa hsb).hasSum
  rwa [← tsum_mul_tsum_of_summable_norm hsa hsb, ha.tsum_eq, hb.tsum_eq] at h

lemma double_phase (y V : ℂ) (α θ : ℝ) (n l : ℕ) :
    y ^ (n + l) * V ^ (n + l) * (-1) ^ (n + l) *
      Complex.exp (Complex.I * ((n : ℂ) - l) * ((α : ℂ) + θ)) =
    (y * V * twist α θ) ^ n * (y * V * (twist α θ)⁻¹) ^ l := by
  have e : Complex.exp (Complex.I * ((n : ℂ) - l) * ((α : ℂ) + θ)) =
      Complex.exp (Complex.I * ((α : ℂ) + θ)) ^ n *
        (Complex.exp (Complex.I * ((α : ℂ) + θ)))⁻¹ ^ l := by
    rw [← Complex.exp_neg, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul,
      ← Complex.exp_add]
    congr 1; ring
  rw [e]
  unfold twist
  rw [inv_neg, mul_neg, mul_neg, neg_pow (y * V * _) n, neg_pow (y * V * _) l]
  ring

lemma exp_mul_exp_twist (y V : ℂ) (α θ : ℝ) :
    Complex.exp (y * V * twist α θ) * Complex.exp (y * V * (twist α θ)⁻¹) =
      Complex.exp (-(2 * (y * V) * Real.cos (α + θ))) := by
  rw [← Complex.exp_add, ← mul_add]
  congr 1
  unfold twist
  rw [inv_neg, ← Complex.exp_neg]
  push_cast
  rw [Complex.cos, show ((α : ℂ) + θ) * Complex.I = Complex.I * (α + θ) by ring,
    show -((α : ℂ) + θ) * Complex.I = -(Complex.I * (α + θ)) by ring]
  ring

/-- Unrestricted double sum over `(n, n̄)` for the partition function. -/
theorem hasSum_double_Z (y V : ℂ) (α θ : ℝ) :
    HasSum (zTerm y V α θ) (Complex.exp (-(2 * (y * V) * Real.cos (α + θ)))) := by
  have h := hasSum_prod_mul (hasSum_exp_series (y * V * twist α θ))
    (hasSum_exp_series (y * V * (twist α θ)⁻¹))
  rw [exp_mul_exp_twist] at h
  refine h.congr_fun fun p => ?_
  unfold zTerm
  linear_combination (1 / ((p.2.factorial : ℂ) * (p.1.factorial : ℂ))) *
    double_phase y V α θ p.1 p.2

section Correlator

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Summand of the fermion correlator for `p = (n, n̄)`, with complex coefficients `h` for `h̄` and
`S` for `iS_{0inst}`. The truncated natural exponent `n + n̄ - 1` is used only together with a
factor `n` or `n̄`. -/
def corrTerm (g5 : R) (h S y V : ℂ) (m α θ : ℝ) (p : ℕ × ℕ) : R :=
  (1 / ((p.2.factorial : ℂ) * (p.1.factorial : ℂ)) * y ^ (p.1 + p.2) * (-1) ^ (p.1 + p.2) *
      Complex.exp (Complex.I * ((p.1 : ℂ) - p.2) * ((α : ℂ) + θ))) •
    ((h * V ^ (p.1 + p.2 - 1)) •
        chi g5 (p.2 / (m * Complex.exp (-(Complex.I * α)))) (p.1 / (m * Complex.exp (Complex.I * α)))
      + (S * V ^ (p.1 + p.2)) • (1 : R))

/-- Closed form of the fixed-sector correlator. -/
def sectorCorr (g5 : R) (h S y V : ℂ) (m α θ : ℝ) (d : ℤ) : R :=
  twist α θ ^ d •
    ((h / m * y) • chi g5 (Complex.exp (Complex.I * α) * besselIC (d + 1) (2 * (y * V)))
        (Complex.exp (-(Complex.I * α)) * besselIC (d - 1) (2 * (y * V)))
      + (S * besselIC d (2 * (y * V))) • (1 : R))

/-- Resummation of the fixed-sector correlator into integer-order Bessel functions. -/
theorem hasSum_sectorCorr [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (g5 : R) (h S y : ℂ) {V : ℂ} (hV : V ≠ 0) {m : ℝ} (hm : m ≠ 0) (α θ : ℝ) (d : ℤ) :
    HasSum (fun k : ℕ => corrTerm g5 h S y V m α θ (instantonPair d k))
      (sectorCorr g5 h S y V m α θ d) := by
  set E := Complex.exp (Complex.I * d * ((α : ℂ) + θ)) with hE
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have ha := Complex.exp_ne_zero (Complex.I * (α : ℂ))
  have hinv : Complex.exp (-(Complex.I * α)) = (Complex.exp (Complex.I * α))⁻¹ := Complex.exp_neg _
  have h0 := (hasSum_pair d (-(y * V))).mul_left (E * S)
  have h1 := (hasSum_pair_snd d (-(y * V))).mul_left (E * (h / m * Complex.exp (Complex.I * α) / V))
  have h2 := (hasSum_pair_fst d (-(y * V))).mul_left
    (E * (h / m * Complex.exp (-(Complex.I * α)) / V))
  have hs := ((h1.smul_const (projL g5)).add (h2.smul_const (projR g5))).add (h0.smul_const (1 : R))
  have hval : (E * (h / m * Complex.exp (Complex.I * α) / V) *
        (-(y * V) * besselIC (d + 1) (2 * -(y * V)))) • projL g5 +
      (E * (h / m * Complex.exp (-(Complex.I * α)) / V) *
        (-(y * V) * besselIC (d - 1) (2 * -(y * V)))) • projR g5 +
      (E * S * besselIC d (2 * -(y * V))) • (1 : R) = sectorCorr g5 h S y V m α θ d := by
    unfold sectorCorr chi
    rw [twist_zpow, ← hE, mul_neg, besselIC_neg_arg_zpow, besselIC_neg_arg_zpow, besselIC_neg_arg_zpow,
      zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_sub_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    simp only [smul_add, smul_smul]
    congr 2
    · congr 1; field_simp
    · congr 1; field_simp
    · ring
  rw [hval] at hs
  refine hs.congr_fun fun k => ?_
  unfold corrTerm chi
  rw [pair_phase, ← hE]
  generalize (instantonPair d k).1 = n
  generalize (instantonPair d k).2 = l
  have hVn : (n : ℂ) * V ^ (n + l - 1) = n * V ^ (n + l) / V := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [show n + l = (n + l - 1) + 1 by omega, pow_succ]; simp; field_simp
  have hVl : (l : ℂ) * V ^ (n + l - 1) = l * V ^ (n + l) / V := by
    rcases Nat.eq_zero_or_pos l with h | h
    · simp [h]
    · rw [show n + l = (n + l - 1) + 1 by omega, pow_succ]; simp; field_simp
  have c1 : 1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) * (-1) ^ (n + l) * E *
      (h * V ^ (n + l - 1) * (l / (m * Complex.exp (-(Complex.I * α))))) =
      E * (h / m * Complex.exp (Complex.I * α) / V) *
        (l * ((-(y * V)) ^ (n + l) / ((n.factorial : ℂ) * (l.factorial : ℂ)))) := by
    have e : (l : ℂ) / (m * Complex.exp (-(Complex.I * α))) =
        l * (Complex.exp (Complex.I * α) / m) := by rw [hinv]; field_simp
    rw [neg_pow (y * V), mul_pow, e]
    linear_combination (1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) *
      (-1) ^ (n + l) * E * h * (Complex.exp (Complex.I * α) / m)) * hVl
  have c2 : 1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) * (-1) ^ (n + l) * E *
      (h * V ^ (n + l - 1) * (n / (m * Complex.exp (Complex.I * α)))) =
      E * (h / m * Complex.exp (-(Complex.I * α)) / V) *
        (n * ((-(y * V)) ^ (n + l) / ((n.factorial : ℂ) * (l.factorial : ℂ)))) := by
    have e : (n : ℂ) / (m * Complex.exp (Complex.I * α)) =
        n * (Complex.exp (-(Complex.I * α)) / m) := by rw [hinv]; field_simp
    rw [neg_pow (y * V), mul_pow, e]
    linear_combination (1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) *
      (-1) ^ (n + l) * E * h * (Complex.exp (-(Complex.I * α)) / m)) * hVn
  have c3 : 1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) * (-1) ^ (n + l) * E *
      (S * V ^ (n + l)) =
      E * S * ((-(y * V)) ^ (n + l) / ((n.factorial : ℂ) * (l.factorial : ℂ))) := by
    rw [neg_pow (y * V), mul_pow]; ring
  rw [← c1, ← c2, ← c3]
  module

/-- Partition function with cutoff `|d| ≤ N`. -/
def truncZ (N : ℕ) (y V : ℂ) (α θ : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sectorZ y V α θ d

/-- Correlator with cutoff `|d| ≤ N`, divided by the partition function with the same cutoff and
the same `y`, `V`. -/
def normCorr (g5 : R) (N : ℕ) (h S y V : ℂ) (m α θ : ℝ) : R :=
  (truncZ N y V α θ)⁻¹ • ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sectorCorr g5 h S y V m α θ d

lemma truncZ_eq (N : ℕ) (y V : ℂ) (α θ : ℝ) :
    truncZ N y V α θ = shiftSum N (twist α θ) 0 (2 * (y * V)) := by
  unfold truncZ shiftSum sectorZ; simp

lemma normCorr_eq (g5 : R) (N : ℕ) (h S y V : ℂ) (m α θ : ℝ) (hZ : truncZ N y V α θ ≠ 0) :
    normCorr g5 N h S y V m α θ =
      chi g5
        (S + h / m * y * (Complex.exp (Complex.I * α) *
          (shiftSum N (twist α θ) 1 (2 * (y * V)) / shiftSum N (twist α θ) 0 (2 * (y * V)))))
        (S + h / m * y * (Complex.exp (-(Complex.I * α)) *
          (shiftSum N (twist α θ) (-1) (2 * (y * V)) / shiftSum N (twist α θ) 0 (2 * (y * V))))) := by
  rw [truncZ_eq] at hZ
  have hterm : ∀ d : ℤ, sectorCorr g5 h S y V m α θ d =
      chi g5 (h / m * y * Complex.exp (Complex.I * α) *
          (twist α θ ^ d * besselIC (d + 1) (2 * (y * V)))
          + S * (twist α θ ^ d * besselIC (d + 0) (2 * (y * V))))
        (h / m * y * Complex.exp (-(Complex.I * α)) *
          (twist α θ ^ d * besselIC (d + -1) (2 * (y * V)))
          + S * (twist α θ ^ d * besselIC (d + 0) (2 * (y * V)))) := by
    intro d
    unfold sectorCorr
    rw [← chi_same g5, smul_chi, chi_add, smul_chi, add_zero, ← sub_eq_add_neg]
    congr 1 <;> ring
  unfold normCorr
  rw [truncZ_eq, Finset.sum_congr rfl fun d _ => hterm d, chi_sum, smul_chi]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  change chi g5 ((shiftSum N (twist α θ) 0 (2 * (y * V)))⁻¹ *
    (h / m * y * Complex.exp (Complex.I * α) * shiftSum N (twist α θ) 1 (2 * (y * V)) +
      S * shiftSum N (twist α θ) 0 (2 * (y * V)))) ((shiftSum N (twist α θ) 0 (2 * (y * V)))⁻¹ *
    (h / m * y * Complex.exp (-(Complex.I * α)) * shiftSum N (twist α θ) (-1) (2 * (y * V)) +
      S * shiftSum N (twist α θ) 0 (2 * (y * V)))) = _
  generalize shiftSum N (twist α θ) 0 (2 * (y * V)) = D at hZ ⊢
  congr 1 <;> · field_simp; ring

/-- Volume-first value `S + (h y / m) e^{-iαγ⁵}` at regular cutoffs. -/
def regularLimit (g5 : R) (h S y : ℂ) (m α : ℝ) : R :=
  S • (1 : R) + (h / m * y) • chiralPhase g5 α

/-- Value at cutoffs where the leading phase sum vanishes. -/
def exceptionalLimit (g5 : R) (h S y : ℂ) (m α θ : ℝ) : R :=
  S • (1 : R) + (h / m * y) • chi g5
    ((1 + 2 * ((1 - twist α θ) / (1 + twist α θ))) * Complex.exp (Complex.I * α))
    ((1 - 2 * ((1 - twist α θ) / (1 + twist α θ))) * Complex.exp (-(Complex.I * α)))

/-- Fixed-cutoff infinite-volume limit, including the exceptional cutoffs. -/
def volumeLimit (g5 : R) (h S y : ℂ) (m α θ : ℝ) (N : ℕ) : R :=
  if dirichletSum N (twist α θ) = 0 then exceptionalLimit g5 h S y m α θ
  else regularLimit g5 h S y m α

lemma regularLimit_eq (g5 : R) (h S y : ℂ) (m α : ℝ) : regularLimit g5 h S y m α =
    chi g5 (S + h / m * y * Complex.exp (Complex.I * α))
      (S + h / m * y * Complex.exp (-(Complex.I * α))) := by
  unfold regularLimit chiralPhase
  rw [← chi_same g5, smul_chi, chi_add]

lemma exceptionalLimit_eq (g5 : R) (h S y : ℂ) (m α θ : ℝ) : exceptionalLimit g5 h S y m α θ =
    chi g5 (S + h / m * y * ((1 + 2 * ((1 - twist α θ) / (1 + twist α θ))) *
        Complex.exp (Complex.I * α)))
      (S + h / m * y * ((1 - 2 * ((1 - twist α θ) / (1 + twist α θ))) *
        Complex.exp (-(Complex.I * α)))) := by
  unfold exceptionalLimit
  rw [← chi_same g5, smul_chi, chi_add]

/-- Fixed cutoff, volume to infinity along any path with `2yV = ρ e^{iφ}`, `|φ| < π/2`, `ρ → ∞`.
The denominator is eventually nonzero at every cutoff and every angle. -/
theorem tendsto_normCorr_of_ray [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (g5 : R) (N : ℕ) (h S y : ℂ) (m α θ : ℝ) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    {V : ℝ → ℂ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ atTop atTop) (hV : ∀ x, 2 * (y * V x) = ray φ (ρ x)) :
    (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
    Tendsto (fun x => normCorr g5 N h S y (V x) m α θ) atTop
      (𝓝 (volumeLimit g5 h S y m α θ N)) := by
  obtain ⟨hne, hp⟩ := shiftSum_ratio_tendsto hφ N (twist_ne_zero α θ) 1
  obtain ⟨-, hm⟩ := shiftSum_ratio_tendsto hφ N (twist_ne_zero α θ) (-1)
  have hZ : ∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0 := by
    filter_upwards [hρ.eventually hne] with x hx
    rw [truncZ_eq, hV]; exact hx
  refine ⟨hZ, ?_⟩
  have hp' := (((hp.comp hρ).const_mul (Complex.exp (Complex.I * α))).const_mul
    (h / m * y)).const_add S
  have hm' := (((hm.comp hρ).const_mul (Complex.exp (-(Complex.I * α)))).const_mul
    (h / m * y)).const_add S
  have hlim := (hp'.smul_const (projL g5)).add (hm'.smul_const (projR g5))
  have hval : volumeLimit g5 h S y m α θ N =
      (S + h / m * y * (Complex.exp (Complex.I * α) * (if dirichletSum N (twist α θ) = 0 then
        1 + 2 * ((1 : ℤ) : ℂ) * ((1 - twist α θ) / (1 + twist α θ)) else 1))) • projL g5 +
      (S + h / m * y * (Complex.exp (-(Complex.I * α)) * (if dirichletSum N (twist α θ) = 0 then
        1 + 2 * ((-1 : ℤ) : ℂ) * ((1 - twist α θ) / (1 + twist α θ)) else 1))) • projR g5 := by
    unfold volumeLimit
    split_ifs with hD
    · rw [exceptionalLimit_eq]; unfold chi
      congr 2 <;> · push_cast; ring
    · rw [regularLimit_eq]; unfold chi; simp
  rw [hval]
  refine hlim.congr' ?_
  filter_upwards [hZ] with x hx
  rw [normCorr_eq g5 N h S y (V x) m α θ hx, hV]
  rfl

/-- Euclidean form: real `y = κ > 0` and real volume `x → ∞`. -/
theorem tendsto_normCorr_euclidean [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (g5 : R) (N : ℕ) (h S : ℂ) (m α θ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (∀ᶠ x : ℝ in atTop, truncZ N κ x α θ ≠ 0) ∧
    Tendsto (fun x : ℝ => normCorr g5 N h S κ x m α θ) atTop
      (𝓝 (volumeLimit g5 h S κ m α θ N)) := by
  refine tendsto_normCorr_of_ray g5 N h S κ m α θ (φ := 0) (V := fun x => (x : ℂ))
    (ρ := fun x => 2 * κ * x) (by simpa using by positivity)
    (tendsto_id.const_mul_atTop (by positivity)) fun x => ?_
  unfold ray; push_cast; simp; ring

/-- Regulated real-time form: `y = iκ` and `V = x e^{-iε}` with fixed `0 < ε < π`. The volume is
rotated in both sums, and `y` is not. -/
theorem tendsto_normCorr_minkowski [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (g5 : R) (N : ℕ) (h S : ℂ) (m α θ : ℝ) {κ ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hεπ : ε < Real.pi) :
    (∀ᶠ x : ℝ in atTop,
      truncZ N (Complex.I * κ) (x * Complex.exp (-(Complex.I * ε))) α θ ≠ 0) ∧
    Tendsto (fun x : ℝ =>
        normCorr g5 N h S (Complex.I * κ) (x * Complex.exp (-(Complex.I * ε))) m α θ) atTop
      (𝓝 (volumeLimit g5 h S (Complex.I * κ) m α θ N)) := by
  refine tendsto_normCorr_of_ray g5 N h S (Complex.I * κ) m α θ (φ := Real.pi / 2 - ε)
    (V := fun x => (x : ℂ) * Complex.exp (-(Complex.I * ε)))
    (ρ := fun x => 2 * κ * x) (abs_lt.2 ⟨by linarith, by linarith⟩)
    (tendsto_id.const_mul_atTop (by positivity)) fun x => ?_
  unfold ray
  rw [show Complex.I * ((Real.pi / 2 - ε : ℝ) : ℂ) =
    (Real.pi / 2 : ℂ) * Complex.I + -(Complex.I * ε) by push_cast; ring, Complex.exp_add,
    Complex.exp_pi_div_two_mul_I]
  push_cast; ring

/-! ### Outer limit -/

lemma chi_ne_of_ne [Nontrivial R] {g5 : R} (hg : g5 * g5 = 1) {a b c d : ℂ} (h1 : a ≠ c)
    (h2 : b ≠ d) : chi g5 a b ≠ chi g5 c d := by
  intro h
  have e1 := congrArg (· * projL g5) h
  have e2 := congrArg (· * projR g5) h
  simp only [chi, add_mul, smul_mul_assoc, projL_sq hg, projR_sq hg, projL_mul_projR hg,
    projR_mul_projL hg, smul_zero, add_zero, zero_add] at e1 e2
  have hL : projL g5 = 0 := by
    by_contra hL; exact h1 (smul_left_injective ℂ hL e1)
  have hR : projR g5 = 0 := by
    by_contra hR; exact h2 (smul_left_injective ℂ hR e2)
  have := projL_add_projR g5
  rw [hL, hR, add_zero] at this
  exact zero_ne_one this

/-- In a nontrivial algebra, for `h`, `y`, `m ≠ 0` and at an exceptional cutoff, the exceptional
value differs from the regular one. -/
theorem exceptionalLimit_ne_regularLimit [Nontrivial R] {g5 : R} (hg : g5 * g5 = 1) {h y : ℂ}
    (hh : h ≠ 0) (hy : y ≠ 0) (S : ℂ) {m : ℝ} (hm : m ≠ 0) (α θ : ℝ) {N : ℕ}
    (hD : dirichletSum N (twist α θ) = 0) :
    exceptionalLimit g5 h S y m α θ ≠ regularLimit g5 h S y m α := by
  have hq := twist_ne_zero α θ
  obtain ⟨hq1, -, -⟩ := moments_of_root hq hD
  have hne := ((dirichletSum_eq_zero_iff N hq).1 hD).2
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hc : (1 - twist α θ) / (1 + twist α θ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 (Ne.symm hne)) (by rwa [add_comm])
  have hk : h / m * y ≠ 0 := mul_ne_zero (div_ne_zero hh hm') hy
  rw [exceptionalLimit_eq, regularLimit_eq]
  refine chi_ne_of_ne hg (fun e => ?_) (fun e => ?_)
  · have : h / m * y * Complex.exp (Complex.I * α) *
        (2 * ((1 - twist α θ) / (1 + twist α θ))) = 0 := by linear_combination e
    simp [hk, hc] at this
  · have : h / m * y * Complex.exp (-(Complex.I * α)) *
        (2 * ((1 - twist α θ) / (1 + twist α θ))) = 0 := by linear_combination -e
    simp [hk, hc] at this

lemma exceptional_recur {q : ℂ} (hq : q ≠ 0) {N : ℕ} (hD : dirichletSum N q = 0) (k : ℕ) :
    dirichletSum (N + k * (2 * N + 1)) q = 0 ∧ dirichletSum (N + k * (2 * N + 1) + 1) q ≠ 0 := by
  obtain ⟨hpow, hne⟩ := (dirichletSum_eq_zero_iff N hq).1 hD
  have h1 : q ^ (2 * (N + k * (2 * N + 1)) + 1) = 1 := by
    rw [show 2 * (N + k * (2 * N + 1)) + 1 = (2 * N + 1) * (2 * k + 1) by ring, pow_mul, hpow,
      one_pow]
  refine ⟨(dirichletSum_eq_zero_iff _ hq).2 ⟨h1, hne⟩, fun h => ?_⟩
  have h2 := ((dirichletSum_eq_zero_iff _ hq).1 h).1
  have h3 : q ^ 2 = 1 := by
    rw [show 2 * (N + k * (2 * N + 1) + 1) + 1 = (2 * (N + k * (2 * N + 1)) + 1) + 2 by ring,
      pow_add, h1, one_mul] at h2
    exact h2
  apply hne
  rw [pow_succ, pow_mul, h3, one_pow, one_mul] at hpow
  exact hpow

/-- In a nontrivial Hausdorff algebra, for `h`, `y`, `m ≠ 0`, the fixed-cutoff limits converge as
`N → ∞` exactly when no cutoff is exceptional. -/
theorem outer_limit_exists_iff [Nontrivial R] [TopologicalSpace R] [T2Space R] {g5 : R}
    (hg : g5 * g5 = 1) {h y : ℂ} (hh : h ≠ 0) (hy : y ≠ 0) (S : ℂ) {m : ℝ} (hm : m ≠ 0)
    (α θ : ℝ) :
    (∃ L : R, Tendsto (volumeLimit g5 h S y m α θ) atTop (𝓝 L)) ↔
      ∀ N : ℕ, dirichletSum N (twist α θ) ≠ 0 := by
  constructor
  · rintro ⟨L, hL⟩ N hD
    have hq := twist_ne_zero α θ
    have ha : Tendsto (fun k : ℕ => N + k * (2 * N + 1)) atTop atTop :=
      tendsto_atTop_mono (fun k => by simp only [id]; nlinarith [Nat.zero_le (k * N)]) tendsto_id
    have e1 : L = exceptionalLimit g5 h S y m α θ := by
      refine tendsto_nhds_unique (hL.comp ha) (tendsto_const_nhds.congr fun k => ?_)
      simp [volumeLimit, (exceptional_recur hq hD k).1]
    have e2 : L = regularLimit g5 h S y m α := by
      refine tendsto_nhds_unique (hL.comp ((tendsto_add_atTop_nat 1).comp ha))
        (tendsto_const_nhds.congr fun k => ?_)
      simp [volumeLimit, (exceptional_recur hq hD k).2]
    exact exceptionalLimit_ne_regularLimit hg hh hy S hm α θ hD (e1 ▸ e2)
  · intro hN
    refine ⟨regularLimit g5 h S y m α, tendsto_const_nhds.congr fun N => ?_⟩
    simp [volumeLimit, hN N]

/-- At a regular cutoff the fixed-cutoff limit is the regular value. -/
theorem volumeLimit_of_regular (g5 : R) (h S y : ℂ) (m α θ : ℝ) {N : ℕ}
    (hN : dirichletSum N (twist α θ) ≠ 0) :
    volumeLimit g5 h S y m α θ N = regularLimit g5 h S y m α := by
  simp [volumeLimit, hN]

/-- For `h = 0` every fixed-cutoff limit is `S`, at every angle. -/
theorem volumeLimit_zero (g5 : R) (S y : ℂ) (m α θ : ℝ) (N : ℕ) :
    volumeLimit g5 0 S y m α θ N = S • (1 : R) := by
  unfold volumeLimit exceptionalLimit regularLimit
  split_ifs <;> simp

/-- Exceptional angles: `α + θ = πp/r` with `p`, `r` odd and `r ∤ p`. -/
theorem exists_exceptional_iff (α θ : ℝ) :
    (∃ N : ℕ, dirichletSum N (twist α θ) = 0) ↔
      ∃ (p : ℤ) (r : ℕ), Odd p ∧ Odd r ∧ ¬ (r : ℤ) ∣ p ∧ α + θ = Real.pi * p / r := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hone : ∀ (c : ℕ), Odd c → (twist α θ ^ c = 1 ↔
      ∃ j : ℤ, (c : ℝ) * (α + θ) = Real.pi * (2 * j + 1)) := by
    intro c hc
    have e : twist α θ ^ c = Complex.exp (((c : ℝ) * (α + θ) - Real.pi : ℝ) * Complex.I) := by
      unfold twist
      rw [hc.neg_pow, ← Complex.exp_natCast_mul]
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
      rw [div_neg, div_one]; congr 2; ring
    rw [e, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      have h2 : (((c : ℝ) * (α + θ) - Real.pi : ℝ) : ℂ) = ((j * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hj]; push_cast; ring
      have h3 := Complex.ofReal_injective h2
      linarith
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [hj]; push_cast; ring
  constructor
  · rintro ⟨N, hD⟩
    obtain ⟨hpow, hne⟩ := (dirichletSum_eq_zero_iff N (twist_ne_zero α θ)).1 hD
    obtain ⟨j, hj⟩ := (hone _ ⟨N, rfl⟩).1 hpow
    have hr : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine ⟨2 * j + 1, 2 * N + 1, ⟨j, rfl⟩, ⟨N, rfl⟩, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      apply hne
      have hcodd : Odd c := by
        have : Odd (((2 * N + 1 : ℕ) : ℤ) * c) := hc ▸ ⟨j, rfl⟩
        exact (Int.odd_mul.1 this).2
      obtain ⟨i, hi⟩ := hcodd
      rw [← pow_one (twist α θ), hone 1 odd_one]
      refine ⟨i, ?_⟩
      have hc' : (2 * (j : ℝ) + 1) = ((2 * N + 1 : ℕ) : ℝ) * (2 * i + 1) := by
        rw [hi] at hc; exact_mod_cast hc
      rw [hc'] at hj
      apply mul_left_cancel₀ hr
      rw [Nat.cast_one, one_mul, hj]; ring
    · rw [eq_div_iff hr]; push_cast at hj ⊢; linarith
  · rintro ⟨p, r, ⟨j, hj⟩, ⟨N, hN⟩, hdvd, hs⟩
    have hr : (r : ℝ) ≠ 0 := by rw [hN]; positivity
    refine ⟨N, (dirichletSum_eq_zero_iff N (twist_ne_zero α θ)).2 ⟨?_, fun h1 => hdvd ?_⟩⟩
    · rw [← hN, hone r ⟨N, hN⟩]
      refine ⟨j, ?_⟩
      rw [hs, hj]; push_cast; field_simp
    · rw [← pow_one (twist α θ), hone 1 odd_one] at h1
      obtain ⟨i, hi⟩ := h1
      refine ⟨2 * i + 1, ?_⟩
      have h2 : (p : ℝ) = r * (2 * i + 1) := by
        rw [Nat.cast_one, one_mul, hs, div_eq_iff hr] at hi
        apply mul_left_cancel₀ Real.pi_ne_zero
        linarith
      exact_mod_cast h2

/-- The outer limit over cutoffs in terms of the angle, in a nontrivial Hausdorff algebra for
`h`, `y`, `m ≠ 0`. When it exists it equals `regularLimit`. -/
theorem outer_limit_exists_iff_angle [Nontrivial R] [TopologicalSpace R] [T2Space R] {g5 : R}
    (hg : g5 * g5 = 1) {h y : ℂ} (hh : h ≠ 0) (hy : y ≠ 0) (S : ℂ) {m : ℝ} (hm : m ≠ 0)
    (α θ : ℝ) :
    ((∃ L : R, Tendsto (volumeLimit g5 h S y m α θ) atTop (𝓝 L)) ↔
      ¬ ∃ (p : ℤ) (r : ℕ), Odd p ∧ Odd r ∧ ¬ (r : ℤ) ∣ p ∧ α + θ = Real.pi * p / r) ∧
    ∀ L : R, Tendsto (volumeLimit g5 h S y m α θ) atTop (𝓝 L) → L = regularLimit g5 h S y m α := by
  refine ⟨?_, fun L hL => ?_⟩
  · rw [outer_limit_exists_iff hg hh hy S hm, ← exists_exceptional_iff, not_exists]
  · have hN := (outer_limit_exists_iff hg hh hy S hm α θ).1 ⟨L, hL⟩
    refine tendsto_nhds_unique hL (tendsto_const_nhds.congr fun N => ?_)
    exact (volumeLimit_of_regular g5 h S y m α θ (hN N)).symm

/-- The prescription at `L1219-1224`: at fixed cutoff and fixed `α`, all `θ' ≠ θ` near `θ` give
regular angles, so the volume limits tend to `regularLimit` as `θ' → θ`, also when `α + θ` is
exceptional. -/
theorem generic_angle_prescription [TopologicalSpace R] (g5 : R) (h S y : ℂ) (m α θ : ℝ) (N : ℕ) :
    (∀ᶠ θ' in 𝓝[≠] θ, dirichletSum N (twist α θ') ≠ 0) ∧
    Tendsto (fun θ' => volumeLimit g5 h S y m α θ' N) (𝓝[≠] θ)
      (𝓝 (regularLimit g5 h S y m α)) := by
  have hev : ∀ᶠ θ' in 𝓝[≠] θ, dirichletSum N (twist α θ') ≠ 0 := by
    have hd : HasDerivAt (fun t : ℝ => twist α t ^ (2 * N + 1))
        (((2 * N + 1 : ℕ) : ℂ) * twist α θ ^ (2 * N) * (twist α θ * Complex.I)) θ := by
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((α : ℂ) + t)) Complex.I θ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_add (α : ℂ)).const_mul Complex.I
      have h2 : HasDerivAt (fun t : ℝ => twist α t) (twist α θ * Complex.I) θ := by
        have h3 := h1.cexp.neg
        unfold twist
        convert h3 using 1
        ring
      convert h2.fun_pow (2 * N + 1) using 1
      rw [Nat.add_sub_cancel]
    have hq := twist_ne_zero α θ
    have hne := hd.eventually_ne (c := 1) (by
      refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ hq)) (mul_ne_zero hq Complex.I_ne_zero)
      exact_mod_cast (by omega : 2 * N + 1 ≠ 0))
    filter_upwards [hne] with t ht hD
    exact ht ((dirichletSum_eq_zero_iff N (twist_ne_zero α t)).1 hD).1
  refine ⟨hev, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hev] with t ht
  exact (volumeLimit_of_regular g5 h S y m α t ht).symm

/-! ### All sectors first -/

/-- Sum over all sectors of the partition function, at any complex `yV`. -/
theorem hasSum_all_Z (y V : ℂ) (α θ : ℝ) :
    HasSum (sectorZ y V α θ) (Complex.exp (-(2 * (y * V) * Real.cos (α + θ)))) := by
  have h := hasSum_genFun (y * V) (twist_ne_zero α θ)
  have e : y * V * (twist α θ + (twist α θ)⁻¹) = -(2 * (y * V) * Real.cos (α + θ)) := by
    unfold twist
    rw [inv_neg, ← Complex.exp_neg]
    push_cast
    rw [Complex.cos]
    rw [show ((α : ℂ) + θ) * Complex.I = Complex.I * (α + θ) by ring,
      show -((α : ℂ) + θ) * Complex.I = -(Complex.I * (α + θ)) by ring]
    ring
  rw [e] at h
  exact h

/-- Sum-first value `S - (h y / m) e^{iθγ⁵}`. -/
def sumFirstValue (g5 : R) (h S y : ℂ) (m θ : ℝ) : R :=
  S • (1 : R) - (h / m * y) • chiralPhase g5 (-θ)

lemma exp_mul_twist_inv (α θ : ℝ) : Complex.exp (Complex.I * α) * (twist α θ)⁻¹ =
    -Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
  rw [twist, inv_neg, ← Complex.exp_neg, mul_neg, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma exp_neg_mul_twist (α θ : ℝ) : Complex.exp (-(Complex.I * α)) * twist α θ =
    -Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ))) := by
  rw [twist, mul_neg, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Unrestricted double sum over `(n, n̄)` for the correlator, the display at `L1234-1246`. -/
theorem hasSum_double_corr [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (g5 : R) (h S y : ℂ) {V : ℂ} (hV : V ≠ 0) {m : ℝ} (hm : m ≠ 0) (α θ : ℝ) :
    HasSum (corrTerm g5 h S y V m α θ)
      (Complex.exp (-(2 * (y * V) * Real.cos (α + θ))) • sumFirstValue g5 h S y m θ) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hinv : Complex.exp (-(Complex.I * α)) = (Complex.exp (Complex.I * α))⁻¹ := Complex.exp_neg _
  have ha := Complex.exp_ne_zero (Complex.I * (α : ℂ))
  have hZ := exp_mul_exp_twist y V α θ
  have e1 := exp_mul_twist_inv α θ
  have e2 := exp_neg_mul_twist α θ
  have hph := double_phase y V α θ
  set Z := Complex.exp (-(2 * (y * V) * Real.cos (α + θ)))
  set u := y * V * twist α θ with hu
  set v := y * V * (twist α θ)⁻¹ with hv
  have h0 := (hasSum_prod_mul (hasSum_exp_series u) (hasSum_exp_series v)).mul_left S
  have h1 := (hasSum_prod_mul (hasSum_exp_series u) (hasSum_exp_moment v)).mul_left
    (h / m * Complex.exp (Complex.I * α) / V)
  have h2 := (hasSum_prod_mul (hasSum_exp_moment u) (hasSum_exp_series v)).mul_left
    (h / m * Complex.exp (-(Complex.I * α)) / V)
  have hs := ((h1.smul_const (projL g5)).add (h2.smul_const (projR g5))).add (h0.smul_const (1 : R))
  have hu' : u / V = y * twist α θ := by rw [hu]; field_simp
  have hv' : v / V = y * (twist α θ)⁻¹ := by rw [hv]; field_simp
  have v1 : h / m * Complex.exp (Complex.I * α) / V *
      (Complex.exp u * (v * Complex.exp v)) =
      -(h / m * y * Z * Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) := by
    have : h / m * Complex.exp (Complex.I * α) / V * (Complex.exp u * (v * Complex.exp v)) =
        h / m * y * (Complex.exp (Complex.I * α) * (twist α θ)⁻¹) *
          (Complex.exp u * Complex.exp v) := by
      linear_combination (h / m * Complex.exp (Complex.I * α) * Complex.exp u * Complex.exp v) * hv'
    rw [this, e1, hZ]; ring
  have v2 : h / m * Complex.exp (-(Complex.I * α)) / V *
      (u * Complex.exp u * Complex.exp v) =
      -(h / m * y * Z * Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ)))) := by
    have : h / m * Complex.exp (-(Complex.I * α)) / V * (u * Complex.exp u * Complex.exp v) =
        h / m * y * (Complex.exp (-(Complex.I * α)) * twist α θ) *
          (Complex.exp u * Complex.exp v) := by
      linear_combination
        (h / m * Complex.exp (-(Complex.I * α)) * Complex.exp u * Complex.exp v) * hu'
    rw [this, e2, hZ]; ring
  have hval : (h / m * Complex.exp (Complex.I * α) / V *
        (Complex.exp u * (v * Complex.exp v))) • projL g5 +
      (h / m * Complex.exp (-(Complex.I * α)) / V *
        (u * Complex.exp u * Complex.exp v)) • projR g5 +
      (S * (Complex.exp u * Complex.exp v)) • (1 : R) = Z • sumFirstValue g5 h S y m θ := by
    rw [v1, v2, hZ]
    unfold sumFirstValue chiralPhase chi
    module
  rw [hval] at hs
  refine hs.congr_fun fun p => ?_
  obtain ⟨n, l⟩ := p
  specialize hph n l
  unfold corrTerm chi
  simp only
  have hVn : (n : ℂ) * V ^ (n + l - 1) = n * V ^ (n + l) / V := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [show n + l = (n + l - 1) + 1 by omega, pow_succ]; simp; field_simp
  have hVl : (l : ℂ) * V ^ (n + l - 1) = l * V ^ (n + l) / V := by
    rcases Nat.eq_zero_or_pos l with h | h
    · simp [h]
    · rw [show n + l = (n + l - 1) + 1 by omega, pow_succ]; simp; field_simp
  set E := Complex.exp (Complex.I * ((n : ℂ) - l) * ((α : ℂ) + θ))
  have c1 : 1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) * (-1) ^ (n + l) * E *
      (h * V ^ (n + l - 1) * (l / (m * Complex.exp (-(Complex.I * α))))) =
      h / m * Complex.exp (Complex.I * α) / V *
        (u ^ n / (n.factorial : ℂ) * (l * (v ^ l / (l.factorial : ℂ)))) := by
    have e : (l : ℂ) / (m * Complex.exp (-(Complex.I * α))) =
        l * (Complex.exp (Complex.I * α) / m) := by rw [hinv]; field_simp
    rw [e]
    linear_combination (1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) *
      (-1) ^ (n + l) * E * h * (Complex.exp (Complex.I * α) / m)) * hVl +
      (1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * h * (Complex.exp (Complex.I * α) / m) *
        l / V) * hph
  have c2 : 1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) * (-1) ^ (n + l) * E *
      (h * V ^ (n + l - 1) * (n / (m * Complex.exp (Complex.I * α)))) =
      h / m * Complex.exp (-(Complex.I * α)) / V *
        (n * (u ^ n / (n.factorial : ℂ)) * (v ^ l / (l.factorial : ℂ))) := by
    have e : (n : ℂ) / (m * Complex.exp (Complex.I * α)) =
        n * (Complex.exp (-(Complex.I * α)) / m) := by rw [hinv]; field_simp
    rw [e]
    linear_combination (1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) *
      (-1) ^ (n + l) * E * h * (Complex.exp (-(Complex.I * α)) / m)) * hVn +
      (1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * h * (Complex.exp (-(Complex.I * α)) / m) *
        n / V) * hph
  have c3 : 1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * y ^ (n + l) * (-1) ^ (n + l) * E *
      (S * V ^ (n + l)) =
      S * (u ^ n / (n.factorial : ℂ) * (v ^ l / (l.factorial : ℂ))) := by
    linear_combination (1 / ((l.factorial : ℂ) * (n.factorial : ℂ)) * S) * hph
  rw [← c1, ← c2, ← c3]
  module

/-- Sum over all sectors of the correlator, at any complex `yV`. -/
theorem hasSum_all_corr [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R] (g5 : R)
    (h S y V : ℂ) (m α θ : ℝ) :
    HasSum (sectorCorr g5 h S y V m α θ)
      (Complex.exp (-(2 * (y * V) * Real.cos (α + θ))) • sumFirstValue g5 h S y m θ) := by
  set q := twist α θ with hq
  have hq0 : q ≠ 0 := twist_ne_zero α θ
  set Z := Complex.exp (-(2 * (y * V) * Real.cos (α + θ))) with hZ
  have h0 : HasSum (fun d : ℤ => q ^ d * besselIC d (2 * (y * V))) Z := hasSum_all_Z y V α θ
  have hshift : ∀ s : ℤ, HasSum (fun d : ℤ => q ^ d * besselIC (d + s) (2 * (y * V)))
      (q ^ (-s) * Z) := fun s => by
    have h1 := ((Equiv.addRight s).hasSum_iff.2 h0).mul_left (q ^ (-s))
    refine h1.congr_fun fun d => ?_
    simp only [Function.comp_apply, Equiv.coe_addRight]
    have e : q ^ d = q ^ (-s) * q ^ (d + s) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    rw [e]; ring
  have hp := (hshift 1).mul_left (h / m * y * Complex.exp (Complex.I * α))
  have hm := (hshift (-1)).mul_left (h / m * y * Complex.exp (-(Complex.I * α)))
  have hs := ((hp.smul_const (projL g5)).add (hm.smul_const (projR g5))).add
    ((h0.mul_left S).smul_const (1 : R))
  have e1 : Complex.exp (Complex.I * α) * q ^ (-1 : ℤ) = -Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) := by
    rw [zpow_neg_one, hq, twist, inv_neg, ← Complex.exp_neg, mul_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have e2 : Complex.exp (-(Complex.I * α)) * q ^ (-(-1) : ℤ) =
      -Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ))) := by
    rw [neg_neg, zpow_one, hq, twist, mul_neg, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hval : (h / m * y * Complex.exp (Complex.I * α) * (q ^ (-1 : ℤ) * Z)) • projL g5 +
      (h / m * y * Complex.exp (-(Complex.I * α)) * (q ^ (-(-1) : ℤ) * Z)) • projR g5 +
      (S * Z) • (1 : R) = Z • sumFirstValue g5 h S y m θ := by
    rw [show h / m * y * Complex.exp (Complex.I * α) * (q ^ (-1 : ℤ) * Z) =
        h / m * y * (Complex.exp (Complex.I * α) * q ^ (-1 : ℤ)) * Z by ring, e1,
      show h / m * y * Complex.exp (-(Complex.I * α)) * (q ^ (-(-1) : ℤ) * Z) =
        h / m * y * (Complex.exp (-(Complex.I * α)) * q ^ (-(-1) : ℤ)) * Z by ring, e2]
    unfold sumFirstValue chiralPhase chi
    module
  rw [hval] at hs
  refine hs.congr_fun fun d => ?_
  unfold sectorCorr chi
  rw [← hq, sub_eq_add_neg d 1]
  module

/-- Removing the cutoff at fixed `y` and `V`: the normalized correlator tends to the sum-first
value, which does not depend on the volume. The full partition function never vanishes. -/
theorem tendsto_normCorr_cutoff [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (g5 : R) (h S y V : ℂ) (m α θ : ℝ) :
    Tendsto (fun N : ℕ => normCorr g5 N h S y V m α θ) atTop
      (𝓝 (sumFirstValue g5 h S y m θ)) := by
  have hIcc : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b hab => ?_) fun z => ⟨z.natAbs, ?_⟩
    · exact Finset.Icc_subset_Icc (by omega) (by omega)
    · rw [Finset.mem_Icc]; omega
  have h1 := (hasSum_all_Z y V α θ).comp hIcc
  have h2 := (hasSum_all_corr g5 h S y V m α θ).comp hIcc
  have h3 := (h1.inv₀ (Complex.exp_ne_zero _)).smul h2
  rw [smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul] at h3
  exact h3

/-- In a nontrivial algebra, for `h`, `y`, `m ≠ 0`, the sum-first value equals the regular
volume-first value exactly when `e^{i(α+θ)} = -1`. -/
theorem orders_agree_iff [Nontrivial R] {g5 : R} (hg : g5 * g5 = 1) {h y : ℂ} (hh : h ≠ 0)
    (hy : y ≠ 0) (S : ℂ) {m : ℝ} (hm : m ≠ 0) (α θ : ℝ) :
    sumFirstValue g5 h S y m θ = regularLimit g5 h S y m α ↔
      Complex.exp (Complex.I * ((α : ℂ) + θ)) = -1 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hk : h / m * y ≠ 0 := mul_ne_zero (div_ne_zero hh hm') hy
  have hform : sumFirstValue g5 h S y m θ =
      chi g5 (S + h / m * y * -Complex.exp (-(Complex.I * θ)))
        (S + h / m * y * -Complex.exp (Complex.I * θ)) := by
    unfold sumFirstValue chiralPhase
    rw [← chi_same g5, sub_eq_add_neg, ← neg_smul, smul_chi, chi_add]
    push_cast
    congr 1
    · rw [show Complex.I * -(θ : ℂ) = -(Complex.I * θ) by ring]; ring
    · rw [show -(Complex.I * -(θ : ℂ)) = Complex.I * θ by ring]; ring
  have hexp : Complex.exp (Complex.I * ((α : ℂ) + θ)) =
      Complex.exp (Complex.I * α) * Complex.exp (Complex.I * θ) := by
    rw [← Complex.exp_add]; congr 1; ring
  have i1 : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
    rw [← Complex.exp_add]; simp
  have i2 : Complex.exp (Complex.I * θ) * Complex.exp (-(Complex.I * θ)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hform, regularLimit_eq, hexp]
  constructor
  · intro he
    by_contra hne
    refine chi_ne_of_ne hg (fun e => hne ?_) (fun e => hne ?_) he
    · have e' := mul_left_cancel₀ hk (add_left_cancel e)
      linear_combination -Complex.exp (Complex.I * θ) * e' - i2
    · have e' := mul_left_cancel₀ hk (add_left_cancel e)
      linear_combination -Complex.exp (Complex.I * α) * e' - i1
  · intro he
    have a1 : -Complex.exp (-(Complex.I * θ)) = Complex.exp (Complex.I * α) := by
      linear_combination -Complex.exp (-(Complex.I * θ)) * he + Complex.exp (Complex.I * α) * i2
    have a2 : -Complex.exp (Complex.I * θ) = Complex.exp (-(Complex.I * α)) := by
      linear_combination -Complex.exp (-(Complex.I * α)) * he + Complex.exp (Complex.I * θ) * i1
    rw [a1, a2]

/-! ### Chiral phases -/

/-- For `m ≠ 0`, `(m e^{iαγ⁵}) (m⁻¹ e^{-iαγ⁵}) = 1`. -/
lemma mass_mul_inverse {g5 : R} (hg : g5 * g5 = 1) {m : ℝ} (hm : m ≠ 0) (α : ℝ) :
    ((m : ℂ) • chiralPhase g5 (-α)) * ((m : ℂ)⁻¹ • chiralPhase g5 α) = 1 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  unfold chiralPhase
  rw [smul_mul_smul_comm, chi_mul hg, mul_inv_cancel₀ hm', one_smul, ← Complex.exp_add,
    ← Complex.exp_add]
  push_cast
  rw [show Complex.I * -(α : ℂ) + Complex.I * α = 0 by ring,
    show -(Complex.I * -(α : ℂ)) + -(Complex.I * α) = 0 by ring, Complex.exp_zero, chi_same,
    one_smul]

lemma exp_sq_eq_one_iff (s : ℝ) :
    Complex.exp (Complex.I * s) * Complex.exp (Complex.I * s) = 1 ↔ ∃ n : ℤ, s = n * Real.pi := by
  rw [← Complex.exp_add, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, Complex.ofReal_injective ?_⟩
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    push_cast
    linear_combination hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]; push_cast; ring

/-- For nonzero projectors and nonzero coefficients, one rotation removes the phases `b₁` and `b₂`
together exactly when they agree modulo `π`. -/
theorem common_rotation_iff {g5 : R} (hg : g5 * g5 = 1) (hL : projL g5 ≠ 0) (hR : projR g5 ≠ 0)
    (b₁ b₂ : ℝ) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (∃ g : ℝ, IsScalar (rotate g5 g (c₁ • chiralPhase g5 b₁)) ∧
      IsScalar (rotate g5 g (c₂ • chiralPhase g5 b₂))) ↔ ∃ n : ℤ, b₁ - b₂ = n * Real.pi := by
  have e : c₂ • chiralPhase g5 b₂ = chi g5 (c₂ * Complex.exp (Complex.I * b₂))
      (c₂ * Complex.exp (-(Complex.I * b₂))) := by unfold chiralPhase; rw [smul_chi]
  rw [e, common_rotation_chi_iff hg hL hR b₁ hc₁, ← exp_sq_eq_one_iff]
  have hd : Complex.exp (Complex.I * ((b₁ - b₂ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * b₁) * Complex.exp (-(Complex.I * b₂)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have i1 : Complex.exp (Complex.I * b₁) * Complex.exp (-(Complex.I * b₁)) = 1 := by
    rw [← Complex.exp_add]; simp
  have i2 : Complex.exp (Complex.I * b₂) * Complex.exp (-(Complex.I * b₂)) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hd]
  set A := Complex.exp (Complex.I * b₁)
  set A' := Complex.exp (-(Complex.I * b₁))
  set B := Complex.exp (Complex.I * b₂)
  set B' := Complex.exp (-(Complex.I * b₂))
  constructor
  · intro h
    have h2 : B * A' = B' * A := mul_left_cancel₀ hc₂ (by linear_combination h)
    linear_combination -(A * B') * h2 + A * A' * i2 + i1
  · intro h
    linear_combination c₂ * (-(A' * B) * h + (A * B' * B * B') * i1 + (A * B') * i2)

/-- Volume first at regular cutoffs, for nonzero projectors: the `h` term and the inverse mass have
the same phase `α`, so one rotation removes both, at every angle. -/
theorem volume_first_common_rotation {g5 : R} (hg : g5 * g5 = 1) (hL : projL g5 ≠ 0)
    (hR : projR g5 ≠ 0) (c₁ c₂ : ℂ) (α : ℝ) :
    ∃ g : ℝ, IsScalar (rotate g5 g (c₁ • chiralPhase g5 α)) ∧
      IsScalar (rotate g5 g (c₂ • chiralPhase g5 α)) := by
  have h := (common_rotation_iff hg hL hR α α one_ne_zero one_ne_zero).2 ⟨0, by simp⟩
  obtain ⟨g, ⟨c, hc⟩, -⟩ := h
  have hs : ∀ a : ℂ, rotate g5 g (a • chiralPhase g5 α) = (a * c) • (1 : R) := fun a => by
    have : rotate g5 g (a • chiralPhase g5 α) = a • rotate g5 g ((1 : ℂ) • chiralPhase g5 α) := by
      unfold rotate; rw [one_smul, mul_smul_comm, smul_mul_assoc]
    rw [this, hc, smul_smul]
  exact ⟨g, ⟨_, hs c₁⟩, ⟨_, hs c₂⟩⟩

/-- Volume first at an exceptional cutoff: for nonzero projectors and `h`, `y`, `m ≠ 0`, no
rotation removes both phases. -/
theorem exceptional_no_common_rotation {g5 : R} (hg : g5 * g5 = 1) (hL : projL g5 ≠ 0)
    (hR : projR g5 ≠ 0) {h y : ℂ} (hh : h ≠ 0) (hy : y ≠ 0) (S : ℂ) {m : ℝ} (hm : m ≠ 0)
    (α θ : ℝ) {N : ℕ} (hD : dirichletSum N (twist α θ) = 0) :
    ¬ ∃ g : ℝ, IsScalar (rotate g5 g ((m : ℂ)⁻¹ • chiralPhase g5 α)) ∧
      IsScalar (rotate g5 g (exceptionalLimit g5 h S y m α θ - S • (1 : R))) := by
  have hq := twist_ne_zero α θ
  obtain ⟨hq1, -, -⟩ := moments_of_root hq hD
  have hne := ((dirichletSum_eq_zero_iff N hq).1 hD).2
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hc : (1 - twist α θ) / (1 + twist α θ) ≠ 0 :=
    div_ne_zero (sub_ne_zero.2 (Ne.symm hne)) (by rwa [add_comm])
  have hk : h / m * y ≠ 0 := mul_ne_zero (div_ne_zero hh hm') hy
  have e : exceptionalLimit g5 h S y m α θ - S • (1 : R) =
      chi g5 (h / m * y * ((1 + 2 * ((1 - twist α θ) / (1 + twist α θ))) *
          Complex.exp (Complex.I * α)))
        (h / m * y * ((1 - 2 * ((1 - twist α θ) / (1 + twist α θ))) *
          Complex.exp (-(Complex.I * α)))) := by
    unfold exceptionalLimit; rw [add_sub_cancel_left, smul_chi]
  rw [e, common_rotation_chi_iff hg hL hR α (inv_ne_zero hm')]
  intro he
  have i1 : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
    rw [← Complex.exp_add]; simp
  have : h / m * y * (4 * ((1 - twist α θ) / (1 + twist α θ))) = 0 := by
    linear_combination he - h / m * y * (4 * ((1 - twist α θ) / (1 + twist α θ))) * i1
  simp [hk, hc] at this

/-- All sectors first: for nonzero projectors and `h`, `y`, `m ≠ 0`, one rotation removes both
phases exactly when `α + θ ∈ πℤ`. -/
theorem sum_first_common_rotation_iff {g5 : R} (hg : g5 * g5 = 1) (hL : projL g5 ≠ 0)
    (hR : projR g5 ≠ 0) {h y : ℂ} (hh : h ≠ 0) (hy : y ≠ 0) (S : ℂ) {m : ℝ} (hm : m ≠ 0)
    (α θ : ℝ) :
    (∃ g : ℝ, IsScalar (rotate g5 g ((m : ℂ)⁻¹ • chiralPhase g5 α)) ∧
      IsScalar (rotate g5 g (sumFirstValue g5 h S y m θ - S • (1 : R)))) ↔
      ∃ n : ℤ, α + θ = n * Real.pi := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hk : -(h / m * y) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (div_ne_zero hh hm') hy)
  have e : sumFirstValue g5 h S y m θ - S • (1 : R) = (-(h / m * y)) • chiralPhase g5 (-θ) := by
    unfold sumFirstValue; rw [neg_smul]; abel
  rw [e, common_rotation_iff hg hL hR α (-θ) (inv_ne_zero hm') hk, sub_neg_eq_add]

/-- **Hypothesis** (`L1272-1307`): an `h` term with phase `b` in the propagator is represented by
the effective mass-type operator `Γ e^{ibγ⁵}` with a nonzero coefficient. It is not derived. -/
structure EffectiveOperatorMatching (g5 : R) (b : ℝ) (Γ : ℂ) (Meff : R) : Prop where
  coeff_ne_zero : Γ ≠ 0
  matching : Meff = Γ • chiralPhase g5 (-b)

/-- Under the matching hypothesis, for nonzero projectors and `m ≠ 0`, one rotation removes the
phases of the mass term and of the effective operator exactly when `α - b ∈ πℤ`. -/
theorem effective_mass_common_rotation_iff {g5 : R} (hg : g5 * g5 = 1) (hL : projL g5 ≠ 0)
    (hR : projR g5 ≠ 0) {m : ℝ} (hm : m ≠ 0) (α b : ℝ) {Γ : ℂ} {Meff : R}
    (hM : EffectiveOperatorMatching g5 b Γ Meff) :
    (∃ g : ℝ, IsScalar (rotate g5 g ((m : ℂ) • chiralPhase g5 (-α))) ∧
      IsScalar (rotate g5 g Meff)) ↔ ∃ n : ℤ, α - b = n * Real.pi := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  rw [hM.matching, common_rotation_iff hg hL hR (-α) (-b) hm' hM.coeff_ne_zero]
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨-n, ?_⟩ <;> push_cast <;> linarith

end Correlator

/-- For real `κ` and `x`, the sector partition function is the phase-factorized model with weight
`I_d(2κx)` at angle `α + θ + π`. -/
def realSectorModel (κ : ℝ) : PhaseFactorizedSectorModel where
  g d x := besselI d (2 * (κ * x))
  g_neg d x := by
    have h := besselIC_neg_order d ((2 * (κ * x) : ℝ) : ℂ)
    rw [besselIC_ofReal, besselIC_ofReal] at h
    exact_mod_cast h

lemma sectorZ_eq_realSectorModel (κ x α θ : ℝ) (d : ℤ) :
    sectorZ κ x α θ d = (realSectorModel κ).sectorZ (α + θ + Real.pi) d x := by
  unfold sectorZ PhaseFactorizedSectorModel.sectorZ realSectorModel
  have e : twist α θ = Complex.exp (Complex.I * ((α + θ + Real.pi : ℝ) : ℂ)) := by
    unfold twist
    push_cast
    rw [show Complex.I * ((α : ℂ) + θ + Real.pi) = Complex.I * (α + θ) + Real.pi * Complex.I by ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [e, ← Complex.exp_intCast_mul]
  have h2 : (2 : ℂ) * ((κ : ℂ) * x) = ((2 * (κ * x) : ℝ) : ℂ) := by push_cast; ring
  rw [h2, besselIC_ofReal]
  congr 2; ring

/-- The chiral hypotheses used above hold for `γ⁵ = (-1, 1)` in `ℂ × ℂ`. -/
example : ((-1, 1) : ℂ × ℂ) * (-1, 1) = 1 ∧ projL ((-1, 1) : ℂ × ℂ) ≠ 0 ∧
    projR ((-1, 1) : ℂ × ℂ) ≠ 0 := by
  refine ⟨by ext <;> simp, fun h => ?_, fun h => ?_⟩
  · have := congrArg Prod.fst h
    norm_num [projL] at this
  · have := congrArg Prod.snd h
    norm_num [projR] at this

/-- `α + θ = π/3` is an exceptional angle. -/
example : ∃ N : ℕ, dirichletSum N (twist 0 (Real.pi / 3)) = 0 :=
  (exists_exceptional_iff 0 (Real.pi / 3)).2 ⟨1, 3, ⟨0, rfl⟩, ⟨1, rfl⟩, by norm_num, by simp⟩

/-! ## Provenance -/

def eq02_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_102.hasSum_sectorCorr"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01", "Ai:2020ptm#ASSUMP-02"]
  validityLimits := ["Ai:2020ptm#LIMIT-01"]
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .high⟩

def eq03_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_102.hasSum_sectorZ"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1159
    lineEnd := 1162
    latexLabel := some "Z:Delta:n"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01"]
  validityLimits := ["Ai:2020ptm#LIMIT-01"]
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .high⟩

def eq04_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_102.tendsto_normCorr_minkowski"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1193
    lineEnd := 1201
    latexLabel := some "correlation:effective"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01", "Ai:2020ptm#ASSUMP-02", "Ai:2020ptm#ASSUMP-03", "Ai:2020ptm#ASSUMP-04"]
  validityLimits := ["Ai:2020ptm#LIMIT-01", "Ai:2020ptm#LIMIT-02"]
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .high⟩

def eq05_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_102.hasSum_double_corr"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1234
    lineEnd := 1254
    latexLabel := some "correlation:limtsexchanged"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01", "Ai:2020ptm#ASSUMP-02"]
  validityLimits := ["Ai:2020ptm#LIMIT-01"]
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .high⟩

def claim01_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_102.sum_first_common_rotation_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1272
    lineEnd := 1307
    latexLabel := some "L:eff"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01", "Ai:2020ptm#ASSUMP-02", "Ai:2020ptm#ASSUMP-03", "Ai:2020ptm#ASSUMP-04"]
  validityLimits := ["Ai:2020ptm#LIMIT-01", "Ai:2020ptm#LIMIT-02"]
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .high⟩

end

end LeanHEP.Topics.StrongCP.Extensions.T001_102
