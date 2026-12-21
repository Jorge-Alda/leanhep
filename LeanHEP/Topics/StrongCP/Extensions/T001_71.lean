/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_61
import LeanHEP.Topics.StrongCP.Extensions.T001_62
import Mathlib.Analysis.PSeries

/-!
# T001-71: Higher-order denominator cancellations and `ℓ¹` local data on `besselKernel`

The exterior model uses `Ai:2024cnp` (`arXiv:2404.16026v2`), `cpconservation.tex`,
lines 622–627 (`#EQ-12`, label `eq:O1Omega:Bessel`). The local ratio appears on
lines 634–638 (`#EQ-13`) and in `Ai:2025quf` (`arXiv:2511.04216v1`),
`clearingcomment.tex` lines 257–261 (`#EQ-11`). Both local equations use the label
`exp:val:local`.

## Results

1. **Second-order fixed-index Bessel asymptotics (`bessel_order_two`)**:
   For every `n : ℤ`, as `x → +∞`,
   `x² · (I_n(x) / I_0(x) - 1 + n² / (2 x)) → n² (n² - 2) / 8`.
   Proved directly from integration by parts for `n = 1` and the Bessel recurrence.
2. **Second-order `EQ-12` expansion (`eq12_order_two`)**:
   For any fixed local cutoff `M` and total cutoff `N`,
   `eq12Sum besselKernel m θ α M N x u / I_0(x) = C0 + C1 / x + C2 / x² + o(x⁻²)`, where
   `C0 = phaseWindowSum ψ N · M0` (`coeff0_eq`). Thus `C0` vanishes for all data on a cancelling
   window (`phaseWindowSum ψ N = 0`) and iff `M0 = 0` on a regular one.
   Assume `C0(Z) = C1(Z) = 0` and `C2(Z) ≠ 0`. Then the denominator is eventually nonzero
   (`eq12_second_order_den_ne_zero`), and as `x → +∞`, on either kind of window:
   - if `C0(O) = C1(O) = 0`, then `ratio → C2(O) / C2(Z)` (`second_order_finite`);
   - if `C0(O) = 0`, then `ratio / x → C1(O) / C2(Z)` (`second_order_linear_blowup`). This limit
     is nonzero, so that the ratio grows linearly, iff `C1(O) ≠ 0` (`linear_rate_ne_zero_iff`);
   - `ratio / x² → C0(O) / C2(Z)` (`second_order_quadratic_blowup`). This limit is nonzero, so
     that the ratio grows quadratically, iff `C0(O) ≠ 0` (`quadratic_rate_ne_zero_iff`).
     A regular window alone does not give quadratic growth.
3. **Concrete witnesses on `besselKernel` & exact-zero contrast**:
   - At `ψ = 2π/3` (`m = α = 0`, `M = N = 1`) the `R001-62` denominator `Z_cancel` has
     `phaseWindowSum ψ 1 = 0`, `C0 = C1 = 0`, `C2 = 3/8` and an eventually nonzero `eq12Sum`.
     The ratio tends to `1` for `O = Z_cancel`, and `ratio / x → 4/3 ≠ 0` (linear growth) for
     `O = delta0` (`cancelling_double_zero_witness`).
   - At zero phases (`m = θ = α = 0`), `M = 2` and every `N`, the fourth-difference weight
     `Z_diff4` has a regular window, `C0 = C1 = 0`, `C2 = 3(2N+1)` and an eventually nonzero
     `eq12Sum`. The ratio tends to `1` for `O = Z_diff4`, `ratio / x → -1/3` for `O_diff2`, and
     `ratio / x² → 1/3` for `delta0` (`regular_double_zero_witness`).
   - For `m = θ = α = 0`, `M = 1` and every `N`, the odd weight `Z_odd = delta1 - delta(-1)`
     gives `eq12Sum = 0` for every real `x` (`exact_zero_denominator_contrast`). The quotient
     with `delta0` is zero by totalized division. The condition `ψ = 0` alone leaves the local
     phase free and does not guarantee this cancellation.
4. **Infinite-support `ℓ¹` local data (`HasMoment1`)**:
   - Under finite first moments `∑_j (1 + |j|) ‖u j‖ < ∞` (`HasMoment1`) for `O` and `Z`, with
     `M0∞(Z) ≠ 0` and `D∞(ψ, Z) ≠ 0`, at an odd root (`phaseWindowSum ψ N₀ = 0` for some `N₀`)
     the diagonal iterated limit exists **iff** `M1∞(O) · M0∞(Z) = M0∞(O) · M1∞(Z)`
     (`infinite_odd_root_iff`).
   - Without a finite first moment: `O(j) = 1 / j²` (`j ≥ 1`, else `0`) lies in `ℓ¹(ℤ)`
     (`Summable ‖O ·‖`) and fails `HasMoment1`, and with `Z = delta0` at `m = α = 0`,
     `θ = 2π/3` the diagonal iterated limit does not exist
     (`l1_without_first_moment_diverges`).

**Scope.** These results concern the explicit `besselKernel` and `eq12Sum` finite-cutoff model.
Continuum path-integral factorization is separate.

- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: medium`
- Summary corrections for `R001-71` and the lemmas `scaled_limit_ne_zero_iff`,
  `linear_rate_ne_zero_iff`, `quadratic_rate_ne_zero_iff` (`F001-71`) signed by
  `@arossia94` | `model: claude-opus-5-5` | `effort: high`
-/

namespace LeanHEP.Topics.StrongCP.BesselHigherOrder

open Filter Topology Real
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.BesselKernel
open LeanHEP.Topics.StrongCP.ChargeCutoff
open LeanHEP.Topics.StrongCP.ExteriorRemoval
open LeanHEP.Topics.StrongCP.ExteriorRemoval.Moments
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.SubleadingRootOfUnity

noncomputable section

/-! ## Part 1: Second-order fixed-index Bessel asymptotics `O(x⁻²)` -/

/-- Exponential lower bound `coeff 0 x ≥ (π / 3) * exp (x / 2)` for `x ≥ 0`. -/
lemma coeff_exp_lower {x : ℝ} (hx : 0 ≤ x) :
    Real.pi / 3 * Real.exp (x / 2) ≤ coeff 0 x := by
  have h1 : IntervalIntegrable (fun _ : ℝ => Real.exp (x / 2)) MeasureTheory.volume 0 (Real.pi / 3) :=
    intervalIntegrable_const
  have h2 : IntervalIntegrable (kernel 0 x) MeasureTheory.volume 0 (Real.pi / 3) :=
    (kernel_cont 0 x).intervalIntegrable _ _
  have h3 : IntervalIntegrable (kernel 0 x) MeasureTheory.volume (Real.pi / 3) Real.pi :=
    (kernel_cont 0 x).intervalIntegrable _ _
  have hsplit : coeff 0 x =
      (∫ t in (0 : ℝ)..(Real.pi / 3), kernel 0 x t) +
      (∫ t in (Real.pi / 3)..Real.pi, kernel 0 x t) := by
    unfold coeff
    exact (intervalIntegral.integral_add_adjacent_intervals h2 h3).symm
  have htail : 0 ≤ ∫ t in (Real.pi / 3)..Real.pi, kernel 0 x t := by
    refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ => ?_
    simp [kernel, (Real.exp_pos _).le]
  have hhead : Real.pi / 3 * Real.exp (x / 2) ≤ ∫ t in (0 : ℝ)..(Real.pi / 3), kernel 0 x t := by
    have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) h1 h2 fun t ht => by
      simp only [kernel, Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
      apply Real.exp_le_exp.mpr
      have hcos : (1 / 2 : ℝ) ≤ Real.cos t := by
        rw [← Real.cos_pi_div_three]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ht.2
      nlinarith
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hmono
  linarith

lemma far_endpoint_quartic (x t : ℝ) :
    -16 ≤ (4 + x * Real.cos t) * (1 - Real.cos t) ^ 4 * Real.exp (x * Real.cos t) := by
  have hu (w : ℝ) : -1 ≤ (4 + w) * Real.exp w := by
    have h := Real.add_one_le_exp (-w)
    rw [Real.exp_neg] at h
    have h1 : -(4 + w) ≤ (Real.exp w)⁻¹ := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos w).le
    rw [inv_mul_cancel₀ (Real.exp_pos w).ne'] at h2
    linarith
  have hc := mul_le_mul_of_nonneg_right (hu (x * Real.cos t)) (by positivity : 0 ≤ (1 - Real.cos t) ^ 4)
  have h0 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  have h2 : 1 - Real.cos t ≤ 2 := by linarith [Real.neg_one_le_cos t]
  have h4 : (1 - Real.cos t) ^ 4 ≤ 16 := by
    calc (1 - Real.cos t) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ h0 h2 4
      _ = 16 := by norm_num
  linarith

/-- Moment integral `u_k(x) = ∫_0^π (1 - cos t)^k * exp (x cos t) dt`. -/
def uMoment (k : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..Real.pi, (1 - Real.cos t) ^ k * Real.exp (x * Real.cos t)

lemma uMoment_zero (x : ℝ) : uMoment 0 x = coeff 0 x := by
  simp [uMoment, coeff, kernel]

lemma uMoment_one (x : ℝ) : uMoment 1 x = coeff 0 x - coeff 1 x := by
  unfold uMoment coeff
  have ik0 := (kernel_cont 0 x).intervalIntegrable (0 : ℝ) Real.pi (μ := MeasureTheory.volume)
  have ik1 := (kernel_cont 1 x).intervalIntegrable (0 : ℝ) Real.pi (μ := MeasureTheory.volume)
  rw [← intervalIntegral.integral_sub ik0 ik1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [kernel]
  ring

lemma uMoment_integrable (k : ℕ) (x : ℝ) :
    IntervalIntegrable (fun t => (1 - Real.cos t) ^ k * Real.exp (x * Real.cos t))
      MeasureTheory.volume 0 Real.pi :=
  Continuous.intervalIntegrable (by fun_prop) 0 Real.pi

lemma uMoment_nonneg (k : ℕ) (x : ℝ) : 0 ≤ uMoment k x := by
  refine intervalIntegral.integral_nonneg Real.pi_pos.le fun t _ => ?_
  have h0 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
  positivity

/-- Integration by parts gives two identities and an upper bound on
`(2 * x - 4) * uMoment 3 x`. -/
lemma uMoment_identities (x : ℝ) :
    (2 * x + 1) * uMoment 1 x - coeff 0 x = x * uMoment 2 x ∧
    (2 * x + 2) * uMoment 2 x = 3 * uMoment 1 x + x * uMoment 3 x ∧
    (2 * x - 4) * uMoment 3 x ≤ 5 * uMoment 2 x + 16 * Real.pi := by
  have ibp1 : (∫ t in (0 : ℝ)..Real.pi,
      (Real.cos t - x * Real.sin t ^ 2) * Real.exp (x * Real.cos t)) = 0 := by
    have hd (t : ℝ) : HasDerivAt (fun s => Real.exp (x * Real.cos s) * Real.sin s)
        ((Real.cos t - x * Real.sin t ^ 2) * Real.exp (x * Real.cos t)) t := by
      convert ((Real.hasDerivAt_cos t).const_mul x).exp.mul (Real.hasDerivAt_sin t) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have ibp2 : (∫ t in (0 : ℝ)..Real.pi,
      (3 * (1 - Real.cos t) - (2 * x + 2) * (1 - Real.cos t) ^ 2 + x * (1 - Real.cos t) ^ 3) *
        Real.exp (x * Real.cos t)) = 0 := by
    have hd (t : ℝ) : HasDerivAt
        (fun s => Real.exp (x * Real.cos s) * Real.sin s * (1 - Real.cos s))
        ((3 * (1 - Real.cos t) - (2 * x + 2) * (1 - Real.cos t) ^ 2 + x * (1 - Real.cos t) ^ 3) *
          Real.exp (x * Real.cos t)) t := by
      have h1 : HasDerivAt (fun s => Real.exp (x * Real.cos s) * Real.sin s)
          ((Real.cos t - x * Real.sin t ^ 2) * Real.exp (x * Real.cos t)) t := by
        convert ((Real.hasDerivAt_cos t).const_mul x).exp.mul (Real.hasDerivAt_sin t) using 1
        ring
      have h2 : HasDerivAt (fun s => 1 - Real.cos s) (Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_sub 1
      convert h1.mul h2 using 1
      linear_combination (x * (1 - Real.cos t) - 1) * Real.exp (x * Real.cos t) *
        (Real.sin_sq_add_cos_sq t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have ibp3 : (∫ t in (0 : ℝ)..Real.pi,
      (5 * (1 - Real.cos t) ^ 2 - (2 * x - 4) * (1 - Real.cos t) ^ 3 -
        (4 + x * Real.cos t) * (1 - Real.cos t) ^ 4) * Real.exp (x * Real.cos t)) = 0 := by
    have hd (t : ℝ) : HasDerivAt
        (fun s => Real.exp (x * Real.cos s) * Real.sin s * (2 - Real.cos s) * (1 - Real.cos s) ^ 2)
        ((5 * (1 - Real.cos t) ^ 2 - (2 * x - 4) * (1 - Real.cos t) ^ 3 -
          (4 + x * Real.cos t) * (1 - Real.cos t) ^ 4) * Real.exp (x * Real.cos t)) t := by
      have h1 : HasDerivAt (fun s => Real.exp (x * Real.cos s) * Real.sin s)
          ((Real.cos t - x * Real.sin t ^ 2) * Real.exp (x * Real.cos t)) t := by
        convert ((Real.hasDerivAt_cos t).const_mul x).exp.mul (Real.hasDerivAt_sin t) using 1
        ring
      have h2 : HasDerivAt (fun s => 2 - Real.cos s) (Real.sin t) t := by
        simpa using (Real.hasDerivAt_cos t).const_sub 2
      have h3 : HasDerivAt (fun s => (1 - Real.cos s) ^ 2) (2 * (1 - Real.cos t) * Real.sin t) t := by
        have hbase : HasDerivAt (fun s => 1 - Real.cos s) (Real.sin t) t := by
          simpa using (Real.hasDerivAt_cos t).const_sub 1
        have hp := hbase.pow 2
        refine hp.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
        ring
      have h12 : HasDerivAt (fun s => Real.exp (x * Real.cos s) * Real.sin s * (2 - Real.cos s))
          (((Real.cos t - x * Real.sin t ^ 2) * Real.exp (x * Real.cos t)) * (2 - Real.cos t) +
            (Real.exp (x * Real.cos t) * Real.sin t) * Real.sin t) t := h1.mul h2
      have h123 := h12.mul h3
      refine h123.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
      ring_nf
      rw [Real.sin_sq]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  have i0 := uMoment_integrable 0 x
  have i1 := uMoment_integrable 1 x
  have i2 := uMoment_integrable 2 x
  have i3 := uMoment_integrable 3 x
  refine ⟨?_, ?_, ?_⟩
  · have hcongr : (∫ t in (0 : ℝ)..Real.pi,
        (Real.cos t - x * Real.sin t ^ 2) * Real.exp (x * Real.cos t)) =
        uMoment 0 x - (2 * x + 1) * uMoment 1 x + x * uMoment 2 x := by
      rw [uMoment, uMoment, uMoment, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i0 (i1.const_mul _),
        ← intervalIntegral.integral_add (i0.sub (i1.const_mul _)) (i2.const_mul _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      linear_combination -x * Real.exp (x * Real.cos t) * (Real.sin_sq_add_cos_sq t)
    rw [hcongr, uMoment_zero] at ibp1
    linarith
  · have hcongr : (∫ t in (0 : ℝ)..Real.pi,
        (3 * (1 - Real.cos t) - (2 * x + 2) * (1 - Real.cos t) ^ 2 + x * (1 - Real.cos t) ^ 3) *
          Real.exp (x * Real.cos t)) =
        3 * uMoment 1 x - (2 * x + 2) * uMoment 2 x + x * uMoment 3 x := by
      rw [uMoment, uMoment, uMoment, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
        ← intervalIntegral.integral_add ((i1.const_mul _).sub (i2.const_mul _)) (i3.const_mul _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    rw [hcongr] at ibp2
    linarith
  · have hle : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
        (5 * (1 - Real.cos t) ^ 2 - (2 * x - 4) * (1 - Real.cos t) ^ 3 -
          (4 + x * Real.cos t) * (1 - Real.cos t) ^ 4) * Real.exp (x * Real.cos t) ≤
        5 * ((1 - Real.cos t) ^ 2 * Real.exp (x * Real.cos t)) -
          (2 * x - 4) * ((1 - Real.cos t) ^ 3 * Real.exp (x * Real.cos t)) + 16 := by
      intro t _
      have hf := far_endpoint_quartic x t
      linarith
    have hmono := intervalIntegral.integral_mono_on Real.pi_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (((i2.const_mul 5).sub (i3.const_mul (2 * x - 4))).add intervalIntegrable_const) hle
    rw [ibp3, intervalIntegral.integral_add ((i2.const_mul 5).sub (i3.const_mul (2 * x - 4)))
      intervalIntegrable_const, intervalIntegral.integral_sub (i2.const_mul 5) (i3.const_mul (2 * x - 4)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    unfold uMoment
    linarith

lemma uMoment_two_limit :
    Tendsto (fun x : ℝ => x ^ 2 * (uMoment 2 x / coeff 0 x)) atTop (𝓝 (3 / 4)) := by
  have hu1 : Tendsto (fun x : ℝ => x * (uMoment 1 x / coeff 0 x)) atTop (𝓝 (1 / 2)) := by
    have h := order_one.neg
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num] at h
    refine h.congr' (Eventually.of_forall fun x => ?_)
    dsimp only
    have hc := (coeff_pos x).ne'
    rw [uMoment_one]
    field_simp
    ring
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlo_coef : Tendsto (fun x : ℝ => 3 * x / (2 * x + 2)) atTop (𝓝 (3 / 2)) := by
    have h := tendsto_const_nhds (x := (3 : ℝ)) |>.div ((hinv.const_mul 2).const_add 2) (by norm_num)
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp only [Pi.div_apply]
    field_simp
  have hup_coef : Tendsto (fun x : ℝ => 3 * x * (2 * x - 4) / (4 * x ^ 2 - 9 * x - 8)) atTop (𝓝 (3 / 2)) := by
    have hnum : Tendsto (fun x : ℝ => 3 * (2 - 4 * x⁻¹)) atTop (𝓝 6) := by
      have h0 := ((hinv.const_mul 4).const_sub 2).const_mul 3
      rwa [show (3 : ℝ) * (2 - 4 * 0) = 6 by norm_num] at h0
    have hden : Tendsto (fun x : ℝ => 4 - 9 * x⁻¹ - 8 * (x⁻¹) ^ 2) atTop (𝓝 4) := by
      have hsq : Tendsto (fun x : ℝ => (x⁻¹) ^ 2) atTop (𝓝 0) := by simpa using hinv.pow 2
      simpa using ((hinv.const_mul 9).const_sub 4).sub (hsq.const_mul 8)
    have h := hnum.div hden (by norm_num)
    rw [show (6 : ℝ) / 4 = 3 / 2 by norm_num] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (4 : ℝ)] with x hx
    dsimp only [Pi.div_apply]
    have hx0 : x ≠ 0 := by linarith
    have hd : 4 * x ^ 2 - 9 * x - 8 ≠ 0 := by nlinarith
    field_simp
  have hrem : Tendsto (fun x : ℝ => 48 * x ^ 3 / ((4 * x ^ 2 - 9 * x - 8) * Real.exp (x / 2)))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ => (x / 2) ^ 1 * Real.exp (-(x / 2))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id)
    have hrat : Tendsto (fun x : ℝ => 96 * x ^ 2 / (4 * x ^ 2 - 9 * x - 8)) atTop (𝓝 24) := by
      have hden : Tendsto (fun x : ℝ => 4 - 9 * x⁻¹ - 8 * (x⁻¹) ^ 2) atTop (𝓝 4) := by
        have hsq : Tendsto (fun x : ℝ => (x⁻¹) ^ 2) atTop (𝓝 0) := by simpa using hinv.pow 2
        simpa using ((hinv.const_mul 9).const_sub 4).sub (hsq.const_mul 8)
      have h := tendsto_const_nhds (x := (96 : ℝ)) |>.div hden (by norm_num)
      rw [show (96 : ℝ) / 4 = 24 by norm_num] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (4 : ℝ)] with x hx
      dsimp only [Pi.div_apply]
      have hx0 : x ≠ 0 := by linarith
      have hd : 4 * x ^ 2 - 9 * x - 8 ≠ 0 := by nlinarith
      field_simp
    have hprod := hrat.mul hexp
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (4 : ℝ)] with x hx
    have hd : 4 * x ^ 2 - 9 * x - 8 ≠ 0 := by nlinarith
    have he : Real.exp (x / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [pow_one, Real.exp_neg]
    field_simp
    ring
  have hlo : Tendsto (fun x : ℝ => (3 * x / (2 * x + 2)) * (x * (uMoment 1 x / coeff 0 x)))
      atTop (𝓝 (3 / 4)) := by
    have h0 := hlo_coef.mul hu1
    rwa [show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num] at h0
  have hup : Tendsto (fun x : ℝ =>
      (3 * x * (2 * x - 4) / (4 * x ^ 2 - 9 * x - 8)) * (x * (uMoment 1 x / coeff 0 x)) +
      48 * x ^ 3 / ((4 * x ^ 2 - 9 * x - 8) * Real.exp (x / 2))) atTop (𝓝 (3 / 4)) := by
    have h0 := (hup_coef.mul hu1).add hrem
    rwa [show (3 / 2 : ℝ) * (1 / 2) + 0 = 3 / 4 by norm_num] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have ⟨_, h2, _⟩ := uMoment_identities x
    have h3 : 0 ≤ x * uMoment 3 x := mul_nonneg hx.le (uMoment_nonneg 3 x)
    have hle : 3 * uMoment 1 x ≤ uMoment 2 x * (2 * x + 2) := by linarith
    have hc := coeff_pos x
    have hden : 0 < 2 * x + 2 := by linarith
    have hdiv : 3 * uMoment 1 x / (2 * x + 2) ≤ uMoment 2 x := (div_le_iff₀ hden).mpr hle
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ x ^ 2 / coeff 0 x)
    calc (3 * x / (2 * x + 2)) * (x * (uMoment 1 x / coeff 0 x))
        = (x ^ 2 / coeff 0 x) * (3 * uMoment 1 x / (2 * x + 2)) := by ring
      _ ≤ (x ^ 2 / coeff 0 x) * uMoment 2 x := hmul
      _ = x ^ 2 * (uMoment 2 x / coeff 0 x) := by ring
  · filter_upwards [eventually_gt_atTop (4 : ℝ)] with x hx
    have ⟨_, h2, h3⟩ := uMoment_identities x
    have hden : 0 < 4 * x ^ 2 - 9 * x - 8 := by nlinarith
    have hcomb : (4 * x ^ 2 - 9 * x - 8) * uMoment 2 x ≤
        3 * (2 * x - 4) * uMoment 1 x + 16 * Real.pi * x := by
      have hx3 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ x)
      nlinarith
    have hdiv : uMoment 2 x ≤
        (3 * (2 * x - 4) * uMoment 1 x + 16 * Real.pi * x) / (4 * x ^ 2 - 9 * x - 8) :=
      (le_div_iff₀ hden).mpr (by linarith)
    have hc := coeff_pos x
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ x ^ 2 / coeff 0 x)
    have hexp := coeff_exp_lower (by linarith : 0 ≤ x)
    have hterm2 : x ^ 2 / coeff 0 x * (16 * Real.pi * x / (4 * x ^ 2 - 9 * x - 8)) ≤
        48 * x ^ 3 / ((4 * x ^ 2 - 9 * x - 8) * Real.exp (x / 2)) := by
      have he : 0 < Real.exp (x / 2) := Real.exp_pos _
      rw [show x ^ 2 / coeff 0 x * (16 * Real.pi * x / (4 * x ^ 2 - 9 * x - 8)) =
          16 * Real.pi * x ^ 3 / ((4 * x ^ 2 - 9 * x - 8) * coeff 0 x) by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : 16 * Real.pi * x ^ 3 * ((4 * x ^ 2 - 9 * x - 8) * Real.exp (x / 2)) =
          48 * x ^ 3 * (4 * x ^ 2 - 9 * x - 8) * (Real.pi / 3 * Real.exp (x / 2)) := by ring
      have h2' : 48 * x ^ 3 * ((4 * x ^ 2 - 9 * x - 8) * coeff 0 x) =
          48 * x ^ 3 * (4 * x ^ 2 - 9 * x - 8) * coeff 0 x := by ring
      rw [h1, h2']
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    calc x ^ 2 * (uMoment 2 x / coeff 0 x)
        = (x ^ 2 / coeff 0 x) * uMoment 2 x := by ring
      _ ≤ (x ^ 2 / coeff 0 x) *
            ((3 * (2 * x - 4) * uMoment 1 x + 16 * Real.pi * x) / (4 * x ^ 2 - 9 * x - 8)) := hmul
      _ = (3 * x * (2 * x - 4) / (4 * x ^ 2 - 9 * x - 8)) * (x * (uMoment 1 x / coeff 0 x)) +
            x ^ 2 / coeff 0 x * (16 * Real.pi * x / (4 * x ^ 2 - 9 * x - 8)) := by ring
      _ ≤ (3 * x * (2 * x - 4) / (4 * x ^ 2 - 9 * x - 8)) * (x * (uMoment 1 x / coeff 0 x)) +
            48 * x ^ 3 / ((4 * x ^ 2 - 9 * x - 8) * Real.exp (x / 2)) := by linarith

/-- Second-order asymptotic property at index `n`:
`x² · (I_n(x)/I_0(x) - 1 + n²/(2x)) → n²(n² - 2)/8`. -/
def secondOrder (n : ℤ) : Prop :=
  Tendsto (fun x : ℝ => x ^ 2 * (coeff n x / coeff 0 x - 1 + (n : ℝ) ^ 2 / (2 * x)))
    atTop (𝓝 ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 2) / 8))

lemma secondOrder_one : secondOrder 1 := by
  unfold secondOrder
  have h1 := order_one.neg
  have h2 := uMoment_two_limit
  have hcomb : Tendsto (fun x : ℝ =>
      (-(x * (coeff 1 x / coeff 0 x - 1)) - x ^ 2 * (uMoment 2 x / coeff 0 x)) / 2)
      atTop (𝓝 ((-(-1 / 2 : ℝ) - 3 / 4) / 2)) :=
    (h1.sub h2).div_const 2
  rw [show (-(-1 / 2 : ℝ) - 3 / 4) / 2 = ((1 : ℤ) : ℝ) ^ 2 * (((1 : ℤ) : ℝ) ^ 2 - 2) / 8 by norm_num]
    at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have ⟨hid, _, _⟩ := uMoment_identities x
  rw [uMoment_one] at hid
  have hc := (coeff_pos x).ne'
  have hx0 : x ≠ 0 := hx.ne'
  simp only [Int.cast_one, one_pow]
  field_simp
  linear_combination hid

lemma next_secondOrder (n : ℤ) (h : secondOrder (n - 1)) (h' : AnalyticInsertion.correction n) :
    secondOrder (n + 1) := by
  unfold secondOrder at h ⊢
  unfold AnalyticInsertion.correction at h'
  have ht := h.sub (h'.const_mul (2 * (n : ℝ)))
  rw [show (((n - 1 : ℤ) : ℝ) ^ 2 * (((n - 1 : ℤ) : ℝ) ^ 2 - 2) / 8 -
      2 * (n : ℝ) * (-((n : ℝ) ^ 2) / 2)) =
      (((n + 1 : ℤ) : ℝ) ^ 2 * (((n + 1 : ℤ) : ℝ) ^ 2 - 2) / 8) by push_cast; ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hc := (coeff_pos x).ne'
  have hx0 : x ≠ 0 := hx.ne'
  have hrec : x * (coeff (n - 1) x - coeff (n + 1) x) = 2 * (n : ℝ) * coeff n x := by
    linarith [coeff_recurrence n x]
  field_simp
  push_cast
  linear_combination 2 * hrec

/-- **Second-order fixed-index Bessel asymptotics.** For every `n : ℤ`,
`x² · (I_n(x)/I_0(x) - 1 + n²/(2x)) → n²(n² - 2)/8` as `x → +∞`. -/
theorem bessel_order_two (n : ℤ) :
    Tendsto (fun x : ℝ => x ^ 2 * (besselI n x / besselI 0 x - 1 + (n : ℝ) ^ 2 / (2 * x)))
      atTop (𝓝 ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 2) / 8)) := by
  have hall : ∀ k : ℤ, secondOrder k := by
    intro k
    induction k using Int.negInduction with
    | nat m =>
      induction m using Nat.twoStepInduction with
      | zero =>
        unfold secondOrder
        simp [div_self (coeff_pos _).ne']
      | one =>
        simpa using secondOrder_one
      | more m hm _ =>
        rw [show ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by omega]
        refine next_secondOrder ((m + 1 : ℕ) : ℤ) ?_ (all_corrections _)
        rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
        exact hm
    | neg ih m =>
      have he (x : ℝ) : coeff (-(m : ℤ)) x = coeff m x := by
        simp [coeff, kernel, neg_mul]
      unfold secondOrder
      simp only [he, Int.cast_neg, neg_sq]
      exact ih m
  have hn := hall n
  unfold secondOrder at hn
  simpa [besselI, div_div_div_cancel_right₀ Real.pi_pos.ne'] using hn

/-! ## Part 2: Second-order `EQ-12` expansion and fixed-cutoff classification -/

/-- Leading `O(1)` coefficient of `eq12Sum / I_0(x)`. -/
def coeff0 (m : ℕ) (θ α : ℝ) (M N : ℕ) (u : ℤ → ℂ) : ℂ :=
  ∑ k ∈ sectorWindow N, ∑ j ∈ sectorWindow M,
    phaseExp (effAngle θ α m) ^ k * localWeighted m α u j

/-- Subleading `O(x⁻¹)` coefficient of `eq12Sum / I_0(x)`. -/
def coeff1 (m : ℕ) (θ α : ℝ) (M N : ℕ) (u : ℤ → ℂ) : ℂ :=
  -(1 / 2 : ℂ) * ∑ k ∈ sectorWindow N, ∑ j ∈ sectorWindow M,
    (((k - j : ℤ) : ℂ) ^ 2) * phaseExp (effAngle θ α m) ^ k * localWeighted m α u j

/-- Second-order `O(x⁻²)` coefficient of `eq12Sum / I_0(x)`. -/
def coeff2 (m : ℕ) (θ α : ℝ) (M N : ℕ) (u : ℤ → ℂ) : ℂ :=
  (1 / 8 : ℂ) * ∑ k ∈ sectorWindow N, ∑ j ∈ sectorWindow M,
    (((k - j : ℤ) : ℂ) ^ 2 * (((k - j : ℤ) : ℂ) ^ 2 - 2)) *
      phaseExp (effAngle θ α m) ^ k * localWeighted m α u j

lemma coeff0_eq (m : ℕ) (θ α : ℝ) (M N : ℕ) (u : ℤ → ℂ) :
    coeff0 m θ α M N u = phaseWindowSum (effAngle θ α m) N * localMoment0 m α M u := by
  unfold coeff0 phaseWindowSum localMoment0
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [phaseExp_zpow]

lemma eq12Sum_bessel_eq (m : ℕ) (θ α : ℝ) (M N : ℕ) (x : ℝ) (u : ℤ → ℂ) :
    eq12Sum besselKernel m θ α M N x u =
      ∑ k ∈ sectorWindow N, ∑ j ∈ sectorWindow M,
        phaseExp (effAngle θ α m) ^ k * localWeighted m α u j * (besselI (k - j) x : ℂ) := by
  unfold eq12Sum localWeighted localPhase effAngle besselKernel
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hph : phaseExp (θ + α + (m : ℝ) * Real.pi) ^ k =
      phaseExp θ ^ k * extPhaseBase m α ^ k := by
    rw [phaseExp_zpow, phaseExp_zpow]
    unfold extPhaseBase
    rw [mul_zpow, ← Complex.exp_intCast_mul]
    have hpow : (-1 : ℂ) ^ m = Complex.exp (Complex.I * ((m : ℝ) * Real.pi : ℂ)) := by
      rw [show Complex.I * ((m : ℝ) * Real.pi : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_natCast_mul, Complex.exp_pi_mul_I]
    rw [hpow, ← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hinv : extPhaseBase m α ^ (k - j) = extPhaseBase m α ^ k * (extPhaseBase m α)⁻¹ ^ j := by
    have hne : extPhaseBase m α ≠ 0 := by
      unfold extPhaseBase
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
    rw [zpow_sub₀ hne, inv_zpow]
    ring
  rw [hph, hinv]
  ring

lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a : ι → ℂ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Second-order `EQ-12` expansion on `besselKernel`.** -/
theorem eq12_order_two (m : ℕ) (θ α : ℝ) (M N : ℕ) (u : ℤ → ℂ) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ 2 *
      (eq12Sum besselKernel m θ α M N x u / (besselI 0 x : ℂ) -
        coeff0 m θ α M N u - coeff1 m θ α M N u / (x : ℂ)))
      atTop (𝓝 (coeff2 m θ α M N u)) := by
  have hterm : ∀ (k j : ℤ),
      Tendsto (fun x : ℝ => phaseExp (effAngle θ α m) ^ k * localWeighted m α u j *
        ((x : ℂ) ^ 2 * ((besselI (k - j) x : ℂ) / (besselI 0 x : ℂ) - 1 +
          ((k - j : ℤ) : ℂ) ^ 2 / (2 * (x : ℂ)))))
      atTop (𝓝 (phaseExp (effAngle θ α m) ^ k * localWeighted m α u j *
        (((k - j : ℤ) : ℂ) ^ 2 * (((k - j : ℤ) : ℂ) ^ 2 - 2) / 8))) := by
    intro k j
    have hb := (Complex.continuous_ofReal.tendsto _).comp (bessel_order_two (k - j))
    have hmul : Tendsto (fun x : ℝ => phaseExp (effAngle θ α m) ^ k * localWeighted m α u j *
        ((x ^ 2 * (besselI (k - j) x / besselI 0 x - 1 + ((k - j : ℤ) : ℝ) ^ 2 / (2 * x)) : ℝ) : ℂ))
      atTop (𝓝 (phaseExp (effAngle θ α m) ^ k * localWeighted m α u j *
        (((k - j : ℤ) : ℂ) ^ 2 * (((k - j : ℤ) : ℂ) ^ 2 - 2) / 8))) := by
      simpa [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_pow, Complex.ofReal_intCast, Complex.ofReal_ofNat] using
        hb.const_mul (phaseExp (effAngle θ α m) ^ k * localWeighted m α u j)
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    push_cast
    rfl
  have hsum := tendsto_sum_finset (sectorWindow N) _ _ fun k _ =>
    tendsto_sum_finset (sectorWindow M) _ _ fun j _ => hterm k j
  have hlim : (∑ k ∈ sectorWindow N, ∑ j ∈ sectorWindow M,
      phaseExp (effAngle θ α m) ^ k * localWeighted m α u j *
        (((k - j : ℤ) : ℂ) ^ 2 * (((k - j : ℤ) : ℂ) ^ 2 - 2) / 8)) =
      coeff2 m θ α M N u := by
    unfold coeff2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [eq12Sum_bessel_eq]
  unfold coeff0 coeff1
  rw [Finset.sum_div, Finset.mul_sum (sectorWindow N) _ (-(1 / 2 : ℂ)), Finset.sum_div,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_div, Finset.mul_sum (sectorWindow M) _ (-(1 / 2 : ℂ)), Finset.sum_div,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

lemma eq12_order_one (m : ℕ) (θ α : ℝ) (M N : ℕ) (u : ℤ → ℂ) :
    Tendsto (fun x : ℝ => (x : ℂ) *
      (eq12Sum besselKernel m θ α M N x u / (besselI 0 x : ℂ) - coeff0 m θ α M N u))
      atTop (𝓝 (coeff1 m θ α M N u)) := by
  have h2 := (eq12_order_two m θ α M N u).mul
    ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero)
  have hadd := h2.add_const (coeff1 m θ α M N u)
  rw [Complex.ofReal_zero, mul_zero, zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.mul_apply, Function.comp_apply]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.ofReal_inv]
  field_simp
  ring

lemma eq12_order_zero (m : ℕ) (θ α : ℝ) (M N : ℕ) (u : ℤ → ℂ) :
    Tendsto (fun x : ℝ => eq12Sum besselKernel m θ α M N x u / (besselI 0 x : ℂ))
      atTop (𝓝 (coeff0 m θ α M N u)) := by
  have h1 := (eq12_order_one m θ α M N u).mul
    ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero)
  have hadd := h1.add_const (coeff0 m θ α M N u)
  rw [Complex.ofReal_zero, mul_zero, zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.mul_apply, Function.comp_apply]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.ofReal_inv]
  field_simp
  ring

/-- When `coeff0(Z) = 0`, `coeff1(Z) = 0`, and `coeff2(Z) ≠ 0`, the denominator `eq12Sum` is
eventually nonzero and scales as `coeff2(Z) * I_0(x) / x²`. -/
lemma eq12_second_order_den_ne_zero {m M N : ℕ} {θ α : ℝ} {Z : ℤ → ℂ}
    (h0 : coeff0 m θ α M N Z = 0) (h1 : coeff1 m θ α M N Z = 0)
    (h2 : coeff2 m θ α M N Z ≠ 0) :
    ∀ᶠ x in atTop, eq12Sum besselKernel m θ α M N x Z ≠ 0 := by
  have hlim := eq12_order_two m θ α M N Z
  simp only [h0, h1, sub_zero, zero_div] at hlim
  filter_upwards [hlim.eventually_ne h2, eventually_gt_atTop (0 : ℝ)] with x hx _
  intro hz
  rw [hz, zero_div, mul_zero] at hx
  exact hx rfl

/-- **Second-order finite limit** (applies to both Regime (1) cancelling windows and Regime (2)
regular windows when `coeff0 = coeff1 = 0` for both `O` and `Z`, and `coeff2(Z) ≠ 0`). -/
theorem second_order_finite {m M N : ℕ} {θ α : ℝ} {O Z : ℤ → ℂ}
    (hO0 : coeff0 m θ α M N O = 0) (hO1 : coeff1 m θ α M N O = 0)
    (hZ0 : coeff0 m θ α M N Z = 0) (hZ1 : coeff1 m θ α M N Z = 0)
    (hZ2 : coeff2 m θ α M N Z ≠ 0) :
    Tendsto (fun x => eq12Sum besselKernel m θ α M N x O / eq12Sum besselKernel m θ α M N x Z)
      atTop (𝓝 (coeff2 m θ α M N O / coeff2 m θ α M N Z)) := by
  have hO := eq12_order_two m θ α M N O
  have hZ := eq12_order_two m θ α M N Z
  simp only [hO0, hO1, sub_zero, zero_div] at hO
  simp only [hZ0, hZ1, sub_zero, zero_div] at hZ
  refine (hO.div hZ hZ2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.div_apply]
  have hx1 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hb0 : (besselI 0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (besselI_zero_pos x).ne'
  field_simp [hx1, hb0]

/-- **Second-order linear rate** (on either kind of window). If
`coeff0(O) = coeff0(Z) = coeff1(Z) = 0` and `coeff2(Z) ≠ 0`, then
`ratio / x → coeff1(O) / coeff2(Z)`. The limit is nonzero, so that the ratio grows linearly,
iff `coeff1(O) ≠ 0` (`linear_rate_ne_zero_iff`). -/
theorem second_order_linear_blowup {m M N : ℕ} {θ α : ℝ} {O Z : ℤ → ℂ}
    (hO0 : coeff0 m θ α M N O = 0) (hZ0 : coeff0 m θ α M N Z = 0)
    (hZ1 : coeff1 m θ α M N Z = 0) (hZ2 : coeff2 m θ α M N Z ≠ 0) :
    Tendsto (fun x => (eq12Sum besselKernel m θ α M N x O / eq12Sum besselKernel m θ α M N x Z) / (x : ℂ))
      atTop (𝓝 (coeff1 m θ α M N O / coeff2 m θ α M N Z)) := by
  have hO := eq12_order_one m θ α M N O
  have hZ := eq12_order_two m θ α M N Z
  simp only [hO0, sub_zero] at hO
  simp only [hZ0, hZ1, sub_zero, zero_div] at hZ
  refine (hO.div hZ hZ2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.div_apply]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hb0 : (besselI 0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (besselI_zero_pos x).ne'
  field_simp

/-- **Second-order quadratic rate** (on either kind of window). If `coeff0(Z) = coeff1(Z) = 0`
and `coeff2(Z) ≠ 0`, then `ratio / x² → coeff0(O) / coeff2(Z)`. The limit is nonzero, so that
the ratio grows quadratically, iff `coeff0(O) ≠ 0` (`quadratic_rate_ne_zero_iff`). On a
cancelling window `coeff0(O) = 0` by `coeff0_eq`, so the quadratic rate vanishes there. -/
theorem second_order_quadratic_blowup {m M N : ℕ} {θ α : ℝ} {O Z : ℤ → ℂ}
    (hZ0 : coeff0 m θ α M N Z = 0) (hZ1 : coeff1 m θ α M N Z = 0)
    (hZ2 : coeff2 m θ α M N Z ≠ 0) :
    Tendsto (fun x => (eq12Sum besselKernel m θ α M N x O / eq12Sum besselKernel m θ α M N x Z) / (x : ℂ) ^ 2)
      atTop (𝓝 (coeff0 m θ α M N O / coeff2 m θ α M N Z)) := by
  have hO := eq12_order_zero m θ α M N O
  have hZ := eq12_order_two m θ α M N Z
  simp only [hZ0, hZ1, sub_zero, zero_div] at hZ
  refine (hO.div hZ hZ2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.div_apply]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hb0 : (besselI 0 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (besselI_zero_pos x).ne'
  field_simp

/-- A limit of the form `a / b` with `b ≠ 0` is a nonzero limit iff `a ≠ 0`. -/
lemma scaled_limit_ne_zero_iff {f : ℝ → ℂ} {a b : ℂ} (hb : b ≠ 0)
    (hf : Tendsto f atTop (𝓝 (a / b))) :
    (∃ L : ℂ, L ≠ 0 ∧ Tendsto f atTop (𝓝 L)) ↔ a ≠ 0 := by
  constructor
  · rintro ⟨L, hL, h⟩ ha
    apply hL
    rw [tendsto_nhds_unique h hf, ha, zero_div]
  · exact fun ha => ⟨_, div_ne_zero ha hb, hf⟩

/-- Under the hypotheses of `second_order_linear_blowup`, `ratio / x` has a nonzero limit iff
`coeff1(O) ≠ 0` (the equivalence of `R001-71`'s `linear_rate_iff`). -/
theorem linear_rate_ne_zero_iff {m M N : ℕ} {θ α : ℝ} {O Z : ℤ → ℂ}
    (hO0 : coeff0 m θ α M N O = 0) (hZ0 : coeff0 m θ α M N Z = 0)
    (hZ1 : coeff1 m θ α M N Z = 0) (hZ2 : coeff2 m θ α M N Z ≠ 0) :
    (∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun x =>
      (eq12Sum besselKernel m θ α M N x O / eq12Sum besselKernel m θ α M N x Z) /
        (x : ℂ)) atTop (𝓝 L)) ↔ coeff1 m θ α M N O ≠ 0 :=
  scaled_limit_ne_zero_iff hZ2 (second_order_linear_blowup hO0 hZ0 hZ1 hZ2)

/-- Under the hypotheses of `second_order_quadratic_blowup`, `ratio / x²` has a nonzero limit
iff `coeff0(O) ≠ 0`; regularity of the window alone does not suffice (the equivalence of
`R001-71`'s `quadratic_rate_iff`). -/
theorem quadratic_rate_ne_zero_iff {m M N : ℕ} {θ α : ℝ} {O Z : ℤ → ℂ}
    (hZ0 : coeff0 m θ α M N Z = 0) (hZ1 : coeff1 m θ α M N Z = 0)
    (hZ2 : coeff2 m θ α M N Z ≠ 0) :
    (∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun x =>
      (eq12Sum besselKernel m θ α M N x O / eq12Sum besselKernel m θ α M N x Z) /
        (x : ℂ) ^ 2) atTop (𝓝 L)) ↔ coeff0 m θ α M N O ≠ 0 :=
  scaled_limit_ne_zero_iff hZ2 (second_order_quadratic_blowup (O := O) hZ0 hZ1 hZ2)

/-- On a cancelling window (`phaseWindowSum ψ N = 0`), `coeff1` vanishes iff `corrected` vanishes. -/
lemma coeff1_eq_zero_iff_corrected {m M N : ℕ} {θ α : ℝ} {u : ℤ → ℂ}
    (hS : phaseWindowSum (effAngle θ α m) N = 0) :
    coeff1 m θ α M N u = 0 ↔ corrected m α (effAngle θ α m) M u = 0 := by
  set ψ := effAngle θ α m
  have hrew : coeff1 m θ α M N u =
      (-(1 / 2 : ℂ) * moment2 ψ N) * corrected m α ψ M u := by
    have hm2 : moment2 ψ N ≠ 0 := moment2_ne_zero_of_phaseWindowSum_eq_zero hS
    have hm1 : moment1 ψ N = -(Complex.I * (Real.tan (ψ / 2) : ℂ)) * moment2 ψ N := by
      have h := (div_eq_iff hm2).mp (moment1_div_moment2_eq_neg_I_tan hS)
      rw [h]
      ring
    have hexp : coeff1 m θ α M N u =
        -(1 / 2 : ℂ) * moment2 ψ N * localMoment0 m α M u +
          moment1 ψ N * localMoment1 m α M u := by
      unfold coeff1 moment2 moment1 localMoment0 localMoment1
      have hsub : ∀ k j : ℤ,
          (((k - j : ℤ) : ℂ) ^ 2) * phaseExp ψ ^ k * localWeighted m α u j =
          ((k : ℂ) ^ 2 * phaseExp ψ ^ k) * localWeighted m α u j -
          2 * ((k : ℂ) * phaseExp ψ ^ k) * ((j : ℂ) * localWeighted m α u j) +
          (phaseExp ψ ^ k) * ((j : ℂ) ^ 2 * localWeighted m α u j) := by
        intro k j; push_cast; ring
      have hsum_eq : ∑ k ∈ sectorWindow N, ∑ j ∈ sectorWindow M,
          (((k - j : ℤ) : ℂ) ^ 2) * phaseExp ψ ^ k * localWeighted m α u j =
          ∑ k ∈ sectorWindow N, ∑ j ∈ sectorWindow M,
          (((k : ℂ) ^ 2 * phaseExp ψ ^ k) * localWeighted m α u j -
          2 * ((k : ℂ) * phaseExp ψ ^ k) * ((j : ℂ) * localWeighted m α u j) +
          (phaseExp ψ ^ k) * ((j : ℂ) ^ 2 * localWeighted m α u j)) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => hsub k j
      rw [hsum_eq]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hS0 : (∑ k ∈ sectorWindow N, phaseExp ψ ^ k) = 0 := by
        simpa [phaseWindowSum, phaseExp_zpow] using hS
      rw [hS0, zero_mul, add_zero, ← Finset.mul_sum]
      ring
    rw [hexp, hm1, corrected, Moments.correction]
    ring
  rw [hrew, mul_eq_zero]
  have hm2 : moment2 ψ N ≠ 0 := moment2_ne_zero_of_phaseWindowSum_eq_zero hS
  simp [hm2]

/-! ## Part 3: Concrete witnesses on `besselKernel` and exact-zero contrast -/

/-- The `R001-62` denominator at `m = α = 0`, `θ = 2π/3` and `M = N = 1` has
`M₀ = 1`, `corrected = 0` and `coeff2 = 3/8`. -/
def Z_cancel (j : ℤ) : ℂ :=
  if j = 0 then 1
  else if j = 1 then -(2 * Moments.correction (2 * Real.pi / 3))⁻¹
  else if j = -1 then (2 * Moments.correction (2 * Real.pi / 3))⁻¹
  else 0

lemma phaseExp_two_pi_div_three :
    phaseExp (2 * Real.pi / 3) = (-1 / 2 : ℂ) + Complex.I * (Real.sqrt 3 / 2 : ℝ) := by
  unfold phaseExp
  rw [show Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

lemma phaseExp_neg_two_pi_div_three :
    phaseExp (2 * Real.pi / 3) ^ (-1 : ℤ) = (-1 / 2 : ℂ) - Complex.I * (Real.sqrt 3 / 2 : ℝ) := by
  rw [phaseExp_zpow]
  have hexp : Complex.I * ((-1 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) =
      ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

lemma correction_two_pi_div_three :
    Moments.correction (2 * Real.pi / 3) = 2 * Complex.I * (Real.sqrt 3 : ℂ) := by
  unfold Moments.correction
  rw [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three]

/-- **Regime (1) concrete witness on `besselKernel`** (`m = 0, α = 0, θ = 2π/3, M = N = 1`):
`phaseWindowSum (2π/3) 1 = 0`, `M₀(Z_cancel) = 1 ≠ 0`, `corrected(Z_cancel) = 0`,
`coeff2(Z_cancel) = 3/8 ≠ 0`, so the denominator is eventually nonzero; `(Z_cancel, Z_cancel)`
converges to `1`, whereas `(delta0, Z_cancel)` blows up linearly with `ratio / x → 4/3`. -/
theorem cancelling_double_zero_witness :
    phaseWindowSum (effAngle (2 * Real.pi / 3) 0 0) 1 = 0 ∧
    coeff0 0 (2 * Real.pi / 3) 0 1 1 Z_cancel = 0 ∧
    coeff1 0 (2 * Real.pi / 3) 0 1 1 Z_cancel = 0 ∧
    coeff2 0 (2 * Real.pi / 3) 0 1 1 Z_cancel = 3 / 8 ∧
    (∀ᶠ x in atTop, eq12Sum besselKernel 0 (2 * Real.pi / 3) 0 1 1 x Z_cancel ≠ 0) ∧
    Tendsto (fun x => eq12Sum besselKernel 0 (2 * Real.pi / 3) 0 1 1 x Z_cancel /
      eq12Sum besselKernel 0 (2 * Real.pi / 3) 0 1 1 x Z_cancel) atTop (𝓝 1) ∧
    Tendsto (fun x => (eq12Sum besselKernel 0 (2 * Real.pi / 3) 0 1 1 x delta0 /
      eq12Sum besselKernel 0 (2 * Real.pi / 3) 0 1 1 x Z_cancel) / (x : ℂ)) atTop (𝓝 (4 / 3)) := by
  have heff : effAngle (2 * Real.pi / 3) 0 0 = 2 * Real.pi / 3 := by simp [effAngle]
  have hS : phaseWindowSum (effAngle (2 * Real.pi / 3) 0 0) 1 = 0 := by
    rw [heff]
    have hsw : sectorWindow 1 = ({-1, 0, 1} : Finset ℤ) := by decide
    unfold phaseWindowSum
    rw [hsw]
    simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    have hp1 : Complex.exp (Complex.I * (1 : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
        phaseExp (2 * Real.pi / 3) := by simp [phaseExp]
    have hpm1 : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
        phaseExp (2 * Real.pi / 3) ^ (-1 : ℤ) := by
      rw [phaseExp_zpow]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Int.cast_one]
    rw [hp1, hpm1, phaseExp_neg_two_pi_div_three, phaseExp_two_pi_div_three]
    ring
  have hc0Z : coeff0 0 (2 * Real.pi / 3) 0 1 1 Z_cancel = 0 := by
    rw [coeff0_eq, hS, zero_mul]
  have hc0O : coeff0 0 (2 * Real.pi / 3) 0 1 1 delta0 = 0 := by
    rw [coeff0_eq, hS, zero_mul]
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsw : sectorWindow 1 = ({-1, 0, 1} : Finset ℤ) := by decide
  have hlw : ∀ j : ℤ, localWeighted 0 0 Z_cancel j = Z_cancel j := fun j => by
    simp [localWeighted, localPhase, extPhaseBase]
  have hlw0 : ∀ j : ℤ, localWeighted 0 0 delta0 j = delta0 j := fun j => by
    simp [localWeighted, localPhase, extPhaseBase]
  have hcorr_ne : Moments.correction (2 * Real.pi / 3) ≠ 0 := by
    rw [correction_two_pi_div_three]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsqrt3
  have hc1Z : coeff1 0 (2 * Real.pi / 3) 0 1 1 Z_cancel = 0 := by
    rw [coeff1_eq_zero_iff_corrected hS, heff, corrected, localMoment0, localMoment1, hsw]
    simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hlw, Z_cancel]
    norm_num
    field_simp [hcorr_ne]
    ring
  have hc1O : coeff1 0 (2 * Real.pi / 3) 0 1 1 delta0 = 1 / 2 := by
    unfold coeff1
    rw [heff, hsw]
    simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hlw0, delta0, zpow_one, zpow_zero]
    rw [phaseExp_neg_two_pi_div_three, phaseExp_two_pi_div_three]
    norm_num
  have hc2Z : coeff2 0 (2 * Real.pi / 3) 0 1 1 Z_cancel = 3 / 8 := by
    unfold coeff2
    rw [heff, hsw]
    simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
      Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), hlw, Z_cancel, zpow_one, zpow_zero]
    rw [phaseExp_neg_two_pi_div_three, phaseExp_two_pi_div_three, correction_two_pi_div_three]
    norm_num
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    field_simp [hsqrt3, Complex.I_ne_zero]
    ring_nf
    rw [hI2]
    ring
  have hc2Z_ne : coeff2 0 (2 * Real.pi / 3) 0 1 1 Z_cancel ≠ 0 := by rw [hc2Z]; norm_num
  refine ⟨hS, hc0Z, hc1Z, hc2Z, eq12_second_order_den_ne_zero hc0Z hc1Z hc2Z_ne, ?_, ?_⟩
  · simpa [hc2Z] using second_order_finite hc0Z hc1Z hc0Z hc1Z hc2Z_ne
  · have hlin := second_order_linear_blowup hc0O hc0Z hc1Z hc2Z_ne
    rw [hc1O, hc2Z, show (1 / 2 : ℂ) / (3 / 8 : ℂ) = 4 / 3 by norm_num] at hlin
    exact hlin

/-- On `sectorWindow 2` the fourth difference has unweighted moments
`M₀ = M₁ = M₂ = M₃ = 0` and `M₄ = 24`. -/
def Z_diff4 (j : ℤ) : ℂ :=
  if j = 0 then 6
  else if j = 1 ∨ j = -1 then -4
  else if j = 2 ∨ j = -2 then 1
  else 0

/-- On `sectorWindow 2` the second difference has unweighted moments
`M₀ = M₁ = 0` and `M₂ = 2`. -/
def O_diff2 (j : ℤ) : ℂ :=
  if j = 0 then -2
  else if j = 1 ∨ j = -1 then 1
  else 0

/-- **Regime (2) concrete witness on `besselKernel`** (`m = 0, θ = 0, α = 0, M = 2`, any `N`):
`phaseWindowSum 0 N = 2N + 1 ≠ 0`, `coeff0(Z_diff4) = coeff1(Z_diff4) = 0`,
`coeff2(Z_diff4) = 3(2N+1) ≠ 0`, giving quadratic blowup `ratio / x² → 1/3` for `delta0`,
linear blowup `ratio / x → -1/3` for `O_diff2`, and finite limit `1` for `Z_diff4`. -/
theorem regular_double_zero_witness (N : ℕ) :
    phaseWindowSum (effAngle 0 0 0) N ≠ 0 ∧
    coeff0 0 0 0 2 N Z_diff4 = 0 ∧
    coeff1 0 0 0 2 N Z_diff4 = 0 ∧
    coeff2 0 0 0 2 N Z_diff4 = 3 * ((2 * N + 1 : ℕ) : ℂ) ∧
    (∀ᶠ x in atTop, eq12Sum besselKernel 0 0 0 2 N x Z_diff4 ≠ 0) ∧
    Tendsto (fun x => eq12Sum besselKernel 0 0 0 2 N x Z_diff4 /
      eq12Sum besselKernel 0 0 0 2 N x Z_diff4) atTop (𝓝 1) ∧
    Tendsto (fun x => (eq12Sum besselKernel 0 0 0 2 N x O_diff2 /
      eq12Sum besselKernel 0 0 0 2 N x Z_diff4) / (x : ℂ)) atTop (𝓝 (-1 / 3)) ∧
    Tendsto (fun x => (eq12Sum besselKernel 0 0 0 2 N x delta0 /
      eq12Sum besselKernel 0 0 0 2 N x Z_diff4) / (x : ℂ) ^ 2) atTop (𝓝 (1 / 3)) := by
  have heff : effAngle 0 0 0 = 0 := by simp [effAngle]
  have hcard : (sectorWindow N).card = 2 * N + 1 := by
    simp only [sectorWindow, Int.card_Icc]
    omega
  have hS_val : phaseWindowSum (effAngle 0 0 0) N = ((2 * N + 1 : ℕ) : ℂ) := by
    simp only [phaseWindowSum, heff, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have h2N1 : ((2 * N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : phaseWindowSum (effAngle 0 0 0) N ≠ 0 := by rw [hS_val]; exact h2N1
  have hsw2 : sectorWindow 2 = ({-2, -1, 0, 1, 2} : Finset ℤ) := by decide
  have hlw : ∀ u j, localWeighted 0 0 u j = u j := fun u j => by
    simp [localWeighted, localPhase, extPhaseBase]
  have hp0 : phaseExp 0 = 1 := by simp [phaseExp]
  have hc0Z : coeff0 0 0 0 2 N Z_diff4 = 0 := by
    rw [coeff0_eq, localMoment0, hsw2]
    simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
      Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), hlw, Z_diff4]
    norm_num
  have hc0O2 : coeff0 0 0 0 2 N O_diff2 = 0 := by
    rw [coeff0_eq, localMoment0, hsw2]
    simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
      Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), hlw, O_diff2]
    norm_num
  have hc0d0 : coeff0 0 0 0 2 N delta0 = ((2 * N + 1 : ℕ) : ℂ) := by
    rw [coeff0_eq, hS_val, localMoment0, hsw2]
    simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
      Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), hlw, delta0]
    norm_num
  have hc1Z : coeff1 0 0 0 2 N Z_diff4 = 0 := by
    unfold coeff1
    rw [heff, hp0]
    have hinner : ∀ k : ℤ, ∑ j ∈ sectorWindow 2,
        (((k - j : ℤ) : ℂ) ^ 2) * (1 : ℂ) ^ k * localWeighted 0 0 Z_diff4 j = 0 := by
      intro k
      rw [hsw2]
      simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
        Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), hlw, Z_diff4, one_zpow, mul_one]
      norm_num
      ring
    rw [Finset.sum_eq_zero fun k _ => hinner k, mul_zero]
  have hc1O2 : coeff1 0 0 0 2 N O_diff2 = -((2 * N + 1 : ℕ) : ℂ) := by
    unfold coeff1
    rw [heff, hp0]
    have hinner : ∀ k : ℤ, ∑ j ∈ sectorWindow 2,
        (((k - j : ℤ) : ℂ) ^ 2) * (1 : ℂ) ^ k * localWeighted 0 0 O_diff2 j = 2 := by
      intro k
      rw [hsw2]
      simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
        Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), hlw, O_diff2, one_zpow, mul_one]
      norm_num
      ring
    simp only [hinner, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  have hc2Z : coeff2 0 0 0 2 N Z_diff4 = 3 * ((2 * N + 1 : ℕ) : ℂ) := by
    unfold coeff2
    rw [heff, hp0]
    have hinner : ∀ k : ℤ, ∑ j ∈ sectorWindow 2,
        (((k - j : ℤ) : ℂ) ^ 2 * (((k - j : ℤ) : ℂ) ^ 2 - 2)) * (1 : ℂ) ^ k *
          localWeighted 0 0 Z_diff4 j = 24 := by
      intro k
      rw [hsw2]
      simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
        Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
        Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
        Finset.sum_pair (by decide : (1 : ℤ) ≠ 2), hlw, Z_diff4, one_zpow, mul_one]
      norm_num
      ring
    simp only [hinner, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  have hc2Z_ne : coeff2 0 0 0 2 N Z_diff4 ≠ 0 := by
    rw [hc2Z]
    exact mul_ne_zero (by norm_num) h2N1
  refine ⟨hS_ne, hc0Z, hc1Z, hc2Z, eq12_second_order_den_ne_zero hc0Z hc1Z hc2Z_ne, ?_, ?_, ?_⟩
  · simpa [hc2Z_ne] using second_order_finite hc0Z hc1Z hc0Z hc1Z hc2Z_ne
  · have hlin := second_order_linear_blowup hc0O2 hc0Z hc1Z hc2Z_ne
    rw [hc1O2, hc2Z] at hlin
    have hdiv : (-((2 * N + 1 : ℕ) : ℂ)) / (3 * ((2 * N + 1 : ℕ) : ℂ)) = -1 / 3 := by
      field_simp [h2N1]
    rwa [hdiv] at hlin
  · have hquad := second_order_quadratic_blowup (O := delta0) hc0Z hc1Z hc2Z_ne
    rw [hc0d0, hc2Z] at hquad
    have hdiv : ((2 * N + 1 : ℕ) : ℂ) / (3 * ((2 * N + 1 : ℕ) : ℂ)) = 1 / 3 := by
      field_simp [h2N1]
    rwa [hdiv] at hquad

/-- Odd local weight `Z_odd = δ₁ - δ₋₁`. -/
def Z_odd (j : ℤ) : ℂ :=
  if j = 1 then 1 else if j = -1 then -1 else 0

lemma besselI_neg_aux (m : ℤ) (x : ℝ) : besselI (-m) x = besselI m x := by
  unfold besselI coeff kernel
  simp

/-- **Exact denominator zero contrast:** At `m = θ = α = 0` and `M = 1`, `eq12Sum` with `Z_odd`
vanishes identically for ALL `x : ℝ` and all `N : ℕ` (by `k ↦ -k` symmetry of `I_n(x)`),
so `eq12Sum delta0 / eq12Sum Z_odd = 0` is a Mathlib `a / 0 = 0` totalization artifact, in contrast
to the eventually nonzero denominators in `cancelling_double_zero_witness` and
`regular_double_zero_witness`. -/
theorem exact_zero_denominator_contrast (N : ℕ) (x : ℝ) :
    eq12Sum besselKernel 0 0 0 1 N x Z_odd = 0 ∧
    eq12Sum besselKernel 0 0 0 1 N x delta0 / eq12Sum besselKernel 0 0 0 1 N x Z_odd = 0 := by
  have hz : eq12Sum besselKernel 0 0 0 1 N x Z_odd = 0 := by
    rw [eq12Sum_bessel_eq]
    have hsw1 : sectorWindow 1 = ({-1, 0, 1} : Finset ℤ) := by decide
    have he0 : effAngle 0 0 0 = 0 := by simp [effAngle]
    have hlw : ∀ j, localWeighted 0 0 Z_odd j = Z_odd j := fun j => by
      simp [localWeighted, localPhase, extPhaseBase]
    have hinner : ∀ k : ℤ, ∑ j ∈ sectorWindow 1,
        phaseExp (effAngle 0 0 0) ^ k * localWeighted 0 0 Z_odd j * (besselI (k - j) x : ℂ) =
        (besselI (k - 1) x : ℂ) - (besselI (k + 1) x : ℂ) := by
      intro k
      rw [hsw1, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
        Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
      have hp0 : phaseExp 0 ^ k = 1 := by simp [phaseExp]
      rw [he0, hp0, hlw, hlw, hlw]
      have hz1 : Z_odd 1 = 1 := by simp [Z_odd]
      have hz0 : Z_odd 0 = 0 := by simp [Z_odd]
      have hzm1 : Z_odd (-1) = -1 := by simp [Z_odd]
      rw [hz1, hz0, hzm1, show k - (-1 : ℤ) = k + 1 by ring]
      ring
    rw [Finset.sum_congr rfl fun k _ => hinner k, Finset.sum_sub_distrib]
    have hbij : ∑ k ∈ sectorWindow N, (besselI (k - 1) x : ℂ) =
        ∑ k ∈ sectorWindow N, (besselI (k + 1) x : ℂ) := by
      refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [sectorWindow, Finset.mem_Icc] at hk ⊢
        omega
      · intro a _ b _ h; omega
      · intro b hb
        refine ⟨-b, ?_, neg_neg b⟩
        simp only [sectorWindow, Finset.mem_Icc] at hb ⊢
        omega
      · intro k _
        exact congrArg (Complex.ofReal : ℝ → ℂ) (by
          rw [← besselI_neg_aux (k - 1) x]
          exact congrArg (fun m => besselI m x) (by ring))
    rw [hbij, sub_self]
  exact ⟨hz, by rw [hz, div_zero]⟩

/-! ## Part 4: Infinite-support `ℓ¹` local data with finite first moments -/

/-- Finite first moment condition: `∑_j (1 + |j|) · ‖u j‖ < ∞`. -/
def HasMoment1 (u : ℤ → ℂ) : Prop :=
  Summable fun j : ℤ => (1 + (j.natAbs : ℝ)) * ‖u j‖

/-- Infinite-support zeroth moment after local phase weighting. -/
def infMoment0 (m : ℕ) (α : ℝ) (u : ℤ → ℂ) : ℂ :=
  ∑' j : ℤ, localWeighted m α u j

/-- Infinite-support first moment after local phase weighting. -/
def infMoment1 (m : ℕ) (α : ℝ) (u : ℤ → ℂ) : ℂ :=
  ∑' j : ℤ, (j : ℂ) * localWeighted m α u j

/-- Infinite-support corrected moment `M₀∞ + 2i tan(ψ/2) M₁∞`. -/
def infCorrected (m : ℕ) (α ψ : ℝ) (u : ℤ → ℂ) : ℂ :=
  infMoment0 m α u + correction ψ * infMoment1 m α u

lemma norm_localWeighted (m : ℕ) (α : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    ‖localWeighted m α u j‖ = ‖u j‖ := by
  unfold localWeighted localPhase extPhaseBase
  rw [norm_mul, norm_zpow, norm_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I,
    inv_one, one_zpow, one_mul]

lemma tendsto_localMoment0_of_hasMoment1 {m : ℕ} {α : ℝ} {u : ℤ → ℂ} (hu : HasMoment1 u) :
    Tendsto (fun N => localMoment0 m α N u) atTop (𝓝 (infMoment0 m α u)) := by
  have hs : Summable fun j : ℤ => localWeighted m α u j := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hu)
    rw [norm_localWeighted]
    nlinarith [norm_nonneg (u j), Nat.cast_nonneg (α := ℝ) j.natAbs]
  have hfin : Tendsto (fun N : ℕ => sectorWindow N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun N hN j hj => ?_⟩
    have hle : j.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hj).trans hN
    simp only [sectorWindow, Finset.mem_Icc]
    omega
  exact hs.hasSum.comp hfin

lemma tendsto_localMoment1_of_hasMoment1 {m : ℕ} {α : ℝ} {u : ℤ → ℂ} (hu : HasMoment1 u) :
    Tendsto (fun N => localMoment1 m α N u) atTop (𝓝 (infMoment1 m α u)) := by
  have hs : Summable fun j : ℤ => (j : ℂ) * localWeighted m α u j := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hu)
    rw [norm_mul, norm_localWeighted, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
      Int.cast_natCast]
    nlinarith [norm_nonneg (u j)]
  have hfin : Tendsto (fun N : ℕ => sectorWindow N) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup Int.natAbs, fun N hN j hj => ?_⟩
    have hle : j.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hj).trans hN
    simp only [sectorWindow, Finset.mem_Icc]
    omega
  exact hs.hasSum.comp hfin

/-- **Infinite-support extension of `T001-62` at odd roots:**
For any local data `(O, Z)` with finite first moments (`HasMoment1 O`, `HasMoment1 Z`),
nonzero `M₀∞(Z)`, and nonzero `D∞(ψ, Z)` at an odd root (`phaseWindowSum ψ N₀ = 0`),
the diagonal iterated limit `lim_{N→∞} lim_{x→∞} ratio(N, x)` exists **iff**
`M₁∞(O) · M₀∞(Z) = M₀∞(O) · M₁∞(Z)`. -/
theorem infinite_odd_root_iff {m N₀ : ℕ} {θ α : ℝ} {O Z : ℤ → ℂ}
    (hO : HasMoment1 O) (hZ : HasMoment1 Z)
    (hS : phaseWindowSum (effAngle θ α m) N₀ = 0)
    (hM0 : infMoment0 m α Z ≠ 0)
    (hD : infCorrected m α (effAngle θ α m) Z ≠ 0) :
    (∃ L, IteratedLimit (ratio besselKernel m θ α O Z) atTop atTop L) ↔
      infMoment1 m α O * infMoment0 m α Z = infMoment0 m α O * infMoment1 m α Z := by
  set ψ := effAngle θ α m
  have hM0O := tendsto_localMoment0_of_hasMoment1 (m := m) (α := α) hO
  have hM0Z := tendsto_localMoment0_of_hasMoment1 (m := m) (α := α) hZ
  have hM1O := tendsto_localMoment1_of_hasMoment1 (m := m) (α := α) hO
  have hM1Z := tendsto_localMoment1_of_hasMoment1 (m := m) (α := α) hZ
  have hDO : Tendsto (fun N => corrected m α ψ N O) atTop (𝓝 (infCorrected m α ψ O)) :=
    hM0O.add (hM1O.const_mul (correction ψ))
  have hDZ : Tendsto (fun N => corrected m α ψ N Z) atTop (𝓝 (infCorrected m α ψ Z)) :=
    hM0Z.add (hM1Z.const_mul (correction ψ))
  have ⟨hf0, hfn0⟩ := both_frequent hS
  have hreg_lim : Tendsto (fun N => localMoment0 m α N O / localMoment0 m α N Z) atTop
      (𝓝 (infMoment0 m α O / infMoment0 m α Z)) := hM0O.div hM0Z hM0
  have hcan_lim : Tendsto (fun N => corrected m α ψ N O / corrected m α ψ N Z) atTop
      (𝓝 (infCorrected m α ψ O / infCorrected m α ψ Z)) := hDO.div hDZ hD
  have hinner_reg : ∀ᶠ N in atTop, phaseWindowSum ψ N ≠ 0 →
      Tendsto (ratio besselKernel m θ α O Z N) atTop
        (𝓝 (localMoment0 m α N O / localMoment0 m α N Z)) := by
    filter_upwards [hM0Z.eventually_ne hM0] with N hZN hSN
    have hw : window 0 N (localWeighted m α Z) ≠ 0 := by
      simpa [window, phaseExp, localMoment0] using hZN
    unfold ratio
    simpa [window, phaseExp, localMoment0] using
      eq12_ratio_regular besselKernel m θ α N N O Z hSN hw
  have hinner_can : ∀ᶠ N in atTop, phaseWindowSum ψ N = 0 →
      Tendsto (ratio besselKernel m θ α O Z N) atTop
        (𝓝 (corrected m α ψ N O / corrected m α ψ N Z)) := by
    filter_upwards [hDZ.eventually_ne hD] with N hDN hSN
    exact eq12_ratio_at_phase_zero besselKernel m θ α N N O Z hSN hDN
  have hagree : infCorrected m α ψ O / infCorrected m α ψ Z =
      infMoment0 m α O / infMoment0 m α Z ↔
      infMoment1 m α O * infMoment0 m α Z = infMoment0 m α O * infMoment1 m α Z := by
    have ht : correction ψ ≠ 0 := by
      intro he
      exact one_sub_two_I_tan_ne_one hS (by change 1 - correction ψ = 1; rw [he, sub_zero])
    rw [div_eq_div_iff hD hM0, infCorrected, infCorrected, add_mul, mul_add, add_right_inj,
      mul_assoc, mul_left_comm (infMoment0 m α O), mul_right_inj' ht]
  rw [← hagree]
  constructor
  · rintro ⟨L, g, hfg, hgL⟩
    have hL1 : L = infMoment0 m α O / infMoment0 m α Z := by
      refine tendsto_nhds_unique_of_frequently_eq hgL hreg_lim ?_
      have hcomb := hfn0.and_eventually (hfg.and hinner_reg)
      exact hcomb.mono fun N ⟨hSN, hgn, hreg⟩ =>
        tendsto_nhds_unique hgn (hreg hSN)
    have hL2 : L = infCorrected m α ψ O / infCorrected m α ψ Z := by
      refine tendsto_nhds_unique_of_frequently_eq hgL hcan_lim ?_
      have hcomb := hf0.and_eventually (hfg.and hinner_can)
      exact hcomb.mono fun N ⟨hSN, hgn, hcan⟩ =>
        tendsto_nhds_unique hgn (hcan hSN)
    rw [← hL2, hL1]
  · intro heq
    refine ⟨infMoment0 m α O / infMoment0 m α Z,
      fun N => if phaseWindowSum ψ N = 0 then
        corrected m α ψ N O / corrected m α ψ N Z
      else
        localMoment0 m α N O / localMoment0 m α N Z, ?_, ?_⟩
    · filter_upwards [hinner_reg, hinner_can] with N hreg hcan
      by_cases hSN : phaseWindowSum ψ N = 0
      · simp [hSN, hcan hSN]
      · simp [hSN, hreg hSN]
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hreg_lim ε hε
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp (heq ▸ hcan_lim) ε hε
      refine ⟨max N1 N2, fun N hN => ?_⟩
      by_cases hSN : phaseWindowSum ψ N = 0
      · simp only [hSN, ↓reduceIte]
        exact hN2 N (le_of_max_le_right hN)
      · simp only [hSN, ↓reduceIte]
        exact hN1 N (le_of_max_le_left hN)

/-- Concrete `ℓ¹` observable without finite first moment: `O(j) = 1 / j²` for `j ≥ 1`, else `0`. -/
def invSqObs (j : ℤ) : ℂ :=
  if 1 ≤ j then ((1 / (j : ℝ) ^ 2 : ℝ) : ℂ) else 0

/-- **Breaking the `ℓ¹` criterion without finite first moment:**
At `m = 0, θ = 2π/3, α = 0`, `invSqObs` is absolutely summable (`ℓ¹(ℤ)`), `delta0` has
`M₀ = 1`, yet the diagonal iterated limit of `(invSqObs, delta0)` does not exist because
the cancelling-window inner limits diverge with the harmonic series `∑_{k=1}^N 1/k → +∞`. -/
theorem l1_without_first_moment_diverges :
    (Summable fun j : ℤ => ‖invSqObs j‖) ∧
    ¬ HasMoment1 invSqObs ∧
    ¬ ∃ L, IteratedLimit (ratio besselKernel 0 (2 * Real.pi / 3) 0 invSqObs delta0) atTop atTop L := by
  have hl1 : Summable fun j : ℤ => ‖invSqObs j‖ := by
    refine Summable.of_nat_of_neg ?_ ?_
    · have hp : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := by simp
      refine hp.congr fun n => ?_
      cases n with
      | zero => simp [invSqObs]
      | succ k =>
        have hpos : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
        simp only [invSqObs, hpos, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, Int.cast_natCast,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2)]
    · have hzero : (fun n : ℕ => ‖invSqObs (-(n : ℤ))‖) = fun _ => (0 : ℝ) := by
        funext n
        have hneg : ¬ (1 : ℤ) ≤ -(n : ℤ) := by omega
        simp [invSqObs, hneg]
      rw [hzero]
      exact summable_zero
  have hnotM1 : ¬ HasMoment1 invSqObs := by
    intro hm1
    have hnat : Summable fun n : ℕ => (1 + ((n : ℤ).natAbs : ℝ)) * ‖invSqObs (n : ℤ)‖ :=
      hm1.comp_injective Nat.cast_injective
    have hharm : Summable fun n : ℕ => (1 / (n : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hnat
      cases n with
      | zero => simp [invSqObs]
      | succ k =>
        have hpos : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
        have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        simp only [invSqObs, hpos, ↓reduceIte, Int.natAbs_natCast, Complex.norm_real,
          Real.norm_eq_abs, Int.cast_natCast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) ^ 2)]
        field_simp
        linarith
    exact Real.not_summable_one_div_natCast hharm
  have hnolim : ¬ ∃ L, IteratedLimit (ratio besselKernel 0 (2 * Real.pi / 3) 0 invSqObs delta0) atTop atTop L := by
    rintro ⟨L, g, hfg, hgL⟩
    have hS1 : phaseWindowSum (effAngle (2 * Real.pi / 3) 0 0) 1 = 0 :=
      cancelling_double_zero_witness.1
    have hf0 := (both_frequent hS1).1
    have hbound : ∃ C : ℝ, ∀ᶠ N in atTop, ‖g N‖ ≤ C := by
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hgL 1 one_pos
      refine ⟨‖L‖ + 1, eventually_atTop.mpr ⟨N0, fun N hN => ?_⟩⟩
      have hd := hN0 N hN
      rw [dist_eq_norm] at hd
      have := norm_sub_norm_le (g N) L
      linarith
    obtain ⟨C, hC⟩ := hbound
    have hharm_div : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ))) atTop atTop := by
      have hns : ¬ Summable fun k : ℕ => (1 / ((k + 1 : ℕ) : ℝ)) := by
        intro hs
        exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hs)
      exact not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => by positivity) |>.mp hns
    have hbig : ∀ᶠ N in atTop, C < 2 * Real.sqrt 3 * (∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ))) := by
      have hmul : Tendsto (fun N : ℕ => 2 * Real.sqrt 3 * (∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ))))
          atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * Real.sqrt 3) hharm_div
      exact hmul.eventually_gt_atTop C
    have hev := hf0.and_eventually (hfg.and (hC.and hbig))
    obtain ⟨N, hSN, hgn, hCN, hbigN⟩ := hev.exists
    have hD0 : corrected 0 0 (effAngle (2 * Real.pi / 3) 0 0) N delta0 = 1 := by
      have h0mem : (0 : ℤ) ∈ sectorWindow N := by simp [sectorWindow]
      have hm0 : localMoment0 0 0 N delta0 = 1 := by
        unfold localMoment0
        rw [Finset.sum_eq_single 0]
        · simp [localWeighted, localPhase, extPhaseBase, delta0]
        · intro j _ hj; simp [localWeighted, delta0, hj]
        · intro h; exact absurd h0mem h
      have hm1 : localMoment1 0 0 N delta0 = 0 := by
        unfold localMoment1
        rw [Finset.sum_eq_zero]
        intro j _
        by_cases hj : j = 0 <;> simp [localWeighted, delta0, hj]
      rw [corrected, hm0, hm1, mul_zero, add_zero]
    have hcan : Tendsto (ratio besselKernel 0 (2 * Real.pi / 3) 0 invSqObs delta0 N) atTop
        (𝓝 (corrected 0 0 (effAngle (2 * Real.pi / 3) 0 0) N invSqObs)) := by
      have hden_ne : localMoment0 0 0 N delta0 +
          2 * Complex.I * (Real.tan (effAngle (2 * Real.pi / 3) 0 0 / 2) : ℂ) *
            localMoment1 0 0 N delta0 ≠ 0 := by
        simpa [corrected, Moments.correction] using (by rw [hD0]; exact one_ne_zero :
          corrected 0 0 (effAngle (2 * Real.pi / 3) 0 0) N delta0 ≠ 0)
      have hraw := eq12_ratio_at_phase_zero besselKernel 0 (2 * Real.pi / 3) 0 N N invSqObs delta0 hSN hden_ne
      have hrew : (localMoment0 0 0 N invSqObs +
          2 * Complex.I * (Real.tan (effAngle (2 * Real.pi / 3) 0 0 / 2) : ℂ) *
            localMoment1 0 0 N invSqObs) /
          (localMoment0 0 0 N delta0 +
          2 * Complex.I * (Real.tan (effAngle (2 * Real.pi / 3) 0 0 / 2) : ℂ) *
            localMoment1 0 0 N delta0) =
          corrected 0 0 (effAngle (2 * Real.pi / 3) 0 0) N invSqObs := by
        change corrected 0 0 (effAngle (2 * Real.pi / 3) 0 0) N invSqObs /
          corrected 0 0 (effAngle (2 * Real.pi / 3) 0 0) N delta0 = _
        rw [hD0, div_one]
      rw [hrew] at hraw
      exact hraw
    have hg_eq : g N = corrected 0 0 (effAngle (2 * Real.pi / 3) 0 0) N invSqObs :=
      tendsto_nhds_unique hgn hcan
    have him : (g N).im = 2 * Real.sqrt 3 * (∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ))) := by
      rw [hg_eq, corrected, show effAngle (2 * Real.pi / 3) 0 0 = 2 * Real.pi / 3 by simp [effAngle],
        correction_two_pi_div_three]
      have hm0_im : (localMoment0 0 0 N invSqObs).im = 0 := by
        unfold localMoment0
        rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hlw_eq : localWeighted 0 0 invSqObs j = invSqObs j := by
          simp [localWeighted, localPhase, extPhaseBase]
        rw [hlw_eq]
        unfold invSqObs
        split_ifs
        · exact Complex.ofReal_im _
        · exact Complex.zero_im
      have hm1_val : localMoment1 0 0 N invSqObs =
          ((∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        unfold localMoment1
        have hsum_eq : ∑ j ∈ sectorWindow N, (j : ℂ) * localWeighted 0 0 invSqObs j =
            ∑ k ∈ Finset.range N, ((1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [← Finset.sum_subset (Finset.image_subset_iff.mpr (fun k hk => by
            simp only [Finset.mem_range] at hk
            simp only [sectorWindow, Finset.mem_Icc]
            omega : ∀ k ∈ Finset.range N, ((k + 1 : ℕ) : ℤ) ∈ sectorWindow N))]
          · rw [Finset.sum_image (fun a _ b _ h => by omega)]
            refine Finset.sum_congr rfl fun k _ => ?_
            have h1 : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
            have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp only [localWeighted, localPhase, extPhaseBase, invSqObs, h1, ↓reduceIte,
              pow_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, inv_one,
              one_zpow, one_mul, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_one,
              Complex.ofReal_pow, Complex.ofReal_natCast]
            field_simp [hne]
          · intro j hj hnot
            by_cases h1 : (1 : ℤ) ≤ j
            · exfalso
              apply hnot
              simp only [Finset.mem_image, Finset.mem_range]
              simp only [sectorWindow, Finset.mem_Icc] at hj
              exact ⟨(j - 1).toNat, by omega, by omega⟩
            · simp [localWeighted, invSqObs, h1]
        rw [hsum_eq, Complex.ofReal_sum]
      rw [Complex.add_im, hm0_im, zero_add, hm1_val,
        show (2 : ℂ) * Complex.I * (Real.sqrt 3 : ℂ) *
            ((∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
          Complex.I * ((2 * Real.sqrt 3 * ∑ k ∈ Finset.range N, (1 / ((k + 1 : ℕ) : ℝ)) : ℝ) : ℂ) by
            push_cast; ring, Complex.mul_im]
      simp only [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hle_norm : (g N).im ≤ ‖g N‖ := Complex.im_le_norm (g N)
    linarith
  exact ⟨hl1, hnotM1, hnolim⟩

/-! ## Part 5: Provenance -/

/-- The recorded passage covers the exterior sum in `Ai:2024cnp#EQ-12` and its
reduction to `#EQ-13`. The extension `eq12_order_two` expands the normalized exterior
sum at fixed cutoffs. -/
def t001_71_higher_order_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.BesselHigherOrder.eq12_order_two"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 622
    lineEnd := 638
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

/-- The odd-root criterion `infinite_odd_root_iff` extends the local phase model of
`Ai:2024cnp#EQ-13` and `Ai:2025quf#EQ-11` under the stated moment and nonvanishing hypotheses. -/
def t001_71_infinite_moment_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.BesselHigherOrder.infinite_odd_root_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 257
    lineEnd := 261
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

end

end LeanHEP.Topics.StrongCP.BesselHigherOrder
