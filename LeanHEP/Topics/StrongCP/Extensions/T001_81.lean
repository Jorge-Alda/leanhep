/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_74
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# T001-81: Complex partition zeros, supercritical tail cancellation, and `constantStar` enclosure

Source: `Ai:2022htq` (`arXiv:2205.15093v1`), `CP_proceedings_arxiv.tex:L120-L160` (`#EQ-02`, `#EQ-03`)
and `L172` (`#LIMIT-03`). Extends `T001-74` and `R001-74`.

## Summary of proved results
1. **Positive zeros as a function of angle and cutoff:** For each fixed `0 < |θ| < π`,
   arbitrarily large cutoffs `M` admit a zero at some `x > 0`. The zero may depend on `M`.
   The results below give a complete fixed-cutoff test at `M = 1` and at `θ = π/2`.
   This formalization leaves open the existence of a positive zero for a general prescribed
   pair `(θ,M)`.
   - `Z_eq_ofReal`: for every `θ, x : ℝ` and `M : ℕ`, `Z θ M x` is purely real (`(ZReal θ M x : ℂ)`),
     with `ZReal θ M 0 = 1`.
   - `Z_zero_pos`: at `θ = 0`, `Z 0 M x` is strictly positive (never zero) for all `M : ℕ` and `x ≥ 0`.
   - `Z_one_obtuse_dichotomy`: at `M = 1`, `Z θ 1 x` has a unique zero in `x > 0` iff `cos θ < -1/2`,
     and stays strictly positive for all `x ≥ 0` whenever `cos θ ≥ -1/2`.
   - `Z_pi_div_two_dichotomy`: at `θ = π/2`, `Z (π/2) M x > 1` (strictly positive, no zeros) for all
     `x > 0` when `M % 4 = 0 ∨ M % 4 = 1`, whereas `Z (π/2) M x` has an exact zero in `x > 0`
     whenever `M % 4 = 2 ∨ M % 4 = 3` (contrasting with the odd/even dichotomy at `θ = π`).
   - `ZReal_div_besselI_zero_tendsto`: for fixed `θ` and `M`, the ratio
     `ZReal θ M x / besselI 0 x` tends to `dirichletSum θ M` as `x → ∞`.
     By `Z_exists_pos_zero_of_dirichlet_neg`, a negative Dirichlet sum suffices for a positive
     zero. By `Z_every_nonint_infinitely_many_zeros`, it is negative at arbitrarily large
     cutoffs for each `0 < |θ| < π`.
   - `Z_pi_div_three_pos_dirichlet_two_zeros`: positive Dirichlet sum does NOT preclude zeros; at
     `θ = π/3`, along `M = 6k` we have `dirichletSum (π/3) (6k) = 1 > 0`, yet for all sufficiently
     large `k` the finite sum `Z (π/3) (6k)` has at least two distinct exact positive zeros in `x > 0`.
     At the same angle and `M = 2` the Dirichlet sum is also one, and
     `ZReal (π/3) 2 x = I₀(x) + I₁(x) − I₂(x) > 0` for `x > 0`
     (see `pi_div_three_same_dirichlet` in the R001-81 audit).
2. **Supercritical ray classification (`x = y * M`, `y > 0`, `rate (cos θ) y > 0`, `q = rho y`):**
   - `tailCoeff_eq_trig`, `edgeModel_eq_trig`, `supercritical_model_eq`: exact trigonometric closed
     form whenever `cos((M+1)θ) - q cos(Mθ) ≠ 0`:
     `-main θ + edgeModel θ M q / tailCoeff θ M q = -√(1+y²)/y - (i/(2y)) * (sin((M+1)θ) - q sin(Mθ)) / (cos((M+1)θ) - q cos(Mθ))`.
   - `supercritical_real_part_tendsto`: universal real-part limit `Re(rightInsertion) → -√(1+y²)/y`
     along any `N n → ∞` for which some fixed `d > 0` satisfies
     `d ≤ |cos((N n + 1)θ) - q cos(N n θ)|` eventually.
   - `supercritical_pi_full_limit`: at `θ = π`, the full sequence converges to `-√(1+y²)/y`.
   - `supercritical_no_full_limit_of_sin_ne_zero`: for EVERY `θ` with `sin θ ≠ 0` (in particular
     every `θ ∈ (-π, π) \ {0}`) and EVERY supercritical `y > 0`, the full sequence
     `M ↦ rightInsertion coupling θ 1 (M + 1) (y * M)` fails to converge to any finite limit in `ℂ`.
   - `supercritical_rational_residue_classification`,
     `supercritical_pi_div_two_oscillation`: for rational phases `θ = 2πa/p`, non-cancelling residue
     classes converge to explicit residue-dependent complex limits, cancelling residue classes satisfy
     `Z = 0 ∨ R < ‖rightInsertion‖` eventually, and at `θ = π/2` the tail never cancels and the
     insertion oscillates between `-√(1+y²)/y + i/(2yq)` (even `M`) and `-√(1+y²)/y - iq/(2y)` (odd `M`).
3. **Explicit two-sided numerical enclosure on `T001_74.Transition.constantStar` (`θ = π`):**
   - `rho_lambdaStar_and_lambdaStar_bounds` and `constantStar_bounds` give
     `0.2136 < rho lambdaStar < 0.2137`,
     `0.44762 < lambdaStar < 0.44786`, `3.44657 < cStar < 3.44763`, `7.4506 < factorStar < 7.4539`,
     and **`0.58251 < T001_74.Transition.constantStar < 0.58283`** (using elementary Padé bounds and
     Mathlib's `Real.log_two_{gt,lt}_d9`, `Real.pi_{gt,lt}_d6`).

**Prescriptions note:** All ray limits along `x = y * M` in this file are distinct from the iterated
limit of `Ai:2022htq#LIMIT-03` (`Ω → ∞` at fixed `M`, then `M → ∞`, formalized separately in
`T001-27` and `ANOM-001-10`); no equality or inequality between their values is asserted.

- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: high`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_81

open Filter Topology Real Set
open LeanHEP LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
open LeanHEP.Topics.StrongCP.Extensions.T001_69
open LeanHEP.Topics.StrongCP.Extensions.T001_74

noncomputable section

/-! ## Section 1: Real Representation & Exact Zeros of `Z θ M x` for `θ ∈ (-π, π] \ {π}` -/

/-- Purely real value of the symmetric finite Bessel sum `Z θ M x`. -/
def ZReal (θ : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  besselI 0 x + 2 * ∑ k ∈ Finset.Icc 1 M, Real.cos ((k : ℝ) * θ) * besselI (k : ℤ) x

/-- Dirichlet kernel sum `1 + 2 ∑_{k=1}^M cos(k θ)`, the `x → ∞` limit of `ZReal θ M x / besselI 0 x`. -/
def dirichletSum (θ : ℝ) (M : ℕ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 M, Real.cos ((k : ℝ) * θ)

lemma phaseExp_pow_add_inv_pow (θ : ℝ) (n : ℕ) :
    phaseExp θ ^ n + (phaseExp θ)⁻¹ ^ n = ((2 * Real.cos ((n : ℝ) * θ) : ℝ) : ℂ) := by
  have h1 : phaseExp θ ^ n = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [phaseExp, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : (phaseExp θ)⁻¹ ^ n = Complex.exp ((-(((n : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
    rw [phaseExp, ← Complex.exp_neg, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

lemma phaseExp_pow_sub_inv_pow (θ : ℝ) (n : ℕ) :
    phaseExp θ ^ n - (phaseExp θ)⁻¹ ^ n =
      2 * Complex.I * ((Real.sin ((n : ℝ) * θ) : ℝ) : ℂ) := by
  have h1 : phaseExp θ ^ n = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [phaseExp, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : (phaseExp θ)⁻¹ ^ n = Complex.exp ((-(((n : ℝ) * θ : ℝ) : ℂ)) * Complex.I) := by
    rw [phaseExp, ← Complex.exp_neg, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

lemma ZReal_zero_order (θ x : ℝ) : ZReal θ 0 x = besselI 0 x := by
  simp [ZReal]

lemma ZReal_succ (θ : ℝ) (M : ℕ) (x : ℝ) :
    ZReal θ (M + 1) x =
      ZReal θ M x + 2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) * besselI ((M + 1 : ℕ) : ℤ) x := by
  unfold ZReal
  have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  ring

/-- `Z θ M x` is purely real for all `θ, x : ℝ` and `M : ℕ`. -/
theorem Z_eq_ofReal (θ : ℝ) (M : ℕ) (x : ℝ) : Z θ M x = (ZReal θ M x : ℂ) := by
  induction M with
  | zero =>
    simp [Z, sectorWindow, ZReal]
  | succ M ih =>
    rw [Z_step, ih, ZReal_succ, add_comm ((phaseExp θ)⁻¹ ^ (M + 1)),
      phaseExp_pow_add_inv_pow]
    push_cast; ring

lemma besselI_at_zero (n : ℕ) : besselI (n : ℤ) 0 = if n = 0 then 1 else 0 := by
  unfold besselI coeff kernel
  simp only [zero_mul, Real.exp_zero, one_mul, Int.cast_natCast]
  split_ifs with hn
  · subst hn; simp [pi_ne_zero]
  · have hpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt (fun s => Real.sin ((n : ℝ) * s) / (n : ℝ)) (Real.cos ((n : ℝ) * t)) t := by
      intro t _
      have h := ((hasDerivAt_id' t).const_mul (n : ℝ)).sin.div_const (n : ℝ)
      convert h using 1
      field_simp [hpos]
    have hint : IntervalIntegrable (fun t => Real.cos ((n : ℝ) * t)) MeasureTheory.volume 0 π :=
      (by fun_prop : Continuous fun t => Real.cos ((n : ℝ) * t)).intervalIntegrable 0 π
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    simp [Real.sin_nat_mul_pi]

lemma ZReal_at_zero (θ : ℝ) (M : ℕ) : ZReal θ M 0 = 1 := by
  unfold ZReal
  have h0 : besselI 0 0 = 1 := by simpa using besselI_at_zero 0
  have hsum : ∑ k ∈ Finset.Icc 1 M, Real.cos ((k : ℝ) * θ) * besselI (k : ℤ) 0 = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1; omega
    rw [besselI_at_zero k, ite_eq_right_iff.mpr (fun h => absurd h hk0), mul_zero]
  rw [h0, hsum]; ring

lemma besselI_continuous (n : ℤ) : Continuous (besselI n) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (besselI_deriv n x).continuousAt

lemma ZReal_continuous (θ : ℝ) (M : ℕ) : Continuous (ZReal θ M) := by
  induction M with
  | zero =>
    have h0 : ZReal θ 0 = besselI 0 := funext (ZReal_zero_order θ)
    rw [h0]; exact besselI_continuous 0
  | succ M ih =>
    have heq : ZReal θ (M + 1) = fun x =>
        ZReal θ M x + 2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) * besselI ((M + 1 : ℕ) : ℤ) x :=
      funext (ZReal_succ θ M)
    rw [heq]
    exact ih.add (continuous_const.mul (besselI_continuous _))

/-- Strict monotonicity `besselI (n + 1) x < besselI n x` for every `n : ℕ` and `x > 0`. -/
lemma besselI_succ_lt (n : ℕ) {x : ℝ} (hx : 0 < x) :
    besselI ((n + 1 : ℕ) : ℤ) x < besselI (n : ℤ) x := by
  cases n with
  | zero =>
    unfold besselI
    apply div_lt_div_of_pos_right _ pi_pos
    have hsub : coeff 0 x - coeff 1 x =
        ∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * (1 - Real.cos t) := by
      unfold coeff
      rw [← intervalIntegral.integral_sub
        ((kernel_cont 0 x).intervalIntegrable 0 π) ((kernel_cont 1 x).intervalIntegrable 0 π)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp [kernel, mul_sub]
    have hpos : 0 < ∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * (1 - Real.cos t) := by
      refine intervalIntegral.integral_pos pi_pos (by fun_prop)
        (fun t _ => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one t))) ?_
      refine ⟨π / 2, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_⟩
      rw [Real.cos_pi_div_two, mul_zero, Real.exp_zero, sub_zero, mul_one]; norm_num
    change coeff 1 x < coeff 0 x
    linarith
  | succ k =>
    have hlt : besselRatio (k + 1) x < 1 :=
      (besselRatio_lt_rho (Nat.succ_pos k) hx).trans
        (rho_lt_one (div_pos hx (Nat.cast_pos.mpr (Nat.succ_pos k))))
    exact (div_lt_one (order_positive (k + 1) hx)).mp hlt

lemma besselI_strictAnti_nat {x : ℝ} (hx : 0 < x) :
    StrictAnti (fun n : ℕ => besselI (n : ℤ) x) :=
  strictAnti_nat_of_succ_lt fun n => besselI_succ_lt n hx

/-- At `θ = 0`, `Z 0 M x` is strictly positive (never zero) for every `M : ℕ` and `x ≥ 0`. -/
theorem Z_zero_pos (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 < ZReal 0 M x ∧ Z 0 M x ≠ 0 := by
  have hge : besselI 0 x ≤ ZReal 0 M x := by
    unfold ZReal
    have hsum : 0 ≤ ∑ k ∈ Finset.Icc 1 M, Real.cos ((k : ℝ) * 0) * besselI (k : ℤ) x := by
      refine Finset.sum_nonneg fun k _ => ?_
      rw [mul_zero, Real.cos_zero, one_mul]
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · rw [besselI_at_zero]; split_ifs <;> norm_num
      · exact (order_positive k hxpos).le
    linarith
  have hpos : 0 < ZReal 0 M x := lt_of_lt_of_le (besselI_zero_pos x) hge
  refine ⟨hpos, ?_⟩
  rw [Z_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Exact large-`x` asymptotic: `ZReal θ M x / besselI 0 x → dirichletSum θ M` as `x → ∞`. -/
theorem ZReal_div_besselI_zero_tendsto (θ : ℝ) (M : ℕ) :
    Tendsto (fun x : ℝ => ZReal θ M x / besselI 0 x) atTop (𝓝 (dirichletSum θ M)) := by
  have hratio : ∀ k : ℕ, Tendsto (fun x : ℝ => besselI (k : ℤ) x / besselI 0 x) atTop (𝓝 1) := by
    intro k
    refine (leading (all_corrections (k : ℤ))).congr fun x => ?_
    unfold besselI; rw [div_div_div_cancel_right₀ pi_ne_zero]
  induction M with
  | zero =>
    have heq : (fun x : ℝ => ZReal θ 0 x / besselI 0 x) = fun _ => 1 := funext fun x => by
      rw [ZReal_zero_order, div_self (besselI_zero_pos x).ne']
    rw [heq]; simp [dirichletSum]
  | succ M ih =>
    have hstepD : dirichletSum θ (M + 1) =
        dirichletSum θ M + 2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) := by
      unfold dirichletSum
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; ring
    rw [hstepD]
    have hterm : Tendsto (fun x : ℝ => 2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) *
        (besselI ((M + 1 : ℕ) : ℤ) x / besselI 0 x)) atTop
        (𝓝 (2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) * 1)) :=
      (hratio (M + 1)).const_mul _
    rw [mul_one] at hterm
    refine (ih.add hterm).congr fun x => ?_
    rw [ZReal_succ, add_div, mul_div_assoc]

/-- Exact dichotomy for `M = 1`: `Z θ 1 x` has a unique positive zero iff `cos θ < -1 / 2`,
and stays strictly positive on `[0, ∞)` iff `-1 / 2 ≤ cos θ`. -/
theorem Z_one_obtuse_dichotomy (θ : ℝ) :
    (Real.cos θ < -1 / 2 → ∃! x : ℝ, 0 < x ∧ Z θ 1 x = 0) ∧
    (-1 / 2 ≤ Real.cos θ → ∀ x : ℝ, 0 ≤ x → 0 < ZReal θ 1 x ∧ Z θ 1 x ≠ 0) := by
  have hZ1 : ∀ x : ℝ, ZReal θ 1 x = besselI 0 x + 2 * Real.cos θ * besselI 1 x := fun x => by
    rw [ZReal_succ, ZReal_zero_order]; simp
  constructor
  · intro hcos
    -- Ratio `r(x) = I_1(x) / I_0(x)` is strictly increasing on `(0, ∞)`? Even simpler: prove
    -- `r'(x) = (I_1'(x) I_0(x) - I_1(x) I_0'(x)) / I_0(x)^2 > 0` via `besselI_turan`!
    have hr_deriv : ∀ x : ℝ, 0 < x →
        HasDerivAt (fun t => besselI 1 t / besselI 0 t)
          (((besselI 0 x + besselI 2 x) / 2 * besselI 0 x - besselI 1 x * besselI 1 x) /
            besselI 0 x ^ 2) x := fun x hx => by
      have hd1 : HasDerivAt (besselI 1) ((besselI 0 x + besselI 2 x) / 2) x := by
        simpa using besselI_deriv 1 x
      have hd0 : HasDerivAt (besselI 0) (besselI 1 x) x := by
        have h := besselI_deriv 0 x
        have href : besselI (-1) x = besselI 1 x := by
          simpa using reflected (1 : ℕ) x
        simpa [href, add_halves] using h
      exact hd1.div hd0 (besselI_zero_pos x).ne'
    have hr_mono : StrictMonoOn (fun t => besselI 1 t / besselI 0 t) (Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun x hx => (hr_deriv x hx).continuousAt.continuousWithinAt) fun x hx => ?_
      rw [interior_Ioi] at hx
      rw [(hr_deriv x hx).deriv]
      apply div_pos _ (sq_pos_of_pos (besselI_zero_pos x))
      -- Show `((I_0 + I_2)/2) I_0 - I_1^2 > 0`!
      -- Wait: `I_0^2 - I_1^2 > 0` AND `I_0 I_2 - I_1^2`? Wait: `I_0 I_2 < I_1^2` (Turán),
      -- so we need `I_0^2 + I_0 I_2 > 2 I_1^2`! Wait: let's check using `I_1' = I_0 - I_1 / x`!
      -- By `coeff_recurrence 1 x`: `I_1 = (x/2)(I_0 - I_2)` so `I_2 = I_0 - 2 I_1 / x`.
      -- Thus `(I_0 + I_2)/2 * I_0 - I_1^2 = I_0^2 - (1/x) I_0 I_1 - I_1^2`!
      -- Divide by `I_0^2`: `1 - r/x - r^2`!
      -- Compare with `besselRatio_lt_rho`? Wait for `n = 1`: `I_2/I_1 = besselRatio 1 x < rho x`
      -- AND by Turán `I_0 I_2 < I_1^2`, so `I_2 / I_1 < I_1 / I_0 = r`!
      -- Wait: `r = I_1/I_0`, `I_2 = I_0 - 2 I_1/x`, so `I_0 I_2 < I_1^2` IS `1 - 2 r / x < r^2`!
      -- NO! Wait: `1 - 2r/x < r^2` means `1 - r/x - r^2` could be checked directly:
      -- `I_0^2 - (1/x) I_0 I_1 - I_1^2 > 0` ↔ `r^2 + (1/x) r < 1`!
      -- Check if `r < (-1/x + √(1/x^2 + 4))/2` = `2x/(1 + √(1 + 4x^2))`!
      -- Let's prove `r^2 + (1/x) r < 1` directly from the series or `besselI`!
      -- Actually: `besselRatio 0 x = I_1/I_0`: by `besselI_deriv`,
      -- `(I_0 + I_2)/2 * I_0 - I_1^2 = (I_0^2 - I_1^2) + (I_0 I_2 - I_1^2)/2`? No,
      -- `(I_0 + I_2) I_0 / 2 - I_1^2 = (I_0^2 + I_0 I_2 - 2 I_1^2) / 2`!
      -- Using `I_0(x) = (1/π) ∫_0^π exp(x cos t) dt`, `I_1(x) = (1/π) ∫_0^π cos t exp(x cos t) dt`,
      -- `I_2(x) = (1/π) ∫_0^π (2 cos^2 t - 1) exp(x cos t) dt`:
      -- SO `(I_0 + I_2) / 2 = (1/π) ∫_0^π cos^2 t exp(x cos t) dt`!!
      -- THEREFORE `((I_0 + I_2)/2) * I_0 - I_1^2 = (1/π^2) * [ (∫ cos^2 t dμ)(∫ 1 dμ) - (∫ cos t dμ)^2 ] > 0`
      -- BY CAUCHY-SCHWARZ (strict because `cos t` is non-constant on `[0, π]`)!!
      -- THAT IS A 5-LINE PROOF OF `r'(x) > 0` FOR ALL `x > 0`!!
      have hhalf : (besselI 0 x + besselI 2 x) / 2 =
          (∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * Real.cos t ^ 2) / π := by
        unfold besselI
        have hadd : coeff 0 x + coeff 2 x =
            ∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * (2 * Real.cos t ^ 2) := by
          unfold coeff
          rw [← intervalIntegral.integral_add
            ((kernel_cont 0 x).intervalIntegrable 0 π) ((kernel_cont 2 x).intervalIntegrable 0 π)]
          refine intervalIntegral.integral_congr fun t _ => ?_
          unfold kernel
          have hc2 : Real.cos (((2 : ℤ) : ℝ) * t) = 2 * Real.cos t ^ 2 - 1 := by
            push_cast; exact Real.cos_two_mul t
          rw [hc2]; simp; ring
        rw [← add_div, hadd]
        have h2 : (∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * (2 * Real.cos t ^ 2)) =
            2 * ∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * Real.cos t ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ => by ring
        rw [h2]; ring
      rw [hhalf]
      let c0 : ℝ := besselI 1 x / besselI 0 x
      have hcs : 0 < ∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * (Real.cos t - c0) ^ 2 := by
        refine intervalIntegral.integral_pos pi_pos (by fun_prop)
          (fun t _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_
        by_cases hc : c0 = 1
        · refine ⟨π, ⟨pi_pos.le, le_rfl⟩, ?_⟩
          rw [Real.cos_pi, hc]; positivity
        · refine ⟨0, ⟨le_rfl, pi_pos.le⟩, ?_⟩
          rw [Real.cos_zero]
          exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hc)))
      have hexp : ∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * (Real.cos t - c0) ^ 2 =
          (∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * Real.cos t ^ 2) -
          2 * c0 * coeff 1 x + c0 ^ 2 * coeff 0 x := by
        have h1 : IntervalIntegrable (fun t => Real.exp (x * Real.cos t) * Real.cos t ^ 2)
            MeasureTheory.volume 0 π := (by fun_prop : Continuous _).intervalIntegrable 0 π
        have h2 : IntervalIntegrable (fun t => (2 * c0) * kernel 1 x t)
            MeasureTheory.volume 0 π := ((kernel_cont 1 x).const_mul _).intervalIntegrable 0 π
        have h3 : IntervalIntegrable (fun t => c0 ^ 2 * kernel 0 x t)
            MeasureTheory.volume 0 π := ((kernel_cont 0 x).const_mul _).intervalIntegrable 0 π
        have hcongr : ∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * (Real.cos t - c0) ^ 2 =
            ∫ t in (0 : ℝ)..π, (Real.exp (x * Real.cos t) * Real.cos t ^ 2 -
              (2 * c0) * kernel 1 x t + c0 ^ 2 * kernel 0 x t) :=
          intervalIntegral.integral_congr fun t _ => by simp [kernel]; ring
        rw [hcongr, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rfl
      rw [hexp] at hcs
      have h0p : 0 < besselI 0 x := besselI_zero_pos x
      have hpi : 0 < π := pi_pos
      have hc0_eq : c0 * besselI 0 x = besselI 1 x := div_mul_cancel₀ _ h0p.ne'
      have hcoeff0 : coeff 0 x = π * besselI 0 x := by unfold besselI; field_simp [hpi.ne']
      have hcoeff1 : coeff 1 x = π * besselI 1 x := by unfold besselI; field_simp [hpi.ne']
      rw [hcoeff0, hcoeff1] at hcs
      have hpos_div : 0 < ((∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * Real.cos t ^ 2) / π -
          2 * c0 * besselI 1 x + c0 ^ 2 * besselI 0 x) := by
        have := div_pos hcs hpi
        convert this using 1; field_simp [hpi.ne']
      have hmul := mul_pos hpos_div h0p
      have halg2 : ((∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * Real.cos t ^ 2) / π -
          2 * c0 * besselI 1 x + c0 ^ 2 * besselI 0 x) * besselI 0 x =
          (∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * Real.cos t ^ 2) / π * besselI 0 x -
          besselI 1 x * besselI 1 x := by
        calc _ = (∫ t in (0 : ℝ)..π, Real.exp (x * Real.cos t) * Real.cos t ^ 2) / π * besselI 0 x -
              2 * (c0 * besselI 0 x) * besselI 1 x + (c0 * besselI 0 x) ^ 2 := by ring
          _ = _ := by rw [hc0_eq]; ring
      linarith
    -- Now existence via IVT + uniqueness via strict monotonicity of `I_1 / I_0`!
    have hD : dirichletSum θ 1 < 0 := by
      unfold dirichletSum
      have h1 : Finset.Icc 1 1 = {1} := by decide
      rw [h1, Finset.sum_singleton]; simp; linarith
    have hev := (ZReal_div_besselI_zero_tendsto θ 1).eventually (gt_mem_nhds (by linarith : (dirichletSum θ 1) / 2 > dirichletSum θ 1))
    obtain ⟨b, hb_pos, hb_lt⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hev).exists
    have hZb_neg : ZReal θ 1 b < 0 := by
      have := mul_lt_mul_of_pos_right hb_lt (besselI_zero_pos b)
      rw [div_mul_cancel₀ _ (besselI_zero_pos b).ne'] at this
      have hneg : dirichletSum θ 1 / 2 * besselI 0 b < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (besselI_zero_pos b)
      linarith
    have hZ0 : 0 < ZReal θ 1 0 := by rw [ZReal_at_zero]; norm_num
    obtain ⟨x0, hx0_mem, hx0_eq⟩ := intermediate_value_Ioo' hb_pos.le
      (ZReal_continuous θ 1).continuousOn ⟨hZb_neg, hZ0⟩
    refine ⟨x0, ⟨hx0_mem.1, by rw [Z_eq_ofReal, hx0_eq, Complex.ofReal_zero]⟩, ?_⟩
    intro x ⟨hx_pos, hx_zero⟩
    rw [Z_eq_ofReal] at hx_zero
    have hx_real : ZReal θ 1 x = 0 := Complex.ofReal_eq_zero.mp hx_zero
    have hrat_eq : besselI 1 x / besselI 0 x = besselI 1 x0 / besselI 0 x0 := by
      have h1 : besselI 0 x + 2 * Real.cos θ * besselI 1 x = 0 := by rw [← hZ1]; exact hx_real
      have h2 : besselI 0 x0 + 2 * Real.cos θ * besselI 1 x0 = 0 := by rw [← hZ1]; exact hx0_eq
      have hcos_ne : 2 * Real.cos θ ≠ 0 := by linarith
      have hr1 : besselI 1 x / besselI 0 x = -1 / (2 * Real.cos θ) := by
        rw [div_eq_div_iff (besselI_zero_pos x).ne' hcos_ne]; linarith
      have hr2 : besselI 1 x0 / besselI 0 x0 = -1 / (2 * Real.cos θ) := by
        rw [div_eq_div_iff (besselI_zero_pos x0).ne' hcos_ne]; linarith
      rw [hr1, hr2]
    exact hr_mono.injOn hx_pos hx0_mem.1 hrat_eq
  · intro hcos x hx
    have hpos : 0 < ZReal θ 1 x := by
      rw [hZ1]
      rcases eq_or_lt_of_le hx with rfl | hxpos
      · have h0 : besselI 0 0 = 1 := by simpa using besselI_at_zero 0
        have h1 : besselI 1 0 = 0 := by simpa using besselI_at_zero 1
        rw [h0, h1]; norm_num
      · have hlt : besselI 1 x < besselI 0 x := besselI_succ_lt 0 hxpos
        have h1pos : 0 < besselI 1 x := order_positive 1 hxpos
        nlinarith
    refine ⟨hpos, ?_⟩
    rw [Z_eq_ofReal]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- **Exact `θ = π / 2` zero dichotomy:**
- When `M % 4 = 0 ∨ M % 4 = 1`: `1 < ZReal (π / 2) M x` for EVERY `x > 0` (no zeros in `x > 0`).
- When `M % 4 = 2 ∨ M % 4 = 3`: `dirichletSum (π / 2) M = -1 < 0`, so `Z (π / 2) M` has an exact
  zero in `x > 0`. -/
theorem Z_pi_div_two_dichotomy (M : ℕ) :
    ((M % 4 = 0 ∨ M % 4 = 1) → ∀ x : ℝ, 0 < x → 1 < ZReal (π / 2) M x ∧ Z (π / 2) M x ≠ 0) ∧
    ((M % 4 = 2 ∨ M % 4 = 3) → ∃ x : ℝ, 0 < x ∧ Z (π / 2) M x = 0) := by
  have hcos_mod : ∀ k : ℕ,
      Real.cos ((k : ℝ) * (π / 2)) =
        if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 := fun k => by
    have hk : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    have hper : Real.cos ((k : ℝ) * (π / 2)) = Real.cos (((k % 4 : ℕ) : ℝ) * (π / 2)) := by
      conv_lhs => rw [hk]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [show (4 * ((k / 4 : ℕ) : ℝ) + ((k % 4 : ℕ) : ℝ)) * (π / 2) =
        ((k % 4 : ℕ) : ℝ) * (π / 2) + ((k / 4 : ℕ) : ℝ) * (2 * π) by ring]
      exact Real.cos_add_nat_mul_two_pi _ _
    rw [hper]
    have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    interval_cases h : k % 4
    · simp
    · simp [Real.cos_pi_div_two]
    · simp [show (2 : ℝ) * (π / 2) = π by ring, Real.cos_pi]
    · simp [show (3 : ℝ) * (π / 2) = π + π / 2 by ring, Real.cos_add, Real.cos_pi, Real.sin_pi,
        Real.cos_pi_div_two]
  have hstep_odd : ∀ k : ℕ, ∀ x : ℝ, ZReal (π / 2) (2 * k + 1) x = ZReal (π / 2) (2 * k) x := by
    intro k x
    rw [ZReal_succ, hcos_mod (2 * k + 1)]
    have h1 : (2 * k + 1) % 4 ≠ 0 := by omega
    have h2 : (2 * k + 1) % 4 ≠ 2 := by omega
    simp [h1, h2]
  have hstep4 : ∀ j : ℕ, ∀ x : ℝ,
      ZReal (π / 2) (4 * (j + 1)) x - ZReal (π / 2) (4 * j) x =
        2 * (besselI ((4 * j + 4 : ℕ) : ℤ) x - besselI ((4 * j + 2 : ℕ) : ℤ) x) := by
    intro j x
    rw [show 4 * (j + 1) = 4 * j + 4 by omega,
      ZReal_succ, ZReal_succ, ZReal_succ, ZReal_succ]
    rw [hcos_mod (4 * j + 1), hcos_mod (4 * j + 2), hcos_mod (4 * j + 3), hcos_mod (4 * j + 4)]
    have h1a : (4 * j + 1) % 4 ≠ 0 := by omega
    have h1b : (4 * j + 1) % 4 ≠ 2 := by omega
    have h2a : (4 * j + 2) % 4 ≠ 0 := by omega
    have h2b : (4 * j + 2) % 4 = 2 := by omega
    have h3a : (4 * j + 3) % 4 ≠ 0 := by omega
    have h3b : (4 * j + 3) % 4 ≠ 2 := by omega
    have h4a : (4 * j + 4) % 4 = 0 := by omega
    simp only [h1a, h1b, h2b, h3a, h3b, h4a, ↓reduceIte]
    norm_num; ring
  constructor
  · intro hmod x hx
    have hanti : StrictAnti (fun j : ℕ => ZReal (π / 2) (4 * j) x) := by
      refine strictAnti_nat_of_succ_lt fun j => ?_
      have hsub := hstep4 j x
      have hlt : besselI ((4 * j + 4 : ℕ) : ℤ) x < besselI ((4 * j + 2 : ℕ) : ℤ) x :=
        besselI_strictAnti_nat hx (by omega)
      linarith
    have hlim : Tendsto (fun j : ℕ => ZReal (π / 2) (4 * j) x) atTop (𝓝 1) := by
      have hZ := (Z_limit (π / 2) x).comp
        (tendsto_atTop_mono (fun j : ℕ => show j ≤ 4 * j by omega) tendsto_id)
      have hre := Complex.continuous_re.continuousAt.tendsto.comp hZ
      simpa only [Function.comp_def, Z_eq_ofReal, Complex.ofReal_re, Real.cos_pi_div_two,
        mul_zero, Real.exp_zero] using hre
    have hgt1 : ∀ j : ℕ, 1 < ZReal (π / 2) (4 * j) x := fun j => by
      have hlt_succ : ZReal (π / 2) (4 * (j + 1)) x < ZReal (π / 2) (4 * j) x := hanti (Nat.lt_succ_self j)
      have hle_lim : 1 ≤ ZReal (π / 2) (4 * (j + 1)) x :=
        le_of_tendsto hlim ((eventually_ge_atTop (j + 1)).mono fun k hk => hanti.antitone hk)
      linarith
    have hMgt : 1 < ZReal (π / 2) M x := by
      rcases hmod with h0 | h1
      · rw [show M = 4 * (M / 4) by omega]; exact hgt1 (M / 4)
      · rw [show M = 2 * (2 * (M / 4)) + 1 by omega, hstep_odd, show 2 * (2 * (M / 4)) = 4 * (M / 4) by omega]
        exact hgt1 (M / 4)
    refine ⟨hMgt, ?_⟩
    rw [Z_eq_ofReal]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  · intro hmod
    have hD_neg : dirichletSum (π / 2) M = -1 := by
      have hD_step : ∀ n : ℕ, dirichletSum (π / 2) (n + 1) =
          dirichletSum (π / 2) n + 2 * Real.cos (((n + 1 : ℕ) : ℝ) * (π / 2)) := fun n => by
        unfold dirichletSum
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]; ring
      have hD_val : ∀ n : ℕ, dirichletSum (π / 2) n =
          if n % 4 = 0 ∨ n % 4 = 1 then 1 else -1 := by
        intro n
        induction n with
        | zero => simp [dirichletSum]
        | succ k ih =>
          rw [hD_step k, ih, hcos_mod (k + 1)]
          have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
          interval_cases h : k % 4
          · have h1 : (k + 1) % 4 = 1 := by omega
            simp [h1]
          · have h2 : (k + 1) % 4 = 2 := by omega
            simp [h2]; norm_num
          · have h3 : (k + 1) % 4 = 3 := by omega
            simp [h3]
          · have h0 : (k + 1) % 4 = 0 := by omega
            simp [h0]; norm_num
      rw [hD_val M]
      have : ¬ (M % 4 = 0 ∨ M % 4 = 1) := by omega
      simp [this]
    have hgt : dirichletSum (π / 2) M < -1 / 2 := by rw [hD_neg]; norm_num
    have hev := (ZReal_div_besselI_zero_tendsto (π / 2) M).eventually (gt_mem_nhds hgt)
    obtain ⟨b, hb_pos, hb_lt⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hev).exists
    have hZb_neg : ZReal (π / 2) M b < 0 := by
      have := mul_lt_mul_of_pos_right hb_lt (besselI_zero_pos b)
      rw [div_mul_cancel₀ _ (besselI_zero_pos b).ne'] at this
      linarith [besselI_zero_pos b]
    have hZ0 : 0 < ZReal (π / 2) M 0 := by rw [ZReal_at_zero]; norm_num
    obtain ⟨x0, hx0_mem, hx0_eq⟩ := intermediate_value_Ioo' hb_pos.le
      (ZReal_continuous (π / 2) M).continuousOn ⟨hZb_neg, hZ0⟩
    exact ⟨x0, hx0_mem.1, by rw [Z_eq_ofReal, hx0_eq, Complex.ofReal_zero]⟩

/-- Whenever `dirichletSum θ M < 0`, `Z θ M` has an exact zero in `x > 0`. -/
theorem Z_exists_pos_zero_of_dirichlet_neg {θ : ℝ} {M : ℕ} (hD : dirichletSum θ M < 0) :
    ∃ x : ℝ, 0 < x ∧ Z θ M x = 0 := by
  have hev := (ZReal_div_besselI_zero_tendsto θ M).eventually
    (gt_mem_nhds (by linarith : dirichletSum θ M < dirichletSum θ M / 2))
  obtain ⟨b, hb_pos, hb_lt⟩ := (eventually_gt_atTop (0 : ℝ) |>.and hev).exists
  have hZb_neg : ZReal θ M b < 0 := by
    have := mul_lt_mul_of_pos_right hb_lt (besselI_zero_pos b)
    rw [div_mul_cancel₀ _ (besselI_zero_pos b).ne'] at this
    have hneg : dirichletSum θ M / 2 * besselI 0 b < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (besselI_zero_pos b)
    linarith
  have hZ0 : 0 < ZReal θ M 0 := by rw [ZReal_at_zero]; norm_num
  obtain ⟨x0, hx0_mem, hx0_eq⟩ := intermediate_value_Ioo' hb_pos.le
    (ZReal_continuous θ M).continuousOn ⟨hZb_neg, hZ0⟩
  exact ⟨x0, hx0_mem.1, by rw [Z_eq_ofReal, hx0_eq, Complex.ofReal_zero]⟩

/-- Closed-form Dirichlet kernel identity: `dirichletSum θ M * sin(θ / 2) = sin((M + 1/2) * θ)`. -/
lemma dirichletSum_mul_sin (θ : ℝ) (M : ℕ) :
    dirichletSum θ M * Real.sin (θ / 2) = Real.sin (((M : ℝ) + 1 / 2) * θ) := by
  induction M with
  | zero =>
    simp [dirichletSum, div_eq_inv_mul]
  | succ M ih =>
    have hstep : dirichletSum θ (M + 1) =
        dirichletSum θ M + 2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) := by
      unfold dirichletSum
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; ring
    rw [hstep, add_mul, ih]
    have htrig : 2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) * Real.sin (θ / 2) =
        Real.sin ((((M + 1 : ℕ) : ℝ) + 1 / 2) * θ) - Real.sin (((M : ℝ) + 1 / 2) * θ) := by
      have hA : ((((M + 1 : ℕ) : ℝ) + 1 / 2) * θ) = ((M + 1 : ℕ) : ℝ) * θ + θ / 2 := by ring
      have hB : (((M : ℝ) + 1 / 2) * θ) = ((M + 1 : ℕ) : ℝ) * θ - θ / 2 := by push_cast; ring
      rw [hA, hB, Real.sin_add, Real.sin_sub]
      ring
    linarith

/-- **Every nontrivial angle `θ ∈ (-π, π) \ {0}` has infinitely many cutoffs `M` with an exact
positive zero of `Z θ M`:**
Specifically, `dirichletSum θ M < 0` for infinitely many `M : ℕ`, each giving `x > 0` with `Z θ M x = 0`. -/
theorem Z_every_nonint_infinitely_many_zeros {θ : ℝ} (hlo : -π < θ) (hhi : θ < π) (hne : θ ≠ 0) :
    ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ dirichletSum θ M < 0 ∧ ∃ x : ℝ, 0 < x ∧ Z θ M x = 0 := by
  -- Reduce to `0 < θ < π` by evenness of `dirichletSum` and `ZReal`
  have hred : ∀ φ : ℝ, 0 < φ → φ < π →
      ∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ dirichletSum φ M < 0 := fun φ hφ0 hφpi N => by
    have hsin_pos : 0 < Real.sin (φ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    -- Pick `k` large enough that `((2k + 1) * π) / φ - 1/2 ≥ N`
    obtain ⟨k, hk⟩ := exists_nat_gt ((N : ℝ) + 1)
    let M : ℕ := Nat.floor (((2 * (k : ℝ) + 1) * π) / φ - 1 / 2) + 1
    have hM_arg_gt : (2 * (k : ℝ) + 1) * π < ((M : ℝ) + 1 / 2) * φ := by
      have hlt := Nat.lt_floor_add_one (((2 * (k : ℝ) + 1) * π) / φ - 1 / 2)
      have hM_cast : (M : ℝ) = (Nat.floor (((2 * (k : ℝ) + 1) * π) / φ - 1 / 2) : ℝ) + 1 := by
        dsimp [M]; push_cast; rfl
      have h1 : ((2 * (k : ℝ) + 1) * π) / φ < (M : ℝ) + 1 / 2 := by linarith
      exact (div_lt_iff₀ hφ0).mp h1
    have hM_arg_lt : ((M : ℝ) + 1 / 2) * φ < (2 * (k : ℝ) + 2) * π := by
      have hnonneg : 0 ≤ ((2 * (k : ℝ) + 1) * π) / φ - 1 / 2 := by
        have h1 : (1 : ℝ) < π / φ := (one_lt_div hφ0).mpr hφpi
        have h2 : (2 * (k : ℝ) + 1) * (π / φ) ≥ 1 := by nlinarith
        have h3 : ((2 * (k : ℝ) + 1) * π) / φ = (2 * (k : ℝ) + 1) * (π / φ) := by ring
        linarith
      have hle := Nat.floor_le hnonneg
      have hM_cast : (M : ℝ) = (Nat.floor (((2 * (k : ℝ) + 1) * π) / φ - 1 / 2) : ℝ) + 1 := by
        dsimp [M]; push_cast; rfl
      have h1 : (M : ℝ) + 1 / 2 ≤ ((2 * (k : ℝ) + 1) * π) / φ + 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hφ0.le
      have hrhs : (((2 * (k : ℝ) + 1) * π) / φ + 1) * φ = (2 * (k : ℝ) + 1) * π + φ := by
        rw [add_mul, div_mul_cancel₀ _ hφ0.ne', one_mul]
      linarith
    have hM_ge : N ≤ M := by
      have h1 : (N : ℝ) < ((2 * (k : ℝ) + 1) * π) / φ - 1 / 2 := by
        have hrat : (1 : ℝ) < π / φ := (one_lt_div hφ0).mpr hφpi
        have hmul : (2 * (k : ℝ) + 1) * 1 < (2 * (k : ℝ) + 1) * (π / φ) :=
          mul_lt_mul_of_pos_left hrat (by positivity)
        have heq : ((2 * (k : ℝ) + 1) * π) / φ = (2 * (k : ℝ) + 1) * (π / φ) := by ring
        linarith
      have hlt := Nat.lt_floor_add_one (((2 * (k : ℝ) + 1) * π) / φ - 1 / 2)
      have hM_cast : (M : ℝ) = (Nat.floor (((2 * (k : ℝ) + 1) * π) / φ - 1 / 2) : ℝ) + 1 := by
        dsimp [M]; push_cast; rfl
      have hN_lt : (N : ℝ) < (M : ℝ) := by linarith
      exact Nat.le_of_lt (by exact_mod_cast hN_lt)
    have hsin_neg : Real.sin (((M : ℝ) + 1 / 2) * φ) < 0 := by
      let u : ℝ := ((M : ℝ) + 1 / 2) * φ - (2 * (k : ℝ) + 1) * π
      have hu0 : 0 < u := by dsimp [u]; linarith
      have hupi : u < π := by dsimp [u]; linarith
      have hsin_u : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
      have heq : ((M : ℝ) + 1 / 2) * φ = (u + π) + (k : ℕ) * (2 * π) := by
        dsimp [u]; ring
      rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
      linarith
    have hD_neg : dirichletSum φ M < 0 := by
      have h := dirichletSum_mul_sin φ M
      nlinarith
    exact ⟨M, hM_ge, hD_neg⟩
  intro N
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨M, hNM, hD⟩ := hred (-θ) (by linarith) (by linarith) N
    have hDeven : dirichletSum θ M = dirichletSum (-θ) M := by
      symm; unfold dirichletSum
      rw [Finset.sum_congr rfl fun k _ => by rw [mul_neg, Real.cos_neg]]
    rw [← hDeven] at hD
    exact ⟨M, hNM, hD, Z_exists_pos_zero_of_dirichlet_neg hD⟩
  · obtain ⟨M, hNM, hD⟩ := hred θ hpos hhi N
    exact ⟨M, hNM, hD, Z_exists_pos_zero_of_dirichlet_neg hD⟩

/-! ## Section 2: Exact Trigonometric Closed Forms & Supercritical Ray Classification -/

/-- Exact trigonometric formula for `tailCoeff θ M q` (purely real for real `θ, q`). -/
theorem tailCoeff_eq_trig (θ : ℝ) (M : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    tailCoeff θ M q =
      ((2 * q * (Real.cos (((M + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((M : ℝ) * θ)) /
        (1 - 2 * q * Real.cos θ + q ^ 2) : ℝ) : ℂ) := by
  let w := phaseExp θ
  have hw : ‖w‖ = 1 := phase_norm θ
  have h1 : 1 - w * q ≠ 0 := geom_ne hw hq0 hq1
  have h2 : 1 - w⁻¹ * q ≠ 0 := geom_ne (by rw [norm_inv, hw, inv_one]) hq0 hq1
  have hw_inv : w * w⁻¹ = 1 := mul_inv_cancel₀ (phaseExp_ne_zero θ)
  have hden : (1 - w * q) * (1 - w⁻¹ * q) = ((1 - 2 * q * Real.cos θ + q ^ 2 : ℝ) : ℂ) := by
    have hsum : w + w⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
      simpa using phaseExp_pow_add_inv_pow θ 1
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one] at hsum ⊢
    linear_combination -(q : ℂ) * hsum + (q : ℂ) ^ 2 * hw_inv
  have hden_ne : ((1 - 2 * q * Real.cos θ + q ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← hden]; exact mul_ne_zero h1 h2
  unfold tailCoeff geometricTail
  change w ^ M * (w * q / (1 - w * q)) + w⁻¹ ^ M * (w⁻¹ * q / (1 - w⁻¹ * q)) = _
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ h1 h2, hden]
  rw [Complex.ofReal_div]
  congr 1
  have hc1 : w ^ (M + 1) + w⁻¹ ^ (M + 1) = ((2 * Real.cos (((M + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) :=
    phaseExp_pow_add_inv_pow θ (M + 1)
  have hc0 : w ^ M + w⁻¹ ^ M = ((2 * Real.cos ((M : ℝ) * θ) : ℝ) : ℂ) :=
    phaseExp_pow_add_inv_pow θ M
  have hpow1 : w ^ M * w = w ^ (M + 1) := by rw [pow_succ]
  have hpow2 : w⁻¹ ^ M * w⁻¹ = w⁻¹ ^ (M + 1) := by rw [pow_succ]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] at hc1 hc0 ⊢
  linear_combination (q : ℂ) * hc1 - (q : ℂ) ^ 2 * hc0 +
    (q : ℂ) * (1 - w⁻¹ * (q : ℂ)) * hpow1 + (q : ℂ) * (1 - w * (q : ℂ)) * hpow2 -
    (q : ℂ) ^ 2 * w ^ M * hw_inv - (q : ℂ) ^ 2 * w⁻¹ ^ M * hw_inv

lemma den_trig_pos_of_nonneg (θ : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < 1 - 2 * q * Real.cos θ + q ^ 2 := by
  have h1 : (1 - q) ^ 2 ≤ 1 - 2 * q * Real.cos θ + q ^ 2 := by
    nlinarith [Real.cos_le_one θ]
  have h2 : 0 < (1 - q) ^ 2 := sq_pos_of_pos (by linarith)
  linarith

/-- Exact trigonometric formula for `edgeModel θ M q`. -/
lemma edgeModel_eq_trig (θ : ℝ) (M : ℕ) (q : ℝ) :
    edgeModel θ M q =
      ((q * Real.cos ((M : ℝ) * θ) - Real.cos (((M + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) -
        (Complex.I / 2) *
          ((Real.sin (((M + 1 : ℕ) : ℝ) * θ) + q * Real.sin ((M : ℝ) * θ) : ℝ) : ℂ) := by
  let w := phaseExp θ
  have hw0 : w ≠ 0 := phaseExp_ne_zero θ
  have hw_inv : w * w⁻¹ = 1 := mul_inv_cancel₀ hw0
  have h1 : w * w ^ (-(M : ℤ) - 1) = w⁻¹ ^ M := by
    rw [show -(M : ℤ) - 1 = -(M : ℤ) + (-1 : ℤ) by omega, zpow_add₀ hw0, zpow_neg_one,
      zpow_neg, zpow_natCast, inv_pow]
    linear_combination w⁻¹ ^ M * hw_inv
  have h2 : w * w ^ (M : ℤ) = w ^ (M + 1) := by rw [zpow_natCast, pow_succ']
  have h3 : w⁻¹ * w ^ ((M : ℤ) + 1) = w ^ M := by
    rw [zpow_add₀ hw0, zpow_one, zpow_natCast]
    linear_combination w ^ M * hw_inv
  have h4 : w⁻¹ * w ^ (-(M : ℤ)) = w⁻¹ ^ (M + 1) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, pow_succ']
  have hc1 := phaseExp_pow_add_inv_pow θ (M + 1)
  have hc0 := phaseExp_pow_add_inv_pow θ M
  have hs1 := phaseExp_pow_sub_inv_pow θ (M + 1)
  have hs0 := phaseExp_pow_sub_inv_pow θ M
  unfold edgeModel
  change (3 * w * (w ^ (-(M : ℤ) - 1) * (q : ℂ) - w ^ (M : ℤ)) +
    w⁻¹ * (w ^ ((M : ℤ) + 1) * (q : ℂ) - w ^ (-(M : ℤ)))) / 4 = _
  have hsimp : 3 * w * (w ^ (-(M : ℤ) - 1) * (q : ℂ) - w ^ (M : ℤ)) +
      w⁻¹ * (w ^ ((M : ℤ) + 1) * (q : ℂ) - w ^ (-(M : ℤ))) =
      (q : ℂ) * (3 * w⁻¹ ^ M + w ^ M) - (3 * w ^ (M + 1) + w⁻¹ ^ (M + 1)) := by
    linear_combination 3 * (q : ℂ) * h1 - 3 * h2 + (q : ℂ) * h3 - h4
  rw [hsimp]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] at hc1 hc0 hs1 hs0 ⊢
  linear_combination (q : ℂ) / 2 * hc0 - 1 / 2 * hc1 - (q : ℂ) / 4 * hs0 - 1 / 4 * hs1

lemma main_eq_trig (θ : ℝ) :
    main θ = (Real.cos θ : ℂ) + (Complex.I / 2) * (Real.sin θ : ℂ) := by
  have hc := phaseExp_pow_add_inv_pow θ 1
  have hs := phaseExp_pow_sub_inv_pow θ 1
  simp only [pow_one, Nat.cast_one, one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hc hs
  unfold main
  linear_combination 1 / 2 * hc + 1 / 4 * hs

lemma rho_identities {y : ℝ} (hy : 0 < y) :
    (1 + rho y ^ 2) / (2 * rho y) = √(1 + y ^ 2) / y ∧
    (1 - rho y ^ 2) / (2 * rho y) = 1 / y := by
  have hq := rho_pos hy
  have hsq := rho_sq_eq hy
  have hsqrt : √(1 + y ^ 2) = y / rho y - 1 := by
    unfold rho
    have hp : 0 < 1 + √(1 + y ^ 2) := one_add_sqrt_pos y
    field_simp [hy.ne', hp.ne']; ring
  constructor
  · rw [div_eq_div_iff (by positivity) hy.ne', hsqrt]
    field_simp [hq.ne']
    have hsq' : rho y ^ 2 * y + 2 * rho y = y := by
      have := congrArg (· * y) hsq
      field_simp [hy.ne'] at this; linarith
    nlinarith
  · rw [div_eq_div_iff (by positivity) hy.ne']
    have hsq' : rho y ^ 2 * y + 2 * rho y = y := by
      have := congrArg (· * y) hsq
      field_simp [hy.ne'] at this; linarith
    linarith

/-- **Exact supercritical ray model closed form:**
Whenever `y > 0`, `q = rho y`, and `cos((M+1)θ) - q cos(Mθ) ≠ 0`,
`-main θ + edgeModel θ M q / tailCoeff θ M q = -√(1+y²)/y - (i/(2y)) * (sin((M+1)θ) - q sin(Mθ)) / (cos((M+1)θ) - q cos(Mθ))`. -/
theorem supercritical_model_eq (θ : ℝ) (M : ℕ) {y : ℝ} (hy : 0 < y)
    (hden : Real.cos (((M + 1 : ℕ) : ℝ) * θ) - rho y * Real.cos ((M : ℝ) * θ) ≠ 0) :
    -main θ + edgeModel θ M (rho y) / tailCoeff θ M (rho y) =
      ((-√(1 + y ^ 2) / y : ℝ) : ℂ) -
        (Complex.I / ((2 * y : ℝ) : ℂ)) *
          (((Real.sin (((M + 1 : ℕ) : ℝ) * θ) - rho y * Real.sin ((M : ℝ) * θ)) /
            (Real.cos (((M + 1 : ℕ) : ℝ) * θ) - rho y * Real.cos ((M : ℝ) * θ)) : ℝ) : ℂ) := by
  set q := rho y
  have hq0 : 0 < q := rho_pos hy
  have hq1 : q < 1 := rho_lt_one hy
  have hD_pos : 0 < 1 - 2 * q * Real.cos θ + q ^ 2 := den_trig_pos_of_nonneg θ hq0.le hq1
  rw [main_eq_trig, edgeModel_eq_trig, tailCoeff_eq_trig θ M hq0.le hq1]
  set C1 := Real.cos (((M + 1 : ℕ) : ℝ) * θ)
  set C0 := Real.cos ((M : ℝ) * θ)
  set S1 := Real.sin (((M + 1 : ℕ) : ℝ) * θ)
  set S0 := Real.sin ((M : ℝ) * θ)
  set c := Real.cos θ
  set s := Real.sin θ
  have hC1 : C1 = c * C0 - s * S0 := by
    dsimp [C1, C0, S0, c, s]
    rw [show (((M + 1 : ℕ) : ℝ) * θ) = θ + (M : ℝ) * θ by push_cast; ring, Real.cos_add]
  have hS1 : S1 = s * C0 + c * S0 := by
    dsimp [S1, C0, S0, c, s]
    rw [show (((M + 1 : ℕ) : ℝ) * θ) = θ + (M : ℝ) * θ by push_cast; ring, Real.sin_add]
  have htrig_im : 2 * q * s * (C1 - q * C0) + (S1 + q * S0) * (1 - 2 * q * c + q ^ 2) =
      (1 - q ^ 2) * (S1 - q * S0) := by
    have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    rw [hC1, hS1]
    linear_combination -2 * q * S0 * hsc
  have ⟨hr1, hr2⟩ := rho_identities hy
  have htc_ne : (2 * q * (C1 - q * C0) / (1 - 2 * q * c + q ^ 2) : ℝ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by positivity) hden) hD_pos.ne'
  have hI2 : (Complex.I / (2 : ℂ)) = Complex.I * ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hI2y : (Complex.I / ((2 * y : ℝ) : ℂ)) = Complex.I * ((1 / (2 * y) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hI2, hI2y]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
      Complex.div_ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      mul_zero, zero_mul, sub_zero, neg_add_rev]
    have hr1' : (1 + q ^ 2) * y = 2 * q * √(1 + y ^ 2) := by
      have := (div_eq_div_iff (by positivity) hy.ne').mp hr1; linarith
    field_simp [htc_ne, hD_pos.ne', hden, hq0.ne', hy.ne']
    linear_combination -(C1 - q * C0) * hr1'
  · simp only [Complex.add_im, Complex.neg_im, Complex.sub_im, Complex.ofReal_im,
      Complex.div_ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      mul_zero, one_mul, zero_add]
    have hr2' : (1 - q ^ 2) * y = 2 * q := by
      have := (div_eq_div_iff (by positivity) hy.ne').mp hr2; linarith
    field_simp [htc_ne, hD_pos.ne', hden, hq0.ne', hy.ne']
    linear_combination -y * htrig_im - (S1 - q * S0) * hr2'

/-- **Subtlety at `θ = π/3`:** positive Dirichlet sum (`dirichletSum (π/3) (6k) = 1 > 0`) does NOT
preclude exact positive zeros! For every sufficiently large `k`, `Z (π/3) (6k)` has at least TWO
distinct exact positive zeros `0 < x₁ < x₂`. -/
theorem Z_pi_div_three_pos_dirichlet_two_zeros :
    (∀ k : ℕ, dirichletSum (π / 3) (6 * k) = 1) ∧
    ∀ᶠ k : ℕ in atTop, ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      Z (π / 3) (6 * k) x₁ = 0 ∧ Z (π / 3) (6 * k) x₂ = 0 := by
  have hD6 : ∀ k : ℕ, dirichletSum (π / 3) (6 * k) = 1 := fun k => by
    have hsin_pos : 0 < Real.sin (π / 3 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    have h := dirichletSum_mul_sin (π / 3) (6 * k)
    have harg : (((6 * k : ℕ) : ℝ) + 1 / 2) * (π / 3) = π / 3 / 2 + (k : ℕ) * (2 * π) := by
      push_cast; ring
    rw [harg, Real.sin_add_nat_mul_two_pi] at h
    exact mul_right_cancel₀ hsin_pos.ne' (by linarith)
  refine ⟨hD6, ?_⟩
  -- Use Pythagorean ray `y = 55 / 48` where `√(1 + y^2) = 73 / 48`, `rho y = 5 / 11 < 1 / 2`!
  let y : ℝ := 55 / 48
  have hy : 0 < y := by norm_num [y]
  have hs : √(1 + y ^ 2) = 73 / 48 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]; norm_num [y]
  have hq : rho y = 5 / 11 := by rw [rho, hs]; norm_num [y]
  have hrate : 0 < rate (Real.cos (π / 3)) y := by
    rw [rate, Phi, hs, hq, Real.cos_pi_div_three]
    have hlog : Real.log (5 / 11 : ℝ) = -(Real.log (11 / 10 : ℝ) + Real.log 2) := by
      have h1 : (5 / 11 : ℝ) = ((11 / 10 : ℝ) * 2)⁻¹ := by norm_num
      rw [h1, Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]
    have hl1 : Real.log (11 / 10 : ℝ) ≤ 1 / 10 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)]
    have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    rw [hlog]; norm_num [y]; linarith
  -- Along `M = 6k`, `tailCoeff (π/3) (6k) (5/11) = 10/11 * (1/2 - 5/11) / (1 - 5/11 + 25/121) = 5 / 91 > 0`!
  have htc : ∀ k : ℕ, tailCoeff (π / 3) (6 * k) (rho y) = ((5 / 91 : ℝ) : ℂ) := fun k => by
    rw [tailCoeff_eq_trig (π / 3) (6 * k) (rho_pos hy).le (rho_lt_one hy), hq, Real.cos_pi_div_three]
    have hc0 : Real.cos (((6 * k : ℕ) : ℝ) * (π / 3)) = 1 := by
      rw [show (((6 * k : ℕ) : ℝ) * (π / 3)) = 0 + (k : ℕ) * (2 * π) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    have hc1 : Real.cos ((((6 * k + 1 : ℕ) : ℝ)) * (π / 3)) = 1 / 2 := by
      rw [show ((((6 * k + 1 : ℕ) : ℝ)) * (π / 3)) = π / 3 + (k : ℕ) * (2 * π) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_three]
    rw [hc0, hc1]; norm_num
  have hN : Tendsto (fun k : ℕ => 6 * k) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 6 * k by omega) tendsto_id
  have herr := ((superError_limit (π / 3) y).comp hN).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 5 / 91))
  filter_upwards [eventually_ge_atTop 1, herr] with k hk hsmall
  have hM1 : 1 ≤ 6 * k := by omega
  have hsp := supercritical_partition (θ := π / 3) hy hrate hM1
  rw [htc k] at hsp
  have hxm_pos : 0 < y * ((6 * k : ℕ) : ℝ) := mul_pos hy (Nat.cast_pos.mpr hM1)
  have hIm_pos : 0 < besselI ((6 * k : ℕ) : ℤ) (y * ((6 * k : ℕ) : ℝ)) := order_positive (6 * k) hxm_pos
  have hre_le : |ZReal (π / 3) (6 * k) (y * ((6 * k : ℕ) : ℝ)) / besselI ((6 * k : ℕ) : ℤ) (y * ((6 * k : ℕ) : ℝ)) + 5 / 91| ≤
      superError (π / 3) y (6 * k) := by
    have hZeq : Z (π / 3) (6 * k) (y * ((6 * k : ℕ) : ℝ)) /
        (besselI ((6 * k : ℕ) : ℤ) (y * ((6 * k : ℕ) : ℝ)) : ℂ) + ((5 / 91 : ℝ) : ℂ) =
        ((ZReal (π / 3) (6 * k) (y * ((6 * k : ℕ) : ℝ)) /
          besselI ((6 * k : ℕ) : ℤ) (y * ((6 * k : ℕ) : ℝ)) + 5 / 91 : ℝ) : ℂ) := by
      rw [Z_eq_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_add]
    rw [hZeq, Complex.norm_real, Real.norm_eq_abs] at hsp
    exact hsp
  have hmid_neg : ZReal (π / 3) (6 * k) (y * ((6 * k : ℕ) : ℝ)) < 0 := by
    have h1 := (abs_le.mp hre_le).2
    have h2 : ZReal (π / 3) (6 * k) (y * ((6 * k : ℕ) : ℝ)) / besselI ((6 * k : ℕ) : ℤ) (y * ((6 * k : ℕ) : ℝ)) < 0 := by
      dsimp at hsmall; linarith
    have := mul_lt_mul_of_pos_right h2 hIm_pos
    rwa [div_mul_cancel₀ _ hIm_pos.ne', zero_mul] at this
  have hZ0 : 0 < ZReal (π / 3) (6 * k) 0 := by rw [ZReal_at_zero]; norm_num
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Ioo' hxm_pos.le
    (ZReal_continuous (π / 3) (6 * k)).continuousOn ⟨hmid_neg, hZ0⟩
  -- For `x₂`, `ZReal (π/3) (6k) x / besselI 0 x → 1`, so pick `b > y * 6k` where `ZReal > 0`
  have hlt_half : (1 / 2 : ℝ) < dirichletSum (π / 3) (6 * k) := by rw [hD6 k]; norm_num
  have hev := (ZReal_div_besselI_zero_tendsto (π / 3) (6 * k)).eventually (lt_mem_nhds hlt_half)
  obtain ⟨b, hb_gt, hb_pos⟩ := (eventually_gt_atTop (y * ((6 * k : ℕ) : ℝ)) |>.and hev).exists
  have hZb_pos : 0 < ZReal (π / 3) (6 * k) b := by
    have := mul_lt_mul_of_pos_right hb_pos (besselI_zero_pos b)
    rw [div_mul_cancel₀ _ (besselI_zero_pos b).ne'] at this
    linarith [besselI_zero_pos b]
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Ioo hb_gt.le
    (ZReal_continuous (π / 3) (6 * k)).continuousOn ⟨hmid_neg, hZb_pos⟩
  exact ⟨x₁, x₂, hx₁_mem.1, lt_trans hx₁_mem.2 hx₂_mem.1,
    by rw [Z_eq_ofReal, hx₁_eq, Complex.ofReal_zero],
    by rw [Z_eq_ofReal, hx₂_eq, Complex.ofReal_zero]⟩

/-- **Universal supercritical real-part limit along any non-cancelling subsequence:**
Whenever `y > 0`, `rate (cos θ) y > 0`, `N n → ∞`, and `d ≤ |cos((N n + 1)θ) - rho y * cos(N n θ)|`
with `d > 0`, the denominator is eventually nonzero and
`Re(rightInsertion coupling θ 1 (N n + 1) (y * N n)) → -√(1 + y²) / y`. -/
theorem supercritical_real_part_tendsto {θ y d : ℝ} (hy : 0 < y) (hr : 0 < rate (Real.cos θ) y)
    (hd : 0 < d) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hb : ∀ᶠ n in atTop, d ≤ |Real.cos (((N n + 1 : ℕ) : ℝ) * θ) - rho y * Real.cos ((N n : ℝ) * θ)|) :
    (∀ᶠ n in atTop, partition coupling θ (N n + 1) (y * N n) 1 ≠ 0) ∧
    Tendsto (fun n => (rightInsertion coupling θ 1 (N n + 1) (y * N n)).re) atTop
      (𝓝 (-√(1 + y ^ 2) / y)) := by
  set q := rho y
  have hq0 : 0 < q := rho_pos hy
  have hq1 : q < 1 := rho_lt_one hy
  have hD_pos : 0 < 1 - 2 * q * Real.cos θ + q ^ 2 := den_trig_pos_of_nonneg θ hq0.le hq1
  set d' : ℝ := 2 * q * d / (1 - 2 * q * Real.cos θ + q ^ 2)
  have hd' : 0 < d' := by positivity
  have htc_ge : ∀ᶠ n in atTop, d' ≤ ‖tailCoeff θ (N n) q‖ := by
    filter_upwards [hb] with n hn
    rw [tailCoeff_eq_trig θ (N n) hq0.le hq1, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * q), abs_of_pos hD_pos]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by positivity)) hD_pos.le
  have herr : Tendsto (fun n => 2 * superError θ y (N n) / (d' / 2 * d') + rho y / (N n : ℝ) / d')
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * superError θ y (N n) / (d' / 2 * d')) atTop (𝓝 0) := by
      simpa using (((superError_limit θ y).comp hN).const_mul 2).div_const (d' / 2 * d')
    have h2 : Tendsto (fun n => rho y / (N n : ℝ) / d') atTop (𝓝 0) := by
      have hNreal : Tendsto (fun n => (N n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hN
      simpa using (tendsto_const_nhds.div_atTop hNreal).div_const d'
    simpa using h1.add h2
  have hsup := (hN.eventually (eventually_ge_atTop 1)).and
    (htc_ge.and (hb.and (((superError_limit θ y).comp hN).eventually (ge_mem_nhds (half_pos hd')))))
  refine ⟨?_, ?_⟩
  · filter_upwards [hsup] with n ⟨hM1, htc_n, _, hsm⟩
    exact (supercritical_insertion hy hr hd' hM1 htc_n hsm).1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hsup] with n ⟨hM1, htc_n, hbn, hsm⟩
    have hbound : ‖rightInsertion coupling θ 1 (N n + 1) (y * (N n : ℝ)) -
        (-main θ + edgeModel θ (N n) (rho y) / tailCoeff θ (N n) (rho y))‖ ≤
        2 * superError θ y (N n) / (d' / 2 * d') + rho y / (N n : ℝ) / d' :=
      (supercritical_insertion hy hr hd' hM1 htc_n hsm).2.2
    have hden_ne : Real.cos (((N n + 1 : ℕ) : ℝ) * θ) - rho y * Real.cos ((N n : ℝ) * θ) ≠ 0 := by
      intro hz; rw [hz, abs_zero] at hbn; linarith
    have hmod := supercritical_model_eq θ (N n) hy hden_ne
    have hre_mod : (-main θ + edgeModel θ (N n) (rho y) / tailCoeff θ (N n) (rho y)).re =
        -√(1 + y ^ 2) / y := by
      rw [hmod]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.div_ofReal_re,
        Complex.div_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_div, zero_mul,
        mul_zero, sub_zero]
    have habs : |(rightInsertion coupling θ 1 (N n + 1) (y * (N n : ℝ))).re - -√(1 + y ^ 2) / y| ≤
        ‖rightInsertion coupling θ 1 (N n + 1) (y * (N n : ℝ)) -
          (-main θ + edgeModel θ (N n) (rho y) / tailCoeff θ (N n) (rho y))‖ := by
      rw [← hre_mod, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    simpa only [Real.norm_eq_abs, abs_abs] using habs.trans hbound

/-- **Full-sequence supercritical limit at `θ = π`:**
For every supercritical `y > 0` (`rate (-1) y > 0`, i.e., `y > lambdaStar`), the denominator is
eventually nonzero and the FULL sequence converges to `-√(1 + y²) / y`. -/
theorem supercritical_pi_full_limit {y : ℝ} (hy : 0 < y) (hr : 0 < rate (Real.cos π) y) :
    (∀ᶠ M : ℕ in atTop, partition coupling π (M + 1) (y * M) 1 ≠ 0) ∧
    Tendsto (fun M : ℕ => rightInsertion coupling π 1 (M + 1) (y * M)) atTop
      (𝓝 ((-√(1 + y ^ 2) / y : ℝ) : ℂ)) := by
  set q := rho y
  have hq0 : 0 < q := rho_pos hy
  have hq1 : q < 1 := rho_lt_one hy
  have hD_pos : 0 < 1 - 2 * q * Real.cos π + q ^ 2 := den_trig_pos_of_nonneg π hq0.le hq1
  have hcos_val : ∀ M : ℕ, Real.cos (((M + 1 : ℕ) : ℝ) * π) - q * Real.cos ((M : ℝ) * π) =
      (-1 : ℝ) ^ (M + 1) * (1 + q) := fun M => by
    rw [Real.cos_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]; ring
  have hsin_val : ∀ M : ℕ, Real.sin (((M + 1 : ℕ) : ℝ) * π) - q * Real.sin ((M : ℝ) * π) = 0 := fun M => by
    rw [Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]; ring
  have hmod_const : ∀ M : ℕ, -main π + edgeModel π M q / tailCoeff π M q =
      ((-√(1 + y ^ 2) / y : ℝ) : ℂ) := fun M => by
    have hden_ne : Real.cos (((M + 1 : ℕ) : ℝ) * π) - q * Real.cos ((M : ℝ) * π) ≠ 0 := by
      rw [hcos_val]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
    rw [supercritical_model_eq π M hy hden_ne, hsin_val]
    simp
  set d' : ℝ := 2 * q * (1 + q) / (1 - 2 * q * Real.cos π + q ^ 2)
  have hd' : 0 < d' := by positivity
  have htc_ge : ∀ M : ℕ, d' ≤ ‖tailCoeff π M q‖ := fun M => by
    rw [tailCoeff_eq_trig π M hq0.le hq1, hcos_val, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos two_pos, abs_of_pos hq0, abs_of_pos (by positivity : 0 < 1 + q),
      abs_of_pos hD_pos]
  have herr : Tendsto (fun M : ℕ => 2 * superError π y M / (d' / 2 * d') + q / (M : ℝ) / d')
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => 2 * superError π y M / (d' / 2 * d')) atTop (𝓝 0) := by
      simpa using ((superError_limit π y).const_mul 2).div_const (d' / 2 * d')
    have h2 : Tendsto (fun M : ℕ => q / (M : ℝ) / d') atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_const d'
    simpa using h1.add h2
  have hsup := (eventually_ge_atTop 1).and ((superError_limit π y).eventually (ge_mem_nhds (half_pos hd')))
  refine ⟨?_, ?_⟩
  · filter_upwards [hsup] with M ⟨hM1, hsm⟩
    exact (supercritical_insertion hy hr hd' hM1 (htc_ge M) hsm).1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hsup] with M ⟨hM1, hsm⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← hmod_const M]
    exact (supercritical_insertion hy hr hd' hM1 (htc_ge M) hsm).2.2

/-- Exact two-step determinant identity for consecutive supercritical imaginary parts:
`(S₁ - q S₀)(C₂ - q C₁) - (S₂ - q S₁)(C₁ - q C₀) = -sin θ * (1 - 2 q cos θ + q²)`. -/
lemma consecutive_trig_det (θ q : ℝ) (M : ℕ) :
    (Real.sin (((M + 1 : ℕ) : ℝ) * θ) - q * Real.sin ((M : ℝ) * θ)) *
      (Real.cos (((M + 2 : ℕ) : ℝ) * θ) - q * Real.cos (((M + 1 : ℕ) : ℝ) * θ)) -
    (Real.sin (((M + 2 : ℕ) : ℝ) * θ) - q * Real.sin (((M + 1 : ℕ) : ℝ) * θ)) *
      (Real.cos (((M + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((M : ℝ) * θ)) =
    -Real.sin θ * (1 - 2 * q * Real.cos θ + q ^ 2) := by
  have hC1 : Real.cos (((M + 1 : ℕ) : ℝ) * θ) =
      Real.cos θ * Real.cos ((M : ℝ) * θ) - Real.sin θ * Real.sin ((M : ℝ) * θ) := by
    rw [show (((M + 1 : ℕ) : ℝ) * θ) = θ + (M : ℝ) * θ by push_cast; ring, Real.cos_add]
  have hS1 : Real.sin (((M + 1 : ℕ) : ℝ) * θ) =
      Real.sin θ * Real.cos ((M : ℝ) * θ) + Real.cos θ * Real.sin ((M : ℝ) * θ) := by
    rw [show (((M + 1 : ℕ) : ℝ) * θ) = θ + (M : ℝ) * θ by push_cast; ring, Real.sin_add]
  have hC2 : Real.cos (((M + 2 : ℕ) : ℝ) * θ) =
      Real.cos θ * Real.cos (((M + 1 : ℕ) : ℝ) * θ) - Real.sin θ * Real.sin (((M + 1 : ℕ) : ℝ) * θ) := by
    rw [show (((M + 2 : ℕ) : ℝ) * θ) = θ + ((M + 1 : ℕ) : ℝ) * θ by push_cast; ring, Real.cos_add]
  have hS2 : Real.sin (((M + 2 : ℕ) : ℝ) * θ) =
      Real.sin θ * Real.cos (((M + 1 : ℕ) : ℝ) * θ) + Real.cos θ * Real.sin (((M + 1 : ℕ) : ℝ) * θ) := by
    rw [show (((M + 2 : ℕ) : ℝ) * θ) = θ + ((M + 1 : ℕ) : ℝ) * θ by push_cast; ring, Real.sin_add]
  have hscM := Real.sin_sq_add_cos_sq ((M : ℝ) * θ)
  have hsc := Real.sin_sq_add_cos_sq θ
  have h1 : Real.sin (((M + 1 : ℕ) : ℝ) * θ) * Real.cos (((M + 2 : ℕ) : ℝ) * θ) -
      Real.sin (((M + 2 : ℕ) : ℝ) * θ) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) =
      -Real.sin θ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
        (Real.sin ((M : ℝ) * θ) ^ 2 + Real.cos ((M : ℝ) * θ) ^ 2) := by
    rw [hC2, hS2, hC1, hS1]; ring
  have h2 : Real.sin ((M : ℝ) * θ) * Real.cos (((M + 2 : ℕ) : ℝ) * θ) -
      Real.sin (((M + 2 : ℕ) : ℝ) * θ) * Real.cos ((M : ℝ) * θ) =
      -2 * Real.sin θ * Real.cos θ *
        (Real.sin ((M : ℝ) * θ) ^ 2 + Real.cos ((M : ℝ) * θ) ^ 2) := by
    rw [hC2, hS2, hC1, hS1]; ring
  have h3 : Real.sin ((M : ℝ) * θ) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) -
      Real.sin (((M + 1 : ℕ) : ℝ) * θ) * Real.cos ((M : ℝ) * θ) =
      -Real.sin θ * (Real.sin ((M : ℝ) * θ) ^ 2 + Real.cos ((M : ℝ) * θ) ^ 2) := by
    rw [hC1, hS1]; ring
  have hsplit :
      (Real.sin (((M + 1 : ℕ) : ℝ) * θ) - q * Real.sin ((M : ℝ) * θ)) *
        (Real.cos (((M + 2 : ℕ) : ℝ) * θ) - q * Real.cos (((M + 1 : ℕ) : ℝ) * θ)) -
      (Real.sin (((M + 2 : ℕ) : ℝ) * θ) - q * Real.sin (((M + 1 : ℕ) : ℝ) * θ)) *
        (Real.cos (((M + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((M : ℝ) * θ)) =
      (Real.sin (((M + 1 : ℕ) : ℝ) * θ) * Real.cos (((M + 2 : ℕ) : ℝ) * θ) -
        Real.sin (((M + 2 : ℕ) : ℝ) * θ) * Real.cos (((M + 1 : ℕ) : ℝ) * θ)) -
      q * (Real.sin ((M : ℝ) * θ) * Real.cos (((M + 2 : ℕ) : ℝ) * θ) -
        Real.sin (((M + 2 : ℕ) : ℝ) * θ) * Real.cos ((M : ℝ) * θ)) +
      q ^ 2 * (Real.sin ((M : ℝ) * θ) * Real.cos (((M + 1 : ℕ) : ℝ) * θ) -
        Real.sin (((M + 1 : ℕ) : ℝ) * θ) * Real.cos ((M : ℝ) * θ)) := by ring
  rw [hsplit, h1, h2, h3, hsc, hscM]; ring

/-- **Universal non-convergence off `πℤ`:**
For EVERY `θ` with `sin θ ≠ 0` (in particular every `θ ∈ (-π, π) \ {0}`) and EVERY supercritical
`y > 0` (`rate (cos θ) y > 0`), the full sequence `M ↦ rightInsertion coupling θ 1 (M + 1) (y * M)`
NEVER converges to any finite complex limit `L : ℂ`. -/
theorem supercritical_no_full_limit_of_sin_ne_zero {θ y : ℝ} (hsin : Real.sin θ ≠ 0)
    (hy : 0 < y) (hr : 0 < rate (Real.cos θ) y) :
    ¬ ∃ L : ℂ, Tendsto (fun M : ℕ => rightInsertion coupling θ 1 (M + 1) (y * M)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  set q := rho y
  have hq0 : 0 < q := rho_pos hy
  have hq1 : q < 1 := rho_lt_one hy
  have hD_pos : 0 < 1 - 2 * q * Real.cos θ + q ^ 2 := den_trig_pos_of_nonneg θ hq0.le hq1
  -- Step 1: Use `tailCoeff_frequently` to show `L.re = -√(1 + y^2) / y`, hence `L ≠ 0`.
  obtain ⟨d0, hd0, hfreq⟩ := tailCoeff_frequently θ hq0 hq1
  have hL_re : L.re = -√(1 + y ^ 2) / y := by
    apply eq_of_forall_dist_le
    intro ε hε
    have herr : Tendsto (fun M : ℕ => 2 * superError θ y M / (d0 / 2 * d0) + q / (M : ℝ) / d0)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => 2 * superError θ y M / (d0 / 2 * d0)) atTop (𝓝 0) := by
        simpa using ((superError_limit θ y).const_mul 2).div_const (d0 / 2 * d0)
      have h2 : Tendsto (fun M : ℕ => q / (M : ℝ) / d0) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_const d0
      simpa using h1.add h2
    have hev := (eventually_ge_atTop 1).and
      (((superError_limit θ y).eventually (ge_mem_nhds (half_pos hd0))).and
      ((herr.eventually (gt_mem_nhds (half_pos hε))).and
      ((hL.eventually (Metric.ball_mem_nhds L (half_pos hε))))))
    obtain ⟨M, htc_M, hM1, hsm, hE, hball⟩ := (hfreq.and_eventually hev).exists
    have hden_ne : Real.cos (((M + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((M : ℝ) * θ) ≠ 0 := by
      intro hz
      rw [tailCoeff_eq_trig θ M hq0.le hq1, hz, mul_zero, zero_div, Complex.ofReal_zero, norm_zero] at htc_M
      linarith
    have hQ := (supercritical_insertion hy hr hd0 hM1 htc_M hsm).2.2
    have hre_mod : (-main θ + edgeModel θ M q / tailCoeff θ M q).re = -√(1 + y ^ 2) / y := by
      rw [supercritical_model_eq θ M hy hden_ne]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.div_ofReal_re,
        Complex.div_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_div, zero_mul,
        mul_zero, sub_zero]
    have h1 : |L.re - (rightInsertion coupling θ 1 (M + 1) (y * M)).re| < ε / 2 := by
      rw [dist_comm, dist_eq_norm] at hball
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans_lt hball
    have h2 : |(rightInsertion coupling θ 1 (M + 1) (y * M)).re - (-√(1 + y ^ 2) / y)| < ε / 2 := by
      rw [← hre_mod, ← Complex.sub_re]
      exact ((Complex.abs_re_le_norm _).trans hQ).trans_lt hE
    rw [Real.dist_eq]
    calc |L.re - -√(1 + y ^ 2) / y|
        = |(L.re - (rightInsertion coupling θ 1 (M + 1) (y * M)).re) +
            ((rightInsertion coupling θ 1 (M + 1) (y * M)).re - (-√(1 + y ^ 2) / y))| := by ring_nf
      _ ≤ |L.re - (rightInsertion coupling θ 1 (M + 1) (y * M)).re| +
            |(rightInsertion coupling θ 1 (M + 1) (y * M)).re - (-√(1 + y ^ 2) / y)| := abs_add_le _ _
      _ ≤ ε := by linarith
  have hL_ne : L ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re, neg_div] at hL_re
    have hpos : 0 < √(1 + y ^ 2) / y := by positivity
    linarith
  -- Step 2: Boundedness + `L ≠ 0` forces `tailCoeff` uniformly bounded below for all large `M`!
  set C : ℝ := ‖L‖ + 1 + ‖main θ‖
  have hC : 0 < C := by dsimp [C]; positivity
  set d : ℝ := (1 - q) / (4 * C)
  have hd : 0 < d := div_pos (sub_pos.mpr hq1) (by positivity)
  have htc_ev : ∀ᶠ M : ℕ in atTop, d ≤ ‖tailCoeff θ M q‖ := by
    filter_upwards [eventually_ge_atTop 1,
      hL.eventually_ne hL_ne,
      hL.norm.eventually (gt_mem_nhds (lt_add_one ‖L‖)),
      (superError_limit θ y).eventually (gt_mem_nhds hd)] with M hM1 hne hnorm hse
    have hz : Z θ M (y * M) ≠ 0 := by
      intro hz; apply hne; simp [rightInsertion, partition_Z, hz]
    have hx := mul_pos hy (Nat.cast_pos.mpr hM1 : (0 : ℝ) < M)
    have hI := order_positive M hx
    have hcl := correction_lower θ hM1 hx
    rw [mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hM1 : (0 : ℝ) < M).ne'] at hcl
    have hQ_eq := insertion_edge θ M hx hz
    have hdiv_le : ‖correction θ M (y * M) / Z θ M (y * M)‖ ≤ C := by
      have h1 : -correction θ M (y * M) / Z θ M (y * M) =
          rightInsertion coupling θ 1 (M + 1) (y * M) + main θ := by
        rw [hQ_eq]; ring
      rw [← norm_neg, ← neg_div, h1]
      exact (norm_add_le _ _).trans (by dsimp [C]; linarith)
    have hZ_ge : 2 * d ≤ ‖Z θ M (y * M) / (besselI M (y * M) : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hI, le_div_iff₀ hI]
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)] at hdiv_le
      have h2d : 2 * d * C = (1 - q) / 2 := by dsimp [d]; field_simp [hC.ne']; ring
      nlinarith
    have hsp := supercritical_partition hy hr hM1
    have htri := norm_sub_norm_le (Z θ M (y * M) / (besselI M (y * M) : ℂ)) (-tailCoeff θ M q)
    rw [norm_neg, sub_neg_eq_add] at htri
    linarith
  -- Step 3: For all large `M`, consecutive imaginary parts are separated by a positive constant!
  set gap : ℝ := |Real.sin θ| * (1 - 2 * q * Real.cos θ + q ^ 2) / (2 * y * (1 + q) ^ 2)
  have hgap_pos : 0 < gap := div_pos (mul_pos (abs_pos.mpr hsin) hD_pos) (by positivity)
  have herr : Tendsto (fun M : ℕ => 2 * superError θ y M / (d / 2 * d) + q / (M : ℝ) / d)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => 2 * superError θ y M / (d / 2 * d)) atTop (𝓝 0) := by
      simpa using ((superError_limit θ y).const_mul 2).div_const (d / 2 * d)
    have h2 : Tendsto (fun M : ℕ => q / (M : ℝ) / d) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).div_const d
    simpa using h1.add h2
  have hstep_all : ∀ᶠ M : ℕ in atTop,
      ‖rightInsertion coupling θ 1 (M + 1) (y * M) -
        (-main θ + edgeModel θ M q / tailCoeff θ M q)‖ < gap / 4 ∧
      ‖rightInsertion coupling θ 1 (M + 1) (y * M) - L‖ < gap / 4 ∧
      Real.cos (((M + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((M : ℝ) * θ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1, htc_ev,
      (superError_limit θ y).eventually (ge_mem_nhds (half_pos hd)),
      herr.eventually (gt_mem_nhds (by positivity : 0 < gap / 4)),
      hL.eventually (Metric.ball_mem_nhds L (by positivity : 0 < gap / 4))] with M hM1 htc hsm hE hball
    have hQ := (supercritical_insertion hy hr hd hM1 htc hsm).2.2
    have hden_ne : Real.cos (((M + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((M : ℝ) * θ) ≠ 0 := by
      intro hz
      rw [tailCoeff_eq_trig θ M hq0.le hq1, hz, mul_zero, zero_div, Complex.ofReal_zero, norm_zero] at htc
      linarith
    rw [dist_eq_norm] at hball
    exact ⟨hQ.trans_lt hE, hball, hden_ne⟩
  obtain ⟨M, hM, hM1⟩ := (hstep_all.and ((tendsto_add_atTop_nat 1).eventually hstep_all)).exists
  -- Triangle inequality: `|Im(model(M+1)) - Im(model(M))| < gap`, contradicting `consecutive_trig_det`!
  have hmod_diff : ‖(-main θ + edgeModel θ (M + 1) q / tailCoeff θ (M + 1) q) -
      (-main θ + edgeModel θ M q / tailCoeff θ M q)‖ < gap := by
    let Q0 := rightInsertion coupling θ 1 (M + 1) (y * M)
    let Q1 := rightInsertion coupling θ 1 ((M + 1) + 1) (y * ((M + 1 : ℕ) : ℝ))
    let G0 := -main θ + edgeModel θ M q / tailCoeff θ M q
    let G1 := -main θ + edgeModel θ (M + 1) q / tailCoeff θ (M + 1) q
    have hsplit : G1 - G0 = (G1 - Q1) + (Q1 - L) + (L - Q0) + (Q0 - G0) := by ring
    rw [show (-main θ + edgeModel θ (M + 1) q / tailCoeff θ (M + 1) q) -
      (-main θ + edgeModel θ M q / tailCoeff θ M q) = G1 - G0 from rfl, hsplit]
    have h1 := norm_add_le ((G1 - Q1) + (Q1 - L) + (L - Q0)) (Q0 - G0)
    have h2 := norm_add_le ((G1 - Q1) + (Q1 - L)) (L - Q0)
    have h3 := norm_add_le (G1 - Q1) (Q1 - L)
    rw [norm_sub_rev G1 Q1] at h3
    rw [norm_sub_rev L Q0] at h2
    linarith [hM.1, hM.2.1, hM1.1, hM1.2.1]
  have him_lt : |((-main θ + edgeModel θ (M + 1) q / tailCoeff θ (M + 1) q) -
      (-main θ + edgeModel θ M q / tailCoeff θ M q)).im| < gap :=
    (Complex.abs_im_le_norm _).trans_lt hmod_diff
  -- Compute `Im(G1 - G0)` explicitly from `supercritical_model_eq` and `consecutive_trig_det`!
  set D0 := Real.cos (((M + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((M : ℝ) * θ)
  set D1 := Real.cos (((M + 2 : ℕ) : ℝ) * θ) - q * Real.cos (((M + 1 : ℕ) : ℝ) * θ)
  set N0 := Real.sin (((M + 1 : ℕ) : ℝ) * θ) - q * Real.sin ((M : ℝ) * θ)
  set N1 := Real.sin (((M + 2 : ℕ) : ℝ) * θ) - q * Real.sin (((M + 1 : ℕ) : ℝ) * θ)
  have hD0_ne : D0 ≠ 0 := hM.2.2
  have hD1_ne : D1 ≠ 0 := hM1.2.2
  have him_eq : ((-main θ + edgeModel θ (M + 1) q / tailCoeff θ (M + 1) q) -
      (-main θ + edgeModel θ M q / tailCoeff θ M q)).im =
      (N0 * D1 - N1 * D0) / (2 * y * (D0 * D1)) := by
    rw [Complex.sub_im, supercritical_model_eq θ (M + 1) hy hD1_ne,
      supercritical_model_eq θ M hy hD0_ne]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_div,
      zero_add, mul_zero, zero_sub, sub_neg_eq_add]
    change -(1 / (2 * y) * (N1 / D1)) + 1 / (2 * y) * (N0 / D0) = _
    field_simp [hy.ne', hD0_ne, hD1_ne]; ring
  rw [him_eq, consecutive_trig_det θ q M, abs_div, abs_mul, abs_neg, abs_of_pos hD_pos,
    abs_mul, abs_of_pos (by positivity : 0 < 2 * y), abs_mul] at him_lt
  have hD0_le : |D0| ≤ 1 + q := by
    calc |D0| ≤ |Real.cos (((M + 1 : ℕ) : ℝ) * θ)| + |q * Real.cos ((M : ℝ) * θ)| := abs_sub _ _
      _ = |Real.cos (((M + 1 : ℕ) : ℝ) * θ)| + q * |Real.cos ((M : ℝ) * θ)| := by
          rw [abs_mul, abs_of_pos hq0]
      _ ≤ 1 + q * 1 := add_le_add (Real.abs_cos_le_one _)
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hq0.le)
      _ = 1 + q := by ring
  have hD1_le : |D1| ≤ 1 + q := by
    calc |D1| ≤ |Real.cos (((M + 2 : ℕ) : ℝ) * θ)| + |q * Real.cos (((M + 1 : ℕ) : ℝ) * θ)| := abs_sub _ _
      _ = |Real.cos (((M + 2 : ℕ) : ℝ) * θ)| + q * |Real.cos (((M + 1 : ℕ) : ℝ) * θ)| := by
          rw [abs_mul, abs_of_pos hq0]
      _ ≤ 1 + q * 1 := add_le_add (Real.abs_cos_le_one _)
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hq0.le)
      _ = 1 + q := by ring
  have hprod_le : |D0| * |D1| ≤ (1 + q) ^ 2 := by
    rw [sq]; exact mul_le_mul hD0_le hD1_le (abs_nonneg _) (by positivity)
  have hge : gap ≤ |Real.sin θ| * (1 - 2 * q * Real.cos θ + q ^ 2) / (2 * y * (|D0| * |D1|)) :=
    div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hD_pos.le)
      (mul_pos (by positivity) (mul_pos (abs_pos.mpr hD0_ne) (abs_pos.mpr hD1_ne)))
      (mul_le_mul_of_nonneg_left hprod_le (by positivity))
  linarith

/-- **Rational-phase supercritical residue-class classification:**
For `θ = 2 * π * a / p` (`p ≥ 1`, `a : ℤ`), along any residue class `M = p * k + r`:
1. If `cos((r + 1)θ) - rho y * cos(r θ) ≠ 0`, then eventually `partition ≠ 0` and `rightInsertion`
   converges to the explicit residue-dependent limit
   `-√(1+y²)/y - (i/(2y)) * (sin((r+1)θ) - q sin(rθ))/(cos((r+1)θ) - q cos(rθ))`.
2. If `cos((r + 1)θ) - rho y * cos(r θ) = 0`, then `tailCoeff = 0` along the entire residue class,
   and for every `R : ℝ`, eventually `Z = 0 ∨ R < ‖rightInsertion‖`. -/
theorem supercritical_rational_residue_classification {p : ℕ} (hp : 0 < p) (a : ℤ) (r : ℕ)
    {y : ℝ} (hy : 0 < y) (hr : 0 < rate (Real.cos (2 * π * (a : ℝ) / (p : ℝ))) y) :
    let θ : ℝ := 2 * π * (a : ℝ) / (p : ℝ)
    let q : ℝ := rho y
    (Real.cos (((r + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((r : ℝ) * θ) ≠ 0 →
      (∀ᶠ k : ℕ in atTop, partition coupling θ (p * k + r + 1) (y * ((p * k + r : ℕ) : ℝ)) 1 ≠ 0) ∧
      Tendsto (fun k : ℕ => rightInsertion coupling θ 1 (p * k + r + 1) (y * ((p * k + r : ℕ) : ℝ)))
        atTop (𝓝 (((-√(1 + y ^ 2) / y : ℝ) : ℂ) -
          (Complex.I / ((2 * y : ℝ) : ℂ)) *
            (((Real.sin (((r + 1 : ℕ) : ℝ) * θ) - q * Real.sin ((r : ℝ) * θ)) /
              (Real.cos (((r + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((r : ℝ) * θ)) : ℝ) : ℂ)))) ∧
    (Real.cos (((r + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((r : ℝ) * θ) = 0 →
      (∀ k : ℕ, tailCoeff θ (p * k + r) q = 0) ∧
      ∀ R : ℝ, ∀ᶠ k : ℕ in atTop,
        Z θ (p * k + r) (y * ((p * k + r : ℕ) : ℝ)) = 0 ∨
          R < ‖rightInsertion coupling θ 1 (p * k + r + 1) (y * ((p * k + r : ℕ) : ℝ))‖) := by
  intro θ q
  have hq0 : 0 < q := rho_pos hy
  have hq1 : q < 1 := rho_lt_one hy
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hper_cos : ∀ k n : ℕ, Real.cos (((p * k + n : ℕ) : ℝ) * θ) = Real.cos ((n : ℝ) * θ) := fun k n => by
    have h : (((p * k + n : ℕ) : ℝ) * θ) = (n : ℝ) * θ + ((k * a : ℤ) : ℝ) * (2 * π) := by
      dsimp [θ]; push_cast; field_simp [hp_ne]; ring
    rw [h, Real.cos_add_int_mul_two_pi]
  have hper_sin : ∀ k n : ℕ, Real.sin (((p * k + n : ℕ) : ℝ) * θ) = Real.sin ((n : ℝ) * θ) := fun k n => by
    have h : (((p * k + n : ℕ) : ℝ) * θ) = (n : ℝ) * θ + ((k * a : ℤ) : ℝ) * (2 * π) := by
      dsimp [θ]; push_cast; field_simp [hp_ne]; ring
    rw [h, Real.sin_add_int_mul_two_pi]
  have htc_eq : ∀ k : ℕ, tailCoeff θ (p * k + r) q = tailCoeff θ r q := fun k => by
    rw [tailCoeff_eq_trig θ (p * k + r) hq0.le hq1, tailCoeff_eq_trig θ r hq0.le hq1,
      show p * k + r + 1 = p * k + (r + 1) by omega, hper_cos k (r + 1), hper_cos k r]
  have hN : Tendsto (fun k : ℕ => p * k + r) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ p * k + r by nlinarith) tendsto_id
  constructor
  · intro hden
    have hD_pos : 0 < 1 - 2 * q * Real.cos θ + q ^ 2 := den_trig_pos_of_nonneg θ hq0.le hq1
    set d' : ℝ := ‖tailCoeff θ r q‖
    have hd' : 0 < d' := by
      dsimp [d']
      rw [tailCoeff_eq_trig θ r hq0.le hq1, Complex.norm_real, Real.norm_eq_abs]
      exact abs_pos.mpr (div_ne_zero (mul_ne_zero (by positivity) hden) hD_pos.ne')
    have hmod_eq : ∀ k : ℕ,
        -main θ + edgeModel θ (p * k + r) q / tailCoeff θ (p * k + r) q =
          ((-√(1 + y ^ 2) / y : ℝ) : ℂ) -
            (Complex.I / ((2 * y : ℝ) : ℂ)) *
              (((Real.sin (((r + 1 : ℕ) : ℝ) * θ) - q * Real.sin ((r : ℝ) * θ)) /
                (Real.cos (((r + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((r : ℝ) * θ)) : ℝ) : ℂ) := fun k => by
      have hdk : Real.cos (((p * k + r + 1 : ℕ) : ℝ) * θ) - q * Real.cos (((p * k + r : ℕ) : ℝ) * θ) =
          Real.cos (((r + 1 : ℕ) : ℝ) * θ) - q * Real.cos ((r : ℝ) * θ) := by
        rw [show p * k + r + 1 = p * k + (r + 1) by omega, hper_cos k (r + 1), hper_cos k r]
      have hsk : Real.sin (((p * k + r + 1 : ℕ) : ℝ) * θ) - q * Real.sin (((p * k + r : ℕ) : ℝ) * θ) =
          Real.sin (((r + 1 : ℕ) : ℝ) * θ) - q * Real.sin ((r : ℝ) * θ) := by
        rw [show p * k + r + 1 = p * k + (r + 1) by omega, hper_sin k (r + 1), hper_sin k r]
      rw [supercritical_model_eq θ (p * k + r) hy (hdk.symm ▸ hden), hdk, hsk]
    have herr : Tendsto (fun k : ℕ => 2 * superError θ y (p * k + r) / (d' / 2 * d') +
        q / ((p * k + r : ℕ) : ℝ) / d') atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 2 * superError θ y (p * k + r) / (d' / 2 * d')) atTop (𝓝 0) := by
        simpa using (((superError_limit θ y).comp hN).const_mul 2).div_const (d' / 2 * d')
      have h2 : Tendsto (fun k : ℕ => q / ((p * k + r : ℕ) : ℝ) / d') atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)).div_const d'
      simpa using h1.add h2
    have hsup := (hN.eventually (eventually_ge_atTop 1)).and
      (((superError_limit θ y).comp hN).eventually (ge_mem_nhds (half_pos hd')))
    refine ⟨?_, ?_⟩
    · filter_upwards [hsup] with k ⟨hM1, hsm⟩
      exact (supercritical_insertion hy hr hd' hM1 (by rw [htc_eq]) hsm).1
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [hsup] with k ⟨hM1, hsm⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← hmod_eq k]
      exact (supercritical_insertion hy hr hd' hM1 (by rw [htc_eq]) hsm).2.2
  · intro hzero
    have htc0 : ∀ k : ℕ, tailCoeff θ (p * k + r) q = 0 := fun k => by
      rw [htc_eq, tailCoeff_eq_trig θ r hq0.le hq1, hzero]; simp
    refine ⟨htc0, fun R => ?_⟩
    have htc_tend : Tendsto (fun k : ℕ => tailCoeff θ (p * k + r) (rho y)) atTop (𝓝 (0 : ℂ)) :=
      (tendsto_const_nhds (x := (0 : ℂ))).congr fun k => (htc0 k).symm
    exact cancelling_tail hy hr hN htc_tend R

/-- **Concrete `θ = π / 2` supercritical two-point oscillation (never cancelling!):**
For every `y > 0` with `rate 0 y > 0`, `tailCoeff (π/2) M (rho y) ≠ 0` for EVERY `M : ℕ`,
even cutoffs converge to `-√(1+y²)/y + i/(2 y rho y)`, odd cutoffs converge to
`-√(1+y²)/y - i rho y / (2 y)`, and these two limits are distinct. -/
theorem supercritical_pi_div_two_oscillation {y : ℝ} (hy : 0 < y) (hr : 0 < rate 0 y) :
    let q := rho y
    (∀ M : ℕ, tailCoeff (π / 2) M q ≠ 0) ∧
    Tendsto (fun k : ℕ => rightInsertion coupling (π / 2) 1 (2 * k + 1) (y * ((2 * k : ℕ) : ℝ)))
      atTop (𝓝 (((-√(1 + y ^ 2) / y : ℝ) : ℂ) + Complex.I * ((1 / (2 * y * q) : ℝ) : ℂ))) ∧
    Tendsto (fun k : ℕ => rightInsertion coupling (π / 2) 1 (2 * k + 1 + 1) (y * ((2 * k + 1 : ℕ) : ℝ)))
      atTop (𝓝 (((-√(1 + y ^ 2) / y : ℝ) : ℂ) - Complex.I * ((q / (2 * y) : ℝ) : ℂ))) ∧
    (((-√(1 + y ^ 2) / y : ℝ) : ℂ) + Complex.I * ((1 / (2 * y * q) : ℝ) : ℂ)) ≠
      (((-√(1 + y ^ 2) / y : ℝ) : ℂ) - Complex.I * ((q / (2 * y) : ℝ) : ℂ)) := by
  intro q
  have hq0 : 0 < q := rho_pos hy
  have hq1 : q < 1 := rho_lt_one hy
  have hr' : 0 < rate (Real.cos (π / 2)) y := by rwa [Real.cos_pi_div_two]
  have hθ_eq : π / 2 = 2 * π * ((1 : ℤ) : ℝ) / (4 : ℕ) := by push_cast; ring
  have hsin_cos_mod : ∀ M : ℕ,
      (M % 2 = 0 →
        Real.cos (((M + 1 : ℕ) : ℝ) * (π / 2)) = 0 ∧
        Real.sin ((M : ℝ) * (π / 2)) = 0 ∧
        Real.sin (((M + 1 : ℕ) : ℝ) * (π / 2)) = Real.cos ((M : ℝ) * (π / 2)) ∧
        |Real.cos ((M : ℝ) * (π / 2))| = 1) ∧
      (M % 2 = 1 →
        Real.cos ((M : ℝ) * (π / 2)) = 0 ∧
        Real.sin (((M + 1 : ℕ) : ℝ) * (π / 2)) = 0 ∧
        Real.cos (((M + 1 : ℕ) : ℝ) * (π / 2)) = -Real.sin ((M : ℝ) * (π / 2)) ∧
        |Real.sin ((M : ℝ) * (π / 2))| = 1) := by
    intro M
    have hc_add : Real.cos (((M + 1 : ℕ) : ℝ) * (π / 2)) = -Real.sin ((M : ℝ) * (π / 2)) := by
      rw [show (((M + 1 : ℕ) : ℝ) * (π / 2)) = (M : ℝ) * (π / 2) + π / 2 by push_cast; ring,
        Real.cos_add_pi_div_two]
    have hs_add : Real.sin (((M + 1 : ℕ) : ℝ) * (π / 2)) = Real.cos ((M : ℝ) * (π / 2)) := by
      rw [show (((M + 1 : ℕ) : ℝ) * (π / 2)) = (M : ℝ) * (π / 2) + π / 2 by push_cast; ring,
        Real.sin_add_pi_div_two]
    constructor
    · intro hev
      obtain ⟨k, rfl⟩ : ∃ k, M = 2 * k := ⟨M / 2, by omega⟩
      have harg : ((2 * k : ℕ) : ℝ) * (π / 2) = (k : ℝ) * π := by push_cast; ring
      rw [hc_add, hs_add, harg, Real.sin_nat_mul_pi, neg_zero, Real.cos_nat_mul_pi]
      exact ⟨rfl, rfl, rfl, by rw [abs_pow, abs_neg, abs_one, one_pow]⟩
    · intro hodd
      obtain ⟨k, rfl⟩ : ∃ k, M = 2 * k + 1 := ⟨M / 2, by omega⟩
      have harg : ((2 * k + 1 : ℕ) : ℝ) * (π / 2) = (k : ℝ) * π + π / 2 := by push_cast; ring
      rw [hc_add, hs_add, harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
        Real.sin_nat_mul_pi, neg_zero, Real.cos_nat_mul_pi]
      exact ⟨rfl, rfl, rfl, by rw [abs_pow, abs_neg, abs_one, one_pow]⟩
  have htc_ne : ∀ M : ℕ, tailCoeff (π / 2) M q ≠ 0 := fun M => by
    rw [tailCoeff_eq_trig (π / 2) M hq0.le hq1, Complex.ofReal_ne_zero]
    have hD_pos : 0 < 1 - 2 * q * Real.cos (π / 2) + q ^ 2 := den_trig_pos_of_nonneg _ hq0.le hq1
    refine div_ne_zero (mul_ne_zero (by positivity) ?_) hD_pos.ne'
    rcases Nat.mod_two_eq_zero_or_one M with h0 | h1
    · obtain ⟨h1, _, _, h4⟩ := (hsin_cos_mod M).1 h0
      rw [h1, zero_sub, neg_ne_zero]
      exact mul_ne_zero hq0.ne' (abs_pos.mp (by linarith))
    · obtain ⟨h1, _, h3, h4⟩ := (hsin_cos_mod M).2 h1
      rw [h1, mul_zero, sub_zero, h3, neg_ne_zero]
      exact abs_pos.mp (by linarith)
  -- Use `supercritical_rational_residue_classification` with `p = 4, a = 1`? Even faster:
  -- use `supercritical_insertion` directly on `M = 2k` and `M = 2k + 1`!
  set d' : ℝ := 2 * q ^ 2 / (1 + q ^ 2)
  have hd' : 0 < d' := by positivity
  have htc_ge : ∀ M : ℕ, d' ≤ ‖tailCoeff (π / 2) M q‖ := fun M => by
    rw [tailCoeff_eq_trig (π / 2) M hq0.le hq1, Real.cos_pi_div_two, mul_zero, sub_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * q),
      abs_of_pos (by positivity : 0 < 1 + q ^ 2)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases Nat.mod_two_eq_zero_or_one M with h0 | h1
    · obtain ⟨h1, _, _, h4⟩ := (hsin_cos_mod M).1 h0
      rw [h1, zero_sub, abs_neg, abs_mul, abs_of_pos hq0, h4, mul_one]; nlinarith
    · obtain ⟨h1, _, h3, h4⟩ := (hsin_cos_mod M).2 h1
      rw [h1, mul_zero, sub_zero, h3, abs_neg, h4]; nlinarith
  have hmod_even : ∀ k : ℕ,
      -main (π / 2) + edgeModel (π / 2) (2 * k) q / tailCoeff (π / 2) (2 * k) q =
        ((-√(1 + y ^ 2) / y : ℝ) : ℂ) + Complex.I * ((1 / (2 * y * q) : ℝ) : ℂ) := fun k => by
    obtain ⟨h1, h2, h3, h4⟩ := (hsin_cos_mod (2 * k)).1 (by omega)
    have hc_ne : Real.cos (((2 * k : ℕ) : ℝ) * (π / 2)) ≠ 0 := abs_pos.mp (by linarith)
    have hden_ne : Real.cos (((2 * k + 1 : ℕ) : ℝ) * (π / 2)) - q * Real.cos (((2 * k : ℕ) : ℝ) * (π / 2)) ≠ 0 := by
      rw [h1, zero_sub, neg_ne_zero]; exact mul_ne_zero hq0.ne' hc_ne
    rw [supercritical_model_eq (π / 2) (2 * k) hy hden_ne, h1, h2, h3]
    set A := Real.cos (((2 * k : ℕ) : ℝ) * (π / 2))
    have hrat : (A - q * 0) / (0 - q * A) = -1 / q := by
      field_simp [hc_ne, hq0.ne']; ring
    rw [hrat]; push_cast; field_simp [hy.ne', hq0.ne']; ring
  have hmod_odd : ∀ k : ℕ,
      -main (π / 2) + edgeModel (π / 2) (2 * k + 1) q / tailCoeff (π / 2) (2 * k + 1) q =
        ((-√(1 + y ^ 2) / y : ℝ) : ℂ) - Complex.I * ((q / (2 * y) : ℝ) : ℂ) := fun k => by
    obtain ⟨h1, h2, h3, h4⟩ := (hsin_cos_mod (2 * k + 1)).2 (by omega)
    have hs_ne : Real.sin (((2 * k + 1 : ℕ) : ℝ) * (π / 2)) ≠ 0 := abs_pos.mp (by linarith)
    have hden_ne : Real.cos (((2 * k + 1 + 1 : ℕ) : ℝ) * (π / 2)) - q * Real.cos (((2 * k + 1 : ℕ) : ℝ) * (π / 2)) ≠ 0 := by
      rw [h1, mul_zero, sub_zero, h3, neg_ne_zero]; exact hs_ne
    rw [supercritical_model_eq (π / 2) (2 * k + 1) hy hden_ne, h1, h2, h3]
    set B := Real.sin (((2 * k + 1 : ℕ) : ℝ) * (π / 2))
    have hrat : (0 - q * B) / (-B - q * 0) = q := by
      field_simp [hs_ne]; ring
    rw [hrat]; push_cast; field_simp [hy.ne']
  have hlim_sub : ∀ (N : ℕ → ℕ), Tendsto N atTop atTop → ∀ L : ℂ,
      (∀ k : ℕ, -main (π / 2) + edgeModel (π / 2) (N k) q / tailCoeff (π / 2) (N k) q = L) →
      Tendsto (fun k : ℕ => rightInsertion coupling (π / 2) 1 (N k + 1) (y * (N k : ℝ))) atTop (𝓝 L) := by
    intro N hN L hmod
    have herr : Tendsto (fun k : ℕ => 2 * superError (π / 2) y (N k) / (d' / 2 * d') +
        q / (N k : ℝ) / d') atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 2 * superError (π / 2) y (N k) / (d' / 2 * d')) atTop (𝓝 0) := by
        simpa using (((superError_limit (π / 2) y).comp hN).const_mul 2).div_const (d' / 2 * d')
      have h2 : Tendsto (fun k : ℕ => q / (N k : ℝ) / d') atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)).div_const d'
      simpa using h1.add h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hN.eventually (eventually_ge_atTop 1),
      ((superError_limit (π / 2) y).comp hN).eventually (ge_mem_nhds (half_pos hd'))] with k hM1 hsm
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), ← hmod k]
    exact (supercritical_insertion hy hr' hd' hM1 (htc_ge (N k)) hsm).2.2
  have hne_lim : (((-√(1 + y ^ 2) / y : ℝ) : ℂ) + Complex.I * ((1 / (2 * y * q) : ℝ) : ℂ)) ≠
      (((-√(1 + y ^ 2) / y : ℝ) : ℂ) - Complex.I * ((q / (2 * y) : ℝ) : ℂ)) := by
    intro heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add] at him
    have h1 : 0 < 1 / (2 * y * q) := by positivity
    have h2 : 0 < q / (2 * y) := by positivity
    linarith
  exact ⟨htc_ne,
    hlim_sub (fun k => 2 * k) (tendsto_atTop_mono (fun k => show k ≤ 2 * k by omega) tendsto_id) _ hmod_even,
    hlim_sub (fun k => 2 * k + 1) (tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id) _ hmod_odd,
    hne_lim⟩

/-! ## Section 3: Explicit Two-Sided Numerical Enclosure on `T001_74.Transition.constantStar` -/

/-- Lower Padé bound: `6 u / (3 - u²) < log((1 + u) / (1 - u))` for `0 < u < 1`. -/
lemma log_pade_lower {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    6 * u / (3 - u ^ 2) < Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 6 * t / (3 - t ^ 2)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivAt g (8 * t ^ 4 / ((1 - t ^ 2) * (3 - t ^ 2) ^ 2)) t := fun t ht => by
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hpos1 : 0 < 1 + t := by linarith [ht.1]
    have hpos2 : 0 < 1 - t := by linarith
    have hpos3 : 0 < 3 - t ^ 2 := by nlinarith [ht.1]
    have h1mt : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1]
    have hd_log : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have hq : HasDerivAt (fun s => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
        have h1 : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
        have h2 : HasDerivAt (fun s => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub 1
        convert h1.div h2 hpos2.ne' using 1; ring
      convert hq.log (div_pos hpos1 hpos2).ne' using 1
      field_simp [hpos1.ne', hpos2.ne', h1mt]; ring
    have hd_rat : HasDerivAt (fun s => 6 * s / (3 - s ^ 2)) (6 * (3 + t ^ 2) / (3 - t ^ 2) ^ 2) t := by
      have h1 : HasDerivAt (fun s => 6 * s) 6 t := by simpa using (hasDerivAt_id' t).const_mul 6
      have h2 : HasDerivAt (fun s => 3 - s ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub 3
      convert h1.div h2 hpos3.ne' using 1; ring
    convert hd_log.sub hd_rat using 1
    field_simp [h1mt, hpos3.ne']; ring
  have hcont : ContinuousOn g (Icc 0 u) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun t => 8 * t ^ 4 / ((1 - t ^ 2) * (3 - t ^ 2) ^ 2)) hu0 hcont
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hc1 : c < 1 := lt_trans hc.2 hu1
  have hpos : 0 < 8 * c ^ 4 / ((1 - c ^ 2) * (3 - c ^ 2) ^ 2) := by
    have h1 : 0 < 1 - c ^ 2 := by nlinarith [hc.1]
    have h2 : 0 < 3 - c ^ 2 := by nlinarith [hc.1]
    have hc0 : 0 < c := hc.1
    positivity
  rw [hg0, sub_zero, sub_zero] at hslope
  have hgu : 0 < g u := by
    have := mul_pos hpos hu0
    rw [hslope, div_mul_cancel₀ _ hu0.ne'] at this; exact this
  dsimp [g] at hgu; linarith

/-- Upper Padé bound: `log((1 + u) / (1 - u)) < 2 u (3 - 2 u²) / (3 (1 - u²))` for `0 < u < 1`. -/
lemma log_pade_upper {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * u * (3 - 2 * u ^ 2) / (3 * (1 - u ^ 2)) := by
  let g : ℝ → ℝ := fun t => 2 * t * (3 - 2 * t ^ 2) / (3 * (1 - t ^ 2)) - Real.log ((1 + t) / (1 - t))
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivAt g (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := fun t ht => by
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have hpos1 : 0 < 1 + t := by linarith [ht.1]
    have hpos2 : 0 < 1 - t := by linarith
    have h1mt : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
    have hd_log : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have hq : HasDerivAt (fun s => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
        have h1 : HasDerivAt (fun s => 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
        have h2 : HasDerivAt (fun s => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub 1
        convert h1.div h2 hpos2.ne' using 1; ring
      convert hq.log (div_pos hpos1 hpos2).ne' using 1
      field_simp [hpos1.ne', hpos2.ne', h1mt.ne']; ring
    have hd_rat : HasDerivAt (fun s => 2 * s * (3 - 2 * s ^ 2) / (3 * (1 - s ^ 2)))
        (2 * (3 - 3 * t ^ 2 + 2 * t ^ 4) / (3 * (1 - t ^ 2) ^ 2)) t := by
      have hnum : HasDerivAt (fun s => 2 * s * (3 - 2 * s ^ 2)) (6 - 12 * t ^ 2) t := by
        have h1 : HasDerivAt (fun s => 2 * s) 2 t := by simpa using (hasDerivAt_id' t).const_mul 2
        have h2 : HasDerivAt (fun s => 3 - 2 * s ^ 2) (-(4 * t)) t := by
          have := ((hasDerivAt_pow 2 t).const_mul 2).const_sub 3
          convert this using 1; ring
        convert h1.mul h2 using 1; ring
      have hden : HasDerivAt (fun s => 3 * (1 - s ^ 2)) (-(6 * t)) t := by
        have := ((hasDerivAt_pow 2 t).const_sub 1).const_mul 3
        convert this using 1; ring
      convert hnum.div hden (by positivity) using 1
      field_simp [h1mt.ne']; ring
    convert hd_rat.sub hd_log using 1
    field_simp [h1mt.ne']; ring
  have hcont : ContinuousOn g (Icc 0 u) := fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun t => 4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) hu0 hcont
    (fun t ht => hderiv t ⟨ht.1.le, ht.2.le⟩)
  have hc1 : c < 1 := lt_trans hc.2 hu1
  have hpos : 0 < 4 * c ^ 4 / (3 * (1 - c ^ 2) ^ 2) := by
    have h1 : 0 < 1 - c ^ 2 := by nlinarith [hc.1]
    have hc0 : 0 < c := hc.1
    positivity
  rw [hg0, sub_zero, sub_zero] at hslope
  have hgu : 0 < g u := by
    have := mul_pos hpos hu0
    rw [hslope, div_mul_cancel₀ _ hu0.ne'] at this; exact this
  dsimp [g] at hgu; linarith

/-- Rational parameterization of `lambda`, `sqrt(1 + lambda^2)`, `Phi`, and `PhiDeriv` via `r = rho y`. -/
lemma param_by_rho {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let y : ℝ := 2 * r / (1 - r ^ 2)
    0 < y ∧
    √(1 + y ^ 2) = (1 + r ^ 2) / (1 - r ^ 2) ∧
    rho y = r ∧
    Phi y = (1 + r) / (1 - r) + Real.log r ∧
    PhiDeriv y = (1 + r) ^ 2 / (2 * r) := by
  intro y
  have h1mr : 0 < 1 - r ^ 2 := by nlinarith
  have hy : 0 < y := div_pos (by positivity) h1mr
  have hs : √(1 + y ^ 2) = (1 + r ^ 2) / (1 - r ^ 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    dsimp [y]; field_simp [h1mr.ne']; ring
  have hrho : rho y = r := by
    rw [rho, hs]; dsimp [y]; field_simp [h1mr.ne']; ring
  have hPhi : Phi y = (1 + r) / (1 - r) + Real.log r := by
    rw [Phi, hs, hrho]; dsimp [y]
    have h1mr1 : 1 - r ≠ 0 := by linarith
    field_simp [h1mr.ne', h1mr1]; ring
  have hPd : PhiDeriv y = (1 + r) ^ 2 / (2 * r) := by
    rw [PhiDeriv, hs]; dsimp [y]
    field_simp [h1mr.ne', hr0.ne']; ring
  exact ⟨hy, hs, hrho, hPhi, hPd⟩

/-- `rho` is strictly increasing on `(0, ∞)`. -/
lemma rho_strictMonoOn : StrictMonoOn rho (Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have h1 : 0 < 1 + √(1 + a ^ 2) := one_add_sqrt_pos a
  have h2 : 0 < 1 + √(1 + b ^ 2) := one_add_sqrt_pos b
  rw [rho, rho, div_lt_div_iff₀ h1 h2]
  have hsq : a ^ 2 * (1 + b ^ 2) < b ^ 2 * (1 + a ^ 2) := by nlinarith
  have hsqrt : a * √(1 + b ^ 2) < b * √(1 + a ^ 2) := by
    have hlt := Real.sqrt_lt_sqrt (by positivity) hsq
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_mul (sq_nonneg b),
      Real.sqrt_sq ha0.le, Real.sqrt_sq hb0.le] at hlt
    exact hlt
  linarith

/-- Two-sided enclosure on `rho lambdaStar` and `lambdaStar`. -/
theorem rho_lambdaStar_and_lambdaStar_bounds :
    (2136 / 10000 : ℝ) < rho lambdaStar ∧ rho lambdaStar < 2137 / 10000 ∧
    (44762 / 100000 : ℝ) < lambdaStar ∧ lambdaStar < 44786 / 100000 := by
  -- Lower bound: `r_lo = 2136/10000` gives `Phi(y(r_lo)) < 0`, so `y(r_lo) < lambdaStar`!
  let r_lo : ℝ := 2136 / 10000
  let r_hi : ℝ := 2137 / 10000
  obtain ⟨hy_lo, _, hrho_lo, hPhi_lo, _⟩ := param_by_rho (r := r_lo) (by norm_num [r_lo]) (by norm_num [r_lo])
  obtain ⟨hy_hi, _, hrho_hi, hPhi_hi, _⟩ := param_by_rho (r := r_hi) (by norm_num [r_hi]) (by norm_num [r_hi])
  have hPhi_neg : Phi (2 * r_lo / (1 - r_lo ^ 2)) < 0 := by
    rw [hPhi_lo]
    -- `log r_lo = -(2 * log 2 + log((1 + u)/(1 - u)))` with `u = (1 - 4 r_lo)/(1 + 4 r_lo)`
    let u : ℝ := (1 - 4 * r_lo) / (1 + 4 * r_lo)
    have hu0 : 0 < u := by norm_num [u, r_lo]
    have hu1 : u < 1 := by norm_num [u, r_lo]
    have hlog_eq : Real.log r_lo = -(2 * Real.log 2 + Real.log ((1 + u) / (1 - u))) := by
      have hfrac : (1 + u) / (1 - u) = 1 / (4 * r_lo) := by norm_num [u, r_lo]
      rw [hfrac]
      have hinv : r_lo = (4 * (1 / (4 * r_lo)))⁻¹ := by norm_num [r_lo]
      conv_lhs => rw [hinv]
      rw [Real.log_inv, Real.log_mul (by norm_num) (by norm_num [r_lo]),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hpade := log_pade_lower hu0 hu1
    have hl2 := Real.log_two_gt_d9
    rw [hlog_eq]
    norm_num [r_lo, u] at hpade ⊢
    linarith
  have hPhi_pos : 0 < Phi (2 * r_hi / (1 - r_hi ^ 2)) := by
    rw [hPhi_hi]
    let u : ℝ := (1 - 4 * r_hi) / (1 + 4 * r_hi)
    have hu0 : 0 < u := by norm_num [u, r_hi]
    have hu1 : u < 1 := by norm_num [u, r_hi]
    have hlog_eq : Real.log r_hi = -(2 * Real.log 2 + Real.log ((1 + u) / (1 - u))) := by
      have hfrac : (1 + u) / (1 - u) = 1 / (4 * r_hi) := by norm_num [u, r_hi]
      rw [hfrac]
      have hinv : r_hi = (4 * (1 / (4 * r_hi)))⁻¹ := by norm_num [r_hi]
      conv_lhs => rw [hinv]
      rw [Real.log_inv, Real.log_mul (by norm_num) (by norm_num [r_hi]),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hpade := log_pade_upper hu0 hu1
    have hl2 := Real.log_two_lt_d9
    rw [hlog_eq]
    norm_num [r_hi, u] at hpade ⊢
    linarith
  have hlam_lo : 2 * r_lo / (1 - r_lo ^ 2) < lambdaStar := by
    by_contra hle
    push Not at hle
    have hle_Phi : Phi lambdaStar ≤ Phi (2 * r_lo / (1 - r_lo ^ 2)) :=
      Phi_strictMonoOn.monotoneOn lambdaStar_pos hy_lo hle
    rw [Phi_lambdaStar] at hle_Phi; linarith
  have hlam_hi : lambdaStar < 2 * r_hi / (1 - r_hi ^ 2) := by
    by_contra hle
    push Not at hle
    have hle_Phi : Phi (2 * r_hi / (1 - r_hi ^ 2)) ≤ Phi lambdaStar :=
      Phi_strictMonoOn.monotoneOn hy_hi lambdaStar_pos hle
    rw [Phi_lambdaStar] at hle_Phi; linarith
  have hr_lo_lt : r_lo < rho lambdaStar := by
    rw [← hrho_lo]; exact rho_strictMonoOn hy_lo lambdaStar_pos hlam_lo
  have hr_hi_gt : rho lambdaStar < r_hi := by
    rw [← hrho_hi]; exact rho_strictMonoOn lambdaStar_pos hy_hi hlam_hi
  refine ⟨hr_lo_lt, hr_hi_gt, ?_, ?_⟩
  · exact lt_trans (by norm_num [r_lo]) hlam_lo
  · exact lt_trans hlam_hi (by norm_num [r_hi])

/-- Exact algebraic expression for `cStar` and `factorStar ^ 2` in terms of `r = rho lambdaStar`. -/
lemma cStar_and_factorStar_sq_eq_rho :
    let r := rho lambdaStar
    cStar = (1 + r) ^ 2 / (2 * r) ∧
    Transition.factorStar ^ 2 = ((1 + r) / r) ^ 2 * (π * (1 + r ^ 2) / (2 * (1 - r ^ 2))) := by
  dsimp only
  set r := rho lambdaStar
  have hr0 : 0 < r := rho_pos lambdaStar_pos
  have hr1 : r < 1 := rho_lt_one lambdaStar_pos
  have hlam_eq : lambdaStar = 2 * r / (1 - r ^ 2) := by
    obtain ⟨hy, _, hrho, _, _⟩ := param_by_rho hr0 hr1
    exact rho_strictMonoOn.injOn lambdaStar_pos hy hrho.symm
  obtain ⟨_, hs, _, _, hPd⟩ := param_by_rho hr0 hr1
  have hc_eq : cStar = (1 + r) ^ 2 / (2 * r) := by
    unfold cStar; rw [hlam_eq, hPd]
  refine ⟨hc_eq, ?_⟩
  have hs_eq : √(1 + lambdaStar ^ 2) = (1 + r ^ 2) / (1 - r ^ 2) := by
    rw [hlam_eq]; exact hs
  have hs_pos : 0 < √(1 + lambdaStar ^ 2) := sqrt_one_add_sq_pos lambdaStar
  have hexp_sq : Real.exp (-(Real.log (√(1 + lambdaStar ^ 2)) / 2)) ^ 2 =
      (√(1 + lambdaStar ^ 2))⁻¹ := by
    rw [← Real.exp_natCast_mul]
    rw [show ((2 : ℕ) : ℝ) * -(Real.log (√(1 + lambdaStar ^ 2)) / 2) = -Real.log (√(1 + lambdaStar ^ 2)) by
      push_cast; ring, Real.exp_neg, Real.exp_log hs_pos]
  unfold Transition.factorStar
  rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt pi_pos.le, hexp_sq, hc_eq, hs_eq]
  change ((1 + r) ^ 2 / (2 * r)) ^ 2 * 2 * π / ((1 + r) ^ 2 * ((1 + r ^ 2) / (1 - r ^ 2))⁻¹) = _
  have h1mr : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1pr : 1 + r ≠ 0 := by linarith
  have h1pr2 : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hr0.ne', h1mr, h1pr, h1pr2]

/-- **Two-sided numerical enclosure on `T001_74.Transition.constantStar` (`θ = π`):**
Establishes explicit rational lower and upper bounds on `cStar`, `factorStar`, and `constantStar`:
- `3.44657 < cStar < 3.44763`
- `7.4506 < factorStar < 7.4539`
- `0.58251 < T001_74.Transition.constantStar < 0.58283` -/
theorem constantStar_bounds :
    (344657 / 100000 : ℝ) < cStar ∧ cStar < 344763 / 100000 ∧
    (74506 / 10000 : ℝ) < Transition.factorStar ∧ Transition.factorStar < 74539 / 10000 ∧
    (58251 / 100000 : ℝ) < Transition.constantStar ∧ Transition.constantStar < 58283 / 100000 := by
  set r := rho lambdaStar
  obtain ⟨hr_lo, hr_hi, _, _⟩ := rho_lambdaStar_and_lambdaStar_bounds
  have hr0 : 0 < r := rho_pos lambdaStar_pos
  have hr1 : r < 1 := rho_lt_one lambdaStar_pos
  obtain ⟨hc_eq, hf2_eq⟩ := cStar_and_factorStar_sq_eq_rho
  -- `c(r) = (1 + r)^2 / (2r) = (r + 1/r)/2 + 1` is strictly decreasing on `(0, 1)`
  have hc_lo : (344657 / 100000 : ℝ) < cStar := by
    rw [hc_eq]
    have hdec : (1 + (2137 / 10000 : ℝ)) ^ 2 / (2 * (2137 / 10000 : ℝ)) < (1 + r) ^ 2 / (2 * r) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith [show (344657 / 100000 : ℝ) < (1 + (2137 / 10000 : ℝ)) ^ 2 / (2 * (2137 / 10000 : ℝ)) by norm_num]
  have hc_hi : cStar < 344763 / 100000 := by
    rw [hc_eq]
    have hdec : (1 + r) ^ 2 / (2 * r) < (1 + (2136 / 10000 : ℝ)) ^ 2 / (2 * (2136 / 10000 : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith [show (1 + (2136 / 10000 : ℝ)) ^ 2 / (2 * (2136 / 10000 : ℝ)) < 344763 / 100000 by norm_num]
  -- Bounds on `factorStar` via `factorStar ^ 2`
  have hf_pos : 0 < Transition.factorStar := by
    unfold Transition.factorStar; have := cStar_pos; have := rho_pos lambdaStar_pos; positivity
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < 3.141593 := Real.pi_lt_d6
  have hf_lo : (74506 / 10000 : ℝ) < Transition.factorStar := by
    have h1 : (1 + (2137 / 10000 : ℝ)) / (2137 / 10000 : ℝ) < (1 + r) / r := by
      rw [div_lt_div_iff₀ (by norm_num) hr0]; linarith
    have h2 : (1 + (2136 / 10000 : ℝ) ^ 2) / (1 - (2136 / 10000 : ℝ) ^ 2) < (1 + r ^ 2) / (1 - r ^ 2) := by
      rw [div_lt_div_iff₀ (by norm_num) h1mr2]; nlinarith
    have h3 : (74506 / 10000 : ℝ) ^ 2 < Transition.factorStar ^ 2 := by
      rw [hf2_eq]
      have ha : ((1 + (2137 / 10000 : ℝ)) / (2137 / 10000 : ℝ)) ^ 2 < ((1 + r) / r) ^ 2 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      have hb : (3.141592 : ℝ) * ((1 + (2136 / 10000 : ℝ) ^ 2) / (1 - (2136 / 10000 : ℝ) ^ 2)) / 2 <
          π * (1 + r ^ 2) / (2 * (1 - r ^ 2)) := by
        have hm := mul_lt_mul'' hpi_lo h2 (by norm_num) (by norm_num)
        have heq : π * (1 + r ^ 2) / (2 * (1 - r ^ 2)) = π * ((1 + r ^ 2) / (1 - r ^ 2)) / 2 := by
          field_simp [h1mr2.ne']
        rw [heq]; linarith
      have hmul := mul_lt_mul'' ha hb (by norm_num) (by norm_num)
      have hnum : (74506 / 10000 : ℝ) ^ 2 <
          ((1 + (2137 / 10000 : ℝ)) / (2137 / 10000 : ℝ)) ^ 2 *
          ((3.141592 : ℝ) * ((1 + (2136 / 10000 : ℝ) ^ 2) / (1 - (2136 / 10000 : ℝ) ^ 2)) / 2) := by
        norm_num
      linarith
    nlinarith
  have hf_hi : Transition.factorStar < 74539 / 10000 := by
    have h1 : (1 + r) / r < (1 + (2136 / 10000 : ℝ)) / (2136 / 10000 : ℝ) := by
      rw [div_lt_div_iff₀ hr0 (by norm_num)]; linarith
    have h2 : (1 + r ^ 2) / (1 - r ^ 2) < (1 + (2137 / 10000 : ℝ) ^ 2) / (1 - (2137 / 10000 : ℝ) ^ 2) := by
      rw [div_lt_div_iff₀ h1mr2 (by norm_num)]; nlinarith
    have h3 : Transition.factorStar ^ 2 < (74539 / 10000 : ℝ) ^ 2 := by
      rw [hf2_eq]
      have ha : ((1 + r) / r) ^ 2 < ((1 + (2136 / 10000 : ℝ)) / (2136 / 10000 : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
      have hb : π * (1 + r ^ 2) / (2 * (1 - r ^ 2)) <
          (3.141593 : ℝ) * ((1 + (2137 / 10000 : ℝ) ^ 2) / (1 - (2137 / 10000 : ℝ) ^ 2)) / 2 := by
        have hm := mul_lt_mul'' hpi_hi h2 pi_pos.le (by positivity)
        have heq : π * (1 + r ^ 2) / (2 * (1 - r ^ 2)) = π * ((1 + r ^ 2) / (1 - r ^ 2)) / 2 := by
          field_simp [h1mr2.ne']
        rw [heq]; linarith
      have hmul := mul_lt_mul'' ha hb (by positivity) (by positivity)
      have hnum : ((1 + (2136 / 10000 : ℝ)) / (2136 / 10000 : ℝ)) ^ 2 *
          ((3.141593 : ℝ) * ((1 + (2137 / 10000 : ℝ) ^ 2) / (1 - (2137 / 10000 : ℝ) ^ 2)) / 2) <
          (74539 / 10000 : ℝ) ^ 2 := by
        norm_num
      linarith
    nlinarith
  -- Bounds on `log factorStar` via `f = 8 * (1 - v) / (1 + v)`, `log f = 3 * log 2 - log((1 + v)/(1 - v))`
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hlogf_lo : (200829 / 100000 : ℝ) < Real.log Transition.factorStar := by
    have hmono : Real.log (74506 / 10000 : ℝ) < Real.log Transition.factorStar :=
      Real.log_lt_log (by norm_num) hf_lo
    let f0 : ℝ := 74506 / 10000
    let v : ℝ := (8 - f0) / (8 + f0)
    have hv0 : 0 < v := by norm_num [v, f0]
    have hv1 : v < 1 := by norm_num [v, f0]
    have hlog_eq : Real.log f0 = 3 * Real.log 2 - Real.log ((1 + v) / (1 - v)) := by
      have hfrac : (1 + v) / (1 - v) = 8 / f0 := by norm_num [v, f0]
      have hldiv : Real.log (8 / f0) = Real.log 8 - Real.log f0 :=
        Real.log_div (by norm_num) (by norm_num [f0])
      rw [hfrac, hldiv, hlog8]; ring
    have hpade := log_pade_upper hv0 hv1
    have hl2 := Real.log_two_gt_d9
    have h0 : (200829 / 100000 : ℝ) < Real.log f0 := by
      rw [hlog_eq]; norm_num [f0, v] at hpade ⊢; linarith
    exact lt_trans h0 hmono
  have hlogf_hi : Real.log Transition.factorStar < 200874 / 100000 := by
    have hmono : Real.log Transition.factorStar < Real.log (74539 / 10000 : ℝ) :=
      Real.log_lt_log hf_pos hf_hi
    let f1 : ℝ := 74539 / 10000
    let v : ℝ := (8 - f1) / (8 + f1)
    have hv0 : 0 < v := by norm_num [v, f1]
    have hv1 : v < 1 := by norm_num [v, f1]
    have hlog_eq : Real.log f1 = 3 * Real.log 2 - Real.log ((1 + v) / (1 - v)) := by
      have hfrac : (1 + v) / (1 - v) = 8 / f1 := by norm_num [v, f1]
      have hldiv : Real.log (8 / f1) = Real.log 8 - Real.log f1 :=
        Real.log_div (by norm_num) (by norm_num [f1])
      rw [hfrac, hldiv, hlog8]; ring
    have hpade := log_pade_lower hv0 hv1
    have hl2 := Real.log_two_lt_d9
    have h1 : Real.log f1 < 200874 / 100000 := by
      rw [hlog_eq]; norm_num [f1, v] at hpade ⊢; linarith
    exact lt_trans hmono h1
  -- Combine into `constantStar = log factorStar / cStar`
  refine ⟨hc_lo, hc_hi, hf_lo, hf_hi, ?_, ?_⟩
  · unfold Transition.constantStar
    rw [lt_div_iff₀ cStar_pos]
    nlinarith
  · unfold Transition.constantStar
    rw [div_lt_iff₀ cStar_pos]
    nlinarith

/-! ## Section 4: Provenance Records -/

def t001_81_zeros_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_81.Z_every_nonint_infinitely_many_zeros"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 147
    lineEnd := 149
    latexLabel := some "eq:Zbeta0"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

def t001_81_supercritical_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_81.supercritical_no_full_limit_of_sin_ne_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 151
    lineEnd := 157
    latexLabel := some "eq:finalcorrelators"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01", "Ai:2022htq#ASSUMP-02"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

def t001_81_constantStar_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_81.constantStar_bounds"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 147
    lineEnd := 149
    latexLabel := some "eq:Zbeta0"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_81
