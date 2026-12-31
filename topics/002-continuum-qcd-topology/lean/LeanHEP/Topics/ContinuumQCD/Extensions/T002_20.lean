/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_12
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# T002-20: Convergence of energy densities versus convergence of curvatures at zero

Consults `LeanHEP.Topics.ContinuumQCD.Extensions.T002_12.vacuumEnergyDensity`,
`T002_12.branch_vacuumEnergyDensity_derivatives_zero`,
`T002_12.iteratedDeriv_two_vacuumEnergyDensity_zero`,
`LeanHEP.Topics.ContinuumQCD.Extensions.T002_10.tiltedZ`,
`T002_10.tiltedUnitAverage`, and `YM.Massive.Regulator` / `YM.Massive.Regulator.Z` /
`YM.Massive.Regulator.gaugeRate` / `YM.Massive.Regulator.continuous_gaugeRate` /
`YM.Massive.Regulator.Z_real` in `YM.Massive.Finite.Core`.

Scope: Determines when convergence of twice-differentiable energy densities `E_k` near `0` implies
convergence of their second derivatives at `0`, both abstractly (for complex-disc holomorphic
sequences and normalized log-tilts) and concretely for sequences of finite Wilson regulators
`R_k : YM.Massive.Regulator (n k) (F k)`. All uniform complex-disc estimates are kept as explicit
hypotheses; NO claim is made that any such estimate holds along a `YM.Massive.Sequence.Path`.

Main results proved in this file:

1. **Finite-measure normalized-tilt countermodels (Section 1):**
   Even when `E_k(t) = -(Complex.log (G_k t) / (V_k : ℂ))` arises from an explicit 3-point positive
   probability measure `(1 - p_k) δ_0 + (p_k / 2)(δ_{a_k} + δ_{-a_k})` on `ℝ` (`p_k ∈ [0, 1/2)`,
   `V_k > 0`, entire characteristic function `G_k(z) = 1 - p_k + p_k cos(a_k z)` with
   `G_k(ℝ) ⊆ [1 - 2 p_k, 1] ⊆ Complex.slitPlane`) and `E_k → 0` **uniformly on all of `ℝ`**,
   `iteratedDeriv 2 (E_k) 0` need not converge to `iteratedDeriv 2 0 0 = 0`:
   - `countermodel_constant_jump`: for any `c > 0`, `E_k → 0` uniformly on `ℝ` while
     `iteratedDeriv 2 (E_k) 0 = (c : ℂ) ≠ 0` for all `k`.
   - `countermodel_divergent_curvature`: `E_k → 0` uniformly on `ℝ` while
     `(iteratedDeriv 2 (E_k) 0).re = k + 3 → +∞`.
   - `countermodel_oscillating_curvature`: `E_k → 0` uniformly on `ℝ` while
     `iteratedDeriv 2 (E_k) 0` alternates between `0` and `1` (no limit in `ℂ`).
   - `countermodel_complex_disc_failure`: in `countermodel_constant_jump`, for every fixed `r > 0`,
     complex zeros of `G_k` enter `Metric.ball 0 r` for all large `k` AND
     `(G_k (Complex.I * (r / 2 : ℂ))).re → +∞`.
   - **Counterexamples with only one of the two disk hypotheses**
     - `countermodel_zero_free_unbounded`: entire **zero-free** tilts
       `G_k(z) = exp((c / (k + 1)^2) * (cos((k + 1) z) - 1))` (`c > 0`, `V_k = 1`) satisfy
       `E_k → 0` uniformly on `ℝ` yet `iteratedDeriv 2 (E_k) 0 = (c : ℂ) ≠ 0` (zero-freeness
       without a uniform upper bound is insufficient).
     - `countermodel_bounded_not_zerofree`: 3-point positive probability measures with
       `V_k = (k + 4)^3`, `p_k = 1 / (k + 4)`, `a_k = (k + 4)^2` satisfy the uniform exponential
       upper bound `‖G_k z‖ ≤ Real.exp ((r + 1) * V_k)` on `Metric.ball 0 r` for every `r > 0`
       and `E_k → 0` uniformly on `ℝ`, yet `iteratedDeriv 2 (E_k) 0 = 1 ≠ 0` (the upper bound
       without zero-freeness is insufficient).

2. **Complex-disc positive theorems: Cauchy, Vitali, holomorphic log, and Borel–Carathéodory (Section 2):**
   - `iteratedDeriv_comp_ofReal`: for `f` complex-differentiable on open `U ⊆ ℂ` and `(t : ℂ) ∈ U`,
     `iteratedDeriv m (fun s : ℝ => f (s : ℂ)) t = iteratedDeriv m f (t : ℂ)` for all `m : ℕ`.
   - `tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn`: locally uniform convergence of
     holomorphic functions `F k` on `Metric.ball 0 r` (`r > 0`) implies holomorphicity of the
     limit `f`, locally uniform convergence of `iteratedDeriv m (F k)` to `iteratedDeriv m f`,
     and convergence of all real derivatives at `0`.
   - `vitali_ball`: Suppose each `F k` is holomorphic on the same disk `Metric.ball 0 r`
     (`r > 0`), with `‖F k z‖ ≤ M` for every `k` and every `z` in the disk. If `F k` converges
     pointwise to `f₀` on the real interval `(-δ, δ)` (`0 < δ`), then it converges locally
     uniformly on the disk to a holomorphic `E` agreeing with `f₀` on `(-min δ r, min δ r)`.
     All real derivatives at `0` converge to the corresponding derivatives of `E`.
   - `exists_holomorphic_log_on_ball`: any zero-free holomorphic `G` on `Metric.ball 0 r` (`r > 0`)
     with `G 0 = 1` admits a holomorphic branch `L` on `Metric.ball 0 r` with `L 0 = 0` and
     `Complex.exp (L z) = G z`.
   - `norm_holEnergy_le_of_exp_bound`: via `Complex.borelCaratheodory_zero` (handling `C = 0` by
     `ε`-perturbation), if `L` is holomorphic on `Metric.ball 0 r` (`r > 0`) with `L 0 = 0`,
     `Complex.exp (L z) = G z`, `0 < V`, `0 ≤ C`, and `‖G z‖ ≤ Real.exp (C * V)` on `Metric.ball 0 r`,
     then `‖-(L z / (V : ℂ))‖ ≤ 2 * C * ‖z‖ / (r - ‖z‖)` on `Metric.ball 0 r` (independent of `V`
     even as `V → ∞` and without requiring `G` to stay in `Complex.slitPlane`).
   - `tendsto_curvature_of_zerofree_exp_bound` and `tendsto_even_deriv_of_real_part_converges`
     assume `0 < r`, `0 < δ`, `0 ≤ C`, and `0 < V_k` for every `k`. On `Metric.ball 0 r` each
     `L_k` is holomorphic with `L_k 0 = 0`, `Complex.exp (L_k z) = G_k z`, and
     `‖G_k z‖ ≤ Real.exp (C * V_k)`. Write `E_k(z) = -(L_k z / (V_k : ℂ))`.
     - The first theorem assumes pointwise convergence of the complex energies `E_k(t)` on
       the real interval `(-δ, δ)`. Then `E_k` converges locally uniformly on the disk to a
       holomorphic limit, and all real derivatives at `0` converge to those of the limit.
     - The second theorem assumes `G_k(-t) = star (G_k t)` on `(-r, r)` and pointwise convergence
       of `-(Real.log ‖G_k t‖ / V_k)` on `(-δ, δ)`. It gives convergence of the second real
       derivatives of `E_k` at `0` to that of a holomorphic extension of the real limit on
       `(-min δ r, min δ r)`.

3. **Application to a sequence of finite regulators (Section 3):**
   - Defines the entire complex extension `complexTiltedZ R Q z` and
     `complexTiltedUnitAverage R Q z`, proving entireness (`differentiable_complexTiltedUnitAverage`),
     agreement with `T002_10.tiltedUnitAverage` on `ℝ`, evaluation `= 1` at `0` (under `R.Z ≠ 0`),
     conjugate symmetry `G(-t) = star (G t)` on `ℝ`, and exact curvature equality
     `iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = iteratedDeriv 2 (fun t : ℝ => -(L (t : ℂ) / (V : ℂ))) 0`
     for any holomorphic log branch `L` of `complexTiltedUnitAverage R Q` on `Metric.ball 0 r`
     (`r > 0`, `R.Z ≠ 0`, `0 < V`).
   - Under explicit uniform hypotheses on a regulator sequence `(R k, Q k, V k)` (`0 < r`, `0 < δ`,
     `0 ≤ C`, `(R k).Z ≠ 0`, `0 < V k`, and `‖complexTiltedUnitAverage (R k) (Q k) z‖ ≤ Real.exp (C * V k)`
     on `Metric.ball 0 r`), proves:
     - `regulator_curvature_tendsto_of_branch_tendsto` (given holomorphic log branches `L k` on
       `Metric.ball 0 r` with `L k 0 = 0` and `Complex.exp (L k z) = complexTiltedUnitAverage (R k) (Q k) z`,
       pointwise convergence on `(-δ, δ)` of `-(L k (t : ℂ) / (V k : ℂ))` implies convergence of
       `iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0`),
     - `regulator_curvature_tendsto_of_re_tendsto` (under complex-disc nonvanishing on `Metric.ball 0 r`,
       pointwise convergence of ONLY `(vacuumEnergyDensity (R k) (Q k) (V k) t).re` on `(-δ, δ)`
       implies convergence of `iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0` to that of
       a holomorphic limit on `Metric.ball 0 r` agreeing with `(e₀ t : ℂ)` on `(-min δ r, min δ r)`),
     - `regulator_curvature_tendsto_of_real_tilted` (under complex-disc nonvanishing on `Metric.ball 0 r`,
       when `tiltedUnitAverage (R k) (Q k)` is real on `(-r, r)`, direct pointwise convergence of
       `vacuumEnergyDensity (R k) (Q k) (V k)` on `(-δ, δ)` implies convergence of its curvatures at `0`).

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_20

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction
open YM.Lattice (Side)
open YM.QCD (su)
open YM.QCD.Lat (Grid)
open YM.Wilson (prior)
open YM.Massive (Regulator)
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_10 (tiltedZ tiltedUnitAverage)
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_12 (vacuumEnergyDensity firstMoment secondMoment
  branch_vacuumEnergyDensity_derivatives_zero)

/-! ## 1. Finite-measure normalized-tilt countermodels -/

section Countermodels

/-- Complex-extended characteristic function of the symmetric 3-point measure
`(1 - p) δ_0 + (p / 2)(δ_a + δ_{-a})` on `ℝ` (a positive probability measure when `0 ≤ p ≤ 1`). -/
noncomputable def threePointG (p a : ℝ) (z : ℂ) : ℂ :=
  ((1 - p : ℝ) : ℂ) +
    ((p / 2 : ℝ) : ℂ) *
      (Complex.exp (Complex.I * z * (a : ℂ)) + Complex.exp (Complex.I * z * (-(a : ℝ) : ℂ)))

/-- Principal-branch energy density `-(Complex.log (threePointG p a t) / (V : ℂ))` for the
3-point tilt (positive probability measure when `0 ≤ p ≤ 1`; physical volume `0 < V`; totalized
via `Complex.log 0 = 0` and `z / 0 = 0` otherwise). -/
noncomputable def threePointE (p a V : ℝ) (t : ℝ) : ℂ :=
  -(Complex.log (threePointG p a (t : ℂ)) / (V : ℂ))

/-- Closed-form cosine evaluation: `threePointG p a z = (1 - p) + p * cos(a * z)` for all `z : ℂ`. -/
theorem threePointG_eq_cos (p a : ℝ) (z : ℂ) :
    threePointG p a z = ((1 - p : ℝ) : ℂ) + (p : ℂ) * Complex.cos ((a : ℂ) * z) := by
  unfold threePointG
  rw [Complex.cos]
  have h1 : Complex.I * z * (a : ℂ) = (a : ℂ) * z * Complex.I := by ring
  have h2 : Complex.I * z * (-(a : ℝ) : ℂ) = -((a : ℂ) * z) * Complex.I := by ring
  rw [h1, h2]
  push_cast
  ring

/-- Real-axis evaluation: `threePointG p a (t : ℂ) = ((1 - p + p * Real.cos (a * t) : ℝ) : ℂ)`. -/
theorem threePointG_ofReal (p a t : ℝ) :
    threePointG p a (t : ℂ) = ((1 - p + p * Real.cos (a * t) : ℝ) : ℂ) := by
  rw [threePointG_eq_cos]
  have hcos : Complex.cos ((a : ℂ) * (t : ℂ)) = (Real.cos (a * t) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_cos]
  rw [hcos]
  push_cast
  ring

/-- Global positivity on `ℝ` when `0 ≤ p` and `p < 1 / 2`:
`0 < 1 - 2 * p ≤ 1 - p + p * Real.cos (a * t) ≤ 1`, placing `threePointG p a t` in `Complex.slitPlane`. -/
theorem threePointG_bounds_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) (a t : ℝ) :
    0 < 1 - 2 * p ∧
    1 - 2 * p ≤ 1 - p + p * Real.cos (a * t) ∧
    1 - p + p * Real.cos (a * t) ≤ 1 ∧
    threePointG p a (t : ℂ) ∈ Complex.slitPlane := by
  have hcos_lo : -1 ≤ Real.cos (a * t) := Real.neg_one_le_cos (a * t)
  have hcos_hi : Real.cos (a * t) ≤ 1 := Real.cos_le_one (a * t)
  have hpos : 0 < 1 - 2 * p := by linarith
  have hlo : 1 - 2 * p ≤ 1 - p + p * Real.cos (a * t) := by nlinarith
  have hhi : 1 - p + p * Real.cos (a * t) ≤ 1 := by nlinarith
  have hslit : threePointG p a (t : ℂ) ∈ Complex.slitPlane := by
    rw [threePointG_ofReal, Complex.mem_slitPlane_iff]
    left
    rw [Complex.ofReal_re]
    linarith
  exact ⟨hpos, hlo, hhi, hslit⟩

/-- Global uniform bound on all of `ℝ` for `threePointE p a V`:
for `0 ≤ p < 1/2`, `0 < V`, and every `t : ℝ`, `‖threePointE p a V t‖ ≤ 2 * p / (V * (1 - 2 * p))`. -/
theorem norm_threePointE_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) (a : ℝ) {V : ℝ} (hV : 0 < V)
    (t : ℝ) :
    ‖threePointE p a V t‖ ≤ 2 * p / (V * (1 - 2 * p)) := by
  obtain ⟨hpos, hlo, hhi, _⟩ := threePointG_bounds_real hp0 hp1 a t
  set x : ℝ := 1 - p + p * Real.cos (a * t)
  have hxpos : 0 < x := lt_of_lt_of_le hpos hlo
  have hlog_eq : Complex.log (threePointG p a (t : ℂ)) = (Real.log x : ℂ) := by
    rw [threePointG_ofReal, Complex.ofReal_log hxpos.le]
  have hE : threePointE p a V t = ((-Real.log x / V : ℝ) : ℂ) := by
    unfold threePointE
    rw [hlog_eq]
    push_cast
    ring
  rw [hE, Complex.norm_real, Real.norm_eq_abs]
  have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hhi
  have hnonneg : 0 ≤ -Real.log x / V := div_nonneg (neg_nonneg.mpr hlog_nonpos) hV.le
  rw [abs_of_nonneg hnonneg]
  have hneg_log_le : -Real.log x ≤ 2 * p / (1 - 2 * p) := by
    have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hxpos
    have h1 : -Real.log x = Real.log x⁻¹ := (Real.log_inv x).symm
    have h2 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos hinv_pos
    have h3 : x⁻¹ ≤ (1 - 2 * p)⁻¹ := inv_anti₀ hpos hlo
    have h4 : (1 - 2 * p)⁻¹ - 1 = 2 * p / (1 - 2 * p) := by
      field_simp [hpos.ne']
      ring
    linarith
  have hdiv : -Real.log x / V ≤ (2 * p / (1 - 2 * p)) / V :=
    div_le_div_of_nonneg_right hneg_log_le hV.le
  calc -Real.log x / V ≤ (2 * p / (1 - 2 * p)) / V := hdiv
    _ = 2 * p / (V * (1 - 2 * p)) := by rw [div_div, mul_comm (1 - 2 * p) V]

/-- Exact first and second derivatives at `0` for `threePointE p a V`:
under `0 ≤ p < 1/2` and `0 < V`, `E'(0) = 0` and `E''(0) = p * a^2 / V`. -/
theorem iteratedDeriv_two_threePointE_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1 / 2)
    (a : ℝ) {V : ℝ} (hV : 0 < V) :
    HasDerivAt (threePointE p a V) 0 0 ∧
    HasDerivAt (deriv (threePointE p a V)) (((p * a ^ 2 / V : ℝ) : ℂ)) 0 ∧
    iteratedDeriv 2 (threePointE p a V) 0 = (((p * a ^ 2 / V : ℝ) : ℂ)) := by
  let g : ℝ → ℝ := fun t => 1 - p + p * Real.cos (a * t)
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t =>
    lt_of_lt_of_le (threePointG_bounds_real hp0 hp1 a t).1 (threePointG_bounds_real hp0 hp1 a t).2.1
  have hE_eq : threePointE p a V = fun t : ℝ => ((-(Real.log (g t) / V) : ℝ) : ℂ) := by
    funext t
    unfold threePointE
    rw [threePointG_ofReal, show 1 - p + p * Real.cos (a * t) = g t from rfl,
      ← Complex.ofReal_log (hg_pos t).le]
    push_cast
    ring
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(p * a * Real.sin (a * t))) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (a * s)) (-Real.sin (a * t) * a) t :=
      h1.cos
    have h3 : HasDerivAt (fun s : ℝ => p * Real.cos (a * s)) (p * (-Real.sin (a * t) * a)) t :=
      h2.const_mul p
    have h4 := h3.const_add (1 - p)
    exact h4.congr_deriv (by ring)
  have hlog_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => -(Real.log (g s) / V))
        ((p * a * Real.sin (a * t)) / (V * g t)) t := fun t => by
    have h1 := (hg_deriv t).log (hg_pos t).ne'
    have h2 := (h1.div_const V).neg
    refine h2.congr_deriv ?_
    field_simp [hV.ne', (hg_pos t).ne']
  have h1_real : HasDerivAt (fun s : ℝ => -(Real.log (g s) / V)) 0 0 := by
    simpa [g] using hlog_deriv 0
  have h1 : HasDerivAt (threePointE p a V) 0 0 := by
    rw [hE_eq]
    simpa using h1_real.ofReal_comp
  have hderiv_eq : deriv (threePointE p a V) =
      fun t : ℝ => (((p * a * Real.sin (a * t)) / (V * g t) : ℝ) : ℂ) := by
    funext t
    rw [hE_eq]
    exact (hlog_deriv t).ofReal_comp.deriv
  have hnum_deriv : HasDerivAt (fun t : ℝ => p * a * Real.sin (a * t)) (p * a ^ 2) 0 := by
    have h1' : HasDerivAt (fun s : ℝ => a * s) a 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    have h2' : HasDerivAt (fun s : ℝ => Real.sin (a * s)) (Real.cos (a * 0) * a) 0 := h1'.sin
    have h3' := h2'.const_mul (p * a)
    refine h3'.congr_deriv ?_
    simp [mul_zero, Real.cos_zero]
    ring
  have hden_deriv : HasDerivAt (fun t : ℝ => V * g t) 0 0 := by
    simpa [mul_zero, Real.sin_zero] using (hg_deriv 0).const_mul V
  have hg0 : g 0 = 1 := by simp [g]
  have hq_real :
      HasDerivAt (fun t : ℝ => (p * a * Real.sin (a * t)) / (V * g t)) (p * a ^ 2 / V) 0 := by
    have hq := hnum_deriv.div hden_deriv (by rw [hg0, mul_one]; exact hV.ne')
    refine hq.congr_deriv ?_
    simp only [mul_zero, Real.sin_zero, sub_zero, hg0, mul_one]
    field_simp [hV.ne']
  have h2 : HasDerivAt (deriv (threePointE p a V)) (((p * a ^ 2 / V : ℝ) : ℂ)) 0 := by
    rw [hderiv_eq]
    exact hq_real.ofReal_comp
  have hiter : iteratedDeriv 2 (threePointE p a V) 0 = (((p * a ^ 2 / V : ℝ) : ℂ)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact h2.deriv
  exact ⟨h1, h2, hiter⟩

/-- **Countermodel 1 (Strict finite jump under global uniform convergence on `ℝ`):**
For any `c > 0`, take `p_k = 1 / (k + 4)`, `a_k = √(c * (k + 4))`, and `V = 1`. The energy
densities `E_k` of these three-point measures converge uniformly to `0` on `ℝ`, yet each has
curvature `c ≠ 0` at `0`. -/
theorem countermodel_constant_jump {c : ℝ} (hc : 0 < c) :
    let E : ℕ → ℝ → ℂ := fun k =>
      threePointE (1 / ((k : ℝ) + 4)) (Real.sqrt (c * ((k : ℝ) + 4))) 1
    TendstoUniformly E (fun _ : ℝ => (0 : ℂ)) atTop ∧
    (∀ k : ℕ, iteratedDeriv 2 (E k) 0 = (c : ℂ)) ∧
    ¬ Tendsto (fun k : ℕ => iteratedDeriv 2 (E k) 0) atTop
        (𝓝 (iteratedDeriv 2 (fun _ : ℝ => (0 : ℂ)) 0)) := by
  intro E
  have hp0 : ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((k : ℝ) + 4) := fun k => by positivity
  have hp1 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 4) < 1 / 2 := fun k => by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hunif : TendstoUniformly E (fun _ : ℝ => (0 : ℂ)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk t => ?_⟩
    rw [dist_eq_norm, zero_sub, norm_neg]
    have hle := norm_threePointE_le (hp0 k) (hp1 k) (Real.sqrt (c * ((k : ℝ) + 4))) one_pos t
    have hk4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h12 : (1 : ℝ) / 2 ≤ 1 - 2 * (1 / ((k : ℝ) + 4)) := by
      have : 2 * (1 / ((k : ℝ) + 4)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hbound : 2 * (1 / ((k : ℝ) + 4)) / (1 * (1 - 2 * (1 / ((k : ℝ) + 4)))) ≤
        4 / ((k : ℝ) + 4) := by
      rw [one_mul, div_le_div_iff₀ (by linarith) (by positivity)]
      have hmul : 2 * (1 / ((k : ℝ) + 4)) * ((k : ℝ) + 4) = 2 := by field_simp
      nlinarith
    have hlt : 4 / ((k : ℝ) + 4) < ε := by
      have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h4k : 4 / ε < (k : ℝ) + 4 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hε).mp h4k
        linarith)
    exact lt_of_le_of_lt (hle.trans hbound) hlt
  have hcurv : ∀ k : ℕ, iteratedDeriv 2 (E k) 0 = (c : ℂ) := fun k => by
    have h := (iteratedDeriv_two_threePointE_zero (hp0 k) (hp1 k)
      (Real.sqrt (c * ((k : ℝ) + 4))) one_pos).2.2
    rw [h]
    congr 1
    rw [Real.sq_sqrt (by positivity), div_one]
    field_simp
  have hnot : ¬ Tendsto (fun k : ℕ => iteratedDeriv 2 (E k) 0) atTop
      (𝓝 (iteratedDeriv 2 (fun _ : ℝ => (0 : ℂ)) 0)) := by
    intro hlim
    have h0 : iteratedDeriv 2 (fun _ : ℝ => (0 : ℂ)) 0 = 0 := by simp
    rw [h0] at hlim
    have hlim' : Tendsto (fun _ : ℕ => (c : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa [hcurv] using hlim
    have hceq : (c : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim'
    exact hc.ne' (Complex.ofReal_eq_zero.mp hceq)
  exact ⟨hunif, hcurv, hnot⟩

/-- **Countermodel 2 (Divergent curvature under global uniform convergence on `ℝ`):**
For `p_k = 1 / (k + 3)`, `a_k = k + 3`, and `V = 1`, the energy densities `E_k` of the three-point
measures converge uniformly to `0` on `ℝ`, yet `(iteratedDeriv 2 (E_k) 0).re = k + 3 → +∞`. -/
theorem countermodel_divergent_curvature :
    let E : ℕ → ℝ → ℂ := fun k =>
      threePointE (1 / ((k : ℝ) + 3)) ((k : ℝ) + 3) 1
    TendstoUniformly E (fun _ : ℝ => (0 : ℂ)) atTop ∧
    (∀ k : ℕ, iteratedDeriv 2 (E k) 0 = (((k : ℝ) + 3 : ℝ) : ℂ)) ∧
    Tendsto (fun k : ℕ => (iteratedDeriv 2 (E k) 0).re) atTop atTop := by
  intro E
  have hp0 : ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((k : ℝ) + 3) := fun k => by positivity
  have hp1 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 3) < 1 / 2 := fun k => by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hunif : TendstoUniformly E (fun _ : ℝ => (0 : ℂ)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (6 / ε)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk t => ?_⟩
    rw [dist_eq_norm, zero_sub, norm_neg]
    have hle := norm_threePointE_le (hp0 k) (hp1 k) ((k : ℝ) + 3) one_pos t
    have h13 : (1 : ℝ) / 3 ≤ 1 - 2 * (1 / ((k : ℝ) + 3)) := by
      have : 2 * (1 / ((k : ℝ) + 3)) ≤ 2 / 3 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hbound : 2 * (1 / ((k : ℝ) + 3)) / (1 * (1 - 2 * (1 / ((k : ℝ) + 3)))) ≤
        6 / ((k : ℝ) + 3) := by
      rw [one_mul, div_le_div_iff₀ (by linarith) (by positivity)]
      have hmul : 2 * (1 / ((k : ℝ) + 3)) * ((k : ℝ) + 3) = 2 := by field_simp
      nlinarith
    have hlt : 6 / ((k : ℝ) + 3) < ε := by
      have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h6k : 6 / ε < (k : ℝ) + 3 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have := (div_lt_iff₀ hε).mp h6k
        linarith)
    exact lt_of_le_of_lt (hle.trans hbound) hlt
  have hcurv : ∀ k : ℕ, iteratedDeriv 2 (E k) 0 = (((k : ℝ) + 3 : ℝ) : ℂ) := fun k => by
    have h := (iteratedDeriv_two_threePointE_zero (hp0 k) (hp1 k) ((k : ℝ) + 3) one_pos).2.2
    rw [h]
    congr 1
    field_simp
  have hdiv : Tendsto (fun k : ℕ => (iteratedDeriv 2 (E k) 0).re) atTop atTop := by
    have hre : (fun k : ℕ => (iteratedDeriv 2 (E k) 0).re) = fun k : ℕ => (k : ℝ) + 3 := by
      funext k; rw [hcurv k, Complex.ofReal_re]
    rw [hre]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact ⟨hunif, hcurv, hdiv⟩

/-- **Countermodel 3 (Oscillating curvature under global uniform convergence on `ℝ`):**
Take `δ_0` for even `k` and the three-point measure from Countermodel 1 with `c = 1` for odd `k`,
at unit volume. The energy densities `E_k` converge uniformly to `0` on `ℝ`, yet their curvatures
at `0` alternate between `0` and `1` and have no limit in `ℂ`. -/
theorem countermodel_oscillating_curvature :
    let E : ℕ → ℝ → ℂ := fun k =>
      if Even k then threePointE 0 0 1
      else threePointE (1 / ((k : ℝ) + 4)) (Real.sqrt ((k : ℝ) + 4)) 1
    TendstoUniformly E (fun _ : ℝ => (0 : ℂ)) atTop ∧
    (∀ m : ℕ, iteratedDeriv 2 (E (2 * m)) 0 = 0) ∧
    (∀ m : ℕ, iteratedDeriv 2 (E (2 * m + 1)) 0 = 1) ∧
    ¬ ∃ L : ℂ, Tendsto (fun k : ℕ => iteratedDeriv 2 (E k) 0) atTop (𝓝 L) := by
  intro E
  obtain ⟨hunif1, hcurv1, _⟩ := countermodel_constant_jump one_pos
  have heven_zero : threePointE 0 0 1 = fun _ : ℝ => (0 : ℂ) := by
    funext t
    simp [threePointE, threePointG_ofReal]
  have hunif : TendstoUniformly E (fun _ : ℝ => (0 : ℂ)) atTop := by
    rw [Metric.tendstoUniformly_iff] at hunif1 ⊢
    intro ε hε
    filter_upwards [hunif1 ε hε] with k hk t
    by_cases he : Even k
    · simp [E, he, heven_zero, hε]
    · simpa [E, he] using hk t
  have heven_c : ∀ m : ℕ, iteratedDeriv 2 (E (2 * m)) 0 = 0 := fun m => by
    have he : Even (2 * m) := ⟨m, by ring⟩
    simp [E, he, heven_zero]
  have hodd_c : ∀ m : ℕ, iteratedDeriv 2 (E (2 * m + 1)) 0 = 1 := fun m => by
    have ho : ¬ Even (2 * m + 1) := by rintro ⟨r, hr⟩; omega
    have h := hcurv1 (2 * m + 1)
    simpa [E, ho] using h
  have hno : ¬ ∃ L : ℂ, Tendsto (fun k : ℕ => iteratedDeriv 2 (E k) 0) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
    have h2m1 : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
    have hL0 : L = 0 := by
      have hsub := hL.comp h2m
      have hsub' : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 L) := by
        simpa [Function.comp_def, heven_c] using hsub
      exact tendsto_nhds_unique hsub' tendsto_const_nhds
    have hL1 : L = 1 := by
      have hsub := hL.comp h2m1
      have hsub' : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 L) := by
        simpa [Function.comp_def, hodd_c] using hsub
      exact tendsto_nhds_unique hsub' tendsto_const_nhds
    rw [hL0] at hL1
    exact zero_ne_one hL1
  exact ⟨hunif, heven_c, hodd_c, hno⟩

/-- **Why the complex-disc hypotheses fail in `countermodel_constant_jump`:**
For any `c > 0` and any radius `r > 0`, the complex extensions
`G_k(z) = threePointG (1 / (k + 4)) (√(c * (k + 4))) z` both (1) acquire complex zeros inside
`Metric.ball 0 r` for all sufficiently large `k`, and (2) blow up at `z = i * (r / 2) ∈ Metric.ball 0 r`. -/
theorem countermodel_complex_disc_failure {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    let G : ℕ → ℂ → ℂ := fun k =>
      threePointG (1 / ((k : ℝ) + 4)) (Real.sqrt (c * ((k : ℝ) + 4)))
    (∃ N : ℕ, ∀ k ≥ N, ∃ z ∈ Metric.ball (0 : ℂ) r, G k z = 0) ∧
    Tendsto (fun k : ℕ => (G k (Complex.I * ((r / 2 : ℝ) : ℂ))).re) atTop atTop := by
  intro G
  constructor
  · have hpos_r : 0 < r * Real.sqrt c := mul_pos hr (Real.sqrt_pos.mpr hc)
    obtain ⟨N, hN⟩ := exists_nat_gt (((Real.pi + 4) / (r * Real.sqrt c)) ^ 4)
    refine ⟨max N 1, fun k hk => ?_⟩
    set K : ℝ := (k : ℝ) + 4
    have hK_pos : 0 < K := by positivity
    set A : ℝ := K - 1
    have hA_gt1 : 1 < A := by dsimp only [A, K]; linarith [Nat.cast_nonneg (α := ℝ) k]
    set v : ℝ := Real.log (A + Real.sqrt (A ^ 2 - 1))
    set a : ℝ := Real.sqrt (c * K)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (mul_pos hc hK_pos)
    let z : ℂ := ((Real.pi : ℂ) + (v : ℂ) * Complex.I) / (a : ℂ)
    have hcosh_v : Real.cosh v = A := by
      have harg_pos : 0 < A + Real.sqrt (A ^ 2 - 1) := by positivity
      have hinv : (A + Real.sqrt (A ^ 2 - 1))⁻¹ = A - Real.sqrt (A ^ 2 - 1) := by
        have hsq : (A + Real.sqrt (A ^ 2 - 1)) * (A - Real.sqrt (A ^ 2 - 1)) = 1 := by
          have h0 : 0 ≤ A ^ 2 - 1 := by nlinarith
          nlinarith [Real.sq_sqrt h0]
        exact inv_eq_of_mul_eq_one_right hsq
      rw [Real.cosh_eq, Real.exp_log harg_pos, Real.exp_neg, Real.exp_log harg_pos, hinv]
      ring
    have hGz : G k z = 0 := by
      dsimp only [G]
      rw [threePointG_eq_cos]
      have haz : (a : ℂ) * z = (Real.pi : ℂ) + (v : ℂ) * Complex.I := by
        dsimp only [z]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha_pos.ne')
      rw [haz, Complex.cos_add, Complex.cos_pi, Complex.sin_pi, zero_mul, sub_zero, neg_one_mul,
        Complex.cos_mul_I, ← Complex.ofReal_cosh, hcosh_v]
      dsimp only [A, K]
      push_cast
      have hK_ne : ((k : ℂ) + 4) ≠ 0 := by
        rw [show ((k : ℂ) + 4) = (((k : ℝ) + 4 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr hK_pos.ne'
      field_simp [hK_ne]
      ring
    have hv_nonneg : 0 ≤ v := Real.log_nonneg (by linarith [Real.sqrt_nonneg (A ^ 2 - 1)])
    have hv_le : v ≤ 4 * K ^ ((1 : ℝ) / 4) := by
      have harg_le : A + Real.sqrt (A ^ 2 - 1) ≤ 2 * K := by
        have hsq : Real.sqrt (A ^ 2 - 1) ≤ A := by
          rw [Real.sqrt_le_iff]
          exact ⟨by linarith, by nlinarith⟩
        dsimp only [A]; linarith
      have hlog_2K : Real.log (2 * K) = Real.log 2 + 4 * Real.log (K ^ ((1 : ℝ) / 4)) := by
        rw [Real.log_mul (by norm_num) hK_pos.ne', Real.log_rpow hK_pos]
        ring
      have hlog2_le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have hlog3 : Real.log (K ^ ((1 : ℝ) / 4)) ≤ K ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hK_pos _)
      calc v ≤ Real.log (2 * K) := Real.log_le_log (by positivity) harg_le
        _ = Real.log 2 + 4 * Real.log (K ^ ((1 : ℝ) / 4)) := hlog_2K
        _ ≤ 1 + 4 * (K ^ ((1 : ℝ) / 4) - 1) := by linarith
        _ ≤ 4 * K ^ ((1 : ℝ) / 4) := by linarith
    have hz_norm : ‖z‖ < r := by
      have hnum : ‖(Real.pi : ℂ) + (v : ℂ) * Complex.I‖ ≤ Real.pi + v := by
        calc ‖(Real.pi : ℂ) + (v : ℂ) * Complex.I‖
            ≤ ‖(Real.pi : ℂ)‖ + ‖(v : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = Real.pi + v := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv_nonneg, Complex.norm_I, mul_one]
      have hz_eq : ‖z‖ = ‖(Real.pi : ℂ) + (v : ℂ) * Complex.I‖ / a := by
        dsimp only [z]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
      rw [hz_eq, div_lt_iff₀ ha_pos]
      have ha_eq : a = Real.sqrt c * K ^ ((1 : ℝ) / 2) := by
        dsimp only [a]
        rw [Real.sqrt_mul hc.le, Real.sqrt_eq_rpow K]
      have hK_ge1 : 1 ≤ K ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow (by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
      have hK_half : K ^ ((1 : ℝ) / 2) = K ^ ((1 : ℝ) / 4) * K ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_add hK_pos]; norm_num
      have hK_gt : (Real.pi + 4) / (r * Real.sqrt c) < K ^ ((1 : ℝ) / 4) := by
        have hNk : (N : ℝ) < K := by
          have : N ≤ k := le_trans (le_max_left N 1) hk
          have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          dsimp only [K]; linarith
        have hpow : ((Real.pi + 4) / (r * Real.sqrt c)) ^ 4 < K := lt_trans hN hNk
        have hrhs : (K ^ ((1 : ℝ) / 4)) ^ 4 = K := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]; norm_num
        by_contra hle
        push Not at hle
        have := pow_le_pow_left₀ (Real.rpow_nonneg hK_pos.le _) hle 4
        rw [hrhs] at this
        linarith
      have hstep : Real.pi + 4 < r * Real.sqrt c * K ^ ((1 : ℝ) / 4) := by
        have := (div_lt_iff₀ hpos_r).mp hK_gt
        linarith
      have hstep2 : (Real.pi + 4) * K ^ ((1 : ℝ) / 4) < r * (Real.sqrt c * K ^ ((1 : ℝ) / 2)) := by
        rw [hK_half]
        have := mul_lt_mul_of_pos_right hstep (Real.rpow_pos_of_pos hK_pos ((1 : ℝ) / 4))
        linarith
      calc ‖(Real.pi : ℂ) + (v : ℂ) * Complex.I‖
          ≤ Real.pi + v := hnum
        _ ≤ Real.pi + 4 * K ^ ((1 : ℝ) / 4) := by linarith
        _ ≤ (Real.pi + 4) * K ^ ((1 : ℝ) / 4) := by nlinarith [Real.pi_pos]
        _ < r * (Real.sqrt c * K ^ ((1 : ℝ) / 2)) := hstep2
        _ = r * a := by rw [← ha_eq]
    exact ⟨z, by simpa [Metric.mem_ball, dist_zero_right] using hz_norm, hGz⟩
  · have hre_eq : ∀ k : ℕ,
        (G k (Complex.I * ((r / 2 : ℝ) : ℂ))).re =
          1 - 1 / ((k : ℝ) + 4) +
            (1 / ((k : ℝ) + 4)) * Real.cosh (Real.sqrt (c * ((k : ℝ) + 4)) * (r / 2)) := fun k => by
      dsimp only [G]
      rw [threePointG_eq_cos]
      have harg :
          (Real.sqrt (c * ((k : ℝ) + 4)) : ℂ) * (Complex.I * ((r / 2 : ℝ) : ℂ)) =
            ((Real.sqrt (c * ((k : ℝ) + 4)) * (r / 2) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.cos_mul_I, ← Complex.ofReal_cosh]
      norm_cast
    simp_rw [hre_eq]
    have hlower : ∀ k : ℕ,
        ((c ^ 2 * (r / 2) ^ 4 / 48 : ℝ) * ((k : ℝ) + 4)) ≤
          1 - 1 / ((k : ℝ) + 4) +
            (1 / ((k : ℝ) + 4)) * Real.cosh (Real.sqrt (c * ((k : ℝ) + 4)) * (r / 2)) := fun k => by
      set K : ℝ := (k : ℝ) + 4
      set u : ℝ := Real.sqrt (c * K) * (r / 2)
      have hu : 0 ≤ u := by positivity
      have hexp : u ^ 4 / 24 ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg hu 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        have h0 : 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
        norm_num at hsum
        linarith
      have hcosh : u ^ 4 / 48 ≤ Real.cosh u := by
        rw [Real.cosh_eq]
        have hneg : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
        linarith
      have hu4 : u ^ 4 = c ^ 2 * K ^ 2 * (r / 2) ^ 4 := by
        dsimp only [u]
        rw [mul_pow, show (Real.sqrt (c * K)) ^ 4 = ((Real.sqrt (c * K)) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]
        ring
      have h1 : 0 ≤ 1 - 1 / K := by
        have : 1 / K ≤ 1 := div_le_one_of_le₀
          (by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        linarith
      have h2 : (1 / K) * (u ^ 4 / 48) = (c ^ 2 * (r / 2) ^ 4 / 48) * K := by
        rw [hu4]; field_simp
      have h3 : (1 / K) * (u ^ 4 / 48) ≤ (1 / K) * Real.cosh u :=
        mul_le_mul_of_nonneg_left hcosh (by positivity)
      linarith
    have hlin : Tendsto (fun k : ℕ => (c ^ 2 * (r / 2) ^ 4 / 48 : ℝ) * ((k : ℝ) + 4)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity)
    exact tendsto_atTop_mono hlower hlin

/-- **For zero-free entire tilts the curvature can differ from that of the limit.**
For `c > 0`, `G_k(z) = exp((c / (k + 1)^2) * (cos((k + 1) * z) - 1))` is entire and zero-free
on all of `ℂ`, with entire `E_k(z) = (c / (k + 1)^2) * (1 - cos((k + 1) * z))` satisfying
`Complex.exp (-E_k z) = G_k z` and `E_k(t) → 0` uniformly on all of `ℝ`, yet
`iteratedDeriv 2 (fun t : ℝ => E_k (t : ℂ)) 0 = (c : ℂ) ≠ 0` for all `k`. -/
theorem countermodel_zero_free_unbounded {c : ℝ} (hc : 0 < c) :
    let G : ℕ → ℂ → ℂ := fun k z =>
      Complex.exp (((c / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
        (Complex.cos ((((k : ℝ) + 1 : ℝ) : ℂ) * z) - 1))
    let E : ℕ → ℂ → ℂ := fun k z =>
      ((c / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) * (1 - Complex.cos ((((k : ℝ) + 1 : ℝ) : ℂ) * z))
    (∀ k : ℕ, Differentiable ℂ (G k) ∧ Differentiable ℂ (E k) ∧
      (∀ z : ℂ, G k z ≠ 0) ∧ (∀ z : ℂ, Complex.exp (-(E k z)) = G k z) ∧ E k 0 = 0) ∧
    TendstoUniformly (fun k (t : ℝ) => E k (t : ℂ)) (fun _ : ℝ => (0 : ℂ)) atTop ∧
    (∀ k : ℕ, iteratedDeriv 2 (fun t : ℝ => E k (t : ℂ)) 0 = (c : ℂ)) := by
  intro G E
  refine ⟨fun k => ?_, ?_, fun k => ?_⟩
  · have hE_diff : Differentiable ℂ (E k) := by dsimp only [E]; fun_prop
    have hG_diff : Differentiable ℂ (G k) := by dsimp only [G]; fun_prop
    refine ⟨hG_diff, hE_diff, fun z => Complex.exp_ne_zero _, fun z => ?_, ?_⟩
    · dsimp only [E, G]; congr 1; ring
    · dsimp only [E]; simp
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (2 * c / ε))
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk t => ?_⟩
    rw [dist_eq_norm, zero_sub, norm_neg]
    have hE_real : E k (t : ℂ) =
        (((c / ((k : ℝ) + 1) ^ 2) * (1 - Real.cos (((k : ℝ) + 1) * t)) : ℝ) : ℂ) := by
      dsimp only [E]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
      push_cast; rfl
    rw [hE_real, Complex.norm_real, Real.norm_eq_abs]
    have h1 : 0 ≤ 1 - Real.cos (((k : ℝ) + 1) * t) := by
      linarith [Real.cos_le_one (((k : ℝ) + 1) * t)]
    have h2 : 1 - Real.cos (((k : ℝ) + 1) * t) ≤ 2 := by
      linarith [Real.neg_one_le_cos (((k : ℝ) + 1) * t)]
    rw [abs_of_nonneg (mul_nonneg (by positivity) h1)]
    have hle : (c / ((k : ℝ) + 1) ^ 2) * (1 - Real.cos (((k : ℝ) + 1) * t)) ≤
        2 * c / ((k : ℝ) + 1) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c / ((k : ℝ) + 1) ^ 2 by positivity)
      have hring : c / ((k : ℝ) + 1) ^ 2 * 2 = 2 * c / ((k : ℝ) + 1) ^ 2 := by ring
      linarith
    have hkN : Real.sqrt (2 * c / ε) < (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hsq : 2 * c / ε < ((k : ℝ) + 1) ^ 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * c / ε)]) hkN
      rwa [Real.sq_sqrt (by positivity)] at this
    have hlt : 2 * c / ((k : ℝ) + 1) ^ 2 < ε :=
      (div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp hsq; linarith)
    exact lt_of_le_of_lt hle hlt
  · have hE_real : (fun t : ℝ => E k (t : ℂ)) =
        fun t : ℝ => (((c / ((k : ℝ) + 1) ^ 2) * (1 - Real.cos (((k : ℝ) + 1) * t)) : ℝ) : ℂ) := by
      funext t
      dsimp only [E]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]
      push_cast; rfl
    rw [hE_real]
    set a : ℝ := (k : ℝ) + 1
    have hd1 : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => (c / a ^ 2) * (1 - Real.cos (a * s)))
          ((c / a) * Real.sin (a * t)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
      have h2 := ((h1.cos).const_sub 1).const_mul (c / a ^ 2)
      refine h2.congr_deriv ?_
      have ha : a ≠ 0 := by positivity
      field_simp [ha]
    have hderiv_eq : deriv (fun t : ℝ => (((c / a ^ 2) * (1 - Real.cos (a * t)) : ℝ) : ℂ)) =
        fun t : ℝ => (((c / a) * Real.sin (a * t) : ℝ) : ℂ) := by
      funext t
      exact (hd1 t).ofReal_comp.deriv
    have hd2 : HasDerivAt (fun t : ℝ => (c / a) * Real.sin (a * t)) c 0 := by
      have h1 : HasDerivAt (fun s : ℝ => a * s) a 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
      have h2 := (h1.sin).const_mul (c / a)
      refine h2.congr_deriv ?_
      have ha : a ≠ 0 := by positivity
      simp only [mul_zero, Real.cos_zero, one_mul]
      field_simp [ha]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq]
    exact hd2.ofReal_comp.deriv

/-- **The curvature can differ from that of the limit even with an exponential bound on each disk.**
3-point positive probability measures with `V_k = (k + 4)^3`, `p_k = 1 / (k + 4)`, `a_k = (k + 4)^2`
satisfy `‖G_k z‖ ≤ Real.exp ((r + 1) * V_k)` on `Metric.ball 0 r` for every `r > 0` and
`E_k → 0` uniformly on `ℝ`, yet `iteratedDeriv 2 (E_k) 0 = 1 ≠ 0` for all `k`. -/
theorem countermodel_bounded_not_zerofree :
    let V : ℕ → ℝ := fun k => ((k : ℝ) + 4) ^ 3
    let G : ℕ → ℂ → ℂ := fun k => threePointG (1 / ((k : ℝ) + 4)) (((k : ℝ) + 4) ^ 2)
    let E : ℕ → ℝ → ℂ := fun k => threePointE (1 / ((k : ℝ) + 4)) (((k : ℝ) + 4) ^ 2) (V k)
    (∀ k : ℕ, 0 < V k ∧ G k 0 = 1) ∧
    (∀ r : ℝ, 0 < r → ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      ‖G k z‖ ≤ Real.exp ((r + 1) * V k)) ∧
    TendstoUniformly E (fun _ : ℝ => (0 : ℂ)) atTop ∧
    (∀ k : ℕ, iteratedDeriv 2 (E k) 0 = 1) := by
  intro V G E
  have hp0 : ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((k : ℝ) + 4) := fun k => by positivity
  have hp1 : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 4) < 1 / 2 := fun k => by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨fun k => ⟨by dsimp only [V]; positivity, by simp [G, threePointG_eq_cos]⟩, ?_, ?_, fun k => ?_⟩
  · intro r hr k z hz
    set K : ℝ := (k : ℝ) + 4
    have hK4 : 4 ≤ K := by dsimp only [K]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hz_norm : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hcos_le : ‖Complex.cos ((K ^ 2 : ℂ) * z)‖ ≤ Real.exp (K ^ 2 * r) := by
      rw [Complex.cos]
      have h1 : ‖Complex.exp ((K ^ 2 : ℂ) * z * Complex.I)‖ ≤ Real.exp (K ^ 2 * r) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        calc ((K ^ 2 : ℂ) * z * Complex.I).re
            ≤ ‖(K ^ 2 : ℂ) * z * Complex.I‖ := Complex.re_le_norm _
          _ = K ^ 2 * ‖z‖ := by
              rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_pow, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (by positivity)]
          _ ≤ K ^ 2 * r := mul_le_mul_of_nonneg_left hz_norm.le (by positivity)
      have h2 : ‖Complex.exp (-((K ^ 2 : ℂ) * z) * Complex.I)‖ ≤ Real.exp (K ^ 2 * r) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        calc (-((K ^ 2 : ℂ) * z) * Complex.I).re
            ≤ ‖-((K ^ 2 : ℂ) * z) * Complex.I‖ := Complex.re_le_norm _
          _ = K ^ 2 * ‖z‖ := by
              rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, norm_pow, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos (by positivity)]
          _ ≤ K ^ 2 * r := mul_le_mul_of_nonneg_left hz_norm.le (by positivity)
      calc ‖(Complex.exp ((K ^ 2 : ℂ) * z * Complex.I) +
              Complex.exp (-((K ^ 2 : ℂ) * z) * Complex.I)) / 2‖
          = ‖Complex.exp ((K ^ 2 : ℂ) * z * Complex.I) +
              Complex.exp (-((K ^ 2 : ℂ) * z) * Complex.I)‖ / 2 := by
            rw [norm_div, Complex.norm_ofNat]
        _ ≤ (Real.exp (K ^ 2 * r) + Real.exp (K ^ 2 * r)) / 2 := by
            gcongr; exact (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = Real.exp (K ^ 2 * r) := by ring
    dsimp only [G]
    rw [threePointG_eq_cos]
    have hnorm : ‖((1 - 1 / K : ℝ) : ℂ) + ((1 / K : ℝ) : ℂ) * Complex.cos (((K ^ 2 : ℝ) : ℂ) * z)‖ ≤
        (1 - 1 / K) + (1 / K) * Real.exp (K ^ 2 * r) := by
      have h1K : 0 ≤ 1 - 1 / K := by
        have : 1 / K ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      calc ‖((1 - 1 / K : ℝ) : ℂ) + ((1 / K : ℝ) : ℂ) * Complex.cos (((K ^ 2 : ℝ) : ℂ) * z)‖
          ≤ ‖((1 - 1 / K : ℝ) : ℂ)‖ + ‖((1 / K : ℝ) : ℂ) * Complex.cos (((K ^ 2 : ℝ) : ℂ) * z)‖ :=
            norm_add_le _ _
        _ = (1 - 1 / K) + (1 / K) * ‖Complex.cos ((K ^ 2 : ℂ) * z)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1K, norm_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            push_cast; rfl
        _ ≤ (1 - 1 / K) + (1 / K) * Real.exp (K ^ 2 * r) := by gcongr
    have hexp_ge1 : 1 ≤ Real.exp (K ^ 2 * r) := Real.one_le_exp (by positivity)
    have hle1 : (1 - 1 / K) + (1 / K) * Real.exp (K ^ 2 * r) ≤ Real.exp (K ^ 2 * r) := by
      nlinarith [show (0 : ℝ) ≤ 1 - 1 / K by
        have : 1 / K ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity); linarith]
    have hle2 : K ^ 2 * r ≤ (r + 1) * V k := by
      dsimp only [V]
      have hK1 : 1 ≤ K := by linarith
      have hK3 : K ^ 2 * r ≤ r * K ^ 3 := by
        calc K ^ 2 * r = r * (K ^ 2 * 1) := by ring
          _ ≤ r * (K ^ 2 * K) := by gcongr
          _ = r * K ^ 3 := by ring
      have hK3_pos : 0 ≤ K ^ 3 := by positivity
      nlinarith
    exact hnorm.trans (hle1.trans (Real.exp_le_exp.mpr hle2))
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk t => ?_⟩
    rw [dist_eq_norm, zero_sub, norm_neg]
    have hVpos : 0 < V k := by dsimp only [V]; positivity
    have hle := norm_threePointE_le (hp0 k) (hp1 k) (((k : ℝ) + 4) ^ 2) hVpos t
    have hVge1 : 1 ≤ V k := by
      dsimp only [V]
      have : (1 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact one_le_pow₀ this
    have h12 : (1 : ℝ) / 2 ≤ 1 - 2 * (1 / ((k : ℝ) + 4)) := by
      have : 2 * (1 / ((k : ℝ) + 4)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith
    have hbound : 2 * (1 / ((k : ℝ) + 4)) / (V k * (1 - 2 * (1 / ((k : ℝ) + 4)))) ≤
        4 / ((k : ℝ) + 4) := by
      rw [div_le_div_iff₀ (mul_pos hVpos (by linarith)) (by positivity)]
      have hmul : 2 * (1 / ((k : ℝ) + 4)) * ((k : ℝ) + 4) = 2 := by field_simp
      nlinarith
    have hlt : 4 / ((k : ℝ) + 4) < ε := by
      have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h4k : 4 / ε < (k : ℝ) + 4 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h4k; linarith)
    exact lt_of_le_of_lt (hle.trans hbound) hlt
  · have h := (iteratedDeriv_two_threePointE_zero (hp0 k) (hp1 k)
      (((k : ℝ) + 4) ^ 2) (V := V k) (by dsimp only [V]; positivity)).2.2
    rw [h]
    have h1 : (1 / ((k : ℝ) + 4)) * (((k : ℝ) + 4) ^ 2) ^ 2 / V k = 1 := by
      dsimp only [V]; field_simp
    rw [h1, Complex.ofReal_one]

end Countermodels

/-! ## 2. Complex-disc positive theorems: Cauchy, Vitali, holomorphic log, and Borel–Carathéodory -/

section ComplexDiscTheorems

/-- Real-to-complex `iteratedDeriv` bridge along `ℝ ↪ ℂ`:
if `f : ℂ → ℂ` is complex-differentiable on an open set `U ⊆ ℂ`, then for every `m : ℕ` and
every `t : ℝ` with `(t : ℂ) ∈ U`,
`iteratedDeriv m (fun s : ℝ => f (s : ℂ)) t = iteratedDeriv m f (t : ℂ)`. -/
theorem iteratedDeriv_comp_ofReal {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    ∀ (m : ℕ) (t : ℝ), (t : ℂ) ∈ U →
      iteratedDeriv m (fun s : ℝ => f (s : ℂ)) t = iteratedDeriv m f (t : ℂ) := by
  have hdiff_iter : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) U := fun n => by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ n ihn => simpa only [iteratedDeriv_succ] using ihn.deriv hU
  intro m
  induction m with
  | zero =>
    intro t _
    simp [iteratedDeriv_zero]
  | succ m ih =>
    intro t ht
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hopen_R : IsOpen ((Complex.ofReal : ℝ → ℂ) ⁻¹' U) :=
      hU.preimage Complex.continuous_ofReal
    have hev : iteratedDeriv m (fun s : ℝ => f (s : ℂ)) =ᶠ[𝓝 t]
        fun s : ℝ => iteratedDeriv m f (s : ℂ) := by
      filter_upwards [hopen_R.mem_nhds ht] with s hs
      exact ih s hs
    rw [hev.deriv_eq]
    have hdiff_m : DifferentiableOn ℂ (iteratedDeriv m f) U := hdiff_iter m
    have hda : HasDerivAt (iteratedDeriv m f) (deriv (iteratedDeriv m f) (t : ℂ)) (t : ℂ) :=
      (hdiff_m.differentiableAt (hU.mem_nhds ht)).hasDerivAt
    exact hda.comp_ofReal.deriv

/-- Locally uniform convergence of holomorphic functions on `Metric.ball 0 r` (`r > 0`) implies
holomorphicity of the limit, locally uniform convergence of `iteratedDeriv m` for every `m : ℕ`,
and convergence of all real derivatives at `0`. -/
theorem tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn {r : ℝ} (hr : 0 < r)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball 0 r))
    (hlim : TendstoLocallyUniformlyOn F f atTop (Metric.ball 0 r)) :
    DifferentiableOn ℂ f (Metric.ball 0 r) ∧
    (∀ m : ℕ, TendstoLocallyUniformlyOn (fun k => iteratedDeriv m (F k))
      (iteratedDeriv m f) atTop (Metric.ball 0 r)) ∧
    (∀ m : ℕ, Tendsto (fun k => iteratedDeriv m (fun t : ℝ => F k (t : ℂ)) 0) atTop
      (𝓝 (iteratedDeriv m (fun t : ℝ => f (t : ℂ)) 0))) := by
  have hf : DifferentiableOn ℂ f (Metric.ball 0 r) :=
    hlim.differentiableOn (Eventually.of_forall hF) isOpen_ball
  have hiter : ∀ m : ℕ,
      (∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv m (F k)) (Metric.ball 0 r)) ∧
      TendstoLocallyUniformlyOn (fun k => iteratedDeriv m (F k))
        (iteratedDeriv m f) atTop (Metric.ball 0 r) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun k => ?_, ?_⟩
      · simpa only [iteratedDeriv_zero] using hF k
      · simpa only [iteratedDeriv_zero] using hlim
    | succ m ih =>
      refine ⟨fun k => ?_, ?_⟩
      · rw [iteratedDeriv_succ]
        exact (ih.1 k).deriv isOpen_ball
      · have hderiv := ih.2.deriv (Eventually.of_forall ih.1) isOpen_ball
        simpa only [Function.comp_def, iteratedDeriv_succ] using hderiv
  refine ⟨hf, fun m => (hiter m).2, fun m => ?_⟩
  have h0 : ((0 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_self] using hr
  have hpt := (hiter m).2.tendsto_at h0
  have hFk : ∀ k : ℕ,
      iteratedDeriv m (fun t : ℝ => F k (t : ℂ)) 0 = iteratedDeriv m (F k) ((0 : ℝ) : ℂ) :=
    fun k => iteratedDeriv_comp_ofReal isOpen_ball (hF k) m 0 h0
  have hf0 : iteratedDeriv m (fun t : ℝ => f (t : ℂ)) 0 = iteratedDeriv m f ((0 : ℝ) : ℂ) :=
    iteratedDeriv_comp_ofReal isOpen_ball hf m 0 h0
  simp_rw [hFk, hf0]
  exact hpt

/-- Cauchy derivative bound on a smaller closed disc: if `f` is holomorphic on `Metric.ball 0 r`
with `‖f z‖ ≤ M` on `Metric.ball 0 r`, then for `ρ < r` and every
`w ∈ Metric.closedBall 0 ρ`, `‖deriv f w‖ ≤ M / ((r - ρ) / 2)`. -/
theorem norm_deriv_le_on_closedBall {r ρ M : ℝ} (hρr : ρ < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ M)
    {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) ρ) :
    ‖deriv f w‖ ≤ M / ((r - ρ) / 2) := by
  set η : ℝ := (r - ρ) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  have hsub : Metric.closedBall w η ⊆ Metric.ball (0 : ℂ) r := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := norm_le_norm_sub_add z w
    dsimp only [η] at hz
    linarith
  rw [← Complex.cderiv_eq_deriv isOpen_ball hf hη hsub]
  exact Complex.norm_cderiv_le hη fun z hz => hM z (hsub (Metric.sphere_subset_closedBall hz))

/-- Uniform Lipschitz bound with constant `M / ((r - ρ) / 2)` on `Metric.closedBall 0 ρ`
(`ρ < r`, `0 ≤ M`) for uniformly bounded holomorphic functions on `Metric.ball 0 r`. -/
theorem norm_sub_le_on_closedBall {r ρ M : ℝ} (hρr : ρ < r) (hM0 : 0 ≤ M)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖f z‖ ≤ M)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) ρ)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) ρ) :
    ‖f z₁ - f z₂‖ ≤ (M / ((r - ρ) / 2)) * ‖z₁ - z₂‖ := by
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) ρ) := convex_closedBall 0 ρ
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) r :=
    Metric.closedBall_subset_ball hρr
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun w =>
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f w)).restrictScalars ℝ
  have hderiv : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      HasFDerivWithinAt f (f' w) (Metric.closedBall (0 : ℂ) ρ) w := fun w hw => by
    have hda : HasDerivAt f (deriv f w) w :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (hsub hw))).hasDerivAt
    exact (hda.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, ‖f' w‖ ≤ M / ((r - ρ) / 2) := fun w hw => by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 (by linarith)) fun v => ?_
    have hval : f' w v = v * deriv f w := by simp [f']
    rw [hval, norm_mul, mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right (norm_deriv_le_on_closedBall hρr hf hM hw) (norm_nonneg v)
  exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound hz₂ hz₁

/-- Vitali convergence on a compact subdisc `Metric.closedBall 0 ρ` (`0 < ρ < r`):
uniformly bounded holomorphic functions on `Metric.ball 0 r` converging pointwise on `(-δ, δ)`
(`0 < δ`) converge uniformly on `Metric.closedBall 0 ρ`. -/
theorem vitali_closedBall {r ρ δ M : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hδ : 0 < δ)
    {F : ℕ → ℂ → ℂ} {f₀ : ℝ → ℂ}
    (hF : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball 0 r))
    (hM : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖F k z‖ ≤ M)
    (hpt : ∀ t : ℝ, |t| < δ → Tendsto (fun k : ℕ => F k (t : ℂ)) atTop (𝓝 (f₀ t))) :
    ∃ g : ℂ → ℂ, TendstoUniformlyOn F g atTop (Metric.closedBall 0 ρ) := by
  classical
  have hM0 : 0 ≤ M := (norm_nonneg (F 0 0)).trans (hM 0 0 (Metric.mem_ball_self (hρ.trans hρr)))
  let K : Set ℂ := Metric.closedBall (0 : ℂ) ρ
  have hK_sub : K ⊆ Metric.ball (0 : ℂ) r := Metric.closedBall_subset_ball hρr
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) ρ)
  let u : ℕ → (K →ᵇ ℂ) := fun k =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z : K => F k z.1, ((hF k).continuousOn.mono hK_sub).comp_continuous continuous_subtype_val
        (fun z => z.2)⟩
  let A : Set (K →ᵇ ℂ) := Set.range u
  set L : ℝ := M / ((r - ρ) / 2)
  have hEq : Equicontinuous ((↑) : A → K → ℂ) :=
    Metric.equicontinuous_of_continuity_modulus (fun d => L * d)
      (by simpa [mul_zero] using ((continuous_const_mul L).continuousAt (x := (0 : ℝ))).tendsto)
      ((↑) : A → K → ℂ) fun x y f => by
        rcases f.2 with ⟨k, hk⟩
        have hval : ∀ z : K, (f.1 : K → ℂ) z = F k z.1 := fun z => by
          rw [← hk]; rfl
        rw [dist_eq_norm, hval x, hval y]
        simpa only [L, Subtype.dist_eq, dist_eq_norm] using
          norm_sub_le_on_closedBall hρr hM0 (hF k) (hM k) x.2 y.2
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) M)
      (isCompact_closedBall (0 : ℂ) M) A
      (fun f x hf => by
        rcases hf with ⟨k, rfl⟩
        simpa [Metric.mem_closedBall, dist_zero_right, u] using hM k x.1 (hK_sub x.2))
      hEq
  -- Uniqueness of subsequential limits in K →ᵇ ℂ via the identity theorem on ball 0 ρ
  have hunique : ∀ {φ₁ φ₂ : ℕ → ℕ} {g₁ g₂ : K →ᵇ ℂ},
      Tendsto φ₁ atTop atTop → Tendsto φ₂ atTop atTop →
      Tendsto (u ∘ φ₁) atTop (𝓝 g₁) → Tendsto (u ∘ φ₂) atTop (𝓝 g₂) → g₁ = g₂ := by
    intro φ₁ φ₂ g₁ g₂ hφ₁ hφ₂ hg₁ hg₂
    let G₁ : ℂ → ℂ := fun z => if hz : z ∈ K then g₁ ⟨z, hz⟩ else 0
    let G₂ : ℂ → ℂ := fun z => if hz : z ∈ K then g₂ ⟨z, hz⟩ else 0
    have hG₁_unif : TendstoUniformlyOn (fun k => F (φ₁ k)) G₁ atTop (Metric.ball 0 ρ) := by
      have hu1 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₁
      rw [Metric.tendstoUniformly_iff] at hu1
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hu1 ε hε] with k hk z hz
      have hzK : z ∈ K := Metric.ball_subset_closedBall hz
      simpa [G₁, u, hzK] using hk ⟨z, hzK⟩
    have hG₂_unif : TendstoUniformlyOn (fun k => F (φ₂ k)) G₂ atTop (Metric.ball 0 ρ) := by
      have hu2 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₂
      rw [Metric.tendstoUniformly_iff] at hu2
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hu2 ε hε] with k hk z hz
      have hzK : z ∈ K := Metric.ball_subset_closedBall hz
      simpa [G₂, u, hzK] using hk ⟨z, hzK⟩
    have hG₁_an : AnalyticOnNhd ℂ G₁ (Metric.ball 0 ρ) :=
      (hG₁_unif.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun k => (hF (φ₁ k)).mono (Metric.ball_subset_ball hρr.le))
        isOpen_ball).analyticOnNhd isOpen_ball
    have hG₂_an : AnalyticOnNhd ℂ G₂ (Metric.ball 0 ρ) :=
      (hG₂_unif.tendstoLocallyUniformlyOn.differentiableOn
        (Eventually.of_forall fun k => (hF (φ₂ k)).mono (Metric.ball_subset_ball hρr.le))
        isOpen_ball).analyticOnNhd isOpen_ball
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), G₁ z = G₂ z := by
      rw [Filter.frequently_iff]
      intro U hU
      rw [mem_nhdsWithin] at hU
      rcases hU with ⟨V, hV_open, h0V, hVU⟩
      obtain ⟨s, hs_pos, hs_sub⟩ := Metric.isOpen_iff.mp hV_open 0 h0V
      set t : ℝ := min (min s δ) ρ / 2
      have ht_pos : 0 < t := by
        dsimp only [t]
        have : 0 < min (min s δ) ρ := lt_min (lt_min hs_pos hδ) hρ
        linarith
      have ht_lt_s : t < s := by
        have h1 : min (min s δ) ρ ≤ s := (min_le_left _ _).trans (min_le_left _ _)
        dsimp only [t]; linarith
      have ht_lt_δ : |t| < δ := by
        rw [abs_of_pos ht_pos]
        have h1 : min (min s δ) ρ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
        dsimp only [t]; linarith
      have ht_lt_ρ : t < ρ := by
        have h1 : min (min s δ) ρ ≤ ρ := min_le_right _ _
        dsimp only [t]; linarith
      have hz_mem : (t : ℂ) ∈ U := by
        apply hVU
        refine ⟨hs_sub ?_, ?_⟩
        · simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos ht_pos] using ht_lt_s
        · exact Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have hz_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht_pos] using ht_lt_ρ
      have h1 : G₁ (t : ℂ) = f₀ t :=
        tendsto_nhds_unique (hG₁_unif.tendsto_at hz_ball) ((hpt t ht_lt_δ).comp hφ₁)
      have h2 : G₂ (t : ℂ) = f₀ t :=
        tendsto_nhds_unique (hG₂_unif.tendsto_at hz_ball) ((hpt t ht_lt_δ).comp hφ₂)
      exact ⟨(t : ℂ), hz_mem, h1.trans h2.symm⟩
    have heq_ball : EqOn G₁ G₂ (Metric.ball 0 ρ) :=
      hG₁_an.eqOn_of_preconnected_of_frequently_eq hG₂_an (convex_ball (0 : ℂ) ρ).isPreconnected
        (Metric.mem_ball_self hρ) hfreq
    ext z
    have hz_cl : z.1 ∈ closure (Metric.ball (0 : ℂ) ρ) := by
      rw [closure_ball (0 : ℂ) hρ.ne']; exact z.2
    -- Pass from ball 0 ρ to closedBall 0 ρ by continuity of g₁, g₂
    have hcont1 : ContinuousOn G₁ K := by
      have : EqOn G₁ (fun w => if hw : w ∈ K then g₁ ⟨w, hw⟩ else 0) K := fun _ _ => rfl
      rw [continuousOn_iff_continuous_restrict]
      have hrest : K.restrict G₁ = fun w : K => g₁ w := by
        funext w; simp [G₁, w.2]
      rw [hrest]
      exact g₁.continuous
    have hcont2 : ContinuousOn G₂ K := by
      rw [continuousOn_iff_continuous_restrict]
      have hrest : K.restrict G₂ = fun w : K => g₂ w := by
        funext w; simp [G₂, w.2]
      rw [hrest]
      exact g₂.continuous
    have hseq : ∃ seq : ℕ → ℂ, (∀ m, seq m ∈ Metric.ball (0 : ℂ) ρ) ∧
        Tendsto seq atTop (𝓝 z.1) := mem_closure_iff_seq_limit.mp hz_cl
    rcases hseq with ⟨seq, hseq_ball, hseq_lim⟩
    have hseq_K : ∀ m, seq m ∈ K := fun m => Metric.ball_subset_closedBall (hseq_ball m)
    have ht1 : Tendsto (fun m => G₁ (seq m)) atTop (𝓝 (G₁ z.1)) :=
      (hcont1 z.1 z.2).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hseq_lim (Eventually.of_forall hseq_K))
    have ht2 : Tendsto (fun m => G₂ (seq m)) atTop (𝓝 (G₂ z.1)) :=
      (hcont2 z.1 z.2).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hseq_lim (Eventually.of_forall hseq_K))
    have heq_seq : (fun m => G₁ (seq m)) = fun m => G₂ (seq m) :=
      funext fun m => heq_ball (hseq_ball m)
    rw [heq_seq] at ht1
    have heq_z : G₁ z.1 = G₂ z.1 := tendsto_nhds_unique ht1 ht2
    simpa [G₁, G₂, z.2] using heq_z
  -- Existence of one subsequential limit + full convergence by tendsto_of_subseq_tendsto
  obtain ⟨g₀, _, φ₀, hφ₀_mono, hg₀⟩ :=
    hcomp.tendsto_subseq (fun k => subset_closure ⟨k, rfl⟩)
  have hfull : Tendsto u atTop (𝓝 g₀) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨g', _, ms, hms_mono, hg'⟩ :=
      hcomp.tendsto_subseq (fun k => subset_closure ⟨ns k, rfl⟩)
    have heq : g' = g₀ :=
      hunique (hns.comp hms_mono.tendsto_atTop) hφ₀_mono.tendsto_atTop hg' hg₀
    subst heq
    exact ⟨ms, hg'⟩
  let G₀ : ℂ → ℂ := fun z => if hz : z ∈ K then g₀ ⟨z, hz⟩ else 0
  refine ⟨G₀, ?_⟩
  have hu0 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hfull
  rw [Metric.tendstoUniformly_iff] at hu0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hu0 ε hε] with k hk z hz
  dsimp only [G₀]
  rw [dif_pos hz]
  exact hk ⟨z, hz⟩

/-- **Vitali's Convergence Theorem on `Metric.ball 0 r`:**
If `F k` are holomorphic on `Metric.ball 0 r` (`r > 0`), uniformly bounded `‖F k z‖ ≤ M` on
`Metric.ball 0 r`, and converge pointwise on a real interval `(-δ, δ)` (`0 < δ`) to `f₀ : ℝ → ℂ`,
then there exists a holomorphic function `E : ℂ → ℂ` on `Metric.ball 0 r` agreeing with `f₀` on
`(-min δ r, min δ r)` such that `F k → E` locally uniformly on `Metric.ball 0 r` and
`iteratedDeriv m (fun t : ℝ => F k (t : ℂ)) 0 → iteratedDeriv m (fun t : ℝ => E (t : ℂ)) 0` for
every `m : ℕ`. -/
theorem vitali_ball {r δ M : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    {F : ℕ → ℂ → ℂ} {f₀ : ℝ → ℂ}
    (hF : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball 0 r))
    (hM : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖F k z‖ ≤ M)
    (hpt : ∀ t : ℝ, |t| < δ → Tendsto (fun k : ℕ => F k (t : ℂ)) atTop (𝓝 (f₀ t))) :
    ∃ E : ℂ → ℂ,
      DifferentiableOn ℂ E (Metric.ball 0 r) ∧
      (∀ t : ℝ, |t| < min δ r → E (t : ℂ) = f₀ t) ∧
      TendstoLocallyUniformlyOn F E atTop (Metric.ball 0 r) ∧
      (∀ m : ℕ, Tendsto (fun k => iteratedDeriv m (fun t : ℝ => F k (t : ℂ)) 0) atTop
        (𝓝 (iteratedDeriv m (fun t : ℝ => E (t : ℂ)) 0))) := by
  let E : ℂ → ℂ := fun z => limUnder atTop (fun k => F k z)
  have hunif_cb : ∀ ρ : ℝ, 0 < ρ → ρ < r →
      TendstoUniformlyOn F E atTop (Metric.closedBall 0 ρ) := fun ρ hρ hρr => by
    obtain ⟨g, hg⟩ := vitali_closedBall hρ hρr hδ hF hM hpt
    refine hg.congr_right fun z hz => ?_
    have hlim_z : Tendsto (fun k => F k z) atTop (𝓝 (g z)) := hg.tendsto_at hz
    exact hlim_z.limUnder_eq.symm
  have hloc : TendstoLocallyUniformlyOn F E atTop (Metric.ball 0 r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hz₀K
      set ρ : ℝ := (‖z₀‖ + r) / 2
      have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [norm_nonneg z₀]
      have hρ_lt : ρ < r := by dsimp only [ρ]; linarith
      have hK_cb : K ⊆ Metric.closedBall (0 : ℂ) ρ := fun z hz => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hle : ‖z‖ ≤ ‖z₀‖ := hz₀_max hz
        dsimp only [ρ]; linarith
      exact (hunif_cb ρ hρ_pos hρ_lt).mono hK_cb
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
      exact tendstoUniformlyOn_empty
  obtain ⟨hE_diff, _, hE_deriv⟩ :=
    tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn hr hF hloc
  have hE_agree : ∀ t : ℝ, |t| < min δ r → E (t : ℂ) = f₀ t := fun t ht => by
    have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have htr : |t| < r := lt_of_lt_of_le ht (min_le_right _ _)
    have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using htr
    exact tendsto_nhds_unique (hloc.tendsto_at hz) (hpt t htδ)
  exact ⟨E, hE_diff, hE_agree, hloc, hE_deriv⟩

/-- Existence of a holomorphic logarithm branch `L` on `Metric.ball 0 r` (`r > 0`) with `L 0 = 0`
and `Complex.exp (L z) = G z` for any holomorphic zero-free `G` on `Metric.ball 0 r` satisfying
`G 0 = 1`, constructed via Morera/primitives (`DifferentiableOn.isExactOn_ball`). -/
theorem exists_holomorphic_log_on_ball {r : ℝ} (hr : 0 < r) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 r)) (hG0 : G 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, G z ≠ 0) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L z) = G z := by
  have hlogderiv : DifferentiableOn ℂ (fun z => deriv G z / G z) (Metric.ball 0 r) :=
    (hG.deriv isOpen_ball).div hG hne
  obtain ⟨L, hL0, hLderiv⟩ := hlogderiv.isExactOn_ball.with_val_at 0 0
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 r) :=
    fun z hz => (hLderiv z hz).differentiableAt.differentiableWithinAt
  let H : ℂ → ℂ := fun z => G z * Complex.exp (-L z)
  have hH_deriv : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt H 0 z := fun z hz => by
    have hGz : HasDerivAt G (deriv G z) z :=
      (hG.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hEz : HasDerivAt (fun w => Complex.exp (-L w))
        (Complex.exp (-L z) * (-(deriv G z / G z))) z :=
      ((hLderiv z hz).neg).cexp
    have hprod := hGz.mul hEz
    refine hprod.congr_deriv ?_
    have hne_z := hne z hz
    field_simp [hne_z]
    ring
  have hH_const : ∀ z ∈ Metric.ball (0 : ℂ) r, H z = H 0 := by
    intro z hz
    have hfderiv0 : ∀ w ∈ Metric.ball (0 : ℂ) r, fderivWithin ℂ H (Metric.ball 0 r) w = 0 :=
      fun w hw => by
        rw [(hH_deriv w hw).differentiableAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hw)]
        simpa using (hH_deriv w hw).hasFDerivAt.fderiv
    have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 r) :=
      fun w hw => (hH_deriv w hw).differentiableAt.differentiableWithinAt
    exact (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero hH_diff hfderiv0
      hz (Metric.mem_ball_self hr)
  refine ⟨L, hL0, hL_diff, fun z hz => ?_⟩
  have h1 : G z * Complex.exp (-L z) = 1 := by
    have := hH_const z hz
    simpa [H, hG0, hL0] using this
  calc Complex.exp (L z) = 1 * Complex.exp (L z) := (one_mul _).symm
    _ = (G z * Complex.exp (-L z)) * Complex.exp (L z) := by rw [h1]
    _ = G z * (Complex.exp (-L z) * Complex.exp (L z)) := by ring
    _ = G z * Complex.exp (-L z + L z) := by rw [Complex.exp_add]
    _ = G z := by simp

/-- **Borel–Carathéodory uniform energy-density bound** (independent of `V > 0`, including `C = 0`):
if `L` is holomorphic on `Metric.ball 0 r` (`r > 0`) with `L 0 = 0`, `Complex.exp (L z) = G z`,
`0 < V`, `0 ≤ C`, and `‖G z‖ ≤ Real.exp (C * V)` on `Metric.ball 0 r`, then
`‖-(L z / (V : ℂ))‖ ≤ 2 * C * ‖z‖ / (r - ‖z‖)` for every `z ∈ Metric.ball 0 r`. -/
theorem norm_holEnergy_le_of_exp_bound {r V C : ℝ} (hr : 0 < r) (hV : 0 < V) (hC : 0 ≤ C)
    {G L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r)) (hL0 : L 0 = 0)
    (hexp : ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L z) = G z)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖G z‖ ≤ Real.exp (C * V))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    ‖-(L z / (V : ℂ))‖ ≤ 2 * C * ‖z‖ / (r - ‖z‖) := by
  let f : ℂ → ℂ := fun w => L w / (V : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 r) := hL.div_const (V : ℂ)
  have hf0 : f 0 = 0 := by simp [f, hL0]
  have hf_re : ∀ w ∈ Metric.ball (0 : ℂ) r, (f w).re ≤ C := fun w hw => by
    have hnorm : Real.exp (L w).re ≤ Real.exp (C * V) := by
      rw [← Complex.norm_exp, hexp w hw]
      exact hbound w hw
    have hLre : (L w).re ≤ C * V := Real.exp_le_exp.mp hnorm
    have hfre : (f w).re = (L w).re / V := by
      dsimp only [f]
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    rw [hfre]
    exact (div_le_iff₀ hV).mpr hLre
  have hnorm_eq : ‖-(L z / (V : ℂ))‖ = ‖f z‖ := norm_neg _
  rw [hnorm_eq]
  have h_eps : ∀ ε : ℝ, 0 < ε → ‖f z‖ ≤ 2 * (C + ε) * ‖z‖ / (r - ‖z‖) := fun ε hε =>
    Complex.borelCaratheodory_zero (by linarith) hf_diff
      (fun w hw => (hf_re w hw).trans (by linarith)) hr hz hf0
  have hz_lt : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hdenom : 0 < r - ‖z‖ := by linarith
  by_contra hgt
  push Not at hgt
  set gap : ℝ := ‖f z‖ - 2 * C * ‖z‖ / (r - ‖z‖)
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  by_cases hz0 : ‖z‖ = 0
  · have hzeq : z = 0 := norm_eq_zero.mp hz0
    rw [hzeq, hf0, norm_zero] at hgt
    norm_num at hgt
  · have hzpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz0)
    set ε : ℝ := gap * (r - ‖z‖) / (4 * ‖z‖)
    have hε : 0 < ε := by positivity
    have hle := h_eps ε hε
    have hdiff : 2 * (C + ε) * ‖z‖ / (r - ‖z‖) - 2 * C * ‖z‖ / (r - ‖z‖) = gap / 2 := by
      dsimp only [ε]
      field_simp [hdenom.ne', hzpos.ne']
      ring
    linarith

/-- **Master complex-disc theorem for zero-free exponentially bounded tilts (holomorphic branch form):**
Given `r > 0`, `0 < δ`, `0 ≤ C`, sequences `V_k > 0`, `G_k` holomorphic and zero-free on
`Metric.ball 0 r` with `G_k 0 = 1` and `‖G_k z‖ ≤ Real.exp (C * V_k)`, let `L_k` be the
holomorphic logarithm branch with `L_k 0 = 0`, `exp (L_k z) = G_k z`, and
`E_k(z) := -(L_k z / (V_k : ℂ))`. If `E_k(t)` converges pointwise on `(-δ, δ)` to `f₀(t)`, then
there exists a holomorphic `E` on `Metric.ball 0 r` extending `f₀` on `(-min δ r, min δ r)` such
that `E_k → E` locally uniformly on `Metric.ball 0 r` and
`iteratedDeriv m (fun t : ℝ => E_k (t : ℂ)) 0 → iteratedDeriv m (fun t : ℝ => E (t : ℂ)) 0` for
every `m : ℕ`. -/
theorem tendsto_curvature_of_zerofree_exp_bound {r δ C : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hC : 0 ≤ C)
    {V : ℕ → ℝ} (hV : ∀ k : ℕ, 0 < V k)
    {G L : ℕ → ℂ → ℂ} {f₀ : ℝ → ℂ}
    (hL : ∀ k : ℕ, DifferentiableOn ℂ (L k) (Metric.ball 0 r))
    (hL0 : ∀ k : ℕ, L k 0 = 0)
    (hexp : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L k z) = G k z)
    (hbound : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖G k z‖ ≤ Real.exp (C * V k))
    (hpt : ∀ t : ℝ, |t| < δ →
      Tendsto (fun k : ℕ => -(L k (t : ℂ) / (V k : ℂ))) atTop (𝓝 (f₀ t))) :
    ∃ E : ℂ → ℂ,
      DifferentiableOn ℂ E (Metric.ball 0 r) ∧
      (∀ t : ℝ, |t| < min δ r → E (t : ℂ) = f₀ t) ∧
      TendstoLocallyUniformlyOn (fun k z => -(L k z / (V k : ℂ))) E atTop (Metric.ball 0 r) ∧
      (∀ m : ℕ, Tendsto (fun k => iteratedDeriv m (fun t : ℝ => -(L k (t : ℂ) / (V k : ℂ))) 0)
        atTop (𝓝 (iteratedDeriv m (fun t : ℝ => E (t : ℂ)) 0))) := by
  let F : ℕ → ℂ → ℂ := fun k z => -(L k z / (V k : ℂ))
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) (Metric.ball 0 r) :=
    fun k => ((hL k).div_const (V k : ℂ)).neg
  have hsub_vitali : ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∃ Eρ : ℂ → ℂ,
        DifferentiableOn ℂ Eρ (Metric.ball 0 ρ) ∧
        (∀ t : ℝ, |t| < min δ ρ → Eρ (t : ℂ) = f₀ t) ∧
        TendstoLocallyUniformlyOn F Eρ atTop (Metric.ball 0 ρ) := fun ρ hρ hρr => by
    have hM_ρ : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖F k z‖ ≤ 2 * C * ρ / (r - ρ) := by
      intro k z hz
      have hz_r : z ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hρr.le hz
      have hz_lt : ‖z‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hbc := norm_holEnergy_le_of_exp_bound hr (hV k) hC (hL k) (hL0 k) (hexp k) (hbound k) hz_r
      have h1 : 2 * C * ‖z‖ ≤ 2 * C * ρ := mul_le_mul_of_nonneg_left hz_lt.le (by linarith)
      have h2 : r - ρ ≤ r - ‖z‖ := by linarith
      calc ‖F k z‖ ≤ 2 * C * ‖z‖ / (r - ‖z‖) := hbc
        _ ≤ 2 * C * ρ / (r - ‖z‖) := div_le_div_of_nonneg_right h1 (by linarith)
        _ ≤ 2 * C * ρ / (r - ρ) := div_le_div_of_nonneg_left (by positivity) (by linarith) h2
    obtain ⟨Eρ, hdiff, hagree, hloc, _⟩ :=
      vitali_ball hρ hδ (fun k => (hF_diff k).mono (Metric.ball_subset_ball hρr.le)) hM_ρ hpt
    exact ⟨Eρ, hdiff, hagree, hloc⟩
  let E : ℂ → ℂ := fun z => limUnder atTop (fun k => F k z)
  have hloc_all : TendstoLocallyUniformlyOn F E atTop (Metric.ball 0 r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hz₀K
      set ρ : ℝ := (‖z₀‖ + r) / 2
      have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [norm_nonneg z₀]
      have hρ_lt : ρ < r := by dsimp only [ρ]; linarith
      have hK_ball : K ⊆ Metric.ball (0 : ℂ) ρ := fun z hz => by
        rw [Metric.mem_ball, dist_zero_right]
        have hle : ‖z‖ ≤ ‖z₀‖ := hz₀_max hz
        dsimp only [ρ]; linarith
      obtain ⟨Eρ, _, _, hloc_ρ⟩ := hsub_vitali ρ hρ_pos hρ_lt
      have hunif_K : TendstoUniformlyOn F Eρ atTop K :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc_ρ K hK_ball hK_comp
      refine hunif_K.congr_right fun z hz => ?_
      exact (hunif_K.tendsto_at hz).limUnder_eq.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
      exact tendstoUniformlyOn_empty
  obtain ⟨hE_diff, _, hE_deriv⟩ :=
    tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn hr hF_diff hloc_all
  have hE_agree : ∀ t : ℝ, |t| < min δ r → E (t : ℂ) = f₀ t := fun t ht => by
    have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have htr : |t| < r := lt_of_lt_of_le ht (min_le_right _ _)
    have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using htr
    exact tendsto_nhds_unique (hloc_all.tendsto_at hz) (hpt t htδ)
  exact ⟨E, hE_diff, hE_agree, hloc_all, hE_deriv⟩

/-- **Symmetrized real-part theorem (immune to principal-branch cut jumps as `V_k → ∞`):**
Given `0 < r`, `0 < δ`, `0 ≤ C`, `V k > 0`, holomorphic log branches `L k` on `Metric.ball 0 r`
with `L k 0 = 0`, `Complex.exp (L k z) = G k z`, and `‖G k z‖ ≤ Real.exp (C * V k)` on
`Metric.ball 0 r`, if `G k (-t) = star (G k t)` on `(-r, r)` (automatic for any real-weighted
tilt), then pointwise convergence of the normalized log modulus `-(Real.log ‖G k (t : ℂ)‖ / V k)` on
`(-δ, δ)` to `e₀ : ℝ → ℝ` implies existence of a holomorphic `E_even` on `Metric.ball 0 r` with
`E_even (t : ℂ) = (e₀ t : ℂ)` on `(-min δ r, min δ r)` such that the second derivative (curvature)
`iteratedDeriv 2 (fun t : ℝ => -(L k (t : ℂ) / (V k : ℂ))) 0` converges to
`iteratedDeriv 2 (fun t : ℝ => E_even (t : ℂ)) 0`. -/
theorem tendsto_even_deriv_of_real_part_converges {r δ C : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hC : 0 ≤ C)
    {V : ℕ → ℝ} (hV : ∀ k : ℕ, 0 < V k)
    {G L : ℕ → ℂ → ℂ} {e₀ : ℝ → ℝ}
    (hL : ∀ k : ℕ, DifferentiableOn ℂ (L k) (Metric.ball 0 r))
    (hL0 : ∀ k : ℕ, L k 0 = 0)
    (hexp : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L k z) = G k z)
    (hbound : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r, ‖G k z‖ ≤ Real.exp (C * V k))
    (hconj : ∀ k : ℕ, ∀ t : ℝ, |t| < r → G k ((-t : ℝ) : ℂ) = star (G k (t : ℂ)))
    (hpt : ∀ t : ℝ, |t| < δ →
      Tendsto (fun k : ℕ => -(Real.log ‖G k (t : ℂ)‖ / V k)) atTop (𝓝 (e₀ t))) :
    ∃ E_even : ℂ → ℂ,
      DifferentiableOn ℂ E_even (Metric.ball 0 r) ∧
      (∀ t : ℝ, |t| < min δ r → E_even (t : ℂ) = (e₀ t : ℂ)) ∧
      Tendsto (fun k => iteratedDeriv 2 (fun t : ℝ => -(L k (t : ℂ) / (V k : ℂ))) 0) atTop
        (𝓝 (iteratedDeriv 2 (fun t : ℝ => E_even (t : ℂ)) 0)) := by
  -- Define the normalized energy and its even part.
  let E_hol : ℕ → ℂ → ℂ := fun k z => -(L k z / (V k : ℂ))
  let F_even : ℕ → ℂ → ℂ := fun k z => (E_hol k z + E_hol k (-z)) / 2
  -- Show L k (-t) = star (L k t) for all t ∈ (-r, r)
  have hL_conj : ∀ k : ℕ, ∀ t : ℝ, |t| < r → L k ((-t : ℝ) : ℂ) = star (L k (t : ℂ)) := by
    intro k t ht
    let D : ℝ → ℂ := fun s => L k ((-s : ℝ) : ℂ) - star (L k (s : ℂ))
    have hD_exp : ∀ s ∈ Metric.ball (0 : ℝ) r, Complex.exp (D s) = 1 := fun s hs => by
      have hs' : |s| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
      have hms_ball : ((-s : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg] using hs'
      have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hs'
      dsimp only [D]
      rw [Complex.exp_sub, hexp k _ hms_ball, hconj k s hs', Complex.star_def, Complex.exp_conj,
        hexp k _ hs_ball]
      exact div_self (by
        have : Complex.exp (L k (s : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        rw [hexp k _ hs_ball] at this
        exact (map_ne_zero (starRingEnd ℂ)).mpr this)
    have hD_cont : ContinuousOn D (Metric.ball (0 : ℝ) r) := by
      have h1 : ContinuousOn (fun s : ℝ => L k ((-s : ℝ) : ℂ)) (Metric.ball (0 : ℝ) r) :=
        (hL k).continuousOn.comp (Complex.continuous_ofReal.comp continuous_neg).continuousOn
          (fun s hs => by
            simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg]
              using hs)
      have h2 : ContinuousOn (fun s : ℝ => star (L k (s : ℂ))) (Metric.ball (0 : ℝ) r) :=
        continuous_star.comp_continuousOn ((hL k).continuousOn.comp
          Complex.continuous_ofReal.continuousOn (fun s hs => by
            simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hs))
      exact h1.sub h2
    -- D is continuous on connected ball (0 : ℝ) r and takes discrete values in 2πi ℤ, with D 0 = 0
    have hD0 : D 0 = 0 := by simp [D, hL0 k]
    have hD_int : ∀ s ∈ Metric.ball (0 : ℝ) r, D s = 0 := by
      let S0 : Set ℝ := {s ∈ Metric.ball (0 : ℝ) r | D s = 0}
      let S1 : Set ℝ := {s ∈ Metric.ball (0 : ℝ) r | 2 * Real.pi ≤ ‖D s‖}
      have hcover : Metric.ball (0 : ℝ) r ⊆ S0 ∪ S1 := fun s hs => by
        rcases Complex.exp_eq_one_iff.mp (hD_exp s hs) with ⟨m, hm⟩
        by_cases hm0 : m = 0
        · left; refine ⟨hs, ?_⟩; simp [hm, hm0]
        · right; refine ⟨hs, ?_⟩
          rw [hm, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
          have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
          nlinarith [Real.pi_pos]
      have hS0_open : IsOpen {s ∈ Metric.ball (0 : ℝ) r | ‖D s‖ < Real.pi} := by
        rw [isOpen_iff_mem_nhds]
        rintro s ⟨hs, hlt⟩
        have hcont_at : ContinuousAt (fun x => ‖D x‖) s :=
          (continuous_norm.comp_continuousOn hD_cont).continuousAt (isOpen_ball.mem_nhds hs)
        exact Filter.inter_mem (isOpen_ball.mem_nhds hs)
          (hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt))
      have hS0_eq : S0 = {s ∈ Metric.ball (0 : ℝ) r | ‖D s‖ < Real.pi} := by
        ext s; constructor
        · rintro ⟨hs, h0⟩; exact ⟨hs, by rw [h0, norm_zero]; exact Real.pi_pos⟩
        · rintro ⟨hs, hlt⟩
          rcases hcover hs with h0 | hge
          · exact h0
          · linarith [hge.2, Real.pi_pos]
      have hS1_open : IsOpen {s ∈ Metric.ball (0 : ℝ) r | Real.pi < ‖D s‖} := by
        rw [isOpen_iff_mem_nhds]
        rintro s ⟨hs, hgt⟩
        have hcont_at : ContinuousAt (fun x => ‖D x‖) s :=
          (continuous_norm.comp_continuousOn hD_cont).continuousAt (isOpen_ball.mem_nhds hs)
        exact Filter.inter_mem (isOpen_ball.mem_nhds hs)
          (hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt))
      have hS1_eq : S1 = {s ∈ Metric.ball (0 : ℝ) r | Real.pi < ‖D s‖} := by
        ext s; constructor
        · rintro ⟨hs, hge⟩; exact ⟨hs, by linarith [Real.pi_pos]⟩
        · rintro ⟨hs, hgt⟩
          rcases hcover hs with h0 | hge
          · rw [h0.2, norm_zero] at hgt; linarith [Real.pi_pos]
          · exact hge
      have hdisj : Disjoint S0 S1 := Set.disjoint_left.mpr fun s h0 h1 => by
        have h0' : D s = 0 := h0.2
        have h1' : 2 * Real.pi ≤ ‖D s‖ := h1.2
        rw [h0', norm_zero] at h1'
        linarith [Real.pi_pos]
      have hconn := (convex_ball (0 : ℝ) r).isPreconnected
      have hS1_empty : (Metric.ball (0 : ℝ) r ∩ S1).Nonempty → False := fun hne => by
        have hS0_ne : (Metric.ball (0 : ℝ) r ∩ S0).Nonempty :=
          ⟨0, Metric.mem_ball_self hr, Metric.mem_ball_self hr, hD0⟩
        have hnot := hconn S0 S1 (hS0_eq ▸ hS0_open) (hS1_eq ▸ hS1_open) hcover hS0_ne hne
        rcases hnot with ⟨x, _, hx0, hx1⟩
        exact Set.disjoint_left.mp hdisj hx0 hx1
      intro s hs
      rcases hcover hs with h0 | h1
      · exact h0.2
      · exfalso; exact hS1_empty ⟨s, hs, h1⟩
    exact sub_eq_zero.mp (hD_int t (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht))
  -- On (-r, r), F_even k (t : ℂ) = (-(Real.log ‖G k t‖ / V k) : ℂ)
  have hFeven_real : ∀ k : ℕ, ∀ t : ℝ, |t| < r →
      F_even k (t : ℂ) = ((-(Real.log ‖G k (t : ℂ)‖ / V k) : ℝ) : ℂ) := by
    intro k t ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using ht
    have hneg_eq : L k (-(t : ℂ)) = star (L k (t : ℂ)) := by
      rw [← Complex.ofReal_neg]; exact hL_conj k t ht
    have hsum : L k (t : ℂ) + L k (-(t : ℂ)) = ((2 * (L k (t : ℂ)).re : ℝ) : ℂ) := by
      rw [hneg_eq, Complex.star_def, Complex.add_conj]
    have hre : (L k (t : ℂ)).re = Real.log ‖G k (t : ℂ)‖ := by
      rw [← hexp k _ ht_ball, Complex.norm_exp, Real.log_exp]
    dsimp only [F_even, E_hol]
    have h1 : (-(L k (t : ℂ) / (V k : ℂ)) + -(L k (-(t : ℂ)) / (V k : ℂ))) / 2 =
        -((L k (t : ℂ) + L k (-(t : ℂ))) / (2 * (V k : ℂ))) := by ring
    rw [h1, hsum, hre]
    push_cast
    have hVne : (V k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hV k).ne'
    field_simp [hVne]
  -- Apply Borel-Carathéodory + Vitali to F_even on every subdisc ball 0 ρ (0 < ρ < r)
  have hFeven_diff : ∀ k : ℕ, DifferentiableOn ℂ (F_even k) (Metric.ball 0 r) := fun k => by
    have h1 : DifferentiableOn ℂ (E_hol k) (Metric.ball 0 r) := ((hL k).div_const (V k : ℂ)).neg
    have h2 : DifferentiableOn ℂ (fun z => E_hol k (-z)) (Metric.ball 0 r) :=
      h1.comp (differentiableOn_neg (Metric.ball 0 r)) (fun z hz => by
        simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hz)
    exact (h1.add h2).div_const 2
  have hFeven_pt : ∀ t : ℝ, |t| < min δ r →
      Tendsto (fun k : ℕ => F_even k (t : ℂ)) atTop (𝓝 ((e₀ t : ℂ))) := fun t ht => by
    have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have htr : |t| < r := lt_of_lt_of_le ht (min_le_right _ _)
    have heq : (fun k : ℕ => F_even k (t : ℂ)) =
        fun k : ℕ => ((-(Real.log ‖G k (t : ℂ)‖ / V k) : ℝ) : ℂ) :=
      funext fun k => hFeven_real k t htr
    rw [heq]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (hpt t htδ)
  have hsub_vitali : ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∃ Eρ : ℂ → ℂ,
        DifferentiableOn ℂ Eρ (Metric.ball 0 ρ) ∧
        TendstoLocallyUniformlyOn F_even Eρ atTop (Metric.ball 0 ρ) := fun ρ hρ hρr => by
    have hM_ρ : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) ρ, ‖F_even k z‖ ≤ 2 * C * ρ / (r - ρ) := by
      intro k z hz
      have hbound_pt : ∀ w ∈ Metric.ball (0 : ℂ) ρ, ‖E_hol k w‖ ≤ 2 * C * ρ / (r - ρ) := fun w hw => by
        have hw_r : w ∈ Metric.ball (0 : ℂ) r := Metric.ball_subset_ball hρr.le hw
        have hw_lt : ‖w‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hbc := norm_holEnergy_le_of_exp_bound hr (hV k) hC (hL k) (hL0 k) (hexp k) (hbound k) hw_r
        have h1 : 2 * C * ‖w‖ ≤ 2 * C * ρ := mul_le_mul_of_nonneg_left hw_lt.le (by linarith)
        calc ‖E_hol k w‖ ≤ 2 * C * ‖w‖ / (r - ‖w‖) := hbc
          _ ≤ 2 * C * ρ / (r - ‖w‖) := div_le_div_of_nonneg_right h1 (by linarith)
          _ ≤ 2 * C * ρ / (r - ρ) := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      have hnz : -z ∈ Metric.ball (0 : ℂ) ρ := by
        simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hz
      dsimp only [F_even]
      rw [norm_div, Complex.norm_ofNat]
      calc ‖E_hol k z + E_hol k (-z)‖ / 2
          ≤ (‖E_hol k z‖ + ‖E_hol k (-z)‖) / 2 := by gcongr; exact norm_add_le _ _
        _ ≤ (2 * C * ρ / (r - ρ) + 2 * C * ρ / (r - ρ)) / 2 := by
            gcongr; exact hbound_pt z hz; exact hbound_pt (-z) hnz
        _ = 2 * C * ρ / (r - ρ) := by ring
    obtain ⟨Eρ, hdiff, _, hloc, _⟩ :=
      vitali_ball hρ (lt_min hδ hr) (fun k => (hFeven_diff k).mono (Metric.ball_subset_ball hρr.le))
        hM_ρ hFeven_pt
    exact ⟨Eρ, hdiff, hloc⟩
  let E_even : ℂ → ℂ := fun z => limUnder atTop (fun k => F_even k z)
  have hloc_all : TendstoLocallyUniformlyOn F_even E_even atTop (Metric.ball 0 r) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK_comp.exists_isMaxOn hKne continuous_norm.continuousOn
      have hz₀_lt : ‖z₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hz₀K
      set ρ : ℝ := (‖z₀‖ + r) / 2
      have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [norm_nonneg z₀]
      have hρ_lt : ρ < r := by dsimp only [ρ]; linarith
      have hK_ball : K ⊆ Metric.ball (0 : ℂ) ρ := fun z hz => by
        rw [Metric.mem_ball, dist_zero_right]
        have hle : ‖z‖ ≤ ‖z₀‖ := hz₀_max hz
        dsimp only [ρ]; linarith
      obtain ⟨Eρ, _, hloc_ρ⟩ := hsub_vitali ρ hρ_pos hρ_lt
      have hunif_K : TendstoUniformlyOn F_even Eρ atTop K :=
        (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hloc_ρ K hK_ball hK_comp
      refine hunif_K.congr_right fun z hz => (hunif_K.tendsto_at hz).limUnder_eq.symm
    · rw [Set.not_nonempty_iff_eq_empty.mp hKne]
      exact tendstoUniformlyOn_empty
  obtain ⟨hE_diff, _, hE_deriv⟩ :=
    tendsto_iteratedDeriv_of_tendstoLocallyUniformlyOn hr hFeven_diff hloc_all
  have hE_agree : ∀ t : ℝ, |t| < min δ r → E_even (t : ℂ) = (e₀ t : ℂ) := fun t ht => by
    have htr : |t| < r := lt_of_lt_of_le ht (min_le_right _ _)
    have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using htr
    exact tendsto_nhds_unique (hloc_all.tendsto_at hz) (hFeven_pt t ht)
  -- Show iteratedDeriv 2 (F_even k ∘ ofReal) 0 = iteratedDeriv 2 (E_hol k ∘ ofReal) 0
  have h2_eq : ∀ k : ℕ,
      iteratedDeriv 2 (fun t : ℝ => F_even k (t : ℂ)) 0 =
        iteratedDeriv 2 (fun t : ℝ => E_hol k (t : ℂ)) 0 := fun k => by
    have h0 : ((0 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_self] using hr
    have hE_diff_k : DifferentiableOn ℂ (E_hol k) (Metric.ball 0 r) :=
      ((hL k).div_const (V k : ℂ)).neg
    rw [iteratedDeriv_comp_ofReal isOpen_ball (hFeven_diff k) 2 0 h0,
      iteratedDeriv_comp_ofReal isOpen_ball hE_diff_k 2 0 h0]
    have hderiv1 : ∀ z ∈ Metric.ball (0 : ℂ) r,
        deriv (F_even k) z = (deriv (E_hol k) z - deriv (E_hol k) (-z)) / 2 := fun z hz => by
      have hnz : -z ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hz
      have hd1 : HasDerivAt (E_hol k) (deriv (E_hol k) z) z :=
        (hE_diff_k.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
      have hd2 : HasDerivAt (fun w => E_hol k (-w)) (deriv (E_hol k) (-z) * (-1)) z :=
        (hE_diff_k.differentiableAt (isOpen_ball.mem_nhds hnz)).hasDerivAt.comp z (hasDerivAt_neg z)
      have hsum : HasDerivAt (F_even k) ((deriv (E_hol k) z - deriv (E_hol k) (-z)) / 2) z :=
        ((hd1.add hd2).div_const (2 : ℂ)).congr_deriv (by ring)
      exact hsum.deriv
    have hev : deriv (F_even k) =ᶠ[𝓝 (0 : ℂ)]
        fun z => (deriv (E_hol k) z - deriv (E_hol k) (-z)) / 2 := by
      filter_upwards [isOpen_ball.mem_nhds h0] with z hz using hderiv1 z hz
    rw [Complex.ofReal_zero, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
      iteratedDeriv_one, hev.deriv_eq]
    have hEd_diff : DifferentiableOn ℂ (deriv (E_hol k)) (Metric.ball 0 r) :=
      hE_diff_k.deriv isOpen_ball
    have h0c : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
    have hd1 : HasDerivAt (deriv (E_hol k)) (deriv (deriv (E_hol k)) 0) 0 :=
      (hEd_diff.differentiableAt (isOpen_ball.mem_nhds h0c)).hasDerivAt
    have hd2 : HasDerivAt (fun w => deriv (E_hol k) (-w))
        (deriv (deriv (E_hol k)) 0 * (-1)) 0 := by
      have hd1' : HasDerivAt (deriv (E_hol k)) (deriv (deriv (E_hol k)) 0) (-(0 : ℂ)) := by
        rwa [neg_zero]
      exact hd1'.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    have htot : HasDerivAt (fun z => (deriv (E_hol k) z - deriv (E_hol k) (-z)) / 2)
        (deriv (deriv (E_hol k)) 0) 0 :=
      ((hd1.sub hd2).div_const (2 : ℂ)).congr_deriv (by ring)
    exact htot.deriv
  have hcurv_lim := hE_deriv 2
  simp_rw [h2_eq] at hcurv_lim
  exact ⟨E_even, hE_diff, hE_agree, hcurv_lim⟩

end ComplexDiscTheorems

/-! ## 3. Application to a sequence of finite Wilson regulators -/

section RegulatorSequence

variable {n : Side} {F : ℕ}

/-- Complex-plane extension of `T002_10.tiltedZ R Q` for a finite regulator `R` and continuous
real charge `Q : C(Grid n, ℝ)`. -/
noncomputable def complexTiltedZ (R : Regulator n F) (Q : C(Grid n, ℝ)) (z : ℂ) : ℂ :=
  ∫ U : Grid n, Complex.exp (Complex.I * z * (Q U : ℂ)) * (R.gaugeRate U : ℂ) ∂prior su n

/-- Complex-plane extension of `T002_10.tiltedUnitAverage R Q`. -/
noncomputable def complexTiltedUnitAverage (R : Regulator n F) (Q : C(Grid n, ℝ)) (z : ℂ) : ℂ :=
  R.Z⁻¹ * complexTiltedZ R Q z

/-- Exact agreement of `complexTiltedZ` with `T002_10.tiltedZ` on `ℝ`. -/
theorem complexTiltedZ_ofReal (R : Regulator n F) (Q : C(Grid n, ℝ)) (t : ℝ) :
    complexTiltedZ R Q (t : ℂ) = tiltedZ R Q t :=
  (T002_10.tiltedZ_eq_integral R Q t).symm

/-- Exact agreement of `complexTiltedUnitAverage` with `T002_10.tiltedUnitAverage` on `ℝ`. -/
theorem complexTiltedUnitAverage_ofReal (R : Regulator n F) (Q : C(Grid n, ℝ)) (t : ℝ) :
    complexTiltedUnitAverage R Q (t : ℂ) = tiltedUnitAverage R Q t := by
  unfold complexTiltedUnitAverage
  rw [complexTiltedZ_ofReal, T002_10.tiltedUnitAverage_eq_inv_mul_tiltedZ]

/-- Normalization at `0`: `complexTiltedUnitAverage R Q 0 = 1` when `hZ : R.Z ≠ 0`. -/
theorem complexTiltedUnitAverage_zero (R : Regulator n F) (Q : C(Grid n, ℝ)) (hZ : R.Z ≠ 0) :
    complexTiltedUnitAverage R Q 0 = 1 := by
  have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := rfl
  rw [h0, complexTiltedUnitAverage_ofReal, T002_10.tiltedUnitAverage_zero,
    (T002_02.average_one_iff R).mpr hZ]

/-- Automatic conjugate symmetry on `ℝ` for every finite regulator (from real `R.gaugeRate` and
real `R.Z`): `complexTiltedUnitAverage R Q (-t) = star (complexTiltedUnitAverage R Q t)`. -/
theorem complexTiltedUnitAverage_neg_real (R : Regulator n F) (Q : C(Grid n, ℝ)) (t : ℝ) :
    complexTiltedUnitAverage R Q ((-t : ℝ) : ℂ) = star (complexTiltedUnitAverage R Q (t : ℂ)) := by
  unfold complexTiltedUnitAverage complexTiltedZ
  have hZstar : star (R.Z⁻¹) = R.Z⁻¹ := by
    rw [R.Z_real, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
  have hstar_int :
      star (∫ U : Grid n, Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)
        ∂prior su n) =
      ∫ U : Grid n, Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)
        ∂prior su n := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal]
    congr 1; congr 1; push_cast; ring
  rw [star_mul', hZstar, hstar_int]

/-- Entireness of `complexTiltedZ R Q`: for every finite regulator `R` and every continuous real
charge `Q : C(Grid n, ℝ)`, `complexTiltedZ R Q` is complex-differentiable on all of `ℂ`. -/
theorem differentiable_complexTiltedZ (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    Differentiable ℂ (complexTiltedZ R Q) := by
  intro z₀
  obtain ⟨MQ, hMQ⟩ := isCompact_univ.exists_bound_of_continuousOn Q.continuous.continuousOn
  obtain ⟨MW, hMW⟩ := isCompact_univ.exists_bound_of_continuousOn R.continuous_gaugeRate.continuousOn
  set B_Q : ℝ := max MQ 0
  set B_W : ℝ := max MW 0
  have hQ_le : ∀ U : Grid n, |Q U| ≤ B_Q := fun U =>
    (Real.norm_eq_abs (Q U) ▸ hMQ U (mem_univ U)).trans (le_max_left _ _)
  have hW_le : ∀ U : Grid n, |R.gaugeRate U| ≤ B_W := fun U =>
    (Real.norm_eq_abs (R.gaugeRate U) ▸ hMW U (mem_univ U)).trans (le_max_left _ _)
  let Ff : ℂ → Grid n → ℂ := fun z U =>
    Complex.exp (Complex.I * z * (Q U : ℂ)) * (R.gaugeRate U : ℂ)
  let Df : ℂ → Grid n → ℂ := fun z U =>
    Complex.I * (Q U : ℂ) * Complex.exp (Complex.I * z * (Q U : ℂ)) * (R.gaugeRate U : ℂ)
  let bound : Grid n → ℝ := fun _ => B_Q * Real.exp ((‖z₀‖ + 1) * B_Q) * B_W
  have hmeasF : ∀ z : ℂ, AEStronglyMeasurable (Ff z) (prior su n) := fun z =>
    ((Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp Q.continuous)))).mul
      (Complex.continuous_ofReal.comp R.continuous_gaugeRate)).aestronglyMeasurable
  have hintF0 : Integrable (Ff z₀) (prior su n) :=
    ((Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp Q.continuous)))).mul
      (Complex.continuous_ofReal.comp R.continuous_gaugeRate)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hmeasD0 : AEStronglyMeasurable (Df z₀) (prior su n) :=
    ((((continuous_const.mul (Complex.continuous_ofReal.comp Q.continuous)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp Q.continuous)))).mul
      (Complex.continuous_ofReal.comp R.continuous_gaugeRate))).aestronglyMeasurable
  have hbound : ∀ U : Grid n, ∀ z ∈ Metric.ball z₀ 1, ‖Df z U‖ ≤ bound U := fun U z hz => by
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have := norm_le_norm_sub_add z z₀
      linarith
    have hexp_norm : ‖Complex.exp (Complex.I * z * (Q U : ℂ))‖ ≤ Real.exp ((‖z₀‖ + 1) * B_Q) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc (Complex.I * z * (Q U : ℂ)).re
          ≤ ‖Complex.I * z * (Q U : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * |Q U| := by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (‖z₀‖ + 1) * B_Q :=
            mul_le_mul hz_norm (hQ_le U) (abs_nonneg _) (by positivity)
    dsimp only [Df, bound]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (mul_le_mul (hQ_le U) hexp_norm (norm_nonneg _) (le_max_right _ _))
      (hW_le U) (abs_nonneg _) (by positivity)
  have hdiff : ∀ U : Grid n, ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w : ℂ => Ff w U) (Df z U) z := fun U z _ => by
    have h1 : HasDerivAt (fun w : ℂ => Complex.I * w * (Q U : ℂ)) (Complex.I * (Q U : ℂ)) z := by
      have := ((hasDerivAt_id z).const_mul Complex.I).mul_const (Q U : ℂ)
      exact this.congr_deriv (by ring)
    have h2 := h1.cexp.mul_const (R.gaugeRate U : ℂ)
    exact h2.congr_deriv (by dsimp only [Df]; ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Ff) (F' := Df) (μ := prior su n) (x₀ := z₀) (bound := bound) (s := Metric.ball z₀ 1)
    (Metric.ball_mem_nhds z₀ one_pos) (Eventually.of_forall hmeasF) hintF0 hmeasD0
    (Eventually.of_forall hbound) (integrable_const _) (Eventually.of_forall hdiff)).2
  exact hd.differentiableAt

/-- Entireness of `complexTiltedUnitAverage R Q`. -/
theorem differentiable_complexTiltedUnitAverage (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    Differentiable ℂ (complexTiltedUnitAverage R Q) :=
  (differentiable_complexTiltedZ R Q).const_mul R.Z⁻¹

/-- Bridge to `T002_12.vacuumEnergyDensity`: for any holomorphic log branch `L` of
`complexTiltedUnitAverage R Q` on `Metric.ball 0 r` (`r > 0`), under `R.Z ≠ 0` and `0 < V`,
`iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = iteratedDeriv 2 (fun t : ℝ => -(L (t : ℂ) / (V : ℂ))) 0`. -/
theorem iteratedDeriv_two_vacuumEnergyDensity_eq_holomorphic {r : ℝ} (hr : 0 < r)
    (R : Regulator n F) (Q : C(Grid n, ℝ)) {V : ℝ} (hZ : R.Z ≠ 0) (hV : 0 < V)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r))
    (hexp : ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L z) = complexTiltedUnitAverage R Q z) :
    iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 =
      iteratedDeriv 2 (fun t : ℝ => -(L (t : ℂ) / (V : ℂ))) 0 := by
  have hexp_real : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), Complex.exp (L (t : ℂ)) = tiltedUnitAverage R Q t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with t ht
    have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht
    rw [hexp (t : ℂ) hz, complexTiltedUnitAverage_ofReal]
  have hcont_real : ContinuousAt (fun t : ℝ => L (t : ℂ)) 0 := by
    have hL0 : ContinuousAt L ((0 : ℝ) : ℂ) :=
      hL.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (by simpa using Metric.mem_ball_self (x := (0 : ℂ)) hr))
    exact hL0.comp (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ)))
  have hbr := branch_vacuumEnergyDensity_derivatives_zero R Q V hZ hV hexp_real hcont_real
  rw [T002_12.iteratedDeriv_two_vacuumEnergyDensity_zero R Q V hZ hV]
  exact hbr.2.2.symm

/-- Real part of `T002_12.vacuumEnergyDensity` equals `-(Real.log ‖tiltedUnitAverage R Q t‖ / V)`
(holding unconditionally in Lean via totalized `log 0 = 0` and `a / 0 = 0`, and in particular
whenever `tiltedUnitAverage R Q t ≠ 0` and `V ≠ 0`, even across principal-branch phase wraps). -/
theorem vacuumEnergyDensity_re_eq_neg_log_norm (R : Regulator n F) (Q : C(Grid n, ℝ)) (V t : ℝ) :
    (vacuumEnergyDensity R Q V t).re = -(Real.log ‖tiltedUnitAverage R Q t‖ / V) := by
  unfold vacuumEnergyDensity
  rw [Complex.neg_re, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re, div_eq_mul_inv]

/-- **Regulator-sequence curvature convergence (Version 1 — holomorphic branch convergence):**
Given `0 < r`, `0 < δ`, `0 ≤ C`, and a sequence of finite regulators `(R k, Q k, V k)` with
`(R k).Z ≠ 0`, `0 < V k`, holomorphic logarithm branches `L k` on `Metric.ball 0 r` satisfying
`L k 0 = 0` and `Complex.exp (L k z) = complexTiltedUnitAverage (R k) (Q k) z`, and the uniform
exponential upper bound `‖complexTiltedUnitAverage (R k) (Q k) z‖ ≤ Real.exp (C * V k)` on
`Metric.ball 0 r`, if the normalized holomorphic energy-density branches
`-(L k (t : ℂ) / (V k : ℂ))` converge pointwise on `(-δ, δ)` to `f₀ t`, then there exists a
holomorphic limit `E` on `Metric.ball 0 r` extending `f₀` on `(-min δ r, min δ r)` such that
`iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0` converges to
`iteratedDeriv 2 (fun t : ℝ => E (t : ℂ)) 0`.
(No claim is made that the uniform complex-disc estimates hold along a `YM.Massive.Sequence.Path`.) -/
theorem regulator_curvature_tendsto_of_branch_tendsto {r δ C : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hC : 0 ≤ C) {n : ℕ → Side} {F : ℕ → ℕ}
    (R : ∀ k : ℕ, Regulator (n k) (F k))
    (Q : ∀ k : ℕ, C(Grid (n k), ℝ))
    (V : ℕ → ℝ) (L : ℕ → ℂ → ℂ) (f₀ : ℝ → ℂ)
    (hZ : ∀ k : ℕ, (R k).Z ≠ 0)
    (hV : ∀ k : ℕ, 0 < V k)
    (hL : ∀ k : ℕ, DifferentiableOn ℂ (L k) (Metric.ball 0 r))
    (hL0 : ∀ k : ℕ, L k 0 = 0)
    (hexp : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      Complex.exp (L k z) = complexTiltedUnitAverage (R k) (Q k) z)
    (hbound : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      ‖complexTiltedUnitAverage (R k) (Q k) z‖ ≤ Real.exp (C * V k))
    (hpt : ∀ t : ℝ, |t| < δ →
      Tendsto (fun k : ℕ => -(L k (t : ℂ) / (V k : ℂ))) atTop (𝓝 (f₀ t))) :
    ∃ E : ℂ → ℂ,
      DifferentiableOn ℂ E (Metric.ball 0 r) ∧
      (∀ t : ℝ, |t| < min δ r → E (t : ℂ) = f₀ t) ∧
      Tendsto (fun k : ℕ => iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0) atTop
        (𝓝 (iteratedDeriv 2 (fun t : ℝ => E (t : ℂ)) 0)) := by
  obtain ⟨E, hE_diff, hE_agree, _, hE_deriv⟩ :=
    tendsto_curvature_of_zerofree_exp_bound hr hδ hC hV hL hL0 hexp hbound hpt
  have hcurv_eq : ∀ k : ℕ,
      iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0 =
        iteratedDeriv 2 (fun t : ℝ => -(L k (t : ℂ) / (V k : ℂ))) 0 :=
    fun k => iteratedDeriv_two_vacuumEnergyDensity_eq_holomorphic hr (R k) (Q k)
      (hZ k) (hV k) (hL k) (hexp k)
  refine ⟨E, hE_diff, hE_agree, ?_⟩
  simp_rw [hcurv_eq]
  exact hE_deriv 2

/-- **Regulator-sequence curvature convergence (Version 2 — directly from pointwise convergence of
`(vacuumEnergyDensity (R k) (Q k) (V k) t).re` on `(-δ, δ)`, immune to phase wraps as `V_k → ∞`):**
Under `0 < r`, `0 < δ`, `0 ≤ C`, and the explicit uniform complex-disc hypotheses (`(R k).Z ≠ 0`,
`0 < V k`, zero-freeness and `‖complexTiltedUnitAverage (R k) (Q k) z‖ ≤ Real.exp (C * V k)` on
`Metric.ball 0 r`), pointwise convergence of `(vacuumEnergyDensity (R k) (Q k) (V k) t).re` on
`(-δ, δ)` to `e₀ t` implies convergence of
`iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0` to
`iteratedDeriv 2 (fun t : ℝ => E_even (t : ℂ)) 0` for a holomorphic limit `E_even` on
`Metric.ball 0 r` agreeing with `(e₀ t : ℂ)` on `(-min δ r, min δ r)`. -/
theorem regulator_curvature_tendsto_of_re_tendsto {r δ C : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hC : 0 ≤ C) {n : ℕ → Side} {F : ℕ → ℕ}
    (R : ∀ k : ℕ, Regulator (n k) (F k))
    (Q : ∀ k : ℕ, C(Grid (n k), ℝ))
    (V : ℕ → ℝ) (e₀ : ℝ → ℝ)
    (hZ : ∀ k : ℕ, (R k).Z ≠ 0)
    (hV : ∀ k : ℕ, 0 < V k)
    (hZeroFree : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      complexTiltedUnitAverage (R k) (Q k) z ≠ 0)
    (hbound : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      ‖complexTiltedUnitAverage (R k) (Q k) z‖ ≤ Real.exp (C * V k))
    (hpt : ∀ t : ℝ, |t| < δ →
      Tendsto (fun k : ℕ => (vacuumEnergyDensity (R k) (Q k) (V k) t).re) atTop (𝓝 (e₀ t))) :
    ∃ E_even : ℂ → ℂ,
      DifferentiableOn ℂ E_even (Metric.ball 0 r) ∧
      (∀ t : ℝ, |t| < min δ r → E_even (t : ℂ) = (e₀ t : ℂ)) ∧
      Tendsto (fun k : ℕ => iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0) atTop
        (𝓝 (iteratedDeriv 2 (fun t : ℝ => E_even (t : ℂ)) 0)) := by
  have hexL : ∀ k : ℕ, ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (Metric.ball 0 r) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L z) = complexTiltedUnitAverage (R k) (Q k) z :=
    fun k => exists_holomorphic_log_on_ball hr
      (differentiable_complexTiltedUnitAverage (R k) (Q k)).differentiableOn
      (complexTiltedUnitAverage_zero (R k) (Q k) (hZ k))
      (hZeroFree k)
  choose L hL0 hL hexp using hexL
  have hpt_log : ∀ t : ℝ, |t| < δ →
      Tendsto (fun k : ℕ => -(Real.log ‖complexTiltedUnitAverage (R k) (Q k) (t : ℂ)‖ / V k))
        atTop (𝓝 (e₀ t)) := fun t ht => by
    have heq : (fun k : ℕ => -(Real.log ‖complexTiltedUnitAverage (R k) (Q k) (t : ℂ)‖ / V k)) =
        fun k : ℕ => (vacuumEnergyDensity (R k) (Q k) (V k) t).re := by
      funext k
      rw [complexTiltedUnitAverage_ofReal, vacuumEnergyDensity_re_eq_neg_log_norm]
    rw [heq]
    exact hpt t ht
  obtain ⟨E_even, hE_diff, hE_agree, hcurv⟩ :=
    tendsto_even_deriv_of_real_part_converges hr hδ hC hV hL hL0 hexp hbound
      (fun k t _ => complexTiltedUnitAverage_neg_real (R k) (Q k) t) hpt_log
  have hcurv_eq : ∀ k : ℕ,
      iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0 =
        iteratedDeriv 2 (fun t : ℝ => -(L k (t : ℂ) / (V k : ℂ))) 0 :=
    fun k => iteratedDeriv_two_vacuumEnergyDensity_eq_holomorphic hr (R k) (Q k)
      (hZ k) (hV k) (hL k) (hexp k)
  refine ⟨E_even, hE_diff, hE_agree, ?_⟩
  simp_rw [hcurv_eq]
  exact hcurv

/-- **Regulator-sequence curvature convergence (Version 3 — real-valued tilted average on `(-r, r)`):**
Under `0 < r`, `0 < δ`, `0 ≤ C`, `(R k).Z ≠ 0`, `0 < V k`, zero-freeness and the uniform
exponential upper bound `‖complexTiltedUnitAverage (R k) (Q k) z‖ ≤ Real.exp (C * V k)` on
`Metric.ball 0 r`, when `tiltedUnitAverage (R k) (Q k)` is real-valued on `(-r, r)` (for instance
under a charge-odd lattice symmetry as in `T002-13`), zero-freeness forces
`0 < (tiltedUnitAverage (R k) (Q k) t).re` on `(-r, r)`, so direct pointwise convergence of
`vacuumEnergyDensity (R k) (Q k) (V k)` on `(-δ, δ)` to `f₀` yields a holomorphic limit `E` on
`Metric.ball 0 r` agreeing with `f₀` on `(-min δ r, min δ r)` with
`iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0 → iteratedDeriv 2 (fun t : ℝ => E (t : ℂ)) 0`. -/
theorem regulator_curvature_tendsto_of_real_tilted {r δ C : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hC : 0 ≤ C) {n : ℕ → Side} {F : ℕ → ℕ}
    (R : ∀ k : ℕ, Regulator (n k) (F k))
    (Q : ∀ k : ℕ, C(Grid (n k), ℝ))
    (V : ℕ → ℝ) (f₀ : ℝ → ℂ)
    (hZ : ∀ k : ℕ, (R k).Z ≠ 0)
    (hV : ∀ k : ℕ, 0 < V k)
    (hZeroFree : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      complexTiltedUnitAverage (R k) (Q k) z ≠ 0)
    (hbound : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      ‖complexTiltedUnitAverage (R k) (Q k) z‖ ≤ Real.exp (C * V k))
    (hreal : ∀ k : ℕ, ∀ t : ℝ, |t| < r → (tiltedUnitAverage (R k) (Q k) t).im = 0)
    (hpt : ∀ t : ℝ, |t| < δ →
      Tendsto (fun k : ℕ => vacuumEnergyDensity (R k) (Q k) (V k) t) atTop (𝓝 (f₀ t))) :
    ∃ E : ℂ → ℂ,
      DifferentiableOn ℂ E (Metric.ball 0 r) ∧
      (∀ t : ℝ, |t| < min δ r → E (t : ℂ) = f₀ t) ∧
      Tendsto (fun k : ℕ => iteratedDeriv 2 (vacuumEnergyDensity (R k) (Q k) (V k)) 0) atTop
        (𝓝 (iteratedDeriv 2 (fun t : ℝ => E (t : ℂ)) 0)) := by
  have hpt_re : ∀ t : ℝ, |t| < δ →
      Tendsto (fun k : ℕ => (vacuumEnergyDensity (R k) (Q k) (V k) t).re) atTop (𝓝 ((f₀ t).re)) :=
    fun t ht => (Complex.continuous_re.continuousAt.tendsto).comp (hpt t ht)
  obtain ⟨E, hE_diff, hE_agree_re, hcurv⟩ :=
    regulator_curvature_tendsto_of_re_tendsto hr hδ hC R Q V (fun t => (f₀ t).re)
      hZ hV hZeroFree hbound hpt_re
  -- Show f₀ t is real on (-min δ r, min δ r) since tiltedUnitAverage > 0 on (-r, r)
  have hpos_real : ∀ k : ℕ, ∀ t : ℝ, |t| < r → 0 < (tiltedUnitAverage (R k) (Q k) t).re := by
    intro k t ht
    let g : ℝ → ℝ := fun s => (tiltedUnitAverage (R k) (Q k) s).re
    have hg_cont : Continuous g :=
      Complex.continuous_re.comp (T002_10.continuous_tiltedUnitAverage (R k) (Q k))
    have hg_ne : ∀ s ∈ Metric.ball (0 : ℝ) r, g s ≠ 0 := fun s hs => by
      have hs' : |s| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
      intro hg0
      have h0 : tiltedUnitAverage (R k) (Q k) s = 0 :=
        Complex.ext hg0 (hreal k s hs')
      have hz : (s : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hs'
      rw [← complexTiltedUnitAverage_ofReal] at h0
      exact hZeroFree k (s : ℂ) hz h0
    have hg0 : 0 < g 0 := by
      dsimp only [g]
      rw [T002_10.tiltedUnitAverage_zero, (T002_02.average_one_iff (R k)).mpr (hZ k), Complex.one_re]
      exact zero_lt_one
    by_contra hle
    push Not at hle
    have hlt : g t < 0 := lt_of_le_of_ne hle (hg_ne t (by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht))
    have hconn : IsConnected (g '' Metric.ball (0 : ℝ) r) :=
      (convex_ball (0 : ℝ) r).isConnected (Metric.nonempty_ball.mpr hr) |>.image g hg_cont.continuousOn
    have h0mem : (0 : ℝ) ∈ g '' Metric.ball (0 : ℝ) r :=
      hconn.Icc_subset ⟨t, by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht, rfl⟩
        ⟨0, Metric.mem_ball_self hr, rfl⟩ ⟨hlt.le, hg0.le⟩
    rcases h0mem with ⟨s, hs, hgs⟩
    exact hg_ne s hs hgs
  have hf0_im : ∀ t : ℝ, |t| < min δ r → (f₀ t).im = 0 := fun t ht => by
    have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have htr : |t| < r := lt_of_lt_of_le ht (min_le_right _ _)
    have hEk_im : ∀ k : ℕ, (vacuumEnergyDensity (R k) (Q k) (V k) t).im = 0 := fun k => by
      have hU : tiltedUnitAverage (R k) (Q k) t = ((tiltedUnitAverage (R k) (Q k) t).re : ℂ) :=
        Complex.ext rfl (by simp [hreal k t htr])
      unfold vacuumEnergyDensity
      rw [hU, ← Complex.ofReal_log (hpos_real k t htr).le, ← Complex.ofReal_div,
        ← Complex.ofReal_neg, Complex.ofReal_im]
    have hlim_im : Tendsto (fun k : ℕ => (vacuumEnergyDensity (R k) (Q k) (V k) t).im)
        atTop (𝓝 ((f₀ t).im)) :=
      (Complex.continuous_im.continuousAt.tendsto).comp (hpt t htδ)
    have hlim0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 ((f₀ t).im)) := by
      simpa [hEk_im] using hlim_im
    exact (tendsto_nhds_unique hlim0 tendsto_const_nhds)
  refine ⟨E, hE_diff, fun t ht => ?_, hcurv⟩
  rw [hE_agree_re t ht]
  exact Complex.ext rfl (by simp [hf0_im t ht])

end RegulatorSequence

/-! ## 4. Signed upstream provenance record -/

/-- Pinned upstream declarations cited and used in `T002_20`. -/
def t002_20_sources : LeanProvenance where
  localDecl := ``regulator_curvature_tendsto_of_re_tendsto
  sources := [
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.continuous_gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z_real }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_20_sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_20
