/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_02

/-!
# T002-10: Local nonvanishing domain near zero for a complex charge tilt of the finite regulator

Consults `YM.Massive.Regulator.average` and `YM.Massive.Regulator.Z` in
`YM.Massive.Finite.Core` together with the normalization characterization in
`LeanHEP.Topics.ContinuumQCD.Extensions.T002_02`.

For a general finite regulator `R : YM.Massive.Regulator n F` and an arbitrary continuous
real charge `Q : C(YM.QCD.Lat.Grid n, ℝ)` on the compact gauge configuration space (with
no integer/topological quantization assumption on `Q` and no positivity assumption on
`R.gaugeRate` unless explicitly stated):

1. **Tilted scalar insertion and integrals:** Introduces
   `tiltInsertion Q t : Insertion n F := U ↦ exp(i t Q(U)) • 1`,
   `tiltedZ R Q t := R.raw (tiltInsertion Q t) = ∫ U, exp(i t Q(U)) * R.gaugeRate U ∂prior su n`,
   `tiltedUnitAverage R Q t := R.average (tiltInsertion Q t) = R.Z⁻¹ * tiltedZ R Q t`,
   and the normalized tilted functional
   `tiltedFunctional R Q t x := (tiltedUnitAverage R Q t)⁻¹ * R.average (tiltInsertion Q t * x)`.
2. **Global Lipschitz continuity and openness:** Proves the elementary phase bound
   `‖exp(i a) - exp(i b)‖ ≤ |a - b|` for all `a, b : ℝ`, the global Lipschitz estimate
   `‖tiltedZ R Q t - tiltedZ R Q s‖ ≤ chargeMomentAbs R Q * |t - s|` (with
   `chargeMomentAbs R Q := ∫ U, |Q U| * |R.gaugeRate U| ∂prior su n`), and continuity of
   `tiltedUnitAverage R Q : ℝ → ℂ`. Consequently,
   `nonvanishingDomain R Q := {t : ℝ | tiltedUnitAverage R Q t ≠ 0}` is open in `ℝ`.
3. **Exact characterization of the local nonvanishing domain around `t = 0`:** Using
   `T002_02.average_one_iff`, proves that `nonvanishingDomain R Q` contains an open
   neighborhood `(-δ, δ)` of `0` (`δ > 0`) if and only if `R.Z ≠ 0` (equivalently
   `R.average 1 = 1` or `R.Z.re ≠ 0`). When `R.Z = 0`, Lean's total inverse (`0⁻¹ = 0`)
   forces `tiltedUnitAverage R Q t = 0` and `tiltedFunctional R Q t = 0` for all `t : ℝ`,
   so `nonvanishingDomain R Q = ∅`. When `R.Z ≠ 0`:
   - `1 - ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| ≤ (tiltedUnitAverage R Q t).re ≤ ‖tiltedUnitAverage R Q t‖`
     for all `t : ℝ`;
   - if `chargeMomentAbs R Q = 0`, then `tiltedUnitAverage R Q t = 1 ≠ 0` for all `t : ℝ`;
   - if `0 < chargeMomentAbs R Q`, then `0 < (tiltedUnitAverage R Q t).re` and
     `tiltedUnitAverage R Q t ≠ 0` on `|t| < ‖R.Z‖ / chargeMomentAbs R Q`;
   - branch-free, `δ := ‖R.Z‖ / (chargeMomentAbs R Q + 1) > 0` works for every `R` with
     `R.Z ≠ 0` and every `Q`;
   - under the additional hypothesis `∀ U, 0 ≤ R.gaugeRate U` with `0 < R.Z.re` and
     `∀ U, |Q U| ≤ Qmax` (`0 < Qmax`), `0 < (tiltedUnitAverage R Q t).re` and
     `tiltedUnitAverage R Q t ≠ 0` on `|t| < π / (2 * Qmax)`.
4. **Normalized tilted functional and abstract limitations:** Proves
   `tiltedUnitAverage R Q t ≠ 0 ↔ R.Z ≠ 0 ∧ tiltedZ R Q t ≠ 0`,
   `tiltedFunctional R Q t 1 = 1 ↔ tiltedUnitAverage R Q t ≠ 0`, and that whenever
   `R.Z ≠ 0`, `tiltedFunctional R Q t` coincides identically with
   `rawTiltedFunctional R Q t` for all `t : ℝ`. Abstract compact-measure-space
   countermodels show that (a) even for strictly positive weights (`w ≡ 1`),
   `Z α t = cos (α * t)` has real zeros at `π / (2 * α)` for both quantized and
   non-quantized charges (`α > 0`) and, under extensive rescaling `Q_m = m • Q`
   (`m : ℕ`, `0 < m`), has zeros at `π / (2 * m) → 0` (ruling out any `m`-independent
   neighborhood `(-δ, δ)` of `0`); (b) for sign-changing real weights on `Fin 3` with
   `|Q| ≤ 1`, `0 < c.re`, and `c ≠ 0` (where `c := Z 0`), zeros occur at any prescribed
   `t₀ ∈ (0, π / 2)`; and (c) when `Z 0 = 0`, `(Z 0)⁻¹ * Z t = 0` identically while
   `Z (π / 2) = Complex.I ≠ 0`.

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/Massive/Finite/Core.lean`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_10

open Filter MeasureTheory Set Topology
open YM.Lattice (Side)
open YM.QCD (su)
open YM.QCD.Lat (Grid Insertion Fields)
open YM.Wilson (prior)
open YM.Massive
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_02
open scoped ENNReal

/-! ## 1. Elementary phase estimate and tilted insertion definitions -/

/-- Elementary phase Lipschitz bound on the unit circle: for all real `a, b : ℝ`,
`‖Complex.exp (Complex.I * a) - Complex.exp (Complex.I * b)‖ ≤ |a - b|`. -/
theorem norm_exp_I_mul_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hfac :
      Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
        Complex.exp (Complex.I * (b : ℂ)) *
          (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hfac, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * (b : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I b
  rw [hunit, one_mul]
  set θ : ℝ := a - b
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [mul_comm]
    exact Complex.exp_mul_I (θ : ℂ)
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (Complex.exp (Complex.I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
      rw [hexp]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.exp (Complex.I * (θ : ℂ)) - 1).im = Real.sin θ := by
      rw [hexp]
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [hre, him]
    have hcos_double : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc_full := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hsin : |2 * Real.sin (θ / 2)| ≤ |θ| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith
  have hsq_le : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hsq, ← sq_abs (2 * Real.sin (θ / 2))]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  exact le_of_sq_le_sq hsq_le (abs_nonneg θ)

/-- Scalar phase insertion `U ↦ exp(i t Q(U)) • 1` on `Grid n` for a continuous real
charge `Q : C(Grid n, ℝ)` and real tilt parameter `t : ℝ`. -/
noncomputable def tiltInsertion {n : Side} {F : ℕ} (Q : C(Grid n, ℝ)) (t : ℝ) : Insertion n F :=
  ⟨fun U => Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) • (1 : Fields n F), by fun_prop⟩

@[simp]
theorem tiltInsertion_apply {n : Side} {F : ℕ} (Q : C(Grid n, ℝ)) (t : ℝ) (U : Grid n) :
    (tiltInsertion (F := F) Q t) U =
      Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) • (1 : Fields n F) :=
  rfl

/-- At `t = 0`, the tilted scalar insertion reduces identically to the unit insertion `1`. -/
@[simp]
theorem tiltInsertion_zero {n : Side} {F : ℕ} (Q : C(Grid n, ℝ)) :
    tiltInsertion (F := F) Q 0 = 1 := by
  ext U
  simp [tiltInsertion]

/-- Unnormalized tilted partition function `R.raw (tiltInsertion Q t)`. -/
noncomputable def tiltedZ {n : Side} {F : ℕ} (R : Regulator n F) (Q : C(Grid n, ℝ)) (t : ℝ) : ℂ :=
  R.raw (tiltInsertion Q t)

/-- Normalized average of the tilted scalar insertion `R.average (tiltInsertion Q t)`. -/
noncomputable def tiltedUnitAverage {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t : ℝ) : ℂ :=
  R.average (tiltInsertion Q t)

/-- Open domain of real tilt parameters `t` where `tiltedUnitAverage R Q t ≠ 0`. -/
def nonvanishingDomain {n : Side} {F : ℕ} (R : Regulator n F) (Q : C(Grid n, ℝ)) : Set ℝ :=
  {t : ℝ | tiltedUnitAverage R Q t ≠ 0}

/-- First absolute charge moment `∫ U, |Q U| * |R.gaugeRate U| ∂prior su n` controlling
the Lipschitz variation of `tiltedZ R Q` in `t`. -/
noncomputable def chargeMomentAbs {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) : ℝ :=
  ∫ U, |Q U| * |R.gaugeRate U| ∂prior su n

/-- Total absolute weight `∫ U, |R.gaugeRate U| ∂prior su n`. -/
noncomputable def totalAbsWeight {n : Side} {F : ℕ} (R : Regulator n F) : ℝ :=
  ∫ U, |R.gaugeRate U| ∂prior su n

/-- Normalized complex-tilted linear functional defined through `R.average`:
`x ↦ (R.average (tiltInsertion Q t))⁻¹ * R.average (tiltInsertion Q t * x)`. -/
noncomputable def tiltedFunctional {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t : ℝ) : Insertion n F →ₗ[ℂ] ℂ where
  toFun x := (tiltedUnitAverage R Q t)⁻¹ * R.average (tiltInsertion Q t * x)
  map_add' x y := by
    rw [mul_add, map_add, mul_add]
  map_smul' c x := by
    rw [mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-- Raw-normalized complex-tilted linear functional defined directly through `R.raw`:
`x ↦ (R.raw (tiltInsertion Q t))⁻¹ * R.raw (tiltInsertion Q t * x)`. -/
noncomputable def rawTiltedFunctional {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t : ℝ) : Insertion n F →ₗ[ℂ] ℂ where
  toFun x := (tiltedZ R Q t)⁻¹ * R.raw (tiltInsertion Q t * x)
  map_add' x y := by
    rw [mul_add, map_add, mul_add]
  map_smul' c x := by
    rw [mul_smul_comm, map_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-! ## 2. Integral representation, integrability, and global Lipschitz continuity -/

/-- Integral formula for `tiltedZ R Q t` in terms of `R.gaugeRate` via `R.gaugeRate_complex`. -/
theorem tiltedZ_eq_integral {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t : ℝ) :
    tiltedZ R Q t =
      ∫ U, Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) ∂prior su n := by
  unfold tiltedZ Regulator.raw YM.Massive.joint
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  funext U
  rw [ContinuousMap.mul_apply, tiltInsertion_apply, mul_smul_comm, mul_one, map_smul,
    smul_eq_mul, R.gaugeRate_complex]

/-- Pointwise relation `tiltedUnitAverage R Q t = R.Z⁻¹ * tiltedZ R Q t` (under Lean's
total inverse `0⁻¹ = 0`). -/
theorem tiltedUnitAverage_eq_inv_mul_tiltedZ {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t : ℝ) :
    tiltedUnitAverage R Q t = R.Z⁻¹ * tiltedZ R Q t :=
  rfl

@[simp]
theorem tiltedZ_zero {n : Side} {F : ℕ} (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    tiltedZ R Q 0 = R.Z := by
  simp [tiltedZ, Regulator.Z]

@[simp]
theorem tiltedUnitAverage_zero {n : Side} {F : ℕ} (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    tiltedUnitAverage R Q 0 = R.average 1 := by
  simp [tiltedUnitAverage]

/-- Integrability of the tilted scalar integrand `U ↦ exp(i t Q(U)) * R.gaugeRate U` on
the compact gauge configuration space `Grid n` under `prior su n`. -/
theorem integrable_tilted_integrand {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t : ℝ) :
    Integrable
      (fun U : Grid n =>
        Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ))
      (prior su n) := by
  have hcont : Continuous (fun U : Grid n =>
      Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)) := by
    have hgr := R.continuous_gaugeRate
    fun_prop
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrability of `U ↦ |Q U| * |R.gaugeRate U|` on `(Grid n, prior su n)`. -/
theorem integrable_charge_abs_gaugeRate {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) :
    Integrable (fun U : Grid n => |Q U| * |R.gaugeRate U|) (prior su n) := by
  have hcont : Continuous (fun U : Grid n => |Q U| * |R.gaugeRate U|) := by
    have hgr := R.continuous_gaugeRate
    fun_prop
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integrability of `U ↦ |R.gaugeRate U|` on `(Grid n, prior su n)`. -/
theorem integrable_abs_gaugeRate {n : Side} {F : ℕ} (R : Regulator n F) :
    Integrable (fun U : Grid n => |R.gaugeRate U|) (prior su n) := by
  have hcont : Continuous (fun U : Grid n => |R.gaugeRate U|) := R.continuous_gaugeRate.abs
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem chargeMomentAbs_nonneg {n : Side} {F : ℕ} (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    0 ≤ chargeMomentAbs R Q :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem totalAbsWeight_nonneg {n : Side} {F : ℕ} (R : Regulator n F) :
    0 ≤ totalAbsWeight R :=
  integral_nonneg fun _ => abs_nonneg _

/-- `‖R.Z‖ ≤ totalAbsWeight R` by the integral triangle inequality on `R.partition`. -/
theorem norm_Z_le_totalAbsWeight {n : Side} {F : ℕ} (R : Regulator n F) :
    ‖R.Z‖ ≤ totalAbsWeight R := by
  rw [R.partition, Complex.norm_real, Real.norm_eq_abs]
  simpa [totalAbsWeight, Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := prior su n) (f := R.gaugeRate)

/-- If `∀ U, |Q U| ≤ Qmax`, then `chargeMomentAbs R Q ≤ Qmax * totalAbsWeight R`. -/
theorem chargeMomentAbs_le_mul_totalAbsWeight {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) {Qmax : ℝ} (hQ : ∀ U : Grid n, |Q U| ≤ Qmax) :
    chargeMomentAbs R Q ≤ Qmax * totalAbsWeight R := by
  unfold chargeMomentAbs totalAbsWeight
  rw [← integral_const_mul]
  exact integral_mono (integrable_charge_abs_gaugeRate R Q)
    ((integrable_abs_gaugeRate R).const_mul Qmax)
    fun U => mul_le_mul_of_nonneg_right (hQ U) (abs_nonneg _)

/-- Global Lipschitz bound on `tiltedZ R Q`:
`‖tiltedZ R Q t - tiltedZ R Q s‖ ≤ chargeMomentAbs R Q * |t - s|` for all `t, s : ℝ`. -/
theorem norm_tiltedZ_sub_le {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t s : ℝ) :
    ‖tiltedZ R Q t - tiltedZ R Q s‖ ≤ chargeMomentAbs R Q * |t - s| := by
  rw [tiltedZ_eq_integral, tiltedZ_eq_integral,
    ← integral_sub (integrable_tilted_integrand R Q t) (integrable_tilted_integrand R Q s)]
  have hdiff_int : Integrable
      (fun U : Grid n =>
        ‖Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) -
          Complex.exp (Complex.I * (s : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)‖)
      (prior su n) :=
    ((integrable_tilted_integrand R Q t).sub (integrable_tilted_integrand R Q s)).norm
  have hle1 := norm_integral_le_integral_norm
    (f := fun U : Grid n =>
      Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) -
        Complex.exp (Complex.I * (s : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ))
    (μ := prior su n)
  have hle2 :
      (∫ U : Grid n,
          ‖Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) -
            Complex.exp (Complex.I * (s : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)‖ ∂prior su n) ≤
        ∫ U : Grid n, |t - s| * (|Q U| * |R.gaugeRate U|) ∂prior su n := by
    refine integral_mono hdiff_int
      ((integrable_charge_abs_gaugeRate R Q).const_mul |t - s|) fun U => ?_
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul_t : Complex.I * (t : ℂ) * (Q U : ℂ) = Complex.I * ((t * Q U : ℝ) : ℂ) := by
      push_cast; ring
    have hmul_s : Complex.I * (s : ℂ) * (Q U : ℂ) = Complex.I * ((s * Q U : ℝ) : ℂ) := by
      push_cast; ring
    rw [hmul_t, hmul_s]
    have hphase := norm_exp_I_mul_sub_le (t * Q U) (s * Q U)
    have habs : |t * Q U - s * Q U| = |t - s| * |Q U| := by
      rw [← sub_mul, abs_mul]
    rw [habs] at hphase
    have hmul := mul_le_mul_of_nonneg_right hphase (abs_nonneg (R.gaugeRate U))
    simpa [mul_assoc] using hmul
  have heq : (∫ U : Grid n, |t - s| * (|Q U| * |R.gaugeRate U|) ∂prior su n) =
      chargeMomentAbs R Q * |t - s| := by
    rw [integral_const_mul]
    unfold chargeMomentAbs
    ring
  exact (hle1.trans hle2).trans_eq heq

/-- Global Lipschitz bound on `tiltedUnitAverage R Q` (holding for all `R`, including
`R.Z = 0` where both sides vanish under Lean's total inverse `0⁻¹ = 0`). -/
theorem norm_tiltedUnitAverage_sub_le {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t s : ℝ) :
    ‖tiltedUnitAverage R Q t - tiltedUnitAverage R Q s‖ ≤
      ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t - s| := by
  rw [tiltedUnitAverage_eq_inv_mul_tiltedZ, tiltedUnitAverage_eq_inv_mul_tiltedZ,
    ← mul_sub, norm_mul, norm_inv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_tiltedZ_sub_le R Q t s) (inv_nonneg.mpr (norm_nonneg _))

/-- `tiltedZ R Q : ℝ → ℂ` is continuous on all of `ℝ`. -/
theorem continuous_tiltedZ {n : Side} {F : ℕ} (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    Continuous (tiltedZ R Q) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  refine ⟨ε / (chargeMomentAbs R Q + 1),
    div_pos hε (by linarith [chargeMomentAbs_nonneg R Q]), fun s hs => ?_⟩
  rw [Complex.dist_eq]
  have hlip := norm_tiltedZ_sub_le R Q s t
  rw [Real.dist_eq] at hs
  have hM0 : 0 ≤ chargeMomentAbs R Q := chargeMomentAbs_nonneg R Q
  have hpos : 0 < chargeMomentAbs R Q + 1 := by linarith
  have hmul : chargeMomentAbs R Q * |s - t| ≤ (chargeMomentAbs R Q + 1) * |s - t| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hlt : (chargeMomentAbs R Q + 1) * |s - t| < ε := by
    have h := (lt_div_iff₀' hpos).mp hs
    linarith
  exact lt_of_le_of_lt (hlip.trans hmul) hlt

/-- `tiltedUnitAverage R Q : ℝ → ℂ` is continuous on all of `ℝ`. -/
theorem continuous_tiltedUnitAverage {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) :
    Continuous (tiltedUnitAverage R Q) := by
  have hfn : tiltedUnitAverage R Q = fun t => R.Z⁻¹ * tiltedZ R Q t := rfl
  rw [hfn]
  exact continuous_const.mul (continuous_tiltedZ R Q)

/-- The nonvanishing domain `{t : ℝ | tiltedUnitAverage R Q t ≠ 0}` is open in `ℝ`. -/
theorem isOpen_nonvanishingDomain {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) :
    IsOpen (nonvanishingDomain R Q) :=
  isOpen_compl_singleton.preimage (continuous_tiltedUnitAverage R Q)

/-! ## 3. Exact local nonvanishing domain near zero and quantitative radii -/

/-- When `R.Z = 0`, `tiltedUnitAverage R Q t` vanishes identically for every `t : ℝ`
(via `T002_02.average_apply_of_Z_eq_zero` and Lean's total inverse `0⁻¹ = 0`). -/
theorem tiltedUnitAverage_eq_zero_of_Z_eq_zero {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (hZ : R.Z = 0) (t : ℝ) :
    tiltedUnitAverage R Q t = 0 :=
  average_apply_of_Z_eq_zero R hZ (tiltInsertion Q t)

/-- When `R.Z = 0`, `nonvanishingDomain R Q` is empty. -/
theorem nonvanishingDomain_eq_empty_of_Z_eq_zero {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (hZ : R.Z = 0) :
    nonvanishingDomain R Q = ∅ := by
  ext t
  simp [nonvanishingDomain, tiltedUnitAverage_eq_zero_of_Z_eq_zero R Q hZ t]

/-- Explicit real-part and norm lower bound when `R.Z ≠ 0` (using `T002_02.average_one_iff`):
for every `t : ℝ`,
`1 - ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| ≤ (tiltedUnitAverage R Q t).re` and
`1 - ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| ≤ ‖tiltedUnitAverage R Q t‖`. -/
theorem one_sub_lip_le_re_and_norm_tiltedUnitAverage {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (hZ : R.Z ≠ 0) (t : ℝ) :
    1 - ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| ≤ (tiltedUnitAverage R Q t).re ∧
      1 - ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| ≤ ‖tiltedUnitAverage R Q t‖ := by
  have h0 : tiltedUnitAverage R Q 0 = 1 := by
    rw [tiltedUnitAverage_zero]
    exact (average_one_iff R).mpr hZ
  have hlip : ‖tiltedUnitAverage R Q t - 1‖ ≤ ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| := by
    simpa [h0] using norm_tiltedUnitAverage_sub_le R Q t 0
  have hre_sub : 1 - (tiltedUnitAverage R Q t).re ≤ ‖tiltedUnitAverage R Q t - 1‖ := by
    have h1 : (1 - tiltedUnitAverage R Q t).re ≤ ‖1 - tiltedUnitAverage R Q t‖ :=
      Complex.re_le_norm _
    rw [norm_sub_rev] at h1
    simpa using h1
  have hre : 1 - ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| ≤ (tiltedUnitAverage R Q t).re := by
    linarith
  exact ⟨hre, hre.trans (Complex.re_le_norm _)⟩

/-- If `R.Z ≠ 0` and `chargeMomentAbs R Q = 0`, then `tiltedUnitAverage R Q t = 1`
(hence nonzero) for every `t : ℝ`. -/
theorem tiltedUnitAverage_eq_one_of_chargeMomentAbs_eq_zero {n : Side} {F : ℕ}
    (R : Regulator n F) (Q : C(Grid n, ℝ)) (hZ : R.Z ≠ 0)
    (hM : chargeMomentAbs R Q = 0) (t : ℝ) :
    tiltedUnitAverage R Q t = 1 := by
  have h0 : tiltedUnitAverage R Q 0 = 1 := by
    rw [tiltedUnitAverage_zero]
    exact (average_one_iff R).mpr hZ
  have hlip := norm_tiltedUnitAverage_sub_le R Q t 0
  rw [h0, hM, mul_zero, zero_mul] at hlip
  have hnorm0 : ‖tiltedUnitAverage R Q t - 1‖ = 0 := le_antisymm hlip (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Sharp Lipschitz-radius nonvanishing theorem when `R.Z ≠ 0` and `0 < chargeMomentAbs R Q`:
for every `t : ℝ` with `|t| < ‖R.Z‖ / chargeMomentAbs R Q`, both
`0 < (tiltedUnitAverage R Q t).re` and `tiltedUnitAverage R Q t ≠ 0` hold. -/
theorem tiltedUnitAverage_re_pos_and_ne_zero_of_lt_ratio {n : Side} {F : ℕ}
    (R : Regulator n F) (Q : C(Grid n, ℝ)) (hZ : R.Z ≠ 0)
    (hM : 0 < chargeMomentAbs R Q) {t : ℝ}
    (ht : |t| < ‖R.Z‖ / chargeMomentAbs R Q) :
    0 < (tiltedUnitAverage R Q t).re ∧ tiltedUnitAverage R Q t ≠ 0 := by
  have hZpos : 0 < ‖R.Z‖ := norm_pos_iff.mpr hZ
  have hmul : chargeMomentAbs R Q * |t| < ‖R.Z‖ := by
    have h := (lt_div_iff₀' hM).mp ht
    linarith
  have hprod : ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| < 1 := by
    rw [mul_assoc, inv_mul_lt_iff₀ hZpos, mul_one]
    exact hmul
  have hre : 0 < (tiltedUnitAverage R Q t).re := by
    linarith [(one_sub_lip_le_re_and_norm_tiltedUnitAverage R Q hZ t).1]
  refine ⟨hre, ?_⟩
  intro hzero
  rw [hzero, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Branch-free explicit local nonvanishing radius when `R.Z ≠ 0`: setting
`δ := ‖R.Z‖ / (chargeMomentAbs R Q + 1) > 0`, for every `t : ℝ` with `|t| < δ` we have
`0 < (tiltedUnitAverage R Q t).re` and `tiltedUnitAverage R Q t ≠ 0`. -/
theorem tiltedUnitAverage_re_pos_and_ne_zero_on_explicit_radius {n : Side} {F : ℕ}
    (R : Regulator n F) (Q : C(Grid n, ℝ)) (hZ : R.Z ≠ 0) :
    let δ : ℝ := ‖R.Z‖ / (chargeMomentAbs R Q + 1)
    0 < δ ∧ ∀ t : ℝ, |t| < δ →
      0 < (tiltedUnitAverage R Q t).re ∧ tiltedUnitAverage R Q t ≠ 0 := by
  intro δ
  have hZpos : 0 < ‖R.Z‖ := norm_pos_iff.mpr hZ
  have hM0 : 0 ≤ chargeMomentAbs R Q := chargeMomentAbs_nonneg R Q
  have hden : 0 < chargeMomentAbs R Q + 1 := by linarith
  refine ⟨div_pos hZpos hden, fun t ht => ?_⟩
  have h1 : (chargeMomentAbs R Q + 1) * |t| < ‖R.Z‖ := (lt_div_iff₀' hden).mp ht
  have h2 : chargeMomentAbs R Q * |t| ≤ (chargeMomentAbs R Q + 1) * |t| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h3 : ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| < 1 := by
    rw [mul_assoc, inv_mul_lt_iff₀ hZpos, mul_one]
    exact lt_of_le_of_lt h2 h1
  have hre : 0 < (tiltedUnitAverage R Q t).re := by
    linarith [(one_sub_lip_le_re_and_norm_tiltedUnitAverage R Q hZ t).1]
  refine ⟨hre, ?_⟩
  intro hzero
  rw [hzero, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Coarser explicit radius when `R.Z ≠ 0`, in terms of `‖R.Z‖`, `Qmax > 0`
(`∀ U, |Q U| ≤ Qmax`), and `totalAbsWeight R`: `0 < ‖R.Z‖ / (Qmax * totalAbsWeight R)`
and for every `t` with `|t| < ‖R.Z‖ / (Qmax * totalAbsWeight R)`,
`0 < (tiltedUnitAverage R Q t).re` and `tiltedUnitAverage R Q t ≠ 0`. -/
theorem tiltedUnitAverage_ne_zero_of_lt_coarse_radius {n : Side} {F : ℕ}
    (R : Regulator n F) (Q : C(Grid n, ℝ)) (hZ : R.Z ≠ 0)
    {Qmax : ℝ} (hQmax : 0 < Qmax) (hQ : ∀ U : Grid n, |Q U| ≤ Qmax) :
    let δ : ℝ := ‖R.Z‖ / (Qmax * totalAbsWeight R)
    0 < δ ∧ ∀ t : ℝ, |t| < δ →
      0 < (tiltedUnitAverage R Q t).re ∧ tiltedUnitAverage R Q t ≠ 0 := by
  intro δ
  have hZpos : 0 < ‖R.Z‖ := norm_pos_iff.mpr hZ
  have hWpos : 0 < totalAbsWeight R := lt_of_lt_of_le hZpos (norm_Z_le_totalAbsWeight R)
  have hden : 0 < Qmax * totalAbsWeight R := mul_pos hQmax hWpos
  refine ⟨div_pos hZpos hden, fun t ht => ?_⟩
  have hMle : chargeMomentAbs R Q ≤ Qmax * totalAbsWeight R :=
    chargeMomentAbs_le_mul_totalAbsWeight R Q hQ
  have h1 : Qmax * totalAbsWeight R * |t| < ‖R.Z‖ := (lt_div_iff₀' hden).mp ht
  have h2 : chargeMomentAbs R Q * |t| ≤ Qmax * totalAbsWeight R * |t| :=
    mul_le_mul_of_nonneg_right hMle (abs_nonneg _)
  have h3 : ‖R.Z‖⁻¹ * chargeMomentAbs R Q * |t| < 1 := by
    rw [mul_assoc, inv_mul_lt_iff₀ hZpos, mul_one]
    exact lt_of_le_of_lt h2 h1
  have hre : 0 < (tiltedUnitAverage R Q t).re := by
    linarith [(one_sub_lip_le_re_and_norm_tiltedUnitAverage R Q hZ t).1]
  refine ⟨hre, ?_⟩
  intro hzero
  rw [hzero, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- Under the additional hypothesis that `R.gaugeRate` is pointwise nonnegative with
`0 < R.Z.re` and `∀ U, |Q U| ≤ Qmax` (`0 < Qmax`), the cosine real-part bound yields
`0 < (tiltedUnitAverage R Q t).re` and `tiltedUnitAverage R Q t ≠ 0` on
`|t| < Real.pi / (2 * Qmax)`. -/
theorem tiltedUnitAverage_re_pos_of_nonneg_gaugeRate {n : Side} {F : ℕ}
    (R : Regulator n F) (Q : C(Grid n, ℝ))
    (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U) (hZpos : 0 < R.Z.re)
    {Qmax : ℝ} (hQmax : 0 < Qmax) (hQ : ∀ U : Grid n, |Q U| ≤ Qmax)
    {t : ℝ} (ht : |t| < Real.pi / (2 * Qmax)) :
    0 < (tiltedUnitAverage R Q t).re ∧ tiltedUnitAverage R Q t ≠ 0 := by
  have hZne : R.Z ≠ 0 := (average_one_iff R).mp (average_one_of_re_pos R hZpos)
  have hangle : |t| * Qmax < Real.pi / 2 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Qmax)).mp ht
    linarith
  have hcos_pos : 0 < Real.cos (|t| * Qmax) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg (abs_nonneg t) (le_of_lt hQmax), Real.pi_pos],
      hangle⟩
  have hre_Z : (tiltedZ R Q t).re =
      ∫ U : Grid n, Real.cos (t * Q U) * R.gaugeRate U ∂prior su n := by
    rw [tiltedZ_eq_integral]
    have hcomm := Complex.reCLM.integral_comp_comm (integrable_tilted_integrand R Q t)
    change (∫ U : Grid n,
        (Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ)).re ∂prior su n) =
      (∫ U : Grid n,
        Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (R.gaugeRate U : ℂ) ∂prior su n).re at hcomm
    rw [← hcomm]
    congr 1
    funext U
    have hmul : Complex.I * (t : ℂ) * (Q U : ℂ) = ((t * Q U : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre_int_ge : Real.cos (|t| * Qmax) * R.Z.re ≤ (tiltedZ R Q t).re := by
    have hZre : R.Z.re = ∫ U : Grid n, R.gaugeRate U ∂prior su n := by
      rw [R.partition, Complex.ofReal_re]
    rw [hre_Z, hZre, ← integral_const_mul]
    have hcont_rhs : Continuous (fun U : Grid n => Real.cos (t * Q U) * R.gaugeRate U) := by
      have h1 := R.continuous_gaugeRate
      fun_prop
    have hint_lhs : Integrable (fun U : Grid n => Real.cos (|t| * Qmax) * R.gaugeRate U) (prior su n) :=
      (R.continuous_gaugeRate.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    have hint_rhs : Integrable (fun U : Grid n => Real.cos (t * Q U) * R.gaugeRate U) (prior su n) :=
      hcont_rhs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine integral_mono hint_lhs hint_rhs fun U => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hgr U)
    have hle1 : |t * Q U| ≤ |t| * Qmax := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hQ U) (abs_nonneg t)
    rw [← Real.cos_abs (t * Q U)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, le_trans hle1 (by linarith [Real.pi_pos])⟩
      ⟨mul_nonneg (abs_nonneg t) (le_of_lt hQmax), by linarith [Real.pi_pos]⟩ hle1
  have hre_avg : (tiltedUnitAverage R Q t).re = (R.Z.re)⁻¹ * (tiltedZ R Q t).re := by
    rw [tiltedUnitAverage_eq_inv_mul_tiltedZ, R.Z_real, ← Complex.ofReal_inv]
    simp
  have hre_pos : 0 < (tiltedUnitAverage R Q t).re := by
    rw [hre_avg]
    exact mul_pos (inv_pos.mpr hZpos) (lt_of_lt_of_le (mul_pos hcos_pos hZpos) hre_int_ge)
  refine ⟨hre_pos, ?_⟩
  intro hzero
  rw [hzero, Complex.zero_re] at hre_pos
  exact lt_irrefl 0 hre_pos

/-- Exact characterization of when `nonvanishingDomain R Q` contains a neighborhood of `0`
(integrating the normalization criterion from `T002-02`): the following are mutually
equivalent:
1. `∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → tiltedUnitAverage R Q t ≠ 0` (equivalently
   `nonvanishingDomain R Q ∈ 𝓝 (0 : ℝ)`);
2. `0 ∈ nonvanishingDomain R Q`;
3. `R.Z ≠ 0`;
4. `R.average 1 = 1`;
5. `R.Z.re ≠ 0`. -/
theorem nonvanishing_near_zero_iff {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) :
    ((∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → tiltedUnitAverage R Q t ≠ 0) ↔ R.Z ≠ 0) ∧
    (nonvanishingDomain R Q ∈ 𝓝 (0 : ℝ) ↔ R.Z ≠ 0) ∧
    ((0 : ℝ) ∈ nonvanishingDomain R Q ↔ R.Z ≠ 0) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → tiltedUnitAverage R Q t ≠ 0) ↔ R.average 1 = 1) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → tiltedUnitAverage R Q t ≠ 0) ↔ R.Z.re ≠ 0) := by
  have h0 : (0 : ℝ) ∈ nonvanishingDomain R Q ↔ R.Z ≠ 0 := by
    constructor
    · intro hmem hZ
      exact hmem (tiltedUnitAverage_eq_zero_of_Z_eq_zero R Q hZ 0)
    · intro hZ
      change tiltedUnitAverage R Q 0 ≠ 0
      rw [tiltedUnitAverage_zero, (average_one_iff R).mpr hZ]
      exact one_ne_zero
  have hrad : (∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → tiltedUnitAverage R Q t ≠ 0) ↔ R.Z ≠ 0 := by
    constructor
    · rintro ⟨δ, hδ, hne⟩
      exact h0.mp (hne 0 (by simpa using hδ))
    · intro hZ
      rcases tiltedUnitAverage_re_pos_and_ne_zero_on_explicit_radius R Q hZ with ⟨hδ, hball⟩
      exact ⟨‖R.Z‖ / (chargeMomentAbs R Q + 1), hδ, fun t ht => (hball t ht).2⟩
  have hnhds : nonvanishingDomain R Q ∈ 𝓝 (0 : ℝ) ↔ R.Z ≠ 0 := by
    constructor
    · intro hmem
      exact h0.mp (mem_of_mem_nhds hmem)
    · intro hZ
      exact (isOpen_nonvanishingDomain R Q).mem_nhds (h0.mpr hZ)
  refine ⟨hrad, hnhds, h0, ?_, ?_⟩
  · rw [hrad, average_one_iff]
  · rw [hrad, ← average_one_iff, average_one_iff_re_ne_zero]

/-! ## 4. Normalized tilted functional and equivalence with raw normalization -/

/-- Unconditional equivalence under Lean's total inverse (`0⁻¹ = 0`):
`tiltedUnitAverage R Q t ≠ 0` holds if and only if `R.Z ≠ 0 ∧ tiltedZ R Q t ≠ 0`. -/
theorem tiltedUnitAverage_ne_zero_iff {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t : ℝ) :
    tiltedUnitAverage R Q t ≠ 0 ↔ R.Z ≠ 0 ∧ tiltedZ R Q t ≠ 0 := by
  rw [tiltedUnitAverage_eq_inv_mul_tiltedZ, mul_ne_zero_iff, ne_eq, inv_eq_zero, ← ne_eq]

/-- The normalized tilted functional maps `1` to `1` if and only if
`tiltedUnitAverage R Q t ≠ 0` (i.e., `t ∈ nonvanishingDomain R Q`). -/
theorem tiltedFunctional_one_iff {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (t : ℝ) :
    tiltedFunctional R Q t 1 = 1 ↔ tiltedUnitAverage R Q t ≠ 0 := by
  change (tiltedUnitAverage R Q t)⁻¹ * R.average (tiltInsertion Q t * 1) = 1 ↔ _
  rw [mul_one]
  change (tiltedUnitAverage R Q t)⁻¹ * tiltedUnitAverage R Q t = 1 ↔ _
  constructor
  · intro h1 h0
    rw [h0, inv_zero, zero_mul] at h1
    exact zero_ne_one h1
  · exact inv_mul_cancel₀

/-- Whenever `R.Z ≠ 0`, `tiltedFunctional R Q t` coincides identically with
`rawTiltedFunctional R Q t` for all `t : ℝ` (both on `nonvanishingDomain R Q`, where
both preserve `1`, and at zeros of `tiltedZ R Q t`, where both evaluate to `0` under
Lean's total inverse). -/
theorem tiltedFunctional_eq_rawTiltedFunctional {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (hZ : R.Z ≠ 0) (t : ℝ) :
    tiltedFunctional R Q t = rawTiltedFunctional R Q t := by
  ext x
  change (R.Z⁻¹ * tiltedZ R Q t)⁻¹ * (R.Z⁻¹ * R.raw (tiltInsertion Q t * x)) =
    (tiltedZ R Q t)⁻¹ * R.raw (tiltInsertion Q t * x)
  rw [mul_inv, inv_inv]
  calc (R.Z * (tiltedZ R Q t)⁻¹) * (R.Z⁻¹ * R.raw (tiltInsertion Q t * x))
      = (R.Z * R.Z⁻¹) * ((tiltedZ R Q t)⁻¹ * R.raw (tiltInsertion Q t * x)) := by ring
    _ = 1 * ((tiltedZ R Q t)⁻¹ * R.raw (tiltInsertion Q t * x)) := by rw [mul_inv_cancel₀ hZ]
    _ = (tiltedZ R Q t)⁻¹ * R.raw (tiltInsertion Q t * x) := one_mul _

/-- When `R.Z = 0`, `tiltedFunctional R Q t` is identically the zero functional for every
`t : ℝ` (even if `tiltedZ R Q t ≠ 0` at some `t ≠ 0`). -/
theorem tiltedFunctional_eq_zero_of_Z_eq_zero {n : Side} {F : ℕ} (R : Regulator n F)
    (Q : C(Grid n, ℝ)) (hZ : R.Z = 0) (t : ℝ) :
    tiltedFunctional R Q t = 0 := by
  ext x
  change (tiltedUnitAverage R Q t)⁻¹ * R.average (tiltInsertion Q t * x) = 0
  rw [tiltedUnitAverage_eq_zero_of_Z_eq_zero R Q hZ t, inv_zero, zero_mul]

/-! ## 5. Abstract compact-measure-space countermodels (limits of the local domain) -/

/-- Abstract two-point strictly positive weight countermodel (both quantized and
non-quantized charges): on `Bool` with symmetric probability measure
`μ = (1/2) δ_false + (1/2) δ_true`, unit weight `1 > 0`, and `Q_α(b) = if b then α else -α`,
for all `α, t : ℝ` the tilted integral equals `Real.cos (α * t)` (so `Z α 0 = 1`); for every
`α > 0`, it vanishes at `t = Real.pi / (2 * α)`; and for every `δ > 0`, there exist `m : ℕ`
with `0 < m` and `t : ℝ` with `|t| < δ` such that `Z (m : ℝ) t = 0`, ruling out any
`m`-independent neighborhood of `0`. -/
theorem abstract_positive_weight_zeros_and_shrinking_radius :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let Z : ℝ → ℝ → ℂ := fun α t =>
      ∫ b : Bool, Complex.exp (Complex.I * (t : ℂ) * ((if b then α else -α : ℝ) : ℂ)) ∂μ
    IsProbabilityMeasure μ ∧
      (∀ α t : ℝ, Z α t = (Real.cos (α * t) : ℂ)) ∧
      (∀ α : ℝ, 0 < α → Z α (Real.pi / (2 * α)) = 0) ∧
      (∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∃ t : ℝ, |t| < δ ∧ Z (m : ℝ) t = 0) := by
  intro μ Z
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]
  haveI : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  haveI : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have hZ_eq : ∀ α t : ℝ, Z α t = (Real.cos (α * t) : ℂ) := by
    intro α t
    have hcont : Continuous
        (fun b : Bool => Complex.exp (Complex.I * (t : ℂ) * ((if b then α else -α : ℝ) : ℂ))) :=
      continuous_of_discreteTopology
    have h1 := hcont.integrable_of_hasCompactSupport
      (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac false) (HasCompactSupport.of_compactSpace _)
    have h2 := hcont.integrable_of_hasCompactSupport
      (μ := (1 / 2 : ℝ≥0∞) • Measure.dirac true) (HasCompactSupport.of_compactSpace _)
    change (∫ b : Bool,
        Complex.exp (Complex.I * (t : ℂ) * ((if b then α else -α : ℝ) : ℂ)) ∂μ) = _
    rw [show μ = (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true from rfl,
      integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    have htoReal : ((1 / 2 : ℝ≥0∞).toReal : ℂ) = (2 : ℂ)⁻¹ := by norm_num
    simp only [Bool.false_eq_true, ↓reduceIte, Complex.real_smul, htoReal]
    have ha : Complex.I * (t : ℂ) * (↑(-α) : ℂ) = -(((α * t : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    have hb : Complex.I * (t : ℂ) * (α : ℂ) = ((α * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [ha, hb, Complex.ofReal_cos, Complex.cos]
    ring
  have hzero : ∀ α : ℝ, 0 < α → Z α (Real.pi / (2 * α)) = 0 := by
    intro α hα
    rw [hZ_eq]
    have hmul : α * (Real.pi / (2 * α)) = Real.pi / 2 := by
      rw [mul_div_assoc', mul_comm (2 : ℝ) α, mul_div_mul_left _ _ (ne_of_gt hα)]
    rw [hmul, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hshrink : ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ ∃ t : ℝ, |t| < δ ∧ Z (m : ℝ) t = 0 := by
    intro δ hδ
    rcases exists_nat_gt (Real.pi / (2 * δ)) with ⟨k, hk⟩
    let m : ℕ := k + 1
    have hm_pos : 0 < m := Nat.succ_pos k
    have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    refine ⟨m, hm_pos, Real.pi / (2 * (m : ℝ)), ?_, hzero (m : ℝ) hm_real⟩
    have hpos_t : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
    rw [abs_of_pos hpos_t, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have hpi : Real.pi < (k : ℝ) * (2 * δ) := (div_lt_iff₀ (by positivity)).mp hk
    have hkm : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_succ k)
    nlinarith
  exact ⟨hprob, hZ_eq, hzero, hshrink⟩

/-- Abstract signed-weight countermodel on `Fin 3`: for any `t₀` with `0 < t₀` and
`t₀ < Real.pi / 2`, a bounded charge `|Q j| ≤ 1` and sign-changing real weight `w` give
`0 < c.re` and `c ≠ 0` (where `c = Z 0`), yet `c⁻¹ * Z t₀ = 0`. -/
theorem abstract_signed_weight_arbitrarily_small_zero (t₀ : ℝ)
    (ht₀ : 0 < t₀) (ht₀_lt : t₀ < Real.pi / 2) :
    let Q : Fin 3 → ℝ := ![-1, 0, 1]
    let w : Fin 3 → ℝ := ![1, -2 * Real.cos t₀, 1]
    let Z : ℝ → ℂ := fun t => (3 : ℂ)⁻¹ * ∑ j : Fin 3, Complex.exp (Complex.I * (t : ℂ) * (Q j : ℂ)) * (w j : ℂ)
    let c : ℂ := Z 0
    (∀ j : Fin 3, |Q j| ≤ 1) ∧
      0 < c.re ∧
      c ≠ 0 ∧
      c⁻¹ * Z t₀ = 0 := by
  intro Q w Z c
  have hQ : ∀ j : Fin 3, |Q j| ≤ 1 := by
    intro j
    fin_cases j <;> simp [Q]
  have hcos_lt : Real.cos t₀ < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
      ⟨le_of_lt ht₀, by linarith [Real.pi_pos]⟩ ht₀
    simpa [Real.cos_zero] using h
  have hZ_formula : ∀ t : ℝ, Z t = (((2 / 3 : ℝ) * (Real.cos t - Real.cos t₀) : ℝ) : ℂ) := by
    intro t
    change (3 : ℂ)⁻¹ * ∑ j : Fin 3,
      Complex.exp (Complex.I * (t : ℂ) * (Q j : ℂ)) * (w j : ℂ) = _
    rw [Fin.sum_univ_three]
    simp only [Q, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_zero, Complex.exp_zero, one_mul, mul_one]
    have hneg : Complex.I * (t : ℂ) * (-1 : ℂ) = -((t : ℂ) * Complex.I) := by ring
    have hpos : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
    rw [hneg, hpos, Complex.ofReal_sub, Complex.ofReal_cos t, Complex.cos]
    push_cast
    ring
  have hc_val : c = (((2 / 3 : ℝ) * (1 - Real.cos t₀) : ℝ) : ℂ) := by
    change Z 0 = _
    rw [hZ_formula 0, Real.cos_zero]
  have hc_re : 0 < c.re := by
    rw [hc_val, Complex.ofReal_re]
    linarith
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hc_re
    exact lt_irrefl 0 hc_re
  have hZt₀ : Z t₀ = 0 := by
    rw [hZ_formula t₀, sub_self, mul_zero, Complex.ofReal_zero]
  refine ⟨hQ, hc_re, hc_ne, ?_⟩
  rw [hZt₀, mul_zero]

/-- Abstract `c = 0` total-inverse hazard countermodel on `Bool`: with symmetric signed
weights `w(true) = 1`, `w(false) = -1` and `Q(true) = 1`, `Q(false) = -1`, the untilted
partition function vanishes (`Z 0 = 0`), so `(Z 0)⁻¹ * Z t = 0` for every `t : ℝ`, even
though `Z (Real.pi / 2) = Complex.I ≠ 0`. -/
theorem abstract_zero_partition_nonzero_tiltedZ :
    let Q : Bool → ℝ := fun b => if b then 1 else -1
    let w : Bool → ℝ := fun b => if b then 1 else -1
    let Z : ℝ → ℂ := fun t =>
      (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * (t : ℂ) * (Q true : ℂ)) * (w true : ℂ) +
        Complex.exp (Complex.I * (t : ℂ) * (Q false : ℂ)) * (w false : ℂ))
    Z 0 = 0 ∧
      (∀ t : ℝ, (Z 0)⁻¹ * Z t = 0) ∧
      Z (Real.pi / 2) = Complex.I ∧
      Z (Real.pi / 2) ≠ 0 := by
  intro Q w Z
  have hZ0 : Z 0 = 0 := by
    simp [Z, Q, w]
  have hF0 : ∀ t : ℝ, (Z 0)⁻¹ * Z t = 0 := by
    intro t
    rw [hZ0, inv_zero, zero_mul]
  have hZpi : Z (Real.pi / 2) = Complex.I := by
    dsimp only [Z, Q, w]
    simp only [↓reduceIte, Bool.false_eq_true, Complex.ofReal_one, Complex.ofReal_neg,
      mul_one, mul_neg]
    have h1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [h1, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
    simp
    ring
  exact ⟨hZ0, hF0, hZpi, by rw [hZpi]; exact Complex.I_ne_zero⟩

/-! ## 6. Headline characterization and provenance -/

/--
**Summary:** Headline characterization of the local nonvanishing domain near `t = 0` for
the complex charge tilt `tiltInsertion Q t` of a finite massive QCD regulator
`R : Regulator n F` with continuous real charge `Q : C(Grid n, ℝ)`:
1. `tiltedUnitAverage R Q : ℝ → ℂ` is continuous and `nonvanishingDomain R Q` is open in `ℝ`;
2. `nonvanishingDomain R Q` contains an open interval `(-δ, δ)` (`δ > 0`) if and only if
   `R.Z ≠ 0`, and if and only if `R.average 1 = 1` (via `T002-02`);
3. When `R.Z = 0`, `nonvanishingDomain R Q = ∅` and `tiltedFunctional R Q t = 0` for all `t : ℝ`;
4. When `R.Z ≠ 0`, the explicit radius `δ := ‖R.Z‖ / (chargeMomentAbs R Q + 1) > 0`
   guarantees `0 < (tiltedUnitAverage R Q t).re` and `tiltedUnitAverage R Q t ≠ 0` on
   `|t| < δ`, `tiltedFunctional R Q t = rawTiltedFunctional R Q t` for all `t : ℝ`, and
   `tiltedFunctional R Q t 1 = 1` for every `t ∈ nonvanishingDomain R Q`.
- **Upstream Source:** `YM.Massive.Finite.Core` (`joint`, `Regulator`, `Regulator.raw`,
  `Regulator.Z`, `Regulator.average`, `Regulator.Z_real`, `Regulator.gaugeRate`,
  `Regulator.gaugeRate_complex`, `Regulator.continuous_gaugeRate`, `Regulator.partition`),
  `YM.QCD.Group` (`su`), `YM.QCD.Lattice.Cut` (`Insertion`, `Fields`),
  `YM.QCD.Lattice.Stencil` (`Grid`), `YM.Wilson.Law` (`prior`), `YM.Lattice.Site` (`Side`).
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/
theorem tilted_nonvanishing_domain_characterization {n : Side} {F : ℕ}
    (R : Regulator n F) (Q : C(Grid n, ℝ)) :
    Continuous (tiltedUnitAverage R Q) ∧
    IsOpen (nonvanishingDomain R Q) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → tiltedUnitAverage R Q t ≠ 0) ↔ R.Z ≠ 0) ∧
    ((∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → tiltedUnitAverage R Q t ≠ 0) ↔ R.average 1 = 1) ∧
    (R.Z = 0 → nonvanishingDomain R Q = ∅ ∧ ∀ t : ℝ, tiltedFunctional R Q t = 0) ∧
    (R.Z ≠ 0 →
      (0 < ‖R.Z‖ / (chargeMomentAbs R Q + 1) ∧
        ∀ t : ℝ, |t| < ‖R.Z‖ / (chargeMomentAbs R Q + 1) →
          0 < (tiltedUnitAverage R Q t).re ∧ tiltedUnitAverage R Q t ≠ 0) ∧
      (∀ t : ℝ, tiltedFunctional R Q t = rawTiltedFunctional R Q t) ∧
      (∀ t : ℝ, t ∈ nonvanishingDomain R Q → tiltedFunctional R Q t 1 = 1)) := by
  rcases nonvanishing_near_zero_iff R Q with ⟨h1, _, _, h2, _⟩
  refine ⟨continuous_tiltedUnitAverage R Q, isOpen_nonvanishingDomain R Q, h1, h2, ?_, ?_⟩
  · intro hZ
    exact ⟨nonvanishingDomain_eq_empty_of_Z_eq_zero R Q hZ,
      tiltedFunctional_eq_zero_of_Z_eq_zero R Q hZ⟩
  · intro hZ
    exact ⟨tiltedUnitAverage_re_pos_and_ne_zero_on_explicit_radius R Q hZ,
      tiltedFunctional_eq_rawTiltedFunctional R Q hZ,
      fun t ht => (tiltedFunctional_one_iff R Q t).mpr ht⟩

def t002_10_provenance : LeanProvenance where
  localDecl := ``tilted_nonvanishing_domain_characterization
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.joint },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.raw },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z_real },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate_complex },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.continuous_gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Insertion },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.Fields },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_10_provenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
