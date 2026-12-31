/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_12
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Connected.PathConnected

/-!
# T002-15: Continuous integer-valued charges on the `SU(3)` lattice configuration space

Consults `YM.QCD.Lat.Grid` in `YM.QCD.Lattice.Stencil`, `YM.QCD.su` in `YM.QCD.Group`,
`YM.Gauge.El` / `YM.Gauge.mat` in `YM.Gauge.MatrixGroup`, and the tilted average and
finite vacuum-energy curvature framework of
`LeanHEP.Topics.ContinuumQCD.Extensions.T002_10` and
`LeanHEP.Topics.ContinuumQCD.Extensions.T002_12`.

Scope disclaimer: Every charge result in this file applies solely to globally continuous
real-valued charges `Q : C(YM.QCD.Lat.Grid n, ℝ)` defined on the entire lattice configuration
space `Grid n`. No claim is made about discontinuous charges or charges defined only on a proper
subset (such as an admissibility-cut subspace) of `Grid n`, nor about continuum or
infinite-volume limits.

Main results proved in this file:

1. **Path-connectedness and connectedness of `su.El` (`SU(3)`) and `Grid n`:**
   Constructs the two `SU(2)` block embeddings `embed23` and `embed12` into `su.El`
   (parametrized by `(a, b) : ℂ × ℂ` with `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1`), proves that every
   `embed23 a b h` and `embed12 a b h` is joined to `1 : su.El` by the division-free polar
   path `t ↦ (cos(t φ) e^{i t α}, sin(t φ) e^{i t β})` (where `φ = Real.arccos ‖a‖`,
   `α = a.arg`, `β = b.arg`), and factors every `U : su.El` as a product of three embedded
   `SU(2)` elements `U = g₁⁻¹ * (g₂⁻¹ * W)` (guarding the single degenerate branch
   `r = √(‖U₁₀‖² + ‖U₂₀‖²) = 0` by `g₁ = 1`). This proves `PathConnectedSpace su.El`,
   `ConnectedSpace su.El`, `PathConnectedSpace (Grid n)`, and `ConnectedSpace (Grid n)`
   without leaving any topological property as an assumption.

2. **Exact characterization of globally continuous integer-valued charges on `Grid n`:**
   Proves that `Q : C(Grid n, ℝ)` satisfies `∀ U : Grid n, ∃ k : ℤ, Q U = (k : ℝ)` if and
   only if `∃ k : ℤ, ∀ U : Grid n, Q U = (k : ℝ)` (`continuous_intValued_iff_const`), and
   that the constant integer `k : ℤ` is unique (`continuous_intValued_existsUnique`, using
   nonemptiness of `Grid n`).

3. **Consequences for the tilted average (`T002_10`) and curvature formula (`T002_12`):**
   For any finite regulator `R : YM.Massive.Regulator n F` and any integer-valued continuous
   charge `Q : C(Grid n, ℝ)` (with unique integer value `k : ℤ`):
   - **Tilted average & tilted functional:** When `hZ : R.Z ≠ 0`,
     `tiltedUnitAverage R Q t = Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))` for all `t : ℝ`
     (hence `‖tiltedUnitAverage R Q t‖ = 1`, `tiltedUnitAverage R Q t ≠ 0`, `2π`-periodic in `t`,
     and in `Complex.slitPlane` whenever `|t * (k : ℝ)| < Real.pi`), while the normalized tilted
     functional is completely `t`-independent: `tiltedFunctional R Q t x = R.average x` for all
     `t : ℝ` and all `x : YM.QCD.Lat.Insertion n F`. When `R.Z = 0`,
     `T002_10.tiltedUnitAverage_eq_zero_of_Z_eq_zero` and
     `T002_10.tiltedFunctional_eq_zero_of_Z_eq_zero` already give `tiltedUnitAverage R Q t = 0`
     and `tiltedFunctional R Q t x = 0` for all `t, x` (for any continuous `Q`).
   - **Moments & curvature at zero:** When `hZ : R.Z ≠ 0` and `hV : 0 < V`, `T002_12`'s
     constant-charge theorem yields `firstMoment R Q = (k : ℂ)`, `secondMoment R Q = (k : ℂ) ^ 2`,
     `HasDerivAt (vacuumEnergyDensity R Q V) (-(Complex.I * (k : ℂ) / (V : ℂ))) 0`,
     `HasDerivAt (deriv (vacuumEnergyDensity R Q V)) 0 0`, and
     `iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = 0`, while the bare second-moment ratio
     `secondMoment R Q / (V : ℂ) = (k : ℂ) ^ 2 / (V : ℂ)` vanishes if and only if `k = 0`.
   - **Principal-branch profile, slit-plane window, and branch-cut behavior:** For all `t : ℝ`
     (and arbitrary `R, V`), `(vacuumEnergyDensity R Q V t).re = 0`. When `hZ : R.Z ≠ 0`, on
     the open central window `|t * (k : ℝ)| < Real.pi` we have
     `vacuumEnergyDensity R Q V t = -(Complex.I * (t : ℂ) * (k : ℂ) / (V : ℂ))`; when additionally
     `k ≠ 0`, at `t = Real.pi / (k : ℝ)` we have `tiltedUnitAverage R Q t = -1 ∉ Complex.slitPlane`
     and `vacuumEnergyDensity R Q V (2 * Real.pi / (k : ℝ)) = 0` (returning to `0` at
     `2 * Real.pi / (k : ℝ)`, departing from the linear continuation `-(Complex.I * t * k / V)`
     whenever `V ≠ 0`; when `V = 0` both vanish identically under Lean's total division).
   - **Unconditional curvature vanishing (including degenerate totalizations):**
     `HasDerivAt (deriv (vacuumEnergyDensity R Q V)) 0 0` and
     `iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = 0` hold for every `R : Regulator n F`
     and every `V : ℝ` (proved directly via local linearity on `|t * (k : ℝ)| < Real.pi` from
     `vacuumEnergyDensity_profile_of_intValued` when `R.Z ≠ 0` and `V ≠ 0`, and via totalized
     collapse `vacuumEnergyDensity R Q V ≡ 0` when `R.Z = 0` or `V = 0`).

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_15

open Filter MeasureTheory Set Topology
open YM (Gauge)
open YM.Lattice (Side)
open YM.QCD (su Hue Mat det_su)
open YM.QCD.Lat (Grid Insertion)
open YM.Massive
open LeanHEP.Topics.ContinuumQCD
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_11
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_12

/-! ## 1. Path-connectedness and connectedness of `su.El` (`SU(3)`) and `Grid n` -/

section TopologySU3

/-- Real-norm-squared identity for complex numbers in `ℂ`: `a * star a = ‖a‖ ^ 2`. -/
theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Real-norm-squared identity `star z * z = ‖z‖ ^ 2`. -/
theorem star_mul_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_eq_norm_sq]

/-- `su.mat U` typed explicitly as `Mat = Matrix (Fin 3) (Fin 3) ℂ` so `Fin.sum_univ_three`
and `Matrix.det_fin_three` apply directly without unfolding `su.repDim`. -/
def suMat (U : su.El) : Mat := su.mat U

@[simp]
theorem suMat_one : suMat (1 : su.El) = (1 : Mat) := su.mat_one

@[simp]
theorem suMat_mul (U V : su.El) : suMat (U * V) = suMat U * suMat V := su.mat_mul U V

@[simp]
theorem suMat_mul_star (U : su.El) : suMat U * star (suMat U) = (1 : Mat) := su.mat_mul_star U

@[simp]
theorem suMat_star_mul (U : su.El) : star (suMat U) * suMat U = (1 : Mat) := su.mat_star_mul U

@[simp]
theorem suMat_det (U : su.El) : (suMat U).det = 1 := det_su U

theorem suMat_injective : Function.Injective suMat := su.mat_injective

/-- Explicit `3 × 3` matrix embedding `SU(2)` into the `(1, 2)` block of `M₃(ℂ)`. -/
def embed23Mat (a b : ℂ) : Mat :=
  !![1, 0, 0;
     0, a, -star b;
     0, b, star a]

/-- Explicit `3 × 3` matrix embedding `SU(2)` into the `(0, 1)` block of `M₃(ℂ)`. -/
def embed12Mat (a b : ℂ) : Mat :=
  !![a, -star b, 0;
     b, star a, 0;
     0, 0, 1]

/-- For `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1`, `embed23Mat a b` is unitary. -/
theorem embed23Mat_mem_unitary {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    embed23Mat a b ∈ Matrix.unitaryGroup Hue ℂ := by
  have h1 : star a * a + star b * b = 1 := by
    rw [star_mul_eq_norm_sq, star_mul_eq_norm_sq, ← Complex.ofReal_add, h, Complex.ofReal_one]
  have h2 : a * star a + b * star b = 1 := by
    rw [mul_star_eq_norm_sq, mul_star_eq_norm_sq, ← Complex.ofReal_add, h, Complex.ofReal_one]
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed23Mat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_three]
  · exact h1
  · ring
  · ring
  · rw [add_comm]; exact h2

/-- For `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1`, `embed23Mat a b` has determinant `1`. -/
theorem embed23Mat_det {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    (embed23Mat a b).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [embed23Mat]
  have h2 : a * star a + b * star b = 1 := by
    rw [mul_star_eq_norm_sq, mul_star_eq_norm_sq, ← Complex.ofReal_add, h, Complex.ofReal_one]
  calc
    a * star a + star b * b = a * star a + b * star b := by ring
    _ = 1 := h2

/-- For `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1`, `embed12Mat a b` is unitary. -/
theorem embed12Mat_mem_unitary {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    embed12Mat a b ∈ Matrix.unitaryGroup Hue ℂ := by
  have h1 : star a * a + star b * b = 1 := by
    rw [star_mul_eq_norm_sq, star_mul_eq_norm_sq, ← Complex.ofReal_add, h, Complex.ofReal_one]
  have h2 : a * star a + b * star b = 1 := by
    rw [mul_star_eq_norm_sq, mul_star_eq_norm_sq, ← Complex.ofReal_add, h, Complex.ofReal_one]
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embed12Mat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_three]
  · exact h1
  · ring
  · ring
  · rw [add_comm]; exact h2

/-- For `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1`, `embed12Mat a b` has determinant `1`. -/
theorem embed12Mat_det {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    (embed12Mat a b).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [embed12Mat]
  have h2 : a * star a + b * star b = 1 := by
    rw [mul_star_eq_norm_sq, mul_star_eq_norm_sq, ← Complex.ofReal_add, h, Complex.ofReal_one]
  calc
    a * star a + star b * b = a * star a + b * star b := by ring
    _ = 1 := h2

/-- `(1, 2)`-block `SU(2)` embedding into `su.El`. -/
noncomputable def embed23 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : su.El :=
  ⟨⟨embed23Mat a b, embed23Mat_mem_unitary h⟩, embed23Mat_det h⟩

/-- `(0, 1)`-block `SU(2)` embedding into `su.El`. -/
noncomputable def embed12 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : su.El :=
  ⟨⟨embed12Mat a b, embed12Mat_mem_unitary h⟩, embed12Mat_det h⟩

@[simp]
theorem suMat_embed23 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    suMat (embed23 a b h) = embed23Mat a b := rfl

@[simp]
theorem suMat_embed12 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    suMat (embed12 a b h) = embed12Mat a b := rfl

/-- Polar path coordinate `a(t) = cos(t φ) exp(i t α)` for `φ = arccos ‖a‖`, `α = a.arg`. -/
noncomputable def polarA (a : ℂ) (t : ℝ) : ℂ :=
  ((Real.cos (t * Real.arccos ‖a‖) : ℝ) : ℂ) * Complex.exp ((t * a.arg : ℝ) * Complex.I)

/-- Polar path coordinate `b(t) = sin(t φ) exp(i t β)` for `φ = arccos ‖a‖`, `β = b.arg`. -/
noncomputable def polarB (a b : ℂ) (t : ℝ) : ℂ :=
  ((Real.sin (t * Real.arccos ‖a‖) : ℝ) : ℂ) * Complex.exp ((t * b.arg : ℝ) * Complex.I)

/-- Along the polar path, `‖polarA a t‖ ^ 2 + ‖polarB a b t‖ ^ 2 = 1` for every `t : ℝ`. -/
theorem norm_sq_polar (a b : ℂ) (t : ℝ) :
    ‖polarA a t‖ ^ 2 + ‖polarB a b t‖ ^ 2 = 1 := by
  unfold polarA polarB
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq (t * Real.arccos ‖a‖)

/-- Endpoints of the polar path when `‖a‖ ^ 2 + ‖b‖ ^ 2 = 1`: `(1, 0)` at `t = 0` and
`(a, b)` at `t = 1` (covering all degenerate cases `a = 0`, `b = 0`, `a = -1` without division). -/
theorem polar_endpoints {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    polarA a 0 = 1 ∧ polarB a b 0 = 0 ∧ polarA a 1 = a ∧ polarB a b 1 = b := by
  have ha_le : ‖a‖ ≤ 1 := by
    have hsq : ‖a‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg ‖b‖]
    exact le_of_sq_le_sq hsq (by norm_num)
  have ha_ge : -1 ≤ ‖a‖ := by linarith [norm_nonneg a]
  have hcos : Real.cos (Real.arccos ‖a‖) = ‖a‖ := Real.cos_arccos ha_ge ha_le
  have hsin : Real.sin (Real.arccos ‖a‖) = ‖b‖ := by
    rw [Real.sin_arccos]
    have hsub : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [hsub, Real.sqrt_sq (norm_nonneg b)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [polarA]
  · simp [polarB]
  · unfold polarA
    rw [one_mul, one_mul, hcos]
    exact Complex.norm_mul_exp_arg_mul_I a
  · unfold polarB
    rw [one_mul, one_mul, hsin]
    exact Complex.norm_mul_exp_arg_mul_I b

/-- Every `(1, 2)`-block `SU(2)` matrix `embed23 a b h` is joined by a continuous path in
`su.El` to the identity `1 : su.El`. -/
theorem joined_one_embed23 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    Joined (1 : su.El) (embed23 a b h) := by
  have hcont_mat : Continuous (fun t : unitInterval =>
      embed23Mat (polarA a (t : ℝ)) (polarB a b (t : ℝ))) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [embed23Mat, polarA, polarB] <;>
      fun_prop
  have hcont : Continuous (fun t : unitInterval =>
      embed23 (polarA a (t : ℝ)) (polarB a b (t : ℝ)) (norm_sq_polar a b (t : ℝ))) :=
    (hcont_mat.subtype_mk _).subtype_mk _
  rcases polar_endpoints h with ⟨hA0, hB0, hA1, hB1⟩
  refine ⟨⟨⟨fun t => embed23 (polarA a (t : ℝ)) (polarB a b (t : ℝ)) (norm_sq_polar a b (t : ℝ)),
    hcont⟩, ?_, ?_⟩⟩
  · apply suMat_injective
    change embed23Mat (polarA a 0) (polarB a b 0) = (1 : Mat)
    rw [hA0, hB0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [embed23Mat]
  · apply suMat_injective
    change embed23Mat (polarA a 1) (polarB a b 1) = embed23Mat a b
    rw [hA1, hB1]

/-- Every `(0, 1)`-block `SU(2)` matrix `embed12 a b h` is joined by a continuous path in
`su.El` to the identity `1 : su.El`. -/
theorem joined_one_embed12 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    Joined (1 : su.El) (embed12 a b h) := by
  have hcont_mat : Continuous (fun t : unitInterval =>
      embed12Mat (polarA a (t : ℝ)) (polarB a b (t : ℝ))) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [embed12Mat, polarA, polarB] <;>
      fun_prop
  have hcont : Continuous (fun t : unitInterval =>
      embed12 (polarA a (t : ℝ)) (polarB a b (t : ℝ)) (norm_sq_polar a b (t : ℝ))) :=
    (hcont_mat.subtype_mk _).subtype_mk _
  rcases polar_endpoints h with ⟨hA0, hB0, hA1, hB1⟩
  refine ⟨⟨⟨fun t => embed12 (polarA a (t : ℝ)) (polarB a b (t : ℝ)) (norm_sq_polar a b (t : ℝ)),
    hcont⟩, ?_, ?_⟩⟩
  · apply suMat_injective
    change embed12Mat (polarA a 0) (polarB a b 0) = (1 : Mat)
    rw [hA0, hB0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [embed12Mat]
  · apply suMat_injective
    change embed12Mat (polarA a 1) (polarB a b 1) = embed12Mat a b
    rw [hA1, hB1]

/-- Pointwise multiplication of two paths in the topological group `su.El`. -/
theorem joined_one_mul {x y : su.El} (hx : Joined (1 : su.El) x) (hy : Joined (1 : su.El) y) :
    Joined (1 : su.El) (x * y) := by
  rcases hx with ⟨px⟩
  rcases hy with ⟨py⟩
  refine ⟨⟨⟨fun t => px t * py t, px.continuous.mul py.continuous⟩, ?_, ?_⟩⟩
  · simp [px.source, py.source]
  · simp [px.target, py.target]

/-- Pointwise inversion of a path in the topological group `su.El`. -/
theorem joined_one_inv {x : su.El} (hx : Joined (1 : su.El) x) :
    Joined (1 : su.El) x⁻¹ := by
  rcases hx with ⟨px⟩
  refine ⟨⟨⟨fun t => (px t)⁻¹, px.continuous.inv⟩, ?_, ?_⟩⟩
  · simp [px.source]
  · simp [px.target]

/-- Column-norm identity for any `U : su.El`: `‖U₀ⱼ‖² + ‖U₁ⱼ‖² + ‖U₂ⱼ‖² = 1`. -/
theorem su_col_norm_sq (U : su.El) (j : Hue) :
    ‖suMat U 0 j‖ ^ 2 + ‖suMat U 1 j‖ ^ 2 + ‖suMat U 2 j‖ ^ 2 = 1 := by
  have hjj : (star (suMat U) * suMat U) j j = 1 := by
    rw [suMat_star_mul]
    simp
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hjj
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    star_mul_eq_norm_sq, ← Complex.ofReal_add] at hjj
  exact Complex.ofReal_injective (hjj.trans Complex.ofReal_one.symm)

/-- Row-norm identity for any `U : su.El`: `‖Uᵢ₀‖² + ‖Uᵢ₁‖² + ‖Uᵢ₂‖² = 1`. -/
theorem su_row_norm_sq (U : su.El) (i : Hue) :
    ‖suMat U i 0‖ ^ 2 + ‖suMat U i 1‖ ^ 2 + ‖suMat U i 2‖ ^ 2 = 1 := by
  have hii : (suMat U * star (suMat U)) i i = 1 := by
    rw [suMat_mul_star]
    simp
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hii
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    mul_star_eq_norm_sq, ← Complex.ofReal_add] at hii
  exact Complex.ofReal_injective (hii.trans Complex.ofReal_one.symm)

/-- Step 1 of the `SU(3)` factorization: for any `U : su.El`, there exists `g₁ : su.El`
joined to `1` such that `(g₁ * U)₂₀ = 0` (handling `(U₁₀, U₂₀) = (0, 0)` explicitly via `g₁ = 1`). -/
theorem exists_step1_su (U : su.El) :
    ∃ g₁ : su.El, Joined (1 : su.El) g₁ ∧ suMat (g₁ * U) 2 0 = 0 := by
  set u1 : ℂ := suMat U 1 0
  set u2 : ℂ := suMat U 2 0
  set r : ℝ := Real.sqrt (‖u1‖ ^ 2 + ‖u2‖ ^ 2)
  by_cases hr : r = 0
  · have hsum0 : ‖u1‖ ^ 2 + ‖u2‖ ^ 2 = 0 := by
      have hnonneg : 0 ≤ ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by positivity
      exact (Real.sqrt_eq_zero hnonneg).mp hr
    have hu2 : u2 = 0 := by
      have h2 : ‖u2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u1‖, sq_nonneg ‖u2‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    refine ⟨1, Joined.refl 1, ?_⟩
    rw [one_mul]
    exact hu2
  · have hsum_pos : 0 < ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by
      have hnonneg : 0 ≤ ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := by positivity
      have hne : ‖u1‖ ^ 2 + ‖u2‖ ^ 2 ≠ 0 := by
        intro h0
        apply hr
        simp [r, h0]
      exact lt_of_le_of_ne hnonneg hne.symm
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    have hr_sq : r ^ 2 = ‖u1‖ ^ 2 + ‖u2‖ ^ 2 := Real.sq_sqrt hsum_pos.le
    let a₁ : ℂ := star u1 / (r : ℂ)
    let b₁ : ℂ := -u2 / (r : ℂ)
    have hnorm : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = 1 := by
      dsimp only [a₁, b₁]
      rw [norm_div, norm_div, norm_star, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos, div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
    refine ⟨embed23 a₁ b₁ hnorm, joined_one_embed23 a₁ b₁ hnorm, ?_⟩
    rw [suMat_mul, suMat_embed23, Matrix.mul_apply, Fin.sum_univ_three]
    simp [embed23Mat]
    change b₁ * u1 + star a₁ * u2 = 0
    dsimp only [a₁, b₁]
    rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
    ring

/-- Step 2 of the `SU(3)` factorization: given `V : su.El` with `V₂₀ = 0`, there exists
`g₂ : su.El` joined to `1` such that `W := g₂ * V` has first column `(1, 0, 0)`. -/
theorem exists_step2_su (V : su.El) (hV20 : suMat V 2 0 = 0) :
    ∃ g₂ : su.El, Joined (1 : su.El) g₂ ∧
      suMat (g₂ * V) 0 0 = 1 ∧ suMat (g₂ * V) 1 0 = 0 ∧ suMat (g₂ * V) 2 0 = 0 := by
  set v0 : ℂ := suMat V 0 0
  set v1 : ℂ := suMat V 1 0
  have hcol := su_col_norm_sq V 0
  have hnorm01 : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = 1 := by
    have hv2 : ‖suMat V 2 0‖ ^ 2 = 0 := by simp [hV20]
    dsimp only [v0, v1]
    linarith
  let a₂ : ℂ := star v0
  let b₂ : ℂ := -v1
  have hnorm : ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 = 1 := by
    dsimp only [a₂, b₂]
    rw [norm_star, norm_neg]
    exact hnorm01
  refine ⟨embed12 a₂ b₂ hnorm, joined_one_embed12 a₂ b₂ hnorm, ?_, ?_, ?_⟩
  · rw [suMat_mul, suMat_embed12, Matrix.mul_apply, Fin.sum_univ_three]
    simp [embed12Mat]
    change a₂ * v0 + -(star b₂ * v1) = 1
    dsimp only [a₂, b₂]
    rw [star_neg, neg_mul, neg_neg, star_mul_eq_norm_sq, star_mul_eq_norm_sq,
      ← Complex.ofReal_add, hnorm01, Complex.ofReal_one]
  · rw [suMat_mul, suMat_embed12, Matrix.mul_apply, Fin.sum_univ_three]
    simp [embed12Mat]
    change b₂ * v0 + star a₂ * v1 = 0
    dsimp only [a₂, b₂]
    rw [star_star]
    ring
  · rw [suMat_mul, suMat_embed12, Matrix.mul_apply, Fin.sum_univ_three]
    simp [embed12Mat]
    exact hV20

/-- Step 3 of the `SU(3)` factorization: any `W : su.El` with first column `(1, 0, 0)`
is in the image of `embed23`, hence joined to `1 : su.El`. -/
theorem joined_one_of_first_col_e0 (W : su.El)
    (h00 : suMat W 0 0 = 1) (h10 : suMat W 1 0 = 0) (h20 : suMat W 2 0 = 0) :
    Joined (1 : su.El) W := by
  have hrow0 := su_row_norm_sq W 0
  rw [h00, norm_one, one_pow] at hrow0
  have h01 : suMat W 0 1 = 0 := by
    have hsq : ‖suMat W 0 1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖suMat W 0 1‖, sq_nonneg ‖suMat W 0 2‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have h02 : suMat W 0 2 = 0 := by
    have hsq : ‖suMat W 0 2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖suMat W 0 1‖, sq_nonneg ‖suMat W 0 2‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  set a : ℂ := suMat W 1 1
  set b : ℂ := suMat W 2 1
  set c : ℂ := suMat W 1 2
  set d : ℂ := suMat W 2 2
  have hnorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have hcol1 := su_col_norm_sq W 1
    rw [h01, norm_zero, zero_pow (by norm_num), zero_add] at hcol1
    exact hcol1
  have hab_sq : star a * a + star b * b = 1 := by
    rw [star_mul_eq_norm_sq, star_mul_eq_norm_sq, ← Complex.ofReal_add, hnorm, Complex.ofReal_one]
  have hdet1 : a * d - b * c = 1 := by
    have hdet := suMat_det W
    rw [Matrix.det_fin_three] at hdet
    simp only [h00, h10, h20, h01, h02, zero_mul, mul_zero, one_mul, sub_zero, add_zero] at hdet
    calc
      a * d - b * c = a * d - c * b := by ring
      _ = 1 := hdet
  have horth : star a * c + star b * d = 0 := by
    have h12 : (star (suMat W) * suMat W) 1 2 = 0 := by
      rw [suMat_star_mul]
      simp
    rw [Matrix.mul_apply, Fin.sum_univ_three] at h12
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      h01, h02, star_zero, zero_mul, zero_add] at h12
    exact h12
  have hd : d = star a := by
    calc
      d = (star a * a + star b * b) * d := by rw [hab_sq, one_mul]
      _ = star a * (a * d - b * c) + b * (star a * c + star b * d) := by ring
      _ = star a * 1 + b * 0 := by rw [hdet1, horth]
      _ = star a := by ring
  have hc : c = -star b := by
    calc
      c = (star a * a + star b * b) * c := by rw [hab_sq, one_mul]
      _ = a * (star a * c + star b * d) - star b * (a * d - b * c) := by ring
      _ = a * 0 - star b * 1 := by rw [horth, hdet1]
      _ = -star b := by ring
  have hWeq : W = embed23 a b hnorm := by
    apply suMat_injective
    rw [suMat_embed23]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [embed23Mat, h00, h01, h02, h10, h20, a, b, c, d, hc, hd]
  rw [hWeq]
  exact joined_one_embed23 a b hnorm

/-- Every `U : su.El` (`SU(3)`) is joined by a continuous path in `su.El` to `1 : su.El`. -/
theorem joined_one_su (U : su.El) : Joined (1 : su.El) U := by
  obtain ⟨g₁, hg₁, hV20⟩ := exists_step1_su U
  obtain ⟨g₂, hg₂, h00, h10, h20⟩ := exists_step2_su (g₁ * U) hV20
  have hW : Joined (1 : su.El) (g₂ * (g₁ * U)) := joined_one_of_first_col_e0 _ h00 h10 h20
  have hU_eq : U = g₁⁻¹ * (g₂⁻¹ * (g₂ * (g₁ * U))) := by group
  rw [hU_eq]
  exact joined_one_mul (joined_one_inv hg₁) (joined_one_mul (joined_one_inv hg₂) hW)

/-- `su.El` (`SU(3)`) is path-connected. -/
instance instPathConnectedSpace_su : PathConnectedSpace su.El where
  nonempty := ⟨1⟩
  joined U V := (joined_one_su U).symm.trans (joined_one_su V)

/-- `su.El` (`SU(3)`) is connected. -/
instance instConnectedSpace_su : ConnectedSpace su.El :=
  PathConnectedSpace.connectedSpace

/-- The full `SU(3)` lattice gauge configuration space `Grid n` is path-connected. -/
instance instPathConnectedSpace_grid (n : Side) : PathConnectedSpace (Grid n) :=
  inferInstanceAs (PathConnectedSpace (YM.Lattice.Edge (YM.Lattice.Site n) → su.El))

/-- The full `SU(3)` lattice gauge configuration space `Grid n` is connected. -/
instance instConnectedSpace_grid (n : Side) : ConnectedSpace (Grid n) :=
  PathConnectedSpace.connectedSpace

end TopologySU3

/-! ## 2. Characterization of continuous integer-valued charges on `Grid n` -/

section IntegerValuedCharges

variable {n : Side}

/-- Exact characterization: a globally continuous real charge `Q : C(Grid n, ℝ)` takes only
integer values (`∀ U, ∃ k : ℤ, Q U = (k : ℝ)`) if and only if `Q` is constant with some
integer value (`∃ k : ℤ, ∀ U, Q U = (k : ℝ)`). -/
theorem continuous_intValued_iff_const (Q : C(Grid n, ℝ)) :
    (∀ U : Grid n, ∃ k : ℤ, Q U = (k : ℝ)) ↔ ∃ k : ℤ, ∀ U : Grid n, Q U = (k : ℝ) := by
  constructor
  · intro hQ
    let U₀ : Grid n := fun _ => 1
    obtain ⟨k, hk⟩ := hQ U₀
    let S : Set (Grid n) := Q ⁻¹' {(k : ℝ)}
    have hne : S.Nonempty := ⟨U₀, hk⟩
    have hclosed : IsClosed S := isClosed_singleton.preimage Q.continuous
    have hS_eq : S = Q ⁻¹' Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) := by
      ext U
      simp only [S, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo]
      constructor
      · intro hU
        rw [hU]
        constructor <;> linarith
      · rintro ⟨hlo, hhi⟩
        obtain ⟨m, hm⟩ := hQ U
        rw [hm] at hlo hhi ⊢
        have hm_eq : m = k := by
          have h1 : (k : ℝ) - 1 < (m : ℝ) := by linarith
          have h2 : (m : ℝ) < (k : ℝ) + 1 := by linarith
          have h1' : k - 1 < m := by exact_mod_cast h1
          have h2' : m < k + 1 := by exact_mod_cast h2
          omega
        rw [hm_eq]
    have hopen : IsOpen S := by
      rw [hS_eq]
      exact isOpen_Ioo.preimage Q.continuous
    have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
    refine ⟨k, fun U => ?_⟩
    have hU : U ∈ S := by rw [huniv]; trivial
    exact hU
  · rintro ⟨k, hk⟩ U
    exact ⟨k, hk U⟩

/-- Uniqueness of the integer constant: every globally continuous integer-valued charge on
`Grid n` equals `(k : ℝ)` identically for a unique `k : ℤ`. -/
theorem continuous_intValued_existsUnique (Q : C(Grid n, ℝ))
    (hQ : ∀ U : Grid n, ∃ k : ℤ, Q U = (k : ℝ)) :
    ∃! k : ℤ, ∀ U : Grid n, Q U = (k : ℝ) := by
  obtain ⟨k, hk⟩ := (continuous_intValued_iff_const Q).mp hQ
  refine ⟨k, hk, fun m hm => ?_⟩
  let U₀ : Grid n := fun _ => 1
  have hEq : (m : ℝ) = (k : ℝ) := (hm U₀).symm.trans (hk U₀)
  exact_mod_cast hEq

end IntegerValuedCharges

/-! ## 3. Consequences for `tiltedUnitAverage`, `tiltedFunctional`, and `T002_12` curvature -/

section Consequences

variable {n : Side} {F : ℕ}

/-- Scalar-insertion identity for a constant charge `Q ≡ c`. -/
theorem tiltInsertion_const (c : ℝ) (t : ℝ) :
    tiltInsertion (n := n) (F := F) (ContinuousMap.const (Grid n) c) t =
      Complex.exp (Complex.I * (t : ℂ) * (c : ℂ)) • (1 : Insertion n F) := by
  ext U
  rfl

/-- Exact evaluation of `tiltedUnitAverage` and `tiltedFunctional` for any globally continuous
integer-valued charge `Q : C(Grid n, ℝ)` when `hZ : R.Z ≠ 0`:
- `tiltedUnitAverage R Q t = exp(i t k)` for all `t : ℝ` (pure phase of unit norm, never `0`,
  `2π`-periodic in `t`, and in `Complex.slitPlane` whenever `|t * k| < π`);
- `tiltedFunctional R Q t x = R.average x` for all `t : ℝ` and all `x : Insertion n F`
  (complete cancellation of the constant phase between numerator and denominator). -/
theorem tiltedAverage_of_intValued (R : Regulator n F) (Q : C(Grid n, ℝ))
    (hQ : ∀ U : Grid n, ∃ k : ℤ, Q U = (k : ℝ)) (hZ : R.Z ≠ 0) :
    ∃! k : ℤ,
      (∀ U : Grid n, Q U = (k : ℝ)) ∧
      (∀ t : ℝ, tiltedUnitAverage R Q t = Complex.exp (Complex.I * (t : ℂ) * (k : ℂ))) ∧
      (∀ t : ℝ, ‖tiltedUnitAverage R Q t‖ = 1) ∧
      (∀ t : ℝ, tiltedUnitAverage R Q t ≠ 0) ∧
      (∀ t : ℝ, tiltedUnitAverage R Q (t + 2 * Real.pi) = tiltedUnitAverage R Q t) ∧
      (∀ t : ℝ, |t * (k : ℝ)| < Real.pi → tiltedUnitAverage R Q t ∈ Complex.slitPlane) ∧
      (∀ (t : ℝ) (x : Insertion n F), tiltedFunctional R Q t x = R.average x) := by
  obtain ⟨k, hk, huniq⟩ := continuous_intValued_existsUnique Q hQ
  have hQconst : Q = ContinuousMap.const (Grid n) (k : ℝ) := by
    ext U
    exact hk U
  have htilt : ∀ t : ℝ,
      tiltInsertion (F := F) Q t =
        Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) • (1 : Insertion n F) := fun t => by
    rw [hQconst, tiltInsertion_const, Complex.ofReal_intCast]
  have hunit : ∀ t : ℝ,
      tiltedUnitAverage R Q t = Complex.exp (Complex.I * (t : ℂ) * (k : ℂ)) := fun t => by
    change R.average (tiltInsertion Q t) = _
    rw [htilt t, map_smul, R.average_one hZ, smul_eq_mul, mul_one]
  have hnorm : ∀ t : ℝ, ‖tiltedUnitAverage R Q t‖ = 1 := fun t => by
    rw [hunit t]
    have harg : Complex.I * (t : ℂ) * (k : ℂ) = (((t * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hne : ∀ t : ℝ, tiltedUnitAverage R Q t ≠ 0 := fun t => by
    rw [hunit t]
    exact Complex.exp_ne_zero _
  have hper : ∀ t : ℝ, tiltedUnitAverage R Q (t + 2 * Real.pi) = tiltedUnitAverage R Q t := fun t => by
    rw [hunit, hunit]
    have hexp :
        Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) * (k : ℂ) =
          Complex.I * (t : ℂ) * (k : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hslit : ∀ t : ℝ, |t * (k : ℝ)| < Real.pi → tiltedUnitAverage R Q t ∈ Complex.slitPlane := by
    intro t ht
    rw [hunit t]
    have harg : Complex.I * (t : ℂ) * (k : ℂ) = (((t * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.mem_slitPlane_iff]
    by_cases hre : 0 < (Complex.exp ((((t * (k : ℝ)) : ℝ) : ℂ) * Complex.I)).re
    · exact Or.inl hre
    · right
      rw [Complex.exp_ofReal_mul_I_im]
      rw [Complex.exp_ofReal_mul_I_re] at hre
      have hlt := abs_lt.mp ht
      intro hsin0
      rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨m, hm⟩
      have hm0 : m = 0 := by
        have h1 : -1 < (m : ℝ) := by nlinarith [Real.pi_pos]
        have h2 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
        have h2' : m < (1 : ℤ) := by exact_mod_cast h2
        omega
      subst hm0
      simp only [Int.cast_zero, zero_mul] at hm
      rw [← hm, Real.cos_zero] at hre
      linarith
  have hfunc : ∀ (t : ℝ) (x : Insertion n F), tiltedFunctional R Q t x = R.average x := fun t x => by
    change (tiltedUnitAverage R Q t)⁻¹ * R.average (tiltInsertion Q t * x) = R.average x
    rw [hunit t, htilt t, smul_mul_assoc, one_mul, map_smul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  exact ⟨k, ⟨hk, hunit, hnorm, hne, hper, hslit, hfunc⟩, fun m hm => huniq m hm.1⟩

/-- Exact moments, first derivative, connected curvature (`= 0`), and contrast with the bare
second-moment ratio `k² / V` for any globally continuous integer-valued charge `Q` under
`hZ : R.Z ≠ 0` and `hV : 0 < V`. -/
theorem curvature_of_intValued (R : Regulator n F) (Q : C(Grid n, ℝ)) (V : ℝ)
    (hQ : ∀ U : Grid n, ∃ k : ℤ, Q U = (k : ℝ)) (hZ : R.Z ≠ 0) (hV : 0 < V) :
    ∃! k : ℤ,
      (∀ U : Grid n, Q U = (k : ℝ)) ∧
      firstMoment R Q = (k : ℂ) ∧
      secondMoment R Q = (k : ℂ) ^ 2 ∧
      HasDerivAt (vacuumEnergyDensity R Q V) (-(Complex.I * (k : ℂ) / (V : ℂ))) 0 ∧
      HasDerivAt (deriv (vacuumEnergyDensity R Q V)) 0 0 ∧
      iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = 0 ∧
      (secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ) = 0 ∧
      secondMoment R Q / (V : ℂ) = (k : ℂ) ^ 2 / (V : ℂ) ∧
      (secondMoment R Q / (V : ℂ) = 0 ↔ k = 0) := by
  obtain ⟨k, hk, huniq⟩ := continuous_intValued_existsUnique Q hQ
  have hQconst : Q = ContinuousMap.const (Grid n) (k : ℝ) := by
    ext U
    exact hk U
  have hconst := vacuumEnergyDensity_const_charge R (k : ℝ) V hZ hV
  rw [← hQconst] at hconst
  rcases hconst with ⟨hm1, hm2, hd1, hd2, hcurv⟩
  simp only [Complex.ofReal_intCast] at hm1 hm2 hd1
  have hconn : (secondMoment R Q - firstMoment R Q ^ 2) / (V : ℂ) = 0 := by
    rw [hm1, hm2, sub_self, zero_div]
  have hbare : secondMoment R Q / (V : ℂ) = (k : ℂ) ^ 2 / (V : ℂ) := by
    rw [hm2]
  have hbare_iff : secondMoment R Q / (V : ℂ) = 0 ↔ k = 0 := by
    rw [hbare, div_eq_zero_iff]
    have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
    simp [hVc]
  exact ⟨k, ⟨hk, hm1, hm2, hd1, hd2, hcurv, hconn, hbare, hbare_iff⟩, fun m hm => huniq m hm.1⟩

/-- Principal-branch `vacuumEnergyDensity` behavior for a globally continuous integer-valued
charge `Q`:
- `(vacuumEnergyDensity R Q V t).re = 0` for ALL `t : ℝ`, `R : Regulator n F`, and `V : ℝ`;
- when `hZ : R.Z ≠ 0`, on the central slit-plane window `|t * k| < π` the principal branch is
  linear `-(i t k / V)`, while for `k ≠ 0` it hits the branch cut at `t = π / k`
  (`tiltedUnitAverage R Q (π / k) = -1 ∉ Complex.slitPlane`) and wraps back to `0` at
  `t = 2π / k`. -/
theorem vacuumEnergyDensity_profile_of_intValued (R : Regulator n F) (Q : C(Grid n, ℝ)) (V : ℝ)
    (hQ : ∀ U : Grid n, ∃ k : ℤ, Q U = (k : ℝ)) :
    ∃! k : ℤ,
      (∀ U : Grid n, Q U = (k : ℝ)) ∧
      (∀ t : ℝ, (vacuumEnergyDensity R Q V t).re = 0) ∧
      (R.Z ≠ 0 → ∀ t : ℝ, |t * (k : ℝ)| < Real.pi →
        vacuumEnergyDensity R Q V t = -(Complex.I * (t : ℂ) * (k : ℂ) / (V : ℂ))) ∧
      (R.Z ≠ 0 → k ≠ 0 →
        tiltedUnitAverage R Q (Real.pi / (k : ℝ)) = -1 ∧
        tiltedUnitAverage R Q (Real.pi / (k : ℝ)) ∉ Complex.slitPlane ∧
        vacuumEnergyDensity R Q V (2 * Real.pi / (k : ℝ)) = 0) := by
  obtain ⟨k, hk, huniq⟩ := continuous_intValued_existsUnique Q hQ
  have hre_all : ∀ t : ℝ, (vacuumEnergyDensity R Q V t).re = 0 := by
    intro t
    by_cases hZ : R.Z = 0
    · rw [(vacuumEnergyDensity_eq_zero_of_Z_eq_zero R Q V hZ).1 t, Complex.zero_re]
    · obtain ⟨k', hk', huniq'⟩ := tiltedAverage_of_intValued R Q hQ hZ
      have hnorm1 : ‖tiltedUnitAverage R Q t‖ = 1 := hk'.2.2.1 t
      have hlog_re : (Complex.log (tiltedUnitAverage R Q t)).re = 0 := by
        rw [Complex.log_re, hnorm1, Real.log_one]
      unfold vacuumEnergyDensity
      rw [Complex.neg_re, Complex.div_ofReal_re, hlog_re, zero_div, neg_zero]
  have hlin : R.Z ≠ 0 → ∀ t : ℝ, |t * (k : ℝ)| < Real.pi →
      vacuumEnergyDensity R Q V t = -(Complex.I * (t : ℂ) * (k : ℂ) / (V : ℂ)) := by
    intro hZ t ht
    obtain ⟨k', hk', _⟩ := tiltedAverage_of_intValued R Q hQ hZ
    have hkeq : k' = k := huniq k' hk'.1
    rw [hkeq] at hk'
    unfold vacuumEnergyDensity
    rw [hk'.2.1 t]
    have him : (Complex.I * (t : ℂ) * (k : ℂ)).im = t * (k : ℝ) := by
      have harg : Complex.I * (t : ℂ) * (k : ℂ) = (((t * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      simp
    have hlt := abs_lt.mp ht
    rw [Complex.log_exp (by linarith) (by linarith)]
  have hcut : R.Z ≠ 0 → k ≠ 0 →
      tiltedUnitAverage R Q (Real.pi / (k : ℝ)) = -1 ∧
      tiltedUnitAverage R Q (Real.pi / (k : ℝ)) ∉ Complex.slitPlane ∧
      vacuumEnergyDensity R Q V (2 * Real.pi / (k : ℝ)) = 0 := by
    intro hZ hk0
    obtain ⟨k', hk', _⟩ := tiltedAverage_of_intValued R Q hQ hZ
    have hkeq : k' = k := huniq k' hk'.1
    rw [hkeq] at hk'
    have hkc : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hpi : tiltedUnitAverage R Q (Real.pi / (k : ℝ)) = -1 := by
      rw [hk'.2.1 (Real.pi / (k : ℝ))]
      have harg : Complex.I * ((Real.pi / (k : ℝ) : ℝ) : ℂ) * (k : ℂ) = Real.pi * Complex.I := by
        rw [Complex.ofReal_div, Complex.ofReal_intCast]
        field_simp [hkc]
      rw [harg, Complex.exp_pi_mul_I]
    have hnot_slit : tiltedUnitAverage R Q (Real.pi / (k : ℝ)) ∉ Complex.slitPlane := by
      rw [hpi, Complex.mem_slitPlane_iff]
      norm_num
    have hwrap : vacuumEnergyDensity R Q V (2 * Real.pi / (k : ℝ)) = 0 := by
      unfold vacuumEnergyDensity
      rw [hk'.2.1 (2 * Real.pi / (k : ℝ))]
      have harg :
          Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * (k : ℂ) = 2 * Real.pi * Complex.I := by
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
        field_simp [hkc]
      rw [harg, Complex.exp_two_pi_mul_I, Complex.log_one, zero_div, neg_zero]
    exact ⟨hpi, hnot_slit, hwrap⟩
  exact ⟨k, ⟨hk, hre_all, hlin, hcut⟩, fun m hm => huniq m hm.1⟩

/-- Unconditional vanishing of `HasDerivAt (deriv (vacuumEnergyDensity R Q V)) 0 0` and
`iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = 0` for every globally continuous
integer-valued charge `Q`, every `R : Regulator n F`, and every `V : ℝ` (covering
`R.Z ≠ 0 ∧ V ≠ 0` genuinely via linearity on `|t * k| < π`, as well as the degenerate
totalized regimes `R.Z = 0` and `V = 0`). -/
theorem iteratedDeriv_two_eq_zero_of_intValued (R : Regulator n F) (Q : C(Grid n, ℝ)) (V : ℝ)
    (hQ : ∀ U : Grid n, ∃ k : ℤ, Q U = (k : ℝ)) :
    HasDerivAt (deriv (vacuumEnergyDensity R Q V)) 0 0 ∧
    iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = 0 := by
  by_cases hZ : R.Z = 0
  · have h0 := vacuumEnergyDensity_eq_zero_of_Z_eq_zero R Q V hZ
    exact ⟨h0.2.2.1, h0.2.2.2⟩
  · by_cases hV : V = 0
    · subst hV
      have h0 := vacuumEnergyDensity_eq_zero_of_V_eq_zero R Q
      exact ⟨h0.2.2.1, h0.2.2.2⟩
    · obtain ⟨k, hk, _⟩ := vacuumEnergyDensity_profile_of_intValued R Q V hQ
      have hlin := hk.2.2.1 hZ
      have hev : vacuumEnergyDensity R Q V =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => -(Complex.I * (t : ℂ) * (k : ℂ) / (V : ℂ)) := by
        have hcont : Continuous (fun t : ℝ => |t * (k : ℝ)|) := by fun_prop
        have h0 : |((0 : ℝ) * (k : ℝ))| < Real.pi := by simp [Real.pi_pos]
        have hnhds : ∀ᶠ t in 𝓝 (0 : ℝ), |t * (k : ℝ)| < Real.pi :=
          hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds h0)
        filter_upwards [hnhds] with t ht
        exact hlin t ht
      have hderiv_lin : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ => -(Complex.I * (s : ℂ) * (k : ℂ) / (V : ℂ)))
            (-(Complex.I * (k : ℂ) / (V : ℂ))) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
        have h2 := (((h1.const_mul Complex.I).mul_const (k : ℂ)).div_const (V : ℂ)).neg
        refine h2.congr_deriv ?_
        ring
      have hderiv_ev : deriv (vacuumEnergyDensity R Q V) =ᶠ[𝓝 (0 : ℝ)]
          fun _ : ℝ => -(Complex.I * (k : ℂ) / (V : ℂ)) := by
        filter_upwards [hev.eventuallyEq_nhds] with t ht
        rw [ht.deriv_eq, (hderiv_lin t).deriv]
      have hd2 : HasDerivAt (deriv (vacuumEnergyDensity R Q V)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (-(Complex.I * (k : ℂ) / (V : ℂ)))).congr_of_eventuallyEq hderiv_ev
      refine ⟨hd2, ?_⟩
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hd2.deriv

end Consequences

/-! ## 4. Signed upstream provenance record -/

/-- Pinned upstream declarations cited and used in `T002_15`. -/
def t002_15_sources : LeanProvenance where
  localDecl := ``continuous_intValued_iff_const
  sources := [
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.det_su },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.El },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat_injective },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat_mul },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat_mul_star },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat_star_mul },
    { moduleName := `YM.Gauge.MatrixGroup, declaration := ``YM.Gauge.mat_one },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average_one },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_15_sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_15
