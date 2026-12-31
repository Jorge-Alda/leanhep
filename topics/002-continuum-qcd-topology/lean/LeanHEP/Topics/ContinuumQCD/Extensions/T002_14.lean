/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_13
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_21
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# T002-14: Axial mass-phase logarithmic derivative of the single-flavor determinant at finite regulator

Consults `YM.QCD.Lat.bareD`, `YM.QCD.Lat.chirality`, and `YM.QCD.Lat.gamma5` in
`YM.QCD.Lattice.Stencil`, `YM.QCD.Lat.det_strict`, `YM.QCD.Lat.realD`, and `YM.QCD.Lat.det_sign`
in `YM.QCD.Lattice.Coercion`, `YM.QCD.Lat.continuous_bareD` in `YM.QCD.Lattice.Cut`, the spin-lift
and seam covariance machinery in `YM.QCD.Revolve`, and `YM.Massive.Regulator` in
`YM.Massive.Finite.Core`, building on `T002_10`, `T002_11`, `T002_12`, `T002_13`, and `T002_21`.

Fix a finite torus side `n : YM.Lattice.Side`, antiperiodic seam location `t : Site n`, real bare
mass `m : ℝ`, and gauge configuration `U : Grid n`. Replacing the single-flavor bare mass term
`(m : ℂ) • 1` in `bareD t U m` by `(m : ℂ) • (cos a • 1 + i sin a • chirality n)` defines the
smooth 1-parameter operator family
`axialD t U m a := ((m * Real.cos a : ℝ) : ℂ) • 1 + (Complex.I * ((m * Real.sin a : ℝ) : ℂ)) • chirality n + ∑ ax : Axis, (1 - singleHop t U ax)`
with `axialD t U m 0 = bareD t U m` and `detAxial t U m a := (axialD t U m a).det`.

Main results proved at fixed finite regulator (with **no** identification with a topological index
and **no** assumption of renormalization, continuum limit, or infinite-volume limit):

1. **Jacobi determinant formula and exact logarithmic derivative at `a = 0` (Section 1):**
   - Proves Jacobi's determinant derivative formula `hasDerivAt_det` for any differentiable family
     of finite square complex matrices: `HasDerivAt (fun a => (A a).det) ((A a₀).adjugate * A').trace a₀`.
   - Unconditionally (even where `(bareD t U m).det = 0`),
     `HasDerivAt (detAxial t U m) (Complex.I * (m : ℂ) * ((bareD t U m).adjugate * chirality n).trace) 0`
     (`hasDerivAt_detAxial_zero`).
   - Defining `logDerivDetAxial t U m := deriv (detAxial t U m) 0 / (bareD t U m).det`,
     `HasDerivAt (fun a => detAxial t U m a / (bareD t U m).det) (logDerivDetAxial t U m) 0` holds
     unconditionally in Lean (collapsing via `· / 0 = 0` at `det = 0`, `hasDerivAt_detAxial_div_zero`),
     and wherever `(bareD t U m).det ≠ 0`:
     `logDerivDetAxial t U m = Complex.I * (m : ℂ) * ((bareD t U m)⁻¹ * chirality n).trace`
     (`logDerivDetAxial_eq_trace_inv`) and
     `HasDerivAt (fun a => Complex.log (detAxial t U m a / (bareD t U m).det)) (logDerivDetAxial t U m) 0`
     (`hasDerivAt_log_detAxial_div_zero`, holding for both positive and negative real determinants;
     when `0 < (bareD t U m).det.re`, also
     `HasDerivAt (fun a => Complex.log (detAxial t U m a)) (logDerivDetAxial t U m) 0`,
     `hasDerivAt_log_detAxial_zero`).

2. **Purely imaginary logarithmic derivative vs. real phase-derivative charge (Section 2):**
   - From `gamma5` (`star (bareD t U m) = chirality n * bareD t U m * chirality n`),
     `(bareD t U m).adjugate * chirality n` is unconditionally Hermitian
     (`star_adjugate_mul_chirality`), so its trace is strictly real (`im = 0`), and wherever
     `(bareD t U m).det ≠ 0`, `((bareD t U m)⁻¹ * chirality n).trace` is strictly real
     (`trace_inv_mul_chirality_real`).
   - Consequently, the raw logarithmic derivative `logDerivDetAxial t U m` is **purely imaginary**
     (`(logDerivDetAxial t U m).re = 0` unconditionally, `logDerivDetAxial_re_eq_zero`), and for
     `(bareD t U m).det ≠ 0`, `logDerivDetAxial t U m` is real (`im = 0`) **if and only if** it
     vanishes (`m = 0 ∨ ((bareD t U m)⁻¹ * chirality n).trace = 0`, `logDerivDetAxial_isReal_iff`).
     Equivalently, `detAxial t U m (-a) = star (detAxial t U m a)` (`detAxial_conj`), so the
     modulus derivative vanishes (`HasDerivAt (fun a => ‖detAxial t U m a‖) 0 0` whenever
     `(bareD t U m).det ≠ 0`, `hasDerivAt_norm_detAxial_zero`) and the first-order variation at
     `a = 0` is purely a phase derivative.
   - Extracting the real phase-derivative charge
     `axialCharge t U m := (logDerivDetAxial t U m).im` yields
     `logDerivDetAxial t U m = Complex.I * (axialCharge t U m : ℂ)` and
     `(axialCharge t U m : ℂ) = -Complex.I * logDerivDetAxial t U m` unconditionally, and
     `axialCharge t U m = m * (((bareD t U m)⁻¹ * chirality n).trace).re` wherever
     `(bareD t U m).det ≠ 0` (`axialCharge_eq_trace_inv`), matching the `exp(i * t * Q(U))`
     convention of `T002_10`–`T002_12`.

3. **Exact global domain, continuity, and admissibility classification (Section 3):**
   - For every `n : Side`, `t : Site n`, and `m : ℝ`, the nonvanishing set
     `nonzeroDetSet t m := {U : Grid n | (bareD t U m).det ≠ 0}` is open in `Grid n`
     (`isOpen_nonzeroDetSet`), and both `logDerivDetAxial t · m` and `axialCharge t · m` are
     continuous on `nonzeroDetSet t m` (`continuousOn_logDerivDetAxial`, `continuousOn_axialCharge`).
   - **Exact global-domain dichotomy across all `n : Side`, `t : Site n`, and `m : ℝ`:**
     `(∀ U : Grid n, (bareD t U m).det ≠ 0) ↔ (m < -8 ∨ 0 < m)` (`nonzeroDetSet_eq_univ_iff`),
     using `YM.QCD.Lat.det_strict` for `0 < m`, `T002_21.det_pos_of_lt_neg_eight` for `m < -8`,
     and `T002_21.W_config n (Real.arccos (1 + m / 4))` for every `m ∈ [-8, 0]`.
   - Whenever `hm : m < -8 ∨ 0 < m`, `axialCharge t · m` is defined without singularities and
     continuous on all of `Grid n`, yielding an **admissible continuous real charge**
     `axialChargeMap t m hm : C(Grid n, ℝ)` for `T002-10`, `T002-11`, and `T002-12`.
   - At `m = 0`, `nonzeroDetSet t 0` is a proper open subset (`1 ∈ nonzeroDetSet t 0` while
     `T002_21.zeroModeConfig t ∉ nonzeroDetSet t 0`), and `axialD t U 0 a = bareD t U 0` is
     `a`-independent so both `logDerivDetAxial t U 0 = 0` and `axialCharge t U 0 = 0` identically
     on `nonzeroDetSet t 0`, admitting the trivial zero continuous extension
     `ContinuousMap.const (Grid n) (0 : ℝ)` across `{det = 0}` (`massless_charge_summary`).

4. **Exact `n = 1` formula, non-vanishing witness, and blow-up on all of `[-8, 0)` (Section 4):**
   - Evaluates `detAxial t (W_config 1 θ) m α` in closed form (`detAxial_side_one_W_poly`) and
     differentiates at `α = 0` to obtain
     `axialCharge t (W_config 1 θ) m = 64 * m * (1 + Real.cos θ) * Real.sin θ ^ 4 / (a * b * (a * b + 4 * Real.sin θ ^ 2) * (a * b + 8 * Real.sin θ ^ 2))`,
     where `a = m + 4 - 4 * Real.cos θ` and `b = m + 6 - 2 * Real.cos θ`,
     wherever `(bareD t (W_config 1 θ) m).det ≠ 0` (`axialCharge_side_one_W_eq`).
   - At `W_config 1 (Real.pi / 2)`, `axialCharge` is strictly nonzero for every `m < -8 ∨ 0 < m`
     (e.g. `64 / 58695` at `m = 1` and `-192 / 2185` at `m = -9`), proving that for every
     `m < -8 ∨ 0 < m` on `n = 1`, `axialChargeMap t m hm` is non-constant (since
     `axialCharge t 1 m = 0`) and raw `logDerivDetAxial` is NOT identically real on `Grid 1`.
   - For **every `m ∈ [-8, 0)`** (both `-8 < m < 0` and the endpoint `m = -8`) on `n = 1`,
     `|axialCharge t U m|` is unbounded on `nonzeroDetSet t m`
     (`unbounded_axialCharge_on_side_one_of_mem_Ico`, witnessed by `U = W_config 1 θ` with
     `θ ≠ Real.arccos (1 + m / 4)` arbitrarily close to `Real.arccos (1 + m / 4)`), proving that
     **no continuous extension `Q : C(Grid 1, ℝ)` exists**
     (`no_continuous_extension_on_side_one_of_mem_Ico`). Hence for every `t : Site 1` and
     every `m ≠ 0`, `axialCharge t · m` admits a continuous real extension to `Grid 1` (admissible
     for `T002-10` through `T002-12`) **if and only if** `m < -8 ∨ 0 < m`
     (`exists_continuous_extension_on_side_one_iff`).

5. **Reflection antisymmetry, seam independence, and first moment via `T002-13` (Section 5):**
   - For every `n : Side`, `a : Axis`, `b t t' : Site n`, `U : Grid n`, `m : ℝ`, and `α : ℝ`:
     `detAxial t (pull (Signed.mirror a) 0 U) m α = detAxial t' U m (-α)` (`detAxial_pull_mirror`),
     `axialCharge t (pull (Signed.mirror a) 0 U) m = -axialCharge t U m` (`axialCharge_pull_mirror`),
     `axialCharge t U m = axialCharge t' U m` (`axialCharge_seam_indep`),
     `axialCharge t (pull 1 b U) m = axialCharge t U m` (`axialCharge_pull_translation`), and
     `axialCharge t 1 m = 0` (`axialCharge_one_eq_zero`).
   - Applying `T002_13.firstMoment_and_curvature_of_odd` to `Q := axialChargeMap t m hm`
     (`hm : m < -8 ∨ 0 < m`) for **any** finite regulator `R : Regulator n F` (arbitrary `R.β`,
     `R.t`, and `R.m : Flavor F → ℝ`) yields:
     - `R.raw (chargeInsertion Q) = 0` and `firstMoment R Q = 0` unconditionally;
     - whenever `R.Z ≠ 0`: explicit local nonvanishing domain `(-δ, δ)` (`T002-10`), simplified
       linear response `HasDerivAt (fun r => tiltedFunctional R Q r x) (Complex.I * R.average (chargeInsertion Q * x)) 0`
       (`T002-11`), and for `0 < V` stationary vacuum-energy density at `0` with curvature
       `secondMoment R Q / (V : ℂ)` (`T002-12`).

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_14

noncomputable section

open Filter MeasureTheory Set Topology Finset Function
open YM (Axis Signed)
open YM.Lattice (Side Site pull pull_id pull_pull affine)
open YM.QCD (su Flavor Hue Mat)
open YM.QCD.Lat (Pinor Fiber Bundle Row Grid Sheet Spike gamma g5 g5_star g5_sq five
  lo hi onSpin on_spin_mul on_spin_star on_spin_one wave wave_mul wave_star wave_one
  touch lace seam seam_cases colour thread shift forward singleHop bareD continuous_bareD
  chirality chi_star chi_sq gamma5 realD det_sign det_strict)
open YM.QCD.Revolve (Glare Swing shades hues colour_wheel hue_gamma)
open YM.Wilson (prior)
open YM.Massive
open LeanHEP.Topics.ContinuumQCD
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_11
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_12
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_13
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_21
open scoped BigOperators Kronecker Matrix

/-! ## 1. Jacobi determinant derivative formula and axial mass-phase operator -/

section JacobiAndAxialD

/-- **Jacobi's determinant derivative formula** for any entrywise differentiable family of finite
square complex matrices `A : ℝ → Matrix ι ι ℂ` at `a₀ : ℝ`:
`HasDerivAt (fun a => (A a).det) ((A a₀).adjugate * A').trace a₀`. -/
theorem hasDerivAt_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℂ) (A' : Matrix ι ι ℂ) (a₀ : ℝ)
    (hA : ∀ i j : ι, HasDerivAt (fun a : ℝ => A a i j) (A' i j) a₀) :
    HasDerivAt (fun a : ℝ => (A a).det) (((A a₀).adjugate * A').trace) a₀ := by
  have hterm : ∀ σ : Equiv.Perm ι,
      HasDerivAt (fun a : ℝ => (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, A a (σ i) i))
        (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ j : ι, (∏ i ∈ Finset.univ.erase j, A a₀ (σ i) i) * A' (σ j) j) a₀ := fun σ => by
    have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset ι))
      (f := fun i a => A a (σ i) i) (f' := fun i => A' (σ i) i) (x := a₀)
      fun i _ => hA (σ i) i
    have hprod_eq : (∏ i : ι, fun a : ℝ => A a (σ i) i) =
        fun a : ℝ => ∏ i : ι, A a (σ i) i := by
      funext a
      exact Finset.prod_apply a Finset.univ (fun i a => A a (σ i) i)
    rw [hprod_eq] at hprod
    simpa only [smul_eq_mul] using hprod.const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm ι)))
    (fun σ _ => hterm σ)
  have hfn : (fun a : ℝ => ∑ σ : Equiv.Perm ι,
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, A a (σ i) i) =
      fun a : ℝ => (A a).det := by
    funext a
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  have hswap :
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ j : ι, (∏ i ∈ Finset.univ.erase j, A a₀ (σ i) i) * A' (σ j) j) =
        ∑ j : ι, ∑ σ : Equiv.Perm ι,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((∏ i ∈ Finset.univ.erase j, A a₀ (σ i) i) * A' (σ j) j) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol :
      (∑ σ : Equiv.Perm ι,
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ((∏ i ∈ Finset.univ.erase j, A a₀ (σ i) i) * A' (σ j) j)) =
        ((A a₀).updateCol j (fun k => A' k j)).det := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      simp [hij]
    · simp
  rw [hcol]
  have hcramer : ((A a₀).updateCol j (fun k => A' k j)).det =
      Matrix.cramer (A a₀) (fun k => A' k j) j := rfl
  rw [hcramer, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diag]

variable {n : Side}

/-- Single-flavor Wilson Dirac operator with the bare mass term `m • 1` replaced by
`m • (cos a • 1 + i sin a • chirality n)`. At `a = 0` this equals `bareD t U m`. -/
def axialD (t : Site n) (U : Grid n) (m a : ℝ) : Sheet n :=
  ((m * Real.cos a : ℝ) : ℂ) • (1 : Sheet n) +
    (Complex.I * ((m * Real.sin a : ℝ) : ℂ)) • chirality n +
    ∑ ax : Axis, ((1 : Sheet n) - singleHop t U ax)

/-- Determinant of the axial-phase Wilson Dirac operator `axialD t U m a`. -/
def detAxial (t : Site n) (U : Grid n) (m a : ℝ) : ℂ :=
  (axialD t U m a).det

/-- Logarithmic derivative of `a ↦ det (axialD t U m a)` at `a = 0` (totalized by Lean's
division `· / 0 = 0` when `(bareD t U m).det = 0`). -/
def logDerivDetAxial (t : Site n) (U : Grid n) (m : ℝ) : ℂ :=
  deriv (detAxial t U m) 0 / (bareD t U m).det

/-- Real phase-derivative charge extracted from `logDerivDetAxial` (`Im(L) = (-i * L).re`),
matching the `exp(i * a * Q)` sign convention of `T002_10`–`T002_12`. -/
def axialCharge (t : Site n) (U : Grid n) (m : ℝ) : ℝ :=
  (logDerivDetAxial t U m).im

@[simp]
theorem axialD_zero (t : Site n) (U : Grid n) (m : ℝ) :
    axialD t U m 0 = bareD t U m := by
  unfold axialD bareD
  simp

@[simp]
theorem axialD_massless (t : Site n) (U : Grid n) (a : ℝ) :
    axialD t U 0 a = bareD t U 0 := by
  unfold axialD bareD
  simp

@[simp]
theorem detAxial_zero (t : Site n) (U : Grid n) (m : ℝ) :
    detAxial t U m 0 = (bareD t U m).det := by
  unfold detAxial
  rw [axialD_zero]

@[simp]
theorem detAxial_massless (t : Site n) (U : Grid n) (a : ℝ) :
    detAxial t U 0 a = (bareD t U 0).det := by
  unfold detAxial
  rw [axialD_massless]

/-- `γ₅`-conjugation identity for `axialD`:
`star (axialD t U m a) = chirality n * axialD t U m (-a) * chirality n`. -/
theorem axialD_star (t : Site n) (U : Grid n) (m a : ℝ) :
    star (axialD t U m a) = chirality n * axialD t U m (-a) * chirality n := by
  have h1 : axialD t U m a =
      bareD t U (m * Real.cos a) + (Complex.I * ((m * Real.sin a : ℝ) : ℂ)) • chirality n := by
    unfold axialD bareD
    abel
  have h2 : axialD t U m (-a) =
      bareD t U (m * Real.cos a) - (Complex.I * ((m * Real.sin a : ℝ) : ℂ)) • chirality n := by
    unfold axialD bareD
    rw [Real.cos_neg, Real.sin_neg]
    push_cast
    rw [mul_neg, mul_neg, neg_smul, sub_eq_add_neg]
    abel
  rw [h1, h2, star_add, gamma5, star_smul, chi_star, star_mul, Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal, mul_neg]
  rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc (chirality n), chi_sq,
    one_mul, sub_eq_add_neg, neg_smul]
  congr 2
  ring

/-- Complex-conjugation parity of `detAxial`: `star (detAxial t U m a) = detAxial t U m (-a)`
for all `t, U, m, a`. In particular, `Re(detAxial)` and `‖detAxial‖` are even in `a` while
`Im(detAxial)` is odd in `a`. -/
theorem detAxial_conj (t : Site n) (U : Grid n) (m a : ℝ) :
    star (detAxial t U m a) = detAxial t U m (-a) := by
  unfold detAxial
  rw [← Matrix.det_conjTranspose]
  change (star (axialD t U m a)).det = _
  rw [axialD_star, Matrix.det_mul, Matrix.det_mul]
  have hchi_det : (chirality n).det * (chirality n).det = 1 := by
    rw [← Matrix.det_mul, chi_sq, Matrix.det_one]
  calc
    (chirality n).det * (axialD t U m (-a)).det * (chirality n).det
        = ((chirality n).det * (chirality n).det) * (axialD t U m (-a)).det := by ring
    _ = 1 * (axialD t U m (-a)).det := by rw [hchi_det]
    _ = (axialD t U m (-a)).det := one_mul _

/-- Entrywise derivative of `a ↦ axialD t U m a` at `a = 0` is `(i * m) • chirality n`. -/
theorem hasDerivAt_axialD_entry_zero (t : Site n) (U : Grid n) (m : ℝ) (i j : Row n) :
    HasDerivAt (fun a : ℝ => axialD t U m a i j)
      (((Complex.I * (m : ℂ)) • chirality n) i j) 0 := by
  have hcos : HasDerivAt (fun a : ℝ => ((m * Real.cos a : ℝ) : ℂ)) 0 0 := by
    have h1 : HasDerivAt (fun a : ℝ => m * Real.cos a) (m * (-Real.sin 0)) 0 :=
      (Real.hasDerivAt_cos 0).const_mul m
    rw [Real.sin_zero, neg_zero, mul_zero] at h1
    simpa using h1.ofReal_comp
  have hsin : HasDerivAt (fun a : ℝ => Complex.I * ((m * Real.sin a : ℝ) : ℂ))
      (Complex.I * (m : ℂ)) 0 := by
    have h1 : HasDerivAt (fun a : ℝ => m * Real.sin a) (m * Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).const_mul m
    rw [Real.cos_zero, mul_one] at h1
    exact h1.ofReal_comp.const_mul Complex.I
  have h1 := hcos.mul_const ((1 : Sheet n) i j)
  have h2 := hsin.mul_const (chirality n i j)
  have h3 := hasDerivAt_const (0 : ℝ) ((∑ ax : Axis, ((1 : Sheet n) - singleHop t U ax)) i j)
  have htot := (h1.add h2).add h3
  refine htot.congr_deriv ?_
  simp only [Matrix.smul_apply, smul_eq_mul, zero_mul, zero_add, add_zero]

/-- **Unconditional derivative of `det (axialD t U m a)` at `a = 0`** (valid even when
`(bareD t U m).det = 0`):
`HasDerivAt (detAxial t U m) (Complex.I * (m : ℂ) * ((bareD t U m).adjugate * chirality n).trace) 0`. -/
theorem hasDerivAt_detAxial_zero (t : Site n) (U : Grid n) (m : ℝ) :
    HasDerivAt (detAxial t U m)
      (Complex.I * (m : ℂ) * ((bareD t U m).adjugate * chirality n).trace) 0 := by
  have h := hasDerivAt_det (axialD t U m) ((Complex.I * (m : ℂ)) • chirality n) 0
    (hasDerivAt_axialD_entry_zero t U m)
  rw [axialD_zero] at h
  refine h.congr_deriv ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Exact value of `deriv (detAxial t U m) 0` (unconditionally for all `t, U, m`). -/
theorem deriv_detAxial_zero (t : Site n) (U : Grid n) (m : ℝ) :
    deriv (detAxial t U m) 0 =
      Complex.I * (m : ℂ) * ((bareD t U m).adjugate * chirality n).trace :=
  (hasDerivAt_detAxial_zero t U m).deriv

/-- Adjugate form of `logDerivDetAxial` (unconditionally for all `t, U, m`). -/
theorem logDerivDetAxial_eq_adjugate (t : Site n) (U : Grid n) (m : ℝ) :
    logDerivDetAxial t U m =
      Complex.I * (m : ℂ) * (((bareD t U m).adjugate * chirality n).trace / (bareD t U m).det) := by
  unfold logDerivDetAxial
  rw [deriv_detAxial_zero, mul_div_assoc]

/-- **Inverse-trace formula for the logarithmic derivative** wherever `(bareD t U m).det ≠ 0`:
`logDerivDetAxial t U m = Complex.I * (m : ℂ) * ((bareD t U m)⁻¹ * chirality n).trace`. -/
theorem logDerivDetAxial_eq_trace_inv (t : Site n) (U : Grid n) (m : ℝ)
    (hdet : (bareD t U m).det ≠ 0) :
    logDerivDetAxial t U m =
      Complex.I * (m : ℂ) * ((bareD t U m)⁻¹ * chirality n).trace := by
  rw [logDerivDetAxial_eq_adjugate]
  congr 1
  have hinv : (bareD t U m)⁻¹ = (bareD t U m).det⁻¹ • (bareD t U m).adjugate := by
    have _ := hdet
    simp [Matrix.inv_def]
  rw [hinv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]

/-- Normalized ratio derivative at `a = 0` (unconditional in Lean via `· / 0 = 0`; genuine ratio
derivative wherever `(bareD t U m).det ≠ 0`). -/
theorem hasDerivAt_detAxial_div_zero (t : Site n) (U : Grid n) (m : ℝ) :
    HasDerivAt (fun a : ℝ => detAxial t U m a / (bareD t U m).det)
      (logDerivDetAxial t U m) 0 := by
  unfold logDerivDetAxial
  rw [deriv_detAxial_zero]
  exact (hasDerivAt_detAxial_zero t U m).div_const (bareD t U m).det

/-- **Logarithmic derivative of `Complex.log (detAxial t U m a / (bareD t U m).det)` at `a = 0`:**
holds for EVERY `(bareD t U m).det ≠ 0` (both positive and negative real determinants, avoiding
the negative-real branch cut of `Complex.log`). -/
theorem hasDerivAt_log_detAxial_div_zero (t : Site n) (U : Grid n) (m : ℝ)
    (hdet : (bareD t U m).det ≠ 0) :
    HasDerivAt (fun a : ℝ => Complex.log (detAxial t U m a / (bareD t U m).det))
      (logDerivDetAxial t U m) 0 := by
  have hratio := hasDerivAt_detAxial_div_zero t U m
  have hval : detAxial t U m 0 / (bareD t U m).det = 1 := by
    rw [detAxial_zero, div_self hdet]
  have hslit : detAxial t U m 0 / (bareD t U m).det ∈ Complex.slitPlane := by
    rw [hval]
    exact Or.inl zero_lt_one
  have hlog := hratio.clog_real hslit
  refine hlog.congr_deriv ?_
  rw [hval, div_one]

/-- Direct principal-branch logarithmic derivative `HasDerivAt (Complex.log ∘ detAxial t U m)` at
`a = 0` whenever `0 < (bareD t U m).det.re` (in particular for all `m > 0` or `m < -8`). -/
theorem hasDerivAt_log_detAxial_zero (t : Site n) (U : Grid n) (m : ℝ)
    (hpos : 0 < (bareD t U m).det.re) :
    HasDerivAt (fun a : ℝ => Complex.log (detAxial t U m a))
      (logDerivDetAxial t U m) 0 := by
  have hslit : detAxial t U m 0 ∈ Complex.slitPlane := by
    rw [detAxial_zero]
    exact Or.inl hpos
  have hlog := (hasDerivAt_detAxial_zero t U m).clog_real hslit
  refine hlog.congr_deriv ?_
  unfold logDerivDetAxial
  rw [deriv_detAxial_zero, detAxial_zero]

end JacobiAndAxialD

/-! ## 2. Purely imaginary logarithmic derivative vs. real phase-derivative charge -/

section RealityAnalysis

variable {n : Side}

/-- Unconditional Hermiticity of `(bareD t U m).adjugate * chirality n` (valid for all `t, U, m`,
even where `(bareD t U m).det = 0`), deduced from `gamma5`, `chi_star`, and `chi_sq`. -/
theorem star_adjugate_mul_chirality (t : Site n) (U : Grid n) (m : ℝ) :
    star ((bareD t U m).adjugate * chirality n) = (bareD t U m).adjugate * chirality n := by
  have hchi_adj : (chirality n).adjugate = (chirality n).det • chirality n := by
    have hmul := Matrix.adjugate_mul (chirality n)
    have h := congrArg (fun M : Sheet n => M * chirality n) hmul
    simp only [Matrix.mul_assoc, chi_sq, mul_one, Matrix.smul_mul, one_mul] at h
    exact h
  have hdet_sq : (chirality n).det * (chirality n).det = 1 := by
    rw [← Matrix.det_mul, chi_sq, Matrix.det_one]
  calc
    star ((bareD t U m).adjugate * chirality n)
        = chirality n * (bareD t U m).adjugateᴴ := by
          rw [star_mul, chi_star]; rfl
    _ = chirality n * (star (bareD t U m)).adjugate := by
          rw [Matrix.adjugate_conjTranspose]; rfl
    _ = chirality n * (chirality n * bareD t U m * chirality n).adjugate := by
          rw [gamma5]
    _ = chirality n * ((chirality n).adjugate * (bareD t U m).adjugate * (chirality n).adjugate) := by
          rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.mul_assoc]
    _ = ((chirality n).det * (chirality n).det) •
          ((chirality n * chirality n) * (bareD t U m).adjugate * chirality n) := by
          rw [hchi_adj]
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    _ = (bareD t U m).adjugate * chirality n := by
          rw [hdet_sq, chi_sq, one_smul, one_mul]

/-- The trace of `(bareD t U m).adjugate * chirality n` is unconditionally real (`im = 0`). -/
theorem trace_adjugate_mul_chirality_real (t : Site n) (U : Grid n) (m : ℝ) :
    (((bareD t U m).adjugate * chirality n).trace).im = 0 := by
  have hconj : star (((bareD t U m).adjugate * chirality n).trace) =
      ((bareD t U m).adjugate * chirality n).trace := by
    rw [← Matrix.trace_conjTranspose]
    exact congrArg Matrix.trace (star_adjugate_mul_chirality t U m)
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

/-- Wherever `(bareD t U m).det ≠ 0`, `((bareD t U m)⁻¹ * chirality n).trace` is strictly real. -/
theorem trace_inv_mul_chirality_real (t : Site n) (U : Grid n) (m : ℝ)
    (_hdet : (bareD t U m).det ≠ 0) :
    (((bareD t U m)⁻¹ * chirality n).trace).im = 0 := by
  have hinv : (bareD t U m)⁻¹ = (bareD t U m).det⁻¹ • (bareD t U m).adjugate := by
    have _ := _hdet
    simp [Matrix.inv_def]
  rw [hinv, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← realD t U m]
  have htr : (((bareD t U m).adjugate * chirality n).trace : ℂ) =
      ((((bareD t U m).adjugate * chirality n).trace).re : ℂ) := by
    exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (trace_adjugate_mul_chirality_real t U m))).symm
  rw [htr, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Exact real-quotient formula for `((bareD t U m).adjugate * chirality n).trace / (bareD t U m).det`. -/
theorem adjugate_trace_div_det_eq_ofReal (t : Site n) (U : Grid n) (m : ℝ) :
    ((bareD t U m).adjugate * chirality n).trace / (bareD t U m).det =
      ((((bareD t U m).adjugate * chirality n).trace.re / (bareD t U m).det.re : ℝ) : ℂ) := by
  have htr : ((bareD t U m).adjugate * chirality n).trace =
      ((((bareD t U m).adjugate * chirality n).trace).re : ℂ) := by
    exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (trace_adjugate_mul_chirality_real t U m))).symm
  conv_lhs => rw [htr, ← realD t U m]
  rw [Complex.ofReal_div]

/-- **Purely imaginary property of the raw logarithmic derivative:**
for EVERY `t, U, m`, `(logDerivDetAxial t U m).re = 0`. -/
theorem logDerivDetAxial_re_eq_zero (t : Site n) (U : Grid n) (m : ℝ) :
    (logDerivDetAxial t U m).re = 0 := by
  rw [logDerivDetAxial_eq_adjugate, adjugate_trace_div_det_eq_ofReal, mul_assoc,
    ← Complex.ofReal_mul]
  simp

/-- Exact identity `logDerivDetAxial t U m = Complex.I * (axialCharge t U m : ℂ)`. -/
theorem logDerivDetAxial_eq_I_mul_axialCharge (t : Site n) (U : Grid n) (m : ℝ) :
    logDerivDetAxial t U m = Complex.I * (axialCharge t U m : ℂ) := by
  apply Complex.ext
  · simp [logDerivDetAxial_re_eq_zero]
  · simp [axialCharge]

/-- Equivalent extraction `(axialCharge t U m : ℂ) = -Complex.I * logDerivDetAxial t U m`. -/
theorem axialCharge_eq_neg_I_mul (t : Site n) (U : Grid n) (m : ℝ) :
    (axialCharge t U m : ℂ) = -Complex.I * logDerivDetAxial t U m := by
  rw [logDerivDetAxial_eq_I_mul_axialCharge, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
    one_mul]

/-- Explicit real-quotient formula for `axialCharge` (unconditionally, with Lean's `· / 0 = 0`
at `(bareD t U m).det = 0`). -/
theorem axialCharge_eq_adjugate (t : Site n) (U : Grid n) (m : ℝ) :
    axialCharge t U m =
      m * (((bareD t U m).adjugate * chirality n).trace.re / (bareD t U m).det.re) := by
  unfold axialCharge
  rw [logDerivDetAxial_eq_adjugate, adjugate_trace_div_det_eq_ofReal, mul_assoc,
    ← Complex.ofReal_mul]
  simp

/-- **Inverse-trace formula for the real charge `axialCharge`** wherever `(bareD t U m).det ≠ 0`:
`axialCharge t U m = m * (((bareD t U m)⁻¹ * chirality n).trace).re`. -/
theorem axialCharge_eq_trace_inv (t : Site n) (U : Grid n) (m : ℝ)
    (hdet : (bareD t U m).det ≠ 0) :
    axialCharge t U m = m * (((bareD t U m)⁻¹ * chirality n).trace).re := by
  unfold axialCharge
  rw [logDerivDetAxial_eq_trace_inv t U m hdet]
  have htr : ((bareD t U m)⁻¹ * chirality n).trace =
      ((((bareD t U m)⁻¹ * chirality n).trace).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (trace_inv_mul_chirality_real t U m hdet))).symm
  rw [htr, mul_assoc, ← Complex.ofReal_mul]
  simp

/-- **Exact reality criterion for the raw logarithmic derivative `logDerivDetAxial`:**
because `logDerivDetAxial t U m` has zero real part, it is real (`im = 0`) if and only if it
vanishes; wherever `(bareD t U m).det ≠ 0`, this holds if and only if
`m = 0 ∨ ((bareD t U m)⁻¹ * chirality n).trace = 0`. -/
theorem logDerivDetAxial_isReal_iff (t : Site n) (U : Grid n) (m : ℝ)
    (hdet : (bareD t U m).det ≠ 0) :
    ((logDerivDetAxial t U m).im = 0 ↔ logDerivDetAxial t U m = 0) ∧
    ((logDerivDetAxial t U m).im = 0 ↔
      (m = 0 ∨ ((bareD t U m)⁻¹ * chirality n).trace = 0)) := by
  have h1 : (logDerivDetAxial t U m).im = 0 ↔ logDerivDetAxial t U m = 0 := by
    constructor
    · intro him
      apply Complex.ext
      · exact logDerivDetAxial_re_eq_zero t U m
      · exact him
    · intro h0
      rw [h0, Complex.zero_im]
  refine ⟨h1, h1.trans ?_⟩
  rw [logDerivDetAxial_eq_trace_inv t U m hdet, mul_eq_zero, mul_eq_zero]
  simp [Complex.I_ne_zero, Complex.ofReal_eq_zero]

@[simp]
theorem logDerivDetAxial_massless (t : Site n) (U : Grid n) :
    logDerivDetAxial t U 0 = 0 := by
  rw [logDerivDetAxial_eq_adjugate]
  simp

@[simp]
theorem axialCharge_massless (t : Site n) (U : Grid n) :
    axialCharge t U 0 = 0 := by
  unfold axialCharge
  rw [logDerivDetAxial_massless, Complex.zero_im]

/-- Vanishing modulus derivative at `a = 0` wherever `(bareD t U m).det ≠ 0`:
since `‖detAxial t U m a‖` is even in `a` (`detAxial_conj`), its derivative at `0` vanishes,
confirming that the first-order variation at `a = 0` is purely a phase derivative. -/
theorem hasDerivAt_norm_detAxial_zero (t : Site n) (U : Grid n) (m : ℝ)
    (hdet : (bareD t U m).det ≠ 0) :
    HasDerivAt (fun a : ℝ => ‖detAxial t U m a‖) 0 0 := by
  have hf := hasDerivAt_detAxial_zero t U m
  have hsq : HasDerivAt (fun a : ℝ => ‖detAxial t U m a‖ ^ 2) 0 0 := by
    have hre : HasDerivAt (fun a : ℝ => (detAxial t U m a).re) 0 0 := by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
      refine h.congr_deriv ?_
      have htr := trace_adjugate_mul_chirality_real t U m
      have htr_eq : ((bareD t U m).adjugate * chirality n).trace =
          ((((bareD t U m).adjugate * chirality n).trace).re : ℂ) :=
        (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr htr)).symm
      rw [Complex.reCLM_apply, htr_eq]
      simp only [mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : HasDerivAt (fun a : ℝ => (detAxial t U m a).im)
        (m * ((bareD t U m).adjugate * chirality n).trace.re) 0 := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
      refine h.congr_deriv ?_
      have htr := trace_adjugate_mul_chirality_real t U m
      have htr_eq : ((bareD t U m).adjugate * chirality n).trace =
          ((((bareD t U m).adjugate * chirality n).trace).re : ℂ) :=
        (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr htr)).symm
      rw [Complex.imCLM_apply, htr_eq]
      simp only [mul_assoc, ← Complex.ofReal_mul, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him0 : (detAxial t U m 0).im = 0 := by
      rw [detAxial_zero, ← realD t U m, Complex.ofReal_im]
    have hnorm_sq : (fun a : ℝ => ‖detAxial t U m a‖ ^ 2) =
        fun a : ℝ => (detAxial t U m a).re ^ 2 + (detAxial t U m a).im ^ 2 := by
      funext a
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hnorm_sq]
    refine ((hre.pow 2).add (him.pow 2)).congr_deriv ?_
    rw [him0]
    ring
  have hpos : 0 < ‖detAxial t U m 0‖ ^ 2 := by
    rw [detAxial_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr hdet)
  have hsqrt := hsq.sqrt hpos.ne'
  have hfn : (fun a : ℝ => Real.sqrt (‖detAxial t U m a‖ ^ 2)) =
      fun a : ℝ => ‖detAxial t U m a‖ := by
    funext a
    exact Real.sqrt_sq (norm_nonneg _)
  rw [hfn] at hsqrt
  refine hsqrt.congr_deriv ?_
  simp

end RealityAnalysis

/-! ## 3. Exact global nonvanishing domain, continuity, and admissibility classification -/

section DomainAndContinuity

variable {n : Side}

/-- Set of gauge configurations on `Grid n` where `(bareD t U m).det ≠ 0`. -/
def nonzeroDetSet (t : Site n) (m : ℝ) : Set (Grid n) :=
  {U : Grid n | (bareD t U m).det ≠ 0}

/-- Continuity of `U ↦ (bareD t U m).det` on `Grid n`. -/
theorem continuous_det_bareD (t : Site n) (m : ℝ) :
    Continuous (fun U : Grid n => (bareD t U m).det) := by
  have hdet : (fun U : Grid n => (bareD t U m).det) =
      fun U : Grid n => ∑ σ : Equiv.Perm (Row n),
        Equiv.Perm.sign σ • ∏ i : Row n, bareD t U m (σ i) i := by
    funext U
    exact Matrix.det_apply _
  rw [hdet]
  refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
  refine continuous_finsetProd _ fun i _ => ?_
  exact (continuous_apply i).comp ((continuous_apply (σ i)).comp (continuous_bareD t m))

/-- Continuity of `U ↦ (bareD t U m).adjugate i j` on `Grid n`. -/
theorem continuous_adjugate_bareD_entry (t : Site n) (m : ℝ) (i j : Row n) :
    Continuous (fun U : Grid n => (bareD t U m).adjugate i j) := by
  have heq : (fun U : Grid n => (bareD t U m).adjugate i j) =
      fun U : Grid n => ∑ σ : Equiv.Perm (Row n),
        Equiv.Perm.sign σ •
          ∏ k : Row n, (bareD t U m).updateRow j (Pi.single i 1) (σ k) k := by
    funext U
    rw [Matrix.adjugate_apply, Matrix.det_apply]
  rw [heq]
  refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
  refine continuous_finsetProd _ fun k _ => ?_
  by_cases h : σ k = j
  · simp only [Matrix.updateRow_apply, h, ↓reduceIte]
    exact continuous_const
  · simp only [Matrix.updateRow_apply, h, ↓reduceIte]
    exact (continuous_apply k).comp ((continuous_apply (σ k)).comp (continuous_bareD t m))

/-- Continuity of `U ↦ ((bareD t U m).adjugate * chirality n).trace` on `Grid n`. -/
theorem continuous_trace_adjugate_mul_chirality (t : Site n) (m : ℝ) :
    Continuous (fun U : Grid n => ((bareD t U m).adjugate * chirality n).trace) := by
  have htr : (fun U : Grid n => ((bareD t U m).adjugate * chirality n).trace) =
      fun U : Grid n => ∑ i : Row n, ∑ k : Row n,
        (bareD t U m).adjugate i k * chirality n k i := by
    funext U
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
  exact (continuous_adjugate_bareD_entry t m i k).mul continuous_const

/-- `nonzeroDetSet t m` is open in `Grid n` for every `n : Side`, `t : Site n`, and `m : ℝ`. -/
theorem isOpen_nonzeroDetSet (t : Site n) (m : ℝ) :
    IsOpen (nonzeroDetSet t m) :=
  isOpen_ne_fun (continuous_det_bareD t m) continuous_const

/-- `U ↦ logDerivDetAxial t U m` is continuous on `nonzeroDetSet t m` for every `n, t, m`. -/
theorem continuousOn_logDerivDetAxial (t : Site n) (m : ℝ) :
    ContinuousOn (fun U : Grid n => logDerivDetAxial t U m) (nonzeroDetSet t m) := by
  have heq : (fun U : Grid n => logDerivDetAxial t U m) =
      fun U : Grid n => Complex.I * (m : ℂ) *
        (((bareD t U m).adjugate * chirality n).trace / (bareD t U m).det) := by
    funext U
    exact logDerivDetAxial_eq_adjugate t U m
  rw [heq]
  exact continuousOn_const.mul
    ((continuous_trace_adjugate_mul_chirality t m).continuousOn.div
      (continuous_det_bareD t m).continuousOn fun U hU => hU)

/-- `U ↦ axialCharge t U m` is continuous on `nonzeroDetSet t m` for every `n, t, m`. -/
theorem continuousOn_axialCharge (t : Site n) (m : ℝ) :
    ContinuousOn (fun U : Grid n => axialCharge t U m) (nonzeroDetSet t m) :=
  Complex.continuous_im.comp_continuousOn (continuousOn_logDerivDetAxial t m)

/-- **Explicit zero-determinant witness for EVERY `m ∈ [-8, 0]` on EVERY lattice side `n : Side`
and EVERY seam `t : Site n`:** at `θ := Real.arccos (1 + m / 4)`,
`(bareD t (W_config n θ) m).det = 0`. -/
theorem det_bareD_W_config_zero_of_mem_Icc (n : Side) (t : Site n) {m : ℝ}
    (hm_lo : -8 ≤ m) (hm_hi : m ≤ 0) :
    (bareD t (W_config n (Real.arccos (1 + m / 4))) m).det = 0 := by
  let c : ℝ := 1 + m / 4
  have hc_lo : -1 ≤ c := by dsimp only [c]; linarith
  have hc_hi : c ≤ 1 := by dsimp only [c]; linarith
  let θ : ℝ := Real.arccos c
  have hcos : Real.cos θ = c := Real.cos_arccos hc_lo hc_hi
  have ha0 : m + 4 - 4 * Real.cos θ = 0 := by
    rw [hcos]
    dsimp only [c]
    ring
  change (bareD t (fun e => W_axis n θ e.2) m).det = 0
  rw [det_bareD_const_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (0 : Site n)) ?_
  rw [det_blockD_W_zero]
  rw [ha0, Complex.ofReal_zero, zero_mul, zero_mul]

/-- **Exact global nonvanishing classification across ALL `n : Side`, ALL `t : Site n`, and ALL
`m : ℝ`:** `(bareD t U m).det` is nonzero everywhere on `Grid n` if and only if `m < -8 ∨ 0 < m`. -/
theorem nonzeroDetSet_eq_univ_iff (n : Side) (t : Site n) (m : ℝ) :
    (∀ U : Grid n, (bareD t U m).det ≠ 0) ↔ (m < -8 ∨ 0 < m) := by
  constructor
  · intro hall
    by_contra h
    push Not at h
    exact hall (W_config n (Real.arccos (1 + m / 4)))
      (det_bareD_W_config_zero_of_mem_Icc n t h.1 h.2)
  · rintro (hm | hm) U
    · have hpos := det_pos_of_lt_neg_eight t U hm
      intro h0
      rw [h0, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    · have hpos := det_strict t U hm
      intro h0
      rw [h0, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos

/-- For `m < -8 ∨ 0 < m`, `U ↦ logDerivDetAxial t U m` is globally continuous on `Grid n`. -/
theorem continuous_logDerivDetAxial_of_outside_Icc (t : Site n) {m : ℝ}
    (hm : m < -8 ∨ 0 < m) :
    Continuous (fun U : Grid n => logDerivDetAxial t U m) := by
  rw [← continuousOn_univ]
  have huniv : nonzeroDetSet t m = Set.univ :=
    Set.eq_univ_iff_forall.mpr ((nonzeroDetSet_eq_univ_iff n t m).mpr hm)
  rw [← huniv]
  exact continuousOn_logDerivDetAxial t m

/-- For `m < -8 ∨ 0 < m`, `U ↦ axialCharge t U m` is globally continuous on `Grid n`. -/
theorem continuous_axialCharge_of_outside_Icc (t : Site n) {m : ℝ}
    (hm : m < -8 ∨ 0 < m) :
    Continuous (fun U : Grid n => axialCharge t U m) :=
  Complex.continuous_im.comp (continuous_logDerivDetAxial_of_outside_Icc t hm)

/-- **Admissible continuous real charge map `C(Grid n, ℝ)`** for `T002-10` through `T002-12`,
defined whenever `m < -8 ∨ 0 < m` (so `0 < (bareD t U m).det.re` everywhere on `Grid n`). -/
def axialChargeMap (t : Site n) (m : ℝ) (hm : m < -8 ∨ 0 < m) : C(Grid n, ℝ) :=
  ⟨fun U => axialCharge t U m, continuous_axialCharge_of_outside_Icc t hm⟩

@[simp]
theorem axialChargeMap_apply (t : Site n) (m : ℝ) (hm : m < -8 ∨ 0 < m) (U : Grid n) :
    axialChargeMap t m hm U = axialCharge t U m := rfl

/-- Admissible charge specialization for positive bare mass `0 < m` (via `YM.QCD.Lat.det_strict`). -/
def axialChargeMapPos (t : Site n) (m : ℝ) (hm : 0 < m) : C(Grid n, ℝ) :=
  axialChargeMap t m (Or.inr hm)

/-- Admissible charge specialization for `m < -8` (via `T002_21.det_pos_of_lt_neg_eight`). -/
def axialChargeMapLtNegEight (t : Site n) (m : ℝ) (hm : m < -8) : C(Grid n, ℝ) :=
  axialChargeMap t m (Or.inl hm)

/-- **Boundary case `m = 0` summary (all `n : Side`, all `t : Site n`):**
1. `(bareD t U 0).det` vanishes at `zeroModeConfig t` while staying positive at `U = 1`, so
   `nonzeroDetSet t 0` is a proper nonempty open subset of `Grid n`.
2. On `nonzeroDetSet t 0`, both `logDerivDetAxial t U 0 = 0` and `axialCharge t U 0 = 0`
   identically (because `axialD t U 0 a = bareD t U 0` is independent of `a`), so the constant
   zero charge `ContinuousMap.const (Grid n) (0 : ℝ)` extends `axialCharge t · 0` continuously
   across `{det = 0}`. -/
theorem massless_charge_summary (t : Site n) :
    (1 : Grid n) ∈ nonzeroDetSet t 0 ∧
    zeroModeConfig t ∉ nonzeroDetSet t 0 ∧
    (∀ U ∈ nonzeroDetSet t 0, logDerivDetAxial t U 0 = 0 ∧ axialCharge t U 0 = 0) ∧
    (∀ U ∈ nonzeroDetSet t 0, ContinuousMap.const (Grid n) (0 : ℝ) U = axialCharge t U 0) := by
  refine ⟨?_, ?_, fun U _ => ⟨logDerivDetAxial_massless t U, axialCharge_massless t U⟩,
    fun U _ => by simp [axialCharge_massless]⟩
  · change (bareD t 1 0).det ≠ 0
    have hpos := det_bareD_one_zero_pos t
    intro h0
    rw [h0, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · change ¬ (bareD t (zeroModeConfig t) 0).det ≠ 0
    push Not
    rw [← realD t (zeroModeConfig t) 0, det_bareD_zeroModeConfig_zero t, Complex.ofReal_zero]

end DomainAndContinuity

/-! ## 4. Exact `n = 1` formula on `W_config 1 θ`, non-triviality, and blow-up on `[-8, 0)` -/

section SideOneAnalysis

/-- Diagonal chiral signs `+1` (for `p.1 = 0`) and `-1` (for `p.1 = 1`) of `wave g5` on `Fiber`. -/
theorem wave_g5_apply (f₁ f₂ : Fiber) :
    wave g5 f₁ f₂ = if f₁ = f₂ then (if f₁.1.1 = 0 then (1 : ℂ) else -1) else 0 := by
  rcases f₁ with ⟨⟨i₁, j₁⟩, c₁⟩
  rcases f₂ with ⟨⟨i₂, j₂⟩, c₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases c₁ <;>
    fin_cases i₂ <;> fin_cases j₂ <;> fin_cases c₂ <;>
    simp [wave, g5, YM.QCD.Lat.sz]

/-- Axial-shifted `7 × 7` block appearing in the `1 ⊕ 2 ⊕ 2 ⊕ 7` decomposition of
`axialD t (W_config 1 θ) m α`. -/
def axialB7 (a b z σ : ℂ) : Matrix (Fin 7) (Fin 7) ℂ :=
  tridiag7 a b 0 σ +
    Matrix.diagonal fun i : Fin 7 =>
      match i.val with
      | 0 => -z | 1 => z | 2 => -z | 3 => z | 4 => -z | 5 => z | _ => -z

/-- Exact determinant of `axialB7 a b z σ` via its `2 ⊕ 2 ⊕ 3` permutation decomposition. -/
theorem det_axialB7 (a b z σ : ℂ) :
    (axialB7 a b z σ).det =
      (b - z) * ((a - z) * (b + z) + 4 * σ ^ 2) ^ 2 *
        ((a + z) * (b - z) + 8 * σ ^ 2) := by
  let e7 : (Fin 2 ⊕ (Fin 2 ⊕ Fin 3)) ≃ Fin 7 :=
    { toFun := fun x => match x with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 1
        | Sum.inr (Sum.inl 0) => 5
        | Sum.inr (Sum.inl 1) => 6
        | Sum.inr (Sum.inr 0) => 2
        | Sum.inr (Sum.inr 1) => 3
        | Sum.inr (Sum.inr 2) => 4
      invFun := fun i => match i.val with
        | 0 => Sum.inl 0
        | 1 => Sum.inl 1
        | 2 => Sum.inr (Sum.inr 0)
        | 3 => Sum.inr (Sum.inr 1)
        | 4 => Sum.inr (Sum.inr 2)
        | 5 => Sum.inr (Sum.inl 0)
        | _ => Sum.inr (Sum.inl 1)
      left_inv := fun x => by rcases x with i | (i | i) <;> fin_cases i <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let A1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => a - z | 0, 1 => -2 * Complex.I * σ | 1, 0 => -2 * Complex.I * σ | 1, 1 => b + z
    | _, _ => 0
  let A2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => b + z | 0, 1 => 2 * Complex.I * σ | 1, 0 => 2 * Complex.I * σ | 1, 1 => a - z
    | _, _ => 0
  let A3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => b - z | 0, 1 => -2 * Complex.I * σ | 1, 0 => -2 * Complex.I * σ
    | 1, 1 => a + z | 1, 2 => -2 * Complex.I * σ | 2, 1 => -2 * Complex.I * σ | 2, 2 => b - z
    | _, _ => 0
  have hsub7 : (axialB7 a b z σ).submatrix e7 e7 =
      Matrix.fromBlocks A1 0 0 (Matrix.fromBlocks A2 0 0 A3) := by
    ext x y
    rcases x with i | (i | i) <;> rcases y with j | (j | j) <;> fin_cases i <;> fin_cases j <;>
      first
      | (change (0 : ℂ) + 0 = 0; ring)
      | (change a + -z = a - z; ring)
      | (change a + z = a + z; rfl)
      | (change b + z = b + z; rfl)
      | (change b + -z = b - z; ring)
      | (change -2 * Complex.I * σ + 0 = -2 * Complex.I * σ; ring)
      | (change 2 * Complex.I * σ + 0 = 2 * Complex.I * σ; ring)
      | (change (0 - Complex.I * 0) + 0 = 0; ring)
      | (change (-0 - Complex.I * 0) + 0 = 0; ring)
      | (change (-0 + Complex.I * 0) + 0 = 0; ring)
      | (change (0 + Complex.I * 0) + 0 = 0; ring)
  rw [← Matrix.det_submatrix_equiv_self e7 (axialB7 a b z σ), hsub7,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  have hA1 : A1.det = (a - z) * (b + z) + 4 * σ ^ 2 := by
    rw [Matrix.det_fin_two]
    change (a - z) * (b + z) - (-2 * Complex.I * σ) * (-2 * Complex.I * σ) = _
    linear_combination -(4 * σ ^ 2) * Complex.I_sq
  have hA2 : A2.det = (a - z) * (b + z) + 4 * σ ^ 2 := by
    rw [Matrix.det_fin_two]
    change (b + z) * (a - z) - (2 * Complex.I * σ) * (2 * Complex.I * σ) = _
    linear_combination -(4 * σ ^ 2) * Complex.I_sq
  have hA3 : A3.det = (b - z) * ((a + z) * (b - z) + 8 * σ ^ 2) := by
    rw [Matrix.det_fin_three]
    change (b - z) * (a + z) * (b - z) - (b - z) * (-2 * Complex.I * σ) * (-2 * Complex.I * σ) -
      (-2 * Complex.I * σ) * (-2 * Complex.I * σ) * (b - z) +
      (-2 * Complex.I * σ) * (-2 * Complex.I * σ) * 0 +
      0 * (-2 * Complex.I * σ) * (-2 * Complex.I * σ) - 0 * (a + z) * 0 = _
    linear_combination -(8 * (b - z) * σ ^ 2) * Complex.I_sq
  rw [hA1, hA2, hA3]
  ring

/-- **Exact closed-form axial determinant on `n = 1` along `W_config 1 θ`:**
for every `t : Site 1`, `θ, m, α : ℝ`, writing
`a = m * cos α + 4 - 4 * cos θ`, `b = m * cos α + 6 - 2 * cos θ`,
`z = i * m * sin α`, and `σ = sin θ`:
`detAxial t (W_config 1 θ) m α = (a + z) * (b + z)^2 * (b - z)^3 * ((a - z) * (b + z) + 4 * σ^2)^2 * ((a + z) * (b - z) + 8 * σ^2)`. -/
theorem detAxial_side_one_W_poly (t : Site 1) (θ m α : ℝ) :
    let a : ℂ := ((m * Real.cos α + 4 - 4 * Real.cos θ : ℝ) : ℂ)
    let b : ℂ := ((m * Real.cos α + 6 - 2 * Real.cos θ : ℝ) : ℂ)
    let z : ℂ := Complex.I * ((m * Real.sin α : ℝ) : ℂ)
    let σ : ℂ := (Real.sin θ : ℂ)
    detAxial t (W_config 1 θ) m α =
      (a + z) * (b + z) ^ 2 * (b - z) ^ 3 *
        ((a - z) * (b + z) + 4 * σ ^ 2) ^ 2 *
        ((a + z) * (b - z) + 8 * σ ^ 2) := by
  intro a b z σ
  have hsplit : axialD t (W_config 1 θ) m α =
      bareD t (W_config 1 θ) (m * Real.cos α) + z • chirality 1 := by
    unfold axialD bareD
    dsimp only [z]
    abel
  -- Reindex `Site 1 × Fiber ≃ Fiber` via the unique site `0 : Site 1`.
  have hsite_unique : ∀ x : Site 1, x = (0 : Site 1) := fun x => by
    ext ax
    haveI : NeZero (1 : Side).val := ⟨(1 : Side).pos.ne'⟩
    have hval : (x ax).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt (x ax))
    exact (ZMod.val_eq_zero (x ax)).mp hval
  let e1 : Fiber ≃ Row 1 :=
    { toFun := fun f => ((0 : Site 1), f)
      invFun := fun r => r.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, f⟩ => by simp [hsite_unique x] }
  have hseam1 : ∀ (x : Site 1) (ax : Axis), seam t x ax = -1 := fun x ax => by
    unfold seam
    have hEq : x ax + 1 = t ax := by
      haveI : NeZero (1 : Side).val := ⟨(1 : Side).pos.ne'⟩
      have h1 : ((x ax + 1 : YM.Lattice.Per 1).val) = 0 :=
        Nat.lt_one_iff.mp (ZMod.val_lt _)
      have h2 : ((t ax : YM.Lattice.Per 1).val) = 0 :=
        Nat.lt_one_iff.mp (ZMod.val_lt _)
      exact (ZMod.val_eq_zero _).mp h1 |>.trans ((ZMod.val_eq_zero _).mp h2).symm
    rw [if_pos hEq]
  have hmode1 : ∀ ax : Axis, modePhase 1 (0 : Site 1) ax = -1 := fun ax => by
    unfold modePhase
    haveI : NeZero (1 : Side).val := ⟨(1 : Side).pos.ne'⟩
    have h0 : ((0 : Site 1) ax).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt _)
    rw [h0]
    simp only [mul_zero, zero_add, PNat.val_ofNat, Nat.cast_one, div_one, mul_one]
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  have hsub_axial : (axialD t (W_config 1 θ) m α).submatrix e1 e1 =
      blockD 1 (W_axis 1 θ) 0 (m * Real.cos α) + z • wave g5 := by
    rw [hsplit]
    ext f₁ f₂
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, e1,
      Equiv.coe_fn_mk, smul_eq_mul]
    congr 1
    unfold bareD blockD
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply,
      Matrix.sub_apply, Prod.mk.injEq, true_and, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun ax _ => ?_
    congr 1
    unfold singleHop
    rw [YM.QCD.Lat.opp]
    unfold onSpin shift
    simp only [Matrix.add_apply, Matrix.mul_apply, YM.QCD.Lat.rr, Equiv.refl_apply,
      Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hsum1 : ∀ g : Site 1 → ℂ, (∑ x : Site 1, g x) = g 0 := fun g =>
      Finset.sum_eq_single (0 : Site 1) (fun x _ hx => absurd (hsite_unique x) hx) (by simp)
    simp only [hsum1, hsite_unique (forward ax 0), hsite_unique ((forward ax).symm 0),
      ↓reduceIte, hmode1 ax, show star (-1 : ℂ) = -1 by simp]
    congr 1
    · refine Finset.sum_congr rfl fun f _ => ?_
      unfold thread
      rw [hseam1 0 ax]
      simp [W_config, touch]
    · refine Finset.sum_congr rfl fun f _ => ?_
      unfold thread
      rw [hseam1 (0 - YM.Lattice.step ax) ax, star_smul, show star (-1 : ℂ) = -1 by simp]
      simp [W_config, touch]
  have hcos3 : Real.cos (3 * Real.pi / ((1 : Side).val : ℝ)) = -1 := by
    simp only [PNat.val_ofNat, Nat.cast_one, div_one]
    have h3 : (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi := by ring
    rw [h3, Real.cos_add_two_pi, Real.cos_pi]
  have hsin3 : Real.sin (3 * Real.pi / ((1 : Side).val : ℝ)) = 0 := by
    simp only [PNat.val_ofNat, Nat.cast_one, div_one]
    have h3 : (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi := by ring
    rw [h3, Real.sin_add_two_pi, Real.sin_pi]
  have hblock_eq : blockD 1 (W_axis 1 θ) 0 (m * Real.cos α) = blockW0_raw a b 0 σ := by
    have h1 : blockD 1 (W_axis 1 θ) 0 (m * Real.cos α) =
        ((m * Real.cos α : ℝ) : ℂ) • ((1 : Spike) ⊗ₖ (1 : Mat)) +
        ∑ ax : Axis, ((1 : Bundle) -
          (lo ax ⊗ₖ S0_mat (Real.cos θ) (Real.cos (3 * Real.pi / ((1 : Side).val : ℝ)))
              (Real.sin (3 * Real.pi / ((1 : Side).val : ℝ))) (Real.sin θ) ax +
           hi ax ⊗ₖ star (S0_mat (Real.cos θ) (Real.cos (3 * Real.pi / ((1 : Side).val : ℝ)))
              (Real.sin (3 * Real.pi / ((1 : Side).val : ℝ))) (Real.sin θ) ax))) := by
      unfold blockD
      rw [Matrix.one_kronecker_one]
      congr 1
      refine Finset.sum_congr rfl fun ax _ => ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, lace, lace, ← Matrix.kronecker_smul,
        ← Matrix.kronecker_smul, ← star_smul, modePhase_zero_smul_W_axis]
    have hterm : ∀ ax : Axis,
        (1 : Bundle) -
          (lo ax ⊗ₖ S0_mat (Real.cos θ) (-1) 0 (Real.sin θ) ax +
           hi ax ⊗ₖ star (S0_mat (Real.cos θ) (-1) 0 (Real.sin θ) ax)) =
        (1 : Spike) ⊗ₖ ((1 : Mat) -
          (2 : ℂ)⁻¹ • (S0_mat (Real.cos θ) (-1) 0 (Real.sin θ) ax +
            star (S0_mat (Real.cos θ) (-1) 0 (Real.sin θ) ax))) +
        gammaMat ax ⊗ₖ ((2 : ℂ)⁻¹ •
          (S0_mat (Real.cos θ) (-1) 0 (Real.sin θ) ax -
            star (S0_mat (Real.cos θ) (-1) 0 (Real.sin θ) ax))) := fun ax => by
      rw [← gamma_eq_gammaMat ax, lo, hi]
      ext ⟨p₁, c₁⟩ ⟨p₂, c₂⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
      by_cases hp : p₁ = p₂ <;> by_cases hc : c₁ = c₂ <;> simp [hp, hc] <;> ring
    have hH := S0_mat_H_sum (m := ((m * Real.cos α : ℝ) : ℂ))
      (Complex.conj_ofReal (Real.cos θ)) (by simp : star (-1 : ℂ) = -1)
      (by simp : star (0 : ℂ) = 0) (Complex.conj_ofReal (Real.sin θ))
    have ha_eq : ((m * Real.cos α : ℝ) : ℂ) + 4 - 4 * (Real.cos θ : ℂ) = a := by
      dsimp only [a]; push_cast; ring
    have hb_eq : ((m * Real.cos α : ℝ) : ℂ) + 4 - 2 * (Real.cos θ : ℂ) - 2 * (-1 : ℂ) = b := by
      dsimp only [b]; push_cast; ring
    rw [ha_eq, hb_eq] at hH
    obtain ⟨hK0, hK1, hK2, hK3⟩ := S0_mat_K_eq
      (Complex.conj_ofReal (Real.cos θ)) (by simp : star (-1 : ℂ) = -1)
      (by simp : star (0 : ℂ) = 0) (Complex.conj_ofReal (Real.sin θ))
    have hksum : ∀ f : Axis → Mat,
        (∑ ax : Axis, ((1 : Spike) ⊗ₖ f ax)) = (1 : Spike) ⊗ₖ (∑ ax : Axis, f ax) := fun f => by
      ext ⟨p₁, c₁⟩ ⟨p₂, c₂⟩
      simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [h1, hcos3, hsin3]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← add_assoc, ← Matrix.kronecker_smul,
      hksum, ← Matrix.kronecker_add, hH, Fin.sum_univ_four,
      hK0, hK1, hK2, hK3]
    unfold blockW0_raw
    abel
  -- Combine `blockW0_raw a b 0 σ + z • wave g5` in the `equivBlock0` basis and split the 7×7 block.
  let B1 : Matrix Unit Unit ℂ := Matrix.of fun _ _ => a + z
  let B2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
    match i.val, j.val with | 0, 0 => b + z | 1, 1 => b - z | _, _ => 0
  have hsub_tot : (blockW0_raw a b 0 σ + z • wave g5).submatrix equivBlock0 equivBlock0 =
      Matrix.fromBlocks B1 0 0
        (Matrix.fromBlocks (Matrix.fromBlocks B2 0 0 B2) 0 0 (axialB7 a b z σ)) := by
    ext x y
    have hM := congrFun (congrFun (blockW0_raw_submatrix a b 0 σ) x) y
    rw [Matrix.submatrix_apply] at hM
    rw [Matrix.submatrix_apply, Matrix.add_apply, hM, Matrix.smul_apply, smul_eq_mul, wave_g5_apply]
    by_cases hxy : x = y
    · subst hxy
      rcases x with ⟨⟩ | ((i | i) | i)
      · simp [blockW0_target, equivBlock0, B1]
      · fin_cases i
        · simp [blockW0_target, equivBlock0, B2]
        · simp [blockW0_target, equivBlock0, B2]; ring
      · fin_cases i
        · simp [blockW0_target, equivBlock0, B2]
        · simp [blockW0_target, equivBlock0, B2]; ring
      · simp only [blockW0_target, axialB7, Matrix.fromBlocks_apply₂₂, Matrix.add_apply]
        congr 1
        fin_cases i <;> simp [equivBlock0]
    · have hne : equivBlock0 x ≠ equivBlock0 y := fun h => hxy (equivBlock0.injective h)
      rw [if_neg hne, mul_zero, add_zero]
      rcases x with ⟨⟩ | ((i | i) | i) <;> rcases y with ⟨⟩ | ((j | j) | j)
      all_goals try exact absurd rfl hxy
      all_goals try rfl
      · have hij : i ≠ j := fun h => hxy (by rw [h])
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [blockW0_target, B2]
      · have hij : i ≠ j := fun h => hxy (by rw [h])
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [blockW0_target, B2]
      · have hij : i ≠ j := fun h => hxy (by rw [h])
        simp only [blockW0_target, axialB7, Matrix.fromBlocks_apply₂₂, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hij, add_zero]
  have hdetB2 : B2.det = (b + z) * (b - z) := by
    rw [Matrix.det_fin_two]
    change (b + z) * (b - z) - 0 * 0 = _
    ring
  unfold detAxial
  rw [← Matrix.det_submatrix_equiv_self e1 (axialD t (W_config 1 θ) m α), hsub_axial, hblock_eq,
    ← Matrix.det_submatrix_equiv_self equivBlock0, hsub_tot, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique,
    hdetB2, det_axialB7]
  change (a + z) * (((b + z) * (b - z)) * ((b + z) * (b - z)) *
    ((b - z) * ((a - z) * (b + z) + 4 * σ ^ 2) ^ 2 * ((a + z) * (b - z) + 8 * σ ^ 2))) = _
  ring

/-- Exact derivative of `detAxial t (W_config 1 θ) m` at `α = 0`:
`deriv (detAxial t (W_config 1 θ) m) 0 = i * m * (64 * (1 + cos θ) * sin^4 θ * b^4 * (a*b + 4*sin^2 θ))`. -/
theorem deriv_detAxial_side_one_W_zero (t : Site 1) (θ m : ℝ) :
    let a : ℝ := m + 4 - 4 * Real.cos θ
    let b : ℝ := m + 6 - 2 * Real.cos θ
    let σ : ℝ := Real.sin θ
    deriv (detAxial t (W_config 1 θ) m) 0 =
      Complex.I * (m : ℂ) *
        ((64 * (1 + Real.cos θ) * σ ^ 4 * b ^ 4 * (a * b + 4 * σ ^ 2) : ℝ) : ℂ) := by
  intro a b σ
  let fa : ℝ → ℂ := fun α => ((m * Real.cos α + 4 - 4 * Real.cos θ : ℝ) : ℂ)
  let fb : ℝ → ℂ := fun α => ((m * Real.cos α + 6 - 2 * Real.cos θ : ℝ) : ℂ)
  let fz : ℝ → ℂ := fun α => Complex.I * ((m * Real.sin α : ℝ) : ℂ)
  have hcos : HasDerivAt (fun α : ℝ => ((m * Real.cos α : ℝ) : ℂ)) 0 0 := by
    have h1 : HasDerivAt (fun α : ℝ => m * Real.cos α) (m * (-Real.sin 0)) 0 :=
      (Real.hasDerivAt_cos 0).const_mul m
    rw [Real.sin_zero, neg_zero, mul_zero] at h1
    simpa using h1.ofReal_comp
  have hfa : HasDerivAt fa 0 0 := by
    have heq : fa = fun α => ((m * Real.cos α : ℝ) : ℂ) + ((4 - 4 * Real.cos θ : ℝ) : ℂ) := by
      funext α; dsimp only [fa]; push_cast; ring
    rw [heq]
    simpa using hcos.add_const ((4 - 4 * Real.cos θ : ℝ) : ℂ)
  have hfb : HasDerivAt fb 0 0 := by
    have heq : fb = fun α => ((m * Real.cos α : ℝ) : ℂ) + ((6 - 2 * Real.cos θ : ℝ) : ℂ) := by
      funext α; dsimp only [fb]; push_cast; ring
    rw [heq]
    simpa using hcos.add_const ((6 - 2 * Real.cos θ : ℝ) : ℂ)
  have hfz : HasDerivAt fz (Complex.I * (m : ℂ)) 0 := by
    have h1 : HasDerivAt (fun α : ℝ => m * Real.sin α) (m * Real.cos 0) 0 :=
      (Real.hasDerivAt_sin 0).const_mul m
    rw [Real.cos_zero, mul_one] at h1
    exact h1.ofReal_comp.const_mul Complex.I
  have hfa0 : fa 0 = (a : ℂ) := by dsimp only [fa, a]; simp
  have hfb0 : fb 0 = (b : ℂ) := by dsimp only [fb, b]; simp
  have hfz0 : fz 0 = 0 := by dsimp only [fz]; simp
  have h1 := hfa.add hfz
  have h2 := (hfb.add hfz).pow 2
  have h3 := (hfb.sub hfz).pow 3
  have h4 := (((hfa.sub hfz).mul (hfb.add hfz)).add_const (4 * (σ : ℂ) ^ 2)).pow 2
  have h5 := ((hfa.add hfz).mul (hfb.sub hfz)).add_const (8 * (σ : ℂ) ^ 2)
  have hprod := (((h1.mul h2).mul h3).mul h4).mul h5
  have hfn :
      ((fa + fz) * (fb + fz) ^ 2 * (fb - fz) ^ 3 *
        (fun α => ((fa - fz) * (fb + fz)) α + 4 * (σ : ℂ) ^ 2) ^ 2 *
        (fun α => ((fa + fz) * (fb - fz)) α + 8 * (σ : ℂ) ^ 2)) =
      detAxial t (W_config 1 θ) m := by
    funext α
    exact (detAxial_side_one_W_poly t θ m α).symm
  rw [hfn] at hprod
  rw [hprod.deriv]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, hfa0, hfb0, hfz0]
  dsimp only [a, b, σ]
  push_cast
  ring

/-- **Exact closed-form `axialCharge` on `n = 1` along `W_config 1 θ`** wherever
`(bareD t (W_config 1 θ) m).det ≠ 0`:
`axialCharge t (W_config 1 θ) m = 64 * m * (1 + cos θ) * sin^4 θ / (a * b * (a * b + 4 * sin^2 θ) * (a * b + 8 * sin^2 θ))`. -/
theorem axialCharge_side_one_W_eq (t : Site 1) (θ m : ℝ)
    (hdet : (bareD t (W_config 1 θ) m).det ≠ 0) :
    let a : ℝ := m + 4 - 4 * Real.cos θ
    let b : ℝ := m + 6 - 2 * Real.cos θ
    let σ : ℝ := Real.sin θ
    axialCharge t (W_config 1 θ) m =
      64 * m * (1 + Real.cos θ) * σ ^ 4 /
        (a * b * (a * b + 4 * σ ^ 2) * (a * b + 8 * σ ^ 2)) := by
  intro a b σ
  have hdet_poly := det_bareD_side_one_W_poly t θ m
  have hdet_re_ne : a * b ^ 5 * (a * b + 4 * σ ^ 2) ^ 2 * (a * b + 8 * σ ^ 2) ≠ 0 := by
    intro h0
    apply hdet
    rw [hdet_poly]
    exact Complex.ofReal_eq_zero.mpr h0
  have ha_ne : a ≠ 0 := fun h0 => hdet_re_ne (by simp [h0])
  have hb_ne : b ≠ 0 := fun h0 => hdet_re_ne (by simp [h0])
  have h4_ne : a * b + 4 * σ ^ 2 ≠ 0 := fun h0 => hdet_re_ne (by simp [h0])
  have h8_ne : a * b + 8 * σ ^ 2 ≠ 0 := fun h0 => hdet_re_ne (by simp [h0])
  unfold axialCharge logDerivDetAxial
  rw [deriv_detAxial_side_one_W_zero t θ m, hdet_poly]
  change (Complex.I * (m : ℂ) *
      ((64 * (1 + Real.cos θ) * σ ^ 4 * b ^ 4 * (a * b + 4 * σ ^ 2) : ℝ) : ℂ) /
      ((a * b ^ 5 * (a * b + 4 * σ ^ 2) ^ 2 * (a * b + 8 * σ ^ 2) : ℝ) : ℂ)).im = _
  rw [mul_div_assoc, mul_assoc, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul]
  field_simp [ha_ne, hb_ne, h4_ne, h8_ne]
  ring

/-- **Non-triviality / non-reality witness on `n = 1` (`W_config 1 (Real.pi / 2)`):**
for every `t : Site 1` and every `m ≠ -4, m ≠ -6`:
`axialCharge t (W_config 1 (Real.pi / 2)) m = 64 * m / ((m + 4) * (m + 6) * ((m + 4) * (m + 6) + 4) * ((m + 4) * (m + 6) + 8))`.
In particular, for every `m < -8 ∨ 0 < m`, `axialCharge` is strictly nonzero (taking value
`64 / 58695` at `m = 1` and `-192 / 2185` at `m = -9`), so raw `logDerivDetAxial` is NOT
identically real on `Grid 1`. -/
theorem axialCharge_side_one_witness (t : Site 1) (m : ℝ)
    (hm4 : m ≠ -4) (hm6 : m ≠ -6) :
    axialCharge t (W_config 1 (Real.pi / 2)) m =
      64 * m / ((m + 4) * (m + 6) * ((m + 4) * (m + 6) + 4) * ((m + 4) * (m + 6) + 8)) := by
  have hdet_ne : (bareD t (W_config 1 (Real.pi / 2)) m).det ≠ 0 := by
    rw [det_bareD_side_one_witness_poly]
    refine Complex.ofReal_ne_zero.mpr ?_
    have h1 : m + 4 ≠ 0 := by intro h; exact hm4 (by linarith)
    have h2 : m + 6 ≠ 0 := by intro h; exact hm6 (by linarith)
    have h3 : (m + 5) ^ 2 + 3 ≠ 0 := by positivity
    have h4 : (m + 5) ^ 2 + 7 ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (pow_ne_zero 5 h2)) (pow_ne_zero 2 h3)) h4
  have h := axialCharge_side_one_W_eq t (Real.pi / 2) m hdet_ne
  dsimp only at h
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h
  rw [h]
  ring

/-- Concrete non-vanishing values and non-reality of `logDerivDetAxial` on `Grid 1` for all
admissible masses `m < -8 ∨ 0 < m`. -/
theorem axialCharge_side_one_nonzero_outside_Icc (t : Site 1) :
    (∀ {m : ℝ}, (m < -8 ∨ 0 < m) →
      axialCharge t (W_config 1 (Real.pi / 2)) m ≠ 0 ∧
      (logDerivDetAxial t (W_config 1 (Real.pi / 2)) m).im ≠ 0) ∧
    axialCharge t (W_config 1 (Real.pi / 2)) 1 = 64 / 58695 ∧
    axialCharge t (W_config 1 (Real.pi / 2)) (-9) = -192 / 2185 := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    have hm4 : m ≠ -4 := by rcases hm with h | h <;> linarith
    have hm6 : m ≠ -6 := by rcases hm with h | h <;> linarith
    have hm0 : m ≠ 0 := by rcases hm with h | h <;> linarith
    have hval := axialCharge_side_one_witness t m hm4 hm6
    have hq_ne : axialCharge t (W_config 1 (Real.pi / 2)) m ≠ 0 := by
      rw [hval]
      have hnum : 64 * m ≠ 0 := mul_ne_zero (by norm_num) hm0
      have h1 : m + 4 ≠ 0 := by intro h; exact hm4 (by linarith)
      have h2 : m + 6 ≠ 0 := by intro h; exact hm6 (by linarith)
      have h3 : (m + 4) * (m + 6) + 4 ≠ 0 := by nlinarith [sq_nonneg (m + 5)]
      have h4 : (m + 4) * (m + 6) + 8 ≠ 0 := by nlinarith [sq_nonneg (m + 5)]
      exact div_ne_zero hnum (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)
    exact ⟨hq_ne, hq_ne⟩
  · rw [axialCharge_side_one_witness t 1 (by norm_num) (by norm_num)]
    norm_num
  · rw [axialCharge_side_one_witness t (-9) (by norm_num) (by norm_num)]
    norm_num

/-- **Unbounded blow-up on ALL of `[-8, 0)` on `n = 1`:**
for every `t : Site 1` and every `m ∈ [-8, 0)` (including the endpoint `m = -8`!),
`|axialCharge t U m|` is unbounded on `nonzeroDetSet t m`. -/
theorem unbounded_axialCharge_on_side_one_of_mem_Ico (t : Site 1) {m : ℝ}
    (hm_lo : -8 ≤ m) (hm_hi : m < 0) (B : ℝ) :
    ∃ U ∈ nonzeroDetSet t m, B < |axialCharge t U m| := by
  by_cases hm8 : m = -8
  · subst hm8
    -- At `m = -8`, along `W_config 1 θ` (`θ ∈ (0, π)`):
    -- `axialCharge t (W_config 1 θ) (-8) = -(1 - cos θ)^2 / ((1 + cos θ) * (3 + cos θ)) → -∞` as `cos θ → -1⁺`.
    let ε : ℝ := min (1 / 2) (1 / (8 * (max B 0 + 1)))
    have hε_pos : 0 < ε := by
      dsimp only [ε]
      exact lt_min (by norm_num) (div_pos one_pos (by positivity))
    have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
    let c : ℝ := -1 + ε
    have hc_gt : -1 < c := by dsimp only [c]; linarith
    have hc_lt : c < 1 := by dsimp only [c]; linarith
    let θ : ℝ := Real.arccos c
    have hcos : Real.cos θ = c := Real.cos_arccos hc_gt.le hc_lt.le
    have hsin_sq : Real.sin θ ^ 2 = ε * (2 - ε) := by
      have h := Real.cos_sq_add_sin_sq θ
      rw [hcos] at h
      dsimp only [c] at h
      nlinarith
    have h1c : 1 + Real.cos θ = ε := by rw [hcos]; dsimp only [c]; ring
    have ha_eq : (-8 : ℝ) + 4 - 4 * Real.cos θ = -4 * ε := by rw [hcos]; dsimp only [c]; ring
    have hb_eq : (-8 : ℝ) + 6 - 2 * Real.cos θ = -2 * ε := by rw [hcos]; dsimp only [c]; ring
    have hab4_eq : (-4 * ε) * (-2 * ε) + 4 * (ε * (2 - ε)) = 4 * ε * (2 + ε) := by ring
    have hab8_eq : (-4 * ε) * (-2 * ε) + 8 * (ε * (2 - ε)) = 16 * ε := by ring
    have hdet_ne : (bareD t (W_config 1 θ) (-8)).det ≠ 0 := by
      rw [det_bareD_side_one_W_poly]
      refine Complex.ofReal_ne_zero.mpr ?_
      rw [ha_eq, hb_eq, hsin_sq, hab4_eq, hab8_eq]
      have h2ε : 2 + ε ≠ 0 := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (pow_ne_zero 5 (by linarith)))
        (pow_ne_zero 2 (by positivity))) (by positivity)
    refine ⟨W_config 1 θ, hdet_ne, ?_⟩
    have hq := axialCharge_side_one_W_eq t θ (-8) hdet_ne
    dsimp only at hq
    rw [ha_eq, hb_eq, h1c, hsin_sq, hab4_eq, hab8_eq] at hq
    have hq_simp : axialCharge t (W_config 1 θ) (-8) = -((2 - ε) ^ 2 / (ε * (2 + ε))) := by
      rw [hq]
      have h2ε : 2 + ε ≠ 0 := by linarith
      have hε_ne : ε ≠ 0 := hε_pos.ne'
      have hsin4 : Real.sin θ ^ 4 = (ε * (2 - ε)) ^ 2 := by
        calc Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 := by ring
          _ = (ε * (2 - ε)) ^ 2 := by rw [hsin_sq]
      rw [hsin4]
      field_simp [hε_ne, h2ε]
      ring
    rw [hq_simp, abs_neg, abs_of_pos (div_pos (sq_pos_of_pos (by linarith)) (mul_pos hε_pos (by linarith)))]
    have hε_ub : ε ≤ 1 / (8 * (max B 0 + 1)) := min_le_right _ _
    have h1 : (1 : ℝ) / 2 < (2 - ε) ^ 2 / (2 + ε) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    have h2 : max B 0 + 1 ≤ 1 / (8 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : 0 < 8 * (max B 0 + 1))).mp hε_ub
      linarith
    have h3 : (2 - ε) ^ 2 / (ε * (2 + ε)) = ((2 - ε) ^ 2 / (2 + ε)) * ε⁻¹ := by
      field_simp [hε_pos.ne', (by linarith : 2 + ε ≠ 0)]
    rw [h3]
    have h4 : (1 / 2 : ℝ) * ε⁻¹ < ((2 - ε) ^ 2 / (2 + ε)) * ε⁻¹ :=
      mul_lt_mul_of_pos_right h1 (inv_pos.mpr hε_pos)
    have h5 : 4 * (max B 0 + 1) ≤ (1 / 2 : ℝ) * ε⁻¹ := by
      have : 8 * (max B 0 + 1) * ε ≤ 1 := by
        have := (le_div_iff₀ (by positivity : 0 < 8 * (max B 0 + 1))).mp hε_ub
        linarith
      rw [← div_eq_mul_inv, le_div_iff₀ hε_pos]
      linarith
    linarith [le_max_left B 0, le_max_right B 0]
  · -- Strict interior `-8 < m < 0`: simple pole at `c₀ := 1 + m / 4 ∈ (-1, 1)` where `a = 0`
    -- while `1 + c₀ > 0`, `σ₀² > 0`, `b₀ > 0`, `a*b + 4*σ² → 4*σ₀² > 0`, `a*b + 8*σ² → 8*σ₀² > 0`.
    have hm_gt : -8 < m := lt_of_le_of_ne hm_lo (Ne.symm hm8)
    let c₀ : ℝ := 1 + m / 4
    have hc₀_gt : -1 < c₀ := by dsimp only [c₀]; linarith
    have hc₀_lt : c₀ < 1 := by dsimp only [c₀]; linarith
    have h1c₀ : 0 < 1 + c₀ := by linarith
    have hσ₀ : 0 < 1 - c₀ ^ 2 := by nlinarith
    have hb₀ : 0 < 4 + m / 2 := by linarith
    -- Choose `c = c₀ - δ` with small `δ > 0` so `a = 4 * δ > 0`, `b = (4 + m / 2) + 2 * δ > 0`,
    -- `1 + c ≥ (1 + c₀) / 2`, `σ² = 1 - c² ≥ (1 - c₀²) / 2`, and `|q| ≥ K / δ > B`.
    let K_num : ℝ := 64 * (-m) * ((1 + c₀) / 2) * ((1 - c₀ ^ 2) / 2) ^ 2
    have hK_num_pos : 0 < K_num := by
      dsimp only [K_num]
      have hm_neg : 0 < -m := by linarith
      positivity
    let b_hi : ℝ := (4 + m / 2) + 2
    let D_hi : ℝ := 4 * b_hi * (4 * b_hi + 4) * (4 * b_hi + 8)
    have hD_hi_pos : 0 < D_hi := by
      dsimp only [D_hi, b_hi]
      positivity
    let δ : ℝ := min (min ((1 + c₀) / 2) (min (1 / 2) ((1 - c₀ ^ 2) / 6)))
      (K_num / (D_hi * (max B 0 + 1)))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      refine lt_min (lt_min (by linarith) (lt_min (by norm_num) (by linarith))) ?_
      exact div_pos hK_num_pos (mul_pos hD_hi_pos (by positivity))
    have hδ_1 : δ ≤ (1 + c₀) / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hδ_half : δ ≤ 1 / 2 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_σ : δ ≤ (1 - c₀ ^ 2) / 6 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hδ_B : δ ≤ K_num / (D_hi * (max B 0 + 1)) := min_le_right _ _
    let c : ℝ := c₀ - δ
    have hc_gt : -1 < c := by dsimp only [c]; linarith
    have hc_lt : c < 1 := by dsimp only [c]; linarith
    let θ : ℝ := Real.arccos c
    have hcos : Real.cos θ = c := Real.cos_arccos hc_gt.le hc_lt.le
    have ha_eq : m + 4 - 4 * Real.cos θ = 4 * δ := by rw [hcos]; dsimp only [c, c₀]; ring
    have hb_eq : m + 6 - 2 * Real.cos θ = (4 + m / 2) + 2 * δ := by rw [hcos]; dsimp only [c, c₀]; ring
    have hσ_eq : Real.sin θ ^ 2 = 1 - c ^ 2 := by
      have h := Real.cos_sq_add_sin_sq θ
      rw [hcos] at h; linarith
    have hσ_lb : (1 - c₀ ^ 2) / 2 ≤ Real.sin θ ^ 2 := by
      rw [hσ_eq]
      dsimp only [c]
      -- `1 - (c₀ - δ)² = (1 - c₀²) + 2 c₀ δ - δ² ≥ (1 - c₀²) - 2 δ - δ = (1 - c₀²) - 3 δ`
      have h2c : -2 * δ ≤ 2 * c₀ * δ := by nlinarith
      have hd2 : δ ^ 2 ≤ δ := by nlinarith
      linarith
    have hσ_pos : 0 < Real.sin θ ^ 2 := lt_of_lt_of_le (by linarith) hσ_lb
    have hσ_ub : Real.sin θ ^ 2 ≤ 1 := by rw [hσ_eq]; nlinarith
    have ha_pos : 0 < 4 * δ := by linarith
    have hb_pos : 0 < (4 + m / 2) + 2 * δ := by linarith
    have hb_ub : (4 + m / 2) + 2 * δ ≤ b_hi := by dsimp only [b_hi]; linarith
    have hdet_ne : (bareD t (W_config 1 θ) m).det ≠ 0 := by
      rw [det_bareD_side_one_W_poly]
      refine Complex.ofReal_ne_zero.mpr ?_
      rw [ha_eq, hb_eq]
      have h_ab : 0 < (4 * δ) * ((4 + m / 2) + 2 * δ) := mul_pos ha_pos hb_pos
      have h4p : 0 < (4 * δ) * ((4 + m / 2) + 2 * δ) + 4 * Real.sin θ ^ 2 := by linarith
      have h8p : 0 < (4 * δ) * ((4 + m / 2) + 2 * δ) + 8 * Real.sin θ ^ 2 := by linarith
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha_pos.ne' (pow_ne_zero 5 hb_pos.ne'))
        (pow_ne_zero 2 h4p.ne')) h8p.ne'
    refine ⟨W_config 1 θ, hdet_ne, ?_⟩
    have hq := axialCharge_side_one_W_eq t θ m hdet_ne
    dsimp only at hq
    rw [ha_eq, hb_eq] at hq
    set b_val : ℝ := (4 + m / 2) + 2 * δ
    set den : ℝ := 4 * δ * b_val * (4 * δ * b_val + 4 * Real.sin θ ^ 2) *
      (4 * δ * b_val + 8 * Real.sin θ ^ 2)
    have h_ab_pos : 0 < 4 * δ * b_val := mul_pos ha_pos hb_pos
    have h4_pos : 0 < 4 * δ * b_val + 4 * Real.sin θ ^ 2 := by linarith
    have h8_pos : 0 < 4 * δ * b_val + 8 * Real.sin θ ^ 2 := by linarith
    have hden_pos : 0 < den := mul_pos (mul_pos h_ab_pos h4_pos) h8_pos
    have hden_ub : den ≤ δ * D_hi := by
      dsimp only [den]
      have hb_hi_pos : 0 < b_hi := by dsimp only [b_hi]; linarith only [hb₀]
      have h1 : 4 * δ * b_val ≤ 4 * δ * b_hi := mul_le_mul_of_nonneg_left hb_ub ha_pos.le
      have h4δ_le : 4 * δ ≤ 4 := by linarith only [hδ_half]
      have h1' : 4 * δ * b_val ≤ 4 * b_hi :=
        h1.trans (mul_le_mul_of_nonneg_right h4δ_le hb_hi_pos.le)
      have h2 : 4 * δ * b_val + 4 * Real.sin θ ^ 2 ≤ 4 * b_hi + 4 := by linarith only [h1', hσ_ub]
      have h3 : 4 * δ * b_val + 8 * Real.sin θ ^ 2 ≤ 4 * b_hi + 8 := by linarith only [h1', hσ_ub]
      have h4b_nn : 0 ≤ 4 * δ * b_hi := mul_nonneg ha_pos.le hb_hi_pos.le
      have hmul1 : (4 * δ * b_val) * (4 * δ * b_val + 4 * Real.sin θ ^ 2) ≤
          (4 * δ * b_hi) * (4 * b_hi + 4) :=
        mul_le_mul h1 h2 h4_pos.le h4b_nn
      have hmul2 := mul_le_mul hmul1 h3 h8_pos.le
        (mul_nonneg h4b_nn (by linarith only [hb_hi_pos]))
      exact hmul2.trans_eq (by dsimp only [D_hi]; ring)
    have hnum_lb : K_num ≤ 64 * (-m) * (1 + Real.cos θ) * Real.sin θ ^ 4 := by
      dsimp only [K_num]
      have h1c_lb : (1 + c₀) / 2 ≤ 1 + Real.cos θ := by
        rw [hcos]; dsimp only [c]; linarith only [hδ_1]
      have hsin4 : ((1 - c₀ ^ 2) / 2) ^ 2 ≤ Real.sin θ ^ 4 := by
        have h := pow_le_pow_left₀ (by linarith only [hσ₀]) hσ_lb 2
        simpa [show (Real.sin θ ^ 2) ^ 2 = Real.sin θ ^ 4 by ring] using h
      have hm_neg : 0 < -m := by linarith only [hm_hi]
      have h64m_nn : 0 ≤ 64 * (-m) := by linarith only [hm_neg]
      have hmul1 : 64 * (-m) * ((1 + c₀) / 2) ≤ 64 * (-m) * (1 + Real.cos θ) :=
        mul_le_mul_of_nonneg_left h1c_lb h64m_nn
      exact mul_le_mul hmul1 hsin4 (sq_nonneg _)
        (mul_nonneg h64m_nn (by linarith only [h1c₀, h1c_lb]))
    have hq_abs : |axialCharge t (W_config 1 θ) m| =
        64 * (-m) * (1 + Real.cos θ) * Real.sin θ ^ 4 / den := by
      rw [hq, abs_div, abs_of_pos hden_pos]
      congr 1
      have hneg_eq : 64 * m * (1 + Real.cos θ) * Real.sin θ ^ 4 =
          -(64 * (-m) * (1 + Real.cos θ) * Real.sin θ ^ 4) := by ring
      rw [hneg_eq, abs_neg, abs_of_pos (lt_of_lt_of_le hK_num_pos hnum_lb)]
    rw [hq_abs]
    have hfrac_lb : K_num / (δ * D_hi) ≤ 64 * (-m) * (1 + Real.cos θ) * Real.sin θ ^ 4 / den := by
      calc
        K_num / (δ * D_hi) ≤ K_num / den :=
          div_le_div_of_nonneg_left hK_num_pos.le hden_pos hden_ub
        _ ≤ 64 * (-m) * (1 + Real.cos θ) * Real.sin θ ^ 4 / den :=
          div_le_div_of_nonneg_right hnum_lb hden_pos.le
    have hB_le : max B 0 + 1 ≤ K_num / (δ * D_hi) := by
      rw [le_div_iff₀ (mul_pos hδ_pos hD_hi_pos)]
      have hmax_pos : 0 < max B 0 + 1 := by linarith only [le_max_right B 0]
      have h := (le_div_iff₀ (mul_pos hD_hi_pos hmax_pos)).mp hδ_B
      have heq_mul : (max B 0 + 1) * (δ * D_hi) = δ * (D_hi * (max B 0 + 1)) := by ring
      rw [heq_mul]
      exact h
    have hB_le_max : B ≤ max B 0 := le_max_left B 0
    linarith only [hB_le_max, hB_le, hfrac_lb]

/-- **Non-extendability on `n = 1` for every `m ∈ [-8, 0)`:**
no continuous real function `Q : C(Grid 1, ℝ)` agrees with `axialCharge t · m` on
`nonzeroDetSet t m` (so `axialCharge` is NOT an admissible charge for `T002-10` through `T002-12`
anywhere on `[-8, 0)`). -/
theorem no_continuous_extension_on_side_one_of_mem_Ico (t : Site 1) {m : ℝ}
    (hm_lo : -8 ≤ m) (hm_hi : m < 0) :
    ¬ ∃ Q : C(Grid 1, ℝ), ∀ U ∈ nonzeroDetSet t m, Q U = axialCharge t U m := by
  rintro ⟨Q, hQ⟩
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn Q.continuous.continuousOn
  obtain ⟨U, hU_mem, hU_gt⟩ := unbounded_axialCharge_on_side_one_of_mem_Ico t hm_lo hm_hi B
  have hle : |Q U| ≤ B := by
    simpa [Real.norm_eq_abs] using hB U (Set.mem_univ U)
  rw [hQ U hU_mem] at hle
  linarith

/-- **Exact admissibility dichotomy on `n = 1` for all nonzero masses `m ≠ 0`:**
for every `t : Site 1` and every `m ≠ 0`, `axialCharge t · m` admits a continuous real extension
`Q : C(Grid 1, ℝ)` on `Grid 1` (admissible for `T002-10` through `T002-12`) if and only if
`m < -8 ∨ 0 < m`. -/
theorem exists_continuous_extension_on_side_one_iff (t : Site 1) {m : ℝ} (hm0 : m ≠ 0) :
    (∃ Q : C(Grid 1, ℝ), ∀ U ∈ nonzeroDetSet t m, Q U = axialCharge t U m) ↔
      (m < -8 ∨ 0 < m) := by
  constructor
  · intro hex
    by_contra h
    push Not at h
    have hm_lt : m < 0 := lt_of_le_of_ne h.2 hm0
    exact no_continuous_extension_on_side_one_of_mem_Ico t h.1 hm_lt hex
  · intro hm
    exact ⟨axialChargeMap t m hm, fun _ _ => rfl⟩

end SideOneAnalysis

/-! ## 5. Reflection antisymmetry, seam independence, and first moment via `T002-13` -/

section SymmetryAndFirstMoment

variable {n : Side}

/-- Spin-lift action on `g5` for a single-axis reflection `P = g5 * gamma a`:
`star (g5 * gamma a) * g5 * (g5 * gamma a) = -g5`. -/
theorem star_mir_mul_g5_mul_mir (a : Axis) :
    star (g5 * gamma a) * g5 * (g5 * gamma a) = -g5 := by
  rw [star_mul, YM.QCD.Lat.gamma_star, g5_star]
  calc
    gamma a * g5 * g5 * (g5 * gamma a)
        = gamma a * (g5 * g5) * g5 * gamma a := by simp only [Matrix.mul_assoc]
    _ = gamma a * g5 * gamma a := by rw [g5_sq, mul_one]
    _ = -(g5 * gamma a) * gamma a := by rw [five a]
    _ = -(g5 * (gamma a * gamma a)) := by rw [neg_mul, Matrix.mul_assoc]
    _ = -g5 := by rw [YM.QCD.Lat.gamma_sq a, mul_one]

/-- Given a seam cocycle `Glare s t t' b l` and spin lift `Swing s P`, conjugating `chirality n`
by `W := hues b s l P` satisfies `W * chirality n * star W = onSpin n (star P * g5 * P)`. -/
theorem hues_mul_chirality_mul_star {s : Signed} {b t t' : Site n} {l : Site n → ℂ} {P : Spike}
    (h : Glare s t t' b l) (hp : Swing s P) :
    hues b s l P * chirality n * star (hues b s l P) = onSpin n (star P * g5 * P) := by
  have he : onSpin n (star P * g5 * P) * hues b s l P = hues b s l P * chirality n := by
    unfold chirality onSpin hues
    rw [YM.QCD.Lat.ride_mul, YM.QCD.Lat.ride_mul, Equiv.refl_trans, Equiv.trans_refl]
    congr 1
    funext x
    simp only [Equiv.refl_apply, Matrix.mul_smul, Matrix.smul_mul, wave_mul]
    congr 2
    rw [Matrix.mul_assoc, hp.unit.2, mul_one]
  calc
    hues b s l P * chirality n * star (hues b s l P)
        = onSpin n (star P * g5 * P) * (hues b s l P * star (hues b s l P)) := by
          rw [← he, Matrix.mul_assoc]
    _ = onSpin n (star P * g5 * P) := by rw [(colour_wheel h hp).2, mul_one]

/-- Given a seam cocycle `Glare (Signed.mirror a) t t' 0 l` for the single-axis reflection
`Signed.mirror a` with spin lift `P = g5 * gamma a`, conjugation by
`W := hues 0 (Signed.mirror a) l P` negates `chirality n`: `W * chirality n * star W = -chirality n`. -/
theorem hues_chirality_mirror {t t' : Site n} {l : Site n → ℂ} (a : Axis)
    (h : Glare (Signed.mirror a) t t' (0 : Site n) l) :
    hues (0 : Site n) (Signed.mirror a) l (g5 * gamma a) * chirality n *
      star (hues (0 : Site n) (Signed.mirror a) l (g5 * gamma a)) = -chirality n := by
  rw [hues_mul_chirality_mul_star h (Swing.mir a), star_mir_mul_g5_mul_mir a]
  unfold chirality onSpin
  ext ⟨x, f₁⟩ ⟨y, f₂⟩
  by_cases hxy : x = y
  · subst hxy
    simp [YM.QCD.Lat.rr, YM.QCD.Revolve.wave_neg]
  · simp [YM.QCD.Lat.rr, hxy]

/-- Given a seam cocycle `Glare (1 : Signed) t t' b l` for a pure lattice translation `s = 1`
with trivial spin lift `P = 1`, conjugation by `W := hues b 1 l 1` preserves `chirality n`:
`W * chirality n * star W = chirality n`. -/
theorem hues_chirality_one {b t t' : Site n} {l : Site n → ℂ}
    (h : Glare (1 : Signed) t t' b l) :
    hues b (1 : Signed) l (1 : Spike) * chirality n *
      star (hues b (1 : Signed) l (1 : Spike)) = chirality n := by
  rw [hues_mul_chirality_mul_star h Swing.none]
  simp [chirality]

/-- Given a seam cocycle `Glare (Signed.mirror a) t t' 0 l`, unitary reflection covariance of
`axialD` under `pull (Signed.mirror a) 0` (simultaneously allowing arbitrary seam change `t` to `t'`)
holds with `W := hues 0 (Signed.mirror a) l (g5 * gamma a)`:
`axialD t (pull (Signed.mirror a) 0 U) m α = W * axialD t' U m (-α) * star W`. -/
theorem axialD_pull_mirror_hues {t t' : Site n} {l : Site n → ℂ} (a : Axis)
    (h : Glare (Signed.mirror a) t t' (0 : Site n) l) (U : Grid n) (m α : ℝ) :
    let W := hues (0 : Site n) (Signed.mirror a) l (g5 * gamma a)
    axialD t (pull (Signed.mirror a) (0 : Site n) U) m α = W * axialD t' U m (-α) * star W := by
  intro W
  have h1 : axialD t (pull (Signed.mirror a) (0 : Site n) U) m α =
      bareD t (pull (Signed.mirror a) (0 : Site n) U) (m * Real.cos α) +
        (Complex.I * ((m * Real.sin α : ℝ) : ℂ)) • chirality n := by
    unfold axialD bareD; abel
  have h2 : axialD t' U m (-α) =
      bareD t' U (m * Real.cos α) -
        (Complex.I * ((m * Real.sin α : ℝ) : ℂ)) • chirality n := by
    unfold axialD bareD
    rw [Real.cos_neg, Real.sin_neg]
    push_cast
    rw [mul_neg, mul_neg, neg_smul, sub_eq_add_neg]
    abel
  rw [h1, h2, bareD_pull_hues h (Swing.mir a) U (m * Real.cos α), mul_sub, sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, hues_chirality_mirror a h, smul_neg, sub_neg_eq_add]

/-- Exact determinant parity of `detAxial` under any single-axis reflection `pull (Signed.mirror a) 0`
(and arbitrary seam change `t` to `t'`):
`detAxial t (pull (Signed.mirror a) 0 U) m α = detAxial t' U m (-α)`. -/
theorem detAxial_pull_mirror (a : Axis) (t t' : Site n) (U : Grid n) (m α : ℝ) :
    detAxial t (pull (Signed.mirror a) (0 : Site n) U) m α = detAxial t' U m (-α) := by
  obtain ⟨l, hl⟩ := shades (Signed.mirror a) t t' (0 : Site n)
  let W := hues (0 : Site n) (Signed.mirror a) l (g5 * gamma a)
  unfold detAxial
  rw [axialD_pull_mirror_hues a hl U m α, Matrix.det_mul, Matrix.det_mul]
  have hdetW : W.det * (star W).det = 1 := by
    rw [← Matrix.det_mul, (colour_wheel hl (Swing.mir a)).2, Matrix.det_one]
  calc
    W.det * (axialD t' U m (-α)).det * (star W).det
        = (W.det * (star W).det) * (axialD t' U m (-α)).det := by ring
    _ = 1 * (axialD t' U m (-α)).det := by rw [hdetW]
    _ = (axialD t' U m (-α)).det := one_mul _

/-- Exact determinant invariance of `detAxial` under translations `pull 1 b` and seam changes
`t` to `t'`: `detAxial t (pull 1 b U) m α = detAxial t' U m α`. -/
theorem detAxial_pull_translation_seam (b t t' : Site n) (U : Grid n) (m α : ℝ) :
    detAxial t (pull (1 : Signed) b U) m α = detAxial t' U m α := by
  obtain ⟨l, hl⟩ := shades (1 : Signed) t t' b
  let W := hues b (1 : Signed) l (1 : Spike)
  have hax : axialD t (pull (1 : Signed) b U) m α = W * axialD t' U m α * star W := by
    have h1 : axialD t (pull (1 : Signed) b U) m α =
        bareD t (pull (1 : Signed) b U) (m * Real.cos α) +
          (Complex.I * ((m * Real.sin α : ℝ) : ℂ)) • chirality n := by
      unfold axialD bareD; abel
    have h2 : axialD t' U m α =
        bareD t' U (m * Real.cos α) +
          (Complex.I * ((m * Real.sin α : ℝ) : ℂ)) • chirality n := by
      unfold axialD bareD; abel
    rw [h1, h2, bareD_pull_hues hl Swing.none U (m * Real.cos α), mul_add, add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hues_chirality_one hl]
  unfold detAxial
  rw [hax, Matrix.det_mul, Matrix.det_mul]
  have hdetW : W.det * (star W).det = 1 := by
    rw [← Matrix.det_mul, (colour_wheel hl Swing.none).2, Matrix.det_one]
  calc
    W.det * (axialD t' U m α).det * (star W).det
        = (W.det * (star W).det) * (axialD t' U m α).det := by ring
    _ = 1 * (axialD t' U m α).det := by rw [hdetW]
    _ = (axialD t' U m α).det := one_mul _

/-- **Reflection antisymmetry of `logDerivDetAxial` and `axialCharge`:**
for every `n : Side`, `a : Axis`, `t : Site n`, `U : Grid n`, and `m : ℝ`:
`logDerivDetAxial t (pull (Signed.mirror a) 0 U) m = -logDerivDetAxial t U m` and
`axialCharge t (pull (Signed.mirror a) 0 U) m = -axialCharge t U m`. -/
theorem logDerivDetAxial_pull_mirror (a : Axis) (t : Site n) (U : Grid n) (m : ℝ) :
    logDerivDetAxial t (pull (Signed.mirror a) (0 : Site n) U) m = -logDerivDetAxial t U m := by
  have hfun : detAxial t (pull (Signed.mirror a) (0 : Site n) U) m =
      fun α : ℝ => detAxial t U m (-α) :=
    funext fun α => detAxial_pull_mirror a t t U m α
  have hderiv : deriv (detAxial t (pull (Signed.mirror a) (0 : Site n) U) m) 0 =
      -deriv (detAxial t U m) 0 := by
    rw [hfun]
    have h0 : HasDerivAt (detAxial t U m)
        (Complex.I * (m : ℂ) * ((bareD t U m).adjugate * chirality n).trace) (-0) := by
      simpa only [neg_zero] using hasDerivAt_detAxial_zero t U m
    have hcomp := HasDerivAt.scomp (0 : ℝ) h0 (hasDerivAt_neg (0 : ℝ))
    have h1 := hcomp.deriv
    rw [deriv_detAxial_zero]
    simpa [Function.comp_def, neg_one_smul] using h1
  unfold logDerivDetAxial
  rw [hderiv, det_bareD_pull (Signed.mirror a) t t (0 : Site n) U m, neg_div]

theorem axialCharge_pull_mirror (a : Axis) (t : Site n) (U : Grid n) (m : ℝ) :
    axialCharge t (pull (Signed.mirror a) (0 : Site n) U) m = -axialCharge t U m := by
  unfold axialCharge
  rw [logDerivDetAxial_pull_mirror, Complex.neg_im]

/-- Translation and seam-location invariance of `axialCharge`. -/
theorem axialCharge_pull_translation_seam (b t t' : Site n) (U : Grid n) (m : ℝ) :
    axialCharge t (pull (1 : Signed) b U) m = axialCharge t' U m := by
  have hfun : detAxial t (pull (1 : Signed) b U) m = detAxial t' U m :=
    funext fun α => detAxial_pull_translation_seam b t t' U m α
  unfold axialCharge logDerivDetAxial
  rw [hfun, det_bareD_pull (1 : Signed) t t' b U m]

theorem axialCharge_seam_indep (t t' : Site n) (U : Grid n) (m : ℝ) :
    axialCharge t U m = axialCharge t' U m := by
  have h := axialCharge_pull_translation_seam (0 : Site n) t t' U m
  have hid : pull (1 : Signed) (0 : Site n) U = U :=
    pull_id (R := YM.Lattice.Per n) (K := su.El) U
  rwa [hid] at h

theorem axialCharge_pull_translation (b t : Site n) (U : Grid n) (m : ℝ) :
    axialCharge t (pull (1 : Signed) b U) m = axialCharge t U m :=
  axialCharge_pull_translation_seam b t t U m

/-- At the flat identity gauge configuration `U = 1`, `axialCharge t 1 m = 0` for all `n, t, m`
(an immediate consequence of `axialCharge_pull_mirror`, since `pull (Signed.mirror 0) 0 1 = 1`). -/
theorem axialCharge_one_eq_zero (t : Site n) (m : ℝ) :
    axialCharge t (1 : Grid n) m = 0 := by
  have hpull1 : pull (Signed.mirror (0 : Axis)) (0 : Site n) (1 : Grid n) = (1 : Grid n) := by
    funext e
    unfold pull YM.Lattice.Step.read
    split_ifs <;> simp
  have h := axialCharge_pull_mirror (0 : Axis) t (1 : Grid n) m
  rw [hpull1] at h
  linarith

variable {F : ℕ}

/-- **Main first-moment and `T002-10`–`T002-13` response theorem for all admissible masses
`m < -8 ∨ 0 < m`:**
for EVERY finite torus side `n : Side`, flavor count `F : ℕ`, finite regulator
`R : Regulator n F` (arbitrary `R.β`, `R.t`, `R.m : Flavor F → ℝ`), seam `t : Site n`, and bare
mass `m : ℝ` with `hm : m < -8 ∨ 0 < m`, let `Q := axialChargeMap t m hm : C(Grid n, ℝ)`. Then:
1. `R.raw (chargeInsertion Q) = 0` and `firstMoment R Q = 0` (unconditionally, via `T002_13` and
   reflection antisymmetry under `pull (Signed.mirror 0) 0`, without requiring `R.Z ≠ 0` or
   `0 ≤ R.gaugeRate`);
2. Whenever `hZ : R.Z ≠ 0`:
   - (`T002-10`) `tiltedUnitAverage R Q r ≠ 0` on `|r| < ‖R.Z‖ / (chargeMomentAbs R Q + 1)`;
   - (`T002-11`) for every insertion `x : Insertion n F`,
     `HasDerivAt (fun r => tiltedFunctional R Q r x) (Complex.I * R.average (chargeInsertion Q * x)) 0`;
   - (`T002-12`) for every `V > 0`, `HasDerivAt (vacuumEnergyDensity R Q V) 0 0`,
     `HasDerivAt (deriv (vacuumEnergyDensity R Q V)) (secondMoment R Q / (V : ℂ)) 0`, and
     `iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = secondMoment R Q / (V : ℂ)`. -/
theorem firstMoment_and_response_of_axialChargeMap (R : Regulator n F)
    (t : Site n) (m : ℝ) (hm : m < -8 ∨ 0 < m) :
    let Q : C(Grid n, ℝ) := axialChargeMap t m hm
    R.raw (chargeInsertion Q) = 0 ∧
    firstMoment R Q = 0 ∧
    (R.Z ≠ 0 →
      (0 < ‖R.Z‖ / (chargeMomentAbs R Q + 1) ∧
        ∀ r : ℝ, |r| < ‖R.Z‖ / (chargeMomentAbs R Q + 1) → tiltedUnitAverage R Q r ≠ 0) ∧
      (∀ x : YM.QCD.Lat.Insertion n F,
        HasDerivAt (fun r : ℝ => tiltedFunctional R Q r x)
          (Complex.I * R.average (chargeInsertion Q * x)) 0) ∧
      (∀ V : ℝ, 0 < V →
        HasDerivAt (vacuumEnergyDensity R Q V) 0 0 ∧
        HasDerivAt (deriv (vacuumEnergyDensity R Q V)) (secondMoment R Q / (V : ℂ)) 0 ∧
        iteratedDeriv 2 (vacuumEnergyDensity R Q V) 0 = secondMoment R Q / (V : ℂ))) := by
  intro Q
  have hodd : ∀ U : Grid n, Q (pull (Signed.mirror (0 : Axis)) (0 : Site n) U) = -Q U :=
    fun U => axialCharge_pull_mirror (0 : Axis) t U m
  obtain ⟨hraw, hm1, hcurv⟩ :=
    firstMoment_and_curvature_of_odd R (Signed.mirror (0 : Axis)) (0 : Site n) Q hodd
  refine ⟨hraw, hm1, fun hZ => ⟨?_, ?_, fun V hV => hcurv V hZ hV⟩⟩
  · obtain ⟨hδ, hball⟩ := tiltedUnitAverage_re_pos_and_ne_zero_on_explicit_radius R Q hZ
    exact ⟨hδ, fun r hr => (hball r hr).2⟩
  · intro x
    have hresp := hasDerivAt_tiltedFunctional_zero R Q x hZ
    have havg0 : R.average (chargeInsertion Q) = 0 := hm1
    rw [havg0, zero_mul, sub_zero] at hresp
    exact hresp

/-- For `m = 0`, the trivial continuous zero extension `Q₀ := ContinuousMap.const (Grid n) 0`
also satisfies `R.raw (chargeInsertion Q₀) = 0` and `firstMoment R Q₀ = 0` unconditionally. -/
theorem firstMoment_massless_extension_eq_zero (R : Regulator n F) :
    let Q₀ : C(Grid n, ℝ) := ContinuousMap.const (Grid n) (0 : ℝ)
    R.raw (chargeInsertion Q₀) = 0 ∧ firstMoment R Q₀ = 0 := by
  intro Q₀
  have hodd : ∀ U : Grid n, Q₀ (pull (Signed.mirror (0 : Axis)) (0 : Site n) U) = -Q₀ U := by
    intro U
    simp [Q₀]
  exact (firstMoment_and_curvature_of_odd R (Signed.mirror (0 : Axis)) (0 : Site n) Q₀ hodd).imp
    id fun h => h.1

end SymmetryAndFirstMoment

/-! ## 6. Signed upstream provenance record -/

/-- Pinned upstream declarations cited and used in `T002_14`. -/
def t002_14_sources : LeanProvenance where
  localDecl := ``firstMoment_and_response_of_axialChargeMap
  sources := [
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.bareD },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.singleHop },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.chirality },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.chi_star },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.chi_sq },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.gamma5 },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.onSpin },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.wave },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.touch },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.seam },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.shift },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.thread },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.gamma },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.gamma_star },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.gamma_sq },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.g5 },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.g5_star },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.g5_sq },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.five },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.lo },
    { moduleName := `YM.QCD.Lattice.Gamma, declaration := ``YM.QCD.Lat.hi },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.realD },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.det_sign },
    { moduleName := `YM.QCD.Lattice.Coercion, declaration := ``YM.QCD.Lat.det_strict },
    { moduleName := `YM.QCD.Lattice.Cut, declaration := ``YM.QCD.Lat.continuous_bareD },
    { moduleName := `YM.QCD.Revolve.Pin, declaration := ``YM.QCD.Revolve.Swing },
    { moduleName := `YM.QCD.Revolve.Pin, declaration := ``YM.QCD.Revolve.Swing.mir },
    { moduleName := `YM.QCD.Revolve.Pin, declaration := ``YM.QCD.Revolve.Swing.none },
    { moduleName := `YM.QCD.Revolve.Shade, declaration := ``YM.QCD.Revolve.Glare },
    { moduleName := `YM.QCD.Revolve.Shade, declaration := ``YM.QCD.Revolve.shades },
    { moduleName := `YM.QCD.Revolve.Wrap, declaration := ``YM.QCD.Revolve.hues },
    { moduleName := `YM.QCD.Revolve.Wrap, declaration := ``YM.QCD.Revolve.colour_wheel },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.pull },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.pull_id },
    { moduleName := `YM.Space.Index, declaration := ``YM.Signed.mirror },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.raw },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_14_sources.sources do checkSource source

end

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_14
