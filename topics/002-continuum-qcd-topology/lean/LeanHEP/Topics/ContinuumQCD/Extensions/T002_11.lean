/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Linear response of a finite observable

Fix a regulator, a continuous real charge and an insertion. When the partition
function is nonzero, the derivative of the normalized tilted functional at the
origin is `i` times the covariance of the charge with the insertion. The proof
passes the derivative through the finite regulator integral with the bound
`|Q U| * ‖scalarDensity R x U‖`. The Grassmann density stays to the left of the
insertion throughout. When the partition function vanishes, the totalized
functional is identically zero and has derivative zero.

The regulator and its raw and normalized integrals are from
`YM.Massive.Finite.Core` at revision `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_11

open Filter MeasureTheory Set Topology
open YM.Lattice (Side)
open YM.QCD (su)
open YM.QCD.Lat (Grid Insertion Fields)
open YM.QCD.Grass (ber continuous_ber)
open YM.Wilson (prior)
open YM.Massive
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_02
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_10

/-- Differentiating a real phase parameter at zero inserts one factor of the charge. -/
theorem hasDerivAt_phase_integral {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (Q : C(X, ℝ)) (h : C(X, ℂ)) :
    HasDerivAt (fun t : ℝ => ∫ u, Complex.exp (Complex.I * (t : ℂ) * (Q u : ℂ)) * h u ∂μ)
      (Complex.I * ∫ u, (Q u : ℂ) * h u ∂μ) 0 := by
  let phase (t : ℝ) (u : X) := Complex.exp (Complex.I * (t : ℂ) * (Q u : ℂ))
  let F (t : ℝ) (u : X) := phase t u * h u
  let D (t : ℝ) (u : X) := phase t u * (Complex.I * (Q u : ℂ)) * h u
  let b (u : X) := |Q u| * ‖h u‖
  have hcF (t : ℝ) : Continuous (F t) := by
    dsimp [F, phase]
    fun_prop
  have hcD (t : ℝ) : Continuous (D t) := by
    dsimp [D, phase]
    fun_prop
  have hcb : Continuous b := Q.continuous.abs.mul h.continuous.norm
  have hphase (t : ℝ) (u : X) : ‖phase t u‖ = 1 := by
    simpa only [phase, Complex.ofReal_mul, mul_assoc] using
      Complex.norm_exp_I_mul_ofReal (t * Q u)
  have hbound (t : ℝ) (u : X) : ‖D t u‖ ≤ b u := by
    simp [D, b, hphase, Complex.norm_real, Real.norm_eq_abs]
  have hdiff (t : ℝ) (u : X) : HasDerivAt (fun s => F s u) (D t u) t := by
    have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    simpa only [F, D, phase, mul_one] using
      ((((hc.const_mul Complex.I).mul_const (Q u : ℂ)).cexp).mul_const (h u))
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := μ) (x₀ := (0 : ℝ)) (bound := b) (s := univ)
    univ_mem (Eventually.of_forall fun t => (hcF t).aestronglyMeasurable)
    ((hcF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcD 0).aestronglyMeasurable (Eventually.of_forall fun u t _ => hbound t u)
    (hcb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun u t _ => hdiff t u)).2
  simpa only [F, D, phase, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, mul_assoc, integral_const_mul] using hd

variable {n : Side} {F : ℕ}

/-- The real charge viewed as a scalar insertion in the finite Grassmann algebra. -/
noncomputable def chargeInsertion (Q : C(Grid n, ℝ)) : Insertion n F :=
  ⟨fun U => (Q U : ℂ) • (1 : Fields n F), by fun_prop⟩

/-- The complex density of an insertion after Berezin integration at fixed links. -/
noncomputable def scalarDensity (R : Regulator n F) (x : Insertion n F) : C(Grid n, ℂ) :=
  ⟨fun U => ber _ ((R.density * x) U), continuous_ber.comp (R.density * x).continuous⟩

theorem ber_scalar_insert (d x : Fields n F) (z : ℂ) :
    ber _ (d * ((z • (1 : Fields n F)) * x)) = z * ber _ (d * x) := by
  rw [smul_mul_assoc, one_mul, mul_smul_comm, map_smul, smul_eq_mul]

theorem raw_tilt_mul_eq_integral (R : Regulator n F) (Q : C(Grid n, ℝ))
    (x : Insertion n F) (t : ℝ) :
    R.raw (tiltInsertion Q t * x) =
      ∫ U, Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * scalarDensity R x U ∂prior su n := by
  apply integral_congr_ae
  exact ae_of_all _ fun U => ber_scalar_insert (R.density U) (x U) _

theorem raw_charge_mul_eq_integral (R : Regulator n F) (Q : C(Grid n, ℝ))
    (x : Insertion n F) :
    R.raw (chargeInsertion Q * x) = ∫ U, (Q U : ℂ) * scalarDensity R x U ∂prior su n := by
  apply integral_congr_ae
  exact ae_of_all _ fun U => ber_scalar_insert (R.density U) (x U) _

/-- The derivative of the raw numerator inserts the charge immediately to the left of `x`. -/
theorem hasDerivAt_raw_tilt_zero (R : Regulator n F) (Q : C(Grid n, ℝ)) (x : Insertion n F) :
    HasDerivAt (fun t : ℝ => R.raw (tiltInsertion Q t * x))
      (Complex.I * R.raw (chargeInsertion Q * x)) 0 := by
  simpa only [raw_tilt_mul_eq_integral, raw_charge_mul_eq_integral] using
    hasDerivAt_phase_integral (prior su n) Q (scalarDensity R x)

/-- Multiplication by the fixed inverse partition function carries the raw derivative
to the derivative of the numerator expressed in terms of normalized averages. -/
theorem hasDerivAt_tiltedAverage_zero (R : Regulator n F) (Q : C(Grid n, ℝ)) (x : Insertion n F) :
    HasDerivAt (fun t : ℝ => R.average (tiltInsertion Q t * x))
      (Complex.I * R.average (chargeInsertion Q * x)) 0 := by
  simp only [average_apply]
  apply ((hasDerivAt_raw_tilt_zero R Q x).const_mul R.Z⁻¹).congr_deriv
  ring

/-- At fixed regulator and nonzero partition function, the real derivative at zero
is the connected charge-insertion average multiplied by the imaginary unit. -/
theorem hasDerivAt_tiltedFunctional_zero (R : Regulator n F) (Q : C(Grid n, ℝ))
    (x : Insertion n F) (hZ : R.Z ≠ 0) :
    HasDerivAt (fun t : ℝ => tiltedFunctional R Q t x)
      (Complex.I * (R.average (chargeInsertion Q * x) -
        R.average (chargeInsertion Q) * R.average x)) 0 := by
  have hd : HasDerivAt (tiltedUnitAverage R Q) (Complex.I * R.average (chargeInsertion Q)) 0 := by
    change HasDerivAt (fun t : ℝ => R.average (tiltInsertion Q t)) _ 0
    simpa only [mul_one] using hasDerivAt_tiltedAverage_zero R Q (1 : Insertion n F)
  have hunit : tiltedUnitAverage R Q 0 = 1 := by
    rw [tiltedUnitAverage_zero, R.average_one hZ]
  have hquot := (hasDerivAt_tiltedAverage_zero R Q x).fun_div hd (hunit.trans_ne one_ne_zero)
  have heq : (fun t : ℝ => tiltedFunctional R Q t x) =
      fun t => R.average (tiltInsertion Q t * x) / tiltedUnitAverage R Q t := by
    funext t
    exact (mul_comm (tiltedUnitAverage R Q t)⁻¹ (R.average (tiltInsertion Q t * x))).trans
      (div_eq_mul_inv _ _).symm
  rw [heq]
  apply hquot.congr_deriv
  rw [hunit, tiltInsertion_zero, one_mul]
  ring

/-- When the partition function vanishes, the totalized functional has zero derivative. -/
theorem hasDerivAt_tiltedFunctional_of_Z_eq_zero (R : Regulator n F) (Q : C(Grid n, ℝ))
    (x : Insertion n F) (hZ : R.Z = 0) :
    HasDerivAt (fun t : ℝ => tiltedFunctional R Q t x) 0 0 := by
  simpa only [tiltedFunctional_eq_zero_of_Z_eq_zero R Q hZ, LinearMap.zero_apply] using
    (hasDerivAt_const (𝕜 := ℝ) 0 (0 : ℂ))

def responseProvenance : LeanProvenance where
  localDecl := ``hasDerivAt_tiltedFunctional_zero
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.joint },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.raw },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.average_one }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in responseProvenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_11
