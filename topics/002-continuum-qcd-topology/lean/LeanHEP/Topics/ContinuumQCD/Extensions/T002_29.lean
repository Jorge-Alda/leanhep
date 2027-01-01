/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_13
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_16

/-!
# Response of a bounded observable at a finite regulator

For a bounded measurable real charge `Q` and bounded measurable complex observable
`O`, we normalize the integral of `O exp(iθQ)` against the gauge weight by the
tilted partition function at the same θ. If the partition function at zero is
nonzero, the first derivative at zero is `i` times the connected moment of `O,Q`.
The second derivative is minus the joint cumulant of `O,Q,Q`.

Under the same hypotheses, a charge odd under a weight-preserving signed lattice
pullback has vanishing first moment. The observable response then vanishes precisely when its mixed
first moment vanishes. An invariant observable satisfies this condition. The
parity assumptions are imposed almost everywhere where the gauge rate is nonzero.
-/

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_29

open Filter MeasureTheory Set Topology
open YM YM.Lattice YM.Massive YM.Wilson YM.QCD YM.QCD.Lat
open T002_13 T002_16

noncomputable section

variable {n : Side} {F : ℕ}

/-- A complex observable with a measurable value and a uniform bound on its norm. -/
def IsBoundedObservable (O : Grid n → ℂ) : Prop :=
  Measurable O ∧ ∃ B : ℝ, ∀ U, ‖O U‖ ≤ B

/-- The unnormalized tilted moment of an observable with `k` charge insertions. -/
noncomputable def phaseMoment (R : Regulator n F) (Q : Grid n → ℝ)
    (O : Grid n → ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ∫ U, (Complex.exp (Complex.I * (t : ℂ) * (Q U : ℂ)) * (Q U : ℂ) ^ k *
    (R.gaugeRate U : ℂ)) * O U ∂prior su n

/-- For bounded measurable charge and observable, differentiation with respect to the
real tilt adds one charge insertion and a factor of `i` at each moment order. -/
theorem hasDerivAt_phaseMoment (R : Regulator n F) (Q : Grid n → ℝ) (O : Grid n → ℂ)
    (hQ : T002_16.IsBoundedMeasurable Q) (hO : IsBoundedObservable O) (k : ℕ) (t : ℝ) :
    HasDerivAt (phaseMoment R Q O k) (Complex.I * phaseMoment R Q O (k + 1) t) t := by
  obtain ⟨hOmeas, B, hB⟩ := hO
  let f (j : ℕ) (s : ℝ) (U : Grid n) : ℂ :=
    Complex.exp (Complex.I * (s : ℂ) * (Q U : ℂ)) * (Q U : ℂ) ^ j *
      (R.gaugeRate U : ℂ) * O U
  have hint (j : ℕ) (s : ℝ) : Integrable (f j s) (prior su n) :=
    (T002_16.integrable_meas_phase_pow R Q hQ j s).mul_bdd
      hOmeas.aestronglyMeasurable (Eventually.of_forall hB)
  let bound (U : Grid n) := (|Q U| ^ (k + 1) * |R.gaugeRate U|) * B
  have hbound (U : Grid n) (s : ℝ) : ‖Complex.I * f (k + 1) s U‖ ≤ bound U := by
    have harg : Complex.I * (s : ℂ) * (Q U : ℂ) = ((s * Q U : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    simp only [f, bound, norm_mul, Complex.norm_I, one_mul, harg,
      Complex.norm_exp_ofReal_mul_I, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB U) (by positivity)
  have hdiff (U : Grid n) (s : ℝ) :
      HasDerivAt (fun x => f k x U) (Complex.I * f (k + 1) s U) s := by
    have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have hphase := ((hc.const_mul Complex.I).mul_const (Q U : ℂ)).cexp
    have hd := (hphase.mul_const ((Q U : ℂ) ^ k)).mul_const (R.gaugeRate U : ℂ)
    apply (hd.mul_const (O U)).congr_deriv
    dsimp only [f]
    rw [pow_succ]
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f k) (F' := fun s U => Complex.I * f (k + 1) s U)
    (μ := prior su n) (x₀ := t) (bound := bound) (s := univ)
    univ_mem (Eventually.of_forall fun s => (hint k s).aestronglyMeasurable)
    (hint k t) ((hint (k + 1) t).const_mul Complex.I).aestronglyMeasurable
    (Eventually.of_forall fun U s _ => hbound U s)
    ((T002_16.integrable_meas_abs_pow R Q hQ (k + 1)).mul_const B)
    (Eventually.of_forall fun U s _ => hdiff U s)).2
  change HasDerivAt (fun s => ∫ U, f k s U ∂prior su n)
    (Complex.I * ∫ U, f (k + 1) t U ∂prior su n) t
  simpa only [integral_const_mul] using hd

/-- Mixed charge moment normalized by the partition function at zero source. -/
noncomputable def rawMoment (R : Regulator n F) (Q : Grid n → ℝ)
    (O : Grid n → ℂ) (k : ℕ) : ℂ :=
  (∫ U, ((Q U : ℂ) ^ k * (R.gaugeRate U : ℂ)) * O U ∂prior su n) / R.Z

/-- For measurable charge and probe with the stated almost-everywhere parities on the
nonzero weight, `rawMoment R Q O 1 = 0` with Lean's totalized integral and division. -/
theorem rawMoment_one_eq_zero_of_odd_invariant (R : Regulator n F)
    (Q : Grid n → ℝ) (O : Grid n → ℂ) (hQ : Measurable Q) (hO : Measurable O)
    (s : Signed) (b : Site n)
    (hodd : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q (pull s b U) = -Q U)
    (hinv : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → O (pull s b U) = O U) :
    rawMoment R Q O 1 = 0 := by
  let f : Grid n → ℂ := fun U => (Q U : ℂ) * (R.gaugeRate U : ℂ) * O U
  have hf : Measurable f :=
    ((Complex.continuous_ofReal.measurable.comp hQ).mul
      (Complex.continuous_ofReal.comp R.continuous_gaugeRate).measurable).mul hO
  have hp : MeasurePreserving (pull s b (K := su.El)) (prior su n) (prior su n) :=
    prior_pull s b
  have hchange := integral_map (μ := prior su n) (φ := pull s b (K := su.El)) (f := f)
    hp.aemeasurable (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hp.map_eq] at hchange
  have hsign : (fun U : Grid n => f (pull s b U)) =ᵐ[prior su n] fun U => -f U := by
    filter_upwards [hodd, hinv] with U hq ho
    dsimp only [f]
    rw [gaugeRate_pull]
    by_cases hw : R.gaugeRate U = 0
    · simp [hw]
    · simp [hq hw, ho hw]
  have hneg : (∫ U, f U ∂prior su n) = -(∫ U, f U ∂prior su n) :=
    hchange.trans ((integral_congr_ae hsign).trans (integral_neg _))
  have hz : (∫ U, f U ∂prior su n) = 0 := by
    linear_combination hneg / 2
  simpa [rawMoment, f] using congrArg (fun x : ℂ => x / R.Z) hz

/-- Specialization of signed-lattice cancellation to the constant unit probe. -/
theorem rawMoment_unit_one_eq_zero_of_odd (R : Regulator n F)
    (Q : Grid n → ℝ) (hQ : Measurable Q) (s : Signed) (b : Site n)
    (hodd : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q (pull s b U) = -Q U) :
    rawMoment R Q (fun _ => 1) 1 = 0 :=
  rawMoment_one_eq_zero_of_odd_invariant R Q _ hQ measurable_const s b hodd
    (Filter.Eventually.of_forall fun _ _ => rfl)

/-- Expectation with the finite-regulator weight tilted by the same real parameter
in both numerator and denominator. -/
def tiltedExpectation (R : Regulator n F) (Q : Grid n → ℝ) (O : Grid n → ℂ) (t : ℝ) : ℂ :=
  phaseMoment R Q O 0 t / measTiltedZ R Q t

/-- The covariance of the observable and the charge at zero tilt. -/
def connectedOQ (R : Regulator n F) (Q : Grid n → ℝ) (O : Grid n → ℂ) : ℂ :=
  rawMoment R Q O 1 - rawMoment R Q O 0 * rawMoment R Q (fun _ => 1) 1

/-- The joint cumulant with one observable and two copies of the charge. -/
def connectedOQQ (R : Regulator n F) (Q : Grid n → ℝ) (O : Grid n → ℂ) : ℂ :=
  let m := rawMoment R Q O
  let q := rawMoment R Q (fun _ => 1)
  m 2 - m 0 * q 2 - 2 * m 1 * q 1 + 2 * m 0 * q 1 ^ 2

theorem phaseMoment_unit_zero (R : Regulator n F) (Q : Grid n → ℝ) (t : ℝ) :
    phaseMoment R Q (fun _ => 1) 0 t = measTiltedZ R Q t := by
  simp [phaseMoment, measTiltedZ]

theorem phaseMoment_at_zero_div (R : Regulator n F) (Q : Grid n → ℝ)
    (O : Grid n → ℂ) (k : ℕ) :
    phaseMoment R Q O k 0 / R.Z = rawMoment R Q O k := by
  simp [phaseMoment, rawMoment]

/-- Around zero the normalization is nonvanishing for a bounded measurable
charge and nonzero partition function. -/
theorem eventually_tiltedZ_ne_zero (R : Regulator n F) (Q : Grid n → ℝ)
    (hQ : IsBoundedMeasurable Q) (hZ : R.Z ≠ 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), measTiltedZ R Q t ≠ 0 :=
  (continuous_measTiltedZ R Q hQ).continuousAt.eventually_ne (by rwa [measTiltedZ_zero])

/-- If both moment families obey the phase derivative recurrence, their normalized
quotient has the following two derivatives at zero when its denominator there is nonzero. -/
theorem hasDerivAt_momentQuotient_zero (A B : ℕ → ℝ → ℂ)
    (hA : ∀ k t, HasDerivAt (A k) (Complex.I * A (k + 1) t) t)
    (hB : ∀ k t, HasDerivAt (B k) (Complex.I * B (k + 1) t) t)
    (hz : B 0 0 ≠ 0) :
    let a := fun k => A k 0 / B 0 0
    let b := fun k => B k 0 / B 0 0
    HasDerivAt (fun t => A 0 t / B 0 t) (Complex.I * (a 1 - a 0 * b 1)) 0 ∧
    HasDerivAt (deriv (fun t => A 0 t / B 0 t))
      (-(a 2 - a 0 * b 2 - 2 * a 1 * b 1 + 2 * a 0 * (b 1) ^ 2)) 0 := by
  dsimp only
  constructor
  · refine ((hA 0 0).fun_div (hB 0 0) hz).congr_deriv ?_
    field_simp [hz]
  · let num := fun t => Complex.I * A 1 t * B 0 t - A 0 t * (Complex.I * B 1 t)
    have hne := (hB 0 0).continuousAt.eventually_ne hz
    have heq : deriv (fun t => A 0 t / B 0 t) =ᶠ[𝓝 (0 : ℝ)] fun t => num t / B 0 t ^ 2 :=
      hne.mono fun t ht => ((hA 0 t).fun_div (hB 0 t) ht).deriv
    have hnum := (((hA 1 0).const_mul Complex.I).mul (hB 0 0)).sub
      ((hA 0 0).mul ((hB 1 0).const_mul Complex.I))
    have hd := hnum.fun_div ((hB 0 0).pow 2) (pow_ne_zero 2 hz)
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    refine hd.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.reduceAdd, Nat.reduceSub,
      Nat.cast_ofNat, pow_one]
    field_simp [hz]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- For bounded measurable charge and observable and nonzero partition function,
the first two responses at zero tilt are expressed by the two connected moments. -/
theorem response_derivatives_zero (R : Regulator n F) (Q : Grid n → ℝ) (O : Grid n → ℂ)
    (hQ : IsBoundedMeasurable Q) (hO : IsBoundedObservable O) (hZ : R.Z ≠ 0) :
    HasDerivAt (tiltedExpectation R Q O) (Complex.I * connectedOQ R Q O) 0 ∧
    HasDerivAt (deriv (tiltedExpectation R Q O)) (-connectedOQQ R Q O) 0 := by
  have h1 : IsBoundedObservable (fun _ : Grid n => (1 : ℂ)) :=
    ⟨measurable_const, 1, fun _ => by simp⟩
  have hz : phaseMoment R Q (fun _ => 1) 0 0 ≠ 0 := by
    rwa [phaseMoment_unit_zero, measTiltedZ_zero]
  have h := hasDerivAt_momentQuotient_zero (phaseMoment R Q O) (phaseMoment R Q (fun _ => 1))
    (hasDerivAt_phaseMoment R Q O hQ hO) (hasDerivAt_phaseMoment R Q _ hQ h1) hz
  unfold tiltedExpectation connectedOQ connectedOQQ
  simpa only [phaseMoment_unit_zero, measTiltedZ_zero, phaseMoment_at_zero_div] using h

/-- For a bounded measurable charge and observable and nonzero partition function,
oddness of the charge almost everywhere on the nonzero weight under a signed pullback
reduces vanishing of the first response to vanishing of the mixed first moment. -/
theorem first_response_zero_iff_of_odd (R : Regulator n F) (Q : Grid n → ℝ) (O : Grid n → ℂ)
    (hQ : IsBoundedMeasurable Q) (hO : IsBoundedObservable O) (hZ : R.Z ≠ 0)
    (s : Signed) (b : Site n)
    (hodd : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q (pull s b U) = -Q U) :
    deriv (tiltedExpectation R Q O) 0 = 0 ↔ rawMoment R Q O 1 = 0 := by
  rw [(response_derivatives_zero R Q O hQ hO hZ).1.deriv, connectedOQ,
    rawMoment_unit_one_eq_zero_of_odd R Q hQ.1 s b hodd]
  simp

/-- For bounded measurable charge and observable and nonzero partition function, the
first response vanishes if one signed pullback reverses the charge and preserves the
observable almost everywhere on the nonzero-weight configurations. -/
theorem first_response_zero_of_odd_invariant (R : Regulator n F) (Q : Grid n → ℝ)
    (O : Grid n → ℂ) (hQ : IsBoundedMeasurable Q) (hO : IsBoundedObservable O)
    (hZ : R.Z ≠ 0) (s : Signed) (b : Site n)
    (hodd : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → Q (pull s b U) = -Q U)
    (hinv : ∀ᵐ U ∂prior su n, R.gaugeRate U ≠ 0 → O (pull s b U) = O U) :
    deriv (tiltedExpectation R Q O) 0 = 0 :=
  (first_response_zero_iff_of_odd R Q O hQ hO hZ s b hodd).mpr
    (rawMoment_one_eq_zero_of_odd_invariant R Q O hQ.1 hO.1 s b hodd hinv)

/-- Pinned upstream declarations used in the response and symmetry arguments. -/
def t002_29_sources : LeanProvenance where
  localDecl := ``response_derivatives_zero
  sources := [
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Wilson.Symmetry, declaration := ``YM.Wilson.prior_pull },
    { moduleName := `YM.Lattice.Path, declaration := ``YM.Lattice.pull },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.continuous_gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z }
  ]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in t002_29_sources.sources do checkSource source

end

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_29
