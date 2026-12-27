/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_83
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-!
# Rephasing a Schrödinger operator on an interval

We consider the one-dimensional counterpart of Ai:2020ptm, `CPlimits.tex` L2241–2291.
The momentum acts as −i f′ + a W′ f and the kinetic term is its square. On an interval
of length L > 0, the boundary angle s multiplies the value and first derivative at
the left endpoint by exp(i s) to give their values at the right endpoint.

For a real C² profile satisfying W(x+L) = W(x)+1, multiplication by exp(−ibW) changes
the boundary angle to s−b. The product rule fixes the new coefficient of W′ to a+b.
At fixed θ, setting a = α−θ therefore gives α+b in the transformed operator.
For b = θ′ the sign agrees with the differential expression on L2282 and is opposite
to the parameter shift stated on L2291 for the forward map.

We realise the operator on interval L² with a real continuous potential. Its domain
is obtained by transporting the twisted Sobolev domain. The full graph comparison
gives equality of the resolvent sets, and a separate calculation identifies the
differential expression on C² representatives satisfying the endpoint conditions.
The observable comparison covers continuous position multipliers and a bare momentum
example. The field-space Hamiltonian requires a separate domain construction.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_174

/-- The phase multiplying a wavefunction under a shift of the sector parameter. -/
def wave (b : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (b : ℂ) * (W x : ℂ))

def rephase (b : ℝ) (W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  wave b W x * f x

def momentum (a : ℝ) (W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * deriv f x + (a : ℂ) * (Complex.ofReal (deriv W x)) * f x

/-- Finite-coordinate Hamiltonian with kinetic coefficient one. -/
def hamiltonian (a : ℝ) (W : ℝ → ℝ) (V f : ℝ → ℂ) (x : ℝ) : ℂ :=
  momentum a W (momentum a W f) x + V x * f x

theorem norm_wave (b : ℝ) (W : ℝ → ℝ) (x : ℝ) : ‖wave b W x‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem norm_rephase (b : ℝ) (W : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ) :
    ‖rephase b W f x‖ = ‖f x‖ := by
  simp [rephase, norm_wave]

theorem wave_add (b c : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    wave (b + c) W x = wave b W x * wave c W x := by
  simp only [wave, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

theorem rephase_add (b c : ℝ) (W : ℝ → ℝ) (f : ℝ → ℂ) :
    rephase (b + c) W f = rephase b W (rephase c W f) := by
  funext x
  simp [rephase, wave_add, mul_assoc]

theorem rephase_inverse (b : ℝ) (W : ℝ → ℝ) (f : ℝ → ℂ) :
    rephase (-b) W (rephase b W f) = f := by
  rw [← rephase_add]
  funext x
  simp [rephase, wave]

theorem rephase_contDiff {n : WithTop ℕ∞} (b : ℝ) {W : ℝ → ℝ} {f : ℝ → ℂ}
    (hW : ContDiff ℝ n W) (hf : ContDiff ℝ n f) : ContDiff ℝ n (rephase b W f) := by
  have hc : ContDiff ℝ n (fun x => (W x : ℂ)) := Complex.ofRealCLM.contDiff.comp hW
  exact ((contDiff_const.mul hc).cexp).mul hf

theorem wave_hasDerivAt (b : ℝ) {W : ℝ → ℝ} {x : ℝ} (hW : DifferentiableAt ℝ W x) :
    HasDerivAt (wave b W) (wave b W x * (-Complex.I * (b : ℂ) * (Complex.ofReal (deriv W x)))) x :=
  (hW.hasDerivAt.ofReal_comp.const_mul (-Complex.I * (b : ℂ))).cexp

theorem momentum_intertwines (a b : ℝ) {W : ℝ → ℝ} {f : ℝ → ℂ}
    (hW : Differentiable ℝ W) (hf : Differentiable ℝ f) :
    momentum (a + b) W (rephase b W f) = rephase b W (momentum a W f) := by
  funext x
  have hd := ((wave_hasDerivAt b (hW x)).mul (hf x).hasDerivAt).deriv
  change deriv (rephase b W f) x = _ at hd
  simp only [momentum, hd, rephase, Complex.ofReal_add]
  linear_combination (wave b W x * (b : ℂ) * (Complex.ofReal (deriv W x)) * f x) * Complex.I_sq

theorem momentum_contDiff (a : ℝ) {W : ℝ → ℝ} {f : ℝ → ℂ}
    (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (momentum a W f) := by
  have hW' : ContDiff ℝ 1 (deriv W) := hW.deriv'
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hc : ContDiff ℝ 1 (fun x => (Complex.ofReal (deriv W x))) := Complex.ofRealCLM.contDiff.comp hW'
  exact (contDiff_const.mul hf').add ((contDiff_const.mul hc).mul (hf.of_le (by norm_num)))

theorem hamiltonian_intertwines (a b : ℝ) {W : ℝ → ℝ} (V : ℝ → ℂ) {f : ℝ → ℂ}
    (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 2 f) :
    hamiltonian (a + b) W V (rephase b W f) = rephase b W (hamiltonian a W V f) := by
  have dW := hW.differentiable (by norm_num)
  have df := hf.differentiable (by norm_num)
  have dp := (momentum_contDiff a hW hf).differentiable (by norm_num)
  funext x
  simp only [hamiltonian, momentum_intertwines a b dW df, momentum_intertwines a b dW dp, rephase]
  ring

theorem multiplication_intertwines (b : ℝ) (W : ℝ → ℝ) (V f : ℝ → ℂ) :
    (fun x => V x * rephase b W f x) = rephase b W (fun x => V x * f x) := by
  funext x
  dsimp [rephase]
  ring

/-- The bare momentum changes under rephasing even on a constant test function. -/
theorem bare_momentum_counterexample :
    momentum 0 id (rephase 1 id (fun _ => 1)) 0 ≠
      rephase 1 id (momentum 0 id (fun _ => 1)) 0 := by
  have h := congrFun (momentum_intertwines (-1) 1 differentiable_id
    (differentiable_const (c := (1 : ℂ)))) 0
  norm_num only [neg_add_cancel] at h
  rw [h]
  norm_num [rephase, wave, momentum]

end LeanHEP.Topics.StrongCP.Extensions.T001_174

namespace LeanHEP.Topics.StrongCP.Extensions.T001_174

open LeanHEP.Topics.StrongCP.BlochBoundary

/-- Smooth representatives with the same boundary phase for the value and derivative. -/
def smoothDomain (L s : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧ f L = phase s * f 0 ∧ deriv f L = phase s * deriv f 0

/-- A unit increment over the interval gives equal endpoint values of Lean’s derivative.
For a profile differentiable at the endpoints these are the two classical slopes. -/
theorem derivative_endpoints {L : ℝ} {W : ℝ → ℝ} (hw : ∀ x, W (x + L) = W x + 1) :
    deriv W L = deriv W 0 := by
  have he : (fun x => W (x + L)) = fun x => W x + 1 := funext hw
  have h := congrArg (fun g : ℝ → ℝ => deriv g 0) he
  simpa only [deriv_comp_add_const, zero_add, deriv_add_const] using h

/-- The multiplier changes the endpoint character by the negative of its parameter. -/
theorem wave_endpoint_shift {L : ℝ} (b s : ℝ) {W : ℝ → ℝ}
    (hw : W L = W 0 + 1) : wave b W L * phase s = phase (s-b) * wave b W 0 := by
  simp only [wave, phase, hw, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    ← Complex.exp_add]
  congr 1
  ring

theorem smoothDomain_rephase {L s : ℝ} (b : ℝ) {W : ℝ → ℝ} {f : ℝ → ℂ}
    (hW : ContDiff ℝ 2 W) (hw : ∀ x, W (x + L) = W x + 1) (hf : smoothDomain L s f) :
    smoothDomain L (s-b) (rephase b W f) := by
  obtain ⟨cf, hv, hd⟩ := hf
  have hs := wave_endpoint_shift b s (show W L = W 0 + 1 by simpa using hw 0)
  have he := derivative_endpoints hw
  have dW := hW.differentiable (by norm_num)
  have df := cf.differentiable (by norm_num)
  have dr (x : ℝ) : deriv (rephase b W f) x =
      wave b W x * (-Complex.I * (b : ℂ) * (Complex.ofReal (deriv W x))) * f x +
      wave b W x * deriv f x := by
    exact ((wave_hasDerivAt b (dW x)).mul (df x).hasDerivAt).deriv
  refine ⟨rephase_contDiff b hW cf, ?_, ?_⟩
  · simp only [rephase, hv, ← mul_assoc, hs]
  · rw [dr, dr, hd, hv, he]
    linear_combination ((-Complex.I * (b : ℂ) * (Complex.ofReal (deriv W 0))) * f 0 + deriv f 0) * hs

/-- The inverse phase transports the full smooth endpoint domain back. -/
theorem smoothDomain_rephase_iff {L s : ℝ} (b : ℝ) {W : ℝ → ℝ} {f : ℝ → ℂ}
    (hW : ContDiff ℝ 2 W) (hw : ∀ x, W (x + L) = W x + 1) :
    smoothDomain L (s-b) (rephase b W f) ↔ smoothDomain L s f := by
  constructor
  · intro h
    simpa only [rephase_inverse, sub_neg_eq_add, sub_add_cancel] using
      smoothDomain_rephase (-b) hW hw h
  · exact smoothDomain_rephase b hW hw

/-- Rephasing a state with character b by the same angle makes both traces periodic. -/
theorem rephase_to_periodic {L b : ℝ} {W : ℝ → ℝ} {f : ℝ → ℂ}
    (hW : ContDiff ℝ 2 W) (hw : ∀ x, W (x + L) = W x + 1) :
    smoothDomain L 0 (rephase b W f) ↔ smoothDomain L b f := by
  simpa only [sub_self] using (smoothDomain_rephase_iff (s := b) b (f := f) hW hw)

end LeanHEP.Topics.StrongCP.Extensions.T001_174

namespace LeanHEP.Topics.StrongCP.Extensions.T001_174

/-- At a point where the profile has nonzero slope and the state is nonzero,
the intertwining identity for momentum determines the transformed coefficient. -/
theorem momentum_shift_unique (a b c : ℝ) {W : ℝ → ℝ} {f : ℝ → ℂ}
    (hW : Differentiable ℝ W) (hf : Differentiable ℝ f) (x : ℝ)
    (hd : deriv W x ≠ 0) (hv : f x ≠ 0) :
    momentum c W (rephase b W f) x = rephase b W (momentum a W f) x ↔ c = a+b := by
  rw [← momentum_intertwines a b hW hf]
  have hw : rephase b W f x ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hv
  have hd' : Complex.ofReal (deriv W x) ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  simp only [momentum, add_right_inj, mul_left_inj' hw, mul_left_inj' hd',
    Complex.ofReal_inj]

/-- With coefficient α − θ, carrying the state forward by the negative phase
shifts α by +b at fixed θ. This identity concerns the one-dimensional operator. -/
theorem rephase_source_coefficient (α θ b : ℝ) {W : ℝ → ℝ} {f : ℝ → ℂ}
    (V : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (hf : ContDiff ℝ 2 f) :
    hamiltonian ((α+b)-θ) W V (rephase b W f) =
      rephase b W (hamiltonian (α-θ) W V f) := by
  rw [show (α+b)-θ = (α-θ)+b by ring]
  exact hamiltonian_intertwines _ _ V hW hf

end LeanHEP.Topics.StrongCP.Extensions.T001_174

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace LeanHEP.Topics.StrongCP.BlochBoundary.RephasedHilbert
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions

variable {L : ℝ}

/-- Multiplication by a continuous function is bounded on the finite interval. -/
theorem multiplierBound (L : ℝ) (m : C(ℝ, ℂ)) :
    ∃ B : ℝ, ∀ x ∈ Icc 0 L, ‖m x‖ ≤ B :=
  isCompact_Icc.exists_bound_of_continuousOn m.continuous.continuousOn

theorem multMem (m : C(ℝ, ℂ)) (f : IntervalL2 L) :
    MemLp (fun x => m x * f x) 2 (volume.restrict (Ioc 0 L)) := by
  obtain ⟨B,hB⟩ := multiplierBound L m
  apply (Lp.memLp f).of_le_mul (m.continuous.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable f)) (c := B)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := L))] with x hx
  simpa only [Pi.mul_apply, norm_mul] using mul_le_mul_of_nonneg_right (hB x (Ioc_subset_Icc_self hx)) (norm_nonneg (f x))

def multLin (L : ℝ) (m : C(ℝ, ℂ)) : IntervalL2 L →ₗ[ℂ] IntervalL2 L where
  toFun f := (multMem m f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(multMem m (f+g)).coeFn_toLp, Lp.coeFn_add f g, (multMem m f).coeFn_toLp,
      (multMem m g).coeFn_toLp, Lp.coeFn_add ((multMem m f).toLp _) ((multMem m g).toLp _)]
      with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁, h₅, h₂, Pi.add_apply, h₃, h₄, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(multMem m (c • f)).coeFn_toLp, Lp.coeFn_smul c f, (multMem m f).coeFn_toLp,
      Lp.coeFn_smul c ((multMem m f).toLp _)] with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply, h₁, h₄, h₂, Pi.smul_apply, h₃, smul_eq_mul]
    ring

def intervalMult (L : ℝ) (m : C(ℝ, ℂ)) : IntervalL2 L →L[ℂ] IntervalL2 L :=
  (multLin L m).mkContinuous (multiplierBound L m).choose fun f => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(multMem m f).coeFn_toLp, ae_restrict_mem (μ := volume)
      (measurableSet_Ioc (a := 0) (b := L))] with x hf hx
    change ‖((multMem m f).toLp _) x‖ ≤ _
    rw [hf, norm_mul]
    exact mul_le_mul_of_nonneg_right ((multiplierBound L m).choose_spec x (Ioc_subset_Icc_self hx)) (norm_nonneg _)

def phaseFactor (W : C(ℝ, ℝ)) (b : ℝ) : C(ℝ, ℂ) :=
  ⟨fun x => phase (-b * W x), by unfold phase; fun_prop⟩

abbrev phaseMap (L : ℝ) (W : C(ℝ, ℝ)) (b : ℝ) := intervalMult L (phaseFactor W b)

lemma phaseMap_ae (L : ℝ) (W : C(ℝ, ℝ)) (b : ℝ) (f : IntervalL2 L) :
    phaseMap L W b f =ᵐ[volume.restrict (Ioc 0 L)] fun x => phase (-b * W x) * f x :=
  (multMem (phaseFactor W b) f).coeFn_toLp

lemma phaseMap_add (L : ℝ) (W : C(ℝ, ℝ)) (a b : ℝ) (f : IntervalL2 L) :
    phaseMap L W b (phaseMap L W a f) = phaseMap L W (a+b) f := by
  apply Lp.ext
  filter_upwards [phaseMap_ae L W b (phaseMap L W a f), phaseMap_ae L W a f,
    phaseMap_ae L W (a+b) f] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← mul_assoc, phase, phase, phase, ← Complex.exp_add]
  push_cast
  ring_nf

lemma phaseMap_zero (L : ℝ) (W : C(ℝ, ℝ)) (f : IntervalL2 L) :
    phaseMap L W 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseMap_ae L W 0 f] with x hx
  simp [hx, phase]

/-- The unitary multiplication operator on interval L². -/
def phaseUnitary (L : ℝ) (W : C(ℝ, ℝ)) (b : ℝ) : IntervalL2 L ≃ₗᵢ[ℂ] IntervalL2 L where
  toFun := phaseMap L W b
  invFun := phaseMap L W (-b)
  map_add' := (phaseMap L W b).map_add
  map_smul' := (phaseMap L W b).map_smul
  left_inv f := by rw [phaseMap_add, add_neg_cancel, phaseMap_zero]
  right_inv f := by rw [phaseMap_add, neg_add_cancel, phaseMap_zero]
  norm_map' f := by
    apply Lp.norm_eq_norm_of_ae_eq
    filter_upwards [phaseMap_ae L W b f] with x hx
    change ‖(phaseMap L W b f) x‖ = ‖f x‖
    rw [hx, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem phaseUnitary_ae (L : ℝ) (W : C(ℝ, ℝ)) (b : ℝ) (f : IntervalL2 L) :
    phaseUnitary L W b f =ᵐ[volume.restrict (Ioc 0 L)] fun x => phase (-b * W x) * f x :=
  phaseMap_ae L W b f

theorem phaseUnitary_add (L : ℝ) (W : C(ℝ, ℝ)) (a b : ℝ) (f : IntervalL2 L) :
    phaseUnitary L W b (phaseUnitary L W a f) = phaseUnitary L W (a+b) f :=
  phaseMap_add L W a b f

theorem phaseUnitary_symm (L : ℝ) (W : C(ℝ, ℝ)) (a : ℝ) (f : IntervalL2 L) :
    (phaseUnitary L W a).symm f = phaseUnitary L W (-a) f := rfl

/-- A real continuous potential acts by a bounded operator on interval L². -/
def potential (L : ℝ) (V : C(ℝ, ℝ)) : IntervalL2 L →L[ℂ] IntervalL2 L :=
  intervalMult L ⟨fun x => (V x : ℂ), by fun_prop⟩

theorem potential_ae (L : ℝ) (V : C(ℝ, ℝ)) (f : IntervalL2 L) :
    potential L V f =ᵐ[volume.restrict (Ioc 0 L)] fun x => (V x : ℂ) * f x :=
  (multMem ⟨fun x => (V x : ℂ), by fun_prop⟩ f).coeFn_toLp

theorem potential_symmetric (L : ℝ) (V : C(ℝ, ℝ)) (f g : IntervalL2 L) :
    ⟪potential L V f, g⟫_ℂ = ⟪f, potential L V g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [potential_ae L V f, potential_ae L V g] with x hf hg
  rw [RCLike.inner_apply, RCLike.inner_apply, hf, hg, map_mul, Complex.conj_ofReal]
  ring

theorem phaseUnitary_potential (L : ℝ) (W V : C(ℝ, ℝ)) (a : ℝ) (f : IntervalL2 L) :
    phaseUnitary L W a (potential L V f) = potential L V (phaseUnitary L W a f) := by
  apply Lp.ext
  filter_upwards [phaseUnitary_ae L W a (potential L V f), potential_ae L V (phaseUnitary L W a f),
    phaseUnitary_ae L W a f, potential_ae L V f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  ring


/-- Coordinates from the twisted kinetic graph to the graph with potential and phase. -/
def graphCoordinates (L : ℝ) (W V : C(ℝ, ℝ)) (a : ℝ) : Pair L ≃ Pair L where
  toFun p := (phaseUnitary L W a p.1, phaseUnitary L W a (p.2 + potential L V p.1))
  invFun p := ((phaseUnitary L W a).symm p.1,
    (phaseUnitary L W a).symm p.2 - potential L V ((phaseUnitary L W a).symm p.1))
  left_inv p := by simp
  right_inv p := by simp

/-- The interval operator graph with parameters a and s. In the kinetic coordinates the
twist is s+a and the potential is subtracted from the output. The smooth endpoint
interpretation of s below assumes that W increases by one over the interval. -/
def magneticGraph (L : ℝ) (W V : C(ℝ, ℝ)) (a s : ℝ) (p : Pair L) : Prop :=
  weak (twist (s+a)) ((graphCoordinates L W V a).symm p)

theorem magneticGraph_phase_iff (L : ℝ) (W V : C(ℝ, ℝ)) (a s : ℝ) (f g : IntervalL2 L) :
    magneticGraph L W V a s (phaseUnitary L W a f, phaseUnitary L W a g) ↔
      weak (twist (s+a)) (f, g - potential L V f) := by
  simp [magneticGraph, graphCoordinates]

lemma coordinates_bracket (L : ℝ) (W V : C(ℝ, ℝ)) (a : ℝ) (q p : Pair L) :
    bracket (graphCoordinates L W V a q) (graphCoordinates L W V a p) = bracket q p := by
  simp only [bracket, graphCoordinates, Equiv.coe_fn_mk, LinearIsometryEquiv.inner_map_map,
    inner_add_left, inner_add_right, potential_symmetric]
  abel

/-- For positive interval length the graph equals its Hilbert adjoint on all L² pairs. -/
theorem magneticGraph_self_adjoint (hL : 0 < L) (W V : C(ℝ, ℝ)) (a s : ℝ) (p : Pair L) :
    (∀ q : Pair L, magneticGraph L W V a s q → bracket q p = 0) ↔ magneticGraph L W V a s p := by
  let e := graphCoordinates L W V a
  obtain ⟨p, rfl⟩ := e.surjective p
  simp only [magneticGraph, show graphCoordinates L W V a = e from rfl, Equiv.symm_apply_apply]
  rw [← weak_self_adjoint hL (twist (s+a)) p]
  constructor
  · intro h q hq
    simpa only [e, coordinates_bracket] using h (e q) (by simpa only [Equiv.symm_apply_apply] using hq)
  · intro h q
    obtain ⟨u, rfl⟩ := e.surjective q
    simpa only [Equiv.symm_apply_apply, e, coordinates_bracket] using h u

theorem magneticGraph_single_valued (hL : 0 < L) (W V : C(ℝ, ℝ)) (a s : ℝ) (x y z : IntervalL2 L)
    (hy : magneticGraph L W V a s (x,y)) (hz : magneticGraph L W V a s (x,z)) : y = z := by
  apply (phaseUnitary L W a).symm.injective
  exact sub_left_inj.mp (weak_single_valued hL (twist (s+a)) _ _ _ hy hz)

/-- At positive interval length a vector belongs to the domain precisely when its inverse
rephasing satisfies the twisted Sobolev coefficient condition. -/
theorem magneticGraph_domain (hL : 0 < L) (W V : C(ℝ, ℝ)) (a s : ℝ) (x : IntervalL2 L) :
    (∃ y, magneticGraph L W V a s (x,y)) ↔
      SobolevAndFloquet.InH2Bloch hL (s+a) ((phaseUnitary L W a).symm x) := by
  rw [SobolevAndFloquet.inH2Bloch_iff_exists_weak]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,hy⟩
  · rintro ⟨g,hg⟩
    let f := (phaseUnitary L W a).symm x
    refine ⟨phaseUnitary L W a (g + potential L V f), ?_⟩
    change weak (twist (s+a)) (f, (phaseUnitary L W a).symm _ - potential L V f)
    simpa only [LinearIsometryEquiv.symm_apply_apply, add_sub_cancel_right] using hg

/-- Simultaneous shift of the coupling and the boundary angle on the full graph. -/
theorem magneticGraph_shift (L : ℝ) (W V : C(ℝ, ℝ)) (a s b : ℝ) (x y : IntervalL2 L) :
    magneticGraph L W V (a+b) (s-b) (phaseUnitary L W b x, phaseUnitary L W b y) ↔
      magneticGraph L W V a s (x,y) := by
  obtain ⟨f,rfl⟩ := (phaseUnitary L W a).surjective x
  obtain ⟨g,rfl⟩ := (phaseUnitary L W a).surjective y
  rw [phaseUnitary_add, phaseUnitary_add, magneticGraph_phase_iff, magneticGraph_phase_iff,
    show s-b+(a+b)=s+a by ring]

/-- At each resolvent point the shifted graph is exactly the inverse graph of an
everywhere-defined bounded linear operator, with arbitrary right-hand side. -/
def graphResolvent (G : Pair L → Prop) : Set ℂ :=
  {z | ∃ R : IntervalL2 L →L[ℂ] IntervalL2 L, ∀ x y, G (x,y) ↔ R (y - z • x) = x}

def graphSpectrum (G : Pair L → Prop) : Set ℂ := (graphResolvent G)ᶜ

theorem resolvent_forward {G H : Pair L → Prop} (U : IntervalL2 L ≃ₗᵢ[ℂ] IntervalL2 L)
    (equivGraph : ∀ x y, H (U x,U y) ↔ G (x,y)) : graphResolvent G ⊆ graphResolvent H := by
  rintro z ⟨R,hR⟩
  refine ⟨U.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (R.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap), ?_⟩
  intro x y
  obtain ⟨x,rfl⟩ := U.surjective x
  obtain ⟨y,rfl⟩ := U.surjective y
  rw [equivGraph, hR]
  change R (y-z • x) = x ↔ U (R (U.symm (U y - z • U x))) = U x
  rw [U.injective.eq_iff, ← U.map_smul, ← U.map_sub, LinearIsometryEquiv.symm_apply_apply]

theorem magneticGraph_resolvent (L : ℝ) (W V : C(ℝ, ℝ)) (a s b : ℝ) :
    graphResolvent (magneticGraph L W V (a+b) (s-b)) = graphResolvent (magneticGraph L W V a s) := by
  let U := phaseUnitary L W b
  apply Set.Subset.antisymm
  · apply resolvent_forward U.symm
    intro x y
    simpa only [U, LinearIsometryEquiv.apply_symm_apply] using
      (magneticGraph_shift L W V a s b (U.symm x) (U.symm y)).symm
  · exact resolvent_forward U (magneticGraph_shift L W V a s b)

theorem magneticGraph_spectrum (L : ℝ) (W V : C(ℝ, ℝ)) (a s b : ℝ) :
    graphSpectrum (magneticGraph L W V (a+b) (s-b)) = graphSpectrum (magneticGraph L W V a s) := by
  rw [graphSpectrum, magneticGraph_resolvent, graphSpectrum]


/-- In particular, rephasing maps the whole operator domain onto the shifted domain. -/
theorem magneticGraph_domain_shift (L : ℝ) (W V : C(ℝ, ℝ)) (a s b : ℝ) (x : IntervalL2 L) :
    (∃ y, magneticGraph L W V (a+b) (s-b) (phaseUnitary L W b x,y)) ↔
      ∃ y, magneticGraph L W V a s (x,y) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨g,rfl⟩ := (phaseUnitary L W b).surjective y
    exact ⟨g,(magneticGraph_shift L W V a s b x g).mp hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,(magneticGraph_shift L W V a s b x y).mpr hy⟩

end LeanHEP.Topics.StrongCP.BlochBoundary.RephasedHilbert

namespace LeanHEP.Topics.StrongCP.Extensions.T001_174
open MeasureTheory Set BlochBoundary BlochBoundary.Extensions BlochBoundary.RephasedHilbert

/-- The state and its two classical derivatives on the interval. -/
def smoothState (L : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) : BlochBoundary.State L :=
  let hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  let hdd : ContDiff ℝ 0 (deriv (deriv f)) := hd.deriv'
  { u := f
    d := deriv f
    dd := deriv (deriv f)
    cu := hf.continuous.continuousOn
    cd := hd.continuous.continuousOn
    cdd := hdd.continuous.continuousOn
    hd := fun x _ => (hf.differentiable (by norm_num) x).hasDerivAt
    hdd := fun x _ => (hd.differentiable (by norm_num) x).hasDerivAt }

theorem hamiltonian_zero_apply (W : ℝ → ℝ) (V : ℝ → ℂ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    hamiltonian 0 W V f x = -deriv (deriv f) x + V x * f x := by
  have hd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hm : momentum 0 W f = fun y => -Complex.I * deriv f y := by
    funext y
    simp [momentum]
  have hd₂ : deriv (momentum 0 W f) x = -Complex.I * deriv (deriv f) x := by
    rw [hm, deriv_const_mul (-Complex.I) (hd.differentiable (by norm_num) x)]
  simp only [hamiltonian, momentum, Complex.ofReal_zero, zero_mul, add_zero, hd₂]
  linear_combination deriv (deriv f) x * Complex.I_sq

theorem wave_eq_phase (b : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    wave b W x = phase (-b * W x) := by
  unfold wave phase
  congr 1
  push_cast
  ring

/-- The transported smooth state and its differential image give L² representatives.
The pair belongs to the magnetic graph exactly when both original traces have twist `s+a`. -/
theorem smooth_graph_representatives {L : ℝ} (hL : 0 < L) (W V : C(ℝ, ℝ))
    (a s : ℝ) {f : ℝ → ℂ} (hW : ContDiff ℝ 2 (W : ℝ → ℝ)) (hf : ContDiff ℝ 2 f) :
    ∃ p : Pair L,
      p.1 =ᵐ[volume.restrict (Ioc 0 L)] rephase a W f ∧
      p.2 =ᵐ[volume.restrict (Ioc 0 L)]
        hamiltonian a W (fun x => (V x : ℂ)) (rephase a W f) ∧
      (magneticGraph L W V a s p ↔
        f L = phase (s+a) * f 0 ∧ deriv f L = phase (s+a) * deriv f 0) := by
  let u := smoothState L hf
  let g := imageH u + potential L V (value u)
  refine ⟨(phaseUnitary L W a (value u), phaseUnitary L W a g), ?_, ?_, ?_⟩
  · filter_upwards [phaseUnitary_ae L W a (value u), value_ae u] with x hx hval
    rw [hx, hval, rephase, wave_eq_phase]
    rfl
  · have hcov := hamiltonian_intertwines 0 a (fun x => (V x : ℂ)) hW hf
    rw [zero_add] at hcov
    rw [hcov]
    filter_upwards [phaseUnitary_ae L W a g, Lp.coeFn_add (imageH u) (potential L V (value u)),
      imageH_ae u, potential_ae L V (value u), value_ae u] with x hx hsum hkin hpot hval
    change g x = imageH u x + potential L V (value u) x at hsum
    rw [hx, hsum, hkin, hpot, hval, rephase, wave_eq_phase, hamiltonian_zero_apply W _ hf]
    rfl
  · rw [magneticGraph_phase_iff, show g - potential L V (value u) = imageH u from add_sub_cancel_right _ _]
    exact (smooth_weak_iff hL (twist (s+a)) u).trans (twist_iff (s+a) u)

/-- On the smooth magnetic endpoint domain, a candidate L² output belongs to the
operator graph exactly when it agrees almost everywhere with the differential expression. -/
theorem magneticGraph_smoothDomain_iff {L : ℝ} (hL : 0 < L) (W V : C(ℝ, ℝ))
    (a s : ℝ) (hW : ContDiff ℝ 2 (W : ℝ → ℝ)) (hw : ∀ x, W (x+L) = W x + 1)
    {f : ℝ → ℂ} (hf : smoothDomain L s f) (p : Pair L)
    (hp : p.1 =ᵐ[volume.restrict (Ioc 0 L)] f) :
    magneticGraph L W V a s p ↔
      p.2 =ᵐ[volume.restrict (Ioc 0 L)] hamiltonian a W (fun x => (V x : ℂ)) f := by
  let f₀ := rephase (-a) W f
  have h₀ : smoothDomain L (s+a) f₀ := by
    simpa only [f₀, sub_neg_eq_add] using smoothDomain_rephase (-a) hW hw hf
  have back : rephase a W f₀ = f := by
    simpa only [f₀, neg_neg] using rephase_inverse (-a) W f
  obtain ⟨q, hq₁, hq₂, hqgraph⟩ := smooth_graph_representatives hL W V a s hW h₀.1
  rw [back] at hq₁ hq₂
  have hq := hqgraph.mpr h₀.2
  have hx : p.1 = q.1 := Lp.ext (hp.trans hq₁.symm)
  constructor
  · intro h
    have he := magneticGraph_single_valued hL W V a s p.1 p.2 q.2 h (by rwa [hx])
    rw [he]
    exact hq₂
  · intro hy
    have he : p = q := Prod.ext hx (Lp.ext (hy.trans hq₂.symm))
    rwa [he]

end LeanHEP.Topics.StrongCP.Extensions.T001_174

namespace LeanHEP.Topics.StrongCP.BlochBoundary.RephasedHilbert

open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions
open scoped InnerProductSpace

/-- A real continuous position observable has the same expectation in the
original and rephased interval states. -/
theorem position_expectation (L : ℝ) (W V : C(ℝ, ℝ)) (b : ℝ) (f : IntervalL2 L) :
    ⟪phaseUnitary L W b f, potential L V (phaseUnitary L W b f)⟫_ℂ =
    ⟪f, potential L V f⟫_ℂ := by
  rw [← phaseUnitary_potential, LinearIsometryEquiv.inner_map_map]

/-- The graphs with parameters (0,b) and (b,0) have equal spectra. For a real C²
unit-increment profile at positive interval length, angle zero imposes periodic
endpoint conditions on smooth representatives. -/
theorem twisted_to_periodic_spectrum (L : ℝ) (W V : C(ℝ, ℝ)) (b : ℝ) :
    graphSpectrum (magneticGraph L W V b 0) = graphSpectrum (magneticGraph L W V 0 b) := by
  simpa only [zero_add, sub_self] using magneticGraph_spectrum L W V 0 b b

end LeanHEP.Topics.StrongCP.BlochBoundary.RephasedHilbert

namespace LeanHEP.Topics.StrongCP.Extensions.T001_174

def coefficientSource : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-33"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_174.rephase_source_coefficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2241
    lineEnd := 2262
    latexLabel := some "eq:Hthetaalpha"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-12"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def boundarySource : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-34"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_174.rephase_to_periodic"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2267
    lineEnd := 2283
    latexLabel := some "theta:eigenvalue"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-12"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def spectrumSource : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-07"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.RephasedHilbert.twisted_to_periodic_spectrum"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2284
    lineEnd := 2291
  }
  assumptions := ["Ai:2020ptm#ASSUMP-12"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_174
