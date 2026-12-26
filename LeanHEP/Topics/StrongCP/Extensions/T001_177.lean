/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_83
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Bounded observables in the one-band lattice Bloch representation

In the representation of T001-83 the shift by one lattice site acts on angular wave
functions by multiplication by the first Fourier character. Commutation with this shift
determines a bounded observable on the translates of the state at site zero. Their
Fourier transforms span a dense subspace. Hölder's inequality allows the multiplier
identity on this span to be extended to every square-integrable packet as an equality
in L¹. Testing on indicators then bounds the symbol almost everywhere.

If each allowed observable commutes with the shift, its matrix elements between
disjoint angular bands vanish. Angular rotation gives a strongly continuous unitary
evolution. At time π it takes a packet into a disjoint band. This half-turn gives a
bounded self-adjoint observable with a nonzero matrix element between the bands.

This is a lattice model of the distinction discussed in `Ai:2020ptm#CLAIM-06`,
`CPlimits.tex:L2096-L2116`. Commutation of physical observables with large gauge
transformations in the gauge theory is a separate physical assumption.

Signed by `@arossia94` | model `gpt-6.2-astra` | effort `ultra`.
-/

namespace LeanHEP.Topics.StrongCP.AngleObservables

open MeasureTheory Set Real Filter Topology
open scoped InnerProductSpace lp ComplexConjugate
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions
open LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet

noncomputable section

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

abbrev Lattice := ℓ²(ℤ, ℂ)

/-- Commutation with the translation by one lattice site. -/
def CommutesWithPeriod (A : Lattice →L[ℂ] Lattice) : Prop :=
  ∀ x, A (shiftL2 1 x) = shiftL2 1 (A x)

/-- A bounded observable expressed in the angular representation. -/
def inAngle (A : Lattice →L[ℂ] Lattice) : Angular →L[ℂ] Angular :=
  floquet.toLinearIsometry.toContinuousLinearMap.comp
    (A.comp floquet.symm.toLinearIsometry.toContinuousLinearMap)

lemma shift_add (k l : ℤ) (x : Lattice) :
    shiftL2 k (shiftL2 l x) = shiftL2 (k + l) x := by
  apply lp.ext
  funext n
  simp only [shiftL2_apply]
  rw [show n - k - l = n - (k + l) by omega]

lemma shift_zero (x : Lattice) : shiftL2 0 x = x := by
  apply lp.ext
  funext n
  simp [shiftL2_apply]

lemma commutes_all_shifts {A : Lattice →L[ℂ] Lattice} (h : CommutesWithPeriod A)
    (k : ℤ) (x : Lattice) : A (shiftL2 k x) = shiftL2 k (A x) := by
  induction k using Int.inductionOn' _ 0 with
  | zero => simp [shift_zero]
  | succ k _ ih =>
    rw [add_comm k 1, ← shift_add, h, ih, shift_add]
  | pred k _ ih =>
    apply (shiftL2 1).injective
    rw [← h, shift_add, shift_add, show 1 + (k - 1) = k by omega, ih]

/-- The angular multiplier is determined by the image of the lattice state at site zero. -/
def symbol (A : Lattice →L[ℂ] Lattice) : Angular :=
  floquet (A (lp.single 2 (0 : ℤ) 1))

lemma on_character {A : Lattice →L[ℂ] Lattice} (h : CommutesWithPeriod A)
    (n : ℤ) : inAngle A (fourierBasis (T := 2 * π) n) =ᵐ[AddCircle.haarAddCircle]
      fun θ => symbol A θ * (fourierBasis (T := 2 * π) n) θ := by
  have hn : floquet (lp.single 2 n 1) = fourierBasis (T := 2 * π) n :=
    HilbertBasis.repr_symm_single _ n
  have he : shiftL2 n (lp.single 2 0 1) = lp.single 2 n 1 := by simp [shiftL2_single]
  change floquet (A (floquet.symm _)) =ᵐ[_] _
  rw [← hn, LinearIsometryEquiv.symm_apply_apply, ← he, commutes_all_shifts h, floquet_shiftL2]
  filter_upwards [mulAng_ae (fourier n) (symbol A), single_mode n] with θ hmul hχ
  rw [he, hχ]
  exact hmul.trans (mul_comm _ _)

/-- An operator acting by the same measurable multiplier on all Fourier modes
acts by that multiplier on all of the angular Hilbert space. -/
theorem multiplier_of_fourierBasis (B : Angular →L[ℂ] Angular) (g : Angular)
    (h : ∀ n : ℤ, B (fourierBasis (T := 2 * π) n) =ᵐ[AddCircle.haarAddCircle]
      fun θ => g θ * (fourierBasis (T := 2 * π) n) θ) (f : Angular) :
    B f =ᵐ[AddCircle.haarAddCircle] fun θ => g θ * f θ := by
  let μ := @AddCircle.haarAddCircle (2 * π) _
  let M := (ContinuousLinearMap.mul ℂ ℂ).holderL μ 2 2 1
  let u : Angular := Lp.const 2 μ 1
  have hu : u =ᵐ[μ] fun _ => (1 : ℂ) := Lp.coeFn_const ..
  have hM (a b : Angular) : M a b =ᵐ[μ] fun θ => a θ * b θ :=
    (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder a b
  -- Both sides are continuous with values in L¹ by Hölder's inequality.
  have heq : (M u).comp B = M g := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (fourierBasis (T := 2 * π)).dense_span)
    rintro _ ⟨n, rfl⟩
    apply Lp.ext
    filter_upwards [hM u (B (fourierBasis (T := 2 * π) n)),
      hM g (fourierBasis (T := 2 * π) n), hu, h n] with θ hleft hright hone hn
    change M u (B (fourierBasis (T := 2 * π) n)) θ = M g (fourierBasis (T := 2 * π) n) θ
    simpa only [hleft, hright, hone, one_mul] using hn
  have hf : M u (B f) = M g f := DFunLike.congr_fun heq f
  filter_upwards [hM u (B f), hM g f, hu] with θ hleft hright hone
  rw [hone, one_mul, hf] at hleft
  exact hleft.symm.trans hright


/-- An operator acting by pointwise multiplication bounds its symbol almost everywhere. -/
theorem ae_norm_symbol_le_opNorm (B : Angular →L[ℂ] Angular) (g : Angular)
    (hB : ∀ f : Angular, B f =ᵐ[AddCircle.haarAddCircle] fun θ => g θ * f θ) :
    ∀ᵐ θ ∂AddCircle.haarAddCircle, ‖g θ‖ ≤ ‖B‖ := by
  classical
  have hq : ∀ q : ℚ, ∀ᵐ θ ∂AddCircle.haarAddCircle, ‖B‖ < (q : ℝ) → ‖g θ‖ ≤ q := by
    intro q
    by_cases h : ‖B‖ < (q : ℝ)
    · let s := {θ | (q : ℝ) < ‖g θ‖}
      have hs : MeasurableSet s := measurableSet_lt measurable_const (Lp.stronglyMeasurable g).norm.measurable
      let f : Angular := indicatorConstLp 2 hs (measure_ne_top AddCircle.haarAddCircle s) (1 : ℂ)
      have hf : ⇑f =ᵐ[AddCircle.haarAddCircle] s.indicator (fun _ => (1 : ℂ)) :=
        indicatorConstLp_coeFn
      have hq0 : 0 ≤ (q : ℝ) := (norm_nonneg B).trans h.le
      have htest : ‖(q : ℝ) • f‖ ≤ ‖B f‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [Lp.coeFn_smul (q : ℝ) f, hB f, hf] with θ hsmul hmul hval
        rw [hsmul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq0, hmul, norm_mul]
        by_cases hθ : θ ∈ s
        · exact mul_le_mul_of_nonneg_right (le_of_lt (show (q : ℝ) < ‖g θ‖ from hθ)) (norm_nonneg _)
        · simp [hval, Set.indicator_of_notMem hθ]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hq0] at htest
      have hfzero : f = 0 := by
        by_contra hn
        exact (not_lt_of_ge (htest.trans (B.le_opNorm f)))
          (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn))
      have hz : ⇑f =ᵐ[AddCircle.haarAddCircle] (fun _ => (0 : ℂ)) :=
        hfzero ▸ Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
      filter_upwards [hf, hz] with θ hv hzero _
      by_contra! hθ
      have hmem : θ ∈ s := hθ
      simp [Set.indicator_of_mem hmem, hzero] at hv
    · exact Filter.Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [ae_all_iff.mpr hq] with θ hθ
  by_contra! hlt
  obtain ⟨q, hqB, hqg⟩ := exists_rat_btwn hlt
  exact (hθ q hqB).not_gt hqg


/-- A common measurable symbol acts on every wave packet, up to Haar-null sets. -/
def ActsBySymbol (A : Lattice →L[ℂ] Lattice) (g : Angular) : Prop :=
  ∀ x : Lattice, floquet (A x) =ᵐ[AddCircle.haarAddCircle] fun θ => g θ * floquet x θ

theorem commutes_of_symbol {A : Lattice →L[ℂ] Lattice} {g : Angular}
    (h : ActsBySymbol A g) : CommutesWithPeriod A := by
  intro x
  apply floquet.injective
  apply Lp.ext
  have shift_ae (y : Lattice) :
      floquet (shiftL2 1 y) =ᵐ[AddCircle.haarAddCircle] fun θ => fourier 1 θ * floquet y θ := by
    rw [floquet_shiftL2]
    exact mulAng_ae _ _
  filter_upwards [h (shiftL2 1 x), shift_ae x, shift_ae (A x), h x] with θ h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  ring

/-- Two packets with disjoint angular supports have zero matrix element for a multiplier. -/
theorem disjoint_matrix_element {A : Lattice →L[ℂ] Lattice} {g : Angular}
    (h : ActsBySymbol A g) {s t : Set (AddCircle (2 * π))} (hst : Disjoint s t)
    {x y : Lattice}
    (hx : ∀ᵐ θ ∂AddCircle.haarAddCircle, θ ∉ s → floquet x θ = 0)
    (hy : ∀ᵐ θ ∂AddCircle.haarAddCircle, θ ∉ t → floquet y θ = 0) :
    ⟪x, A y⟫_ℂ = 0 := by
  apply (direct_integral_orthogonality hst hx (b := A y) ?_).1
  filter_upwards [h y, hy] with θ hm hz hθ
  rw [hm, hz hθ, mul_zero]

/-- In the single-band lattice Bloch representation a bounded observable commutes with the
period translation exactly when it acts by multiplication by an essentially bounded symbol.
The exceptional null set for the action can depend on the input packet. -/
theorem commutes_iff_multiplier (A : Lattice →L[ℂ] Lattice) :
    CommutesWithPeriod A ↔ ∃ g : Angular,
      (∀ᵐ θ ∂AddCircle.haarAddCircle, ‖g θ‖ ≤ ‖inAngle A‖) ∧ ActsBySymbol A g := by
  constructor
  · intro h
    have hm := multiplier_of_fourierBasis (inAngle A) (symbol A) (on_character h)
    refine ⟨symbol A, ae_norm_symbol_le_opNorm _ _ hm, fun x => ?_⟩
    simpa only [inAngle, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply]
      using hm (floquet x)
  · rintro ⟨g, _, h⟩
    exact commutes_of_symbol h

/-- If every allowed observable commutes with the period translation, disjoint angular
bands have vanishing matrix elements for the entire family. -/
theorem superselection_of_commutation (observables : Set (Lattice →L[ℂ] Lattice))
    (h : ∀ A ∈ observables, CommutesWithPeriod A)
    {s t : Set (AddCircle (2 * π))} (hst : Disjoint s t) {x y : Lattice}
    (hx : ∀ᵐ θ ∂AddCircle.haarAddCircle, θ ∉ s → floquet x θ = 0)
    (hy : ∀ᵐ θ ∂AddCircle.haarAddCircle, θ ∉ t → floquet y θ = 0) :
    ∀ A ∈ observables, ⟪x, A y⟫_ℂ = 0 := by
  intro A hA
  obtain ⟨_, _, hm⟩ := (commutes_iff_multiplier A).mp (h A hA)
  exact disjoint_matrix_element hm hst hx hy

namespace Rotation

local notation "Θ" => AddCircle (2 * π)
local notation "μ" => (AddCircle.haarAddCircle : Measure Θ)

def pull (a : Θ) : Angular →ₗᵢ[ℂ] Angular :=
  Lp.compMeasurePreservingₗᵢ ℂ (· + a) (measurePreserving_add_right μ a)

theorem pull_zero (f : Angular) : pull 0 f = f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right μ (0 : Θ))]
    with θ hθ
  change _ = f (θ + 0) at hθ
  change Lp.compMeasurePreserving (· + (0 : Θ)) _ f θ = f θ
  exact hθ.trans (congrArg (fun y : Θ => f y) (add_zero θ))

theorem pull_add (a b : Θ) (f : Angular) : pull a (pull b f) = pull (a+b) f := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f) =
    Lp.compMeasurePreserving _ _ f
  simpa only [Function.comp_def, add_assoc] using
    (Lp.compMeasurePreserving_comp_apply f (measurePreserving_add_right μ b)
      (measurePreserving_add_right μ a)).symm

/-- Haar pullback along angular rotation by real time t, with angular speed one. -/
def evolution (t : ℝ) : Angular ≃ₗᵢ[ℂ] Angular :=
  LinearIsometryEquiv.ofSurjective (pull (t : Θ)) fun f =>
    ⟨pull (-(t : Θ)) f, by rw [pull_add, add_neg_cancel, pull_zero]⟩

theorem evolution_zero (f : Angular) : evolution 0 f = f := pull_zero f

theorem evolution_add (s t : ℝ) (f : Angular) :
    evolution s (evolution t f) = evolution (s + t) f := by
  change pull (s : Θ) (pull (t : Θ) f) = pull ((s + t : ℝ) : Θ) f
  rw [pull_add, AddCircle.coe_add]

theorem evolution_stronglyContinuous (f : Angular) : Continuous fun t => evolution t f := by
  let g : ℝ → C(Θ, Θ) := fun t => ContinuousMap.id Θ + ContinuousMap.const Θ (t : Θ)
  have hg : Continuous g := continuous_const.add
    (ContinuousMap.continuous_const'.comp (AddCircle.continuous_mk' (2 * π)))
  exact (continuous_const (y := f)).compMeasurePreservingLp hg
    (fun t => measurePreserving_add_right μ (t : Θ)) (by norm_num)

lemma two_half_turns : (π : Θ) + (π : Θ) = 0 := by
  rw [← AddCircle.coe_add, ← two_mul, AddCircle.coe_period]

theorem halfTurn_involutive (f : Angular) : evolution π (evolution π f) = f := by
  change pull (π : Θ) (pull (π : Θ) f) = f
  rw [pull_add, two_half_turns, pull_zero]

/-- At time π the angular rotation is itself a bounded self-adjoint observable. -/
theorem halfTurn_symmetric (f g : Angular) :
    ⟪evolution π f, g⟫_ℂ = ⟪f, evolution π g⟫_ℂ := by
  calc
    _ = ⟪evolution π f, evolution π (evolution π g)⟫_ℂ := by rw [halfTurn_involutive]
    _ = _ := (evolution π).inner_map_map _ _

theorem evolution_ae (t : ℝ) (f : Angular) :
    (evolution t f : Θ → ℂ) =ᵐ[μ] fun θ => f (θ + (t : Θ)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right μ (t : Θ))

/-- Open semicircle about zero, expressed by distance from the antipodal point. -/
def nearZero : Set Θ := {x | ‖x‖ < ‖x + (π : Θ)‖}

/-- The opposite semicircle. The two boundary points belong to neither open band. -/
def nearPi : Set Θ := Set.preimage (· + (π : Θ)) nearZero

theorem nearZero_open : IsOpen nearZero :=
  isOpen_lt continuous_norm (continuous_id.add continuous_const).norm

theorem nearPi_open : IsOpen nearPi :=
  nearZero_open.preimage (continuous_id.add continuous_const)

theorem disjoint_bands : Disjoint nearZero nearPi := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  change ‖x‖ < ‖x + (π : Θ)‖ at hx
  change ‖x + (π : Θ)‖ < ‖x + (π : Θ) + (π : Θ)‖ at hy
  rw [add_assoc, two_half_turns, add_zero] at hy
  exact (not_lt_of_ge hx.le) hy

theorem nearZero_mass_pos : 0 < (μ).real nearZero := by
  have hn : (π : Θ) ≠ 0 := by
    exact fun h => Real.pi_ne_zero ((AddCircle.coe_eq_zero_iff_of_mem_Ico
      (p := 2 * π) (a := π) ⟨pi_pos.le, by linarith [pi_pos]⟩).mp h)
  have h0 : (0 : Θ) ∈ nearZero := by
    change ‖(0 : Θ)‖ < ‖0 + (π : Θ)‖
    simpa using norm_pos_iff.mpr hn
  exact ENNReal.toReal_pos (nearZero_open.measure_pos μ ⟨0,h0⟩).ne'
    (measure_ne_top μ _)

/-- Indicator of the open band about zero. -/
def initialPacket : Angular :=
  indicatorConstLp 2 nearZero_open.measurableSet (measure_ne_top μ _) (1 : ℂ)

/-- Indicator of the disjoint open band about π. -/
def oppositePacket : Angular :=
  indicatorConstLp 2 nearPi_open.measurableSet (measure_ne_top μ _) (1 : ℂ)

theorem initialPacket_support : ∀ᵐ θ ∂μ, θ ∉ nearZero → initialPacket θ = 0 :=
  indicatorConstLp_coeFn_notMem

theorem oppositePacket_support : ∀ᵐ θ ∂μ, θ ∉ nearPi → oppositePacket θ = 0 :=
  indicatorConstLp_coeFn_notMem

theorem evolution_pi_packet : evolution π initialPacket = oppositePacket := rfl

theorem initialPacket_ne_zero : initialPacket ≠ 0 := by
  apply norm_pos_iff.mp
  rw [initialPacket, norm_indicatorConstLp (by norm_num) (by norm_num)]
  exact mul_pos (by simp) (Real.rpow_pos_of_pos nearZero_mass_pos _)

/-- A bounded self-adjoint observable couples the two disjoint angular bands. -/
theorem offDiagonal_halfTurn : ⟪oppositePacket, evolution π initialPacket⟫_ℂ ≠ 0 := by
  rw [← evolution_pi_packet, (evolution π).inner_map_map, inner_self_ne_zero]
  exact initialPacket_ne_zero

/-- Initial and final probability weights in the open band about zero (unnormalized). -/
theorem finite_time_band_weight :
    (∫ θ in nearZero, ‖initialPacket θ‖ ^ 2 ∂μ) = (μ).real nearZero ∧
    (∫ θ in nearZero, ‖evolution π initialPacket θ‖ ^ 2 ∂μ) = 0 := by
  have hi : ∀ᵐ θ ∂μ, θ ∈ nearZero → initialPacket θ = 1 := indicatorConstLp_coeFn_mem
  constructor
  · calc
      _ = ∫ _ in nearZero, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hi, ae_restrict_mem nearZero_open.measurableSet]
          with θ h hθ
        simp [h hθ]
      _ = _ := by simp
  · rw [evolution_pi_packet]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae oppositePacket_support, ae_restrict_mem nearZero_open.measurableSet]
      with θ h hθ
    simp [h (Set.disjoint_left.mp disjoint_bands hθ)]


end Rotation

/-- The half-turn observable transported to the position lattice. -/
def halfTurnLattice : Lattice →L[ℂ] Lattice :=
  floquet.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Rotation.evolution π).toLinearIsometry.toContinuousLinearMap.comp
      floquet.toLinearIsometry.toContinuousLinearMap)

/-- This bounded observable fails the period-commutation hypothesis. -/
theorem halfTurn_not_commuting : ¬ CommutesWithPeriod halfTurnLattice := by
  intro h
  obtain ⟨_, _, hm⟩ := (commutes_iff_multiplier halfTurnLattice).mp h
  have hz := disjoint_matrix_element hm Rotation.disjoint_bands.symm
    (x := floquet.symm Rotation.oppositePacket) (y := floquet.symm Rotation.initialPacket)
    (by simpa using Rotation.oppositePacket_support) (by simpa using Rotation.initialPacket_support)
  apply Rotation.offDiagonal_halfTurn
  rw [← floquet.inner_map_map] at hz
  simpa [halfTurnLattice] using hz

/-- Source for the periodic-quantum-mechanics example and the gauge-invariance assumption. -/
def multiplierProvenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-06"
  leanDecl := "LeanHEP.Topics.StrongCP.AngleObservables.commutes_iff_multiplier"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2096
    lineEnd := 2116
  }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end

end LeanHEP.Topics.StrongCP.AngleObservables

