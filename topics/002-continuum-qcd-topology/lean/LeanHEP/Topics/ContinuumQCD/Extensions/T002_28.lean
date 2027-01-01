/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_15
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_16

/-!
# An integer charge on an excised finite configuration space

Fix a finite regulator with nonnegative gauge rate, positive real partition
function, and positive volume. Two disjoint nonempty open sectors can be chosen
so that the first has normalized weight `p` strictly between zero and one.
The integer charge taking values one and zero on these sectors is continuous
on their union. Extending it by zero to the closed complement gives a bounded
measurable charge on the full grid. Its vacuum-energy curvature at zero real
tilt is the positive real number `p (1 − p) / V`.

The construction uses open subsets selected from the positive-weight region.
It gives an existence result at each finite regulator.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_28

open Filter MeasureTheory Set Topology
open YM.Lattice (Side)
open YM.QCD (su)
open YM.QCD.Lat (Grid)
open YM.Wilson (prior)
open YM.Massive
open T002_16

noncomputable section

variable {X : Type*}

/-- On the union of the two sets, the integer charge is one on the first set
and zero outside it. -/
noncomputable def sectorCharge (A B : Set X) (x : ↥(A ∪ B)) : ℤ :=
  (Subtype.val ⁻¹' A).indicator (fun _ => 1) x

/-- The real charge on the ambient space is the indicator of the first set. -/
noncomputable def indicatorCharge (A : Set X) (x : X) : ℝ :=
  A.indicator (fun _ => 1) x

theorem continuous_sectorCharge [TopologicalSpace X] {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hd : Disjoint A B) : Continuous (sectorCharge A B) := by
  let S : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  have hc : Sᶜ = Subtype.val ⁻¹' B := by
    ext x
    change x.val ∉ A ↔ x.val ∈ B
    exact ⟨fun h => x.property.resolve_left h, fun hb ha => Set.disjoint_left.mp hd ha hb⟩
  have hs : IsClopen S := ⟨isOpen_compl_iff.mp (hc ▸ hB.preimage continuous_subtype_val),
    hA.preimage continuous_subtype_val⟩
  exact hs.continuous_indicator continuous_const

theorem sectorCharge_attains {A B : Set X} (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint A B) :
    (∃ x, sectorCharge A B x = 0) ∧ (∃ x, sectorCharge A B x = 1) := by
  obtain ⟨a, hA⟩ := ha
  obtain ⟨b, hB⟩ := hb
  have hn : b ∉ A := fun h => Set.disjoint_left.mp hd h hB
  exact ⟨⟨⟨b, Or.inr hB⟩, by simp [sectorCharge, hn]⟩,
    ⟨⟨a, Or.inl hA⟩, by simp [sectorCharge, hA]⟩⟩

theorem not_isPreconnected_union [TopologicalSpace X] {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B) :
    ¬ IsPreconnected (A ∪ B) := by
  intro h
  rcases h.subset_or_subset hA hB hd (Set.Subset.rfl) with h' | h'
  · obtain ⟨b, h⟩ := hb
    exact Set.disjoint_left.mp hd (h' (Or.inr h)) h
  · obtain ⟨a, h⟩ := ha
    exact Set.disjoint_left.mp hd h (h' (Or.inl h))

theorem indicatorCharge_eq_sectorCharge (A B : Set X) (x : ↥(A ∪ B)) :
    indicatorCharge A x.val = (sectorCharge A B x : ℝ) := by
  by_cases h : x.val ∈ A <;> simp [sectorCharge, indicatorCharge, h]

theorem indicatorCharge_eq_zero_of_notMem_union {A B : Set X} {x : X} (hx : x ∉ A ∪ B) :
    indicatorCharge A x = 0 := by
  exact Set.indicator_of_notMem (fun h => hx (Or.inl h)) _

variable {n : Side} {F : ℕ}

/-- The indicator of a measurable sector is bounded and measurable. -/
theorem indicator_bounded_measurable (A : Set (Grid n)) (hA : MeasurableSet A) :
    IsBoundedMeasurable (A.indicator (fun _ => (1 : ℝ))) := by
  refine ⟨measurable_const.indicator hA, 1, fun U => ?_⟩
  by_cases hu : U ∈ A <;> simp [hu]

/-- The gauge weight of a sector divided by the zero-tilt partition function. -/
def sectorMass (R : Regulator n F) (A : Set (Grid n)) : ℝ :=
  (∫ U in A, R.gaugeRate U ∂prior su n) / R.Z.re

/-- At nonzero partition function and positive volume, a measurable indicator has
finite-regulator curvature `p (1 − p) / V` at zero real tilt. -/
theorem indicator_curvature (R : Regulator n F) (A : Set (Grid n)) (hA : MeasurableSet A)
    (V : ℝ) (hZ : R.Z ≠ 0) (hV : 0 < V) :
    iteratedDeriv 2 (measVacuumEnergyDensity R (A.indicator (fun _ => (1 : ℝ))) V) 0 =
      ((sectorMass R A * (1 - sectorMass R A) / V : ℝ) : ℂ) := by
  classical
  let Q := A.indicator (fun _ => (1 : ℝ))
  have hprod (U : Grid n) : Q U * R.gaugeRate U = A.indicator R.gaugeRate U := by
    by_cases h : U ∈ A <;> simp [Q, h]
  have hsq (U : Grid n) : (Q U) ^ 2 = Q U := by
    by_cases h : U ∈ A <;> simp [Q, h]
  have hm1 : measFirstMoment R Q = (sectorMass R A : ℂ) := by
    unfold measFirstMoment sectorMass
    simp_rw [hprod]
    rw [integral_indicator hA, R.Z_real]
    push_cast
    simp only [Complex.ofReal_re]
    ring
  have hm2 : measSecondMoment R Q = (sectorMass R A : ℂ) := by
    unfold measSecondMoment
    simp_rw [hsq]
    exact hm1
  change iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = _
  rw [iteratedDeriv_two_measVacuumEnergyDensity_zero R Q
    (indicator_bounded_measurable A hA) V hZ hV, hm1, hm2]
  push_cast
  ring

/-- For nonnegative gauge rate and positive real partition function, two disjoint
nonempty open sectors can be chosen so the first carries strictly between zero
and the total gauge mass. -/
theorem exists_separated_sectors (R : Regulator n F)
    (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U) (hZpos : 0 < R.Z.re) :
    ∃ (A B : Set (Grid n)), IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ 0 < (∫ U in A, R.gaugeRate U ∂prior su n) ∧
      (∫ U in A, R.gaugeRate U ∂prior su n) < R.Z.re := by
  let O : Set (Grid n) := {U | 0 < R.gaugeRate U}
  have hO : IsOpen O := isOpen_lt continuous_const R.continuous_gaugeRate
  have htotal : R.Z.re = ∫ U, R.gaugeRate U ∂prior su n := by
    rw [R.partition, Complex.ofReal_re]
  have hpoint : ∃ U, 0 < R.gaugeRate U := by
    by_contra! h
    exact hZpos.not_ge (htotal ▸ integral_nonpos h)
  obtain ⟨U, hU⟩ := hpoint
  haveI : Measure.IsOpenPosMeasure (prior su n) := by unfold prior; infer_instance
  have hsecond : ∃ V ∈ O, V ≠ U := by
    by_contra! h
    have hsub : O ⊆ {U} := fun V hV => Set.mem_singleton_iff.mpr (h V hV)
    exact (hO.measure_pos (prior su n) ⟨U, hU⟩).ne'
      (measure_mono_null hsub (prior_singleton_eq_zero U))
  obtain ⟨V, hV, hne⟩ := hsecond
  obtain ⟨W, W', hW, hW', hUW, hVW', hWW'⟩ := t2_separation hne.symm
  let A := W ∩ O
  let B := W' ∩ O
  have hA : IsOpen A := hW.inter hO
  have hB : IsOpen B := hW'.inter hO
  have hAn : A.Nonempty := ⟨U, hUW, hU⟩
  have hBn : B.Nonempty := ⟨V, hVW', hV⟩
  have hd : Disjoint A B := hWW'.mono Set.inter_subset_left Set.inter_subset_left
  have hint : Integrable R.gaugeRate (prior su n) :=
    R.continuous_gaugeRate.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos (S : Set (Grid n)) (ho : IsOpen S) (hne : S.Nonempty) (hs : S ⊆ O) :
      0 < ∫ U in S, R.gaugeRate U ∂prior su n := by
    rw [← integral_indicator ho.measurableSet]
    apply (integral_pos_iff_support_of_nonneg
      (fun U => Set.indicator_nonneg (fun u _ => hgr u) U) (hint.indicator ho.measurableSet)).mpr
    apply lt_of_lt_of_le (ho.measure_pos (prior su n) hne) (measure_mono _)
    intro U hU
    simp only [Function.mem_support, Set.indicator_of_mem hU]
    exact (hs hU : 0 < R.gaugeRate U).ne'
  refine ⟨A, B, hA, hB, hAn, hBn, hd, hpos A hA hAn Set.inter_subset_right, ?_⟩
  have hBpos := hpos B hB hBn Set.inter_subset_right
  have hsum : (∫ U in A, R.gaugeRate U ∂prior su n) + (∫ U in B, R.gaugeRate U ∂prior su n) ≤
      R.Z.re := by
    rw [← setIntegral_union hd hB.measurableSet hint.integrableOn hint.integrableOn, htotal]
    exact setIntegral_le_integral hint (ae_of_all _ hgr)
  linarith

/-- On the connected full grid, a nontrivial binary indicator is discontinuous. -/
theorem indicatorCharge_not_continuous (A : Set (Grid n)) (ha : A.Nonempty)
    (hc : Aᶜ.Nonempty) : ¬ Continuous (indicatorCharge A) := by
  intro hcont
  let f : C(Grid n, ℝ) := ⟨indicatorCharge A, hcont⟩
  have hint (U : Grid n) : ∃ k : ℤ, f U = (k : ℝ) := by
    by_cases h : U ∈ A
    · exact ⟨1, by simp [f, indicatorCharge, h]⟩
    · exact ⟨0, by simp [f, indicatorCharge, h]⟩
  obtain ⟨k, hk⟩ := (T002_15.continuous_intValued_iff_const f).mp hint
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hc
  have hn : b ∉ A := hb
  have he := (hk a).trans (hk b).symm
  simp [f, indicatorCharge, ha, hn] at he

/-- At each finite regulator of nonnegative gauge rate and positive real partition
function, and each positive volume, a closed nonempty excision leaves a disconnected
open set carrying a continuous integer charge that attains zero and one. Its zero
extension is bounded measurable and discontinuous on the full grid, with strictly
positive real curvature at zero tilt. -/
theorem exists_excised_charge_pos_curvature (R : Regulator n F) (V : ℝ)
    (hgr : ∀ U : Grid n, 0 ≤ R.gaugeRate U) (hZpos : 0 < R.Z.re) (hV : 0 < V) :
    ∃ D : Set (Grid n), IsOpen D ∧ IsClosed Dᶜ ∧ Dᶜ.Nonempty ∧ ¬ IsPreconnected D ∧
      ∃ q : C(↥D, ℤ), (∃ x, q x = 0) ∧ (∃ x, q x = 1) ∧
        ∃ Q : Grid n → ℝ, IsBoundedMeasurable Q ∧ ¬ Continuous Q ∧
          (∀ x : D, Q x.val = (q x : ℝ)) ∧ (∀ U ∉ D, Q U = 0) ∧
          (∀ U, Q U = 0 ∨ Q U = 1) ∧
          ∃ p : ℝ, p = sectorMass R {U | Q U = 1} ∧ 0 < p ∧ p < 1 ∧
            iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0 = ((p * (1 - p) / V : ℝ) : ℂ) ∧
            0 < (iteratedDeriv 2 (measVacuumEnergyDensity R Q V) 0).re := by
  obtain ⟨A, B, hoA, hoB, ha, hb, hd, hmpos, hmlt⟩ := exists_separated_sectors R hgr hZpos
  have hdisc := not_isPreconnected_union hoA hoB ha hb hd
  have hc : (A ∪ B)ᶜ.Nonempty := Set.nonempty_compl.mpr fun h => hdisc (h ▸ isPreconnected_univ)
  have hcA : Aᶜ.Nonempty := by
    obtain ⟨b, h⟩ := hb
    exact ⟨b, fun h' => Set.disjoint_left.mp hd h' h⟩
  have ⟨hq0, hq1⟩ := sectorCharge_attains ha hb hd
  let q : C(↥(A ∪ B), ℤ) := ⟨sectorCharge A B, continuous_sectorCharge hoA hoB hd⟩
  have hZ : R.Z ≠ 0 := fun h => by simp [h] at hZpos
  have hp : 0 < sectorMass R A := div_pos hmpos hZpos
  have hp' : sectorMass R A < 1 := (div_lt_one hZpos).mpr hmlt
  have hbin (U : Grid n) : indicatorCharge A U = 0 ∨ indicatorCharge A U = 1 := by
    by_cases h : U ∈ A <;> simp [indicatorCharge, h]
  have hsector : {U : Grid n | indicatorCharge A U = 1} = A := by
    ext U
    by_cases h : U ∈ A <;> simp [indicatorCharge, h]
  have heq := indicator_curvature R A hoA.measurableSet V hZ hV
  refine ⟨A ∪ B, hoA.union hoB, (hoA.union hoB).isClosed_compl, hc, hdisc, q, hq0, hq1,
    indicatorCharge A, indicator_bounded_measurable A hoA.measurableSet,
    indicatorCharge_not_continuous A ha hcA, indicatorCharge_eq_sectorCharge A B,
    fun _ h => indicatorCharge_eq_zero_of_notMem_union h, hbin, sectorMass R A, by rw [hsector],
    hp, hp', heq, ?_⟩
  change 0 < (iteratedDeriv 2 (measVacuumEnergyDensity R (A.indicator (fun _ => (1 : ℝ))) V) 0).re
  rw [heq, Complex.ofReal_re]
  exact div_pos (mul_pos hp (sub_pos.mpr hp')) hV

/-- The upstream grid, measure, continuous weight and partition data used here. -/
def t002_28_sources : LeanProvenance where
  localDecl := ``exists_excised_charge_pos_curvature
  sources := [
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.continuous_gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z_real }
  ]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in t002_28_sources.sources do checkSource source

end

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_28
