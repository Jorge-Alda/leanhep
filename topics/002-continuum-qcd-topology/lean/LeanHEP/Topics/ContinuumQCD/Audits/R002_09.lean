/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_09

/-!
# R002-09: Certification witness for T002-09 (contact mass ambiguity of two-point measures)

Audits `LeanHEP.Topics.ContinuumQCD.ContactMass` (`T002_09.lean`):
1. `unitTimePoint_ne_zero` and `separated_vs_coincident_two_point_witness`: exhibits the
   nonzero displacement `unitTimePoint := YM.position 0 1 : YM.E4`, proving via
   `ContactMass.mem_conf_two_iff` that `YM.points ![unitTimePoint, 0] ∈ YM.conf 2` with
   relative displacement `unitTimePoint ∈ ContactMass.punctured`, whereas
   `YM.points ![0, 0] ∉ YM.conf 2` with relative displacement `0 ∉ ContactMass.punctured`.
2. `atom_at_origin_strict_below_total_witness`: constructs the concrete finite nonnegative
   measure `μ := (2 : ℝ≥0∞) • Measure.dirac 0 + (1 : ℝ≥0∞) • Measure.dirac unitTimePoint`
   on `YM.E4` (`μ.real ContactMass.punctured = 1 < 3 = μ.real univ`), proving:
   - at `t = 2` (strictly below `μ.real univ = 3`), `ContactMass.attainable_total_mass`
     yields a finite nonnegative measure `ν` agreeing with `μ` on `ContactMass.punctured`
     with `ν.real univ = 2`, and `ContactMass.total_mass_sub` gives the negative mass shift
     `ν.real univ - μ.real univ = -1 = ν.real {0} - μ.real {0}`;
   - at the endpoint `t = 1`, `μ.restrict ContactMass.punctured` realizes `ν₀.real univ = 1`
     with `ν₀ {0} = 0`;
   - below the endpoint at `t = 1 / 2`, no finite nonnegative extension exists (`¬ ∃ ν, ...`).
3. `infinite_off_origin_breaks_total_mass_sub`: constructs `μInf := ⊤ • Measure.dirac unitTimePoint`
   and `νInf := μInf + Measure.dirac 0`, proving `νInf.restrict ContactMass.punctured = μInf.restrict ContactMass.punctured`
   and `ContactMass.eq_restrict_add_atom` still hold, whereas
   `νInf.real univ - μInf.real univ = 0 ≠ 1 = νInf.real {0} - μInf.real {0}` (via `ENNReal.toReal ⊤ = 0`),
   confirming that `IsFiniteMeasure` in `ContactMass.total_mass_sub` is non-redundant.
4. `signed_contact_shift_reaches_all_reals`: contrasts the nonnegative `Measure E4` half-line
   `μ.real ContactMass.punctured ≤ t` in `ContactMass.attainable_total_mass` against signed
   contact functionals `f ↦ (∫ x, f x ∂Measure.dirac unitTimePoint) + c * f 0`, which agree
   with `Measure.dirac unitTimePoint` on every function vanishing at `0` while attaining every
   real total `t : ℝ` (including `t < 1`) on the constant function `1`.

- **Reviewed Task:** `T002-09`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_09

open MeasureTheory Set YM
open LeanHEP.Topics.ContinuumQCD.ContactMass
open scoped ENNReal NNReal

/-- Concrete nonzero point `position 0 1` in `YM.E4` (spatial coordinates `0`, time `1`). -/
noncomputable def unitTimePoint : E4 :=
  position 0 1

/-- `unitTimePoint ≠ 0` in `YM.E4`, hence `unitTimePoint ∈ ContactMass.punctured`. -/
theorem unitTimePoint_ne_zero : unitTimePoint ≠ 0 := by
  intro h
  have ht := congrArg time h
  have h1 : time unitTimePoint = 1 := time_position 0 1
  have h0 : time (0 : E4) = 0 := rfl
  rw [h1, h0] at ht
  exact one_ne_zero ht

/-- Concrete separated and coincident two-point configurations linking
`ContactMass.mem_conf_two_iff` to `ContactMass.punctured`. -/
theorem separated_vs_coincident_two_point_witness :
    let p_sep : Points 2 := points ![unitTimePoint, 0]
    let p_coin : Points 2 := points ![0, 0]
    p_sep ∈ conf 2 ∧
    p_sep 0 - p_sep 1 ∈ punctured ∧
    p_coin ∉ conf 2 ∧
    p_coin 0 - p_coin 1 ∉ punctured := by
  intro p_sep p_coin
  have hsep_diff : p_sep 0 - p_sep 1 = unitTimePoint := by
    simp [p_sep]
  have hcoin_diff : p_coin 0 - p_coin 1 = 0 := by
    simp [p_coin]
  refine ⟨(mem_conf_two_iff p_sep).mpr ?_, ?_, ?_, ?_⟩
  · rw [hsep_diff]
    exact unitTimePoint_ne_zero
  · rw [hsep_diff]
    simpa [punctured] using unitTimePoint_ne_zero
  · rw [mem_conf_two_iff p_coin, hcoin_diff]
    simp
  · rw [hcoin_diff]
    simp [punctured]

/-- Non-vacuity and threshold-vs-total witness for `ContactMass.attainable_total_mass` and
`ContactMass.total_mass_sub`: for `μ := (2 : ℝ≥0∞) • Measure.dirac 0 + (1 : ℝ≥0∞) • Measure.dirac unitTimePoint`,
`μ.real ContactMass.punctured = 1` and `μ.real univ = 3`, so:
1. `t = 2` (strictly below `μ.real univ = 3`) is attained by a finite nonnegative extension
   `ν` with `ν.real univ - μ.real univ = -1 = ν.real {0} - μ.real {0}`;
2. the exact endpoint `t = 1` is attained by `μ.restrict ContactMass.punctured` with zero
   mass at `{0}`;
3. `t = 1 / 2 < 1` is unattainable by any finite nonnegative extension. -/
theorem atom_at_origin_strict_below_total_witness :
    let μ : Measure E4 :=
      (2 : ℝ≥0∞) • Measure.dirac 0 + (1 : ℝ≥0∞) • Measure.dirac unitTimePoint
    IsFiniteMeasure μ ∧
    μ.real punctured = 1 ∧
    μ.real univ = 3 ∧
    (∃ ν : Measure E4, IsFiniteMeasure ν ∧
      ν.restrict punctured = μ.restrict punctured ∧
      ν.real univ = 2 ∧
      ν.real univ - μ.real univ = -1 ∧
      ν.real {0} - μ.real {0} = -1) ∧
    ((μ.restrict punctured).real univ = 1 ∧ (μ.restrict punctured) {0} = 0) ∧
    ¬ (∃ ν : Measure E4, IsFiniteMeasure ν ∧
      ν.restrict punctured = μ.restrict punctured ∧ ν.real univ = 1 / 2) := by
  intro μ
  haveI hfin0 : IsFiniteMeasure ((2 : ℝ≥0∞) • Measure.dirac (0 : E4)) := ⟨by simp⟩
  haveI hfin1 : IsFiniteMeasure ((1 : ℝ≥0∞) • Measure.dirac unitTimePoint) := ⟨by simp⟩
  haveI hfinμ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hmem_p : unitTimePoint ∈ punctured := by
    simpa [punctured] using unitTimePoint_ne_zero
  have hnotmem_p : (0 : E4) ∉ punctured := by
    simp [punctured]
  have hμ_p : μ.real punctured = 1 := by
    have hmeas : MeasurableSet punctured := (measurableSet_singleton (0 : E4)).compl
    have heq : μ punctured = 1 := by
      simp [μ, Measure.dirac_apply' _ hmeas, hmem_p, hnotmem_p]
    rw [measureReal_def, heq, ENNReal.toReal_one]
  have hμ_u : μ.real univ = 3 := by
    have heq : μ univ = 3 := by
      simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
        smul_eq_mul, mul_one]
      norm_num
    rw [measureReal_def, heq]
    norm_num
  have ht2 : ∃ ν : Measure E4, IsFiniteMeasure ν ∧
      ν.restrict punctured = μ.restrict punctured ∧
      ν.real univ = 2 ∧
      ν.real univ - μ.real univ = -1 ∧
      ν.real {0} - μ.real {0} = -1 := by
    have hle : μ.real punctured ≤ (2 : ℝ) := by linarith
    rcases (attainable_total_mass μ 2).mpr hle with ⟨ν, hfinν, hrest, htot⟩
    haveI : IsFiniteMeasure ν := hfinν
    have hsub := total_mass_sub hrest
    have hdiff : ν.real univ - μ.real univ = -1 := by linarith
    exact ⟨ν, hfinν, hrest, htot, hdiff, by linarith⟩
  have hend : (μ.restrict punctured).real univ = 1 ∧ (μ.restrict punctured) {0} = 0 := by
    refine ⟨?_, ?_⟩
    · rw [measureReal_restrict_apply_univ, hμ_p]
    · rw [Measure.restrict_apply (measurableSet_singleton (0 : E4))]
      have hinter : ({0} : Set E4) ∩ punctured = ∅ := by
        simp [punctured]
      rw [hinter, measure_empty]
  have hbelow : ¬ (∃ ν : Measure E4, IsFiniteMeasure ν ∧
      ν.restrict punctured = μ.restrict punctured ∧ ν.real univ = 1 / 2) := by
    rw [attainable_total_mass μ (1 / 2)]
    linarith
  exact ⟨hfinμ, hμ_p, hμ_u, ht2, hend, hbelow⟩

/-- Non-redundancy of `IsFiniteMeasure` in `ContactMass.total_mass_sub`: for
`μInf := ⊤ • Measure.dirac unitTimePoint` and `νInf := μInf + Measure.dirac 0`, the two measures
agree on `ContactMass.punctured` and satisfy `ContactMass.eq_restrict_add_atom`, yet
`νInf.real univ - μInf.real univ = 0` (via `ENNReal.toReal ⊤ = 0`) while
`νInf.real {0} - μInf.real {0} = 1`. -/
theorem infinite_off_origin_breaks_total_mass_sub :
    let μInf : Measure E4 := (⊤ : ℝ≥0∞) • Measure.dirac unitTimePoint
    let νInf : Measure E4 := μInf + Measure.dirac 0
    νInf.restrict punctured = μInf.restrict punctured ∧
    νInf = μInf.restrict punctured + νInf {0} • Measure.dirac 0 ∧
    νInf.real univ - μInf.real univ = 0 ∧
    νInf.real {0} - μInf.real {0} = 1 ∧
    νInf.real univ - μInf.real univ ≠ νInf.real {0} - μInf.real {0} := by
  intro μInf νInf
  have hrest : νInf.restrict punctured = μInf.restrict punctured := by
    have hdir0 : (Measure.dirac (0 : E4)).restrict punctured = 0 := by
      simp [restrict_dirac, punctured]
    simp [νInf, Measure.restrict_add, hdir0]
  have hdecomp : νInf = μInf.restrict punctured + νInf {0} • Measure.dirac 0 :=
    eq_restrict_add_atom hrest
  have hμ_u : μInf.real univ = 0 := by
    have htop : μInf univ = ⊤ := by
      simp [μInf]
    rw [measureReal_def, htop, ENNReal.toReal_top]
  have hν_u : νInf.real univ = 0 := by
    have htop : νInf univ = ⊤ := by
      simp [νInf, μInf]
    rw [measureReal_def, htop, ENNReal.toReal_top]
  have hμ_0 : μInf.real {0} = 0 := by
    have hzero : μInf {0} = 0 := by
      simp [μInf, Measure.dirac_apply' _ (measurableSet_singleton (0 : E4)),
        unitTimePoint_ne_zero.symm]
    rw [measureReal_def, hzero, ENNReal.toReal_zero]
  have hν_0 : νInf.real {0} = 1 := by
    have hone : νInf {0} = 1 := by
      simp [νInf, μInf, Measure.dirac_apply' _ (measurableSet_singleton (0 : E4)),
        unitTimePoint_ne_zero.symm]
    rw [measureReal_def, hone, ENNReal.toReal_one]
  refine ⟨hrest, hdecomp, ?_, ?_, ?_⟩
  · rw [hν_u, hμ_u, sub_self]
  · rw [hν_0, hμ_0, sub_zero]
  · rw [hν_u, hμ_u, hν_0, hμ_0]
    norm_num

/-- Signed-contact contrast to the nonnegative half-line `μ.real ContactMass.punctured ≤ t`
in `ContactMass.attainable_total_mass`: with `μ := Measure.dirac unitTimePoint`
(`μ.real ContactMass.punctured = 1`), for every `t : ℝ` (including `t < 1`), the signed
functional `L_c(f) := (∫ x, f x ∂μ) + (t - 1) * f 0` agrees with `∫ x, f x ∂μ` on every
`f : E4 → ℝ` satisfying `f 0 = 0`, while evaluating to `t` on the constant function `1`. -/
theorem signed_contact_shift_reaches_all_reals (t : ℝ) :
    let μ : Measure E4 := Measure.dirac unitTimePoint
    let L : (E4 → ℝ) → ℝ := fun f => (∫ x, f x ∂μ) + (t - 1) * f 0
    μ.real punctured = 1 ∧
    (∀ f : E4 → ℝ, f 0 = 0 → L f = ∫ x, f x ∂μ) ∧
    L (fun _ => 1) = t := by
  intro μ L
  have hmem_p : unitTimePoint ∈ punctured := by
    simpa [punctured] using unitTimePoint_ne_zero
  have hμ_p : μ.real punctured = 1 := by
    have hmeas : MeasurableSet punctured := (measurableSet_singleton (0 : E4)).compl
    have heq : μ punctured = 1 := by
      simp [μ, Measure.dirac_apply' _ hmeas, hmem_p]
    rw [measureReal_def, heq, ENNReal.toReal_one]
  refine ⟨hμ_p, ?_, ?_⟩
  · intro f hf0
    simp [L, hf0]
  · dsimp only [L, μ]
    rw [integral_dirac]
    ring

def reviewSources : LeanProvenance where
  localDecl := ``atom_at_origin_strict_below_total_witness
  sources := [
    { moduleName := `YM.Space.Configurations, declaration := ``YM.E4 },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.Points },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.conf },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.points },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.position },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.time },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.time_position }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_09
