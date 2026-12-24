import LeanHEP.Topics.StrongCP.Extensions.T001_133

/-!
# Two finite checks of T001-133

We restrict a normalized row on a two-point space to one site and evaluate a
marked count term when the two centres coincide. We also evaluate the two
iterated limits of the scalar count correlator at zero angles. These
examples concern Ai:2020ptm#ASSUMP-02 and #EQ-13, CPlimits.tex L1125–1131
and L1908–1912.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

open Filter Topology MeasureTheory LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.Extensions

namespace LeanHEP.Topics.StrongCP.Audits.R001_133

open T001_97 T001_102 T001_133

/-- Under counting measure a constant row of height 1/2 has total mass one
on two sites. Restriction to the first site leaves a marked moment of 1/2 at
unit volume, weight and mass factor. -/
theorem one_site_moment :
    let μ : Measure (Fin 2) := Measure.count
    let D : Set (Fin 2) := {0}
    let f : Fin 2 → ℝ := fun _ => 1 / 2
    (∫ x, f x ∂μ) = 1 ∧ moment (μ.restrict D) 1 1 1 f (1 / 2) ∧
      ¬ moment (μ.restrict D) 1 1 1 f 1 := by
  dsimp only
  have inside : (∫ _ : Fin 2 in ({0} : Set (Fin 2)), (1 / 2 : ℝ) ∂Measure.count) = 1 / 2 := by
    simp [Measure.real]
  have hi : Integrable (fun _ : Fin 2 => (1 / 2 : ℝ))
      ((Measure.count : Measure (Fin 2)).restrict {0}) := integrable_const _
  rw [moment_iff zero_lt_one one_ne_zero one_ne_zero hi,
    moment_iff zero_lt_one one_ne_zero one_ne_zero hi, inside]
  norm_num [integral_count, Fin.sum_univ_two]

/-- For one centre of each species on a one-site counting space, the two
unit rows satisfy the marked moment test. The right marked term contributes
one on the product space and zero on the distinct-centre domain. -/
theorem coincident_pair :
    let μ : Measure (Fin 1) := Measure.count
    let w : Fin 1 → ℂ := fun _ => -1
    let D := {p : (Fin 1 → Fin 1) × (Fin 1 → Fin 1) | p.1 0 ≠ p.2 0}
    let ν := (Measure.pi (fun _ : Fin 1 => μ)).prod (Measure.pi (fun _ : Fin 1 => μ))
    μ.real Set.univ = 1 ∧ moment μ 1 (-1) 1 (fun _ => 1) 1 ∧
      T001_126.countIntegral μ w (fun _ => 1) w (fun _ => 0) 0 (1, 1) = 1 ∧
      (∫ p in D, T001_111.pairMarked w (fun _ => 1) w (fun _ => 0) 0 p ∂ν) = 0 := by
  dsimp only
  refine ⟨by simp [Measure.real], ?_, ?_, ?_⟩
  · rw [moment_iff zero_lt_one (by norm_num) one_ne_zero (integrable_const _)]
    simp
  · rw [T001_126.countIntegral_eq (integrable_const _) (integrable_const _)
      (integrable_const _) (integrable_const _)]
    norm_num [T001_111.insertTerm, T001_111.marked, T001_111.term, integral_count]
  · have empty : {p : (Fin 1 → Fin 1) × (Fin 1 → Fin 1) | p.1 0 ≠ p.2 0} = ∅ := by
      ext p
      simp [Subsingleton.elim (p.1 0) (p.2 0)]
    rw [empty, setIntegral_empty]

/-- At c = m = H = 1 and S = α = θ = 0, the scalar correlator tends to one
when volume is taken first and to minus one when the cutoff is taken first. -/
theorem scalar_iterated_limits :
    IteratedLimit (fun N (V : ℝ) => normCorr (1 : ℂ) N 1 0 1 V 1 0 0)
      atTop atTop 1 ∧
    IteratedLimit (fun (V : ℝ) N => normCorr (1 : ℂ) N 1 0 1 V 1 0 0)
      atTop atTop (-1) := by
  have hw (N : ℕ) : dirichletSum N (twist 0 0) ≠ 0 := by
    simp only [twist, Complex.ofReal_zero, add_zero, mul_zero, Complex.exp_zero]
    intro h
    have hp := ((dirichletSum_eq_zero_iff N (by norm_num : (-1 : ℂ) ≠ 0)).mp h).1
    norm_num [pow_add, pow_mul] at hp
  have hH : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
  have hV := (variable_volume_iff (G := (1 : ℂ)) (by norm_num) hH 0
    (c := 1) (m := 1) zero_lt_one zero_lt_one 0 0 1).2
    ⟨Or.inr hw, by norm_num [regularLimit, chiralPhase, chi, projL, projR]⟩
  have hN := (variable_cutoff (1 : ℂ) hH 0 (c := 1) (m := 1)
    zero_lt_one zero_lt_one 0 0).2
  norm_num [sumFirstValue, chiralPhase, chi, projL, projR] at hN
  exact ⟨by simpa using hV, hN⟩

end LeanHEP.Topics.StrongCP.Audits.R001_133
