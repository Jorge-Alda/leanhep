import LeanHEP.Topics.StrongCP.Extensions.T001_124

/-!
# Point evaluation and interval profiles in the sign group

A sign change at a single point can be detected by evaluation on representatives.
In the Hausdorff quotient the point has zero weight. For a sign change on a
subinterval of (0,1], the distance to the identity is the length of the interval.

We use the disagreement pseudometric of T001-124, linked to Ai:2024vfa#ASSUMP-10
and #LIMIT-04.
Signed by arossia94 / gpt-6.2-astra / ultra.
-/

open Set MeasureTheory

namespace LeanHEP.Topics.StrongCP.Audits.R001_124

open Extensions.T001_124

noncomputable section

def flipOn (s : Set ℝ) : SignField := by
  classical
  exact fun x => if x ∈ s then -1 else 1

theorem flip_distance (s : Set ℝ) :
    dist (flipOn s) (1 : SignField) = volume.real (Ioc 0 1 ∩ s) := by
  change volume.real (disagree (flipOn s) 1) = _
  congr 1
  ext x
  change (0 < x ∧ x ≤ 1 ∧ (flipOn s : ℝ → ℤˣ) x ≠ 1) ↔ _
  by_cases hx : x ∈ s <;> simp [flipOn, hx, Set.mem_Ioc, show (-1 : ℤˣ) ≠ 1 by decide]

/-- At every point there are equivalent representatives with opposite signs.
Consequently evaluation there does not descend even as a function. -/
theorem evaluation_does_not_descend (x : ℝ) :
    SeparationQuotient.mk (flipOn {x}) = SeparationQuotient.mk (1 : SignField) ∧
    ¬ ∃ e : SeparationQuotient SignField → ℤˣ,
      ∀ f : SignField, e (SeparationQuotient.mk f) = (show ℝ → ℤˣ from f) x := by
  have he : SeparationQuotient.mk (flipOn {x}) = SeparationQuotient.mk (1 : SignField) := by
    rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, flip_distance]
    have hz : volume (Ioc (0 : ℝ) 1 ∩ {x}) = 0 :=
      measure_mono_null inter_subset_right (measure_singleton x)
    simp [measureReal_def, hz]
  refine ⟨he, ?_⟩
  rintro ⟨e, h⟩
  have bad := (h (flipOn {x})).symm.trans ((congrArg e he).trans (h 1))
  change (flipOn {x} : ℝ → ℤˣ) x = (1 : ℤˣ) at bad
  have hflip : (flipOn {x} : ℝ → ℤˣ) x = -1 := by simp [flipOn]
  rw [hflip] at bad
  exact (by decide : (-1 : ℤˣ) ≠ 1) bad

/-- On subintervals of the unit window, the pseudometric reads their length. -/
theorem interval_distance {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    dist (flipOn (Ioc a b)) (1 : SignField) = b - a := by
  rw [flip_distance, inter_eq_right.mpr (Ioc_subset_Ioc ha hb), Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hab)]

end
end LeanHEP.Topics.StrongCP.Audits.R001_124
