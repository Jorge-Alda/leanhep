/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_75

/-!
# R001-75. Concrete spectral and threshold witnesses

Signed-By: @philip-soerensen-physics | model: mistral-5-flash | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_75

open Filter Topology
open scoped InnerProductSpace ComplexConjugate NNReal
open LeanHEP.Topics.StrongCP.Insertion
open LeanHEP.Topics.StrongCP.Insertion.Windows
open LeanHEP.Topics.StrongCP.SpectralProjection

/-- Zero energy gives ratio one on the ground vector and zero on the first
excited vector, with nonzero denominators in the explicit coordinate basis. -/
theorem zero_energy_diagonal_witness (t : ℝ≥0) :
    (denominator Failure.levels (fun _ => 0) (fun _ => le_rfl)
        (Failure.levels 0) (Failure.levels 0) t ≠ 0 ∧
      ratio Failure.levels (fun _ => 0) (fun _ => le_rfl) (testOp Failure.levels)
        (Failure.levels 0) (Failure.levels 0) t = 1) ∧
    (denominator Failure.levels (fun _ => 0) (fun _ => le_rfl)
        (Failure.levels 1) (Failure.levels 1) t ≠ 0 ∧
      ratio Failure.levels (fun _ => 0) (fun _ => le_rfl) (testOp Failure.levels)
        (Failure.levels 1) (Failure.levels 1) t = 0) := by
  exact And.intro
    (diagonal_test Failure.levels (fun _ => 0) (fun _ => le_rfl) 0 t)
    (diagonal_test Failure.levels (fun _ => 0) (fun _ => le_rfl) 1 t)

/-- The mixed ground/excited denominator is exactly zero in the coordinate
basis; no ratio across it is asserted. -/
theorem cross_denominator_zero (t : ℝ≥0) :
    denominator Failure.levels (fun n => n) (by simp)
      (Failure.levels 0) (Failure.levels 1) t = 0 := by
  simp [denominator, evolution_basis, inner_smul_right,
    orthonormal_iff_ite.mp Failure.levels.orthonormal]

/-- The excited diagonal denominator is nonzero at every finite time but tends to zero. -/
theorem excited_denominator_tendsto_zero :
    (∀ t, denominator Failure.levels (fun n => n) (by simp)
      (Failure.levels 1) (Failure.levels 1) t ≠ 0) ∧
    Tendsto (denominator Failure.levels (fun n => n) (by simp)
      (Failure.levels 1) (Failure.levels 1)) atTop (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · intro t
    exact (diagonal_test Failure.levels (fun n => n) (by simp) 1 t).1
  · have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
      NNReal.tendsto_coe_atTop.mpr tendsto_id
    unfold denominator
    simpa [evolution_basis, inner_smul_right, Failure.levels.orthonormal.norm_eq_one,
      weight, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).ofReal

/-- At the zero edge, Lean's naive value `1 / 0 = 0` is not the limit:
the actual constant-over-identity ratio tends to atTop. -/
theorem zero_edge_naive_ratio_not_zero_limit :
    ¬ Tendsto (fun t => laplace (band 0) 0 (fun _ => (1 : ℝ)) t /
      laplace (band 0) 0 (fun x => x) t) atTop (𝓝 ((1 : ℝ) / 0)) := by
  have htop := Windows.vanishing_edge.2.2.2
  rw [show (1 : ℝ) / 0 = 0 by norm_num]
  exact not_tendsto_nhds_of_tendsto_atTop htop 0

/-- At zero, the naive threshold value `0 / 1 = 0` is not the limit on
`[1,2]`; missing edge support changes the value to one. -/
theorem naive_zero_threshold_value_not_limit :
    ¬ Tendsto (fun t => laplace (band 1) 0 (fun x => x) t /
      laplace (band 1) 0 (fun _ => (1 : ℝ)) t) atTop (𝓝 ((0 : ℝ) / 1)) := by
  have h := Windows.gap_at_zero.2
  rw [show (0 : ℝ) / 1 = 0 by norm_num]
  intro hzero
  exact zero_ne_one (tendsto_nhds_unique hzero h)

end LeanHEP.Topics.StrongCP.Audits.R001_75
