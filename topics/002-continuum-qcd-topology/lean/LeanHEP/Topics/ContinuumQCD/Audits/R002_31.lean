/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_31

/-! Boundary cases and a four-site comparison for the two sign laws in T002-31. -/

open MeasureTheory ProbabilityTheory

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_31

open Extensions.T002_22 Extensions.T002_31

/-- On the two-site ring both edges read the same two signs. Their means vanish,
so this mixed second moment is also their covariance. -/
theorem two_site_mixed_moment :
    (∫ x, edgeCharge (0 : Fin 2) x * edgeCharge 1 x ∂(productLaw fairSignLaw 2)) = 2 := by
  have hs (b : Bool) : signCharge 1 b * signCharge 1 b = 1 := by
    cases b <;> norm_num [signCharge]
  have h01 := coordinate_pair_mean (0 : Fin 2) 1 (by decide)
  have h10 := coordinate_pair_mean (1 : Fin 2) 0 (by decide)
  change (∫ x, (signCharge 1 (x 0) + signCharge 1 (x 1)) *
    (signCharge 1 (x 1) + signCharge 1 (x 0)) ∂Measure.pi (fun _ : Fin 2 ↦ fairSignLaw)) = 2
  simp only [add_mul, mul_add, hs, integral_add Integrable.of_finite Integrable.of_finite,
    h01, h10, integral_const, probReal_univ, one_smul]
  norm_num

/-- Four sites allow two nonempty blocks with disjoint endpoints, even when
one of the two edges crosses the periodic boundary. -/
theorem opposite_edges_independent :
    IndepFun (fun (x : Fin 4 → Bool) (i : ({3} : Finset (Fin 4))) ↦ edgeCharge i.val x)
      (fun (x : Fin 4 → Bool) (i : ({1} : Finset (Fin 4))) ↦ edgeCharge i.val x)
      (productLaw fairSignLaw 4) :=
  edgeCharge_groups_independent {3} {1} (by decide)

/-- At the first positive zero for four copies of one sign, the four-edge
tilt is still nonzero. -/
theorem four_site_separation :
    tilt fairSignLaw (fun b => ∑ _i : Fin 4, signCharge 1 b) (Real.pi / 8) = 0 ∧
    tilt (productLaw fairSignLaw 4) (fun x => ∑ i, edgeCharge i x) (Real.pi / 8) ≠ 0 := by
  constructor
  · have h (b : Bool) : (∑ _i : Fin 4, signCharge 1 b) = signCharge 4 b := by
      cases b <;> norm_num [signCharge]
    simp_rw [h]
    rw [fairSign_tilt, show 4 * (Real.pi / 8) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Complex.ofReal_zero]
  · rw [chain_tilt]
    apply pow_ne_zero _ (cos_ne_zero_of_abs_lt ?_)
    rw [abs_of_pos (by positivity)]
    linarith [Real.pi_pos]

end LeanHEP.Topics.ContinuumQCD.Audits.R002_31
