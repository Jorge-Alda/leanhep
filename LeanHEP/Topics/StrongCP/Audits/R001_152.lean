import LeanHEP.Topics.StrongCP.Extensions.T001_152

/-!
# Checks on the periodic Chern–Simons shift

The explicit maps take two different values on the same cube face.
The product of two maps with windings 2 and −3 tests additivity and the sign
of the shift on a nonzero constant potential.
-/

open Complex (I)
open scoped Matrix.Norms.Operator ContDiff Real
open LeanHEP.Topics.StrongCP.Extensions.T001_152

namespace LeanHEP.Topics.StrongCP.Audits.R001_152

/-- Opposite faces match, but the values along the edge x = y = 0 vary. -/
theorem edge_values (k : ℤ) :
    Periodic3 (Uk k) ∧ Uk k 0 = 1 ∧ Uk k ![0, 0, 1 / 2] = -1 := by
  refine ⟨periodic_Uk k, by simp [Uk, gMap, hMap], ?_⟩
  have ht : theta 0 = 0 := by
    simp only [theta, mul_zero, Real.cos_zero]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero]
  have hn : nhat k 0 0 = pauli 0 0 1 := by
    simp [nhat, nvecx, nvecy, nvecz, ht]
  let p := pauli 0 0 1
  let R (t : ℝ) : Mat :=
    (Real.cos t : ℂ) • 1 + (I * Real.sin t) • p
  have E : Uk k ![0, 0, 1 / 2] = R (π * (1 / 2)) * R (π * (1 / 2)) := by
    have h : nhat k (![0, 0, 1 / 2] 0) (![0, 0, 1 / 2] 1) = p := hn
    rw [Uk, gMap, hMap, h]
    rfl
  rw [E, mul_one_div]
  have hR : R (π / 2) = I • p := by
    unfold R
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [hR, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I]
  simp [p, pauli_sq]

/-- At these Pauli triples the extra algebraic term in the mixed rule is nonzero. -/
theorem mixed_term :
    let X : Form Mat := (pauli 1 0 0, pauli 0 1 0, pauli 0 0 1)
    let Y : Form Mat := I • (pauli 1 0 0, (0 : Mat), (0 : Mat))
    2 * pair (traceCLM 2) (Y + Y) (wedge X X) = -16 := by
  intro X Y
  have h : pair (traceCLM 2) (pauli 1 0 0, 0, 0) (wedge X X) = 4 * I := by
    simp only [X, pair, wedge, zero_mul, map_zero, add_zero]
    rw [traceCLM_apply, pauli_triple]
    norm_num
  rw [pair_add_left, show Y = I • (pauli 1 0 0, (0 : Mat), (0 : Mat)) from rfl,
    pair_smul_left, h]
  linear_combination 16 * Complex.I_sq

/-- The ordered product gives winding and functional shift −1 on the unit cube. -/
theorem signed_product :
    let U := fun v => Uk 2 v * Uk (-3) v
    let A : Fin 3 → Space → Mat := fun i _ =>
      ![pauli 1 0 0, pauli 0 1 0, pauli 0 0 1] i
    winding (traceCLM 2) U 0 1 = -1 ∧
      csFunctional (traceCLM 2) (gauge I U A) 0 1 - csFunctional (traceCLM 2) A 0 1 = -1 := by
  intro U A
  have smooth (k : ℤ) : ContDiff ℝ 2 (Uk k) :=
    (contDiff_Uk k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have unit (k : ℤ) (x : Space) := isUnit_of_su (Uk_su k x)
  have hp : Periodic3 U := by
    intro i x
    simp only [U, periodic_Uk 2 i x, periodic_Uk (-3) i x]
  have hw : winding (traceCLM 2) U 0 1 = -1 := by
    unfold U
    rw [winding_mul _ (traceCLM_comm 2) (smooth 2) (smooth (-3)) (unit 2) (unit (-3))
      (periodic_Uk 2) (periodic_Uk (-3)), winding_Uk, winding_Uk]
    norm_num
  refine ⟨hw, ?_⟩
  rw [csFunctional_gauge_periodic _ (traceCLM_comm 2) ((smooth 2).mul (smooth (-3)))
    (fun x => (unit 2 x).mul (unit (-3) x)) hp
    (A := A) (fun _ => contDiff_const) (fun _ _ _ => rfl)]
  exact hw

end LeanHEP.Topics.StrongCP.Audits.R001_152
