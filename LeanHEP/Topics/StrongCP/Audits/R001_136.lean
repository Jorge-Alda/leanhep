import LeanHEP.Topics.StrongCP.Extensions.T001_136

/-!
# One edge with three link values

The kernel has zero diagonal and unit entries off the diagonal. Its square is strictly
positive. Fixing both endpoints changes the projector but leaves the limiting ratio
unchanged. At the first power the full projected trace is two and the denominator is zero.
-/

open Matrix Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_123
open LeanHEP.Topics.StrongCP.Extensions.T001_136

noncomputable section
namespace LeanHEP.Topics.StrongCP.Audits.R001_136

abbrev G := Multiplicative (ZMod 3)
abbrev X := Unit → G

theorem card_links : Fintype.card X = 3 := by
  simp [X, G, Fintype.card_multiplicative, ZMod.card]

def step : Matrix X X ℝ := Matrix.of fun x y => if x = y then 0 else 1

def kernel : Matrix X X ℂ := step.map Complex.ofRealHom

/-- A third link value gives a positive summand even when the endpoints differ. -/
theorem square_pos (x y : X) : 0 < (step ^ 2) x y := by
  have hcard : ({x, y} : Finset X).card < (Finset.univ : Finset X).card := by
    refine lt_of_le_of_lt (Finset.card_insert_le x {y}) ?_
    rw [Finset.card_singleton, Finset.card_univ, card_links]
    decide
  obtain ⟨z, hz, h⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  rw [pow_two, Matrix.mul_apply]
  apply Finset.sum_pos'
  · intro i _
    simp only [step, Matrix.of_apply]
    split_ifs <;> norm_num
  · exact ⟨z, hz, by simp [step, Ne.symm h.1, h.2]⟩

theorem first_power :
    (edgeProj G ∅ * kernel).trace = 2 ∧ kernel.trace = 0 ∧
      traceRatio (edgeProj G ∅) kernel 1 = 0 := by
  have hz : kernel.trace = 0 := by simp [Matrix.trace, kernel, step]
  refine ⟨?_, hz, by simp [traceRatio, hz]⟩
  have hd (x : X) : (edgeProj G ∅ * kernel) x x = 2 / 3 := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ z : X, ((1 : ℂ) / 3 - if z = x then 1 / 3 else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [edgeProj_free G Set.empty_ne_univ]
        by_cases h : z = x <;>
          simp [kernel, step, h, G, Fintype.card_multiplicative, ZMod.card, one_div]
      _ = 2 / 3 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_links]
        norm_num
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hd, Finset.sum_const, Finset.card_univ, card_links]
  norm_num

theorem distinct_projectors_same_limit :
    edgeProj G Set.univ ≠ edgeProj G ∅ ∧
      Tendsto (traceRatio (edgeProj G ∅) kernel) atTop (𝓝 1) ∧
      Tendsto (traceRatio (edgeProj G Set.univ) kernel) atTop (𝓝 1) := by
  constructor
  · have h := edge_check G (Finset.univ : Finset Bool)
    rw [Finset.coe_univ] at h
    intro he
    have hf := h.mp he
    norm_num [G, Fintype.card_multiplicative, ZMod.card] at hf
  rw [edgeProj_eq, edgeProj_eq, interiorProj_empty]
  apply graph_limit _ _ _ step _ _ (k := 2) (by decide) square_pos
  · ext x y
    simp [step, eq_comm]
  · intro g x y
    simp [step]

end LeanHEP.Topics.StrongCP.Audits.R001_136
