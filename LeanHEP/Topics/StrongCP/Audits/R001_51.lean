/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_51

/-!
# Testing magnetic divergence independently of the boundary condition

Keep the same star, electric field and boundary-vanishing tests throughout.
Opposite magnetic edge operators cancel at the central vertex. Matching the
electric edges instead can remove the entire constraint at unit coupling.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_51

open LeanHEP.Topics.StrongCP.GaussLaw.FiniteBoundary

def balanced (e : Fin 2) : Module.End ℂ (ℂ × ℂ) :=
  if e = 0 then 1 else -1

theorem balanced_div (v : Fin 3) (hv : ¬ starBoundaryGraph.isBoundary v) :
    div starBoundaryGraph balanced v = 0 := by
  have hv0 : v = 0 := by
    by_contra h
    exact hv h
  subst v
  simp [div, balanced, starBoundaryGraph, Fin.sum_univ_two]

/-- A unit test at the first boundary vertex detects the incoming edge.
The bulk vanishes and the sign of the edge pairing is negative. -/
theorem boundary_sign :
    smearedCharge starBoundaryGraph balanced (pointSmearing 1) = -1 ∧
    boundaryFlux starBoundaryGraph balanced (pointSmearing 1) = 1 := by
  have hq : smearedCharge starBoundaryGraph balanced (pointSmearing 1) = -1 := by
    rw [smearedCharge_pointSmearing]
    simp [div, balanced, starBoundaryGraph]
  have hb : bulkCharge starBoundaryGraph balanced (pointSmearing 1) = 0 := by
    simp [bulkCharge, pointSmearing, starBoundaryGraph]
  have hi := smearedCharge_eq_bulk_sub_boundary starBoundaryGraph balanced
    (pointSmearing (𝕜 := ℂ) 1)
  rw [hq, hb, zero_sub] at hi
  exact ⟨hq, (neg_injective hi).symm⟩

/-- At every coupling the permitted tests cut out exactly the second axis. -/
theorem balanced_axis (c : ℂ) (z : ℂ × ℂ) :
    z ∈ smearedBoundaryVanishingKernel starBoundaryGraph
      (fun e => exampleE e - c • balanced e) ↔ z.1 = 0 := by
  rw [smearedGaussKernel_eq_localElectricKernel _ _ _ _ balanced_div]
  constructor
  · intro hz
    have h := (Submodule.mem_iInf _).mp hz ⟨0, by simp [starBoundaryGraph]⟩
    change div starBoundaryGraph exampleE 0 z = 0 at h
    rw [example_div_interior] at h
    exact congrArg Prod.fst h
  · intro hz
    refine (Submodule.mem_iInf _).mpr fun ⟨v, hv⟩ => ?_
    have hv0 : v = 0 := by
      by_contra h
      exact hv h
    subst v
    change div starBoundaryGraph exampleE 0 z = 0
    rw [example_div_interior]
    exact Prod.ext hz rfl

/-- With B = E and c = 1 every smeared charge vanishes, but the electric
divergence still detects (1,0) at the central vertex. -/
theorem unbalanced_field :
    ((1, 0) : ℂ × ℂ) ∈ smearedBoundaryVanishingKernel starBoundaryGraph
      (fun e => exampleE e - (1 : ℂ) • exampleE e) ∧
    ((1, 0) : ℂ × ℂ) ∉ localInteriorKernel starBoundaryGraph exampleE := by
  constructor
  · refine (Submodule.mem_iInf _).mpr fun ⟨Ω, _⟩ => ?_
    simp [smearedCharge]
  · intro h
    have h0 := (Submodule.mem_iInf _).mp h ⟨0, by simp [starBoundaryGraph]⟩
    change div starBoundaryGraph exampleE 0 (1, 0) = 0 at h0
    rw [example_div_interior] at h0
    exact one_ne_zero (congrArg Prod.fst h0 : (1 : ℂ) = 0)

end LeanHEP.Topics.StrongCP.Audits.R001_51
