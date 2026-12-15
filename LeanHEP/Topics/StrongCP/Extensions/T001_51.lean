/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_39
import LeanHEP.Topics.StrongCP.Extensions.T001_41
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic

/-!
# Local and smeared Gauss constraints in a finite boundary model

Follow-up to `T001-39` and `T001-41` for `Ai:2024vfa` (`EQ-15`, `EQ-16`, `CLAIM-03`,
`LIMIT-05`, `torus.tex` lines 596–620).

We model a finite oriented graph with explicit interior and boundary vertices,
endomorphism-valued edge data (`E`, `B` : `Edge → Module.End 𝕜 V`), and scalar vertex
smearings (`Ω : Vertex → 𝕜`). In this finite setting we prove:
1. The discrete integration-by-parts identity with explicit orientations and boundary
   sign matching `Ai:2024vfa#EQ-16` and `T001-39`'s `Q = G - S` convention:
   `smearedCharge G F Ω = bulkCharge G F Ω - boundaryFlux G F Ω`.
2. Exact equality between the joint kernel of boundary-vanishing smeared charges
   (`Ai:2024vfa#LIMIT-05`) and the joint kernel of local interior divergences, proving
   the converse via interior point smearings.
3. Under an explicit interior magnetic-divergence hypothesis (`∀ v, ¬ G.isBoundary v →
   div G B v = 0`), the smeared Gauss charge built from `-E + c • B` has the exact same
   boundary-vanishing kernel as the local interior electric divergence (`Ai:2024vfa#EQ-15`).
4. Invariance of the local interior constraint kernel under commuting algebraic
   evolutions (`T001-39`) and complex Banach-space operator exponentials (`T001-41`).
5. A concrete 3-vertex, 2-edge graph example with unrestricted boundary data showing
   both kernel mismatch (an interior-divergence-free state is not annihilated by an
   unrestricted smeared charge) and failure of local-kernel invariance even when a
   nonzero unrestricted smeared charge commutes with `H`.

Continuum field-operator domains, continuum Gauss's law, and the Noether derivation of
`[H, Q(Ω)] = 0` are kept strictly separate.

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.GaussLaw.FiniteBoundary

open scoped BigOperators

/-- A finite oriented graph with an explicit boundary predicate on vertices.
Each edge `e` is oriented from `src e` to `dst e`. -/
structure OrientedGraph (Vertex Edge : Type*) where
  src : Edge → Vertex
  dst : Edge → Vertex
  isBoundary : Vertex → Prop

section Algebraic

variable {𝕜 V Vertex Edge : Type*}
variable [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
variable [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex]

/-- A scalar vertex smearing vanishes on the boundary (`Ai:2024vfa#LIMIT-05`). -/
def VanishesOnBoundary (G : OrientedGraph Vertex Edge) (Ω : Vertex → 𝕜) : Prop :=
  ∀ v, G.isBoundary v → Ω v = 0

/-- Discrete gradient (coboundary) of a scalar smearing `Ω` along an oriented edge
`src e → dst e`. -/
def grad (G : OrientedGraph Vertex Edge) (Ω : Vertex → 𝕜) (e : Edge) : 𝕜 :=
  Ω (G.dst e) - Ω (G.src e)

/-- Discrete outgoing divergence of endomorphism-valued edge data `F` at vertex `v`:
sum of outgoing edge operators minus sum of incoming edge operators. -/
def div (G : OrientedGraph Vertex Edge) (F : Edge → Module.End 𝕜 V) (v : Vertex) :
    Module.End 𝕜 V :=
  (∑ e : Edge, if G.src e = v then F e else 0) -
    (∑ e : Edge, if G.dst e = v then F e else 0)

/-- Outward flux of edge data `F` into vertex `v`: incoming edges minus outgoing edges,
equal to `-div G F v`. -/
def outwardFlux (G : OrientedGraph Vertex Edge) (F : Edge → Module.End 𝕜 V) (v : Vertex) :
    Module.End 𝕜 V :=
  (∑ e : Edge, if G.dst e = v then F e else 0) -
    (∑ e : Edge, if G.src e = v then F e else 0)

omit [Fintype Vertex] in
theorem outwardFlux_eq_neg_div (G : OrientedGraph Vertex Edge) (F : Edge → Module.End 𝕜 V)
    (v : Vertex) : outwardFlux G F v = -div G F v := by
  simp [outwardFlux, div, neg_sub]

omit [Fintype Vertex] in
theorem div_sub (G : OrientedGraph Vertex Edge) (F₁ F₂ : Edge → Module.End 𝕜 V) (v : Vertex) :
    div G (fun e => F₁ e - F₂ e) v = div G F₁ v - div G F₂ v := by
  have h1 :
      (∑ e : Edge, if G.src e = v then F₁ e - F₂ e else 0) =
        (∑ e : Edge, if G.src e = v then F₁ e else 0) -
          (∑ e : Edge, if G.src e = v then F₂ e else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  have h2 :
      (∑ e : Edge, if G.dst e = v then F₁ e - F₂ e else 0) =
        (∑ e : Edge, if G.dst e = v then F₁ e else 0) -
          (∑ e : Edge, if G.dst e = v then F₂ e else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  simp only [div, h1, h2]
  abel

omit [Fintype Vertex] in
theorem div_smul (G : OrientedGraph Vertex Edge) (c : 𝕜) (F : Edge → Module.End 𝕜 V)
    (v : Vertex) : div G (fun e => c • F e) v = c • div G F v := by
  have h1 :
      (∑ e : Edge, if G.src e = v then c • F e else 0) =
        c • (∑ e : Edge, if G.src e = v then F e else 0) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  have h2 :
      (∑ e : Edge, if G.dst e = v then c • F e else 0) =
        c • (∑ e : Edge, if G.dst e = v then F e else 0) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> simp
  simp only [div, h1, h2, smul_sub]

/-- Smeared edge pairing `∑ e, (grad Ω e) • (-F e)`, matching the sign convention of
`Ai:2024vfa#EQ-16` with `F = E - c • B` so `-F = -E + c • B`. -/
def smearedCharge (G : OrientedGraph Vertex Edge) (F : Edge → Module.End 𝕜 V)
    (Ω : Vertex → 𝕜) : Module.End 𝕜 V :=
  ∑ e : Edge, (grad G Ω e) • (-F e)

/-- Bulk divergence sum over interior vertices (`¬ G.isBoundary v`). -/
def bulkCharge (G : OrientedGraph Vertex Edge) [DecidablePred G.isBoundary]
    (F : Edge → Module.End 𝕜 V) (Ω : Vertex → 𝕜) : Module.End 𝕜 V :=
  ∑ v : Vertex, if G.isBoundary v then 0 else Ω v • div G F v

/-- Boundary outward-flux sum over boundary vertices (`G.isBoundary v`). -/
def boundaryFlux (G : OrientedGraph Vertex Edge) [DecidablePred G.isBoundary]
    (F : Edge → Module.End 𝕜 V) (Ω : Vertex → 𝕜) : Module.End 𝕜 V :=
  ∑ v : Vertex, if G.isBoundary v then Ω v • outwardFlux G F v else 0

/-- Helper: re-indexing a vertex-weighted edge sum by the endpoint vertex. -/
theorem sum_endpoint_smul (p : Edge → Vertex) (Ω : Vertex → 𝕜)
    (F : Edge → Module.End 𝕜 V) :
    (∑ e : Edge, Ω (p e) • F e) =
      ∑ v : Vertex, Ω v • (∑ e : Edge, if p e = v then F e else 0) := by
  have hinner : ∀ e : Edge,
      Ω (p e) • F e = ∑ v : Vertex, if p e = v then Ω v • F e else 0 := by
    intro e
    simp
  calc
    (∑ e : Edge, Ω (p e) • F e)
        = ∑ e : Edge, ∑ v : Vertex, if p e = v then Ω v • F e else 0 :=
          Finset.sum_congr rfl fun e _ => hinner e
    _ = ∑ v : Vertex, ∑ e : Edge, if p e = v then Ω v • F e else 0 :=
          Finset.sum_comm
    _ = ∑ v : Vertex, Ω v • (∑ e : Edge, if p e = v then F e else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp

/-- Full discrete summation-by-parts identity on all vertices before splitting into
interior and boundary contributions. -/
theorem smearedCharge_eq_sum_div (G : OrientedGraph Vertex Edge)
    (F : Edge → Module.End 𝕜 V) (Ω : Vertex → 𝕜) :
    smearedCharge G F Ω = ∑ v : Vertex, Ω v • div G F v := by
  have hgrad : ∀ e : Edge, (grad G Ω e) • (-F e) = Ω (G.src e) • F e - Ω (G.dst e) • F e := by
    intro e
    simp only [grad, sub_smul, smul_neg, neg_sub]
  calc
    smearedCharge G F Ω
        = ∑ e : Edge, (Ω (G.src e) • F e - Ω (G.dst e) • F e) :=
          Finset.sum_congr rfl fun e _ => hgrad e
    _ = (∑ e : Edge, Ω (G.src e) • F e) - (∑ e : Edge, Ω (G.dst e) • F e) :=
          Finset.sum_sub_distrib _ _
    _ = (∑ v : Vertex, Ω v • (∑ e : Edge, if G.src e = v then F e else 0)) -
          (∑ v : Vertex, Ω v • (∑ e : Edge, if G.dst e = v then F e else 0)) := by
          rw [sum_endpoint_smul G.src, sum_endpoint_smul G.dst]
    _ = ∑ v : Vertex, Ω v • div G F v := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [div, smul_sub]

/-- **Discrete integration by parts** (`Ai:2024vfa#EQ-16`) with explicit edge orientations
and boundary sign `Q(Ω) = bulkCharge(Ω) - boundaryFlux(Ω)`. -/
theorem smearedCharge_eq_bulk_sub_boundary (G : OrientedGraph Vertex Edge)
    [DecidablePred G.isBoundary] (F : Edge → Module.End 𝕜 V) (Ω : Vertex → 𝕜) :
    smearedCharge G F Ω = bulkCharge G F Ω - boundaryFlux G F Ω := by
  rw [smearedCharge_eq_sum_div, bulkCharge, boundaryFlux, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hb : G.isBoundary v
  · simp [hb, outwardFlux_eq_neg_div, smul_neg]
  · simp [hb]

/-- Specialized discrete integration by parts for `F = E - c • B`, matching the exact
structure of `Ai:2024vfa#EQ-16` with `c = g² θ / (8π²)`. -/
theorem smearedGaussCharge_eq_bulk_sub_boundary (G : OrientedGraph Vertex Edge)
    [DecidablePred G.isBoundary] (E B : Edge → Module.End 𝕜 V) (c : 𝕜) (Ω : Vertex → 𝕜) :
    smearedCharge G (fun e => E e - c • B e) Ω =
      (∑ v : Vertex, if G.isBoundary v then 0 else Ω v • (div G E v - c • div G B v)) -
        boundaryFlux G (fun e => E e - c • B e) Ω := by
  rw [smearedCharge_eq_bulk_sub_boundary]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hb : G.isBoundary v
  · simp [hb]
  · simp [hb, div_sub, div_smul]

/-- Under `Ai:2024vfa#LIMIT-05` (`Ω = 0` on the boundary), the boundary flux vanishes. -/
theorem boundaryFlux_eq_zero_of_vanishes (G : OrientedGraph Vertex Edge)
    [DecidablePred G.isBoundary] (F : Edge → Module.End 𝕜 V) {Ω : Vertex → 𝕜}
    (hΩ : VanishesOnBoundary G Ω) : boundaryFlux G F Ω = 0 := by
  unfold boundaryFlux
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hb : G.isBoundary v
  · simp [hb, hΩ v hb]
  · simp [hb]

/-- For boundary-vanishing smearings, the smeared charge equals the bulk divergence sum. -/
theorem smearedCharge_eq_bulk_of_vanishes (G : OrientedGraph Vertex Edge)
    [DecidablePred G.isBoundary] (F : Edge → Module.End 𝕜 V) {Ω : Vertex → 𝕜}
    (hΩ : VanishesOnBoundary G Ω) : smearedCharge G F Ω = bulkCharge G F Ω := by
  rw [smearedCharge_eq_bulk_sub_boundary, boundaryFlux_eq_zero_of_vanishes G F hΩ, sub_zero]

/-- Point smearing (Kronecker delta) supported at a single vertex `v₀`. -/
def pointSmearing (v₀ : Vertex) : Vertex → 𝕜 :=
  fun v => if v = v₀ then (1 : 𝕜) else 0

omit [Fintype Vertex] [Fintype Edge] in
theorem pointSmearing_vanishesOnBoundary (G : OrientedGraph Vertex Edge) {v₀ : Vertex}
    (hv₀ : ¬ G.isBoundary v₀) : VanishesOnBoundary G (pointSmearing (𝕜 := 𝕜) v₀) := by
  intro v hb
  have hne : v ≠ v₀ := fun h => hv₀ (h ▸ hb)
  simp [pointSmearing, hne]

/-- Evaluating the smeared charge on an interior point smearing recovers the exact local
divergence operator at that vertex. -/
theorem smearedCharge_pointSmearing (G : OrientedGraph Vertex Edge)
    (F : Edge → Module.End 𝕜 V) (v₀ : Vertex) :
    smearedCharge G F (pointSmearing (𝕜 := 𝕜) v₀) = div G F v₀ := by
  rw [smearedCharge_eq_sum_div]
  simp [pointSmearing]

/-- Joint kernel of local interior divergences `div G F v` (`v ∉ ∂V`). -/
def localInteriorKernel (G : OrientedGraph Vertex Edge) (F : Edge → Module.End 𝕜 V) :
    Submodule 𝕜 V :=
  jointKernel fun v : { v : Vertex // ¬ G.isBoundary v } => div G F v.1

/-- Joint kernel of all smeared charges whose smearing vanishes on the boundary
(`Ai:2024vfa#LIMIT-05`). -/
def smearedBoundaryVanishingKernel (G : OrientedGraph Vertex Edge)
    (F : Edge → Module.End 𝕜 V) : Submodule 𝕜 V :=
  jointKernel fun Ω : { Ω : Vertex → 𝕜 // VanishesOnBoundary G Ω } => smearedCharge G F Ω.1

/-- **Kernel equivalence (forward and converse):**
On a finite oriented graph, the joint kernel of boundary-vanishing smeared charges equals
the joint kernel of local interior divergences. The forward direction uses discrete IBP;
the converse tests against interior point smearings. -/
theorem smearedBoundaryVanishingKernel_eq_localInteriorKernel
    (G : OrientedGraph Vertex Edge) [DecidablePred G.isBoundary]
    (F : Edge → Module.End 𝕜 V) :
    smearedBoundaryVanishingKernel G F = localInteriorKernel G F := by
  apply le_antisymm
  · intro ψ hψ
    refine (Submodule.mem_iInf _).mpr fun ⟨v₀, hv₀⟩ => ?_
    have hpt := (Submodule.mem_iInf _).mp hψ
      ⟨pointSmearing (𝕜 := 𝕜) v₀, pointSmearing_vanishesOnBoundary G hv₀⟩
    simpa [LinearMap.mem_ker, smearedCharge_pointSmearing] using hpt
  · intro ψ hψ
    refine (Submodule.mem_iInf _).mpr fun ⟨Ω, hΩ⟩ => ?_
    change smearedCharge G F Ω ψ = 0
    rw [smearedCharge_eq_bulk_of_vanishes G F hΩ, bulkCharge, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hb : G.isBoundary v
    · simp [hb]
    · have hv : div G F v ψ = 0 :=
        LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hψ ⟨v, hb⟩)
      simp [hb, hv]

/-- **Magnetic divergence hypothesis (`D · B = 0` on interior vertices):**
Under interior magnetic divergence vanishing, the boundary-vanishing smeared Gauss
charge `Q_{E,B,c}(Ω)` has the exact same joint kernel as the local interior electric
Gauss constraint (`Ai:2024vfa#EQ-15`). -/
theorem smearedGaussKernel_eq_localElectricKernel
    (G : OrientedGraph Vertex Edge) [DecidablePred G.isBoundary]
    (E B : Edge → Module.End 𝕜 V) (c : 𝕜)
    (hB : ∀ v, ¬ G.isBoundary v → div G B v = 0) :
    smearedBoundaryVanishingKernel G (fun e => E e - c • B e) =
      localInteriorKernel G E := by
  rw [smearedBoundaryVanishingKernel_eq_localInteriorKernel]
  unfold localInteriorKernel jointKernel
  refine iInf_congr fun ⟨v, hv⟩ => ?_
  simp [div_sub, div_smul, hB v hv]

/-- **Algebraic evolution invariance (using `T001-39`):**
If `H` commutes with every boundary-vanishing smeared Gauss charge and `div B = 0` on
interior vertices, then `H` and every polynomial in `H` preserve the local interior
electric Gauss-law kernel. -/
theorem localElectricKernel_invariant_of_commute
    (G : OrientedGraph Vertex Edge) [DecidablePred G.isBoundary]
    (E B : Edge → Module.End 𝕜 V) (c : 𝕜) (H : Module.End 𝕜 V)
    (hB : ∀ v, ¬ G.isBoundary v → div G B v = 0)
    (hcomm : ∀ Ω : { Ω : Vertex → 𝕜 // VanishesOnBoundary G Ω },
      Commute H (smearedCharge G (fun e => E e - c • B e) Ω.1)) :
    localInteriorKernel G E ∈ H.invtSubmodule := by
  rw [← smearedGaussKernel_eq_localElectricKernel G E B c hB]
  exact jointKernel_invariant _ H hcomm

theorem localElectricKernel_polynomial_invariant_of_commute
    (G : OrientedGraph Vertex Edge) [DecidablePred G.isBoundary]
    (E B : Edge → Module.End 𝕜 V) (c : 𝕜) (H : Module.End 𝕜 V)
    (hB : ∀ v, ¬ G.isBoundary v → div G B v = 0)
    (hcomm : ∀ Ω : { Ω : Vertex → 𝕜 // VanishesOnBoundary G Ω },
      Commute H (smearedCharge G (fun e => E e - c • B e) Ω.1))
    (p : Polynomial 𝕜) :
    localInteriorKernel G E ∈ (Polynomial.aeval H p).invtSubmodule := by
  rw [← smearedGaussKernel_eq_localElectricKernel G E B c hB]
  exact jointKernel_polynomial_invariant _ H hcomm p

/-- For a supplied evolution family `U t`, commutation with all boundary-vanishing smeared
Gauss charges preserves `localInteriorKernel G E` via `T001-39`. -/
theorem localElectricKernel_evolution_invariant_of_commute {T : Type*}
    (G : OrientedGraph Vertex Edge) [DecidablePred G.isBoundary]
    (E B : Edge → Module.End 𝕜 V) (c : 𝕜) (U : T → Module.End 𝕜 V)
    (hB : ∀ v, ¬ G.isBoundary v → div G B v = 0)
    (hcomm : ∀ t (Ω : { Ω : Vertex → 𝕜 // VanishesOnBoundary G Ω }),
      Commute (U t) (smearedCharge G (fun e => E e - c • B e) Ω.1)) (t : T) :
    localInteriorKernel G E ∈ (U t).invtSubmodule := by
  rw [← smearedGaussKernel_eq_localElectricKernel G E B c hB]
  exact jointKernel_evolution_invariant _ U hcomm t

/-- For an arbitrary (not necessarily boundary-vanishing) smearing `Ω`, when `H` commutes
with the full smeared charge `smearedCharge G F Ω`, the bulk kernel is `H`-invariant iff
the boundary flux commutes with `H` on that bulk kernel (directly invoking `T001-39`). -/
theorem bulkCharge_kernel_invariant_iff
    (G : OrientedGraph Vertex Edge) [DecidablePred G.isBoundary]
    (F : Edge → Module.End 𝕜 V) (Ω : Vertex → 𝕜) (H : Module.End 𝕜 V)
    (hcomm : Commute H (smearedCharge G F Ω)) :
    LinearMap.ker (bulkCharge G F Ω) ∈ H.invtSubmodule ↔
      ∀ v ∈ LinearMap.ker (bulkCharge G F Ω),
        boundaryFlux G F Ω (H v) = H (boundaryFlux G F Ω v) := by
  rw [smearedCharge_eq_bulk_sub_boundary] at hcomm
  exact bulk_kernel_invariant_iff H (bulkCharge G F Ω) (boundaryFlux G F Ω) hcomm

end Algebraic

section BoundedEvolution

variable {V Vertex Edge : Type*}
variable [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable [Fintype Vertex] [Fintype Edge] [DecidableEq Vertex]

/-- Bounded-operator version of `smearedCharge` on a complex Banach space. -/
noncomputable def smearedChargeCLM (G : OrientedGraph Vertex Edge) (F : Edge → (V →L[ℂ] V))
    (Ω : Vertex → ℂ) : V →L[ℂ] V :=
  ∑ e : Edge, (grad G Ω e) • (-F e)

omit [CompleteSpace V] [Fintype Vertex] [DecidableEq Vertex] in
theorem smearedChargeCLM_toLinearMap (G : OrientedGraph Vertex Edge)
    (F : Edge → (V →L[ℂ] V)) (Ω : Vertex → ℂ) :
    (smearedChargeCLM G F Ω).toLinearMap =
      smearedCharge G (fun e => (F e).toLinearMap) Ω := by
  ext v
  simp [smearedChargeCLM, smearedCharge, LinearMap.sum_apply]

/-- **Banach-space exponential evolution invariance (using `T001-41`):**
If a bounded Hamiltonian `H : V →L[ℂ] V` commutes with every boundary-vanishing bounded
smeared Gauss charge and `div B = 0` on interior vertices, then `boundedEvolution H t`
maps the local interior electric Gauss-law kernel onto itself for all `t : ℝ`. -/
theorem boundedEvolution_map_localElectricKernel
    (G : OrientedGraph Vertex Edge) [DecidablePred G.isBoundary]
    (E B : Edge → (V →L[ℂ] V)) (c : ℂ) (H : V →L[ℂ] V)
    (hB : ∀ v, ¬ G.isBoundary v → div G (fun e => (B e).toLinearMap) v = 0)
    (hcomm : ∀ Ω : { Ω : Vertex → ℂ // VanishesOnBoundary G Ω },
      Commute H (smearedChargeCLM G (fun e => E e - c • B e) Ω.1))
    (t : ℝ) :
    (localInteriorKernel G (fun e => (E e).toLinearMap)).map
        (boundedEvolution H t).toLinearMap =
      localInteriorKernel G (fun e => (E e).toLinearMap) := by
  have hker :
      jointKernel (fun Ω : { Ω : Vertex → ℂ // VanishesOnBoundary G Ω } =>
          (smearedChargeCLM G (fun e => E e - c • B e) Ω.1).toLinearMap) =
        localInteriorKernel G (fun e => (E e).toLinearMap) := by
    have hfun :
        (fun Ω : { Ω : Vertex → ℂ // VanishesOnBoundary G Ω } =>
            (smearedChargeCLM G (fun e => E e - c • B e) Ω.1).toLinearMap) =
          (fun Ω : { Ω : Vertex → ℂ // VanishesOnBoundary G Ω } =>
            smearedCharge G (fun e => (E e).toLinearMap - c • (B e).toLinearMap) Ω.1) := by
      funext Ω
      rw [smearedChargeCLM_toLinearMap]
      rfl
    rw [hfun]
    exact smearedGaussKernel_eq_localElectricKernel G
      (fun e => (E e).toLinearMap) (fun e => (B e).toLinearMap) c hB
  rw [← hker]
  exact boundedEvolution_map_jointKernel H
    (fun Ω : { Ω : Vertex → ℂ // VanishesOnBoundary G Ω } =>
      smearedChargeCLM G (fun e => E e - c • B e) Ω.1)
    hcomm t

end BoundedEvolution

section UnrestrictedBoundaryExample

/-- A 3-vertex, 2-edge oriented graph: vertex `0` is interior, vertices `1` and `2` are
boundary, with edges `0 → 1` and `0 → 2`. -/
def starBoundaryGraph : OrientedGraph (Fin 3) (Fin 2) where
  src := fun _ => 0
  dst := fun e => if e = 0 then 1 else 2
  isBoundary := fun v => v ≠ 0

instance : DecidablePred starBoundaryGraph.isBoundary :=
  fun v => inferInstanceAs (Decidable (v ≠ 0))

/-- Unrestricted smearing on `starBoundaryGraph`: `Ω 0 = 1`, `Ω 1 = 0`, `Ω 2 = 1`, which
does NOT vanish on the boundary vertex `2`. -/
def unrestrictedSmearing : Fin 3 → ℂ
  | 0 => 1
  | 1 => 0
  | 2 => 1

/-- Coordinate swap Hamiltonian on `ℂ × ℂ`. -/
def exampleH : Module.End ℂ (ℂ × ℂ) :=
  (LinearEquiv.prodComm ℂ ℂ ℂ).toLinearMap

/-- First-coordinate projection `G : (x, y) ↦ (x, 0)`. -/
def exampleG : Module.End ℂ (ℂ × ℂ) :=
  (LinearMap.fst ℂ ℂ ℂ).prod 0

/-- Full charge `Q = 1 + swap`, commuting with `exampleH`. -/
def exampleQ : Module.End ℂ (ℂ × ℂ) :=
  1 + exampleH

/-- Electric edge data on `starBoundaryGraph`: `E 0 = Q`, `E 1 = G - Q`, so the local
interior divergence at vertex `0` is `div E 0 = E 0 + E 1 = G`. -/
def exampleE : Fin 2 → Module.End ℂ (ℂ × ℂ)
  | 0 => exampleQ
  | 1 => exampleG - exampleQ

theorem example_div_interior :
    div starBoundaryGraph exampleE 0 = exampleG := by
  ext <;>
    simp [div, starBoundaryGraph, exampleE, exampleG, exampleQ, exampleH, Fin.sum_univ_two]

theorem example_smearedCharge_unrestricted :
    smearedCharge starBoundaryGraph exampleE unrestrictedSmearing = exampleQ := by
  ext <;>
    simp [smearedCharge, grad, starBoundaryGraph, exampleE, unrestrictedSmearing,
      exampleQ, exampleH, Fin.sum_univ_two]

theorem example_bulkCharge_unrestricted :
    bulkCharge starBoundaryGraph exampleE unrestrictedSmearing = exampleG := by
  ext <;>
    simp [bulkCharge, div, starBoundaryGraph, exampleE, unrestrictedSmearing,
      exampleG, exampleQ, exampleH, Fin.sum_univ_two]

theorem example_boundaryFlux_unrestricted :
    boundaryFlux starBoundaryGraph exampleE unrestrictedSmearing = exampleG - exampleQ := by
  have h := smearedCharge_eq_bulk_sub_boundary starBoundaryGraph exampleE unrestrictedSmearing
  rw [example_smearedCharge_unrestricted, example_bulkCharge_unrestricted] at h
  exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h.symm).symm

/-- **Concrete unrestricted-boundary counterexample on `starBoundaryGraph`:**
With `unrestrictedSmearing` (`Ω 2 = 1 ≠ 0`, violating `Ai:2024vfa#LIMIT-05`):
1. `unrestrictedSmearing` fails `VanishesOnBoundary`;
2. `boundaryFlux ≠ 0` and `smearedCharge ≠ 0` with nontrivial kernel;
3. `exampleH` commutes with the full smeared charge `smearedCharge`;
4. The local interior kernel is NOT contained in `ker (smearedCharge)` (witness `(0, 1)`);
5. The local interior kernel is NOT invariant under `exampleH`. -/
theorem unrestricted_boundary_example :
    ¬ VanishesOnBoundary starBoundaryGraph unrestrictedSmearing ∧
    boundaryFlux starBoundaryGraph exampleE unrestrictedSmearing ≠ 0 ∧
    smearedCharge starBoundaryGraph exampleE unrestrictedSmearing ≠ 0 ∧
    LinearMap.ker (smearedCharge starBoundaryGraph exampleE unrestrictedSmearing) ≠ ⊥ ∧
    Commute exampleH (smearedCharge starBoundaryGraph exampleE unrestrictedSmearing) ∧
    ¬ (localInteriorKernel starBoundaryGraph exampleE ≤
        LinearMap.ker (smearedCharge starBoundaryGraph exampleE unrestrictedSmearing)) ∧
    localInteriorKernel starBoundaryGraph exampleE ∉ exampleH.invtSubmodule := by
  have hv_mem : ((0, 1) : ℂ × ℂ) ∈ localInteriorKernel starBoundaryGraph exampleE := by
    refine (Submodule.mem_iInf _).mpr fun ⟨v, hv⟩ => ?_
    have hv0 : v = 0 := by
      by_contra hne
      exact hv hne
    subst hv0
    change div starBoundaryGraph exampleE 0 (0, 1) = 0
    rw [example_div_interior]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hvan
    have h2 := hvan 2 (by decide)
    exact one_ne_zero h2
  · rw [example_boundaryFlux_unrestricted]
    intro h
    have hc := congrArg (fun f : Module.End ℂ (ℂ × ℂ) => (f (0, 1)).1) h
    change (0 : ℂ) - (0 + 1) = 0 at hc
    simp at hc
  · rw [example_smearedCharge_unrestricted]
    intro h
    have hc := congrArg (fun f : Module.End ℂ (ℂ × ℂ) => (f (0, 1)).1) h
    change (0 : ℂ) + 1 = 0 at hc
    simp at hc
  · rw [example_smearedCharge_unrestricted]
    intro h
    have hv : ((1, -1) : ℂ × ℂ) ∈ LinearMap.ker exampleQ := by
      change ((1 : ℂ) + -1, (-1 : ℂ) + 1) = (0, 0)
      simp
    rw [h, Submodule.mem_bot] at hv
    exact one_ne_zero (congrArg Prod.fst hv : (1 : ℂ) = 0)
  · rw [example_smearedCharge_unrestricted]
    exact (Commute.one_right exampleH).add_right (Commute.refl exampleH)
  · intro hle
    have hq := hle hv_mem
    rw [LinearMap.mem_ker, example_smearedCharge_unrestricted] at hq
    have hc : (0 : ℂ) + 1 = 0 := congrArg Prod.fst hq
    simp at hc
  · intro hinv
    have hHv := (exampleH.mem_invtSubmodule_iff_forall_mem_of_mem.mp hinv) _ hv_mem
    have h0 := (Submodule.mem_iInf _).mp hHv ⟨0, by simp [starBoundaryGraph]⟩
    change div starBoundaryGraph exampleE 0 (exampleH (0, 1)) = 0 at h0
    rw [example_div_interior] at h0
    have hc : (1 : ℂ) = 0 := congrArg Prod.fst h0
    exact one_ne_zero hc

end UnrestrictedBoundaryExample

/-- Source-linked provenance record for the discrete integration-by-parts and kernel
equivalence model of `Ai:2024vfa#EQ-16` / `EQ-15` / `CLAIM-03` / `LIMIT-05`. -/
def finiteBoundary_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.GaussLaw.FiniteBoundary.smearedGaussCharge_eq_bulk_sub_boundary"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 603
    lineEnd := 610
    latexLabel := some "Q:Omega"
  }
  validityLimits := ["Ai:2024vfa#LIMIT-05"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .medium⟩

end LeanHEP.Topics.StrongCP.GaussLaw.FiniteBoundary
