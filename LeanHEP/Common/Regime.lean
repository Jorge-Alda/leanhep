/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Separation.Hausdorff

/-!
# Common Regime and Order-of-Limits Scaffolding

Topic-agnostic helpers for formalizing `hep-ph` arguments where conclusions depend on:
1. Explicit hypothesis bundles (representing physical assumptions and validity limits).
2. Sequential limit operations (`lim_{A} lim_{B}` vs `lim_{B} lim_{A}`) formulated via
   Mathlib's `Filter.Tendsto`.
-/

namespace LeanHEP

/--
`IteratedLimit f l₁ l₂ a` expresses that for eventually all `x` along `l₁`,
`y ↦ f x y` converges along `l₂` to some intermediate value `g x`, and `g` converges
along `l₁` to `a`.

This captures sequential limits such as taking volume `V → ∞` after or before a discrete
cutoff `N → ∞`, without assuming a globally defined limit function outside the regime.
-/
def IteratedLimit {α β γ : Type*} [TopologicalSpace γ]
    (f : α → β → γ) (l₁ : Filter α) (l₂ : Filter β) (a : γ) : Prop :=
  ∃ g : α → γ,
    (∀ᶠ x in l₁, Filter.Tendsto (fun y => f x y) l₂ (nhds (g x))) ∧
    Filter.Tendsto g l₁ (nhds a)

/--
Two sequential limits `lim_{l₁} lim_{l₂} f x y` and `lim_{l₂} lim_{l₁} f x y` commute
with common value `a`.
-/
def LimitsCommuteAt {α β γ : Type*} [TopologicalSpace γ]
    (f : α → β → γ) (l₁ : Filter α) (l₂ : Filter β) (a : γ) : Prop :=
  IteratedLimit f l₁ l₂ a ∧ IteratedLimit (fun y x => f x y) l₂ l₁ a

/--
Two sequential limits both exist, taking distinct values `a₁₂ ≠ a₂₁`.
Useful for certifying non-commutativity of limits in physical or toy models.
-/
def LimitsDisagree {α β γ : Type*} [TopologicalSpace γ]
    (f : α → β → γ) (l₁ : Filter α) (l₂ : Filter β) : Prop :=
  ∃ a₁₂ a₂₁ : γ, a₁₂ ≠ a₂₁ ∧
    IteratedLimit f l₁ l₂ a₁₂ ∧
    IteratedLimit (fun y x => f x y) l₂ l₁ a₂₁

theorem limitsDisagree_not_commute_same {α β γ : Type*} [TopologicalSpace γ] [T2Space γ]
    {f : α → β → γ} {l₁ : Filter α} {l₂ : Filter β}
    [l₁.NeBot] [l₂.NeBot]
    (h : LimitsDisagree f l₁ l₂) :
    ¬ ∃ a : γ, LimitsCommuteAt f l₁ l₂ a := by
  rcases h with ⟨a₁₂, a₂₁, hne, ⟨g₁, hg₁, hlim₁⟩, ⟨g₂, hg₂, hlim₂⟩⟩
  rintro ⟨a, ⟨g₁', hg₁', hlim₁'⟩, ⟨g₂', hg₂', hlim₂'⟩⟩
  have h1 : g₁ =ᶠ[l₁] g₁' := by
    filter_upwards [hg₁, hg₁'] with x hx hx'
    exact tendsto_nhds_unique hx hx'
  have ha₁₂ : a₁₂ = a := tendsto_nhds_unique hlim₁ (hlim₁'.congr' h1.symm)
  have h2 : g₂ =ᶠ[l₂] g₂' := by
    filter_upwards [hg₂, hg₂'] with y hy hy'
    exact tendsto_nhds_unique hy hy'
  have ha₂₁ : a₂₁ = a := tendsto_nhds_unique hlim₂ (hlim₂'.congr' h2.symm)
  exact hne (ha₁₂.trans ha₂₁.symm)

end LeanHEP
