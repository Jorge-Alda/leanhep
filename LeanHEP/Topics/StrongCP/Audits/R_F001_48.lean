/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_48

/-!
# One coefficient for two exterior points (R-F001-48)

F001-48 concerns the denominators of finite tests motivated by Ai:2024cnp
(EQ-10, cpconservation.tex L606–613). With n = 1, the three consecutive
values 1, −1, 2 make different coefficients fail at −1 and 0. Adjacent
zeros also let us test both kinds of constant denominator on the same
nonzero weight. We impose no cancellation hypothesis on this weight.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_48

open LeanHEP.Topics.StrongCP.ClusterCancellation

noncomputable section

def weight (k : ℤ) : ℂ :=
  if k = -1 then 1 else if k = 0 then -1 else if k = 1 then 2 else 0

def inside (c : ℂ) : ℤ →₀ ℂ := Finsupp.single 0 c + Finsupp.single 1 1

def outside (m : ℤ) : ℤ →₀ ℂ := Finsupp.single m 1

def den (c : ℂ) (m : ℤ) : ℂ := clusterDen weight (inside c) (outside m)

def num (c : ℂ) (m : ℤ) : ℂ :=
  clusterNum weight (inside c) (outside m) (fun k => if k = 0 then 1 else 0)

lemma den_eq (c : ℂ) (m : ℤ) : den c m = c * weight m + weight (1 + m) :=
  clusterDen_two_point weight c 1 m

lemma num_eq (c : ℂ) (m : ℤ) : num c m = c * weight m :=
  clusterNum_two_point_delta0 weight c one_ne_zero m

/-- Neither 1 nor 2 works simultaneously. The two roots are distinct. -/
theorem two_excluded_coefficients (c : ℂ) :
    den c (-1) ≠ 0 ∧ den c 0 ≠ 0 ↔ c ≠ 1 ∧ c ≠ 2 := by
  have h₁ : den c (-1) = c - 1 := by norm_num [den_eq, weight, sub_eq_add_neg]
  have h₂ : den c 0 = 2 - c := by
    norm_num [den_eq, weight]
    ring
  rw [h₁, h₂, sub_ne_zero, sub_ne_zero, ne_comm (a := (2 : ℂ))]

/-- At c = 1 the numerator survives a zero denominator. At c = 3 both
denominators are nonzero, but the quotients are 3/2 and 3. -/
theorem admissibility_is_weaker_than_cancellation :
    (den 1 (-1) = 0 ∧ num 1 (-1) = 1) ∧
    (den 3 (-1) ≠ 0 ∧ den 3 0 ≠ 0) ∧
    num 3 (-1) / den 3 (-1) ≠ num 3 0 / den 3 0 := by
  norm_num [den_eq, num_eq, weight]

/-- Feed just the admissible pair to the cancellation predicate. This
failure cannot be an artifact of totalized division. -/
theorem weight_not_cancellable : ¬ FiniteClusterCancellable weight := by
  intro h
  obtain ⟨_, ⟨h₁, h₂⟩, hne⟩ := admissibility_is_weaker_than_cancellation
  exact hne (h (inside 3) (outside (-1)) (outside 0)
    (fun k => if k = 0 then 1 else 0) h₁ h₂)

/-- The two flat probes have the same zero slope and opposite outcomes. -/
theorem constant_denominators (c : ℂ) : den c (-2) = 1 ∧ den c 2 = 0 := by
  norm_num [den_eq, weight]

/-- Instantiate both directions of the reviewed criterion. Keep the second
point fixed and move the first from a nonzero constant to an identically
zero denominator. -/
theorem mixed_pair :
    (∃ c : ℂ, c ≠ 0 ∧ den c (-2) ≠ 0 ∧ den c 0 ≠ 0) ∧
    ¬ (∃ c : ℂ, c ≠ 0 ∧ den c 2 ≠ 0 ∧ den c 0 ≠ 0) := by
  unfold den inside outside
  rw [exists_two_point_dens_ne_zero_iff, exists_two_point_dens_ne_zero_iff]
  norm_num [weight]

/-- The denominator formula includes n = 0, even when the two local
sites coincide. The separate numerator lemma requires distinct sites. -/
theorem coincident_sites (f : ℤ → ℂ) (c : ℂ) (m : ℤ) :
    clusterDen f (Finsupp.single 0 c + Finsupp.single 0 1) (outside m) =
      (c + 1) * f m := by
  rw [outside, clusterDen_two_point, zero_add, add_mul, one_mul]

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_48
