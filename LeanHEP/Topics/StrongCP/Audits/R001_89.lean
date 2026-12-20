import LeanHEP.Topics.StrongCP.Extensions.T001_89

/-! # Review R001-89: the classical interval domains are nonempty and distinct

For every L > 0, two explicit polynomial states separate the Dirichlet and Neumann
domains characterized by `weakDomain_classical_endpoints`:

* the constant state 1 lies in the Neumann domain (`separated 1`). It lies in none of the
  Dirichlet (`separated (-1)`), Robin (`separated I`) and mixed (`mixedUnitary`) domains;
* the state x(L − x) lies in the Dirichlet domain but not in the Neumann domain.

So the four endpoint characterizations are not vacuous, and they do not collapse to one
another on smooth data.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_89

noncomputable section

open Set
open LeanHEP.Topics.StrongCP.BlochBoundary
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions
open LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet
open LeanHEP.Topics.StrongCP.BlochBoundary.ContinuousFloquet

variable {L : ℝ}

/-- Every smooth state lies in the boundary-independent space `IntervalH2`. -/
lemma intervalH2_value (hL : 0 < L) (u : State L) : IntervalH2 hL (value u) :=
  ⟨u, by simp [InH2Bloch, InH2BlochCoeff]⟩

/-- The constant state 1. -/
def one (L : ℝ) : State L := cubic L 1 0 0 0

/-- The state x(L − x) = L·x − x². -/
def bump (L : ℝ) : State L := cubic L 0 L (-1) 0

/-- The constant state satisfies the Neumann condition. It fails the Dirichlet, Robin
(U = i) and mixed conditions. -/
theorem one_domains (hL : 0 < L) :
    (∃ g, weak (separated 1 (by simp)) (value (one L), g)) ∧
    ¬ (∃ g, weak (separated (-1) (by simp)) (value (one L), g)) ∧
    ¬ (∃ g, weak (separated Complex.I (by simp)) (value (one L), g)) ∧
    ¬ (∃ g, weak mixedUnitary (value (one L), g)) := by
  obtain ⟨hD, hN, hR, hM⟩ :=
    weakDomain_classical_endpoints hL (intervalH2_value hL (one L)) (smoothC1Rep (one L))
  refine ⟨hN.mpr ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp [one, cubic]
  · have := (hD.mp h).1
    simp [one, cubic] at this
  · have := (hR.mp h).1
    simp [one, cubic] at this
  · have := (hM.mp h).1
    simp [one, cubic] at this

/-- The state x(L − x) satisfies the Dirichlet condition and fails the Neumann condition. -/
theorem bump_domains (hL : 0 < L) :
    (∃ g, weak (separated (-1) (by simp)) (value (bump L), g)) ∧
    ¬ (∃ g, weak (separated 1 (by simp)) (value (bump L), g)) := by
  obtain ⟨hD, hN, -, -⟩ :=
    weakDomain_classical_endpoints hL (intervalH2_value hL (bump L)) (smoothC1Rep (bump L))
  refine ⟨hD.mpr ?_, fun h => ?_⟩
  · constructor
    · simp [bump, cubic]
    · simp [bump, cubic]
      ring
  · have := (hN.mp h).1
    simp [bump, cubic] at this
    exact hL.ne' (by exact_mod_cast this)

end

end LeanHEP.Topics.StrongCP.Audits.R001_89
