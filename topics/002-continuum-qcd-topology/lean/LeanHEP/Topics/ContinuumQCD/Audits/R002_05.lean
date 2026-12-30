/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_05

/-!
# Entry times for a compact ball of separated configurations

Consider two points with zero spatial coordinates and times zero and one.
The compact ball furnished by T002-05 at this configuration works for every
sequence converging to it. A sequence may first remain at a collision for
an arbitrary finite time. This gives a lower bound on its entry time into
every compact subset of the separated domain containing the limit.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_05

open Filter Set Topology
open YM (Points conf points position time)
open Extensions.T002_05 (exists_compact_closedBall_subset_conf zero_notMem_conf_of_two_le)

/-- The time coordinates distinguish the two points. -/
theorem separated_pair : points (fun j : Fin 2 => position 0 (j.val : ℝ)) ∈ conf 2 := by
  intro i j hij
  have ht := congrArg time hij
  change time (position 0 (i.val : ℝ)) = time (position 0 (j.val : ℝ)) at ht
  simp only [YM.time_position] at ht
  apply Fin.ext
  exact_mod_cast ht

/-- At one separated pair a single positive compact ball contains the tail of
every convergent path to the pair. For every proposed cutoff there is such a
path which still lies outside the separated domain at that index. -/
theorem no_common_entry_time :
    ∃ x : Points 2, x ∈ conf 2 ∧
      (∃ δ : ℝ, 0 < δ ∧ IsCompact (Metric.closedBall x δ) ∧
        Metric.closedBall x δ ⊆ conf 2 ∧
        ∀ q : ℕ → Points 2, Tendsto q atTop (𝓝 x) →
          ∀ᶠ i in atTop, q i ∈ Metric.closedBall x δ) ∧
      (∀ N : ℕ, ∃ q : ℕ → Points 2, Tendsto q atTop (𝓝 x) ∧
        (∀ i ≤ N, q i ∉ conf 2) ∧ ∀ i > N, q i = x) := by
  let x := points fun j : Fin 2 => position 0 (j.val : ℝ)
  have hx : x ∈ conf 2 := separated_pair
  obtain ⟨δ, hδ, hcompact, hsub, htail⟩ := exists_compact_closedBall_subset_conf hx
  refine ⟨x, hx, ⟨δ, hδ, hcompact, hsub, fun _ hq => htail hq⟩, ?_⟩
  intro N
  let q : ℕ → Points 2 := fun i => if i ≤ N then 0 else x
  have hlater : ∀ i > N, q i = x := fun i hi => if_neg (Nat.not_le_of_lt hi)
  have heq : q =ᶠ[atTop] fun _ => x :=
    (eventually_gt_atTop N).mono hlater
  refine ⟨q, tendsto_const_nhds.congr' heq.symm, ?_, hlater⟩
  intro i hi
  simpa only [q, if_pos hi] using (zero_notMem_conf_of_two_le (n := 2) le_rfl)

/-- A moving scalar evaluation with a nonzero error at each finite index.
The first position lies on the boundary of the interval. The error bound is
uniform in the position, and the evaluations converge to the interior value. -/
theorem scalar_moving_evaluation :
    let U := Ioo (0 : ℝ) 2
    let a : ℕ → ℝ := fun i => ((i : ℝ) + 1)⁻¹
    let z : ℕ → ℝ := fun i => 1 + a i
    let E : ℝ → ℕ → ℂ := fun y i => (y : ℂ) + (a i : ℂ)
    z 0 ∉ U ∧ Tendsto z atTop (𝓝 1) ∧
      (∀ i, E (z i) i ≠ (z i : ℂ)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y : ℝ, ‖E y i - (y : ℂ)‖ ≤ ε) ∧
      Tendsto (fun i => E (z i) i) atTop (𝓝 1) := by
  intro U a z E
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hpos (i : ℕ) : 0 < a i := by dsimp [a]; positivity
  have hz : Tendsto z atTop (𝓝 1) := by
    simpa only [z, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add ha
  have hbound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in atTop, ∀ y : ℝ, ‖E y i - (y : ℂ)‖ ≤ ε := by
    filter_upwards [ha.eventually (gt_mem_nhds hε)] with i hi y
    simpa [E, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos i)] using hi.le
  refine ⟨by norm_num [U, z, a], hz, ?_, hbound, ?_⟩
  · intro i heq
    have hzero : (a i : ℂ) = 0 := by simpa [E] using heq
    exact (hpos i).ne' (Complex.ofReal_eq_zero.mp hzero)
  · have hlim := Extensions.T002_05.tendsto_eval_of_uniform_on_compacts
      (U := U) (x₀ := (1 : ℝ)) (p := fun (_ : ℕ) (y : ℝ) => y) (E := E)
      isOpen_Ioo (by norm_num [U]) Complex.continuous_ofReal.continuousAt
      (fun _ _ _ ε hε => (hbound ε hε).mono fun _ hi y _ => hi y) hz
    simpa using hlim

def reviewSources : LeanProvenance where
  localDecl := ``no_common_entry_time
  sources := [
    { moduleName := `YM.Space.Configurations, declaration := ``YM.Points },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.conf },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.points },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.position },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.time },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.time_position }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_05
