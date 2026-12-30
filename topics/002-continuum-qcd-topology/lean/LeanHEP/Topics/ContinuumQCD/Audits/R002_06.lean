import LeanHEP.Topics.ContinuumQCD.Extensions.T002_06

/-!
# Two cofinal paths for the same rational array

The sample path gives the limit 1/3. Taking both coordinates equal to its
second coordinate gives 1/2 at every index. Both paths satisfy the four
coordinate conditions extracted from the upstream path.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_06

open Filter Topology
open Extensions.T002_06

/-- The zero row includes the origin, the unique zero of the denominator. -/
theorem rationalArray_zero_row (m k : ℕ) :
    rationalArray 0 k = 0 ∧ ((m : ℝ) + (k : ℝ) = 0 ↔ m = 0 ∧ k = 0) := by
  constructor
  · simp [rationalArray]
  · exact_mod_cast (Nat.add_eq_zero_iff : m + k = 0 ↔ m = 0 ∧ k = 0)

/-- Both coordinates run through the even integers starting at four. -/
def evenDiagonal : CofinalCoordinates where
  u := samplePath.v
  v := samplePath.v
  strictMono_u := by
    intro i j hij
    change 2 * (i + 2) < 2 * (j + 2)
    omega
  tendsto_v := samplePath.tendsto_v
  even_v := samplePath.even_v
  four_le_v := samplePath.four_le_v

theorem rationalArray_evenDiagonal (i : ℕ) :
    rationalArray (evenDiagonal.u i) (evenDiagonal.v i) = (1 : ℝ) / 2 := by
  let n := samplePath.v i
  have hn : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide : 0 < 4) (samplePath.four_le_v i))
  change (n : ℝ) / (n + n) = 1 / 2
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  ring

/-- The different path limits exclude every candidate for a product-filter limit. -/
theorem rationalArray_no_joint_limit :
    ¬ ∃ a : ℝ, Tendsto (fun p : ℕ × ℕ => rationalArray p.1 p.2)
      (atTop ×ˢ atTop) (𝓝 a) := by
  rintro ⟨a, ha⟩
  have hsample := (joint_tendsto_imp_path_and_commute ha).1
    samplePath.tendsto_u samplePath.tendsto_v
  have hdiag := (joint_tendsto_imp_path_and_commute ha).1
    evenDiagonal.tendsto_u evenDiagonal.tendsto_v
  have hhalf : Tendsto (fun i => rationalArray (evenDiagonal.u i) (evenDiagonal.v i))
      atTop (𝓝 ((1 : ℝ) / 2)) := by
    simp only [rationalArray_evenDiagonal]
    exact tendsto_const_nhds
  have hthird := tendsto_nhds_unique rationalArray_tendsto_samplePath hsample
  have heq := hthird.trans (tendsto_nhds_unique hdiag hhalf)
  norm_num at heq

/-- The four upstream clauses defining the coordinate conditions used in this audit. -/
def reviewSources : LeanProvenance where
  localDecl := ``rationalArray_no_joint_limit
  sources := [
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path.uv },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path.infinite },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path.even },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path.atLeast }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_06
