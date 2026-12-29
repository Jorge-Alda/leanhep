/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Regime
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream

/-!
# T002-06: Does a single joint scaling path determine the two iterated limits?

Abstracts **only** the two cofinal natural-number index coordinates of a
`YM.Massive.Sequence.Path`—namely `C.N : ℕ → ℕ` and `fun i => (C.R i).val : ℕ → ℕ`—and
decides whether convergence of a bounded real array `f : ℕ → ℕ → ℝ` along that single
joint path determines the two iterated limits `LeanHEP.IteratedLimit f atTop atTop` and
`LeanHEP.IteratedLimit (fun k m => f m k) atTop atTop`.

- **Answer:** **No.** Convergence of a bounded real array along any single cofinal path
  `(u, v)` to a limit `L : ℝ` places no constraint on existence, equality, or values of
  either iterated limit.
- **Exact account of retained vs. omitted clauses:**
  - *Retained from `YM.Massive.Sequence.Path`:* only the four coordinate clauses on
    `(C.N, fun i => (C.R i).val)`: `Path.uv` (`StrictMono C.N`, which implies
    `Tendsto C.N atTop atTop`), `Path.infinite` (`Tendsto (fun i => (C.R i).val) atTop atTop`),
    `Path.even` (`∀ i, Even (C.R i).val`), and `Path.atLeast` (`∀ i, 4 ≤ (C.R i).val`).
  - *Omitted:* all remaining `Sequence.Path` clauses (`choices`, `initialStage`,
    `physical`, `normalized`, `separate`, `reference`, `compare`, `beta_min`, `size`,
    `near`, `runs`) and all `Fields.Scaling` clauses (`flavor`, `improper`, `charge`,
    `coverage`, `uniform`). No physical correlator is assigned to the abstract real array
    `f : ℕ → ℕ → ℝ`.
- **Countermodels & contrast:**
  1. *Universal path-surgery theorem:* For any cofinal pair `(u, v)` (including the
     extracted coordinates `CofinalCoordinates.ofPath hPath` of any `C : Sequence` with
     `hPath : C.Path βRef ε`), horizontal and vertical slices of the path graph are
     finite; hence overwriting any bounded array `g` by `L` on the path graph yields a
     bounded array identically equal to `L` along `(u, v)` with the exact same iterated
     limits in both orders as `g`. This produces four bounded arrays all equal to `L` on
     the path: commuting at `L`, commuting at any prescribed `c ≠ L`, disagreeing with
     any prescribed `a ≠ b`, and having no iterated limit in either order.
  2. *Non-piecewise rational countermodel:* On the concrete admissible path
     `u i = i`, `v i = 2 * (i + 2)` (strictly increasing `u`, even `v ≥ 4`), the bounded
     rational array `rationalArray m k := (m : ℝ) / ((m : ℝ) + (k : ℝ))` (with Lean's
     total division giving `0 / 0 = 0` at `(0, 0)`) has iterated limits `0` and `1`
     (`LimitsDisagree`), while converging along `(u, v)` to `1 / 3` (distinct from both
     `0` and `1`).
  3. *Sufficient positive contrast:* Joint convergence of `f` over the product filter
     `atTop ×ˢ atTop` forces the joint limit to equal the path limit `L`, and combined
     with eventual existence of both inner limits yields `LimitsCommuteAt f atTop atTop L`.

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/Massive/Target/Tower.lean`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_06

open Filter Set Topology
open LeanHEP
open YM.Massive

/-! ## 1. Cofinal-coordinate abstraction of `YM.Massive.Sequence.Path` -/

/-- Abstraction retaining only the four natural-number coordinate clauses of
`YM.Massive.Sequence.Path` (`uv`, `infinite`, `even`, `atLeast`), discarding all
coupling, window, normalization, spacing, and scaling-field clauses. -/
structure CofinalCoordinates where
  u : ℕ → ℕ
  v : ℕ → ℕ
  strictMono_u : StrictMono u
  tendsto_v : Tendsto v atTop atTop
  even_v : ∀ i : ℕ, Even (v i)
  four_le_v : ∀ i : ℕ, 4 ≤ v i

/-- Strict monotonicity of `u : ℕ → ℕ` implies cofinality `Tendsto u atTop atTop`. -/
theorem CofinalCoordinates.tendsto_u (p : CofinalCoordinates) :
    Tendsto p.u atTop atTop :=
  p.strictMono_u.tendsto_atTop

/-- Extract the two cofinal natural-number coordinates `(C.N, fun i => (C.R i).val)`
from any `YM.Massive.Sequence` satisfying `C.Path βRef ε`. -/
def CofinalCoordinates.ofPath {C : Sequence} {βRef ε : ℝ} (hPath : C.Path βRef ε) :
    CofinalCoordinates where
  u := C.N
  v := fun i => (C.R i).val
  strictMono_u := hPath.uv
  tendsto_v := hPath.infinite
  even_v := hPath.even
  four_le_v := hPath.atLeast

/-- Uniform boundedness predicate on a real array `f : ℕ → ℕ → ℝ`. -/
def BoundedArray (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∀ m k : ℕ, |f m k| ≤ B

/-! ## 2. Path graph slice finiteness and path surgery invariance -/

/-- Image (graph) of the joint index path `i ↦ (u i, v i)` in `ℕ × ℕ`. -/
def pathGraph (u v : ℕ → ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ i : ℕ, u i = p.1 ∧ v i = p.2}

/-- Every horizontal slice of `pathGraph u v` at fixed `m : ℕ` is eventually empty
whenever `u` tends to `atTop`. -/
theorem eventually_notMem_pathGraph_right {u v : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (m : ℕ) :
    ∀ᶠ k in atTop, (m, k) ∉ pathGraph u v := by
  rcases Filter.eventually_atTop.mp (hu.eventually_ge_atTop (m + 1)) with ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨(Finset.range N).sup v + 1, fun k hk ⟨i, hui, hvi⟩ => ?_⟩
  have hiN : i < N := by
    by_contra hge
    have hle : N ≤ i := Nat.le_of_not_lt hge
    have hm1 : m + 1 ≤ u i := hN i hle
    omega
  have hvle : v i ≤ (Finset.range N).sup v :=
    Finset.le_sup (f := v) (Finset.mem_range.mpr hiN)
  omega

/-- Every vertical slice of `pathGraph u v` at fixed `k : ℕ` is eventually empty
whenever `v` tends to `atTop`. -/
theorem eventually_notMem_pathGraph_left {u v : ℕ → ℕ}
    (hv : Tendsto v atTop atTop) (k : ℕ) :
    ∀ᶠ m in atTop, (m, k) ∉ pathGraph u v := by
  rcases Filter.eventually_atTop.mp (hv.eventually_ge_atTop (k + 1)) with ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨(Finset.range N).sup u + 1, fun m hm ⟨i, hui, hvi⟩ => ?_⟩
  have hiN : i < N := by
    by_contra hge
    have hle : N ≤ i := Nat.le_of_not_lt hge
    have hk1 : k + 1 ≤ v i := hN i hle
    omega
  have hule : u i ≤ (Finset.range N).sup u :=
    Finset.le_sup (f := u) (Finset.mem_range.mpr hiN)
  omega

/-- Overwrite a real array `g : ℕ → ℕ → ℝ` with a prescribed constant `L : ℝ` along the
joint path graph `pathGraph u v`, leaving all off-path entries equal to `g`. -/
noncomputable def patchOnPath (u v : ℕ → ℕ) (L : ℝ) (g : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun m k => by
    classical
    exact if (m, k) ∈ pathGraph u v then L else g m k

/-- `patchOnPath u v L g` equals `L` at every index along `(u, v)`. -/
theorem patchOnPath_on_path (u v : ℕ → ℕ) (L : ℝ) (g : ℕ → ℕ → ℝ) (i : ℕ) :
    patchOnPath u v L g (u i) (v i) = L := by
  classical
  have hmem : (u i, v i) ∈ pathGraph u v := ⟨i, rfl, rfl⟩
  simp [patchOnPath, hmem]

/-- `patchOnPath u v L g` converges to `L` along `(u, v)`. -/
theorem patchOnPath_tendsto_on_path (u v : ℕ → ℕ) (L : ℝ) (g : ℕ → ℕ → ℝ) :
    Tendsto (fun i => patchOnPath u v L g (u i) (v i)) atTop (𝓝 L) := by
  simpa only [patchOnPath_on_path] using tendsto_const_nhds

/-- `patchOnPath` preserves uniform boundedness of real arrays. -/
theorem patchOnPath_bounded (u v : ℕ → ℕ) (L : ℝ) {g : ℕ → ℕ → ℝ}
    (hg : BoundedArray g) :
    BoundedArray (patchOnPath u v L g) := by
  classical
  rcases hg with ⟨B, hB⟩
  refine ⟨max |L| B, fun m k => ?_⟩
  by_cases hmem : (m, k) ∈ pathGraph u v
  · simp [patchOnPath, hmem]
  · simp only [patchOnPath, if_neg hmem]
    exact le_trans (hB m k) (le_max_right |L| B)

/-- When `u` is cofinal (`Tendsto u atTop atTop`), overwriting `g` on `pathGraph u v`
leaves every row limit `lim_{k → ∞} · m k` unchanged and therefore preserves
`IteratedLimit · atTop atTop a` for every `a : ℝ`. -/
theorem patchOnPath_iteratedLimit_iff {u v : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (L : ℝ) (g : ℕ → ℕ → ℝ) (a : ℝ) :
    IteratedLimit (patchOnPath u v L g) atTop atTop a ↔ IteratedLimit g atTop atTop a := by
  have heq : ∀ m : ℕ, (fun k => patchOnPath u v L g m k) =ᶠ[atTop] (fun k => g m k) := by
    intro m
    filter_upwards [eventually_notMem_pathGraph_right (v := v) hu m] with k hk
    classical
    simp [patchOnPath, hk]
  constructor
  · rintro ⟨h, hh, ha⟩
    refine ⟨h, ?_, ha⟩
    filter_upwards [hh] with m hm
    exact hm.congr' (heq m)
  · rintro ⟨h, hh, ha⟩
    refine ⟨h, ?_, ha⟩
    filter_upwards [hh] with m hm
    exact hm.congr' (heq m).symm

/-- When `v` is cofinal (`Tendsto v atTop atTop`), overwriting `g` on `pathGraph u v`
leaves every column limit `lim_{m → ∞} · m k` unchanged and therefore preserves the
swapped iterated limit `IteratedLimit (fun k m => · m k) atTop atTop a` for every `a : ℝ`. -/
theorem patchOnPath_iteratedLimit_swap_iff {u v : ℕ → ℕ} (hv : Tendsto v atTop atTop)
    (L : ℝ) (g : ℕ → ℕ → ℝ) (a : ℝ) :
    IteratedLimit (fun k m => patchOnPath u v L g m k) atTop atTop a ↔
      IteratedLimit (fun k m => g m k) atTop atTop a := by
  have heq : ∀ k : ℕ, (fun m => patchOnPath u v L g m k) =ᶠ[atTop] (fun m => g m k) := by
    intro k
    filter_upwards [eventually_notMem_pathGraph_left (u := u) hv k] with m hm
    classical
    simp [patchOnPath, hm]
  constructor
  · rintro ⟨h, hh, ha⟩
    refine ⟨h, ?_, ha⟩
    filter_upwards [hh] with k hk
    exact hk.congr' (heq k)
  · rintro ⟨h, hh, ha⟩
    refine ⟨h, ?_, ha⟩
    filter_upwards [hh] with k hk
    exact hk.congr' (heq k).symm

/-- For any cofinal pair `(u, v)`, `patchOnPath u v L g` preserves `LimitsCommuteAt`. -/
theorem patchOnPath_limitsCommuteAt_iff {u v : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (L : ℝ) (g : ℕ → ℕ → ℝ) (a : ℝ) :
    LimitsCommuteAt (patchOnPath u v L g) atTop atTop a ↔
      LimitsCommuteAt g atTop atTop a :=
  and_congr (patchOnPath_iteratedLimit_iff hu L g a)
    (patchOnPath_iteratedLimit_swap_iff hv L g a)

/-- For any cofinal pair `(u, v)`, `patchOnPath u v L g` preserves `LimitsDisagree`. -/
theorem patchOnPath_limitsDisagree_iff {u v : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (L : ℝ) (g : ℕ → ℕ → ℝ) :
    LimitsDisagree (patchOnPath u v L g) atTop atTop ↔
      LimitsDisagree g atTop atTop := by
  constructor
  · rintro ⟨a₁₂, a₂₁, hne, h1, h2⟩
    exact ⟨a₁₂, a₂₁, hne,
      (patchOnPath_iteratedLimit_iff hu L g a₁₂).mp h1,
      (patchOnPath_iteratedLimit_swap_iff hv L g a₂₁).mp h2⟩
  · rintro ⟨a₁₂, a₂₁, hne, h1, h2⟩
    exact ⟨a₁₂, a₂₁, hne,
      (patchOnPath_iteratedLimit_iff hu L g a₁₂).mpr h1,
      (patchOnPath_iteratedLimit_swap_iff hv L g a₂₁).mpr h2⟩

/-! ## 3. Base bounded arrays realizing all four iterated-limit regimes -/

/-- Step array taking value `a` on `m ≤ k` and `b` on `m > k`. -/
def stepArray (a b : ℝ) (m k : ℕ) : ℝ :=
  if m ≤ k then a else b

theorem stepArray_bounded (a b : ℝ) : BoundedArray (stepArray a b) := by
  refine ⟨max |a| |b|, fun m k => ?_⟩
  by_cases h : m ≤ k
  · simp [stepArray, h]
  · simp [stepArray, h]

theorem stepArray_iteratedLimit (a b : ℝ) :
    IteratedLimit (stepArray a b) atTop atTop a := by
  refine ⟨fun _ => a, Filter.Eventually.of_forall fun m => ?_, tendsto_const_nhds⟩
  have heq : (fun k => stepArray a b m k) =ᶠ[atTop] (fun _ => a) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨m, fun k hk => if_pos hk⟩
  exact tendsto_const_nhds.congr' heq.symm

theorem stepArray_iteratedLimit_swap (a b : ℝ) :
    IteratedLimit (fun k m => stepArray a b m k) atTop atTop b := by
  refine ⟨fun _ => b, Filter.Eventually.of_forall fun k => ?_, tendsto_const_nhds⟩
  have heq : (fun m => stepArray a b m k) =ᶠ[atTop] (fun _ => b) := by
    rw [Filter.EventuallyEq, Filter.eventually_atTop]
    exact ⟨k + 1, fun m hm => if_neg (by omega)⟩
  exact tendsto_const_nhds.congr' heq.symm

/-- Oscillating checkerboard array `(-1 : ℝ) ^ (m + k)` whose inner limits fail at every
row and every column. -/
def checkerboardArray (m k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (m + k)

theorem checkerboardArray_bounded : BoundedArray checkerboardArray := by
  refine ⟨1, fun m k => ?_⟩
  simp [checkerboardArray]

theorem checkerboardArray_no_row_limit (m : ℕ) (y : ℝ) :
    ¬ Tendsto (fun k => checkerboardArray m k) atTop (𝓝 y) := by
  intro hlim
  rcases Metric.tendsto_atTop.mp hlim 1 zero_lt_one with ⟨K, hK⟩
  have h1 : |checkerboardArray m K - y| < 1 := by
    simpa [Real.dist_eq] using hK K le_rfl
  have h2 : |checkerboardArray m (K + 1) - y| < 1 := by
    simpa [Real.dist_eq] using hK (K + 1) (Nat.le_succ K)
  have hnext : checkerboardArray m (K + 1) = -checkerboardArray m K := by
    unfold checkerboardArray
    rw [← Nat.add_assoc, pow_succ]
    ring
  have hdiff : |checkerboardArray m (K + 1) - checkerboardArray m K| = 2 := by
    rw [hnext]
    have hneg : -checkerboardArray m K - checkerboardArray m K =
        -(2 * checkerboardArray m K) := by ring
    rw [hneg, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp [checkerboardArray]
  have htri : |checkerboardArray m (K + 1) - checkerboardArray m K| ≤
      |checkerboardArray m (K + 1) - y| + |checkerboardArray m K - y| := by
    calc |checkerboardArray m (K + 1) - checkerboardArray m K|
        = |(checkerboardArray m (K + 1) - y) - (checkerboardArray m K - y)| := by ring_nf
      _ ≤ |checkerboardArray m (K + 1) - y| + |checkerboardArray m K - y| := abs_sub _ _
  linarith

theorem checkerboardArray_no_iteratedLimit :
    ¬ ∃ a : ℝ, IteratedLimit checkerboardArray atTop atTop a := by
  rintro ⟨a, h, hh, _⟩
  rcases Filter.eventually_atTop.mp hh with ⟨M, hM⟩
  exact checkerboardArray_no_row_limit M (h M) (hM M le_rfl)

theorem checkerboardArray_no_iteratedLimit_swap :
    ¬ ∃ b : ℝ, IteratedLimit (fun k m => checkerboardArray m k) atTop atTop b := by
  have hsymm : (fun k m => checkerboardArray m k) = checkerboardArray := by
    funext k m
    simp [checkerboardArray, Nat.add_comm]
  rw [hsymm]
  exact checkerboardArray_no_iteratedLimit

/-- Universal negative answer for any cofinal path `(u, v)` and any prescribed path limit
`L : ℝ`: there exist four bounded real arrays `(f₁, f₂, f₃, f₄)` all identically equal to
`L` along `(u, v)` (hence converging to `L` on the path) such that:
1. `f₁` has commuting iterated limits equal to `L`;
2. for any prescribed `c : ℝ` (in particular `c ≠ L`), `f₂` has commuting iterated limits
   equal to `c`;
3. for any prescribed `a ≠ b`, `f₃` has disagreeing iterated limits `a` and `b`
   (`LimitsDisagree`, and `¬ ∃ c, LimitsCommuteAt f₃ atTop atTop c`);
4. `f₄` has no iterated limit in either order. -/
theorem cofinal_path_undetermined_iterated_limits {u v : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop)
    (L c a b : ℝ) (hab : a ≠ b) :
    (∃ f₁ : ℕ → ℕ → ℝ, BoundedArray f₁ ∧ (∀ i, f₁ (u i) (v i) = L) ∧
      Tendsto (fun i => f₁ (u i) (v i)) atTop (𝓝 L) ∧
      LimitsCommuteAt f₁ atTop atTop L) ∧
    (∃ f₂ : ℕ → ℕ → ℝ, BoundedArray f₂ ∧ (∀ i, f₂ (u i) (v i) = L) ∧
      Tendsto (fun i => f₂ (u i) (v i)) atTop (𝓝 L) ∧
      LimitsCommuteAt f₂ atTop atTop c) ∧
    (∃ f₃ : ℕ → ℕ → ℝ, BoundedArray f₃ ∧ (∀ i, f₃ (u i) (v i) = L) ∧
      Tendsto (fun i => f₃ (u i) (v i)) atTop (𝓝 L) ∧
      IteratedLimit f₃ atTop atTop a ∧
      IteratedLimit (fun k m => f₃ m k) atTop atTop b ∧
      LimitsDisagree f₃ atTop atTop ∧
      ¬ ∃ d : ℝ, LimitsCommuteAt f₃ atTop atTop d) ∧
    (∃ f₄ : ℕ → ℕ → ℝ, BoundedArray f₄ ∧ (∀ i, f₄ (u i) (v i) = L) ∧
      Tendsto (fun i => f₄ (u i) (v i)) atTop (𝓝 L) ∧
      (¬ ∃ d : ℝ, IteratedLimit f₄ atTop atTop d) ∧
      (¬ ∃ d : ℝ, IteratedLimit (fun k m => f₄ m k) atTop atTop d)) := by
  have hconst_comm : ∀ x : ℝ, LimitsCommuteAt (fun _ _ : ℕ => x) atTop atTop x := fun x =>
    ⟨⟨fun _ => x, Filter.Eventually.of_forall fun _ => tendsto_const_nhds, tendsto_const_nhds⟩,
     ⟨fun _ => x, Filter.Eventually.of_forall fun _ => tendsto_const_nhds, tendsto_const_nhds⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => L, ⟨|L|, fun _ _ => le_rfl⟩, fun _ => rfl, tendsto_const_nhds,
      hconst_comm L⟩
  · refine ⟨patchOnPath u v L (fun _ _ => c),
      patchOnPath_bounded u v L ⟨|c|, fun _ _ => le_rfl⟩,
      patchOnPath_on_path u v L _,
      patchOnPath_tendsto_on_path u v L _,
      (patchOnPath_limitsCommuteAt_iff hu hv L _ c).mpr (hconst_comm c)⟩
  · let f₃ := patchOnPath u v L (stepArray a b)
    have h1 : IteratedLimit f₃ atTop atTop a :=
      (patchOnPath_iteratedLimit_iff hu L (stepArray a b) a).mpr (stepArray_iteratedLimit a b)
    have h2 : IteratedLimit (fun k m => f₃ m k) atTop atTop b :=
      (patchOnPath_iteratedLimit_swap_iff hv L (stepArray a b) b).mpr
        (stepArray_iteratedLimit_swap a b)
    have hdis : LimitsDisagree f₃ atTop atTop := ⟨a, b, hab, h1, h2⟩
    refine ⟨f₃, patchOnPath_bounded u v L (stepArray_bounded a b),
      patchOnPath_on_path u v L _, patchOnPath_tendsto_on_path u v L _,
      h1, h2, hdis, limitsDisagree_not_commute_same hdis⟩
  · let f₄ := patchOnPath u v L checkerboardArray
    refine ⟨f₄, patchOnPath_bounded u v L checkerboardArray_bounded,
      patchOnPath_on_path u v L _, patchOnPath_tendsto_on_path u v L _,
      ?_, ?_⟩
    · rintro ⟨d, hd⟩
      exact checkerboardArray_no_iteratedLimit
        ⟨d, (patchOnPath_iteratedLimit_iff hu L checkerboardArray d).mp hd⟩
    · rintro ⟨d, hd⟩
      exact checkerboardArray_no_iteratedLimit_swap
        ⟨d, (patchOnPath_iteratedLimit_swap_iff hv L checkerboardArray d).mp hd⟩

/-! ## 4. Concrete non-piecewise rational countermodel on an admissible path -/

/-- Concrete `CofinalCoordinates` instance with `u i = i` and `v i = 2 * (i + 2)`:
strictly increasing `u`, cofinal even `v ≥ 4`. -/
def samplePath : CofinalCoordinates where
  u := id
  v := fun i => 2 * (i + 2)
  strictMono_u := strictMono_id
  tendsto_v := by
    refine Filter.tendsto_atTop.mpr fun b => ?_
    rw [Filter.eventually_atTop]
    exact ⟨b, fun i hi => by omega⟩
  even_v := fun i => ⟨i + 2, by omega⟩
  four_le_v := fun i => by omega

/-- Non-piecewise bounded rational array `(m : ℝ) / ((m : ℝ) + (k : ℝ))` (under Lean's
total division, `0 / 0 = 0` at `(0, 0)`). -/
noncomputable def rationalArray (m k : ℕ) : ℝ :=
  (m : ℝ) / ((m : ℝ) + (k : ℝ))

theorem rationalArray_nonneg_le_one (m k : ℕ) :
    0 ≤ rationalArray m k ∧ rationalArray m k ≤ 1 := by
  unfold rationalArray
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden : (0 : ℝ) ≤ (m : ℝ) + (k : ℝ) := add_nonneg hm hk
  constructor
  · exact div_nonneg hm hden
  · rcases eq_or_lt_of_le hden with hzero | hpos
    · rw [← hzero, div_zero]
      exact zero_le_one
    · rw [div_le_one hpos]
      linarith

theorem rationalArray_bounded : BoundedArray rationalArray := by
  refine ⟨1, fun m k => ?_⟩
  rcases rationalArray_nonneg_le_one m k with ⟨h0, h1⟩
  rwa [abs_of_nonneg h0]

theorem rationalArray_iteratedLimit_zero :
    IteratedLimit rationalArray atTop atTop 0 := by
  refine ⟨fun _ => 0, Filter.Eventually.of_forall fun m => ?_, tendsto_const_nhds⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt ((m : ℝ) / ε) with ⟨K, hK⟩
  refine ⟨max K 1, fun k hk => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right K 1) hk)
  have hkK : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left K 1) hk)
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hden_pos : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by linarith
  have h0 : 0 ≤ rationalArray m k := (rationalArray_nonneg_le_one m k).1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  unfold rationalArray
  rw [div_lt_iff₀ hden_pos]
  have hm_lt : (m : ℝ) < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  have h1 : (K : ℝ) * ε ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hkK (le_of_lt hε)
  have h2 : (k : ℝ) * ε ≤ ((m : ℝ) + (k : ℝ)) * ε :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε)
  linarith

theorem rationalArray_iteratedLimit_swap_one :
    IteratedLimit (fun k m => rationalArray m k) atTop atTop 1 := by
  refine ⟨fun _ => 1, Filter.Eventually.of_forall fun k => ?_, tendsto_const_nhds⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt ((k : ℝ) / ε) with ⟨M, hM⟩
  refine ⟨max M 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (le_trans (le_max_right M 1) hm)
  have hmM : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left M 1) hm)
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hden_pos : (0 : ℝ) < (m : ℝ) + (k : ℝ) := by linarith
  have hsub : rationalArray m k - 1 = -(k : ℝ) / ((m : ℝ) + (k : ℝ)) := by
    unfold rationalArray
    field_simp [ne_of_gt hden_pos]
    ring
  rw [Real.dist_eq, hsub, neg_div, abs_neg, abs_of_nonneg (div_nonneg hk (le_of_lt hden_pos)),
    div_lt_iff₀ hden_pos]
  have hk_lt : (k : ℝ) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  have h1 : (M : ℝ) * ε ≤ (m : ℝ) * ε := mul_le_mul_of_nonneg_right hmM (le_of_lt hε)
  have h2 : (m : ℝ) * ε ≤ ((m : ℝ) + (k : ℝ)) * ε :=
    mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hε)
  linarith

theorem rationalArray_limitsDisagree :
    LimitsDisagree rationalArray atTop atTop :=
  ⟨0, 1, zero_ne_one, rationalArray_iteratedLimit_zero, rationalArray_iteratedLimit_swap_one⟩

/-- Along `samplePath` (`u i = i`, `v i = 2 * (i + 2)`), `rationalArray` converges to
`1 / 3`, distinct from both iterated limits (`0` and `1`). -/
theorem rationalArray_tendsto_samplePath :
    Tendsto (fun i => rationalArray (samplePath.u i) (samplePath.v i)) atTop (𝓝 ((1 : ℝ) / 3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt (4 / (9 * ε)) with ⟨N, hN⟩
  refine ⟨N, fun i hi => ?_⟩
  have hiN : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
  have hden_pos : (0 : ℝ) < 3 * (i : ℝ) + 4 := by positivity
  have hval : rationalArray (samplePath.u i) (samplePath.v i) - (1 : ℝ) / 3 =
      -(4 : ℝ) / (3 * (3 * (i : ℝ) + 4)) := by
    simp only [rationalArray, samplePath, id_eq]
    push_cast
    have hden' : (i : ℝ) + 2 * ((i : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hden']
    ring
  rw [Real.dist_eq, hval, neg_div, abs_neg,
    abs_of_nonneg (div_nonneg (by norm_num) (by positivity)),
    div_lt_iff₀ (by positivity)]
  have h4 : (4 : ℝ) < (N : ℝ) * (9 * ε) := (div_lt_iff₀ (by positivity)).mp hN
  have h1 : (N : ℝ) * (9 * ε) ≤ (i : ℝ) * (9 * ε) :=
    mul_le_mul_of_nonneg_right hiN (by positivity)
  linarith

/-! ## 5. Positive sufficient contrast: joint convergence over `atTop ×ˢ atTop` -/

/-- If `f` converges jointly over the product filter `atTop ×ˢ atTop` to `a`, then along
any cofinal path `(u, v)` it converges to `a` (hence any path limit `L` must equal `a`);
if moreover both inner limits eventually exist, then `LimitsCommuteAt f atTop atTop a`. -/
theorem joint_tendsto_imp_path_and_commute {f : ℕ → ℕ → ℝ} {a : ℝ}
    (hJoint : Tendsto (fun p : ℕ × ℕ => f p.1 p.2) (atTop ×ˢ atTop) (𝓝 a)) :
    (∀ {u v : ℕ → ℕ}, Tendsto u atTop atTop → Tendsto v atTop atTop →
      Tendsto (fun i => f (u i) (v i)) atTop (𝓝 a)) ∧
    ((∀ᶠ m in atTop, ∃ y : ℝ, Tendsto (fun k => f m k) atTop (𝓝 y)) →
     (∀ᶠ k in atTop, ∃ z : ℝ, Tendsto (fun m => f m k) atTop (𝓝 z)) →
     LimitsCommuteAt f atTop atTop a) := by
  constructor
  · intro u v hu hv
    exact hJoint.comp (hu.prodMk hv)
  · intro hrows hcols
    have hinner : ∀ (g : ℕ → ℕ → ℝ),
        Tendsto (fun p : ℕ × ℕ => g p.1 p.2) (atTop ×ˢ atTop) (𝓝 a) →
        (∀ᶠ m in atTop, ∃ y : ℝ, Tendsto (fun k => g m k) atTop (𝓝 y)) →
        IteratedLimit g atTop atTop a := by
      intro g hg hrow
      classical
      let h : ℕ → ℝ := fun m =>
        if hm : ∃ y : ℝ, Tendsto (fun k => g m k) atTop (𝓝 y) then Classical.choose hm else 0
      have hh : ∀ᶠ m in atTop, Tendsto (fun k => g m k) atTop (𝓝 (h m)) := by
        filter_upwards [hrow] with m hm
        simpa [h, hm] using Classical.choose_spec hm
      refine ⟨h, hh, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hball : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, dist (g p.1 p.2) a < ε / 2 :=
        hg.eventually (Metric.ball_mem_nhds a (half_pos hε))
      rcases Filter.eventually_prod_iff.mp hball with ⟨p1, hp1, p2, hp2, hp12⟩
      rcases Filter.eventually_atTop.mp (hh.and hp1) with ⟨M, hM⟩
      rcases Filter.eventually_atTop.mp hp2 with ⟨K, hK⟩
      refine ⟨M, fun m hm => ?_⟩
      rcases hM m hm with ⟨hm_lim, hm_p1⟩
      rcases Metric.tendsto_atTop.mp hm_lim (ε / 2) (half_pos hε) with ⟨K', hK'⟩
      let k := max K K'
      have hd1 : dist (g m k) (h m) < ε / 2 := hK' k (le_max_right K K')
      have hd2 : dist (g m k) a < ε / 2 := hp12 hm_p1 (hK k (le_max_left K K'))
      have htri : dist (h m) a ≤ dist (h m) (g m k) + dist (g m k) a := dist_triangle _ _ _
      rw [dist_comm (h m) (g m k)] at htri
      linarith
    have hJointSwap : Tendsto (fun p : ℕ × ℕ => f p.2 p.1) (atTop ×ˢ atTop) (𝓝 a) :=
      hJoint.comp (Filter.tendsto_snd.prodMk Filter.tendsto_fst)
    exact ⟨hinner f hJoint hrows, hinner (fun k m => f m k) hJointSwap hcols⟩

/-! ## 6. Instantiation to `YM.Massive.Sequence.Path` -/

/--
**Summary:** Characterization of iterated limits relative to the cofinal coordinates
`(C.N, fun i => (C.R i).val)` extracted from any `YM.Massive.Sequence.Path`:
1. For any `C : Sequence` with `hPath : C.Path βRef ε` and any target path limit `L : ℝ`,
   there exist four bounded real arrays identically equal to `L` along
   `i ↦ (C.N i, (C.R i).val)` realizing all four regimes: commuting at `L`, commuting at
   `L + 1 ≠ L`, disagreeing (`0` vs `1`, hence not commuting), and having no iterated
   limit in either order;
2. The concrete non-piecewise bounded rational array `rationalArray` has disagreeing
   iterated limits (`0` vs `1`) while converging to `1 / 3` along the admissible path
   `samplePath` (`u i = i`, `v i = 2 * (i + 2)`);
3. Conversely, joint convergence over `atTop ×ˢ atTop` forces any cofinal path limit to
   agree with the joint limit and, together with eventual existence of both inner limits,
   implies `LimitsCommuteAt`.
- **Upstream Source:** `YM.Massive.Target.Tower` (`Sequence`, `Sequence.Path`,
  `Sequence.Path.uv`, `Sequence.Path.infinite`, `Sequence.Path.even`,
  `Sequence.Path.atLeast`).
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/
theorem cofinal_path_iterated_limits_characterization :
    (∀ {C : Sequence} {βRef ε : ℝ} (_hPath : C.Path βRef ε) (L : ℝ),
      let p := CofinalCoordinates.ofPath _hPath
      (∃ f₁ : ℕ → ℕ → ℝ, BoundedArray f₁ ∧ (∀ i, f₁ (p.u i) (p.v i) = L) ∧
        LimitsCommuteAt f₁ atTop atTop L) ∧
      (∃ f₂ : ℕ → ℕ → ℝ, BoundedArray f₂ ∧ (∀ i, f₂ (p.u i) (p.v i) = L) ∧
        LimitsCommuteAt f₂ atTop atTop (L + 1)) ∧
      (∃ f₃ : ℕ → ℕ → ℝ, BoundedArray f₃ ∧ (∀ i, f₃ (p.u i) (p.v i) = L) ∧
        IteratedLimit f₃ atTop atTop 0 ∧
        IteratedLimit (fun k m => f₃ m k) atTop atTop 1 ∧
        LimitsDisagree f₃ atTop atTop) ∧
      (∃ f₄ : ℕ → ℕ → ℝ, BoundedArray f₄ ∧ (∀ i, f₄ (p.u i) (p.v i) = L) ∧
        (¬ ∃ d : ℝ, IteratedLimit f₄ atTop atTop d) ∧
        (¬ ∃ d : ℝ, IteratedLimit (fun k m => f₄ m k) atTop atTop d))) ∧
    (BoundedArray rationalArray ∧
      IteratedLimit rationalArray atTop atTop 0 ∧
      IteratedLimit (fun k m => rationalArray m k) atTop atTop 1 ∧
      LimitsDisagree rationalArray atTop atTop ∧
      Tendsto (fun i => rationalArray (samplePath.u i) (samplePath.v i)) atTop (𝓝 ((1 : ℝ) / 3))) ∧
    (∀ {f : ℕ → ℕ → ℝ} {a : ℝ},
      Tendsto (fun p : ℕ × ℕ => f p.1 p.2) (atTop ×ˢ atTop) (𝓝 a) →
      (∀ {u v : ℕ → ℕ}, Tendsto u atTop atTop → Tendsto v atTop atTop →
        Tendsto (fun i => f (u i) (v i)) atTop (𝓝 a)) ∧
      ((∀ᶠ m in atTop, ∃ y : ℝ, Tendsto (fun k => f m k) atTop (𝓝 y)) →
       (∀ᶠ k in atTop, ∃ z : ℝ, Tendsto (fun m => f m k) atTop (𝓝 z)) →
       LimitsCommuteAt f atTop atTop a)) := by
  refine ⟨?_, ?_, fun hJoint => joint_tendsto_imp_path_and_commute hJoint⟩
  · intro C βRef ε hPath L
    let p := CofinalCoordinates.ofPath hPath
    rcases cofinal_path_undetermined_iterated_limits p.tendsto_u p.tendsto_v L (L + 1) 0 1
        zero_ne_one with
      ⟨⟨f₁, hb₁, hon₁, _, hcomm₁⟩,
       ⟨f₂, hb₂, hon₂, _, hcomm₂⟩,
       ⟨f₃, hb₃, hon₃, _, h3a, h3b, h3dis, _⟩,
       ⟨f₄, hb₄, hon₄, _, h4a, h4b⟩⟩
    exact ⟨⟨f₁, hb₁, hon₁, hcomm₁⟩, ⟨f₂, hb₂, hon₂, hcomm₂⟩,
      ⟨f₃, hb₃, hon₃, h3a, h3b, h3dis⟩, ⟨f₄, hb₄, hon₄, h4a, h4b⟩⟩
  · exact ⟨rationalArray_bounded, rationalArray_iteratedLimit_zero,
      rationalArray_iteratedLimit_swap_one, rationalArray_limitsDisagree,
      rationalArray_tendsto_samplePath⟩

def t002_06_provenance : LeanProvenance where
  localDecl := ``cofinal_path_iterated_limits_characterization
  sources := [
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path.uv },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path.infinite },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path.even },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path.atLeast }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_06_provenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_06
