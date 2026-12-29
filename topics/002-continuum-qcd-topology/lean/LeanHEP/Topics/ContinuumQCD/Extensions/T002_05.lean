/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream

/-!
# T002-05: Convergence of `Fields.Limit.evaluation` along moving separated positions

Fixes arity `n`, horizon/label data `(d, u)`, and averaging data `r` for a scaling
kernel `S : YM.Massive.Fields.Kernel F` satisfying `YM.Massive.Fields.Scaling S C P`
and `YM.Massive.Fields.Euclidean S`:

1. **Compact-set justification along moving positions:** Given regulator positions
   `q i := Fields.Limit.regulatorPositions C i (z i)` converging to `x₀ ∈ conf n`,
   openness of `conf n` (`YM.conf_open n`) ensures that `q i` eventually enters a
   compact subset `K ⊆ conf n`—constructed either as a sequence-independent closed ball
   `Metric.closedBall x₀ δ ⊆ conf n` (using `ProperSpace (Points n)`) or purely
   topologically as a convergent sequence tail `insert x₀ (Set.range (fun k => q (k + i₀)))`.
   No separate hypothesis `∀ i, q i ∈ conf n` is needed.
2. **Limit identification:** Applying `Fields.Scaling.uniform` on `K ⊆ conf n` yields
   `evaluation C P d u r (z i) i - S n (q i) v → 0` (with `v j := F.quotient (r j) (d j) (u j)`,
   without using smoothness of `S`), and combining this with continuity of `S n · v` at
   `x₀` (from `Fields.Euclidean.smooth` and `conf_open n`) identifies the limit:
   `Fields.Limit.evaluation C P d u r (z i) i → S n x₀ v`. With `Fields.Scaling.coverage`,
   every `x₀ ∈ conf n` admits such a converging sequence, and for quotient field tuples
   `v := fun j => F.quotient (r j) (d j) (u j)`, `S n x₀ v` is uniquely determined on
   `conf n` among kernels satisfying both `Fields.Scaling · C P` and `Fields.Euclidean ·`.
3. **Exposed domain and regularity conditions:** For `n ≤ 1`, `conf n = Set.univ`, so
   `x₀ ∈ conf n` holds automatically; for `2 ≤ n`, `0 ∉ conf n`, so `x₀ ∈ conf n` is a
   genuine restriction. When `q i → x₀ ∉ conf n`, every compact subset `K ⊆ conf n`
   eventually excludes `q i`, so compact-set uniform estimates impose no asymptotic
   constraint on `evaluation`. Abstract counterexamples show that convergence to `g x₀`
   fails if either `x₀ ∈ U` (even with `∀ i, p i (z i) ∈ U` and globally smooth `g ≡ 0`,
   where `E (z i) i = (i : ℂ)` diverges) or continuity of `g` at `x₀` (even with zero
   uniform error, where `E (z i) i → 1 ≠ g 0`) is dropped.

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/Massive/Target/Euclidean.lean`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_05

open Filter Set Topology
open YM (Points conf conf_open)
open YM.Lattice (Cover)
open YM.Massive
open YM.Massive.Fields.Limit (regulatorPositions evaluation)
open scoped ContDiff

/-! ## 1. Compact-set constructions and moving-position convergence (abstract) -/

/-- Purely topological compact-subset existence (proved using a convergent sequence tail
`insert x₀ (Set.range fun k => q (k + i₀))`): if `U` is open, `x₀ ∈ U`, and `q i → x₀`,
then there exists a compact subset `K ⊆ U` such that `∀ᶠ i in atTop, q i ∈ K`. -/
theorem exists_compact_tail_subset_open {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U) {q : ℕ → X}
    (hq : Tendsto q atTop (𝓝 x₀)) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧ ∀ᶠ i in atTop, q i ∈ K := by
  rcases Filter.eventually_atTop.mp (hq.eventually (hU.mem_nhds hx₀)) with ⟨i₀, hi₀⟩
  let q' : ℕ → X := fun k => q (k + i₀)
  have hq' : Tendsto q' atTop (𝓝 x₀) := hq.comp (tendsto_add_atTop_nat i₀)
  refine ⟨insert x₀ (Set.range q'), hq'.isCompact_insert_range, ?_, ?_⟩
  · intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | ⟨k, rfl⟩
    · exact hx₀
    · exact hi₀ (k + i₀) (Nat.le_add_left i₀ k)
  · rw [Filter.eventually_atTop]
    refine ⟨i₀, fun i hi => Set.mem_insert_of_mem x₀ ⟨i - i₀, ?_⟩⟩
    change q (i - i₀ + i₀) = q i
    rw [Nat.sub_add_cancel hi]

/-- Sequence-independent closed-ball compact neighborhood in a proper metric space:
if `U` is open and `x₀ ∈ U`, there exists `δ > 0` such that `Metric.closedBall x₀ δ` is
compact and contained in `U`, and any sequence converging to `x₀` eventually enters it. -/
theorem exists_compact_closedBall_subset_open {X : Type*} [MetricSpace X] [ProperSpace X]
    {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (Metric.closedBall x₀ δ) ∧ Metric.closedBall x₀ δ ⊆ U ∧
      ∀ {q : ℕ → X}, Tendsto q atTop (𝓝 x₀) → ∀ᶠ i in atTop, q i ∈ Metric.closedBall x₀ δ := by
  rcases Metric.isOpen_iff.mp hU x₀ hx₀ with ⟨r, hr, hball⟩
  refine ⟨r / 2, half_pos hr, isCompact_closedBall x₀ (r / 2),
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball, ?_⟩
  intro q hq
  exact hq.eventually (Metric.closedBall_mem_nhds x₀ (half_pos hr))

/-- Abstract uniform-on-compacts error vanishing along moving positions: requires only
openness of `U`, `x₀ ∈ U`, `p i (z i) → x₀`, and the compact-set uniform estimate (no
continuity hypothesis on `g` and no global assumption `∀ i, p i (z i) ∈ U`). -/
theorem tendsto_sub_zero_of_uniform_on_compacts {X Y : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U)
    {g : X → ℂ} {p : ℕ → Y → X} {E : Y → ℕ → ℂ}
    (hUnif : ∀ (K : Set X), IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ y : Y, p i y ∈ K → ‖E y i - g (p i y)‖ ≤ ε)
    {z : ℕ → Y} (hz : Tendsto (fun i => p i (z i)) atTop (𝓝 x₀)) :
    Tendsto (fun i => E (z i) i - g (p i (z i))) atTop (𝓝 0) := by
  rcases exists_compact_tail_subset_open hU hx₀ hz with ⟨K, hK, hKU, hmem⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hbound := hUnif K hK hKU (ε / 2) (half_pos hε)
  rcases Filter.eventually_atTop.mp (hmem.and hbound) with ⟨N, hN⟩
  refine ⟨N, fun i hi => ?_⟩
  rcases hN i hi with ⟨hKi, hEi⟩
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hEi (z i) hKi) (half_lt_self hε)

/-- Abstract moving-position limit identification: if `U` is open, `x₀ ∈ U`,
`p i (z i) → x₀`, `E` converges uniformly to `g ∘ p` on compact subsets of `U`, and `g`
is continuous at `x₀`, then `E (z i) i → g x₀`. -/
theorem tendsto_eval_of_uniform_on_compacts {X Y : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U)
    {g : X → ℂ} (hg : ContinuousAt g x₀) {p : ℕ → Y → X} {E : Y → ℕ → ℂ}
    (hUnif : ∀ (K : Set X), IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ y : Y, p i y ∈ K → ‖E y i - g (p i y)‖ ≤ ε)
    {z : ℕ → Y} (hz : Tendsto (fun i => p i (z i)) atTop (𝓝 x₀)) :
    Tendsto (fun i => E (z i) i) atTop (𝓝 (g x₀)) := by
  have hdiff := tendsto_sub_zero_of_uniform_on_compacts hU hx₀ hUnif hz
  have hlim : Tendsto (fun i => g (p i (z i))) atTop (𝓝 (g x₀)) := hg.tendsto.comp hz
  simpa only [sub_add_cancel, zero_add] using hdiff.add hlim

/-- Domain-condition obstruction in any Hausdorff (`T2Space`) space: if `q i → x₀` with
`x₀ ∉ U`, then every compact subset `K ⊆ U` eventually excludes `q i`, so any estimate
quantified over `K ⊆ U` compact is eventually vacuous along `q`. -/
theorem eventually_notMem_compact_of_tendsto_notMem {X : Type*} [TopologicalSpace X] [T2Space X]
    {U : Set X} {x₀ : X} (hx₀ : x₀ ∉ U) {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U)
    {q : ℕ → X} (hq : Tendsto q atTop (𝓝 x₀)) :
    ∀ᶠ i in atTop, q i ∉ K := by
  have hnotK : x₀ ∉ K := fun h => hx₀ (hKU h)
  exact hq.eventually (hK.isClosed.isOpen_compl.mem_nhds hnotK)

/-! ## 2. Necessity counterexamples for `x₀ ∈ U` and `ContinuousAt g x₀` -/

/-- Counterexample showing `x₀ ∈ U` cannot be dropped even when `∀ i, p i (z i) ∈ U`,
`g ≡ 0` is globally `C^∞` (`ContDiff ℝ ∞ g`), and the compact-set uniform estimate holds
on `U = {0}ᶜ`: `E (z i) i = (i : ℂ)` diverges (tends to no complex limit `L`). -/
theorem boundary_domain_condition_necessary :
    let U : Set ℝ := {(0 : ℝ)}ᶜ
    let g : ℝ → ℂ := fun _ => 0
    let p : ℕ → ℝ → ℝ := fun _ y => y
    let E : ℝ → ℕ → ℂ := fun y i => if |y| ≤ ((i : ℝ) + 1)⁻¹ then (i : ℂ) else 0
    let z : ℕ → ℝ := fun i => ((i : ℝ) + 1)⁻¹
    IsOpen U ∧
      (0 : ℝ) ∉ U ∧
      ContDiff ℝ ∞ g ∧
      (∀ i : ℕ, p i (z i) ∈ U) ∧
      Tendsto (fun i => p i (z i)) atTop (𝓝 (0 : ℝ)) ∧
      (∀ (K : Set ℝ), IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, ∀ y : ℝ, p i y ∈ K → ‖E y i - g (p i y)‖ ≤ ε) ∧
      (∀ i : ℕ, E (z i) i = (i : ℂ)) ∧
      (∀ L : ℂ, ¬ Tendsto (fun i => E (z i) i) atTop (𝓝 L)) := by
  intro U g p E z
  have hU : IsOpen U := isOpen_compl_singleton
  have h0 : (0 : ℝ) ∉ U := by simp [U]
  have hg : ContDiff ℝ ∞ g := contDiff_const
  have hzU : ∀ i : ℕ, p i (z i) ∈ U := by
    intro i
    change ((i : ℝ) + 1)⁻¹ ≠ 0
    exact inv_ne_zero (by positivity)
  have hz_lim : Tendsto (fun i => p i (z i)) atTop (𝓝 (0 : ℝ)) := by
    change Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hUnif : ∀ (K : Set ℝ), IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in atTop, ∀ y : ℝ, p i y ∈ K → ‖E y i - g (p i y)‖ ≤ ε := by
    intro K hK hKU ε hε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Filter.Eventually.of_forall fun _ _ hy => hy.elim
    · rcases hK.exists_isMinOn hKne continuous_abs.continuousOn with ⟨xMin, hxMinK, hmin⟩
      have hxMin_ne : xMin ≠ 0 := hKU hxMinK
      have hd_pos : 0 < |xMin| := abs_pos.mpr hxMin_ne
      rcases exists_nat_gt |xMin|⁻¹ with ⟨N, hN⟩
      rw [Filter.eventually_atTop]
      refine ⟨N, fun i hi y hy => ?_⟩
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hlt : ((i : ℝ) + 1)⁻¹ < |xMin| := by
        rw [inv_lt_comm₀ hi_pos hd_pos]
        have hNi : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
        linarith
      have hle_y : |xMin| ≤ |y| := hmin hy
      have hnot : ¬ |y| ≤ ((i : ℝ) + 1)⁻¹ := not_le.mpr (lt_of_lt_of_le hlt hle_y)
      change ‖(if |y| ≤ ((i : ℝ) + 1)⁻¹ then (i : ℂ) else 0) - 0‖ ≤ ε
      rw [if_neg hnot, sub_zero, norm_zero]
      exact le_of_lt hε
  have heq : ∀ i : ℕ, E (z i) i = (i : ℂ) := by
    intro i
    change (if |((i : ℝ) + 1)⁻¹| ≤ ((i : ℝ) + 1)⁻¹ then (i : ℂ) else 0) = (i : ℂ)
    have hpos : (0 : ℝ) ≤ ((i : ℝ) + 1)⁻¹ := by positivity
    rw [abs_of_nonneg hpos, if_pos le_rfl]
  have hdiv : ∀ L : ℂ, ¬ Tendsto (fun i => E (z i) i) atTop (𝓝 L) := by
    intro L hL
    have hL' : Tendsto (fun i : ℕ => (i : ℂ)) atTop (𝓝 L) := hL.congr heq
    rcases Metric.tendsto_atTop.mp hL' 1 zero_lt_one with ⟨N, hN⟩
    rcases exists_nat_gt (‖L‖ + 1) with ⟨M, hM⟩
    let i := max N M
    have hdist : ‖(i : ℂ) - L‖ < 1 := by
      simpa [Complex.dist_eq] using hN i (le_max_left N M)
    have htri : ‖(i : ℂ)‖ - ‖L‖ ≤ ‖(i : ℂ) - L‖ := norm_sub_norm_le (i : ℂ) L
    have hnorm : ‖(i : ℂ)‖ = (i : ℝ) := by simp
    have hiM : (M : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (le_max_right N M)
    linarith
  exact ⟨hU, h0, hg, hzU, hz_lim, hUnif, heq, hdiv⟩

/-- Counterexample showing continuity of `g` at `x₀ ∈ U` cannot be dropped even when
`x₀ ∈ U = Set.univ` and the uniform error is identically zero (`E y i = g (p i y)`). -/
theorem continuity_at_limit_necessary :
    let U : Set ℝ := Set.univ
    let g : ℝ → ℂ := fun y => if y = 0 then 0 else 1
    let p : ℕ → ℝ → ℝ := fun _ y => y
    let E : ℝ → ℕ → ℂ := fun y _ => g y
    let z : ℕ → ℝ := fun i => ((i : ℝ) + 1)⁻¹
    IsOpen U ∧
      (0 : ℝ) ∈ U ∧
      Tendsto (fun i => p i (z i)) atTop (𝓝 (0 : ℝ)) ∧
      (∀ (K : Set ℝ), IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ i in atTop, ∀ y : ℝ, p i y ∈ K → ‖E y i - g (p i y)‖ ≤ ε) ∧
      ¬ Tendsto (fun i => E (z i) i) atTop (𝓝 (g 0)) := by
  intro U g p E z
  refine ⟨isOpen_univ, Set.mem_univ 0, ?_, ?_, ?_⟩
  · change Tendsto (fun i : ℕ => ((i : ℝ) + 1)⁻¹) atTop (𝓝 0)
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · intro _ _ _ ε hε
    exact Filter.Eventually.of_forall fun _ y _ => by
      change ‖g y - g y‖ ≤ ε
      simpa using le_of_lt hε
  · intro hlim
    have heq : ∀ i : ℕ, E (z i) i = (1 : ℂ) := by
      intro i
      have hne : ((i : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      change (if ((i : ℝ) + 1)⁻¹ = 0 then (0 : ℂ) else 1) = 1
      rw [if_neg hne]
    have h1 : Tendsto (fun i => E (z i) i) atTop (𝓝 (1 : ℂ)) :=
      tendsto_const_nhds.congr fun i => (heq i).symm
    have h01 : (1 : ℂ) = g 0 := tendsto_nhds_unique h1 hlim
    have hg0 : g 0 = 0 := by simp [g]
    exact one_ne_zero (h01.trans hg0)

/-! ## 3. Domain structure of `conf n` and compact neighborhoods in `Points n` -/

/-- For arity `n ≤ 1` (`n = 0` or `n = 1`), injectivity is automatic so `conf n = Set.univ`. -/
theorem conf_eq_univ_of_le_one {n : ℕ} (hn : n ≤ 1) : conf n = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x i j _ => ?_
  exact Fin.ext (by omega)

/-- For arity `2 ≤ n`, the zero configuration `0 : Points n` collides at indices `0 ≠ 1`
and therefore lies outside `conf n`; hence `x₀ ∈ conf n` is a genuine domain restriction. -/
theorem zero_notMem_conf_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : Points n) ∉ conf n := by
  intro hconf
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hval : (0 : Points n).ofLp i0 = (0 : Points n).ofLp i1 := rfl
  have heq : i0 = i1 := hconf hval
  have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

/-- Every separated configuration `x₀ ∈ conf n` admits a compact closed ball
`Metric.closedBall x₀ δ ⊆ conf n` (`δ > 0`) that any sequence converging to `x₀`
eventually enters. -/
theorem exists_compact_closedBall_subset_conf {n : ℕ} {x₀ : Points n} (hx₀ : x₀ ∈ conf n) :
    ∃ δ : ℝ, 0 < δ ∧ IsCompact (Metric.closedBall x₀ δ) ∧ Metric.closedBall x₀ δ ⊆ conf n ∧
      ∀ {q : ℕ → Points n}, Tendsto q atTop (𝓝 x₀) →
        ∀ᶠ i in atTop, q i ∈ Metric.closedBall x₀ δ :=
  exists_compact_closedBall_subset_open (conf_open n) hx₀

/-- For any `Fields.Euclidean S`, fixed arity `n`, and fixed field tuple `v : Fin n → F.W`,
the correlator `x ↦ S n x v` is continuous at every separated configuration `x₀ ∈ conf n`. -/
theorem kernel_continuousAt_of_euclidean {F : Fields} {S : Fields.Kernel F}
    (hEuc : Fields.Euclidean S) {n : ℕ} (v : Fin n → F.W)
    {x₀ : Points n} (hx₀ : x₀ ∈ conf n) :
    ContinuousAt (fun x : Points n => S n x v) x₀ :=
  ((hEuc.smooth n v).continuousOn).continuousAt ((conf_open n).mem_nhds hx₀)

/-! ## 4. Main convergence theorems for `YM.Massive.Fields.Limit.evaluation` -/

/-- Under `Fields.Scaling S C P` alone (without using smoothness of `S` or assuming
`regulatorPositions C i (z i) ∈ conf n` for all `i`), if `regulatorPositions C i (z i) → x₀`
with `x₀ ∈ conf n`, then the discrepancy between `Fields.Limit.evaluation` and `S` evaluated
at the moving positions tends to `0`. -/
theorem evaluation_sub_kernel_tendsto_zero
    {C : Sequence} {P : Calibration C} {F : Fields} {S : Fields.Kernel F}
    (hScal : Fields.Scaling S C P)
    {n : ℕ} (d : Fin n → ℕ) (u : (j : Fin n) → UV.Label (d j)) (r : Fin n → Averaging)
    {z : ℕ → Fin n → Cover} {x₀ : Points n} (hx₀ : x₀ ∈ conf n)
    (hz : Tendsto (fun i => regulatorPositions C i (z i)) atTop (𝓝 x₀)) :
    Tendsto
      (fun i => evaluation C P d u r (z i) i -
        S n (regulatorPositions C i (z i)) (fun j => F.quotient (r j) (d j) (u j)))
      atTop (𝓝 0) :=
  tendsto_sub_zero_of_uniform_on_compacts
    (g := fun y : Points n => S n y (fun j => F.quotient (r j) (d j) (u j)))
    (p := fun i y => regulatorPositions C i y)
    (E := fun y i => evaluation C P d u r y i)
    (conf_open n) hx₀
    (fun K hK hKconf ε hε => hScal.uniform n d u r K hK hKconf ε hε) hz

/-- Main limit theorem: fixing arity `n`, labels `(d, u)`, and averaging data `r`, if
`S` satisfies `Fields.Scaling S C P` and `Fields.Euclidean S`, and regulator positions
`regulatorPositions C i (z i)` converge to a separated configuration `x₀ ∈ conf n`, then
`Fields.Limit.evaluation C P d u r (z i) i` converges to
`S n x₀ (fun j => F.quotient (r j) (d j) (u j))`. -/
theorem evaluation_tendsto_kernel
    {C : Sequence} {P : Calibration C} {F : Fields} {S : Fields.Kernel F}
    (hScal : Fields.Scaling S C P) (hEuc : Fields.Euclidean S)
    {n : ℕ} (d : Fin n → ℕ) (u : (j : Fin n) → UV.Label (d j)) (r : Fin n → Averaging)
    {z : ℕ → Fin n → Cover} {x₀ : Points n} (hx₀ : x₀ ∈ conf n)
    (hz : Tendsto (fun i => regulatorPositions C i (z i)) atTop (𝓝 x₀)) :
    Tendsto
      (fun i => evaluation C P d u r (z i) i)
      atTop (𝓝 (S n x₀ (fun j => F.quotient (r j) (d j) (u j)))) :=
  tendsto_eval_of_uniform_on_compacts
    (g := fun y : Points n => S n y (fun j => F.quotient (r j) (d j) (u j)))
    (p := fun i y => regulatorPositions C i y)
    (E := fun y i => evaluation C P d u r y i)
    (conf_open n) hx₀
    (kernel_continuousAt_of_euclidean hEuc (fun j => F.quotient (r j) (d j) (u j)) hx₀)
    (fun K hK hKconf ε hε => hScal.uniform n d u r K hK hKconf ε hε) hz

/-- For arity `n ≤ 1`, every `x₀ : Points n` automatically belongs to `conf n`, so the
domain hypothesis `x₀ ∈ conf n` is discharged automatically. -/
theorem evaluation_tendsto_kernel_of_le_one
    {C : Sequence} {P : Calibration C} {F : Fields} {S : Fields.Kernel F}
    (hScal : Fields.Scaling S C P) (hEuc : Fields.Euclidean S)
    {n : ℕ} (hn : n ≤ 1)
    (d : Fin n → ℕ) (u : (j : Fin n) → UV.Label (d j)) (r : Fin n → Averaging)
    {z : ℕ → Fin n → Cover} {x₀ : Points n}
    (hz : Tendsto (fun i => regulatorPositions C i (z i)) atTop (𝓝 x₀)) :
    Tendsto
      (fun i => evaluation C P d u r (z i) i)
      atTop (𝓝 (S n x₀ (fun j => F.quotient (r j) (d j) (u j)))) :=
  evaluation_tendsto_kernel hScal hEuc d u r (by rw [conf_eq_univ_of_le_one hn]; trivial) hz

/-- Combining `Fields.Scaling.coverage` with `evaluation_tendsto_kernel`: for every
separated configuration `x₀ ∈ conf n`, there exists a sequence of lattice covers
`z : ℕ → Fin n → Cover` whose regulator positions converge to `x₀` and along which
`Fields.Limit.evaluation` converges to `S n x₀ (fun j => F.quotient (r j) (d j) (u j))`. -/
theorem exists_cover_sequence_evaluation_tendsto_kernel
    {C : Sequence} {P : Calibration C} {F : Fields} {S : Fields.Kernel F}
    (hScal : Fields.Scaling S C P) (hEuc : Fields.Euclidean S)
    {n : ℕ} (d : Fin n → ℕ) (u : (j : Fin n) → UV.Label (d j)) (r : Fin n → Averaging)
    {x₀ : Points n} (hx₀ : x₀ ∈ conf n) :
    ∃ z : ℕ → Fin n → Cover,
      Tendsto (fun i => regulatorPositions C i (z i)) atTop (𝓝 x₀) ∧
      Tendsto (fun i => evaluation C P d u r (z i) i) atTop
        (𝓝 (S n x₀ (fun j => F.quotient (r j) (d j) (u j)))) := by
  rcases hScal.coverage n x₀ with ⟨z, hz⟩
  exact ⟨z, hz, evaluation_tendsto_kernel hScal hEuc d u r hx₀ hz⟩

/-- Pointwise uniqueness on `conf n`: if two kernels `S₁, S₂ : Fields.Kernel F` both
satisfy `Fields.Scaling` and `Fields.Euclidean` for the same `(C, P)`, then they agree on
all quotient field tuples `fun j => F.quotient (r j) (d j) (u j)` at every `x₀ ∈ conf n`. -/
theorem kernel_eq_on_conf_of_scaling_euclidean
    {C : Sequence} {P : Calibration C} {F : Fields} {S₁ S₂ : Fields.Kernel F}
    (hScal₁ : Fields.Scaling S₁ C P) (hEuc₁ : Fields.Euclidean S₁)
    (hScal₂ : Fields.Scaling S₂ C P) (hEuc₂ : Fields.Euclidean S₂)
    {n : ℕ} (d : Fin n → ℕ) (u : (j : Fin n) → UV.Label (d j)) (r : Fin n → Averaging)
    {x₀ : Points n} (hx₀ : x₀ ∈ conf n) :
    S₁ n x₀ (fun j => F.quotient (r j) (d j) (u j)) =
      S₂ n x₀ (fun j => F.quotient (r j) (d j) (u j)) := by
  rcases hScal₁.coverage n x₀ with ⟨z, hz⟩
  have h1 := evaluation_tendsto_kernel hScal₁ hEuc₁ d u r hx₀ hz
  have h2 := evaluation_tendsto_kernel hScal₂ hEuc₂ d u r hx₀ hz
  exact tendsto_nhds_unique h1 h2

/-- Exposed domain restriction on `Points n`: if `regulatorPositions C i (z i) → x₀` with
`x₀ ∉ conf n` (a colliding configuration, which exists whenever `2 ≤ n`), then every
compact subset `K ⊆ conf n` eventually excludes `regulatorPositions C i (z i)`. -/
theorem regulatorPositions_eventually_notMem_compact_of_notMem_conf
    {C : Sequence} {n : ℕ} {z : ℕ → Fin n → Cover} {x₀ : Points n}
    (hx₀ : x₀ ∉ conf n)
    (hz : Tendsto (fun i => regulatorPositions C i (z i)) atTop (𝓝 x₀))
    {K : Set (Points n)} (hK : IsCompact K) (hKconf : K ⊆ conf n) :
    ∀ᶠ i in atTop, regulatorPositions C i (z i) ∉ K :=
  eventually_notMem_compact_of_tendsto_notMem hx₀ hK hKconf hz

/--
**Summary:** Complete moving-position convergence and domain-condition characterization
for `YM.Massive.Fields.Limit.evaluation` under `Fields.Scaling` and `Fields.Euclidean`:
1. For any `x₀ ∈ conf n`, there is a sequence-independent radius `δ > 0` with compact
   `Metric.closedBall x₀ δ ⊆ conf n` that every sequence `q → x₀` eventually enters;
   for any cover sequence `z` with `regulatorPositions C i (z i) → x₀`, the
   moving-position discrepancy
   `evaluation C P d u r (z i) i - S n (regulatorPositions C i (z i)) v` tends to `0`, and
   `evaluation C P d u r (z i) i` tends to `S n x₀ v` (with `v j := F.quotient (r j) (d j) (u j)`);
2. `Fields.Scaling.coverage` provides such a cover sequence at every `x₀ ∈ conf n`;
3. When `regulatorPositions C i (z i) → x₀` with `x₀ ∉ conf n`, every compact `K ⊆ conf n`
   eventually excludes `regulatorPositions C i (z i)`, while `conf n = Set.univ` for `n ≤ 1`
   and `0 ∉ conf n` for `2 ≤ n`.
- **Upstream Source:** `YM.Massive.Target.Euclidean` (`Fields`, `Fields.Kernel`,
  `Fields.Euclidean`, `Fields.Euclidean.smooth`, `Fields.Scaling`, `Fields.Scaling.uniform`,
  `Fields.Scaling.coverage`, `Fields.Limit.regulatorPositions`, `Fields.Limit.evaluation`),
  `YM.Space.Configurations` (`Points`, `conf`, `conf_open`), `YM.Massive.Target.Tower`
  (`Sequence`), `YM.Massive.Target.Calibration` (`Calibration`, `Averaging`),
  `YM.Massive.Target.Labels` (`UV.Label`), `YM.Lattice.Site` (`Cover`).
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/
theorem moving_positions_evaluation_limit_characterization
    {C : Sequence} {P : Calibration C} {F : Fields} {S : Fields.Kernel F}
    (hScal : Fields.Scaling S C P) (hEuc : Fields.Euclidean S)
    {n : ℕ} (d : Fin n → ℕ) (u : (j : Fin n) → UV.Label (d j)) (r : Fin n → Averaging) :
    (∀ {x₀ : Points n}, x₀ ∈ conf n →
      (∃ δ : ℝ, 0 < δ ∧ IsCompact (Metric.closedBall x₀ δ) ∧ Metric.closedBall x₀ δ ⊆ conf n ∧
        ∀ {q : ℕ → Points n}, Tendsto q atTop (𝓝 x₀) →
          ∀ᶠ i in atTop, q i ∈ Metric.closedBall x₀ δ) ∧
      (∀ {z : ℕ → Fin n → Cover},
        Tendsto (fun i => regulatorPositions C i (z i)) atTop (𝓝 x₀) →
        Tendsto
          (fun i => evaluation C P d u r (z i) i -
            S n (regulatorPositions C i (z i)) (fun j => F.quotient (r j) (d j) (u j)))
          atTop (𝓝 0) ∧
        Tendsto (fun i => evaluation C P d u r (z i) i) atTop
          (𝓝 (S n x₀ (fun j => F.quotient (r j) (d j) (u j))))) ∧
      (∃ z : ℕ → Fin n → Cover,
        Tendsto (fun i => regulatorPositions C i (z i)) atTop (𝓝 x₀) ∧
        Tendsto (fun i => evaluation C P d u r (z i) i) atTop
          (𝓝 (S n x₀ (fun j => F.quotient (r j) (d j) (u j)))))) ∧
    (∀ {x₀ : Points n} {z : ℕ → Fin n → Cover}, x₀ ∉ conf n →
      Tendsto (fun i => regulatorPositions C i (z i)) atTop (𝓝 x₀) →
      ∀ (K : Set (Points n)), IsCompact K → K ⊆ conf n →
        ∀ᶠ i in atTop, regulatorPositions C i (z i) ∉ K) ∧
    ((n ≤ 1 → conf n = Set.univ) ∧ (2 ≤ n → (0 : Points n) ∉ conf n)) :=
  ⟨fun hx₀ =>
    ⟨exists_compact_closedBall_subset_conf hx₀,
     fun hz =>
       ⟨evaluation_sub_kernel_tendsto_zero hScal d u r hx₀ hz,
        evaluation_tendsto_kernel hScal hEuc d u r hx₀ hz⟩,
     exists_cover_sequence_evaluation_tendsto_kernel hScal hEuc d u r hx₀⟩,
   fun hx₀ hz _K hK hKconf =>
    regulatorPositions_eventually_notMem_compact_of_notMem_conf hx₀ hz hK hKconf,
   ⟨conf_eq_univ_of_le_one, zero_notMem_conf_of_two_le⟩⟩

def t002_05_provenance : LeanProvenance where
  localDecl := ``moving_positions_evaluation_limit_characterization
  sources := [
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Kernel },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Euclidean },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Euclidean.smooth },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Scaling },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Scaling.uniform },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Scaling.coverage },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Limit.regulatorPositions },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Limit.evaluation },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.Points },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.conf },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.conf_open },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence },
    { moduleName := `YM.Massive.Target.Calibration, declaration := ``YM.Massive.Calibration },
    { moduleName := `YM.Massive.Target.Calibration, declaration := ``YM.Massive.Averaging },
    { moduleName := `YM.Massive.Target.Labels, declaration := ``YM.Massive.UV.Label },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Cover }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_05_provenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_05
