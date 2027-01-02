import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_27

/-!
# 4D Lattice Contact-vs-Separated Susceptibility Decomposition, Clipped-Cell Annulus Bound, and Two Continuum Scenarios

Upgrades `T002-26` from 2D to 4D and combines with `T002-27`'s 4D radial annulus
integrals to formalize:
1. Under explicit 4D lattice hypotheses (`LatticeCorrelator4D`: `a > 0`, `q2 ≥ 0`,
   `F_a(z) ≥ 0` for `z ≠ 0`, summability of `∑_{z ≠ 0} a⁴ F_a(z)`, and `χ_t^a ≥ 0`),
   the discrete 4D lattice topological susceptibility decomposition
   `χ_t^a = a⁻⁴ ⟨q(0)²⟩ - ∑_{z ≠ 0} a⁴ F_a(z)` (`Aguado:2005kp#EQ-12`), together with
   the exact unscaled `a⁸` contact bound `∑_{z ≠ 0} a⁸ F_a(z) ≤ ⟨q(0)²⟩`, a concrete
   counterexample at `a = 1/2` showing `∑_{z ≠ 0} a⁴ F_a(z) ≤ ⟨q(0)²⟩` can fail, and
   the exact characterization `0 < ⟨q(0)²⟩ ↔ 0 < χ_t^a ∨ ∃ z ≠ 0, 0 < F_a(z)`.
2. For `a > 0`, the 4D half-open hypercube tiling `C_z = a z + [-a/2, a/2)⁴`, showing
   that `max_{y ∈ C_0} ‖y‖ = a` is attained at the corner `(-a/2, -a/2, -a/2, -a/2) ∈ C_0`,
   that strict clearance `0 < a < ε` gives set disjointness `A(ε, Λ) ∩ C_0 = ∅`, and
   that non-strict clearance `0 < a ≤ ε` already yields `volume (A(ε, Λ) ∩ C_0) = 0`.
3. The 4D piecewise-constant clipped-cell annulus upper bound
   `∫⁻_A ENNReal.ofReal (cellExt4 a F) ≤ ENNReal.ofReal L.separatedSum` (a lower bound
   on `separatedSum`) and conditional factor-of-2 continuum annulus bound
   `∫_{ε ≤ |y| ≤ Λ} F₀(y) d⁴y ≤ 2 a⁻⁴ ⟨q(0)²⟩` (`Aguado:2005kp#EQ-13`), valid for all `0 < a ≤ ε` under `q2 ≥ 0`, full-lattice
   positivity `F_a(z) ≥ 0` (`z ≠ 0`), summability, `χ_t^a ≥ 0`, integrability of `F₀`
   on the annulus, and a.e. relative uniformity `|cellExt4 a F - F₀| ≤ F₀ / 2` (which
   automatically implies `0 ≤ F₀` a.e.), plus the perturbative contact bounds
   `∫_A F₀ ≤ 2 c_pt / (β² a⁴)` and `a⁴ ∫_A F₀ ≤ 2 c_pt / β²` under `0 < β` and
   `⟨q(0)²⟩ ≤ c_pt / β²` (`ASSUMP-11`).
4. The two scenarios of `Aguado:2005kp#CLAIM-06` when combined with `T002-27`'s 4D
   radial annulus integrals along a nontrivial filter `l` (`l.NeBot`, needed for
   the necessity/contradiction/biconditional directions) with `a → 0⁺` (and fixed
   `d, Λ > 0`, plus `μ > 0`, `μ Λ < 1` for logarithmic profiles):
   - **Scenario A (`β → +∞`):** Eventual validity of the combined 4D radial annulus bound
     `a⁴ * I_4(a d, Λ; c₀, μ, 0) ≤ 2 c_pt / β²` (the radial integral of `c₀ |x|⁻⁸`,
     `c₀ > 0`) is contradictory for any `c_pt, μ : ℝ`; under logarithmic scaling
     `β / |log a| → K > 0`, double-log softening (`γ = 2`, `μ > 0`, `μ Λ < 1`, real
     `c, c_pt`) requires `π² c / (2 d⁴) ≤ 2 c_pt / K²` and holds strictly eventually
     under strict inequality `<`, while single-log softening (`γ = 1`, `c > 0`, `μ > 0`,
     `μ Λ < 1`) makes `a⁴ * I_4` strictly exceed `2 c_pt / β²` eventually for every
     `c_pt : ℝ`.
   - **Scenario B (`β → β_c⁻` with `0 < β_c < ∞`):** For the exact 4D power-law profile
     (`γ = 0`, `c₀ > 0`, real `c_pt, μ`), eventual validity of the combined bound holds
     if and only if `π² c₀ / (2 d⁴) ≤ 2 c_pt / β_c²`.

All lattice positivity, uniformity, contact-bound, and radial-comparison hypotheses are
kept explicit; nonperturbative 4D Yang-Mills renormalization and continuum existence of
`F₀` or `χ_t` are left separate.

- **Inspire Key:** `Aguado:2005kp` (`hep-lat/0503015v2`)
- **LaTeX Sources:**
  - `main.tex:L370-L374` (`Aguado:2005kp#EQ-12`)
  - `main.tex:L381-L386` (`Aguado:2005kp#EQ-13`)
  - `main.tex:L387-L392` (`Aguado:2005kp#CLAIM-06`)
- **Assumptions:** `Aguado:2005kp#ASSUMP-03`, `#ASSUMP-10`, `#ASSUMP-11`, `#ASSUMP-12`
- **Validity Limits:** `Aguado:2005kp#LIMIT-01`, `#LIMIT-03`, `#LIMIT-05`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

noncomputable section

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_32

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Real

/-! ### Section 1: 4D Lattice Geometry and Clipped-Cell Partition -/

/-- Integer lattice site in 4D (`ℤ⁴`). -/
abbrev Site4D := Fin 4 → ℤ

/-- Continuum Euclidean 4-space `ℝ⁴` equipped with product Lebesgue measure. -/
abbrev Space4D := Fin 4 → ℝ

/-- Euclidean norm `‖y‖ = √(∑_{i=0}^3 y_i²)` on `Space4D`. -/
def euclNorm4 (y : Space4D) : ℝ :=
  Real.sqrt (∑ i : Fin 4, (y i) ^ 2)

/-- Closed 4D spherical annulus `{y ∈ ℝ⁴ | ε ≤ ‖y‖ ≤ Λ}`. -/
def annulus4 (ε Λ : ℝ) : Set Space4D :=
  {y : Space4D | ε ≤ euclNorm4 y ∧ euclNorm4 y ≤ Λ}

/-- Half-open 4D hypercube cell `a z + [-a/2, a/2)⁴` centered at `a z`. -/
def cell4 (a : ℝ) (z : Site4D) : Set Space4D :=
  Set.univ.pi fun i : Fin 4 => Ico ((z i : ℝ) * a - a / 2) ((z i : ℝ) * a + a / 2)

/-- Unique cell index assigning each continuum point `y ∈ ℝ⁴` to its half-open cell
for positive spacing `a > 0`. -/
def cellIndex4 (a : ℝ) (y : Space4D) : Site4D :=
  fun i : Fin 4 => ⌊y i / a + 1 / 2⌋

/-- Piecewise-constant extension of a discrete 4D lattice function `F` to `ℝ⁴`. -/
def cellExt4 (a : ℝ) (F : Site4D → ℝ) : Space4D → ℝ :=
  fun y => F (cellIndex4 a y)

/-- For `a > 0`, the unique corner `(-a/2, -a/2, -a/2, -a/2)` attaining maximum Euclidean
norm `a` in `cell4 a 0`. -/
def originCorner (a : ℝ) : Space4D :=
  fun _ => -(a / 2)

theorem measurable_euclNorm4 : Measurable euclNorm4 := by
  unfold euclNorm4
  refine Real.continuous_sqrt.measurable.comp ?_
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (measurable_pi_apply i).pow_const 2

theorem measurableSet_annulus4 (ε Λ : ℝ) : MeasurableSet (annulus4 ε Λ) := by
  unfold annulus4
  exact (measurableSet_le measurable_const measurable_euclNorm4).inter
    (measurableSet_le measurable_euclNorm4 measurable_const)

theorem measurableSet_cell4 (a : ℝ) (z : Site4D) : MeasurableSet (cell4 a z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cell4 {a : ℝ} (ha : 0 < a) (z : Site4D) :
    volume (cell4 a z) = ENNReal.ofReal (a ^ 4) := by
  unfold cell4
  rw [MeasureTheory.volume_pi_pi]
  have hcoord : ∀ i : Fin 4,
      volume (Ico ((z i : ℝ) * a - a / 2) ((z i : ℝ) * a + a / 2)) = ENNReal.ofReal a := by
    intro i
    rw [Real.volume_Ico]
    congr 1
    ring
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow ha.le]

theorem mem_cell4_iff_cellIndex4 {a : ℝ} (ha : 0 < a) (z : Site4D) (y : Space4D) :
    y ∈ cell4 a z ↔ cellIndex4 a y = z := by
  unfold cell4 cellIndex4
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, mem_Ico, funext_iff, Int.floor_eq_iff]
  constructor
  · intro h i
    obtain ⟨hl, hu⟩ := h i
    constructor
    · have : (z i : ℝ) - 1 / 2 ≤ y i / a := (le_div_iff₀ ha).mpr (by linarith)
      linarith
    · have : y i / a < (z i : ℝ) + 1 / 2 := (div_lt_iff₀ ha).mpr (by linarith)
      linarith
  · intro h i
    obtain ⟨hl, hu⟩ := h i
    constructor
    · have : (z i : ℝ) - 1 / 2 ≤ y i / a := by linarith
      have := (le_div_iff₀ ha).mp this
      linarith
    · have : y i / a < (z i : ℝ) + 1 / 2 := by linarith
      have := (div_lt_iff₀ ha).mp this
      linarith

theorem pairwise_disjoint_cell4 {a : ℝ} (ha : 0 < a) :
    Pairwise (fun z₁ z₂ : Site4D => Disjoint (cell4 a z₁) (cell4 a z₂)) := by
  intro z₁ z₂ hne
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [mem_cell4_iff_cellIndex4 ha] at hy1 hy2
  exact hne (hy1.symm.trans hy2)

theorem iUnion_cell4 {a : ℝ} (ha : 0 < a) :
    (⋃ z : Site4D, cell4 a z) = Set.univ := by
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨cellIndex4 a y, (mem_cell4_iff_cellIndex4 ha (cellIndex4 a y) y).mpr rfl⟩

/-- For `a > 0`, every point `y` in the origin cell `cell4 a 0 = [-a/2, a/2)⁴` has
Euclidean norm at most `a`. -/
theorem euclNorm4_le_of_mem_origin_cell {a : ℝ} (ha : 0 < a) {y : Space4D}
    (hy : y ∈ cell4 a 0) : euclNorm4 y ≤ a := by
  have hcoord : ∀ i : Fin 4, (y i) ^ 2 ≤ (a / 2) ^ 2 := by
    intro i
    have hi := hy i (mem_univ i)
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_sub, zero_add, mem_Ico] at hi
    have habs : |y i| ≤ a / 2 := abs_le.mpr ⟨hi.1, hi.2.le⟩
    exact sq_le_sq.mpr (by simpa [abs_of_pos (half_pos ha)] using habs)
  have hsum : ∑ i : Fin 4, (y i) ^ 2 ≤ a ^ 2 := by
    calc ∑ i : Fin 4, (y i) ^ 2
        ≤ ∑ _i : Fin 4, (a / 2) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = 4 * (a / 2) ^ 2 := by simp
      _ = a ^ 2 := by ring
  unfold euclNorm4
  exact Real.sqrt_le_iff.mpr ⟨ha.le, hsum⟩

/-- For `a > 0`, the corner `originCorner a = (-a/2, -a/2, -a/2, -a/2)` lies in `cell4 a 0`
and has Euclidean norm `a` (hence, with `euclNorm4_le_of_mem_origin_cell`, attains the maximum
norm in `cell4 a 0`; see `origin_cell_not_disjoint_at_eq` for non-disjointness at `0 < a ≤ Λ`). -/
theorem origin_cell_corner_witness {a : ℝ} (ha : 0 < a) :
    originCorner a ∈ cell4 a 0 ∧ euclNorm4 (originCorner a) = a := by
  refine ⟨?_, ?_⟩
  · intro i _
    simp only [originCorner, Pi.zero_apply, Int.cast_zero, zero_mul, zero_sub, zero_add, mem_Ico]
    exact ⟨le_rfl, by linarith⟩
  · unfold euclNorm4 originCorner
    have hsum : ∑ _i : Fin 4, (-(a / 2)) ^ 2 = a ^ 2 := by
      simp
      ring
    rw [hsum, Real.sqrt_sq ha.le]

/-- At `ε = a ≤ Λ` with `a > 0`, `originCorner a` lies in `annulus4 a Λ ∩ cell4 a 0`. -/
theorem origin_cell_not_disjoint_at_eq {a Λ : ℝ} (ha : 0 < a) (hΛ : a ≤ Λ) :
    originCorner a ∈ annulus4 a Λ ∩ cell4 a 0 := by
  obtain ⟨hmem, hnorm⟩ := origin_cell_corner_witness ha
  exact ⟨⟨by rw [hnorm], by rw [hnorm]; exact hΛ⟩, hmem⟩

/-- For `0 < a < ε`, strict clearance gives set disjointness `Disjoint (annulus4 ε Λ) (cell4 a 0)`. -/
theorem origin_cell_disjoint_annulus4 {a ε Λ : ℝ} (ha : 0 < a) (hsep : a < ε) :
    Disjoint (annulus4 ε Λ) (cell4 a 0) := by
  rw [Set.disjoint_left]
  intro y hyA hyC
  exact not_lt_of_ge (le_trans hyA.1 (euclNorm4_le_of_mem_origin_cell ha hyC)) hsep

/-- Under `0 < a ≤ ε` (`d ≥ 1` in `Aguado:2005kp#ASSUMP-12`), the intersection
`annulus4 ε Λ ∩ cell4 a 0` is contained in the singleton `{originCorner a}` (and therefore
has Lebesgue measure zero by `volume_annulus4_inter_origin_cell_eq_zero`). -/
theorem annulus4_inter_origin_cell_subset_singleton {a ε Λ : ℝ} (ha : 0 < a) (hsep : a ≤ ε) :
    annulus4 ε Λ ∩ cell4 a 0 ⊆ {originCorner a} := by
  intro y ⟨hyA, hyC⟩
  rw [Set.mem_singleton_iff]
  have hnorm_eq : euclNorm4 y = a :=
    le_antisymm (euclNorm4_le_of_mem_origin_cell ha hyC) (le_trans hsep hyA.1)
  have hsum_eq : ∑ i : Fin 4, (y i) ^ 2 = ∑ _i : Fin 4, (a / 2) ^ 2 := by
    have hsq : (euclNorm4 y) ^ 2 = a ^ 2 := by rw [hnorm_eq]
    have hnn : 0 ≤ ∑ i : Fin 4, (y i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg (y i)
    rw [euclNorm4, Real.sq_sqrt hnn] at hsq
    simp [hsq]
    ring
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin 4)), (y i) ^ 2 ≤ (a / 2) ^ 2 := by
    intro i _
    have hi := hyC i (mem_univ i)
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_sub, zero_add, mem_Ico] at hi
    have habs : |y i| ≤ a / 2 := abs_le.mpr ⟨hi.1, hi.2.le⟩
    exact sq_le_sq.mpr (by simpa [abs_of_pos (half_pos ha)] using habs)
  have hsq_eq : ∀ i : Fin 4, (y i) ^ 2 = (a / 2) ^ 2 := by
    intro i
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i (Finset.mem_univ i)
  ext i
  have hi := hyC i (mem_univ i)
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, zero_sub, zero_add, mem_Ico] at hi
  have hcases : y i = a / 2 ∨ y i = -(a / 2) := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq_eq i)
  rcases hcases with hpos | hneg
  · exact absurd hpos hi.2.ne
  · exact hneg

theorem volume_annulus4_inter_origin_cell_eq_zero {a ε Λ : ℝ} (ha : 0 < a) (hsep : a ≤ ε) :
    volume (annulus4 ε Λ ∩ cell4 a 0) = 0 :=
  measure_mono_null (annulus4_inter_origin_cell_subset_singleton ha hsep) (measure_singleton _)

/-! ### Section 2: 4D Lattice Susceptibility Decomposition and Contact Bounds (`EQ-12`) -/

/-- Explicit hypothesis bundle for a 4D lattice topological density correlator with
positive spacing `a > 0`, nonnegative contact variance `q2 ≥ 0`, reflection positivity
(`F_a(z) ≥ 0` for `z ≠ 0`), summability of `∑_{z ≠ 0} a⁴ F_a(z)`, and susceptibility
nonnegativity `χ_t^a ≥ 0` (`Aguado:2005kp#ASSUMP-03`, `#ASSUMP-10`, `#EQ-12`). -/
structure LatticeCorrelator4D where
  a : ℝ
  ha : 0 < a
  q2 : ℝ
  hq2_nonneg : 0 ≤ q2
  F : Site4D → ℝ
  hRP : ∀ z : Site4D, z ≠ 0 → 0 ≤ F z
  hSummable : Summable (fun z : {z : Site4D // z ≠ 0} => a ^ 4 * F z.1)
  hChiNonneg : 0 ≤ a⁻¹ ^ 4 * q2 - ∑' z : {z : Site4D // z ≠ 0}, a ^ 4 * F z.1

/-- Separated 4D lattice sum `∑_{z ≠ 0} a⁴ F_a(z)`. -/
def LatticeCorrelator4D.separatedSum (L : LatticeCorrelator4D) : ℝ :=
  ∑' z : {z : Site4D // z ≠ 0}, L.a ^ 4 * L.F z.1

/-- Rescaled 4D lattice topological susceptibility (`Aguado:2005kp#EQ-12`):
`χ_t^a = a⁻⁴ ⟨q(0)²⟩ - ∑_{z ≠ 0} a⁴ F_a(z)`. -/
def LatticeCorrelator4D.chiT (L : LatticeCorrelator4D) : ℝ :=
  L.a⁻¹ ^ 4 * L.q2 - L.separatedSum

/-- `Aguado:2005kp#EQ-12`: for any `L : LatticeCorrelator4D`, exact 4D decomposition
`L.chiT = a⁻⁴ q2 - separatedSum`, `0 ≤ L.chiT`, and two-sided bounds
`0 ≤ ∑_{z ≠ 0} a⁴ F_a(z) ≤ a⁻⁴ ⟨q(0)²⟩`. -/
theorem chiT_decomp_and_bounds (L : LatticeCorrelator4D) :
    L.chiT = L.a⁻¹ ^ 4 * L.q2 - L.separatedSum ∧
    0 ≤ L.chiT ∧
    0 ≤ L.separatedSum ∧
    L.separatedSum ≤ L.a⁻¹ ^ 4 * L.q2 := by
  refine ⟨rfl, L.hChiNonneg, ?_, ?_⟩
  · exact tsum_nonneg fun z => mul_nonneg (pow_nonneg L.ha.le 4) (L.hRP z.1 z.2)
  · unfold LatticeCorrelator4D.separatedSum
    linarith [L.hChiNonneg]

/-- For any `L : LatticeCorrelator4D`, exact unscaled 4D contact bound with `a⁸` weight:
`∑_{z ≠ 0} a⁸ F_a(z) ≤ ⟨q(0)²⟩`. -/
theorem unscaled_contact_bound_a8 (L : LatticeCorrelator4D) :
    ∑' z : {z : Site4D // z ≠ 0}, L.a ^ 8 * L.F z.1 ≤ L.q2 := by
  have hfac : (fun z : {z : Site4D // z ≠ 0} => L.a ^ 8 * L.F z.1) =
      fun z => L.a ^ 4 * (L.a ^ 4 * L.F z.1) := by
    ext z; ring
  rw [hfac, tsum_mul_left]
  have hsep : L.separatedSum ≤ L.a⁻¹ ^ 4 * L.q2 := (chiT_decomp_and_bounds L).2.2.2
  have hmul := mul_le_mul_of_nonneg_left hsep (pow_nonneg L.ha.le 4)
  have hne : L.a ≠ 0 := L.ha.ne'
  calc L.a ^ 4 * L.separatedSum
      ≤ L.a ^ 4 * (L.a⁻¹ ^ 4 * L.q2) := hmul
    _ = L.q2 := by field_simp [hne]

/-- Concrete 4D counterexample at `a = 1/2` showing that `∑_{z ≠ 0} a⁴ F_a(z) ≤ ⟨q(0)²⟩`
can fail (`separatedSum = 2 > 1 = q2`) while `EQ-12` (`chiT = 14 ≥ 0`) and the exact `a⁸`
contact bound (`1/8 ≤ 1`) hold. -/
theorem separatedSum_gt_q2_counterexample :
    ∃ L : LatticeCorrelator4D,
      L.a = 1 / 2 ∧
      L.q2 = 1 ∧
      L.separatedSum = 2 ∧
      L.chiT = 14 ∧
      ∑' z : {z : Site4D // z ≠ 0}, L.a ^ 8 * L.F z.1 = 1 / 8 ∧
      L.q2 < L.separatedSum := by
  let e0 : Site4D := ![1, 0, 0, 0]
  have he0 : e0 ≠ 0 := by decide
  let F : Site4D → ℝ := fun z => if z = e0 then 32 else 0
  have hsum : ∑' z : {z : Site4D // z ≠ 0}, ((1 / 2 : ℝ) ^ 4) * F z.1 = 2 := by
    rw [tsum_eq_single ⟨e0, he0⟩]
    · simp [F]; norm_num
    · intro z hz
      have hne : z.1 ≠ e0 := fun h => hz (Subtype.ext h)
      simp [F, hne]
  have hsum8 : ∑' z : {z : Site4D // z ≠ 0}, ((1 / 2 : ℝ) ^ 8) * F z.1 = 1 / 8 := by
    rw [tsum_eq_single ⟨e0, he0⟩]
    · simp [F]; norm_num
    · intro z hz
      have hne : z.1 ≠ e0 := fun h => hz (Subtype.ext h)
      simp [F, hne]
  have hSummable : Summable (fun z : {z : Site4D // z ≠ 0} => ((1 / 2 : ℝ) ^ 4) * F z.1) := by
    apply summable_of_ne_finset_zero (s := {⟨e0, he0⟩})
    intro z hz
    simp only [Finset.mem_singleton] at hz
    have hne : z.1 ≠ e0 := fun h => hz (Subtype.ext h)
    simp [F, hne]
  let L : LatticeCorrelator4D :=
    { a := 1 / 2
      ha := by norm_num
      q2 := 1
      hq2_nonneg := by norm_num
      F := F
      hRP := fun z _ => by unfold F; split_ifs <;> norm_num
      hSummable := hSummable
      hChiNonneg := by rw [hsum]; norm_num }
  refine ⟨L, rfl, rfl, hsum, ?_, hsum8, ?_⟩
  · unfold LatticeCorrelator4D.chiT LatticeCorrelator4D.separatedSum
    change ((1 / 2 : ℝ)⁻¹ ^ 4) * 1 - ∑' z : {z : Site4D // z ≠ 0}, ((1 / 2 : ℝ) ^ 4) * F z.1 = 14
    rw [hsum]; norm_num
  · rw [show L.separatedSum = 2 from hsum]; norm_num

/-- For any `L : LatticeCorrelator4D`, exact positivity characterization for the 4D
contact variance `⟨q(0)²⟩`: `0 < ⟨q(0)²⟩ ↔ 0 < χ_t^a ∨ ∃ z ≠ 0, 0 < F_a(z)`. -/
theorem contact_term_pos_iff (L : LatticeCorrelator4D) :
    0 < L.q2 ↔ 0 < L.chiT ∨ ∃ z : Site4D, z ≠ 0 ∧ 0 < L.F z := by
  have ha4 : 0 < L.a ^ 4 := pow_pos L.ha 4
  have hainv4 : 0 < L.a⁻¹ ^ 4 := pow_pos (inv_pos.mpr L.ha) 4
  have hbounds := chiT_decomp_and_bounds L
  constructor
  · intro hq2
    by_cases hchi : 0 < L.chiT
    · exact Or.inl hchi
    · right
      have hchi0 : L.chiT = 0 := le_antisymm (not_lt.mp hchi) hbounds.2.1
      have hsep_pos : 0 < L.separatedSum := by
        have : L.separatedSum = L.a⁻¹ ^ 4 * L.q2 := by linarith [hbounds.1, hchi0]
        rw [this]
        exact mul_pos hainv4 hq2
      by_contra hno
      push Not at hno
      have hzero : L.separatedSum = 0 := by
        unfold LatticeCorrelator4D.separatedSum
        have hfun : (fun z : {z : Site4D // z ≠ 0} => L.a ^ 4 * L.F z.1) = fun _ => (0 : ℝ) := by
          ext z
          have hf0 : L.F z.1 = 0 := le_antisymm (hno z.1 z.2) (L.hRP z.1 z.2)
          simp [hf0]
        rw [hfun, tsum_zero]
      linarith
  · rintro (hchi | ⟨z₀, hz₀, hpos⟩)
    · have hprod : 0 < L.a⁻¹ ^ 4 * L.q2 := by linarith [hbounds.1, hbounds.2.2.1]
      exact pos_of_mul_pos_right hprod hainv4.le
    · have hle : L.a ^ 4 * L.F z₀ ≤ L.separatedSum :=
        L.hSummable.le_tsum ⟨z₀, hz₀⟩ (fun z _ => mul_nonneg ha4.le (L.hRP z.1 z.2))
      have hsep_pos : 0 < L.separatedSum := lt_of_lt_of_le (mul_pos ha4 hpos) hle
      have hprod : 0 < L.a⁻¹ ^ 4 * L.q2 := lt_of_lt_of_le hsep_pos hbounds.2.2.2
      exact pos_of_mul_pos_right hprod hainv4.le

/-- For any `L : LatticeCorrelator4D`, any strictly positive separated correlator value
`F_a(z₀) > 0` (`z₀ ≠ 0`) forces a strictly positive 4D contact term `⟨q(0)²⟩ > 0`. -/
theorem contact_term_strictly_positive (L : LatticeCorrelator4D)
    {z₀ : Site4D} (hz₀ : z₀ ≠ 0) (hpos : 0 < L.F z₀) : 0 < L.q2 :=
  (contact_term_pos_iff L).mpr (Or.inr ⟨z₀, hz₀, hpos⟩)

/-! ### Section 3: 4D Clipped-Cell Annulus Bound (`EQ-13`) -/

/-- 4D clipped-cell upper bound for `Aguado:2005kp#EQ-13`. For any `L : LatticeCorrelator4D`
and `L.a ≤ ε` (including the sharp threshold `ε = a`, i.e. `d = 1`), `annulus4 ε Λ ∩ cell4 a 0`
has Lebesgue measure zero, so `cellExt4 a F` is nonnegative a.e. on `annulus4 ε Λ` and
`∫⁻_{annulus4 ε Λ} ENNReal.ofReal (cellExt4 a F) ≤ ENNReal.ofReal L.separatedSum`. -/
theorem lintegral_cellExt4_le_separatedSum (L : LatticeCorrelator4D) {ε Λ : ℝ}
    (hsep : L.a ≤ ε) :
    ∫⁻ y in annulus4 ε Λ, ENNReal.ofReal (cellExt4 L.a L.F y) ≤
      ENNReal.ofReal L.separatedSum := by
  let A := annulus4 ε Λ
  have hA_eq : A = ⋃ z : Site4D, (A ∩ cell4 L.a z) := by
    ext y
    constructor
    · intro hy
      exact mem_iUnion.mpr ⟨cellIndex4 L.a y, hy, (mem_cell4_iff_cellIndex4 L.ha _ y).mpr rfl⟩
    · intro hy
      obtain ⟨_, hyA, _⟩ := mem_iUnion.mp hy
      exact hyA
  have hdisj : Pairwise (fun z₁ z₂ : Site4D => Disjoint (A ∩ cell4 L.a z₁) (A ∩ cell4 L.a z₂)) := by
    intro z₁ z₂ hne
    exact (pairwise_disjoint_cell4 L.ha hne).mono inter_subset_right inter_subset_right
  have hmeas : ∀ z : Site4D, MeasurableSet (A ∩ cell4 L.a z) :=
    fun z => (measurableSet_annulus4 ε Λ).inter (measurableSet_cell4 L.a z)
  have hsplit : A \ cell4 L.a 0 = ⋃ z : {z : Site4D // z ≠ 0}, (A ∩ cell4 L.a z.1) := by
    ext y
    constructor
    · rintro ⟨hyA, hyNot0⟩
      refine mem_iUnion.mpr ⟨⟨cellIndex4 L.a y, ?_⟩, hyA, (mem_cell4_iff_cellIndex4 L.ha _ y).mpr rfl⟩
      intro h0
      exact hyNot0 ((mem_cell4_iff_cellIndex4 L.ha 0 y).mpr h0)
    · intro hy
      obtain ⟨z, hyA, hyC⟩ := mem_iUnion.mp hy
      refine ⟨hyA, ?_⟩
      intro hy0
      exact Set.disjoint_left.mp (pairwise_disjoint_cell4 L.ha z.2) hyC hy0
  have hdisj_nz : Pairwise (fun z₁ z₂ : {z : Site4D // z ≠ 0} =>
      Disjoint (A ∩ cell4 L.a z₁.1) (A ∩ cell4 L.a z₂.1)) := by
    intro z₁ z₂ hne
    exact hdisj (Subtype.coe_ne_coe.mpr hne)
  have hmeas_nz : ∀ z : {z : Site4D // z ≠ 0}, MeasurableSet (A ∩ cell4 L.a z.1) :=
    fun z => hmeas z.1
  have hdiff_ae : (A \ cell4 L.a 0 : Set Space4D) =ᵐ[volume] A := by
    have hsub : A \ (A \ cell4 L.a 0) = A ∩ cell4 L.a 0 := by
      ext y; simp
    have hsub2 : (A \ cell4 L.a 0) \ A = ∅ := by
      ext y; simp
    exact MeasureTheory.ae_eq_set.mpr
      ⟨by rw [hsub2]; exact measure_empty,
       by rw [hsub]; exact volume_annulus4_inter_origin_cell_eq_zero L.ha hsep⟩
  calc ∫⁻ y in A, ENNReal.ofReal (cellExt4 L.a L.F y)
      = ∫⁻ y in A \ cell4 L.a 0, ENNReal.ofReal (cellExt4 L.a L.F y) :=
          (setLIntegral_congr hdiff_ae).symm
    _ = ∑' z : {z : Site4D // z ≠ 0},
          ∫⁻ y in A ∩ cell4 L.a z.1, ENNReal.ofReal (cellExt4 L.a L.F y) := by
            rw [hsplit]
            exact lintegral_iUnion hmeas_nz hdisj_nz _
    _ = ∑' z : {z : Site4D // z ≠ 0},
          ENNReal.ofReal (L.F z.1) * volume (A ∩ cell4 L.a z.1) := by
            congr 1; ext z
            have hconst : EqOn (fun y => ENNReal.ofReal (cellExt4 L.a L.F y))
                (fun _ => ENNReal.ofReal (L.F z.1)) (A ∩ cell4 L.a z.1) := by
              intro y hy
              simp only [cellExt4, (mem_cell4_iff_cellIndex4 L.ha z.1 y).mp hy.2]
            rw [setLIntegral_congr_fun (hmeas_nz z) hconst, setLIntegral_const]
    _ ≤ ∑' z : {z : Site4D // z ≠ 0},
          ENNReal.ofReal (L.F z.1) * volume (cell4 L.a z.1) := by
            exact ENNReal.tsum_le_tsum fun z => by
              gcongr
              exact inter_subset_right
    _ = ∑' z : {z : Site4D // z ≠ 0},
          ENNReal.ofReal (L.a ^ 4 * L.F z.1) := by
            congr 1; ext z
            rw [volume_cell4 L.ha z.1, ← ENNReal.ofReal_mul (L.hRP z.1 z.2), mul_comm]
    _ = ENNReal.ofReal L.separatedSum := by
            rw [LatticeCorrelator4D.separatedSum]
            symm
            exact ENNReal.ofReal_tsum_of_nonneg
              (fun z => mul_nonneg (pow_nonneg L.ha.le 4) (L.hRP z.1 z.2)) L.hSummable

/-- `Aguado:2005kp#EQ-13`: for any `L : LatticeCorrelator4D` (so `0 < a`, `F ≥ 0` on `z ≠ 0`,
summability, `χ_t ≥ 0`) and `L.a ≤ ε`, under integrability of `F₀` on `annulus4 ε Λ` and a.e.
relative uniformity `|cellExt4 a F - F₀| ≤ (1/2) F₀` (which forces `0 ≤ F₀` a.e.), we obtain
`(1/2) ∫_A F₀ ≤ separatedSum`, `∫_A F₀ ≤ 2 a⁻⁴ ⟨q(0)²⟩`, and `a⁴ ∫_A F₀ ≤ 2 ⟨q(0)²⟩`. -/
theorem annulus4_bound_factor_two (L : LatticeCorrelator4D) {ε Λ : ℝ}
    (hsep : L.a ≤ ε)
    {F₀ : Space4D → ℝ}
    (hF₀_int : IntegrableOn F₀ (annulus4 ε Λ) volume)
    (hUnif : ∀ᵐ y ∂(volume.restrict (annulus4 ε Λ)),
      |cellExt4 L.a L.F y - F₀ y| ≤ (1 / 2 : ℝ) * F₀ y) :
    (1 / 2 : ℝ) * ∫ y in annulus4 ε Λ, F₀ y ≤ L.separatedSum ∧
    ∫ y in annulus4 ε Λ, F₀ y ≤ 2 * L.a⁻¹ ^ 4 * L.q2 ∧
    L.a ^ 4 * ∫ y in annulus4 ε Λ, F₀ y ≤ 2 * L.q2 := by
  have hF₀_nonneg : ∀ᵐ y ∂(volume.restrict (annulus4 ε Λ)), 0 ≤ F₀ y := by
    filter_upwards [hUnif] with y hy
    have h0 : 0 ≤ (1 / 2 : ℝ) * F₀ y := le_trans (abs_nonneg _) hy
    linarith
  have hhalf_le : ∀ᵐ y ∂(volume.restrict (annulus4 ε Λ)),
      ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y) ≤ ENNReal.ofReal (cellExt4 L.a L.F y) := by
    filter_upwards [hUnif] with y hy
    apply ENNReal.ofReal_le_ofReal
    have := (abs_le.mp hy).1
    linarith
  have hlin : ∫⁻ y in annulus4 ε Λ, ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y) ≤
      ENNReal.ofReal L.separatedSum :=
    le_trans (lintegral_mono_ae hhalf_le) (lintegral_cellExt4_le_separatedSum L hsep)
  have hInt_eq : ∫ y in annulus4 ε Λ, F₀ y =
      (∫⁻ y in annulus4 ε Λ, ENNReal.ofReal (F₀ y)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hF₀_nonneg hF₀_int.aestronglyMeasurable
  have hhalf_eq : (1 / 2 : ℝ) * ∫ y in annulus4 ε Λ, F₀ y =
      (∫⁻ y in annulus4 ε Λ, ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y)).toReal := by
    rw [hInt_eq]
    have hpull : ∫⁻ y in annulus4 ε Λ, ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y) =
        ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ y in annulus4 ε Λ, ENNReal.ofReal (F₀ y) := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hpull, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  have hsep_nonneg : 0 ≤ L.separatedSum := (chiT_decomp_and_bounds L).2.2.1
  have hfirst : (1 / 2 : ℝ) * ∫ y in annulus4 ε Λ, F₀ y ≤ L.separatedSum := by
    rw [hhalf_eq]
    calc (∫⁻ y in annulus4 ε Λ, ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y)).toReal
        ≤ (ENNReal.ofReal L.separatedSum).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
      _ = L.separatedSum := ENNReal.toReal_ofReal hsep_nonneg
  have hbound : L.separatedSum ≤ L.a⁻¹ ^ 4 * L.q2 := (chiT_decomp_and_bounds L).2.2.2
  have hsecond : ∫ y in annulus4 ε Λ, F₀ y ≤ 2 * L.a⁻¹ ^ 4 * L.q2 := by linarith
  have hthird : L.a ^ 4 * ∫ y in annulus4 ε Λ, F₀ y ≤ 2 * L.q2 := by
    have hmul := mul_le_mul_of_nonneg_left hsecond (pow_nonneg L.ha.le 4)
    have hne : L.a ≠ 0 := L.ha.ne'
    calc L.a ^ 4 * ∫ y in annulus4 ε Λ, F₀ y
        ≤ L.a ^ 4 * (2 * L.a⁻¹ ^ 4 * L.q2) := hmul
      _ = 2 * L.q2 := by field_simp [hne]
  exact ⟨hfirst, hsecond, hthird⟩

/-- Combining `annulus4_bound_factor_two` with the 4D perturbative contact bound
`⟨q(0)²⟩ ≤ c_pt / β²` (`Aguado:2005kp#ASSUMP-11`, `0 < β`) gives
`∫_A F₀ ≤ 2 c_pt / (β² a⁴)` and `a⁴ ∫_A F₀ ≤ 2 c_pt / β²`. -/
theorem annulus4_bound_with_perturbative_contact (L : LatticeCorrelator4D) {ε Λ c_pt β : ℝ}
    (hsep : L.a ≤ ε)
    (hβ : 0 < β)
    (hq2_bound : L.q2 ≤ c_pt / β ^ 2)
    {F₀ : Space4D → ℝ}
    (hF₀_int : IntegrableOn F₀ (annulus4 ε Λ) volume)
    (hUnif : ∀ᵐ y ∂(volume.restrict (annulus4 ε Λ)),
      |cellExt4 L.a L.F y - F₀ y| ≤ (1 / 2 : ℝ) * F₀ y) :
    ∫ y in annulus4 ε Λ, F₀ y ≤ 2 * c_pt / (β ^ 2 * L.a ^ 4) ∧
    L.a ^ 4 * ∫ y in annulus4 ε Λ, F₀ y ≤ 2 * c_pt / β ^ 2 := by
  have h := annulus4_bound_factor_two L hsep hF₀_int hUnif
  have h1 : ∫ y in annulus4 ε Λ, F₀ y ≤ 2 * c_pt / (β ^ 2 * L.a ^ 4) := by
    have hmul : 2 * L.a⁻¹ ^ 4 * L.q2 ≤ 2 * L.a⁻¹ ^ 4 * (c_pt / β ^ 2) :=
      mul_le_mul_of_nonneg_left hq2_bound (by positivity)
    calc ∫ y in annulus4 ε Λ, F₀ y
        ≤ 2 * L.a⁻¹ ^ 4 * L.q2 := h.2.1
      _ ≤ 2 * L.a⁻¹ ^ 4 * (c_pt / β ^ 2) := hmul
      _ = 2 * c_pt / (β ^ 2 * L.a ^ 4) := by field_simp [L.ha.ne', hβ.ne']
  have h2 : L.a ^ 4 * ∫ y in annulus4 ε Λ, F₀ y ≤ 2 * c_pt / β ^ 2 := by
    calc L.a ^ 4 * ∫ y in annulus4 ε Λ, F₀ y
        ≤ 2 * L.q2 := h.2.2
      _ ≤ 2 * (c_pt / β ^ 2) := by linarith
      _ = 2 * c_pt / β ^ 2 := by ring
  exact ⟨h1, h2⟩

/-- Non-vacuity witness: concrete 4D lattice correlator with `a = 1/2`, `q2 = 1`,
strictly positive separated correlator `0 < L.F ![1, 0, 0, 0]`, `separatedSum = 1`,
and `χ_t^a = 15 > 0`. -/
theorem concrete_nonvacuous_witness_4d :
    ∃ L : LatticeCorrelator4D,
      L.a = 1 / 2 ∧ L.q2 = 1 ∧ L.separatedSum = 1 ∧ L.chiT = 15 ∧
      0 < L.F ![1, 0, 0, 0] := by
  let e0 : Site4D := ![1, 0, 0, 0]
  let me0 : Site4D := ![-1, 0, 0, 0]
  have he0 : e0 ≠ 0 := by decide
  have hme0 : me0 ≠ 0 := by decide
  have hne_pair : (⟨e0, he0⟩ : {z : Site4D // z ≠ 0}) ≠ ⟨me0, hme0⟩ := by
    intro h
    have h0 := congrArg (fun x : {z : Site4D // z ≠ 0} => x.1 0) h
    simp [e0, me0] at h0
  let F : Site4D → ℝ := fun z => if z = e0 ∨ z = me0 then 8 else 0
  let s : Finset {z : Site4D // z ≠ 0} := {⟨e0, he0⟩, ⟨me0, hme0⟩}
  have hsum : ∑' z : {z : Site4D // z ≠ 0}, ((1 / 2 : ℝ) ^ 4) * F z.1 = 1 := by
    rw [tsum_eq_sum (s := s)]
    · rw [Finset.sum_pair hne_pair]
      simp [F]; norm_num
    · intro z hz
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have h1 : z.1 ≠ e0 := fun h => hz.1 (Subtype.ext h)
      have h2 : z.1 ≠ me0 := fun h => hz.2 (Subtype.ext h)
      simp [F, h1, h2]
  have hSummable : Summable (fun z : {z : Site4D // z ≠ 0} => ((1 / 2 : ℝ) ^ 4) * F z.1) := by
    apply summable_of_ne_finset_zero (s := s)
    intro z hz
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have h1 : z.1 ≠ e0 := fun h => hz.1 (Subtype.ext h)
    have h2 : z.1 ≠ me0 := fun h => hz.2 (Subtype.ext h)
    simp [F, h1, h2]
  let L : LatticeCorrelator4D :=
    { a := 1 / 2
      ha := by norm_num
      q2 := 1
      hq2_nonneg := by norm_num
      F := F
      hRP := fun z _ => by unfold F; split_ifs <;> norm_num
      hSummable := hSummable
      hChiNonneg := by rw [hsum]; norm_num }
  refine ⟨L, rfl, rfl, hsum, ?_, by simp [L, F, e0]⟩
  unfold LatticeCorrelator4D.chiT LatticeCorrelator4D.separatedSum
  change ((1 / 2 : ℝ)⁻¹ ^ 4) * 1 - ∑' z : {z : Site4D // z ≠ 0}, ((1 / 2 : ℝ) ^ 4) * F z.1 = 15
  rw [hsum]; norm_num

/-! ### Section 4: Two Scenarios of `Aguado:2005kp#CLAIM-06` via `T002-27` 4D Annulus Integrals -/

/-- Lattice-to-radial bridge along a family of 4D lattice correlators `L : ι → LatticeCorrelator4D`:
for fixed `d ≥ 1` and `Λ` and any index `i` with `0 < β i`, `(L i).q2 ≤ c_pt / (β i)²`,
`IntegrableOn F₀ (annulus4 ((L i).a * d) Λ) volume`, a.e. relative uniformity
`|cellExt4 (L i).a (L i).F - F₀| ≤ (1/2) F₀` on that annulus, and
`I i ≤ ∫_{annulus4 ((L i).a * d) Λ} F₀`, the scaled inequality
`(L i).a ^ 4 * I i ≤ 2 * c_pt / (β i)²` follows from `annulus4_bound_with_perturbative_contact`. -/
theorem scaled_radial_bound_of_lattice_family {ι : Type*}
    (L : ι → LatticeCorrelator4D) (β I : ι → ℝ) {d Λ c_pt : ℝ} {F₀ : Space4D → ℝ}
    (hd : 1 ≤ d)
    (i : ι)
    (hβ : 0 < β i)
    (hq2 : (L i).q2 ≤ c_pt / (β i) ^ 2)
    (hF₀_int : IntegrableOn F₀ (annulus4 ((L i).a * d) Λ) volume)
    (hUnif : ∀ᵐ y ∂(volume.restrict (annulus4 ((L i).a * d) Λ)),
      |cellExt4 (L i).a (L i).F y - F₀ y| ≤ (1 / 2 : ℝ) * F₀ y)
    (hI_le : I i ≤ ∫ y in annulus4 ((L i).a * d) Λ, F₀ y) :
    (L i).a ^ 4 * I i ≤ 2 * c_pt / (β i) ^ 2 := by
  have hsep : (L i).a ≤ (L i).a * d := by nlinarith [(L i).ha]
  have hbound := (annulus4_bound_with_perturbative_contact (L i) hsep hβ hq2 hF₀_int hUnif).2
  have hmul : (L i).a ^ 4 * I i ≤ (L i).a ^ 4 * ∫ y in annulus4 ((L i).a * d) Λ, F₀ y :=
    mul_le_mul_of_nonneg_left hI_le (pow_nonneg (L i).ha.le 4)
  exact le_trans hmul hbound

/-- Exact leading limit of `a⁴ * I_4(a d, Λ; c₀, μ, 0)` as `a → 0⁺`:
for fixed `d > 0`, `Λ > 0`, and any `c₀, μ : ℝ`,
`a⁴ * radialAnnulusIntegral 4 c₀ μ 0 (a * d) Λ → π² c₀ / (2 d⁴)`. -/
theorem tendsto_4d_scaled_powerlaw {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {d Λ c₀ μ : ℝ} (hd : 0 < d) (hΛ : 0 < Λ)
    (ha : Tendsto a l (𝓝[>] 0)) :
    Tendsto (fun i => a i ^ 4 * T002_27.radialAnnulusIntegral 4 c₀ μ 0 (a i * d) Λ)
      l (𝓝 (π ^ 2 * c₀ / (2 * d ^ 4))) := by
  have hcongr : (fun i => a i ^ 4 * T002_27.radialAnnulusIntegral 4 c₀ μ 0 (a i * d) Λ) =ᶠ[l]
      fun i => (π ^ 2 * c₀ / (2 * d ^ 4)) * (1 - (a i * d / Λ) ^ 4) := by
    filter_upwards [ha.eventually self_mem_nhdsWithin] with i hai
    have had : 0 < a i * d := mul_pos hai hd
    rw [T002_27.exact_powerlaw_4d had hΛ]
    have hpow1 : (a i * d) ^ (-4 : ℝ) = ((a i * d) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg had.le, Real.rpow_natCast]
    have hpow2 : Λ ^ (-4 : ℝ) = (Λ ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hΛ.le, Real.rpow_natCast]
    rw [hpow1, hpow2]
    field_simp [hai.ne', hd.ne', hΛ.ne']
  rw [tendsto_congr' hcongr]
  have ha0 : Tendsto a l (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have hratio : Tendsto (fun i => (a i * d / Λ) ^ 4) l (𝓝 0) := by
    have hlin : Tendsto (fun i => a i * d / Λ) l (𝓝 (0 * d / Λ)) :=
      (ha0.mul_const d).div_const Λ
    simpa using hlin.pow 4
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).const_mul (π ^ 2 * c₀ / (2 * d ^ 4))
  simpa using h1

/-- Helper: for fixed `d > 0`, `μ > 0`, and `a → 0⁺`,
`log(1 / (μ a d)) / |log a| → 1`. -/
theorem tendsto_log_inv_div_abs_log {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {d μ : ℝ} (hd : 0 < d) (hμ : 0 < μ) (ha : Tendsto a l (𝓝[>] 0)) :
    Tendsto (fun i => Real.log (1 / (μ * (a i * d))) / |Real.log (a i)|) l (𝓝 1) := by
  have hlog_negInf : Tendsto (fun i => Real.log (a i)) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ha
  have hnegLog_inf : Tendsto (fun i => -Real.log (a i)) l atTop :=
    Filter.tendsto_neg_atBot_atTop.comp hlog_negInf
  have hcongr : (fun i => Real.log (1 / (μ * (a i * d))) / |Real.log (a i)|) =ᶠ[l]
      fun i => 1 - Real.log (μ * d) / (-Real.log (a i)) := by
    filter_upwards [ha.eventually self_mem_nhdsWithin,
      hlog_negInf.eventually (eventually_lt_atBot (0 : ℝ))] with i hai hlog_neg
    have hμd : 0 < μ * d := mul_pos hμ hd
    have habs : |Real.log (a i)| = -Real.log (a i) := abs_of_neg hlog_neg
    have hnum : Real.log (1 / (μ * (a i * d))) = -Real.log (a i) - Real.log (μ * d) := by
      have hprod : μ * (a i * d) = (μ * d) * a i := by ring
      rw [one_div, Real.log_inv, hprod, Real.log_mul hμd.ne' hai.ne']
      ring
    have hden : -Real.log (a i) ≠ 0 := by linarith
    rw [habs, hnum, sub_div, div_self hden]
  rw [tendsto_congr' hcongr]
  have h0 : Tendsto (fun i => Real.log (μ * d) / (-Real.log (a i))) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnegLog_inf
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

/-- General 4D logarithmically softened scaling limit via `T002_27.tendsto_radialAnnulus_asymptotic`:
for fixed `d > 0`, `μ > 0`, `Λ > 0` with `μ * Λ < 1`, real `c, γ`, and `a → 0⁺`,
`|log a|^γ * (a⁴ * radialAnnulusIntegral 4 c μ γ (a * d) Λ) → π² c / (2 d⁴)`. -/
theorem tendsto_4d_scaled_log_rpow {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    {d Λ c μ γ : ℝ} (hd : 0 < d) (hμ : 0 < μ) (hΛ : 0 < Λ) (hμΛ : μ * Λ < 1)
    (ha : Tendsto a l (𝓝[>] 0)) :
    Tendsto (fun i => |Real.log (a i)| ^ γ *
        (a i ^ 4 * T002_27.radialAnnulusIntegral 4 c μ γ (a i * d) Λ))
      l (𝓝 (π ^ 2 * c / (2 * d ^ 4))) := by
  have had : Tendsto (fun i => a i * d) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto a l (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
      simpa using h0.mul_const d
    · filter_upwards [ha.eventually self_mem_nhdsWithin] with i hai
      exact mul_pos hai hd
  have h27 := (T002_27.tendsto_radialAnnulus_asymptotic 4 (by decide) (c := c) (γ := γ) hμ hΛ hμΛ).comp had
  have hlim27 : T002_27.sphereArea 4 * c / ((4 : ℕ) : ℝ) = π ^ 2 * c / 2 := by
    simp [T002_27.sphereArea]; ring
  rw [hlim27] at h27
  have hratio : Tendsto (fun i => Real.log (1 / (μ * (a i * d))) / |Real.log (a i)|) l (𝓝 1) :=
    tendsto_log_inv_div_abs_log hd hμ ha
  have hratio_pow : Tendsto (fun i => (Real.log (1 / (μ * (a i * d))) / |Real.log (a i)|) ^ (-γ))
      l (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ (-γ)) 1 :=
      Real.continuousAt_rpow_const 1 (-γ) (Or.inl one_ne_zero)
    have hcomp : Tendsto ((fun x : ℝ => x ^ (-γ)) ∘
        fun i => Real.log (1 / (μ * (a i * d))) / |Real.log (a i)|) l (𝓝 ((1 : ℝ) ^ (-γ))) :=
      hcont.tendsto.comp hratio
    rw [Real.one_rpow] at hcomp
    exact hcomp
  have hprod := (h27.mul hratio_pow).div_const (d ^ 4)
  have hlog_negInf : Tendsto (fun i => Real.log (a i)) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ha
  have hcongr : (fun i => |Real.log (a i)| ^ γ *
        (a i ^ 4 * T002_27.radialAnnulusIntegral 4 c μ γ (a i * d) Λ)) =ᶠ[l]
      fun i =>
        (((a i * d) ^ ((4 : ℕ) : ℝ) * (Real.log (1 / (μ * (a i * d)))) ^ γ *
          T002_27.radialAnnulusIntegral 4 c μ γ (a i * d) Λ) *
         (Real.log (1 / (μ * (a i * d))) / |Real.log (a i)|) ^ (-γ)) / d ^ 4 := by
    filter_upwards [ha.eventually self_mem_nhdsWithin,
      had.eventually (Ioo_mem_nhdsGT hΛ),
      hlog_negInf.eventually (eventually_lt_atBot (0 : ℝ))] with i hai ⟨hadi_pos, hadi_lt⟩ hlog_neg
    have hL_pos : 0 < Real.log (1 / (μ * (a i * d))) :=
      T002_27.log_inv_pos_on_Icc hμ hadi_pos hμΛ ⟨le_rfl, hadi_lt.le⟩
    have hA_pos : 0 < |Real.log (a i)| := abs_pos.mpr hlog_neg.ne
    have hdiv_pow : (Real.log (1 / (μ * (a i * d))) / |Real.log (a i)|) ^ (-γ) =
        (Real.log (1 / (μ * (a i * d)))) ^ (-γ) * |Real.log (a i)| ^ γ := by
      rw [Real.div_rpow hL_pos.le hA_pos.le, Real.rpow_neg hA_pos.le, div_inv_eq_mul]
    have hcancel_L : (Real.log (1 / (μ * (a i * d)))) ^ γ *
        (Real.log (1 / (μ * (a i * d)))) ^ (-γ) = 1 := by
      rw [← Real.rpow_add hL_pos]; simp
    have hpow4 : (a i * d) ^ ((4 : ℕ) : ℝ) = a i ^ 4 * d ^ 4 := by
      rw [Real.rpow_natCast, mul_pow]
    rw [hdiv_pow, hpow4]
    have hd4 : d ^ 4 ≠ 0 := (pow_pos hd 4).ne'
    calc |Real.log (a i)| ^ γ * (a i ^ 4 * T002_27.radialAnnulusIntegral 4 c μ γ (a i * d) Λ)
        = (a i ^ 4 * d ^ 4 * ((Real.log (1 / (μ * (a i * d)))) ^ γ *
            (Real.log (1 / (μ * (a i * d)))) ^ (-γ)) * |Real.log (a i)| ^ γ *
            T002_27.radialAnnulusIntegral 4 c μ γ (a i * d) Λ) / d ^ 4 := by
              rw [hcancel_L]; field_simp [hd4]
      _ = (a i ^ 4 * d ^ 4 * (Real.log (1 / (μ * (a i * d)))) ^ γ *
            T002_27.radialAnnulusIntegral 4 c μ γ (a i * d) Λ *
            ((Real.log (1 / (μ * (a i * d)))) ^ (-γ) * |Real.log (a i)| ^ γ)) / d ^ 4 := by
              ring
  rw [tendsto_congr' hcongr]
  have hlim_eq : (π ^ 2 * c / 2 * 1) / d ^ 4 = π ^ 2 * c / (2 * d ^ 4) := by ring
  rw [hlim_eq] at hprod
  exact hprod

/-- **Scenario A (Asymptotic freedom `β → +∞`) — exclusion of unsuppressed `c₀ |x|⁻⁸`**
(`Aguado:2005kp#CLAIM-06`): along any non-trivial filter `l` (`l.NeBot`) with `a → 0⁺` and
`β → +∞`, the combined 4D annulus bound `a⁴ * I_4(a d, Λ; c₀, μ, 0) ≤ 2 c_pt / β²` cannot
hold eventually along `l` for any `c₀ > 0`, `d > 0`, `Λ > 0`, and `c_pt, μ : ℝ`. -/
theorem scenarioA_powerlaw_contradiction {ι : Type*} {l : Filter ι} [l.NeBot]
    {a β : ι → ℝ} {d Λ c₀ c_pt μ : ℝ}
    (hd : 0 < d) (hΛ : 0 < Λ) (hc₀ : 0 < c₀)
    (ha : Tendsto a l (𝓝[>] 0))
    (hβ : Tendsto β l atTop)
    (hbound : ∀ᶠ i in l,
      a i ^ 4 * T002_27.radialAnnulusIntegral 4 c₀ μ 0 (a i * d) Λ ≤ 2 * c_pt / (β i) ^ 2) :
    False := by
  have hLHS := tendsto_4d_scaled_powerlaw (c₀ := c₀) (μ := μ) hd hΛ ha
  have hβ2 : Tendsto (fun i => (β i) ^ 2) l atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hβ
  have hRHS : Tendsto (fun i => 2 * c_pt / (β i) ^ 2) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hβ2
  have hle : π ^ 2 * c₀ / (2 * d ^ 4) ≤ 0 := le_of_tendsto_of_tendsto hLHS hRHS hbound
  have hpos : 0 < π ^ 2 * c₀ / (2 * d ^ 4) := by positivity
  linarith

/-- **Scenario A (Double-log RG softening `γ = 2` under `β / |log a| → K > 0`) — exact
necessary prefactor inequality** (`Aguado:2005kp#CLAIM-06`, `#EQ-14`): along any nontrivial
filter `l` (`l.NeBot`) with `d, μ, Λ, K > 0`, `μ * Λ < 1`, `a → 0⁺`, and
`β / |log a| → K`, if `a⁴ * I_4(a d, Λ; c, μ, 2) ≤ 2 c_pt / β²` holds eventually along `l`
(for real `c, c_pt`), then `π² c / (2 d⁴) ≤ 2 c_pt / K²`. -/
theorem scenarioA_log2_necessary {ι : Type*} {l : Filter ι} [l.NeBot]
    {a β : ι → ℝ} {d Λ c c_pt μ K : ℝ}
    (hd : 0 < d) (hμ : 0 < μ) (hΛ : 0 < Λ) (hμΛ : μ * Λ < 1) (hK : 0 < K)
    (ha : Tendsto a l (𝓝[>] 0))
    (hβ_scale : Tendsto (fun i => β i / |Real.log (a i)|) l (𝓝 K))
    (hbound : ∀ᶠ i in l,
      a i ^ 4 * T002_27.radialAnnulusIntegral 4 c μ 2 (a i * d) Λ ≤ 2 * c_pt / (β i) ^ 2) :
    π ^ 2 * c / (2 * d ^ 4) ≤ 2 * c_pt / K ^ 2 := by
  have hLHS := tendsto_4d_scaled_log_rpow (c := c) (γ := 2) hd hμ hΛ hμΛ ha
  have hRHS_lim : Tendsto (fun i => 2 * c_pt / (β i / |Real.log (a i)|) ^ 2)
      l (𝓝 (2 * c_pt / K ^ 2)) :=
    tendsto_const_nhds.div (hβ_scale.pow 2) (sq_pos_of_pos hK).ne'
  have hlog_negInf : Tendsto (fun i => Real.log (a i)) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ha
  have hscaled_le : ∀ᶠ i in l,
      |Real.log (a i)| ^ (2 : ℝ) *
        (a i ^ 4 * T002_27.radialAnnulusIntegral 4 c μ 2 (a i * d) Λ) ≤
      2 * c_pt / (β i / |Real.log (a i)|) ^ 2 := by
    filter_upwards [hbound, hlog_negInf.eventually (eventually_lt_atBot (0 : ℝ))] with i hi hlog_neg
    have hA_pos : 0 < |Real.log (a i)| := abs_pos.mpr hlog_neg.ne
    have hpow2 : |Real.log (a i)| ^ (2 : ℝ) = |Real.log (a i)| ^ 2 := Real.rpow_two _
    rw [hpow2]
    have hmul := mul_le_mul_of_nonneg_left hi (sq_nonneg |Real.log (a i)|)
    calc |Real.log (a i)| ^ 2 *
            (a i ^ 4 * T002_27.radialAnnulusIntegral 4 c μ 2 (a i * d) Λ)
        ≤ |Real.log (a i)| ^ 2 * (2 * c_pt / (β i) ^ 2) := hmul
      _ = 2 * c_pt / (β i / |Real.log (a i)|) ^ 2 := by
          rw [div_pow, div_div_eq_mul_div]; ring
  exact le_of_tendsto_of_tendsto hLHS hRHS_lim hscaled_le

/-- **Scenario A (Double-log RG softening `γ = 2` under `β / |log a| → K > 0`) —
sufficiency under strict prefactor inequality** (`Aguado:2005kp#CLAIM-06`, `#EQ-14`): for
`d, μ, Λ, K > 0`, `μ * Λ < 1`, real `c, c_pt`, `a → 0⁺`, and `β / |log a| → K`, if
`π² c / (2 d⁴) < 2 c_pt / K²`, then `a⁴ * I_4(a d, Λ; c, μ, 2) < 2 c_pt / β²` holds
eventually along `l`. -/
theorem scenarioA_log2_sufficient_of_strict {ι : Type*} {l : Filter ι}
    {a β : ι → ℝ} {d Λ c c_pt μ K : ℝ}
    (hd : 0 < d) (hμ : 0 < μ) (hΛ : 0 < Λ) (hμΛ : μ * Λ < 1) (hK : 0 < K)
    (ha : Tendsto a l (𝓝[>] 0))
    (hβ_scale : Tendsto (fun i => β i / |Real.log (a i)|) l (𝓝 K))
    (hstrict : π ^ 2 * c / (2 * d ^ 4) < 2 * c_pt / K ^ 2) :
    ∀ᶠ i in l,
      a i ^ 4 * T002_27.radialAnnulusIntegral 4 c μ 2 (a i * d) Λ < 2 * c_pt / (β i) ^ 2 := by
  have hLHS := tendsto_4d_scaled_log_rpow (c := c) (γ := 2) hd hμ hΛ hμΛ ha
  have hRHS_lim : Tendsto (fun i => 2 * c_pt / (β i / |Real.log (a i)|) ^ 2)
      l (𝓝 (2 * c_pt / K ^ 2)) :=
    tendsto_const_nhds.div (hβ_scale.pow 2) (sq_pos_of_pos hK).ne'
  have hev_lt : ∀ᶠ i in l,
      |Real.log (a i)| ^ (2 : ℝ) *
        (a i ^ 4 * T002_27.radialAnnulusIntegral 4 c μ 2 (a i * d) Λ) <
      2 * c_pt / (β i / |Real.log (a i)|) ^ 2 :=
    hLHS.eventually_lt hRHS_lim hstrict
  have hlog_negInf : Tendsto (fun i => Real.log (a i)) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ha
  filter_upwards [hev_lt, hlog_negInf.eventually (eventually_lt_atBot (0 : ℝ))] with i hlt hlog_neg
  have hA_pos : 0 < |Real.log (a i)| := abs_pos.mpr hlog_neg.ne
  have hA2_pos : 0 < |Real.log (a i)| ^ 2 := sq_pos_of_pos hA_pos
  have hpow2 : |Real.log (a i)| ^ (2 : ℝ) = |Real.log (a i)| ^ 2 := Real.rpow_two _
  rw [hpow2] at hlt
  have hrew : 2 * c_pt / (β i / |Real.log (a i)|) ^ 2 =
      |Real.log (a i)| ^ 2 * (2 * c_pt / (β i) ^ 2) := by
    rw [div_pow, div_div_eq_mul_div]; ring
  rw [hrew] at hlt
  exact lt_of_mul_lt_mul_left hlt hA2_pos.le

/-- **Scenario A (Single-log softening `γ = 1` in 4D under `β / |log a| → K > 0`) —
unconditional violation in `c_pt`:** for `d, μ, Λ, c, K > 0` with `μ * Λ < 1`, any
`c_pt : ℝ`, `a → 0⁺`, and `β / |log a| → K`, the `a⁴`-scaled 4D single-log annulus integral
`a⁴ * I_4(a d, Λ; c, μ, 1)` eventually strictly exceeds `2 c_pt / β²`. -/
theorem scenarioA_log1_violates_bound {ι : Type*} {l : Filter ι}
    {a β : ι → ℝ} {d Λ c c_pt μ K : ℝ}
    (hd : 0 < d) (hμ : 0 < μ) (hΛ : 0 < Λ) (hμΛ : μ * Λ < 1) (hc : 0 < c) (hK : 0 < K)
    (ha : Tendsto a l (𝓝[>] 0))
    (hβ_scale : Tendsto (fun i => β i / |Real.log (a i)|) l (𝓝 K)) :
    ∀ᶠ i in l,
      2 * c_pt / (β i) ^ 2 < a i ^ 4 * T002_27.radialAnnulusIntegral 4 c μ 1 (a i * d) Λ := by
  have hLHS := tendsto_4d_scaled_log_rpow (c := c) (γ := 1) hd hμ hΛ hμΛ ha
  have hlog_negInf : Tendsto (fun i => Real.log (a i)) l atBot :=
    Real.tendsto_log_nhdsGT_zero.comp ha
  have habs_inf : Tendsto (fun i => |Real.log (a i)|) l atTop := by
    have hneg : Tendsto (fun i => -Real.log (a i)) l atTop :=
      Filter.tendsto_neg_atBot_atTop.comp hlog_negInf
    refine hneg.congr' ?_
    filter_upwards [hlog_negInf.eventually (eventually_lt_atBot (0 : ℝ))] with i hneg_i
    exact (abs_of_neg hneg_i).symm
  have hRHS_0 : Tendsto (fun i => (2 * c_pt / (β i / |Real.log (a i)|) ^ 2) / |Real.log (a i)|)
      l (𝓝 0) := by
    have hnum : Tendsto (fun i => 2 * c_pt / (β i / |Real.log (a i)|) ^ 2)
        l (𝓝 (2 * c_pt / K ^ 2)) :=
      tendsto_const_nhds.div (hβ_scale.pow 2) (sq_pos_of_pos hK).ne'
    exact hnum.div_atTop habs_inf
  have hpos : 0 < π ^ 2 * c / (2 * d ^ 4) := by positivity
  have hev_lt := hRHS_0.eventually_lt hLHS hpos
  filter_upwards [hev_lt, hlog_negInf.eventually (eventually_lt_atBot (0 : ℝ))] with i hlt hlog_neg
  have hA_pos : 0 < |Real.log (a i)| := abs_pos.mpr hlog_neg.ne
  rw [Real.rpow_one] at hlt
  have hrew : (2 * c_pt / (β i / |Real.log (a i)|) ^ 2) / |Real.log (a i)| =
      |Real.log (a i)| * (2 * c_pt / (β i) ^ 2) := by
    have hA_ne : |Real.log (a i)| ≠ 0 := hA_pos.ne'
    rw [div_pow, div_div_eq_mul_div, div_div]
    field_simp [hA_ne]
  rw [hrew] at hlt
  exact lt_of_mul_lt_mul_left hlt hA_pos.le

/-- **Scenario B (Finite critical coupling `β → β_c⁻` with `0 < β_c < ∞`)**
(`Aguado:2005kp#CLAIM-06`): along any nontrivial filter `l` (`l.NeBot`) with fixed `d > 0`,
`Λ > 0`, `c₀ > 0`, `β_c > 0`, any `c_pt, μ : ℝ`, `a → 0⁺`, and `β → β_c⁻`, eventual
validity of `a⁴ * I_4(a d, Λ; c₀, μ, 0) ≤ 2 c_pt / β²` is equivalent (including at
equality!) to `π² c₀ / (2 d⁴) ≤ 2 c_pt / β_c²`. -/
theorem scenarioB_powerlaw_iff {ι : Type*} {l : Filter ι} [l.NeBot]
    {a β : ι → ℝ} {d Λ c₀ c_pt β_c μ : ℝ}
    (hd : 0 < d) (hΛ : 0 < Λ) (hc₀ : 0 < c₀) (hβc : 0 < β_c)
    (ha : Tendsto a l (𝓝[>] 0))
    (hβ : Tendsto β l (𝓝[<] β_c)) :
    (∀ᶠ i in l,
      a i ^ 4 * T002_27.radialAnnulusIntegral 4 c₀ μ 0 (a i * d) Λ ≤ 2 * c_pt / (β i) ^ 2) ↔
    π ^ 2 * c₀ / (2 * d ^ 4) ≤ 2 * c_pt / β_c ^ 2 := by
  constructor
  · intro hbound
    have hLHS := tendsto_4d_scaled_powerlaw (c₀ := c₀) (μ := μ) hd hΛ ha
    have hβ_nhds : Tendsto β l (𝓝 β_c) := hβ.mono_right nhdsWithin_le_nhds
    have hRHS : Tendsto (fun i => 2 * c_pt / (β i) ^ 2) l (𝓝 (2 * c_pt / β_c ^ 2)) :=
      tendsto_const_nhds.div (hβ_nhds.pow 2) (sq_pos_of_pos hβc).ne'
    exact le_of_tendsto_of_tendsto hLHS hRHS hbound
  · intro hcoeff
    have hβ_pos : ∀ᶠ i in l, 0 < β i :=
      (hβ.mono_right nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hβc)
    have hc_pt_pos : 0 < c_pt := by
      have hpos_lhs : 0 < π ^ 2 * c₀ / (2 * d ^ 4) := by positivity
      have hpos_rhs : 0 < 2 * c_pt / β_c ^ 2 := lt_of_lt_of_le hpos_lhs hcoeff
      by_contra hle
      push Not at hle
      have hnp : 2 * c_pt / β_c ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      linarith
    filter_upwards [ha.eventually self_mem_nhdsWithin,
      hβ.eventually self_mem_nhdsWithin, hβ_pos] with i hai hβ_lt hβi_pos
    have had : 0 < a i * d := mul_pos hai hd
    rw [T002_27.exact_powerlaw_4d had hΛ]
    have hpow1 : (a i * d) ^ (-4 : ℝ) = ((a i * d) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg had.le, Real.rpow_natCast]
    have hpow2 : Λ ^ (-4 : ℝ) = (Λ ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hΛ.le, Real.rpow_natCast]
    rw [hpow1, hpow2]
    have hrew : a i ^ 4 * (π ^ 2 * c₀ / 2 * (((a i * d) ^ 4)⁻¹ - (Λ ^ 4)⁻¹)) =
        (π ^ 2 * c₀ / (2 * d ^ 4)) * (1 - (a i * d / Λ) ^ 4) := by
      field_simp [hai.ne', hd.ne', hΛ.ne']
    rw [hrew]
    have hsub_le : 1 - (a i * d / Λ) ^ 4 ≤ 1 := by
      have : 0 ≤ (a i * d / Λ) ^ 4 := pow_nonneg (div_pos had hΛ).le 4
      linarith
    have h1 : (π ^ 2 * c₀ / (2 * d ^ 4)) * (1 - (a i * d / Λ) ^ 4) ≤
        π ^ 2 * c₀ / (2 * d ^ 4) := by
      have hpos : 0 < π ^ 2 * c₀ / (2 * d ^ 4) := by positivity
      nlinarith
    have hβ_sq : (β i) ^ 2 ≤ β_c ^ 2 := by
      nlinarith [hβ_lt]
    have h2 : 2 * c_pt / β_c ^ 2 ≤ 2 * c_pt / (β i) ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hβi_pos) hβ_sq
    exact le_trans (le_trans h1 hcoeff) h2

/-! ### Section 5: Literature Provenance Records (`Aguado:2005kp`) -/

def eq12_provenance : ProvenanceRecord where
  registryId := "Aguado:2005kp#EQ-12"
  leanDecl := "LeanHEP.Topics.ContinuumQCD.Extensions.T002_32.chiT_decomp_and_bounds"
  kind := .equation
  source := {
    inspireKey := "Aguado:2005kp"
    arxivEprint := "hep-lat/0503015v2"
    file := "main.tex"
    lineStart := 370
    lineEnd := 374
  }
  assumptions := ["Aguado:2005kp#ASSUMP-03", "Aguado:2005kp#ASSUMP-10"]
  validityLimits := ["Aguado:2005kp#LIMIT-01", "Aguado:2005kp#LIMIT-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq13_provenance : ProvenanceRecord where
  registryId := "Aguado:2005kp#EQ-13"
  leanDecl := "LeanHEP.Topics.ContinuumQCD.Extensions.T002_32.annulus4_bound_factor_two"
  kind := .equation
  source := {
    inspireKey := "Aguado:2005kp"
    arxivEprint := "hep-lat/0503015v2"
    file := "main.tex"
    lineStart := 381
    lineEnd := 386
  }
  assumptions := ["Aguado:2005kp#ASSUMP-03", "Aguado:2005kp#ASSUMP-10", "Aguado:2005kp#ASSUMP-12"]
  validityLimits := ["Aguado:2005kp#LIMIT-01", "Aguado:2005kp#LIMIT-03", "Aguado:2005kp#LIMIT-05"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def claim06_provenance : ProvenanceRecord where
  registryId := "Aguado:2005kp#CLAIM-06"
  leanDecl := "LeanHEP.Topics.ContinuumQCD.Extensions.T002_32.scenarioA_powerlaw_contradiction"
  kind := .claim
  source := {
    inspireKey := "Aguado:2005kp"
    arxivEprint := "hep-lat/0503015v2"
    file := "main.tex"
    lineStart := 387
    lineEnd := 392
  }
  assumptions := ["Aguado:2005kp#ASSUMP-10", "Aguado:2005kp#ASSUMP-11", "Aguado:2005kp#ASSUMP-12"]
  validityLimits := ["Aguado:2005kp#LIMIT-01", "Aguado:2005kp#LIMIT-03", "Aguado:2005kp#LIMIT-05"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_32
