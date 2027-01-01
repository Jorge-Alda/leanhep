import LeanHEP.Topics.ContinuumQCD.Defs.Upstream

/-!
# 2D Lattice Contact-vs-Separated Susceptibility Decomposition and Annulus Bound

Formalizes the discrete 2D lattice topological susceptibility decomposition
`chi_t = a⁻² <q(0)²> - ∑_{z ≠ 0} a² F_a(z)` (`Aguado:2005kp#EQ-03`, `#EQ-04`,
`#CLAIM-01`) under explicit nonnegativity `chi_t ≥ 0`, reflection-positivity
sign `F_a(z) ≥ 0` for `z ≠ 0`, and summability.

Also proves the piecewise-constant clipped-cell annulus lower bound and the
conditional factor-of-2 continuum annulus bound (`Aguado:2005kp#EQ-07`, `#EQ-08`)
using the exact `a⁴` unscaled contact weight and clipped-cell areas flagged in
`R002-25`, without invoking any unproved nonperturbative 2D O(3) dynamics.

- **Inspire Key:** `Aguado:2005kp` (`hep-lat/0503015v2`)
- **LaTeX Sources:**
  - `main.tex:L93-L97` (`Aguado:2005kp#CLAIM-01`)
  - `main.tex:L207-L212` (`Aguado:2005kp#EQ-03`, corrected `a⁴` weight per `R002-25`)
  - `main.tex:L213-L219` (`Aguado:2005kp#EQ-04`)
  - `main.tex:L286-L294` (`Aguado:2005kp#EQ-07`, clipped-cell area per `R002-25`)
  - `main.tex:L295-L300` (`Aguado:2005kp#EQ-08`)
- **Assumptions:** `Aguado:2005kp#ASSUMP-01`, `#ASSUMP-03`, `#ASSUMP-05`, `#ASSUMP-06`, `#ASSUMP-08`
- **Validity Limits:** `Aguado:2005kp#LIMIT-02`, `#LIMIT-03`, `#LIMIT-05`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-helium` | `effort: medium`
-/

noncomputable section

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_26

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Integer lattice site in 2D. -/
abbrev Site2D := ℤ × ℤ

/-- Continuum Euclidean plane `ℝ²` equipped with standard product Lebesgue measure. -/
abbrev Plane := ℝ × ℝ

/-- Euclidean norm on `ℝ²`. -/
def euclNorm (y : Plane) : ℝ :=
  Real.sqrt (y.1 ^ 2 + y.2 ^ 2)

/-- Closed circular annulus `{y ∈ ℝ² | ε ≤ |y| ≤ Λ}`. -/
def annulus (ε Λ : ℝ) : Set Plane :=
  {y : Plane | ε ≤ euclNorm y ∧ euclNorm y ≤ Λ}

/-- Half-open square lattice cell `a z + [-a/2, a/2)²` centered at `a z`. -/
def cell (a : ℝ) (z : Site2D) : Set Plane :=
  Ico ((z.1 : ℝ) * a - a / 2) ((z.1 : ℝ) * a + a / 2) ×ˢ
  Ico ((z.2 : ℝ) * a - a / 2) ((z.2 : ℝ) * a + a / 2)

/-- For positive spacing, the index assigns each continuum point to its unique half-open cell. -/
def cellIndex (a : ℝ) (y : Plane) : Site2D :=
  (⌊y.1 / a + 1 / 2⌋, ⌊y.2 / a + 1 / 2⌋)

/-- For positive spacing, this extends the discrete function `F` by a constant on each cell. -/
def cellExt (a : ℝ) (F : Site2D → ℝ) : Plane → ℝ :=
  fun y => F (cellIndex a y)

theorem measurable_euclNorm : Measurable euclNorm := by
  unfold euclNorm
  fun_prop

theorem measurableSet_annulus (ε Λ : ℝ) : MeasurableSet (annulus ε Λ) := by
  unfold annulus
  exact (measurableSet_le measurable_const measurable_euclNorm).inter
    (measurableSet_le measurable_euclNorm measurable_const)

theorem measurableSet_cell (a : ℝ) (z : Site2D) : MeasurableSet (cell a z) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem volume_cell {a : ℝ} (ha : 0 < a) (z : Site2D) :
    volume (cell a z) = ENNReal.ofReal (a ^ 2) := by
  unfold cell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have h1 : (z.1 : ℝ) * a + a / 2 - ((z.1 : ℝ) * a - a / 2) = a := by ring
  have h2 : (z.2 : ℝ) * a + a / 2 - ((z.2 : ℝ) * a - a / 2) = a := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul ha.le, ← sq]

theorem mem_cell_iff_cellIndex {a : ℝ} (ha : 0 < a) (z : Site2D) (y : Plane) :
    y ∈ cell a z ↔ cellIndex a y = z := by
  unfold cell cellIndex
  simp only [mem_prod, mem_Ico, Prod.ext_iff, Int.floor_eq_iff]
  constructor
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (z.1 : ℝ) - 1 / 2 ≤ y.1 / a := (le_div_iff₀ ha).mpr (by linarith)
      linarith
    · have : y.1 / a < (z.1 : ℝ) + 1 / 2 := (div_lt_iff₀ ha).mpr (by linarith)
      linarith
    · have : (z.2 : ℝ) - 1 / 2 ≤ y.2 / a := (le_div_iff₀ ha).mpr (by linarith)
      linarith
    · have : y.2 / a < (z.2 : ℝ) + 1 / 2 := (div_lt_iff₀ ha).mpr (by linarith)
      linarith
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : (z.1 : ℝ) - 1 / 2 ≤ y.1 / a := by linarith
      have := (le_div_iff₀ ha).mp this
      linarith
    · have : y.1 / a < (z.1 : ℝ) + 1 / 2 := by linarith
      have := (div_lt_iff₀ ha).mp this
      linarith
    · have : (z.2 : ℝ) - 1 / 2 ≤ y.2 / a := by linarith
      have := (le_div_iff₀ ha).mp this
      linarith
    · have : y.2 / a < (z.2 : ℝ) + 1 / 2 := by linarith
      have := (div_lt_iff₀ ha).mp this
      linarith

theorem pairwise_disjoint_cell {a : ℝ} (ha : 0 < a) :
    Pairwise (fun z₁ z₂ : Site2D => Disjoint (cell a z₁) (cell a z₂)) := by
  intro z₁ z₂ hne
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rw [mem_cell_iff_cellIndex ha] at hy1 hy2
  exact hne (hy1.symm.trans hy2)

theorem iUnion_cell {a : ℝ} (ha : 0 < a) :
    (⋃ z : Site2D, cell a z) = Set.univ := by
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨cellIndex a y, (mem_cell_iff_cellIndex ha (cellIndex a y) y).mpr rfl⟩

/-- For positive spacing `a` and inner radius `ε > a √2 / 2`, the closed annulus
`ε ≤ |y| ≤ Λ` is disjoint from the origin cell. -/
theorem origin_cell_disjoint_annulus {a ε Λ : ℝ} (ha : 0 < a)
    (hsep : a * (Real.sqrt 2 / 2) < ε) :
    Disjoint (annulus ε Λ) (cell a (0, 0)) := by
  rw [Set.disjoint_left]
  intro y hyA hyC
  have h1 : |y.1| ≤ a / 2 := by
    simp only [cell, mem_prod, mem_Ico, Int.cast_zero, zero_mul, zero_sub, zero_add] at hyC
    exact abs_le.mpr ⟨hyC.1.1, hyC.1.2.le⟩
  have h2 : |y.2| ≤ a / 2 := by
    simp only [cell, mem_prod, mem_Ico, Int.cast_zero, zero_mul, zero_sub, zero_add] at hyC
    exact abs_le.mpr ⟨hyC.2.1, hyC.2.2.le⟩
  have hsq : y.1 ^ 2 + y.2 ^ 2 ≤ (a * (Real.sqrt 2 / 2)) ^ 2 := by
    have hs1 : y.1 ^ 2 ≤ (a / 2) ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos (half_pos ha)] using h1)
    have hs2 : y.2 ^ 2 ≤ (a / 2) ^ 2 := sq_le_sq.mpr (by simpa [abs_of_pos (half_pos ha)] using h2)
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hnorm : euclNorm y ≤ a * (Real.sqrt 2 / 2) := by
    unfold euclNorm
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  exact not_lt_of_ge (le_trans hyA.1 hnorm) hsep

/-- Explicit hypothesis bundle for a 2D lattice topological density correlator
satisfying reflection positivity and susceptibility nonnegativity (`ASSUMP-06`). -/
structure LatticeCorrelator2D where
  a : ℝ
  ha : 0 < a
  q2 : ℝ
  hq2_nonneg : 0 ≤ q2
  F : Site2D → ℝ
  hRP : ∀ z : Site2D, z ≠ (0, 0) → 0 ≤ F z
  hSummable : Summable (fun z : {z : Site2D // z ≠ (0, 0)} => a ^ 2 * F z.1)
  hChiNonneg : 0 ≤ a⁻¹ ^ 2 * q2 - ∑' z : {z : Site2D // z ≠ (0, 0)}, a ^ 2 * F z.1

/-- Separated lattice sum `∑_{z ≠ 0} a² F_a(z)`. -/
def LatticeCorrelator2D.separatedSum (L : LatticeCorrelator2D) : ℝ :=
  ∑' z : {z : Site2D // z ≠ (0, 0)}, L.a ^ 2 * L.F z.1

/-- Rescaled 2D lattice topological susceptibility (`Aguado:2005kp#EQ-04`). -/
def LatticeCorrelator2D.chiT (L : LatticeCorrelator2D) : ℝ :=
  L.a⁻¹ ^ 2 * L.q2 - L.separatedSum

/-- `Aguado:2005kp#EQ-04`: decomposition `χ_t^a = a⁻² <q(0)²> - ∑_{z ≠ 0} a² F_a(z)`
and two-sided bound `0 ≤ ∑_{z ≠ 0} a² F_a(z) ≤ a⁻² <q(0)²>`. -/
theorem chiT_decomp_and_bounds (L : LatticeCorrelator2D) :
    L.chiT = L.a⁻¹ ^ 2 * L.q2 - L.separatedSum ∧
    0 ≤ L.chiT ∧
    0 ≤ L.separatedSum ∧
    L.separatedSum ≤ L.a⁻¹ ^ 2 * L.q2 := by
  refine ⟨rfl, L.hChiNonneg, ?_, ?_⟩
  · exact tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (L.hRP z.1 z.2)
  · unfold LatticeCorrelator2D.separatedSum
    linarith [L.hChiNonneg]

/-- `Aguado:2005kp#EQ-03` (corrected `a⁴` weight per `R002-25`):
`<q(0)²> ≥ ∑_{z ≠ 0} a⁴ F_a(z)`. -/
theorem unscaled_contact_bound_a4 (L : LatticeCorrelator2D) :
    ∑' z : {z : Site2D // z ≠ (0, 0)}, L.a ^ 4 * L.F z.1 ≤ L.q2 := by
  have hfac : (fun z : {z : Site2D // z ≠ (0, 0)} => L.a ^ 4 * L.F z.1) =
      fun z => L.a ^ 2 * (L.a ^ 2 * L.F z.1) := by
    ext z; ring
  rw [hfac, tsum_mul_left]
  have hsep : L.separatedSum ≤ L.a⁻¹ ^ 2 * L.q2 := (chiT_decomp_and_bounds L).2.2.2
  have hmul := mul_le_mul_of_nonneg_left hsep (sq_nonneg L.a)
  have hne : L.a ≠ 0 := L.ha.ne'
  calc L.a ^ 2 * L.separatedSum
      ≤ L.a ^ 2 * (L.a⁻¹ ^ 2 * L.q2) := hmul
    _ = L.q2 := by field_simp [hne]

/-- Counterexample showing the literal `a²` weight printed in `Aguado:2005kp#EQ-03`
fails for `a = 1/2` even though `EQ-04` and the corrected `a⁴` bound hold. -/
theorem eq03_literal_a2_counterexample :
    ∃ L : LatticeCorrelator2D,
      L.a = 1 / 2 ∧
      L.q2 = 1 ∧
      L.separatedSum = 2 ∧
      L.chiT = 2 ∧
      ∑' z : {z : Site2D // z ≠ (0, 0)}, L.a ^ 4 * L.F z.1 = 1 / 2 ∧
      L.q2 < L.separatedSum := by
  let F : Site2D → ℝ := fun z => if z = (1, 0) then 8 else 0
  have hsum : ∑' z : {z : Site2D // z ≠ (0, 0)}, ((1 / 2 : ℝ) ^ 2) * F z.1 = 2 := by
    rw [tsum_eq_single ⟨(1, 0), by decide⟩]
    · simp [F]; norm_num
    · intro z hz
      have hne : z.1 ≠ (1, 0) := fun h => hz (Subtype.ext h)
      simp [F, hne]
  have hsum4 : ∑' z : {z : Site2D // z ≠ (0, 0)}, ((1 / 2 : ℝ) ^ 4) * F z.1 = 1 / 2 := by
    rw [tsum_eq_single ⟨(1, 0), by decide⟩]
    · simp [F]; norm_num
    · intro z hz
      have hne : z.1 ≠ (1, 0) := fun h => hz (Subtype.ext h)
      simp [F, hne]
  have hSummable : Summable (fun z : {z : Site2D // z ≠ (0, 0)} => ((1 / 2 : ℝ) ^ 2) * F z.1) := by
    apply summable_of_ne_finset_zero (s := {⟨(1, 0), by decide⟩})
    intro z hz
    simp only [Finset.mem_singleton] at hz
    have hne : z.1 ≠ (1, 0) := fun h => hz (Subtype.ext h)
    simp [F, hne]
  let L : LatticeCorrelator2D :=
    { a := 1 / 2
      ha := by norm_num
      q2 := 1
      hq2_nonneg := by norm_num
      F := F
      hRP := fun z _ => by unfold F; split_ifs <;> norm_num
      hSummable := hSummable
      hChiNonneg := by rw [hsum]; norm_num }
  refine ⟨L, rfl, rfl, hsum, ?_, hsum4, ?_⟩
  · unfold LatticeCorrelator2D.chiT LatticeCorrelator2D.separatedSum
    change ((1 / 2 : ℝ)⁻¹ ^ 2) * 1 - ∑' z : {z : Site2D // z ≠ (0, 0)}, ((1 / 2 : ℝ) ^ 2) * F z.1 = 2
    rw [hsum]; norm_num
  · rw [show L.separatedSum = 2 from hsum]; norm_num

/-- `Aguado:2005kp#CLAIM-01`: if the separated correlator is strictly positive at
some nonzero site `z₀ ≠ (0, 0)`, then a strictly positive contact variance
`<q(0)²> > 0` is required to satisfy `χ_t^a ≥ 0`. -/
theorem contact_term_strictly_positive (L : LatticeCorrelator2D)
    {z₀ : Site2D} (hz₀ : z₀ ≠ (0, 0)) (hpos : 0 < L.F z₀) :
    0 < L.q2 := by
  have hle : L.a ^ 2 * L.F z₀ ≤ L.separatedSum :=
    L.hSummable.le_tsum ⟨z₀, hz₀⟩ (fun z _ => mul_nonneg (sq_nonneg _) (L.hRP z.1 z.2))
  have hsep_pos : 0 < L.separatedSum :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos L.ha) hpos) hle
  have hbound : L.separatedSum ≤ L.a⁻¹ ^ 2 * L.q2 := (chiT_decomp_and_bounds L).2.2.2
  have hprod_pos : 0 < L.a⁻¹ ^ 2 * L.q2 := lt_of_lt_of_le hsep_pos hbound
  exact pos_of_mul_pos_right hprod_pos (sq_nonneg _)

/-- Clipped-cell upper bound for `Aguado:2005kp#EQ-07`. If `a √2 / 2 < ε` then the
annulus misses the origin cell and the integral of the nonnegative cell extension over
the clipped cells is at most the full separated sum. -/
theorem lintegral_cellExt_le_separatedSum (L : LatticeCorrelator2D) {ε Λ : ℝ}
    (hsep : L.a * (Real.sqrt 2 / 2) < ε) :
    ∫⁻ y in annulus ε Λ, ENNReal.ofReal (cellExt L.a L.F y) ≤
      ENNReal.ofReal L.separatedSum := by
  let A := annulus ε Λ
  have hA_eq : A = ⋃ z : {z : Site2D // z ≠ (0, 0)}, (A ∩ cell L.a z.1) := by
    ext y
    constructor
    · intro hy
      refine mem_iUnion.mpr ⟨⟨cellIndex L.a y, ?_⟩, hy, (mem_cell_iff_cellIndex L.ha _ y).mpr rfl⟩
      intro h0
      have hmem0 : y ∈ cell L.a (0, 0) := (mem_cell_iff_cellIndex L.ha (0, 0) y).mpr h0
      exact Set.disjoint_left.mp (origin_cell_disjoint_annulus L.ha hsep) hy hmem0
    · intro hy
      obtain ⟨_, hyA, _⟩ := mem_iUnion.mp hy
      exact hyA
  have hdisj : Pairwise (fun z₁ z₂ : {z : Site2D // z ≠ (0, 0)} =>
      Disjoint (A ∩ cell L.a z₁.1) (A ∩ cell L.a z₂.1)) := by
    intro z₁ z₂ hne
    exact (pairwise_disjoint_cell L.ha (Subtype.coe_ne_coe.mpr hne)).mono
      inter_subset_right inter_subset_right
  have hmeas : ∀ z : {z : Site2D // z ≠ (0, 0)}, MeasurableSet (A ∩ cell L.a z.1) :=
    fun z => (measurableSet_annulus ε Λ).inter (measurableSet_cell L.a z.1)
  calc ∫⁻ y in A, ENNReal.ofReal (cellExt L.a L.F y)
      = ∑' z : {z : Site2D // z ≠ (0, 0)},
          ∫⁻ y in A ∩ cell L.a z.1, ENNReal.ofReal (cellExt L.a L.F y) := by
            conv_lhs => rw [hA_eq]
            exact lintegral_iUnion hmeas hdisj _
    _ = ∑' z : {z : Site2D // z ≠ (0, 0)},
          ENNReal.ofReal (L.F z.1) * volume (A ∩ cell L.a z.1) := by
            congr 1; ext z
            have hconst : EqOn (fun y => ENNReal.ofReal (cellExt L.a L.F y))
                (fun _ => ENNReal.ofReal (L.F z.1)) (A ∩ cell L.a z.1) := by
              intro y hy
              simp only [cellExt, (mem_cell_iff_cellIndex L.ha z.1 y).mp hy.2]
            rw [setLIntegral_congr_fun (hmeas z) hconst, setLIntegral_const]
    _ ≤ ∑' z : {z : Site2D // z ≠ (0, 0)},
          ENNReal.ofReal (L.F z.1) * volume (cell L.a z.1) := by
            exact ENNReal.tsum_le_tsum fun z => by
              gcongr
              exact inter_subset_right
    _ = ∑' z : {z : Site2D // z ≠ (0, 0)},
          ENNReal.ofReal (L.a ^ 2 * L.F z.1) := by
            congr 1; ext z
            rw [volume_cell L.ha z.1, ← ENNReal.ofReal_mul (L.hRP z.1 z.2), mul_comm]
    _ = ENNReal.ofReal L.separatedSum := by
            rw [LatticeCorrelator2D.separatedSum]
            symm
            exact ENNReal.ofReal_tsum_of_nonneg
              (fun z => mul_nonneg (sq_nonneg _) (L.hRP z.1 z.2)) L.hSummable

/-- Factor-two bounds for `Aguado:2005kp#EQ-07` and `#EQ-08` at fixed positive spacing
`a` with `a √2 / 2 < ε`. Assume that `F₀` is integrable on the annulus and that both
`0 ≤ F₀` and `|cellExt a F - F₀| ≤ F₀ / 2` hold almost everywhere there. Wherever
the latter inequality holds and `F₀ = 0`, the cell extension vanishes. -/
theorem annulus_bound_factor_two (L : LatticeCorrelator2D) {ε Λ : ℝ}
    (hsep : L.a * (Real.sqrt 2 / 2) < ε)
    {F₀ : Plane → ℝ}
    (hF₀_int : IntegrableOn F₀ (annulus ε Λ) volume)
    (hF₀_nonneg : ∀ᵐ y ∂(volume.restrict (annulus ε Λ)), 0 ≤ F₀ y)
    (hUnif : ∀ᵐ y ∂(volume.restrict (annulus ε Λ)),
      |cellExt L.a L.F y - F₀ y| ≤ (1 / 2 : ℝ) * F₀ y) :
    (1 / 2 : ℝ) * ∫ y in annulus ε Λ, F₀ y ≤ L.separatedSum ∧
    ∫ y in annulus ε Λ, F₀ y ≤ 2 * L.a⁻¹ ^ 2 * L.q2 := by
  have hhalf_le : ∀ᵐ y ∂(volume.restrict (annulus ε Λ)),
      ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y) ≤ ENNReal.ofReal (cellExt L.a L.F y) := by
    filter_upwards [hUnif] with y hy
    apply ENNReal.ofReal_le_ofReal
    have := (abs_le.mp hy).1
    linarith
  have hlin : ∫⁻ y in annulus ε Λ, ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y) ≤
      ENNReal.ofReal L.separatedSum :=
    le_trans (lintegral_mono_ae hhalf_le) (lintegral_cellExt_le_separatedSum L hsep)
  have hInt_eq : ∫ y in annulus ε Λ, F₀ y =
      (∫⁻ y in annulus ε Λ, ENNReal.ofReal (F₀ y)).toReal :=
    integral_eq_lintegral_of_nonneg_ae hF₀_nonneg hF₀_int.aestronglyMeasurable
  have hhalf_eq : (1 / 2 : ℝ) * ∫ y in annulus ε Λ, F₀ y =
      (∫⁻ y in annulus ε Λ, ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y)).toReal := by
    rw [hInt_eq]
    have hpull : ∫⁻ y in annulus ε Λ, ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y) =
        ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ y in annulus ε Λ, ENNReal.ofReal (F₀ y) := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hpull, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
  have hsep_nonneg : 0 ≤ L.separatedSum := (chiT_decomp_and_bounds L).2.2.1
  have hfirst : (1 / 2 : ℝ) * ∫ y in annulus ε Λ, F₀ y ≤ L.separatedSum := by
    rw [hhalf_eq]
    calc (∫⁻ y in annulus ε Λ, ENNReal.ofReal ((1 / 2 : ℝ) * F₀ y)).toReal
        ≤ (ENNReal.ofReal L.separatedSum).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
      _ = L.separatedSum := ENNReal.toReal_ofReal hsep_nonneg
  refine ⟨hfirst, ?_⟩
  have hbound : L.separatedSum ≤ L.a⁻¹ ^ 2 * L.q2 := (chiT_decomp_and_bounds L).2.2.2
  linarith

/-- Under the hypotheses of `annulus_bound_factor_two`, also assume `0 < β` and the
contact bound `<q(0)²> ≤ c / β²` from `Aguado:2005kp#ASSUMP-07`. Then
`∫_A F₀ ≤ 2c / (β² a²)`. -/
theorem annulus_bound_with_perturbative_contact (L : LatticeCorrelator2D) {ε Λ c β : ℝ}
    (hsep : L.a * (Real.sqrt 2 / 2) < ε)
    (hβ : 0 < β)
    (hq2_bound : L.q2 ≤ c / β ^ 2)
    {F₀ : Plane → ℝ}
    (hF₀_int : IntegrableOn F₀ (annulus ε Λ) volume)
    (hF₀_nonneg : ∀ᵐ y ∂(volume.restrict (annulus ε Λ)), 0 ≤ F₀ y)
    (hUnif : ∀ᵐ y ∂(volume.restrict (annulus ε Λ)),
      |cellExt L.a L.F y - F₀ y| ≤ (1 / 2 : ℝ) * F₀ y) :
    ∫ y in annulus ε Λ, F₀ y ≤ 2 * c / (β ^ 2 * L.a ^ 2) := by
  have h2 := (annulus_bound_factor_two L hsep hF₀_int hF₀_nonneg hUnif).2
  have hmul : 2 * L.a⁻¹ ^ 2 * L.q2 ≤ 2 * L.a⁻¹ ^ 2 * (c / β ^ 2) :=
    mul_le_mul_of_nonneg_left hq2_bound (by positivity)
  calc ∫ y in annulus ε Λ, F₀ y
      ≤ 2 * L.a⁻¹ ^ 2 * L.q2 := h2
    _ ≤ 2 * L.a⁻¹ ^ 2 * (c / β ^ 2) := hmul
    _ = 2 * c / (β ^ 2 * L.a ^ 2) := by field_simp [L.ha.ne', hβ.ne']

/-- Non-vacuity witness: a concrete 2D lattice correlator with `a = 1/2`,
`q2 = 1`, positive separated correlator `F(±1, 0) = 2`, and `χ_t^a = 3 > 0`. -/
theorem concrete_nonvacuous_witness :
    ∃ L : LatticeCorrelator2D,
      L.a = 1 / 2 ∧ L.q2 = 1 ∧ L.separatedSum = 1 ∧ L.chiT = 3 ∧ 0 < L.F (1, 0) := by
  let F : Site2D → ℝ := fun z => if z = (1, 0) ∨ z = (-1, 0) then 2 else 0
  let s : Finset {z : Site2D // z ≠ (0, 0)} := {⟨(1, 0), by decide⟩, ⟨(-1, 0), by decide⟩}
  have hsum : ∑' z : {z : Site2D // z ≠ (0, 0)}, ((1 / 2 : ℝ) ^ 2) * F z.1 = 1 := by
    rw [tsum_eq_sum (s := s)]
    · rw [Finset.sum_pair (by decide)]
      simp [F]; norm_num
    · intro z hz
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      have h1 : z.1 ≠ (1, 0) := fun h => hz.1 (Subtype.ext h)
      have h2 : z.1 ≠ (-1, 0) := fun h => hz.2 (Subtype.ext h)
      simp [F, h1, h2]
  have hSummable : Summable (fun z : {z : Site2D // z ≠ (0, 0)} => ((1 / 2 : ℝ) ^ 2) * F z.1) := by
    apply summable_of_ne_finset_zero (s := s)
    intro z hz
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have h1 : z.1 ≠ (1, 0) := fun h => hz.1 (Subtype.ext h)
    have h2 : z.1 ≠ (-1, 0) := fun h => hz.2 (Subtype.ext h)
    simp [F, h1, h2]
  let L : LatticeCorrelator2D :=
    { a := 1 / 2
      ha := by norm_num
      q2 := 1
      hq2_nonneg := by norm_num
      F := F
      hRP := fun z _ => by unfold F; split_ifs <;> norm_num
      hSummable := hSummable
      hChiNonneg := by rw [hsum]; norm_num }
  refine ⟨L, rfl, rfl, hsum, ?_, by simp [L, F]⟩
  unfold LatticeCorrelator2D.chiT LatticeCorrelator2D.separatedSum
  change ((1 / 2 : ℝ)⁻¹ ^ 2) * 1 - ∑' z : {z : Site2D // z ≠ (0, 0)}, ((1 / 2 : ℝ) ^ 2) * F z.1 = 3
  rw [hsum]; norm_num

def chiT_decomp_provenance : ProvenanceRecord where
  registryId := "Aguado:2005kp#EQ-04"
  leanDecl := "LeanHEP.Topics.ContinuumQCD.Extensions.T002_26.chiT_decomp_and_bounds"
  kind := .equation
  source := {
    inspireKey := "Aguado:2005kp"
    arxivEprint := "hep-lat/0503015v2"
    file := "main.tex"
    lineStart := 213
    lineEnd := 219
    latexLabel := some "canc"
  }
  assumptions := ["Aguado:2005kp#ASSUMP-06"]
  validityLimits := ["Aguado:2005kp#LIMIT-02", "Aguado:2005kp#LIMIT-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .medium
  }

def unscaled_eq03_provenance : ProvenanceRecord where
  registryId := "Aguado:2005kp#EQ-03"
  leanDecl := "LeanHEP.Topics.ContinuumQCD.Extensions.T002_26.unscaled_contact_bound_a4"
  kind := .equation
  source := {
    inspireKey := "Aguado:2005kp"
    arxivEprint := "hep-lat/0503015v2"
    file := "main.tex"
    lineStart := 207
    lineEnd := 212
    latexLabel := some "ineq"
  }
  assumptions := ["Aguado:2005kp#ASSUMP-06"]
  validityLimits := ["Aguado:2005kp#LIMIT-02", "Aguado:2005kp#LIMIT-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .medium
  }

def annulus_bound_provenance : ProvenanceRecord where
  registryId := "Aguado:2005kp#EQ-08"
  leanDecl := "LeanHEP.Topics.ContinuumQCD.Extensions.T002_26.annulus_bound_factor_two"
  kind := .equation
  source := {
    inspireKey := "Aguado:2005kp"
    arxivEprint := "hep-lat/0503015v2"
    file := "main.tex"
    lineStart := 295
    lineEnd := 300
    latexLabel := some "replace"
  }
  assumptions := ["Aguado:2005kp#ASSUMP-05", "Aguado:2005kp#ASSUMP-06", "Aguado:2005kp#ASSUMP-08"]
  validityLimits := ["Aguado:2005kp#LIMIT-02", "Aguado:2005kp#LIMIT-03", "Aguado:2005kp#LIMIT-05"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-helium"
    reasoningEffort := .medium
  }

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_26
