/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_40
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Boundary flux in a finite Abelian strip

Ai:2024cnp (arXiv:2404.16026v2, reply_to_recents.tex lines 101 and 159)
discusses the boundary data needed to fix a topological charge. We consider the
two-dimensional Abelian analogue. We orient the strip by dx ∧ dt and measure charge
in units of 2π. The spatial line integrals at the initial and final times enter with
opposite signs. The remaining term is the difference of the two timelike integrals.

On a lattice with positive width and height, fixing the two spatial configurations
leaves the lifted charge unrestricted. For circle-valued links the total plaquette
angle is intrinsic. Fixing every boundary angle gives one coset of real charges.
If each plaquette is represented by its principal argument, the available interval
for an m by n open strip is (−mn/2, mn/2], already attained with zero spatial links.

For potentials of class C¹ on ℝ² restricted to the unit square the same boundary formula follows from Green's
theorem. The two timelike terms cancel for equal side integrals. A circle-valued
phase on the boundary can wind, whereas the tangential derivative of a globally
defined real C² phase has zero circulation. The comparison with T001-40 uses
the rotor displacement in radians and the sign fixed by the strip orientation.

The four-dimensional Yang–Mills density and the infinite-volume limit lie outside
this Abelian model.

Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Strip

noncomputable section

open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

/-- Spatial link sum on the time slice `j`. -/
def row (m j : ℕ) (a : ℕ → ℕ → G) : G := ∑ i ∈ Finset.range m, a i j

/-- Temporal link sum on the spatial side `i`. -/
def col (n i : ℕ) (b : ℕ → ℕ → G) : G := ∑ j ∈ Finset.range n, b i j

/-- Link sum oriented along the bottom, right, reversed top and reversed left edges. -/
def plaquette (a b : ℕ → ℕ → G) (i j : ℕ) : G :=
  (a i j - a i (j + 1)) + (b (i + 1) j - b i j)

/-- Unnormalised sum of oriented plaquette angles. -/
def flux (m n : ℕ) (a b : ℕ → ℕ → G) : G :=
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, plaquette a b i j

theorem flux_eq_boundary (m n : ℕ) (a b : ℕ → ℕ → G) :
    flux m n a b = row m 0 a - row m n a + (col n m b - col n 0 b) := by
  have slice (j : ℕ) : (∑ i ∈ Finset.range m, plaquette a b i j) =
      (row m j a - row m (j + 1) a) + (b m j - b 0 j) := by
    unfold plaquette row
    rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => b i j) m,
      Finset.sum_sub_distrib]
  unfold flux col
  simp only [slice, Finset.sum_add_distrib]
  rw [Finset.sum_range_sub' (fun j => row m j a) n, Finset.sum_sub_distrib]

/-- Spatial difference of a site function. -/
def dX (g : ℕ → ℕ → G) (i j : ℕ) : G := g (i + 1) j - g i j

/-- Temporal difference of a site function. -/
def dT (g : ℕ → ℕ → G) (i j : ℕ) : G := g i (j + 1) - g i j

def gaugeX (a g : ℕ → ℕ → G) (i j : ℕ) : G := a i j + dX g i j

def gaugeT (b g : ℕ → ℕ → G) (i j : ℕ) : G := b i j + dT g i j

theorem plaquette_gauge (a b g : ℕ → ℕ → G) (i j : ℕ) :
    plaquette (gaugeX a g) (gaugeT b g) i j = plaquette a b i j := by
  unfold plaquette gaugeX gaugeT dX dT
  abel

theorem flux_gauge (m n : ℕ) (a b g : ℕ → ℕ → G) :
    flux m n (gaugeX a g) (gaugeT b g) = flux m n a b := by
  simp only [flux, plaquette_gauge]

theorem row_gauge (m j : ℕ) (a g : ℕ → ℕ → G) :
    row m j (gaugeX a g) = row m j a + (g m j - g 0 j) := by
  unfold row gaugeX dX
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (fun i => g i j) m]

theorem col_gauge (n i : ℕ) (b g : ℕ → ℕ → G) :
    col n i (gaugeT b g) = col n i b + (g i n - g i 0) := by
  unfold col gaugeT dT
  rw [Finset.sum_add_distrib, Finset.sum_range_sub (g i) n]

theorem row_gauge_eq_iff (m j : ℕ) (a g : ℕ → ℕ → G) :
    row m j (gaugeX a g) = row m j a ↔ g m j = g 0 j := by
  simp [row_gauge, sub_eq_zero]

theorem gaugeX_dX (u g : ℕ → ℕ → G) (i j : ℕ) :
    gaugeX (dX u) g i j = dX (fun x t => u x t + g x t) i j := by
  simp only [gaugeX, dX]
  abel

theorem gaugeT_dT (u g : ℕ → ℕ → G) (i j : ℕ) :
    gaugeT (dT u) g i j = dT (fun x t => u x t + g x t) i j := by
  simp only [gaugeT, dT]
  abel

theorem plaquette_dX_dT (u : ℕ → ℕ → G) (i j : ℕ) :
    plaquette (dX u) (dT u) i j = 0 := by
  unfold plaquette dX dT
  abel

theorem flux_dX_dT (m n : ℕ) (u : ℕ → ℕ → G) :
    flux m n (dX u) (dT u) = 0 := by simp [flux, plaquette_dX_dT]

omit [AddCommGroup G] in
theorem adjacent_eq_iff_constant {f : ℕ → G} {k : ℕ} :
    (∀ i < k, f (i + 1) = f i) ↔ ∀ i ≤ k, f i = f 0 := by
  constructor
  · intro h i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hlt : i < k := hi
      exact (h i hlt).trans (ih hlt.le)
  · intro h i hi
    exact (h (i + 1) hi).trans (h i hi.le).symm

/-- Fixing all links of a row requires a single gauge value along that row. -/
theorem fix_horizontal_iff (m j : ℕ) (a g : ℕ → ℕ → G) :
    (∀ i < m, gaugeX a g i j = a i j) ↔ ∀ i ≤ m, g i j = g 0 j := by
  rw [← adjacent_eq_iff_constant (f := fun i => g i j)]
  simp [gaugeX, dX, sub_eq_zero]

theorem fix_vertical_iff (n i : ℕ) (b g : ℕ → ℕ → G) :
    (∀ j < n, gaugeT b g i j = b i j) ↔ ∀ j ≤ n, g i j = g i 0 := by
  rw [← adjacent_eq_iff_constant (f := g i)]
  simp [gaugeT, dT, sub_eq_zero]

/-- Fixing the two endpoint link configurations allows a constant on each row. -/
theorem fix_endpoints_iff (m n : ℕ) (a g : ℕ → ℕ → G) :
    ((∀ i < m, gaugeX a g i 0 = a i 0) ∧ (∀ i < m, gaugeX a g i n = a i n)) ↔
      (∀ i ≤ m, g i 0 = g 0 0) ∧ (∀ i ≤ m, g i n = g 0 n) := by
  rw [fix_horizontal_iff, fix_horizontal_iff]

/-- Fixing every boundary link requires a common gauge value on the perimeter. -/
theorem fix_boundary_iff (m n : ℕ) (a b g : ℕ → ℕ → G) :
    (((∀ i < m, gaugeX a g i 0 = a i 0) ∧ (∀ i < m, gaugeX a g i n = a i n)) ∧
     ((∀ j < n, gaugeT b g 0 j = b 0 j) ∧ (∀ j < n, gaugeT b g m j = b m j))) ↔
     ((∀ i ≤ m, g i 0 = g 0 0 ∧ g i n = g 0 0) ∧
      (∀ j ≤ n, g 0 j = g 0 0 ∧ g m j = g 0 0)) := by
  rw [fix_endpoints_iff, fix_vertical_iff, fix_vertical_iff]
  constructor
  · rintro ⟨⟨bottom, top⟩, left, right⟩
    exact ⟨fun i hi => ⟨bottom i hi, (top i hi).trans (left n le_rfl)⟩,
      fun j hj => ⟨left j hj, (right j hj).trans (bottom m le_rfl)⟩⟩
  · rintro ⟨rows, cols⟩
    exact ⟨⟨fun i hi => (rows i hi).1,
      fun i hi => (rows i hi).2.trans (cols n le_rfl).1.symm⟩,
      fun j hj => (cols j hj).1,
      fun j hj => (cols j hj).2.trans (rows m le_rfl).1.symm⟩

/-- The two columns of temporal links agree on a spatial seam. -/
def Seam (m n : ℕ) (b : ℕ → ℕ → G) : Prop := ∀ j < n, b m j = b 0 j

/-- A site gauge on the cylinder takes the same value at the identified sites. -/
def PeriodicGauge (m n : ℕ) (g : ℕ → ℕ → G) : Prop := ∀ j ≤ n, g m j = g 0 j

/-- A rectangle gauge preserves matching seam links iff its jump is time independent. -/
theorem seam_gauge_iff {m n : ℕ} (b g : ℕ → ℕ → G) (h : Seam m n b) :
    Seam m n (gaugeT b g) ↔ ∀ j ≤ n, g m j - g 0 j = g m 0 - g 0 0 := by
  rw [← adjacent_eq_iff_constant (f := fun j => g m j - g 0 j)]
  have step (j : ℕ) (hj : j < n) :
      gaugeT b g m j = gaugeT b g 0 j ↔
        g m (j + 1) - g 0 (j + 1) = g m j - g 0 j := by
    simp only [gaugeT, dT, h j hj, add_right_inj]
    constructor <;> intro he
    · calc
        _ = (g m (j + 1) - g m j) - (g 0 (j + 1) - g 0 j) + (g m j - g 0 j) := by abel
        _ = _ := by rw [he]; simp
    · calc
        _ = (g m (j + 1) - g 0 (j + 1)) - (g m j - g 0 j) + (g 0 (j + 1) - g 0 j) := by abel
        _ = _ := by rw [he]; simp
  exact ⟨fun hs j hj => (step j hj).mp (hs j hj),
    fun hjump j hj => (step j hj).mpr (hjump j hj)⟩

theorem periodicGauge_preserves_row {m n : ℕ} (a g : ℕ → ℕ → G)
    (h : PeriodicGauge m n g) {j : ℕ} (hj : j ≤ n) :
    row m j (gaugeX a g) = row m j a := (row_gauge_eq_iff m j a g).mpr (h j hj)

theorem periodicGauge_preserves_seam {m n : ℕ} (b g : ℕ → ℕ → G)
    (hb : Seam m n b) (hg : PeriodicGauge m n g) : Seam m n (gaugeT b g) := by
  apply (seam_gauge_iff b g hb).mpr
  intro j hj
  rw [hg j hj, hg 0 (Nat.zero_le n), sub_self, sub_self]

theorem flux_of_seam {m n : ℕ} (a b : ℕ → ℕ → G) (h : Seam m n b) :
    flux m n a b = row m 0 a - row m n a := by
  have hcol : col n m b = col n 0 b := by
    apply Finset.sum_congr rfl
    intro j hj
    exact h j (Finset.mem_range.mp hj)
  rw [flux_eq_boundary, hcol, sub_self, add_zero]

/-- Equality of the spatial links at the two times and the temporal links on the two sides. -/
structure SameBoundary (m n : ℕ) (a b a' b' : ℕ → ℕ → G) : Prop where
  bottom : ∀ i < m, a i 0 = a' i 0
  top : ∀ i < m, a i n = a' i n
  left : ∀ j < n, b 0 j = b' 0 j
  right : ∀ j < n, b m j = b' m j

theorem flux_eq_of_sameBoundary {m n : ℕ} {a b a' b' : ℕ → ℕ → G}
    (h : SameBoundary m n a b a' b') : flux m n a b = flux m n a' b' := by
  have sums {k : ℕ} {f f' : ℕ → G} (he : ∀ i < k, f i = f' i) :
      ∑ i ∈ Finset.range k, f i = ∑ i ∈ Finset.range k, f' i :=
    Finset.sum_congr rfl fun i hi => he i (Finset.mem_range.mp hi)
  rw [flux_eq_boundary, flux_eq_boundary]
  unfold row col
  rw [sums h.bottom, sums h.top, sums h.left, sums h.right]

/-- A single site potential generates every oriented boundary link. -/
def BoundaryPure (m n : ℕ) (a b : ℕ → ℕ → G) : Prop :=
  ∃ g, SameBoundary m n a b (dX g) (dT g)

theorem BoundaryPure.flux_zero {m n : ℕ} {a b : ℕ → ℕ → G}
    (h : BoundaryPure m n a b) : flux m n a b = 0 := by
  obtain ⟨g, hg⟩ := h
  exact (flux_eq_of_sameBoundary hg).trans (flux_dX_dT m n g)

theorem BoundaryPure.gauge {m n : ℕ} {a b : ℕ → ℕ → G}
    (h : BoundaryPure m n a b) (g : ℕ → ℕ → G) :
    BoundaryPure m n (gaugeX a g) (gaugeT b g) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨fun i j => u i j + g i j, ?_⟩
  constructor
  · intro i hi
    rw [← gaugeX_dX]
    exact congrArg (· + dX g i 0) (hu.bottom i hi)
  · intro i hi
    rw [← gaugeX_dX]
    exact congrArg (· + dX g i n) (hu.top i hi)
  · intro j hj
    rw [← gaugeT_dT]
    exact congrArg (· + dT g 0 j) (hu.left j hj)
  · intro j hj
    rw [← gaugeT_dT]
    exact congrArg (· + dT g m j) (hu.right j hj)

/-- The four edge primitives meet at the upper-right corner precisely for zero group flux. -/
theorem boundaryPure_iff_flux_zero (m n : ℕ) (a b : ℕ → ℕ → G) :
    BoundaryPure m n a b ↔ flux m n a b = 0 := by
  refine ⟨BoundaryPure.flux_zero, fun h => ?_⟩
  have cycle := (flux_eq_boundary m n a b).symm.trans h
  have corner : col n 0 b + row m n a = row m 0 a + col n m b := by
    calc
      _ = col n 0 b + row m n a +
          (row m 0 a - row m n a + (col n m b - col n 0 b)) := by rw [cycle, add_zero]
      _ = _ := by abel
  let u (i j : ℕ) : G :=
    if j = 0 then row i 0 a
    else if j = n then col n 0 b + row i n a
    else if i = 0 then col j 0 b
    else row m 0 a + col j m b
  have bottom (i : ℕ) : u i 0 = row i 0 a := by simp [u]
  have top (i : ℕ) : u i n = col n 0 b + row i n a := by
    by_cases hn : n = 0 <;> simp [u, hn, col]
  have left (j : ℕ) : u 0 j = col j 0 b := by
    by_cases hj : j = 0
    · subst j
      simp [bottom, row, col]
    by_cases ht : j = n
    · subst j
      simp [top, row]
    · simp [u, hj, ht]
  have right (j : ℕ) : u m j = row m 0 a + col j m b := by
    by_cases hj : j = 0
    · subst j
      simp [bottom, col]
    by_cases ht : j = n
    · subst j
      rw [top, corner]
    by_cases hm : m = 0
    · subst m
      simp [left, row]
    · simp [u, hj, ht, hm]
  have row_succ (i j : ℕ) : row (i + 1) j a = row i j a + a i j := by
    simp [row, Finset.sum_range_succ]
  have col_succ (i j : ℕ) : col (j + 1) i b = col j i b + b i j := by
    simp [col, Finset.sum_range_succ]
  refine ⟨u, ?_⟩
  constructor
  · intro i _
    simp only [dX, bottom, row_succ]
    abel
  · intro i _
    simp only [dX, top, row_succ]
    abel
  · intro j _
    simp only [dT, left, col_succ]
    abel
  · intro j _
    simp only [dT, right, col_succ]
    abel

section Lifts

open Real

/-- Charge in units of one turn, for arbitrary real representatives of the links. -/
def charge (m n : ℕ) (a b : ℕ → ℕ → ℝ) : ℝ := flux m n a b / (2 * π)

/-- Project each real link to its U(1) angle. -/
def angles (a : ℕ → ℕ → ℝ) (i j : ℕ) : Real.Angle := a i j

theorem flux_angles (m n : ℕ) (a b : ℕ → ℕ → ℝ) :
    flux m n (angles a) (angles b) = ((flux m n a b : ℝ) : Real.Angle) := by
  change flux m n (fun i j => Real.Angle.coeHom (a i j))
      (fun i j => Real.Angle.coeHom (b i j)) = Real.Angle.coeHom (flux m n a b)
  simp only [flux_eq_boundary, row, col, map_sub, map_add, map_sum]

/-- Add a real increment to the lowest link of the right side. -/
def addRight (m : ℕ) (b : ℕ → ℕ → ℝ) (v : ℝ) (i j : ℕ) : ℝ :=
  b i j + if i = m ∧ j = 0 then v else 0

theorem flux_addRight {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : ℕ → ℕ → ℝ) (v : ℝ) :
    flux m n a (addRight m b v) = flux m n a b + v := by
  have h0 : (0 : ℕ) ≠ m := Nat.ne_of_lt hm
  simp [flux_eq_boundary, col, addRight, Finset.sum_add_distrib, h0, hn]
  ring

/-- For positive width and height, varying one vertical link realizes any lifted charge with every horizontal link fixed. -/
theorem endpoint_charge_surjective {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : ℕ → ℕ → ℝ) (q : ℝ) :
    charge m n a (addRight m b (2 * π * q - flux m n a b)) = q := by
  rw [charge, flux_addRight hm hn]
  apply (div_eq_iff (by positivity : 2 * π ≠ 0)).2
  ring

/-- Equality of full boundary holonomies is equivalent to equality of charges modulo ℤ. -/
theorem angle_flux_eq_iff {m n : ℕ} (a b a' b' : ℕ → ℕ → ℝ) :
    flux m n (angles a') (angles b') = flux m n (angles a) (angles b) ↔
      ∃ k : ℤ, charge m n a' b' = charge m n a b + k := by
  rw [flux_angles, flux_angles, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  have hp : 2 * π ≠ 0 := by positivity
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · unfold charge
    field_simp [hp]
    linarith
  · unfold charge at hk
    field_simp [hp] at hk
    linarith

/-- On a strip of positive width and height, the real lifts of one circle link configuration give the entire charge coset. -/
theorem charge_lifts_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : ℕ → ℕ → ℝ) (q : ℝ) :
    (∃ a' b', angles a' = angles a ∧ angles b' = angles b ∧ charge m n a' b' = q) ↔
      ∃ k : ℤ, q = charge m n a b + k := by
  constructor
  · rintro ⟨a', b', ha, hb, rfl⟩
    exact (angle_flux_eq_iff a b a' b').mp (by rw [ha, hb])
  · rintro ⟨k, rfl⟩
    refine ⟨a, addRight m b (2 * π * k), rfl, ?_, ?_⟩
    · funext i j
      simp only [angles, addRight, Real.Angle.coe_add, apply_ite]
      split_ifs <;> simp [mul_comm (2 * π) (k : ℝ)]
    · rw [charge, flux_addRight hm hn, charge]
      field_simp [show 2 * π ≠ 0 by positivity]

/-- Periodic side links cancel as angles, even with incompatible real representatives. -/
theorem periodic_charge_class {m n : ℕ} (a b : ℕ → ℕ → ℝ)
    (hs : ∀ j < n, angles b m j = angles b 0 j) :
    ((flux m n a b : ℝ) : Real.Angle) = row m 0 (angles a) - row m n (angles a) := by
  have hcol : col n m (angles b) = col n 0 (angles b) :=
    Finset.sum_congr rfl fun j hj => hs j (Finset.mem_range.mp hj)
  rw [← flux_angles, flux_eq_boundary, hcol, sub_self, add_zero]

end Lifts

section BoundaryClasses

open Real
open LeanHEP.Topics.StrongCP.RotorWinding

/-- For positive width and height, fixing the boundary in U(1) gives exactly one coset
in turns. All its lifts can be attained with the interior circle links held fixed. -/
theorem charges_of_circle_boundary {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : ℕ → ℕ → ℝ) (q : ℝ) :
    (∃ a' b', SameBoundary m n (angles a') (angles b') (angles a) (angles b) ∧
      charge m n a' b' = q) ↔ ∃ k : ℤ, q = charge m n a b + k := by
  constructor
  · rintro ⟨a', b', h, rfl⟩
    exact (angle_flux_eq_iff a b a' b').mp (flux_eq_of_sameBoundary h)
  · intro h
    obtain ⟨a', b', ha, hb, hq⟩ := (charge_lifts_iff hm hn a b q).mpr h
    exact ⟨a', b', by rw [ha, hb]; constructor <;> intros <;> rfl, hq⟩

/-- A boundary is a circle-valued site difference iff its lifted charge is integral. -/
theorem circle_pure_iff_integer (m n : ℕ) (a b : ℕ → ℕ → ℝ) :
    BoundaryPure m n (angles a) (angles b) ↔ ∃ k : ℤ, charge m n a b = k := by
  rw [boundaryPure_iff_flux_zero, flux_angles]
  change ((flux m n a b : ℝ) : Angle) = ((0 : ℝ) : Angle) ↔ _
  rw [Angle.angle_eq_iff_two_pi_dvd_sub, sub_zero]
  have hp : 2 * π ≠ 0 := by positivity
  simp only [charge, div_eq_iff hp, mul_comm (2 * π)]

/-- On a nonempty strip periodicity in space alone allows every real charge. -/
theorem exists_charge_of_seam {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (q : ℝ) :
    ∃ a b : ℕ → ℕ → ℝ, Seam m n b ∧ charge m n a b = q := by
  let a : ℕ → ℕ → ℝ := fun i j => if i = 0 ∧ j = 0 then q * (2 * π) else 0
  let b : ℕ → ℕ → ℝ := fun _ _ => 0
  have hb : Seam m n b := fun _ _ => rfl
  refine ⟨a, b, hb, ?_⟩
  rw [charge, flux_of_seam a b hb]
  simp [row, a, hn.ne', hm, Real.pi_ne_zero]

/-- Comparison in radians with the rotor of T001-40 for strictly ordered endpoint times. With the
bottom-minus-top orientation, the rotor runs from the top row angle to the bottom
row angle. The strip belongs to its displacement coset exactly when the two side
integrals agree as angles. -/
theorem flux_mem_rotor_iff {ti tf : ℝ} (ht : ti < tf) (m n : ℕ) (a b : ℕ → ℕ → ℝ) :
    flux m n a b ∈ LiftedDisplacements ti tf (row m n a) (row m 0 a) ↔
      ((col n m b : ℝ) : Angle) = ((col n 0 b : ℝ) : Angle) := by
  rw [liftedDisplacements_eq _ _ _ _ ht, mem_windingCoset_iff, flux_eq_boundary]
  simp only [Angle.coe_add, Angle.coe_sub, add_eq_left, sub_eq_zero]

end BoundaryClasses

section Principal

open Real

/-- Raw sum of the principal plaquette arguments in the interval (-π,π]. -/
def principalFlux (m n : ℕ) (a b : ℕ → ℕ → Real.Angle) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, (plaquette a b i j).toReal

/-- Reducing the faces separately preserves the full boundary holonomy. -/
theorem principalFlux_class (m n : ℕ) (a b : ℕ → ℕ → Real.Angle) :
    ((principalFlux m n a b : ℝ) : Real.Angle) = flux m n a b := by
  change Real.Angle.coeHom (principalFlux m n a b) = flux m n a b
  simp only [principalFlux, flux, map_sum, Real.Angle.coe_coeHom, Real.Angle.coe_toReal]

/-- For positive width m and height n, the sum of principal plaquette angles in turns lies in (−mn/2, mn/2]. -/
theorem principal_charge_mem {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a b : ℕ → ℕ → Real.Angle) :
    principalFlux m n a b / (2 * π) ∈ Set.Ioc (-((m : ℝ) * n) / 2) (m * n / 2 : ℝ) := by
  have lower : (∑ j ∈ Finset.range n, ∑ _i ∈ Finset.range m, -π) < principalFlux m n a b :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne') fun j _ =>
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne') fun i _ =>
        Real.Angle.neg_pi_lt_toReal _
  have upper : principalFlux m n a b ≤ ∑ j ∈ Finset.range n, ∑ _i ∈ Finset.range m, π :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => Real.Angle.toReal_le_pi _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at lower upper
  constructor
  · apply (lt_div_iff₀ (by positivity)).2
    linarith only [lower]
  · apply (div_le_iff₀ (by positivity)).2
    linarith only [upper]

/-- For positive width m and height n, every charge in (−mn/2, mn/2] occurs with zero horizontal links. -/
theorem principal_charge_attainable {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (q : ℝ)
    (hq : q ∈ Set.Ioc (-((m : ℝ) * n) / 2) (m * n / 2 : ℝ)) :
    ∃ b : ℕ → ℕ → Real.Angle, principalFlux m n (fun _ _ => 0) b / (2 * π) = q := by
  let size : ℝ := m * n
  have hs : 0 < size := mul_pos (by exact_mod_cast hm) (by exact_mod_cast hn)
  let t := q / size * (2 * π)
  have ht : -π < t ∧ t ≤ π := by
    have hl : -(1/2 : ℝ) < q / size := (lt_div_iff₀ hs).2 (by dsimp [size]; linarith [hq.1])
    have hu : q / size ≤ (1/2 : ℝ) := (div_le_iff₀ hs).2 (by dsimp [size]; linarith [hq.2])
    constructor
    · calc -π = -(1/2 : ℝ) * (2 * π) := by ring
           _ < t := mul_lt_mul_of_pos_right hl (by positivity)
    · calc t ≤ (1/2 : ℝ) * (2 * π) := mul_le_mul_of_nonneg_right hu (by positivity)
           _ = π := by ring
  let b : ℕ → ℕ → Real.Angle := fun i _ => i • (t : Real.Angle)
  have face (i j : ℕ) : plaquette (fun _ _ => 0) b i j = (t : Real.Angle) := by
    simp [plaquette, b, succ_nsmul]
  refine ⟨b, ?_⟩
  simp only [principalFlux, face, Real.Angle.toReal_coe_eq_self_iff.mpr ht, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  calc (n : ℝ) * (m * t) / (2 * π) = size * t / (2 * π) := by dsimp [size]; ring
       _ = q := by dsimp [t]; field_simp [hs.ne', Real.pi_ne_zero]

end Principal

end

end LeanHEP.Topics.StrongCP.Strip

namespace LeanHEP.Topics.StrongCP.Strip.Continuum

open MeasureTheory Set

noncomputable section

/-- Horizontal line integral in the increasing spatial direction. -/
def row (a : ℝ × ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..1, a (x, t)

/-- Timelike line integral in the increasing time direction. -/
def side (b : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, b (x, t)

/-- Integrated curvature of the one-form `a dx + b dt` on the oriented unit square. -/
def flux (a b : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in Icc ((0, 0) : ℝ × ℝ) (1, 1),
    fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1)

/-- Normalized continuum charge for potentials measured in radians. -/
def charge (a b : ℝ × ℝ → ℝ) : ℝ := flux a b / (2 * Real.pi)

/-- Green's formula with orientation `dx ∧ dt`. Global C¹ extensions give continuous
partial derivatives and hence integrability on the compact square. -/
theorem flux_eq_boundary {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) :
    flux a b = row a 0 - row a 1 + side b 1 - side b 0 := by
  have hc : Continuous (fun p ↦ fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1)) :=
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).sub
      ((ha.continuous_fderiv (by simp)).clm_apply continuous_const)
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le b (fun p ↦ -a p)
    (fderiv ℝ b) (fun p ↦ -fderiv ℝ a p) (0, 0) (1, 1) ⟨zero_le_one, zero_le_one⟩
    hb.continuous.continuousOn ha.continuous.neg.continuousOn
    (fun p _ ↦ (hb.differentiable (by simp) p).hasFDerivAt)
    (fun p _ ↦ (ha.differentiable (by simp) p).hasFDerivAt.neg)
    (by simpa only [neg_apply, sub_eq_add_neg] using
          hc.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := (0, 0)) (b := (1, 1))))
  simp only [neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at h
  unfold flux row side
  linarith only [h]

/-- For potentials of class C¹ on ℝ², equality of the four tangential integrals fixes the real charge exactly. -/
theorem charge_eq_of_boundary_eq {a b A B : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (h₀ : row a 0 = row A 0) (h₁ : row a 1 = row A 1)
    (hL : side b 0 = side B 0) (hR : side b 1 = side B 1) :
    charge a b = charge A B := by
  rw [charge, charge, flux_eq_boundary ha hb, flux_eq_boundary hA hB, h₀, h₁, hL, hR]

/-- For potentials of class C¹ on ℝ² with equal timelike integrals, the charge is the
bottom-minus-top spatial integral divided by 2π. -/
theorem charge_of_equal_sides {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hs : side b 1 = side b 0) : charge a b = (row a 0 - row a 1) / (2 * Real.pi) := by
  rw [charge, flux_eq_boundary ha hb, hs]
  ring

/-- For potentials of class C¹ on ℝ², matching timelike traces on [0,1] cancels the side contribution. -/
theorem charge_of_spatially_periodic {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hs : ∀ t ∈ Icc (0 : ℝ) 1, b (1, t) = b (0, t)) :
    charge a b = (row a 0 - row a 1) / (2 * Real.pi) := by
  apply charge_of_equal_sides ha hb
  apply intervalIntegral.integral_congr
  intro t ht
  exact hs t (by simpa only [uIcc_of_le zero_le_one] using ht)

/-- For potentials of class C¹ on ℝ², matching both pairs of opposite integrals gives zero charge. -/
theorem charge_zero_of_matching_edges {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hb : ContDiff ℝ 1 b) (hs : side b 1 = side b 0) (hr : row a 0 = row a 1) :
    charge a b = 0 := by
  simp [charge_of_equal_sides ha hb hs, hr]

/-- Fixing any horizontal component of class C¹ on ℝ² leaves every real charge accessible
on the open square. The adjustable temporal component is linear in space. -/
theorem exists_charge_of_fixed_horizontal (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ 1 a) (q : ℝ) :
    ∃ b : ℝ × ℝ → ℝ, ContDiff ℝ 1 b ∧ charge a b = q := by
  let c := q * (2 * Real.pi) - (row a 0 - row a 1)
  let b : ℝ × ℝ → ℝ := fun p ↦ c * p.1
  have hb : ContDiff ℝ 1 b := contDiff_const.mul contDiff_fst
  refine ⟨b, hb, ?_⟩
  rw [charge, flux_eq_boundary ha hb]
  simp [side, b, c]

/-- Spatial periodicity alone allows every real charge when the row data can vary. -/
theorem exists_spatially_periodic_charge (q : ℝ) :
    ∃ a b : ℝ × ℝ → ℝ, ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧
      (∀ x t : ℝ, a (x + 1, t) = a (x, t) ∧ b (x + 1, t) = b (x, t)) ∧ charge a b = q := by
  let a : ℝ × ℝ → ℝ := fun p ↦ -(q * (2 * Real.pi)) * p.2
  have ha : ContDiff ℝ 1 a := contDiff_const.mul contDiff_snd
  refine ⟨a, fun _ ↦ 0, ha, contDiff_const, fun _ _ ↦ ⟨rfl, rfl⟩, ?_⟩
  rw [charge_of_equal_sides ha contDiff_const (by rfl)]
  simp [row, a]

/-- Component of an exact one-form in a constant direction. -/
def gaugeComponent (u : ℝ × ℝ → ℝ) (v p : ℝ × ℝ) : ℝ := fderiv ℝ u p v

theorem gaugeComponent_contDiff {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (v : ℝ × ℝ) :
    ContDiff ℝ 1 (gaugeComponent u v) :=
  (hu.fderiv_right (m := 1) (le_refl 2)).clm_apply contDiff_const

/-- For a real C² gauge parameter on ℝ², its integrated spatial derivative is the
difference of its values at the ends of the slice. -/
theorem row_gaugeComponent {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (t : ℝ) :
    row (gaugeComponent u (1, 0)) t = u (1, t) - u (0, t) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ u (x, t))
  · intro x _
    exact (hu.differentiable (by decide) (x, t)).hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  · exact ((gaugeComponent_contDiff hu (1, 0)).continuous.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

/-- For a real C² gauge parameter on ℝ², the integrated temporal derivative is its
final value minus its initial value at fixed position. -/
theorem side_gaugeComponent {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x : ℝ) :
    side (gaugeComponent u (0, 1)) x = u (x, 1) - u (x, 0) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ u (x, t))
  · intro t _
    exact (hu.differentiable (by decide) (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  · exact ((gaugeComponent_contDiff hu (0, 1)).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

/-- For continuous horizontal potentials, a real C² gauge parameter on ℝ² shifts the
spatial line integral by its value at the right end minus its value at the left. -/
theorem row_add_gradient {a u : ℝ × ℝ → ℝ} (ha : Continuous a) (hu : ContDiff ℝ 2 u) (t : ℝ) :
    row (a + gaugeComponent u (1, 0)) t = row a t + (u (1, t) - u (0, t)) := by
  rw [← row_gaugeComponent hu t]
  apply intervalIntegral.integral_add
  · exact (ha.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  · exact ((gaugeComponent_contDiff hu (1, 0)).continuous.comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

theorem side_add_gradient {b u : ℝ × ℝ → ℝ} (hb : Continuous b) (hu : ContDiff ℝ 2 u) (x : ℝ) :
    side (b + gaugeComponent u (0, 1)) x = side b x + (u (x, 1) - u (x, 0)) := by
  rw [← side_gaugeComponent hu x]
  apply intervalIntegral.integral_add
  · exact (hb.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact ((gaugeComponent_contDiff hu (0, 1)).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

/-- Adding the differential of a global C² real phase to a global C¹ potential
preserves the integrated charge. Its four corner increments cancel in the oriented boundary sum. -/
theorem charge_add_gradient {a b u : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hu : ContDiff ℝ 2 u) :
    charge (a + gaugeComponent u (1, 0)) (b + gaugeComponent u (0, 1)) = charge a b := by
  unfold charge
  have hA : ContDiff ℝ 1 (a + gaugeComponent u (1, 0)) := ha.add (gaugeComponent_contDiff hu _)
  have hB : ContDiff ℝ 1 (b + gaugeComponent u (0, 1)) := hb.add (gaugeComponent_contDiff hu _)
  rw [flux_eq_boundary hA hB, flux_eq_boundary ha hb]
  simp only [row_add_gradient ha.continuous hu, side_add_gradient hb.continuous hu]
  ring

/-- The differential of a real C² phase on ℝ² has zero charge. -/
theorem charge_global_gradient {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    charge (gaugeComponent u (1, 0)) (gaugeComponent u (0, 1)) = 0 := by
  rw [charge, flux_eq_boundary (gaugeComponent_contDiff hu _) (gaugeComponent_contDiff hu _)]
  simp only [row_gaugeComponent hu, side_gaugeComponent hu]
  ring

end

end LeanHEP.Topics.StrongCP.Strip.Continuum

open MeasureTheory Set

namespace LeanHEP.Topics.StrongCP.Strip.Continuum

/-- All four edges use increasing coordinates, even on the two negatively oriented edges. -/
structure EdgeTrace where
  bottom : ℝ → ℝ
  top : ℝ → ℝ
  right : ℝ → ℝ
  left : ℝ → ℝ

def boundaryTrace (a b : ℝ × ℝ → ℝ) : EdgeTrace where
  bottom x := a (x, 0)
  top x := a (x, 1)
  right t := b (1, t)
  left t := b (0, t)

noncomputable def edgeIntegral (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f x

noncomputable def EdgeTrace.circulation (A : EdgeTrace) : ℝ :=
  edgeIntegral A.bottom - edgeIntegral A.top + edgeIntegral A.right - edgeIntegral A.left

/-- A real lift of the boundary phase, with the assumptions needed for Newton–Leibniz. -/
structure EdgeLift where
  phase : ℝ → ℝ
  slope : ℝ → ℝ
  hasDeriv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt phase (slope x) x
  integrable : IntervalIntegrable slope volume 0 1

def EdgeLift.increment (g : EdgeLift) : ℝ := g.phase 1 - g.phase 0

theorem EdgeLift.integral_slope (g : EdgeLift) : edgeIntegral g.slope = g.increment :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt g.hasDeriv g.integrable

theorem EdgeLift.integral_shift (g : EdgeLift) (a : ℝ → ℝ)
    (ha : IntervalIntegrable a volume 0 1) :
    edgeIntegral (fun x => a x + g.slope x) = edgeIntegral a + g.increment := by
  simpa only [edgeIntegral, intervalIntegral.integral_add ha g.integrable] using
    congrArg (edgeIntegral a + ·) g.integral_slope

structure BoundaryLifts where
  bottom : EdgeLift
  top : EdgeLift
  right : EdgeLift
  left : EdgeLift

def BoundaryLifts.slopes (g : BoundaryLifts) : EdgeTrace :=
  ⟨g.bottom.slope, g.top.slope, g.right.slope, g.left.slope⟩

def EdgeTrace.shift (A : EdgeTrace) (g : BoundaryLifts) : EdgeTrace where
  bottom x := A.bottom x + g.bottom.slope x
  top x := A.top x + g.top.slope x
  right x := A.right x + g.right.slope x
  left x := A.left x + g.left.slope x

def EdgeTrace.Integrable (A : EdgeTrace) : Prop :=
  IntervalIntegrable A.bottom volume 0 1 ∧ IntervalIntegrable A.top volume 0 1 ∧
  IntervalIntegrable A.right volume 0 1 ∧ IntervalIntegrable A.left volume 0 1

/-- For integrable horizontal traces, each spatial integral shifts by the increment
of its edge lift. The two shifts enter the circulation with opposite signs. -/
theorem EdgeTrace.endpoint_integrals_shift (A : EdgeTrace) (g : BoundaryLifts)
    (hb : IntervalIntegrable A.bottom volume 0 1) (ht : IntervalIntegrable A.top volume 0 1) :
    edgeIntegral (A.shift g).bottom = edgeIntegral A.bottom + g.bottom.increment ∧
    edgeIntegral (A.shift g).top = edgeIntegral A.top + g.top.increment :=
  ⟨g.bottom.integral_shift _ hb, g.top.integral_shift _ ht⟩

theorem BoundaryLifts.circulation_slopes (g : BoundaryLifts) :
    g.slopes.circulation = g.bottom.increment - g.top.increment +
      g.right.increment - g.left.increment := by
  simp only [EdgeTrace.circulation, slopes, EdgeLift.integral_slope]

theorem EdgeTrace.circulation_shift (A : EdgeTrace) (g : BoundaryLifts) (h : A.Integrable) :
    (A.shift g).circulation = A.circulation + g.slopes.circulation := by
  rcases h with ⟨hb, ht, hr, hl⟩
  rw [g.circulation_slopes]
  simp only [circulation, shift, g.bottom.integral_shift _ hb, g.top.integral_shift _ ht,
    g.right.integral_shift _ hr, g.left.integral_shift _ hl]
  ring

/-- Equality in the circle of phases with period `2π`, expressed in real lifts. -/
def SamePhase (x y : ℝ) : Prop := ∃ k : ℤ, x - y = (2 * Real.pi) * k

/-- Independent local lifts describe a circle-valued boundary phase when
their incident values agree modulo the period at each corner. -/
def BoundaryLifts.CircleCompatible (g : BoundaryLifts) : Prop :=
  SamePhase (g.bottom.phase 1) (g.right.phase 0) ∧
  SamePhase (g.right.phase 1) (g.top.phase 1) ∧
  SamePhase (g.top.phase 0) (g.left.phase 1) ∧
  SamePhase (g.left.phase 0) (g.bottom.phase 0)

def BoundaryLifts.RealCompatible (g : BoundaryLifts) : Prop :=
  g.bottom.phase 1 = g.right.phase 0 ∧ g.right.phase 1 = g.top.phase 1 ∧
  g.top.phase 0 = g.left.phase 1 ∧ g.left.phase 0 = g.bottom.phase 0

theorem BoundaryLifts.circulation_eq_period_mul (g : BoundaryLifts) (h : g.CircleCompatible) :
    ∃ k : ℤ, g.slopes.circulation = (2 * Real.pi) * k := by
  rcases h with ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  refine ⟨a + b + c + d, ?_⟩
  rw [g.circulation_slopes]
  simp only [EdgeLift.increment, Int.cast_add]
  linear_combination ha + hb + hc + hd

theorem BoundaryLifts.normalized_circulation_integer (g : BoundaryLifts)
    (h : g.CircleCompatible) : ∃ k : ℤ, g.slopes.circulation / (2 * Real.pi) = k := by
  obtain ⟨k, hk⟩ := g.circulation_eq_period_mul h
  exact ⟨k, (div_eq_iff (by positivity)).2 (hk.trans (mul_comm _ _))⟩

theorem BoundaryLifts.circulation_zero (g : BoundaryLifts) (h : g.RealCompatible) :
    g.slopes.circulation = 0 := by
  rcases h with ⟨hb, hr, ht, hl⟩
  rw [g.circulation_slopes]
  simp only [EdgeLift.increment, hb, hr, ht, hl]
  ring

theorem EdgeTrace.circulation_shift_real (A : EdgeTrace) (g : BoundaryLifts)
    (hA : A.Integrable) (hg : g.RealCompatible) : (A.shift g).circulation = A.circulation := by
  rw [A.circulation_shift g hA, g.circulation_zero hg, add_zero]

theorem samePhase_iff_angle_eq (x y : ℝ) :
    SamePhase x y ↔ (x : Real.Angle) = (y : Real.Angle) := by
  rw [← sub_eq_zero, ← Real.Angle.coe_sub, Real.Angle.coe_eq_zero_iff]
  simp only [SamePhase, zsmul_eq_mul]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith [mul_comm (k : ℝ) (2 * Real.pi)]⟩

def EdgeTrace.SameEndpoints (B A : EdgeTrace) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, B.bottom x = A.bottom x ∧ B.top x = A.top x

def EdgeTrace.SameBoundary (B A : EdgeTrace) : Prop :=
  B.SameEndpoints A ∧ ∀ t ∈ Icc (0 : ℝ) 1, B.right t = A.right t ∧ B.left t = A.left t

theorem EdgeTrace.preserves_endpoints_iff (A : EdgeTrace) (g : BoundaryLifts) :
    (A.shift g).SameEndpoints A ↔
      ∀ x ∈ Icc (0 : ℝ) 1, g.bottom.slope x = 0 ∧ g.top.slope x = 0 := by
  simp [SameEndpoints, shift]

theorem EdgeTrace.preserves_boundary_iff (A : EdgeTrace) (g : BoundaryLifts) :
    (A.shift g).SameBoundary A ↔
      (∀ x ∈ Icc (0 : ℝ) 1, g.bottom.slope x = 0 ∧ g.top.slope x = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.right.slope t = 0 ∧ g.left.slope t = 0 := by
  simp [SameBoundary, SameEndpoints, shift]

/-- Equality of tangential pulled-back potentials at the two identified sides. -/
def EdgeTrace.PeriodicSides (A : EdgeTrace) : Prop :=
  EqOn A.right A.left (Icc 0 1)

theorem EdgeTrace.preserves_periodic_sides_iff (A : EdgeTrace) (h : A.PeriodicSides)
    (g : BoundaryLifts) : (A.shift g).PeriodicSides ↔ g.slopes.PeriodicSides := by
  constructor
  · intro hs t ht
    simpa only [shift, BoundaryLifts.slopes, h ht, add_right_inj] using hs ht
  · intro hs t ht
    exact congrArg₂ (· + ·) (h ht) (hs ht)

theorem BoundaryLifts.endpoint_increments_eq (g : BoundaryLifts) (hg : g.RealCompatible)
    (hp : g.slopes.PeriodicSides) : g.bottom.increment = g.top.increment := by
  have he : edgeIntegral g.right.slope = edgeIntegral g.left.slope :=
    intervalIntegral.integral_congr (by simpa only [uIcc_of_le (zero_le_one' ℝ), EdgeTrace.PeriodicSides, BoundaryLifts.slopes] using hp)
  rw [g.right.integral_slope, g.left.integral_slope] at he
  have hz := g.circulation_zero hg
  rw [g.circulation_slopes] at hz
  linarith

/-- A spatially periodic gauge with a single real lift on the cut square
shifts both endpoint integrals by the same integer multiple of the period. -/
theorem BoundaryLifts.common_loop_increment (g : BoundaryLifts) (hg : g.RealCompatible)
    (hp : g.slopes.PeriodicSides) (hb : SamePhase (g.bottom.phase 1) (g.bottom.phase 0)) :
    ∃ k : ℤ, g.bottom.increment = (2 * Real.pi) * k ∧ g.top.increment = (2 * Real.pi) * k := by
  obtain ⟨k, hk⟩ := hb
  exact ⟨k, hk, (g.endpoint_increments_eq hg hp).symm.trans hk⟩

noncomputable def EdgeLift.linear (v : ℝ) : EdgeLift where
  phase x := v * x
  slope _ := v
  hasDeriv x _ := by simpa using (hasDerivAt_id x).const_mul v
  integrable := intervalIntegrable_const

/-- One complete circuit with winding `k` along the bottom edge and a
constant circle phase along the other three edges. -/
noncomputable def windingLifts (k : ℤ) : BoundaryLifts :=
  ⟨.linear ((2 * Real.pi) * k), .linear 0, .linear 0, .linear 0⟩

theorem windingLifts_compatible (k : ℤ) : (windingLifts k).CircleCompatible := by
  refine ⟨⟨k, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩ <;> simp [windingLifts, EdgeLift.linear]

theorem windingLifts_charge (k : ℤ) :
    (windingLifts k).slopes.circulation / (2 * Real.pi) = k := by
  rw [BoundaryLifts.circulation_slopes, div_eq_iff (by positivity)]
  simp [windingLifts, EdgeLift.increment, EdgeLift.linear, mul_comm]

/-- The linear tangential example is the boundary trace of a polynomial bulk potential. -/
theorem windingLifts_bulk_trace (k : ℤ) :
    boundaryTrace (fun z => ((2 * Real.pi) * k) * (1 - z.2)) (fun _ => 0) =
      (windingLifts k).slopes := by
  simp [boundaryTrace, windingLifts, BoundaryLifts.slopes, EdgeLift.linear]

def EdgeTrace.PureGauge (A : EdgeTrace) : Prop :=
  ∃ g : BoundaryLifts, g.CircleCompatible ∧ A.SameBoundary g.slopes

theorem EdgeTrace.circulation_eq_of_sameBoundary {A B : EdgeTrace} (h : A.SameBoundary B) :
    A.circulation = B.circulation := by
  have eqInt {f g : ℝ → ℝ} (hf : EqOn f g (Icc 0 1)) : edgeIntegral f = edgeIntegral g :=
    intervalIntegral.integral_congr (by simpa only [uIcc_of_le (zero_le_one' ℝ)] using hf)
  unfold circulation
  rw [eqInt (fun x hx => (h.1 x hx).1), eqInt (fun x hx => (h.1 x hx).2),
    eqInt (fun x hx => (h.2 x hx).1), eqInt (fun x hx => (h.2 x hx).2)]

theorem EdgeTrace.pureGauge_charge {A : EdgeTrace} (h : A.PureGauge) :
    ∃ k : ℤ, A.circulation / (2 * Real.pi) = k := by
  obtain ⟨g, hg, he⟩ := h
  rw [circulation_eq_of_sameBoundary he]
  exact g.normalized_circulation_integer hg

noncomputable def EdgeLift.plus (g h : EdgeLift) : EdgeLift where
  phase x := g.phase x + h.phase x
  slope x := g.slope x + h.slope x
  hasDeriv x hx := (g.hasDeriv x hx).add (h.hasDeriv x hx)
  integrable := g.integrable.add h.integrable

noncomputable def BoundaryLifts.plus (g h : BoundaryLifts) : BoundaryLifts :=
  ⟨g.bottom.plus h.bottom, g.top.plus h.top, g.right.plus h.right, g.left.plus h.left⟩

theorem SamePhase.add {a b c d : ℝ} (h₁ : SamePhase a b) (h₂ : SamePhase c d) :
    SamePhase (a + c) (b + d) := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  refine ⟨u + v, ?_⟩
  rw [Int.cast_add, mul_add, ← hu, ← hv]
  ring

theorem BoundaryLifts.compatible_plus {g h : BoundaryLifts}
    (hg : g.CircleCompatible) (hh : h.CircleCompatible) : (g.plus h).CircleCompatible :=
  ⟨hg.1.add hh.1, hg.2.1.add hh.2.1, hg.2.2.1.add hh.2.2.1, hg.2.2.2.add hh.2.2.2⟩

/-- An edge shift preserves the class of pure-gauge tangential boundary data precisely
when its own tangential term admits compatible phase lifts. -/
theorem BoundaryLifts.preserves_pureGauge_iff (g : BoundaryLifts) :
    (∀ A : EdgeTrace, A.PureGauge → (A.shift g).PureGauge) ↔ g.slopes.PureGauge := by
  constructor
  · intro h
    let zeroTrace : EdgeTrace := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩
    have hz : zeroTrace.PureGauge := by
      refine ⟨windingLifts 0, windingLifts_compatible 0, ?_⟩
      simp [zeroTrace, EdgeTrace.SameBoundary, EdgeTrace.SameEndpoints, windingLifts,
        slopes, EdgeLift.linear]
    have he : zeroTrace.shift g = g.slopes := by simp [zeroTrace, EdgeTrace.shift, slopes]
    exact he ▸ h zeroTrace hz
  · rintro ⟨j, hj, ej⟩ A ⟨i, hi, ei⟩
    refine ⟨i.plus j, compatible_plus hi hj, ?_, ?_⟩
    · intro x hx
      exact ⟨congrArg₂ (· + ·) (ei.1 x hx).1 (ej.1 x hx).1,
        congrArg₂ (· + ·) (ei.1 x hx).2 (ej.1 x hx).2⟩
    · intro t ht
      exact ⟨congrArg₂ (· + ·) (ei.2 t ht).1 (ej.2 t ht).1,
        congrArg₂ (· + ·) (ei.2 t ht).2 (ej.2 t ht).2⟩

noncomputable def EdgeLift.withStart (g : EdgeLift) (q : ℝ) : EdgeLift where
  phase x := q + (g.phase x - g.phase 0)
  slope := g.slope
  hasDeriv x hx := ((g.hasDeriv x hx).sub_const (g.phase 0)).const_add q
  integrable := g.integrable

/-- Fix the additive constants of the four primitives successively at three
corners. The remaining corner then tests the total winding. -/
theorem BoundaryLifts.pureGauge_iff_integer (g : BoundaryLifts) :
    g.slopes.PureGauge ↔ ∃ k : ℤ, g.slopes.circulation / (2 * Real.pi) = k := by
  refine ⟨EdgeTrace.pureGauge_charge, ?_⟩
  rintro ⟨k, hk⟩
  have he := (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hk
  rw [g.circulation_slopes, mul_comm (k : ℝ)] at he
  let j : BoundaryLifts := ⟨g.bottom.withStart 0, g.top.withStart g.left.increment,
    g.right.withStart g.bottom.increment, g.left.withStart 0⟩
  refine ⟨j, ⟨⟨0, ?_⟩, ⟨k, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩, ?_⟩
  · simp [j, EdgeLift.withStart, EdgeLift.increment]
  · change g.bottom.increment + g.right.increment - (g.left.increment + g.top.increment) = _
    linarith
  · simp [j, EdgeLift.withStart, EdgeLift.increment]
  · simp [j, EdgeLift.withStart]
  · exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩

theorem BoundaryLifts.preserves_pureGauge_iff_integer (g : BoundaryLifts) :
    (∀ A : EdgeTrace, A.PureGauge → (A.shift g).PureGauge) ↔
      ∃ k : ℤ, g.slopes.circulation / (2 * Real.pi) = k :=
  g.preserves_pureGauge_iff.trans g.pureGauge_iff_integer

/-- For potentials of class C¹ on ℝ², the area integral equals the oriented sum
of the four tangential integrals on the unit square. -/
theorem flux_eq_circulation {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) :
    flux a b = (boundaryTrace a b).circulation := flux_eq_boundary ha hb

/-- For potentials of class C¹ on ℝ², a pure-gauge tangential boundary gives integer charge on the unit square. -/
theorem charge_of_pure_boundary {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (h : (boundaryTrace a b).PureGauge) : ∃ k : ℤ, charge a b = k := by
  rw [charge, flux_eq_circulation ha hb]
  exact EdgeTrace.pureGauge_charge h

/-- Every integer occurs for an explicit polynomial potential with pure-gauge boundary trace. -/
theorem exists_pure_boundary_charge (k : ℤ) :
    ∃ a b : ℝ × ℝ → ℝ, ContDiff ℝ 1 a ∧ ContDiff ℝ 1 b ∧
      (boundaryTrace a b).PureGauge ∧ charge a b = k := by
  let a : ℝ × ℝ → ℝ := fun z => ((2 * Real.pi) * k) * (1 - z.2)
  have ha : ContDiff ℝ 1 a := contDiff_const.mul (contDiff_const.sub contDiff_snd)
  refine ⟨a, fun _ => 0, ha, contDiff_const, ?_, ?_⟩
  · rw [show boundaryTrace a (fun _ => 0) = _ from windingLifts_bulk_trace k]
    exact ⟨windingLifts k, windingLifts_compatible k,
      ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩⟩
  · rw [charge, flux_eq_circulation ha contDiff_const, windingLifts_bulk_trace]
    exact windingLifts_charge k

end LeanHEP.Topics.StrongCP.Strip.Continuum

namespace LeanHEP.Topics.StrongCP.Strip

def fullBoundary_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Strip.charges_of_circle_boundary"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 101
    lineEnd := 101
  }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def endpointFlux_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Strip.Continuum.exists_charge_of_fixed_horizontal"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 159
    lineEnd := 159
  }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Strip
