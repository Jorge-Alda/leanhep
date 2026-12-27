/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_152

/-!
# Topological Density as a Total Divergence, 8-Face Box Reduction, and Cocycle Edge Terms (T001-171)

Formalizes the 4D differential-geometric and box-integral reductions in
`Ai:2024vfa` (`arXiv:2403.00747v1`), `torus.tex` L170–200 and L215–260
(`Ai:2024vfa#EQ-07`, `#DEF-03`, `#DEF-04`, `#DEF-05`), extending
`LeanHEP.Topics.StrongCP.Extensions.T001_152` on any normed unital `ℂ`-algebra `R`
(with `[CompleteSpace R]` added in Parts 3–4) equipped with a continuous cyclic
trace `τ : R →L[ℂ] ℂ` (instantiated to `Matrix (Fin N) (Fin N) ℂ` with `traceCLM N`).

## Conventions and Main Results

Coordinates on `Spacetime := Fin 4 → ℝ` are indexed by `0, 1, 2, 3` (corresponding
to `x₁, x₂, x₃, x₄`, with `3` the fourth/temporal direction). The Levi-Civita symbol
`eps4` is fixed by `eps4 0 1 2 3 = +1` (hence `eps4 3 0 1 2 = -1`, and in general
`eps4 λ (λ.succAbove i) (λ.succAbove j) (λ.succAbove k) = (-1)^λ * eps3 i j k`).

1. **Total-derivative identity and convention analysis (`Part 1`):**
   - For any `C²` potential `A : Fin 4 → Spacetime → R`, continuous cyclic `τ`, and
     parameters `(c, s_dual, κ, γ)`:
     - `div4_csCurrent`: `∂_μ K_μ(γ) = (1 / (4π²)) * ((1/2) Φ₁ + 3 γ Φ₂)`.
     - `topoDensity_eq`: `c * tr(F_μν(κ) F̃_μν(s_dual, κ)) = c * s_dual * (4 Φ₁ + 8 κ Φ₂)`.
     - `printedTopoDensity_eq_div4_printedK`: exact equality for the printed
       `c = 1/(16π²)`, `s_dual = 1/2`, `κ = -I`, `γ = -I/3` (`torus.tex` L179 & L184),
       and `matrix_printedTopoDensity_eq_div4_printedK` for `N × N` complex matrices.
     - `topoDensity_noHalf_mismatch`: omitting the `1/2` in `F̃_μν` (`s_dual = 1`)
       produces an exact factor-of-2 discrepancy (`LHS = 2 * RHS`).
     - `topoDensity_wrongCoupling_mismatch` and `su2_coupling_mismatch_witness`:
       pairing `κ = +I` with the printed `γ = -I/3` leaves a discrepancy
       `(I / (2π²)) * Φ₂`, which is nonvanishing in general as exhibited explicitly
       on `2 × 2` matrices (`mismatchPot` gives `Φ₂ = 4 I` and `topoDensity ≠ div4 printedK`).
     - `csCurrent_generator_expansion` and `csCurrent_generator_match_L188`:
       over a finite generator basis `T : ι → R` with differentiable scalar components
       `comp μ a` (`DifferentiableAt ℝ (comp μ a) x`), continuous cyclic `τ`,
       `τ(T^a T^b) = λ δ^{ab}`, and `[T^a, T^b] = σ I f^{abc} T^c`, matches
       `torus.tex` L188 at `λ = 1/2` and `σ = +1`.
2. **Box integral reduced to eight 3D face integrals (`Part 2`):**
   - `box_integral_eq_eight_faces` (for any `C¹` 4-vector field `K` and `a ≤ b`) and
     `box_topoCharge_eq_eight_faces` (for continuous cyclic `τ`, `C²` `A`, and `a ≤ b`):
     reduce `∫_{[a, b]} div4 K` and `∫_{[a, b]} printedTopoDensity` to the sum of 4
     opposite-face differences (8 face integrals).
   - `faceFlux_three_eq_csFunctional_diff`: for `C¹` `A` under `eps4 0 1 2 3 = +1`,
     the `μ = 3` face flux equals `W[A(·, a 3)] - W[A(·, b 3)]` (using
     `T001_152.csFunctional`). Negating the `l = 3` face flux gives
     `W[A(·, b 3)] - W[A(·, a 3)]` (`orientation_flip_signs`, matching the sign
     change under the opposite orientation `ε_{4123} = +1`).
3. **Printed transition-function matching and winding reduction (`Part 3`):**
   - `FaceGlued` gives the tangential face equations and `FaceGluedAll` adds the normal equation.
     `GaugeFaceGluedAll` requires these equations with differentiable, pointwise-invertible
     transitions (`torus.tex` L192–196, `#DEF-03`).
   - `box_topoCharge_eq_csFunctional_diff`: for continuous cyclic `τ`, `C²` `A`,
     `a ≤ b`, and `SpatialPeriodicFaces` (which follows from `FaceGlued` with
     `U₁ = U₂ = U₃ = 1` via `spatialPeriodicFaces_of_faceGlued_id`, without needing
     `A 3 = 0`), all six spatial faces cancel pairwise, reducing the 4D box integral
     on `[a, b]` to `W[A(·, a 3)] - W[A(·, b 3)]`.
   - Under `SpatialPeriodicFaces` and temporal gluing
     `faceField A 3 (a 3) = gauge I U₄ (faceField A 3 (b 3))` with `C²` pointwise-invertible
     `U₄`, both `box_topoCharge_eq_winding_boundary_const` (for componentwise
     `∀ μ, a μ < b μ` and `U₄` constant on `frontier (Set.Icc a3 b3)` — only
     tangential derivatives appear on each face, so normal derivatives need not vanish)
     and `box_topoCharge_eq_winding_periodic` (for `a ≤ b` with `U₄` and all three
     components of `faceField A 3 (b 3)` matching across opposite hyperplanes
     `x_i = a_i, b_i` for all `z : Fin 2 → ℝ`) reduce the box integral to
     `T001_152.winding τ U₄ a3 b3`.
   - `su2_box_topoCharge_eq_int`: instantiates `T001_152.Uk k` on `[0, 1]⁴` to
     construct an explicit `C²` `2 × 2` connection `su2InterpPot k` realizing
     `∫_{[0,1]⁴} printedTopoDensity = k` for every `k : ℤ`.
4. **General transition functions, cocycle conditions, and extra 2D edge terms (`Part 4`):**
   - `Omega`, `CocycleCentral`, `CocycleStrict`, `cocycleCentral_su_root_of_unity`,
     and `gluing_corner_comparison`: defines the corner transition composites `Omega`
     and the central/strict cocycle conditions `CocycleCentral` / `CocycleStrict`
     (`Ω_{λσ} = z_{λσ} • Ω_{σλ}` with constant `z_{λσ} ≠ 0`), proves `(z_{λσ})^N = 1`
     whenever `det (U_l y) = 1` (`cocycleCentral_su_root_of_unity`), and compares the
     two gluing paths on tangential components under `FaceGlued` for `C²`
     pointwise-invertible `U` (`gluing_corner_comparison`).
   - `box_topoCharge_general_transitions_raw`: for continuous cyclic `τ`, `C²` `A`,
     `a ≤ b`, and arbitrary `C²` pointwise-invertible face transitions `U₀, U₁, U₂, U₃`
     satisfying `FaceGlued a b A U`, expresses `∫_{[a, b]} printedTopoDensity` as four
     signed 3D winding integrals plus 12 ordered-pair (24 face-edge) 2D boundary terms.
   - `box_topoCharge_vanBaal`: adding `CocycleCentral a b U z`, proves exact
     cancellation of all `A`-dependent 2D edge terms, yielding the van Baal formula
     (3D winding sum plus pure-`U` 2D edge integrals).
   - `abelian_constCurvature_vanBaal_witness`: concrete `U(1)` constant-curvature
     bundle on `[0, 1]⁴` satisfying `FaceGlued` and `CocycleStrict` with all four
     3D windings vanishing and `∫_{[0,1]⁴} printedTopoDensity = m * n` for all
     `m, n : ℤ` (evaluated from the 2D edge term via `box_topoCharge_vanBaal`).

Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_171

set_option linter.unusedSectionVars false

open MeasureTheory Matrix
open Complex (I)
open scoped Matrix.Norms.Operator ContDiff Real
open LeanHEP.Topics.StrongCP.Extensions.T001_152

noncomputable section

abbrev Spacetime := Fin 4 → ℝ

/-! ## Levi-Civita symbols on `Fin 3` and `Fin 4` -/

def cmpSign4 (a b : Fin 4) : ℤ :=
  if a < b then 1 else if b < a then -1 else 0

def eps4Int (μ ν α β : Fin 4) : ℤ :=
  cmpSign4 μ ν * cmpSign4 μ α * cmpSign4 μ β *
    cmpSign4 ν α * cmpSign4 ν β * cmpSign4 α β

/-- 4D Levi-Civita symbol with `eps4 0 1 2 3 = +1` (so `eps4 3 0 1 2 = -1`). -/
def eps4 (μ ν α β : Fin 4) : ℂ := (eps4Int μ ν α β : ℂ)

def cmpSign3 (a b : Fin 3) : ℤ :=
  if a < b then 1 else if b < a then -1 else 0

def eps3Int (i j k : Fin 3) : ℤ :=
  cmpSign3 i j * cmpSign3 i k * cmpSign3 j k

/-- 3D Levi-Civita symbol with `eps3 0 1 2 = +1`. -/
def eps3 (i j k : Fin 3) : ℂ := (eps3Int i j k : ℂ)

lemma eps4Int_0123 : eps4Int 0 1 2 3 = 1 := by decide
lemma eps4Int_3012 : eps4Int 3 0 1 2 = -1 := by decide
lemma eps4_0123 : eps4 0 1 2 3 = 1 := by simp [eps4, eps4Int_0123]
lemma eps4_3012 : eps4 3 0 1 2 = -1 := by simp [eps4, eps4Int_3012]

lemma eps4Int_swap12 (μ ν α β : Fin 4) : eps4Int ν μ α β = -eps4Int μ ν α β := by decide +revert
lemma eps4Int_swap34 (μ ν α β : Fin 4) : eps4Int μ ν β α = -eps4Int μ ν α β := by decide +revert
lemma eps4Int_swap13 (μ ν α β : Fin 4) : eps4Int α ν μ β = -eps4Int μ ν α β := by decide +revert
lemma eps4Int_swap23 (μ ν α β : Fin 4) : eps4Int μ α ν β = -eps4Int μ ν α β := by decide +revert
lemma eps4Int_cycle234 (μ ν α β : Fin 4) : eps4Int μ α β ν = eps4Int μ ν α β := by decide +revert
lemma eps4Int_cycle243 (μ ν α β : Fin 4) : eps4Int μ β ν α = eps4Int μ ν α β := by decide +revert
lemma eps4Int_swapPairs (μ ν α β : Fin 4) : eps4Int α β μ ν = eps4Int μ ν α β := by decide +revert
lemma eps4Int_cycle4 (μ ν α β : Fin 4) : eps4Int ν α β μ = -eps4Int μ ν α β := by decide +revert

lemma eps4_swap12 (μ ν α β : Fin 4) : eps4 ν μ α β = -eps4 μ ν α β := by
  unfold eps4; rw [eps4Int_swap12, Int.cast_neg]
lemma eps4_swap34 (μ ν α β : Fin 4) : eps4 μ ν β α = -eps4 μ ν α β := by
  unfold eps4; rw [eps4Int_swap34, Int.cast_neg]
lemma eps4_swap13 (μ ν α β : Fin 4) : eps4 α ν μ β = -eps4 μ ν α β := by
  unfold eps4; rw [eps4Int_swap13, Int.cast_neg]
lemma eps4_swap23 (μ ν α β : Fin 4) : eps4 μ α ν β = -eps4 μ ν α β := by
  unfold eps4; rw [eps4Int_swap23, Int.cast_neg]
lemma eps4_cycle234 (μ ν α β : Fin 4) : eps4 μ α β ν = eps4 μ ν α β := by
  unfold eps4; rw [eps4Int_cycle234]
lemma eps4_cycle243 (μ ν α β : Fin 4) : eps4 μ β ν α = eps4 μ ν α β := by
  unfold eps4; rw [eps4Int_cycle243]
lemma eps4_swapPairs (μ ν α β : Fin 4) : eps4 α β μ ν = eps4 μ ν α β := by
  unfold eps4; rw [eps4Int_swapPairs]
lemma eps4_cycle4 (μ ν α β : Fin 4) : eps4 ν α β μ = -eps4 μ ν α β := by
  unfold eps4; rw [eps4Int_cycle4, Int.cast_neg]

lemma eps4Int_succAbove (l : Fin 4) (i j k : Fin 3) :
    eps4Int l (l.succAbove i) (l.succAbove j) (l.succAbove k) =
      (-1 : ℤ) ^ (l : ℕ) * eps3Int i j k := by
  decide +revert

lemma eps4_succAbove (l : Fin 4) (i j k : Fin 3) :
    eps4 l (l.succAbove i) (l.succAbove j) (l.succAbove k) =
      (-1 : ℂ) ^ (l : ℕ) * eps3 i j k := by
  simp only [eps4, eps3, eps4Int_succAbove, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

lemma eps4_eq_zero_of_eq12 {μ ν α β : Fin 4} (h : μ = ν) : eps4 μ ν α β = 0 := by
  subst h; simp [eps4, eps4Int, cmpSign4]
lemma eps4_eq_zero_of_eq13 {μ ν α β : Fin 4} (h : μ = α) : eps4 μ ν α β = 0 := by
  subst h; simp [eps4, eps4Int, cmpSign4]
lemma eps4_eq_zero_of_eq14 {μ ν α β : Fin 4} (h : μ = β) : eps4 μ ν α β = 0 := by
  subst h; simp [eps4, eps4Int, cmpSign4]
lemma eps4_eq_zero_of_eq23 {μ ν α β : Fin 4} (h : ν = α) : eps4 μ ν α β = 0 := by
  subst h; simp [eps4, eps4Int, cmpSign4]
lemma eps4_eq_zero_of_eq24 {μ ν α β : Fin 4} (h : ν = β) : eps4 μ ν α β = 0 := by
  subst h; simp [eps4, eps4Int, cmpSign4]
lemma eps4_eq_zero_of_eq34 {μ ν α β : Fin 4} (h : α = β) : eps4 μ ν α β = 0 := by
  subst h; simp [eps4, eps4Int, cmpSign4]

/-- Summing a function weighted by `eps4 l ν α β` over `ν, α, β : Fin 4` reduces to summing over
the three transverse directions `l.succAbove i, l.succAbove j, l.succAbove k`. -/
lemma sum_eps4_fixed_first (l : Fin 4) (f : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 l ν α β * f ν α β =
      (-1 : ℂ) ^ (l : ℕ) *
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
          eps3 i j k * f (l.succAbove i) (l.succAbove j) (l.succAbove k) := by
  have split1 (g : Fin 4 → ℂ) (hg : g l = 0) :
      ∑ x : Fin 4, g x = ∑ i : Fin 3, g (l.succAbove i) := by
    rw [Fin.sum_univ_succAbove g l, hg, zero_add]
  rw [split1]
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [split1]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [split1]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [eps4_succAbove, mul_assoc]
      · rw [eps4_eq_zero_of_eq14 (rfl : l = l), zero_mul]
    · exact Finset.sum_eq_zero fun β _ => by
        rw [eps4_eq_zero_of_eq13 (rfl : l = l), zero_mul]
  · exact Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by
      rw [eps4_eq_zero_of_eq12 (rfl : l = l), zero_mul]

/-! ## 4D partial derivatives and calculus helpers -/

section Deriv4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `μ`-th partial derivative on `Spacetime = Fin 4 → ℝ`. -/
def pd4 (μ : Fin 4) (F : Spacetime → E) (x : Spacetime) : E :=
  fderiv ℝ F x (Pi.single μ 1)

/-- 4D divergence of a `ℂ`-valued 4-vector field. -/
def div4 (K : Spacetime → Fin 4 → ℂ) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, pd4 μ (fun y => K y μ) x

lemma pd4_add {μ : Fin 4} {F G : Spacetime → E} {x : Spacetime}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pd4 μ (fun y => F y + G y) x = pd4 μ F x + pd4 μ G x := by
  simp only [pd4]
  rw [fderiv_fun_add hF hG]
  rfl

lemma pd4_sub {μ : Fin 4} {F G : Spacetime → E} {x : Spacetime}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pd4 μ (fun y => F y - G y) x = pd4 μ F x - pd4 μ G x := by
  simp only [pd4]
  rw [fderiv_fun_sub hF hG]
  rfl

lemma pd4_const (μ : Fin 4) (c : E) (x : Spacetime) : pd4 μ (fun _ => c) x = 0 := by
  simp [pd4]

lemma pd4_sum {ι : Type*} (s : Finset ι) {μ : Fin 4} {F : ι → Spacetime → E} {x : Spacetime}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pd4 μ (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd4 μ (F i) x := by
  simp only [pd4]
  rw [fderiv_fun_sum hF]
  simp

lemma pd4_comm {F : Spacetime → E} (hF : ContDiff ℝ 2 F) (μ ν : Fin 4) (x : Spacetime) :
    pd4 μ (pd4 ν F) x = pd4 ν (pd4 μ F) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have h (a b : Fin 4) : pd4 a (pd4 b F) x =
      fderiv ℝ (fderiv ℝ F) x (Pi.single a 1) (Pi.single b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ F y (Pi.single b 1)) x (Pi.single a 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

lemma contDiff_pd4 {F : Spacetime → E} (hF : ContDiff ℝ 2 F) (μ : Fin 4) :
    ContDiff ℝ 1 (pd4 μ F) :=
  (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma pd4_eq_of_line {μ : Fin 4} {F : Spacetime → E} {x : Spacetime} {d : E}
    (hF : DifferentiableAt ℝ F x)
    (h : HasDerivAt (fun t => F (Function.update x μ t)) d (x μ)) :
    pd4 μ F x = d := by
  have hu := hasDerivAt_update x μ (x μ)
  have hF' : HasFDerivAt F (fderiv ℝ F x) (Function.update x μ (x μ)) := by
    rw [Function.update_eq_self]
    exact hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (x μ) hu).unique h

/-- Non-dependent insertion of a real coordinate at index `l : Fin 4`. -/
abbrev ins4 (l : Fin 4) (t : ℝ) (y : Space) : Spacetime :=
  l.insertNth (α := fun _ => ℝ) t y

/-- For `F` differentiable at `ins4 l t y`, inserting a coordinate at `l` converts a 3D partial
derivative `pd j` on the face into the 4D tangential partial derivative `pd4 (l.succAbove j)`. -/
lemma pd_ins4 {F : Spacetime → E} {l : Fin 4} {t : ℝ} {j : Fin 3} {y : Space}
    (hF : DifferentiableAt ℝ F (ins4 l t y)) :
    pd j (fun z : Space => F (ins4 l t z)) y = pd4 (l.succAbove j) F (ins4 l t y) := by
  have hupd : (fun s : ℝ => ins4 l t (Function.update y j s)) =
      fun s : ℝ => Function.update (ins4 l t y) (l.succAbove j) s := by
    funext s; funext m
    refine Fin.succAboveCases l ?_ (fun k => ?_) m
    · simp [ins4]
    · by_cases hk : k = j
      · subst hk; simp [ins4]
      · simp [ins4, Function.update_of_ne hk,
          Function.update_of_ne (fun heq => hk (l.succAbove_right_injective heq))]
  have hline : HasDerivAt (fun s : ℝ => ins4 l t (Function.update y j s))
      (Pi.single (l.succAbove j) 1) (y j) := by
    rw [hupd]
    simpa [ins4, Fin.insertNth_apply_succAbove] using
      hasDerivAt_update (ins4 l t y) (l.succAbove j) (y j)
  have hF' : HasFDerivAt F (fderiv ℝ F (ins4 l t y)) (ins4 l t (Function.update y j (y j))) := by
    rw [Function.update_eq_self]
    exact hF.hasFDerivAt
  have hcomp := hF'.comp_hasDerivAt (y j) hline
  have hdiff3 : DifferentiableAt ℝ (fun z : Space => F (ins4 l t z)) y := by
    have hcd : DifferentiableAt ℝ (fun z : Space => ins4 l t z) y := by
      refine differentiableAt_pi.mpr fun m => ?_
      refine Fin.succAboveCases l ?_ (fun k => ?_) m
      · simp [ins4]
      · simpa [ins4] using (differentiableAt_pi.mp differentiableAt_id) k
    exact hF.comp y hcd
  exact pd_eq_of_line hdiff3 (by simpa [pd4, Function.comp_def] using hcomp)

lemma contDiff_ins4 {n : ℕ∞ω} (l : Fin 4) (t : ℝ) :
    ContDiff ℝ n (fun z : Space => ins4 l t z) := by
  refine contDiff_pi.mpr fun m => ?_
  refine Fin.succAboveCases l ?_ (fun k => ?_) m
  · simpa [ins4] using contDiff_const
  · simpa [ins4] using contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k

end Deriv4

section Calculus4

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

lemma pd4_mul {μ : Fin 4} {F G : Spacetime → R} {x : Spacetime}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    pd4 μ (fun y => F y * G y) x = pd4 μ F x * G x + F x * pd4 μ G x := by
  simp only [pd4]
  rw [fderiv_fun_mul' hF hG]
  exact add_comm _ _

lemma pd4_const_smul {μ : Fin 4} {F : Spacetime → R} {x : Spacetime} (c : ℂ)
    (hF : DifferentiableAt ℝ F x) :
    pd4 μ (fun y => c • F y) x = c • pd4 μ F x := by
  simp only [pd4]
  rw [fderiv_fun_const_smul hF]
  rfl

lemma pd4_trace (τ : R →L[ℂ] ℂ) {μ : Fin 4} {F : Spacetime → R} {x : Spacetime}
    (hF : DifferentiableAt ℝ F x) :
    pd4 μ (fun y => τ (F y)) x = τ (pd4 μ F x) := by
  have h := (τ.restrictScalars ℝ).hasFDerivAt.comp x hF.hasFDerivAt
  simp only [pd4]
  rw [show (fun y => τ (F y)) = (τ.restrictScalars ℝ) ∘ F from rfl, h.fderiv]
  rfl

lemma pd4_mul_const_complex {μ : Fin 4} {f : Spacetime → ℂ} {x : Spacetime} (c : ℂ)
    (hf : DifferentiableAt ℝ f x) :
    pd4 μ (fun y => c * f y) x = c * pd4 μ f x := by
  simpa [smul_eq_mul] using pd4_const_smul (R := ℂ) (μ := μ) c hf

/-! ## Part 1: Total-derivative identity `tr(F F̃)/(16π²) = ∂_μ K_μ` and convention analysis -/

/-- Parameterized 4D field strength `F_{μν}(κ) = ∂_μ A_ν - ∂_ν A_μ + κ [A_μ, A_ν]`.
For the printed `torus.tex` L184 & L194–195 conventions, `κ = -I`. -/
def fieldStrength (κ : ℂ) (A : Fin 4 → Spacetime → R) (μ ν : Fin 4) (x : Spacetime) : R :=
  pd4 μ (A ν) x - pd4 ν (A μ) x + κ • (A μ x * A ν x - A ν x * A μ x)

/-- Parameterized Hodge dual `F̃_{μν}(s_dual, κ) = s_dual * ∑_{α,β} ε_{μναβ} F_{αβ}(κ)`.
The standard dual has `s_dual = 1/2`. -/
def dualField (s_dual κ : ℂ) (A : Fin 4 → Spacetime → R) (μ ν : Fin 4) (x : Spacetime) : R :=
  s_dual • ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β • fieldStrength κ A α β x

/-- Parameterized topological density `c * ∑_{μ,ν} τ(F_{μν}(κ) F̃_{μν}(s_dual, κ))`. -/
def topoDensity (c s_dual κ : ℂ) (τ : R →L[ℂ] ℂ) (A : Fin 4 → Spacetime → R) (x : Spacetime) : ℂ :=
  c * ∑ μ : Fin 4, ∑ ν : Fin 4, τ (fieldStrength κ A μ ν x * dualField s_dual κ A μ ν x)

/-- Parameterized Chern-Simons current
`K_μ(γ) = (1 / (4π²)) ∑_{ν,α,β} ε_{μναβ} τ((1/2) A_ν ∂_α A_β + γ A_ν A_α A_β)`.
The printed current (`torus.tex` L184) has `γ = -I / 3`. -/
def csCurrent (γ : ℂ) (τ : R →L[ℂ] ℂ) (A : Fin 4 → Spacetime → R) (x : Spacetime) (μ : Fin 4) : ℂ :=
  (1 / (4 * (π : ℂ) ^ 2)) *
    ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ ((1 / 2 : ℂ) • (A ν x * pd4 α (A β) x) + γ • (A ν x * A α x * A β x))

/-- Printed Chern-Simons current `K_μ` (`Ai:2024vfa`, `torus.tex` L184, `γ = -I / 3`). -/
def printedK (τ : R →L[ℂ] ℂ) (A : Fin 4 → Spacetime → R) (x : Spacetime) (μ : Fin 4) : ℂ :=
  csCurrent (-I / 3) τ A x μ

/-- Printed topological density `(1 / (16π²)) tr(F_{μν} F̃_{μν})` with `F̃_{μν} = (1/2) ε_{μναβ} F_{αβ}`
and `F_{μν} = ∂_μ A_ν - ∂_ν A_μ - i [A_μ, A_ν]` (`Ai:2024vfa#EQ-07`, `torus.tex` L179). -/
def printedTopoDensity (τ : R →L[ℂ] ℂ) (A : Fin 4 → Spacetime → R) (x : Spacetime) : ℂ :=
  topoDensity (1 / (16 * (π : ℂ) ^ 2)) (1 / 2) (-I) τ A x

/-- Quadratic derivative invariant `Φ₁ = ∑ ε_{μναβ} τ((∂_μ A_ν)(∂_α A_β))`. -/
def Phi1 (τ : R →L[ℂ] ℂ) (A : Fin 4 → Spacetime → R) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    eps4 μ ν α β * τ (pd4 μ (A ν) x * pd4 α (A β) x)

/-- Cubic invariant `Φ₂ = ∑ ε_{μναβ} τ((∂_μ A_ν) A_α A_β)`. -/
def Phi2 (τ : R →L[ℂ] ℂ) (A : Fin 4 → Spacetime → R) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    eps4 μ ν α β * τ (pd4 μ (A ν) x * A α x * A β x)

/-- Quartic trace `∑ ε_{μναβ} τ(A_μ A_ν A_α A_β)` vanishes identically by cyclicity of `τ` and
oddness of the 4-cycle `(μ, ν, α, β) ↦ (ν, α, β, μ)`. -/
lemma quartic_eps4_eq_zero (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (M : Fin 4 → R) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ (M μ * M ν * M α * M β) = 0 := by
  set Q := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ (M μ * M ν * M α * M β) with hQ
  have hneg : Q = -Q := by
    have h1 : Q = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        -(eps4 ν α β μ * τ (M ν * M α * M β * M μ)) := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      have hcyc : τ (M μ * M ν * M α * M β) = τ (M ν * M α * M β * M μ) := by
        calc
          τ (M μ * M ν * M α * M β) = τ (M μ * (M ν * M α * M β)) := by simp only [mul_assoc]
          _ = τ (M ν * M α * M β * M μ) := hτ _ _
      rw [hcyc, eps4_cycle4 μ ν α β, neg_mul, neg_neg]
    have hperm : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 ν α β μ * τ (M ν * M α * M β * M μ)) = Q := by
      rw [hQ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
    nth_rw 1 [h1]
    simp only [Finset.sum_neg_distrib]
    exact congrArg Neg.neg hperm
  have h2 : (2 : ℂ) * Q = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Second-derivative term `∑ ε_{μναβ} τ(A_ν ∂_μ ∂_α A_β)` vanishes for `C²` fields by Schwarz
symmetry `∂_μ ∂_α A_β = ∂_α ∂_μ A_β` and antisymmetry of `ε_{μναβ}` in `(μ, α)`. -/
lemma secondDeriv_eps4_eq_zero (τ : R →L[ℂ] ℂ) {A : Fin 4 → Spacetime → R}
    (hA : ∀ μ, ContDiff ℝ 2 (A μ)) (x : Spacetime) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ (A ν x * pd4 μ (pd4 α (A β)) x) = 0 := by
  set S := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ (A ν x * pd4 μ (pd4 α (A β)) x) with hS
  have hneg : S = -S := by
    have h1 : S = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        -(eps4 α ν μ β * τ (A ν x * pd4 α (pd4 μ (A β)) x)) := by
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [pd4_comm (hA β) μ α x, eps4_swap13 μ ν α β, neg_mul, neg_neg]
    have hperm : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 α ν μ β * τ (A ν x * pd4 α (pd4 μ (A β)) x)) = S := by
      rw [hS, Finset.sum_comm]
      conv_lhs =>
        arg 2; ext ν
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    nth_rw 1 [h1]
    simp only [Finset.sum_neg_distrib]
    exact congrArg Neg.neg hperm
  have h2 : (2 : ℂ) * S = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Exact divergence of the parameterized Chern-Simons current `csCurrent γ τ A` for `C²` potentials
and continuous cyclic trace `τ`: `∂_μ K_μ(γ) = (1/(4π²)) ((1/2) Φ₁ + 3 γ Φ₂)`. -/
theorem div4_csCurrent (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ)) (γ : ℂ) (x : Spacetime) :
    div4 (csCurrent γ τ A) x =
      (1 / (4 * (π : ℂ) ^ 2)) * ((1 / 2 : ℂ) * Phi1 τ A x + 3 * γ * Phi2 τ A x) := by
  have hdA (μ : Fin 4) : DifferentiableAt ℝ (A μ) x := (hA μ).differentiable two_ne_zero x
  have hdP (α β : Fin 4) : DifferentiableAt ℝ (pd4 α (A β)) x :=
    (contDiff_pd4 (hA β) α).differentiable one_ne_zero x
  have hterm (μ ν α β : Fin 4) :
      pd4 μ (fun y => eps4 μ ν α β *
        τ ((1 / 2 : ℂ) • (A ν y * pd4 α (A β) y) + γ • (A ν y * A α y * A β y))) x =
      (1 / 2 : ℂ) * (eps4 μ ν α β * τ (pd4 μ (A ν) x * pd4 α (A β) x)) +
      (1 / 2 : ℂ) * (eps4 μ ν α β * τ (A ν x * pd4 μ (pd4 α (A β)) x)) +
      γ * (eps4 μ ν α β * τ (pd4 μ (A ν) x * A α x * A β x)) +
      γ * (eps4 μ ν α β * τ (A ν x * pd4 μ (A α) x * A β x)) +
      γ * (eps4 μ ν α β * τ (A ν x * A α x * pd4 μ (A β) x)) := by
    have h1 : DifferentiableAt ℝ (fun y => A ν y * pd4 α (A β) y) x := (hdA ν).mul (hdP α β)
    have h2 : DifferentiableAt ℝ (fun y => A ν y * A α y) x := (hdA ν).mul (hdA α)
    have h3 : DifferentiableAt ℝ (fun y => A ν y * A α y * A β y) x := h2.mul (hdA β)
    have h1s : DifferentiableAt ℝ (fun y => (1 / 2 : ℂ) • (A ν y * pd4 α (A β) y)) x :=
      h1.const_smul (1 / 2 : ℂ)
    have h3s : DifferentiableAt ℝ (fun y => γ • (A ν y * A α y * A β y)) x :=
      h3.const_smul γ
    have h4 : DifferentiableAt ℝ (fun y => (1 / 2 : ℂ) • (A ν y * pd4 α (A β) y) +
        γ • (A ν y * A α y * A β y)) x := h1s.add h3s
    have h5 : DifferentiableAt ℝ (fun y => τ ((1 / 2 : ℂ) • (A ν y * pd4 α (A β) y) +
        γ • (A ν y * A α y * A β y))) x := (τ.restrictScalars ℝ).differentiableAt.comp x h4
    rw [pd4_mul_const_complex _ h5, pd4_trace τ h4, pd4_add h1s h3s,
      pd4_const_smul _ h1, pd4_const_smul _ h3, pd4_mul (hdA ν) (hdP α β),
      pd4_mul h2 (hdA β), pd4_mul (hdA ν) (hdA α)]
    simp only [add_mul, map_add, map_smul, smul_eq_mul]
    ring
  have hdiff_inner (μ ν α β : Fin 4) :
      DifferentiableAt ℝ (fun y => eps4 μ ν α β *
        τ ((1 / 2 : ℂ) • (A ν y * pd4 α (A β) y) + γ • (A ν y * A α y * A β y))) x := by
    have h1 : DifferentiableAt ℝ (fun y => A ν y * pd4 α (A β) y) x := (hdA ν).mul (hdP α β)
    have h3 : DifferentiableAt ℝ (fun y => A ν y * A α y * A β y) x := ((hdA ν).mul (hdA α)).mul (hdA β)
    have h1s : DifferentiableAt ℝ (fun y => (1 / 2 : ℂ) • (A ν y * pd4 α (A β) y)) x :=
      h1.const_smul (1 / 2 : ℂ)
    have h3s : DifferentiableAt ℝ (fun y => γ • (A ν y * A α y * A β y)) x :=
      h3.const_smul γ
    have h4 : DifferentiableAt ℝ (fun y => (1 / 2 : ℂ) • (A ν y * pd4 α (A β) y) +
        γ • (A ν y * A α y * A β y)) x := h1s.add h3s
    exact ((τ.restrictScalars ℝ).differentiableAt.comp x h4).const_mul _
  have hdiv : div4 (csCurrent γ τ A) x =
      (1 / (4 * (π : ℂ) ^ 2)) *
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          pd4 μ (fun y => eps4 μ ν α β *
            τ ((1 / 2 : ℂ) • (A ν y * pd4 α (A β) y) + γ • (A ν y * A α y * A β y))) x := by
    unfold div4 csCurrent
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hs1 : DifferentiableAt ℝ (fun y => ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ ((1 / 2 : ℂ) • (A ν y * pd4 α (A β) y) + γ • (A ν y * A α y * A β y))) x :=
      DifferentiableAt.fun_sum fun ν _ => DifferentiableAt.fun_sum fun α _ =>
        DifferentiableAt.fun_sum fun β _ => hdiff_inner μ ν α β
    rw [pd4_mul_const_complex _ hs1]
    congr 1
    rw [pd4_sum _ fun ν _ => DifferentiableAt.fun_sum fun α _ =>
      DifferentiableAt.fun_sum fun β _ => hdiff_inner μ ν α β]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [pd4_sum _ fun α _ => DifferentiableAt.fun_sum fun β _ => hdiff_inner μ ν α β]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pd4_sum _ fun β _ => hdiff_inner μ ν α β]
  rw [hdiv]
  congr 1
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [secondDeriv_eps4_eq_zero τ hA x, mul_zero, add_zero]
  have hc2 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ (A ν x * pd4 μ (A α) x * A β x)) = Phi2 τ A x := by
    unfold Phi2
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hstep : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (A ν x * pd4 μ (A α) x * A β x)) =
        ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ α β ν * τ (pd4 μ (A α) x * A β x * A ν x) := by
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => ?_
      rw [← eps4_cycle234 μ ν α β]
      congr 1
      calc
        τ (A ν x * pd4 μ (A α) x * A β x) = τ (A ν x * (pd4 μ (A α) x * A β x)) := by
          simp only [mul_assoc]
        _ = τ (pd4 μ (A α) x * A β x * A ν x) := hτ _ _
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
  have hc3 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ (A ν x * A α x * pd4 μ (A β) x)) = Phi2 τ A x := by
    unfold Phi2
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hstep : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (A ν x * A α x * pd4 μ (A β) x)) =
        ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ β ν α * τ (pd4 μ (A β) x * A ν x * A α x) := by
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun β _ => ?_
      rw [← eps4_cycle243 μ ν α β]
      congr 1
      calc
        τ (A ν x * A α x * pd4 μ (A β) x) = τ (pd4 μ (A β) x * (A ν x * A α x)) := hτ _ _
        _ = τ (pd4 μ (A β) x * A ν x * A α x) := by simp only [mul_assoc]
    rw [hstep]
    conv_lhs =>
      arg 2; ext ν
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hc2, hc3]
  unfold Phi1 Phi2
  ring

/-- Exact algebraic expansion of `topoDensity c s_dual κ τ A` for cyclic `τ`:
`c * tr(F(κ) F̃(s_dual, κ)) = c * s_dual * (4 Φ₁ + 8 κ Φ₂)`. -/
theorem topoDensity_eq (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (A : Fin 4 → Spacetime → R) (c s_dual κ : ℂ) (x : Spacetime) :
    topoDensity c s_dual κ τ A x = c * s_dual * (4 * Phi1 τ A x + 8 * κ * Phi2 τ A x) := by
  let H : Fin 4 → Fin 4 → R := fun μ ν => pd4 μ (A ν) x + κ • (A μ x * A ν x)
  have hF (μ ν : Fin 4) : fieldStrength κ A μ ν x = H μ ν - H ν μ := by
    simp only [fieldStrength, H, smul_sub]
    abel
  have hexpand : (∑ μ : Fin 4, ∑ ν : Fin 4, τ (fieldStrength κ A μ ν x * dualField s_dual κ A μ ν x)) =
      s_dual * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (fieldStrength κ A μ ν x * fieldStrength κ A α β x) := by
    simp only [dualField, mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, map_sum]
  have hsym : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ (fieldStrength κ A μ ν x * fieldStrength κ A α β x)) =
      4 * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (H μ ν * H α β) := by
    have hsplit : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (fieldStrength κ A μ ν x * fieldStrength κ A α β x)) =
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β * τ (H μ ν * H α β)) -
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β * τ (H μ ν * H β α)) -
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β * τ (H ν μ * H α β)) +
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β * τ (H ν μ * H β α)) := by
      simp_rw [hF, sub_mul, mul_sub, map_sub, mul_sub, Finset.sum_sub_distrib]
      ring
    have s1 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (H μ ν * H β α)) =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ ν α β * τ (H μ ν * H α β)) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [eps4_swap34, neg_mul]
    have s2 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (H ν μ * H α β)) =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ ν α β * τ (H μ ν * H α β)) := by
      simp only [← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [eps4_swap12, neg_mul]
    have s3 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (H ν μ * H β α)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ ν α β * τ (H μ ν * H α β) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [eps4_swap12, eps4_swap34, neg_neg]
    rw [hsplit, s1, s2, s3]
    ring
  have hHH : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ (H μ ν * H α β)) = Phi1 τ A x + 2 * κ * Phi2 τ A x := by
    have hmul (μ ν α β : Fin 4) :
        eps4 μ ν α β * τ (H μ ν * H α β) =
        eps4 μ ν α β * τ (pd4 μ (A ν) x * pd4 α (A β) x) +
        κ * (eps4 μ ν α β * τ (pd4 μ (A ν) x * A α x * A β x)) +
        κ * (eps4 μ ν α β * τ (A μ x * A ν x * pd4 α (A β) x)) +
        κ ^ 2 * (eps4 μ ν α β * τ (A μ x * A ν x * A α x * A β x)) := by
      simp only [H, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
        smul_eq_mul, mul_assoc]
      ring
    simp_rw [hmul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hq := quartic_eps4_eq_zero τ hτ (fun μ => A μ x)
    rw [hq, mul_zero, add_zero]
    have hcross : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (A μ x * A ν x * pd4 α (A β) x)) = Phi2 τ A x := by
      unfold Phi2
      have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ ν α β * τ (A μ x * A ν x * pd4 α (A β) x)) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            eps4 α β μ ν * τ (pd4 α (A β) x * A μ x * A ν x) := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [eps4_swapPairs]
        congr 1
        calc
          τ (A μ x * A ν x * pd4 α (A β) x) = τ (pd4 α (A β) x * (A μ x * A ν x)) := hτ _ _
          _ = τ (pd4 α (A β) x * A μ x * A ν x) := by simp only [mul_assoc]
      rw [h1]
      -- Swap (μ, ν) with (α, β)
      conv_lhs =>
        arg 2; ext μ
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      conv_lhs =>
        arg 2; ext μ
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hcross]
    unfold Phi1 Phi2
    ring
  unfold topoDensity
  rw [hexpand, hsym, hHH]
  ring

/-- Exact matching identity for continuous cyclic `τ`, `C²` potentials `A`, and arbitrary
commutator coupling `κ`: setting `c = 1/(16π²)`, `s_dual = 1/2`, and `γ = κ / 3` gives
`topoDensity = div4 (csCurrent (κ / 3))`. -/
theorem topoDensity_eq_div4_csCurrent (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ)) (κ : ℂ) (x : Spacetime) :
    topoDensity (1 / (16 * (π : ℂ) ^ 2)) (1 / 2) κ τ A x =
      div4 (csCurrent (κ / 3) τ A) x := by
  rw [topoDensity_eq τ hτ A _ _ κ x, div4_csCurrent τ hτ hA (κ / 3) x]
  ring

/-- **Headline Part 1 theorem (`Ai:2024vfa#EQ-07`, `torus.tex` L179 & L184):**
For cyclic `τ`, `C²` potentials `A`, `F_{μν} = ∂_μ A_ν - ∂_ν A_μ - i [A_μ, A_ν]`,
`F̃_{μν} = (1/2) ε_{μναβ} F_{αβ}`, and `K_μ = (1/(4π²)) ε_{μναβ} τ((1/2) A_ν ∂_α A_β - (i/3) A_ν A_α A_β)`:
`(1/(16π²)) τ(F_{μν} F̃_{μν}) = ∂_μ K_μ`. -/
theorem printedTopoDensity_eq_div4_printedK (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ)) (x : Spacetime) :
    printedTopoDensity τ A x = div4 (printedK τ A) x :=
  topoDensity_eq_div4_csCurrent τ hτ hA (-I) x

/-- Specialization of `printedTopoDensity_eq_div4_printedK` to `N × N` complex matrices with
`traceCLM N`. -/
theorem matrix_printedTopoDensity_eq_div4_printedK (N : ℕ)
    {A : Fin 4 → Spacetime → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ μ, ContDiff ℝ 2 (A μ))
    (x : Spacetime) :
    printedTopoDensity (traceCLM N) A x = div4 (printedK (traceCLM N) A) x :=
  printedTopoDensity_eq_div4_printedK (traceCLM N) (traceCLM_comm N) hA x

/-- **Convention mismatch 1 (dual normalization without `1/2`):**
For continuous cyclic `τ`, `C²` potentials `A`, and `κ = -I`, using `F̃_{μν} = ε_{μναβ} F_{αβ}`
(`s_dual = 1`) with prefactor `1/(16π²)` gives exactly twice `∂_μ K_μ`. -/
theorem topoDensity_noHalf_mismatch (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ)) (x : Spacetime) :
    topoDensity (1 / (16 * (π : ℂ) ^ 2)) 1 (-I) τ A x = 2 * div4 (printedK τ A) x := by
  change topoDensity (1 / (16 * (π : ℂ) ^ 2)) 1 (-I) τ A x = 2 * div4 (csCurrent (-I / 3) τ A) x
  rw [topoDensity_eq τ hτ A _ _ (-I) x, div4_csCurrent τ hτ hA (-I / 3) x]
  ring

/-- **Convention mismatch 2 (opposite commutator sign `κ = +I` with printed `γ = -I/3`):**
For continuous cyclic `τ` and `C²` potentials `A`, pairing `c = 1/(16π²)`, `s_dual = 1/2`,
`κ = +I` with printed `γ = -I/3` gives discrepancy `(I / (2π²)) * Φ₂`. -/
theorem topoDensity_wrongCoupling_mismatch (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ)) (x : Spacetime) :
    topoDensity (1 / (16 * (π : ℂ) ^ 2)) (1 / 2) I τ A x - div4 (printedK τ A) x =
      (I / (2 * (π : ℂ) ^ 2)) * Phi2 τ A x := by
  change topoDensity (1 / (16 * (π : ℂ) ^ 2)) (1 / 2) I τ A x - div4 (csCurrent (-I / 3) τ A) x = _
  rw [topoDensity_eq τ hτ A _ _ I x, div4_csCurrent τ hτ hA (-I / 3) x]
  ring

/-- **Generator-basis expansion (`torus.tex` L188):**
For continuous cyclic `τ` and components differentiable at `x` (`∀ μ a, DifferentiableAt ℝ (comp μ a) x`),
if `A_μ(x) = ∑ a, comp μ a x • T a` over a finite basis `T : ι → R` with
`τ(T a * T b) = lam * δ_{ab}` and `[T a, T b] = (sigma * I) • ∑ c, f a b c • T c`, then
`printedK τ A x μ` equals `(lam / (8π²)) * ∑ ε_{μναβ} (A^a_ν ∂_α A^a_β + (sigma / 3) f^{abc} A^a_ν A^b_α A^c_β)`. -/
theorem csCurrent_generator_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (T : ι → R) (lam sigma : ℂ) (f : ι → ι → ι → ℂ)
    (horth : ∀ a b : ι, τ (T a * T b) = lam * (if a = b then 1 else 0))
    (hcomm : ∀ a b : ι, T a * T b - T b * T a = (sigma * I) • ∑ c : ι, f a b c • T c)
    (comp : Fin 4 → ι → Spacetime → ℂ) (x : Spacetime)
    (hcomp : ∀ μ a, DifferentiableAt ℝ (comp μ a) x) (μ : Fin 4) :
    let A : Fin 4 → Spacetime → R := fun ν y => ∑ a : ι, comp ν a y • T a
    printedK τ A x μ =
      (lam / (8 * (π : ℂ) ^ 2)) *
        ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β *
          ((∑ a : ι, comp ν a x * pd4 α (comp β a) x) +
           (sigma / 3) * ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c * comp ν a x * comp α b x * comp β c x) := by
  intro A
  have hpdA (α β : Fin 4) : pd4 α (A β) x = ∑ b : ι, pd4 α (comp β b) x • T b := by
    have hd (b : ι) : DifferentiableAt ℝ (fun y => comp β b y • T b) x :=
      (hcomp β b).smul_const (T b)
    change pd4 α (fun y => ∑ b : ι, comp β b y • T b) x = _
    rw [pd4_sum _ fun b _ => hd b]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pd4]
    rw [fderiv_smul_const (hcomp β b) (T b)]
    rfl
  have hquad (ν α β : Fin 4) :
      τ (A ν x * pd4 α (A β) x) = lam * ∑ a : ι, comp ν a x * pd4 α (comp β a) x := by
    rw [hpdA α β]
    simp only [A, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
      map_smul, smul_eq_mul, horth]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsum : (∑ b : ι, pd4 α (comp β b) x * (comp ν a x * (lam * if a = b then 1 else 0))) =
        ∑ b : ι, if a = b then lam * (comp ν a x * pd4 α (comp β b) x) else 0 :=
      Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq]
    simp
  have htriple_eq (a b c : ι) : τ (T a * (T b * T c - T c * T b)) = sigma * I * lam * f a b c := by
    have h1 : τ (T a * (T b * T c - T c * T b)) = τ ((T a * T b - T b * T a) * T c) := by
      simp only [mul_sub, sub_mul, map_sub, mul_assoc]
      have hc : τ (T a * (T c * T b)) = τ (T b * (T a * T c)) := by
        rw [← mul_assoc, hτ (T a * T c) (T b)]
      rw [hc]
    rw [h1, hcomm a b, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, smul_eq_mul]
    simp only [smul_mul_assoc, map_smul, smul_eq_mul, horth]
    have hsum : (∑ d : ι, f a b d * (lam * if d = c then 1 else 0)) = f a b c * lam := by
      have : (∑ d : ι, f a b d * (lam * if d = c then 1 else 0)) =
          ∑ d : ι, if d = c then f a b d * lam else 0 :=
        Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      rw [this, Finset.sum_ite_eq']
      simp
    rw [hsum]
    ring
  have hcubic : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ (A ν x * A α x * A β x)) =
      (1 / 2 : ℂ) * sigma * I * lam *
        ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β *
          ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c * comp ν a x * comp α b x * comp β c x := by
    have hanti : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (A ν x * A α x * A β x)) =
        (1 / 2 : ℂ) * ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ ν α β * τ (A ν x * (A α x * A β x - A β x * A α x)) := by
      have hswap : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ ν α β * τ (A ν x * A β x * A α x)) =
          -(∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            eps4 μ ν α β * τ (A ν x * A α x * A β x)) := by
        simp only [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [eps4_swap34, neg_mul]
      have hsub : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ ν α β * τ (A ν x * (A α x * A β x - A β x * A α x))) =
          (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β * τ (A ν x * A α x * A β x)) -
          (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β * τ (A ν x * A β x * A α x)) := by
        simp_rw [mul_sub, map_sub, mul_sub, Finset.sum_sub_distrib, mul_assoc]
      rw [hsub, hswap]
      ring
    rw [hanti]
    have hinner (ν α β : Fin 4) :
        τ (A ν x * (A α x * A β x - A β x * A α x)) =
        sigma * I * lam *
          ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c * comp ν a x * comp α b x * comp β c x := by
      have hAB : A α x * A β x - A β x * A α x =
          ∑ b : ι, ∑ c : ι, (comp α b x * comp β c x) • (T b * T c - T c * T b) := by
        have h1 : A α x * A β x = ∑ b : ι, ∑ c : ι, (comp α b x * comp β c x) • (T b * T c) := by
          simp only [A, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ => by rw [smul_smul, mul_comm]
        have h2 : A β x * A α x = ∑ b : ι, ∑ c : ι, (comp α b x * comp β c x) • (T c * T b) := by
          simp only [A, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ => by rw [smul_smul]
        rw [h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => (smul_sub _ _ _).symm
      rw [hAB]
      simp only [A, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
        map_smul, smul_eq_mul, htriple_eq]
      -- Swap order from (b, c, a) to (a, b, c)
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hinner]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  have h1 : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * (1 / 2 : ℂ) * (lam * ∑ a : ι, comp ν a x * pd4 α (comp β a) x)) =
      (1 / 2 : ℂ) * lam * ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * ∑ a : ι, comp ν a x * pd4 α (comp β a) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  have h2 : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * (-I / 3) * τ (A ν x * A α x * A β x)) =
      (-I / 3) * ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (A ν x * A α x * A β x) := by
    have pull3 (c : ℂ) (g : Fin 4 → Fin 4 → Fin 4 → ℂ) :
        (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β * c * g ν α β) =
        c * ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β * g ν α β := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    exact pull3 (-I / 3) (fun ν α β => τ (A ν x * A α x * A β x))
  have h12 : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * τ ((1 / 2 : ℂ) • (A ν x * pd4 α (A β) x) + (-I / 3) • (A ν x * A α x * A β x))) =
      (1 / 2 : ℂ) * lam * (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * ∑ a : ι, comp ν a x * pd4 α (comp β a) x) +
      (-I / 3) * (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ (A ν x * A α x * A β x)) := by
    have hsplit : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        eps4 μ ν α β * τ ((1 / 2 : ℂ) • (A ν x * pd4 α (A β) x) + (-I / 3) • (A ν x * A α x * A β x))) =
        (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ ν α β * (1 / 2 : ℂ) * (lam * ∑ a : ι, comp ν a x * pd4 α (comp β a) x)) +
        (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          eps4 μ ν α β * (-I / 3) * τ (A ν x * A α x * A β x)) := by
      have hterm (ν α β : Fin 4) :
          eps4 μ ν α β * τ ((1 / 2 : ℂ) • (A ν x * pd4 α (A β) x) + (-I / 3) • (A ν x * A α x * A β x)) =
          eps4 μ ν α β * (1 / 2 : ℂ) * (lam * ∑ a : ι, comp ν a x * pd4 α (comp β a) x) +
          eps4 μ ν α β * (-I / 3) * τ (A ν x * A α x * A β x) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hquad ν α β]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hsplit, h1, h2]
  unfold printedK csCurrent
  rw [h12, hcubic]
  have hI2 : (-I / 3) * ((1 / 2 : ℂ) * sigma * I * lam) = (1 / 6 : ℂ) * lam * sigma := by
    have : I * I = -1 := Complex.I_mul_I
    linear_combination -(1 / 6 : ℂ) * sigma * lam * this
  rw [← mul_assoc (-I / 3), hI2]
  have hcomb_r : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      eps4 μ ν α β * ((sigma / 3) * ∑ a : ι, ∑ b : ι, ∑ c : ι,
        f a b c * comp ν a x * comp α b x * comp β c x)) =
      (sigma / 3) * ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β *
        ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c * comp ν a x * comp α b x * comp β c x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  have hcomb : (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β *
        ((∑ a : ι, comp ν a x * pd4 α (comp β a) x) +
         (sigma / 3) * ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c * comp ν a x * comp α b x * comp β c x)) =
      (∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β *
        ∑ a : ι, comp ν a x * pd4 α (comp β a) x) +
      (sigma / 3) * ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β *
        ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c * comp ν a x * comp α b x * comp β c x := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    exact congrArg (_ + ·) hcomb_r
  rw [hcomb]
  ring

/-- Exact match with `torus.tex` L188 for continuous cyclic `τ`, a finite basis `T : ι → R`, and
components differentiable at `x` (`∀ μ a, DifferentiableAt ℝ (comp μ a) x`), at the standard
`SU(N)` fundamental-representation normalization `τ(T^a T^b) = (1/2) δ^{ab}` (`lam = 1/2`) and
`[T^a, T^b] = +i f^{abc} T^c` (`sigma = 1`). -/
theorem csCurrent_generator_match_L188 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    (T : ι → R) (f : ι → ι → ι → ℂ)
    (horth : ∀ a b : ι, τ (T a * T b) = (1 / 2 : ℂ) * (if a = b then 1 else 0))
    (hcomm : ∀ a b : ι, T a * T b - T b * T a = I • ∑ c : ι, f a b c • T c)
    (comp : Fin 4 → ι → Spacetime → ℂ) (x : Spacetime)
    (hcomp : ∀ μ a, DifferentiableAt ℝ (comp μ a) x) (μ : Fin 4) :
    let A : Fin 4 → Spacetime → R := fun ν y => ∑ a : ι, comp ν a y • T a
    printedK τ A x μ =
      (1 / (16 * (π : ℂ) ^ 2)) *
        ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, eps4 μ ν α β *
          ((∑ a : ι, comp ν a x * pd4 α (comp β a) x) +
           (1 / 3 : ℂ) * ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c * comp ν a x * comp α b x * comp β c x) := by
  intro A
  have h := csCurrent_generator_expansion τ hτ T (1 / 2) 1 f horth (by simpa using hcomm) comp x hcomp μ
  change printedK τ A x μ = _ at h
  rw [h]
  have hcoef : ((1 / 2 : ℂ) / (8 * (π : ℂ) ^ 2)) = 1 / (16 * (π : ℂ) ^ 2) := by ring
  rw [hcoef]

end Calculus4

section MismatchWitness

/-- Pauli matrix `σ₁`. -/
def pauli1 : Mat := !![0, 1; 1, 0]
def pauli2 : Mat := !![0, -I; I, 0]
def pauli3 : Mat := !![1, 0; 0, -1]

/-- Concrete `C²` `2 × 2` potential `A 0 = 0`, `A 1 (x) = (x 0 : ℂ) • σ₁`, `A 2 = σ₂`, `A 3 = σ₃`
satisfying `Phi2 (traceCLM 2) mismatchPot x = 4 * I` at every `x : Spacetime`. -/
def mismatchPot : Fin 4 → Spacetime → Mat
  | 0 => fun _ => 0
  | 1 => fun x => (x 0 : ℂ) • pauli1
  | 2 => fun _ => pauli2
  | 3 => fun _ => pauli3

lemma contDiff_mismatchPot (μ : Fin 4) : ContDiff ℝ 2 (mismatchPot μ) := by
  fin_cases μ
  · exact contDiff_const
  · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0 : Fin 4))).smul contDiff_const)
  · exact contDiff_const
  · exact contDiff_const

lemma pd4_mismatchPot (μ ν : Fin 4) (x : Spacetime) :
    pd4 μ (mismatchPot ν) x = if μ = 0 ∧ ν = 1 then pauli1 else 0 := by
  have h01 : pd4 0 (mismatchPot 1) x = pauli1 := by
    refine pd4_eq_of_line ((contDiff_mismatchPot 1).differentiable two_ne_zero x) ?_
    have hline : (fun t : ℝ => mismatchPot 1 (Function.update x 0 t)) = fun t : ℝ => (t : ℂ) • pauli1 := by
      funext t; simp [mismatchPot]
    rw [hline]
    have hd : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) (x 0) :=
      Complex.ofRealCLM.hasDerivAt
    simpa using hd.smul_const pauli1
  fin_cases ν
  · simp [mismatchPot, pd4_const]
  · fin_cases μ
    · simpa using h01
    · change pd4 1 (mismatchPot 1) x = 0
      refine pd4_eq_of_line ((contDiff_mismatchPot 1).differentiable two_ne_zero x) ?_
      have hline : (fun t : ℝ => mismatchPot 1 (Function.update x 1 t)) = fun _ => (x 0 : ℂ) • pauli1 := by
        funext t; simp [mismatchPot]
      rw [hline]; exact hasDerivAt_const _ _
    · change pd4 2 (mismatchPot 1) x = 0
      refine pd4_eq_of_line ((contDiff_mismatchPot 1).differentiable two_ne_zero x) ?_
      have hline : (fun t : ℝ => mismatchPot 1 (Function.update x 2 t)) = fun _ => (x 0 : ℂ) • pauli1 := by
        funext t; simp [mismatchPot]
      rw [hline]; exact hasDerivAt_const _ _
    · change pd4 3 (mismatchPot 1) x = 0
      refine pd4_eq_of_line ((contDiff_mismatchPot 1).differentiable two_ne_zero x) ?_
      have hline : (fun t : ℝ => mismatchPot 1 (Function.update x 3 t)) = fun _ => (x 0 : ℂ) • pauli1 := by
        funext t; simp [mismatchPot]
      rw [hline]; exact hasDerivAt_const _ _
  · simp [mismatchPot, pd4_const]
  · simp [mismatchPot, pd4_const]

/-- Concrete witness that pairing `κ = +I` with printed `γ = -I/3` fails on `2 × 2` matrices:
for `mismatchPot` at every `x : Spacetime`, `Phi2 = 4 I` and
`topoDensity (1/(16π²)) (1/2) I ≠ div4 printedK` (with discrepancy `-2 / π²` via
`topoDensity_wrongCoupling_mismatch`). -/
theorem su2_coupling_mismatch_witness (x : Spacetime) :
    Phi2 (traceCLM 2) mismatchPot x = 4 * I ∧
    topoDensity (1 / (16 * (π : ℂ) ^ 2)) (1 / 2) I (traceCLM 2) mismatchPot x ≠
      div4 (printedK (traceCLM 2) mismatchPot) x := by
  have hPhi : Phi2 (traceCLM 2) mismatchPot x = 4 * I := by
    unfold Phi2
    simp only [Fin.sum_univ_four, pd4_mismatchPot, Fin.reduceEq, and_self, and_false, false_and,
      ↓reduceIte, zero_mul, map_zero, mul_zero, add_zero, zero_add]
    simp only [eps4, eps4Int, cmpSign4, mismatchPot, pauli1, pauli2, pauli3, traceCLM_apply,
      Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Complex.I_sq]
    ring
  refine ⟨hPhi, ?_⟩
  intro heq
  have hdiff := topoDensity_wrongCoupling_mismatch (traceCLM 2) (traceCLM_comm 2)
    contDiff_mismatchPot x
  rw [heq, sub_self, hPhi] at hdiff
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hval : (I / (2 * (π : ℂ) ^ 2)) * (4 * I) = -2 / (π : ℂ) ^ 2 := by
    have hI2 : I * I = -1 := Complex.I_mul_I
    field_simp [hpi]
    linear_combination 4 * hI2
  rw [hval] at hdiff
  have hne : (-2 : ℂ) / (π : ℂ) ^ 2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero 2 hpi)
  exact hne hdiff.symm

end MismatchWitness

/-! ## Part 2: Box integral reduced to eight 3D face integrals -/

section BoxFaces

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- The 3D box `[a ∘ l.succAbove, b ∘ l.succAbove]` indexing the face transverse to direction `l`. -/
def faceSet (a b : Spacetime) (l : Fin 4) : Set Space :=
  Set.Icc (a ∘ l.succAbove) (b ∘ l.succAbove)

/-- The net outward flux of a 4-vector field `K` across the pair of opposite faces `x_l = b l`
and `x_l = a l`. -/
def faceFlux (K : Spacetime → Fin 4 → ℂ) (a b : Spacetime) (l : Fin 4) : ℂ :=
  (∫ y in faceSet a b l, K (ins4 l (b l) y) l) -
    (∫ y in faceSet a b l, K (ins4 l (a l) y) l)

/-- Restriction of the three tangential components of `A` to the 3D slice `x_l = t`. -/
def faceField (A : Fin 4 → Spacetime → R) (l : Fin 4) (t : ℝ) : Fin 3 → Space → R :=
  fun j y => A (l.succAbove j) (ins4 l t y)

lemma contDiff_faceField {n : ℕ∞ω} {A : Fin 4 → Spacetime → R}
    (hA : ∀ μ, ContDiff ℝ n (A μ)) (l : Fin 4) (t : ℝ) (j : Fin 3) :
    ContDiff ℝ n (faceField A l t j) :=
  (hA (l.succAbove j)).comp (contDiff_ins4 l t)

lemma contDiff_csCurrent (τ : R →L[ℂ] ℂ) {A : Fin 4 → Spacetime → R}
    (hA : ∀ μ, ContDiff ℝ 2 (A μ)) (γ : ℂ) :
    ContDiff ℝ 1 (csCurrent γ τ A) := by
  refine contDiff_pi.mpr fun μ => ?_
  have hterm (ν α β : Fin 4) :
      ContDiff ℝ 1 fun x =>
        eps4 μ ν α β * τ ((1 / 2 : ℂ) • (A ν x * pd4 α (A β) x) + γ • (A ν x * A α x * A β x)) := by
    have h1 : ContDiff ℝ 1 fun x => A ν x * pd4 α (A β) x :=
      ((hA ν).of_le one_le_two).mul (contDiff_pd4 (hA β) α)
    have h2 : ContDiff ℝ 1 fun x => A ν x * A α x * A β x :=
      (((hA ν).of_le one_le_two).mul ((hA α).of_le one_le_two)).mul ((hA β).of_le one_le_two)
    have h3 : ContDiff ℝ 1 fun x => (1 / 2 : ℂ) • (A ν x * pd4 α (A β) x) +
        γ • (A ν x * A α x * A β x) := (h1.const_smul _).add (h2.const_smul _)
    exact contDiff_const.mul ((τ.restrictScalars ℝ).contDiff.comp h3)
  exact contDiff_const.mul (ContDiff.sum fun ν _ => ContDiff.sum fun α _ =>
    ContDiff.sum fun β _ => hterm ν α β)

lemma continuous_div4 {K : Spacetime → Fin 4 → ℂ} (hK : ContDiff ℝ 1 K) :
    Continuous (div4 K) := by
  unfold div4 pd4
  exact continuous_finsetSum _ fun μ _ =>
    ((contDiff_pi.mp hK μ).continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- **4D Divergence theorem on a box (`Part 2`):**
For any `C¹` 4-vector field `K` and `a ≤ b`, `∫_{[a, b]} div4 K` equals the sum of the four
opposite-face differences (eight 3D face integrals). -/
theorem box_integral_eq_eight_faces {K : Spacetime → Fin 4 → ℂ} (hK : ContDiff ℝ 1 K)
    (a b : Spacetime) (hab : a ≤ b) :
    ∫ x in Set.Icc a b, div4 K x = ∑ l : Fin 4, faceFlux K a b l := by
  have hd : ∀ x, HasFDerivAt K (fderiv ℝ K x) x := fun x =>
    (hK.differentiable one_ne_zero x).hasFDerivAt
  have he : div4 K = fun x => ∑ μ : Fin 4, fderiv ℝ K x (Pi.single μ 1) μ := by
    funext x
    refine Finset.sum_congr rfl fun μ _ => ?_
    change fderiv ℝ (fun y => K y μ) x (Pi.single μ 1) = _
    rw [fderiv_apply (hK.differentiable one_ne_zero x)]
    rfl
  have hi := (continuous_div4 hK).integrableOn_Icc (a := a) (b := b) (μ := volume)
  rw [he] at hi ⊢
  exact integral_divergence_of_hasFDerivAt_off_countable a b hab K (fderiv ℝ K) ∅
    Set.countable_empty hK.continuous.continuousOn (fun x _ => hd x) hi

/-- **Box integral of the topological density reduced to eight face integrals (`Part 2`):**
For cyclic `τ`, `C²` potentials `A`, and `a ≤ b`,
`∫_{[a, b]} printedTopoDensity τ A = ∑ l : Fin 4, faceFlux (printedK τ A) a b l`. -/
theorem box_topoCharge_eq_eight_faces (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ))
    (a b : Spacetime) (hab : a ≤ b) :
    ∫ x in Set.Icc a b, printedTopoDensity τ A x = ∑ l : Fin 4, faceFlux (printedK τ A) a b l := by
  have hcongr : (fun x => printedTopoDensity τ A x) = (fun x => div4 (printedK τ A) x) :=
    funext (printedTopoDensity_eq_div4_printedK τ hτ hA)
  rw [hcongr]
  exact box_integral_eq_eight_faces (contDiff_csCurrent τ hA (-I / 3)) a b hab

/-- **Pointwise identification of `printedK` on face `l` with `T001_152.cs` (for `C¹` potentials `A`):**
`printedK τ A (ins4 l t y) l = (-1)^l * cs τ (val (faceField A l t) y) (curl (faceField A l t) y) / (8π²)`.
For `l = 3` (`x₄`-face), `(-1)^3 = -1` under `eps4 0 1 2 3 = +1`. -/
theorem printedK_face_eq_cs (τ : R →L[ℂ] ℂ) {A : Fin 4 → Spacetime → R}
    (hA : ∀ μ, ContDiff ℝ 1 (A μ)) (l : Fin 4) (t : ℝ) (y : Space) :
    printedK τ A (ins4 l t y) l =
      (-1 : ℂ) ^ (l : ℕ) *
        cs τ (val (faceField A l t) y) (curl (faceField A l t) y) / (8 * (π : ℂ) ^ 2) := by
  unfold printedK csCurrent
  rw [sum_eps4_fixed_first l]
  have hpd (j k : Fin 3) :
      pd4 (l.succAbove j) (A (l.succAbove k)) (ins4 l t y) = pd j (faceField A l t k) y :=
    (pd_ins4 ((hA (l.succAbove k)).differentiable one_ne_zero (ins4 l t y))).symm
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      τ ((1 / 2 : ℂ) • (faceField A l t i y * pd j (faceField A l t k) y) +
        (-I / 3) • (faceField A l t i y * faceField A l t j y * faceField A l t k y))) =
      (1 / 2 : ℂ) * cs τ (val (faceField A l t) y) (curl (faceField A l t) y) := by
    have heps3 (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
        (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * f i j k) =
        f 0 1 2 - f 0 2 1 + f 1 2 0 - f 1 0 2 + f 2 0 1 - f 2 1 0 := by
      simp only [Fin.sum_univ_three]
      have hval (i j k : Fin 3) : eps3 i j k = (eps3Int i j k : ℂ) := rfl
      simp only [hval]
      norm_num [eps3Int, cmpSign3]
      ring
    rw [heps3]
    simp only [cs, pair, cube, wedge, val, curl, map_add, map_sub, map_smul, smul_eq_mul,
      mul_sub, mul_assoc]
    ring
  have hrew : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
      τ ((1 / 2 : ℂ) • (A (l.succAbove i) (ins4 l t y) *
          pd4 (l.succAbove j) (A (l.succAbove k)) (ins4 l t y)) +
        (-I / 3) • (A (l.succAbove i) (ins4 l t y) *
          A (l.succAbove j) (ins4 l t y) * A (l.succAbove k) (ins4 l t y)))) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k *
        τ ((1 / 2 : ℂ) • (faceField A l t i y * pd j (faceField A l t k) y) +
          (-I / 3) • (faceField A l t i y * faceField A l t j y * faceField A l t k y)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [hpd j k]
    rfl
  rw [hrew, hsum]
  ring

/-- Integrated face identity (for `C¹` potentials `A`): on each 3-face `x_l = t`, the face integral
of `printedK` equals `(-1)^l * csFunctional τ (faceField A l t) (a ∘ l.succAbove) (b ∘ l.succAbove)`. -/
theorem faceIntegral_printedK_eq_csFunctional (τ : R →L[ℂ] ℂ) {A : Fin 4 → Spacetime → R}
    (hA : ∀ μ, ContDiff ℝ 1 (A μ)) (a b : Spacetime) (l : Fin 4) (t : ℝ) :
    ∫ y in faceSet a b l, printedK τ A (ins4 l t y) l =
      (-1 : ℂ) ^ (l : ℕ) * csFunctional τ (faceField A l t) (a ∘ l.succAbove) (b ∘ l.succAbove) := by
  have hcongr : (fun y => printedK τ A (ins4 l t y) l) =
      fun y => ((-1 : ℂ) ^ (l : ℕ) / (8 * (π : ℂ) ^ 2)) *
        cs τ (val (faceField A l t) y) (curl (faceField A l t) y) := by
    funext y
    rw [printedK_face_eq_cs τ hA l t y]
    ring
  rw [hcongr, integral_const_mul]
  unfold csFunctional faceSet
  ring

/-- Net flux across opposite faces `x_l = b l` and `x_l = a l` in terms of `T001_152.csFunctional`
(for `C¹` potentials `A`). -/
theorem faceFlux_printedK_eq_csFunctional_diff (τ : R →L[ℂ] ℂ) {A : Fin 4 → Spacetime → R}
    (hA : ∀ μ, ContDiff ℝ 1 (A μ)) (a b : Spacetime) (l : Fin 4) :
    faceFlux (printedK τ A) a b l =
      (-1 : ℂ) ^ (l : ℕ) *
        (csFunctional τ (faceField A l (b l)) (a ∘ l.succAbove) (b ∘ l.succAbove) -
         csFunctional τ (faceField A l (a l)) (a ∘ l.succAbove) (b ∘ l.succAbove)) := by
  unfold faceFlux
  rw [faceIntegral_printedK_eq_csFunctional τ hA a b l (b l),
    faceIntegral_printedK_eq_csFunctional τ hA a b l (a l)]
  ring

/-- On the temporal (`l = 3`, i.e. `x₄`) faces (for `C¹` potentials `A`), under `eps4 0 1 2 3 = +1`
(`eps4 3 0 1 2 = -1`), `faceFlux (printedK τ A) a b 3 = W[A(·, a 3)] - W[A(·, b 3)]`. -/
theorem faceFlux_three_eq_csFunctional_diff (τ : R →L[ℂ] ℂ) {A : Fin 4 → Spacetime → R}
    (hA : ∀ μ, ContDiff ℝ 1 (A μ)) (a b : Spacetime) :
    faceFlux (printedK τ A) a b 3 =
      csFunctional τ (faceField A 3 (a 3)) (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove) -
      csFunctional τ (faceField A 3 (b 3)) (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove) := by
  rw [faceFlux_printedK_eq_csFunctional_diff τ hA a b 3]
  norm_num

/-- **Negated `l = 3` face flux (for `C¹` potentials `A`):**
`-faceFlux (printedK τ A) a b 3 = W[A(·, b 3)] - W[A(·, a 3)]` (corresponding to the opposite
orientation `ε_{4123} = +1`). -/
theorem orientation_flip_signs (τ : R →L[ℂ] ℂ) {A : Fin 4 → Spacetime → R}
    (hA : ∀ μ, ContDiff ℝ 1 (A μ)) (a b : Spacetime) :
    -faceFlux (printedK τ A) a b 3 =
      csFunctional τ (faceField A 3 (b 3)) (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove) -
      csFunctional τ (faceField A 3 (a 3)) (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove) := by
  rw [faceFlux_three_eq_csFunctional_diff τ hA a b]
  ring

end BoxFaces

/-! ## Part 3: Printed transition-function matching and reduction to `T001_152.winding` -/

section WindingReduction

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- **Tangential face equations (`Ai:2024vfa#DEF-03`, `torus.tex` L194–195):**
On each opposite pair of 3-faces `x_l = a l` and `x_l = b l`, the tangential components match by
`A_j|_{x_l = a l} = U_l⁻¹ A_j|_{x_l = b l} U_l + i U_l⁻¹ ∂_j U_l` (`T001_152.gauge I`).
This predicate uses the totalized inverse and Fréchet derivative. -/
def FaceGlued (a b : Spacetime) (A : Fin 4 → Spacetime → R) (U : Fin 4 → Space → R) : Prop :=
  ∀ (l : Fin 4) (j : Fin 3) (y : Space),
    faceField A l (a l) j y = gauge I (U l) (faceField A l (b l)) j y

/-- The four face equations. The normal component `A_l` transforms homogeneously since
`U_l` depends only on the three face coordinates. -/
def FaceGluedAll (a b : Spacetime) (A : Fin 4 → Spacetime → R) (U : Fin 4 → Space → R) : Prop :=
  FaceGlued a b A U ∧
    ∀ (l : Fin 4) (y : Space),
      A l (ins4 l (a l) y) = inv (U l) y * A l (ins4 l (b l) y) * U l y

/-- Opposite faces related by differentiable, unit-valued transitions in the ambient algebra
(`Ai:2024vfa#DEF-03`, `torus.tex` L192–196). -/
structure GaugeFaceGluedAll (a b : Spacetime) (A : Fin 4 → Spacetime → R)
    (U : Fin 4 → Space → R) : Prop where
  differentiable : ∀ l, Differentiable ℝ (U l)
  isUnit : ∀ l y, IsUnit (U l y)
  matching : FaceGluedAll a b A U

/-- Left multiplication by the transition intertwines the two normal components. -/
theorem GaugeFaceGluedAll.normal_intertwines {a b : Spacetime} {A : Fin 4 → Spacetime → R}
    {U : Fin 4 → Space → R} (h : GaugeFaceGluedAll a b A U) (l : Fin 4) (y : Space) :
    U l y * A l (ins4 l (a l) y) = A l (ins4 l (b l) y) * U l y := by
  rw [h.matching.2 l y, ← mul_assoc, ← mul_assoc, mul_inv (h.isUnit l) y, one_mul]

/-- Spatial face matching (`U₁ = U₂ = U₃ = I`): tangential components match identically across
each pair of opposite spatial 3-faces `x_0, x_1, x_2`. -/
def SpatialPeriodicFaces (a b : Spacetime) (A : Fin 4 → Spacetime → R) : Prop :=
  ∀ (l : Fin 3) (j : Fin 3) (y : Space),
    faceField A l.castSucc (a l.castSucc) j y = faceField A l.castSucc (b l.castSucc) j y

lemma spatialPeriodicFaces_of_faceGlued_id {a b : Spacetime} {A : Fin 4 → Spacetime → R}
    {U : Fin 4 → Space → R} (hG : FaceGlued a b A U)
    (hUid : ∀ l : Fin 3, U l.castSucc = fun _ => 1) :
    SpatialPeriodicFaces a b A := by
  intro l j y
  have h := hG l.castSucc j y
  rw [hUid l] at h
  have hinv1 : T001_152.inv (fun _ : Space => (1 : R)) y = 1 := by
    simp [T001_152.inv]
  have hpd1 : pd j (fun _ : Space => (1 : R)) y = 0 := pd_const j 1 y
  simp only [T001_152.gauge, adjoint, leftLog, hinv1, hpd1, one_mul, mul_one, mul_zero, smul_zero,
    add_zero] at h
  exact h

/-- **Box integral reduced to difference of Chern-Simons functionals (`Part 3a`):**
For continuous cyclic `τ`, `C²` potentials `A`, `a ≤ b`, and `SpatialPeriodicFaces a b A`
(without assuming temporal gauge `A 3 = 0`), all six spatial face integrals cancel in pairs,
leaving `∫_{[a, b]} printedTopoDensity τ A = W[A(·, a 3)] - W[A(·, b 3)]`. -/
theorem box_topoCharge_eq_csFunctional_diff (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ))
    (a b : Spacetime) (hab : a ≤ b) (hsp : SpatialPeriodicFaces a b A) :
    ∫ x in Set.Icc a b, printedTopoDensity τ A x =
      csFunctional τ (faceField A 3 (a 3)) (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove) -
      csFunctional τ (faceField A 3 (b 3)) (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove) := by
  rw [box_topoCharge_eq_eight_faces τ hτ hA a b hab]
  have hvan (l : Fin 3) : faceFlux (printedK τ A) a b l.castSucc = 0 := by
    rw [faceFlux_printedK_eq_csFunctional_diff τ (fun μ => (hA μ).of_le one_le_two) a b l.castSucc]
    have heq : faceField A l.castSucc (a l.castSucc) = faceField A l.castSucc (b l.castSucc) := by
      funext j y
      exact hsp l j y
    rw [heq, sub_self, mul_zero]
  rw [Fin.sum_univ_four]
  have h0 := hvan 0
  have h1 := hvan 1
  have h2 := hvan 2
  change faceFlux (printedK τ A) a b 0 = 0 at h0
  change faceFlux (printedK τ A) a b 1 = 0 at h1
  change faceFlux (printedK τ A) a b 2 = 0 at h2
  rw [h0, h1, h2, zero_add, zero_add, zero_add]
  exact faceFlux_three_eq_csFunctional_diff τ (fun μ => (hA μ).of_le one_le_two) a b

/-- Helper: if `U : Space → R` is `C¹` and constant on `frontier (Set.Icc a3 b3)` for a nondegenerate
3-box (`∀ i, a3 i < b3 i`), then every **tangential** partial derivative `pd k U` (`k ≠ i`) vanishes
on the entire closed face `x_i = a3 i` (and `x_i = b3 i`), without assuming normal derivatives vanish. -/
lemma pd_tangential_eq_zero_of_const_frontier {U : Space → R} (hU : ContDiff ℝ 1 U)
    {a3 b3 : Space} (hlt : ∀ i, a3 i < b3 i) {c₀ : R}
    (hconst : ∀ y ∈ frontier (Set.Icc a3 b3), U y = c₀)
    (i : Fin 3) (t : ℝ) (ht : t = a3 i ∨ t = b3 i) (k : Fin 3) (hk : k ≠ i)
    (z : Fin 2 → ℝ) (hz : z ∈ Set.Icc (a3 ∘ i.succAbove) (b3 ∘ i.succAbove)) :
    pd k U (i.insertNth (α := fun _ => ℝ) t z) = 0 := by
  let ins3 : (Fin 2 → ℝ) → Space := fun w => i.insertNth (α := fun _ => ℝ) t w
  have hmem_front (w : Fin 2 → ℝ) (hw : w ∈ Set.Icc (a3 ∘ i.succAbove) (b3 ∘ i.succAbove)) :
      ins3 w ∈ frontier (Set.Icc a3 b3) := by
    have hmem_Icc : ins3 w ∈ Set.Icc a3 b3 := by
      constructor <;> intro r <;> refine Fin.succAboveCases i ?_ (fun m => ?_) r
      · simp only [ins3, Fin.insertNth_apply_same]
        rcases ht with rfl | rfl
        · exact le_rfl
        · exact (hlt i).le
      · simpa [ins3] using hw.1 m
      · simp only [ins3, Fin.insertNth_apply_same]
        rcases ht with rfl | rfl
        · exact (hlt i).le
        · exact le_rfl
      · simpa [ins3] using hw.2 m
    refine ⟨subset_closure hmem_Icc, ?_⟩
    intro hint
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
    obtain ⟨ε, hε, hball⟩ := hint
    rcases ht with rfl | rfl
    · let q : Space := Function.update (ins3 w) i (a3 i - ε / 2)
      have hq_ball : q ∈ Metric.ball (ins3 w) ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro r
        by_cases hr : r = i
        · subst hr
          simp only [q, Function.update_self, ins3, Fin.insertNth_apply_same, Real.dist_eq]
          rw [show a3 r - ε / 2 - a3 r = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
          linarith
        · simp [q, Function.update_of_ne hr, hε]
      have hq_in : q ∈ Set.Icc a3 b3 := hball hq_ball
      have hle := hq_in.1 i
      simp only [q, Function.update_self] at hle
      linarith
    · let q : Space := Function.update (ins3 w) i (b3 i + ε / 2)
      have hq_ball : q ∈ Metric.ball (ins3 w) ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro r
        by_cases hr : r = i
        · subst hr
          simp only [q, Function.update_self, ins3, Fin.insertNth_apply_same, Real.dist_eq]
          rw [show b3 r + ε / 2 - b3 r = ε / 2 by ring, abs_of_pos (half_pos hε)]
          linarith
        · simp [q, Function.update_of_ne hr, hε]
      have hq_in : q ∈ Set.Icc a3 b3 := hball hq_ball
      have hle := hq_in.2 i
      simp only [q, Function.update_self] at hle
      linarith
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
  -- First prove for interior points of the 2D face, then extend to the closed face by continuity.
  have hopen_zero : ∀ w : Fin 2 → ℝ,
      (∀ r : Fin 2, a3 (i.succAbove r) < w r ∧ w r < b3 (i.succAbove r)) →
      pd (i.succAbove m) U (ins3 w) = 0 := by
    intro w hw
    refine pd_eq_of_line (hU.differentiable one_ne_zero (ins3 w)) ?_
    have hconst_nhds : (fun s : ℝ => U (Function.update (ins3 w) (i.succAbove m) s)) =ᶠ[nhds (ins3 w (i.succAbove m))]
        fun _ => c₀ := by
      have hIoo : Set.Ioo (a3 (i.succAbove m)) (b3 (i.succAbove m)) ∈ nhds (ins3 w (i.succAbove m)) := by
        refine IsOpen.mem_nhds isOpen_Ioo ?_
        simpa [ins3] using hw m
      filter_upwards [hIoo] with s hs
      have hupd : Function.update (ins3 w) (i.succAbove m) s = ins3 (Function.update w m s) := by
        funext r
        refine Fin.succAboveCases i ?_ (fun p => ?_) r
        · simp [ins3]
        · by_cases hp : p = m
          · subst hp; simp [ins3]
          · simp [ins3, Function.update_of_ne hp,
              Function.update_of_ne (fun heq => hp (i.succAbove_right_injective heq))]
      rw [hupd]
      refine hconst _ (hmem_front (Function.update w m s) ?_)
      constructor <;> intro p
      · by_cases hp : p = m
        · subst hp; simp [hs.1.le]
        · simp [Function.update_of_ne hp, (hw p).1.le]
      · by_cases hp : p = m
        · subst hp; simp [hs.2.le]
        · simp [Function.update_of_ne hp, (hw p).2.le]
    exact (hasDerivAt_const (ins3 w (i.succAbove m)) c₀).congr_of_eventuallyEq hconst_nhds
  -- Continuity of `w ↦ pd (i.succAbove m) U (ins3 w)` on `Fin 2 → ℝ`
  have hcont : Continuous (fun w : Fin 2 → ℝ => pd (i.succAbove m) U (ins3 w)) := by
    have hins_cont : Continuous ins3 := by
      refine continuous_pi fun r => ?_
      refine Fin.succAboveCases i ?_ (fun p => ?_) r
      · simpa [ins3] using continuous_const
      · simpa [ins3] using continuous_apply p
    exact ((hU.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp hins_cont
  -- Approximate `z ∈ Set.Icc` by points in the open face `z_n = (1 - 1/(n+2)) z + (1/(n+2)) mid`
  let mid : Fin 2 → ℝ := fun r => (a3 (i.succAbove r) + b3 (i.succAbove r)) / 2
  let seq : ℕ → (Fin 2 → ℝ) := fun n r =>
    (1 - (1 / ((n : ℝ) + 1))) * z r + (1 / ((n : ℝ) + 1)) * mid r
  have hseq_in (n : ℕ) (r : Fin 2) :
      a3 (i.succAbove r) < seq n r ∧ seq n r < b3 (i.succAbove r) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      linarith
    have hmid1 : a3 (i.succAbove r) < mid r := by
      have := hlt (i.succAbove r); simp only [mid]; linarith
    have hmid2 : mid r < b3 (i.succAbove r) := by
      have := hlt (i.succAbove r); simp only [mid]; linarith
    have hz1 : a3 (i.succAbove r) ≤ z r := hz.1 r
    have hz2 : z r ≤ b3 (i.succAbove r) := hz.2 r
    constructor <;> simp only [seq] <;> nlinarith
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds z) := by
    rw [tendsto_pi_nhds]
    intro r
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Filter.Tendsto (fun n : ℕ => (1 - (1 : ℝ) / ((n : ℝ) + 1)) * z r +
        ((1 : ℝ) / ((n : ℝ) + 1)) * mid r) Filter.atTop (nhds ((1 - 0) * z r + 0 * mid r)) :=
      ((tendsto_const_nhds.sub h0).mul tendsto_const_nhds).add (h0.mul tendsto_const_nhds)
    simpa [seq] using hlim
  have hzero_seq : (fun n : ℕ => pd (i.succAbove m) U (ins3 (seq n))) = fun _ => (0 : R) := by
    funext n
    exact hopen_zero (seq n) (hseq_in n)
  have htend : Filter.Tendsto (fun n => pd (i.succAbove m) U (ins3 (seq n))) Filter.atTop
      (nhds (pd (i.succAbove m) U (ins3 z))) := (hcont.tendsto z).comp hseq_tendsto
  have hconst0 : Filter.Tendsto (fun _ : ℕ => (0 : R)) Filter.atTop (nhds (0 : R)) :=
    tendsto_const_nhds
  rw [hzero_seq] at htend
  exact tendsto_nhds_unique htend hconst0

/-- **Vanishing of the 3D boundary divergence for boundary-constant `U`:**
If `U` is `C²`, pointwise invertible, and constant on `frontier (Set.Icc a3 b3)` (with
componentwise `∀ i, a3 i < b3 i`), then `∫_{[a3, b3]} divergence (flux τ P (rightLog U)) = 0` for
any `C¹` `P` (no periodicity of `P` and no normal-derivative vanishing of `U` needed!). -/
theorem integral_divergence_flux_const_on_frontier (τ : R →L[ℂ] ℂ)
    {P : Fin 3 → Space → R} (hP : ∀ i, ContDiff ℝ 1 (P i))
    {U : Space → R} (hU : ContDiff ℝ 2 U) (hu : ∀ y, IsUnit (U y))
    {a3 b3 : Space} (hlt : ∀ i, a3 i < b3 i) {c₀ : R}
    (hconst : ∀ y ∈ frontier (Set.Icc a3 b3), U y = c₀) :
    ∫ y in Set.Icc a3 b3, divergence (flux τ P (rightLog U)) y = 0 := by
  let F := flux τ P (rightLog U)
  have hF : ContDiff ℝ 1 F := contDiff_flux τ hP (contDiff_rightLog hU hu)
  have hd : ∀ y, HasFDerivAt F (fderiv ℝ F y) y := fun y =>
    (hF.differentiable one_ne_zero y).hasFDerivAt
  have he : divergence F = fun y => ∑ i : Fin 3, fderiv ℝ F y (Pi.single i 1) i := by
    funext y
    refine Finset.sum_congr rfl fun i _ => ?_
    change fderiv ℝ (fun z => F z i) y (Pi.single i 1) = _
    rw [fderiv_apply (hF.differentiable one_ne_zero y)]
    rfl
  have hi := (continuous_divergence hF).integrableOn_Icc (a := a3) (b := b3) (μ := volume)
  have hab : a3 ≤ b3 := fun i => (hlt i).le
  rw [he] at hi ⊢
  rw [integral_divergence_of_hasFDerivAt_off_countable a3 b3 hab F (fderiv ℝ F) ∅
    Set.countable_empty hF.continuous.continuousOn (fun y _ => hd y) hi]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hface_zero (t : ℝ) (ht : t = a3 i ∨ t = b3 i) :
      ∫ z in Set.Icc (a3 ∘ i.succAbove) (b3 ∘ i.succAbove),
        F (i.insertNth (α := fun _ => ℝ) t z) i = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
    have hrl (k : Fin 3) (hk : k ≠ i) :
        rightLog U k (i.insertNth (α := fun _ => ℝ) t z) = 0 := by
      simp only [rightLog,
        pd_tangential_eq_zero_of_const_frontier (hU.of_le one_le_two) hlt hconst i t ht k hk z hz,
        zero_mul]
    fin_cases i
    · change τ (P 1 _ * rightLog U 2 _ - P 2 _ * rightLog U 1 _) = 0
      rw [hrl 2 (by decide), hrl 1 (by decide)]
      simp
    · change τ (P 2 _ * rightLog U 0 _ - P 0 _ * rightLog U 2 _) = 0
      rw [hrl 0 (by decide), hrl 2 (by decide)]
      simp
    · change τ (P 0 _ * rightLog U 1 _ - P 1 _ * rightLog U 0 _) = 0
      rw [hrl 1 (by decide), hrl 0 (by decide)]
      simp
  rw [hface_zero (b3 i) (Or.inr rfl), hface_zero (a3 i) (Or.inl rfl), sub_self]

/-- **Headline Part 3 theorem (`Ai:2024vfa#EQ-07`, `#DEF-03`, `#DEF-04`, `#DEF-05`, boundary-constant `U₄`):**
For continuous cyclic `τ`, `C²` potentials `A`, componentwise strict box `∀ μ, a μ < b μ`, spatial
face matching (`SpatialPeriodicFaces`), temporal gluing `A(·, a 3) = gauge I U₄ (A(·, b 3))` with
`C²` pointwise-invertible `U₄` constant on `frontier (Set.Icc a3 b3)`, the 4D box integral equals
`T001_152.winding τ U₄ a3 b3`. -/
theorem box_topoCharge_eq_winding_boundary_const (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ))
    (a b : Spacetime) (hlt : ∀ μ, a μ < b μ)
    (hsp : SpatialPeriodicFaces a b A)
    {U4 : Space → R} (hU4 : ContDiff ℝ 2 U4) (hu4 : ∀ y, IsUnit (U4 y))
    (hgl4 : ∀ j y, faceField A 3 (a 3) j y = gauge I U4 (faceField A 3 (b 3)) j y)
    {c₀ : R} (hconst : ∀ y ∈ frontier (Set.Icc (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove)),
      U4 y = c₀) :
    ∫ x in Set.Icc a b, printedTopoDensity τ A x =
      winding τ U4 (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove) := by
  have hab : a ≤ b := fun μ => (hlt μ).le
  rw [box_topoCharge_eq_csFunctional_diff τ hτ hA a b hab hsp]
  have hgl_eq : faceField A 3 (a 3) = gauge I U4 (faceField A 3 (b 3)) := by
    funext j y; exact hgl4 j y
  rw [hgl_eq, csFunctional_gauge_boundary τ hτ hU4 hu4
    (contDiff_faceField (fun μ => (hA μ).of_le one_le_two) 3 (b 3))]
  have hlt3 : ∀ i : Fin 3, (a ∘ (3 : Fin 4).succAbove) i < (b ∘ (3 : Fin 4).succAbove) i :=
    fun i => hlt ((3 : Fin 4).succAbove i)
  rw [integral_divergence_flux_const_on_frontier τ
    (contDiff_faceField (fun μ => (hA μ).of_le one_le_two) 3 (b 3)) hU4 hu4 hlt3 hconst]
  ring

/-- **Alternative Part 3 reduction (periodic `U₄`, no boundary-constancy required):**
For continuous cyclic `τ`, `C²` potentials `A`, `a ≤ b`, `SpatialPeriodicFaces a b A`, `C²`
pointwise-invertible `U₄` with temporal gluing `faceField A 3 (a 3) = gauge I U₄ (faceField A 3 (b 3))`,
and hyperplane periodicity of `U₄` and all three components of `faceField A 3 (b 3)` across
`x_i = a3 i, b3 i` (`∀ z : Fin 2 → ℝ`), the boundary divergence cancels in opposite pairs and
`∫_{[a, b]} printedTopoDensity τ A = winding τ U₄ a3 b3`. -/
theorem box_topoCharge_eq_winding_periodic (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ))
    (a b : Spacetime) (hab : a ≤ b)
    (hsp : SpatialPeriodicFaces a b A)
    {U4 : Space → R} (hU4 : ContDiff ℝ 2 U4) (hu4 : ∀ y, IsUnit (U4 y))
    (hgl4 : ∀ j y, faceField A 3 (a 3) j y = gauge I U4 (faceField A 3 (b 3)) j y)
    (hpA : ∀ (i j : Fin 3) (z : Fin 2 → ℝ),
      faceField A 3 (b 3) j (i.insertNth (α := fun _ => ℝ) (b ((3 : Fin 4).succAbove i)) z) =
      faceField A 3 (b 3) j (i.insertNth (α := fun _ => ℝ) (a ((3 : Fin 4).succAbove i)) z))
    (hpU : ∀ (i : Fin 3) (z : Fin 2 → ℝ),
      U4 (i.insertNth (α := fun _ => ℝ) (b ((3 : Fin 4).succAbove i)) z) =
      U4 (i.insertNth (α := fun _ => ℝ) (a ((3 : Fin 4).succAbove i)) z)) :
    ∫ x in Set.Icc a b, printedTopoDensity τ A x =
      winding τ U4 (a ∘ (3 : Fin 4).succAbove) (b ∘ (3 : Fin 4).succAbove) := by
  let a3 := a ∘ (3 : Fin 4).succAbove
  let b3 := b ∘ (3 : Fin 4).succAbove
  have hab3 : a3 ≤ b3 := fun i => hab ((3 : Fin 4).succAbove i)
  rw [box_topoCharge_eq_csFunctional_diff τ hτ hA a b hab hsp]
  have hgl_eq : faceField A 3 (a 3) = gauge I U4 (faceField A 3 (b 3)) := by
    funext j y; exact hgl4 j y
  rw [hgl_eq, csFunctional_gauge_boundary τ hτ hU4 hu4
    (contDiff_faceField (fun μ => (hA μ).of_le one_le_two) 3 (b 3))]
  have hdiv0 : ∫ y in Set.Icc a3 b3,
      divergence (flux τ (faceField A 3 (b 3)) (rightLog U4)) y = 0 := by
    refine integral_divergence_zero
      (contDiff_flux τ (contDiff_faceField (fun μ => (hA μ).of_le one_le_two) 3 (b 3))
        (contDiff_rightLog hU4 hu4)) a3 b3 hab3 fun i z => ?_
    have hpd_eq (k : Fin 3) (hk : k ≠ i) :
        pd k U4 (i.insertNth (α := fun _ => ℝ) (b3 i) z) =
        pd k U4 (i.insertNth (α := fun _ => ℝ) (a3 i) z) := by
      obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk
      have hline_eq : (fun s : ℝ => U4 (Function.update (i.insertNth (α := fun _ => ℝ) (b3 i) z) (i.succAbove m) s)) =
          (fun s : ℝ => U4 (Function.update (i.insertNth (α := fun _ => ℝ) (a3 i) z) (i.succAbove m) s)) := by
        funext s
        have hupd (t : ℝ) : Function.update (i.insertNth (α := fun _ => ℝ) t z) (i.succAbove m) s =
            i.insertNth (α := fun _ => ℝ) t (Function.update z m s) := by
          funext r
          refine Fin.succAboveCases i ?_ (fun p => ?_) r
          · simp
          · by_cases hp : p = m
            · subst hp; simp
            · simp [Function.update_of_ne hp,
                Function.update_of_ne (fun heq => hp (i.succAbove_right_injective heq))]
        rw [hupd (b3 i), hupd (a3 i)]
        exact hpU i (Function.update z m s)
      have hd_a : HasDerivAt
          (fun s : ℝ => U4 (Function.update (i.insertNth (α := fun _ => ℝ) (a3 i) z) (i.succAbove m) s))
          (pd (i.succAbove m) U4 (i.insertNth (α := fun _ => ℝ) (a3 i) z)) (z m) := by
        have hF := (hU4.differentiable two_ne_zero (i.insertNth (α := fun _ => ℝ) (a3 i) z)).hasFDerivAt
        have hu := hasDerivAt_update (i.insertNth (α := fun _ => ℝ) (a3 i) z) (i.succAbove m) (z m)
        have hup : Function.update (i.insertNth (α := fun _ => ℝ) (a3 i) z) (i.succAbove m) (z m) =
            i.insertNth (α := fun _ => ℝ) (a3 i) z := by
          have hc : (i.insertNth (α := fun _ => ℝ) (a3 i) z) (i.succAbove m) = z m := by simp
          rw [← hc, Function.update_eq_self]
        have hF' : HasFDerivAt U4 (fderiv ℝ U4 (i.insertNth (α := fun _ => ℝ) (a3 i) z))
            (Function.update (i.insertNth (α := fun _ => ℝ) (a3 i) z) (i.succAbove m) (z m)) := by
          rw [hup]; exact hF
        simpa [pd, Function.comp_def] using hF'.comp_hasDerivAt (z m) hu
      rw [← hline_eq] at hd_a
      refine pd_eq_of_line (hU4.differentiable two_ne_zero _) ?_
      have hcoord : (i.insertNth (α := fun _ => ℝ) (b3 i) z) (i.succAbove m) = z m := by simp
      rw [hcoord]
      exact hd_a
    have hrl_eq (k : Fin 3) (hk : k ≠ i) :
        rightLog U4 k (i.insertNth (α := fun _ => ℝ) (b3 i) z) =
        rightLog U4 k (i.insertNth (α := fun _ => ℝ) (a3 i) z) := by
      have hpU' : U4 (i.insertNth (α := fun _ => ℝ) (b3 i) z) =
          U4 (i.insertNth (α := fun _ => ℝ) (a3 i) z) := hpU i z
      simp only [rightLog, T001_152.inv, hpd_eq k hk, hpU']
    have hpA' (j : Fin 3) :
        faceField A 3 (b 3) j (i.insertNth (α := fun _ => ℝ) (b3 i) z) =
        faceField A 3 (b 3) j (i.insertNth (α := fun _ => ℝ) (a3 i) z) := hpA i j z
    fin_cases i
    · have hA1 := hpA' 1; have hA2 := hpA' 2
      have hR1 := hrl_eq 1 (by decide); have hR2 := hrl_eq 2 (by decide)
      dsimp only at hA1 hA2 hR1 hR2
      change τ (faceField A 3 (b 3) 1 (Fin.insertNth (α := fun _ => ℝ) 0 (b3 0) z) *
          rightLog U4 2 (Fin.insertNth (α := fun _ => ℝ) 0 (b3 0) z) -
        faceField A 3 (b 3) 2 (Fin.insertNth (α := fun _ => ℝ) 0 (b3 0) z) *
          rightLog U4 1 (Fin.insertNth (α := fun _ => ℝ) 0 (b3 0) z)) =
        τ (faceField A 3 (b 3) 1 (Fin.insertNth (α := fun _ => ℝ) 0 (a3 0) z) *
          rightLog U4 2 (Fin.insertNth (α := fun _ => ℝ) 0 (a3 0) z) -
        faceField A 3 (b 3) 2 (Fin.insertNth (α := fun _ => ℝ) 0 (a3 0) z) *
          rightLog U4 1 (Fin.insertNth (α := fun _ => ℝ) 0 (a3 0) z))
      exact congrArg τ (congrArg₂ Sub.sub (congrArg₂ Mul.mul hA1 hR2) (congrArg₂ Mul.mul hA2 hR1))
    · have hA2 := hpA' 2; have hA0 := hpA' 0
      have hR0 := hrl_eq 0 (by decide); have hR2 := hrl_eq 2 (by decide)
      dsimp only at hA2 hA0 hR0 hR2
      change τ (faceField A 3 (b 3) 2 (Fin.insertNth (α := fun _ => ℝ) 1 (b3 1) z) *
          rightLog U4 0 (Fin.insertNth (α := fun _ => ℝ) 1 (b3 1) z) -
        faceField A 3 (b 3) 0 (Fin.insertNth (α := fun _ => ℝ) 1 (b3 1) z) *
          rightLog U4 2 (Fin.insertNth (α := fun _ => ℝ) 1 (b3 1) z)) =
        τ (faceField A 3 (b 3) 2 (Fin.insertNth (α := fun _ => ℝ) 1 (a3 1) z) *
          rightLog U4 0 (Fin.insertNth (α := fun _ => ℝ) 1 (a3 1) z) -
        faceField A 3 (b 3) 0 (Fin.insertNth (α := fun _ => ℝ) 1 (a3 1) z) *
          rightLog U4 2 (Fin.insertNth (α := fun _ => ℝ) 1 (a3 1) z))
      exact congrArg τ (congrArg₂ Sub.sub (congrArg₂ Mul.mul hA2 hR0) (congrArg₂ Mul.mul hA0 hR2))
    · have hA0 := hpA' 0; have hA1 := hpA' 1
      have hR1 := hrl_eq 1 (by decide); have hR0 := hrl_eq 0 (by decide)
      dsimp only at hA0 hA1 hR1 hR0
      change τ (faceField A 3 (b 3) 0 (Fin.insertNth (α := fun _ => ℝ) 2 (b3 2) z) *
          rightLog U4 1 (Fin.insertNth (α := fun _ => ℝ) 2 (b3 2) z) -
        faceField A 3 (b 3) 1 (Fin.insertNth (α := fun _ => ℝ) 2 (b3 2) z) *
          rightLog U4 0 (Fin.insertNth (α := fun _ => ℝ) 2 (b3 2) z)) =
        τ (faceField A 3 (b 3) 0 (Fin.insertNth (α := fun _ => ℝ) 2 (a3 2) z) *
          rightLog U4 1 (Fin.insertNth (α := fun _ => ℝ) 2 (a3 2) z) -
        faceField A 3 (b 3) 1 (Fin.insertNth (α := fun _ => ℝ) 2 (a3 2) z) *
          rightLog U4 0 (Fin.insertNth (α := fun _ => ℝ) 2 (a3 2) z))
      exact congrArg τ (congrArg₂ Sub.sub (congrArg₂ Mul.mul hA0 hR1) (congrArg₂ Mul.mul hA1 hR0))
  rw [hdiv0]
  ring

/-- Explicit `C²` 4D `SU(2)` connection on `[0, 1]⁴` interpolating via `Real.smoothTransition`
from `0` at `x₄ = 1` to `i U_k⁻¹ dU_k` at `x₄ = 0`, where `U_k = T001_152.Uk k`. -/
def su2InterpPot (k : ℤ) : Fin 4 → Spacetime → Mat
  | 0 => fun x => ((1 - Real.smoothTransition (x 3) : ℝ) : ℂ) • (I • leftLog (Uk k) 0 (fun i => x i.castSucc))
  | 1 => fun x => ((1 - Real.smoothTransition (x 3) : ℝ) : ℂ) • (I • leftLog (Uk k) 1 (fun i => x i.castSucc))
  | 2 => fun x => ((1 - Real.smoothTransition (x 3) : ℝ) : ℂ) • (I • leftLog (Uk k) 2 (fun i => x i.castSucc))
  | 3 => fun _ => 0

lemma contDiff_su2InterpPot (k : ℤ) (μ : Fin 4) : ContDiff ℝ 2 (su2InterpPot k μ) := by
  have hUk2 : ContDiff ℝ 3 (Uk k) := (contDiff_Uk k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hu : ∀ v, IsUnit (Uk k v) := fun v => isUnit_of_su (Uk_su k v)
  have hleft2 (j : Fin 3) : ContDiff ℝ 2 (leftLog (Uk k) j) := by
    have hinv2 : ContDiff ℝ 2 (inv (Uk k)) := (contDiff_inv hUk2 hu).of_le (by norm_num)
    have hpd2 : ContDiff ℝ 2 (pd j (Uk k)) :=
      (hUk2.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    exact hinv2.mul hpd2
  have hproj : ContDiff ℝ 2 (fun x : Spacetime => (fun i : Fin 3 => x i.castSucc)) :=
    contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i.castSucc
  have hcoef : ContDiff ℝ 2 (fun x : Spacetime => ((1 - Real.smoothTransition (x 3) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 3)))
  fin_cases μ
  · exact hcoef.smul (((hleft2 0).comp hproj).const_smul I)
  · exact hcoef.smul (((hleft2 1).comp hproj).const_smul I)
  · exact hcoef.smul (((hleft2 2).comp hproj).const_smul I)
  · exact contDiff_const

/-- **Concrete `SU(2)` integer-charge realization (`Part 3`, using `T001_152.winding_Uk`):**
For every `k : ℤ`, the `C²` `2 × 2` connection `su2InterpPot k` (constructed to be spatially
periodic on `[0, 1]⁴` and glued across `x₄ = 0, 1` by `T001_152.Uk k`) satisfies
`∫_{[0,1]⁴} printedTopoDensity (traceCLM 2) (su2InterpPot k) = (k : ℂ)`. -/
theorem su2_box_topoCharge_eq_int (k : ℤ) :
    ∫ x in Set.Icc (0 : Spacetime) 1, printedTopoDensity (traceCLM 2) (su2InterpPot k) x = (k : ℂ) := by
  have hUk2 : ContDiff ℝ 2 (Uk k) := (contDiff_Uk k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hu : ∀ v, IsUnit (Uk k v) := fun v => isUnit_of_su (Uk_su k v)
  have hpU_per : Periodic3 (Uk k) := periodic_Uk k
  have hlog_per (j : Fin 3) : Periodic3 (leftLog (Uk k) j) := (periodic_logs hpU_per j).1
  have hsp : SpatialPeriodicFaces (0 : Spacetime) 1 (su2InterpPot k) := by
    intro l j y
    have hcoord3 : ins4 l.castSucc (0 : ℝ) y 3 = ins4 l.castSucc (1 : ℝ) y 3 := by
      have hne : (3 : Fin 4) ≠ l.castSucc := (Fin.castSucc_lt_last l).ne'
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
      simp only [ins4, ← hm, Fin.insertNth_apply_succAbove]
    have hsp_eq : (fun i : Fin 3 => ins4 l.castSucc (1 : ℝ) y i.castSucc) =
        (fun i : Fin 3 => ins4 l.castSucc (0 : ℝ) y i.castSucc) + Pi.single l 1 := by
      funext i
      by_cases hi : i = l
      · subst hi
        simp [ins4]
      · have hne : i.castSucc ≠ l.castSucc := fun h => hi (Fin.castSucc_injective 3 h)
        simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero, ins4]
        obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hne
        rw [← hm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    change su2InterpPot k (l.castSucc.succAbove j) (ins4 l.castSucc 0 y) =
      su2InterpPot k (l.castSucc.succAbove j) (ins4 l.castSucc 1 y)
    generalize l.castSucc.succAbove j = μ
    fin_cases μ <;> simp only [su2InterpPot]
    · rw [hcoord3, hsp_eq, hlog_per 0 l]
    · rw [hcoord3, hsp_eq, hlog_per 1 l]
    · rw [hcoord3, hsp_eq, hlog_per 2 l]
  have hgl4 : ∀ j y, faceField (su2InterpPot k) 3 0 j y =
      T001_152.gauge I (Uk k) (faceField (su2InterpPot k) 3 1) j y := by
    intro j y
    have hproj (t : ℝ) : (fun i : Fin 3 => ins4 3 t y i.castSucc) = y := by
      funext i
      have h3i : i.castSucc = (3 : Fin 4).succAbove i := by
        fin_cases i <;> rfl
      rw [h3i]
      simp [ins4]
    have hst0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    have hst1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have h0 : faceField (su2InterpPot k) 3 1 j y = 0 := by
      have hsu : (3 : Fin 4).succAbove j = j.castSucc := by fin_cases j <;> rfl
      simp only [faceField, hsu]
      fin_cases j <;> simp [su2InterpPot, hst1]
    have ha : faceField (su2InterpPot k) 3 0 j y = I • leftLog (Uk k) j y := by
      have hsu : (3 : Fin 4).succAbove j = j.castSucc := by fin_cases j <;> rfl
      simp only [faceField, hsu]
      fin_cases j <;> simp [su2InterpPot, hproj, hst0]
    simp only [T001_152.gauge, adjoint, h0, ha, mul_zero, zero_mul, zero_add]
  have hpA : ∀ (i j : Fin 3) (z : Fin 2 → ℝ),
      faceField (su2InterpPot k) 3 1 j (i.insertNth (α := fun _ => ℝ) 1 z) =
      faceField (su2InterpPot k) 3 1 j (i.insertNth (α := fun _ => ℝ) 0 z) := by
    intro i j z
    have hst1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have h0 (w : Space) : faceField (su2InterpPot k) 3 1 j w = 0 := by
      have hsu : (3 : Fin 4).succAbove j = j.castSucc := by fin_cases j <;> rfl
      simp only [faceField, hsu]
      fin_cases j <;> simp [su2InterpPot, hst1]
    rw [h0, h0]
  have hpU : ∀ (i : Fin 3) (z : Fin 2 → ℝ),
      Uk k (i.insertNth (α := fun _ => ℝ) 1 z) = Uk k (i.insertNth (α := fun _ => ℝ) 0 z) := by
    intro i z
    rw [insertNth_one, hpU_per i]
  have hmain := box_topoCharge_eq_winding_periodic (traceCLM 2) (traceCLM_comm 2)
    (contDiff_su2InterpPot k) (0 : Spacetime) 1 zero_le_one hsp hUk2 hu hgl4 hpA hpU
  have ha3 : ((0 : Spacetime) ∘ (3 : Fin 4).succAbove) = (0 : Space) := rfl
  have hb3 : ((1 : Spacetime) ∘ (3 : Fin 4).succAbove) = (1 : Space) := rfl
  rw [ha3, hb3] at hmain
  rw [hmain, winding_Uk k]

end WindingReduction

/-! ## Part 4: General transition functions, cocycle conditions, and extra 2D edge terms -/

section CocycleAndEdges

/-- Non-dependent insertion of a real coordinate at index `j : Fin 3`. -/
abbrev ins3 (j : Fin 3) (t : ℝ) (w : Fin 2 → ℝ) : Space :=
  j.insertNth (α := fun _ => ℝ) t w

/-- The unique `j : Fin 3` such that `l.succAbove j = s` for `l ≠ s`. -/
def transIdx (l s : Fin 4) (_h : l ≠ s) : Fin 3 :=
  if _hs : s < l then ⟨s.val, by omega⟩ else ⟨s.val - 1, by omega⟩

lemma succAbove_transIdx (l s : Fin 4) (h : l ≠ s) : l.succAbove (transIdx l s h) = s := by
  fin_cases l <;> fin_cases s <;> first | contradiction | rfl

/-- The two remaining coordinates in `Fin 4 \ {l, s}` in increasing order. -/
def remIdx (l s : Fin 4) (h : l ≠ s) (m : Fin 2) : Fin 4 :=
  l.succAbove ((transIdx l s h).succAbove m)

lemma remIdx_symm (l s : Fin 4) (h : l ≠ s) (m : Fin 2) :
    remIdx l s h m = remIdx s l h.symm m := by
  fin_cases l <;> fin_cases s <;> first | contradiction | (fin_cases m <;> rfl)

lemma eps4Int_remIdx (l s : Fin 4) (h : l ≠ s) :
    eps4Int l s (remIdx l s h 0) (remIdx l s h 1) =
      (-1 : ℤ) ^ (l : ℕ) * (-1 : ℤ) ^ ((transIdx l s h : Fin 3) : ℕ) := by
  decide +revert

lemma eps4_remIdx (l s : Fin 4) (h : l ≠ s) :
    eps4 l s (remIdx l s h 0) (remIdx l s h 1) =
      (-1 : ℂ) ^ (l : ℕ) * (-1 : ℂ) ^ ((transIdx l s h : Fin 3) : ℕ) := by
  simp only [eps4, eps4Int_remIdx l s h, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

lemma eps4_remIdx_swap (l s : Fin 4) (h : l ≠ s) :
    eps4 l s (remIdx l s h 1) (remIdx l s h 0) = -eps4 l s (remIdx l s h 0) (remIdx l s h 1) :=
  eps4_swap34 _ _ _ _

/-- Embedding of a codimension-2 edge coordinate `w : Fin 2 → ℝ` into `Spacetime` at `x_l = tl`
and `x_s = ts`. -/
def edgeEmbed (l s : Fin 4) (h : l ≠ s) (tl ts : ℝ) (w : Fin 2 → ℝ) : Spacetime :=
  ins4 l tl (ins3 (transIdx l s h) ts w)

lemma edgeEmbed_symm (l s : Fin 4) (h : l ≠ s) (tl ts : ℝ) (w : Fin 2 → ℝ) :
    edgeEmbed l s h tl ts w = edgeEmbed s l h.symm ts tl w := by
  fin_cases l <;> fin_cases s <;> first | contradiction |
    (funext m; fin_cases m <;> rfl)

/-- The 2D box `E_{l,s} = ∏_{γ ∉ {l,s}} [a_γ, b_γ]`. -/
def edgeSet (a b : Spacetime) (l s : Fin 4) (h : l ≠ s) : Set (Fin 2 → ℝ) :=
  Set.Icc ((a ∘ l.succAbove) ∘ (transIdx l s h).succAbove)
    ((b ∘ l.succAbove) ∘ (transIdx l s h).succAbove)

lemma edgeSet_symm (a b : Spacetime) (l s : Fin 4) (h : l ≠ s) :
    edgeSet a b l s h = edgeSet a b s l h.symm := by
  unfold edgeSet
  have ha : ((a ∘ l.succAbove) ∘ (transIdx l s h).succAbove) =
      ((a ∘ s.succAbove) ∘ (transIdx s l h.symm).succAbove) := by
    funext m; exact congrArg a (remIdx_symm l s h m)
  have hb : ((b ∘ l.succAbove) ∘ (transIdx l s h).succAbove) =
      ((b ∘ s.succAbove) ∘ (transIdx s l h.symm).succAbove) := by
    funext m; exact congrArg b (remIdx_symm l s h m)
  rw [ha, hb]

/-- Partial derivative on `Fin 2 → ℝ`. -/
def pd2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : Fin 2) (F : (Fin 2 → ℝ) → E) (w : Fin 2 → ℝ) : E :=
  fderiv ℝ F w (Pi.single m 1)

lemma pd2_eq_of_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : Fin 2} {F : (Fin 2 → ℝ) → E} {w : Fin 2 → ℝ} {d : E}
    (hF : DifferentiableAt ℝ F w)
    (h : HasDerivAt (fun s => F (Function.update w m s)) d (w m)) :
    pd2 m F w = d := by
  have hu := hasDerivAt_update w m (w m)
  have hF' : HasFDerivAt F (fderiv ℝ F w) (Function.update w m (w m)) := by
    rw [Function.update_eq_self]; exact hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (w m) hu).unique h

lemma pd2_ins3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Space → E} {j : Fin 3} {t : ℝ} {m : Fin 2} {w : Fin 2 → ℝ}
    (hG : DifferentiableAt ℝ G (ins3 j t w)) :
    pd2 m (fun u => G (ins3 j t u)) w = pd (j.succAbove m) G (ins3 j t w) := by
  have hupd : (fun s : ℝ => ins3 j t (Function.update w m s)) =
      fun s : ℝ => Function.update (ins3 j t w) (j.succAbove m) s := by
    funext s; funext r
    refine Fin.succAboveCases j ?_ (fun p => ?_) r
    · simp [ins3]
    · by_cases hp : p = m
      · subst hp; simp [ins3]
      · simp [ins3, Function.update_of_ne hp,
          Function.update_of_ne (fun heq => hp (j.succAbove_right_injective heq))]
  have hline : HasDerivAt (fun s : ℝ => ins3 j t (Function.update w m s))
      (Pi.single (j.succAbove m) 1) (w m) := by
    rw [hupd]
    simpa [ins3] using hasDerivAt_update (ins3 j t w) (j.succAbove m) (w m)
  have hG' : HasFDerivAt G (fderiv ℝ G (ins3 j t w)) (ins3 j t (Function.update w m (w m))) := by
    rw [Function.update_eq_self]; exact hG.hasFDerivAt
  have hcomp := hG'.comp_hasDerivAt (w m) hline
  have hdiff2 : DifferentiableAt ℝ (fun u => G (ins3 j t u)) w := by
    have hcd : DifferentiableAt ℝ (fun u => ins3 j t u) w := by
      refine differentiableAt_pi.mpr fun r => ?_
      refine Fin.succAboveCases j ?_ (fun p => ?_) r
      · simp [ins3]
      · simpa [ins3] using (differentiableAt_pi.mp differentiableAt_id) p
    exact hG.comp w hcd
  exact pd2_eq_of_line hdiff2 (by simpa [pd, Function.comp_def] using hcomp)

lemma contDiff_ins3 {n : ℕ∞ω} (j : Fin 3) (t : ℝ) :
    ContDiff ℝ n (fun u : Fin 2 → ℝ => ins3 j t u) := by
  refine contDiff_pi.mpr fun r => ?_
  refine Fin.succAboveCases j ?_ (fun p => ?_) r
  · simpa [ins3] using contDiff_const
  · simpa [ins3] using contDiff_apply ℝ (fun _ : Fin 2 => ℝ) p

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

lemma pd2_mul {m : Fin 2} {F G : (Fin 2 → ℝ) → R} {w : Fin 2 → ℝ}
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    pd2 m (fun u => F u * G u) w = pd2 m F w * G w + F w * pd2 m G w := by
  simp only [pd2]
  rw [fderiv_fun_mul' hF hG]
  exact add_comm _ _

lemma pd2_const_smul {m : Fin 2} {F : (Fin 2 → ℝ) → R} {w : Fin 2 → ℝ} (c : ℂ)
    (hF : DifferentiableAt ℝ F w) :
    pd2 m (fun u => c • F u) w = c • pd2 m F w := by
  simp only [pd2]
  rw [fderiv_fun_const_smul hF]
  rfl

/-- Restriction of transition map `U l` to the codimension-2 edge `x_s = t`. -/
def uFace (U : Fin 4 → Space → R) (l s : Fin 4) (h : l ≠ s) (t : ℝ) (w : Fin 2 → ℝ) : R :=
  U l (ins3 (transIdx l s h) t w)

/-- Pointwise inverse on `Fin 2 → ℝ`. -/
def inv2 (F : (Fin 2 → ℝ) → R) (w : Fin 2 → ℝ) : R := Ring.inverse (F w)

/-- 2D left logarithmic derivative `F⁻¹ ∂_m F`. -/
def leftLog2 (F : (Fin 2 → ℝ) → R) (m : Fin 2) (w : Fin 2 → ℝ) : R :=
  inv2 F w * pd2 m F w

/-- 2D right logarithmic derivative `(∂_m F) F⁻¹`. -/
def rightLog2 (F : (Fin 2 → ℝ) → R) (m : Fin 2) (w : Fin 2 → ℝ) : R :=
  pd2 m F w * inv2 F w

/-- Composite transition function `Ω_{l,s}(w) = U_l|_{x_s = b_s}(w) * U_s|_{x_l = a_l}(w)`
transporting fields from `(x_l = b_l, x_s = b_s)` to `(x_l = a_l, x_s = a_s)` first across
direction `l` and then across direction `s`. -/
def Omega (a b : Spacetime) (U : Fin 4 → Space → R) (l s : Fin 4) (h : l ≠ s)
    (w : Fin 2 → ℝ) : R :=
  uFace U l s h (b s) w * uFace U s l h.symm (a l) w

/-- **Central (projective / twisted) cocycle condition (`Part 4`):**
For every ordered pair `l ≠ s`, there is a constant invertible scalar `z l s ≠ 0` such that
`Ω_{l,s}(w) = z_{l,s} • Ω_{s,l}(w)` for all `w : Fin 2 → ℝ`. -/
def CocycleCentral (a b : Spacetime) (U : Fin 4 → Space → R) (z : Fin 4 → Fin 4 → ℂ) : Prop :=
  ∀ (l s : Fin 4) (h : l ≠ s),
    z l s ≠ 0 ∧ ∀ w : Fin 2 → ℝ, Omega a b U l s h w = z l s • Omega a b U s l h.symm w

/-- **Strict cocycle condition (`z = 1`):** `Ω_{l,s} = Ω_{s,l}` on every codimension-2 edge. -/
def CocycleStrict (a b : Spacetime) (U : Fin 4 → Space → R) : Prop :=
  CocycleCentral a b U (fun _ _ => 1)

/-- For `SU(N)` transition functions (`det (U l y) = 1`), `CocycleCentral` forces every twist
scalar `z l s` to be an `N`-th root of unity `(z l s) ^ N = 1`. -/
theorem cocycleCentral_su_root_of_unity (N : ℕ) {a b : Spacetime}
    {U : Fin 4 → Space → Matrix (Fin N) (Fin N) ℂ} {z : Fin 4 → Fin 4 → ℂ}
    (hdet : ∀ l y, (U l y).det = 1) (hcoc : CocycleCentral a b U z)
    (l s : Fin 4) (h : l ≠ s) :
    (z l s) ^ N = 1 := by
  have hEq := (hcoc l s h).2 0
  have hdet1 : (Omega a b U l s h 0).det = 1 := by
    simp only [Omega, uFace, Matrix.det_mul, hdet, mul_one]
  have hdet2 : (Omega a b U s l h.symm 0).det = 1 := by
    simp only [Omega, uFace, Matrix.det_mul, hdet, mul_one]
  have hd := congrArg Matrix.det hEq
  rw [hdet1, Matrix.det_smul, Fintype.card_fin, hdet2, mul_one] at hd
  exact hd.symm

/-- For `C²` pointwise-invertible `U`, right logarithmic derivative of `Omega a b U l s h`:
`rightLog2 (Omega l s) m = rightLog2 (uFace l s (b s)) m + uFace l s (b s) * rightLog2 (uFace s l (a l)) m * (uFace l s (b s))⁻¹`. -/
lemma rightLog2_Omega {a b : Spacetime} {U : Fin 4 → Space → R}
    (hU : ∀ l, ContDiff ℝ 2 (U l)) (hu : ∀ l y, IsUnit (U l y))
    (l s : Fin 4) (h : l ≠ s) (m : Fin 2) (w : Fin 2 → ℝ) :
    rightLog2 (Omega a b U l s h) m w =
      rightLog2 (uFace U l s h (b s)) m w +
        uFace U l s h (b s) w * rightLog2 (uFace U s l h.symm (a l)) m w *
          inv2 (uFace U l s h (b s)) w := by
  let F := uFace U l s h (b s)
  let G := uFace U s l h.symm (a l)
  have hF : DifferentiableAt ℝ F w :=
    ((hU l).comp (contDiff_ins3 (transIdx l s h) (b s))).differentiable two_ne_zero w
  have hG : DifferentiableAt ℝ G w :=
    ((hU s).comp (contDiff_ins3 (transIdx s l h.symm) (a l))).differentiable two_ne_zero w
  have huF : IsUnit (F w) := hu l _
  have huG : IsUnit (G w) := hu s _
  have hinvFG : inv2 (Omega a b U l s h) w = inv2 G w * inv2 F w := by
    obtain ⟨uF, huF'⟩ := huF
    obtain ⟨uG, huG'⟩ := huG
    simp only [inv2, Omega, F, G] at *
    rw [← huF', ← huG', ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
      _root_.mul_inv_rev]
    rfl
  have hGmul : G w * inv2 G w = 1 := Ring.mul_inverse_cancel _ huG
  have hpdOm : pd2 m (Omega a b U l s h) w = pd2 m F w * G w + F w * pd2 m G w := pd2_mul hF hG
  simp only [rightLog2, hpdOm, hinvFG, add_mul, mul_assoc]
  rw [← mul_assoc (G w) (inv2 G w), hGmul, one_mul]

/-- For `C²` pointwise-invertible `U` satisfying `CocycleCentral`, `Omega l s` and `Omega s l`
have identical right logarithmic derivatives `rightLog2 (Omega l s) m = rightLog2 (Omega s l) m`
(the constant scalar `z l s` cancels between `∂_m` and `⁻¹`). -/
lemma rightLog2_Omega_eq_of_cocycleCentral {a b : Spacetime} {U : Fin 4 → Space → R}
    {z : Fin 4 → Fin 4 → ℂ} (hU : ∀ l, ContDiff ℝ 2 (U l)) (hu : ∀ l y, IsUnit (U l y))
    (hcoc : CocycleCentral a b U z) (l s : Fin 4) (h : l ≠ s) (m : Fin 2) (w : Fin 2 → ℝ) :
    rightLog2 (Omega a b U l s h) m w = rightLog2 (Omega a b U s l h.symm) m w := by
  have hz : z l s ≠ 0 := (hcoc l s h).1
  have hEq : Omega a b U l s h = fun u => z l s • Omega a b U s l h.symm u :=
    funext (hcoc l s h).2
  have hdiff : DifferentiableAt ℝ (Omega a b U s l h.symm) w :=
    (((hU s).comp (contDiff_ins3 (transIdx s l h.symm) (b l))).mul
      ((hU l).comp (contDiff_ins3 (transIdx l s h) (a s)))).differentiable two_ne_zero w
  have hu2 : IsUnit (Omega a b U s l h.symm w) := (hu s _).mul (hu l _)
  have hinv_smul : inv2 (fun u => z l s • Omega a b U s l h.symm u) w =
      (z l s)⁻¹ • inv2 (Omega a b U s l h.symm) w := by
    have hmul : (z l s • Omega a b U s l h.symm w) * ((z l s)⁻¹ • inv2 (Omega a b U s l h.symm) w) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul]
      exact Ring.mul_inverse_cancel _ hu2
    have hmul' : ((z l s)⁻¹ • inv2 (Omega a b U s l h.symm) w) * (z l s • Omega a b U s l h.symm w) = 1 := by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hz, one_smul]
      exact Ring.inverse_mul_cancel _ hu2
    let u : Rˣ := ⟨z l s • Omega a b U s l h.symm w, (z l s)⁻¹ • inv2 (Omega a b U s l h.symm) w, hmul, hmul'⟩
    change Ring.inverse (u : R) = (↑u⁻¹ : R)
    exact Ring.inverse_unit u
  simp only [rightLog2, hEq, pd2_const_smul _ hdiff, hinv_smul, smul_mul_smul_comm,
    mul_inv_cancel₀ hz, one_smul]

/-- **Corner compatibility comparison (`Part 4a`):**
For `C²` pointwise-invertible `U` satisfying `FaceGlued a b A U` and any tangential component
`α = remIdx l s h m` (`l ≠ s`), comparing the two gluing paths
`(b_l, b_s) → (a_l, b_s) → (a_l, a_s)` and `(b_l, b_s) → (b_l, a_s) → (a_l, a_s)` proves that
`A_α(a_l, a_s)` equals both the `Omega l s` gauge transform and the `Omega s l` gauge transform
of `A_α(b_l, b_s)`. -/
theorem gluing_corner_comparison {a b : Spacetime} {A : Fin 4 → Spacetime → R}
    {U : Fin 4 → Space → R} (hU : ∀ l, ContDiff ℝ 2 (U l)) (hu : ∀ l y, IsUnit (U l y))
    (hG : FaceGlued a b A U) (l s : Fin 4) (h : l ≠ s) (m : Fin 2) (w : Fin 2 → ℝ) :
    let α := remIdx l s h m
    let p_bb := edgeEmbed l s h (b l) (b s) w
    let p_aa := edgeEmbed l s h (a l) (a s) w
    let Om1 := Omega a b U l s h
    let Om2 := Omega a b U s l h.symm
    A α p_aa = inv2 Om1 w * A α p_bb * Om1 w + I • leftLog2 Om1 m w ∧
    A α p_aa = inv2 Om2 w * A α p_bb * Om2 w + I • leftLog2 Om2 m w := by
  intro α p_bb p_aa Om1 Om2
  have hpath (l₁ s₁ : Fin 4) (h₁ : l₁ ≠ s₁) :
      A (remIdx l₁ s₁ h₁ m) (edgeEmbed l₁ s₁ h₁ (a l₁) (a s₁) w) =
        inv2 (Omega a b U l₁ s₁ h₁) w * A (remIdx l₁ s₁ h₁ m) (edgeEmbed l₁ s₁ h₁ (b l₁) (b s₁) w) *
          Omega a b U l₁ s₁ h₁ w + I • leftLog2 (Omega a b U l₁ s₁ h₁) m w := by
    let j₁ := transIdx l₁ s₁ h₁
    let j₂ := transIdx s₁ l₁ h₁.symm
    let F := uFace U l₁ s₁ h₁ (b s₁)
    let G := uFace U s₁ l₁ h₁.symm (a l₁)
    have hF_diff : DifferentiableAt ℝ F w :=
      ((hU l₁).comp (contDiff_ins3 j₁ (b s₁))).differentiable two_ne_zero w
    have hG_diff : DifferentiableAt ℝ G w :=
      ((hU s₁).comp (contDiff_ins3 j₂ (a l₁))).differentiable two_ne_zero w
    -- Step 1: glue across s₁ at x_{l₁} = a l₁
    have hstep1 := hG s₁ (j₂.succAbove m) (ins3 j₂ (a l₁) w)
    have hrem : s₁.succAbove (j₂.succAbove m) = remIdx l₁ s₁ h₁ m := (remIdx_symm l₁ s₁ h₁ m).symm
    have hpt_aa : ins4 s₁ (a s₁) (ins3 j₂ (a l₁) w) = edgeEmbed l₁ s₁ h₁ (a l₁) (a s₁) w :=
      (edgeEmbed_symm l₁ s₁ h₁ (a l₁) (a s₁) w).symm
    have hpt_ab : ins4 s₁ (b s₁) (ins3 j₂ (a l₁) w) = edgeEmbed l₁ s₁ h₁ (a l₁) (b s₁) w :=
      (edgeEmbed_symm l₁ s₁ h₁ (a l₁) (b s₁) w).symm
    have hpdG : pd (j₂.succAbove m) (U s₁) (ins3 j₂ (a l₁) w) = pd2 m G w :=
      (pd2_ins3 ((hU s₁).differentiable two_ne_zero _)).symm
    -- Step 2: glue across l₁ at x_{s₁} = b s₁
    have hstep2 := hG l₁ (j₁.succAbove m) (ins3 j₁ (b s₁) w)
    have hpdF : pd (j₁.succAbove m) (U l₁) (ins3 j₁ (b s₁) w) = pd2 m F w :=
      (pd2_ins3 ((hU l₁).differentiable two_ne_zero _)).symm
    have h1 : A (remIdx l₁ s₁ h₁ m) (edgeEmbed l₁ s₁ h₁ (a l₁) (a s₁) w) =
        inv2 G w * A (remIdx l₁ s₁ h₁ m) (edgeEmbed l₁ s₁ h₁ (a l₁) (b s₁) w) * G w +
          I • (inv2 G w * pd2 m G w) := by
      simpa only [faceField, T001_152.gauge, adjoint, leftLog, hrem, hpt_aa, hpt_ab, hpdG,
        inv2, T001_152.inv, G, uFace] using hstep1
    have h2 : A (remIdx l₁ s₁ h₁ m) (edgeEmbed l₁ s₁ h₁ (a l₁) (b s₁) w) =
        inv2 F w * A (remIdx l₁ s₁ h₁ m) (edgeEmbed l₁ s₁ h₁ (b l₁) (b s₁) w) * F w +
          I • (inv2 F w * pd2 m F w) := by
      simpa only [faceField, T001_152.gauge, adjoint, leftLog, remIdx, edgeEmbed, hpdF,
        inv2, T001_152.inv, F, uFace] using hstep2
    have hinvFG : inv2 (Omega a b U l₁ s₁ h₁) w = inv2 G w * inv2 F w := by
      obtain ⟨uF, huF'⟩ := hu l₁ (ins3 j₁ (b s₁) w)
      obtain ⟨uG, huG'⟩ := hu s₁ (ins3 j₂ (a l₁) w)
      simp only [inv2, Omega, F, G, uFace] at *
      rw [← huF', ← huG', ← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
        _root_.mul_inv_rev]
      rfl
    have hFinv : inv2 F w * F w = 1 := Ring.inverse_mul_cancel _ (hu l₁ _)
    have hpdOm : pd2 m (Omega a b U l₁ s₁ h₁) w = pd2 m F w * G w + F w * pd2 m G w :=
      pd2_mul hF_diff hG_diff
    rw [h1, h2]
    simp only [leftLog2, hinvFG, hpdOm, mul_add, add_mul, smul_add,
      mul_smul_comm, smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (inv2 F w) (F w), hFinv, one_mul]
    simp only [Omega, F, G, add_assoc]
  refine ⟨hpath l s h, ?_⟩
  have hp2 := hpath s l h.symm
  rw [← remIdx_symm l s h m, ← edgeEmbed_symm l s h (a l) (a s) w,
    ← edgeEmbed_symm l s h (b l) (b s) w] at hp2
  exact hp2

/-- Pure-`U` 2D edge density appearing in the van Baal transition-function formula on `E_{l,s}`:
`∑_{m, p : Fin 2} ε_{l, s, α_m, α_p} τ(leftLog2_m(U_l|_{b_s}) * rightLog2_p(U_s|_{a_l}))`. -/
def edgeDensity (τ : R →L[ℂ] ℂ) (a b : Spacetime) (U : Fin 4 → Space → R)
    (l s : Fin 4) (h : l ≠ s) (w : Fin 2 → ℝ) : ℂ :=
  ∑ m : Fin 2, ∑ p : Fin 2,
    eps4 l s (remIdx l s h m) (remIdx l s h p) *
      τ (leftLog2 (uFace U l s h (b s)) m w * rightLog2 (uFace U s l h.symm (a l)) p w)

/-- Raw 2D face-edge flux density before cocycle cancellation on `E_{l,s}`:
`(-1)^l * (flux_j(b_s) - flux_j(a_s))` for `j = transIdx l s h`. -/
def rawEdgeTerm (τ : R →L[ℂ] ℂ) (a b : Spacetime) (A : Fin 4 → Spacetime → R)
    (U : Fin 4 → Space → R) (l s : Fin 4) (h : l ≠ s) (w : Fin 2 → ℝ) : ℂ :=
  (-1 : ℂ) ^ (l : ℕ) *
    (flux τ (faceField A l (b l)) (rightLog (U l)) (ins3 (transIdx l s h) (b s) w) (transIdx l s h) -
     flux τ (faceField A l (b l)) (rightLog (U l)) (ins3 (transIdx l s h) (a s) w) (transIdx l s h))

/-- For `C²` transitions `U`, rewrites `(-1)^l * flux_j(t)` on face `l` in terms of
`eps4 l s (remIdx 0) (remIdx 1)` and 2D logarithmic derivatives `rightLog2 (uFace U l s h t)`. -/
lemma sign_flux_eq_eps4_edge (τ : R →L[ℂ] ℂ) {A : Fin 4 → Spacetime → R}
    {U : Fin 4 → Space → R} (hU : ∀ l, ContDiff ℝ 2 (U l))
    (l s : Fin 4) (h : l ≠ s) (tl ts : ℝ) (w : Fin 2 → ℝ) :
    (-1 : ℂ) ^ (l : ℕ) *
      flux τ (faceField A l tl) (rightLog (U l)) (ins3 (transIdx l s h) ts w) (transIdx l s h) =
      eps4 l s (remIdx l s h 0) (remIdx l s h 1) *
        (τ (A (remIdx l s h 0) (edgeEmbed l s h tl ts w) * rightLog2 (uFace U l s h ts) 1 w) -
         τ (A (remIdx l s h 1) (edgeEmbed l s h tl ts w) * rightLog2 (uFace U l s h ts) 0 w)) := by
  let j := transIdx l s h
  have hrl (m : Fin 2) :
      rightLog (U l) (j.succAbove m) (ins3 j ts w) = rightLog2 (uFace U l s h ts) m w := by
    simp only [rightLog, rightLog2, T001_152.inv, inv2, uFace]
    rw [← pd2_ins3 ((hU l).differentiable two_ne_zero _)]
    rfl
  rw [eps4_remIdx l s h]
  have h3 (j' : Fin 3) : flux τ (faceField A l tl) (rightLog (U l)) (ins3 j' ts w) j' =
      (-1 : ℂ) ^ (j' : ℕ) *
        (τ (faceField A l tl (j'.succAbove 0) (ins3 j' ts w) * rightLog (U l) (j'.succAbove 1) (ins3 j' ts w)) -
         τ (faceField A l tl (j'.succAbove 1) (ins3 j' ts w) * rightLog (U l) (j'.succAbove 0) (ins3 j' ts w))) := by
    fin_cases j'
    · change τ (faceField A l tl 1 (ins3 0 ts w) * rightLog (U l) 2 (ins3 0 ts w) -
          faceField A l tl 2 (ins3 0 ts w) * rightLog (U l) 1 (ins3 0 ts w)) = _
      simp [map_sub]
    · change τ (faceField A l tl 2 (ins3 1 ts w) * rightLog (U l) 0 (ins3 1 ts w) -
          faceField A l tl 0 (ins3 1 ts w) * rightLog (U l) 2 (ins3 1 ts w)) = _
      simp [map_sub]
    · change τ (faceField A l tl 0 (ins3 2 ts w) * rightLog (U l) 1 (ins3 2 ts w) -
          faceField A l tl 1 (ins3 2 ts w) * rightLog (U l) 0 (ins3 2 ts w)) = _
      have hs0 : (2 : Fin 3).succAbove 0 = 0 := rfl
      have hs1 : (2 : Fin 3).succAbove 1 = 1 := rfl
      simp [map_sub, hs0, hs1]
  rw [h3 j, hrl 0, hrl 1]
  simp only [faceField, remIdx, edgeEmbed, j]
  ring

/-- **General transition-function raw decomposition (`Part 4b`, before cocycle cancellation):**
For cyclic `τ`, `C²` potentials `A`, `C²` pointwise-invertible face transitions `U₀, U₁, U₂, U₃`
satisfying `FaceGlued a b A U`, and `a ≤ b`:
`∫_{[a,b]} printedTopoDensity τ A = -∑_l (-1)^l winding τ (U l) - (I / (8π²)) ∑_{l ≠ s} ∫_{E_{l,s}} rawEdgeTerm`. -/
theorem box_topoCharge_general_transitions_raw (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ))
    {U : Fin 4 → Space → R} (hU : ∀ l, ContDiff ℝ 2 (U l)) (hu : ∀ l y, IsUnit (U l y))
    (a b : Spacetime) (hab : a ≤ b) (hG : FaceGlued a b A U) :
    ∫ x in Set.Icc a b, printedTopoDensity τ A x =
      -(∑ l : Fin 4, (-1 : ℂ) ^ (l : ℕ) * winding τ (U l) (a ∘ l.succAbove) (b ∘ l.succAbove)) -
      (I / (8 * (π : ℂ) ^ 2)) *
        ∑ l : Fin 4, ∑ s : Fin 4,
          if h : l ≠ s then ∫ w in edgeSet a b l s h, rawEdgeTerm τ a b A U l s h w else 0 := by
  rw [box_topoCharge_eq_eight_faces τ hτ hA a b hab]
  have hface (l : Fin 4) :
      faceFlux (printedK τ A) a b l =
        -((-1 : ℂ) ^ (l : ℕ) * winding τ (U l) (a ∘ l.succAbove) (b ∘ l.succAbove)) -
        (I / (8 * (π : ℂ) ^ 2)) *
          ∑ s : Fin 4,
            if h : l ≠ s then ∫ w in edgeSet a b l s h, rawEdgeTerm τ a b A U l s h w else 0 := by
    let al := a ∘ l.succAbove
    let bl := b ∘ l.succAbove
    have habl : al ≤ bl := fun j => hab (l.succAbove j)
    rw [faceFlux_printedK_eq_csFunctional_diff τ (fun μ => (hA μ).of_le one_le_two) a b l]
    have hgl : faceField A l (a l) = T001_152.gauge I (U l) (faceField A l (b l)) := by
      funext j y; exact hG l j y
    have hshift := csFunctional_gauge_boundary τ hτ (hU l) (hu l)
      (contDiff_faceField (fun μ => (hA μ).of_le one_le_two) l (b l)) al bl
    rw [← hgl] at hshift
    have hdiff : csFunctional τ (faceField A l (b l)) al bl - csFunctional τ (faceField A l (a l)) al bl =
        -(winding τ (U l) al bl +
          I * (∫ y in Set.Icc al bl, divergence (flux τ (faceField A l (b l)) (rightLog (U l))) y) /
            (8 * (π : ℂ) ^ 2)) := by
      linear_combination -hshift
    rw [hdiff]
    -- Apply 3D divergence theorem on face l
    let F := flux τ (faceField A l (b l)) (rightLog (U l))
    have hF : ContDiff ℝ 1 F := contDiff_flux τ
      (contDiff_faceField (fun μ => (hA μ).of_le one_le_two) l (b l)) (contDiff_rightLog (hU l) (hu l))
    have hd : ∀ y, HasFDerivAt F (fderiv ℝ F y) y := fun y =>
      (hF.differentiable one_ne_zero y).hasFDerivAt
    have he : divergence F = fun y => ∑ j : Fin 3, fderiv ℝ F y (Pi.single j 1) j := by
      funext y
      refine Finset.sum_congr rfl fun j _ => ?_
      change fderiv ℝ (fun z => F z j) y (Pi.single j 1) = _
      rw [fderiv_apply (hF.differentiable one_ne_zero y)]
      rfl
    have hi := (continuous_divergence hF).integrableOn_Icc (a := al) (b := bl) (μ := volume)
    have hdiv3 : ∫ y in Set.Icc al bl, divergence F y =
        ∑ j : Fin 3,
          ((∫ w in Set.Icc (al ∘ j.succAbove) (bl ∘ j.succAbove), F (ins3 j (bl j) w) j) -
           (∫ w in Set.Icc (al ∘ j.succAbove) (bl ∘ j.succAbove), F (ins3 j (al j) w) j)) := by
      rw [he] at hi ⊢
      exact integral_divergence_of_hasFDerivAt_off_countable al bl habl F (fderiv ℝ F) ∅
        Set.countable_empty hF.continuous.continuousOn (fun y _ => hd y) hi
    have hsum_j : (-1 : ℂ) ^ (l : ℕ) * ∫ y in Set.Icc al bl, divergence F y =
        ∑ s : Fin 4,
          if h : l ≠ s then ∫ w in edgeSet a b l s h, rawEdgeTerm τ a b A U l s h w else 0 := by
      rw [hdiv3, Finset.mul_sum, Fin.sum_univ_succAbove _ l]
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : l ≠ l.succAbove j := (Fin.succAbove_ne l j).symm
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      have htj : transIdx l (l.succAbove j) hne = j :=
        l.succAbove_right_injective (succAbove_transIdx l (l.succAbove j) hne)
      have hset : edgeSet a b l (l.succAbove j) hne = Set.Icc (al ∘ j.succAbove) (bl ∘ j.succAbove) := by
        simp only [edgeSet, htj, al, bl]
      have hint_b : IntegrableOn (fun w => F (ins3 j (bl j) w) j)
          (Set.Icc (al ∘ j.succAbove) (bl ∘ j.succAbove)) :=
        (((contDiff_pi.mp hF j).continuous).comp (contDiff_ins3 (n := 1) j (bl j)).continuous).integrableOn_Icc
      have hint_a : IntegrableOn (fun w => F (ins3 j (al j) w) j)
          (Set.Icc (al ∘ j.succAbove) (bl ∘ j.succAbove)) :=
        (((contDiff_pi.mp hF j).continuous).comp (contDiff_ins3 (n := 1) j (al j)).continuous).integrableOn_Icc
      rw [hset, ← integral_sub hint_b hint_a, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun w _ => ?_
      simp only [rawEdgeTerm, htj, F, al, bl, Function.comp_apply]
    have hmul_rhs : (-1 : ℂ) ^ (l : ℕ) *
        -(winding τ (U l) al bl +
          I * (∫ y in Set.Icc al bl, divergence F y) / (8 * (π : ℂ) ^ 2)) =
        -((-1 : ℂ) ^ (l : ℕ) * winding τ (U l) al bl) -
        (I / (8 * (π : ℂ) ^ 2)) * ((-1 : ℂ) ^ (l : ℕ) * ∫ y in Set.Icc al bl, divergence F y) := by
      ring
    rw [hmul_rhs, hsum_j]
  simp_rw [hface, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- Pointwise pairing identity on `E_{l,s}`: for continuous cyclic `τ` and `C²`
pointwise-invertible `U` satisfying `FaceGlued` and `CocycleCentral`, all `A`-dependence cancels
between `(l, s)` and `(s, l)`:
`-I * (rawEdgeTerm l s + rawEdgeTerm s l) = edgeDensity l s + edgeDensity s l`. -/
lemma rawEdgeTerm_pair_cancel (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {a b : Spacetime} {A : Fin 4 → Spacetime → R} {U : Fin 4 → Space → R}
    {z : Fin 4 → Fin 4 → ℂ}
    (hU : ∀ l, ContDiff ℝ 2 (U l)) (hu : ∀ l y, IsUnit (U l y))
    (hG : FaceGlued a b A U) (hcoc : CocycleCentral a b U z)
    (l s : Fin 4) (h : l ≠ s) (w : Fin 2 → ℝ) :
    -I * (rawEdgeTerm τ a b A U l s h w + rawEdgeTerm τ a b A U s l h.symm w) =
      edgeDensity τ a b U l s h w + edgeDensity τ a b U s l h.symm w := by
  let α0 := remIdx l s h 0
  let α1 := remIdx l s h 1
  let e := eps4 l s α0 α1
  have hE_ls : rawEdgeTerm τ a b A U l s h w =
      e * ((τ (A α0 (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U l s h (b s)) 1 w) -
            τ (A α1 (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U l s h (b s)) 0 w)) -
           (τ (A α0 (edgeEmbed l s h (b l) (a s) w) * rightLog2 (uFace U l s h (a s)) 1 w) -
            τ (A α1 (edgeEmbed l s h (b l) (a s) w) * rightLog2 (uFace U l s h (a s)) 0 w))) := by
    unfold rawEdgeTerm
    rw [mul_sub, sign_flux_eq_eps4_edge τ hU l s h (b l) (b s) w,
      sign_flux_eq_eps4_edge τ hU l s h (b l) (a s) w]
    ring
  have hE_sl : rawEdgeTerm τ a b A U s l h.symm w =
      -e * ((τ (A α0 (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U s l h.symm (b l)) 1 w) -
             τ (A α1 (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U s l h.symm (b l)) 0 w)) -
            (τ (A α0 (edgeEmbed l s h (a l) (b s) w) * rightLog2 (uFace U s l h.symm (a l)) 1 w) -
             τ (A α1 (edgeEmbed l s h (a l) (b s) w) * rightLog2 (uFace U s l h.symm (a l)) 0 w))) := by
    unfold rawEdgeTerm
    rw [mul_sub, sign_flux_eq_eps4_edge τ hU s l h.symm (b s) (b l) w,
      sign_flux_eq_eps4_edge τ hU s l h.symm (b s) (a l) w]
    rw [← remIdx_symm l s h 0, ← remIdx_symm l s h 1,
      ← edgeEmbed_symm l s h (b l) (b s) w, ← edgeEmbed_symm l s h (a l) (b s) w,
      eps4_swap12 l s α0 α1]
    change -e * _ - -e * _ = _
    ring
  -- Express A at (b l, a s) and (a l, b s) via FaceGlued
  have hA_ba (m : Fin 2) :
      A (remIdx l s h m) (edgeEmbed l s h (b l) (a s) w) =
        inv2 (uFace U s l h.symm (b l)) w * A (remIdx l s h m) (edgeEmbed l s h (b l) (b s) w) *
          uFace U s l h.symm (b l) w + I • leftLog2 (uFace U s l h.symm (b l)) m w := by
    have hg := hG s ((transIdx s l h.symm).succAbove m) (ins3 (transIdx s l h.symm) (b l) w)
    have hpd : pd ((transIdx s l h.symm).succAbove m) (U s) (ins3 (transIdx s l h.symm) (b l) w) =
        pd2 m (uFace U s l h.symm (b l)) w :=
      (pd2_ins3 ((hU s).differentiable two_ne_zero _)).symm
    have hrem : s.succAbove ((transIdx s l h.symm).succAbove m) = remIdx l s h m :=
      (remIdx_symm l s h m).symm
    have hpa : ins4 s (a s) (ins3 (transIdx s l h.symm) (b l) w) = edgeEmbed l s h (b l) (a s) w :=
      (edgeEmbed_symm l s h (b l) (a s) w).symm
    have hpb : ins4 s (b s) (ins3 (transIdx s l h.symm) (b l) w) = edgeEmbed l s h (b l) (b s) w :=
      (edgeEmbed_symm l s h (b l) (b s) w).symm
    simpa only [faceField, T001_152.gauge, adjoint, leftLog, leftLog2, hrem, hpa, hpb, hpd,
      inv2, T001_152.inv, uFace] using hg
  have hA_ab (m : Fin 2) :
      A (remIdx l s h m) (edgeEmbed l s h (a l) (b s) w) =
        inv2 (uFace U l s h (b s)) w * A (remIdx l s h m) (edgeEmbed l s h (b l) (b s) w) *
          uFace U l s h (b s) w + I • leftLog2 (uFace U l s h (b s)) m w := by
    have hg := hG l ((transIdx l s h).succAbove m) (ins3 (transIdx l s h) (b s) w)
    have hpd : pd ((transIdx l s h).succAbove m) (U l) (ins3 (transIdx l s h) (b s) w) =
        pd2 m (uFace U l s h (b s)) w :=
      (pd2_ins3 ((hU l).differentiable two_ne_zero _)).symm
    simpa only [faceField, T001_152.gauge, adjoint, leftLog, leftLog2, remIdx, edgeEmbed, hpd,
      inv2, T001_152.inv, uFace] using hg
  -- Cyclicity step for conjugation in the A-terms
  have hcyc (M V X Y : R) : τ (V * M * X * Y) = τ (M * (X * Y * V)) := by
    calc
      τ (V * M * X * Y) = τ (V * (M * (X * Y))) := by simp only [mul_assoc]
      _ = τ (M * (X * Y) * V) := hτ _ _
      _ = τ (M * (X * Y * V)) := by simp only [mul_assoc]
  -- For each pair (m, p), the 4 A-terms combine into rightLog2(Ω_{ls}) - rightLog2(Ω_{sl}) = 0!
  have hpair (m p : Fin 2) :
      τ (A (remIdx l s h m) (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U l s h (b s)) p w) -
      τ (A (remIdx l s h m) (edgeEmbed l s h (b l) (a s) w) * rightLog2 (uFace U l s h (a s)) p w) -
      τ (A (remIdx l s h m) (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U s l h.symm (b l)) p w) +
      τ (A (remIdx l s h m) (edgeEmbed l s h (a l) (b s) w) * rightLog2 (uFace U s l h.symm (a l)) p w) =
      I * τ (leftLog2 (uFace U l s h (b s)) m w * rightLog2 (uFace U s l h.symm (a l)) p w) -
      I * τ (leftLog2 (uFace U s l h.symm (b l)) m w * rightLog2 (uFace U l s h (a s)) p w) := by
    rw [hA_ba m, hA_ab m]
    simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, hcyc]
    have hOm1 := rightLog2_Omega (a := a) (b := b) hU hu l s h p w
    have hOm2 := rightLog2_Omega (a := a) (b := b) hU hu s l h.symm p w
    have hOmEq := rightLog2_Omega_eq_of_cocycleCentral hU hu hcoc l s h p w
    have hOm_zero :
        rightLog2 (uFace U l s h (b s)) p w +
          uFace U l s h (b s) w * rightLog2 (uFace U s l h.symm (a l)) p w * inv2 (uFace U l s h (b s)) w -
        (rightLog2 (uFace U s l h.symm (b l)) p w +
          uFace U s l h.symm (b l) w * rightLog2 (uFace U l s h (a s)) p w * inv2 (uFace U s l h.symm (b l)) w) = 0 := by
      rw [← hOm1, ← hOm2, hOmEq, sub_self]
    have hA_cancel :
        τ (A (remIdx l s h m) (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U l s h (b s)) p w) -
        τ (A (remIdx l s h m) (edgeEmbed l s h (b l) (b s) w) *
            (uFace U s l h.symm (b l) w * rightLog2 (uFace U l s h (a s)) p w * inv2 (uFace U s l h.symm (b l)) w)) -
        τ (A (remIdx l s h m) (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U s l h.symm (b l)) p w) +
        τ (A (remIdx l s h m) (edgeEmbed l s h (b l) (b s) w) *
            (uFace U l s h (b s) w * rightLog2 (uFace U s l h.symm (a l)) p w * inv2 (uFace U l s h (b s)) w)) = 0 := by
      have hlin := congrArg (fun X => τ (A (remIdx l s h m) (edgeEmbed l s h (b l) (b s) w) * X)) hOm_zero
      simp only [mul_zero, map_zero, mul_sub, mul_add, map_sub, map_add] at hlin
      linear_combination hlin
    linear_combination hA_cancel
  -- Expand edgeDensity l s and edgeDensity s l
  have hED_ls : edgeDensity τ a b U l s h w =
      e * (τ (leftLog2 (uFace U l s h (b s)) 0 w * rightLog2 (uFace U s l h.symm (a l)) 1 w) -
           τ (leftLog2 (uFace U l s h (b s)) 1 w * rightLog2 (uFace U s l h.symm (a l)) 0 w)) := by
    unfold edgeDensity
    simp only [Fin.sum_univ_two, eps4_eq_zero_of_eq34 rfl, zero_mul, add_zero, zero_add,
      eps4_remIdx_swap]
    change e * _ + -e * _ = _
    ring
  have hED_sl : edgeDensity τ a b U s l h.symm w =
      -e * (τ (leftLog2 (uFace U s l h.symm (b l)) 0 w * rightLog2 (uFace U l s h (a s)) 1 w) -
            τ (leftLog2 (uFace U s l h.symm (b l)) 1 w * rightLog2 (uFace U l s h (a s)) 0 w)) := by
    unfold edgeDensity
    simp only [Fin.sum_univ_two, eps4_eq_zero_of_eq34 rfl, zero_mul, add_zero, zero_add,
      ← remIdx_symm l s h 0, ← remIdx_symm l s h 1]
    rw [eps4_swap34 s l α0 α1, eps4_swap12 l s α0 α1]
    change -e * _ + -(-e) * _ = _
    ring
  have hp01 := hpair 0 1
  have hp10 := hpair 1 0
  rw [hE_ls, hE_sl, hED_ls, hED_sl]
  have hcomb : rawEdgeTerm τ a b A U l s h w + rawEdgeTerm τ a b A U s l h.symm w =
      e * (I * τ (leftLog2 (uFace U l s h (b s)) 0 w * rightLog2 (uFace U s l h.symm (a l)) 1 w) -
           I * τ (leftLog2 (uFace U s l h.symm (b l)) 0 w * rightLog2 (uFace U l s h (a s)) 1 w) -
          (I * τ (leftLog2 (uFace U l s h (b s)) 1 w * rightLog2 (uFace U s l h.symm (a l)) 0 w) -
           I * τ (leftLog2 (uFace U s l h.symm (b l)) 1 w * rightLog2 (uFace U l s h (a s)) 0 w))) := by
    rw [hE_ls, hE_sl]
    linear_combination e * hp01 - e * hp10
  have hI2 : (-I) * I = (1 : ℂ) := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  calc
    -I * (e * ((τ (A α0 (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U l s h (b s)) 1 w) -
            τ (A α1 (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U l s h (b s)) 0 w)) -
           (τ (A α0 (edgeEmbed l s h (b l) (a s) w) * rightLog2 (uFace U l s h (a s)) 1 w) -
            τ (A α1 (edgeEmbed l s h (b l) (a s) w) * rightLog2 (uFace U l s h (a s)) 0 w))) +
      -e * ((τ (A α0 (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U s l h.symm (b l)) 1 w) -
             τ (A α1 (edgeEmbed l s h (b l) (b s) w) * rightLog2 (uFace U s l h.symm (b l)) 0 w)) -
            (τ (A α0 (edgeEmbed l s h (a l) (b s) w) * rightLog2 (uFace U s l h.symm (a l)) 1 w) -
             τ (A α1 (edgeEmbed l s h (a l) (b s) w) * rightLog2 (uFace U s l h.symm (a l)) 0 w))))
      = -I * (rawEdgeTerm τ a b A U l s h w + rawEdgeTerm τ a b A U s l h.symm w) := by
        rw [hE_ls, hE_sl]
    _ = _ := by
        rw [hcomb]
        linear_combination
          e * (τ (leftLog2 (uFace U l s h (b s)) 0 w * rightLog2 (uFace U s l h.symm (a l)) 1 w) -
               τ (leftLog2 (uFace U s l h.symm (b l)) 0 w * rightLog2 (uFace U l s h (a s)) 1 w) -
               τ (leftLog2 (uFace U l s h (b s)) 1 w * rightLog2 (uFace U s l h.symm (a l)) 0 w) +
               τ (leftLog2 (uFace U s l h.symm (b l)) 1 w * rightLog2 (uFace U l s h (a s)) 0 w)) * hI2

/-- **Headline Part 4 theorem — Exact van Baal 3D + 2D transition-function formula (`Ai:2024vfa#EQ-07`, `#DEF-03`):**
For cyclic `τ`, `C²` potentials `A`, `C²` pointwise-invertible face transitions `U₀, U₁, U₂, U₃`
satisfying `FaceGlued a b A U` and `CocycleCentral a b U z` (either strict `z = 1` or central
twists), and `a ≤ b`, ALL `A`-dependence cancels identically and:
`∫_{[a,b]} printedTopoDensity τ A = -∑_l (-1)^l winding τ (U l) + (1 / (8π²)) ∑_{l ≠ s} ∫_{E_{l,s}} edgeDensity τ a b U l s h`. -/
theorem box_topoCharge_vanBaal (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {A : Fin 4 → Spacetime → R} (hA : ∀ μ, ContDiff ℝ 2 (A μ))
    {U : Fin 4 → Space → R} (hU : ∀ l, ContDiff ℝ 2 (U l)) (hu : ∀ l y, IsUnit (U l y))
    {z : Fin 4 → Fin 4 → ℂ} (a b : Spacetime) (hab : a ≤ b)
    (hG : FaceGlued a b A U) (hcoc : CocycleCentral a b U z) :
    ∫ x in Set.Icc a b, printedTopoDensity τ A x =
      -(∑ l : Fin 4, (-1 : ℂ) ^ (l : ℕ) * winding τ (U l) (a ∘ l.succAbove) (b ∘ l.succAbove)) +
      (1 / (8 * (π : ℂ) ^ 2)) *
        ∑ l : Fin 4, ∑ s : Fin 4,
          if h : l ≠ s then ∫ w in edgeSet a b l s h, edgeDensity τ a b U l s h w else 0 := by
  rw [box_topoCharge_general_transitions_raw τ hτ hA hU hu a b hab hG]
  have hsum_symm (f : Fin 4 → Fin 4 → ℂ) :
      (∑ l : Fin 4, ∑ s : Fin 4, f l s) =
      (1 / 2 : ℂ) * ∑ l : Fin 4, ∑ s : Fin 4, (f l s + f s l) := by
    have hsw : (∑ l : Fin 4, ∑ s : Fin 4, f s l) = ∑ l : Fin 4, ∑ s : Fin 4, f l s :=
      Finset.sum_comm
    simp_rw [Finset.sum_add_distrib, hsw]
    ring
  have hcont_raw (l s : Fin 4) (h : l ≠ s) :
      Continuous (rawEdgeTerm τ a b A U l s h) := by
    have hF : ContDiff ℝ 1 (flux τ (faceField A l (b l)) (rightLog (U l))) :=
      contDiff_flux τ (contDiff_faceField (fun μ => (hA μ).of_le one_le_two) l (b l))
        (contDiff_rightLog (hU l) (hu l))
    have hc1 := ((contDiff_pi.mp hF (transIdx l s h)).continuous).comp
      (contDiff_ins3 (n := 1) (transIdx l s h) (b s)).continuous
    have hc2 := ((contDiff_pi.mp hF (transIdx l s h)).continuous).comp
      (contDiff_ins3 (n := 1) (transIdx l s h) (a s)).continuous
    exact continuous_const.mul (hc1.sub hc2)
  have hcont_ed (l s : Fin 4) (h : l ≠ s) :
      Continuous (edgeDensity τ a b U l s h) := by
    have hll (m : Fin 2) : Continuous (leftLog2 (uFace U l s h (b s)) m) := by
      have hcd : ContDiff ℝ 2 (uFace U l s h (b s)) :=
        (hU l).comp (contDiff_ins3 (n := 2) (transIdx l s h) (b s))
      have hinv : Continuous (inv2 (uFace U l s h (b s))) := by
        have hinv3 := (contDiff_inv (hU l) (hu l)).continuous
        exact hinv3.comp (contDiff_ins3 (n := 1) (transIdx l s h) (b s)).continuous
      have hpd : Continuous (pd2 m (uFace U l s h (b s))) :=
        ((hcd.fderiv_right (m := 1) (by norm_num)).continuous).clm_apply continuous_const
      exact hinv.mul hpd
    have hrl (p : Fin 2) : Continuous (rightLog2 (uFace U s l h.symm (a l)) p) := by
      have hcd : ContDiff ℝ 2 (uFace U s l h.symm (a l)) :=
        (hU s).comp (contDiff_ins3 (n := 2) (transIdx s l h.symm) (a l))
      have hinv : Continuous (inv2 (uFace U s l h.symm (a l))) := by
        have hinv3 := (contDiff_inv (hU s) (hu s)).continuous
        exact hinv3.comp (contDiff_ins3 (n := 1) (transIdx s l h.symm) (a l)).continuous
      have hpd : Continuous (pd2 p (uFace U s l h.symm (a l))) :=
        ((hcd.fderiv_right (m := 1) (by norm_num)).continuous).clm_apply continuous_const
      exact hpd.mul hinv
    unfold edgeDensity
    exact continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun p _ =>
      continuous_const.mul (τ.continuous.comp ((hll m).mul (hrl p)))
  have hpair_eq :
      -I * (∑ l : Fin 4, ∑ s : Fin 4,
        if h : l ≠ s then ∫ w in edgeSet a b l s h, rawEdgeTerm τ a b A U l s h w else 0) =
      ∑ l : Fin 4, ∑ s : Fin 4,
        if h : l ≠ s then ∫ w in edgeSet a b l s h, edgeDensity τ a b U l s h w else 0 := by
    rw [hsum_symm (fun l s => if h : l ≠ s then ∫ w in edgeSet a b l s h, rawEdgeTerm τ a b A U l s h w else 0),
      hsum_symm (fun l s => if h : l ≠ s then ∫ w in edgeSet a b l s h, edgeDensity τ a b U l s h w else 0)]
    rw [mul_left_comm (-I) (1 / 2 : ℂ), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : l ≠ s
    · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm),
        dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h.symm),
        edgeSet_symm a b s l h.symm]
      have ir1 : IntegrableOn (rawEdgeTerm τ a b A U l s h) (edgeSet a b l s h) :=
        (hcont_raw l s h).integrableOn_Icc (μ := volume)
      have ir2 : IntegrableOn (rawEdgeTerm τ a b A U s l h.symm) (edgeSet a b l s h) :=
        (hcont_raw s l h.symm).integrableOn_Icc (μ := volume)
      have ie1 : IntegrableOn (edgeDensity τ a b U l s h) (edgeSet a b l s h) :=
        (hcont_ed l s h).integrableOn_Icc (μ := volume)
      have ie2 : IntegrableOn (edgeDensity τ a b U s l h.symm) (edgeSet a b l s h) :=
        (hcont_ed s l h.symm).integrableOn_Icc (μ := volume)
      rw [← integral_add ir1 ir2, ← integral_const_mul, ← integral_add ie1 ie2]
      refine setIntegral_congr_fun measurableSet_Icc fun w _ => ?_
      exact rawEdgeTerm_pair_cancel τ hτ hU hu hG hcoc l s h w
    · have h' : ¬ (s ≠ l) := fun hs => h hs.symm
      rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'),
        dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'),
        add_zero, mul_zero]
  have hrew : -(I / (8 * (π : ℂ) ^ 2)) *
      (∑ l : Fin 4, ∑ s : Fin 4,
        if h : l ≠ s then ∫ w in edgeSet a b l s h, rawEdgeTerm τ a b A U l s h w else 0) =
      (1 / (8 * (π : ℂ) ^ 2)) *
      (-I * ∑ l : Fin 4, ∑ s : Fin 4,
        if h : l ≠ s then ∫ w in edgeSet a b l s h, rawEdgeTerm τ a b A U l s h w else 0) := by
    ring
  rw [sub_eq_add_neg, ← neg_mul, hrew, hpair_eq]

end CocycleAndEdges

/-! ## Concrete non-vacuity witness for Part 4: abelian constant-curvature `U(1)` torus bundle -/

section AbelianWitness

/-- Constant-curvature `U(1)` connection `A = (0, 2π m x₀, 0, 2π n x₂)` on `[0, 1]⁴`. -/
def abelianPot (m n : ℤ) : Fin 4 → Spacetime → ℂ
  | 0 => fun _ => 0
  | 1 => fun x => (2 * (π : ℂ) * (m : ℂ)) * (x 0 : ℂ)
  | 2 => fun _ => 0
  | 3 => fun x => (2 * (π : ℂ) * (n : ℂ)) * (x 2 : ℂ)

/-- Transition functions on `[0, 1]⁴` for `abelianPot m n`:
`U₀(y) = exp(2π i m y₀)`, `U₂(y) = exp(2π i n y₂)`, `U₁ = U₃ = 1`. -/
def abelianTrans (m n : ℤ) : Fin 4 → Space → ℂ
  | 0 => fun y => Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (y 0 : ℂ))
  | 1 => fun _ => 1
  | 2 => fun y => Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (y 2 : ℂ))
  | 3 => fun _ => 1

lemma contDiff_abelianPot (m n : ℤ) (μ : Fin 4) : ContDiff ℝ 2 (abelianPot m n μ) := by
  fin_cases μ
  · exact contDiff_const
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0))
  · exact contDiff_const
  · exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2))

lemma contDiff_abelianTrans (m n : ℤ) (l : Fin 4) : ContDiff ℝ 2 (abelianTrans m n l) := by
  fin_cases l
  · exact Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0)))
  · exact contDiff_const
  · exact Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2)))
  · exact contDiff_const

lemma isUnit_abelianTrans (m n : ℤ) (l : Fin 4) (y : Space) : IsUnit (abelianTrans m n l y) := by
  fin_cases l
  · exact (Complex.exp_ne_zero _).isUnit
  · exact isUnit_one
  · exact (Complex.exp_ne_zero _).isUnit
  · exact isUnit_one

/-- **Non-vacuity & sign-check witness for `box_topoCharge_vanBaal` (`Part 4`):**
For `A = (0, 2π m x₀, 0, 2π n x₂)` and `U₀ = e^{2π i m x₁}`, `U₂ = e^{2π i n x₃}`, `U₁ = U₃ = 1`
on `[0, 1]⁴`:
- `FaceGlued 0 1 (abelianPot m n) (abelianTrans m n)` and `CocycleStrict 0 1 (abelianTrans m n)` hold;
- all four 3D windings vanish (`winding = 0`);
- `∫_{[0,1]⁴} printedTopoDensity (ContinuousLinearMap.id ℂ ℂ) (abelianPot m n) = (m : ℂ) * (n : ℂ)`
  (obtained via `box_topoCharge_vanBaal` purely from the 2D edge sum). -/
theorem abelian_constCurvature_vanBaal_witness (m n : ℤ) :
    let τ := ContinuousLinearMap.id ℂ ℂ
    FaceGlued (0 : Spacetime) 1 (abelianPot m n) (abelianTrans m n) ∧
    CocycleStrict (0 : Spacetime) 1 (abelianTrans m n) ∧
    (∀ l : Fin 4, winding τ (abelianTrans m n l) 0 1 = 0) ∧
    ∫ x in Set.Icc (0 : Spacetime) 1, printedTopoDensity τ (abelianPot m n) x = (m : ℂ) * (n : ℂ) := by
  intro τ
  have hpd_exp (c : ℂ) (k j : Fin 3) (y : Space) :
      pd j (fun z : Space => Complex.exp (c * (z k : ℂ))) y =
        if j = k then c * Complex.exp (c * (y k : ℂ)) else 0 := by
    have hcd : ContDiff ℝ 1 (fun z : Space => Complex.exp (c * (z k : ℂ))) :=
      Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) k)))
    refine pd_eq_of_line (hcd.differentiable one_ne_zero y) ?_
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, Function.update_self]
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c (y j) := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := y j)).const_mul c
      have h2 := Complex.hasDerivAt_exp (c * (y j : ℂ))
      have h3 := h2.comp (y j) h1
      simpa [mul_comm, Function.comp_def] using h3
    · simp only [hjk, ↓reduceIte, Function.update_of_ne (Ne.symm hjk)]
      exact hasDerivAt_const _ _
  have hgl : FaceGlued (0 : Spacetime) 1 (abelianPot m n) (abelianTrans m n) := by
    intro l j y
    have hI2 : I * (2 * (π : ℂ) * I) = -(2 * (π : ℂ)) := by
      have : I * I = -1 := Complex.I_mul_I; linear_combination 2 * (π : ℂ) * this
    have hll0 (j' : Fin 3) : leftLog (abelianTrans m n 0) j' y =
        if j' = 0 then 2 * (π : ℂ) * I * (m : ℂ) else 0 := by
      simp only [leftLog, abelianTrans, T001_152.inv, hpd_exp]
      split_ifs
      · rw [Ring.inverse_eq_inv', mul_left_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
      · simp
    have hll2 (j' : Fin 3) : leftLog (abelianTrans m n 2) j' y =
        if j' = 2 then 2 * (π : ℂ) * I * (n : ℂ) else 0 := by
      simp only [leftLog, abelianTrans, T001_152.inv, hpd_exp]
      split_ifs
      · rw [Ring.inverse_eq_inv', mul_left_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
      · simp
    have hadj0 (j' : Fin 3) : adjoint (abelianTrans m n 0) (faceField (abelianPot m n) 0 1) j' y =
        faceField (abelianPot m n) 0 1 j' y := by
      simp only [adjoint, T001_152.inv, abelianTrans, Ring.inverse_eq_inv']
      rw [mul_comm _ (Complex.exp _), ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    have hadj2 (j' : Fin 3) : adjoint (abelianTrans m n 2) (faceField (abelianPot m n) 2 1) j' y =
        faceField (abelianPot m n) 2 1 j' y := by
      simp only [adjoint, T001_152.inv, abelianTrans, Ring.inverse_eq_inv']
      rw [mul_comm _ (Complex.exp _), ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
    fin_cases l
    · -- l = 0
      change faceField (abelianPot m n) 0 0 j y =
        adjoint (abelianTrans m n 0) (faceField (abelianPot m n) 0 1) j y +
          I • leftLog (abelianTrans m n 0) j y
      rw [hadj0 j, hll0 j]
      fin_cases j
      · change abelianPot m n 1 (ins4 0 0 y) = abelianPot m n 1 (ins4 0 1 y) +
          I • (2 * (π : ℂ) * I * (m : ℂ))
        simp only [abelianPot, ins4, Fin.insertNth_apply_same, smul_eq_mul, Complex.ofReal_zero,
          Complex.ofReal_one, mul_zero, mul_one]
        linear_combination -(m : ℂ) * hI2
      · change abelianPot m n 2 (ins4 0 0 y) = abelianPot m n 2 (ins4 0 1 y) + I • 0
        simp [abelianPot]
      · change abelianPot m n 3 (ins4 0 0 y) = abelianPot m n 3 (ins4 0 1 y) + I • 0
        have h2 (t : ℝ) : ins4 0 t y 2 = y 1 := rfl
        simp [abelianPot, h2]
    · -- l = 1
      change faceField (abelianPot m n) 1 0 j y =
        adjoint (abelianTrans m n 1) (faceField (abelianPot m n) 1 1) j y +
          I • leftLog (abelianTrans m n 1) j y
      have hll : leftLog (abelianTrans m n 1) j y = 0 := by
        simp [leftLog, abelianTrans, pd_const]
      rw [hll]
      simp only [adjoint, T001_152.inv, abelianTrans, Ring.inverse_one,
        one_mul, mul_one, smul_zero, add_zero]
      fin_cases j
      · change abelianPot m n 0 (ins4 1 0 y) = abelianPot m n 0 (ins4 1 1 y); rfl
      · change abelianPot m n 2 (ins4 1 0 y) = abelianPot m n 2 (ins4 1 1 y); rfl
      · change abelianPot m n 3 (ins4 1 0 y) = abelianPot m n 3 (ins4 1 1 y)
        have h2 (t : ℝ) : ins4 1 t y 2 = y 1 := rfl
        simp [abelianPot, h2]
    · -- l = 2
      change faceField (abelianPot m n) 2 0 j y =
        adjoint (abelianTrans m n 2) (faceField (abelianPot m n) 2 1) j y +
          I • leftLog (abelianTrans m n 2) j y
      rw [hadj2 j, hll2 j]
      fin_cases j
      · change abelianPot m n 0 (ins4 2 0 y) = abelianPot m n 0 (ins4 2 1 y) + I • 0
        simp [abelianPot]
      · change abelianPot m n 1 (ins4 2 0 y) = abelianPot m n 1 (ins4 2 1 y) + I • 0
        have h0 (t : ℝ) : ins4 2 t y 0 = y 0 := rfl
        simp [abelianPot, h0]
      · change abelianPot m n 3 (ins4 2 0 y) = abelianPot m n 3 (ins4 2 1 y) +
          I • (2 * (π : ℂ) * I * (n : ℂ))
        simp only [abelianPot, ins4, Fin.insertNth_apply_same, smul_eq_mul, Complex.ofReal_zero,
          Complex.ofReal_one, mul_zero, mul_one]
        linear_combination -(n : ℂ) * hI2
    · -- l = 3
      change faceField (abelianPot m n) 3 0 j y =
        adjoint (abelianTrans m n 3) (faceField (abelianPot m n) 3 1) j y +
          I • leftLog (abelianTrans m n 3) j y
      have hll : leftLog (abelianTrans m n 3) j y = 0 := by
        simp [leftLog, abelianTrans, pd_const]
      rw [hll]
      simp only [adjoint, T001_152.inv, abelianTrans, Ring.inverse_one,
        one_mul, mul_one, smul_zero, add_zero]
      fin_cases j
      · change abelianPot m n 0 (ins4 3 0 y) = abelianPot m n 0 (ins4 3 1 y); rfl
      · change abelianPot m n 1 (ins4 3 0 y) = abelianPot m n 1 (ins4 3 1 y)
        have h0 (t : ℝ) : ins4 3 t y 0 = y 0 := rfl
        simp [abelianPot, h0]
      · change abelianPot m n 2 (ins4 3 0 y) = abelianPot m n 2 (ins4 3 1 y); rfl
  have hcoc : CocycleStrict (0 : Spacetime) 1 (abelianTrans m n) := by
    intro l s h
    refine ⟨one_ne_zero, fun w => ?_⟩
    rw [one_smul]
    have hexp_int (k : ℤ) : Complex.exp (2 * (π : ℂ) * I * (k : ℂ)) = 1 := by
      have h1 : 2 * (π : ℂ) * I * (k : ℂ) = (k : ℂ) * (2 * (π : ℂ) * I) := by ring
      rw [h1]
      exact Complex.exp_int_mul_two_pi_mul_I k
    fin_cases l <;> fin_cases s
    · exact absurd rfl h
    · -- (0, 1): exp(2πi m * 1) * 1 = 1 * exp(2πi m * 0)
      change Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * ((1 : ℝ) : ℂ)) * 1 =
        1 * Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * ((0 : ℝ) : ℂ))
      simp [hexp_int]
    · -- (0, 2): exp(2πi m w0) * exp(2πi n w1) = exp(2πi n w1) * exp(2πi m w0)
      change Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (w 0 : ℂ)) *
          Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (w 1 : ℂ)) =
        Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (w 1 : ℂ)) *
          Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (w 0 : ℂ))
      ring
    · -- (0, 3): exp(2πi m w0) * 1 = 1 * exp(2πi m w0)
      change Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (w 0 : ℂ)) * 1 =
        1 * Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (w 0 : ℂ))
      ring
    · -- (1, 0): 1 * exp(2πi m * 0) = exp(2πi m * 1) * 1
      change 1 * Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * ((0 : ℝ) : ℂ)) =
        Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * ((1 : ℝ) : ℂ)) * 1
      simp [hexp_int]
    · exact absurd rfl h
    · -- (1, 2): 1 * exp(2πi n w1) = exp(2πi n w1) * 1
      change 1 * Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (w 1 : ℂ)) =
        Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (w 1 : ℂ)) * 1
      ring
    · -- (1, 3): 1 * 1 = 1 * 1
      rfl
    · -- (2, 0): exp(2πi n w1) * exp(2πi m w0) = exp(2πi m w0) * exp(2πi n w1)
      change Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (w 1 : ℂ)) *
          Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (w 0 : ℂ)) =
        Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (w 0 : ℂ)) *
          Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (w 1 : ℂ))
      ring
    · -- (2, 1): exp(2πi n w1) * 1 = 1 * exp(2πi n w1)
      change Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (w 1 : ℂ)) * 1 =
        1 * Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (w 1 : ℂ))
      ring
    · exact absurd rfl h
    · -- (2, 3): exp(2πi n * 1) * 1 = 1 * exp(2πi n * 0)
      change Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((1 : ℝ) : ℂ)) * 1 =
        1 * Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((0 : ℝ) : ℂ))
      simp [hexp_int]
    · -- (3, 0): 1 * exp(2πi m w0) = exp(2πi m w0) * 1
      change 1 * Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (w 0 : ℂ)) =
        Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (w 0 : ℂ)) * 1
      ring
    · -- (3, 1): 1 * 1 = 1 * 1
      rfl
    · -- (3, 2): 1 * exp(2πi n * 0) = exp(2πi n * 1) * 1
      change 1 * Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((0 : ℝ) : ℂ)) =
        Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * ((1 : ℝ) : ℂ)) * 1
      simp [hexp_int]
    · exact absurd rfl h
  have hwind : ∀ l : Fin 4, winding τ (abelianTrans m n l) 0 1 = 0 := by
    intro l
    have hcube0 (y : Space) : cube τ (val (leftLog (abelianTrans m n l)) y) = 0 := by
      simp only [cube, pair, wedge, val, mul_comm, sub_self, zero_mul, map_zero, add_zero]
    simp [winding, hcube0]
  have hcharge : ∫ x in Set.Icc (0 : Spacetime) 1, printedTopoDensity τ (abelianPot m n) x =
      (m : ℂ) * (n : ℂ) := by
    have hvb := box_topoCharge_vanBaal τ (fun a b => mul_comm a b) (contDiff_abelianPot m n)
      (contDiff_abelianTrans m n) (isUnit_abelianTrans m n) (0 : Spacetime) 1 zero_le_one hgl hcoc
    have hsum_w : (∑ l : Fin 4, (-1 : ℂ) ^ (l : ℕ) *
        winding τ (abelianTrans m n l) ((0 : Spacetime) ∘ l.succAbove) ((1 : Spacetime) ∘ l.succAbove)) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have h0 : ((0 : Spacetime) ∘ l.succAbove) = (0 : Space) := rfl
      have h1 : ((1 : Spacetime) ∘ l.succAbove) = (1 : Space) := rfl
      rw [h0, h1, hwind l, mul_zero]
    rw [hvb, hsum_w, neg_zero, zero_add]
    have hpd2_exp (c : ℂ) (k j : Fin 2) (w : Fin 2 → ℝ) :
        pd2 j (fun u : Fin 2 → ℝ => Complex.exp (c * (u k : ℂ))) w =
          if j = k then c * Complex.exp (c * (w k : ℂ)) else 0 := by
      have hcd : ContDiff ℝ 1 (fun u : Fin 2 → ℝ => Complex.exp (c * (u k : ℂ))) :=
        Complex.contDiff_exp.comp
          (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
            (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) k)))
      refine pd2_eq_of_line (hcd.differentiable one_ne_zero w) ?_
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Function.update_self]
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c (w j) := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := w j)).const_mul c
        simpa [mul_comm] using h1.cexp
      · simp only [hjk, ↓reduceIte, Function.update_of_ne (Ne.symm hjk)]
        exact hasDerivAt_const _ _
    have hpd2_const (c : ℂ) (j : Fin 2) (w : Fin 2 → ℝ) : pd2 j (fun _ => c) w = 0 := by
      simp [pd2]
    have hvol : (volume.real (Set.Icc (0 : Fin 2 → ℝ) 1)) = 1 := by
      rw [Measure.real, ← Set.pi_univ_Icc]
      change (Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))
        (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1)).toReal = 1
      rw [Measure.pi_pi]
      simp [Real.volume_Icc]
    have hτid (z : ℂ) : τ z = z := rfl
    have hI2 : (2 * (π : ℂ) * I * (m : ℂ)) * (2 * (π : ℂ) * I * (n : ℂ)) =
        -(4 * (π : ℂ) ^ 2 * (m : ℂ) * (n : ℂ)) := by
      have : I * I = -1 := Complex.I_mul_I
      linear_combination 4 * (π : ℂ) ^ 2 * (m : ℂ) * (n : ℂ) * this
    have hed_zero_of_const (l s : Fin 4) (h : l ≠ s) (w : Fin 2 → ℝ)
        (hc : (∃ c, uFace (abelianTrans m n) l s h 1 = fun _ => c) ∨
              (∃ c, uFace (abelianTrans m n) s l h.symm 0 = fun _ => c)) :
        edgeDensity τ (0 : Spacetime) 1 (abelianTrans m n) l s h w = 0 := by
      unfold edgeDensity
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rcases hc with ⟨c, h1⟩ | ⟨c, h2⟩
      · have hll : leftLog2 (uFace (abelianTrans m n) l s h 1) a w = 0 := by
          simp [leftLog2, h1, hpd2_const]
        change eps4 l s (remIdx l s h a) (remIdx l s h b) *
          τ (leftLog2 (uFace (abelianTrans m n) l s h 1) a w *
            rightLog2 (uFace (abelianTrans m n) s l h.symm 0) b w) = 0
        rw [hll, zero_mul, map_zero, mul_zero]
      · have hrl : rightLog2 (uFace (abelianTrans m n) s l h.symm 0) b w = 0 := by
          simp [rightLog2, h2, hpd2_const]
        change eps4 l s (remIdx l s h a) (remIdx l s h b) *
          τ (leftLog2 (uFace (abelianTrans m n) l s h 1) a w *
            rightLog2 (uFace (abelianTrans m n) s l h.symm 0) b w) = 0
        rw [hrl, mul_zero, map_zero, mul_zero]
    have hed_02 (w : Fin 2 → ℝ) :
        edgeDensity τ (0 : Spacetime) 1 (abelianTrans m n) 0 2 (by decide) w =
          4 * (π : ℂ) ^ 2 * (m : ℂ) * (n : ℂ) := by
      have hu1 : uFace (abelianTrans m n) 0 2 (by decide) 1 =
          fun u : Fin 2 → ℝ => Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (u 0 : ℂ)) := rfl
      have hu2 : uFace (abelianTrans m n) 2 0 (by decide) 0 =
          fun u : Fin 2 → ℝ => Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (u 1 : ℂ)) := rfl
      have hll (a : Fin 2) : leftLog2 (uFace (abelianTrans m n) 0 2 (by decide) 1) a w =
          if a = 0 then 2 * (π : ℂ) * I * (m : ℂ) else 0 := by
        simp only [leftLog2, inv2, hu1, hpd2_exp]
        split_ifs
        · rw [Ring.inverse_eq_inv', mul_left_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
        · simp
      have hrl (b : Fin 2) : rightLog2 (uFace (abelianTrans m n) 2 0 (by decide) 0) b w =
          if b = 1 then 2 * (π : ℂ) * I * (n : ℂ) else 0 := by
        simp only [rightLog2, inv2, hu2, hpd2_exp]
        split_ifs
        · rw [Ring.inverse_eq_inv', mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
        · simp
      unfold edgeDensity
      simp only [Pi.one_apply, Pi.zero_apply, Fin.sum_univ_two, hll, hrl,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, hτid]
      have he02 : eps4 0 2 (remIdx 0 2 (by decide) 0) (remIdx 0 2 (by decide) 1) = -1 := by
        have : eps4Int 0 2 (remIdx 0 2 (by decide) 0) (remIdx 0 2 (by decide) 1) = -1 := by decide
        simp [eps4, this]
      rw [he02]
      linear_combination -hI2
    have hed_20 (w : Fin 2 → ℝ) :
        edgeDensity τ (0 : Spacetime) 1 (abelianTrans m n) 2 0 (by decide) w =
          4 * (π : ℂ) ^ 2 * (m : ℂ) * (n : ℂ) := by
      have hu1 : uFace (abelianTrans m n) 2 0 (by decide) 1 =
          fun u : Fin 2 → ℝ => Complex.exp (2 * (π : ℂ) * I * (n : ℂ) * (u 1 : ℂ)) := rfl
      have hu2 : uFace (abelianTrans m n) 0 2 (by decide) 0 =
          fun u : Fin 2 → ℝ => Complex.exp (2 * (π : ℂ) * I * (m : ℂ) * (u 0 : ℂ)) := rfl
      have hll (a : Fin 2) : leftLog2 (uFace (abelianTrans m n) 2 0 (by decide) 1) a w =
          if a = 1 then 2 * (π : ℂ) * I * (n : ℂ) else 0 := by
        simp only [leftLog2, inv2, hu1, hpd2_exp]
        split_ifs
        · rw [Ring.inverse_eq_inv', mul_left_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
        · simp
      have hrl (b : Fin 2) : rightLog2 (uFace (abelianTrans m n) 0 2 (by decide) 0) b w =
          if b = 0 then 2 * (π : ℂ) * I * (m : ℂ) else 0 := by
        simp only [rightLog2, inv2, hu2, hpd2_exp]
        split_ifs
        · rw [Ring.inverse_eq_inv', mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
        · simp
      unfold edgeDensity
      simp only [Pi.one_apply, Pi.zero_apply, Fin.sum_univ_two, hll, hrl,
        Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, hτid]
      have he20 : eps4 2 0 (remIdx 2 0 (by decide) 1) (remIdx 2 0 (by decide) 0) = -1 := by
        have : eps4Int 2 0 (remIdx 2 0 (by decide) 1) (remIdx 2 0 (by decide) 0) = -1 := by decide
        simp [eps4, this]
      rw [he20]
      linear_combination -hI2
    have hed_const (l s : Fin 4) (h : l ≠ s) :
        ∀ w : Fin 2 → ℝ, edgeDensity τ (0 : Spacetime) 1 (abelianTrans m n) l s h w =
          if (l = 0 ∧ s = 2) ∨ (l = 2 ∧ s = 0) then 4 * (π : ℂ) ^ 2 * (m : ℂ) * (n : ℂ) else 0 := by
      intro w
      fin_cases l <;> fin_cases s
      · exact absurd rfl h
      · exact hed_zero_of_const 0 1 (by decide) w (Or.inr ⟨1, rfl⟩)
      · exact hed_02 w
      · exact hed_zero_of_const 0 3 (by decide) w (Or.inr ⟨1, rfl⟩)
      · exact hed_zero_of_const 1 0 (by decide) w (Or.inl ⟨1, rfl⟩)
      · exact absurd rfl h
      · exact hed_zero_of_const 1 2 (by decide) w (Or.inl ⟨1, rfl⟩)
      · exact hed_zero_of_const 1 3 (by decide) w (Or.inl ⟨1, rfl⟩)
      · exact hed_20 w
      · exact hed_zero_of_const 2 1 (by decide) w (Or.inr ⟨1, rfl⟩)
      · exact absurd rfl h
      · exact hed_zero_of_const 2 3 (by decide) w (Or.inr ⟨1, rfl⟩)
      · exact hed_zero_of_const 3 0 (by decide) w (Or.inl ⟨1, rfl⟩)
      · exact hed_zero_of_const 3 1 (by decide) w (Or.inl ⟨1, rfl⟩)
      · exact hed_zero_of_const 3 2 (by decide) w (Or.inl ⟨1, rfl⟩)
      · exact absurd rfl h
    have hsum_ed : (∑ l : Fin 4, ∑ s : Fin 4,
        if h : l ≠ s then ∫ w in edgeSet (0 : Spacetime) 1 l s h,
          edgeDensity τ (0 : Spacetime) 1 (abelianTrans m n) l s h w else 0) =
        8 * (π : ℂ) ^ 2 * (m : ℂ) * (n : ℂ) := by
      have hterm (l s : Fin 4) :
          (if h : l ≠ s then ∫ w in edgeSet (0 : Spacetime) 1 l s h,
            edgeDensity τ (0 : Spacetime) 1 (abelianTrans m n) l s h w else 0) =
          if (l = 0 ∧ s = 2) ∨ (l = 2 ∧ s = 0) then 4 * (π : ℂ) ^ 2 * (m : ℂ) * (n : ℂ) else 0 := by
        by_cases h : l ≠ s
        · rw [dite_eq_left_of_eq_true (eq_true h)]
          have hset : edgeSet (0 : Spacetime) 1 l s h = Set.Icc (0 : Fin 2 → ℝ) 1 := rfl
          rw [hset, setIntegral_congr_fun measurableSet_Icc (fun w _ => hed_const l s h w),
            setIntegral_const, hvol, one_smul]
        · rw [dite_eq_right_of_eq_false (eq_false h)]
          have hls : l = s := not_ne_iff.mp h
          have hne : ¬ ((l = 0 ∧ s = 2) ∨ (l = 2 ∧ s = 0)) := by
            subst hls; rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1] at h2 <;> exact absurd h2 (by decide)
          simp only [hne, ↓reduceIte]
      simp_rw [hterm, Fin.sum_univ_four]
      norm_num
      ring
    rw [hsum_ed]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hpi]
  exact ⟨hgl, hcoc, hwind, hcharge⟩

end AbelianWitness

end

/-! ## Headline Provenance Records -/

def printedTopoDensity_eq_div4_printedK_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_171.printedTopoDensity_eq_div4_printedK"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 170
    lineEnd := 173
    latexLabel := some "topo:quant:torus"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def box_topoCharge_eq_winding_boundary_const_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_171.box_topoCharge_eq_winding_boundary_const"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 170
    lineEnd := 173
    latexLabel := some "topo:quant:torus"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-05"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def box_topoCharge_vanBaal_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_171.box_topoCharge_vanBaal"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 170
    lineEnd := 173
    latexLabel := some "topo:quant:torus"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def faceGlued_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#DEF-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_171.FaceGlued"
  kind := .definition
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 192
    lineEnd := 196
    latexLabel := some "transition:cube"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def gaugeFaceGluedAll_provenance : ProvenanceRecord :=
  { faceGlued_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_171.GaugeFaceGluedAll"
    signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩ }

def winding_def_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#DEF-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_171.box_topoCharge_eq_winding_boundary_const"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 240
    lineEnd := 243
    latexLabel := some "eq:nu"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-05"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def csFunctional_def_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#DEF-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_171.faceFlux_three_eq_csFunctional_diff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 246
    lineEnd := 249
    latexLabel := some "CS:functional"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_171
