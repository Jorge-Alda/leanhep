/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_172

/-!
# Non-vacuity, twist-parity, and boundary witnesses for T001-172

Independent blind adversarial review `R001-172` of `T001-172`,
Ai:2024vfa (`torus.tex` L170–173, EQ-07; L260, CLAIM-01).

Verifies non-vacuity and sharpness of the constant-flux `T⁴` classification on an
anisotropic box `L = ![1, 2, 3, 5]`:
1. Concrete traceless `SU(2)` twisted configuration with `boxCharge = 1/2`,
   `CentralCorners`, `SU(2)` face matrices, and explicit `-1` corner matrix on face `0`.
2. Concrete traceless `SU(2)` twisted configuration with odd integer `boxCharge = 1`
   and corner matrix `-1` on face `0` (proving `fractional_implies_corner_mismatch` is
   strictly one-way and that `CentralCorners` reaches an odd integer excluded by
   `strict_box_rank_two`).
3. Sharpness of `fixed_class_realize_two_odd`: for `d = 2`, if every component of
   `t : Fin 6 → ℤ` is even and `n : Fin 2 → Fin 6 → ℤ` is integral, every traceless
   `x = n + t/2` has `charge x ∈ 2ℤ`.
4. Concrete traceless `SU(3)` strict witness with `boxCharge = 1` (contrasting with
   `2ℤ` at `d = 2`) and twisted witness with `boxCharge = 1/3` and non-identity corner matrix.
5. Degenerate-box counterexamples (`L = ![0, 1, 1, 1]` breaking `normalizedFlux_of_flux`
   at `q 0 = 1` and `L = ![-1, -1, 1, 1]` breaking `boxCharge_eq_charge`), witnessing that
   `∀ i, 0 < L i` cannot be weakened to `∀ i, 0 ≤ L i` in `normalizedFlux_of_flux` or to
   `∀ i, L i ≠ 0` in `boxCharge_eq_charge`.

Signed by @Jorge-Alda | gemini-4-neon | high.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_172

noncomputable section

open Real MeasureTheory Set
open scoped BigOperators
open LeanHEP.Topics.StrongCP.Extensions.T001_172

/-- Anisotropic positive side lengths `L = ![1, 2, 3, 5]`. -/
def sampleL : Fin 4 → ℝ := ![1, 2, 3, 5]

theorem sampleL_pos : ∀ i, 0 < sampleL i := by
  intro i
  fin_cases i <;> norm_num [sampleL]

/-- Rank-2 traceless flux array realizing half-integer charge `1/2` with `t = ![1, 0, 0, 0, 0, 1]`. -/
def halfFlux : Fin 2 → Fin 6 → ℝ :=
  fun a => twoPlanes (if a = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    (if a = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))

def halfCurv : Fin 2 → Fin 6 → ℝ :=
  fun a => curvatureOfFlux (halfFlux a) sampleL

theorem halfCurv_witness (y : Fin 4 → ℝ) :
    TraceZero halfCurv ∧
    (∀ i, faceMatrix halfCurv sampleL y i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    CentralCorners (boxCorners halfCurv sampleL y) ∧
    boxCharge halfCurv sampleL = 1 / 2 ∧
    boxCorners halfCurv sampleL y 0 = -1 ∧
    ¬ StrictCorners (boxCorners halfCurv sampleL y) := by
  have htr : TraceZero halfFlux := by
    apply twoPlanes_trace <;> norm_num [Fin.sum_univ_two]
  have htrC : TraceZero halfCurv := curvatureOfFlux_trace halfFlux htr sampleL
  have hnf : (fun a => normalizedFlux (halfCurv a) sampleL) = halfFlux := by
    funext a
    exact normalizedFlux_of_flux (halfFlux a) sampleL sampleL_pos
  have hcent : CentralFlux halfFlux := by
    refine ⟨twoPlanes 1 1, fun a => twoPlanes (if a = 0 then 0 else -1) (if a = 0 then 0 else -1), ?_⟩
    intro a j
    fin_cases a <;> fin_cases j <;> norm_num [halfFlux, twoPlanes]
  have hcc : CentralCorners (boxCorners halfCurv sampleL y) := by
    rw [boxCorners_eq, hnf]
    exact (cornerMatrix_central_iff (by decide : 0 < 2) halfFlux).mpr hcent
  have hq : boxCharge halfCurv sampleL = 1 / 2 := by
    rw [boxCharge_eq_charge halfCurv sampleL sampleL_pos, hnf]
    unfold halfFlux
    rw [twoPlanes_charge]
    norm_num [Fin.sum_univ_two]
  have hc0 : boxCorners halfCurv sampleL y 0 = -1 := by
    rw [boxCorners_eq, hnf]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [cornerMatrix, fluxPhase, halfFlux, twoPlanes, Circle.coe_exp,
        Complex.exp_mul_I]
  have hns : ¬ StrictCorners (boxCorners halfCurv sampleL y) := by
    intro hs
    have h1 := hs 0
    rw [hc0] at h1
    have h00 := congrFun (congrFun h1 0) 0
    norm_num at h00
  refine ⟨htrC, fun i => transitionMatrix_mem_SU halfCurv htrC sampleL y i, hcc, hq, hc0, hns⟩

/-- Rank-2 traceless flux array with odd integer charge `1` and non-trivial `ℤ₂` twist
`t = ![1, 0, 0, 0, 0, 0]` (`pfInt t = 0`, divisible by `2`). -/
def oddIntFlux : Fin 2 → Fin 6 → ℝ :=
  fun a => twoPlanes (if a = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
    (if a = 0 then (1 : ℝ) else (-1 : ℝ))

def oddIntCurv : Fin 2 → Fin 6 → ℝ :=
  fun a => curvatureOfFlux (oddIntFlux a) sampleL

/-- Witness that `fractional_implies_corner_mismatch` is strictly one-way: `boxCharge = 1 ∈ ℤ`
still exhibits a non-identity corner matrix (`-1`), and reaches an odd integer excluded by
`strict_box_rank_two`. -/
theorem oddIntCurv_witness (y : Fin 4 → ℝ) :
    TraceZero oddIntCurv ∧
    CentralCorners (boxCorners oddIntCurv sampleL y) ∧
    boxCharge oddIntCurv sampleL = 1 ∧
    boxCorners oddIntCurv sampleL y 0 = -1 ∧
    ¬ StrictCorners (boxCorners oddIntCurv sampleL y) := by
  have htr : TraceZero oddIntFlux := by
    apply twoPlanes_trace <;> norm_num [Fin.sum_univ_two]
  have htrC : TraceZero oddIntCurv := curvatureOfFlux_trace oddIntFlux htr sampleL
  have hnf : (fun a => normalizedFlux (oddIntCurv a) sampleL) = oddIntFlux := by
    funext a
    exact normalizedFlux_of_flux (oddIntFlux a) sampleL sampleL_pos
  have hcent : CentralFlux oddIntFlux := by
    refine ⟨twoPlanes 1 0, fun a => twoPlanes (if a = 0 then 0 else -1) (if a = 0 then 1 else -1), ?_⟩
    intro a j
    fin_cases a <;> fin_cases j <;> norm_num [oddIntFlux, twoPlanes]
  have hcc : CentralCorners (boxCorners oddIntCurv sampleL y) := by
    rw [boxCorners_eq, hnf]
    exact (cornerMatrix_central_iff (by decide : 0 < 2) oddIntFlux).mpr hcent
  have hq : boxCharge oddIntCurv sampleL = 1 := by
    rw [boxCharge_eq_charge oddIntCurv sampleL sampleL_pos, hnf]
    unfold oddIntFlux
    rw [twoPlanes_charge]
    norm_num [Fin.sum_univ_two]
  have hc0 : boxCorners oddIntCurv sampleL y 0 = -1 := by
    rw [boxCorners_eq, hnf]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [cornerMatrix, fluxPhase, oddIntFlux, twoPlanes, Circle.coe_exp,
        Complex.exp_mul_I]
  have hns : ¬ StrictCorners (boxCorners oddIntCurv sampleL y) := by
    intro hs
    have h1 := hs 0
    rw [hc0] at h1
    have h00 := congrFun (congrFun h1 0) 0
    norm_num at h00
  exact ⟨htrC, hcc, hq, hc0, hns⟩

/-- Sharpness of `fixed_class_realize_two_odd`: at rank `d = 2`, for integral
`n : Fin 2 → Fin 6 → ℤ` and `t : Fin 6 → ℤ` with every component of `t` even,
every traceless configuration `x = n + t/2` has even integer charge. -/
theorem rank_two_even_twist_even_charge (x : Fin 2 → Fin 6 → ℝ) (hx : TraceZero x)
    (t : Fin 6 → ℤ) (heven : ∀ j, Even (t j)) (n : Fin 2 → Fin 6 → ℤ)
    (hn : ∀ a j, x a j = (n a j : ℝ) + (t j : ℝ) / 2) :
    ∃ m : ℤ, charge x = 2 * (m : ℝ) := by
  have hint : IntegralFlux x := by
    intro a j
    obtain ⟨r, hr⟩ := heven j
    refine ⟨n a j + r, ?_⟩
    rw [hn a j, hr]
    push_cast
    ring
  exact strict_two_charge_even x hx hint

/-- Concrete rank-3 strict witness with `boxCharge = 1` on `sampleL`, contrasting with `2ℤ` at `d = 2`. -/
theorem rank_three_strict_unit_witness (y : Fin 4 → ℝ) :
    ∃ f : Fin 3 → Fin 6 → ℝ, TraceZero f ∧ StrictCorners (boxCorners f sampleL y) ∧
      boxCharge f sampleL = 1 :=
  (strict_box_rank_ge_three (d := 3) (by decide) sampleL y sampleL_pos 1).mpr ⟨1, by norm_num⟩

/-- Concrete rank-3 twisted witness with `boxCharge = 1/3` and non-identity corner matrix on `sampleL`. -/
theorem rank_three_central_third_witness (y : Fin 4 → ℝ) :
    ∃ f : Fin 3 → Fin 6 → ℝ, TraceZero f ∧ CentralCorners (boxCorners f sampleL y) ∧
      boxCharge f sampleL = 1 / 3 ∧ ∃ j, boxCorners f sampleL y j ≠ 1 := by
  obtain ⟨f, htr, hcc, hq⟩ :=
    (central_box_range (d := 3) (by decide) sampleL y sampleL_pos (1 / 3)).mpr ⟨1, by norm_num⟩
  refine ⟨f, htr, hcc, hq, fractional_implies_corner_mismatch f sampleL y sampleL_pos ?_⟩
  rw [hq]
  rintro ⟨k, hk⟩
  have h1 : (3 : ℝ) * k = 1 := by linarith
  have h2 : (3 : ℤ) * k = 1 := by exact_mod_cast h1
  omega

/-- Degenerate zero side length `L 0 = 0`: `curvatureOfFlux` hits `a / 0 = 0` so
`normalizedFlux_of_flux` fails at `q 0 = 1`. -/
theorem zero_side_breaks_normalizedFlux_of_flux :
    let L : Fin 4 → ℝ := ![0, 1, 1, 1]
    normalizedFlux (curvatureOfFlux (twoPlanes 1 1) L) L 0 = 0 := by
  simp [normalizedFlux, curvatureOfFlux, faceLo, faceHi]

/-- Degenerate negative side lengths `L = ![-1, -1, 1, 1]`: `Set.Icc 0 L = ∅` forces
`boxCharge f L = 0`, whereas `charge (fun a => normalizedFlux (f a) L) = 2` for this rank-2
traceless curvature `f`, witnessing that non-negativity cannot be dropped or weakened to
`∀ i, L i ≠ 0` in `boxCharge_eq_charge`. -/
theorem negative_sides_break_boxCharge_eq_charge :
    let L : Fin 4 → ℝ := ![-1, -1, 1, 1]
    let f : Fin 2 → Fin 6 → ℝ :=
      fun a => twoPlanes (if a = 0 then (2 * π) else -(2 * π))
        (if a = 0 then (2 * π) else -(2 * π))
    boxCharge f L = 0 ∧
    charge (fun a => normalizedFlux (f a) L) = 2 := by
  dsimp only
  constructor
  · have hempty : Set.Icc (0 : Fin 4 → ℝ) ![-1, -1, 1, 1] = ∅ := by
      ext p
      simp only [Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and_or]
      by_cases h : (0 : ℝ) ≤ p 0
      · right
        intro hle
        have h0 := hle 0
        norm_num at h0
        linarith
      · left
        intro hle
        exact h (hle 0)
    simp [boxCharge, hempty]
  · have h0 : ∀ a : Fin 2, normalizedFlux
        (twoPlanes (if a = 0 then (2 * π) else -(2 * π))
          (if a = 0 then (2 * π) else -(2 * π))) ![-1, -1, 1, 1] =
        twoPlanes (if a = 0 then (1 : ℝ) else (-1 : ℝ))
          (if a = 0 then (1 : ℝ) else (-1 : ℝ)) := by
      intro a
      funext j
      fin_cases a <;> fin_cases j <;>
        simp [normalizedFlux, twoPlanes, faceLo, faceHi, Real.pi_ne_zero]
    simp_rw [h0]
    rw [twoPlanes_charge]
    norm_num [Fin.sum_univ_two]

end

end LeanHEP.Topics.StrongCP.Audits.R001_172
