/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_46
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Testing the root assumed in T001-46

T001-46 assumes a square root u of U that is differentiable at zero, and takes the
tangent dU as given. Both are checked here on the curve of T001-35,
U(s) = u₀ exp(i s P) u₀ with u₀ = diag(a, b). Its tangent is dU for all a, b and P.
If a + b ≠ 0 it has such a root near s = 0, and dX is the derivative of u M u.
Neither a ≠ 0 nor b ≠ 0 is needed.

At a = 1, b = -1 the derivative is not determined, even among unitary roots. The
branches given in T001-46 are not unitary for r ≠ 0, while the paper's U and u are.

Two docstrings of T001-46 describe more than the types record. `replace_free_entry`
and `sylv_selects_zero` confirm both descriptions.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_46

open Matrix Filter Topology LeanHEP.Topics.StrongCP.NucleonSpurion
open scoped Matrix.Norms.Operator

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

noncomputable section

/-- The parametrization U = u₀ exp(iP) u₀ along the ray s ↦ s P. -/
def pionCurve (a b : ℂ) (P : Mat₂) (s : ℝ) : Mat₂ :=
  u0 a b * NormedSpace.exp (s • Complex.I • P) * u0 a b

/-- The tangent supplied by hand in `hasDerivAt_dX` is the true one. -/
theorem pionCurve_hasDerivAt (a b : ℂ) (P : Mat₂) :
    HasDerivAt (pionCurve a b P) (dU a b P) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • P) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have h' := (h.const_mul (u0 a b)).mul_const (u0 a b)
  rwa [Matrix.mul_smul, Matrix.smul_mul] at h'

/-- `hasDerivAt_dX` without the hypotheses a ≠ 0 and b ≠ 0. -/
theorem hasDerivAt_dX_of_add_ne_zero {a b : ℂ} {u : ℝ → Mat₂}
    (hu : DifferentiableAt ℝ u 0) (h0 : u 0 = u0 a b) (P : Mat₂)
    (hU : HasDerivAt (fun s => u s ^ 2) (dU a b P) 0) (hab : a + b ≠ 0) (m₁ m₂ : ℂ) :
    HasDerivAt (fun s => u s * diagonal ![m₁, m₂] * u s) (dX a b m₁ m₂ P) 0 := by
  have hX := variation_entries.mp (square_variation hu.hasDerivAt h0 (fun _ => rfl) hU)
  have quot {c x y : ℂ} (hc : c ≠ 0) (h : c * x = y) : y / c = x := by
    rw [← h, mul_div_cancel_left₀ _ hc]
  have dbl {c : ℂ} (hc : c ≠ 0) : c + c ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero two_ne_zero hc
  convert mass_variation hu.hasDerivAt h0 (diagonal ![m₁, m₂]) using 1
  generalize deriv u 0 = X at hX
  ext i j
  have h := hX i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one] at h <;>
    simp [dX, sylv, u0, Matrix.add_apply, diagonal_mul, mul_diagonal]
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [quot (dbl ha) h]
  · rw [quot hab h]
  · rw [quot (by rwa [add_comm]) h]
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [quot (dbl hb) h]

/-- Changing only one free entry keeps the equation. `variation_free_entry` gives some
solution with the new entry and does not say that the other entries stay the same. -/
theorem replace_free_entry {a b : ℂ} {X D : Mat₂} (h : SolvesVariation a b X D) (i j : Fin 2)
    (hz : ![a, b] i + ![a, b] j = 0) (z : ℂ) :
    SolvesVariation a b (Matrix.of fun k l => if k = i ∧ l = j then z else X k l) D := by
  refine variation_entries.mpr fun k l => ?_
  have hkl := variation_entries.mp h k l
  by_cases e : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := e
    rw [hz, zero_mul] at hkl ⊢
    exact hkl
  · simpa [e] using hkl

/-- For compatible data Lean's x / 0 = 0 makes `sylv` the solution whose free entries
vanish. -/
theorem sylv_selects_zero {a b : ℂ} {D : Mat₂}
    (h : ∀ i j : Fin 2, ![a, b] i + ![a, b] j = 0 → D i j = 0) :
    SolvesVariation a b (sylv a b D) D ∧
      ∀ i j : Fin 2, ![a, b] i + ![a, b] j = 0 → sylv a b D i j = 0 := by
  refine ⟨variation_entry_cases.mpr fun i j => ?_, fun i j hz => ?_⟩
  · split
    · exact h i j ‹_›
    · rfl
  · change D i j / (![a, b] i + ![a, b] j) = 0
    rw [hz, div_zero]

/-- Cayley–Hamilton form of a square root: δ² = det V and τ² = tr V + 2δ. -/
lemma root_sq {V : Mat₂} {δ τ : ℂ} (hδ : δ ^ 2 = V.det) (hτ : τ ^ 2 = V.trace + 2 * δ)
    (h0 : τ ≠ 0) : (τ⁻¹ • (V + δ • (1 : Mat₂))) ^ 2 = V := by
  rw [det_fin_two] at hδ
  rw [trace_fin_two] at hτ
  have key : (V + δ • (1 : Mat₂)) ^ 2 = τ ^ 2 • V := by
    rw [hτ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hδ
    · ring
    · ring
    · linear_combination hδ
  rw [smul_pow, key, smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h0), one_smul]

/-- The branch of the square root near 1. -/
def rt (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)

lemma rt_sq {z : ℂ} (hz : z ≠ 0) : rt z ^ 2 = z := by
  rw [rt, ← Complex.exp_natCast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    Complex.exp_log hz]

lemma rt_one : rt 1 = 1 := by simp [rt]

lemma rt_ne_zero (z : ℂ) : rt z ≠ 0 := Complex.exp_ne_zero _

lemma rt_differentiableAt {f : ℝ → ℂ} (hf : DifferentiableAt ℝ f 0) (h1 : f 0 = 1) :
    DifferentiableAt ℝ (fun s => rt (f s)) 0 :=
  (((hf.hasDerivAt.clog_real (by rw [h1]; exact Complex.one_mem_slitPlane)).div_const 2).cexp
    ).differentiableAt

lemma entry_differentiableAt {f : ℝ → Mat₂} (hf : DifferentiableAt ℝ f 0) (i j : Fin 2) :
    DifferentiableAt ℝ (fun s => f s i j) 0 :=
  ((entryLinearMap ℝ ℂ i j).toContinuousLinearMap.differentiableAt (x := f 0)).comp 0 hf

/-- If a + b ≠ 0, the curve has a square root near s = 0 that starts at u₀ and is
differentiable there. One of a and b may vanish. -/
theorem exists_pion_root {a b : ℂ} (hab : a + b ≠ 0) (P : Mat₂) :
    ∃ u : ℝ → Mat₂, u 0 = u0 a b ∧ DifferentiableAt ℝ u 0 ∧
      ∀ᶠ s in 𝓝 0, u s ^ 2 = pionCurve a b P s := by
  set E : ℝ → Mat₂ := fun s => NormedSpace.exp (s • Complex.I • P) with hEdef
  have hE : DifferentiableAt ℝ E 0 :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • P) (0 : ℝ)).differentiableAt
  have hE0 : E 0 = 1 := by rw [hEdef]; simp only [zero_smul, NormedSpace.exp_zero]
  set V : ℝ → Mat₂ := pionCurve a b P with hVdef
  have hV : DifferentiableAt ℝ V 0 := (pionCurve_hasDerivAt a b P).differentiableAt
  have hV0 : V 0 = diagonal ![a ^ 2, b ^ 2] := by
    change u0 a b * E 0 * u0 a b = _
    rw [hE0, mul_one, u0, diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> simp [pow_two]
  have hdet : DifferentiableAt ℝ (fun s => (E s).det) 0 := by
    simp only [det_fin_two]
    exact ((entry_differentiableAt hE 0 0).mul (entry_differentiableAt hE 1 1)).sub
      ((entry_differentiableAt hE 0 1).mul (entry_differentiableAt hE 1 0))
  have hdet0 : (E 0).det = 1 := by rw [hE0, det_one]
  set δ : ℝ → ℂ := fun s => a * b * rt (E s).det with hδdef
  have hδ : DifferentiableAt ℝ δ 0 := (rt_differentiableAt hdet hdet0).const_mul (a * b)
  have hδ0 : δ 0 = a * b := by simp only [hδdef, hdet0, rt_one, mul_one]
  set q : ℝ → ℂ := fun s => ((V s).trace + 2 * δ s) / (a + b) ^ 2 with hqdef
  have hq : DifferentiableAt ℝ q 0 := by
    simp only [hqdef, trace_fin_two]
    exact (((entry_differentiableAt hV 0 0).add (entry_differentiableAt hV 1 1)).add
      (hδ.const_mul 2)).div_const _
  have hq0 : q 0 = 1 := by
    simp only [hqdef, hV0, hδ0, trace_fin_two, diagonal_apply_eq, cons_val_zero, cons_val_one]
    rw [div_eq_one_iff_eq (pow_ne_zero 2 hab)]
    ring
  set τ : ℝ → ℂ := fun s => (a + b) * rt (q s) with hτdef
  have hτ : DifferentiableAt ℝ τ 0 := (rt_differentiableAt hq hq0).const_mul (a + b)
  have hτ0 (s : ℝ) : τ s ≠ 0 := mul_ne_zero hab (rt_ne_zero _)
  refine ⟨fun s => (τ s)⁻¹ • (V s + δ s • (1 : Mat₂)), ?_, ?_, ?_⟩
  · have : τ 0 = a + b := by simp only [hτdef, hq0, rt_one, mul_one]
    simp only [this, hV0, hδ0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u0]
    · field_simp
    · field_simp
      ring
  · exact (hτ.inv (hτ0 0)).smul (hV.add (hδ.smul_const (1 : Mat₂)))
  · have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), (E s).det ≠ 0 :=
      hdet.continuousAt.eventually_ne (by rw [hdet0]; exact one_ne_zero)
    have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), q s ≠ 0 :=
      hq.continuousAt.eventually_ne (by rw [hq0]; exact one_ne_zero)
    filter_upwards [h1, h2] with s hs hs'
    refine root_sq ?_ ?_ (hτ0 s)
    · change (a * b * rt (E s).det) ^ 2 = (u0 a b * E s * u0 a b).det
      rw [mul_pow, rt_sq hs, det_mul, det_mul, u0, det_diagonal, Fin.prod_univ_two]
      simp only [cons_val_zero, cons_val_one]
      ring
    · change ((a + b) * rt (q s)) ^ 2 = _
      rw [mul_pow, rt_sq hs', hqdef, mul_div_cancel₀ _ (pow_ne_zero 2 hab)]

/-- For a + b ≠ 0, the first-order term dX of T001-35 is the derivative of u M u for a
square root u of the actual curve u₀ exp(i s P) u₀. -/
theorem pion_mass_term_hasDerivAt {a b : ℂ} (hab : a + b ≠ 0) (P : Mat₂) :
    ∃ u : ℝ → Mat₂, u 0 = u0 a b ∧ (∀ᶠ s in 𝓝 0, u s ^ 2 = pionCurve a b P s) ∧
      ∀ m₁ m₂ : ℂ, HasDerivAt (fun s => u s * diagonal ![m₁, m₂] * u s)
        (dX a b m₁ m₂ P) 0 := by
  obtain ⟨u, h0, hu, hsq⟩ := exists_pion_root hab P
  exact ⟨u, h0, hsq, hasDerivAt_dX_of_add_ne_zero hu h0 P
    ((pionCurve_hasDerivAt a b P).congr_of_eventuallyEq hsq) hab⟩

/-- At a = 1, b = -1 the constant curve U = 1 has unitary roots v through u₀. With
M = diag(1, 0), the derivative of v M v can be any real multiple r of the matrix with
rows (0, 1) and (1, 0). -/
theorem unitary_branches (r : ℝ) :
    ∃ v : ℝ → Mat₂, v 0 = u0 1 (-1) ∧ (∀ s, v s ∈ unitaryGroup (Fin 2) ℂ) ∧
      (∀ s, v s ^ 2 = 1) ∧
      HasDerivAt (fun s => v s * u0 1 0 * v s) !![0, (r : ℂ); (r : ℂ), 0] 0 := by
  let J : Mat₂ := !![0, 1; 1, 0]
  let v : ℝ → Mat₂ := fun s => Real.cos (r * s) • u0 1 (-1) + Real.sin (r * s) • J
  have hsq (s : ℝ) : v s * v s = 1 := by
    have h : (Real.cos (r * s) : ℂ) ^ 2 + (Real.sin (r * s) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (r * s)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v, J, u0, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos,
        -Complex.ofReal_sin] <;> first | linear_combination h | ring
  have hstar (s : ℝ) : star (v s) = v s := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v, J, u0, star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have h0 : v 0 = u0 1 (-1) := by simp [v]
  have hlin : HasDerivAt (fun s : ℝ => r * s) r 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
  have hv : HasDerivAt v (r • J) 0 := by
    refine (((HasDerivAt.cos hlin).smul_const (u0 1 (-1))).fun_add
      ((HasDerivAt.sin hlin).smul_const J)).congr_deriv ?_
    simp
  refine ⟨v, h0, fun s => mem_unitaryGroup_iff.mpr (by rw [hstar, hsq]),
    fun s => by rw [pow_two, hsq], ?_⟩
  have he : (r • J) * u0 1 0 * u0 1 (-1) + u0 1 (-1) * u0 1 0 * (r • J) =
      !![0, (r : ℂ); (r : ℂ), 0] := by
    ext i j
    simp only [u0, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [J]
  exact he ▸ mass_variation hv h0 (u0 1 0)

end

end LeanHEP.Topics.StrongCP.Audits.R001_46
