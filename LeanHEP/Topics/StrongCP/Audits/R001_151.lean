/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_151

/-!
# R001-151: witnesses for the review of T001-151

* `eigen_link`: the derivative of each gradient component along the common
  direction, at alignment, is `Aᵢ + n C`. This ties `equal_mode` to the Hessian.
* `curvature_witness`: for `A = (1,1,1)`, `C = 1/4`, the cosine minimum has
  positive curvature `1/7` at `t = 0`.
* `kink_witness`: for the same coefficients, the quadratic minimum has a kink
  with nonzero slopes at `t = π`.
* `negative_strength_junk`: for `n ≥ 1` and `C < 0` the infimum of the quadratic
  model is the junk value `0`, so the restriction `0 ≤ C` on that model cannot
  be dropped.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_151

open LeanHEP.Topics.StrongCP.Extensions.T001_151 Set

theorem eigen_link {n : ℕ} (p : Bool) (A : Fin n → ℝ) (C : ℝ) (i : Fin n) :
    HasDerivAt (fun u : ℝ => variation p A C 0 (fun _ => u) (axis i))
      (A i + n * C) 0 := by
  have e : (fun u : ℝ => variation p A C 0 (fun _ => u) (axis i)) =
      fun u => A i * Real.sin u - C * force p (-((n : ℝ) * u)) := by
    funext u
    simp [variation, axis]
  rw [e]
  have hz : HasDerivAt (fun u : ℝ => -((n : ℝ) * u)) (-(n : ℝ)) 0 := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul (n : ℝ)).fun_neg
    rwa [mul_one] at h1
  have hs : HasDerivAt (fun u : ℝ => A i * Real.sin u) (A i) 0 := by
    have h1 := (Real.hasDerivAt_sin 0).const_mul (A i)
    rwa [Real.cos_zero, mul_one] at h1
  have hf : HasDerivAt (fun u : ℝ => force p (-((n : ℝ) * u))) (-(n : ℝ)) 0 := by
    cases p
    · simpa only [force, Bool.false_eq_true, ite_false] using hz
    · simp only [force, ite_true]
      have h1 := hz.sin
      rwa [mul_zero, neg_zero, Real.cos_zero, one_mul] at h1
  have h := hs.fun_sub (hf.const_mul C)
  rwa [show A i - C * -(n : ℝ) = A i + n * C by ring] at h

theorem curvature_witness :
    HasDerivAt (deriv (energy true (fun _ : Fin 3 => 1) (1/4))) (1/7) 0 := by
  have h := (relaxed (C := 1/4) true (A := fun _ : Fin 3 => (1 : ℝ)) 0
    (fun _ => one_pos) (by norm_num)).2.2
  refine h.congr_deriv ?_
  norm_num [Fin.sum_univ_three]

theorem kink_witness :
    ∃ r : ℝ, r < 0 ∧
      HasDerivWithinAt (energy false (fun _ : Fin 3 => 1) (1/4)) (-r) (Iic Real.pi) Real.pi ∧
      HasDerivWithinAt (energy false (fun _ : Fin 3 => 1) (1/4)) r (Ici Real.pi) Real.pi :=
  corner (fun _ => one_pos) (by norm_num) false different_corners.2

theorem negative_strength_junk {n : ℕ} (i : Fin n) (A : Fin n → ℝ) {C t : ℝ}
    (hC : C < 0) : energy false A C t = 0 := by
  refine Real.iInf_of_not_bddBelow ?_
  rintro ⟨b, hb⟩
  set M : ℝ := ∑ j, |A j| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set s : ℝ := 1 + 2 * (M + |b|) / (-C) with hs
  have hs1 : 1 ≤ s := by
    have : 0 ≤ 2 * (M + |b|) / (-C) :=
      div_nonneg (by positivity) (by linarith)
    linarith
  set x : Fin n → ℝ := Pi.single i (t - s) with hx
  have hsum : ∑ j, x j = t - s := by simp [hx]
  have hbx : b ≤ V false A C t x := hb ⟨x, rfl⟩
  have hcos : -(∑ j, A j * Real.cos (x j)) ≤ M := by
    refine (neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hV : V false A C t x ≤ M + C * (s ^ 2 / 2) := by
    simp only [V, term, hsum, sub_sub_cancel, Bool.false_eq_true, ite_false]
    linarith
  have hsC : (-C) * s = -C + 2 * (M + |b|) := by
    have : (-C) ≠ 0 := by linarith
    rw [hs, mul_add, mul_one, mul_div_cancel₀ _ this]
  have hsq : (-C) * s ≤ (-C) * s ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have := neg_le_abs b
  linarith

end LeanHEP.Topics.StrongCP.Audits.R001_151
