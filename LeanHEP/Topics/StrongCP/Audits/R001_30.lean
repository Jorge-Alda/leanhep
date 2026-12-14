/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_30

/-!
# R001-30 — testing the phase law on a one-sided family

The weights below have support in the nonnegative sectors and are not even.
The two phases agree on sector 1 at angle π, but only the character respects
convolution. The family tests the abstract theorem, not the Bessel ansatz.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_30

open Finset PhaseConsistency

/-- Coefficients of the exponential series, extended by zero to negative indices. -/
noncomputable def weight (n : ℤ) (t : ℝ) : ℝ :=
  if 0 ≤ n then t ^ n.toNat / (n.toNat.factorial : ℝ) else 0

/-- At fixed total index, either the sum vanishes or it is a finite binomial sum.
This verifies convergence even at zero subvolumes. -/
theorem weight_law : SubvolumeConvolution weight := by
  rw [subvolumeConvolution_iff_hasSum]
  intro n u v _ _
  by_cases hn : n < 0
  · rw [show weight n (u + v) = 0 by simp [weight, hn.not_ge]]
    apply hasSum_zero.congr_fun
    intro k
    by_cases hk : 0 ≤ k
    · simp [weight, show ¬ k ≤ n by omega]
    · simp [weight, hk]
  lift n to ℕ using le_of_not_gt hn
  let s := (range (n + 1)).image (fun j : ℕ => (j : ℤ))
  have hs : ∀ k ∉ s, weight k u * weight ((n : ℤ) - k) v = 0 := by
    intro k hk
    by_cases h : 0 ≤ k
    · have hlt : (n : ℤ) < k := by
        by_contra! hle
        exact hk (mem_image.mpr ⟨k.toNat, mem_range.mpr (by omega), by omega⟩)
      simp [weight, hlt.not_ge]
    · simp [weight, h]
  convert hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) hs using 1
  unfold s
  rw [sum_image (by intro a _ b _ hab; exact Int.ofNat_injective hab)]
  simp only [weight, Int.natCast_nonneg, ite_true, Int.toNat_natCast, Int.toNat_sub]
  rw [add_pow, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := by simpa using mem_range.mp hk
  rw [ite_eq_left (show 0 ≤ (n : ℤ) - k by omega)]
  have he : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hf (m : ℕ) : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp
  rw [← he]
  ring

/-- At π the character is nonconstant on the support. A global minus sign
is impossible, while the sector-dependent twist is allowed. -/
theorem asymmetric_test :
    weight (-1) 1 = 0 ∧ weight 0 1 = 1 ∧ weight 1 1 = 1 ∧
    Complex.exp (Complex.I * (1 : ℤ) * (Real.pi : ℂ)) * (weight 1 1 : ℂ) = -1 ∧
    SubvolumeConvolution (fun n t =>
      Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) * (weight n t : ℂ)) ∧
    ¬ SubvolumeConvolution (fun n t =>
      Complex.exp (Complex.I * (Real.pi : ℂ)) * (weight n t : ℂ)) := by
  have hπ : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  have h1 : weight 1 1 = 1 := by norm_num [weight]
  refine ⟨by norm_num [weight], by norm_num [weight], h1, ?_,
    (subvolumeConvolution_exp_mul_iff weight Real.pi).mpr weight_law, ?_⟩
  · simp [h1, hπ]
  · rw [hπ, subvolumeConvolution_const_mul_iff weight_law]
    simp only [not_or]
    exact ⟨fun hz => one_ne_zero (h1.symm.trans (hz 1 1 zero_le_one)), by norm_num, by norm_num⟩

/-- A nonzero value confined to negative inputs cannot exclude a constant
phase. The nontriviality condition must be on the domain of the law. -/
theorem negative_only :
    ∃ g : ℤ → ℝ → ℝ, g 0 (-1) = 1 ∧ SubvolumeConvolution g ∧
      ∀ c : ℂ, SubvolumeConvolution (fun n t => c * (g n t : ℂ)) := by
  let g : ℤ → ℝ → ℝ := fun _ t => if t < 0 then 1 else 0
  have hz : ∀ n t, 0 ≤ t → g n t = 0 := by
    intro n t ht
    simp [g, ht.not_gt]
  have hg : SubvolumeConvolution g := by
    rw [subvolumeConvolution_iff_hasSum]
    intro n u v hu hv
    simp [hz _ _ hu, hz _ _ (add_nonneg hu hv)]
  exact ⟨g, by norm_num [g], hg, fun c =>
    (subvolumeConvolution_const_mul_iff hg c).mpr (Or.inl hz)⟩

end LeanHEP.Topics.StrongCP.Audits.R001_30
