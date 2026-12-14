/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.SubvolumeConvolution
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Blind Adversarial Audit Witness for `R001-05` (Reviewing `T001-05`)

`T001-05` is a statement task. It states `subvolume_convolution_iff`, with its proof left as
`sorry`: for every `PhaseFactorizedSectorModel` and every real `θ̄`, the complex sector weights
`sectorZ θ̄` satisfy `SubvolumeConvolution` iff the real weights `g` do. This witness certifies
that statement.

1. **The statement is true (`r001_05_subvolume_convolution_iff_holds`):** a sorry-free proof
   with the same hypotheses and conclusion. Each summand carries the total phase
   `exp(i k θ̄) exp(i (n - k) θ̄) = exp(i n θ̄) ≠ 0`. Summability transfers through the nonzero
   scalar and `Complex.ofReal`, and `tsum` commutes with both unconditionally.
2. **Non-vacuity (`r001_05_delta_model_convolution`):** the parity-symmetric model
   `g n Ω = if n = 0 then exp (-Ω) else 0` satisfies `SubvolumeConvolution` for both `g` and
   `sectorZ θ̄`, for every `θ̄`.
3. **Zero-volume specialization needs a nondegeneracy input (`r001_05_zero_model`):** the
   zero model satisfies `SubvolumeConvolution` and parity, yet `g 0 0 = 0 ≠ 1`. So the
   convolution law alone does not give `g̃_{Δn}(0) = δ_{Δn,0}`, as asserted at
   `CP_proceedings_arxiv.tex:L141`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_05

open LeanHEP.Topics.StrongCP

noncomputable section

lemma sectorZ_mul (M : PhaseFactorizedSectorModel) (θbar : ℝ) (n k : ℤ) (Ω₁ Ω₂ : ℝ) :
    M.sectorZ θbar k Ω₁ * M.sectorZ θbar (n - k) Ω₂ =
      Complex.exp (Complex.I * (n : ℂ) * (θbar : ℂ)) * ((M.g k Ω₁ * M.g (n - k) Ω₂ : ℝ) : ℂ) := by
  have h : Complex.exp (Complex.I * (k : ℂ) * (θbar : ℂ)) *
      Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (θbar : ℂ)) =
      Complex.exp (Complex.I * (n : ℂ) * (θbar : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  unfold PhaseFactorizedSectorModel.sectorZ
  rw [← h, Complex.ofReal_mul]
  ring

/-- The statement of `subvolume_convolution_iff` (`T001-05`) holds: a sorry-free proof with
identical hypotheses and conclusion. -/
theorem r001_05_subvolume_convolution_iff_holds (M : PhaseFactorizedSectorModel) (θbar : ℝ) :
    SubvolumeConvolution (M.sectorZ θbar) ↔ SubvolumeConvolution M.g := by
  have hsum (n : ℤ) (Ω₁ Ω₂ : ℝ) :
      Summable (fun k : ℤ => M.sectorZ θbar k Ω₁ * M.sectorZ θbar (n - k) Ω₂) ↔
        Summable (fun k : ℤ => M.g k Ω₁ * M.g (n - k) Ω₂) := by
    simp_rw [sectorZ_mul]
    rw [summable_mul_left_iff (Complex.exp_ne_zero _)]
    exact Complex.summable_ofReal
  have htsum (n : ℤ) (Ω₁ Ω₂ : ℝ) :
      ∑' k : ℤ, M.sectorZ θbar k Ω₁ * M.sectorZ θbar (n - k) Ω₂ =
        Complex.exp (Complex.I * (n : ℂ) * (θbar : ℂ)) *
          ((∑' k : ℤ, M.g k Ω₁ * M.g (n - k) Ω₂ : ℝ) : ℂ) := by
    simp_rw [sectorZ_mul]
    rw [tsum_mul_left, Complex.ofReal_tsum]
  have heq (n : ℤ) (Ω₁ Ω₂ : ℝ) :
      M.sectorZ θbar n (Ω₁ + Ω₂) = ∑' k : ℤ, M.sectorZ θbar k Ω₁ * M.sectorZ θbar (n - k) Ω₂ ↔
        M.g n (Ω₁ + Ω₂) = ∑' k : ℤ, M.g k Ω₁ * M.g (n - k) Ω₂ := by
    rw [htsum, PhaseFactorizedSectorModel.sectorZ, mul_right_inj' (Complex.exp_ne_zero _),
      Complex.ofReal_inj]
  constructor
  · rintro ⟨hs, he⟩
    exact ⟨fun n Ω₁ Ω₂ h₁ h₂ => (hsum n Ω₁ Ω₂).mp (hs n Ω₁ Ω₂ h₁ h₂),
      fun n Ω₁ Ω₂ h₁ h₂ => (heq n Ω₁ Ω₂).mp (he n Ω₁ Ω₂ h₁ h₂)⟩
  · rintro ⟨hs, he⟩
    exact ⟨fun n Ω₁ Ω₂ h₁ h₂ => (hsum n Ω₁ Ω₂).mpr (hs n Ω₁ Ω₂ h₁ h₂),
      fun n Ω₁ Ω₂ h₁ h₂ => (heq n Ω₁ Ω₂).mpr (he n Ω₁ Ω₂ h₁ h₂)⟩

/-- The parity-symmetric single-sector model `g n Ω = if n = 0 then exp (-Ω) else 0`. -/
def deltaModel : PhaseFactorizedSectorModel where
  g n Ω := if n = 0 then Real.exp (-Ω) else 0
  g_neg n Ω := by simp only [neg_eq_zero]

/-- Non-vacuity: the single-sector model satisfies the convolution law, for the real weights and,
for every `θ̄`, for the complex weights. -/
theorem r001_05_delta_model_convolution (θbar : ℝ) :
    SubvolumeConvolution deltaModel.g ∧ SubvolumeConvolution (deltaModel.sectorZ θbar) := by
  have hterm (n : ℤ) (Ω₁ Ω₂ : ℝ) :
      (fun k : ℤ => deltaModel.g k Ω₁ * deltaModel.g (n - k) Ω₂) =
        fun k : ℤ => if k = 0 then (if n = 0 then Real.exp (-(Ω₁ + Ω₂)) else 0) else 0 := by
    funext k
    by_cases hk : k = 0
    · subst hk
      by_cases hn : n = 0
      · simp [deltaModel, hn, ← Real.exp_add, add_comm]
      · simp [deltaModel, hn]
    · simp [deltaModel, hk]
  have hg : SubvolumeConvolution deltaModel.g := by
    refine ⟨fun n Ω₁ Ω₂ _ _ => ?_, fun n Ω₁ Ω₂ _ _ => ?_⟩
    · rw [hterm]
      exact (hasSum_ite_eq (0 : ℤ) _).summable
    · rw [hterm, tsum_ite_eq]
      simp [deltaModel]
  exact ⟨hg, (r001_05_subvolume_convolution_iff_holds deltaModel θbar).mpr hg⟩

/-- The zero model. -/
def zeroModel : PhaseFactorizedSectorModel where
  g _ _ := 0
  g_neg _ _ := rfl

/-- The zero model satisfies the convolution law and parity, yet `g 0 0 = 0 ≠ 1`. So
`g̃_{Δn}(0) = δ_{Δn,0}` (L141) needs an input beyond the convolution law, such as
nondegeneracy and absolute summability of `g̃(·, 0)`. -/
theorem r001_05_zero_model :
    SubvolumeConvolution zeroModel.g ∧ (∀ n Ω, zeroModel.g (-n) Ω = zeroModel.g n Ω) ∧
      zeroModel.g 0 0 ≠ 1 := by
  refine ⟨⟨fun n Ω₁ Ω₂ _ _ => ?_, fun n Ω₁ Ω₂ _ _ => ?_⟩, zeroModel.g_neg, ?_⟩
  · simp [zeroModel]
  · simp [zeroModel]
  · simp [zeroModel]

end

end LeanHEP.Topics.StrongCP.Audits.R001_05
