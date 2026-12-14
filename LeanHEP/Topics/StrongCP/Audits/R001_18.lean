/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.SubvolumeConvolution
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Blind Adversarial Audit Witness for `R001-18` (Reviewing `T001-18`)

`T001-18` (`track: proof`) supplies the `sorry`-free proof of `subvolume_convolution_iff`
in `LeanHEP/Topics/StrongCP/Claims/SubvolumeConvolution.lean`. This file certifies `T001-18`
by exercising the proved theorem across four regimes:

1. **Non-vacuity & root-of-unity phase transfer (`r001_18_nontrivial_witness_root_of_unity`):**
   A parity-symmetric model `expSectorModel β` (`g n Ω = if n = 0 then exp (β * Ω) else 0`)
   with positive rate `β = 1` satisfies `SubvolumeConvolution` on both `g` and
   `sectorZ (2 * π / 3)` (via `subvolume_convolution_iff`), with `g 0 0 = 1` and `g 0 1 ≠ 0`.
2. **Phase-independence corollary (`r001_18_phase_independence`):**
   Applying `subvolume_convolution_iff` twice shows `SubvolumeConvolution (M.sectorZ θ₁) ↔
   SubvolumeConvolution (M.sectorZ θ₂)` for arbitrary `θ₁ θ₂ : ℝ`.
3. **Divergent-series rejection (`r001_18_const_one_rejected`):**
   The constant-1 model fails `Summable`, so `subvolume_convolution_iff` transfers
   `¬ SubvolumeConvolution constOneModel.g` to `¬ SubvolumeConvolution (constOneModel.sectorZ θbar)`
   for every `θbar : ℝ` (confirming the `False ↔ False` direction and ruling out `tsum = 0`
   junk-value satisfaction).
4. **Zero-volume boundary enforcement (`r001_18_zero_boundary_enforced`):**
   A model that satisfies the convolution law on all strictly positive subvolumes `Ω₁, Ω₂ > 0`
   but vanishes at `Ω = 0` fails `SubvolumeConvolution` on both `g` and `sectorZ θbar`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_18

open LeanHEP.Topics.StrongCP

noncomputable section

/-- Parity-symmetric single-sector model with exponential volume scaling `exp (β * Ω)`. -/
def expSectorModel (β : ℝ) : PhaseFactorizedSectorModel where
  g n Ω := if n = 0 then Real.exp (β * Ω) else 0
  g_neg n Ω := by simp only [neg_eq_zero]

/-- Non-vacuity and root-of-unity witness: for `β = 1` and `θ̄ = 2π/3`, the proved
`subvolume_convolution_iff` transfers `SubvolumeConvolution` from `g` to `sectorZ (2π/3)`
with non-zero weights `g 0 0 = 1` and `g 0 1 ≠ 0`. -/
theorem r001_18_nontrivial_witness_root_of_unity :
    SubvolumeConvolution (expSectorModel 1).g ∧
      SubvolumeConvolution ((expSectorModel 1).sectorZ (2 * Real.pi / 3)) ∧
      (expSectorModel 1).g 0 0 = 1 ∧
      (expSectorModel 1).g 0 1 ≠ 0 := by
  have hterm (n : ℤ) (Ω₁ Ω₂ : ℝ) :
      (fun k : ℤ => (expSectorModel 1).g k Ω₁ * (expSectorModel 1).g (n - k) Ω₂) =
        fun k : ℤ => if k = 0 then (if n = 0 then Real.exp (Ω₁ + Ω₂) else 0) else 0 := by
    funext k
    by_cases hk : k = 0
    · subst hk
      by_cases hn : n = 0
      · simp [expSectorModel, hn, ← Real.exp_add]
      · simp [expSectorModel, hn]
    · simp [expSectorModel, hk]
  have hg : SubvolumeConvolution (expSectorModel 1).g := by
    refine ⟨fun n Ω₁ Ω₂ _ _ => ?_, fun n Ω₁ Ω₂ _ _ => ?_⟩
    · rw [hterm]
      exact (hasSum_ite_eq (0 : ℤ) _).summable
    · rw [hterm, tsum_ite_eq]
      simp [expSectorModel]
  refine ⟨hg, (subvolume_convolution_iff (expSectorModel 1) (2 * Real.pi / 3)).mpr hg, ?_, ?_⟩
  · simp [expSectorModel]
  · simp [expSectorModel, Real.exp_ne_zero]

/-- Phase-independence corollary of `subvolume_convolution_iff`: validity of the complex
subvolume convolution law is invariant under changing `θ̄`. -/
theorem r001_18_phase_independence (M : PhaseFactorizedSectorModel) (θ₁ θ₂ : ℝ) :
    SubvolumeConvolution (M.sectorZ θ₁) ↔ SubvolumeConvolution (M.sectorZ θ₂) :=
  (subvolume_convolution_iff M θ₁).trans (subvolume_convolution_iff M θ₂).symm

/-- Constant-1 parity-symmetric model used to verify the `False ↔ False` direction and
summability enforcement. -/
def constOneModel : PhaseFactorizedSectorModel where
  g _ _ := 1
  g_neg _ _ := rfl

/-- Constant-1 weights are not summable over `ℤ`, so `SubvolumeConvolution` fails for both
`constOneModel.g` and `constOneModel.sectorZ θ̄` at every `θ̄ : ℝ`. -/
theorem r001_18_const_one_rejected (θbar : ℝ) :
    ¬ SubvolumeConvolution constOneModel.g ∧
      ¬ SubvolumeConvolution (constOneModel.sectorZ θbar) := by
  have hng : ¬ SubvolumeConvolution constOneModel.g := by
    intro h
    have hs : Summable (fun _ : ℤ => (1 : ℝ)) := by
      simpa [constOneModel] using h.summable 0 0 0 le_rfl le_rfl
    have hzero : Filter.Tendsto (fun _ : ℤ => (1 : ℝ)) Filter.cofinite (nhds 0) :=
      hs.tendsto_cofinite_zero
    have hone : Filter.Tendsto (fun _ : ℤ => (1 : ℝ)) Filter.cofinite (nhds 1) :=
      tendsto_const_nhds
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hone hzero
    norm_num at h10
  exact ⟨hng, fun hz => hng ((subvolume_convolution_iff constOneModel θbar).mp hz)⟩

/-- Model that satisfies discrete convolution on strictly positive subvolumes `Ω₁, Ω₂ > 0`
but vanishes identically at `Ω = 0`. -/
def zeroAtOriginModel : PhaseFactorizedSectorModel where
  g n Ω := if Ω = 0 then 0 else if n = 0 then 1 else 0
  g_neg n Ω := by simp only [neg_eq_zero]

/-- Zero-volume boundary enforcement: `zeroAtOriginModel` satisfies the convolution identity
on all strictly positive subvolumes `Ω₁, Ω₂ > 0`, yet fails `SubvolumeConvolution` on both
`g` and `sectorZ θ̄` because `Ω₂ = 0` is included in the `0 ≤ Ω₂` domain. -/
theorem r001_18_zero_boundary_enforced (θbar : ℝ) :
    (∀ (n : ℤ) (Ω₁ Ω₂ : ℝ), 0 < Ω₁ → 0 < Ω₂ →
      zeroAtOriginModel.g n (Ω₁ + Ω₂) =
        ∑' k : ℤ, zeroAtOriginModel.g k Ω₁ * zeroAtOriginModel.g (n - k) Ω₂) ∧
    ¬ SubvolumeConvolution zeroAtOriginModel.g ∧
    ¬ SubvolumeConvolution (zeroAtOriginModel.sectorZ θbar) := by
  have hpos : ∀ (n : ℤ) (Ω₁ Ω₂ : ℝ), 0 < Ω₁ → 0 < Ω₂ →
      zeroAtOriginModel.g n (Ω₁ + Ω₂) =
        ∑' k : ℤ, zeroAtOriginModel.g k Ω₁ * zeroAtOriginModel.g (n - k) Ω₂ := by
    intro n Ω₁ Ω₂ h₁ h₂
    have h1ne : Ω₁ ≠ 0 := ne_of_gt h₁
    have h2ne : Ω₂ ≠ 0 := ne_of_gt h₂
    have hsumne : Ω₁ + Ω₂ ≠ 0 := ne_of_gt (add_pos h₁ h₂)
    have hterm :
        (fun k : ℤ => zeroAtOriginModel.g k Ω₁ * zeroAtOriginModel.g (n - k) Ω₂) =
          fun k : ℤ => if k = 0 then (if n = 0 then (1 : ℝ) else 0) else 0 := by
      funext k
      by_cases hk : k = 0
      · subst hk
        by_cases hn : n = 0 <;> simp [zeroAtOriginModel, h1ne, h2ne, hn]
      · simp [zeroAtOriginModel, h1ne, hk]
    rw [hterm, tsum_ite_eq]
    simp [zeroAtOriginModel, hsumne]
  have hng : ¬ SubvolumeConvolution zeroAtOriginModel.g := by
    intro h
    have h0 := h.convolution 0 1 0 zero_le_one le_rfl
    simp [zeroAtOriginModel] at h0
  exact ⟨hpos, hng, fun hz => hng ((subvolume_convolution_iff zeroAtOriginModel θbar).mp hz)⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_18
