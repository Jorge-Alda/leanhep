/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_27
import LeanHEP.Topics.StrongCP.Extensions.T001_37
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Recover sector weights from the cosine generating function

Conditional extension of Ai:2022htq#EQ-02 (arXiv:2205.15093v1,
CP_proceedings_arxiv.tex L147–149, eq:Zbeta0) using T001-37 and T001-27.
The generator is assumed to have only modes ±1 and no constant term.
Deriving this restriction from eq:Ansatz0 remains open. The phase convention
and parity come from the sector model. The same real β works at every
angle, integer index and nonnegative volume. No positivity of β is required.

Adapted from @arossia94's Lean prototype in proposal #193
(https://github.com/Jorge-Alda/leanhep/issues/193, gpt-6.3-astra, effort unknown).
Signed-By: @Jorge-Alda | model: GPT-6.3-Astra | effort: medium
-/

namespace LeanHEP.Topics.StrongCP.GenFun

open MeasureTheory Real
open LeanHEP.Topics.StrongCP.AnalyticInsertion

noncomputable section

/-- Shift the frequency by `-n` before taking real parts, retaining the sign of the index. -/
lemma shifted_cos_hasSum {g : ℤ → ℝ → ℝ} {Ω x : ℝ}
    (hs : Summable fun k : ℤ => ‖g k Ω‖) (n : ℤ) (t : ℝ)
    (ht : genFun g t Ω = (Real.exp (x * cos t) : ℂ)) :
    HasSum (fun k : ℤ => g k Ω * cos (((k - n : ℤ) : ℝ) * t)) (kernel n x t) := by
  have hr (a u : ℝ) : ((a : ℂ) * Complex.exp ((u : ℂ) * Complex.I)).re = a * cos u := by
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  have hc := (Summable.of_norm (summable_genFun_slice (φ := t) hs)).hasSum
  change HasSum _ (genFun g t Ω) at hc
  rw [ht] at hc
  have h := Complex.hasSum_re (hc.mul_right (Complex.exp ((↑(-((n : ℝ) * t)) : ℂ) * Complex.I)))
  rw [hr, Real.cos_neg] at h
  refine h.congr_fun fun k => ?_
  have harg : Complex.I * (k : ℂ) * t + (↑(-((n : ℝ) * t)) : ℂ) * Complex.I =
      (↑(((k - n : ℤ) : ℝ) * t) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [mul_assoc, ← Complex.exp_add, harg, hr]

/-- At a single volume, absolute summability and the exponential cosine identity
suffice for coefficient extraction. No parity or regularity assumption is needed here. -/
theorem sector_eq_besselI_of_genFun {g : ℤ → ℝ → ℝ} {Ω x : ℝ}
    (hs : Summable fun k : ℤ => ‖g k Ω‖)
    (hexp : ∀ t : ℝ, genFun g t Ω = (Real.exp (x * cos t) : ℂ)) (n : ℤ) :
    g n Ω = besselI n x := by
  let F (k : ℤ) (t : ℝ) := g k Ω * cos (((k - n : ℤ) : ℝ) * t)
  -- Each shifted summand is bounded by the same summable slice, uniformly in t.
  have hI : HasSum (fun k => ∫ t in (0 : ℝ)..π, F k t) (coeff n x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := F) (f := kernel n x) (μ := volume) (a := 0) (b := π) (fun k _ => ‖g k Ω‖)
    · intro k
      exact (show Continuous (F k) by unfold F; fun_prop).aestronglyMeasurable
    · intro k
      filter_upwards with t _
      simp only [F, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · filter_upwards with t _
      exact hs
    · exact intervalIntegrable_const
    · filter_upwards with t _
      exact shifted_cos_hasSum hs n t (hexp t)
  -- Only k = n contributes. Its integral is π times the real coefficient.
  rw [besselI, ← hI.tsum_eq, tsum_eq_single n]
  · simp [F, Real.pi_ne_zero]
  · intro k hk
    have hkn : ((k - n : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr hk)
    unfold F
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hkn,
      integral_cos, Real.sin_int_mul_pi]
    simp

/-- At zero argument (β = 0 or Ω = 0), the Bessel factor is the unit mass at n = 0. -/
theorem besselI_at_zero (n : ℤ) : besselI n 0 = if n = 0 then 1 else 0 := by
  have h := sector_eq_besselI_of_genFun (x := 0) (diagModel_slice_summable 0 0)
    (fun t => by simp [diagModel_genFun]) n
  exact h.symm.trans (diagModel_normalization 0 n)

/-- Under the hypotheses of `genFun_exp_form_cos`, one real parameter works for
all signed sectors and all nonnegative volumes, including zero. -/
theorem sectors_eq_besselI (g : ℤ → ℝ → ℝ) (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hnorm : ∀ n : ℤ, g n 0 = if n = 0 then 1 else 0)
    (hpar : ∀ n Ω, g (-n) Ω = g n Ω)
    (hreg : ∀ (φ Ω : ℝ), 0 ≤ Ω →
      DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun g φ Ω) (Set.Ici 0) Ω)
    (A B : ℂ)
    (hform : ∀ φ : ℝ, genFunH g φ = A * Complex.exp (Complex.I * (φ : ℂ)) +
      B * Complex.exp (Complex.I * (-(φ : ℂ)))) :
    ∃ β : ℝ, ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = besselI n (2 * β * Ω) := by
  obtain ⟨β, hβ⟩ := genFun_exp_form_cos g hconv hsum hnorm hpar hreg A B hform
  refine ⟨β, fun n Ω hΩ => sector_eq_besselI_of_genFun (hsum Ω hΩ) (fun t => ?_) n⟩
  rw [hβ t Ω hΩ, Complex.ofReal_exp]
  push_cast
  congr 1
  ring

/-- The phase in EQ-01 restores the complex sector formula in EQ-02. It suffices
to assume the convolution law at one angle, since the phase cancels there. -/
theorem sectorZ_eq_besselI (M : PhaseFactorizedSectorModel) (θ₀ : ℝ)
    (hconv : SubvolumeConvolution (M.sectorZ θ₀))
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖M.g n Ω‖)
    (hnorm : ∀ n : ℤ, M.g n 0 = if n = 0 then 1 else 0)
    (hreg : ∀ (φ Ω : ℝ), 0 ≤ Ω →
      DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun M.g φ Ω) (Set.Ici 0) Ω)
    (A B : ℂ)
    (hform : ∀ φ : ℝ, genFunH M.g φ = A * Complex.exp (Complex.I * (φ : ℂ)) +
      B * Complex.exp (Complex.I * (-(φ : ℂ)))) :
    ∃ β : ℝ, ∀ (θ : ℝ) (n : ℤ) (Ω : ℝ), 0 ≤ Ω →
      M.sectorZ θ n Ω = (besselI n (2 * β * Ω) : ℂ) * Complex.exp (Complex.I * n * θ) := by
  obtain ⟨β, hβ⟩ := sectors_eq_besselI M.g ((subvolume_convolution_iff M θ₀).mp hconv)
    hsum hnorm M.g_neg hreg A B hform
  refine ⟨β, fun θ n Ω hΩ => ?_⟩
  rw [PhaseFactorizedSectorModel.sectorZ, hβ n Ω hΩ, mul_comm]

def sectorZ_eq_besselI_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.GenFun.sectorZ_eq_besselI"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 147
    lineEnd := 149
    latexLabel := some "eq:Zbeta0"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := ⟨"Jorge-Alda", "GPT-6.3-Astra", .medium⟩

end

end LeanHEP.Topics.StrongCP.GenFun
