/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_27

/-!
# Pointwise behavior of the symmetric phase window

Ai:2020ptm#EQ-07, arXiv:2001.07152v5, CPlimits.tex L1441–1451.
For every real angle, the differences of consecutive windows cannot tend to zero.
For positive real κ the normalized real-argument partition therefore has no finite
pointwise volume-first iterated limit. The accompanying note treats smooth tests
and complex rays analytically.

Signed by @philip-soerensen-physics | GPT-6.3-Astra | max
-/

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion

noncomputable section
namespace LeanHEP.Topics.StrongCP.Audits.ANOM_001_17

lemma increment (φ : ℝ) (N : ℕ) :
    phaseWindowSum φ (N+1) - phaseWindowSum φ N =
      phaseExp φ ^ (N+1) + (phaseExp φ ^ (N+1))⁻¹ := by
  have hw : sectorWindow (N+1) =
      insert (-((N+1 : ℕ) : ℤ)) (insert ((N+1 : ℕ) : ℤ) (sectorWindow N)) := by
    ext d
    simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [phaseWindowSum_eq_zpow, phaseWindowSum_eq_zpow, hw,
    Finset.sum_insert, Finset.sum_insert, zpow_neg, zpow_natCast]
  · ring
  · simp only [sectorWindow, Finset.mem_Icc]
    omega
  · simp only [sectorWindow, Finset.mem_insert, Finset.mem_Icc]
    omega

theorem no_pointwise_limit (φ : ℝ) (L : ℂ) :
    ¬ Tendsto (phaseWindowSum φ) atTop (𝓝 L) := by
  intro h
  have d := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at d
  let f (n : ℕ) := phaseExp φ ^ (n+1) + (phaseExp φ ^ (n+1))⁻¹
  have hf : Tendsto f atTop (𝓝 0) := d.congr fun n => increment φ n
  have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
  have h2 : Tendsto (fun n => f n ^ 2 - 2) atTop (𝓝 0) := by
    refine (hf.comp ht).congr fun n => ?_
    change f (2*n+1) = _
    unfold f
    rw [show 2*n+1+1 = (n+1)*2 by omega, pow_mul]
    have hn := pow_ne_zero (n+1) (phaseExp_ne_zero φ)
    field_simp
    ring
  have hc := tendsto_nhds_unique h2 ((hf.pow 2).sub_const 2)
  norm_num at hc

/-- At each fixed N, dividing the real-argument partition by I₀ before
    taking volume to infinity gives the phase sum. No finite outer value exists. -/
theorem no_normalized_volume_first {κ : ℝ} (hk : 0 < κ) (φ : ℝ) (L : ℂ) :
    ¬ IteratedLimit (fun N Ω => phaseWeightedDen normalized φ N (2 * κ * Ω))
      atTop atTop L := by
  rintro ⟨g, hg, hL⟩
  apply no_pointwise_limit φ L
  refine hL.congr' ?_
  filter_upwards [hg] with N hN
  exact tendsto_nhds_unique hN
    ((phaseWeightedDen_tendsto_phaseWindowSum normalized_asymptotic φ N).comp
      (scale_tendsto hk))

def no_normalized_volume_first_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Audits.ANOM_001_17.no_normalized_volume_first"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .max
  }

end LeanHEP.Topics.StrongCP.Audits.ANOM_001_17
