/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Claims.OrderOfLimits
import LeanHEP.Topics.StrongCP.Extensions.T001_15
import Mathlib.NumberTheory.Real.Irrational

/-!
# Outer cutoff for a common sector limit (T001-31)
Signed by @philip-soerensen-physics · GPT-6.3-Astra · max

Ai:2022htq (arXiv:2205.15093v1), `CP_proceedings_arxiv.tex:L151–159`, EQ-03.
A conditional result for general observables. The sectorwise hypothesis is an
input and must be checked separately for any mass derivative.
-/

namespace LeanHEP.Topics.StrongCP.OuterCutoff

open Filter PhaseFactorizedSectorModel OddRootOfUnityClassification
open scoped Topology

/-- At the strict integer cutoff C = N+1 precisely the sectors from -N to N survive. -/
theorem strict_window (N : ℕ) :
    Finset.Ioo (-((N : ℤ) + 1)) ((N : ℤ) + 1) = sectorWindow N := by
  ext n
  simp only [Finset.mem_Ioo, sectorWindow, Finset.mem_Icc]
  omega

theorem mem_strict_iff (n : ℤ) (N : ℕ) :
    |n| < (N : ℤ) + 1 ↔ n ∈ sectorWindow N := by
  rw [← strict_window, Finset.mem_Ioo, abs_lt]

variable (M : PhaseFactorizedSectorModel) (hM : UniformSectorRatioAsymptotic M)
    (obs : ℤ → ℝ → ℂ) (c : ℂ)
    (hc : ∀ n : ℤ, Tendsto (fun V => obs n V / (M.g 0 V : ℂ)) atTop (𝓝 c))

include hM hc

/-- Only the tail in N needs a nonzero limiting phase sum. No uniformity in n is used. -/
theorem volume_first (θ : ℝ)
    (hθ : ∀ᶠ N in atTop, phaseWindowSum θ N ≠ 0) :
    IteratedLimit (M.truncatedCorrelatorRatio obs θ) atTop atTop c := by
  refine ⟨fun _ => c, ?_, tendsto_const_nhds⟩
  filter_upwards [hθ] with N hN
  exact fixed_cutoff_infinite_volume_theta_independent M hM obs c θ N hN (fun n _ => hc n)

theorem irrational_twist (θ : ℝ) (hi : Irrational (θ / (2 * Real.pi))) :
    IteratedLimit (M.truncatedCorrelatorRatio obs θ) atTop atTop c := by
  apply volume_first M hM obs c hc θ
  refine Eventually.of_forall (phaseWindowSum_ne_zero_of_irrational θ ?_)
  intro p q hq he
  apply hi
  refine ⟨(p : ℚ) / q, ?_⟩
  rw [he]
  push_cast
  have hp := Real.pi_ne_zero
  field_simp

theorem even_denominator (p : ℤ) {q : ℕ} (hq : 0 < q)
    (hcop : Int.gcd p q = 1) (he : Even q) :
    IteratedLimit (M.truncatedCorrelatorRatio obs (2 * Real.pi * (p : ℝ) / q)) atTop atTop c :=
  volume_first M hM obs c hc _ (Eventually.of_forall
    (phaseWindowSum_ne_zero_of_even_denom p hq hcop he))

def provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.OuterCutoff.volume_first"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 151
    lineEnd := 159
  }
  assumptions := ["Ai:2022htq#ASSUMP-02"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP.OuterCutoff
