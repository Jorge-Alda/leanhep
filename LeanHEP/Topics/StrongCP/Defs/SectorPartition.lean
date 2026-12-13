/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Common.Regime
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs

/-!
# Topological Sector Partition Models (`Ai:2022htq`, `Ai:2024cnp`)

Foundational definitions for evaluating finite-cutoff and infinite-volume limits of
phase-factorized topological sector partition functions
`Z_{Δn}(Ω) = exp(i Δn θ̄) * g̃_{Δn}(Ω)` from:
- `Ai:2022htq` (`CP_proceedings_arxiv.tex:L130-L159`)
- `Ai:2024cnp` (`cpconservation.tex:L154-L201`)
-/

namespace LeanHEP.Topics.StrongCP

/--
**Hypothesis & Definition Bundle:** Phase-factorized topological sector partition family
from the Atiyah–Singer index theorem and parity invariance.
- **Inspire Key:** `Ai:2022htq` (`arXiv:2205.15093v1`)
- **LaTeX Source:** `CP_proceedings_arxiv.tex:L135-L142` (`Ai:2022htq#EQ-01`)
- **Validity Limits:** `Ai:2022htq#LIMIT-01`
- **Signed-By:** `@Jorge-Alda` | `model: Gemini 4 Carbon` | `effort: medium`
-/
structure PhaseFactorizedSectorModel where
  /-- Real sector weight `g̃_{Δn}(Ω)` depending on topological charge `Δn : ℤ` and 4-volume `Ω : ℝ`. -/
  g : ℤ → ℝ → ℝ
  /-- Parity invariance of the real sector weight: `g̃_{-Δn}(Ω) = g̃_{Δn}(Ω)`. -/
  g_neg : ∀ (n : ℤ) (Ω : ℝ), g (-n) Ω = g n Ω

namespace PhaseFactorizedSectorModel

/-- Complex topological-sector partition weight `Z_{Δn}(Ω) = exp(i Δn θ̄) * g̃_{Δn}(Ω)`. -/
noncomputable def sectorZ (M : PhaseFactorizedSectorModel) (θbar : ℝ) (n : ℤ) (Ω : ℝ) : ℂ :=
  Complex.exp (Complex.I * (n : ℂ) * (θbar : ℂ)) * (M.g n Ω : ℂ)

/-- Symmetric topological-charge summation window `[-N, N] ⊆ ℤ`. -/
def sectorWindow (N : ℕ) : Finset ℤ :=
  Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Sum of topological-sector partition functions over `|Δn| ≤ N` at spacetime volume `Ω`. -/
noncomputable def truncatedPartition (M : PhaseFactorizedSectorModel) (θbar : ℝ) (N : ℕ) (Ω : ℝ) : ℂ :=
  ∑ n ∈ sectorWindow N, M.sectorZ θbar n Ω

/-- Pure phase sum `∑_{|Δn| ≤ N} exp(i Δn θ̄)` appearing after factoring `g̃_0(Ω)` as `Ω → ∞`. -/
noncomputable def phaseWindowSum (θbar : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ sectorWindow N, Complex.exp (Complex.I * (n : ℂ) * (θbar : ℂ))

/--
Normalized spacetime-averaged correlator ratio truncated to `|Δn| ≤ N` (`Ai:2022htq#EQ-03`),
where each topological sector's unnormalized correlator carries the index-theorem phase
`exp(i Δn θ̄)` times a sector weight `obsWeight n Ω` (e.g. `-(1/Ω) ∂_{m_i} g̃_n(Ω)`).
-/
noncomputable def truncatedCorrelatorRatio
    (M : PhaseFactorizedSectorModel)
    (obsWeight : ℤ → ℝ → ℂ)
    (θbar : ℝ) (N : ℕ) (Ω : ℝ) : ℂ :=
  (∑ n ∈ sectorWindow N, Complex.exp (Complex.I * (n : ℂ) * (θbar : ℂ)) * obsWeight n Ω) /
    M.truncatedPartition θbar N Ω

end PhaseFactorizedSectorModel

/--
**Assumption Bundle:** Large-volume fixed-sector ratio asymptotic `lim_{Ω → ∞} g̃_n(Ω) / g̃_0(Ω) = 1`,
abstracting the modified-Bessel property `lim_{x → ∞} I_n(x) / I_0(x) = 1` (`Ai:2022htq#ASSUMP-02`).
-/
structure UniformSectorRatioAsymptotic (M : PhaseFactorizedSectorModel) : Prop where
  g0_eventually_ne_zero : ∀ᶠ Ω in Filter.atTop, M.g 0 Ω ≠ 0
  ratio_tendsto_one : ∀ n : ℤ, Filter.Tendsto (fun Ω => M.g n Ω / M.g 0 Ω) Filter.atTop (nhds 1)

def phaseFactorizedSectorModel_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel"
  kind := .equation
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 135
    lineEnd := 137
    latexLabel := some "eq:Ztildeg"
  }
  assumptions := []
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := {
    github := "Jorge-Alda"
    model := "Gemini 4 Carbon"
    reasoningEffort := .medium
  }

end LeanHEP.Topics.StrongCP
