/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Defs.SectorPartition

namespace LeanHEP.Topics.StrongCP

/--
Sector weights on two nonnegative subvolumes combine by summing over all
integer charge splittings. Zero volume is included as in the specialization
following eq:clustertilde0. Requiring summability excludes the default value
of Lean's `tsum` for divergent series.

Ai:2022htq, `CP_proceedings_arxiv.tex:L129-L141`, eq:Zcluster and eq:clustertilde0.
-/
structure SubvolumeConvolution {K : Type*} [NormedCommRing K] (w : ℤ → ℝ → K) : Prop where
  summable : ∀ (n : ℤ) (Ω₁ Ω₂ : ℝ), 0 ≤ Ω₁ → 0 ≤ Ω₂ →
    Summable (fun k : ℤ => w k Ω₁ * w (n - k) Ω₂)
  convolution : ∀ (n : ℤ) (Ω₁ Ω₂ : ℝ), 0 ≤ Ω₁ → 0 ≤ Ω₂ →
    w n (Ω₁ + Ω₂) = ∑' k : ℤ, w k Ω₁ * w (n - k) Ω₂

/--
For arbitrary θ̄, the charge splitting `k + (n - k) = n` gives every summand
the same phase as the total sector. Thus the complex and real convolution
laws, including summability, are equivalent.

Ai:2022htq (arXiv:2205.15093v1), `CP_proceedings_arxiv.tex:L130-L140`.
The physical input is Ai:2022htq#ASSUMP-01 and the phase decomposition is
Ai:2022htq#EQ-01. The theorem compares the two laws without assuming either.
- **Statement by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem subvolume_convolution_iff (M : PhaseFactorizedSectorModel) (θbar : ℝ) :
    SubvolumeConvolution (M.sectorZ θbar) ↔ SubvolumeConvolution M.g := by
  sorry

def subvolume_convolution_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#ASSUMP-01"
  leanDecl := "LeanHEP.Topics.StrongCP.subvolume_convolution_iff"
  kind := .assumption
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 130
    lineEnd := 132
    latexLabel := some "eq:Zcluster"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP
