/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Defs.SectorPartition

/-!
# Order-of-Limits Claims in Topological Sector Summation (`Ai:2022htq`, `Ai:2024cnp`)

Theorems on the order of limits in the sector expansion:
1. Cancellation of a shared phase at fixed sector and nonzero weight (`Ai:2022htq`, `L100-L101`).
2. `θ̄`-independence of the `Ω → ∞` limit of `truncatedCorrelatorRatio` at fixed sector cutoff `N`
   given a common normalized observable limit, `UniformSectorRatioAsymptotic`
   (`Ai:2022htq#EQ-03`, `L151-L159`) and
   the non-vanishing phase-window condition `phaseWindowSum θbar N ≠ 0`.
3. Vanishing volume-first iterated limit of `n / Ω` for natural winding `n` (`Ai:2024cnp#CLAIM-01`).
-/

namespace LeanHEP.Topics.StrongCP

/--
**Micro-Task Claim (`T001-07`):** Within any single fixed topological sector `n : ℤ`
with non-zero partition weight `M.g n Ω ≠ 0`, the global `exp(i n θ̄)` phase cancels out of
the ratio when the numerator is that phase times a fixed observable weight.
- **Inspire Key:** `Ai:2022htq` (`arXiv:2205.15093v1`)
- **LaTeX Source:** `CP_proceedings_arxiv.tex:L100-L101` & `L135-L137` (`Ai:2022htq#EQ-01`)
- **Proof by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem single_sector_phase_cancels
    (M : PhaseFactorizedSectorModel)
    (obs : ℂ) (θbar : ℝ) (n : ℤ) (Ω : ℝ)
    (hg : M.g n Ω ≠ 0) :
    (Complex.exp (Complex.I * (n : ℂ) * (θbar : ℂ)) * obs) / M.sectorZ θbar n Ω =
      obs / (M.g n Ω : ℂ) := by
  have hw : (M.g n Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
  unfold PhaseFactorizedSectorModel.sectorZ
  rw [div_eq_div_iff (mul_ne_zero (Complex.exp_ne_zero _) hw) hw, mul_assoc, mul_left_comm]

def single_sector_phase_cancels_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.single_sector_phase_cancels"
  kind := .equation
  source := phaseFactorizedSectorModel_provenance.source
  validityLimits := phaseFactorizedSectorModel_provenance.validityLimits
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

/--
**Micro-Task Claim (`T001-08`):** Taking `Ω → ∞` at fixed topological cutoff `N` yields a
`θ̄`-independent correlator limit `c : ℂ`, provided each sector's normalized observable weight
`obsWeight n Ω / M.g 0 Ω` converges to `c`, `M` satisfies `UniformSectorRatioAsymptotic`,
and the finite phase sum `phaseWindowSum θbar N` does not vanish.
The comparison holds with the same model, observable weights and limit `c` at each
admissible angle. This leaves the outer cutoff limit and the mass derivatives open.
- **Inspire Key:** `Ai:2022htq` (`arXiv:2205.15093v1`)
- **LaTeX Source:** `CP_proceedings_arxiv.tex:L151-L159` (`Ai:2022htq#EQ-03`)
- **Assumptions:** `Ai:2022htq#ASSUMP-01`, `Ai:2022htq#ASSUMP-02`
- **Validity Limits:** `Ai:2022htq#LIMIT-01`
- **Proof by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem fixed_cutoff_infinite_volume_theta_independent
    (M : PhaseFactorizedSectorModel)
    (hAsymp : UniformSectorRatioAsymptotic M)
    (obsWeight : ℤ → ℝ → ℂ)
    (c : ℂ) (θbar : ℝ) (N : ℕ)
    (hPhase : PhaseFactorizedSectorModel.phaseWindowSum θbar N ≠ 0)
    (hObs : ∀ n ∈ PhaseFactorizedSectorModel.sectorWindow N,
      Filter.Tendsto (fun Ω => obsWeight n Ω / (M.g 0 Ω : ℂ)) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun Ω => M.truncatedCorrelatorRatio obsWeight θbar N Ω)
      Filter.atTop (nhds c) := by
  let phase (n : ℤ) := Complex.exp (Complex.I * (n : ℂ) * (θbar : ℂ))
  -- At fixed cutoff, pointwise convergence suffices for either normalized sum.
  have sum_limit (w : ℤ → ℝ → ℂ) (L : ℂ)
      (hw : ∀ n ∈ PhaseFactorizedSectorModel.sectorWindow N,
        Filter.Tendsto (fun Ω => w n Ω / (M.g 0 Ω : ℂ)) Filter.atTop (nhds L)) :
      Filter.Tendsto (fun Ω =>
        (∑ n ∈ PhaseFactorizedSectorModel.sectorWindow N, phase n * w n Ω) / (M.g 0 Ω : ℂ))
        Filter.atTop (nhds (PhaseFactorizedSectorModel.phaseWindowSum θbar N * L)) := by
    unfold PhaseFactorizedSectorModel.phaseWindowSum
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine tendsto_finsetSum _ fun n hn => ?_
    simpa only [div_eq_mul_inv, ← mul_assoc] using (hw n hn).const_mul (phase n)
  have hDen := sum_limit (fun n Ω => (M.g n Ω : ℂ)) 1 (by
    intro n _
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp (hAsymp.ratio_tendsto_one n))
  rw [mul_one] at hDen
  have hRatio := (sum_limit obsWeight c hObs).div hDen hPhase
  rw [mul_div_cancel_left₀ _ hPhase] at hRatio
  refine hRatio.congr' ?_
  filter_upwards [hAsymp.g0_eventually_ne_zero] with Ω hΩ
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hΩ) _ _

/--
**Micro-Task Claim (`T001-09`):** Taking Euclidean volume `Ω → ∞` before sending the topological
sector index `n → ∞` yields vanishing topological charge density `lim_{n → ∞} lim_{Ω → ∞} (n / Ω) = 0`.
- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L190-L201` (`Ai:2024cnp#CLAIM-01`)
- **Proof by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem winding_density_iterated_limit_zero :
    IteratedLimit (fun (n : ℕ) (Ω : ℝ) => (n : ℝ) / Ω) Filter.atTop Filter.atTop (0 : ℝ) := by
  refine ⟨fun _ => 0, Filter.Eventually.of_forall fun n => ?_, tendsto_const_nhds⟩
  exact Filter.tendsto_id.const_div_atTop (n : ℝ)

def winding_density_iterated_limit_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.winding_density_iterated_limit_zero"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 190
    lineEnd := 201
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def fixed_cutoff_theta_independent_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.fixed_cutoff_infinite_volume_theta_independent"
  kind := .equation
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 151
    lineEnd := 157
    latexLabel := some "eq:finalcorrelators"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01", "Ai:2022htq#ASSUMP-02"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := {
    github := "Jorge-Alda"
    model := "Gemini 4 Carbon"
    reasoningEffort := .medium
  }

end LeanHEP.Topics.StrongCP
