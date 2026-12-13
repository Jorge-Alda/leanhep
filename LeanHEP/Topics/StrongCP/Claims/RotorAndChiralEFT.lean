/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Common.Regime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quantum Rotor Topological Susceptibility & Chiral EFT Alignment (`Ai:2025quf`)

Formal statements and mathematical extension targets from:
- `Ai:2025quf` (`arXiv:2511.04216v1`, `clearingcomment.tex:L150-L214`).

Captures:
1. Scalar limits for the given rotor contact and smooth terms at fixed winding. With one
   contact contribution, the expression for a window of length `β` tends to zero, while
   the expression for a fixed window tends to `1 / (4 π² m) > 0` when `m > 0`.
2. **Extension (`T001-12`):** Exact global minimization of the 2-flavour chiral EFT potential
   `V(φ_u, φ_d)` at `(φ_u, φ_d) = (-θ̄/2, -θ̄/2)` when the anomalous determinant phase matches
   `ξ = -θ̄`, valid for *all* non-negative couplings without needing the large-`|λ|` approximation.
-/

namespace LeanHEP.Topics.StrongCP

/-- Contact (Dirac-delta integral) contribution `1 / (4 π² m)` in `F(τ, τ'; β)` (`Ai:2025quf#EQ-01`). -/
noncomputable def rotorContactSusceptibility (m : ℝ) : ℝ :=
  1 / (4 * Real.pi ^ 2 * m)

/-- Smooth constant background term `-1 / (4 π² β m) + ((Δφ / β)²) / (4 π²)` in `F(τ, τ'; β)` (`Ai:2025quf#EQ-01`). -/
noncomputable def rotorSmoothTerm (m β Δφ : ℝ) : ℝ :=
  -(1 / (4 * Real.pi ^ 2 * β * m)) + (Δφ / β) ^ 2 / (4 * Real.pi ^ 2)

/--
Finite-`β` integral `∫_{-β/2}^{β/2} F(τ, 0; β) dτ = contact + β * smooth` for periodic winding
`Δφ = 2 π Δn` (`Ai:2025quf#EQ-02`, `clearingcomment.tex:L161-L164`).
-/
noncomputable def rotorFiniteBetaIntegral (m β : ℝ) (Δn : ℤ) : ℝ :=
  rotorContactSusceptibility m + β * rotorSmoothTerm m β (2 * Real.pi * (Δn : ℝ))

/--
**Micro-Task Claim (`T001-10`):** For any `m ≠ 0`, `β > 0`, and integer topological sector `Δn`,
integrating `F(τ, 0; β)` over `[-β/2, β/2]` at finite `β` cancels `1 / (4 π² m)` identically,
evaluating to `(Δn : ℝ)² / β` and converging to `0` as `β → ∞`.
- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L161-L164` (`Ai:2025quf#EQ-02`)
-/
theorem rotor_finite_beta_integral_eq_and_tendsto_zero (m : ℝ) (hm : m ≠ 0) (Δn : ℤ) :
    (∀ β : ℝ, β ≠ 0 → rotorFiniteBetaIntegral m β Δn = (Δn : ℝ) ^ 2 / β) ∧
      Filter.Tendsto (fun β : ℝ => rotorFiniteBetaIntegral m β Δn) Filter.atTop (nhds 0) := by
  have key : ∀ β : ℝ, β ≠ 0 → rotorFiniteBetaIntegral m β Δn = (Δn : ℝ) ^ 2 / β := by
    intro β hβ
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    unfold rotorFiniteBetaIntegral rotorContactSusceptibility rotorSmoothTerm
    field_simp
    ring
  refine ⟨key, ?_⟩
  have h : Filter.Tendsto (fun β : ℝ => (Δn : ℝ) ^ 2 / β) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  refine h.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (key β hβ.ne').symm

/--
**Micro-Task Claim (`T001-11`):** Assume the contact contribution is included once.
For fixed winding and a fixed real multiplier `L`, the smooth contribution vanishes as
`β → ∞`. The remaining scalar `1 / (4 π² m)` is positive for `m > 0`. A physical window
has `L > 0`. The distributional correlator is an input to this calculation.
- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L150-L157` (`Ai:2025quf#EQ-01`)
- **Proof by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem rotor_correlator_limit_first_susceptibility_pos (m L : ℝ) (hm : 0 < m) (Δn : ℤ) :
    Filter.Tendsto
        (fun β : ℝ => rotorContactSusceptibility m + L * rotorSmoothTerm m β (2 * Real.pi * (Δn : ℝ)))
        Filter.atTop
        (nhds (rotorContactSusceptibility m)) ∧
      0 < rotorContactSusceptibility m := by
  have hscale : 0 < 4 * Real.pi ^ 2 := by positivity
  have hden := (Filter.tendsto_id.const_mul_atTop hscale).atTop_mul_const hm
  have hwind := Filter.tendsto_id.const_div_atTop (2 * Real.pi * (Δn : ℝ))
  have hsmooth : Filter.Tendsto (fun β => rotorSmoothTerm m β (2 * Real.pi * (Δn : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa [rotorSmoothTerm] using
      (hden.const_div_atTop 1).neg.add ((hwind.pow 2).div_const (4 * Real.pi ^ 2))
  constructor
  · simpa using (hsmooth.const_mul L).const_add (rotorContactSusceptibility m)
  · exact one_div_pos.mpr (mul_pos hscale hm)

/--
Two-flavour chiral EFT condensate phase potential `V(φ_u, φ_d)` (`Ai:2025quf#EQ-03`,
`clearingcomment.tex:L200-L202`), with `lam = |λ|`.
-/
noncomputable def chiralCondensatePotential
    (f_pi B0 m_u m_d lam θbar ξ φ_u φ_d : ℝ) : ℝ :=
  -(f_pi ^ 2 * B0) * (m_u * Real.cos (θbar / 2 + φ_u) + m_d * Real.cos (θbar / 2 + φ_d)) -
    2 * lam * f_pi ^ 4 * Real.cos (ξ - φ_u - φ_d)

/--
**Extension Micro-Task (`T001-12`):** Strengthens the perturbative `|λ| ≫ B_0 m_d / f_π²` analysis
of `clearingcomment.tex:L203-L214`: when the anomalous determinant phase takes the infinite-volume
matching value `ξ = -θ̄`, `(φ_u, φ_d) = (-θ̄ / 2, -θ̄ / 2)` is an **exact global minimum** of
`V(φ_u, φ_d)` for *all* non-negative couplings `B0, m_u, m_d, lam ≥ 0`, and the CP-odd phase sum
`θ̄ + φ_u + φ_d` vanishes identically at this vacuum.
- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L200-L214` (`Ai:2025quf#EQ-03`)
- **Proof by** `@philip-soerensen-physics` | `GPT-6.3-Astra` | `max`
-/
theorem chiral_potential_global_min_at_aligned_xi
    (f_pi B0 m_u m_d lam θbar : ℝ)
    (hB0 : 0 ≤ B0) (hmu : 0 ≤ m_u) (hmd : 0 ≤ m_d) (hlam : 0 ≤ lam) :
    (∀ φ_u φ_d : ℝ,
      chiralCondensatePotential f_pi B0 m_u m_d lam θbar (-θbar) (-θbar / 2) (-θbar / 2) ≤
        chiralCondensatePotential f_pi B0 m_u m_d lam θbar (-θbar) φ_u φ_d) ∧
      (θbar + (-θbar / 2) + (-θbar / 2) = 0) := by
  refine ⟨?_, by ring⟩
  intro φ_u φ_d
  -- The aligned phases saturate all three cosine bounds simultaneously.
  have hmass : θbar / 2 + -θbar / 2 = 0 := by ring
  have hdet : -θbar - -θbar / 2 - -θbar / 2 = 0 := by ring
  unfold chiralCondensatePotential
  rw [hmass, hdet, Real.cos_zero]
  apply sub_le_sub
  · apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hB0))
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.cos_le_one _) hmu)
      (mul_le_mul_of_nonneg_left (Real.cos_le_one _) hmd)
  · exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)

def chiral_potential_global_min_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.chiral_potential_global_min_at_aligned_xi"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 200
    lineEnd := 202
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def rotor_correlator_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.rotor_correlator_limit_first_susceptibility_pos"
  kind := .equation
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 150
    lineEnd := 153
    latexLabel := some "correlator:F"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "Gemini 4 Carbon"
    reasoningEffort := .medium
  }

end LeanHEP.Topics.StrongCP
