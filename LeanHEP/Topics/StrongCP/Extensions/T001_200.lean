/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_198
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two-Flavour Axial-Phase Allocation, Nonlinear Deviation, and Prescription Comparison (`T001-200`)

Formalizes the two-flavour axial-phase allocation and phase-placement comparison of
`Ai:2024cnp` (`arXiv:2404.16026v2`, `cpconservation.tex` L1139, L1156–1177: `#EQ-104`, `#EQ-105`,
`#EQ-106`, `#CLAIM-136`, `#CLAIM-138..#CLAIM-140`, `#ASSUMP-83`, `#ASSUMP-85`, `#ASSUMP-86`,
`#LIMIT-52`), building on the two-flavour chiral EFT potential and vacuum radius of `T001_198`
while keeping continuum QCD and PCAC operator derivations separate.

## Summary of Formalized Results

1. **Linearized phase allocation (`#EQ-105`, `#EQ-106`, `#EQ-104`):**
   - Decomposes any two-flavour pseudoscalar coefficient pair `(c_u, c_d)` into its isoscalar
     part `(c_u + c_d) / 2` and isovector (pion-mixing) part `(c_u - c_d) / 2`.
   - For `m_u + m_d ≠ 0` and any `αbar : ℝ`, proves that `(linAlphaU m_u m_d αbar, linAlphaD m_u m_d αbar)
     = (m_d αbar / (m_u + m_d), m_u αbar / (m_u + m_d))` (`#EQ-105`) is the unique allocation
     with `α_u + α_d = αbar` eliminating the linearized isovector term `m_u α_u - m_d α_d = 0`
     (`linAlpha_unique_iff`), yielding purely isoscalar coefficient `reducedMass m_u m_d * αbar
     = (m_u m_d / (m_u + m_d)) * αbar` (`linAlpha_eq106_coeffs`, `#EQ-106`).
   - For `m_u + m_d ≠ 0` and any `αbar : ℝ`, compares with the equal-angle linearized split
     `(m_u αbar / 2, m_d αbar / 2)` (`#EQ-104` at `N_f = 2`): its isovector component
     `(m_u - m_d) αbar / 4` vanishes iff `m_u = m_d ∨ αbar = 0`, and its isoscalar component
     differs from `reducedMass m_u m_d * αbar` by `(m_u - m_d)² αbar / (4 (m_u + m_d))`
     (`equalSplit_vs_linAlpha_linear`).

2. **Exact nonlinear allocation `m_u sin α_u - m_d sin α_d = 0`:**
   - For `m_u, m_d > 0` and every `αbar : ℝ`, classifies all solutions `(α_u, α_d)` with
     `α_u + α_d = αbar` and `m_u sin α_u - m_d sin α_d = 0`: on the degenerate locus
     `m_u = m_d` and `cos αbar = -1` (where `vacuumRadius = 0`), every `α_u` solves
     `isovectorSinResidual = 0` and `massCosineSum = 0` (`isovectorSinResidual_degenerate`);
     whenever `R := vacuumRadius m_u m_d αbar > 0`, solutions split into the positive-cosine
     branch (`m_u cos α_u + m_d cos α_d = +R > 0`, `m_u sin α_u = m_d sin α_d = +exactIsoscalarCoeff`)
     and the negative-cosine branch (`m_u cos α_u + m_d cos α_d = -R < 0`,
     `m_u sin α_u = m_d sin α_d = -exactIsoscalarCoeff`) (`nonlinear_allocation_classification`).
   - On the common smooth domain `αbar ∈ (-π, π)` (for all `m_u, m_d > 0`), defines the explicit
     principal positive-cosine branch
     `exactAlphaU m_u m_d αbar := αbar / 2 + arctan (((m_d - m_u) / (m_u + m_d)) * tan (αbar / 2))`,
     `exactAlphaD m_u m_d αbar := αbar / 2 - arctan (((m_d - m_u) / (m_u + m_d)) * tan (αbar / 2))`,
     proves exact trigonometric values (`sin_cos_exactAlpha`), exact factorizations
     `isovectorSinResidual m_u m_d α_u (αbar - α_u) = R * sin (α_u - exactAlphaU)` and
     `massCosineSum m_u m_d α_u (αbar - α_u) = R * cos (α_u - exactAlphaU)`, uniqueness in
     `(-π, π)` among positive-cosine solutions (`exactAlpha_unique_in_Ioo`), and the `αbar → π⁻`
     boundary limits distinguishing `m_d < m_u` (limit `0`), `m_u = m_d` (limit `π / 2`), and
     `m_u < m_d` (limit `π`) (`tendsto_exactAlphaU_pi_left`).

3. **Exact `O(αbar³)` deviation from `#EQ-105` / `#EQ-106` and global inequalities:**
   - For `m_u, m_d > 0`, proves that `exactAlphaU = linAlphaU` holds identically for all `αbar`
     if `m_u = m_d`, whereas on `αbar ∈ (-π, π)` for `m_u ≠ m_d` it holds iff `αbar = 0`, with
     strict monotonicity of `exactAlphaU - linAlphaU` on `(-π, π)` (strictly increasing for
     `m_u < m_d`, strictly decreasing for `m_d < m_u`) and strict ordering
     `0 < exactAlphaU < linAlphaU < αbar / 2 < linAlphaD < exactAlphaD < αbar` on
     `αbar ∈ (0, π)` when `m_d < m_u` (`exactAlpha_eq_linAlpha_iff_on_Ioo`,
     `exactAlpha_strict_order_pos`).
   - Proves exact `O(αbar³)` asymptotic limits as `αbar → 0` (`𝓝[≠] 0`) for all `m_u, m_d > 0`:
     * `(exactAlphaU - linAlphaU) / αbar³ → m_u m_d (m_d - m_u) / (6 (m_u + m_d)³)`
       (`tendsto_exactAlphaU_sub_linAlphaU_div_cube`),
     * `isovectorSinResidual m_u m_d linAlphaU linAlphaD / αbar³ → m_u m_d (m_u - m_d) / (6 (m_u + m_d)²)`
       (`tendsto_linAlpha_isovectorSinResidual_div_cube`),
     * `(exactIsoscalarCoeff - reducedMass * αbar) / αbar³ → -m_u m_d (m_u² - m_u m_d + m_d²) / (6 (m_u + m_d)³) < 0`
       (`tendsto_exactIsoscalarCoeff_sub_linear_div_cube`),
     * `(linNLIsoscalar - exactIsoscalarCoeff) / αbar³ → m_u m_d (m_u - m_d)² / (12 (m_u + m_d)³)`
       (`tendsto_linNLIsoscalar_sub_exact_div_cube`).
   - Proves the global inequality chain for `exactIsoscalarCoeff m_u m_d αbar` (whenever
     `m_u, m_d > 0` and `R > 0`):
     `reducedMass |sin αbar| ≤ |exactIsoscalarCoeff| ≤ 2 reducedMass |sin(αbar / 2)|
      ≤ min (reducedMass |αbar|) (((m_u + m_d) / 2) |sin(αbar / 2)|)` and
     `|exactIsoscalarCoeff| ≤ min m_u m_d` (`exactIsoscalarCoeff_global_bounds`).

4. **Comparison of phase-placement prescriptions (`#CLAIM-139` vs `#CLAIM-140`, `#CLAIM-136`,
   `#CLAIM-138`):**
   - Proves exact non-anomalous `SU(2)_A` redistribution invariance of `T001_198.chiralPotential`
     (`chiralPotential_su2_axial_invariant`, `#ASSUMP-85`).
   - Under `#CLAIM-139` (`ξ = 0`, real condensate `U_0 = 𝟙`, i.e., `φ_u = φ_d = 0`): for
     `f, B, m_u, m_d > 0`, any finite `c : ℝ`, and `αbar ∈ (-π, π)`, proves that `φ_u = φ_d = 0`
     eliminates the `π⁰` tadpole with `massCosineSum > 0` (for `α_u ∈ (-π, π)`, `α_u + α_d = αbar`)
     iff `(α_u, α_d) = (exactAlphaU, exactAlphaD)` (which also satisfies the hard-constraint
     `φ_u + φ_d = 0` quark-mass lower bound `-(f² B) R(αbar)`), fails to cancel the `π⁰` tadpole
     at `#EQ-105`'s `(linAlphaU, linAlphaD)` whenever `m_u ≠ m_d` and `αbar ≠ 0`, and at
     `(exactAlphaU, exactAlphaD)` leaves nonzero purely isoscalar pseudoscalar couplings
     `exactIsoscalarCoeff ≠ 0` and nonzero `η'` tadpole `2 f B exactIsoscalarCoeff ≠ 0` whenever
     `αbar ≠ 0` (so `U_0 = 𝟙` is not a finite-`c` stationary point of `chiralPotential` when
     `αbar ∈ (-π, π) \ {0}`) (`claim139_real_condensate_comparison`).
   - Under `#CLAIM-140` (`ξ = -αbar`, aligned complex condensate `φ_u = -α_u, φ_d = -α_d`): for
     any allocation `α_u + α_d = αbar`, `det U_0 = exp(-i αbar)`, all directional first derivatives
     of `chiralPotential` vanish at `0` for every finite `c : ℝ` (`f ≠ 0`), `chiralPotential p140 0 0 0 0
     = -(f² B) (m_u + m_d) - 2 c f⁴` achieves the exact global minimum over all diagonal condensate
     phases `(φ_u', φ_d')` at zero meson fields for `B, c, m_u, m_d ≥ 0` (strictly below
     `CLAIM-139`'s condensate energy at `(exactAlphaU, exactAlphaD)` whenever `f ≠ 0`,
     `B, m_u, m_d > 0`, and `αbar ∈ (-π, π) \ {0}`), the effective pseudoscalar couplings
     `(m_u sin(α_u + φ_u), m_d sin(α_d + φ_d)) = (0, 0)` vanish identically, and `chiralPotential`
     equals the CP-conserving zero-phase (`α_u = α_d = φ_u = φ_d = ξ = 0`) potential identically
     for all meson fields `(p₁, p₂, p₃, q)` (`claim140_aligned_condensate_cancellation`).

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L1139,L1156-L1177`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_200

noncomputable section

open Real Filter Topology Set
open scoped Real
open LeanHEP.Topics.StrongCP.Extensions.T001_198

/-! ============================================================================
## Section 1: Linearized Two-Flavour Phase Allocation (`#EQ-105`, `#EQ-106`, `#EQ-104`)
============================================================================ -/

/-- Isoscalar (symmetric, `∑_i ψ̄_i γ⁵ ψ_i`) coefficient `(c_u + c_d) / 2` of a flavour-diagonal
two-flavour pseudoscalar pair `(c_u, c_d)`. -/
def isoscalarCoeff (c_u c_d : ℝ) : ℝ := (c_u + c_d) / 2

/-- Isovector (antisymmetric, `ψ̄_u γ⁵ ψ_u - ψ̄_d γ⁵ ψ_d`, pion-mixing) coefficient
`(c_u - c_d) / 2` of a flavour-diagonal two-flavour pseudoscalar pair `(c_u, c_d)`. -/
def isovectorCoeff (c_u c_d : ℝ) : ℝ := (c_u - c_d) / 2

/-- Exact isoscalar/isovector reconstruction identity:
`c_u = isoscalarCoeff + isovectorCoeff` and `c_d = isoscalarCoeff - isovectorCoeff`. -/
lemma isoscalar_isovector_decomp (c_u c_d : ℝ) :
    c_u = isoscalarCoeff c_u c_d + isovectorCoeff c_u c_d ∧
    c_d = isoscalarCoeff c_u c_d - isovectorCoeff c_u c_d := by
  unfold isoscalarCoeff isovectorCoeff
  constructor <;> ring

/-- Linearized up-quark axial phase `α_u = m_d αbar / (m_u + m_d)` (`Ai:2024cnp#EQ-105`,
`cpconservation.tex` L1166). -/
def linAlphaU (m_u m_d αbar : ℝ) : ℝ := m_d * αbar / (m_u + m_d)

/-- Linearized down-quark axial phase `α_d = m_u αbar / (m_u + m_d)` (`Ai:2024cnp#EQ-105`,
`cpconservation.tex` L1168). -/
def linAlphaD (m_u m_d αbar : ℝ) : ℝ := m_u * αbar / (m_u + m_d)

/-- Two-flavour reduced quark mass `m_* = m_u m_d / (m_u + m_d)` appearing in `#EQ-106`
(`cpconservation.tex` L1175). -/
def reducedMass (m_u m_d : ℝ) : ℝ := m_u * m_d / (m_u + m_d)

/-- Uniqueness of the first-order phase allocation (`Ai:2024cnp#EQ-105`):
for any `m_u, m_d, α_u, α_d, αbar : ℝ` with `m_u + m_d ≠ 0`, the fixed-sum constraint
`α_u + α_d = αbar` and vanishing linearized isovector term `m_u α_u - m_d α_d = 0` hold
iff `α_u = linAlphaU m_u m_d αbar` and `α_d = linAlphaD m_u m_d αbar`. -/
theorem linAlpha_unique_iff {m_u m_d : ℝ} (hsum : m_u + m_d ≠ 0) (α_u α_d αbar : ℝ) :
    (α_u + α_d = αbar ∧ m_u * α_u - m_d * α_d = 0) ↔
      (α_u = linAlphaU m_u m_d αbar ∧ α_d = linAlphaD m_u m_d αbar) := by
  unfold linAlphaU linAlphaD
  constructor
  · rintro ⟨hadd, hdiff⟩
    have hu : (m_u + m_d) * α_u = m_d * αbar := by linear_combination m_d * hadd + hdiff
    have hd : (m_u + m_d) * α_d = m_u * αbar := by linear_combination m_u * hadd - hdiff
    constructor
    · exact (eq_div_iff hsum).mpr (by linarith)
    · exact (eq_div_iff hsum).mpr (by linarith)
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-- First-order pseudoscalar coefficients under `#EQ-105` (`Ai:2024cnp#EQ-106`):
for `m_u + m_d ≠ 0` and any `αbar : ℝ`, the phases sum to `αbar`, the linearized isovector
component vanishes, and both flavour coefficients and the isoscalar component equal
`reducedMass m_u m_d * αbar = (m_u m_d / (m_u + m_d)) * αbar`. -/
theorem linAlpha_eq106_coeffs {m_u m_d : ℝ} (hsum : m_u + m_d ≠ 0) (αbar : ℝ) :
    linAlphaU m_u m_d αbar + linAlphaD m_u m_d αbar = αbar ∧
    m_u * linAlphaU m_u m_d αbar = reducedMass m_u m_d * αbar ∧
    m_d * linAlphaD m_u m_d αbar = reducedMass m_u m_d * αbar ∧
    isoscalarCoeff (m_u * linAlphaU m_u m_d αbar) (m_d * linAlphaD m_u m_d αbar) =
      reducedMass m_u m_d * αbar ∧
    isovectorCoeff (m_u * linAlphaU m_u m_d αbar) (m_d * linAlphaD m_u m_d αbar) = 0 := by
  unfold linAlphaU linAlphaD reducedMass isoscalarCoeff isovectorCoeff
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Linearized comparison between equal-angle placement (`#EQ-104` at `N_f = 2`, i.e.,
`(m_u αbar / 2, m_d αbar / 2)`) and the `#EQ-105` / `#EQ-106` allocation:
for `m_u + m_d ≠ 0`, equal-angle placement produces isoscalar component `(m_u + m_d) αbar / 4`,
isovector component `(m_u - m_d) αbar / 4` (vanishing iff `m_u = m_d ∨ αbar = 0`), and isoscalar
difference `(m_u - m_d)² αbar / (4 (m_u + m_d))` relative to `reducedMass m_u m_d * αbar`. -/
theorem equalSplit_vs_linAlpha_linear {m_u m_d : ℝ} (hsum : m_u + m_d ≠ 0) (αbar : ℝ) :
    isoscalarCoeff (m_u * (αbar / 2)) (m_d * (αbar / 2)) = (m_u + m_d) * αbar / 4 ∧
    isovectorCoeff (m_u * (αbar / 2)) (m_d * (αbar / 2)) = (m_u - m_d) * αbar / 4 ∧
    (isovectorCoeff (m_u * (αbar / 2)) (m_d * (αbar / 2)) = 0 ↔ m_u = m_d ∨ αbar = 0) ∧
    isoscalarCoeff (m_u * (αbar / 2)) (m_d * (αbar / 2)) - reducedMass m_u m_d * αbar =
      (m_u - m_d) ^ 2 * αbar / (4 * (m_u + m_d)) := by
  unfold isoscalarCoeff isovectorCoeff reducedMass
  refine ⟨by ring, by ring, ?_, ?_⟩
  · have hrew : (m_u * (αbar / 2) - m_d * (αbar / 2)) / 2 = (m_u - m_d) * αbar / 4 := by ring
    rw [hrew]
    constructor
    · intro h
      have hmul : (m_u - m_d) * αbar = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr h2
    · rintro (rfl | rfl) <;> ring
  · field_simp
    ring

/-! ============================================================================
## Section 2: Exact Nonlinear Allocation `m_u sin α_u - m_d sin α_d = 0`
============================================================================ -/

/-- Exact nonlinear isovector (pion-mixing) residual `m_u sin α_u - m_d sin α_d`. -/
def isovectorSinResidual (m_u m_d α_u α_d : ℝ) : ℝ :=
  m_u * Real.sin α_u - m_d * Real.sin α_d

/-- Mass-weighted cosine sum `m_u cos α_u + m_d cos α_d`, equal to the negative of the normalized
quark-mass potential `-(W / (f² B))` and to the derivative of `α_u ↦ isovectorSinResidual m_u m_d α_u (αbar - α_u)`. -/
def massCosineSum (m_u m_d α_u α_d : ℝ) : ℝ :=
  m_u * Real.cos α_u + m_d * Real.cos α_d

/-- Exact nonlinear isoscalar pseudoscalar coefficient `m_u m_d sin αbar / vacuumRadius m_u m_d αbar`
on the positive-cosine (maximizer) branch (`Ai:2024cnp#EQ-70`, nonlinear analogue of `#EQ-106`).
Note: for `m_u, m_d > 0`, `vacuumRadius = 0` iff `m_u = m_d` and `cos αbar = -1`, where
`exactIsoscalarCoeff` has a non-removable jump discontinuity (`±m` as `αbar → π∓`) and evaluates
to Lean's totalized `0 / 0 = 0`; all theorems on `exactIsoscalarCoeff` require `0 < m_u`, `0 < m_d`
together with either `0 < vacuumRadius m_u m_d αbar`, `αbar ∈ (-π, π)`, or the punctured limit
`αbar → 0` (`𝓝[≠] 0`). -/
def exactIsoscalarCoeff (m_u m_d αbar : ℝ) : ℝ :=
  m_u * m_d * Real.sin αbar / vacuumRadius m_u m_d αbar

/-- Mass-asymmetry parameter `λ = (m_d - m_u) / (m_u + m_d) ∈ (-1, 1)` for `m_u, m_d > 0`. -/
def massAsymmetry (m_u m_d : ℝ) : ℝ := (m_d - m_u) / (m_u + m_d)

/-- Principal exact nonlinear up-quark axial phase on `αbar ∈ (-π, π)`:
`exactAlphaU m_u m_d αbar = αbar / 2 + arctan (((m_d - m_u) / (m_u + m_d)) * tan (αbar / 2))`. -/
def exactAlphaU (m_u m_d αbar : ℝ) : ℝ :=
  αbar / 2 + Real.arctan (massAsymmetry m_u m_d * Real.tan (αbar / 2))

/-- Principal exact nonlinear down-quark axial phase on `αbar ∈ (-π, π)`:
`exactAlphaD m_u m_d αbar = αbar / 2 - arctan (((m_d - m_u) / (m_u + m_d)) * tan (αbar / 2))`. -/
def exactAlphaD (m_u m_d αbar : ℝ) : ℝ :=
  αbar / 2 - Real.arctan (massAsymmetry m_u m_d * Real.tan (αbar / 2))

/-- Basic symmetry and sum identities for `exactAlphaU` and `exactAlphaD`. -/
lemma exactAlpha_basic (m_u m_d αbar : ℝ) :
    exactAlphaU m_u m_d αbar + exactAlphaD m_u m_d αbar = αbar ∧
    exactAlphaD m_u m_d αbar = exactAlphaU m_d m_u αbar ∧
    exactAlphaU m_u m_d (-αbar) = -exactAlphaU m_u m_d αbar ∧
    exactAlphaU m_u m_u αbar = αbar / 2 := by
  unfold exactAlphaU exactAlphaD massAsymmetry
  refine ⟨by ring, ?_, ?_, ?_⟩
  · have hneg : (m_u - m_d) / (m_d + m_u) = -((m_d - m_u) / (m_u + m_d)) := by
      rw [add_comm m_d m_u, ← neg_div]; ring_nf
    rw [hneg, neg_mul, Real.arctan_neg]; ring
  · rw [neg_div, Real.tan_neg, mul_neg, Real.arctan_neg]; ring
  · simp

/-- Exact Pythagorean identity on the fixed-sum slice `α_u + α_d = αbar`:
`(m_u sin α_u - m_d sin(αbar - α_u))² + (m_u cos α_u + m_d cos(αbar - α_u))² =
 m_u² + m_d² + 2 m_u m_d cos αbar`. -/
lemma isovectorSinResidual_sq_add_massCosineSum_sq (m_u m_d α_u αbar : ℝ) :
    isovectorSinResidual m_u m_d α_u (αbar - α_u) ^ 2 +
      massCosineSum m_u m_d α_u (αbar - α_u) ^ 2 =
      m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos αbar := by
  unfold isovectorSinResidual massCosineSum
  rw [Real.sin_sub, Real.cos_sub]
  have h1 : Real.cos α_u ^ 2 + Real.sin α_u ^ 2 = 1 := Real.cos_sq_add_sin_sq α_u
  have h2 : Real.cos αbar ^ 2 + Real.sin αbar ^ 2 = 1 := Real.cos_sq_add_sin_sq αbar
  linear_combination (m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos αbar) * h1 +
    m_d ^ 2 * (Real.cos α_u ^ 2 + Real.sin α_u ^ 2) * h2

/-- Exact derivative of `α_u ↦ isovectorSinResidual m_u m_d α_u (αbar - α_u)` is
`+massCosineSum m_u m_d α_u (αbar - α_u)`. -/
lemma hasDerivAt_isovectorSinResidual (m_u m_d α_u αbar : ℝ) :
    HasDerivAt (fun x : ℝ => isovectorSinResidual m_u m_d x (αbar - x))
      (massCosineSum m_u m_d α_u (αbar - α_u)) α_u := by
  unfold isovectorSinResidual massCosineSum
  have h1 : HasDerivAt (fun x : ℝ => m_u * Real.sin x) (m_u * Real.cos α_u) α_u :=
    (Real.hasDerivAt_sin α_u).const_mul m_u
  have hsub : HasDerivAt (fun x : ℝ => αbar - x) (-1) α_u := by
    simpa using (hasDerivAt_id α_u).const_sub αbar
  have h2 : HasDerivAt (fun x : ℝ => m_d * Real.sin (αbar - x))
      (m_d * (Real.cos (αbar - α_u) * (-1))) α_u :=
    ((Real.hasDerivAt_sin (αbar - α_u)).comp α_u hsub).const_mul m_d
  convert h1.sub h2 using 1
  ring

/-- Degenerate locus (`m_u = m_d = m` and `cos αbar = -1`): for any `m : ℝ` and every `α_u : ℝ`,
`(α_u, αbar - α_u)` satisfies `isovectorSinResidual m m α_u (αbar - α_u) = 0` and
`massCosineSum m m α_u (αbar - α_u) = 0`. -/
theorem isovectorSinResidual_degenerate {m : ℝ} {αbar : ℝ} (hcos : Real.cos αbar = -1) (α_u : ℝ) :
    isovectorSinResidual m m α_u (αbar - α_u) = 0 ∧
    massCosineSum m m α_u (αbar - α_u) = 0 := by
  have hsq := isovectorSinResidual_sq_add_massCosineSum_sq m m α_u αbar
  rw [hcos] at hsq
  have hzero : isovectorSinResidual m m α_u (αbar - α_u) ^ 2 +
      massCosineSum m m α_u (αbar - α_u) ^ 2 = 0 := by linarith
  have h1 : isovectorSinResidual m m α_u (αbar - α_u) ^ 2 = 0 := by
    nlinarith [sq_nonneg (isovectorSinResidual m m α_u (αbar - α_u)),
      sq_nonneg (massCosineSum m m α_u (αbar - α_u))]
  have h2 : massCosineSum m m α_u (αbar - α_u) ^ 2 = 0 := by linarith
  exact ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩

/-- Global classification of all solutions `(α_u, α_d)` of `α_u + α_d = αbar` and
`m_u sin α_u - m_d sin α_d = 0` on the non-degenerate locus `R = vacuumRadius m_u m_d αbar > 0`
(for `m_u, m_d > 0`):
- Every solution lies either on the **positive-cosine branch** (`cos α_u = (m_u + m_d cos αbar)/R`,
  `sin α_u = m_d sin αbar / R`, `massCosineSum = +R > 0`, `m_u sin α_u = m_d sin α_d = +exactIsoscalarCoeff`)
  or on the **negative-cosine branch** (`cos α_u = -(m_u + m_d cos αbar)/R`,
  `sin α_u = -m_d sin αbar / R`, `massCosineSum = -R < 0`, `m_u sin α_u = m_d sin α_d = -exactIsoscalarCoeff`).
- Conversely, any `(α_u, α_d)` with `α_u + α_d = αbar` satisfying either branch solves
  `isovectorSinResidual = 0` with the stated values of `massCosineSum`, `m_u sin α_u`, and `m_d sin α_d`. -/
theorem nonlinear_allocation_classification {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d)
    (αbar : ℝ) (hR : 0 < vacuumRadius m_u m_d αbar) (α_u α_d : ℝ) (hadd : α_u + α_d = αbar) :
    let R := vacuumRadius m_u m_d αbar
    let u := m_u + m_d * Real.cos αbar
    let v := m_d * Real.sin αbar
    (isovectorSinResidual m_u m_d α_u α_d = 0 ↔
      (Real.cos α_u = u / R ∧ Real.sin α_u = v / R) ∨
      (Real.cos α_u = -(u / R) ∧ Real.sin α_u = -(v / R))) ∧
    ((Real.cos α_u = u / R ∧ Real.sin α_u = v / R) →
      massCosineSum m_u m_d α_u α_d = R ∧
      m_u * Real.sin α_u = exactIsoscalarCoeff m_u m_d αbar ∧
      m_d * Real.sin α_d = exactIsoscalarCoeff m_u m_d αbar) ∧
    ((Real.cos α_u = -(u / R) ∧ Real.sin α_u = -(v / R)) →
      massCosineSum m_u m_d α_u α_d = -R ∧
      m_u * Real.sin α_u = -exactIsoscalarCoeff m_u m_d αbar ∧
      m_d * Real.sin α_d = -exactIsoscalarCoeff m_u m_d αbar) := by
  intro R u v
  have hd : α_d = αbar - α_u := by linarith
  subst hd
  have hRsq : R ^ 2 = m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos αbar :=
    Real.sq_sqrt (vacuumRadius_sq_nonneg hmu.le hmd.le αbar)
  have huv : u ^ 2 + v ^ 2 = R ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq αbar
    simp only [u, v]
    nlinarith [hRsq, hcs]
  have hF : isovectorSinResidual m_u m_d α_u (αbar - α_u) =
      u * Real.sin α_u - v * Real.cos α_u := by
    unfold isovectorSinResidual; rw [Real.sin_sub]; simp only [u, v]; ring
  have hG : massCosineSum m_u m_d α_u (αbar - α_u) =
      u * Real.cos α_u + v * Real.sin α_u := by
    unfold massCosineSum; rw [Real.cos_sub]; simp only [u, v]; ring
  have hRne : R ≠ 0 := hR.ne'
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h0
      have hsq := isovectorSinResidual_sq_add_massCosineSum_sq m_u m_d α_u αbar
      rw [h0, zero_pow (by norm_num : 2 ≠ 0), zero_add, ← hRsq] at hsq
      have hGpm : massCosineSum m_u m_d α_u (αbar - α_u) = R ∨
          massCosineSum m_u m_d α_u (αbar - α_u) = -R := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
      have hF0 : u * Real.sin α_u - v * Real.cos α_u = 0 := by rwa [← hF]
      rcases hGpm with hGp | hGm
      · left
        have hG' : u * Real.cos α_u + v * Real.sin α_u = R := by rwa [← hG]
        have hc : R ^ 2 * Real.cos α_u = u * R := by
          linear_combination u * hG' - v * hF0 - Real.cos α_u * huv
        have hs : R ^ 2 * Real.sin α_u = v * R := by
          linear_combination v * hG' + u * hF0 - Real.sin α_u * huv
        exact ⟨(eq_div_iff hRne).mpr (mul_left_cancel₀ hRne (by linarith)),
          (eq_div_iff hRne).mpr (mul_left_cancel₀ hRne (by linarith))⟩
      · right
        have hG' : u * Real.cos α_u + v * Real.sin α_u = -R := by rwa [← hG]
        have hc : R ^ 2 * Real.cos α_u = -(u * R) := by
          linear_combination u * hG' - v * hF0 - Real.cos α_u * huv
        have hs : R ^ 2 * Real.sin α_u = -(v * R) := by
          linear_combination v * hG' + u * hF0 - Real.sin α_u * huv
        exact ⟨(eq_neg_iff_add_eq_zero.mpr (by
            have : Real.cos α_u * R = -u := mul_left_cancel₀ hRne (by linarith)
            field_simp; linarith)),
          (eq_neg_iff_add_eq_zero.mpr (by
            have : Real.sin α_u * R = -v := mul_left_cancel₀ hRne (by linarith)
            field_simp; linarith))⟩
    · rintro (⟨hc, hs⟩ | ⟨hc, hs⟩) <;> rw [hF, hc, hs] <;> ring
  · rintro ⟨hc, hs⟩
    have hF0 : isovectorSinResidual m_u m_d α_u (αbar - α_u) = 0 := by rw [hF, hc, hs]; ring
    have hGv : massCosineSum m_u m_d α_u (αbar - α_u) = R := by
      rw [hG, hc, hs]
      calc u * (u / R) + v * (v / R) = (u ^ 2 + v ^ 2) / R := by ring
        _ = R ^ 2 / R := by rw [huv]
        _ = R := by rw [sq, mul_div_cancel_right₀ R hRne]
    have hmu_s : m_u * Real.sin α_u = exactIsoscalarCoeff m_u m_d αbar := by
      rw [hs]; unfold exactIsoscalarCoeff; simp only [R, v]; ring
    have hmd_s : m_d * Real.sin (αbar - α_u) = exactIsoscalarCoeff m_u m_d αbar := by
      unfold isovectorSinResidual at hF0; linarith
    exact ⟨hGv, hmu_s, hmd_s⟩
  · rintro ⟨hc, hs⟩
    have hF0 : isovectorSinResidual m_u m_d α_u (αbar - α_u) = 0 := by rw [hF, hc, hs]; ring
    have hGv : massCosineSum m_u m_d α_u (αbar - α_u) = -R := by
      rw [hG, hc, hs]
      calc u * -(u / R) + v * -(v / R) = -((u ^ 2 + v ^ 2) / R) := by ring
        _ = -(R ^ 2 / R) := by rw [huv]
        _ = -R := by rw [sq, mul_div_cancel_right₀ R hRne]
    have hmu_s : m_u * Real.sin α_u = -exactIsoscalarCoeff m_u m_d αbar := by
      rw [hs]; unfold exactIsoscalarCoeff; simp only [R, v]; ring
    have hmd_s : m_d * Real.sin (αbar - α_u) = -exactIsoscalarCoeff m_u m_d αbar := by
      unfold isovectorSinResidual at hF0; linarith
    exact ⟨hGv, hmu_s, hmd_s⟩

/-- Positivity of `vacuumRadius m_u m_d αbar` on the open interval `αbar ∈ (-π, π)` for
all `m_u, m_d > 0`. -/
lemma vacuumRadius_pos_of_mem_Ioo {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d)
    {αbar : ℝ} (hα : αbar ∈ Ioo (-Real.pi) Real.pi) :
    0 < vacuumRadius m_u m_d αbar := by
  have hcos_gt : -1 < Real.cos αbar := by
    have ht : 0 < Real.cos (αbar / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have h2 : Real.cos αbar = 2 * Real.cos (αbar / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (αbar / 2)
      rwa [show 2 * (αbar / 2) = αbar by ring] at this
    nlinarith [sq_pos_of_pos ht]
  unfold vacuumRadius
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg (m_u - m_d), mul_pos hmu hmd]

/-- Exact trigonometric values of `exactAlphaU` and `exactAlphaD` on `αbar ∈ (-π, π)` for
all `m_u, m_d > 0`: `exactAlphaU` lies in `(-π, π)` and realizes the exact maximizer branch
of `nonlinear_allocation_classification`. -/
theorem sin_cos_exactAlpha {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d)
    {αbar : ℝ} (hα : αbar ∈ Ioo (-Real.pi) Real.pi) :
    let R := vacuumRadius m_u m_d αbar
    exactAlphaU m_u m_d αbar ∈ Ioo (-Real.pi) Real.pi ∧
    Real.cos (exactAlphaU m_u m_d αbar) = (m_u + m_d * Real.cos αbar) / R ∧
    Real.sin (exactAlphaU m_u m_d αbar) = (m_d * Real.sin αbar) / R ∧
    Real.cos (exactAlphaD m_u m_d αbar) = (m_d + m_u * Real.cos αbar) / R ∧
    Real.sin (exactAlphaD m_u m_d αbar) = (m_u * Real.sin αbar) / R ∧
    isovectorSinResidual m_u m_d (exactAlphaU m_u m_d αbar) (exactAlphaD m_u m_d αbar) = 0 ∧
    massCosineSum m_u m_d (exactAlphaU m_u m_d αbar) (exactAlphaD m_u m_d αbar) = R ∧
    m_u * Real.sin (exactAlphaU m_u m_d αbar) = exactIsoscalarCoeff m_u m_d αbar ∧
    m_d * Real.sin (exactAlphaD m_u m_d αbar) = exactIsoscalarCoeff m_u m_d αbar := by
  intro R
  have ht_mem : αbar / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hcost : 0 < Real.cos (αbar / 2) := Real.cos_pos_of_mem_Ioo ht_mem
  have hcost_ne : Real.cos (αbar / 2) ≠ 0 := hcost.ne'
  have hsum_pos : 0 < m_u + m_d := by linarith
  have hsum_ne : m_u + m_d ≠ 0 := hsum_pos.ne'
  have hR_pos : 0 < R := vacuumRadius_pos_of_mem_Ioo hmu hmd hα
  have hR_ne : R ≠ 0 := hR_pos.ne'
  set t := αbar / 2
  set lam := massAsymmetry m_u m_d
  set d := Real.arctan (lam * Real.tan t)
  have hmem : exactAlphaU m_u m_d αbar ∈ Ioo (-Real.pi) Real.pi := by
    change t + d ∈ Ioo (-Real.pi) Real.pi
    exact ⟨by linarith [ht_mem.1, Real.neg_pi_div_two_lt_arctan (lam * Real.tan t)],
      by linarith [ht_mem.2, Real.arctan_lt_pi_div_two (lam * Real.tan t)]⟩
  have hcos2t : Real.cos αbar = Real.cos t ^ 2 - Real.sin t ^ 2 := by
    have := Real.cos_two_mul' t
    rwa [show 2 * t = αbar by ring] at this
  have hsin2t : Real.sin αbar = 2 * Real.sin t * Real.cos t := by
    have := Real.sin_two_mul t
    rwa [show 2 * t = αbar by ring] at this
  have hcs_t : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have hRsq : R ^ 2 = (m_u + m_d) ^ 2 * Real.cos t ^ 2 + (m_d - m_u) ^ 2 * Real.sin t ^ 2 := by
    have h1 : R ^ 2 = m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos αbar :=
      Real.sq_sqrt (vacuumRadius_sq_nonneg hmu.le hmd.le αbar)
    rw [h1, hcos2t]
    nlinarith [hcs_t]
  have hrad : Real.sqrt (1 + (lam * Real.tan t) ^ 2) =
      R / ((m_u + m_d) * Real.cos t) := by
    have hinside : 1 + (lam * Real.tan t) ^ 2 =
        R ^ 2 / ((m_u + m_d) * Real.cos t) ^ 2 := by
      rw [hRsq, Real.tan_eq_sin_div_cos]
      unfold lam massAsymmetry
      field_simp
    rw [hinside, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR_pos.le,
      Real.sqrt_sq (mul_pos hsum_pos hcost).le]
  have hcosd : Real.cos d = (m_u + m_d) * Real.cos t / R := by
    rw [Real.cos_arctan, hrad]
    field_simp
  have hsind : Real.sin d = (m_d - m_u) * Real.sin t / R := by
    rw [Real.sin_arctan, hrad, Real.tan_eq_sin_div_cos]
    unfold lam massAsymmetry
    field_simp
  have hcosU : Real.cos (exactAlphaU m_u m_d αbar) = (m_u + m_d * Real.cos αbar) / R := by
    change Real.cos (t + d) = _
    rw [Real.cos_add, hcosd, hsind, hcos2t]
    have : (m_u + m_d) * Real.cos t ^ 2 - (m_d - m_u) * Real.sin t ^ 2 =
        m_u + m_d * (Real.cos t ^ 2 - Real.sin t ^ 2) := by nlinarith [hcs_t]
    field_simp
    linarith
  have hsinU : Real.sin (exactAlphaU m_u m_d αbar) = (m_d * Real.sin αbar) / R := by
    change Real.sin (t + d) = _
    rw [Real.sin_add, hcosd, hsind, hsin2t]
    field_simp
    ring
  have hcosD : Real.cos (exactAlphaD m_u m_d αbar) = (m_d + m_u * Real.cos αbar) / R := by
    change Real.cos (t - d) = _
    rw [Real.cos_sub, hcosd, hsind, hcos2t]
    have : (m_u + m_d) * Real.cos t ^ 2 + (m_d - m_u) * Real.sin t ^ 2 =
        m_d + m_u * (Real.cos t ^ 2 - Real.sin t ^ 2) := by nlinarith [hcs_t]
    field_simp
    linarith
  have hsinD : Real.sin (exactAlphaD m_u m_d αbar) = (m_u * Real.sin αbar) / R := by
    change Real.sin (t - d) = _
    rw [Real.sin_sub, hcosd, hsind, hsin2t]
    field_simp
    ring
  have hclass := nonlinear_allocation_classification hmu hmd αbar hR_pos
    (exactAlphaU m_u m_d αbar) (exactAlphaD m_u m_d αbar) (exactAlpha_basic m_u m_d αbar).1
  have hres0 : isovectorSinResidual m_u m_d (exactAlphaU m_u m_d αbar) (exactAlphaD m_u m_d αbar) = 0 :=
    hclass.1.mpr (Or.inl ⟨hcosU, hsinU⟩)
  have hvals := hclass.2.1 ⟨hcosU, hsinU⟩
  exact ⟨hmem, hcosU, hsinU, hcosD, hsinD, hres0, hvals.1, hvals.2.1, hvals.2.2⟩

/-- Exact phase-shift factorizations on `αbar ∈ (-π, π)` for `m_u, m_d > 0`:
`isovectorSinResidual m_u m_d α_u (αbar - α_u) = R * sin (α_u - exactAlphaU m_u m_d αbar)` and
`massCosineSum m_u m_d α_u (αbar - α_u) = R * cos (α_u - exactAlphaU m_u m_d αbar)`. -/
theorem exactAlpha_shift_identities {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d)
    {αbar : ℝ} (hα : αbar ∈ Ioo (-Real.pi) Real.pi) (α_u : ℝ) :
    isovectorSinResidual m_u m_d α_u (αbar - α_u) =
      vacuumRadius m_u m_d αbar * Real.sin (α_u - exactAlphaU m_u m_d αbar) ∧
    massCosineSum m_u m_d α_u (αbar - α_u) =
      vacuumRadius m_u m_d αbar * Real.cos (α_u - exactAlphaU m_u m_d αbar) := by
  have hsc := sin_cos_exactAlpha hmu hmd hα
  have hR_ne : vacuumRadius m_u m_d αbar ≠ 0 := (vacuumRadius_pos_of_mem_Ioo hmu hmd hα).ne'
  have hc : vacuumRadius m_u m_d αbar * Real.cos (exactAlphaU m_u m_d αbar) =
      m_u + m_d * Real.cos αbar := by
    rw [hsc.2.1, mul_div_cancel₀ _ hR_ne]
  have hs : vacuumRadius m_u m_d αbar * Real.sin (exactAlphaU m_u m_d αbar) =
      m_d * Real.sin αbar := by
    rw [hsc.2.2.1, mul_div_cancel₀ _ hR_ne]
  constructor
  · unfold isovectorSinResidual
    rw [Real.sin_sub, Real.sin_sub]
    linear_combination Real.sin α_u * hc.symm - Real.cos α_u * hs.symm
  · unfold massCosineSum
    rw [Real.cos_sub, Real.cos_sub]
    linear_combination Real.cos α_u * hc.symm + Real.sin α_u * hs.symm

/-- Uniqueness of `(exactAlphaU, exactAlphaD)` on `αbar ∈ (-π, π)` for `m_u, m_d > 0`:
among all `(α_u, α_d)` with `α_u ∈ (-π, π)` and `α_u + α_d = αbar`, `(exactAlphaU, exactAlphaD)`
is the unique solution of `isovectorSinResidual = 0` with `massCosineSum > 0`. -/
theorem exactAlpha_unique_in_Ioo {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d)
    {αbar : ℝ} (hα : αbar ∈ Ioo (-Real.pi) Real.pi)
    {α_u α_d : ℝ} (hadd : α_u + α_d = αbar) (hu : α_u ∈ Ioo (-Real.pi) Real.pi) :
    (isovectorSinResidual m_u m_d α_u α_d = 0 ∧ 0 < massCosineSum m_u m_d α_u α_d) ↔
      (α_u = exactAlphaU m_u m_d αbar ∧ α_d = exactAlphaD m_u m_d αbar) := by
  have hd : α_d = αbar - α_u := by linarith
  have hR_pos : 0 < vacuumRadius m_u m_d αbar := vacuumRadius_pos_of_mem_Ioo hmu hmd hα
  have hsc := sin_cos_exactAlpha hmu hmd hα
  have hsh := exactAlpha_shift_identities hmu hmd hα α_u
  constructor
  · rintro ⟨hres, hpos⟩
    rw [hd, hsh.1] at hres
    rw [hd, hsh.2] at hpos
    have hsin0 : Real.sin (α_u - exactAlphaU m_u m_d αbar) = 0 :=
      (mul_eq_zero.mp hres).resolve_left hR_pos.ne'
    have hcos_pos : 0 < Real.cos (α_u - exactAlphaU m_u m_d αbar) :=
      pos_of_mul_pos_right hpos hR_pos.le
    rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
    have hlt : -(2 * Real.pi) < α_u - exactAlphaU m_u m_d αbar := by
      linarith [hu.1, hsc.1.2]
    have hgt : α_u - exactAlphaU m_u m_d αbar < 2 * Real.pi := by
      linarith [hu.2, hsc.1.1]
    have hk_gt : (-2 : ℝ) < (k : ℝ) := by
      nlinarith [Real.pi_pos, hk, hlt]
    have hk_lt : (k : ℝ) < (2 : ℝ) := by
      nlinarith [Real.pi_pos, hk, hgt]
    have hk_int : k = -1 ∨ k = 0 ∨ k = 1 := by
      have h1 : (-2 : ℤ) < k := by exact_mod_cast hk_gt
      have h2 : k < (2 : ℤ) := by exact_mod_cast hk_lt
      omega
    have hk0 : k = 0 := by
      rcases hk_int with rfl | rfl | rfl
      · rw [← hk] at hcos_pos
        simp at hcos_pos
        linarith
      · rfl
      · rw [← hk] at hcos_pos
        simp at hcos_pos
        linarith
    subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    have heq_u : α_u = exactAlphaU m_u m_d αbar := by linarith
    have heq_d : α_d = exactAlphaD m_u m_d αbar := by
      linarith [hadd, (exactAlpha_basic m_u m_d αbar).1, heq_u]
    exact ⟨heq_u, heq_d⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨hsc.2.2.2.2.2.1, by rw [hsc.2.2.2.2.2.2.1]; exact hR_pos⟩

/-- Boundary limits of `exactAlphaU m_u m_d αbar` as `αbar → π⁻` (`m_u, m_d > 0`):
- `m_d < m_u`: tends to `0`,
- `m_u = m_d`: tends to `π / 2`,
- `m_u < m_d`: tends to `π`. -/
theorem tendsto_exactAlphaU_pi_left {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d) :
    (m_d < m_u → Tendsto (exactAlphaU m_u m_d) (𝓝[<] Real.pi) (𝓝 0)) ∧
    (m_u = m_d → Tendsto (exactAlphaU m_u m_d) (𝓝[<] Real.pi) (𝓝 (Real.pi / 2))) ∧
    (m_u < m_d → Tendsto (exactAlphaU m_u m_d) (𝓝[<] Real.pi) (𝓝 Real.pi)) := by
  have hsum_pos : 0 < m_u + m_d := by linarith
  have hhalf : Tendsto (fun αbar : ℝ => αbar / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨((continuous_id : Continuous (fun x : ℝ => x)).div_const 2).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_lt_div_of_pos_right hx (two_pos : (0 : ℝ) < 2)
  have htan_pi2 : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
    have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (Real.continuous_sin.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
    have hcos : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [Real.cos_pi_div_two] using
        (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds, ?_⟩
      have hpos_mem : Ioo (-(Real.pi / 2)) (Real.pi / 2) ∈ 𝓝[<] (Real.pi / 2) :=
        Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
      filter_upwards [hpos_mem] with t ht
      exact Real.cos_pos_of_mem_Ioo ht
    have hinv : Tendsto (fun t : ℝ => (Real.cos t)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hcos
    have hprod : Tendsto (fun t : ℝ => Real.sin t * (Real.cos t)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
      Tendsto.pos_mul_atTop zero_lt_one hsin hinv
    refine hprod.congr fun t => by rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  have htan : Tendsto (fun αbar : ℝ => Real.tan (αbar / 2)) (𝓝[<] Real.pi) atTop :=
    htan_pi2.comp hhalf
  have hhalf_nhds : Tendsto (fun αbar : ℝ => αbar / 2) (𝓝[<] Real.pi) (𝓝 (Real.pi / 2)) :=
    hhalf.mono_right nhdsWithin_le_nhds
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hlam : massAsymmetry m_u m_d < 0 := div_neg_of_neg_of_pos (by linarith) hsum_pos
    have hmul : Tendsto (fun αbar : ℝ => massAsymmetry m_u m_d * Real.tan (αbar / 2))
        (𝓝[<] Real.pi) atBot :=
      Tendsto.const_mul_atTop_of_neg hlam htan
    have harc : Tendsto (fun αbar : ℝ => Real.arctan (massAsymmetry m_u m_d * Real.tan (αbar / 2)))
        (𝓝[<] Real.pi) (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hmul
    change Tendsto (fun x : ℝ => x / 2 + Real.arctan (massAsymmetry m_u m_d * Real.tan (x / 2)))
      (𝓝[<] Real.pi) (𝓝 0)
    simpa using hhalf_nhds.add harc
  · intro heq
    subst heq
    have hrew : exactAlphaU m_u m_u = fun αbar => αbar / 2 := by
      ext αbar; exact (exactAlpha_basic m_u m_u αbar).2.2.2
    rw [hrew]
    exact hhalf_nhds
  · intro hlt
    have hlam : 0 < massAsymmetry m_u m_d := div_pos (by linarith) hsum_pos
    have hmul : Tendsto (fun αbar : ℝ => massAsymmetry m_u m_d * Real.tan (αbar / 2))
        (𝓝[<] Real.pi) atTop :=
      Tendsto.const_mul_atTop hlam htan
    have harc : Tendsto (fun αbar : ℝ => Real.arctan (massAsymmetry m_u m_d * Real.tan (αbar / 2)))
        (𝓝[<] Real.pi) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hmul
    have hsum := hhalf_nhds.add harc
    change Tendsto (fun x : ℝ => x / 2 + Real.arctan (massAsymmetry m_u m_d * Real.tan (x / 2)))
      (𝓝[<] Real.pi) (𝓝 Real.pi)
    simpa [add_halves] using hsum

/-! ============================================================================
## Section 3: Exact `O(αbar³)` Deviation from `#EQ-105`/`#EQ-106` & Global Bounds
============================================================================ -/

/-- Derivative of `αbar ↦ exactAlphaU m_u m_d αbar - linAlphaU m_u m_d αbar` on `αbar ∈ (-π, π)`
for `m_u + m_d ≠ 0`: equals `(λ (1 - λ²) / 2) * tan(αbar/2)² / (1 + λ² tan(αbar/2)²)`, where
`λ = (m_d - m_u) / (m_u + m_d)`. -/
lemma hasDerivAt_exactAlphaU_sub_linAlphaU {m_u m_d : ℝ} (hsum : m_u + m_d ≠ 0)
    {αbar : ℝ} (hα : αbar ∈ Ioo (-Real.pi) Real.pi) :
    let lam := massAsymmetry m_u m_d
    HasDerivAt (fun x : ℝ => exactAlphaU m_u m_d x - linAlphaU m_u m_d x)
      ((lam * (1 - lam ^ 2) / 2) * Real.tan (αbar / 2) ^ 2 /
        (1 + lam ^ 2 * Real.tan (αbar / 2) ^ 2)) αbar := by
  intro lam
  have hcost_ne : Real.cos (αbar / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩).ne'
  have hrew : (fun x : ℝ => exactAlphaU m_u m_d x - linAlphaU m_u m_d x) =
      (fun x : ℝ => Real.arctan (lam * Real.tan (x / 2)) - lam * (x / 2)) := by
    ext x
    unfold exactAlphaU linAlphaU lam massAsymmetry
    field_simp
    ring
  rw [hrew]
  have hhalf : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) αbar := by
    simpa using (hasDerivAt_id αbar).div_const (2 : ℝ)
  have htan : HasDerivAt (fun x : ℝ => Real.tan (x / 2)) (1 / Real.cos (αbar / 2) ^ 2 * (1 / 2)) αbar := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_tan hcost_ne).comp αbar hhalf
  have hmul : HasDerivAt (fun x : ℝ => lam * Real.tan (x / 2))
      (lam * (1 / Real.cos (αbar / 2) ^ 2 * (1 / 2))) αbar :=
    htan.const_mul lam
  have harc := hmul.arctan
  have hlin : HasDerivAt (fun x : ℝ => lam * (x / 2)) (lam * (1 / 2)) αbar :=
    hhalf.const_mul lam
  have hsub := harc.fun_sub hlin
  refine hsub.congr_deriv ?_
  have hden : 0 < 1 + lam ^ 2 * Real.tan (αbar / 2) ^ 2 := by positivity
  have hsec : 1 / Real.cos (αbar / 2) ^ 2 = 1 + Real.tan (αbar / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    have hcs := Real.cos_sq_add_sin_sq (αbar / 2)
    field_simp
    linarith
  have hden_ne : 1 + lam ^ 2 * Real.tan (αbar / 2) ^ 2 ≠ 0 := hden.ne'
  have hsq_eq : (lam * Real.tan (αbar / 2)) ^ 2 = lam ^ 2 * Real.tan (αbar / 2) ^ 2 := by ring
  rw [hsec, hsq_eq]
  field_simp
  ring

/-- Strict monotonicity and coincidence locus of `exactAlphaU` vs `linAlphaU` for `m_u, m_d > 0`:
- If `m_u = m_d`, `exactAlphaU m_u m_d αbar = linAlphaU m_u m_d αbar` for all `αbar : ℝ`.
- If `m_u < m_d`, `exactAlphaU - linAlphaU` is strictly increasing on `(-π, π)`.
- If `m_d < m_u`, `exactAlphaU - linAlphaU` is strictly decreasing on `(-π, π)`.
- For `m_u ≠ m_d`, `exactAlphaU m_u m_d αbar = linAlphaU m_u m_d αbar ↔ αbar = 0` on `(-π, π)`. -/
theorem exactAlpha_eq_linAlpha_iff_on_Ioo {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d) :
    (m_u = m_d → ∀ αbar : ℝ, exactAlphaU m_u m_d αbar = linAlphaU m_u m_d αbar) ∧
    (m_u < m_d → StrictMonoOn (fun x => exactAlphaU m_u m_d x - linAlphaU m_u m_d x)
      (Ioo (-Real.pi) Real.pi)) ∧
    (m_d < m_u → StrictAntiOn (fun x => exactAlphaU m_u m_d x - linAlphaU m_u m_d x)
      (Ioo (-Real.pi) Real.pi)) ∧
    (m_u ≠ m_d → ∀ {αbar : ℝ}, αbar ∈ Ioo (-Real.pi) Real.pi →
      (exactAlphaU m_u m_d αbar = linAlphaU m_u m_d αbar ↔ αbar = 0)) := by
  have hsum_pos : 0 < m_u + m_d := by linarith
  have hsum_ne : m_u + m_d ≠ 0 := hsum_pos.ne'
  set lam := massAsymmetry m_u m_d
  have hone_sub : 0 < 1 - lam ^ 2 := by
    have hrew : 1 - lam ^ 2 = 4 * m_u * m_d / (m_u + m_d) ^ 2 := by
      unfold lam massAsymmetry; field_simp; ring
    rw [hrew]; positivity
  have hzero : exactAlphaU m_u m_d 0 - linAlphaU m_u m_d 0 = 0 := by
    simp [exactAlphaU, linAlphaU]
  have hmono_gen : ∀ {p q : ℝ}, 0 < p → 0 < q → p < q →
      StrictMonoOn (fun x => exactAlphaU p q x - linAlphaU p q x) (Ioo (-Real.pi) Real.pi) := by
    intro p q hp hq hlt
    have hsp : 0 < p + q := by linarith
    have hsne : p + q ≠ 0 := hsp.ne'
    set l := massAsymmetry p q
    have hl_pos : 0 < l := div_pos (by linarith) hsp
    have h1l : 0 < 1 - l ^ 2 := by
      have : 1 - l ^ 2 = 4 * p * q / (p + q) ^ 2 := by unfold l massAsymmetry; field_simp; ring
      rw [this]; positivity
    intro a ha b hb hab
    have hsub : Icc a b ⊆ Ioo (-Real.pi) Real.pi := fun x hx =>
      ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    have hdiff : ∀ x ∈ Icc a b,
        HasDerivAt (fun t => exactAlphaU p q t - linAlphaU p q t)
          ((l * (1 - l ^ 2) / 2) * Real.tan (x / 2) ^ 2 /
            (1 + l ^ 2 * Real.tan (x / 2) ^ 2)) x :=
      fun x hx => hasDerivAt_exactAlphaU_sub_linAlphaU hsne (hsub hx)
    have hstep : ∀ u v : ℝ, u ∈ Icc a b → v ∈ Icc a b → u < v → (0 ∉ Ioo u v) →
        exactAlphaU p q u - linAlphaU p q u < exactAlphaU p q v - linAlphaU p q v := by
      intro u v hu hv huv h0not
      have hsub_uv : Icc u v ⊆ Icc a b := fun x hx => ⟨le_trans hu.1 hx.1, le_trans hx.2 hv.2⟩
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope
        (fun t => exactAlphaU p q t - linAlphaU p q t) _ huv
        (fun x hx => (hdiff x (hsub_uv hx)).continuousAt.continuousWithinAt)
        (fun x hx => hdiff x (hsub_uv ⟨hx.1.le, hx.2.le⟩))
      have hc0 : c ≠ 0 := fun h0 => h0not (h0 ▸ hc)
      have hc_mem : c ∈ Ioo (-Real.pi) Real.pi := hsub (hsub_uv ⟨hc.1.le, hc.2.le⟩)
      have hsin_ne : Real.sin (c / 2) ≠ 0 := by
        rcases lt_or_gt_of_ne hc0 with hneg | hpos
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hc_mem.1])).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hc_mem.2])).ne'
      have hcos_pos : 0 < Real.cos (c / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      have htan_sq_pos : 0 < Real.tan (c / 2) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        exact sq_pos_of_ne_zero (div_ne_zero hsin_ne hcos_pos.ne')
      have hderiv_pos : 0 < (l * (1 - l ^ 2) / 2) * Real.tan (c / 2) ^ 2 /
          (1 + l ^ 2 * Real.tan (c / 2) ^ 2) := by positivity
      have hslope : 0 < ((exactAlphaU p q v - linAlphaU p q v) -
          (exactAlphaU p q u - linAlphaU p q u)) / (v - u) := by
        rwa [← hmv]
      have hdiff_pos := (div_pos_iff_of_pos_right (sub_pos.mpr huv)).mp hslope
      linarith
    by_cases h0 : (0 : ℝ) ∈ Ioo a b
    · exact lt_trans
        (hstep a 0 ⟨le_rfl, hab.le⟩ ⟨h0.1.le, h0.2.le⟩ h0.1 (fun h => lt_irrefl 0 h.2))
        (hstep 0 b ⟨h0.1.le, h0.2.le⟩ ⟨hab.le, le_rfl⟩ h0.2 (fun h => lt_irrefl 0 h.1))
    · exact hstep a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab h0
  have hmono : m_u < m_d → StrictMonoOn (fun x => exactAlphaU m_u m_d x - linAlphaU m_u m_d x)
      (Ioo (-Real.pi) Real.pi) := hmono_gen hmu hmd
  have hanti : m_d < m_u → StrictAntiOn (fun x => exactAlphaU m_u m_d x - linAlphaU m_u m_d x)
      (Ioo (-Real.pi) Real.pi) := by
    intro hlt a ha b hb hab
    have hneg_fn : ∀ x : ℝ, exactAlphaU m_u m_d x - linAlphaU m_u m_d x =
        -(exactAlphaU m_d m_u x - linAlphaU m_d m_u x) := by
      intro x
      have h1 := (exactAlpha_basic m_u m_d x).1
      have h2 := (exactAlpha_basic m_u m_d x).2.1
      have h3 : linAlphaU m_u m_d x + linAlphaU m_d m_u x = x := by
        unfold linAlphaU; rw [add_comm m_d m_u]; field_simp; ring
      linarith
    dsimp only
    rw [hneg_fn a, hneg_fn b]
    linarith [hmono_gen hmd hmu hlt ha hb hab]
  have heq_case : m_u = m_d → ∀ αbar : ℝ, exactAlphaU m_u m_d αbar = linAlphaU m_u m_d αbar := by
    rintro rfl αbar
    rw [(exactAlpha_basic m_u m_u αbar).2.2.2]
    unfold linAlphaU
    have h2 : m_u + m_u ≠ 0 := by linarith
    field_simp
    ring
  refine ⟨heq_case, hmono, hanti, ?_⟩
  intro hne αbar hα
  have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  constructor
  · intro heq
    by_contra hα0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases lt_or_gt_of_ne hα0 with hneg | hpos
      · have := hmono hlt hα h0_mem hneg; linarith
      · have := hmono hlt h0_mem hα hpos; linarith
    · rcases lt_or_gt_of_ne hα0 with hneg | hpos
      · have := hanti hgt hα h0_mem hneg; linarith
      · have := hanti hgt h0_mem hα hpos; linarith
  · rintro rfl
    simp [exactAlphaU, linAlphaU]

/-- Strict ordering of allocations and non-vanishing of the `#EQ-105` nonlinear residual on
`αbar ∈ (0, π)` when `0 < m_d < m_u` (and non-vanishing for all `m_u ≠ m_d` on `(-π, π) \ {0}`):
- When `0 < m_d < m_u` and `αbar ∈ (0, π)`:
  `0 < exactAlphaU < linAlphaU < αbar / 2 < linAlphaD < exactAlphaD < αbar`, and
  `0 < isovectorSinResidual m_u m_d (linAlphaU m_u m_d αbar) (linAlphaD m_u m_d αbar)`.
- For any `m_u, m_d > 0` with `m_u ≠ m_d` and `αbar ∈ (-π, π) \ {0}`:
  `isovectorSinResidual m_u m_d (linAlphaU m_u m_d αbar) (linAlphaD m_u m_d αbar) ≠ 0`. -/
theorem exactAlpha_strict_order_pos {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d) :
    (m_d < m_u → ∀ {αbar : ℝ}, αbar ∈ Ioo 0 Real.pi →
      0 < exactAlphaU m_u m_d αbar ∧
      exactAlphaU m_u m_d αbar < linAlphaU m_u m_d αbar ∧
      linAlphaU m_u m_d αbar < αbar / 2 ∧
      αbar / 2 < linAlphaD m_u m_d αbar ∧
      linAlphaD m_u m_d αbar < exactAlphaD m_u m_d αbar ∧
      exactAlphaD m_u m_d αbar < αbar ∧
      0 < isovectorSinResidual m_u m_d (linAlphaU m_u m_d αbar) (linAlphaD m_u m_d αbar)) ∧
    (m_u ≠ m_d → ∀ {αbar : ℝ}, αbar ∈ Ioo (-Real.pi) Real.pi → αbar ≠ 0 →
      isovectorSinResidual m_u m_d (linAlphaU m_u m_d αbar) (linAlphaD m_u m_d αbar) ≠ 0) := by
  have hsum_pos : 0 < m_u + m_d := by linarith
  have hsum_ne : m_u + m_d ≠ 0 := hsum_pos.ne'
  have hord := exactAlpha_eq_linAlpha_iff_on_Ioo hmu hmd
  have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
  have hpos_branch : m_d < m_u → ∀ {αbar : ℝ}, αbar ∈ Ioo 0 Real.pi →
      0 < exactAlphaU m_u m_d αbar ∧
      exactAlphaU m_u m_d αbar < linAlphaU m_u m_d αbar ∧
      linAlphaU m_u m_d αbar < αbar / 2 ∧
      αbar / 2 < linAlphaD m_u m_d αbar ∧
      linAlphaD m_u m_d αbar < exactAlphaD m_u m_d αbar ∧
      exactAlphaD m_u m_d αbar < αbar ∧
      0 < isovectorSinResidual m_u m_d (linAlphaU m_u m_d αbar) (linAlphaD m_u m_d αbar) := by
    intro hlt αbar hα
    have hα_ioo : αbar ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    have hanti := hord.2.2.1 hlt h0_mem hα_ioo hα.1
    have h0val : exactAlphaU m_u m_d 0 - linAlphaU m_u m_d 0 = 0 := by
      simp [exactAlphaU, linAlphaU]
    have h1 : exactAlphaU m_u m_d αbar < linAlphaU m_u m_d αbar := by linarith
    have h2 : linAlphaU m_u m_d αbar < αbar / 2 := by
      unfold linAlphaU
      rw [div_lt_div_iff₀ hsum_pos two_pos]
      nlinarith [hα.1]
    have hlin_sum : linAlphaU m_u m_d αbar + linAlphaD m_u m_d αbar = αbar :=
      (linAlpha_eq106_coeffs hsum_ne αbar).1
    have hex_sum : exactAlphaU m_u m_d αbar + exactAlphaD m_u m_d αbar = αbar :=
      (exactAlpha_basic m_u m_d αbar).1
    have h3 : αbar / 2 < linAlphaD m_u m_d αbar := by linarith
    have h4 : linAlphaD m_u m_d αbar < exactAlphaD m_u m_d αbar := by linarith
    -- Show 0 < exactAlphaU: lam = (m_d - m_u)/(m_u + m_d) ∈ (-1, 0), so -tan(αbar/2) < lam * tan(αbar/2),
    -- hence -(αbar/2) = arctan(-tan(αbar/2)) < arctan(lam * tan(αbar/2)).
    have ht_pos : 0 < αbar / 2 := by linarith [hα.1]
    have ht_lt : αbar / 2 < Real.pi / 2 := by linarith [hα.2]
    have htan_pos : 0 < Real.tan (αbar / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two ht_pos ht_lt
    have hlam_gt : -1 < massAsymmetry m_u m_d := by
      unfold massAsymmetry
      rw [lt_div_iff₀ hsum_pos]
      linarith
    have htan_lt : -Real.tan (αbar / 2) < massAsymmetry m_u m_d * Real.tan (αbar / 2) := by
      nlinarith
    have harc_gt : -(αbar / 2) < Real.arctan (massAsymmetry m_u m_d * Real.tan (αbar / 2)) := by
      have hleft : -(αbar / 2) = Real.arctan (-Real.tan (αbar / 2)) := by
        rw [Real.arctan_neg, Real.arctan_tan (by linarith) ht_lt]
      rw [hleft]
      exact Real.arctan_strictMono htan_lt
    have h0_lt : 0 < exactAlphaU m_u m_d αbar := by unfold exactAlphaU; linarith
    have h5 : exactAlphaD m_u m_d αbar < αbar := by linarith
    have hR_pos : 0 < vacuumRadius m_u m_d αbar := vacuumRadius_pos_of_mem_Ioo hmu hmd hα_ioo
    have hres_pos : 0 < isovectorSinResidual m_u m_d (linAlphaU m_u m_d αbar) (linAlphaD m_u m_d αbar) := by
      have hd_eq : linAlphaD m_u m_d αbar = αbar - linAlphaU m_u m_d αbar := by linarith
      rw [hd_eq, (exactAlpha_shift_identities hmu hmd hα_ioo (linAlphaU m_u m_d αbar)).1]
      apply mul_pos hR_pos
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.2])
    exact ⟨h0_lt, h1, h2, h3, h4, h5, hres_pos⟩
  refine ⟨hpos_branch, ?_⟩
  intro hne αbar hα hα0
  have hR_pos : 0 < vacuumRadius m_u m_d αbar := vacuumRadius_pos_of_mem_Ioo hmu hmd hα
  have hlin_sum : linAlphaU m_u m_d αbar + linAlphaD m_u m_d αbar = αbar :=
    (linAlpha_eq106_coeffs hsum_ne αbar).1
  have hd_eq : linAlphaD m_u m_d αbar = αbar - linAlphaU m_u m_d αbar := by linarith
  rw [hd_eq, (exactAlpha_shift_identities hmu hmd hα (linAlphaU m_u m_d αbar)).1]
  have hlin_abs : |linAlphaU m_u m_d αbar| < Real.pi := by
    unfold linAlphaU
    rw [abs_div, abs_mul, abs_of_pos hmd, abs_of_pos hsum_pos, div_lt_iff₀ hsum_pos]
    have hα_abs : |αbar| < Real.pi := abs_lt.mpr hα
    nlinarith [abs_nonneg αbar, Real.pi_pos]
  have hdiff_ne : linAlphaU m_u m_d αbar - exactAlphaU m_u m_d αbar ≠ 0 := by
    intro h0
    exact hα0 ((hord.2.2.2 hne hα).mp (by linarith))
  have hsc := sin_cos_exactAlpha hmu hmd hα
  -- Also |linAlphaU - exactAlphaU| < π because both have the same sign as αbar and lie in (-π, π)
  -- More directly: for αbar > 0 both lie in (0, αbar) ⊆ (0, π), so |diff| < π; for αbar < 0 both lie in (-π, 0).
  have hsame_sign_bound : |linAlphaU m_u m_d αbar - exactAlphaU m_u m_d αbar| < Real.pi := by
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · have hlin_neg : linAlphaU m_u m_d αbar ∈ Ioo (-Real.pi) 0 := by
        refine ⟨(abs_lt.mp hlin_abs).1, ?_⟩
        unfold linAlphaU; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hmd hneg) hsum_pos
      have hex_neg : exactAlphaU m_u m_d αbar ∈ Ioo (-Real.pi) 0 := by
        refine ⟨hsc.1.1, ?_⟩
        have hpos' : (-αbar) ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith [hα.1]⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · -- m_u < m_d: exactAlphaU m_u m_d (-αbar) = exactAlphaD m_d m_u (-αbar) > 0
          have hsw := (exactAlpha_basic m_d m_u (-αbar)).2.1
          have hpos_val : 0 < exactAlphaU m_u m_d (-αbar) := by
            have hlt' : m_u < m_d := hlt
            -- Using symmetry: exactAlphaD m_d m_u (-αbar) > (-αbar)/2 > 0
            have hord' := exactAlpha_eq_linAlpha_iff_on_Ioo hmd hmu
            have h0_mem' : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := h0_mem
            have hmem' : (-αbar) ∈ Ioo (-Real.pi) Real.pi := ⟨by linarith [hpos'.1, Real.pi_pos], hpos'.2⟩
            have hlinD : (-αbar) / 2 < linAlphaD m_d m_u (-αbar) := by
              unfold linAlphaD; rw [div_lt_div_iff₀ two_pos (by linarith)]; nlinarith [hpos'.1]
            have hanti' := hord'.2.2.1 hlt' h0_mem' hmem' hpos'.1
            have h0v : exactAlphaU m_d m_u 0 - linAlphaU m_d m_u 0 = 0 := by simp [exactAlphaU, linAlphaU]
            have hls : linAlphaU m_d m_u (-αbar) + linAlphaD m_d m_u (-αbar) = -αbar :=
              (linAlpha_eq106_coeffs (by linarith) (-αbar)).1
            have hes : exactAlphaU m_d m_u (-αbar) + exactAlphaD m_d m_u (-αbar) = -αbar :=
              (exactAlpha_basic m_d m_u (-αbar)).1
            linarith
          have hodd := (exactAlpha_basic m_u m_d αbar).2.2.1
          linarith
        · have hpos_val := (hpos_branch hgt hpos').1
          have hodd := (exactAlpha_basic m_u m_d αbar).2.2.1
          linarith
      exact abs_lt.mpr ⟨by linarith [hlin_neg.1, hex_neg.2], by linarith [hlin_neg.2, hex_neg.1]⟩
    · have hlin_pos : linAlphaU m_u m_d αbar ∈ Ioo 0 Real.pi := by
        refine ⟨?_, (abs_lt.mp hlin_abs).2⟩
        unfold linAlphaU; exact div_pos (mul_pos hmd hpos) hsum_pos
      have hex_pos : exactAlphaU m_u m_d αbar ∈ Ioo 0 Real.pi := by
        refine ⟨?_, hsc.1.2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hmono := hord.2.1 hlt h0_mem hα hpos
          have h0v : exactAlphaU m_u m_d 0 - linAlphaU m_u m_d 0 = 0 := by simp [exactAlphaU, linAlphaU]
          linarith [hlin_pos.1]
        · exact (hpos_branch hgt ⟨hpos, hα.2⟩).1
      exact abs_lt.mpr ⟨by linarith [hlin_pos.1, hex_pos.2], by linarith [hlin_pos.2, hex_pos.1]⟩
  have hsin_ne : Real.sin (linAlphaU m_u m_d αbar - exactAlphaU m_u m_d αbar) ≠ 0 := by
    rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
    · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg (abs_lt.mp hsame_sign_bound).1).ne
    · exact (Real.sin_pos_of_pos_of_lt_pi hpos (abs_lt.mp hsame_sign_bound).2).ne'
  exact mul_ne_zero hR_pos.ne' hsin_ne

/-- Cauchy-MVT cubic L'Hôpital helper: if `f 0 = 0`, `f` has derivative `f'` on `(-r, r)` (`r > 0`),
and `f'(x) / (3 x²) → L` as `x → 0` (`𝓝[≠] 0`), then `f(x) / x³ → L` as `x → 0` (`𝓝[≠] 0`). -/
lemma tendsto_div_cube_of_hasDerivAt {f f' : ℝ → ℝ} {r L : ℝ} (hr : 0 < r)
    (hf0 : f 0 = 0) (hderiv : ∀ x ∈ Ioo (-r) r, HasDerivAt f (f' x) x)
    (hlim : Tendsto (fun x : ℝ => f' x / (3 * x ^ 2)) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun x : ℝ => f x / x ^ 3) (𝓝[≠] 0) (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hlim ⊢
  intro ε hε
  have hev := hlim ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev ⊢
  obtain ⟨δ, hδ, hδ_prop⟩ := hev
  refine ⟨min δ r, lt_min hδ hr, fun x hx hx0 => ?_⟩
  have hx_lt_δ : |x| < δ := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_left δ r)
  have hx_lt_r : |x| < r := by
    simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_right δ r)
  have hgderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t ^ 3) (3 * y ^ 2) y := by
    intro y; simpa using hasDerivAt_pow 3 y
  rcases lt_or_gt_of_ne hx0 with hneg | hpos
  · have hsub : Icc x 0 ⊆ Ioo (-r) r := fun y hy =>
      ⟨lt_of_lt_of_le (abs_lt.mp hx_lt_r).1 hy.1, lt_of_le_of_lt hy.2 hr⟩
    obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hneg
      (fun y hy => (hderiv y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy => hderiv y (hsub ⟨hy.1.le, hy.2.le⟩))
      (g := fun t : ℝ => t ^ 3) (g' := fun t : ℝ => 3 * t ^ 2)
      (fun y _ => (hgderiv y).continuousAt.continuousWithinAt)
      (fun y _ => hgderiv y)
    have hc_ne : c ≠ 0 := hc.2.ne
    have hxeq : f x / x ^ 3 = f' c / (3 * c ^ 2) := by
      rw [hf0] at hrat
      have h3c : 3 * c ^ 2 ≠ 0 := by positivity
      have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
      rw [div_eq_div_iff hx3 h3c]
      linear_combination hrat
    rw [hxeq]
    apply hδ_prop
    · rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]
      linarith [abs_lt.mp hx_lt_δ, hc.1]
    · exact hc_ne
  · have hsub : Icc 0 x ⊆ Ioo (-r) r := fun y hy =>
      ⟨lt_of_lt_of_le (neg_lt_zero.mpr hr) hy.1, lt_of_le_of_lt hy.2 (abs_lt.mp hx_lt_r).2⟩
    obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hpos
      (fun y hy => (hderiv y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy => hderiv y (hsub ⟨hy.1.le, hy.2.le⟩))
      (g := fun t : ℝ => t ^ 3) (g' := fun t : ℝ => 3 * t ^ 2)
      (fun y _ => (hgderiv y).continuousAt.continuousWithinAt)
      (fun y _ => hgderiv y)
    have hc_ne : c ≠ 0 := hc.1.ne'
    have hxeq : f x / x ^ 3 = f' c / (3 * c ^ 2) := by
      rw [hf0] at hrat
      have h3c : 3 * c ^ 2 ≠ 0 := by positivity
      have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
      rw [div_eq_div_iff hx3 h3c]
      linear_combination -hrat
    rw [hxeq]
    apply hδ_prop
    · rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
      linarith [abs_lt.mp hx_lt_δ, hc.2]
    · exact hc_ne

/-- Helper: nonzero scaling preserves the punctured neighborhood filter `𝓝[≠] 0`. -/
lemma tendsto_const_mul_nhdsNE {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => c * x) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa using ((continuous_const_mul c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero hc hx

/-- Elementary cubic Taylor limit `(sin x - x) / x³ → -1 / 6` as `x → 0` (`𝓝[≠] 0`). -/
lemma tendsto_sin_sub_id_div_cube :
    Tendsto (fun x : ℝ => (Real.sin x - x) / x ^ 3) (𝓝[≠] 0) (𝓝 (-(1 / 6))) := by
  apply tendsto_div_cube_of_hasDerivAt (r := 1) one_pos (by simp)
    (f' := fun x => Real.cos x - 1)
    (fun x _ => (Real.hasDerivAt_sin x).sub (hasDerivAt_id x))
  have hsin_slope : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simp only [Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul] at h
    refine h.congr' (Eventually.of_forall fun u => by ring)
  have hhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa [div_eq_inv_mul] using tendsto_const_mul_nhdsNE (c := (2 : ℝ)⁻¹) (by norm_num)
  have hsq : Tendsto (fun x : ℝ => (-(1 / 6 : ℝ)) * (Real.sin (x / 2) / (x / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 (-(1 / 6))) := by
    simpa using ((hsin_slope.comp hhalf).pow 2).const_mul (-(1 / 6 : ℝ))
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hcos : Real.cos x - 1 = -2 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (x / 2)
    have h2 := Real.cos_sq_add_sin_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith
  rw [hcos]
  field_simp
  ring

/-- Exact `O(αbar³)` deviation of the exact nonlinear allocation `exactAlphaU` from `#EQ-105`
(`linAlphaU`) as `αbar → 0` (`𝓝[≠] 0`), for all `m_u, m_d > 0`:
`(exactAlphaU m_u m_d αbar - linAlphaU m_u m_d αbar) / αbar³ → m_u m_d (m_d - m_u) / (6 (m_u + m_d)³)`. -/
theorem tendsto_exactAlphaU_sub_linAlphaU_div_cube {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d) :
    Tendsto (fun αbar : ℝ => (exactAlphaU m_u m_d αbar - linAlphaU m_u m_d αbar) / αbar ^ 3)
      (𝓝[≠] 0) (𝓝 (m_u * m_d * (m_d - m_u) / (6 * (m_u + m_d) ^ 3))) := by
  have hsum_pos : 0 < m_u + m_d := by linarith
  have hsum_ne : m_u + m_d ≠ 0 := hsum_pos.ne'
  set lam := massAsymmetry m_u m_d
  have hcoeff : lam * (1 - lam ^ 2) / 24 = m_u * m_d * (m_d - m_u) / (6 * (m_u + m_d) ^ 3) := by
    unfold lam massAsymmetry
    field_simp
    ring
  rw [← hcoeff]
  apply tendsto_div_cube_of_hasDerivAt (r := Real.pi) Real.pi_pos
    (by simp [exactAlphaU, linAlphaU])
    (fun x hx => hasDerivAt_exactAlphaU_sub_linAlphaU hsum_ne hx)
  have htan_slope : Tendsto (fun u : ℝ => Real.tan u / u) (𝓝[≠] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_tan (by simp : Real.cos 0 ≠ 0)).tendsto_slope_zero
    simp only [Real.tan_zero, sub_zero, Real.cos_zero, one_pow, div_one, smul_eq_mul] at h
    refine h.congr' (Eventually.of_forall fun u => by ring)
  have hhalf : Tendsto (fun x : ℝ => x / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    simpa [div_eq_inv_mul] using tendsto_const_mul_nhdsNE (c := (2 : ℝ)⁻¹) (by norm_num)
  have htan0 : Tendsto (fun x : ℝ => Real.tan (x / 2)) (𝓝[≠] 0) (𝓝 0) := by
    have hcont : ContinuousAt Real.tan 0 := (Real.hasDerivAt_tan (by simp)).continuousAt
    have h : Tendsto (Real.tan ∘ fun x : ℝ => x / 2) (𝓝[≠] 0) (𝓝 (Real.tan 0)) :=
      hcont.tendsto.comp (hhalf.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def, Real.tan_zero] using h
  have hnum : Tendsto (fun x : ℝ => (lam * (1 - lam ^ 2) / 24) * (Real.tan (x / 2) / (x / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 (lam * (1 - lam ^ 2) / 24)) := by
    simpa using ((htan_slope.comp hhalf).pow 2).const_mul (lam * (1 - lam ^ 2) / 24)
  have hden : Tendsto (fun x : ℝ => 1 + lam ^ 2 * Real.tan (x / 2) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
    simpa using ((htan0.pow 2).const_mul (lam ^ 2)).const_add 1
  have hquot : Tendsto (fun x : ℝ =>
      ((lam * (1 - lam ^ 2) / 24) * (Real.tan (x / 2) / (x / 2)) ^ 2) /
        (1 + lam ^ 2 * Real.tan (x / 2) ^ 2)) (𝓝[≠] 0) (𝓝 (lam * (1 - lam ^ 2) / 24)) := by
    have hd := hnum.div hden one_ne_zero
    rw [div_one] at hd
    exact hd
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hden_ne : 1 + lam ^ 2 * Real.tan (x / 2) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Exact `O(αbar³)` nonlinear isovector residual of the linearized `#EQ-105` phases:
for all `m_u, m_d > 0`,
`isovectorSinResidual m_u m_d (linAlphaU m_u m_d αbar) (linAlphaD m_u m_d αbar) / αbar³
  → m_u m_d (m_u - m_d) / (6 (m_u + m_d)²)` as `αbar → 0` (`𝓝[≠] 0`). -/
theorem tendsto_linAlpha_isovectorSinResidual_div_cube {m_u m_d : ℝ}
    (hmu : 0 < m_u) (hmd : 0 < m_d) :
    Tendsto (fun αbar : ℝ =>
        isovectorSinResidual m_u m_d (linAlphaU m_u m_d αbar) (linAlphaD m_u m_d αbar) / αbar ^ 3)
      (𝓝[≠] 0) (𝓝 (m_u * m_d * (m_u - m_d) / (6 * (m_u + m_d) ^ 2))) := by
  have hsum_pos : 0 < m_u + m_d := by linarith
  have hsum_ne : m_u + m_d ≠ 0 := hsum_pos.ne'
  set cu := m_d / (m_u + m_d)
  set cd := m_u / (m_u + m_d)
  have hcu_ne : cu ≠ 0 := div_ne_zero hmd.ne' hsum_ne
  have hcd_ne : cd ≠ 0 := div_ne_zero hmu.ne' hsum_ne
  have hu : Tendsto (fun αbar : ℝ => m_u * cu ^ 3 * ((Real.sin (cu * αbar) - cu * αbar) / (cu * αbar) ^ 3))
      (𝓝[≠] 0) (𝓝 (m_u * cu ^ 3 * (-(1 / 6)))) :=
    (tendsto_sin_sub_id_div_cube.comp (tendsto_const_mul_nhdsNE hcu_ne)).const_mul (m_u * cu ^ 3)
  have hd : Tendsto (fun αbar : ℝ => m_d * cd ^ 3 * ((Real.sin (cd * αbar) - cd * αbar) / (cd * αbar) ^ 3))
      (𝓝[≠] 0) (𝓝 (m_d * cd ^ 3 * (-(1 / 6)))) :=
    (tendsto_sin_sub_id_div_cube.comp (tendsto_const_mul_nhdsNE hcd_ne)).const_mul (m_d * cd ^ 3)
  have hlim_eq : m_u * cu ^ 3 * (-(1 / 6)) - m_d * cd ^ 3 * (-(1 / 6)) =
      m_u * m_d * (m_u - m_d) / (6 * (m_u + m_d) ^ 2) := by
    unfold cu cd; field_simp; ring
  rw [← hlim_eq]
  refine (hu.sub hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with αbar hα0
  have hlin_u : linAlphaU m_u m_d αbar = cu * αbar := by unfold linAlphaU cu; ring
  have hlin_d : linAlphaD m_u m_d αbar = cd * αbar := by unfold linAlphaD cd; ring
  have hcancel : m_u * (cu * αbar) - m_d * (cd * αbar) = 0 := by unfold cu cd; field_simp; ring
  unfold isovectorSinResidual
  rw [hlin_u, hlin_d]
  have hα3 : αbar ^ 3 ≠ 0 := pow_ne_zero 3 hα0
  have hcu3 : cu ^ 3 ≠ 0 := pow_ne_zero 3 hcu_ne
  have hcd3 : cd ^ 3 ≠ 0 := pow_ne_zero 3 hcd_ne
  have hrew : m_u * cu ^ 3 * ((Real.sin (cu * αbar) - cu * αbar) / (cu * αbar) ^ 3) -
      m_d * cd ^ 3 * ((Real.sin (cd * αbar) - cd * αbar) / (cd * αbar) ^ 3) =
      (m_u * (Real.sin (cu * αbar) - cu * αbar) - m_d * (Real.sin (cd * αbar) - cd * αbar)) /
        αbar ^ 3 := by
    field_simp
  rw [hrew]
  congr 1
  linarith

/-- Exact `O(αbar³)` deviation of the nonlinear isoscalar coefficient `exactIsoscalarCoeff` from
the `#EQ-106` linear coefficient `reducedMass m_u m_d * αbar`:
for all `m_u, m_d > 0`,
`(exactIsoscalarCoeff m_u m_d αbar - reducedMass m_u m_d * αbar) / αbar³
  → -m_u m_d (m_u² - m_u m_d + m_d²) / (6 (m_u + m_d)³)` as `αbar → 0` (`𝓝[≠] 0`),
and this leading cubic coefficient is strictly negative. -/
theorem tendsto_exactIsoscalarCoeff_sub_linear_div_cube {m_u m_d : ℝ}
    (hmu : 0 < m_u) (hmd : 0 < m_d) :
    Tendsto (fun αbar : ℝ =>
        (exactIsoscalarCoeff m_u m_d αbar - reducedMass m_u m_d * αbar) / αbar ^ 3)
      (𝓝[≠] 0) (𝓝 (-(m_u * m_d * (m_u ^ 2 - m_u * m_d + m_d ^ 2)) / (6 * (m_u + m_d) ^ 3))) ∧
    -(m_u * m_d * (m_u ^ 2 - m_u * m_d + m_d ^ 2)) / (6 * (m_u + m_d) ^ 3) < 0 := by
  have hneg_coeff : -(m_u * m_d * (m_u ^ 2 - m_u * m_d + m_d ^ 2)) / (6 * (m_u + m_d) ^ 3) < 0 := by
    have hq : 0 < m_u ^ 2 - m_u * m_d + m_d ^ 2 := by nlinarith [sq_nonneg (m_u - m_d), mul_pos hmu hmd]
    have hden : 0 < 6 * (m_u + m_d) ^ 3 := by positivity
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (mul_pos hmu hmd) hq)) hden
  refine ⟨?_, hneg_coeff⟩
  have hsum_pos : 0 < m_u + m_d := by linarith
  have hsum_ne : m_u + m_d ≠ 0 := hsum_pos.ne'
  have hdev := tendsto_exactAlphaU_sub_linAlphaU_div_cube hmu hmd
  -- exactAlphaU αbar / αbar → m_d / (m_u + m_d) as αbar → 0 (𝓝[≠] 0)
  have hrat : Tendsto (fun αbar : ℝ => exactAlphaU m_u m_d αbar / αbar)
      (𝓝[≠] 0) (𝓝 (m_d / (m_u + m_d))) := by
    have hmul0 : Tendsto (fun αbar : ℝ =>
        ((exactAlphaU m_u m_d αbar - linAlphaU m_u m_d αbar) / αbar ^ 3) * αbar ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      have hsq0 : Tendsto (fun αbar : ℝ => αbar ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using hdev.mul hsq0
    have hadd := hmul0.add (tendsto_const_nhds (x := m_d / (m_u + m_d)))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with αbar hα0
    have hαne : αbar ≠ 0 := hα0
    unfold linAlphaU
    field_simp
    ring
  -- exactAlphaU → 0 (𝓝[≠] 0) on a punctured neighborhood
  have hex_nhdsNE : Tendsto (exactAlphaU m_u m_d) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hmul : Tendsto (fun αbar : ℝ => (exactAlphaU m_u m_d αbar / αbar) * αbar)
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using hrat.mul (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with αbar hα0
      exact div_mul_cancel₀ _ hα0
    · have hpos_ratio : 0 < m_d / (m_u + m_d) := div_pos hmd hsum_pos
      have hev := (hrat.eventually (Ioi_mem_nhds hpos_ratio))
      filter_upwards [hev, self_mem_nhdsWithin] with αbar hgt hα0
      intro h0
      rw [h0, zero_div] at hgt
      exact lt_irrefl 0 hgt
  have hterm1 : Tendsto (fun αbar : ℝ =>
      m_u * ((Real.sin (exactAlphaU m_u m_d αbar) - exactAlphaU m_u m_d αbar) /
          exactAlphaU m_u m_d αbar ^ 3) * (exactAlphaU m_u m_d αbar / αbar) ^ 3)
      (𝓝[≠] 0) (𝓝 (m_u * (-(1 / 6)) * (m_d / (m_u + m_d)) ^ 3)) :=
    ((tendsto_sin_sub_id_div_cube.comp hex_nhdsNE).const_mul m_u).mul (hrat.pow 3)
  have hterm2 : Tendsto (fun αbar : ℝ =>
      m_u * ((exactAlphaU m_u m_d αbar - linAlphaU m_u m_d αbar) / αbar ^ 3))
      (𝓝[≠] 0) (𝓝 (m_u * (m_u * m_d * (m_d - m_u) / (6 * (m_u + m_d) ^ 3)))) :=
    hdev.const_mul m_u
  have hsum_lim : m_u * (-(1 / 6)) * (m_d / (m_u + m_d)) ^ 3 +
      m_u * (m_u * m_d * (m_d - m_u) / (6 * (m_u + m_d) ^ 3)) =
      -(m_u * m_d * (m_u ^ 2 - m_u * m_d + m_d ^ 2)) / (6 * (m_u + m_d) ^ 3) := by
    field_simp; ring
  rw [← hsum_lim]
  refine (hterm1.add hterm2).congr' ?_
  have hev_ioo : ∀ᶠ αbar in 𝓝[≠] (0 : ℝ), αbar ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  have hev_ex_ne : ∀ᶠ αbar in 𝓝[≠] (0 : ℝ), exactAlphaU m_u m_d αbar ≠ 0 :=
    hex_nhdsNE.eventually self_mem_nhdsWithin
  filter_upwards [hev_ioo, hev_ex_ne, self_mem_nhdsWithin] with αbar hα hex_ne hα0
  have hcoeff_eq : exactIsoscalarCoeff m_u m_d αbar = m_u * Real.sin (exactAlphaU m_u m_d αbar) :=
    (sin_cos_exactAlpha hmu hmd hα).2.2.2.2.2.2.2.1.symm
  have hlin_eq : reducedMass m_u m_d * αbar = m_u * linAlphaU m_u m_d αbar :=
    (linAlpha_eq106_coeffs hsum_ne αbar).2.1.symm
  rw [hcoeff_eq, hlin_eq]
  have hα3 : αbar ^ 3 ≠ 0 := pow_ne_zero 3 hα0
  have hex3 : exactAlphaU m_u m_d αbar ^ 3 ≠ 0 := pow_ne_zero 3 hex_ne
  field_simp
  ring

/-- Nonlinear isoscalar coefficient obtained by inserting the `#EQ-105` linear phases directly into
the exact sine perturbation: `((m_u sin(linAlphaU) + m_d sin(linAlphaD)) / 2)`. -/
def linNLIsoscalar (m_u m_d αbar : ℝ) : ℝ :=
  isoscalarCoeff (m_u * Real.sin (linAlphaU m_u m_d αbar))
    (m_d * Real.sin (linAlphaD m_u m_d αbar))

/-- Exact `O(αbar³)` difference between `linNLIsoscalar` and `exactIsoscalarCoeff` as
`αbar → 0` (`𝓝[≠] 0`):
`(linNLIsoscalar m_u m_d αbar - exactIsoscalarCoeff m_u m_d αbar) / αbar³
  → m_u m_d (m_u - m_d)² / (12 (m_u + m_d)³)` for all `m_u, m_d > 0`. -/
theorem tendsto_linNLIsoscalar_sub_exact_div_cube {m_u m_d : ℝ}
    (hmu : 0 < m_u) (hmd : 0 < m_d) :
    Tendsto (fun αbar : ℝ =>
        (linNLIsoscalar m_u m_d αbar - exactIsoscalarCoeff m_u m_d αbar) / αbar ^ 3)
      (𝓝[≠] 0) (𝓝 (m_u * m_d * (m_u - m_d) ^ 2 / (12 * (m_u + m_d) ^ 3))) := by
  have hsum_pos : 0 < m_u + m_d := by linarith
  have hsum_ne : m_u + m_d ≠ 0 := hsum_pos.ne'
  set cu := m_d / (m_u + m_d)
  set cd := m_u / (m_u + m_d)
  have hcu_ne : cu ≠ 0 := div_ne_zero hmd.ne' hsum_ne
  have hcd_ne : cd ≠ 0 := div_ne_zero hmu.ne' hsum_ne
  have hu : Tendsto (fun αbar : ℝ => m_u * cu ^ 3 * ((Real.sin (cu * αbar) - cu * αbar) / (cu * αbar) ^ 3))
      (𝓝[≠] 0) (𝓝 (m_u * cu ^ 3 * (-(1 / 6)))) :=
    (tendsto_sin_sub_id_div_cube.comp (tendsto_const_mul_nhdsNE hcu_ne)).const_mul (m_u * cu ^ 3)
  have hd : Tendsto (fun αbar : ℝ => m_d * cd ^ 3 * ((Real.sin (cd * αbar) - cd * αbar) / (cd * αbar) ^ 3))
      (𝓝[≠] 0) (𝓝 (m_d * cd ^ 3 * (-(1 / 6)))) :=
    (tendsto_sin_sub_id_div_cube.comp (tendsto_const_mul_nhdsNE hcd_ne)).const_mul (m_d * cd ^ 3)
  have hlin_nl : Tendsto (fun αbar : ℝ =>
      (linNLIsoscalar m_u m_d αbar - reducedMass m_u m_d * αbar) / αbar ^ 3)
      (𝓝[≠] 0) (𝓝 ((m_u * cu ^ 3 * (-(1 / 6)) + m_d * cd ^ 3 * (-(1 / 6))) / 2)) := by
    refine ((hu.add hd).div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with αbar hα0
    have hlin_u : linAlphaU m_u m_d αbar = cu * αbar := by unfold linAlphaU cu; ring
    have hlin_d : linAlphaD m_u m_d αbar = cd * αbar := by unfold linAlphaD cd; ring
    have havg : (m_u * (cu * αbar) + m_d * (cd * αbar)) / 2 = reducedMass m_u m_d * αbar := by
      unfold cu cd reducedMass; field_simp; ring
    unfold linNLIsoscalar isoscalarCoeff
    rw [hlin_u, hlin_d, ← havg]
    have hα3 : αbar ^ 3 ≠ 0 := pow_ne_zero 3 hα0
    have hcu3 : cu ^ 3 ≠ 0 := pow_ne_zero 3 hcu_ne
    have hcd3 : cd ^ 3 ≠ 0 := pow_ne_zero 3 hcd_ne
    field_simp
    ring
  have hex := (tendsto_exactIsoscalarCoeff_sub_linear_div_cube hmu hmd).1
  have hlim_eq : (m_u * cu ^ 3 * (-(1 / 6)) + m_d * cd ^ 3 * (-(1 / 6))) / 2 -
      -(m_u * m_d * (m_u ^ 2 - m_u * m_d + m_d ^ 2)) / (6 * (m_u + m_d) ^ 3) =
      m_u * m_d * (m_u - m_d) ^ 2 / (12 * (m_u + m_d) ^ 3) := by
    unfold cu cd; field_simp; ring
  rw [← hlim_eq]
  refine (hlin_nl.sub hex).congr' (Eventually.of_forall fun αbar => by ring)

/-- Global inequality chain for `exactIsoscalarCoeff` (`m_u, m_d > 0`, `R = vacuumRadius m_u m_d αbar > 0`):
1. `reducedMass m_u m_d * |sin αbar| ≤ |exactIsoscalarCoeff m_u m_d αbar|`,
2. `|exactIsoscalarCoeff m_u m_d αbar| ≤ 2 * reducedMass m_u m_d * |sin (αbar / 2)|`,
3. `2 * reducedMass m_u m_d * |sin (αbar / 2)| ≤ reducedMass m_u m_d * |αbar|`,
4. `2 * reducedMass m_u m_d * |sin (αbar / 2)| ≤ ((m_u + m_d) / 2) * |sin (αbar / 2)|`,
5. `|exactIsoscalarCoeff m_u m_d αbar| ≤ min m_u m_d`. -/
theorem exactIsoscalarCoeff_global_bounds {m_u m_d : ℝ} (hmu : 0 < m_u) (hmd : 0 < m_d)
    {αbar : ℝ} (hR : 0 < vacuumRadius m_u m_d αbar) :
    reducedMass m_u m_d * |Real.sin αbar| ≤ |exactIsoscalarCoeff m_u m_d αbar| ∧
    |exactIsoscalarCoeff m_u m_d αbar| ≤ 2 * reducedMass m_u m_d * |Real.sin (αbar / 2)| ∧
    2 * reducedMass m_u m_d * |Real.sin (αbar / 2)| ≤ reducedMass m_u m_d * |αbar| ∧
    2 * reducedMass m_u m_d * |Real.sin (αbar / 2)| ≤ ((m_u + m_d) / 2) * |Real.sin (αbar / 2)| ∧
    |exactIsoscalarCoeff m_u m_d αbar| ≤ min m_u m_d := by
  set R := vacuumRadius m_u m_d αbar
  have hsum_pos : 0 < m_u + m_d := by linarith
  have hRsq : R ^ 2 = m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos αbar :=
    Real.sq_sqrt (vacuumRadius_sq_nonneg hmu.le hmd.le αbar)
  have hR_le : R ≤ m_u + m_d := by
    have : R ^ 2 ≤ (m_u + m_d) ^ 2 := by nlinarith [Real.cos_le_one αbar, mul_pos hmu hmd]
    nlinarith [sq_nonneg (m_u + m_d - R)]
  have hcos_half_le : (m_u + m_d) * |Real.cos (αbar / 2)| ≤ R := by
    have hcos2 : Real.cos αbar = 2 * Real.cos (αbar / 2) ^ 2 - 1 := by
      have := Real.cos_two_mul (αbar / 2)
      rwa [show 2 * (αbar / 2) = αbar by ring] at this
    have hsq : ((m_u + m_d) * |Real.cos (αbar / 2)|) ^ 2 ≤ R ^ 2 := by
      rw [mul_pow, sq_abs, hRsq, hcos2]
      have h1 : m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * (2 * Real.cos (αbar / 2) ^ 2 - 1) -
          (m_u + m_d) ^ 2 * Real.cos (αbar / 2) ^ 2 =
          (m_u - m_d) ^ 2 * (1 - Real.cos (αbar / 2) ^ 2) := by ring
      have h2 : 0 ≤ 1 - Real.cos (αbar / 2) ^ 2 := by
        nlinarith [Real.cos_sq_add_sin_sq (αbar / 2), sq_nonneg (Real.sin (αbar / 2))]
      nlinarith [sq_nonneg (m_u - m_d)]
    nlinarith [abs_nonneg (Real.cos (αbar / 2)), hsum_pos, hR]
  have habs_exact : |exactIsoscalarCoeff m_u m_d αbar| =
      m_u * m_d * |Real.sin αbar| / R := by
    unfold exactIsoscalarCoeff
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hmu, abs_of_pos hmd, abs_of_pos hR]
  have h1 : reducedMass m_u m_d * |Real.sin αbar| ≤ |exactIsoscalarCoeff m_u m_d αbar| := by
    rw [habs_exact]
    unfold reducedMass
    have hnum : 0 ≤ m_u * m_d * |Real.sin αbar| := by positivity
    calc m_u * m_d / (m_u + m_d) * |Real.sin αbar|
        = m_u * m_d * |Real.sin αbar| / (m_u + m_d) := by ring
      _ ≤ m_u * m_d * |Real.sin αbar| / R := div_le_div_of_nonneg_left hnum hR hR_le
  have h2 : |exactIsoscalarCoeff m_u m_d αbar| ≤
      2 * reducedMass m_u m_d * |Real.sin (αbar / 2)| := by
    rw [habs_exact]
    unfold reducedMass
    have hsin2 : Real.sin αbar = 2 * Real.sin (αbar / 2) * Real.cos (αbar / 2) := by
      have := Real.sin_two_mul (αbar / 2)
      rwa [show 2 * (αbar / 2) = αbar by ring] at this
    rw [hsin2, abs_mul, abs_mul, abs_of_pos two_pos]
    rw [div_le_iff₀ hR]
    have hrew : 2 * (m_u * m_d / (m_u + m_d)) * |Real.sin (αbar / 2)| * R =
        (2 * m_u * m_d * |Real.sin (αbar / 2)| / (m_u + m_d)) * R := by ring
    rw [hrew]
    have hmul : 2 * m_u * m_d * |Real.sin (αbar / 2)| * |Real.cos (αbar / 2)| ≤
        (2 * m_u * m_d * |Real.sin (αbar / 2)| / (m_u + m_d)) * R := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsum_pos]
      have hfac : 0 ≤ 2 * m_u * m_d * |Real.sin (αbar / 2)| := by positivity
      calc 2 * m_u * m_d * |Real.sin (αbar / 2)| * |Real.cos (αbar / 2)| * (m_u + m_d)
          = (2 * m_u * m_d * |Real.sin (αbar / 2)|) * ((m_u + m_d) * |Real.cos (αbar / 2)|) := by
            ring
        _ ≤ (2 * m_u * m_d * |Real.sin (αbar / 2)|) * R :=
            mul_le_mul_of_nonneg_left hcos_half_le hfac
    linarith
  have h3 : 2 * reducedMass m_u m_d * |Real.sin (αbar / 2)| ≤ reducedMass m_u m_d * |αbar| := by
    have hsin_le : |Real.sin (αbar / 2)| ≤ |αbar / 2| := Real.abs_sin_le_abs
    have hhalf_abs : |αbar / 2| = |αbar| / 2 := by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hred_pos : 0 < reducedMass m_u m_d := by unfold reducedMass; positivity
    rw [hhalf_abs] at hsin_le
    nlinarith
  have h4 : 2 * reducedMass m_u m_d * |Real.sin (αbar / 2)| ≤
      ((m_u + m_d) / 2) * |Real.sin (αbar / 2)| := by
    have hamhm : 2 * reducedMass m_u m_d ≤ (m_u + m_d) / 2 := by
      unfold reducedMass
      rw [show 2 * (m_u * m_d / (m_u + m_d)) = 2 * m_u * m_d / (m_u + m_d) by ring,
        div_le_div_iff₀ hsum_pos two_pos]
      nlinarith [sq_nonneg (m_u - m_d)]
    exact mul_le_mul_of_nonneg_right hamhm (abs_nonneg _)
  have h5 : |exactIsoscalarCoeff m_u m_d αbar| ≤ min m_u m_d := by
    rw [habs_exact, le_min_iff]
    have hcs := Real.cos_sq_add_sin_sq αbar
    constructor
    · rw [div_le_iff₀ hR]
      have hsq : (m_u * m_d * |Real.sin αbar|) ^ 2 ≤ (m_u * R) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs, hRsq]
        have : m_u ^ 2 * (m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos αbar) -
            m_u ^ 2 * m_d ^ 2 * Real.sin αbar ^ 2 =
            m_u ^ 2 * (m_u + m_d * Real.cos αbar) ^ 2 := by
          linear_combination -m_u ^ 2 * m_d ^ 2 * hcs
        nlinarith [sq_nonneg (m_u * (m_u + m_d * Real.cos αbar))]
      nlinarith [mul_pos hmu hR, abs_nonneg (Real.sin αbar)]
    · rw [div_le_iff₀ hR]
      have hsq : (m_u * m_d * |Real.sin αbar|) ^ 2 ≤ (m_d * R) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs, hRsq]
        have : m_d ^ 2 * (m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos αbar) -
            m_u ^ 2 * m_d ^ 2 * Real.sin αbar ^ 2 =
            m_d ^ 2 * (m_d + m_u * Real.cos αbar) ^ 2 := by
          linear_combination -m_u ^ 2 * m_d ^ 2 * hcs
        nlinarith [sq_nonneg (m_d * (m_d + m_u * Real.cos αbar))]
      nlinarith [mul_pos hmd hR, abs_nonneg (Real.sin αbar)]
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ============================================================================
## Section 4: Comparing Phase-Placement Prescriptions (`#CLAIM-139` vs `#CLAIM-140`)
============================================================================ -/

/-- Exact non-anomalous `SU(2)_A` phase-redistribution invariance of `T001_198.chiralPotential`
(`Ai:2024cnp#ASSUMP-85`): shifting `(α_u, α_d) ↦ (α_u + δ, α_d - δ)` together with the condensate
redefinition `(φ_u, φ_d) ↦ (φ_u - δ, φ_d + δ)` preserves `α_u + α_d`, `φ_u + φ_d`, `α_u + φ_u`,
`α_d + φ_d`, and leaves `chiralPotential` identically unchanged for all meson fields
`(p1, p2, p3, q)`. -/
theorem chiralPotential_su2_axial_invariant (p : ChiralParams) (δ p1 p2 p3 q : ℝ) :
    let p' : ChiralParams := { p with
      alpha_u := p.alpha_u + δ
      alpha_d := p.alpha_d - δ
      phi_u := p.phi_u - δ
      phi_d := p.phi_d + δ }
    p'.alpha_u + p'.alpha_d = p.alpha_u + p.alpha_d ∧
    p'.phi_u + p'.phi_d = p.phi_u + p.phi_d ∧
    chiralPotential p' p1 p2 p3 q = chiralPotential p p1 p2 p3 q := by
  intro p'
  refine ⟨by dsimp [p']; ring, by dsimp [p']; ring, ?_⟩
  have h1 := chiralPotential_line_eq p' p1 p2 p3 q 1
  have h2 := chiralPotential_line_eq p p1 p2 p3 q 1
  simp only [one_mul] at h1 h2
  rw [h1, h2]
  have hMU : massMatrix p' * condensateU0 p' = massMatrix p * condensateU0 p := by
    rw [massMatrix_mul_condensateU0 p', massMatrix_mul_condensateU0 p]
    congr 1; ext i; fin_cases i <;> dsimp [p'] <;> congr 3 <;> push_cast <;> ring
  have hphase : p'.phi_u + p'.phi_d - p'.xi + 2 * 1 * q / p'.f =
      p.phi_u + p.phi_d - p.xi + 2 * 1 * q / p.f := by dsimp [p']; ring
  rw [hMU, hphase]

/-- Helper giving the `T001_198.ChiralParams` for the `#CLAIM-139` (`ξ = 0`, real condensate
`U_0 = 𝟙`, i.e., `φ_u = φ_d = 0`) prescription at given `(α_u, α_d)`. -/
def claim139Params (f B c m_u m_d α_u α_d : ℝ) : ChiralParams where
  f := f
  B := B
  c := c
  m_u := m_u
  m_d := m_d
  alpha_u := α_u
  alpha_d := α_d
  phi_u := 0
  phi_d := 0
  xi := 0

/-- Helper giving the `T001_198.ChiralParams` for the `#CLAIM-140` (`ξ = -(α_u + α_d)`, aligned
complex condensate `φ_u = -α_u`, `φ_d = -α_d`) prescription at given `(α_u, α_d)`. -/
def claim140Params (f B c m_u m_d α_u α_d : ℝ) : ChiralParams where
  f := f
  B := B
  c := c
  m_u := m_u
  m_d := m_d
  alpha_u := α_u
  alpha_d := α_d
  phi_u := -α_u
  phi_d := -α_d
  xi := -(α_u + α_d)

/-- Reference CP-conserving parameters (`α_u = α_d = φ_u = φ_d = ξ = 0`). -/
def zeroPhaseParams (f B c m_u m_d : ℝ) : ChiralParams where
  f := f
  B := B
  c := c
  m_u := m_u
  m_d := m_d
  alpha_u := 0
  alpha_d := 0
  phi_u := 0
  phi_d := 0
  xi := 0

/-- Condensate-only static potential `chiralPotential p 0 0 0 0 =
-f² B (m_u cos(α_u + φ_u) + m_d cos(α_d + φ_d)) - 2 c f⁴ cos(φ_u + φ_d - ξ)`. -/
lemma chiralPotential_zero_mesons (p : ChiralParams) :
    chiralPotential p 0 0 0 0 =
      -(p.f ^ 2 * p.B) * massCosineSum p.m_u p.m_d (p.alpha_u + p.phi_u) (p.alpha_d + p.phi_d) -
        2 * p.c * p.f ^ 4 * Real.cos (p.phi_u + p.phi_d - p.xi) := by
  have h := chiralPotential_line_eq p 0 0 0 0 0
  simp only [mul_zero, zero_smul, NormedSpace.exp_zero, mul_one, zero_div, add_zero] at h
  rw [h, massMatrix_mul_condensateU0]
  unfold massCosineSum
  have htr : (Matrix.diagonal ![(p.m_u : ℂ) * Complex.exp (Complex.I * ((p.alpha_u + p.phi_u : ℝ) : ℂ)),
      (p.m_d : ℂ) * Complex.exp (Complex.I * ((p.alpha_d + p.phi_d : ℝ) : ℂ))]).trace.re =
      p.m_u * Real.cos (p.alpha_u + p.phi_u) + p.m_d * Real.cos (p.alpha_d + p.phi_d) := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_comm Complex.I, Complex.exp_mul_I, mul_comm Complex.I, Complex.exp_mul_I]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    ring
  rw [htr]

/-- Analysis of the `#CLAIM-139` prescription (`ξ = θ = 0`, real condensate `U_0 = 𝟙`, i.e.,
`φ_u = φ_d = 0`) for `f, B, m_u, m_d > 0`, any finite `c : ℝ`, and `αbar ∈ (-π, π)`:
1. The `π⁰` tadpole `deriv (t ↦ chiralPotential p 0 0 t 0) 0` equals
   `f * B * isovectorSinResidual m_u m_d α_u α_d`.
2. For `α_u ∈ (-π, π)` with `α_u + α_d = αbar`, `φ_u = φ_d = 0` eliminates the `π⁰` tadpole
   with `0 < massCosineSum m_u m_d α_u α_d` iff
   `(α_u, α_d) = (exactAlphaU m_u m_d αbar, exactAlphaD m_u m_d αbar)`.
3. At `(exactAlphaU, exactAlphaD)`, the hard-constraint (`φ_u + φ_d = 0`) quark-mass potential
   satisfies the global lower bound `-(f² B) R(αbar) ≤ -(f² B) massCosineSum (exactAlphaU + φ_u) (exactAlphaD - φ_u)`
   for every `φ_u : ℝ`.
4. Substituting `#EQ-105`'s linearized phases `(linAlphaU, linAlphaD)` gives a nonzero `π⁰`
   tadpole whenever `m_u ≠ m_d` and `αbar ≠ 0`.
5. At the exact nonlinear allocation `(exactAlphaU, exactAlphaD)`, the effective pseudoscalar
   couplings `(m_u sin(α_u + φ_u), m_d sin(α_d + φ_d))` are purely isoscalar and equal to
   `(exactIsoscalarCoeff m_u m_d αbar, exactIsoscalarCoeff m_u m_d αbar)`, and the `η'` tadpole
   equals `2 * f * B * exactIsoscalarCoeff m_u m_d αbar`; whenever `αbar ≠ 0`,
   `exactIsoscalarCoeff m_u m_d αbar ≠ 0` and `U_0 = 𝟙` is not a finite-`c` stationary point of
   `chiralPotential`. -/
theorem claim139_real_condensate_comparison {f B c m_u m_d : ℝ}
    (hf : 0 < f) (hB : 0 < B) (hmu : 0 < m_u) (hmd : 0 < m_d)
    {αbar : ℝ} (hα : αbar ∈ Ioo (-Real.pi) Real.pi) :
    let pEx := claim139Params f B c m_u m_d (exactAlphaU m_u m_d αbar) (exactAlphaD m_u m_d αbar)
    let pLin := claim139Params f B c m_u m_d (linAlphaU m_u m_d αbar) (linAlphaD m_u m_d αbar)
    (∀ α_u α_d : ℝ,
      deriv (fun t : ℝ => chiralPotential (claim139Params f B c m_u m_d α_u α_d) 0 0 t 0) 0 =
        f * B * isovectorSinResidual m_u m_d α_u α_d) ∧
    (∀ {α_u α_d : ℝ}, α_u + α_d = αbar → α_u ∈ Ioo (-Real.pi) Real.pi →
      ((deriv (fun t : ℝ => chiralPotential (claim139Params f B c m_u m_d α_u α_d) 0 0 t 0) 0 = 0 ∧
        0 < massCosineSum m_u m_d α_u α_d) ↔
       (α_u = exactAlphaU m_u m_d αbar ∧ α_d = exactAlphaD m_u m_d αbar))) ∧
    (∀ φ_u : ℝ,
      -(f ^ 2 * B) * vacuumRadius m_u m_d αbar ≤
        -(f ^ 2 * B) * massCosineSum m_u m_d (exactAlphaU m_u m_d αbar + φ_u)
          (exactAlphaD m_u m_d αbar - φ_u)) ∧
    (m_u ≠ m_d → αbar ≠ 0 →
      deriv (fun t : ℝ => chiralPotential pLin 0 0 t 0) 0 ≠ 0) ∧
    (pEx.m_u * Real.sin (pEx.alpha_u + pEx.phi_u) = exactIsoscalarCoeff m_u m_d αbar ∧
     pEx.m_d * Real.sin (pEx.alpha_d + pEx.phi_d) = exactIsoscalarCoeff m_u m_d αbar ∧
     deriv (fun t : ℝ => chiralPotential pEx 0 0 0 t) 0 =
       2 * f * B * exactIsoscalarCoeff m_u m_d αbar ∧
     (αbar ≠ 0 → exactIsoscalarCoeff m_u m_d αbar ≠ 0 ∧
       ¬ (∀ v1 v2 v3 vq : ℝ,
         deriv (fun t : ℝ => chiralPotential pEx (t * v1) (t * v2) (t * v3) (t * vq)) 0 = 0))) := by
  intro pEx pLin
  have hpi0 : ∀ α_u α_d : ℝ,
      deriv (fun t : ℝ => chiralPotential (claim139Params f B c m_u m_d α_u α_d) 0 0 t 0) 0 =
        f * B * isovectorSinResidual m_u m_d α_u α_d := by
    intro α_u α_d
    have hd := (chiralPotential_hasDerivAt_zero (claim139Params f B c m_u m_d α_u α_d) hf.ne'
      0 0 1 0).deriv
    simp only [mul_zero, mul_one, add_zero] at hd
    change deriv (fun t : ℝ => chiralPotential (claim139Params f B c m_u m_d α_u α_d) 0 0 t 0) 0 = _ at hd
    dsimp only [claim139Params] at hd
    unfold isovectorSinResidual
    simpa [claim139Params] using hd
  have hsc := sin_cos_exactAlpha hmu hmd hα
  have hR_pos : 0 < vacuumRadius m_u m_d αbar := vacuumRadius_pos_of_mem_Ioo hmu hmd hα
  refine ⟨hpi0, ?_, ?_, ?_, ?_⟩
  · intro α_u α_d hadd hu
    rw [hpi0 α_u α_d]
    have hmul0 : f * B * isovectorSinResidual m_u m_d α_u α_d = 0 ↔
        isovectorSinResidual m_u m_d α_u α_d = 0 := by
      constructor
      · intro h; exact (mul_eq_zero.mp h).resolve_left (mul_pos hf hB).ne'
      · intro h; rw [h, mul_zero]
    rw [hmul0]
    exact exactAlpha_unique_in_Ioo hmu hmd hα hadd hu
  · intro φ_u
    have hadd_ex := (exactAlpha_basic m_u m_d αbar).1
    have hrew : exactAlphaD m_u m_d αbar - φ_u = αbar - (exactAlphaU m_u m_d αbar + φ_u) := by
      linarith
    rw [hrew, (exactAlpha_shift_identities hmu hmd hα (exactAlphaU m_u m_d αbar + φ_u)).2]
    have hle : vacuumRadius m_u m_d αbar * Real.cos (exactAlphaU m_u m_d αbar + φ_u -
        exactAlphaU m_u m_d αbar) ≤ vacuumRadius m_u m_d αbar := by
      nlinarith [Real.cos_le_one (exactAlphaU m_u m_d αbar + φ_u - exactAlphaU m_u m_d αbar), hR_pos]
    have hfB : 0 < f ^ 2 * B := by positivity
    nlinarith
  · intro hne hα0
    rw [hpi0]
    exact mul_ne_zero (mul_pos hf hB).ne' ((exactAlpha_strict_order_pos hmu hmd).2 hne hα hα0)
  · have hcu : pEx.m_u * Real.sin (pEx.alpha_u + pEx.phi_u) = exactIsoscalarCoeff m_u m_d αbar := by
      simpa [pEx, claim139Params] using hsc.2.2.2.2.2.2.2.1
    have hcd : pEx.m_d * Real.sin (pEx.alpha_d + pEx.phi_d) = exactIsoscalarCoeff m_u m_d αbar := by
      simpa [pEx, claim139Params] using hsc.2.2.2.2.2.2.2.2
    have heta : deriv (fun t : ℝ => chiralPotential pEx 0 0 0 t) 0 =
        2 * f * B * exactIsoscalarCoeff m_u m_d αbar := by
      have hd := (chiralPotential_hasDerivAt_zero pEx hf.ne' 0 0 0 1).deriv
      simp only [mul_zero, mul_one, zero_add] at hd
      have hxi0 : pEx.xi - pEx.phi_u - pEx.phi_d = 0 := by simp [pEx, claim139Params]
      rw [hxi0, Real.sin_zero, mul_zero, sub_zero] at hd
      rw [hd]
      have hfB : pEx.f = f ∧ pEx.B = B := ⟨rfl, rfl⟩
      rw [hfB.1, hfB.2, hcu, hcd]
      ring
    refine ⟨hcu, hcd, heta, ?_⟩
    intro hα0
    have hsin_ne : Real.sin αbar ≠ 0 := by
      rcases lt_or_gt_of_ne hα0 with hneg | hpos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt hneg hα.1).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos hα.2).ne'
    have hex_ne : exactIsoscalarCoeff m_u m_d αbar ≠ 0 := by
      unfold exactIsoscalarCoeff
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hmu.ne' hmd.ne') hsin_ne) hR_pos.ne'
    refine ⟨hex_ne, ?_⟩
    intro hstat
    have hq := hstat 0 0 0 1
    simp only [mul_zero, mul_one] at hq
    rw [heta] at hq
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hf.ne') hB.ne') hex_ne) hq

/-- Analysis of the `#CLAIM-140` prescription (`ξ = -(α_u + α_d) = -αbar`, aligned complex
condensate `φ_u = -α_u`, `φ_d = -α_d`) for ANY phase allocation `α_u, α_d : ℝ` (`αbar := α_u + α_d`)
and ANY parameters `(f, B, c, m_u, m_d)`:
1. `det U_0 = exp(-i αbar)` (`condensateU0_det`).
2. Both effective pseudoscalar couplings vanish identically:
   `m_u sin(α_u + φ_u) = 0` and `m_d sin(α_d + φ_d) = 0`.
3. **All-orders field-redefinition cancellation (`#ASSUMP-86`):** `chiralPotential` equals the
   CP-conserving `α_u = α_d = φ_u = φ_d = ξ = 0` potential identically for all meson fields
   `(p1, p2, p3, q)`.
4. For `f ≠ 0`, all directional first derivatives of `chiralPotential` vanish at `0` for EVERY
   finite `c : ℝ`.
5. `chiralPotential p140 0 0 0 0 = -(f² B) (m_u + m_d) - 2 c f⁴`; for `0 ≤ B, c, m_u, m_d`,
   `(φ_u, φ_d) = (-α_u, -α_d)` achieves the global minimum over all condensate phases
   `(φ_u', φ_d')`, strictly lower than `#CLAIM-139`'s condensate energy at
   `(exactAlphaU, exactAlphaD)` whenever `f ≠ 0`, `B, m_u, m_d > 0`, and
   `αbar ∈ (-π, π) \ {0}`. -/
theorem claim140_aligned_condensate_cancellation (f B c m_u m_d α_u α_d : ℝ) :
    let αbar := α_u + α_d
    let p140 := claim140Params f B c m_u m_d α_u α_d
    let p0 := zeroPhaseParams f B c m_u m_d
    (condensateU0 p140).det = Complex.exp (-Complex.I * (αbar : ℂ)) ∧
    p140.m_u * Real.sin (p140.alpha_u + p140.phi_u) = 0 ∧
    p140.m_d * Real.sin (p140.alpha_d + p140.phi_d) = 0 ∧
    (∀ p1 p2 p3 q : ℝ, chiralPotential p140 p1 p2 p3 q = chiralPotential p0 p1 p2 p3 q) ∧
    (f ≠ 0 → ∀ v1 v2 v3 vq : ℝ,
      deriv (fun t : ℝ => chiralPotential p140 (t * v1) (t * v2) (t * v3) (t * vq)) 0 = 0) ∧
    chiralPotential p140 0 0 0 0 = -(f ^ 2 * B) * (m_u + m_d) - 2 * c * f ^ 4 ∧
    (0 ≤ B → 0 ≤ c → 0 ≤ m_u → 0 ≤ m_d →
      ∀ φ_u' φ_d' : ℝ,
        chiralPotential p140 0 0 0 0 ≤
          chiralPotential { p140 with phi_u := φ_u', phi_d := φ_d' } 0 0 0 0) ∧
    (f ≠ 0 → 0 < B → 0 < m_u → 0 < m_d → αbar ∈ Ioo (-Real.pi) Real.pi → αbar ≠ 0 →
      chiralPotential p140 0 0 0 0 <
        chiralPotential (claim139Params f B c m_u m_d (exactAlphaU m_u m_d αbar)
          (exactAlphaD m_u m_d αbar)) 0 0 0 0) := by
  intro αbar p140 p0
  have hdet : (condensateU0 p140).det = Complex.exp (-Complex.I * (αbar : ℂ)) := by
    rw [condensateU0_det]
    congr 1
    dsimp [p140, claim140Params, αbar]
    push_cast; ring
  have hsin_u : p140.m_u * Real.sin (p140.alpha_u + p140.phi_u) = 0 := by
    simp [p140, claim140Params]
  have hsin_d : p140.m_d * Real.sin (p140.alpha_d + p140.phi_d) = 0 := by
    simp [p140, claim140Params]
  have hpot_eq : ∀ p1 p2 p3 q : ℝ,
      chiralPotential p140 p1 p2 p3 q = chiralPotential p0 p1 p2 p3 q := by
    intro p1 p2 p3 q
    have h1 := chiralPotential_line_eq p140 p1 p2 p3 q 1
    have h2 := chiralPotential_line_eq p0 p1 p2 p3 q 1
    simp only [one_mul] at h1 h2
    rw [h1, h2]
    have hMU : massMatrix p140 * condensateU0 p140 = massMatrix p0 * condensateU0 p0 := by
      rw [massMatrix_mul_condensateU0 p140, massMatrix_mul_condensateU0 p0]
      congr 1; ext i; fin_cases i <;>
        simp [p140, p0, claim140Params, zeroPhaseParams]
    have hphase : p140.phi_u + p140.phi_d - p140.xi + 2 * 1 * q / p140.f =
        p0.phi_u + p0.phi_d - p0.xi + 2 * 1 * q / p0.f := by
      dsimp only [p140, p0, claim140Params, zeroPhaseParams]; ring
    rw [hMU, hphase]
    rfl
  have hstat : f ≠ 0 → ∀ v1 v2 v3 vq : ℝ,
      deriv (fun t : ℝ => chiralPotential p140 (t * v1) (t * v2) (t * v3) (t * vq)) 0 = 0 := by
    intro hf
    rw [chiralPotential_stationary_iff p140 hf]
    have hxi : p140.xi - p140.phi_u - p140.phi_d = 0 := by dsimp [p140, claim140Params]; ring
    rw [hxi]
    simp [p140, claim140Params]
  have hmin : 0 ≤ B → 0 ≤ c → 0 ≤ m_u → 0 ≤ m_d →
      ∀ φ_u' φ_d' : ℝ,
        chiralPotential p140 0 0 0 0 ≤
          chiralPotential { p140 with phi_u := φ_u', phi_d := φ_d' } 0 0 0 0 := by
    intro hB hc hmu hmd φ_u' φ_d'
    rw [chiralPotential_zero_mesons p140, chiralPotential_zero_mesons]
    have h140 : massCosineSum p140.m_u p140.m_d (p140.alpha_u + p140.phi_u)
        (p140.alpha_d + p140.phi_d) = m_u + m_d := by
      unfold massCosineSum; simp [p140, claim140Params]
    have hxi0 : p140.phi_u + p140.phi_d - p140.xi = 0 := by dsimp [p140, claim140Params]; ring
    rw [h140, hxi0, Real.cos_zero]
    have hmle : massCosineSum m_u m_d (α_u + φ_u') (α_d + φ_d') ≤ m_u + m_d := by
      unfold massCosineSum
      nlinarith [Real.cos_le_one (α_u + φ_u'), Real.cos_le_one (α_d + φ_d')]
    have hfB : 0 ≤ f ^ 2 * B := by positivity
    have hcf : 0 ≤ 2 * c * f ^ 4 := by positivity
    dsimp only [p140, claim140Params]
    nlinarith [Real.cos_le_one (φ_u' + φ_d' - -(α_u + α_d))]
  have hstrict : f ≠ 0 → 0 < B → 0 < m_u → 0 < m_d → αbar ∈ Ioo (-Real.pi) Real.pi → αbar ≠ 0 →
      chiralPotential p140 0 0 0 0 <
        chiralPotential (claim139Params f B c m_u m_d (exactAlphaU m_u m_d αbar)
          (exactAlphaD m_u m_d αbar)) 0 0 0 0 := by
    intro hf hB hmu hmd hα hα0
    rw [chiralPotential_zero_mesons p140, chiralPotential_zero_mesons]
    have h140 : massCosineSum p140.m_u p140.m_d (p140.alpha_u + p140.phi_u)
        (p140.alpha_d + p140.phi_d) = m_u + m_d := by
      unfold massCosineSum; simp [p140, claim140Params]
    have hxi0 : p140.phi_u + p140.phi_d - p140.xi = 0 := by dsimp [p140, claim140Params]; ring
    have hsc := sin_cos_exactAlpha hmu hmd hα
    have h139 : massCosineSum m_u m_d (exactAlphaU m_u m_d αbar + 0)
        (exactAlphaD m_u m_d αbar + 0) = vacuumRadius m_u m_d αbar := by
      simpa only [add_zero] using hsc.2.2.2.2.2.2.1
    rw [h140, hxi0]
    dsimp only [p140, claim140Params, claim139Params]
    rw [h139]
    simp only [add_zero, sub_zero]
    have hcos_lt : Real.cos αbar < 1 := by
      have h2 : Real.cos αbar = 1 - 2 * Real.sin (αbar / 2) ^ 2 := by
        have h1 := Real.cos_two_mul' (αbar / 2)
        have hcs := Real.cos_sq_add_sin_sq (αbar / 2)
        rw [show 2 * (αbar / 2) = αbar by ring] at h1
        linarith
      have hsin_ne : Real.sin (αbar / 2) ≠ 0 := by
        rcases lt_or_gt_of_ne hα0 with hneg | hpos
        · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hα.1])).ne
        · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.2])).ne'
      nlinarith [sq_pos_of_ne_zero hsin_ne]
    have hR_lt : vacuumRadius m_u m_d αbar < m_u + m_d := by
      have hR_pos := vacuumRadius_pos_of_mem_Ioo hmu hmd hα
      have hRsq : vacuumRadius m_u m_d αbar ^ 2 =
          m_u ^ 2 + m_d ^ 2 + 2 * m_u * m_d * Real.cos αbar :=
        Real.sq_sqrt (vacuumRadius_sq_nonneg hmu.le hmd.le αbar)
      have hsq_lt : vacuumRadius m_u m_d αbar ^ 2 < (m_u + m_d) ^ 2 := by
        nlinarith [mul_pos hmu hmd, hcos_lt]
      nlinarith [hR_pos]
    have hfB : 0 < f ^ 2 * B := mul_pos (sq_pos_of_ne_zero hf) hB
    nlinarith
  have hval140 : chiralPotential p140 0 0 0 0 = -(f ^ 2 * B) * (m_u + m_d) - 2 * c * f ^ 4 := by
    rw [chiralPotential_zero_mesons p140]
    have h140 : massCosineSum p140.m_u p140.m_d (p140.alpha_u + p140.phi_u)
        (p140.alpha_d + p140.phi_d) = m_u + m_d := by
      unfold massCosineSum; simp [p140, claim140Params]
    have hxi0 : p140.phi_u + p140.phi_d - p140.xi = 0 := by dsimp [p140, claim140Params]; ring
    rw [h140, hxi0, Real.cos_zero]
    dsimp only [p140, claim140Params]
    ring
  exact ⟨hdet, hsin_u, hsin_d, hpot_eq, hstat, hval140, hmin, hstrict⟩

/-! ============================================================================
## Section 5: Literature Provenance Records (`Ai:2024cnp`)
============================================================================ -/

def eq105_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-105"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_200.linAlpha_unique_iff"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1164
    lineEnd := 1169
    latexLabel := some "eq:alphaud"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-85"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq106_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-106"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_200.linAlpha_eq106_coeffs"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1173
    lineEnd := 1177
    latexLabel := some "eq:DeltaLCP"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-83", "Ai:2024cnp#ASSUMP-85"]
  validityLimits := ["Ai:2024cnp#LIMIT-52"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def claim139_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-139"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_200.claim139_real_condensate_comparison"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1164
    lineEnd := 1164
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-83", "Ai:2024cnp#ASSUMP-85"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def claim140_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-140"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_200.claim140_aligned_condensate_cancellation"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1170
    lineEnd := 1170
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-83", "Ai:2024cnp#ASSUMP-86"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_200
