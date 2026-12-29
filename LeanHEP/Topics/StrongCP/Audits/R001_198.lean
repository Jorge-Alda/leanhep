import LeanHEP.Topics.StrongCP.Extensions.T001_198
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Attainment of the constrained vacuum energy and a two-site Gaussian

Independent review of T001-198. The vacuum bound refers to Ai:2024cnp#EQ-70.
The two-site moment tests the finite-volume term associated with Ai:2024cnp#EQ-93.
Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_198

open LeanHEP.Topics.StrongCP.Extensions.T001_198
open Real Filter Topology Matrix MeasureTheory
open scoped BigOperators

/-- Under the hypotheses of the constrained vacuum formula, the phase of
`m_u + m_d exp(i Θ)` realizes the lower bound in the angle variable. -/
theorem constrained_energy_isLeast {f B m_u m_d Θ : ℝ} (hf : 0 < f) (hB : 0 < B)
    (hu : 0 < m_u) (hd : 0 < m_d) (hR : 0 < vacuumRadius m_u m_d Θ) :
    IsLeast (Set.range fun β : ℝ =>
      -f ^ 2 * B * (m_u * cos β + m_d * cos (Θ - β)))
      (-f ^ 2 * B * vacuumRadius m_u m_d Θ) := by
  let z : ℂ := ⟨m_u + m_d * cos Θ, m_d * sin Θ⟩
  have hn : ‖z‖ = vacuumRadius m_u m_d Θ := by
    rw [Complex.norm_def, vacuumRadius]
    congr 1
    change (m_u + m_d * cos Θ) * (m_u + m_d * cos Θ) +
      (m_d * sin Θ) * (m_d * sin Θ) = _
    linear_combination m_d ^ 2 * Real.cos_sq_add_sin_sq Θ
  have he : m_u * cos z.arg + m_d * cos (Θ - z.arg) = ‖z‖ := by
    rw [Real.cos_sub]
    calc
      _ = z.re * cos z.arg + z.im * sin z.arg := by dsimp [z]; ring
      _ = ‖z‖ * (cos z.arg ^ 2 + sin z.arg ^ 2) := by
        rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
        ring
      _ = ‖z‖ := by rw [Real.cos_sq_add_sin_sq, mul_one]
  refine ⟨⟨z.arg, congrArg (fun r : ℝ => -f ^ 2 * B * r) (he.trans hn)⟩, ?_⟩
  rintro _ ⟨β, rfl⟩
  exact (vacuumCHPT_exact hf hB hu hd hR).2.2.2.2.2.2 β

/-- A stationary example with unequal positive masses and nonzero mixing.
The singlet curvature is 13, while the two neutral eigenvalues are 14 and 4. -/
theorem mixed_stationary_spectrum :
    let p : ChiralParams :=
      { f := 1, B := 1, c := 1, m_u := 4, m_d := 1,
        alpha_u := 0, alpha_d := 0, phi_u := 0, phi_d := 0, xi := 0 }
    (∀ v₁ v₂ v₃ vq : ℝ,
      deriv (fun t : ℝ => chiralPotential p (t * v₁) (t * v₂) (t * v₃) (t * vq)) 0 = 0) ∧
    massDiffD p = 3 ∧ detMassK p = 8 ∧
    iteratedDeriv 2 (fun t : ℝ => chiralPotential p 0 0 0 t) 0 = 13 ∧
    neutralEigPlus (massSumA p) (massDiffD p) (detMassK p) = 14 ∧
    neutralEigMinus (massSumA p) (massDiffD p) (detMassK p) = 4 := by
  intro p
  have hf : p.f ≠ 0 := one_ne_zero
  have hs : Real.sqrt 25 = 5 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  rw [chiralPotential_stationary_iff p hf, etaPrime_curv_eq p hf]
  norm_num [p, massSumA, massDiffD, massCurvU, massCurvD, detMassK,
    neutralEigPlus, neutralEigMinus, hs]

/-- A single oriented edge produces opposite charges at its two ends. -/
def edge : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]

theorem edge_range (q : Fin 2 → ℝ) :
    (∃ L : Fin 1 → ℝ, edge *ᵥ L = q) ↔ ∑ i, q i = 0 := by
  constructor
  · rintro ⟨L, rfl⟩
    simp [edge, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    rw [Fin.sum_univ_two] at h
    refine ⟨fun _ => q 0, ?_⟩
    ext i
    fin_cases i <;> simp [edge, Matrix.mulVec, dotProduct]
    linarith

/-- For unit cell volume the two-site zero-flux second moment tends to
`1/4` on the diagonal and `-1/4` across the edge. -/
theorem edge_second_moment (i j : Fin 2) :
    Tendsto (fun ε : ℝ =>
      (∫ L : Fin 1 → ℝ, (edge *ᵥ L) i * (edge *ᵥ L) j * exp (-divActionEps 1 ε edge L)) /
        (∫ L : Fin 1 → ℝ, exp (-divActionEps 1 ε edge L)))
      (𝓝[>] 0) (𝓝 (if i = j then (1 / 4 : ℝ) else -(1 / 4))) := by
  have h := gaussian_div_correlator_zero_flux (by decide : 0 < 2)
    (by norm_num : (0 : ℝ) < 1) edge edge_range i j
  by_cases hij : i = j <;> norm_num [hij] at h ⊢ <;> exact h

end LeanHEP.Topics.StrongCP.Audits.R001_198
