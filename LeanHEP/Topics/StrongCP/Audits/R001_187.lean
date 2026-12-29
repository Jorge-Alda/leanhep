import LeanHEP.Topics.StrongCP.Extensions.T001_187

/-!
# R001-187 · Surface contributions and periodicity

At the midpoint of the winding path a surface term can cancel the full winding
contribution. On the nonorthogonal plane a constant profile isolates the mixed
entry of the inverse metric on the periodic line. A full-turn example separates
periodic matrix transformations from shifts by derivatives of periodic maps.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_187

open LeanHEP.Topics.StrongCP.Extensions
open T001_152 T001_187
open Complex (I)
open scoped Real Matrix.Norms.Operator

noncomputable section

/-- The noncommuting potential with λ = π/4 and μ = 1 returns to its initial
Chern–Simons value halfway along the path, despite winding 1/2. At the endpoint
the ordinary value has increased by one and tracking the full map restores it. -/
theorem midpoint_and_endpoint :
    let A := nhatPot (π / 4) 1
    let W := fun t => csFunctional (traceCLM 2) (gauge I (unitPath t) A) 0 1
    (∃ x ∈ Set.Icc (0 : Space) 1, A 0 x * A 1 x - A 1 x * A 0 x ≠ 0) ∧
    winding (traceCLM 2) (unitPath (1 / 2)) 0 1 = 1 / 2 ∧
    W (1 / 2) = csFunctional (traceCLM 2) A 0 1 ∧
    W 1 = csFunctional (traceCLM 2) A 0 1 + 1 ∧
    compensatedCS (traceCLM 2) (gauge I (unitPath 1) A) (unitPath 1) =
      csFunctional (traceCLM 2) A 0 1 := by
  dsimp only
  refine ⟨nhatPot_nonAbelian (by positivity) 1, ?_, ?_, ?_, ?_⟩
  · rw [winding_unitPath, show 2 * π * (1 / 2) = π by ring, Real.sin_pi]
    simp
  · rw [csFunctional_unitPath_nhatPot, csFunctional_nhatPot,
      show 2 * π * (1 / 2) = π by ring, Real.sin_pi,
      show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]
    congr 1
    field_simp [Real.pi_ne_zero]
    ring
  · rw [csFunctional_unitPath_nhatPot, csFunctional_nhatPot]
    simp
  · rw [compensatedCS_unitPath_nhatPot, csFunctional_nhatPot]

/-- At s = α = 4π the profile f = 1 gives a nowhere-zero constrained state.
The rephased operator passes the test everywhere. At (1,0) the bulk residual
is the phase times −gᵘᵛ, which is nonzero even on the periodic line. -/
theorem planeC_mixed_term :
    let s := 4 * π
    let ψ := phaseFactor s planeC.W
    (∀ u v, ψ u v ≠ 0) ∧
    (∀ u v, conjConstraint s planeC.W ψ u v = 0) ∧
    (∀ u v, conjConstraint s planeC.W (rephasedElectric planeC s ψ) u v = 0) ∧
    conjConstraint s planeC.W (bulkElectric planeC s ψ) 1 0 =
      ψ 1 0 * (-(planeC.guv : ℂ)) ∧
    conjConstraint s planeC.W (bulkElectric planeC s ψ) 1 0 ≠ 0 := by
  intro s ψ
  have hψ : ∀ u v, ψ u v ≠ 0 := phaseFactor_ne_zero s planeC.W
  have hγ : s * planeC.gam = 1 := by
    change 4 * π * (1 / (4 * π)) = 1
    field_simp [Real.pi_ne_zero]
  have hκ : s * planeC.kap = 2 := by
    change 4 * π * (1 / (2 * π)) = 2
    field_simp [Real.pi_ne_zero]
    norm_num
  have hbulk : conjConstraint s planeC.W (bulkElectric planeC s ψ) 1 0 =
      ψ 1 0 * (-(planeC.guv : ℂ)) := by
    have h := bulkElectric_constraint_on_ker planeC s s
      (f := fun _ => 1) contDiff_const 1 0
    have hγ' : (s : ℂ) * (planeC.gam : ℂ) = 1 := by exact_mod_cast hγ
    have hκ' : (s : ℂ) * (planeC.kap : ℂ) = 2 := by exact_mod_cast hκ
    rw [mul_assoc (planeC.guv : ℂ) (s : ℂ) (planeC.gam : ℂ)] at h
    simpa [ψ, hγ', hκ', show (1 : ℂ) - 2 = -1 by norm_num] using h
  refine ⟨hψ, ?_, ?_, hbulk, ?_⟩
  · have hd (u : ℝ) : Differentiable ℝ (fun v => ψ u v) := by
      unfold ψ phaseFactor PlaneSpec.W
      fun_prop
    exact (ker_conjConstraint_iff planeC s hd).mpr ⟨fun _ => 1, fun _ _ => (mul_one _).symm⟩
  · simpa only [mul_one] using
      ((planeC_classification s s).1.mpr rfl (fun _ => 1) contDiff_const)
  · rw [hbulk]
    have huv : planeC.guv ≠ 0 := by
      change -1 / (1 + 8 * π ^ 2 / 3) ≠ 0
      exact div_ne_zero (by norm_num) (by positivity)
    exact mul_ne_zero (hψ 1 0) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr huv))

/-- A full turn along the first axis admits a periodic SU(2) trivialization.
No periodic C¹ map h satisfies A₀ + ∂₀h = 0 at every point. -/
theorem full_turn_toron :
    let a := fun j : Fin 3 => if j = 0 then 2 * π else 0
    Periodic3 (toronGauge a) ∧
    (∀ x, toronGauge a x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ k x, gauge I (toronGauge a) (flatToron a) k x = 0) ∧
    ¬ ∃ h : Space → Mat, ContDiff ℝ 1 h ∧ Periodic3 h ∧
      ∀ x, flatToron a 0 x + pd 0 h x = 0 := by
  intro a
  refine ⟨?_, toronGauge_su a, gauge_toronGauge_flatToron a, ?_⟩
  · intro j x
    fin_cases j <;> simp [toronGauge, a, mul_add,
      Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rintro ⟨h, hd, hp, hc⟩
    have havg := periodic_abelian_shift_preserves_holonomy a 0 hd hp
    have ha : a 0 ≠ 0 := by
      change 2 * π ≠ 0
      positivity
    simp [hc, ha] at havg

end

end LeanHEP.Topics.StrongCP.Audits.R001_187
