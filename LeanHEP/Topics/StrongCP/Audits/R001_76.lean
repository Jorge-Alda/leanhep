/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_76

/-!
# R001-76. Positive-interval witnesses and totalization counterexamples

Signed-By: @philip-soerensen-physics | model: mistral-5-flash | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_76

open MeasureTheory Set Real Topology
open scoped ComplexConjugate InnerProductSpace
open LeanHEP.Topics.StrongCP.BlochBoundary
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions

noncomputable section

/-- The frequency formula has Lean's totalized zero value at `L = 0`. -/
theorem frequency_zero (θ : ℝ) (n : ℤ) : frequency 0 θ n = 0 := by
  simp [frequency]

/-- For nonpositive `L`, the real square root and complex inverse collapse every
normalized mode to zero. This is a junk value, not a nonzero Bloch mode. -/
theorem mode_eq_zero_of_nonpos {L : ℝ} (hL : L ≤ 0) (θ : ℝ) (n : ℤ) (x : ℝ) :
    mode L θ n x = 0 := by
  have hs : √L = 0 := Real.sqrt_eq_zero_of_nonpos hL
  simp [mode, hs]

/-- At `L = 0` the two Cayley trace pairs are swaps of one another, so the trace
map is not surjective. Thus the positive-interval hypothesis cannot be dropped. -/
theorem trace_not_surjective_zero : ¬ Function.Surjective (@trace 0) := by
  intro h
  obtain ⟨u, hu⟩ := h (0, !₂[(1 : ℂ), 0])
  have h01 := congrArg (fun p : V × V => p.1 1) hu
  have h20 := congrArg (fun p : V × V => p.2 0) hu
  simp [trace, coords] at h01 h20
  exact zero_ne_one (h01.symm.trans h20)

/-- The zero-interval `L²` space is trivial, so its zero mode family is not
orthonormal. -/
theorem not_orthonormal_vector_zero (θ : ℝ) : ¬ Orthonormal ℂ (vector 0 θ) := by
  intro h
  have hv : vector 0 θ 0 = 0 := by
    apply Lp.ext
    filter_upwards [vector_ae 0 θ 0,
      Lp.coeFn_zero ℂ 2 (volume.restrict (Ioc 0 0))] with x hx hz
    rw [hx, hz, mode_eq_zero_of_nonpos (le_refl 0)]
    simp
  have hinner := (orthonormal_iff_ite.mp h 0 0)
  simp [hv] at hinner

/-- A concrete positive-interval Bloch eigenstate at `L = 1`, `θ = π/2`, `n = 0`.
-/
theorem bloch_mode_pi_two_witness :
    frequency 1 (Real.pi / 2) 0 = Real.pi / 2 ∧
      energy 1 (Real.pi / 2) 0 = (Real.pi / 2) ^ 2 ∧
      trace (eigenstate 1 (Real.pi / 2) 0) ∈ graph (twist (Real.pi / 2)) ∧
      ∀ x : ℝ, H (eigenstate 1 (Real.pi / 2) 0) x =
        (energy 1 (Real.pi / 2) 0 : ℂ) * mode 1 (Real.pi / 2) 0 x := by
  have h := bloch_eigenstate (by norm_num : (0 : ℝ) < 1) (Real.pi / 2) 0
  refine ⟨by norm_num [frequency], by norm_num [energy, frequency], h.1, ?_⟩
  simpa only [energy, Complex.ofReal_pow] using h.2

/-- The density multiplier is nonzero at an interior point, so the positive-`L`
density argument is non-vacuous. -/
theorem window_interior_witness :
    (window 1).u (1 / 2) = (1 / 16 : ℂ) ∧ (window 1).u (1 / 2) ≠ 0 := by
  constructor <;> norm_num [window_value]

end

end LeanHEP.Topics.StrongCP.Audits.R001_76
