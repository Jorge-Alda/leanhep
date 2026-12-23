import LeanHEP.Topics.StrongCP.Extensions.T001_127

/-! Concrete checks of the finite determinant and the strict-window insertion in T001-127. -/

namespace LeanHEP.Topics.StrongCP.Audits.R001_127

open Filter Topology Matrix
open Extensions.T001_109 Extensions.T001_115 Extensions.T001_127
open AnalyticInsertion OddRootOfUnityClassification

/-- At negative unit mass and zero angle, the block determinant for any one-by-two coupling has unit phase −1. -/
theorem rectangular_negative_phase (W : Matrix (Fin 1) (Fin 2) ℂ) :
    let d := (block W (mass (-1) 0)).det
    d ≠ 0 ∧ d / (‖d‖ : ℂ) = -1 := by
  have hd := det_mass_ne W (by norm_num : (-1 : ℝ) ≠ 0) 0
  refine ⟨hd, ?_⟩
  have h := (det_modulus_phase W (-1) 0).2.2 hd
  norm_num at h
  exact h

/-- At z = i, θ = −π/2 and β(s) = s−2, the left insertion has opposite
imaginary limits when the volume and the strict cutoff are sent to infinity in opposite orders. -/
theorem left_iterated_values :
    let β := fun s : ℝ => s - 2
    let θ := -Real.pi / 2
    IteratedLimit (leftInsertion β θ Complex.I) atTop atTop (2 * Complex.I) ∧
    IteratedLimit (fun Ω N => leftInsertion β θ Complex.I N Ω) atTop atTop (-2 * Complex.I) := by
  intro β θ
  have hb : HasDerivAt β 1 (Complex.normSq Complex.I) := (hasDerivAt_id _).sub_const 2
  have hn : β (Complex.normSq Complex.I) < 0 := by norm_num [β]
  have hphase : θ + Complex.I.arg = 0 := by rw [Complex.arg_I]; dsimp [θ]; ring
  constructor
  · apply (left_negative_limit_iff θ Complex.I_ne_zero hb hn _).2
    refine ⟨fun N hN => ?_, by simp⟩
    have hangle : θ + Real.pi + Complex.I.arg = 2 * Real.pi * ((1 : ℤ) : ℝ) / (2 : ℕ) := by
      push_cast
      linarith
    rw [hangle, ne_eq, strictSum_rat_eq_zero_iff 1 (q := 2) (by decide) (by decide) hN]
    rintro ⟨_, hdvd⟩
    omega
  · have h := left_cutoff_first θ Complex.I_ne_zero hb
    rw [hphase] at h
    simpa [value, map_ofNat, Complex.conj_I] using h

end LeanHEP.Topics.StrongCP.Audits.R001_127
