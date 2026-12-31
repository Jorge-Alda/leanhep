import LeanHEP.Topics.ContinuumQCD.Extensions.T002_23

/-!
# A first derivative that normalization misses

For the inverse fourth power of the Euclidean norm in four dimensions, choose
the value 7 on the standard bump. A first derivative at zero can still change
the value on a cutoff coordinate function by −3.
-/

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_23

open YM (E4)
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_23

/-- Two extensions of order at most one agree on every test equal to one near zero.
The test for the first coordinate separates them by a signed amount. -/
theorem normalized_pair :
    ∃ T S : TestFn ℝ →ₗ[ℝ] ℝ,
      IsExtensionOfOrder (fun x : E4 => ‖x‖⁻¹ ^ 4) 1 T ∧
      IsExtensionOfOrder (fun x : E4 => ‖x‖⁻¹ ^ 4) 1 S ∧
      T (stdOneNearOrigin ℝ) = 7 ∧
      (∀ ψ : TestFn ℝ, IsOneNearOrigin ψ → S ψ = T ψ) ∧
      (S - T) (basisTestFn ℝ (Function.update (0 : MultiIdx) 0 1)) = -3 := by
  obtain ⟨T, hT, h7⟩ := singularity_obstruction_example.2.2
    (stdOneNearOrigin ℝ) stdOneNearOrigin_isOneNearOrigin 7
  let e : MultiIdx := Function.update (0 : MultiIdx) 0 1
  have he : e ∈ multiIdxLe 1 := by
    rw [mem_multiIdxLe]
    simp [e, multiDeg, Fin.sum_univ_four]
  have hne : (0 : MultiIdx) ≠ e := by
    intro h
    have := congrFun h 0
    simp [e] at this
  let c : MultiIdx → ℝ := fun α => if α = e then -3 else 0
  refine ⟨T, T + deltaCombo 1 c, hT, isExtensionOfOrder_add_deltaCombo hT c, h7, ?_, ?_⟩
  · intro ψ hψ
    rw [LinearMap.add_apply, deltaCombo_apply_isOneNearOrigin 1 c hψ]
    simp [c, hne]
  · rw [add_sub_cancel_left, deltaCombo_basisTestFn c he]
    simp [c]

end LeanHEP.Topics.ContinuumQCD.Audits.R002_23
