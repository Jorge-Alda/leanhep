import LeanHEP.Topics.StrongCP.Extensions.T001_196

/-! # Local second moments and conditioning

For a working copy of Ai:2024cnp, `reply_to_recents.tex` line 92, replace the
sentence beginning “In contrast, the local susceptibility” with the following
model-specific qualification.

```latex
A nonzero local susceptibility in a fixed sector alone does not establish
independence of the order of limits. In the factorized dilute gas with
activity $\kappa>0$, fixed window volume $V>0$ and uniform angle $\theta$,
the connected second moment per unit window volume tends to $2\kappa$ at
fixed total charge as the exterior grows. Summing all sectors first gives
$2\kappa\cos\theta$. These values agree exactly for $\theta\in 2\pi\mathbb Z$.
```

The two-point Fourier test below separates nonzero unrestricted normalization
from the ability to condition on a particular charge.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_196

open Filter Topology MeasureTheory
open LeanHEP.Topics.StrongCP.Extensions.T001_185
open LeanHEP.Topics.StrongCP.Extensions.T001_196

/-- At unit activity and window volume, angle π/2 and fixed charge one,
the two exterior limits are 2. The unrestricted values are −4 and 0. -/
theorem quarter_turn :
    Tendsto (fun W => Gas.fixedRaw 1 1 W (Real.pi / 2) 1) atTop (𝓝 2) ∧
    Tendsto (fun W => Gas.fixedConnected 1 1 W (Real.pi / 2) 1) atTop (𝓝 2) ∧
    ∀ W, Gas.fullRaw 1 1 W (Real.pi / 2) = -4 ∧
      GasFull.localConnected 1 1 W (Real.pi / 2) (Real.pi / 2) = 0 := by
  have hf := Gas.fixed_limits (κ := 1) (V := 1) zero_lt_one zero_lt_one (Real.pi / 2) 1
  refine ⟨by simpa using hf.1, by simpa using hf.2, fun W => ?_⟩
  have h := Gas.full_values (V := 1) zero_lt_one 1 W (Real.pi / 2)
  norm_num at h
  exact h

noncomputable section

/-- Each of the two opposite points carries one unit of mass. -/
abbrev pair : Measure Circle := Measure.dirac 1 + Measure.dirac (-1)

lemma pair_ne_zero : pair ≠ 0 := by
  intro h
  have hm := congrArg (fun μ : Measure Circle => μ Set.univ) h
  simp [pair] at hm

/-- The weighted sum has a nonzero denominator even though the multiplier
at charge one vanishes. -/
theorem pair_normalization (A B θ : ℝ) :
    weightedNumerator pair A B θ 0 ≠ 0 ∧ fourierMultiplier pair 1 = 0 := by
  refine ⟨weightedNumerator_zero_ne pair pair_ne_zero A B θ, ?_⟩
  unfold fourierMultiplier pair
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp

lemma point_support (x y : Circle) : x ∈ (Measure.dirac y).support ↔ x = y := by
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h
    by_contra hne
    have hu := h ({y}ᶜ) (isClosed_singleton.isOpen_compl.mem_nhds hne)
    simp at hu
  · rintro rfl U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

/-- At unit activity and window volume the weighted connected moment tends
to 2 precisely when the inverse angular phase is one of the two atoms. -/
theorem pair_limit (θ : ℝ) :
    Tendsto (fun B => weightedMoment pair 1 B θ 2 - weightedMoment pair 1 B θ 1 ^ 2)
      atTop (𝓝 2) ↔ (Circle.exp θ)⁻¹ = 1 ∨ (Circle.exp θ)⁻¹ = -1 := by
  have h := weighted_gas_connected_limit_iff pair pair_ne_zero
    (κ := 1) (V := 1) zero_lt_one zero_lt_one θ
  simpa [pair, Measure.support_add, point_support] using h

end

end LeanHEP.Topics.StrongCP.Audits.R001_196
