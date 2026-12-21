import LeanHEP.Topics.StrongCP.Extensions.T001_94

/-!
# The inverse at a repeated root of the Dirac matrix

The eigenvalue equation and printed columns in Appendix A of Ai:2020ptm are
registered as EQ-35 (CPlimits.tex, lines 2351–2421). The provenance record
for `jordan_defect_at_degenerate` points to EQ-01, the instanton-background
propagator at lines 953–956.

The repeated root can occur away from the pole of the inverse. At unit real
and imaginary mass components and unit rest momentum, the nilpotent part
contributes to the inverse even though the totalized projector sum loses it.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_94

open LeanHEP.Topics.StrongCP.Extensions.T001_94

/-- At the repeated root the projectors each reduce to half the identity. -/
theorem projectors_at_zero_root (k : Fin 4 → ℝ) (mI : ℝ) :
    Pminus k mI 0 = (1 / 2 : ℂ) • 1 ∧ Pplus k mI 0 = (1 / 2 : ℂ) • 1 := by
  simp [Pminus, Pplus]

/-- At unit rest momentum with both mass components equal to one, the
two-sided inverse is `-(N + 1)`. The reciprocal-eigenvalue sum at the only
root, zero, gives `-1` and misses the nonzero nilpotent part. -/
theorem repeated_root_off_pole :
    let k : Fin 4 → ℝ := ![1, 0, 0, 0]
    let N := diracN k 1
    let M := diracM k 1 1
    kSq k = 1 ∧ kSq k ≠ 1 ^ 2 + 1 ^ 2 ∧
      M * -(N + 1) = 1 ∧ -(N + 1) * M = 1 ∧
      ((-1 : ℂ)⁻¹ • Pminus k 1 0 + (-1 : ℂ)⁻¹ • Pplus k 1 0) = -1 ∧
      -(N + 1) ≠ -1 := by
  intro k N M
  have hk : kSq k = 1 := by norm_num [k, kSq]
  obtain ⟨hN₂, hN, _⟩ := jordan_defect_at_degenerate (k := k) (mR := 1) (mI := 1)
    (by simpa using hk) (Or.inr one_ne_zero)
  change N * N = 0 at hN₂
  change N ≠ 0 at hN
  have hM : M = N - 1 := by simp [M, N, diracM_eq_diracN]
  obtain ⟨hminus, hplus⟩ := projectors_at_zero_root k 1
  refine ⟨hk, by norm_num [hk], ?_, ?_, ?_, ?_⟩
  · simp [hM, sub_mul, mul_add, hN₂]
  · simp [hM, mul_sub, add_mul, hN₂]
  · rw [hminus, hplus, ← smul_add, ← add_smul]
    norm_num
  · simpa using hN

end LeanHEP.Topics.StrongCP.Audits.R001_94
