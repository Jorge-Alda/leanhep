import LeanHEP.Topics.StrongCP.Extensions.T001_55

/-!
# Adversarial Audit Witness for R001-55 (Auditing T001-55)

Concrete non-vacuity and separation witnesses for `LeanHEP.Topics.StrongCP.Extensions.T001_55`:
1. Non-vacuity of `sectors_eq_besselI_of_ansatz` at `diagModel 0` with `f k _ = if k = 0 then 1 else 0`.
2. Strict separation between `WeakAnsatz` and `SmallVolumeAnsatz` at `diagModel 2` (`c = 2 ≠ 0`).
3. Essentiality of `SlopeDominated` via `spike` / `spikeF`, which satisfies `SmallVolumeAnsatz`,
   right-differentiability of every `spikeF k`, and slice `ℓ¹`-summability, yet fails
   right-differentiability of `Ω ↦ genFun spike 0 Ω` at `Ω = 0`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_55

open LeanHEP.Topics.StrongCP.SmallVolume
open LeanHEP.Topics.StrongCP.GenFun
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open Set

/-- Concrete non-vacuity witness for `sectors_eq_besselI_of_ansatz`:
`diagModel 0` satisfies `SubvolumeConvolution`, slice `ℓ¹`-summability, `SmallVolumeAnsatz`,
`f 0 0 = 1`, right-differentiability of every `f k`, and `SlopeDominated`, yielding
`diagModel 0 n Ω = besselI n 0` for all `n : ℤ` and `Ω ≥ 0`. -/
theorem witness_smallVolumeAnsatz_nonvacuous :
    let f : ℕ → ℝ → ℝ := fun k _ => if k = 0 then 1 else 0
    SubvolumeConvolution (diagModel 0) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖diagModel 0 n Ω‖) ∧
    SmallVolumeAnsatz (diagModel 0) f ∧
    f 0 0 = 1 ∧
    (∀ k : ℕ, DifferentiableWithinAt ℝ (f k) (Ici 0) 0) ∧
    SlopeDominated (diagModel 0) ∧
    (∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → diagModel 0 n Ω = besselI n 0) := by
  intro f
  have hconv : SubvolumeConvolution (diagModel 0) := diagModel_convolution 0
  have hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖diagModel 0 n Ω‖ :=
    fun Ω _ => diagModel_slice_summable 0 Ω
  have hA : SmallVolumeAnsatz (diagModel 0) f := by
    intro n Ω _
    by_cases hn : n = 0
    · subst hn; simp [diagModel, f]
    · have hk : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
      simp [diagModel, f, hn, hk]
  have hf0 : f 0 0 = 1 := by simp [f]
  have hf : ∀ k : ℕ, DifferentiableWithinAt ℝ (f k) (Ici 0) 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simpa [f] using (differentiableWithinAt_const (1 : ℝ) (s := Ici (0 : ℝ)) (x := (0 : ℝ)))
    · simpa [f, hk] using (differentiableWithinAt_const (0 : ℝ) (s := Ici (0 : ℝ)) (x := (0 : ℝ)))
  have hdom : SlopeDominated (diagModel 0) := diagModel_slopeDominated 0
  have hcls : ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → diagModel 0 n Ω = besselI n 0 := by
    intro n Ω hΩ
    have h := sectors_eq_besselI_of_ansatz (diagModel 0) f hconv hsum hA hf0 hf hdom n Ω hΩ
    simpa [f] using h
  exact ⟨hconv, hsum, hA, hf0, hf, hdom, hcls⟩

/-- Concrete separation witness at `c = 2` (`diagModel 2`) and domination counterexample (`spike`):
- `diagModel 2` satisfies `WeakAnsatz` and `SlopeDominated`, has `genFunH = 2`, equals
  `Real.exp (2 * Ω) * besselI n 0` for `Ω ≥ 0`, and satisfies `SmallVolumeAnsatz` for no `f`
  with `f 0` right-differentiable at `0`.
- `spike` satisfies `SmallVolumeAnsatz spike spikeF`, right-differentiability of `spikeF k`,
  and slice summability, yet `Ω ↦ genFun spike 0 Ω` is not right-differentiable at `0`. -/
theorem witness_weakAnsatz_and_spike_separation :
    WeakAnsatz (diagModel 2) (fun Ω => Real.exp (2 * Ω)) (fun _ _ => 0) ∧
    SlopeDominated (diagModel 2) ∧
    (∀ φ : ℝ, genFunH (diagModel 2) φ = 2) ∧
    (∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → diagModel 2 n Ω = Real.exp (2 * Ω) * besselI n 0) ∧
    (∀ f : ℕ → ℝ → ℝ, SmallVolumeAnsatz (diagModel 2) f →
      ¬ DifferentiableWithinAt ℝ (f 0) (Ici 0) 0) ∧
    SmallVolumeAnsatz spike spikeF ∧
    (∀ k : ℕ, DifferentiableWithinAt ℝ (spikeF k) (Ici 0) 0) ∧
    (∀ Ω : ℝ, Summable fun n : ℤ => ‖spike n Ω‖) ∧
    ¬ DifferentiableWithinAt ℝ (fun Ω => genFun spike 0 Ω) (Ici 0) 0 := by
  refine ⟨diagModel_weakAnsatz 2, diagModel_slopeDominated 2, fun φ => diagModel_genFunH 2 φ,
    fun n Ω hΩ => diagModel_eq_exp_mul_besselI 2 n hΩ,
    fun f hA => diagModel_not_ansatz (by norm_num) f hA,
    spike_ansatz, spikeF_differentiableWithinAt, spike_summable,
    spike_not_differentiableWithinAt⟩

end LeanHEP.Topics.StrongCP.Audits.R001_55
