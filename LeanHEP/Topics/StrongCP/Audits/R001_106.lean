/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_106

/-!
# Concrete witnesses and boundary checks for rotated contours and finite spectral kernels

R001-106, auditing T001-106 for Ai:2020ptm (`CPlimits.tex` L475–487, L528–562, L812–884;
`Ai:2020ptm#DEF-05`, `#EQ-21`, `#EQ-26`, `#EQ-27`, `#ASSUMP-10`).
Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.

We check concrete non-vacuous instances across all four parts of T001-106:
1. Rotated Clifford anticommutators and failure of the unscaled L822 relation in the
   concrete `4×4` matrix algebra `sourceGamma` at `v = π/3`.
2. Concrete `2×2` block evaluations at `v = 0, r = 0, b = 3` above threshold (`k = 5`,
   confirming the opposite sign of `i √(-D)`), below threshold (`k = 0`), and at the
   branch point `k = 3` (no local holomorphic square root).
3. Concrete Gaussian packet pairings with `a = b = 1`: boundary `v = π/4` separation
   (constant packets `(1, 1)` are non-Lebesgue-integrable yet ordinarily convergent with
   the Euclidean value, whereas `(X, 1)` fails ordinary convergence), decaying contour
   `v = π/3` (`(X, 1)` integrable and `(1, 1)` integral equal to `√π`), and reversed
   orientation `c = -1` (giving `-√π`).
4. A non-normal `2×2` matrix `M = !![2, 1; 0, 3]` with non-orthogonal eigenvectors
   `u = (![1, 0], ![1, 1])` and invertible non-identity Gram matrix `modeGram u l = !![1, 1; 0, 1]`
   showing that uncorrected `modeSum` gives `5/6` in entry `0` on `![1, 1]` (instead of
   the true inverse entry `1/3`) while `correctedAdjoints` restores the exact two-sided
   inverse, plus the Lean `0⁻¹ = 0` guard check on `modeKernel`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_106

noncomputable section

open Complex MeasureTheory Matrix
open LeanHEP.Topics.StrongCP.Extensions.T001_95
open LeanHEP.Topics.StrongCP.Extensions.T001_106

/-- Concrete nontrivial-ring witness in `sourceGamma` at `v = π / 3`:
`{gammaUp 0, gammaUp 0} = 2 exp(2πi/3) • 1` while `{gammaUp 1, gammaUp 1} ≠ metricUp 1 1 • 1`. -/
theorem witness_sourceGamma_clifford :
    let v := Real.pi / 3
    gammaUp sourceGamma v 0 * gammaUp sourceGamma v 0 +
        gammaUp sourceGamma v 0 * gammaUp sourceGamma v 0 =
      (2 * Complex.exp (2 * (v : ℂ) * I)) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) ∧
    gammaUp sourceGamma v 1 * gammaUp sourceGamma v 1 +
        gammaUp sourceGamma v 1 * gammaUp sourceGamma v 1 ≠
      metricUp v 1 1 • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  intro v
  refine ⟨?_, printed_clifford_fails sourceGamma v⟩
  simpa [metricUp] using rotated_clifford sourceGamma v 0 0

/-- Concrete `2×2` block branch checks at `v = 0, r = 0, b = 3`:
above threshold (`k = 5`) gives `csqrt D = 4` vs `i csqrt(-D) = -4`; below threshold (`k = 0`)
gives `csqrt D = 3i`; at threshold (`k = 3`) `D = 0` and no local holomorphic square root exists. -/
theorem witness_block_thresholds :
    (radicand 0 5 0 3 = 16 ∧ csqrt (radicand 0 5 0 3) = 4 ∧
      I * csqrt (-radicand 0 5 0 3) = -4) ∧
    (radicand 0 0 0 3 = -9 ∧ csqrt (radicand 0 0 0 3) = 3 * I) ∧
    (radicand 0 3 0 3 = 0 ∧
      ¬ ∃ f : ℂ → ℂ, DifferentiableAt ℂ f (3 : ℂ) ∧
        (fun z => f z ^ 2) =ᶠ[nhds (3 : ℂ)] (fun z => z ^ 2 - ((0 ^ 2 + 3 ^ 2 : ℝ) : ℂ))) := by
  have hab := above_threshold (k := 5) (r := 0) (b := 3) (by norm_num)
  have hbe := below_threshold (k := 0) (r := 0) (b := 3) (by norm_num)
  have hs16 : Real.sqrt (5 ^ 2 - (0 ^ 2 + 3 ^ 2)) = 4 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hs9 : Real.sqrt (0 ^ 2 + 3 ^ 2 - 0 ^ 2) = 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, threshold_branch_point (k := 3) (r := 0) (b := 3) (by norm_num) (by norm_num)⟩⟩
  · rw [radicand_zero]; norm_num
  · rw [hab.1, hs16]; norm_num
  · rw [hab.2, hab.1, hs16]; norm_num
  · rw [radicand_zero]; norm_num
  · rw [hbe, hs9]; push_cast; ring
  · rw [radicand_zero]; norm_num

/-- Concrete Gaussian packet convergence boundaries with widths `a = b = 1`:
at `v = π/4`, constant packets `(1, 1)` are non-Lebesgue-integrable yet ordinarily convergent
with the Euclidean value, while `(X, 1)` fails ordinary convergence; at `v = π/3`, `(X, 1)`
is Lebesgue integrable and `(1, 1)` integrates to `√π`; at `c = -1`, `ray 1 1 (-1)` integrates
to `-√π`. -/
theorem witness_packet_boundaries :
    (¬ Integrable (pairingIntegrand (contour (Real.pi / 4)) 1 1 1 1) ∧
      Ordinary (pairingIntegrand (contour (Real.pi / 4)) 1 1 1 1)
        (∫ t, pairingIntegrand 1 1 1 1 1 t)) ∧
    ¬ (∃ I0, Ordinary (pairingIntegrand (contour (Real.pi / 4)) 1 1 Polynomial.X 1) I0) ∧
    (Integrable (pairingIntegrand (contour (Real.pi / 3)) 1 1 Polynomial.X 1) ∧
      (∫ t, pairingIntegrand (contour (Real.pi / 3)) 1 1 1 1 t) = (Real.sqrt Real.pi : ℂ)) ∧
    (∫ t, ray 1 (1 : Polynomial ℂ) (-1) t) = -(Real.sqrt Real.pi : ℂ) := by
  have hpi := Real.pi_pos
  have hdom11 := packet_domain (a := 1) (b := 1) (v := Real.pi / 4)
    one_pos one_pos one_ne_zero one_ne_zero (by linarith) (by linarith)
  have hdomX1 := packet_domain (a := 1) (b := 1) (v := Real.pi / 4)
    one_pos one_pos Polynomial.X_ne_zero one_ne_zero (by linarith) (by linarith)
  have hdom3 := packet_domain (a := 1) (b := 1) (v := Real.pi / 3)
    one_pos one_pos Polynomial.X_ne_zero one_ne_zero (by linarith) (by linarith)
  have hre4 : 0 < (contour (Real.pi / 4)).re := by
    rw [(contour_coordinates (Real.pi / 4)).1, Real.sin_pi_div_four]
    positivity
  have hsq4 : (contour (Real.pi / 4) ^ 2).re = 0 :=
    (angle_decay (v := Real.pi / 4) (by linarith) (by linarith)).2.mpr rfl
  have heuc : (∫ t, ray 1 (1 : Polynomial ℂ) 1 t) = (Real.sqrt Real.pi : ℂ) := by
    simpa [Polynomial.C_1] using real_axis_constant one_pos 1
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [hdom11.1]; linarith
  · have hpair : ∀ c, pairingIntegrand c 1 1 1 1 = ray 1 (Polynomial.C 1) c := by
      intro c
      funext t
      unfold pairingIntegrand
      rw [pair_formula]
      norm_num
    rw [hpair (contour (Real.pi / 4)), hpair 1]
    exact boundary_pos one_pos hre4 hsq4 1
  · rw [hdomX1.2]
    simp [Polynomial.natDegree_X]
  · rw [hdom3.1]; linarith
  · rw [packet_preserved one_pos one_pos 1 1 (by linarith) (by linarith)]
    have hpair1 : pairingIntegrand 1 1 1 1 1 = ray 1 (1 : Polynomial ℂ) 1 := by
      funext t
      unfold pairingIntegrand
      rw [pair_formula]
      norm_num
    rw [hpair1, heuc]
  · rw [ray_reverse, heuc]

/-- Concrete 2D non-normal eigenbasis witness (`M = !![2, 1; 0, 3]`, eigenvectors
`u 0 = ![1, 0]` and `u 1 = ![1, 1]`, standard coordinate functionals `l i x = x i`):
`modeGram u l = !![1, 1; 0, 1]`, uncorrected `modeSum` gives `5/6` in entry `0` on
`![1, 1]` (whereas `T ![1, 1] = 3 • ![1, 1]` gives true inverse entry `1/3`), while
`correctedAdjoints` gives the exact two-sided inverse on `Fin 2 → ℂ`. Also confirms
`modeKernel` silently drops `d = 0` via `0⁻¹ = 0`. -/
theorem witness_nonorthonormal_2d_and_zero_guard :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 0, 3]
    let T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.toLin' M
    let u : Fin 2 → (Fin 2 → ℂ) := ![ ![1, 0], ![1, 1] ]
    let d : Fin 2 → ℂ := ![2, 3]
    let l : Fin 2 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ := fun i => LinearMap.proj i
    (LinearIndependent ℂ u ∧ (∀ i, T (u i) = d i • u i) ∧
      modeGram u l = !![1, 1; 0, 1] ∧
      modeSum u d l ![1, 1] 0 = 5 / 6 ∧
      (∀ x : Fin 2 → ℂ, T (modeSum u d (correctedAdjoints u l) x) = x ∧
        modeSum u d (correctedAdjoints u l) (T x) = x)) ∧
    modeKernel (fun _ : Unit => (0 : ℂ)) (fun _ => 1) (fun _ => 1) = 0 := by
  intro M T u d l
  have hu : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [u, Fin.sum_univ_two] at h0 h1
    fin_cases i
    · show g 0 = 0; linear_combination h0 - h1
    · exact h1
  have hd : ∀ i, d i ≠ 0 := fun i => by fin_cases i <;> norm_num [d]
  have hT : ∀ i, T (u i) = d i • u i := by
    intro i
    fin_cases i <;> ext j <;> fin_cases j <;>
      simp [T, M, u, d, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hG : modeGram u l = !![1, 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [modeGram, u, l]
  have hdet : IsUnit (modeGram u l).det := by
    rw [hG, Matrix.det_fin_two]
    norm_num
  have hspan : ∀ x : Fin 2 → ℂ, x ∈ Submodule.span ℂ (Set.range u) := by
    intro x
    have hx : x = (x 0 - x 1) • u 0 + x 1 • u 1 := by
      ext j
      fin_cases j <;> simp [u]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))
  refine ⟨⟨hu, hT, hG, ?_, fun x => modeSum_gram_inverse hu hd hT l hdet x (hspan x)⟩, ?_⟩
  · simp [modeSum, u, d, l, Fin.sum_univ_two]
    norm_num
  · simp [modeKernel]

end
end LeanHEP.Topics.StrongCP.Audits.R001_106
