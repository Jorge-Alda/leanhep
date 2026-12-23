/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_110

/-!
# Concrete witnesses and boundary checks for three-flavour chiral vacuum curvature

R001-110, auditing T001-110 for Ai:2020ptm (`CPlimits.tex` L1630–1648, L1663–1678, L2140–2171;
`Ai:2020ptm#CLAIM-04`, `#EQ-29`) and Ai:2025quf (`clearingcomment.tex` L184–189;
`Ai:2025quf#EQ-05`).
Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.

We verify concrete non-vacuous instances and boundary behavior across T001-110:
1. Concrete non-degenerate parameters `f = 1, B = 1, lam = 1, m = ![1, 2, 6]`:
   `susceptibility (coeff 1 1 m) (strength 1 1) = 6 / 13` (strictly below `C = 2` and `A 0 = 1`),
   `strong_coupling` gives `Tendsto (fun lam => susceptibility (coeff 1 1 m) (strength 1 lam)) atTop (𝓝 (3 / 5))`,
   and `aligned_branch` produces a local strict-minimum branch `x` with slope `0` and curvature
   `6 / 13` at `q = 0` whose energy `E := energy (coeff 1 1 m) (strength 1 1) x` satisfies
   `theta_choice` at `barα = 1` (first `θ`-derivative `0` and second `θ`-derivative `6 / 13` at
   `θ = -1`) and `cancelling_choice` (second `θ`-derivative `0` for all `θ`).
2. Concrete singlet-to-frozen factor at `f = 2, lam = 3`:
   `deriv (deriv (fun q => -(strength 2 3) * Real.cos q)) 0 = 96` (via `frozen_curvature 2 3`) and
   `deriv (deriv (T001_96.singletPotential 2 3)) 0 = 144` (`(2 * 3 / 2^2) * 96`, matching
   `12 * 3 * 2^2 = 144` rather than the printed `8 * 3 * 2^2 = 96`).
3. Boundary and Lean `0⁻¹ = 0` checks:
   at `lam = 0` (`C = 0`), `susceptibility` vanishes; for `f = 1, B = 1, lam = 1, m = ![1, 2, 6]`
   with coordinate `0` updated to `t`, `vanishing_mass` gives the right-hand limit `0` along
   `𝓝[>] 0`. At the endpoint the public susceptibility equals zero. The original reciprocal
   expression, retained as `inverseSusceptibility`, gives `6 / 7` since `0⁻¹ = 0`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_110

noncomputable section

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_96
open LeanHEP.Topics.StrongCP.Extensions.T001_99
open LeanHEP.Topics.StrongCP.Extensions.T001_110

/-- Concrete non-degenerate aligned-branch witness at `f = 1, B = 1, lam = 1, m = ![1, 2, 6]`:
`susceptibility = 6 / 13`, `strong_coupling` limit along `lam → +∞` is `3 / 5`, and
`aligned_branch` yields a strict local-minimum branch `x` near `q = 0` with slope `0` and
curvature `6 / 13` at `q = 0` whose energy `E := energy (coeff 1 1 m) (strength 1 1) x` exhibits
`theta_choice` (`θ = -1`, curvature `6 / 13`) and `cancelling_choice` (curvature `0` for all `θ`)
at `barα = 1`. -/
theorem witness_aligned_branch_concrete :
    let m : Angles := ![1, 2, 6]
    susceptibility (coeff 1 1 m) (strength 1 1) = 6 / 13 ∧
    Tendsto (fun lam => susceptibility (coeff 1 1 m) (strength 1 lam)) atTop (𝓝 (3 / 5)) ∧
    ∃ x : ℝ → Angles, x 0 = 0 ∧
      (∀ᶠ q in 𝓝 (0 : ℝ), stationary 1 1 1 q m 0 (x q) ∧
        ∀ᶠ y in 𝓝 (x q), y ≠ x q →
          energy (coeff 1 1 m) (strength 1 1) x q <
            potential (coeff 1 1 m) (strength 1 1) q y) ∧
      HasDerivAt (energy (coeff 1 1 m) (strength 1 1) x) 0 0 ∧
      HasDerivAt (deriv (energy (coeff 1 1 m) (strength 1 1) x)) (6 / 13) 0 ∧
      (deriv (fun θ => energy (coeff 1 1 m) (strength 1 1) x (θ + 1)) (-1) = 0 ∧
        deriv (deriv (fun θ => energy (coeff 1 1 m) (strength 1 1) x (θ + 1))) (-1) = 6 / 13) ∧
      ∀ θ : ℝ, deriv (deriv (fun _ : ℝ => energy (coeff 1 1 m) (strength 1 1) x (-1 + 1))) θ = 0 := by
  intro m
  have hm : ∀ i : Fin 3, 0 < m i := by
    intro i; fin_cases i <;> norm_num [m]
  have hsusc : susceptibility (coeff 1 1 m) (strength 1 1) = 6 / 13 := by
    norm_num [susceptibility, coeff, strength, m]
  have hstrong_val : (∑ i : Fin 3, (coeff 1 1 m i)⁻¹)⁻¹ = 3 / 5 := by
    simp [coeff, m, Fin.sum_univ_three]
    norm_num
  have hstrong : Tendsto (fun lam => susceptibility (coeff 1 1 m) (strength 1 lam)) atTop (𝓝 (3 / 5)) := by
    simpa [hstrong_val] using strong_coupling (f := 1) (B := 1) (m := m) one_pos one_pos hm
  obtain ⟨x, hx0, hmin, hd1, hd2⟩ :=
    aligned_branch (f := 1) (B := 1) 1 m one_pos one_pos hm
  rw [hsusc] at hd2
  exact ⟨hsusc, hstrong, x, hx0, hmin, hd1, hd2,
    theta_choice _ 1 (6 / 13) hd1 hd2,
    fun θ => (cancelling_choice _ 1 θ).2⟩

/-- Concrete singlet-to-frozen check at `f = 2, lam = 3`:
`deriv (deriv (fun q => -(strength 2 3) * Real.cos q)) 0 = 96` (by `frozen_curvature`) and
`deriv (deriv (singletPotential 2 3)) 0 = 144` (`(2 * 3 / 2^2) * 96` by `singlet_to_frozen`). -/
theorem witness_singlet_to_frozen :
    deriv (deriv (fun q => -(strength 2 3) * Real.cos q)) 0 = 96 ∧
    deriv (deriv (singletPotential 2 3)) 0 = 144 := by
  have hfr : deriv (deriv (fun q => -(strength 2 3) * Real.cos q)) 0 = 96 := by
    rw [frozen_curvature]
    norm_num [strength]
  have hsing : deriv (deriv (singletPotential 2 3)) 0 = 144 := by
    rw [singlet_to_frozen (by norm_num : (0 : ℝ) < 2) 3, hfr]
    norm_num
  exact ⟨hfr, hsing⟩

/-- Boundary and Lean `0⁻¹ = 0` checks at `f = 1, B = 1, m = ![1, 2, 6]`:
1. At `lam = 0`, `susceptibility` vanishes.
2. At `lam = 1`, the right-hand limit and the public endpoint value are zero.
   The reciprocal expression gives `6 / 7` at that endpoint. -/
theorem witness_degenerate_boundaries_and_junk_inv :
    let m : Angles := ![1, 2, 6]
    susceptibility (coeff 1 1 m) (strength 1 0) = 0 ∧
    Tendsto (fun t => susceptibility (coeff 1 1 (Function.update m 0 t)) (strength 1 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    susceptibility (coeff 1 1 (Function.update m 0 0)) (strength 1 1) = 0 ∧
    inverseSusceptibility (coeff 1 1 (Function.update m 0 0)) (strength 1 1) = 6 / 7 := by
  intro m
  have hm : ∀ j : Fin 3, j ≠ 0 → 0 < m j := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · norm_num [m]
    · norm_num [m]
  refine ⟨?_, vanishing_mass 1 0 m one_pos one_pos hm, ?_, ?_⟩
  · simp [susceptibility, strength]
  · simp [susceptibility, coeff]
  · simp [inverseSusceptibility, coeff, strength, m, Fin.sum_univ_three]
    norm_num

end
end LeanHEP.Topics.StrongCP.Audits.R001_110
