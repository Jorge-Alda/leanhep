/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_40
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Boundary-dependent winding integrals on the unit cube (`T001-52`)

`Ai:2024cnp#CLAIM-05` (`reply_to_recents.tex:L159`) says that for Yang–Mills
fields with given initial and final configurations the winding number
`(1/16π²)∫ F F̃` "is not fixed modulo an integer since topological flux can go
through the timelike surfaces", unlike the rotor. T001-40 modelled that flux
by an added free real parameter (`RotorWinding.FluxWindings`). Here the flux
is computed from an explicit Abelian field on the oriented unit cube
`[0,1]⁴` with coordinates `(t, x, y, z)` (indices `0, 1, 2, 3`), using the
ansatz `A = f(t) dx + g(t) y dz` and the family `f = t(1-t)`, `g = c t f`,
`c ∈ ℝ`.

1. **Normalization.** With the Levi-Civita symbol `levi` (`levi 0 1 2 3 = 1`,
   `levi_0123`) and `Pf(F) = F₀₁F₂₃ - F₀₂F₁₃ + F₀₃F₁₂`, every antisymmetric
   `F` has `Σ ε^{μνρσ} F_{μν} F_{ρσ} = 8 Pf(F)` (`epsContract_eq_pfaff`).
   The file defines `wedgeCoeff F = ¼ Σ ε F F` (the `dt∧dx∧dy∧dz`
   coefficient of `F ∧ F` for `F = ½ F_{μν} dx^μ ∧ dx^ν`) and
   `dualContract F = ½ Σ ε F F` (`F_{μν} F̃^{μν}` with
   `F̃^{μν} = ½ ε^{μνρσ} F_{ρσ}`). Then `wedgeCoeff F = 2 Pf(F)` and
   `dualContract F = 4 Pf(F)` (`wedgeCoeff_eq_pfaff`, `dualContract_eq_pfaff`),
   and `(1/16π²) F F̃ = (1/8π²) wedgeCoeff F` (`dualContract_normalization`).
2. **Field strength from components.** `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`, with
   partial derivatives taken through `deriv`, gives for the ansatz `F₀₁ = f'`,
   `F₀₃ = g' y`, `F₂₃ = g`, all other components with `μ < ν` zero
   (`ansatz_fieldStrength`). Hence `Pf(F) = f' g` and
   `dA ∧ dA = 2 f'(t) g(t) dt ∧ dx ∧ dy ∧ dz`, `F F̃ = 4 f' g`
   (`ansatz_pfaff`, `ansatz_wedgeDensity`, `ansatz_dualContract`).
3. **Cube integral.** `cubeIntegral` is the iterated integral over `[0,1]⁴`
   in the order `t, x, y, z`. For the ansatz it is `∫₀¹ 2 f' g dt`
   (`ansatz_cubeIntegral`). For the family it is `-c/30` (`family_value`),
   and `(1/16π²) ∫ F F̃ = -c/(240π²)` (`family_normalizedWinding`).
4. **Oriented face contributions.** `csCurrent A μ = K^μ = ε^{μνρσ} A_ν ∂_ρ A_σ`.
   For every `A`, `K⁰ = (A∧dA)₁₂₃`, `K¹ = -(A∧dA)₀₂₃`, `K² = (A∧dA)₀₁₃`,
   `K³ = -(A∧dA)₀₁₂`, where `(A∧dA)_{abc} = A_a F_{bc} + A_b F_{ca} + A_c F_{ab}`
   (`csCurrent_eq_cs3`); the signs are those of `ι_{∂_μ}(dt∧dx∧dy∧dz)`.
   The face fluxes `tFlux`, `xFlux`, `yFlux`, `zFlux` integrate `K^μ` at
   `x^μ = 1` minus `K^μ` at `x^μ = 0`, i.e. the outward flux through each
   pair of opposite faces. For the ansatz, `K⁰ = f g`, `K¹ = K³ = 0`,
   `K² = y (g f' - f g')` (`ansatz_csCurrent`). For `C¹` `f`, `g` the cube
   integral equals the sum of the four fluxes (`ansatz_cube_eq_faces`), with
   endpoint term `f(1)g(1) - f(0)g(0)` and `y`-face term `∫₀¹ (g f' - f g')`
   (`ansatz_tFlux`, `ansatz_yFlux`, `ansatz_xFlux`, `ansatz_zFlux`). For the
   family the endpoint, `x` and `z` contributions are `0` and the `y` faces
   give `-c/30` (`family_faces`), all from the timelike face `y = 1`, since
   `K² = 0` at `y = 0` (`ansatz_csCurrent_y_zero`).
5. **Fixed endpoint data.** The family's `A` vanishes on both slices `t = 0`,
   `t = 1` (`family_slice_zero`), yet its cube integrals cover `ℝ`
   (`familyValues_eq_univ`; for the normalized winding,
   `family_normalizedWinding_surj`). For the ansatz, the pullback to a slice
   `t = t₀` is fixed exactly by `f t₀`, `g t₀` (`ansatz_slice`,
   `ansatz_slice_eq_iff`). For any prescribed `f 0`, `f 1`, `g 0`, `g 1`, the
   cube integrals over `C¹` ansatz fields cover `ℝ` (`endpointValues_eq_univ`).
6. **Periodic `y`.** Within the family, `A` takes equal values at `y = 0` and
   `y = 1` for all `t ∈ [0,1]` iff `c = 0` (`family_periodic_iff`), and the same
   holds for `F` (`family_F_periodic_iff`). For any `A`, if `K²` takes equal
   values at `y = 1` and `y = 0` for all real `t, x, z`, the `y` faces cancel
   (`yFlux_eq_zero_of_periodic`). For the ansatz this condition at time `t`
   (for all `x, z`) means `g f' - f g' = 0` (`ansatz_csCurrent_periodic_iff`).
   For `C¹` `f`, `g`, if it holds for all `t ∈ [0,1]`, the cube integral is the
   endpoint term `f(1)g(1) - f(0)g(0)` (`ansatz_value_of_periodic`), so among
   `C¹` ansatz fields with prescribed endpoint values at most one value is
   attainable (`periodic_endpointValues_subset`).
7. **Fixed lateral data.** If the pullbacks of two ansatz fields to the face
   `y = 1` (components `t, x, z`) agree for `t ∈ [0,1]`, then `f₁ = f₂` and
   `g₁ = g₂` on `[0,1]` (`ansatz_lateral_eqOn`), and for `C¹` `f₁`, `f₂` the
   cube integrals agree (`ansatz_value_eq_of_lateral`). Within the family this
   agreement forces `c₁ = c₂` (`family_lateral_determines`).
8. **Comparison with T001-40.** The family's values equal T001-40's
   `FluxWindings 0 1 φi φf` (both are `ℝ`, `familyValues_eq_fluxWindings`),
   and they are not contained in any rotor coset `φf - φi + 2πℤ`
   (`familyValues_not_subset_windingCoset`). In T001-40 the flux was an added
   free parameter. Here it is the computed `y`-face flux `-c/30`, while the
   endpoint term, fixed by the slice data, is `0`.

**Scope honesty.** Everything is Abelian and restricted to the ansatz; no
non-Abelian field, instanton or large gauge transformation is constructed, and
no integer quantization is claimed or refuted for Yang–Mills theory. The
identification of `wedgeCoeff` with the `F ∧ F` coefficient, the relation of
the face fluxes to `∫_{∂C} A ∧ dA` with the outward-normal boundary
orientation, and a general Stokes theorem are standard facts that are not
formalized; the face decomposition is proved only for the ansatz
(`ansatz_cube_eq_faces`), by one-variable integration by parts. Periodic `y`
enters only through the stated equalities at `y = 0` and `y = 1`, not through
a field on a circle. `Ai:2024cnp#ASSUMP-07`, `#ASSUMP-09` and `#LIMIT-08` are
not formalized.

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `reply_to_recents.tex:L159` (`Ai:2024cnp#CLAIM-05`)
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.CubeWinding

open Real RotorWinding

/-! ### Levi-Civita contraction and normalization -/

/-- The Levi-Civita symbol on `Fin 4`, with `levi 0 1 2 3 = 1`, written as
the Vandermonde product `∏_{i<j} (x_j - x_i)` divided by `12`. -/
noncomputable def levi (a b c d : Fin 4) : ℝ :=
  ((b : ℝ) - a) * ((c : ℝ) - a) * ((d : ℝ) - a) * ((c : ℝ) - b) * ((d : ℝ) - b) *
    ((d : ℝ) - c) / 12

/-- The full contraction `Σ ε^{μνρσ} F_{μν} F_{ρσ}`. -/
noncomputable def epsContract (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ ρ, ∑ σ, levi μ ν ρ σ * F μ ν * F ρ σ

/-- The Pfaffian `F₀₁F₂₃ - F₀₂F₁₃ + F₀₃F₁₂`. -/
def pfaff (F : Fin 4 → Fin 4 → ℝ) : ℝ :=
  F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2

/-- Coefficient of `F ∧ F` on `dt ∧ dx ∧ dy ∧ dz` for `F = ½ F_{μν} dx^μ ∧ dx^ν`,
namely `¼ Σ ε^{μνρσ} F_{μν} F_{ρσ}`. -/
noncomputable def wedgeCoeff (F : Fin 4 → Fin 4 → ℝ) : ℝ := epsContract F / 4

/-- `F_{μν} F̃^{μν}` with `F̃^{μν} = ½ ε^{μνρσ} F_{ρσ}`; the indices of `ε` are
those of the symbol, no metric is used. -/
noncomputable def dualContract (F : Fin 4 → Fin 4 → ℝ) : ℝ := epsContract F / 2

theorem levi_0123 : levi 0 1 2 3 = 1 := by
  norm_num [levi]

set_option maxHeartbeats 1000000 in
/-- For antisymmetric `F`, `Σ ε^{μνρσ} F_{μν} F_{ρσ} = 8 · Pf(F)`. -/
theorem epsContract_eq_pfaff (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ μ ν, F ν μ = -F μ ν) :
    epsContract F = 8 * pfaff F := by
  have h00 : F 0 0 = 0 := by have := hF 0 0; linarith
  have h11 : F 1 1 = 0 := by have := hF 1 1; linarith
  have h22 : F 2 2 = 0 := by have := hF 2 2; linarith
  have h33 : F 3 3 = 0 := by have := hF 3 3; linarith
  simp only [epsContract, Fin.sum_univ_four, levi, pfaff]
  rw [hF 1 0, hF 2 0, hF 3 0, hF 2 1, hF 3 1, hF 3 2]
  norm_num
  ring

/-- For antisymmetric `F`, the `F ∧ F` coefficient is `2 · Pf(F)`. -/
theorem wedgeCoeff_eq_pfaff (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ μ ν, F ν μ = -F μ ν) :
    wedgeCoeff F = 2 * pfaff F := by
  rw [wedgeCoeff, epsContract_eq_pfaff F hF]; ring

/-- For antisymmetric `F`, `F_{μν} F̃^{μν} = 4 · Pf(F)`. -/
theorem dualContract_eq_pfaff (F : Fin 4 → Fin 4 → ℝ) (hF : ∀ μ ν, F ν μ = -F μ ν) :
    dualContract F = 4 * pfaff F := by
  rw [dualContract, epsContract_eq_pfaff F hF]; ring

/-- Normalization: `(1/16π²) F_{μν} F̃^{μν} = (1/8π²) · (F ∧ F coefficient)`. -/
theorem dualContract_normalization (F : Fin 4 → Fin 4 → ℝ) :
    dualContract F / (16 * π ^ 2) = wedgeCoeff F / (8 * π ^ 2) := by
  have hπ : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [dualContract, wedgeCoeff]
  field_simp
  ring

/-! ### Field strength of the ansatz `A = f(t) dx + g(t) y dz` -/

/-- The point `(t, x, y, z)`, coordinates indexed `0, 1, 2, 3`. -/
def pt (t x y z : ℝ) : Fin 4 → ℝ := ![t, x, y, z]

/-- Partial derivative along coordinate `μ`. -/
noncomputable def partialDeriv (μ : Fin 4) (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  deriv (fun s => h (Function.update p μ s)) (p μ)

/-- Field strength `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` of components `A ν`. -/
noncomputable def fieldStrength (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  fun μ ν => partialDeriv μ (A ν) p - partialDeriv ν (A μ) p

theorem fieldStrength_antisymm (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength A p ν μ = -fieldStrength A p μ ν := by
  simp only [fieldStrength]; ring

/-- The components of `A = f(t) dx + g(t) y dz`. -/
def ansatz (f g : ℝ → ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun _ => 0, fun p => f (p 0), fun _ => 0, fun p => g (p 0) * p 2]

/-- All components of the field strength of the ansatz: `F₀₁ = f'`,
`F₀₃ = g' y`, `F₂₃ = g`, the others zero. No differentiability hypothesis is
needed, since `deriv (fun s => u s * v) = deriv u * v` holds for every `u`. -/
theorem ansatz_fieldStrength (f g : ℝ → ℝ) (t x y z : ℝ) :
    fieldStrength (ansatz f g) (pt t x y z) =
      ![![0, deriv f t, 0, deriv g t * y],
        ![-deriv f t, 0, 0, 0],
        ![0, 0, 0, g t],
        ![-(deriv g t * y), 0, -g t, 0]] := by
  funext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [fieldStrength, partialDeriv, ansatz, pt, deriv_mul_const_field]

/-- Density of `dA ∧ dA` on `dt ∧ dx ∧ dy ∧ dz`. -/
noncomputable def wedgeDensity (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) : ℝ :=
  wedgeCoeff (fieldStrength A p)

theorem ansatz_pfaff (f g : ℝ → ℝ) (t x y z : ℝ) :
    pfaff (fieldStrength (ansatz f g) (pt t x y z)) = deriv f t * g t := by
  rw [ansatz_fieldStrength]; simp [pfaff]

/-- **`dA ∧ dA = 2 f'(t) g(t) dt ∧ dx ∧ dy ∧ dz`** for the ansatz. -/
theorem ansatz_wedgeDensity (f g : ℝ → ℝ) (t x y z : ℝ) :
    wedgeDensity (ansatz f g) (pt t x y z) = 2 * deriv f t * g t := by
  rw [wedgeDensity, wedgeCoeff_eq_pfaff _ (fun μ ν => fieldStrength_antisymm _ _ μ ν),
    ansatz_pfaff]
  ring

/-- `F_{μν} F̃^{μν} = 4 f'(t) g(t)` for the ansatz. -/
theorem ansatz_dualContract (f g : ℝ → ℝ) (t x y z : ℝ) :
    dualContract (fieldStrength (ansatz f g) (pt t x y z)) = 4 * deriv f t * g t := by
  rw [dualContract_eq_pfaff _ (fun μ ν => fieldStrength_antisymm _ _ μ ν), ansatz_pfaff]
  ring

/-! ### Cube integral -/

/-- Iterated integral over the unit cube `[0,1]⁴`, in the order `t, x, y, z`. -/
noncomputable def cubeIntegral (ρ : (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1, ρ (pt t x y z)

theorem cubeIntegral_of_time (ρ : (Fin 4 → ℝ) → ℝ) (h : ℝ → ℝ)
    (hρ : ∀ t x y z, ρ (pt t x y z) = h t) : cubeIntegral ρ = ∫ t in (0:ℝ)..1, h t := by
  simp [cubeIntegral, hρ]

theorem ansatz_cubeIntegral (f g : ℝ → ℝ) :
    cubeIntegral (wedgeDensity (ansatz f g)) = ∫ t in (0:ℝ)..1, 2 * deriv f t * g t :=
  cubeIntegral_of_time _ _ (fun t x y z => ansatz_wedgeDensity f g t x y z)

/-- `∫₀¹ (d₀ + d₁t + d₂t² + d₃t³ + d₄t⁴) dt`. -/
theorem integral_poly4 (d0 d1 d2 d3 d4 : ℝ) :
    ∫ t in (0:ℝ)..1, (d0 + d1 * t + d2 * t ^ 2 + d3 * t ^ 3 + d4 * t ^ 4) =
      d0 + d1 / 2 + d2 / 3 + d3 / 4 + d4 / 5 := by
  have hF : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
      (fun t => d0 * t + d1 * (t ^ 2 / 2) + d2 * (t ^ 3 / 3) + d3 * (t ^ 4 / 4) +
        d4 * (t ^ 5 / 5))
      (d0 + d1 * x + d2 * x ^ 2 + d3 * x ^ 3 + d4 * x ^ 4) x := by
    intro x _
    have h := (((((hasDerivAt_id' x).const_mul d0).add
      (((hasDerivAt_pow 2 x).div_const 2).const_mul d1)).add
      (((hasDerivAt_pow 3 x).div_const 3).const_mul d2)).add
      (((hasDerivAt_pow 4 x).div_const 4).const_mul d3)).add
      (((hasDerivAt_pow 5 x).div_const 5).const_mul d4)
    convert h using 1
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-! ### Chern–Simons current and oriented face fluxes -/

/-- The Chern–Simons current `K^μ = ε^{μνρσ} A_ν ∂_ρ A_σ`. -/
noncomputable def csCurrent (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (p : Fin 4 → ℝ) : ℝ :=
  ∑ ν, ∑ ρ, ∑ σ, levi μ ν ρ σ * A ν p * partialDeriv ρ (A σ) p

/-- The component of the 3-form `A ∧ dA` on `dx^a ∧ dx^b ∧ dx^c`:
`A_a F_{bc} + A_b F_{ca} + A_c F_{ab}`. -/
noncomputable def cs3 (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (a b c : Fin 4) (p : Fin 4 → ℝ) : ℝ :=
  A a p * fieldStrength A p b c + A b p * fieldStrength A p c a +
    A c p * fieldStrength A p a b

set_option maxHeartbeats 1000000 in
/-- `K^μ` versus the components of `A ∧ dA` (any `A`):
`K⁰ = (A∧dA)₁₂₃`, `K¹ = -(A∧dA)₀₂₃`, `K² = (A∧dA)₀₁₃`, `K³ = -(A∧dA)₀₁₂`. The signs
are those of `ι_{∂_μ}(dt ∧ dx ∧ dy ∧ dz)`. -/
theorem csCurrent_eq_cs3 (A : Fin 4 → (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) :
    csCurrent A 0 p = cs3 A 1 2 3 p ∧ csCurrent A 1 p = -cs3 A 0 2 3 p ∧
      csCurrent A 2 p = cs3 A 0 1 3 p ∧ csCurrent A 3 p = -cs3 A 0 1 2 p := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [csCurrent, cs3, fieldStrength, Fin.sum_univ_four, levi]
      norm_num
      ring

/-- Flux of `K` through the endpoint faces `t = 1` (outward `+t`) and `t = 0`
(outward `-t`). -/
noncomputable def tFlux (A : Fin 4 → (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    (csCurrent A 0 (pt 1 x y z) - csCurrent A 0 (pt 0 x y z))

/-- Flux of `K` through the lateral faces `x = 1` and `x = 0`, outward oriented. -/
noncomputable def xFlux (A : Fin 4 → (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ∫ y in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    (csCurrent A 1 (pt t 1 y z) - csCurrent A 1 (pt t 0 y z))

/-- Flux of `K` through the lateral faces `y = 1` and `y = 0`, outward oriented. -/
noncomputable def yFlux (A : Fin 4 → (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ∫ z in (0:ℝ)..1,
    (csCurrent A 2 (pt t x 1 z) - csCurrent A 2 (pt t x 0 z))

/-- Flux of `K` through the lateral faces `z = 1` and `z = 0`, outward oriented. -/
noncomputable def zFlux (A : Fin 4 → (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1,
    (csCurrent A 3 (pt t x y 1) - csCurrent A 3 (pt t x y 0))

/-- The current of the ansatz: `K⁰ = f g`, `K¹ = 0`, `K² = y (g f' - f g')`,
`K³ = 0`. -/
theorem ansatz_csCurrent (f g : ℝ → ℝ) (t x y z : ℝ) :
    csCurrent (ansatz f g) 0 (pt t x y z) = f t * g t ∧
      csCurrent (ansatz f g) 1 (pt t x y z) = 0 ∧
      csCurrent (ansatz f g) 2 (pt t x y z) = y * (g t * deriv f t - f t * deriv g t) ∧
      csCurrent (ansatz f g) 3 (pt t x y z) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := csCurrent_eq_cs3 (ansatz f g) (pt t x y z)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, cs3, ansatz_fieldStrength]; simp [ansatz, pt]
  · rw [h1, cs3, ansatz_fieldStrength]; simp [ansatz, pt]
  · rw [h2, cs3, ansatz_fieldStrength]; simp [ansatz, pt]; ring
  · rw [h3, cs3, ansatz_fieldStrength]; simp [ansatz, pt]

theorem ansatz_tFlux (f g : ℝ → ℝ) : tFlux (ansatz f g) = f 1 * g 1 - f 0 * g 0 := by
  have h := fun t x y z => (ansatz_csCurrent f g t x y z).1
  simp [tFlux, h]

theorem ansatz_xFlux (f g : ℝ → ℝ) : xFlux (ansatz f g) = 0 := by
  have h := fun t x y z => (ansatz_csCurrent f g t x y z).2.1
  simp [xFlux, h]

theorem ansatz_yFlux (f g : ℝ → ℝ) :
    yFlux (ansatz f g) = ∫ t in (0:ℝ)..1, (g t * deriv f t - f t * deriv g t) := by
  have h := fun t x y z => (ansatz_csCurrent f g t x y z).2.2.1
  simp [yFlux, h]

theorem ansatz_zFlux (f g : ℝ → ℝ) : zFlux (ansatz f g) = 0 := by
  have h := fun t x y z => (ansatz_csCurrent f g t x y z).2.2.2
  simp [zFlux, h]

/-- Integration by parts behind the face decomposition. -/
theorem integral_two_deriv_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ∫ t in (0:ℝ)..1, 2 * deriv f t * g t =
      (f 1 * g 1 - f 0 * g 0) + ∫ t in (0:ℝ)..1, (g t * deriv f t - f t * deriv g t) := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hfc : Continuous f := hfd.continuous
  have hgc : Continuous g := hgd.continuous
  have hf' : Continuous (deriv f) := hf.continuous_deriv_one
  have hg' : Continuous (deriv g) := hg.continuous_deriv_one
  have hparts : ∫ t in (0:ℝ)..1, (deriv f t * g t + f t * deriv g t) = f 1 * g 1 - f 0 * g 0 :=
    intervalIntegral.integral_deriv_mul_eq_sub (fun x _ => (hfd x).hasDerivAt)
      (fun x _ => (hgd x).hasDerivAt) (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)
  have hsplit : ∫ t in (0:ℝ)..1, 2 * deriv f t * g t =
      (∫ t in (0:ℝ)..1, (deriv f t * g t + f t * deriv g t)) +
        ∫ t in (0:ℝ)..1, (g t * deriv f t - f t * deriv g t) := by
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext t; ring
  rw [hsplit, hparts]

/-- **Face decomposition (Stokes) for the ansatz.** For `C¹` `f`, `g`, the cube
integral of `dA ∧ dA` equals the sum of the outward fluxes of `K` through the
eight faces. -/
theorem ansatz_cube_eq_faces {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    cubeIntegral (wedgeDensity (ansatz f g)) =
      tFlux (ansatz f g) + xFlux (ansatz f g) + yFlux (ansatz f g) + zFlux (ansatz f g) := by
  rw [ansatz_cubeIntegral, ansatz_tFlux, ansatz_xFlux, ansatz_yFlux, ansatz_zFlux,
    integral_two_deriv_mul hf hg]
  ring

/-! ### The family `f = t(1-t)`, `g = c t f` -/

/-- `f(t) = t(1 - t)`. -/
def fT (t : ℝ) : ℝ := t * (1 - t)

/-- `g(t) = c t f(t)`. -/
def gT (c t : ℝ) : ℝ := c * t * fT t

theorem fT_contDiff : ContDiff ℝ 1 fT := by unfold fT; fun_prop

theorem gT_contDiff (c : ℝ) : ContDiff ℝ 1 (gT c) := by unfold gT fT; fun_prop

theorem hasDerivAt_fT (t : ℝ) : HasDerivAt fT (1 - 2 * t) t := by
  have h := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)
  convert h using 1
  · funext x; simp [fT]
  · ring

theorem deriv_fT (t : ℝ) : deriv fT t = 1 - 2 * t := (hasDerivAt_fT t).deriv

theorem deriv_gT (c t : ℝ) : deriv (gT c) t = c * (2 * t - 3 * t ^ 2) := by
  have h := ((hasDerivAt_id' t).const_mul c).mul (hasDerivAt_fT t)
  have h' : HasDerivAt (gT c) (c * (2 * t - 3 * t ^ 2)) t := by
    convert h using 1
    · funext x; simp [gT]
    · simp only [fT]; ring
  exact h'.deriv

/-- **Cube integral for the family:** `∫_{[0,1]⁴} dA ∧ dA = -c/30`. -/
theorem family_value (c : ℝ) : cubeIntegral (wedgeDensity (ansatz fT (gT c))) = -c / 30 := by
  rw [ansatz_cubeIntegral]
  have h : ∀ t, 2 * deriv fT t * gT c t =
      0 + 0 * t + 2 * c * t ^ 2 + (-6 * c) * t ^ 3 + 4 * c * t ^ 4 := by
    intro t; rw [deriv_fT]; simp only [gT, fT]; ring
  simp only [h]
  rw [integral_poly4]; ring

/-- **Face contributions for the family.** The endpoint faces and the `x`, `z`
faces contribute `0`; the `y` faces contribute `-c/30` (all of it from `y = 1`,
since `K²` carries a factor `y`). -/
theorem family_faces (c : ℝ) :
    tFlux (ansatz fT (gT c)) = 0 ∧ xFlux (ansatz fT (gT c)) = 0 ∧
      yFlux (ansatz fT (gT c)) = -c / 30 ∧ zFlux (ansatz fT (gT c)) = 0 := by
  refine ⟨?_, ansatz_xFlux _ _, ?_, ansatz_zFlux _ _⟩
  · rw [ansatz_tFlux]; simp [gT, fT]
  · rw [ansatz_yFlux]
    have h : ∀ t, gT c t * deriv fT t - fT t * deriv (gT c) t =
        0 + 0 * t + (-c) * t ^ 2 + 2 * c * t ^ 3 + (-c) * t ^ 4 := by
      intro t; rw [deriv_fT, deriv_gT]; simp only [gT, fT]; ring
    simp only [h]
    rw [integral_poly4]; ring

/-- The `y = 0` face carries no current for the ansatz: `K² = 0` at `y = 0`. -/
theorem ansatz_csCurrent_y_zero (f g : ℝ → ℝ) (t x z : ℝ) :
    csCurrent (ansatz f g) 2 (pt t x 0 z) = 0 := by
  rw [(ansatz_csCurrent f g t x 0 z).2.2.1]; ring

/-- The family's values of `A` vanish on both endpoint slices `t = 0`, `t = 1`. -/
theorem family_slice_zero (c : ℝ) (i : Fin 4) (x y z : ℝ) :
    ansatz fT (gT c) i (pt 0 x y z) = 0 ∧ ansatz fT (gT c) i (pt 1 x y z) = 0 := by
  fin_cases i <;> simp [ansatz, pt, gT, fT]

/-- `(1/16π²) ∫ F_{μν} F̃^{μν}` over the cube. -/
noncomputable def normalizedWinding (A : Fin 4 → (Fin 4 → ℝ) → ℝ) : ℝ :=
  cubeIntegral (fun p => dualContract (fieldStrength A p)) / (16 * π ^ 2)

/-- `(1/16π²) ∫ F F̃ = -c/(240π²)` for the family. -/
theorem family_normalizedWinding (c : ℝ) :
    normalizedWinding (ansatz fT (gT c)) = -c / (240 * π ^ 2) := by
  have hπ : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  rw [normalizedWinding, cubeIntegral_of_time _ (fun t => 4 * deriv fT t * gT c t)
    (fun t x y z => ansatz_dualContract fT (gT c) t x y z)]
  have h : ∀ t, 4 * deriv fT t * gT c t =
      0 + 0 * t + 4 * c * t ^ 2 + (-12 * c) * t ^ 3 + 8 * c * t ^ 4 := by
    intro t; rw [deriv_fT]; simp only [gT, fT]; ring
  simp only [h]
  rw [integral_poly4]
  field_simp
  ring

/-! ### Attainable values with fixed endpoint data -/

/-- Values of `A` on a slice `t = t₀`: `A₀ = 0`, `A₁ = f t₀`, `A₂ = 0`,
`A₃ = g t₀ · y`. -/
theorem ansatz_slice (f g : ℝ → ℝ) (t₀ x y z : ℝ) :
    ansatz f g 0 (pt t₀ x y z) = 0 ∧ ansatz f g 1 (pt t₀ x y z) = f t₀ ∧
      ansatz f g 2 (pt t₀ x y z) = 0 ∧ ansatz f g 3 (pt t₀ x y z) = g t₀ * y := by
  simp [ansatz, pt]

/-- Two ansatz fields have the same pullback to the slice `t = t₀` (spatial
components `1, 2, 3`) iff `f₁ t₀ = f₂ t₀` and `g₁ t₀ = g₂ t₀`. -/
theorem ansatz_slice_eq_iff (f₁ g₁ f₂ g₂ : ℝ → ℝ) (t₀ : ℝ) :
    (∀ i : Fin 4, i ≠ 0 → ∀ x y z : ℝ,
      ansatz f₁ g₁ i (pt t₀ x y z) = ansatz f₂ g₂ i (pt t₀ x y z)) ↔
      f₁ t₀ = f₂ t₀ ∧ g₁ t₀ = g₂ t₀ := by
  constructor
  · intro h
    have h1 := h 1 (by decide) 0 0 0
    have h3 := h 3 (by decide) 0 1 0
    simp [ansatz, pt] at h1 h3
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩ i _ x y z
    fin_cases i <;> simp [ansatz, pt, h1, h3]

/-- Cube integrals of `dA ∧ dA` over `C¹` ansatz fields with prescribed endpoint
values `f 0 = a₀`, `f 1 = a₁`, `g 0 = b₀`, `g 1 = b₁`. -/
def endpointValues (a₀ a₁ b₀ b₁ : ℝ) : Set ℝ :=
  {w | ∃ f g : ℝ → ℝ, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ f 0 = a₀ ∧ f 1 = a₁ ∧
    g 0 = b₀ ∧ g 1 = b₁ ∧ w = cubeIntegral (wedgeDensity (ansatz f g))}

/-- **Fixed endpoint data do not fix the winding integral.** For every choice of
endpoint values, the cube integral of `dA ∧ dA` takes every real value. -/
theorem endpointValues_eq_univ (a₀ a₁ b₀ b₁ : ℝ) : endpointValues a₀ a₁ b₀ b₁ = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  have hfd : ∀ t, HasDerivAt (fun t => a₀ + (a₁ - a₀) * t + t * (1 - t))
      ((a₁ - a₀ + 1) - 2 * t) t := by
    intro t
    have h := ((hasDerivAt_const t a₀).add ((hasDerivAt_id' t).const_mul (a₁ - a₀))).add
      ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1))
    convert h using 1; ring
  set α := a₁ - a₀ + 1 with hα
  set β := b₁ - b₀ with hβ
  set V₀ := 2 * α * b₀ + α * β - 2 * b₀ - 4 * β / 3 with hV₀
  set s := 15 * (w - V₀) with hs
  refine ⟨fun t => a₀ + (a₁ - a₀) * t + t * (1 - t),
    fun t => b₀ + β * t + s * (t * (1 - t) * (1 - 2 * t)),
    by fun_prop, by fun_prop, by simp, by simp, by simp, by simp [hβ], ?_⟩
  rw [ansatz_cubeIntegral]
  have h : ∀ t, 2 * deriv (fun t => a₀ + (a₁ - a₀) * t + t * (1 - t)) t *
      (b₀ + β * t + s * (t * (1 - t) * (1 - 2 * t))) =
      2 * α * b₀ + (2 * α * (β + s) - 4 * b₀) * t + (-6 * α * s - 4 * β - 4 * s) * t ^ 2 +
        (4 * α * s + 12 * s) * t ^ 3 + (-8 * s) * t ^ 4 := by
    intro t; rw [(hfd t).deriv]; ring
  simp only [h]
  rw [integral_poly4, hs, hV₀]
  ring

/-! ### The family: attainable values and comparison with `T001-40` -/

/-- Cube integrals of `dA ∧ dA` along the family, `c ∈ ℝ`. -/
def familyValues : Set ℝ :=
  {w | ∃ c : ℝ, w = cubeIntegral (wedgeDensity (ansatz fT (gT c)))}

/-- Along the family (all members with zero endpoint values of `A`), every real
value occurs. -/
theorem familyValues_eq_univ : familyValues = Set.univ :=
  Set.eq_univ_of_forall fun w => ⟨-30 * w, by rw [family_value]; ring⟩

/-- The normalized winding `(1/16π²) ∫ F F̃` also takes every real value along the
family. -/
theorem family_normalizedWinding_surj (w : ℝ) :
    ∃ c : ℝ, normalizedWinding (ansatz fT (gT c)) = w := by
  have hπ : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  refine ⟨-(240 * π ^ 2) * w, ?_⟩
  rw [family_normalizedWinding]
  field_simp

/-- The family reproduces T001-40's `FluxWindings` set (all of `ℝ`), with the
flux now computed from the field (`family_faces`) instead of added as a free
parameter. -/
theorem familyValues_eq_fluxWindings (φi φf : ℝ) :
    familyValues = FluxWindings 0 1 φi φf := by
  rw [familyValues_eq_univ, fluxWindings_eq_univ zero_lt_one]

/-- The family's values are not confined to any rotor coset `φf - φi + 2πℤ`. -/
theorem familyValues_not_subset_windingCoset (φi φf : ℝ) :
    ¬ familyValues ⊆ WindingCoset φi φf := by
  rw [familyValues_eq_univ]
  intro h
  exact windingCoset_ne_univ φi φf (Set.eq_univ_of_univ_subset h)

/-! ### Periodic `y` -/

/-- Within the family, `A` takes equal values at `y = 0` and `y = 1` for all
`t ∈ [0,1]` iff `c = 0`. -/
theorem family_periodic_iff (c : ℝ) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x z : ℝ, ∀ i : Fin 4,
      ansatz fT (gT c) i (pt t x 0 z) = ansatz fT (gT c) i (pt t x 1 z)) ↔ c = 0 := by
  constructor
  · intro h
    have h3 := h (1 / 2) ⟨by norm_num, by norm_num⟩ 0 0 3
    norm_num [ansatz, pt, gT, fT] at h3
    linarith
  · rintro rfl t _ x z i
    fin_cases i <;> simp [ansatz, pt, gT]

/-- Within the family, `F` takes equal values at `y = 0` and `y = 1` for all
`t ∈ [0,1]` iff `c = 0`. -/
theorem family_F_periodic_iff (c : ℝ) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x z : ℝ,
      fieldStrength (ansatz fT (gT c)) (pt t x 0 z) =
        fieldStrength (ansatz fT (gT c)) (pt t x 1 z)) ↔ c = 0 := by
  constructor
  · intro h
    have h' := congrFun (congrFun (h (1 / 2) ⟨by norm_num, by norm_num⟩ 0 0) 0) 3
    rw [ansatz_fieldStrength, ansatz_fieldStrength, deriv_gT] at h'
    norm_num at h'
    linarith
  · rintro rfl t _ x z
    rw [ansatz_fieldStrength, ansatz_fieldStrength, deriv_gT]
    simp [gT]

/-- If `K²` takes equal values at `y = 1` and `y = 0`, the two `y` faces cancel. -/
theorem yFlux_eq_zero_of_periodic (A : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (h : ∀ t x z, csCurrent A 2 (pt t x 1 z) = csCurrent A 2 (pt t x 0 z)) : yFlux A = 0 := by
  simp [yFlux, h]

/-- For the ansatz, `K²` is `y`-periodic at time `t` iff `g f' - f g' = 0` at `t`. -/
theorem ansatz_csCurrent_periodic_iff (f g : ℝ → ℝ) (t : ℝ) :
    (∀ x z : ℝ, csCurrent (ansatz f g) 2 (pt t x 1 z) = csCurrent (ansatz f g) 2 (pt t x 0 z)) ↔
      g t * deriv f t - f t * deriv g t = 0 := by
  have h := fun t x y z => (ansatz_csCurrent f g t x y z).2.2.1
  simp [h]

/-- **Periodic `y`: the value is fixed by the endpoint data.** If `K²` is
`y`-periodic for all `t ∈ [0,1]`, the cube integral reduces to the endpoint
term `f(1)g(1) - f(0)g(0)`. -/
theorem ansatz_value_of_periodic {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hper : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x z : ℝ,
      csCurrent (ansatz f g) 2 (pt t x 1 z) = csCurrent (ansatz f g) 2 (pt t x 0 z)) :
    cubeIntegral (wedgeDensity (ansatz f g)) = f 1 * g 1 - f 0 * g 0 := by
  rw [ansatz_cubeIntegral, integral_two_deriv_mul hf hg]
  have h0 : ∫ t in (0:ℝ)..1, (g t * deriv f t - f t * deriv g t) = ∫ _ in (0:ℝ)..1, (0:ℝ) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (ansatz_csCurrent_periodic_iff f g t).mp (hper t ht)
  rw [h0]; simp

/-- With periodic `K²` and fixed endpoint values, at most one value is attainable. -/
theorem periodic_endpointValues_subset (a₀ a₁ b₀ b₁ : ℝ) :
    {w | ∃ f g : ℝ → ℝ, ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ f 0 = a₀ ∧ f 1 = a₁ ∧
      g 0 = b₀ ∧ g 1 = b₁ ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x z : ℝ,
        csCurrent (ansatz f g) 2 (pt t x 1 z) = csCurrent (ansatz f g) 2 (pt t x 0 z)) ∧
      w = cubeIntegral (wedgeDensity (ansatz f g))} ⊆ {a₁ * b₁ - a₀ * b₀} := by
  rintro w ⟨f, g, hf, hg, h0, h1, h2, h3, hper, rfl⟩
  rw [Set.mem_singleton_iff, ansatz_value_of_periodic hf hg hper, h0, h1, h2, h3]

/-! ### Fixed lateral data -/

/-- Agreement of the pullbacks to the face `y = 1` (components `0, 1, 3`) for
`t ∈ [0,1]` forces `f₁ = f₂` and `g₁ = g₂` on `[0,1]`. -/
theorem ansatz_lateral_eqOn {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x z : ℝ, ∀ i : Fin 4, i ≠ 2 →
      ansatz f₁ g₁ i (pt t x 1 z) = ansatz f₂ g₂ i (pt t x 1 z)) :
    Set.EqOn f₁ f₂ (Set.Icc 0 1) ∧ Set.EqOn g₁ g₂ (Set.Icc 0 1) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h1 := h t ht 0 0 1 (by decide)
    simpa [ansatz, pt] using h1
  · have h3 := h t ht 0 0 3 (by decide)
    simpa [ansatz, pt] using h3

/-- `C¹` functions that agree on `[0,1]` have equal derivatives on `[0,1]`. -/
theorem deriv_eqOn_Icc {u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (h : Set.EqOn u v (Set.Icc 0 1)) : Set.EqOn (deriv u) (deriv v) (Set.Icc 0 1) := by
  have hIoo : Set.EqOn (deriv u) (deriv v) (Set.Ioo 0 1) := fun t ht =>
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
      (fun s hs => h (Set.Ioo_subset_Icc_self hs)))
  exact hIoo.of_subset_closure hu.continuous_deriv_one.continuousOn
    hv.continuous_deriv_one.continuousOn Set.Ioo_subset_Icc_self
    (closure_Ioo (zero_ne_one' ℝ)).symm.subset

/-- **Fixed lateral data fix the value.** Two `C¹` ansatz fields whose pullbacks
to the face `y = 1` agree for `t ∈ [0,1]` have the same cube integral. -/
theorem ansatz_value_eq_of_lateral {f₁ g₁ f₂ g₂ : ℝ → ℝ} (hf₁ : ContDiff ℝ 1 f₁)
    (hf₂ : ContDiff ℝ 1 f₂)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x z : ℝ, ∀ i : Fin 4, i ≠ 2 →
      ansatz f₁ g₁ i (pt t x 1 z) = ansatz f₂ g₂ i (pt t x 1 z)) :
    cubeIntegral (wedgeDensity (ansatz f₁ g₁)) = cubeIntegral (wedgeDensity (ansatz f₂ g₂)) := by
  obtain ⟨hf, hg⟩ := ansatz_lateral_eqOn h
  have hdf := deriv_eqOn_Icc hf₁ hf₂ hf
  rw [ansatz_cubeIntegral, ansatz_cubeIntegral]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [Set.uIcc_of_le zero_le_one] at ht
  simp only [hdf ht, hg ht]

/-- Within the family, agreement of the `y = 1` pullbacks for `t ∈ [0,1]` forces
`c₁ = c₂`. -/
theorem family_lateral_determines {c₁ c₂ : ℝ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x z : ℝ, ∀ i : Fin 4, i ≠ 2 →
      ansatz fT (gT c₁) i (pt t x 1 z) = ansatz fT (gT c₂) i (pt t x 1 z)) : c₁ = c₂ := by
  have h3 := h (1 / 2) ⟨by norm_num, by norm_num⟩ 0 0 3 (by decide)
  norm_num [ansatz, pt, gT, fT] at h3
  linarith

def t001_52_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-05"
  leanDecl := "LeanHEP.Topics.StrongCP.CubeWinding.endpointValues_eq_univ"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 159
    lineEnd := 159
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.CubeWinding
