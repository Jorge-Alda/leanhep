/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_152
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Boundary-constant SU(2) maps, SU(N) embeddings, nonzero boundary flux, and homotopy invariance (T001-159)

Ai:2024vfa (arXiv:2403.00747v1), `torus.tex` L194–195, L204, L239–260, L373–389
(`Ai:2024vfa#EQ-06`, `Ai:2024vfa#CLAIM-01`).

We build directly on `T001_152` (using the same conventions: `Space = Fin 3 → ℝ`,
`cs τ A dA = τ(A ∧ dA) - (2i/3) τ(A ∧ A ∧ A)`, `csFunctional` normalized by `1/(8π²)`,
`winding` normalized by `1/(24π²)`, and consistent gauge rule `A' = U⁻¹ A U + i U⁻¹ dU`):

1. **Boundary-constant smooth periodic `SU(2)` maps (`Vk`):** For every `k : ℤ`, we construct
   an explicit smooth, period-one map `Vk k : Space → Mat` taking values in `SU(2)` that equals
   the identity matrix `1` identically on open slabs around all six faces of `[0, 1]³` (hence
   all partial derivatives of all orders vanish on `∂([0, 1]³)`), with `winding (traceCLM 2) (Vk k) 0 1 = k`
   and Chern–Simons shift `k` for every `C¹` 2×2 potential `A` (periodic or not).
2. **Block-diagonal `SU(N)` embedding (`N ≥ 2`) and `N = 3` check:** Embedding `M ↦ M ⊕ I_{N-2}`
   into `Matrix (Fin N) (Fin N) ℂ` preserves `SU(N)` membership, smoothness, period-one periodicity,
   boundary constancy (for `VkN N k`), and the winding integral `winding (traceCLM N)` (for `C²`
   pointwise-invertible `U`), giving Chern–Simons shift `k` for every `C¹` `N × N` potential `A`
   under `VkN N k` and every period-one `C¹` `N × N` potential `A` under `UkN N k`; at `N = 3`,
   an explicit constant non-Abelian, non-block-diagonal potential `A3` with nonzero
   `csFunctional (traceCLM 3) A3 0 1 = 1 / (2π²)` shifts by `k`.
3. **Nonzero boundary flux witnesses:** Explicit smooth `SU(2)`-valued maps and `C¹` potentials
   showing strictly nonzero boundary divergence integrals in `T001_152.winding_mul_boundary` and
   `T001_152.csFunctional_gauge_boundary` (both with non-periodic `A` + periodic `U`, and with
   constant/periodic `A` + non-periodic `U`).
4. **Homotopy variational derivative, homotopy invariance, and integrality criteria:** Exact
   pointwise derivative `∂_s C(H(s, ·)) = 3 div_x J(s, ·)` and integrated derivative
   `d/ds W[H(s, ·)] = (∫ div_x J) / (8π²)` for jointly `C²` pointwise-invertible homotopies
   `H : ℝ → Space → R` in any complete normed unital `ℂ`-algebra with continuous cyclic trace `τ`,
   yielding invariance on `[0, 1]³` when `H s` is period-one on `s ∈ [0, 1]` or constant in
   `s ∈ [0, 1]` on all six boundary hyperplanes `{x | x i ∈ {0, 1}}`, integer winding `k` for
   matrix maps connected to `Vk k` or `VkN N k` (`N ≥ 2`) by a jointly `C²`, pointwise-invertible
   (`det H ≠ 0`), period-one homotopy on `[0, 1]`, and vanishing (`W₂[U] = 0`) for any `C²`
   period-one `SU(2)` map omitting a point of `SU(2)` (equivalently, nonzero winding implies
   surjectivity onto `SU(2)`).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: high
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_159

set_option linter.unusedSectionVars false

open MeasureTheory Matrix Filter Topology
open Complex (I)
open LeanHEP.Topics.StrongCP.Extensions.T001_152
open scoped Matrix.Norms.Operator ContDiff Real

noncomputable section

/-! ## Part 1: Boundary-constant smooth periodic SU(2) maps `Vk` -/

section BoundaryConstantSU2

/-- Smooth staircase ramp `γ(t) = ⌊t⌋ + σ(3(t - ⌊t⌋) - 1)`.
It satisfies `γ(t + 1) = γ(t) + 1`, equals `n` identically on `(n - 1/3, n + 1/3)` for every
`n : ℤ`, and equals `σ(3t - 1)` on `[0, 1]`. -/
def gamma (t : ℝ) : ℝ :=
  (⌊t⌋ : ℝ) + Real.smoothTransition (3 * (t - (⌊t⌋ : ℝ)) - 1)

theorem gamma_add_one (t : ℝ) : gamma (t + 1) = gamma t + 1 := by
  unfold gamma
  rw [Int.floor_add_one]
  push_cast
  ring_nf

theorem gamma_eq_on_slab (n : ℤ) {t : ℝ} (h1 : (n : ℝ) - 1 / 3 < t) (h2 : t < (n : ℝ) + 1 / 3) :
    gamma t = n := by
  unfold gamma
  by_cases hnt : (n : ℝ) ≤ t
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨hnt, by linarith⟩
    rw [hfl, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
  · push Not at hnt
    have hfl : ⌊t⌋ = n - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl]
    push_cast
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring

theorem gamma_eq_on_Icc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    gamma t = Real.smoothTransition (3 * t - 1) := by
  rcases h1.eq_or_lt with rfl | hlt
  · rw [gamma_eq_on_slab 1 (by norm_num) (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  · have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨h0, by norm_num; exact hlt⟩
    unfold gamma
    rw [hfl]
    simp

theorem gamma_zero : gamma 0 = 0 := by
  simpa using gamma_eq_on_slab 0 (by norm_num) (by norm_num)

theorem gamma_one : gamma 1 = 1 := by
  simpa using gamma_eq_on_slab 1 (by norm_num) (by norm_num)

theorem contDiff_gamma : ContDiff ℝ ∞ gamma := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h : (⌊t⌋ : ℝ) + 1 / 4 < t ∧ t < (⌊t⌋ : ℝ) + 3 / 4
  · let n := ⌊t⌋
    have hopen : IsOpen (Set.Ioo ((n : ℝ) + 1 / 4) ((n : ℝ) + 3 / 4)) := isOpen_Ioo
    have hmem : t ∈ Set.Ioo ((n : ℝ) + 1 / 4) ((n : ℝ) + 3 / 4) := h
    have heq : gamma =ᶠ[𝓝 t] fun s => (n : ℝ) + Real.smoothTransition (3 * (s - (n : ℝ)) - 1) := by
      filter_upwards [hopen.mem_nhds hmem] with s hs
      have hfl : ⌊s⌋ = n := Int.floor_eq_iff.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      unfold gamma
      rw [hfl]
    have hcd : ContDiff ℝ ∞ (fun s : ℝ => (n : ℝ) + Real.smoothTransition (3 * (s - (n : ℝ)) - 1)) :=
      contDiff_const.add (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const))
    exact hcd.contDiffAt.congr_of_eventuallyEq heq
  · have hfloor_le : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
    have hlt_succ : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
    rcases le_or_gt t ((⌊t⌋ : ℝ) + 1 / 4) with hle | hgt
    · let n := ⌊t⌋
      have hmem : t ∈ Set.Ioo ((n : ℝ) - 1 / 3) ((n : ℝ) + 1 / 3) := ⟨by linarith, by linarith⟩
      have heq : gamma =ᶠ[𝓝 t] fun _ => (n : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
        exact gamma_eq_on_slab n hs.1 hs.2
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hge : (⌊t⌋ : ℝ) + 3 / 4 ≤ t := by
        by_contra hlt
        exact h ⟨hgt, not_le.mp hlt⟩
      let n := ⌊t⌋ + 1
      have hmem : t ∈ Set.Ioo ((n : ℝ) - 1 / 3) ((n : ℝ) + 1 / 3) := by
        push_cast [n]; exact ⟨by linarith, by linarith⟩
      have heq : gamma =ᶠ[𝓝 t] fun _ => (n : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
        exact gamma_eq_on_slab n hs.1 hs.2
      exact contDiffAt_const.congr_of_eventuallyEq heq

theorem differentiable_gamma : Differentiable ℝ gamma :=
  contDiff_gamma.differentiable (by simp)

/-- Re-parameterized unit vector components (replacing `y` by `gamma y` in `T001_152.nhat`). -/
def mvecx (k : ℤ) (x y : ℝ) : ℝ := nvecx k x (gamma y)

def mvecy (k : ℤ) (x y : ℝ) : ℝ := nvecy k x (gamma y)

def mhat (k : ℤ) (x y : ℝ) : Mat := nhat k x (gamma y)

/-- `cos(π γ(z)) I + i sin(π γ(z)) mhat_k(x, y)`. -/
def Gk (k : ℤ) (v : Space) : Mat :=
  (Real.cos (π * gamma (v 2)) : ℂ) • 1 + (I * Real.sin (π * gamma (v 2))) • mhat k (v 0) (v 1)

/-- Reference factor `G0(x, z) = Gk(x, 0, z)` (independent of `y`). -/
def G0 (v : Space) : Mat :=
  (Real.cos (π * gamma (v 2)) : ℂ) • 1 +
    (I * Real.sin (π * gamma (v 2))) • pauli (Real.sin (theta (v 0))) 0 (Real.cos (theta (v 0)))

/-- Inverse of `G0`: `cos(π γ(z)) I - i sin(π γ(z)) (sin θ(x) σ₁ + cos θ(x) σ₃)`. -/
def G0Inv (v : Space) : Mat :=
  (Real.cos (π * gamma (v 2)) : ℂ) • 1 -
    (I * Real.sin (π * gamma (v 2))) • pauli (Real.sin (theta (v 0))) 0 (Real.cos (theta (v 0)))

/-- Smooth, period-one `SU(2)` map of winding number `k` equal to `1` on open slabs around all
six faces of `[0, 1]³`. -/
def Vk (k : ℤ) (v : Space) : Mat := Gk k v * G0Inv v

theorem m_unit (k : ℤ) (x y : ℝ) : mvecx k x y ^ 2 + mvecy k x y ^ 2 + nvecz x ^ 2 = 1 :=
  n_unit k x (gamma y)

theorem contDiff_cgz : ContDiff ℝ ∞ fun v : Space => (Real.cos (π * gamma (v 2)) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_gamma.comp (contDiff_coord 2))))

theorem contDiff_sgz : ContDiff ℝ ∞ fun v : Space => I * (Real.sin (π * gamma (v 2)) : ℂ) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_gamma.comp (contDiff_coord 2)))))

theorem contDiff_Gk (k : ℤ) : ContDiff ℝ ∞ (Gk k) := by
  have hθ : ContDiff ℝ ∞ fun v : Space => theta (v 0) := contDiff_theta.comp (contDiff_coord 0)
  have hχ : ContDiff ℝ ∞ fun v : Space => chi (v 0) := contDiff_chi.comp (contDiff_coord 0)
  have hy : ContDiff ℝ ∞ fun v : Space => 2 * π * k * gamma (v 1) :=
    contDiff_const.mul (contDiff_gamma.comp (contDiff_coord 1))
  have hm : ContDiff ℝ ∞ fun v : Space => mhat k (v 0) (v 1) :=
    contDiff_pauli
      (hθ.sin.mul (((hχ.mul hy.cos).add contDiff_const).sub hχ))
      ((hθ.sin.mul hχ).mul hy.sin) hθ.cos
  exact (contDiff_cgz.smul contDiff_const).add (contDiff_sgz.smul hm)

theorem contDiff_G0Inv : ContDiff ℝ ∞ G0Inv := by
  have hθ : ContDiff ℝ ∞ fun v : Space => theta (v 0) := contDiff_theta.comp (contDiff_coord 0)
  have hp : ContDiff ℝ ∞ fun v : Space =>
      pauli (Real.sin (theta (v 0))) 0 (Real.cos (theta (v 0))) :=
    contDiff_pauli hθ.sin contDiff_const hθ.cos
  exact (contDiff_cgz.smul contDiff_const).sub (contDiff_sgz.smul hp)

/-- `Vk k` is `C^∞` on all of `ℝ³`. -/
theorem contDiff_Vk (k : ℤ) : ContDiff ℝ ∞ (Vk k) :=
  (contDiff_Gk k).mul contDiff_G0Inv

theorem Gk_su (k : ℤ) (v : Space) : Gk k v ∈ specialUnitaryGroup (Fin 2) ℂ :=
  su2_mem _ _ _ _ _ (Real.cos_sq_add_sin_sq _) (m_unit k _ _)

theorem G0_su (v : Space) : G0 v ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h := su2_mem (Real.cos (π * gamma (v 2))) (Real.sin (π * gamma (v 2)))
    (Real.sin (theta (v 0))) 0 (Real.cos (theta (v 0)))
    (Real.cos_sq_add_sin_sq _) (by linarith [Real.sin_sq_add_cos_sq (theta (v 0))])
  simpa [G0] using h

theorem G0Inv_su (v : Space) : G0Inv v ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h := su2_mem (Real.cos (π * gamma (v 2))) (-Real.sin (π * gamma (v 2)))
    (Real.sin (theta (v 0))) 0 (Real.cos (theta (v 0)))
    (by linarith [Real.cos_sq_add_sin_sq (π * gamma (v 2))])
    (by linarith [Real.sin_sq_add_cos_sq (theta (v 0))])
  have heq : G0Inv v = (Real.cos (π * gamma (v 2)) : ℂ) • (1 : Mat) +
      (I * ((-Real.sin (π * gamma (v 2)) : ℝ) : ℂ)) •
        pauli (Real.sin (theta (v 0))) 0 (Real.cos (theta (v 0))) := by
    unfold G0Inv
    push_cast
    module
  rw [heq]
  exact h

/-- `Vk k` takes values in `SU(2)`. -/
theorem Vk_su (k : ℤ) (v : Space) : Vk k v ∈ specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem (Gk_su k v) (G0Inv_su v)

theorem G0_mul_G0Inv (v : Space) : G0 v * G0Inv v = 1 := by
  have hcs : (Real.cos (π * gamma (v 2)) : ℂ) ^ 2 + (Real.sin (π * gamma (v 2)) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (π * gamma (v 2))
  have hN : pauli (Real.sin (theta (v 0))) 0 (Real.cos (theta (v 0))) *
      pauli (Real.sin (theta (v 0))) 0 (Real.cos (theta (v 0))) = 1 := by
    rw [pauli_sq]
    have h1 : (Real.sin (theta (v 0)) : ℂ) ^ 2 + (0 : ℂ) ^ 2 + (Real.cos (theta (v 0)) : ℂ) ^ 2 = 1 := by
      exact_mod_cast (show Real.sin (theta (v 0)) ^ 2 + 0 ^ 2 + Real.cos (theta (v 0)) ^ 2 = 1 by
        linarith [Real.sin_sq_add_cos_sq (theta (v 0))])
    rw [h1, one_smul]
  exact (inverse_pair _ _ hcs _ hN).2

theorem Gk_shift_periodic (k : ℤ) (v : Space) :
    Gk k (v + Pi.single 0 1) = Gk k v ∧
    Gk k (v + Pi.single 1 1) = Gk k v ∧
    Gk k (v + Pi.single 2 1) = -Gk k v := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Gk, mhat, (periodic_data k (v 0) (gamma (v 1))).1]
  · simp [Gk, mhat, gamma_add_one, (periodic_data k (v 0) (gamma (v 1))).2]
  · have h : π * (gamma (v 2) + 1) = π * gamma (v 2) + π := by ring
    simp only [Gk, Pi.add_apply, Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true,
      Pi.single_eq_of_ne, add_zero, gamma_add_one, h, Real.cos_add_pi, Real.sin_add_pi]
    push_cast
    module

theorem G0Inv_shift_periodic (v : Space) :
    G0Inv (v + Pi.single 0 1) = G0Inv v ∧
    G0Inv (v + Pi.single 1 1) = G0Inv v ∧
    G0Inv (v + Pi.single 2 1) = -G0Inv v := by
  have hθ : theta (v 0 + 1) = theta (v 0) := by
    have hx : 2 * π * (v 0 + 1) = 2 * π * v 0 + 2 * π := by ring
    simp [theta, hx, Real.cos_add_two_pi]
  refine ⟨?_, ?_, ?_⟩
  · simp [G0Inv, hθ]
  · simp [G0Inv]
  · have h : π * (gamma (v 2) + 1) = π * gamma (v 2) + π := by ring
    simp only [G0Inv, Pi.add_apply, Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true,
      Pi.single_eq_of_ne, add_zero, gamma_add_one, h, Real.cos_add_pi, Real.sin_add_pi]
    push_cast
    module

/-- `Vk k` is period-one in all three spatial coordinates. -/
theorem periodic_Vk (k : ℤ) : Periodic3 (Vk k) := by
  intro i v
  fin_cases i
  · simp [Vk, (Gk_shift_periodic k v).1, (G0Inv_shift_periodic v).1]
  · simp [Vk, (Gk_shift_periodic k v).2.1, (G0Inv_shift_periodic v).2.1]
  · simp [Vk, (Gk_shift_periodic k v).2.2, (G0Inv_shift_periodic v).2.2]

/-- `theta x = 0` on the open slab `|x - n| < 1 / 6` around every integer `n`. -/
theorem theta_eq_zero_of_slab (n : ℤ) {x : ℝ} (hx : |x - (n : ℝ)| < 1 / 6) : theta x = 0 := by
  have hcos : 1 / 2 ≤ Real.cos (2 * π * x) := by
    have hper : Real.cos (2 * π * x) = Real.cos (2 * π * (x - n)) := by
      have : 2 * π * x = 2 * π * (x - n) + n * (2 * π) := by ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [hper, ← Real.cos_abs]
    have hlt : |2 * π * (x - n)| ≤ π / 3 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      nlinarith [Real.pi_pos]
    have := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
    rwa [Real.cos_pi_div_three] at this
  unfold theta
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- `Vk k v = 1` identically on open slabs around all six boundary faces of `[0, 1]³`
(in fact around every integer coordinate hyperplane `v i ∈ ℤ`). -/
theorem Vk_eq_one_near_boundary (k : ℤ) {v : Space}
    (h : (∃ n : ℤ, |v 0 - (n : ℝ)| < 1 / 6) ∨
         (∃ n : ℤ, |v 1 - (n : ℝ)| < 1 / 3) ∨
         (∃ n : ℤ, |v 2 - (n : ℝ)| < 1 / 3)) :
    Vk k v = 1 := by
  rcases h with ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨n, hn⟩
  · have hθ : theta (v 0) = 0 := theta_eq_zero_of_slab n hn
    have hGk : Gk k v = G0 v := by
      simp [Gk, G0, mhat, nhat, nvecx, nvecy, nvecz, hθ]
    rw [Vk, hGk, G0_mul_G0Inv]
  · have hγ : gamma (v 1) = n :=
      gamma_eq_on_slab n (by linarith [(abs_lt.mp hn).1]) (by linarith [(abs_lt.mp hn).2])
    have hc : Real.cos (2 * π * (k : ℝ) * (n : ℝ)) = 1 := by
      have : 2 * π * (k : ℝ) * (n : ℝ) = ((k * n : ℤ) : ℝ) * (2 * π) := by push_cast; ring
      rw [this, Real.cos_int_mul_two_pi]
    have hs : Real.sin (2 * π * (k : ℝ) * (n : ℝ)) = 0 := by
      have : 2 * π * (k : ℝ) * (n : ℝ) = ((2 * k * n : ℤ) : ℝ) * π := by push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    have hGk : Gk k v = G0 v := by
      simp [Gk, G0, mhat, nhat, nvecx, nvecy, nvecz, hγ, hc, hs]
    rw [Vk, hGk, G0_mul_G0Inv]
  · have hγ : gamma (v 2) = n :=
      gamma_eq_on_slab n (by linarith [(abs_lt.mp hn).1]) (by linarith [(abs_lt.mp hn).2])
    have hs : Real.sin (π * (n : ℝ)) = 0 := by
      rw [mul_comm, Real.sin_int_mul_pi]
    have hGk : Gk k v = G0 v := by
      simp [Gk, G0, hγ, hs]
    rw [Vk, hGk, G0_mul_G0Inv]

/-- The open slab neighborhood around all integer coordinate hyperplanes where `Vk k` is
identically `1`. -/
def boundarySlab : Set Space :=
  {v | (∃ n : ℤ, |v 0 - (n : ℝ)| < 1 / 6) ∨
       (∃ n : ℤ, |v 1 - (n : ℝ)| < 1 / 3) ∨
       (∃ n : ℤ, |v 2 - (n : ℝ)| < 1 / 3)}

theorem isOpen_boundarySlab : IsOpen boundarySlab := by
  have h0 : IsOpen {v : Space | ∃ n : ℤ, |v 0 - (n : ℝ)| < 1 / 6} := by
    rw [show {v : Space | ∃ n : ℤ, |v 0 - (n : ℝ)| < 1 / 6} =
        ⋃ n : ℤ, {v : Space | |v 0 - (n : ℝ)| < 1 / 6} by ext v; simp]
    exact isOpen_iUnion fun n => isOpen_lt
      (continuous_abs.comp ((continuous_apply 0).sub continuous_const)) continuous_const
  have h1 : IsOpen {v : Space | ∃ n : ℤ, |v 1 - (n : ℝ)| < 1 / 3} := by
    rw [show {v : Space | ∃ n : ℤ, |v 1 - (n : ℝ)| < 1 / 3} =
        ⋃ n : ℤ, {v : Space | |v 1 - (n : ℝ)| < 1 / 3} by ext v; simp]
    exact isOpen_iUnion fun n => isOpen_lt
      (continuous_abs.comp ((continuous_apply 1).sub continuous_const)) continuous_const
  have h2 : IsOpen {v : Space | ∃ n : ℤ, |v 2 - (n : ℝ)| < 1 / 3} := by
    rw [show {v : Space | ∃ n : ℤ, |v 2 - (n : ℝ)| < 1 / 3} =
        ⋃ n : ℤ, {v : Space | |v 2 - (n : ℝ)| < 1 / 3} by ext v; simp]
    exact isOpen_iUnion fun n => isOpen_lt
      (continuous_abs.comp ((continuous_apply 2).sub continuous_const)) continuous_const
  exact h0.union (h1.union h2)

theorem mem_boundarySlab_of_int {v : Space} {i : Fin 3} {n : ℤ} (h : v i = n) :
    v ∈ boundarySlab := by
  fin_cases i
  · exact Or.inl ⟨n, by change v 0 = n at h; simp [h]⟩
  · exact Or.inr (Or.inl ⟨n, by change v 1 = n at h; simp [h]⟩)
  · exact Or.inr (Or.inr ⟨n, by change v 2 = n at h; simp [h]⟩)

/-- If `f =ᶠ[𝓝 v] g` on normed spaces over `ℝ`, then all iterated Fréchet derivatives agree at `v`. -/
lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {v : E} (h : f =ᶠ[𝓝 v] g) :
    ∀ m : ℕ, iteratedFDeriv ℝ m f v = iteratedFDeriv ℝ m g v := by
  intro m
  induction m generalizing v with
  | zero =>
    ext x
    simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ m ih =>
    have h' : iteratedFDeriv ℝ m f =ᶠ[𝓝 v] iteratedFDeriv ℝ m g := by
      filter_upwards [eventually_eventually_nhds.mpr h] with w hw
      exact ih hw
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [h'.fderiv_eq]

/-- Every point on any face of `[0, 1]³` (`v i = 0` or `v i = 1`) lies in `boundarySlab`, where
`Vk k` equals `1` and ALL iterated Fréchet derivatives of order `m ≥ 1` vanish. -/
theorem Vk_eq_one_and_derivs_zero_on_boundary (k : ℤ) {v : Space}
    (hv : ∃ i : Fin 3, v i = 0 ∨ v i = 1) :
    Vk k v = 1 ∧
    (∀ m : ℕ, 1 ≤ m → iteratedFDeriv ℝ m (Vk k) v = 0) ∧
    (∀ j : Fin 3, pd j (Vk k) v = 0) ∧
    (∀ j : Fin 3, rightLog (Vk k) j v = 0) := by
  have hmem : v ∈ boundarySlab := by
    rcases hv with ⟨i, h0 | h1⟩
    · exact mem_boundarySlab_of_int (n := 0) (by simpa using h0)
    · exact mem_boundarySlab_of_int (n := 1) (by simpa using h1)
  have hev : Vk k =ᶠ[𝓝 v] fun _ => (1 : Mat) := by
    filter_upwards [isOpen_boundarySlab.mem_nhds hmem] with w hw
    exact Vk_eq_one_near_boundary k hw
  have hpd : ∀ j : Fin 3, pd j (Vk k) v = 0 := by
    intro j
    refine pd_eq_of_line ((contDiff_Vk k).differentiable (by simp) v) ?_
    have hev_line : (fun t => Vk k (Function.update v j t)) =ᶠ[𝓝 (v j)] fun _ => (1 : Mat) := by
      have hcont : Continuous (fun t : ℝ => Function.update v j t) :=
        continuous_pi fun l => by
          by_cases hlj : l = j
          · subst hlj; simpa using (continuous_id' : Continuous fun t : ℝ => t)
          · simp [Function.update_of_ne hlj, continuous_const]
      have hnhds : Filter.Tendsto (fun t : ℝ => Function.update v j t) (𝓝 (v j)) (𝓝 v) := by
        have hc := hcont.continuousAt (x := v j)
        rw [ContinuousAt, Function.update_eq_self] at hc
        exact hc
      exact hnhds.eventually hev
    exact (hasDerivAt_const (v j) (1 : Mat)).congr_of_eventuallyEq hev_line
  refine ⟨Vk_eq_one_near_boundary k hmem, ?_, hpd, fun j => by simp [rightLog, hpd j]⟩
  intro m hm
  rw [iteratedFDeriv_eq_of_eventuallyEq hev m, iteratedFDeriv_const_of_ne (by omega)]
  rfl

/-! ### Winding integral of `Vk k` -/

lemma ring_inverse_neg {R : Type*} [Ring R] {a : R} (ha : IsUnit a) :
    Ring.inverse (-a) = -Ring.inverse a := by
  obtain ⟨u, rfl⟩ := ha
  have hu : ((-u : Rˣ) : R) = -(u : R) := rfl
  rw [← hu, Ring.inverse_unit, Ring.inverse_unit]
  have h : ((-u)⁻¹ : Rˣ) = -(u⁻¹ : Rˣ) := by
    apply Units.ext
    simp
  rw [h]
  rfl

/-- `leftLog (Gk k)` and `rightLog G0Inv` are period-one (the sign flips in `z ↦ z + 1` cancel). -/
theorem periodic_leftLog_Gk (k : ℤ) (j : Fin 3) : Periodic3 (leftLog (Gk k) j) := by
  intro i v
  have hshift : ∀ x, Gk k (x + Pi.single i 1) = (if i = 2 then (-1 : ℂ) else 1) • Gk k x := by
    intro x
    fin_cases i <;> simp [Gk_shift_periodic]
  have hinv : T001_152.inv (Gk k) (v + Pi.single i 1) =
      (if i = 2 then (-1 : ℂ) else 1) • T001_152.inv (Gk k) v := by
    fin_cases i
    · have h1 := (Gk_shift_periodic k v).1
      simp [T001_152.inv, h1]
    · have h1 := (Gk_shift_periodic k v).2.1
      simp [T001_152.inv, h1]
    · have h1 := (Gk_shift_periodic k v).2.2
      change T001_152.inv (Gk k) (v + Pi.single 2 1) = (-1 : ℂ) • T001_152.inv (Gk k) v
      rw [T001_152.inv, T001_152.inv, h1, neg_smul, one_smul]
      exact ring_inverse_neg (isUnit_of_su (Gk_su k v))
  have hpd : pd j (Gk k) (v + Pi.single i 1) =
      (if i = 2 then (-1 : ℂ) else 1) • pd j (Gk k) v := by
    have hfun : (fun x => Gk k (x + Pi.single i 1)) =
        fun x => (if i = 2 then (-1 : ℂ) else 1) • Gk k x := funext hshift
    simp only [pd]
    rw [← fderiv_comp_add_right, hfun,
      fderiv_fun_const_smul ((contDiff_Gk k).differentiable (by simp) v)]
    rfl
  simp only [leftLog, hinv, hpd, smul_mul_smul_comm]
  fin_cases i <;> simp

theorem periodic_rightLog_G0Inv (j : Fin 3) : Periodic3 (rightLog G0Inv j) := by
  intro i v
  have hshift : ∀ x, G0Inv (x + Pi.single i 1) = (if i = 2 then (-1 : ℂ) else 1) • G0Inv x := by
    intro x
    fin_cases i <;> simp [G0Inv_shift_periodic]
  have hinv : T001_152.inv G0Inv (v + Pi.single i 1) =
      (if i = 2 then (-1 : ℂ) else 1) • T001_152.inv G0Inv v := by
    fin_cases i
    · have h1 := (G0Inv_shift_periodic v).1
      simp [T001_152.inv, h1]
    · have h1 := (G0Inv_shift_periodic v).2.1
      simp [T001_152.inv, h1]
    · have h1 := (G0Inv_shift_periodic v).2.2
      change T001_152.inv G0Inv (v + Pi.single 2 1) = (-1 : ℂ) • T001_152.inv G0Inv v
      rw [T001_152.inv, T001_152.inv, h1, neg_smul, one_smul]
      exact ring_inverse_neg (isUnit_of_su (G0Inv_su v))
  have hpd : pd j G0Inv (v + Pi.single i 1) =
      (if i = 2 then (-1 : ℂ) else 1) • pd j G0Inv v := by
    have hfun : (fun x => G0Inv (x + Pi.single i 1)) =
        fun x => (if i = 2 then (-1 : ℂ) else 1) • G0Inv x := funext hshift
    simp only [pd]
    rw [← fderiv_comp_add_right, hfun,
      fderiv_fun_const_smul (contDiff_G0Inv.differentiable (by simp) v)]
    rfl
  simp only [rightLog, hinv, hpd, smul_mul_smul_comm]
  fin_cases i <;> simp

/-- `G0Inv` does not depend on `v 1`, so its winding density vanishes identically. -/
theorem cube_G0Inv (v : Space) : cube (traceCLM 2) (val (leftLog G0Inv) v) = 0 := by
  have h1 : pd 1 G0Inv v = 0 := by
    refine pd_eq_of_line (contDiff_G0Inv.differentiable (by simp) v) ?_
    have e : (fun t => G0Inv (Function.update v 1 t)) = fun _ => G0Inv v := by
      funext t; simp [G0Inv]
    rw [e]
    exact hasDerivAt_const _ _
  have hl1 : leftLog G0Inv 1 v = 0 := by rw [leftLog, h1, mul_zero]
  simp only [cube, pair, wedge, val, hl1, zero_mul, mul_zero, sub_zero, map_zero, add_zero]

/-- Derivatives of `Gk` expressed via `nx` and `ny` of `T001_152`. -/
theorem Gk_derivs (k : ℤ) (v : Space) :
    pd 0 (Gk k) v = (I * Real.sin (π * gamma (v 2))) • nx k (v 0) (gamma (v 1)) ∧
    pd 1 (Gk k) v = (I * Real.sin (π * gamma (v 2)) * ((deriv gamma (v 1) : ℝ) : ℂ)) •
      ny k (v 0) (gamma (v 1)) ∧
    pd 2 (Gk k) v = ((π * deriv gamma (v 2) : ℝ) : ℂ) •
      ((-Real.sin (π * gamma (v 2)) : ℂ) • 1 +
        (I * Real.cos (π * gamma (v 2))) • mhat k (v 0) (v 1)) := by
  have hd : DifferentiableAt ℝ (Gk k) v := (contDiff_Gk k).differentiable (by simp) v
  obtain ⟨d1, d2, d3, d4, d5⟩ := n_derivs k (v 0) (gamma (v 1))
  refine ⟨?_, ?_, ?_⟩
  · refine pd_eq_of_line hd ?_
    have h := hasDerivAt_pauli d1.differentiableAt.hasDerivAt d2.differentiableAt.hasDerivAt
      d3.differentiableAt.hasDerivAt
    have := (h.const_smul (I * Real.sin (π * gamma (v 2)))).const_add
      ((Real.cos (π * gamma (v 2)) : ℂ) • (1 : Mat))
    simpa [Gk, mhat, nhat, nx, Function.update] using this
  · refine pd_eq_of_line hd ?_
    have hγ := (differentiable_gamma (v 1)).hasDerivAt
    have h := hasDerivAt_pauli d4.differentiableAt.hasDerivAt d5.differentiableAt.hasDerivAt
      (hasDerivAt_const (gamma (v 1)) (nvecz (v 0)))
    have hcomp := h.scomp (v 1) hγ
    have hsmul := (hcomp.const_smul (I * Real.sin (π * gamma (v 2)))).const_add
      ((Real.cos (π * gamma (v 2)) : ℂ) • (1 : Mat))
    have heq : (I * Real.sin (π * gamma (v 2))) • (deriv gamma (v 1) • ny k (v 0) (gamma (v 1))) =
        (I * Real.sin (π * gamma (v 2)) * ((deriv gamma (v 1) : ℝ) : ℂ)) •
          ny k (v 0) (gamma (v 1)) := by
      rw [← Complex.coe_smul (deriv gamma (v 1)), smul_smul]
    refine (hsmul.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · simpa [ny] using heq
    · simp [Gk, mhat, nhat, Function.update]
  · refine pd_eq_of_line hd ?_
    have hz : HasDerivAt (fun t => π * gamma t) (π * deriv gamma (v 2)) (v 2) :=
      (differentiable_gamma (v 2)).hasDerivAt.const_mul π
    have hc := (hz.cos.ofReal_comp).smul_const (1 : Mat)
    have hs := (hz.sin.ofReal_comp.const_mul I).smul_const (mhat k (v 0) (v 1))
    have hadd := hc.add hs
    have e : ((π * deriv gamma (v 2) : ℝ) : ℂ) •
          ((-Real.sin (π * gamma (v 2)) : ℂ) • (1 : Mat) +
            (I * Real.cos (π * gamma (v 2))) • mhat k (v 0) (v 1)) =
        ((-Real.sin (π * gamma (v 2)) * (π * deriv gamma (v 2)) : ℝ) : ℂ) • (1 : Mat) +
          (I * ((Real.cos (π * gamma (v 2)) * (π * deriv gamma (v 2)) : ℝ) : ℂ)) •
            mhat k (v 0) (v 1) := by
      push_cast
      module
    rw [e]
    simpa [Gk, Function.update, Pi.add_def] using hadd

/-- Exact pointwise winding density of `Gk k`. -/
theorem cube_Gk (k : ℤ) (v : Space) :
    cube (traceCLM 2) (val (leftLog (Gk k)) v) =
      ((12 * π ^ 2 * k * (Real.sin (theta (v 0)) * deriv theta (v 0) * chi (v 0)) *
        deriv gamma (v 1) * (2 * Real.sin (π * gamma (v 2)) ^ 2 * deriv gamma (v 2)) : ℝ) : ℂ) := by
  let w : Space := ![v 0, gamma (v 1), gamma (v 2)]
  have hgw : Gk k v = gMap k w := by
    simp [Gk, gMap, mhat, w]
  have hinv : T001_152.inv (Gk k) v = T001_152.inv (gMap k) w := by
    simp [T001_152.inv, hgw]
  obtain ⟨d0, d1, d2⟩ := Gk_derivs k v
  obtain ⟨g0, g1, g2⟩ := gMap_derivs k w
  have e0 : leftLog (Gk k) 0 v = leftLog (gMap k) 0 w := by
    simp [leftLog, hinv, d0, g0, w]
  have e1 : leftLog (Gk k) 1 v = ((deriv gamma (v 1) : ℝ) : ℂ) • leftLog (gMap k) 1 w := by
    simp only [leftLog, hinv, d1, g1, w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_smul_comm]
    rw [smul_smul, mul_comm]
  have e2 : leftLog (Gk k) 2 v = ((deriv gamma (v 2) : ℝ) : ℂ) • leftLog (gMap k) 2 w := by
    simp only [leftLog, hinv, d2, g2, mhat, w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_smul_comm]
    push_cast
    rw [smul_smul, mul_comm]
  have hscale : cube (traceCLM 2) (val (leftLog (Gk k)) v) =
      ((deriv gamma (v 1) : ℝ) : ℂ) * ((deriv gamma (v 2) : ℝ) : ℂ) *
        cube (traceCLM 2) (val (leftLog (gMap k)) w) := by
    simp only [cube, pair, wedge, val, e0, e1, e2, smul_mul_assoc, mul_smul_comm, mul_sub,
      map_sub, map_smul, smul_eq_mul]
    ring
  rw [hscale, cube_gMap k w]
  simp only [w, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  push_cast
  ring

theorem integral_deriv_gamma : ∫ y in (0 : ℝ)..1, deriv gamma y = 1 := by
  have hc : Continuous (deriv gamma) := contDiff_gamma.continuous_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => (differentiable_gamma y).hasDerivAt) (hc.intervalIntegrable _ _),
    gamma_one, gamma_zero, sub_zero]

theorem integral_sin_pi_gamma_sq :
    ∫ z in (0 : ℝ)..1, 2 * Real.sin (π * gamma z) ^ 2 * deriv gamma z = 1 := by
  have hdγ : Continuous (deriv gamma) := contDiff_gamma.continuous_deriv (by simp)
  have hc : Continuous fun z => 2 * Real.sin (π * gamma z) ^ 2 * deriv gamma z := by
    have := differentiable_gamma.continuous
    fun_prop
  have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => gamma t - Real.sin (2 * π * gamma t) / (2 * π))
        (2 * Real.sin (π * gamma z) ^ 2 * deriv gamma z) z := by
    intro z _
    have hγ := (differentiable_gamma z).hasDerivAt
    have h2 : HasDerivAt (fun t => 2 * π * gamma t) (2 * π * deriv gamma z) z :=
      hγ.const_mul (2 * π)
    have hsub := hγ.sub ((h2.sin).div_const (2 * π))
    refine hsub.congr_deriv ?_
    have hcos : Real.cos (2 * π * gamma z) = 1 - 2 * Real.sin (π * gamma z) ^ 2 := by
      have := Real.cos_two_mul' (π * gamma z)
      have hsq := Real.sin_sq_add_cos_sq (π * gamma z)
      rw [show 2 * (π * gamma z) = 2 * π * gamma z by ring] at this
      linarith
    have hπ : (2 * π : ℝ) ≠ 0 := by positivity
    rw [hcos]
    field_simp [hπ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _),
    gamma_one, gamma_zero]
  simp [Real.sin_two_pi]

theorem integral_cube_Gk (k : ℤ) :
    ∫ v in Set.Icc (0 : Space) 1, cube (traceCLM 2) (val (leftLog (Gk k)) v) =
      24 * (π : ℂ) ^ 2 * k := by
  let f : Fin 3 → ℝ → ℝ :=
    ![fun x => Real.sin (theta x) * deriv theta x * chi x,
      fun y => deriv gamma y,
      fun z => 2 * Real.sin (π * gamma z) ^ 2 * deriv gamma z]
  have h : ∀ v : Space, cube (traceCLM 2) (val (leftLog (Gk k)) v) =
      ((12 * π ^ 2 * k * ∏ i, f i (v i) : ℝ) : ℂ) := by
    intro v
    rw [cube_Gk, Fin.prod_univ_three]
    simp [f]
    ring
  have hbox : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [Set.pi_univ_Icc]; rfl
  have hint : ∫ v in Set.Icc (0 : Space) 1, ∏ i, f i (v i) = 2 := by
    rw [hbox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod,
      Fin.prod_univ_three]
    have e (g : ℝ → ℝ) : ∫ x in Set.Icc (0 : ℝ) 1, g x = ∫ x in (0 : ℝ)..1, g x := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    simp only [e, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, integral_theta, integral_deriv_gamma,
      integral_sin_pi_gamma_sq]
    norm_num
  simp only [h]
  rw [integral_complex_ofReal, integral_const_mul, hint]
  push_cast
  ring

/-- **Winding number of the boundary-constant `SU(2)` map `Vk k`:** `winding (traceCLM 2) (Vk k) 0 1 = k`. -/
theorem winding_Vk (k : ℤ) : winding (traceCLM 2) (Vk k) 0 1 = k := by
  have hg : ContDiff ℝ 2 (Gk k) := (contDiff_Gk k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hh : ContDiff ℝ 2 G0Inv := contDiff_G0Inv.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have ug : ∀ v, IsUnit (Gk k v) := fun v => isUnit_of_su (Gk_su k v)
  have uh : ∀ v, IsUnit (G0Inv v) := fun v => isUnit_of_su (G0Inv_su v)
  have hbd : ∫ v in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) (leftLog (Gk k)) (rightLog G0Inv)) v = 0 :=
    integral_divergence_flux_periodic (traceCLM 2) (contDiff_leftLog hg ug)
      (contDiff_rightLog hh uh) (periodic_leftLog_Gk k) periodic_rightLog_G0Inv
  change winding (traceCLM 2) (fun v => Gk k v * G0Inv v) 0 1 = k
  rw [winding_mul_boundary _ (traceCLM_comm 2) hg hh ug uh, hbd, zero_div, sub_zero]
  simp only [winding, cube_G0Inv, integral_zero, zero_div, add_zero]
  rw [integral_cube_Gk]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- **Chern–Simons shift for `Vk k` on ANY `C¹` 2×2 potential `A` (no periodicity of `A` needed):**
because `rightLog (Vk k)` vanishes on all six boundary faces of `[0, 1]³`, the boundary flux
vanishes identically for every `C¹` `A`. -/
theorem csFunctional_shift_Vk (k : ℤ) {A : Fin 3 → Space → Mat}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) :
    csFunctional (traceCLM 2) (gauge I (Vk k) A) 0 1 - csFunctional (traceCLM 2) A 0 1 = k := by
  have hV : ContDiff ℝ 2 (Vk k) := (contDiff_Vk k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have uV : ∀ v, IsUnit (Vk k v) := fun v => isUnit_of_su (Vk_su k v)
  have hbd : ∫ x in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) A (rightLog (Vk k))) x = 0 := by
    refine integral_divergence_zero
      (contDiff_flux (traceCLM 2) hA (contDiff_rightLog hV uV)) 0 1 zero_le_one fun i y => ?_
    have hr1 : ∀ j, rightLog (Vk k) j (i.insertNth 1 y) = 0 :=
      (Vk_eq_one_and_derivs_zero_on_boundary k ⟨i, Or.inr (by simp)⟩).2.2.2
    have hr0 : ∀ j, rightLog (Vk k) j (i.insertNth 0 y) = 0 :=
      (Vk_eq_one_and_derivs_zero_on_boundary k ⟨i, Or.inl (by simp)⟩).2.2.2
    simp only [Pi.one_apply, Pi.zero_apply, flux, wedge, val, hr1, hr0, mul_zero, sub_zero, map_zero]
  rw [csFunctional_gauge_boundary (traceCLM 2) (traceCLM_comm 2) hV uV hA, hbd, mul_zero,
    zero_div, add_zero, winding_Vk]

/-- Periodic specialization of `csFunctional_shift_Vk`. -/
theorem csFunctional_shift_Vk_periodic (k : ℤ) {A : Fin 3 → Space → Mat}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (_pA : ∀ i, Periodic3 (A i)) :
    csFunctional (traceCLM 2) (gauge I (Vk k) A) 0 1 - csFunctional (traceCLM 2) A 0 1 = k :=
  csFunctional_shift_Vk k hA

end BoundaryConstantSU2

/-! ## Part 2: Block-diagonal embedding into `SU(N)` (`N ≥ 2`) and `N = 3` non-Abelian check -/

section SUNEmbedding

/-- Top-left `2 × 2` zero-padded embedding `M ↦ M ⊕ 0_{N-2}` into `N × N` matrices. -/
def embedZero (N : ℕ) (X : Mat) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then X ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

/-- Block-diagonal group embedding `M ↦ M ⊕ I_{N-2} = 1 + embedZero N (M - 1)`. -/
def embedBlock (N : ℕ) (M : Mat) : Matrix (Fin N) (Fin N) ℂ :=
  1 + embedZero N (M - 1)

theorem embedZero_add (N : ℕ) (X Y : Mat) :
    embedZero N (X + Y) = embedZero N X + embedZero N Y := by
  ext i j
  simp only [embedZero, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem embedZero_smul (N : ℕ) (c : ℂ) (X : Mat) :
    embedZero N (c • X) = c • embedZero N X := by
  ext i j
  simp only [embedZero, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem embedZero_sub (N : ℕ) (X Y : Mat) :
    embedZero N (X - Y) = embedZero N X - embedZero N Y := by
  ext i j
  simp only [embedZero, Matrix.of_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- `embedZero N` as a `ℂ`-linear map. -/
def embedZeroLM (N : ℕ) : Mat →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun := embedZero N
  map_add' := embedZero_add N
  map_smul' := embedZero_smul N

/-- `embedZero N` as a continuous `ℂ`-linear map. -/
def embedZeroCLM (N : ℕ) : Mat →L[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toLinearMap := embedZeroLM N
  cont := LinearMap.continuous_of_finiteDimensional (embedZeroLM N)

theorem embedZeroCLM_apply (N : ℕ) (X : Mat) : embedZeroCLM N X = embedZero N X := rfl

theorem embedZero_mul {N : ℕ} (hN : 2 ≤ N) (X Y : Mat) :
    embedZero N (X * Y) = embedZero N X * embedZero N Y := by
  ext i j
  simp only [embedZero, Matrix.of_apply, Matrix.mul_apply]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2
  · simp only [hi, hj, ↓reduceDIte]
    have hsum : ∑ k : Fin N,
        (if hk : k.val < 2 then X ⟨i.val, hi⟩ ⟨k.val, hk⟩ else 0) *
        (if hk : k.val < 2 then Y ⟨k.val, hk⟩ ⟨j.val, hj⟩ else 0) =
        ∑ k : Fin 2, X ⟨i.val, hi⟩ k * Y k ⟨j.val, hj⟩ := by
      let f : Fin 2 → Fin N := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hN⟩
      have hfinj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
      rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun a _ b _ h => hfinj h)]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [f, k.isLt]
      · intro k _ hnot
        have hge : ¬ k.val < 2 := by
          intro hlt
          exact hnot (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
    exact hsum.symm
  · simp only [hi, hj, ↓reduceDIte]
    symm
    apply Finset.sum_eq_zero
    intro k _
    split_ifs <;> simp
  · simp only [hi, ↓reduceDIte]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp
  · simp only [hi, ↓reduceDIte]
    symm
    apply Finset.sum_eq_zero
    intro k _
    simp

theorem embedZero_conjTranspose (N : ℕ) (X : Mat) :
    (embedZero N X)ᴴ = embedZero N (Xᴴ) := by
  ext i j
  simp only [embedZero, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem trace_embedZero {N : ℕ} (hN : 2 ≤ N) (X : Mat) :
    trace (embedZero N X) = trace X := by
  simp only [Matrix.trace, Matrix.diag, embedZero, Matrix.of_apply]
  let f : Fin 2 → Fin N := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hN⟩
  have hfinj : Function.Injective f := fun a b h => Fin.ext (by simpa [f] using congrArg Fin.val h)
  rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
  · rw [Finset.sum_image (fun a _ b _ h => hfinj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [f, k.isLt]
  · intro k _ hnot
    have hge : ¬ k.val < 2 := by
      intro hlt
      exact hnot (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]

theorem embedBlock_one (N : ℕ) : embedBlock N 1 = 1 := by
  ext i j
  simp [embedBlock, embedZero]

theorem embedBlock_mul {N : ℕ} (hN : 2 ≤ N) (A B : Mat) :
    embedBlock N (A * B) = embedBlock N A * embedBlock N B := by
  simp only [embedBlock, add_mul, mul_add, one_mul, mul_one, ← embedZero_mul hN]
  rw [add_assoc, ← embedZero_add, ← embedZero_add]
  congr 2
  noncomm_ring

theorem embedBlock_mul_embedZero {N : ℕ} (hN : 2 ≤ N) (A X : Mat) :
    embedBlock N A * embedZero N X = embedZero N (A * X) := by
  simp only [embedBlock, add_mul, one_mul, ← embedZero_mul hN, ← embedZero_add]
  congr 1
  noncomm_ring

theorem embedZero_mul_embedBlock {N : ℕ} (hN : 2 ≤ N) (X A : Mat) :
    embedZero N X * embedBlock N A = embedZero N (X * A) := by
  simp only [embedBlock, mul_add, mul_one, ← embedZero_mul hN, ← embedZero_add]
  congr 1
  noncomm_ring

theorem embedBlock_conjTranspose (N : ℕ) (A : Mat) :
    (embedBlock N A)ᴴ = embedBlock N (Aᴴ) := by
  simp only [embedBlock, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    embedZero_conjTranspose, Matrix.conjTranspose_sub]

/-- Explicit `Fin 2 ⊕ Fin (N - 2) ≃ Fin N` block equivalence for computing `det (embedBlock N M)`. -/
def blockEquiv {N : ℕ} (hN : 2 ≤ N) : Fin 2 ⊕ Fin (N - 2) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem embedBlock_det {N : ℕ} (hN : 2 ≤ N) (M : Mat) :
    (embedBlock N M).det = M.det := by
  let e := blockEquiv hN
  rw [← Matrix.det_reindex_self e.symm (embedBlock N M)]
  have hblk : Matrix.reindex e.symm e.symm (embedBlock N M) =
      Matrix.fromBlocks M (0 : Matrix (Fin 2) (Fin (N - 2)) ℂ)
        (0 : Matrix (Fin (N - 2)) (Fin 2) ℂ) (1 : Matrix (Fin (N - 2)) (Fin (N - 2)) ℂ) := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        have hi : (e (Sum.inl i)).val < 2 := by simp [e, blockEquiv, i.isLt]
        have hj : (e (Sum.inl j)).val < 2 := by simp [e, blockEquiv, j.isLt]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₁, embedBlock, embedZero, Matrix.add_apply, Matrix.one_apply,
          Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.sub_apply]
        have hij : (e (Sum.inl i) = e (Sum.inl j)) ↔ i = j := by
          rw [e.apply_eq_iff_eq]; simp
        have hi' : (⟨(e (Sum.inl i)).val, hi⟩ : Fin 2) = i := Fin.ext (by simp [e, blockEquiv])
        have hj' : (⟨(e (Sum.inl j)).val, hj⟩ : Fin 2) = j := Fin.ext (by simp [e, blockEquiv])
        rw [hi', hj']
        simp only [hij]
        split_ifs <;> ring
      | inr j =>
        have hj : ¬ (e (Sum.inr j)).val < 2 := by simp [e, blockEquiv]; omega
        have hne : e (Sum.inl i) ≠ e (Sum.inr j) := by
          intro h; have := e.injective h; cases this
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₁₂, embedBlock, embedZero, Matrix.add_apply, Matrix.one_apply,
          Matrix.of_apply, hne, ↓reduceIte, hj, ↓reduceDIte, zero_add, Matrix.zero_apply]
        split_ifs <;> rfl
    | inr i =>
      cases b with
      | inl j =>
        have hi : ¬ (e (Sum.inr i)).val < 2 := by simp [e, blockEquiv]; omega
        have hne : e (Sum.inr i) ≠ e (Sum.inl j) := by
          intro h; have := e.injective h; cases this
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₁, embedBlock, embedZero, Matrix.add_apply, Matrix.one_apply,
          Matrix.of_apply, hne, ↓reduceIte, hi, ↓reduceDIte, zero_add, Matrix.zero_apply]
      | inr j =>
        have hi : ¬ (e (Sum.inr i)).val < 2 := by simp [e, blockEquiv]; omega
        have hij : (e (Sum.inr i) = e (Sum.inr j)) ↔ i = j := by
          rw [e.apply_eq_iff_eq]; simp
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.fromBlocks_apply₂₂, embedBlock, embedZero, Matrix.add_apply, Matrix.one_apply,
          Matrix.of_apply, hi, ↓reduceDIte, hij, add_zero]
  rw [hblk, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- Block-diagonal embedding maps `SU(2)` into `SU(N)` for all `N ≥ 2`. -/
theorem embedBlock_su {N : ℕ} (hN : 2 ≤ N) {M : Mat}
    (hM : M ∈ specialUnitaryGroup (Fin 2) ℂ) :
    embedBlock N M ∈ specialUnitaryGroup (Fin N) ℂ := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff] at hM ⊢
  refine ⟨?_, by rw [embedBlock_det hN, hM.2]⟩
  rw [star_eq_conjTranspose, embedBlock_conjTranspose, ← embedBlock_mul hN,
    ← star_eq_conjTranspose, hM.1, embedBlock_one]

theorem isUnit_embedBlock {N : ℕ} (hN : 2 ≤ N) {M : Mat} (hM : IsUnit M) :
    IsUnit (embedBlock N M) := by
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  rwa [embedBlock_det hN]

theorem inv_embedBlock {N : ℕ} (hN : 2 ≤ N) {U : Space → Mat} (uU : ∀ x, IsUnit (U x))
    (x : Space) :
    inv (fun y => embedBlock N (U y)) x = embedBlock N (inv U x) := by
  have h1 : embedBlock N (inv U x) * embedBlock N (U x) = 1 := by
    rw [← embedBlock_mul hN, inv_mul uU x, embedBlock_one]
  have h2 := congrArg (· * inv (fun y => embedBlock N (U y)) x) h1
  rw [mul_assoc, mul_inv (fun y => isUnit_embedBlock hN (uU y)) x, mul_one, one_mul] at h2
  exact h2.symm

theorem contDiff_embedBlock (N : ℕ) {n : ℕ∞ω} {U : Space → Mat} (hU : ContDiff ℝ n U) :
    ContDiff ℝ n (fun x => embedBlock N (U x)) := by
  have heq : (fun x => embedBlock N (U x)) =
      fun x => (1 : Matrix (Fin N) (Fin N) ℂ) + embedZeroCLM N (U x - 1) := rfl
  rw [heq]
  exact contDiff_const.add ((embedZeroCLM N).restrictScalars ℝ |>.contDiff.comp (hU.sub contDiff_const))

theorem periodic_embedBlock (N : ℕ) {U : Space → Mat} (pU : Periodic3 U) :
    Periodic3 (fun x => embedBlock N (U x)) := by
  intro i x
  simp [pU i x]

theorem pd_embedBlock (N : ℕ) {U : Space → Mat} {x : Space}
    (hU : DifferentiableAt ℝ U x) (i : Fin 3) :
    pd i (fun y => embedBlock N (U y)) x = embedZero N (pd i U x) := by
  have h1 : HasFDerivAt (fun y => U y - 1) (fderiv ℝ U x) x :=
    hU.hasFDerivAt.sub_const 1
  have h2 : HasFDerivAt (fun y => embedZeroCLM N (U y - 1))
      (((embedZeroCLM N).restrictScalars ℝ).comp (fderiv ℝ U x)) x :=
    ((embedZeroCLM N).restrictScalars ℝ).hasFDerivAt.comp x h1
  have hdiff : DifferentiableAt ℝ (fun y => embedBlock N (U y)) x := by
    change DifferentiableAt ℝ (fun y => (1 : Matrix (Fin N) (Fin N) ℂ) + embedZeroCLM N (U y - 1)) x
    exact (differentiableAt_const _).add h2.differentiableAt
  refine pd_eq_of_line hdiff ?_
  have hu := hasDerivAt_update x i (x i)
  have hline : HasDerivAt (fun t => embedZeroCLM N (U (Function.update x i t) - 1))
      (embedZero N (pd i U x)) (x i) := by
    have h2' : HasFDerivAt (fun y => embedZeroCLM N (U y - 1))
        (((embedZeroCLM N).restrictScalars ℝ).comp (fderiv ℝ U x)) (Function.update x i (x i)) := by
      rwa [Function.update_eq_self]
    exact h2'.comp_hasDerivAt (x i) hu
  simpa [embedBlock, embedZeroCLM_apply] using hline.const_add (1 : Matrix (Fin N) (Fin N) ℂ)

theorem leftLog_embedBlock {N : ℕ} (hN : 2 ≤ N) {U : Space → Mat} (hU : ContDiff ℝ 2 U)
    (uU : ∀ x, IsUnit (U x)) (i : Fin 3) (x : Space) :
    leftLog (fun y => embedBlock N (U y)) i x = embedZero N (leftLog U i x) := by
  rw [leftLog, inv_embedBlock hN uU x, pd_embedBlock N (hU.differentiable two_ne_zero x) i,
    embedBlock_mul_embedZero hN, leftLog]

theorem rightLog_embedBlock {N : ℕ} (hN : 2 ≤ N) {U : Space → Mat} (hU : ContDiff ℝ 2 U)
    (uU : ∀ x, IsUnit (U x)) (i : Fin 3) (x : Space) :
    rightLog (fun y => embedBlock N (U y)) i x = embedZero N (rightLog U i x) := by
  rw [rightLog, inv_embedBlock hN uU x, pd_embedBlock N (hU.differentiable two_ne_zero x) i,
    embedZero_mul_embedBlock hN, rightLog]

/-- For `N ≥ 2` and every `C²` pointwise-invertible `U : Space → Mat`, the winding density is
preserved pointwise by `embedBlock N`. -/
theorem cube_embedBlock {N : ℕ} (hN : 2 ≤ N) {U : Space → Mat} (hU : ContDiff ℝ 2 U)
    (uU : ∀ x, IsUnit (U x)) (x : Space) :
    cube (traceCLM N) (val (leftLog (fun y => embedBlock N (U y))) x) =
      cube (traceCLM 2) (val (leftLog U) x) := by
  simp only [cube, pair, wedge, val, leftLog_embedBlock hN hU uU, traceCLM_apply,
    ← embedZero_mul hN, ← embedZero_sub, trace_embedZero hN]

/-- **Winding invariance under `SU(2) ↪ SU(N)` block embedding:** for every `N ≥ 2` and every `C²`
pointwise-invertible `U : Space → Mat`, `winding (traceCLM N) (embedBlock N ∘ U) a b = winding (traceCLM 2) U a b`. -/
theorem winding_embedBlock {N : ℕ} (hN : 2 ≤ N) {U : Space → Mat} (hU : ContDiff ℝ 2 U)
    (uU : ∀ x, IsUnit (U x)) (a b : Space) :
    winding (traceCLM N) (fun y => embedBlock N (U y)) a b = winding (traceCLM 2) U a b := by
  simp only [winding, cube_embedBlock hN hU uU]

/-- Embedded `Uk` and `Vk` maps in `SU(N)` (`N ≥ 2`). -/
def UkN (N : ℕ) (k : ℤ) (v : Space) : Matrix (Fin N) (Fin N) ℂ := embedBlock N (Uk k v)

def VkN (N : ℕ) (k : ℤ) (v : Space) : Matrix (Fin N) (Fin N) ℂ := embedBlock N (Vk k v)

theorem contDiff_UkN (N : ℕ) (k : ℤ) : ContDiff ℝ ∞ (UkN N k) :=
  contDiff_embedBlock N (contDiff_Uk k)

theorem contDiff_VkN (N : ℕ) (k : ℤ) : ContDiff ℝ ∞ (VkN N k) :=
  contDiff_embedBlock N (contDiff_Vk k)

theorem UkN_su {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (v : Space) :
    UkN N k v ∈ specialUnitaryGroup (Fin N) ℂ :=
  embedBlock_su hN (Uk_su k v)

theorem VkN_su {N : ℕ} (hN : 2 ≤ N) (k : ℤ) (v : Space) :
    VkN N k v ∈ specialUnitaryGroup (Fin N) ℂ :=
  embedBlock_su hN (Vk_su k v)

theorem periodic_UkN (N : ℕ) (k : ℤ) : Periodic3 (UkN N k) :=
  periodic_embedBlock N (periodic_Uk k)

theorem periodic_VkN (N : ℕ) (k : ℤ) : Periodic3 (VkN N k) :=
  periodic_embedBlock N (periodic_Vk k)

theorem VkN_eq_one_and_derivs_zero_on_boundary (N : ℕ) (k : ℤ) {v : Space}
    (hv : ∃ i : Fin 3, v i = 0 ∨ v i = 1) :
    VkN N k v = 1 ∧
    (∀ m : ℕ, 1 ≤ m → iteratedFDeriv ℝ m (VkN N k) v = 0) := by
  have hmem : v ∈ boundarySlab := by
    rcases hv with ⟨i, h0 | h1⟩
    · exact mem_boundarySlab_of_int (n := 0) (by simpa using h0)
    · exact mem_boundarySlab_of_int (n := 1) (by simpa using h1)
  have hev : VkN N k =ᶠ[𝓝 v] fun _ => (1 : Matrix (Fin N) (Fin N) ℂ) := by
    filter_upwards [isOpen_boundarySlab.mem_nhds hmem] with w hw
    simp [VkN, Vk_eq_one_near_boundary k hw, embedBlock_one]
  refine ⟨by simp [VkN, Vk_eq_one_near_boundary k hmem, embedBlock_one], fun m hm => ?_⟩
  rw [iteratedFDeriv_eq_of_eventuallyEq hev m, iteratedFDeriv_const_of_ne (by omega)]
  rfl

theorem winding_UkN {N : ℕ} (hN : 2 ≤ N) (k : ℤ) : winding (traceCLM N) (UkN N k) 0 1 = k := by
  change winding (traceCLM N) (fun v => embedBlock N (Uk k v)) 0 1 = k
  rw [winding_embedBlock hN ((contDiff_Uk k).of_le (by exact WithTop.coe_le_coe.mpr le_top))
    (fun v => isUnit_of_su (Uk_su k v)), winding_Uk]

theorem winding_VkN {N : ℕ} (hN : 2 ≤ N) (k : ℤ) : winding (traceCLM N) (VkN N k) 0 1 = k := by
  change winding (traceCLM N) (fun v => embedBlock N (Vk k v)) 0 1 = k
  rw [winding_embedBlock hN ((contDiff_Vk k).of_le (by exact WithTop.coe_le_coe.mpr le_top))
    (fun v => isUnit_of_su (Vk_su k v)), winding_Vk]

/-- For `N ≥ 2`, `N × N` Chern–Simons shift by `k` under `UkN N k` for period-one `C¹` `N × N`
potentials `A`. -/
theorem csFunctional_shift_UkN {N : ℕ} (hN : 2 ≤ N) (k : ℤ)
    {A : Fin 3 → Space → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (pA : ∀ i, Periodic3 (A i)) :
    csFunctional (traceCLM N) (gauge I (UkN N k) A) 0 1 - csFunctional (traceCLM N) A 0 1 = k := by
  have hU : ContDiff ℝ 2 (UkN N k) :=
    (contDiff_UkN N k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have uU : ∀ v, IsUnit (UkN N k v) := fun v =>
    isUnit_embedBlock hN (isUnit_of_su (Uk_su k v))
  rw [csFunctional_gauge_periodic (traceCLM N) (traceCLM_comm N) hU uU (periodic_UkN N k) hA pA,
    winding_UkN hN k]

/-- For `N ≥ 2`, `N × N` Chern–Simons shift by `k` under `VkN N k` for ANY `C¹` `N × N` potential
`A` (no periodicity assumption on `A` needed because `rightLog (VkN N k)` vanishes on `∂([0, 1]³)`). -/
theorem csFunctional_shift_VkN {N : ℕ} (hN : 2 ≤ N) (k : ℤ)
    {A : Fin 3 → Space → Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) :
    csFunctional (traceCLM N) (gauge I (VkN N k) A) 0 1 - csFunctional (traceCLM N) A 0 1 = k := by
  have hV2 : ContDiff ℝ 2 (Vk k) := (contDiff_Vk k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have uV2 : ∀ v, IsUnit (Vk k v) := fun v => isUnit_of_su (Vk_su k v)
  have hV : ContDiff ℝ 2 (VkN N k) :=
    (contDiff_VkN N k).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have uV : ∀ v, IsUnit (VkN N k v) := fun v => isUnit_embedBlock hN (uV2 v)
  have hbd : ∫ x in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM N) A (rightLog (VkN N k))) x = 0 := by
    refine integral_divergence_zero
      (contDiff_flux (traceCLM N) hA (contDiff_rightLog hV uV)) 0 1 zero_le_one fun i y => ?_
    have hr1 : ∀ j, rightLog (VkN N k) j (i.insertNth 1 y) = 0 := fun j => by
      change rightLog (fun v => embedBlock N (Vk k v)) j (i.insertNth 1 y) = 0
      rw [rightLog_embedBlock hN hV2 uV2 j,
        (Vk_eq_one_and_derivs_zero_on_boundary k ⟨i, Or.inr (by simp)⟩).2.2.2 j]
      ext a b; simp [embedZero]
    have hr0 : ∀ j, rightLog (VkN N k) j (i.insertNth 0 y) = 0 := fun j => by
      change rightLog (fun v => embedBlock N (Vk k v)) j (i.insertNth 0 y) = 0
      rw [rightLog_embedBlock hN hV2 uV2 j,
        (Vk_eq_one_and_derivs_zero_on_boundary k ⟨i, Or.inl (by simp)⟩).2.2.2 j]
      ext a b; simp [embedZero]
    simp only [Pi.one_apply, Pi.zero_apply, flux, wedge, val, hr1, hr0, mul_zero, sub_zero, map_zero]
  rw [csFunctional_gauge_boundary (traceCLM N) (traceCLM_comm N) hV uV hA, hbd, mul_zero,
    zero_div, add_zero, winding_VkN hN k]

/-! ### Explicit non-Abelian, non-block-diagonal `N = 3` check -/

/-- Explicit constant `3 × 3` traceless Hermitian potential `A3` whose `A₀, A₁` have nonzero
`(0, 2)` and `(1, 2)` entries (coupling the `SU(2)` block to the 3rd colour). -/
def A3mat : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![(0 : ℂ), 0, 1; 0, 0, 0; 1, 0, 0],
    !![(0 : ℂ), 0, 0; 0, 0, 1; 0, 1, 0],
    !![(0 : ℂ), -I, 0; I, 0, 0; 0, 0, 0]]

def A3 : Fin 3 → Space → Matrix (Fin 3) (Fin 3) ℂ := fun i _ => A3mat i

theorem A3_nonAbelian_and_nonBlock :
    A3mat 0 * A3mat 1 ≠ A3mat 1 * A3mat 0 ∧
    A3mat 0 0 2 ≠ 0 ∧ A3mat 1 1 2 ≠ 0 ∧
    embedBlock 3 (pauli 1 0 0) * A3mat 0 ≠ A3mat 0 * embedBlock 3 (pauli 1 0 0) := by
  refine ⟨?_, by simp [A3mat], by simp [A3mat], ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [A3mat, Matrix.mul_apply, Fin.sum_univ_three] at h01
  · intro h
    have h02 := congrFun (congrFun h 0) 2
    simp [A3mat, embedBlock, embedZero, pauli, Matrix.mul_apply, Fin.sum_univ_three] at h02

theorem csFunctional_A3 :
    csFunctional (traceCLM 3) A3 0 1 = 1 / (2 * (π : ℂ) ^ 2) := by
  have hcurl : ∀ x, curl A3 x = (0, 0, 0) := fun x => by
    have h0 (j k : Fin 3) : pd j (A3 k) x = 0 := pd_const j (A3mat k) x
    simp [curl, h0]
  have hcube : cube (traceCLM 3) (A3mat 0, A3mat 1, A3mat 2) = 6 * I := by
    simp only [cube, pair, wedge, traceCLM_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
      A3mat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Matrix.mul_apply, Matrix.sub_apply, Matrix.of_apply]
    norm_num
    ring
  have hcs : ∀ x : Space, cs (traceCLM 3) (val A3 x) (curl A3 x) = 4 := fun x => by
    rw [hcurl, cs, pair, show val A3 x = (A3mat 0, A3mat 1, A3mat 2) from rfl, hcube]
    simp only [mul_zero, map_zero, add_zero, zero_sub]
    linear_combination (-4 : ℂ) * Complex.I_sq
  have hbox : volume.real (Set.Icc (0 : Space) 1) = 1 := by
    have : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
      rw [Set.pi_univ_Icc]; rfl
    rw [Measure.real_def, this, volume_pi, Measure.pi_pi]
    simp [Real.volume_Icc]
  simp only [csFunctional, hcs, setIntegral_const, hbox, Complex.real_smul, Complex.ofReal_one,
    one_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  norm_num

/-- Concrete `N = 3` non-Abelian Chern–Simons shift check: `W[A3'] = 1/(2π²) + k` under both
`VkN 3 k` and `UkN 3 k`. -/
theorem csFunctional_shift_A3 (k : ℤ) :
    csFunctional (traceCLM 3) (gauge I (VkN 3 k) A3) 0 1 = 1 / (2 * (π : ℂ) ^ 2) + k ∧
    csFunctional (traceCLM 3) (gauge I (UkN 3 k) A3) 0 1 = 1 / (2 * (π : ℂ) ^ 2) + k := by
  have hA : ∀ i, ContDiff ℝ 1 (A3 i) := fun _ => contDiff_const
  have pA : ∀ i, Periodic3 (A3 i) := fun _ _ _ => rfl
  have h1 := csFunctional_shift_VkN (N := 3) (by omega) k hA
  have h2 := csFunctional_shift_UkN (N := 3) (by omega) k hA pA
  rw [csFunctional_A3] at h1 h2
  exact ⟨eq_add_of_sub_eq' h1, eq_add_of_sub_eq' h2⟩

end SUNEmbedding

/-! ## Part 3: Explicit nonzero boundary flux witnesses -/

section NonzeroBoundaryFlux

/-- Cos/sin Pauli combination `cos t · 1 + i sin t · (a σ₁ + b σ₂ + c σ₃)`; for unit `(a, b, c)`
with `a² + b² + c² = 1`, this is the one-parameter `SU(2)` subgroup
`exp(i t (a σ₁ + b σ₂ + c σ₃))`. -/
def su2Exp (t a b c : ℝ) : Mat :=
  (Real.cos t : ℂ) • 1 + (I * Real.sin t) • pauli a b c

theorem su2Exp_su {a b c : ℝ} (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1) (t : ℝ) :
    su2Exp t a b c ∈ specialUnitaryGroup (Fin 2) ℂ :=
  su2_mem (Real.cos t) (Real.sin t) a b c (Real.cos_sq_add_sin_sq t) hn

theorem su2Exp_isUnit {a b c : ℝ} (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1) (t : ℝ) :
    IsUnit (su2Exp t a b c) :=
  isUnit_of_su (su2Exp_su hn t)

theorem su2Exp_inv_mul {a b c : ℝ} (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1) (t : ℝ) :
    su2Exp (-t) a b c * su2Exp t a b c = 1 ∧ su2Exp t a b c * su2Exp (-t) a b c = 1 := by
  have hcs : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  have hN : pauli a b c * pauli a b c = 1 := by
    have hn' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hn
    rw [pauli_sq, hn', one_smul]
  have hneg : su2Exp (-t) a b c = (Real.cos t : ℂ) • 1 - (I * Real.sin t) • pauli a b c := by
    simp only [su2Exp, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, neg_smul,
      sub_eq_add_neg]
  rw [hneg]
  exact inverse_pair _ _ hcs _ hN

theorem contDiff_su2Exp {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (a b c : ℝ) :
    ContDiff ℝ ∞ (fun x => su2Exp (f x) a b c) := by
  unfold su2Exp
  exact ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp hf)).smul contDiff_const).add
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Real.contDiff_sin.comp hf))).smul contDiff_const)

/-- Partial derivative of `x ↦ su2Exp (α * x i) a b c` along coordinate `i`, avoiding
topological-space diamonds between `Matrix.instTopologicalSpaceMatrix` and
`Matrix.Norms.Operator`. -/
lemma pd_su2Exp_coord (i : Fin 3) (α : ℝ) {a b c : ℝ} (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (x : Space) :
    pd i (fun y : Space => su2Exp (α * y i) a b c) x =
      ((α : ℂ) * I) • (pauli a b c * su2Exp (α * x i) a b c) := by
  have hN : pauli a b c * pauli a b c = 1 := by
    have hn' : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hn
    rw [pauli_sq, hn', one_smul]
  have hdiff : DifferentiableAt ℝ (fun y : Space => su2Exp (α * y i) a b c) x :=
    (contDiff_su2Exp (contDiff_const.mul (contDiff_coord i)) a b c).differentiable (by simp) x
  refine pd_eq_of_line hdiff ?_
  have hlin : HasDerivAt (fun t : ℝ => α * t) α (x i) := by
    simpa using (hasDerivAt_id (x i)).const_mul α
  have hc := ((hlin.cos).ofReal_comp).smul_const (1 : Mat)
  have hs := (((hlin.sin).ofReal_comp).const_mul I).smul_const (pauli a b c)
  have hadd := hc.add hs
  refine (hadd.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · unfold su2Exp
    simp only [mul_add, mul_smul_comm, mul_one, hN, smul_add, smul_smul]
    have hI : (α : ℂ) * I * (I * (Real.sin (α * x i) : ℂ)) = -(α : ℂ) * (Real.sin (α * x i) : ℂ) := by
      linear_combination (α : ℂ) * (Real.sin (α * x i) : ℂ) * Complex.I_sq
    rw [hI]
    push_cast
    module
  · simp [su2Exp, Function.update]

theorem pauli_comm_su2Exp (t a b c : ℝ) :
    pauli a b c * su2Exp t a b c = su2Exp t a b c * pauli a b c := by
  simp only [su2Exp, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]

/-- Conjugation of `σ₁` by `exp(i t σ₃)`: `e^{-i t σ₃} σ₁ e^{i t σ₃} = cos(2t) σ₁ + sin(2t) σ₂`. -/
theorem conj_sigma1_by_sigma3 (t : ℝ) :
    su2Exp (-t) 0 0 1 * pauli 1 0 0 * su2Exp t 0 0 1 =
      pauli (Real.cos (2 * t)) (Real.sin (2 * t)) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Exp, pauli, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul', Real.sin_two_mul]
  · linear_combination (Complex.sin (t : ℂ) ^ 2) * Complex.I_sq
  · linear_combination (Complex.sin (t : ℂ) ^ 2) * Complex.I_sq

/-- Conjugation of `σ₃` by `exp(i t σ₁)`: `e^{i t σ₁} σ₃ e^{-i t σ₁} = sin(2t) σ₂ + cos(2t) σ₃`. -/
theorem conj_sigma3_by_sigma1 (t : ℝ) :
    su2Exp t 1 0 0 * pauli 0 0 1 * su2Exp (-t) 1 0 0 =
      pauli 0 (Real.sin (2 * t)) (Real.cos (2 * t)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Exp, pauli, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul', Real.sin_two_mul]
  · linear_combination (Complex.sin (t : ℂ) ^ 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination (-(Complex.sin (t : ℂ) ^ 2)) * Complex.I_sq

/-- Helper: volume of `[0, 1]³` in `Space`. -/
lemma volume_real_unit_cube : volume.real (Set.Icc (0 : Space) 1) = 1 := by
  have : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [Set.pi_univ_Icc]; rfl
  rw [Measure.real_def, this, volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

/-- Helper: integral over `[0, 1]³` of a function depending only on coordinate `2`. -/
lemma integral_unit_cube_coord2 (g : ℝ → ℂ) :
    ∫ x in Set.Icc (0 : Space) 1, g (x 2) = ∫ t in (0 : ℝ)..1, g t := by
  have hbox : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [Set.pi_univ_Icc]; rfl
  let f : Fin 3 → ℝ → ℂ := ![fun _ => (1 : ℂ), fun _ => (1 : ℂ), g]
  have heq : ∀ x : Space, g (x 2) = ∏ i : Fin 3, f i (x i) := fun x => by
    simp [Fin.prod_univ_three, f]
  simp_rw [heq]
  rw [hbox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, Fin.prod_univ_three]
  have h1 : ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℂ) = 1 := by
    simp [Measure.real_def, Real.volume_Icc]
  have h2 : ∫ t in Set.Icc (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp [f, h1, h2]

/-- Helper: integral over `[0, 1]³` of a function depending only on coordinate `0`. -/
lemma integral_unit_cube_coord0 (g : ℝ → ℂ) :
    ∫ x in Set.Icc (0 : Space) 1, g (x 0) = ∫ t in (0 : ℝ)..1, g t := by
  have hbox : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [Set.pi_univ_Icc]; rfl
  let f : Fin 3 → ℝ → ℂ := ![g, fun _ => (1 : ℂ), fun _ => (1 : ℂ)]
  have heq : ∀ x : Space, g (x 0) = ∏ i : Fin 3, f i (x i) := fun x => by
    simp [Fin.prod_univ_three, f]
  simp_rw [heq]
  rw [hbox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, Fin.prod_univ_three]
  have h1 : ∫ _ in Set.Icc (0 : ℝ) 1, (1 : ℂ) = 1 := by
    simp [Measure.real_def, Real.volume_Icc]
  have h2 : ∫ t in Set.Icc (0 : ℝ) 1, g t = ∫ t in (0 : ℝ)..1, g t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp [f, h1, h2]

/-- Explicit smooth `SU(2)` pair `(U1_flux, U2_flux)` exhibiting a strictly nonzero boundary
divergence integral in `T001_152.winding_mul_boundary`. -/
def U1_flux (x : Space) : Mat := su2Exp (x 0) 1 0 0 * su2Exp (π / 4 * x 2) 0 0 1

def U2_flux (x : Space) : Mat := su2Exp (x 1) 0 1 0

theorem contDiff_U1_flux : ContDiff ℝ ∞ U1_flux :=
  (contDiff_su2Exp (contDiff_coord 0) 1 0 0).mul
    (contDiff_su2Exp (contDiff_const.mul (contDiff_coord 2)) 0 0 1)

theorem contDiff_U2_flux : ContDiff ℝ ∞ U2_flux :=
  contDiff_su2Exp (contDiff_coord 1) 0 1 0

theorem U1_flux_su (x : Space) : U1_flux x ∈ specialUnitaryGroup (Fin 2) ℂ :=
  mul_mem (su2Exp_su (by norm_num) _) (su2Exp_su (by norm_num) _)

theorem U2_flux_su (x : Space) : U2_flux x ∈ specialUnitaryGroup (Fin 2) ℂ :=
  su2Exp_su (by norm_num) _

/-- **Nonzero boundary flux in winding additivity (`T001_152.winding_mul_boundary`):**
`U1_flux` and `U2_flux` are smooth `SU(2)` maps with individual winding `0`, boundary divergence
integral `-2 ≠ 0`, and product winding `1 / (4π²) ≠ 0 = W[U1_flux] + W[U2_flux]`. -/
theorem boundary_flux_winding_mul_nonzero :
    winding (traceCLM 2) U1_flux 0 1 = 0 ∧
    winding (traceCLM 2) U2_flux 0 1 = 0 ∧
    (∫ x in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) (leftLog U1_flux) (rightLog U2_flux)) x) = -2 ∧
    winding (traceCLM 2) (fun x => U1_flux x * U2_flux x) 0 1 = 1 / (4 * (π : ℂ) ^ 2) ∧
    winding (traceCLM 2) (fun x => U1_flux x * U2_flux x) 0 1 ≠
      winding (traceCLM 2) U1_flux 0 1 + winding (traceCLM 2) U2_flux 0 1 := by
  have h1cd : ContDiff ℝ 2 U1_flux :=
    contDiff_U1_flux.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have h2cd : ContDiff ℝ 2 U2_flux :=
    contDiff_U2_flux.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have u1 : ∀ x, IsUnit (U1_flux x) := fun x => isUnit_of_su (U1_flux_su x)
  have u2 : ∀ x, IsUnit (U2_flux x) := fun x => isUnit_of_su (U2_flux_su x)
  have hinv1 (x : Space) : T001_152.inv U1_flux x =
      su2Exp (-(π / 4 * x 2)) 0 0 1 * su2Exp (-x 0) 1 0 0 := by
    have hm : (su2Exp (-(π / 4 * x 2)) 0 0 1 * su2Exp (-x 0) 1 0 0) * U1_flux x = 1 := by
      unfold U1_flux
      rw [mul_assoc, ← mul_assoc (su2Exp (-x 0) 1 0 0),
        (su2Exp_inv_mul (by norm_num) (x 0)).1, one_mul,
        (su2Exp_inv_mul (by norm_num) (π / 4 * x 2)).1]
    have h := congrArg (· * T001_152.inv U1_flux x) hm
    rw [mul_assoc, mul_inv u1 x, mul_one, one_mul] at h
    exact h.symm
  have hinv2 (x : Space) : T001_152.inv U2_flux x = su2Exp (-x 1) 0 1 0 := by
    have hm := (su2Exp_inv_mul (a := 0) (b := 1) (c := 0) (by norm_num) (x 1)).1
    have hmu : su2Exp (x 1) 0 1 0 * T001_152.inv U2_flux x = 1 := mul_inv u2 x
    have h := congrArg (· * T001_152.inv U2_flux x) hm
    rw [mul_assoc, hmu, mul_one, one_mul] at h
    exact h.symm
  have hL1_0 (x : Space) : leftLog U1_flux 0 x =
      I • pauli (Real.cos (π / 2 * x 2)) (Real.sin (π / 2 * x 2)) 0 := by
    have hA_diff : DifferentiableAt ℝ (fun y : Space => su2Exp (y 0) 1 0 0) x :=
      (contDiff_su2Exp (contDiff_coord 0) 1 0 0).differentiable (by simp) x
    have hB_diff : DifferentiableAt ℝ (fun y : Space => su2Exp (π / 4 * y 2) 0 0 1) x :=
      (contDiff_su2Exp (contDiff_const.mul (contDiff_coord 2)) 0 0 1).differentiable (by simp) x
    have hpA : pd 0 (fun y : Space => su2Exp (y 0) 1 0 0) x =
        (I • pauli 1 0 0) * su2Exp (x 0) 1 0 0 := by
      have h := pd_su2Exp_coord 0 1 (a := 1) (b := 0) (c := 0) (by norm_num) x
      simpa [one_mul, smul_mul_assoc] using h
    have hpB : pd 0 (fun y : Space => su2Exp (π / 4 * y 2) 0 0 1) x = 0 := by
      refine pd_eq_of_line hB_diff ?_
      have e : (fun t => su2Exp (π / 4 * Function.update x 0 t 2) 0 0 1) =
          fun _ => su2Exp (π / 4 * x 2) 0 0 1 := by funext t; simp
      rw [e]; exact hasDerivAt_const _ _
    have hp0 : pd 0 U1_flux x = ((I • pauli 1 0 0) * su2Exp (x 0) 1 0 0) *
        su2Exp (π / 4 * x 2) 0 0 1 := by
      change pd 0 (fun y => su2Exp (y 0) 1 0 0 * su2Exp (π / 4 * y 2) 0 0 1) x = _
      rw [pd_mul hA_diff hB_diff, hpA, hpB, mul_zero, add_zero]
    rw [leftLog, hinv1, hp0]
    have hstep : su2Exp (-(π / 4 * x 2)) 0 0 1 * su2Exp (-x 0) 1 0 0 *
        (I • pauli 1 0 0 * su2Exp (x 0) 1 0 0 * su2Exp (π / 4 * x 2) 0 0 1) =
        I • (su2Exp (-(π / 4 * x 2)) 0 0 1 * pauli 1 0 0 * su2Exp (π / 4 * x 2) 0 0 1) := by
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      apply congrArg (I • ·)
      rw [← mul_assoc (su2Exp (-x 0) 1 0 0),
        show pauli 1 0 0 = pauli (1 : ℝ) (0 : ℝ) (0 : ℝ) by norm_num,
        ← pauli_comm_su2Exp (-x 0) 1 0 0, mul_assoc (pauli (1 : ℝ) (0 : ℝ) (0 : ℝ)),
        ← mul_assoc (su2Exp (-x 0) 1 0 0),
        (su2Exp_inv_mul (a := 1) (b := 0) (c := 0) (by norm_num) (x 0)).1, one_mul]
    rw [hstep, conj_sigma1_by_sigma3, show 2 * (π / 4 * x 2) = π / 2 * x 2 by ring]
  have hL1_1 (x : Space) : leftLog U1_flux 1 x = 0 := by
    have hp1 : pd 1 U1_flux x = 0 := by
      refine pd_eq_of_line (contDiff_U1_flux.differentiable (by simp) x) ?_
      have e : (fun t => U1_flux (Function.update x 1 t)) = fun _ => U1_flux x := by
        funext t; simp [U1_flux]
      rw [e]; exact hasDerivAt_const _ _
    rw [leftLog, hp1, mul_zero]
  have hL1_2 (x : Space) : leftLog U1_flux 2 x = ((π / 4 : ℝ) * I) • pauli 0 0 1 := by
    have hA_diff : DifferentiableAt ℝ (fun y : Space => su2Exp (y 0) 1 0 0) x :=
      (contDiff_su2Exp (contDiff_coord 0) 1 0 0).differentiable (by simp) x
    have hB_diff : DifferentiableAt ℝ (fun y : Space => su2Exp (π / 4 * y 2) 0 0 1) x :=
      (contDiff_su2Exp (contDiff_const.mul (contDiff_coord 2)) 0 0 1).differentiable (by simp) x
    have hpA : pd 2 (fun y : Space => su2Exp (y 0) 1 0 0) x = 0 := by
      refine pd_eq_of_line hA_diff ?_
      have e : (fun t => su2Exp (Function.update x 2 t 0) 1 0 0) =
          fun _ => su2Exp (x 0) 1 0 0 := by funext t; simp
      rw [e]; exact hasDerivAt_const _ _
    have hpB := pd_su2Exp_coord 2 (π / 4) (a := 0) (b := 0) (c := 1) (by norm_num) x
    push_cast at hpB
    have hp2 : pd 2 U1_flux x = su2Exp (x 0) 1 0 0 *
        (((π / 4 : ℝ) * I) • (pauli 0 0 1 * su2Exp (π / 4 * x 2) 0 0 1)) := by
      change pd 2 (fun y => su2Exp (y 0) 1 0 0 * su2Exp (π / 4 * y 2) 0 0 1) x = _
      rw [pd_mul hA_diff hB_diff, hpA, hpB, zero_mul, zero_add]
      push_cast; rfl
    rw [leftLog, hinv1, hp2]
    simp only [mul_smul_comm, mul_assoc]
    rw [← mul_assoc (su2Exp (-x 0) 1 0 0),
      (su2Exp_inv_mul (a := 1) (b := 0) (c := 0) (by norm_num) (x 0)).1, one_mul,
      ← mul_assoc (su2Exp (-(π / 4 * x 2)) 0 0 1),
      show pauli 0 0 1 = pauli (0 : ℝ) (0 : ℝ) (1 : ℝ) by norm_num,
      ← pauli_comm_su2Exp (-(π / 4 * x 2)) 0 0 1, mul_assoc,
      (su2Exp_inv_mul (a := 0) (b := 0) (c := 1) (by norm_num) (π / 4 * x 2)).1, mul_one]
  have hR2_0 (x : Space) : rightLog U2_flux 0 x = 0 := by
    have hp : pd 0 U2_flux x = 0 := by
      refine pd_eq_of_line (contDiff_U2_flux.differentiable (by simp) x) ?_
      have e : (fun t => U2_flux (Function.update x 0 t)) = fun _ => U2_flux x := by
        funext t; simp [U2_flux]
      rw [e]; exact hasDerivAt_const _ _
    rw [rightLog, hp, zero_mul]
  have hR2_1 (x : Space) : rightLog U2_flux 1 x = I • pauli 0 1 0 := by
    have hp : pd 1 U2_flux x = I • (pauli 0 1 0 * su2Exp (x 1) 0 1 0) := by
      change pd 1 (fun y => su2Exp (y 1) 0 1 0) x = _
      have h := pd_su2Exp_coord 1 1 (a := 0) (b := 1) (c := 0) (by norm_num) x
      simpa [one_mul] using h
    rw [rightLog, hinv2, hp, smul_mul_assoc, mul_assoc,
      (su2Exp_inv_mul (a := 0) (b := 1) (c := 0) (by norm_num) (x 1)).2, mul_one]
  have hR2_2 (x : Space) : rightLog U2_flux 2 x = 0 := by
    have hp : pd 2 U2_flux x = 0 := by
      refine pd_eq_of_line (contDiff_U2_flux.differentiable (by simp) x) ?_
      have e : (fun t => U2_flux (Function.update x 2 t)) = fun _ => U2_flux x := by
        funext t; simp [U2_flux]
      rw [e]; exact hasDerivAt_const _ _
    rw [rightLog, hp, zero_mul]
  have hW1 : winding (traceCLM 2) U1_flux 0 1 = 0 := by
    have hc : ∀ x, cube (traceCLM 2) (val (leftLog U1_flux) x) = 0 := fun x => by
      simp [cube, pair, wedge, val, hL1_1]
    simp [winding, hc]
  have hW2 : winding (traceCLM 2) U2_flux 0 1 = 0 := by
    have hL2_0 (x : Space) : leftLog U2_flux 0 x = 0 := by
      have hp : pd 0 U2_flux x = 0 := by
        refine pd_eq_of_line (contDiff_U2_flux.differentiable (by simp) x) ?_
        have e : (fun t => U2_flux (Function.update x 0 t)) = fun _ => U2_flux x := by
          funext t; simp [U2_flux]
        rw [e]; exact hasDerivAt_const _ _
      rw [leftLog, hp, mul_zero]
    have hc : ∀ x, cube (traceCLM 2) (val (leftLog U2_flux) x) = 0 := fun x => by
      simp [cube, pair, wedge, val, hL2_0]
    simp [winding, hc]
  have hflux : ∀ x : Space,
      flux (traceCLM 2) (leftLog U1_flux) (rightLog U2_flux) x =
        ![0, 0, (-2 * (Real.sin (π / 2 * x 2) : ℂ))] := by
    intro x
    ext i
    fin_cases i
    · simp [flux, wedge, val, hL1_1, hL1_2, hR2_1, hR2_2, traceCLM_apply, pauli, trace_fin_two]
    · simp [flux, wedge, val, hL1_0, hL1_2, hR2_0, hR2_2]
    · simp [flux, wedge, val, hL1_0, hL1_1, hR2_0, hR2_1, traceCLM_apply, pauli, trace_fin_two]
      linear_combination (2 * Complex.sin ((π : ℂ) / 2 * (x 2 : ℂ))) * Complex.I_sq
  have hdiv : ∀ x : Space,
      divergence (flux (traceCLM 2) (leftLog U1_flux) (rightLog U2_flux)) x =
        ((-π * Real.cos (π / 2 * x 2) : ℝ) : ℂ) := by
    intro x
    have hf0 : (fun y => flux (traceCLM 2) (leftLog U1_flux) (rightLog U2_flux) y 0) = fun _ => 0 := by
      funext y; simp [hflux]
    have hf1 : (fun y => flux (traceCLM 2) (leftLog U1_flux) (rightLog U2_flux) y 1) = fun _ => 0 := by
      funext y; simp [hflux]
    have hf2 : (fun y => flux (traceCLM 2) (leftLog U1_flux) (rightLog U2_flux) y 2) =
        fun y => (-2 : ℂ) * (Real.sin (π / 2 * y 2) : ℂ) := by
      funext y; simp [hflux]
    have hd2 : pd 2 (fun y => (-2 : ℂ) * (Real.sin (π / 2 * y 2) : ℂ)) x =
        ((-π * Real.cos (π / 2 * x 2) : ℝ) : ℂ) := by
      have hcd : ContDiff ℝ 1 (fun y : Space => (-2 : ℂ) * (Real.sin (π / 2 * y 2) : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 2))) |>.of_le (by simp))
      refine pd_eq_of_line (hcd.differentiable one_ne_zero x) ?_
      have hlin : HasDerivAt (fun t => π / 2 * t) (π / 2) (x 2) := by
        simpa using (hasDerivAt_id (x 2)).const_mul (π / 2)
      have hsin := ((hlin.sin).ofReal_comp).const_mul (-2 : ℂ)
      refine hsin.congr_deriv ?_
      push_cast; ring
    simp only [divergence, Fin.sum_univ_three, hf0, hf1, hf2, pd_const, zero_add, hd2]
  have hint : ∫ x in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) (leftLog U1_flux) (rightLog U2_flux)) x = -2 := by
    simp_rw [hdiv]
    rw [integral_unit_cube_coord2 (fun t => ((-π * Real.cos (π / 2 * t) : ℝ) : ℂ))]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => ((-2 * Real.sin (π / 2 * s) : ℝ) : ℂ))
          (((-π * Real.cos (π / 2 * t) : ℝ) : ℂ)) t := by
      intro t _
      have hlin : HasDerivAt (fun s => π / 2 * s) (π / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (π / 2)
      have h := (((hlin.sin).const_mul (-2 : ℝ)).ofReal_comp)
      refine h.congr_deriv ?_
      push_cast; ring
    have hc : Continuous (fun t : ℝ => ((-π * Real.cos (π / 2 * t) : ℝ) : ℂ)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
    simp [Real.sin_pi_div_two]
  have hprod : winding (traceCLM 2) (fun x => U1_flux x * U2_flux x) 0 1 =
      1 / (4 * (π : ℂ) ^ 2) := by
    rw [winding_mul_boundary (traceCLM 2) (traceCLM_comm 2) h1cd h2cd u1 u2, hW1, hW2, hint]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    norm_num
  have hne : (1 : ℂ) / (4 * (π : ℂ) ^ 2) ≠ 0 := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hπ]
  refine ⟨hW1, hW2, hint, hprod, ?_⟩
  rw [hprod, hW1, hW2, add_zero]
  exact hne

/-- Non-periodic `C¹` potential `A_lin_flux(x) = (x₂ σ₂, 0, 0)` paired with periodic `SU(2)` map
`U_per_flux(x) = exp(2π i x₁ σ₂)`. -/
def U_per_flux (x : Space) : Mat := su2Exp (2 * π * x 1) 0 1 0

def A_lin_flux : Fin 3 → Space → Mat :=
  ![fun x => (x 2 : ℂ) • pauli 0 1 0, fun _ => 0, fun _ => 0]

/-- **Nonzero boundary flux in `T001_152.csFunctional_gauge_boundary` (periodic `U`, non-periodic `A`):**
Even though `U_per_flux` is smooth, `SU(2)`-valued, and period-one with winding `0`, the linear
potential `A_lin_flux` yields boundary divergence integral `4πi ≠ 0` and Chern–Simons shift
`-1 / (2π) ≠ 0 = W[U_per_flux]`. -/
theorem boundary_flux_cs_nonperiodic_A :
    Periodic3 U_per_flux ∧
    (∀ x, U_per_flux x ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
    winding (traceCLM 2) U_per_flux 0 1 = 0 ∧
    (∫ x in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) A_lin_flux (rightLog U_per_flux)) x) = 4 * (π : ℂ) * I ∧
    csFunctional (traceCLM 2) (gauge I U_per_flux A_lin_flux) 0 1 -
      csFunctional (traceCLM 2) A_lin_flux 0 1 = -(1 / (2 * (π : ℂ))) ∧
    csFunctional (traceCLM 2) (gauge I U_per_flux A_lin_flux) 0 1 -
      csFunctional (traceCLM 2) A_lin_flux 0 1 ≠ winding (traceCLM 2) U_per_flux 0 1 := by
  have hUcd : ContDiff ℝ ∞ U_per_flux :=
    contDiff_su2Exp (contDiff_const.mul (contDiff_coord 1)) 0 1 0
  have hU2 : ContDiff ℝ 2 U_per_flux := hUcd.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hUsu : ∀ x, U_per_flux x ∈ specialUnitaryGroup (Fin 2) ℂ :=
    fun x => su2Exp_su (by norm_num) _
  have uU : ∀ x, IsUnit (U_per_flux x) := fun x => isUnit_of_su (hUsu x)
  have hper : Periodic3 U_per_flux := by
    intro i x
    fin_cases i
    · simp [U_per_flux]
    · have h : 2 * π * (x 1 + 1) = 2 * π * x 1 + 2 * π := by ring
      simp [U_per_flux, su2Exp, h, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · simp [U_per_flux]
  have hA : ∀ i, ContDiff ℝ 1 (A_lin_flux i) := by
    intro i; fin_cases i
    · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_coord 2)).smul contDiff_const).of_le
        (by exact WithTop.coe_le_coe.mpr le_top)
    · exact contDiff_const
    · exact contDiff_const
  have hinvU (x : Space) : T001_152.inv U_per_flux x = su2Exp (-(2 * π * x 1)) 0 1 0 := by
    have hm := (su2Exp_inv_mul (a := 0) (b := 1) (c := 0) (by norm_num) (2 * π * x 1)).1
    have hmu : su2Exp (2 * π * x 1) 0 1 0 * T001_152.inv U_per_flux x = 1 := mul_inv uU x
    have h := congrArg (· * T001_152.inv U_per_flux x) hm
    rw [mul_assoc, hmu, mul_one, one_mul] at h
    exact h.symm
  have hR0 (x : Space) : rightLog U_per_flux 0 x = 0 := by
    have hp : pd 0 U_per_flux x = 0 := by
      refine pd_eq_of_line (hUcd.differentiable (by simp) x) ?_
      have e : (fun t => U_per_flux (Function.update x 0 t)) = fun _ => U_per_flux x := by
        funext t; simp [U_per_flux]
      rw [e]; exact hasDerivAt_const _ _
    rw [rightLog, hp, zero_mul]
  have hR1 (x : Space) : rightLog U_per_flux 1 x = ((2 * π : ℝ) * I) • pauli 0 1 0 := by
    have hp : pd 1 U_per_flux x =
        (((2 * π : ℝ) : ℂ) * I) • (pauli 0 1 0 * su2Exp (2 * π * x 1) 0 1 0) :=
      pd_su2Exp_coord 1 (2 * π) (a := 0) (b := 1) (c := 0) (by norm_num) x
    rw [rightLog, hinvU, hp, smul_mul_assoc, mul_assoc,
      (su2Exp_inv_mul (a := 0) (b := 1) (c := 0) (by norm_num) (2 * π * x 1)).2, mul_one]
  have hR2 (x : Space) : rightLog U_per_flux 2 x = 0 := by
    have hp : pd 2 U_per_flux x = 0 := by
      refine pd_eq_of_line (hUcd.differentiable (by simp) x) ?_
      have e : (fun t => U_per_flux (Function.update x 2 t)) = fun _ => U_per_flux x := by
        funext t; simp [U_per_flux]
      rw [e]; exact hasDerivAt_const _ _
    rw [rightLog, hp, zero_mul]
  have hW : winding (traceCLM 2) U_per_flux 0 1 = 0 := by
    have hL0 (x : Space) : leftLog U_per_flux 0 x = 0 := by
      have hp : pd 0 U_per_flux x = 0 := by
        refine pd_eq_of_line (hUcd.differentiable (by simp) x) ?_
        have e : (fun t => U_per_flux (Function.update x 0 t)) = fun _ => U_per_flux x := by
          funext t; simp [U_per_flux]
        rw [e]; exact hasDerivAt_const _ _
      rw [leftLog, hp, mul_zero]
    have hc : ∀ x, cube (traceCLM 2) (val (leftLog U_per_flux) x) = 0 := fun x => by
      simp [cube, pair, wedge, val, hL0]
    simp [winding, hc]
  have hflux : ∀ x : Space,
      flux (traceCLM 2) A_lin_flux (rightLog U_per_flux) x =
        ![0, 0, (4 * (π : ℂ) * I) * (x 2 : ℂ)] := by
    intro x
    ext i
    fin_cases i
    · simp [flux, wedge, val, A_lin_flux]
    · simp [flux, wedge, val, A_lin_flux, hR0, hR2]
    · simp only [flux, wedge, val, A_lin_flux, hR1, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.tail_cons, zero_mul, sub_zero,
        smul_mul_smul_comm, map_smul, traceCLM_apply, smul_eq_mul, pauli, trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one]
      push_cast
      linear_combination (-4 * (π : ℂ) * (x 2 : ℂ) * I) * Complex.I_sq
  have hdiv : ∀ x : Space,
      divergence (flux (traceCLM 2) A_lin_flux (rightLog U_per_flux)) x = 4 * (π : ℂ) * I := by
    intro x
    have hf0 : (fun y => flux (traceCLM 2) A_lin_flux (rightLog U_per_flux) y 0) = fun _ => 0 := by
      funext y; simp [hflux]
    have hf1 : (fun y => flux (traceCLM 2) A_lin_flux (rightLog U_per_flux) y 1) = fun _ => 0 := by
      funext y; simp [hflux]
    have hf2 : (fun y => flux (traceCLM 2) A_lin_flux (rightLog U_per_flux) y 2) =
        fun y => (4 * (π : ℂ) * I) * (y 2 : ℂ) := by
      funext y; simp [hflux]
    have hd2 : pd 2 (fun y : Space => (4 * (π : ℂ) * I) * (y 2 : ℂ)) x = 4 * (π : ℂ) * I := by
      have hcd : ContDiff ℝ 1 (fun y : Space => (4 * (π : ℂ) * I) * (y 2 : ℂ)) :=
        contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_coord 2)).of_le (by simp))
      refine pd_eq_of_line (hcd.differentiable one_ne_zero x) ?_
      have h := (((hasDerivAt_id (x 2)).ofReal_comp).const_mul (4 * (π : ℂ) * I))
      simpa [Function.update] using h
    simp only [divergence, Fin.sum_univ_three, hf0, hf1, hf2, pd_const, zero_add, hd2]
  have hint : ∫ x in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) A_lin_flux (rightLog U_per_flux)) x = 4 * (π : ℂ) * I := by
    simp [hdiv, volume_real_unit_cube]
  have hshift : csFunctional (traceCLM 2) (gauge I U_per_flux A_lin_flux) 0 1 -
      csFunctional (traceCLM 2) A_lin_flux 0 1 = -(1 / (2 * (π : ℂ))) := by
    rw [csFunctional_gauge_boundary (traceCLM 2) (traceCLM_comm 2) hU2 uU hA, hW, hint, zero_add]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : I * (4 * (π : ℂ) * I) = -(4 * (π : ℂ)) := by
      linear_combination 4 * (π : ℂ) * Complex.I_sq
    rw [hI]
    field_simp
    ring
  have hne : -(1 / (2 * (π : ℂ))) ≠ 0 := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hπ]
  refine ⟨hper, hUsu, hW, hint, hshift, ?_⟩
  rw [hshift, hW]
  exact hne

/-- Constant/periodic potential `A_const_flux = (0, σ₂, 0)` paired with non-periodic `SU(2)` map
`U_nonper_flux(x) = exp(i (π/4) x₀ σ₁) exp(i x₂ σ₃)`. -/
def A_const_flux : Fin 3 → Space → Mat :=
  ![fun _ => 0, fun _ => pauli 0 1 0, fun _ => 0]

def U_nonper_flux (x : Space) : Mat := su2Exp (π / 4 * x 0) 1 0 0 * su2Exp (x 2) 0 0 1

/-- **Nonzero boundary flux in `T001_152.csFunctional_gauge_boundary` (periodic `A`, non-periodic `U`):**
Even though `A_const_flux` is constant (hence periodic), the non-periodic `SU(2)` map
`U_nonper_flux` (winding `0`) yields boundary divergence integral `2i ≠ 0` and Chern–Simons shift
`-1 / (4π²) ≠ 0 = W[U_nonper_flux]`. -/
theorem boundary_flux_cs_nonperiodic_U :
    (∀ i, Periodic3 (A_const_flux i)) ∧
    (∀ x, U_nonper_flux x ∈ specialUnitaryGroup (Fin 2) ℂ) ∧
    winding (traceCLM 2) U_nonper_flux 0 1 = 0 ∧
    (∫ x in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) A_const_flux (rightLog U_nonper_flux)) x) = 2 * I ∧
    csFunctional (traceCLM 2) (gauge I U_nonper_flux A_const_flux) 0 1 -
      csFunctional (traceCLM 2) A_const_flux 0 1 = -(1 / (4 * (π : ℂ) ^ 2)) ∧
    csFunctional (traceCLM 2) (gauge I U_nonper_flux A_const_flux) 0 1 -
      csFunctional (traceCLM 2) A_const_flux 0 1 ≠ winding (traceCLM 2) U_nonper_flux 0 1 := by
  have hUcd : ContDiff ℝ ∞ U_nonper_flux :=
    (contDiff_su2Exp (contDiff_const.mul (contDiff_coord 0)) 1 0 0).mul
      (contDiff_su2Exp (contDiff_coord 2) 0 0 1)
  have hU2 : ContDiff ℝ 2 U_nonper_flux := hUcd.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hUsu : ∀ x, U_nonper_flux x ∈ specialUnitaryGroup (Fin 2) ℂ :=
    fun x => mul_mem (su2Exp_su (by norm_num) _) (su2Exp_su (by norm_num) _)
  have uU : ∀ x, IsUnit (U_nonper_flux x) := fun x => isUnit_of_su (hUsu x)
  have hA : ∀ i, ContDiff ℝ 1 (A_const_flux i) := by
    intro i; fin_cases i <;> exact contDiff_const
  have pA : ∀ i, Periodic3 (A_const_flux i) := by
    intro i; fin_cases i <;> intro _ _ <;> rfl
  have hinvU (x : Space) : T001_152.inv U_nonper_flux x =
      su2Exp (-x 2) 0 0 1 * su2Exp (-(π / 4 * x 0)) 1 0 0 := by
    have hm : (su2Exp (-x 2) 0 0 1 * su2Exp (-(π / 4 * x 0)) 1 0 0) * U_nonper_flux x = 1 := by
      unfold U_nonper_flux
      rw [mul_assoc, ← mul_assoc (su2Exp (-(π / 4 * x 0)) 1 0 0),
        (su2Exp_inv_mul (by norm_num) (π / 4 * x 0)).1, one_mul,
        (su2Exp_inv_mul (by norm_num) (x 2)).1]
    have h := congrArg (· * T001_152.inv U_nonper_flux x) hm
    rw [mul_assoc, mul_inv uU x, mul_one, one_mul] at h
    exact h.symm
  have hR0 (x : Space) : rightLog U_nonper_flux 0 x = ((π / 4 : ℝ) * I) • pauli 1 0 0 := by
    have hA_diff : DifferentiableAt ℝ (fun y : Space => su2Exp (π / 4 * y 0) 1 0 0) x :=
      (contDiff_su2Exp (contDiff_const.mul (contDiff_coord 0)) 1 0 0).differentiable (by simp) x
    have hB_diff : DifferentiableAt ℝ (fun y : Space => su2Exp (y 2) 0 0 1) x :=
      (contDiff_su2Exp (contDiff_coord 2) 0 0 1).differentiable (by simp) x
    have hpA := pd_su2Exp_coord 0 (π / 4) (a := 1) (b := 0) (c := 0) (by norm_num) x
    push_cast at hpA
    have hpB : pd 0 (fun y : Space => su2Exp (y 2) 0 0 1) x = 0 := by
      refine pd_eq_of_line hB_diff ?_
      have e : (fun t => su2Exp (Function.update x 0 t 2) 0 0 1) =
          fun _ => su2Exp (x 2) 0 0 1 := by funext t; simp
      rw [e]; exact hasDerivAt_const _ _
    have hp : pd 0 U_nonper_flux x =
        (((π / 4 : ℝ) * I) • (pauli 1 0 0 * su2Exp (π / 4 * x 0) 1 0 0)) *
          su2Exp (x 2) 0 0 1 := by
      change pd 0 (fun y => su2Exp (π / 4 * y 0) 1 0 0 * su2Exp (y 2) 0 0 1) x = _
      rw [pd_mul hA_diff hB_diff, hpA, hpB, mul_zero, add_zero]
      push_cast; rfl
    rw [rightLog, hinvU, hp]
    simp only [smul_mul_assoc, mul_assoc]
    rw [← mul_assoc (su2Exp (x 2) 0 0 1),
      (su2Exp_inv_mul (a := 0) (b := 0) (c := 1) (by norm_num) (x 2)).2, one_mul,
      (su2Exp_inv_mul (a := 1) (b := 0) (c := 0) (by norm_num) (π / 4 * x 0)).2, mul_one]
  have hR1 (x : Space) : rightLog U_nonper_flux 1 x = 0 := by
    have hp : pd 1 U_nonper_flux x = 0 := by
      refine pd_eq_of_line (hUcd.differentiable (by simp) x) ?_
      have e : (fun t => U_nonper_flux (Function.update x 1 t)) = fun _ => U_nonper_flux x := by
        funext t; simp [U_nonper_flux]
      rw [e]; exact hasDerivAt_const _ _
    rw [rightLog, hp, zero_mul]
  have hR2 (x : Space) : rightLog U_nonper_flux 2 x =
      I • pauli 0 (Real.sin (π / 2 * x 0)) (Real.cos (π / 2 * x 0)) := by
    have hA_diff : DifferentiableAt ℝ (fun y : Space => su2Exp (π / 4 * y 0) 1 0 0) x :=
      (contDiff_su2Exp (contDiff_const.mul (contDiff_coord 0)) 1 0 0).differentiable (by simp) x
    have hB_diff : DifferentiableAt ℝ (fun y : Space => su2Exp (y 2) 0 0 1) x :=
      (contDiff_su2Exp (contDiff_coord 2) 0 0 1).differentiable (by simp) x
    have hpA : pd 2 (fun y : Space => su2Exp (π / 4 * y 0) 1 0 0) x = 0 := by
      refine pd_eq_of_line hA_diff ?_
      have e : (fun t => su2Exp (π / 4 * Function.update x 2 t 0) 1 0 0) =
          fun _ => su2Exp (π / 4 * x 0) 1 0 0 := by funext t; simp
      rw [e]; exact hasDerivAt_const _ _
    have hpB : pd 2 (fun y : Space => su2Exp (y 2) 0 0 1) x =
        (I • pauli 0 0 1) * su2Exp (x 2) 0 0 1 := by
      have h := pd_su2Exp_coord 2 1 (a := 0) (b := 0) (c := 1) (by norm_num) x
      simpa [one_mul, smul_mul_assoc] using h
    have hp : pd 2 U_nonper_flux x =
        su2Exp (π / 4 * x 0) 1 0 0 * ((I • pauli 0 0 1) * su2Exp (x 2) 0 0 1) := by
      change pd 2 (fun y => su2Exp (π / 4 * y 0) 1 0 0 * su2Exp (y 2) 0 0 1) x = _
      rw [pd_mul hA_diff hB_diff, hpA, hpB, zero_mul, zero_add]
    rw [rightLog, hinvU, hp]
    have hstep : su2Exp (π / 4 * x 0) 1 0 0 * (I • pauli 0 0 1 * su2Exp (x 2) 0 0 1) *
        (su2Exp (-x 2) 0 0 1 * su2Exp (-(π / 4 * x 0)) 1 0 0) =
        I • (su2Exp (π / 4 * x 0) 1 0 0 * pauli 0 0 1 * su2Exp (-(π / 4 * x 0)) 1 0 0) := by
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      apply congrArg (I • ·)
      rw [← mul_assoc (su2Exp (x 2) 0 0 1),
        (su2Exp_inv_mul (a := 0) (b := 0) (c := 1) (by norm_num) (x 2)).2, one_mul]
    rw [hstep, conj_sigma3_by_sigma1, show 2 * (π / 4 * x 0) = π / 2 * x 0 by ring]
  have hW : winding (traceCLM 2) U_nonper_flux 0 1 = 0 := by
    have hL1 (x : Space) : leftLog U_nonper_flux 1 x = 0 := by
      have hp : pd 1 U_nonper_flux x = 0 := by
        refine pd_eq_of_line (hUcd.differentiable (by simp) x) ?_
        have e : (fun t => U_nonper_flux (Function.update x 1 t)) = fun _ => U_nonper_flux x := by
          funext t; simp [U_nonper_flux]
        rw [e]; exact hasDerivAt_const _ _
      rw [leftLog, hp, mul_zero]
    have hc : ∀ x, cube (traceCLM 2) (val (leftLog U_nonper_flux) x) = 0 := fun x => by
      simp [cube, pair, wedge, val, hL1]
    simp [winding, hc]
  have hflux : ∀ x : Space,
      flux (traceCLM 2) A_const_flux (rightLog U_nonper_flux) x =
        ![(2 * I) * (Real.sin (π / 2 * x 0) : ℂ), 0, 0] := by
    intro x
    ext i
    fin_cases i
    · simp [flux, wedge, val, A_const_flux, hR2, traceCLM_apply, pauli, trace_fin_two]
      linear_combination (-2 * Complex.sin ((π : ℂ) / 2 * (x 0 : ℂ)) * I) * Complex.I_sq
    · simp [flux, wedge, val, A_const_flux]
    · simp [flux, wedge, val, A_const_flux, hR0, hR1, traceCLM_apply, pauli, trace_fin_two]
  have hdiv : ∀ x : Space,
      divergence (flux (traceCLM 2) A_const_flux (rightLog U_nonper_flux)) x =
        ((π * Real.cos (π / 2 * x 0) : ℝ) : ℂ) * I := by
    intro x
    have hf0 : (fun y => flux (traceCLM 2) A_const_flux (rightLog U_nonper_flux) y 0) =
        fun y => (2 * I) * (Real.sin (π / 2 * y 0) : ℂ) := by
      funext y; simp [hflux]
    have hf1 : (fun y => flux (traceCLM 2) A_const_flux (rightLog U_nonper_flux) y 1) =
        fun _ => 0 := by
      funext y; simp [hflux]
    have hf2 : (fun y => flux (traceCLM 2) A_const_flux (rightLog U_nonper_flux) y 2) =
        fun _ => 0 := by
      funext y; simp [hflux]
    have hd0 : pd 0 (fun y : Space => (2 * I) * (Real.sin (π / 2 * y 0) : ℂ)) x =
        ((π * Real.cos (π / 2 * x 0) : ℝ) : ℂ) * I := by
      have hcd : ContDiff ℝ 1 (fun y : Space => (2 * I) * (Real.sin (π / 2 * y 0) : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_coord 0))) |>.of_le (by simp))
      refine pd_eq_of_line (hcd.differentiable one_ne_zero x) ?_
      have hlin : HasDerivAt (fun t => π / 2 * t) (π / 2) (x 0) := by
        simpa using (hasDerivAt_id (x 0)).const_mul (π / 2)
      have hsin := ((hlin.sin).ofReal_comp).const_mul (2 * I)
      refine hsin.congr_deriv ?_
      push_cast; ring
    simp only [divergence, Fin.sum_univ_three, hf0, hf1, hf2, pd_const, add_zero, hd0]
  have hint : ∫ x in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) A_const_flux (rightLog U_nonper_flux)) x = 2 * I := by
    simp_rw [hdiv]
    rw [integral_unit_cube_coord0 (fun t => ((π * Real.cos (π / 2 * t) : ℝ) : ℂ) * I)]
    have hF : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s => ((2 * Real.sin (π / 2 * s) : ℝ) : ℂ) * I)
          (((π * Real.cos (π / 2 * t) : ℝ) : ℂ) * I) t := by
      intro t _
      have hlin : HasDerivAt (fun s => π / 2 * s) (π / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (π / 2)
      have h := (((hlin.sin).const_mul (2 : ℝ)).ofReal_comp).mul_const I
      refine h.congr_deriv ?_
      push_cast; ring
    have hc : Continuous (fun t : ℝ => ((π * Real.cos (π / 2 * t) : ℝ) : ℂ) * I) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
    simp [Real.sin_pi_div_two]
  have hshift : csFunctional (traceCLM 2) (gauge I U_nonper_flux A_const_flux) 0 1 -
      csFunctional (traceCLM 2) A_const_flux 0 1 = -(1 / (4 * (π : ℂ) ^ 2)) := by
    rw [csFunctional_gauge_boundary (traceCLM 2) (traceCLM_comm 2) hU2 uU hA, hW, hint, zero_add]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : I * (2 * I) = -2 := by linear_combination 2 * Complex.I_sq
    rw [hI]
    field_simp
    ring
  have hne : -(1 / (4 * (π : ℂ) ^ 2)) ≠ 0 := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hπ]
  refine ⟨pA, hUsu, hW, hint, hshift, ?_⟩
  rw [hshift, hW]
  exact hne

end NonzeroBoundaryFlux

/-! ## Part 4: Homotopy variational derivative, invariance, and winding integrality -/

section HomotopyInvariance

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- Time derivative `∂_s H(s, x)` of a one-parameter family `H : ℝ → Space → R`. -/
def pdt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : ℝ → Space → E) (s : ℝ) (x : Space) : E :=
  deriv (fun t => H t x) s

/-- Logarithmic homotopy velocity `L_s(s, x) = H(s, x)⁻¹ ∂_s H(s, x)`. -/
def timeLog (H : ℝ → Space → R) (s : ℝ) (x : Space) : R :=
  T001_152.inv (H s) x * pdt H s x

/-- Spatial flux `J(s, x)` of the homotopy variational derivative:
`J_0 = τ(L_s [L_1, L_2])`, `J_1 = τ(L_s [L_2, L_0])`, `J_2 = τ(L_s [L_0, L_1])`. -/
def homotopyFlux (τ : R →L[ℂ] ℂ) (H : ℝ → Space → R) (s : ℝ) (x : Space) : Fin 3 → ℂ :=
  let W := wedge (val (leftLog (H s)) x) (val (leftLog (H s)) x)
  ![τ (timeLog H s x * W.1), τ (timeLog H s x * W.2.1), τ (timeLog H s x * W.2.2)]

lemma contDiff_H_space {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H)) (s : ℝ) :
    ContDiff ℝ 2 (H s) :=
  hH.comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_H_time {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H)) (x : Space) :
    ContDiff ℝ 2 (fun t => H t x) :=
  hH.comp (contDiff_id.prodMk contDiff_const)

lemma pdt_eq_fderiv {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (s : ℝ) (x : Space) :
    pdt H s x = fderiv ℝ (Function.uncurry H) (s, x) (1, 0) := by
  have hd : HasFDerivAt (Function.uncurry H) (fderiv ℝ (Function.uncurry H) (s, x)) (s, x) :=
    (hH.differentiable two_ne_zero (s, x)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (t, x)) (1, (0 : Space)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
  exact (hd.comp_hasDerivAt s hline).deriv

lemma pd_eq_fderiv_uncurry {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (i : Fin 3) (s : ℝ) (x : Space) :
    pd i (H s) x = fderiv ℝ (Function.uncurry H) (s, x) (0, Pi.single i 1) := by
  have hd : HasFDerivAt (Function.uncurry H) (fderiv ℝ (Function.uncurry H) (s, x)) (s, x) :=
    (hH.differentiable two_ne_zero (s, x)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => (s, Function.update x i t))
      (0, Pi.single i (1 : ℝ)) (x i) :=
    (hasDerivAt_const (x i) s).prodMk (hasDerivAt_update x i (x i))
  have hd' : HasFDerivAt (Function.uncurry H) (fderiv ℝ (Function.uncurry H) (s, x))
      (s, Function.update x i (x i)) := by
    rwa [Function.update_eq_self]
  exact pd_eq_of_line ((contDiff_H_space hH s).differentiable two_ne_zero x)
    (by simpa [Function.comp_def] using hd'.comp_hasDerivAt (x i) hline)

lemma contDiff_pdt_uncurry {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H)) :
    ContDiff ℝ 1 (Function.uncurry (pdt H)) := by
  have heq : Function.uncurry (pdt H) =
      fun p : ℝ × Space => fderiv ℝ (Function.uncurry H) p (1, 0) := by
    funext ⟨s, x⟩
    exact pdt_eq_fderiv hH s x
  rw [heq]
  exact (hH.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma contDiff_pd_H_uncurry {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (i : Fin 3) :
    ContDiff ℝ 1 (Function.uncurry (fun s x => pd i (H s) x)) := by
  have heq : Function.uncurry (fun s x => pd i (H s) x) =
      fun p : ℝ × Space => fderiv ℝ (Function.uncurry H) p (0, Pi.single i 1) := by
    funext ⟨s, x⟩
    exact pd_eq_fderiv_uncurry hH i s x
  rw [heq]
  exact (hH.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma contDiff_inv_H_uncurry {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x)) :
    ContDiff ℝ 2 (fun p : ℝ × Space => T001_152.inv (H p.1) p.2) := by
  refine contDiff_iff_contDiffAt.mpr fun ⟨s, x⟩ => ?_
  have h := contDiffAt_ringInverse ℝ (n := 2) (uH s x).unit
  rw [(uH s x).unit_spec] at h
  exact h.comp (s, x) hH.contDiffAt

lemma contDiff_timeLog_uncurry {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x)) :
    ContDiff ℝ 1 (Function.uncurry (timeLog H)) :=
  ((contDiff_inv_H_uncurry hH uH).of_le one_le_two).mul (contDiff_pdt_uncurry hH)

lemma contDiff_leftLog_H_uncurry {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x)) (i : Fin 3) :
    ContDiff ℝ 1 (Function.uncurry (fun s x => leftLog (H s) i x)) :=
  ((contDiff_inv_H_uncurry hH uH).of_le one_le_two).mul (contDiff_pd_H_uncurry hH i)

lemma contDiff_timeLog_space {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x)) (s : ℝ) :
    ContDiff ℝ 1 (timeLog H s) :=
  (contDiff_timeLog_uncurry hH uH).comp (contDiff_const.prodMk contDiff_id)

/-- Mixed partial symmetry `∂_s (∂_i H) = ∂_i (∂_s H)` for `C²` homotopies `H`. -/
lemma pdt_pd_comm {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (i : Fin 3) (s : ℝ) (x : Space) :
    HasDerivAt (fun t => pd i (H t) x) (pd i (pdt H s) x) s := by
  have hd2 : HasFDerivAt (fderiv ℝ (Function.uncurry H))
      (fderiv ℝ (fderiv ℝ (Function.uncurry H)) (s, x)) (s, x) :=
    ((hH.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (s, x)).hasFDerivAt
  have h1 : HasDerivAt (fun t => pd i (H t) x)
      (fderiv ℝ (fderiv ℝ (Function.uncurry H)) (s, x) (1, 0) (0, Pi.single i 1)) s := by
    have hfun : (fun t => pd i (H t) x) =
        fun t => (ContinuousLinearMap.apply ℝ R (0, Pi.single i (1 : ℝ)))
          (fderiv ℝ (Function.uncurry H) (t, x)) :=
      funext fun t => pd_eq_fderiv_uncurry hH i t x
    rw [hfun]
    have hline : HasDerivAt (fun t : ℝ => (t, x)) (1, (0 : Space)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
    have hcomp := hd2.comp_hasDerivAt s hline
    have happ := (ContinuousLinearMap.apply ℝ R (0, Pi.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
      s hcomp
    simpa [Function.comp_def] using happ
  have h2 : pd i (pdt H s) x =
      fderiv ℝ (fderiv ℝ (Function.uncurry H)) (s, x) (0, Pi.single i 1) (1, 0) := by
    have hpdt_cd : ContDiff ℝ 1 (pdt H s) :=
      (contDiff_pdt_uncurry hH).comp (contDiff_const.prodMk contDiff_id)
    refine pd_eq_of_line (hpdt_cd.differentiable one_ne_zero x) ?_
    have hfun : (fun t => pdt H s (Function.update x i t)) =
        fun t => (ContinuousLinearMap.apply ℝ R ((1 : ℝ), (0 : Space)))
          (fderiv ℝ (Function.uncurry H) (s, Function.update x i t)) :=
      funext fun t => pdt_eq_fderiv hH s (Function.update x i t)
    rw [hfun]
    have hline : HasDerivAt (fun t : ℝ => (s, Function.update x i t))
        (0, Pi.single i (1 : ℝ)) (x i) :=
      (hasDerivAt_const (x i) s).prodMk (hasDerivAt_update x i (x i))
    have hd2' : HasFDerivAt (fderiv ℝ (Function.uncurry H))
        (fderiv ℝ (fderiv ℝ (Function.uncurry H)) (s, x)) (s, Function.update x i (x i)) := by
      rwa [Function.update_eq_self]
    have hcomp := hd2'.comp_hasDerivAt (x i) hline
    have happ := (ContinuousLinearMap.apply ℝ R ((1 : ℝ), (0 : Space))).hasFDerivAt.comp_hasDerivAt
      (x i) hcomp
    simpa [Function.comp_def] using happ
  rw [h2, ← (hH.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, Pi.single i 1)]
  exact h1

lemma hasDerivAt_inv_homotopy {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x)) (s : ℝ) (x : Space) :
    HasDerivAt (fun t => T001_152.inv (H t) x)
      (-(T001_152.inv (H s) x * pdt H s x * T001_152.inv (H s) x)) s := by
  have hHt : DifferentiableAt ℝ (fun t => H t x) s :=
    (contDiff_H_time hH x).differentiable two_ne_zero s
  have hVt : DifferentiableAt ℝ (fun t => T001_152.inv (H t) x) s :=
    ((contDiff_inv_H_uncurry hH uH).comp (contDiff_id.prodMk contDiff_const)).differentiable
      two_ne_zero s
  have hmul := hHt.hasDerivAt.mul hVt.hasDerivAt
  have h1 : (fun t => H t x * T001_152.inv (H t) x) = fun _ => 1 :=
    funext fun t => mul_inv (uH t) x
  have h0 : deriv (fun t => H t x) s * T001_152.inv (H s) x +
      H s x * deriv (fun t => T001_152.inv (H t) x) s = 0 := by
    have hconst : HasDerivAt (fun t => H t x * T001_152.inv (H t) x) 0 s := by
      rw [h1]; exact hasDerivAt_const s 1
    exact hmul.unique hconst
  have h2 := congrArg (T001_152.inv (H s) x * ·) h0
  simp only [mul_add, mul_zero, ← mul_assoc, inv_mul (uH s) x, one_mul] at h2
  have hderiv : deriv (fun t => T001_152.inv (H t) x) s =
      -(T001_152.inv (H s) x * pdt H s x * T001_152.inv (H s) x) :=
    eq_neg_of_add_eq_zero_right h2
  rw [← hderiv]
  exact hVt.hasDerivAt

/-- Exact Maurer–Cartan time evolution for a jointly `C²` pointwise-invertible homotopy `H`:
`∂_s L_i = ∂_i L_s + L_i L_s - L_s L_i`. -/
theorem hasDerivAt_leftLog_homotopy {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x)) (i : Fin 3) (s : ℝ) (x : Space) :
    HasDerivAt (fun t => leftLog (H t) i x)
      (pd i (timeLog H s) x + leftLog (H s) i x * timeLog H s x -
        timeLog H s x * leftLog (H s) i x) s := by
  have h1 := hasDerivAt_inv_homotopy hH uH s x
  have h2 := pdt_pd_comm hH i s x
  have hmul := h1.mul h2
  have hpd_Ls : pd i (timeLog H s) x =
      -(leftLog (H s) i x * timeLog H s x) + T001_152.inv (H s) x * pd i (pdt H s) x := by
    have hV := (contDiff_inv (contDiff_H_space hH s) (uH s)).differentiable two_ne_zero x
    have hP : DifferentiableAt ℝ (pdt H s) x :=
      ((contDiff_pdt_uncurry hH).comp (contDiff_const (c := s) |>.prodMk contDiff_id)).differentiable
        one_ne_zero x
    change pd i (fun y => T001_152.inv (H s) y * pdt H s y) x = _
    rw [pd_mul hV hP, pd_inv (contDiff_H_space hH s) (uH s)]
    simp only [leftLog, timeLog, neg_mul, mul_assoc]
  refine hmul.congr_deriv ?_
  rw [hpd_Ls]
  simp only [leftLog, timeLog, neg_mul, mul_assoc]
  abel

/-- Helper: for `C²` pointwise-invertible `U`, the antisymmetrized spatial partial of
`leftLog U` gives `-[L_i, L_j]` (the componentwise form of `T001_152.curl_leftLog`). -/
lemma pd_leftLog_sub {U : Space → R} (hU : ContDiff ℝ 2 U) (uU : ∀ x, IsUnit (U x))
    (i j : Fin 3) (x : Space) :
    pd i (leftLog U j) x - pd j (leftLog U i) x =
      leftLog U j x * leftLog U i x - leftLog U i x * leftLog U j x := by
  have key (a b : Fin 3) : pd a (leftLog U b) x =
      T001_152.inv U x * pd a (pd b U) x - leftLog U a x * leftLog U b x := by
    have hV := (contDiff_inv hU uU).differentiable two_ne_zero x
    have hD := (contDiff_pd hU b).differentiable one_ne_zero x
    change pd a (fun y => T001_152.inv U y * pd b U y) x = _
    rw [pd_mul hV hD, pd_inv hU uU]
    simp only [leftLog, neg_mul, mul_assoc]
    abel
  rw [key i j, key j i, pd_comm hU i j x]
  abel

set_option maxHeartbeats 1000000 in
/-- **Exact pointwise variational derivative of the winding density:**
`∂_s C(H(s, ·))(x) = 3 div_x J(s, x)` for every `C²` pointwise-invertible homotopy `H` in any
complete normed unital `ℂ`-algebra `R` with cyclic continuous trace `τ`. -/
theorem hasDerivAt_cube_homotopy (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x)) (s : ℝ) (x : Space) :
    HasDerivAt (fun t => cube τ (val (leftLog (H t)) x))
      (3 * divergence (homotopyFlux τ H s) x) s := by
  let L : Fin 3 → R := fun i => leftLog (H s) i x
  let Ls : R := timeLog H s x
  let dL : Fin 3 → R := fun i => pd i (timeLog H s) x + L i * Ls - Ls * L i
  have hL (i : Fin 3) : HasDerivAt (fun t => leftLog (H t) i x) (dL i) s :=
    hasDerivAt_leftLog_homotopy hH uH i s x
  have hterm (a b c : Fin 3) :
      HasDerivAt (fun t => τ (leftLog (H t) a x * (leftLog (H t) b x * leftLog (H t) c x)))
        (τ (dL a * (L b * L c)) + τ (L a * (dL b * L c)) + τ (L a * (L b * dL c))) s := by
    have hbc := (hL b).mul (hL c)
    have habc := (hL a).mul hbc
    have hτ' := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s habc
    refine hτ'.congr_deriv ?_
    change τ (dL a * (L b * L c) + L a * (dL b * L c + L b * dL c)) = _
    simp only [mul_add, map_add]
    ring
  have hcube_deriv : HasDerivAt (fun t => cube τ (val (leftLog (H t)) x))
      ((τ (dL 0 * (L 1 * L 2)) + τ (L 0 * (dL 1 * L 2)) + τ (L 0 * (L 1 * dL 2))) -
       (τ (dL 0 * (L 2 * L 1)) + τ (L 0 * (dL 2 * L 1)) + τ (L 0 * (L 2 * dL 1))) +
       ((τ (dL 1 * (L 2 * L 0)) + τ (L 1 * (dL 2 * L 0)) + τ (L 1 * (L 2 * dL 0))) -
        (τ (dL 1 * (L 0 * L 2)) + τ (L 1 * (dL 0 * L 2)) + τ (L 1 * (L 0 * dL 2)))) +
       ((τ (dL 2 * (L 0 * L 1)) + τ (L 2 * (dL 0 * L 1)) + τ (L 2 * (L 0 * dL 1))) -
        (τ (dL 2 * (L 1 * L 0)) + τ (L 2 * (dL 1 * L 0)) + τ (L 2 * (L 1 * dL 0))))) s := by
    have h0 := (hterm 0 1 2).fun_sub (hterm 0 2 1)
    have h1 := (hterm 1 2 0).fun_sub (hterm 1 0 2)
    have h2 := (hterm 2 0 1).fun_sub (hterm 2 1 0)
    refine ((h0.fun_add h1).fun_add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [cube, pair, wedge, val, mul_sub, map_sub]
  refine hcube_deriv.congr_deriv ?_
  -- Expand `divergence (homotopyFlux τ H s) x`
  have hLs_d : DifferentiableAt ℝ (timeLog H s) x :=
    (contDiff_timeLog_space hH uH s).differentiable one_ne_zero x
  have hL_d (i : Fin 3) : DifferentiableAt ℝ (leftLog (H s) i) x :=
    (contDiff_leftLog (contDiff_H_space hH s) (uH s) i).differentiable one_ne_zero x
  have hJ (i a b : Fin 3) :
      pd i (fun y => τ (timeLog H s y * (leftLog (H s) a y * leftLog (H s) b y -
        leftLog (H s) b y * leftLog (H s) a y))) x =
      τ (pd i (timeLog H s) x * (L a * L b - L b * L a)) +
      τ (Ls * (pd i (leftLog (H s) a) x * L b + L a * pd i (leftLog (H s) b) x -
        pd i (leftLog (H s) b) x * L a - L b * pd i (leftLog (H s) a) x)) := by
    have hab : DifferentiableAt ℝ (fun y => leftLog (H s) a y * leftLog (H s) b y) x :=
      (hL_d a).mul (hL_d b)
    have hba : DifferentiableAt ℝ (fun y => leftLog (H s) b y * leftLog (H s) a y) x :=
      (hL_d b).mul (hL_d a)
    have hsub : DifferentiableAt ℝ (fun y => leftLog (H s) a y * leftLog (H s) b y -
        leftLog (H s) b y * leftLog (H s) a y) x := hab.sub hba
    have hprod : DifferentiableAt ℝ (fun y => timeLog H s y * (leftLog (H s) a y * leftLog (H s) b y -
        leftLog (H s) b y * leftLog (H s) a y)) x := hLs_d.mul hsub
    rw [pd_trace τ hprod, pd_mul hLs_d hsub, pd_sub hab hba,
      pd_mul (hL_d a) (hL_d b), pd_mul (hL_d b) (hL_d a), map_add]
    dsimp only [Ls, L]
    congr 2
    noncomm_ring
  have hM : (pd 0 (leftLog (H s) 1) x * L 2 + L 1 * pd 0 (leftLog (H s) 2) x -
      pd 0 (leftLog (H s) 2) x * L 1 - L 2 * pd 0 (leftLog (H s) 1) x) +
    (pd 1 (leftLog (H s) 2) x * L 0 + L 2 * pd 1 (leftLog (H s) 0) x -
      pd 1 (leftLog (H s) 0) x * L 2 - L 0 * pd 1 (leftLog (H s) 2) x) +
    (pd 2 (leftLog (H s) 0) x * L 1 + L 0 * pd 2 (leftLog (H s) 1) x -
      pd 2 (leftLog (H s) 1) x * L 0 - L 1 * pd 2 (leftLog (H s) 0) x) = 0 := by
    have h01 := pd_leftLog_sub (contDiff_H_space hH s) (uH s) 0 1 x
    have h12 := pd_leftLog_sub (contDiff_H_space hH s) (uH s) 1 2 x
    have h20 := pd_leftLog_sub (contDiff_H_space hH s) (uH s) 2 0 x
    have hregroup :
        (pd 0 (leftLog (H s) 1) x * L 2 + L 1 * pd 0 (leftLog (H s) 2) x -
          pd 0 (leftLog (H s) 2) x * L 1 - L 2 * pd 0 (leftLog (H s) 1) x) +
        (pd 1 (leftLog (H s) 2) x * L 0 + L 2 * pd 1 (leftLog (H s) 0) x -
          pd 1 (leftLog (H s) 0) x * L 2 - L 0 * pd 1 (leftLog (H s) 2) x) +
        (pd 2 (leftLog (H s) 0) x * L 1 + L 0 * pd 2 (leftLog (H s) 1) x -
          pd 2 (leftLog (H s) 1) x * L 0 - L 1 * pd 2 (leftLog (H s) 0) x) =
        (pd 0 (leftLog (H s) 1) x - pd 1 (leftLog (H s) 0) x) * L 2 -
          L 2 * (pd 0 (leftLog (H s) 1) x - pd 1 (leftLog (H s) 0) x) +
        (pd 1 (leftLog (H s) 2) x - pd 2 (leftLog (H s) 1) x) * L 0 -
          L 0 * (pd 1 (leftLog (H s) 2) x - pd 2 (leftLog (H s) 1) x) +
        (pd 2 (leftLog (H s) 0) x - pd 0 (leftLog (H s) 2) x) * L 1 -
          L 1 * (pd 2 (leftLog (H s) 0) x - pd 0 (leftLog (H s) 2) x) := by
      noncomm_ring
    rw [hregroup, h01, h12, h20]
    change (L 1 * L 0 - L 0 * L 1) * L 2 - L 2 * (L 1 * L 0 - L 0 * L 1) +
      (L 2 * L 1 - L 1 * L 2) * L 0 - L 0 * (L 2 * L 1 - L 1 * L 2) +
      (L 0 * L 2 - L 2 * L 0) * L 1 - L 1 * (L 0 * L 2 - L 2 * L 0) = 0
    noncomm_ring
  have hdiv_eq : divergence (homotopyFlux τ H s) x =
      τ (pd 0 (timeLog H s) x * (L 1 * L 2 - L 2 * L 1)) +
      τ (pd 1 (timeLog H s) x * (L 2 * L 0 - L 0 * L 2)) +
      τ (pd 2 (timeLog H s) x * (L 0 * L 1 - L 1 * L 0)) := by
    simp only [divergence, Fin.sum_univ_three, homotopyFlux, wedge, val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hJ 0 1 2, hJ 1 2 0, hJ 2 0 1]
    have hsum : τ (Ls * (pd 0 (leftLog (H s) 1) x * L 2 + L 1 * pd 0 (leftLog (H s) 2) x -
          pd 0 (leftLog (H s) 2) x * L 1 - L 2 * pd 0 (leftLog (H s) 1) x)) +
        τ (Ls * (pd 1 (leftLog (H s) 2) x * L 0 + L 2 * pd 1 (leftLog (H s) 0) x -
          pd 1 (leftLog (H s) 0) x * L 2 - L 0 * pd 1 (leftLog (H s) 2) x)) +
        τ (Ls * (pd 2 (leftLog (H s) 0) x * L 1 + L 0 * pd 2 (leftLog (H s) 1) x -
          pd 2 (leftLog (H s) 1) x * L 0 - L 1 * pd 2 (leftLog (H s) 0) x)) = 0 := by
      rw [← map_add, ← map_add, ← mul_add, ← mul_add, hM, mul_zero, map_zero]
    linear_combination hsum
  rw [hdiv_eq]
  -- Now equate the 18 terms on the LHS with 3 * RHS using trace cyclicity!
  have cyc3 (a b c : R) : τ (a * (b * c)) = τ (b * (c * a)) := by
    rw [hτ, mul_assoc]
  have cyc3' (a b c : R) : τ (a * (b * c)) = τ (c * (a * b)) := by
    rw [← mul_assoc, hτ]
  have cyc4 (a b c d : R) : τ ((a * b) * (c * d)) = τ (b * (c * (d * a))) := by
    rw [mul_assoc a b, hτ a, mul_assoc, mul_assoc]
  -- Move every dL to the front in the 18 terms:
  rw [cyc3 (L 0) (dL 1) (L 2), cyc3' (L 0) (L 1) (dL 2),
      cyc3 (L 0) (dL 2) (L 1), cyc3' (L 0) (L 2) (dL 1),
      cyc3 (L 1) (dL 2) (L 0), cyc3' (L 1) (L 2) (dL 0),
      cyc3 (L 1) (dL 0) (L 2), cyc3' (L 1) (L 0) (dL 2),
      cyc3 (L 2) (dL 0) (L 1), cyc3' (L 2) (L 0) (dL 1),
      cyc3 (L 2) (dL 1) (L 0), cyc3' (L 2) (L 1) (dL 0)]
  -- Expand dL and cancel commutator terms
  simp only [dL, add_mul, sub_mul, mul_sub, map_add, map_sub]
  rw [cyc4 (L 0) Ls (L 1) (L 2), cyc4 (L 0) Ls (L 2) (L 1),
      cyc4 (L 1) Ls (L 2) (L 0), cyc4 (L 1) Ls (L 0) (L 2),
      cyc4 (L 2) Ls (L 0) (L 1), cyc4 (L 2) Ls (L 1) (L 0)]
  simp only [mul_assoc]
  ring

/-- **Exact integrated variational derivative of the winding functional:**
for any complete normed unital `ℂ`-algebra `R` with continuous cyclic functional `τ`, jointly `C²`
pointwise-invertible homotopy `H : ℝ → Space → R`, box `[a, b]`, and `s : ℝ`,
`d/ds winding τ (H s) a b = (∫ x in [a, b], div_x J(s, x)) / (8π²)`. -/
theorem hasDerivAt_winding_homotopy (τ : R →L[ℂ] ℂ) (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x)) (a b : Space) (s : ℝ) :
    HasDerivAt (fun t => winding τ (H t) a b)
      ((∫ x in Set.Icc a b, divergence (homotopyFlux τ H s) x) / (8 * (π : ℂ) ^ 2)) s := by
  let F : ℝ → Space → ℂ := fun t x => cube τ (val (leftLog (H t)) x)
  let F' : ℝ → Space → ℂ := fun t x => 3 * divergence (homotopyFlux τ H t) x
  have hF_cont : Continuous (Function.uncurry F) := by
    have h0 := (contDiff_leftLog_H_uncurry hH uH 0).continuous
    have h1 := (contDiff_leftLog_H_uncurry hH uH 1).continuous
    have h2 := (contDiff_leftLog_H_uncurry hH uH 2).continuous
    unfold F Function.uncurry cube pair wedge val
    fun_prop
  have hJ_cd : ContDiff ℝ 1 (Function.uncurry (homotopyFlux τ H)) := by
    have hLs := contDiff_timeLog_uncurry hH uH
    have hL0 := contDiff_leftLog_H_uncurry hH uH 0
    have hL1 := contDiff_leftLog_H_uncurry hH uH 1
    have hL2 := contDiff_leftLog_H_uncurry hH uH 2
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact (τ.restrictScalars ℝ).contDiff.comp (hLs.mul ((hL1.mul hL2).sub (hL2.mul hL1)))
    · exact (τ.restrictScalars ℝ).contDiff.comp (hLs.mul ((hL2.mul hL0).sub (hL0.mul hL2)))
    · exact (τ.restrictScalars ℝ).contDiff.comp (hLs.mul ((hL0.mul hL1).sub (hL1.mul hL0)))
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hpd (i : Fin 3) : Continuous (fun p : ℝ × Space =>
        pd i (fun y => homotopyFlux τ H p.1 y i) p.2) := by
      have heq : (fun p : ℝ × Space => pd i (fun y => homotopyFlux τ H p.1 y i) p.2) =
          fun p : ℝ × Space => fderiv ℝ (fun q : ℝ × Space => homotopyFlux τ H q.1 q.2 i) p
            (0, Pi.single i 1) := by
        funext ⟨t, x⟩
        have hcomp_cd : ContDiff ℝ 1 (fun q : ℝ × Space => homotopyFlux τ H q.1 q.2 i) :=
          contDiff_pi.mp hJ_cd i
        have hcomp_s : ContDiff ℝ 1 (fun y => homotopyFlux τ H t y i) :=
          hcomp_cd.comp (contDiff_const.prodMk contDiff_id)
        have hd : HasFDerivAt (fun q : ℝ × Space => homotopyFlux τ H q.1 q.2 i)
            (fderiv ℝ (fun q : ℝ × Space => homotopyFlux τ H q.1 q.2 i) (t, x))
            (t, Function.update x i (x i)) := by
          rw [Function.update_eq_self]
          exact (hcomp_cd.differentiable one_ne_zero (t, x)).hasFDerivAt
        have hline : HasDerivAt (fun r : ℝ => (t, Function.update x i r))
            (0, Pi.single i (1 : ℝ)) (x i) :=
          (hasDerivAt_const (x i) t).prodMk (hasDerivAt_update x i (x i))
        exact pd_eq_of_line (hcomp_s.differentiable one_ne_zero x)
          (by simpa [Function.comp_def] using hd.comp_hasDerivAt (x i) hline)
      rw [heq]
      exact (((contDiff_pi.mp hJ_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hdiv_cont : Continuous (fun p : ℝ × Space => divergence (homotopyFlux τ H p.1) p.2) := by
      unfold divergence
      exact continuous_finsetSum _ fun i _ => hpd i
    exact continuous_const.mul hdiv_cont
  -- Uniform bound on compact `[s - 1, s + 1] × [a, b]`
  have hcomp : IsCompact (Set.Icc (s - 1) (s + 1) ×ˢ Set.Icc a b) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let μ := volume.restrict (Set.Icc a b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, isCompact_Icc.measure_lt_top]⟩
  have hmeas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.of_forall fun t =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hint_s : Integrable (F s) μ :=
    (hF_cont.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  have hmeas' : AEStronglyMeasurable (F' s) μ :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball s 1, ‖F' t x‖ ≤ max M 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx t ht => ?_
    have htIcc : t ∈ Set.Icc (s - 1) (s + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      exact ⟨by linarith, by linarith⟩
    exact (hM (t, x) ⟨htIcc, hx⟩).trans (le_max_left M 0)
  have hbound_int : Integrable (fun _ : Space => max M 0) μ :=
    integrable_const _
  have hdiff : ∀ᵐ x ∂μ, ∀ t ∈ Metric.ball s 1, HasDerivAt (fun r => F r x) (F' t x) t :=
    Filter.Eventually.of_forall fun x t _ => hasDerivAt_cube_homotopy τ hτ hH uH t x
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s one_pos)
    hmeas hint_s hmeas' hbound hbound_int hdiff).2
  have hdiv_const := hderiv_int.div_const (24 * (π : ℂ) ^ 2)
  refine hdiv_const.congr_deriv ?_
  change (∫ x in Set.Icc a b, 3 * divergence (homotopyFlux τ H s) x) / (24 * (π : ℂ) ^ 2) = _
  rw [integral_const_mul]
  ring

/-- **Homotopy invariance under spatial periodicity:** for a continuous cyclic functional `τ` on a
complete normed unital `ℂ`-algebra `R`, if `H : ℝ → Space → R` is jointly `C²` and pointwise
invertible on `ℝ × Space`, and `H s` is period-one for every `s ∈ [0, 1]`, then
`winding τ (H 1) 0 1 = winding τ (H 0) 0 1`. -/
theorem winding_homotopy_invariant_periodic (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x))
    (pH : ∀ s ∈ Set.Icc (0 : ℝ) 1, Periodic3 (H s)) :
    winding τ (H 1) 0 1 = winding τ (H 0) 0 1 := by
  let g : ℝ → ℂ := fun t => winding τ (H t) 0 1
  have hg_diff : ∀ s : ℝ, DifferentiableAt ℝ g s := fun s =>
    (hasDerivAt_winding_homotopy τ hτ hH uH 0 1 s).differentiableAt
  have hg_zero : ∀ s ∈ Set.Ioo (0 : ℝ) 1, deriv g s = 0 := by
    intro s hs
    have hderiv := (hasDerivAt_winding_homotopy τ hτ hH uH 0 1 s).deriv
    rw [hderiv]
    have hJcd : ContDiff ℝ 1 (homotopyFlux τ H s) := by
      have hLs := contDiff_timeLog_space hH uH s
      have hL0 := contDiff_leftLog (contDiff_H_space hH s) (uH s) 0
      have hL1 := contDiff_leftLog (contDiff_H_space hH s) (uH s) 1
      have hL2 := contDiff_leftLog (contDiff_H_space hH s) (uH s) 2
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (τ.restrictScalars ℝ).contDiff.comp (hLs.mul ((hL1.mul hL2).sub (hL2.mul hL1)))
      · exact (τ.restrictScalars ℝ).contDiff.comp (hLs.mul ((hL2.mul hL0).sub (hL0.mul hL2)))
      · exact (τ.restrictScalars ℝ).contDiff.comp (hLs.mul ((hL0.mul hL1).sub (hL1.mul hL0)))
    have hpdt_per : Periodic3 (pdt H s) := by
      intro i x
      have hev : (fun t => H t (x + Pi.single i 1)) =ᶠ[𝓝 s] fun t => H t x := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        exact pH t ⟨ht.1.le, ht.2.le⟩ i x
      exact hev.deriv_eq
    have hLs_per : Periodic3 (timeLog H s) := fun i x => by
      simp [timeLog, T001_152.inv, pH s ⟨hs.1.le, hs.2.le⟩ i x, hpdt_per i x]
    have hL_per (j : Fin 3) : Periodic3 (leftLog (H s) j) :=
      (periodic_logs (pH s ⟨hs.1.le, hs.2.le⟩) j).1
    have hflux_eq : ∫ x in Set.Icc (0 : Space) 1, divergence (homotopyFlux τ H s) x = 0 := by
      refine integral_divergence_zero hJcd 0 1 zero_le_one fun i y => ?_
      simp only [Pi.one_apply, Pi.zero_apply]
      rw [insertNth_one]
      simp only [homotopyFlux, wedge, val, hLs_per i, hL_per _ i]
    rw [hflux_eq, zero_div]
  have hconst_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, g s = g (1 / 2) := by
    intro s hs
    have hf0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, fderivWithin ℝ g (Set.Ioo 0 1) t = 0 := by
      intro t ht
      rw [fderivWithin_of_isOpen isOpen_Ioo ht]
      ext
      change (fderiv ℝ g t) 1 = 0
      rw [← (hg_diff t).hasFDerivAt.hasDerivAt.deriv]
      exact hg_zero t ht
    exact (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t _ => (hg_diff t).differentiableWithinAt) hf0 hs (by norm_num)
  have hg0 : g 0 = g (1 / 2) := by
    have ht1 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      (hg_diff 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g (1 / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact (hconst_Ioo s hs).symm
    exact tendsto_nhds_unique ht1 ht2
  have hg1 : g 1 = g (1 / 2) := by
    have ht1 : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
      (hg_diff 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g (1 / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact (hconst_Ioo s hs).symm
    exact tendsto_nhds_unique ht1 ht2
  exact hg1.trans hg0.symm

/-- **Homotopy invariance rel boundary hyperplanes:** for a continuous cyclic functional `τ` on a
complete normed unital `ℂ`-algebra `R`, if `H : ℝ → Space → R` is jointly `C²` and pointwise
invertible on `ℝ × Space`, and constant in `s ∈ [0, 1]` on all six boundary hyperplanes
`{x | x i = 0}` and `{x | x i = 1}` (for all transverse coordinates `y : Fin 2 → ℝ`), then
`winding τ (H 1) 0 1 = winding τ (H 0) 0 1`. -/
theorem winding_homotopy_invariant_rel_boundary (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b : R, τ (a * b) = τ (b * a))
    {H : ℝ → Space → R} (hH : ContDiff ℝ 2 (Function.uncurry H))
    (uH : ∀ s x, IsUnit (H s x))
    (hbd : ∀ (i : Fin 3) (y : Fin 2 → ℝ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      H s (i.insertNth 0 y) = H 0 (i.insertNth 0 y) ∧
      H s (i.insertNth 1 y) = H 0 (i.insertNth 1 y)) :
    winding τ (H 1) 0 1 = winding τ (H 0) 0 1 := by
  let g : ℝ → ℂ := fun t => winding τ (H t) 0 1
  have hg_diff : ∀ s : ℝ, DifferentiableAt ℝ g s := fun s =>
    (hasDerivAt_winding_homotopy τ hτ hH uH 0 1 s).differentiableAt
  have hg_zero : ∀ s ∈ Set.Ioo (0 : ℝ) 1, deriv g s = 0 := by
    intro s hs
    rw [(hasDerivAt_winding_homotopy τ hτ hH uH 0 1 s).deriv]
    have hJcd : ContDiff ℝ 1 (homotopyFlux τ H s) := by
      have hLs := contDiff_timeLog_space hH uH s
      have hL0 := contDiff_leftLog (contDiff_H_space hH s) (uH s) 0
      have hL1 := contDiff_leftLog (contDiff_H_space hH s) (uH s) 1
      have hL2 := contDiff_leftLog (contDiff_H_space hH s) (uH s) 2
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (τ.restrictScalars ℝ).contDiff.comp (hLs.mul ((hL1.mul hL2).sub (hL2.mul hL1)))
      · exact (τ.restrictScalars ℝ).contDiff.comp (hLs.mul ((hL2.mul hL0).sub (hL0.mul hL2)))
      · exact (τ.restrictScalars ℝ).contDiff.comp (hLs.mul ((hL0.mul hL1).sub (hL1.mul hL0)))
    have hflux_eq : ∫ x in Set.Icc (0 : Space) 1, divergence (homotopyFlux τ H s) x = 0 := by
      refine integral_divergence_zero hJcd 0 1 zero_le_one fun i y => ?_
      have hp0 : pdt H s (i.insertNth 0 y) = 0 := by
        have hev : (fun t => H t (i.insertNth 0 y)) =ᶠ[𝓝 s] fun _ => H 0 (i.insertNth 0 y) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
          exact (hbd i y t ⟨ht.1.le, ht.2.le⟩).1
        unfold pdt
        rw [hev.deriv_eq, deriv_const]
      have hp1 : pdt H s (i.insertNth 1 y) = 0 := by
        have hev : (fun t => H t (i.insertNth 1 y)) =ᶠ[𝓝 s] fun _ => H 0 (i.insertNth 1 y) := by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
          exact (hbd i y t ⟨ht.1.le, ht.2.le⟩).2
        unfold pdt
        rw [hev.deriv_eq, deriv_const]
      simp only [Pi.one_apply, Pi.zero_apply, homotopyFlux, timeLog, hp0, hp1, mul_zero,
        zero_mul, map_zero]
    rw [hflux_eq, zero_div]
  have hconst_Ioo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, g s = g (1 / 2) := by
    intro s hs
    have hf0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, fderivWithin ℝ g (Set.Ioo 0 1) t = 0 := by
      intro t ht
      rw [fderivWithin_of_isOpen isOpen_Ioo ht]
      ext
      change (fderiv ℝ g t) 1 = 0
      rw [← (hg_diff t).hasFDerivAt.hasDerivAt.deriv]
      exact hg_zero t ht
    exact (convex_Ioo (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t _ => (hg_diff t).differentiableWithinAt) hf0 hs (by norm_num)
  have hg0 : g 0 = g (1 / 2) := by
    have ht1 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      (hg_diff 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g (1 / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact (hconst_Ioo s hs).symm
    exact tendsto_nhds_unique ht1 ht2
  have hg1 : g 1 = g (1 / 2) := by
    have ht1 : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
      (hg_diff 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g (1 / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact (hconst_Ioo s hs).symm
    exact tendsto_nhds_unique ht1 ht2
  exact hg1.trans hg0.symm

/-- Left multiplication by a constant unit preserves `winding` for `C²` pointwise-invertible
maps `U`. -/
theorem winding_left_mul_const (τ : R →L[ℂ] ℂ) {C : R} (hC : IsUnit C)
    {U : Space → R} (hU : ContDiff ℝ 2 U) (uU : ∀ x, IsUnit (U x)) (a b : Space) :
    winding τ (fun x => C * U x) a b = winding τ U a b := by
  have hL (i : Fin 3) (x : Space) : leftLog (fun y => C * U y) i x = leftLog U i x := by
    have hinv : T001_152.inv (fun y => C * U y) x = T001_152.inv U x * Ring.inverse C := by
      have hm : (T001_152.inv U x * Ring.inverse C) * (C * U x) = 1 := by
        rw [mul_assoc, ← mul_assoc (Ring.inverse C), Ring.inverse_mul_cancel _ hC, one_mul,
          inv_mul uU x]
      have h := congrArg (· * T001_152.inv (fun y => C * U y) x) hm
      rw [mul_assoc, mul_inv (fun y => hC.mul (uU y)) x, mul_one, one_mul] at h
      exact h.symm
    have hpd : pd i (fun y => C * U y) x = C * pd i U x := by
      rw [pd_mul (differentiableAt_const C) (hU.differentiable two_ne_zero x), pd_const,
        zero_mul, zero_add]
    rw [leftLog, hinv, hpd, mul_assoc, ← mul_assoc (Ring.inverse C),
      Ring.inverse_mul_cancel _ hC, one_mul, leftLog]
  simp only [winding, val, hL]

/-- If the Maurer–Cartan currents commute pairwise everywhere (e.g. Abelian-valued maps), then
`winding τ U a b = 0`. -/
theorem winding_eq_zero_of_commute (τ : R →L[ℂ] ℂ) {U : Space → R}
    (hcomm : ∀ (x : Space) (i j : Fin 3),
      leftLog U i x * leftLog U j x = leftLog U j x * leftLog U i x) (a b : Space) :
    winding τ U a b = 0 := by
  have hc : ∀ x, cube τ (val (leftLog U) x) = 0 := fun x => by
    simp only [cube, pair, wedge, val, hcomm x 1 2, hcomm x 2 0, hcomm x 0 1, sub_self,
      mul_zero, map_zero, add_zero]
  simp [winding, hc]

end HomotopyInvariance

/-! ### Matrix specializations & `SU(2)` integrality / point-omission theorems -/

section WindingIntegrality

/-- `N × N` matrix periodic homotopy invariance (hypotheses: `H` `C²`, `det H ≠ 0`, `Periodic3`). -/
theorem matrix_winding_homotopy_invariant_periodic (N : ℕ)
    {H : ℝ → Space → Matrix (Fin N) (Fin N) ℂ}
    (hH : ContDiff ℝ 2 (Function.uncurry H))
    (hdet : ∀ s x, (H s x).det ≠ 0)
    (pH : ∀ s ∈ Set.Icc (0 : ℝ) 1, Periodic3 (H s)) :
    winding (traceCLM N) (H 1) 0 1 = winding (traceCLM N) (H 0) 0 1 :=
  winding_homotopy_invariant_periodic (traceCLM N) (traceCLM_comm N) hH
    (fun s x => (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet s x))) pH

/-- Integrality (`winding = k`) for `N × N` matrix maps (`N ≥ 2`) connected to `VkN N k` by a
jointly `C²`, pointwise invertible (`det H ≠ 0`), period-one (on `s ∈ [0, 1]`) homotopy. -/
theorem winding_eq_int_of_homotopic_VkN {N : ℕ} (hN : 2 ≤ N) (k : ℤ)
    {U : Space → Matrix (Fin N) (Fin N) ℂ}
    {H : ℝ → Space → Matrix (Fin N) (Fin N) ℂ}
    (hH : ContDiff ℝ 2 (Function.uncurry H))
    (hdet : ∀ s x, (H s x).det ≠ 0)
    (pH : ∀ s ∈ Set.Icc (0 : ℝ) 1, Periodic3 (H s))
    (h0 : H 0 = VkN N k) (h1 : H 1 = U) :
    winding (traceCLM N) U 0 1 = k := by
  rw [← h1, matrix_winding_homotopy_invariant_periodic N hH hdet pH, h0, winding_VkN hN k]

/-- Integrality (`winding = k`) for `2 × 2` matrix maps connected to `Vk k` by a jointly `C²`,
pointwise invertible (`det H ≠ 0`), period-one (on `s ∈ [0, 1]`) homotopy. -/
theorem winding_eq_int_of_homotopic_Vk (k : ℤ) {U : Space → Mat}
    {H : ℝ → Space → Mat}
    (hH : ContDiff ℝ 2 (Function.uncurry H))
    (hdet : ∀ s x, (H s x).det ≠ 0)
    (pH : ∀ s ∈ Set.Icc (0 : ℝ) 1, Periodic3 (H s))
    (h0 : H 0 = Vk k) (h1 : H 1 = U) :
    winding (traceCLM 2) U 0 1 = k := by
  rw [← h1, matrix_winding_homotopy_invariant_periodic 2 hH hdet pH, h0, winding_Vk k]

/-- Standard entry structure of `M ∈ SU(2)`: `M 1 1 = star (M 0 0)`, `M 1 0 = -star (M 0 1)`,
and `‖M 0 0‖² + ‖M 0 1‖² = 1`. -/
lemma su2_entries {M : Mat} (hM : M ∈ specialUnitaryGroup (Fin 2) ℂ) :
    M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1) ∧
    (M 0 0).re ^ 2 + (M 0 0).im ^ 2 + (M 0 1).re ^ 2 + (M 0 1).im ^ 2 = 1 := by
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff] at hM
  have hunit := hM.1
  have hdet0 : M.det = 1 := hM.2
  have hdet := hdet0
  have h00 := congrFun (congrFun hunit 0) 0
  have h01 := congrFun (congrFun hunit 0) 1
  have h11 := congrFun (congrFun hunit 1) 1
  simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
    Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h00 h01 h11
  rw [Matrix.det_fin_two] at hdet
  -- From `M * Mᴴ = 1` and `det M = 1`, `Mᴴ = adjugate M`
  have hadj : Mᴴ = !![M 1 1, -M 0 1; -M 1 0, M 0 0] := by
    have hmul : !![M 1 1, -M 0 1; -M 1 0, M 0 0] * M = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination hdet
      · ring
      · ring
      · linear_combination hdet
    have h := congrArg (· * Mᴴ) hmul
    have hMM : M * Mᴴ = 1 := by
      rw [← star_eq_conjTranspose]
      exact hunit
    rw [mul_assoc, hMM, mul_one, one_mul] at h
    exact h.symm
  have e11 : star (M 0 0) = M 1 1 := by
    have := congrFun (congrFun hadj 0) 0
    simpa [Matrix.conjTranspose_apply] using this
  have e10 : star (M 0 1) = -M 1 0 := by
    have := congrFun (congrFun hadj 1) 0
    simpa [Matrix.conjTranspose_apply] using this
  have hre := congrArg Complex.re h00
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.one_re, mul_neg, sub_neg_eq_add] at hre
  refine ⟨e11.symm, by linear_combination e10, by linarith⟩

/-- For any `M ∈ SU(2)` with `M ≠ -1` and any `t ∈ [0, 1]`, the straight-line interpolation
`(1 - t) • 1 + t • M` is invertible (`det ≠ 0`). -/
lemma det_linear_interp_su2_ne_zero {M : Mat} (hM : M ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hne : M ≠ -1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (((1 - t : ℝ) : ℂ) • (1 : Mat) + (t : ℂ) • M).det ≠ 0 := by
  obtain ⟨h11, h10, hnorm⟩ := su2_entries hM
  set a := M 0 0 with ha_def
  set b := M 0 1 with hb_def
  have hdet_eq : (((1 - t : ℝ) : ℂ) • (1 : Mat) + (t : ℂ) • M).det =
      (((1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + a.re) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one, mul_zero,
      zero_add, h11, h10, ← ha_def, ← hb_def]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.mul_im,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.neg_re, Complex.neg_im, zero_mul, sub_zero, add_zero, zero_add]
      nlinarith [hnorm]
    · simp only [Complex.mul_re, Complex.add_re, Complex.sub_im, Complex.mul_im,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.neg_re, Complex.neg_im, zero_mul, sub_zero, add_zero, zero_add]
      ring
  rw [hdet_eq]
  have ha_gt : -1 < a.re := by
    have hle : -1 ≤ a.re := by nlinarith [sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]
    rcases hle.eq_or_lt with heq | hlt
    · exfalso
      have him : a.im = 0 := by nlinarith [sq_nonneg b.re, sq_nonneg b.im]
      have hbre : b.re = 0 := by nlinarith [sq_nonneg b.im]
      have hbim : b.im = 0 := by nlinarith
      have ha_eq : a = -1 := Complex.ext heq.symm him
      have hb_eq : b = 0 := Complex.ext hbre hbim
      apply hne
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h11, h10, ← ha_def, ← hb_def, ha_eq, hb_eq]
    · exact hlt
  have hpos : 0 < (1 - 2 * t) ^ 2 + 2 * t * (1 - t) * (1 + a.re) := by
    by_cases ht : t = 1 / 2
    · subst ht; linarith
    · have hsq : 0 < (1 - 2 * t) ^ 2 := sq_pos_of_ne_zero (by intro h0; apply ht; linarith)
      have h2 : 0 ≤ 2 * t * (1 - t) * (1 + a.re) := by
        have : 0 ≤ 1 - t := by linarith
        have : 0 < 1 + a.re := by linarith
        positivity
      linarith
  exact_mod_cast hpos.ne'

/-- **Point-omitting vanishing theorem (`SU(2)`):** any `C²`, period-one, `SU(2)`-valued map `U`
that omits at least one point `p ∈ SU(2)` has winding number `0`. -/
theorem winding_eq_zero_of_omits_point {U : Space → Mat}
    (hU : ContDiff ℝ 2 U) (pU : Periodic3 U)
    (hUsu : ∀ x, U x ∈ specialUnitaryGroup (Fin 2) ℂ)
    {p : Mat} (hp : p ∈ specialUnitaryGroup (Fin 2) ℂ) (homit : ∀ x, U x ≠ p) :
    winding (traceCLM 2) U 0 1 = 0 := by
  let C : Mat := -(pᴴ)
  have hneg1_su : (-1 : Mat) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    refine ⟨by rw [star_neg, star_one, neg_mul_neg, one_mul], ?_⟩
    rw [Matrix.det_fin_two]
    simp
  have hpstar_su : pᴴ ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff] at hp ⊢
    refine ⟨?_, by rw [Matrix.det_conjTranspose, hp.2, star_one]⟩
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose, ← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff'.mp (mem_unitaryGroup_iff.mpr hp.1)
  have hC_su : C ∈ specialUnitaryGroup (Fin 2) ℂ := by
    have : C = (-1 : Mat) * pᴴ := by simp [C]
    rw [this]
    exact mul_mem hneg1_su hpstar_su
  have hM_su (x : Space) : C * U x ∈ specialUnitaryGroup (Fin 2) ℂ :=
    mul_mem hC_su (hUsu x)
  have hM_ne (x : Space) : C * U x ≠ -1 := by
    intro h
    apply homit x
    have h1 : pᴴ * U x = 1 := by
      have : -(pᴴ * U x) = -1 := by simpa [C, neg_mul] using h
      exact neg_injective this
    have hp_mul : p * pᴴ = 1 := by
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff.mp (mem_specialUnitaryGroup_iff.mp hp).1
    have h2 := congrArg (p * ·) h1
    rw [← mul_assoc, hp_mul, one_mul, mul_one] at h2
    exact h2
  -- Globally smooth, globally invertible homotopy via `Real.smoothTransition s ∈ [0, 1]`
  let H : ℝ → Space → Mat := fun s x =>
    ((1 - Real.smoothTransition s : ℝ) : ℂ) • (1 : Mat) +
      ((Real.smoothTransition s : ℝ) : ℂ) • (C * U x)
  have hH_cd : ContDiff ℝ 2 (Function.uncurry H) := by
    have hσ : ContDiff ℝ 2 (fun q : ℝ × Space => Real.smoothTransition q.1) :=
      (Real.smoothTransition.contDiff (n := 2)).comp contDiff_fst
    have h1 : ContDiff ℝ 2 (fun q : ℝ × Space => ((1 - Real.smoothTransition q.1 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top)).comp
        (contDiff_const.sub hσ)
    have h2 : ContDiff ℝ 2 (fun q : ℝ × Space => ((Real.smoothTransition q.1 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top)).comp hσ
    have hCU : ContDiff ℝ 2 (fun q : ℝ × Space => C * U q.2) :=
      contDiff_const.mul (hU.comp contDiff_snd)
    exact (h1.smul contDiff_const).add (h2.smul hCU)
  have hdet : ∀ s x, (H s x).det ≠ 0 := fun s x =>
    det_linear_interp_su2_ne_zero (hM_su x) (hM_ne x)
      (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  have hpH : ∀ s ∈ Set.Icc (0 : ℝ) 1, Periodic3 (H s) := fun s _ i x => by
    simp [H, pU i x]
  have hH0 : H 0 = fun _ => (1 : Mat) := by
    funext x; simp [H, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hH1 : H 1 = fun x => C * U x := by
    funext x; simp [H, Real.smoothTransition.one_of_one_le le_rfl]
  have hW_const : winding (traceCLM 2) (fun _ : Space => (1 : Mat)) 0 1 = 0 := by
    have hc : ∀ x, cube (traceCLM 2) (val (leftLog (fun _ : Space => (1 : Mat))) x) = 0 := fun x => by
      simp [cube, pair, wedge, val, leftLog, pd_const]
    simp [winding, hc]
  have hinv := matrix_winding_homotopy_invariant_periodic 2 hH_cd hdet hpH
  rw [hH1, hH0, hW_const,
    winding_left_mul_const (traceCLM 2) (isUnit_of_su hC_su) hU
      (fun x => isUnit_of_su (hUsu x))] at hinv
  exact hinv

/-- **Surjectivity criterion:** every `C²`, period-one `SU(2)` map with nonzero winding number
is surjective onto `SU(2)`. -/
theorem surjective_of_winding_ne_zero {U : Space → Mat}
    (hU : ContDiff ℝ 2 U) (pU : Periodic3 U)
    (hUsu : ∀ x, U x ∈ specialUnitaryGroup (Fin 2) ℂ)
    (hne : winding (traceCLM 2) U 0 1 ≠ 0) :
    ∀ p ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ x : Space, U x = p := by
  intro p hp
  by_contra hnot
  push Not at hnot
  exact hne (winding_eq_zero_of_omits_point hU pU hUsu hp hnot)

end WindingIntegrality

end

/-! ## Headline provenance -/

def winding_Vk_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_159.winding_Vk"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 260
    lineEnd := 260
  }
  assumptions := ["Ai:2024vfa#ASSUMP-04", "Ai:2024vfa#ASSUMP-05"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def csFunctional_shift_VkN_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_159.csFunctional_shift_VkN"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 260
    lineEnd := 260
  }
  assumptions := ["Ai:2024vfa#ASSUMP-04", "Ai:2024vfa#ASSUMP-05"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def boundary_flux_cs_nonperiodic_A_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_159.boundary_flux_cs_nonperiodic_A"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 256
    lineEnd := 259
    latexLabel := some "CS:diff"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def winding_homotopy_invariant_periodic_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_159.winding_homotopy_invariant_periodic"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 260
    lineEnd := 260
  }
  assumptions := ["Ai:2024vfa#ASSUMP-04", "Ai:2024vfa#ASSUMP-05"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def winding_eq_zero_of_omits_point_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_159.winding_eq_zero_of_omits_point"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 260
    lineEnd := 260
  }
  assumptions := ["Ai:2024vfa#ASSUMP-04", "Ai:2024vfa#ASSUMP-05"]
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_159
