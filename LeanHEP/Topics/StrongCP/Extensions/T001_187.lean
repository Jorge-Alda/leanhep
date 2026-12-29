/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_173
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compatibility of boundary-changing gauge constraints with the Hamiltonian for SU(2) fields on a box (`T001-187`)

Tests `Ai:2024vfa` (`arXiv:2403.00747v1`), `torus.tex` L484–492 (`#EQ-12`), L571–574 (`#EQ-14`),
and L589–702 (`#EQ-16`, `#LIMIT-05`, `#CLAIM-03`) on smooth Hermitian `SU(2)` potentials on the
closed unit cube `[0, 1]³` with boundary-vanishing, periodic, and unrestricted (boundary-changing)
generators.

1. **Exact gauge variation of `W` on `[0, 1]³`:** For any complete normed `ℂ`-algebra `R` with
   continuous cyclic trace `τ` (`τ (a * b) = τ (b * a)`), `C²` potential `A`, and `C²` generator
   `h`, the non-Abelian commutator terms in the integrand of `T001_173.gaugeBoundaryVariation`
   cancel pointwise (already for differentiable `A, h`) up to a divergence-free scalar curl,
   reducing the `t = 0` directional derivative of `csFunctional` along `D_{-i} h` to
   `outwardFlux (fun i x => flux τ A (fun j => pd j h) x i) / (8 π²) =
   (∫_{[0,1]³} pair τ (val (fun j => pd j h)) (curl A)) / (8 π²)`.
2. **Smooth `SU(2)` path from `1` to unit winding (Item 1):** Proves no jointly `C²`
   pointwise-invertible (on `ℝ × ℝ³`) path `H` from `1` to winding `1` can stay globally
   1-periodic (`Periodic3`) or stay fixed in `s` (`H s x = H 0 x`) on the six boundary
   hyperplanes `{x ∈ ℝ³ | x i = 0 ∨ x i = 1}` for all `s ∈ [0, 1]`.
   The path `unitPath t v = Uk 1 (zScale t v)` runs from `1` to `Uk 1` with winding
   `t - sin(2πt)/(2π)`. On the periodic Hermitian input `nhatPot λ μ` (non-Abelian for
   `λ ≠ 0`), the transformed value is
   `4 μ λ² / π + (t - sin(2πt)/(2π)) - (2 λ / π) sin²(πt)`, a shift of `+1` at `t = 1`.
   For any `C²` pointwise-invertible `U` in a complete normed `ℂ`-algebra `R`, the functional
   `compensatedCS` satisfies `W_comp[A^U; U] = W[A]` (hence stays identically constant along
   `unitPath t`), while for any `C¹` matrix potential `A` no single-valued functional depending
   only on boundary values of `A` cancels the `+1` jump witnessed by `T001_159.Vk 1`.
3. **Conjugated constraint `G_s` vs. electric-energy operator and state-space classification
   (Items 2 & 4):** On 2D configuration planes `PlaneSpec` with `W(u, v) = c₀ u² + γ u v`,
   distinguishes:
   - `γ = 0` (boundary-vanishing or periodic generators on periodic fields): `bulkElectric =
     rephasedElectric` (when `κ = 0`), preserved for **all** `s, α ∈ ℝ`, retaining all `C²`
     profiles `f(u)`;
   - `γ ≠ 0` (unrestricted boundary-changing generators):
     - when `g^{uu} ≠ 0`, exact unitary conjugate `rephasedElectric α = exp(i α W) T₀ exp(-i α W)`
       preserves `ker G_s` on `C²` profiles `f(u)` **iff `s = α`** (at `α = 0`: iff `s = 0`),
       and collapses the compatible `C²` state space to `{0}` for every `s ≠ α`;
     - when `g^{uu} ≠ 0`, bulk-only shifted `bulkElectric α` (dropping `δW_bdry`) preserves
       `ker G_s` on `C²` profiles `f(u)` **iff `s = 0`** for every `α ∈ ℝ` (failing even at
       `s = α ≠ 0`!), and collapses to `{0}` for every `s ≠ 0`;
     - polynomials in `v` with continuous `u`-coefficients (in particular polynomials in `(u, v)`)
       in `ker G_s` are `v`-independent (`f(u)`) for `s = 0` (`ker_conjConstraint_iff`) and
       collapse to `{0}` for `s ≠ 0` (`poly_ker_conjConstraint_collapse`);
     - on a 1D pure-gauge line with constant `Φ_Ω = γ₀ ≠ 0`, `ker G_s` is 1D `{C exp(i s γ₀ v)}`
       for differentiable states (preserved by the zero-potential constant-shift kinetic operator
       `lineHamiltonian 1 (fun _ => β) (fun _ => 0)` for all `s, β`), specializing to constants
       `{C}` at `s = 0` and collapsing among polynomials to `{0}` for `s ≠ 0`.
4. **Concrete Hermitian torus-compatible `SU(2)` examples (Item 3) & flat-toron collapse:**
   Explicit Hermitian traceless `SU(2)` examples `exA` (periodic everywhere, non-Abelian for
   `a₁ ≠ 0, a₂ ≠ 0`), `exB` and `exC` (periodic at `v = 0`), `exDPer` (periodic for all `u, v`),
   `exDVan` (periodic at `v = 0`), and 3D flat periodic torons `flatToron a`.

Signed-By: `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_187

open T001_152 T001_159 T001_168 T001_169 T001_173
open MeasureTheory Set Matrix Filter Topology
open Complex (I)
open scoped Real ContDiff Matrix.Norms.Operator

noncomputable section

/-! ## Section 1: Exact linear-flux reduction of `gaugeBoundaryVariation` on `[0, 1]³` -/

section GaugeVariationIdentity

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- Scalar curl vector field of a `ℂ`-valued 3-component field `G`. -/
def scalarCurlVec (G : Fin 3 → Space → ℂ) : Fin 3 → Space → ℂ
  | 0, x => pd 1 (G 2) x - pd 2 (G 1) x
  | 1, x => pd 2 (G 0) x - pd 0 (G 2) x
  | 2, x => pd 0 (G 1) x - pd 1 (G 0) x

theorem contDiff_scalarCurlVec {G : Fin 3 → Space → ℂ} (hG : ∀ i, ContDiff ℝ 2 (G i)) :
    ContDiff ℝ 1 (fun x => fun i => scalarCurlVec G i x) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · exact (contDiff_pd (hG 2) 1).sub (contDiff_pd (hG 1) 2)
  · exact (contDiff_pd (hG 0) 2).sub (contDiff_pd (hG 2) 0)
  · exact (contDiff_pd (hG 1) 0).sub (contDiff_pd (hG 0) 1)

theorem divergence_scalarCurlVec {G : Fin 3 → Space → ℂ} (hG : ∀ i, ContDiff ℝ 2 (G i))
    (x : Space) :
    divergence (fun y i => scalarCurlVec G i y) x = 0 := by
  have hd (j k : Fin 3) : DifferentiableAt ℝ (pd j (G k)) x :=
    (contDiff_pd (hG k) j).differentiable one_ne_zero x
  unfold divergence
  rw [Fin.sum_univ_three]
  change pd 0 (fun y => pd 1 (G 2) y - pd 2 (G 1) y) x +
      pd 1 (fun y => pd 2 (G 0) y - pd 0 (G 2) y) x +
      pd 2 (fun y => pd 0 (G 1) y - pd 1 (G 0) y) x = 0
  rw [pd_sub (hd 1 2) (hd 2 1), pd_sub (hd 2 0) (hd 0 2), pd_sub (hd 0 1) (hd 1 0)]
  rw [pd_comm (hG 2) 0 1 x, pd_comm (hG 1) 0 2 x, pd_comm (hG 0) 1 2 x]
  ring

theorem outwardFlux_scalarCurlVec_zero {G : Fin 3 → Space → ℂ} (hG : ∀ i, ContDiff ℝ 2 (G i)) :
    outwardFlux (scalarCurlVec G) = 0 := by
  have hdiv := integral_divergence_cube (contDiff_scalarCurlVec hG)
  change (∫ x in Set.Icc (0 : Space) 1, divergence (fun y i => scalarCurlVec G i y) x) =
    outwardFlux (scalarCurlVec G) at hdiv
  rw [← hdiv]
  simp [divergence_scalarCurlVec hG]

omit [CompleteSpace R] in
/-- For continuous cyclic `τ` (`τ (a * b) = τ (b * a)`) and differentiable `A, h`, pointwise
trace cancellation between `2 τ(B_i h) - (flux τ A (D_{-i} h))_i` and
`(flux τ A (pd · h))_i + 2 (scalarCurlVec (τ(A h)))_i`. -/
theorem gaugeBoundary_pointwise_identity (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {A : Fin 3 → Space → R} {h : Space → R}
    (hA : ∀ i, Differentiable ℝ (A i)) (hh : Differentiable ℝ h) (i : Fin 3) (x : Space) :
    2 * τ (magneticField (-I) A i x * h x) -
        flux τ A (fun j => covD (-I) A j h) x i =
      flux τ A (fun j => pd j h) x i +
        2 * scalarCurlVec (fun j y => τ (A j y * h y)) i x := by
  have hprod (a b : Fin 3) :
      pd a (fun y => τ (A b y * h y)) x = τ (pd a (A b) x * h x) + τ (A b x * pd a h x) := by
    have hmul : DifferentiableAt ℝ (fun y => A b y * h y) x := (hA b x).mul (hh x)
    rw [pd_trace τ hmul, pd_mul (hA b x) (hh x), map_add]
  have hpair_comm (a b : Fin 3) :
      2 * τ ((A a x * A b x - A b x * A a x) * h x) =
        τ (A a x * (A b x * h x - h x * A b x) - A b x * (A a x * h x - h x * A a x)) := by
    have h1 : τ (A a x * (h x * A b x)) = τ (A b x * A a x * h x) := by
      rw [← mul_assoc, hτ (A a x * h x) (A b x), ← mul_assoc]
    have h2 : τ (A b x * (h x * A a x)) = τ (A a x * A b x * h x) := by
      rw [← mul_assoc, hτ (A b x * h x) (A a x), ← mul_assoc]
    have h3 : τ (A a x * (A b x * h x)) = τ (A a x * A b x * h x) := by rw [← mul_assoc]
    have h4 : τ (A b x * (A a x * h x)) = τ (A b x * A a x * h x) := by rw [← mul_assoc]
    simp only [mul_sub, sub_mul, map_sub, h1, h2, h3, h4]
    ring
  have hcase (a b : Fin 3) :
      2 * τ (curvatureComponent (-I) A a b x * h x) -
          τ (A a x * covD (-I) A b h x - A b x * covD (-I) A a h x) =
        τ (A a x * pd b h x - A b x * pd a h x) +
          2 * (pd a (fun y => τ (A b y * h y)) x - pd b (fun y => τ (A a y * h y)) x) := by
    simp only [curvatureComponent, linearCurvature, covD, hprod]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
      map_add, map_sub, map_smul, smul_eq_mul]
    have hc := hpair_comm a b
    simp only [mul_sub, sub_mul, map_sub] at hc
    linear_combination (-I) * hc
  fin_cases i
  · exact hcase 1 2
  · exact hcase 2 0
  · exact hcase 0 1

/-- **Exact linear-flux reduction of `gaugeBoundaryVariation`:**
For any complete normed `ℂ`-algebra `R` with continuous cyclic `τ` (`τ (a * b) = τ (b * a)`),
any `C²` potential `A`, and any `C²` generator `h` (periodic or non-periodic), the non-Abelian
commutator terms cancel identically and `gaugeBoundaryVariation τ A h` reduces to the purely
linear outward flux of `flux τ A (pd · h)`. -/
theorem gaugeBoundaryVariation_eq_linear_flux (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {A : Fin 3 → Space → R} {h : Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hh : ContDiff ℝ 2 h) :
    gaugeBoundaryVariation τ A h =
      outwardFlux (fun i x => flux τ A (fun j => pd j h) x i) := by
  have hA1 (i) : ContDiff ℝ 1 (A i) := (hA i).of_le one_le_two
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hG (j : Fin 3) : ContDiff ℝ 2 (fun y => τ (A j y * h y)) :=
    (τ.restrictScalars ℝ).contDiff.comp ((hA j).mul hh)
  have hcont_lhs1 (i : Fin 3) : Continuous (fun x => τ (magneticField (-I) A i x * h x)) :=
    τ.continuous.comp ((magneticField_regular (-I) hA i).continuous.mul hh1.continuous)
  have hcont_lhs2 (i : Fin 3) : Continuous (fun x => flux τ A (fun j => covD (-I) A j h) x i) :=
    (continuous_apply i).comp (contDiff_flux τ hA1 (gaugeDirection_regular (-I) hA hh)).continuous
  have hcont_rhs1 (i : Fin 3) : Continuous (fun x => flux τ A (fun j => pd j h) x i) :=
    (continuous_apply i).comp (contDiff_flux τ hA1 (fun j => contDiff_pd hh j)).continuous
  have hcont_rhs2 (i : Fin 3) : Continuous (fun x => scalarCurlVec (fun j y => τ (A j y * h y)) i x) :=
    (continuous_apply i).comp (contDiff_scalarCurlVec hG).continuous
  have hcont_ins (i : Fin 3) (c : ℝ) :
      Continuous (fun y : Fin 2 → ℝ => i.insertNth (α := fun _ => ℝ) c y) := by
    refine continuous_pi fun j => ?_
    by_cases hji : j = i
    · subst hji
      simp only [Fin.insertNth_apply_same]
      exact continuous_const
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
      simp only [Fin.insertNth_apply_succAbove]
      exact continuous_apply m
  have hlin (f g : Fin 3 → Space → ℂ) (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
      outwardFlux (fun i x => f i x + g i x) = outwardFlux f + outwardFlux g := by
    unfold outwardFlux
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have if1 : IntegrableOn (fun y : Fin 2 → ℝ => f i (i.insertNth (α := fun _ => ℝ) 1 y)) (Set.Icc 0 1) :=
      ((hf i).comp (hcont_ins i 1)).integrableOn_Icc
    have ig1 : IntegrableOn (fun y : Fin 2 → ℝ => g i (i.insertNth (α := fun _ => ℝ) 1 y)) (Set.Icc 0 1) :=
      ((hg i).comp (hcont_ins i 1)).integrableOn_Icc
    have if0 : IntegrableOn (fun y : Fin 2 → ℝ => f i (i.insertNth (α := fun _ => ℝ) 0 y)) (Set.Icc 0 1) :=
      ((hf i).comp (hcont_ins i 0)).integrableOn_Icc
    have ig0 : IntegrableOn (fun y : Fin 2 → ℝ => g i (i.insertNth (α := fun _ => ℝ) 0 y)) (Set.Icc 0 1) :=
      ((hg i).comp (hcont_ins i 0)).integrableOn_Icc
    rw [integral_add if1 ig1, integral_add if0 ig0]
    ring
  have hsub (f g : Fin 3 → Space → ℂ) (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
      outwardFlux (fun i x => 2 * f i x - g i x) = 2 * outwardFlux f - outwardFlux g := by
    have hsm : outwardFlux (fun i x => 2 * f i x) = 2 * outwardFlux f := by
      unfold outwardFlux
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_const_mul]; ring
    have hneg : outwardFlux (fun i x => -g i x) = -outwardFlux g := by
      unfold outwardFlux
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_neg, integral_neg]; ring
    have h1 := hlin (fun i x => 2 * f i x) (fun i x => -g i x)
      (fun i => continuous_const.mul (hf i)) (fun i => (hg i).neg)
    simp only [sub_eq_add_neg] at h1 ⊢
    rw [h1, hsm, hneg]
  have hface : faceFlux τ (magneticField (-I) A) h =
      outwardFlux (fun i x => τ (magneticField (-I) A i x * h x)) := rfl
  rw [gaugeBoundaryVariation, hface, ← hsub _ _ hcont_lhs1 hcont_lhs2]
  have hpt : (fun i x => 2 * τ (magneticField (-I) A i x * h x) -
        flux τ A (fun j => covD (-I) A j h) x i) =
      (fun i x => flux τ A (fun j => pd j h) x i +
        2 * scalarCurlVec (fun j y => τ (A j y * h y)) i x) := by
    funext i x
    exact gaugeBoundary_pointwise_identity τ hτ
      (fun j => (hA j).differentiable two_ne_zero) (hh.differentiable two_ne_zero) i x
  rw [hpt]
  have hadd := hlin (fun i x => flux τ A (fun j => pd j h) x i)
    (fun i x => 2 * scalarCurlVec (fun j y => τ (A j y * h y)) i x)
    hcont_rhs1 (fun i => continuous_const.mul (hcont_rhs2 i))
  rw [hadd]
  have hzero : outwardFlux (fun i x => 2 * scalarCurlVec (fun j y => τ (A j y * h y)) i x) = 0 := by
    have hsm : outwardFlux (fun i x => 2 * scalarCurlVec (fun j y => τ (A j y * h y)) i x) =
        2 * outwardFlux (scalarCurlVec (fun j y => τ (A j y * h y))) := by
      unfold outwardFlux
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_const_mul]; ring
    rw [hsm, outwardFlux_scalarCurlVec_zero hG, mul_zero]
  rw [hzero, add_zero]

/-- Equivalent bulk-integral form of `gaugeBoundaryVariation` for complete normed `R`, continuous
cyclic `τ`, and `C²` fields `A, h`: purely linear in `A` and `h`. -/
theorem gaugeBoundaryVariation_eq_bulk_linear (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {A : Fin 3 → Space → R} {h : Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hh : ContDiff ℝ 2 h) :
    gaugeBoundaryVariation τ A h =
      ∫ x in Set.Icc (0 : Space) 1, pair τ (val (fun j => pd j h) x) (curl A x) := by
  rw [gaugeBoundaryVariation_eq_linear_flux τ hτ hA hh]
  have hdiv := integral_divergence_cube
    (contDiff_flux τ (fun i => (hA i).of_le one_le_two) (fun j => contDiff_pd hh j))
  change (∫ x in Set.Icc (0 : Space) 1, divergence (flux τ A (fun j => pd j h)) x) =
    outwardFlux (fun i x => flux τ A (fun j => pd j h) x i) at hdiv
  rw [← hdiv]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [divergence_flux τ hτ (fun i => (hA i).differentiable two_ne_zero x)
    (fun j => (contDiff_pd hh j).differentiable one_ne_zero x)]
  have hcurl0 : curl (fun j => pd j h) x = 0 := by
    ext <;> simp only [curl, Prod.fst_zero, Prod.snd_zero]
    · exact sub_eq_zero.mpr (pd_comm hh 1 2 x)
    · exact sub_eq_zero.mpr (pd_comm hh 2 0 x)
    · exact sub_eq_zero.mpr (pd_comm hh 0 1 x)
  rw [hcurl0]
  simp [pair]

/-- For complete normed `R`, continuous cyclic `τ`, and `C²` fields `A, h`, the `t = 0`
directional derivative of `csFunctional` on `[0, 1]³` along `D_{-i} h` equals
`outwardFlux (fun i x => flux τ A (fun j => pd j h) x i) / (8 π²)`. -/
theorem csFunctional_hasDerivAt_gauge_linear (τ : R →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {A : Fin 3 → Space → R} {h : Space → R}
    (hA : ∀ i, ContDiff ℝ 2 (A i)) (hh : ContDiff ℝ 2 h) :
    HasDerivAt (fun t : ℝ => csFunctional τ
      (fun i x => A i x + (t : ℂ) • covD (-I) A i h x) 0 1)
      (outwardFlux (fun i x => flux τ A (fun j => pd j h) x i) / (8 * (π : ℂ) ^ 2)) 0 := by
  rw [← gaugeBoundaryVariation_eq_linear_flux τ hτ hA hh]
  exact csFunctional_hasDerivAt_gauge τ hτ hA hh

end GaugeVariationIdentity

/-! ## Section 2: Path of `SU(2)` gauge transformations from `1` to unit winding (Item 1) -/

section WindingPath

/-- **No periodic path to unit winding:** No jointly `C²` pointwise-invertible (on `ℝ × ℝ³`) path
`H` from `1` to a map of winding `1` can remain globally 1-periodic (`Periodic3`) throughout
`s ∈ [0, 1]`. -/
theorem no_periodic_unit_path {H : ℝ → Space → Mat}
    (hH : ContDiff ℝ 2 (Function.uncurry H))
    (hu : ∀ s x, IsUnit (H s x))
    (h0 : H 0 = fun _ => 1)
    (h1 : winding (traceCLM 2) (H 1) 0 1 = 1) :
    ¬ (∀ s ∈ Set.Icc (0 : ℝ) 1, Periodic3 (H s)) := by
  intro hper
  have hinv := winding_homotopy_invariant_periodic (traceCLM 2) (traceCLM_comm 2) hH hu hper
  have hw0 : winding (traceCLM 2) (H 0) 0 1 = 0 := by
    rw [h0]
    simp [winding, leftLog, pd_const, cube, pair, wedge, val]
  rw [h1, hw0] at hinv
  exact one_ne_zero hinv

/-- **No boundary-fixed path to unit winding:** No jointly `C²` pointwise-invertible (on `ℝ × ℝ³`)
path `H` from `1` to a map of winding `1` can satisfy `H s x = H 0 x` for all `s ∈ [0, 1]` on the
six boundary hyperplanes `{x ∈ ℝ³ | x i = 0 ∨ x i = 1}`. -/
theorem no_rel_boundary_unit_path {H : ℝ → Space → Mat}
    (hH : ContDiff ℝ 2 (Function.uncurry H))
    (hu : ∀ s x, IsUnit (H s x))
    (h0 : H 0 = fun _ => 1)
    (h1 : winding (traceCLM 2) (H 1) 0 1 = 1) :
    ¬ (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (i : Fin 3) (x : Space),
      (x i = 0 ∨ x i = 1) → H s x = H 0 x) := by
  intro hbdry
  have hrel : ∀ (i : Fin 3) (y : Fin 2 → ℝ), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      H s (i.insertNth (α := fun _ => ℝ) 0 y) = H 0 (i.insertNth (α := fun _ => ℝ) 0 y) ∧
      H s (i.insertNth (α := fun _ => ℝ) 1 y) = H 0 (i.insertNth (α := fun _ => ℝ) 1 y) := by
    intro i y s hs
    exact ⟨hbdry s hs i _ (Or.inl (Fin.insertNth_apply_same (α := fun _ => ℝ) i 0 y)),
      hbdry s hs i _ (Or.inr (Fin.insertNth_apply_same (α := fun _ => ℝ) i 1 y))⟩
  have hinv := winding_homotopy_invariant_rel_boundary (traceCLM 2) (traceCLM_comm 2) hH hu hrel
  have hw0 : winding (traceCLM 2) (H 0) 0 1 = 0 := by
    rw [h0]
    simp [winding, leftLog, pd_const, cube, pair, wedge, val]
  rw [h1, hw0] at hinv
  exact one_ne_zero hinv

/-- Rescaling the third spatial coordinate by `t : ℝ`. -/
def zScale (t : ℝ) (v : Space) : Space
  | 0 => v 0
  | 1 => v 1
  | 2 => t * v 2

lemma contDiff_zScale_uncurry : ContDiff ℝ ∞ (Function.uncurry zScale) := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i
  · change ContDiff ℝ ∞ (fun p : ℝ × Space => p.2 0)
    exact (contDiff_coord 0).comp contDiff_snd
  · change ContDiff ℝ ∞ (fun p : ℝ × Space => p.2 1)
    exact (contDiff_coord 1).comp contDiff_snd
  · change ContDiff ℝ ∞ (fun p : ℝ × Space => p.1 * p.2 2)
    exact contDiff_fst.mul ((contDiff_coord 2).comp contDiff_snd)

lemma contDiff_zScale (t : ℝ) : ContDiff ℝ ∞ (zScale t) :=
  contDiff_zScale_uncurry.comp (contDiff_const.prodMk contDiff_id)

/-- First factor `gMap 1 ∘ zScale t` of `unitPath t`. -/
def gPath (t : ℝ) (v : Space) : Mat := gMap 1 (zScale t v)

/-- Second factor `hMap ∘ zScale t` of `unitPath t`. -/
def hPath (t : ℝ) (v : Space) : Mat := hMap (zScale t v)

/-- Smooth `SU(2)` path `unitPath t v = Uk 1 (zScale t v)` from `1` (`t = 0`) to the
periodic unit-winding transformation `Uk 1` (`t = 1`). -/
def unitPath (t : ℝ) (v : Space) : Mat := Uk 1 (zScale t v)

theorem unitPath_eq_mul (t : ℝ) (v : Space) : unitPath t v = gPath t v * hPath t v := rfl

theorem unitPath_contDiff : ContDiff ℝ ∞ (Function.uncurry unitPath) :=
  (contDiff_Uk 1).comp contDiff_zScale_uncurry

theorem gPath_contDiff (t : ℝ) : ContDiff ℝ ∞ (gPath t) :=
  (contDiff_gMap 1).comp (contDiff_zScale t)

theorem hPath_contDiff (t : ℝ) : ContDiff ℝ ∞ (hPath t) :=
  contDiff_hMap.comp (contDiff_zScale t)

theorem unitPath_contDiff_space (t : ℝ) : ContDiff ℝ ∞ (unitPath t) :=
  (contDiff_Uk 1).comp (contDiff_zScale t)

theorem gPath_su (t : ℝ) (v : Space) : gPath t v ∈ specialUnitaryGroup (Fin 2) ℂ :=
  gMap_su 1 (zScale t v)

theorem hPath_su (t : ℝ) (v : Space) : hPath t v ∈ specialUnitaryGroup (Fin 2) ℂ :=
  hMap_su (zScale t v)

theorem unitPath_su (t : ℝ) (v : Space) : unitPath t v ∈ specialUnitaryGroup (Fin 2) ℂ :=
  Uk_su 1 (zScale t v)

theorem unitPath_isUnit (t : ℝ) (v : Space) : IsUnit (unitPath t v) :=
  isUnit_of_su (unitPath_su t v)

theorem unitPath_zero (v : Space) : unitPath 0 v = 1 := by
  simp [unitPath, Uk, gMap, hMap, zScale]

theorem unitPath_one (v : Space) : unitPath 1 v = Uk 1 v := by
  have hz : zScale 1 v = v := by
    ext i; fin_cases i <;> simp [zScale]
  rw [unitPath, hz]

theorem unitPath_bottom (t : ℝ) (v : Space) (hv : v 2 = 0) : unitPath t v = 1 := by
  simp [unitPath, Uk, gMap, hMap, zScale, hv]

theorem gPath_periodic_xy (t : ℝ) (v : Space) :
    gPath t (v + Pi.single 0 1) = gPath t v ∧ gPath t (v + Pi.single 1 1) = gPath t v := by
  constructor
  · have h : zScale t (v + Pi.single 0 1) = zScale t v + Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [zScale]
    rw [gPath, h]
    exact (periodic_gMap_xy 1 (zScale t v)).1
  · have h : zScale t (v + Pi.single 1 1) = zScale t v + Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [zScale]
    rw [gPath, h]
    exact (periodic_gMap_xy 1 (zScale t v)).2

theorem hPath_periodic_xy (t : ℝ) (v : Space) :
    hPath t (v + Pi.single 0 1) = hPath t v ∧ hPath t (v + Pi.single 1 1) = hPath t v := by
  constructor <;> simp [hPath, hMap, zScale]

theorem unitPath_periodic_xy (t : ℝ) (v : Space) :
    unitPath t (v + Pi.single 0 1) = unitPath t v ∧ unitPath t (v + Pi.single 1 1) = unitPath t v :=
  ⟨by rw [unitPath_eq_mul, unitPath_eq_mul, (gPath_periodic_xy t v).1, (hPath_periodic_xy t v).1],
    by rw [unitPath_eq_mul, unitPath_eq_mul, (gPath_periodic_xy t v).2, (hPath_periodic_xy t v).2]⟩

/-- For differentiable `F : Space → E`, spatial partials of `F ∘ zScale t` scale component 2 by `t`
and keep components 0, 1. -/
lemma pd_zScale_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space → E} (hF : Differentiable ℝ F) (t : ℝ) (v : Space) :
    pd 0 (fun x => F (zScale t x)) v = pd 0 F (zScale t v) ∧
    pd 1 (fun x => F (zScale t x)) v = pd 1 F (zScale t v) ∧
    pd 2 (fun x => F (zScale t x)) v = t • pd 2 F (zScale t v) := by
  have hd : DifferentiableAt ℝ (fun x => F (zScale t x)) v :=
    (hF (zScale t v)).comp v ((contDiff_zScale t).differentiable (by simp) v)
  have hline_deriv (j : Fin 3) (c : ℝ) :
      HasDerivAt (fun s : ℝ => zScale t (Function.update v j s))
        (Pi.single j c : Space) (v j) →
      HasDerivAt (fun s : ℝ => F (zScale t (Function.update v j s)))
        (c • pd j F (zScale t v)) (v j) := by
    intro hdz
    have hF' : HasFDerivAt F (fderiv ℝ F (zScale t v)) (zScale t (Function.update v j (v j))) := by
      rw [Function.update_eq_self]
      exact (hF (zScale t v)).hasFDerivAt
    have hcomp := hF'.comp_hasDerivAt (v j) hdz
    have hsmul : fderiv ℝ F (zScale t v) (Pi.single j c) = c • pd j F (zScale t v) := by
      rw [pd, ← map_smul]
      congr 1; ext k; by_cases hk : k = j <;> simp [hk]
    rwa [hsmul] at hcomp
  refine ⟨?_, ?_, ?_⟩
  · refine pd_eq_of_line hd ?_
    simpa only [one_smul] using hline_deriv 0 1 (hasDerivAt_pi.mpr fun k => by
      fin_cases k
      · simpa [zScale] using hasDerivAt_id' (v 0)
      · simpa [zScale] using hasDerivAt_const (v 0) (v 1)
      · simpa [zScale] using hasDerivAt_const (v 0) (t * v 2))
  · refine pd_eq_of_line hd ?_
    simpa only [one_smul] using hline_deriv 1 1 (hasDerivAt_pi.mpr fun k => by
      fin_cases k
      · simpa [zScale] using hasDerivAt_const (v 1) (v 0)
      · simpa [zScale] using hasDerivAt_id' (v 1)
      · simpa [zScale] using hasDerivAt_const (v 1) (t * v 2))
  · refine pd_eq_of_line hd ?_
    exact hline_deriv 2 t (hasDerivAt_pi.mpr fun k => by
      fin_cases k
      · simpa [zScale] using hasDerivAt_const (v 2) (v 0)
      · simpa [zScale] using hasDerivAt_const (v 2) (v 1)
      · simpa [zScale] using (hasDerivAt_id' (v 2)).const_mul t)

lemma leftLog_gPath (t : ℝ) (v : Space) :
    leftLog (gPath t) 0 v = leftLog (gMap 1) 0 (zScale t v) ∧
    leftLog (gPath t) 1 v = leftLog (gMap 1) 1 (zScale t v) ∧
    leftLog (gPath t) 2 v = (t : ℂ) • leftLog (gMap 1) 2 (zScale t v) := by
  obtain ⟨h0, h1, h2⟩ := pd_zScale_comp ((contDiff_gMap 1).differentiable (by simp)) t v
  have hinv : T001_152.inv (gPath t) v = T001_152.inv (gMap 1) (zScale t v) :=
    congrArg Ring.inverse (rfl : gPath t v = gMap 1 (zScale t v))
  refine ⟨?_, ?_, ?_⟩
  · unfold leftLog
    rw [hinv]
    change T001_152.inv (gMap 1) (zScale t v) * pd 0 (fun x => gMap 1 (zScale t x)) v = _
    rw [h0]
  · unfold leftLog
    rw [hinv]
    change T001_152.inv (gMap 1) (zScale t v) * pd 1 (fun x => gMap 1 (zScale t x)) v = _
    rw [h1]
  · unfold leftLog
    rw [hinv]
    change T001_152.inv (gMap 1) (zScale t v) * pd 2 (fun x => gMap 1 (zScale t x)) v = _
    rw [h2, mul_smul_comm]
    ext i j
    simp [Complex.real_smul]

lemma cube_gPath (t : ℝ) (v : Space) :
    cube (traceCLM 2) (val (leftLog (gPath t)) v) =
      ((12 * π ^ 2 * (Real.sin (theta (v 0)) * deriv theta (v 0) * chi (v 0)) *
        (2 * t * Real.sin (π * (t * v 2)) ^ 2) : ℝ) : ℂ) := by
  obtain ⟨h0, h1, h2⟩ := leftLog_gPath t v
  have hc : cube (traceCLM 2) (val (leftLog (gPath t)) v) =
      (t : ℂ) * cube (traceCLM 2) (val (leftLog (gMap 1)) (zScale t v)) := by
    simp only [cube, pair, wedge, val, h0, h1, h2, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, map_smul, smul_eq_mul]
    ring
  rw [hc, cube_gMap 1 (zScale t v)]
  simp only [zScale, Int.cast_one, mul_one, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

lemma integral_two_t_sin_sq (t : ℝ) :
    ∫ z in (0 : ℝ)..1, (2 * t * Real.sin (π * (t * z)) ^ 2) =
      t - Real.sin (2 * π * t) / (2 * π) := by
  let F : ℝ → ℝ := fun z => t * z - Real.sin (2 * π * t * z) / (2 * π)
  have hF : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (2 * t * Real.sin (π * (t * z)) ^ 2) z := by
    intro z _
    have h1 : HasDerivAt (fun x => t * x) t z := by simpa using (hasDerivAt_id z).const_mul t
    have h2 : HasDerivAt (fun x => 2 * π * t * x) (2 * π * t) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * π * t)
    have h3 : HasDerivAt (fun x => Real.sin (2 * π * t * x) / (2 * π))
        (Real.cos (2 * π * t * z) * (2 * π * t) / (2 * π)) z :=
      ((Real.hasDerivAt_sin _).comp z h2).div_const (2 * π)
    convert h1.sub h3 using 1
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hcos : Real.cos (2 * π * t * z) = 1 - 2 * Real.sin (π * (t * z)) ^ 2 := by
      rw [show 2 * π * t * z = 2 * (π * (t * z)) by ring, Real.cos_two_mul', Real.cos_sq']
      ring
    rw [hcos]
    field_simp [hpi]
    ring
  have hcont : Continuous (fun z : ℝ => 2 * t * Real.sin (π * (t * z)) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 1)]
  simp [F]

lemma integral_boundary_unitPath (t : ℝ) :
    ∫ v in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) (leftLog (gPath t)) (rightLog (hPath t))) v = 0 := by
  have hg : ContDiff ℝ 2 (gPath t) := (gPath_contDiff t).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hh : ContDiff ℝ 2 (hPath t) := (hPath_contDiff t).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have ug : ∀ v, IsUnit (gPath t v) := fun v => isUnit_of_su (gPath_su t v)
  have uh : ∀ v, IsUnit (hPath t v) := fun v => isUnit_of_su (hPath_su t v)
  refine integral_divergence_zero
    (contDiff_flux _ (contDiff_leftLog hg ug) (contDiff_rightLog hh uh)) 0 1 zero_le_one
    fun i y => ?_
  simp only [Pi.one_apply, Pi.zero_apply]
  rw [insertNth_one]
  set w : Space := i.insertNth 0 y
  have hz (j : Fin 3) (hj : j ≠ 2) (v : Space) : rightLog (hPath t) j v = 0 := by
    have h : pd j (hPath t) v = 0 := by
      refine pd_eq_of_line ((hPath_contDiff t).differentiable (by simp) v) ?_
      have e : (fun s => hPath t (Function.update v j s)) = fun _ => hPath t v := by
        funext s
        simp [hPath, hMap, zScale, Function.update_of_ne (Ne.symm hj)]
      rw [e]
      exact hasDerivAt_const _ _
    rw [rightLog, h, zero_mul]
  have hg' (j : Fin 3) (hj : j ≠ 2) (l : Fin 3) :
      leftLog (gPath t) l (w + Pi.single j 1) = leftLog (gPath t) l w := by
    have p : ∀ x, gPath t (x + Pi.single j 1) = gPath t x := fun x => by
      fin_cases j
      exacts [(gPath_periodic_xy t x).1, (gPath_periodic_xy t x).2, absurd rfl hj]
    have q : pd l (gPath t) (w + Pi.single j 1) = pd l (gPath t) w := by
      simp only [pd]
      rw [← fderiv_comp_add_right, funext p]
    simp only [leftLog, T001_152.inv, p, q]
  have hh' (j : Fin 3) (hj : j ≠ 2) :
      rightLog (hPath t) 2 (w + Pi.single j 1) = rightLog (hPath t) 2 w := by
    have p : ∀ x, hPath t (x + Pi.single j 1) = hPath t x := fun x => by
      fin_cases j
      exacts [(hPath_periodic_xy t x).1, (hPath_periodic_xy t x).2, absurd rfl hj]
    have q : pd 2 (hPath t) (w + Pi.single j 1) = pd 2 (hPath t) w := by
      simp only [pd]
      rw [← fderiv_comp_add_right, funext p]
    simp only [rightLog, T001_152.inv, p, q]
  fin_cases i
  · simp [flux, wedge, val, hz 0 (by decide), hz 1 (by decide), hg' 0 (by decide), hh' 0 (by decide)]
  · simp [flux, wedge, val, hz 0 (by decide), hz 1 (by decide), hg' 1 (by decide), hh' 1 (by decide)]
  · simp [flux, wedge, val, hz 0 (by decide), hz 1 (by decide)]

lemma cube_hPath (t : ℝ) (v : Space) : cube (traceCLM 2) (val (leftLog (hPath t)) v) = 0 := by
  have hz (j : Fin 3) (hj : j ≠ 2) : leftLog (hPath t) j v = 0 := by
    have h : pd j (hPath t) v = 0 := by
      refine pd_eq_of_line ((hPath_contDiff t).differentiable (by simp) v) ?_
      have e : (fun s => hPath t (Function.update v j s)) = fun _ => hPath t v := by
        funext s
        simp [hPath, hMap, zScale, Function.update_of_ne (Ne.symm hj)]
      rw [e]
      exact hasDerivAt_const _ _
    rw [leftLog, h, mul_zero]
  simp only [cube, pair, wedge, val, hz 0 (by decide), hz 1 (by decide), zero_mul, mul_zero,
    sub_zero, map_zero, add_zero]

/-- **Exact closed-form winding along `unitPath t`:**
For every `t : ℝ`, `winding (traceCLM 2) (unitPath t) 0 1 = t - sin(2 π t) / (2 π)`. -/
theorem winding_unitPath (t : ℝ) :
    winding (traceCLM 2) (unitPath t) 0 1 = ((t - Real.sin (2 * π * t) / (2 * π) : ℝ) : ℂ) := by
  have hg : ContDiff ℝ 2 (gPath t) := (gPath_contDiff t).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hh : ContDiff ℝ 2 (hPath t) := (hPath_contDiff t).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have ug : ∀ v, IsUnit (gPath t v) := fun v => isUnit_of_su (gPath_su t v)
  have uh : ∀ v, IsUnit (hPath t v) := fun v => isUnit_of_su (hPath_su t v)
  change winding (traceCLM 2) (fun v => gPath t v * hPath t v) 0 1 = _
  rw [winding_mul_boundary _ (traceCLM_comm 2) hg hh ug uh, integral_boundary_unitPath t,
    zero_div, sub_zero]
  simp only [winding, cube_hPath, integral_zero, zero_div, add_zero]
  let f : Fin 3 → ℝ → ℝ :=
    ![fun x => Real.sin (theta x) * deriv theta x * chi x, fun _ => 1,
      fun z => 2 * t * Real.sin (π * (t * z)) ^ 2]
  have h : ∀ v : Space, cube (traceCLM 2) (val (leftLog (gPath t)) v) =
      ((12 * π ^ 2 * ∏ i, f i (v i) : ℝ) : ℂ) := by
    intro v
    rw [cube_gPath, Fin.prod_univ_three]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  have hbox : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [Set.pi_univ_Icc]; rfl
  have hint : ∫ v in Set.Icc (0 : Space) 1, ∏ i, f i (v i) =
      2 * (t - Real.sin (2 * π * t) / (2 * π)) := by
    rw [hbox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, Fin.prod_univ_three]
    have e (g : ℝ → ℝ) : ∫ x in Set.Icc (0 : ℝ) 1, g x = ∫ x in (0 : ℝ)..1, g x := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    simp only [e, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, integral_theta, integral_two_t_sin_sq,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  simp only [h]
  rw [integral_complex_ofReal, integral_const_mul, hint]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  field_simp [hπ]
  ring

theorem hasDerivAt_winding_unitPath (t : ℝ) :
    HasDerivAt (fun s => winding (traceCLM 2) (unitPath s) 0 1)
      ((2 * Real.sin (π * t) ^ 2 : ℝ) : ℂ) t := by
  simp_rw [winding_unitPath]
  have h1 : HasDerivAt (fun s : ℝ => s - Real.sin (2 * π * s) / (2 * π))
      (2 * Real.sin (π * t) ^ 2) t := by
    have h2 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have h3 : HasDerivAt (fun s : ℝ => Real.sin (2 * π * s) / (2 * π))
        (Real.cos (2 * π * t) * (2 * π) / (2 * π)) t :=
      ((Real.hasDerivAt_sin _).comp t h2).div_const (2 * π)
    have h4 : HasDerivAt (fun s : ℝ => s - Real.sin (2 * π * s) / (2 * π))
        (1 - Real.cos (2 * π * t) * (2 * π) / (2 * π)) t :=
      (hasDerivAt_id t).sub h3
    have hval : 1 - Real.cos (2 * π * t) * (2 * π) / (2 * π) = 2 * Real.sin (π * t) ^ 2 := by
      have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      have hcos : Real.cos (2 * π * t) = 1 - 2 * Real.sin (π * t) ^ 2 := by
        rw [show 2 * π * t = 2 * (π * t) by ring, Real.cos_two_mul', Real.cos_sq']
        ring
      rw [hcos]
      field_simp [hpi]
      ring
    rwa [hval] at h4
  exact h1.ofReal_comp

/-- Face transition function `V_i(y) = U(x_i = 0, y)⁻¹ * U(x_i = 1, y)` induced by a gauge map `U`
starting from trivial transitions `V_i = 1` on `[0, 1]³`. -/
def faceTransition {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (U : Space → R) (i : Fin 3) (y : Fin 2 → ℝ) : R :=
  T001_152.inv U (i.insertNth (α := fun _ => ℝ) 0 y) * U (i.insertNth (α := fun _ => ℝ) 1 y)

theorem faceTransition_unitPath_x (t : ℝ) (y : Fin 2 → ℝ) :
    faceTransition (unitPath t) 0 y = 1 := by
  unfold faceTransition
  rw [insertNth_one, (unitPath_periodic_xy t _).1]
  exact inv_mul (unitPath_isUnit t) _

theorem faceTransition_unitPath_y (t : ℝ) (y : Fin 2 → ℝ) :
    faceTransition (unitPath t) 1 y = 1 := by
  unfold faceTransition
  rw [insertNth_one, (unitPath_periodic_xy t _).2]
  exact inv_mul (unitPath_isUnit t) _

theorem faceTransition_unitPath_z (t : ℝ) (y : Fin 2 → ℝ) :
    faceTransition (unitPath t) 2 y = unitPath t ((2 : Fin 3).insertNth (α := fun _ => ℝ) 1 y) := by
  unfold faceTransition
  have hbot : unitPath t ((2 : Fin 3).insertNth (α := fun _ => ℝ) 0 y) = 1 :=
    unitPath_bottom t _ (Fin.insertNth_apply_same (α := fun _ => ℝ) 2 0 y)
  rw [T001_152.inv, hbot, Ring.inverse_one, one_mul]

theorem faceTransition_unitPath_z_endpoints (y : Fin 2 → ℝ) :
    faceTransition (unitPath 0) 2 y = 1 ∧ faceTransition (unitPath 1) 2 y = 1 := by
  refine ⟨by rw [faceTransition_unitPath_z, unitPath_zero], ?_⟩
  rw [faceTransition_unitPath_z, unitPath_one]
  simp [Uk, gMap, hMap]

/-- Coboundary-compensated Chern–Simons functional `W_comp[A; h] := W[A^{h⁻¹}]`, obtained by
undoing the transition coboundary `h` (so that `(A, h)` stays in the same global trivialization). -/
def compensatedCS {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (τ : R →L[ℂ] ℂ) (A : Fin 3 → Space → R) (h : Space → R) : ℂ :=
  csFunctional τ (T001_152.gauge I (T001_152.inv h) A) 0 1

lemma isUnit_inv {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {U : Space → R} (hu : ∀ x, IsUnit (U x)) (x : Space) :
    IsUnit (T001_152.inv U x) :=
  ⟨⟨T001_152.inv U x, U x, inv_mul hu x, mul_inv hu x⟩, rfl⟩

lemma inv_inv_eq {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {U : Space → R} (hu : ∀ x, IsUnit (U x)) (x : Space) :
    T001_152.inv (T001_152.inv U) x = U x := by
  have hmul : T001_152.inv U x * U x = 1 := inv_mul hu x
  have hmul2 : T001_152.inv (T001_152.inv U) x * T001_152.inv U x = 1 :=
    inv_mul (isUnit_inv hu) x
  calc T001_152.inv (T001_152.inv U) x
      = T001_152.inv (T001_152.inv U) x * (T001_152.inv U x * U x) := by rw [hmul, mul_one]
    _ = (T001_152.inv (T001_152.inv U) x * T001_152.inv U x) * U x := by rw [mul_assoc]
    _ = U x := by rw [hmul2, one_mul]

/-- Group-action inverse identity: `gauge I (inv U) (gauge I U A) = A` pointwise for `C²`
pointwise-invertible `U` in a complete normed `ℂ`-algebra `R`. -/
theorem gauge_inv_gauge {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {U : Space → R} (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    (A : Fin 3 → Space → R) (i : Fin 3) (x : Space) :
    T001_152.gauge I (T001_152.inv U) (T001_152.gauge I U A) i x = A i x := by
  have hpd := pd_inv hU hu i x
  simp only [T001_152.gauge, adjoint, leftLog, inv_inv_eq hu x, hpd]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_neg]
  have h1 : U x * (T001_152.inv U x * A i x * U x) * T001_152.inv U x = A i x := by
    calc U x * (T001_152.inv U x * A i x * U x) * T001_152.inv U x
        = (U x * T001_152.inv U x) * A i x * (U x * T001_152.inv U x) := by simp only [mul_assoc]
      _ = A i x := by rw [mul_inv hu x, one_mul, mul_one]
  have h2 : U x * (T001_152.inv U x * pd i U x) * T001_152.inv U x = pd i U x * T001_152.inv U x := by
    calc U x * (T001_152.inv U x * pd i U x) * T001_152.inv U x
        = (U x * T001_152.inv U x) * pd i U x * T001_152.inv U x := by simp only [mul_assoc]
      _ = pd i U x * T001_152.inv U x := by rw [mul_inv hu x, one_mul]
  have h3 : U x * (T001_152.inv U x * pd i U x * T001_152.inv U x) = pd i U x * T001_152.inv U x := by
    calc U x * (T001_152.inv U x * pd i U x * T001_152.inv U x)
        = (U x * T001_152.inv U x) * pd i U x * T001_152.inv U x := by simp only [mul_assoc]
      _ = pd i U x * T001_152.inv U x := by rw [mul_inv hu x, one_mul]
  rw [h1, h2, h3, smul_neg]
  abel

/-- **Compensated Chern–Simons functional is identically constant under tracked gauge maps:**
For any complete normed `ℂ`-algebra `R`, continuous `ℂ`-linear `τ`, and `C²` pointwise-invertible
`U`, `W_comp[A^U; U] = W[A]` identically (so along any `C²` pointwise-invertible path `t ↦ U_t`,
`W_comp` is independent of `t` with total change `0`). -/
theorem compensatedCS_along_path_const {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (τ : R →L[ℂ] ℂ) {U : Space → R} (hU : ContDiff ℝ 2 U) (hu : ∀ x, IsUnit (U x))
    (A : Fin 3 → Space → R) :
    compensatedCS τ (T001_152.gauge I U A) U = csFunctional τ A 0 1 := by
  unfold compensatedCS
  have heq : T001_152.gauge I (T001_152.inv U) (T001_152.gauge I U A) = A := by
    funext i x; exact gauge_inv_gauge hU hu A i x
  rw [heq]

/-- For complete normed `R`, continuous cyclic `τ`, `C²` pointwise-invertible `h`, and `C¹`
potential `A`, explicit decomposition showing `compensatedCS τ A h` subtracts both `winding τ h`
and the boundary surface integral from `csFunctional τ A`. -/
theorem compensatedCS_eq_sub_winding_surface {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (τ : R →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {h : Space → R} (hh : ContDiff ℝ 2 h) (hu : ∀ x, IsUnit (h x))
    {A : Fin 3 → Space → R} (hA : ∀ i, ContDiff ℝ 1 (A i)) :
    compensatedCS τ A h =
      csFunctional τ A 0 1 - winding τ h 0 1 -
        I * (∫ x in Set.Icc (0 : Space) 1,
          divergence (flux τ (T001_152.gauge I (T001_152.inv h) A) (rightLog h)) x) / (8 * (π : ℂ) ^ 2) := by
  have hinv_cd : ContDiff ℝ 2 (T001_152.inv h) := contDiff_inv hh hu
  have hinv_u : ∀ x, IsUnit (T001_152.inv h x) := isUnit_inv hu
  have hB : ∀ i, ContDiff ℝ 1 (T001_152.gauge I (T001_152.inv h) A i) := fun i =>
    (contDiff_adjoint hinv_cd hinv_u hA i).add
      ((contDiff_leftLog hinv_cd hinv_u i).const_smul I)
  have hback : T001_152.gauge I h (T001_152.gauge I (T001_152.inv h) A) = A := by
    funext i x
    have hinv_inv : T001_152.inv (T001_152.inv h) = h := funext (inv_inv_eq hu)
    simpa [hinv_inv] using gauge_inv_gauge hinv_cd hinv_u A i x
  have hshift := csFunctional_gauge_boundary τ hτ hh hu hB 0 1
  rw [hback] at hshift
  unfold compensatedCS
  linear_combination -hshift

/-- **No single-valued boundary-only functional cancels the `+1` jump:**
For any `C¹` potential `A : Fin 3 → Space → Mat`, `Vk 1` equals `1` with all derivatives `0` on
all six boundary hyperplanes `{x | x i = 0 ∨ x i = 1}` (so `Vk 1` has trivial face transitions
`= 1` and `gauge I (Vk 1) A` agrees with `A` pointwise on those hyperplanes), yet
`W[A^{Vk 1}] - W[A] = 1`. Thus any functional `F` depending only on values of `A` on those
boundary hyperplanes (in particular on `∂[0,1]³`) satisfies `(W + F)[A^{Vk 1}] - (W + F)[A] = 1`. -/
theorem no_boundary_only_real_compensation {A : Fin 3 → Space → Mat}
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (F : (Fin 3 → Space → Mat) → ℂ)
    (hF_bdry : ∀ B C : Fin 3 → Space → Mat,
      (∀ (i : Fin 3) (x : Space), (x i = 0 ∨ x i = 1) → ∀ j, B j x = C j x) → F B = F C) :
    (csFunctional (traceCLM 2) (T001_152.gauge I (Vk 1) A) 0 1 + F (T001_152.gauge I (Vk 1) A)) -
      (csFunctional (traceCLM 2) A 0 1 + F A) = 1 := by
  have hagree : ∀ (i : Fin 3) (x : Space), (x i = 0 ∨ x i = 1) → ∀ j,
      T001_152.gauge I (Vk 1) A j x = A j x := by
    intro i x hx j
    obtain ⟨hval, -, hpd, -⟩ := Vk_eq_one_and_derivs_zero_on_boundary 1 ⟨i, hx⟩
    simp [T001_152.gauge, adjoint, leftLog, T001_152.inv, hval, hpd j]
  have hFeq : F (T001_152.gauge I (Vk 1) A) = F A := hF_bdry _ _ hagree
  have hcs := csFunctional_shift_Vk 1 hA
  rw [hFeq]
  linear_combination hcs

/-! ### Explicit Hermitian periodic potential `nhatPot lam mu` (non-Abelian for `lam ≠ 0`) along `unitPath t` -/

theorem pauli_hermitian (a b c : ℝ) : (pauli a b c)ᴴ = pauli a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem pauli_trace_zero (a b c : ℂ) : trace (pauli a b c) = 0 := by
  simp [pauli, trace_fin_two]

lemma hasDerivAt_smul_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ → ℝ} {a' b' c' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) (hc : HasDerivAt c c' t) (e₁ e₂ e₃ : E) :
    HasDerivAt (fun s => a s • e₁ + b s • e₂ + c s • e₃)
      (a' • e₁ + b' • e₂ + c' • e₃) t :=
  ((ha.smul_const e₁).add (hb.smul_const e₂)).add (hc.smul_const e₃)

lemma pauli_real_decomp (a b c : ℝ) :
    pauli a b c = a • pauli 1 0 0 + b • pauli 0 1 0 + c • pauli 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, mul_comm, sub_eq_add_neg]

/-- Smooth Hermitian traceless periodic `SU(2)` potential built from `T001_152.nhat 1`
(non-Abelian for `lam ≠ 0`): `A = (λ ∂_x nhat, λ ∂_y nhat, μ nhat)`. -/
def nhatPot (lam mu : ℝ) : Fin 3 → Space → Mat
  | 0, v => (lam : ℂ) • nx 1 (v 0) (v 1)
  | 1, v => (lam : ℂ) • ny 1 (v 0) (v 1)
  | 2, v => (mu : ℂ) • nhat 1 (v 0) (v 1)

@[simp] lemma nhatPot_zero (lam mu : ℝ) (v : Space) :
    nhatPot lam mu 0 v = (lam : ℂ) • nx 1 (v 0) (v 1) := rfl

@[simp] lemma nhatPot_one (lam mu : ℝ) (v : Space) :
    nhatPot lam mu 1 v = (lam : ℂ) • ny 1 (v 0) (v 1) := rfl

@[simp] lemma nhatPot_two (lam mu : ℝ) (v : Space) :
    nhatPot lam mu 2 v = (mu : ℂ) • nhat 1 (v 0) (v 1) := rfl

theorem nhatPot_hermitian (lam mu : ℝ) (i : Fin 3) (v : Space) :
    (nhatPot lam mu i v)ᴴ = nhatPot lam mu i v := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, nhatPot_zero]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, nx, pauli_hermitian]
  · simp only [Fin.mk_one, Fin.isValue, nhatPot_one]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ny,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) from rfl, pauli_hermitian]
  · simp only [Fin.reduceFinMk, Fin.isValue, nhatPot_two]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, nhat, pauli_hermitian]

theorem nhatPot_traceless (lam mu : ℝ) (i : Fin 3) (v : Space) :
    trace (nhatPot lam mu i v) = 0 := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, nhatPot_zero]
    rw [Matrix.trace_smul, nx, pauli_trace_zero, smul_zero]
  · simp only [Fin.mk_one, Fin.isValue, nhatPot_one]
    rw [Matrix.trace_smul, ny, pauli_trace_zero, smul_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue, nhatPot_two]
    rw [Matrix.trace_smul, nhat, pauli_trace_zero, smul_zero]

lemma contDiff_nhat1 : ContDiff ℝ ∞ (fun v : Space => nhat 1 (v 0) (v 1)) := by
  have hθ : ContDiff ℝ ∞ fun v : Space => theta (v 0) := contDiff_theta.comp (contDiff_coord 0)
  have hχ : ContDiff ℝ ∞ fun v : Space => chi (v 0) := contDiff_chi.comp (contDiff_coord 0)
  have hy : ContDiff ℝ ∞ fun v : Space => 2 * π * (1 : ℤ) * v 1 :=
    contDiff_const.mul (contDiff_coord 1)
  exact contDiff_pauli
    (hθ.sin.mul (((hχ.mul hy.cos).add contDiff_const).sub hχ))
    ((hθ.sin.mul hχ).mul hy.sin) hθ.cos

lemma pd_nhat1 (v : Space) :
    pd 0 (fun w : Space => nhat 1 (w 0) (w 1)) v = nx 1 (v 0) (v 1) ∧
    pd 1 (fun w : Space => nhat 1 (w 0) (w 1)) v = ny 1 (v 0) (v 1) ∧
    pd 2 (fun w : Space => nhat 1 (w 0) (w 1)) v = 0 := by
  have hd := contDiff_nhat1.differentiable (by simp) v
  obtain ⟨d1, d2, d3, d4, d5⟩ := n_derivs 1 (v 0) (v 1)
  refine ⟨?_, ?_, ?_⟩
  · refine pd_eq_of_line hd ?_
    have hfun : (fun s => nhat 1 ((Function.update v 0 s) 0) ((Function.update v 0 s) 1)) =
        fun s => nvecx 1 s (v 1) • pauli 1 0 0 + nvecy 1 s (v 1) • pauli 0 1 0 +
          nvecz s • pauli 0 0 1 := by
      funext s; simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        nhat, pauli_real_decomp]
    have hval : nx 1 (v 0) (v 1) =
        deriv (fun t => nvecx 1 t (v 1)) (v 0) • pauli 1 0 0 +
        deriv (fun t => nvecy 1 t (v 1)) (v 0) • pauli 0 1 0 +
        deriv nvecz (v 0) • pauli 0 0 1 := pauli_real_decomp _ _ _
    rw [hfun, hval]
    exact hasDerivAt_smul_three d1.differentiableAt.hasDerivAt
      d2.differentiableAt.hasDerivAt d3.differentiableAt.hasDerivAt _ _ _
  · refine pd_eq_of_line hd ?_
    have hfun : (fun s => nhat 1 ((Function.update v 1 s) 0) ((Function.update v 1 s) 1)) =
        fun s => nvecx 1 (v 0) s • pauli 1 0 0 + nvecy 1 (v 0) s • pauli 0 1 0 +
          nvecz (v 0) • pauli 0 0 1 := by
      funext s; simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        nhat, pauli_real_decomp]
    have hval : ny 1 (v 0) (v 1) =
        deriv (fun t => nvecx 1 (v 0) t) (v 1) • pauli 1 0 0 +
        deriv (fun t => nvecy 1 (v 0) t) (v 1) • pauli 0 1 0 +
        (0 : ℝ) • pauli 0 0 1 := by
      simpa [ny] using pauli_real_decomp (deriv (fun t => nvecx 1 (v 0) t) (v 1))
        (deriv (fun t => nvecy 1 (v 0) t) (v 1)) 0
    rw [hfun, hval]
    exact hasDerivAt_smul_three d4.differentiableAt.hasDerivAt
      d5.differentiableAt.hasDerivAt (hasDerivAt_const (v 1) (nvecz (v 0))) _ _ _
  · refine pd_eq_of_line hd ?_
    have e : (fun s => nhat 1 ((Function.update v 2 s) 0) ((Function.update v 2 s) 1)) =
        fun _ => nhat 1 (v 0) (v 1) := by funext s; simp [Function.update]
    rw [e]; exact hasDerivAt_const _ _

theorem nhatPot_contDiff (lam mu : ℝ) (i : Fin 3) : ContDiff ℝ 2 (nhatPot lam mu i) := by
  have h3 : ContDiff ℝ 3 (fun w : Space => nhat 1 (w 0) (w 1)) :=
    contDiff_nhat1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hpd_cd (j : Fin 3) : ContDiff ℝ 2 (pd j (fun w : Space => nhat 1 (w 0) (w 1))) :=
    (h3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  match i with
  | 0 =>
    have heq : nhatPot lam mu 0 =
        fun v => (lam : ℂ) • pd 0 (fun w => nhat 1 (w 0) (w 1)) v :=
      funext fun v => by rw [nhatPot_zero, (pd_nhat1 v).1]
    rw [heq]
    exact (hpd_cd 0).const_smul (lam : ℂ)
  | 1 =>
    have heq : nhatPot lam mu 1 =
        fun v => (lam : ℂ) • pd 1 (fun w => nhat 1 (w 0) (w 1)) v :=
      funext fun v => by rw [nhatPot_one, (pd_nhat1 v).2.1]
    rw [heq]
    exact (hpd_cd 1).const_smul (lam : ℂ)
  | 2 =>
    have heq : nhatPot lam mu 2 = fun v => (mu : ℂ) • nhat 1 (v 0) (v 1) :=
      funext fun v => nhatPot_two lam mu v
    rw [heq]
    exact (contDiff_nhat1.of_le (by exact WithTop.coe_le_coe.mpr le_top)).const_smul (mu : ℂ)

theorem nhatPot_periodic (lam mu : ℝ) (i : Fin 3) : Periodic3 (nhatPot lam mu i) := by
  have hp_nhat : Periodic3 (fun v : Space => nhat 1 (v 0) (v 1)) := by
    intro j v
    fin_cases j
    · simpa using (periodic_data 1 (v 0) (v 1)).1
    · simpa using (periodic_data 1 (v 0) (v 1)).2
    · simp
  have h0 : (fun v : Space => nx 1 (v 0) (v 1)) = pd 0 (fun w : Space => nhat 1 (w 0) (w 1)) :=
    funext fun v => (pd_nhat1 v).1.symm
  have h1 : (fun v : Space => ny 1 (v 0) (v 1)) = pd 1 (fun w : Space => nhat 1 (w 0) (w 1)) :=
    funext fun v => (pd_nhat1 v).2.1.symm
  fin_cases i
  · intro j v
    simp only [Fin.zero_eta, Fin.isValue, nhatPot_zero]
    have hp0 := periodic_pd hp_nhat 0 j v
    rw [← h0] at hp0
    exact congrArg ((lam : ℂ) • ·) hp0
  · intro j v
    simp only [Fin.mk_one, Fin.isValue, nhatPot_one]
    have hp1 := periodic_pd hp_nhat 1 j v
    rw [← h1] at hp1
    exact congrArg ((lam : ℂ) • ·) hp1
  · intro j v
    simp only [Fin.reduceFinMk, Fin.isValue, nhatPot_two]
    exact congrArg ((mu : ℂ) • ·) (hp_nhat j v)

/-- `nhatPot lam mu` is genuinely non-Abelian whenever `lam ≠ 0`. -/
theorem nhatPot_nonAbelian {lam : ℝ} (hlam : lam ≠ 0) (mu : ℝ) :
    ∃ v ∈ Set.Icc (0 : Space) 1,
      nhatPot lam mu 0 v * nhatPot lam mu 1 v - nhatPot lam mu 1 v * nhatPot lam mu 0 v ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : ∫ v in Set.Icc (0 : Space) 1,
      trace (nhat 1 (v 0) (v 1) * (nx 1 (v 0) (v 1) * ny 1 (v 0) (v 1) -
        ny 1 (v 0) (v 1) * nx 1 (v 0) (v 1))) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
    have hcomm := hall v hv
    change (lam : ℂ) • nx 1 (v 0) (v 1) * ((lam : ℂ) • ny 1 (v 0) (v 1)) -
      (lam : ℂ) • ny 1 (v 0) (v 1) * ((lam : ℂ) • nx 1 (v 0) (v 1)) = 0 at hcomm
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub] at hcomm
    have hlam2 : ((lam : ℂ) * (lam : ℂ)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hlam) (by exact_mod_cast hlam)
    have hnxny : nx 1 (v 0) (v 1) * ny 1 (v 0) (v 1) - ny 1 (v 0) (v 1) * nx 1 (v 0) (v 1) = 0 :=
      (smul_eq_zero.mp hcomm).resolve_left hlam2
    rw [hnxny, mul_zero, trace_zero]
  have hval : ∫ v in Set.Icc (0 : Space) 1,
      trace (nhat 1 (v 0) (v 1) * (nx 1 (v 0) (v 1) * ny 1 (v 0) (v 1) -
        ny 1 (v 0) (v 1) * nx 1 (v 0) (v 1))) = 16 * I * (π : ℂ) := by
    let f : Fin 3 → ℝ → ℝ :=
      ![fun x => Real.sin (theta x) * deriv theta x * chi x, fun _ => 1, fun _ => 1]
    have heq (v : Space) : trace (nhat 1 (v 0) (v 1) *
        (nx 1 (v 0) (v 1) * ny 1 (v 0) (v 1) - ny 1 (v 0) (v 1) * nx 1 (v 0) (v 1))) =
        (8 * I * (π : ℂ)) * ((∏ i, f i (v i) : ℝ) : ℂ) := by
      rw [sphere_density 1 (v 0) (v 1), Fin.prod_univ_three]
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_one, Int.cast_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    have hbox : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
      rw [Set.pi_univ_Icc]; rfl
    have hint : ∫ v in Set.Icc (0 : Space) 1, ∏ i, f i (v i) = 2 := by
      rw [hbox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, Fin.prod_univ_three]
      have e (g : ℝ → ℝ) : ∫ x in Set.Icc (0 : ℝ) 1, g x = ∫ x in (0 : ℝ)..1, g x := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
      simp only [e, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, integral_theta, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one]
    simp_rw [heq]
    rw [integral_const_mul, integral_complex_ofReal, hint]
    simp only [Complex.ofReal_ofNat]; ring
  rw [hval] at hzero
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hpi hzero

/-- Exact initial Chern–Simons functional `W[nhatPot λ μ] = 4 μ λ² / π`. -/
theorem csFunctional_nhatPot (lam mu : ℝ) :
    csFunctional (traceCLM 2) (nhatPot lam mu) 0 1 = ((4 * mu * lam ^ 2 / π : ℝ) : ℂ) := by
  have hhn : ContDiff ℝ 2 (fun w : Space => nhat 1 (w 0) (w 1)) :=
    contDiff_nhat1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hpair0 (v : Space) :
      pair (traceCLM 2) (val (nhatPot lam mu) v) (curl (nhatPot lam mu) v) = 0 := by
    have h0eq : nhatPot lam mu 0 = fun w => (lam : ℂ) • pd 0 (fun u => nhat 1 (u 0) (u 1)) w :=
      funext fun w => congrArg ((lam : ℂ) • ·) (pd_nhat1 w).1.symm
    have h1eq : nhatPot lam mu 1 = fun w => (lam : ℂ) • pd 1 (fun u => nhat 1 (u 0) (u 1)) w :=
      funext fun w => congrArg ((lam : ℂ) • ·) (pd_nhat1 w).2.1.symm
    have h2eq : nhatPot lam mu 2 = fun w => (mu : ℂ) • nhat 1 (w 0) (w 1) := rfl
    have hpd02 : pd 0 (nhatPot lam mu 2) v = (mu : ℂ) • nx 1 (v 0) (v 1) := by
      rw [h2eq, pd_const_smul _ (contDiff_nhat1.differentiable (by simp) v), (pd_nhat1 v).1]
    have hpd12 : pd 1 (nhatPot lam mu 2) v = (mu : ℂ) • ny 1 (v 0) (v 1) := by
      rw [h2eq, pd_const_smul _ (contDiff_nhat1.differentiable (by simp) v), (pd_nhat1 v).2.1]
    have hpd20 : pd 2 (nhatPot lam mu 0) v = 0 := by
      rw [h0eq, pd_const_smul _ ((contDiff_pd hhn 0).differentiable one_ne_zero v),
        pd_comm hhn 2 0 v]
      have hz : pd 2 (fun u => nhat 1 (u 0) (u 1)) = fun _ => 0 := funext fun u => (pd_nhat1 u).2.2
      rw [hz, pd_const, smul_zero]
    have hpd21 : pd 2 (nhatPot lam mu 1) v = 0 := by
      rw [h1eq, pd_const_smul _ ((contDiff_pd hhn 1).differentiable one_ne_zero v),
        pd_comm hhn 2 1 v]
      have hz : pd 2 (fun u => nhat 1 (u 0) (u 1)) = fun _ => 0 := funext fun u => (pd_nhat1 u).2.2
      rw [hz, pd_const, smul_zero]
    have hpd01 : pd 0 (nhatPot lam mu 1) v = pd 1 (nhatPot lam mu 0) v := by
      rw [h0eq, h1eq, pd_const_smul _ ((contDiff_pd hhn 1).differentiable one_ne_zero v),
        pd_const_smul _ ((contDiff_pd hhn 0).differentiable one_ne_zero v), pd_comm hhn 0 1 v]
    simp only [pair, val, curl, hpd02, hpd12, hpd20, hpd21, hpd01, sub_zero, zero_sub, sub_self,
      mul_zero, map_zero, add_zero, traceCLM_apply]
    change trace ((lam : ℂ) • nx 1 (v 0) (v 1) * ((mu : ℂ) • ny 1 (v 0) (v 1))) +
        trace ((lam : ℂ) • ny 1 (v 0) (v 1) * -((mu : ℂ) • nx 1 (v 0) (v 1))) = 0
    simp only [mul_neg, smul_mul_smul_comm, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    rw [trace_mul_comm (nx 1 (v 0) (v 1)) (ny 1 (v 0) (v 1))]
    ring
  have hcube (v : Space) :
      cube (traceCLM 2) (val (nhatPot lam mu) v) =
        3 * (lam : ℂ) ^ 2 * (mu : ℂ) *
          trace (nhat 1 (v 0) (v 1) * (nx 1 (v 0) (v 1) * ny 1 (v 0) (v 1) -
            ny 1 (v 0) (v 1) * nx 1 (v 0) (v 1))) := by
    simp only [cube, pair, wedge, val, traceCLM_apply]
    set X := nx 1 (v 0) (v 1)
    set Y := ny 1 (v 0) (v 1)
    set N := nhat 1 (v 0) (v 1)
    change trace ((lam : ℂ) • X * ((lam : ℂ) • Y * ((mu : ℂ) • N) - (mu : ℂ) • N * ((lam : ℂ) • Y))) +
        trace ((lam : ℂ) • Y * ((mu : ℂ) • N * ((lam : ℂ) • X) - (lam : ℂ) • X * ((mu : ℂ) • N))) +
        trace ((mu : ℂ) • N * ((lam : ℂ) • X * ((lam : ℂ) • Y) - (lam : ℂ) • Y * ((lam : ℂ) • X))) = _
    simp only [mul_sub, smul_mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have a1 : trace (X * (Y * N)) = trace (N * (X * Y)) := by
      rw [← mul_assoc, trace_mul_comm (X * Y) N]
    have a2 : trace (X * (N * Y)) = trace (N * (Y * X)) := by
      rw [trace_mul_comm X (N * Y), mul_assoc]
    have a3 : trace (Y * (N * X)) = trace (N * (X * Y)) := by
      rw [trace_mul_comm Y (N * X), mul_assoc]
    have a4 : trace (Y * (X * N)) = trace (N * (Y * X)) := by
      rw [← mul_assoc, trace_mul_comm (Y * X) N]
    rw [a1, a2, a3, a4]
    ring
  unfold csFunctional
  simp only [cs, hpair0, zero_sub, hcube]
  let f : Fin 3 → ℝ → ℝ :=
    ![fun x => Real.sin (theta x) * deriv theta x * chi x, fun _ => 1, fun _ => 1]
  have hcs (v : Space) :
      -(2 * I / 3 * (3 * (lam : ℂ) ^ 2 * (mu : ℂ) *
        trace (nhat 1 (v 0) (v 1) * (nx 1 (v 0) (v 1) * ny 1 (v 0) (v 1) -
          ny 1 (v 0) (v 1) * nx 1 (v 0) (v 1))))) =
      (16 * (π : ℂ) * (lam : ℂ) ^ 2 * (mu : ℂ)) * ((∏ i, f i (v i) : ℝ) : ℂ) := by
    rw [sphere_density 1 (v 0) (v 1), Fin.prod_univ_three]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one, Int.cast_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    linear_combination -(16 * (π : ℂ) * (lam : ℂ) ^ 2 * (mu : ℂ) *
      (Real.sin (theta (v 0)) : ℂ) * ((deriv theta (v 0) : ℝ) : ℂ) * (chi (v 0) : ℂ)) * Complex.I_sq
  have hbox : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [Set.pi_univ_Icc]; rfl
  have hint : ∫ v in Set.Icc (0 : Space) 1, ∏ i, f i (v i) = 2 := by
    rw [hbox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, Fin.prod_univ_three]
    have e (g : ℝ → ℝ) : ∫ x in Set.Icc (0 : ℝ) 1, g x = ∫ x in (0 : ℝ)..1, g x := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    simp only [e, f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, integral_theta, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  simp_rw [hcs]
  rw [integral_const_mul, integral_complex_ofReal, hint]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [hπ]
  ring

/-- **Exact closed-form uncompensated Chern–Simons shift along `unitPath t` on `nhatPot λ μ`:**
`W[(nhatPot λ μ)^{unitPath t}] = 4 μ λ² / π + (t - sin(2πt)/(2π)) - (2 λ / π) sin²(π t)`. -/
theorem csFunctional_unitPath_nhatPot (lam mu t : ℝ) :
    csFunctional (traceCLM 2) (T001_152.gauge I (unitPath t) (nhatPot lam mu)) 0 1 =
      ((4 * mu * lam ^ 2 / π + (t - Real.sin (2 * π * t) / (2 * π)) -
        2 * lam / π * Real.sin (π * t) ^ 2 : ℝ) : ℂ) := by
  have hU2 : ContDiff ℝ 2 (unitPath t) :=
    (unitPath_contDiff_space t).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hu : ∀ v, IsUnit (unitPath t v) := unitPath_isUnit t
  have hA1 : ∀ i, ContDiff ℝ 1 (nhatPot lam mu i) := fun i =>
    (nhatPot_contDiff lam mu i).of_le one_le_two
  have hshift := csFunctional_gauge_boundary (traceCLM 2) (traceCLM_comm 2) hU2 hu hA1 0 1
  rw [csFunctional_nhatPot, winding_unitPath] at hshift
  have hdiv := integral_divergence_cube (contDiff_flux (traceCLM 2) hA1 (contDiff_rightLog hU2 hu))
  change (∫ x in Set.Icc (0 : Space) 1,
      divergence (flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t))) x) =
    outwardFlux (fun i x => flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) x i) at hdiv
  have hrl_xy (j : Fin 3) (hj : j ≠ 2) (v : Space) :
      rightLog (unitPath t) j v = rightLog (gPath t) j v := by
    have hpd_h : pd j (hPath t) v = 0 := by
      refine pd_eq_of_line ((hPath_contDiff t).differentiable (by simp) v) ?_
      have e : (fun s => hPath t (Function.update v j s)) = fun _ => hPath t v := by
        funext s; simp [hPath, hMap, zScale, Function.update_of_ne (Ne.symm hj)]
      rw [e]; exact hasDerivAt_const _ _
    have hpd_u : pd j (unitPath t) v = pd j (gPath t) v * hPath t v := by
      have hg := (gPath_contDiff t).differentiable (by simp) v
      have hh := (hPath_contDiff t).differentiable (by simp) v
      change pd j (fun w => gPath t w * hPath t w) v = _
      rw [pd_mul hg hh, hpd_h, mul_zero, add_zero]
    have hinv_u : T001_152.inv (unitPath t) v = T001_152.inv (hPath t) v * T001_152.inv (gPath t) v := by
      have hmul : (T001_152.inv (hPath t) v * T001_152.inv (gPath t) v) * unitPath t v = 1 := by
        rw [unitPath_eq_mul, mul_assoc, ← mul_assoc (T001_152.inv (gPath t) v),
          inv_mul (fun w => isUnit_of_su (gPath_su t w)) v, one_mul,
          inv_mul (fun w => isUnit_of_su (hPath_su t w)) v]
      have hmul2 : unitPath t v * T001_152.inv (unitPath t) v = 1 := mul_inv hu v
      calc T001_152.inv (unitPath t) v
          = ((T001_152.inv (hPath t) v * T001_152.inv (gPath t) v) * unitPath t v) *
              T001_152.inv (unitPath t) v := by rw [hmul, one_mul]
        _ = (T001_152.inv (hPath t) v * T001_152.inv (gPath t) v) *
              (unitPath t v * T001_152.inv (unitPath t) v) := by rw [mul_assoc]
        _ = T001_152.inv (hPath t) v * T001_152.inv (gPath t) v := by rw [hmul2, mul_one]
    rw [rightLog, hpd_u, hinv_u, rightLog]
    calc pd j (gPath t) v * hPath t v * (T001_152.inv (hPath t) v * T001_152.inv (gPath t) v)
        = pd j (gPath t) v * (hPath t v * T001_152.inv (hPath t) v) * T001_152.inv (gPath t) v := by
            simp only [mul_assoc]
      _ = pd j (gPath t) v * T001_152.inv (gPath t) v := by
            rw [mul_inv (fun w => isUnit_of_su (hPath_su t w)) v, mul_one]
  have hinv_g (v : Space) :
      T001_152.inv (gPath t) v =
        (Real.cos (π * (t * v 2)) : ℂ) • (1 : Mat) -
        (I * Real.sin (π * (t * v 2))) • nhat 1 (v 0) (v 1) := by
    have hcs : ((Real.cos (π * (t * v 2)) : ℂ)) ^ 2 + ((Real.sin (π * (t * v 2)) : ℂ)) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (π * (t * v 2))
    have hNN : nhat 1 (v 0) (v 1) * nhat 1 (v 0) (v 1) = 1 := by
      rw [nhat, pauli_sq]
      have h1 : (nvecx 1 (v 0) (v 1) : ℂ) ^ 2 + (nvecy 1 (v 0) (v 1) : ℂ) ^ 2 +
          (nvecz (v 0) : ℂ) ^ 2 = 1 := by exact_mod_cast n_unit 1 (v 0) (v 1)
      rw [h1, one_smul]
    have hp := (inverse_pair (Real.cos (π * (t * v 2)) : ℂ) (Real.sin (π * (t * v 2)) : ℂ) hcs
      (nhat 1 (v 0) (v 1)) hNN).1
    have hgdef : gPath t v =
        (Real.cos (π * (t * v 2)) : ℂ) • (1 : Mat) +
        (I * Real.sin (π * (t * v 2))) • nhat 1 (v 0) (v 1) := by
      simp [gPath, gMap, zScale]
    have hmul : ((Real.cos (π * (t * v 2)) : ℂ) • (1 : Mat) -
        (I * Real.sin (π * (t * v 2))) • nhat 1 (v 0) (v 1)) * gPath t v = 1 := by
      rw [hgdef]; exact hp
    have hmul2 := mul_inv (fun w => isUnit_of_su (gPath_su t w)) v
    calc T001_152.inv (gPath t) v
        = (((Real.cos (π * (t * v 2)) : ℂ) • (1 : Mat) -
            (I * Real.sin (π * (t * v 2))) • nhat 1 (v 0) (v 1)) * gPath t v) *
            T001_152.inv (gPath t) v := by rw [hmul, one_mul]
      _ = ((Real.cos (π * (t * v 2)) : ℂ) • (1 : Mat) -
            (I * Real.sin (π * (t * v 2))) • nhat 1 (v 0) (v 1)) *
            (gPath t v * T001_152.inv (gPath t) v) := by rw [mul_assoc]
      _ = _ := by rw [hmul2, mul_one]
  have hflux_val : outwardFlux (fun i x => flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) x i) =
      16 * I * (π : ℂ) * (lam : ℂ) * ((Real.sin (π * t) ^ 2 : ℝ) : ℂ) := by
    unfold outwardFlux
    rw [Fin.sum_univ_three]
    have hper_rl (j : Fin 3) (hj : j ≠ 2) (l : Fin 3) (v : Space) :
        rightLog (unitPath t) l (v + Pi.single j 1) = rightLog (unitPath t) l v := by
      have p : ∀ x, unitPath t (x + Pi.single j 1) = unitPath t x := fun x => by
        fin_cases j
        exacts [(unitPath_periodic_xy t x).1, (unitPath_periodic_xy t x).2, absurd rfl hj]
      have q : pd l (unitPath t) (v + Pi.single j 1) = pd l (unitPath t) v := by
        simp only [pd]; rw [← fderiv_comp_add_right, funext p]
      simp only [rightLog, T001_152.inv, p, q]
    have h0 : (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) ((0 : Fin 3).insertNth 1 y) 0) -
        (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) ((0 : Fin 3).insertNth 0 y) 0) = 0 := by
      refine sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc fun y _ => ?_)
      rw [insertNth_one]
      simp only [flux, wedge, val, nhatPot_periodic lam mu _ 0, hper_rl 0 (by decide)]
    have h1 : (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) ((1 : Fin 3).insertNth 1 y) 1) -
        (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) ((1 : Fin 3).insertNth 0 y) 1) = 0 := by
      refine sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc fun y _ => ?_)
      rw [insertNth_one]
      simp only [flux, wedge, val, nhatPot_periodic lam mu _ 1, hper_rl 1 (by decide)]
    have hbot_int : ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
        flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) ((2 : Fin 3).insertNth (α := fun _ => ℝ) 0 y) 2 = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      set v := (2 : Fin 3).insertNth (α := fun _ => ℝ) (0 : ℝ) y
      have hv2 : v 2 = 0 := Fin.insertNth_apply_same (α := fun _ => ℝ) 2 0 y
      obtain ⟨d0, d1, -⟩ := pd_zScale_comp ((contDiff_gMap 1).differentiable (by simp)) t v
      have hpd0 : pd 0 (gPath t) v = 0 := by
        change pd 0 (fun x => gMap 1 (zScale t x)) v = 0
        rw [d0, (gMap_derivs 1 (zScale t v)).1]
        simp [zScale, hv2]
      have hpd1 : pd 1 (gPath t) v = 0 := by
        change pd 1 (fun x => gMap 1 (zScale t x)) v = 0
        rw [d1, (gMap_derivs 1 (zScale t v)).2.1]
        simp [zScale, hv2]
      have r0 : rightLog (unitPath t) 0 v = 0 := by
        rw [hrl_xy 0 (by decide) v, rightLog, hpd0, zero_mul]
      have r1 : rightLog (unitPath t) 1 v = 0 := by
        rw [hrl_xy 1 (by decide) v, rightLog, hpd1, zero_mul]
      simp [flux, wedge, val, r0, r1]
    have htop_pt (y : Fin 2 → ℝ) :
        flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) ((2 : Fin 3).insertNth (α := fun _ => ℝ) 1 y) 2 =
          (8 * I * (π : ℂ) * (lam : ℂ) * ((Real.sin (π * t) ^ 2 : ℝ) : ℂ)) *
            ((Real.sin (theta (y 0)) * deriv theta (y 0) * chi (y 0) : ℝ) : ℂ) := by
      set v := (2 : Fin 3).insertNth (α := fun _ => ℝ) (1 : ℝ) y
      have hv0 : v 0 = y 0 := rfl
      have hv1 : v 1 = y 1 := rfl
      have hv2 : v 2 = 1 := Fin.insertNth_apply_same (α := fun _ => ℝ) 2 1 y
      obtain ⟨d0, d1, -⟩ := pd_zScale_comp ((contDiff_gMap 1).differentiable (by simp)) t v
      have hpd0 : pd 0 (gPath t) v = (I * Real.sin (π * t)) • nx 1 (y 0) (y 1) := by
        change pd 0 (fun x => gMap 1 (zScale t x)) v = _
        rw [d0, (gMap_derivs 1 (zScale t v)).1]
        simp [zScale, hv0, hv1, hv2]
      have hpd1 : pd 1 (gPath t) v = (I * Real.sin (π * t)) • ny 1 (y 0) (y 1) := by
        change pd 1 (fun x => gMap 1 (zScale t x)) v = _
        rw [d1, (gMap_derivs 1 (zScale t v)).2.1]
        simp [zScale, hv0, hv1, hv2]
      have hinv_v : T001_152.inv (gPath t) v =
          (Real.cos (π * t) : ℂ) • (1 : Mat) - (I * Real.sin (π * t)) • nhat 1 (y 0) (y 1) := by
        simpa [hv0, hv1, hv2] using hinv_g v
      change flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) v 2 = _
      rw [flux]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, wedge, val,
        nhatPot_zero, nhatPot_one, hv0, hv1, traceCLM_apply]
      rw [hrl_xy 0 (by decide) v, hrl_xy 1 (by decide) v]
      simp only [rightLog, hpd0, hpd1, hinv_v]
      set X := nx 1 (y 0) (y 1)
      set Y := ny 1 (y 0) (y 1)
      set N := nhat 1 (y 0) (y 1)
      set c : ℂ := (Real.cos (π * t) : ℂ)
      set s : ℂ := (Real.sin (π * t) : ℂ)
      simp only [mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, Matrix.trace_sub,
        Matrix.trace_smul, smul_eq_mul]
      have htr0 : trace (X * Y) = trace (Y * X) := trace_mul_comm X Y
      have htr1 : trace (X * (Y * N)) = trace (N * (X * Y)) := by
        rw [← mul_assoc, trace_mul_comm (X * Y) N]
      have htr2 : trace (Y * (X * N)) = trace (N * (Y * X)) := by
        rw [← mul_assoc, trace_mul_comm (Y * X) N]
      have hsp := sphere_density 1 (y 0) (y 1)
      simp only [mul_sub, Matrix.trace_sub] at hsp
      rw [htr0, htr1, htr2]
      have halg :
          c * (I * s * ((lam : ℂ) * trace (Y * X))) -
            I * s * (I * s * ((lam : ℂ) * trace (N * (X * Y)))) -
          (c * (I * s * ((lam : ℂ) * trace (Y * X))) -
            I * s * (I * s * ((lam : ℂ) * trace (N * (Y * X))))) =
          (lam : ℂ) * (-(I ^ 2) * s ^ 2 * (trace (N * (X * Y)) - trace (N * (Y * X)))) := by ring
      rw [halg, Complex.I_sq, hsp]
      simp only [s, Int.cast_one, mul_one, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      ring
    have htop_int : ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
        flux (traceCLM 2) (nhatPot lam mu) (rightLog (unitPath t)) ((2 : Fin 3).insertNth (α := fun _ => ℝ) 1 y) 2 =
        16 * I * (π : ℂ) * (lam : ℂ) * ((Real.sin (π * t) ^ 2 : ℝ) : ℂ) := by
      simp_rw [htop_pt]
      rw [integral_const_mul, integral_complex_ofReal]
      let g : Fin 2 → ℝ → ℝ := ![fun x => Real.sin (theta x) * deriv theta x * chi x, fun _ => 1]
      have hprod (y : Fin 2 → ℝ) :
          Real.sin (theta (y 0)) * deriv theta (y 0) * chi (y 0) = ∏ i, g i (y i) := by
        rw [Fin.prod_univ_two]; simp [g]
      have hbox2 : Set.Icc (0 : Fin 2 → ℝ) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
        rw [Set.pi_univ_Icc]; rfl
      have hint2 : ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1, ∏ i, g i (y i) = 2 := by
        rw [hbox2, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, Fin.prod_univ_two]
        have e (q : ℝ → ℝ) : ∫ x in Set.Icc (0 : ℝ) 1, q x = ∫ x in (0 : ℝ)..1, q x := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
        simp only [e, g, Matrix.cons_val_zero, Matrix.cons_val_one, integral_theta,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      simp_rw [hprod]
      rw [hint2]
      simp only [Complex.ofReal_ofNat]
      ring
    rw [h0, h1, htop_int, hbot_int]
    ring
  rw [hdiv, hflux_val] at hshift
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hterm : I * (16 * I * (π : ℂ) * (lam : ℂ) * ((Real.sin (π * t) ^ 2 : ℝ) : ℂ)) /
      (8 * (π : ℂ) ^ 2) = -((2 * lam / π * Real.sin (π * t) ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [hπ]
    linear_combination (16 * (lam : ℂ) * (Real.sin (π * t) : ℂ) ^ 2) * Complex.I_sq
  rw [hterm] at hshift
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat] at hshift ⊢
  linear_combination hshift

/-- **Compensated Chern–Simons functional along `unitPath t` on `nhatPot λ μ`:**
Tracking the transition coboundary `unitPath t` keeps `W_comp` identically equal to `4 μ λ² / π`
for all `t : ℝ`. -/
theorem compensatedCS_unitPath_nhatPot (lam mu t : ℝ) :
    compensatedCS (traceCLM 2) (T001_152.gauge I (unitPath t) (nhatPot lam mu)) (unitPath t) =
      ((4 * mu * lam ^ 2 / π : ℝ) : ℂ) := by
  rw [compensatedCS_along_path_const (traceCLM 2)
    ((unitPath_contDiff_space t).of_le (by exact WithTop.coe_le_coe.mpr le_top))
    (unitPath_isUnit t), csFunctional_nhatPot]

end WindingPath

/-! ## Section 3: Conjugated constraint `G_s` vs. electric-energy operator & state-space classification (Items 2 & 4) -/

section ConstraintCompatibility

/-- Reduced data for a 2D configuration plane `A(u, v) = u e₁ + v e₂` with gauge direction `e₂`,
Chern–Simons functional `W(u, v) = c0 * u² + gam * u * v`, bulk magnetic variations
`b_u(u) = 2 * c0 * u`, `b_v(u) = kap * u`, and inverse metric components `(guu, guv, gvv)`. -/
structure PlaneSpec where
  c0 : ℝ
  gam : ℝ
  kap : ℝ
  guu : ℝ
  guv : ℝ
  gvv : ℝ

/-- Reduced Chern–Simons functional on a 2D plane `PlaneSpec`. -/
def PlaneSpec.W (p : PlaneSpec) (u v : ℝ) : ℝ := p.c0 * u ^ 2 + p.gam * u * v

/-- Unitary rephasing factor `exp(i s W(u, v))`. -/
def phaseFactor (s : ℝ) (W : ℝ → ℝ → ℝ) (u v : ℝ) : ℂ :=
  Complex.exp (I * (s : ℂ) * (W u v : ℂ))

/-- Partial derivatives along the `u` (physical/transverse) and `v` (gauge) coordinates. -/
def du (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ := deriv (fun x => Ψ x v) u
def dv (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ := deriv (fun y => Ψ u y) v

/-- Conjugated gauge constraint `G_s Ψ = ∂_v Ψ - i s (∂_v W) Ψ` (for `v`-differentiable `W, Ψ`,
equals `exp(i s W) ∂_v (exp(-i s W) Ψ)` and reversing the rephasing sign
`exp(-i s W) ∂_v exp(i s W)` replaces `s` by `-s`). -/
def conjConstraint (s : ℝ) (W : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  dv Ψ u v - I * (s : ℂ) * ((deriv (fun y : ℝ => W u y) v : ℝ) : ℂ) * Ψ u v

theorem phaseFactor_mul_neg (s : ℝ) (W : ℝ → ℝ → ℝ) (u v : ℝ) :
    phaseFactor s W u v * phaseFactor (-s) W u v = 1 := by
  unfold phaseFactor
  rw [← Complex.exp_add]
  convert Complex.exp_zero using 2
  push_cast; ring

theorem phaseFactor_add (s₁ s₂ : ℝ) (W : ℝ → ℝ → ℝ) (u v : ℝ) :
    phaseFactor s₁ W u v * phaseFactor s₂ W u v = phaseFactor (s₁ + s₂) W u v := by
  unfold phaseFactor
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem phaseFactor_ne_zero (s : ℝ) (W : ℝ → ℝ → ℝ) (u v : ℝ) :
    phaseFactor s W u v ≠ 0 := Complex.exp_ne_zero _

/-- Exact conjugation identity for `W(u, ·)` and `Ψ(u, ·)` differentiable at `v`:
`G_s Ψ = exp(i s W) ∂_v (exp(-i s W) Ψ)`. -/
theorem conjConstraint_eq_conj (s : ℝ) (W : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ)
    (hW : DifferentiableAt ℝ (fun y : ℝ => W u y) v)
    (hΨ : DifferentiableAt ℝ (fun y : ℝ => Ψ u y) v) :
    conjConstraint s W Ψ u v =
      phaseFactor s W u v * dv (fun x y => phaseFactor (-s) W x y * Ψ x y) u v := by
  have hdW : HasDerivAt (fun y : ℝ => (W u y : ℂ)) ((deriv (fun y : ℝ => W u y) v : ℝ) : ℂ) v :=
    hW.hasDerivAt.ofReal_comp
  have hdExp : HasDerivAt (fun y : ℝ => phaseFactor (-s) W u y)
      (phaseFactor (-s) W u v * (I * ((-s : ℝ) : ℂ) * ((deriv (fun y : ℝ => W u y) v : ℝ) : ℂ))) v := by
    unfold phaseFactor
    have h1 := hdW.const_mul (I * ((-s : ℝ) : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hdProd := hdExp.mul hΨ.hasDerivAt
  have hdv : dv (fun x y => phaseFactor (-s) W x y * Ψ x y) u v =
      phaseFactor (-s) W u v * (I * ((-s : ℝ) : ℂ) * ((deriv (fun y : ℝ => W u y) v : ℝ) : ℂ)) * Ψ u v +
        phaseFactor (-s) W u v * dv Ψ u v := hdProd.deriv
  rw [hdv, conjConstraint]
  have hcancel : phaseFactor s W u v * phaseFactor (-s) W u v = 1 := phaseFactor_mul_neg s W u v
  simp only [Complex.ofReal_neg]
  calc dv Ψ u v - I * (s : ℂ) * ((deriv (fun y : ℝ => W u y) v : ℝ) : ℂ) * Ψ u v
      = (phaseFactor s W u v * phaseFactor (-s) W u v) *
          (dv Ψ u v - I * (s : ℂ) * ((deriv (fun y : ℝ => W u y) v : ℝ) : ℂ) * Ψ u v) := by
          rw [hcancel, one_mul]
    _ = _ := by ring

/-- Exact connection with `T001_173.lineMomentum`: `G_s Ψ = 0` iff the rephased directional momentum
along the gauge line vanishes. -/
theorem conjConstraint_iff_lineMomentum_zero (s : ℝ) (W : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) :
    conjConstraint s W Ψ u v = 0 ↔
      lineMomentum 1 (fun y => (s : ℂ) * ((deriv (fun w : ℝ => W u w) y : ℝ) : ℂ))
        (fun y => Ψ u y) v = 0 := by
  have hrel : lineMomentum 1 (fun y => (s : ℂ) * ((deriv (fun w : ℝ => W u w) y : ℝ) : ℂ))
      (fun y => Ψ u y) v = (-I) * conjConstraint s W Ψ u v := by
    unfold lineMomentum conjConstraint dv
    simp only [Complex.ofReal_one]
    linear_combination -((s : ℂ) * ((deriv (fun w : ℝ => W u w) v : ℝ) : ℂ) * Ψ u v) * Complex.I_sq
  rw [hrel]
  simp [Complex.I_ne_zero]

/-- For `W(u, ·)` and `Ψ(u, ·)` differentiable at `v`, reversing the conjugation sign
(`exp(-i s W) ∂_v exp(i s W)`) sends `s ↦ -s`. -/
theorem conjConstraint_neg_sign (s : ℝ) (W : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ)
    (hW : DifferentiableAt ℝ (fun y : ℝ => W u y) v)
    (hΨ : DifferentiableAt ℝ (fun y : ℝ => Ψ u y) v) :
    phaseFactor (-s) W u v * dv (fun x y => phaseFactor s W x y * Ψ x y) u v =
      conjConstraint (-s) W Ψ u v := by
  simpa using (conjConstraint_eq_conj (-s) W Ψ u v hW hΨ).symm

/-- **Exact kernel characterization on any `PlaneSpec`:**
A `v`-differentiable state `Ψ` lies in `ker G_s` iff `Ψ(u, v) = exp(i s W(u, v)) * f(u)` for some
`v`-independent profile `f : ℝ → ℂ`. -/
theorem ker_conjConstraint_iff (p : PlaneSpec) (s : ℝ) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ∀ u, Differentiable ℝ (fun y : ℝ => Ψ u y)) :
    (∀ u v, conjConstraint s p.W Ψ u v = 0) ↔
      ∃ f : ℝ → ℂ, ∀ u v, Ψ u v = phaseFactor s p.W u v * f u := by
  have hWdiff (u : ℝ) : Differentiable ℝ (fun y : ℝ => p.W u y) := by
    unfold PlaneSpec.W; fun_prop
  constructor
  · intro hker
    refine ⟨fun u => phaseFactor (-s) p.W u 0 * Ψ u 0, fun u v => ?_⟩
    have hconst : ∀ y : ℝ, phaseFactor (-s) p.W u y * Ψ u y = phaseFactor (-s) p.W u 0 * Ψ u 0 := by
      have hd0 : ∀ y : ℝ, deriv (fun w : ℝ => phaseFactor (-s) p.W u w * Ψ u w) y = 0 := by
        intro y
        have h := hker u y
        rw [conjConstraint_eq_conj s p.W Ψ u y (hWdiff u y) (hΨ u y)] at h
        exact (mul_eq_zero.mp h).resolve_left (phaseFactor_ne_zero s p.W u y)
      have hdiff : Differentiable ℝ (fun w : ℝ => phaseFactor (-s) p.W u w * Ψ u w) := by
        have hexp : Differentiable ℝ (fun w : ℝ => phaseFactor (-s) p.W u w) := by
          unfold phaseFactor PlaneSpec.W; fun_prop
        exact hexp.mul (hΨ u)
      intro y
      exact is_const_of_deriv_eq_zero hdiff hd0 y 0
    have hmul := congrArg (phaseFactor s p.W u v * ·) (hconst v)
    rw [← mul_assoc, phaseFactor_mul_neg s p.W u v, one_mul] at hmul
    exact hmul
  · rintro ⟨f, hf⟩ u v
    rw [conjConstraint_eq_conj s p.W Ψ u v (hWdiff u v) (hΨ u v)]
    have heq : (fun y : ℝ => phaseFactor (-s) p.W u y * Ψ u y) = fun _ => f u := by
      funext y
      rw [hf u y, ← mul_assoc, mul_comm (phaseFactor (-s) p.W u y),
        phaseFactor_mul_neg s p.W u y, one_mul]
    change phaseFactor s p.W u v * deriv (fun y : ℝ => phaseFactor (-s) p.W u y * Ψ u y) v = 0
    rw [heq, deriv_const, mul_zero]

/-- Directional canonical momentum operators on a 2D plane. -/
def PuOp (bu : ℝ → ℝ → ℝ) (α : ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  -I * du Ψ u v - (α : ℂ) * (bu u v : ℂ) * Ψ u v

def PvOp (bv : ℝ → ℝ → ℝ) (α : ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  -I * dv Ψ u v - (α : ℂ) * (bv u v : ℂ) * Ψ u v

/-- Ordered quadratic electric-energy operator `T = (1/2) (g^{uu} P_u² + g^{uv}(P_u P_v + P_v P_u) + g^{vv} P_v²)`. -/
def electricOp (p : PlaneSpec) (bu bv : ℝ → ℝ → ℝ) (α : ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  (1 / 2 : ℂ) *
    ((p.guu : ℂ) * PuOp bu α (PuOp bu α Ψ) u v +
     (p.guv : ℂ) * (PuOp bu α (PvOp bv α Ψ) u v + PvOp bv α (PuOp bu α Ψ) u v) +
     (p.gvv : ℂ) * PvOp bv α (PvOp bv α Ψ) u v)

/-- **Bulk-only `θ`-shifted electric-energy operator `T_α^bulk`:** shifts `P_u, P_v` by the bulk
magnetic variations `(b_u, b_v) = (2 c₀ u, κ u)` alone, omitting `δW_bdry`. -/
def bulkElectric (p : PlaneSpec) (α : ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  electricOp p (fun u _ => 2 * p.c0 * u) (fun u _ => p.kap * u) α Ψ u v

/-- The momentum shifts use the full derivatives `(∂_u W, ∂_v W) = (2 c₀ u + γ v, γ u)`.
On inputs `exp(i s W) f(u)` with `f` of class `C²`, `rephasedElectric_on_ker_eq_conj`
identifies this expression with `exp(i α W) T₀ exp(-i α W)`. -/
def rephasedElectric (p : PlaneSpec) (α : ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  electricOp p (fun u v => 2 * p.c0 * u + p.gam * v) (fun u _ => p.gam * u) α Ψ u v

theorem bulkElectric_zero_eq_rephasedElectric_zero (p : PlaneSpec) :
    bulkElectric p 0 = rephasedElectric p 0 := by
  have hPu (b : ℝ → ℝ → ℝ) : PuOp b 0 = PuOp (fun _ _ => 0) 0 := by
    funext Ψ x y; simp [PuOp]
  have hPv (b : ℝ → ℝ → ℝ) : PvOp b 0 = PvOp (fun _ _ => 0) 0 := by
    funext Ψ x y; simp [PvOp]
  funext Ψ u v
  unfold bulkElectric rephasedElectric electricOp
  rw [hPu (fun u _ => 2 * p.c0 * u), hPu (fun u v => 2 * p.c0 * u + p.gam * v),
    hPv (fun u _ => p.kap * u), hPv (fun u _ => p.gam * u)]

/-- When there is no boundary variation (`γ = 0` and `κ = 0`), `bulkElectric` and
`rephasedElectric` coincide identically for every `α : ℝ`. -/
theorem bulkElectric_eq_rephasedElectric_of_zero (p : PlaneSpec) (hgam : p.gam = 0) (hkap : p.kap = 0)
    (α : ℝ) : bulkElectric p α = rephasedElectric p α := by
  funext Ψ u v
  simp [bulkElectric, rephasedElectric, electricOp, PuOp, PvOp, hgam, hkap]

lemma hasDerivAt_W_u (p : PlaneSpec) (u v : ℝ) :
    HasDerivAt (fun x : ℝ => p.W x v) (2 * p.c0 * u + p.gam * v) u := by
  unfold PlaneSpec.W
  have h1 : HasDerivAt (fun x : ℝ => p.c0 * x ^ 2) (p.c0 * (2 * u)) u := by
    simpa using ((hasDerivAt_pow 2 u).const_mul p.c0)
  have h2 : HasDerivAt (fun x : ℝ => p.gam * x * v) (p.gam * v) u := by
    simpa using ((hasDerivAt_id u).const_mul p.gam).mul_const v
  convert h1.add h2 using 1; ring

lemma hasDerivAt_W_v (p : PlaneSpec) (u v : ℝ) :
    HasDerivAt (fun y : ℝ => p.W u y) (p.gam * u) v := by
  unfold PlaneSpec.W
  have h1 : HasDerivAt (fun _ : ℝ => p.c0 * u ^ 2) 0 v := hasDerivAt_const v _
  have h2 : HasDerivAt (fun y : ℝ => p.gam * u * y) (p.gam * u) v := by
    simpa using (hasDerivAt_id v).const_mul (p.gam * u)
  convert h1.add h2 using 1; ring

lemma PuOp_phase_mul (p : PlaneSpec) (s α : ℝ) {g : ℝ → ℝ → ℂ} {u v : ℝ}
    (hg : DifferentiableAt ℝ (fun x : ℝ => g x v) u) :
    PuOp (fun x _ => 2 * p.c0 * x) α (fun x y => phaseFactor s p.W x y * g x y) u v =
      phaseFactor s p.W u v *
        (-I * du g u v + ((2 * (s - α) * p.c0 * u + s * p.gam * v : ℝ) : ℂ) * g u v) := by
  have hdExp : HasDerivAt (fun x : ℝ => phaseFactor s p.W x v)
      (phaseFactor s p.W u v * (I * (s : ℂ) * ((2 * p.c0 * u + p.gam * v : ℝ) : ℂ))) u := by
    unfold phaseFactor
    have h1 := (hasDerivAt_W_u p u v).ofReal_comp.const_mul (I * (s : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hdu : du (fun x y => phaseFactor s p.W x y * g x y) u v =
      phaseFactor s p.W u v * (I * (s : ℂ) * ((2 * p.c0 * u + p.gam * v : ℝ) : ℂ)) * g u v +
        phaseFactor s p.W u v * du g u v := (hdExp.mul hg.hasDerivAt).deriv
  unfold PuOp
  rw [hdu]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -(phaseFactor s p.W u v * (s : ℂ) * (2 * (p.c0 : ℂ) * (u : ℂ) +
    (p.gam : ℂ) * (v : ℂ)) * g u v) * Complex.I_sq

lemma PvOp_phase_mul (p : PlaneSpec) (s α : ℝ) {g : ℝ → ℝ → ℂ} {u v : ℝ}
    (hg : DifferentiableAt ℝ (fun y : ℝ => g u y) v) :
    PvOp (fun x _ => p.kap * x) α (fun x y => phaseFactor s p.W x y * g x y) u v =
      phaseFactor s p.W u v *
        (-I * dv g u v + (((s * p.gam - α * p.kap) * u : ℝ) : ℂ) * g u v) := by
  have hdExp : HasDerivAt (fun y : ℝ => phaseFactor s p.W u y)
      (phaseFactor s p.W u v * (I * (s : ℂ) * ((p.gam * u : ℝ) : ℂ))) v := by
    unfold phaseFactor
    have h1 := (hasDerivAt_W_v p u v).ofReal_comp.const_mul (I * (s : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hdv : dv (fun x y => phaseFactor s p.W x y * g x y) u v =
      phaseFactor s p.W u v * (I * (s : ℂ) * ((p.gam * u : ℝ) : ℂ)) * g u v +
        phaseFactor s p.W u v * dv g u v := (hdExp.mul hg.hasDerivAt).deriv
  unfold PvOp
  rw [hdv]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]
  linear_combination -(phaseFactor s p.W u v * (s : ℂ) * (p.gam : ℂ) * (u : ℂ) * g u v) * Complex.I_sq

lemma PuOp_rephase_conj (p : PlaneSpec) (α : ℝ) {Ψ : ℝ → ℝ → ℂ} {u v : ℝ}
    (hΨ : DifferentiableAt ℝ (fun x : ℝ => Ψ x v) u) :
    PuOp (fun x y => 2 * p.c0 * x + p.gam * y) α Ψ u v =
      phaseFactor α p.W u v *
        PuOp (fun _ _ => 0) 0 (fun x y => phaseFactor (-α) p.W x y * Ψ x y) u v := by
  have hdExp : HasDerivAt (fun x : ℝ => phaseFactor (-α) p.W x v)
      (phaseFactor (-α) p.W u v * (I * ((-α : ℝ) : ℂ) * ((2 * p.c0 * u + p.gam * v : ℝ) : ℂ))) u := by
    unfold phaseFactor
    have h1 := (hasDerivAt_W_u p u v).ofReal_comp.const_mul (I * ((-α : ℝ) : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hdu : du (fun x y => phaseFactor (-α) p.W x y * Ψ x y) u v =
      phaseFactor (-α) p.W u v * (I * ((-α : ℝ) : ℂ) * ((2 * p.c0 * u + p.gam * v : ℝ) : ℂ)) * Ψ u v +
        phaseFactor (-α) p.W u v * du Ψ u v := (hdExp.mul hΨ.hasDerivAt).deriv
  unfold PuOp
  rw [hdu]
  have hcancel := phaseFactor_mul_neg α p.W u v
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_neg]
  calc -I * du Ψ u v - (α : ℂ) * ((2 * p.c0 * u + p.gam * v : ℝ) : ℂ) * Ψ u v
      = (phaseFactor α p.W u v * phaseFactor (-α) p.W u v) *
          (-I * du Ψ u v - (α : ℂ) * ((2 * p.c0 * u + p.gam * v : ℝ) : ℂ) * Ψ u v) := by
          rw [hcancel, one_mul]
    _ = _ := by
          linear_combination -(phaseFactor α p.W u v * phaseFactor (-α) p.W u v * (α : ℂ) *
            ((2 * p.c0 * u + p.gam * v : ℝ) : ℂ) * Ψ u v) * Complex.I_sq

lemma PvOp_rephase_conj (p : PlaneSpec) (α : ℝ) {Ψ : ℝ → ℝ → ℂ} {u v : ℝ}
    (hΨ : DifferentiableAt ℝ (fun y : ℝ => Ψ u y) v) :
    PvOp (fun x _ => p.gam * x) α Ψ u v =
      phaseFactor α p.W u v *
        PvOp (fun _ _ => 0) 0 (fun x y => phaseFactor (-α) p.W x y * Ψ x y) u v := by
  have hdExp : HasDerivAt (fun y : ℝ => phaseFactor (-α) p.W u y)
      (phaseFactor (-α) p.W u v * (I * ((-α : ℝ) : ℂ) * ((p.gam * u : ℝ) : ℂ))) v := by
    unfold phaseFactor
    have h1 := (hasDerivAt_W_v p u v).ofReal_comp.const_mul (I * ((-α : ℝ) : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp
  have hdv : dv (fun x y => phaseFactor (-α) p.W x y * Ψ x y) u v =
      phaseFactor (-α) p.W u v * (I * ((-α : ℝ) : ℂ) * ((p.gam * u : ℝ) : ℂ)) * Ψ u v +
        phaseFactor (-α) p.W u v * dv Ψ u v := (hdExp.mul hΨ.hasDerivAt).deriv
  unfold PvOp
  rw [hdv]
  have hcancel := phaseFactor_mul_neg α p.W u v
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.ofReal_neg]
  calc -I * dv Ψ u v - (α : ℂ) * ((p.gam * u : ℝ) : ℂ) * Ψ u v
      = (phaseFactor α p.W u v * phaseFactor (-α) p.W u v) *
          (-I * dv Ψ u v - (α : ℂ) * ((p.gam * u : ℝ) : ℂ) * Ψ u v) := by
          rw [hcancel, one_mul]
    _ = _ := by
          linear_combination -(phaseFactor α p.W u v * phaseFactor (-α) p.W u v * (α : ℂ) *
            ((p.gam * u : ℝ) : ℂ) * Ψ u v) * Complex.I_sq

/-- Explicit polynomial-in-`v` formula (times `exp(i s W)`) for `bulkElectric p α (e^{isW} f)`
with `C²` profile `f`. -/
lemma bulkElectric_on_ker_poly (p : PlaneSpec) (s α : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (u : ℝ) :
    ∃ A0 : ℂ, ∀ v : ℝ,
      bulkElectric p α (fun x y => phaseFactor s p.W x y * f x) u v =
        phaseFactor s p.W u v *
          (A0 +
            ((p.guu : ℂ) * (s : ℂ) * (p.gam : ℂ) *
                (-I * deriv f u + 2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
              (p.guv : ℂ) * (s : ℂ) * (p.gam : ℂ) *
                ((s : ℂ) * (p.gam : ℂ) - (α : ℂ) * (p.kap : ℂ)) * (u : ℂ) * f u) * (v : ℂ) +
            ((1 / 2 : ℂ) * (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ)) ^ 2 * f u) * (v : ℂ) ^ 2) := by
  let Ψ : ℝ → ℝ → ℂ := fun x y => phaseFactor s p.W x y * f x
  let Lu : ℝ → ℂ := fun x => -I * deriv f x + ((2 * (s - α) * p.c0 * x : ℝ) : ℂ) * f x
  let gPu : ℝ → ℝ → ℂ := fun x y => Lu x + ((s * p.gam * y : ℝ) : ℂ) * f x
  let gPv : ℝ → ℝ → ℂ := fun x _ => (((s * p.gam - α * p.kap) * x : ℝ) : ℂ) * f x
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hlin_c (c : ℝ) : Differentiable ℝ (fun x : ℝ => ((c * x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp ((differentiable_const c).mul differentiable_id)
  have hLu_diff : Differentiable ℝ Lu :=
    ((differentiable_const (-I)).mul hf2).add ((hlin_c (2 * (s - α) * p.c0)).mul hf1)
  have hPu_eq : PuOp (fun x _ => 2 * p.c0 * x) α Ψ =
      fun x y => phaseFactor s p.W x y * gPu x y := by
    funext x y
    have h := PuOp_phase_mul p s α (g := fun x' _ => f x') (u := x) (v := y) (hf1 x)
    rw [show du (fun x' _ => f x') x y = deriv f x from rfl] at h
    simpa [Ψ, gPu, Lu, Complex.ofReal_add, add_mul, add_assoc] using h
  have hPv_eq : PvOp (fun x _ => p.kap * x) α Ψ =
      fun x y => phaseFactor s p.W x y * gPv x y := by
    funext x y
    have h := PvOp_phase_mul p s α (g := fun x' _ => f x') (u := x) (v := y)
      (differentiableAt_const _)
    simpa [Ψ, gPv, dv, deriv_const, mul_zero, zero_add] using h
  have hPuPu (x y : ℝ) :
      PuOp (fun x' _ => 2 * p.c0 * x') α (PuOp (fun x' _ => 2 * p.c0 * x') α Ψ) x y =
        phaseFactor s p.W x y *
          ((-I * deriv Lu x + ((2 * (s - α) * p.c0 * x : ℝ) : ℂ) * Lu x) +
            2 * ((s * p.gam : ℝ) : ℂ) * (y : ℂ) * Lu x +
            ((s * p.gam : ℝ) : ℂ) ^ 2 * (y : ℂ) ^ 2 * f x) := by
    rw [hPu_eq]
    have hgPu_u : DifferentiableAt ℝ (fun x' : ℝ => gPu x' y) x :=
      (hLu_diff x).add ((differentiableAt_const _).mul (hf1 x))
    rw [PuOp_phase_mul p s α hgPu_u]
    have hdu_gPu : du gPu x y = deriv Lu x + ((s * p.gam * y : ℝ) : ℂ) * deriv f x := by
      unfold du gPu
      exact ((hLu_diff x).hasDerivAt.add ((hf1 x).hasDerivAt.const_mul _)).deriv
    rw [hdu_gPu]
    congr 1
    simp only [gPu, Lu, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ring
  have hPuPv (x y : ℝ) :
      PuOp (fun x' _ => 2 * p.c0 * x') α (PvOp (fun x' _ => p.kap * x') α Ψ) x y =
        phaseFactor s p.W x y *
          ((-I * deriv (fun x' : ℝ => gPv x' y) x +
              ((2 * (s - α) * p.c0 * x : ℝ) : ℂ) * gPv x y) +
            ((s * p.gam : ℝ) : ℂ) * (y : ℂ) * gPv x y) := by
    rw [hPv_eq]
    have hgPv_u : DifferentiableAt ℝ (fun x' : ℝ => gPv x' y) x :=
      ((hlin_c (s * p.gam - α * p.kap)) x).mul (hf1 x)
    rw [PuOp_phase_mul p s α hgPv_u]
    congr 1
    simp only [du, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  have hPvPu (x y : ℝ) :
      PvOp (fun x' _ => p.kap * x') α (PuOp (fun x' _ => 2 * p.c0 * x') α Ψ) x y =
        phaseFactor s p.W x y *
          ((-I * ((s * p.gam : ℝ) : ℂ) * f x +
              (((s * p.gam - α * p.kap) * x : ℝ) : ℂ) * Lu x) +
            ((s * p.gam : ℝ) : ℂ) * (y : ℂ) * gPv x y) := by
    rw [hPu_eq]
    have hgPu_v : HasDerivAt (fun y' : ℝ => gPu x y') (((s * p.gam : ℝ) : ℂ) * f x) y := by
      have h1 : HasDerivAt (fun y' : ℝ => ((s * p.gam * y' : ℝ) : ℂ))
          (((s * p.gam : ℝ) : ℂ)) y := by
        simpa [mul_comm] using ((hasDerivAt_id' y).const_mul (s * p.gam)).ofReal_comp
      simpa only [gPu, zero_add] using (hasDerivAt_const y (Lu x)).fun_add (h1.mul_const (f x))
    rw [PvOp_phase_mul p s α hgPu_v.differentiableAt]
    have hdv_gPu : dv gPu x y = ((s * p.gam : ℝ) : ℂ) * f x := hgPu_v.deriv
    rw [hdv_gPu]
    congr 1
    simp only [gPu, gPv, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  have hPvPv (x y : ℝ) :
      PvOp (fun x' _ => p.kap * x') α (PvOp (fun x' _ => p.kap * x') α Ψ) x y =
        phaseFactor s p.W x y * ((((s * p.gam - α * p.kap) * x : ℝ) : ℂ) * gPv x y) := by
    rw [hPv_eq]
    rw [PvOp_phase_mul p s α (differentiableAt_const _)]
    have hdv0 : dv gPv x y = 0 := deriv_const y _
    rw [hdv0, mul_zero, zero_add]
  refine ⟨(1 / 2 : ℂ) *
    ((p.guu : ℂ) * (-I * deriv Lu u + ((2 * (s - α) * p.c0 * u : ℝ) : ℂ) * Lu u) +
     (p.guv : ℂ) * ((-I * deriv (fun x' : ℝ => gPv x' 0) u +
         ((2 * (s - α) * p.c0 * u : ℝ) : ℂ) * gPv u 0) +
       (-I * ((s * p.gam : ℝ) : ℂ) * f u +
         (((s * p.gam - α * p.kap) * u : ℝ) : ℂ) * Lu u)) +
     (p.gvv : ℂ) * ((((s * p.gam - α * p.kap) * u : ℝ) : ℂ) * gPv u 0)), fun v => ?_⟩
  unfold bulkElectric electricOp
  rw [hPuPu u v, hPuPv u v, hPvPu u v, hPvPv u v]
  have hgPv_indep : gPv u v = gPv u 0 := rfl
  have hdgPv_indep : deriv (fun x' : ℝ => gPv x' v) u = deriv (fun x' : ℝ => gPv x' 0) u := rfl
  rw [hdgPv_indep, hgPv_indep]
  simp only [Lu, gPv, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- **Exact unitary conjugation identity on `ker G_s`:**
For any `C²` profile `f : ℝ → ℂ`,
`rephasedElectric p α (e^{isW} f) = e^{iαW} * bulkElectric p 0 (e^{i(s-α)W} f)`. -/
theorem rephasedElectric_on_ker_eq_conj (p : PlaneSpec) (s α : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (u v : ℝ) :
    rephasedElectric p α (fun x y => phaseFactor s p.W x y * f x) u v =
      phaseFactor α p.W u v *
        bulkElectric p 0 (fun x y => phaseFactor (s - α) p.W x y * f x) u v := by
  let Ψ : ℝ → ℝ → ℂ := fun x y => phaseFactor s p.W x y * f x
  let Φ : ℝ → ℝ → ℂ := fun x y => phaseFactor (s - α) p.W x y * f x
  have hΦeq : (fun x y => phaseFactor (-α) p.W x y * Ψ x y) = Φ := by
    funext x y
    simp only [Ψ, Φ, ← mul_assoc, phaseFactor_add]
    congr 2; ring
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hlin_c (c : ℝ) : Differentiable ℝ (fun x : ℝ => ((c * x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp ((differentiable_const c).mul differentiable_id)
  have hΨu (x y : ℝ) : DifferentiableAt ℝ (fun x' : ℝ => Ψ x' y) x := by
    have he : Differentiable ℝ (fun x' : ℝ => phaseFactor s p.W x' y) := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    exact (he x).mul (hf1 x)
  have hΨv (x y : ℝ) : DifferentiableAt ℝ (fun y' : ℝ => Ψ x y') y := by
    have he : Differentiable ℝ (fun y' : ℝ => phaseFactor s p.W x y') := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    exact (he y).mul (differentiableAt_const _)
  have hPu_eq : PuOp (fun x y => 2 * p.c0 * x + p.gam * y) α Ψ =
      fun x y => phaseFactor α p.W x y * PuOp (fun _ _ => 0) 0 Φ x y := by
    funext x y; rw [PuOp_rephase_conj p α (hΨu x y), hΦeq]
  have hPv_eq : PvOp (fun x _ => p.gam * x) α Ψ =
      fun x y => phaseFactor α p.W x y * PvOp (fun _ _ => 0) 0 Φ x y := by
    funext x y; rw [PvOp_rephase_conj p α (hΨv x y), hΦeq]
  have hPu0 : PuOp (fun x _ => 2 * p.c0 * x) 0 = PuOp (fun _ _ => 0) 0 := by
    funext F x' y'; simp [PuOp]
  have hPv0 : PvOp (fun x _ => p.kap * x) 0 = PvOp (fun _ _ => 0) 0 := by
    funext F x' y'; simp [PvOp]
  have hPuΦ (x y : ℝ) : PuOp (fun _ _ => 0) 0 Φ x y =
      phaseFactor (s - α) p.W x y *
        (-I * deriv f x + (((2 * (s - α) * p.c0 * x : ℝ) : ℂ) +
          (((s - α) * p.gam * y : ℝ) : ℂ)) * f x) := by
    have h0 := PuOp_phase_mul p (s - α) 0 (g := fun x' _ => f x') (u := x) (v := y) (hf1 x)
    rw [hPu0] at h0
    simpa [Φ, du, sub_zero, Complex.ofReal_add] using h0
  have hPvΦ (x y : ℝ) : PvOp (fun _ _ => 0) 0 Φ x y =
      phaseFactor (s - α) p.W x y * (((s - α) * p.gam * x : ℝ) : ℂ) * f x := by
    have h0 := PvOp_phase_mul p (s - α) 0 (g := fun x' _ => f x') (u := x) (v := y)
      (differentiableAt_const _)
    rw [hPv0] at h0
    simpa [Φ, dv, deriv_const, mul_zero, zero_add, sub_zero, mul_assoc] using h0
  have hd_Pu_u : DifferentiableAt ℝ (fun x : ℝ => PuOp (fun x' y' => 2 * p.c0 * x' + p.gam * y') α Ψ x v) u := by
    rw [hPu_eq]
    have h1 : Differentiable ℝ (fun x : ℝ => phaseFactor α p.W x v) := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    have h2 : Differentiable ℝ (fun x : ℝ => PuOp (fun _ _ => 0) 0 Φ x v) := by
      simp_rw [hPuΦ]
      have h3 : Differentiable ℝ (fun x : ℝ => phaseFactor (s - α) p.W x v) := by
        unfold phaseFactor PlaneSpec.W; fun_prop
      have h4 : Differentiable ℝ (fun x : ℝ =>
          -I * deriv f x + (((2 * (s - α) * p.c0 * x : ℝ) : ℂ) +
            (((s - α) * p.gam * v : ℝ) : ℂ)) * f x) :=
        ((differentiable_const (-I)).mul hf2).add
          (((hlin_c (2 * (s - α) * p.c0)).add (differentiable_const _)).mul hf1)
      exact h3.mul h4
    exact (h1 u).mul (h2 u)
  have hd_Pu_v : DifferentiableAt ℝ (fun y : ℝ => PuOp (fun x' y' => 2 * p.c0 * x' + p.gam * y') α Ψ u y) v := by
    rw [hPu_eq]
    have h1 : Differentiable ℝ (fun y : ℝ => phaseFactor α p.W u y) := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    have h2 : Differentiable ℝ (fun y : ℝ => PuOp (fun _ _ => 0) 0 Φ u y) := by
      simp_rw [hPuΦ]
      have h3 : Differentiable ℝ (fun y : ℝ => phaseFactor (s - α) p.W u y) := by
        unfold phaseFactor PlaneSpec.W; fun_prop
      have h4 : Differentiable ℝ (fun y : ℝ =>
          -I * deriv f u + (((2 * (s - α) * p.c0 * u : ℝ) : ℂ) +
            (((s - α) * p.gam * y : ℝ) : ℂ)) * f u) :=
        (differentiable_const _).add
          (((differentiable_const _).add (hlin_c ((s - α) * p.gam))).mul (differentiable_const _))
      exact h3.mul h4
    exact (h1 v).mul (h2 v)
  have hd_Pv_u : DifferentiableAt ℝ (fun x : ℝ => PvOp (fun x' _ => p.gam * x') α Ψ x v) u := by
    rw [hPv_eq]
    have h1 : Differentiable ℝ (fun x : ℝ => phaseFactor α p.W x v) := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    have h2 : Differentiable ℝ (fun x : ℝ => PvOp (fun _ _ => 0) 0 Φ x v) := by
      simp_rw [hPvΦ]
      have h3 : Differentiable ℝ (fun x : ℝ => phaseFactor (s - α) p.W x v) := by
        unfold phaseFactor PlaneSpec.W; fun_prop
      exact (h3.mul (hlin_c ((s - α) * p.gam))).mul hf1
    exact (h1 u).mul (h2 u)
  have hd_Pv_v : DifferentiableAt ℝ (fun y : ℝ => PvOp (fun x' _ => p.gam * x') α Ψ u y) v := by
    rw [hPv_eq]
    have h1 : Differentiable ℝ (fun y : ℝ => phaseFactor α p.W u y) := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    have h2 : Differentiable ℝ (fun y : ℝ => PvOp (fun _ _ => 0) 0 Φ u y) := by
      simp_rw [hPvΦ]
      have h3 : Differentiable ℝ (fun y : ℝ => phaseFactor (s - α) p.W u y) := by
        unfold phaseFactor PlaneSpec.W; fun_prop
      exact (h3.mul (differentiable_const _)).mul (differentiable_const _)
    exact (h1 v).mul (h2 v)
  have hcancel_fun (G : ℝ → ℝ → ℂ) :
      (fun x y => phaseFactor (-α) p.W x y * (phaseFactor α p.W x y * G x y)) = G := by
    funext x y
    rw [← mul_assoc, mul_comm (phaseFactor (-α) p.W x y), phaseFactor_mul_neg α p.W x y, one_mul]
  unfold rephasedElectric bulkElectric electricOp
  rw [PuOp_rephase_conj p α hd_Pu_u, PuOp_rephase_conj p α hd_Pv_u,
    PvOp_rephase_conj p α hd_Pu_v, PvOp_rephase_conj p α hd_Pv_v,
    hPu_eq, hPv_eq, hcancel_fun, hcancel_fun, hPu0, hPv0]
  ring

/-- **Exact action of `G_s ∘ T_α^bulk` on every `C²` profile `f(u)` in `ker G_s`:**
After factoring out `exp(i s W(u, v))`, the coefficient of `v` is `g^{uu} (s γ)² f(u)`,
independent of `α`. -/
theorem bulkElectric_constraint_on_ker (p : PlaneSpec) (s α : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (u v : ℝ) :
    conjConstraint s p.W (bulkElectric p α (fun x y => phaseFactor s p.W x y * f x)) u v =
      phaseFactor s p.W u v *
        ((p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ) *
            (-I * deriv f u + 2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
          ((s : ℂ) * (p.gam : ℂ)) ^ 2 * (v : ℂ) * f u) +
         (p.guv : ℂ) * (s : ℂ) * (p.gam : ℂ) *
          ((s : ℂ) * (p.gam : ℂ) - (α : ℂ) * (p.kap : ℂ)) * (u : ℂ) * f u) := by
  obtain ⟨A0, hBulk_eq⟩ := bulkElectric_on_ker_poly p s α hf u
  set B1 : ℂ :=
    (p.guu : ℂ) * (s : ℂ) * (p.gam : ℂ) *
      (-I * deriv f u + 2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
    (p.guv : ℂ) * (s : ℂ) * (p.gam : ℂ) *
      ((s : ℂ) * (p.gam : ℂ) - (α : ℂ) * (p.kap : ℂ)) * (u : ℂ) * f u
  set C2 : ℂ := (1 / 2 : ℂ) * (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ)) ^ 2 * f u
  have hWdiff : DifferentiableAt ℝ (fun y : ℝ => p.W u y) v := (hasDerivAt_W_v p u v).differentiableAt
  have hPoly : HasDerivAt (fun y : ℝ => A0 + B1 * (y : ℂ) + C2 * (y : ℂ) ^ 2)
      (B1 + 2 * C2 * (v : ℂ)) v := by
    have hr : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 v := by simpa using (hasDerivAt_id v).ofReal_comp
    have h1 := (hasDerivAt_const v A0).add (hr.const_mul B1)
    have h2 := (hr.pow 2).const_mul C2
    convert h1.add h2 using 1; ring
  have hBdiff : DifferentiableAt ℝ
      (fun y : ℝ => bulkElectric p α (fun x w => phaseFactor s p.W x w * f x) u y) v := by
    have he : DifferentiableAt ℝ (fun y : ℝ => phaseFactor s p.W u y) v := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    have heq : (fun y : ℝ => bulkElectric p α (fun x w => phaseFactor s p.W x w * f x) u y) =
        fun y : ℝ => phaseFactor s p.W u y * (A0 + B1 * (y : ℂ) + C2 * (y : ℂ) ^ 2) :=
      funext hBulk_eq
    rw [heq]
    exact he.mul hPoly.differentiableAt
  rw [conjConstraint_eq_conj s p.W _ u v hWdiff hBdiff]
  have hinner : (fun y : ℝ => phaseFactor (-s) p.W u y *
      bulkElectric p α (fun x w => phaseFactor s p.W x w * f x) u y) =
      fun y : ℝ => A0 + B1 * (y : ℂ) + C2 * (y : ℂ) ^ 2 := by
    funext y
    rw [hBulk_eq y, ← mul_assoc, mul_comm (phaseFactor (-s) p.W u y),
      phaseFactor_mul_neg s p.W u y, one_mul]
  change phaseFactor s p.W u v *
      deriv (fun y : ℝ => phaseFactor (-s) p.W u y *
        bulkElectric p α (fun x w => phaseFactor s p.W x w * f x) u y) v = _
  rw [hinner, hPoly.deriv]
  congr 1
  simp only [B1, C2]
  ring

/-- **Exact action of `G_s ∘ T̃_α` on every `C²` profile `f(u)` in `ker G_s`:**
After factoring out `exp(i s W(u, v))`, the coefficient of `v` is `g^{uu} ((s - α) γ)² f(u)`. -/
theorem rephasedElectric_constraint_on_ker (p : PlaneSpec) (s α : ℝ) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (u v : ℝ) :
    conjConstraint s p.W (rephasedElectric p α (fun x y => phaseFactor s p.W x y * f x)) u v =
      phaseFactor s p.W u v *
        ((p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ) *
            (-I * deriv f u + 2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
          (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * (v : ℂ) * f u) +
         (p.guv : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * (u : ℂ) * f u) := by
  obtain ⟨A0, hBulk_eq⟩ := bulkElectric_on_ker_poly p (s - α) 0 hf u
  set B1 : ℂ :=
    (p.guu : ℂ) * ((s - α : ℝ) : ℂ) * (p.gam : ℂ) *
      (-I * deriv f u + 2 * ((s - α - 0 : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
    (p.guv : ℂ) * ((s - α : ℝ) : ℂ) * (p.gam : ℂ) *
      (((s - α : ℝ) : ℂ) * (p.gam : ℂ) - (0 : ℝ) * (p.kap : ℂ)) * (u : ℂ) * f u
  set C2 : ℂ := (1 / 2 : ℂ) * (p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * f u
  have hReph_eq (y : ℝ) :
      rephasedElectric p α (fun x w => phaseFactor s p.W x w * f x) u y =
        phaseFactor s p.W u y * (A0 + B1 * (y : ℂ) + C2 * (y : ℂ) ^ 2) := by
    rw [rephasedElectric_on_ker_eq_conj p s α hf u y, hBulk_eq y, ← mul_assoc, phaseFactor_add]
    congr 2; ring
  have hWdiff : DifferentiableAt ℝ (fun y : ℝ => p.W u y) v := (hasDerivAt_W_v p u v).differentiableAt
  have hPoly : HasDerivAt (fun y : ℝ => A0 + B1 * (y : ℂ) + C2 * (y : ℂ) ^ 2)
      (B1 + 2 * C2 * (v : ℂ)) v := by
    have hr : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 v := by simpa using (hasDerivAt_id v).ofReal_comp
    have h1 := (hasDerivAt_const v A0).add (hr.const_mul B1)
    have h2 := (hr.pow 2).const_mul C2
    convert h1.add h2 using 1; ring
  have hRdiff : DifferentiableAt ℝ
      (fun y : ℝ => rephasedElectric p α (fun x w => phaseFactor s p.W x w * f x) u y) v := by
    have he : DifferentiableAt ℝ (fun y : ℝ => phaseFactor s p.W u y) v := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    have heq : (fun y : ℝ => rephasedElectric p α (fun x w => phaseFactor s p.W x w * f x) u y) =
        fun y : ℝ => phaseFactor s p.W u y * (A0 + B1 * (y : ℂ) + C2 * (y : ℂ) ^ 2) :=
      funext hReph_eq
    rw [heq]
    exact he.mul hPoly.differentiableAt
  rw [conjConstraint_eq_conj s p.W _ u v hWdiff hRdiff]
  have hinner : (fun y : ℝ => phaseFactor (-s) p.W u y *
      rephasedElectric p α (fun x w => phaseFactor s p.W x w * f x) u y) =
      fun y : ℝ => A0 + B1 * (y : ℂ) + C2 * (y : ℂ) ^ 2 := by
    funext y
    rw [hReph_eq y, ← mul_assoc, mul_comm (phaseFactor (-s) p.W u y),
      phaseFactor_mul_neg s p.W u y, one_mul]
  change phaseFactor s p.W u v *
      deriv (fun y : ℝ => phaseFactor (-s) p.W u y *
        rephasedElectric p α (fun x w => phaseFactor s p.W x w * f x) u y) v = _
  rw [hinner, hPoly.deriv]
  congr 1
  simp only [B1, C2, sub_zero, Complex.ofReal_zero, zero_mul]
  ring

/-- **Case `γ = 0` (boundary-vanishing or periodic generators on periodic fields):**
Both `rephasedElectric p α` and `bulkElectric p α` preserve `ker G_s` for **all** `s, α ∈ ℝ`,
and every `C²` profile `f(u)` survives. -/
theorem compatible_all_s_of_gamma_zero (p : PlaneSpec) (hgam : p.gam = 0) (s α : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (u v : ℝ) :
    conjConstraint s p.W (rephasedElectric p α (fun x y => phaseFactor s p.W x y * f x)) u v = 0 ∧
    conjConstraint s p.W (bulkElectric p α (fun x y => phaseFactor s p.W x y * f x)) u v = 0 := by
  rw [rephasedElectric_constraint_on_ker p s α hf u v,
    bulkElectric_constraint_on_ker p s α hf u v, hgam]
  simp

/-- **Total collapse for `rephasedElectric` when `s ≠ α` (general boundary-changing generator, `γ ≠ 0`):**
If `g^{uu} ≠ 0`, `γ ≠ 0`, and `s ≠ α`, ANY `C²` state `Ψ = e^{isW} f(u)` in `ker G_s` whose image
`T̃_α Ψ` also lies in `ker G_s` must vanish identically (`f ≡ 0`). -/
theorem rephasedElectric_collapse_of_ne (p : PlaneSpec) (hguu : p.guu ≠ 0) (hgam : p.gam ≠ 0)
    {s α : ℝ} (hne : s ≠ α) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hpres : ∀ u v, conjConstraint s p.W
      (rephasedElectric p α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) :
    ∀ u, f u = 0 := by
  intro u
  have h0 := hpres u 0
  have h1 := hpres u 1
  rw [rephasedElectric_constraint_on_ker p s α hf u 0] at h0
  rw [rephasedElectric_constraint_on_ker p s α hf u 1] at h1
  have h0' := (mul_eq_zero.mp h0).resolve_left (phaseFactor_ne_zero s p.W u 0)
  have h1' := (mul_eq_zero.mp h1).resolve_left (phaseFactor_ne_zero s p.W u 1)
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h0' h1'
  have hdiff : (p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * f u = 0 := by
    linear_combination h1' - h0'
  have hcoef : (p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 ≠ 0 := by
    refine mul_ne_zero (by exact_mod_cast hguu) (pow_ne_zero 2 (mul_ne_zero ?_ (by exact_mod_cast hgam)))
    exact_mod_cast sub_ne_zero.mpr hne
  exact (mul_eq_zero.mp hdiff).resolve_left hcoef

/-- **Preservation characterization for `rephasedElectric` when `g^{uu} ≠ 0` and `γ ≠ 0`:**
`T̃_α` preserves `ker G_s` on `C²` profiles `f(u)` **if and only if `s = α`**
(for `α = 0`: iff `s = 0`). -/
theorem rephasedElectric_preserves_ker_iff (p : PlaneSpec) (hguu : p.guu ≠ 0) (hgam : p.gam ≠ 0)
    (s α : ℝ) :
    (∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ u v,
      conjConstraint s p.W (rephasedElectric p α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) ↔
      s = α := by
  constructor
  · intro hall
    by_contra hne
    have h1 := rephasedElectric_collapse_of_ne p hguu hgam hne (f := fun _ => 1) contDiff_const
      (hall _ contDiff_const) 0
    exact one_ne_zero h1
  · rintro rfl f hf u v
    rw [rephasedElectric_constraint_on_ker p s s hf u v]
    simp

/-- **Total collapse for bulk-only `bulkElectric` when `s ≠ 0` (for ANY `α : ℝ`, including `s = α ≠ 0`!):**
Omitting `δW_bdry` from `T_α` mismatches `-i s Φ_Ω` in `G_s`: if `g^{uu} ≠ 0`, `γ ≠ 0`, and `s ≠ 0`,
ANY `C²` state `Ψ = e^{isW} f(u)` in `ker G_s` whose image `T_α^bulk Ψ` also lies in `ker G_s`
must vanish identically (`f ≡ 0`). -/
theorem bulkElectric_collapse_of_ne_zero (p : PlaneSpec) (hguu : p.guu ≠ 0) (hgam : p.gam ≠ 0)
    {s : ℝ} (hs : s ≠ 0) (α : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hpres : ∀ u v, conjConstraint s p.W
      (bulkElectric p α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) :
    ∀ u, f u = 0 := by
  intro u
  have h0 := hpres u 0
  have h1 := hpres u 1
  rw [bulkElectric_constraint_on_ker p s α hf u 0] at h0
  rw [bulkElectric_constraint_on_ker p s α hf u 1] at h1
  have h0' := (mul_eq_zero.mp h0).resolve_left (phaseFactor_ne_zero s p.W u 0)
  have h1' := (mul_eq_zero.mp h1).resolve_left (phaseFactor_ne_zero s p.W u 1)
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h0' h1'
  have hdiff : (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ)) ^ 2 * f u = 0 := by
    linear_combination h1' - h0'
  have hcoef : (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ)) ^ 2 ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hguu)
      (pow_ne_zero 2 (mul_ne_zero (by exact_mod_cast hs) (by exact_mod_cast hgam)))
  exact (mul_eq_zero.mp hdiff).resolve_left hcoef

/-- **Preservation characterization for bulk-only `bulkElectric` when `g^{uu} ≠ 0` and `γ ≠ 0`:**
For EVERY `α : ℝ`, `T_α^bulk` preserves `ker G_s` on `C²` profiles `f(u)` **if and only if `s = 0`**
(failing in particular at `s = α ≠ 0`). -/
theorem bulkElectric_preserves_ker_iff (p : PlaneSpec) (hguu : p.guu ≠ 0) (hgam : p.gam ≠ 0)
    (s α : ℝ) :
    (∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ u v,
      conjConstraint s p.W (bulkElectric p α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) ↔
      s = 0 := by
  constructor
  · intro hall
    by_contra hs
    have h1 := bulkElectric_collapse_of_ne_zero p hguu hgam hs α (f := fun _ => 1) contDiff_const
      (hall _ contDiff_const) 0
    exact one_ne_zero h1
  · rintro rfl f hf u v
    rw [bulkElectric_constraint_on_ker p 0 α hf u v]
    simp

/-! ### Polynomial functionals in `ker G_s` and 1D pure-gauge line classification -/

/-- Helper: `n`-th derivative of a polynomial of degree `< n` vanishes everywhere. -/
lemma iteratedDeriv_poly_eq_zero (n : ℕ) (a : ℕ → ℂ) (v : ℝ) :
    iteratedDeriv n (fun y : ℝ => ∑ k ∈ Finset.range n, a k * (y : ℂ) ^ k) v = 0 := by
  induction n generalizing a v with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun y : ℝ => ∑ k ∈ Finset.range (m + 1), a k * (y : ℂ) ^ k) =
        fun y : ℝ => ∑ k ∈ Finset.range m, ((k + 1 : ℂ) * a (k + 1)) * (y : ℂ) ^ k := by
      funext y
      have hterm (k : ℕ) : HasDerivAt (fun w : ℝ => a k * (w : ℂ) ^ k)
          (a k * ((k : ℂ) * (y : ℂ) ^ (k - 1))) y := by
        have hr : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 y := by simpa using (hasDerivAt_id y).ofReal_comp
        simpa using (hr.pow k).const_mul (a k)
      have hsum := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun k _ => hterm k)
      rw [hsum.deriv, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hderiv]
    exact ih _ v

/-- Helper: `n`-th derivative of `c * exp(k * y)` is `c * k^n * exp(k * y)`. -/
lemma iteratedDeriv_mul_cexp (n : ℕ) (c k : ℂ) (v : ℝ) :
    iteratedDeriv n (fun y : ℝ => c * Complex.exp (k * (y : ℂ))) v =
      c * k ^ n * Complex.exp (k * (v : ℂ)) := by
  induction n generalizing v with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv m (fun y : ℝ => c * Complex.exp (k * (y : ℂ))) =
        fun y : ℝ => c * k ^ m * Complex.exp (k * (y : ℂ)) := funext ih
    rw [heq]
    have hr : HasDerivAt (fun y : ℝ => k * (y : ℂ)) k v := by
      simpa using ((hasDerivAt_id v).ofReal_comp).const_mul k
    have h1 := (hr.cexp).const_mul (c * k ^ m)
    rw [h1.deriv]
    ring

/-- **Polynomial state-space collapse for `s ≠ 0` and `γ ≠ 0`:**
If `P(u, v) = ∑_{k < d} c_k(u) v^k` (with continuous coefficients `c_k`) lies in `ker G_s` on a
2D plane with `γ ≠ 0` and `s ≠ 0`, then `P(u, v) = 0` identically for all `u, v : ℝ`
(whereas for `s = 0`, `ker_conjConstraint_iff` shows every `v`-independent `f(u)` lies in `ker G_0`). -/
theorem poly_ker_conjConstraint_collapse (p : PlaneSpec) (hgam : p.gam ≠ 0)
    (s : ℝ) (hs : s ≠ 0) (d : ℕ) (c : ℕ → ℝ → ℂ) (hc : ∀ k, Continuous (c k))
    (hker : ∀ u v, conjConstraint s p.W
      (fun x y => ∑ k ∈ Finset.range d, c k x * (y : ℂ) ^ k) u v = 0) :
    ∀ u v : ℝ, (∑ k ∈ Finset.range d, c k u * (v : ℂ) ^ k) = 0 := by
  have hdiff (u : ℝ) : Differentiable ℝ (fun y : ℝ => ∑ k ∈ Finset.range d, c k u * (y : ℂ) ^ k) := by
    refine Differentiable.fun_sum fun k _ => (differentiable_const _).mul ?_
    exact (Complex.ofRealCLM.differentiable).pow k
  obtain ⟨f, hf⟩ := (ker_conjConstraint_iff p s hdiff).mp hker
  have hf_zero_ne : ∀ u : ℝ, u ≠ 0 → f u = 0 := by
    intro u hu
    have hfun : (fun y : ℝ => ∑ k ∈ Finset.range d, c k u * (y : ℂ) ^ k) =
        fun y : ℝ => (Complex.exp (I * (s : ℂ) * ((p.c0 * u ^ 2 : ℝ) : ℂ)) * f u) *
          Complex.exp ((I * (s : ℂ) * (p.gam : ℂ) * (u : ℂ)) * (y : ℂ)) := by
      funext y
      rw [hf u y, phaseFactor, PlaneSpec.W]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [mul_add, Complex.exp_add]
      ring_nf
    have hd_lhs := iteratedDeriv_poly_eq_zero d (fun k => c k u) 0
    rw [hfun, iteratedDeriv_mul_cexp] at hd_lhs
    have hne1 : Complex.exp (I * (s : ℂ) * ((p.c0 * u ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hne2 : (I * (s : ℂ) * (p.gam : ℂ) * (u : ℂ)) ^ d ≠ 0 :=
      pow_ne_zero d (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
        (by exact_mod_cast hs)) (by exact_mod_cast hgam)) (by exact_mod_cast hu))
    have hne3 : Complex.exp ((I * (s : ℂ) * (p.gam : ℂ) * (u : ℂ)) * ((0 : ℝ) : ℂ)) ≠ 0 :=
      Complex.exp_ne_zero _
    have h1 := (mul_eq_zero.mp hd_lhs).resolve_right hne3
    have h2 := (mul_eq_zero.mp h1).resolve_right hne2
    exact (mul_eq_zero.mp h2).resolve_left hne1
  have hP_ne (u v : ℝ) (hu : u ≠ 0) : (∑ k ∈ Finset.range d, c k u * (v : ℂ) ^ k) = 0 := by
    rw [hf u v, hf_zero_ne u hu, mul_zero]
  intro u v
  by_cases hu : u = 0
  · subst hu
    have hcont : Continuous (fun x : ℝ => ∑ k ∈ Finset.range d, c k x * (v : ℂ) ^ k) := by
      fun_prop
    have hlim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range d, c k (1 / ((n : ℝ) + 1)) * (v : ℂ) ^ k)
        atTop (𝓝 (∑ k ∈ Finset.range d, c k 0 * (v : ℂ) ^ k)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact (hcont.tendsto 0).comp h0
    have hzero : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range d, c k (1 / ((n : ℝ) + 1)) * (v : ℂ) ^ k)
        atTop (𝓝 0) := by
      have heq : (fun n : ℕ => ∑ k ∈ Finset.range d, c k (1 / ((n : ℝ) + 1)) * (v : ℂ) ^ k) =
          fun _ => 0 := funext fun n => hP_ne _ v (by positivity)
      rw [heq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzero
  · exact hP_ne u v hu

/-- **1D pure-gauge line classification (constant `Φ_Ω = γ₀ ≠ 0`, Example E):**
On a 1D pure-gauge line `W(v) = γ₀ v`:
1. The differentiable kernel of `G_s ψ = ψ' - i s γ₀ ψ` is the 1D complex line `{C exp(i s γ₀ v)}`
   (which reduces to constants `{C}` when `s = 0`).
2. Any constant-coefficient shifted kinetic operator `(-i d/dv - β)²/2` preserves `ker G_s` for
   **all** `s, β ∈ ℝ`.
3. For `s ≠ 0`, every polynomial `∑_{k < d} a_k v^k` in `ker G_s` vanishes identically. -/
theorem pure_gauge_line_classification {gam0 : ℝ} (hgam0 : gam0 ≠ 0) (s beta : ℝ) :
    (∀ ψ : ℝ → ℂ, Differentiable ℝ ψ →
      ((∀ v : ℝ, deriv ψ v - I * (s : ℂ) * (gam0 : ℂ) * ψ v = 0) ↔
        ∃ C : ℂ, ∀ v : ℝ, ψ v = C * Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (v : ℂ)))) ∧
    (∀ C : ℂ, let ψ : ℝ → ℂ := fun v : ℝ => C * Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (v : ℂ))
      let Tψ : ℝ → ℂ := lineHamiltonian 1 (fun _ => (beta : ℂ)) (fun _ => 0) ψ
      ∀ v : ℝ, deriv Tψ v - I * (s : ℂ) * (gam0 : ℂ) * Tψ v = 0) ∧
    (s ≠ 0 → ∀ (d : ℕ) (a : ℕ → ℂ),
      (∀ v : ℝ, deriv (fun y : ℝ => ∑ k ∈ Finset.range d, a k * (y : ℂ) ^ k) v -
        I * (s : ℂ) * (gam0 : ℂ) * (∑ k ∈ Finset.range d, a k * (v : ℂ) ^ k) = 0) →
      ∀ v : ℝ, (∑ k ∈ Finset.range d, a k * (v : ℂ) ^ k) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hψ
    constructor
    · intro hker
      refine ⟨ψ 0, fun v => ?_⟩
      let g : ℝ → ℂ := fun y : ℝ => Complex.exp (-I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ)) * ψ y
      have hg_diff : Differentiable ℝ g := by
        have he : Differentiable ℝ (fun y : ℝ => Complex.exp (-I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ))) := by
          have hr : Differentiable ℝ (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.differentiable
          fun_prop
        exact he.mul hψ
      have hg_deriv (y : ℝ) : deriv g y = 0 := by
        have hr : HasDerivAt (fun w : ℝ => -I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ))
            (-I * (s : ℂ) * (gam0 : ℂ)) y := by
          simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (-I * (s : ℂ) * (gam0 : ℂ))
        have hd := (hr.cexp.mul (hψ y).hasDerivAt).deriv
        change deriv g y = _ at hd
        rw [hd]
        linear_combination Complex.exp (-I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ)) * hker y
      have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv v 0
      simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
      have hmul := congrArg (Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (v : ℂ)) * ·) hconst
      rw [← mul_assoc, ← Complex.exp_add] at hmul
      have h0 : I * (s : ℂ) * (gam0 : ℂ) * (v : ℂ) + -I * (s : ℂ) * (gam0 : ℂ) * (v : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul, mul_comm] at hmul
      exact hmul
    · rintro ⟨C, hC⟩ v
      have heq : ψ = fun y : ℝ => C * Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ)) := funext hC
      rw [heq]
      have hr : HasDerivAt (fun w : ℝ => I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ))
          (I * (s : ℂ) * (gam0 : ℂ)) v := by
        simpa using ((hasDerivAt_id v).ofReal_comp).const_mul (I * (s : ℂ) * (gam0 : ℂ))
      rw [((hr.cexp).const_mul C).deriv]
      ring
  · intro C ψ Tψ v
    have hP (w : ℝ) : lineMomentum 1 (fun _ => (beta : ℂ)) ψ w =
        (((s * gam0 - beta : ℝ) : ℂ)) * ψ w := by
      unfold lineMomentum
      have hr : HasDerivAt (fun y : ℝ => I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ))
          (I * (s : ℂ) * (gam0 : ℂ)) w := by
        simpa using ((hasDerivAt_id w).ofReal_comp).const_mul (I * (s : ℂ) * (gam0 : ℂ))
      rw [((hr.cexp).const_mul C).deriv]
      simp only [ψ, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination -(C * (s : ℂ) * (gam0 : ℂ) *
        Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ))) * Complex.I_sq
    have hT (w : ℝ) : Tψ w =
        ((((s * gam0 - beta : ℝ) : ℂ) ^ 2 / 2) * C) *
          Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ)) := by
      dsimp only [Tψ]
      unfold lineHamiltonian
      rw [show lineMomentum 1 (fun _ => (beta : ℂ)) ψ =
          fun y : ℝ => (((s * gam0 - beta : ℝ) : ℂ)) * ψ y from funext hP]
      unfold lineMomentum
      have hr : HasDerivAt (fun y : ℝ => I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ))
          (I * (s : ℂ) * (gam0 : ℂ)) w := by
        simpa using ((hasDerivAt_id w).ofReal_comp).const_mul (I * (s : ℂ) * (gam0 : ℂ))
      have hd : deriv (fun y : ℝ => (((s * gam0 - beta : ℝ) : ℂ)) * ψ y) w =
          (((s * gam0 - beta : ℝ) : ℂ)) *
            (C * (Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ)) * (I * (s : ℂ) * (gam0 : ℂ)))) :=
        (((hr.cexp).const_mul C).const_mul (((s * gam0 - beta : ℝ) : ℂ))).deriv
      rw [hd]
      simp only [ψ, Complex.ofReal_one, zero_mul, add_zero, Complex.ofReal_sub, Complex.ofReal_mul]
      linear_combination -(((s : ℂ) * (gam0 : ℂ) - (beta : ℂ)) * C * (s : ℂ) * (gam0 : ℂ) *
        Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ)) / 2) * Complex.I_sq
    rw [show Tψ = fun w : ℝ => ((((s * gam0 - beta : ℝ) : ℂ) ^ 2 / 2) * C) *
        Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ)) from funext hT]
    have hr : HasDerivAt (fun y : ℝ => I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ))
        (I * (s : ℂ) * (gam0 : ℂ)) v := by
      simpa using ((hasDerivAt_id v).ofReal_comp).const_mul (I * (s : ℂ) * (gam0 : ℂ))
    rw [((hr.cexp).const_mul _).deriv]
    ring
  · intro hs d a hker v
    have hdiff : Differentiable ℝ (fun y : ℝ => ∑ k ∈ Finset.range d, a k * (y : ℂ) ^ k) :=
      Differentiable.fun_sum fun k _ => (differentiable_const _).mul ((Complex.ofRealCLM.differentiable).pow k)
    have hsol : ∃ C : ℂ, ∀ y : ℝ, (∑ k ∈ Finset.range d, a k * (y : ℂ) ^ k) =
        C * Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ)) := by
      refine ⟨∑ k ∈ Finset.range d, a k * ((0 : ℝ) : ℂ) ^ k, fun y => ?_⟩
      let g : ℝ → ℂ := fun w : ℝ => Complex.exp (-I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ)) *
        (∑ k ∈ Finset.range d, a k * (w : ℂ) ^ k)
      have hg_diff : Differentiable ℝ g := by
        have he : Differentiable ℝ (fun w : ℝ => Complex.exp (-I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ))) := by
          have hr : Differentiable ℝ (fun w : ℝ => (w : ℂ)) := Complex.ofRealCLM.differentiable
          fun_prop
        exact he.mul hdiff
      have hg_deriv (w : ℝ) : deriv g w = 0 := by
        have hr : HasDerivAt (fun x : ℝ => -I * (s : ℂ) * (gam0 : ℂ) * (x : ℂ))
            (-I * (s : ℂ) * (gam0 : ℂ)) w := by
          simpa using ((hasDerivAt_id w).ofReal_comp).const_mul (-I * (s : ℂ) * (gam0 : ℂ))
        have hd := (hr.cexp.mul (hdiff w).hasDerivAt).deriv
        change deriv g w = _ at hd
        rw [hd]
        linear_combination Complex.exp (-I * (s : ℂ) * (gam0 : ℂ) * (w : ℂ)) * hker w
      have hconst := is_const_of_deriv_eq_zero hg_diff hg_deriv y 0
      simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hconst
      have hmul := congrArg (Complex.exp (I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ)) * ·) hconst
      rw [← mul_assoc, ← Complex.exp_add] at hmul
      have h0 : I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ) + -I * (s : ℂ) * (gam0 : ℂ) * (y : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_mul, mul_comm] at hmul
      exact hmul
    obtain ⟨C, hC⟩ := hsol
    have hd_lhs := iteratedDeriv_poly_eq_zero d a 0
    rw [show (fun y : ℝ => ∑ k ∈ Finset.range d, a k * (y : ℂ) ^ k) =
        fun y : ℝ => C * Complex.exp ((I * (s : ℂ) * (gam0 : ℂ)) * (y : ℂ)) from funext hC,
      iteratedDeriv_mul_cexp] at hd_lhs
    have hne2 : (I * (s : ℂ) * (gam0 : ℂ)) ^ d ≠ 0 :=
      pow_ne_zero d (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hs))
        (by exact_mod_cast hgam0))
    have hne3 : Complex.exp ((I * (s : ℂ) * (gam0 : ℂ)) * ((0 : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hC0 : C = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hd_lhs).resolve_right hne3)).resolve_right hne2
    rw [hC v, hC0, zero_mul]

end ConstraintCompatibility

/-! ## Section 4: Concrete Hermitian torus-compatible `SU(2)` examples (Item 3) & flat-toron collapse -/

section ConcreteHermitianExamples

/-- Standard Hermitian traceless Pauli matrices `σ₁, σ₂, σ₃`. -/
def s1 : Mat := pauli 1 0 0
def s2 : Mat := pauli 0 1 0
def s3 : Mat := pauli 0 0 1

lemma s1_herm : s1ᴴ = s1 := by
  simpa [s1] using pauli_hermitian 1 0 0

lemma s2_herm : s2ᴴ = s2 := by
  simpa [s2] using pauli_hermitian 0 1 0

lemma s3_herm : s3ᴴ = s3 := by
  simpa [s3] using pauli_hermitian 0 0 1

lemma s1_trace : trace s1 = 0 := pauli_trace_zero 1 0 0
lemma s2_trace : trace s2 = 0 := pauli_trace_zero 0 1 0
lemma s3_trace : trace s3 = 0 := pauli_trace_zero 0 0 1

lemma s1_sq : s1 * s1 = 1 := by simpa [s1] using pauli_sq 1 0 0
lemma s2_sq : s2 * s2 = 1 := by simpa [s2] using pauli_sq 0 1 0
lemma s3_sq : s3 * s3 = 1 := by simpa [s3] using pauli_sq 0 0 1

lemma s1_mul_s2 : s1 * s2 = I • s3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2, s3, pauli]

lemma s2_mul_s1 : s2 * s1 = (-I) • s3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2, s3, pauli]

lemma s2_mul_s3 : s2 * s3 = I • s1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2, s3, pauli]

lemma s3_mul_s2 : s3 * s2 = (-I) • s1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2, s3, pauli]

lemma s3_mul_s1 : s3 * s1 = I • s2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2, s3, pauli]

lemma s1_mul_s3 : s1 * s3 = (-I) • s2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [s1, s2, s3, pauli]

lemma trace_s1_s1 : trace (s1 * s1) = 2 := by rw [s1_sq, trace_one]; norm_num
lemma trace_s2_s2 : trace (s2 * s2) = 2 := by rw [s2_sq, trace_one]; norm_num
lemma trace_s3_s3 : trace (s3 * s3) = 2 := by rw [s3_sq, trace_one]; norm_num
lemma trace_s1_s2 : trace (s1 * s2) = 0 := by rw [s1_mul_s2, Matrix.trace_smul, s3_trace, smul_zero]
lemma trace_s2_s1 : trace (s2 * s1) = 0 := by rw [s2_mul_s1, Matrix.trace_smul, s3_trace, smul_zero]
lemma trace_s2_s3 : trace (s2 * s3) = 0 := by rw [s2_mul_s3, Matrix.trace_smul, s1_trace, smul_zero]
lemma trace_s3_s2 : trace (s3 * s2) = 0 := by rw [s3_mul_s2, Matrix.trace_smul, s1_trace, smul_zero]
lemma trace_s3_s1 : trace (s3 * s1) = 0 := by rw [s3_mul_s1, Matrix.trace_smul, s2_trace, smul_zero]
lemma trace_s1_s3 : trace (s1 * s3) = 0 := by rw [s1_mul_s3, Matrix.trace_smul, s2_trace, smul_zero]

lemma hermitian_real_smul {r : ℝ} {M : Mat} (hM : Mᴴ = M) : ((r : ℂ) • M)ᴴ = (r : ℂ) • M := by
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM]

lemma abelian_s3_comm (a b : ℂ) : (a • s3) * (b • s3) - (b • s3) * (a • s3) = 0 := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a b, sub_self]

lemma abelian_s3_wedge (a b c : ℂ) :
    wedge (a • s3, b • s3, c • s3) (a • s3, b • s3, c • s3) = (0, 0, 0) := by
  simp only [wedge, abelian_s3_comm]

lemma contDiff_ofReal_smul_const {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (M : Mat) :
    ContDiff ℝ ∞ (fun x => (f x : ℂ) • M) :=
  (Complex.ofRealCLM.contDiff.comp hf).smul contDiff_const

lemma pd_smul_const_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space → ℝ} {x : Space} {j : Fin 3} {d : ℝ} (M : E)
    (hf : DifferentiableAt ℝ f x)
    (hl : HasDerivAt (fun s => f (Function.update x j s)) d (x j)) :
    pd j (fun y => (f y : ℂ) • M) x = (d : ℂ) • M := by
  have hfm : DifferentiableAt ℝ (fun y => (f y : ℂ) • M) x :=
    (Complex.ofRealCLM.differentiableAt.comp x hf).smul (differentiableAt_const M)
  refine pd_eq_of_line hfm ?_
  exact hl.ofReal_comp.smul_const M

lemma integral_sin_two_pi : ∫ x in (0 : ℝ)..1, Real.sin (2 * π * x) = 0 := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => -(Real.cos (2 * π * t)) / (2 * π)) (Real.sin (2 * π * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => 2 * π * t) (2 * π) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * π)
    have h2 : HasDerivAt (fun t => -(Real.cos (2 * π * t)) / (2 * π))
        (-(-Real.sin (2 * π * x) * (2 * π)) / (2 * π)) x :=
      h1.cos.neg.div_const (2 * π)
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hval : -(-Real.sin (2 * π * x) * (2 * π)) / (2 * π) = Real.sin (2 * π * x) := by
      field_simp [hpi]
    rwa [hval] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x => Real.sin (2 * π * x)).intervalIntegrable 0 1)]
  simp [Real.cos_two_pi]

lemma integral_cos_two_pi : ∫ x in (0 : ℝ)..1, Real.cos (2 * π * x) = 0 := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.sin (2 * π * t) / (2 * π)) (Real.cos (2 * π * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => 2 * π * t) (2 * π) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * π)
    have h2 : HasDerivAt (fun t => Real.sin (2 * π * t) / (2 * π))
        (Real.cos (2 * π * x) * (2 * π) / (2 * π)) x :=
      h1.sin.div_const (2 * π)
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hval : Real.cos (2 * π * x) * (2 * π) / (2 * π) = Real.cos (2 * π * x) := by
      field_simp [hpi]
    rwa [hval] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x => Real.cos (2 * π * x)).intervalIntegrable 0 1)]
  simp [Real.sin_two_pi]

lemma integral_cos_pi : ∫ x in (0 : ℝ)..1, Real.cos (π * x) = 0 := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.sin (π * t) / π) (Real.cos (π * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => π * t) π x := by
      simpa using (hasDerivAt_id' x).const_mul π
    have h2 : HasDerivAt (fun t => Real.sin (π * t) / π) (Real.cos (π * x) * π / π) x :=
      h1.sin.div_const π
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hval : Real.cos (π * x) * π / π = Real.cos (π * x) := by field_simp [hpi]
    rwa [hval] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x => Real.cos (π * x)).intervalIntegrable 0 1)]
  simp [Real.sin_pi]

lemma integral_cos_sq_two_pi : ∫ x in (0 : ℝ)..1, Real.cos (2 * π * x) ^ 2 = 1 / 2 := by
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => t / 2 + Real.sin (4 * π * t) / (8 * π))
        (Real.cos (2 * π * x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t => t / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
    have h2 : HasDerivAt (fun t => 4 * π * t) (4 * π) x := by
      simpa using (hasDerivAt_id' x).const_mul (4 * π)
    have h3 : HasDerivAt (fun t => Real.sin (4 * π * t) / (8 * π))
        (Real.cos (4 * π * x) * (4 * π) / (8 * π)) x := h2.sin.div_const (8 * π)
    have h4 := h1.fun_add h3
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hcos : Real.cos (4 * π * x) = 2 * Real.cos (2 * π * x) ^ 2 - 1 := by
      rw [show 4 * π * x = 2 * (2 * π * x) by ring, Real.cos_two_mul]
    have hval : 1 / 2 + Real.cos (4 * π * x) * (4 * π) / (8 * π) = Real.cos (2 * π * x) ^ 2 := by
      rw [hcos]; field_simp [hpi]; ring
    rwa [hval] at h4
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous fun x => Real.cos (2 * π * x) ^ 2).intervalIntegrable 0 1)]
  have h4 : Real.sin (4 * π) = 0 := by
    rw [show (4 * π : ℝ) = (4 : ℕ) * π by push_cast; ring, Real.sin_nat_mul_pi]
  simp [h4]

lemma integral_sin_sq_two_pi : ∫ x in (0 : ℝ)..1, Real.sin (2 * π * x) ^ 2 = 1 / 2 := by
  have h1 : ∀ x : ℝ, Real.sin (2 * π * x) ^ 2 = 1 - Real.cos (2 * π * x) ^ 2 := fun x => by
    linarith [Real.sin_sq_add_cos_sq (2 * π * x)]
  simp_rw [h1]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun x => Real.cos (2 * π * x) ^ 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_cos_sq_two_pi]
  norm_num

lemma integral_sin_sq_pi : ∫ x in (0 : ℝ)..1, Real.sin (π * x) ^ 2 = 1 / 2 := by
  have h := integral_two_t_sin_sq 1
  simp only [one_mul, mul_one, Real.sin_two_pi, zero_div, sub_zero] at h
  have h2 : ∫ x in (0 : ℝ)..1, 2 * Real.sin (π * x) ^ 2 =
      2 * ∫ x in (0 : ℝ)..1, Real.sin (π * x) ^ 2 := intervalIntegral.integral_const_mul 2 _
  linarith

lemma integral_cos_sq_pi : ∫ x in (0 : ℝ)..1, Real.cos (π * x) ^ 2 = 1 / 2 := by
  have h1 : ∀ x : ℝ, Real.cos (π * x) ^ 2 = 1 - Real.sin (π * x) ^ 2 := fun x => by
    linarith [Real.sin_sq_add_cos_sq (π * x)]
  simp_rw [h1]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun x => Real.sin (π * x) ^ 2).intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_sin_sq_pi]
  norm_num

lemma integral_sq_unit : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by
  rw [integral_pow]; norm_num

lemma integral_cube_prod (f0 f1 f2 : ℝ → ℝ) :
    ∫ x in Set.Icc (0 : Space) 1, (f0 (x 0) * f1 (x 1) * f2 (x 2)) =
      (∫ t in (0 : ℝ)..1, f0 t) * (∫ t in (0 : ℝ)..1, f1 t) * (∫ t in (0 : ℝ)..1, f2 t) := by
  let g : Fin 3 → ℝ → ℝ := ![f0, f1, f2]
  have hprod (x : Space) : f0 (x 0) * f1 (x 1) * f2 (x 2) = ∏ i, g i (x i) := by
    rw [Fin.prod_univ_three]; simp [g, mul_assoc]
  have hbox : Set.Icc (0 : Space) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [Set.pi_univ_Icc]; rfl
  simp_rw [hprod]
  rw [hbox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, Fin.prod_univ_three]
  have e (q : ℝ → ℝ) : ∫ t in Set.Icc (0 : ℝ) 1, q t = ∫ t in (0 : ℝ)..1, q t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp only [e, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_assoc]

lemma integral_cube_prod_complex (f0 f1 f2 : ℝ → ℝ) :
    ∫ x in Set.Icc (0 : Space) 1, (((f0 (x 0) * f1 (x 1) * f2 (x 2) : ℝ) : ℂ)) =
      (((∫ t in (0 : ℝ)..1, f0 t) * (∫ t in (0 : ℝ)..1, f1 t) * (∫ t in (0 : ℝ)..1, f2 t) : ℝ) : ℂ) := by
  rw [integral_complex_ofReal, integral_cube_prod]

lemma integral_square_prod (f0 f1 : ℝ → ℝ) :
    ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1, (f0 (y 0) * f1 (y 1)) =
      (∫ t in (0 : ℝ)..1, f0 t) * (∫ t in (0 : ℝ)..1, f1 t) := by
  let g : Fin 2 → ℝ → ℝ := ![f0, f1]
  have hprod (y : Fin 2 → ℝ) : f0 (y 0) * f1 (y 1) = ∏ i, g i (y i) := by
    rw [Fin.prod_univ_two]; simp [g]
  have hbox : Set.Icc (0 : Fin 2 → ℝ) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [Set.pi_univ_Icc]; rfl
  simp_rw [hprod]
  rw [hbox, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, Fin.prod_univ_two]
  have e (q : ℝ → ℝ) : ∫ t in Set.Icc (0 : ℝ) 1, q t = ∫ t in (0 : ℝ)..1, q t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  simp only [e, g, Matrix.cons_val_zero, Matrix.cons_val_one]

lemma integral_square_prod_complex (f0 f1 : ℝ → ℝ) :
    ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1, (((f0 (y 0) * f1 (y 1) : ℝ) : ℂ)) =
      (((∫ t in (0 : ℝ)..1, f0 t) * (∫ t in (0 : ℝ)..1, f1 t) : ℝ) : ℂ) := by
  rw [integral_complex_ofReal, integral_square_prod]

/-- Integrated trace pairing `∫_{[0,1]³} ∑_i tr(P_i Q_i)`. For square-integrable
Hermitian fields this agrees with the Frobenius `L²` pairing. The definition
uses no adjoint on general matrix fields. -/
def l2Inner (P Q : Fin 3 → Space → Mat) : ℂ :=
  ∫ x in Set.Icc (0 : Space) 1, pair (traceCLM 2) (val P x) (val Q x)

/-- Bulk magnetic first-variation pairing `(1 / (4 π²)) ∫_{[0,1]³} ∑_i tr(η_i B_i)`. -/
def bulkMagneticPairing (A η : Fin 3 → Space → Mat) : ℂ :=
  (∫ x in Set.Icc (0 : Space) 1,
    pair (traceCLM 2) (val η x) (val (magneticField (-I) A) x)) / (4 * (π : ℂ) ^ 2)

/-! ### Example A: Hermitian periodic potential `exA` (non-Abelian for `a₁ ≠ 0, a₂ ≠ 0`) with boundary-vanishing, periodic, and unrestricted generators -/

/-- Smooth Hermitian traceless periodic `SU(2)` potential on `[0, 1]³`
(non-Abelian for `a₁ ≠ 0, a₂ ≠ 0`): `A = (a₁ σ₁, a₂ σ₂, (a₃ + b sin(2π x₁)) σ₃)`. -/
def exA (a1 a2 a3 b : ℝ) : Fin 3 → Space → Mat
  | 0, _ => (a1 : ℂ) • s1
  | 1, _ => (a2 : ℂ) • s2
  | 2, x => ((a3 + b * Real.sin (2 * π * x 1) : ℝ) : ℂ) • s3

@[simp] lemma exA_zero (a1 a2 a3 b : ℝ) (x : Space) : exA a1 a2 a3 b 0 x = (a1 : ℂ) • s1 := rfl
@[simp] lemma exA_one (a1 a2 a3 b : ℝ) (x : Space) : exA a1 a2 a3 b 1 x = (a2 : ℂ) • s2 := rfl
@[simp] lemma exA_two (a1 a2 a3 b : ℝ) (x : Space) :
    exA a1 a2 a3 b 2 x = ((a3 + b * Real.sin (2 * π * x 1) : ℝ) : ℂ) • s3 := rfl

theorem exA_hermitian (a1 a2 a3 b : ℝ) (i : Fin 3) (x : Space) :
    (exA a1 a2 a3 b i x)ᴴ = exA a1 a2 a3 b i x := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, exA_zero, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, s1_herm]
  · simp only [Fin.mk_one, Fin.isValue, exA_one, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, s2_herm]
  · simp only [Fin.reduceFinMk, Fin.isValue, exA_two, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, s3_herm]

theorem exA_traceless (a1 a2 a3 b : ℝ) (i : Fin 3) (x : Space) :
    trace (exA a1 a2 a3 b i x) = 0 := by
  fin_cases i
  · simp [s1_trace]
  · simp [s2_trace]
  · simp [s3_trace]

theorem exA_contDiff (a1 a2 a3 b : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (exA a1 a2 a3 b i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · refine contDiff_ofReal_smul_const ?_ s3
    exact contDiff_const.add (contDiff_const.mul ((contDiff_const.mul (contDiff_coord 1)).sin))

theorem exA_periodic (a1 a2 a3 b : ℝ) (i : Fin 3) : Periodic3 (exA a1 a2 a3 b i) := by
  fin_cases i
  · intro j x; rfl
  · intro j x; rfl
  · intro j x
    simp only [Fin.reduceFinMk, Fin.isValue, exA_two]
    fin_cases j
    · simp
    · have h : 2 * π * (x 1 + 1) = 2 * π * x 1 + 2 * π := by ring
      simp [h, Real.sin_add_two_pi]
    · simp

theorem exA_nonAbelian {a1 a2 : ℝ} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (a3 b : ℝ) (x : Space) :
    exA a1 a2 a3 b 0 x * exA a1 a2 a3 b 1 x - exA a1 a2 a3 b 1 x * exA a1 a2 a3 b 0 x ≠ 0 := by
  simp only [exA_zero, exA_one, smul_mul_smul_comm, s1_mul_s2, s2_mul_s1]
  intro h
  have h00 := congrArg (fun M : Mat => M 0 0) h
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, s3, pauli,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, mul_one] at h00
  have hne : (a1 : ℂ) * (a2 : ℂ) * I - (a2 : ℂ) * (a1 : ℂ) * -I ≠ 0 := by
    have heq : (a1 : ℂ) * (a2 : ℂ) * I - (a2 : ℂ) * (a1 : ℂ) * -I =
        2 * I * (a1 : ℂ) * (a2 : ℂ) := by ring
    rw [heq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (by exact_mod_cast ha1)) (by exact_mod_cast ha2)
  exact hne h00

lemma exA_curl (a1 a2 a3 b : ℝ) (x : Space) :
    curl (exA a1 a2 a3 b) x = (((2 * π * b * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3, 0, 0) := by
  have h2eq : exA a1 a2 a3 b 2 = fun y => ((a3 + b * Real.sin (2 * π * y 1) : ℝ) : ℂ) • s3 := rfl
  have hf : DifferentiableAt ℝ (fun y : Space => a3 + b * Real.sin (2 * π * y 1)) x :=
    (contDiff_const.add (contDiff_const.mul
      ((contDiff_const.mul (contDiff_coord 1)).sin))).differentiable (by simp) x
  have h20 : pd 0 (exA a1 a2 a3 b 2) x = 0 := by
    rw [h2eq]
    have hl : HasDerivAt (fun s : ℝ => a3 + b * Real.sin (2 * π * (Function.update x 0 s) 1)) 0 (x 0) := by
      have heq : (fun s : ℝ => a3 + b * Real.sin (2 * π * (Function.update x 0 s) 1)) =
          fun _ => a3 + b * Real.sin (2 * π * x 1) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _
    rw [pd_smul_const_eq s3 hf hl]; simp
  have h21 : pd 1 (exA a1 a2 a3 b 2) x = ((2 * π * b * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3 := by
    rw [h2eq]
    have hl : HasDerivAt (fun s : ℝ => a3 + b * Real.sin (2 * π * (Function.update x 1 s) 1))
        (2 * π * b * Real.cos (2 * π * x 1)) (x 1) := by
      have heq : (fun s : ℝ => a3 + b * Real.sin (2 * π * (Function.update x 1 s) 1)) =
          fun s : ℝ => a3 + b * Real.sin (2 * π * s) := by funext s; simp
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) (x 1) := by
        simpa using (hasDerivAt_id' (x 1)).const_mul (2 * π)
      have hsum := (hasDerivAt_const (x 1) a3).fun_add (hlin.sin.const_mul b)
      have hval : 0 + b * (Real.cos (2 * π * x 1) * (2 * π)) = 2 * π * b * Real.cos (2 * π * x 1) := by ring
      rwa [hval] at hsum
    exact pd_smul_const_eq s3 hf hl
  have h01 : pd 1 (exA a1 a2 a3 b 0) x = 0 := pd_const 1 _ x
  have h02 : pd 2 (exA a1 a2 a3 b 0) x = 0 := pd_const 2 _ x
  have h10 : pd 0 (exA a1 a2 a3 b 1) x = 0 := pd_const 0 _ x
  have h12 : pd 2 (exA a1 a2 a3 b 1) x = 0 := pd_const 2 _ x
  simp [curl, h20, h21, h01, h02, h10, h12]

/-- Exact Chern–Simons functional of `exA`: `W[exA a₁ a₂ a₃ b] = a₁ a₂ a₃ / π²`. -/
theorem csFunctional_exA (a1 a2 a3 b : ℝ) :
    csFunctional (traceCLM 2) (exA a1 a2 a3 b) 0 1 = ((a1 * a2 * a3 / π ^ 2 : ℝ) : ℂ) := by
  have hpt (x : Space) :
      cs (traceCLM 2) (val (exA a1 a2 a3 b) x) (curl (exA a1 a2 a3 b) x) =
        ((8 * a1 * a2 * a3 + 8 * a1 * a2 * b * Real.sin (2 * π * x 1) : ℝ) : ℂ) := by
    have htr1 : trace (1 : Mat) = 2 := by rw [trace_one]; norm_num
    simp only [cs, pair, cube, wedge, val, exA_curl, exA_zero, exA_one, exA_two, traceCLM_apply,
      mul_zero, map_zero, add_zero, s1_mul_s3, s2_mul_s3, s3_mul_s2,
      s3_mul_s1, s1_mul_s2, s2_mul_s1, mul_sub, smul_mul_assoc, mul_smul_comm, s1_sq, s2_sq, s3_sq,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, s2_trace, htr1,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -(8 * (a1 : ℂ) * (a2 : ℂ) * ((a3 : ℂ) + (b : ℂ) *
      (Real.sin (2 * π * x 1) : ℂ))) * Complex.I_sq
  unfold csFunctional
  simp_rw [hpt]
  have hsplit (x : Space) :
      ((8 * a1 * a2 * a3 + 8 * a1 * a2 * b * Real.sin (2 * π * x 1) : ℝ) : ℂ) =
        ((8 * a1 * a2 * a3 : ℝ) : ℂ) +
          ((8 * a1 * a2 * b : ℝ) : ℂ) * (((1 * Real.sin (2 * π * x 1) * 1 : ℝ) : ℂ)) := by
    simp only [one_mul, mul_one, Complex.ofReal_add, Complex.ofReal_mul]
  simp_rw [hsplit]
  have hint1 : IntegrableOn (fun _ : Space => ((8 * a1 * a2 * a3 : ℝ) : ℂ)) (Set.Icc 0 1) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn (fun x : Space =>
      ((8 * a1 * a2 * b : ℝ) : ℂ) * (((1 * Real.sin (2 * π * x 1) * 1 : ℝ) : ℂ)))
      (Set.Icc 0 1) := by
    have hc : Continuous (fun x : Space =>
        ((8 * a1 * a2 * b : ℝ) : ℂ) * (((1 * Real.sin (2 * π * x 1) * 1 : ℝ) : ℂ))) := by
      have h1 : Continuous (fun x : Space => x 1) := continuous_apply 1
      fun_prop
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add hint1 hint2, integral_const_mul,
    integral_cube_prod_complex (fun _ => 1) (fun t => Real.sin (2 * π * t)) (fun _ => 1),
    integral_sin_two_pi]
  simp only [mul_zero, zero_mul, Complex.ofReal_zero, add_zero]
  have hconst : ∫ _ : Space in Set.Icc (0 : Space) 1, ((8 * a1 * a2 * a3 : ℝ) : ℂ) =
      ((8 * a1 * a2 * a3 : ℝ) : ℂ) := by
    have h1 := integral_cube_prod_complex (fun _ => 8 * a1 * a2 * a3) (fun _ => 1) (fun _ => 1)
    simpa [intervalIntegral.integral_const] using h1
  rw [hconst]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  field_simp [hπ]

/-- Boundary-vanishing Hermitian traceless generator `sin(π x₀) sin(π x₁) sin(π x₂) σ₃`. -/
def omegaVan (x : Space) : Mat :=
  ((Real.sin (π * x 0) * Real.sin (π * x 1) * Real.sin (π * x 2) : ℝ) : ℂ) • s3

/-- Periodic Hermitian traceless generator `cos(2π x₀) σ₃`. -/
def omegaPer (x : Space) : Mat :=
  ((Real.cos (2 * π * x 0) : ℝ) : ℂ) • s3

/-- Unrestricted boundary-changing Hermitian traceless generator
`x₀ (cos(2π x₁) σ₃ + c₀ σ₁)`. -/
def omegaNP (c0 : ℝ) (x : Space) : Mat :=
  ((x 0 * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3 + ((c0 * x 0 : ℝ) : ℂ) • s1

theorem omegaVan_hermitian (x : Space) : (omegaVan x)ᴴ = omegaVan x :=
  hermitian_real_smul s3_herm

theorem omegaVan_traceless (x : Space) : trace (omegaVan x) = 0 := by
  simp [omegaVan, s3_trace]

theorem omegaVan_contDiff : ContDiff ℝ ∞ omegaVan := by
  refine contDiff_ofReal_smul_const ?_ s3
  exact (((contDiff_const.mul (contDiff_coord 0)).sin).mul
    ((contDiff_const.mul (contDiff_coord 1)).sin)).mul
    ((contDiff_const.mul (contDiff_coord 2)).sin)

theorem omegaVan_boundary (i : Fin 3) (y : Fin 2 → ℝ) :
    omegaVan (i.insertNth (α := fun _ => ℝ) 0 y) = 0 ∧
    omegaVan (i.insertNth (α := fun _ => ℝ) 1 y) = 0 := by
  fin_cases i <;>
    simp [omegaVan, Fin.insertNth_apply_same, Real.sin_pi]

theorem omegaPer_contDiff : ContDiff ℝ ∞ omegaPer :=
  contDiff_ofReal_smul_const ((contDiff_const.mul (contDiff_coord 0)).cos) s3

theorem omegaPer_periodic : Periodic3 omegaPer := by
  intro j x
  fin_cases j
  · have h : 2 * π * (x 0 + 1) = 2 * π * x 0 + 2 * π := by ring
    simp [omegaPer, h, Real.cos_add_two_pi]
  · simp [omegaPer]
  · simp [omegaPer]

theorem omegaNP_hermitian (c0 : ℝ) (x : Space) : (omegaNP c0 x)ᴴ = omegaNP c0 x := by
  rw [omegaNP, Matrix.conjTranspose_add, hermitian_real_smul s3_herm, hermitian_real_smul s1_herm]

theorem omegaNP_traceless (c0 : ℝ) (x : Space) : trace (omegaNP c0 x) = 0 := by
  simp [omegaNP, Matrix.trace_add, s3_trace, s1_trace]

theorem omegaNP_contDiff (c0 : ℝ) : ContDiff ℝ ∞ (omegaNP c0) :=
  (contDiff_ofReal_smul_const
    ((contDiff_coord 0).mul ((contDiff_const.mul (contDiff_coord 1)).cos)) s3).add
    (contDiff_ofReal_smul_const (contDiff_const.mul (contDiff_coord 0)) s1)

theorem gaugeBoundaryVariation_exA_van (a1 a2 a3 b : ℝ) :
    gaugeBoundaryVariation (traceCLM 2) (exA a1 a2 a3 b) omegaVan = 0 :=
  gaugeBoundaryVariation_fixed (traceCLM 2) (exA a1 a2 a3 b)
    (omegaVan_contDiff.differentiable (by simp)) fun i x hx => by
      match i with
      | 0 =>
        rcases hx.2 with h | h
        · rw [omegaVan, h]; simp
        · rw [omegaVan, h]; simp [Real.sin_pi]
      | 1 =>
        rcases hx.2 with h | h
        · rw [omegaVan, h]; simp
        · rw [omegaVan, h]; simp [Real.sin_pi]
      | 2 =>
        rcases hx.2 with h | h
        · rw [omegaVan, h]; simp
        · rw [omegaVan, h]; simp [Real.sin_pi]

theorem gaugeBoundaryVariation_exA_per (a1 a2 a3 b : ℝ) :
    gaugeBoundaryVariation (traceCLM 2) (exA a1 a2 a3 b) omegaPer = 0 :=
  gaugeBoundaryVariation_periodic (traceCLM 2) (exA_periodic a1 a2 a3 b) omegaPer_periodic

/-- **Non-Abelian bulk vs. surface cancellation witness on `exA` with `omegaNP c₀`:**
1. Bulk magnetic flux term: `2 * faceFlux B (omegaNP c₀) = 4 π b + 8 c₀ a₂ a₃` (retains non-Abelian cubic-origin term `8 c₀ a₂ a₃`).
2. Total gauge boundary variation: `gaugeBoundaryVariation = 2 π b` (the `8 c₀ a₂ a₃` term cancels completely!).
3. Surface term `-outwardFlux (flux A (D omegaNP)) = -2 π b - 8 c₀ a₂ a₃`.
4. Exact Chern–Simons gauge derivative `gaugeBoundaryVariation / (8 π²) = b / (4 π)`. -/
theorem exA_omegaNP_split (a1 a2 a3 b c0 : ℝ) :
    2 * faceFlux (traceCLM 2) (magneticField (-I) (exA a1 a2 a3 b)) (omegaNP c0) =
      ((4 * π * b + 8 * c0 * a2 * a3 : ℝ) : ℂ) ∧
    gaugeBoundaryVariation (traceCLM 2) (exA a1 a2 a3 b) (omegaNP c0) =
      ((2 * π * b : ℝ) : ℂ) ∧
    -outwardFlux (fun i x => flux (traceCLM 2) (exA a1 a2 a3 b)
        (fun j => covD (-I) (exA a1 a2 a3 b) j (omegaNP c0)) x i) =
      ((-2 * π * b - 8 * c0 * a2 * a3 : ℝ) : ℂ) ∧
    gaugeBoundaryVariation (traceCLM 2) (exA a1 a2 a3 b) (omegaNP c0) / (8 * (π : ℂ) ^ 2) =
      ((b / (4 * π) : ℝ) : ℂ) := by
  have hB0 (x : Space) :
      magneticField (-I) (exA a1 a2 a3 b) 0 x =
        ((2 * π * b * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3 +
        ((2 * a2 * (a3 + b * Real.sin (2 * π * x 1)) : ℝ) : ℂ) • s1 := by
    have hc := congrArg Prod.fst (exA_curl a1 a2 a3 b x)
    simp only [curl] at hc
    simp only [magneticField, Matrix.cons_val_zero, curvatureComponent, linearCurvature]
    rw [hc]
    simp only [exA_one, exA_two, smul_mul_smul_comm, s2_mul_s3, s3_mul_s2, smul_smul, ← sub_smul]
    congr 2
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -(2 * (a2 : ℂ) * ((a3 : ℂ) + (b : ℂ) * (Real.sin (2 * π * x 1) : ℂ))) *
      Complex.I_sq
  have hB1 (x : Space) :
      magneticField (-I) (exA a1 a2 a3 b) 1 x =
        ((2 * a1 * (a3 + b * Real.sin (2 * π * x 1)) : ℝ) : ℂ) • s2 := by
    have hc := congrArg (fun p => p.2.1) (exA_curl a1 a2 a3 b x)
    simp only [curl] at hc
    simp only [magneticField, Matrix.cons_val_one, Matrix.cons_val_zero, curvatureComponent,
      linearCurvature]
    rw [hc, zero_add]
    simp only [exA_zero, exA_two, smul_mul_smul_comm, s3_mul_s1, s1_mul_s3, smul_smul, ← sub_smul]
    congr 1
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -(2 * (a1 : ℂ) * ((a3 : ℂ) + (b : ℂ) * (Real.sin (2 * π * x 1) : ℂ))) *
      Complex.I_sq
  have hB2 (x : Space) :
      magneticField (-I) (exA a1 a2 a3 b) 2 x = ((2 * a1 * a2 : ℝ) : ℂ) • s3 := by
    have hc := congrArg (fun p => p.2.2) (exA_curl a1 a2 a3 b x)
    simp only [curl] at hc
    simp only [magneticField, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      curvatureComponent, linearCurvature]
    rw [hc, zero_add]
    simp only [exA_zero, exA_one, smul_mul_smul_comm, s1_mul_s2, s2_mul_s1, smul_smul, ← sub_smul]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -(2 * (a1 : ℂ) * (a2 : ℂ)) * Complex.I_sq
  have hface : 2 * faceFlux (traceCLM 2) (magneticField (-I) (exA a1 a2 a3 b)) (omegaNP c0) =
      ((4 * π * b + 8 * c0 * a2 * a3 : ℝ) : ℂ) := by
    unfold faceFlux
    rw [Fin.sum_univ_three]
    have hf1 : (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          traceCLM 2 (magneticField (-I) (exA a1 a2 a3 b) 1 ((1 : Fin 3).insertNth 1 y) *
            omegaNP c0 ((1 : Fin 3).insertNth 1 y))) -
        (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          traceCLM 2 (magneticField (-I) (exA a1 a2 a3 b) 1 ((1 : Fin 3).insertNth 0 y) *
            omegaNP c0 ((1 : Fin 3).insertNth 0 y))) = 0 := by
      refine sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc fun y _ => ?_)
      simp only [hB1, omegaNP, Fin.insertNth_apply_same, Real.sin_two_pi, Real.sin_zero,
        Real.cos_two_pi, Real.cos_zero, mul_one, mul_zero]
      rfl
    have hf2 : (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          traceCLM 2 (magneticField (-I) (exA a1 a2 a3 b) 2 ((2 : Fin 3).insertNth 1 y) *
            omegaNP c0 ((2 : Fin 3).insertNth 1 y))) -
        (∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
          traceCLM 2 (magneticField (-I) (exA a1 a2 a3 b) 2 ((2 : Fin 3).insertNth 0 y) *
            omegaNP c0 ((2 : Fin 3).insertNth 0 y))) = 0 := by
      refine sub_eq_zero.mpr (setIntegral_congr_fun measurableSet_Icc fun y _ => ?_)
      simp only [hB2, omegaNP]
      rfl
    have hf0_bot : ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
        traceCLM 2 (magneticField (-I) (exA a1 a2 a3 b) 0 ((0 : Fin 3).insertNth 0 y) *
          omegaNP c0 ((0 : Fin 3).insertNth 0 y)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      simp [omegaNP, Fin.insertNth_apply_same]
    have hf0_top : ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1,
        traceCLM 2 (magneticField (-I) (exA a1 a2 a3 b) 0 ((0 : Fin 3).insertNth 1 y) *
          omegaNP c0 ((0 : Fin 3).insertNth 1 y)) =
        ((2 * π * b + 4 * c0 * a2 * a3 : ℝ) : ℂ) := by
      have hpt (y : Fin 2 → ℝ) :
          traceCLM 2 (magneticField (-I) (exA a1 a2 a3 b) 0 ((0 : Fin 3).insertNth 1 y) *
            omegaNP c0 ((0 : Fin 3).insertNth 1 y)) =
          ((4 * π * b : ℝ) : ℂ) * (((Real.cos (2 * π * y 0) ^ 2 * 1 : ℝ) : ℂ)) +
          (((4 * c0 * a2 * a3 : ℝ) : ℂ) * (((1 * 1 : ℝ) : ℂ)) +
            ((4 * c0 * a2 * b : ℝ) : ℂ) * (((Real.sin (2 * π * y 0) * 1 : ℝ) : ℂ))) := by
        simp only [hB0, omegaNP, traceCLM_apply, Fin.insertNth_apply_same]
        have hy1 : ((0 : Fin 3).insertNth (α := fun _ => ℝ) (1 : ℝ) y) 1 = y 0 := rfl
        rw [hy1]
        simp only [one_mul, mul_one, add_mul, mul_add, smul_mul_smul_comm, Matrix.trace_add,
          Matrix.trace_smul, smul_eq_mul, trace_s3_s3, trace_s3_s1, trace_s1_s3, trace_s1_s1,
          mul_zero, add_zero, zero_add]
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
          Complex.ofReal_ofNat]
        ring
      simp_rw [hpt]
      have hc1 : Continuous (fun y : Fin 2 → ℝ =>
          ((4 * π * b : ℝ) : ℂ) * (((Real.cos (2 * π * y 0) ^ 2 * 1 : ℝ) : ℂ))) := by
        have h0 : Continuous (fun y : Fin 2 → ℝ => y 0) := continuous_apply 0
        fun_prop
      have hc2 : Continuous (fun _ : Fin 2 → ℝ =>
          ((4 * c0 * a2 * a3 : ℝ) : ℂ) * (((1 * 1 : ℝ) : ℂ))) := continuous_const
      have hc3 : Continuous (fun y : Fin 2 → ℝ =>
          ((4 * c0 * a2 * b : ℝ) : ℂ) * (((Real.sin (2 * π * y 0) * 1 : ℝ) : ℂ))) := by
        have h0 : Continuous (fun y : Fin 2 → ℝ => y 0) := continuous_apply 0
        fun_prop
      have hc23 : Continuous (fun y : Fin 2 → ℝ =>
          ((4 * c0 * a2 * a3 : ℝ) : ℂ) * (((1 * 1 : ℝ) : ℂ)) +
            ((4 * c0 * a2 * b : ℝ) : ℂ) * (((Real.sin (2 * π * y 0) * 1 : ℝ) : ℂ))) :=
        hc2.add hc3
      rw [integral_add (hc1.continuousOn.integrableOn_compact isCompact_Icc)
          (hc23.continuousOn.integrableOn_compact isCompact_Icc),
        integral_add (hc2.continuousOn.integrableOn_compact isCompact_Icc)
          (hc3.continuousOn.integrableOn_compact isCompact_Icc),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_square_prod_complex (fun t => Real.cos (2 * π * t) ^ 2) (fun _ => 1),
        integral_square_prod_complex (fun _ => 1) (fun _ => 1),
        integral_square_prod_complex (fun t => Real.sin (2 * π * t)) (fun _ => 1),
        integral_cos_sq_two_pi, integral_sin_two_pi, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, mul_one, Complex.ofReal_zero, mul_zero, add_zero,
        Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      ring
    rw [hf1, hf2, hf0_top, hf0_bot]
    simp only [sub_zero, add_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hgbv : gaugeBoundaryVariation (traceCLM 2) (exA a1 a2 a3 b) (omegaNP c0) =
      ((2 * π * b : ℝ) : ℂ) := by
    rw [gaugeBoundaryVariation_eq_bulk_linear (traceCLM 2) (traceCLM_comm 2)
      (fun i => (exA_contDiff a1 a2 a3 b i).of_le (by exact WithTop.coe_le_coe.mpr le_top))
      ((omegaNP_contDiff c0).of_le (by exact WithTop.coe_le_coe.mpr le_top))]
    have hpd0 (x : Space) :
        pd 0 (omegaNP c0) x = ((Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3 + (c0 : ℂ) • s1 := by
      have hf1 : DifferentiableAt ℝ (fun y : Space => y 0 * Real.cos (2 * π * y 1)) x := by
        have hc : ContDiff ℝ ∞ (fun y : Space => y 0 * Real.cos (2 * π * y 1)) :=
          (contDiff_coord 0).mul ((contDiff_const.mul (contDiff_coord 1)).cos)
        exact hc.differentiable (by simp) x
      have hf2 : DifferentiableAt ℝ (fun y : Space => c0 * y 0) x := by
        have hc : ContDiff ℝ ∞ (fun y : Space => c0 * y 0) :=
          contDiff_const.mul (contDiff_coord 0)
        exact hc.differentiable (by simp) x
      have hdm1 : DifferentiableAt ℝ (fun y : Space => ((y 0 * Real.cos (2 * π * y 1) : ℝ) : ℂ) • s3) x :=
        (Complex.ofRealCLM.differentiableAt.comp x hf1).smul (differentiableAt_const s3)
      have hdm2 : DifferentiableAt ℝ (fun y : Space => ((c0 * y 0 : ℝ) : ℂ) • s1) x :=
        (Complex.ofRealCLM.differentiableAt.comp x hf2).smul (differentiableAt_const s1)
      change pd 0 (fun y => ((y 0 * Real.cos (2 * π * y 1) : ℝ) : ℂ) • s3 +
          ((c0 * y 0 : ℝ) : ℂ) • s1) x = _
      rw [pd_add hdm1 hdm2]
      have hl1 : HasDerivAt (fun s : ℝ => (Function.update x 0 s) 0 * Real.cos (2 * π * (Function.update x 0 s) 1))
          (Real.cos (2 * π * x 1)) (x 0) := by
        have heq : (fun s : ℝ => (Function.update x 0 s) 0 * Real.cos (2 * π * (Function.update x 0 s) 1)) =
            fun s : ℝ => s * Real.cos (2 * π * x 1) := by funext s; simp
        rw [heq]; simpa using (hasDerivAt_id' (x 0)).mul_const (Real.cos (2 * π * x 1))
      have hl2 : HasDerivAt (fun s : ℝ => c0 * (Function.update x 0 s) 0) c0 (x 0) := by
        have heq : (fun s : ℝ => c0 * (Function.update x 0 s) 0) = fun s : ℝ => c0 * s := by
          funext s; simp
        rw [heq]; simpa using (hasDerivAt_id' (x 0)).const_mul c0
      rw [pd_smul_const_eq s3 hf1 hl1, pd_smul_const_eq s1 hf2 hl2]
    have hpt (x : Space) :
        pair (traceCLM 2) (val (fun j => pd j (omegaNP c0)) x) (curl (exA a1 a2 a3 b) x) =
          ((4 * π * b : ℝ) : ℂ) * (((1 * Real.cos (2 * π * x 1) ^ 2 * 1 : ℝ) : ℂ)) := by
      simp only [pair, val, exA_curl, hpd0, traceCLM_apply, mul_zero, map_zero, add_zero,
        add_mul, smul_mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        trace_s3_s3, trace_s1_s3, one_mul, mul_one]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_cube_prod_complex (fun _ => 1) (fun t => Real.cos (2 * π * t) ^ 2) (fun _ => 1),
      integral_cos_sq_two_pi, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul, mul_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  refine ⟨hface, hgbv, ?_, ?_⟩
  · have hdef : gaugeBoundaryVariation (traceCLM 2) (exA a1 a2 a3 b) (omegaNP c0) =
        2 * faceFlux (traceCLM 2) (magneticField (-I) (exA a1 a2 a3 b)) (omegaNP c0) -
        outwardFlux (fun i x => flux (traceCLM 2) (exA a1 a2 a3 b)
          (fun j => covD (-I) (exA a1 a2 a3 b) j (omegaNP c0)) x i) := rfl
    rw [hgbv, hface] at hdef
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at hdef ⊢
    linear_combination -hdef
  · rw [hgbv]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hπ]
    ring

/-! ### Example B: Torus-periodic at `v = 0` with `W(u, v) = u v / (4 π)`, `c₀ = 0`, `γ = 1/(4π)`, `κ = 1/(2π)` -/

def e1B : Fin 3 → Space → Mat
  | 0, _ => 0
  | 1, _ => 0
  | 2, x => ((Real.sin (2 * π * x 1) : ℝ) : ℂ) • s3

def omegaB (x : Space) : Mat :=
  ((x 0 * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3

def e2B : Fin 3 → Space → Mat
  | 0, x => ((Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3
  | 1, x => ((-2 * π * x 0 * Real.sin (2 * π * x 1) : ℝ) : ℂ) • s3
  | 2, _ => 0

/-- 2D Hermitian `SU(2)` configuration plane `exB u v = u e₁B + v e₂B` (periodic on `v = 0`). -/
def exB (u v : ℝ) (i : Fin 3) (x : Space) : Mat :=
  (u : ℂ) • e1B i x + (v : ℂ) • e2B i x

@[simp] lemma e1B_zero (x : Space) : e1B 0 x = 0 := rfl
@[simp] lemma e1B_one (x : Space) : e1B 1 x = 0 := rfl
@[simp] lemma e1B_two (x : Space) : e1B 2 x = ((Real.sin (2 * π * x 1) : ℝ) : ℂ) • s3 := rfl
@[simp] lemma e2B_zero (x : Space) : e2B 0 x = ((Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3 := rfl
@[simp] lemma e2B_one (x : Space) :
    e2B 1 x = ((-2 * π * x 0 * Real.sin (2 * π * x 1) : ℝ) : ℂ) • s3 := rfl
@[simp] lemma e2B_two (x : Space) : e2B 2 x = 0 := rfl

def planeB : PlaneSpec where
  c0 := 0
  gam := 1 / (4 * π)
  kap := 1 / (2 * π)
  guu := 1
  guv := 0
  gvv := 1 / (1 + 4 * π ^ 2 / 3)

theorem exB_hermitian (u v : ℝ) (i : Fin 3) (x : Space) : (exB u v i x)ᴴ = exB u v i x := by
  match i with
  | 0 =>
    simp only [exB, e1B_zero, e2B_zero, smul_zero, zero_add, smul_smul, ← Complex.ofReal_mul]
    exact hermitian_real_smul s3_herm
  | 1 =>
    simp only [exB, e1B_one, e2B_one, smul_zero, zero_add, smul_smul, ← Complex.ofReal_mul]
    exact hermitian_real_smul s3_herm
  | 2 =>
    simp only [exB, e1B_two, e2B_two, smul_zero, add_zero, smul_smul, ← Complex.ofReal_mul]
    exact hermitian_real_smul s3_herm

theorem exB_traceless (u v : ℝ) (i : Fin 3) (x : Space) : trace (exB u v i x) = 0 := by
  match i with
  | 0 => simp [exB, s3_trace]
  | 1 => simp [exB, s3_trace]
  | 2 => simp [exB, s3_trace]

theorem exB_periodic_zero (u : ℝ) (i : Fin 3) : Periodic3 (exB u 0 i) := by
  match i with
  | 0 => intro j x; simp [exB]
  | 1 => intro j x; simp [exB]
  | 2 =>
    intro j x
    simp only [exB, e1B_two, e2B_two, smul_zero, add_zero]
    match j with
    | 0 => simp
    | 1 =>
      have h : 2 * π * (x 1 + 1) = 2 * π * x 1 + 2 * π := by ring
      simp [h, Real.sin_add_two_pi]
    | 2 => simp

theorem e2B_eq_covD_omegaB (u v : ℝ) (j : Fin 3) (x : Space) :
    covD (-I) (exB u v) j omegaB x = e2B j x := by
  have hf : DifferentiableAt ℝ (fun y : Space => y 0 * Real.cos (2 * π * y 1)) x := by
    have hc : ContDiff ℝ ∞ (fun y : Space => y 0 * Real.cos (2 * π * y 1)) :=
      (contDiff_coord 0).mul ((contDiff_const.mul (contDiff_coord 1)).cos)
    exact hc.differentiable (by simp) x
  have hcomm : exB u v j x * omegaB x - omegaB x * exB u v j x = 0 := by
    match j with
    | 0 =>
      simp only [exB, e1B_zero, e2B_zero, smul_zero, zero_add, omegaB, smul_smul]
      exact abelian_s3_comm _ _
    | 1 =>
      simp only [exB, e1B_one, e2B_one, smul_zero, zero_add, omegaB, smul_smul]
      exact abelian_s3_comm _ _
    | 2 =>
      simp only [exB, e1B_two, e2B_two, smul_zero, add_zero, omegaB, smul_smul]
      exact abelian_s3_comm _ _
  rw [covD, hcomm, smul_zero, add_zero]
  match j with
  | 0 =>
    have hl : HasDerivAt (fun s : ℝ => (Function.update x 0 s) 0 * Real.cos (2 * π * (Function.update x 0 s) 1))
        (Real.cos (2 * π * x 1)) (x 0) := by
      have heq : (fun s : ℝ => (Function.update x 0 s) 0 * Real.cos (2 * π * (Function.update x 0 s) 1)) =
          fun s : ℝ => s * Real.cos (2 * π * x 1) := by funext s; simp
      rw [heq]; simpa using (hasDerivAt_id' (x 0)).mul_const (Real.cos (2 * π * x 1))
    exact pd_smul_const_eq s3 hf hl
  | 1 =>
    have hl : HasDerivAt (fun s : ℝ => (Function.update x 1 s) 0 * Real.cos (2 * π * (Function.update x 1 s) 1))
        (-2 * π * x 0 * Real.sin (2 * π * x 1)) (x 1) := by
      have heq : (fun s : ℝ => (Function.update x 1 s) 0 * Real.cos (2 * π * (Function.update x 1 s) 1)) =
          fun s : ℝ => x 0 * Real.cos (2 * π * s) := by funext s; simp
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) (x 1) := by
        simpa using (hasDerivAt_id' (x 1)).const_mul (2 * π)
      have h1 := hlin.cos.const_mul (x 0)
      have hval : x 0 * (-Real.sin (2 * π * x 1) * (2 * π)) = -2 * π * x 0 * Real.sin (2 * π * x 1) := by ring
      rwa [hval] at h1
    exact pd_smul_const_eq s3 hf hl
  | 2 =>
    have hl : HasDerivAt (fun s : ℝ => (Function.update x 2 s) 0 * Real.cos (2 * π * (Function.update x 2 s) 1))
        0 (x 2) := by
      have heq : (fun s : ℝ => (Function.update x 2 s) 0 * Real.cos (2 * π * (Function.update x 2 s) 1)) =
          fun _ => x 0 * Real.cos (2 * π * x 1) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _
    change pd 2 (fun y => ((y 0 * Real.cos (2 * π * y 1) : ℝ) : ℂ) • s3) x = 0
    rw [pd_smul_const_eq s3 hf hl]; simp

lemma exB_curl (u v : ℝ) (x : Space) :
    curl (exB u v) x = (((2 * π * u * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3, 0, 0) := by
  have heq0 : exB u v 0 = fun y => ((v * Real.cos (2 * π * y 1) : ℝ) : ℂ) • s3 := by
    funext y; simp [exB, smul_smul, Complex.ofReal_mul]
  have heq1 : exB u v 1 = fun y => ((v * (-2 * π * y 0 * Real.sin (2 * π * y 1)) : ℝ) : ℂ) • s3 := by
    funext y; simp [exB, smul_smul, Complex.ofReal_mul]
  have heq2 : exB u v 2 = fun y => ((u * Real.sin (2 * π * y 1) : ℝ) : ℂ) • s3 := by
    funext y; simp [exB, smul_smul, Complex.ofReal_mul]
  have hf0 : DifferentiableAt ℝ (fun y : Space => v * Real.cos (2 * π * y 1)) x :=
    (contDiff_const.mul ((contDiff_const.mul (contDiff_coord 1)).cos)).differentiable (by simp) x
  have hf1 : DifferentiableAt ℝ (fun y : Space => v * (-2 * π * y 0 * Real.sin (2 * π * y 1))) x :=
    (contDiff_const.mul (((contDiff_const.mul (contDiff_coord 0)).mul
      ((contDiff_const.mul (contDiff_coord 1)).sin)))).differentiable (by simp) x
  have hf2 : DifferentiableAt ℝ (fun y : Space => u * Real.sin (2 * π * y 1)) x :=
    (contDiff_const.mul ((contDiff_const.mul (contDiff_coord 1)).sin)).differentiable (by simp) x
  have h12 : pd 1 (exB u v 2) x = ((2 * π * u * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3 := by
    rw [heq2]; refine pd_smul_const_eq s3 hf2 ?_
    have heq : (fun s : ℝ => u * Real.sin (2 * π * (Function.update x 1 s) 1)) =
        fun s : ℝ => u * Real.sin (2 * π * s) := by funext s; simp
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) (x 1) := by
      simpa using (hasDerivAt_id' (x 1)).const_mul (2 * π)
    have h1 := hlin.sin.const_mul u
    have hval : u * (Real.cos (2 * π * x 1) * (2 * π)) = 2 * π * u * Real.cos (2 * π * x 1) := by ring
    rwa [hval] at h1
  have h21 : pd 2 (exB u v 1) x = 0 := by
    rw [heq1, pd_smul_const_eq s3 hf1 (by
      have heq : (fun s : ℝ => v * (-2 * π * (Function.update x 2 s) 0 * Real.sin (2 * π * (Function.update x 2 s) 1))) =
          fun _ => v * (-2 * π * x 0 * Real.sin (2 * π * x 1)) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _)]
    simp
  have h20 : pd 2 (exB u v 0) x = 0 := by
    rw [heq0, pd_smul_const_eq s3 hf0 (by
      have heq : (fun s : ℝ => v * Real.cos (2 * π * (Function.update x 2 s) 1)) =
          fun _ => v * Real.cos (2 * π * x 1) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _)]
    simp
  have h02 : pd 0 (exB u v 2) x = 0 := by
    rw [heq2, pd_smul_const_eq s3 hf2 (by
      have heq : (fun s : ℝ => u * Real.sin (2 * π * (Function.update x 0 s) 1)) =
          fun _ => u * Real.sin (2 * π * x 1) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _)]
    simp
  have h01 : pd 0 (exB u v 1) x = ((-2 * π * v * Real.sin (2 * π * x 1) : ℝ) : ℂ) • s3 := by
    rw [heq1]; refine pd_smul_const_eq s3 hf1 ?_
    have heq : (fun s : ℝ => v * (-2 * π * (Function.update x 0 s) 0 * Real.sin (2 * π * (Function.update x 0 s) 1))) =
        fun s : ℝ => (-2 * π * v * Real.sin (2 * π * x 1)) * s := by funext s; simp; ring
    rw [heq]; simpa using (hasDerivAt_id' (x 0)).const_mul (-2 * π * v * Real.sin (2 * π * x 1))
  have h10 : pd 1 (exB u v 0) x = ((-2 * π * v * Real.sin (2 * π * x 1) : ℝ) : ℂ) • s3 := by
    rw [heq0]; refine pd_smul_const_eq s3 hf0 ?_
    have heq : (fun s : ℝ => v * Real.cos (2 * π * (Function.update x 1 s) 1)) =
        fun s : ℝ => v * Real.cos (2 * π * s) := by funext s; simp
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) (x 1) := by
      simpa using (hasDerivAt_id' (x 1)).const_mul (2 * π)
    have h1 := hlin.cos.const_mul v
    have hval : v * (-Real.sin (2 * π * x 1) * (2 * π)) = -2 * π * v * Real.sin (2 * π * x 1) := by ring
    rwa [hval] at h1
  simp [curl, h12, h21, h20, h02, h01, h10]

theorem l2Inner_exB :
    l2Inner e1B e1B = 1 ∧ l2Inner e1B e2B = 0 ∧
    l2Inner e2B e2B = ((1 + 4 * π ^ 2 / 3 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold l2Inner
    have hpt (x : Space) : pair (traceCLM 2) (val e1B x) (val e1B x) =
        (2 : ℂ) * (((1 * Real.sin (2 * π * x 1) ^ 2 * 1 : ℝ) : ℂ)) := by
      simp only [pair, val, e1B_zero, e1B_one, e1B_two, traceCLM_apply, mul_zero, map_zero,
        zero_add, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_s3_s3, one_mul, mul_one,
        Complex.ofReal_pow]
      ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_cube_prod_complex (fun _ => 1) (fun t => Real.sin (2 * π * t) ^ 2) (fun _ => 1),
      integral_sin_sq_two_pi, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul, mul_one, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  · unfold l2Inner
    refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
    simp [pair, val, e1B_zero, e1B_one, e1B_two, e2B_zero, e2B_one, e2B_two]
  · unfold l2Inner
    have hpt (x : Space) : pair (traceCLM 2) (val e2B x) (val e2B x) =
        (2 : ℂ) * (((1 * Real.cos (2 * π * x 1) ^ 2 * 1 : ℝ) : ℂ)) +
        ((8 * π ^ 2 : ℝ) : ℂ) * (((x 0 ^ 2 * Real.sin (2 * π * x 1) ^ 2 * 1 : ℝ) : ℂ)) := by
      simp only [pair, val, e2B_zero, e2B_one, e2B_two, traceCLM_apply, mul_zero, map_zero,
        add_zero, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_s3_s3, one_mul, mul_one]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    have hc1 : Continuous (fun x : Space =>
        (2 : ℂ) * (((1 * Real.cos (2 * π * x 1) ^ 2 * 1 : ℝ) : ℂ))) := by
      have h1 : Continuous (fun x : Space => x 1) := continuous_apply 1
      fun_prop
    have hc2 : Continuous (fun x : Space =>
        ((8 * π ^ 2 : ℝ) : ℂ) * (((x 0 ^ 2 * Real.sin (2 * π * x 1) ^ 2 * 1 : ℝ) : ℂ))) := by
      have h0 : Continuous (fun x : Space => x 0) := continuous_apply 0
      have h1 : Continuous (fun x : Space => x 1) := continuous_apply 1
      fun_prop
    rw [integral_add (hc1.continuousOn.integrableOn_compact isCompact_Icc)
        (hc2.continuousOn.integrableOn_compact isCompact_Icc),
      integral_const_mul, integral_const_mul,
      integral_cube_prod_complex (fun _ => 1) (fun t => Real.cos (2 * π * t) ^ 2) (fun _ => 1),
      integral_cube_prod_complex (fun t => t ^ 2) (fun t => Real.sin (2 * π * t) ^ 2) (fun _ => 1),
      integral_cos_sq_two_pi, integral_sin_sq_two_pi,
      integral_sq_unit, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul, mul_one, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring

/-- Exact Chern–Simons functional and bulk magnetic pairings on `exB u v`:
`W[exB u v] = u v / (4 π) = planeB.W u v`, `b_u = 0`, and `b_v = u / (2 π) = planeB.kap * u`. -/
theorem csFunctional_and_bulk_exB (u v : ℝ) :
    csFunctional (traceCLM 2) (exB u v) 0 1 = ((planeB.W u v : ℝ) : ℂ) ∧
    bulkMagneticPairing (exB u v) e1B = 0 ∧
    bulkMagneticPairing (exB u v) e2B = ((u / (2 * π) : ℝ) : ℂ) := by
  have hB (x : Space) :
      magneticField (-I) (exB u v) 0 x = ((2 * π * u * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3 ∧
      magneticField (-I) (exB u v) 1 x = 0 ∧
      magneticField (-I) (exB u v) 2 x = 0 := by
    have hc := exB_curl u v x
    have h0 := congrArg Prod.fst hc
    have h1 := congrArg (fun p => p.2.1) hc
    have h2 := congrArg (fun p => p.2.2) hc
    simp only [curl] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · simp only [magneticField, Matrix.cons_val_zero, curvatureComponent, linearCurvature]; rw [h0]
      simp only [exB, e1B_one, e1B_two, e2B_one, e2B_two, smul_zero, zero_add, add_zero, smul_smul,
        abelian_s3_comm, smul_zero, add_zero]
    · simp only [magneticField, Matrix.cons_val_one, Matrix.cons_val_zero, curvatureComponent,
        linearCurvature]; rw [h1]
      simp only [exB, e1B_zero, e1B_two, e2B_zero, e2B_two, smul_zero, zero_add, add_zero, smul_smul,
        abelian_s3_comm, smul_zero, add_zero]
    · simp only [magneticField, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        curvatureComponent, linearCurvature]; rw [h2]
      simp only [exB, e1B_zero, e1B_one, e2B_zero, e2B_one, smul_zero, zero_add, smul_smul,
        abelian_s3_comm, smul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold csFunctional
    have hpt (x : Space) : cs (traceCLM 2) (val (exB u v) x) (curl (exB u v) x) =
        ((4 * π * u * v : ℝ) : ℂ) * (((1 * Real.cos (2 * π * x 1) ^ 2 * 1 : ℝ) : ℂ)) := by
      have hcube : cube (traceCLM 2) (val (exB u v) x) = 0 := by
        have hval : val (exB u v) x =
            (((v * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3,
             ((v * (-2 * π * x 0 * Real.sin (2 * π * x 1)) : ℝ) : ℂ) • s3,
             ((u * Real.sin (2 * π * x 1) : ℝ) : ℂ) • s3) := by
          simp [val, exB, smul_smul, Complex.ofReal_mul]
        rw [cube, hval, abelian_s3_wedge]
        simp [pair]
      rw [cs, hcube, mul_zero, sub_zero]
      simp only [pair, val, exB_curl, exB, e1B_zero, e2B_zero,
        smul_zero, zero_add, traceCLM_apply, mul_zero, trace_zero, add_zero, smul_smul,
        smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_s3_s3, one_mul, mul_one]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_cube_prod_complex (fun _ => 1) (fun t => Real.cos (2 * π * t) ^ 2) (fun _ => 1),
      integral_cos_sq_two_pi, intervalIntegral.integral_const]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [planeB, PlaneSpec.W, sub_zero, smul_eq_mul, one_mul, mul_one, zero_mul, zero_add,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hπ]
    ring
  · unfold bulkMagneticPairing
    have hz : ∫ x in Set.Icc (0 : Space) 1,
        pair (traceCLM 2) (val e1B x) (val (magneticField (-I) (exB u v)) x) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x _ => ?_
      simp [pair, val, e1B_zero, e1B_one, e1B_two, (hB x).2.1, (hB x).2.2]
    rw [hz, zero_div]
  · unfold bulkMagneticPairing
    have hpt (x : Space) :
        pair (traceCLM 2) (val e2B x) (val (magneticField (-I) (exB u v)) x) =
          ((4 * π * u : ℝ) : ℂ) * (((1 * Real.cos (2 * π * x 1) ^ 2 * 1 : ℝ) : ℂ)) := by
      simp only [pair, val, e2B_zero, e2B_one, e2B_two, (hB x).1, (hB x).2.1, (hB x).2.2,
        traceCLM_apply, mul_zero, map_zero, add_zero, smul_mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul, trace_s3_s3, one_mul, mul_one]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_cube_prod_complex (fun _ => 1) (fun t => Real.cos (2 * π * t) ^ 2) (fun _ => 1),
      integral_cos_sq_two_pi, intervalIntegral.integral_const]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [sub_zero, smul_eq_mul, one_mul, mul_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hπ]

/-- **Full compatibility and explicit periodic-line witness on `planeB`:**
1. `rephasedElectric planeB α` preserves `ker G_s` on `C²` profiles iff `s = α` (collapsing to `0` for `s ≠ α` by `rephasedElectric_collapse_of_ne`).
2. `bulkElectric planeB α` preserves `ker G_s` on `C²` profiles iff `s = 0` for every `α` (failing at `s = α ≠ 0` and collapsing to `0` for `s ≠ 0` by `bulkElectric_collapse_of_ne_zero`).
3. Explicit smooth witness `Ψ₁(u, v) = u exp(i s u v / (4π))` evaluated on the torus-periodic line `v = 0` gives `G_s (rephasedElectric planeB α Ψ₁) = i(α - s)/(4π)` and `G_s (bulkElectric planeB α Ψ₁) = -i s/(4π)`. -/
theorem planeB_classification_and_witness (s α u : ℝ) :
    ((∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ x y,
        conjConstraint s planeB.W (rephasedElectric planeB α
          (fun a b => phaseFactor s planeB.W a b * f a)) x y = 0) ↔ s = α) ∧
    ((∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ x y,
        conjConstraint s planeB.W (bulkElectric planeB α
          (fun a b => phaseFactor s planeB.W a b * f a)) x y = 0) ↔ s = 0) ∧
    conjConstraint s planeB.W (rephasedElectric planeB α
      (fun a b => phaseFactor s planeB.W a b * (a : ℂ))) u 0 =
      I * ((α - s : ℝ) : ℂ) / (4 * (π : ℂ)) ∧
    conjConstraint s planeB.W (bulkElectric planeB α
      (fun a b => phaseFactor s planeB.W a b * (a : ℂ))) u 0 =
      -I * (s : ℂ) / (4 * (π : ℂ)) := by
  have hguu : planeB.guu ≠ 0 := one_ne_zero
  have hgam : planeB.gam ≠ 0 := by
    change (1 / (4 * π) : ℝ) ≠ 0; positivity
  have hf : ContDiff ℝ 2 (fun a : ℝ => (a : ℂ)) := Complex.ofRealCLM.contDiff.of_le le_top
  have hderiv : deriv (fun a : ℝ => (a : ℂ)) u = 1 := by
    simpa using (hasDerivAt_id' u).ofReal_comp.deriv
  have hph0 : phaseFactor s planeB.W u 0 = 1 := by simp [phaseFactor, planeB, PlaneSpec.W]
  refine ⟨rephasedElectric_preserves_ker_iff planeB hguu hgam s α,
    bulkElectric_preserves_ker_iff planeB hguu hgam s α, ?_, ?_⟩
  · rw [rephasedElectric_constraint_on_ker planeB s α hf u 0, hph0, hderiv]
    simp only [planeB, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zero, zero_mul, add_zero,
      one_mul]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hπ]; ring
  · rw [bulkElectric_constraint_on_ker planeB s α hf u 0, hph0, hderiv]
    simp only [planeB, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zero, zero_mul, add_zero, one_mul]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hπ]

/-! ### Example C with a nonorthogonal Gram matrix

The periodic Beltrami field `e1C` gives `W(u, 0) = u² / (2 π)` on the periodic line.
On the whole plane `W(u, v) = u² / (2 π) + u v / (4 π)`.
-/

def e1C : Fin 3 → Space → Mat
  | 0, x => ((Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3
  | 1, x => ((-Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3
  | 2, _ => 0

def omegaC (x : Space) : Mat :=
  ((x 0 * Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3

def e2C : Fin 3 → Space → Mat
  | 0, x => ((Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3
  | 1, _ => 0
  | 2, x => ((-2 * π * x 0 * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3

def exC (u v : ℝ) (i : Fin 3) (x : Space) : Mat :=
  (u : ℂ) • e1C i x + (v : ℂ) • e2C i x

@[simp] lemma e1C_zero (x : Space) : e1C 0 x = ((Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3 := rfl
@[simp] lemma e1C_one (x : Space) : e1C 1 x = ((-Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3 := rfl
@[simp] lemma e1C_two (x : Space) : e1C 2 x = 0 := rfl
@[simp] lemma e2C_zero (x : Space) : e2C 0 x = ((Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3 := rfl
@[simp] lemma e2C_one (x : Space) : e2C 1 x = 0 := rfl
@[simp] lemma e2C_two (x : Space) :
    e2C 2 x = ((-2 * π * x 0 * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3 := rfl

def planeC : PlaneSpec where
  c0 := 1 / (2 * π)
  gam := 1 / (4 * π)
  kap := 1 / (2 * π)
  guu := (1 + 4 * π ^ 2 / 3) / (1 + 8 * π ^ 2 / 3)
  guv := -1 / (1 + 8 * π ^ 2 / 3)
  gvv := 2 / (1 + 8 * π ^ 2 / 3)

theorem exC_hermitian (u v : ℝ) (i : Fin 3) (x : Space) : (exC u v i x)ᴴ = exC u v i x := by
  match i with
  | 0 =>
    rw [exC, Matrix.conjTranspose_add, e1C_zero, e2C_zero, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hermitian_real_smul s3_herm,
      hermitian_real_smul s3_herm]
  | 1 =>
    simp only [exC, e1C_one, e2C_one, smul_zero, add_zero, smul_smul, ← Complex.ofReal_mul]
    exact hermitian_real_smul s3_herm
  | 2 =>
    simp only [exC, e1C_two, e2C_two, smul_zero, zero_add, smul_smul, ← Complex.ofReal_mul]
    exact hermitian_real_smul s3_herm

theorem exC_traceless (u v : ℝ) (i : Fin 3) (x : Space) : trace (exC u v i x) = 0 := by
  match i with
  | 0 => simp [exC, Matrix.trace_add, s3_trace]
  | 1 => simp [exC, s3_trace]
  | 2 => simp [exC, s3_trace]

theorem exC_periodic_zero (u : ℝ) (i : Fin 3) : Periodic3 (exC u 0 i) := by
  match i with
  | 0 =>
    intro j x
    simp only [exC, e1C_zero, e2C_zero, Complex.ofReal_zero, zero_smul, add_zero]
    match j with
    | 0 => simp
    | 1 => simp
    | 2 =>
      have h : 2 * π * (x 2 + 1) = 2 * π * x 2 + 2 * π := by ring
      simp [h, Real.cos_add_two_pi]
  | 1 =>
    intro j x
    simp only [exC, e1C_one, e2C_one, smul_zero, add_zero]
    match j with
    | 0 => simp
    | 1 => simp
    | 2 =>
      have h : 2 * π * (x 2 + 1) = 2 * π * x 2 + 2 * π := by ring
      simp [h, Real.sin_add_two_pi]
  | 2 => intro j x; simp [exC]

theorem e2C_eq_covD_omegaC (u v : ℝ) (j : Fin 3) (x : Space) :
    covD (-I) (exC u v) j omegaC x = e2C j x := by
  have hf : DifferentiableAt ℝ (fun y : Space => y 0 * Real.cos (2 * π * y 2)) x :=
    ((contDiff_coord 0).mul ((contDiff_const.mul (contDiff_coord 2)).cos)).differentiable
      (by simp) x
  have hcomm : exC u v j x * omegaC x - omegaC x * exC u v j x = 0 := by
    match j with
    | 0 =>
      simp only [exC, e1C_zero, e2C_zero, omegaC, smul_smul, ← add_smul]
      exact abelian_s3_comm _ _
    | 1 =>
      simp only [exC, e1C_one, e2C_one, smul_zero, add_zero, omegaC, smul_smul]
      exact abelian_s3_comm _ _
    | 2 =>
      simp only [exC, e1C_two, e2C_two, smul_zero, zero_add, omegaC, smul_smul]
      exact abelian_s3_comm _ _
  rw [covD, hcomm, smul_zero, add_zero]
  match j with
  | 0 =>
    have hl : HasDerivAt (fun s : ℝ => (Function.update x 0 s) 0 * Real.cos (2 * π * (Function.update x 0 s) 2))
        (Real.cos (2 * π * x 2)) (x 0) := by
      have heq : (fun s : ℝ => (Function.update x 0 s) 0 * Real.cos (2 * π * (Function.update x 0 s) 2)) =
          fun s : ℝ => s * Real.cos (2 * π * x 2) := by funext s; simp
      rw [heq]; simpa using (hasDerivAt_id' (x 0)).mul_const (Real.cos (2 * π * x 2))
    exact pd_smul_const_eq s3 hf hl
  | 1 =>
    have hl : HasDerivAt (fun s : ℝ => (Function.update x 1 s) 0 * Real.cos (2 * π * (Function.update x 1 s) 2))
        0 (x 1) := by
      have heq : (fun s : ℝ => (Function.update x 1 s) 0 * Real.cos (2 * π * (Function.update x 1 s) 2)) =
          fun _ => x 0 * Real.cos (2 * π * x 2) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _
    change pd 1 (fun y => ((y 0 * Real.cos (2 * π * y 2) : ℝ) : ℂ) • s3) x = 0
    rw [pd_smul_const_eq s3 hf hl]; simp
  | 2 =>
    have hl : HasDerivAt (fun s : ℝ => (Function.update x 2 s) 0 * Real.cos (2 * π * (Function.update x 2 s) 2))
        (-2 * π * x 0 * Real.sin (2 * π * x 2)) (x 2) := by
      have heq : (fun s : ℝ => (Function.update x 2 s) 0 * Real.cos (2 * π * (Function.update x 2 s) 2)) =
          fun s : ℝ => x 0 * Real.cos (2 * π * s) := by funext s; simp
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) (x 2) := by
        simpa using (hasDerivAt_id' (x 2)).const_mul (2 * π)
      have h1 := hlin.cos.const_mul (x 0)
      have hval : x 0 * (-Real.sin (2 * π * x 2) * (2 * π)) = -2 * π * x 0 * Real.sin (2 * π * x 2) := by ring
      rwa [hval] at h1
    exact pd_smul_const_eq s3 hf hl

lemma exC_curl (u v : ℝ) (x : Space) :
    curl (exC u v) x =
      (((2 * π * u * Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3,
       ((-2 * π * u * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3, 0) := by
  have heq0 : exC u v 0 = fun y => (((u + v) * Real.cos (2 * π * y 2) : ℝ) : ℂ) • s3 := by
    funext y; simp only [exC, e1C_zero, e2C_zero, smul_smul, ← add_smul, Complex.ofReal_add,
      Complex.ofReal_mul]; congr 1; ring
  have heq1 : exC u v 1 = fun y => ((-u * Real.sin (2 * π * y 2) : ℝ) : ℂ) • s3 := by
    funext y; simp only [exC, e1C_one, e2C_one, smul_zero, add_zero, smul_smul,
      Complex.ofReal_neg, Complex.ofReal_mul]; congr 1; ring
  have heq2 : exC u v 2 = fun y => ((v * (-2 * π * y 0 * Real.sin (2 * π * y 2)) : ℝ) : ℂ) • s3 := by
    funext y; simp only [exC, e1C_two, e2C_two, smul_zero, zero_add, smul_smul, Complex.ofReal_mul]
  have hf0 : DifferentiableAt ℝ (fun y : Space => (u + v) * Real.cos (2 * π * y 2)) x :=
    (contDiff_const.mul ((contDiff_const.mul (contDiff_coord 2)).cos)).differentiable (by simp) x
  have hf1 : DifferentiableAt ℝ (fun y : Space => -u * Real.sin (2 * π * y 2)) x :=
    (contDiff_const.mul ((contDiff_const.mul (contDiff_coord 2)).sin)).differentiable (by simp) x
  have hf2 : DifferentiableAt ℝ (fun y : Space => v * (-2 * π * y 0 * Real.sin (2 * π * y 2))) x :=
    (contDiff_const.mul ((contDiff_const.mul (contDiff_coord 0)).mul
      ((contDiff_const.mul (contDiff_coord 2)).sin))).differentiable (by simp) x
  have h12 : pd 1 (exC u v 2) x = 0 := by
    rw [heq2, pd_smul_const_eq s3 hf2 (by
      have heq : (fun s : ℝ => v * (-2 * π * (Function.update x 1 s) 0 * Real.sin (2 * π * (Function.update x 1 s) 2))) =
          fun _ => v * (-2 * π * x 0 * Real.sin (2 * π * x 2)) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _)]
    simp
  have h21 : pd 2 (exC u v 1) x = ((-2 * π * u * Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3 := by
    rw [heq1]; refine pd_smul_const_eq s3 hf1 ?_
    have heq : (fun s : ℝ => -u * Real.sin (2 * π * (Function.update x 2 s) 2)) =
        fun s : ℝ => -u * Real.sin (2 * π * s) := by funext s; simp
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) (x 2) := by
      simpa using (hasDerivAt_id' (x 2)).const_mul (2 * π)
    have h1 := hlin.sin.const_mul (-u)
    have hval : -u * (Real.cos (2 * π * x 2) * (2 * π)) = -2 * π * u * Real.cos (2 * π * x 2) := by ring
    rwa [hval] at h1
  have h20 : pd 2 (exC u v 0) x = ((-2 * π * (u + v) * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3 := by
    rw [heq0]; refine pd_smul_const_eq s3 hf0 ?_
    have heq : (fun s : ℝ => (u + v) * Real.cos (2 * π * (Function.update x 2 s) 2)) =
        fun s : ℝ => (u + v) * Real.cos (2 * π * s) := by funext s; simp
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) (x 2) := by
      simpa using (hasDerivAt_id' (x 2)).const_mul (2 * π)
    have h1 := hlin.cos.const_mul (u + v)
    have hval : (u + v) * (-Real.sin (2 * π * x 2) * (2 * π)) = -2 * π * (u + v) * Real.sin (2 * π * x 2) := by ring
    rwa [hval] at h1
  have h02 : pd 0 (exC u v 2) x = ((-2 * π * v * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3 := by
    rw [heq2]; refine pd_smul_const_eq s3 hf2 ?_
    have heq : (fun s : ℝ => v * (-2 * π * (Function.update x 0 s) 0 * Real.sin (2 * π * (Function.update x 0 s) 2))) =
        fun s : ℝ => (-2 * π * v * Real.sin (2 * π * x 2)) * s := by funext s; simp; ring
    rw [heq]; simpa using (hasDerivAt_id' (x 0)).const_mul (-2 * π * v * Real.sin (2 * π * x 2))
  have h01 : pd 0 (exC u v 1) x = 0 := by
    rw [heq1, pd_smul_const_eq s3 hf1 (by
      have heq : (fun s : ℝ => -u * Real.sin (2 * π * (Function.update x 0 s) 2)) =
          fun _ => -u * Real.sin (2 * π * x 2) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _)]
    simp
  have h10 : pd 1 (exC u v 0) x = 0 := by
    rw [heq0, pd_smul_const_eq s3 hf0 (by
      have heq : (fun s : ℝ => (u + v) * Real.cos (2 * π * (Function.update x 1 s) 2)) =
          fun _ => (u + v) * Real.cos (2 * π * x 2) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _)]
    simp
  simp only [curl, h12, h21, h20, h02, h01, h10, zero_sub, sub_self, Prod.mk.injEq]
  refine ⟨?_, ?_, trivial⟩
  · rw [← neg_smul]; congr 1
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  · rw [← sub_smul]; congr 1
    simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring

theorem l2Inner_exC :
    l2Inner e1C e1C = 2 ∧ l2Inner e1C e2C = 1 ∧
    l2Inner e2C e2C = ((1 + 4 * π ^ 2 / 3 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold l2Inner
    have hpt (x : Space) : pair (traceCLM 2) (val e1C x) (val e1C x) = (2 : ℂ) := by
      simp only [pair, val, e1C_zero, e1C_one, e1C_two, traceCLM_apply, mul_zero, map_zero,
        add_zero, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_s3_s3]
      have hsc : ((Real.cos (2 * π * x 2) : ℂ)) ^ 2 + ((Real.sin (2 * π * x 2) : ℂ)) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (2 * π * x 2)
      simp only [Complex.ofReal_neg]
      linear_combination 2 * hsc
    simp_rw [hpt]
    have h1 := integral_cube_prod_complex (fun _ => (2 : ℝ)) (fun _ => 1) (fun _ => 1)
    simpa [intervalIntegral.integral_const] using h1
  · unfold l2Inner
    have hpt (x : Space) : pair (traceCLM 2) (val e1C x) (val e2C x) =
        (2 : ℂ) * (((1 * 1 * Real.cos (2 * π * x 2) ^ 2 : ℝ) : ℂ)) := by
      simp only [pair, val, e1C_zero, e1C_one, e1C_two, e2C_zero, e2C_one, e2C_two, traceCLM_apply,
        mul_zero, zero_mul, map_zero, add_zero, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
        trace_s3_s3, one_mul, Complex.ofReal_pow]
      ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_cube_prod_complex (fun _ => 1) (fun _ => 1) (fun t => Real.cos (2 * π * t) ^ 2),
      integral_cos_sq_two_pi, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul, mul_one, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  · unfold l2Inner
    have hpt (x : Space) : pair (traceCLM 2) (val e2C x) (val e2C x) =
        (2 : ℂ) * (((1 * 1 * Real.cos (2 * π * x 2) ^ 2 : ℝ) : ℂ)) +
        ((8 * π ^ 2 : ℝ) : ℂ) * (((x 0 ^ 2 * 1 * Real.sin (2 * π * x 2) ^ 2 : ℝ) : ℂ)) := by
      simp only [pair, val, e2C_zero, e2C_one, e2C_two, traceCLM_apply, mul_zero, map_zero,
        add_zero, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_s3_s3, one_mul, mul_one]
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    have hc1 : Continuous (fun x : Space =>
        (2 : ℂ) * (((1 * 1 * Real.cos (2 * π * x 2) ^ 2 : ℝ) : ℂ))) := by
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      fun_prop
    have hc2 : Continuous (fun x : Space =>
        ((8 * π ^ 2 : ℝ) : ℂ) * (((x 0 ^ 2 * 1 * Real.sin (2 * π * x 2) ^ 2 : ℝ) : ℂ))) := by
      have h0 : Continuous (fun x : Space => x 0) := continuous_apply 0
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      fun_prop
    rw [integral_add (hc1.continuousOn.integrableOn_compact isCompact_Icc)
        (hc2.continuousOn.integrableOn_compact isCompact_Icc),
      integral_const_mul, integral_const_mul,
      integral_cube_prod_complex (fun _ => 1) (fun _ => 1) (fun t => Real.cos (2 * π * t) ^ 2),
      integral_cube_prod_complex (fun t => t ^ 2) (fun _ => 1) (fun t => Real.sin (2 * π * t) ^ 2),
      integral_cos_sq_two_pi, integral_sin_sq_two_pi,
      integral_sq_unit, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul, mul_one, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring

theorem csFunctional_and_bulk_exC (u v : ℝ) :
    csFunctional (traceCLM 2) (exC u v) 0 1 = ((planeC.W u v : ℝ) : ℂ) ∧
    bulkMagneticPairing (exC u v) e1C = ((u / π : ℝ) : ℂ) ∧
    bulkMagneticPairing (exC u v) e2C = ((u / (2 * π) : ℝ) : ℂ) := by
  have hB (x : Space) :
      magneticField (-I) (exC u v) 0 x = ((2 * π * u * Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3 ∧
      magneticField (-I) (exC u v) 1 x = ((-2 * π * u * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3 ∧
      magneticField (-I) (exC u v) 2 x = 0 := by
    have hc := exC_curl u v x
    have h0 := congrArg Prod.fst hc
    have h1 := congrArg (fun p => p.2.1) hc
    have h2 := congrArg (fun p => p.2.2) hc
    simp only [curl] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · simp only [magneticField, Matrix.cons_val_zero, curvatureComponent, linearCurvature]; rw [h0]
      simp only [exC, e1C_one, e1C_two, e2C_one, e2C_two, smul_zero, add_zero, zero_add, smul_smul,
        abelian_s3_comm, smul_zero, add_zero]
    · simp only [magneticField, Matrix.cons_val_one, Matrix.cons_val_zero, curvatureComponent,
        linearCurvature]; rw [h1]
      simp only [exC, e1C_zero, e1C_two, e2C_zero, e2C_two, smul_zero, zero_add, smul_smul,
        ← add_smul, abelian_s3_comm, smul_zero, add_zero]
    · simp only [magneticField, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        curvatureComponent, linearCurvature]; rw [h2]
      simp only [exC, e1C_zero, e1C_one, e2C_zero, e2C_one, smul_zero, add_zero, smul_smul,
        ← add_smul, abelian_s3_comm, smul_zero, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold csFunctional
    have hpt (x : Space) : cs (traceCLM 2) (val (exC u v) x) (curl (exC u v) x) =
        ((4 * π * u ^ 2 : ℝ) : ℂ) * (((1 * 1 * 1 : ℝ) : ℂ)) +
        ((4 * π * u * v : ℝ) : ℂ) * (((1 * 1 * Real.cos (2 * π * x 2) ^ 2 : ℝ) : ℂ)) := by
      have hcube : cube (traceCLM 2) (val (exC u v) x) = 0 := by
        have hval : val (exC u v) x =
            ((((u + v) * Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3,
             ((-u * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3,
             ((v * (-2 * π * x 0 * Real.sin (2 * π * x 2)) : ℝ) : ℂ) • s3) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp only [val, exC, e1C_zero, e2C_zero, smul_smul, ← add_smul, Complex.ofReal_add,
              Complex.ofReal_mul]; congr 1; ring
          · simp only [val, exC, e1C_one, e2C_one, smul_zero, add_zero, smul_smul,
              Complex.ofReal_neg, Complex.ofReal_mul]; congr 1; ring
          · simp only [val, exC, e1C_two, e2C_two, smul_zero, zero_add, smul_smul,
              Complex.ofReal_mul]
        rw [cube, hval, abelian_s3_wedge]; simp [pair]
      rw [cs, hcube, mul_zero, sub_zero]
      simp only [pair, val, exC_curl, exC, e1C_zero, e1C_one,
        e2C_zero, e2C_one, smul_zero, add_zero, traceCLM_apply, mul_zero, trace_zero, add_mul,
        smul_smul, smul_mul_smul_comm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        trace_s3_s3, one_mul]
      have hsc : ((Real.cos (2 * π * x 2) : ℂ)) ^ 2 + ((Real.sin (2 * π * x 2) : ℂ)) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (2 * π * x 2)
      simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_one,
        Complex.ofReal_ofNat]
      linear_combination (4 * (π : ℂ) * (u : ℂ) ^ 2) * hsc
    simp_rw [hpt]
    have hc1 : Continuous (fun _ : Space =>
        ((4 * π * u ^ 2 : ℝ) : ℂ) * (((1 * 1 * 1 : ℝ) : ℂ))) := continuous_const
    have hc2 : Continuous (fun x : Space =>
        ((4 * π * u * v : ℝ) : ℂ) * (((1 * 1 * Real.cos (2 * π * x 2) ^ 2 : ℝ) : ℂ))) := by
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      fun_prop
    rw [integral_add (hc1.continuousOn.integrableOn_compact isCompact_Icc)
        (hc2.continuousOn.integrableOn_compact isCompact_Icc),
      integral_const_mul, integral_const_mul,
      integral_cube_prod_complex (fun _ => 1) (fun _ => 1) (fun _ => 1),
      integral_cube_prod_complex (fun _ => 1) (fun _ => 1) (fun t => Real.cos (2 * π * t) ^ 2),
      integral_cos_sq_two_pi, intervalIntegral.integral_const]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [planeC, PlaneSpec.W, sub_zero, smul_eq_mul, one_mul, mul_one, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    field_simp [hπ]; ring
  · unfold bulkMagneticPairing
    have hpt (x : Space) :
        pair (traceCLM 2) (val e1C x) (val (magneticField (-I) (exC u v)) x) =
          ((4 * π * u : ℝ) : ℂ) := by
      simp only [pair, val, e1C_zero, e1C_one, e1C_two, (hB x).1, (hB x).2.1, (hB x).2.2,
        traceCLM_apply, mul_zero, map_zero, add_zero, smul_mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul, trace_s3_s3]
      have hsc : ((Real.cos (2 * π * x 2) : ℂ)) ^ 2 + ((Real.sin (2 * π * x 2) : ℂ)) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (2 * π * x 2)
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination (4 * (π : ℂ) * (u : ℂ)) * hsc
    simp_rw [hpt]
    have h1 := integral_cube_prod_complex (fun _ => 4 * π * u) (fun _ => 1) (fun _ => 1)
    simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    rw [h1]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hπ]
  · unfold bulkMagneticPairing
    have hpt (x : Space) :
        pair (traceCLM 2) (val e2C x) (val (magneticField (-I) (exC u v)) x) =
          ((4 * π * u : ℝ) : ℂ) * (((1 * 1 * Real.cos (2 * π * x 2) ^ 2 : ℝ) : ℂ)) := by
      simp only [pair, val, e2C_zero, e2C_one, e2C_two, (hB x).1, (hB x).2.1, (hB x).2.2,
        traceCLM_apply, mul_zero, zero_mul, map_zero, add_zero, smul_mul_smul_comm,
        Matrix.trace_smul, smul_eq_mul, trace_s3_s3, one_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_cube_prod_complex (fun _ => 1) (fun _ => 1) (fun t => Real.cos (2 * π * t) ^ 2),
      integral_cos_sq_two_pi, intervalIntegral.integral_const]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [sub_zero, smul_eq_mul, one_mul, mul_one, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hπ]

theorem planeC_classification (s α : ℝ) :
    ((∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ x y,
        conjConstraint s planeC.W (rephasedElectric planeC α
          (fun a b => phaseFactor s planeC.W a b * f a)) x y = 0) ↔ s = α) ∧
    ((∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ x y,
        conjConstraint s planeC.W (bulkElectric planeC α
          (fun a b => phaseFactor s planeC.W a b * f a)) x y = 0) ↔ s = 0) := by
  have hguu : planeC.guu ≠ 0 := by
    change (1 + 4 * π ^ 2 / 3) / (1 + 8 * π ^ 2 / 3) ≠ 0; positivity
  have hgam : planeC.gam ≠ 0 := by
    change (1 / (4 * π) : ℝ) ≠ 0; positivity
  exact ⟨rephasedElectric_preserves_ker_iff planeC hguu hgam s α,
    bulkElectric_preserves_ker_iff planeC hguu hgam s α⟩

/-! ### Example D: Same Beltrami `e1C` paired with periodic (`omegaDPer`) and boundary-vanishing (`omegaVan`) generators -/

def omegaDPer (x : Space) : Mat :=
  ((Real.sin (2 * π * x 0) / (2 * π) : ℝ) : ℂ) • s3

def e2DPer : Fin 3 → Space → Mat
  | 0, x => ((Real.cos (2 * π * x 0) : ℝ) : ℂ) • s3
  | 1, _ => 0
  | 2, _ => 0

def exDPer (u v : ℝ) (i : Fin 3) (x : Space) : Mat :=
  (u : ℂ) • e1C i x + (v : ℂ) • e2DPer i x

def e2DVan : Fin 3 → Space → Mat
  | 0, x => ((π * Real.cos (π * x 0) * Real.sin (π * x 1) * Real.sin (π * x 2) : ℝ) : ℂ) • s3
  | 1, x => ((π * Real.sin (π * x 0) * Real.cos (π * x 1) * Real.sin (π * x 2) : ℝ) : ℂ) • s3
  | 2, x => ((π * Real.sin (π * x 0) * Real.sin (π * x 1) * Real.cos (π * x 2) : ℝ) : ℂ) • s3

def exDVan (u v : ℝ) (i : Fin 3) (x : Space) : Mat :=
  (u : ℂ) • e1C i x + (v : ℂ) • e2DVan i x

@[simp] lemma e2DPer_zero (x : Space) : e2DPer 0 x = ((Real.cos (2 * π * x 0) : ℝ) : ℂ) • s3 := rfl
@[simp] lemma e2DPer_one (x : Space) : e2DPer 1 x = 0 := rfl
@[simp] lemma e2DPer_two (x : Space) : e2DPer 2 x = 0 := rfl
@[simp] lemma e2DVan_zero (x : Space) :
    e2DVan 0 x = ((π * Real.cos (π * x 0) * Real.sin (π * x 1) * Real.sin (π * x 2) : ℝ) : ℂ) • s3 := rfl
@[simp] lemma e2DVan_one (x : Space) :
    e2DVan 1 x = ((π * Real.sin (π * x 0) * Real.cos (π * x 1) * Real.sin (π * x 2) : ℝ) : ℂ) • s3 := rfl
@[simp] lemma e2DVan_two (x : Space) :
    e2DVan 2 x = ((π * Real.sin (π * x 0) * Real.sin (π * x 1) * Real.cos (π * x 2) : ℝ) : ℂ) • s3 := rfl

def planeDPer : PlaneSpec := ⟨1 / (2 * π), 0, 0, 1 / 2, 0, 1⟩
def planeDVan : PlaneSpec := ⟨1 / (2 * π), 0, 0, 1 / 2, 0, 4 / (3 * π ^ 2)⟩

theorem exDPer_hermitian (u v : ℝ) (i : Fin 3) (x : Space) :
    (exDPer u v i x)ᴴ = exDPer u v i x := by
  match i with
  | 0 =>
    rw [exDPer, Matrix.conjTranspose_add, e1C_zero, e2DPer_zero, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hermitian_real_smul s3_herm,
      hermitian_real_smul s3_herm]
  | 1 =>
    simp only [exDPer, e1C_one, e2DPer_one, smul_zero, add_zero, smul_smul, ← Complex.ofReal_mul]
    exact hermitian_real_smul s3_herm
  | 2 => simp [exDPer]

theorem exDPer_periodic (u v : ℝ) (i : Fin 3) : Periodic3 (exDPer u v i) := by
  match i with
  | 0 =>
    intro j x
    simp only [exDPer, e1C_zero, e2DPer_zero]
    match j with
    | 0 =>
      have h : 2 * π * (x 0 + 1) = 2 * π * x 0 + 2 * π := by ring
      simp [h, Real.cos_add_two_pi]
    | 1 => simp
    | 2 =>
      have h : 2 * π * (x 2 + 1) = 2 * π * x 2 + 2 * π := by ring
      simp [h, Real.cos_add_two_pi]
  | 1 =>
    intro j x
    simp only [exDPer, e1C_one, e2DPer_one, smul_zero, add_zero]
    match j with
    | 0 => simp
    | 1 => simp
    | 2 =>
      have h : 2 * π * (x 2 + 1) = 2 * π * x 2 + 2 * π := by ring
      simp [h, Real.sin_add_two_pi]
  | 2 => intro j x; simp [exDPer]

theorem exDPer_traceless (u v : ℝ) (i : Fin 3) (x : Space) :
    trace (exDPer u v i x) = 0 := by
  match i with
  | 0 => simp [exDPer, Matrix.trace_add, s3_trace]
  | 1 => simp [exDPer, s3_trace]
  | 2 => simp [exDPer]

theorem exDVan_hermitian (u v : ℝ) (i : Fin 3) (x : Space) :
    (exDVan u v i x)ᴴ = exDVan u v i x := by
  match i with
  | 0 =>
    rw [exDVan, Matrix.conjTranspose_add, e1C_zero, e2DVan_zero, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hermitian_real_smul s3_herm,
      hermitian_real_smul s3_herm]
  | 1 =>
    rw [exDVan, Matrix.conjTranspose_add, e1C_one, e2DVan_one, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, hermitian_real_smul s3_herm,
      hermitian_real_smul s3_herm]
  | 2 =>
    simp only [exDVan, e1C_two, e2DVan_two, smul_zero, zero_add, smul_smul, ← Complex.ofReal_mul]
    exact hermitian_real_smul s3_herm

theorem exDVan_traceless (u v : ℝ) (i : Fin 3) (x : Space) :
    trace (exDVan u v i x) = 0 := by
  match i with
  | 0 => simp [exDVan, Matrix.trace_add, s3_trace]
  | 1 => simp [exDVan, Matrix.trace_add, s3_trace]
  | 2 => simp [exDVan, s3_trace]

theorem exDVan_periodic_zero (u : ℝ) (i : Fin 3) : Periodic3 (exDVan u 0 i) := by
  have heq : exDVan u 0 i = exC u 0 i := by funext x; simp [exDVan, exC]
  rw [heq]
  exact exC_periodic_zero u i

theorem e2DPer_eq_covD_omegaDPer (u v : ℝ) (j : Fin 3) (x : Space) :
    covD (-I) (exDPer u v) j omegaDPer x = e2DPer j x := by
  have hf : DifferentiableAt ℝ (fun y : Space => Real.sin (2 * π * y 0) / (2 * π)) x :=
    (((contDiff_const.mul (contDiff_coord 0)).sin).div_const (2 * π)).differentiable (by simp) x
  have hcomm : exDPer u v j x * omegaDPer x - omegaDPer x * exDPer u v j x = 0 := by
    match j with
    | 0 =>
      simp only [exDPer, e1C_zero, e2DPer_zero, omegaDPer, smul_smul, ← add_smul]
      exact abelian_s3_comm _ _
    | 1 =>
      simp only [exDPer, e1C_one, e2DPer_one, smul_zero, add_zero, omegaDPer, smul_smul]
      exact abelian_s3_comm _ _
    | 2 => simp [exDPer]
  rw [covD, hcomm, smul_zero, add_zero]
  match j with
  | 0 =>
    refine pd_smul_const_eq s3 hf ?_
    have heq : (fun s : ℝ => Real.sin (2 * π * (Function.update x 0 s) 0) / (2 * π)) =
        fun s : ℝ => Real.sin (2 * π * s) / (2 * π) := by funext s; simp
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul (2 * π)
    have h1 := hlin.sin.div_const (2 * π)
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have hval : Real.cos (2 * π * x 0) * (2 * π) / (2 * π) = Real.cos (2 * π * x 0) := by
      field_simp [hpi]
    rwa [hval] at h1
  | 1 =>
    change pd 1 (fun y => ((Real.sin (2 * π * y 0) / (2 * π) : ℝ) : ℂ) • s3) x = 0
    rw [pd_smul_const_eq s3 hf (by
      have heq : (fun s : ℝ => Real.sin (2 * π * (Function.update x 1 s) 0) / (2 * π)) =
          fun _ => Real.sin (2 * π * x 0) / (2 * π) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _)]
    simp
  | 2 =>
    change pd 2 (fun y => ((Real.sin (2 * π * y 0) / (2 * π) : ℝ) : ℂ) • s3) x = 0
    rw [pd_smul_const_eq s3 hf (by
      have heq : (fun s : ℝ => Real.sin (2 * π * (Function.update x 2 s) 0) / (2 * π)) =
          fun _ => Real.sin (2 * π * x 0) / (2 * π) := by funext s; simp
      rw [heq]; exact hasDerivAt_const _ _)]
    simp

theorem e2DVan_eq_covD_omegaVan (u v : ℝ) (j : Fin 3) (x : Space) :
    covD (-I) (exDVan u v) j omegaVan x = e2DVan j x := by
  have hf : DifferentiableAt ℝ
      (fun y : Space => Real.sin (π * y 0) * Real.sin (π * y 1) * Real.sin (π * y 2)) x :=
    ((((contDiff_const.mul (contDiff_coord 0)).sin).mul
      ((contDiff_const.mul (contDiff_coord 1)).sin)).mul
      ((contDiff_const.mul (contDiff_coord 2)).sin)).differentiable (by simp) x
  have hcomm : exDVan u v j x * omegaVan x - omegaVan x * exDVan u v j x = 0 := by
    match j with
    | 0 =>
      simp only [exDVan, e1C_zero, e2DVan_zero, omegaVan, smul_smul, ← add_smul]
      exact abelian_s3_comm _ _
    | 1 =>
      simp only [exDVan, e1C_one, e2DVan_one, omegaVan, smul_smul, ← add_smul]
      exact abelian_s3_comm _ _
    | 2 =>
      simp only [exDVan, e1C_two, e2DVan_two, smul_zero, zero_add, omegaVan, smul_smul]
      exact abelian_s3_comm _ _
  rw [covD, hcomm, smul_zero, add_zero]
  match j with
  | 0 =>
    refine pd_smul_const_eq s3 hf ?_
    have heq : (fun s : ℝ => Real.sin (π * (Function.update x 0 s) 0) *
        Real.sin (π * (Function.update x 0 s) 1) * Real.sin (π * (Function.update x 0 s) 2)) =
        fun s : ℝ => Real.sin (π * s) * (Real.sin (π * x 1) * Real.sin (π * x 2)) := by
      funext s; simp [mul_assoc]
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => π * s) π (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul π
    have h1 := hlin.sin.mul_const (Real.sin (π * x 1) * Real.sin (π * x 2))
    have hval : Real.cos (π * x 0) * π * (Real.sin (π * x 1) * Real.sin (π * x 2)) =
        π * Real.cos (π * x 0) * Real.sin (π * x 1) * Real.sin (π * x 2) := by ring
    rwa [hval] at h1
  | 1 =>
    refine pd_smul_const_eq s3 hf ?_
    have heq : (fun s : ℝ => Real.sin (π * (Function.update x 1 s) 0) *
        Real.sin (π * (Function.update x 1 s) 1) * Real.sin (π * (Function.update x 1 s) 2)) =
        fun s : ℝ => Real.sin (π * s) * (Real.sin (π * x 0) * Real.sin (π * x 2)) := by
      funext s; simp; ring
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => π * s) π (x 1) := by
      simpa using (hasDerivAt_id' (x 1)).const_mul π
    have h1 := hlin.sin.mul_const (Real.sin (π * x 0) * Real.sin (π * x 2))
    have hval : Real.cos (π * x 1) * π * (Real.sin (π * x 0) * Real.sin (π * x 2)) =
        π * Real.sin (π * x 0) * Real.cos (π * x 1) * Real.sin (π * x 2) := by ring
    rwa [hval] at h1
  | 2 =>
    refine pd_smul_const_eq s3 hf ?_
    have heq : (fun s : ℝ => Real.sin (π * (Function.update x 2 s) 0) *
        Real.sin (π * (Function.update x 2 s) 1) * Real.sin (π * (Function.update x 2 s) 2)) =
        fun s : ℝ => (Real.sin (π * x 0) * Real.sin (π * x 1)) * Real.sin (π * s) := by
      funext s; simp
    rw [heq]
    have hlin : HasDerivAt (fun s : ℝ => π * s) π (x 2) := by
      simpa using (hasDerivAt_id' (x 2)).const_mul π
    have h1 := hlin.sin.const_mul (Real.sin (π * x 0) * Real.sin (π * x 1))
    have hval : Real.sin (π * x 0) * Real.sin (π * x 1) * (Real.cos (π * x 2) * π) =
        π * Real.sin (π * x 0) * Real.sin (π * x 1) * Real.cos (π * x 2) := by ring
    rwa [hval] at h1

theorem l2Inner_exD :
    l2Inner e1C e2DPer = 0 ∧ l2Inner e2DPer e2DPer = 1 ∧
    l2Inner e1C e2DVan = 0 ∧ l2Inner e2DVan e2DVan = ((3 * π ^ 2 / 4 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold l2Inner
    have hpt (x : Space) : pair (traceCLM 2) (val e1C x) (val e2DPer x) =
        (2 : ℂ) * (((Real.cos (2 * π * x 0) * 1 * Real.cos (2 * π * x 2) : ℝ) : ℂ)) := by
      simp only [pair, val, e1C_zero, e1C_one, e1C_two, e2DPer_zero, e2DPer_one, e2DPer_two,
        traceCLM_apply, mul_zero, map_zero, add_zero, smul_mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul, trace_s3_s3, mul_one, Complex.ofReal_mul]
      ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_cube_prod_complex (fun t => Real.cos (2 * π * t)) (fun _ => 1)
        (fun t => Real.cos (2 * π * t)),
      integral_cos_two_pi]
    simp
  · unfold l2Inner
    have hpt (x : Space) : pair (traceCLM 2) (val e2DPer x) (val e2DPer x) =
        (2 : ℂ) * (((Real.cos (2 * π * x 0) ^ 2 * 1 * 1 : ℝ) : ℂ)) := by
      simp only [pair, val, e2DPer_zero, e2DPer_one, e2DPer_two, traceCLM_apply, mul_zero, map_zero,
        add_zero, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_s3_s3, mul_one,
        Complex.ofReal_pow]
      ring
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_cube_prod_complex (fun t => Real.cos (2 * π * t) ^ 2) (fun _ => 1) (fun _ => 1),
      integral_cos_sq_two_pi, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, mul_one, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  · unfold l2Inner
    have hpt (x : Space) : pair (traceCLM 2) (val e1C x) (val e2DVan x) =
        ((2 * π : ℝ) : ℂ) *
          (((Real.cos (π * x 0) * Real.sin (π * x 1) * (Real.cos (2 * π * x 2) * Real.sin (π * x 2)) : ℝ) : ℂ)) +
        ((-2 * π : ℝ) : ℂ) *
          (((Real.sin (π * x 0) * Real.cos (π * x 1) * (Real.sin (2 * π * x 2) * Real.sin (π * x 2)) : ℝ) : ℂ)) := by
      simp only [pair, val, e1C_zero, e1C_one, e1C_two, e2DVan_zero, e2DVan_one, e2DVan_two,
        traceCLM_apply, zero_mul, map_zero, add_zero, smul_mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul, trace_s3_s3]
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    have hc1 : Continuous (fun x : Space => ((2 * π : ℝ) : ℂ) *
        (((Real.cos (π * x 0) * Real.sin (π * x 1) * (Real.cos (2 * π * x 2) * Real.sin (π * x 2)) : ℝ) : ℂ))) := by
      have h0 : Continuous (fun x : Space => x 0) := continuous_apply 0
      have h1 : Continuous (fun x : Space => x 1) := continuous_apply 1
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      fun_prop
    have hc2 : Continuous (fun x : Space => ((-2 * π : ℝ) : ℂ) *
        (((Real.sin (π * x 0) * Real.cos (π * x 1) * (Real.sin (2 * π * x 2) * Real.sin (π * x 2)) : ℝ) : ℂ))) := by
      have h0 : Continuous (fun x : Space => x 0) := continuous_apply 0
      have h1 : Continuous (fun x : Space => x 1) := continuous_apply 1
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      fun_prop
    rw [integral_add (hc1.continuousOn.integrableOn_compact isCompact_Icc)
        (hc2.continuousOn.integrableOn_compact isCompact_Icc),
      integral_const_mul, integral_const_mul,
      integral_cube_prod_complex (fun t => Real.cos (π * t)) (fun t => Real.sin (π * t))
        (fun t => Real.cos (2 * π * t) * Real.sin (π * t)),
      integral_cube_prod_complex (fun t => Real.sin (π * t)) (fun t => Real.cos (π * t))
        (fun t => Real.sin (2 * π * t) * Real.sin (π * t)),
      integral_cos_pi]
    simp
  · unfold l2Inner
    have hpt (x : Space) : pair (traceCLM 2) (val e2DVan x) (val e2DVan x) =
        ((2 * π ^ 2 : ℝ) : ℂ) * (((Real.cos (π * x 0) ^ 2 * Real.sin (π * x 1) ^ 2 * Real.sin (π * x 2) ^ 2 : ℝ) : ℂ)) +
        (((2 * π ^ 2 : ℝ) : ℂ) * (((Real.sin (π * x 0) ^ 2 * Real.cos (π * x 1) ^ 2 * Real.sin (π * x 2) ^ 2 : ℝ) : ℂ)) +
         ((2 * π ^ 2 : ℝ) : ℂ) * (((Real.sin (π * x 0) ^ 2 * Real.sin (π * x 1) ^ 2 * Real.cos (π * x 2) ^ 2 : ℝ) : ℂ))) := by
      simp only [pair, val, e2DVan_zero, e2DVan_one, e2DVan_two, traceCLM_apply,
        smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_s3_s3]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    have hc1 : Continuous (fun x : Space => ((2 * π ^ 2 : ℝ) : ℂ) *
        (((Real.cos (π * x 0) ^ 2 * Real.sin (π * x 1) ^ 2 * Real.sin (π * x 2) ^ 2 : ℝ) : ℂ))) := by
      have h0 : Continuous (fun x : Space => x 0) := continuous_apply 0
      have h1 : Continuous (fun x : Space => x 1) := continuous_apply 1
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      fun_prop
    have hc2 : Continuous (fun x : Space => ((2 * π ^ 2 : ℝ) : ℂ) *
        (((Real.sin (π * x 0) ^ 2 * Real.cos (π * x 1) ^ 2 * Real.sin (π * x 2) ^ 2 : ℝ) : ℂ))) := by
      have h0 : Continuous (fun x : Space => x 0) := continuous_apply 0
      have h1 : Continuous (fun x : Space => x 1) := continuous_apply 1
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      fun_prop
    have hc3 : Continuous (fun x : Space => ((2 * π ^ 2 : ℝ) : ℂ) *
        (((Real.sin (π * x 0) ^ 2 * Real.sin (π * x 1) ^ 2 * Real.cos (π * x 2) ^ 2 : ℝ) : ℂ))) := by
      have h0 : Continuous (fun x : Space => x 0) := continuous_apply 0
      have h1 : Continuous (fun x : Space => x 1) := continuous_apply 1
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      fun_prop
    have hc23 : Continuous (fun x : Space =>
        ((2 * π ^ 2 : ℝ) : ℂ) * (((Real.sin (π * x 0) ^ 2 * Real.cos (π * x 1) ^ 2 * Real.sin (π * x 2) ^ 2 : ℝ) : ℂ)) +
         ((2 * π ^ 2 : ℝ) : ℂ) * (((Real.sin (π * x 0) ^ 2 * Real.sin (π * x 1) ^ 2 * Real.cos (π * x 2) ^ 2 : ℝ) : ℂ))) :=
      hc2.add hc3
    rw [integral_add (hc1.continuousOn.integrableOn_compact isCompact_Icc)
        (hc23.continuousOn.integrableOn_compact isCompact_Icc),
      integral_add (hc2.continuousOn.integrableOn_compact isCompact_Icc)
        (hc3.continuousOn.integrableOn_compact isCompact_Icc),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_cube_prod_complex (fun t => Real.cos (π * t) ^ 2) (fun t => Real.sin (π * t) ^ 2)
        (fun t => Real.sin (π * t) ^ 2),
      integral_cube_prod_complex (fun t => Real.sin (π * t) ^ 2) (fun t => Real.cos (π * t) ^ 2)
        (fun t => Real.sin (π * t) ^ 2),
      integral_cube_prod_complex (fun t => Real.sin (π * t) ^ 2) (fun t => Real.sin (π * t) ^ 2)
        (fun t => Real.cos (π * t) ^ 2),
      integral_cos_sq_pi, integral_sin_sq_pi]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring

/-- **Exact Chern–Simons invariance (`γ = 0`) and universal `(s, α)` compatibility for both
2D planes `exDPer` (periodic generator `omegaDPer`) and `exDVan` (boundary-vanishing generator
`omegaVan`) on Beltrami `e1C`:**
`W[exDPer u v] = W[exDVan u v] = u² / (2 π)` (independent of `v`), `bulkElectric = rephasedElectric`,
and every `C²` profile `f(u)` survives for ALL `s, α ∈ ℝ`. -/
theorem exD_cs_and_all_s_compatible (u v s α : ℝ) :
    csFunctional (traceCLM 2) (exDPer u v) 0 1 = ((planeDPer.W u v : ℝ) : ℂ) ∧
    csFunctional (traceCLM 2) (exDVan u v) 0 1 = ((planeDVan.W u v : ℝ) : ℂ) ∧
    bulkElectric planeDPer α = rephasedElectric planeDPer α ∧
    bulkElectric planeDVan α = rephasedElectric planeDVan α ∧
    (∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ x y,
      conjConstraint s planeDPer.W (rephasedElectric planeDPer α
        (fun a b => phaseFactor s planeDPer.W a b * f a)) x y = 0 ∧
      conjConstraint s planeDVan.W (rephasedElectric planeDVan α
        (fun a b => phaseFactor s planeDVan.W a b * f a)) x y = 0) := by
  have hcurl_e1C (x : Space) :
      curl (fun i y => (u : ℂ) • e1C i y) x =
        (((2 * π * u * Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3,
         ((-2 * π * u * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3, 0) := by
    have h0 := exC_curl u 0 x
    have heq : exC u 0 = fun i y => (u : ℂ) • e1C i y := by
      funext i y; simp [exC]
    rwa [heq] at h0
  have hcurl_per (x : Space) : curl (exDPer u v) x = curl (fun i y => (u : ℂ) • e1C i y) x := by
    have hveq : (fun y => (v : ℂ) • e2DPer 0 y) = fun y => ((v * Real.cos (2 * π * y 0) : ℝ) : ℂ) • s3 := by
      funext y; simp [smul_smul, Complex.ofReal_mul]
    have hfv : DifferentiableAt ℝ (fun y : Space => v * Real.cos (2 * π * y 0)) x :=
      (contDiff_const.mul ((contDiff_const.mul (contDiff_coord 0)).cos)).differentiable (by simp) x
    have h0 : pd 1 (fun y => (v : ℂ) • e2DPer 0 y) x = 0 := by
      rw [hveq, pd_smul_const_eq s3 hfv (by
        have e : (fun s : ℝ => v * Real.cos (2 * π * (Function.update x 1 s) 0)) =
            fun _ => v * Real.cos (2 * π * x 0) := by funext s; simp
        rw [e]; exact hasDerivAt_const _ _)]
      simp
    have h2 : pd 2 (fun y => (v : ℂ) • e2DPer 0 y) x = 0 := by
      rw [hveq, pd_smul_const_eq s3 hfv (by
        have e : (fun s : ℝ => v * Real.cos (2 * π * (Function.update x 2 s) 0)) =
            fun _ => v * Real.cos (2 * π * x 0) := by funext s; simp
        rw [e]; exact hasDerivAt_const _ _)]
      simp
    have hd_u0 : DifferentiableAt ℝ (fun y => (u : ℂ) • e1C 0 y) x :=
      ((contDiff_ofReal_smul_const ((contDiff_const.mul (contDiff_coord 2)).cos) s3).const_smul
        (u : ℂ)).differentiable (by simp) x
    have hd_v0 : DifferentiableAt ℝ (fun y => (v : ℂ) • e2DPer 0 y) x :=
      ((contDiff_ofReal_smul_const ((contDiff_const.mul (contDiff_coord 0)).cos) s3).const_smul
        (v : ℂ)).differentiable (by simp) x
    have e0 : exDPer u v 0 = fun y => (u : ℂ) • e1C 0 y + (v : ℂ) • e2DPer 0 y := rfl
    have e1 : exDPer u v 1 = fun y => (u : ℂ) • e1C 1 y := by funext y; simp [exDPer]
    have e2 : exDPer u v 2 = fun y => (u : ℂ) • e1C 2 y := by funext y; simp [exDPer]
    unfold curl
    rw [e0, e1, e2, pd_add hd_u0 hd_v0, pd_add hd_u0 hd_v0, h0, h2, add_zero, add_zero]
  have hcurl_van (x : Space) : curl (exDVan u v) x = curl (fun i y => (u : ℂ) • e1C i y) x := by
    have hpd_van (j : Fin 3) : e2DVan j = pd j omegaVan := by
      funext y
      have h := e2DVan_eq_covD_omegaVan 0 0 j y
      have hc : exDVan 0 0 j y = 0 := by simp [exDVan]
      simpa [covD, hc] using h.symm
    have h2 : ContDiff ℝ 2 omegaVan :=
      omegaVan_contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have hdiff_u (i : Fin 3) : DifferentiableAt ℝ (fun y => (u : ℂ) • e1C i y) x := by
      match i with
      | 0 =>
        exact ((contDiff_ofReal_smul_const ((contDiff_const.mul (contDiff_coord 2)).cos) s3).const_smul
          (u : ℂ)).differentiable (by simp) x
      | 1 =>
        exact ((contDiff_ofReal_smul_const ((contDiff_const.mul (contDiff_coord 2)).sin.neg) s3).const_smul
          (u : ℂ)).differentiable (by simp) x
      | 2 =>
        have hz : (fun y : Space => (u : ℂ) • e1C 2 y) = fun _ => (0 : Mat) := by
          funext y; simp
        rw [hz]; exact differentiableAt_const (0 : Mat)
    have hdiff_v (i : Fin 3) : DifferentiableAt ℝ (fun y => (v : ℂ) • e2DVan i y) x := by
      rw [hpd_van i]
      exact ((contDiff_pd h2 i).const_smul (v : ℂ)).differentiable one_ne_zero x
    have hsym (i j : Fin 3) :
        pd i (exDVan u v j) x - pd j (exDVan u v i) x =
          pd i (fun y => (u : ℂ) • e1C j y) x - pd j (fun y => (u : ℂ) • e1C i y) x := by
      have ej : exDVan u v j = fun y => (u : ℂ) • e1C j y + (v : ℂ) • e2DVan j y := rfl
      have ei : exDVan u v i = fun y => (u : ℂ) • e1C i y + (v : ℂ) • e2DVan i y := rfl
      rw [ej, ei, pd_add (hdiff_u j) (hdiff_v j), pd_add (hdiff_u i) (hdiff_v i)]
      have hc1 : pd i (fun y => (v : ℂ) • e2DVan j y) x = (v : ℂ) • pd i (pd j omegaVan) x := by
        rw [hpd_van j, pd_const_smul (v : ℂ) ((contDiff_pd h2 j).differentiable one_ne_zero x)]
      have hc2 : pd j (fun y => (v : ℂ) • e2DVan i y) x = (v : ℂ) • pd j (pd i omegaVan) x := by
        rw [hpd_van i, pd_const_smul (v : ℂ) ((contDiff_pd h2 i).differentiable one_ne_zero x)]
      rw [hc1, hc2, pd_comm h2 i j x]
      abel
    unfold curl
    rw [hsym 1 2, hsym 2 0, hsym 0 1]
  have hcs_base :
      ∫ x in Set.Icc (0 : Space) 1,
        pair (traceCLM 2) (val (fun i y => (u : ℂ) • e1C i y) x)
          (curl (fun i y => (u : ℂ) • e1C i y) x) = ((4 * π * u ^ 2 : ℝ) : ℂ) := by
    have h := (csFunctional_and_bulk_exC u 0).1
    have heq : exC u 0 = fun i y => (u : ℂ) • e1C i y := by funext i y; simp [exC]
    rw [heq] at h
    unfold csFunctional at h
    have hcube (x : Space) : cube (traceCLM 2) (val (fun i y => (u : ℂ) • e1C i y) x) = 0 := by
      have hval : val (fun i y => (u : ℂ) • e1C i y) x =
          (((u * Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3,
           ((-u * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3, (0 : ℂ) • s3) := by
        simp [val, smul_smul, Complex.ofReal_mul, Complex.ofReal_neg]
      rw [cube, hval, abelian_s3_wedge]; simp [pair]
    simp only [cs, hcube, mul_zero, sub_zero, planeC, PlaneSpec.W] at h
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h8 : (8 * (π : ℂ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ)
    have hm := congrArg (· * (8 * (π : ℂ) ^ 2)) h
    rw [div_mul_cancel₀ _ h8] at hm
    rw [hm]
    simp only [add_zero, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hπ]; ring
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨?_, ?_,
    bulkElectric_eq_rephasedElectric_of_zero planeDPer rfl rfl α,
    bulkElectric_eq_rephasedElectric_of_zero planeDVan rfl rfl α,
    fun f hf x y => ⟨(compatible_all_s_of_gamma_zero planeDPer rfl s α hf x y).1,
      (compatible_all_s_of_gamma_zero planeDVan rfl s α hf x y).1⟩⟩
  · unfold csFunctional
    have hpt (x : Space) : cs (traceCLM 2) (val (exDPer u v) x) (curl (exDPer u v) x) =
        pair (traceCLM 2) (val (fun i y => (u : ℂ) • e1C i y) x)
          (curl (fun i y => (u : ℂ) • e1C i y) x) +
        (2 * (π : ℂ) * (u : ℂ) * (v : ℂ)) * pair (traceCLM 2) (val e1C x) (val e2DPer x) := by
      have hcube : cube (traceCLM 2) (val (exDPer u v) x) = 0 := by
        have hval : val (exDPer u v) x =
            (((u * Real.cos (2 * π * x 2) + v * Real.cos (2 * π * x 0) : ℝ) : ℂ) • s3,
             ((-u * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3, (0 : ℂ) • s3) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp [val, exDPer, smul_smul, ← add_smul, Complex.ofReal_add, Complex.ofReal_mul]
          · simp [val, exDPer, smul_smul, Complex.ofReal_neg, Complex.ofReal_mul]
          · simp [val, exDPer]
        rw [cube, hval, abelian_s3_wedge]; simp [pair]
      rw [cs, hcube, mul_zero, sub_zero, hcurl_per, hcurl_e1C]
      simp only [pair, val, exDPer, e1C_zero, e1C_one, e1C_two, e2DPer_zero, e2DPer_one,
        e2DPer_two, traceCLM_apply, smul_zero, add_zero, mul_zero, map_zero, add_mul,
        smul_mul_smul_comm, smul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        trace_s3_s3]
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    have hc1 : Continuous (fun x : Space =>
        pair (traceCLM 2) (val (fun i y => (u : ℂ) • e1C i y) x)
          (curl (fun i y => (u : ℂ) • e1C i y) x)) := by
      simp_rw [hcurl_e1C]
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      simp only [pair, val, e1C_zero, e1C_one, e1C_two, traceCLM_apply, mul_zero, map_zero,
        add_zero, smul_smul, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_s3_s3]
      fun_prop
    have hc2 : Continuous (fun x : Space =>
        (2 * (π : ℂ) * (u : ℂ) * (v : ℂ)) * pair (traceCLM 2) (val e1C x) (val e2DPer x)) := by
      have h0 : Continuous (fun x : Space => x 0) := continuous_apply 0
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      simp only [pair, val, e1C_zero, e1C_one, e1C_two, e2DPer_zero, e2DPer_one, e2DPer_two,
        traceCLM_apply, mul_zero, map_zero, add_zero, smul_mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul, trace_s3_s3]
      fun_prop
    rw [integral_add (hc1.continuousOn.integrableOn_compact isCompact_Icc)
        (hc2.continuousOn.integrableOn_compact isCompact_Icc),
      integral_const_mul, hcs_base, show ∫ x in Set.Icc (0 : Space) 1,
        pair (traceCLM 2) (val e1C x) (val e2DPer x) = l2Inner e1C e2DPer from rfl,
      l2Inner_exD.1, mul_zero, add_zero]
    simp only [planeDPer, PlaneSpec.W, zero_mul, add_zero, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hπ]; ring
  · unfold csFunctional
    have hpt (x : Space) : cs (traceCLM 2) (val (exDVan u v) x) (curl (exDVan u v) x) =
        pair (traceCLM 2) (val (fun i y => (u : ℂ) • e1C i y) x)
          (curl (fun i y => (u : ℂ) • e1C i y) x) +
        (2 * (π : ℂ) * (u : ℂ) * (v : ℂ)) * pair (traceCLM 2) (val e1C x) (val e2DVan x) := by
      have hcube : cube (traceCLM 2) (val (exDVan u v) x) = 0 := by
        have hval : val (exDVan u v) x =
            (((u * Real.cos (2 * π * x 2) +
                v * (π * Real.cos (π * x 0) * Real.sin (π * x 1) * Real.sin (π * x 2)) : ℝ) : ℂ) • s3,
             ((-u * Real.sin (2 * π * x 2) +
                v * (π * Real.sin (π * x 0) * Real.cos (π * x 1) * Real.sin (π * x 2)) : ℝ) : ℂ) • s3,
             ((v * (π * Real.sin (π * x 0) * Real.sin (π * x 1) * Real.cos (π * x 2)) : ℝ) : ℂ) • s3) := by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · simp [val, exDVan, smul_smul, ← add_smul, Complex.ofReal_add, Complex.ofReal_mul]
          · simp only [val, exDVan, e1C_one, e2DVan_one, smul_smul, ← add_smul,
              Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul]; congr 1; ring
          · simp [val, exDVan, smul_smul, Complex.ofReal_mul]
        rw [cube, hval, abelian_s3_wedge]; simp [pair]
      rw [cs, hcube, mul_zero, sub_zero, hcurl_van, hcurl_e1C]
      simp only [pair, val, exDVan, e1C_zero, e1C_one, e1C_two, e2DVan_zero, e2DVan_one,
        e2DVan_two, traceCLM_apply, smul_zero, zero_mul, mul_zero, map_zero, add_zero, add_mul,
        smul_mul_smul_comm, smul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        trace_s3_s3]
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    simp_rw [hpt]
    have hc1 : Continuous (fun x : Space =>
        pair (traceCLM 2) (val (fun i y => (u : ℂ) • e1C i y) x)
          (curl (fun i y => (u : ℂ) • e1C i y) x)) := by
      simp_rw [hcurl_e1C]
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      simp only [pair, val, e1C_zero, e1C_one, e1C_two, traceCLM_apply, mul_zero, map_zero,
        add_zero, smul_smul, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul, trace_s3_s3]
      fun_prop
    have hc2 : Continuous (fun x : Space =>
        (2 * (π : ℂ) * (u : ℂ) * (v : ℂ)) * pair (traceCLM 2) (val e1C x) (val e2DVan x)) := by
      have h0 : Continuous (fun x : Space => x 0) := continuous_apply 0
      have h1 : Continuous (fun x : Space => x 1) := continuous_apply 1
      have h2 : Continuous (fun x : Space => x 2) := continuous_apply 2
      simp only [pair, val, e1C_zero, e1C_one, e1C_two, e2DVan_zero, e2DVan_one, e2DVan_two,
        traceCLM_apply, zero_mul, map_zero, add_zero, smul_mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul, trace_s3_s3]
      fun_prop
    rw [integral_add (hc1.continuousOn.integrableOn_compact isCompact_Icc)
        (hc2.continuousOn.integrableOn_compact isCompact_Icc),
      integral_const_mul, hcs_base, show ∫ x in Set.Icc (0 : Space) 1,
        pair (traceCLM 2) (val e1C x) (val e2DVan x) = l2Inner e1C e2DVan from rfl,
      l2Inner_exD.2.2.1, mul_zero, add_zero]
    simp only [planeDVan, PlaneSpec.W, zero_mul, add_zero, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hπ]; ring

/-! ### Flat torus connections under gauge maps and periodic additive shifts -/

/-- Constant flat periodic Hermitian traceless Cartan connection `A_i(x) = a_i σ₃` on `[0, 1]³`. -/
def flatToron (a : Fin 3 → ℝ) (i : Fin 3) (_ : Space) : Mat :=
  (a i : ℂ) • s3

/-- Smooth `SU(2)` gauge map `U_a(x) = exp(i (a · x) σ₃)` trivializing `flatToron a`
(non-periodic whenever `cos(a k) ≠ 1` for some `k`, proved in
`toronGauge_not_periodic_of_cos_ne_one`). -/
def toronGauge (a : Fin 3 → ℝ) (x : Space) : Mat :=
  (Real.cos (a 0 * x 0 + a 1 * x 1 + a 2 * x 2) : ℂ) • (1 : Mat) +
  (I * Real.sin (a 0 * x 0 + a 1 * x 1 + a 2 * x 2)) • s3

/-- `toronGauge a` fails 1-periodicity along axis `k` whenever `cos(a k) ≠ 1`
(i.e. whenever `a k ∉ 2π ℤ`). -/
theorem toronGauge_not_periodic_of_cos_ne_one (a : Fin 3 → ℝ) (k : Fin 3)
    (hcos : Real.cos (a k) ≠ 1) : ¬ Periodic3 (toronGauge a) := by
  intro hper
  have h0 : toronGauge a (Pi.single k 1) = toronGauge a 0 := by
    simpa [zero_add] using hper k 0
  have h00 := congrArg (fun M : Mat => M 0 0) h0
  have harg : a 0 * (Pi.single k (1 : ℝ) : Space) 0 +
      a 1 * (Pi.single k (1 : ℝ) : Space) 1 +
      a 2 * (Pi.single k (1 : ℝ) : Space) 2 = a k := by
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  simp only [toronGauge, harg, Pi.zero_apply, mul_zero, add_zero, Real.cos_zero, Real.sin_zero,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, s3, pauli,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, mul_one, Complex.ofReal_one,
    Complex.ofReal_zero] at h00
  have hre := congrArg Complex.re h00
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, zero_mul] at hre
  exact hcos (by linarith)

theorem flatToron_properties (a : Fin 3 → ℝ) (i : Fin 3) :
    (∀ x, (flatToron a i x)ᴴ = flatToron a i x) ∧
    (∀ x, trace (flatToron a i x) = 0) ∧
    Periodic3 (flatToron a i) ∧
    (∀ x, magneticField (-I) (flatToron a) i x = 0) ∧
    csFunctional (traceCLM 2) (flatToron a) 0 1 = 0 := by
  have hpd (j l : Fin 3) (x : Space) : pd j (flatToron a l) x = 0 := pd_const j ((a l : ℂ) • s3) x
  refine ⟨fun x => hermitian_real_smul s3_herm,
    fun x => by simp [flatToron, s3_trace],
    fun _ _ => rfl,
    fun x => by
      match i with
      | 0 =>
        simp only [magneticField, Matrix.cons_val_zero, curvatureComponent, linearCurvature,
          hpd, sub_self, flatToron, abelian_s3_comm, smul_zero, add_zero]
      | 1 =>
        simp only [magneticField, Matrix.cons_val_one, Matrix.cons_val_zero, curvatureComponent,
          linearCurvature, hpd, sub_self, flatToron, abelian_s3_comm, smul_zero, add_zero]
      | 2 =>
        simp only [magneticField, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          curvatureComponent, linearCurvature, hpd, sub_self, flatToron, abelian_s3_comm,
          smul_zero, add_zero],
    ?_⟩
  unfold csFunctional
  have hpt (x : Space) : cs (traceCLM 2) (val (flatToron a) x) (curl (flatToron a) x) = 0 := by
    have hcurl : curl (flatToron a) x = (0, 0, 0) := by simp [curl, hpd]
    have hcube : cube (traceCLM 2) (val (flatToron a) x) = 0 := by
      rw [cube, val, flatToron, flatToron, flatToron, abelian_s3_wedge]; simp [pair]
    rw [cs, hcurl, hcube]; simp [pair]
  simp [hpt]

theorem toronGauge_su (a : Fin 3 → ℝ) (x : Space) :
    toronGauge a x ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h := su2_mem (Real.cos (a 0 * x 0 + a 1 * x 1 + a 2 * x 2))
    (Real.sin (a 0 * x 0 + a 1 * x 1 + a 2 * x 2)) 0 0 1
    (Real.cos_sq_add_sin_sq _) (by norm_num)
  simpa [toronGauge, s3, pauli] using h

/-- **Unrestricted boundary-changing gauge collapse of flat torons:**
Every flat periodic connection `flatToron a` (`a ∈ ℝ³`) is mapped to `0` by the smooth `SU(2)`
gauge transformation `toronGauge a`. -/
theorem gauge_toronGauge_flatToron (a : Fin 3 → ℝ) (k : Fin 3) (x : Space) :
    T001_152.gauge I (toronGauge a) (flatToron a) k x = 0 := by
  set φ : Space → ℝ := fun y => a 0 * y 0 + a 1 * y 1 + a 2 * y 2
  have hφ_cd : ContDiff ℝ ∞ φ :=
    ((contDiff_const.mul (contDiff_coord 0)).add (contDiff_const.mul (contDiff_coord 1))).add
      (contDiff_const.mul (contDiff_coord 2))
  have hφ_line : HasDerivAt (fun s : ℝ => φ (Function.update x k s)) (a k) (x k) := by
    match k with
    | 0 =>
      have heq : (fun s : ℝ => φ (Function.update x 0 s)) =
          fun s : ℝ => a 0 * s + (a 1 * x 1 + a 2 * x 2) := by funext s; simp [φ]; ring
      rw [heq]; simpa using ((hasDerivAt_id' (x 0)).const_mul (a 0)).add_const (a 1 * x 1 + a 2 * x 2)
    | 1 =>
      have heq : (fun s : ℝ => φ (Function.update x 1 s)) =
          fun s : ℝ => a 1 * s + (a 0 * x 0 + a 2 * x 2) := by funext s; simp [φ]; ring
      rw [heq]; simpa using ((hasDerivAt_id' (x 1)).const_mul (a 1)).add_const (a 0 * x 0 + a 2 * x 2)
    | 2 =>
      have heq : (fun s : ℝ => φ (Function.update x 2 s)) =
          fun s : ℝ => a 2 * s + (a 0 * x 0 + a 1 * x 1) := by funext s; simp [φ]; ring
      rw [heq]; simpa using ((hasDerivAt_id' (x 2)).const_mul (a 2)).add_const (a 0 * x 0 + a 1 * x 1)
  have hpd : pd k (toronGauge a) x =
      ((-Real.sin (φ x) * a k : ℝ) : ℂ) • (1 : Mat) +
      (I * ((Real.cos (φ x) * a k : ℝ) : ℂ)) • s3 := by
    have hd1 : DifferentiableAt ℝ (fun y : Space => (Real.cos (φ y) : ℂ) • (1 : Mat)) x :=
      (contDiff_ofReal_smul_const hφ_cd.cos (1 : Mat)).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ (fun y : Space => (Real.sin (φ y) : ℂ) • (I • s3)) x :=
      (contDiff_ofReal_smul_const hφ_cd.sin (I • s3)).differentiable (by simp) x
    have htg : toronGauge a = fun y => (Real.cos (φ y) : ℂ) • (1 : Mat) +
        (Real.sin (φ y) : ℂ) • (I • s3) := by
      funext y; simp [toronGauge, φ, smul_smul, mul_comm I]
    rw [htg, pd_add hd1 hd2]
    have hcos_line : HasDerivAt (fun s : ℝ => Real.cos (φ (Function.update x k s)))
        (-Real.sin (φ x) * a k) (x k) := by
      have h1 := hφ_line.cos
      rwa [Function.update_eq_self] at h1
    have hsin_line : HasDerivAt (fun s : ℝ => Real.sin (φ (Function.update x k s)))
        (Real.cos (φ x) * a k) (x k) := by
      have h1 := hφ_line.sin
      rwa [Function.update_eq_self] at h1
    have hp1 := pd_smul_const_eq (1 : Mat) (hφ_cd.cos.differentiable (by simp) x) hcos_line
    have hp2 := pd_smul_const_eq (I • s3) (hφ_cd.sin.differentiable (by simp) x) hsin_line
    rw [hp1, hp2, smul_smul, mul_comm _ I]
  have hinv : T001_152.inv (toronGauge a) x =
      (Real.cos (φ x) : ℂ) • (1 : Mat) - (I * Real.sin (φ x)) • s3 := by
    have hcs : ((Real.cos (φ x) : ℂ)) ^ 2 + ((Real.sin (φ x) : ℂ)) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (φ x)
    have hp := (inverse_pair (Real.cos (φ x) : ℂ) (Real.sin (φ x) : ℂ) hcs s3 s3_sq).1
    have hmul : ((Real.cos (φ x) : ℂ) • (1 : Mat) - (I * Real.sin (φ x)) • s3) *
        toronGauge a x = 1 := hp
    have hmul2 := mul_inv (fun y => isUnit_of_su (toronGauge_su a y)) x
    calc T001_152.inv (toronGauge a) x
        = (((Real.cos (φ x) : ℂ) • (1 : Mat) - (I * Real.sin (φ x)) • s3) * toronGauge a x) *
            T001_152.inv (toronGauge a) x := by rw [hmul, one_mul]
      _ = ((Real.cos (φ x) : ℂ) • (1 : Mat) - (I * Real.sin (φ x)) • s3) *
            (toronGauge a x * T001_152.inv (toronGauge a) x) := by rw [mul_assoc]
      _ = _ := by rw [hmul2, mul_one]
  have hcs : ((Real.cos (φ x) : ℂ)) ^ 2 + ((Real.sin (φ x) : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ x)
  simp only [T001_152.gauge, adjoint, leftLog, flatToron, hinv, hpd]
  set c : ℂ := (Real.cos (φ x) : ℂ)
  set s : ℂ := (Real.sin (φ x) : ℂ)
  change (c • (1 : Mat) - (I * s) • s3) * ((a k : ℂ) • s3) * (c • (1 : Mat) + (I * s) • s3) +
      I • ((c • (1 : Mat) - (I * s) • s3) *
        (((-Real.sin (φ x) * a k : ℝ) : ℂ) • (1 : Mat) +
          (I * ((Real.cos (φ x) * a k : ℝ) : ℂ)) • s3)) = 0
  have h1 : ((-Real.sin (φ x) * a k : ℝ) : ℂ) = -s * (a k : ℂ) := by
    simp [s, Complex.ofReal_neg, Complex.ofReal_mul]
  have h2 : ((Real.cos (φ x) * a k : ℝ) : ℂ) = c * (a k : ℂ) := by
    simp [c, Complex.ofReal_mul]
  rw [h1, h2]
  simp only [sub_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, s3_sq,
    smul_add, smul_sub, smul_smul]
  have hcoef1 : c * (a k : ℂ) * (I * s) - I * s * (a k : ℂ) * c +
      I * (c * (-s * (a k : ℂ)) - I * s * (I * (c * (a k : ℂ)))) = 0 := by
    linear_combination -(I * c * s * (a k : ℂ)) * Complex.I_sq
  have hcoef2 : c * (a k : ℂ) * c - I * s * (a k : ℂ) * (I * s) +
      I * (c * (I * (c * (a k : ℂ))) - I * s * (-s * (a k : ℂ))) = 0 := by
    linear_combination (c ^ 2 * (a k : ℂ)) * Complex.I_sq
  trans ((c * (a k : ℂ) * (I * s) - I * s * (a k : ℂ) * c +
        I * (c * (-s * (a k : ℂ)) - I * s * (I * (c * (a k : ℂ))))) • (1 : Mat) +
      (c * (a k : ℂ) * c - I * s * (a k : ℂ) * (I * s) +
        I * (c * (I * (c * (a k : ℂ))) - I * s * (-s * (a k : ℂ)))) • s3)
  · module
  · rw [hcoef1, hcoef2, zero_smul, zero_smul, add_zero]

/-- For any `C¹` periodic `h : Space → Mat`, the box average
`∫_{[0,1]³} tr(σ₃ (flatToron a k + ∂_k h))` remains `2 a_k`. This distinguishes
all triples `a` under additive shifts `A_k ↦ A_k + ∂_k h` with periodic `h`.
Periodic group-valued gauge maps can identify distinct triples. -/
theorem periodic_abelian_shift_preserves_holonomy (a : Fin 3 → ℝ) (k : Fin 3)
    {h : Space → Mat} (hh : ContDiff ℝ 1 h) (hper : Periodic3 h) :
    ∫ x in Set.Icc (0 : Space) 1, trace (s3 * (flatToron a k x + pd k h x)) = 2 * (a k : ℂ) := by
  let F : Space → Fin 3 → ℂ := fun x j => if j = k then trace (s3 * h x) else 0
  have hF_cd : ContDiff ℝ 1 F := by
    refine contDiff_pi.mpr fun j => ?_
    by_cases hj : j = k
    · simp only [F, hj, ↓reduceIte]
      exact ((traceCLM 2).restrictScalars ℝ).contDiff.comp (contDiff_const.mul hh)
    · simp only [F, hj, ↓reduceIte]; exact contDiff_const
  have hdiv_zero : ∫ x in Set.Icc (0 : Space) 1, divergence F x = 0 := by
    refine integral_divergence_zero hF_cd 0 1 zero_le_one fun i y => ?_
    simp only [Pi.one_apply, Pi.zero_apply]
    rw [insertNth_one]
    by_cases hi : i = k
    · subst hi; simp only [F, ↓reduceIte, hper i]
    · simp only [F, hi, ↓reduceIte]
  have hdiv_eq (x : Space) : divergence F x = trace (s3 * pd k h x) := by
    unfold divergence
    rw [Finset.sum_eq_single k]
    · simp only [F, ↓reduceIte]
      have hmul : DifferentiableAt ℝ (fun y => s3 * h y) x :=
        (differentiableAt_const s3).mul (hh.differentiable one_ne_zero x)
      rw [show (fun y => trace (s3 * h y)) = fun y => traceCLM 2 (s3 * h y) from rfl,
        pd_trace (traceCLM 2) hmul, pd_mul (differentiableAt_const s3) (hh.differentiable one_ne_zero x),
        pd_const, zero_mul, zero_add, traceCLM_apply]
    · intro j _ hjk
      have heq : (fun y => F y j) = fun _ => 0 := by funext y; simp [F, hjk]
      rw [heq, pd_const]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hpd_int : ∫ x in Set.Icc (0 : Space) 1, trace (s3 * pd k h x) = 0 := by
    simp_rw [← hdiv_eq]; exact hdiv_zero
  have hsplit (x : Space) : trace (s3 * (flatToron a k x + pd k h x)) =
      2 * (a k : ℂ) + trace (s3 * pd k h x) := by
    rw [mul_add, Matrix.trace_add, flatToron, mul_smul_comm, Matrix.trace_smul, trace_s3_s3,
      smul_eq_mul, mul_comm]
  simp_rw [hsplit]
  have hc2 : Continuous (fun x : Space => trace (s3 * pd k h x)) :=
    (traceCLM 2).continuous.comp (continuous_const.mul
      ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  rw [integral_add (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
      (hc2.continuousOn.integrableOn_compact isCompact_Icc), hpd_int, add_zero]
  have h1 := integral_cube_prod_complex (fun _ => 2 * a k) (fun _ => 1) (fun _ => 1)
  simpa [intervalIntegral.integral_const, Complex.ofReal_mul, Complex.ofReal_ofNat] using h1

end ConcreteHermitianExamples

/-! ## Section 5: Machine-verifiable headline `ProvenanceRecord`s -/

def eq12_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_187.rephasedElectric_preserves_ker_iff"
  kind := .equation
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 484
    lineEnd := 492
    latexLabel := some "Psi:prime"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq14_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_187.ker_conjConstraint_iff"
  kind := .equation
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 571
    lineEnd := 574
    latexLabel := some "inv:Psi"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-09", "Ai:2024vfa#ASSUMP-10"]
  validityLimits := ["Ai:2024vfa#LIMIT-04"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq16_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-16"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_187.gaugeBoundaryVariation_eq_linear_flux"
  kind := .equation
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 603
    lineEnd := 610
    latexLabel := some "Q:Omega"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def claim03_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_187.bulkElectric_preserves_ker_iff"
  kind := .claim
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 615
    lineEnd := 620
    latexLabel := some "H:Q:commute"
  }
  assumptions := []
  validityLimits := ["Ai:2024vfa#LIMIT-05"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def limit05_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_187.compatible_all_s_of_gamma_zero"
  kind := .validityLimit
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 614
    lineEnd := 614
    latexLabel := none
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_187
