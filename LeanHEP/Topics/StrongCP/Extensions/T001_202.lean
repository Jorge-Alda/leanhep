/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_41
import LeanHEP.Topics.StrongCP.Extensions.T001_168
import LeanHEP.Topics.StrongCP.Extensions.T001_187
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Boundary-Changing Constraint Preservation Under Full Electric-Plus-Magnetic Hamiltonian Evolution (`T001-202`)

Extends `T001-187` (`Ai:2024vfa`, `arXiv:2403.00747v1`, `torus.tex` L484–492 `#EQ-12`, L615–620
`#CLAIM-03`, L614 `#LIMIT-05`) from reduced electric operators (`bulkElectric`, `rephasedElectric`)
to full electric-plus-magnetic Hamiltonians `H = T + V(u, v)` on `T001_187.PlaneSpec`, testing both
full operator commutation `[H, G_s]` on `C³(ℝ²)` and kernel preservation `H(ker G_s) ⊆ ker G_s` on
`C²` profiles, constructing explicit Hermite–Gaussian harmonic-oscillator spectral cores with
exact finite-time Schrödinger evolution, and proving exact commutation and finite-time unitary
evolution `GaussLaw.boundedEvolution` (`exp(-i t H)`, from `T001_41.lean`) preservation/non-preservation
on a concrete `4 × 4` Hermitian matrix truncation. Continuum 4D Yang–Mills Hamiltonian domains remain
separate.

## Summary of Formalized Results

1. **Concrete gauge-invariant Yang–Mills magnetic potentials on `T001_187`'s `SU(2)` planes:**
   - Defines `magneticEnergy A := (1 / 2) * ∫_{[0,1]³} ∑ i, trace(B_i(x)²)` using
     `T001_168.magneticField (-I) A`.
   - Proves `magneticEnergy (exB u v) = 2 π² u²` (`ω = 2π`, `magneticEnergy_exB`) and
     `magneticEnergy (exC u v) = 4 π² u²` (`ω = 2√2 π`, `magneticEnergy_exC`), both strictly
     quadratic in `u` and independent of the gauge coordinate `v`.

2. **Full electric-plus-magnetic Hamiltonians on `PlaneSpec`: commutators on `C³(ℝ²)` vs. kernel
   preservation on `C²` profiles (`#CLAIM-03`, `#EQ-12`, `#LIMIT-05`):**
   - Defines `bulkHamiltonian p V α := bulkElectric p α + V` and
     `rephasedHamiltonian p V α := rephasedElectric p α + V` together with the operator commutator
     `opComm H G Ψ := H (G Ψ) - G (H Ψ)` on `Smooth2 Ψ := ContDiff ℝ 3 (Function.uncurry Ψ)`.
   - Proves exact closed-form commutators on every `Smooth2 Ψ` (for `V(u, ·)` differentiable at `v`):
     * `comm_rephasedHamiltonian_conjConstraint`:
       `[H_α^reph, G_s] Ψ = (α - s) γ (g^{uu} P_u^reph Ψ + g^{uv} P_v^reph Ψ) - (∂_v V) Ψ`,
     * `comm_bulkHamiltonian_conjConstraint`:
       `[H_α^bulk, G_s] Ψ = -s γ (g^{uu} P_u^bulk Ψ + g^{uv} P_v^bulk Ψ) - (∂_v V) Ψ`.
   - Proves exact necessary and sufficient conditions on `v`-differentiable `V`:
     * Full commutation `[H_α^reph, G_s] = 0` on `Smooth2` iff
       `(∀ u v, ∂_v V u v = 0) ∧ (α = s ∨ γ = 0 ∨ (g^{uu} = 0 ∧ g^{uv} = 0))`
       (`rephasedHamiltonian_commutes_iff`).
     * Full commutation `[H_α^bulk, G_s] = 0` on `Smooth2` iff
       `(∀ u v, ∂_v V u v = 0) ∧ (s = 0 ∨ γ = 0 ∨ (g^{uu} = 0 ∧ g^{uv} = 0))`
       (`bulkHamiltonian_commutes_iff`).
     * Kernel preservation on `C²` profiles `Ψ(u, v) = exp(i s W(u, v)) f(u)` holds for
       `H_α^reph` iff `(α - s) γ g^{uu} = 0 ∧ ∀ u v, ∂_v V u v = -((α - s)² γ² g^{uv} u)`
       (`rephasedHamiltonian_preserves_ker_iff`), and for `H_α^bulk` iff
       `s γ g^{uu} = 0 ∧ ∀ u v, ∂_v V u v = -(s γ (s γ - α κ) g^{uv} u)`
       (`bulkHamiltonian_preserves_ker_iff`).
   - For any gauge-invariant (`v`-independent) potential `V(u, v) = V₀(u)`:
     * Whenever `g^{uu} ≠ 0` and `γ ≠ 0` (including positive-definite planes `planeB`, `planeC`),
       both full commutation and kernel preservation hold for `H_α^reph` **iff `s = α`** (with
       total `C²` collapse `f ≡ 0` for `s ≠ α`) and for `H_α^bulk` **iff `s = 0`** (failing at
       `s = α ≠ 0`, with total `C²` collapse `f ≡ 0` for `s ≠ 0`)
       (`gaugeInvariant_hamiltonian_classification`).
     * In the degenerate metric regime `g^{uu} = 0, g^{uv} ≠ 0, γ ≠ 0, α κ ≠ 0`, proves a genuine
       separation at `s = α κ / γ ≠ 0`: `H_α^bulk` preserves `ker G_s` on all `C²` profiles yet
       `[H_α^bulk, G_s] ≠ 0` on `Ψ(u, v) = v` (`bulkHamiltonian_ker_preserved_but_noncommuting`).

3. **Harmonic-oscillator spectral cores and finite-time Schrödinger evolution for `V(u, v) = ω² u² / 2`:**
   - Defines physicists' Hermite polynomials `hermitePoly n x` and Gaussian modes `hoMode lam n u`,
     proving exact eigenvalue equations, `ker G_α` / `ker G_0` preservation, time-dependent
     Schrödinger equation `i ∂_t U(t) Ψ = H (U(t) Ψ)`, 1-parameter group law, and coefficient
     `ℓ²`-norm preservation on finite spans of eigenstates:
     * **Model B (`rephased_spectral_core_evolution`, `g^{uu} > 0, ω > 0`):** exact eigenvalues
       `rephasedEnergy p ω n = ω √g^{uu} (n + 1/2)` — strictly **independent of `α`**.
     * **Model A (`bulk_spectral_core_evolution`, `g^{uu} > 0, g^{uu} g^{vv} - g^{uv}² > 0, ω > 0`):**
       via exact non-commutative completing-the-square with quadratic gauge phase
       `exp(i β(α) u² / 2)` (`β(α) = α (2 c₀ + (g^{uv} / g^{uu}) κ)`), proves exact eigenvalues
       `bulkEnergy p ω α n = √(g^{uu} ω² + (g^{uu} g^{vv} - g^{uv}²) α² κ²) (n + 1/2)`, satisfying
       `rephasedEnergy p ω n < bulkEnergy p ω α n ↔ α ≠ 0 ∧ κ ≠ 0` (`bulkEnergy_gt_rephasedEnergy`).
     * Concrete instantiations on `planeB` (`ω = 2π`) and `planeC` (`ω = 2√2 π`)
       (`planeB_planeC_spectral_comparison`).

4. **Concrete `4 × 4` Hermitian matrix truncation & `GaussLaw.boundedEvolution` (`exp(-i t H)`):**
   - Constructs explicit `4 × 4` Hermitian operators `H0_mat`, `H_reph_mat`, `H_bulk_mat`, and
     orthogonal projection `Gs_mat` on `ℂ⁴ ≅ ℂ²_u ⊗ ℂ²_v` (with explicit Hadamard diagonalization
     of `unitaryPhase4` in the computational basis), bridges `GaussLaw.boundedEvolution (matCLM H) t`
     to `matCLM (NormedSpace.exp ((-I * t) • H))` (`boundedEvolution_matCLM`), proves unitarity for
     Hermitian `H` (`exp_unitary_of_hermitian`), and derives closed-form `2 × 2` block exponentials
     via spectral projections and exponential power series (`exp_herm2x2`, `exp_blockDiag2`).
   - Proves exact lattice-period equivalences (and, for `γ ≠ 0`, explicit `2π / γ` periodicity of
     `Gs_mat` in `unitaryPhase4_and_Gs_properties` as the concrete discretization artifact):
     * For `g^{uu} ≠ 0`: `Commute (H_reph_mat p ω α) (Gs_mat p s)` iff
       `boundedEvolution (matCLM (H_reph_mat p ω α)) t` preserves `ker Gs_mat` for all `t : ℝ` iff
       `Real.sin ((α - s) * p.gam / 2) = 0` (`trunc4_rephased_classification`), with explicit
       finite-time witness `psi0 = ![1, 0, 0, 0] ∈ ker Gs_mat` exiting `ker Gs_mat` on every
       `t ∈ (0, π / Ω_+)` (in particular at `t = π / (2 Ω_+)`) whenever `sin((α - s) γ / 2) ≠ 0`.
     * For `g^{uu} ≠ 0 ∨ g^{uv} ≠ 0`: `Commute (H_bulk_mat p ω α) (Gs_mat p s)` iff
       `boundedEvolution (matCLM (H_bulk_mat p ω α)) t` preserves `ker Gs_mat` for all `t : ℝ` iff
       `Real.sin (s * p.gam / 2) = 0` (`trunc4_bulk_classification`); whenever `sin(s γ / 2) ≠ 0`,
       proves `∃ ψ ∈ ker Gs_mat, ∃ Ω > 0` such that `exp(-i t H_bulk_mat) ψ` exits `ker Gs_mat` on
       every `t ∈ (0, π / Ω)` (constructed in the proof as `psi0` when `r_A ≠ 0` and
       `psi1 p s = U_s *ᵥ ![0, 1, 0, 0]` when `r_A = 0 ∧ g^{uv} ≠ 0`).
     * On the aliasing-free window `|(α - s) γ| < 2π` (resp. `|s γ| < 2π`) with `g^{uu} ≠ 0, γ ≠ 0`,
       unitary evolution preserves `ker Gs_mat` for all `t : ℝ` **iff `s = α`** for `H_reph_mat`
       and **iff `s = 0`** for `H_bulk_mat` (`trunc4_aliasing_free_iff`).

- **Inspire Key:** `Ai:2024vfa` (`arXiv:2403.00747v1`)
- **LaTeX Source:** `torus.tex:L484-L492,L614-L620`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_202

open MeasureTheory Set Matrix Filter Topology
open Complex (I)
open LeanHEP.Topics.StrongCP.GaussLaw
open LeanHEP.Topics.StrongCP.Extensions.T001_152
open LeanHEP.Topics.StrongCP.Extensions.T001_159
open LeanHEP.Topics.StrongCP.Extensions.T001_168
open LeanHEP.Topics.StrongCP.Extensions.T001_187
open scoped Real Matrix.Norms.Operator

noncomputable section

/-! ============================================================================
## Section 1: Concrete Yang–Mills Magnetic Potentials on `exB` and `exC`
============================================================================ -/

/-- Cube magnetic potential energy `(1 / 2) * ∫_{[0,1]³} ∑ i, tr(B_i(x)²)` for a 3-component
`SU(2)` connection `A`, using `T001_168.magneticField (-I) A`. -/
def magneticEnergy (A : Fin 3 → Space → Mat) : ℂ :=
  (1 / 2 : ℂ) * ∫ x in Set.Icc (0 : Space) 1,
    ∑ i : Fin 3, trace (magneticField (-I) A i x * magneticField (-I) A i x)

/-- On `T001_187.exB u v`, the non-Abelian commutator vanishes identically (`exB ∝ s3`), so the
magnetic field equals `curl (exB u v)` and the cube magnetic energy is the exact `v`-independent
harmonic potential `2 π² u² = (1 / 2) * (2 π)² * u²`. -/
theorem magneticEnergy_exB (u v : ℝ) :
    magneticEnergy (exB u v) = ((2 * π ^ 2 * u ^ 2 : ℝ) : ℂ) := by
  have hcomm (j k : Fin 3) (x : Space) :
      exB u v j x * exB u v k x - exB u v k x * exB u v j x = 0 := by
    have hs (m : Fin 3) : ∃ c : ℂ, exB u v m x = c • s3 := by
      fin_cases m
      · exact ⟨(v : ℂ) * ((Real.cos (2 * π * x 1) : ℝ) : ℂ), by simp [exB, smul_smul]⟩
      · exact ⟨(v : ℂ) * ((-2 * π * x 0 * Real.sin (2 * π * x 1) : ℝ) : ℂ),
          by simp [exB, smul_smul]⟩
      · exact ⟨(u : ℂ) * ((Real.sin (2 * π * x 1) : ℝ) : ℂ), by simp [exB, smul_smul]⟩
    obtain ⟨cj, hcj⟩ := hs j
    obtain ⟨ck, hck⟩ := hs k
    rw [hcj, hck]
    exact abelian_s3_comm cj ck
  have hcurv (j k : Fin 3) (x : Space) :
      curvatureComponent (-I) (exB u v) j k x = linearCurvature (exB u v) j k x := by
    simp [curvatureComponent, hcomm j k x]
  have hB (x : Space) :
      magneticField (-I) (exB u v) 0 x = ((2 * π * u * Real.cos (2 * π * x 1) : ℝ) : ℂ) • s3 ∧
      magneticField (-I) (exB u v) 1 x = 0 ∧
      magneticField (-I) (exB u v) 2 x = 0 := by
    have hc := exB_curl u v x
    simp only [curl, Prod.mk.injEq] at hc
    refine ⟨?_, ?_, ?_⟩
    · change curvatureComponent (-I) (exB u v) 1 2 x = _
      rw [hcurv]; exact hc.1
    · change curvatureComponent (-I) (exB u v) 2 0 x = _
      rw [hcurv]; exact hc.2.1
    · change curvatureComponent (-I) (exB u v) 0 1 x = _
      rw [hcurv]; exact hc.2.2
  have hintegrand :
      (fun x : Space =>
        ∑ i : Fin 3, trace (magneticField (-I) (exB u v) i x * magneticField (-I) (exB u v) i x)) =
      fun x : Space => (((1 : ℝ) * (8 * π ^ 2 * u ^ 2 * Real.cos (2 * π * x 1) ^ 2) * (1 : ℝ) : ℝ) : ℂ) := by
    funext x
    rw [Fin.sum_univ_three, (hB x).1, (hB x).2.1, (hB x).2.2]
    simp only [mul_zero, trace_zero, add_zero, smul_mul_smul_comm, trace_smul, trace_s3_s3,
      smul_eq_mul]
    push_cast; ring
  unfold magneticEnergy
  rw [hintegrand, integral_cube_prod_complex (fun _ => (1 : ℝ))
    (fun y => 8 * π ^ 2 * u ^ 2 * Real.cos (2 * π * y) ^ 2) (fun _ => (1 : ℝ))]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos_sq_two_pi]
  simp only [sub_zero, smul_eq_mul]
  push_cast; ring

/-- On `T001_187.exC u v`, the non-Abelian commutator vanishes identically (`exC ∝ s3`), so the
magnetic field equals `curl (exC u v)` and the cube magnetic energy is the exact `v`-independent
harmonic potential `4 π² u² = (1 / 2) * (2 √2 π)² * u²`. -/
theorem magneticEnergy_exC (u v : ℝ) :
    magneticEnergy (exC u v) = ((4 * π ^ 2 * u ^ 2 : ℝ) : ℂ) := by
  have hcomm (j k : Fin 3) (x : Space) :
      exC u v j x * exC u v k x - exC u v k x * exC u v j x = 0 := by
    have hs (m : Fin 3) : ∃ c : ℂ, exC u v m x = c • s3 := by
      match m with
      | 0 => exact ⟨(((u + v) * Real.cos (2 * π * x 2) : ℝ) : ℂ), by
          simp only [exC, e1C_zero, e2C_zero, smul_smul, ← add_smul, Complex.ofReal_add,
            Complex.ofReal_mul]; congr 1; ring⟩
      | 1 => exact ⟨((-u * Real.sin (2 * π * x 2) : ℝ) : ℂ), by
          simp only [exC, e1C_one, e2C_one, smul_zero, add_zero, smul_smul, Complex.ofReal_neg,
            Complex.ofReal_mul]; congr 1; ring⟩
      | 2 => exact ⟨((v * (-2 * π * x 0 * Real.sin (2 * π * x 2)) : ℝ) : ℂ), by
          simp only [exC, e1C_two, e2C_two, smul_zero, zero_add, smul_smul, Complex.ofReal_mul]⟩
    obtain ⟨cj, hcj⟩ := hs j
    obtain ⟨ck, hck⟩ := hs k
    rw [hcj, hck]
    exact abelian_s3_comm cj ck
  have hcurv (j k : Fin 3) (x : Space) :
      curvatureComponent (-I) (exC u v) j k x = linearCurvature (exC u v) j k x := by
    simp [curvatureComponent, hcomm j k x]
  have hB (x : Space) :
      magneticField (-I) (exC u v) 0 x = ((2 * π * u * Real.cos (2 * π * x 2) : ℝ) : ℂ) • s3 ∧
      magneticField (-I) (exC u v) 1 x = ((-2 * π * u * Real.sin (2 * π * x 2) : ℝ) : ℂ) • s3 ∧
      magneticField (-I) (exC u v) 2 x = 0 := by
    have hc := exC_curl u v x
    simp only [curl, Prod.mk.injEq] at hc
    refine ⟨?_, ?_, ?_⟩
    · change curvatureComponent (-I) (exC u v) 1 2 x = _
      rw [hcurv]; exact hc.1
    · change curvatureComponent (-I) (exC u v) 2 0 x = _
      rw [hcurv]; exact hc.2.1
    · change curvatureComponent (-I) (exC u v) 0 1 x = _
      rw [hcurv]; exact hc.2.2
  have hintegrand :
      (fun x : Space =>
        ∑ i : Fin 3, trace (magneticField (-I) (exC u v) i x * magneticField (-I) (exC u v) i x)) =
      fun _ : Space => (((8 * π ^ 2 * u ^ 2) * (1 : ℝ) * (1 : ℝ) : ℝ) : ℂ) := by
    funext x
    rw [Fin.sum_univ_three, (hB x).1, (hB x).2.1, (hB x).2.2]
    simp only [mul_zero, trace_zero, add_zero, smul_mul_smul_comm, trace_smul, trace_s3_s3,
      smul_eq_mul]
    have htrig := Real.sin_sq_add_cos_sq (2 * π * x 2)
    have htrigC : (Real.sin (2 * π * x 2) : ℂ) ^ 2 + (Real.cos (2 * π * x 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast htrig
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_neg,
      Complex.ofReal_one]
    linear_combination (8 * (π : ℂ) ^ 2 * (u : ℂ) ^ 2) * htrigC
  unfold magneticEnergy
  rw [hintegrand, integral_cube_prod_complex (fun _ => (8 * π ^ 2 * u ^ 2 : ℝ))
    (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  push_cast; ring

/-! ============================================================================
## Section 2: Full Electric-Plus-Magnetic Hamiltonians on `PlaneSpec`
============================================================================ -/

/-- Full bulk-shifted Hamiltonian `H_α^bulk = T_α^bulk + V` on a 2D `PlaneSpec`. -/
def bulkHamiltonian (p : PlaneSpec) (V : ℝ → ℝ → ℝ) (α : ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  bulkElectric p α Ψ u v + (V u v : ℂ) * Ψ u v

/-- Full phase-conjugated Hamiltonian `H_α^reph = T_α^reph + V` on a 2D `PlaneSpec`. -/
def rephasedHamiltonian (p : PlaneSpec) (V : ℝ → ℝ → ℝ) (α : ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  rephasedElectric p α Ψ u v + (V u v : ℂ) * Ψ u v

/-- Operator commutator `[H, G] Ψ = H (G Ψ) - G (H Ψ)` on wavefunctions `ℝ → ℝ → ℂ`. -/
def opComm (H G : (ℝ → ℝ → ℂ) → (ℝ → ℝ → ℂ)) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ) : ℂ :=
  H (G Ψ) u v - G (H Ψ) u v

/-- `C³` joint smoothness on `ℝ²` for wavefunctions `Ψ : ℝ → ℝ → ℂ`, ensuring classical third
partials and Schwarz symmetry of mixed derivatives. -/
def Smooth2 (Ψ : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry Ψ)

/-- Exact action of `G_s` on `V * Ψ` when `V(u, ·)` and `Ψ(u, ·)` are differentiable at `v`:
`G_s (V Ψ) = V (G_s Ψ) + (∂_v V) Ψ`. -/
lemma conjConstraint_mul_pot (s : ℝ) (p : PlaneSpec) (V : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (u v : ℝ)
    (hV : DifferentiableAt ℝ (fun y : ℝ => V u y) v)
    (hΨ : DifferentiableAt ℝ (fun y : ℝ => Ψ u y) v) :
    conjConstraint s p.W (fun x y => (V x y : ℂ) * Ψ x y) u v =
      (V u v : ℂ) * conjConstraint s p.W Ψ u v +
        ((deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) * Ψ u v := by
  have hdV : HasDerivAt (fun y : ℝ => (V u y : ℂ)) ((deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) v :=
    hV.hasDerivAt.ofReal_comp
  have hdv : dv (fun x y => (V x y : ℂ) * Ψ x y) u v =
      ((deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) * Ψ u v + (V u v : ℂ) * dv Ψ u v :=
    (hdV.mul hΨ.hasDerivAt).deriv
  unfold conjConstraint
  rw [hdv]
  ring

/-- Linearity of `conjConstraint s p.W` on a sum of `v`-differentiable wavefunctions. -/
lemma conjConstraint_add (s : ℝ) (p : PlaneSpec) {Ψ₁ Ψ₂ : ℝ → ℝ → ℂ} {u v : ℝ}
    (h₁ : DifferentiableAt ℝ (fun y : ℝ => Ψ₁ u y) v)
    (h₂ : DifferentiableAt ℝ (fun y : ℝ => Ψ₂ u y) v) :
    conjConstraint s p.W (fun x y => Ψ₁ x y + Ψ₂ x y) u v =
      conjConstraint s p.W Ψ₁ u v + conjConstraint s p.W Ψ₂ u v := by
  unfold conjConstraint dv
  dsimp only
  rw [(h₁.hasDerivAt.fun_add h₂.hasDerivAt).deriv]
  ring

/-- Exact action of `G_s ∘ H_α^reph` on every `C²` kernel profile `Ψ = e^{isW} f(u)` when
`V(u, ·)` is differentiable at `v`: adds `e^{isW} (∂_v V) f(u)` to
`T001_187.rephasedElectric_constraint_on_ker`. -/
theorem rephasedHamiltonian_constraint_on_ker (p : PlaneSpec) (V : ℝ → ℝ → ℝ) (s α : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {u v : ℝ}
    (hV : DifferentiableAt ℝ (fun y : ℝ => V u y) v) :
    conjConstraint s p.W
        (rephasedHamiltonian p V α (fun x y => phaseFactor s p.W x y * f x)) u v =
      phaseFactor s p.W u v *
        ((p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ) *
            (-I * deriv f u + 2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
          (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * (v : ℂ) * f u) +
         (p.guv : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * (u : ℂ) * f u +
         ((deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) * f u) := by
  let Ψ : ℝ → ℝ → ℂ := fun x y => phaseFactor s p.W x y * f x
  have hΨv : DifferentiableAt ℝ (fun y : ℝ => Ψ u y) v := by
    have he : Differentiable ℝ (fun y : ℝ => phaseFactor s p.W u y) := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    exact (he v).mul (differentiableAt_const _)
  have hker : conjConstraint s p.W Ψ u v = 0 :=
    (ker_conjConstraint_iff p s (fun x => by
      have he : Differentiable ℝ (fun y : ℝ => phaseFactor s p.W x y) := by
        unfold phaseFactor PlaneSpec.W; fun_prop
      exact he.mul (differentiable_const _))).mpr ⟨f, fun _ _ => rfl⟩ u v
  have hRdiff : DifferentiableAt ℝ (fun y : ℝ => rephasedElectric p α Ψ u y) v := by
    obtain ⟨A0, hBulk_eq⟩ := bulkElectric_on_ker_poly p (s - α) 0 hf u
    have heq : (fun y : ℝ => rephasedElectric p α Ψ u y) =
        fun y : ℝ => phaseFactor s p.W u y *
          (A0 +
            ((p.guu : ℂ) * ((s - α : ℝ) : ℂ) * (p.gam : ℂ) *
                (-I * deriv f u + 2 * ((s - α - 0 : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
              (p.guv : ℂ) * ((s - α : ℝ) : ℂ) * (p.gam : ℂ) *
                (((s - α : ℝ) : ℂ) * (p.gam : ℂ) - (0 : ℝ) * (p.kap : ℂ)) * (u : ℂ) * f u) * (y : ℂ) +
            ((1 / 2 : ℂ) * (p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * f u) * (y : ℂ) ^ 2) := by
      funext y
      rw [rephasedElectric_on_ker_eq_conj p s α hf u y, hBulk_eq y, ← mul_assoc, phaseFactor_add]
      congr 2; ring
    rw [heq]
    have he : Differentiable ℝ (fun y : ℝ => phaseFactor s p.W u y) := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    have hr : Differentiable ℝ (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.differentiable
    exact (he v).mul (by fun_prop)
  have hVΨ : DifferentiableAt ℝ (fun y : ℝ => (V u y : ℂ) * Ψ u y) v :=
    (hV.hasDerivAt.ofReal_comp.differentiableAt).mul hΨv
  change conjConstraint s p.W (fun x y => rephasedElectric p α Ψ x y + (V x y : ℂ) * Ψ x y) u v = _
  rw [conjConstraint_add s p hRdiff hVΨ, rephasedElectric_constraint_on_ker p s α hf u v,
    conjConstraint_mul_pot s p V Ψ u v hV hΨv, hker, mul_zero, zero_add]
  simp only [Ψ]
  ring

/-- Exact action of `G_s ∘ H_α^bulk` on every `C²` kernel profile `Ψ = e^{isW} f(u)` when
`V(u, ·)` is differentiable at `v`: adds `e^{isW} (∂_v V) f(u)` to
`T001_187.bulkElectric_constraint_on_ker`. -/
theorem bulkHamiltonian_constraint_on_ker (p : PlaneSpec) (V : ℝ → ℝ → ℝ) (s α : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {u v : ℝ}
    (hV : DifferentiableAt ℝ (fun y : ℝ => V u y) v) :
    conjConstraint s p.W
        (bulkHamiltonian p V α (fun x y => phaseFactor s p.W x y * f x)) u v =
      phaseFactor s p.W u v *
        ((p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ) *
            (-I * deriv f u + 2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
          ((s : ℂ) * (p.gam : ℂ)) ^ 2 * (v : ℂ) * f u) +
         (p.guv : ℂ) * (s : ℂ) * (p.gam : ℂ) *
          ((s : ℂ) * (p.gam : ℂ) - (α : ℂ) * (p.kap : ℂ)) * (u : ℂ) * f u +
         ((deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) * f u) := by
  let Ψ : ℝ → ℝ → ℂ := fun x y => phaseFactor s p.W x y * f x
  have hΨv : DifferentiableAt ℝ (fun y : ℝ => Ψ u y) v := by
    have he : Differentiable ℝ (fun y : ℝ => phaseFactor s p.W u y) := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    exact (he v).mul (differentiableAt_const _)
  have hker : conjConstraint s p.W Ψ u v = 0 :=
    (ker_conjConstraint_iff p s (fun x => by
      have he : Differentiable ℝ (fun y : ℝ => phaseFactor s p.W x y) := by
        unfold phaseFactor PlaneSpec.W; fun_prop
      exact he.mul (differentiable_const _))).mpr ⟨f, fun _ _ => rfl⟩ u v
  have hBdiff : DifferentiableAt ℝ (fun y : ℝ => bulkElectric p α Ψ u y) v := by
    obtain ⟨A0, hBulk_eq⟩ := bulkElectric_on_ker_poly p s α hf u
    have heq : (fun y : ℝ => bulkElectric p α Ψ u y) =
        fun y : ℝ => phaseFactor s p.W u y *
          (A0 +
            ((p.guu : ℂ) * (s : ℂ) * (p.gam : ℂ) *
                (-I * deriv f u + 2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
              (p.guv : ℂ) * (s : ℂ) * (p.gam : ℂ) *
                ((s : ℂ) * (p.gam : ℂ) - (α : ℂ) * (p.kap : ℂ)) * (u : ℂ) * f u) * (y : ℂ) +
            ((1 / 2 : ℂ) * (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ)) ^ 2 * f u) * (y : ℂ) ^ 2) :=
      funext hBulk_eq
    rw [heq]
    have he : Differentiable ℝ (fun y : ℝ => phaseFactor s p.W u y) := by
      unfold phaseFactor PlaneSpec.W; fun_prop
    have hr : Differentiable ℝ (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.differentiable
    exact (he v).mul (by fun_prop)
  have hVΨ : DifferentiableAt ℝ (fun y : ℝ => (V u y : ℂ) * Ψ u y) v :=
    (hV.hasDerivAt.ofReal_comp.differentiableAt).mul hΨv
  change conjConstraint s p.W (fun x y => bulkElectric p α Ψ x y + (V x y : ℂ) * Ψ x y) u v = _
  rw [conjConstraint_add s p hBdiff hVΨ, bulkElectric_constraint_on_ker p s α hf u v,
    conjConstraint_mul_pot s p V Ψ u v hV hΨv, hker, mul_zero, zero_add]
  simp only [Ψ]
  ring

/-- **Exact kernel-preservation characterization for `rephasedHamiltonian` on `C²` profiles:**
For any `v`-differentiable real potential `V`, `rephasedHamiltonian p V α` maps every `C²` state
`e^{isW} f(u) ∈ ker G_s` into `ker G_s` iff `(α - s) γ g^{uu} = 0` and
`∂_v V(u, v) = -((α - s)² γ² g^{uv} u)` everywhere. -/
theorem rephasedHamiltonian_preserves_ker_iff (p : PlaneSpec) (V : ℝ → ℝ → ℝ)
    (hV : ∀ u, Differentiable ℝ (fun y : ℝ => V u y)) (s α : ℝ) :
    (∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ u v,
      conjConstraint s p.W
        (rephasedHamiltonian p V α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) ↔
      (α - s) * p.gam * p.guu = 0 ∧
        ∀ u v, deriv (fun y : ℝ => V u y) v = -((α - s) ^ 2 * p.gam ^ 2 * p.guv * u) := by
  constructor
  · intro hall
    have h1 (u v : ℝ) :
        (p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ) *
            (2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ)) +
          (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * (v : ℂ)) +
        (p.guv : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * (u : ℂ) +
        ((deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) = 0 := by
      have h := hall (fun _ => 1) contDiff_const u v
      rw [rephasedHamiltonian_constraint_on_ker p V s α contDiff_const (hV u v)] at h
      have h' := (mul_eq_zero.mp h).resolve_left (phaseFactor_ne_zero s p.W u v)
      simpa [deriv_const] using h'
    have hlin : (p.guu : ℂ) * ((s - α : ℝ) : ℂ) * (p.gam : ℂ) = 0 := by
      have hidC : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
      have hu := hall (fun x : ℝ => (x : ℂ)) hidC 0 0
      rw [rephasedHamiltonian_constraint_on_ker p V s α hidC (hV 0 0)] at hu
      have hu' := (mul_eq_zero.mp hu).resolve_left (phaseFactor_ne_zero s p.W 0 0)
      have hd : deriv (fun x : ℝ => (x : ℂ)) 0 = 1 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.deriv
      rw [hd] at hu'
      simp only [Complex.ofReal_zero, mul_zero, add_zero, mul_one] at hu'
      have hne : -I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      have hrew : (p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ) * -I) =
          (-I) * ((p.guu : ℂ) * ((s - α : ℝ) : ℂ) * (p.gam : ℂ)) := by ring
      rw [hrew] at hu'
      exact (mul_eq_zero.mp hu').resolve_left hne
    have hguu_zero : (α - s) * p.gam * p.guu = 0 := by
      have hR : p.guu * (s - α) * p.gam = 0 := by exact_mod_cast hlin
      nlinarith
    refine ⟨hguu_zero, fun u v => ?_⟩
    have hC := h1 u v
    have hC' : (((p.guu * (s - α) * p.gam) * (2 * (s - α) * p.c0 * u + (s - α) * p.gam * v) +
        p.guv * ((s - α) * p.gam) ^ 2 * u + deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) = 0 := by
      push_cast at hC ⊢; linear_combination hC
    have hR : (p.guu * (s - α) * p.gam) * (2 * (s - α) * p.c0 * u + (s - α) * p.gam * v) +
        p.guv * ((s - α) * p.gam) ^ 2 * u + deriv (fun y : ℝ => V u y) v = 0 :=
      Complex.ofReal_eq_zero.mp hC'
    have h0 : p.guu * (s - α) * p.gam = 0 := by linarith
    rw [h0, zero_mul, zero_add] at hR
    linarith
  · rintro ⟨hguu0, hdV⟩ f hf u v
    rw [rephasedHamiltonian_constraint_on_ker p V s α hf (hV u v), hdV u v]
    have hguuC : (p.guu : ℂ) * ((s - α : ℝ) : ℂ) * (p.gam : ℂ) = 0 := by
      have hR : p.guu * (s - α) * p.gam = 0 := by linarith
      exact_mod_cast hR
    have hmain :
        (p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ) *
            (-I * deriv f u + 2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
          (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * (v : ℂ) * f u) +
        (p.guv : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * (u : ℂ) * f u +
        ((-((α - s) ^ 2 * p.gam ^ 2 * p.guv * u) : ℝ) : ℂ) * f u = 0 := by
      push_cast at hguuC ⊢
      linear_combination
        (-I * deriv f u + 2 * ((s : ℂ) - (α : ℂ)) * (p.c0 : ℂ) * (u : ℂ) * f u +
          ((s : ℂ) - (α : ℂ)) * (p.gam : ℂ) * (v : ℂ) * f u) * hguuC
    rw [hmain, mul_zero]

/-- **Exact kernel-preservation characterization for `bulkHamiltonian` on `C²` profiles:**
For any `v`-differentiable real potential `V`, `bulkHamiltonian p V α` maps every `C²` state
`e^{isW} f(u) ∈ ker G_s` into `ker G_s` iff `s γ g^{uu} = 0` and
`∂_v V(u, v) = -(s γ (s γ - α κ) g^{uv} u)` everywhere. -/
theorem bulkHamiltonian_preserves_ker_iff (p : PlaneSpec) (V : ℝ → ℝ → ℝ)
    (hV : ∀ u, Differentiable ℝ (fun y : ℝ => V u y)) (s α : ℝ) :
    (∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ u v,
      conjConstraint s p.W
        (bulkHamiltonian p V α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) ↔
      s * p.gam * p.guu = 0 ∧
        ∀ u v, deriv (fun y : ℝ => V u y) v = -(s * p.gam * (s * p.gam - α * p.kap) * p.guv * u) := by
  constructor
  · intro hall
    have h1 (u v : ℝ) :
        (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ) *
            (2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ)) +
          ((s : ℂ) * (p.gam : ℂ)) ^ 2 * (v : ℂ)) +
        (p.guv : ℂ) * (s : ℂ) * (p.gam : ℂ) *
          ((s : ℂ) * (p.gam : ℂ) - (α : ℂ) * (p.kap : ℂ)) * (u : ℂ) +
        ((deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) = 0 := by
      have h := hall (fun _ => 1) contDiff_const u v
      rw [bulkHamiltonian_constraint_on_ker p V s α contDiff_const (hV u v)] at h
      have h' := (mul_eq_zero.mp h).resolve_left (phaseFactor_ne_zero s p.W u v)
      simpa [deriv_const] using h'
    have hlin : (p.guu : ℂ) * (s : ℂ) * (p.gam : ℂ) = 0 := by
      have hidC : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
      have hu := hall (fun x : ℝ => (x : ℂ)) hidC 0 0
      rw [bulkHamiltonian_constraint_on_ker p V s α hidC (hV 0 0)] at hu
      have hu' := (mul_eq_zero.mp hu).resolve_left (phaseFactor_ne_zero s p.W 0 0)
      have hd : deriv (fun x : ℝ => (x : ℂ)) 0 = 1 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.deriv
      rw [hd] at hu'
      simp only [Complex.ofReal_zero, mul_zero, add_zero, mul_one] at hu'
      have hne : -I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
      have hrew : (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ) * -I) =
          (-I) * ((p.guu : ℂ) * (s : ℂ) * (p.gam : ℂ)) := by ring
      rw [hrew] at hu'
      exact (mul_eq_zero.mp hu').resolve_left hne
    have hguu_zero : s * p.gam * p.guu = 0 := by
      have hR : p.guu * s * p.gam = 0 := by exact_mod_cast hlin
      nlinarith
    refine ⟨hguu_zero, fun u v => ?_⟩
    have hC := h1 u v
    have hC' : (((p.guu * s * p.gam) * (2 * (s - α) * p.c0 * u + s * p.gam * v) +
        p.guv * s * p.gam * (s * p.gam - α * p.kap) * u + deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) = 0 := by
      push_cast at hC ⊢; linear_combination hC
    have hR : (p.guu * s * p.gam) * (2 * (s - α) * p.c0 * u + s * p.gam * v) +
        p.guv * s * p.gam * (s * p.gam - α * p.kap) * u + deriv (fun y : ℝ => V u y) v = 0 :=
      Complex.ofReal_eq_zero.mp hC'
    have h0 : p.guu * s * p.gam = 0 := by linarith
    rw [h0, zero_mul, zero_add] at hR
    linarith
  · rintro ⟨hguu0, hdV⟩ f hf u v
    rw [bulkHamiltonian_constraint_on_ker p V s α hf (hV u v), hdV u v]
    have hguuC : (p.guu : ℂ) * (s : ℂ) * (p.gam : ℂ) = 0 := by
      have hR : p.guu * s * p.gam = 0 := by linarith
      exact_mod_cast hR
    have hmain :
        (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ) *
            (-I * deriv f u + 2 * ((s - α : ℝ) : ℂ) * (p.c0 : ℂ) * (u : ℂ) * f u) +
          ((s : ℂ) * (p.gam : ℂ)) ^ 2 * (v : ℂ) * f u) +
        (p.guv : ℂ) * (s : ℂ) * (p.gam : ℂ) *
          ((s : ℂ) * (p.gam : ℂ) - (α : ℂ) * (p.kap : ℂ)) * (u : ℂ) * f u +
        ((-(s * p.gam * (s * p.gam - α * p.kap) * p.guv * u) : ℝ) : ℂ) * f u = 0 := by
      push_cast
      linear_combination
        (-I * deriv f u + 2 * ((s : ℂ) - (α : ℂ)) * (p.c0 : ℂ) * (u : ℂ) * f u +
          (s : ℂ) * (p.gam : ℂ) * (v : ℂ) * f u) * hguuC
    rw [hmain, mul_zero]

/-! ### Full operator commutators `[H, G_s]` on `Smooth2` (`C³(ℝ²)`) -/

lemma du_eq_fderiv {Ψ : ℝ → ℝ → ℂ} {u v : ℝ}
    (hΨ : DifferentiableAt ℝ (Function.uncurry Ψ) (u, v)) :
    du Ψ u v = fderiv ℝ (Function.uncurry Ψ) (u, v) (1, 0) := by
  have hline : HasDerivAt (fun x : ℝ => ((x, v) : ℝ × ℝ)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  exact (hΨ.hasFDerivAt.comp_hasDerivAt u hline).deriv

lemma dv_eq_fderiv {Ψ : ℝ → ℝ → ℂ} {u v : ℝ}
    (hΨ : DifferentiableAt ℝ (Function.uncurry Ψ) (u, v)) :
    dv Ψ u v = fderiv ℝ (Function.uncurry Ψ) (u, v) (0, 1) := by
  have hline : HasDerivAt (fun y : ℝ => ((u, y) : ℝ × ℝ)) (0, 1) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  exact (hΨ.hasFDerivAt.comp_hasDerivAt v hline).deriv

lemma contDiff_du {n : ℕ} {Ψ : ℝ → ℝ → ℂ} (hΨ : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry Ψ)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry (du Ψ)) := by
  have heq : Function.uncurry (du Ψ) =
      fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (1, 0) := by
    funext ⟨u, v⟩
    exact du_eq_fderiv (hΨ.differentiable (by simp) (u, v))
  rw [heq]
  have hf : ContDiff ℝ (n : ℕ) (fderiv ℝ (Function.uncurry Ψ)) :=
    hΨ.fderiv_right (m := (n : ℕ)) (by norm_cast)
  exact hf.clm_apply contDiff_const

lemma contDiff_dv {n : ℕ} {Ψ : ℝ → ℝ → ℂ} (hΨ : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry Ψ)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry (dv Ψ)) := by
  have heq : Function.uncurry (dv Ψ) =
      fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (0, 1) := by
    funext ⟨u, v⟩
    exact dv_eq_fderiv (hΨ.differentiable (by simp) (u, v))
  rw [heq]
  have hf : ContDiff ℝ (n : ℕ) (fderiv ℝ (Function.uncurry Ψ)) :=
    hΨ.fderiv_right (m := (n : ℕ)) (by norm_cast)
  exact hf.clm_apply contDiff_const

/-- Schwarz symmetry `∂_u (∂_v Ψ) = ∂_v (∂_u Ψ)` for jointly `C²` functions on `ℝ²`. -/
lemma du_dv_comm {Ψ : ℝ → ℝ → ℂ} (hΨ : ContDiff ℝ 2 (Function.uncurry Ψ)) (u v : ℝ) :
    du (dv Ψ) u v = dv (du Ψ) u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry Ψ)) (u, v) :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (u, v)
  have h1 : du (dv Ψ) u v =
      fderiv ℝ (fderiv ℝ (Function.uncurry Ψ)) (u, v) (1, 0) (0, 1) := by
    have hdv_eq : Function.uncurry (dv Ψ) =
        fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (0, 1) := by
      funext ⟨x, y⟩; exact dv_eq_fderiv (hΨ.differentiable two_ne_zero (x, y))
    rw [du_eq_fderiv ((contDiff_dv (n := 1) hΨ).differentiable one_ne_zero (u, v)), hdv_eq]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : dv (du Ψ) u v =
      fderiv ℝ (fderiv ℝ (Function.uncurry Ψ)) (u, v) (0, 1) (1, 0) := by
    have hdu_eq : Function.uncurry (du Ψ) =
        fun q : ℝ × ℝ => fderiv ℝ (Function.uncurry Ψ) q (1, 0) := by
      funext ⟨x, y⟩; exact du_eq_fderiv (hΨ.differentiable two_ne_zero (x, y))
    rw [dv_eq_fderiv ((contDiff_du (n := 1) hΨ).differentiable one_ne_zero (u, v)), hdu_eq]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact (hΨ.contDiffAt.isSymmSndFDerivAt (by simp)) (1, 0) (0, 1)

lemma contDiff_PuOp_affine {n : ℕ} (a b c α : ℝ) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry Ψ)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry (PuOp (fun u v => a * u + b * v + c) α Ψ)) := by
  have heq : Function.uncurry (PuOp (fun u v => a * u + b * v + c) α Ψ) =
      fun q : ℝ × ℝ => -I * Function.uncurry (du Ψ) q -
        (α : ℂ) * ((a * q.1 + b * q.2 + c : ℝ) : ℂ) * Function.uncurry Ψ q := by
    funext ⟨u, v⟩; rfl
  rw [heq]
  have hdu := contDiff_du hΨ
  have hΨn : ContDiff ℝ (n : ℕ) (Function.uncurry Ψ) := hΨ.of_le (by norm_cast; omega)
  have hlin : ContDiff ℝ (n : ℕ) (fun q : ℝ × ℝ => ((a * q.1 + b * q.2 + c : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add contDiff_const)
  exact (contDiff_const.mul hdu).sub ((contDiff_const.mul hlin).mul hΨn)

lemma contDiff_PvOp_linear {n : ℕ} (a α : ℝ) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry Ψ)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry (PvOp (fun u _ => a * u) α Ψ)) := by
  have heq : Function.uncurry (PvOp (fun u _ => a * u) α Ψ) =
      fun q : ℝ × ℝ => -I * Function.uncurry (dv Ψ) q -
        (α : ℂ) * ((a * q.1 : ℝ) : ℂ) * Function.uncurry Ψ q := by
    funext ⟨u, v⟩; rfl
  rw [heq]
  have hdv := contDiff_dv hΨ
  have hΨn : ContDiff ℝ (n : ℕ) (Function.uncurry Ψ) := hΨ.of_le (by norm_cast; omega)
  have hlin : ContDiff ℝ (n : ℕ) (fun q : ℝ × ℝ => ((a * q.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
  exact (contDiff_const.mul hdv).sub ((contDiff_const.mul hlin).mul hΨn)

lemma contDiff_conjConstraint {n : ℕ} (s : ℝ) (p : PlaneSpec) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiff ℝ (n + 1 : ℕ) (Function.uncurry Ψ)) :
    ContDiff ℝ (n : ℕ) (Function.uncurry (conjConstraint s p.W Ψ)) := by
  have heq : Function.uncurry (conjConstraint s p.W Ψ) =
      fun q : ℝ × ℝ => Function.uncurry (dv Ψ) q -
        I * (s : ℂ) * ((p.gam * q.1 : ℝ) : ℂ) * Function.uncurry Ψ q := by
    funext ⟨u, v⟩
    change conjConstraint s p.W Ψ u v = dv Ψ u v - I * (s : ℂ) * ((p.gam * u : ℝ) : ℂ) * Ψ u v
    unfold conjConstraint
    rw [(hasDerivAt_W_v p u v).deriv]
  rw [heq]
  have hdv := contDiff_dv hΨ
  have hΨn : ContDiff ℝ (n : ℕ) (Function.uncurry Ψ) := hΨ.of_le (by norm_cast; omega)
  have hlin : ContDiff ℝ (n : ℕ) (fun q : ℝ × ℝ => ((p.gam * q.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)
  exact hdv.sub ((contDiff_const.mul hlin).mul hΨn)

/-- Elementary first-order commutator `[PuOp (a u + b v) α, G_s] Ψ = (α b - s γ) Ψ` on `C²(ℝ²)`. -/
lemma comm_PuOp_conjConstraint (p : PlaneSpec) (a b α s : ℝ) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiff ℝ 2 (Function.uncurry Ψ)) (u v : ℝ) :
    opComm (PuOp (fun x y => a * x + b * y) α) (conjConstraint s p.W) Ψ u v =
      (((α * b - s * p.gam : ℝ) : ℂ)) * Ψ u v := by
  have hΨu (y : ℝ) : Differentiable ℝ (fun x : ℝ => Ψ x y) :=
    (hΨ.differentiable two_ne_zero).comp (differentiable_id.prodMk (differentiable_const y))
  have hΨv (x : ℝ) : Differentiable ℝ (fun y : ℝ => Ψ x y) :=
    (hΨ.differentiable two_ne_zero).comp ((differentiable_const x).prodMk differentiable_id)
  have hdu_diff : Differentiable ℝ (fun y : ℝ => du Ψ u y) :=
    ((contDiff_du (n := 1) hΨ).differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id)
  have hdv_diff : Differentiable ℝ (fun x : ℝ => dv Ψ x v) :=
    ((contDiff_dv (n := 1) hΨ).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v))
  have hG_eq : conjConstraint s p.W Ψ =
      fun x y => dv Ψ x y - I * (s : ℂ) * ((p.gam * x : ℝ) : ℂ) * Ψ x y := by
    funext x y; unfold conjConstraint; rw [(hasDerivAt_W_v p x y).deriv]
  have hduG : du (conjConstraint s p.W Ψ) u v =
      du (dv Ψ) u v -
        (I * (s : ℂ) * (p.gam : ℂ) * Ψ u v + I * (s : ℂ) * ((p.gam * u : ℝ) : ℂ) * du Ψ u v) := by
    rw [hG_eq]
    have h1 : HasDerivAt (fun x : ℝ => dv Ψ x v) (du (dv Ψ) u v) u := (hdv_diff u).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ => I * (s : ℂ) * ((p.gam * x : ℝ) : ℂ))
        (I * (s : ℂ) * (p.gam : ℂ)) u := by
      have hr : HasDerivAt (fun x : ℝ => ((p.gam * x : ℝ) : ℂ)) (p.gam : ℂ) u := by
        simpa using ((hasDerivAt_id u).const_mul p.gam).ofReal_comp
      exact hr.const_mul (I * (s : ℂ))
    exact (h1.sub (hlin.mul (hΨu v u).hasDerivAt)).deriv
  have hdvP : dv (PuOp (fun x y => a * x + b * y) α Ψ) u v =
      -I * dv (du Ψ) u v -
        ((α : ℂ) * (b : ℂ) * Ψ u v + (α : ℂ) * ((a * u + b * v : ℝ) : ℂ) * dv Ψ u v) := by
    unfold PuOp
    have h1 : HasDerivAt (fun y : ℝ => -I * du Ψ u y) (-I * dv (du Ψ) u v) v :=
      (hdu_diff v).hasDerivAt.const_mul (-I)
    have hlin : HasDerivAt (fun y : ℝ => (α : ℂ) * ((a * u + b * y : ℝ) : ℂ))
        ((α : ℂ) * (b : ℂ)) v := by
      have hr : HasDerivAt (fun y : ℝ => ((a * u + b * y : ℝ) : ℂ)) (b : ℂ) v := by
        simpa using ((hasDerivAt_const v (a * u)).add ((hasDerivAt_id v).const_mul b)).ofReal_comp
      exact hr.const_mul (α : ℂ)
    exact (h1.sub (hlin.mul (hΨv u v).hasDerivAt)).deriv
  unfold opComm
  change (-I * du (conjConstraint s p.W Ψ) u v -
      (α : ℂ) * ((a * u + b * v : ℝ) : ℂ) * conjConstraint s p.W Ψ u v) -
    (dv (PuOp (fun x y => a * x + b * y) α Ψ) u v -
      I * (s : ℂ) * ((deriv (fun y : ℝ => p.W u y) v : ℝ) : ℂ) *
        PuOp (fun x y => a * x + b * y) α Ψ u v) = _
  rw [hduG, hdvP, du_dv_comm hΨ u v, (hasDerivAt_W_v p u v).deriv]
  unfold PuOp conjConstraint
  rw [(hasDerivAt_W_v p u v).deriv]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination ((s : ℂ) * (p.gam : ℂ) * Ψ u v) * Complex.I_sq

/-- Elementary first-order commutator `[PvOp (a u) α, G_s] Ψ = 0` on `C²(ℝ²)`. -/
lemma comm_PvOp_conjConstraint (p : PlaneSpec) (a α s : ℝ) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : ContDiff ℝ 2 (Function.uncurry Ψ)) (u v : ℝ) :
    opComm (PvOp (fun x _ => a * x) α) (conjConstraint s p.W) Ψ u v = 0 := by
  have hΨv : Differentiable ℝ (fun y : ℝ => Ψ u y) :=
    (hΨ.differentiable two_ne_zero).comp ((differentiable_const u).prodMk differentiable_id)
  have hdv_diff : Differentiable ℝ (fun y : ℝ => dv Ψ u y) :=
    ((contDiff_dv (n := 1) hΨ).differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id)
  have hG_eq : conjConstraint s p.W Ψ =
      fun x y => dv Ψ x y - I * (s : ℂ) * ((p.gam * x : ℝ) : ℂ) * Ψ x y := by
    funext x y; unfold conjConstraint; rw [(hasDerivAt_W_v p x y).deriv]
  have hdvG : dv (conjConstraint s p.W Ψ) u v =
      dv (dv Ψ) u v - I * (s : ℂ) * ((p.gam * u : ℝ) : ℂ) * dv Ψ u v := by
    rw [hG_eq]
    exact ((hdv_diff v).hasDerivAt.sub ((hΨv v).hasDerivAt.const_mul _)).deriv
  have hdvP : dv (PvOp (fun x _ => a * x) α Ψ) u v =
      -I * dv (dv Ψ) u v - (α : ℂ) * ((a * u : ℝ) : ℂ) * dv Ψ u v := by
    unfold PvOp
    exact (((hdv_diff v).hasDerivAt.const_mul (-I)).sub ((hΨv v).hasDerivAt.const_mul _)).deriv
  unfold opComm
  change (-I * dv (conjConstraint s p.W Ψ) u v -
      (α : ℂ) * ((a * u : ℝ) : ℂ) * conjConstraint s p.W Ψ u v) -
    (dv (PvOp (fun x _ => a * x) α Ψ) u v -
      I * (s : ℂ) * ((deriv (fun y : ℝ => p.W u y) v : ℝ) : ℂ) *
        PvOp (fun x _ => a * x) α Ψ u v) = 0
  rw [hdvG, hdvP, (hasDerivAt_W_v p u v).deriv]
  unfold PvOp conjConstraint
  rw [(hasDerivAt_W_v p u v).deriv]
  ring

/-- Exact commutator `[electricOp p (a u + b v) (c u) α, G_s] Ψ = (α b - s γ) (g^{uu} P_u Ψ + g^{uv} P_v Ψ)`
on `Smooth2` (`C³(ℝ²)`) wavefunctions. -/
lemma electricOp_comm_conjConstraint (p : PlaneSpec) (a b c α s : ℝ) {Ψ : ℝ → ℝ → ℂ}
    (hΨ : Smooth2 Ψ) (u v : ℝ) :
    opComm (electricOp p (fun x y => a * x + b * y) (fun x _ => c * x) α)
        (conjConstraint s p.W) Ψ u v =
      (((α * b - s * p.gam : ℝ) : ℂ)) *
        ((p.guu : ℂ) * PuOp (fun x y => a * x + b * y) α Ψ u v +
         (p.guv : ℂ) * PvOp (fun x _ => c * x) α Ψ u v) := by
  let Pu := PuOp (fun x y => a * x + b * y) α
  let Pv := PvOp (fun x _ => c * x) α
  let G := conjConstraint s p.W
  let K : ℂ := ((α * b - s * p.gam : ℝ) : ℂ)
  have hΨ2 : ContDiff ℝ 2 (Function.uncurry Ψ) := hΨ.of_le (by norm_num)
  have hPu2 : ContDiff ℝ 2 (Function.uncurry (Pu Ψ)) := by
    simpa [Pu] using contDiff_PuOp_affine (n := 2) a b 0 α hΨ
  have hPv2 : ContDiff ℝ 2 (Function.uncurry (Pv Ψ)) := contDiff_PvOp_linear (n := 2) c α hΨ
  have hG2 : ContDiff ℝ 2 (Function.uncurry (G Ψ)) := contDiff_conjConstraint (n := 2) s p hΨ
  have hPu_comm (Φ : ℝ → ℝ → ℂ) (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (x y : ℝ) :
      Pu (G Φ) x y = G (Pu Φ) x y + K * Φ x y := by
    have hc := comm_PuOp_conjConstraint p a b α s hΦ x y
    unfold opComm at hc
    linear_combination hc
  have hPv_comm (Φ : ℝ → ℝ → ℂ) (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (x y : ℝ) :
      Pv (G Φ) x y = G (Pv Φ) x y := by
    have hc := comm_PvOp_conjConstraint p c α s hΦ x y
    unfold opComm at hc
    linear_combination hc
  have hPu_add (Φ₁ Φ₂ : ℝ → ℝ → ℂ) (h₁ : DifferentiableAt ℝ (fun x => Φ₁ x v) u)
      (h₂ : DifferentiableAt ℝ (fun x => Φ₂ x v) u) :
      Pu (fun x y => Φ₁ x y + Φ₂ x y) u v = Pu Φ₁ u v + Pu Φ₂ u v := by
    unfold Pu PuOp du; dsimp only; rw [(h₁.hasDerivAt.fun_add h₂.hasDerivAt).deriv]; ring
  have hPu_smul (Φ : ℝ → ℝ → ℂ) (hΦ : DifferentiableAt ℝ (fun x => Φ x v) u) :
      Pu (fun x y => K * Φ x y) u v = K * Pu Φ u v := by
    unfold Pu PuOp du; dsimp only; rw [(hΦ.hasDerivAt.const_mul K).deriv]; ring
  have hPv_add (Φ₁ Φ₂ : ℝ → ℝ → ℂ) (h₁ : DifferentiableAt ℝ (fun y => Φ₁ u y) v)
      (h₂ : DifferentiableAt ℝ (fun y => Φ₂ u y) v) :
      Pv (fun x y => Φ₁ x y + Φ₂ x y) u v = Pv Φ₁ u v + Pv Φ₂ u v := by
    unfold Pv PvOp dv; dsimp only; rw [(h₁.hasDerivAt.fun_add h₂.hasDerivAt).deriv]; ring
  have hPv_smul (Φ : ℝ → ℝ → ℂ) (hΦ : DifferentiableAt ℝ (fun y => Φ u y) v) :
      Pv (fun x y => K * Φ x y) u v = K * Pv Φ u v := by
    unfold Pv PvOp dv; dsimp only; rw [(hΦ.hasDerivAt.const_mul K).deriv]; ring
  have hd_G_Pu_u : DifferentiableAt ℝ (fun x : ℝ => G (Pu Ψ) x v) u :=
    ((contDiff_conjConstraint (n := 1) s p hPu2).differentiable one_ne_zero).comp
      (differentiable_id.prodMk (differentiable_const v)) u
  have hd_G_Pu_v : DifferentiableAt ℝ (fun y : ℝ => G (Pu Ψ) u y) v :=
    ((contDiff_conjConstraint (n := 1) s p hPu2).differentiable one_ne_zero).comp
      ((differentiable_const u).prodMk differentiable_id) v
  have hd_Ψ_u : DifferentiableAt ℝ (fun x : ℝ => Ψ x v) u :=
    (hΨ2.differentiable two_ne_zero).comp (differentiable_id.prodMk (differentiable_const v)) u
  have hd_Ψ_v : DifferentiableAt ℝ (fun y : ℝ => Ψ u y) v :=
    (hΨ2.differentiable two_ne_zero).comp ((differentiable_const u).prodMk differentiable_id) v
  have hPuPu : Pu (Pu (G Ψ)) u v - G (Pu (Pu Ψ)) u v = 2 * K * Pu Ψ u v := by
    have hstep1 : Pu (G Ψ) = fun x y => G (Pu Ψ) x y + K * Ψ x y := funext fun x => funext fun y =>
      hPu_comm Ψ hΨ2 x y
    rw [hstep1, hPu_add (G (Pu Ψ)) (fun x y => K * Ψ x y) hd_G_Pu_u (hd_Ψ_u.const_mul K),
      hPu_smul Ψ hd_Ψ_u, hPu_comm (Pu Ψ) hPu2 u v]
    ring
  have hPuPv : Pu (Pv (G Ψ)) u v - G (Pu (Pv Ψ)) u v = K * Pv Ψ u v := by
    have hstep1 : Pv (G Ψ) = G (Pv Ψ) := funext fun x => funext fun y => hPv_comm Ψ hΨ2 x y
    rw [hstep1, hPu_comm (Pv Ψ) hPv2 u v]
    ring
  have hPvPu : Pv (Pu (G Ψ)) u v - G (Pv (Pu Ψ)) u v = K * Pv Ψ u v := by
    have hstep1 : Pu (G Ψ) = fun x y => G (Pu Ψ) x y + K * Ψ x y := funext fun x => funext fun y =>
      hPu_comm Ψ hΨ2 x y
    rw [hstep1, hPv_add (G (Pu Ψ)) (fun x y => K * Ψ x y) hd_G_Pu_v (hd_Ψ_v.const_mul K),
      hPv_smul Ψ hd_Ψ_v, hPv_comm (Pu Ψ) hPu2 u v]
    ring
  have hPvPv : Pv (Pv (G Ψ)) u v - G (Pv (Pv Ψ)) u v = 0 := by
    have hstep1 : Pv (G Ψ) = G (Pv Ψ) := funext fun x => funext fun y => hPv_comm Ψ hΨ2 x y
    rw [hstep1, hPv_comm (Pv Ψ) hPv2 u v, sub_self]
  have hPuPu1 : ContDiff ℝ 1 (Function.uncurry (Pu (Pu Ψ))) := by
    simpa [Pu] using contDiff_PuOp_affine (n := 1) a b 0 α hPu2
  have hPuPv1 : ContDiff ℝ 1 (Function.uncurry (Pu (Pv Ψ))) := by
    simpa [Pu] using contDiff_PuOp_affine (n := 1) a b 0 α hPv2
  have hPvPu1 : ContDiff ℝ 1 (Function.uncurry (Pv (Pu Ψ))) := contDiff_PvOp_linear (n := 1) c α hPu2
  have hPvPv1 : ContDiff ℝ 1 (Function.uncurry (Pv (Pv Ψ))) := contDiff_PvOp_linear (n := 1) c α hPv2
  have hd_el : G (electricOp p (fun x y => a * x + b * y) (fun x _ => c * x) α Ψ) u v =
      (1 / 2 : ℂ) *
        ((p.guu : ℂ) * G (Pu (Pu Ψ)) u v +
         (p.guv : ℂ) * (G (Pu (Pv Ψ)) u v + G (Pv (Pu Ψ)) u v) +
         (p.gvv : ℂ) * G (Pv (Pv Ψ)) u v) := by
    have hGsmul (z : ℂ) (Φ : ℝ → ℝ → ℂ) (hΦ : DifferentiableAt ℝ (fun y => Φ u y) v) :
        G (fun x y => z * Φ x y) u v = z * G Φ u v := by
      unfold G conjConstraint dv; dsimp only; rw [(hΦ.hasDerivAt.const_mul z).deriv]; ring
    have hGadd (Φ₁ Φ₂ : ℝ → ℝ → ℂ) (h₁ : DifferentiableAt ℝ (fun y => Φ₁ u y) v)
        (h₂ : DifferentiableAt ℝ (fun y => Φ₂ u y) v) :
        G (fun x y => Φ₁ x y + Φ₂ x y) u v = G Φ₁ u v + G Φ₂ u v :=
      conjConstraint_add s p h₁ h₂
    have hv1 (Φ : ℝ → ℝ → ℂ) (hΦ : ContDiff ℝ 1 (Function.uncurry Φ)) :
        DifferentiableAt ℝ (fun y => Φ u y) v :=
      (hΦ.differentiable one_ne_zero).comp ((differentiable_const u).prodMk differentiable_id) v
    have h1 := hv1 _ hPuPu1
    have h2 := hv1 _ hPuPv1
    have h3 := hv1 _ hPvPu1
    have h4 := hv1 _ hPvPv1
    change G (fun x y => (1 / 2 : ℂ) *
      ((p.guu : ℂ) * Pu (Pu Ψ) x y +
       (p.guv : ℂ) * (Pu (Pv Ψ) x y + Pv (Pu Ψ) x y) +
       (p.gvv : ℂ) * Pv (Pv Ψ) x y)) u v = _
    rw [hGsmul (1 / 2 : ℂ) _ (((h1.const_mul _).fun_add ((h2.fun_add h3).const_mul _)).fun_add (h4.const_mul _)),
      hGadd _ _ ((h1.const_mul _).fun_add ((h2.fun_add h3).const_mul _)) (h4.const_mul _),
      hGadd _ _ (h1.const_mul _) ((h2.fun_add h3).const_mul _),
      hGsmul (p.guu : ℂ) _ h1, hGsmul (p.guv : ℂ) _ (h2.fun_add h3), hGsmul (p.gvv : ℂ) _ h4,
      hGadd _ _ h2 h3]
  unfold opComm
  change electricOp p (fun x y => a * x + b * y) (fun x _ => c * x) α (G Ψ) u v -
      G (electricOp p (fun x y => a * x + b * y) (fun x _ => c * x) α Ψ) u v = _
  rw [hd_el]
  unfold electricOp
  change (1 / 2 : ℂ) *
      ((p.guu : ℂ) * Pu (Pu (G Ψ)) u v +
       (p.guv : ℂ) * (Pu (Pv (G Ψ)) u v + Pv (Pu (G Ψ)) u v) +
       (p.gvv : ℂ) * Pv (Pv (G Ψ)) u v) -
    (1 / 2 : ℂ) *
      ((p.guu : ℂ) * G (Pu (Pu Ψ)) u v +
       (p.guv : ℂ) * (G (Pu (Pv Ψ)) u v + G (Pv (Pu Ψ)) u v) +
       (p.gvv : ℂ) * G (Pv (Pv Ψ)) u v) = _
  linear_combination
    ((1 / 2 : ℂ) * (p.guu : ℂ)) * hPuPu +
    ((1 / 2 : ℂ) * (p.guv : ℂ)) * hPuPv +
    ((1 / 2 : ℂ) * (p.guv : ℂ)) * hPvPu +
    ((1 / 2 : ℂ) * (p.gvv : ℂ)) * hPvPv

/-- **Exact full commutator `[H_α^reph, G_s] Ψ` on `Smooth2` (`C³(ℝ²)`):**
for any `v`-differentiable real potential `V` and `Smooth2 Ψ`,
`[H_α^reph, G_s] Ψ = (α - s) γ (g^{uu} P_u^reph Ψ + g^{uv} P_v^reph Ψ) - (∂_v V) Ψ`. -/
theorem comm_rephasedHamiltonian_conjConstraint (p : PlaneSpec) (V : ℝ → ℝ → ℝ) (α s : ℝ)
    {Ψ : ℝ → ℝ → ℂ} (hΨ : Smooth2 Ψ) {u v : ℝ}
    (hV : DifferentiableAt ℝ (fun y : ℝ => V u y) v) :
    opComm (rephasedHamiltonian p V α) (conjConstraint s p.W) Ψ u v =
      (((α - s) * p.gam : ℝ) : ℂ) *
        ((p.guu : ℂ) * PuOp (fun x y => 2 * p.c0 * x + p.gam * y) α Ψ u v +
         (p.guv : ℂ) * PvOp (fun x _ => p.gam * x) α Ψ u v) -
      ((deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) * Ψ u v := by
  have hΨv : DifferentiableAt ℝ (fun y => Ψ u y) v :=
    (hΨ.differentiable (by norm_num)).comp ((differentiable_const u).prodMk differentiable_id) v
  have hR1 : ContDiff ℝ 1 (Function.uncurry (rephasedElectric p α Ψ)) := by
    have hPu2 := contDiff_PuOp_affine (n := 2) (2 * p.c0) p.gam 0 α hΨ
    have hPv2 := contDiff_PvOp_linear (n := 2) p.gam α hΨ
    have h1 : ContDiff ℝ 1 (Function.uncurry (PuOp (fun x y => 2 * p.c0 * x + p.gam * y) α
        (PuOp (fun x y => 2 * p.c0 * x + p.gam * y) α Ψ))) := by
      simpa using contDiff_PuOp_affine (n := 1) (2 * p.c0) p.gam 0 α hPu2
    have h2 : ContDiff ℝ 1 (Function.uncurry (PuOp (fun x y => 2 * p.c0 * x + p.gam * y) α
        (PvOp (fun x _ => p.gam * x) α Ψ))) := by
      simpa using contDiff_PuOp_affine (n := 1) (2 * p.c0) p.gam 0 α hPv2
    have h3 : ContDiff ℝ 1 (Function.uncurry (PvOp (fun x _ => p.gam * x) α
        (PuOp (fun x y => 2 * p.c0 * x + p.gam * y) α Ψ))) := by
      simpa using contDiff_PvOp_linear (n := 1) p.gam α hPu2
    have h4 := contDiff_PvOp_linear (n := 1) p.gam α hPv2
    exact contDiff_const.mul (((contDiff_const.mul h1).add (contDiff_const.mul (h2.add h3))).add
      (contDiff_const.mul h4))
  have hRv : DifferentiableAt ℝ (fun y => rephasedElectric p α Ψ u y) v :=
    (hR1.differentiable one_ne_zero).comp ((differentiable_const u).prodMk differentiable_id) v
  have hVΨv : DifferentiableAt ℝ (fun y => (V u y : ℂ) * Ψ u y) v :=
    (hV.hasDerivAt.ofReal_comp.differentiableAt).mul hΨv
  have hel := electricOp_comm_conjConstraint p (2 * p.c0) p.gam p.gam α s hΨ u v
  unfold opComm at hel ⊢
  change (rephasedElectric p α (conjConstraint s p.W Ψ) u v +
      (V u v : ℂ) * conjConstraint s p.W Ψ u v) -
    conjConstraint s p.W (fun x y => rephasedElectric p α Ψ x y + (V x y : ℂ) * Ψ x y) u v = _
  rw [conjConstraint_add s p hRv hVΨv, conjConstraint_mul_pot s p V Ψ u v hV hΨv]
  have hsub : ((α * p.gam - s * p.gam : ℝ) : ℂ) = (((α - s) * p.gam : ℝ) : ℂ) := by
    congr 1; ring
  rw [hsub] at hel
  change rephasedElectric p α (conjConstraint s p.W Ψ) u v -
      conjConstraint s p.W (rephasedElectric p α Ψ) u v = _ at hel
  linear_combination hel

/-- **Exact full commutator `[H_α^bulk, G_s] Ψ` on `Smooth2` (`C³(ℝ²)`):**
for any `v`-differentiable real potential `V` and `Smooth2 Ψ`,
`[H_α^bulk, G_s] Ψ = -s γ (g^{uu} P_u^bulk Ψ + g^{uv} P_v^bulk Ψ) - (∂_v V) Ψ`. -/
theorem comm_bulkHamiltonian_conjConstraint (p : PlaneSpec) (V : ℝ → ℝ → ℝ) (α s : ℝ)
    {Ψ : ℝ → ℝ → ℂ} (hΨ : Smooth2 Ψ) {u v : ℝ}
    (hV : DifferentiableAt ℝ (fun y : ℝ => V u y) v) :
    opComm (bulkHamiltonian p V α) (conjConstraint s p.W) Ψ u v =
      ((-s * p.gam : ℝ) : ℂ) *
        ((p.guu : ℂ) * PuOp (fun x _ => 2 * p.c0 * x) α Ψ u v +
         (p.guv : ℂ) * PvOp (fun x _ => p.kap * x) α Ψ u v) -
      ((deriv (fun y : ℝ => V u y) v : ℝ) : ℂ) * Ψ u v := by
  have hΨv : DifferentiableAt ℝ (fun y => Ψ u y) v :=
    (hΨ.differentiable (by norm_num)).comp ((differentiable_const u).prodMk differentiable_id) v
  have hB1 : ContDiff ℝ 1 (Function.uncurry (bulkElectric p α Ψ)) := by
    have hPu2 : ContDiff ℝ 2 (Function.uncurry (PuOp (fun x _ => 2 * p.c0 * x) α Ψ)) := by
      simpa using contDiff_PuOp_affine (n := 2) (2 * p.c0) 0 0 α hΨ
    have hPv2 := contDiff_PvOp_linear (n := 2) p.kap α hΨ
    have h1 : ContDiff ℝ 1 (Function.uncurry (PuOp (fun x _ => 2 * p.c0 * x) α
        (PuOp (fun x _ => 2 * p.c0 * x) α Ψ))) := by
      simpa using contDiff_PuOp_affine (n := 1) (2 * p.c0) 0 0 α hPu2
    have h2 : ContDiff ℝ 1 (Function.uncurry (PuOp (fun x _ => 2 * p.c0 * x) α
        (PvOp (fun x _ => p.kap * x) α Ψ))) := by
      simpa using contDiff_PuOp_affine (n := 1) (2 * p.c0) 0 0 α hPv2
    have h3 : ContDiff ℝ 1 (Function.uncurry (PvOp (fun x _ => p.kap * x) α
        (PuOp (fun x _ => 2 * p.c0 * x) α Ψ))) := by
      simpa using contDiff_PvOp_linear (n := 1) p.kap α hPu2
    have h4 := contDiff_PvOp_linear (n := 1) p.kap α hPv2
    exact contDiff_const.mul (((contDiff_const.mul h1).add (contDiff_const.mul (h2.add h3))).add
      (contDiff_const.mul h4))
  have hBv : DifferentiableAt ℝ (fun y => bulkElectric p α Ψ u y) v :=
    (hB1.differentiable one_ne_zero).comp ((differentiable_const u).prodMk differentiable_id) v
  have hVΨv : DifferentiableAt ℝ (fun y => (V u y : ℂ) * Ψ u y) v :=
    (hV.hasDerivAt.ofReal_comp.differentiableAt).mul hΨv
  have hel := electricOp_comm_conjConstraint p (2 * p.c0) 0 p.kap α s hΨ u v
  unfold opComm at hel ⊢
  change (bulkElectric p α (conjConstraint s p.W Ψ) u v +
      (V u v : ℂ) * conjConstraint s p.W Ψ u v) -
    conjConstraint s p.W (fun x y => bulkElectric p α Ψ x y + (V x y : ℂ) * Ψ x y) u v = _
  rw [conjConstraint_add s p hBv hVΨv, conjConstraint_mul_pot s p V Ψ u v hV hΨv]
  have hsub : ((α * 0 - s * p.gam : ℝ) : ℂ) = ((-s * p.gam : ℝ) : ℂ) := by congr 1; ring
  rw [hsub] at hel
  have heq_el : electricOp p (fun x y => 2 * p.c0 * x + 0 * y) (fun x _ => p.kap * x) α =
      bulkElectric p α := by
    funext Φ x y; simp [bulkElectric, electricOp, PuOp, PvOp]
  rw [heq_el] at hel
  have hPu0 : PuOp (fun x y => 2 * p.c0 * x + 0 * y) α = PuOp (fun x _ => 2 * p.c0 * x) α := by
    funext Φ x y; simp [PuOp]
  rw [hPu0] at hel
  linear_combination hel

/-- **Exact full-commutation iff characterization for `rephasedHamiltonian` on `Smooth2`:**
For any `v`-differentiable real potential `V`, `[H_α^reph, G_s] = 0` on all `Smooth2` (`C³(ℝ²)`)
wavefunctions iff `∂_v V ≡ 0` and `(α = s ∨ γ = 0 ∨ (g^{uu} = 0 ∧ g^{uv} = 0))`. -/
theorem rephasedHamiltonian_commutes_iff (p : PlaneSpec) (V : ℝ → ℝ → ℝ)
    (hV : ∀ u, Differentiable ℝ (fun y : ℝ => V u y)) (α s : ℝ) :
    (∀ Ψ : ℝ → ℝ → ℂ, Smooth2 Ψ → ∀ u v,
      opComm (rephasedHamiltonian p V α) (conjConstraint s p.W) Ψ u v = 0) ↔
      (∀ u v, deriv (fun y : ℝ => V u y) v = 0) ∧
        (α = s ∨ p.gam = 0 ∨ (p.guu = 0 ∧ p.guv = 0)) := by
  constructor
  · intro hall
    have hconst : Smooth2 (fun _ _ => (1 : ℂ)) := contDiff_const
    have hcoordU : Smooth2 (fun x _ => (x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hcoordV : Smooth2 (fun _ y => (y : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have h1 := hall _ hconst 0 0
    have hu := hall _ hcoordU 0 0
    have hv := hall _ hcoordV 0 0
    rw [comm_rephasedHamiltonian_conjConstraint p V α s hconst (hV 0 0)] at h1
    rw [comm_rephasedHamiltonian_conjConstraint p V α s hcoordU (hV 0 0)] at hu
    rw [comm_rephasedHamiltonian_conjConstraint p V α s hcoordV (hV 0 0)] at hv
    have hduU : du (fun x _ => (x : ℂ)) 0 0 = 1 := by
      simpa [du] using (hasDerivAt_id (0 : ℝ)).ofReal_comp.deriv
    have hdvV : dv (fun _ y => (y : ℂ)) 0 0 = 1 := by
      simpa [dv] using (hasDerivAt_id (0 : ℝ)).ofReal_comp.deriv
    simp only [PuOp, PvOp, du, dv, deriv_const, mul_zero, sub_zero, add_zero, mul_one,
      Complex.ofReal_zero] at h1
    have hguu : ((α - s) * p.gam * p.guu : ℝ) = 0 := by
      simp only [PuOp, PvOp, hduU, dv, deriv_const, mul_zero, sub_zero, add_zero,
        mul_one, Complex.ofReal_zero] at hu
      have hC : (-I) * ((((α - s) * p.gam * p.guu : ℝ) : ℂ)) = 0 := by
        push_cast at hu ⊢; linear_combination hu
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
    have hguv : ((α - s) * p.gam * p.guv : ℝ) = 0 := by
      simp only [PuOp, PvOp, hdvV, du, deriv_const, mul_zero, sub_zero, zero_add,
        mul_one, Complex.ofReal_zero] at hv
      have hC : (-I) * ((((α - s) * p.gam * p.guv : ℝ) : ℂ)) = 0 := by
        push_cast at hv ⊢; linear_combination hv
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
    have hcase : α = s ∨ p.gam = 0 ∨ (p.guu = 0 ∧ p.guv = 0) := by
      by_cases h1 : (α - s) * p.gam = 0
      · rcases mul_eq_zero.mp h1 with hsub | hgam
        · exact Or.inl (sub_eq_zero.mp hsub)
        · exact Or.inr (Or.inl hgam)
      · exact Or.inr (Or.inr ⟨(mul_eq_zero.mp hguu).resolve_left h1,
          (mul_eq_zero.mp hguv).resolve_left h1⟩)
    refine ⟨fun u v => ?_, hcase⟩
    have hc := hall _ hconst u v
    rw [comm_rephasedHamiltonian_conjConstraint p V α s hconst (hV u v)] at hc
    have hzero : (((α - s) * p.gam : ℝ) : ℂ) *
        ((p.guu : ℂ) * PuOp (fun x y => 2 * p.c0 * x + p.gam * y) α (fun _ _ => 1) u v +
         (p.guv : ℂ) * PvOp (fun x _ => p.gam * x) α (fun _ _ => 1) u v) = 0 := by
      rcases hcase with rfl | hgam | ⟨h0, h0'⟩
      · simp
      · simp [hgam]
      · simp [h0, h0']
    rw [hzero, zero_sub, neg_eq_zero, mul_one] at hc
    exact Complex.ofReal_eq_zero.mp hc
  · rintro ⟨hdV, hcase⟩ Ψ hΨ u v
    rw [comm_rephasedHamiltonian_conjConstraint p V α s hΨ (hV u v), hdV u v]
    rcases hcase with rfl | hgam | ⟨h0, h0'⟩ <;> simp [*]

/-- **Exact full-commutation iff characterization for `bulkHamiltonian` on `Smooth2`:**
For any `v`-differentiable real potential `V`, `[H_α^bulk, G_s] = 0` on all `Smooth2` (`C³(ℝ²)`)
wavefunctions iff `∂_v V ≡ 0` and `(s = 0 ∨ γ = 0 ∨ (g^{uu} = 0 ∧ g^{uv} = 0))`. -/
theorem bulkHamiltonian_commutes_iff (p : PlaneSpec) (V : ℝ → ℝ → ℝ)
    (hV : ∀ u, Differentiable ℝ (fun y : ℝ => V u y)) (α s : ℝ) :
    (∀ Ψ : ℝ → ℝ → ℂ, Smooth2 Ψ → ∀ u v,
      opComm (bulkHamiltonian p V α) (conjConstraint s p.W) Ψ u v = 0) ↔
      (∀ u v, deriv (fun y : ℝ => V u y) v = 0) ∧
        (s = 0 ∨ p.gam = 0 ∨ (p.guu = 0 ∧ p.guv = 0)) := by
  constructor
  · intro hall
    have hconst : Smooth2 (fun _ _ => (1 : ℂ)) := contDiff_const
    have hcoordU : Smooth2 (fun x _ => (x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hcoordV : Smooth2 (fun _ y => (y : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    have hu := hall _ hcoordU 0 0
    have hv := hall _ hcoordV 0 0
    rw [comm_bulkHamiltonian_conjConstraint p V α s hcoordU (hV 0 0)] at hu
    rw [comm_bulkHamiltonian_conjConstraint p V α s hcoordV (hV 0 0)] at hv
    have hduU : du (fun x _ => (x : ℂ)) 0 0 = 1 := by
      simpa [du] using (hasDerivAt_id (0 : ℝ)).ofReal_comp.deriv
    have hdvV : dv (fun _ y => (y : ℂ)) 0 0 = 1 := by
      simpa [dv] using (hasDerivAt_id (0 : ℝ)).ofReal_comp.deriv
    have hguu : (s * p.gam * p.guu : ℝ) = 0 := by
      simp only [PuOp, PvOp, hduU, dv, deriv_const, mul_zero, sub_zero, add_zero,
        mul_one, Complex.ofReal_zero] at hu
      have hC : I * (((s * p.gam * p.guu : ℝ) : ℂ)) = 0 := by
        push_cast at hu ⊢; linear_combination hu
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left Complex.I_ne_zero)
    have hguv : (s * p.gam * p.guv : ℝ) = 0 := by
      simp only [PuOp, PvOp, hdvV, du, deriv_const, mul_zero, sub_zero, zero_add,
        mul_one, Complex.ofReal_zero] at hv
      have hC : I * (((s * p.gam * p.guv : ℝ) : ℂ)) = 0 := by
        push_cast at hv ⊢; linear_combination hv
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left Complex.I_ne_zero)
    have hcase : s = 0 ∨ p.gam = 0 ∨ (p.guu = 0 ∧ p.guv = 0) := by
      by_cases h1 : s * p.gam = 0
      · rcases mul_eq_zero.mp h1 with hs | hgam
        · exact Or.inl hs
        · exact Or.inr (Or.inl hgam)
      · exact Or.inr (Or.inr ⟨(mul_eq_zero.mp hguu).resolve_left h1,
          (mul_eq_zero.mp hguv).resolve_left h1⟩)
    refine ⟨fun u v => ?_, hcase⟩
    have hc := hall _ hconst u v
    rw [comm_bulkHamiltonian_conjConstraint p V α s hconst (hV u v)] at hc
    have hzero : ((-s * p.gam : ℝ) : ℂ) *
        ((p.guu : ℂ) * PuOp (fun x _ => 2 * p.c0 * x) α (fun _ _ => 1) u v +
         (p.guv : ℂ) * PvOp (fun x _ => p.kap * x) α (fun _ _ => 1) u v) = 0 := by
      rcases hcase with rfl | hgam | ⟨h0, h0'⟩
      · simp
      · simp [hgam]
      · simp [h0, h0']
    rw [hzero, zero_sub, neg_eq_zero, mul_one] at hc
    exact Complex.ofReal_eq_zero.mp hc
  · rintro ⟨hdV, hcase⟩ Ψ hΨ u v
    rw [comm_bulkHamiltonian_conjConstraint p V α s hΨ (hV u v), hdV u v]
    rcases hcase with rfl | hgam | ⟨h0, h0'⟩ <;> simp [*]

/-- **Gauge-invariant (`v`-independent) potential classification (`g^{uu} ≠ 0, γ ≠ 0`):**
Adding ANY `v`-independent potential `V(u, v) = V₀(u)` leaves the sharp `T001-187` dichotomy
intact for BOTH full commutation on `Smooth2` and kernel preservation on `C²` profiles:
1. `rephasedHamiltonian p (fun u _ => V₀ u) α` commutes with `G_s` (equivalently preserves `ker G_s`)
   iff `s = α`, and for every `s ≠ α` collapses the compatible `C²` state space to `{0}`.
2. `bulkHamiltonian p (fun u _ => V₀ u) α` commutes with `G_s` (equivalently preserves `ker G_s`)
   iff `s = 0` (failing in particular at `s = α ≠ 0`), and for every `s ≠ 0` collapses to `{0}`. -/
theorem gaugeInvariant_hamiltonian_classification (p : PlaneSpec) (hguu : p.guu ≠ 0)
    (hgam : p.gam ≠ 0) (V₀ : ℝ → ℝ) (α s : ℝ) :
    ((∀ Ψ : ℝ → ℝ → ℂ, Smooth2 Ψ → ∀ u v,
        opComm (rephasedHamiltonian p (fun u _ => V₀ u) α) (conjConstraint s p.W) Ψ u v = 0) ↔
      s = α) ∧
    ((∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ u v,
        conjConstraint s p.W
          (rephasedHamiltonian p (fun u _ => V₀ u) α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) ↔
      s = α) ∧
    (s ≠ α → ∀ f : ℝ → ℂ, ContDiff ℝ 2 f →
      (∀ u v, conjConstraint s p.W
        (rephasedHamiltonian p (fun u _ => V₀ u) α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) →
      ∀ u, f u = 0) ∧
    ((∀ Ψ : ℝ → ℝ → ℂ, Smooth2 Ψ → ∀ u v,
        opComm (bulkHamiltonian p (fun u _ => V₀ u) α) (conjConstraint s p.W) Ψ u v = 0) ↔
      s = 0) ∧
    ((∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ u v,
        conjConstraint s p.W
          (bulkHamiltonian p (fun u _ => V₀ u) α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) ↔
      s = 0) ∧
    (s ≠ 0 → ∀ f : ℝ → ℂ, ContDiff ℝ 2 f →
      (∀ u v, conjConstraint s p.W
        (bulkHamiltonian p (fun u _ => V₀ u) α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) →
      ∀ u, f u = 0) := by
  have hV : ∀ u, Differentiable ℝ (fun _ : ℝ => V₀ u) := fun _ => differentiable_const _
  have hdV0 (u v : ℝ) : deriv (fun _ : ℝ => V₀ u) v = 0 := deriv_const v _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rephasedHamiltonian_commutes_iff p (fun u _ => V₀ u) hV α s]
    simp [hdV0, hgam, hguu, eq_comm]
  · rw [rephasedHamiltonian_preserves_ker_iff p (fun u _ => V₀ u) hV s α]
    constructor
    · rintro ⟨h, _⟩
      have h1 : α - s = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hguu)).resolve_right hgam
      linarith
    · rintro rfl; simp [hdV0]
  · intro hne f hf hpres u
    have h0 := hpres u 0
    have h1 := hpres u 1
    rw [rephasedHamiltonian_constraint_on_ker p (fun u _ => V₀ u) s α hf (hV u 0), hdV0] at h0
    rw [rephasedHamiltonian_constraint_on_ker p (fun u _ => V₀ u) s α hf (hV u 1), hdV0] at h1
    have h0' := (mul_eq_zero.mp h0).resolve_left (phaseFactor_ne_zero s p.W u 0)
    have h1' := (mul_eq_zero.mp h1).resolve_left (phaseFactor_ne_zero s p.W u 1)
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero] at h0' h1'
    have hdiff : (p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 * f u = 0 := by
      linear_combination h1' - h0'
    have hcoef : (p.guu : ℂ) * (((s - α : ℝ) : ℂ) * (p.gam : ℂ)) ^ 2 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hguu)
        (pow_ne_zero 2 (mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr hne) (by exact_mod_cast hgam)))
    exact (mul_eq_zero.mp hdiff).resolve_left hcoef
  · rw [bulkHamiltonian_commutes_iff p (fun u _ => V₀ u) hV α s]
    simp [hdV0, hgam, hguu]
  · rw [bulkHamiltonian_preserves_ker_iff p (fun u _ => V₀ u) hV s α]
    constructor
    · rintro ⟨h, _⟩
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hguu)).resolve_right hgam
    · rintro rfl; simp [hdV0]
  · intro hs f hf hpres u
    have h0 := hpres u 0
    have h1 := hpres u 1
    rw [bulkHamiltonian_constraint_on_ker p (fun u _ => V₀ u) s α hf (hV u 0), hdV0] at h0
    rw [bulkHamiltonian_constraint_on_ker p (fun u _ => V₀ u) s α hf (hV u 1), hdV0] at h1
    have h0' := (mul_eq_zero.mp h0).resolve_left (phaseFactor_ne_zero s p.W u 0)
    have h1' := (mul_eq_zero.mp h1).resolve_left (phaseFactor_ne_zero s p.W u 1)
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero] at h0' h1'
    have hdiff : (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ)) ^ 2 * f u = 0 := by
      linear_combination h1' - h0'
    have hcoef : (p.guu : ℂ) * ((s : ℂ) * (p.gam : ℂ)) ^ 2 ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hguu)
        (pow_ne_zero 2 (mul_ne_zero (by exact_mod_cast hs) (by exact_mod_cast hgam)))
    exact (mul_eq_zero.mp hdiff).resolve_left hcoef

/-- **Genuine separation between kernel preservation and full commutation for `bulkHamiltonian`:**
In the degenerate metric regime `g^{uu} = 0, g^{uv} ≠ 0, γ ≠ 0, α κ ≠ 0` with any `v`-independent
potential `V(u, v) = V₀(u)`, setting `s = α κ / γ ≠ 0` yields a Hamiltonian `H_α^bulk` that
preserves `ker G_s` on every `C²` profile yet **fails to commute** with `G_s` on `Ψ(u, v) = v`. -/
theorem bulkHamiltonian_ker_preserved_but_noncommuting (p : PlaneSpec) (hguu : p.guu = 0)
    (hguv : p.guv ≠ 0) (hgam : p.gam ≠ 0) {α : ℝ} (hακ : α * p.kap ≠ 0) (V₀ : ℝ → ℝ) :
    let s := α * p.kap / p.gam
    s ≠ 0 ∧
    (∀ f : ℝ → ℂ, ContDiff ℝ 2 f → ∀ u v,
      conjConstraint s p.W
        (bulkHamiltonian p (fun u _ => V₀ u) α (fun x y => phaseFactor s p.W x y * f x)) u v = 0) ∧
    opComm (bulkHamiltonian p (fun u _ => V₀ u) α) (conjConstraint s p.W) (fun _ y => (y : ℂ)) 0 0 ≠ 0 := by
  intro s
  have hs : s ≠ 0 := div_ne_zero hακ hgam
  have hsgam : s * p.gam = α * p.kap := div_mul_cancel₀ (α * p.kap) hgam
  have hV : ∀ u, Differentiable ℝ (fun _ : ℝ => V₀ u) := fun _ => differentiable_const _
  refine ⟨hs, ?_, ?_⟩
  · rw [bulkHamiltonian_preserves_ker_iff p (fun u _ => V₀ u) hV s α]
    refine ⟨by simp [hguu], fun u v => ?_⟩
    rw [deriv_const, hsgam, sub_self]; ring
  · have hcoordV : Smooth2 (fun _ y => (y : ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_snd
    rw [comm_bulkHamiltonian_conjConstraint p (fun u _ => V₀ u) α s hcoordV (hV 0 0)]
    have hdvV : dv (fun _ y => (y : ℂ)) 0 0 = 1 := by
      simpa [dv] using (hasDerivAt_id (0 : ℝ)).ofReal_comp.deriv
    simp only [hguu, Complex.ofReal_zero, zero_mul, zero_add, PvOp, hdvV, deriv_const, mul_zero,
      sub_zero, mul_one]
    have hne : ((-s * p.gam : ℝ) : ℂ) * ((p.guv : ℂ) * -I) ≠ 0 := by
      refine mul_ne_zero ?_ (mul_ne_zero (by exact_mod_cast hguv) (neg_ne_zero.mpr Complex.I_ne_zero))
      exact_mod_cast mul_ne_zero (neg_ne_zero.mpr hs) hgam
    exact hne

/-! ============================================================================
## Section 3: Harmonic-Oscillator Spectral Cores & Finite-Time Schrödinger Evolution
============================================================================ -/

/-- Physicists' Hermite polynomials `H_n(x)` defined recursively by
`H_0(x) = 1`, `H_1(x) = 2 x`, `H_{n+2}(x) = 2 x H_{n+1}(x) - 2 (n + 1) H_n(x)`. -/
def hermitePoly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * hermitePoly (n + 1) x - 2 * ((n : ℝ) + 1) * hermitePoly n x

lemma hermitePoly_contDiff (n : ℕ) : ContDiff ℝ ⊤ (hermitePoly n) := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa [hermitePoly] using contDiff_const
    | 1 => simpa [hermitePoly] using (contDiff_const.mul contDiff_id)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      change ContDiff ℝ ⊤ (fun x => 2 * x * hermitePoly (m + 1) x - 2 * ((m : ℝ) + 1) * hermitePoly m x)
      exact ((contDiff_const.mul contDiff_id).mul h1).sub (contDiff_const.mul h0)

/-- Derivative identity `H_{n+1}'(x) = 2 (n + 1) H_n(x)` for all `n : ℕ, x : ℝ`. -/
lemma hermitePoly_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (hermitePoly (n + 1)) (2 * ((n : ℝ) + 1) * hermitePoly n x) x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    match m with
    | 0 =>
      have h : hermitePoly 1 = fun t => 2 * t := rfl
      rw [h]
      simpa [hermitePoly] using (hasDerivAt_id x).const_mul (2 : ℝ)
    | 1 =>
      have h : hermitePoly 2 = fun t => 2 * t * hermitePoly 1 t - 2 * ((0 : ℝ) + 1) * hermitePoly 0 t := rfl
      rw [h]
      have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h1 := hlin.mul (ih 0 (by omega) x)
      have h0 : HasDerivAt (fun t : ℝ => 2 * ((0 : ℝ) + 1) * hermitePoly 0 t) 0 x :=
        hasDerivAt_const x _
      convert h1.sub h0 using 1
      simp [hermitePoly]; ring
    | j + 2 =>
      have hfun : hermitePoly (j + 3) =
          fun t => 2 * t * hermitePoly (j + 2) t - 2 * (((j + 1 : ℕ) : ℝ) + 1) * hermitePoly (j + 1) t := rfl
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h1 := hlin.mul (ih (j + 1) (by omega) x)
      have h2 := (ih j (by omega) x).const_mul (2 * (((j + 1 : ℕ) : ℝ) + 1))
      convert h1.sub h2 using 1
      have hrec : hermitePoly (j + 2) x =
          2 * x * hermitePoly (j + 1) x - 2 * ((j : ℝ) + 1) * hermitePoly j x := rfl
      rw [hrec]; push_cast; ring

/-- Hermite ODE `H_n''(x) = 2 x H_n'(x) - 2 n H_n(x)` for all `n : ℕ, x : ℝ`. -/
lemma hermitePoly_ode (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (hermitePoly n))
      (2 * x * deriv (hermitePoly n) x - 2 * (n : ℝ) * hermitePoly n x) x := by
  match n with
  | 0 =>
    have hd : deriv (hermitePoly 0) = fun _ => (0 : ℝ) := funext fun y => deriv_const y _
    rw [hd]; simp [hermitePoly]; exact hasDerivAt_const x (0 : ℝ)
  | 1 =>
    have hd : deriv (hermitePoly 1) = fun _ => (2 : ℝ) :=
      funext fun y => by simp [hermitePoly]
    rw [hd]; convert hasDerivAt_const x (2 : ℝ) using 1
    simp [hermitePoly]; ring
  | j + 2 =>
    have hd : deriv (hermitePoly (j + 2)) = fun y => 2 * (((j + 1 : ℕ) : ℝ) + 1) * hermitePoly (j + 1) y :=
      funext fun y => (hermitePoly_hasDerivAt (j + 1) y).deriv
    rw [hd]
    convert (hermitePoly_hasDerivAt j x).const_mul (2 * (((j + 1 : ℕ) : ℝ) + 1)) using 1
    have hrec : hermitePoly (j + 2) x =
        2 * x * hermitePoly (j + 1) x - 2 * ((j : ℝ) + 1) * hermitePoly j x := rfl
    rw [hrec]; push_cast; ring

/-- Unnormalized Hermite–Gaussian mode `H_n(√λ u) exp(-(λ / 2) u²)` valued in `ℂ`. -/
def hoMode (lam : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  ((hermitePoly n (Real.sqrt lam * u) * Real.exp (-(lam / 2) * u ^ 2) : ℝ) : ℂ)

lemma hoMode_contDiff (lam : ℝ) (n : ℕ) : ContDiff ℝ ⊤ (hoMode lam n) := by
  unfold hoMode
  refine Complex.ofRealCLM.contDiff.comp ?_
  have h1 : ContDiff ℝ ⊤ (fun u : ℝ => hermitePoly n (Real.sqrt lam * u)) :=
    (hermitePoly_contDiff n).comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ⊤ (fun u : ℝ => Real.exp (-(lam / 2) * u ^ 2)) :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 2))
  exact h1.mul h2

/-- Exact 1D harmonic-oscillator eigenvalue equation for `hoMode`:
when `g > 0`, `ω > 0`, and `λ = ω / √g`,
`-(1/2) g (hoMode λ n)''(u) + (1/2) ω² u² (hoMode λ n)(u) = ω √g (n + 1/2) (hoMode λ n)(u)`. -/
theorem hoMode_eigen_eq {g ω : ℝ} (hg : 0 < g) (hω : 0 < ω) (n : ℕ) (u : ℝ) :
    let lam := ω / Real.sqrt g
    (-(1 / 2 : ℂ) * (g : ℂ)) * deriv (deriv (hoMode lam n)) u +
        (((ω ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) * hoMode lam n u =
      ((ω * Real.sqrt g * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * hoMode lam n u := by
  intro lam
  have hlam : 0 < lam := div_pos hω (Real.sqrt_pos.mpr hg)
  set s := Real.sqrt lam
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam.le
  set rMode : ℝ → ℝ := fun x => hermitePoly n (s * x) * Real.exp (-(lam / 2) * x ^ 2)
  have hr1 (x : ℝ) : HasDerivAt rMode
      ((s * deriv (hermitePoly n) (s * x) - lam * x * hermitePoly n (s * x)) *
        Real.exp (-(lam / 2) * x ^ 2)) x := by
    have hlin : HasDerivAt (fun t : ℝ => s * t) s x := by
      simpa using (hasDerivAt_id x).const_mul s
    have hH : HasDerivAt (fun t : ℝ => hermitePoly n (s * t)) (deriv (hermitePoly n) (s * x) * s) x :=
      ((hermitePoly_contDiff n).differentiable (by simp) (s * x)).hasDerivAt.comp x hlin
    have harg : HasDerivAt (fun t : ℝ => -(lam / 2) * t ^ 2) (-(lam * x)) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (-(lam / 2))) using 1; ring
    have hE : HasDerivAt (fun t : ℝ => Real.exp (-(lam / 2) * t ^ 2))
        (Real.exp (-(lam / 2) * x ^ 2) * -(lam * x)) x := harg.exp
    convert hH.mul hE using 1; ring
  have hderiv1 : deriv rMode = fun x =>
      (s * deriv (hermitePoly n) (s * x) - lam * x * hermitePoly n (s * x)) *
        Real.exp (-(lam / 2) * x ^ 2) := funext fun x => (hr1 x).deriv
  have hr2 : HasDerivAt (deriv rMode)
      ((lam ^ 2 * u ^ 2 - lam * (2 * (n : ℝ) + 1)) * rMode u) u := by
    rw [hderiv1]
    have hlin : HasDerivAt (fun t : ℝ => s * t) s u := by
      simpa using (hasDerivAt_id u).const_mul s
    have hHd : HasDerivAt (fun t : ℝ => deriv (hermitePoly n) (s * t))
        ((2 * (s * u) * deriv (hermitePoly n) (s * u) - 2 * (n : ℝ) * hermitePoly n (s * u)) * s) u :=
      (hermitePoly_ode n (s * u)).comp u hlin
    have hH : HasDerivAt (fun t : ℝ => hermitePoly n (s * t)) (deriv (hermitePoly n) (s * u) * s) u :=
      ((hermitePoly_contDiff n).differentiable (by simp) (s * u)).hasDerivAt.comp u hlin
    have hpref : HasDerivAt (fun t : ℝ => s * deriv (hermitePoly n) (s * t) - lam * t * hermitePoly n (s * t))
        (s * ((2 * (s * u) * deriv (hermitePoly n) (s * u) - 2 * (n : ℝ) * hermitePoly n (s * u)) * s) -
          (lam * hermitePoly n (s * u) + lam * u * (deriv (hermitePoly n) (s * u) * s))) u := by
      have hsub1 := hHd.const_mul s
      have hsub2 : HasDerivAt (fun t : ℝ => lam * t) lam u := by
        simpa using (hasDerivAt_id u).const_mul lam
      exact hsub1.sub (hsub2.mul hH)
    have harg : HasDerivAt (fun t : ℝ => -(lam / 2) * t ^ 2) (-(lam * u)) u := by
      convert ((hasDerivAt_pow 2 u).const_mul (-(lam / 2))) using 1; ring
    have hE : HasDerivAt (fun t : ℝ => Real.exp (-(lam / 2) * t ^ 2))
        (Real.exp (-(lam / 2) * u ^ 2) * -(lam * u)) u := harg.exp
    convert hpref.mul hE using 1
    simp only [rMode]
    linear_combination (-(2 * s * u * deriv (hermitePoly n) (s * u) -
      2 * (n : ℝ) * hermitePoly n (s * u)) * Real.exp (-(lam / 2) * u ^ 2)) * hs2
  have hofReal1 : deriv (hoMode lam n) = fun x => ((deriv rMode x : ℝ) : ℂ) := by
    funext x
    exact (hr1 x).ofReal_comp.deriv.trans (by rw [(hr1 x).deriv])
  have hofReal2 : deriv (deriv (hoMode lam n)) u =
      (((lam ^ 2 * u ^ 2 - lam * (2 * (n : ℝ) + 1)) * rMode u : ℝ) : ℂ) := by
    rw [hofReal1]
    exact hr2.ofReal_comp.deriv
  rw [hofReal2]
  change (-(1 / 2 : ℂ) * (g : ℂ)) *
      (((lam ^ 2 * u ^ 2 - lam * (2 * (n : ℝ) + 1)) * rMode u : ℝ) : ℂ) +
      (((ω ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) * (rMode u : ℂ) =
    ((ω * Real.sqrt g * ((n : ℝ) + 1 / 2) : ℝ) : ℂ) * (rMode u : ℂ)
  have hglam : g * lam = ω * Real.sqrt g := by
    simp only [lam]
    have hsq : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
    field_simp
    rw [Real.sq_sqrt hg.le]
  have hglam2 : g * lam ^ 2 = ω ^ 2 := by
    simp only [lam]
    have hsq : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
    rw [div_pow, Real.sq_sqrt hg.le]
    field_simp
  have hR : -(1 / 2 : ℝ) * g * ((lam ^ 2 * u ^ 2 - lam * (2 * (n : ℝ) + 1)) * rMode u) +
      (ω ^ 2 * u ^ 2 / 2) * rMode u =
      (ω * Real.sqrt g * ((n : ℝ) + 1 / 2)) * rMode u := by
    linear_combination (-(1 / 2) * u ^ 2 * rMode u) * hglam2 +
      (((n : ℝ) + 1 / 2) * rMode u) * hglam
  have hC : (((-(1 / 2 : ℝ) * g * ((lam ^ 2 * u ^ 2 - lam * (2 * (n : ℝ) + 1)) * rMode u) +
      (ω ^ 2 * u ^ 2 / 2) * rMode u : ℝ) : ℂ)) =
      ((ω * Real.sqrt g * ((n : ℝ) + 1 / 2) * rMode u : ℝ) : ℂ) := by exact_mod_cast hR
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat] using hC

/-- Model B eigenstate `ψ_n^reph(u, v) = exp(i α W(u, v)) * hoMode (ω / √g^{uu}) n u ∈ ker G_α`. -/
def rephasedEigenstate (p : PlaneSpec) (ω α : ℝ) (n : ℕ) (u v : ℝ) : ℂ :=
  phaseFactor α p.W u v * hoMode (ω / Real.sqrt p.guu) n u

/-- Model B eigenvalue `E_n^reph = ω √g^{uu} (n + 1/2)` — strictly independent of `α`. -/
def rephasedEnergy (p : PlaneSpec) (ω : ℝ) (n : ℕ) : ℝ :=
  ω * Real.sqrt p.guu * ((n : ℝ) + 1 / 2)

/-- Explicit finite-time Schrödinger evolution (preserving the eigenmode coefficient `ℓ²`-norm)
on a finite span of Model B harmonic eigenstates. -/
def rephasedCoreEvolution (p : PlaneSpec) (ω α : ℝ) (N : ℕ) (a : ℕ → ℂ) (t u v : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)) *
    rephasedEigenstate p ω α n u v

/-- Exact action of `bulkElectric p 0` on a `v`-independent `C²` profile `f(u)` is
`-(1/2) g^{uu} f''(u)`. -/
lemma bulkElectric_zero_of_v_indep (p : PlaneSpec) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (u v : ℝ) :
    bulkElectric p 0 (fun x _ => f x) u v = -(1 / 2 : ℂ) * (p.guu : ℂ) * deriv (deriv f) u := by
  have hPu (x y : ℝ) : PuOp (fun x' _ => 2 * p.c0 * x') 0 (fun x' _ => f x') x y = -I * deriv f x := by
    simp [PuOp, du]
  have hPv (x y : ℝ) : PvOp (fun x' _ => p.kap * x') 0 (fun x' _ => f x') x y = 0 := by
    simp [PvOp, dv, deriv_const]
  have hPu_eq : PuOp (fun x' _ => 2 * p.c0 * x') 0 (fun x' _ => f x') = fun x _ => -I * deriv f x :=
    funext fun x => funext fun y => hPu x y
  have hPv_eq : PvOp (fun x' _ => p.kap * x') 0 (fun x' _ => f x') = fun _ _ => 0 :=
    funext fun x => funext fun y => hPv x y
  have hPuPu : PuOp (fun x' _ => 2 * p.c0 * x') 0 (fun x _ => -I * deriv f x) u v =
      -deriv (deriv f) u := by
    unfold PuOp du
    have hd : deriv (fun x : ℝ => -I * deriv f x) u = -I * deriv (deriv f) u :=
      (hf.differentiable_deriv_two u).hasDerivAt.const_mul (-I) |>.deriv
    rw [hd]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    linear_combination deriv (deriv f) u * Complex.I_sq
  have hPvPu : PvOp (fun x' _ => p.kap * x') 0 (fun x _ => -I * deriv f x) u v = 0 := by
    simp [PvOp, dv, deriv_const]
  have hPuPv : PuOp (fun x' _ => 2 * p.c0 * x') 0 (fun _ _ => 0) u v = 0 := by
    simp [PuOp, du, deriv_const]
  have hPvPv : PvOp (fun x' _ => p.kap * x') 0 (fun _ _ => 0) u v = 0 := by
    simp [PvOp, dv, deriv_const]
  unfold bulkElectric electricOp
  rw [hPu_eq, hPv_eq, hPuPu, hPuPv, hPvPu, hPvPv]
  ring

/-- **Model B spectral core and finite-time Schrödinger evolution (`g^{uu} > 0, ω > 0`):**
For `V(u, v) = ω² u² / 2` and any `α : ℝ`:
1. Every `rephasedEigenstate p ω α n` is an exact eigenstate of `rephasedHamiltonian` with
   `α`-independent eigenvalue `rephasedEnergy p ω n = ω √g^{uu} (n + 1/2)`.
2. For any finite superposition `a : ℕ → ℂ` (`n < N`), `rephasedCoreEvolution p ω α N a t` lies
   in `ker G_α` for ALL `t, u, v : ℝ`, satisfies the exact time-dependent Schrödinger equation
   `i ∂_t U(t) Ψ = H_α^reph (U(t) Ψ)`, obeys the 1-parameter group law (`t = 0`, `t₁ + t₂`),
   and preserves the coefficient `ℓ²`-norm `∑_{n<N} ‖a n * e^{-i t E_n}‖² = ∑_{n<N} ‖a n‖²`. -/
theorem rephased_spectral_core_evolution (p : PlaneSpec) {ω : ℝ} (hguu : 0 < p.guu) (hω : 0 < ω)
    (α : ℝ) (N : ℕ) (a : ℕ → ℂ) :
    (∀ n u v, rephasedHamiltonian p (fun u _ => ω ^ 2 * u ^ 2 / 2) α
        (rephasedEigenstate p ω α n) u v =
      (rephasedEnergy p ω n : ℂ) * rephasedEigenstate p ω α n u v) ∧
    (∀ t u v, conjConstraint α p.W (rephasedCoreEvolution p ω α N a t) u v = 0) ∧
    (∀ t u v, I * deriv (fun τ : ℝ => rephasedCoreEvolution p ω α N a τ u v) t =
      rephasedHamiltonian p (fun u _ => ω ^ 2 * u ^ 2 / 2) α
        (rephasedCoreEvolution p ω α N a t) u v) ∧
    (∀ u v, rephasedCoreEvolution p ω α N a 0 u v =
      ∑ n ∈ Finset.range N, a n * rephasedEigenstate p ω α n u v) ∧
    (∀ (t₁ t₂ u v : ℝ), rephasedCoreEvolution p ω α N
        (fun n => a n * Complex.exp (-I * (t₁ : ℂ) * (rephasedEnergy p ω n : ℂ))) t₂ u v =
      rephasedCoreEvolution p ω α N a (t₁ + t₂) u v) ∧
    (∀ (t : ℝ), (∑ n ∈ Finset.range N, ‖a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ))‖ ^ 2) =
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) := by
  have heig (n : ℕ) (u v : ℝ) :
      rephasedHamiltonian p (fun u _ => ω ^ 2 * u ^ 2 / 2) α
        (rephasedEigenstate p ω α n) u v =
      (rephasedEnergy p ω n : ℂ) * rephasedEigenstate p ω α n u v := by
    unfold rephasedHamiltonian rephasedEigenstate
    have hf2 : ContDiff ℝ 2 (hoMode (ω / Real.sqrt p.guu) n) :=
      (hoMode_contDiff _ n).of_le (by simp)
    rw [rephasedElectric_on_ker_eq_conj p α α hf2 u v]
    have hsub : (fun x y => phaseFactor (α - α) p.W x y * hoMode (ω / Real.sqrt p.guu) n x) =
        fun x _ => hoMode (ω / Real.sqrt p.guu) n x := by
      funext x y; simp [phaseFactor]
    rw [hsub, bulkElectric_zero_of_v_indep p hf2 u v]
    have hho := hoMode_eigen_eq hguu hω n u
    unfold rephasedEnergy
    linear_combination phaseFactor α p.W u v * hho
  have hprof_eq (t : ℝ) : rephasedCoreEvolution p ω α N a t =
      fun u v => phaseFactor α p.W u v *
        (∑ n ∈ Finset.range N, a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)) *
          hoMode (ω / Real.sqrt p.guu) n u) := by
    funext u v
    unfold rephasedCoreEvolution rephasedEigenstate
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  refine ⟨heig, ?_, ?_, ?_, ?_, ?_⟩
  · intro t u v
    rw [hprof_eq t]
    exact (ker_conjConstraint_iff p α (fun x => by
      have he : Differentiable ℝ (fun y : ℝ => phaseFactor α p.W x y) := by
        unfold phaseFactor PlaneSpec.W; fun_prop
      exact he.mul (differentiable_const _))).mpr ⟨_, fun _ _ => rfl⟩ u v
  · intro t u v
    set f : ℝ → ℂ := fun x =>
      ∑ n ∈ Finset.range N, a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)) *
        hoMode (ω / Real.sqrt p.guu) n x
    have hf2 : ContDiff ℝ 2 f := by
      refine ContDiff.sum fun n _ => contDiff_const.mul ((hoMode_contDiff _ n).of_le (by simp))
    have hdt : HasDerivAt (fun τ : ℝ => rephasedCoreEvolution p ω α N a τ u v)
        (∑ n ∈ Finset.range N,
          a n * ((-I * (rephasedEnergy p ω n : ℂ)) *
            Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ))) *
            rephasedEigenstate p ω α n u v) t := by
      unfold rephasedCoreEvolution
      refine HasDerivAt.fun_sum fun n _ => ?_
      have harg : HasDerivAt (fun τ : ℝ => -I * (τ : ℂ) * (rephasedEnergy p ω n : ℂ))
          (-I * (rephasedEnergy p ω n : ℂ)) t := by
        have hr : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 t := by
          simpa using (hasDerivAt_id t).ofReal_comp
        convert (hr.const_mul (-I)).mul_const (rephasedEnergy p ω n : ℂ) using 1; ring
      have hexp := harg.cexp
      convert (hexp.const_mul (a n)).mul_const (rephasedEigenstate p ω α n u v) using 1; ring
    have hLHS : I * deriv (fun τ : ℝ => rephasedCoreEvolution p ω α N a τ u v) t =
        ∑ n ∈ Finset.range N,
          a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)) *
            ((rephasedEnergy p ω n : ℂ) * rephasedEigenstate p ω α n u v) := by
      rw [hdt.deriv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      linear_combination -(a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)) *
        (rephasedEnergy p ω n : ℂ) * rephasedEigenstate p ω α n u v) * Complex.I_sq
    have hRHS : rephasedHamiltonian p (fun u _ => ω ^ 2 * u ^ 2 / 2) α
        (rephasedCoreEvolution p ω α N a t) u v =
        ∑ n ∈ Finset.range N,
          a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)) *
            ((rephasedEnergy p ω n : ℂ) * rephasedEigenstate p ω α n u v) := by
      rw [hprof_eq t]
      change rephasedElectric p α (fun x y => phaseFactor α p.W x y * f x) u v +
          (((ω ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) * (phaseFactor α p.W u v * f u) = _
      rw [rephasedElectric_on_ker_eq_conj p α α hf2 u v]
      have hsub : (fun x y => phaseFactor (α - α) p.W x y * f x) = fun x _ => f x := by
        funext x y; simp [phaseFactor]
      rw [hsub, bulkElectric_zero_of_v_indep p hf2 u v]
      have hd1 : deriv f = fun x =>
          ∑ n ∈ Finset.range N, a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)) *
            deriv (hoMode (ω / Real.sqrt p.guu) n) x := by
        funext x
        have hsum := HasDerivAt.fun_sum (u := Finset.range N) fun n _ =>
          (((hoMode_contDiff (ω / Real.sqrt p.guu) n).differentiable (by simp) x).hasDerivAt).const_mul
            (a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)))
        exact hsum.deriv
      have hd2 : deriv (deriv f) u =
          ∑ n ∈ Finset.range N, a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)) *
            deriv (deriv (hoMode (ω / Real.sqrt p.guu) n)) u := by
        rw [hd1]
        have hsum := HasDerivAt.fun_sum (u := Finset.range N) fun n _ =>
          ((((hoMode_contDiff (ω / Real.sqrt p.guu) n).of_le (by simp) : ContDiff ℝ 2 _).differentiable_deriv_two
            u).hasDerivAt).const_mul (a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)))
        exact hsum.deriv
      rw [hd2]
      simp only [f, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hho' : (-(1 / 2 : ℂ) * (p.guu : ℂ)) * deriv (deriv (hoMode (ω / Real.sqrt p.guu) n)) u +
          (((ω ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) * hoMode (ω / Real.sqrt p.guu) n u =
          (rephasedEnergy p ω n : ℂ) * hoMode (ω / Real.sqrt p.guu) n u :=
        hoMode_eigen_eq hguu hω n u
      unfold rephasedEigenstate
      linear_combination (a n * Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ)) *
        phaseFactor α p.W u v) * hho'
    rw [hLHS, hRHS]
  · intro u v; unfold rephasedCoreEvolution; simp
  · intro t₁ t₂ u v
    unfold rephasedCoreEvolution
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc (a n), ← Complex.exp_add]
    congr 2; push_cast; ring
  · intro t
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_mul]
    have hnorm1 : ‖Complex.exp (-I * (t : ℂ) * (rephasedEnergy p ω n : ℂ))‖ = 1 := by
      have harg : -I * (t : ℂ) * (rephasedEnergy p ω n : ℂ) =
          ((-(t * rephasedEnergy p ω n) : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm1, mul_one]

/-- Model A 1D quadratic gauge slope `β(α) = α (2 c₀ + (g^{uv} / g^{uu}) κ)` from completing the
square in `bulkHamiltonian` on `ker G_0`. -/
def bulkPhaseSlope (p : PlaneSpec) (α : ℝ) : ℝ :=
  α * (2 * p.c0 + p.guv / p.guu * p.kap)

/-- Model A squared effective oscillator frequency
`ω_eff(α)² = ω² + ((g^{uu} g^{vv} - g^{uv}²) / g^{uu}) α² κ²`. -/
def bulkEffOmegaSq (p : PlaneSpec) (ω α : ℝ) : ℝ :=
  ω ^ 2 + (p.guu * p.gvv - p.guv ^ 2) / p.guu * α ^ 2 * p.kap ^ 2

/-- Model A eigenvalue on `ker G_0`:
`E_n^bulk(α) = √(g^{uu} ω² + (g^{uu} g^{vv} - g^{uv}²) α² κ²) (n + 1/2)`. -/
def bulkEnergy (p : PlaneSpec) (ω α : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (p.guu * ω ^ 2 + (p.guu * p.gvv - p.guv ^ 2) * α ^ 2 * p.kap ^ 2) * ((n : ℝ) + 1 / 2)

/-- Model A eigenstate in `ker G_0` (`v`-independent):
`ψ_n^bulk(u, v) = exp(i (β(α) / 2) u²) * hoMode (√(ω_eff(α)²) / √g^{uu}) n u`. -/
def bulkEigenstate (p : PlaneSpec) (ω α : ℝ) (n : ℕ) (u _ : ℝ) : ℂ :=
  Complex.exp (I * ((bulkPhaseSlope p α / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2) *
    hoMode (Real.sqrt (bulkEffOmegaSq p ω α) / Real.sqrt p.guu) n u

/-- Explicit finite-time Schrödinger evolution (preserving the eigenmode coefficient `ℓ²`-norm)
on a finite span of Model A eigenstates in `ker G_0`. -/
def bulkCoreEvolution (p : PlaneSpec) (ω α : ℝ) (N : ℕ) (a : ℕ → ℂ) (t u v : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)) *
    bulkEigenstate p ω α n u v

/-- Exact completing-the-square identity for `bulkHamiltonian` on `v`-independent states with
quadratic gauge phase `exp(i (β(α) / 2) u²) * f(u)` (`g^{uu} ≠ 0`, `f ∈ C²`). -/
lemma bulkHamiltonian_v_indep_gauge_eq (p : PlaneSpec) (hguu : p.guu ≠ 0) (ω α : ℝ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (u v : ℝ) :
    let β := bulkPhaseSlope p α
    let qPhase : ℝ → ℂ := fun x => Complex.exp (I * ((β / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)
    bulkHamiltonian p (fun x _ => ω ^ 2 * x ^ 2 / 2) α (fun x _ => qPhase x * f x) u v =
      qPhase u * (-(1 / 2 : ℂ) * (p.guu : ℂ) * deriv (deriv f) u +
        (((bulkEffOmegaSq p ω α * u ^ 2 / 2 : ℝ) : ℂ)) * f u) := by
  intro β qPhase
  set c : ℝ := β - 2 * α * p.c0
  have hc_eq : p.guu * c = α * p.kap * p.guv := by
    simp only [c, β, bulkPhaseSlope]; field_simp; ring
  have hq_diff : ContDiff ℝ ⊤ qPhase := by
    unfold qPhase
    exact Complex.contDiff_exp.comp ((contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)))
  have hq_deriv (x : ℝ) : HasDerivAt qPhase (qPhase x * (I * (β : ℂ) * (x : ℂ))) x := by
    unfold qPhase
    have harg : HasDerivAt (fun t : ℝ => I * ((β / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)
        (I * (β : ℂ) * (x : ℂ)) x := by
      have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by simpa using (hasDerivAt_id x).ofReal_comp
      convert (hr.pow 2).const_mul (I * ((β / 2 : ℝ) : ℂ)) using 1
      push_cast; ring
    simpa [mul_comm, mul_left_comm, mul_assoc] using harg.cexp
  have hPu_phase (g : ℝ → ℂ) {x : ℝ} (hg : DifferentiableAt ℝ g x) (y : ℝ) :
      PuOp (fun x' _ => 2 * p.c0 * x') α (fun x' _ => qPhase x' * g x') x y =
        qPhase x * (-I * deriv g x + ((c * x : ℝ) : ℂ) * g x) := by
    have hd : deriv (fun x' : ℝ => qPhase x' * g x') x =
        qPhase x * (I * (β : ℂ) * (x : ℂ)) * g x + qPhase x * deriv g x :=
      ((hq_deriv x).mul hg.hasDerivAt).deriv
    unfold PuOp du
    rw [hd]
    simp only [c, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination -(qPhase x * (β : ℂ) * (x : ℂ) * g x) * Complex.I_sq
  have hPv_phase (g : ℝ → ℂ) (x y : ℝ) :
      PvOp (fun x' _ => p.kap * x') α (fun x' _ => qPhase x' * g x') x y =
        qPhase x * (((-α * p.kap * x : ℝ) : ℂ) * g x) := by
    unfold PvOp dv
    rw [deriv_const]; push_cast; ring
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hPu_eq : PuOp (fun x' _ => 2 * p.c0 * x') α (fun x' _ => qPhase x' * f x') =
      fun x _ => qPhase x * (-I * deriv f x + ((c * x : ℝ) : ℂ) * f x) :=
    funext fun x => funext fun y => hPu_phase f (hf1 x) y
  have hPv_eq : PvOp (fun x' _ => p.kap * x') α (fun x' _ => qPhase x' * f x') =
      fun x _ => qPhase x * (((-α * p.kap * x : ℝ) : ℂ) * f x) :=
    funext fun x => funext fun y => hPv_phase f x y
  have hPuPu : PuOp (fun x' _ => 2 * p.c0 * x') α
      (PuOp (fun x' _ => 2 * p.c0 * x') α (fun x' _ => qPhase x' * f x')) u v =
      qPhase u * (-deriv (deriv f) u - 2 * I * (c : ℂ) * (u : ℂ) * deriv f u -
        I * (c : ℂ) * f u + (c : ℂ) ^ 2 * (u : ℂ) ^ 2 * f u) := by
    rw [hPu_eq]
    have hg : HasDerivAt (fun x : ℝ => -I * deriv f x + ((c * x : ℝ) : ℂ) * f x)
        (-I * deriv (deriv f) u + ((c : ℂ) * f u + ((c * u : ℝ) : ℂ) * deriv f u)) u := by
      have h1 := (hf2 u).hasDerivAt.const_mul (-I)
      have h2 : HasDerivAt (fun x : ℝ => ((c * x : ℝ) : ℂ)) (c : ℂ) u := by
        simpa using ((hasDerivAt_id u).const_mul c).ofReal_comp
      exact h1.add (h2.mul (hf1 u).hasDerivAt)
    rw [hPu_phase _ hg.differentiableAt v, hg.deriv]
    congr 1; push_cast
    linear_combination deriv (deriv f) u * Complex.I_sq
  have hPuPv : PuOp (fun x' _ => 2 * p.c0 * x') α
      (PvOp (fun x' _ => p.kap * x') α (fun x' _ => qPhase x' * f x')) u v =
      qPhase u * (I * (α : ℂ) * (p.kap : ℂ) * f u + I * (α : ℂ) * (p.kap : ℂ) * (u : ℂ) * deriv f u -
        (α : ℂ) * (p.kap : ℂ) * (c : ℂ) * (u : ℂ) ^ 2 * f u) := by
    rw [hPv_eq]
    have hg : HasDerivAt (fun x : ℝ => ((-α * p.kap * x : ℝ) : ℂ) * f x)
        (((-α * p.kap : ℝ) : ℂ) * f u + ((-α * p.kap * u : ℝ) : ℂ) * deriv f u) u := by
      have h1 : HasDerivAt (fun x : ℝ => ((-α * p.kap * x : ℝ) : ℂ)) ((-α * p.kap : ℝ) : ℂ) u := by
        simpa using ((hasDerivAt_id u).const_mul (-α * p.kap)).ofReal_comp
      exact h1.mul (hf1 u).hasDerivAt
    rw [hPu_phase _ hg.differentiableAt v, hg.deriv]
    congr 1; push_cast; ring
  have hPvPu : PvOp (fun x' _ => p.kap * x') α
      (PuOp (fun x' _ => 2 * p.c0 * x') α (fun x' _ => qPhase x' * f x')) u v =
      qPhase u * (I * (α : ℂ) * (p.kap : ℂ) * (u : ℂ) * deriv f u -
        (α : ℂ) * (p.kap : ℂ) * (c : ℂ) * (u : ℂ) ^ 2 * f u) := by
    rw [hPu_eq, hPv_phase]
    congr 1; push_cast; ring
  have hPvPv : PvOp (fun x' _ => p.kap * x') α
      (PvOp (fun x' _ => p.kap * x') α (fun x' _ => qPhase x' * f x')) u v =
      qPhase u * ((α : ℂ) ^ 2 * (p.kap : ℂ) ^ 2 * (u : ℂ) ^ 2 * f u) := by
    rw [hPv_eq, hPv_phase]
    congr 1; push_cast; ring
  unfold bulkHamiltonian bulkElectric electricOp
  rw [hPuPu, hPuPv, hPvPu, hPvPv]
  have hcC : (p.guu : ℂ) * (c : ℂ) = (α : ℂ) * (p.kap : ℂ) * (p.guv : ℂ) := by exact_mod_cast hc_eq
  have hquad : (p.guu : ℂ) * (c : ℂ) ^ 2 - 2 * (p.guv : ℂ) * (α : ℂ) * (p.kap : ℂ) * (c : ℂ) +
      (p.gvv : ℂ) * (α : ℂ) ^ 2 * (p.kap : ℂ) ^ 2 =
      ((((p.guu * p.gvv - p.guv ^ 2) / p.guu * α ^ 2 * p.kap ^ 2 : ℝ) : ℂ)) := by
    have hR : p.guu * c ^ 2 - 2 * p.guv * α * p.kap * c + p.gvv * α ^ 2 * p.kap ^ 2 =
        (p.guu * p.gvv - p.guv ^ 2) / p.guu * α ^ 2 * p.kap ^ 2 := by
      have hcval : c = α * p.kap * p.guv / p.guu := by field_simp; linarith [hc_eq]
      rw [hcval]; field_simp; ring
    exact_mod_cast hR
  unfold bulkEffOmegaSq
  push_cast at hquad ⊢
  linear_combination
    qPhase u * (-I * (u : ℂ) * deriv f u - (1 / 2 : ℂ) * I * f u) * hcC +
    qPhase u * ((1 / 2 : ℂ) * (u : ℂ) ^ 2 * f u) * hquad

/-- **Model A spectral core and finite-time Schrödinger evolution (`g^{uu} > 0, det g > 0, ω > 0`):**
On `ker G_0` (`v`-independent states) for `V(u, v) = ω² u² / 2`:
1. `bulkEffOmegaSq p ω α ≥ ω² > 0` for all `α : ℝ`.
2. Every `bulkEigenstate p ω α n` is an exact eigenstate of `bulkHamiltonian` with eigenvalue
   `bulkEnergy p ω α n = √(g^{uu} ω² + (g^{uu} g^{vv} - g^{uv}²) α² κ²) (n + 1/2)`.
3. For any finite superposition `a : ℕ → ℂ` (`n < N`), `bulkCoreEvolution p ω α N a t` lies in
   `ker G_0` for ALL `t, u, v : ℝ`, satisfies `i ∂_t U(t) Ψ = H_α^bulk (U(t) Ψ)`, obeys the
   1-parameter group law, and preserves the coefficient `ℓ²`-norm. -/
theorem bulk_spectral_core_evolution (p : PlaneSpec) {ω : ℝ} (hguu : 0 < p.guu)
    (hdet : 0 < p.guu * p.gvv - p.guv ^ 2) (hω : 0 < ω) (α : ℝ) (N : ℕ) (a : ℕ → ℂ) :
    ω ^ 2 ≤ bulkEffOmegaSq p ω α ∧
    (∀ n u v, bulkHamiltonian p (fun u _ => ω ^ 2 * u ^ 2 / 2) α
        (bulkEigenstate p ω α n) u v =
      (bulkEnergy p ω α n : ℂ) * bulkEigenstate p ω α n u v) ∧
    (∀ t u v, conjConstraint 0 p.W (bulkCoreEvolution p ω α N a t) u v = 0) ∧
    (∀ t u v, I * deriv (fun τ : ℝ => bulkCoreEvolution p ω α N a τ u v) t =
      bulkHamiltonian p (fun u _ => ω ^ 2 * u ^ 2 / 2) α
        (bulkCoreEvolution p ω α N a t) u v) ∧
    (∀ u v, bulkCoreEvolution p ω α N a 0 u v =
      ∑ n ∈ Finset.range N, a n * bulkEigenstate p ω α n u v) ∧
    (∀ (t₁ t₂ u v : ℝ), bulkCoreEvolution p ω α N
        (fun n => a n * Complex.exp (-I * (t₁ : ℂ) * (bulkEnergy p ω α n : ℂ))) t₂ u v =
      bulkCoreEvolution p ω α N a (t₁ + t₂) u v) ∧
    (∀ (t : ℝ), (∑ n ∈ Finset.range N, ‖a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ))‖ ^ 2) =
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2) := by
  have hge : ω ^ 2 ≤ bulkEffOmegaSq p ω α := by
    unfold bulkEffOmegaSq
    have hnonneg : 0 ≤ (p.guu * p.gvv - p.guv ^ 2) / p.guu * α ^ 2 * p.kap ^ 2 := by positivity
    linarith
  have hωeff_sq_pos : 0 < bulkEffOmegaSq p ω α := lt_of_lt_of_le (sq_pos_of_pos hω) hge
  set ωeff : ℝ := Real.sqrt (bulkEffOmegaSq p ω α)
  have hωeff_pos : 0 < ωeff := Real.sqrt_pos.mpr hωeff_sq_pos
  have hωeff_sq : ωeff ^ 2 = bulkEffOmegaSq p ω α := Real.sq_sqrt hωeff_sq_pos.le
  have hE_eq (n : ℕ) : bulkEnergy p ω α n = ωeff * Real.sqrt p.guu * ((n : ℝ) + 1 / 2) := by
    unfold bulkEnergy
    congr 1
    rw [← Real.sqrt_mul hωeff_sq_pos.le p.guu]
    congr 1
    unfold bulkEffOmegaSq
    have hguu_ne : p.guu ≠ 0 := hguu.ne'
    field_simp
  have heig (n : ℕ) (u v : ℝ) :
      bulkHamiltonian p (fun u _ => ω ^ 2 * u ^ 2 / 2) α (bulkEigenstate p ω α n) u v =
      (bulkEnergy p ω α n : ℂ) * bulkEigenstate p ω α n u v := by
    unfold bulkEigenstate
    have hf2 : ContDiff ℝ 2 (hoMode (ωeff / Real.sqrt p.guu) n) :=
      (hoMode_contDiff _ n).of_le (by simp)
    rw [bulkHamiltonian_v_indep_gauge_eq p hguu.ne' ω α hf2 u v, ← hωeff_sq,
      Real.sqrt_sq hωeff_pos.le]
    have hho := hoMode_eigen_eq hguu hωeff_pos n u
    rw [hE_eq n]
    linear_combination Complex.exp (I * ((bulkPhaseSlope p α / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2) * hho
  refine ⟨hge, heig, ?_, ?_, ?_, ?_, ?_⟩
  · intro t u v
    unfold conjConstraint dv bulkCoreEvolution bulkEigenstate
    rw [deriv_const]; simp
  · intro t u v
    set qPhase : ℝ → ℂ := fun x =>
      Complex.exp (I * ((bulkPhaseSlope p α / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)
    set f : ℝ → ℂ := fun x =>
      ∑ n ∈ Finset.range N, a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)) *
        hoMode (ωeff / Real.sqrt p.guu) n x
    have hf2 : ContDiff ℝ 2 f :=
      ContDiff.sum fun n _ => contDiff_const.mul ((hoMode_contDiff _ n).of_le (by simp))
    have hcore_eq : bulkCoreEvolution p ω α N a t = fun x _ => qPhase x * f x := by
      funext x y
      unfold bulkCoreEvolution bulkEigenstate
      simp only [f, qPhase, ωeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hdt : HasDerivAt (fun τ : ℝ => bulkCoreEvolution p ω α N a τ u v)
        (∑ n ∈ Finset.range N,
          a n * ((-I * (bulkEnergy p ω α n : ℂ)) *
            Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ))) *
            bulkEigenstate p ω α n u v) t := by
      unfold bulkCoreEvolution
      refine HasDerivAt.fun_sum fun n _ => ?_
      have harg : HasDerivAt (fun τ : ℝ => -I * (τ : ℂ) * (bulkEnergy p ω α n : ℂ))
          (-I * (bulkEnergy p ω α n : ℂ)) t := by
        have hr : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 t := by
          simpa using (hasDerivAt_id t).ofReal_comp
        convert (hr.const_mul (-I)).mul_const (bulkEnergy p ω α n : ℂ) using 1; ring
      convert (harg.cexp.const_mul (a n)).mul_const (bulkEigenstate p ω α n u v) using 1; ring
    have hLHS : I * deriv (fun τ : ℝ => bulkCoreEvolution p ω α N a τ u v) t =
        ∑ n ∈ Finset.range N,
          a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)) *
            ((bulkEnergy p ω α n : ℂ) * bulkEigenstate p ω α n u v) := by
      rw [hdt.deriv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      linear_combination -(a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)) *
        (bulkEnergy p ω α n : ℂ) * bulkEigenstate p ω α n u v) * Complex.I_sq
    have hRHS : bulkHamiltonian p (fun u _ => ω ^ 2 * u ^ 2 / 2) α
        (bulkCoreEvolution p ω α N a t) u v =
        ∑ n ∈ Finset.range N,
          a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)) *
            ((bulkEnergy p ω α n : ℂ) * bulkEigenstate p ω α n u v) := by
      rw [hcore_eq, bulkHamiltonian_v_indep_gauge_eq p hguu.ne' ω α hf2 u v, ← hωeff_sq]
      have hd1 : deriv f = fun x =>
          ∑ n ∈ Finset.range N, a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)) *
            deriv (hoMode (ωeff / Real.sqrt p.guu) n) x := by
        funext x
        exact (HasDerivAt.fun_sum (u := Finset.range N) fun n _ =>
          (((hoMode_contDiff (ωeff / Real.sqrt p.guu) n).differentiable (by simp) x).hasDerivAt).const_mul
            (a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)))).deriv
      have hd2 : deriv (deriv f) u =
          ∑ n ∈ Finset.range N, a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)) *
            deriv (deriv (hoMode (ωeff / Real.sqrt p.guu) n)) u := by
        rw [hd1]
        exact (HasDerivAt.fun_sum (u := Finset.range N) fun n _ =>
          ((((hoMode_contDiff (ωeff / Real.sqrt p.guu) n).of_le (by simp) : ContDiff ℝ 2 _).differentiable_deriv_two
            u).hasDerivAt).const_mul (a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)))).deriv
      rw [hd2]
      simp only [f, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hho' : (-(1 / 2 : ℂ) * (p.guu : ℂ)) * deriv (deriv (hoMode (ωeff / Real.sqrt p.guu) n)) u +
          (((ωeff ^ 2 * u ^ 2 / 2 : ℝ) : ℂ)) * hoMode (ωeff / Real.sqrt p.guu) n u =
          (bulkEnergy p ω α n : ℂ) * hoMode (ωeff / Real.sqrt p.guu) n u := by
        rw [hE_eq n]; exact hoMode_eigen_eq hguu hωeff_pos n u
      unfold bulkEigenstate
      change _ = a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)) *
        ((bulkEnergy p ω α n : ℂ) * (qPhase u * hoMode (ωeff / Real.sqrt p.guu) n u))
      linear_combination (a n * Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ)) *
        qPhase u) * hho'
    rw [hLHS, hRHS]
  · intro u v; unfold bulkCoreEvolution; simp
  · intro t₁ t₂ u v
    unfold bulkCoreEvolution
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mul_assoc (a n), ← Complex.exp_add]
    congr 2; push_cast; ring
  · intro t
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_mul]
    have hnorm1 : ‖Complex.exp (-I * (t : ℂ) * (bulkEnergy p ω α n : ℂ))‖ = 1 := by
      have harg : -I * (t : ℂ) * (bulkEnergy p ω α n : ℂ) =
          ((-(t * bulkEnergy p ω α n) : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hnorm1, mul_one]

/-- **Spurious `α`-dependence of `bulkEnergy` vs `α`-independence of `rephasedEnergy`:**
For any positive-definite `PlaneSpec` (`g^{uu} > 0, det g > 0`) and `ω > 0`,
`rephasedEnergy p ω n ≤ bulkEnergy p ω α n`, with strict inequality iff `α ≠ 0 ∧ p.kap ≠ 0`. -/
theorem bulkEnergy_gt_rephasedEnergy (p : PlaneSpec) {ω : ℝ} (hguu : 0 < p.guu)
    (hdet : 0 < p.guu * p.gvv - p.guv ^ 2) (hω : 0 < ω) (α : ℝ) (n : ℕ) :
    rephasedEnergy p ω n ≤ bulkEnergy p ω α n ∧
    (rephasedEnergy p ω n < bulkEnergy p ω α n ↔ α ≠ 0 ∧ p.kap ≠ 0) := by
  have hn : 0 < (n : ℝ) + 1 / 2 := by positivity
  have hrew : rephasedEnergy p ω n = Real.sqrt (p.guu * ω ^ 2) * ((n : ℝ) + 1 / 2) := by
    unfold rephasedEnergy
    rw [Real.sqrt_mul hguu.le, Real.sqrt_sq hω.le]; ring
  rw [hrew]
  unfold bulkEnergy
  constructor
  · refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hn.le
    have hnn : 0 ≤ (p.guu * p.gvv - p.guv ^ 2) * α ^ 2 * p.kap ^ 2 := by positivity
    linarith
  · constructor
    · intro hlt
      have hsq : p.guu * ω ^ 2 < p.guu * ω ^ 2 + (p.guu * p.gvv - p.guv ^ 2) * α ^ 2 * p.kap ^ 2 := by
        have hlt' := (mul_lt_mul_iff_left₀ hn).mp hlt
        exact (Real.sqrt_lt_sqrt_iff (by positivity)).mp hlt'
      have hpos : 0 < (p.guu * p.gvv - p.guv ^ 2) * α ^ 2 * p.kap ^ 2 := by linarith
      constructor
      · intro h0; simp [h0] at hpos
      · intro h0; simp [h0] at hpos
    · rintro ⟨hα, hκ⟩
      refine mul_lt_mul_of_pos_right ?_ hn
      refine (Real.sqrt_lt_sqrt_iff (by positivity)).mpr ?_
      have hpos : 0 < (p.guu * p.gvv - p.guv ^ 2) * α ^ 2 * p.kap ^ 2 := by positivity
      linarith

/-- **Concrete harmonic-oscillator comparison on `T001_187.planeB` and `T001_187.planeC`:**
With the exact Yang–Mills magnetic potentials from `magneticEnergy_exB` (`ω_B = 2 π`) and
`magneticEnergy_exC` (`ω_C = 2 √2 π`), proves exact eigenvalues, effective frequencies, gauge
slopes (`0` on `planeB`, `α (3 + 8 π²) / (2 π (3 + 4 π²))` on `planeC`, nonzero for `α ≠ 0`),
and strict spectral separation `rephasedEnergy < bulkEnergy` for every `α ≠ 0`. -/
theorem planeB_planeC_spectral_comparison (α : ℝ) (n : ℕ) :
    (rephasedEnergy planeB (2 * π) n = (2 * (n : ℝ) + 1) * π ∧
     bulkPhaseSlope planeB α = 0 ∧
     bulkEffOmegaSq planeB (2 * π) α = 4 * π ^ 2 + 3 * α ^ 2 / (4 * π ^ 2 * (3 + 4 * π ^ 2)) ∧
     (rephasedEnergy planeB (2 * π) n < bulkEnergy planeB (2 * π) α n ↔ α ≠ 0)) ∧
    (rephasedEnergy planeC (2 * Real.sqrt 2 * π) n =
        2 * Real.sqrt 2 * π * Real.sqrt ((3 + 4 * π ^ 2) / (3 + 8 * π ^ 2)) * ((n : ℝ) + 1 / 2) ∧
     bulkPhaseSlope planeC α = α * (3 + 8 * π ^ 2) / (2 * π * (3 + 4 * π ^ 2)) ∧
     bulkEffOmegaSq planeC (2 * Real.sqrt 2 * π) α =
        8 * π ^ 2 + 3 * α ^ 2 / (4 * π ^ 2 * (3 + 4 * π ^ 2)) ∧
     (rephasedEnergy planeC (2 * Real.sqrt 2 * π) n <
        bulkEnergy planeC (2 * Real.sqrt 2 * π) α n ↔ α ≠ 0)) := by
  have hpi : 0 < π := Real.pi_pos
  have hB_guu : 0 < planeB.guu := by simp [planeB]
  have hB_det : 0 < planeB.guu * planeB.gvv - planeB.guv ^ 2 := by
    simp [planeB]; positivity
  have hC_guu : 0 < planeC.guu := by simp only [planeC]; positivity
  have hC_det_eq : planeC.guu * planeC.gvv - planeC.guv ^ 2 = 3 / (3 + 8 * π ^ 2) := by
    simp only [planeC]
    have hne : 1 + 8 * π ^ 2 / 3 ≠ 0 := by positivity
    have hne2 : 3 + 8 * π ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hC_det : 0 < planeC.guu * planeC.gvv - planeC.guv ^ 2 := by
    rw [hC_det_eq]; positivity
  have hkapB : planeB.kap ≠ 0 := by simp only [planeB]; positivity
  have hkapC : planeC.kap ≠ 0 := by simp only [planeC]; positivity
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [rephasedEnergy, planeB]; ring
  · simp [bulkPhaseSlope, planeB]
  · simp only [bulkEffOmegaSq, planeB]
    have h1 : 1 + 4 * π ^ 2 / 3 ≠ 0 := by positivity
    have h2 : 3 + 4 * π ^ 2 ≠ 0 := by positivity
    field_simp; ring
  · have h := (bulkEnergy_gt_rephasedEnergy planeB hB_guu hB_det (by positivity : 0 < 2 * π) α n).2
    simpa [hkapB] using h
  · simp only [rephasedEnergy, planeC]
    have hrew : (1 + 4 * π ^ 2 / 3) / (1 + 8 * π ^ 2 / 3) = (3 + 4 * π ^ 2) / (3 + 8 * π ^ 2) := by
      have h1 : 1 + 8 * π ^ 2 / 3 ≠ 0 := by positivity
      have h2 : 3 + 8 * π ^ 2 ≠ 0 := by positivity
      field_simp
    rw [hrew]
  · simp only [bulkPhaseSlope, planeC]
    have h1 : 1 + 8 * π ^ 2 / 3 ≠ 0 := by positivity
    have h2 : 1 + 4 * π ^ 2 / 3 ≠ 0 := by positivity
    have h3 : 3 + 4 * π ^ 2 ≠ 0 := by positivity
    field_simp; ring
  · simp only [bulkEffOmegaSq]
    rw [hC_det_eq]
    simp only [planeC]
    have hsq2 : (2 * Real.sqrt 2 * π) ^ 2 = 8 * π ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [hsq2]
    have h1 : 1 + 8 * π ^ 2 / 3 ≠ 0 := by positivity
    have h2 : 1 + 4 * π ^ 2 / 3 ≠ 0 := by positivity
    have h3 : 3 + 4 * π ^ 2 ≠ 0 := by positivity
    have h4 : 3 + 8 * π ^ 2 ≠ 0 := by positivity
    field_simp; ring
  · have h := (bulkEnergy_gt_rephasedEnergy planeC hC_guu hC_det
      (by positivity : 0 < 2 * Real.sqrt 2 * π) α n).2
    simpa [hkapC] using h

/-! ============================================================================
## Section 4: Concrete `4 × 4` Hermitian Truncation & `GaussLaw.boundedEvolution`
============================================================================ -/

/-- `2 × 2` complex matrix alias. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- `4 × 4` complex matrix alias for the `ℂ²_u ⊗ ℂ²_v` lattice truncation in the `G_0`-eigenbasis
`(|0,+⟩, |1,+⟩, |0,-⟩, |1,-⟩)`. -/
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ

/-- Continuous linear map on `Fin 4 → ℂ` induced by a `4 × 4` complex matrix. -/
def matCLM (M : Mat4) : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  (Matrix.toLin' M).toContinuousLinearMap

lemma matCLM_apply (M : Mat4) (v : Fin 4 → ℂ) : matCLM M v = M *ᵥ v := rfl

lemma matCLM_one : matCLM (1 : Mat4) = 1 := by
  ext v i; simp [matCLM_apply]

lemma matCLM_mul (A B : Mat4) : matCLM (A * B) = matCLM A * matCLM B := by
  ext v i; simp [matCLM_apply, Matrix.mulVec_mulVec]

lemma matCLM_add (A B : Mat4) : matCLM (A + B) = matCLM A + matCLM B := by
  ext v i; simp [matCLM_apply, Matrix.add_mulVec]

lemma matCLM_smul (c : ℂ) (A : Mat4) : matCLM (c • A) = c • matCLM A := by
  ext v i; simp [matCLM_apply, Matrix.smul_mulVec]

lemma matCLM_pow (A : Mat4) (n : ℕ) : matCLM (A ^ n) = matCLM A ^ n := by
  induction n with
  | zero => simp [matCLM_one]
  | succ k ih => rw [pow_succ, pow_succ, matCLM_mul, ih]

/-- Continuous `ℂ`-linear map version of `matCLM`, used to commute `NormedSpace.exp` with `matCLM`. -/
def matCLMHom : Mat4 →L[ℂ] ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := matCLM
      map_add' := matCLM_add
      map_smul' := matCLM_smul }

/-- Exact bridge between `GaussLaw.boundedEvolution (matCLM H) t` on `Fin 4 → ℂ` and the matrix
exponential `NormedSpace.exp ((-I * t) • H)` on `Mat4`. -/
theorem boundedEvolution_matCLM (H : Mat4) (t : ℝ) :
    boundedEvolution (matCLM H) t = matCLM (NormedSpace.exp ((-I * (t : ℂ)) • H)) := by
  have hexp (A : Mat4) : NormedSpace.exp (matCLM A) = matCLM (NormedSpace.exp A) := by
    have h1 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) A
    have h2 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (matCLM A)
    have hmap : HasSum (fun n : ℕ => matCLMHom (NormedSpace.expSeries ℂ Mat4 n (fun _ => A)))
        (matCLM (NormedSpace.exp A)) :=
      h1.map matCLMHom.toLinearMap matCLMHom.continuous
    have heq : (fun n : ℕ => matCLMHom (NormedSpace.expSeries ℂ Mat4 n (fun _ => A))) =
        fun n : ℕ => NormedSpace.expSeries ℂ ((Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)) n (fun _ => matCLM A) := by
      funext n
      simp only [NormedSpace.expSeries_apply_eq]
      change matCLM ((n.factorial : ℂ)⁻¹ • A ^ n) = (n.factorial : ℂ)⁻¹ • (matCLM A) ^ n
      rw [matCLM_smul, matCLM_pow]
    rw [heq] at hmap
    exact h2.unique hmap
  unfold boundedEvolution
  rw [← matCLM_smul, hexp]

/-- Unitarity of `NormedSpace.exp ((-I * t) • H)` for any Hermitian `4 × 4` matrix `H` (`Hᴴ = H`). -/
theorem exp_unitary_of_hermitian {H : Mat4} (hH : Hᴴ = H) (t : ℝ) :
    (NormedSpace.exp ((-I * (t : ℂ)) • H))ᴴ * NormedSpace.exp ((-I * (t : ℂ)) • H) = 1 ∧
    NormedSpace.exp ((-I * (t : ℂ)) • H) * (NormedSpace.exp ((-I * (t : ℂ)) • H))ᴴ = 1 := by
  have hskew : ((-I * (t : ℂ)) • H)ᴴ = -((-I * (t : ℂ)) • H) := by
    rw [Matrix.conjTranspose_smul, hH, star_mul', Complex.star_def, Complex.conj_ofReal,
      map_neg, Complex.conj_I, neg_neg, ← neg_smul]
    congr 1; ring
  have hc1 : Commute (-((-I * (t : ℂ)) • H)) ((-I * (t : ℂ)) • H) :=
    (Commute.refl _).neg_left
  have hc2 : Commute ((-I * (t : ℂ)) • H) (-((-I * (t : ℂ)) • H)) :=
    (Commute.refl _).neg_right
  constructor
  · rw [← Matrix.exp_conjTranspose, hskew, ← Matrix.exp_add_of_commute _ _ hc1,
      neg_add_cancel, NormedSpace.exp_zero]
  · rw [← Matrix.exp_conjTranspose, hskew, ← Matrix.exp_add_of_commute _ _ hc2,
      add_neg_cancel, NormedSpace.exp_zero]

/-- Block-diagonal `4 × 4` matrix `diag(A, B)` from two `2 × 2` blocks. -/
def blockDiag2 (A B : Mat2) : Mat4 :=
  Matrix.of ![![A 0 0, A 0 1, 0, 0],
              ![A 1 0, A 1 1, 0, 0],
              ![0, 0, B 0 0, B 0 1],
              ![0, 0, B 1 0, B 1 1]]

lemma blockDiag2_one : blockDiag2 (1 : Mat2) (1 : Mat2) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]

lemma blockDiag2_mul (A₁ B₁ A₂ B₂ : Mat2) :
    blockDiag2 A₁ B₁ * blockDiag2 A₂ B₂ = blockDiag2 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

lemma blockDiag2_add (A₁ B₁ A₂ B₂ : Mat2) :
    blockDiag2 A₁ B₁ + blockDiag2 A₂ B₂ = blockDiag2 (A₁ + A₂) (B₁ + B₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]

lemma blockDiag2_smul (c : ℂ) (A B : Mat2) :
    c • blockDiag2 A B = blockDiag2 (c • A) (c • B) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]

lemma blockDiag2_pow (A B : Mat2) (n : ℕ) :
    blockDiag2 A B ^ n = blockDiag2 (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp [blockDiag2_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, blockDiag2_mul]

lemma blockDiag2_conjTranspose (A B : Mat2) :
    (blockDiag2 A B)ᴴ = blockDiag2 Aᴴ Bᴴ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2]

/-- Matrix exponential preserves `2 × 2` block-diagonal structure:
`exp(blockDiag2 A B) = blockDiag2 (exp A) (exp B)`. -/
lemma exp_blockDiag2 (A B : Mat2) :
    NormedSpace.exp (blockDiag2 A B) = blockDiag2 (NormedSpace.exp A) (NormedSpace.exp B) := by
  let inlHom : Mat2 →L[ℂ] Mat4 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => blockDiag2 X 0
        map_add' := fun X Y => by simpa using (blockDiag2_add X 0 Y 0).symm
        map_smul' := fun c X => by simpa using (blockDiag2_smul c X 0).symm }
  let inrHom : Mat2 →L[ℂ] Mat4 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Y => blockDiag2 0 Y
        map_add' := fun X Y => by simpa using (blockDiag2_add 0 X 0 Y).symm
        map_smul' := fun c X => by simpa using (blockDiag2_smul c 0 X).symm }
  have hA := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) A).map inlHom.toLinearMap inlHom.continuous
  have hB := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) B).map inrHom.toLinearMap inrHom.continuous
  have hAB := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (blockDiag2 A B)
  have hsum := hA.add hB
  have htarget : inlHom (NormedSpace.exp A) + inrHom (NormedSpace.exp B) =
      blockDiag2 (NormedSpace.exp A) (NormedSpace.exp B) := by
    change blockDiag2 (NormedSpace.exp A) 0 + blockDiag2 0 (NormedSpace.exp B) = _
    rw [blockDiag2_add, add_zero, zero_add]
  have heq : (fun n : ℕ => inlHom (NormedSpace.expSeries ℂ Mat2 n (fun _ => A)) +
        inrHom (NormedSpace.expSeries ℂ Mat2 n (fun _ => B))) =
      fun n : ℕ => NormedSpace.expSeries ℂ Mat4 n (fun _ => blockDiag2 A B) := by
    funext n
    simp only [NormedSpace.expSeries_apply_eq]
    change blockDiag2 ((n.factorial : ℂ)⁻¹ • A ^ n) 0 + blockDiag2 0 ((n.factorial : ℂ)⁻¹ • B ^ n) =
      (n.factorial : ℂ)⁻¹ • (blockDiag2 A B) ^ n
    rw [blockDiag2_add, add_zero, zero_add, blockDiag2_pow, blockDiag2_smul]
  change HasSum (fun n : ℕ => inlHom (NormedSpace.expSeries ℂ Mat2 n (fun _ => A)) +
      inrHom (NormedSpace.expSeries ℂ Mat2 n (fun _ => B))) _ at hsum
  rw [heq] at hsum
  exact (hAB.unique hsum).trans htarget

/-- Parametrized `2 × 2` Hermitian matrix `μ I - δ Z - r (cos φ X + sin φ Y)`. -/
def herm2x2 (μ δ r φ : ℝ) : Mat2 :=
  !![((μ - δ : ℝ) : ℂ), -(r : ℂ) * Complex.exp (-I * (φ : ℂ));
     -(r : ℂ) * Complex.exp (I * (φ : ℂ)), ((μ + δ : ℝ) : ℂ)]

/-- Traceless part `B = δ Z + r (cos φ X + sin φ Y)` of `herm2x2` (satisfying `herm2x2 = μ I - B`
and `B² = (r² + δ²) I`). -/
def traceless2x2 (δ r φ : ℝ) : Mat2 :=
  !![(δ : ℂ), (r : ℂ) * Complex.exp (-I * (φ : ℂ));
     (r : ℂ) * Complex.exp (I * (φ : ℂ)), -(δ : ℂ)]

lemma herm2x2_hermitian (μ δ r φ : ℝ) : (herm2x2 μ δ r φ)ᴴ = herm2x2 μ δ r φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm2x2, Matrix.conjTranspose_apply, ← Complex.exp_conj]

lemma traceless2x2_sq (δ r φ : ℝ) :
    traceless2x2 δ r φ * traceless2x2 δ r φ = ((r ^ 2 + δ ^ 2 : ℝ) : ℂ) • (1 : Mat2) := by
  have hexp : Complex.exp (-(I * (φ : ℂ))) * Complex.exp (I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hexp' : Complex.exp (I * (φ : ℂ)) * Complex.exp (-(I * (φ : ℂ))) = 1 := by
    rw [mul_comm, hexp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceless2x2, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (r : ℂ) ^ 2 * hexp
  · ring
  · ring
  · linear_combination (r : ℂ) ^ 2 * hexp'

/-- **Exact closed-form `2 × 2` Hermitian matrix exponential via spectral projections:**
for `Ω := √(r² + δ²) > 0`,
`exp(-i t herm2x2 μ δ r φ) = e^{-i t μ} (cos(Ω t) I + i (sin(Ω t) / Ω) traceless2x2 δ r φ)`. -/
theorem exp_herm2x2 (μ δ r φ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (hΩsq : Ω ^ 2 = r ^ 2 + δ ^ 2) (t : ℝ) :
    NormedSpace.exp ((-I * (t : ℂ)) • herm2x2 μ δ r φ) =
      Complex.exp (-I * (t : ℂ) * (μ : ℂ)) •
        (((Real.cos (Ω * t) : ℝ) : ℂ) • (1 : Mat2) +
          (I * ((Real.sin (Ω * t) / Ω : ℝ) : ℂ)) • traceless2x2 δ r φ) := by
  let B := traceless2x2 δ r φ
  have hdecomp : (-I * (t : ℂ)) • herm2x2 μ δ r φ =
      ((-I * (t : ℂ) * (μ : ℂ)) • (1 : Mat2)) + t • (I • B) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [herm2x2, B, traceless2x2, Complex.ofReal_sub, Complex.ofReal_add] <;> ring
  have hcomm : Commute ((-I * (t : ℂ) * (μ : ℂ)) • (1 : Mat2)) (t • (I • B)) :=
    (Commute.one_left _).smul_left _
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm]
  have hexp_scalar : NormedSpace.exp ((-I * (t : ℂ) * (μ : ℂ)) • (1 : Mat2)) =
      Complex.exp (-I * (t : ℂ) * (μ : ℂ)) • (1 : Mat2) := by
    have hdiag : (-I * (t : ℂ) * (μ : ℂ)) • (1 : Mat2) =
        Matrix.diagonal (fun _ : Fin 2 => -I * (t : ℂ) * (μ : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hdiag, Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_eq_exp_ℂ]
  rw [hexp_scalar, smul_mul_assoc, one_mul]
  congr 1
  have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  have hB2 : B * B = ((Ω : ℂ) ^ 2) • (1 : Mat2) := by
    have h := traceless2x2_sq δ r φ
    rw [← hΩsq] at h
    simpa [B, Complex.ofReal_pow] using h
  set Pp : Mat2 := (2 : ℂ)⁻¹ • ((1 : Mat2) + (Ω : ℂ)⁻¹ • B) with hPp_def
  set Pm : Mat2 := (2 : ℂ)⁻¹ • ((1 : Mat2) - (Ω : ℂ)⁻¹ • B) with hPm_def
  have hadd : Pp + Pm = 1 := by
    rw [hPp_def, hPm_def, ← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]
    have h2 : (2 : ℂ)⁻¹ * (2 : ℂ) = 1 := inv_mul_cancel₀ two_ne_zero
    rw [h2, one_smul]
  have hB_sq_inv : ((Ω : ℂ)⁻¹ • B) * ((Ω : ℂ)⁻¹ • B) = 1 := by
    rw [smul_mul_smul_comm, hB2, smul_smul]
    have h1 : (Ω : ℂ)⁻¹ * (Ω : ℂ)⁻¹ * (Ω : ℂ) ^ 2 = 1 := by field_simp
    rw [h1, one_smul]
  have hPp2 : Pp * Pp = Pp := by
    rw [hPp_def, smul_mul_smul_comm]
    simp only [mul_add, add_mul, mul_one, one_mul, hB_sq_inv]
    have h2 : (1 : Mat2) + (Ω : ℂ)⁻¹ • B + ((Ω : ℂ)⁻¹ • B + (1 : Mat2)) =
        (2 : ℂ) • ((1 : Mat2) + (Ω : ℂ)⁻¹ • B) := by
      rw [smul_add, two_smul, two_smul]; abel
    rw [h2, smul_smul]
    have hc : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ := by ring
    rw [hc]
  have hPm2 : Pm * Pm = Pm := by
    rw [hPm_def, smul_mul_smul_comm]
    simp only [mul_sub, sub_mul, mul_one, one_mul, hB_sq_inv]
    have h2 : (1 : Mat2) - (Ω : ℂ)⁻¹ • B - ((Ω : ℂ)⁻¹ • B - (1 : Mat2)) =
        (2 : ℂ) • ((1 : Mat2) - (Ω : ℂ)⁻¹ • B) := by
      rw [smul_sub, two_smul, two_smul]; abel
    rw [h2, smul_smul]
    have hc : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ := by ring
    rw [hc]
  have hPpm : Pp * Pm = 0 := by
    rw [hPp_def, hPm_def, smul_mul_smul_comm]
    simp only [mul_sub, add_mul, mul_one, one_mul, hB_sq_inv]
    have h0 : (1 : Mat2) + (Ω : ℂ)⁻¹ • B - ((Ω : ℂ)⁻¹ • B + (1 : Mat2)) = 0 := by abel
    rw [h0, smul_zero]
  have hPmp : Pm * Pp = 0 := by
    rw [hPp_def, hPm_def, smul_mul_smul_comm]
    simp only [mul_add, sub_mul, mul_one, one_mul, hB_sq_inv]
    have h0 : (1 : Mat2) - (Ω : ℂ)⁻¹ • B + ((Ω : ℂ)⁻¹ • B - (1 : Mat2)) = 0 := by abel
    rw [h0, smul_zero]
  let smulPp : ℂ →L[ℂ] Mat2 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => z • Pp
        map_add' := fun z w => add_smul z w Pp
        map_smul' := fun c z => (smul_smul c z Pp).symm }
  let smulPm : ℂ →L[ℂ] Mat2 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun z => z • Pm
        map_add' := fun z w => add_smul z w Pm
        map_smul' := fun c z => (smul_smul c z Pm).symm }
  have hspec_pow (a b : ℂ) (n : ℕ) : (a • Pp + b • Pm) ^ n = a ^ n • Pp + b ^ n • Pm := by
    induction n with
    | zero => simpa using hadd.symm
    | succ k ih =>
      rw [pow_succ, ih, add_mul, mul_add, mul_add]
      have h1 : (a ^ k • Pp) * (a • Pp) = a ^ (k + 1) • Pp := by
        rw [smul_mul_smul_comm, hPp2, pow_succ]
      have h2 : (a ^ k • Pp) * (b • Pm) = 0 := by rw [smul_mul_smul_comm, hPpm, smul_zero]
      have h3 : (b ^ k • Pm) * (a • Pp) = 0 := by rw [smul_mul_smul_comm, hPmp, smul_zero]
      have h4 : (b ^ k • Pm) * (b • Pm) = b ^ (k + 1) • Pm := by
        rw [smul_mul_smul_comm, hPm2, pow_succ]
      rw [h1, h2, h3, h4, add_zero, zero_add]
  have hexp_spec (a b : ℂ) :
      NormedSpace.exp (a • Pp + b • Pm) = Complex.exp a • Pp + Complex.exp b • Pm := by
    have ha := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) a).map smulPp.toLinearMap smulPp.continuous
    have hb := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) b).map smulPm.toLinearMap smulPm.continuous
    have hab := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (a • Pp + b • Pm)
    have hsum := ha.add hb
    have heq : (fun n : ℕ => smulPp (NormedSpace.expSeries ℂ ℂ n (fun _ => a)) +
          smulPm (NormedSpace.expSeries ℂ ℂ n (fun _ => b))) =
        fun n : ℕ => NormedSpace.expSeries ℂ Mat2 n (fun _ => a • Pp + b • Pm) := by
      funext n
      simp only [NormedSpace.expSeries_apply_eq]
      change ((n.factorial : ℂ)⁻¹ * a ^ n) • Pp + ((n.factorial : ℂ)⁻¹ * b ^ n) • Pm =
        (n.factorial : ℂ)⁻¹ • (a • Pp + b • Pm) ^ n
      rw [hspec_pow, smul_add, mul_smul, mul_smul]
    change HasSum (fun n : ℕ => smulPp (NormedSpace.expSeries ℂ ℂ n (fun _ => a)) +
        smulPm (NormedSpace.expSeries ℂ ℂ n (fun _ => b))) _ at hsum
    rw [heq] at hsum
    have huniq := hab.unique hsum
    change NormedSpace.exp (a • Pp + b • Pm) = NormedSpace.exp a • Pp + NormedSpace.exp b • Pm at huniq
    rw [← Complex.exp_eq_exp_ℂ] at huniq
    exact huniq
  have hlin_comb (c₁ c₂ : ℂ) :
      c₁ • Pp + c₂ • Pm = ((c₁ + c₂) * (2 : ℂ)⁻¹) • (1 : Mat2) +
        ((c₁ - c₂) * (2 : ℂ)⁻¹ * (Ω : ℂ)⁻¹) • B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hPp_def, hPm_def, B, traceless2x2] <;> ring
  have hgen : t • (I • B) = (I * ((Ω * t : ℝ) : ℂ)) • Pp + (-I * ((Ω * t : ℝ) : ℂ)) • Pm := by
    rw [hlin_comb]
    have h1 : (I * ((Ω * t : ℝ) : ℂ) + -I * ((Ω * t : ℝ) : ℂ)) * (2 : ℂ)⁻¹ = 0 := by ring
    have h2 : (I * ((Ω * t : ℝ) : ℂ) - -I * ((Ω * t : ℝ) : ℂ)) * (2 : ℂ)⁻¹ * (Ω : ℂ)⁻¹ =
        (t : ℂ) * I := by
      push_cast; field_simp; ring
    rw [h1, h2, zero_smul, zero_add, ← Complex.real_smul, smul_assoc]
  rw [hgen, hexp_spec, hlin_comb]
  have hcos : (Complex.exp (I * ((Ω * t : ℝ) : ℂ)) + Complex.exp (-I * ((Ω * t : ℝ) : ℂ))) * (2 : ℂ)⁻¹ =
      ((Real.cos (Ω * t) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : ((Ω * t : ℝ) : ℂ) * I = I * ((Ω * t : ℝ) : ℂ) := mul_comm _ _
    have h2 : -((Ω * t : ℝ) : ℂ) * I = -I * ((Ω * t : ℝ) : ℂ) := by ring
    rw [h1, h2]; ring
  have hsin : (Complex.exp (I * ((Ω * t : ℝ) : ℂ)) - Complex.exp (-I * ((Ω * t : ℝ) : ℂ))) * (2 : ℂ)⁻¹ * (Ω : ℂ)⁻¹ =
      I * ((Real.sin (Ω * t) / Ω : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_sin, Complex.sin]
    have h1 : ((Ω * t : ℝ) : ℂ) * I = I * ((Ω * t : ℝ) : ℂ) := mul_comm _ _
    have h2 : -((Ω * t : ℝ) : ℂ) * I = -(I * ((Ω * t : ℝ) : ℂ)) := by ring
    have h3 : -I * ((Ω * t : ℝ) : ℂ) = -(I * ((Ω * t : ℝ) : ℂ)) := by ring
    rw [h1, h2, h3]
    field_simp [Complex.I_ne_zero]
    linear_combination (Complex.exp (I * ((Ω * t : ℝ) : ℂ)) -
      Complex.exp (-(I * ((Ω * t : ℝ) : ℂ)))) * Complex.I_sq
  rw [hcos, hsin]

/-- Unitary rephasing matrix `U_τ` in the `G_0`-eigenbasis `(|0,+⟩, |1,+⟩, |0,-⟩, |1,-⟩)`. -/
def unitaryPhase4 (p : PlaneSpec) (τ : ℝ) : Mat4 :=
  let e : ℂ := Complex.exp (I * ((τ * (p.c0 + p.gam / 2) : ℝ) : ℂ))
  let c : ℂ := e * ((Real.cos (τ * p.gam / 2) : ℝ) : ℂ)
  let s : ℂ := -I * e * ((Real.sin (τ * p.gam / 2) : ℝ) : ℂ)
  Matrix.of ![![1, 0, 0, 0],
              ![0, c, 0, s],
              ![0, 0, 1, 0],
              ![0, s, 0, c]]

/-- Hadamard change-of-basis matrix from the `G_0`-eigenbasis `(|0,+⟩, |1,+⟩, |0,-⟩, |1,-⟩)` to
the computational lattice basis `(|0,0⟩, |0,1⟩, |1,0⟩, |1,1⟩)`. -/
def hadamard4 : Mat4 :=
  let invs : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  Matrix.of ![![invs, 0, invs, 0],
              ![invs, 0, -invs, 0],
              ![0, invs, 0, invs],
              ![0, invs, 0, -invs]]

/-- Base constraint projection `G_0 = diag(0, 0, 1, 1)` in the `G_0`-eigenbasis. -/
def G0_mat : Mat4 := Matrix.diagonal ![0, 0, 1, 1]

/-- Conjugated constraint projection `G_s = U_s G_0 U_sᴴ` on `ℂ⁴`. -/
def Gs_mat (p : PlaneSpec) (s : ℝ) : Mat4 :=
  unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ

/-- Exact group law, unitarity, Hadamard diagonalization, and lattice periodicity of `unitaryPhase4`
and `Gs_mat`. -/
theorem unitaryPhase4_and_Gs_properties (p : PlaneSpec) (τ₁ τ₂ s : ℝ) :
    unitaryPhase4 p τ₁ * unitaryPhase4 p τ₂ = unitaryPhase4 p (τ₁ + τ₂) ∧
    (unitaryPhase4 p s)ᴴ = unitaryPhase4 p (-s) ∧
    unitaryPhase4 p s * (unitaryPhase4 p s)ᴴ = 1 ∧
    (unitaryPhase4 p s)ᴴ * unitaryPhase4 p s = 1 ∧
    (Gs_mat p s)ᴴ = Gs_mat p s ∧
    Gs_mat p s * Gs_mat p s = Gs_mat p s ∧
    hadamard4 * unitaryPhase4 p s * hadamard4ᴴ =
      Matrix.diagonal ![1, 1, Complex.exp (I * ((s * p.c0 : ℝ) : ℂ)),
        Complex.exp (I * ((s * (p.c0 + p.gam) : ℝ) : ℂ))] ∧
    (p.gam ≠ 0 → Gs_mat p (s + 2 * π / p.gam) = Gs_mat p s) := by
  have hmul (a b : ℝ) : unitaryPhase4 p a * unitaryPhase4 p b = unitaryPhase4 p (a + b) := by
    have he : Complex.exp (I * ((a * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
        Complex.exp (I * ((b * (p.c0 + p.gam / 2) : ℝ) : ℂ)) =
        Complex.exp (I * (((a + b) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have heC : Complex.exp (I * ((a : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) *
        Complex.exp (I * ((b : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) =
        Complex.exp (I * (((a : ℂ) + (b : ℂ)) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using he
    have hcos : Complex.cos (((a : ℂ) + (b : ℂ)) * (p.gam : ℂ) / 2) =
        Complex.cos ((a : ℂ) * (p.gam : ℂ) / 2) * Complex.cos ((b : ℂ) * (p.gam : ℂ) / 2) -
          Complex.sin ((a : ℂ) * (p.gam : ℂ) / 2) * Complex.sin ((b : ℂ) * (p.gam : ℂ) / 2) := by
      rw [show ((a : ℂ) + (b : ℂ)) * (p.gam : ℂ) / 2 =
        (a : ℂ) * (p.gam : ℂ) / 2 + (b : ℂ) * (p.gam : ℂ) / 2 by ring, Complex.cos_add]
    have hsin : Complex.sin (((a : ℂ) + (b : ℂ)) * (p.gam : ℂ) / 2) =
        Complex.sin ((a : ℂ) * (p.gam : ℂ) / 2) * Complex.cos ((b : ℂ) * (p.gam : ℂ) / 2) +
          Complex.cos ((a : ℂ) * (p.gam : ℂ) / 2) * Complex.sin ((b : ℂ) * (p.gam : ℂ) / 2) := by
      rw [show ((a : ℂ) + (b : ℂ)) * (p.gam : ℂ) / 2 =
        (a : ℂ) * (p.gam : ℂ) / 2 + (b : ℂ) * (p.gam : ℂ) / 2 by ring, Complex.sin_add]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [unitaryPhase4, Matrix.mul_apply, Fin.sum_univ_four]
    · rw [hcos, ← heC]
      linear_combination
        (Complex.exp (I * ((a : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) *
          Complex.exp (I * ((b : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) *
          Complex.sin ((a : ℂ) * (p.gam : ℂ) / 2) * Complex.sin ((b : ℂ) * (p.gam : ℂ) / 2)) *
          Complex.I_sq
    · rw [hsin, ← heC]; ring
    · rw [hsin, ← heC]; ring
    · rw [hcos, ← heC]
      linear_combination
        (Complex.exp (I * ((a : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) *
          Complex.exp (I * ((b : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) *
          Complex.sin ((a : ℂ) * (p.gam : ℂ) / 2) * Complex.sin ((b : ℂ) * (p.gam : ℂ) / 2)) *
          Complex.I_sq
  have hzero : unitaryPhase4 p 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [unitaryPhase4]
  have hadj (a : ℝ) : (unitaryPhase4 p a)ᴴ = unitaryPhase4 p (-a) := by
    have hI_s : star I = -I := Complex.conj_I
    have hcos_s (x : ℝ) : star (((Real.cos x : ℝ) : ℂ)) = ((Real.cos x : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hsin_s (x : ℝ) : star (((Real.sin x : ℝ) : ℂ)) = ((Real.sin x : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hexp_s : star (Complex.exp (I * ((a * (p.c0 + p.gam / 2) : ℝ) : ℂ))) =
        Complex.exp (I * (((-a) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 1; push_cast; ring
    have harg : (-a) * p.gam / 2 = -(a * p.gam / 2) := by ring
    have hc : star (Complex.exp (I * ((a * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
          ((Real.cos (a * p.gam / 2) : ℝ) : ℂ)) =
        Complex.exp (I * (((-a) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
          ((Real.cos ((-a) * p.gam / 2) : ℝ) : ℂ) := by
      rw [star_mul', hcos_s, hexp_s, harg, Real.cos_neg]
    have hs : star (-I * Complex.exp (I * ((a * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
          ((Real.sin (a * p.gam / 2) : ℝ) : ℂ)) =
        -I * Complex.exp (I * (((-a) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
          ((Real.sin ((-a) * p.gam / 2) : ℝ) : ℂ) := by
      rw [star_mul', star_mul', star_neg, hI_s, hsin_s, hexp_s, harg, Real.sin_neg,
        Complex.ofReal_neg]; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [unitaryPhase4, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals first | exact star_zero _ | exact star_one _ | exact hc | exact hs
  have hunit1 : unitaryPhase4 p s * (unitaryPhase4 p s)ᴴ = 1 := by
    rw [hadj s, hmul s (-s), add_neg_cancel, hzero]
  have hunit2 : (unitaryPhase4 p s)ᴴ * unitaryPhase4 p s = 1 := by
    rw [hadj s, hmul (-s) s, neg_add_cancel, hzero]
  have hG0_herm : G0_matᴴ = G0_mat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G0_mat]
  have hG0_sq : G0_mat * G0_mat = G0_mat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G0_mat, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨hmul τ₁ τ₂, hadj s, hunit1, hunit2, ?_, ?_, ?_, ?_⟩
  · unfold Gs_mat
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG0_herm, Matrix.mul_assoc]
  · unfold Gs_mat
    calc unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ *
          (unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ)
        = unitaryPhase4 p s * G0_mat * ((unitaryPhase4 p s)ᴴ * unitaryPhase4 p s) * G0_mat *
            (unitaryPhase4 p s)ᴴ := by simp only [Matrix.mul_assoc]
      _ = unitaryPhase4 p s * (G0_mat * G0_mat) * (unitaryPhase4 p s)ᴴ := by
            rw [hunit2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ := by rw [hG0_sq]
  · have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [← _root_.mul_inv, hsq]
    have h2sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * 2 = 1 := by
      rw [sq, h2]; norm_num
    have he_minus :
        Complex.exp (I * ((s : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) *
          (Complex.cos ((s : ℂ) * (p.gam : ℂ) / 2) - I * Complex.sin ((s : ℂ) * (p.gam : ℂ) / 2)) =
        Complex.exp (I * ((s : ℂ) * (p.c0 : ℂ))) := by
      have h1 : Complex.cos ((s : ℂ) * (p.gam : ℂ) / 2) - I * Complex.sin ((s : ℂ) * (p.gam : ℂ) / 2) =
          Complex.exp (-((s : ℂ) * (p.gam : ℂ) / 2) * I) := by
        rw [Complex.exp_mul_I]; simp [mul_comm, sub_eq_add_neg]
      rw [h1, ← Complex.exp_add]; congr 1; ring
    have he_plus :
        Complex.exp (I * ((s : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) *
          (Complex.cos ((s : ℂ) * (p.gam : ℂ) / 2) + I * Complex.sin ((s : ℂ) * (p.gam : ℂ) / 2)) =
        Complex.exp (I * ((s : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ)))) := by
      have h1 : Complex.cos ((s : ℂ) * (p.gam : ℂ) / 2) + I * Complex.sin ((s : ℂ) * (p.gam : ℂ) / 2) =
          Complex.exp (((s : ℂ) * (p.gam : ℂ) / 2) * I) := by
        rw [Complex.exp_mul_I]; simp [mul_comm]
      rw [h1, ← Complex.exp_add]; congr 1; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard4, unitaryPhase4, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four]
    · linear_combination h2sq
    · linear_combination h2sq
    · rw [← he_minus]
      linear_combination
        (Complex.exp (I * ((s : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) *
          (Complex.cos ((s : ℂ) * (p.gam : ℂ) / 2) - I * Complex.sin ((s : ℂ) * (p.gam : ℂ) / 2))) * h2sq
    · ring
    · ring
    · rw [← he_plus]
      linear_combination
        (Complex.exp (I * ((s : ℂ) * ((p.c0 : ℂ) + (p.gam : ℂ) / 2))) *
          (Complex.cos ((s : ℂ) * (p.gam : ℂ) / 2) + I * Complex.sin ((s : ℂ) * (p.gam : ℂ) / 2))) * h2sq
  · intro hgam
    have hper_diag : unitaryPhase4 p (2 * π / p.gam) =
        Matrix.diagonal ![1, -Complex.exp (I * (((2 * π / p.gam) * (p.c0 + p.gam / 2) : ℝ) : ℂ)),
          1, -Complex.exp (I * (((2 * π / p.gam) * (p.c0 + p.gam / 2) : ℝ) : ℂ))] := by
      have harg : (2 * π / p.gam) * p.gam / 2 = π := by field_simp
      ext i j; fin_cases i <;> fin_cases j <;> simp [unitaryPhase4, harg]
    have hcomm_per : unitaryPhase4 p (2 * π / p.gam) * G0_mat = G0_mat * unitaryPhase4 p (2 * π / p.gam) := by
      rw [hper_diag]
      ext i j; fin_cases i <;> fin_cases j <;> simp [G0_mat, Matrix.mul_apply, Matrix.diagonal_apply]
    have hper_unit : unitaryPhase4 p (2 * π / p.gam) * (unitaryPhase4 p (2 * π / p.gam))ᴴ = 1 := by
      rw [hadj, hmul, add_neg_cancel, hzero]
    unfold Gs_mat
    rw [← hmul s (2 * π / p.gam), Matrix.conjTranspose_mul]
    calc unitaryPhase4 p s * unitaryPhase4 p (2 * π / p.gam) * G0_mat *
          ((unitaryPhase4 p (2 * π / p.gam))ᴴ * (unitaryPhase4 p s)ᴴ)
        = unitaryPhase4 p s * (unitaryPhase4 p (2 * π / p.gam) * G0_mat) *
            (unitaryPhase4 p (2 * π / p.gam))ᴴ * (unitaryPhase4 p s)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = unitaryPhase4 p s * G0_mat *
            (unitaryPhase4 p (2 * π / p.gam) * (unitaryPhase4 p (2 * π / p.gam))ᴴ) *
            (unitaryPhase4 p s)ᴴ := by
            rw [hcomm_per]; simp only [Matrix.mul_assoc]
      _ = unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ := by
            rw [hper_unit, Matrix.mul_one]

/-- Base `4 × 4` Hermitian Hamiltonian `H_0 = diag(H_{0,+}, H_{0,-})` in the `G_0`-eigenbasis. -/
def H0_mat (p : PlaneSpec) (ω : ℝ) : Mat4 :=
  blockDiag2
    (herm2x2 (p.guu + ω ^ 2 / 4) (ω ^ 2 / 4) p.guu 0)
    (herm2x2 (p.guu + 2 * p.guv + 2 * p.gvv + ω ^ 2 / 4) (ω ^ 2 / 4) (p.guu + 2 * p.guv) 0)

/-- Model B `4 × 4` Hermitian Hamiltonian `H_α^reph = U_α H_0 U_αᴴ`. -/
def H_reph_mat (p : PlaneSpec) (ω α : ℝ) : Mat4 :=
  unitaryPhase4 p α * H0_mat p ω * (unitaryPhase4 p α)ᴴ

/-- Model A `4 × 4` Hermitian Hamiltonian `H_α^bulk = diag(H_{α,+}^{(A)}, H_{α,-}^{(A)})`
(keeping `c₀` bulk conjugation on `P_u` and additive `-α κ u_op` shift on `P_v`). -/
def H_bulk_mat (p : PlaneSpec) (ω α : ℝ) : Mat4 :=
  let rA := p.guu - (1 / 2) * p.guv * α * p.kap
  let dAp := ω ^ 2 / 4 - (1 / 2) * p.guv * α * p.kap + (1 / 4) * p.gvv * α ^ 2 * p.kap ^ 2
  let dAm := ω ^ 2 / 4 - (1 / 2) * (p.guv + 2 * p.gvv) * α * p.kap + (1 / 4) * p.gvv * α ^ 2 * p.kap ^ 2
  blockDiag2
    (herm2x2 (p.guu + dAp) dAp rA (α * p.c0))
    (herm2x2 (p.guu + 2 * p.guv + 2 * p.gvv + dAm) dAm (rA + 2 * p.guv) (α * p.c0))

lemma H0_mat_hermitian (p : PlaneSpec) (ω : ℝ) : (H0_mat p ω)ᴴ = H0_mat p ω := by
  unfold H0_mat; rw [blockDiag2_conjTranspose, herm2x2_hermitian, herm2x2_hermitian]

lemma H_reph_mat_hermitian (p : PlaneSpec) (ω α : ℝ) : (H_reph_mat p ω α)ᴴ = H_reph_mat p ω α := by
  unfold H_reph_mat
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    H0_mat_hermitian, Matrix.mul_assoc]

lemma H_bulk_mat_hermitian (p : PlaneSpec) (ω α : ℝ) : (H_bulk_mat p ω α)ᴴ = H_bulk_mat p ω α := by
  unfold H_bulk_mat; rw [blockDiag2_conjTranspose, herm2x2_hermitian, herm2x2_hermitian]

/-- Kernel witness vector `ψ₀ = |0,+⟩ = ![1, 0, 0, 0]` (lies in `ker (Gs_mat p s)` for EVERY `p, s`). -/
def psi0 : Fin 4 → ℂ := ![1, 0, 0, 0]

/-- Second kernel basis vector `ψ₁(s) = U_s |1,+⟩ ∈ ker (Gs_mat p s)`. -/
def psi1 (p : PlaneSpec) (s : ℝ) : Fin 4 → ℂ := unitaryPhase4 p s *ᵥ ![0, 1, 0, 0]

lemma psi0_mem_ker_Gs (p : PlaneSpec) (s : ℝ) : Gs_mat p s *ᵥ psi0 = 0 := by
  have hUa : (unitaryPhase4 p s)ᴴ *ᵥ psi0 = psi0 := by
    ext i; fin_cases i <;>
      simp [unitaryPhase4, psi0, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.conjTranspose_apply]
  have hG0 : G0_mat *ᵥ psi0 = 0 := by
    ext i; fin_cases i <;> simp [G0_mat, psi0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  unfold Gs_mat
  rw [← Matrix.mulVec_mulVec, hUa, ← Matrix.mulVec_mulVec, hG0, Matrix.mulVec_zero]

lemma psi1_mem_ker_Gs (p : PlaneSpec) (s : ℝ) : Gs_mat p s *ᵥ psi1 p s = 0 := by
  unfold Gs_mat psi1
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    (unitaryPhase4_and_Gs_properties p 0 0 s).2.2.2.1, Matrix.mul_one]
  ext i; fin_cases i <;>
    simp [unitaryPhase4, G0_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply]

/-- Helper: conjugation of a matrix exponential by `unitaryPhase4 p α`. -/
lemma exp_unitaryPhase4_conj (p : PlaneSpec) (α : ℝ) (M : Mat4) :
    NormedSpace.exp (unitaryPhase4 p α * M * (unitaryPhase4 p α)ᴴ) =
      unitaryPhase4 p α * NormedSpace.exp M * (unitaryPhase4 p α)ᴴ := by
  have hU2 := (unitaryPhase4_and_Gs_properties p 0 0 α).2.2.2.1
  let conjHom : Mat4 →L[ℂ] Mat4 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => unitaryPhase4 p α * X * (unitaryPhase4 p α)ᴴ
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c X => by simp }
  have hpow (n : ℕ) : (unitaryPhase4 p α * M * (unitaryPhase4 p α)ᴴ) ^ n =
      unitaryPhase4 p α * M ^ n * (unitaryPhase4 p α)ᴴ := by
    induction n with
    | zero => simpa using (unitaryPhase4_and_Gs_properties p 0 0 α).2.2.1.symm
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      calc unitaryPhase4 p α * M ^ k * (unitaryPhase4 p α)ᴴ *
            (unitaryPhase4 p α * M * (unitaryPhase4 p α)ᴴ)
          = unitaryPhase4 p α * M ^ k * ((unitaryPhase4 p α)ᴴ * unitaryPhase4 p α) * M *
              (unitaryPhase4 p α)ᴴ := by simp only [Matrix.mul_assoc]
        _ = unitaryPhase4 p α * (M ^ k * M) * (unitaryPhase4 p α)ᴴ := by
              rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h1 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) M
  have h2 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (unitaryPhase4 p α * M * (unitaryPhase4 p α)ᴴ)
  have hmap : HasSum (fun n : ℕ => conjHom (NormedSpace.expSeries ℂ Mat4 n (fun _ => M)))
      (unitaryPhase4 p α * NormedSpace.exp M * (unitaryPhase4 p α)ᴴ) :=
    h1.map conjHom.toLinearMap conjHom.continuous
  have heq : (fun n : ℕ => conjHom (NormedSpace.expSeries ℂ Mat4 n (fun _ => M))) =
      fun n : ℕ => NormedSpace.expSeries ℂ Mat4 n (fun _ => unitaryPhase4 p α * M * (unitaryPhase4 p α)ᴴ) := by
    funext n
    simp only [NormedSpace.expSeries_apply_eq]
    change unitaryPhase4 p α * ((n.factorial : ℂ)⁻¹ • M ^ n) * (unitaryPhase4 p α)ᴴ =
      (n.factorial : ℂ)⁻¹ • (unitaryPhase4 p α * M * (unitaryPhase4 p α)ᴴ) ^ n
    rw [hpow, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq] at hmap
  exact h2.unique hmap

/-- Helper: unitary conjugation equivalence `Commute M (Gs_mat p s) ↔ Commute (U_sᴴ M U_s) G0_mat`. -/
lemma commute_Gs_iff_G0 (p : PlaneSpec) (M : Mat4) (s : ℝ) :
    Commute M (Gs_mat p s) ↔ Commute ((unitaryPhase4 p s)ᴴ * M * unitaryPhase4 p s) G0_mat := by
  have hU1 := (unitaryPhase4_and_Gs_properties p 0 0 s).2.2.1
  have hU2 := (unitaryPhase4_and_Gs_properties p 0 0 s).2.2.2.1
  constructor
  · intro hc
    change (unitaryPhase4 p s)ᴴ * M * unitaryPhase4 p s * G0_mat =
      G0_mat * ((unitaryPhase4 p s)ᴴ * M * unitaryPhase4 p s)
    have hG : unitaryPhase4 p s * G0_mat = Gs_mat p s * unitaryPhase4 p s := by
      unfold Gs_mat; rw [Matrix.mul_assoc, hU2, Matrix.mul_one]
    have hG' : (unitaryPhase4 p s)ᴴ * Gs_mat p s = G0_mat * (unitaryPhase4 p s)ᴴ := by
      unfold Gs_mat; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    calc (unitaryPhase4 p s)ᴴ * M * unitaryPhase4 p s * G0_mat
        = (unitaryPhase4 p s)ᴴ * M * (unitaryPhase4 p s * G0_mat) := by simp only [Matrix.mul_assoc]
      _ = (unitaryPhase4 p s)ᴴ * (M * Gs_mat p s) * unitaryPhase4 p s := by
            rw [hG]; simp only [Matrix.mul_assoc]
      _ = (unitaryPhase4 p s)ᴴ * (Gs_mat p s * M) * unitaryPhase4 p s := by rw [hc.eq]
      _ = ((unitaryPhase4 p s)ᴴ * Gs_mat p s) * M * unitaryPhase4 p s := by simp only [Matrix.mul_assoc]
      _ = G0_mat * ((unitaryPhase4 p s)ᴴ * M * unitaryPhase4 p s) := by
            rw [hG']; simp only [Matrix.mul_assoc]
  · intro hc
    have hmul_lr := congrArg (fun X => unitaryPhase4 p s * X * (unitaryPhase4 p s)ᴴ) hc.eq
    have hLHS : unitaryPhase4 p s * ((unitaryPhase4 p s)ᴴ * M * unitaryPhase4 p s * G0_mat) *
        (unitaryPhase4 p s)ᴴ = M * Gs_mat p s := by
      unfold Gs_mat
      calc unitaryPhase4 p s * ((unitaryPhase4 p s)ᴴ * M * unitaryPhase4 p s * G0_mat) *
            (unitaryPhase4 p s)ᴴ
          = (unitaryPhase4 p s * (unitaryPhase4 p s)ᴴ) * M *
              (unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = M * (unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ) := by rw [hU1, Matrix.one_mul]
    have hRHS : unitaryPhase4 p s * (G0_mat * ((unitaryPhase4 p s)ᴴ * M * unitaryPhase4 p s)) *
        (unitaryPhase4 p s)ᴴ = Gs_mat p s * M := by
      unfold Gs_mat
      calc unitaryPhase4 p s * (G0_mat * ((unitaryPhase4 p s)ᴴ * M * unitaryPhase4 p s)) *
            (unitaryPhase4 p s)ᴴ
          = unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ * M *
              (unitaryPhase4 p s * (unitaryPhase4 p s)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ * M := by rw [hU1, Matrix.mul_one]
    exact hLHS.symm.trans (hmul_lr.trans hRHS)

/-- **Exact `4 × 4` Model B commutation and finite-time unitary evolution classification (`g^{uu} ≠ 0`,
combined with `H_reph_mat_hermitian` and `exp_unitary_of_hermitian` for unitarity):**
1. Exact equivalence:
   `Commute (H_reph_mat p ω α) (Gs_mat p s) ↔
     (∀ t : ℝ, ∀ ψ, Gs_mat p s *ᵥ ψ = 0 → Gs_mat p s *ᵥ (exp(-i t H_reph_mat) *ᵥ ψ) = 0) ↔
     Real.sin ((α - s) * p.gam / 2) = 0`.
2. When `Real.sin ((α - s) * p.gam / 2) = 0`, `GaussLaw.boundedEvolution (matCLM (H_reph_mat p ω α)) t`
   maps `ker (matCLM (Gs_mat p s))` onto itself for every `t : ℝ`.
3. Explicit finite-time non-preservation witness: with `Ω₊ = √(g^{uu}² + (ω² / 4)²) > 0`, for EVERY
   `t : ℝ`, entry `3` (`|1,-⟩`) of `(U_s)ᴴ * G_s * exp(-i t H_reph_mat) * psi0` has exact norm
   `(|p.guu| / Ω₊) * |sin(Ω₊ t)| * |sin((α - s) γ / 2)|`; thus whenever `sin((α - s) γ / 2) ≠ 0`,
   `G_s (exp(-i t H_reph_mat) psi0) ≠ 0` for every `t ∈ Ioo 0 (π / Ω₊)` (and at `t = π / (2 Ω₊)`). -/
theorem trunc4_rephased_classification (p : PlaneSpec) (hguu : p.guu ≠ 0) (ω α s : ℝ) :
    let Ωp := Real.sqrt (p.guu ^ 2 + (ω ^ 2 / 4) ^ 2)
    0 < Ωp ∧
    (∀ t : ℝ,
      ‖(((unitaryPhase4 p s)ᴴ * Gs_mat p s *
          NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α)) *ᵥ psi0) 3‖ =
        (|p.guu| / Ωp) * |Real.sin (Ωp * t)| * |Real.sin ((α - s) * p.gam / 2)|) ∧
    (Commute (H_reph_mat p ω α) (Gs_mat p s) ↔ Real.sin ((α - s) * p.gam / 2) = 0) ∧
    ((∀ t : ℝ, ∀ ψ : Fin 4 → ℂ, Gs_mat p s *ᵥ ψ = 0 →
        Gs_mat p s *ᵥ (NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α) *ᵥ ψ) = 0) ↔
      Real.sin ((α - s) * p.gam / 2) = 0) ∧
    (Real.sin ((α - s) * p.gam / 2) = 0 → ∀ t : ℝ,
      (jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap)).map
        (boundedEvolution (matCLM (H_reph_mat p ω α)) t).toLinearMap =
        jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap)) ∧
    (Real.sin ((α - s) * p.gam / 2) ≠ 0 → ∀ t ∈ Ioo 0 (π / Ωp),
      Gs_mat p s *ᵥ (NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α) *ᵥ psi0) ≠ 0) := by
  intro Ωp
  have hΩsq : Ωp ^ 2 = p.guu ^ 2 + (ω ^ 2 / 4) ^ 2 := Real.sq_sqrt (by positivity)
  have hΩpos : 0 < Ωp := Real.sqrt_pos.mpr (by positivity)
  have hprop := unitaryPhase4_and_Gs_properties p
  have hexp_reph (t : ℝ) :
      NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α) =
        unitaryPhase4 p α * NormedSpace.exp ((-I * (t : ℂ)) • H0_mat p ω) * (unitaryPhase4 p α)ᴴ := by
    have hsmul : (-I * (t : ℂ)) • H_reph_mat p ω α =
        unitaryPhase4 p α * ((-I * (t : ℂ)) • H0_mat p ω) * (unitaryPhase4 p α)ᴴ := by
      unfold H_reph_mat; simp
    rw [hsmul, exp_unitaryPhase4_conj]
  have hexp_H0_0 (t : ℝ) :
      NormedSpace.exp ((-I * (t : ℂ)) • H0_mat p ω) *ᵥ psi0 =
        ![(NormedSpace.exp ((-I * (t : ℂ)) • herm2x2 (p.guu + ω ^ 2 / 4) (ω ^ 2 / 4) p.guu 0)) 0 0,
          (NormedSpace.exp ((-I * (t : ℂ)) • herm2x2 (p.guu + ω ^ 2 / 4) (ω ^ 2 / 4) p.guu 0)) 1 0,
          0, 0] := by
    unfold H0_mat
    rw [blockDiag2_smul, exp_blockDiag2]
    ext i; fin_cases i <;>
      simp [blockDiag2, psi0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hentry3 (t : ℝ) :
      (((unitaryPhase4 p s)ᴴ * Gs_mat p s *
        NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α)) *ᵥ psi0) 3 =
      Complex.exp (I * (((α - s) * (p.c0 + p.gam / 2) - t * (p.guu + ω ^ 2 / 4) : ℝ) : ℂ)) *
        ((p.guu / Ωp * Real.sin (Ωp * t) * Real.sin ((α - s) * p.gam / 2) : ℝ) : ℂ) := by
    have hUa_psi0 : (unitaryPhase4 p α)ᴴ *ᵥ psi0 = psi0 := by
      ext i; fin_cases i <;>
        simp [unitaryPhase4, psi0, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Matrix.conjTranspose_apply]
    have hsimp : (unitaryPhase4 p s)ᴴ * Gs_mat p s *
        NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α) =
        G0_mat * unitaryPhase4 p (α - s) * NormedSpace.exp ((-I * (t : ℂ)) • H0_mat p ω) *
          (unitaryPhase4 p α)ᴴ := by
      rw [hexp_reph t]
      unfold Gs_mat
      have h1 : (unitaryPhase4 p s)ᴴ * (unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ) =
          G0_mat * (unitaryPhase4 p s)ᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hprop 0 0 s).2.2.2.1, Matrix.one_mul]
      have h2 : (unitaryPhase4 p s)ᴴ * unitaryPhase4 p α = unitaryPhase4 p (α - s) := by
        rw [(hprop 0 0 s).2.1, (hprop (-s) α 0).1, neg_add_eq_sub]
      calc (unitaryPhase4 p s)ᴴ * (unitaryPhase4 p s * G0_mat * (unitaryPhase4 p s)ᴴ) *
            (unitaryPhase4 p α * NormedSpace.exp ((-I * (t : ℂ)) • H0_mat p ω) * (unitaryPhase4 p α)ᴴ)
          = G0_mat * ((unitaryPhase4 p s)ᴴ * unitaryPhase4 p α) *
              NormedSpace.exp ((-I * (t : ℂ)) • H0_mat p ω) * (unitaryPhase4 p α)ᴴ := by
              rw [h1]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2]
    rw [hsimp, ← Matrix.mulVec_mulVec, hUa_psi0, ← Matrix.mulVec_mulVec, hexp_H0_0 t]
    have h2x2 := exp_herm2x2 (p.guu + ω ^ 2 / 4) (ω ^ 2 / 4) p.guu 0 hΩpos hΩsq t
    have h10 : (NormedSpace.exp ((-I * (t : ℂ)) •
        herm2x2 (p.guu + ω ^ 2 / 4) (ω ^ 2 / 4) p.guu 0)) 1 0 =
        Complex.exp (-I * (t : ℂ) * ((p.guu + ω ^ 2 / 4 : ℝ) : ℂ)) *
          (I * ((Real.sin (Ωp * t) / Ωp : ℝ) : ℂ) * (p.guu : ℂ)) := by
      rw [h2x2]; simp [traceless2x2]
    simp only [G0_mat, unitaryPhase4, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq, mul_zero, add_zero,
      zero_add, mul_one, one_mul, ↓reduceIte]
    rw [h10]
    have hexp_comb : Complex.exp (I * (((α - s) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
        Complex.exp (-I * (t : ℂ) * ((p.guu + ω ^ 2 / 4 : ℝ) : ℂ)) =
        Complex.exp (I * (((α - s) * (p.c0 + p.gam / 2) - t * (p.guu + ω ^ 2 / 4) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcast1 : ((p.guu / Ωp * Real.sin (Ωp * t) * Real.sin ((α - s) * p.gam / 2) : ℝ) : ℂ) =
        ((p.guu : ℂ) / (Ωp : ℂ)) * ((Real.sin (Ωp * t) : ℝ) : ℂ) *
          ((Real.sin ((α - s) * p.gam / 2) : ℝ) : ℂ) := by push_cast; rfl
    have hcast2 : ((Real.sin (Ωp * t) / Ωp : ℝ) : ℂ) =
        ((Real.sin (Ωp * t) : ℝ) : ℂ) / (Ωp : ℂ) := by push_cast; rfl
    rw [hcast1, hcast2]
    linear_combination
      (((p.guu : ℂ) / (Ωp : ℂ)) * ((Real.sin (Ωp * t) : ℝ) : ℂ) * ((Real.sin ((α - s) * p.gam / 2) : ℝ) : ℂ)) *
        hexp_comb -
      (Complex.exp (I * (((α - s) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
        Complex.exp (-I * (t : ℂ) * ((p.guu + ω ^ 2 / 4 : ℝ) : ℂ)) *
        ((p.guu : ℂ) / (Ωp : ℂ)) * ((Real.sin (Ωp * t) : ℝ) : ℂ) * ((Real.sin ((α - s) * p.gam / 2) : ℝ) : ℂ)) *
        Complex.I_sq
  have hnorm3 (t : ℝ) :
      ‖(((unitaryPhase4 p s)ᴴ * Gs_mat p s *
        NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α)) *ᵥ psi0) 3‖ =
        (|p.guu| / Ωp) * |Real.sin (Ωp * t)| * |Real.sin ((α - s) * p.gam / 2)| := by
    rw [hentry3 t, norm_mul]
    have h1 : ‖Complex.exp (I * (((α - s) * (p.c0 + p.gam / 2) - t * (p.guu + ω ^ 2 / 4) : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm I]; exact Complex.norm_exp_ofReal_mul_I _
    rw [h1, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
      abs_of_pos hΩpos]
  have hcomm_iff : Commute (H_reph_mat p ω α) (Gs_mat p s) ↔ Real.sin ((α - s) * p.gam / 2) = 0 := by
    have hUs_H : (unitaryPhase4 p s)ᴴ * H_reph_mat p ω α * unitaryPhase4 p s =
        unitaryPhase4 p (α - s) * H0_mat p ω * (unitaryPhase4 p (α - s))ᴴ := by
      unfold H_reph_mat
      have h1 : (unitaryPhase4 p s)ᴴ * unitaryPhase4 p α = unitaryPhase4 p (α - s) := by
        rw [(hprop 0 0 s).2.1, (hprop (-s) α 0).1, neg_add_eq_sub]
      have h2 : (unitaryPhase4 p α)ᴴ * unitaryPhase4 p s = (unitaryPhase4 p (α - s))ᴴ := by
        rw [(hprop 0 0 α).2.1, (hprop (-α) s 0).1, (hprop 0 0 (α - s)).2.1]
        congr 1; ring
      calc (unitaryPhase4 p s)ᴴ * (unitaryPhase4 p α * H0_mat p ω * (unitaryPhase4 p α)ᴴ) *
            unitaryPhase4 p s
          = ((unitaryPhase4 p s)ᴴ * unitaryPhase4 p α) * H0_mat p ω *
              ((unitaryPhase4 p α)ᴴ * unitaryPhase4 p s) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, h2]
    rw [commute_Gs_iff_G0, hUs_H]
    constructor
    · intro hc
      have h30 := congrArg (fun M : Mat4 => M 3 0) hc.eq
      rw [(hprop 0 0 (α - s)).2.1] at h30
      simp [unitaryPhase4, H0_mat, blockDiag2, herm2x2, G0_mat, Matrix.mul_apply,
        Fin.sum_univ_four] at h30
      have hsinC : Complex.sin (((α - s) * p.gam / 2 : ℝ) : ℂ) = 0 := by
        have h := h30.resolve_right hguu
        simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using h
      rw [← Complex.ofReal_sin] at hsinC
      exact Complex.ofReal_eq_zero.mp hsinC
    · intro hsin0
      have hU_diag : unitaryPhase4 p (α - s) =
          Matrix.diagonal ![1, Complex.exp (I * (((α - s) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
            ((Real.cos ((α - s) * p.gam / 2) : ℝ) : ℂ), 1,
            Complex.exp (I * (((α - s) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
            ((Real.cos ((α - s) * p.gam / 2) : ℝ) : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [unitaryPhase4, hsin0]
      have hU_adj : (unitaryPhase4 p (α - s))ᴴ =
          Matrix.diagonal ![1, star (Complex.exp (I * (((α - s) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
            ((Real.cos ((α - s) * p.gam / 2) : ℝ) : ℂ)), 1,
            star (Complex.exp (I * (((α - s) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
            ((Real.cos ((α - s) * p.gam / 2) : ℝ) : ℂ))] := by
        rw [hU_diag, Matrix.diagonal_conjTranspose]
        congr 1; ext k; fin_cases k <;> simp
      change unitaryPhase4 p (α - s) * H0_mat p ω * (unitaryPhase4 p (α - s))ᴴ * G0_mat =
        G0_mat * (unitaryPhase4 p (α - s) * H0_mat p ω * (unitaryPhase4 p (α - s))ᴴ)
      rw [hU_adj, hU_diag]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H0_mat, blockDiag2, G0_mat, Matrix.mul_apply, Matrix.diagonal_apply]
  have hnonpres (hsin : Real.sin ((α - s) * p.gam / 2) ≠ 0) (t : ℝ) (ht : t ∈ Ioo 0 (π / Ωp)) :
      Gs_mat p s *ᵥ (NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α) *ᵥ psi0) ≠ 0 := by
    intro h0
    have hmul0 : (((unitaryPhase4 p s)ᴴ * Gs_mat p s *
        NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α)) *ᵥ psi0) 3 = 0 := by
      have hrew : ((unitaryPhase4 p s)ᴴ * Gs_mat p s *
          NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α)) *ᵥ psi0 =
          (unitaryPhase4 p s)ᴴ *ᵥ (Gs_mat p s *ᵥ
            (NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α) *ᵥ psi0)) := by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hrew, h0, Matrix.mulVec_zero]; rfl
    have hnorm0 := hnorm3 t
    rw [hmul0, norm_zero] at hnorm0
    have hsin_t : 0 < Real.sin (Ωp * t) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hΩpos ht.1)
      (by have := (lt_div_iff₀' hΩpos).mp ht.2; linarith)
    have hpos : 0 < (|p.guu| / Ωp) * |Real.sin (Ωp * t)| * |Real.sin ((α - s) * p.gam / 2)| :=
      mul_pos (mul_pos (div_pos (abs_pos.mpr hguu) hΩpos) (abs_pos.mpr hsin_t.ne')) (abs_pos.mpr hsin)
    linarith
  have hmap_ker (hsin0 : Real.sin ((α - s) * p.gam / 2) = 0) (t : ℝ) :
      (jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap)).map
        (boundedEvolution (matCLM (H_reph_mat p ω α)) t).toLinearMap =
        jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap) := by
    have hc : Commute (matCLM (H_reph_mat p ω α)) (matCLM (Gs_mat p s)) := by
      have hM := hcomm_iff.mpr hsin0
      change matCLM (H_reph_mat p ω α) * matCLM (Gs_mat p s) =
        matCLM (Gs_mat p s) * matCLM (H_reph_mat p ω α)
      rw [← matCLM_mul, ← matCLM_mul, hM.eq]
    exact boundedEvolution_map_jointKernel (matCLM (H_reph_mat p ω α))
      (fun _ : Unit => matCLM (Gs_mat p s)) (fun _ => hc) t
  refine ⟨hΩpos, hnorm3, hcomm_iff, ?_, hmap_ker, hnonpres⟩
  constructor
  · intro hall
    by_contra hsin
    have ht_mem : π / (2 * Ωp) ∈ Ioo 0 (π / Ωp) :=
      ⟨by positivity, by
        have hpi : 0 < π := Real.pi_pos
        rw [div_lt_div_iff₀ (by positivity) hΩpos]; nlinarith⟩
    exact hnonpres hsin (π / (2 * Ωp)) ht_mem (hall (π / (2 * Ωp)) psi0 (psi0_mem_ker_Gs p s))
  · intro hsin0 t ψ hψ
    have hmem : ψ ∈ jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap) := by
      simp only [jointKernel, Submodule.mem_iInf, LinearMap.mem_ker]
      intro _; exact hψ
    have himg : boundedEvolution (matCLM (H_reph_mat p ω α)) t ψ ∈
        jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap) := by
      rw [← hmap_ker hsin0 t]
      exact ⟨ψ, hmem, rfl⟩
    simp only [jointKernel, Submodule.mem_iInf, LinearMap.mem_ker] at himg
    have hres := himg ()
    rw [boundedEvolution_matCLM] at hres
    exact hres

/-- **Exact `4 × 4` Model A commutation and finite-time unitary evolution classification
(`g^{uu} ≠ 0 ∨ g^{uv} ≠ 0`):**
1. Exact equivalence:
   `Commute (H_bulk_mat p ω α) (Gs_mat p s) ↔
     (∀ t : ℝ, ∀ ψ, Gs_mat p s *ᵥ ψ = 0 → Gs_mat p s *ᵥ (exp(-i t H_bulk_mat) *ᵥ ψ) = 0) ↔
     Real.sin (s * p.gam / 2) = 0` (failing in particular at `s = α` whenever `sin(α γ / 2) ≠ 0`).
2. When `Real.sin (s * p.gam / 2) = 0`, `GaussLaw.boundedEvolution (matCLM (H_bulk_mat p ω α)) t`
   maps `ker (matCLM (Gs_mat p s))` onto itself for every `t : ℝ`.
3. Whenever `Real.sin (s * p.gam / 2) ≠ 0`, proves `∃ ψ ∈ ker (Gs_mat p s), ∃ Ω > 0`
   (constructed in the proof as `psi0` when `r_A = g^{uu} - (1/2) g^{uv} α κ ≠ 0` and as
   `psi1 p s` when `r_A = 0 ∧ g^{uv} ≠ 0`) such that `Gs_mat p s *ᵥ (exp(-i t H_bulk_mat) *ᵥ ψ) ≠ 0`
   for every `t ∈ Ioo 0 (π / Ω)`. -/
theorem trunc4_bulk_classification (p : PlaneSpec) (hmetric : p.guu ≠ 0 ∨ p.guv ≠ 0) (ω α s : ℝ) :
    (Commute (H_bulk_mat p ω α) (Gs_mat p s) ↔ Real.sin (s * p.gam / 2) = 0) ∧
    ((∀ t : ℝ, ∀ ψ : Fin 4 → ℂ, Gs_mat p s *ᵥ ψ = 0 →
        Gs_mat p s *ᵥ (NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ ψ) = 0) ↔
      Real.sin (s * p.gam / 2) = 0) ∧
    (Real.sin (s * p.gam / 2) = 0 → ∀ t : ℝ,
      (jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap)).map
        (boundedEvolution (matCLM (H_bulk_mat p ω α)) t).toLinearMap =
        jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap)) ∧
    (Real.sin (s * p.gam / 2) ≠ 0 →
      ∃ ψ : Fin 4 → ℂ, ∃ Ω : ℝ, 0 < Ω ∧ Gs_mat p s *ᵥ ψ = 0 ∧
        ∀ t ∈ Ioo 0 (π / Ω),
          Gs_mat p s *ᵥ (NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ ψ) ≠ 0) := by
  set rA : ℝ := p.guu - (1 / 2) * p.guv * α * p.kap
  set dAp : ℝ := ω ^ 2 / 4 - (1 / 2) * p.guv * α * p.kap + (1 / 4) * p.gvv * α ^ 2 * p.kap ^ 2
  set dAm : ℝ := ω ^ 2 / 4 - (1 / 2) * (p.guv + 2 * p.gvv) * α * p.kap + (1 / 4) * p.gvv * α ^ 2 * p.kap ^ 2
  have hr_or : rA ≠ 0 ∨ rA + 2 * p.guv ≠ 0 := by
    by_cases hr : rA = 0
    · right; rw [hr, zero_add]
      rcases hmetric with hguu | hguv
      · have hguv : p.guv ≠ 0 := by
          intro h0; simp only [rA, h0, mul_zero, zero_mul, sub_zero] at hr; exact hguu hr
        exact mul_ne_zero two_ne_zero hguv
      · exact mul_ne_zero two_ne_zero hguv
    · exact Or.inl hr
  have hprop := unitaryPhase4_and_Gs_properties p
  have hcomm_iff : Commute (H_bulk_mat p ω α) (Gs_mat p s) ↔ Real.sin (s * p.gam / 2) = 0 := by
    rw [commute_Gs_iff_G0]
    constructor
    · intro hc
      rcases hr_or with hrA | hrAm
      · have h30 := congrArg (fun M : Mat4 => M 3 0) hc.eq
        rw [(hprop 0 0 s).2.1] at h30
        simp [unitaryPhase4, H_bulk_mat, blockDiag2, herm2x2, G0_mat, Matrix.mul_apply,
          Fin.sum_univ_four] at h30
        have hrA_ne : (2 : ℂ)⁻¹ * (p.guv : ℂ) * (α : ℂ) * (p.kap : ℂ) - (p.guu : ℂ) ≠ 0 := by
          intro h0
          have hR : (2 : ℝ)⁻¹ * p.guv * α * p.kap - p.guu = 0 := by
            have hC : (((2 : ℝ)⁻¹ * p.guv * α * p.kap - p.guu : ℝ) : ℂ) = 0 := by
              simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_ofNat] using h0
            exact Complex.ofReal_eq_zero.mp hC
          exact hrA (by simp only [rA]; linarith)
        have hsin_neg : Complex.sin (-((s : ℂ) * (p.gam : ℂ)) / 2) = 0 := h30.resolve_right hrA_ne
        have hsinC : Complex.sin ((s * p.gam / 2 : ℝ) : ℂ) = 0 := by
          rw [show -((s : ℂ) * (p.gam : ℂ)) / 2 = -((s : ℂ) * (p.gam : ℂ) / 2) by ring,
            Complex.sin_neg, neg_eq_zero] at hsin_neg
          simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using hsin_neg
        rw [← Complex.ofReal_sin] at hsinC
        exact Complex.ofReal_eq_zero.mp hsinC
      · have h21 := congrArg (fun M : Mat4 => M 2 1) hc.eq
        rw [(hprop 0 0 s).2.1] at h21
        simp [unitaryPhase4, H_bulk_mat, blockDiag2, herm2x2, G0_mat, Matrix.mul_apply,
          Fin.sum_univ_four] at h21
        have hrAm_ne : -(2 * (p.guv : ℂ)) + ((2 : ℂ)⁻¹ * (p.guv : ℂ) * (α : ℂ) * (p.kap : ℂ) - (p.guu : ℂ)) ≠ 0 := by
          intro h0
          have hR : -(2 * p.guv) + ((2 : ℝ)⁻¹ * p.guv * α * p.kap - p.guu) = 0 := by
            have hC : ((-(2 * p.guv) + ((2 : ℝ)⁻¹ * p.guv * α * p.kap - p.guu) : ℝ) : ℂ) = 0 := by
              simpa [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul,
                Complex.ofReal_inv, Complex.ofReal_ofNat] using h0
            exact Complex.ofReal_eq_zero.mp hC
          exact hrAm (by simp only [rA]; linarith)
        have hsinC : Complex.sin ((s * p.gam / 2 : ℝ) : ℂ) = 0 := by
          have h := h21.resolve_left hrAm_ne
          simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using h
        rw [← Complex.ofReal_sin] at hsinC
        exact Complex.ofReal_eq_zero.mp hsinC
    · intro hsin0
      have hU_diag : unitaryPhase4 p s =
          Matrix.diagonal ![1, Complex.exp (I * ((s * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
            ((Real.cos (s * p.gam / 2) : ℝ) : ℂ), 1,
            Complex.exp (I * ((s * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
            ((Real.cos (s * p.gam / 2) : ℝ) : ℂ)] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [unitaryPhase4, hsin0]
      have hU_adj : (unitaryPhase4 p s)ᴴ =
          Matrix.diagonal ![1, star (Complex.exp (I * ((s * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
            ((Real.cos (s * p.gam / 2) : ℝ) : ℂ)), 1,
            star (Complex.exp (I * ((s * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
            ((Real.cos (s * p.gam / 2) : ℝ) : ℂ))] := by
        rw [hU_diag, Matrix.diagonal_conjTranspose]
        congr 1; ext k; fin_cases k <;> simp
      change (unitaryPhase4 p s)ᴴ * H_bulk_mat p ω α * unitaryPhase4 p s * G0_mat =
        G0_mat * ((unitaryPhase4 p s)ᴴ * H_bulk_mat p ω α * unitaryPhase4 p s)
      rw [hU_adj, hU_diag]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H_bulk_mat, blockDiag2, G0_mat, Matrix.mul_apply, Matrix.diagonal_apply]
  have hwitness (hsin : Real.sin (s * p.gam / 2) ≠ 0) :
      ∃ ψ : Fin 4 → ℂ, ∃ Ω : ℝ, 0 < Ω ∧ Gs_mat p s *ᵥ ψ = 0 ∧
        ∀ t ∈ Ioo 0 (π / Ω),
          Gs_mat p s *ᵥ (NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ ψ) ≠ 0 := by
    have hU2 := (hprop 0 0 s).2.2.2.1
    have hUsG : (unitaryPhase4 p s)ᴴ * Gs_mat p s = G0_mat * (unitaryPhase4 p s)ᴴ := by
      unfold Gs_mat; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rcases hr_or with hrA | hrAm
    · set ΩA : ℝ := Real.sqrt (rA ^ 2 + dAp ^ 2)
      have hΩAsq : ΩA ^ 2 = rA ^ 2 + dAp ^ 2 := Real.sq_sqrt (by positivity)
      have hΩApos : 0 < ΩA := Real.sqrt_pos.mpr (by positivity)
      refine ⟨psi0, ΩA, hΩApos, psi0_mem_ker_Gs p s, fun t ht h0 => ?_⟩
      have hmul0 : ((G0_mat * (unitaryPhase4 p s)ᴴ *
          NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α)) *ᵥ psi0) 3 = 0 := by
        have hrew : (G0_mat * (unitaryPhase4 p s)ᴴ *
            NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α)) *ᵥ psi0 =
            (unitaryPhase4 p s)ᴴ *ᵥ (Gs_mat p s *ᵥ
              (NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ psi0)) := by
          rw [← hUsG]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hrew, h0, Matrix.mulVec_zero]; rfl
      have h2x2 := exp_herm2x2 (p.guu + dAp) dAp rA (α * p.c0) hΩApos hΩAsq t
      have h10 : (NormedSpace.exp ((-I * (t : ℂ)) • herm2x2 (p.guu + dAp) dAp rA (α * p.c0))) 1 0 =
          Complex.exp (-I * (t : ℂ) * ((p.guu + dAp : ℝ) : ℂ)) *
            (I * ((Real.sin (ΩA * t) / ΩA : ℝ) : ℂ) * ((rA : ℂ) * Complex.exp (I * ((α * p.c0 : ℝ) : ℂ)))) := by
        rw [h2x2]; simp [traceless2x2]
      have hvec : NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ psi0 =
          ![(NormedSpace.exp ((-I * (t : ℂ)) • herm2x2 (p.guu + dAp) dAp rA (α * p.c0))) 0 0,
            (NormedSpace.exp ((-I * (t : ℂ)) • herm2x2 (p.guu + dAp) dAp rA (α * p.c0))) 1 0, 0, 0] := by
        unfold H_bulk_mat
        rw [blockDiag2_smul, exp_blockDiag2]
        ext i; fin_cases i <;>
          simp [blockDiag2, psi0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, rA, dAp]
      rw [← Matrix.mulVec_mulVec, hvec, (hprop 0 0 s).2.1] at hmul0
      have hrow3 : ((G0_mat * unitaryPhase4 p (-s)) *ᵥ
          ![(NormedSpace.exp ((-I * (t : ℂ)) • herm2x2 (p.guu + dAp) dAp rA (α * p.c0))) 0 0,
            (NormedSpace.exp ((-I * (t : ℂ)) • herm2x2 (p.guu + dAp) dAp rA (α * p.c0))) 1 0, 0, 0]) 3 =
          (-I * Complex.exp (I * (((-s) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
            ((Real.sin ((-s) * p.gam / 2) : ℝ) : ℂ)) *
          (NormedSpace.exp ((-I * (t : ℂ)) • herm2x2 (p.guu + dAp) dAp rA (α * p.c0))) 1 0 := by
        simp [G0_mat, unitaryPhase4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply]
      rw [hrow3, h10] at hmul0
      have hsin_neg : Real.sin ((-s) * p.gam / 2) = -Real.sin (s * p.gam / 2) := by
        rw [show (-s) * p.gam / 2 = -(s * p.gam / 2) by ring, Real.sin_neg]
      rw [hsin_neg] at hmul0
      have hsin_t : Real.sin (ΩA * t) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos hΩApos ht.1)
          (by have := (lt_div_iff₀' hΩApos).mp ht.2; linarith)).ne'
      have hne : (-I * Complex.exp (I * (((-s) * (p.c0 + p.gam / 2) : ℝ) : ℂ)) *
          ((-Real.sin (s * p.gam / 2) : ℝ) : ℂ)) *
          (Complex.exp (-I * (t : ℂ) * ((p.guu + dAp : ℝ) : ℂ)) *
            (I * ((Real.sin (ΩA * t) / ΩA : ℝ) : ℂ) * ((rA : ℂ) * Complex.exp (I * ((α * p.c0 : ℝ) : ℂ))))) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _))
            (by exact_mod_cast neg_ne_zero.mpr hsin))
          (mul_ne_zero (Complex.exp_ne_zero _)
            (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast div_ne_zero hsin_t hΩApos.ne'))
              (mul_ne_zero (by exact_mod_cast hrA) (Complex.exp_ne_zero _))))
      exact hne hmul0
    · set Ωm : ℝ := Real.sqrt ((rA + 2 * p.guv) ^ 2 + dAm ^ 2)
      have hΩmsq : Ωm ^ 2 = (rA + 2 * p.guv) ^ 2 + dAm ^ 2 := Real.sq_sqrt (by positivity)
      have hΩmpos : 0 < Ωm := Real.sqrt_pos.mpr (by positivity)
      refine ⟨psi1 p s, Ωm, hΩmpos, psi1_mem_ker_Gs p s, fun t ht h0 => ?_⟩
      have hmul0 : ((G0_mat * (unitaryPhase4 p s)ᴴ *
          NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α)) *ᵥ psi1 p s) 2 = 0 := by
        have hrew : (G0_mat * (unitaryPhase4 p s)ᴴ *
            NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α)) *ᵥ psi1 p s =
            (unitaryPhase4 p s)ᴴ *ᵥ (Gs_mat p s *ᵥ
              (NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ psi1 p s)) := by
          rw [← hUsG]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hrew, h0, Matrix.mulVec_zero]; rfl
      have h2x2 := exp_herm2x2 (p.guu + 2 * p.guv + 2 * p.gvv + dAm) dAm (rA + 2 * p.guv) (α * p.c0)
        hΩmpos hΩmsq t
      have h01 : (NormedSpace.exp ((-I * (t : ℂ)) •
          herm2x2 (p.guu + 2 * p.guv + 2 * p.gvv + dAm) dAm (rA + 2 * p.guv) (α * p.c0))) 0 1 =
          Complex.exp (-I * (t : ℂ) * ((p.guu + 2 * p.guv + 2 * p.gvv + dAm : ℝ) : ℂ)) *
            (I * ((Real.sin (Ωm * t) / Ωm : ℝ) : ℂ) *
              (((rA + 2 * p.guv : ℝ) : ℂ) * Complex.exp (-I * ((α * p.c0 : ℝ) : ℂ)))) := by
        rw [h2x2]; simp [traceless2x2]
      have hpsi1_vec : psi1 p s =
          ![0, Complex.exp (I * ((s * (p.c0 + p.gam / 2) : ℝ) : ℂ)) * ((Real.cos (s * p.gam / 2) : ℝ) : ℂ),
            0, -I * Complex.exp (I * ((s * (p.c0 + p.gam / 2) : ℝ) : ℂ)) * ((Real.sin (s * p.gam / 2) : ℝ) : ℂ)] := by
        ext i; fin_cases i <;>
          simp [psi1, unitaryPhase4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      have hstep : (NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ psi1 p s) 2 =
          (NormedSpace.exp ((-I * (t : ℂ)) •
            herm2x2 (p.guu + 2 * p.guv + 2 * p.gvv + dAm) dAm (rA + 2 * p.guv) (α * p.c0))) 0 1 *
          (-I * Complex.exp (I * ((s * (p.c0 + p.gam / 2) : ℝ) : ℂ)) * ((Real.sin (s * p.gam / 2) : ℝ) : ℂ)) := by
        rw [hpsi1_vec]; unfold H_bulk_mat; rw [blockDiag2_smul, exp_blockDiag2]
        simp [blockDiag2, Matrix.mulVec, dotProduct, Fin.sum_univ_four, rA, dAm]
      have hrow2 : ((G0_mat * (unitaryPhase4 p s)ᴴ) *ᵥ
          (NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ psi1 p s)) 2 =
          (NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ psi1 p s) 2 := by
        rw [(hprop 0 0 s).2.1]
        simp [G0_mat, unitaryPhase4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.mul_apply]
      rw [← Matrix.mulVec_mulVec, hrow2, hstep, h01] at hmul0
      have hsin_t : Real.sin (Ωm * t) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos hΩmpos ht.1)
          (by have := (lt_div_iff₀' hΩmpos).mp ht.2; linarith)).ne'
      have hne : Complex.exp (-I * (t : ℂ) * ((p.guu + 2 * p.guv + 2 * p.gvv + dAm : ℝ) : ℂ)) *
          (I * ((Real.sin (Ωm * t) / Ωm : ℝ) : ℂ) *
            (((rA + 2 * p.guv : ℝ) : ℂ) * Complex.exp (-I * ((α * p.c0 : ℝ) : ℂ)))) *
          (-I * Complex.exp (I * ((s * (p.c0 + p.gam / 2) : ℝ) : ℂ)) * ((Real.sin (s * p.gam / 2) : ℝ) : ℂ)) ≠ 0 := by
        refine mul_ne_zero
          (mul_ne_zero (Complex.exp_ne_zero _)
            (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast div_ne_zero hsin_t hΩmpos.ne'))
              (mul_ne_zero (by exact_mod_cast hrAm) (Complex.exp_ne_zero _))))
          (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _))
            (by exact_mod_cast hsin))
      exact hne hmul0
  have hmap_ker (hsin0 : Real.sin (s * p.gam / 2) = 0) (t : ℝ) :
      (jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap)).map
        (boundedEvolution (matCLM (H_bulk_mat p ω α)) t).toLinearMap =
        jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap) := by
    have hc : Commute (matCLM (H_bulk_mat p ω α)) (matCLM (Gs_mat p s)) := by
      have hM := hcomm_iff.mpr hsin0
      change matCLM (H_bulk_mat p ω α) * matCLM (Gs_mat p s) =
        matCLM (Gs_mat p s) * matCLM (H_bulk_mat p ω α)
      rw [← matCLM_mul, ← matCLM_mul, hM.eq]
    exact boundedEvolution_map_jointKernel (matCLM (H_bulk_mat p ω α))
      (fun _ : Unit => matCLM (Gs_mat p s)) (fun _ => hc) t
  refine ⟨hcomm_iff, ?_, hmap_ker, hwitness⟩
  constructor
  · intro hall
    by_contra hsin
    obtain ⟨ψ, Ω, hΩ, hker, hne⟩ := hwitness hsin
    have ht_mem : π / (2 * Ω) ∈ Ioo 0 (π / Ω) :=
      ⟨by positivity, by
        have hpi : 0 < π := Real.pi_pos
        rw [div_lt_div_iff₀ (by positivity) hΩ]; nlinarith⟩
    exact hne (π / (2 * Ω)) ht_mem (hall (π / (2 * Ω)) ψ hker)
  · intro hsin0 t ψ hψ
    have hmem : ψ ∈ jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap) := by
      simp only [jointKernel, Submodule.mem_iInf, LinearMap.mem_ker]
      intro _; exact hψ
    have himg : boundedEvolution (matCLM (H_bulk_mat p ω α)) t ψ ∈
        jointKernel (fun _ : Unit => (matCLM (Gs_mat p s)).toLinearMap) := by
      rw [← hmap_ker hsin0 t]
      exact ⟨ψ, hmem, rfl⟩
    simp only [jointKernel, Submodule.mem_iInf, LinearMap.mem_ker] at himg
    have hres := himg ()
    rw [boundedEvolution_matCLM] at hres
    exact hres

/-- **Aliasing-free fundamental-window corollary on the `4 × 4` truncation (`g^{uu} ≠ 0, γ ≠ 0`):**
Inside the fundamental lattice window `|(α - s) * γ| < 2 π` (resp. `|s * γ| < 2 π`),
finite-time unitary evolution under `H_reph_mat` preserves `ker Gs_mat` for all `t : ℝ`
**iff `s = α`**, while finite-time unitary evolution under `H_bulk_mat` preserves `ker Gs_mat`
for all `t : ℝ` **iff `s = 0`** (failing in particular at `s = α ≠ 0` whenever `|α * γ| < 2 π`). -/
theorem trunc4_aliasing_free_iff (p : PlaneSpec) (hguu : p.guu ≠ 0) (hgam : p.gam ≠ 0)
    (ω α s : ℝ) :
    (|(α - s) * p.gam| < 2 * π →
      ((∀ t : ℝ, ∀ ψ : Fin 4 → ℂ, Gs_mat p s *ᵥ ψ = 0 →
          Gs_mat p s *ᵥ (NormedSpace.exp ((-I * (t : ℂ)) • H_reph_mat p ω α) *ᵥ ψ) = 0) ↔
        s = α)) ∧
    (|s * p.gam| < 2 * π →
      ((∀ t : ℝ, ∀ ψ : Fin 4 → ℂ, Gs_mat p s *ᵥ ψ = 0 →
          Gs_mat p s *ᵥ (NormedSpace.exp ((-I * (t : ℂ)) • H_bulk_mat p ω α) *ᵥ ψ) = 0) ↔
        s = 0)) := by
  have hsin_eq_zero_iff {x : ℝ} (hx : |x| < π) : Real.sin x = 0 ↔ x = 0 := by
    constructor
    · intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have habs : |(k : ℝ)| * π < π := by
        simpa [← hk, abs_mul, abs_of_pos Real.pi_pos] using hx
      have hk_lt : |(k : ℝ)| < 1 := by
        have hpi := Real.pi_pos; nlinarith
      have hk_int : k = 0 := by
        have h1 : -(1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp hk_lt
        have h2 : (-1 : ℤ) < k := by exact_mod_cast h1.1
        have h3 : k < (1 : ℤ) := by exact_mod_cast h1.2
        omega
      rw [hk_int] at hk; simpa using hk.symm
    · rintro rfl; exact Real.sin_zero
  constructor
  · intro hwin
    rw [(trunc4_rephased_classification p hguu ω α s).2.2.2.1]
    have hlt : |(α - s) * p.gam / 2| < π := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [hsin_eq_zero_iff hlt]
    constructor
    · intro h0
      have h1 : (α - s) * p.gam = 0 := by linarith
      have h2 : α - s = 0 := (mul_eq_zero.mp h1).resolve_right hgam
      linarith
    · rintro rfl; simp
  · intro hwin
    rw [(trunc4_bulk_classification p (Or.inl hguu) ω α s).2.1]
    have hlt : |s * p.gam / 2| < π := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [hsin_eq_zero_iff hlt]
    constructor
    · intro h0
      have h1 : s * p.gam = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_right hgam
    · rintro rfl; simp

/-! ============================================================================
## Section 5: Literature Provenance Records (`Ai:2024vfa`)
============================================================================ -/

def claim03_full_hamiltonian_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_202.gaugeInvariant_hamiltonian_classification"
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

def claim03_trunc4_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_202.trunc4_aliasing_free_iff"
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

def eq12_magnetic_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_202.magneticEnergy_exB"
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

end

end LeanHEP.Topics.StrongCP.Extensions.T001_202

