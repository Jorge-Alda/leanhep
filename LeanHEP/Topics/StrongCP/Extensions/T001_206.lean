/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_203
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Coupled N-Site Pseudoscalar and Zero-Flux Three-Form Lattice Model (`T001-206`)

Extends `T001-203`'s `N`-site zero-flux Gaussian three-form model (`Ai:2024cnp`,
`arXiv:2404.16026v2`, `cpconservation.tex` L1027–1080 and L1104, `#EQ-88`..`#EQ-94`,
`#CLAIM-119`, `#CLAIM-120`, `#CLAIM-131`) by coupling a real scalar field `η : Fin N → ℝ`
(bare mass-squared `m0sq > 0`) to the zero-flux divergence `q = D *ᵥ L` (`im D = 1^⊥`, realized
concretely by `chainDiv N` and `cycleDiv N` for `N ≥ 2`) via both:

- the **real-coupled quadratic Euclidean action**
  `coupledActionReal m0sq g eps D η L = (1/2) m0sq ‖η‖² + (1/2) ‖D L‖² + g ⟨η, D L⟩ + (1/2) eps ‖L‖²`; and
- the **imaginary-coupled Euclidean variant** (CP-odd `i g η q` coupling)
  `coupledActionImag m0sq g eps D η L = (1/2) m0sq ‖η‖² + (1/2) ‖D L‖² + (1/2) eps ‖L‖² + i g ⟨η, D L⟩`.

Continuum 4D three-form path integrals remain separate.

## Summary of Formalized Results

1. **Exact Schur complement, `L`-marginal integration, mode shifts (`span{1}` vs. `1^⊥`), and
   positive-definiteness classification:**
   - Proves the exact Schur-complement identities `effMat_eq_schur`, completing-the-square in `L`
     (`coupledActionReal_complete_square_L`), and exact Lebesgue `L`-marginal integrals
     (`integrateOutL_real_and_imag`), showing that `coupledActionImag` yields a strictly positive
     real Gaussian `η`-marginal for **all** `g : ℝ` and `eps > 0`.
   - Proves (`effMat_mode_shifts_and_tendsto`) that for `N ≥ 1`, `im D = 1^⊥`, `eps > 0`, the
     spatially uniform zero mode `span{1}` remains **unshifted** at eigenvalue `m0sq` under both
     `effMatReal` and `effMatImag`, whereas each `1^⊥` eigenmode of `B = D Dᵀ = cellOp 1 D` with
     eigenvalue `λ_k > 0` shifts to `m0sq - g² λ_k / (λ_k + eps)` (real, strictly lowered for
     `g ≠ 0`) or `m0sq + g² λ_k / (λ_k + eps)` (imaginary, strictly raised for `g ≠ 0`),
     converging as `eps → 0⁺` to `m0sq • P₀ + (m0sq - g²) • P` (real) and
     `m0sq • P₀ + (m0sq + g²) • P` (imaginary).
   - Completely classifies strict positive definiteness of `coupledActionReal` for `N ≥ 2`,
     `im D = 1^⊥`, `m0sq > 0`, `eps > 0` (`coupledActionReal_posDef_iff`):
     `(∀ η L, (η ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D η L) ↔ g² < m0sq * (1 + eps / λ_max)`,
     covering subcritical stability (`g² < m0sq`), critical `eps = 0` singularity (`g² = m0sq`),
     supercritical threshold `eps_c = λ_max (g² - m0sq) / m0sq > 0` with null vector at `eps = eps_c`
     and negative-action direction for `0 ≤ eps < eps_c`, plus the degenerate `N = 1` case where
     `D = 0` and strict positive definiteness holds for all `g : ℝ` (`coupledActionReal_posDef_one`).

2. **Exact coupled `(η, q)` correlators via genuine product-measure Gaussian integrals:**
   - Proves exact finite-`ε` spectral correlators for `m0sq > 0`, `eps > 0`
     (`coupledReal_correlators_eps` in every strictly positive-definite real regime;
     `coupledImag_correlators_eps` for all `g : ℝ`), conditional identities
     `⟨η_x q_y⟩ = -(γ / m0sq) ⟨q_x q_y⟩` and
     `⟨η_x η_y⟩ = (1 / m0sq) δ_{xy} + (γ / m0sq)² ⟨q_x q_y⟩` (with `γ = g` real, giving
     `+(g² / m0sq²)`, and `γ = i g` imaginary, giving `-(g² / m0sq²)`), exact `ε → 0⁺` limits
     for `N ≥ 1`, `im D = 1^⊥`, `m0sq > 0` (`coupledReal_correlators_tendsto` for subcritical
     `g² < m0sq`; `coupledImag_correlators_tendsto` for all `g : ℝ`), the critical formula
     `⟨q_x q_y⟩_ε = (1 / eps) (D Dᵀ)_{xy}` at `g² = m0sq` for `N ≥ 2`, `im D = 1^⊥`,
     `eps > 0` (entries with zero coefficient stay zero in
     `coupledReal_critical_correlators_eps`), and direct unregularized `eps = 0`
     real-coupled convergence on `chainDiv N` (`N ≥ 2`, `m0sq > 0`, `g² < m0sq`) contrasted with
     the `(η = 0, L = 1)` `eps = 0` zero mode of `cycleDiv N`
     (`chainDiv_eps_zero_and_cycleDiv_comparison`).

3. **Subvolume vs. full-volume susceptibility, chiral screening, boundary-cut bound, and
   non-commuting limits:**
   - Proves exact full-volume vanishing whenever `im D ⊆ 1^⊥` (`coupled_fullVolume_susc_eq_zero`;
     a genuine normalized Gaussian expectation value in every convergent regime with `Z > 0` and
     `N ≥ 1`, and holding formally via Lean's `0 / 0 = 0` if `Z = 0` or `N = 0`), exact finite-`ε`
     spectral formulas for `m0sq > 0`, `eps > 0` (`coupled_susc_eq_spectral`: real under strict
     positive definiteness, imaginary for all `g : ℝ`), the boundary-cut upper bound
     `0 ≤ χ_W(eps) ≤ ‖Dᵀ 1_W‖² / (eps * |W|)` for `m0sq > 0`, `eps > 0`, `W.Nonempty`
     (`coupled_susc_boundary_bound`: real-coupled for `g² ≤ m0sq` with exact equality at
     `g² = m0sq`; imaginary-coupled `(χ^I_W).re` with `(χ^I_W).im = 0` for all `g : ℝ`), exact
     `ε → 0⁺` limits for `N ≥ 1`, `im D = 1^⊥`, `m0sq > 0`, `W.Nonempty` —
     `(m0sq / (m0sq - g²)) (1 - |W|/N)` for subcritical real `g² < m0sq` (and real critical
     `g² = m0sq` divergence to `+∞` for `W.card < N`), and `(m0sq / (m0sq + g²)) (1 - |W|/N)` for
     imaginary (all `g : ℝ`) with the limiting value tending to `0` as `m0sq → 0⁺` for `g ≠ 0`
     (`coupled_susc_tendsto_and_screening`).
   - For `κ ≠ 0`, a fixed nonempty window gives limit `κ` while the full window gives zero at every
     positive size. These are different window scalings. On the chain with `N = (k + 1)² + 1`
     and prefix size `k + 1`, the two orders of `k → ∞` and `eps → 0⁺` give zero and `κ`,
     respectively, for the subcritical real case and for every imaginary coupling (`coupled_largeN_and_limits_do_not_commute`).

4. **Free-flux vs. zero-flux (`q = θ 1 + D L`) comparison:**
   - For `N ≥ 1`, `m0sq > 0` and `im D ⊆ 1^⊥`, `coupled_freeFlux_vs_zeroFlux` separates
     the uniform flux from `D L` in the real action. The scalar integrals at fixed `η` add
     `∓ g² P₀` to the Hessian (real sign first). If `im D = 1^⊥`, combining this shift with
     the `eps → 0⁺` limit in `effMat_mode_shifts_and_tendsto` gives `(m0sq ∓ g²) I_N`.
     For each sign, `coupled_freeFlux_limits_iff` proves that this image condition is also
     necessary when `g ≠ 0`. At `g = 0` both Hessians tend to `m0sq I_N` for any such `D`.
   - Set `κ = m0sq / (m0sq ∓ g²)`, with `g² < m0sq` for the real weight. The stated scalar
     Gaussian has variance `κ/N`. Adding `M_W` times that variance to `coupledSuscLim κ N M_W`
     gives `κ` algebraically. Identifying that function with the limiting zero-flux
     susceptibility for every nonempty window uses the full image hypothesis.

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L1027-L1080,L1104`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_206

noncomputable section

open Real Filter Topology Set Finset Matrix MeasureTheory
open Complex (I)
open LeanHEP.Topics.StrongCP.Extensions.T001_198
open LeanHEP.Topics.StrongCP.Extensions.T001_203
open scoped Real BigOperators Matrix

/-! ============================================================================
## Section 0: Matrix, Product-Measure, Limit & Complex-Gaussian Helpers
============================================================================ -/

lemma dotProduct_mulVec_transpose {N M : ℕ} (A : Matrix (Fin N) (Fin M) ℝ)
    (u : Fin N → ℝ) (v : Fin M → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct (Aᵀ *ᵥ u) v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

lemma integral_prod_symm_vol {N M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin N → ℝ) × (Fin M → ℝ) → E} (hf : Integrable f) :
    ∫ p, f p = ∫ L, ∫ eta, f (eta, L) :=
  MeasureTheory.integral_prod_symm f hf

lemma integral_ofReal_complex {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ a : α, (f a : ℂ) ∂μ = ((∫ a : α, f a ∂μ : ℝ) : ℂ) :=
  integral_ofReal

lemma integrable_sum_fin_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [DecidableEq ι] (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma integral_sum_fin_complex {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [DecidableEq ι] (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hrew, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fin_complex s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma continuous_mulVec_apply {N M : ℕ} (D : Matrix (Fin N) (Fin M) ℝ) (z : Fin N) :
    Continuous (fun L : Fin M → ℝ => (D *ᵥ L) z) := by
  unfold Matrix.mulVec dotProduct; fun_prop

lemma continuous_quad_form {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    Continuous (fun L : Fin M → ℝ => dotProduct L (A *ᵥ L)) := by
  unfold dotProduct Matrix.mulVec; fun_prop

lemma tendsto_sum_finset {ι α : Type*} [DecidableEq ι] {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (c : ι → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma smul_conj_diag {N : ℕ} (a : ℝ) (U : Matrix (Fin N) (Fin N) ℝ) (d : Fin N → ℝ) :
    a • (U * Matrix.diagonal d * Uᵀ) = U * Matrix.diagonal (fun k => a * d k) * Uᵀ := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

lemma sub_conj_diag {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (d₁ d₂ : Fin N → ℝ) :
    U * Matrix.diagonal d₁ * Uᵀ - U * Matrix.diagonal d₂ * Uᵀ =
      U * Matrix.diagonal (fun k => d₁ k - d₂ k) * Uᵀ := by
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij]

lemma add_conj_diag {N : ℕ} (U : Matrix (Fin N) (Fin N) ℝ) (d₁ d₂ : Fin N → ℝ) :
    U * Matrix.diagonal d₁ * Uᵀ + U * Matrix.diagonal d₂ * Uᵀ =
      U * Matrix.diagonal (fun k => d₁ k + d₂ k) * Uᵀ := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]

lemma diag_conj_mulVec_basis {N : ℕ} {U : Matrix (Fin N) (Fin N) ℝ} (hUtU : Uᵀ * U = 1)
    (d : Fin N → ℝ) (k : Fin N) :
    (U * Matrix.diagonal d * Uᵀ) *ᵥ (U *ᵥ Pi.single k 1) = d k • (U *ᵥ Pi.single k 1) := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal d) Uᵀ U, hUtU,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1; funext j
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [Pi.single_eq_of_ne hjk]

lemma integrable_exp_neg_quad_posDef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ}
    (hA : A.IsHermitian) (hpos : ∀ j : Fin M, 0 < hA.eigenvalues j) :
    Integrable (fun L : Fin M → ℝ => Real.exp (-dotProduct L (A *ᵥ L))) := by
  set Q : Matrix (Fin M) (Fin M) ℝ := ↑hA.eigenvectorUnitary
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [← (measurePreserving_mulVec_orthogonal hQtQ).integrable_comp_emb
    (orthogonalMeasurableEquiv hQtQ hQQt).measurableEmbedding]
  have hcomp : ((fun L : Fin M → ℝ => Real.exp (-dotProduct L (A *ᵥ L))) ∘ fun w => Q *ᵥ w) =
      fun w => Real.exp (-∑ j : Fin M, hA.eigenvalues j * w j ^ 2) := by
    funext w; dsimp only [Function.comp_apply]; rw [quad_form_eigenbasis hA w]
  rw [hcomp]; exact integrable_diag_gaussian_zero hpos

/-- Exact 1D complex-shifted Gaussian integral with real positive quadratic coefficient `b > 0`:
`∫ t : ℝ, cexp (-b t² + c t) = √(π / b) * cexp (c² / (4 b))`. -/
lemma integral_cexp_neg_real_mul_sq_add {b : ℝ} (hb : 0 < b) (c : ℂ) :
    ∫ t : ℝ, Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) =
      ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) * Complex.exp (c ^ 2 / (4 * (b : ℂ))) := by
  have hb' : (-(b : ℂ)).re < 0 := by simpa using hb
  have hq := integral_cexp_quadratic hb' c 0
  simp only [add_zero, neg_neg, zero_sub, mul_neg, div_neg, neg_neg] at hq
  rw [hq]
  congr 1
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le)]
  push_cast
  rfl

/-- Integrability of `t ↦ (t : ℂ)^k * cexp (-b t² + c t)` for `b > 0`, `c : ℂ`, `k ≤ 2`. -/
lemma integrable_pow_mul_cexp_neg_real_mul_sq_add {b : ℝ} (hb : 0 < b) (c : ℂ) (k : ℕ)
    (hk : k ≤ 2) :
    Integrable (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ))) := by
  have hre : ∀ t : ℝ, (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)).re = -b * t ^ 2 + c.re * t := by
    intro t
    have h1 : (-(b : ℂ) * (t : ℂ) ^ 2) = (((-b * t ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [Complex.add_re, h1, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have hbound : ∀ t : ℝ,
      ‖(t : ℂ) ^ k * Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ))‖ ≤
        Real.exp (c.re ^ 2 / (2 * b)) * (|t| ^ k * Real.exp (-(b / 2) * t ^ 2)) := by
    intro t
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre t]
    have hsq : -b * t ^ 2 + c.re * t ≤ -(b / 2) * t ^ 2 + c.re ^ 2 / (2 * b) := by
      have h0 : 0 ≤ (b / 2) * (t - c.re / b) ^ 2 := by positivity
      have hexp : -(b / 2) * t ^ 2 + c.re ^ 2 / (2 * b) - (-b * t ^ 2 + c.re * t) =
          (b / 2) * (t - c.re / b) ^ 2 := by
        field_simp [hb.ne']; ring
      linarith
    calc |t| ^ k * Real.exp (-b * t ^ 2 + c.re * t)
        ≤ |t| ^ k * Real.exp (-(b / 2) * t ^ 2 + c.re ^ 2 / (2 * b)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsq) (by positivity)
      _ = Real.exp (c.re ^ 2 / (2 * b)) * (|t| ^ k * Real.exp (-(b / 2) * t ^ 2)) := by
          rw [Real.exp_add]; ring
  have hdom : Integrable (fun t : ℝ =>
      Real.exp (c.re ^ 2 / (2 * b)) * (|t| ^ k * Real.exp (-(b / 2) * t ^ 2))) := by
    apply Integrable.const_mul
    have hb2 : 0 < b / 2 := half_pos hb
    interval_cases k
    · simpa using integrable_exp_neg_mul_sq hb2
    · simpa using (_root_.integrable_mul_exp_neg_mul_sq hb2).norm
    · simpa [sq_abs] using integrable_sq_mul_exp_neg_mul_sq hb2
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  exact Filter.Eventually.of_forall hbound

/-- First complex-shifted Gaussian moment via integration by parts on `ℝ`. -/
lemma integral_mul_cexp_neg_real_mul_sq_add {b : ℝ} (hb : 0 < b) (c : ℂ) :
    ∫ t : ℝ, (t : ℂ) * Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) =
      (c / (2 * (b : ℂ))) *
        ∫ t : ℝ, Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) := by
  let f : ℝ → ℂ := fun t => Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ))
  let f' : ℝ → ℂ := fun t => (-2 * (b : ℂ) * (t : ℂ) + c) * f t
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun z : ℂ => -(b : ℂ) * z ^ 2) (-(b : ℂ) * (2 * (t : ℂ))) (t : ℂ) := by
      simpa [pow_one] using ((hasDerivAt_id (t : ℂ)).pow 2).const_mul (-(b : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => c * z) c (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul c
    have harg : HasDerivAt (fun z : ℂ => -(b : ℂ) * z ^ 2 + c * z)
        (-2 * (b : ℂ) * (t : ℂ) + c) (t : ℂ) := by
      convert h1.add h2 using 1; ring
    have hfC : HasDerivAt (fun z : ℂ => Complex.exp (-(b : ℂ) * z ^ 2 + c * z)) (f' t) (t : ℂ) := by
      simpa [f, f', mul_comm] using harg.cexp
    exact hfC.comp_ofReal
  have hf0 : Integrable f := by
    simpa [f] using integrable_pow_mul_cexp_neg_real_mul_sq_add hb c 0 (by omega)
  have hf1 : Integrable (fun t : ℝ => (t : ℂ) * f t) := by
    simpa [f] using integrable_pow_mul_cexp_neg_real_mul_sq_add hb c 1 (by omega)
  have hf' : Integrable f' := by
    have heq : f' = fun t : ℝ => (-2 * (b : ℂ)) * ((t : ℂ) * f t) + c * f t := by
      funext t; simp only [f']; ring
    rw [heq]
    exact (hf1.const_mul _).add (hf0.const_mul _)
  have hzero : ∫ t : ℝ, f' t = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf0
  have hsplit : ∫ t : ℝ, f' t =
      (-2 * (b : ℂ)) * (∫ t : ℝ, (t : ℂ) * f t) + c * (∫ t : ℝ, f t) := by
    have heq : f' = fun t : ℝ => (-2 * (b : ℂ)) * ((t : ℂ) * f t) + c * f t := by
      funext t; simp only [f']; ring
    rw [heq, integral_add (hf1.const_mul _) (hf0.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit] at hzero
  have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have h2b : (2 : ℂ) * (b : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hb_c
  apply mul_left_cancel₀ h2b
  calc (2 * (b : ℂ)) * ∫ t : ℝ, (t : ℂ) * f t
      = c * ∫ t : ℝ, f t := by linear_combination -hzero
    _ = (2 * (b : ℂ)) * ((c / (2 * (b : ℂ))) * ∫ t : ℝ, f t) := by
        field_simp [hb_c, h2b]

/-- Second complex-shifted Gaussian moment via integration by parts on `ℝ`. -/
lemma integral_sq_mul_cexp_neg_real_mul_sq_add {b : ℝ} (hb : 0 < b) (c : ℂ) :
    ∫ t : ℝ, (t : ℂ) ^ 2 * Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) =
      (1 / (2 * (b : ℂ)) + (c / (2 * (b : ℂ))) ^ 2) *
        ∫ t : ℝ, Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) := by
  let f : ℝ → ℂ := fun t => Complex.exp (-(b : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ))
  let g : ℝ → ℂ := fun t => (t : ℂ) * f t
  let g' : ℝ → ℂ := fun t => f t + c * ((t : ℂ) * f t) + (-2 * (b : ℂ)) * ((t : ℂ) ^ 2 * f t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun z : ℂ => -(b : ℂ) * z ^ 2) (-(b : ℂ) * (2 * (t : ℂ))) (t : ℂ) := by
      simpa [pow_one] using ((hasDerivAt_id (t : ℂ)).pow 2).const_mul (-(b : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => c * z) c (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul c
    have harg : HasDerivAt (fun z : ℂ => -(b : ℂ) * z ^ 2 + c * z)
        (-2 * (b : ℂ) * (t : ℂ) + c) (t : ℂ) := by
      convert h1.add h2 using 1; ring
    have hf : HasDerivAt f ((-2 * (b : ℂ) * (t : ℂ) + c) * f t) t := by
      simpa [f, mul_comm] using harg.cexp.comp_ofReal
    have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := (hasDerivAt_id (t : ℂ)).comp_ofReal
    exact (hid.mul hf).congr_deriv (by simp only [g', f]; ring)
  have hf0 : Integrable f := by
    simpa [f] using integrable_pow_mul_cexp_neg_real_mul_sq_add hb c 0 (by omega)
  have hf1 : Integrable g := by
    simpa [g, f] using integrable_pow_mul_cexp_neg_real_mul_sq_add hb c 1 (by omega)
  have hf2 : Integrable (fun t : ℝ => (t : ℂ) ^ 2 * f t) := by
    simpa [f] using integrable_pow_mul_cexp_neg_real_mul_sq_add hb c 2 (by omega)
  have h12 : Integrable (fun t : ℝ => f t + c * ((t : ℂ) * f t)) := hf0.add (hf1.const_mul c)
  have hg' : Integrable g' := h12.add (hf2.const_mul (-2 * (b : ℂ)))
  have hzero : ∫ t : ℝ, g' t = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hg' hf1
  have hsplit : ∫ t : ℝ, g' t =
      (∫ t : ℝ, f t) + c * (∫ t : ℝ, (t : ℂ) * f t) +
        (-2 * (b : ℂ)) * (∫ t : ℝ, (t : ℂ) ^ 2 * f t) := by
    simp only [g']
    rw [integral_add h12 (hf2.const_mul (-2 * (b : ℂ))),
      integral_add hf0 (hf1.const_mul c), integral_const_mul, integral_const_mul]
  rw [hsplit, integral_mul_cexp_neg_real_mul_sq_add hb c] at hzero
  have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have h2b : (2 : ℂ) * (b : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hb_c
  apply mul_left_cancel₀ h2b
  calc (2 * (b : ℂ)) * ∫ t : ℝ, (t : ℂ) ^ 2 * f t
      = (∫ t : ℝ, f t) + c * ((c / (2 * (b : ℂ))) * ∫ t : ℝ, f t) := by linear_combination -hzero
    _ = (2 * (b : ℂ)) * ((1 / (2 * (b : ℂ)) + (c / (2 * (b : ℂ))) ^ 2) * ∫ t : ℝ, f t) := by
        field_simp [hb_c, h2b]

/-- Multi-dimensional diagonal complex-shifted Gaussian integral on `Fin K → ℝ` (`lam k > 0`). -/
lemma integral_cexp_neg_real_sum_add {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k)
    (c : Fin K → ℂ) :
    ∫ y : Fin K → ℝ,
        Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ)) =
      (∏ k : Fin K, ((Real.sqrt (Real.pi / lam k) : ℝ) : ℂ)) *
        Complex.exp (∑ k : Fin K, c k ^ 2 / (4 * (lam k : ℂ))) := by
  have hrew : (fun y : Fin K → ℝ =>
      Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ))) =
      fun y => ∏ k : Fin K, Complex.exp (-(lam k : ℂ) * (y k : ℂ) ^ 2 + c k * (y k : ℂ)) := by
    funext y
    rw [← Complex.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hrew, integral_fintype_prod_volume_eq_prod
    (f := fun k (t : ℝ) => Complex.exp (-(lam k : ℂ) * (t : ℂ) ^ 2 + c k * (t : ℂ)))]
  simp_rw [integral_cexp_neg_real_mul_sq_add (hlam _), Finset.prod_mul_distrib, Complex.exp_sum]

/-- Multi-dimensional diagonal complex-shifted first moment on `Fin K → ℝ` (`lam k > 0`). -/
lemma integral_coord_cexp_neg_real_sum_add {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k)
    (c : Fin K → ℂ) (i : Fin K) :
    ∫ y : Fin K → ℝ,
        (y i : ℂ) *
          Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ)) =
      (c i / (2 * (lam i : ℂ))) *
        ∫ y : Fin K → ℝ,
          Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ)) := by
  let g0 : Fin K → ℝ → ℂ := fun k t => Complex.exp (-(lam k : ℂ) * (t : ℂ) ^ 2 + c k * (t : ℂ))
  let f : Fin K → ℝ → ℂ := fun k t => (if k = i then (t : ℂ) else 1) * g0 k t
  have hrew : (fun y : Fin K → ℝ =>
      (y i : ℂ) *
        Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ))) =
      fun y => ∏ k : Fin K, f k (y k) := by
    funext y
    simp only [f, g0, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [← Complex.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  have hrew0 : (fun y : Fin K → ℝ =>
      Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ))) =
      fun y => ∏ k : Fin K, g0 k (y k) := by
    funext y
    simp only [g0]
    rw [← Complex.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hrew, integral_fintype_prod_volume_eq_prod (f := f),
    hrew0, integral_fintype_prod_volume_eq_prod (f := g0)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
  congr 1
  · simp only [f, g0, ↓reduceIte, integral_mul_cexp_neg_real_mul_sq_add (hlam i)]
  · apply Finset.prod_congr rfl; intro k hk
    simp [f, Finset.ne_of_mem_erase hk]

/-- Multi-dimensional diagonal complex-shifted second moment on `Fin K → ℝ` (`lam k > 0`). -/
lemma integral_coord_mul_cexp_neg_real_sum_add {K : ℕ} {lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k)
    (c : Fin K → ℂ) (i j : Fin K) :
    ∫ y : Fin K → ℝ,
        (y i : ℂ) * (y j : ℂ) *
          Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ)) =
      ((if i = j then 1 / (2 * (lam i : ℂ)) else 0) +
          (c i / (2 * (lam i : ℂ))) * (c j / (2 * (lam j : ℂ)))) *
        ∫ y : Fin K → ℝ,
          Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ)) := by
  let g0 : Fin K → ℝ → ℂ := fun k t => Complex.exp (-(lam k : ℂ) * (t : ℂ) ^ 2 + c k * (t : ℂ))
  have hrew0 : (fun y : Fin K → ℝ =>
      Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ))) =
      fun y => ∏ k : Fin K, g0 k (y k) := by
    funext y
    simp only [g0]
    rw [← Complex.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  by_cases hij : i = j
  · subst hij
    let f : Fin K → ℝ → ℂ := fun k t => (if k = i then (t : ℂ) ^ 2 else 1) * g0 k t
    have hrew : (fun y : Fin K → ℝ =>
        (y i : ℂ) * (y i : ℂ) *
          Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ))) =
        fun y => ∏ k : Fin K, f k (y k) := by
      funext y
      simp only [f, g0, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, sq]
      congr 1
      rw [← Complex.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro k _; ring
    rw [hrew, integral_fintype_prod_volume_eq_prod (f := f),
      hrew0, integral_fintype_prod_volume_eq_prod (f := g0)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← mul_assoc]
    congr 1
    · have h1 : (fun x : ℝ => f i x) =
          fun x : ℝ => (x : ℂ) ^ 2 * Complex.exp (-(lam i : ℂ) * (x : ℂ) ^ 2 + c i * (x : ℂ)) := by
        funext x; simp only [f, g0, ↓reduceIte]
      rw [h1, integral_sq_mul_cexp_neg_real_mul_sq_add (hlam i) (c i)]
      simp only [g0, ↓reduceIte, sq]
    · apply Finset.prod_congr rfl; intro k hk
      simp [f, Finset.ne_of_mem_erase hk]
  · let f : Fin K → ℝ → ℂ := fun k t => (if k = i ∨ k = j then (t : ℂ) else 1) * g0 k t
    have hrew : (fun y : Fin K → ℝ =>
        (y i : ℂ) * (y j : ℂ) *
          Complex.exp (-∑ k : Fin K, (lam k : ℂ) * (y k : ℂ) ^ 2 + ∑ k : Fin K, c k * (y k : ℂ))) =
        fun y => ∏ k : Fin K, f k (y k) := by
      funext y
      simp only [f, g0, Finset.prod_mul_distrib]
      have hfactor : ∏ k : Fin K, (if k = i ∨ k = j then (y k : ℂ) else 1) =
          (y i : ℂ) * (y j : ℂ) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ hj_mem]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i ∨ k = j then (y k : ℂ) else 1) = 1 := by
          apply Finset.prod_eq_one; intro k hk
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          simp [hki, hkj]
        simp [hrest]
      rw [hfactor]
      congr 1
      rw [← Complex.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro k _; ring
    rw [hrew, integral_fintype_prod_volume_eq_prod (f := f),
      hrew0, integral_fintype_prod_volume_eq_prod (f := g0)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hj_mem,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ hj_mem]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, ∫ x : ℝ, f k x =
        ∏ k ∈ (Finset.univ.erase i).erase j, ∫ x : ℝ, g0 k x := by
      apply Finset.prod_congr rfl; intro k hk
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp [f, hki, hkj]
    have hi_eq : ∫ x : ℝ, f i x = (c i / (2 * (lam i : ℂ))) * ∫ x : ℝ, g0 i x := by
      have h1 : (fun x : ℝ => f i x) =
          fun x : ℝ => (x : ℂ) * Complex.exp (-(lam i : ℂ) * (x : ℂ) ^ 2 + c i * (x : ℂ)) := by
        funext x; simp only [f, g0, true_or, ↓reduceIte]
      rw [h1, integral_mul_cexp_neg_real_mul_sq_add (hlam i) (c i)]
    have hj_eq : ∫ x : ℝ, f j x = (c j / (2 * (lam j : ℂ))) * ∫ x : ℝ, g0 j x := by
      have h1 : (fun x : ℝ => f j x) =
          fun x : ℝ => (x : ℂ) * Complex.exp (-(lam j : ℂ) * (x : ℂ) ^ 2 + c j * (x : ℂ)) := by
        funext x; simp only [f, g0, or_true, ↓reduceIte]
      rw [h1, integral_mul_cexp_neg_real_mul_sq_add (hlam j) (c j)]
    rw [hi_eq, hj_eq, hrest]
    simp only [hij, ↓reduceIte, zero_add]
    ring

/-! ============================================================================
## Section 1: Coupled Actions, Exact Schur Complement & Stability Classification
============================================================================ -/

/-- Real-coupled `N`-site Euclidean quadratic action (`T001-206`):
`S_ε(η, L) = (1/2) m0sq ‖η‖² + (1/2) ‖D L‖² + g ⟨η, D L⟩ + (1/2) eps ‖L‖²`. -/
def coupledActionReal {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (eta : Fin N → ℝ) (L : Fin M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * m0sq * dotProduct eta eta +
  (1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
  g * dotProduct eta (D *ᵥ L) +
  (1 / 2 : ℝ) * eps * dotProduct L L

/-- Imaginary-coupled `N`-site Euclidean quadratic action (CP-odd `i g η q` coupling):
`S^I_ε(η, L) = (1/2) m0sq ‖η‖² + (1/2) ‖D L‖² + (1/2) eps ‖L‖² + i g ⟨η, D L⟩`. -/
def coupledActionImag {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (eta : Fin N → ℝ) (L : Fin M → ℝ) : ℂ :=
  (((1 / 2 : ℝ) * m0sq * dotProduct eta eta +
    (1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
    (1 / 2 : ℝ) * eps * dotProduct L L : ℝ) : ℂ) +
  I * ((g * dotProduct eta (D *ᵥ L) : ℝ) : ℂ)

/-- For `eps > 0`, integrating out `L` gives the real-coupled `η`-Hessian.
Its Schur complement formula in the orthonormal eigenbasis of `B = D Dᵀ = cellOp 1 D`:
`A_eff(ε) = U diag(m0sq - g² λ_k / (λ_k + eps)) Uᵀ`. -/
def effMatReal {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ((cellOp_isHermitian 1 D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
    Matrix.diagonal (fun k => m0sq - g ^ 2 *
      ((cellOp_isHermitian 1 D).eigenvalues k / ((cellOp_isHermitian 1 D).eigenvalues k + eps))) *
    ((cellOp_isHermitian 1 D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ

/-- For `eps > 0`, integrating out `L` gives the imaginary-coupled `η`-Hessian.
Its Schur complement formula in the orthonormal eigenbasis of `B = D Dᵀ = cellOp 1 D`:
`A^I_eff(ε) = U diag(m0sq + g² λ_k / (λ_k + eps)) Uᵀ`. -/
def effMatImag {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  ((cellOp_isHermitian 1 D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *
    Matrix.diagonal (fun k => m0sq + g ^ 2 *
      ((cellOp_isHermitian 1 D).eigenvalues k / ((cellOp_isHermitian 1 D).eigenvalues k + eps))) *
    ((cellOp_isHermitian 1 D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)ᵀ

/-- Orthogonal projector `P_0 = (1 / N) 1 1ᵀ` onto `span{1}` in `ℝ^N`. -/
def projSpanOne (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ => 1 / (N : ℝ)

/-- Orthogonal projector `P = I_N - (1 / N) 1 1ᵀ` onto `1^⊥` in `ℝ^N`. -/
def projPerp (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - 1 / (N : ℝ)

/-- Symmetric matrix `(1/2) (c_eff Dᵀ D + eps I_M)`. For `m0sq > 0`, integrating
out `η` at fixed `L` gives `c_eff = 1 - g²/m0sq` for real coupling and
`c_eff = 1 + g²/m0sq` for imaginary coupling. -/
def marginalLOp {N M : ℕ} (c_eff eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  ((1 / 2 : ℝ) * c_eff) • (Dᵀ * D) + ((1 / 2 : ℝ) * eps) • (1 : Matrix (Fin M) (Fin M) ℝ)

lemma marginalLOp_isHermitian {N M : ℕ} (c_eff eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) :
    (marginalLOp c_eff eps D).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [marginalLOp, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_one]

lemma marginalLOp_quad {N M : ℕ} (c_eff eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) (L : Fin M → ℝ) :
    dotProduct L (marginalLOp c_eff eps D *ᵥ L) =
      (1 / 2 : ℝ) * c_eff * dotProduct (D *ᵥ L) (D *ᵥ L) +
      (1 / 2 : ℝ) * eps * dotProduct L L := by
  simp only [marginalLOp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
  rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose]

/-- Spectral push-through identity for any real `c_eff, eps : ℝ` such that `marginalLOp c_eff eps D`
is positive definite and `∀ k, c_eff * λ_k + eps ≠ 0`:
`(1 / 2) • (D * Ainv * Dᵀ) = U * diag(λ_k / (c_eff * λ_k + eps)) * Uᵀ`. -/
lemma push_through_marginalLOp {N M : ℕ} {c_eff eps : ℝ} (D : Matrix (Fin N) (Fin M) ℝ)
    (hpos : ∀ j : Fin M, 0 < (marginalLOp_isHermitian c_eff eps D).eigenvalues j)
    (hden : ∀ k : Fin N, c_eff * (cellOp_isHermitian 1 D).eigenvalues k + eps ≠ 0) :
    let Ainv : Matrix (Fin M) (Fin M) ℝ :=
      ((marginalLOp_isHermitian c_eff eps D).eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) *
        Matrix.diagonal (fun j => ((marginalLOp_isHermitian c_eff eps D).eigenvalues j)⁻¹) *
        ((marginalLOp_isHermitian c_eff eps D).eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)ᵀ
    let μ := (cellOp_isHermitian 1 D).eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
    (1 / 2 : ℝ) • (D * Ainv * Dᵀ) =
      U * Matrix.diagonal (fun k => μ k / (c_eff * μ k + eps)) * Uᵀ := by
  intro Ainv μ U
  have hAinv_l : marginalLOp c_eff eps D * Ainv = 1 :=
    (spectral_inverse_mul (marginalLOp_isHermitian c_eff eps D) hpos).1
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  have hBspec : D * Dᵀ = U * Matrix.diagonal μ * Uᵀ := by
    have hs := (cellOp_isHermitian 1 D).spectral_theorem
    simpa [cellOp, μ, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  let M_N : Matrix (Fin N) (Fin N) ℝ :=
    ((1 / 2 : ℝ) * c_eff) • (D * Dᵀ) + ((1 / 2 : ℝ) * eps) • (1 : Matrix (Fin N) (Fin N) ℝ)
  let R : Matrix (Fin N) (Fin N) ℝ :=
    U * Matrix.diagonal (fun k => (2 : ℝ) * (c_eff * μ k + eps)⁻¹) * Uᵀ
  have hM_spec : M_N =
      U * Matrix.diagonal (fun k => (1 / 2 : ℝ) * (c_eff * μ k + eps)) * Uᵀ := by
    have h1 : ((1 / 2 : ℝ) * eps) • (1 : Matrix (Fin N) (Fin N) ℝ) =
        U * Matrix.diagonal (fun _ : Fin N => (1 / 2 : ℝ) * eps) * Uᵀ := by
      have hd : Matrix.diagonal (fun _ : Fin N => (1 / 2 : ℝ) * eps) =
          ((1 / 2 : ℝ) * eps) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUt]
    have h2 : ((1 / 2 : ℝ) * c_eff) • (D * Dᵀ) =
        U * Matrix.diagonal (fun k => (1 / 2 : ℝ) * c_eff * μ k) * Uᵀ := by
      rw [hBspec, smul_conj_diag]
    calc M_N = U * Matrix.diagonal (fun k => (1 / 2 : ℝ) * c_eff * μ k) * Uᵀ +
          U * Matrix.diagonal (fun _ : Fin N => (1 / 2 : ℝ) * eps) * Uᵀ := by
            simp only [M_N]; rw [h2, h1]
      _ = U * Matrix.diagonal (fun k => (1 / 2 : ℝ) * (c_eff * μ k + eps)) * Uᵀ := by
            rw [add_conj_diag]; congr 2; funext k; ring
  have hRM : R * M_N = 1 := by
    rw [hM_spec]
    calc R * (U * Matrix.diagonal (fun k => (1 / 2 : ℝ) * (c_eff * μ k + eps)) * Uᵀ)
        = U * (Matrix.diagonal (fun k => (2 : ℝ) * (c_eff * μ k + eps)⁻¹) *
            ((Uᵀ * U) * Matrix.diagonal (fun k => (1 / 2 : ℝ) * (c_eff * μ k + eps)))) * Uᵀ := by
          simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (2 : ℝ) * (c_eff * μ k + eps)⁻¹) *
            Matrix.diagonal (fun k => (1 / 2 : ℝ) * (c_eff * μ k + eps))) * Uᵀ := by
          rw [hUtU, Matrix.one_mul]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext k; have hk : c_eff * μ k + eps ≠ 0 := hden k; field_simp [hk]
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hpush : D * marginalLOp c_eff eps D = M_N * D := by
    simp only [marginalLOp, M_N, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hRD : R * D = D * Ainv := by
    calc R * D = R * (D * (marginalLOp c_eff eps D * Ainv)) := by rw [hAinv_l, Matrix.mul_one]
      _ = R * ((D * marginalLOp c_eff eps D) * Ainv) := by rw [Matrix.mul_assoc D]
      _ = R * ((M_N * D) * Ainv) := by rw [hpush]
      _ = (R * M_N) * (D * Ainv) := by
          rw [Matrix.mul_assoc M_N D Ainv, ← Matrix.mul_assoc R M_N (D * Ainv)]
      _ = D * Ainv := by rw [hRM, Matrix.one_mul]
  have hRB : R * (D * Dᵀ) =
      U * Matrix.diagonal (fun k => (2 : ℝ) * (μ k / (c_eff * μ k + eps))) * Uᵀ := by
    calc R * (D * Dᵀ)
        = (U * Matrix.diagonal (fun k => (2 : ℝ) * (c_eff * μ k + eps)⁻¹) * Uᵀ) *
            (U * Matrix.diagonal μ * Uᵀ) := by conv_lhs => rw [hBspec]
      _ = U * (Matrix.diagonal (fun k => (2 : ℝ) * (c_eff * μ k + eps)⁻¹) *
            ((Uᵀ * U) * Matrix.diagonal μ)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (2 : ℝ) * (c_eff * μ k + eps)⁻¹) *
            Matrix.diagonal μ) * Uᵀ := by rw [hUtU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun k => (2 : ℝ) * (μ k / (c_eff * μ k + eps))) * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext k; ring
  have hDAD : D * Ainv * Dᵀ = R * (D * Dᵀ) := by rw [← hRD, Matrix.mul_assoc]
  rw [hDAD, hRB, smul_conj_diag]
  congr 3; funext k; ring

/-- Exact Schur-complement identities for `effMatReal` and `effMatImag` (`eps > 0`):
`effMatReal m0sq g eps D = m0sq • 1 - g² • (D * (Dᵀ D + eps I_M)⁻¹ * Dᵀ)` and
`effMatImag m0sq g eps D = m0sq • 1 + g² • (D * (Dᵀ D + eps I_M)⁻¹ * Dᵀ)`. -/
theorem effMat_eq_schur {N M : ℕ} (m0sq g : ℝ) {eps : ℝ} (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ) :
    let Ainv : Matrix (Fin M) (Fin M) ℝ :=
      ((divOpEps_isHermitian 1 eps D).eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) *
        Matrix.diagonal (fun j => ((divOpEps_isHermitian 1 eps D).eigenvalues j)⁻¹) *
        ((divOpEps_isHermitian 1 eps D).eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)ᵀ
    effMatReal m0sq g eps D = m0sq • (1 : Matrix (Fin N) (Fin N) ℝ) - g ^ 2 • (D * Ainv * Dᵀ) ∧
    effMatImag m0sq g eps D = m0sq • (1 : Matrix (Fin N) (Fin N) ℝ) + g ^ 2 • (D * Ainv * Dᵀ) := by
  intro Ainv
  have hApos : ∀ j : Fin M, 0 < (divOpEps_isHermitian 1 eps D).eigenvalues j :=
    divOpEps_eigenvalues_pos zero_le_one heps D
  have hAinv_l : divOpEps 1 eps D * Ainv = 1 :=
    (spectral_inverse_mul (divOpEps_isHermitian 1 eps D) hApos).1
  set μ := (cellOp_isHermitian 1 D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
  have hBnonneg : ∀ k : Fin N, 0 ≤ μ k := cellOp_eigenvalues_nonneg zero_le_one D
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  have hBspec : D * Dᵀ = U * Matrix.diagonal μ * Uᵀ := by
    have hs := (cellOp_isHermitian 1 D).spectral_theorem
    simpa [cellOp, μ, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  let R : Matrix (Fin N) (Fin N) ℝ :=
    U * Matrix.diagonal (fun k => (μ k + eps)⁻¹) * Uᵀ
  have hRB_inv : R * (D * Dᵀ + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) = 1 := by
    have h1 : eps • (1 : Matrix (Fin N) (Fin N) ℝ) =
        U * Matrix.diagonal (fun _ : Fin N => eps) * Uᵀ := by
      have hd : Matrix.diagonal (fun _ : Fin N => eps) = eps • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUt]
    rw [hBspec, h1, add_conj_diag]
    calc R * (U * Matrix.diagonal (fun k => μ k + eps) * Uᵀ)
        = U * (Matrix.diagonal (fun k => (μ k + eps)⁻¹) *
            ((Uᵀ * U) * Matrix.diagonal (fun k => μ k + eps))) * Uᵀ := by
          simp only [R, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (μ k + eps)⁻¹) *
            Matrix.diagonal (fun k => μ k + eps)) * Uᵀ := by
          rw [hUtU, Matrix.one_mul]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext k; exact inv_mul_cancel₀ (by linarith [hBnonneg k])
      _ = 1 := by rw [Matrix.mul_one, hUUt]
  have hpush : D * divOpEps 1 eps D = (D * Dᵀ + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) * D := by
    simp only [divOpEps, one_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  have hRD : R * D = D * Ainv := by
    calc R * D = R * (D * (divOpEps 1 eps D * Ainv)) := by rw [hAinv_l, Matrix.mul_one]
      _ = R * ((D * divOpEps 1 eps D) * Ainv) := by rw [Matrix.mul_assoc D]
      _ = R * (((D * Dᵀ + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) * D) * Ainv) := by rw [hpush]
      _ = (R * (D * Dᵀ + eps • (1 : Matrix (Fin N) (Fin N) ℝ))) * (D * Ainv) := by
          rw [Matrix.mul_assoc (D * Dᵀ + eps • (1 : Matrix (Fin N) (Fin N) ℝ)) D Ainv,
            ← Matrix.mul_assoc R]
      _ = D * Ainv := by rw [hRB_inv, Matrix.one_mul]
  have hDAD : D * Ainv * Dᵀ = U * Matrix.diagonal (fun k => μ k / (μ k + eps)) * Uᵀ := by
    calc D * Ainv * Dᵀ = R * (D * Dᵀ) := by rw [← hRD, Matrix.mul_assoc]
      _ = (U * Matrix.diagonal (fun k => (μ k + eps)⁻¹) * Uᵀ) *
            (U * Matrix.diagonal μ * Uᵀ) := by conv_lhs => rw [hBspec]
      _ = U * (Matrix.diagonal (fun k => (μ k + eps)⁻¹) *
            ((Uᵀ * U) * Matrix.diagonal μ)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (μ k + eps)⁻¹) * Matrix.diagonal μ) * Uᵀ := by
          rw [hUtU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun k => μ k / (μ k + eps)) * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext k; ring
  have hm0 : m0sq • (1 : Matrix (Fin N) (Fin N) ℝ) =
      U * Matrix.diagonal (fun _ : Fin N => m0sq) * Uᵀ := by
    have hd : Matrix.diagonal (fun _ : Fin N => m0sq) = m0sq • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUt]
  have hg2 : g ^ 2 • (D * Ainv * Dᵀ) =
      U * Matrix.diagonal (fun k => g ^ 2 * (μ k / (μ k + eps))) * Uᵀ := by
    rw [hDAD, smul_conj_diag]
  constructor
  · rw [hm0, hg2, sub_conj_diag]; simp only [effMatReal, μ, U]
  · rw [hm0, hg2, add_conj_diag]; simp only [effMatImag, μ, U]

/-- Exact completing-the-square identity in `L` for `coupledActionReal` (`eps > 0`):
`S_ε(η, L) = (1/2) ⟨η, effMatReal m0sq g eps D *ᵥ η⟩ + (1/2) ⟨L - L*, A (L - L*)⟩`,
where `A = Dᵀ D + eps I_M` and `L* = -g A⁻¹ Dᵀ η`. -/
theorem coupledActionReal_complete_square_L {N M : ℕ} (m0sq g : ℝ) {eps : ℝ} (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ) (eta : Fin N → ℝ) (L : Fin M → ℝ) :
    let Ainv : Matrix (Fin M) (Fin M) ℝ :=
      ((divOpEps_isHermitian 1 eps D).eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) *
        Matrix.diagonal (fun j => ((divOpEps_isHermitian 1 eps D).eigenvalues j)⁻¹) *
        ((divOpEps_isHermitian 1 eps D).eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)ᵀ
    let Lstar : Fin M → ℝ := (-g) • (Ainv *ᵥ (Dᵀ *ᵥ eta))
    coupledActionReal m0sq g eps D eta L =
      (1 / 2 : ℝ) * dotProduct eta (effMatReal m0sq g eps D *ᵥ eta) +
      (1 / 2 : ℝ) * dotProduct (L - Lstar) (divOpEps 1 eps D *ᵥ (L - Lstar)) := by
  intro Ainv Lstar
  have hApos : ∀ j : Fin M, 0 < (divOpEps_isHermitian 1 eps D).eigenvalues j :=
    divOpEps_eigenvalues_pos zero_le_one heps D
  have hAl : divOpEps 1 eps D * Ainv = 1 :=
    (spectral_inverse_mul (divOpEps_isHermitian 1 eps D) hApos).1
  have hAsym : (divOpEps 1 eps D)ᵀ = divOpEps 1 eps D := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      divOpEps_isHermitian 1 eps D
  have hALstar : divOpEps 1 eps D *ᵥ Lstar = (-g) • (Dᵀ *ᵥ eta) := by
    simp only [Lstar]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAl, Matrix.one_mulVec]
  have hdotLstar : dotProduct Lstar (divOpEps 1 eps D *ᵥ Lstar) =
      g ^ 2 * dotProduct eta ((D * Ainv * Dᵀ) *ᵥ eta) := by
    rw [hALstar]
    simp only [Lstar, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    have h1 : dotProduct (Ainv *ᵥ (Dᵀ *ᵥ eta)) (Dᵀ *ᵥ eta) =
        dotProduct eta ((D * Ainv * Dᵀ) *ᵥ eta) := by
      rw [dotProduct_comm, ← dotProduct_mulVec_transpose D eta (Ainv *ᵥ (Dᵀ *ᵥ eta)),
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1]; ring
  have hcross : dotProduct L (divOpEps 1 eps D *ᵥ Lstar) = (-g) * dotProduct eta (D *ᵥ L) := by
    rw [hALstar, dotProduct_smul, smul_eq_mul, dotProduct_comm, ← dotProduct_mulVec_transpose]
  have hcross2 : dotProduct Lstar (divOpEps 1 eps D *ᵥ L) = (-g) * dotProduct eta (D *ᵥ L) := by
    rw [dotProduct_mulVec_transpose, hAsym, dotProduct_comm, hcross]
  have hquadL : dotProduct L (divOpEps 1 eps D *ᵥ L) =
      dotProduct (D *ᵥ L) (D *ᵥ L) + eps * dotProduct L L := by
    simpa [divActionEps] using (divActionEps_eq_quad 1 eps D L).symm
  have hschur := (effMat_eq_schur m0sq g heps D).1
  have hquadEta : dotProduct eta (effMatReal m0sq g eps D *ᵥ eta) =
      m0sq * dotProduct eta eta - g ^ 2 * dotProduct eta ((D * Ainv * Dᵀ) *ᵥ eta) := by
    rw [hschur, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rw [hquadEta]
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hquadL, hcross, hcross2,
    hdotLstar, coupledActionReal]
  ring

/-- **Integrating out `L` (real-coupled and imaginary-coupled exact Lebesgue marginals, `eps > 0`):**
For every `m0sq, g : ℝ`, `eps > 0`, `D : Matrix (Fin N) (Fin M) ℝ`, and `eta : Fin N → ℝ`:
1. `∫ L, Real.exp (-coupledActionReal m0sq g eps D eta L) = Z_L * Real.exp (-(1/2) ⟨eta, effMatReal *ᵥ eta⟩)`;
2. `∫ L, Complex.exp (-coupledActionImag m0sq g eps D eta L) = (Z_L : ℂ) * Real.exp (-(1/2) ⟨eta, effMatImag *ᵥ eta⟩)`,
where `Z_L = ∏ j : Fin M, √(2π / μ_j) > 0` and `μ_j > 0` are the eigenvalues of `Dᵀ D + eps I_M`. -/
theorem integrateOutL_real_and_imag {N M : ℕ} (m0sq g : ℝ) {eps : ℝ} (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ) (eta : Fin N → ℝ) :
    let ZL : ℝ := ∏ j : Fin M, Real.sqrt (2 * Real.pi / (divOpEps_isHermitian 1 eps D).eigenvalues j)
    (0 < ZL) ∧
    (∫ L : Fin M → ℝ, Real.exp (-coupledActionReal m0sq g eps D eta L)) =
      ZL * Real.exp (-(1 / 2 : ℝ) * dotProduct eta (effMatReal m0sq g eps D *ᵥ eta)) ∧
    (∫ L : Fin M → ℝ, Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
      (ZL : ℂ) * (Real.exp (-(1 / 2 : ℝ) * dotProduct eta (effMatImag m0sq g eps D *ᵥ eta)) : ℂ) := by
  intro ZL
  have hApos : ∀ j : Fin M, 0 < (divOpEps_isHermitian 1 eps D).eigenvalues j :=
    divOpEps_eigenvalues_pos zero_le_one heps D
  have hZL_pos : 0 < ZL :=
    Finset.prod_pos fun j _ => Real.sqrt_pos.mpr (div_pos (by positivity) (hApos j))
  set Q : Matrix (Fin M) (Fin M) ℝ := ↑(divOpEps_isHermitian 1 eps D).eigenvectorUnitary
  have hQtQ : Qᵀ * Q = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self (divOpEps_isHermitian 1 eps D).eigenvectorUnitary
  have hQQt : Q * Qᵀ = 1 := by
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self (divOpEps_isHermitian 1 eps D).eigenvectorUnitary
  have hmp := measurePreserving_mulVec_orthogonal hQtQ
  let hme := orthogonalMeasurableEquiv hQtQ hQQt
  let lam : Fin M → ℝ := fun j => (divOpEps_isHermitian 1 eps D).eigenvalues j / 2
  have hlam : ∀ j : Fin M, 0 < lam j := fun j => half_pos (hApos j)
  have hZL_prod : (ZL : ℂ) = ∏ j : Fin M, ((Real.sqrt (Real.pi / lam j) : ℝ) : ℂ) := by
    simp only [ZL, lam, Complex.ofReal_prod]
    apply Finset.prod_congr rfl; intro j _
    congr 2; field_simp [(hApos j).ne']
  have hmaster : ∀ (gamma : ℂ),
      let Ainv : Matrix (Fin M) (Fin M) ℝ :=
        Q * Matrix.diagonal (fun j => ((divOpEps_isHermitian 1 eps D).eigenvalues j)⁻¹) * Qᵀ
      ∫ L : Fin M → ℝ,
          Complex.exp (-(((1 / 2 : ℝ) * m0sq * dotProduct eta eta +
            (1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
            (1 / 2 : ℝ) * eps * dotProduct L L : ℝ) : ℂ) -
            gamma * ((dotProduct eta (D *ᵥ L) : ℝ) : ℂ)) =
        (ZL : ℂ) * Complex.exp (-(((1 / 2 : ℝ) * m0sq * dotProduct eta eta : ℝ) : ℂ) +
          (gamma ^ 2 / 2) * ((dotProduct eta ((D * Ainv * Dᵀ) *ᵥ eta) : ℝ) : ℂ)) := by
    intro gamma Ainv
    have hch := hmp.integral_comp hme.measurableEmbedding
      (fun L : Fin M → ℝ =>
        Complex.exp (-(((1 / 2 : ℝ) * m0sq * dotProduct eta eta +
          (1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
          (1 / 2 : ℝ) * eps * dotProduct L L : ℝ) : ℂ) -
          gamma * ((dotProduct eta (D *ᵥ L) : ℝ) : ℂ)))
    rw [← hch]
    let w : Fin M → ℝ := Qᵀ *ᵥ (Dᵀ *ᵥ eta)
    have hquadL : ∀ y : Fin M → ℝ,
        (1 / 2 : ℝ) * dotProduct (D *ᵥ (Q *ᵥ y)) (D *ᵥ (Q *ᵥ y)) +
          (1 / 2 : ℝ) * eps * dotProduct (Q *ᵥ y) (Q *ᵥ y) =
        ∑ j : Fin M, lam j * y j ^ 2 := by
      intro y
      have h1 : dotProduct (D *ᵥ (Q *ᵥ y)) (D *ᵥ (Q *ᵥ y)) + eps * dotProduct (Q *ᵥ y) (Q *ᵥ y) =
          dotProduct (Q *ᵥ y) (divOpEps 1 eps D *ᵥ (Q *ᵥ y)) := by
        simpa [divActionEps] using divActionEps_eq_quad 1 eps D (Q *ᵥ y)
      have h2 := quad_form_eigenbasis (divOpEps_isHermitian 1 eps D) y
      dsimp only at h2
      calc (1 / 2 : ℝ) * dotProduct (D *ᵥ (Q *ᵥ y)) (D *ᵥ (Q *ᵥ y)) +
            (1 / 2 : ℝ) * eps * dotProduct (Q *ᵥ y) (Q *ᵥ y)
          = (1 / 2 : ℝ) * dotProduct (Q *ᵥ y) (divOpEps 1 eps D *ᵥ (Q *ᵥ y)) := by
              rw [← h1]; ring
        _ = (1 / 2 : ℝ) * ∑ j : Fin M, (divOpEps_isHermitian 1 eps D).eigenvalues j * y j ^ 2 := by
              rw [h2]
        _ = ∑ j : Fin M, lam j * y j ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp only [lam]; ring
    have hlinL : ∀ y : Fin M → ℝ, dotProduct eta (D *ᵥ (Q *ᵥ y)) = ∑ j : Fin M, w j * y j := by
      intro y
      have h1 : dotProduct eta (D *ᵥ (Q *ᵥ y)) = dotProduct (Qᵀ *ᵥ (Dᵀ *ᵥ eta)) y := by
        rw [dotProduct_mulVec_transpose, dotProduct_mulVec_transpose]
      simpa [w, dotProduct] using h1
    have harg : ∀ y : Fin M → ℝ,
        Complex.exp (-(((1 / 2 : ℝ) * m0sq * dotProduct eta eta +
          (1 / 2 : ℝ) * dotProduct (D *ᵥ (Q *ᵥ y)) (D *ᵥ (Q *ᵥ y)) +
          (1 / 2 : ℝ) * eps * dotProduct (Q *ᵥ y) (Q *ᵥ y) : ℝ) : ℂ) -
          gamma * ((dotProduct eta (D *ᵥ (Q *ᵥ y)) : ℝ) : ℂ)) =
        Complex.exp (-(((1 / 2 : ℝ) * m0sq * dotProduct eta eta : ℝ) : ℂ)) *
          Complex.exp (-∑ j : Fin M, (lam j : ℂ) * (y j : ℂ) ^ 2 +
            ∑ j : Fin M, (-gamma * (w j : ℂ)) * (y j : ℂ)) := by
      intro y
      rw [← Complex.exp_add]
      congr 1
      have hq := hquadL y
      have hl := hlinL y
      have hsum1 : (((1 / 2 : ℝ) * dotProduct (D *ᵥ (Q *ᵥ y)) (D *ᵥ (Q *ᵥ y)) +
          (1 / 2 : ℝ) * eps * dotProduct (Q *ᵥ y) (Q *ᵥ y) : ℝ) : ℂ) =
          ∑ j : Fin M, (lam j : ℂ) * (y j : ℂ) ^ 2 := by
        rw [hq]; push_cast; rfl
      have hsum2 : gamma * ((dotProduct eta (D *ᵥ (Q *ᵥ y)) : ℝ) : ℂ) =
          ∑ j : Fin M, gamma * (w j : ℂ) * (y j : ℂ) := by
        rw [hl]; push_cast; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have hsum3 : ∑ j : Fin M, (-gamma * (w j : ℂ)) * (y j : ℂ) =
          -∑ j : Fin M, gamma * (w j : ℂ) * (y j : ℂ) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hsum3, ← hsum2]
      have hsplit : (((1 / 2 : ℝ) * m0sq * dotProduct eta eta +
          (1 / 2 : ℝ) * dotProduct (D *ᵥ (Q *ᵥ y)) (D *ᵥ (Q *ᵥ y)) +
          (1 / 2 : ℝ) * eps * dotProduct (Q *ᵥ y) (Q *ᵥ y) : ℝ) : ℂ) =
          (((1 / 2 : ℝ) * m0sq * dotProduct eta eta : ℝ) : ℂ) +
          ∑ j : Fin M, (lam j : ℂ) * (y j : ℂ) ^ 2 := by
        rw [← hsum1]; push_cast; ring
      rw [hsplit]; ring
    change ∫ y : Fin M → ℝ, Complex.exp (-(((1 / 2 : ℝ) * m0sq * dotProduct eta eta +
        (1 / 2 : ℝ) * dotProduct (D *ᵥ (Q *ᵥ y)) (D *ᵥ (Q *ᵥ y)) +
        (1 / 2 : ℝ) * eps * dotProduct (Q *ᵥ y) (Q *ᵥ y) : ℝ) : ℂ) -
        gamma * ((dotProduct eta (D *ᵥ (Q *ᵥ y)) : ℝ) : ℂ)) = _
    simp_rw [harg, integral_const_mul, integral_cexp_neg_real_sum_add hlam, ← hZL_prod]
    have hquad_w : ∑ j : Fin M, (-gamma * (w j : ℂ)) ^ 2 / (4 * (lam j : ℂ)) =
        (gamma ^ 2 / 2) * ((dotProduct eta ((D * Ainv * Dᵀ) *ᵥ eta) : ℝ) : ℂ) := by
      have hreal : dotProduct eta ((D * Ainv * Dᵀ) *ᵥ eta) =
          ∑ j : Fin M, (w j) ^ 2 / (divOpEps_isHermitian 1 eps D).eigenvalues j := by
        have h1 : dotProduct eta ((D * Ainv * Dᵀ) *ᵥ eta) =
            dotProduct (Dᵀ *ᵥ eta) (Ainv *ᵥ (Dᵀ *ᵥ eta)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
        rw [h1]
        have h2 : dotProduct (Dᵀ *ᵥ eta) (Ainv *ᵥ (Dᵀ *ᵥ eta)) =
            dotProduct w (Matrix.diagonal (fun j => ((divOpEps_isHermitian 1 eps D).eigenvalues j)⁻¹) *ᵥ w) := by
          simp only [Ainv, w, ← Matrix.mulVec_mulVec]; rw [dotProduct_mulVec_transpose]
        rw [h2]; simp only [dotProduct, Matrix.mulVec_diagonal]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hreal]; push_cast; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      simp only [lam]; push_cast
      have hj : ((divOpEps_isHermitian 1 eps D).eigenvalues j : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hApos j).ne'
      field_simp [hj]; ring
    rw [hquad_w, ← mul_assoc, mul_comm (Complex.exp _) (ZL : ℂ), mul_assoc, ← Complex.exp_add]
  have hschur := effMat_eq_schur m0sq g heps D
  refine ⟨hZL_pos, ?_, ?_⟩
  · have hmR := hmaster (g : ℂ)
    have hlhs : ∫ L : Fin M → ℝ,
        Complex.exp (-(((1 / 2 : ℝ) * m0sq * dotProduct eta eta +
          (1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
          (1 / 2 : ℝ) * eps * dotProduct L L : ℝ) : ℂ) -
          (g : ℂ) * ((dotProduct eta (D *ᵥ L) : ℝ) : ℂ)) =
        ((∫ L : Fin M → ℝ, Real.exp (-coupledActionReal m0sq g eps D eta L) : ℝ) : ℂ) := by
      rw [← integral_ofReal_complex]; congr 1; funext L
      rw [Complex.ofReal_exp]; congr 1; unfold coupledActionReal; push_cast; ring
    have hrhs : ((ZL : ℂ) * Complex.exp (-(((1 / 2 : ℝ) * m0sq * dotProduct eta eta : ℝ) : ℂ) +
        ((g : ℂ) ^ 2 / 2) *
          ((dotProduct eta ((D * (Q * Matrix.diagonal (fun j => ((divOpEps_isHermitian 1 eps D).eigenvalues j)⁻¹) * Qᵀ) * Dᵀ) *ᵥ eta) : ℝ) : ℂ))) =
        ((ZL * Real.exp (-(1 / 2 : ℝ) * dotProduct eta (effMatReal m0sq g eps D *ᵥ eta)) : ℝ) : ℂ) := by
      rw [hschur.1, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      rw [Complex.ofReal_mul ZL, Complex.ofReal_exp]
      congr 2; dsimp only [Q]; push_cast; ring
    exact Complex.ofReal_injective (by rw [← hlhs, hmR, hrhs])
  · have hmI := hmaster (I * (g : ℂ))
    have hlhs : (fun L : Fin M → ℝ => Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
        fun L => Complex.exp (-(((1 / 2 : ℝ) * m0sq * dotProduct eta eta +
          (1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
          (1 / 2 : ℝ) * eps * dotProduct L L : ℝ) : ℂ) -
          (I * (g : ℂ)) * ((dotProduct eta (D *ᵥ L) : ℝ) : ℂ)) := by
      funext L; congr 1; unfold coupledActionImag; push_cast; ring
    rw [hlhs, hmI, Complex.ofReal_exp]
    congr 2
    rw [hschur.2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [mul_pow, Complex.I_sq]; push_cast; ring

/-- Helper: under `N ≥ 1` and `im D = 1^⊥`, `projImDiv 1 D = projPerp N`. -/
lemma projImDiv_one_eq_projPerp {N M : ℕ} (hN : 0 < N) (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0) :
    projImDiv 1 D = projPerp N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  apply projImDiv_unique zero_lt_one D (projPerp N)
  · intro L
    have hsum : ∑ z : Fin N, (D *ᵥ L) z = 0 := (hIm_eq (D *ᵥ L)).mp ⟨L, rfl⟩
    funext i
    have h1 : (projPerp N *ᵥ (D *ᵥ L)) i =
        (D *ᵥ L) i - (1 / (N : ℝ)) * ∑ z : Fin N, (D *ᵥ L) z := by
      change ∑ z : Fin N, ((if i = z then (1 : ℝ) else 0) - 1 / (N : ℝ)) * (D *ᵥ L) z = _
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rw [h1, hsum, mul_zero, sub_zero]
  · intro w hw
    have hconst : ∀ i j : Fin N, w i = w j := by
      intro i j
      let q : Fin N → ℝ := fun z => (if z = i then 1 else 0) - (if z = j then 1 else 0)
      have hq0 : ∑ z : Fin N, q z = 0 := by simp [q, Finset.sum_sub_distrib]
      obtain ⟨L, hL⟩ := (hIm_eq q).mpr hq0
      have h0 : dotProduct q w = 0 := by
        rw [← hL, dotProduct_comm, dotProduct_mulVec_transpose, hw, zero_dotProduct]
      have hval : dotProduct q w = w i - w j := by
        simp [q, dotProduct, sub_mul, Finset.sum_sub_distrib]
      linarith
    funext i
    have h1 : (projPerp N *ᵥ w) i = w i - ∑ z : Fin N, (1 / (N : ℝ)) * w z := by
      change ∑ z : Fin N, ((if i = z then (1 : ℝ) else 0) - 1 / (N : ℝ)) * w z = _
      simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    have hsumw : ∑ z : Fin N, (1 / (N : ℝ)) * w z = w i := by
      have hcongr : ∑ z : Fin N, (1 / (N : ℝ)) * w z = ∑ _z : Fin N, (1 / (N : ℝ)) * w i :=
        Finset.sum_congr rfl fun z _ => by rw [hconst z i]
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    rw [h1, hsumw, sub_self]; rfl

/-- **Mode decomposition and `ε → 0⁺` limit of `effMatReal` and `effMatImag` (`span{1}` vs `1^⊥`):**
For `N ≥ 1`, `im D = 1^⊥`, `m0sq, g : ℝ`:
1. For every `eps > 0` and every constant vector `v = fun _ => c` in `span{1}`:
   `effMatReal *ᵥ v = m0sq • v` and `effMatImag *ᵥ v = m0sq • v` (unshifted zero mode).
2. For every `eps > 0` and every eigenvector `e_k = U *ᵥ Pi.single k 1` of `B = D Dᵀ`:
   `effMatReal *ᵥ e_k = (m0sq - g² λ_k / (λ_k + eps)) • e_k` and
   `effMatImag *ᵥ e_k = (m0sq + g² λ_k / (λ_k + eps)) • e_k` (strictly lowered/raised for
   `λ_k > 0, g ≠ 0`).
3. Entrywise as `eps → 0⁺`, for every `x y : Fin N`:
   `effMatReal m0sq g eps D x y → (m0sq • projSpanOne N + (m0sq - g ^ 2) • projPerp N) x y` and
   `effMatImag m0sq g eps D x y → (m0sq • projSpanOne N + (m0sq + g ^ 2) • projPerp N) x y`. -/
theorem effMat_mode_shifts_and_tendsto {N M : ℕ} (hN : 0 < N) (m0sq g : ℝ)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0) :
    let μ := (cellOp_isHermitian 1 D).eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
    (∀ (eps : ℝ), 0 < eps → ∀ c : ℝ,
      effMatReal m0sq g eps D *ᵥ (fun _ : Fin N => c) = m0sq • (fun _ : Fin N => c) ∧
      effMatImag m0sq g eps D *ᵥ (fun _ : Fin N => c) = m0sq • (fun _ : Fin N => c)) ∧
    (∀ (eps : ℝ), 0 < eps → ∀ k : Fin N,
      effMatReal m0sq g eps D *ᵥ (U *ᵥ Pi.single k 1) =
        (m0sq - g ^ 2 * (μ k / (μ k + eps))) • (U *ᵥ Pi.single k 1) ∧
      effMatImag m0sq g eps D *ᵥ (U *ᵥ Pi.single k 1) =
        (m0sq + g ^ 2 * (μ k / (μ k + eps))) • (U *ᵥ Pi.single k 1) ∧
      (0 < μ k → g ≠ 0 →
        m0sq - g ^ 2 * (μ k / (μ k + eps)) < m0sq ∧
        m0sq < m0sq + g ^ 2 * (μ k / (μ k + eps)))) ∧
    (∀ x y : Fin N,
      Tendsto (fun eps : ℝ => effMatReal m0sq g eps D x y) (𝓝[>] 0)
        (𝓝 ((m0sq • projSpanOne N + (m0sq - g ^ 2) • projPerp N) x y)) ∧
      Tendsto (fun eps : ℝ => effMatImag m0sq g eps D x y) (𝓝[>] 0)
        (𝓝 ((m0sq • projSpanOne N + (m0sq + g ^ 2) • projPerp N) x y))) := by
  intro μ U
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  have hDt_const : ∀ c : ℝ, Dᵀ *ᵥ (fun _ : Fin N => c) = 0 := by
    intro c
    funext e
    have hsum : ∑ i : Fin N, (D *ᵥ Pi.single e 1) i = 0 := (hIm_eq _).mp ⟨Pi.single e 1, rfl⟩
    have hcol : ∑ i : Fin N, D i e = 0 := by
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hsum
    change ∑ i : Fin N, D i e * c = 0
    rw [← Finset.sum_mul, hcol, zero_mul]
  have hP0_add_P : projSpanOne N + projPerp N = 1 := by
    ext i j
    simp only [Matrix.add_apply, projSpanOne, projPerp, Matrix.of_apply, Matrix.one_apply]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro eps heps c
    obtain ⟨hR, hI⟩ := effMat_eq_schur m0sq g heps D
    have hzero : ∀ Ainv : Matrix (Fin M) (Fin M) ℝ,
        (D * Ainv * Dᵀ) *ᵥ (fun _ : Fin N => c) = 0 := fun Ainv => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDt_const c,
        Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [hR, hI, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, hzero, smul_zero, sub_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · intro eps heps k
    refine ⟨?_, ?_, fun hk hg => ?_⟩
    · have hmat : effMatReal m0sq g eps D =
          U * Matrix.diagonal (fun j => m0sq - g ^ 2 * (μ j / (μ j + eps))) * Uᵀ := by
        simp only [effMatReal, μ, U]
      rw [hmat]
      exact diag_conj_mulVec_basis hUtU (fun j => m0sq - g ^ 2 * (μ j / (μ j + eps))) k
    · have hmat : effMatImag m0sq g eps D =
          U * Matrix.diagonal (fun j => m0sq + g ^ 2 * (μ j / (μ j + eps))) * Uᵀ := by
        simp only [effMatImag, μ, U]
      rw [hmat]
      exact diag_conj_mulVec_basis hUtU (fun j => m0sq + g ^ 2 * (μ j / (μ j + eps))) k
    · have hpos : 0 < g ^ 2 * (μ k / (μ k + eps)) :=
        mul_pos (sq_pos_of_ne_zero hg) (div_pos hk (by linarith))
      exact ⟨by linarith, by linarith⟩
  · intro x y
    have hP : projImDiv 1 D = projPerp N := projImDiv_one_eq_projPerp hN D hIm_eq
    have hexp : ∀ eps : ℝ,
        (U * Matrix.diagonal (fun k => μ k / (μ k + eps)) * Uᵀ) x y =
        ∑ k : Fin N, (μ k / (μ k + eps)) * U x k * U y k := fun eps => by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply]
      apply Finset.sum_congr rfl; intro k _; ring
    have hlim_exp : projPerp N x y =
        ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * U x k * U y k := by
      rw [← hP]; unfold projImDiv
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply]
      apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
    have hratio_lim : Tendsto
        (fun eps : ℝ => (U * Matrix.diagonal (fun k => μ k / (μ k + eps)) * Uᵀ) x y)
        (𝓝[>] 0) (𝓝 (projPerp N x y)) := by
      rw [show (fun eps : ℝ => (U * Matrix.diagonal (fun k => μ k / (μ k + eps)) * Uᵀ) x y) =
          fun eps => ∑ k : Fin N, (μ k / (μ k + eps)) * U x k * U y k from funext hexp, hlim_exp]
      refine tendsto_sum_finset Finset.univ _ _ fun k _ => ?_
      by_cases hk : μ k = 0
      · simp only [hk, ite_true, zero_div, zero_mul]; exact tendsto_const_nhds
      · simp only [hk, ite_false, one_mul]
        have hden0 : μ k + 0 ≠ 0 := by rw [add_zero]; exact hk
        have hc : Tendsto (fun eps : ℝ => μ k / (μ k + eps))
            (𝓝[>] 0) (𝓝 (μ k / (μ k + 0))) :=
          Tendsto.mono_left (ContinuousAt.tendsto (continuousAt_const.div
            (continuousAt_const.add continuousAt_id) hden0)) nhdsWithin_le_nhds
        rw [add_zero, div_self hk] at hc
        simpa only [one_mul] using (hc.mul_const (U x k)).mul_const (U y k)
    have hm0 : m0sq • (1 : Matrix (Fin N) (Fin N) ℝ) =
        U * Matrix.diagonal (fun _ : Fin N => m0sq) * Uᵀ := by
      have hd : Matrix.diagonal (fun _ : Fin N => m0sq) = m0sq • (1 : Matrix (Fin N) (Fin N) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUt]
    have hsplit_R : ∀ eps : ℝ,
        effMatReal m0sq g eps D x y =
          (m0sq • (1 : Matrix (Fin N) (Fin N) ℝ)) x y -
          g ^ 2 * (U * Matrix.diagonal (fun k => μ k / (μ k + eps)) * Uᵀ) x y := fun eps => by
      have hmat : effMatReal m0sq g eps D =
          m0sq • (1 : Matrix (Fin N) (Fin N) ℝ) -
          g ^ 2 • (U * Matrix.diagonal (fun k => μ k / (μ k + eps)) * Uᵀ) := by
        rw [hm0, smul_conj_diag, sub_conj_diag]; simp only [effMatReal, μ, U]
      rw [hmat]; simp
    have hsplit_I : ∀ eps : ℝ,
        effMatImag m0sq g eps D x y =
          (m0sq • (1 : Matrix (Fin N) (Fin N) ℝ)) x y +
          g ^ 2 * (U * Matrix.diagonal (fun k => μ k / (μ k + eps)) * Uᵀ) x y := fun eps => by
      have hmat : effMatImag m0sq g eps D =
          m0sq • (1 : Matrix (Fin N) (Fin N) ℝ) +
          g ^ 2 • (U * Matrix.diagonal (fun k => μ k / (μ k + eps)) * Uᵀ) := by
        rw [hm0, smul_conj_diag, add_conj_diag]; simp only [effMatImag, μ, U]
      rw [hmat]; simp
    have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) x y = projSpanOne N x y + projPerp N x y := by
      rw [← hP0_add_P]; rfl
    have hlimR : (m0sq • (1 : Matrix (Fin N) (Fin N) ℝ)) x y - g ^ 2 * projPerp N x y =
        (m0sq • projSpanOne N + (m0sq - g ^ 2) • projPerp N) x y := by
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h1]; ring
    have hlimI : (m0sq • (1 : Matrix (Fin N) (Fin N) ℝ)) x y + g ^ 2 * projPerp N x y =
        (m0sq • projSpanOne N + (m0sq + g ^ 2) • projPerp N) x y := by
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h1]; ring
    simp_rw [hsplit_R, hsplit_I]
    exact ⟨by rw [← hlimR]; exact tendsto_const_nhds.sub (hratio_lim.const_mul _),
      by rw [← hlimI]; exact tendsto_const_nhds.add (hratio_lim.const_mul _)⟩

/-- Helper: under `N ≥ 2` and `im D = 1^⊥`, `B = D Dᵀ = cellOp 1 D` has strictly positive maximum
eigenvalue `λ_max > 0`. -/
lemma cellOp_max_eigenvalue_pos {N M : ℕ} (hN : 2 ≤ N) (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0) :
    0 < Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (cellOp_isHermitian 1 D).eigenvalues := by
  set μ := (cellOp_isHermitian 1 D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
  let q : Fin N → ℝ := fun z =>
    (if z = ⟨0, by omega⟩ then (1 : ℝ) else 0) - (if z = ⟨1, by omega⟩ then 1 else 0)
  have hq0 : ∑ z : Fin N, q z = 0 := by simp [q, Finset.sum_sub_distrib]
  obtain ⟨L, hL⟩ := (hIm_eq q).mpr hq0
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨0, by omega⟩
    have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := fun he => by
      have := congrArg Fin.val he; simp at this
    simp [q, hne] at h1
  have hDt_ne : Dᵀ *ᵥ q ≠ 0 := by
    intro h0
    have hdot : dotProduct q q = 0 := by
      calc dotProduct q q = dotProduct q (D *ᵥ L) := by rw [hL]
        _ = dotProduct (Dᵀ *ᵥ q) L := dotProduct_mulVec_transpose D q L
        _ = 0 := by rw [h0, zero_dotProduct]
    obtain ⟨i, hi⟩ : ∃ i : Fin N, q i ≠ 0 := by
      by_contra hall; push Not at hall; exact hq_ne (funext hall)
    have hpos : 0 < dotProduct q q :=
      lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg (q j)) (Finset.mem_univ i))
    linarith
  have hquad_pos : 0 < dotProduct q ((D * Dᵀ) *ᵥ q) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
    obtain ⟨e, he⟩ : ∃ e : Fin M, (Dᵀ *ᵥ q) e ≠ 0 := by
      by_contra hall; push Not at hall; exact hDt_ne (funext hall)
    exact lt_of_lt_of_le (mul_self_pos.mpr he)
      (Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ e))
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  let y : Fin N → ℝ := Uᵀ *ᵥ q
  have hqy : U *ᵥ y = q := by simp [y, Matrix.mulVec_mulVec, hUUt]
  have hquad_y : dotProduct q ((D * Dᵀ) *ᵥ q) = ∑ k : Fin N, μ k * y k ^ 2 := by
    have h := quad_form_eigenbasis (cellOp_isHermitian 1 D) y
    dsimp only at h
    have hq' : ((cellOp_isHermitian 1 D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) *ᵥ y = q := hqy
    rw [hq'] at h
    simpa [cellOp, μ] using h
  rw [hquad_y] at hquad_pos
  have hex : ∃ k : Fin N, 0 < μ k := by
    by_contra hall; push Not at hall
    have hle : ∑ k : Fin N, μ k * y k ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hall k) (sq_nonneg _)
    linarith
  obtain ⟨k, hk⟩ := hex
  exact lt_of_lt_of_le hk (Finset.le_sup' μ (Finset.mem_univ k))

/-- **Exact positive-definiteness / stability classification for `coupledActionReal` (`N ≥ 2`):**
For `N ≥ 2`, `im D = 1^⊥`, `m0sq > 0`, and `eps > 0`, let `λ_max > 0` be the largest eigenvalue of
`B = D Dᵀ = cellOp 1 D`. Then:
1. Strict positive definiteness holds iff `g² < m0sq * (1 + eps / λ_max)`;
2. At `g² = m0sq`, strict positive definiteness holds for every `eps > 0`, while at `eps = 0`
   there is a nonzero zero-action mode `(η, L)`;
3. For `g² > m0sq`, with threshold `eps_c := λ_max * (g² - m0sq) / m0sq > 0`, there is a nonzero
   null vector at `eps = eps_c`, and a negative-action direction for every `0 ≤ eps < eps_c`. -/
theorem coupledActionReal_posDef_iff {N M : ℕ} (hN : 2 ≤ N) {m0sq : ℝ} (hm0 : 0 < m0sq) (g : ℝ)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0) :
    let lamMax : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (cellOp_isHermitian 1 D).eigenvalues
    (0 < lamMax) ∧
    (∀ eps : ℝ, 0 < eps →
      ((∀ (eta : Fin N → ℝ) (L : Fin M → ℝ),
          (eta ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D eta L) ↔
        g ^ 2 < m0sq * (1 + eps / lamMax))) ∧
    (g ^ 2 = m0sq →
      (∀ eps : ℝ, 0 < eps → ∀ (eta : Fin N → ℝ) (L : Fin M → ℝ),
        (eta ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D eta L) ∧
      (∃ (eta : Fin N → ℝ) (L : Fin M → ℝ),
        (eta ≠ 0 ∨ L ≠ 0) ∧ coupledActionReal m0sq g 0 D eta L = 0)) ∧
    (m0sq < g ^ 2 →
      let epsC := lamMax * (g ^ 2 - m0sq) / m0sq
      0 < epsC ∧
      (∃ (eta : Fin N → ℝ) (L : Fin M → ℝ),
        (eta ≠ 0 ∨ L ≠ 0) ∧ coupledActionReal m0sq g epsC D eta L = 0) ∧
      (∀ eps : ℝ, 0 ≤ eps → eps < epsC →
        ∃ (eta : Fin N → ℝ) (L : Fin M → ℝ),
          coupledActionReal m0sq g eps D eta L < 0)) := by
  intro lamMax
  set μ := (cellOp_isHermitian 1 D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
  have hlamMax_pos : 0 < lamMax := cellOp_max_eigenvalue_pos hN D hIm_eq
  have hBnonneg : ∀ k : Fin N, 0 ≤ μ k := cellOp_eigenvalues_nonneg zero_le_one D
  obtain ⟨kmax, _, hkmax⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ μ
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  let eMax : Fin N → ℝ := U *ᵥ Pi.single kmax 1
  have heMax_norm : dotProduct eMax eMax = 1 := by
    have h1 : dotProduct (U *ᵥ Pi.single kmax 1) (U *ᵥ Pi.single kmax 1) =
        dotProduct (Pi.single kmax (1 : ℝ)) ((Uᵀ * U) *ᵥ Pi.single kmax 1) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, dotProduct_comm]
    rw [h1, hUtU, Matrix.one_mulVec]; simp [dotProduct, Pi.single_apply]
  have heMax_ne : eMax ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at heMax_norm; norm_num at heMax_norm
  have hBspec : D * Dᵀ = U * Matrix.diagonal μ * Uᵀ := by
    have hs := (cellOp_isHermitian 1 D).spectral_theorem
    simpa [cellOp, μ, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  have hBeMax : (D * Dᵀ) *ᵥ eMax = lamMax • eMax := by
    change (D * Dᵀ) *ᵥ (U *ᵥ Pi.single kmax 1) = lamMax • (U *ᵥ Pi.single kmax 1)
    rw [hBspec, diag_conj_mulVec_basis hUtU μ kmax, ← hkmax]
  have hDt_eMax_sq : dotProduct (Dᵀ *ᵥ eMax) (Dᵀ *ᵥ eMax) = lamMax := by
    have h1 : dotProduct (Dᵀ *ᵥ eMax) (Dᵀ *ᵥ eMax) = dotProduct eMax ((D * Dᵀ) *ᵥ eMax) := by
      symm; rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
    rw [h1, hBeMax, dotProduct_smul, smul_eq_mul, heMax_norm, mul_one]
  have htest : ∀ (eps t : ℝ),
      coupledActionReal m0sq g eps D eMax (t • (Dᵀ *ᵥ eMax)) =
        (1 / 2 : ℝ) * (m0sq + 2 * g * lamMax * t + lamMax * (lamMax + eps) * t ^ 2) := by
    intro eps t
    have hDL : D *ᵥ (t • (Dᵀ *ᵥ eMax)) = (t * lamMax) • eMax := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBeMax, smul_smul]
    simp only [coupledActionReal, hDL, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      heMax_norm, hDt_eMax_sq]
    ring
  have hiff : ∀ eps : ℝ, 0 < eps →
      ((∀ (eta : Fin N → ℝ) (L : Fin M → ℝ),
          (eta ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D eta L) ↔
        g ^ 2 < m0sq * (1 + eps / lamMax)) := by
    intro eps heps
    constructor
    · intro hpd
      have hden : 0 < lamMax + eps := by linarith
      let t : ℝ := -g / (lamMax + eps)
      have hpos := hpd eMax (t • (Dᵀ *ᵥ eMax)) (Or.inl heMax_ne)
      rw [htest eps t] at hpos
      have hval : m0sq + 2 * g * lamMax * t + lamMax * (lamMax + eps) * t ^ 2 =
          m0sq - g ^ 2 * lamMax / (lamMax + eps) := by
        simp only [t]; field_simp [hden.ne']; ring
      rw [hval] at hpos
      have h2 : g ^ 2 * lamMax < m0sq * (lamMax + eps) := (div_lt_iff₀ hden).mp (by linarith)
      have h3 : m0sq * (1 + eps / lamMax) = m0sq * (lamMax + eps) / lamMax := by
        field_simp [hlamMax_pos.ne']
      rw [h3]
      exact (lt_div_iff₀ hlamMax_pos).mpr h2
    · intro hlt eta L hne
      rw [coupledActionReal_complete_square_L m0sq g heps D eta L]
      set Ainv : Matrix (Fin M) (Fin M) ℝ :=
        ((divOpEps_isHermitian 1 eps D).eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) *
          Matrix.diagonal (fun j => ((divOpEps_isHermitian 1 eps D).eigenvalues j)⁻¹) *
          ((divOpEps_isHermitian 1 eps D).eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)ᵀ
      set Lstar : Fin M → ℝ := (-g) • (Ainv *ᵥ (Dᵀ *ᵥ eta))
      have hA_nonneg : ∀ w : Fin M → ℝ, 0 ≤ dotProduct w (divOpEps 1 eps D *ᵥ w) := fun w => by
        have hq : dotProduct w (divOpEps 1 eps D *ᵥ w) =
            dotProduct (D *ᵥ w) (D *ᵥ w) + eps * dotProduct w w := by
          simpa [divActionEps] using (divActionEps_eq_quad 1 eps D w).symm
        rw [hq]
        exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
          (mul_nonneg heps.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
      have hA_pos : ∀ w : Fin M → ℝ, w ≠ 0 → 0 < dotProduct w (divOpEps 1 eps D *ᵥ w) := fun w hw => by
        have hq : dotProduct w (divOpEps 1 eps D *ᵥ w) =
            dotProduct (D *ᵥ w) (D *ᵥ w) + eps * dotProduct w w := by
          simpa [divActionEps] using (divActionEps_eq_quad 1 eps D w).symm
        rw [hq]
        obtain ⟨j, hj⟩ : ∃ j : Fin M, w j ≠ 0 := by
          by_contra hall; push Not at hall; exact hw (funext hall)
        have hww : 0 < dotProduct w w :=
          lt_of_lt_of_le (mul_self_pos.mpr hj)
            (Finset.single_le_sum (fun i _ => mul_self_nonneg _) (Finset.mem_univ j))
        have hDw : 0 ≤ dotProduct (D *ᵥ w) (D *ᵥ w) :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        nlinarith
      let y : Fin N → ℝ := Uᵀ *ᵥ eta
      have heta_quad : dotProduct eta (effMatReal m0sq g eps D *ᵥ eta) =
          ∑ k : Fin N, (m0sq - g ^ 2 * (μ k / (μ k + eps))) * y k ^ 2 := by
        unfold effMatReal
        have h1 : dotProduct eta ((U * Matrix.diagonal
            (fun k => m0sq - g ^ 2 * (μ k / (μ k + eps))) * Uᵀ) *ᵥ eta) =
            dotProduct y (Matrix.diagonal
              (fun k => m0sq - g ^ 2 * (μ k / (μ k + eps))) *ᵥ y) := by
          simp only [y, ← Matrix.mulVec_mulVec]; rw [dotProduct_mulVec_transpose]
        rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal, sq]
        apply Finset.sum_congr rfl; intro k _; ring
      have heig_pos : ∀ k : Fin N, 0 < m0sq - g ^ 2 * (μ k / (μ k + eps)) := by
        intro k
        have hkle : μ k ≤ lamMax := Finset.le_sup' μ (Finset.mem_univ k)
        have hk0 : 0 ≤ μ k := hBnonneg k
        have hratio : μ k / (μ k + eps) ≤ lamMax / (lamMax + eps) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have hbound : g ^ 2 * (lamMax / (lamMax + eps)) < m0sq := by
          have h1 : g ^ 2 * lamMax < m0sq * (lamMax + eps) := by
            have hrew : m0sq * (1 + eps / lamMax) = m0sq * (lamMax + eps) / lamMax := by
              field_simp [hlamMax_pos.ne']
            rw [hrew] at hlt
            exact (lt_div_iff₀ hlamMax_pos).mp hlt
          rw [← mul_div_assoc]; exact (div_lt_iff₀ (by linarith)).mpr h1
        have hle2 := mul_le_mul_of_nonneg_left hratio (sq_nonneg g)
        linarith
      by_cases heta0 : eta = 0
      · have hLne : L ≠ 0 := hne.resolve_left (not_not.mpr heta0)
        have hLstar0 : Lstar = 0 := by simp [Lstar, heta0]
        rw [heta0, hLstar0, zero_dotProduct, mul_zero, zero_add, sub_zero]
        exact mul_pos (by norm_num) (hA_pos L hLne)
      · have hyne : y ≠ 0 := by
          intro hy0; apply heta0
          calc eta = (U * Uᵀ) *ᵥ eta := by rw [hUUt, Matrix.one_mulVec]
            _ = U *ᵥ y := by rw [← Matrix.mulVec_mulVec]
            _ = 0 := by rw [hy0, Matrix.mulVec_zero]
        obtain ⟨k0, hk0⟩ : ∃ k0 : Fin N, y k0 ≠ 0 := by
          by_contra hall; push Not at hall; exact hyne (funext hall)
        have heta_pos : 0 < dotProduct eta (effMatReal m0sq g eps D *ᵥ eta) := by
          rw [heta_quad]
          exact Finset.sum_pos' (fun k _ => mul_nonneg (heig_pos k).le (sq_nonneg _))
            ⟨k0, Finset.mem_univ k0, mul_pos (heig_pos k0) (sq_pos_of_ne_zero hk0)⟩
        have hL_nonneg := hA_nonneg (L - Lstar)
        nlinarith
  refine ⟨hlamMax_pos, hiff, ?_, ?_⟩
  · intro hcrit
    refine ⟨fun eps heps => (hiff eps heps).mpr ?_, ?_⟩
    · rw [hcrit]; have hpos : 0 < eps / lamMax := div_pos heps hlamMax_pos; nlinarith
    · have hval := htest 0 (-g / lamMax)
      have hzero : m0sq + 2 * g * lamMax * (-g / lamMax) +
          lamMax * (lamMax + 0) * (-g / lamMax) ^ 2 = 0 := by
        field_simp [hlamMax_pos.ne']; rw [← hcrit]; ring
      rw [hzero, mul_zero] at hval
      exact ⟨eMax, (-g / lamMax) • (Dᵀ *ᵥ eMax), Or.inl heMax_ne, hval⟩
  · intro hsup epsC
    have hepsC_pos : 0 < epsC := div_pos (mul_pos hlamMax_pos (by linarith)) hm0
    have hlamC_pos : 0 < lamMax + epsC := by linarith
    refine ⟨hepsC_pos, ?_, ?_⟩
    · let tC : ℝ := -g / (lamMax + epsC)
      have hval := htest epsC tC
      have hzero : m0sq + 2 * g * lamMax * tC + lamMax * (lamMax + epsC) * tC ^ 2 = 0 := by
        simp only [tC, epsC]; field_simp [hlamC_pos.ne', hm0.ne']; ring
      rw [hzero, mul_zero] at hval
      exact ⟨eMax, tC • (Dᵀ *ᵥ eMax), Or.inl heMax_ne, hval⟩
    · intro eps heps0 hepslt
      have hden : 0 < lamMax + eps := by linarith
      let t : ℝ := -g / (lamMax + eps)
      refine ⟨eMax, t • (Dᵀ *ᵥ eMax), ?_⟩
      rw [htest eps t]
      have hval : m0sq + 2 * g * lamMax * t + lamMax * (lamMax + eps) * t ^ 2 =
          (m0sq * (eps - epsC)) / (lamMax + eps) := by
        simp only [t, epsC]; field_simp [hden.ne', hm0.ne']; ring
      rw [hval]
      have hneg : m0sq * (eps - epsC) < 0 := mul_neg_of_pos_of_neg hm0 (by linarith)
      have hdiv : m0sq * (eps - epsC) / (lamMax + eps) < 0 := div_neg_of_neg_of_pos hneg hden
      linarith

/-- **Degenerate `N = 1` stability:** when `N = 1` and `im D = 1^⊥ = {0}`, `D = 0`, so
`coupledActionReal` is independent of `g` and strictly positive definite for **all** `g : ℝ`
whenever `m0sq > 0` and `eps > 0`. -/
theorem coupledActionReal_posDef_one {M : ℕ} {m0sq eps : ℝ} (hm0 : 0 < m0sq) (heps : 0 < eps)
    (g : ℝ) (D : Matrix (Fin 1) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin 1 → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin 1, q z = 0) :
    (D = 0) ∧
    (∀ (eta : Fin 1 → ℝ) (L : Fin M → ℝ),
      coupledActionReal m0sq g eps D eta L =
        (1 / 2 : ℝ) * m0sq * (eta 0) ^ 2 + (1 / 2 : ℝ) * eps * dotProduct L L) ∧
    (∀ (eta : Fin 1 → ℝ) (L : Fin M → ℝ),
      (eta ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D eta L) := by
  have hD0 : D = 0 := by
    ext i e
    have hsum : ∑ z : Fin 1, (D *ᵥ Pi.single e 1) z = 0 := (hIm_eq _).mp ⟨Pi.single e 1, rfl⟩
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hsum
  have hact : ∀ (eta : Fin 1 → ℝ) (L : Fin M → ℝ),
      coupledActionReal m0sq g eps D eta L =
        (1 / 2 : ℝ) * m0sq * (eta 0) ^ 2 + (1 / 2 : ℝ) * eps * dotProduct L L := fun eta L => by
    simp [coupledActionReal, hD0, dotProduct, sq]
  refine ⟨hD0, hact, fun eta L hne => ?_⟩
  rw [hact eta L]
  have h1 : 0 ≤ (1 / 2 : ℝ) * m0sq * (eta 0) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * eps * dotProduct L L :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  rcases hne with heta | hL
  · have h0 : eta 0 ≠ 0 := fun h => heta (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    have hp : 0 < (1 / 2 : ℝ) * m0sq * (eta 0) ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero h0)
    linarith
  · obtain ⟨j, hj⟩ : ∃ j : Fin M, L j ≠ 0 := by
      by_contra hall; push Not at hall; exact hL (funext hall)
    have hLL : 0 < dotProduct L L :=
      lt_of_lt_of_le (mul_self_pos.mpr hj)
        (Finset.single_le_sum (fun i _ => mul_self_nonneg _) (Finset.mem_univ j))
    have hp : 0 < (1 / 2 : ℝ) * eps * dotProduct L L := mul_pos (by positivity) hLL
    linarith

/-! ============================================================================
## Section 2: Exact Coupled Correlators via Joint Product-Measure Integrals
============================================================================ -/

/-- Joint product-measure partition function `Z_ε = ∫_{(η, L)} exp(-S_ε(η, L))`. -/
def coupledRealZ {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ∫ p : (Fin N → ℝ) × (Fin M → ℝ), Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)

/-- Joint product-measure `q`-`q` correlator `⟨(D L)_x (D L)_y⟩_ε` under `coupledActionReal`. -/
def coupledRealCorrQQ {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (x y : Fin N) : ℝ :=
  (∫ p : (Fin N → ℝ) × (Fin M → ℝ),
      (D *ᵥ p.2) x * (D *ᵥ p.2) y * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) /
    coupledRealZ m0sq g eps D

/-- Joint product-measure `η`-`q` correlator `⟨η_x (D L)_y⟩_ε` under `coupledActionReal`. -/
def coupledRealCorrEtaQ {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (x y : Fin N) : ℝ :=
  (∫ p : (Fin N → ℝ) × (Fin M → ℝ),
      p.1 x * (D *ᵥ p.2) y * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) /
    coupledRealZ m0sq g eps D

/-- Joint product-measure `η`-`η` correlator `⟨η_x η_y⟩_ε` under `coupledActionReal`. -/
def coupledRealCorrEtaEta {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (x y : Fin N) : ℝ :=
  (∫ p : (Fin N → ℝ) × (Fin M → ℝ),
      p.1 x * p.1 y * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) /
    coupledRealZ m0sq g eps D

/-- Joint product-measure partition function `Z^I_ε = ∫_{(η, L)} cexp(-S^I_ε(η, L))`. -/
def coupledImagZ {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) : ℂ :=
  ∫ p : (Fin N → ℝ) × (Fin M → ℝ), Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)

/-- Joint product-measure `q`-`q` correlator `⟨(D L)_x (D L)_y⟩^I_ε` under `coupledActionImag`. -/
def coupledImagCorrQQ {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (x y : Fin N) : ℂ :=
  (∫ p : (Fin N → ℝ) × (Fin M → ℝ),
      ((D *ᵥ p.2) x : ℂ) * ((D *ᵥ p.2) y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) /
    coupledImagZ m0sq g eps D

/-- Joint product-measure `η`-`q` correlator `⟨η_x (D L)_y⟩^I_ε` under `coupledActionImag`. -/
def coupledImagCorrEtaQ {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (x y : Fin N) : ℂ :=
  (∫ p : (Fin N → ℝ) × (Fin M → ℝ),
      (p.1 x : ℂ) * ((D *ᵥ p.2) y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) /
    coupledImagZ m0sq g eps D

/-- Joint product-measure `η`-`η` correlator `⟨η_x η_y⟩^I_ε` under `coupledActionImag`. -/
def coupledImagCorrEtaEta {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (x y : Fin N) : ℂ :=
  (∫ p : (Fin N → ℝ) × (Fin M → ℝ),
      (p.1 x : ℂ) * (p.1 y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) /
    coupledImagZ m0sq g eps D

/-- Completing the square in `η` for `coupledActionReal` (`m0sq ≠ 0`). -/
lemma coupledActionReal_shift_eta {N M : ℕ} {m0sq : ℝ} (hm0 : m0sq ≠ 0) (g eps : ℝ)
    (D : Matrix (Fin N) (Fin M) ℝ) (u : Fin N → ℝ) (L : Fin M → ℝ) :
    coupledActionReal m0sq g eps D (u - (g / m0sq) • (D *ᵥ L)) L =
      (1 / 2 : ℝ) * m0sq * dotProduct u u +
      dotProduct L (marginalLOp (1 - g ^ 2 / m0sq) eps D *ᵥ L) := by
  rw [marginalLOp_quad]
  simp only [coupledActionReal, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [dotProduct_comm (D *ᵥ L) u]
  field_simp [hm0]; ring

/-- Direct strict positive definiteness of `coupledActionReal` whenever `g² ≤ m0sq`, `m0sq > 0`,
`eps > 0` (no condition on `N` or `D`). -/
lemma coupledActionReal_posDef_of_le {N M : ℕ} {m0sq g eps : ℝ} (hm0 : 0 < m0sq) (heps : 0 < eps)
    (hle : g ^ 2 ≤ m0sq) (D : Matrix (Fin N) (Fin M) ℝ) :
    ∀ (eta : Fin N → ℝ) (L : Fin M → ℝ),
      (eta ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D eta L := by
  intro eta L hne
  have hc : 0 ≤ 1 - g ^ 2 / m0sq := by
    have : g ^ 2 / m0sq ≤ 1 := (div_le_one hm0).mpr hle
    linarith
  have hshift : coupledActionReal m0sq g eps D eta L =
      (1 / 2 : ℝ) * m0sq * dotProduct (eta + (g / m0sq) • (D *ᵥ L)) (eta + (g / m0sq) • (D *ᵥ L)) +
      dotProduct L (marginalLOp (1 - g ^ 2 / m0sq) eps D *ᵥ L) := by
    simpa only [add_sub_cancel_right] using
      coupledActionReal_shift_eta hm0.ne' g eps D (eta + (g / m0sq) • (D *ᵥ L)) L
  rw [hshift, marginalLOp_quad]
  have h1 : 0 ≤ (1 / 2 : ℝ) * m0sq *
      dotProduct (eta + (g / m0sq) • (D *ᵥ L)) (eta + (g / m0sq) • (D *ᵥ L)) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * (1 - g ^ 2 / m0sq) * dotProduct (D *ᵥ L) (D *ᵥ L) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have h3 : 0 ≤ (1 / 2 : ℝ) * eps * dotProduct L L :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  by_cases hL0 : L = 0
  · have heta_ne : eta ≠ 0 := hne.resolve_right (not_not.mpr hL0)
    obtain ⟨i, hi⟩ : ∃ i : Fin N, eta i ≠ 0 := by
      by_contra hall; push Not at hall; exact heta_ne (funext hall)
    have hpos : 0 < dotProduct (eta + (g / m0sq) • (D *ᵥ L)) (eta + (g / m0sq) • (D *ᵥ L)) := by
      simp only [hL0, Matrix.mulVec_zero, smul_zero, add_zero]
      exact lt_of_lt_of_le (mul_self_pos.mpr hi)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))
    nlinarith
  · obtain ⟨j, hj⟩ : ∃ j : Fin M, L j ≠ 0 := by
      by_contra hall; push Not at hall; exact hL0 (funext hall)
    have hLL : 0 < dotProduct L L :=
      lt_of_lt_of_le (mul_self_pos.mpr hj)
        (Finset.single_le_sum (fun i _ => mul_self_nonneg _) (Finset.mem_univ j))
    nlinarith

lemma marginalLOp_eigenvalues_pos_of_posDef {N M : ℕ} {c_eff eps : ℝ}
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hpd : ∀ L : Fin M → ℝ, L ≠ 0 → 0 < dotProduct L (marginalLOp c_eff eps D *ᵥ L)) :
    ∀ j : Fin M, 0 < (marginalLOp_isHermitian c_eff eps D).eigenvalues j := by
  intro j
  have hC := marginalLOp_isHermitian c_eff eps D
  set v : Fin M → ℝ := ⇑(hC.eigenvectorBasis j)
  have hv_norm : dotProduct v v = 1 := by
    have h1 := hC.eigenvectorBasis.orthonormal.1 j
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (fun r => r ^ 2) h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
    simpa [dotProduct, v, sq, Real.norm_eq_abs, sq_abs] using hsq
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hv_norm; norm_num at hv_norm
  have hev : hC.eigenvalues j = dotProduct v (marginalLOp c_eff eps D *ᵥ v) := by
    simpa [v] using hC.eigenvalues_eq j
  rw [hev]
  exact hpd v hv_ne

lemma marginalLOp_posDef_of_coupledReal_posDef {N M : ℕ} {m0sq g eps : ℝ} (hm0 : 0 < m0sq)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hpd : ∀ (eta : Fin N → ℝ) (L : Fin M → ℝ),
      (eta ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D eta L) :
    ∀ L : Fin M → ℝ, L ≠ 0 → 0 < dotProduct L (marginalLOp (1 - g ^ 2 / m0sq) eps D *ᵥ L) := by
  intro L hL
  have h := hpd (0 - (g / m0sq) • (D *ᵥ L)) L (Or.inr hL)
  rw [coupledActionReal_shift_eta hm0.ne' g eps D 0 L, zero_dotProduct, mul_zero, zero_add] at h
  exact h

lemma coupledReal_denom_pos_of_posDef {N M : ℕ} {m0sq g eps : ℝ} (_hm0 : 0 < m0sq) (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hpd : ∀ (eta : Fin N → ℝ) (L : Fin M → ℝ),
      (eta ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D eta L)
    (k : Fin N) :
    0 < (m0sq - g ^ 2) * (cellOp_isHermitian 1 D).eigenvalues k + m0sq * eps := by
  set μ := (cellOp_isHermitian 1 D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self (cellOp_isHermitian 1 D).eigenvectorUnitary
  have hBspec : D * Dᵀ = U * Matrix.diagonal μ * Uᵀ := by
    have hs := (cellOp_isHermitian 1 D).spectral_theorem
    simpa [cellOp, μ, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hs
  let ek : Fin N → ℝ := U *ᵥ Pi.single k 1
  have hek_norm : dotProduct ek ek = 1 := by
    have h1 : dotProduct (U *ᵥ Pi.single k 1) (U *ᵥ Pi.single k 1) =
        dotProduct (Pi.single k (1 : ℝ)) ((Uᵀ * U) *ᵥ Pi.single k 1) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, dotProduct_comm]
    rw [h1, hUtU, Matrix.one_mulVec]; simp [dotProduct, Pi.single_apply]
  have hek_ne : ek ≠ 0 := by
    intro h0; rw [h0, zero_dotProduct] at hek_norm; norm_num at hek_norm
  have hBek : (D * Dᵀ) *ᵥ ek = μ k • ek := by
    change (D * Dᵀ) *ᵥ (U *ᵥ Pi.single k 1) = μ k • (U *ᵥ Pi.single k 1)
    rw [hBspec, diag_conj_mulVec_basis hUtU μ k]
  have hDt_sq : dotProduct (Dᵀ *ᵥ ek) (Dᵀ *ᵥ ek) = μ k := by
    have h1 : dotProduct (Dᵀ *ᵥ ek) (Dᵀ *ᵥ ek) = dotProduct ek ((D * Dᵀ) *ᵥ ek) := by
      symm; rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
    rw [h1, hBek, dotProduct_smul, smul_eq_mul, hek_norm, mul_one]
  have hk_nonneg : 0 ≤ μ k := cellOp_eigenvalues_nonneg zero_le_one D k
  have hden : 0 < μ k + eps := by linarith
  let t : ℝ := -g / (μ k + eps)
  have hpos := hpd ek (t • (Dᵀ *ᵥ ek)) (Or.inl hek_ne)
  have hDL : D *ᵥ (t • (Dᵀ *ᵥ ek)) = (t * μ k) • ek := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBek, smul_smul]
  simp only [coupledActionReal, hDL, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hek_norm, hDt_sq] at hpos
  have hval : (1 / 2 : ℝ) * m0sq * 1 + (1 / 2 : ℝ) * (t * μ k * (t * μ k * 1)) +
      g * (t * μ k * 1) + (1 / 2 : ℝ) * eps * (t * (t * μ k)) =
      ((m0sq - g ^ 2) * μ k + m0sq * eps) / (2 * (μ k + eps)) := by
    simp only [t]; field_simp [hden.ne']; ring
  rw [hval] at hpos
  exact (div_pos_iff_of_pos_right (by linarith)).mp hpos

/-- Joint integrability of `1`, `(D L)_x (D L)_y`, `η_x (D L)_y`, and `η_x η_y` against
`exp(-coupledActionReal m0sq g eps D η L)` when `m0sq > 0` and `marginalLOp (1 - g²/m0sq) eps D`
is positive definite (valid for BOTH `eps > 0` and `eps = 0`). -/
lemma integrable_coupledReal_moments {N M : ℕ} {m0sq g eps : ℝ} (hm0 : 0 < m0sq)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hCpos : ∀ j : Fin M, 0 < (marginalLOp_isHermitian (1 - g ^ 2 / m0sq) eps D).eigenvalues j)
    (x y : Fin N) :
    Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) ∧
    Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      (D *ᵥ p.2) x * (D *ᵥ p.2) y * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) ∧
    Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      p.1 x * (D *ᵥ p.2) y * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) ∧
    Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      p.1 x * p.1 y * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) := by
  set C := marginalLOp (1 - g ^ 2 / m0sq) eps D
  have hC := marginalLOp_isHermitian (1 - g ^ 2 / m0sq) eps D
  let lam0 : Fin N → ℝ := fun _ => m0sq / 2
  have hlam0 : ∀ i : Fin N, 0 < lam0 i := fun _ => half_pos hm0
  have hI0_u : Integrable (fun u : Fin N → ℝ => Real.exp (-∑ i, lam0 i * u i ^ 2)) :=
    integrable_diag_gaussian_zero hlam0
  have hI1_u : ∀ i : Fin N,
      Integrable (fun u : Fin N → ℝ => |u i| * Real.exp (-∑ k, lam0 k * u k ^ 2)) := fun i => by
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      (integrable_diag_gaussian_one hlam0 i).norm
  have hI2_u : ∀ i : Fin N,
      Integrable (fun u : Fin N → ℝ => u i ^ 2 * Real.exp (-∑ k, lam0 k * u k ^ 2)) := fun i => by
    simpa [sq] using integrable_diag_gaussian_two hlam0 i i
  have hI0_L : Integrable (fun L : Fin M → ℝ => Real.exp (-dotProduct L (C *ᵥ L))) :=
    integrable_exp_neg_quad_posDef hC hCpos
  have hI2_L : ∀ z : Fin N,
      Integrable (fun L : Fin M → ℝ => (D *ᵥ L) z ^ 2 * Real.exp (-dotProduct L (C *ᵥ L))) :=
    fun z => by
      have h := integrable_mulVec_pair_posDef hC hCpos D z z
      simp_rw [sq]; exact h
  have hI1_L : ∀ z : Fin N,
      Integrable (fun L : Fin M → ℝ => |(D *ᵥ L) z| * Real.exp (-dotProduct L (C *ᵥ L))) := fun z => by
    refine (hI0_L.add (hI2_L z)).mono'
      (((continuous_mulVec_apply D z).abs).mul
        (Real.continuous_exp.comp (continuous_quad_form C).neg)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun L => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    have h1 : |(D *ᵥ L) z| ≤ 1 + (D *ᵥ L) z ^ 2 := by nlinarith [sq_abs ((D *ᵥ L) z)]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-dotProduct L (C *ᵥ L))).le
    dsimp only [Pi.add_apply]; linarith
  have hnorm_pair : Integrable (fun L : Fin M → ℝ =>
      ‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-dotProduct L (C *ᵥ L))) := by
    simpa [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] using
      (integrable_mulVec_pair_posDef hC hCpos D x y).norm
  have hquad_u : ∀ u : Fin N → ℝ, (1 / 2 : ℝ) * m0sq * dotProduct u u = ∑ k : Fin N, lam0 k * u k ^ 2 := by
    intro u; simp only [lam0, dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  have hshift_exp : ∀ (u : Fin N → ℝ) (L : Fin M → ℝ),
      Real.exp (-coupledActionReal m0sq g eps D (u - (g / m0sq) • (D *ᵥ L)) L) =
        Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)) := by
    intro u L
    rw [coupledActionReal_shift_eta hm0.ne' g eps D u L, hquad_u u, neg_add, Real.exp_add]
  have hcont_act : Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      coupledActionReal m0sq g eps D p.1 p.2) := by
    unfold coupledActionReal dotProduct Matrix.mulVec; fun_prop
  have hmk : ∀ (G : (Fin N → ℝ) → (Fin M → ℝ) → ℝ),
      Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) => G p.1 p.2) →
      (∀ L : Fin M → ℝ, Integrable (fun u : Fin N → ℝ =>
        ‖G (u - (g / m0sq) • (D *ᵥ L)) L‖ *
          Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)))) →
      Integrable (fun L : Fin M → ℝ => ∫ u : Fin N → ℝ,
        ‖G (u - (g / m0sq) • (D *ᵥ L)) L‖ *
          Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) →
      Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
        G p.1 p.2 * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) := by
    intro G hG hslice houter
    have hcont_f : Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
        G p.1 p.2 * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) :=
      hG.mul (Real.continuous_exp.comp hcont_act.neg)
    have hvol : (volume : Measure ((Fin N → ℝ) × (Fin M → ℝ))) = volume.prod volume := rfl
    rw [hvol, MeasureTheory.integrable_prod_iff' hcont_f.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun L => ?_
      have hmap : Continuous (fun u : Fin N → ℝ => (u - (g / m0sq) • (D *ᵥ L), L)) :=
        (continuous_id.sub continuous_const).prodMk continuous_const
      have h1 : Integrable (fun u : Fin N → ℝ =>
          G (u - (g / m0sq) • (D *ᵥ L)) L *
            Real.exp (-coupledActionReal m0sq g eps D (u - (g / m0sq) • (D *ᵥ L)) L)) := by
        refine (hslice L).mono'
          ((hG.comp hmap).mul (Real.continuous_exp.comp (hcont_act.comp hmap).neg)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => ?_)
        rw [hshift_exp u L, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
      exact by simpa [add_sub_cancel_right] using h1.comp_add_right ((g / m0sq) • (D *ᵥ L))
    · refine houter.congr (Filter.Eventually.of_forall fun L => ?_)
      symm; dsimp only
      rw [← MeasureTheory.integral_sub_right_eq_self (g := (g / m0sq) • (D *ᵥ L))]
      congr 1; funext u
      rw [hshift_exp u L, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hmk (fun _ _ => (1 : ℝ)) continuous_const
      (fun L => by simpa using (hI0_u.mul_const (Real.exp (-dotProduct L (C *ᵥ L)))))
      (by
        have hrew : (fun L : Fin M → ℝ => ∫ u : Fin N → ℝ,
            ‖(1 : ℝ)‖ * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) =
            fun L => (∫ u : Fin N → ℝ, Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
              Real.exp (-dotProduct L (C *ᵥ L)) := by
          funext L; simp [integral_mul_const]
        rw [hrew]; exact hI0_L.const_mul _)
  · refine hmk (fun _ L => (D *ᵥ L) x * (D *ᵥ L) y) (by unfold Matrix.mulVec dotProduct; fun_prop)
      (fun L => by
        have hrew : (fun u : Fin N → ℝ =>
            ‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
              Real.exp (-dotProduct L (C *ᵥ L))) =
            fun u => (‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-dotProduct L (C *ᵥ L))) *
              Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) := by funext u; ring
        rw [hrew]; exact hI0_u.const_mul _)
      ?_
    have hrew : (fun L : Fin M → ℝ => ∫ u : Fin N → ℝ,
        ‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
          Real.exp (-dotProduct L (C *ᵥ L))) =
        fun L => (∫ u : Fin N → ℝ, Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
          (‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-dotProduct L (C *ᵥ L))) := by
      funext L
      have h1 : (fun u : Fin N → ℝ =>
          ‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
            Real.exp (-dotProduct L (C *ᵥ L))) =
          fun u => (‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-dotProduct L (C *ᵥ L))) *
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) := by funext u; ring
      rw [h1, integral_const_mul]; ring
    rw [hrew]
    exact hnorm_pair.const_mul _
  · refine hmk (fun eta L => eta x * (D *ᵥ L) y) (by unfold Matrix.mulVec dotProduct; fun_prop)
      (fun L => ?_) ?_
    · have hdom : Integrable (fun u : Fin N → ℝ =>
          ((|u x| * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
              (|(D *ᵥ L) y| * Real.exp (-dotProduct L (C *ᵥ L))) +
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
              (|g / m0sq| * |(D *ᵥ L) x| * |(D *ᵥ L) y| * Real.exp (-dotProduct L (C *ᵥ L))))) :=
        ((hI1_u x).mul_const _).add (hI0_u.mul_const _)
      refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (by positivity), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have htri : |u x - (g / m0sq) * (D *ᵥ L) x| ≤ |u x| + |g / m0sq| * |(D *ᵥ L) x| := by
        simpa [abs_mul] using abs_sub (u x) ((g / m0sq) * (D *ᵥ L) x)
      have h1 := mul_le_mul_of_nonneg_right htri (by positivity :
        0 ≤ |(D *ᵥ L) y| * Real.exp (-∑ k, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)))
      simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using by linarith
    · have hdom : Integrable (fun L : Fin M → ℝ =>
          (∫ u : Fin N → ℝ, |u x| * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
            (|(D *ᵥ L) y| * Real.exp (-dotProduct L (C *ᵥ L))) +
          (∫ u : Fin N → ℝ, Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
            (|g / m0sq| * (‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-dotProduct L (C *ᵥ L))))) :=
        ((hI1_L y).const_mul _).add ((hnorm_pair.const_mul _).const_mul _)
      have hcont_prod1 : Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
          ‖(p.1 - (g / m0sq) • (D *ᵥ p.2)) x * (D *ᵥ p.2) y‖ *
            Real.exp (-∑ k : Fin N, lam0 k * p.1 k ^ 2) * Real.exp (-dotProduct p.2 (C *ᵥ p.2))) := by
        unfold Matrix.mulVec dotProduct; fun_prop
      refine hdom.mono' hcont_prod1.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun L => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
      have hbound_u : ∀ u : Fin N → ℝ,
          ‖(u - (g / m0sq) • (D *ᵥ L)) x * (D *ᵥ L) y‖ *
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)) ≤
          (|u x| * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
            (|(D *ᵥ L) y| * Real.exp (-dotProduct L (C *ᵥ L))) +
          Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
            (|g / m0sq| * (‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-dotProduct L (C *ᵥ L)))) := by
        intro u
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have htri : |u x - (g / m0sq) * (D *ᵥ L) x| ≤ |u x| + |g / m0sq| * |(D *ᵥ L) x| := by
          simpa [abs_mul] using abs_sub (u x) ((g / m0sq) * (D *ᵥ L) x)
        have h1 := mul_le_mul_of_nonneg_right htri (by positivity :
          0 ≤ |(D *ᵥ L) y| * Real.exp (-∑ k, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)))
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using by linarith
      have hint_dom : Integrable (fun u : Fin N → ℝ =>
          (|u x| * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
            (|(D *ᵥ L) y| * Real.exp (-dotProduct L (C *ᵥ L))) +
          Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
            (|g / m0sq| * (‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-dotProduct L (C *ᵥ L))))) :=
        ((hI1_u x).mul_const _).add (hI0_u.mul_const _)
      have hint_lhs : Integrable (fun u : Fin N → ℝ =>
          ‖(u - (g / m0sq) • (D *ᵥ L)) x * (D *ᵥ L) y‖ *
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) :=
        hint_dom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_of_nonneg (by positivity)]; exact hbound_u u)
      calc ∫ u : Fin N → ℝ,
            ‖(u - (g / m0sq) • (D *ᵥ L)) x * (D *ᵥ L) y‖ *
              Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))
          ≤ ∫ u : Fin N → ℝ,
              ((|u x| * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
                (|(D *ᵥ L) y| * Real.exp (-dotProduct L (C *ᵥ L))) +
              Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
                (|g / m0sq| * (‖(D *ᵥ L) x * (D *ᵥ L) y‖ * Real.exp (-dotProduct L (C *ᵥ L))))) :=
            integral_mono hint_lhs hint_dom hbound_u
        _ = _ := by
            rw [integral_add ((hI1_u x).mul_const _) (hI0_u.mul_const _),
              integral_mul_const, integral_mul_const]
  · refine hmk (fun eta _ => eta x * eta y) (by fun_prop) (fun L => ?_) ?_
    · have hbound_u : ∀ u : Fin N → ℝ,
          ‖(u - (g / m0sq) • (D *ᵥ L)) x * (u - (g / m0sq) • (D *ᵥ L)) y‖ *
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)) ≤
          ((u x ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L)) +
            (u y ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L))) +
          Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
            ((g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 + (D *ᵥ L) y ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) := by
        intro u
        rw [Real.norm_eq_abs]
        have h1 : |(u x - (g / m0sq) * (D *ᵥ L) x) * (u y - (g / m0sq) * (D *ᵥ L) y)| ≤
            u x ^ 2 + u y ^ 2 + (g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 + (D *ᵥ L) y ^ 2) := by
          have ha : |u x - (g / m0sq) * (D *ᵥ L) x| * |u y - (g / m0sq) * (D *ᵥ L) y| ≤
              (1 / 2 : ℝ) * ((u x - (g / m0sq) * (D *ᵥ L) x) ^ 2 +
                (u y - (g / m0sq) * (D *ᵥ L) y) ^ 2) := by
            nlinarith [sq_nonneg (|u x - (g / m0sq) * (D *ᵥ L) x| - |u y - (g / m0sq) * (D *ᵥ L) y|),
              sq_abs (u x - (g / m0sq) * (D *ᵥ L) x), sq_abs (u y - (g / m0sq) * (D *ᵥ L) y)]
          have hb : (u x - (g / m0sq) * (D *ᵥ L) x) ^ 2 ≤
              2 * u x ^ 2 + 2 * (g / m0sq) ^ 2 * (D *ᵥ L) x ^ 2 := by
            nlinarith [sq_nonneg (u x + (g / m0sq) * (D *ᵥ L) x)]
          have hc : (u y - (g / m0sq) * (D *ᵥ L) y) ^ 2 ≤
              2 * u y ^ 2 + 2 * (g / m0sq) ^ 2 * (D *ᵥ L) y ^ 2 := by
            nlinarith [sq_nonneg (u y + (g / m0sq) * (D *ᵥ L) y)]
          rw [abs_mul]; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity :
          0 ≤ Real.exp (-∑ k, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)))
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith [show |(u x - g / m0sq * (D *ᵥ L) x) * (u y - g / m0sq * (D *ᵥ L) y)| *
              Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)) =
              |(u x - g / m0sq * (D *ᵥ L) x) * (u y - g / m0sq * (D *ᵥ L) y)| *
                (Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) by ring,
          show (u x ^ 2 + u y ^ 2 + (g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 + (D *ᵥ L) y ^ 2)) *
              (Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) =
              ((u x ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L)) +
                (u y ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L))) +
              Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
                ((g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 + (D *ᵥ L) y ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) by ring]
      have hdom : Integrable (fun u : Fin N → ℝ =>
          ((u x ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L)) +
            (u y ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L))) +
          Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
            ((g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 + (D *ᵥ L) y ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)))) :=
        (((hI2_u x).mul_const _).add ((hI2_u y).mul_const _)).add (hI0_u.mul_const _)
      exact hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hbound_u u)
    · have hdom : Integrable (fun L : Fin M → ℝ =>
          ((∫ u : Fin N → ℝ, u x ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
              Real.exp (-dotProduct L (C *ᵥ L)) +
            (∫ u : Fin N → ℝ, u y ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
              Real.exp (-dotProduct L (C *ᵥ L))) +
          (∫ u : Fin N → ℝ, Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) *
            ((g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 * Real.exp (-dotProduct L (C *ᵥ L)) +
              (D *ᵥ L) y ^ 2 * Real.exp (-dotProduct L (C *ᵥ L))))) :=
        ((hI0_L.const_mul _).add (hI0_L.const_mul _)).add
          ((((hI2_L x).add (hI2_L y)).const_mul _).const_mul _)
      have hcont_prod2 : Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
          ‖(p.1 - (g / m0sq) • (D *ᵥ p.2)) x * (p.1 - (g / m0sq) • (D *ᵥ p.2)) y‖ *
            Real.exp (-∑ k : Fin N, lam0 k * p.1 k ^ 2) * Real.exp (-dotProduct p.2 (C *ᵥ p.2))) := by
        unfold Matrix.mulVec dotProduct; fun_prop
      refine hdom.mono' hcont_prod2.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun L => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
      have hbound_u : ∀ u : Fin N → ℝ,
          ‖(u - (g / m0sq) • (D *ᵥ L)) x * (u - (g / m0sq) • (D *ᵥ L)) y‖ *
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)) ≤
          ((u x ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L)) +
            (u y ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L))) +
          Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
            ((g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 * Real.exp (-dotProduct L (C *ᵥ L)) +
              (D *ᵥ L) y ^ 2 * Real.exp (-dotProduct L (C *ᵥ L)))) := by
        intro u
        rw [Real.norm_eq_abs]
        have h1 : |(u x - (g / m0sq) * (D *ᵥ L) x) * (u y - (g / m0sq) * (D *ᵥ L) y)| ≤
            u x ^ 2 + u y ^ 2 + (g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 + (D *ᵥ L) y ^ 2) := by
          have ha : |u x - (g / m0sq) * (D *ᵥ L) x| * |u y - (g / m0sq) * (D *ᵥ L) y| ≤
              (1 / 2 : ℝ) * ((u x - (g / m0sq) * (D *ᵥ L) x) ^ 2 +
                (u y - (g / m0sq) * (D *ᵥ L) y) ^ 2) := by
            nlinarith [sq_nonneg (|u x - (g / m0sq) * (D *ᵥ L) x| - |u y - (g / m0sq) * (D *ᵥ L) y|),
              sq_abs (u x - (g / m0sq) * (D *ᵥ L) x), sq_abs (u y - (g / m0sq) * (D *ᵥ L) y)]
          have hb : (u x - (g / m0sq) * (D *ᵥ L) x) ^ 2 ≤
              2 * u x ^ 2 + 2 * (g / m0sq) ^ 2 * (D *ᵥ L) x ^ 2 := by
            nlinarith [sq_nonneg (u x + (g / m0sq) * (D *ᵥ L) x)]
          have hc : (u y - (g / m0sq) * (D *ᵥ L) y) ^ 2 ≤
              2 * u y ^ 2 + 2 * (g / m0sq) ^ 2 * (D *ᵥ L) y ^ 2 := by
            nlinarith [sq_nonneg (u y + (g / m0sq) * (D *ᵥ L) y)]
          rw [abs_mul]; linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity :
          0 ≤ Real.exp (-∑ k, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)))
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith [show |(u x - g / m0sq * (D *ᵥ L) x) * (u y - g / m0sq * (D *ᵥ L) y)| *
              Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)) =
              |(u x - g / m0sq * (D *ᵥ L) x) * (u y - g / m0sq * (D *ᵥ L) y)| *
                (Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) by ring,
          show (u x ^ 2 + u y ^ 2 + (g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 + (D *ᵥ L) y ^ 2)) *
              (Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) =
              ((u x ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L)) +
                (u y ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L))) +
              Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
                ((g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 * Real.exp (-dotProduct L (C *ᵥ L)) +
                  (D *ᵥ L) y ^ 2 * Real.exp (-dotProduct L (C *ᵥ L)))) by ring]
      have hxy_u : Integrable (fun u : Fin N → ℝ =>
          (u x ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L)) +
            (u y ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L))) :=
        ((hI2_u x).mul_const _).add ((hI2_u y).mul_const _)
      have hint_dom : Integrable (fun u : Fin N → ℝ =>
          ((u x ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L)) +
            (u y ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L))) +
          Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
            ((g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 * Real.exp (-dotProduct L (C *ᵥ L)) +
              (D *ᵥ L) y ^ 2 * Real.exp (-dotProduct L (C *ᵥ L))))) :=
        hxy_u.add (hI0_u.mul_const _)
      have hint_lhs : Integrable (fun u : Fin N → ℝ =>
          ‖(u - (g / m0sq) • (D *ᵥ L)) x * (u - (g / m0sq) • (D *ᵥ L)) y‖ *
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))) :=
        hint_dom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_of_nonneg (by positivity)]; exact hbound_u u)
      calc ∫ u : Fin N → ℝ,
            ‖(u - (g / m0sq) • (D *ᵥ L)) x * (u - (g / m0sq) • (D *ᵥ L)) y‖ *
              Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L))
          ≤ ∫ u : Fin N → ℝ,
              (((u x ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L)) +
                (u y ^ 2 * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) * Real.exp (-dotProduct L (C *ᵥ L))) +
              Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) *
                ((g / m0sq) ^ 2 * ((D *ᵥ L) x ^ 2 * Real.exp (-dotProduct L (C *ᵥ L)) +
                  (D *ᵥ L) y ^ 2 * Real.exp (-dotProduct L (C *ᵥ L))))) :=
            integral_mono hint_lhs hint_dom hbound_u
        _ = _ := by
            rw [integral_add hxy_u (hI0_u.mul_const _),
              integral_add ((hI2_u x).mul_const _) ((hI2_u y).mul_const _),
              integral_mul_const, integral_mul_const, integral_mul_const]

/-- Shared `η`-integration reduction for `coupledActionReal` (works for BOTH `eps > 0` and
`eps = 0` whenever `m0sq > 0` and `C = marginalLOp (1 - g²/m0sq) eps D` is positive definite). -/
lemma coupledReal_moments_from_L_marginal {N M : ℕ} {m0sq g eps : ℝ} (hm0 : 0 < m0sq)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hCpos : ∀ j : Fin M, 0 < (marginalLOp_isHermitian (1 - g ^ 2 / m0sq) eps D).eigenvalues j)
    (x y : Fin N) :
    let C := marginalLOp (1 - g ^ 2 / m0sq) eps D
    0 < coupledRealZ m0sq g eps D ∧
    coupledRealCorrQQ m0sq g eps D x y =
      (∫ L : Fin M → ℝ, (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) /
        (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (C *ᵥ L))) ∧
    coupledRealCorrEtaQ m0sq g eps D x y =
      -(g / m0sq) * coupledRealCorrQQ m0sq g eps D x y ∧
    coupledRealCorrEtaEta m0sq g eps D x y =
      (if x = y then 1 / m0sq else 0) +
        (g ^ 2 / m0sq ^ 2) * coupledRealCorrQQ m0sq g eps D x y := by
  intro C
  have hC := marginalLOp_isHermitian (1 - g ^ 2 / m0sq) eps D
  obtain ⟨_, hZL_pos, _, _, _, _⟩ := gaussian_moments_posDef hC hCpos
  obtain ⟨hI0, hIqq, hIeq, hIee⟩ := integrable_coupledReal_moments hm0 D hCpos x y
  let lam0 : Fin N → ℝ := fun _ => m0sq / 2
  have hlam0 : ∀ i : Fin N, 0 < lam0 i := fun _ => half_pos hm0
  let Zu : ℝ := ∏ _ : Fin N, Real.sqrt (Real.pi / (m0sq / 2))
  have hZu_pos : 0 < Zu :=
    Finset.prod_pos fun _ _ => Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos hm0))
  have hZu_eq : ∫ u : Fin N → ℝ, Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) = Zu :=
    integral_diag_gaussian_Z hlam0
  have hquad_u : ∀ u : Fin N → ℝ,
      (1 / 2 : ℝ) * m0sq * dotProduct u u = ∑ k : Fin N, lam0 k * u k ^ 2 := by
    intro u; simp only [lam0, dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
  have hshift_exp : ∀ (u : Fin N → ℝ) (L : Fin M → ℝ),
      Real.exp (-coupledActionReal m0sq g eps D (u - (g / m0sq) • (D *ᵥ L)) L) =
        Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) * Real.exp (-dotProduct L (C *ᵥ L)) := by
    intro u L
    rw [coupledActionReal_shift_eta hm0.ne' g eps D u L, hquad_u u, neg_add, Real.exp_add]
  have hZ : coupledRealZ m0sq g eps D =
      Zu * ∫ L : Fin M → ℝ, Real.exp (-dotProduct L (C *ᵥ L)) := by
    unfold coupledRealZ
    rw [integral_prod_symm_vol hI0]
    have hslice : ∀ L : Fin M → ℝ,
        (∫ eta : Fin N → ℝ, Real.exp (-coupledActionReal m0sq g eps D eta L)) =
        Zu * Real.exp (-dotProduct L (C *ᵥ L)) := fun L => by
      rw [← MeasureTheory.integral_sub_right_eq_self (g := (g / m0sq) • (D *ᵥ L))]
      simp_rw [hshift_exp, integral_mul_const, hZu_eq]
    simp_rw [hslice, integral_const_mul]
  have hZpos : 0 < coupledRealZ m0sq g eps D := by rw [hZ]; exact mul_pos hZu_pos hZL_pos
  have hQQ : coupledRealCorrQQ m0sq g eps D x y =
      (∫ L : Fin M → ℝ, (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) /
        (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (C *ᵥ L))) := by
    unfold coupledRealCorrQQ
    rw [integral_prod_symm_vol hIqq, hZ]
    have hslice : ∀ L : Fin M → ℝ,
        (∫ eta : Fin N → ℝ,
            (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-coupledActionReal m0sq g eps D eta L)) =
        Zu * ((D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) := fun L => by
      rw [← MeasureTheory.integral_sub_right_eq_self (g := (g / m0sq) • (D *ᵥ L))]
      have hrew : (fun u : Fin N → ℝ =>
          (D *ᵥ L) x * (D *ᵥ L) y *
            Real.exp (-coupledActionReal m0sq g eps D (u - (g / m0sq) • (D *ᵥ L)) L)) =
          fun u => ((D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) *
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) := by
        funext u; rw [hshift_exp u L]; ring
      rw [hrew, integral_const_mul, hZu_eq]; ring
    simp_rw [hslice, integral_const_mul]
    rw [mul_div_mul_left _ _ hZu_pos.ne']
  have hEtaQ : coupledRealCorrEtaQ m0sq g eps D x y =
      -(g / m0sq) * coupledRealCorrQQ m0sq g eps D x y := by
    unfold coupledRealCorrEtaQ coupledRealCorrQQ
    rw [integral_prod_symm_vol hIeq, integral_prod_symm_vol hIqq]
    have hslice : ∀ L : Fin M → ℝ,
        (∫ eta : Fin N → ℝ,
            eta x * (D *ᵥ L) y * Real.exp (-coupledActionReal m0sq g eps D eta L)) =
        -(g / m0sq) * (∫ eta : Fin N → ℝ,
            (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-coupledActionReal m0sq g eps D eta L)) := fun L => by
      conv_lhs => rw [← MeasureTheory.integral_sub_right_eq_self (g := (g / m0sq) • (D *ᵥ L))]
      conv_rhs => rw [← MeasureTheory.integral_sub_right_eq_self (g := (g / m0sq) • (D *ᵥ L))]
      have hrew1 : (fun u : Fin N → ℝ =>
          (u - (g / m0sq) • (D *ᵥ L)) x * (D *ᵥ L) y *
            Real.exp (-coupledActionReal m0sq g eps D (u - (g / m0sq) • (D *ᵥ L)) L)) =
          fun u => ((D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) *
            (u x * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2)) +
          (-(g / m0sq) * (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) *
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) := by
        funext u; rw [hshift_exp u L]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hrew2 : (fun u : Fin N → ℝ =>
          (D *ᵥ L) x * (D *ᵥ L) y *
            Real.exp (-coupledActionReal m0sq g eps D (u - (g / m0sq) • (D *ᵥ L)) L)) =
          fun u => ((D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) *
            Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) := by
        funext u; rw [hshift_exp u L]; ring
      rw [hrew1, hrew2,
        integral_add ((integrable_diag_gaussian_one hlam0 x).const_mul _)
          ((integrable_diag_gaussian_zero hlam0).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_diag_gaussian_linear_zero, mul_zero, zero_add]
      ring
    simp_rw [hslice, integral_const_mul, mul_div_assoc]
  have hEtaEta : coupledRealCorrEtaEta m0sq g eps D x y =
      (if x = y then 1 / m0sq else 0) +
        (g ^ 2 / m0sq ^ 2) * coupledRealCorrQQ m0sq g eps D x y := by
    unfold coupledRealCorrEtaEta coupledRealCorrQQ
    rw [integral_prod_symm_vol hIee, integral_prod_symm_vol hIqq]
    have hcov_u : ∫ u : Fin N → ℝ, u x * u y * Real.exp (-∑ k : Fin N, lam0 k * u k ^ 2) =
        (if x = y then 1 / m0sq else 0) * Zu := by
      have h1 := integral_diag_gaussian_cov hlam0 x y
      rw [hZu_eq] at h1
      rw [(div_eq_iff hZu_pos.ne').mp h1]
      congr 1; by_cases hxy : x = y
      · simp [hxy, lam0]; field_simp [hm0.ne']
      · simp [hxy]
    have hslice : ∀ L : Fin M → ℝ,
        (∫ eta : Fin N → ℝ, eta x * eta y * Real.exp (-coupledActionReal m0sq g eps D eta L)) =
        (if x = y then 1 / m0sq else 0) * (Zu * Real.exp (-dotProduct L (C *ᵥ L))) +
        (g ^ 2 / m0sq ^ 2) * (∫ eta : Fin N → ℝ,
          (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-coupledActionReal m0sq g eps D eta L)) := fun L => by
      conv_lhs => rw [← MeasureTheory.integral_sub_right_eq_self (g := (g / m0sq) • (D *ᵥ L))]
      conv_rhs => rw [← MeasureTheory.integral_sub_right_eq_self (g := (g / m0sq) • (D *ᵥ L))]
      let t1 : (Fin N → ℝ) → ℝ := fun u =>
        Real.exp (-dotProduct L (C *ᵥ L)) * (u x * u y * Real.exp (-∑ k, lam0 k * u k ^ 2))
      let t2 : (Fin N → ℝ) → ℝ := fun u =>
        (-(g / m0sq) * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) *
          (u x * Real.exp (-∑ k, lam0 k * u k ^ 2))
      let t3 : (Fin N → ℝ) → ℝ := fun u =>
        (-(g / m0sq) * (D *ᵥ L) x * Real.exp (-dotProduct L (C *ᵥ L))) *
          (u y * Real.exp (-∑ k, lam0 k * u k ^ 2))
      let t4 : (Fin N → ℝ) → ℝ := fun u =>
        ((g ^ 2 / m0sq ^ 2) * (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) *
          Real.exp (-∑ k, lam0 k * u k ^ 2)
      have ht1 : Integrable t1 := (integrable_diag_gaussian_two hlam0 x y).const_mul _
      have ht2 : Integrable t2 := (integrable_diag_gaussian_one hlam0 x).const_mul _
      have ht3 : Integrable t3 := (integrable_diag_gaussian_one hlam0 y).const_mul _
      have ht4 : Integrable t4 := (integrable_diag_gaussian_zero hlam0).const_mul _
      have hrew1 : (fun u : Fin N → ℝ =>
          (u - (g / m0sq) • (D *ᵥ L)) x * (u - (g / m0sq) • (D *ᵥ L)) y *
            Real.exp (-coupledActionReal m0sq g eps D (u - (g / m0sq) • (D *ᵥ L)) L)) =
          fun u => (t1 u + t2 u) + (t3 u + t4 u) := by
        funext u; rw [hshift_exp u L]; simp only [t1, t2, t3, t4, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      have hrew2 : (fun u : Fin N → ℝ =>
          (D *ᵥ L) x * (D *ᵥ L) y *
            Real.exp (-coupledActionReal m0sq g eps D (u - (g / m0sq) • (D *ᵥ L)) L)) =
          fun u => ((D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) *
            Real.exp (-∑ k, lam0 k * u k ^ 2) := by
        funext u; rw [hshift_exp u L]; ring
      have h12 : Integrable (fun u : Fin N → ℝ => t1 u + t2 u) := ht1.add ht2
      have h34 : Integrable (fun u : Fin N → ℝ => t3 u + t4 u) := ht3.add ht4
      rw [hrew1, hrew2, integral_add h12 h34, integral_add ht1 ht2, integral_add ht3 ht4]
      simp only [t1, t2, t3, t4, integral_const_mul, hcov_u, integral_diag_gaussian_linear_zero,
        hZu_eq, mul_zero, add_zero, zero_add]
      ring
    simp_rw [hslice]
    have h1 : Integrable (fun L : Fin M → ℝ =>
        (if x = y then 1 / m0sq else 0) * (Zu * Real.exp (-dotProduct L (C *ᵥ L)))) :=
      ((integrable_exp_neg_quad_posDef hC hCpos).const_mul _).const_mul _
    have h2 : Integrable (fun L : Fin M → ℝ =>
        (g ^ 2 / m0sq ^ 2) * (∫ eta : Fin N → ℝ,
          (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-coupledActionReal m0sq g eps D eta L))) :=
      hIqq.integral_prod_right.const_mul _
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
      add_div, ← hZ, mul_div_cancel_right₀ _ hZpos.ne', mul_div_assoc]
  exact ⟨hZpos, hQQ, hEtaQ, hEtaEta⟩

/-- Exact marginal `L`-covariance `(1/2)(D * C⁻¹ * Dᵀ) x y` for any positive-definite
`marginalLOp c_eff eps D` satisfying `∀ k, c_eff * λ_k + eps ≠ 0`. -/
lemma marginalLOp_div_correlator {N M : ℕ} {c_eff eps : ℝ} (D : Matrix (Fin N) (Fin M) ℝ)
    (hCpos : ∀ j : Fin M, 0 < (marginalLOp_isHermitian c_eff eps D).eigenvalues j)
    (hden : ∀ k : Fin N, c_eff * (cellOp_isHermitian 1 D).eigenvalues k + eps ≠ 0)
    (x y : Fin N) :
    (0 < ∫ L : Fin M → ℝ, Real.exp (-dotProduct L (marginalLOp c_eff eps D *ᵥ L))) ∧
    (∫ L : Fin M → ℝ,
        (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (marginalLOp c_eff eps D *ᵥ L))) /
      (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (marginalLOp c_eff eps D *ᵥ L))) =
      ∑ k : Fin N,
        ((cellOp_isHermitian 1 D).eigenvalues k /
          (c_eff * (cellOp_isHermitian 1 D).eigenvalues k + eps)) *
        ((cellOp_isHermitian 1 D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) x k *
        ((cellOp_isHermitian 1 D).eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) y k := by
  set C := marginalLOp c_eff eps D
  have hC := marginalLOp_isHermitian c_eff eps D
  obtain ⟨_, hZpos, _, hcov, _, _⟩ := gaussian_moments_posDef hC hCpos
  set Cinv : Matrix (Fin M) (Fin M) ℝ :=
    (hC.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ) *
      Matrix.diagonal (fun j => (hC.eigenvalues j)⁻¹) *
      (hC.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℝ)ᵀ
  refine ⟨hZpos, ?_⟩
  have hexpand : (fun L : Fin M → ℝ =>
      (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) =
      fun L => ∑ a : Fin M, ∑ b : Fin M,
        (D x a * D y b) * (L a * L b * Real.exp (-dotProduct L (C *ᵥ L))) := by
    funext L
    change (∑ a, D x a * L a) * (∑ b, D y b * L b) * Real.exp (-dotProduct L (C *ᵥ L)) = _
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro b _; ring
  rw [hexpand, integral_sum_fin Finset.univ fun a _ =>
    integrable_sum_fin Finset.univ fun b _ => (integrable_quad_posDef hC hCpos a b).const_mul _]
  have hinner : ∀ a : Fin M,
      (∫ L : Fin M → ℝ, ∑ b : Fin M,
        (D x a * D y b) * (L a * L b * Real.exp (-dotProduct L (C *ᵥ L)))) /
        (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (C *ᵥ L))) =
      ∑ b : Fin M, D x a * D y b * ((1 / 2 : ℝ) * Cinv a b) := fun a => by
    rw [integral_sum_fin Finset.univ fun b _ => (integrable_quad_posDef hC hCpos a b).const_mul _,
      Finset.sum_div]
    apply Finset.sum_congr rfl; intro b _
    rw [integral_const_mul, mul_div_assoc, hcov a b]
  rw [Finset.sum_div]
  have hsum : ∑ a : Fin M,
      (∫ L : Fin M → ℝ, ∑ b : Fin M,
        (D x a * D y b) * (L a * L b * Real.exp (-dotProduct L (C *ᵥ L)))) /
        (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (C *ᵥ L))) =
      ((1 / 2 : ℝ) • (D * Cinv * Dᵀ)) x y := by
    rw [Finset.sum_congr rfl fun a _ => hinner a]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    trans (1 / 2 : ℝ) * ∑ b : Fin M, ∑ a : Fin M, D x a * Cinv a b * D y b
    · rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    · congr 1; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_mul]
  rw [hsum, push_through_marginalLOp D hCpos hden]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply]
  apply Finset.sum_congr rfl; intro k _; ring

/-- **Exact finite-`ε` spectral correlators for `coupledActionReal` (every positive-definite regime):**
Whenever `m0sq > 0`, `eps > 0`, and `coupledActionReal m0sq g eps D` is strictly positive definite:
1. `0 < coupledRealZ m0sq g eps D`;
2. `coupledRealCorrQQ = ∑_k (m0sq λ_k / ((m0sq - g²) λ_k + m0sq eps)) U_{xk} U_{yk}`;
3. `coupledRealCorrEtaQ = -(g / m0sq) * coupledRealCorrQQ`;
4. `coupledRealCorrEtaEta = (if x = y then 1 / m0sq else 0) + (g² / m0sq²) * coupledRealCorrQQ`
   `= ∑_k ((λ_k + eps) / ((m0sq - g²) λ_k + m0sq eps)) U_{xk} U_{yk}`. -/
theorem coupledReal_correlators_eps {N M : ℕ} {m0sq g eps : ℝ} (hm0 : 0 < m0sq) (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hpd : ∀ (eta : Fin N → ℝ) (L : Fin M → ℝ),
      (eta ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D eta L)
    (x y : Fin N) :
    let μ := (cellOp_isHermitian 1 D).eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
    0 < coupledRealZ m0sq g eps D ∧
    coupledRealCorrQQ m0sq g eps D x y =
      ∑ k : Fin N, (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U x k * U y k ∧
    coupledRealCorrEtaQ m0sq g eps D x y =
      -(g / m0sq) * coupledRealCorrQQ m0sq g eps D x y ∧
    coupledRealCorrEtaEta m0sq g eps D x y =
      (if x = y then 1 / m0sq else 0) +
        (g ^ 2 / m0sq ^ 2) * coupledRealCorrQQ m0sq g eps D x y ∧
    coupledRealCorrEtaEta m0sq g eps D x y =
      ∑ k : Fin N, ((μ k + eps) / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U x k * U y k := by
  intro μ U
  set c_eff : ℝ := 1 - g ^ 2 / m0sq
  have hCpos : ∀ j : Fin M, 0 < (marginalLOp_isHermitian c_eff eps D).eigenvalues j :=
    marginalLOp_eigenvalues_pos_of_posDef D (marginalLOp_posDef_of_coupledReal_posDef hm0 D hpd)
  have hden_pos : ∀ k : Fin N, 0 < (m0sq - g ^ 2) * μ k + m0sq * eps :=
    coupledReal_denom_pos_of_posDef hm0 heps D hpd
  have hden : ∀ k : Fin N, c_eff * μ k + eps ≠ 0 := fun k => by
    have heq : c_eff * μ k + eps = ((m0sq - g ^ 2) * μ k + m0sq * eps) / m0sq := by
      simp only [c_eff]; field_simp [hm0.ne']
    rw [heq]; exact div_ne_zero (hden_pos k).ne' hm0.ne'
  obtain ⟨hZpos, hQQ_L, hEtaQ, hEtaEta⟩ := coupledReal_moments_from_L_marginal hm0 D hCpos x y
  obtain ⟨_, hLcov⟩ := marginalLOp_div_correlator D hCpos hden x y
  have hQQ : coupledRealCorrQQ m0sq g eps D x y =
      ∑ k : Fin N, (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U x k * U y k := by
    rw [hQQ_L, hLcov]
    apply Finset.sum_congr rfl; intro k _
    congr 2; simp only [c_eff, μ]; field_simp [hm0.ne']
  have hEtaEta_spec : coupledRealCorrEtaEta m0sq g eps D x y =
      ∑ k : Fin N, ((μ k + eps) / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U x k * U y k := by
    rw [hEtaEta, hQQ]
    have hUUt : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self (cellOp_isHermitian 1 D).eigenvectorUnitary
    have hdelta : (if x = y then (1 : ℝ) else 0) = ∑ k : Fin N, U x k * U y k := by
      have h := congrFun (congrFun hUUt x) y
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h.symm
    have h1 : (if x = y then 1 / m0sq else 0) = ∑ k : Fin N, (1 / m0sq) * U x k * U y k := by
      have : (if x = y then 1 / m0sq else 0) = (1 / m0sq) * (if x = y then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [this, hdelta, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    set d : ℝ := (m0sq - g ^ 2) * μ k + m0sq * eps
    have hd : d ≠ 0 := (hden_pos k).ne'
    have hfrac : 1 / m0sq + (g ^ 2 / m0sq ^ 2) * (m0sq * μ k / d) = (μ k + eps) / d := by
      field_simp [hm0.ne', hd]; dsimp only [d]; ring
    calc 1 / m0sq * U x k * U y k +
          g ^ 2 / m0sq ^ 2 * (m0sq * μ k / d * U x k * U y k)
        = (1 / m0sq + (g ^ 2 / m0sq ^ 2) * (m0sq * μ k / d)) * U x k * U y k := by ring
      _ = (μ k + eps) / d * U x k * U y k := by rw [hfrac]
  exact ⟨hZpos, hQQ, hEtaQ, hEtaEta, hEtaEta_spec⟩

/-- Joint integrability of `1`, `(D L)_x (D L)_y`, `η_x (D L)_y`, `η_x η_y` against
`cexp(-coupledActionImag m0sq g eps D η L)` for ALL `g : ℝ`, `m0sq > 0`, `eps > 0`. -/
lemma integrable_coupledImag_moments {N M : ℕ} {m0sq eps : ℝ} (hm0 : 0 < m0sq) (heps : 0 < eps)
    (g : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) (x y : Fin N) :
    Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) ∧
    Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      ((D *ᵥ p.2) x : ℂ) * ((D *ᵥ p.2) y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) ∧
    Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      (p.1 x : ℂ) * ((D *ᵥ p.2) y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) ∧
    Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      (p.1 x : ℂ) * (p.1 y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) := by
  let lam0 : Fin N → ℝ := fun _ => m0sq / 2
  have hlam0 : ∀ i : Fin N, 0 < lam0 i := fun _ => half_pos hm0
  set A0 := divOpEps (1 / 2 : ℝ) ((1 / 2 : ℝ) * eps) D
  have hA0 : A0.IsHermitian := divOpEps_isHermitian (1 / 2 : ℝ) ((1 / 2 : ℝ) * eps) D
  have hA0pos : ∀ j : Fin M, 0 < hA0.eigenvalues j :=
    divOpEps_eigenvalues_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) heps) D
  have hnorm_factor : ∀ (eta : Fin N → ℝ) (L : Fin M → ℝ),
      ‖Complex.exp (-coupledActionImag m0sq g eps D eta L)‖ =
        Real.exp (-∑ k : Fin N, lam0 k * eta k ^ 2) *
          Real.exp (-dotProduct L (A0 *ᵥ L)) := by
    intro eta L
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    have hre : (-coupledActionImag m0sq g eps D eta L).re =
        -((1 / 2 : ℝ) * m0sq * dotProduct eta eta +
          (1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
          (1 / 2 : ℝ) * eps * dotProduct L L) := by simp [coupledActionImag]
    rw [hre]
    have hq1 : (1 / 2 : ℝ) * m0sq * dotProduct eta eta = ∑ k : Fin N, lam0 k * eta k ^ 2 := by
      simp only [lam0, dotProduct, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    have hq2 : (1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) + (1 / 2 : ℝ) * eps * dotProduct L L =
        dotProduct L (A0 *ᵥ L) := by
      simpa [A0, divActionEps] using divActionEps_eq_quad (1 / 2) ((1 / 2) * eps) D L
    linarith
  have hI0_L0 : Integrable (fun L : Fin M → ℝ => Real.exp (-dotProduct L (A0 *ᵥ L))) :=
    integrable_exp_neg_quad_posDef hA0 hA0pos
  have hI1_L0 : ∀ z : Fin N, Integrable (fun L : Fin M → ℝ =>
      |(D *ᵥ L) z| * Real.exp (-dotProduct L (A0 *ᵥ L))) := fun z => by
    have h2 : Integrable (fun L : Fin M → ℝ =>
        (D *ᵥ L) z ^ 2 * Real.exp (-dotProduct L (A0 *ᵥ L))) := by
      have h := integrable_mulVec_pair_posDef hA0 hA0pos D z z
      simp_rw [sq]; exact h
    refine (hI0_L0.add h2).mono'
      (((continuous_mulVec_apply D z).abs).mul
        (Real.continuous_exp.comp (continuous_quad_form A0).neg)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun L => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    have h1 : |(D *ᵥ L) z| ≤ 1 + (D *ᵥ L) z ^ 2 := by nlinarith [sq_abs ((D *ᵥ L) z)]
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-dotProduct L (A0 *ᵥ L))).le
    dsimp only [Pi.add_apply]; linarith
  have hcont_re : Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      (1 / 2 : ℝ) * m0sq * dotProduct p.1 p.1 +
      (1 / 2 : ℝ) * dotProduct (D *ᵥ p.2) (D *ᵥ p.2) +
      (1 / 2 : ℝ) * eps * dotProduct p.2 p.2) := by
    unfold dotProduct Matrix.mulVec; fun_prop
  have hcont_im : Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      g * dotProduct p.1 (D *ᵥ p.2)) := by
    unfold dotProduct Matrix.mulVec; fun_prop
  have hcont_imag : Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) := by
    have hact : Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
        coupledActionImag m0sq g eps D p.1 p.2) := by
      unfold coupledActionImag
      exact (Complex.continuous_ofReal.comp hcont_re).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hcont_im))
    exact Complex.continuous_exp.comp hact.neg
  have hcont_q : ∀ z : Fin N, Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      ((D *ᵥ p.2) z : ℂ)) := fun z =>
    Complex.continuous_ofReal.comp ((continuous_mulVec_apply D z).comp continuous_snd)
  have hcont_eta : ∀ z : Fin N, Continuous (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
      (p.1 z : ℂ)) := fun z =>
    Complex.continuous_ofReal.comp ((continuous_apply z).comp continuous_fst)
  have hvol : (volume : Measure ((Fin N → ℝ) × (Fin M → ℝ))) = volume.prod volume := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hvol]
    exact ((integrable_diag_gaussian_zero hlam0).mul_prod hI0_L0).mono'
      hcont_imag.aestronglyMeasurable (Filter.Eventually.of_forall fun p => by rw [hnorm_factor])
  · rw [hvol]
    exact ((integrable_diag_gaussian_zero hlam0).mul_prod
      (integrable_mulVec_pair_posDef hA0 hA0pos D x y).norm).mono'
      (((hcont_q x).mul (hcont_q y)).mul hcont_imag).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hnorm_factor,
          norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact le_of_eq (by ring))
  · rw [hvol]
    exact (((integrable_diag_gaussian_one hlam0 x).norm).mul_prod (hI1_L0 y)).mono'
      (((hcont_eta x).mul (hcont_q y)).mul hcont_imag).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hnorm_factor,
          norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        simp only [Real.norm_eq_abs]
        exact le_of_eq (by ring))
  · rw [hvol]
    exact (((integrable_diag_gaussian_two hlam0 x y).norm).mul_prod hI0_L0).mono'
      (((hcont_eta x).mul (hcont_eta y)).mul hcont_imag).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hnorm_factor,
          norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact le_of_eq (by ring))

/-- Helper: exact `η`-integration formulas for `coupledActionImag` (`m0sq > 0`; moments `1`, `η q`, and `η η`). -/
lemma coupledImag_eta_slices {N M : ℕ} {m0sq : ℝ} (hm0 : 0 < m0sq) (g eps : ℝ)
    (D : Matrix (Fin N) (Fin M) ℝ) (x y : Fin N) (L : Fin M → ℝ) :
    let Zu : ℝ := ∏ _ : Fin N, Real.sqrt (Real.pi / (m0sq / 2))
    let C := marginalLOp (1 + g ^ 2 / m0sq) eps D
    (∫ eta : Fin N → ℝ, Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
      (Zu : ℂ) * (Real.exp (-dotProduct L (C *ᵥ L)) : ℂ) ∧
    (∫ eta : Fin N → ℝ, (eta x : ℂ) * ((D *ᵥ L) y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
      -(I * (g : ℂ) / (m0sq : ℂ)) *
        (∫ eta : Fin N → ℝ, ((D *ᵥ L) x : ℂ) * ((D *ᵥ L) y : ℂ) *
          Complex.exp (-coupledActionImag m0sq g eps D eta L)) ∧
    (∫ eta : Fin N → ℝ, (eta x : ℂ) * (eta y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
      ((if x = y then 1 / m0sq else 0 : ℝ) : ℂ) * ((Zu : ℂ) * (Real.exp (-dotProduct L (C *ᵥ L)) : ℂ)) +
      (-(g ^ 2 / m0sq ^ 2 : ℝ) : ℂ) *
        ((Zu : ℂ) * (((D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L)) : ℝ) : ℂ)) := by
  intro Zu C
  let lam0 : Fin N → ℝ := fun _ => m0sq / 2
  have hlam0 : ∀ i : Fin N, 0 < lam0 i := fun _ => half_pos hm0
  have hZu_c : (Zu : ℂ) = ∏ _ : Fin N, ((Real.sqrt (Real.pi / (m0sq / 2)) : ℝ) : ℂ) := by
    simp [Zu]
  have hm0c : (m0sq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0.ne'
  have hcexp_split : ∀ eta : Fin N → ℝ,
      Complex.exp (-coupledActionImag m0sq g eps D eta L) =
        (Real.exp (-((1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
          (1 / 2 : ℝ) * eps * dotProduct L L)) : ℂ) *
        Complex.exp (-∑ k : Fin N, (lam0 k : ℂ) * (eta k : ℂ) ^ 2 +
          ∑ k : Fin N, (-I * (g : ℂ) * ((D *ᵥ L) k : ℂ)) * (eta k : ℂ)) := by
    intro eta
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have h1 : (1 / 2 : ℂ) * (m0sq : ℂ) * ((dotProduct eta eta : ℝ) : ℂ) =
        ∑ k : Fin N, (lam0 k : ℂ) * (eta k : ℂ) ^ 2 := by
      simp only [lam0, dotProduct]; push_cast; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    have h2 : I * ((g : ℂ) * ((dotProduct eta (D *ᵥ L) : ℝ) : ℂ)) =
        -∑ k : Fin N, (-I * (g : ℂ) * ((D *ᵥ L) k : ℂ)) * (eta k : ℂ) := by
      simp only [dotProduct]; push_cast; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    unfold coupledActionImag; push_cast; rw [h1, h2]; ring
  have hslice0 : (∫ eta : Fin N → ℝ, Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
      (Zu : ℂ) * (Real.exp (-dotProduct L (C *ᵥ L)) : ℂ) := by
    have hrew : (fun eta : Fin N → ℝ => Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
        fun eta => (Real.exp (-((1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
          (1 / 2 : ℝ) * eps * dotProduct L L)) : ℂ) *
          Complex.exp (-∑ k : Fin N, (lam0 k : ℂ) * (eta k : ℂ) ^ 2 +
            ∑ k : Fin N, (-I * (g : ℂ) * ((D *ᵥ L) k : ℂ)) * (eta k : ℂ)) := funext hcexp_split
    rw [hrew, integral_const_mul, integral_cexp_neg_real_sum_add hlam0, ← hZu_c]
    rw [← mul_assoc, mul_comm _ (Zu : ℂ), mul_assoc, Complex.ofReal_exp, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 2; rw [marginalLOp_quad]
    have hsum : ∑ k : Fin N, (-I * (g : ℂ) * ((D *ᵥ L) k : ℂ)) ^ 2 / (4 * (lam0 k : ℂ)) =
        ((-(1 / 2 : ℝ) * (g ^ 2 / m0sq) * dotProduct (D *ᵥ L) (D *ᵥ L) : ℝ) : ℂ) := by
      simp only [lam0, dotProduct]; push_cast; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have hIsq : (-I * (g : ℂ) * ((D *ᵥ L) k : ℂ)) ^ 2 = -((g : ℂ) ^ 2 * ((D *ᵥ L) k : ℂ) ^ 2) := by
        calc (-I * (g : ℂ) * ((D *ᵥ L) k : ℂ)) ^ 2
            = (I ^ 2) * ((g : ℂ) ^ 2 * ((D *ᵥ L) k : ℂ) ^ 2) := by ring
          _ = -((g : ℂ) ^ 2 * ((D *ᵥ L) k : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      rw [hIsq]; field_simp [hm0c]; ring
    rw [hsum]; push_cast; ring
  have hback : (Real.exp (-((1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
      (1 / 2 : ℝ) * eps * dotProduct L L)) : ℂ) *
      (∫ eta : Fin N → ℝ, Complex.exp (-∑ k : Fin N, (lam0 k : ℂ) * (eta k : ℂ) ^ 2 +
        ∑ k : Fin N, (-I * (g : ℂ) * ((D *ᵥ L) k : ℂ)) * (eta k : ℂ))) =
      ∫ eta : Fin N → ℝ, Complex.exp (-coupledActionImag m0sq g eps D eta L) := by
    rw [← integral_const_mul]; congr 1; funext eta; exact (hcexp_split eta).symm
  refine ⟨hslice0, ?_, ?_⟩
  · have hrew : (fun eta : Fin N → ℝ =>
        (eta x : ℂ) * ((D *ᵥ L) y : ℂ) * Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
        fun eta => (((D *ᵥ L) y : ℂ) *
          (Real.exp (-((1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
            (1 / 2 : ℝ) * eps * dotProduct L L)) : ℂ)) *
          ((eta x : ℂ) * Complex.exp (-∑ k : Fin N, (lam0 k : ℂ) * (eta k : ℂ) ^ 2 +
            ∑ k : Fin N, (-I * (g : ℂ) * ((D *ᵥ L) k : ℂ)) * (eta k : ℂ))) := by
      funext eta; rw [hcexp_split eta]; ring
    rw [hrew, integral_const_mul, integral_coord_cexp_neg_real_sum_add hlam0 _ x,
      integral_const_mul, ← hback]
    simp only [lam0]; push_cast; field_simp [hm0c]
  · have hrew : (fun eta : Fin N → ℝ =>
        (eta x : ℂ) * (eta y : ℂ) * Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
        fun eta => (Real.exp (-((1 / 2 : ℝ) * dotProduct (D *ᵥ L) (D *ᵥ L) +
            (1 / 2 : ℝ) * eps * dotProduct L L)) : ℂ) *
          ((eta x : ℂ) * (eta y : ℂ) *
            Complex.exp (-∑ k : Fin N, (lam0 k : ℂ) * (eta k : ℂ) ^ 2 +
              ∑ k : Fin N, (-I * (g : ℂ) * ((D *ᵥ L) k : ℂ)) * (eta k : ℂ))) := by
      funext eta; rw [hcexp_split eta]; ring
    rw [hrew, integral_const_mul, integral_coord_mul_cexp_neg_real_sum_add hlam0 _ x y]
    rw [mul_comm (Real.exp _ : ℂ), mul_assoc, mul_comm (∫ _ : Fin N → ℝ, _) _, hback, hslice0]
    have hterm1 : (if x = y then 1 / (2 * (lam0 x : ℂ)) else 0) =
        ((if x = y then 1 / m0sq else 0 : ℝ) : ℂ) := by
      split_ifs
      · simp [lam0]; field_simp [hm0c]
      · simp
    have hterm2 : (-I * (g : ℂ) * ((D *ᵥ L) x : ℂ) / (2 * (lam0 x : ℂ))) *
        (-I * (g : ℂ) * ((D *ᵥ L) y : ℂ) / (2 * (lam0 y : ℂ))) =
        (-(g ^ 2 / m0sq ^ 2 : ℝ) : ℂ) * ((D *ᵥ L) x : ℂ) * ((D *ᵥ L) y : ℂ) := by
      have h2lam : 2 * (lam0 x : ℂ) = (m0sq : ℂ) := by simp only [lam0]; push_cast; ring
      rw [h2lam]
      push_cast; field_simp [hm0c]; rw [Complex.I_sq]; ring
    rw [hterm1, hterm2]; push_cast; ring

/-- **Exact finite-`ε` spectral correlators for `coupledActionImag` (valid for ALL `g : ℝ`,
`m0sq > 0`, `eps > 0`):**
1. `coupledImagZ` is strictly positive real (`0 < Z.re ∧ Z.im = 0`);
2. `coupledImagCorrQQ` is real and equals `∑_k (m0sq λ_k / ((m0sq + g²) λ_k + m0sq eps)) U_{xk} U_{yk}`;
3. `coupledImagCorrEtaQ = -(I * g / m0sq) * coupledImagCorrQQ` (purely imaginary);
4. `coupledImagCorrEtaEta` is real and equals `(if x = y then 1 / m0sq else 0) - (g² / m0sq²) * coupledImagCorrQQ`
   `= ∑_k ((λ_k + eps) / ((m0sq + g²) λ_k + m0sq eps)) U_{xk} U_{yk}`. -/
theorem coupledImag_correlators_eps {N M : ℕ} {m0sq eps : ℝ} (hm0 : 0 < m0sq) (heps : 0 < eps)
    (g : ℝ) (D : Matrix (Fin N) (Fin M) ℝ) (x y : Fin N) :
    let μ := (cellOp_isHermitian 1 D).eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
    let qqVal : ℝ :=
      ∑ k : Fin N, (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U x k * U y k
    (0 < (coupledImagZ m0sq g eps D).re ∧ (coupledImagZ m0sq g eps D).im = 0) ∧
    coupledImagCorrQQ m0sq g eps D x y = (qqVal : ℂ) ∧
    coupledImagCorrEtaQ m0sq g eps D x y = -(I * (g : ℂ) / (m0sq : ℂ)) * (qqVal : ℂ) ∧
    coupledImagCorrEtaEta m0sq g eps D x y =
      (((if x = y then 1 / m0sq else 0) - (g ^ 2 / m0sq ^ 2) * qqVal : ℝ) : ℂ) ∧
    coupledImagCorrEtaEta m0sq g eps D x y =
      ((∑ k : Fin N, ((μ k + eps) / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U x k * U y k : ℝ) : ℂ) := by
  intro μ U qqVal
  set c_eff : ℝ := 1 + g ^ 2 / m0sq
  have hc_pos : 0 < c_eff := by have : 0 ≤ g ^ 2 / m0sq := div_nonneg (sq_nonneg g) hm0.le; linarith
  set C := marginalLOp c_eff eps D
  have hC := marginalLOp_isHermitian c_eff eps D
  have hCpos : ∀ j : Fin M, 0 < hC.eigenvalues j :=
    marginalLOp_eigenvalues_pos_of_posDef D fun L hL => by
      rw [marginalLOp_quad]
      have h1 : 0 ≤ (1 / 2 : ℝ) * c_eff * dotProduct (D *ᵥ L) (D *ᵥ L) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      obtain ⟨j, hj⟩ : ∃ j : Fin M, L j ≠ 0 := by
        by_contra hall; push Not at hall; exact hL (funext hall)
      have hLL : 0 < dotProduct L L :=
        lt_of_lt_of_le (mul_self_pos.mpr hj)
          (Finset.single_le_sum (fun i _ => mul_self_nonneg _) (Finset.mem_univ j))
      have h2 : 0 < (1 / 2 : ℝ) * eps * dotProduct L L := mul_pos (by positivity) hLL
      linarith
  have hBnonneg : ∀ k : Fin N, 0 ≤ μ k := cellOp_eigenvalues_nonneg zero_le_one D
  have hden_pos : ∀ k : Fin N, 0 < (m0sq + g ^ 2) * μ k + m0sq * eps := fun k => by
    have h1 : 0 ≤ (m0sq + g ^ 2) * μ k := mul_nonneg (by positivity) (hBnonneg k)
    have h2 : 0 < m0sq * eps := mul_pos hm0 heps
    linarith
  have hden : ∀ k : Fin N, c_eff * μ k + eps ≠ 0 := fun k => by
    have heq : c_eff * μ k + eps = ((m0sq + g ^ 2) * μ k + m0sq * eps) / m0sq := by
      simp only [c_eff]; field_simp [hm0.ne']
    rw [heq]; exact div_ne_zero (hden_pos k).ne' hm0.ne'
  obtain ⟨hI0, hIqq, hIeq, hIee⟩ := integrable_coupledImag_moments hm0 heps g D x y
  let Zu : ℝ := ∏ _ : Fin N, Real.sqrt (Real.pi / (m0sq / 2))
  have hZu_pos : 0 < Zu :=
    Finset.prod_pos fun _ _ => Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos hm0))
  have hZ : coupledImagZ m0sq g eps D =
      ((Zu * ∫ L : Fin M → ℝ, Real.exp (-dotProduct L (C *ᵥ L)) : ℝ) : ℂ) := by
    unfold coupledImagZ
    rw [integral_prod_symm_vol hI0]
    have hrew : (fun L : Fin M → ℝ =>
        ∫ eta : Fin N → ℝ, Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
        fun L => (Zu : ℂ) * (Real.exp (-dotProduct L (C *ᵥ L)) : ℂ) :=
      funext fun L => (coupledImag_eta_slices hm0 g eps D x y L).1
    rw [hrew, integral_const_mul, integral_ofReal_complex, Complex.ofReal_mul]
  obtain ⟨hZL_pos, hLcov⟩ := marginalLOp_div_correlator D hCpos hden x y
  have hZreal : 0 < (coupledImagZ m0sq g eps D).re ∧ (coupledImagZ m0sq g eps D).im = 0 := by
    rw [hZ, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨mul_pos hZu_pos hZL_pos, rfl⟩
  have hqq_eq : qqVal = (∫ L : Fin M → ℝ,
      (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L))) /
      (∫ L : Fin M → ℝ, Real.exp (-dotProduct L (C *ᵥ L))) := by
    rw [hLcov]
    apply Finset.sum_congr rfl; intro k _
    congr 2; simp only [c_eff, μ]; field_simp [hm0.ne']
  have hQQ : coupledImagCorrQQ m0sq g eps D x y = (qqVal : ℂ) := by
    unfold coupledImagCorrQQ
    rw [integral_prod_symm_vol hIqq, hZ]
    have hrew : (fun L : Fin M → ℝ => ∫ eta : Fin N → ℝ, ((D *ᵥ L) x : ℂ) * ((D *ᵥ L) y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
        fun L => (Zu : ℂ) * (((D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L)) : ℝ) : ℂ) :=
      funext fun L => by
        rw [integral_const_mul, (coupledImag_eta_slices hm0 g eps D x y L).1,
          Complex.ofReal_mul, Complex.ofReal_mul]
        ring
    rw [hrew, integral_const_mul, integral_ofReal_complex]
    rw [Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hZu_pos.ne'),
      ← Complex.ofReal_div, ← hqq_eq]
  have hEtaQ : coupledImagCorrEtaQ m0sq g eps D x y =
      -(I * (g : ℂ) / (m0sq : ℂ)) * (qqVal : ℂ) := by
    unfold coupledImagCorrEtaQ
    rw [← hQQ]; unfold coupledImagCorrQQ
    rw [integral_prod_symm_vol hIeq, integral_prod_symm_vol hIqq]
    have hrew : (fun L : Fin M → ℝ => ∫ eta : Fin N → ℝ, (eta x : ℂ) * ((D *ᵥ L) y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
        fun L => -(I * (g : ℂ) / (m0sq : ℂ)) *
          (∫ eta : Fin N → ℝ, ((D *ᵥ L) x : ℂ) * ((D *ᵥ L) y : ℂ) *
            Complex.exp (-coupledActionImag m0sq g eps D eta L)) :=
      funext fun L => (coupledImag_eta_slices hm0 g eps D x y L).2.1
    rw [hrew, integral_const_mul, mul_div_assoc]
  have hEtaEta : coupledImagCorrEtaEta m0sq g eps D x y =
      (((if x = y then 1 / m0sq else 0) - (g ^ 2 / m0sq ^ 2) * qqVal : ℝ) : ℂ) := by
    unfold coupledImagCorrEtaEta
    rw [integral_prod_symm_vol hIee]
    have hrew : (fun L : Fin M → ℝ => ∫ eta : Fin N → ℝ, (eta x : ℂ) * (eta y : ℂ) *
        Complex.exp (-coupledActionImag m0sq g eps D eta L)) =
        fun L => ((if x = y then 1 / m0sq else 0 : ℝ) : ℂ) *
            ((Zu : ℂ) * (Real.exp (-dotProduct L (C *ᵥ L)) : ℂ)) +
          (-(g ^ 2 / m0sq ^ 2 : ℝ) : ℂ) *
            ((Zu : ℂ) * (((D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L)) : ℝ) : ℂ)) :=
      funext fun L => (coupledImag_eta_slices hm0 g eps D x y L).2.2
    rw [hrew]
    have hL0 : Integrable (fun L : Fin M → ℝ => Real.exp (-dotProduct L (C *ᵥ L))) :=
      integrable_exp_neg_quad_posDef hC hCpos
    have h1 : Integrable (fun L : Fin M → ℝ =>
        ((if x = y then 1 / m0sq else 0 : ℝ) : ℂ) *
          ((Zu : ℂ) * (Real.exp (-dotProduct L (C *ᵥ L)) : ℂ))) :=
      ((hL0.ofReal).const_mul _).const_mul _
    have h2 : Integrable (fun L : Fin M → ℝ =>
        (-(g ^ 2 / m0sq ^ 2 : ℝ) : ℂ) *
          ((Zu : ℂ) * (((D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (C *ᵥ L)) : ℝ) : ℂ))) :=
      (((integrable_mulVec_pair_posDef hC hCpos D x y).ofReal).const_mul _).const_mul _
    rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_ofReal_complex, integral_ofReal_complex, hZ, add_div]
    rw [Complex.ofReal_mul, ← mul_assoc, mul_comm _ (Zu : ℂ), mul_assoc (Zu : ℂ),
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hZu_pos.ne'),
      ← mul_assoc (-(g ^ 2 / m0sq ^ 2 : ℝ) : ℂ), mul_comm (-(g ^ 2 / m0sq ^ 2 : ℝ) : ℂ) (Zu : ℂ),
      mul_assoc (Zu : ℂ), mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hZu_pos.ne'),
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hZL_pos.ne'),
      mul_div_assoc, ← Complex.ofReal_div, ← hqq_eq]
    push_cast; ring
  have hEtaEta_spec : coupledImagCorrEtaEta m0sq g eps D x y =
      ((∑ k : Fin N, ((μ k + eps) / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U x k * U y k : ℝ) : ℂ) := by
    rw [hEtaEta]; congr 1
    have hUUt : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self (cellOp_isHermitian 1 D).eigenvectorUnitary
    have hdelta : (if x = y then (1 : ℝ) else 0) = ∑ k : Fin N, U x k * U y k := by
      have h := congrFun (congrFun hUUt x) y
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h.symm
    have h1 : (if x = y then 1 / m0sq else 0) = ∑ k : Fin N, (1 / m0sq) * U x k * U y k := by
      have : (if x = y then 1 / m0sq else 0) = (1 / m0sq) * (if x = y then (1 : ℝ) else 0) := by
        split_ifs <;> ring
      rw [this, hdelta, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [h1]; simp only [qqVal]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _
    set d : ℝ := (m0sq + g ^ 2) * μ k + m0sq * eps
    have hd : d ≠ 0 := (hden_pos k).ne'
    have hfrac : 1 / m0sq - (g ^ 2 / m0sq ^ 2) * (m0sq * μ k / d) = (μ k + eps) / d := by
      field_simp [hm0.ne', hd]; dsimp only [d]; ring
    calc 1 / m0sq * U x k * U y k -
          g ^ 2 / m0sq ^ 2 * (m0sq * μ k / d * U x k * U y k)
        = (1 / m0sq - (g ^ 2 / m0sq ^ 2) * (m0sq * μ k / d)) * U x k * U y k := by ring
      _ = (μ k + eps) / d * U x k * U y k := by rw [hfrac]
  exact ⟨hZreal, hQQ, hEtaQ, hEtaEta, hEtaEta_spec⟩

/-- **Exact `O(1/ε)` critical-point correlators (`g² = m0sq`) for `coupledActionReal`:**
When `g² = m0sq > 0`, `N ≥ 2`, `im D = 1^⊥`, and `eps > 0`, for every `x y : Fin N`:
`coupledRealCorrQQ = (1 / eps) * (D * Dᵀ) x y`,
`coupledRealCorrEtaQ = -(g / (m0sq * eps)) * (D * Dᵀ) x y`, and
`coupledRealCorrEtaEta = (if x = y then 1 / m0sq else 0) + (1 / (m0sq * eps)) * (D * Dᵀ) x y`. -/
theorem coupledReal_critical_correlators_eps {N M : ℕ} (hN : 2 ≤ N) {m0sq g eps : ℝ}
    (hm0 : 0 < m0sq) (heps : 0 < eps) (hcrit : g ^ 2 = m0sq)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (x y : Fin N) :
    coupledRealCorrQQ m0sq g eps D x y = (1 / eps) * (D * Dᵀ) x y ∧
    coupledRealCorrEtaQ m0sq g eps D x y = -(g / (m0sq * eps)) * (D * Dᵀ) x y ∧
    coupledRealCorrEtaEta m0sq g eps D x y =
      (if x = y then 1 / m0sq else 0) + (1 / (m0sq * eps)) * (D * Dᵀ) x y := by
  have hpd := ((coupledActionReal_posDef_iff hN hm0 g D hIm_eq).2.2.1 hcrit).1 eps heps
  obtain ⟨_, hQQ, hEtaQ, hEtaEta, _⟩ := coupledReal_correlators_eps hm0 heps D hpd x y
  set μ := (cellOp_isHermitian 1 D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
  have hBspec : (D * Dᵀ) x y = ∑ k : Fin N, μ k * U x k * U y k := by
    have hs := (cellOp_isHermitian 1 D).spectral_theorem
    have h1 : D * Dᵀ = U * Matrix.diagonal μ * Uᵀ := by
      simpa [cellOp, μ, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply]
    apply Finset.sum_congr rfl; intro k _; ring
  have hQQ' : coupledRealCorrQQ m0sq g eps D x y = (1 / eps) * (D * Dᵀ) x y := by
    rw [hQQ, hBspec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [hcrit, sub_self, zero_mul, zero_add]
    field_simp [hm0.ne', heps.ne']
  refine ⟨hQQ', ?_, ?_⟩
  · rw [hEtaQ, hQQ']; field_simp [hm0.ne', heps.ne']
  · rw [hEtaEta, hQQ', hcrit]; field_simp [hm0.ne', heps.ne']

/-- **Exact `ε → 0⁺` correlator limits for `coupledActionReal` (subcritical `g² < m0sq`, `N ≥ 1`,
`im D = 1^⊥`).** -/
theorem coupledReal_correlators_tendsto {N M : ℕ} (hN : 0 < N) {m0sq g : ℝ} (hm0 : 0 < m0sq)
    (hsub : g ^ 2 < m0sq) (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (x y : Fin N) :
    Tendsto (fun eps : ℝ => coupledRealCorrQQ m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 ((m0sq / (m0sq - g ^ 2)) * projPerp N x y)) ∧
    Tendsto (fun eps : ℝ => coupledRealCorrEtaQ m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 (-(g / (m0sq - g ^ 2)) * projPerp N x y)) ∧
    Tendsto (fun eps : ℝ => coupledRealCorrEtaEta m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 ((1 / (m0sq - g ^ 2)) * (if x = y then (1 : ℝ) else 0) -
        g ^ 2 / (m0sq * (m0sq - g ^ 2) * (N : ℝ)))) := by
  set μ := (cellOp_isHermitian 1 D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
  have hP : projImDiv 1 D = projPerp N := projImDiv_one_eq_projPerp hN D hIm_eq
  have hP_exp : projPerp N x y =
      ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * U x k * U y k := by
    rw [← hP]; unfold projImDiv
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply]
    apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
  have hdiff : 0 < m0sq - g ^ 2 := by linarith
  have hQQ_lim : Tendsto (fun eps : ℝ => coupledRealCorrQQ m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 ((m0sq / (m0sq - g ^ 2)) * projPerp N x y)) := by
    have hev : (fun eps : ℝ => coupledRealCorrQQ m0sq g eps D x y) =ᶠ[𝓝[>] 0]
        fun eps : ℝ => ∑ k : Fin N,
          (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U x k * U y k := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact (coupledReal_correlators_eps hm0 heps D
        (coupledActionReal_posDef_of_le hm0 heps hsub.le D) x y).2.1
    refine (tendsto_congr' hev).mpr ?_
    rw [hP_exp, Finset.mul_sum]
    refine tendsto_sum_finset Finset.univ _ _ fun k _ => ?_
    by_cases hk : μ k = 0
    · simp only [hk, mul_zero, zero_div, zero_mul, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [hk, ↓reduceIte, one_mul]
      have hden0 : (m0sq - g ^ 2) * μ k + m0sq * 0 ≠ 0 := by
        rw [mul_zero, add_zero]; exact mul_ne_zero hdiff.ne' hk
      have hc : Tendsto
          (fun eps : ℝ => m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps))
          (𝓝[>] 0) (𝓝 (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * 0))) :=
        Tendsto.mono_left (ContinuousAt.tendsto (continuousAt_const.div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hden0))
          nhdsWithin_le_nhds
      have hval : m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * 0) = m0sq / (m0sq - g ^ 2) := by
        rw [mul_zero, add_zero]; field_simp [hdiff.ne', hk]
      rw [hval] at hc
      simpa only [mul_assoc] using (hc.mul_const (U x k)).mul_const (U y k)
  have hEtaQ_lim : Tendsto (fun eps : ℝ => coupledRealCorrEtaQ m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 (-(g / (m0sq - g ^ 2)) * projPerp N x y)) := by
    have hev : (fun eps : ℝ => coupledRealCorrEtaQ m0sq g eps D x y) =ᶠ[𝓝[>] 0]
        fun eps : ℝ => -(g / m0sq) * coupledRealCorrQQ m0sq g eps D x y := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact (coupledReal_correlators_eps hm0 heps D
        (coupledActionReal_posDef_of_le hm0 heps hsub.le D) x y).2.2.1
    refine (tendsto_congr' hev).mpr ?_
    have hval : -(g / m0sq) * ((m0sq / (m0sq - g ^ 2)) * projPerp N x y) =
        -(g / (m0sq - g ^ 2)) * projPerp N x y := by field_simp [hm0.ne', hdiff.ne']
    rw [← hval]; exact hQQ_lim.const_mul _
  have hEtaEta_lim : Tendsto (fun eps : ℝ => coupledRealCorrEtaEta m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 ((1 / (m0sq - g ^ 2)) * (if x = y then (1 : ℝ) else 0) -
        g ^ 2 / (m0sq * (m0sq - g ^ 2) * (N : ℝ)))) := by
    have hev : (fun eps : ℝ => coupledRealCorrEtaEta m0sq g eps D x y) =ᶠ[𝓝[>] 0]
        fun eps : ℝ => (if x = y then 1 / m0sq else 0) +
          (g ^ 2 / m0sq ^ 2) * coupledRealCorrQQ m0sq g eps D x y := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact (coupledReal_correlators_eps hm0 heps D
        (coupledActionReal_posDef_of_le hm0 heps hsub.le D) x y).2.2.2.1
    refine (tendsto_congr' hev).mpr ?_
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hval : (if x = y then 1 / m0sq else 0) +
        (g ^ 2 / m0sq ^ 2) * ((m0sq / (m0sq - g ^ 2)) * projPerp N x y) =
        (1 / (m0sq - g ^ 2)) * (if x = y then (1 : ℝ) else 0) -
          g ^ 2 / (m0sq * (m0sq - g ^ 2) * (N : ℝ)) := by
      simp only [projPerp, Matrix.of_apply]
      split_ifs <;> field_simp [hm0.ne', hdiff.ne', hNpos.ne'] <;> ring
    rw [← hval]; exact tendsto_const_nhds.add (hQQ_lim.const_mul _)
  exact ⟨hQQ_lim, hEtaQ_lim, hEtaEta_lim⟩

/-- **Exact `ε → 0⁺` correlator limits for `coupledActionImag` (valid for ALL `g : ℝ`, `m0sq > 0`,
`N ≥ 1`, `im D = 1^⊥`).** -/
theorem coupledImag_correlators_tendsto {N M : ℕ} (hN : 0 < N) {m0sq : ℝ} (hm0 : 0 < m0sq)
    (g : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (x y : Fin N) :
    Tendsto (fun eps : ℝ => coupledImagCorrQQ m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 (((m0sq / (m0sq + g ^ 2)) * projPerp N x y : ℝ) : ℂ)) ∧
    Tendsto (fun eps : ℝ => coupledImagCorrEtaQ m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 (-(I * (g : ℂ) / ((m0sq + g ^ 2 : ℝ) : ℂ)) * (projPerp N x y : ℂ))) ∧
    Tendsto (fun eps : ℝ => coupledImagCorrEtaEta m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 ((((1 / (m0sq + g ^ 2)) * (if x = y then (1 : ℝ) else 0) +
        g ^ 2 / (m0sq * (m0sq + g ^ 2) * (N : ℝ)) : ℝ) : ℂ))) := by
  set μ := (cellOp_isHermitian 1 D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
  have hP : projImDiv 1 D = projPerp N := projImDiv_one_eq_projPerp hN D hIm_eq
  have hP_exp : projPerp N x y =
      ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * U x k * U y k := by
    rw [← hP]; unfold projImDiv
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.transpose_apply]
    apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
  have hsum_pos : 0 < m0sq + g ^ 2 := by positivity
  have hQQ_real_lim : Tendsto
      (fun eps : ℝ => ∑ k : Fin N,
        (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U x k * U y k)
      (𝓝[>] 0) (𝓝 ((m0sq / (m0sq + g ^ 2)) * projPerp N x y)) := by
    rw [hP_exp, Finset.mul_sum]
    refine tendsto_sum_finset Finset.univ _ _ fun k _ => ?_
    by_cases hk : μ k = 0
    · simp only [hk, mul_zero, zero_div, zero_mul, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [hk, ↓reduceIte, one_mul]
      have hden0 : (m0sq + g ^ 2) * μ k + m0sq * 0 ≠ 0 := by
        rw [mul_zero, add_zero]; exact mul_ne_zero hsum_pos.ne' hk
      have hc : Tendsto
          (fun eps : ℝ => m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps))
          (𝓝[>] 0) (𝓝 (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * 0))) :=
        Tendsto.mono_left (ContinuousAt.tendsto (continuousAt_const.div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hden0))
          nhdsWithin_le_nhds
      have hval : m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * 0) = m0sq / (m0sq + g ^ 2) := by
        rw [mul_zero, add_zero]; field_simp [hsum_pos.ne', hk]
      rw [hval] at hc
      simpa only [mul_assoc] using (hc.mul_const (U x k)).mul_const (U y k)
  have hQQ_lim : Tendsto (fun eps : ℝ => coupledImagCorrQQ m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 (((m0sq / (m0sq + g ^ 2)) * projPerp N x y : ℝ) : ℂ)) := by
    have hev : (fun eps : ℝ => coupledImagCorrQQ m0sq g eps D x y) =ᶠ[𝓝[>] 0]
        fun eps : ℝ => ((∑ k : Fin N,
          (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U x k * U y k : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact (coupledImag_correlators_eps hm0 heps g D x y).2.1
    exact (tendsto_congr' hev).mpr (Complex.continuous_ofReal.continuousAt.tendsto.comp hQQ_real_lim)
  have hEtaQ_lim : Tendsto (fun eps : ℝ => coupledImagCorrEtaQ m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 (-(I * (g : ℂ) / ((m0sq + g ^ 2 : ℝ) : ℂ)) * (projPerp N x y : ℂ))) := by
    have hev : (fun eps : ℝ => coupledImagCorrEtaQ m0sq g eps D x y) =ᶠ[𝓝[>] 0]
        fun eps : ℝ => -(I * (g : ℂ) / (m0sq : ℂ)) * coupledImagCorrQQ m0sq g eps D x y := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      obtain ⟨_, h1, h2, _, _⟩ := coupledImag_correlators_eps hm0 heps g D x y
      rw [h1, h2]
    refine (tendsto_congr' hev).mpr ?_
    have hm0c : (m0sq : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0.ne'
    have hsc : ((m0sq + g ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum_pos.ne'
    have hval : -(I * (g : ℂ) / (m0sq : ℂ)) * (((m0sq / (m0sq + g ^ 2)) * projPerp N x y : ℝ) : ℂ) =
        -(I * (g : ℂ) / ((m0sq + g ^ 2 : ℝ) : ℂ)) * (projPerp N x y : ℂ) := by
      push_cast; field_simp [hm0c, hsc]
    rw [← hval]; exact hQQ_lim.const_mul _
  have hEtaEta_lim : Tendsto (fun eps : ℝ => coupledImagCorrEtaEta m0sq g eps D x y) (𝓝[>] 0)
      (𝓝 ((((1 / (m0sq + g ^ 2)) * (if x = y then (1 : ℝ) else 0) +
        g ^ 2 / (m0sq * (m0sq + g ^ 2) * (N : ℝ)) : ℝ) : ℂ))) := by
    have hev : (fun eps : ℝ => coupledImagCorrEtaEta m0sq g eps D x y) =ᶠ[𝓝[>] 0]
        fun eps : ℝ => (((if x = y then 1 / m0sq else 0) -
          (g ^ 2 / m0sq ^ 2) * (∑ k : Fin N,
            (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U x k * U y k) : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact (coupledImag_correlators_eps hm0 heps g D x y).2.2.2.1
    refine (tendsto_congr' hev).mpr ?_
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hval : (if x = y then 1 / m0sq else 0) -
        (g ^ 2 / m0sq ^ 2) * ((m0sq / (m0sq + g ^ 2)) * projPerp N x y) =
        (1 / (m0sq + g ^ 2)) * (if x = y then (1 : ℝ) else 0) +
          g ^ 2 / (m0sq * (m0sq + g ^ 2) * (N : ℝ)) := by
      simp only [projPerp, Matrix.of_apply]
      split_ifs <;> field_simp [hm0.ne', hsum_pos.ne', hNpos.ne'] <;> ring
    have hreal : Tendsto (fun eps : ℝ => (if x = y then 1 / m0sq else 0) -
          (g ^ 2 / m0sq ^ 2) * (∑ k : Fin N,
            (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U x k * U y k))
        (𝓝[>] 0)
        (𝓝 ((1 / (m0sq + g ^ 2)) * (if x = y then (1 : ℝ) else 0) +
          g ^ 2 / (m0sq * (m0sq + g ^ 2) * (N : ℝ)))) := by
      rw [← hval]; exact tendsto_const_nhds.sub (hQQ_real_lim.const_mul _)
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact ⟨hQQ_lim, hEtaQ_lim, hEtaEta_lim⟩

/-- **Direct unregularized (`eps = 0`) coupled correlators on the open chain `chainDiv N` (`N ≥ 2`):**
Because `ker (chainDiv N) = {0}`, for every `N ≥ 2`, `m0sq > 0`, and `g² < m0sq`, the unregularized
`eps = 0` real-coupled Gaussian integral converges directly with `Z_0 > 0` and exact correlators
matching the `eps → 0⁺` limit — contrasted with `cycleDiv N`, whose `eps = 0` action vanishes at
`(η = 0, L = 1)` while sharing the identical `eps → 0⁺` `⟨q_x q_y⟩` correlator limit. -/
theorem chainDiv_eps_zero_and_cycleDiv_comparison {N : ℕ} (hN : 2 ≤ N) [NeZero N]
    {m0sq g : ℝ} (hm0 : 0 < m0sq) (hsub : g ^ 2 < m0sq) (x y : Fin N) :
    (0 < coupledRealZ m0sq g 0 (chainDiv N) ∧
      coupledRealCorrQQ m0sq g 0 (chainDiv N) x y =
        (m0sq / (m0sq - g ^ 2)) * projPerp N x y ∧
      coupledRealCorrEtaQ m0sq g 0 (chainDiv N) x y =
        -(g / (m0sq - g ^ 2)) * projPerp N x y ∧
      coupledRealCorrEtaEta m0sq g 0 (chainDiv N) x y =
        (1 / (m0sq - g ^ 2)) * (if x = y then (1 : ℝ) else 0) -
          g ^ 2 / (m0sq * (m0sq - g ^ 2) * (N : ℝ))) ∧
    ((fun _ : Fin N => (1 : ℝ)) ≠ 0 ∧
      coupledActionReal m0sq g 0 (cycleDiv N) 0 (fun _ : Fin N => 1) = 0) ∧
    (Tendsto (fun eps : ℝ => coupledRealCorrQQ m0sq g eps (cycleDiv N) x y) (𝓝[>] 0)
      (𝓝 ((m0sq / (m0sq - g ^ 2)) * projPerp N x y))) := by
  set c_eff : ℝ := 1 - g ^ 2 / m0sq
  have hc_pos : 0 < c_eff := by have : g ^ 2 / m0sq < 1 := (div_lt_one hm0).mpr hsub; linarith
  have hdiff : 0 < m0sq - g ^ 2 := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set D := chainDiv N
  have hCpos : ∀ j : Fin (N - 1), 0 < (marginalLOp_isHermitian c_eff 0 D).eigenvalues j :=
    marginalLOp_eigenvalues_pos_of_posDef D fun L hL => by
      rw [marginalLOp_quad, mul_zero, zero_mul, add_zero]
      have hquad : dotProduct (D *ᵥ L) (D *ᵥ L) = dotProduct L ((Dᵀ * D) *ᵥ L) := by
        symm; rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
      rw [hquad]
      exact mul_pos (by positivity) ((chainDiv_transpose_mul_self hN).2 L hL)
  obtain ⟨hZpos, hQQ_L, hEtaQ_rel, hEtaEta_rel⟩ :=
    coupledReal_moments_from_L_marginal hm0 D hCpos x y
  have hC_eq_div : ∀ L : Fin (N - 1) → ℝ,
      dotProduct L (marginalLOp c_eff 0 D *ᵥ L) = divActionEps ((1 / 2 : ℝ) * c_eff) 0 D L := fun L => by
    rw [marginalLOp_quad]; simp [divActionEps]
  obtain ⟨_, hchain0⟩ := chainDiv_eps_zero_correlator hN (show 0 < (1 / 2 : ℝ) * c_eff by positivity) x y
  have hQQ : coupledRealCorrQQ m0sq g 0 D x y = (m0sq / (m0sq - g ^ 2)) * projPerp N x y := by
    have hnum : (fun L : Fin (N - 1) → ℝ =>
        (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-dotProduct L (marginalLOp c_eff 0 D *ᵥ L))) =
        fun L => (D *ᵥ L) x * (D *ᵥ L) y * Real.exp (-divActionEps ((1 / 2 : ℝ) * c_eff) 0 D L) :=
      funext fun L => by rw [hC_eq_div L]
    have hden : (fun L : Fin (N - 1) → ℝ => Real.exp (-dotProduct L (marginalLOp c_eff 0 D *ᵥ L))) =
        fun L => Real.exp (-divActionEps ((1 / 2 : ℝ) * c_eff) 0 D L) :=
      funext fun L => by rw [hC_eq_div L]
    rw [hQQ_L, hnum, hden, hchain0]
    have hPxy : projPerp N x y = (if x = y then (1 : ℝ) else 0) - 1 / (N : ℝ) := rfl
    rw [hPxy]; simp only [zeroFluxCorr, c_eff]
    split_ifs <;> field_simp [hm0.ne', hdiff.ne', hNpos.ne']
  have hEtaQ : coupledRealCorrEtaQ m0sq g 0 D x y = -(g / (m0sq - g ^ 2)) * projPerp N x y := by
    rw [hEtaQ_rel, hQQ]; field_simp [hm0.ne', hdiff.ne']
  have hEtaEta : coupledRealCorrEtaEta m0sq g 0 D x y =
      (1 / (m0sq - g ^ 2)) * (if x = y then (1 : ℝ) else 0) -
        g ^ 2 / (m0sq * (m0sq - g ^ 2) * (N : ℝ)) := by
    rw [hEtaEta_rel, hQQ]; simp only [projPerp, Matrix.of_apply]
    split_ifs <;> field_simp [hm0.ne', hdiff.ne', hNpos.ne'] <;> ring
  have hcyc_ker : cycleDiv N *ᵥ (fun _ : Fin N => (1 : ℝ)) = 0 :=
    ((cycleDiv_range_and_ker hN).2.1 (fun _ => 1)).mpr fun _ _ => rfl
  refine ⟨⟨hZpos, hQQ, hEtaQ, hEtaEta⟩,
    ⟨((cycleDiv_range_and_ker hN).2.2 1).1, by simp [coupledActionReal, hcyc_ker]⟩,
    (coupledReal_correlators_tendsto (by omega) hm0 hsub (cycleDiv N)
      (cycleDiv_range_and_ker hN).1 x y).1⟩

/-! ============================================================================
## Section 3: Subvolume vs. Full-Volume Susceptibility, Limits & Chiral Screening
============================================================================ -/

/-- Real-coupled subvolume topological susceptibility on a window `W ⊆ Fin N`:
`χ_W(ε) = ⟨(∑_{i ∈ W} (D L)_i)²⟩_ε / |W|`. (Intended for `W.Nonempty`.) -/
def coupledSuscRealEps {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (W : Finset (Fin N)) : ℝ :=
  ((∫ p : (Fin N → ℝ) × (Fin M → ℝ),
      (∑ i ∈ W, (D *ᵥ p.2) i) ^ 2 * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) /
    coupledRealZ m0sq g eps D) / (W.card : ℝ)

/-- Imaginary-coupled subvolume topological susceptibility on a window `W ⊆ Fin N`:
`χ^I_W(ε) = ⟨(∑_{i ∈ W} (D L)_i)²⟩^I_ε / |W|`. (Intended for `W.Nonempty`.) -/
def coupledSuscImagEps {N M : ℕ} (m0sq g eps : ℝ) (D : Matrix (Fin N) (Fin M) ℝ)
    (W : Finset (Fin N)) : ℂ :=
  ((∫ p : (Fin N → ℝ) × (Fin M → ℝ),
      ((∑ i ∈ W, (D *ᵥ p.2) i : ℝ) : ℂ) ^ 2 *
        Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) /
    coupledImagZ m0sq g eps D) / (W.card : ℂ)

/-- Exact limiting subvolume susceptibility formula `κ * (1 - M_W / N)` with coupling factor `κ`. -/
def coupledSuscLim (kappa : ℝ) (N M_W : ℕ) : ℝ :=
  kappa * (1 - (M_W : ℝ) / (N : ℝ))

/-- **Exact full-volume vanishing (`W = Finset.univ`):**
Whenever `im D ⊆ 1^⊥`, both `coupledSuscRealEps` and `coupledSuscImagEps` on `Finset.univ`
equal `0` identically for all `(m0sq, g, eps)` (representing a genuine normalized Gaussian
expectation value in every convergent regime with `Z > 0` and `N ≥ 1`, and holding formally via
Lean's `0 / 0 = 0` if `Z = 0` or `N = 0`). -/
theorem coupled_fullVolume_susc_eq_zero {N M : ℕ} (m0sq g eps : ℝ)
    (D : Matrix (Fin N) (Fin M) ℝ) (hIm : ∀ L : Fin M → ℝ, ∑ i : Fin N, (D *ᵥ L) i = 0) :
    coupledSuscRealEps m0sq g eps D Finset.univ = 0 ∧
    coupledSuscImagEps m0sq g eps D Finset.univ = 0 := by
  simp [coupledSuscRealEps, coupledSuscImagEps, hIm]

/-- **Exact finite-`ε` spectral formulas for `coupledSuscRealEps` and `coupledSuscImagEps`
(`m0sq > 0`, `eps > 0`):** real-coupled under strict positive definiteness of `coupledActionReal`;
imaginary-coupled for all `g : ℝ` (intended for `W.Nonempty`; at `W = ∅` both sides reduce to `0`
via `/ 0 = 0`). -/
theorem coupled_susc_eq_spectral {N M : ℕ} {m0sq g eps : ℝ} (hm0 : 0 < m0sq) (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ) (W : Finset (Fin N)) :
    let μ := (cellOp_isHermitian 1 D).eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
    ((∀ (eta : Fin N → ℝ) (L : Fin M → ℝ),
        (eta ≠ 0 ∨ L ≠ 0) → 0 < coupledActionReal m0sq g eps D eta L) →
      coupledSuscRealEps m0sq g eps D W =
        (1 / (W.card : ℝ)) * ∑ k : Fin N,
          (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2) ∧
    coupledSuscImagEps m0sq g eps D W =
      (((1 / (W.card : ℝ)) * ∑ k : Fin N,
        (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2 : ℝ) : ℂ) := by
  intro μ U
  constructor
  · intro hpd
    have hCpos : ∀ j : Fin M,
        0 < (marginalLOp_isHermitian (1 - g ^ 2 / m0sq) eps D).eigenvalues j :=
      marginalLOp_eigenvalues_pos_of_posDef D (marginalLOp_posDef_of_coupledReal_posDef hm0 D hpd)
    unfold coupledSuscRealEps
    have hexp : (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
        (∑ i ∈ W, (D *ᵥ p.2) i) ^ 2 * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) =
        fun p => ∑ i ∈ W, ∑ j ∈ W,
          ((D *ᵥ p.2) i * (D *ᵥ p.2) j * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) := by
      funext p; rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
    rw [hexp, integral_sum_fin W fun i _ => integrable_sum_fin W fun j _ =>
      (integrable_coupledReal_moments hm0 D hCpos i j).2.1]
    have hinner : ∀ i ∈ W,
        (∫ p : (Fin N → ℝ) × (Fin M → ℝ), ∑ j ∈ W,
            (D *ᵥ p.2) i * (D *ᵥ p.2) j * Real.exp (-coupledActionReal m0sq g eps D p.1 p.2)) /
          coupledRealZ m0sq g eps D =
        ∑ j ∈ W, ∑ k : Fin N,
          (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U i k * U j k := fun i _ => by
      rw [integral_sum_fin W fun j _ => (integrable_coupledReal_moments hm0 D hCpos i j).2.1,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => (coupledReal_correlators_eps hm0 heps D hpd i j).2.1
    rw [Finset.sum_div, Finset.sum_congr rfl hinner]
    have hsum : ∑ i ∈ W, ∑ j ∈ W, ∑ k : Fin N,
        (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U i k * U j k =
        ∑ k : Fin N,
          (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2 := by
      trans ∑ i ∈ W, ∑ k : Fin N,
          (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U i k * ∑ j ∈ W, U j k
      · apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
        calc ∑ x ∈ W, (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U x k * ∑ j ∈ W, U j k
            = (∑ x ∈ W, (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * U x k) * ∑ j ∈ W, U j k := by
                rw [Finset.sum_mul]
          _ = (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2 := by
                rw [← Finset.mul_sum, mul_assoc, ← sq (∑ i ∈ W, U i k)]
    rw [hsum, div_eq_mul_inv, mul_comm, one_div]
  · unfold coupledSuscImagEps
    have hint_ij : ∀ i j : Fin N, Integrable (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
        ((D *ᵥ p.2) i : ℂ) * ((D *ᵥ p.2) j : ℂ) *
          Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) := fun i j =>
      (integrable_coupledImag_moments hm0 heps g D i j).2.1
    have hexp : (fun p : (Fin N → ℝ) × (Fin M → ℝ) =>
        ((∑ i ∈ W, (D *ᵥ p.2) i : ℝ) : ℂ) ^ 2 *
          Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) =
        fun p => ∑ i ∈ W, ∑ j ∈ W,
          (((D *ᵥ p.2) i : ℂ) * ((D *ᵥ p.2) j : ℂ) *
            Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) := by
      funext p; push_cast; rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_mul]
    rw [hexp, integral_sum_fin_complex W fun i _ =>
      integrable_sum_fin_complex W fun j _ => hint_ij i j]
    have hinner : ∀ i ∈ W,
        (∫ p : (Fin N → ℝ) × (Fin M → ℝ), ∑ j ∈ W,
            ((D *ᵥ p.2) i : ℂ) * ((D *ᵥ p.2) j : ℂ) *
              Complex.exp (-coupledActionImag m0sq g eps D p.1 p.2)) /
          coupledImagZ m0sq g eps D =
        ((∑ j ∈ W, ∑ k : Fin N,
          (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U i k * U j k : ℝ) : ℂ) := fun i _ => by
      rw [integral_sum_fin_complex W fun j _ => hint_ij i j, Finset.sum_div,
        Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun j _ => (coupledImag_correlators_eps hm0 heps g D i j).2.1
    rw [Finset.sum_div, Finset.sum_congr rfl hinner, ← Complex.ofReal_sum]
    have hsum : ∑ i ∈ W, ∑ j ∈ W, ∑ k : Fin N,
        (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U i k * U j k =
        ∑ k : Fin N,
          (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2 := by
      trans ∑ i ∈ W, ∑ k : Fin N,
          (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U i k * ∑ j ∈ W, U j k
      · apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _; rw [Finset.mul_sum]
      · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
        calc ∑ x ∈ W, (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U x k * ∑ j ∈ W, U j k
            = (∑ x ∈ W, (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * U x k) * ∑ j ∈ W, U j k := by
                rw [Finset.sum_mul]
          _ = (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2 := by
                rw [← Finset.mul_sum, mul_assoc, ← sq (∑ i ∈ W, U i k)]
    rw [hsum]; push_cast; ring

/-- **Boundary-cut upper bound (`0 ≤ χ_W(eps) ≤ ‖Dᵀ 1_W‖² / (eps * |W|)`):**
For `m0sq > 0`, `eps > 0`, and any nonempty `W : Finset (Fin N)`:
1. Real-coupled (`g² ≤ m0sq`): `0 ≤ coupledSuscRealEps ≤ ‖Dᵀ 1_W‖² / (eps * |W|)`, with exact
   equality at the critical point `g² = m0sq`.
2. Imaginary-coupled (all `g : ℝ`): `0 ≤ (coupledSuscImagEps).re ≤ ‖Dᵀ 1_W‖² / (eps * |W|)` and
   `(coupledSuscImagEps).im = 0`. -/
theorem coupled_susc_boundary_bound {N M : ℕ} {m0sq g eps : ℝ} (hm0 : 0 < m0sq) (heps : 0 < eps)
    (D : Matrix (Fin N) (Fin M) ℝ) (W : Finset (Fin N)) (hW : W.Nonempty) :
    let indW : Fin N → ℝ := fun i => if i ∈ W then 1 else 0
    let bdrySq : ℝ := dotProduct (Dᵀ *ᵥ indW) (Dᵀ *ᵥ indW)
    (g ^ 2 ≤ m0sq →
      0 ≤ coupledSuscRealEps m0sq g eps D W ∧
      coupledSuscRealEps m0sq g eps D W ≤ bdrySq / (eps * (W.card : ℝ)) ∧
      (g ^ 2 = m0sq → coupledSuscRealEps m0sq g eps D W = bdrySq / (eps * (W.card : ℝ)))) ∧
    (0 ≤ (coupledSuscImagEps m0sq g eps D W).re ∧
      (coupledSuscImagEps m0sq g eps D W).im = 0 ∧
      (coupledSuscImagEps m0sq g eps D W).re ≤ bdrySq / (eps * (W.card : ℝ))) := by
  intro indW bdrySq
  set μ := (cellOp_isHermitian 1 D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
  have hBnonneg : ∀ k : Fin N, 0 ≤ μ k := cellOp_eigenvalues_nonneg zero_le_one D
  have hWpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW.card_pos
  have hbdry_spec : ∑ k : Fin N, μ k * (∑ i ∈ W, U i k) ^ 2 = bdrySq := by
    have hBspec : D * Dᵀ = U * Matrix.diagonal μ * Uᵀ := by
      have hs := (cellOp_isHermitian 1 D).spectral_theorem
      simpa [cellOp, μ, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hs
    have hquad : bdrySq = dotProduct indW ((D * Dᵀ) *ᵥ indW) := by
      symm; simp only [bdrySq]; rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
    rw [hquad, hBspec]
    have h1 : dotProduct indW ((U * Matrix.diagonal μ * Uᵀ) *ᵥ indW) =
        dotProduct (Uᵀ *ᵥ indW) (Matrix.diagonal μ *ᵥ (Uᵀ *ᵥ indW)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
    rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl; intro k _
    have hcomp : (Uᵀ *ᵥ indW) k = ∑ i ∈ W, U i k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, indW, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter]
    rw [hcomp]; ring
  have hspec := coupled_susc_eq_spectral (g := g) hm0 heps D W
  constructor
  · intro hle
    rw [hspec.1 (coupledActionReal_posDef_of_le hm0 heps hle D)]
    refine ⟨?_, ?_, ?_⟩
    · apply mul_nonneg (by positivity)
      refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _)
      exact div_nonneg (mul_nonneg hm0.le (hBnonneg k))
        (add_nonneg (mul_nonneg (by linarith) (hBnonneg k)) (mul_pos hm0 heps).le)
    · calc (1 / (W.card : ℝ)) * ∑ k : Fin N,
            (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2
          ≤ (1 / (W.card : ℝ)) * ∑ k : Fin N, (μ k / eps) * (∑ i ∈ W, U i k) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hden : m0sq * eps ≤ (m0sq - g ^ 2) * μ k + m0sq * eps := by
              have : 0 ≤ (m0sq - g ^ 2) * μ k := mul_nonneg (by linarith) (hBnonneg k); linarith
            calc m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)
                ≤ m0sq * μ k / (m0sq * eps) :=
                  div_le_div_of_nonneg_left (mul_nonneg hm0.le (hBnonneg k)) (mul_pos hm0 heps) hden
              _ = μ k / eps := by field_simp [hm0.ne', heps.ne']
        _ = bdrySq / (eps * (W.card : ℝ)) := by
            rw [← hbdry_spec]
            have : ∑ k : Fin N, (μ k / eps) * (∑ i ∈ W, U i k) ^ 2 =
                (1 / eps) * ∑ k : Fin N, μ k * (∑ i ∈ W, U i k) ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
            rw [this]; field_simp [heps.ne', hWpos.ne']
    · intro hcrit
      rw [← hbdry_spec]
      have hrew : ∑ k : Fin N,
          (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2 =
          (1 / eps) * ∑ k : Fin N, μ k * (∑ i ∈ W, U i k) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
        rw [hcrit, sub_self, zero_mul, zero_add]; field_simp [hm0.ne', heps.ne']
      rw [hrew]; field_simp [heps.ne', hWpos.ne']
  · rw [hspec.2, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl, ?_⟩
    · apply mul_nonneg (by positivity)
      refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ (sq_nonneg _)
      exact div_nonneg (mul_nonneg hm0.le (hBnonneg k))
        (add_nonneg (mul_nonneg (by positivity) (hBnonneg k)) (mul_pos hm0 heps).le)
    · calc (1 / (W.card : ℝ)) * ∑ k : Fin N,
            (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2
          ≤ (1 / (W.card : ℝ)) * ∑ k : Fin N, (μ k / eps) * (∑ i ∈ W, U i k) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hden : m0sq * eps ≤ (m0sq + g ^ 2) * μ k + m0sq * eps := by
              have : 0 ≤ (m0sq + g ^ 2) * μ k := mul_nonneg (by positivity) (hBnonneg k); linarith
            calc m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)
                ≤ m0sq * μ k / (m0sq * eps) :=
                  div_le_div_of_nonneg_left (mul_nonneg hm0.le (hBnonneg k)) (mul_pos hm0 heps) hden
              _ = μ k / eps := by field_simp [hm0.ne', heps.ne']
        _ = bdrySq / (eps * (W.card : ℝ)) := by
            rw [← hbdry_spec]
            have : ∑ k : Fin N, (μ k / eps) * (∑ i ∈ W, U i k) ^ 2 =
                (1 / eps) * ∑ k : Fin N, μ k * (∑ i ∈ W, U i k) ^ 2 := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
            rw [this]; field_simp [heps.ne', hWpos.ne']

/-- **Exact `ε → 0⁺` subvolume susceptibility limits, enhancement, critical blow-up, and chiral
screening:**
For `N ≥ 1`, `im D = 1^⊥`, `m0sq > 0`, and nonempty `W : Finset (Fin N)`:
1. Real-coupled (`g² < m0sq`): `coupledSuscRealEps → (m0sq / (m0sq - g²)) (1 - |W|/N)`, strictly
   enhanced over `1 - |W|/N` when `g ≠ 0, |W| < N`.
2. Real-coupled critical point (`g² = m0sq`, `|W| < N`): `coupledSuscRealEps → +∞` as `eps → 0⁺`.
3. Imaginary-coupled (all `g : ℝ`): `coupledSuscImagEps → ((m0sq / (m0sq + g²)) (1 - |W|/N) : ℂ)`,
   strictly screened below `1 - |W|/N` when `g ≠ 0, |W| < N`, tending to `0` as `m0sq → 0⁺` for
   `g ≠ 0` while remaining `1 - |W|/N` at `g = 0`. -/
theorem coupled_susc_tendsto_and_screening {N M : ℕ} (hN : 0 < N) {m0sq g : ℝ} (hm0 : 0 < m0sq)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm_eq : ∀ q : Fin N → ℝ, (∃ L : Fin M → ℝ, D *ᵥ L = q) ↔ ∑ z : Fin N, q z = 0)
    (W : Finset (Fin N)) (hW : W.Nonempty) :
    (g ^ 2 < m0sq →
      Tendsto (fun eps : ℝ => coupledSuscRealEps m0sq g eps D W) (𝓝[>] 0)
        (𝓝 (coupledSuscLim (m0sq / (m0sq - g ^ 2)) N W.card)) ∧
      (g ≠ 0 → W.card < N →
        coupledSuscLim 1 N W.card < coupledSuscLim (m0sq / (m0sq - g ^ 2)) N W.card)) ∧
    (g ^ 2 = m0sq → W.card < N →
      Tendsto (fun eps : ℝ => coupledSuscRealEps m0sq g eps D W) (𝓝[>] 0) atTop) ∧
    (Tendsto (fun eps : ℝ => coupledSuscImagEps m0sq g eps D W) (𝓝[>] 0)
      (𝓝 ((coupledSuscLim (m0sq / (m0sq + g ^ 2)) N W.card : ℝ) : ℂ)) ∧
      (g ≠ 0 → W.card < N →
        coupledSuscLim (m0sq / (m0sq + g ^ 2)) N W.card < coupledSuscLim 1 N W.card) ∧
      (g ≠ 0 →
        Tendsto (fun a : ℝ => coupledSuscLim (a / (a + g ^ 2)) N W.card) (𝓝[>] 0) (𝓝 0)) ∧
      (g = 0 → ∀ a : ℝ, 0 < a →
        coupledSuscLim (a / (a + g ^ 2)) N W.card = 1 - (W.card : ℝ) / (N : ℝ))) := by
  set μ := (cellOp_isHermitian 1 D).eigenvalues
  set U : Matrix (Fin N) (Fin N) ℝ := ↑(cellOp_isHermitian 1 D).eigenvectorUnitary
  have hWpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr hW.card_pos
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hproj : ∑ k : Fin N, (if μ k = 0 then (0 : ℝ) else 1) * (∑ i ∈ W, U i k) ^ 2 =
      (W.card : ℝ) * (1 - (W.card : ℝ) / (N : ℝ)) :=
    window_proj_sum_sq hN zero_lt_one D hIm_eq W
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsub
    have hdiff : 0 < m0sq - g ^ 2 := by linarith
    constructor
    · have hev : (fun eps : ℝ => coupledSuscRealEps m0sq g eps D W) =ᶠ[𝓝[>] 0]
          fun eps : ℝ => (1 / (W.card : ℝ)) * ∑ k : Fin N,
            (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with eps heps
        exact (coupled_susc_eq_spectral hm0 heps D W).1
          (coupledActionReal_posDef_of_le hm0 heps hsub.le D)
      refine (tendsto_congr' hev).mpr ?_
      have htarget : coupledSuscLim (m0sq / (m0sq - g ^ 2)) N W.card =
          (1 / (W.card : ℝ)) * ∑ k : Fin N,
            ((m0sq / (m0sq - g ^ 2)) * (if μ k = 0 then (0 : ℝ) else 1)) * (∑ i ∈ W, U i k) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, hproj]; unfold coupledSuscLim; field_simp [hWpos.ne']
      rw [htarget]
      apply Tendsto.const_mul
      refine tendsto_sum_finset Finset.univ _ _ fun k _ => ?_
      by_cases hk : μ k = 0
      · simp only [hk, mul_zero, zero_div, zero_mul, ↓reduceIte]; exact tendsto_const_nhds
      · simp only [hk, ↓reduceIte, mul_one]
        have hden0 : (m0sq - g ^ 2) * μ k + m0sq * 0 ≠ 0 := by
          rw [mul_zero, add_zero]; exact mul_ne_zero hdiff.ne' hk
        have hc : Tendsto
            (fun eps : ℝ => m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * eps))
            (𝓝[>] 0) (𝓝 (m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * 0))) :=
          Tendsto.mono_left (ContinuousAt.tendsto (continuousAt_const.div
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hden0))
            nhdsWithin_le_nhds
        have hval : m0sq * μ k / ((m0sq - g ^ 2) * μ k + m0sq * 0) = m0sq / (m0sq - g ^ 2) := by
          rw [mul_zero, add_zero]; field_simp [hdiff.ne', hk]
        rw [hval] at hc; exact hc.mul_const _
    · intro hg hWlt; unfold coupledSuscLim
      have hfac : 0 < 1 - (W.card : ℝ) / (N : ℝ) := by
        have : (W.card : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hWlt); linarith
      have hgt1 : 1 < m0sq / (m0sq - g ^ 2) :=
        (one_lt_div hdiff).mpr (by nlinarith [sq_pos_of_ne_zero hg])
      nlinarith
  · intro hcrit hWlt
    let indW : Fin N → ℝ := fun i => if i ∈ W then 1 else 0
    have hbdry_pos : 0 < dotProduct (Dᵀ *ᵥ indW) (Dᵀ *ᵥ indW) := by
      have hne : Dᵀ *ᵥ indW ≠ 0 := by
        intro h0
        have hconst : ∀ i j : Fin N, indW i = indW j := by
          intro i j
          let q : Fin N → ℝ := fun z => (if z = i then 1 else 0) - (if z = j then 1 else 0)
          have hq0 : ∑ z : Fin N, q z = 0 := by simp [q, Finset.sum_sub_distrib]
          obtain ⟨L, hL⟩ := (hIm_eq q).mpr hq0
          have hdot : dotProduct q indW = 0 := by
            rw [← hL, dotProduct_comm, dotProduct_mulVec_transpose, h0, zero_dotProduct]
          have hval : dotProduct q indW = indW i - indW j := by
            simp [q, dotProduct, sub_mul, Finset.sum_sub_distrib]
          linarith
        obtain ⟨i0, hi0⟩ := hW
        have hnotall : ∃ j0 : Fin N, j0 ∉ W := by
          by_contra hall; push Not at hall
          have hWeq : W = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
          rw [hWeq, Finset.card_univ, Fintype.card_fin] at hWlt; exact lt_irrefl N hWlt
        obtain ⟨j0, hj0⟩ := hnotall
        have heq := hconst i0 j0; simp [indW, hi0, hj0] at heq
      obtain ⟨e, he⟩ : ∃ e : Fin M, (Dᵀ *ᵥ indW) e ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      exact lt_of_lt_of_le (mul_self_pos.mpr he)
        (Finset.single_le_sum (fun j _ => mul_self_nonneg _) (Finset.mem_univ e))
    have hev : (fun eps : ℝ => coupledSuscRealEps m0sq g eps D W) =ᶠ[𝓝[>] 0]
        fun eps : ℝ => (dotProduct (Dᵀ *ᵥ indW) (Dᵀ *ᵥ indW) / (W.card : ℝ)) * eps⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      have heps' : 0 < eps := Set.mem_Ioi.mp heps
      have h := ((coupled_susc_boundary_bound hm0 heps' D W hW).1 hcrit.le).2.2 hcrit
      rw [h]; simp only [indW]; field_simp [heps'.ne', hWpos.ne']
    exact (tendsto_congr' hev).mpr
      (Filter.Tendsto.const_mul_atTop (div_pos hbdry_pos hWpos) tendsto_inv_nhdsGT_zero)
  · have hsum_pos : 0 < m0sq + g ^ 2 := by positivity
    have hev : (fun eps : ℝ => coupledSuscImagEps m0sq g eps D W) =ᶠ[𝓝[>] 0]
        fun eps : ℝ => (((1 / (W.card : ℝ)) * ∑ k : Fin N,
          (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2 : ℝ) : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with eps heps
      exact (coupled_susc_eq_spectral hm0 heps D W).2
    refine (tendsto_congr' hev).mpr ?_
    have htarget : coupledSuscLim (m0sq / (m0sq + g ^ 2)) N W.card =
        (1 / (W.card : ℝ)) * ∑ k : Fin N,
          ((m0sq / (m0sq + g ^ 2)) * (if μ k = 0 then (0 : ℝ) else 1)) * (∑ i ∈ W, U i k) ^ 2 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hproj]; unfold coupledSuscLim; field_simp [hWpos.ne']
    have hreal : Tendsto (fun eps : ℝ => (1 / (W.card : ℝ)) * ∑ k : Fin N,
          (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps)) * (∑ i ∈ W, U i k) ^ 2)
        (𝓝[>] 0) (𝓝 (coupledSuscLim (m0sq / (m0sq + g ^ 2)) N W.card)) := by
      rw [htarget]
      apply Tendsto.const_mul
      refine tendsto_sum_finset Finset.univ _ _ fun k _ => ?_
      by_cases hk : μ k = 0
      · simp only [hk, mul_zero, zero_div, zero_mul, ↓reduceIte]; exact tendsto_const_nhds
      · simp only [hk, ↓reduceIte, mul_one]
        have hden0 : (m0sq + g ^ 2) * μ k + m0sq * 0 ≠ 0 := by
          rw [mul_zero, add_zero]; exact mul_ne_zero hsum_pos.ne' hk
        have hc : Tendsto
            (fun eps : ℝ => m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * eps))
            (𝓝[>] 0) (𝓝 (m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * 0))) :=
          Tendsto.mono_left (ContinuousAt.tendsto (continuousAt_const.div
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) hden0))
            nhdsWithin_le_nhds
        have hval : m0sq * μ k / ((m0sq + g ^ 2) * μ k + m0sq * 0) = m0sq / (m0sq + g ^ 2) := by
          rw [mul_zero, add_zero]; field_simp [hsum_pos.ne', hk]
        rw [hval] at hc; exact hc.mul_const _
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  · intro hg hWlt; unfold coupledSuscLim
    have hfac : 0 < 1 - (W.card : ℝ) / (N : ℝ) := by
      have : (W.card : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by exact_mod_cast hWlt); linarith
    have hlt1 : m0sq / (m0sq + g ^ 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [sq_pos_of_ne_zero hg])
    nlinarith
  · intro hg; unfold coupledSuscLim
    have hg2 : 0 < g ^ 2 := sq_pos_of_ne_zero hg
    have hden0 : (0 : ℝ) + g ^ 2 ≠ 0 := by linarith
    have hc : Tendsto (fun a : ℝ => (a / (a + g ^ 2)) * (1 - (W.card : ℝ) / (N : ℝ)))
        (𝓝[>] 0) (𝓝 ((0 / (0 + g ^ 2)) * (1 - (W.card : ℝ) / (N : ℝ)))) :=
      Tendsto.mono_left (ContinuousAt.tendsto ((continuousAt_id.div
        (continuousAt_id.add continuousAt_const) hden0).mul continuousAt_const))
        nhdsWithin_le_nhds
    simpa using hc
  · intro hg a ha; unfold coupledSuscLim; simp [hg, div_self ha.ne']

/-- Exact boundary-edge norm squared on `chainDiv N` for any proper nonempty initial window
`initWindow N M_W` (`1 ≤ M_W < N`): `‖(chainDiv N)ᵀ 1_{initWindow N M_W}‖² = 1`. -/
lemma chainDiv_transpose_initWindow_norm_sq {N M_W : ℕ} (hMpos : 1 ≤ M_W) (hMlt : M_W < N) :
    let indW : Fin N → ℝ := fun i => if i ∈ initWindow N M_W then 1 else 0
    dotProduct ((chainDiv N)ᵀ *ᵥ indW) ((chainDiv N)ᵀ *ᵥ indW) = 1 := by
  intro indW
  have hcomp : ∀ e : Fin (N - 1), ((chainDiv N)ᵀ *ᵥ indW) e =
      if e.val + 1 = M_W then (1 : ℝ) else 0 := by
    intro e
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, chainDiv, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin N, (if i.val = e.val then (1 : ℝ) else 0) * indW i =
        indW ⟨e.val, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨e.val, by omega⟩]
      · simp
      · intro i _ hne; have : i.val ≠ e.val := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ i : Fin N, (if i.val = e.val + 1 then (1 : ℝ) else 0) * indW i =
        indW ⟨e.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨e.val + 1, by omega⟩]
      · simp
      · intro i _ hne; have : i.val ≠ e.val + 1 := fun h => hne (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    simp only [indW, initWindow, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> first | omega | ring
  simp only [dotProduct, hcomp]
  rw [Finset.sum_eq_single ⟨M_W - 1, by omega⟩]
  · have : M_W - 1 + 1 = M_W := by omega
    simp [this]
  · intro e _ hne
    have : e.val + 1 ≠ M_W := by intro h; apply hne; exact Fin.ext (by dsimp; omega)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Large-`N` scaling and non-commuting limits for the coupled model (`m0sq > 0`):**
1. Fixed-`M_W` limit (`N → ∞`): `coupledSuscLim κ N M_W → κ`.
2. Fixed-ratio limit (`M_k / N_k → r`): `coupledSuscLim κ N_k M_k → κ * (1 - r)`.
3. For `κ ≠ 0`, the full-window sequence `coupledSuscLim κ (N + 1) (N + 1)` is identically
   zero. Its limit differs from the fixed-window limit in part 1.
4. Fixed-`eps > 0` vs. `eps → 0⁺` non-commutativity on `chainDiv ((k + 1)² + 1)` with
   `initWindow ((k + 1)² + 1) (k + 1)` for `m0sq > 0`, both real (`g² < m0sq`) and imaginary
   (all `g : ℝ`) couplings. -/
theorem coupled_largeN_and_limits_do_not_commute {m0sq g : ℝ} (hm0 : 0 < m0sq) :
    (∀ (kappa : ℝ) (M_W : ℕ),
      Tendsto (fun N : ℕ => coupledSuscLim kappa N M_W) atTop (𝓝 kappa)) ∧
    (∀ (kappa r : ℝ) (Nseq Mseq : ℕ → ℕ),
      Tendsto (fun k => (Mseq k : ℝ) / (Nseq k : ℝ)) atTop (𝓝 r) →
      Tendsto (fun k => coupledSuscLim kappa (Nseq k) (Mseq k)) atTop (𝓝 (kappa * (1 - r)))) ∧
    (∀ (kappa : ℝ), kappa ≠ 0 →
      (∀ N : ℕ, coupledSuscLim kappa (N + 1) (N + 1) = 0) ∧
      Tendsto (fun N : ℕ => coupledSuscLim kappa (N + 1) (N + 1)) atTop (𝓝 0) ∧
      (0 : ℝ) ≠ kappa) ∧
    (g ^ 2 < m0sq →
      let kappaR := m0sq / (m0sq - g ^ 2)
      (∀ eps : ℝ, 0 < eps →
        Tendsto (fun k : ℕ => coupledSuscRealEps m0sq g eps (chainDiv ((k + 1) ^ 2 + 1))
          (initWindow ((k + 1) ^ 2 + 1) (k + 1))) atTop (𝓝 0)) ∧
      (∀ k : ℕ,
        Tendsto (fun eps : ℝ => coupledSuscRealEps m0sq g eps (chainDiv ((k + 1) ^ 2 + 1))
          (initWindow ((k + 1) ^ 2 + 1) (k + 1))) (𝓝[>] 0)
          (𝓝 (coupledSuscLim kappaR ((k + 1) ^ 2 + 1) (k + 1)))) ∧
      Tendsto (fun k : ℕ => coupledSuscLim kappaR ((k + 1) ^ 2 + 1) (k + 1)) atTop (𝓝 kappaR) ∧
      (0 : ℝ) ≠ kappaR) ∧
    (let kappaI := m0sq / (m0sq + g ^ 2);
      (∀ eps : ℝ, 0 < eps →
        Tendsto (fun k : ℕ => coupledSuscImagEps m0sq g eps (chainDiv ((k + 1) ^ 2 + 1))
          (initWindow ((k + 1) ^ 2 + 1) (k + 1))) atTop (𝓝 0)) ∧
      (∀ k : ℕ,
        Tendsto (fun eps : ℝ => coupledSuscImagEps m0sq g eps (chainDiv ((k + 1) ^ 2 + 1))
          (initWindow ((k + 1) ^ 2 + 1) (k + 1))) (𝓝[>] 0)
          (𝓝 ((coupledSuscLim kappaI ((k + 1) ^ 2 + 1) (k + 1) : ℝ) : ℂ))) ∧
      Tendsto (fun k : ℕ => coupledSuscLim kappaI ((k + 1) ^ 2 + 1) (k + 1)) atTop (𝓝 kappaI) ∧
      (0 : ℝ) ≠ kappaI) := by
  have hratio_sq : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (((k + 1) ^ 2 + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      ((tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1))
    have hpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hle : (((k + 1 : ℕ) : ℝ) ^ 2) ≤ (((k + 1) ^ 2 + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc ((k + 1 : ℕ) : ℝ) / (((k + 1) ^ 2 + 1 : ℕ) : ℝ)
        ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left hpos.le (sq_pos_of_pos hpos) hle
      _ = 1 / ((k + 1 : ℕ) : ℝ) := by field_simp [hpos.ne']
  have hfixed_ratio : ∀ (kappa r : ℝ) (Nseq Mseq : ℕ → ℕ),
      Tendsto (fun k => (Mseq k : ℝ) / (Nseq k : ℝ)) atTop (𝓝 r) →
      Tendsto (fun k => coupledSuscLim kappa (Nseq k) (Mseq k)) atTop (𝓝 (kappa * (1 - r))) := by
    intro kappa r Nseq Mseq hr; unfold coupledSuscLim; exact (tendsto_const_nhds.sub hr).const_mul kappa
  have hW_ne : ∀ k : ℕ, (initWindow ((k + 1) ^ 2 + 1) (k + 1)).Nonempty := fun k =>
    ⟨⟨0, by omega⟩, by simp [initWindow]⟩
  have hW_card : ∀ k : ℕ, (initWindow ((k + 1) ^ 2 + 1) (k + 1)).card = k + 1 := fun k =>
    initWindow_card (by nlinarith)
  have hbdry_one : ∀ k : ℕ,
      let indW : Fin ((k + 1) ^ 2 + 1) → ℝ :=
        fun i => if i ∈ initWindow ((k + 1) ^ 2 + 1) (k + 1) then 1 else 0
      dotProduct ((chainDiv ((k + 1) ^ 2 + 1))ᵀ *ᵥ indW)
        ((chainDiv ((k + 1) ^ 2 + 1))ᵀ *ᵥ indW) = 1 := fun k =>
    chainDiv_transpose_initWindow_norm_sq (by omega) (by nlinarith)
  refine ⟨?_, hfixed_ratio, ?_, ?_, ?_⟩
  · intro kappa M_W; unfold coupledSuscLim
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_div_atTop_nhds_zero_nat (M_W : ℝ))).const_mul kappa
  · intro kappa hk
    have h0 : ∀ N : ℕ, coupledSuscLim kappa (N + 1) (N + 1) = 0 := fun N => by
      unfold coupledSuscLim
      have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_self hne, sub_self, mul_zero]
    exact ⟨h0, by simp_rw [h0]; exact tendsto_const_nhds, hk.symm⟩
  · intro hsub kappaR
    have hdiff : 0 < m0sq - g ^ 2 := by linarith
    have hkR_pos : 0 < kappaR := div_pos hm0 hdiff
    refine ⟨?_, ?_, ?_, hkR_pos.ne⟩
    · intro eps heps
      refine squeeze_zero (g := fun k : ℕ => (1 : ℝ) / (eps * ((k + 1 : ℕ) : ℝ)))
        (fun k => ((coupled_susc_boundary_bound hm0 heps (chainDiv ((k + 1) ^ 2 + 1))
          (initWindow ((k + 1) ^ 2 + 1) (k + 1)) (hW_ne k)).1 hsub.le).1)
        (fun k => by
          have hb := ((coupled_susc_boundary_bound hm0 heps (chainDiv ((k + 1) ^ 2 + 1))
            (initWindow ((k + 1) ^ 2 + 1) (k + 1)) (hW_ne k)).1 hsub.le).2.1
          rw [hbdry_one k, hW_card k] at hb; exact hb)
        ?_
      have hrew : (fun k : ℕ => (1 : ℝ) / (eps * ((k + 1 : ℕ) : ℝ))) =
          fun k => (1 / eps) * (1 / ((k + 1 : ℕ) : ℝ)) := by funext k; ring
      rw [hrew]
      simpa using ((tendsto_const_div_atTop_nhds_zero_nat 1).comp
        (tendsto_add_atTop_nat 1)).const_mul (1 / eps)
    · intro k
      have hge2 : 2 ≤ (k + 1) ^ 2 + 1 := by
        have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k); omega
      have h := ((coupled_susc_tendsto_and_screening (by omega : 0 < (k + 1) ^ 2 + 1) hm0
        (chainDiv ((k + 1) ^ 2 + 1)) (chainDiv_range_iff hge2)
        (initWindow ((k + 1) ^ 2 + 1) (k + 1)) (hW_ne k)).1 hsub).1
      simpa only [hW_card k] using h
    · simpa only [sub_zero, mul_one] using
        hfixed_ratio kappaR 0 (fun k => (k + 1) ^ 2 + 1) (fun k => k + 1) hratio_sq
  · intro kappaI
    have hkI_pos : 0 < kappaI := div_pos hm0 (by positivity)
    refine ⟨?_, ?_, ?_, hkI_pos.ne⟩
    · intro eps heps
      have hre : Tendsto (fun k : ℕ => (coupledSuscImagEps m0sq g eps (chainDiv ((k + 1) ^ 2 + 1))
          (initWindow ((k + 1) ^ 2 + 1) (k + 1))).re) atTop (𝓝 0) := by
        refine squeeze_zero (g := fun k : ℕ => (1 : ℝ) / (eps * ((k + 1 : ℕ) : ℝ)))
          (fun k => (coupled_susc_boundary_bound hm0 heps (chainDiv ((k + 1) ^ 2 + 1))
            (initWindow ((k + 1) ^ 2 + 1) (k + 1)) (hW_ne k)).2.1)
          (fun k => by
            have hb := (coupled_susc_boundary_bound (g := g) hm0 heps (chainDiv ((k + 1) ^ 2 + 1))
              (initWindow ((k + 1) ^ 2 + 1) (k + 1)) (hW_ne k)).2.2.2
            rw [hbdry_one k, hW_card k] at hb; exact hb)
          ?_
        have hrew : (fun k : ℕ => (1 : ℝ) / (eps * ((k + 1 : ℕ) : ℝ))) =
            fun k => (1 / eps) * (1 / ((k + 1 : ℕ) : ℝ)) := by funext k; ring
        rw [hrew]
        simpa using ((tendsto_const_div_atTop_nhds_zero_nat 1).comp
          (tendsto_add_atTop_nat 1)).const_mul (1 / eps)
      have heq : (fun k : ℕ => coupledSuscImagEps m0sq g eps (chainDiv ((k + 1) ^ 2 + 1))
          (initWindow ((k + 1) ^ 2 + 1) (k + 1))) =
          fun k => ((coupledSuscImagEps m0sq g eps (chainDiv ((k + 1) ^ 2 + 1))
            (initWindow ((k + 1) ^ 2 + 1) (k + 1))).re : ℂ) := by
        funext k; apply Complex.ext
        · simp
        · simp [(coupled_susc_boundary_bound hm0 heps (chainDiv ((k + 1) ^ 2 + 1))
            (initWindow ((k + 1) ^ 2 + 1) (k + 1)) (hW_ne k)).2.2.1]
      rw [heq]
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hre
    · intro k
      have hge2 : 2 ≤ (k + 1) ^ 2 + 1 := by
        have : 1 ≤ (k + 1) ^ 2 := Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k); omega
      have h := (coupled_susc_tendsto_and_screening (g := g) (by omega : 0 < (k + 1) ^ 2 + 1) hm0
        (chainDiv ((k + 1) ^ 2 + 1)) (chainDiv_range_iff hge2)
        (initWindow ((k + 1) ^ 2 + 1) (k + 1)) (hW_ne k)).2.2.1
      simpa only [hW_card k] using h
    · simpa only [sub_zero, mul_one] using
        hfixed_ratio kappaI 0 (fun k => (k + 1) ^ 2 + 1) (fun k => k + 1) hratio_sq

/-! ============================================================================
## Section 4: Free-Flux vs. Zero-Flux (`q = θ 1 + D L`) Comparison
============================================================================ -/

/-- **Unconstrained / free-flux vs. zero-flux comparison (`q = θ 1 + D L`, `N ≥ 1`, `m0sq > 0`,
`im D ⊆ 1^⊥`):**
1. Orthogonal decoupling of `θ` from `L` in the `eps = 0` real-coupled action (`θ` couples only to
   `∑_i η_i`).
2. The two scalar integrals at fixed `η` give the Hessian corrections `∓ g² P₀`.
   The matrix identities apply these corrections to the two explicit projector sums.
   To identify those sums with the limiting Hessians, `effMat_mode_shifts_and_tendsto`
   uses `im D = 1^⊥`. See `coupled_freeFlux_limits_iff` for the precise conditions under
   which the corrected Hessians tend to `(m0sq ∓ g²) • 1`.
3. Under the explicit 1D Gaussian free-flux weights `exp(-(1/2) N (1 ∓ g² / m0sq) θ²)`, the
   variance `⟨θ²⟩ = m0sq / (N (m0sq ∓ g²))` (for `g² < m0sq` in the real case and all `g : ℝ` in
   the imaginary case) satisfies
   `M_W * ⟨θ²⟩ + coupledSuscLim (m0sq / (m0sq ∓ g²)) N M_W = m0sq / (m0sq ∓ g²)` for every
   `M_W : ℕ`. The zero-flux window limit in `coupled_susc_tendsto_and_screening` uses
   `im D = 1^⊥` and a nonempty window. The scalar identity alone gives no joint
   normalization at `eps = 0`. -/
theorem coupled_freeFlux_vs_zeroFlux {N M : ℕ} (hN : 0 < N) {m0sq : ℝ} (hm0 : 0 < m0sq) (g : ℝ)
    (D : Matrix (Fin N) (Fin M) ℝ)
    (hIm : ∀ L : Fin M → ℝ, ∑ i : Fin N, (D *ᵥ L) i = 0) :
    (∀ (eta : Fin N → ℝ) (L : Fin M → ℝ) (theta : ℝ),
      let q : Fin N → ℝ := fun i => theta + (D *ᵥ L) i
      (1 / 2 : ℝ) * m0sq * dotProduct eta eta + (1 / 2 : ℝ) * dotProduct q q +
        g * dotProduct eta q =
        coupledActionReal m0sq g 0 D eta L + (1 / 2 : ℝ) * (N : ℝ) * theta ^ 2 +
          g * theta * ∑ i : Fin N, eta i) ∧
    (∀ (eta : Fin N → ℝ),
      (∫ theta : ℝ,
          Real.exp (-((1 / 2 : ℝ) * (N : ℝ) * theta ^ 2 + g * theta * ∑ i : Fin N, eta i))) =
        Real.sqrt (2 * Real.pi / (N : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * g ^ 2 * dotProduct eta (projSpanOne N *ᵥ eta)) ∧
      (∫ theta : ℝ,
          Complex.exp (-(((1 / 2 : ℝ) * (N : ℝ) * theta ^ 2 : ℝ) : ℂ) -
            I * ((g * theta * ∑ i : Fin N, eta i : ℝ) : ℂ))) =
        ((Real.sqrt (2 * Real.pi / (N : ℝ)) : ℝ) : ℂ) *
          (Real.exp (-(1 / 2 : ℝ) * g ^ 2 * dotProduct eta (projSpanOne N *ᵥ eta)) : ℂ)) ∧
    ((m0sq • projSpanOne N + (m0sq - g ^ 2) • projPerp N) - g ^ 2 • projSpanOne N =
        (m0sq - g ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ) ∧
      (m0sq • projSpanOne N + (m0sq + g ^ 2) • projPerp N) + g ^ 2 • projSpanOne N =
        (m0sq + g ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
    (g ^ 2 < m0sq →
      let aR : ℝ := (1 / 2 : ℝ) * (N : ℝ) * (1 - g ^ 2 / m0sq)
      0 < aR ∧
      (∫ t : ℝ, t ^ 2 * Real.exp (-aR * t ^ 2)) / (∫ t : ℝ, Real.exp (-aR * t ^ 2)) =
        m0sq / ((N : ℝ) * (m0sq - g ^ 2)) ∧
      ∀ M_W : ℕ,
        (M_W : ℝ) * ((∫ t : ℝ, t ^ 2 * Real.exp (-aR * t ^ 2)) /
            (∫ t : ℝ, Real.exp (-aR * t ^ 2))) +
          coupledSuscLim (m0sq / (m0sq - g ^ 2)) N M_W = m0sq / (m0sq - g ^ 2)) ∧
    (let aI : ℝ := (1 / 2 : ℝ) * (N : ℝ) * (1 + g ^ 2 / m0sq);
      0 < aI ∧
      (∫ t : ℝ, t ^ 2 * Real.exp (-aI * t ^ 2)) / (∫ t : ℝ, Real.exp (-aI * t ^ 2)) =
        m0sq / ((N : ℝ) * (m0sq + g ^ 2)) ∧
      ∀ M_W : ℕ,
        (M_W : ℝ) * ((∫ t : ℝ, t ^ 2 * Real.exp (-aI * t ^ 2)) /
            (∫ t : ℝ, Real.exp (-aI * t ^ 2))) +
          coupledSuscLim (m0sq / (m0sq + g ^ 2)) N M_W = m0sq / (m0sq + g ^ 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN2 : 0 < (N : ℝ) / 2 := half_pos hNpos
  have hP0_quad : ∀ eta : Fin N → ℝ,
      dotProduct eta (projSpanOne N *ᵥ eta) = (∑ i : Fin N, eta i) ^ 2 / (N : ℝ) := by
    intro eta
    simp only [dotProduct, Matrix.mulVec, projSpanOne, Matrix.of_apply]
    have hinner : ∑ j : Fin N, (1 / (N : ℝ)) * eta j = (∑ j : Fin N, eta j) / (N : ℝ) := by
      rw [← Finset.mul_sum]; ring
    simp_rw [hinner]; rw [← Finset.sum_mul]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro eta L theta q
    have hqq : dotProduct q q = (N : ℝ) * theta ^ 2 + dotProduct (D *ᵥ L) (D *ᵥ L) := by
      simp only [q, dotProduct]
      have hexp : ∀ i : Fin N,
          (theta + (D *ᵥ L) i) * (theta + (D *ᵥ L) i) =
            theta ^ 2 + 2 * theta * (D *ᵥ L) i + (D *ᵥ L) i * (D *ᵥ L) i := fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hIm L, mul_zero, add_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heq : dotProduct eta q = theta * (∑ i : Fin N, eta i) + dotProduct eta (D *ᵥ L) := by
      simp only [q, dotProduct, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, mul_comm]
    rw [hqq, heq]; unfold coupledActionReal; ring
  · intro eta
    have hsqrt : Real.sqrt (Real.pi / ((N : ℝ) / 2)) = Real.sqrt (2 * Real.pi / (N : ℝ)) := by
      congr 1; field_simp [hNpos.ne']
    constructor
    · have h1 := integral_cexp_neg_real_mul_sq_add hN2 ((-(g * ∑ i : Fin N, eta i) : ℝ) : ℂ)
      have hlhs : ∫ t : ℝ,
          Complex.exp (-(((N : ℝ) / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
            ((-(g * ∑ i : Fin N, eta i) : ℝ) : ℂ) * (t : ℂ)) =
          ((∫ t : ℝ, Real.exp (-((1 / 2 : ℝ) * (N : ℝ) * t ^ 2 +
            g * t * ∑ i : Fin N, eta i)) : ℝ) : ℂ) := by
        rw [← integral_ofReal_complex]; congr 1; funext t
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have hrhs : ((Real.sqrt (Real.pi / ((N : ℝ) / 2)) : ℝ) : ℂ) *
          Complex.exp (((-(g * ∑ i : Fin N, eta i) : ℝ) : ℂ) ^ 2 / (4 * (((N : ℝ) / 2 : ℝ) : ℂ))) =
          ((Real.sqrt (2 * Real.pi / (N : ℝ)) *
            Real.exp ((1 / 2 : ℝ) * g ^ 2 * dotProduct eta (projSpanOne N *ᵥ eta)) : ℝ) : ℂ) := by
        rw [hsqrt, hP0_quad eta, Complex.ofReal_mul, Complex.ofReal_exp]
        congr 2; push_cast
        have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
        field_simp [hNc]; ring
      exact Complex.ofReal_injective (by rw [← hlhs, h1, hrhs])
    · have h1 := integral_cexp_neg_real_mul_sq_add hN2 (-I * ((g * ∑ i : Fin N, eta i : ℝ) : ℂ))
      have hlhs : (fun t : ℝ =>
          Complex.exp (-(((1 / 2 : ℝ) * (N : ℝ) * t ^ 2 : ℝ) : ℂ) -
            I * ((g * t * ∑ i : Fin N, eta i : ℝ) : ℂ))) =
          fun t : ℝ => Complex.exp (-(((N : ℝ) / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 +
            (-I * ((g * ∑ i : Fin N, eta i : ℝ) : ℂ)) * (t : ℂ)) := by
        funext t; congr 1; push_cast; ring
      rw [hlhs, h1, hsqrt, hP0_quad eta, Complex.ofReal_exp]
      congr 2
      have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
      have hIsq : (-I * ((g * ∑ i : Fin N, eta i : ℝ) : ℂ)) ^ 2 =
          -(((g * ∑ i : Fin N, eta i : ℝ) : ℂ) ^ 2) := by
        calc (-I * ((g * ∑ i : Fin N, eta i : ℝ) : ℂ)) ^ 2
            = (I ^ 2) * ((g * ∑ i : Fin N, eta i : ℝ) : ℂ) ^ 2 := by ring
          _ = -(((g * ∑ i : Fin N, eta i : ℝ) : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      rw [hIsq]; push_cast; field_simp [hNc]; ring
  · constructor <;>
    · ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        projSpanOne, projPerp, Matrix.of_apply, Matrix.one_apply]
      split_ifs <;> ring
  · intro hsub aR
    have hdiff : 0 < m0sq - g ^ 2 := by linarith
    have haR : 0 < aR := by
      have : 0 < 1 - g ^ 2 / m0sq := by have := (div_lt_one hm0).mpr hsub; linarith
      exact mul_pos (by positivity) this
    have hvar : (∫ t : ℝ, t ^ 2 * Real.exp (-aR * t ^ 2)) / (∫ t : ℝ, Real.exp (-aR * t ^ 2)) =
        m0sq / ((N : ℝ) * (m0sq - g ^ 2)) := by
      rw [integral_sq_mul_exp_neg_mul_sq haR, integral_gaussian,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (div_pos Real.pi_pos haR)).ne']
      simp only [aR]; field_simp [hm0.ne', hdiff.ne', hNpos.ne']
    refine ⟨haR, hvar, fun M_W => ?_⟩
    rw [hvar]; unfold coupledSuscLim; field_simp [hdiff.ne', hNpos.ne']; ring
  · intro aI
    have hsum : 0 < m0sq + g ^ 2 := by positivity
    have haI : 0 < aI := mul_pos (by positivity) (by positivity)
    have hvar : (∫ t : ℝ, t ^ 2 * Real.exp (-aI * t ^ 2)) / (∫ t : ℝ, Real.exp (-aI * t ^ 2)) =
        m0sq / ((N : ℝ) * (m0sq + g ^ 2)) := by
      rw [integral_sq_mul_exp_neg_mul_sq haI, integral_gaussian,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr (div_pos Real.pi_pos haI)).ne']
      simp only [aI]; field_simp [hm0.ne', hsum.ne', hNpos.ne']
    refine ⟨haI, hvar, fun M_W => ?_⟩
    rw [hvar]; unfold coupledSuscLim; field_simp [hsum.ne', hNpos.ne']; ring

/-- On a zero-sum vector the uniform projector vanishes. The change in the Hessian
therefore lies in the closed range of `D`, so its limit belongs to that range too. -/
theorem flux_limit_requires_full_image {N M : ℕ} (D : Matrix (Fin N) (Fin M) ℝ)
    (hD : ∀ L, ∑ i, (D *ᵥ L) i = 0) (b c : ℝ) (hc : c ≠ 0)
    (H : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (hH : ∀ e, 0 < e → ∃ A : Matrix (Fin M) (Fin M) ℝ,
      H e = b • (1 : Matrix (Fin N) (Fin N) ℝ) + c • (D * A * Dᵀ + projSpanOne N))
    (hlim : ∀ i j, Tendsto (fun e => H e i j) (𝓝[>] 0)
      (𝓝 (((b + c) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j))) :
    ∀ q : Fin N → ℝ, (∃ L, D *ᵥ L = q) ↔ ∑ i, q i = 0 := by
  intro q
  refine ⟨by rintro ⟨L, rfl⟩; exact hD L, fun hq => ?_⟩
  have hp : projSpanOne N *ᵥ q = 0 := by
    funext i
    simp [projSpanOne, mulVec, dotProduct, ← Finset.mul_sum, hq]
  have hv : Tendsto (fun e => H e *ᵥ q) (𝓝[>] 0)
      (𝓝 (((b + c) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ q)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    unfold mulVec dotProduct
    exact tendsto_finsetSum _ fun j _ => (hlim i j).mul_const (q j)
  have hd := hv.sub_const (b • q)
  rw [smul_mulVec, one_mulVec, add_smul, add_sub_cancel_left] at hd
  let V := LinearMap.range D.mulVecLin
  change q ∈ V
  apply (V.smul_mem_iff hc).mp
  apply V.isClosed_of_finiteDimensional.mem_of_tendsto hd
  filter_upwards [self_mem_nhdsWithin] with e he
  obtain ⟨A, hA⟩ := hH e he
  rw [hA, add_mulVec, smul_mulVec, one_mulVec, add_sub_cancel_left,
    smul_mulVec, add_mulVec, hp, add_zero, ← mulVec_mulVec, ← mulVec_mulVec]
  exact V.smul_mem c ⟨_, rfl⟩

/-- Suppose `N ≥ 1`, `b > 0` and the columns of `D` sum to zero. For each sign the
flux-corrected Hessian tends entrywise to `(b ∓ g²) I` as `eps → 0⁺` exactly when
`g = 0` or `im D = 1^⊥`. This limit does not require joint Gaussian integrability. -/
theorem coupled_freeFlux_limits_iff {N M : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 < b) (g : ℝ)
    (D : Matrix (Fin N) (Fin M) ℝ) (hD : ∀ L, ∑ i, (D *ᵥ L) i = 0) :
    ((∀ i j, Tendsto (fun e => (effMatReal b g e D - g ^ 2 • projSpanOne N) i j) (𝓝[>] 0)
      (𝓝 (((b - g ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j))) ↔
      g = 0 ∨ ∀ q : Fin N → ℝ, (∃ L, D *ᵥ L = q) ↔ ∑ i, q i = 0) ∧
    ((∀ i j, Tendsto (fun e => (effMatImag b g e D + g ^ 2 • projSpanOne N) i j) (𝓝[>] 0)
      (𝓝 (((b + g ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j))) ↔
      g = 0 ∨ ∀ q : Fin N → ℝ, (∃ L, D *ᵥ L = q) ↔ ∑ i, q i = 0) := by
  by_cases hg : g = 0
  · subst g
    simp only [zero_pow (by decide : 2 ≠ 0), zero_smul, sub_zero, add_zero,
      true_or, iff_true]
    constructor <;> intro i j <;> apply tendsto_const_nhds.congr' <;>
      filter_upwards [self_mem_nhdsWithin] with e he
    · simp [(effMat_eq_schur b 0 he D).1]
    · simp [(effMat_eq_schur b 0 he D).2]
  simp only [hg, false_or]
  obtain ⟨hr, hi⟩ := (coupled_freeFlux_vs_zeroFlux hN hb g D hD).2.2.1
  constructor
  · constructor
    · intro h
      apply flux_limit_requires_full_image D hD b (-(g ^ 2)) (neg_ne_zero.mpr (pow_ne_zero _ hg))
        (fun e => effMatReal b g e D - g ^ 2 • projSpanOne N) _ h
      intro e he
      simp only [(effMat_eq_schur b g he D).1, smul_add]
      simp only [neg_smul, sub_eq_add_neg, ← add_assoc]
      exact ⟨_, rfl⟩
    · intro h i j
      rw [← hr]
      exact ((effMat_mode_shifts_and_tendsto hN b g D h).2.2 i j).1.sub_const _
  · constructor
    · intro h
      apply flux_limit_requires_full_image D hD b (g ^ 2) (pow_ne_zero _ hg)
        (fun e => effMatImag b g e D + g ^ 2 • projSpanOne N) _ h
      intro e he
      simp only [(effMat_eq_schur b g he D).2, smul_add, ← add_assoc]
      exact ⟨_, rfl⟩
    · intro h i j
      rw [← hi]
      exact ((effMat_mode_shifts_and_tendsto hN b g D h).2.2 i j).2.add_const _

/-! ============================================================================
## Section 5: Source-Linked `ProvenanceRecord`s (`Ai:2024cnp`)
============================================================================ -/

/-- Headline provenance record linking `T001_206` to `Ai:2024cnp#EQ-88` (`S:KL`, L1039–1043). -/
def eq88_coupled_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-88"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_206.effMat_mode_shifts_and_tendsto"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1039
    lineEnd := 1043
    latexLabel := some "S:KL"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-68"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `T001_206` to `Ai:2024cnp#EQ-93` (`qq:EFT`, L1067–1073). -/
def eq93_coupled_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-93"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_206.coupledReal_correlators_tendsto"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1067
    lineEnd := 1073
    latexLabel := some "qq:EFT"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-69", "Ai:2024cnp#ASSUMP-70"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `T001_206` to `Ai:2024cnp#CLAIM-119` (`KK:IR`, L1027–1037). -/
def claim119_coupled_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-119"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_206.coupled_susc_tendsto_and_screening"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1027
    lineEnd := 1037
    latexLabel := some "KK:IR"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-67"]
  validityLimits := ["Ai:2024cnp#LIMIT-44"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `T001_206` to `Ai:2024cnp#CLAIM-120` (L1044). -/
def claim120_coupled_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-120"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_206.coupledActionReal_posDef_iff"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1044
    lineEnd := 1044
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-68"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `T001_206` to `Ai:2024cnp#CLAIM-131` (L1104). -/
def claim131_coupled_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-131"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_206.coupled_freeFlux_vs_zeroFlux"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1104
    lineEnd := 1104
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-76", "Ai:2024cnp#ASSUMP-65"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Finite lattice criterion for the comparison discussed in `Ai:2024cnp#CLAIM-131`. -/
def claim131_flux_limits_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-131"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_206.coupled_freeFlux_limits_iff"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1104
    lineEnd := 1104
  }
  assumptions := ["Ai:2024cnp#ASSUMP-76", "Ai:2024cnp#ASSUMP-65"]
  validityLimits := []
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .ultra
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_206
