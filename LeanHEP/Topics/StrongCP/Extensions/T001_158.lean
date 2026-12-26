/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_151
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-!
# General-`N_f` `t = π` cusp criteria, full Hessian spectrum, and minimized-energy bounds (`T001-158`)

`Ai:2025quf` (`arXiv:2511.04216v1`), `clearingcomment.tex` L222–241 (`#EQ-12`, `#EQ-09`, `#ASSUMP-03`; extending `T001_151`).
Extends `T001_151` across arbitrary flavour count `n ≥ 1` in three directions:

1. **General-`n` `t = π` differentiability & kink size (`A_i > 0, C > 0`):**
   With `χ = susceptibility A C = C / (1 + C * ∑ i, (A i)⁻¹)`, proves the exact semiconcave
   Danskin characterization of the one-sided derivatives `E'_±(π) = ∓ r_p` for both `p = false`
   (quadratic) and `p = true` (cosine). Shows:
   - `DifferentiableAt ℝ (energy false A C) π ↔ ∃ i, A i ≤ 2 * χ` for **all** `n ≥ 1`
     (including equality `A_i = 2 * χ` and `n = 1`, where it reduces to `A 0 ≤ C`).
   - For `n ≥ 2`, `DifferentiableAt ℝ (energy true A C) π ↔ C ≤ 2 * χ ∨ ∃ i, A i ≤ 2 * χ`
     (including equality).
   - For `n = 1`, `DifferentiableAt ℝ (energy true A C) π ↔ A 0 ≠ C` (strict inequality
     `min C (A 0) < 2 * χ`): at `A 0 = C = 2 * χ`, `energy true A C t = -2 * A 0 * |cos (t / 2)|`
     has a kink with one-sided derivatives `± A 0`.
   - Consistency corollaries for `n = 1, 2, 3`, and explicit kink-size equations and closed forms
     for equal weights `A_i = a > 0`.
2. **Full angular Hessian spectrum, `D`-sign criterion, and near-equal-weight eigenvector stability:**
   For `n ≥ 1`, `A_i > 0`, `C ≥ 0`, proves positive definiteness, trace, determinant
   `(∏ i, A i) * (1 + C * ∑ i, (A i)⁻¹)` (for `A_i ≠ 0`), exact secular polynomial `det (λ • 1 - H)`,
   Cauchy interlacing (for `Monotone A`, `C ≥ 0`; strict when `StrictMono A` and `0 < C`), and sharp
   top (`n ≥ 1`, `C ≥ 0`) and bottom (`n ≥ 2`, `Monotone A`, `C ≥ 0`) eigenvalue bounds for
   `H = diag(A) + C • 1 1^T`. For `A_i > 0, C > 0`, classifies Hessian singularity (`det = 0`,
   explicit nullvector) vs. `PosDef` at the `t = π` axis vertices `π • axis j` (both `p = false,
   true`) and at the origin `0` for `p = true` (while proving nonnegative second variation at
   arbitrary global minimizers); proves the exact `D > 0` (unique global minimum), `D < 0` (unique
   global maximum, unbounded below), and `D = 0` (affine) criterion for `stationary_q`; and for
   `n ≥ 2`, `Monotone A`, `C ≥ 0` proves Rayleigh/Temple eigenvalue bounds and Davis-Kahan
   eigenvector stability for the common unit mode `e = (1 / √n) • 1` when the spectral-gap lower
   bound `g = n * C - (A_max - mean A) > 0`, contrasted with failure at `C = 0` (`n ≥ 2`).
3. **Sharp `1 / 24` pointwise bound, minimized-energy/minimizer differences, and `E''(t)`:**
   Proves the global sharp bound `max 0 (z^4/24 - z^6/720) ≤ z^2/2 - 1 + cos z ≤ z^4/24` for all
   `z ∈ ℝ`, yielding `|V true + C - V false| ≤ |C| * (t - ∑ x_i)^4 / 24` for all residuals. For
   `n ≥ 1, A_i > 0, C > 0`, proves the universal residual bound `|z_q| ≤ min ((χ / C) * |t|) (A_min / C)`
   on `|t| ≤ π`, global minimized-energy bounds `0 ≤ E_q(t) - (E_c(t) + C) ≤ C * (wrap (t - ∑ x_c))^4 / 24`
   (and lower bound `C * (z_q^4 / 24 - z_q^6 / 720)` at any minimizer `x_q` of `V false`), explicit
   finite-`t` upper bounds on `|t| < π / 2` (`(π^4 / 384) * (χ^4 / C^3) * t^4`, tightening to
   `(2 / 27) * (χ^4 / C^3) * t^4` when `χ * |t| ≤ C / 2`), exact `t → 0` coefficient `χ^4 / (24 * C^3)`,
   and exact `t = π` equality criterion `E_q(π) = E_c(π) + C ↔ ∃ i, A i ≤ 2 * χ`; explicit finite-`t`
   `O(|t|^3)` force/minimizer/residual difference bounds on `|t| < π / 2` with `χ * |t| ≤ min C A_min / 2`,
   exact punctured `t → 0` force-difference limit `(E_c'(t) - E_q'(t)) / t^3 → -(χ^4 / (6 * C^3))`,
   and second derivatives `E''(t)` near `t = 0` (`(E_q''(t) - E_c''(t)) / t^2 → χ^4 / (2 * C^3)`)
   and strictly below threshold at `t = π`.

- **Inspire Key:** `Ai:2025quf` (`arXiv:2511.04216v1`)
- **LaTeX Source:** `clearingcomment.tex:L222-L241` (`Ai:2025quf#EQ-12`, `#EQ-09`, `#ASSUMP-03`; extending `T001_151`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: high`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_158

open Real Filter Topology Set Finset Matrix
open scoped Real BigOperators Matrix
open LeanHEP.Topics.StrongCP.Extensions.T001_151
open LeanHEP.Topics.StrongCP.AuxiliaryPhase

noncomputable section

/-! ## Section 1: General-`n` susceptibility, semiconcavity, and exact Danskin slopes at `t = π` -/

section Danskin

/-- Finite-sum `Tendsto` helper (avoids relying on specific Mathlib helper naming). -/
lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
    have hf : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hj
    rw [hf, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Finite-sum `ContinuousAt` helper. -/
lemma continuousAt_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {x : ℝ}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun t => ∑ i ∈ s, f i t) x :=
  tendsto_sum_finset s h

variable {n : ℕ}

/-- General-`n` relaxed susceptibility `χ(A, C) = C / (1 + C * ∑ i, (A i)⁻¹)`. -/
def susceptibility (A : Fin n → ℝ) (C : ℝ) : ℝ :=
  C / (1 + C * ∑ i, (A i)⁻¹)

lemma sin_wrap (z : ℝ) : sin (wrap z) = sin z := Real.Angle.sin_toReal _

lemma cos_wrap (z : ℝ) : cos (wrap z) = cos z := Real.Angle.cos_toReal _

/-- For `A_i > 0` and `C > 0`, `susceptibility A C > 0`. -/
theorem susceptibility_pos {A : Fin n → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    0 < susceptibility A C := by
  unfold susceptibility
  have hden : 0 < 1 + C * ∑ i, (A i)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le))
  exact div_pos hc hden

/-- For `A_i > 0` and `C > 0`, `(susceptibility A C)⁻¹ = C⁻¹ + ∑ i, (A i)⁻¹`. -/
theorem susceptibility_inv {A : Fin n → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    (susceptibility A C)⁻¹ = C⁻¹ + ∑ i, (A i)⁻¹ := by
  unfold susceptibility
  have hden : 0 < 1 + C * ∑ i, (A i)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le))
  field_simp [hc.ne', hden.ne']

/-- For `A_i > 0`, `C > 0`, and `j : Fin n`, `A j ≤ 2 * susceptibility A C` iff
`A j * (C⁻¹ + ∑ i ∈ univ.erase j, (A i)⁻¹) ≤ 1`. -/
theorem weight_A_le_two_chi_iff {A : Fin n → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (j : Fin n) :
    A j ≤ 2 * susceptibility A C ↔
      A j * (C⁻¹ + ∑ i ∈ Finset.univ.erase j, (A i)⁻¹) ≤ 1 := by
  have hχ := susceptibility_pos ha hc
  have hinv := susceptibility_inv ha hc
  have hsum : C⁻¹ + ∑ i, (A i)⁻¹ = (A j)⁻¹ + (C⁻¹ + ∑ i ∈ Finset.univ.erase j, (A i)⁻¹) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
  have h1 : A j ≤ 2 * susceptibility A C ↔ A j * (susceptibility A C)⁻¹ ≤ 2 := by
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_right h (inv_pos.mpr hχ).le
      rwa [mul_assoc, mul_inv_cancel₀ hχ.ne', mul_one] at this
    · intro h
      have := mul_le_mul_of_nonneg_right h hχ.le
      rwa [mul_assoc, inv_mul_cancel₀ hχ.ne', mul_one] at this
  rw [h1, hinv, hsum, mul_add, mul_inv_cancel₀ (ha j).ne']
  constructor <;> intro h <;> linarith

/-- For `A_i > 0` and `C > 0`, `C ≤ 2 * susceptibility A C` iff `C * ∑ i, (A i)⁻¹ ≤ 1`. -/
theorem weight_C_le_two_chi_iff {A : Fin n → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    C ≤ 2 * susceptibility A C ↔ C * ∑ i, (A i)⁻¹ ≤ 1 := by
  have hden : 0 < 1 + C * ∑ i, (A i)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le))
  unfold susceptibility
  rw [mul_div_assoc', le_div_iff₀ hden]
  constructor <;> intro h <;> nlinarith

/-- For `p : Bool`, `i : Fin n` (`n ≥ 1`), and `C ≥ 0`, `t ↦ C * t^2 / 2 - energy p A C t` is convex on `ℝ`. -/
theorem convex_adjustment_all (i : Fin n) (p : Bool) (A : Fin n → ℝ) {C : ℝ} (hc : 0 ≤ C) :
    ConvexOn ℝ Set.univ (fun t => C * t ^ 2 / 2 - energy p A C t) := by
  cases p
  · exact convex_adjustment i A hc
  · -- For fixed `x`, `t ↦ C * t^2 / 2 - V true A C t x` has second derivative `C * (1 - cos (t - ∑ x)) ≥ 0`.
    have hfix : ∀ x : Fin n → ℝ,
        ConvexOn ℝ Set.univ (fun t : ℝ => C * t ^ 2 / 2 - V true A C t x) := by
      intro x
      have hd1 : ∀ u : ℝ, HasDerivAt (fun s : ℝ => C * s ^ 2 / 2 - V true A C s x)
          (C * u - C * sin (u - ∑ j, x j)) u := by
        intro u
        have h1 : HasDerivAt (fun s : ℝ => C * s ^ 2 / 2) (C * u) u := by
          have := (((hasDerivAt_id' u).pow 2).const_mul C).div_const 2
          exact this.congr_deriv (by ring)
        have h2 : HasDerivAt (fun s : ℝ => V true A C s x) (C * sin (u - ∑ j, x j)) u := by
          unfold V term; simp only [ite_true]
          have hsub : HasDerivAt (fun s : ℝ => s - ∑ j, x j) 1 u := by
            simpa using (hasDerivAt_id' u).sub_const (∑ j, x j)
          have hcos : HasDerivAt (fun s : ℝ => -cos (s - ∑ j, x j)) (sin (u - ∑ j, x j)) u := by
            have h1 := (hsub.cos).fun_neg
            simpa using h1
          exact (hcos.const_mul C).const_add _
        exact h1.sub h2
      have hder : deriv (fun s : ℝ => C * s ^ 2 / 2 - V true A C s x) =
          fun u => C * u - C * sin (u - ∑ j, x j) := funext fun u => (hd1 u).deriv
      have hd2 : ∀ u : ℝ, HasDerivAt (fun s : ℝ => C * s - C * sin (s - ∑ j, x j))
          (C * (1 - cos (u - ∑ j, x j))) u := by
        intro u
        have h1 : HasDerivAt (fun s : ℝ => C * s) C u := by
          simpa using (hasDerivAt_id' u).const_mul C
        have hsub : HasDerivAt (fun s : ℝ => s - ∑ j, x j) 1 u := by
          simpa using (hasDerivAt_id' u).sub_const (∑ j, x j)
        have h2 : HasDerivAt (fun s : ℝ => C * sin (s - ∑ j, x j))
            (C * cos (u - ∑ j, x j)) u := by
          simpa using (hsub.sin).const_mul C
        exact (h1.sub h2).congr_deriv (by ring)
      refine convexOn_of_deriv2_nonneg convex_univ ?_ ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.mpr fun u => (hd1 u).continuousAt).continuousOn
      · exact fun u _ => (hd1 u).differentiableAt.differentiableWithinAt
      · rw [hder]; exact fun u _ => (hd2 u).differentiableAt.differentiableWithinAt
      · intro u _
        change 0 ≤ deriv (deriv (fun s : ℝ => C * s ^ 2 / 2 - V true A C s x)) u
        rw [hder, (hd2 u).deriv]
        exact mul_nonneg hc (sub_nonneg.mpr (cos_le_one _))
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    obtain ⟨x, hx_eq, _⟩ := realize i true A C (a * u + b * v) (Or.inl rfl)
    rw [hx_eq]
    have hcx := (hfix x).2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
    simp only [smul_eq_mul] at hcx
    refine hcx.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (energy_le i true A C u (Or.inl rfl) x) _) ha
    · exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (energy_le i true A C v (Or.inl rfl) x) _) hb

/-- For `p : Bool`, `i : Fin n`, and `C ≥ 0`, `energy p A C` has a right derivative at `π`. -/
theorem right_slope_all (i : Fin n) (p : Bool) (A : Fin n → ℝ) {C : ℝ} (hc : 0 ≤ C) :
    ∃ r, HasDerivWithinAt (energy p A C) r (Set.Ici π) π := by
  have h := (convex_adjustment_all i p A hc).differentiableWithinAt_Ioi_of_mem_interior
    (x := π) (by simp)
  have f : DifferentiableWithinAt ℝ (fun t => C * t ^ 2 / 2) (Set.Ioi π) π := by fun_prop
  have e : DifferentiableWithinAt ℝ (energy p A C) (Set.Ioi π) π := by
    simpa only [Pi.sub_def, sub_sub_cancel] using f.sub h
  exact ⟨_, hasDerivWithinAt_Ioi_iff_Ici.mp e.hasDerivWithinAt⟩

/-- Derivative of `t ↦ V p A C t x` at `t` is `C * force p (t - ∑ j, x j)`. -/
theorem hasDerivAt_V_t (p : Bool) (A x : Fin n → ℝ) (C t : ℝ) :
    HasDerivAt (fun u => V p A C u x) (C * force p (t - ∑ j, x j)) t := by
  have H := ((term_deriv p _).comp t ((hasDerivAt_id' t).sub_const (∑ j, x j))).const_mul C
  have d := H.const_add (-(∑ j, A j * cos (x j)))
  rwa [mul_one] at d

/-- For `p : Bool`, `i : Fin n`, `C ≥ 0`, and any global minimizer `x` of `V p A C π`,
the right derivative `r` of `energy p A C` at `π` satisfies `r ≤ ± C * force p (π - ∑ j, x j)`. -/
theorem slope_bound_all (i : Fin n) (p : Bool) {A : Fin n → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (x : Fin n → ℝ) (e : energy p A C π = V p A C π x) {r : ℝ}
    (hr : HasDerivWithinAt (energy p A C) r (Set.Ici π) π) :
    r ≤ C * force p (π - ∑ j, x j) ∧ r ≤ -(C * force p (π - ∑ j, x j)) := by
  refine ⟨right_compare hr (hasDerivAt_V_t p A x C π).hasDerivWithinAt e
    (fun t => energy_le i p A C t (Or.inr hc) x), ?_⟩
  have g : HasDerivAt (fun t => V p A C t x) (C * force p (π - ∑ j, x j)) (2 * π - π) := by
    rw [show 2 * π - π = π by ring]; exact hasDerivAt_V_t p A x C π
  have f : HasDerivAt (fun t => 2 * π - t) (-1) π := (hasDerivAt_id' π).const_sub _
  have d := g.comp π f
  rw [mul_neg_one] at d
  refine right_compare hr d.hasDerivWithinAt ?_ ?_
  · simpa only [Function.comp_apply, show 2 * π - π = π by ring] using e
  · intro t
    rw [← reflection i p A hc t]
    exact energy_le i p A C _ (Or.inr hc) x

/-- Every global minimizer `y` of `V p A C t` (`C ≥ 0`) can be replaced by a lifted minimizer
`x` with `x j ∈ [-π, π]` for `j ≠ i` and `|t - ∑ j, x j| ≤ π` (hence `x` lies in a compact box
uniformly over compact `t`-intervals). -/
lemma compact_minimizer (i : Fin n) (p : Bool) (A : Fin n → ℝ) {C : ℝ} (hc : 0 ≤ C) (t : ℝ) :
    ∃ x : Fin n → ℝ,
      (∀ j, j ≠ i → x j ∈ Set.Icc (-π) π) ∧
      |t - ∑ j, x j| ≤ π ∧
      V p A C t x = energy p A C t ∧
      ∀ y, V p A C t x ≤ V p A C t y := by
  obtain ⟨y, hy_eq, hy_min⟩ := realize i p A C t (Or.inr hc)
  let b : Fin n → ℝ := fun j => wrap (y j)
  let z : ℝ := t - ∑ j, y j
  let x : Fin n → ℝ := bump i b (t - ∑ j, b j - wrap z)
  have ea : ((t - ∑ j, b j - wrap z : ℝ) : Real.Angle) = 0 := by
    simp [b, wrap, z, Real.Angle.coe_sub, angle_sum]
  have hsum : t - ∑ j, x j = wrap z := by
    simp only [x, bump_sum]; ring
  have hcos (j : Fin n) : cos (x j) = cos (y j) := by
    dsimp only [x]
    rw [bump_cos i b ea]
    exact Real.Angle.cos_toReal _
  have hVle : V p A C t x ≤ V p A C t y := by
    simp only [V, hcos, hsum]
    exact add_le_add le_rfl (wrap_cost p C z (Or.inr hc))
  have hmin : ∀ w, V p A C t x ≤ V p A C t w := fun w => hVle.trans (hy_min w)
  have hVeq : V p A C t x = energy p A C t :=
    le_antisymm (hVle.trans hy_eq.symm.le) (energy_le i p A C t (Or.inr hc) x)
  refine ⟨x, ?_, ?_, hVeq, hmin⟩
  · intro j hji
    have hxj : x j = b j := by simp [x, bump, axis, hji]
    rw [hxj]
    exact abs_le.mp (Real.Angle.abs_toReal_le_pi _)
  · rw [hsum]
    exact Real.Angle.abs_toReal_le_pi _

/-- Continuity of `(t, x) ↦ V p A C t x` on `ℝ × (Fin n → ℝ)`. -/
lemma continuous_V2 (p : Bool) (A : Fin n → ℝ) (C : ℝ) :
    Continuous (fun q : ℝ × (Fin n → ℝ) => V p A C q.1 q.2) := by
  have hterm : Continuous (term p) := continuous_iff_continuousAt.mpr fun z =>
    (term_deriv p z).continuousAt
  have hsum_cont : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ × (Fin n → ℝ) → ℝ),
      (∀ j ∈ s, Continuous (f j)) → Continuous (fun q => ∑ j ∈ s, f j q) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun q => ∑ j ∈ insert a s, f j q) = fun q => f a q + ∑ j ∈ s, f j q := by
        ext q; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  unfold V
  have h1 : Continuous (fun q : ℝ × (Fin n → ℝ) => ∑ j, A j * cos (q.2 j)) :=
    hsum_cont Finset.univ _ fun j _ =>
      continuous_const.mul (continuous_cos.comp ((continuous_apply j).comp continuous_snd))
  have h2 : Continuous (fun q : ℝ × (Fin n → ℝ) => ∑ j, q.2 j) :=
    hsum_cont Finset.univ _ fun j _ => (continuous_apply j).comp continuous_snd
  exact h1.neg.add (continuous_const.mul (hterm.comp (continuous_fst.sub h2)))

/-- **Exact Danskin / kink theorem at `t = π` for general `n ≥ 1`, `p : Bool`, `A : Fin n → ℝ`,
`C > 0`:** The right derivative `r` and left derivative `-r` of `energy p A C` at `π` always
exist, satisfy `r = -max_{x ∈ M_p(π)} |C * force p (π - ∑ j, x j)| ≤ 0` (attained at a global
minimizer `x_*`), and `energy p A C` is differentiable at `π` iff every global minimizer at `π`
satisfies `force p (π - ∑ j, x j) = 0`. -/
theorem danskin_right_slope_at_pi (i : Fin n) (p : Bool) (A : Fin n → ℝ) {C : ℝ} (hc : 0 < C) :
    ∃ r : ℝ,
      HasDerivWithinAt (energy p A C) r (Set.Ici π) π ∧
      HasDerivWithinAt (energy p A C) (-r) (Set.Iic π) π ∧
      (∀ x, (∀ y, V p A C π x ≤ V p A C π y) → |C * force p (π - ∑ j, x j)| ≤ -r) ∧
      (∃ x, (∀ y, V p A C π x ≤ V p A C π y) ∧ r = -|C * force p (π - ∑ j, x j)|) ∧
      (DifferentiableAt ℝ (energy p A C) π ↔
        ∀ x, (∀ y, V p A C π x ≤ V p A C π y) → force p (π - ∑ j, x j) = 0) := by
  obtain ⟨r, hr⟩ := right_slope_all i p A hc.le
  have hl := reflected_slope i p A hc.le hr
  have hle_all : ∀ x, (∀ y, V p A C π x ≤ V p A C π y) → |C * force p (π - ∑ j, x j)| ≤ -r := by
    intro x hx
    have he : energy p A C π = V p A C π x :=
      le_antisymm (energy_le i p A C π (Or.inr hc.le) x) (le_ciInf hx)
    obtain ⟨h1, h2⟩ := slope_bound_all i p hc.le x he hr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Construct a sequence `t_m = π + 1 / (m + 1) ↓ π` and compact minimizers `x_m`.
  let tSeq : ℕ → ℝ := fun m => π + 1 / ((m : ℝ) + 1)
  have ht_gt (m : ℕ) : π < tSeq m := by dsimp [tSeq]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  have ht_le (m : ℕ) : tSeq m ≤ π + 1 := by
    dsimp [tSeq]
    have : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have ht_lim : Tendsto tSeq atTop (𝓝[>] π) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ht_gt⟩
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [tSeq] using hinv.const_add π
  obtain ⟨xSeq, hxSeq⟩ := Classical.axiomOfChoice fun m => compact_minimizer i p A hc.le (tSeq m)
  have hx_box (m : ℕ) := (hxSeq m).1
  have hx_res (m : ℕ) := (hxSeq m).2.1
  have hx_eq (m : ℕ) := (hxSeq m).2.2.1
  have hx_min (m : ℕ) := (hxSeq m).2.2.2
  -- Show `xSeq m` lies in a compact cube `[-B, B]^n`.
  let B : ℝ := ((n : ℝ) + 2) * π + 1
  have hsum_er_bd (m : ℕ) : |∑ k ∈ Finset.univ.erase i, xSeq m k| ≤ (n : ℝ) * π := by
    have hcard : (Finset.univ.erase i).card ≤ n := by
      simp [Fintype.card_fin]
    calc |∑ k ∈ Finset.univ.erase i, xSeq m k|
        ≤ ∑ k ∈ Finset.univ.erase i, |xSeq m k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase i, π :=
          Finset.sum_le_sum fun k hk => abs_le.mpr (hx_box m k (Finset.mem_erase.mp hk).1)
      _ = ((Finset.univ.erase i).card : ℝ) * π := by simp
      _ ≤ (n : ℝ) * π := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) pi_pos.le
  have hB : ∀ m : ℕ, xSeq m ∈ Set.Icc (fun _ : Fin n => -B) (fun _ : Fin n => B) := by
    intro m
    have hxi : xSeq m i = tSeq m - (tSeq m - ∑ k, xSeq m k) - ∑ k ∈ Finset.univ.erase i, xSeq m k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
    have ht_bd := ht_le m
    have ht_lo := ht_gt m
    have hr_bd := abs_le.mp (hx_res m)
    have hs_bd := abs_le.mp (hsum_er_bd m)
    refine ⟨fun j => ?_, fun j => ?_⟩
    · by_cases hji : j = i
      · rw [hji, hxi]; dsimp [B]; linarith [pi_pos]
      · have := (hx_box m j hji).1; dsimp [B]; nlinarith [pi_pos]
    · by_cases hji : j = i
      · rw [hji, hxi]; dsimp [B]; linarith [pi_pos]
      · have := (hx_box m j hji).2; dsimp [B]; nlinarith [pi_pos]
  obtain ⟨xStar, -, φ, hφ_mono, hxStar_lim⟩ := isCompact_Icc.tendsto_subseq hB
  -- `xStar` is a global minimizer at `π`.
  have hxStar_min : ∀ y, V p A C π xStar ≤ V p A C π y := by
    intro y
    have hcont_V2 := continuous_V2 p A C
    have ht_comp : Tendsto (fun m => tSeq (φ m)) atTop (𝓝 π) :=
      (tendsto_nhdsWithin_iff.mp ht_lim).1.comp hφ_mono.tendsto_atTop
    have hL := (hcont_V2.tendsto (π, xStar)).comp (ht_comp.prodMk_nhds hxStar_lim)
    have hR := (hcont_V2.tendsto (π, y)).comp (ht_comp.prodMk_nhds tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun m => hx_min (φ m) y)
  -- By MVT on `[π, tSeq (φ m)]`, `r ≥ C * force p (π - ∑ j, xStar j)`.
  have hslope_lim : Tendsto (fun m => (energy p A C (tSeq (φ m)) - energy p A C π) /
      (tSeq (φ m) - π)) atTop (𝓝 r) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
      (hasDerivWithinAt_Ioi_iff_Ici.mpr hr)
    have hcomp := hs.comp (ht_lim.comp hφ_mono.tendsto_atTop)
    have hslope_eq : (fun m => slope (energy p A C) π (tSeq (φ m))) =
        fun m => (energy p A C (tSeq (φ m)) - energy p A C π) / (tSeq (φ m) - π) :=
      funext fun m => slope_def_field (energy p A C) π (tSeq (φ m))
    rwa [← hslope_eq]
  have hMVT : ∀ m, ∃ ξ ∈ Set.Ioo π (tSeq (φ m)),
      C * force p (ξ - ∑ j, xSeq (φ m) j) ≤
        (energy p A C (tSeq (φ m)) - energy p A C π) / (tSeq (φ m) - π) := by
    intro m
    have hlt := ht_gt (φ m)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
      (fun u => V p A C u (xSeq (φ m)))
      (fun u => C * force p (u - ∑ j, xSeq (φ m) j))
      hlt
      (fun u _ => (hasDerivAt_V_t p A (xSeq (φ m)) C u).continuousAt.continuousWithinAt)
      (fun u _ => hasDerivAt_V_t p A (xSeq (φ m)) C u)
    refine ⟨ξ, hξ_mem, ?_⟩
    rw [hξ_eq, hx_eq (φ m)]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_left (energy_le i p A C π (Or.inr hc.le) (xSeq (φ m))) _) (sub_pos.mpr hlt).le
  choose ξ hξ_mem hξ_le using hMVT
  have hξ_lim : Tendsto ξ atTop (𝓝 π) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_nhdsWithin_iff.mp ht_lim).1.comp hφ_mono.tendsto_atTop)
      (fun m => (hξ_mem m).1.le) (fun m => (hξ_mem m).2.le)
  have hforce_cont : Continuous (force p) := continuous_iff_continuousAt.mpr fun z =>
    (force_deriv p z).continuousAt
  have hF_lim : Tendsto (fun m => C * force p (ξ m - ∑ j, xSeq (φ m) j)) atTop
      (𝓝 (C * force p (π - ∑ j, xStar j))) := by
    have hsum_lim : Tendsto (fun m => ∑ j, xSeq (φ m) j) atTop (𝓝 (∑ j, xStar j)) :=
      tendsto_sum_finset Finset.univ fun j _ =>
        ((continuous_apply j).tendsto xStar).comp hxStar_lim
    exact ((hforce_cont.tendsto _).comp (hξ_lim.sub hsum_lim)).const_mul C
  have hge_star : C * force p (π - ∑ j, xStar j) ≤ r :=
    le_of_tendsto_of_tendsto hF_lim hslope_lim (Eventually.of_forall hξ_le)
  have hle_star := hle_all xStar hxStar_min
  have hr_eq : r = -|C * force p (π - ∑ j, xStar j)| := by
    have h1 : -|C * force p (π - ∑ j, xStar j)| ≤ C * force p (π - ∑ j, xStar j) :=
      neg_abs_le _
    linarith
  refine ⟨r, hr, hl, hle_all, ⟨xStar, hxStar_min, hr_eq⟩, ?_⟩
  constructor
  · intro hd x hx
    have hr0 : r = 0 :=
      (hr.derivWithin (uniqueDiffWithinAt_Ici π)).symm.trans
        ((flat_if_diff i p A hc.le hd).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici π))
    have habs := hle_all x hx
    rw [hr0, neg_zero] at habs
    have hcz : C * force p (π - ∑ j, x j) = 0 := abs_nonpos_iff.mp habs
    exact (mul_eq_zero.mp hcz).resolve_left hc.ne'
  · intro hall
    have hz : force p (π - ∑ j, xStar j) = 0 := hall xStar hxStar_min
    have hr0 : r = 0 := by rw [hr_eq, hz, mul_zero, abs_zero, neg_zero]
    rw [hr0] at hr hl
    rw [neg_zero] at hl
    exact join_zero hl hr

end Danskin

/-! ## Section 2: General-`n` `t = π` differentiability criteria and equal-weight kink formulas -/

section PiCusp

variable {n : ℕ}

/-- Subadditivity of `|sin (∑ α)| ≤ ∑ |sin α|` on any finite set. -/
lemma abs_sin_sum_le {ι : Type*} (s : Finset ι) (α : ι → ℝ) :
    |sin (∑ k ∈ s, α k)| ≤ ∑ k ∈ s, |sin (α k)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, sin_add]
    have h1 : |sin (α a) * cos (∑ k ∈ t, α k) + cos (α a) * sin (∑ k ∈ t, α k)| ≤
        |sin (α a)| * |cos (∑ k ∈ t, α k)| + |cos (α a)| * |sin (∑ k ∈ t, α k)| := by
      simpa only [abs_mul] using
        abs_add_le (sin (α a) * cos (∑ k ∈ t, α k)) (cos (α a) * sin (∑ k ∈ t, α k))
    have h2 : |sin (α a)| * |cos (∑ k ∈ t, α k)| ≤ |sin (α a)| := by
      simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg (sin (α a)))
    have h3 : |cos (α a)| * |sin (∑ k ∈ t, α k)| ≤ |sin (∑ k ∈ t, α k)| := by
      simpa using mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
    linarith

/-- Strict subadditivity of `|sin (u + v)| < |sin u| + |sin v|` whenever `sin u ≠ 0` and `sin v ≠ 0`. -/
lemma abs_sin_add_lt {u v : ℝ} (hu : sin u ≠ 0) (hv : sin v ≠ 0) :
    |sin (u + v)| < |sin u| + |sin v| := by
  rw [sin_add]
  have hcu : |cos u| < 1 := by
    have hsq : cos u ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq u, sq_pos_of_ne_zero hu]
    have h1 : |cos u| ^ 2 < 1 ^ 2 := by rw [sq_abs, one_pow]; exact hsq
    nlinarith [abs_nonneg (cos u)]
  have hcv : |cos v| < 1 := by
    have hsq : cos v ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq v, sq_pos_of_ne_zero hv]
    have h1 : |cos v| ^ 2 < 1 ^ 2 := by rw [sq_abs, one_pow]; exact hsq
    nlinarith [abs_nonneg (cos v)]
  have h1 : |sin u * cos v + cos u * sin v| ≤ |sin u| * |cos v| + |cos u| * |sin v| := by
    simpa only [abs_mul] using abs_add_le (sin u * cos v) (cos u * sin v)
  have h2 : |sin u| * |cos v| < |sin u| * 1 := mul_lt_mul_of_pos_left hcv (abs_pos.mpr hu)
  have h3 : |cos u| * |sin v| < 1 * |sin v| := mul_lt_mul_of_pos_right hcu (abs_pos.mpr hv)
  linarith

/-- If two distinct elements of `s` have nonzero `sin (α k)`, then `|sin (∑ α)| < ∑ |sin α|` strictly. -/
lemma abs_sin_sum_lt_of_two_ne_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℝ)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hsa : sin (α a) ≠ 0) (hsb : sin (α b) ≠ 0) :
    |sin (∑ k ∈ s, α k)| < ∑ k ∈ s, |sin (α k)| := by
  let t := (s.erase a).erase b
  have hb_er : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hsum_eq : ∑ k ∈ s, α k = (α a + α b) + ∑ k ∈ t, α k := by
    rw [← Finset.add_sum_erase s α ha, ← Finset.add_sum_erase (s.erase a) α hb_er]; ring
  have habs_eq : ∑ k ∈ s, |sin (α k)| = (|sin (α a)| + |sin (α b)|) + ∑ k ∈ t, |sin (α k)| := by
    rw [← Finset.add_sum_erase s (fun k => |sin (α k)|) ha,
      ← Finset.add_sum_erase (s.erase a) (fun k => |sin (α k)|) hb_er]; ring
  rw [hsum_eq, habs_eq]
  have h1 : |sin ((α a + α b) + ∑ k ∈ t, α k)| ≤ |sin (α a + α b)| + |sin (∑ k ∈ t, α k)| := by
    rw [sin_add]
    have := abs_add_le (sin (α a + α b) * cos (∑ k ∈ t, α k)) (cos (α a + α b) * sin (∑ k ∈ t, α k))
    rw [abs_mul, abs_mul] at this
    have h2 : |sin (α a + α b)| * |cos (∑ k ∈ t, α k)| ≤ |sin (α a + α b)| := by
      simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
    have h3 : |cos (α a + α b)| * |sin (∑ k ∈ t, α k)| ≤ |sin (∑ k ∈ t, α k)| := by
      simpa using mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
    linarith
  linarith [abs_sin_add_lt hsa hsb, abs_sin_sum_le t α]

/-- Weighted Cauchy-Schwarz on a finite set: `(∑ u_k)^2 ≤ (∑ w_k⁻¹) * (∑ w_k * u_k^2)` for `w_k > 0`. -/
lemma weighted_sq_sum_le {ι : Type*} (s : Finset ι) (w u : ι → ℝ) (hw : ∀ k ∈ s, 0 < w k) :
    (∑ k ∈ s, u k) ^ 2 ≤ (∑ k ∈ s, (w k)⁻¹) * (∑ k ∈ s, w k * u k ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k => (√(w k))⁻¹) (fun k => √(w k) * u k)
  have hL : ∑ k ∈ s, (√(w k))⁻¹ * (√(w k) * u k) = ∑ k ∈ s, u k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hpos : 0 < √(w k) := sqrt_pos.mpr (hw k hk)
    field_simp [hpos.ne']
  have hR1 : ∑ k ∈ s, ((√(w k))⁻¹) ^ 2 = ∑ k ∈ s, (w k)⁻¹ := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [inv_pow, sq_sqrt (hw k hk).le]
  have hR2 : ∑ k ∈ s, (√(w k) * u k) ^ 2 = ∑ k ∈ s, w k * u k ^ 2 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mul_pow, sq_sqrt (hw k hk).le]
  rw [hL, hR1, hR2] at hcs
  exact hcs

/-- Equality in weighted Cauchy-Schwarz forces `w_a * u_a = w_b * u_b` for all `a, b ∈ s`. -/
lemma weighted_sq_sum_eq_imp {ι : Type*} (s : Finset ι) (w u : ι → ℝ) (hw : ∀ k ∈ s, 0 < w k)
    (heq : (∑ k ∈ s, u k) ^ 2 = (∑ k ∈ s, (w k)⁻¹) * (∑ k ∈ s, w k * u k ^ 2))
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) :
    w a * u a = w b * u b := by
  have hdiff : ∑ i ∈ s, ∑ j ∈ s, (w i)⁻¹ * (w j)⁻¹ * (w i * u i - w j * u j) ^ 2 = 0 := by
    have hid : ∑ i ∈ s, ∑ j ∈ s, (w i)⁻¹ * (w j)⁻¹ * (w i * u i - w j * u j) ^ 2 =
        2 * ((∑ k ∈ s, (w k)⁻¹) * (∑ k ∈ s, w k * u k ^ 2) - (∑ k ∈ s, u k) ^ 2) := by
      have hexp : ∀ i ∈ s, ∀ j ∈ s,
          (w i)⁻¹ * (w j)⁻¹ * (w i * u i - w j * u j) ^ 2 =
            (w j)⁻¹ * (w i * u i ^ 2) + (w i)⁻¹ * (w j * u j ^ 2) - 2 * (u i * u j) := by
        intro i hi j hj
        field_simp [(hw i hi).ne', (hw j hj).ne']; ring
      calc ∑ i ∈ s, ∑ j ∈ s, (w i)⁻¹ * (w j)⁻¹ * (w i * u i - w j * u j) ^ 2
          = ∑ i ∈ s, ∑ j ∈ s,
              ((w j)⁻¹ * (w i * u i ^ 2) + (w i)⁻¹ * (w j * u j ^ 2) - 2 * (u i * u j)) :=
            Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hexp i hi j hj
        _ = (∑ i ∈ s, ∑ j ∈ s, (w j)⁻¹ * (w i * u i ^ 2)) +
              (∑ i ∈ s, ∑ j ∈ s, (w i)⁻¹ * (w j * u j ^ 2)) -
              2 * ∑ i ∈ s, ∑ j ∈ s, u i * u j := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * ((∑ k ∈ s, (w k)⁻¹) * (∑ k ∈ s, w k * u k ^ 2) - (∑ k ∈ s, u k) ^ 2) := by
            simp only [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
    rw [hid, heq, sub_self, mul_zero]
  have hterm_nn : ∀ i ∈ s, 0 ≤ ∑ j ∈ s, (w i)⁻¹ * (w j)⁻¹ * (w i * u i - w j * u j) ^ 2 :=
    fun i hi => Finset.sum_nonneg fun j hj => by
      have := hw i hi; have := hw j hj; positivity
  have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hdiff a ha
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => by
    have := hw a ha; have := hw j hj; positivity).mp hi0 b hb
  have hpos : 0 < (w a)⁻¹ * (w b)⁻¹ := mul_pos (inv_pos.mpr (hw a ha)) (inv_pos.mpr (hw b hb))
  have hsq0 : (w a * u a - w b * u b) ^ 2 = 0 := (mul_eq_zero.mp hj0).resolve_left hpos.ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- General-`n` vertex energy at `π • axis j`: `V false A C π (π • axis j) = 2 * A j - ∑ i, A i`. -/
lemma V_false_vertex (A : Fin n → ℝ) (C : ℝ) (j : Fin n) :
    V false A C π (π • axis j) = 2 * A j - ∑ i, A i := by
  have hsum : ∑ i, (π • axis j) i = π := by simp [← Finset.mul_sum, axis_sum]
  rw [V, hsum, sub_self, show term false 0 = 0 by simp [term], mul_zero, add_zero]
  have hcos : ∑ i, A i * cos ((π • axis j) i) = (∑ i, A i) - 2 * A j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ A (Finset.mem_univ j)]
    have h0 : A j * cos ((π • axis j) j) = -A j := by simp [axis, cos_pi]
    have h1 : ∑ i ∈ Finset.univ.erase j, A i * cos ((π • axis j) i) =
        ∑ i ∈ Finset.univ.erase j, A i :=
      Finset.sum_congr rfl fun i hi => by simp [axis, (Finset.mem_erase.mp hi).1]
    rw [h0, h1]; ring
  linarith

/-- General-`n` vertex energy for `V true`: `V true A C π (π • axis j) = 2 * A j - ∑ i, A i - C`. -/
lemma V_true_vertex (A : Fin n → ℝ) (C : ℝ) (j : Fin n) :
    V true A C π (π • axis j) = 2 * A j - ∑ i, A i - C := by
  have hsum : ∑ i, (π • axis j) i = π := by simp [← Finset.mul_sum, axis_sum]
  rw [V, hsum, sub_self, show term true 0 = -1 by simp [term]]
  have hcos : ∑ i, A i * cos ((π • axis j) i) = (∑ i, A i) - 2 * A j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ A (Finset.mem_univ j)]
    have h0 : A j * cos ((π • axis j) j) = -A j := by simp [axis, cos_pi]
    have h1 : ∑ i ∈ Finset.univ.erase j, A i * cos ((π • axis j) i) =
        ∑ i ∈ Finset.univ.erase j, A i :=
      Finset.sum_congr rfl fun i hi => by simp [axis, (Finset.mem_erase.mp hi).1]
    rw [h0, h1]; ring
  linarith

/-- General-`n` aligned energy for `V true` at `π`: `V true A C π 0 = C - ∑ i, A i`. -/
lemma V_true_zero_pi (A : Fin n → ℝ) (C : ℝ) :
    V true A C π 0 = C - ∑ i, A i := by
  simp [V, term, cos_pi]; ring

/-- Helper: `1 - cos (2 * α) = 2 * sin α ^ 2`. -/
lemma one_sub_cos_two_mul (α : ℝ) : 1 - cos (2 * α) = 2 * sin α ^ 2 := by
  rw [cos_two_mul']
  linarith [sin_sq_add_cos_sq α]

/-- Helper: `1 + cos (2 * α) = 2 * cos α ^ 2`. -/
lemma one_add_cos_two_mul (α : ℝ) : 1 + cos (2 * α) = 2 * cos α ^ 2 := by
  rw [cos_two_mul']
  linarith [sin_sq_add_cos_sq α]

/-- Key quadratic lower bound at `t = π` for `A_i > 0, C > 0` when `A j ≤ 2 * susceptibility A C` (for ALL `n ≥ 1`):
`V false A C π x ≥ 2 * A j - ∑ i, A i`, with equality forcing `π - ∑ i, x i = 0`. -/
lemma quadratic_pi_lower_and_eq {A : Fin n → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (j : Fin n) (hj : A j ≤ 2 * susceptibility A C) (x : Fin n → ℝ) :
    2 * A j - ∑ i, A i ≤ V false A C π x ∧
      (V false A C π x = 2 * A j - ∑ i, A i → π - ∑ i, x i = 0) := by
  have hthr := (weight_A_le_two_chi_iff ha hc j).mp hj
  let α0 : ℝ := (π - ∑ i, x i) / 2
  let α : Fin n → ℝ := fun i => x i / 2
  let S := Finset.univ.erase j
  have hsum_α : α j = π / 2 - (α0 + ∑ i ∈ S, α i) := by
    dsimp [α, α0, S]
    rw [← Finset.sum_div, ← Finset.add_sum_erase _ x (Finset.mem_univ j)]; ring
  have hident : V false A C π x - (2 * A j - ∑ i, A i) =
      2 * (C * α0 ^ 2 + (∑ i ∈ S, A i * sin (α i) ^ 2) - A j * sin (α0 + ∑ i ∈ S, α i) ^ 2) := by
    unfold V term; simp only [Bool.false_eq_true, ite_false]
    rw [← Finset.add_sum_erase _ (fun i => A i * cos (x i)) (Finset.mem_univ j),
      ← Finset.add_sum_erase _ A (Finset.mem_univ j)]
    have hxj : 1 + cos (x j) = 2 * sin (α0 + ∑ i ∈ S, α i) ^ 2 := by
      rw [show x j = 2 * α j by dsimp [α]; ring, one_add_cos_two_mul, hsum_α, cos_pi_div_two_sub]
    have hxi : ∑ i ∈ S, A i - ∑ i ∈ S, A i * cos (x i) = 2 * ∑ i ∈ S, A i * sin (α i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := one_sub_cos_two_mul (α i)
      rw [show 2 * α i = x i by dsimp [α]; ring] at this
      calc A i - A i * cos (x i) = A i * (1 - cos (x i)) := by ring
        _ = A i * (2 * sin (α i) ^ 2) := by rw [this]
        _ = 2 * (A i * sin (α i) ^ 2) := by ring
    have hα0 : (π - ∑ i, x i) ^ 2 / 2 = 2 * α0 ^ 2 := by dsimp [α0]; ring
    rw [hα0]
    dsimp only [S] at hxj hxi ⊢
    rw [show -(A j * cos (x j) + ∑ x_1 ∈ Finset.univ.erase j, A x_1 * cos (x x_1)) + C * (2 * α0 ^ 2) -
        (2 * A j - (A j + ∑ i ∈ Finset.univ.erase j, A i)) =
        -(A j * (1 + cos (x j))) + (∑ i ∈ Finset.univ.erase j, A i - ∑ i ∈ Finset.univ.erase j, A i * cos (x i)) +
        2 * (C * α0 ^ 2) by ring, hxj, hxi]
    ring
  -- Step 1: `|sin (α0 + ∑_{S} α i)| ≤ |sin α0| + ∑_{S} |sin (α i)| ≤ |α0| + ∑_{S} |sin (α i)|`
  have hsin_le : |sin (α0 + ∑ i ∈ S, α i)| ≤ |sin α0| + ∑ i ∈ S, |sin (α i)| := by
    rw [sin_add]
    have h1 : |sin α0 * cos (∑ i ∈ S, α i) + cos α0 * sin (∑ i ∈ S, α i)| ≤
        |sin α0| * |cos (∑ i ∈ S, α i)| + |cos α0| * |sin (∑ i ∈ S, α i)| := by
      simpa only [abs_mul] using
        abs_add_le (sin α0 * cos (∑ i ∈ S, α i)) (cos α0 * sin (∑ i ∈ S, α i))
    have h2 : |sin α0| * |cos (∑ i ∈ S, α i)| ≤ |sin α0| := by
      simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
    have h3 : |cos α0| * |sin (∑ i ∈ S, α i)| ≤ |sin (∑ i ∈ S, α i)| := by
      simpa using mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
    linarith [abs_sin_sum_le S α]
  have hsin_α0 : |sin α0| ≤ |α0| := Real.abs_sin_le_abs
  -- Step 2: Weighted Cauchy-Schwarz on `Option {i // i ∈ S}` (representing `α0` with weight `C` and `S` with weights `A`).
  have hCS : (|α0| + ∑ i ∈ S, |sin (α i)|) ^ 2 ≤
      (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) * (C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2) := by
    let w : Option (Fin n) → ℝ := fun o => o.elim C A
    let u : Option (Fin n) → ℝ := fun o => o.elim |α0| (fun i => |sin (α i)|)
    let T : Finset (Option (Fin n)) := insert none (S.image some)
    have hnone : none ∉ S.image some := by simp
    have hw : ∀ k ∈ T, 0 < w k := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hc
      · rcases Finset.mem_image.mp hk' with ⟨i, _, rfl⟩
        exact ha i
    have hcs := weighted_sq_sum_le T w u hw
    have hu_sum : ∑ k ∈ T, u k = |α0| + ∑ i ∈ S, |sin (α i)| := by
      rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      rfl
    have hw_sum : ∑ k ∈ T, (w k)⁻¹ = C⁻¹ + ∑ i ∈ S, (A i)⁻¹ := by
      rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      rfl
    have hwu_sum : ∑ k ∈ T, w k * u k ^ 2 = C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 := by
      rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
      simp only [w, u, Option.elim_none, Option.elim_some, sq_abs]
    rwa [hu_sum, hw_sum, hwu_sum] at hcs
  have hE_nn : 0 ≤ C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 :=
    add_nonneg (mul_nonneg hc.le (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _))
  have hsq_le : sin (α0 + ∑ i ∈ S, α i) ^ 2 ≤ (|α0| + ∑ i ∈ S, |sin (α i)|) ^ 2 := by
    rw [← sq_abs (sin _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hsin_le.trans (add_le_add_left hsin_α0 _)) 2
  have hbound : A j * sin (α0 + ∑ i ∈ S, α i) ^ 2 ≤ C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 := by
    calc A j * sin (α0 + ∑ i ∈ S, α i) ^ 2
        ≤ A j * ((C⁻¹ + ∑ i ∈ S, (A i)⁻¹) * (C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq_le.trans hCS) (ha j).le
      _ = (A j * (C⁻¹ + ∑ i ∈ S, (A i)⁻¹)) * (C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2) := by ring
      _ ≤ 1 * (C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2) :=
          mul_le_mul_of_nonneg_right hthr hE_nn
      _ = C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 := one_mul _
  refine ⟨by linarith, fun heq => ?_⟩
  by_contra hne
  have hα0_ne : α0 ≠ 0 := by dsimp [α0]; exact div_ne_zero hne two_ne_zero
  have hsin_strict : |sin α0| < |α0| := by
    rcases le_or_gt 1 |α0| with h1 | h1
    · rcases eq_or_lt_of_le h1 with h1e | h1lt
      · have : |sin α0| < 1 := by
          have hcos_ne : cos α0 ≠ 0 := by
            have hlt_pi2 : |α0| < π / 2 := by rw [← h1e]; linarith [pi_gt_three]
            exact (cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt_pi2).1],
              by linarith [(abs_lt.mp hlt_pi2).2]⟩).ne'
          have hsq : sin α0 ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq α0, sq_pos_of_ne_zero hcos_ne]
          have : |sin α0| ^ 2 < 1 ^ 2 := by rw [sq_abs, one_pow]; exact hsq
          nlinarith [abs_nonneg (sin α0)]
        linarith
      · exact (abs_sin_le_one α0).trans_lt h1lt
    · have habs_pos : 0 < |α0| := abs_pos.mpr hα0_ne
      have hpos_sin : 0 < sin |α0| := sin_pos_of_pos_of_lt_pi habs_pos (by linarith [pi_gt_three])
      have hsame : |sin α0| = sin |α0| := by
        rcases le_or_gt 0 α0 with h | h
        · rw [abs_of_nonneg h] at hpos_sin ⊢; exact abs_of_nonneg hpos_sin.le
        · rw [abs_of_neg h] at hpos_sin ⊢
          rw [← abs_neg (sin α0), ← sin_neg, abs_of_nonneg hpos_sin.le]
      rw [hsame]
      exact Real.sin_lt habs_pos
  have hlt1 : |sin (α0 + ∑ i ∈ S, α i)| < |α0| + ∑ i ∈ S, |sin (α i)| := by linarith
  have hsq_lt : sin (α0 + ∑ i ∈ S, α i) ^ 2 < (|α0| + ∑ i ∈ S, |sin (α i)|) ^ 2 := by
    rw [← sq_abs (sin _)]
    exact pow_lt_pow_left₀ hlt1 (abs_nonneg _) two_ne_zero
  have hstrict : A j * sin (α0 + ∑ i ∈ S, α i) ^ 2 < C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 := by
    calc A j * sin (α0 + ∑ i ∈ S, α i) ^ 2
        < A j * (|α0| + ∑ i ∈ S, |sin (α i)|) ^ 2 := mul_lt_mul_of_pos_left hsq_lt (ha j)
      _ ≤ A j * ((C⁻¹ + ∑ i ∈ S, (A i)⁻¹) * (C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2)) :=
          mul_le_mul_of_nonneg_left hCS (ha j).le
      _ = (A j * (C⁻¹ + ∑ i ∈ S, (A i)⁻¹)) * (C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2) := by ring
      _ ≤ 1 * (C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2) :=
          mul_le_mul_of_nonneg_right hthr hE_nn
      _ = C * α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 := one_mul _
  linarith

/-- Symmetric `m`-weight cosine lower bound for positive weights `w_k > 0` at `∑_{k} y_k = π` (`m ≥ 3` weights, i.e., `n ≥ 2`
flavours plus the anomaly weight `C`): if `w j * ∑_{k ≠ j} (w k)⁻¹ ≤ 1`, then
`∑ w_k * (1 - cos y_k) ≥ 2 * w j`, and equality forces `sin (y k / 2) = 0` for all `k ≠ j`! -/
lemma cosine_sym_lower_and_eq {m : ℕ} (hm : 3 ≤ m) {w : Fin m → ℝ} (hw : ∀ k, 0 < w k)
    (j : Fin m) (hj : w j * ∑ k ∈ Finset.univ.erase j, (w k)⁻¹ ≤ 1)
    {y : Fin m → ℝ} (hsum : ∑ k, y k = π) :
    2 * w j ≤ ∑ k, w k * (1 - cos (y k)) ∧
      (∑ k, w k * (1 - cos (y k)) = 2 * w j → ∀ k, k ≠ j → sin (y k / 2) = 0) := by
  let S := Finset.univ.erase j
  let α : Fin m → ℝ := fun k => y k / 2
  have hαj : α j = π / 2 - ∑ k ∈ S, α k := by
    have hsum_α : ∑ k, α k = π / 2 := by dsimp [α]; rw [← Finset.sum_div, hsum]
    rw [← Finset.add_sum_erase _ α (Finset.mem_univ j)] at hsum_α
    linarith
  have hident : (∑ k, w k * (1 - cos (y k))) - 2 * w j =
      2 * ((∑ k ∈ S, w k * sin (α k) ^ 2) - w j * sin (∑ k ∈ S, α k) ^ 2) := by
    rw [← Finset.add_sum_erase _ (fun k => w k * (1 - cos (y k))) (Finset.mem_univ j)]
    have hyj : 1 - cos (y j) = 2 * (1 - sin (∑ k ∈ S, α k) ^ 2) := by
      rw [show y j = 2 * α j by dsimp [α]; ring, one_sub_cos_two_mul, hαj, sin_pi_div_two_sub]
      linarith [sin_sq_add_cos_sq (∑ k ∈ S, α k)]
    have hyk : ∑ k ∈ S, w k * (1 - cos (y k)) = 2 * ∑ k ∈ S, w k * sin (α k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show y k = 2 * α k by dsimp [α]; ring, one_sub_cos_two_mul]; ring
    rw [hyj, hyk]; ring
  have hCS := weighted_sq_sum_le S w (fun k => |sin (α k)|) (fun k _ => hw k)
  simp only [sq_abs] at hCS
  have hsin_le := abs_sin_sum_le S α
  have hsq_le : sin (∑ k ∈ S, α k) ^ 2 ≤ (∑ k ∈ S, |sin (α k)|) ^ 2 := by
    rw [← sq_abs (sin _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
  have hE_nn : 0 ≤ ∑ k ∈ S, w k * sin (α k) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (sq_nonneg _)
  have hbound : w j * sin (∑ k ∈ S, α k) ^ 2 ≤ ∑ k ∈ S, w k * sin (α k) ^ 2 := by
    calc w j * sin (∑ k ∈ S, α k) ^ 2
        ≤ w j * ((∑ k ∈ S, (w k)⁻¹) * (∑ k ∈ S, w k * sin (α k) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hsq_le.trans hCS) (hw j).le
      _ = (w j * ∑ k ∈ S, (w k)⁻¹) * (∑ k ∈ S, w k * sin (α k) ^ 2) := by ring
      _ ≤ 1 * (∑ k ∈ S, w k * sin (α k) ^ 2) := mul_le_mul_of_nonneg_right hj hE_nn
      _ = ∑ k ∈ S, w k * sin (α k) ^ 2 := one_mul _
  refine ⟨by linarith, fun heq k hkj => ?_⟩
  have hkS : k ∈ S := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  have hEq0 : w j * sin (∑ l ∈ S, α l) ^ 2 = ∑ l ∈ S, w l * sin (α l) ^ 2 := by linarith
  -- Equality forces equality in BOTH `hsq_le` and `hCS`!
  have hCS_eq : (∑ l ∈ S, |sin (α l)|) ^ 2 =
      (∑ l ∈ S, (w l)⁻¹) * (∑ l ∈ S, w l * |sin (α l)| ^ 2) := by
    simp only [sq_abs]
    have h1 : w j * (∑ l ∈ S, |sin (α l)|) ^ 2 ≤
        w j * ((∑ l ∈ S, (w l)⁻¹) * (∑ l ∈ S, w l * sin (α l) ^ 2)) :=
      mul_le_mul_of_nonneg_left hCS (hw j).le
    have h2 : w j * ((∑ l ∈ S, (w l)⁻¹) * (∑ l ∈ S, w l * sin (α l) ^ 2)) ≤
        ∑ l ∈ S, w l * sin (α l) ^ 2 := by
      rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hj hE_nn).trans (one_mul _).le
    have h3 : w j * sin (∑ l ∈ S, α l) ^ 2 ≤ w j * (∑ l ∈ S, |sin (α l)|) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (hw j).le
    have heq_mul : w j * (∑ l ∈ S, |sin (α l)|) ^ 2 =
        w j * ((∑ l ∈ S, (w l)⁻¹) * (∑ l ∈ S, w l * sin (α l) ^ 2)) := by linarith
    exact mul_left_cancel₀ (hw j).ne' heq_mul
  have hsub_eq : |sin (∑ l ∈ S, α l)| = ∑ l ∈ S, |sin (α l)| := by
    have h1 : w j * sin (∑ l ∈ S, α l) ^ 2 = w j * (∑ l ∈ S, |sin (α l)|) ^ 2 := by
      have h2 : w j * (∑ l ∈ S, |sin (α l)|) ^ 2 ≤ ∑ l ∈ S, w l * sin (α l) ^ 2 := by
        rw [hCS_eq]; simp only [sq_abs]
        rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right hj hE_nn).trans (one_mul _).le
      have h3 : w j * sin (∑ l ∈ S, α l) ^ 2 ≤ w j * (∑ l ∈ S, |sin (α l)|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (hw j).le
      linarith
    have hsq_eq : |sin (∑ l ∈ S, α l)| ^ 2 = (∑ l ∈ S, |sin (α l)|) ^ 2 := by
      rw [sq_abs]; exact mul_left_cancel₀ (hw j).ne' h1
    have hnn1 : 0 ≤ |sin (∑ l ∈ S, α l)| := abs_nonneg _
    have hnn2 : 0 ≤ ∑ l ∈ S, |sin (α l)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    nlinarith
  -- Since `m ≥ 3`, `S.card = m - 1 ≥ 2`, so pick another `l ∈ S` with `l ≠ k`.
  have hScard : 2 ≤ S.card := by
    have : S.card = m - 1 := by simp [S]
    omega
  obtain ⟨l, hlS, hlk⟩ : ∃ l ∈ S, l ≠ k := by
    have hcard_pos : 0 < (S.erase k).card := by
      rw [Finset.card_erase_of_mem hkS]; omega
    obtain ⟨l, hl⟩ := Finset.card_pos.mp hcard_pos
    exact ⟨l, (Finset.mem_erase.mp hl).2, (Finset.mem_erase.mp hl).1⟩
  by_contra hsk
  have hprop := weighted_sq_sum_eq_imp S w (fun r => |sin (α r)|) (fun r _ => hw r) hCS_eq hkS hlS
  have hsl : sin (α l) ≠ 0 := by
    intro hz
    rw [hz, abs_zero, mul_zero] at hprop
    have := (mul_eq_zero.mp hprop).resolve_left (hw k).ne'
    exact hsk (abs_eq_zero.mp this)
  have hlt := abs_sin_sum_lt_of_two_ne_zero S α hkS hlS hlk.symm hsk hsl
  linarith

/-- Abstract 1D second-derivative nonnegativity at a global minimum. -/
lemma deriv2_nonneg_of_min {g g' : ℝ → ℝ} {d2 : ℝ}
    (hmin : ∀ u, g 0 ≤ g u) (hg1 : ∀ u, HasDerivAt g (g' u) u) (hg2 : HasDerivAt g' d2 0) :
    0 ≤ d2 := by
  have hg_min : IsLocalMin g 0 := Eventually.of_forall hmin
  have hg'0 : g' 0 = 0 := hg_min.hasDerivAt_eq_zero (hg1 0)
  by_contra hneg
  push Not at hneg
  have hslope := hg2.tendsto_slope_zero_right
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), g' u < 0 := by
    filter_upwards [self_mem_nhdsWithin, hslope.eventually (Iio_mem_nhds hneg)] with u hu hlt
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hq : g' u / u < 0 := by
      rw [smul_eq_mul, zero_add, hg'0, sub_zero, inv_mul_eq_div] at hlt
      exact hlt
    have := mul_lt_mul_of_pos_right hq hu0
    rwa [div_mul_cancel₀ _ hu0.ne', zero_mul] at this
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hu1_pos : 0 < δ / 2 := half_pos hδpos
  obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope g g' hu1_pos
    (fun u _ => (hg1 u).continuousAt.continuousWithinAt) (fun u _ => hg1 u)
  have hξ_lt : g' ξ < 0 := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hξ.1]; linarith [hξ.2]) hξ.1
  have hgu1_lt : g (δ / 2) < g 0 := by
    rw [sub_zero, eq_div_iff hu1_pos.ne'] at hmv
    linarith [mul_neg_of_neg_of_pos hξ_lt hu1_pos]
  exact not_lt_of_ge (hmin (δ / 2)) hgu1_lt

/-- General-`n` second-variation nonnegativity at a global minimum along any direction `v`. -/
lemma secondVariation_nonneg_gen (p : Bool) (A : Fin n → ℝ) (C t : ℝ) (x v : Fin n → ℝ)
    (hmin : ∀ y, V p A C t x ≤ V p A C t y) :
    0 ≤ second p A C t x v := by
  have h2 : HasDerivAt (fun u : ℝ => variation p A C t (x + u • v) v) (second p A C t x v) 0 := by
    have h := second_line p A C t x v 0
    rwa [zero_smul, add_zero] at h
  exact deriv2_nonneg_of_min
    (fun u => by rw [zero_smul, add_zero]; exact hmin (x + u • v))
    (first_line p A C t x v)
    h2

/-- General-`n` necessity helper: if `x` is a global minimizer of `V p A C π` (`p : Bool`,
`A_i > 0`, `C > 0`) with `force p (π - ∑ i, x i) = 0`, then:
- for `p = false`: `∃ i, A i ≤ 2 * susceptibility A C`;
- for `p = true`: `C ≤ 2 * susceptibility A C ∨ ∃ i, A i ≤ 2 * susceptibility A C`. -/
lemma necessity_at_pi {A : Fin n → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (p : Bool) (x : Fin n → ℝ) (hx : ∀ y, V p A C π x ≤ V p A C π y)
    (hf0 : force p (π - ∑ i, x i) = 0) :
    (p = true ∧ C ≤ 2 * susceptibility A C) ∨ ∃ i, A i ≤ 2 * susceptibility A C := by
  -- Every `sin (x i) = 0`, so `cos (x i) ∈ {-1, 1}`.
  have hcos_pm (i : Fin n) : cos (x i) = 1 ∨ cos (x i) = -1 := by
    have hst := stationary p A C π x hx i
    rw [hf0, mul_zero] at hst
    have hsi : sin (x i) = 0 := (mul_eq_zero.mp hst).resolve_left (ha i).ne'
    have hsq := sin_sq_add_cos_sq (x i)
    rw [hsi, zero_pow two_ne_zero, zero_add] at hsq
    have : (cos (x i) - 1) * (cos (x i) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (by linarith)
  -- Case split on whether some `cos (x i) = -1`.
  by_cases hex : ∃ i, cos (x i) = -1
  · obtain ⟨i, hi⟩ := hex
    right; refine ⟨i, ?_⟩
    have hstiff_le : stiffness p (π - ∑ j, x j) ≤ 1 := by
      cases p
      · rfl
      · exact cos_le_one _
    let S := Finset.univ.erase i
    let T := C⁻¹ + ∑ j ∈ S, (A j)⁻¹
    have hTpos : 0 < T := add_pos_of_pos_of_nonneg (inv_pos.mpr hc)
      (Finset.sum_nonneg fun j _ => (inv_pos.mpr (ha j)).le)
    let v : Fin n → ℝ := fun j => if j = i then -T else (A j)⁻¹
    have hvs : ∑ j, v j = -C⁻¹ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hcut : ∑ j ∈ S, v j = ∑ j ∈ S, (A j)⁻¹ :=
        Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1
      change v i + ∑ j ∈ S, v j = -C⁻¹
      rw [hcut, show v i = -T by simp [v]]
      dsimp [T]; ring
    have hbd : ∑ j ∈ S, A j * cos (x j) * v j ^ 2 ≤ ∑ j ∈ S, (A j)⁻¹ := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [show v j = (A j)⁻¹ from ite_eq_right (Finset.mem_erase.mp hj).1]
      have hAj := ha j
      have : A j * cos (x j) * (A j)⁻¹ ^ 2 = cos (x j) * (A j)⁻¹ := by field_simp [hAj.ne']
      rw [this]
      simpa using mul_le_mul_of_nonneg_right (cos_le_one _) (inv_pos.mpr hAj).le
    have hP := secondVariation_nonneg_gen p A C π x v hx
    rw [second, hvs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi,
      show v i = -T by simp [v]] at hP
    have hCterm : C * stiffness p (π - ∑ j, x j) * (-C⁻¹) ^ 2 ≤ C⁻¹ := by
      have hsq_pos : 0 < C * (-C⁻¹) ^ 2 := by rw [neg_sq]; positivity
      have heq : C * (-C⁻¹) ^ 2 = C⁻¹ := by field_simp [hc.ne']
      calc C * stiffness p (π - ∑ j, x j) * (-C⁻¹) ^ 2
          = stiffness p (π - ∑ j, x j) * (C * (-C⁻¹) ^ 2) := by ring
        _ ≤ 1 * (C * (-C⁻¹) ^ 2) := mul_le_mul_of_nonneg_right hstiff_le hsq_pos.le
        _ = C⁻¹ := by rw [one_mul, heq]
    have hAT : A i * T ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hTpos
      dsimp [T, S] at *
      nlinarith
    exact (weight_A_le_two_chi_iff ha hc i).mpr hAT
  · push Not at hex
    have hcos1 (i : Fin n) : cos (x i) = 1 := (hcos_pm i).resolve_right (hex i)
    have hang (i : Fin n) : (x i : Real.Angle) = 0 := by
      obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp (hcos1 i)
      exact Real.Angle.coe_eq_zero_iff.mpr ⟨k, by rw [zsmul_eq_mul, hk]⟩
    have hsum_ang : ((∑ i, x i : ℝ) : Real.Angle) = 0 := by
      rw [angle_sum]; simp [hang]
    cases p
    · exfalso
      change π - ∑ i, x i = 0 at hf0
      have hpi0 : (π : Real.Angle) = 0 := by rw [sub_eq_zero.mp hf0]; exact hsum_ang
      have hc0 := congrArg Real.Angle.cos hpi0
      rw [Real.Angle.cos_coe, cos_pi, Real.Angle.cos_zero] at hc0
      norm_num at hc0
    · left; refine ⟨rfl, ?_⟩
      have hcos_res : cos (π - ∑ i, x i) = -1 := by
        rw [← Real.Angle.cos_coe, Real.Angle.coe_sub, hsum_ang, sub_zero, Real.Angle.cos_coe, cos_pi]
      let v : Fin n → ℝ := fun i => (A i)⁻¹
      have hP := secondVariation_nonneg_gen true A C π x v hx
      rw [second] at hP
      change 0 ≤ (∑ i, A i * cos (x i) * ((A i)⁻¹) ^ 2) +
        C * cos (π - ∑ i, x i) * (∑ i, (A i)⁻¹) ^ 2 at hP
      have hsum1 : ∑ i, A i * cos (x i) * ((A i)⁻¹) ^ 2 = ∑ i, (A i)⁻¹ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcos1 i]; field_simp [(ha i).ne']
      rw [hsum1, hcos_res] at hP
      have hS1_pos : 0 ≤ ∑ i, (A i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le
      rcases eq_or_lt_of_le hS1_pos with hS0 | hSpos
      · exact (weight_C_le_two_chi_iff ha hc).mpr (by rw [← hS0, mul_zero]; exact zero_le_one)
      · have hle : C * ∑ i, (A i)⁻¹ ≤ 1 := by
          refine le_of_mul_le_mul_right ?_ hSpos
          nlinarith
        exact (weight_C_le_two_chi_iff ha hc).mpr hle

/-- **General-`n` `t = π` differentiability criterion for `energy false` (ALL `n ≥ 1`):**
For any `n ≥ 1` (`i0 : Fin n`), `A_i > 0`, and `C > 0`, `energy false A C` is differentiable
at `π` if and only if `∃ i, A i ≤ 2 * susceptibility A C` (including boundary equality!). -/
theorem quadratic_at_pi_iff (i0 : Fin n) {A : Fin n → ℝ} {C : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    DifferentiableAt ℝ (energy false A C) π ↔ ∃ i, A i ≤ 2 * susceptibility A C := by
  obtain ⟨r, -, -, -, -, hiff⟩ := danskin_right_slope_at_pi i0 false A hc
  rw [hiff]
  constructor
  · intro hall
    obtain ⟨x, -, hx⟩ := realize i0 false A C π (Or.inr hc.le)
    have hf0 := hall x hx
    rcases necessity_at_pi ha hc false x hx hf0 with ⟨hfalse, -⟩ | h
    · exact absurd hfalse (by decide)
    · exact h
  · rintro ⟨j, hj⟩ x hx
    have hle := hx (π • axis j)
    rw [V_false_vertex] at hle
    obtain ⟨hge, heq_imp⟩ := quadratic_pi_lower_and_eq ha hc j hj x
    exact heq_imp (le_antisymm hle hge)

/-- **General-`n` `t = π` differentiability criterion for `energy true` (`n ≥ 2`):**
For any `n ≥ 2`, `A_i > 0`, and `C > 0`, `energy true A C` is differentiable at `π` if and only
if `C ≤ 2 * susceptibility A C ∨ ∃ i, A i ≤ 2 * susceptibility A C` (including boundary equality!). -/
theorem cosine_at_pi_iff_n_ge_two (hn : 2 ≤ n) {A : Fin n → ℝ} {C : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    DifferentiableAt ℝ (energy true A C) π ↔
      C ≤ 2 * susceptibility A C ∨ ∃ i, A i ≤ 2 * susceptibility A C := by
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨r, -, -, -, -, hiff⟩ := danskin_right_slope_at_pi i0 true A hc
  rw [hiff]
  constructor
  · intro hall
    obtain ⟨x, -, hx⟩ := realize i0 true A C π (Or.inl rfl)
    have hf0 := hall x hx
    rcases necessity_at_pi ha hc true x hx hf0 with ⟨-, hC⟩ | hA
    · exact Or.inl hC
    · exact Or.inr hA
  · intro hthr x hx
    -- Embed `(C, A_0, ..., A_{n-1})` into `Fin (n + 1)` with `y = (π - ∑ x, x_0, ..., x_{n-1})`.
    let w : Fin (n + 1) → ℝ := Fin.cons C A
    have hw : ∀ k, 0 < w k := Fin.cases hc ha
    let y : Fin (n + 1) → ℝ := Fin.cons (π - ∑ i, x i) x
    have hy_sum : ∑ k, y k = π := by simp [y, Fin.sum_univ_succ]
    have hV_cost : ∑ k, w k * (1 - cos (y k)) = V true A C π x + (C + ∑ i, A i) := by
      simp only [w, y, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, V, term, ite_true]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      ring
    rcases hthr with hC | ⟨j, hj⟩
    · -- Case `C ≤ 2 * χ`: index `0` in `Fin (n + 1)`.
      have h0 : w 0 * ∑ k ∈ Finset.univ.erase 0, (w k)⁻¹ ≤ 1 := by
        have her : ∑ k ∈ Finset.univ.erase (0 : Fin (n + 1)), (w k)⁻¹ = ∑ i, (A i)⁻¹ := by
          have h1 := Fin.sum_univ_succ (fun k : Fin (n + 1) => (w k)⁻¹)
          have h2 := Finset.add_sum_erase Finset.univ (fun k : Fin (n + 1) => (w k)⁻¹) (Finset.mem_univ 0)
          simp only [w, Fin.cons_zero, Fin.cons_succ] at h1 h2
          linarith
        rw [her]; exact (weight_C_le_two_chi_iff ha hc).mp hC
      obtain ⟨hge, heq_imp⟩ := cosine_sym_lower_and_eq (by omega) hw 0 h0 hy_sum
      have hle := hx 0
      rw [V_true_zero_pi] at hle
      have hEq : ∑ k, w k * (1 - cos (y k)) = 2 * w 0 := by
        simp only [w, Fin.cons_zero] at hge ⊢; linarith
      -- Every `k = i.succ` has `sin (x i / 2) = 0`, so `sin (x i) = 0`, hence by stationarity `sin (π - ∑ x) = 0`!
      have hsi : sin (x i0 / 2) = 0 := heq_imp hEq i0.succ (Fin.succ_ne_zero i0)
      have hsin_xi0 : sin (x i0) = 0 := by
        rw [show x i0 = 2 * (x i0 / 2) by ring, sin_two_mul, hsi]; ring
      have hst := stationary true A C π x hx i0
      rw [hsin_xi0, mul_zero] at hst
      exact (mul_eq_zero.mp hst.symm).resolve_left hc.ne'
    · -- Case `A j ≤ 2 * χ`: index `j.succ` in `Fin (n + 1)`.
      have hjs : w j.succ * ∑ k ∈ Finset.univ.erase j.succ, (w k)⁻¹ ≤ 1 := by
        have her : ∑ k ∈ Finset.univ.erase j.succ, (w k)⁻¹ =
            C⁻¹ + ∑ i ∈ Finset.univ.erase j, (A i)⁻¹ := by
          have h1 := Fin.sum_univ_succ (fun k : Fin (n + 1) => (w k)⁻¹)
          have h2 := Finset.add_sum_erase Finset.univ (fun k : Fin (n + 1) => (w k)⁻¹) (Finset.mem_univ j.succ)
          have h3 := Finset.add_sum_erase Finset.univ (fun i : Fin n => (A i)⁻¹) (Finset.mem_univ j)
          simp only [w, Fin.cons_zero, Fin.cons_succ] at h1 h2
          linarith
        rw [her]; exact (weight_A_le_two_chi_iff ha hc j).mp hj
      obtain ⟨hge, heq_imp⟩ := cosine_sym_lower_and_eq (by omega) hw j.succ hjs hy_sum
      have hle := hx (π • axis j)
      rw [V_true_vertex] at hle
      have hEq : ∑ k, w k * (1 - cos (y k)) = 2 * w j.succ := by
        simp only [w, Fin.cons_succ] at hge ⊢; linarith
      have hs0 : sin ((π - ∑ i, x i) / 2) = 0 := heq_imp hEq 0 (Fin.succ_ne_zero j).symm
      change sin (π - ∑ i, x i) = 0
      rw [show π - ∑ i, x i = 2 * ((π - ∑ i, x i) / 2) by ring, sin_two_mul, hs0]; ring

/-- Closed form of `energy true A C t` for `n = 1` (`A 0 > 0, C > 0`):
`energy true A C t = -√((A 0 - C)^2 + 4 * A 0 * C * cos (t / 2)^2)`. -/
theorem energy_true_n_one {A : Fin 1 → ℝ} {C : ℝ} (ha : 0 < A 0) (hc : 0 < C) (t : ℝ) :
    energy true A C t = -√((A 0 - C) ^ 2 + 4 * A 0 * C * cos (t / 2) ^ 2) := by
  let R := √((A 0 - C) ^ 2 + 4 * A 0 * C * cos (t / 2) ^ 2)
  have hR_eq : (A 0 - C) ^ 2 + 4 * A 0 * C * cos (t / 2) ^ 2 =
      (A 0 + C * cos t) ^ 2 + (C * sin t) ^ 2 := by
    have hcos : cos t = 2 * cos (t / 2) ^ 2 - 1 := by
      have := cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at this; exact this
    have hs2 : sin t ^ 2 = 1 - cos t ^ 2 := by linarith [sin_sq_add_cos_sq t]
    rw [mul_pow, hs2, hcos]; ring
  have hR_nn : 0 ≤ R := sqrt_nonneg _
  have hR_sq : R ^ 2 = (A 0 + C * cos t) ^ 2 + (C * sin t) ^ 2 := by
    dsimp [R]; rw [sq_sqrt (by positivity), hR_eq]
  have hV_id (x : Fin 1 → ℝ) :
      V true A C t x = -((A 0 + C * cos t) * cos (x 0) + (C * sin t) * sin (x 0)) := by
    simp only [V, term, ite_true, Fin.sum_univ_one, cos_sub]; ring
  apply le_antisymm
  · -- Exhibit `x` attaining `-R`.
    by_cases hR0 : R = 0
    · have h1 : A 0 + C * cos t = 0 := by nlinarith [hR_sq, sq_nonneg (A 0 + C * cos t), sq_nonneg (C * sin t)]
      have h2 : C * sin t = 0 := by nlinarith [hR_sq, sq_nonneg (A 0 + C * cos t), sq_nonneg (C * sin t)]
      calc energy true A C t ≤ V true A C t 0 := energy_le 0 true A C t (Or.inl rfl) 0
        _ = -R := by rw [hV_id, h1, h2, hR0]; ring
    · have hRpos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      let p : ℝ := (A 0 + C * cos t) / R
      let q : ℝ := (C * sin t) / R
      have hpq : p ^ 2 + q ^ 2 = 1 := by
        dsimp [p, q]; field_simp [hRpos.ne']; linarith [hR_sq]
      obtain ⟨θ, hθc, hθs⟩ : ∃ θ : ℝ, cos θ = p ∧ sin θ = q := by
        have hp_le : -1 ≤ p ∧ p ≤ 1 := by
          have : p ^ 2 ≤ 1 := by nlinarith [sq_nonneg q]
          exact ⟨by nlinarith, by nlinarith⟩
        refine ⟨if 0 ≤ q then arccos p else -arccos p, ?_, ?_⟩
        · split_ifs <;> simp [cos_arccos hp_le.1 hp_le.2]
        · split_ifs with hq
          · rw [sin_arccos, show 1 - p ^ 2 = q ^ 2 by linarith, sqrt_sq hq]
          · push Not at hq
            rw [sin_neg, sin_arccos, show 1 - p ^ 2 = (-q) ^ 2 by linarith,
              sqrt_sq (neg_nonneg.mpr hq.le), neg_neg]
      calc energy true A C t ≤ V true A C t (fun _ => θ) := energy_le 0 true A C t (Or.inl rfl) _
        _ = -R := by
          rw [hV_id, hθc, hθs]; dsimp [p, q]; field_simp [hRpos.ne']; linarith [hR_sq]
  · refine le_ciInf fun x => ?_
    rw [hV_id]
    have hcs : ((A 0 + C * cos t) * cos (x 0) + (C * sin t) * sin (x 0)) ^ 2 ≤ R ^ 2 := by
      have hid : ((A 0 + C * cos t) ^ 2 + (C * sin t) ^ 2) * (cos (x 0) ^ 2 + sin (x 0) ^ 2) -
          ((A 0 + C * cos t) * cos (x 0) + (C * sin t) * sin (x 0)) ^ 2 =
          ((A 0 + C * cos t) * sin (x 0) - (C * sin t) * cos (x 0)) ^ 2 := by ring
      rw [cos_sq_add_sin_sq, mul_one, ← hR_sq] at hid
      nlinarith [sq_nonneg ((A 0 + C * cos t) * sin (x 0) - (C * sin t) * cos (x 0))]
    nlinarith [hR_nn]

/-- **`n = 1` boundary dichotomy for `energy true`:**
For `n = 1`, `A 0 > 0`, `C > 0`:
1. `DifferentiableAt ℝ (energy true A C) π ↔ A 0 ≠ C` (strictly excluding `A 0 = C = 2 * χ`!).
2. At `A 0 = C`, `A 0 = 2 * susceptibility A C` and `C = 2 * susceptibility A C`, yet
   `energy true A C` has a kink at `π` with right slope `-A 0` and left slope `+A 0` (jump `2 * A 0`). -/
theorem cosine_at_pi_iff_n_one {A : Fin 1 → ℝ} {C : ℝ} (ha : 0 < A 0) (hc : 0 < C) :
    (DifferentiableAt ℝ (energy true A C) π ↔ A 0 ≠ C) ∧
    (A 0 = C →
      A 0 = 2 * susceptibility A C ∧
      HasDerivWithinAt (energy true A C) (-A 0) (Set.Ici π) π ∧
      HasDerivWithinAt (energy true A C) (A 0) (Set.Iic π) π) := by
  have heq_fun : energy true A C = fun t => -√((A 0 - C) ^ 2 + 4 * A 0 * C * cos (t / 2) ^ 2) :=
    funext (energy_true_n_one ha hc)
  have hEq_kink : A 0 = C →
      A 0 = 2 * susceptibility A C ∧
      HasDerivWithinAt (energy true A C) (-A 0) (Set.Ici π) π ∧
      HasDerivWithinAt (energy true A C) (A 0) (Set.Iic π) π := by
    intro hAC
    have hchi : A 0 = 2 * susceptibility A C := by
      unfold susceptibility; simp only [Fin.sum_univ_one, hAC]
      field_simp [hc.ne']; ring
    have hformula : ∀ t : ℝ, energy true A C t = -2 * A 0 * |cos (t / 2)| := by
      intro t
      rw [energy_true_n_one ha hc t, hAC, sub_self, zero_pow two_ne_zero, zero_add,
        show 4 * C * C * cos (t / 2) ^ 2 = (2 * C * |cos (t / 2)|) ^ 2 by rw [mul_pow, mul_pow, sq_abs]; ring,
        sqrt_sq (by positivity)]
      ring
    have hr : HasDerivWithinAt (energy true A C) (-A 0) (Set.Ici π) π := by
      have hcos : HasDerivAt (fun t : ℝ => 2 * A 0 * cos (t / 2)) (-A 0) π := by
        have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) π := by
          simpa using (hasDerivAt_id' π).div_const 2
        have h2 := (h1.cos).const_mul (2 * A 0)
        rw [sin_pi_div_two] at h2
        exact h2.congr_deriv (by ring)
      refine hcos.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [hformula, cos_pi_div_two]; simp)
      have hmem : Set.Ico π (3 * π) ∈ 𝓝[≥] π := Ico_mem_nhdsGE (by linarith [pi_pos])
      filter_upwards [hmem] with t ⟨ht1, ht2⟩
      rw [hformula]
      have hneg : cos (t / 2) ≤ 0 := by
        have h1 : cos (t / 2) = -sin ((t - π) / 2) := by
          rw [show t / 2 = (t - π) / 2 + π / 2 by ring, cos_add_pi_div_two]
        rw [h1]
        have hs : 0 ≤ sin ((t - π) / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      rw [abs_of_nonpos hneg]; ring
    exact ⟨hchi, hr, by simpa using reflected_slope 0 true A hc.le hr⟩
  refine ⟨?_, hEq_kink⟩
  constructor
  · intro hd hAC
    obtain ⟨-, hr, hl⟩ := hEq_kink hAC
    have h1 : -A 0 = deriv (energy true A C) π :=
      (hr.derivWithin (uniqueDiffWithinAt_Ici π)).symm.trans
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici π))
    have h2 : A 0 = deriv (energy true A C) π :=
      (hl.derivWithin (uniqueDiffWithinAt_Iic π)).symm.trans
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic π))
    linarith
  · intro hne
    rw [heq_fun]
    have hpos : (A 0 - C) ^ 2 + 4 * A 0 * C * cos (π / 2) ^ 2 ≠ 0 := by
      rw [cos_pi_div_two]; positivity
    have hinner : DifferentiableAt ℝ (fun t : ℝ => (A 0 - C) ^ 2 + 4 * A 0 * C * cos (t / 2) ^ 2) π := by
      fun_prop
    exact (hinner.sqrt hpos).neg

/-- Consistency with `n = 1` for `energy false` (`A 0 > 0, C > 0`): `DifferentiableAt ℝ (energy false A C) π ↔ A 0 ≤ C`. -/
theorem quadratic_at_pi_n_one {A : Fin 1 → ℝ} {C : ℝ} (ha : 0 < A 0) (hc : 0 < C) :
    DifferentiableAt ℝ (energy false A C) π ↔ A 0 ≤ C := by
  rw [quadratic_at_pi_iff (0 : Fin 1) (fun i => by fin_cases i; exact ha) hc]
  simp only [Fin.exists_fin_one]
  rw [weight_A_le_two_chi_iff (fun i => by fin_cases i; exact ha) hc (0 : Fin 1)]
  have her : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
  rw [her, Finset.sum_empty, add_zero, ← div_eq_mul_inv, div_le_one hc]

/-- Consistency with `n = 2` for `A_i > 0, C > 0` (matching `T001-116` / `T001-128`):
- `energy false` is differentiable at `π` iff `A 0 * A 1 ≤ C * |A 1 - A 0|` (i.e. `A 0 ≤ 2χ ∨ A 1 ≤ 2χ`),
- `energy true` is differentiable at `π` iff `C * (A 0 + A 1) ≤ A 0 * A 1 ∨ A 0 * A 1 ≤ C * |A 1 - A 0|`. -/
theorem at_pi_n_two {A : Fin 2 → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    (DifferentiableAt ℝ (energy false A C) π ↔ A 0 * A 1 ≤ C * |A 1 - A 0|) ∧
    (DifferentiableAt ℝ (energy true A C) π ↔
      C * (A 0 + A 1) ≤ A 0 * A 1 ∨ A 0 * A 1 ≤ C * |A 1 - A 0|) := by
  have ha0 := ha 0; have ha1 := ha 1
  have h0 : A 0 ≤ 2 * susceptibility A C ↔ A 0 * A 1 ≤ C * (A 1 - A 0) := by
    rw [weight_A_le_two_chi_iff ha hc 0]
    have her : ∑ i ∈ Finset.univ.erase (0 : Fin 2), (A i)⁻¹ = (A 1)⁻¹ := by
      have := Fin.sum_univ_two (fun i => (A i)⁻¹)
      have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin 2 => (A i)⁻¹) (Finset.mem_univ 0)
      linarith
    rw [her]
    have hden : 0 < C * A 1 := mul_pos hc ha1
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_right h hden.le
      have e : A 0 * (C⁻¹ + (A 1)⁻¹) * (C * A 1) = A 0 * A 1 + C * A 0 := by
        field_simp [hc.ne', ha1.ne']
      linarith
    · refine le_of_mul_le_mul_right ?_ hden
      have e : A 0 * (C⁻¹ + (A 1)⁻¹) * (C * A 1) = A 0 * A 1 + C * A 0 := by
        field_simp [hc.ne', ha1.ne']
      linarith
  have h1 : A 1 ≤ 2 * susceptibility A C ↔ A 0 * A 1 ≤ C * (A 0 - A 1) := by
    rw [weight_A_le_two_chi_iff ha hc 1]
    have her : ∑ i ∈ Finset.univ.erase (1 : Fin 2), (A i)⁻¹ = (A 0)⁻¹ := by
      have := Fin.sum_univ_two (fun i => (A i)⁻¹)
      have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin 2 => (A i)⁻¹) (Finset.mem_univ 1)
      linarith
    rw [her]
    have hden : 0 < C * A 0 := mul_pos hc ha0
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_right h hden.le
      have e : A 1 * (C⁻¹ + (A 0)⁻¹) * (C * A 0) = A 0 * A 1 + C * A 1 := by
        field_simp [hc.ne', ha0.ne']
      linarith
    · refine le_of_mul_le_mul_right ?_ hden
      have e : A 1 * (C⁻¹ + (A 0)⁻¹) * (C * A 0) = A 0 * A 1 + C * A 1 := by
        field_simp [hc.ne', ha0.ne']
      linarith
  have hC : C ≤ 2 * susceptibility A C ↔ C * (A 0 + A 1) ≤ A 0 * A 1 := by
    rw [weight_C_le_two_chi_iff ha hc, Fin.sum_univ_two]
    have hden : 0 < A 0 * A 1 := mul_pos ha0 ha1
    constructor <;> intro h
    · have := mul_le_mul_of_nonneg_right h hden.le
      have e : C * ((A 0)⁻¹ + (A 1)⁻¹) * (A 0 * A 1) = C * (A 0 + A 1) := by
        field_simp [ha0.ne', ha1.ne']; ring
      linarith
    · refine le_of_mul_le_mul_right ?_ hden
      have e : C * ((A 0)⁻¹ + (A 1)⁻¹) * (A 0 * A 1) = C * (A 0 + A 1) := by
        field_simp [ha0.ne', ha1.ne']; ring
      linarith
  have hor : (∃ i : Fin 2, A i ≤ 2 * susceptibility A C) ↔ A 0 * A 1 ≤ C * |A 1 - A 0| := by
    rw [Fin.exists_fin_two, h0, h1]
    rcases le_or_gt (A 0) (A 1) with hle | hlt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact ⟨fun h => h.elim id fun h' => by nlinarith [mul_pos ha0 ha1], Or.inl⟩
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
      exact ⟨fun h => h.elim (fun h' => by nlinarith [mul_pos ha0 ha1]) id, Or.inr⟩
  refine ⟨(quadratic_at_pi_iff 0 ha hc).trans hor, ?_⟩
  rw [cosine_at_pi_iff_n_ge_two le_rfl ha hc, hC, hor]

/-- Consistency with `n = 3` (`T001_151.quadratic_at_pi`, `T001_151.cosine_at_pi`):
for `A_i ≠ 0`, `susceptibility A C = T001_110.susceptibility A C` for `A : Fin 3 → ℝ`. -/
theorem susceptibility_eq_T001_110 {A : Fin 3 → ℝ} (ha : ∀ i, A i ≠ 0) (C : ℝ) :
    susceptibility A C = T001_110.susceptibility A C := by
  unfold susceptibility T001_110.susceptibility
  simp only [Fin.sum_univ_three]
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  field_simp [h0, h1, h2]
  ring

/-! ### Radial-scaling lemma and equal-weight kink formulas -/

/-- **Branch-free radial-scaling lemma for `0 ≤ t ≤ π` (`n ≥ 1, A_i > 0, C > 0`, `p : Bool`):**
Let `x` be a global minimizer of `V p A C t` and `τ = C * force p (t - ∑ i, x i)`.
1. If `0 < τ`, then setting `u i = wrap (x i)` and `u0 = if p then wrap (t - ∑ i, x i) else (t - ∑ i, x i)`,
   we have `∀ i, u i ∈ Ioo 0 π`, `u0 ∈ Ioc 0 π`, and `∑ i, u i + u0 = t`.
2. If `t < π`, then `0 ≤ τ` (negative force is impossible strictly below `π`).
3. If `t = π` and `τ < 0`, then setting `u i = -wrap (x i)` and
   `u0 = if p then -wrap (π - ∑ i, x i) else -(π - ∑ i, x i)`,
   we have `∀ i, u i ∈ Ioo 0 π`, `u0 ∈ Ioc 0 π`, and `∑ i, u i + u0 = π`. -/
theorem min_principal_repr (i0 : Fin n) (p : Bool) {A : Fin n → ℝ} {C t : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) (ht0 : 0 ≤ t) (ht1 : t ≤ π)
    (x : Fin n → ℝ) (hx : ∀ y, V p A C t x ≤ V p A C t y) :
    (0 < C * force p (t - ∑ i, x i) →
      let u : Fin n → ℝ := fun i => wrap (x i)
      let u0 : ℝ := if p then wrap (t - ∑ i, x i) else t - ∑ i, x i
      (∀ i, u i ∈ Set.Ioo 0 π) ∧ u0 ∈ Set.Ioc 0 π ∧ (∑ i, u i) + u0 = t) ∧
    (t < π → 0 ≤ C * force p (t - ∑ i, x i)) ∧
    (t = π → C * force p (t - ∑ i, x i) < 0 →
      let u : Fin n → ℝ := fun i => -wrap (x i)
      let u0 : ℝ := if p then -wrap (π - ∑ i, x i) else -(π - ∑ i, x i)
      (∀ i, u i ∈ Set.Ioo 0 π) ∧ u0 ∈ Set.Ioc 0 π ∧ (∑ i, u i) + u0 = π) := by
  -- Helper: radial scaling contradiction if `S > t` with `u i ∈ (0, π)`, `u0 ∈ (0, π]`,
  -- `cos (u i) = cos (x i)`, `term p u0 ≤ term p (t - ∑ i, x i)`.
  have hscale_contra : ∀ (u : Fin n → ℝ) (u0 : ℝ),
      (∀ i, u i ∈ Set.Ioo 0 π) → u0 ∈ Set.Ioc 0 π →
      (∀ i, cos (u i) = cos (x i)) →
      term p u0 ≤ term p (t - ∑ i, x i) →
      t < (∑ i, u i) + u0 → False := by
    intro u u0 hu hu0 hcos hterm hgt
    let S := (∑ i, u i) + u0
    have hSpos : 0 < S := lt_of_le_of_lt ht0 hgt
    let lam : ℝ := t / S
    have hlam0 : 0 ≤ lam := div_nonneg ht0 hSpos.le
    have hlam1 : lam < 1 := (div_lt_one hSpos).mpr hgt
    let x' : Fin n → ℝ := fun i => lam * u i
    have hres' : t - ∑ i, x' i = lam * u0 := by
      have hsum_x' : ∑ i, x' i = lam * ∑ i, u i := by
        dsimp only [x']; rw [← Finset.mul_sum]
      rw [hsum_x']
      dsimp only [lam]
      field_simp [hSpos.ne']
      dsimp only [S]; ring
    have hcos_lt (i : Fin n) : cos (x i) < cos (x' i) := by
      rw [← hcos i]
      apply strictAntiOn_cos
      · exact ⟨mul_nonneg hlam0 (hu i).1.le, (mul_le_of_le_one_left (hu i).1.le hlam1.le).trans (hu i).2.le⟩
      · exact ⟨(hu i).1.le, (hu i).2.le⟩
      · exact mul_lt_of_lt_one_left (hu i).1 hlam1
    have hterm_lt : term p (lam * u0) < term p u0 := by
      cases p
      · simp only [term, Bool.false_eq_true, ite_false]
        have h1 : (lam * u0) ^ 2 < u0 ^ 2 := by
          have : lam * u0 < u0 := mul_lt_of_lt_one_left hu0.1 hlam1
          nlinarith [mul_nonneg hlam0 hu0.1.le, hu0.1]
        linarith
      · simp only [term, ite_true]
        have h1 : cos u0 < cos (lam * u0) := strictAntiOn_cos
          ⟨mul_nonneg hlam0 hu0.1.le, (mul_le_of_le_one_left hu0.1.le hlam1.le).trans hu0.2⟩
          ⟨hu0.1.le, hu0.2⟩
          (mul_lt_of_lt_one_left hu0.1 hlam1)
        linarith
    have hVlt : V p A C t x' < V p A C t x := by
      unfold V
      rw [hres']
      have hsum_gt : ∑ i, A i * cos (x i) < ∑ i, A i * cos (x' i) :=
        Finset.sum_lt_sum (fun i _ => (mul_lt_mul_of_pos_left (hcos_lt i) (ha i)).le)
          ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (hcos_lt i0) (ha i0)⟩
      have hC_lt : C * term p (lam * u0) < C * term p u0 := mul_lt_mul_of_pos_left hterm_lt hc
      have hC_le : C * term p u0 ≤ C * term p (t - ∑ i, x i) := mul_le_mul_of_nonneg_left hterm hc.le
      linarith
    exact not_lt_of_ge (hx x') hVlt
  -- Note: for `p = false`, at any global minimizer `|t - ∑ x| ≤ π`.
  have hquad_res_le : p = false → |t - ∑ i, x i| ≤ π := by
    rintro rfl
    by_contra hgt
    push Not at hgt
    have hw_lt : |wrap (t - ∑ i, x i)| < |t - ∑ i, x i| :=
      (Real.Angle.abs_toReal_le_pi _).trans_lt hgt
    let z := t - ∑ i, x i
    let x' := bump i0 x (z - wrap z)
    have hshift : ((z - wrap z : ℝ) : Real.Angle) = 0 := by
      simp [wrap, Real.Angle.coe_sub]
    have hres' : t - ∑ i, x' i = wrap z := by
      dsimp only [x']; rw [bump_sum]; dsimp only [z]; ring
    have hcos' (j : Fin n) : cos (x' j) = cos (x j) := bump_cos i0 x hshift j
    have hVlt : V false A C t x' < V false A C t x := by
      unfold V
      simp only [hcos', hres', term, Bool.false_eq_true, ite_false]
      have hsq : wrap z ^ 2 < z ^ 2 := sq_lt_sq.mpr hw_lt
      nlinarith
    exact not_lt_of_ge (hx x') hVlt
  -- Helper: `0 < sin y → wrap y ∈ Ioo 0 π`.
  have hwrap_pos : ∀ y : ℝ, 0 < sin y → wrap y ∈ Set.Ioo 0 π := by
    intro y hsy
    have h1 : |wrap y| ≤ π := Real.Angle.abs_toReal_le_pi (y : Real.Angle)
    have hsin_w : sin (wrap y) = sin y := sin_wrap y
    have hlt_pi : wrap y < π := by
      refine lt_of_le_of_ne (abs_le.mp h1).2 ?_
      intro he; rw [he, sin_pi] at hsin_w; linarith
    have hgt_0 : 0 < wrap y := by
      by_contra hle; push Not at hle
      have hnonpos : sin (wrap y) ≤ 0 := by
        have := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle) (by linarith [(abs_le.mp h1).1])
        rw [sin_neg] at this; linarith
      linarith
    exact ⟨hgt_0, hlt_pi⟩
  -- Part 1: `0 < τ`.
  have hpart1 : 0 < C * force p (t - ∑ i, x i) →
      let u : Fin n → ℝ := fun i => wrap (x i)
      let u0 : ℝ := if p then wrap (t - ∑ i, x i) else t - ∑ i, x i
      (∀ i, u i ∈ Set.Ioo 0 π) ∧ u0 ∈ Set.Ioc 0 π ∧ (∑ i, u i) + u0 = t := by
    intro hτ
    dsimp only
    let u : Fin n → ℝ := fun i => wrap (x i)
    let u0 : ℝ := if p then wrap (t - ∑ i, x i) else t - ∑ i, x i
    have hu (i : Fin n) : u i ∈ Set.Ioo 0 π := by
      apply hwrap_pos
      have hst := stationary p A C t x hx i
      exact pos_of_mul_pos_right (hst.symm ▸ hτ) (ha i).le
    have hu0 : u0 ∈ Set.Ioc 0 π := by
      cases p
      · simp only [u0, Bool.false_eq_true, ite_false]
        have hfpos : 0 < t - ∑ i, x i := pos_of_mul_pos_right hτ hc.le
        exact ⟨hfpos, (abs_le.mp (hquad_res_le rfl)).2⟩
      · simp only [u0, ite_true]
        have hspos : 0 < sin (t - ∑ i, x i) := pos_of_mul_pos_right hτ hc.le
        exact ⟨(hwrap_pos _ hspos).1, (hwrap_pos _ hspos).2.le⟩
    have hang : (((∑ i, u i) + u0 : ℝ) : Real.Angle) = (t : Real.Angle) := by
      have h1 : ((∑ i, u i : ℝ) : Real.Angle) = ∑ i, (x i : Real.Angle) := by
        rw [angle_sum]; simp [u, wrap]
      have h2 : (u0 : Real.Angle) = ((t - ∑ i, x i : ℝ) : Real.Angle) := by
        cases p <;> simp [u0, wrap]
      rw [Real.Angle.coe_add, h1, h2, Real.Angle.coe_sub, angle_sum, add_sub_cancel]
    have hdiff0 : ((((∑ i, u i) + u0 - t : ℝ)) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, hang, sub_self]
    obtain ⟨k, hk0⟩ := Real.Angle.coe_eq_zero_iff.mp hdiff0
    rw [zsmul_eq_mul] at hk0
    have hk : t + (k : ℝ) * (2 * π) = (∑ i, u i) + u0 := by linarith
    have hSpos : 0 < (∑ i, u i) + u0 :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hu i).1.le) hu0.1
    have hk_ge : 0 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk_le : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [pi_pos]
    have hk_eq : k = 0 := by
      by_contra hne
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt (lt_of_le_of_ne hk_ge (Ne.symm hne))
      have hgt : t < (∑ i, u i) + u0 := by rw [← hk]; nlinarith [pi_pos]
      have hcos_u (i : Fin n) : cos (u i) = cos (x i) := Real.Angle.cos_toReal _
      have hterm_u0 : term p u0 ≤ term p (t - ∑ i, x i) := by
        cases p
        · simp [u0, term]
        · simp only [u0, term, ite_true]; rw [cos_wrap]
      exact hscale_contra u u0 hu hu0 hcos_u hterm_u0 hgt
    rw [hk_eq, Int.cast_zero, zero_mul, add_zero] at hk
    exact ⟨hu, hu0, hk.symm⟩
  -- Negative `τ` analysis (gives Parts 2 and 3 simultaneously!).
  have hneg_case : C * force p (t - ∑ i, x i) < 0 →
      t = π ∧
      let u : Fin n → ℝ := fun i => -wrap (x i)
      let u0 : ℝ := if p then -wrap (t - ∑ i, x i) else -(t - ∑ i, x i)
      (∀ i, u i ∈ Set.Ioo 0 π) ∧ u0 ∈ Set.Ioc 0 π ∧ (∑ i, u i) + u0 = π := by
    intro hτ
    let u : Fin n → ℝ := fun i => -wrap (x i)
    let u0 : ℝ := if p then -wrap (t - ∑ i, x i) else -(t - ∑ i, x i)
    have hwrap_neg : ∀ y : ℝ, sin y < 0 → -wrap y ∈ Set.Ioo 0 π := by
      intro y hsy
      have hneg_sin : 0 < sin (-y) := by rw [sin_neg]; linarith
      have hw := hwrap_pos (-y) hneg_sin
      -- Since `wrap y ∈ (-π, 0)`, `-wrap y = wrap (-y)`.
      have hwy_lt0 : wrap y < 0 := by
        by_contra hge; push Not at hge
        have hsin_w : sin (wrap y) = sin y := Real.Angle.sin_toReal _
        have := sin_nonneg_of_nonneg_of_le_pi hge (abs_le.mp (Real.Angle.abs_toReal_le_pi _)).2
        linarith
      have hwy_gt : -π < wrap y := by
        refine lt_of_le_of_ne (abs_le.mp (Real.Angle.abs_toReal_le_pi _)).1 ?_
        intro he
        have hsin_w : sin (wrap y) = sin y := Real.Angle.sin_toReal _
        rw [← he, sin_neg, sin_pi, neg_zero] at hsin_w; linarith
      exact ⟨by linarith, by linarith⟩
    have hu (i : Fin n) : u i ∈ Set.Ioo 0 π := by
      apply hwrap_neg
      have hst := stationary p A C t x hx i
      nlinarith [ha i]
    have hu0 : u0 ∈ Set.Ioc 0 π := by
      cases p
      · simp only [u0, Bool.false_eq_true, ite_false]
        simp only [force, Bool.false_eq_true, ite_false] at hτ
        have hfneg : t - ∑ i, x i < 0 := by nlinarith
        exact ⟨by linarith, by linarith [(abs_le.mp (hquad_res_le rfl)).1]⟩
      · simp only [u0, ite_true]
        simp only [force, ite_true] at hτ
        have hsneg : sin (t - ∑ i, x i) < 0 := by nlinarith
        exact ⟨(hwrap_neg _ hsneg).1, (hwrap_neg _ hsneg).2.le⟩
    have hang : (((∑ i, u i) + u0 : ℝ) : Real.Angle) = -(t : Real.Angle) := by
      have h1 : ((∑ i, u i : ℝ) : Real.Angle) = -∑ i, (x i : Real.Angle) := by
        dsimp [u]; rw [Finset.sum_neg_distrib, Real.Angle.coe_neg, angle_sum]; simp [wrap]
      have h2 : (u0 : Real.Angle) = -((t - ∑ i, x i : ℝ) : Real.Angle) := by
        cases p <;> simp [u0, wrap]
      rw [Real.Angle.coe_add, h1, h2, Real.Angle.coe_sub, angle_sum]
      abel
    have hdiff0 : ((((∑ i, u i) + u0 + t : ℝ)) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_add, hang, neg_add_cancel]
    obtain ⟨k, hk0⟩ := Real.Angle.coe_eq_zero_iff.mp hdiff0
    rw [zsmul_eq_mul] at hk0
    have hk : -t + (k : ℝ) * (2 * π) = (∑ i, u i) + u0 := by linarith
    have hSpos : 0 < (∑ i, u i) + u0 :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (hu i).1.le) hu0.1
    have hk_ge1 : 1 ≤ k := by
      by_contra hlt; push Not at hlt
      have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one hlt
      nlinarith [pi_pos]
    have hcos_u (i : Fin n) : cos (u i) = cos (x i) := by
      dsimp [u]; rw [cos_neg]; exact Real.Angle.cos_toReal _
    have hterm_u0 : term p u0 ≤ term p (t - ∑ i, x i) := by
      cases p
      · simp only [u0, term, Bool.false_eq_true, ite_false]; rw [neg_sq]
      · simp only [u0, term, ite_true]; rw [cos_neg, cos_wrap]
    have hS_le : (∑ i, u i) + u0 ≤ t := by
      by_contra hgt; push Not at hgt
      exact hscale_contra u u0 hu hu0 hcos_u hterm_u0 hgt
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    have ht_eq : t = π := by nlinarith [pi_pos]
    have hk_eq : (k : ℝ) = 1 := by nlinarith [pi_pos]
    refine ⟨ht_eq, hu, hu0, ?_⟩
    rw [← hk, ht_eq, hk_eq]; ring
  refine ⟨hpart1, ?_, ?_⟩
  · intro hlt
    by_contra hneg; push Not at hneg
    exact hlt.ne (hneg_case hneg).1
  · intro hpi hneg
    subst hpi
    exact (hneg_case hneg).2

/-- Equal-weight `n = 1` quadratic kink (`a > C > 0`): there is a unique `z_* ∈ (0, π)` with
`a * sin z_* = C * z_*`, and `energy false (fun _ => a) C` has right slope `-C * z_*` and left
slope `+C * z_*` at `π` (kink jump `2 * C * z_*`). -/
theorem equal_weight_quadratic_kink_n_one {a C : ℝ} (ha : 0 < a) (hc : 0 < C) (hgt : C < a) :
    ∃! z : ℝ, z ∈ Set.Ioo 0 π ∧ a * sin z = C * z ∧
      HasDerivWithinAt (energy false (fun _ : Fin 1 => a) C) (-(C * z)) (Set.Ici π) π ∧
      HasDerivWithinAt (energy false (fun _ : Fin 1 => a) C) (C * z) (Set.Iic π) π := by
  -- Existence and uniqueness of `z_* ∈ (0, π)` solving `a * sin z = C * z`.
  let f : ℝ → ℝ := fun z => a * sin z - C * z
  have hf_cont : Continuous f := by fun_prop
  -- `f(z) / z = a * (sin z / z) - C` is strictly decreasing on `(0, π]`.
  have hdec : StrictAntiOn (fun z => sin z / z) (Set.Ioc 0 π) := by
    have hd : ∀ z ∈ Set.Ioo 0 π, HasDerivAt (fun u => sin u / u)
        ((z * cos z - sin z) / z ^ 2) z := by
      intro z hz
      exact ((hasDerivAt_sin z).div (hasDerivAt_id' z) hz.1.ne').congr_deriv (by ring)
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 π) ?_ ?_
    · exact continuousOn_sin.div continuousOn_id fun z hz => hz.1.ne'
    · intro z hz
      rw [interior_Ioc] at hz
      rw [(hd z hz).deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hz.1)
      -- `z * cos z < sin z` on `(0, π)`: derivative of `sin u - u * cos u` is `u * sin u > 0`!
      have hg : StrictMonoOn (fun u => sin u - u * cos u) (Set.Icc 0 π) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) (by fun_prop) fun u hu => ?_
        rw [interior_Icc] at hu
        have hdu : HasDerivAt (fun s => sin s - s * cos s) (u * sin u) u := by
          have := (hasDerivAt_sin u).sub ((hasDerivAt_id' u).mul (hasDerivAt_cos u))
          exact this.congr_deriv (by ring)
        rw [hdu.deriv]
        exact mul_pos hu.1 (sin_pos_of_pos_of_lt_pi hu.1 hu.2)
      have := hg ⟨le_rfl, pi_pos.le⟩ ⟨hz.1.le, hz.2.le⟩ hz.1
      simp only [sin_zero, zero_mul, sub_zero] at this
      linarith
  -- Find a small `δ ∈ (0, π)` where `f δ > 0`.
  obtain ⟨δ, hδ0, hδpi, hδpos⟩ : ∃ δ, 0 < δ ∧ δ < π ∧ 0 < f δ := by
    have hlim : Tendsto (fun z : ℝ => sin z / z) (𝓝[>] 0) (𝓝 1) := by
      have hd := (hasDerivAt_sin 0).tendsto_slope_zero_right
      simpa [sin_zero, cos_zero, div_eq_inv_mul] using hd
    have hCdiv : C / a < 1 := (div_lt_one ha).mpr hgt
    have hev := (hlim.eventually (Ioi_mem_nhds hCdiv)).and
      (Ioo_mem_nhdsGT pi_pos)
    obtain ⟨δ, h1, hδ0, hδpi⟩ := hev.exists
    refine ⟨δ, hδ0, hδpi, ?_⟩
    dsimp [f]
    have h2 : C < a * (sin δ / δ) := by
      have := mul_lt_mul_of_pos_left h1 ha
      rwa [mul_div_cancel₀ C ha.ne'] at this
    have := mul_lt_mul_of_pos_right h2 hδ0
    rw [mul_assoc, div_mul_cancel₀ _ hδ0.ne'] at this
    linarith
  have hfpi : f π < 0 := by dsimp [f]; rw [sin_pi]; nlinarith [pi_pos]
  obtain ⟨zStar, hz_mem, hfStar⟩ := intermediate_value_Icc' hδpi.le hf_cont.continuousOn
    ⟨hfpi.le, hδpos.le⟩
  have hz_ioo : zStar ∈ Set.Ioo 0 π := by
    refine ⟨lt_of_lt_of_le hδ0 hz_mem.1, lt_of_le_of_ne hz_mem.2 ?_⟩
    intro he; rw [he] at hfStar; linarith
  have heq_Star : a * sin zStar = C * zStar := sub_eq_zero.mp hfStar
  have hz_uniq : ∀ z ∈ Set.Ioo 0 π, a * sin z = C * z → z = zStar := by
    intro z hz hzeq
    have h1 : sin z / z = C / a := by field_simp [hz.1.ne', ha.ne']; linarith
    have h2 : sin zStar / zStar = C / a := by field_simp [hz_ioo.1.ne', ha.ne']; linarith
    exact hdec.injOn ⟨hz.1, hz.2.le⟩ ⟨hz_ioo.1, hz_ioo.2.le⟩ (h1.trans h2.symm)
  -- Connect to Danskin right slope at `π`.
  obtain ⟨r, hr, hl, -, ⟨xStar, hxStar, hr_eq⟩, hdiff_iff⟩ :=
    danskin_right_slope_at_pi (0 : Fin 1) false (fun _ => a) hc
  have hnotdiff : ¬ DifferentiableAt ℝ (energy false (fun _ : Fin 1 => a) C) π := by
    rw [quadratic_at_pi_n_one ha hc]; linarith
  have htau_ne : C * force false (π - ∑ j, xStar j) ≠ 0 := by
    intro h0
    rw [h0, abs_zero, neg_zero] at hr_eq
    rw [hr_eq] at hr hl; rw [neg_zero] at hl
    exact hnotdiff (join_zero hl hr)
  have hz_abs_eq : |π - ∑ j, xStar j| = zStar := by
    obtain ⟨hp1, -, hp3⟩ := min_principal_repr (0 : Fin 1) false
      (fun _ => ha) hc pi_pos.le le_rfl xStar hxStar
    rcases lt_or_gt_of_ne htau_ne with hneg | hpos
    · obtain ⟨hu, hu0, hsum⟩ := hp3 rfl hneg
      simp only [Fin.sum_univ_one, Bool.false_eq_true, ite_false] at hu hu0 hsum
      set u0 := -(π - xStar 0)
      have hu_eq : -wrap (xStar 0) = π - u0 := by linarith [hsum]
      have hst := stationary false (fun _ : Fin 1 => a) C π xStar hxStar 0
      simp only [Fin.sum_univ_one, force, Bool.false_eq_true, ite_false] at hst
      have hsin_eq : sin u0 = -sin (xStar 0) := by
        rw [show u0 = π - (-wrap (xStar 0)) by linarith, sin_pi_sub, sin_neg, sin_wrap]
      have heq0 : a * sin u0 = C * u0 := by rw [hsin_eq]; linarith
      have hu0_lt : u0 < π := by linarith [(hu 0).1, hsum]
      have hu0_eq : u0 = zStar := hz_uniq u0 ⟨hu0.1, hu0_lt⟩ heq0
      rw [Fin.sum_univ_one, abs_of_neg (by linarith [hu0.1] : π - xStar 0 < 0)]
      exact hu0_eq
    · obtain ⟨hu, hu0, hsum⟩ := hp1 hpos
      simp only [Fin.sum_univ_one, Bool.false_eq_true, ite_false] at hu hu0 hsum
      set u0 := π - xStar 0
      have hst := stationary false (fun _ : Fin 1 => a) C π xStar hxStar 0
      simp only [Fin.sum_univ_one, force, Bool.false_eq_true, ite_false] at hst
      have hsin_eq : sin u0 = sin (xStar 0) := by
        rw [show u0 = π - wrap (xStar 0) by linarith, sin_pi_sub, sin_wrap]
      have heq0 : a * sin u0 = C * u0 := by rw [hsin_eq]; exact hst
      have hu0_lt : u0 < π := by linarith [(hu 0).1, hsum]
      have hu0_eq : u0 = zStar := hz_uniq u0 ⟨hu0.1, hu0_lt⟩ heq0
      rw [Fin.sum_univ_one, abs_of_pos hu0.1]
      exact hu0_eq
  have hr_val : r = -(C * zStar) := by
    rw [hr_eq, show force false (π - ∑ j, xStar j) = π - ∑ j, xStar j from rfl,
      abs_mul, abs_of_pos hc, hz_abs_eq]
  rw [hr_val, neg_neg] at hl
  rw [hr_val] at hr
  exact ⟨zStar, ⟨hz_ioo, heq_Star, hr, hl⟩, fun z ⟨hz, hzeq, _, _⟩ => hz_uniq z hz hzeq⟩

/-- Equal-weight `n ≥ 2` quadratic kink (ALL `a > 0, C > 0`): `energy false` ALWAYS has a kink
at `π`, with unique `u_* ∈ (0, π / n)` solving `n * u_* + (a / C) * sin u_* = π`, right slope
`-a * sin u_* = -C * (π - n * u_*)`, and left slope `+a * sin u_*` (kink jump `2 * a * sin u_*`). -/
theorem equal_weight_quadratic_kink_n_ge_two (hn : 2 ≤ n) {a C : ℝ} (ha : 0 < a) (hc : 0 < C) :
    ∃! u : ℝ, u ∈ Set.Ioo 0 (π / n) ∧ (n : ℝ) * u + (a / C) * sin u = π ∧
      HasDerivWithinAt (energy false (fun _ : Fin n => a) C) (-(a * sin u)) (Set.Ici π) π ∧
      HasDerivWithinAt (energy false (fun _ : Fin n => a) C) (a * sin u) (Set.Iic π) π := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let f : ℝ → ℝ := fun u => (n : ℝ) * u + (a / C) * sin u - π
  have hf_mono : StrictMonoOn f (Set.Icc 0 (π / n)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (π / n)) (by fun_prop) fun u hu => ?_
    rw [interior_Icc] at hu
    have hdu : HasDerivAt f ((n : ℝ) + (a / C) * cos u) u := by
      have h1 := ((hasDerivAt_id' u).const_mul (n : ℝ)).add ((hasDerivAt_sin u).const_mul (a / C))
      exact (h1.sub_const π).congr_deriv (by ring)
    rw [hdu.deriv]
    have hu_lt : u < π / 2 := hu.2.trans_le (div_le_div_of_nonneg_left pi_pos.le two_pos (by exact_mod_cast hn))
    have hcos_pos : 0 < cos u := cos_pos_of_mem_Ioo ⟨by linarith [hu.1, pi_pos], hu_lt⟩
    positivity
  have hf0 : f 0 < 0 := by dsimp [f]; simp; exact pi_pos
  have hfpi : 0 < f (π / n) := by
    dsimp [f]
    rw [mul_div_cancel₀ π hn_pos.ne']
    have hsin_pos : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi (div_pos pi_pos hn_pos)
      (div_lt_self pi_pos (by exact_mod_cast (show 1 < n by omega)))
    have : 0 < a / C * sin (π / n) := mul_pos (div_pos ha hc) hsin_pos
    linarith
  obtain ⟨uStar, hu_mem, hfStar⟩ := intermediate_value_Icc (div_nonneg pi_pos.le hn_pos.le)
    (by fun_prop : Continuous f).continuousOn ⟨hf0.le, hfpi.le⟩
  have hu_ioo : uStar ∈ Set.Ioo 0 (π / n) := by
    refine ⟨lt_of_le_of_ne hu_mem.1 (fun h => by rw [← h] at hfStar; linarith),
      lt_of_le_of_ne hu_mem.2 (fun h => by rw [h] at hfStar; linarith)⟩
  have heq_Star : (n : ℝ) * uStar + (a / C) * sin uStar = π := sub_eq_zero.mp hfStar
  have hu_uniq : ∀ u ∈ Set.Ioo 0 (π / n), (n : ℝ) * u + (a / C) * sin u = π → u = uStar := by
    intro u hu h
    exact hf_mono.injOn ⟨hu.1.le, hu.2.le⟩ ⟨hu_ioo.1.le, hu_ioo.2.le⟩ (by dsimp [f]; linarith)
  -- Connect to Danskin right slope.
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  obtain ⟨r, hr, hl, -, ⟨xStar, hxStar, hr_eq⟩, -⟩ :=
    danskin_right_slope_at_pi i0 false (fun _ => a) hc
  have hnotdiff : ¬ DifferentiableAt ℝ (energy false (fun _ : Fin n => a) C) π := by
    rw [quadratic_at_pi_iff i0 (fun _ => ha) hc]
    rintro ⟨j, hj⟩
    have hthr := (weight_A_le_two_chi_iff (fun _ => ha) hc j).mp hj
    have her : ∑ _i ∈ Finset.univ.erase j, a⁻¹ = ((n : ℝ) - 1) * a⁻¹ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    rw [her, mul_add, ← mul_assoc, mul_comm a ((n : ℝ) - 1), mul_assoc, mul_inv_cancel₀ ha.ne', mul_one] at hthr
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : 0 < a * C⁻¹ := mul_pos ha (inv_pos.mpr hc)
    linarith
  have htau_ne : C * force false (π - ∑ j, xStar j) ≠ 0 := by
    intro h0
    rw [h0, abs_zero, neg_zero] at hr_eq
    rw [hr_eq] at hr hl; rw [neg_zero] at hl
    exact hnotdiff (join_zero hl hr)
  -- Helper: from `u_i ∈ (0, π)`, `u0 > 0`, `∑ u_i + u0 = π`, and `sin (u i) = τ / a`, deduce `∀ i, u i = uStar`.
  have hall_eq_uStar : ∀ (u : Fin n → ℝ) (u0 : ℝ),
      (∀ i, u i ∈ Set.Ioo 0 π) → 0 < u0 → (∑ i, u i) + u0 = π →
      (∀ i, a * sin (u i) = C * u0) → ∀ i, u i = uStar := by
    intro u u0 hu hu0 hsum hst
    -- No `u i` can be `> π / 2` because all `sin (u i)` are equal, so any `u j > π / 2` with
    -- another `u k` gives either `u j + u k > π` or `u j + u k = π`, contradicting `u0 > 0`!
    have hle_pi2 : ∀ i, u i ≤ π / 2 := by
      intro i
      by_contra hgt; push Not at hgt
      obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases h : i = i0
        · exact ⟨i1, h ▸ hi01.symm⟩
        · exact ⟨i0, Ne.symm h⟩
      have hsin_eq : sin (u j) = sin (u i) := mul_left_cancel₀ ha.ne' (by linarith [hst j, hst i])
      have hsum_ij : π ≤ u i + u j := by
        rcases le_or_gt (u j) (π / 2) with hle | hgt'
        · have h1 : sin (π - u i) = sin (u j) := by rw [sin_pi_sub, hsin_eq]
          have heq : π - u i = u j :=
            strictMonoOn_sin.injOn ⟨by linarith [(hu i).2], by linarith⟩
              ⟨by linarith [(hu j).1], hle⟩ h1
          linarith
        · linarith
      have hpair : u i + u j ≤ ∑ k, u k := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hu k).1.le
        rwa [Finset.sum_pair hji.symm] at hle
      linarith
    have hall_same (i : Fin n) : u i = u i0 := by
      have hsin_eq : sin (u i) = sin (u i0) := mul_left_cancel₀ ha.ne' (by linarith [hst i, hst i0])
      exact strictMonoOn_sin.injOn ⟨by linarith [(hu i).1, pi_pos], hle_pi2 i⟩
        ⟨by linarith [(hu i0).1, pi_pos], hle_pi2 i0⟩ hsin_eq
    have hsum_u : ∑ k, u k = (n : ℝ) * u i0 := by simp [hall_same]
    have hu0_eq : u0 = π - (n : ℝ) * u i0 := by linarith
    have heq_i0 : (n : ℝ) * u i0 + (a / C) * sin (u i0) = π := by
      have h1 := hst i0; rw [hu0_eq] at h1
      field_simp [hc.ne']; linarith
    have hi0_lt : u i0 < π / n := by
      rw [lt_div_iff₀' hn_pos]; linarith
    have hi0_eq : u i0 = uStar := hu_uniq (u i0) ⟨(hu i0).1, hi0_lt⟩ heq_i0
    intro i; rw [hall_same i, hi0_eq]
  have htau_abs : |C * force false (π - ∑ j, xStar j)| = a * sin uStar := by
    obtain ⟨hp1, -, hp3⟩ := min_principal_repr i0 false
      (fun _ => ha) hc pi_pos.le le_rfl xStar hxStar
    rcases lt_or_gt_of_ne htau_ne with hneg | hpos
    · obtain ⟨hu, hu0, hsum⟩ := hp3 rfl hneg
      simp only [Bool.false_eq_true, ite_false] at hu hu0 hsum
      have hst (i : Fin n) : a * sin (-wrap (xStar i)) = C * -(π - ∑ j, xStar j) := by
        rw [sin_neg, sin_wrap]
        have := stationary false (fun _ : Fin n => a) C π xStar hxStar i
        simp only [force, Bool.false_eq_true, ite_false] at this; linarith
      have hu_eq := hall_eq_uStar _ _ hu hu0.1 hsum hst i0
      rw [abs_of_neg hneg]
      have := hst i0; rw [hu_eq] at this; change -(C * (π - ∑ j, xStar j)) = a * sin uStar; linarith
    · obtain ⟨hu, hu0, hsum⟩ := hp1 hpos
      simp only [Bool.false_eq_true, ite_false] at hu hu0 hsum
      have hst (i : Fin n) : a * sin (wrap (xStar i)) = C * (π - ∑ j, xStar j) := by
        rw [sin_wrap]
        exact stationary false (fun _ : Fin n => a) C π xStar hxStar i
      have hu_eq := hall_eq_uStar _ _ hu hu0.1 hsum hst i0
      rw [abs_of_pos hpos]
      have := hst i0; rw [hu_eq] at this; exact this.symm
  rw [hr_eq, htau_abs] at hr hl
  rw [neg_neg] at hl
  exact ⟨uStar, ⟨hu_ioo, heq_Star, hr, hl⟩, fun u ⟨hu, heq, _, _⟩ => hu_uniq u hu heq⟩

/-- Equal-weight `n ≥ 2` cosine kink (`a > 0`, `C > a / n`): there is a unique `u_* ∈ (0, π / n)`
solving `a * sin u_* = C * sin (n * u_*)`, and `energy true (fun _ => a) C` has right slope
`-a * sin u_*` and left slope `+a * sin u_*` at `π` (kink jump `2 * a * sin u_*`). -/
theorem equal_weight_cosine_kink_n_ge_two (hn : 2 ≤ n) {a C : ℝ} (ha : 0 < a) (hC : a / n < C) :
    ∃! u : ℝ, u ∈ Set.Ioo 0 (π / n) ∧ a * sin u = C * sin ((n : ℝ) * u) ∧
      HasDerivWithinAt (energy true (fun _ : Fin n => a) C) (-(a * sin u)) (Set.Ici π) π ∧
      HasDerivWithinAt (energy true (fun _ : Fin n => a) C) (a * sin u) (Set.Iic π) π := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hc : 0 < C := lt_trans (div_pos ha hn_pos) hC
  -- `g(u) = sin (n * u) / sin u` is strictly decreasing on `(0, π / n]` from `n` to `0`.
  have hg_anti : StrictAntiOn (fun u => sin ((n : ℝ) * u) / sin u) (Set.Ioc 0 (π / n)) := by
    have hsin_pos : ∀ u ∈ Set.Ioc 0 (π / n), 0 < sin u := fun u hu =>
      sin_pos_of_pos_of_lt_pi hu.1 (hu.2.trans_lt (div_lt_self pi_pos (by exact_mod_cast (show 1 < n by omega))))
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (π / n)) ?_ ?_
    · exact (continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
        continuousOn_sin fun u hu => (hsin_pos u hu).ne'
    · intro u hu
      rw [interior_Ioc] at hu
      have hd : HasDerivAt (fun s => sin ((n : ℝ) * s) / sin s)
          (((n : ℝ) * cos ((n : ℝ) * u) * sin u - sin ((n : ℝ) * u) * cos u) / sin u ^ 2) u := by
        have hnum : HasDerivAt (fun s => sin ((n : ℝ) * s)) ((n : ℝ) * cos ((n : ℝ) * u)) u := by
          have := (hasDerivAt_sin ((n : ℝ) * u)).comp u ((hasDerivAt_id' u).const_mul (n : ℝ))
          exact this.congr_deriv (by ring)
        exact (hnum.div (hasDerivAt_sin u) (hsin_pos u ⟨hu.1, hu.2.le⟩).ne').congr_deriv (by ring)
      rw [hd.deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (hsin_pos u ⟨hu.1, hu.2.le⟩))
      -- `φ(s) = n * cos (n * s) * sin s - sin (n * s) * cos s` has `φ(0) = 0` and
      -- `φ'(s) = -(n^2 - 1) * sin (n * s) * sin s < 0` on `(0, π / n)`.
      have hphi_anti : StrictAntiOn
          (fun s => (n : ℝ) * cos ((n : ℝ) * s) * sin s - sin ((n : ℝ) * s) * cos s)
          (Set.Icc 0 (π / n)) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 (π / n)) (by fun_prop) fun s hs => ?_
        rw [interior_Icc] at hs
        have hds : HasDerivAt
            (fun t => (n : ℝ) * cos ((n : ℝ) * t) * sin t - sin ((n : ℝ) * t) * cos t)
            (-(((n : ℝ) ^ 2 - 1) * sin ((n : ℝ) * s) * sin s)) s := by
          have hc' : HasDerivAt (fun t => cos ((n : ℝ) * t)) (-((n : ℝ) * sin ((n : ℝ) * s))) s := by
            have := (hasDerivAt_cos ((n : ℝ) * s)).comp s ((hasDerivAt_id' s).const_mul (n : ℝ))
            exact this.congr_deriv (by ring)
          have hs' : HasDerivAt (fun t => sin ((n : ℝ) * t)) ((n : ℝ) * cos ((n : ℝ) * s)) s := by
            have := (hasDerivAt_sin ((n : ℝ) * s)).comp s ((hasDerivAt_id' s).const_mul (n : ℝ))
            exact this.congr_deriv (by ring)
          have h1 := ((hc'.const_mul (n : ℝ)).mul (hasDerivAt_sin s)).sub
            (hs'.mul (hasDerivAt_cos s))
          exact h1.congr_deriv (by ring)
        rw [hds.deriv]
        have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        have hns : 0 < sin ((n : ℝ) * s) :=
          sin_pos_of_pos_of_lt_pi (mul_pos hn_pos hs.1) ((lt_div_iff₀' hn_pos).mp hs.2)
        have hss : 0 < sin s := hsin_pos s ⟨hs.1, hs.2.le⟩
        nlinarith [mul_pos (mul_pos hn2 hns) hss]
      have := hphi_anti ⟨le_rfl, div_nonneg pi_pos.le hn_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
      simp only [mul_zero, sin_zero] at this
      linarith
  -- Find `δ ∈ (0, π / n)` where `C * sin (n * δ) > a * sin δ`.
  obtain ⟨δ, hδ0, hδlt, hδpos⟩ : ∃ δ, 0 < δ ∧ δ < π / n ∧ a * sin δ < C * sin ((n : ℝ) * δ) := by
    have hlim : Tendsto (fun u : ℝ => sin ((n : ℝ) * u) / sin u) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
      have hnum : Tendsto (fun u : ℝ => sin ((n : ℝ) * u) / u) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
        have hd : HasDerivAt (fun u : ℝ => sin ((n : ℝ) * u)) (n : ℝ) 0 := by
          have h1 := (hasDerivAt_sin ((n : ℝ) * 0)).comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul (n : ℝ))
          exact h1.congr_deriv (by simp)
        simpa [sin_zero, div_eq_inv_mul] using hd.tendsto_slope_zero_right
      have hden : Tendsto (fun u : ℝ => sin u / u) (𝓝[>] 0) (𝓝 1) := by
        have hd := (hasDerivAt_sin (0 : ℝ)).tendsto_slope_zero_right
        simpa [sin_zero, cos_zero, div_eq_inv_mul] using hd
      have hq := hnum.div hden one_ne_zero
      rw [div_one] at hq
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have hu_ne : u ≠ 0 := (Set.mem_Ioi.mp hu).ne'
      simp only [Pi.div_apply]
      field_simp [hu_ne]
    have hlt_n : a / C < (n : ℝ) := by
      rw [div_lt_iff₀ hc]
      have := mul_lt_mul_of_pos_right hC hn_pos
      rw [div_mul_cancel₀ a hn_pos.ne'] at this
      linarith
    have hev := (hlim.eventually (Ioi_mem_nhds hlt_n)).and (Ioo_mem_nhdsGT (div_pos pi_pos hn_pos))
    obtain ⟨δ, h1, hδ0, hδlt⟩ := hev.exists
    refine ⟨δ, hδ0, hδlt, ?_⟩
    have hsinδ : 0 < sin δ := sin_pos_of_pos_of_lt_pi hδ0
      (hδlt.trans (div_lt_self pi_pos (by exact_mod_cast (show 1 < n by omega))))
    have h2 : a < C * (sin ((n : ℝ) * δ) / sin δ) := by
      have := mul_lt_mul_of_pos_left h1 hc
      rwa [mul_div_cancel₀ a hc.ne'] at this
    have := mul_lt_mul_of_pos_right h2 hsinδ
    rwa [mul_assoc, div_mul_cancel₀ _ hsinδ.ne'] at this
  let f : ℝ → ℝ := fun u => C * sin ((n : ℝ) * u) - a * sin u
  have hfpi : f (π / n) < 0 := by
    dsimp [f]
    rw [mul_div_cancel₀ π hn_pos.ne', sin_pi, mul_zero, zero_sub]
    have hsin_pos : 0 < sin (π / n) := sin_pos_of_pos_of_lt_pi (div_pos pi_pos hn_pos)
      (div_lt_self pi_pos (by exact_mod_cast (show 1 < n by omega)))
    linarith [mul_pos ha hsin_pos]
  obtain ⟨uStar, hu_mem, hfStar⟩ := intermediate_value_Icc' hδlt.le
    (by fun_prop : Continuous f).continuousOn ⟨hfpi.le, (sub_pos.mpr hδpos).le⟩
  have hu_ioo : uStar ∈ Set.Ioo 0 (π / n) := by
    refine ⟨lt_of_lt_of_le hδ0 hu_mem.1, lt_of_le_of_ne hu_mem.2 (fun h => by rw [h] at hfStar; linarith)⟩
  have heq_Star : a * sin uStar = C * sin ((n : ℝ) * uStar) := by
    dsimp [f] at hfStar; linarith
  have hu_uniq : ∀ u ∈ Set.Ioo 0 (π / n), a * sin u = C * sin ((n : ℝ) * u) → u = uStar := by
    intro u hu heq
    have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1
      (hu.2.trans (div_lt_self pi_pos (by exact_mod_cast (show 1 < n by omega))))
    have hsS : 0 < sin uStar := sin_pos_of_pos_of_lt_pi hu_ioo.1
      (hu_ioo.2.trans (div_lt_self pi_pos (by exact_mod_cast (show 1 < n by omega))))
    have h1 : sin ((n : ℝ) * u) / sin u = a / C := by field_simp [hsu.ne', hc.ne']; linarith
    have h2 : sin ((n : ℝ) * uStar) / sin uStar = a / C := by field_simp [hsS.ne', hc.ne']; linarith
    exact hg_anti.injOn ⟨hu.1, hu.2.le⟩ ⟨hu_ioo.1, hu_ioo.2.le⟩ (h1.trans h2.symm)
  -- Connect to Danskin right slope.
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  obtain ⟨r, hr, hl, -, ⟨xStar, hxStar, hr_eq⟩, -⟩ :=
    danskin_right_slope_at_pi i0 true (fun _ => a) hc
  have hnotdiff : ¬ DifferentiableAt ℝ (energy true (fun _ : Fin n => a) C) π := by
    rw [cosine_at_pi_iff_n_ge_two hn (fun _ => ha) hc]
    rintro (hCle | ⟨j, hj⟩)
    · have h1 := (weight_C_le_two_chi_iff (fun _ => ha) hc).mp hCle
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have := mul_lt_mul_of_pos_right hC hn_pos
      rw [div_mul_cancel₀ a hn_pos.ne'] at this
      have h2 : C * ((n : ℝ) * a⁻¹) > 1 := by
        rw [gt_iff_lt, ← mul_assoc, ← div_eq_mul_inv, one_lt_div ha]; linarith
      linarith
    · have hthr := (weight_A_le_two_chi_iff (fun _ => ha) hc j).mp hj
      have her : ∑ _i ∈ Finset.univ.erase j, a⁻¹ = ((n : ℝ) - 1) * a⁻¹ := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [her, mul_add, ← mul_assoc, mul_comm a ((n : ℝ) - 1), mul_assoc, mul_inv_cancel₀ ha.ne', mul_one] at hthr
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have : 0 < a * C⁻¹ := mul_pos ha (inv_pos.mpr hc)
      linarith
  have htau_ne : C * force true (π - ∑ j, xStar j) ≠ 0 := by
    intro h0
    rw [h0, abs_zero, neg_zero] at hr_eq
    rw [hr_eq] at hr hl; rw [neg_zero] at hl
    exact hnotdiff (join_zero hl hr)
  have hall_eq_uStar : ∀ (u : Fin n → ℝ) (u0 : ℝ),
      (∀ i, u i ∈ Set.Ioo 0 π) → 0 < u0 → (∑ i, u i) + u0 = π →
      (∀ i, a * sin (u i) = C * sin u0) → ∀ i, u i = uStar := by
    intro u u0 hu hu0 hsum hst
    have hle_pi2 : ∀ i, u i ≤ π / 2 := by
      intro i
      by_contra hgt; push Not at hgt
      obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases h : i = i0
        · exact ⟨i1, h ▸ hi01.symm⟩
        · exact ⟨i0, Ne.symm h⟩
      have hsin_eq : sin (u j) = sin (u i) := mul_left_cancel₀ ha.ne' (by linarith [hst j, hst i])
      have hsum_ij : π ≤ u i + u j := by
        rcases le_or_gt (u j) (π / 2) with hle | hgt'
        · have h1 : sin (π - u i) = sin (u j) := by rw [sin_pi_sub, hsin_eq]
          have heq : π - u i = u j :=
            strictMonoOn_sin.injOn ⟨by linarith [(hu i).2], by linarith⟩
              ⟨by linarith [(hu j).1], hle⟩ h1
          linarith
        · linarith
      have hpair : u i + u j ≤ ∑ k, u k := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hu k).1.le
        rwa [Finset.sum_pair hji.symm] at hle
      linarith
    have hall_same (i : Fin n) : u i = u i0 := by
      have hsin_eq : sin (u i) = sin (u i0) := mul_left_cancel₀ ha.ne' (by linarith [hst i, hst i0])
      exact strictMonoOn_sin.injOn ⟨by linarith [(hu i).1, pi_pos], hle_pi2 i⟩
        ⟨by linarith [(hu i0).1, pi_pos], hle_pi2 i0⟩ hsin_eq
    have hsum_u : ∑ k, u k = (n : ℝ) * u i0 := by simp [hall_same]
    have hu0_eq : u0 = π - (n : ℝ) * u i0 := by linarith
    have heq_i0 : a * sin (u i0) = C * sin ((n : ℝ) * u i0) := by
      have h1 := hst i0; rw [hu0_eq, sin_pi_sub] at h1; exact h1
    have hi0_lt : u i0 < π / n := by rw [lt_div_iff₀' hn_pos]; linarith
    have hi0_eq : u i0 = uStar := hu_uniq (u i0) ⟨(hu i0).1, hi0_lt⟩ heq_i0
    intro i; rw [hall_same i, hi0_eq]
  have htau_abs : |C * force true (π - ∑ j, xStar j)| = a * sin uStar := by
    obtain ⟨hp1, -, hp3⟩ := min_principal_repr i0 true
      (fun _ => ha) hc pi_pos.le le_rfl xStar hxStar
    rcases lt_or_gt_of_ne htau_ne with hneg | hpos
    · obtain ⟨hu, hu0, hsum⟩ := hp3 rfl hneg
      simp only [ite_true] at hu hu0 hsum
      have hst (i : Fin n) : a * sin (-wrap (xStar i)) = C * sin (-wrap (π - ∑ j, xStar j)) := by
        rw [sin_neg, sin_neg, sin_wrap, sin_wrap]
        have := stationary true (fun _ : Fin n => a) C π xStar hxStar i
        simp only [force, ite_true] at this; linarith
      have hu_eq := hall_eq_uStar _ _ hu hu0.1 hsum hst i0
      rw [abs_of_neg hneg]
      have := hst i0; rw [hu_eq, sin_neg, sin_wrap] at this
      change -(C * sin (π - ∑ j, xStar j)) = a * sin uStar; linarith
    · obtain ⟨hu, hu0, hsum⟩ := hp1 hpos
      simp only [ite_true] at hu hu0 hsum
      have hst (i : Fin n) : a * sin (wrap (xStar i)) = C * sin (wrap (π - ∑ j, xStar j)) := by
        rw [sin_wrap, sin_wrap]
        exact stationary true (fun _ : Fin n => a) C π xStar hxStar i
      have hu_eq := hall_eq_uStar _ _ hu hu0.1 hsum hst i0
      rw [abs_of_pos hpos]
      have := hst i0; rw [hu_eq, sin_wrap] at this
      change C * sin (π - ∑ j, xStar j) = a * sin uStar
      exact this.symm
  rw [hr_eq, htau_abs] at hr hl
  rw [neg_neg] at hl
  exact ⟨uStar, ⟨hu_ioo, heq_Star, hr, hl⟩, fun u ⟨hu, heq, _, _⟩ => hu_uniq u hu heq⟩

/-- Closed-form equal-weight cosine kink for `n = 2`, `a > 0`, `C > a / 2`:
right slope `-a / (2 * C) * √(4 * C ^ 2 - a ^ 2)` and left slope `+a / (2 * C) * √(4 * C ^ 2 - a ^ 2)`. -/
theorem equal_weight_cosine_kink_n_two {a C : ℝ} (ha : 0 < a) (hC : a / 2 < C) :
    HasDerivWithinAt (energy true (fun _ : Fin 2 => a) C)
      (-(a / (2 * C) * √(4 * C ^ 2 - a ^ 2))) (Set.Ici π) π ∧
    HasDerivWithinAt (energy true (fun _ : Fin 2 => a) C)
      (a / (2 * C) * √(4 * C ^ 2 - a ^ 2)) (Set.Iic π) π := by
  have hc : 0 < C := by linarith
  obtain ⟨u, ⟨hu, heq, hr, hl⟩, -⟩ := equal_weight_cosine_kink_n_ge_two (n := 2) le_rfl ha (by norm_num; exact hC)
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])
  have hcos : cos u = a / (2 * C) := by
    rw [Nat.cast_ofNat, sin_two_mul] at heq
    have : 2 * C * cos u = a := mul_right_cancel₀ hsu.ne' (by linarith)
    field_simp [hc.ne']; linarith
  have hsin_eq : sin u = √(4 * C ^ 2 - a ^ 2) / (2 * C) := by
    have hsq : sin u ^ 2 = (4 * C ^ 2 - a ^ 2) / (2 * C) ^ 2 := by
      have := sin_sq_add_cos_sq u; rw [hcos] at this; field_simp [hc.ne'] at this ⊢; linarith
    rw [← sqrt_sq hsu.le, hsq, sqrt_div (by nlinarith), sqrt_sq (by positivity)]
  have hval : a * sin u = a / (2 * C) * √(4 * C ^ 2 - a ^ 2) := by rw [hsin_eq]; ring
  rw [hval] at hr hl
  exact ⟨hr, hl⟩

/-- Closed-form equal-weight cosine kink for `n = 3`, `a > 0`, `C > a / 3`:
right slope `-(a / 2 * √(3 - a / C))` and left slope `+(a / 2 * √(3 - a / C))`. -/
theorem equal_weight_cosine_kink_n_three {a C : ℝ} (ha : 0 < a) (hC : a / 3 < C) :
    HasDerivWithinAt (energy true (fun _ : Fin 3 => a) C)
      (-(a / 2 * √(3 - a / C))) (Set.Ici π) π ∧
    HasDerivWithinAt (energy true (fun _ : Fin 3 => a) C)
      (a / 2 * √(3 - a / C)) (Set.Iic π) π := by
  have hc : 0 < C := by linarith
  obtain ⟨u, ⟨hu, heq, hr, hl⟩, -⟩ := equal_weight_cosine_kink_n_ge_two (n := 3) (by omega) ha (by norm_num; exact hC)
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, pi_pos])
  have hsin3 : sin ((3 : ℝ) * u) = sin u * (3 - 4 * sin u ^ 2) := by
    have h1 := sin_three_mul u; ring_nf at h1 ⊢; linarith
  rw [Nat.cast_ofNat, hsin3] at heq
  have hsq : sin u ^ 2 = (3 - a / C) / 4 := by
    have h1 : a = C * (3 - 4 * sin u ^ 2) := mul_left_cancel₀ hsu.ne' (by linarith)
    field_simp [hc.ne'] at h1 ⊢; linarith
  have h3a : 0 < 3 - a / C := by
    have : a / C < 3 := by rw [div_lt_iff₀ hc]; linarith
    linarith
  have hsin_eq : sin u = √(3 - a / C) / 2 := by
    rw [← sqrt_sq hsu.le, hsq, sqrt_div h3a.le, show √4 = 2 by norm_num]
  have hval : a * sin u = a / 2 * √(3 - a / C) := by rw [hsin_eq]; ring
  rw [hval] at hr hl
  exact ⟨hr, hl⟩

/-- Closed-form equal-weight cosine kink for ALL `n ≥ 1` when `C = a > 0`:
right slope `-a * sin (π / (n + 1))` and left slope `+a * sin (π / (n + 1))`. -/
theorem equal_weight_cosine_kink_equal_C (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    HasDerivWithinAt (energy true (fun _ : Fin n => a) a)
      (-(a * sin (π / ((n : ℝ) + 1)))) (Set.Ici π) π ∧
    HasDerivWithinAt (energy true (fun _ : Fin n => a) a)
      (a * sin (π / ((n : ℝ) + 1))) (Set.Iic π) π := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨-, hr, hl⟩ := (cosine_at_pi_iff_n_one (A := fun _ : Fin 1 => a) ha ha).2 rfl
    have hsin : sin (π / ((1 : ℕ) + 1 : ℝ)) = 1 := by norm_num [sin_pi_div_two]
    rw [hsin, mul_one]
    exact ⟨hr, hl⟩
  · have hC : a / (n : ℝ) < a := div_lt_self ha (by exact_mod_cast hn2)
    obtain ⟨u, ⟨hu, heq, hr, hl⟩, -⟩ := equal_weight_cosine_kink_n_ge_two hn2 ha hC
    have hsin_eq' : sin ((n : ℝ) * u) = sin u := mul_left_cancel₀ ha.ne' heq.symm
    have hu_eq : u = π / ((n : ℝ) + 1) := by
      have hnu_pos : 0 < (n : ℝ) * u := mul_pos (by positivity) hu.1
      have hnu_lt : (n : ℝ) * u < π := (lt_div_iff₀' (by positivity)).mp hu.2
      have hu_lt_pi2 : u < π / 2 := hu.2.trans_le
        (div_le_div_of_nonneg_left pi_pos.le two_pos (by exact_mod_cast hn2))
      rcases le_or_gt ((n : ℝ) * u) (π / 2) with hle | hgt
      · have : (n : ℝ) * u = u := strictMonoOn_sin.injOn
          ⟨by linarith, hle⟩ ⟨by linarith [hu.1], hu_lt_pi2.le⟩ hsin_eq'
        have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith [hu.1]
      · have h1 : sin (π - (n : ℝ) * u) = sin u := by rw [sin_pi_sub, hsin_eq']
        have h2 : π - (n : ℝ) * u = u := strictMonoOn_sin.injOn
          ⟨by linarith, by linarith⟩ ⟨by linarith [hu.1], hu_lt_pi2.le⟩ h1
        have hden : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden]; linarith
    rw [hu_eq] at hr hl
    exact ⟨hr, hl⟩

end PiCusp

/-! ## Section 3: Full Hessian spectrum, `D`-sign criterion, and near-equal-weight eigenvector stability -/

section HessianSpectrum

variable {n : ℕ}

/-- Full angular Hessian matrix at alignment: `H(A, C) = diag(A) + C • 1 1^T`. -/
def hessian (A : Fin n → ℝ) (C : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal A + Matrix.of fun _ _ => C

/-- Full angular Hessian matrix at general `(t, x)`:
`H_p(A, C, t, x) = diag(A_i cos x_i) + C * stiffness p (t - ∑ x_i) • 1 1^T`. -/
def hessianAt (p : Bool) (A : Fin n → ℝ) (C t : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  hessian (fun i => A i * cos (x i)) (C * stiffness p (t - ∑ i, x i))

/-- `hessian A C` is Hermitian (real symmetric). -/
theorem hessian_isHermitian (A : Fin n → ℝ) (C : ℝ) : (hessian A C).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hessian, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.of_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Quadratic form of `hessian A C` on `v`: `v ⬝ᵥ (hessian A C *ᵥ v) = ∑ A_i v_i^2 + C (∑ v_i)^2`. -/
theorem hessian_quadForm (A : Fin n → ℝ) (C : ℝ) (v : Fin n → ℝ) :
    dotProduct v (hessian A C *ᵥ v) = (∑ i, A i * v i ^ 2) + C * (∑ i, v i) ^ 2 := by
  simp only [dotProduct, mulVec, hessian, Matrix.add_apply, Matrix.diagonal_apply, Matrix.of_apply]
  have h1 : ∀ i : Fin n, v i * ∑ j, ((if i = j then A i else 0) + C) * v j =
      A i * v i ^ 2 + C * v i * ∑ j, v j := by
    intro i
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.mul_sum]
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- `hessianAt p A C t x` matches `T001_151.second p A C t x` on every direction `v`. -/
theorem hessianAt_quadForm_eq_second (p : Bool) (A : Fin n → ℝ) (C t : ℝ) (x v : Fin n → ℝ) :
    dotProduct v (hessianAt p A C t x *ᵥ v) = second p A C t x v := by
  rw [hessianAt, hessian_quadForm, second]

/-- Positive definiteness of `hessian A C` for `A_i > 0` and `C ≥ 0`. -/
theorem hessian_posDef {A : Fin n → ℝ} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 ≤ C) :
    (hessian A C).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hessian_isHermitian A C, fun v hv => ?_⟩
  simp only [star_trivial]
  rw [hessian_quadForm]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  have h1 : 0 < ∑ j, A j * v j ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (ha j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (ha i) (sq_pos_of_ne_zero hi)⟩
  have h2 : 0 ≤ C * (∑ j, v j) ^ 2 := mul_nonneg hc (sq_nonneg _)
  linarith

/-- Exact trace of `hessian A C`: `Tr(H) = ∑ i, A i + n * C`. -/
theorem trace_hessian (A : Fin n → ℝ) (C : ℝ) :
    (hessian A C).trace = (∑ i, A i) + (n : ℝ) * C := by
  simp [Matrix.trace, Matrix.diag, hessian, Finset.sum_add_distrib]

/-- **Exact secular / rank-one determinant identity (for ALL `A : Fin n → ℝ` and `C : ℝ`):**
`det (diag(A) + C • 1 1^T) = (∏ i, A i) + C * ∑ i, ∏ j ∈ univ.erase i, A j`. -/
theorem det_diag_add_const (A : Fin n → ℝ) (C : ℝ) :
    (hessian A C).det = (∏ i, A i) + C * ∑ i, ∏ j ∈ Finset.univ.erase i, A j := by
  -- Use multilinearity in the rows (or direct induction on `n` via Laplace/row operations):
  -- For `M_k` replacing rows `< k` of `diag(A)` by `A_i e_i + C • 1`, since `C • 1` has rank 1,
  -- any determinant with ≥ 2 constant rows `C • 1` vanishes!
  -- Cleanest proof in Lean: write `hessian A C = fun i => row0 i + row1 i` where `row0 i = Pi.single i (A i)`
  -- and `row1 i = fun _ => C`, expand `det` as a sum over `s : Finset (Fin n)` of determinants of rows choosing
  -- `row1` on `s` and `row0` on `sᶜ`. Every `s` with `s.card ≥ 2` has two identical rows (`det = 0`)!
  let row0 : Fin n → Fin n → ℝ := fun i => Pi.single i (A i)
  let row1 : Fin n → Fin n → ℝ := fun _ => fun _ => C
  have hH_eq : hessian A C = Matrix.of fun i => row0 i + row1 i := by
    ext i j
    simp [hessian, Matrix.diagonal_apply, row0, row1, Pi.single_apply, eq_comm]
  rw [hH_eq]
  -- Expand multilinear map `Matrix.detRowAlternating` over sums in each row.
  have hexp : ∀ (s : Finset (Fin n)) (M : Fin n → Fin n → ℝ),
      (Matrix.of fun i => if i ∈ s then row0 i + row1 i else M i).det =
        ∑ t ∈ s.powerset,
          (Matrix.of fun i => if i ∈ t then row1 i else if i ∈ s then row0 i else M i).det := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro M; simp
    | insert a s' ha ih =>
      intro M
      let f0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i => if i ∈ s' then row0 i + row1 i else M i
      have hsplit : (Matrix.of fun i => if i ∈ insert a s' then row0 i + row1 i else M i) =
          f0.updateRow a (row0 a + row1 a) := by
        ext i j
        by_cases h : i = a
        · subst h; simp [Matrix.updateRow_self]
        · simp [f0, h]
      rw [hsplit, Matrix.det_updateRow_add]
      have hL : f0.updateRow a (row0 a) =
          Matrix.of fun i => if i ∈ s' then row0 i + row1 i else Function.update M a (row0 a) i := by
        ext i j; by_cases h : i = a
        · subst h; simp [Matrix.updateRow_self, ha]
        · simp [f0, h]
      have hR : f0.updateRow a (row1 a) =
          Matrix.of fun i => if i ∈ s' then row0 i + row1 i else Function.update M a (row1 a) i := by
        ext i j; by_cases h : i = a
        · subst h; simp [Matrix.updateRow_self, ha]
        · simp [f0, h]
      rw [hL, hR, ih (Function.update M a (row0 a)), ih (Function.update M a (row1 a))]
      rw [Finset.powerset_insert, Finset.sum_union]
      · congr 1
        · refine Finset.sum_congr rfl fun t ht => ?_
          congr 1; ext i j
          have ha_nt : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
          by_cases hi : i = a
          · subst hi; simp [ha, ha_nt]
          · simp [hi]
        · rw [Finset.sum_image (by
            intro t1 ht1 t2 ht2 h
            have h1 : a ∉ t1 := fun hm => ha (Finset.mem_powerset.mp ht1 hm)
            have h2 : a ∉ t2 := fun hm => ha (Finset.mem_powerset.mp ht2 hm)
            have := congrArg (fun u => Finset.erase u a) h
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
          refine Finset.sum_congr rfl fun t ht => ?_
          congr 1; ext i j
          by_cases hi : i = a
          · subst hi; simp [ha]
          · simp [hi]
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
  have hall := hexp Finset.univ row0
  simp only [Finset.mem_univ, ite_true] at hall
  change (Matrix.of fun i => row0 i + row1 i).det = _
  rw [hall]
  have hzero : ∀ t ∈ (Finset.univ : Finset (Fin n)).powerset, 2 ≤ t.card →
      (Matrix.of fun i => if i ∈ t then row1 i else row0 i).det = 0 := by
    intro t _ ht2
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < t.card)
    exact Matrix.det_zero_of_row_eq hab (by ext j; simp [ha, hb, row1])
  have hpart : ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      (Matrix.of fun i => if i ∈ t then row1 i else row0 i).det =
      (Matrix.of fun i => row0 i).det +
      ∑ i : Fin n, (Matrix.of fun k => if k = i then row1 k else row0 k).det := by
    let S01 : Finset (Finset (Fin n)) := insert ∅ (Finset.univ.image fun i : Fin n => ({i} : Finset (Fin n)))
    have hsub : S01 ⊆ (Finset.univ : Finset (Fin n)).powerset := fun t _ => Finset.mem_powerset.mpr (Finset.subset_univ t)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp)]
      have h0 : (Matrix.of fun i => if i ∈ (∅ : Finset (Fin n)) then row1 i else row0 i).det =
          (Matrix.of fun i => row0 i).det := by
        apply congrArg (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)
        ext i j; simp
      rw [h0, Finset.sum_image (by intro a _ b _ h; exact Finset.singleton_injective h)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      apply congrArg (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ)
      ext k j; simp
    · intro t ht ht01
      apply hzero t ht
      by_contra hlt; push Not at hlt
      have hcard : t.card = 0 ∨ t.card = 1 := by omega
      rcases hcard with h0 | h1
      · exact ht01 (Finset.mem_insert.mpr (Or.inl (Finset.card_eq_zero.mp h0)))
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        exact ht01 (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
  rw [hpart]
  have hdiag : (Matrix.of fun i => row0 i).det = ∏ i, A i := by
    have hEqM : (Matrix.of fun i => row0 i) = Matrix.diagonal A := by
      ext i j
      change Pi.single (M := fun _ => ℝ) i (A i) j = Matrix.diagonal A i j
      by_cases h : i = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne (Ne.symm h), Matrix.diagonal_apply_ne _ h]
    rw [hEqM, Matrix.det_diagonal]
  have hone (i : Fin n) :
      (Matrix.of fun k => if k = i then row1 k else row0 k).det =
        C * ∏ j ∈ Finset.univ.erase i, A j := by
    rw [Matrix.det_apply']
    -- Only `σ = 1` survives: if `σ k ≠ k` for some `k ≠ i`, then `(row0 k) (σ k) = 0`.
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Matrix.of_apply, ite_true, row1]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1, row0]
    · intro σ _ hσ1
      obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
        by_contra h; push Not at h; exact hσ1 (Equiv.ext h)
      -- Pick `j` with `σ j ≠ i ∧ σ j ≠ j`: if `σ k = i`, take `j = i` (then `σ i ≠ σ k = i`).
      obtain ⟨j, hσji, hσjj⟩ : ∃ j, σ j ≠ i ∧ σ j ≠ j := by
        by_cases hki : σ k = i
        · have hne : σ i ≠ i := by intro hfix; exact hk (hki.trans (σ.injective (hki.trans hfix.symm)).symm)
          exact ⟨i, hne, hne⟩
        · exact ⟨k, hki, hk⟩
      have hprod0 : ∏ l : Fin n, (Matrix.of fun m => if m = i then row1 m else row0 m) (σ l) l = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hσji, row0, hσjj.symm])
      rw [hprod0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ 1) h
  rw [hdiag, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hone i

/-- Exact determinant of `hessian A C` for `A_i ≠ 0`:
`det (hessian A C) = (∏ i, A i) * (1 + C * ∑ i, (A i)⁻¹)`. -/
theorem det_hessian {A : Fin n → ℝ} (ha : ∀ i, A i ≠ 0) (C : ℝ) :
    (hessian A C).det = (∏ i, A i) * (1 + C * ∑ i, (A i)⁻¹) := by
  rw [det_diag_add_const A C]
  have hsum : (∏ i, A i) * ∑ i, (A i)⁻¹ = ∑ i, ∏ j ∈ Finset.univ.erase i, A j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ A (Finset.mem_univ i)]
    field_simp [ha i]
  rw [← hsum]; ring

/-- Exact secular equation for `det (λ • 1 - hessian A C)`:
`det (λ • 1 - hessian A C) = (∏ i, (λ - A i)) - C * ∑ i, ∏ j ∈ univ.erase i, (λ - A j)`
(see `det_sub_hessian_factored` for the factored form when `∀ i, λ ≠ A i`). -/
theorem det_sub_hessian (A : Fin n → ℝ) (C lam : ℝ) :
    (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - hessian A C).det =
      (∏ i, (lam - A i)) - C * ∑ i, ∏ j ∈ Finset.univ.erase i, (lam - A j) := by
  have hmat : lam • (1 : Matrix (Fin n) (Fin n) ℝ) - hessian A C =
      hessian (fun i => lam - A i) (-C) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hessian]; ring
    · simp [hessian, h]
  rw [hmat, det_diag_add_const]; ring

/-- Factored secular equation away from diagonal entries `∀ i, lam ≠ A i`. -/
theorem det_sub_hessian_factored {A : Fin n → ℝ} (C lam : ℝ) (hne : ∀ i, lam ≠ A i) :
    (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - hessian A C).det =
      (∏ i, (lam - A i)) * (1 - C * ∑ i, (lam - A i)⁻¹) := by
  have hmat : lam • (1 : Matrix (Fin n) (Fin n) ℝ) - hessian A C =
      hessian (fun i => lam - A i) (-C) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hessian]; ring
    · simp [hessian, h]
  rw [hmat, det_hessian (fun i => sub_ne_zero.mpr (hne i)) (-C)]; ring

/-! ### Eigenvalues in descending and ascending order, Cauchy interlacing, and sharp bounds -/

/-- Eigenvalues of `hessian A C` in descending order: `λ_0 ≥ λ_1 ≥ ... ≥ λ_{n-1}`. -/
def hessianEigDesc (A : Fin n → ℝ) (C : ℝ) : Fin n → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hessian_isHermitian A C)).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))

/-- Matching orthonormal basis of eigenvectors of `hessian A C` in descending order. -/
def hessianBasisDesc (A : Fin n → ℝ) (C : ℝ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hessian_isHermitian A C)).eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n))

/-- Eigenvalues of `hessian A C` in ascending order: `λ_0 ≤ λ_1 ≤ ... ≤ λ_{n-1}`. -/
def hessianEigAsc (A : Fin n → ℝ) (C : ℝ) : Fin n → ℝ :=
  fun k => hessianEigDesc A C k.rev

theorem hessianEigDesc_antitone (A : Fin n → ℝ) (C : ℝ) : Antitone (hessianEigDesc A C) :=
  LinearMap.IsSymmetric.eigenvalues_antitone ..

theorem hessianEigAsc_monotone (A : Fin n → ℝ) (C : ℝ) : Monotone (hessianEigAsc A C) := by
  intro i j hij
  exact hessianEigDesc_antitone A C (Fin.rev_le_rev.mpr hij)

theorem hessian_mulVec_basis (A : Fin n → ℝ) (C : ℝ) (k : Fin n) :
    hessian A C *ᵥ ⇑(hessianBasisDesc A C k) =
      (hessianEigDesc A C k) • ⇑(hessianBasisDesc A C k) := by
  have h := congrArg WithLp.ofLp
    ((Matrix.isSymmetric_toEuclideanLin_iff.mpr (hessian_isHermitian A C)).apply_eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) k)
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq] at h
  exact h

/-- Spectral expansion of `‖v‖^2`, `v^T H v`, and `‖H v - μ v‖^2` in `hessianBasisDesc`. -/
lemma hessian_spectral_expansions (A : Fin n → ℝ) (C : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (∑ k, (inner ℝ (hessianBasisDesc A C k) v) ^ 2 = ∑ i, (v i) ^ 2) ∧
    (dotProduct (⇑v) (hessian A C *ᵥ ⇑v) =
      ∑ k, hessianEigDesc A C k * (inner ℝ (hessianBasisDesc A C k) v) ^ 2) ∧
    (∀ μ : ℝ,
      ∑ i, ((hessian A C *ᵥ ⇑v) i - μ * v i) ^ 2 =
        ∑ k, (hessianEigDesc A C k - μ) ^ 2 * (inner ℝ (hessianBasisDesc A C k) v) ^ 2) := by
  let b := hessianBasisDesc A C
  have hnorm : ∑ k, (inner ℝ (b k) v) ^ 2 = ∑ i, (v i) ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right v
    have h2 : ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    simpa only [Real.norm_eq_abs, sq_abs] using h1.trans h2
  have hinner_eq (x y : EuclideanSpace ℝ (Fin n)) :
      inner ℝ x y = dotProduct (⇑x) (⇑y) := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hT (x : EuclideanSpace ℝ (Fin n)) :
      Matrix.toEuclideanLin (hessian A C) x =
        WithLp.toLp 2 (hessian A C *ᵥ ⇑x) := rfl
  have hHv_inner (k : Fin n) :
      inner ℝ (b k) (WithLp.toLp 2 (hessian A C *ᵥ ⇑v)) =
        hessianEigDesc A C k * inner ℝ (b k) v := by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hessian_isHermitian A C)
    change inner ℝ (b k) (Matrix.toEuclideanLin (hessian A C) v) = _
    rw [← hsym (b k) v]
    have heig : Matrix.toEuclideanLin (hessian A C) (b k) = hessianEigDesc A C k • b k := by
      ext i; exact congrFun (hessian_mulVec_basis A C k) i
    rw [heig, real_inner_smul_left]
  have hquad : dotProduct (⇑v) (hessian A C *ᵥ ⇑v) =
      ∑ k, hessianEigDesc A C k * (inner ℝ (b k) v) ^ 2 := by
    have h1 : dotProduct (⇑v) (hessian A C *ᵥ ⇑v) =
        inner ℝ v (WithLp.toLp 2 (hessian A C *ᵥ ⇑v)) :=
      (hinner_eq v (WithLp.toLp 2 (hessian A C *ᵥ ⇑v))).symm
    rw [h1, ← b.sum_inner_mul_inner v (WithLp.toLp 2 (hessian A C *ᵥ ⇑v))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hHv_inner k, real_inner_comm v (b k)]; ring
  refine ⟨hnorm, hquad, fun μ => ?_⟩
  let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (hessian A C *ᵥ ⇑v) - μ • v
  have hr_norm : ∑ i, ((hessian A C *ᵥ ⇑v) i - μ * v i) ^ 2 = ∑ k, (inner ℝ (b k) r) ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right r
    have h2 : ‖r‖ ^ 2 = ∑ i, (r i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    simpa only [r, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs] using
      h2.symm.trans h1.symm
  rw [hr_norm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hrk : inner ℝ (b k) r = (hessianEigDesc A C k - μ) * inner ℝ (b k) v := by
    dsimp [r]
    rw [inner_sub_right, hHv_inner k, real_inner_smul_right]; ring
  rw [hrk, mul_pow]

/-- **Cauchy eigenvalue interlacing for `hessian A C = diag(A) + C • 1 1^T` (`C ≥ 0`):**
When `A` is monotone (`A 0 ≤ A 1 ≤ ... ≤ A (n-1)`):
1. `A k ≤ hessianEigAsc A C k` for every `k : Fin n`;
2. `hessianEigAsc A C k ≤ A ⟨k.1 + 1, hk⟩` whenever `k.1 + 1 < n`;
3. If `StrictMono A` and `0 < C`, then both inequalities are **strict** (`A k < λ_k < A (k + 1)`). -/
theorem hessian_eigenvalues_interlace {A : Fin n → ℝ} {C : ℝ}
    (hA : Monotone A) (hc : 0 ≤ C) :
    (∀ k : Fin n, A k ≤ hessianEigAsc A C k) ∧
    (∀ (k : Fin n) (hk : k.1 + 1 < n), hessianEigAsc A C k ≤ A ⟨k.1 + 1, hk⟩) ∧
    (StrictMono A → 0 < C →
      (∀ k : Fin n, A k < hessianEigAsc A C k) ∧
      (∀ (k : Fin n) (hk : k.1 + 1 < n), hessianEigAsc A C k < A ⟨k.1 + 1, hk⟩)) := by
  let b := hessianBasisDesc A C
  -- Helper: given two subspaces `U, W` of `EuclideanSpace ℝ (Fin n)` with `n < finrank U + finrank W`,
  -- there exists a nonzero vector in `U ⊓ W`.
  have hexists_inter : ∀ (U W : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      n < Module.finrank ℝ U + Module.finrank ℝ W → ∃ v : EuclideanSpace ℝ (Fin n), v ∈ U ∧ v ∈ W ∧ v ≠ 0 := by
    intro U W hdim
    have htop : Module.finrank ℝ (U ⊔ W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤ n := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (U ⊔ W)
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq U W
    have hpos : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) := by omega
    have hne : (U ⊓ W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨v, hv.1, hv.2, hv0⟩
  -- Part 1: `A k ≤ hessianEigAsc A C k`.
  have hlo : ∀ k : Fin n, A k ≤ hessianEigAsc A C k := by
    intro k
    -- `U = span { b j | j ≥ k.rev }` (eigenvalues ≤ `eigDesc k.rev = eigAsc k`, dim = `k.1 + 1`).
    -- `W = { v | ∀ i < k, v i = 0 }` (dim = `n - k.1`).
    let S_U : Finset (Fin n) := Finset.univ.filter fun j => k.rev ≤ j
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (b '' (S_U : Set (Fin n)))
    let S_W : Finset (Fin n) := Finset.univ.filter fun i => k ≤ i
    let eStd := EuclideanSpace.basisFun (Fin n) ℝ
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (eStd '' (S_W : Set (Fin n)))
    have hdimU : Module.finrank ℝ U = S_U.card := by
      have hli : LinearIndependent ℝ (fun j : S_U => b j.1) :=
        b.toBasis.linearIndependent.comp (fun j : S_U => j.1) Subtype.val_injective
      have hspan : U = Submodule.span ℝ (Set.range fun j : S_U => b j.1) := by
        dsimp [U]; congr 1; ext x; simp
      rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hdimW : Module.finrank ℝ W = S_W.card := by
      have hli : LinearIndependent ℝ (fun i : S_W => eStd i.1) :=
        eStd.toBasis.linearIndependent.comp (fun i : S_W => i.1) Subtype.val_injective
      have hspan : W = Submodule.span ℝ (Set.range fun i : S_W => eStd i.1) := by
        dsimp [W]; congr 1; ext x; simp
      rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hcardU : S_U.card = k.1 + 1 := by
      have hbij : S_U = (Finset.Ici k.rev) := by ext j; simp [S_U]
      rw [hbij, Fin.card_Ici, Fin.val_rev]; omega
    have hcardW : S_W.card = n - k.1 := by
      have hbij : S_W = (Finset.Ici k) := by ext i; simp [S_W]
      rw [hbij, Fin.card_Ici]
    obtain ⟨v, hvU, hvW, hv0⟩ := hexists_inter U W (by rw [hdimU, hdimW, hcardU, hcardW]; omega)
    -- `v ∈ U → ∀ j < k.rev, ⟪b j, v⟫ = 0`, so `v^T H v ≤ eigAsc k * ∑ v_i^2`.
    have hU_orth : ∀ j : Fin n, ¬ (k.rev ≤ j) → inner ℝ (b j) v = 0 := by
      intro j hj
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx => by rw [real_inner_smul_right, hx, mul_zero]) hvU
      rintro _ ⟨m, hm, rfl⟩
      have hne : j ≠ m := fun h => hj (h ▸ (Finset.mem_filter.mp hm).2)
      exact b.orthonormal.2 hne
    -- `v ∈ W → ∀ i < k, v i = 0`, so `A k * ∑ v_i^2 ≤ v^T H v`.
    have hW_zero : ∀ i : Fin n, ¬ (k ≤ i) → v i = 0 := by
      intro i hi
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
        (fun c x _ hx => by simp [hx]) hvW
      rintro _ ⟨m, hm, rfl⟩
      have hne : i ≠ m := fun h => hi (h ▸ (Finset.mem_filter.mp hm).2)
      simp [eStd, EuclideanSpace.basisFun_apply, hne]
    obtain ⟨hnorm, hquad, -⟩ := hessian_spectral_expansions A C v
    have hnorm_pos : 0 < ∑ i, (v i) ^ 2 := by
      have : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa only [Real.norm_eq_abs, sq_abs] using this
    have hupper : dotProduct (⇑v) (hessian A C *ᵥ ⇑v) ≤ hessianEigAsc A C k * ∑ i, (v i) ^ 2 := by
      rw [hquad, ← hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : k.rev ≤ j
      · exact mul_le_mul_of_nonneg_right (hessianEigDesc_antitone A C hj) (sq_nonneg _)
      · rw [hU_orth j hj]; simp
    have hlower : A k * ∑ i, (v i) ^ 2 ≤ dotProduct (⇑v) (hessian A C *ᵥ ⇑v) := by
      rw [hessian_quadForm, Finset.mul_sum]
      have hsum : ∑ i, A k * (v i) ^ 2 ≤ ∑ i, A i * (v i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : k ≤ i
        · exact mul_le_mul_of_nonneg_right (hA hi) (sq_nonneg _)
        · rw [hW_zero i hi]; simp
      linarith [mul_nonneg hc (sq_nonneg (∑ i, v i))]
    exact le_of_mul_le_mul_right (hlower.trans hupper) hnorm_pos
  -- Part 2: `hessianEigAsc A C k ≤ A ⟨k.1 + 1, hk⟩`.
  have hhi : ∀ (k : Fin n) (hk : k.1 + 1 < n), hessianEigAsc A C k ≤ A ⟨k.1 + 1, hk⟩ := by
    intro k hk
    let k1 : Fin n := ⟨k.1 + 1, hk⟩
    -- `U = span { b j | j ≤ k.rev }` (eigenvalues ≥ `eigDesc k.rev = eigAsc k`, dim = `n - k.1`).
    -- `W = { v ∈ span { eStd i | i ≤ k1 } | ∑ i, v i = 0 }` (dim ≥ `(k.1 + 2) - 1 = k.1 + 1`).
    let S_U : Finset (Fin n) := Finset.univ.filter fun j => j ≤ k.rev
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (b '' (S_U : Set (Fin n)))
    let S_W0 : Finset (Fin n) := Finset.univ.filter fun i => i ≤ k1
    let eStd := EuclideanSpace.basisFun (Fin n) ℝ
    let W0 : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (eStd '' (S_W0 : Set (Fin n)))
    let sumLin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := fun v => ∑ i, v i
        map_add' := fun x y => by simp [Finset.sum_add_distrib]
        map_smul' := fun c x => by simp [← Finset.mul_sum] }
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := W0 ⊓ LinearMap.ker sumLin
    have hdimU : Module.finrank ℝ U = S_U.card := by
      have hli : LinearIndependent ℝ (fun j : S_U => b j.1) :=
        b.toBasis.linearIndependent.comp (fun j : S_U => j.1) Subtype.val_injective
      have hspan : U = Submodule.span ℝ (Set.range fun j : S_U => b j.1) := by
        dsimp [U]; congr 1; ext x; simp
      rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hdimW0 : Module.finrank ℝ W0 = S_W0.card := by
      have hli : LinearIndependent ℝ (fun i : S_W0 => eStd i.1) :=
        eStd.toBasis.linearIndependent.comp (fun i : S_W0 => i.1) Subtype.val_injective
      have hspan : W0 = Submodule.span ℝ (Set.range fun i : S_W0 => eStd i.1) := by
        dsimp [W0]; congr 1; ext x; simp
      rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]
    have hcardU : S_U.card = n - k.1 := by
      have hbij : S_U = Finset.Iic k.rev := by ext j; simp [S_U]
      rw [hbij, Fin.card_Iic, Fin.val_rev]; omega
    have hcardW0 : S_W0.card = k.1 + 2 := by
      have hbij : S_W0 = Finset.Iic k1 := by ext i; simp [S_W0]
      rw [hbij, Fin.card_Iic]
    -- `finrank (ker sumLin) ≥ n - 1`, so `finrank W ≥ (k.1 + 2) + (n - 1) - n = k.1 + 1`.
    have hker_dim : n - 1 ≤ Module.finrank ℝ (LinearMap.ker sumLin) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker sumLin
      have h2 : Module.finrank ℝ (LinearMap.range sumLin) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range sumLin)
      rw [finrank_euclideanSpace_fin] at h1
      omega
    have hdimW : k.1 + 1 ≤ Module.finrank ℝ W := by
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq W0 (LinearMap.ker sumLin)
      have hsup : Module.finrank ℝ (W0 ⊔ LinearMap.ker sumLin : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤ n := by
        simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (W0 ⊔ LinearMap.ker sumLin)
      change k.1 + 1 ≤ Module.finrank ℝ (W0 ⊓ LinearMap.ker sumLin : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      omega
    obtain ⟨v, hvU, hvW, hv0⟩ := hexists_inter U W (by rw [hdimU, hcardU]; omega)
    have hU_orth : ∀ j : Fin n, ¬ (j ≤ k.rev) → inner ℝ (b j) v = 0 := by
      intro j hj
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun c x _ hx => by rw [real_inner_smul_right, hx, mul_zero]) hvU
      rintro _ ⟨m, hm, rfl⟩
      have hne : j ≠ m := fun h => hj (h ▸ (Finset.mem_filter.mp hm).2)
      exact b.orthonormal.2 hne
    have hW_zero : ∀ i : Fin n, ¬ (i ≤ k1) → v i = 0 := by
      intro i hi
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy => by simp [hx, hy])
        (fun c x _ hx => by simp [hx]) hvW.1
      rintro _ ⟨m, hm, rfl⟩
      have hne : i ≠ m := fun h => hi (h ▸ (Finset.mem_filter.mp hm).2)
      simp [eStd, EuclideanSpace.basisFun_apply, hne]
    have hv_sum0 : ∑ i, v i = 0 := LinearMap.mem_ker.mp hvW.2
    obtain ⟨hnorm, hquad, -⟩ := hessian_spectral_expansions A C v
    have hnorm_pos : 0 < ∑ i, (v i) ^ 2 := by
      have : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa only [Real.norm_eq_abs, sq_abs] using this
    have hlower : hessianEigAsc A C k * ∑ i, (v i) ^ 2 ≤ dotProduct (⇑v) (hessian A C *ᵥ ⇑v) := by
      rw [hquad, ← hnorm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j ≤ k.rev
      · exact mul_le_mul_of_nonneg_right (hessianEigDesc_antitone A C hj) (sq_nonneg _)
      · rw [hU_orth j hj]; simp
    have hupper : dotProduct (⇑v) (hessian A C *ᵥ ⇑v) ≤ A k1 * ∑ i, (v i) ^ 2 := by
      rw [hessian_quadForm, hv_sum0, zero_pow two_ne_zero, mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ≤ k1
      · exact mul_le_mul_of_nonneg_right (hA hi) (sq_nonneg _)
      · rw [hW_zero i hi]; simp
    exact le_of_mul_le_mul_right (hlower.trans hupper) hnorm_pos
  -- Part 3: Strict interlacing when `StrictMono A` and `0 < C`: no `A m` can be an eigenvalue!
  refine ⟨hlo, hhi, fun hA_strict hc_pos => ?_⟩
  have hne_eig : ∀ (k m : Fin n), hessianEigAsc A C k ≠ A m := by
    intro k m heq
    let v : Fin n → ℝ := ⇑(b k.rev)
    have hv_eig : hessian A C *ᵥ v = A m • v := by
      have h := hessian_mulVec_basis A C k.rev
      exact heq ▸ h
    have hv_coord (i : Fin n) : A i * v i + C * ∑ j, v j = A m * v i := by
      have hi := congrFun hv_eig i
      simp only [mulVec, dotProduct, hessian, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, Pi.smul_apply,
        smul_eq_mul] at hi
      exact hi
    have hsum0 : ∑ j, v j = 0 := by
      have hm := hv_coord m
      have : C * ∑ j, v j = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hc_pos.ne'
    have hvi0 : ∀ i, i ≠ m → v i = 0 := by
      intro i him
      have hi := hv_coord i
      rw [hsum0, mul_zero, add_zero] at hi
      have hA_ne : A i - A m ≠ 0 := sub_ne_zero.mpr (hA_strict.injective.ne him)
      exact (mul_eq_zero.mp (show (A i - A m) * v i = 0 by linarith)).resolve_left hA_ne
    have hvm0 : v m = 0 := by
      rw [← Finset.add_sum_erase _ v (Finset.mem_univ m)] at hsum0
      have her0 : ∑ j ∈ Finset.univ.erase m, v j = 0 :=
        Finset.sum_eq_zero fun j hj => hvi0 j (Finset.mem_erase.mp hj).1
      linarith
    have hv0 : b k.rev = 0 := by
      ext i; by_cases him : i = m
      · subst him; exact hvm0
      · exact hvi0 i him
    have hnorm1 : ‖b k.rev‖ = 1 := b.orthonormal.1 k.rev
    rw [hv0, norm_zero] at hnorm1; norm_num at hnorm1
  exact ⟨fun k => lt_of_le_of_ne (hlo k) (hne_eig k k).symm,
    fun k hk => lt_of_le_of_ne (hhi k hk) (hne_eig k ⟨k.1 + 1, hk⟩)⟩

/-- Sharp bounds on the largest eigenvalue `λ_max = hessianEigDesc A C 0` (all `n ≥ 1`, `C ≥ 0`):
`max (A_max + C) ((∑ A_i) / n + n * C) ≤ λ_max ≤ A_max + n * C`. -/
theorem hessian_max_eigenvalue_bounds (hn : 0 < n) (A : Fin n → ℝ) {C : ℝ} (hc : 0 ≤ C) :
    let Amax := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) A
    max (Amax + C) ((∑ i, A i) / (n : ℝ) + (n : ℝ) * C) ≤ hessianEigDesc A C ⟨0, hn⟩ ∧
    hessianEigDesc A C ⟨0, hn⟩ ≤ Amax + (n : ℝ) * C := by
  dsimp only
  let i0 : Fin n := ⟨0, hn⟩
  let Amax := Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ A
  have hle_max (i : Fin n) : A i ≤ Amax := Finset.le_sup' A (Finset.mem_univ i)
  obtain ⟨imax, -, himax⟩ := Finset.exists_mem_eq_sup' ⟨i0, Finset.mem_univ i0⟩ A
  -- Upper bound from evaluating `v^T H v` at the top unit eigenvector `v = b 0`.
  have hupper : hessianEigDesc A C i0 ≤ Amax + (n : ℝ) * C := by
    let v := hessianBasisDesc A C i0
    obtain ⟨hnorm, hquad, -⟩ := hessian_spectral_expansions A C v
    have hv_norm : ∑ i, (v i) ^ 2 = 1 := by
      have : ‖v‖ ^ 2 = 1 := by rw [(hessianBasisDesc A C).orthonormal.1 i0, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa only [Real.norm_eq_abs, sq_abs] using this
    have hv_quad : dotProduct (⇑v) (hessian A C *ᵥ ⇑v) = hessianEigDesc A C i0 := by
      rw [hessian_mulVec_basis A C i0, dotProduct_smul, smul_eq_mul]
      have hdd : dotProduct (⇑v) (⇑v) = ∑ i, (v i) ^ 2 := by
        simp [dotProduct, sq]
      rw [hdd, hv_norm, mul_one]
    rw [← hv_quad, hessian_quadForm]
    have h1 : ∑ i, A i * (v i) ^ 2 ≤ Amax * ∑ i, (v i) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle_max i) (sq_nonneg _)
    have hcs : (∑ i : Fin n, v i) ^ 2 ≤ (n : ℝ) * ∑ i, (v i) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => v i)
      simpa using this
    rw [hv_norm, mul_one] at h1 hcs
    nlinarith
  -- Lower bound from Rayleigh quotients at `e_{imax}` and `e = (1 / √n) • 1`.
  have hRayleigh : ∀ (v : EuclideanSpace ℝ (Fin n)),
      dotProduct (⇑v) (hessian A C *ᵥ ⇑v) ≤ hessianEigDesc A C i0 * ∑ i, (v i) ^ 2 := by
    intro v
    obtain ⟨hnorm, hquad, -⟩ := hessian_spectral_expansions A C v
    rw [hquad, ← hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (hessianEigDesc_antitone A C (Nat.zero_le k.1)) (sq_nonneg _)
  have hlo1 : Amax + C ≤ hessianEigDesc A C i0 := by
    let eM : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (axis imax)
    have h := hRayleigh eM
    rw [hessian_quadForm] at h
    have hsum1 : ∑ i, (axis imax i) ^ 2 = 1 := by simp [axis]
    have hsum2 : ∑ i, A i * (axis imax i) ^ 2 = A imax := by simp [axis]
    have hsum3 : ∑ i, axis imax i = 1 := axis_sum imax
    change (∑ i, A i * (axis imax i) ^ 2) + C * (∑ i, axis imax i) ^ 2 ≤
      hessianEigDesc A C i0 * ∑ i, (axis imax i) ^ 2 at h
    rw [hsum1, hsum2, hsum3, ← himax] at h; linarith
  have hlo2 : (∑ i, A i) / (n : ℝ) + (n : ℝ) * C ≤ hessianEigDesc A C i0 := by
    let eAll : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ => (1 : ℝ))
    have h := hRayleigh eAll
    rw [hessian_quadForm] at h
    change (∑ i, A i * (1 : ℝ) ^ 2) + C * (∑ _i : Fin n, (1 : ℝ)) ^ 2 ≤
      hessianEigDesc A C i0 * ∑ _i : Fin n, (1 : ℝ) ^ 2 at h
    simp only [one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [← mul_le_mul_iff_left₀ hn_pos]
    field_simp [hn_pos.ne']; linarith
  exact ⟨max_le hlo1 hlo2, hupper⟩

/-- Sharp bounds on the smallest eigenvalue `λ_min = hessianEigAsc A C 0` for `n ≥ 2`, `Monotone A`,
`C ≥ 0`: `A 0 ≤ λ_min ≤ min (A 1) (A 0 + C)`. -/
theorem hessian_min_eigenvalue_bounds (hn : 2 ≤ n) {A : Fin n → ℝ} {C : ℝ}
    (hA : Monotone A) (hc : 0 ≤ C) :
    A ⟨0, by omega⟩ ≤ hessianEigAsc A C ⟨0, by omega⟩ ∧
    hessianEigAsc A C ⟨0, by omega⟩ ≤ min (A ⟨1, by omega⟩) (A ⟨0, by omega⟩ + C) := by
  let i0 : Fin n := ⟨0, by omega⟩
  obtain ⟨hlo, hhi, -⟩ := hessian_eigenvalues_interlace hA hc
  refine ⟨hlo i0, le_min (hhi i0 (by dsimp only [i0]; omega)) ?_⟩
  -- Rayleigh quotient at `e_0`: `λ_min ≤ e_0^T H e_0 = A 0 + C`.
  let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (axis i0)
  obtain ⟨hnorm, hquad, -⟩ := hessian_spectral_expansions A C e0
  have h1 : hessianEigAsc A C i0 * ∑ i, (e0 i) ^ 2 ≤ dotProduct (⇑e0) (hessian A C *ᵥ ⇑e0) := by
    rw [hquad, ← hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hk_le : k ≤ i0.rev := by
      change k.1 ≤ i0.rev.1
      simp only [Fin.val_rev, i0]
      omega
    exact hessianEigDesc_antitone A C hk_le
  rw [hessian_quadForm] at h1
  change hessianEigAsc A C i0 * ∑ i, (axis i0 i) ^ 2 ≤
    (∑ i, A i * (axis i0 i) ^ 2) + C * (∑ i, axis i0 i) ^ 2 at h1
  simp only [axis, ite_pow, one_pow, zero_pow two_ne_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  exact h1

/-! ### Hessian singularity vs. positive definiteness at `t = π` axis vertices and origin -/

/-- At `t = π`, for `A_i > 0`, `C > 0`, and `j : Fin n`, at the vertex `x = π • axis j`:
1. If `A j = 2 * susceptibility A C`, then `hessianAt p A C π x` is singular (`det = 0`) with
   explicit nonzero nullvector `v i = if i = j then -(A j)⁻¹ else (A i)⁻¹`.
2. If `A j < 2 * susceptibility A C`, then `hessianAt p A C π x` is strictly positive definite
   (`PosDef`) for both `p = false` and `p = true` (all `n ≥ 1`). -/
theorem hessianAt_vertex_pi_classification {A : Fin n → ℝ} {C : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) (j : Fin n) (p : Bool) :
    let x := π • axis j
    (A j = 2 * susceptibility A C →
      let v : Fin n → ℝ := fun i => if i = j then -(A j)⁻¹ else (A i)⁻¹
      v ≠ 0 ∧ hessianAt p A C π x *ᵥ v = 0 ∧ (hessianAt p A C π x).det = 0) ∧
    (A j < 2 * susceptibility A C → (hessianAt p A C π x).PosDef) := by
  dsimp only
  let x := π • axis j
  have hsum_x : ∑ i, x i = π := by simp [x, ← Finset.mul_sum, axis_sum]
  have hstiff : stiffness p (π - ∑ i, x i) = 1 := by rw [hsum_x, sub_self]; cases p <;> simp [stiffness]
  have hcos_x (i : Fin n) : A i * cos (x i) = if i = j then -A j else A i := by
    by_cases h : i = j
    · subst h; simp [x, axis, cos_pi]
    · simp [x, axis, h]
  have hH_eq : hessianAt p A C π x = hessian (fun i => if i = j then -A j else A i) C := by
    simp only [hessianAt, hstiff, mul_one, hcos_x]
  have hdet_formula : (hessianAt p A C π x).det =
      (-(∏ i, A i)) * (1 + C * (∑ i ∈ Finset.univ.erase j, (A i)⁻¹ - (A j)⁻¹)) := by
    rw [hH_eq, det_hessian (fun i => by by_cases h : i = j <;> simp [h, (ha i).ne', (ha j).ne'])]
    have hprod : ∏ i, (if i = j then -A j else A i) = -(∏ i, A i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ A (Finset.mem_univ j)]
      simp only [ite_true]
      have her : ∏ i ∈ Finset.univ.erase j, (if i = j then -A j else A i) =
          ∏ i ∈ Finset.univ.erase j, A i :=
        Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
      rw [her]; ring
    have hsum : ∑ i, (if i = j then -A j else A i)⁻¹ =
        (∑ i ∈ Finset.univ.erase j, (A i)⁻¹) - (A j)⁻¹ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [ite_true, inv_neg]
      have her : ∑ i ∈ Finset.univ.erase j, (if i = j then -A j else A i)⁻¹ =
          ∑ i ∈ Finset.univ.erase j, (A i)⁻¹ :=
        Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1]
      rw [her]; ring
    rw [hprod, hsum]
  refine ⟨?_, ?_⟩
  · intro heq
    let v : Fin n → ℝ := fun i => if i = j then -(A j)⁻¹ else (A i)⁻¹
    have hthr : A j * (C⁻¹ + ∑ i ∈ Finset.univ.erase j, (A i)⁻¹) = 1 := by
      have h1 := (weight_A_le_two_chi_iff ha hc j).mp heq.le
      have hinv := susceptibility_inv ha hc
      have hχ := susceptibility_pos ha hc
      have hsum : C⁻¹ + ∑ i, (A i)⁻¹ = (A j)⁻¹ + (C⁻¹ + ∑ i ∈ Finset.univ.erase j, (A i)⁻¹) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
      have h2 : A j * (susceptibility A C)⁻¹ = 2 := by
        rw [heq, mul_assoc, mul_inv_cancel₀ hχ.ne', mul_one]
      rw [hinv, hsum, mul_add, mul_inv_cancel₀ (ha j).ne'] at h2
      linarith
    have hsum_v : ∑ i, v i = -C⁻¹ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [v, ite_true]
      have her : ∑ i ∈ Finset.univ.erase j, (if i = j then -(A j)⁻¹ else (A i)⁻¹) =
          ∑ i ∈ Finset.univ.erase j, (A i)⁻¹ :=
        Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
      rw [her]
      have : C⁻¹ + ∑ i ∈ Finset.univ.erase j, (A i)⁻¹ = (A j)⁻¹ := by
        field_simp [(ha j).ne'] at hthr ⊢; linarith
      linarith
    have hv_ne : v ≠ 0 := by
      intro h0; have := congrFun h0 j; simp [v, (ha j).ne'] at this
    have hHv : hessianAt p A C π x *ᵥ v = 0 := by
      ext i
      rw [hH_eq]
      simp only [mulVec, dotProduct, hessian, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, Pi.zero_apply]
      rw [hsum_v, mul_neg, mul_inv_cancel₀ hc.ne']
      by_cases hi : i = j
      · subst hi; simp [v, mul_inv_cancel₀ (ha i).ne']
      · simp [v, hi, mul_inv_cancel₀ (ha i).ne']
    have hdet0 : (hessianAt p A C π x).det = 0 := by
      rw [hdet_formula]
      have hfac : 1 + C * ((∑ i ∈ Finset.univ.erase j, (A i)⁻¹) - (A j)⁻¹) = 0 := by
        field_simp [(ha j).ne', hc.ne'] at hthr ⊢; linarith
      rw [hfac, mul_zero]
    exact ⟨hv_ne, hHv, hdet0⟩
  · intro hlt
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [hH_eq]; exact hessian_isHermitian _ _, fun v hv => ?_⟩
    simp only [star_trivial]
    rw [hH_eq, hessian_quadForm]
    let S := Finset.univ.erase j
    -- `A j * (C⁻¹ + ∑_{S} A_i⁻¹) < 1` strictly.
    have hthr : A j * (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) < 1 := by
      have hχ := susceptibility_pos ha hc
      have hinv := susceptibility_inv ha hc
      have hsum : C⁻¹ + ∑ i, (A i)⁻¹ = (A j)⁻¹ + (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
      have h2 : A j * (susceptibility A C)⁻¹ < 2 := by
        have := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hχ)
        rwa [mul_assoc, mul_inv_cancel₀ hχ.ne', mul_one] at this
      rw [hinv, hsum, mul_add, mul_inv_cancel₀ (ha j).ne'] at h2
      linarith
    have hsplit : (∑ i, (if i = j then -A j else A i) * v i ^ 2) + C * (∑ i, v i) ^ 2 =
        C * (∑ i, v i) ^ 2 + (∑ i ∈ S, A i * v i ^ 2) - A j * v j ^ 2 := by
      rw [← Finset.add_sum_erase _ (fun i => (if i = j then -A j else A i) * v i ^ 2) (Finset.mem_univ j)]
      simp only [ite_true]
      have her : ∑ i ∈ S, (if i = j then -A j else A i) * v i ^ 2 = ∑ i ∈ S, A i * v i ^ 2 :=
        Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1]
      rw [her]; ring
    rw [hsplit]
    -- Apply Cauchy-Schwarz to `v j = (∑ i, v i) - ∑_{i ∈ S} v i`!
    have hvj_eq : v j = (∑ i, v i) - ∑ i ∈ S, v i := by
      rw [← Finset.add_sum_erase _ v (Finset.mem_univ j)]; ring
    have hCS : v j ^ 2 ≤ (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) * (C * (∑ i, v i) ^ 2 + ∑ i ∈ S, A i * v i ^ 2) := by
      let w : Option (Fin n) → ℝ := fun o => o.elim C A
      let u : Option (Fin n) → ℝ := fun o => o.elim (∑ i, v i) (fun i => -v i)
      let T : Finset (Option (Fin n)) := insert none (S.image some)
      have hnone : none ∉ S.image some := by simp
      have hcs := weighted_sq_sum_le T w u fun k hk => by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hc
        · rcases Finset.mem_image.mp hk' with ⟨i, _, rfl⟩; exact ha i
      have hu_sum : ∑ k ∈ T, u k = v j := by
        rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
        simp only [u, Option.elim_none, Option.elim_some, Finset.sum_neg_distrib]
        linarith [hvj_eq]
      have hw_sum : ∑ k ∈ T, (w k)⁻¹ = C⁻¹ + ∑ i ∈ S, (A i)⁻¹ := by
        rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]; rfl
      have hwu_sum : ∑ k ∈ T, w k * u k ^ 2 = C * (∑ i, v i) ^ 2 + ∑ i ∈ S, A i * v i ^ 2 := by
        rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
        simp only [w, u, Option.elim_none, Option.elim_some, neg_sq]
      rwa [hu_sum, hw_sum, hwu_sum] at hcs
    have hQpos : 0 < C * (∑ i, v i) ^ 2 + ∑ i ∈ S, A i * v i ^ 2 := by
      have hnn : 0 ≤ C * (∑ i, v i) ^ 2 + ∑ i ∈ S, A i * v i ^ 2 :=
        add_nonneg (mul_nonneg hc.le (sq_nonneg _))
          (Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _))
      refine lt_of_le_of_ne hnn ?_
      intro h0
      have hC0 : C * (∑ i, v i) ^ 2 = 0 := by
        have := Finset.sum_nonneg fun i (_ : i ∈ S) => mul_nonneg (ha i).le (sq_nonneg (v i))
        have := mul_nonneg hc.le (sq_nonneg (∑ i, v i))
        linarith
      have hS0 : ∑ i ∈ S, A i * v i ^ 2 = 0 := by linarith
      have hvi0 : ∀ i ∈ S, v i = 0 := fun i hi => by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (ha k).le (sq_nonneg _)).mp hS0 i hi
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left (ha i).ne')
      have hsum0 : ∑ i, v i = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hC0).resolve_left hc.ne')
      have hvj0 : v j = 0 := by
        rw [hvj_eq, hsum0, Finset.sum_eq_zero hvi0, sub_self]
      apply hv; ext i; by_cases hi : i = j
      · subst hi; exact hvj0
      · exact hvi0 i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hmul : A j * v j ^ 2 < C * (∑ i, v i) ^ 2 + ∑ i ∈ S, A i * v i ^ 2 := by
      calc A j * v j ^ 2
          ≤ (A j * (C⁻¹ + ∑ i ∈ S, (A i)⁻¹)) * (C * (∑ i, v i) ^ 2 + ∑ i ∈ S, A i * v i ^ 2) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCS (ha j).le
        _ < 1 * (C * (∑ i, v i) ^ 2 + ∑ i ∈ S, A i * v i ^ 2) := mul_lt_mul_of_pos_right hthr hQpos
        _ = C * (∑ i, v i) ^ 2 + ∑ i ∈ S, A i * v i ^ 2 := one_mul _
    linarith

/-- At `t = π`, `x = 0`, for `V true` (`A_i > 0, C > 0`, `n ≥ 1`):
1. If `C = 2 * susceptibility A C`, then `hessianAt true A C π 0` is singular (`det = 0`) with
   explicit nonzero nullvector `v i = (A i)⁻¹`.
2. If `C < 2 * susceptibility A C`, then `hessianAt true A C π 0` is strictly positive definite (`PosDef`). -/
theorem hessianAt_origin_pi_cosine_classification (i0 : Fin n) {A : Fin n → ℝ} {C : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    (C = 2 * susceptibility A C →
      let v : Fin n → ℝ := fun i => (A i)⁻¹
      v ≠ 0 ∧ hessianAt true A C π 0 *ᵥ v = 0 ∧ (hessianAt true A C π 0).det = 0) ∧
    (C < 2 * susceptibility A C → (hessianAt true A C π 0).PosDef) := by
  have hH_eq : hessianAt true A C π 0 = hessian A (-C) := by
    simp [hessianAt, stiffness, cos_pi]
  refine ⟨?_, ?_⟩
  · intro heq
    have hCS1 : C * ∑ i, (A i)⁻¹ = 1 := by
      have hden : 0 < 1 + C * ∑ i, (A i)⁻¹ :=
        add_pos_of_pos_of_nonneg one_pos
          (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le))
      unfold susceptibility at heq
      rw [mul_div_assoc', eq_div_iff hden.ne'] at heq
      nlinarith
    let v : Fin n → ℝ := fun i => (A i)⁻¹
    have hv_ne : v ≠ 0 := by intro h0; exact (inv_pos.mpr (ha i0)).ne' (congrFun h0 i0)
    have hHv : hessianAt true A C π 0 *ᵥ v = 0 := by
      ext i; rw [hH_eq]
      simp only [mulVec, dotProduct, hessian, Matrix.add_apply, Matrix.diagonal_apply,
        Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum, Pi.zero_apply, v]
      rw [mul_inv_cancel₀ (ha i).ne', neg_mul, hCS1]; ring
    have hdet0 : (hessianAt true A C π 0).det = 0 := by
      rw [hH_eq, det_hessian (fun i => (ha i).ne') (-C), neg_mul, hCS1]; ring
    exact ⟨hv_ne, hHv, hdet0⟩
  · intro hlt
    have hCS1 : C * ∑ i, (A i)⁻¹ < 1 := by
      have hden : 0 < 1 + C * ∑ i, (A i)⁻¹ :=
        add_pos_of_pos_of_nonneg one_pos
          (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le))
      unfold susceptibility at hlt
      rw [mul_div_assoc', lt_div_iff₀ hden] at hlt
      nlinarith
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [hH_eq]; exact hessian_isHermitian _ _, fun v hv => ?_⟩
    simp only [star_trivial]
    rw [hH_eq, hessian_quadForm]
    have hCS := weighted_sq_sum_le Finset.univ A v fun i _ => ha i
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
    have hQpos : 0 < ∑ i, A i * v i ^ 2 :=
      Finset.sum_pos' (fun i _ => mul_nonneg (ha i).le (sq_nonneg _))
        ⟨k, Finset.mem_univ k, mul_pos (ha k) (sq_pos_of_ne_zero hk)⟩
    have h1 : C * (∑ i, v i) ^ 2 < ∑ i, A i * v i ^ 2 := by
      calc C * (∑ i, v i) ^ 2
          ≤ (C * ∑ i, (A i)⁻¹) * ∑ i, A i * v i ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hCS hc.le
        _ < 1 * ∑ i, A i * v i ^ 2 := mul_lt_mul_of_pos_right hCS1 hQpos
        _ = ∑ i, A i * v i ^ 2 := one_mul _
    linarith

/-! ### Exact `D > 0 / D < 0 / D = 0` criterion for `stationary_q` -/

/-- **Exact `D`-sign criterion for `T001_151.lag` as a function of the auxiliary field `q`:**
Let `qStar = (ξ - s * ∑ i, φ i) / (2 * D)`.
1. If `0 < D`: `qStar` is the unique strict global minimizer of `q ↦ lag f B D s ξ q m α φ v` on `ℝ`,
   and `lag` is unbounded above (`∀ M, ∃ q, M < lag ... q ...`).
2. If `D < 0`: `qStar` is the unique strict global maximizer of `q ↦ lag f B D s ξ q m α φ v` on `ℝ`,
   and `lag` is unbounded below (`∀ M, ∃ q, lag ... q ... < M`, so no global minimizer exists).
3. If `D = 0`: `lag` is affine in `q`: if `s * ∑ i, φ i ≠ ξ`, it is unbounded both above and below
   (neither global min nor max); if `s * ∑ i, φ i = ξ`, it is constant in `q`. -/
theorem stationary_q_sign_classification (f B D s ξ : ℝ) (m α φ v : Fin n → ℝ) :
    let L : ℝ → ℝ := fun q => lag f B D s ξ q m α φ v
    let P : ℝ := ∑ i, φ i
    let qStar : ℝ := (ξ - s * P) / (2 * D)
    (0 < D →
      (∀ q, q ≠ qStar → L qStar < L q) ∧
      (∀ M, ∃ q, M < L q)) ∧
    (D < 0 →
      (∀ q, q ≠ qStar → L q < L qStar) ∧
      (∀ M, ∃ q, L q < M)) ∧
    (D = 0 →
      (s * P ≠ ξ → (∀ M, ∃ q, M < L q) ∧ (∀ M, ∃ q, L q < M)) ∧
      (s * P = ξ → ∀ q, L q = L 0)) := by
  dsimp only
  let K0 : ℝ := kinetic f v + ∑ i, masses f B m i * cos (α i + φ i)
  let P : ℝ := ∑ i, φ i
  let L : ℝ → ℝ := fun q => lag f B D s ξ q m α φ v
  have hL_eq (q : ℝ) : L q = K0 + D * q ^ 2 + (s * P - ξ) * q := by
    simp only [L, lag, sector, K0, P]; ring
  have hsq_id (hD : D ≠ 0) (q : ℝ) :
      L q - L ((ξ - s * P) / (2 * D)) = D * (q - (ξ - s * P) / (2 * D)) ^ 2 := by
    rw [hL_eq, hL_eq]; field_simp [hD]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hD
    refine ⟨fun q hne => ?_, fun M => ?_⟩
    · have h := hsq_id hD.ne' q
      have hpos : 0 < D * (q - (ξ - s * P) / (2 * D)) ^ 2 :=
        mul_pos hD (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith
    · let q0 := (ξ - s * P) / (2 * D)
      let R := √(max 0 ((M - L q0) / D)) + 1
      refine ⟨q0 + R, ?_⟩
      have h := hsq_id hD.ne' (q0 + R)
      rw [add_sub_cancel_left] at h
      have hR_ge : (M - L q0) / D < R ^ 2 := by
        have h1 : max 0 ((M - L q0) / D) = (√(max 0 ((M - L q0) / D))) ^ 2 := (sq_sqrt (le_max_left _ _)).symm
        have h2 : √(max 0 ((M - L q0) / D)) ≥ 0 := sqrt_nonneg _
        have h3 : (M - L q0) / D ≤ max 0 ((M - L q0) / D) := le_max_right _ _
        dsimp [R]; nlinarith
      have hmul := mul_lt_mul_of_pos_left hR_ge hD
      rw [mul_div_cancel₀ _ hD.ne'] at hmul
      linarith
  · intro hD
    refine ⟨fun q hne => ?_, fun M => ?_⟩
    · have h := hsq_id hD.ne q
      have hneg : D * (q - (ξ - s * P) / (2 * D)) ^ 2 < 0 :=
        mul_neg_of_neg_of_pos hD (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith
    · let q0 := (ξ - s * P) / (2 * D)
      let R := √(max 0 ((L q0 - M) / (-D))) + 1
      refine ⟨q0 + R, ?_⟩
      have h := hsq_id hD.ne (q0 + R)
      rw [add_sub_cancel_left] at h
      have hnegD : 0 < -D := neg_pos.mpr hD
      have hR_ge : (L q0 - M) / (-D) < R ^ 2 := by
        have h1 : max 0 ((L q0 - M) / (-D)) = (√(max 0 ((L q0 - M) / (-D)))) ^ 2 :=
          (sq_sqrt (le_max_left _ _)).symm
        have h2 : √(max 0 ((L q0 - M) / (-D))) ≥ 0 := sqrt_nonneg _
        have h3 : (L q0 - M) / (-D) ≤ max 0 ((L q0 - M) / (-D)) := le_max_right _ _
        dsimp [R]; nlinarith
      have hmul := mul_lt_mul_of_pos_left hR_ge hnegD
      rw [mul_div_cancel₀ _ hnegD.ne'] at hmul
      linarith
  · intro hD
    have haff (q : ℝ) : lag f B D s ξ q m α φ v = K0 + (s * P - ξ) * q := by
      change L q = _; rw [hL_eq, hD]; ring
    refine ⟨fun hne => ?_, fun heq q => ?_⟩
    · have hslope : s * P - ξ ≠ 0 := sub_ne_zero.mpr hne
      refine ⟨fun M => ⟨(M + 1 - K0) / (s * P - ξ), ?_⟩, fun M => ⟨(M - 1 - K0) / (s * P - ξ), ?_⟩⟩
      · rw [haff, mul_div_cancel₀ _ hslope]; linarith
      · rw [haff, mul_div_cancel₀ _ hslope]; linarith
    · rw [haff, haff, sub_eq_zero.mpr heq]; ring

/-! ### Near-equal-weight eigenvector stability for the common phase mode `e = (1 / √n) • 1` -/

/-- Normalized common-phase unit vector `e = (1 / √n) • 1 ∈ EuclideanSpace ℝ (Fin n)`. -/
def commonUnitVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n => (√(n : ℝ))⁻¹)

/-- Mean and empirical variance of mass coefficients `A : Fin n → ℝ`. -/
def meanWeight (A : Fin n → ℝ) : ℝ := (∑ i, A i) / (n : ℝ)

def varWeight (A : Fin n → ℝ) : ℝ := (∑ i, (A i - meanWeight A) ^ 2) / (n : ℝ)

theorem varWeight_nonneg (A : Fin n → ℝ) : 0 ≤ varWeight A :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)

/-- Exact Rayleigh quotient and residual of `hessian A C` on the unit common-phase vector `e`
(`n ≥ 1`):
1. `‖e‖^2 = 1`;
2. `e^T H e = meanWeight A + n * C`;
3. `(H e - μ e) ⊥ e`;
4. `‖H e - μ e‖^2 = varWeight A` (independent of `C`). -/
theorem hessian_common_rayleigh_and_residual (hn : 0 < n) (A : Fin n → ℝ) (C : ℝ) :
    let e := commonUnitVec n
    let μ := meanWeight A + (n : ℝ) * C
    (∑ i, (e i) ^ 2 = 1) ∧
    (dotProduct (⇑e) (hessian A C *ᵥ ⇑e) = μ) ∧
    (dotProduct (⇑e) (hessian A C *ᵥ ⇑e - μ • ⇑e) = 0) ∧
    (∑ i, ((hessian A C *ᵥ ⇑e) i - μ * e i) ^ 2 = varWeight A) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_n : √(n : ℝ) ^ 2 = (n : ℝ) := sq_sqrt hn_pos.le
  let e := commonUnitVec n
  let μ := meanWeight A + (n : ℝ) * C
  have hnorm : ∑ i, (e i) ^ 2 = 1 := by
    simp only [e, commonUnitVec, WithLp.ofLp_toLp, inv_pow, hsq_n, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hHe (i : Fin n) : (hessian A C *ᵥ ⇑e) i = (A i + (n : ℝ) * C) * (√(n : ℝ))⁻¹ := by
    simp only [mulVec, dotProduct, hessian, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.of_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.mul_sum, e, commonUnitVec, WithLp.ofLp_toLp,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hray : dotProduct (⇑e) (hessian A C *ᵥ ⇑e) = μ := by
    simp only [dotProduct]
    simp_rw [hHe]
    simp only [e, commonUnitVec, WithLp.ofLp_toLp]
    have hterm (i : Fin n) : (√(n : ℝ))⁻¹ * ((A i + (n : ℝ) * C) * (√(n : ℝ))⁻¹) =
        (A i + (n : ℝ) * C) / (n : ℝ) := by
      have : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
        rw [← mul_inv, ← sq, hsq_n]
      rw [← mul_assoc, mul_comm (√(n : ℝ))⁻¹, mul_assoc, this, div_eq_mul_inv]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [μ, meanWeight]
    field_simp [hn_pos.ne']
  have horth : dotProduct (⇑e) (hessian A C *ᵥ ⇑e - μ • ⇑e) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hray]
    have hdd : dotProduct (⇑e) (⇑e) = 1 := by
      simpa only [dotProduct, sq] using hnorm
    rw [hdd, mul_one, sub_self]
  have hres : ∑ i, ((hessian A C *ᵥ ⇑e) i - μ * e i) ^ 2 = varWeight A := by
    have hterm (i : Fin n) : ((hessian A C *ᵥ ⇑e) i - μ * e i) ^ 2 =
        (A i - meanWeight A) ^ 2 / (n : ℝ) := by
      rw [hHe i]
      change ((A i + (n : ℝ) * C) * (√(n : ℝ))⁻¹ - (meanWeight A + (n : ℝ) * C) * (√(n : ℝ))⁻¹) ^ 2 = _
      rw [← sub_mul, show A i + (n : ℝ) * C - (meanWeight A + (n : ℝ) * C) = A i - meanWeight A by ring,
        mul_pow, inv_pow, hsq_n, div_eq_mul_inv]
    simp_rw [hterm, ← Finset.sum_div]
    rfl
  exact ⟨hnorm, hray, horth, hres⟩

/-- **Temple quadratic eigenvalue bounds and Davis-Kahan eigenvector stability for `e = commonUnitVec n`:**
For `n ≥ 2`, `Monotone A` (`A 0 ≤ ... ≤ A (n-1)`), and `C ≥ 0`, let `μ = meanWeight A + n * C`,
`λ_max = hessianEigDesc A C 0`, `λ_2 = hessianEigDesc A C 1`,
and `v_max = hessianBasisDesc A C 0` (top unit eigenvector).
1. Always (no gap condition): `0 ≤ λ_max - μ ≤ A (n-1) - meanWeight A`.
2. Whenever the spectral-gap lower bound `g := n * C - (A (n-1) - meanWeight A) > 0`:
   - `λ_2 ≤ A (n-1)` and `g ≤ μ - λ_2` (hence `g ≤ λ_max - λ_2`);
   - Temple bounds: `varWeight A / (n * C + (meanWeight A - A 0)) ≤ λ_max - μ ≤ varWeight A / g`;
   - Sine-angle bound: `‖e - ⟨v_max, e⟩ • v_max‖ ≤ √(varWeight A) / g`;
   - Oriented eigenvector distance: there exists `s ∈ {1, -1}` with `0 ≤ ⟨s • v_max, e⟩` and
     `‖e - s • v_max‖ ≤ √2 * √(varWeight A) / g`. -/
theorem hessian_common_eigenvector_stability (hn : 2 ≤ n) {A : Fin n → ℝ} {C : ℝ}
    (hA : Monotone A) (hc : 0 ≤ C) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let ilast : Fin n := ⟨n - 1, by omega⟩
    let e := commonUnitVec n
    let μ := meanWeight A + (n : ℝ) * C
    let lmax := hessianEigDesc A C i0
    let l2 := hessianEigDesc A C i1
    let vmax := hessianBasisDesc A C i0
    let g := (n : ℝ) * C - (A ilast - meanWeight A)
    (0 ≤ lmax - μ ∧ lmax - μ ≤ A ilast - meanWeight A) ∧
    (0 < g →
      l2 ≤ A ilast ∧ g ≤ μ - l2 ∧
      varWeight A / ((n : ℝ) * C + (meanWeight A - A i0)) ≤ lmax - μ ∧
      lmax - μ ≤ varWeight A / g ∧
      ‖e - (inner ℝ vmax e) • vmax‖ ≤ √(varWeight A) / g ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ inner ℝ (s • vmax) e ∧
        ‖e - s • vmax‖ ≤ √2 * √(varWeight A) / g) := by
  dsimp only
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  let e := commonUnitVec n
  let μ := meanWeight A + (n : ℝ) * C
  let lmax := hessianEigDesc A C i0
  let l2 := hessianEigDesc A C i1
  let lmin := hessianEigAsc A C i0
  let vmax := hessianBasisDesc A C i0
  let b := hessianBasisDesc A C
  let g := (n : ℝ) * C - (A ilast - meanWeight A)
  have hAmax_eq : Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ A = A ilast := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ => hA (by change j.1 ≤ n - 1; omega)
    · exact Finset.le_sup' A (Finset.mem_univ ilast)
  have hmax_bd := hessian_max_eigenvalue_bounds (by omega : 0 < n) A hc
  dsimp only at hmax_bd
  rw [hAmax_eq] at hmax_bd
  have hpart1 : 0 ≤ lmax - μ ∧ lmax - μ ≤ A ilast - meanWeight A := by
    have hlo : μ ≤ lmax := (le_max_right _ _).trans hmax_bd.1
    have hhi : lmax ≤ A ilast + (n : ℝ) * C := hmax_bd.2
    exact ⟨by linarith, by dsimp [μ]; linarith⟩
  refine ⟨hpart1, fun hg => ?_⟩
  -- Interlacing gives `l2 ≤ A ilast` (since `l2 = eigAsc ⟨n - 2, _⟩ ≤ A ⟨n - 1, _⟩`) and `A i0 ≤ lmin`.
  obtain ⟨hlo_int, hhi_int, -⟩ := hessian_eigenvalues_interlace hA hc
  have hl2_le : l2 ≤ A ilast := by
    let k2 : Fin n := ⟨n - 2, by omega⟩
    have hk2_rev : k2.rev = i1 := by ext; simp [k2, i1, Fin.val_rev]; omega
    have h := hhi_int k2 (by dsimp [k2]; omega)
    have h1 : hessianEigAsc A C k2 = l2 := by simp [hessianEigAsc, hk2_rev, l2]
    have h2 : (⟨k2.1 + 1, by dsimp [k2]; omega⟩ : Fin n) = ilast := by ext; simp [k2, ilast]; omega
    rw [h1, h2] at h
    exact h
  have hg_le : g ≤ μ - l2 := by dsimp [g, μ]; linarith
  have hml2_pos : 0 < μ - l2 := lt_of_lt_of_le hg hg_le
  -- Spectral coefficients `c k = ⟪b k, e⟫`.
  obtain ⟨hnorm_s, hquad_s, hres_s⟩ := hessian_spectral_expansions A C e
  obtain ⟨he_norm, he_ray, -, he_res⟩ := hessian_common_rayleigh_and_residual (by omega : 0 < n) A C
  have hsum_c2 : ∑ k, (inner ℝ (b k) e) ^ 2 = 1 := hnorm_s.trans he_norm
  have hsum_lc2 : ∑ k, hessianEigDesc A C k * (inner ℝ (b k) e) ^ 2 = μ := hquad_s.symm.trans he_ray
  have hsum_rc2 : ∑ k, (hessianEigDesc A C k - μ) ^ 2 * (inner ℝ (b k) e) ^ 2 = varWeight A :=
    (hres_s μ).symm.trans he_res
  have hsum_diff0 : ∑ k, (hessianEigDesc A C k - μ) * (inner ℝ (b k) e) ^ 2 = 0 := by
    have : ∑ k, (hessianEigDesc A C k - μ) * (inner ℝ (b k) e) ^ 2 =
        (∑ k, hessianEigDesc A C k * (inner ℝ (b k) e) ^ 2) - μ * ∑ k, (inner ℝ (b k) e) ^ 2 := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [this, hsum_lc2, hsum_c2, mul_one, sub_self]
  -- Temple upper bound: for every `k`, `(λ_k - lmax) * (λ_k - l2) ≥ 0`!
  have hTemple_hi : lmax - μ ≤ varWeight A / g := by
    have hterm_nn : ∀ k : Fin n, 0 ≤ (hessianEigDesc A C k - lmax) * (hessianEigDesc A C k - l2) *
        (inner ℝ (b k) e) ^ 2 := by
      intro k
      by_cases hk0 : k = i0
      · subst hk0; simp [lmax]
      · have hk1 : i1 ≤ k := by
          have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
          change 1 ≤ k.1; omega
        have hle0 : hessianEigDesc A C k ≤ lmax := hessianEigDesc_antitone A C (Nat.zero_le k.1)
        have hle1 : hessianEigDesc A C k ≤ l2 := hessianEigDesc_antitone A C hk1
        exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle0) (sub_nonpos.mpr hle1)) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ k, (hessianEigDesc A C k - lmax) * (hessianEigDesc A C k - l2) *
        (inner ℝ (b k) e) ^ 2 := Finset.sum_nonneg fun k _ => hterm_nn k
    have hexpand : ∑ k, (hessianEigDesc A C k - lmax) * (hessianEigDesc A C k - l2) *
        (inner ℝ (b k) e) ^ 2 =
        varWeight A - (lmax - μ) * (μ - l2) := by
      have hid (k : Fin n) : (hessianEigDesc A C k - lmax) * (hessianEigDesc A C k - l2) *
          (inner ℝ (b k) e) ^ 2 =
          (hessianEigDesc A C k - μ) ^ 2 * (inner ℝ (b k) e) ^ 2 +
          ((μ - l2) - (lmax - μ)) * ((hessianEigDesc A C k - μ) * (inner ℝ (b k) e) ^ 2) -
          ((lmax - μ) * (μ - l2)) * (inner ℝ (b k) e) ^ 2 := by ring
      simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_rc2, hsum_diff0, hsum_c2]; ring
    rw [hexpand] at hsum_nn
    have h1 : lmax - μ ≤ varWeight A / (μ - l2) := (le_div_iff₀ hml2_pos).mpr (by linarith)
    exact h1.trans (div_le_div_of_nonneg_left (varWeight_nonneg A) hg hg_le)
  -- Temple lower bound: for every `k`, `(λ_k - lmax) * (λ_k - lmin) ≤ 0`!
  have hTemple_lo : varWeight A / ((n : ℝ) * C + (meanWeight A - A i0)) ≤ lmax - μ := by
    have hlmin_ge : A i0 ≤ lmin := hlo_int i0
    have hA0_le_mean : A i0 ≤ meanWeight A := by
      dsimp [meanWeight]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
      calc A i0 * (n : ℝ) = ∑ _j : Fin n, A i0 := by simp [mul_comm]
        _ ≤ ∑ j, A j := Finset.sum_le_sum fun j _ => hA (Nat.zero_le j.1)
    have hden_pos : 0 < (n : ℝ) * C + (meanWeight A - A i0) := by
      have hA_le : A i0 ≤ A ilast := hA (Nat.zero_le ilast.1)
      linarith
    have hmlmin_le : μ - lmin ≤ (n : ℝ) * C + (meanWeight A - A i0) := by dsimp [μ]; linarith
    have hterm_np : ∀ k : Fin n, (hessianEigDesc A C k - lmax) * (hessianEigDesc A C k - lmin) *
        (inner ℝ (b k) e) ^ 2 ≤ 0 := by
      intro k
      have hle0 : hessianEigDesc A C k ≤ lmax := hessianEigDesc_antitone A C (Nat.zero_le k.1)
      have hge1 : lmin ≤ hessianEigDesc A C k :=
        hessianEigDesc_antitone A C (by change k.1 ≤ n - 1; omega)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle0) (sub_nonneg.mpr hge1)) (sq_nonneg _)
    have hsum_np : ∑ k, (hessianEigDesc A C k - lmax) * (hessianEigDesc A C k - lmin) *
        (inner ℝ (b k) e) ^ 2 ≤ 0 := Finset.sum_nonpos fun k _ => hterm_np k
    have hexpand : ∑ k, (hessianEigDesc A C k - lmax) * (hessianEigDesc A C k - lmin) *
        (inner ℝ (b k) e) ^ 2 =
        varWeight A - (lmax - μ) * (μ - lmin) := by
      have hid (k : Fin n) : (hessianEigDesc A C k - lmax) * (hessianEigDesc A C k - lmin) *
          (inner ℝ (b k) e) ^ 2 =
          (hessianEigDesc A C k - μ) ^ 2 * (inner ℝ (b k) e) ^ 2 +
          ((μ - lmin) - (lmax - μ)) * ((hessianEigDesc A C k - μ) * (inner ℝ (b k) e) ^ 2) -
          ((lmax - μ) * (μ - lmin)) * (inner ℝ (b k) e) ^ 2 := by ring
      simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_rc2, hsum_diff0, hsum_c2]; ring
    rw [hexpand] at hsum_np
    have h2 : varWeight A ≤ (lmax - μ) * ((n : ℝ) * C + (meanWeight A - A i0)) := by
      calc varWeight A ≤ (lmax - μ) * (μ - lmin) := by linarith
        _ ≤ (lmax - μ) * ((n : ℝ) * C + (meanWeight A - A i0)) :=
            mul_le_mul_of_nonneg_left hmlmin_le hpart1.1
    exact (div_le_iff₀ hden_pos).mpr h2
  -- Sine-angle bound: `‖e - ⟨vmax, e⟩ • vmax‖^2 = ∑_{k ≠ i0} c_k^2 ≤ varWeight A / g^2`.
  have hsin_sq : ‖e - (inner ℝ vmax e) • vmax‖ ^ 2 = ∑ k ∈ Finset.univ.erase i0, (inner ℝ (b k) e) ^ 2 := by
    have hv_norm1 : ‖vmax‖ = 1 := b.orthonormal.1 i0
    have h1 : ‖e - (inner ℝ vmax e) • vmax‖ ^ 2 = ‖e‖ ^ 2 - (inner ℝ vmax e) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hv_norm1, Real.norm_eq_abs, mul_one, sq_abs,
        real_inner_smul_right, real_inner_comm e vmax]; ring
    have he_n2 : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using he_norm
    rw [h1, he_n2, ← hsum_c2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    change (inner ℝ vmax e) ^ 2 + ∑ k ∈ Finset.univ.erase i0, (inner ℝ (b k) e) ^ 2 -
      (inner ℝ vmax e) ^ 2 = _
    ring
  have hsin_sq_le : ‖e - (inner ℝ vmax e) • vmax‖ ^ 2 ≤ varWeight A / g ^ 2 := by
    rw [hsin_sq, le_div_iff₀ (sq_pos_of_pos hg), mul_comm, Finset.mul_sum]
    rw [← hsum_rc2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have h0_nn : 0 ≤ (hessianEigDesc A C i0 - μ) ^ 2 * (inner ℝ (b i0) e) ^ 2 := by positivity
    have hsum_le : ∑ k ∈ Finset.univ.erase i0, g ^ 2 * (inner ℝ (b k) e) ^ 2 ≤
        ∑ k ∈ Finset.univ.erase i0, (hessianEigDesc A C k - μ) ^ 2 * (inner ℝ (b k) e) ^ 2 := by
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hk0 : k ≠ i0 := (Finset.mem_erase.mp hk).1
      have hk1 : i1 ≤ k := by
        have : k.1 ≠ 0 := fun h => hk0 (Fin.ext h)
        change 1 ≤ k.1; omega
      have hlk : hessianEigDesc A C k ≤ l2 := hessianEigDesc_antitone A C hk1
      have hgap : g ≤ μ - hessianEigDesc A C k := by linarith
      nlinarith
    linarith
  have hsin_bd : ‖e - (inner ℝ vmax e) • vmax‖ ≤ √(varWeight A) / g := by
    have h1 := sqrt_le_sqrt hsin_sq_le
    rw [sqrt_sq (norm_nonneg _), sqrt_div (varWeight_nonneg A), sqrt_sq hg.le] at h1
    exact h1
  -- Oriented distance bound: pick `s = 1` if `0 ≤ ⟨vmax, e⟩` else `-1`.
  let s : ℝ := if 0 ≤ inner ℝ vmax e then 1 else -1
  have hs_pm : s = 1 ∨ s = -1 := by dsimp [s]; split_ifs <;> simp
  have hs_sq : s ^ 2 = 1 := by rcases hs_pm with h | h <;> rw [h] <;> norm_num
  have hs_inner : 0 ≤ inner ℝ (s • vmax) e := by
    rw [real_inner_smul_left]; dsimp [s]; split_ifs with h
    · linarith
    · push Not at h; linarith
  have hdist_sq : ‖e - s • vmax‖ ^ 2 ≤ 2 * ‖e - (inner ℝ vmax e) • vmax‖ ^ 2 := by
    have hv_norm1 : ‖vmax‖ = 1 := b.orthonormal.1 i0
    have he_n2 : ‖e‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [Real.norm_eq_abs, sq_abs] using he_norm
    have hL : ‖e - s • vmax‖ ^ 2 = 2 * (1 - inner ℝ (s • vmax) e) := by
      rw [norm_sub_sq_real, norm_smul, hv_norm1, Real.norm_eq_abs, mul_one, sq_abs, hs_sq, he_n2,
        real_inner_comm e (s • vmax)]; ring
    have hR : ‖e - (inner ℝ vmax e) • vmax‖ ^ 2 = 1 - (inner ℝ (s • vmax) e) ^ 2 := by
      have hsq_eq : (inner ℝ (s • vmax) e) ^ 2 = (inner ℝ vmax e) ^ 2 := by
        rw [real_inner_smul_left, mul_pow, hs_sq, one_mul]
      rw [hsq_eq, norm_sub_sq_real, norm_smul, hv_norm1, Real.norm_eq_abs, mul_one, sq_abs, he_n2,
        real_inner_smul_right, real_inner_comm e vmax]; ring
    rw [hL, hR]
    have hle1 : inner ℝ (s • vmax) e ≤ 1 := by
      have hsq : (inner ℝ (s • vmax) e) ^ 2 ≤ 1 := by linarith [sq_nonneg ‖e - (inner ℝ vmax e) • vmax‖]
      nlinarith
    nlinarith [hs_inner, hle1]
  have hdist_bd : ‖e - s • vmax‖ ≤ √2 * √(varWeight A) / g := by
    have h1 := sqrt_le_sqrt hdist_sq
    rw [sqrt_sq (norm_nonneg _), sqrt_mul (by norm_num), sqrt_sq (norm_nonneg _)] at h1
    calc ‖e - s • vmax‖ ≤ √2 * ‖e - (inner ℝ vmax e) • vmax‖ := h1
      _ ≤ √2 * (√(varWeight A) / g) := mul_le_mul_of_nonneg_left hsin_bd (sqrt_nonneg 2)
      _ = √2 * √(varWeight A) / g := by ring
  exact ⟨hl2_le, hg_le, hTemple_lo, hTemple_hi, hsin_bd, ⟨s, hs_pm, hs_inner, hdist_bd⟩⟩

/-- **Failure of common-mode eigenvector stability at `C = 0` (`n ≥ 2`):**
For any `a : ℝ` and ANY arbitrarily small perturbation `δ > 0`, let
`A i = if i = ⟨n - 1, _⟩ then a + δ else a` and `C = 0`. Then `e_last = axis ⟨n - 1, _⟩` spans
the 1-dimensional `(a + δ)`-eigenspace of `hessian A 0 = diag(A)`, and its projection error from
`commonUnitVec n` is `‖e - ⟨e_last, e⟩ • e_last‖ = √(1 - 1 / n)` (bounded strictly away from `0`,
independent of `δ`). -/
theorem hessian_common_stability_fails_at_C_zero (hn : 2 ≤ n) {a δ : ℝ} (hδ : 0 < δ) :
    let ilast : Fin n := ⟨n - 1, by omega⟩
    let A : Fin n → ℝ := fun i => if i = ilast then a + δ else a
    let e := commonUnitVec n
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (axis ilast)
    (hessian A 0 *ᵥ ⇑v = (a + δ) • ⇑v) ∧
    (∀ w : EuclideanSpace ℝ (Fin n), hessian A 0 *ᵥ ⇑w = (a + δ) • ⇑w →
      w = (w ilast) • v) ∧
    ‖e - (inner ℝ v e) • v‖ = √(1 - 1 / (n : ℝ)) := by
  dsimp only
  let ilast : Fin n := ⟨n - 1, by omega⟩
  let A : Fin n → ℝ := fun i => if i = ilast then a + δ else a
  let e := commonUnitVec n
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (axis ilast)
  have hH_diag : hessian A 0 = Matrix.diagonal A := by ext i j; simp [hessian]
  have hmul : hessian A 0 *ᵥ ⇑v = (a + δ) • ⇑v := by
    rw [hH_diag]; ext i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, v, axis, A]
    by_cases h : i = ilast <;> simp [h]
  have huniq : ∀ w : EuclideanSpace ℝ (Fin n), hessian A 0 *ᵥ ⇑w = (a + δ) • ⇑w →
      w = (w ilast) • v := by
    intro w hw
    rw [hH_diag] at hw
    ext i
    have hi := congrFun hw i
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, A] at hi
    by_cases h : i = ilast
    · subst h; simp [v, axis]
    · simp only [h, ite_false] at hi
      have hwi0 : w i = 0 := by nlinarith
      simp [v, axis, h, hwi0]
  have hv_norm : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [v, axis]
  have he_norm : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    simp only [e, commonUnitVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, inv_pow,
      sq_sqrt hn_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hinner : inner ℝ v e = (√(n : ℝ))⁻¹ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, v, e, commonUnitVec, axis]
  have hsq : ‖e - (inner ℝ v e) • v‖ ^ 2 = 1 - 1 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [norm_sub_sq_real, norm_smul, mul_pow, hv_norm, mul_one, Real.norm_eq_abs, sq_abs,
      he_norm, real_inner_smul_right, show inner ℝ e v = inner ℝ v e from real_inner_comm v e,
      hinner, one_div]
    rw [show (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = ((√(n : ℝ))⁻¹) ^ 2 by ring, inv_pow, sq_sqrt hn_pos.le]
    ring
  refine ⟨hmul, huniq, ?_⟩
  rw [← sqrt_sq (norm_nonneg _), hsq]

end HessianSpectrum

/-! ## Section 4: Sharp `1 / 24` pointwise bound, minimized-energy & minimizer bounds, and `E''(t)` -/

section EnergyAndMinimizerBounds

variable {n : ℕ}

/-- Helper: `f(0) = 0` and `f'(u) ≥ 0` on `[0, ∞)` implies `0 ≤ f(z)` for `z ≥ 0`. -/
lemma nonneg_of_deriv_nonneg_Ici {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ u, HasDerivAt f (f' u) u) (hnn : ∀ u, 0 ≤ u → 0 ≤ f' u) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ f z := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt).continuousOn
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd u).deriv]; exact hnn u (interior_subset hu))
  simpa [h0] using hm (Set.mem_Ici.mpr le_rfl) hz hz

/-- **Global sharp quartic cosine bounds (for ALL `z ∈ ℝ`):**
`0 ≤ z^2 / 2 - 1 + cos z ≤ z^4 / 24` and `z^4 / 24 - z^6 / 720 ≤ z^2 / 2 - 1 + cos z`. -/
theorem cos_quartic_bounds (z : ℝ) :
    0 ≤ z ^ 2 / 2 - 1 + cos z ∧
    z ^ 4 / 24 - z ^ 6 / 720 ≤ z ^ 2 / 2 - 1 + cos z ∧
    z ^ 2 / 2 - 1 + cos z ≤ z ^ 4 / 24 := by
  -- Reduce to `z ≥ 0` by evenness.
  suffices h : ∀ u : ℝ, 0 ≤ u →
      0 ≤ u ^ 2 / 2 - 1 + cos u ∧
      u ^ 4 / 24 - u ^ 6 / 720 ≤ u ^ 2 / 2 - 1 + cos u ∧
      u ^ 2 / 2 - 1 + cos u ≤ u ^ 4 / 24 by
    rcases le_or_gt 0 z with hz | hz
    · exact h z hz
    · have := h (-z) (neg_nonneg.mpr hz.le)
      simpa [neg_sq, cos_neg, show (-z) ^ 4 = z ^ 4 by ring, show (-z) ^ 6 = z ^ 6 by ring] using this
  intro u hu
  have h1 : ∀ t, 0 ≤ t → 0 ≤ t - sin t := fun t ht =>
    nonneg_of_deriv_nonneg_Ici (by simp)
      (fun s => (hasDerivAt_id' s).sub (hasDerivAt_sin s))
      (fun s _ => sub_nonneg.mpr (cos_le_one s)) ht
  have h2 : ∀ t, 0 ≤ t → 0 ≤ t ^ 2 / 2 - 1 + cos t := fun t ht =>
    nonneg_of_deriv_nonneg_Ici (f' := fun s => s - sin s) (by simp)
      (fun s => ((((hasDerivAt_id' s).pow 2).div_const 2).sub_const 1).add (hasDerivAt_cos s)
        |>.congr_deriv (by norm_num; ring))
      (fun s hs => by linarith [h1 s hs]) ht
  have h3 : ∀ t, 0 ≤ t → 0 ≤ t ^ 3 / 6 - t + sin t := fun t ht =>
    nonneg_of_deriv_nonneg_Ici (f' := fun s => s ^ 2 / 2 - 1 + cos s) (by simp)
      (fun s => ((((hasDerivAt_id' s).pow 3).div_const 6).sub (hasDerivAt_id' s)).add (hasDerivAt_sin s)
        |>.congr_deriv (by norm_num; ring))
      (fun s hs => by linarith [h2 s hs]) ht
  have h4 : ∀ t, 0 ≤ t → 0 ≤ t ^ 4 / 24 - (t ^ 2 / 2 - 1 + cos t) := fun t ht =>
    nonneg_of_deriv_nonneg_Ici (f' := fun s => s ^ 3 / 6 - s + sin s) (by simp)
      (fun s => ((((hasDerivAt_id' s).pow 4).div_const 24).sub
        (((((hasDerivAt_id' s).pow 2).div_const 2).sub_const 1).add (hasDerivAt_cos s)))
        |>.congr_deriv (by norm_num; ring))
      (fun s hs => by linarith [h3 s hs]) ht
  have h5 : ∀ t, 0 ≤ t → 0 ≤ t ^ 5 / 120 - (t ^ 3 / 6 - t + sin t) := fun t ht =>
    nonneg_of_deriv_nonneg_Ici (f' := fun s => s ^ 4 / 24 - (s ^ 2 / 2 - 1 + cos s)) (by simp)
      (fun s => ((((hasDerivAt_id' s).pow 5).div_const 120).sub
        (((((hasDerivAt_id' s).pow 3).div_const 6).sub (hasDerivAt_id' s)).add (hasDerivAt_sin s)))
        |>.congr_deriv (by norm_num; ring))
      (fun s hs => by linarith [h4 s hs]) ht
  have h6 : ∀ t, 0 ≤ t → 0 ≤ t ^ 6 / 720 - (t ^ 4 / 24 - (t ^ 2 / 2 - 1 + cos t)) := fun t ht =>
    nonneg_of_deriv_nonneg_Ici (f' := fun s => s ^ 5 / 120 - (s ^ 3 / 6 - s + sin s)) (by simp)
      (fun s => ((((hasDerivAt_id' s).pow 6).div_const 720).sub
        ((((hasDerivAt_id' s).pow 4).div_const 24).sub
          (((((hasDerivAt_id' s).pow 2).div_const 2).sub_const 1).add (hasDerivAt_cos s))))
        |>.congr_deriv (by norm_num; ring))
      (fun s hs => by linarith [h5 s hs]) ht
  exact ⟨h2 u hu, by linarith [h6 u hu], by linarith [h4 u hu]⟩

/-- Sharpness of the `1 / 24` constant: `(z^2 / 2 - 1 + cos z) / z^4 → 1 / 24` as `z → 0, z ≠ 0`. -/
theorem cos_quartic_sharp_limit :
    Tendsto (fun z : ℝ => (z ^ 2 / 2 - 1 + cos z) / z ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) := by
  have hlo : Tendsto (fun z : ℝ => 1 / 24 - z ^ 2 / 720) (𝓝[≠] 0) (𝓝 (1 / 24)) := by
    have hcont : Continuous (fun z : ℝ => 1 / 24 - z ^ 2 / 720) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ)) (hcont.tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    have hz4 : 0 < z ^ 4 := by positivity
    rw [le_div_iff₀ hz4]
    have := (cos_quartic_bounds z).2.1
    linarith [show (1 / 24 - z ^ 2 / 720) * z ^ 4 = z ^ 4 / 24 - z ^ 6 / 720 by ring]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    have hz4 : 0 < z ^ 4 := by positivity
    rw [div_le_iff₀ hz4]
    have := (cos_quartic_bounds z).2.2
    linarith [show (1 / 24 : ℝ) * z ^ 4 = z ^ 4 / 24 by ring]

/-- **Sharp global pointwise potential difference (sharpening `T001_151.error_bound` from `5 / 96`
on `|z| ≤ 1` to the optimal `1 / 24` on ALL `z ∈ ℝ`):**
1. For any `C ∈ ℝ`, `|V true A C t x + C - V false A C t x| ≤ |C| * (t - ∑ i, x i)^4 / 24`.
2. For `0 ≤ C`, `0 ≤ V false A C t x - (V true A C t x + C) ≤ C * (t - ∑ i, x i)^4 / 24`. -/
theorem error_bound_sharp (A x : Fin n → ℝ) (C t : ℝ) :
    |V true A C t x + C - V false A C t x| ≤ |C| * (t - ∑ i, x i) ^ 4 / 24 ∧
    (0 ≤ C →
      0 ≤ V false A C t x - (V true A C t x + C) ∧
      V false A C t x - (V true A C t x + C) ≤ C * (t - ∑ i, x i) ^ 4 / 24) := by
  let z := t - ∑ i, x i
  have hid : V false A C t x - (V true A C t x + C) = C * (z ^ 2 / 2 - 1 + cos z) := by
    simp only [V, term, ite_true, Bool.false_eq_true, ite_false, z]; ring
  obtain ⟨h0, -, h24⟩ := cos_quartic_bounds z
  refine ⟨?_, fun hc => ?_⟩
  · rw [show V true A C t x + C - V false A C t x = -(C * (z ^ 2 / 2 - 1 + cos z)) by linarith [hid],
      abs_neg, abs_mul, abs_of_nonneg h0, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h24 (abs_nonneg C)
  · rw [hid, mul_div_assoc]
    exact ⟨mul_nonneg hc h0, mul_le_mul_of_nonneg_left h24 hc⟩

/-- **Universal residual bound for `V false` on `|t| ≤ π` (`n ≥ 1`, `A_i > 0`, `C > 0`):**
At EVERY global minimizer `x` of `V false A C t` with `|t| ≤ π`,
`|t - ∑ i, x i| ≤ (susceptibility A C / C) * |t|` and `∀ i, |t - ∑ j, x j| ≤ A i / C`. -/
theorem quadratic_min_residual_bound (i0 : Fin n) {A : Fin n → ℝ} {C t : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) (ht : |t| ≤ π)
    (x : Fin n → ℝ) (hx : ∀ y, V false A C t x ≤ V false A C t y) :
    |t - ∑ i, x i| ≤ susceptibility A C / C * |t| ∧
    ∀ i, |t - ∑ j, x j| ≤ A i / C := by
  have hAi_bd (i : Fin n) : |t - ∑ j, x j| ≤ A i / C := by
    have hst := stationary false A C t x hx i
    simp only [force, Bool.false_eq_true, ite_false] at hst
    have habs : C * |t - ∑ j, x j| = A i * |sin (x i)| := by
      have := congrArg abs hst
      rw [abs_mul, abs_mul, abs_of_pos (ha i), abs_of_pos hc] at this
      exact this.symm
    rw [le_div_iff₀' hc]
    calc C * |t - ∑ j, x j| = A i * |sin (x i)| := habs
      _ ≤ A i * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one _) (ha i).le
      _ = A i := mul_one _
  refine ⟨?_, hAi_bd⟩
  -- Reduce to `0 ≤ t ≤ π` via `x ↦ -x` when `t < 0`.
  suffices hpos : ∀ {s : ℝ} {y : Fin n → ℝ}, 0 ≤ s → s ≤ π →
      (∀ w, V false A C s y ≤ V false A C s w) →
      |s - ∑ i, y i| ≤ susceptibility A C / C * s by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0]; exact hpos ht0 (abs_le.mp ht).2 hx
    · rw [abs_of_neg ht0]
      have hneg_min : ∀ w, V false A C (-t) (-x) ≤ V false A C (-t) w := by
        intro w
        have hVneg (u : ℝ) (z : Fin n → ℝ) : V false A C (-u) (-z) = V false A C u z := by
          simp only [V, term, Bool.false_eq_true, ite_false, Pi.neg_apply, cos_neg, Finset.sum_neg_distrib]
          ring
        rw [← hVneg (-t) w, neg_neg, hVneg t x]; exact hx (-w)
      have h1 := hpos (neg_nonneg.mpr ht0.le) (by linarith [(abs_le.mp ht).1]) hneg_min
      have hsum_neg : -t - ∑ i, (-x) i = -(t - ∑ i, x i) := by simp [Finset.sum_neg_distrib]; ring
      rwa [hsum_neg, abs_neg] at h1
  intro s y hs0 hs1 hy
  -- Handle `s - ∑ y = 0` trivially; otherwise apply `min_principal_repr` and `sin u ≤ u`!
  by_cases hz0 : s - ∑ i, y i = 0
  · rw [hz0, abs_zero]
    exact mul_nonneg (div_nonneg (susceptibility_pos ha hc).le hc.le) hs0
  have hχ_fac : 1 + C * ∑ i, (A i)⁻¹ = C / susceptibility A C := by
    unfold susceptibility
    have hden : 0 < 1 + C * ∑ i, (A i)⁻¹ :=
      add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le))
    field_simp [hc.ne', hden.ne']
  obtain ⟨hp1, hp2, hp3⟩ := min_principal_repr i0 false ha hc hs0 hs1 y hy
  have htau_ne : C * force false (s - ∑ i, y i) ≠ 0 := mul_ne_zero hc.ne' hz0
  rcases lt_or_gt_of_ne htau_ne with hneg | hpos_τ
  · have hspi : s = π := by
      by_contra hne; exact not_lt_of_ge (hp2 (lt_of_le_of_ne hs1 hne)) hneg
    subst hspi
    obtain ⟨hu, hu0, hsum⟩ := hp3 rfl hneg
    simp only [Bool.false_eq_true, ite_false] at hu hu0 hsum
    set zabs := -(π - ∑ i, y i)
    have hsin_le (i : Fin n) : C * zabs * (A i)⁻¹ ≤ -wrap (y i) := by
      have hst := stationary false A C π y hy i
      simp only [force, Bool.false_eq_true, ite_false] at hst
      have hsin_eq : sin (-wrap (y i)) = C * zabs * (A i)⁻¹ := by
        rw [sin_neg, sin_wrap]; field_simp [(ha i).ne']; linarith
      rw [← hsin_eq]
      exact Real.sin_le (hu i).1.le
    have hsum_le : C * zabs * ∑ i, (A i)⁻¹ ≤ ∑ i, -wrap (y i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hsin_le i
    have hmul_le : zabs * (1 + C * ∑ i, (A i)⁻¹) ≤ π := by linarith
    rw [hχ_fac] at hmul_le
    rw [abs_of_neg (by linarith [hu0.1] : π - ∑ i, y i < 0)]
    have hχpos := susceptibility_pos ha hc
    rw [show susceptibility A C / C * π = π / (C / susceptibility A C) by field_simp [hc.ne', hχpos.ne'],
      le_div_iff₀ (div_pos hc hχpos)]
    exact hmul_le
  · obtain ⟨hu, hu0, hsum⟩ := hp1 hpos_τ
    simp only [Bool.false_eq_true, ite_false] at hu hu0 hsum
    set zabs := s - ∑ i, y i
    have hsin_le (i : Fin n) : C * zabs * (A i)⁻¹ ≤ wrap (y i) := by
      have hst := stationary false A C s y hy i
      simp only [force, Bool.false_eq_true, ite_false] at hst
      have hsin_eq : sin (wrap (y i)) = C * zabs * (A i)⁻¹ := by
        rw [sin_wrap]; field_simp [(ha i).ne']; linarith
      rw [← hsin_eq]
      exact Real.sin_le (hu i).1.le
    have hsum_le : C * zabs * ∑ i, (A i)⁻¹ ≤ ∑ i, wrap (y i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hsin_le i
    have hmul_le : zabs * (1 + C * ∑ i, (A i)⁻¹) ≤ s := by linarith
    rw [hχ_fac] at hmul_le
    rw [abs_of_pos hu0.1]
    have hχpos := susceptibility_pos ha hc
    rw [show susceptibility A C / C * s = s / (C / susceptibility A C) by field_simp [hc.ne', hχpos.ne'],
      le_div_iff₀ (div_pos hc hχpos)]
    exact hmul_le

/-- **Global minimized-energy difference bounds for ALL `n ≥ 1`, `A_i > 0`, `C > 0`, and `t ∈ ℝ`:**
1. `0 ≤ energy false A C t - (energy true A C t + C)` (for all `t ∈ ℝ`);
2. Lower bound at any global minimizer `x_q` of `V false A C t`:
   `C * ((t - ∑ i, x_q i)^4 / 24 - (t - ∑ i, x_q i)^6 / 720) ≤ energy false A C t - (energy true A C t + C)`;
3. Upper bound at any global minimizer `x_c` of `V true A C t`:
   `energy false A C t - (energy true A C t + C) ≤ C * (wrap (t - ∑ i, x_c i))^4 / 24`
   and `≤ C * (t - ∑ i, x_c i)^4 / 24` (hence `≤ C * π^4 / 24` globally). -/
theorem energy_diff_bounds (i0 : Fin n) {A : Fin n → ℝ} {C : ℝ}
    (_ha : ∀ i, 0 < A i) (hc : 0 < C) :
    (∀ t, 0 ≤ energy false A C t - (energy true A C t + C)) ∧
    (∀ t x_q, (∀ y, V false A C t x_q ≤ V false A C t y) →
      C * ((t - ∑ i, x_q i) ^ 4 / 24 - (t - ∑ i, x_q i) ^ 6 / 720) ≤
        energy false A C t - (energy true A C t + C)) ∧
    (∀ t x_c, (∀ y, V true A C t x_c ≤ V true A C t y) →
      energy false A C t - (energy true A C t + C) ≤ C * (wrap (t - ∑ i, x_c i)) ^ 4 / 24 ∧
      energy false A C t - (energy true A C t + C) ≤ C * (t - ∑ i, x_c i) ^ 4 / 24) ∧
    (∀ t, energy false A C t - (energy true A C t + C) ≤ C * π ^ 4 / 24) := by
  have h1 : ∀ t, 0 ≤ energy false A C t - (energy true A C t + C) := fun t => by
    obtain ⟨x, hx_eq, -⟩ := realize i0 false A C t (Or.inr hc.le)
    have hle := energy_le i0 true A C t (Or.inl rfl) x
    have hpt := ((error_bound_sharp A x C t).2 hc.le).1
    linarith
  have h2 : ∀ t x_q, (∀ y, V false A C t x_q ≤ V false A C t y) →
      C * ((t - ∑ i, x_q i) ^ 4 / 24 - (t - ∑ i, x_q i) ^ 6 / 720) ≤
        energy false A C t - (energy true A C t + C) := by
    intro t x_q hxq
    have hEq : energy false A C t = V false A C t x_q :=
      le_antisymm (energy_le i0 false A C t (Or.inr hc.le) x_q) (le_ciInf hxq)
    have hle := energy_le i0 true A C t (Or.inl rfl) x_q
    set z := t - ∑ i, x_q i
    have hid : V false A C t x_q - (V true A C t x_q + C) = C * (z ^ 2 / 2 - 1 + cos z) := by
      simp only [V, term, ite_true, Bool.false_eq_true, ite_false, z]; ring
    have hlo := mul_le_mul_of_nonneg_left (cos_quartic_bounds z).2.1 hc.le
    rw [hEq]; linarith
  have h3_raw : ∀ t x_c, (∀ y, V true A C t x_c ≤ V true A C t y) →
      energy false A C t - (energy true A C t + C) ≤ C * (t - ∑ i, x_c i) ^ 4 / 24 := by
    intro t x_c hxc
    have hEc : energy true A C t = V true A C t x_c :=
      le_antisymm (energy_le i0 true A C t (Or.inl rfl) x_c) (le_ciInf hxc)
    have hle := energy_le i0 false A C t (Or.inr hc.le) x_c
    have hpt := ((error_bound_sharp A x_c C t).2 hc.le).2
    rw [hEc]; linarith
  have h3_wrap : ∀ t x_c, (∀ y, V true A C t x_c ≤ V true A C t y) →
      energy false A C t - (energy true A C t + C) ≤ C * (wrap (t - ∑ i, x_c i)) ^ 4 / 24 := by
    intro t x_c hxc
    -- Shift coordinate `i0` by a `2π`-multiple so that `t - ∑ x_c' = wrap (t - ∑ x_c)`.
    let r := t - ∑ i, x_c i
    let x' : Fin n → ℝ := Function.update x_c i0 (x_c i0 + (r - wrap r))
    have hsum' : t - ∑ i, x' i = wrap r := by
      have hupd : ∑ i, x' i = (∑ i, x_c i) + (r - wrap r) := by
        rw [← Finset.add_sum_erase _ x' (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ x_c (Finset.mem_univ i0)]
        have her : ∑ i ∈ Finset.univ.erase i0, x' i = ∑ i ∈ Finset.univ.erase i0, x_c i :=
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
        rw [her]; simp only [x', Function.update_self]; ring
      dsimp [r] at hupd ⊢; linarith
    have hcos' (i : Fin n) : cos (x' i) = cos (x_c i) := by
      by_cases hi : i = i0
      · subst hi
        have hang : ((x' i : ℝ) : Real.Angle) = (x_c i : Real.Angle) := by
          simp only [x', Function.update_self, Real.Angle.coe_add, Real.Angle.coe_sub, wrap,
            Real.Angle.coe_toReal, sub_self, add_zero]
        rw [← Real.Angle.cos_coe, hang, Real.Angle.cos_coe]
      · simp [x', Function.update_of_ne hi]
    have hVtrue_eq : V true A C t x' = V true A C t x_c := by
      unfold V term; simp only [ite_true, hsum', cos_wrap]
      simp_rw [hcos']
      rfl
    have hxc' : ∀ y, V true A C t x' ≤ V true A C t y := fun y => by rw [hVtrue_eq]; exact hxc y
    have hbound := h3_raw t x' hxc'
    rwa [hsum'] at hbound
  refine ⟨h1, h2, fun t x_c hxc => ⟨h3_wrap t x_c hxc, h3_raw t x_c hxc⟩, fun t => ?_⟩
  obtain ⟨x_c, -, hxc⟩ := realize i0 true A C t (Or.inl rfl)
  have hb := h3_wrap t x_c hxc
  have h4 : (wrap (t - ∑ i, x_c i)) ^ 4 ≤ π ^ 4 := by
    rw [show (wrap (t - ∑ i, x_c i)) ^ 4 = |wrap (t - ∑ i, x_c i)| ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.Angle.abs_toReal_le_pi _) 4
  exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hc.le) (by norm_num))

/-- **Exact equality characterization at `t = π` (`n ≥ 1`, `A_i > 0`, `C > 0`):**
`energy false A C π = energy true A C π + C` if and only if `∃ i, A i ≤ 2 * susceptibility A C`
(equivalently, `DifferentiableAt ℝ (energy false A C) π`). -/
theorem energy_diff_eq_zero_at_pi_iff (i0 : Fin n) {A : Fin n → ℝ} {C : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    energy false A C π = energy true A C π + C ↔ ∃ i, A i ≤ 2 * susceptibility A C := by
  constructor
  · intro heq
    rw [← quadratic_at_pi_iff i0 ha hc]
    obtain ⟨-, -, -, -, -, hiff⟩ := danskin_right_slope_at_pi i0 false A hc
    rw [hiff]
    intro x hx
    change π - ∑ i, x i = 0
    by_contra hz
    have hstrict : 0 < (π - ∑ i, x i) ^ 2 / 2 - 1 + cos (π - ∑ i, x i) := by
      -- For `z ≠ 0`, `|sin (z / 2)| < |z / 2|`, wait: `z^2 / 2 - 1 + cos z = z^2 / 2 - 2 sin(z/2)^2 > 0`!
      set z := π - ∑ i, x i
      have h1 : z ^ 2 / 2 - 1 + cos z = 2 * ((z / 2) ^ 2 - sin (z / 2) ^ 2) := by
        have := one_sub_cos_two_mul (z / 2)
        rw [show 2 * (z / 2) = z by ring] at this
        linarith
      rw [h1]
      have hz2 : z / 2 ≠ 0 := div_ne_zero hz two_ne_zero
      have hsin_lt : |sin (z / 2)| < |z / 2| := by
        rcases le_or_gt 1 |z / 2| with hge | hlt
        · rcases eq_or_lt_of_le hge with h1e | h1lt
          · have hcos_ne : cos (z / 2) ≠ 0 := by
              have hlt_pi2 : |z / 2| < π / 2 := by rw [← h1e]; linarith [pi_gt_three]
              exact (cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hlt_pi2).1],
                by linarith [(abs_lt.mp hlt_pi2).2]⟩).ne'
            have hsq : sin (z / 2) ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq (z / 2), sq_pos_of_ne_zero hcos_ne]
            have : |sin (z / 2)| ^ 2 < 1 ^ 2 := by rw [sq_abs, one_pow]; exact hsq
            nlinarith [abs_nonneg (sin (z / 2))]
          · exact (abs_sin_le_one _).trans_lt h1lt
        · have habs_pos : 0 < |z / 2| := abs_pos.mpr hz2
          have hpos_sin : 0 < sin |z / 2| := sin_pos_of_pos_of_lt_pi habs_pos (by linarith [pi_gt_three])
          have hsame : |sin (z / 2)| = sin |z / 2| := by
            rcases le_or_gt 0 (z / 2) with h | h
            · rw [abs_of_nonneg h] at hpos_sin ⊢; exact abs_of_nonneg hpos_sin.le
            · rw [abs_of_neg h] at hpos_sin ⊢
              rw [← abs_neg, ← sin_neg, abs_of_nonneg hpos_sin.le]
          rw [hsame]; exact Real.sin_lt habs_pos
      have hsq : sin (z / 2) ^ 2 < (z / 2) ^ 2 := by
        rw [← sq_abs (sin _), ← sq_abs (z / 2)]
        exact pow_lt_pow_left₀ hsin_lt (abs_nonneg _) two_ne_zero
      linarith
    have hVeq : energy false A C π = V false A C π x :=
      le_antisymm (energy_le i0 false A C π (Or.inr hc.le) x) (le_ciInf hx)
    have hVtrue_le : energy true A C π ≤ V true A C π x := energy_le i0 true A C π (Or.inl rfl) x
    have hdiff : V false A C π x - (V true A C π x + C) =
        C * ((π - ∑ i, x i) ^ 2 / 2 - 1 + cos (π - ∑ i, x i)) := by
      simp only [V, term, ite_true, Bool.false_eq_true, ite_false]; ring
    have hpos_diff := mul_pos hc hstrict
    linarith
  · rintro ⟨j, hj⟩
    have h0 := (energy_diff_bounds i0 ha hc).1 π
    -- `energy false A C π ≤ V false A C π (π • axis j) = 2 * A j - ∑ A i`
    have hq_le : energy false A C π ≤ 2 * A j - ∑ i, A i := by
      have := energy_le i0 false A C π (Or.inr hc.le) (π • axis j)
      rwa [V_false_vertex] at this
    -- `energy true A C π + C ≥ 2 * A j - ∑ A i` by Cauchy-Schwarz on `A j * (C⁻¹ + ∑_{i ≠ j} A_i⁻¹) ≤ 1`!
    have hthr : A j * (C⁻¹ + ∑ i ∈ Finset.univ.erase j, (A i)⁻¹) ≤ 1 :=
      (weight_A_le_two_chi_iff ha hc j).mp hj
    have hc_ge : 2 * A j - ∑ i, A i - C ≤ energy true A C π := by
      refine le_ciInf fun z => ?_
      let S := Finset.univ.erase j
      let α0 := (π - ∑ i, z i) / 2
      let α : Fin n → ℝ := fun i => z i / 2
      have hsum_α : α j = π / 2 - (α0 + ∑ i ∈ S, α i) := by
        dsimp [α, α0, S]
        rw [← Finset.sum_div, ← Finset.add_sum_erase _ z (Finset.mem_univ j)]; ring
      have hxj : 1 + cos (z j) = 2 * sin (α0 + ∑ i ∈ S, α i) ^ 2 := by
        rw [show z j = 2 * α j by dsimp [α]; ring, one_add_cos_two_mul, hsum_α, cos_pi_div_two_sub]
      have hxi : ∑ i ∈ S, A i - ∑ i ∈ S, A i * cos (z i) = 2 * ∑ i ∈ S, A i * sin (α i) ^ 2 := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := one_sub_cos_two_mul (α i)
        rw [show 2 * α i = z i by dsimp [α]; ring] at this
        calc A i - A i * cos (z i) = A i * (1 - cos (z i)) := by ring
          _ = A i * (2 * sin (α i) ^ 2) := by rw [this]
          _ = 2 * (A i * sin (α i) ^ 2) := by ring
      have hα0 : 1 - cos (π - ∑ i, z i) = 2 * sin α0 ^ 2 := by
        have := one_sub_cos_two_mul α0
        rwa [show 2 * α0 = π - ∑ i, z i by dsimp [α0]; ring] at this
      have hident : V true A C π z - (2 * A j - ∑ i, A i - C) =
          2 * (C * sin α0 ^ 2 + (∑ i ∈ S, A i * sin (α i) ^ 2) - A j * sin (α0 + ∑ i ∈ S, α i) ^ 2) := by
        unfold V term; simp only [ite_true]
        rw [← Finset.add_sum_erase _ (fun i => A i * cos (z i)) (Finset.mem_univ j),
          ← Finset.add_sum_erase _ A (Finset.mem_univ j)]
        dsimp only [S] at hxj hxi ⊢
        rw [show -(A j * cos (z j) + ∑ x ∈ Finset.univ.erase j, A x * cos (z x)) + C * -cos (π - ∑ i, z i) -
            (2 * A j - (A j + ∑ x ∈ Finset.univ.erase j, A x) - C) =
            -(A j * (1 + cos (z j))) + (∑ x ∈ Finset.univ.erase j, A x - ∑ x ∈ Finset.univ.erase j, A x * cos (z x)) +
            C * (1 - cos (π - ∑ i, z i)) by ring, hxj, hxi, hα0]
        ring
      have hsin_le : |sin (α0 + ∑ i ∈ S, α i)| ≤ |sin α0| + ∑ i ∈ S, |sin (α i)| := by
        rw [sin_add]
        have h1 : |sin α0 * cos (∑ i ∈ S, α i) + cos α0 * sin (∑ i ∈ S, α i)| ≤
            |sin α0| * |cos (∑ i ∈ S, α i)| + |cos α0| * |sin (∑ i ∈ S, α i)| := by
          simpa only [abs_mul] using
            abs_add_le (sin α0 * cos (∑ i ∈ S, α i)) (cos α0 * sin (∑ i ∈ S, α i))
        have h2 : |sin α0| * |cos (∑ i ∈ S, α i)| ≤ |sin α0| := by
          simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
        have h3 : |cos α0| * |sin (∑ i ∈ S, α i)| ≤ |sin (∑ i ∈ S, α i)| := by
          simpa using mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
        linarith [abs_sin_sum_le S α]
      have hCS : (|sin α0| + ∑ i ∈ S, |sin (α i)|) ^ 2 ≤
          (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) * (C * sin α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2) := by
        let w : Option (Fin n) → ℝ := fun o => o.elim C A
        let u : Option (Fin n) → ℝ := fun o => o.elim |sin α0| (fun i => |sin (α i)|)
        let T : Finset (Option (Fin n)) := insert none (S.image some)
        have hnone : none ∉ S.image some := by simp
        have hcs := weighted_sq_sum_le T w u fun k hk => by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hc
          · rcases Finset.mem_image.mp hk' with ⟨i, _, rfl⟩; exact ha i
        have hu_sum : ∑ k ∈ T, u k = |sin α0| + ∑ i ∈ S, |sin (α i)| := by
          rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]; rfl
        have hw_sum : ∑ k ∈ T, (w k)⁻¹ = C⁻¹ + ∑ i ∈ S, (A i)⁻¹ := by
          rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]; rfl
        have hwu_sum : ∑ k ∈ T, w k * u k ^ 2 = C * sin α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 := by
          rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
          simp only [w, u, Option.elim_none, Option.elim_some, sq_abs]
        rwa [hu_sum, hw_sum, hwu_sum] at hcs
      have hsq_le : sin (α0 + ∑ i ∈ S, α i) ^ 2 ≤ (|sin α0| + ∑ i ∈ S, |sin (α i)|) ^ 2 := by
        rw [← sq_abs (sin _)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      have hE_nn : 0 ≤ C * sin α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 :=
        add_nonneg (mul_nonneg hc.le (sq_nonneg _))
          (Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _))
      have hbound : A j * sin (α0 + ∑ i ∈ S, α i) ^ 2 ≤ C * sin α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 := by
        calc A j * sin (α0 + ∑ i ∈ S, α i) ^ 2
            ≤ (A j * (C⁻¹ + ∑ i ∈ S, (A i)⁻¹)) * (C * sin α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hsq_le.trans hCS) (ha j).le
          _ ≤ 1 * (C * sin α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2) := mul_le_mul_of_nonneg_right hthr hE_nn
          _ = C * sin α0 ^ 2 + ∑ i ∈ S, A i * sin (α i) ^ 2 := one_mul _
      linarith
    linarith

/-! ### Principal-branch `τ`-charts, finite-`t` minimizer bounds, `O(t^3)`/`O(t^4)` asymptotics, and `E''(t)` -/

/-- Force-to-target chart `T_p(A, C, τ)`:
- `p = false`: `τ / C + ∑ i, arcsin (τ / A i)`
- `p = true`: `arcsin (τ / C) + ∑ i, arcsin (τ / A i)` -/
def tauChart (p : Bool) (A : Fin n → ℝ) (C τ : ℝ) : ℝ :=
  (if p then arcsin (τ / C) else τ / C) + ∑ i, arcsin (τ / A i)

/-- Derivative of `tauChart p A C` at `τ` when `|τ| < A i` (and `|τ| < C` for `p = true`). -/
def tauChartDeriv (p : Bool) (A : Fin n → ℝ) (C τ : ℝ) : ℝ :=
  (if p then (√(C ^ 2 - τ ^ 2))⁻¹ else C⁻¹) + ∑ i, (√(A i ^ 2 - τ ^ 2))⁻¹

lemma hasDerivAt_tauChart (p : Bool) {A : Fin n → ℝ} {C τ : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (hA : ∀ i, |τ| < A i) (hC : p = true → |τ| < C) :
    HasDerivAt (tauChart p A C) (tauChartDeriv p A C τ) τ := by
  have harcsin_div : ∀ {m : ℝ}, 0 < m → |τ| < m →
      HasDerivAt (fun u => arcsin (u / m)) (√(m ^ 2 - τ ^ 2))⁻¹ τ := by
    intro m hm hτm
    have h1 : τ / m ≠ -1 := by
      have := (abs_lt.mp hτm).1; rw [ne_eq, div_eq_iff hm.ne']; linarith
    have h2 : τ / m ≠ 1 := by
      have := (abs_lt.mp hτm).2; rw [ne_eq, div_eq_iff hm.ne']; linarith
    have hd := (hasDerivAt_arcsin h1 h2).comp τ ((hasDerivAt_id' τ).div_const m)
    refine hd.congr_deriv ?_
    have hsq : 1 - (τ / m) ^ 2 = (m ^ 2 - τ ^ 2) / m ^ 2 := by field_simp [hm.ne']
    have hpos : 0 < m ^ 2 - τ ^ 2 := by nlinarith [sq_abs τ, sq_lt_sq.mpr (show |τ| < |m| by rwa [abs_of_pos hm])]
    rw [hsq, sqrt_div hpos.le, sqrt_sq hm.le]
    field_simp [hm.ne', (sqrt_pos.mpr hpos).ne']
  have hsum : HasDerivAt (fun u => ∑ i, arcsin (u / A i)) (∑ i, (√(A i ^ 2 - τ ^ 2))⁻¹) τ :=
    HasDerivAt.fun_sum fun i _ => harcsin_div (ha i) (hA i)
  cases p
  · simp only [tauChartDeriv, Bool.false_eq_true, ite_false]
    have hlin : HasDerivAt (fun u => u / C) C⁻¹ τ := by
      simpa [one_div] using (hasDerivAt_id' τ).div_const C
    exact hlin.add hsum
  · simp only [tauChartDeriv, ite_true]
    exact (harcsin_div hc (hC rfl)).add hsum

/-- Lower bound `(susceptibility A C)⁻¹ ≤ tauChartDeriv p A C τ` for `A_i > 0, C > 0`,
`∀ i, |τ| < A i` (and `|τ| < C` when `p = true`). -/
lemma tauChartDeriv_ge_chi_inv (p : Bool) {A : Fin n → ℝ} {C τ : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (hA : ∀ i, |τ| < A i) (hC : p = true → |τ| < C) :
    (susceptibility A C)⁻¹ ≤ tauChartDeriv p A C τ := by
  rw [susceptibility_inv ha hc, tauChartDeriv]
  have hterm : ∀ {m : ℝ}, 0 < m → |τ| < m → m⁻¹ ≤ (√(m ^ 2 - τ ^ 2))⁻¹ := by
    intro m hm hτm
    have hpos : 0 < m ^ 2 - τ ^ 2 := by
      nlinarith [sq_abs τ, sq_lt_sq.mpr (show |τ| < |m| by rwa [abs_of_pos hm])]
    refine inv_anti₀ (sqrt_pos.mpr hpos) ?_
    calc √(m ^ 2 - τ ^ 2) ≤ √(m ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg τ])
      _ = m := sqrt_sq hm.le
  have hsum : ∑ i, (A i)⁻¹ ≤ ∑ i, (√(A i ^ 2 - τ ^ 2))⁻¹ :=
    Finset.sum_le_sum fun i _ => hterm (ha i) (hA i)
  cases p
  · simp only [Bool.false_eq_true, ite_false]; linarith
  · simp only [ite_true]; linarith [hterm hc (hC rfl)]

/-- On `|t| < π / 2`, EVERY global minimizer `x` of `V p A C t` (`n ≥ 1, A_i > 0, C > 0`) has
`τ := C * force p (t - ∑ i, x i)` satisfying `|τ| ≤ susceptibility A C * |t|`, `|τ| < A i`,
`(p = true → |τ| < C)`, `tauChart p A C τ = t`, and `wrap (x i) = arcsin (τ / A i)`. -/
theorem principal_branch_on_half_pi (i0 : Fin n) (p : Bool) {A : Fin n → ℝ} {C t : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) (ht : |t| < π / 2)
    (x : Fin n → ℝ) (hx : ∀ y, V p A C t x ≤ V p A C t y) :
    let τ := C * force p (t - ∑ i, x i)
    |τ| ≤ susceptibility A C * |t| ∧
    (∀ i, |τ| < A i) ∧
    (p = true → |τ| < C) ∧
    tauChart p A C τ = t ∧
    (∀ i, wrap (x i) = arcsin (τ / A i)) ∧
    (p = false → t - ∑ i, x i = τ / C) ∧
    (p = true → wrap (t - ∑ i, x i) = arcsin (τ / C)) := by
  dsimp only
  -- Reduce to `0 ≤ t < π / 2` via `x ↦ -x` when `t < 0`.
  suffices hnn : ∀ {s : ℝ} {y : Fin n → ℝ}, 0 ≤ s → s < π / 2 →
      (∀ w, V p A C s y ≤ V p A C s w) →
      let τ := C * force p (s - ∑ i, y i)
      0 ≤ τ ∧ τ ≤ susceptibility A C * s ∧
      (∀ i, τ < A i) ∧ (p = true → τ < C) ∧
      tauChart p A C τ = s ∧
      (∀ i, wrap (y i) = arcsin (τ / A i)) ∧
      (p = false → s - ∑ i, y i = τ / C) ∧
      (p = true → wrap (s - ∑ i, y i) = arcsin (τ / C)) by
    rcases le_or_gt 0 t with ht0 | ht0
    · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hnn ht0 (abs_lt.mp ht).2 hx
      rw [abs_of_nonneg h0, abs_of_nonneg ht0]
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · have hVneg (u : ℝ) (z : Fin n → ℝ) : V p A C (-u) (-z) = V p A C u z := by
        have hterm (r : ℝ) : term p (-r) = term p r := by cases p <;> simp [term, cos_neg]
        simp only [V, Pi.neg_apply, cos_neg, Finset.sum_neg_distrib,
          show -u - -(∑ i, z i) = -(u - ∑ i, z i) by ring, hterm]
      have hneg_min : ∀ w, V p A C (-t) (-x) ≤ V p A C (-t) w := fun w => by
        rw [← hVneg (-t) w, neg_neg, hVneg t x]; exact hx (-w)
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hnn (neg_nonneg.mpr ht0.le)
        (by linarith [(abs_lt.mp ht).1]) hneg_min
      have hforce_neg : force p (-t - ∑ i, (-x) i) = -force p (t - ∑ i, x i) := by
        have hsum : -t - ∑ i, (-x) i = -(t - ∑ i, x i) := by simp [Finset.sum_neg_distrib]; ring
        rw [hsum]; cases p
        · simp [force]
        · exact sin_neg (t - ∑ i, x i)
      set τ := C * force p (t - ∑ i, x i)
      have hτ_neg : C * force p (-t - ∑ i, (-x) i) = -τ := by rw [hforce_neg]; ring
      rw [hτ_neg] at h0 h1 h2 h3 h4 h5 h6 h7
      have hτ_np : τ ≤ 0 := by linarith
      have hwrap_neg_eq : ∀ z : ℝ, wrap (-z) < π → wrap z = -wrap (-z) := by
        intro z hlt
        have hmem : |wrap (-z)| ≤ π := Real.Angle.abs_toReal_le_pi ((-z : ℝ) : Real.Angle)
        have hneg_gt : -π < -wrap (-z) := by linarith
        have hneg_le : -wrap (-z) ≤ π := by linarith [(abs_le.mp hmem).1]
        have hang : ((-wrap (-z) : ℝ) : Real.Angle) = (z : Real.Angle) := by
          simp [wrap]
        have := Real.Angle.toReal_coe_eq_self_iff.mpr ⟨hneg_gt, hneg_le⟩
        change ((-wrap (-z) : ℝ) : Real.Angle).toReal = -wrap (-z) at this
        rw [hang] at this; exact this
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [abs_of_nonpos hτ_np, abs_of_neg ht0]; exact h1
      · intro i; rw [abs_of_nonpos hτ_np]; exact h2 i
      · intro hp; rw [abs_of_nonpos hτ_np]; exact h3 hp
      · have hodd : tauChart p A C (-τ) = -tauChart p A C τ := by
          unfold tauChart
          cases p <;> simp [Finset.sum_neg_distrib, neg_div] <;> ring
        linarith
      · intro i
        have hlt_pi : wrap ((-x) i) < π := by
          rw [h5 i]; exact (arcsin_le_pi_div_two _).trans_lt (by linarith [pi_pos])
        have hwi := hwrap_neg_eq (x i) hlt_pi
        have h5i : wrap (-x i) = arcsin (-τ / A i) := h5 i
        rw [hwi, h5i, neg_div, arcsin_neg, neg_neg]
      · intro hp
        have := h6 hp; simp only [Pi.neg_apply, Finset.sum_neg_distrib] at this
        field_simp [hc.ne'] at this ⊢; linarith
      · intro hp
        have hsum : -t - ∑ i, (-x) i = -(t - ∑ i, x i) := by simp [Finset.sum_neg_distrib]; ring
        rw [hsum] at h7
        have hlt_pi : wrap (-(t - ∑ i, x i)) < π := by
          rw [h7 hp]; exact (arcsin_le_pi_div_two _).trans_lt (by linarith [pi_pos])
        rw [hwrap_neg_eq (t - ∑ i, x i) hlt_pi, h7 hp, neg_div, arcsin_neg, neg_neg]
  intro s y hs0 hs1 hy
  dsimp only
  set τ := C * force p (s - ∑ i, y i)
  have hs_lt_pi : s < π := hs1.trans (by linarith [pi_pos])
  obtain ⟨hp1, hp2, -⟩ := min_principal_repr i0 p ha hc hs0 hs_lt_pi.le y hy
  have hτ0 : 0 ≤ τ := hp2 hs_lt_pi
  rcases eq_or_lt_of_le hτ0 with hτ_eq | hτ_pos
  · -- `τ = 0` forces `s = 0` and all `wrap (y i) = 0`, `u0 = 0`!
    have hf0 : force p (s - ∑ i, y i) = 0 := (mul_eq_zero.mp hτ_eq.symm).resolve_left hc.ne'
    have hsin_y0 (i : Fin n) : sin (y i) = 0 := by
      have := stationary p A C s y hy i; rw [hf0, mul_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (ha i).ne'
    have hcos_pm (i : Fin n) : cos (y i) = 1 ∨ cos (y i) = -1 := by
      have hsq := sin_sq_add_cos_sq (y i); rw [hsin_y0 i] at hsq
      have : (cos (y i) - 1) * (cos (y i) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    have hang_pi (z : ℝ) (hz : sin z = 0) : (z : Real.Angle) = 0 ∨ (z : Real.Angle) = π := by
      rcases Real.sin_eq_zero_iff.mp hz with ⟨k, hk⟩
      rw [← hk]
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; exact Real.Angle.coe_eq_zero_iff.mpr ⟨m, by rw [zsmul_eq_mul]; push_cast; ring⟩
      · right; rw [show ((2 * m + 1 : ℤ) : ℝ) * π = π + (m : ℤ) * (2 * π) by push_cast; ring]
        simp [Real.Angle.coe_add]
    have hsum_mult : ∃ k : ℤ, s = k * π := by
      have hres_s0 : sin (s - ∑ i, y i) = 0 := by
        cases p
        · change s - ∑ i, y i = 0 at hf0; rw [hf0, sin_zero]
        · exact hf0
      obtain ⟨k0, hk0⟩ := Real.sin_eq_zero_iff.mp hres_s0
      choose ki hki using fun i => Real.sin_eq_zero_iff.mp (hsin_y0 i)
      refine ⟨k0 + ∑ i, ki i, ?_⟩
      have h1 : s = (s - ∑ i, y i) + ∑ i, y i := by ring
      rw [h1, ← hk0, show ∑ i, y i = ∑ i, (ki i : ℝ) * π from Finset.sum_congr rfl fun i _ => (hki i).symm,
        ← Finset.sum_mul]
      push_cast; ring
    have hs_zero : s = 0 := by
      obtain ⟨k, hk⟩ := hsum_mult
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith [pi_pos]
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
          nlinarith [pi_pos]
      rw [hk, hk0, Int.cast_zero, zero_mul]
    subst hs_zero
    -- At `s = 0`, `V p A C 0 y ≤ V p A C 0 0 = -∑ A i + C * term p 0`, so every `cos (y i) = 1` and `term p = term p 0`!
    have hle0 := hy 0
    simp only [V, Pi.zero_apply, cos_zero, mul_one, Finset.sum_const_zero, sub_zero] at hle0
    have hcos_all1 (i : Fin n) : cos (y i) = 1 := by
      by_contra hne
      have h1 := (hcos_pm i).resolve_left hne
      have hsum_lt : ∑ j, A j * cos (y j) < ∑ j, A j :=
        Finset.sum_lt_sum (fun j _ => by nlinarith [ha j, cos_le_one (y j)])
          ⟨i, Finset.mem_univ i, by rw [h1]; linarith [ha i]⟩
      have hterm_ge := mul_le_mul_of_nonneg_left (term_floor p (0 - ∑ j, y j)) hc.le
      linarith
    have hwrap_y0 (i : Fin n) : wrap (y i) = 0 := by
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (hsin_y0 i)
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hang : (y i : Real.Angle) = 0 :=
          Real.Angle.coe_eq_zero_iff.mpr ⟨m, by rw [zsmul_eq_mul, ← hk]; push_cast; ring⟩
        simp [wrap, hang]
      · exfalso
        have hcm := hcos_all1 i
        rw [← hk, show ((2 * m + 1 : ℤ) : ℝ) * π = π + (m : ℤ) * (2 * π) by push_cast; ring,
          cos_add_int_mul_two_pi, cos_pi] at hcm
        linarith
    have hwrap_res0 : wrap (-∑ i, y i) = 0 := by
      have hsum_ang : ((-∑ i, y i : ℝ) : Real.Angle) = 0 := by
        rw [Real.Angle.coe_neg, angle_sum]
        have hy0 : ∀ i, (y i : Real.Angle) = 0 := fun i => by
          have := hwrap_y0 i; unfold wrap at this
          rw [← Real.Angle.coe_toReal (y i : Real.Angle), this, Real.Angle.coe_zero]
        simp [hy0]
      unfold wrap; rw [hsum_ang]; exact Real.Angle.toReal_zero
    rw [← hτ_eq]
    refine ⟨le_rfl, by simp, fun i => ha i, fun _ => hc, ?_, ?_, ?_, ?_⟩
    · simp [tauChart]
    · intro i; simp [hwrap_y0 i]
    · intro hp; subst hp; simpa [force] using hf0
    · intro _; simp [hwrap_res0]
  · -- `τ > 0`: `min_principal_repr` gives `u i ∈ (0, π)`, `u0 ∈ (0, π]`, `∑ u i + u0 = s < π / 2`,
    -- hence EVERY `u i < π / 2` and `u0 < π / 2`!!
    obtain ⟨hu, hu0, hsum⟩ := hp1 hτ_pos
    have hu_lt_pi2 (i : Fin n) : wrap (y i) < π / 2 := by
      have h1 : wrap (y i) ≤ ∑ j, wrap (y j) :=
        Finset.single_le_sum (fun j _ => (hu j).1.le) (Finset.mem_univ i)
      linarith [hu0.1]
    have hu0_lt_pi2 : (if p then wrap (s - ∑ i, y i) else s - ∑ i, y i) < π / 2 := by
      have h1 : 0 ≤ ∑ j, wrap (y j) := Finset.sum_nonneg fun j _ => (hu j).1.le
      linarith
    have hwrap_eq (i : Fin n) : wrap (y i) = arcsin (τ / A i) := by
      have hst := stationary p A C s y hy i
      have hsin : sin (wrap (y i)) = τ / A i := by
        rw [sin_wrap]; field_simp [(ha i).ne']; linarith
      rw [← hsin, arcsin_sin (by linarith [(hu i).1]) (hu_lt_pi2 i).le]
    have hτ_lt_A (i : Fin n) : τ < A i := by
      have hsin : τ / A i = sin (wrap (y i)) := by
        have hst := stationary p A C s y hy i
        rw [sin_wrap]; field_simp [(ha i).ne']; linarith
      have hsin_lt : sin (wrap (y i)) < 1 := by
        have hlt := strictMonoOn_sin ⟨by linarith [(hu i).1], (hu_lt_pi2 i).le⟩
          ⟨by linarith [pi_pos], le_rfl⟩ (hu_lt_pi2 i)
        rwa [sin_pi_div_two] at hlt
      exact (div_lt_one (ha i)).mp (hsin ▸ hsin_lt)
    have hτ_lt_C : p = true → τ < C := by
      rintro rfl
      simp only [ite_true] at hu0 hu0_lt_pi2
      have hsin : τ / C = sin (wrap (s - ∑ i, y i)) := by
        rw [sin_wrap]; dsimp [τ, force]; field_simp [hc.ne']
      have hsin_lt : sin (wrap (s - ∑ i, y i)) < 1 := by
        have hlt := strictMonoOn_sin ⟨by linarith [hu0.1], hu0_lt_pi2.le⟩
          ⟨by linarith [pi_pos], le_rfl⟩ hu0_lt_pi2
        rwa [sin_pi_div_two] at hlt
      exact (div_lt_one hc).mp (hsin ▸ hsin_lt)
    have hres_f : p = false → s - ∑ i, y i = τ / C := by
      rintro rfl; dsimp [τ, force]; field_simp [hc.ne']
    have hres_t : p = true → wrap (s - ∑ i, y i) = arcsin (τ / C) := by
      rintro rfl
      simp only [ite_true] at hu0 hu0_lt_pi2
      have hsin : sin (wrap (s - ∑ i, y i)) = τ / C := by
        rw [sin_wrap]; dsimp [τ, force]; field_simp [hc.ne']
      rw [← hsin, arcsin_sin (by linarith [hu0.1]) hu0_lt_pi2.le]
    have hchart : tauChart p A C τ = s := by
      unfold tauChart
      have hsum_arcsin : ∑ i, arcsin (τ / A i) = ∑ i, wrap (y i) :=
        Finset.sum_congr rfl fun i _ => (hwrap_eq i).symm
      rw [hsum_arcsin]
      cases p
      · simp only [Bool.false_eq_true, ite_false] at hsum ⊢
        rw [← hres_f rfl]; linarith
      · simp only [ite_true] at hsum ⊢
        rw [← hres_t rfl]; linarith
    -- Bound `τ ≤ χ * s` from `u / m ≤ arcsin (u / m)` for `u ≥ 0`!
    have hτ_le_χs : τ ≤ susceptibility A C * s := by
      have harc_ge : ∀ {m : ℝ}, 0 < m → τ < m → τ / m ≤ arcsin (τ / m) := by
        intro m hm hτm
        have h0 : 0 ≤ arcsin (τ / m) := arcsin_nonneg.mpr (div_nonneg hτ_pos.le hm.le)
        have h1 := Real.sin_le h0
        rw [sin_arcsin (by linarith [div_nonneg hτ_pos.le hm.le]) ((div_lt_one hm).mpr hτm).le] at h1
        exact h1
      have hsum_ge : τ * ∑ i, (A i)⁻¹ ≤ ∑ i, arcsin (τ / A i) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        rw [← div_eq_mul_inv]; exact harc_ge (ha i) (hτ_lt_A i)
      have h0_ge : τ / C ≤ (if p then arcsin (τ / C) else τ / C) := by
        cases p
        · simp
        · simp only [ite_true]; exact harc_ge hc (hτ_lt_C rfl)
      have hinv := susceptibility_inv ha hc
      have hχpos := susceptibility_pos ha hc
      have hmul : τ * (susceptibility A C)⁻¹ ≤ s := by
        rw [hinv, mul_add, ← div_eq_mul_inv]
        unfold tauChart at hchart
        linarith
      have := mul_le_mul_of_nonneg_left hmul hχpos.le
      rwa [← mul_assoc, mul_comm (susceptibility A C) τ, mul_assoc,
        mul_inv_cancel₀ hχpos.ne', mul_one] at this
    exact ⟨hτ_pos.le, hτ_le_χs, hτ_lt_A, hτ_lt_C, hchart, hwrap_eq, hres_f, hres_t⟩

/-- Elementary bound `0 ≤ arcsin u - u ≤ u^3 / 4` on `[0, 1 / 2]` (via `1 ≤ (1 - u^2) * (1 + 3/4 u^2)^2`). -/
lemma arcsin_sub_self_le_quarter_cube {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ arcsin u - u ∧ arcsin u - u ≤ u ^ 3 / 4 := by
  have h0 : 0 ≤ arcsin u - u := by
    have h := Real.sin_le (arcsin_nonneg.mpr hu0)
    rw [sin_arcsin (by linarith) (by linarith)] at h
    linarith
  refine ⟨h0, ?_⟩
  have hmono : MonotoneOn (fun s => s + s ^ 3 / 4 - arcsin s) (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) (by fun_prop) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have h1 : DifferentiableAt ℝ (fun r : ℝ => r + r ^ 3 / 4) s := by fun_prop
      have h2 : DifferentiableAt ℝ arcsin s :=
        (hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])).differentiableAt
      exact (h1.sub h2).differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hd : HasDerivAt (fun r : ℝ => r + r ^ 3 / 4 - arcsin r)
          (1 + 3 / 4 * s ^ 2 - (√(1 - s ^ 2))⁻¹) s := by
        have h1 : HasDerivAt (fun r : ℝ => r + r ^ 3 / 4) (1 + 3 / 4 * s ^ 2) s := by
          exact ((hasDerivAt_id' s).add (((hasDerivAt_id' s).pow 3).div_const 4)).congr_deriv
            (by norm_num; ring)
        exact h1.sub ((hasDerivAt_arcsin (by linarith [hs.1]) (by linarith [hs.2])).congr_deriv
          (one_div _))
      rw [hd.deriv]
      have hpos : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      rw [sub_nonneg, inv_le_iff_one_le_mul₀' (sqrt_pos.mpr hpos)]
      have hsq : 1 ≤ (1 - s ^ 2) * (1 + 3 / 4 * s ^ 2) ^ 2 := by
        have hid : (1 - s ^ 2) * (1 + 3 / 4 * s ^ 2) ^ 2 - 1 =
            s ^ 2 * (1 / 2 - 15 / 16 * s ^ 2 - 9 / 16 * s ^ 4) := by ring
        have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
        have hs4 : s ^ 4 ≤ 1 / 16 := by nlinarith [sq_nonneg s, hs2]
        nlinarith [sq_nonneg s, hid, hs2, hs4]
      have := sqrt_le_sqrt hsq
      rw [sqrt_one, sqrt_mul hpos.le, sqrt_sq (by positivity)] at this
      exact this
  have h := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, arcsin_zero, sub_zero] at h
  linarith

/-- Oddness-extended bound `|arcsin u - u| ≤ |u|^3 / 4` on `|u| ≤ 1 / 2`. -/
lemma abs_arcsin_sub_self_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |arcsin u - u| ≤ |u| ^ 3 / 4 := by
  rcases le_or_gt 0 u with h | h
  · obtain ⟨h0, h1⟩ := arcsin_sub_self_le_quarter_cube h ((abs_le.mp hu).2)
    rw [abs_of_nonneg h0, abs_of_nonneg h]; exact h1
  · obtain ⟨h0, h1⟩ := arcsin_sub_self_le_quarter_cube (neg_nonneg.mpr h.le) (by linarith [(abs_le.mp hu).1])
    rw [arcsin_neg] at h0 h1
    have hneg : arcsin u - u ≤ 0 := by linarith
    rw [abs_of_nonpos hneg, abs_of_neg h]; linarith

/-- Explicit Lipschitz bound `|arcsin a - arcsin b| ≤ 2 / √3 * |a - b|` on `[-1/2, 1/2]`. -/
lemma abs_arcsin_sub_le_half {a b : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) :
    |arcsin a - arcsin b| ≤ 2 / √3 * |a - b| := by
  suffices h : ∀ {x y : ℝ}, -1 / 2 ≤ x → x ≤ y → y ≤ 1 / 2 →
      0 ≤ arcsin y - arcsin x ∧ arcsin y - arcsin x ≤ 2 / √3 * (y - x) by
    rcases le_or_gt a b with hab | hba
    · obtain ⟨hnn, hle⟩ := h (by linarith [(abs_le.mp ha).1]) hab (abs_le.mp hb).2
      rw [abs_of_nonpos (by linarith : arcsin a - arcsin b ≤ 0),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
      exact hle
    · obtain ⟨hnn, hle⟩ := h (by linarith [(abs_le.mp hb).1]) hba.le (abs_le.mp ha).2
      rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hba.le)]
      exact hle
  intro x y hx hxy hy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope arcsin (fun u => (√(1 - u ^ 2))⁻¹) hlt
    (continuous_arcsin.continuousOn)
    (fun u hu => (hasDerivAt_arcsin (x := u) (by linarith [hx, hu.1]) (by linarith [hy, hu.2])).congr_deriv
      (one_div _))
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  rw [← hslope]
  have hξ_sq : ξ ^ 2 ≤ 1 / 4 := by nlinarith [hx, hy, hξ.1, hξ.2]
  have hge : √3 / 2 ≤ √(1 - ξ ^ 2) := by
    rw [show √3 / 2 = √(3 / 4) by rw [sqrt_div (by norm_num), show √4 = 2 by norm_num]]
    exact sqrt_le_sqrt (by linarith)
  have hpos : 0 < √3 / 2 := by positivity
  refine ⟨mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (sub_pos.mpr hlt).le,
    mul_le_mul_of_nonneg_right ?_ (sub_pos.mpr hlt).le⟩
  calc (√(1 - ξ ^ 2))⁻¹ ≤ (√3 / 2)⁻¹ := inv_anti₀ hpos hge
    _ = 2 / √3 := by field_simp

/-- **Explicit finite-`t` minimized-energy difference bounds on `|t| < π / 2`:**
For `n ≥ 1`, `A_i > 0`, `C > 0`, and `|t| < π / 2`:
1. Always on `|t| < π / 2`:
   `energy false A C t - (energy true A C t + C) ≤ (π ^ 4 / 384) * ((susceptibility A C) ^ 4 / C ^ 3) * t ^ 4`
   and `∀ i, energy false A C t - (energy true A C t + C) ≤ (π ^ 4 / 384) * (A i ^ 4 / C ^ 3)`;
2. When `susceptibility A C * |t| ≤ C / 2`:
   `energy false A C t - (energy true A C t + C) ≤ (2 / 27) * ((susceptibility A C) ^ 4 / C ^ 3) * t ^ 4`. -/
theorem energy_diff_half_pi_bounds (i0 : Fin n) {A : Fin n → ℝ} {C t : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) (ht : |t| < π / 2) :
    (energy false A C t - (energy true A C t + C) ≤
        π ^ 4 / 384 * ((susceptibility A C) ^ 4 / C ^ 3) * t ^ 4 ∧
      ∀ i, energy false A C t - (energy true A C t + C) ≤
        π ^ 4 / 384 * (A i ^ 4 / C ^ 3)) ∧
    (susceptibility A C * |t| ≤ C / 2 →
      energy false A C t - (energy true A C t + C) ≤
        2 / 27 * ((susceptibility A C) ^ 4 / C ^ 3) * t ^ 4) := by
  obtain ⟨x_c, -, hxc⟩ := realize i0 true A C t (Or.inl rfl)
  obtain ⟨hτ_bd, hτ_ltA, hτ_ltC, -, -, -, hres_c⟩ :=
    principal_branch_on_half_pi i0 true ha hc ht x_c hxc
  have hwrap_eq := hres_c rfl
  have hbase := ((energy_diff_bounds i0 ha hc).2.2.1 t x_c hxc).1
  set τ_c := C * force true (t - ∑ i, x_c i)
  have hτ_div_lt1 : |τ_c / C| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]; exact hτ_ltC rfl
  -- Elementary bound `|arcsin u| ≤ (π / 2) * |u|` on `|u| ≤ 1` (concavity of `sin` on `[0, π / 2]`).
  have harcsin_le_pi2 : ∀ {u : ℝ}, |u| ≤ 1 → |arcsin u| ≤ (π / 2) * |u| := by
    intro u hu
    have hnonneg : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → arcsin v ≤ (π / 2) * v := by
      intro v hv0 hv1
      have hθ0 : 0 ≤ arcsin v := arcsin_nonneg.mpr hv0
      have hθ1 : arcsin v ≤ π / 2 := arcsin_le_pi_div_two v
      have hsin_ge := Real.mul_le_sin hθ0 hθ1
      rw [sin_arcsin (by linarith) hv1] at hsin_ge
      have h1 : (2 / π) * arcsin v ≤ v := hsin_ge
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg pi_pos.le two_pos.le)
      rwa [← mul_assoc, show π / 2 * (2 / π) = 1 by field_simp [pi_pos.ne'], one_mul] at h2
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg (arcsin_nonneg.mpr hu0), abs_of_nonneg hu0]
      exact hnonneg hu0 ((abs_le.mp hu).2)
    · rw [abs_of_nonpos (arcsin_nonpos.mpr hu0.le), abs_of_neg hu0, ← arcsin_neg]
      exact hnonneg (neg_nonneg.mpr hu0.le) (by linarith [(abs_le.mp hu).1])
  have hwrap_le_pi2 : |wrap (t - ∑ i, x_c i)| ≤ (π / 2) * (|τ_c| / C) := by
    rw [hwrap_eq]
    have := harcsin_le_pi2 hτ_div_lt1.le
    rwa [abs_div, abs_of_pos hc] at this
  have hpow4_eq (r : ℝ) : r ^ 4 = |r| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  refine ⟨⟨?_, fun i => ?_⟩, fun htC => ?_⟩
  · have hstep : |wrap (t - ∑ i, x_c i)| ≤ (π / 2) * (susceptibility A C * |t| / C) :=
      hwrap_le_pi2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hτ_bd hc.le) (by positivity))
    have h4 : (wrap (t - ∑ i, x_c i)) ^ 4 ≤ ((π / 2) * (susceptibility A C * |t| / C)) ^ 4 := by
      rw [hpow4_eq]; exact pow_le_pow_left₀ (abs_nonneg _) hstep 4
    refine hbase.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hc.le) (by norm_num)).trans (le_of_eq ?_))
    rw [mul_pow, div_pow, div_pow, mul_pow, ← hpow4_eq t]
    field_simp [hc.ne']; ring
  · have hstep : |wrap (t - ∑ i, x_c i)| ≤ (π / 2) * (A i / C) :=
      hwrap_le_pi2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hτ_ltA i).le hc.le) (by positivity))
    have h4 : (wrap (t - ∑ i, x_c i)) ^ 4 ≤ ((π / 2) * (A i / C)) ^ 4 := by
      rw [hpow4_eq]; exact pow_le_pow_left₀ (abs_nonneg _) hstep 4
    refine hbase.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hc.le) (by norm_num)).trans (le_of_eq ?_))
    rw [mul_pow, div_pow, div_pow]
    field_simp [hc.ne']; ring
  · have hdiv_half : |τ_c / C| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]; linarith [hτ_bd, htC]
    have hlip := abs_arcsin_sub_le_half (a := τ_c / C) (b := 0) hdiv_half (by simp)
    simp only [arcsin_zero, sub_zero] at hlip
    have hstep : |wrap (t - ∑ i, x_c i)| ≤ (2 / √3) * (susceptibility A C * |t| / C) := by
      rw [hwrap_eq]; refine hlip.trans ?_
      rw [abs_div, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hτ_bd hc.le) (by positivity)
    have h4 : (wrap (t - ∑ i, x_c i)) ^ 4 ≤ ((2 / √3) * (susceptibility A C * |t| / C)) ^ 4 := by
      rw [hpow4_eq]; exact pow_le_pow_left₀ (abs_nonneg _) hstep 4
    refine hbase.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hc.le) (by norm_num)).trans (le_of_eq ?_))
    have hrt3_4 : (√3 : ℝ) ^ 4 = 9 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_sqrt (by norm_num)]; norm_num
    rw [mul_pow, div_pow, div_pow, mul_pow, hrt3_4, ← hpow4_eq t]
    field_simp [hc.ne']; ring

/-- **Explicit finite-`t` minimizer difference bounds (`n ≥ 1`, `A_i > 0`, `C > 0`):**
Let `t` satisfy `|t| < π / 2`, `susceptibility A C * |t| ≤ C / 2`, and `∀ i, susceptibility A C * |t| ≤ A i / 2`.
For ANY global minimizers `x_q` of `V false A C t` and `x_c` of `V true A C t`:
1. Force difference: `|τ_c - τ_q| ≤ (susceptibility A C)^4 / (4 * C^3) * |t|^3`;
2. Coordinate difference (in principal lifts `wrap`):
   `∀ i, |wrap (x_c i) - wrap (x_q i)| ≤ (susceptibility A C)^4 / (2 * √3 * A i * C^3) * |t|^3`;
3. Residual difference:
   `|wrap (t - ∑ i, x_c i) - (t - ∑ i, x_q i)| ≤ (susceptibility A C)^3 * (C - susceptibility A C) / (2 * √3 * C^4) * |t|^3`. -/
theorem minimizer_diff_finite_bounds (i0 : Fin n) {A : Fin n → ℝ} {C t : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (ht : |t| < π / 2)
    (htC : susceptibility A C * |t| ≤ C / 2)
    (htA : ∀ i, susceptibility A C * |t| ≤ A i / 2)
    (x_q x_c : Fin n → ℝ)
    (hq : ∀ y, V false A C t x_q ≤ V false A C t y)
    (hc_min : ∀ y, V true A C t x_c ≤ V true A C t y) :
    let τ_q := C * force false (t - ∑ i, x_q i)
    let τ_c := C * force true (t - ∑ i, x_c i)
    let χ := susceptibility A C
    |τ_c - τ_q| ≤ χ ^ 4 / (4 * C ^ 3) * |t| ^ 3 ∧
    (∀ i, |wrap (x_c i) - wrap (x_q i)| ≤ χ ^ 4 / (2 * √3 * A i * C ^ 3) * |t| ^ 3) ∧
    |wrap (t - ∑ i, x_c i) - (t - ∑ i, x_q i)| ≤
      χ ^ 3 * (C - χ) / (2 * √3 * C ^ 4) * |t| ^ 3 := by
  dsimp only
  set τ_q := C * force false (t - ∑ i, x_q i)
  set τ_c := C * force true (t - ∑ i, x_c i)
  set χ := susceptibility A C
  have hχ_pos : 0 < χ := susceptibility_pos ha hc
  obtain ⟨hq_bd, hq_ltA, -, hq_chart, hq_wrap, hq_res, -⟩ :=
    principal_branch_on_half_pi i0 false ha hc ht x_q hq
  obtain ⟨hc_bd, hc_ltA, hc_ltC, hc_chart, hc_wrap, -, hc_res⟩ :=
    principal_branch_on_half_pi i0 true ha hc ht x_c hc_min
  -- Step 1: `|τ_c - τ_q| * χ⁻¹ ≤ |tauChart false τ_c - tauChart false τ_q| = |arcsin (τ_c / C) - τ_c / C|`.
  have hchart_diff : tauChart false A C τ_q - tauChart false A C τ_c =
      arcsin (τ_c / C) - τ_c / C := by
    have h1 : tauChart false A C τ_q = tauChart true A C τ_c := hq_chart.trans hc_chart.symm
    unfold tauChart at h1 ⊢
    simp only [Bool.false_eq_true, ite_false, ite_true] at h1 ⊢
    linarith
  have hMVT_q : χ⁻¹ * |τ_c - τ_q| ≤ |tauChart false A C τ_q - tauChart false A C τ_c| := by
    rcases eq_or_ne τ_c τ_q with heq | hne
    · simp [heq]
    · have hmin_max : ∀ u ∈ Set.Icc (min τ_c τ_q) (max τ_c τ_q), ∀ i, |u| < A i := by
        intro u hu i
        have hlo : -A i < min τ_c τ_q := lt_min (abs_lt.mp (hc_ltA i)).1 (abs_lt.mp (hq_ltA i)).1
        have hhi : max τ_c τ_q < A i := max_lt (abs_lt.mp (hc_ltA i)).2 (abs_lt.mp (hq_ltA i)).2
        exact abs_lt.mpr ⟨lt_of_lt_of_le hlo hu.1, lt_of_le_of_lt hu.2 hhi⟩
      have hlt : min τ_c τ_q < max τ_c τ_q := by
        rcases lt_or_gt_of_ne hne with h | h
        · rwa [min_eq_left h.le, max_eq_right h.le]
        · rwa [min_eq_right h.le, max_eq_left h.le]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (tauChart false A C)
        (tauChartDeriv false A C) hlt
        (fun u hu => (hasDerivAt_tauChart false ha hc (hmin_max u hu) (by intro h; cases h)).continuousAt.continuousWithinAt)
        (fun u hu => hasDerivAt_tauChart false ha hc (hmin_max u ⟨hu.1.le, hu.2.le⟩) (by intro h; cases h))
      have hder_ge := tauChartDeriv_ge_chi_inv false ha hc (hmin_max ξ ⟨hξ.1.le, hξ.2.le⟩) (by intro h; cases h)
      have hdiff_abs : |τ_c - τ_q| = max τ_c τ_q - min τ_c τ_q := by
        rcases le_total τ_c τ_q with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, min_eq_left h, max_eq_right h]
        · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h, max_eq_left h]
      have hchart_abs : |tauChart false A C τ_q - tauChart false A C τ_c| =
          |tauChart false A C (max τ_c τ_q) - tauChart false A C (min τ_c τ_q)| := by
        rcases le_total τ_c τ_q with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, abs_sub_comm]
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      rw [hdiff_abs, hchart_abs, ← hslope, abs_of_nonneg (mul_nonneg ((inv_pos.mpr hχ_pos).le.trans hder_ge) (sub_pos.mpr hlt).le)]
      exact mul_le_mul_of_nonneg_right hder_ge (sub_pos.mpr hlt).le
  have hτc_div : |τ_c / C| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]; linarith [hc_bd, htC]
  have hτ_diff : |τ_c - τ_q| ≤ χ ^ 4 / (4 * C ^ 3) * |t| ^ 3 := by
    have h1 : χ⁻¹ * |τ_c - τ_q| ≤ |τ_c / C| ^ 3 / 4 := by
      calc χ⁻¹ * |τ_c - τ_q| ≤ |tauChart false A C τ_q - tauChart false A C τ_c| := hMVT_q
        _ = |arcsin (τ_c / C) - τ_c / C| := by rw [hchart_diff]
        _ ≤ |τ_c / C| ^ 3 / 4 := abs_arcsin_sub_self_le hτc_div
    have h2 : |τ_c / C| ^ 3 ≤ (χ * |t| / C) ^ 3 := by
      rw [abs_div, abs_of_pos hc]
      exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hc.le) (div_le_div_of_nonneg_right hc_bd hc.le) 3
    have h3 : |τ_c - τ_q| ≤ χ * ((χ * |t| / C) ^ 3 / 4) := by
      have := mul_le_mul_of_nonneg_left (h1.trans (div_le_div_of_nonneg_right h2 (by norm_num))) hχ_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hχ_pos.ne', one_mul] at this
    refine h3.trans (le_of_eq ?_)
    rw [div_pow, mul_pow]; field_simp [hc.ne']
  -- Step 2: Coordinate differences `|wrap (x_c i) - wrap (x_q i)|`.
  have hcoord : ∀ i, |wrap (x_c i) - wrap (x_q i)| ≤ χ ^ 4 / (2 * √3 * A i * C ^ 3) * |t| ^ 3 := by
    intro i
    rw [hc_wrap i, hq_wrap i]
    have hci : |τ_c / A i| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (ha i), div_le_iff₀ (ha i)]; linarith [hc_bd, htA i]
    have hqi : |τ_q / A i| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (ha i), div_le_iff₀ (ha i)]; linarith [hq_bd, htA i]
    calc |arcsin (τ_c / A i) - arcsin (τ_q / A i)|
        ≤ 2 / √3 * |τ_c / A i - τ_q / A i| := abs_arcsin_sub_le_half hci hqi
      _ = 2 / √3 * (|τ_c - τ_q| / A i) := by rw [← sub_div, abs_div, abs_of_pos (ha i)]
      _ ≤ 2 / √3 * ((χ ^ 4 / (4 * C ^ 3) * |t| ^ 3) / A i) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hτ_diff (ha i).le) (by positivity)
      _ = χ ^ 4 / (2 * √3 * A i * C ^ 3) * |t| ^ 3 := by
          have hrt3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hc.ne', (ha i).ne', hrt3]; ring
  -- Step 3: Residual difference = `|∑ i, (wrap (x_q i) - wrap (x_c i))|`.
  have hres_diff : |wrap (t - ∑ i, x_c i) - (t - ∑ i, x_q i)| ≤
      χ ^ 3 * (C - χ) / (2 * √3 * C ^ 4) * |t| ^ 3 := by
    have hident : wrap (t - ∑ i, x_c i) - (t - ∑ i, x_q i) =
        ∑ i, (wrap (x_q i) - wrap (x_c i)) := by
      have h1 : (t - ∑ i, x_q i) + ∑ i, wrap (x_q i) = t := by
        rw [hq_res rfl]; simpa [tauChart, hq_wrap] using hq_chart
      have h2 : wrap (t - ∑ i, x_c i) + ∑ i, wrap (x_c i) = t := by
        rw [hc_res rfl]; simpa [tauChart, hc_wrap] using hc_chart
      rw [Finset.sum_sub_distrib]; linarith
    rw [hident]
    have hsum_A : ∑ i, (A i)⁻¹ = (C - χ) / (C * χ) := by
      have hinv : χ⁻¹ = C⁻¹ + ∑ i, (A i)⁻¹ := susceptibility_inv ha hc
      field_simp [hc.ne', hχ_pos.ne'] at hinv ⊢; linarith
    calc |∑ i, (wrap (x_q i) - wrap (x_c i))|
        ≤ ∑ i, |wrap (x_q i) - wrap (x_c i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, |wrap (x_c i) - wrap (x_q i)| := Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      _ ≤ ∑ i, χ ^ 4 / (2 * √3 * A i * C ^ 3) * |t| ^ 3 := Finset.sum_le_sum fun i _ => hcoord i
      _ = χ ^ 4 / (2 * √3 * C ^ 3) * |t| ^ 3 * ∑ i, (A i)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          have hrt3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hc.ne', (ha i).ne', hrt3]
      _ = χ ^ 3 * (C - χ) / (2 * √3 * C ^ 4) * |t| ^ 3 := by
          rw [hsum_A]
          have hrt3 : √3 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hc.ne', hχ_pos.ne', hrt3]
  exact ⟨hτ_diff, hcoord, hres_diff⟩

/-- For `n ≥ 1, A_i > 0, C > 0`: exact smooth derivative & second derivative of `energy p A C` on a
neighborhood of `0`, together with punctured `t → 0` limits `(E_c'(t) - E_q'(t)) / t^3 → -(χ^4 / (6 * C^3))`,
`(E_q(t) - (E_c(t) + C)) / t^4 → χ^4 / (24 * C^3)`, and `(E_q''(t) - E_c''(t)) / t^2 → χ^4 / (2 * C^3)`. -/
theorem near_zero_asymptotics (i0 : Fin n) {A : Fin n → ℝ} {C : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    let χ := susceptibility A C
    (∀ p : Bool, ∀ᶠ t in 𝓝 (0 : ℝ),
      let τ := deriv (energy p A C) t
      HasDerivAt (energy p A C) τ t ∧
      HasDerivAt (deriv (energy p A C)) (tauChartDeriv p A C τ)⁻¹ t) ∧
    Tendsto (fun t => (deriv (energy true A C) t - deriv (energy false A C) t) / t ^ 3)
      (𝓝[≠] 0) (𝓝 (-(χ ^ 4 / (6 * C ^ 3)))) ∧
    Tendsto (fun t => (energy false A C t - (energy true A C t + C)) / t ^ 4)
      (𝓝[≠] 0) (𝓝 (χ ^ 4 / (24 * C ^ 3))) ∧
    Tendsto (fun t => (deriv (deriv (energy false A C)) t - deriv (deriv (energy true A C)) t) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (χ ^ 4 / (2 * C ^ 3))) := by
  dsimp only
  set χ := susceptibility A C
  have hχ_pos : 0 < χ := susceptibility_pos ha hc
  -- First, for each `p : Bool`, get the smooth derivative `τ_p(t) = deriv (energy p A C) t` near `0`
  -- satisfying `tauChart p A C (τ_p t) = t`, `HasDerivAt (energy p A C) (τ_p t) t`, and
  -- `HasDerivAt τ_p (tauChartDeriv p A C (τ_p t))⁻¹ t`!
  have hsmooth : ∀ p : Bool, ∀ᶠ t in 𝓝 (0 : ℝ),
      let τ := deriv (energy p A C) t
      |τ| < C ∧ (∀ i, |τ| < A i) ∧ tauChart p A C τ = t ∧
      HasDerivAt (energy p A C) τ t ∧
      HasDerivAt (deriv (energy p A C)) (tauChartDeriv p A C τ)⁻¹ t := by
    intro p
    obtain ⟨r, r0, dr, hsc⟩ := small_chart p i0 ha hc.le
    let x := fun t j => phase p (A j) C (r t)
    have ex : energy p A C =ᶠ[𝓝 0] fun t => V p A C t (x t) := by
      filter_upwards [hsc] with t H
      exact le_antisymm (energy_le i0 p A C t (Or.inr hc.le) (x t)) (le_ciInf H.2.2)
    have sm : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, DifferentiableAt ℝ (phase p (A j) C) (r t) := by
      rw [Filter.eventually_all]
      intro j
      apply dr.continuousAt.eventually
      rw [r0]
      exact ((phase_regular p (A j) C).1.eventually (by simp)).mono fun _ hz =>
        hz.differentiableAt one_ne_zero
    have he : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (energy p A C) (C * force p (r t)) t := by
      filter_upwards [hsc, sm, eventually_eventually_nhds.mpr ex] with t H hs eq
      have d (j) : DifferentiableAt ℝ (fun u => x u j) t := (hs j).comp t H.1
      have e : t - ∑ j, x t j = r t := sub_eq_iff_eq_add.mpr H.2.1.symm
      rw [← e]
      exact (envelope p x d H.2.2).congr_of_eventuallyEq eq
    have hτ_eq : deriv (energy p A C) =ᶠ[𝓝 0] fun t => C * force p (r t) :=
      he.mono fun _ h => h.deriv
    have hτ_lim : Tendsto (deriv (energy p A C)) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun t => C * force p (r t)) (𝓝 0) (𝓝 0) := by
        have hfc : Continuous (force p) := continuous_iff_continuousAt.mpr fun z =>
          (force_deriv p z).continuousAt
        have hr_lim : Tendsto r (𝓝 0) (𝓝 0) := by simpa [r0] using dr.continuousAt.tendsto
        simpa [force_zero] using ((hfc.tendsto 0).comp hr_lim).const_mul C
      exact h1.congr' hτ_eq.symm
    have hsmall_t : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < π / 2 :=
      (continuous_abs.tendsto 0).eventually (Iio_mem_nhds (by rw [abs_zero]; positivity))
    have hsmall_C : ∀ᶠ t in 𝓝 (0 : ℝ), |deriv (energy p A C) t| < C :=
      (continuous_abs.tendsto 0 |>.comp hτ_lim).eventually (Iio_mem_nhds (by rw [abs_zero]; exact hc))
    have hsmall_A : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, |deriv (energy p A C) t| < A i := by
      rw [Filter.eventually_all]
      intro i
      exact (continuous_abs.tendsto 0 |>.comp hτ_lim).eventually (Iio_mem_nhds (by rw [abs_zero]; exact ha i))
    -- Near `0`, `tauChart p A C (deriv (energy p A C) t) = t` by `principal_branch_on_half_pi`!
    have hchart_ev : ∀ᶠ t in 𝓝 (0 : ℝ), tauChart p A C (deriv (energy p A C) t) = t := by
      filter_upwards [hsc, he, hsmall_t] with t H hdt ht_lt
      have e : t - ∑ j, x t j = r t := sub_eq_iff_eq_add.mpr H.2.1.symm
      have hpb := principal_branch_on_half_pi i0 p ha hc ht_lt (x t) H.2.2
      have hτ_val : deriv (energy p A C) t = C * force p (t - ∑ j, x t j) := by
        rw [hdt.deriv, e]
      rw [hτ_val]
      exact hpb.2.2.2.1
    filter_upwards [hsc, he, hsmall_C, hsmall_A, eventually_eventually_nhds.mpr hchart_ev,
      eventually_eventually_nhds.mpr hτ_eq] with t H hdt hltC hltA hch_loc hτ_loc
    have hτ_cont : ContinuousAt (deriv (energy p A C)) t := by
      have h1 : ContinuousAt (fun u => C * force p (r u)) t := by
        have hfc : Continuous (force p) := continuous_iff_continuousAt.mpr fun z =>
          (force_deriv p z).continuousAt
        exact ((hfc.continuousAt).comp H.1.continuousAt).const_mul C
      exact h1.congr (Filter.EventuallyEq.symm hτ_loc)
    refine ⟨hltC, hltA, hch_loc.self_of_nhds, by rwa [← hdt.deriv] at hdt, ?_⟩
    have hd_ch := hasDerivAt_tauChart p ha hc hltA (fun _ => hltC)
    have hder_pos : 0 < tauChartDeriv p A C (deriv (energy p A C) t) :=
      lt_of_lt_of_le (inv_pos.mpr hχ_pos) (tauChartDeriv_ge_chi_inv p ha hc hltA (fun _ => hltC))
    exact hd_ch.of_local_left_inverse hτ_cont hder_pos.ne' hch_loc
  -- Helper 1: `(z - sin z) / z^3 → 1 / 6` and `(arcsin u - u) / u^3 → 1 / 6` as `u → 0, u ≠ 0`.
  have hsin_cube : Tendsto (fun z : ℝ => (z - sin z) / z ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    have hbd : ∀ z : ℝ, 0 ≤ z → z ^ 3 / 6 - z ^ 5 / 120 ≤ z - sin z ∧ z - sin z ≤ z ^ 3 / 6 := by
      intro z hz
      have h1 : ∀ t, 0 ≤ t → 0 ≤ t - sin t := fun t ht =>
        nonneg_of_deriv_nonneg_Ici (by simp)
          (fun s => (hasDerivAt_id' s).sub (hasDerivAt_sin s))
          (fun s _ => sub_nonneg.mpr (cos_le_one s)) ht
      have h2 : ∀ t, 0 ≤ t → 0 ≤ t ^ 2 / 2 - 1 + cos t := fun t ht => (cos_quartic_bounds t).1
      have h3 : ∀ t, 0 ≤ t → 0 ≤ t ^ 3 / 6 - t + sin t := fun t ht =>
        nonneg_of_deriv_nonneg_Ici (f' := fun s => s ^ 2 / 2 - 1 + cos s) (by simp)
          (fun s => ((((hasDerivAt_id' s).pow 3).div_const 6).sub (hasDerivAt_id' s)).add (hasDerivAt_sin s)
            |>.congr_deriv (by norm_num; ring))
          (fun s hs => by linarith [h2 s hs]) ht
      have h4 : ∀ t, 0 ≤ t → 0 ≤ t ^ 4 / 24 - (t ^ 2 / 2 - 1 + cos t) := fun t _ => by
        linarith [(cos_quartic_bounds t).2.2]
      have h5 : ∀ t, 0 ≤ t → 0 ≤ t ^ 5 / 120 - (t ^ 3 / 6 - t + sin t) := fun t ht =>
        nonneg_of_deriv_nonneg_Ici (f' := fun s => s ^ 4 / 24 - (s ^ 2 / 2 - 1 + cos s)) (by simp)
          (fun s => ((((hasDerivAt_id' s).pow 5).div_const 120).sub
            (((((hasDerivAt_id' s).pow 3).div_const 6).sub (hasDerivAt_id' s)).add (hasDerivAt_sin s)))
            |>.congr_deriv (by norm_num; ring))
          (fun s hs => by linarith [h4 s hs]) ht
      exact ⟨by linarith [h5 z hz], by linarith [h3 z hz]⟩
    have hlo : Tendsto (fun z : ℝ => 1 / 6 - z ^ 2 / 120) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
      have hcont : Continuous (fun z : ℝ => 1 / 6 - z ^ 2 / 120) := by fun_prop
      simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ)) (hcont.tendsto 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hpos := hbd (-z) (neg_nonneg.mpr hlt.le)
        rw [sin_neg] at hpos
        have hz3 : z ^ 3 < 0 := by nlinarith [sq_pos_of_neg hlt]
        rw [le_div_iff_of_neg hz3]
        have : (1 / 6 - z ^ 2 / 120) * z ^ 3 = z ^ 3 / 6 - z ^ 5 / 120 := by ring
        have h1 : (-z) ^ 3 = -(z ^ 3) := by ring
        have h2 : (-z) ^ 5 = -(z ^ 5) := by ring
        rw [h1, h2] at hpos; linarith
      · have hpos := hbd z hgt.le
        have hz3 : 0 < z ^ 3 := by positivity
        rw [le_div_iff₀ hz3]
        linarith [show (1 / 6 - z ^ 2 / 120) * z ^ 3 = z ^ 3 / 6 - z ^ 5 / 120 by ring]
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · have hpos := hbd (-z) (neg_nonneg.mpr hlt.le)
        rw [sin_neg] at hpos
        have hz3 : z ^ 3 < 0 := by nlinarith [sq_pos_of_neg hlt]
        rw [div_le_iff_of_neg hz3]
        have h1 : (-z) ^ 3 = -(z ^ 3) := by ring
        rw [h1] at hpos; linarith
      · have hpos := hbd z hgt.le
        have hz3 : 0 < z ^ 3 := by positivity
        rw [div_le_iff₀ hz3]; linarith
  have harcsin_cube : Tendsto (fun u : ℝ => (arcsin u - u) / u ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    have harc_ne : Tendsto arcsin (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa [arcsin_zero] using tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ))
          (continuous_arcsin.tendsto 0)
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with u hu hb
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu ⊢
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
        intro h0
        have := congrArg sin h0
        rw [sin_arcsin (by linarith [(abs_lt.mp hb).1]) (by linarith [(abs_lt.mp hb).2]), sin_zero] at this
        exact hu this
    have h1 := hsin_cube.comp harc_ne
    have hsin_rat : Tendsto (fun z : ℝ => z / sin z) (𝓝[≠] 0) (𝓝 1) := by
      have h0 : Tendsto (fun z : ℝ => sin z / z) (𝓝[≠] 0) (𝓝 1) := by
        have hd := (hasDerivAt_sin 0).tendsto_slope_zero
        simpa [sin_zero, cos_zero, div_eq_inv_mul] using hd
      simpa using (h0.inv₀ one_ne_zero).congr fun z => inv_div (sin z) z
    have h2 := (hsin_rat.comp harc_ne).pow 3
    have hprod := h1.mul h2
    rw [one_pow, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with u hu hb
    simp only [Function.comp_def, Set.mem_compl_iff, Set.mem_singleton_iff] at hu ⊢
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
    have hsu : sin (arcsin u) = u := sin_arcsin (by linarith [(abs_lt.mp hb).1]) (by linarith [(abs_lt.mp hb).2])
    have harc_ne0 : arcsin u ≠ 0 := by
      intro h0; rw [h0, sin_zero] at hsu; exact hu hsu.symm
    rw [hsu]; field_simp [hu, harc_ne0]
  -- Helper 2: `τ_p(t) / t → χ` and `τ_p(t) → 0` for `p ∈ {false, true}`.
  have hτ_slope : ∀ p : Bool, Tendsto (fun t => deriv (energy p A C) t / t) (𝓝[≠] 0) (𝓝 χ) := by
    intro p
    have hrel := relaxed p i0 ha hc.le
    have hd0 : deriv (energy p A C) 0 = 0 := hrel.2.1.deriv
    have hd2 : HasDerivAt (deriv (energy p A C)) χ 0 := hrel.2.2
    have hsl := hd2.tendsto_slope_zero
    simpa [hd0, sub_zero, div_eq_inv_mul] using hsl
  have hτ_zero : ∀ p : Bool, Tendsto (deriv (energy p A C)) (𝓝[≠] 0) (𝓝 0) := by
    intro p
    have hrel := relaxed p i0 ha hc.le
    have hd0 : deriv (energy p A C) 0 = 0 := hrel.2.1.deriv
    have hlim0 : Tendsto (deriv (energy p A C)) (𝓝 0) (𝓝 0) := by
      simpa [hd0] using hrel.2.2.continuousAt.tendsto
    exact tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ)) hlim0
  -- Helper 3: `(τ_c(t) - τ_q(t)) / t^3 → -(χ^4 / (6 * C^3))`.
  have hτ_diff_lim : Tendsto (fun t => (deriv (energy true A C) t - deriv (energy false A C) t) / t ^ 3)
      (𝓝[≠] 0) (𝓝 (-(χ ^ 4 / (6 * C ^ 3)))) := by
    classical
    -- Express `τ_q(t) - τ_c(t)` via MVT on `tauChart false A C`:
    -- `arcsin(τ_c / C) - τ_c / C = tauChart false (τ_q t) - tauChart false (τ_c t) = tauChartDeriv false (ξ t) * (τ_q t - τ_c t)`.
    have hτc_div_ne : Tendsto (fun t => deriv (energy true A C) t / C) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [zero_div] using (hτ_zero true).div_const C, ?_⟩
      filter_upwards [self_mem_nhdsWithin, (hτ_slope true).eventually (Ioi_mem_nhds (by linarith : χ / 2 < χ))] with t ht hgt
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      have hne0 : deriv (energy true A C) t ≠ 0 := by
        intro h0; rw [h0, zero_div] at hgt; linarith
      exact div_ne_zero hne0 hc.ne'
    have hnum_lim : Tendsto (fun t =>
        (arcsin (deriv (energy true A C) t / C) - deriv (energy true A C) t / C) / t ^ 3)
        (𝓝[≠] 0) (𝓝 (χ ^ 3 / (6 * C ^ 3))) := by
      have h1 := harcsin_cube.comp hτc_div_ne
      have h2 := ((hτ_slope true).div_const C).pow 3
      have hprod := h1.mul h2
      have hval : 1 / 6 * (χ / C) ^ 3 = χ ^ 3 / (6 * C ^ 3) := by rw [div_pow]; ring
      rw [hval] at hprod
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hτc_div_ne.eventually self_mem_nhdsWithin] with t ht hτne
      simp only [Function.comp_def, Set.mem_compl_iff, Set.mem_singleton_iff] at ht hτne ⊢
      have hτ0 : deriv (energy true A C) t ≠ 0 := fun h0 => hτne (by rw [h0, zero_div])
      field_simp [ht, hτ0, hc.ne']
    -- For every `t` near `0`, pick `ξ(t)` between `τ_c(t)` and `τ_q(t)` by MVT!
    have hMVT_ev : ∀ᶠ t in 𝓝[≠] 0, ∃ ξ : ℝ,
        (∀ i, |ξ| < A i) ∧
        |ξ| ≤ max |deriv (energy true A C) t| |deriv (energy false A C) t| ∧
        tauChartDeriv false A C ξ * (deriv (energy false A C) t - deriv (energy true A C) t) =
          arcsin (deriv (energy true A C) t / C) - deriv (energy true A C) t / C := by
      filter_upwards [nhdsWithin_le_nhds (hsmooth false), nhdsWithin_le_nhds (hsmooth true)] with t hq hcc
      set τq := deriv (energy false A C) t
      set τc := deriv (energy true A C) t
      have hdiff_ch : tauChart false A C τq - tauChart false A C τc = arcsin (τc / C) - τc / C := by
        have h1 : tauChart false A C τq = tauChart true A C τc := hq.2.2.1.trans hcc.2.2.1.symm
        unfold tauChart at h1 ⊢
        simp only [Bool.false_eq_true, ite_false, ite_true] at h1 ⊢
        linarith
      rcases eq_or_ne τc τq with heq | hne
      · refine ⟨τc, hcc.2.1, le_max_left _ _, ?_⟩
        rw [← heq, sub_self, mul_zero, ← hdiff_ch, heq, sub_self]
      · have hmin_max : ∀ u ∈ Set.Icc (min τc τq) (max τc τq), ∀ i, |u| < A i := by
          intro u hu i
          exact abs_lt.mpr ⟨lt_of_lt_of_le (lt_min (abs_lt.mp (hcc.2.1 i)).1 (abs_lt.mp (hq.2.1 i)).1) hu.1,
            lt_of_le_of_lt hu.2 (max_lt (abs_lt.mp (hcc.2.1 i)).2 (abs_lt.mp (hq.2.1 i)).2)⟩
        have hlt : min τc τq < max τc τq := by
          rcases lt_or_gt_of_ne hne with h | h
          · rwa [min_eq_left h.le, max_eq_right h.le]
          · rwa [min_eq_right h.le, max_eq_left h.le]
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (tauChart false A C)
          (tauChartDeriv false A C) hlt
          (fun u hu => (hasDerivAt_tauChart false ha hc (hmin_max u hu) (by intro h; cases h)).continuousAt.continuousWithinAt)
          (fun u hu => hasDerivAt_tauChart false ha hc (hmin_max u ⟨hu.1.le, hu.2.le⟩) (by intro h; cases h))
        refine ⟨ξ, hmin_max ξ ⟨hξ.1.le, hξ.2.le⟩, ?_, ?_⟩
        · have hlo : -max |τc| |τq| ≤ min τc τq :=
            le_min (by linarith [neg_abs_le τc, le_max_left |τc| |τq|])
              (by linarith [neg_abs_le τq, le_max_right |τc| |τq|])
          have hhi : max τc τq ≤ max |τc| |τq| :=
            max_le (le_trans (le_abs_self τc) (le_max_left |τc| |τq|))
              (le_trans (le_abs_self τq) (le_max_right |τc| |τq|))
          exact abs_le.mpr ⟨le_trans hlo hξ.1.le, le_trans hξ.2.le hhi⟩
        · rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
          rcases lt_or_gt_of_ne hne with h | h
          · rw [min_eq_left h.le, max_eq_right h.le] at hslope
            linarith
          · rw [min_eq_right h.le, max_eq_left h.le] at hslope
            linarith
    -- Define `ξFun t` via `Classical.choose` on the eventually-valid set, `0` outside.
    let ξFun : ℝ → ℝ := fun t =>
      if h : ∃ ξ : ℝ, (∀ i, |ξ| < A i) ∧
        |ξ| ≤ max |deriv (energy true A C) t| |deriv (energy false A C) t| ∧
        tauChartDeriv false A C ξ * (deriv (energy false A C) t - deriv (energy true A C) t) =
          arcsin (deriv (energy true A C) t / C) - deriv (energy true A C) t / C
      then Classical.choose h else 0
    have hξ_lim : Tendsto ξFun (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmax0 : Tendsto (fun t => max |deriv (energy true A C) t| |deriv (energy false A C) t|)
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((hτ_zero true).abs).max ((hτ_zero false).abs)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax0
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [hMVT_ev] with t ht
      have hξ_val : ξFun t = Classical.choose ht := by
        dsimp only [ξFun]; split_ifs; rfl
      rw [Real.norm_eq_abs, hξ_val]
      exact (Classical.choose_spec ht).2.1
    have hder_lim : Tendsto (fun t => tauChartDeriv false A C (ξFun t)) (𝓝[≠] 0) (𝓝 χ⁻¹) := by
      have hcont : ContinuousAt (tauChartDeriv false A C) 0 := by
        have hsum_cont : ContinuousAt (fun τ => ∑ i : Fin n, (√(A i ^ 2 - τ ^ 2))⁻¹) 0 :=
          continuousAt_sum_finset Finset.univ fun i _ =>
            (Continuous.continuousAt (by fun_prop)).inv₀
              (by rw [zero_pow two_ne_zero, sub_zero, sqrt_sq (ha i).le]; exact (ha i).ne')
        have heq : tauChartDeriv false A C = fun τ => C⁻¹ + ∑ i : Fin n, (√(A i ^ 2 - τ ^ 2))⁻¹ := by
          ext τ; simp only [tauChartDeriv, Bool.false_eq_true, ite_false]
        rw [heq]
        exact continuousAt_const.add hsum_cont
      have hval0 : tauChartDeriv false A C 0 = χ⁻¹ := by
        rw [susceptibility_inv ha hc]; unfold tauChartDeriv
        simp only [Bool.false_eq_true, ite_false, zero_pow two_ne_zero, sub_zero]
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [sqrt_sq (ha i).le]
      rw [← hval0]
      exact hcont.tendsto.comp hξ_lim
    have hq_lim := (hnum_lim.div hder_lim (inv_pos.mpr hχ_pos).ne').neg
    have hval : -(χ ^ 3 / (6 * C ^ 3) / χ⁻¹) = -(χ ^ 4 / (6 * C ^ 3)) := by
      field_simp [hc.ne', hχ_pos.ne']
    rw [hval] at hq_lim
    refine hq_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hMVT_ev] with t ht hmv
    simp only [Pi.div_apply, Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
    have hspec := Classical.choose_spec hmv
    have hξ_eq : ξFun t = Classical.choose hmv := by
      dsimp only [ξFun]; split_ifs; rfl
    rw [hξ_eq]
    have hder_pos : 0 < tauChartDeriv false A C (Classical.choose hmv) :=
      lt_of_lt_of_le (inv_pos.mpr hχ_pos)
        (tauChartDeriv_ge_chi_inv false ha hc hspec.1 (by intro h; cases h))
    have hspec_eq : arcsin (deriv (energy true A C) t / C) - deriv (energy true A C) t / C =
        tauChartDeriv false A C (Classical.choose hmv) *
          (deriv (energy false A C) t - deriv (energy true A C) t) := hspec.2.2.symm
    generalize Classical.choose hmv = c at hder_pos hspec_eq ⊢
    rw [hspec_eq]
    field_simp [ht, hder_pos.ne']; ring
  -- Helper 4: `(E_q(t) - (E_c(t) + C)) / t^4 → χ^4 / (24 * C^3)` via Cauchy MVT!
  have hE_diff_lim : Tendsto (fun t => (energy false A C t - (energy true A C t + C)) / t ^ 4)
      (𝓝[≠] 0) (𝓝 (χ ^ 4 / (24 * C ^ 3))) := by
    let g : ℝ → ℝ := fun t => energy false A C t - (energy true A C t + C)
    have hg0 : g 0 = 0 := by
      dsimp [g]
      have h0q : energy false A C 0 = -∑ i, A i := by
        apply le_antisymm
        · simpa [V, term] using energy_le i0 false A C 0 (Or.inr hc.le) 0
        · refine le_ciInf fun x => ?_
          unfold V term; simp only [Bool.false_eq_true, ite_false]
          have h1 : ∑ i, A i * cos (x i) ≤ ∑ i, A i :=
            Finset.sum_le_sum fun i _ => by nlinarith [ha i, cos_le_one (x i)]
          have h2 : 0 ≤ C * ((0 - ∑ i, x i) ^ 2 / 2) := by positivity
          linarith
      have h0c : energy true A C 0 = -∑ i, A i - C := by
        apply le_antisymm
        · have := energy_le i0 true A C 0 (Or.inl rfl) 0
          simp only [V, Pi.zero_apply, cos_zero, mul_one, Finset.sum_const_zero, sub_zero, term, ite_true] at this
          linarith
        · refine le_ciInf fun x => ?_
          unfold V term; simp only [ite_true]
          have h1 : ∑ i, A i * cos (x i) ≤ ∑ i, A i :=
            Finset.sum_le_sum fun i _ => by nlinarith [ha i, cos_le_one (x i)]
          have h2 : -C ≤ C * (-cos (0 - ∑ i, x i)) := by nlinarith [hc, cos_le_one (0 - ∑ i, x i)]
          linarith
      linarith
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp ((hsmooth false).and (hsmooth true))
    have hg_deriv : ∀ u, |u| < δ → HasDerivAt g (deriv (energy false A C) u - deriv (energy true A C) u) u := by
      intro u hu
      have h := hδ (by simpa [Real.dist_eq] using hu)
      exact h.1.2.2.2.1.sub (h.2.2.2.2.1.add_const C)
    -- Apply Cauchy MVT on `[0, t]` or `[t, 0]` to `g` and `u ↦ u^4`!
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hτ_pos_lim : Tendsto (fun u => (deriv (energy false A C) u - deriv (energy true A C) u) / (4 * u ^ 3))
        (𝓝[≠] 0) (𝓝 (χ ^ 4 / (24 * C ^ 3))) := by
      have h1 := (hτ_diff_lim.neg).div_const 4
      have hval : -(-(χ ^ 4 / (6 * C ^ 3))) / 4 = χ ^ 4 / (24 * C ^ 3) := by ring
      rw [hval] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
      field_simp [hu]; ring
    obtain ⟨δ1, hδ1pos, hδ1⟩ := Metric.tendsto_nhdsWithin_nhds.mp hτ_pos_lim ε hε
    refine ⟨min δ δ1, lt_min hδpos hδ1pos, fun t ht_ne ht_lt => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
    rw [Real.dist_eq, sub_zero] at ht_lt
    have ht_lt_δ : |t| < δ := lt_of_lt_of_le ht_lt (min_le_left _ _)
    have ht_lt_δ1 : |t| < δ1 := lt_of_lt_of_le ht_lt (min_le_right _ _)
    -- Apply Cauchy MVT on `[min 0 t, max 0 t]`.
    have hlt_end : min 0 t < max 0 t := by
      rcases lt_or_gt_of_ne ht_ne with h | h
      · rwa [min_eq_right h.le, max_eq_left h.le]
      · rwa [min_eq_left h.le, max_eq_right h.le]
    have hmem_δ : ∀ u ∈ Set.Icc (min 0 t) (max 0 t), |u| < δ := by
      intro u hu
      rcases lt_or_gt_of_ne ht_ne with h | h
      · rw [min_eq_right h.le, max_eq_left h.le] at hu
        have hta := abs_of_neg h
        rw [abs_of_nonpos hu.2]; linarith [hu.1, ht_lt_δ, hta]
      · rw [min_eq_left h.le, max_eq_right h.le] at hu
        have hta := abs_of_pos h
        rw [abs_of_nonneg hu.1]; linarith [hu.2, ht_lt_δ, hta]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (fun u : ℝ => u ^ 4) (fun u : ℝ => 4 * u ^ 3) hlt_end
      (by fun_prop)
      (fun u _ => ((hasDerivAt_id' u).pow 4).congr_deriv (by norm_num))
      g (fun u => deriv (energy false A C) u - deriv (energy true A C) u)
      (fun u hu => (hg_deriv u (hmem_δ u hu)).continuousAt.continuousWithinAt)
      (fun u hu => hg_deriv u (hmem_δ u ⟨hu.1.le, hu.2.le⟩))
    have hc_ne : c ≠ 0 := by
      rcases lt_or_gt_of_ne ht_ne with h | h
      · rw [min_eq_right h.le, max_eq_left h.le] at hc_mem; exact hc_mem.2.ne
      · rw [min_eq_left h.le, max_eq_right h.le] at hc_mem; exact hc_mem.1.ne'
    have hc_lt_δ1 : |c| < δ1 := by
      rcases lt_or_gt_of_ne ht_ne with h | h
      · rw [min_eq_right h.le, max_eq_left h.le] at hc_mem
        have hta := abs_of_neg h
        rw [abs_of_neg hc_mem.2]; linarith [hc_mem.1, ht_lt_δ1, hta]
      · rw [min_eq_left h.le, max_eq_right h.le] at hc_mem
        have hta := abs_of_pos h
        rw [abs_of_pos hc_mem.1]; linarith [hc_mem.2, ht_lt_δ1, hta]
    have hratio : g t / t ^ 4 = (deriv (energy false A C) c - deriv (energy true A C) c) / (4 * c ^ 3) := by
      have hc3 : 4 * c ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hc_ne)
      have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht_ne
      rcases lt_or_gt_of_ne ht_ne with h | h
      · rw [min_eq_right h.le, max_eq_left h.le, hg0, zero_pow (by norm_num : 4 ≠ 0), zero_sub, zero_sub] at hc_eq
        field_simp [hc3, ht4]; linarith
      · rw [min_eq_left h.le, max_eq_right h.le, hg0, zero_pow (by norm_num : 4 ≠ 0), sub_zero, sub_zero] at hc_eq
        field_simp [hc3, ht4]; linarith
    change dist (g t / t ^ 4) (χ ^ 4 / (24 * C ^ 3)) < ε
    rw [hratio]
    exact hδ1 (Set.mem_compl_singleton_iff.mpr hc_ne) (by rw [Real.dist_eq, sub_zero]; exact hc_lt_δ1)
  -- Helper 5: `(E_q''(t) - E_c''(t)) / t^2 → χ^4 / (2 * C^3)`.
  have hE2_diff_lim : Tendsto (fun t =>
      (deriv (deriv (energy false A C)) t - deriv (deriv (energy true A C)) t) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (χ ^ 4 / (2 * C ^ 3))) := by
    have hT_lim : ∀ p : Bool, Tendsto (fun t => tauChartDeriv p A C (deriv (energy p A C) t))
        (𝓝[≠] 0) (𝓝 χ⁻¹) := by
      intro p
      have hcont : ContinuousAt (tauChartDeriv p A C) 0 := by
        unfold tauChartDeriv
        have hsum : ContinuousAt (fun τ => ∑ i, (√(A i ^ 2 - τ ^ 2))⁻¹) 0 :=
          continuousAt_sum_finset Finset.univ fun i _ =>
            (Continuous.continuousAt (by fun_prop)).inv₀ (by rw [zero_pow two_ne_zero, sub_zero, sqrt_sq (ha i).le]; exact (ha i).ne')
        cases p
        · simp only [Bool.false_eq_true, ite_false]; exact continuousAt_const.add hsum
        · simp only [ite_true]
          have hC0 : ContinuousAt (fun τ => (√(C ^ 2 - τ ^ 2))⁻¹) 0 :=
            (Continuous.continuousAt (by fun_prop)).inv₀ (by rw [zero_pow two_ne_zero, sub_zero, sqrt_sq hc.le]; exact hc.ne')
          exact hC0.add hsum
      have hval0 : tauChartDeriv p A C 0 = χ⁻¹ := by
        rw [susceptibility_inv ha hc]; unfold tauChartDeriv
        have hsum : ∑ i, (√(A i ^ 2))⁻¹ = ∑ i, (A i)⁻¹ :=
          Finset.sum_congr rfl fun i _ => by rw [sqrt_sq (ha i).le]
        cases p
        · simp only [Bool.false_eq_true, ite_false, zero_pow two_ne_zero, sub_zero, hsum]
        · simp only [ite_true, zero_pow two_ne_zero, sub_zero, sqrt_sq hc.le, hsum]
      rw [← hval0]
      exact hcont.tendsto.comp (hτ_zero p)
    have hCterm : Tendsto (fun t =>
        ((√(C ^ 2 - deriv (energy true A C) t ^ 2))⁻¹ - C⁻¹) / t ^ 2)
        (𝓝[≠] 0) (𝓝 (χ ^ 2 / (2 * C ^ 3))) := by
      have hsq_lim : Tendsto (fun t => √(C ^ 2 - deriv (energy true A C) t ^ 2)) (𝓝[≠] 0) (𝓝 C) := by
        have h1 : Tendsto (fun t => C ^ 2 - deriv (energy true A C) t ^ 2) (𝓝[≠] 0) (𝓝 (C ^ 2)) := by
          simpa using tendsto_const_nhds.sub ((hτ_zero true).pow 2)
        have h2 := (continuous_sqrt.tendsto (C ^ 2)).comp h1
        rw [sqrt_sq hc.le] at h2
        exact h2
      have hden_lim : Tendsto (fun t =>
          C * √(C ^ 2 - deriv (energy true A C) t ^ 2) * (C + √(C ^ 2 - deriv (energy true A C) t ^ 2)))
          (𝓝[≠] 0) (𝓝 (C * C * (C + C))) :=
        ((tendsto_const_nhds.mul hsq_lim).mul (tendsto_const_nhds.add hsq_lim))
      have hq := ((hτ_slope true).pow 2).div hden_lim (by positivity)
      have hval : χ ^ 2 / (C * C * (C + C)) = χ ^ 2 / (2 * C ^ 3) := by ring
      rw [hval] at hq
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hsmooth true)] with t ht hcc
      simp only [Pi.div_apply, Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      have hpos : 0 < C ^ 2 - deriv (energy true A C) t ^ 2 := by
        nlinarith [sq_abs (deriv (energy true A C) t),
          sq_lt_sq.mpr (show |deriv (energy true A C) t| < |C| by rw [abs_of_pos hc]; exact hcc.1)]
      have hrt_pos : 0 < √(C ^ 2 - deriv (energy true A C) t ^ 2) := sqrt_pos.mpr hpos
      have hsq_rt : √(C ^ 2 - deriv (energy true A C) t ^ 2) ^ 2 = C ^ 2 - deriv (energy true A C) t ^ 2 :=
        sq_sqrt hpos.le
      have hdiff_id : (√(C ^ 2 - deriv (energy true A C) t ^ 2))⁻¹ - C⁻¹ =
          deriv (energy true A C) t ^ 2 /
            (C * √(C ^ 2 - deriv (energy true A C) t ^ 2) * (C + √(C ^ 2 - deriv (energy true A C) t ^ 2))) := by
        field_simp [hc.ne', hrt_pos.ne', (show C + √(C ^ 2 - deriv (energy true A C) t ^ 2) ≠ 0 by positivity)]
        nlinarith [hsq_rt]
      rw [hdiff_id, div_pow]; field_simp [ht, hc.ne', hrt_pos.ne',
        (show C + √(C ^ 2 - deriv (energy true A C) t ^ 2) ≠ 0 by positivity)]
    have hAterm : ∀ i : Fin n, Tendsto (fun t =>
        ((√(A i ^ 2 - deriv (energy true A C) t ^ 2))⁻¹ -
         (√(A i ^ 2 - deriv (energy false A C) t ^ 2))⁻¹) / t ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      intro i
      have hrt : ∀ p : Bool, Tendsto (fun t => √(A i ^ 2 - deriv (energy p A C) t ^ 2))
          (𝓝[≠] 0) (𝓝 (A i)) := fun p => by
        have h1 : Tendsto (fun t => A i ^ 2 - deriv (energy p A C) t ^ 2) (𝓝[≠] 0) (𝓝 (A i ^ 2)) := by
          simpa using tendsto_const_nhds.sub ((hτ_zero p).pow 2)
        have h2 := (continuous_sqrt.tendsto (A i ^ 2)).comp h1
        rw [sqrt_sq (ha i).le] at h2
        exact h2
      have hdiff_t2 : Tendsto (fun t => (deriv (energy true A C) t - deriv (energy false A C) t) / t ^ 2)
          (𝓝[≠] 0) (𝓝 0) := by
        have hmul := hτ_diff_lim.mul (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ))
          (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)))
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, id_eq] at ht ⊢
        field_simp [ht]
      have hnum := hdiff_t2.mul ((hτ_zero true).add (hτ_zero false))
      have hden := ((hrt true).mul (hrt false)).mul ((hrt true).add (hrt false))
      have hq := hnum.div hden (by have := ha i; positivity)
      simp only [add_zero, mul_zero, zero_div] at hq
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hsmooth true),
        nhdsWithin_le_nhds (hsmooth false)] with t ht hcc hqq
      simp only [Pi.div_apply, Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      have hpos1 : 0 < A i ^ 2 - deriv (energy true A C) t ^ 2 := by
        nlinarith [sq_abs (deriv (energy true A C) t),
          sq_lt_sq.mpr (show |deriv (energy true A C) t| < |A i| by rw [abs_of_pos (ha i)]; exact hcc.2.1 i)]
      have hpos2 : 0 < A i ^ 2 - deriv (energy false A C) t ^ 2 := by
        nlinarith [sq_abs (deriv (energy false A C) t),
          sq_lt_sq.mpr (show |deriv (energy false A C) t| < |A i| by rw [abs_of_pos (ha i)]; exact hqq.2.1 i)]
      have hr1 := sqrt_pos.mpr hpos1
      have hr2 := sqrt_pos.mpr hpos2
      have hsq1 := sq_sqrt hpos1.le
      have hsq2 := sq_sqrt hpos2.le
      have hsum_pos : 0 < √(A i ^ 2 - deriv (energy true A C) t ^ 2) +
          √(A i ^ 2 - deriv (energy false A C) t ^ 2) := add_pos hr1 hr2
      field_simp [ht, hr1.ne', hr2.ne', hsum_pos.ne']
      nlinarith [hsq1, hsq2]
    have hnum_total : Tendsto (fun t =>
        (tauChartDeriv true A C (deriv (energy true A C) t) -
         tauChartDeriv false A C (deriv (energy false A C) t)) / t ^ 2)
        (𝓝[≠] 0) (𝓝 (χ ^ 2 / (2 * C ^ 3))) := by
      have hsumA : Tendsto (fun t => ∑ i,
          ((√(A i ^ 2 - deriv (energy true A C) t ^ 2))⁻¹ -
           (√(A i ^ 2 - deriv (energy false A C) t ^ 2))⁻¹) / t ^ 2)
          (𝓝[≠] 0) (𝓝 0) := by
        simpa using tendsto_sum_finset Finset.univ fun i _ => hAterm i
      have hadd := hCterm.add hsumA
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards with t
      unfold tauChartDeriv; simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← add_div]; ring
    have hq := hnum_total.div ((hT_lim false).mul (hT_lim true)) (by positivity)
    have hval : χ ^ 2 / (2 * C ^ 3) / (χ⁻¹ * χ⁻¹) = χ ^ 4 / (2 * C ^ 3) := by
      field_simp [hc.ne', hχ_pos.ne']
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hsmooth false),
      nhdsWithin_le_nhds (hsmooth true)] with t ht hqq hcc
    simp only [Pi.div_apply, Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
    rw [hqq.2.2.2.2.deriv, hcc.2.2.2.2.deriv]
    have hpq : 0 < tauChartDeriv false A C (deriv (energy false A C) t) :=
      lt_of_lt_of_le (inv_pos.mpr hχ_pos) (tauChartDeriv_ge_chi_inv false ha hc hqq.2.1 (by intro h; cases h))
    have hpc : 0 < tauChartDeriv true A C (deriv (energy true A C) t) :=
      lt_of_lt_of_le (inv_pos.mpr hχ_pos) (tauChartDeriv_ge_chi_inv true ha hc hcc.2.1 (fun _ => hcc.1))
    field_simp [ht, hpq.ne', hpc.ne']
  exact ⟨fun p => (hsmooth p).mono fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩,
    hτ_diff_lim, hE_diff_lim, hE2_diff_lim⟩

/-! ### Exact second derivatives at `t = π` strictly below threshold (`A_j < 2χ` and `C < 2χ`) -/

/-- **Exact second derivative at `t = π` strictly below the `A`-threshold (`A j < 2 * χ`):**
For ALL `n ≥ 1`, `A_i > 0`, `C > 0`, `p ∈ {false, true}`, and `j : Fin n` with
`A j < 2 * susceptibility A C`, BOTH `energy false A C` and `energy true A C` are twice
differentiable at `π` with identical negative second derivative
`E_p''(π) = -(A j * χ / (2 * χ - A j))`. -/
theorem energy_second_deriv_at_pi_light_A (p : Bool) {A : Fin n → ℝ} {C : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) (j : Fin n) (hj : A j < 2 * susceptibility A C) :
    (∀ᶠ t in 𝓝 π, DifferentiableAt ℝ (energy p A C) t) ∧
    HasDerivAt (energy p A C) 0 π ∧
    HasDerivAt (deriv (energy p A C))
      (-(A j * susceptibility A C / (2 * susceptibility A C - A j))) π := by
  let S := Finset.univ.erase j
  have hχ := susceptibility_pos ha hc
  have hinv := susceptibility_inv ha hc
  have hthr : A j * (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) < 1 := by
    have hsum : C⁻¹ + ∑ i, (A i)⁻¹ = (A j)⁻¹ + (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
    have h2 : A j * (susceptibility A C)⁻¹ < 2 := by
      have := mul_lt_mul_of_pos_right hj (inv_pos.mpr hχ)
      rwa [mul_assoc, mul_inv_cancel₀ hχ.ne', mul_one] at this
    rw [hinv, hsum, mul_add, mul_inv_cancel₀ (ha j).ne'] at h2
    linarith
  -- Step 1: Compactness + uniqueness at `π` forces global minimizers near `π` to converge to `π • axis j` (mod `2π`)!
  let m0 := 1 - A j * (C⁻¹ + ∑ i ∈ S, (A i)⁻¹)
  have hm0_pos : 0 < m0 := sub_pos.mpr hthr
  -- Prove `x(t)` can be chosen so `x t i → 0` for `i ≠ j`, `x t j → π`, and `t - ∑ x t → 0`!
  have hloc_min : ∃ x : ℝ → Fin n → ℝ,
      (∀ i, i ≠ j → Tendsto (fun t => x t i) (𝓝 π) (𝓝 0)) ∧
      Tendsto (fun t => x t j) (𝓝 π) (𝓝 π) ∧
      ∀ᶠ t in 𝓝 π, ∀ y, V p A C t (x t) ≤ V p A C t y := by
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice fun t => compact_minimizer j p A hc.le t
    have hy_box (t : ℝ) := (hy t).1
    have hy_res (t : ℝ) := (hy t).2.1
    have hy_eq (t : ℝ) := (hy t).2.2.1
    have hy_min (t : ℝ) := (hy t).2.2.2
    -- Show every coordinate `wrap (y t i) → 0` (`i ≠ j`), `wrap (t - ∑ y t) → 0`, and `wrap (y t j - π) → 0`!
    -- From `V p A C t (y t) ≤ V p A C t (π • axis j)` and `V p A C π (y t) - V p A C π (π • axis j) ≥ 2 * m0 * (C * α0_c^2 + ∑_{S} A_i sin^2(α_i))`!
    have hV_gap : ∀ z : Fin n → ℝ,
        2 * m0 * (C * (if p then sin ((π - ∑ i, z i) / 2) ^ 2 else ((π - ∑ i, z i) / 2) ^ 2) +
          ∑ i ∈ S, A i * sin (z i / 2) ^ 2) ≤
        V p A C π z - V p A C π (π • axis j) := by
      intro z
      let α0 := (π - ∑ i, z i) / 2
      let α : Fin n → ℝ := fun i => z i / 2
      have hsum_α : α j = π / 2 - (α0 + ∑ i ∈ S, α i) := by
        dsimp [α, α0, S]
        rw [← Finset.sum_div, ← Finset.add_sum_erase _ z (Finset.mem_univ j)]; ring
      let q0 := if p then sin α0 ^ 2 else α0 ^ 2
      have hident : V p A C π z - V p A C π (π • axis j) =
          2 * (C * q0 + (∑ i ∈ S, A i * sin (α i) ^ 2) - A j * sin (α0 + ∑ i ∈ S, α i) ^ 2) := by
        have hxj : 1 + cos (z j) = 2 * sin (α0 + ∑ i ∈ S, α i) ^ 2 := by
          rw [show z j = 2 * α j by dsimp [α]; ring, one_add_cos_two_mul, hsum_α, cos_pi_div_two_sub]
        have hxi : ∑ i ∈ S, A i - ∑ i ∈ S, A i * cos (z i) = 2 * ∑ i ∈ S, A i * sin (α i) ^ 2 := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := one_sub_cos_two_mul (α i)
          rw [show 2 * α i = z i by dsimp [α]; ring] at this
          calc A i - A i * cos (z i) = A i * (1 - cos (z i)) := by ring
            _ = A i * (2 * sin (α i) ^ 2) := by rw [this]
            _ = 2 * (A i * sin (α i) ^ 2) := by ring
        cases p
        · rw [V_false_vertex]; unfold V term; simp only [Bool.false_eq_true, ite_false, q0]
          rw [← Finset.add_sum_erase _ (fun i => A i * cos (z i)) (Finset.mem_univ j),
            ← Finset.add_sum_erase _ A (Finset.mem_univ j)]
          have hα0 : (π - ∑ i, z i) ^ 2 / 2 = 2 * α0 ^ 2 := by dsimp [α0]; ring
          rw [hα0]
          dsimp only [S] at hxj hxi ⊢
          rw [show -(A j * cos (z j) + ∑ x ∈ Finset.univ.erase j, A x * cos (z x)) + C * (2 * α0 ^ 2) -
              (2 * A j - (A j + ∑ x ∈ Finset.univ.erase j, A x)) =
              -(A j * (1 + cos (z j))) + (∑ x ∈ Finset.univ.erase j, A x - ∑ x ∈ Finset.univ.erase j, A x * cos (z x)) +
              2 * (C * α0 ^ 2) by ring, hxj, hxi]
          ring
        · rw [V_true_vertex]; unfold V term; simp only [ite_true, q0]
          rw [← Finset.add_sum_erase _ (fun i => A i * cos (z i)) (Finset.mem_univ j),
            ← Finset.add_sum_erase _ A (Finset.mem_univ j)]
          have hα0 : 1 - cos (π - ∑ i, z i) = 2 * sin α0 ^ 2 := by
            have := one_sub_cos_two_mul α0; rwa [show 2 * α0 = π - ∑ i, z i by dsimp [α0]; ring] at this
          dsimp only [S] at hxj hxi ⊢
          rw [show -(A j * cos (z j) + ∑ x ∈ Finset.univ.erase j, A x * cos (z x)) + C * -cos (π - ∑ i, z i) -
              (2 * A j - (A j + ∑ x ∈ Finset.univ.erase j, A x) - C) =
              -(A j * (1 + cos (z j))) + (∑ x ∈ Finset.univ.erase j, A x - ∑ x ∈ Finset.univ.erase j, A x * cos (z x)) +
              C * (1 - cos (π - ∑ i, z i)) by ring, hxj, hxi, hα0]
          ring
      -- `sin (α0 + ∑_S α_i)^2 ≤ (C⁻¹ + ∑_S A_i⁻¹) * (C * q0 + ∑_S A_i sin(α_i)^2)`
      have hsin_le : |sin (α0 + ∑ i ∈ S, α i)| ≤ (if p then |sin α0| else |α0|) + ∑ i ∈ S, |sin (α i)| := by
        rw [sin_add]
        have h1 : |sin α0 * cos (∑ i ∈ S, α i) + cos α0 * sin (∑ i ∈ S, α i)| ≤
            |sin α0| * |cos (∑ i ∈ S, α i)| + |cos α0| * |sin (∑ i ∈ S, α i)| := by
          simpa only [abs_mul] using
            abs_add_le (sin α0 * cos (∑ i ∈ S, α i)) (cos α0 * sin (∑ i ∈ S, α i))
        have h2 : |sin α0| * |cos (∑ i ∈ S, α i)| ≤ |sin α0| := by
          simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
        have h3 : |cos α0| * |sin (∑ i ∈ S, α i)| ≤ |sin (∑ i ∈ S, α i)| := by
          simpa using mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
        have h4 : |sin α0| ≤ (if p then |sin α0| else |α0|) := by
          cases p <;> simp [Real.abs_sin_le_abs]
        linarith [abs_sin_sum_le S α]
      have hCS : ((if p then |sin α0| else |α0|) + ∑ i ∈ S, |sin (α i)|) ^ 2 ≤
          (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) * (C * q0 + ∑ i ∈ S, A i * sin (α i) ^ 2) := by
        let w : Option (Fin n) → ℝ := fun o => o.elim C A
        let u : Option (Fin n) → ℝ := fun o => o.elim (if p then |sin α0| else |α0|) (fun i => |sin (α i)|)
        let T : Finset (Option (Fin n)) := insert none (S.image some)
        have hnone : none ∉ S.image some := by simp
        have hcs := weighted_sq_sum_le T w u fun k hk => by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hc
          · rcases Finset.mem_image.mp hk' with ⟨i, _, rfl⟩; exact ha i
        have hu_sum : ∑ k ∈ T, u k = (if p then |sin α0| else |α0|) + ∑ i ∈ S, |sin (α i)| := by
          rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]; rfl
        have hw_sum : ∑ k ∈ T, (w k)⁻¹ = C⁻¹ + ∑ i ∈ S, (A i)⁻¹ := by
          rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]; rfl
        have hwu_sum : ∑ k ∈ T, w k * u k ^ 2 = C * q0 + ∑ i ∈ S, A i * sin (α i) ^ 2 := by
          rw [Finset.sum_insert hnone, Finset.sum_image (by intro a _ b _ h; exact Option.some.inj h)]
          simp only [w, u, Option.elim_none, Option.elim_some, sq_abs, q0]
          cases p <;> simp [sq_abs]
        rwa [hu_sum, hw_sum, hwu_sum] at hcs
      have hsq_le : sin (α0 + ∑ i ∈ S, α i) ^ 2 ≤
          ((if p then |sin α0| else |α0|) + ∑ i ∈ S, |sin (α i)|) ^ 2 := by
        rw [← sq_abs (sin _)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
      have hE_nn : 0 ≤ C * q0 + ∑ i ∈ S, A i * sin (α i) ^ 2 :=
        add_nonneg (mul_nonneg hc.le (by cases p <;> simp [q0, sq_nonneg]))
          (Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _))
      have hbound : A j * sin (α0 + ∑ i ∈ S, α i) ^ 2 ≤
          (A j * (C⁻¹ + ∑ i ∈ S, (A i)⁻¹)) * (C * q0 + ∑ i ∈ S, A i * sin (α i) ^ 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hsq_le.trans hCS) (ha j).le
      rw [hident]; dsimp [m0]; linarith
    -- Show `V p A C π (y t) - V p A C π (π • axis j) → 0` as `t → π`!
    have hV_diff_lim : Tendsto (fun t => V p A C π (y t) - V p A C π (π • axis j)) (𝓝 π) (𝓝 0) := by
      have hlip : ∀ t, |t - π| ≤ 1 →
          V p A C π (y t) - V p A C π (π • axis j) ≤
            C * (2 * π + 1) * |t - π| + C * |term p (t - π) - term p 0| := by
        intro t ht1
        have h1 := hy_min t (π • axis j)
        have hVt_v : V p A C t (π • axis j) - V p A C π (π • axis j) =
            C * (term p (t - π) - term p 0) := by
          have hsum : ∑ i, (π • axis j) i = π := by simp [← Finset.mul_sum, axis_sum]
          unfold V; rw [hsum, sub_self]; ring
        have hVt_y : V p A C π (y t) - V p A C t (y t) =
            C * (term p (π - ∑ i, y t i) - term p (t - ∑ i, y t i)) := by unfold V; ring
        have hterm_diff : term p (π - ∑ i, y t i) - term p (t - ∑ i, y t i) ≤ (2 * π + 1) * |t - π| := by
          set z1 := π - ∑ i, y t i
          set z2 := t - ∑ i, y t i
          have hz2 : |z2| ≤ π := hy_res t
          have hdz : z1 - z2 = π - t := by dsimp [z1, z2]; ring
          cases p
          · simp only [term, Bool.false_eq_true, ite_false]
            have hid : z1 ^ 2 / 2 - z2 ^ 2 / 2 = (z1 + z2) / 2 * (z1 - z2) := by ring
            rw [hid, hdz]
            have hsum_bd : |z1 + z2| ≤ 2 * π + 1 := by
              have h1 : z1 + z2 = 2 * z2 + (π - t) := by dsimp [z1, z2]; ring
              rw [h1]
              calc |2 * z2 + (π - t)| ≤ |2 * z2| + |π - t| := abs_add_le _ _
                _ = 2 * |z2| + |t - π| := by rw [abs_mul, abs_two, abs_sub_comm π t]
                _ ≤ 2 * π + 1 := by linarith
            calc (z1 + z2) / 2 * (π - t) ≤ |(z1 + z2) / 2 * (π - t)| := le_abs_self _
              _ = |z1 + z2| / 2 * |t - π| := by rw [abs_mul, abs_div, abs_two, abs_sub_comm]
              _ ≤ (2 * π + 1) * |t - π| := by nlinarith [abs_nonneg (t - π), pi_pos]
          · simp only [term, ite_true]
            have hcos_lip := lipschitzWith_cos.dist_le_mul z2 z1
            simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hcos_lip
            have h1 : z2 - z1 = t - π := by dsimp [z1, z2]; ring
            rw [h1] at hcos_lip
            have : -cos z1 - -cos z2 ≤ |cos z2 - cos z1| := by
              rw [show -cos z1 - -cos z2 = cos z2 - cos z1 by ring]; exact le_abs_self _
            nlinarith [abs_nonneg (t - π), pi_pos]
        have habs_t : term p (t - π) - term p 0 ≤ |term p (t - π) - term p 0| := le_abs_self _
        nlinarith [mul_le_mul_of_nonneg_left hterm_diff hc.le, mul_le_mul_of_nonneg_left habs_t hc.le]
      have hzero_lim : Tendsto (fun t => C * (2 * π + 1) * |t - π| + C * |term p (t - π) - term p 0|)
          (𝓝 π) (𝓝 0) := by
        have hcont : Continuous (fun t => C * (2 * π + 1) * |t - π| + C * |term p (t - π) - term p 0|) := by
          have ht_cont : Continuous (term p) := continuous_iff_continuousAt.mpr fun z => (term_deriv p z).continuousAt
          fun_prop
        simpa using hcont.tendsto π
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_lim ?_ ?_
      · refine Eventually.of_forall fun t => ?_
        have hnn : 0 ≤ 2 * m0 * (C * (if p then sin ((π - ∑ i, y t i) / 2) ^ 2 else ((π - ∑ i, y t i) / 2) ^ 2) +
            ∑ i ∈ S, A i * sin (y t i / 2) ^ 2) := by
          apply mul_nonneg (mul_nonneg two_pos.le hm0_pos.le)
          apply add_nonneg (mul_nonneg hc.le (by cases p <;> simp [sq_nonneg]))
          exact Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)
        exact hnn.trans (hV_gap (y t))
      · filter_upwards [Metric.ball_mem_nhds π one_pos] with t ht
        rw [Metric.mem_ball, Real.dist_eq] at ht
        exact hlip t ht.le
    -- From `hV_gap`, each `sin (y t i / 2) ^ 2 → 0` (`i ≠ j`) and `q0(y t) → 0`, hence `wrap (y t i) → 0` (`i ≠ j`)!
    have hwrap_other : ∀ i, i ≠ j → Tendsto (fun t => wrap (y t i)) (𝓝 π) (𝓝 0) := by
      intro i hij
      have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have hsin_sq : Tendsto (fun t => sin (y t i / 2) ^ 2) (𝓝 π) (𝓝 0) := by
        have hden_pos : 0 < 2 * m0 * A i := mul_pos (mul_pos two_pos hm0_pos) (ha i)
        have hlim_div : Tendsto (fun t => (V p A C π (y t) - V p A C π (π • axis j)) / (2 * m0 * A i))
            (𝓝 π) (𝓝 0) := by
          have h := hV_diff_lim.div_const (2 * m0 * A i)
          rwa [zero_div] at h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_div (fun _ => sq_nonneg _) fun t => ?_
        rw [le_div_iff₀ hden_pos]
        have h1 : A i * sin (y t i / 2) ^ 2 ≤ ∑ k ∈ S, A k * sin (y t k / 2) ^ 2 :=
          Finset.single_le_sum (f := fun k => A k * sin (y t k / 2) ^ 2)
            (fun k _ => mul_nonneg (ha k).le (sq_nonneg (sin (y t k / 2)))) hiS
        have h2 : 0 ≤ C * (if p then sin ((π - ∑ k, y t k) / 2) ^ 2 else ((π - ∑ k, y t k) / 2) ^ 2) :=
          mul_nonneg hc.le (by cases p <;> simp [sq_nonneg])
        have h3 := hV_gap (y t)
        have h4 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le h2 h1) (mul_nonneg two_pos.le hm0_pos.le)
        linarith
      have hcos_lim : Tendsto (fun t => cos (y t i)) (𝓝 π) (𝓝 1) := by
        have h1 : Tendsto (fun t => 1 - 2 * sin (y t i / 2) ^ 2) (𝓝 π) (𝓝 1) := by
          have h := tendsto_const_nhds (x := (1 : ℝ)).sub (hsin_sq.const_mul 2)
          rwa [mul_zero, sub_zero] at h
        exact h1.congr fun t => by
          have := one_sub_cos_two_mul (y t i / 2); rw [show 2 * (y t i / 2) = y t i by ring] at this; linarith
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      have h := (continuous_arccos.tendsto 1).comp hcos_lim
      rw [arccos_one] at h
      exact h.congr fun t => by
        change arccos (cos (y t i)) = |wrap (y t i)|
        have H := arccos_cos (abs_nonneg (wrap (y t i))) (Real.Angle.abs_toReal_le_pi _)
        simpa [wrap] using H
    have hwrap_res : Tendsto (fun t => wrap (t - ∑ i, y t i)) (𝓝 π) (𝓝 0) := by
      have hq0_lim : Tendsto (fun t => if p then sin ((π - ∑ k, y t k) / 2) ^ 2 else ((π - ∑ k, y t k) / 2) ^ 2)
          (𝓝 π) (𝓝 0) := by
        have hden_pos : 0 < 2 * m0 * C := mul_pos (mul_pos two_pos hm0_pos) hc
        have hlim_div : Tendsto (fun t => (V p A C π (y t) - V p A C π (π • axis j)) / (2 * m0 * C))
            (𝓝 π) (𝓝 0) := by
          have h := hV_diff_lim.div_const (2 * m0 * C)
          rwa [zero_div] at h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_div
          (fun _ => by cases p <;> simp [sq_nonneg]) fun t => ?_
        rw [le_div_iff₀ hden_pos]
        have h2 : 0 ≤ ∑ k ∈ S, A k * sin (y t k / 2) ^ 2 :=
          Finset.sum_nonneg fun k _ => mul_nonneg (ha k).le (sq_nonneg _)
        have h3 := hV_gap (y t)
        have h4 := mul_le_mul_of_nonneg_left
          (le_add_of_le_of_nonneg le_rfl h2 : C * (if p then sin ((π - ∑ k, y t k) / 2) ^ 2 else ((π - ∑ k, y t k) / 2) ^ 2) ≤ _)
          (mul_nonneg two_pos.le hm0_pos.le)
        linarith
      have hcos_pi_res : Tendsto (fun t => cos (π - ∑ k, y t k)) (𝓝 π) (𝓝 1) := by
        cases p
        · simp only [Bool.false_eq_true, ite_false] at hq0_lim
          have h0 : Tendsto (fun t => (π - ∑ k, y t k) / 2) (𝓝 π) (𝓝 0) := by
            have := (continuous_sqrt.tendsto 0).comp hq0_lim
            rw [sqrt_zero] at this
            rw [tendsto_zero_iff_abs_tendsto_zero]
            exact this.congr fun t => by simp [sqrt_sq_eq_abs]
          have h0' : Tendsto (fun t => π - ∑ k, y t k) (𝓝 π) (𝓝 0) := by
            have h := h0.const_mul 2
            rw [mul_zero] at h
            exact h.congr fun t => by ring
          have hc0 := (continuous_cos.tendsto 0).comp h0'
          rw [cos_zero] at hc0
          exact hc0
        · simp only [ite_true] at hq0_lim
          have h1 : Tendsto (fun t => 1 - 2 * sin ((π - ∑ k, y t k) / 2) ^ 2) (𝓝 π) (𝓝 1) := by
            simpa using tendsto_const_nhds.sub (hq0_lim.const_mul 2)
          exact h1.congr fun t => by
            have := one_sub_cos_two_mul ((π - ∑ k, y t k) / 2)
            rw [show 2 * ((π - ∑ k, y t k) / 2) = π - ∑ k, y t k by ring] at this; linarith
      have hcos_t_res : Tendsto (fun t => cos (t - ∑ k, y t k)) (𝓝 π) (𝓝 1) := by
        have hdiff : Tendsto (fun t => cos (t - ∑ k, y t k) - cos (π - ∑ k, y t k)) (𝓝 π) (𝓝 0) := by
          rw [tendsto_zero_iff_abs_tendsto_zero]
          have hsub : Tendsto (fun t : ℝ => t - π) (𝓝 π) (𝓝 0) := by
            have h := (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 π) (𝓝 π)).sub_const π
            rwa [sub_self] at h
          have habs : Tendsto (fun t : ℝ => |t - π|) (𝓝 π) (𝓝 0) := by
            have h := (continuous_abs.tendsto 0).comp hsub
            rwa [abs_zero] at h
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds habs
            (fun _ => abs_nonneg _) fun t => ?_
          have hlip := lipschitzWith_cos.dist_le_mul (t - ∑ k, y t k) (π - ∑ k, y t k)
          simpa [Real.dist_eq] using hlip
        simpa using hdiff.add hcos_pi_res
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      have h := (continuous_arccos.tendsto 1).comp hcos_t_res
      rw [arccos_one] at h
      exact h.congr fun t => by
        change arccos (cos (t - ∑ k, y t k)) = |wrap (t - ∑ k, y t k)|
        have H := arccos_cos (abs_nonneg (wrap (t - ∑ k, y t k))) (Real.Angle.abs_toReal_le_pi _)
        rw [cos_abs, cos_wrap] at H
        exact H
    -- Construct the clean representative `x t`: `x t i = wrap (y t i)` (`i ≠ j`),
    -- and `x t j = t - wrap (t - ∑ y t) - ∑_{i ≠ j} wrap (y t i)` → `π - 0 - 0 = π`!
    let x : ℝ → Fin n → ℝ := fun t i =>
      if i = j then t - wrap (t - ∑ k, y t k) - ∑ k ∈ S, wrap (y t k) else wrap (y t i)
    have hx_other (i : Fin n) (hij : i ≠ j) : Tendsto (fun t => x t i) (𝓝 π) (𝓝 0) := by
      simpa [x, hij] using hwrap_other i hij
    have hx_j : Tendsto (fun t => x t j) (𝓝 π) (𝓝 π) := by
      simp only [x, ite_true]
      have hsumS : Tendsto (fun t => ∑ k ∈ S, wrap (y t k)) (𝓝 π) (𝓝 0) := by
        simpa using tendsto_sum_finset S fun k hk => hwrap_other k (Finset.mem_erase.mp hk).1
      simpa using ((tendsto_id : Tendsto id (𝓝 π) (𝓝 π)).sub hwrap_res).sub hsumS
    refine ⟨x, hx_other, hx_j, ?_⟩
    refine Eventually.of_forall fun t w => ?_
    -- Show `V p A C t (x t) ≤ V p A C t (y t)`.
    have hres_x : t - ∑ i, x t i = wrap (t - ∑ k, y t k) := by
      rw [← Finset.add_sum_erase _ (x t) (Finset.mem_univ j)]
      have her : ∑ k ∈ S, x t k = ∑ k ∈ S, wrap (y t k) :=
        Finset.sum_congr rfl fun k hk => ite_eq_right (Finset.mem_erase.mp hk).1
      dsimp [S] at her ⊢
      rw [her]; simp only [x, ite_true]; ring
    have hcos_x (i : Fin n) : cos (x t i) = cos (y t i) := by
      by_cases hi : i = j
      · subst hi
        have hsum_ang : ∀ (T : Finset (Fin n)) (f : Fin n → ℝ),
            ((∑ k ∈ T, f k : ℝ) : Real.Angle) = ∑ k ∈ T, (f k : Real.Angle) := by
          intro T f
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, Real.Angle.coe_add, ih, Finset.sum_insert ha]
        have hang : (x t i : Real.Angle) = (y t i : Real.Angle) := by
          simp only [x, ite_true, Real.Angle.coe_sub, wrap, Real.Angle.coe_toReal, hsum_ang]
          have hsum_y : ∑ k : Fin n, (y t k : Real.Angle) =
              (y t i : Real.Angle) + ∑ k ∈ S, (y t k : Real.Angle) :=
            (Finset.add_sum_erase _ (fun k => (y t k : Real.Angle)) (Finset.mem_univ i)).symm
          rw [hsum_y]; abel
        rw [← Real.Angle.cos_coe, hang, Real.Angle.cos_coe]
      · simp [x, hi, wrap]
    have hVle : V p A C t (x t) ≤ V p A C t (y t) := by
      unfold V; simp only [hcos_x, hres_x]
      exact add_le_add le_rfl (wrap_cost p C _ (Or.inr hc.le))
    exact hVle.trans (hy_min t w)
  -- Step 2: Apply `HasStrictDerivAt.localInverse` to `piChartA z = z + ∑_{S} phase p (A i) C z - phase p (A j) C z`!
  let piChart : ℝ → ℝ := fun z => z + (∑ i ∈ S, phase p (A i) C z) - phase p (A j) C z
  let piSlope : ℝ := 1 + C * ((∑ i ∈ S, (A i)⁻¹) - (A j)⁻¹)
  have hslope_neg : piSlope < 0 := by
    dsimp [piSlope]
    have h1 : C * (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) < C * (A j)⁻¹ := by
      have hmul := mul_lt_mul_of_pos_left hthr (div_pos hc (ha j))
      rw [mul_one, ← mul_assoc, div_mul_cancel₀ C (ha j).ne'] at hmul
      rwa [div_eq_mul_inv] at hmul
    rw [mul_add, mul_inv_cancel₀ hc.ne'] at h1
    linarith
  have hpi_cont : ContDiffAt ℝ 1 piChart 0 :=
    (contDiffAt_id.add (ContDiffAt.sum fun i _ => (phase_regular p (A i) C).1)).sub
      (phase_regular p (A j) C).1
  have hpi_deriv : HasDerivAt piChart piSlope 0 := by
    have hd := ((hasDerivAt_id' (0 : ℝ)).add
      (HasDerivAt.fun_sum (u := S) fun i _ => (phase_regular p (A i) C).2)).sub
      (phase_regular p (A j) C).2
    refine hd.congr_deriv ?_
    dsimp [piSlope]
    rw [mul_sub, Finset.mul_sum]
    simp only [div_eq_mul_inv]
    ring
  have hpi_strict : HasStrictDerivAt piChart piSlope 0 :=
    hpi_cont.hasStrictDerivAt hpi_deriv one_ne_zero
  let r := hpi_strict.localInverse _ _ _ hslope_neg.ne
  have horig : piChart 0 = 0 := by simp [piChart, phase, force_zero]
  have hL : ∀ᶠ u in 𝓝 (0 : ℝ), r (piChart u) = u := hpi_strict.eventually_left_inverse hslope_neg.ne
  have hr0 : r 0 = 0 := by have := hL.self_of_nhds; rwa [horig] at this
  have hdr : HasDerivAt r piSlope⁻¹ 0 := by
    rw [← horig]; exact (hpi_strict.to_localInverse hslope_neg.ne).hasDerivAt
  have hrc : ContDiffAt ℝ 1 r 0 := by
    rw [← horig]
    exact hpi_cont.to_localInverse (hpi_strict.hasStrictFDerivAt_equiv hslope_neg.ne).hasFDerivAt one_ne_zero
  -- Match `r (t - π)` with the residual `t - ∑ x t` of our local minimizers near `π`!
  obtain ⟨x, hx_other, hx_j, hx_min⟩ := hloc_min
  let z : ℝ → ℝ := fun t => t - ∑ i, x t i
  have hz_lim : Tendsto z (𝓝 π) (𝓝 0) := by
    have hsum : Tendsto (fun t => ∑ i, x t i) (𝓝 π) (𝓝 π) := by
      have h1 : ∀ t, ∑ i, x t i = x t j + ∑ i ∈ S, x t i := fun t =>
        (Finset.add_sum_erase _ (x t) (Finset.mem_univ j)).symm
      simp_rw [h1]
      have hS0 : Tendsto (fun t => ∑ i ∈ S, x t i) (𝓝 π) (𝓝 0) := by
        simpa using tendsto_sum_finset S fun i hi => hx_other i (Finset.mem_erase.mp hi).1
      simpa using hx_j.add hS0
    simpa [z] using (tendsto_id : Tendsto id (𝓝 π) (𝓝 π)).sub hsum
  have hsmall_other : ∀ᶠ t in 𝓝 π, ∀ i ∈ S, |x t i| < π / 2 := by
    rw [Filter.eventually_all_finset]
    exact fun i hi => (hx_other i (Finset.mem_erase.mp hi).1).abs.eventually
      (gt_mem_nhds (by rw [abs_zero]; positivity))
  have hsmall_j : ∀ᶠ t in 𝓝 π, |x t j - π| < π / 2 :=
    (hx_j.sub_const π).abs.eventually (gt_mem_nhds (by simp [pi_pos]))
  let xhat : ℝ → Fin n → ℝ := fun t i =>
    if i = j then π - phase p (A j) C (r (t - π)) else phase p (A i) C (r (t - π))
  have hmatch : ∀ᶠ t in 𝓝 π,
      DifferentiableAt ℝ r (t - π) ∧
      piChart (r (t - π)) = t - π ∧
      (∀ w, V p A C t (xhat t) ≤ V p A C t w) := by
    have hshift : Tendsto (fun t : ℝ => t - π) (𝓝 π) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto id (𝓝 π) (𝓝 π)).sub_const π
    filter_upwards [hshift.eventually (hrc.eventually (by simp)), hx_min, hsmall_other, hsmall_j,
      hz_lim.eventually hL] with t hrd hmin hso hsj hleft
    have ex_other : ∀ i ∈ S, phase p (A i) C (z t) = x t i := by
      intro i hi
      have e : C * force p (z t) / A i = sin (x t i) :=
        (div_eq_iff (ha i).ne').mpr (by rw [mul_comm _ (A i)]; exact (stationary p A C t (x t) hmin i).symm)
      rw [phase, e, arcsin_sin (abs_lt.mp (hso i hi)).1.le (abs_lt.mp (hso i hi)).2.le]
    have ex_j : π - phase p (A j) C (z t) = x t j := by
      have e : C * force p (z t) / A j = sin (π - x t j) := by
        rw [sin_pi_sub]
        exact (div_eq_iff (ha j).ne').mpr (by rw [mul_comm _ (A j)]; exact (stationary p A C t (x t) hmin j).symm)
      have habs : |π - x t j| < π / 2 := by rwa [abs_sub_comm]
      rw [phase, e, arcsin_sin (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le]; ring
    have hch : piChart (z t) = t - π := by
      have hsum_x : ∑ i, x t i = x t j + ∑ i ∈ S, x t i :=
        (Finset.add_sum_erase _ (x t) (Finset.mem_univ j)).symm
      have hsum_ph : ∑ i ∈ S, phase p (A i) C (z t) = ∑ i ∈ S, x t i :=
        Finset.sum_congr rfl ex_other
      have hz_def : z t = t - (x t j + ∑ i ∈ S, x t i) := by dsimp only [z]; rw [hsum_x]
      dsimp only [piChart]
      rw [hsum_ph]
      linarith [ex_j, hz_def]
    rw [hch] at hleft
    refine ⟨hrd.differentiableAt one_ne_zero, hleft.symm ▸ hch, ?_⟩
    have hx_eq : xhat t = x t := by
      ext i; dsimp [xhat]; rw [hleft]; by_cases hi : i = j
      · subst hi; simp [ex_j]
      · simp [hi, ex_other i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
    rw [hx_eq]; exact hmin
  -- Apply `T001_151.envelope` near `π`!
  have ex_E : energy p A C =ᶠ[𝓝 π] fun t => V p A C t (xhat t) := by
    filter_upwards [hmatch] with t H
    exact le_antisymm (energy_le j p A C t (Or.inr hc.le) (xhat t)) (le_ciInf H.2.2)
  have hshift : Tendsto (fun t : ℝ => t - π) (𝓝 π) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 π) (𝓝 π)).sub_const π
  have hsm : ∀ᶠ t in 𝓝 π, ∀ i, DifferentiableAt ℝ (phase p (A i) C) (r (t - π)) := by
    rw [Filter.eventually_all]
    intro i
    have hrt_lim : Tendsto (fun t => r (t - π)) (𝓝 π) (𝓝 0) := by
      have h := hdr.continuousAt.tendsto.comp hshift
      rw [hr0] at h
      exact h
    apply hrt_lim.eventually
    exact ((phase_regular p (A i) C).1.eventually (by simp)).mono fun _ hz =>
      hz.differentiableAt one_ne_zero
  have he : ∀ᶠ t in 𝓝 π, HasDerivAt (energy p A C) (C * force p (r (t - π))) t := by
    filter_upwards [hmatch, hsm, eventually_eventually_nhds.mpr ex_E] with t H hs eq
    have hd_x : ∀ i, DifferentiableAt ℝ (fun u => xhat u i) t := by
      intro i
      have hsub : DifferentiableAt ℝ (fun u : ℝ => u - π) t := (differentiableAt_id).sub_const π
      have hr_t : DifferentiableAt ℝ (fun u => r (u - π)) t := H.1.comp t hsub
      have hph : DifferentiableAt ℝ (fun u => phase p (A i) C (r (u - π))) t :=
        DifferentiableAt.comp (f := fun u => r (u - π)) (g := phase p (A i) C) t (hs i) hr_t
      by_cases hi : i = j
      · subst hi; simp only [xhat, ite_true]; exact (differentiableAt_const π).sub hph
      · simp only [xhat, hi, ite_false]; exact hph
    have hres_eq : t - ∑ i, xhat t i = r (t - π) := by
      rw [← Finset.add_sum_erase _ (xhat t) (Finset.mem_univ j)]
      have her : ∑ i ∈ S, xhat t i = ∑ i ∈ S, phase p (A i) C (r (t - π)) :=
        Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
      dsimp [S] at her ⊢; rw [her]
      simp only [xhat, ite_true]
      have hch := H.2.1; dsimp [piChart] at hch; linarith
    rw [← hres_eq]
    exact (envelope p xhat hd_x H.2.2).congr_of_eventuallyEq eq
  refine ⟨he.mono fun _ h => h.differentiableAt,
    by simpa [hr0, force_zero] using he.self_of_nhds, ?_⟩
  have hF : HasDerivAt (fun t => C * force p (r (t - π))) (C * piSlope⁻¹) π := by
    have hsub : HasDerivAt (fun t : ℝ => t - π) 1 π := by simpa using (hasDerivAt_id' π).sub_const π
    have hdr_pi : HasDerivAt r piSlope⁻¹ (π - π) := by rwa [sub_self]
    have hr' : HasDerivAt (fun t => r (t - π)) piSlope⁻¹ π := by
      have h := HasDerivAt.comp (h := fun t : ℝ => t - π) π hdr_pi hsub
      rwa [mul_one] at h
    have hf' : HasDerivAt (force p) 1 (r (π - π)) := by rw [sub_self, hr0]; exact force_at p
    have hcomp := (hf'.comp π hr').const_mul C
    rwa [one_mul] at hcomp
  have hval : C * piSlope⁻¹ = -(A j * susceptibility A C / (2 * susceptibility A C - A j)) := by
    have hsum : C⁻¹ + ∑ i, (A i)⁻¹ = (A j)⁻¹ + (C⁻¹ + ∑ i ∈ S, (A i)⁻¹) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
    have hslope_eq : piSlope = C * ((susceptibility A C)⁻¹ - 2 * (A j)⁻¹) := by
      dsimp [piSlope]; rw [hinv, hsum]; field_simp [hc.ne', (ha j).ne']; ring
    rw [hslope_eq]
    have hne : 2 * susceptibility A C - A j ≠ 0 := by linarith
    have hne2 : A j - 2 * susceptibility A C ≠ 0 := by linarith
    field_simp [hc.ne', (ha j).ne', hχ.ne', hne, hne2]
    rw [← div_neg]; congr 1; ring
  rw [hval] at hF
  exact hF.congr_of_eventuallyEq (he.mono fun _ h => h.deriv)

/-- **Exact second derivative at `t = π` strictly below the `C`-threshold (`C < 2 * χ`):**
For ALL `n ≥ 1`, `A_i > 0`, and `C > 0` with `C < 2 * susceptibility A C`, `energy true A C` is
twice differentiable at `π` with negative second derivative `E_c''(π) = -(C * χ / (2 * χ - C))`. -/
theorem energy_second_deriv_at_pi_light_C (i0 : Fin n) {A : Fin n → ℝ} {C : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) (hC : C < 2 * susceptibility A C) :
    (∀ᶠ t in 𝓝 π, DifferentiableAt ℝ (energy true A C) t) ∧
    HasDerivAt (energy true A C) 0 π ∧
    HasDerivAt (deriv (energy true A C))
      (-(C * susceptibility A C / (2 * susceptibility A C - C))) π := by
  have hχ := susceptibility_pos ha hc
  have hinv := susceptibility_inv ha hc
  have hCS1 : C * ∑ i, (A i)⁻¹ < 1 := by
    have hden : 0 < 1 + C * ∑ i, (A i)⁻¹ :=
      add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => (inv_pos.mpr (ha i)).le))
    unfold susceptibility at hC
    rw [mul_div_assoc', lt_div_iff₀ hden] at hC
    nlinarith
  let m0 := 1 - C * ∑ i, (A i)⁻¹
  have hm0_pos : 0 < m0 := sub_pos.mpr hCS1
  -- Step 1: Global minimizers `y t` near `π` converge to `0` (mod `2π`) by the strict margin `m0 > 0`.
  have hloc_min : ∃ x : ℝ → Fin n → ℝ,
      (∀ i, Tendsto (fun t => x t i) (𝓝 π) (𝓝 0)) ∧
      ∀ᶠ t in 𝓝 π, ∀ y, V true A C t (x t) ≤ V true A C t y := by
    obtain ⟨y, hy⟩ := Classical.axiomOfChoice fun t => compact_minimizer i0 true A hc.le t
    have hy_box (t : ℝ) := (hy t).1
    have hy_res (t : ℝ) := (hy t).2.1
    have hy_eq (t : ℝ) := (hy t).2.2.1
    have hy_min (t : ℝ) := (hy t).2.2.2
    have hV_gap : ∀ z : Fin n → ℝ,
        2 * m0 * ∑ i, A i * sin (z i / 2) ^ 2 ≤ V true A C π z - V true A C π 0 := by
      intro z
      let α : Fin n → ℝ := fun i => z i / 2
      have hident : V true A C π z - V true A C π 0 =
          2 * ((∑ i, A i * sin (α i) ^ 2) - C * sin (∑ i, α i) ^ 2) := by
        rw [V_true_zero_pi]; unfold V term; simp only [ite_true]
        have hcos_sum : cos (π - ∑ i, z i) = -1 + 2 * sin (∑ i, α i) ^ 2 := by
          rw [cos_pi_sub]
          have := one_sub_cos_two_mul (∑ i, α i)
          rw [show 2 * ∑ i, α i = ∑ i, z i by dsimp [α]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring] at this
          linarith
        have hxi : ∑ i, A i - ∑ i, A i * cos (z i) = 2 * ∑ i, A i * sin (α i) ^ 2 := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have := one_sub_cos_two_mul (α i); rw [show 2 * α i = z i by dsimp [α]; ring] at this
          calc A i - A i * cos (z i) = A i * (1 - cos (z i)) := by ring
            _ = A i * (2 * sin (α i) ^ 2) := by rw [this]
            _ = 2 * (A i * sin (α i) ^ 2) := by ring
        rw [show -∑ i, A i * cos (z i) + C * -cos (π - ∑ i, z i) - (C - ∑ i, A i) =
            (∑ i, A i - ∑ i, A i * cos (z i)) - C * (1 + cos (π - ∑ i, z i)) by ring, hxi, hcos_sum]
        ring
      have hCS := weighted_sq_sum_le Finset.univ A (fun i => |sin (α i)|) (fun i _ => ha i)
      simp only [sq_abs] at hCS
      have hsq_le : sin (∑ i, α i) ^ 2 ≤ (∑ i, |sin (α i)|) ^ 2 := by
        rw [← sq_abs (sin _)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_sum_le _ _) 2
      have hbound : C * sin (∑ i, α i) ^ 2 ≤ (C * ∑ i, (A i)⁻¹) * ∑ i, A i * sin (α i) ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hsq_le.trans hCS) hc.le
      rw [hident]; dsimp [m0]; linarith
    have hV_diff_lim : Tendsto (fun t => V true A C π (y t) - V true A C π 0) (𝓝 π) (𝓝 0) := by
      have hlip : ∀ t, V true A C π (y t) - V true A C π 0 ≤ 2 * C * |t - π| := by
        intro t
        have h1 := hy_min t 0
        have hlip1 : V true A C π (y t) - V true A C t (y t) ≤ C * |t - π| := by
          unfold V term; simp only [ite_true]
          have hc1 := lipschitzWith_cos.dist_le_mul (t - ∑ i, y t i) (π - ∑ i, y t i)
          simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hc1
          have : cos (t - ∑ i, y t i) - cos (π - ∑ i, y t i) ≤ |t - π| :=
            (le_abs_self _).trans (by simpa [show (t - ∑ i, y t i) - (π - ∑ i, y t i) = t - π by ring] using hc1)
          nlinarith
        have hlip2 : V true A C t 0 - V true A C π 0 ≤ C * |t - π| := by
          unfold V term; simp only [ite_true, Pi.zero_apply, Finset.sum_const_zero, sub_zero]
          have hc2 := lipschitzWith_cos.dist_le_mul π t
          simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm π t] at hc2
          have : cos π - cos t ≤ |t - π| := (le_abs_self _).trans hc2
          nlinarith
        linarith
      have hupper_lim : Tendsto (fun t : ℝ => 2 * C * |t - π|) (𝓝 π) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => t - π) (𝓝 π) (𝓝 0) := by
          have h := (tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 π) (𝓝 π)).sub_const π
          rwa [sub_self] at h
        have h2 := ((continuous_abs.tendsto 0).comp h1).const_mul (2 * C)
        rwa [abs_zero, mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim
        (fun t => (mul_nonneg (mul_nonneg two_pos.le hm0_pos.le)
          (Finset.sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _))).trans (hV_gap (y t)))
        hlip
    have hwrap_lim : ∀ i, Tendsto (fun t => wrap (y t i)) (𝓝 π) (𝓝 0) := by
      intro i
      have hsin_sq : Tendsto (fun t => sin (y t i / 2) ^ 2) (𝓝 π) (𝓝 0) := by
        have hden_pos : 0 < 2 * m0 * A i := mul_pos (mul_pos two_pos hm0_pos) (ha i)
        have hlim_div : Tendsto (fun t => (V true A C π (y t) - V true A C π 0) / (2 * m0 * A i))
            (𝓝 π) (𝓝 0) := by
          have h := hV_diff_lim.div_const (2 * m0 * A i)
          rwa [zero_div] at h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_div (fun _ => sq_nonneg _) fun t => ?_
        rw [le_div_iff₀ hden_pos]
        have h1 : A i * sin (y t i / 2) ^ 2 ≤ ∑ k, A k * sin (y t k / 2) ^ 2 :=
          Finset.single_le_sum (f := fun k => A k * sin (y t k / 2) ^ 2)
            (fun k _ => mul_nonneg (ha k).le (sq_nonneg (sin (y t k / 2)))) (Finset.mem_univ i)
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le hm0_pos.le)
        linarith [hV_gap (y t)]
      have hcos_lim : Tendsto (fun t => cos (y t i)) (𝓝 π) (𝓝 1) := by
        have h1 : Tendsto (fun t => 1 - 2 * sin (y t i / 2) ^ 2) (𝓝 π) (𝓝 1) := by
          have h := tendsto_const_nhds (x := (1 : ℝ)).sub (hsin_sq.const_mul 2)
          rwa [mul_zero, sub_zero] at h
        exact h1.congr fun t => by
          have := one_sub_cos_two_mul (y t i / 2); rw [show 2 * (y t i / 2) = y t i by ring] at this; linarith
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      have h := (continuous_arccos.tendsto 1).comp hcos_lim
      rw [arccos_one] at h
      exact h.congr fun t => by
        change arccos (cos (y t i)) = |wrap (y t i)|
        have H := arccos_cos (abs_nonneg (wrap (y t i))) (Real.Angle.abs_toReal_le_pi _)
        simpa [wrap] using H
    refine ⟨fun t i => wrap (y t i), hwrap_lim, Eventually.of_forall fun t w => ?_⟩
    have hVeq : V true A C t (fun i => wrap (y t i)) = V true A C t (y t) := by
      unfold V term; simp only [ite_true]
      have hcos (i : Fin n) : cos (wrap (y t i)) = cos (y t i) := Real.Angle.cos_toReal _
      have hang : ((t - ∑ i, wrap (y t i) : ℝ) : Real.Angle) = ((t - ∑ i, y t i : ℝ) : Real.Angle) := by
        simp [Real.Angle.coe_sub, angle_sum, wrap]
      rw [← Real.Angle.cos_coe, hang, Real.Angle.cos_coe]
      simp_rw [hcos]
    rw [hVeq]; exact hy_min t w
  -- Step 2: Local inverse of `piChartC w = w - ∑ i, phase true (A i) C w` around `w = 0`!
  let piChartC : ℝ → ℝ := fun w => w - ∑ i, phase true (A i) C w
  have hpi_cont : ContDiffAt ℝ 1 piChartC 0 :=
    contDiffAt_id.sub (ContDiffAt.sum fun i _ => (phase_regular true (A i) C).1)
  have hpi_deriv : HasDerivAt piChartC m0 0 := by
    have hd := (hasDerivAt_id' (0 : ℝ)).sub
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (phase_regular true (A i) C).2)
    refine hd.congr_deriv ?_
    dsimp [m0]; rw [Finset.mul_sum]; simp only [div_eq_mul_inv]
  have hpi_strict : HasStrictDerivAt piChartC m0 0 :=
    hpi_cont.hasStrictDerivAt hpi_deriv one_ne_zero
  let w := hpi_strict.localInverse _ _ _ hm0_pos.ne'
  have horig : piChartC 0 = 0 := by simp [piChartC, phase, force_zero]
  have hL : ∀ᶠ u in 𝓝 (0 : ℝ), w (piChartC u) = u := hpi_strict.eventually_left_inverse hm0_pos.ne'
  have hw0 : w 0 = 0 := by have := hL.self_of_nhds; rwa [horig] at this
  have hdw : HasDerivAt w m0⁻¹ 0 := by
    rw [← horig]; exact (hpi_strict.to_localInverse hm0_pos.ne').hasDerivAt
  have hwc : ContDiffAt ℝ 1 w 0 := by
    rw [← horig]
    exact hpi_cont.to_localInverse (hpi_strict.hasStrictFDerivAt_equiv hm0_pos.ne').hasFDerivAt one_ne_zero
  obtain ⟨x, hx_lim, hx_min⟩ := hloc_min
  let u : ℝ → ℝ := fun t => (t - π) - ∑ i, x t i
  have hu_lim : Tendsto u (𝓝 π) (𝓝 0) := by
    have hsum : Tendsto (fun t => ∑ i, x t i) (𝓝 π) (𝓝 0) := by
      simpa using tendsto_sum_finset Finset.univ fun i _ => hx_lim i
    simpa [u] using ((tendsto_id : Tendsto id (𝓝 π) (𝓝 π)).sub_const π).sub hsum
  have hsmall_x : ∀ᶠ t in 𝓝 π, ∀ i, |x t i| < π / 2 := by
    rw [Filter.eventually_all]
    exact fun i => (hx_lim i).abs.eventually (gt_mem_nhds (by rw [abs_zero]; positivity))
  let xhat : ℝ → Fin n → ℝ := fun t i => -phase true (A i) C (w (t - π))
  have hshift : Tendsto (fun t : ℝ => t - π) (𝓝 π) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 π) (𝓝 π)).sub_const π
  have hmatch : ∀ᶠ t in 𝓝 π,
      DifferentiableAt ℝ w (t - π) ∧
      piChartC (w (t - π)) = t - π ∧
      (∀ z, V true A C t (xhat t) ≤ V true A C t z) := by
    filter_upwards [hshift.eventually (hwc.eventually (by simp)), hx_min, hsmall_x,
      hu_lim.eventually hL] with t hwd hmin hsx hleft
    have ex_i (i : Fin n) : -phase true (A i) C (u t) = x t i := by
      have hst := stationary true A C t (x t) hmin i
      have hsin_eq : sin (t - ∑ k, x t k) = -sin (u t) := by
        rw [show t - ∑ k, x t k = u t + π by dsimp [u]; ring, sin_add_pi]
      simp only [force, ite_true] at hst
      rw [hsin_eq] at hst
      have e : C * sin (u t) / A i = sin (-x t i) := by
        rw [sin_neg]; exact (div_eq_iff (ha i).ne').mpr (by linarith)
      have habs : |-x t i| < π / 2 := by rw [abs_neg]; exact hsx i
      simp only [phase, force, ite_true]
      rw [e, arcsin_sin (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le, neg_neg]
    have hch : piChartC (u t) = t - π := by
      have hsum_ph : ∑ i, phase true (A i) C (u t) = -∑ i, x t i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by linarith [ex_i i]
      dsimp [piChartC, u]; rw [hsum_ph]; ring
    rw [hch] at hleft
    refine ⟨hwd.differentiableAt one_ne_zero, hleft.symm ▸ hch, ?_⟩
    have hx_eq : xhat t = x t := by ext i; dsimp [xhat]; rw [hleft, ex_i i]
    rw [hx_eq]; exact hmin
  have ex_E : energy true A C =ᶠ[𝓝 π] fun t => V true A C t (xhat t) := by
    filter_upwards [hmatch] with t H
    exact le_antisymm (energy_le i0 true A C t (Or.inl rfl) (xhat t)) (le_ciInf H.2.2)
  have hsm : ∀ᶠ t in 𝓝 π, ∀ i, DifferentiableAt ℝ (phase true (A i) C) (w (t - π)) := by
    rw [Filter.eventually_all]
    intro i
    have hwt_lim : Tendsto (fun t => w (t - π)) (𝓝 π) (𝓝 0) := by
      have h := hdw.continuousAt.tendsto.comp hshift
      rw [hw0] at h
      exact h
    apply hwt_lim.eventually
    exact ((phase_regular true (A i) C).1.eventually (by simp)).mono fun _ hz =>
      hz.differentiableAt one_ne_zero
  have he : ∀ᶠ t in 𝓝 π, HasDerivAt (energy true A C) (-(C * sin (w (t - π)))) t := by
    filter_upwards [hmatch, hsm, eventually_eventually_nhds.mpr ex_E] with t H hs eq
    have hd_x : ∀ i, DifferentiableAt ℝ (fun s => xhat s i) t := fun i =>
      (DifferentiableAt.comp (f := fun s => w (s - π)) (g := phase true (A i) C) t (hs i)
        (H.1.comp t ((differentiableAt_id).sub_const π))).neg
    have hres_eq : t - ∑ i, xhat t i = w (t - π) + π := by
      have hsum : ∑ i, xhat t i = -∑ i, phase true (A i) C (w (t - π)) := by
        simp [xhat, Finset.sum_neg_distrib]
      rw [hsum]
      have hch := H.2.1; dsimp [piChartC] at hch; linarith
    have hEnv := (envelope true xhat hd_x H.2.2).congr_of_eventuallyEq eq
    rw [hres_eq] at hEnv
    simpa [force, sin_add_pi, mul_neg] using hEnv
  refine ⟨he.mono fun _ h => h.differentiableAt,
    by simpa [hw0] using he.self_of_nhds, ?_⟩
  have hF : HasDerivAt (fun t => -(C * sin (w (t - π)))) (-(C * m0⁻¹)) π := by
    have hsub : HasDerivAt (fun t : ℝ => t - π) 1 π := by simpa using (hasDerivAt_id' π).sub_const π
    have hdw_pi : HasDerivAt w m0⁻¹ (π - π) := by rwa [sub_self]
    have hw' : HasDerivAt (fun t => w (t - π)) m0⁻¹ π := by
      have h := HasDerivAt.comp (h := fun t : ℝ => t - π) π hdw_pi hsub
      rwa [mul_one] at h
    have hsin' : HasDerivAt sin 1 (w (π - π)) := by rw [sub_self, hw0]; simpa using hasDerivAt_sin 0
    have hcomp := ((hsin'.comp π hw').const_mul C).fun_neg
    rwa [one_mul] at hcomp
  have hval : -(C * m0⁻¹) = -(C * susceptibility A C / (2 * susceptibility A C - C)) := by
    have hm0_eq : m0 = 2 - C * (susceptibility A C)⁻¹ := by
      dsimp [m0]; rw [hinv, mul_add, mul_inv_cancel₀ hc.ne']; ring
    rw [hm0_eq]
    have hne : 2 * susceptibility A C - C ≠ 0 := by linarith
    field_simp [hc.ne', hχ.ne', hne]
  rw [hval] at hF
  exact hF.congr_of_eventuallyEq (he.mono fun _ h => h.deriv)

end EnergyAndMinimizerBounds

/-! ## Headline Provenance Records -/

def quadratic_at_pi_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_158.quadratic_at_pi_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 222
    lineEnd := 226
    latexLabel := some "eq:Vecchia-Veneziano"
  }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

def hessian_eigenvalues_interlace_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_158.hessian_eigenvalues_interlace"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 222
    lineEnd := 226
    latexLabel := some "eq:Vecchia-Veneziano"
  }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

def stationary_q_sign_classification_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-09"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_158.stationary_q_sign_classification"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 232
    lineEnd := 241
    latexLabel := some "eq:options2"
  }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

def energy_diff_bounds_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_158.energy_diff_bounds"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 222
    lineEnd := 226
    latexLabel := some "eq:Vecchia-Veneziano"
  }
  assumptions := ["Ai:2025quf#ASSUMP-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

end
end LeanHEP.Topics.StrongCP.Extensions.T001_158
