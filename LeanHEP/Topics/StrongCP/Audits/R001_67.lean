/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_67

/-!
# A non-degenerate four-state witness for the winding-parity model (R001-67)

Ai:2024cnp#CLAIM-07, `reply_to_recents.tex` L137–141. Review of T001-67.

The two-state examples of T001-67 are degenerate in two ways. At a generic
angle the orthogonal-partner theorem is witnessed only with `H = id`. On `ℂ²`
this cannot be avoided: there `H` must commute with a shift with distinct
eigenvalues and with the swap, so `H` is a scalar. At `θ ∈ πℤ` the shift is
`±id`.

Here we take two energy levels `0` and `1`, each a doublet of opposite winding
phases. Ordinary parity swaps the two phases within each level. Then

* `Model` holds for every `θ`, with `[H, P] = 0` on the whole space.
* Neither `H` nor the shift (for `θ ∉ πℤ`) is a scalar.
* For `θ ∉ πℤ` every hypothesis of `orthogonal_partner` holds at the level-1
  sector state. The conclusion is that it has no definite parity and that its
  parity image is an orthogonal partner at the same energy in sector `-θ`.

Review R001-67 by @arossia94, claude-opus-5-5, low effort.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_67

open LeanHEP.Topics.StrongCP.WindingParity LeanHEP.Topics.StrongCP.CommonBlochAngle Complex
open scoped InnerProductSpace ComplexConjugate

noncomputable section

abbrev E4 := EuclideanSpace ℂ (Fin 4)

/-- Diagonal operator on `ℂ⁴`. -/
def diag4 (s : Fin 4 → ℂ) : E4 →ₗ[ℂ] E4 where
  toFun x := WithLp.toLp 2 (fun i => s i * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp; ring

/-- Ordinary parity: swap coordinates `0 ↔ 1` and `2 ↔ 3`. -/
def par4 : E4 →ₗ[ℂ] E4 where
  toFun x := WithLp.toLp 2 (fun i => x (![1, 0, 3, 2] i))
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

/-- Two energy levels, `0` on coordinates `0, 1` and `1` on coordinates `2, 3`. -/
def ham4 : E4 →ₗ[ℂ] E4 := diag4 ![0, 0, 1, 1]

/-- Winding shift with phases `θ, -θ` inside each level. -/
def shift4 (θ : ℝ) : E4 →ₗ[ℂ] E4 :=
  diag4 ![phase θ, phase (-θ), phase θ, phase (-θ)]

def f0 : E4 := EuclideanSpace.single 0 1
def f2 : E4 := EuclideanSpace.single 2 1

lemma ham4_symmetric : ham4.IsSymmetric := by
  intro x y
  simp [ham4, diag4, PiLp.inner_apply, Fin.sum_univ_four]

lemma shift4_unitary (θ : ℝ) : PreservesInner (shift4 θ) := by
  intro x y
  have ha (t : ℝ) (u v : ℂ) : (phase t * u) * (conj (phase t) * conj v) = u * conj v := by
    rw [mul_mul_mul_comm, mul_comm (phase t), phase_conj, one_mul]
  simp [shift4, diag4, PiLp.inner_apply, Fin.sum_univ_four, ha]

lemma par4_unitary : PreservesInner par4 := by
  intro x y
  simp [par4, PiLp.inner_apply, Fin.sum_univ_four]
  ring

lemma par4_invol (x : E4) : par4 (par4 x) = x := by
  ext i
  fin_cases i <;> simp [par4]

lemma shift4_reverse (θ : ℝ) (x : E4) :
    shift4 θ (par4 (shift4 θ x)) = par4 x := by
  ext i
  fin_cases i <;> simp [shift4, diag4, par4, phase_neg, phase_ne]

lemma ham4_shift4 (θ : ℝ) (x : E4) : ham4 (shift4 θ x) = shift4 θ (ham4 x) := by
  ext i
  fin_cases i <;> simp [ham4, shift4, diag4]

lemma ham4_par4 (x : E4) : ham4 (par4 x) = par4 (ham4 x) := by
  ext i
  fin_cases i <;> simp [ham4, par4, diag4]

theorem model4 (θ : ℝ) : Model ham4 (shift4 θ) par4 :=
  ⟨ham4_symmetric, shift4_unitary θ, par4_unitary, par4_invol,
    shift4_reverse θ, ham4_shift4 θ⟩

lemma f2_ne_zero : f2 ≠ 0 := by
  intro h
  have := congrArg (fun x : E4 => x 2) h
  simp [f2] at this

lemma ham4_f0 : ham4 f0 = (0 : ℂ) • f0 := by
  ext i
  fin_cases i <;> simp [ham4, diag4, f0]

lemma ham4_f2 : ham4 f2 = (1 : ℂ) • f2 := by
  ext i
  fin_cases i <;> simp [ham4, diag4, f2]

lemma shift4_f2 (θ : ℝ) : shift4 θ f2 = phase θ • f2 := by
  ext i
  fin_cases i <;> simp [shift4, diag4, f2]

/-- `H` has two distinct eigenvalues, so it is not a scalar. -/
theorem ham4_not_scalar : ¬ ∃ c : ℂ, ∀ x, ham4 x = c • x := by
  rintro ⟨c, hc⟩
  have h0 := congrArg (fun x : E4 => x 0) ((hc f0).symm.trans ham4_f0)
  have h2 := congrArg (fun x : E4 => x 2) ((hc f2).symm.trans ham4_f2)
  simp [f0, f2] at h0 h2
  rw [h0] at h2
  exact zero_ne_one h2

/-- Outside `πℤ` the shift has two distinct eigenvalues, so it is not a scalar. -/
theorem shift4_not_scalar (θ : ℝ) (hθ : ¬ ∃ n : ℤ, θ = n * Real.pi) :
    ¬ ∃ c : ℂ, ∀ x, shift4 θ x = c • x := by
  rintro ⟨c, hc⟩
  have h0 := congrArg (fun x : E4 => x 0) (hc f0)
  have h1 := congrArg (fun x : E4 => x 1) (hc (EuclideanSpace.single 1 1))
  simp [shift4, diag4, f0] at h0 h1
  exact hθ ((phase_real_iff θ).mp (h0.trans h1.symm))

/-- Non-degenerate witness: all hypotheses of `orthogonal_partner` hold with a
non-scalar `H`, a non-scalar shift, and `[H, P] = 0` globally, at every
`θ ∉ πℤ`. -/
theorem nondegenerate_partner (θ : ℝ) (hθ : ¬ ∃ n : ℤ, θ = n * Real.pi) :
    Model ham4 (shift4 θ) par4 ∧ (∀ x, ham4 (par4 x) = par4 (ham4 x)) ∧
    (¬ ∃ c : ℂ, ∀ x, ham4 x = c • x) ∧ (¬ ∃ c : ℂ, ∀ x, shift4 θ x = c • x) ∧
    (¬ Definite par4 f2 ∧ par4 f2 ≠ 0 ∧ ham4 (par4 f2) = (1 : ℂ) • par4 f2 ∧
      shift4 θ (par4 f2) = phase (-θ) • par4 f2 ∧ ⟪f2, par4 f2⟫_ℂ = 0) :=
  ⟨model4 θ, ham4_par4, ham4_not_scalar, shift4_not_scalar θ hθ,
    orthogonal_partner (model4 θ) f2_ne_zero ham4_f2 (shift4_f2 θ) (ham4_par4 f2) hθ⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_67
