/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_37

/-!
# Audit witness for `R001-37` (blind review of `T001-37`)

`T001-37` proves `genFun_exp_form_cos`: under subvolume convolution, absolute
slice summability, `g(n, 0) = δ_{n0}`, sector parity, right-differentiability in
`Ω`, and the first-harmonic hypothesis `h(φ) = A e^{iφ} + B e^{-iφ}`, the
generating function is `G(φ, Ω) = exp(2βΩ cos φ)` on `Ω ≥ 0`.

This file checks two things.

1. **Non-vacuity** (`exp_form_cos_hypotheses_satisfiable`). All hypotheses of
   `genFun_exp_form_cos` hold together for `diagModel 0` with `A = B = 0`. The
   file does not exhibit a solution with `β ≠ 0`.
2. **The first-harmonic hypothesis cannot be weakened to "no harmonics of order
   `≥ 2`"** (`no_higher_harmonics_insufficient`). For `c ≠ 0`, `diagModel c`
   satisfies every other hypothesis of `genFun_exp_form_cos`. Its `h` is the
   constant `c`, i.e. `c + 0·e^{iφ} + 0·e^{-iφ}`, with no harmonic of order
   `≥ 2`. Yet no real `β` gives `G(φ, Ω) = exp(2βΩ cos φ)`. So the extra input
   must also exclude the order-0 (constant) term: `h` must be a pure first
   harmonic. This contradicts the sentence in item 7 of the `T001-37` module
   docstring that "the *only* extra input needed beyond (3) and (4) is that `h`
   has no harmonics of order `≥ 2`".

- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_37

open LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.GenFun

theorem diag_genFun_fun (c φ : ℝ) :
    (fun Ω : ℝ => genFun (diagModel c) φ Ω) = fun Ω : ℝ => Complex.exp ((Ω : ℂ) * (c : ℂ)) :=
  funext (diagModel_genFun c φ)

theorem diag_hasDerivAt (c x : ℝ) :
    HasDerivAt (fun Ω : ℝ => Complex.exp ((Ω : ℂ) * (c : ℂ)))
      (Complex.exp ((x : ℂ) * (c : ℂ)) * (c : ℂ)) x := by
  have h1 : HasDerivAt (fun Ω : ℝ => (Ω : ℂ) * (c : ℂ)) (1 * (c : ℂ)) x :=
    ((hasDerivAt_id x).ofReal_comp).mul_const (c : ℂ)
  rw [one_mul] at h1
  exact h1.cexp

/-- `G(φ, ·)` for `diagModel c` is differentiable on the ray. -/
theorem diag_reg (c φ Ω : ℝ) :
    DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun (diagModel c) φ Ω) (Set.Ici 0) Ω := by
  rw [diag_genFun_fun]
  exact (diag_hasDerivAt c Ω).differentiableAt.differentiableWithinAt

/-- The exponent coefficient `h(φ)` of `diagModel c` is the constant `c`. -/
theorem diag_genFunH (c φ : ℝ) : genFunH (diagModel c) φ = (c : ℂ) := by
  unfold genFunH
  rw [diag_genFun_fun, ((diag_hasDerivAt c 0).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr le_rfl))]
  simp

/-- **Non-vacuity.** All hypotheses of `genFun_exp_form_cos` hold for
`diagModel 0` with `A = B = 0`. -/
theorem exp_form_cos_hypotheses_satisfiable :
    ∃ (g : ℤ → ℝ → ℝ) (A B : ℂ), SubvolumeConvolution g ∧
      (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖) ∧
      (∀ n : ℤ, g n 0 = if n = 0 then 1 else 0) ∧
      (∀ n Ω, g (-n) Ω = g n Ω) ∧
      (∀ (φ Ω : ℝ), 0 ≤ Ω →
        DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun g φ Ω) (Set.Ici 0) Ω) ∧
      (∀ φ : ℝ, genFunH g φ = A * Complex.exp (Complex.I * (φ : ℂ)) +
        B * Complex.exp (Complex.I * (-(φ : ℂ)))) :=
  ⟨diagModel 0, 0, 0, diagModel_convolution 0, fun Ω _ => diagModel_slice_summable 0 Ω,
    diagModel_normalization 0, fun n Ω => diagModel_parity 0 n Ω,
    fun φ Ω _ => diag_reg 0 φ Ω, fun φ => by rw [diag_genFunH]; simp⟩

/-- **The first-harmonic hypothesis cannot be weakened to "no harmonics of
order `≥ 2`".** For `c ≠ 0`, `diagModel c` satisfies convolution, slice
summability, normalization, parity and right-differentiability. Its exponent
coefficient is `h(φ) = c + 0·e^{iφ} + 0·e^{-iφ}`, with no harmonic of order
`≥ 2`. Yet no real `β` gives `G(φ, Ω) = exp(2βΩ cos φ)` on `Ω ≥ 0`. -/
theorem no_higher_harmonics_insufficient {c : ℝ} (hc : c ≠ 0) :
    SubvolumeConvolution (diagModel c) ∧
      (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖diagModel c n Ω‖) ∧
      (∀ n : ℤ, diagModel c n 0 = if n = 0 then 1 else 0) ∧
      (∀ n Ω, diagModel c (-n) Ω = diagModel c n Ω) ∧
      (∀ (φ Ω : ℝ), 0 ≤ Ω →
        DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun (diagModel c) φ Ω) (Set.Ici 0) Ω) ∧
      (∀ φ : ℝ, genFunH (diagModel c) φ = (c : ℂ) + 0 * Complex.exp (Complex.I * (φ : ℂ)) +
        0 * Complex.exp (Complex.I * (-(φ : ℂ)))) ∧
      ¬ ∃ β : ℝ, ∀ (φ Ω : ℝ), 0 ≤ Ω →
        genFun (diagModel c) φ Ω = Complex.exp ((Ω : ℂ) * 2 * (β : ℂ) * (Real.cos φ : ℂ)) := by
  refine ⟨diagModel_convolution c, fun Ω _ => diagModel_slice_summable c Ω,
    diagModel_normalization c, fun n Ω => diagModel_parity c n Ω,
    fun φ Ω _ => diag_reg c φ Ω, fun φ => by rw [diag_genFunH]; simp, ?_⟩
  rintro ⟨β, hβ⟩
  have h := hβ (Real.pi / 2) 1 zero_le_one
  rw [diagModel_genFun, Real.cos_pi_div_two] at h
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  rw [← Complex.ofReal_exp, Complex.ofReal_eq_one, Real.exp_eq_one_iff] at h
  exact hc h

end LeanHEP.Topics.StrongCP.Audits.R001_37
