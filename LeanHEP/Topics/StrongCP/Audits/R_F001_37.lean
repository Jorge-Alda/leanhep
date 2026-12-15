/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_37

/-!
# A derivative check on the corrected first-harmonic condition

F001-37 gives a sufficient condition for the cosine generating function.
Here we check the reverse implication directly at zero volume. Equality
on the nonnegative ray suffices. No exchange of a derivative and a sum
or recovery of individual Fourier coefficients is needed.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_37

open LeanHEP.Topics.StrongCP.GenFun

/-- Recover the generator at one fixed angle, even with no information at
negative volumes. This also keeps the sign of a negative real exponent. -/
theorem ray_generator (g : ℤ → ℝ → ℝ) (φ : ℝ) (a : ℂ)
    (h : ∀ t : ℝ, 0 ≤ t → genFun g φ t = Complex.exp ((t : ℂ) * a)) :
    genFunH g φ = a := by
  have hd : HasDerivAt (fun t : ℝ => (t : ℂ) * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const a
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * a)) a 0 := by
    simpa using hd.cexp
  unfold genFunH
  calc
    _ = derivWithin (fun t : ℝ => Complex.exp ((t : ℂ) * a)) (Set.Ici 0) 0 :=
      derivWithin_congr (fun t ht => h t ht) (h 0 le_rfl)
    _ = a := he.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr le_rfl))

/-- The same real β must supply both coefficients at every angle. -/
theorem pure_modes_of_cosine (g : ℤ → ℝ → ℝ) (β : ℝ)
    (h : ∀ φ t : ℝ, 0 ≤ t →
      genFun g φ t = Complex.exp ((t : ℂ) * 2 * (β : ℂ) * (Real.cos φ : ℂ))) (φ : ℝ) :
    genFunH g φ = (β : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) +
      (β : ℂ) * Complex.exp (Complex.I * (-(φ : ℂ))) := by
  rw [← mul_add, exp_add_exp_neg]
  apply ray_generator
  intro t ht
  rw [h φ t ht]
  congr 1
  ring

/-- A nonzero constant offset remains visible even with a nonzero first
harmonic. At π/2 the two pure modes cancel for every β. -/
theorem offset_detected (g : ℤ → ℝ → ℝ) (c : ℂ) (hc : c ≠ 0) (b : ℝ)
    (hh : ∀ φ : ℝ, genFunH g φ = c + 2 * (b : ℂ) * (Real.cos φ : ℂ)) :
    ¬ ∃ β : ℝ, ∀ φ t : ℝ, 0 ≤ t →
      genFun g φ t = Complex.exp ((t : ℂ) * 2 * (β : ℂ) * (Real.cos φ : ℂ)) := by
  rintro ⟨β, h⟩
  have hp := pure_modes_of_cosine g β h (Real.pi / 2)
  rw [hh, ← mul_add, exp_add_exp_neg, Real.cos_pi_div_two] at hp
  exact hc (by simpa using hp)

/-- A normalized and summable convolution family with strictly negative
generator. Its value at unit volume is positive and strictly below one. -/
theorem negative_offset :
    genFunH (diagModel (-1)) (Real.pi / 2) = -1 ∧
    0 < (genFun (diagModel (-1)) 0 1).re ∧
    (genFun (diagModel (-1)) 0 1).re < 1 := by
  constructor
  · apply ray_generator
    intro t _
    simp [diagModel_genFun]
  · rw [diagModel_genFun, Complex.ofReal_one, one_mul, ← Complex.ofReal_exp,
      Complex.ofReal_re]
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩

end LeanHEP.Topics.StrongCP.Audits.R_F001_37
