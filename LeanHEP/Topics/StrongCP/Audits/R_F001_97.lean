/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Audits.R001_97

/-!
# R-F001-97. Adjacent orders near a zero and the Weyl basis phase

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_97

open Filter Topology Complex Matrix
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Audits.R001_97

noncomputable section

/-- At a simple real zero of J_d the denominator is nonzero throughout
a punctured neighborhood. The slope gives the limit after multiplication
by x − t, including when the adjacent numerator also vanishes. -/
theorem scaled_ratio (d : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {t : ℝ} (hz : besselJ d t = 0) (hd : deriv (besselJ d) t ≠ 0) :
    (∀ᶠ x : ℝ in 𝓝[≠] t, besselIC d (I * (x : ℂ)) ≠ 0) ∧
    Tendsto (fun x : ℝ => ((x - t : ℝ) : ℂ) *
      (besselIC (d + s) (I * (x : ℂ)) / besselIC d (I * (x : ℂ))))
      (𝓝[≠] t) (𝓝 (I * (s : ℂ) * ((besselJ (d + s) t / deriv (besselJ d) t : ℝ) : ℂ))) := by
  have hsl : Tendsto (fun x => besselJ d x / (x - t)) (𝓝[≠] t)
      (𝓝 (deriv (besselJ d) t)) := by
    have h : slope (besselJ d) t = fun x => besselJ d x / (x - t) := by
      funext x
      simp [slope_def_field, hz]
    rw [← h]
    exact (besselJ_hasDerivAt d t).differentiableAt.hasDerivAt.tendsto_slope
  constructor
  · filter_upwards [hsl.eventually_ne hd] with x hx
    have hn : besselJ d x ≠ 0 := fun h => hx (by simp [h])
    rw [besselIC_pure_imag]
    exact mul_ne_zero (zpow_ne_zero _ I_ne_zero) (ofReal_ne_zero.mpr hn)
  · have hn : Tendsto (besselJ (d + s)) (𝓝[≠] t) (𝓝 (besselJ (d + s) t)) :=
      (besselJ_hasDerivAt (d + s) t).continuousAt.continuousWithinAt
    have h := (tendsto_const_nhds (x := I * (s : ℂ))).mul (hn.div hsl hd).ofReal
    apply h.congr
    intro x
    change I * (s : ℂ) * ((besselJ (d + s) x / (besselJ d x / (x - t)) : ℝ) : ℂ) = _
    rw [(besselIC_ratio_pure_imag d hs x).1, div_div_eq_mul_div,
      mul_comm (besselJ (d + s) x) (x - t), mul_div_assoc, Complex.ofReal_mul]
    ring

/-- At every positive zero t of J_d and for either adjacent shift,
(x − t) times the quotient tends to −i as real x tends to t through
x ≠ t. The quotient at t is zero in Lean. -/
theorem positive_zero (d : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {t : ℝ} (ht : 0 < t) (hz : besselJ d t = 0) :
    let r := fun x : ℝ => besselIC (d + s) (I * (x : ℂ)) / besselIC d (I * (x : ℂ))
    r t = 0 ∧ (∀ᶠ x : ℝ in 𝓝[≠] t, besselIC d (I * (x : ℂ)) ≠ 0) ∧
    Tendsto (fun x : ℝ => ((x - t : ℝ) : ℂ) * r x) (𝓝[≠] t) (𝓝 (-I)) ∧
    ¬ ∃ L : ℂ, Tendsto r (𝓝[≠] t) (𝓝 L) := by
  intro r
  have hd : deriv (besselJ d) t ≠ 0 := by
    intro h
    obtain ⟨y, hy, hne⟩ := besselJ_exists_pos_ne_zero d
    exact hne (besselJ_eq_zero_of_double_zero d ht hz h y hy)
  obtain ⟨hn, hlim⟩ := scaled_ratio d hs hz hd
  have hval : besselJ (d + s) t / deriv (besselJ d) t = -(s : ℝ) := by
    rw [besselJ_step d hs ht.ne', hz, mul_zero, zero_sub, neg_div, mul_div_cancel_right₀ _ hd]
  rw [hval] at hlim
  have hcoef : I * (s : ℂ) * ((-(s : ℝ) : ℝ) : ℂ) = -I := by
    rcases hs with rfl | rfl <;> norm_num
  rw [hcoef] at hlim
  refine ⟨by simp [r, besselIC_pure_imag, hz], hn, hlim, ?_⟩
  rintro ⟨L, hL⟩
  have hx : Tendsto (fun x : ℝ => x - t) (𝓝[≠] t) (𝓝 0) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[≠] t) (𝓝 t) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.sub (tendsto_const_nhds (x := t))
  have he := tendsto_nhds_unique hlim (hx.ofReal.mul hL)
  simp at he

/-- At the origin, orders zero and two over the same order-one denominator
have different behavior. The lower ratio scaled by x tends to −2i while
the upper ratio itself tends to zero. -/
theorem origin_pair :
    Tendsto (fun x : ℝ => (x : ℂ) * (besselIC 0 (I * (x : ℂ)) /
      besselIC 1 (I * (x : ℂ)))) (𝓝[≠] 0) (𝓝 (-2 * I)) ∧
    Tendsto (fun x : ℝ => besselIC 2 (I * (x : ℂ)) /
      besselIC 1 (I * (x : ℂ))) (𝓝[≠] 0) (𝓝 0) := by
  have hd : deriv (besselJ 1) 0 = 1 / 2 := by
    rw [(besselJ_hasDerivAt 1 0).deriv]
    norm_num [besselJ_origin]
  have h := (scaled_ratio 1 (s := -1) (Or.inr rfl)
    (show besselJ 1 0 = 0 by simp [besselJ_origin]) (by norm_num [hd])).2
  have hcoef : I * ((-1 : ℤ) : ℂ) * ((besselJ (1 + -1) 0 / deriv (besselJ 1) 0 : ℝ) : ℂ)
      = -2 * I := by
    norm_num [hd, besselJ_origin]
    ring
  rw [hcoef] at h
  exact ⟨by simpa using h, adjacent_ratio_removable_at_origin.2.2.2⟩

/-- Matrices from CPlimits.tex lines 478–487 after the continuation at line 540. -/
def sourceMat : Fin 4 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  | 0 => fromBlocks 0 1 1 0
  | 1 => fromBlocks 0 (pauliMat 0) (-(pauliMat 0)) 0
  | 2 => fromBlocks 0 (pauliMat 1) (-(pauliMat 1)) 0
  | 3 => fromBlocks 0 (pauliMat 2) (-(pauliMat 2)) 0

/-- The diagonal unitary with lower phase i conjugates the source
matrices to the extension's matrices. Their time entries differ. -/
theorem weyl_phase :
    let U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
      fromBlocks 1 0 0 (I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ (∀ j, U * sourceMat j * Uᴴ = weylMat j) ∧
    sourceMat 0 (Sum.inl 0) (Sum.inr 0) = 1 ∧
    weylMat 0 (Sum.inl 0) (Sum.inr 0) = -I ∧ sourceMat 0 ≠ weylMat 0 := by
  intro U
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [U, fromBlocks_conjTranspose, fromBlocks_multiply, smul_smul,
      Complex.I_mul_I, fromBlocks_one]
  · simp [U, fromBlocks_conjTranspose, fromBlocks_multiply, smul_smul,
      Complex.I_mul_I, fromBlocks_one]
  · intro j
    fin_cases j <;> simp [U, sourceMat, weylMat, fromBlocks_conjTranspose,
      fromBlocks_multiply]
  · simp [sourceMat]
  · simp [weylMat]
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ => (M (Sum.inl 0) (Sum.inr 0)).re) h
    simp [sourceMat, weylMat] at he

end
end LeanHEP.Topics.StrongCP.Audits.R_F001_97
