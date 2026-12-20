import LeanHEP.Topics.StrongCP.Extensions.T001_97

/-!
# Denominator zeros of the adjacent-order ratio on the imaginary axis

The discussion of `besselIC_ratio_pure_imag` in T001-97 describes denominator
zeros as poles. The behavior at the origin depends on the orders. We test the
pair of orders one and two at the origin and use the neighboring-order
recurrence at positive simple zeros.

R001-97 review of T001-97. Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_97

open Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_97

noncomputable section

/-- At the origin the cosine integral equals one in order zero and vanishes in every other order. -/
theorem besselJ_origin (d : ℤ) : besselJ d 0 = if d = 0 then 1 else 0 := by
  rw [← GenFun.besselI_at_zero]
  simp [besselJ, besselI, coeff, kernel, div_eq_inv_mul]

/-- At the origin both complex Bessel values of orders one and two vanish.
On the punctured imaginary axis the order-one denominator is eventually
nonzero and the order-two over order-one quotient tends to zero. -/
theorem adjacent_ratio_removable_at_origin :
    besselIC 1 0 = 0 ∧ besselIC 2 0 = 0 ∧
    (∀ᶠ x : ℝ in 𝓝[≠] 0, besselIC 1 (Complex.I * (x : ℂ)) ≠ 0) ∧
    Tendsto (fun x : ℝ => besselIC 2 (Complex.I * (x : ℂ)) /
      besselIC 1 (Complex.I * (x : ℂ))) (𝓝[≠] 0) (𝓝 0) := by
  have hsl (d : ℤ) (hd : d ≠ 0) :
      slope (besselJ d) 0 = fun x : ℝ => besselJ d x / x := by
    funext x
    simp [slope_def_field, besselJ_origin, hd]
  have h₁ : Tendsto (fun x : ℝ => besselJ 1 x / x) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    simpa [hsl 1 (by decide), besselJ_origin] using (besselJ_hasDerivAt 1 0).tendsto_slope
  have h₂ : Tendsto (fun x : ℝ => besselJ 2 x / x) (𝓝[≠] 0) (𝓝 0) := by
    simpa [hsl 2 (by decide), besselJ_origin] using (besselJ_hasDerivAt 2 0).tendsto_slope
  have hn : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hr : Tendsto (fun x : ℝ => besselJ 2 x / besselJ 1 x) (𝓝[≠] 0) (𝓝 0) := by
    have h := h₂.div h₁ hn
    simp only [zero_div] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_div_div_cancel_right₀ (show x ≠ 0 from hx) _ _
  have hzero (d : ℤ) (hd : d ≠ 0) : besselIC d 0 = 0 := by
    simpa [GenFun.besselI_at_zero, hd] using besselIC_ofReal d 0
  refine ⟨hzero 1 (by decide), hzero 2 (by decide), ?_, ?_⟩
  · filter_upwards [h₁.eventually_ne hn] with x hx
    have hJ : besselJ 1 x ≠ 0 := fun h => hx (by simp [h])
    simpa [besselIC_pure_imag] using hJ
  · have h := (tendsto_const_nhds (x := Complex.I)).mul hr.ofReal
    simp only [Complex.ofReal_zero, mul_zero] at h
    apply h.congr
    intro x
    simpa using (besselIC_ratio_pure_imag 1 (s := 1) (Or.inl rfl) x).1.symm

/-- In every interval `(a, a + 2π)` with `a > 2|d|`, the denominator
vanishes somewhere with a nonzero adjacent numerator for either fixed shift.
Lean assigns the quotient the value zero there. -/
theorem nonzero_over_zero_in_interval (d : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {a : ℝ} (ha : 2 * |(d : ℝ)| < a) :
    ∃ x ∈ Set.Ioo a (a + 2 * Real.pi),
      besselIC d (Complex.I * (x : ℂ)) = 0 ∧
      besselIC (d + s) (Complex.I * (x : ℂ)) ≠ 0 ∧
      besselIC (d + s) (Complex.I * (x : ℂ)) / besselIC d (Complex.I * (x : ℂ)) = 0 := by
  obtain ⟨x, hx, hJ, hJ'⟩ := besselJ_exists_simple_zero d ha
  have hxpos : 0 < x := lt_trans (lt_of_le_of_lt (by positivity) ha) hx.1
  have hnext : besselJ (d + s) x ≠ 0 := by
    rw [besselJ_step d hs hxpos.ne', hJ, mul_zero, zero_sub]
    rcases hs with rfl | rfl <;> simpa using hJ'
  have hden : besselIC d (Complex.I * (x : ℂ)) = 0 := by simp [besselIC_pure_imag, hJ]
  refine ⟨x, hx, hden, ?_, by rw [hden, div_zero]⟩
  rw [besselIC_pure_imag]
  exact mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hnext)

/-- Literature regime motivating the imaginary-axis ratio in T001-97. -/
def ratioBoundaryProvenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Audits.R001_97.adjacent_ratio_removable_at_origin"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_97
