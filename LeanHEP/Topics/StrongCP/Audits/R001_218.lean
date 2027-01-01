import LeanHEP.Topics.StrongCP.Extensions.T001_218

/-!
# Adversarial Review Witness for `R001-218` (Target: `T001-218`)

Non-vacuity on a 2×2 Hermitian `blochMatrix` with spectral gap and ratio rate,
antipodal-eigenvalue parity oscillation, polynomial-to-Fourier bridge for
`walkPolynomial` / `walkSymbol`, full-sequence non-convergence and double-saddle
prefactor for the `parityWalk_*` (`Real.cos`) theorems, and degenerate-parameter /
totalization witnesses for `LeanHEP.Topics.StrongCP.Extensions.T001_218`.

Reviewed by @Jorge-Alda, model gemini-4-neon, effort xhigh.
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_218

open Filter MeasureTheory Set Real Polynomial
open scoped Topology BigOperators Matrix
open LeanHEP.Topics.StrongCP.Extensions.T001_218

/-- The diagonal 2×2 complex matrix with real entries `x, y` is Hermitian. -/
lemma diag2_isHermitian (x y : ℝ) :
    (Matrix.diagonal ![(x : ℂ), (y : ℂ)]).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]

/-- Spectral and weight identities for any 2×2 Hermitian matrix equal to `diag(x, y)`
and diagonal observable `B = diag(b₀, b₁)`:
1. Every eigenvalue of `A` equals `x` or `y`;
2. `∑ i, ‖bandWeight hA B i‖ ≤ ‖b₀‖ + ‖b₁‖` (uniformly in `x, y`, including `x = y`);
3. Whenever `x ≠ y`, there is a unique index `i₀ : Fin 2` with `hA.eigenvalues i₀ = x`,
   `bandWeight hA B i₀ = b₀`, and for every `i ≠ i₀`, `hA.eigenvalues i = y`. -/
lemma diag2_spectral_and_weights {A : Matrix (Fin 2) (Fin 2) ℂ} {x y : ℝ}
    (hA_eq : A = Matrix.diagonal ![(x : ℂ), (y : ℂ)])
    (hA : A.IsHermitian) (b₀ b₁ : ℂ) :
    (∀ i : Fin 2, hA.eigenvalues i = x ∨ hA.eigenvalues i = y) ∧
    (∑ i : Fin 2, ‖bandWeight hA (Matrix.diagonal ![b₀, b₁]) i‖ ≤ ‖b₀‖ + ‖b₁‖) ∧
    (x ≠ y → ∃ i₀ : Fin 2,
      hA.eigenvalues i₀ = x ∧
      bandWeight hA (Matrix.diagonal ![b₀, b₁]) i₀ = b₀ ∧
      ∀ i : Fin 2, i ≠ i₀ → hA.eigenvalues i = y) := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![b₀, b₁]
  let U : Matrix (Fin 2) (Fin 2) ℂ := (hA.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
  have hU_left : star U * U = 1 := by
    simp [U]
  have hU_right : U * star U = 1 := by
    simp [U]
  have hAU : A * U = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    calc A * U
        = (U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U) * U := by
          simpa [U] using congrArg (· * U) hs
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * (star U * U) := by
          simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by rw [hU_left, Matrix.mul_one]
  have hcol_norm (i : Fin 2) :
      star (U 0 i) * U 0 i + star (U 1 i) * U 1 i = 1 := by
    have h := congrFun (congrFun hU_left i) i
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] using h
  have hrow_norm (a : Fin 2) :
      ‖U a 0‖ ^ 2 + ‖U a 1‖ ^ 2 = 1 := by
    have h := congrFun (congrFun hU_right a) a
    have hre := congrArg Complex.re h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.add_re] at hre
    have hterm (j : Fin 2) : (U a j * star (U a j)).re = ‖U a j‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hterm 0, hterm 1] at hre
    exact hre
  have heig_eq0 (i : Fin 2) : (x : ℂ) * U 0 i = (hA.eigenvalues i : ℂ) * U 0 i := by
    have h := congrFun (congrFun hAU 0) i
    have hL : (A * U) 0 i = (Matrix.diagonal ![(x : ℂ), (y : ℂ)] * U) 0 i := by rw [hA_eq]
    rw [hL] at h
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] using h
  have heig_eq1 (i : Fin 2) : (y : ℂ) * U 1 i = (hA.eigenvalues i : ℂ) * U 1 i := by
    have h := congrFun (congrFun hAU 1) i
    have hL : (A * U) 1 i = (Matrix.diagonal ![(x : ℂ), (y : ℂ)] * U) 1 i := by rw [hA_eq]
    rw [hL] at h
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] using h
  have hbw_formula (i : Fin 2) :
      bandWeight hA B i =
        b₀ * (star (U 0 i) * U 0 i) + b₁ * (star (U 1 i) * U 1 i) := by
    unfold bandWeight
    simp only [B, U, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.star_apply, Fin.isValue]
    simp
    ring
  have hspec : ∀ i : Fin 2, hA.eigenvalues i = x ∨ hA.eigenvalues i = y := by
    intro i
    by_cases h0 : U 0 i = 0
    · have h1 : U 1 i ≠ 0 := by
        intro h1
        have hc := hcol_norm i
        rw [h0, h1] at hc
        norm_num at hc
      right
      have h := mul_right_cancel₀ h1 (heig_eq1 i).symm
      exact Complex.ofReal_injective h
    · left
      have h := mul_right_cancel₀ h0 (heig_eq0 i).symm
      exact Complex.ofReal_injective h
  have hW_bound : ∑ i : Fin 2, ‖bandWeight hA B i‖ ≤ ‖b₀‖ + ‖b₁‖ := by
    have hterm (i : Fin 2) :
        ‖bandWeight hA B i‖ ≤ ‖b₀‖ * ‖U 0 i‖ ^ 2 + ‖b₁‖ * ‖U 1 i‖ ^ 2 := by
      rw [hbw_formula i]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_star, sq]
      exact le_rfl
    calc ∑ i : Fin 2, ‖bandWeight hA B i‖
        ≤ ∑ i : Fin 2, (‖b₀‖ * ‖U 0 i‖ ^ 2 + ‖b₁‖ * ‖U 1 i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ‖b₀‖ * (‖U 0 0‖ ^ 2 + ‖U 0 1‖ ^ 2) + ‖b₁‖ * (‖U 1 0‖ ^ 2 + ‖U 1 1‖ ^ 2) := by
          simp only [Fin.sum_univ_two]; ring
      _ = ‖b₀‖ + ‖b₁‖ := by rw [hrow_norm 0, hrow_norm 1, mul_one, mul_one]
  refine ⟨hspec, hW_bound, ?_⟩
  intro hxy
  have htr : (hA.eigenvalues 0 : ℂ) + (hA.eigenvalues 1 : ℂ) = (x : ℂ) + (y : ℂ) := by
    have ht := fixedAngle_spectral_sum hA 1 1
    simp only [one_mul, pow_one, Fin.sum_univ_two] at ht
    have htrA : A.trace = (x : ℂ) + (y : ℂ) := by
      rw [hA_eq]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hbw1 (i : Fin 2) : bandWeight hA 1 i = 1 := by
      unfold bandWeight
      simp [U, hU_left]
    rw [htrA, hbw1 0, hbw1 1, one_mul, one_mul] at ht
    exact ht.symm
  have htrR : hA.eigenvalues 0 + hA.eigenvalues 1 = x + y := by
    exact Complex.ofReal_injective (by simpa using htr)
  have hbw_of_x (i : Fin 2) (hi : hA.eigenvalues i = x) : bandWeight hA B i = b₀ := by
    have h1 : U 1 i = 0 := by
      have h := heig_eq1 i
      rw [hi] at h
      have hsub : ((y : ℂ) - (x : ℂ)) * U 1 i = 0 := by linear_combination h
      have hne : (y : ℂ) - (x : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne hxy.symm)
      exact (mul_eq_zero.mp hsub).resolve_left hne
    have hc := hcol_norm i
    rw [h1, star_zero, mul_zero, add_zero] at hc
    rw [hbw_formula i, h1, star_zero, mul_zero, mul_zero, add_zero, hc, mul_one]
  rcases hspec 0 with h0x | h0y
  · refine ⟨0, h0x, hbw_of_x 0 h0x, ?_⟩
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · change hA.eigenvalues 1 = y
      linarith
  · have h1x : hA.eigenvalues 1 = x := by linarith
    refine ⟨1, h1x, hbw_of_x 1 h1x, ?_⟩
    intro i hi
    fin_cases i
    · exact h0y
    · exact (hi rfl).elim

/-- Concrete 2×2 `blochMatrix` non-vacuity and ratio-rate witness for
`blochMatrix_isHermitian`, `fixedWinding_asymptotic`, and `normalized_winding_ratio_rate`.

Takes `onsite = diag(3, 1)` and `hop 0 = diag(1, 0)` on `Fin 2`, yielding the Hermitian
Bloch transfer symbol `T(t) = blochMatrix onsite hop t = diag(3 + 2 cos t, 1)` with
dominant band `5 * ((3 + 2 cos t) / 5)` (`ρ = 5, h = 2/5`), spectral gap `r = 3 < 5`
for all omitted `(t, i)` (both the subleading band `1` on `[-π/2, π/2]` and all bands
on `[-π, π] \ [-π/2, π/2]`), observable `B(t) = diag(2 + cos t, 7)` (`a(0) = 3`), and
uninserted weight `1` (`b(0) = 1`). For every fixed integer winding `n : ℤ`:
1. `T(t)` is Hermitian for all `t : ℝ`;
2. `√N • (windingCoefficient n (tr(B T^N)) / 5^N)` converges to `3 * √(5 / (4π))` at rate `O(1/N)`;
3. `windingCoefficient n (tr(T^N))` is eventually nonzero and the normalized fixed-winding
   expectation `windingCoefficient n (tr(B T^N)) / windingCoefficient n (tr(T^N))` converges
   to `3` at rate `O(1/N)`. -/
theorem two_by_two_blochMatrix_nonvacuity_and_ratio_witness (n : ℤ) :
    let onsite : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 : ℂ), 1]
    let hop : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![Matrix.diagonal ![(1 : ℂ), 0]]
    let T : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => blochMatrix onsite hop t
    let B : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t => Matrix.diagonal ![(2 + (Real.cos t : ℂ)), 7]
    (∀ t : ℝ, (T t).IsHermitian) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ‖Real.sqrt N • (windingCoefficient n (fun t => (B t * T t ^ N).trace) / (5 : ℂ) ^ N) -
        ((Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) * 3‖ ≤ C / N) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      windingCoefficient n (fun t => (1 * T t ^ N).trace) ≠ 0 ∧
      ‖windingCoefficient n (fun t => (B t * T t ^ N).trace) /
          windingCoefficient n (fun t => (1 * T t ^ N).trace) - 3‖ ≤ C / N) := by
  intro onsite hop T B
  have honsite : onsite.IsHermitian := by
    simpa [onsite] using diag2_isHermitian 3 1
  have hT_herm : ∀ t : ℝ, (T t).IsHermitian := fun t => blochMatrix_isHermitian honsite hop t
  have hT_diag (t : ℝ) : T t = Matrix.diagonal ![(walkSymbol t : ℂ), ((1 : ℝ) : ℂ)] := by
    have hconj : (starRingEnd ℂ) (Complex.exp ((t : ℂ) * Complex.I)) =
        Complex.exp (-(t : ℂ) * Complex.I) := by
      rw [← Complex.exp_conj]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, blochMatrix, onsite, hop, walkSymbol_fourier, mul_comm Complex.I (t : ℂ), hconj]
    ring
  have hdiag_spec (t : ℝ) :=
    diag2_spectral_and_weights (hT_diag t) (hT_herm t) (2 + (Real.cos t : ℂ)) 7
  -- Central arc R = π/2: on [-π/2, π/2], walkSymbol t ≥ 3 > 1, so top eigenvalue is simple
  have hws_ge3 (t : ℝ) (ht : t ∈ Icc (-(π / 2)) (π / 2)) : 3 ≤ walkSymbol t := by
    unfold walkSymbol
    have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ht
    linarith
  have hws_ne1 (t : ℝ) (ht : t ∈ Icc (-(π / 2)) (π / 2)) : walkSymbol t ≠ 1 := by
    linarith [hws_ge3 t ht]
  let j : ℝ → Fin 2 := fun t =>
    if ht : t ∈ Icc (-(π / 2)) (π / 2) then
      Classical.choose ((hdiag_spec t).2.2 (hws_ne1 t ht))
    else 0
  let w : ℝ → ℝ := fun t => walkSymbol t / 5
  let a : ℝ → ℂ := fun t => 2 + (Real.cos t : ℂ)
  have hw_cd : ContDiff ℝ 4 w := by unfold w walkSymbol; fun_prop
  have ha_cd : ContDiff ℝ 2 a := by
    unfold a
    exact contDiff_const.add (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos)
  have hw_even : ∀ t, w (-t) = w t := fun t => by simp [w, walkSymbol]
  have hw_0 : w 0 = 1 := by norm_num [w, walkSymbol]
  have hw_curv : iteratedDeriv 2 w 0 = -(2 / 5 : ℝ) := by
    rw [show w = (walkSymbol · / 5) by rfl, iteratedDeriv_div_const]
    have h := walkSymbol_curvature
    norm_num [iteratedDeriv_succ, h]
  have hw_strict : ∀ t ∈ Ioc 0 (π / 2), |w t| < 1 := by
    intro t ht
    have hl := walkSymbol_lower t
    have hcos := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ ht.1
    rw [Real.cos_zero] at hcos
    unfold w
    rw [abs_of_pos (div_pos (by linarith) (by norm_num)), div_lt_one (by norm_num)]
    unfold walkSymbol
    linarith
  have he_match : ∀ t ∈ Icc (-(π / 2)) (π / 2), (hT_herm t).eigenvalues (j t) = 5 * w t := by
    intro t ht
    have hj_spec := Classical.choose_spec ((hdiag_spec t).2.2 (hws_ne1 t ht))
    have hjt : j t = Classical.choose ((hdiag_spec t).2.2 (hws_ne1 t ht)) := dite_eq_left ht
    rw [hjt, hj_spec.1]
    dsimp [w]; ring
  have hov_B : ∀ t ∈ Icc (-(π / 2)) (π / 2), bandWeight (hT_herm t) (B t) (j t) = a t := by
    intro t ht
    have hj_spec := Classical.choose_spec ((hdiag_spec t).2.2 (hws_ne1 t ht))
    have hjt : j t = Classical.choose ((hdiag_spec t).2.2 (hws_ne1 t ht)) := dite_eq_left ht
    rw [hjt]
    exact hj_spec.2.1
  have hov_one : ∀ t ∈ Icc (-(π / 2)) (π / 2), bandWeight (hT_herm t) 1 (j t) = 1 := by
    intro t _
    simp [bandWeight]
  have hgap : ∀ t ∈ Icc (-π) π, ∀ i, (t ∈ Icc (-(π / 2)) (π / 2) → i ≠ j t) →
      |(hT_herm t).eigenvalues i| ≤ 3 := by
    intro t ht i hi
    by_cases hmem : t ∈ Icc (-(π / 2)) (π / 2)
    · have hj_spec := Classical.choose_spec ((hdiag_spec t).2.2 (hws_ne1 t hmem))
      have hjt : j t = Classical.choose ((hdiag_spec t).2.2 (hws_ne1 t hmem)) := dite_eq_left hmem
      have hne : i ≠ Classical.choose ((hdiag_spec t).2.2 (hws_ne1 t hmem)) := hjt ▸ hi hmem
      rw [hj_spec.2.2 i hne]
      norm_num
    · rcases (hdiag_spec t).1 i with hix | hiy
      · rw [hix]
        have hcos_nonpos : Real.cos t ≤ 0 := by
          have hlt : π / 2 < t ∨ t < -(π / 2) := by
            by_contra h
            push Not at h
            exact hmem ⟨h.2, h.1⟩
          rcases hlt with hpos | hneg
          · exact Real.cos_nonpos_of_pi_div_two_le_of_le hpos.le (by linarith [ht.2, Real.pi_pos])
          · rw [← Real.cos_neg]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [ht.1, Real.pi_pos])
        have hlo := walkSymbol_lower t
        rw [abs_of_nonneg (by linarith)]
        unfold walkSymbol
        linarith
      · rw [hiy]; norm_num
  have hW_B : ∀ t ∈ Icc (-π) π, ∑ i, ‖bandWeight (hT_herm t) (B t) i‖ ≤ 10 := by
    intro t _
    refine (hdiag_spec t).2.1.trans ?_
    have h1 : ‖(2 : ℂ) + (Real.cos t : ℂ)‖ ≤ 3 := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith [Real.abs_cos_le_one t]
    have h7 : ‖(7 : ℂ)‖ = 7 := by norm_num
    linarith
  have hW_one : ∀ t ∈ Icc (-π) π, ∑ i, ‖bandWeight (hT_herm t) 1 i‖ ≤ 2 := by
    intro t _
    have hbw1 (i : Fin 2) : bandWeight (hT_herm t) 1 i = 1 := by
      simp [bandWeight]
    simp [hbw1]
  have htrace_B (N : ℕ) (t : ℝ) :
      (B t * T t ^ N).trace = (2 + (Real.cos t : ℂ)) * (walkSymbol t : ℂ) ^ N + 7 := by
    rw [hT_diag t, Matrix.diagonal_pow]
    simp [B, Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Fin.sum_univ_two]
  have htrace_one (N : ℕ) (t : ℝ) :
      (1 * T t ^ N).trace = (walkSymbol t : ℂ) ^ N + 1 := by
    rw [hT_diag t, Matrix.diagonal_pow]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hi_B (N : ℕ) : IntervalIntegrable (fun t => (B t * T t ^ N).trace) volume (-π) π := by
    simp_rw [htrace_B N]
    have hc : Continuous (fun t : ℝ => (2 + (Real.cos t : ℂ)) * (walkSymbol t : ℂ) ^ N + 7) := by
      have hcos : Continuous (fun t : ℝ => (Real.cos t : ℂ)) :=
        Complex.continuous_ofReal.comp Real.continuous_cos
      have hws : Continuous (fun t : ℝ => (walkSymbol t : ℂ)) :=
        Complex.continuous_ofReal.comp (by unfold walkSymbol; fun_prop)
      exact ((continuous_const.add hcos).mul (hws.pow N)).add continuous_const
    exact hc.intervalIntegrable (-π) π
  have hi_one (N : ℕ) : IntervalIntegrable (fun t => (1 * T t ^ N).trace) volume (-π) π := by
    simp_rw [htrace_one N]
    have hc : Continuous (fun t : ℝ => (walkSymbol t : ℂ) ^ N + 1) := by
      have hws : Continuous (fun t : ℝ => (walkSymbol t : ℂ)) :=
        Complex.continuous_ofReal.comp (by unfold walkSymbol; fun_prop)
      exact (hws.pow N).add continuous_const
    exact hc.intervalIntegrable (-π) π
  have hB_asym := fixedWinding_asymptotic hT_herm j w a
    (R := π / 2) (ρ := 5) (r := 3) (W := 10) (h := 2 / 5)
    (by positivity) (by linarith [Real.pi_pos]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hw_cd ha_cd hw_even hw_0 (by norm_num) hw_curv hw_strict
    he_match hov_B hgap hW_B hi_B n
  have h1_asym := fixedWinding_asymptotic hT_herm j w (fun _ => (1 : ℂ))
    (R := π / 2) (ρ := 5) (r := 3) (W := 2) (h := 2 / 5)
    (by positivity) (by linarith [Real.pi_pos]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hw_cd contDiff_const hw_even hw_0 (by norm_num) hw_curv hw_strict
    he_match hov_one hgap hW_one hi_one n
  have hpref : (Real.sqrt (2 * Real.pi * (2 / 5)))⁻¹ = Real.sqrt (5 / (4 * Real.pi)) := by
    rw [← Real.sqrt_inv]; congr 1; field_simp [Real.pi_ne_zero]; ring
  have ha0 : a 0 = 3 := by norm_num [a]
  obtain ⟨CB, hCB_nonneg, hCB⟩ := hB_asym
  obtain ⟨C1, hC1_nonneg, hC1⟩ := h1_asym
  have hB_clean : ∀ᶠ N : ℕ in atTop,
      ‖Real.sqrt N • (windingCoefficient n (fun t => (B t * T t ^ N).trace) / (5 : ℂ) ^ N) -
        ((Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) * 3‖ ≤ CB / N := by
    filter_upwards [hCB] with N hN
    simpa only [hpref, ha0, Complex.real_smul, Complex.ofReal_ofNat] using hN
  refine ⟨hT_herm, ⟨CB, hCB_nonneg, hB_clean⟩, ?_⟩
  let s : ℕ → ℂ := fun N => ((Real.sqrt N : ℝ) : ℂ) / (5 : ℂ) ^ N
  let b_lim : ℂ := ((Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ)
  have hb_ne : b_lim ≠ 0 := by
    dsimp only [b_lim]
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hf_rate : ∀ᶠ N : ℕ in atTop,
      ‖s N * windingCoefficient n (fun t => (B t * T t ^ N).trace) - b_lim * 3‖ ≤ CB / N := by
    filter_upwards [hB_clean] with N hN
    have heq : s N * windingCoefficient n (fun t => (B t * T t ^ N).trace) =
        Real.sqrt N • (windingCoefficient n (fun t => (B t * T t ^ N).trace) / (5 : ℂ) ^ N) := by
      dsimp only [s]
      rw [Complex.real_smul]
      ring
    rw [heq]
    exact hN
  have hg_rate : ∀ᶠ N : ℕ in atTop,
      ‖s N * windingCoefficient n (fun t => (1 * T t ^ N).trace) - b_lim‖ ≤ C1 / N := by
    filter_upwards [hC1] with N hN
    have heq : s N * windingCoefficient n (fun t => (1 * T t ^ N).trace) =
        Real.sqrt N • (windingCoefficient n (fun t => (1 * T t ^ N).trace) / ((5 : ℝ) : ℂ) ^ N) := by
      dsimp only [s]
      rw [Complex.real_smul, Complex.ofReal_ofNat]
      ring
    rw [heq]
    simpa only [b_lim, hpref, Complex.real_smul, mul_one] using hN
  have hrat := normalized_winding_ratio_rate hb_ne hf_rate hg_rate
  have hdiv_val : (b_lim * 3) / b_lim = 3 := mul_div_cancel_left₀ 3 hb_ne
  refine ⟨2 * (CB + ‖(b_lim * 3) / b_lim‖ * C1) / ‖b_lim‖, by positivity, ?_⟩
  filter_upwards [hrat] with N hN
  simpa only [hdiv_val] using hN

/-- Antipodal-eigenvalue parity oscillation and odd-time cancellation witness for
`fixedAngle_signed_periphery`.

For the 2×2 Hermitian matrix `A = diag(2, -2)` (`ρ = 2 > 0`, having both `+ρ` and `-ρ`
eigenvalues):
1. With `B = diag(1, 3)`, `(B * A^N).trace / 2^N = 1 + 3 * (-1)^N` for every `N : ℕ`
   (`4` at even `N`, `-2` at odd `N`), so the normalized sequence fails to converge
   (`¬ ∃ L : ℂ, Tendsto ... atTop (𝓝 L)`);
2. With `B' = diag(1, 1)`, `(B' * A^(2m+1)).trace = 0` for every odd `2m + 1` (exact
   parity cancellation between the `+2` and `-2` eigenvalues). -/
theorem antipodal_eigenvalue_parity_oscillation_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), (-2 : ℂ)]
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 3]
    let B' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 1]
    (∀ N : ℕ, (B * A ^ N).trace / (2 : ℂ) ^ N = 1 + 3 * (-1 : ℂ) ^ N) ∧
    (¬ ∃ L : ℂ, Tendsto (fun N : ℕ => (B * A ^ N).trace / (2 : ℂ) ^ N) atTop (𝓝 L)) ∧
    (∀ m : ℕ, (B' * A ^ (2 * m + 1)).trace = 0) := by
  intro A B B'
  have hformula : ∀ N : ℕ, (B * A ^ N).trace / (2 : ℂ) ^ N = 1 + 3 * (-1 : ℂ) ^ N := by
    intro N
    have htr : (B * A ^ N).trace = (2 : ℂ) ^ N + 3 * (-2 : ℂ) ^ N := by
      simp [A, B, Matrix.diagonal_pow, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
        Fin.sum_univ_two]
    rw [htr, show (-2 : ℂ) = (-1 : ℂ) * 2 by ring, mul_pow]
    have h2 : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    field_simp [h2]
  refine ⟨hformula, ?_, ?_⟩
  · rintro ⟨L, hL⟩
    have heven : Tendsto (fun m : ℕ => (B * A ^ (2 * m)).trace / (2 : ℂ) ^ (2 * m)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun n => ⟨n, by omega⟩))
    have hodd : Tendsto (fun m : ℕ => (B * A ^ (2 * m + 1)).trace / (2 : ℂ) ^ (2 * m + 1)) atTop (𝓝 L) :=
      hL.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun n => ⟨n, by omega⟩))
    have heven4 : (fun m : ℕ => (B * A ^ (2 * m)).trace / (2 : ℂ) ^ (2 * m)) = fun _ => (4 : ℂ) := by
      funext m
      rw [hformula (2 * m), pow_mul]
      norm_num
    have hodd2 : (fun m : ℕ => (B * A ^ (2 * m + 1)).trace / (2 : ℂ) ^ (2 * m + 1)) = fun _ => (-2 : ℂ) := by
      funext m
      rw [hformula (2 * m + 1), pow_succ, pow_mul]
      norm_num
    rw [heven4] at heven
    rw [hodd2] at hodd
    have hL4 : L = 4 := tendsto_nhds_unique heven tendsto_const_nhds
    have hL2 : L = -2 := tendsto_nhds_unique hodd tendsto_const_nhds
    rw [hL4] at hL2
    norm_num at hL2
  · intro m
    simp [A, B', Matrix.diagonal_pow, Matrix.trace, Matrix.diag, Matrix.mul_diagonal,
      Fin.sum_univ_two, pow_succ, pow_mul]

/-- Polynomial-to-Fourier bridge for `walkPolynomial` and `walkSymbol`, plus concrete
small-time checks (`m = 0, 1, 2`) for `walk_normalized_current` and `walk_normalized_constant`:
1. For every `N, j : ℕ`, the Fourier coefficient `windingCoefficient ((j : ℤ) - N)` of
   `(walkSymbol t)^N` equals `((walkPolynomial ^ N).coeff j : ℂ)`;
2. At winding `1` and time `N = m + 1`, `windingCoefficient 1 (walkSymbol^(m+1))` equals
   `((walkPolynomial ^ (m + 1)).coeff (m + 2) : ℂ)`;
3. At `m = 0, 1, 2`, `walk_normalized_current` evaluates to `1`, `1/2`, `1/3`, and
   for all `m : ℕ` and `c : ℝ`, `walk_normalized_constant` evaluates to `c`. -/
theorem walkPolynomial_fourier_bridge_and_small_values :
    (∀ (N j : ℕ),
      windingCoefficient ((j : ℤ) - (N : ℤ)) (fun t => (walkSymbol t : ℂ) ^ N) =
        (((walkPolynomial ^ N).coeff j : ℝ) : ℂ)) ∧
    (∀ m : ℕ,
      windingCoefficient 1 (fun t => (walkSymbol t : ℂ) ^ (m + 1)) =
        (((walkPolynomial ^ (m + 1)).coeff (m + 2) : ℝ) : ℂ)) ∧
    (((X ^ 2 - 1) * walkPolynomial ^ 0).coeff 2 / (walkPolynomial ^ 1).coeff 2 = 1 ∧
      ((X ^ 2 - 1) * walkPolynomial ^ 1).coeff 3 / (walkPolynomial ^ 2).coeff 3 = 1 / 2 ∧
      ((X ^ 2 - 1) * walkPolynomial ^ 2).coeff 4 / (walkPolynomial ^ 3).coeff 4 = 1 / 3) ∧
    (∀ (m : ℕ) (c : ℝ),
      (C c * walkPolynomial ^ (m + 1)).coeff (m + 2) / (walkPolynomial ^ (m + 1)).coeff (m + 2) = c) := by
  have horth (r : ℤ) :
      (2 * Real.pi)⁻¹ • (∫ t in -Real.pi..Real.pi, Complex.exp (((r : ℝ) * t : ℝ) * Complex.I)) =
        if r = 0 then (1 : ℂ) else 0 := by
    split_ifs with hr
    · subst hr
      simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero,
        intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, mul_one]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpi]
      ring
    · have hrC : (r : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr hr) Complex.I_ne_zero
      have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun u : ℝ => Complex.exp (((r : ℝ) * u : ℝ) * Complex.I) / ((r : ℂ) * Complex.I))
            (Complex.exp (((r : ℝ) * t : ℝ) * Complex.I)) t := by
        intro t _
        have hlin : HasDerivAt (fun u : ℝ => ((r : ℂ) * Complex.I) * (u : ℂ))
            ((r : ℂ) * Complex.I) t := by
          simpa using ((hasDerivAt_id t).ofReal_comp.const_mul ((r : ℂ) * Complex.I))
        have hexp : HasDerivAt (fun u : ℝ => Complex.exp (((r : ℝ) * u : ℝ) * Complex.I))
            (Complex.exp (((r : ℝ) * t : ℝ) * Complex.I) * ((r : ℂ) * Complex.I)) t := by
          convert hlin.cexp using 1
          · funext u; push_cast; ring_nf
          · push_cast; ring_nf
        have hdiv := hexp.div_const ((r : ℂ) * Complex.I)
        rwa [mul_div_cancel_right₀ _ hrC] at hdiv
      have hc : Continuous (fun u : ℝ => Complex.exp (((r : ℝ) * u : ℝ) * Complex.I)) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable _ _)]
      have hper : Complex.exp (((r : ℝ) * Real.pi : ℝ) * Complex.I) =
          Complex.exp (((r : ℝ) * (-Real.pi) : ℝ) * Complex.I) := by
        have hdiff : (((r : ℝ) * Real.pi : ℝ) * Complex.I) =
            (((r : ℝ) * (-Real.pi) : ℝ) * Complex.I) + (r : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hper, sub_self, smul_zero]
  have hint_integrable_sum : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → ℝ → ℂ),
      (∀ k ∈ s, IntervalIntegrable (g k) volume (-Real.pi) Real.pi) →
      IntervalIntegrable (fun t => ∑ k ∈ s, g k t) volume (-Real.pi) Real.pi := by
    intro α _ s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih (fun k hk => hg k (Finset.mem_insert_of_mem hk)))
  have hint_sum : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → ℝ → ℂ),
      (∀ k ∈ s, IntervalIntegrable (g k) volume (-Real.pi) Real.pi) →
      (∫ t in -Real.pi..Real.pi, ∑ k ∈ s, g k t) = ∑ k ∈ s, ∫ t in -Real.pi..Real.pi, g k t := by
    intro α _ s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have h1 : IntervalIntegrable (g a) volume (-Real.pi) Real.pi := hg a (Finset.mem_insert_self a s)
      have h2 : IntervalIntegrable (fun t => ∑ k ∈ s, g k t) volume (-Real.pi) Real.pi :=
        hint_integrable_sum s g (fun k hk => hg k (Finset.mem_insert_of_mem hk))
      simp_rw [Finset.sum_insert ha]
      rw [intervalIntegral.integral_add h1 h2, ih (fun k hk => hg k (Finset.mem_insert_of_mem hk))]
  have hbridge : ∀ (N j : ℕ),
      windingCoefficient ((j : ℤ) - (N : ℤ)) (fun t => (walkSymbol t : ℂ) ^ N) =
        (((walkPolynomial ^ N).coeff j : ℝ) : ℂ) := by
    intro N j
    have hpoly (t : ℝ) :
        (walkSymbol t : ℂ) =
          Complex.exp (-(t : ℂ) * Complex.I) *
            Polynomial.aeval (Complex.exp ((t : ℂ) * Complex.I)) walkPolynomial := by
      rw [walkSymbol_fourier]
      simp only [walkPolynomial, map_add, map_pow, map_mul, map_ofNat, map_one, Polynomial.aeval_X]
      rw [mul_add, mul_add, ← Complex.exp_natCast_mul, ← Complex.exp_add,
        mul_left_comm (Complex.exp (-(t : ℂ) * Complex.I)) 3, ← Complex.exp_add]
      have h1 : -(t : ℂ) * Complex.I + ((2 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
        push_cast; ring
      have h2 : -(t : ℂ) * Complex.I + (t : ℂ) * Complex.I = 0 := by ring
      rw [h1, h2, Complex.exp_zero]
      ring
    have hpow (t : ℝ) :
        windingPhase ((j : ℤ) - (N : ℤ)) t * (walkSymbol t : ℂ) ^ N =
          ∑ k ∈ (walkPolynomial ^ N).support,
            (((walkPolynomial ^ N).coeff k : ℝ) : ℂ) *
              Complex.exp (((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * t : ℝ) * Complex.I) := by
      rw [hpoly t, mul_pow, ← map_pow, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
      simp only [Polynomial.sum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change windingPhase ((j : ℤ) - (N : ℤ)) t *
        (Complex.exp (-(t : ℂ) * Complex.I) ^ N *
          ((((walkPolynomial ^ N).coeff k : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ^ k)) = _
      rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
      unfold windingPhase
      have hmul :
          Complex.exp (((-(((j : ℤ) - (N : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) *
            (Complex.exp ((N : ℂ) * (-(t : ℂ) * Complex.I)) *
              (((walkPolynomial ^ N).coeff k : ℂ) * Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I)))) =
          ((walkPolynomial ^ N).coeff k : ℂ) *
            (Complex.exp (((-(((j : ℤ) - (N : ℤ) : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((N : ℂ) * (-(t : ℂ) * Complex.I)) *
              Complex.exp ((k : ℂ) * ((t : ℂ) * Complex.I))) := by ring
      rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    unfold windingCoefficient
    simp_rw [hpow]
    rw [hint_sum]
    · rw [Finset.smul_sum]
      have hterm :
          (∑ k ∈ (walkPolynomial ^ N).support,
            (2 * Real.pi)⁻¹ •
              ∫ t in -Real.pi..Real.pi,
                (((walkPolynomial ^ N).coeff k : ℝ) : ℂ) *
                  Complex.exp (((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * t : ℝ) * Complex.I)) =
          ∑ k ∈ (walkPolynomial ^ N).support,
            if k = j then (((walkPolynomial ^ N).coeff k : ℝ) : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul, ← mul_smul_comm, horth ((k : ℤ) - (j : ℤ))]
        have hiff : ((k : ℤ) - (j : ℤ) = 0) ↔ k = j := by omega
        by_cases hkj : k = j
        · simp [hkj]
        · simp [mt hiff.mp hkj, hkj]
      rw [hterm, Finset.sum_ite_eq']
      by_cases hmem : j ∈ (walkPolynomial ^ N).support
      · simp [hmem]
      · simp [hmem, Polynomial.notMem_support_iff.mp hmem]
    · intro k _
      exact (continuous_const.mul (by fun_prop : Continuous fun t : ℝ =>
        Complex.exp (((((k : ℤ) - (j : ℤ) : ℤ) : ℝ) * t : ℝ) * Complex.I))).intervalIntegrable _ _
  refine ⟨hbridge, ?_, ?_, walk_normalized_constant⟩
  · intro m
    have h1 : (((m + 2 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) = 1 := by omega
    simpa only [h1] using hbridge (m + 1) (m + 2)
  · refine ⟨?_, ?_, ?_⟩
    · rw [walk_normalized_current 0]; norm_num
    · rw [walk_normalized_current 1]; norm_num
    · rw [walk_normalized_current 2]; norm_num

/-- Full-sequence non-convergence and double-saddle prefactor witness for
`parityWalk_winding_zero_odd` / `parityWalk_even_prefactor` (`cos t`, which has
antipodal equal-modulus extrema `cos 0 = 1` and `cos π = -1`):
1. The even-time prefactor `√(2/π)` equals strictly twice the single-saddle prefactor
   `(√(2π * 1))⁻¹` (and is nonzero);
2. The full rescaled sequence `N ↦ √N • windingCoefficient 0 (cos^N)` vanishes on every
   odd `N = 2m + 1` yet converges to `√(2/π) ≠ 0` along even `N = 2m`, so it does not
   converge (`¬ ∃ L : ℂ, Tendsto ... atTop (𝓝 L)`), showing that the unique-modulus-maximum
   hypothesis `hstrict` / `hgap` in `fixedWinding_asymptotic` cannot be dropped when an
   antipodal `-ρ` saddle is present. -/
theorem parityWalk_oscillation_and_double_saddle_witness :
    (Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi * 1))⁻¹) ∧
    (0 < Real.sqrt (2 / Real.pi)) ∧
    (∀ m : ℕ, Real.sqrt (2 * m + 1 : ℕ) •
      windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2 * m + 1)) = 0) ∧
    (¬ ∃ L : ℂ, Tendsto (fun N : ℕ =>
      Real.sqrt N • windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ N)) atTop (𝓝 L)) := by
  have hpos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdouble : Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi * 1))⁻¹ := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2, ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    field_simp [Real.pi_ne_zero]
    ring
  have hodd : ∀ m : ℕ, Real.sqrt (2 * m + 1 : ℕ) •
      windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2 * m + 1)) = 0 := by
    intro m
    rw [parityWalk_winding_zero_odd m, smul_zero]
  refine ⟨hdouble, hpos, hodd, ?_⟩
  rintro ⟨L, hL⟩
  have heven : Tendsto (fun m : ℕ =>
      Real.sqrt (2 * m : ℕ) • windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2 * m)))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun n => ⟨n, by omega⟩))
  have hodd_lim : Tendsto (fun m : ℕ =>
      Real.sqrt (2 * m + 1 : ℕ) • windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2 * m + 1)))
      atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun n => ⟨n, by omega⟩))
  have heven_eq : (fun m : ℕ =>
      Real.sqrt (2 * m : ℕ) • windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2 * m))) =
      fun m : ℕ => Real.sqrt (2 * (m : ℝ)) • windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2 * m)) := by
    funext m; push_cast; rfl
  rw [heven_eq] at heven
  have hL1 : L = ((Real.sqrt (2 / Real.pi) : ℝ) : ℂ) :=
    tendsto_nhds_unique heven parityWalk_even_prefactor
  have hodd_eq : (fun m : ℕ =>
      Real.sqrt (2 * m + 1 : ℕ) • windingCoefficient 0 (fun t => (Real.cos t : ℂ) ^ (2 * m + 1))) =
      fun _ => (0 : ℂ) := funext hodd
  rw [hodd_eq] at hodd_lim
  have hL0 : L = 0 := tendsto_nhds_unique hodd_lim tendsto_const_nhds
  rw [hL0] at hL1
  exact hpos.ne' (Complex.ofReal_eq_zero.mp hL1.symm)

/-- Sharpness and Lean-totalization witnesses for `normalized_winding_ratio_rate`,
`saddlePrefactor`, `saddleErrorConstant`, and `cutBand_winding`:
1. When `b = 0` in `normalized_winding_ratio_rate` (`s = 1, f = 1, g = 0, a = 1, b = 0, Kf = Kg = 0`),
   both rate hypotheses hold yet `g N = 0` for all `N` (totalized ratio `0`), confirming `hb : b ≠ 0`
   cannot be dropped;
2. At `h = 0` and `h = -1`, both sides of `saddlePrefactor` totalize to `0 = 0` via `a / 0 = 0`
   and `Real.sqrt (x ≤ 0) = 0`, confirming `0 < h` prevents trivial totalization;
3. At `b = 0, C₂ = 1, C₄ = 0`, the integrand `y ↦ y^2` is not integrable on `ℝ`, so
   `saddleErrorConstant 0 1 0 = 0` by Bochner-integral totalization (`integral_undef`);
4. In `cutBand_winding`, at `(R = 1, ρ = 1, N = 0)` and at `(R = -1, ρ = 1, N = 2)`, the
   left-hand side collapses to `0` for arbitrary (possibly non-integrable) `w, a` and `n : ℤ`. -/
theorem degenerate_parameter_and_totalization_witness :
    ((∀ N : ℕ, ‖(1 : ℂ) * (1 : ℂ) - 1‖ ≤ (0 : ℝ) / N ∧ ‖(1 : ℂ) * (0 : ℂ) - 0‖ ≤ (0 : ℝ) / N) ∧
      ∀ N : ℕ, ((0 : ℂ) = 0) ∧ ((1 : ℂ) / (0 : ℂ) = 0)) ∧
    (((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (0 / 2)) = 0 ∧ (Real.sqrt (2 * Real.pi * 0))⁻¹ = 0) ∧
      ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / (-1 / 2)) = 0 ∧ (Real.sqrt (2 * Real.pi * (-1)))⁻¹ = 0)) ∧
    (saddleErrorConstant 0 1 0 = 0) ∧
    (∀ (w : ℝ → ℝ) (a : ℝ → ℂ) (n : ℤ),
      Real.sqrt (0 : ℕ) • (windingCoefficient n (cutBand 1 1 w a 0) / (1 : ℂ) ^ 0) = 0 ∧
      Real.sqrt (2 : ℕ) • (windingCoefficient n (cutBand (-1) 1 w a 2) / (1 : ℂ) ^ 2) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => by simp, fun _ => ⟨rfl, div_zero _⟩⟩
  · refine ⟨⟨by simp, by simp⟩, ⟨?_, ?_⟩⟩
    · have hneg : Real.pi / (-1 / 2 : ℝ) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (by norm_num)
      rw [Real.sqrt_eq_zero_of_nonpos hneg, mul_zero]
    · have hneg : 2 * Real.pi * (-1 : ℝ) ≤ 0 := by linarith [Real.pi_pos]
      rw [Real.sqrt_eq_zero_of_nonpos hneg, inv_zero]
  · unfold saddleErrorConstant
    have hfun : (fun y : ℝ => ((1 : ℝ) * y ^ 2 + 0 * y ^ 4) * Real.exp (-0 * y ^ 2)) =
        fun y : ℝ => y ^ 2 := by
      funext y; simp
    rw [hfun]
    have hnot : ¬ Integrable (fun y : ℝ => y ^ (2 : ℕ)) := by
      intro hi
      have h1_int : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ici (1 : ℝ)) volume := by
        refine hi.integrableOn.mono' measurable_const.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
        rw [Set.mem_Ici] at hy
        rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
        nlinarith
      have h2 := h1_int.hasFiniteIntegral
      simp [HasFiniteIntegral, Real.volume_Ici] at h2
    rw [integral_undef hnot, zero_div]
  · intro w a n
    refine ⟨by simp, ?_⟩
    have hcut : cutBand (-1) 1 w a 2 = 0 := by
      funext t
      simp [cutBand]
    rw [hcut]
    simp [windingCoefficient]

end LeanHEP.Topics.StrongCP.Audits.R001_218
