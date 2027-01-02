import LeanHEP.Topics.StrongCP.Extensions.T001_225

/-!
# Adversarial review witness for `R001-225` (`T001-225`)

1. `three_way_separation`: at `W = 1`, `β = μ = 1`, `c₀ = 1`, `t = 3π/2` (outside `(-π, π)`),
   the sector series converges and the summed denominator is nonzero for every `P ≥ 1`. The
   summed-first limit is `exp(-1/4)`, the integral without `n` gives `exp(-5/4)` for every `P2`,
   and the fixed-`n` limit is `exp(-1/2)`. These three values are pairwise distinct.
2. `odd_pi_value`: at `t = π` the summed-first limit is `exp(-1/2) * cosh(1/2)`. The integral
   without `n` does not equal it, for any `P2`.
3. `limit_eq_scaled_at_imaginary_density`: for `β > 0` and every `t` that is not an odd
   multiple of `π`, the closed form of the scaled limit, evaluated at the imaginary density
   `q = i * reducedAngle t / (4 π² β)`, equals the summed-first limit. The reviewed theorem
   `scaledFixedSectorLimit_ne_boundaryWindowLimit` concerns real `q` only.
4. `mu_zero_value`, `mu_zero_not_right_limit`: for `W ≤ P` and `β > 0`, at `μ = 0` the normalized
   ratio is Lean's `0 / 0 = 0` and is not the limit of the ratio as `μ → 0⁺`.
5. `window_hypothesis_needed`, `exterior_hypothesis_needed`: `W ≤ P` cannot be dropped from
   `fixedSectorExp_eq`, and `1 ≤ P2` cannot be dropped from `tendsto_boundaryWindowExp_mu_top`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_225
noncomputable section

open Complex Real Filter Topology
open LeanHEP.Topics.StrongCP.Extensions
open LeanHEP.Topics.StrongCP.Extensions.T001_225

/-- One plaquette, `β = μ = 1`, `c₀ = 1`, `t = 3π/2`. The sector series converges with a nonzero
denominator at every `P ≥ 1`, and the summed-first limit, the integral without `n` and the
fixed-`n` limit take three different values. -/
theorem three_way_separation (n : ℤ) :
    (∀ P : ℕ, 1 ≤ P →
      Summable (fun n : ℤ => Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) * (n : ℂ)) *
        fixedSectorInt 1 P 1 1 n (singlePlaquetteCoupling 1)) ∧
      boundaryWindowInt 1 P 1 1 (3 * Real.pi / 2) (fun _ => 0) ≠ 0) ∧
    Tendsto (fun P : ℕ => boundaryWindowExp 1 P 1 1 (3 * Real.pi / 2) (singlePlaquetteCoupling 1))
      atTop (𝓝 ((Real.exp (-(1 / 4)) : ℝ) : ℂ)) ∧
    (∀ P2 : ℕ, T001_165.openFullExpA 1 P2 1 (3 * Real.pi / 2)
      (T001_165.expObs (imagCoupling (singlePlaquetteCoupling 1))) =
        ((Real.exp (-(5 / 4)) : ℝ) : ℂ)) ∧
    Tendsto (fun P : ℕ => fixedSectorExp 1 P 1 1 n (singlePlaquetteCoupling 1))
      atTop (𝓝 ((Real.exp (-(1 / 2)) : ℝ) : ℂ)) ∧
    Real.exp (-(5 / 4)) < Real.exp (-(1 / 2)) ∧ Real.exp (-(1 / 2)) < Real.exp (-(1 / 4)) := by
  have hpi := Real.pi_pos
  have h1 : cSumR (singlePlaquetteCoupling 1) = 1 := cSumR_single 1
  have h2 : cSqSumR (singlePlaquetteCoupling 1) = 1 := by rw [cSqSumR_single]; norm_num
  refine ⟨fun P hP => ⟨summable_boundarySector hP one_pos one_pos _ _,
    boundaryWindowInt_zero_ne_zero hP one_pos one_pos _⟩, ?_, fun P2 => ?_, ?_, ?_, ?_⟩
  · have h := tendsto_boundaryWindowExp_atTop_of_mem_Ioo 1 (β := 1) (μ := 1) one_pos one_pos
      (t := 3 * Real.pi / 2) (k := 1) (by push_cast; linarith) (by push_cast; linarith)
      (singlePlaquetteCoupling 1)
    rw [h1, h2] at h
    convert h using 4
    push_cast; field_simp; ring
  · rw [openFullExpA_eq_realWeight 1 P2 one_pos, h1, h2]
    congr 2; field_simp; ring
  · have h := tendsto_fixedSectorExp_atTop 1 (β := 1) (μ := 1) one_pos one_pos n
      (singlePlaquetteCoupling 1)
    rw [h2] at h
    convert h using 4; norm_num
  · exact Real.exp_lt_exp.mpr (by norm_num)
  · exact Real.exp_lt_exp.mpr (by norm_num)

/-- At the branch point `t = π` the summed-first limit for `β = μ = c₀ = 1` is
`exp(-1/2) * cosh(1/2)`, and the integral without `n` does not equal it. -/
theorem odd_pi_value (P2 : ℕ) :
    Tendsto (fun P : ℕ => boundaryWindowExp 1 P 1 1 Real.pi (singlePlaquetteCoupling 1))
      atTop (𝓝 ((Real.exp (-(1 / 2)) * Real.cosh (1 / 2) : ℝ) : ℂ)) ∧
    T001_165.openFullExpA 1 P2 1 Real.pi
      (T001_165.expObs (imagCoupling (singlePlaquetteCoupling 1))) ≠
        ((Real.exp (-(1 / 2)) * Real.cosh (1 / 2) : ℝ) : ℂ) := by
  have h1 : cSumR (singlePlaquetteCoupling 1) = 1 := cSumR_single 1
  have h2 : cSqSumR (singlePlaquetteCoupling 1) = 1 := by rw [cSqSumR_single]; norm_num
  have hL : boundaryWindowLimit 1 Real.pi (singlePlaquetteCoupling 1) =
      ((Real.exp (-(1 / 2)) * Real.cosh (1 / 2) : ℝ) : ℂ) := by
    have h := boundaryWindowLimit_of_odd_pi 1 0 (singlePlaquetteCoupling 1)
    rw [h1, h2] at h
    convert h using 3 <;> norm_num
  refine ⟨hL ▸ tendsto_boundaryWindowExp_atTop 1 one_pos one_pos _ _, fun h => ?_⟩
  have := (modelA_limit_eq_openFullExpA_iff P2 (β := 1) one_pos Real.pi
    (c := singlePlaquetteCoupling 1) (by rw [h1]; norm_num)).mp (hL.trans h.symm)
  exact lt_irrefl _ this.2

/-- For `β > 0` and `t` not an odd multiple of `π`, the summed-first limit is the closed form
of the scaled fixed-`n` limit evaluated at the imaginary density
`i * reducedAngle t / (4 π² β)`. This is an identity between closed forms. It is not a limit along
integer sequences. -/
theorem limit_eq_scaled_at_imaginary_density {W : ℕ} {β : ℝ} (hβ : 0 < β) {t : ℝ}
    (ht : ∀ m : ℤ, t ≠ (2 * (m : ℝ) + 1) * Real.pi) (c : Fin W → ℝ) :
    boundaryWindowLimit β t c =
      Complex.exp (-((cSqSumR c : ℂ)) / (2 * (β : ℂ)) +
        Complex.I * (2 * (Real.pi : ℂ) * (cSumR c : ℂ) *
          (Complex.I * (reducedAngle t : ℂ) / (4 * (Real.pi : ℂ) ^ 2 * (β : ℂ))))) := by
  have hne : reducedAngle t ≠ -Real.pi := fun h =>
    let ⟨m, hm⟩ := (reducedAngle_eq_neg_pi_iff t).mp h
    ht m hm
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold boundaryWindowLimit
  rw [ite_eq_right hne, Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- For `W ≤ P` and `β > 0`, at `μ = 0` the sector series does not converge, so Lean's `∑'` is `0`
in the numerator and in the denominator, and the normalized ratio is `0 / 0 = 0`. -/
theorem mu_zero_value {W P : ℕ} (hWP : W ≤ P) {β : ℝ} (hβ : 0 < β) (t : ℝ) (c : Fin W → ℝ) :
    boundaryWindowInt W P β 0 t (fun _ => 0) = 0 ∧ boundaryWindowExp W P β 0 t c = 0 := by
  have h0 : ∀ d : Fin W → ℝ, boundaryWindowInt W P β 0 t d = 0 := fun d =>
    tsum_eq_zero_of_not_summable (not_summable_boundarySector_mu_zero hWP hβ t d)
  exact ⟨h0 _, by unfold boundaryWindowExp; rw [h0, h0, div_zero]⟩

/-- For `W ≤ P` and `β > 0`, the value at `μ = 0` is not the limit of the normalized
ratio as `μ → 0⁺`. -/
theorem mu_zero_not_right_limit {W P : ℕ} (hWP : W ≤ P) {β : ℝ} (hβ : 0 < β) (t : ℝ)
    (c : Fin W → ℝ) :
    ¬ Tendsto (fun μ : ℝ => boundaryWindowExp W P β μ t c) (𝓝[>] 0)
      (𝓝 (boundaryWindowExp W P β 0 t c)) := by
  intro h
  rw [(mu_zero_value hWP hβ t c).2] at h
  have hL := tendsto_nhds_unique h (tendsto_boundaryWindowExp_mu_zero hWP hβ t c)
  unfold boundaryWindowLimit at hL
  split_ifs at hL
  · exact (mul_pos (Real.exp_pos _) (Real.cosh_pos _)).ne (by exact_mod_cast hL)
  · exact (Real.exp_pos _).ne (by exact_mod_cast hL)

/-- At `W = 1`, `P = 0`, `β = 1`, `μ = 2`, `c₀ = 1`, `n = 0` the padding drops the coupling and the
normalized ratio is `1`, while the closed form of `fixedSectorExp_eq` gives `exp(1/2) > 1`. Its
hypothesis `W ≤ P` is therefore needed. -/
theorem window_hypothesis_needed :
    fixedSectorExp 1 0 1 2 0 (singlePlaquetteCoupling 1) = 1 ∧
    Complex.exp (-((cSqSumR (singlePlaquetteCoupling 1) : ℂ)) / (2 * ((1 : ℝ) : ℂ)) +
      ((2 : ℝ) : ℂ) * ((cSumR (singlePlaquetteCoupling 1) : ℂ)) ^ 2 /
        (2 * ((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) + ((0 : ℕ) : ℂ) * ((2 : ℝ) : ℂ))) +
      Complex.I * (2 * (Real.pi : ℂ) * ((2 : ℝ) : ℂ) * (cSumR (singlePlaquetteCoupling 1) : ℂ) /
        (((1 : ℝ) : ℂ) + ((0 : ℕ) : ℂ) * ((2 : ℝ) : ℂ))) * ((0 : ℤ) : ℂ)) =
      ((Real.exp (1 / 2) : ℝ) : ℂ) ∧
    (1 : ℝ) < Real.exp (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have hv : MeasureTheory.volume.real (Set.univ : Set (Fin 0 → ℝ)) ≠ 0 := by
      rw [MeasureTheory.Measure.volume_pi_eq_dirac]; simp
    simpa [fixedSectorExp, fixedSectorInt, windowExpObs, totalFlux] using hv
  · rw [cSumR_single, cSqSumR_single, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  · exact Real.one_lt_exp_iff.mpr (by norm_num)

/-- With no exterior plaquette the upstream ratio `EWindowFull W 0` is Lean's `0 / 0 = 0`. -/
theorem exterior_degenerate (W : ℕ) (β t : ℝ) (F : (Fin W → ℝ) → ℂ) :
    T001_165.EWindowFull W 0 β t F = 0 := by
  simp [T001_165.EWindowFull, T001_165.ZWindowFull, T001_165.windowSectorInt, T001_165.gExt]

/-- For `β > 0`, `c = 0` and every `W`, the ratio at `P = W` is `1` for every `μ > 0`, so it does not
converge to the degenerate `EWindowFull W 0` as `μ → ∞`. The hypothesis `1 ≤ P2` of
`tendsto_boundaryWindowExp_mu_top` is needed. -/
theorem exterior_hypothesis_needed (W : ℕ) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    ¬ Tendsto (fun μ : ℝ => boundaryWindowExp W (W + 0) β μ t (fun _ => 0)) atTop
      (𝓝 (T001_165.EWindowFull W 0 β t
        (T001_165.expObs (imagCoupling (fun _ : Fin W => (0 : ℝ)))))) := by
  rw [exterior_degenerate]
  intro h
  have h1 : Tendsto (fun μ : ℝ => boundaryWindowExp W (W + 0) β μ t (fun _ => 0)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (div_self (boundaryWindowInt_zero_ne_zero (by omega) hβ hμ t)).symm
  exact zero_ne_one (tendsto_nhds_unique h h1)

end
end LeanHEP.Topics.StrongCP.Audits.R001_225
