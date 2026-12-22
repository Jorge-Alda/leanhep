import LeanHEP.Topics.StrongCP.Extensions.T001_102

/-!
# Exceptional cutoffs and opposite orders of limits

R001-102, signed by @philip-soerensen-physics | model GPT-6.3-Astra | effort ultra.

Test CPlimits.tex L1193–1224 and L1234–1254 in the two-component algebra.
Take α = S = 0 and h = m = κ = 1. In the Euclidean case y = 1.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_102

noncomputable section

open Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_102

def G : ℂ × ℂ := (-1, 1)

lemma channels : G * G = 1 ∧ projL G ≠ 0 ∧ projR G ≠ 0 := by
  refine ⟨by ext <;> simp [G], fun h => ?_, fun h => ?_⟩
  · have := congrArg Prod.fst h
    norm_num [G, projL] at this
  · have := congrArg Prod.snd h
    norm_num [G, projR] at this

lemma regular_value : regularLimit G 1 0 1 1 0 = 1 := by
  rw [regularLimit_eq]
  simp [chi, projL, projR, G]
  ext <;> norm_num

lemma regular_at_zero (N : ℕ) : dirichletSum N (twist 0 0) ≠ 0 := by
  intro h
  have he := ((dirichletSum_eq_zero_iff N (twist_ne_zero 0 0)).mp h).1
  have he' : (-1 : ℂ) ^ (2 * N + 1) = 1 := by simpa [twist] using he
  rw [pow_succ, pow_mul] at he'
  norm_num at he'

/-- The two iterated limits at angle zero have opposite signs.
For each fixed cutoff the exact denominator is eventually nonzero. -/
theorem orders_at_zero :
    (∀ N : ℕ, (∀ᶠ x : ℝ in atTop, truncZ N 1 x 0 0 ≠ 0) ∧
      Tendsto (fun x : ℝ => normCorr G N 1 0 1 x 1 0 0) atTop (𝓝 1)) ∧
    (∀ x : ℝ, Tendsto (fun N => normCorr G N 1 0 1 x 1 0 0) atTop (𝓝 (-1))) := by
  constructor
  · intro N
    have H := tendsto_normCorr_euclidean G N 1 0 1 0 0 (κ := 1) one_pos
    rw [volumeLimit_of_regular _ _ _ _ _ _ _ (regular_at_zero N), Complex.ofReal_one,
      regular_value] at H
    exact H
  · intro x
    have hv : sumFirstValue G 1 0 1 1 0 = -1 := by
      unfold sumFirstValue
      simpa [regularLimit] using congrArg Neg.neg regular_value
    rw [← hv]
    exact tendsto_normCorr_cutoff G 1 0 1 x 1 0 0

/-- At θ = π/3 the twist is a nontrivial cube root of unity. -/
lemma third_root : dirichletSum 1 (twist 0 (Real.pi / 3)) = 0 := by
  apply (dirichletSum_eq_zero_iff 1 (twist_ne_zero _ _)).mpr
  constructor
  · change twist 0 (Real.pi / 3) ^ 3 = 1
    unfold twist
    rw [neg_pow, ← Complex.exp_natCast_mul]
    push_cast
    rw [show (3 : ℂ) * (Complex.I * (0 + Real.pi / 3)) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
    norm_num
  · intro h
    have hr := congrArg Complex.re h
    simp [twist, Complex.exp_re, Real.cos_pi_div_three] at hr
    norm_num at hr

/-- For every k the leading phase vanishes at 3k+1 and the next cutoff is regular.
The exact denominators at 3k+1 are eventually nonzero along the regulated ray. -/
theorem neighboring_cutoffs (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) :
    let N := 1 + k * 3
    (∀ᶠ x : ℝ in atTop,
      truncZ N Complex.I (x * Complex.exp (-(Complex.I * ε))) 0 (Real.pi / 3) ≠ 0) ∧
    volumeLimit G 1 0 Complex.I 1 0 (Real.pi / 3) N ≠
      volumeLimit G 1 0 Complex.I 1 0 (Real.pi / 3) (N + 1) := by
  dsimp only
  obtain ⟨h0, h1⟩ := exceptional_recur (twist_ne_zero _ _) third_root k
  constructor
  · simpa using (tendsto_normCorr_minkowski G (1 + k * 3) 1 0 1 0 (Real.pi / 3)
      (κ := 1) one_pos hε hπ).1
  · rw [volumeLimit_of_regular _ _ _ _ _ _ _ h1]
    simp only [volumeLimit, h0, ↓reduceIte]
    exact exceptionalLimit_ne_regularLimit channels.1 one_ne_zero Complex.I_ne_zero
      0 one_ne_zero 0 (Real.pi / 3) third_root

theorem no_outer_limit :
    ¬ ∃ L, Tendsto (volumeLimit G 1 0 Complex.I 1 0 (Real.pi / 3)) atTop (𝓝 L) := by
  intro h
  exact (outer_limit_exists_iff channels.1 one_ne_zero Complex.I_ne_zero 0 one_ne_zero
    0 (Real.pi / 3)).mp h 1 third_root

/-- With both components present, the exceptional correction cannot be removed
together with the inverse mass by one rotation. -/
theorem exceptional_phase :
    ¬ ∃ u : ℝ, IsScalar (rotate G u (chiralPhase G 0)) ∧
      IsScalar (rotate G u (exceptionalLimit G 1 0 Complex.I 1 0 (Real.pi / 3))) := by
  simpa using exceptional_no_common_rotation channels.1 channels.2.1 channels.2.2
    one_ne_zero Complex.I_ne_zero 0 (m := 1) one_ne_zero 0 (Real.pi / 3) third_root

/-- Reversing the argument changes the twist as well as the shift sign. -/
theorem reversed_sum (N : ℕ) (q : ℂ) (σ : ℤ) (z : ℂ) :
    shiftSum N q σ (-z) = (-1 : ℂ) ^ σ * shiftSum N (-q) σ z := by
  unfold shiftSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [besselIC_neg_arg_zpow, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show -q = (-1 : ℂ) * q by ring, mul_zpow]
  ring

/-- At the reversed twist of the cube-root example the shifted ratio does
not simply tend to −1, even though its denominator is eventually nonzero. -/
theorem reversed_example {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    let q := twist 0 (Real.pi / 3)
    (∀ᶠ x : ℝ in atTop, shiftSum 1 (-q) 0 (-ray φ x) ≠ 0) ∧
    ¬ Tendsto (fun x : ℝ =>
      shiftSum 1 (-q) 1 (-ray φ x) / shiftSum 1 (-q) 0 (-ray φ x)) atTop (𝓝 (-1)) := by
  let q := twist 0 (Real.pi / 3)
  have hq : q ≠ 0 := twist_ne_zero _ _
  have hD : dirichletSum 1 q = 0 := third_root
  obtain ⟨hne, ht⟩ := shiftSum_ratio_tendsto hφ 1 hq 1
  simp only [hD, ↓reduceIte, Int.cast_one, mul_one] at ht
  change (∀ᶠ x : ℝ in atTop, shiftSum 1 (-q) 0 (-ray φ x) ≠ 0) ∧
    ¬ Tendsto (fun x : ℝ => shiftSum 1 (-q) 1 (-ray φ x) / shiftSum 1 (-q) 0 (-ray φ x))
      atTop (𝓝 (-1))
  simp only [reversed_sum 1 (-q), neg_neg, zpow_zero, one_mul, zpow_one, neg_one_mul, neg_div]
  refine ⟨hne, ?_⟩
  · intro hm
    have hlim := neg_injective (tendsto_nhds_unique ht.neg hm)
    have hnum : 1 - q ≠ 0 := sub_ne_zero.mpr
      ((dirichletSum_eq_zero_iff 1 hq).mp hD).2.symm
    have hden : 1 + q ≠ 0 := by rw [add_comm]; exact (moments_of_root hq hD).1
    exact (mul_ne_zero two_ne_zero (div_ne_zero hnum hden)) (add_left_cancel (hlim.trans (add_zero 1).symm))

end

end LeanHEP.Topics.StrongCP.Audits.R001_102
