/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_55
import LeanHEP.Topics.StrongCP.Audits.R001_42

/-!
# T001-60: The Bessel converse of the small-volume ansatz, and complex first-harmonic generators

Source: `Ai:2022htq` (`arXiv:2205.15093v1`), `CP_proceedings_arxiv.tex:L141-L149` (`eq:Ansatz0`,
`eq:Zbeta0`, `#EQ-02`), and `Ai:2024cnp` (`arXiv:2404.16026v2`), `cpconservation.tex:L644-L646`
(`#EQ-14`) and `L652-L656` (`#ASSUMP-06`). This file extends T001-55 (`SmallVolume`). It uses
`besselI` (T001-27/T001-42), and the expansion of `exp (x cos t)`, the addition theorem and the
summability of `besselI` proved in R001-42.

## Results

1. **Power series** (`besselI_natCast_eq_tsum`, `besselI_neg`). For `n : ℕ`,
   `I_n(x) = ∑_j (x/2)^(n+j)/(n+j)! · (x/2)^j/j!`, and `I_{-n} = I_n`.
2. **The Bessel family satisfies the ansatz** (`bessel_ansatz_all`, `bessel_ansatz`). For every real
   `β` and `Ω`, `I_n(2βΩ) = Ω^|n| · besselF β |n| (Ω²)` with
   `besselF β k y = ∑_j β^(k+2j) y^j / ((k+j)! j!)`. Here `besselF β k 0 = β^k/k!` (`besselF_zero`),
   so `f 0 0 = 1` and `f 1 0 = β`, and `besselF β k` has derivative `β^(k+2)/((k+1)! · 1!)` at `0`
   (`besselF_hasDerivAt`).
3. **Domination** (`abs_besselI_sub_le`, `bessel_slopeDominated`). For `0 < Ω ≤ 1`,
   `|I_n(2βΩ) - I_n(0)| ≤ |β|^|n|/|n|! · E β · Ω` with `E β = ∑_j (β²)^j/j!`, and this majorant is
   summable over `ℤ` (`summable_besselMajorant`).
4. **Bidirectional characterization** (`bessel_iff`). A real family `g` equals `I_n(2βΩ)` on
   `Ω ≥ 0` for some real `β` iff it satisfies the subvolume convolution law, absolute slice
   summability for `Ω ≥ 0`, the ansatz with `f 0 0 = 1` and every `f k` differentiable within
   `[0, ∞)` at `0`, and domination. The backward direction is T001-55's
   `sectors_eq_besselI_of_ansatz`. So the hypotheses of that classification are satisfiable, and
   they characterize exactly the Bessel family.
5. **The enlarged family `exp (c Ω) · I_n(2βΩ)`** (`expBessel`). It satisfies the convolution law,
   absolute slice summability and domination for every `c` and `β` (`expBessel_convolution`,
   `expBessel_summable`, `expBessel_slopeDominated`). It fits T001-55's weakened ansatz with charged
   ansatz functions differentiable within `[0, ∞)` at `0` iff `c = 0` or `β = 0`
   (`expBessel_weakAnsatz_iff`): for `c β ≠ 0` the charged function `f 1` has an infinite slope at
   `0` (`expBessel_one_not_differentiable`). For `c ≠ 0` it fits the original ansatz for no `f` with
   `f 0` differentiable at `0` (`expBessel_not_ansatz`). Hence, under the hypotheses of T001-55's
   `sectors_of_weakAnsatz`, `c = 0` or `f 1 0 = 0` (`weakAnsatz_hypotheses_degenerate`): the
   enlarged classification adds only `diagModel`.
6. **Complex weights** (`ComplexAnsatz`: `g n Ω = Ω^|n| · f n (Ω²)` for `Ω ≥ 0`, with
   `f : ℤ → ℝ → ℂ` indexed by the signed sector). If every `f n` is differentiable within `[0, ∞)`
   at `0`, the right derivative of `g n` at `0` is `f n 0` for `|n| = 1` and `0` otherwise
   (`complexAnsatz_hasDerivWithinAt`). With absolute slice summability and domination
   (`SlopeDominatedC`) the generator is `h(φ) = f 1 0 e^{iφ} + f (-1) 0 e^{-iφ}`
   (`genFunHC_of_complexAnsatz`).
7. **Classification of complex weights** (`sectors_of_complexAnsatz`). The convolution law, absolute
   slice summability, the complex ansatz with `f 0 0 = 1`, differentiability of every `f n` within
   `[0, ∞)` at `0` and domination give `g n Ω = twoMode A B Ω n` for `Ω ≥ 0`, with `A = f 1 0` and
   `B = f (-1) 0`. Here `twoMode A B Ω n = ∑_k (ΩA)^k/k! · (ΩB)^(k-n)/(k-n)!` are the Fourier
   coefficients of `exp (Ω (A e^{iφ} + B e^{-iφ}))` (`twoMode_series`). The proof uses uniqueness
   of the Fourier coefficients of absolutely summable complex sequences (`coeff_unique`).
8. **When the phase factor emerges** (`twoMode_scaled`, `twoMode_phase`, `phase_form_iff`). For real
   `ρ` and `w ≠ 0`, `twoMode (ρw) (ρw⁻¹) Ω n = w^n · I_n(2ρΩ)`. Under the hypotheses of 7, the weights
   have the form `I_n(2βΩ) e^{inθ}` of `#EQ-02` for some real `β`, `θ` iff `B = conj A`.
9. **Complex-angle weights** (`ratioModel`). For real `ρ` and `r ≠ 0`, the weights `r^n · I_n(2ρΩ)`
   satisfy every hypothesis of 7 (`ratioModel_hypotheses`), with generator
   `ρ r e^{iφ} + ρ r⁻¹ e^{-iφ}` (`ratioModel_genFunHC`). For `ρ ≠ 0` they have the phase form iff
   `r = 1` or `r = -1` (`ratioModel_phase_iff`). T001-55's real ansatz is indexed by `|n|` and so
   forces `g (-n) = g n`.

**Scope.** The ansatz, the convolution law, absolute slice summability and domination are inputs.
Analyticity of the weights is not derived, and the instanton derivation of `eq:Ansatz0` is not
addressed. The complex weights of 6–9 are general functions `ℤ → ℝ → ℂ`, not required to come from
a `PhaseFactorizedSectorModel`.

- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: high` (session effort xhigh;
  the repository effort scale has no xhigh value)
-/

namespace LeanHEP.Topics.StrongCP.SmallVolumeConverse

open Filter Topology Set
open LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.GenFun
open LeanHEP.Topics.StrongCP.AnalyticInsertion LeanHEP.Topics.StrongCP.SmallVolume
open LeanHEP.Topics.StrongCP.Audits.R001_42

/-! ## The power series of `besselI` -/

theorem besselI_neg (n : ℤ) (x : ℝ) : besselI (-n) x = besselI n x := by
  simp [besselI, coeff, kernel]

theorem besselI_natAbs (n : ℤ) (x : ℝ) : besselI (n.natAbs : ℤ) x = besselI n x := by
  rcases Int.natAbs_eq n with h | h
  · rw [← h]
  · rw [h, besselI_neg, Int.natAbs_neg, Int.natAbs_natCast]

/-- `I_n(x) = ∑_k ray x k · ray x (k - n)` (Cauchy product of `exp((x/2)e^{it})` and
`exp((x/2)e^{-it})`). -/
theorem besselI_eq_tsum_ray (x : ℝ) (n : ℤ) :
    besselI n x = ∑' k : ℤ, ray x k * ray x (k - n) := by
  have h (s : ℝ) : series (fun n => ∑' k : ℤ, ray x k * ray x (-(n - k))) s =
      (Real.exp (x * Real.cos s) : ℂ) := by
    rw [series_conv (b := fun n => ray x (-n)) (ray_summable x)
        ((Equiv.neg ℤ).summable_iff.mpr (ray_summable x)), reflected_series,
      ray_series, ray_series, ← Complex.exp_add, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Complex.cos, mul_comm Complex.I, mul_comm Complex.I]
    ring
  rw [← eq_besselI h n]
  simp only [neg_sub]

/-- **Power series.** For `n : ℕ`, `I_n(x) = ∑_j (x/2)^(n+j)/(n+j)! · (x/2)^j/j!`. -/
theorem besselI_natCast_eq_tsum (x : ℝ) (n : ℕ) :
    besselI n x = ∑' j : ℕ, (x / 2) ^ (n + j) / ((n + j).factorial : ℝ) *
      ((x / 2) ^ j / (j.factorial : ℝ)) := by
  rw [besselI_eq_tsum_ray]
  have hinj : Function.Injective (fun j : ℕ => ((n + j : ℕ) : ℤ)) := fun a b h => by
    simp only [Nat.cast_add, add_right_inj, Nat.cast_inj] at h
    exact h
  have hsupp : Function.support (fun k : ℤ => ray x k * ray x (k - n)) ⊆
      Set.range (fun j : ℕ => ((n + j : ℕ) : ℤ)) := by
    intro k hk
    rw [Function.mem_support] at hk
    have h2 : ray x (k - n) ≠ 0 := right_ne_zero_of_mul hk
    have h3 : 0 ≤ k - n := by
      by_contra h
      exact h2 (ite_eq_right_iff.mpr (fun h' => absurd h' h))
    exact ⟨(k - n).toNat, by push_cast; omega⟩
  rw [← hinj.tsum_eq hsupp]
  congr 1
  funext j
  have hj : ((n + j : ℕ) : ℤ) - (n : ℤ) = (j : ℤ) := by push_cast; ring
  simp only [hj, ray_natCast]

/-! ## The ansatz functions of the Bessel family -/

/-- Taylor coefficients `β^(k+2j) / ((k+j)! j!)` of the ansatz function `besselF β k`. -/
noncomputable def besselCoeff (β : ℝ) (k j : ℕ) : ℝ :=
  β ^ (k + 2 * j) / (((k + j).factorial : ℝ) * (j.factorial : ℝ))

/-- Ansatz function of the Bessel family: `besselF β k y = ∑_j β^(k+2j) y^j / ((k+j)! j!)`, so
that `I_n(2βΩ) = Ω^|n| besselF β |n| (Ω²)`. -/
noncomputable def besselF (β : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  ∑' j : ℕ, besselCoeff β k j * y ^ j

/-- `E β = ∑_j (β²)^j / j!` (that is, `exp β²`), the constant in the Bessel bounds. -/
noncomputable def besselE (β : ℝ) : ℝ := ∑' j : ℕ, (β ^ 2) ^ j / (j.factorial : ℝ)

theorem norm_besselCoeff_mul_le (β : ℝ) (k j : ℕ) (y : ℝ) :
    ‖besselCoeff β k j * y ^ j‖ ≤
      |β| ^ k / (k.factorial : ℝ) * ((β ^ 2 * |y|) ^ j / (j.factorial : ℝ)) := by
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hkj : (k.factorial : ℝ) ≤ (k + j).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right k j)
  rw [besselCoeff, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((k + j).factorial : ℝ) * (j.factorial : ℝ))]
  rw [show |β| ^ k / (k.factorial : ℝ) * ((β ^ 2 * |y|) ^ j / (j.factorial : ℝ)) =
      |β| ^ (k + 2 * j) * |y| ^ j / ((k.factorial : ℝ) * (j.factorial : ℝ)) by
    rw [← sq_abs]; field_simp; ring]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right hkj hj.le

theorem summable_besselBound (β y : ℝ) :
    Summable fun j : ℕ => (β ^ 2 * |y|) ^ j / (j.factorial : ℝ) :=
  Real.summable_pow_div_factorial _

theorem summable_besselCoeff_mul (β : ℝ) (k : ℕ) (y : ℝ) :
    Summable fun j : ℕ => besselCoeff β k j * y ^ j :=
  Summable.of_norm_bounded ((summable_besselBound β y).mul_left _)
    (fun j => norm_besselCoeff_mul_le β k j y)

theorem summable_norm_besselCoeff (β : ℝ) (k : ℕ) :
    Summable fun j : ℕ => ‖besselCoeff β k j‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((summable_besselBound β 1).mul_left (|β| ^ k / (k.factorial : ℝ)))
  simpa using norm_besselCoeff_mul_le β k j 1

theorem besselF_zero (β : ℝ) (k : ℕ) : besselF β k 0 = β ^ k / (k.factorial : ℝ) := by
  rw [besselF, tsum_eq_single 0 (fun j hj => by simp [hj])]
  simp [besselCoeff]

/-- **The Bessel family satisfies the ansatz** (for every real `Ω`). -/
theorem bessel_ansatz_all (β : ℝ) (n : ℤ) (Ω : ℝ) :
    besselI n (2 * β * Ω) = Ω ^ n.natAbs * besselF β n.natAbs (Ω ^ 2) := by
  rw [← besselI_natAbs, besselI_natCast_eq_tsum, besselF, ← tsum_mul_left]
  congr 1
  funext j
  have hk : (0 : ℝ) < (n.natAbs + j).factorial := by exact_mod_cast Nat.factorial_pos _
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [besselCoeff, show 2 * β * Ω / 2 = β * Ω by ring]
  field_simp
  ring

theorem bessel_ansatz (β : ℝ) :
    SmallVolumeAnsatz (fun n Ω => besselI n (2 * β * Ω)) (besselF β) :=
  fun n Ω _ => bessel_ansatz_all β n Ω

/-- `besselF β k` is differentiable at `0`, with derivative its first Taylor coefficient. -/
theorem besselF_hasDerivAt (β : ℝ) (k : ℕ) :
    HasDerivAt (besselF β k) (besselCoeff β k 1) 0 := by
  set c := besselCoeff β k
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : ∀ y : ℝ, y ≠ 0 →
      slope (besselF β k) 0 y = ∑' j : ℕ, c (j + 1) * y ^ j := by
    intro y hy
    rw [slope_def_field, sub_zero, besselF, besselF,
      (summable_besselCoeff_mul β k y).tsum_eq_zero_add,
      (summable_besselCoeff_mul β k 0).tsum_eq_zero_add]
    have h0 : ∑' j : ℕ, c (j + 1) * (0 : ℝ) ^ (j + 1) = 0 := by simp
    rw [h0, add_zero, pow_zero, pow_zero, add_sub_cancel_left, ← tsum_div_const]
    congr 1
    funext j
    field_simp
    ring
  have hlim : Tendsto (fun y : ℝ => ∑' j : ℕ, c (j + 1) * y ^ j) (𝓝[≠] 0)
      (𝓝 (∑' j : ℕ, c (j + 1) * (0 : ℝ) ^ j)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((summable_nat_add_iff 1).mpr (summable_norm_besselCoeff β k)) (fun j => ?_) ?_
    · exact ((continuous_pow j).tendsto 0).const_mul _ |>.mono_left nhdsWithin_le_nhds
    · have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hmem] with y hy j
      rw [norm_mul, norm_pow]
      have : ‖y‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; exact hy
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) this)
  have hval : ∑' j : ℕ, c (j + 1) * (0 : ℝ) ^ j = c 1 := by
    rw [tsum_eq_single 0 (fun j hj => by simp [hj])]
    simp
  rw [hval] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun y hy => (hslope y hy).symm)

theorem besselF_differentiableWithinAt (β : ℝ) (k : ℕ) :
    DifferentiableWithinAt ℝ (besselF β k) (Ici 0) 0 :=
  (besselF_hasDerivAt β k).differentiableAt.differentiableWithinAt

/-! ## Domination for the Bessel family -/

/-- `|besselF β k y| ≤ |β|^k/k! · ∑_j (β²|y|)^j/j!`. -/
theorem abs_besselF_le (β : ℝ) (k : ℕ) (y : ℝ) :
    |besselF β k y| ≤ |β| ^ k / (k.factorial : ℝ) *
      ∑' j : ℕ, (β ^ 2 * |y|) ^ j / (j.factorial : ℝ) := by
  rw [← Real.norm_eq_abs, besselF, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (summable_besselCoeff_mul β k y).norm).trans ?_
  exact (summable_besselCoeff_mul β k y).norm.tsum_le_tsum (norm_besselCoeff_mul_le β k · y)
    ((summable_besselBound β y).mul_left _)

theorem besselE_mono (β : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    ∑' j : ℕ, (β ^ 2 * |y|) ^ j / (j.factorial : ℝ) ≤ besselE β := by
  refine (summable_besselBound β y).tsum_le_tsum (fun j => ?_) (by
    simpa using summable_besselBound β 1)
  have hj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  apply div_le_div_of_nonneg_right _ hj.le
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [sq_nonneg β, abs_nonneg y]

/-- For `0 ≤ y ≤ 1`: `|besselF β k y - besselF β k 0| ≤ y · |β|^k/k! · E β`. -/
theorem abs_besselF_sub_le (β : ℝ) (k : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |besselF β k y - besselF β k 0| ≤ y * (|β| ^ k / (k.factorial : ℝ) * besselE β) := by
  set c := besselCoeff β k
  have hs := summable_besselCoeff_mul β k y
  have hs0 := summable_besselCoeff_mul β k 0
  have hdiff : besselF β k y - besselF β k 0 = ∑' j : ℕ, (c j * y ^ j - c j * 0 ^ j) := by
    rw [besselF, besselF, hs.tsum_sub hs0]
  have hterm : ∀ j : ℕ, ‖c j * y ^ j - c j * 0 ^ j‖ ≤
      y * (|β| ^ k / (k.factorial : ℝ) * ((β ^ 2) ^ j / (j.factorial : ℝ))) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [pow_zero, mul_one, sub_self, norm_zero]
      positivity
    · rw [zero_pow hj.ne', mul_zero, sub_zero, norm_mul, norm_pow, Real.norm_of_nonneg hy0]
      have h1 := norm_besselCoeff_mul_le β k j 1
      simp only [one_pow, mul_one, abs_one] at h1
      have hyj : y ^ j ≤ y := pow_le_of_le_one hy0 hy1 hj.ne'
      calc ‖c j‖ * y ^ j ≤ ‖c j‖ * y := mul_le_mul_of_nonneg_left hyj (norm_nonneg _)
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 hy0
  rw [← Real.norm_eq_abs, hdiff]
  have hsb : Summable fun j : ℕ =>
      y * (|β| ^ k / (k.factorial : ℝ) * ((β ^ 2) ^ j / (j.factorial : ℝ))) :=
    ((by simpa using summable_besselBound β 1 :
      Summable fun j : ℕ => (β ^ 2) ^ j / (j.factorial : ℝ)).mul_left _).mul_left _
  refine (norm_tsum_le_tsum_norm ((hs.sub hs0).norm)).trans ?_
  refine ((hs.sub hs0).norm.tsum_le_tsum hterm hsb).trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_mul_left, besselE]

/-- Summable majorant `u n = |β|^|n|/|n|! · E β` over `ℤ`. -/
theorem summable_besselMajorant (β : ℝ) :
    Summable fun n : ℤ => |β| ^ n.natAbs / (n.natAbs.factorial : ℝ) * besselE β := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using (Real.summable_pow_div_factorial |β|).mul_right (besselE β)
  · simpa using (Real.summable_pow_div_factorial |β|).mul_right (besselE β)

/-- Explicit domination bound: for `0 < Ω ≤ 1`,
`|I_n(2βΩ) - I_n(0)| ≤ |β|^|n|/|n|! · E β · Ω`. -/
theorem abs_besselI_sub_le (β : ℝ) (n : ℤ) {Ω : ℝ} (hΩ : 0 < Ω) (hΩ1 : Ω ≤ 1) :
    |besselI n (2 * β * Ω) - besselI n (2 * β * 0)| ≤
      |β| ^ n.natAbs / (n.natAbs.factorial : ℝ) * besselE β * Ω := by
  have hy0 : 0 ≤ Ω ^ 2 := sq_nonneg Ω
  have hy1 : Ω ^ 2 ≤ 1 := by nlinarith
  have hy : Ω ^ 2 ≤ Ω := by nlinarith
  rw [bessel_ansatz_all β n Ω, bessel_ansatz_all β n 0]
  generalize n.natAbs = k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h := abs_besselF_sub_le β 0 hy0 hy1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at h ⊢
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num]
    have hE : 0 ≤ besselE β := tsum_nonneg (fun j => by positivity)
    nlinarith
  · rw [zero_pow hk.ne', zero_mul, sub_zero, abs_mul, abs_pow, abs_of_pos hΩ]
    have h1 := abs_besselF_le β k (Ω ^ 2)
    have h2 := besselE_mono β (y := Ω ^ 2) (by rw [abs_of_nonneg hy0]; exact hy1)
    have hΩk : Ω ^ k ≤ Ω := pow_le_of_le_one hΩ.le hΩ1 hk.ne'
    have hc : 0 ≤ |β| ^ k / (k.factorial : ℝ) := by positivity
    have hb : |besselF β k (Ω ^ 2)| ≤ |β| ^ k / (k.factorial : ℝ) * besselE β :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hc)
    calc Ω ^ k * |besselF β k (Ω ^ 2)|
        ≤ Ω * (|β| ^ k / (k.factorial : ℝ) * besselE β) :=
          mul_le_mul hΩk hb (abs_nonneg _) hΩ.le
      _ = |β| ^ k / (k.factorial : ℝ) * besselE β * Ω := by ring

/-- **Domination for the Bessel family**, with `δ = 1`. -/
theorem bessel_slopeDominated (β : ℝ) :
    SlopeDominated (fun n Ω => besselI n (2 * β * Ω)) :=
  ⟨1, one_pos, _, summable_besselMajorant β, fun n _ hΩ hΩ1 => abs_besselI_sub_le β n hΩ hΩ1⟩

/-! ## The Bessel converse -/

theorem bessel_convolution (β : ℝ) :
    SubvolumeConvolution (fun n Ω => besselI n (2 * β * Ω)) where
  summable n Ω₁ Ω₂ _ _ := (summable_mul_of_summable_norm (besselI_summable (2 * β * Ω₁))
      (besselI_summable (2 * β * Ω₂))).comp_injective (i := fun k : ℤ => (k, n - k))
        fun k l h => congrArg Prod.fst h
  convolution n Ω₁ Ω₂ _ _ := by
    rw [mul_add, besselI_add]

/-- **Bidirectional characterization.** A real sector family is `I_n(2βΩ)` on `Ω ≥ 0` for some
real `β` iff it satisfies the subvolume convolution law, absolute slice summability, the
small-volume ansatz with `f 0 0 = 1` and every `f k` differentiable within `[0, ∞)` at `0`, and
domination of the difference quotients. -/
theorem bessel_iff (g : ℤ → ℝ → ℝ) :
    (∃ β : ℝ, ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = besselI n (2 * β * Ω)) ↔
      SubvolumeConvolution g ∧ (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖) ∧
      ∃ f : ℕ → ℝ → ℝ, SmallVolumeAnsatz g f ∧ f 0 0 = 1 ∧
        (∀ k, DifferentiableWithinAt ℝ (f k) (Ici 0) 0) ∧ SlopeDominated g := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨⟨fun n Ω₁ Ω₂ h₁ h₂ => ?_, fun n Ω₁ Ω₂ h₁ h₂ => ?_⟩, fun Ω hΩ => ?_, besselF β,
      fun n Ω hΩ => ?_, by simp [besselF_zero], besselF_differentiableWithinAt β, ?_⟩
    · refine ((bessel_convolution β).summable n Ω₁ Ω₂ h₁ h₂).congr (fun k => ?_)
      simp only [hβ k Ω₁ h₁, hβ (n - k) Ω₂ h₂]
    · rw [hβ n _ (add_nonneg h₁ h₂), (bessel_convolution β).convolution n Ω₁ Ω₂ h₁ h₂]
      exact tsum_congr fun k => by simp only [hβ k Ω₁ h₁, hβ (n - k) Ω₂ h₂]
    · exact (besselI_summable (2 * β * Ω)).congr fun n => by rw [hβ n Ω hΩ]
    · rw [hβ n Ω hΩ]; exact bessel_ansatz_all β n Ω
    · obtain ⟨δ, hδ, u, hu, hb⟩ := bessel_slopeDominated β
      exact ⟨δ, hδ, u, hu, fun n Ω hΩ hΩδ => by
        rw [hβ n Ω hΩ.le, hβ n 0 le_rfl]; exact hb n Ω hΩ hΩδ⟩
  · rintro ⟨hconv, hsum, f, hA, hf0, hf, hdom⟩
    exact ⟨f 1 0, sectors_eq_besselI_of_ansatz g f hconv hsum hA hf0 hf hdom⟩

/-! ## The enlarged family `exp (c Ω) · I_n(2βΩ)` -/

/-- The family `exp (c Ω) · I_n(2βΩ)` produced by T001-55's `sectors_of_weakAnsatz`. -/
noncomputable def expBessel (c β : ℝ) (n : ℤ) (Ω : ℝ) : ℝ :=
  Real.exp (c * Ω) * besselI n (2 * β * Ω)

theorem expBessel_convolution (c β : ℝ) : SubvolumeConvolution (expBessel c β) where
  summable n Ω₁ Ω₂ h₁ h₂ := by
    refine (((bessel_convolution β).summable n Ω₁ Ω₂ h₁ h₂).mul_left
      (Real.exp (c * Ω₁) * Real.exp (c * Ω₂))).congr fun k => ?_
    simp only [expBessel]
    ring
  convolution n Ω₁ Ω₂ h₁ h₂ := by
    have h := (bessel_convolution β).convolution n Ω₁ Ω₂ h₁ h₂
    simp only [expBessel]
    rw [h, mul_add, Real.exp_add, ← tsum_mul_left]
    exact tsum_congr fun k => by ring

theorem expBessel_summable (c β Ω : ℝ) : Summable fun n : ℤ => ‖expBessel c β n Ω‖ := by
  refine ((besselI_summable (2 * β * Ω)).mul_left (Real.exp (c * Ω))).congr fun n => ?_
  simp [expBessel, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Domination holds for every `c` and `β`. -/
theorem expBessel_slopeDominated (c β : ℝ) : SlopeDominated (expBessel c β) := by
  refine ⟨min 1 (1 / (|c| + 1)), by positivity,
    fun n => Real.exp |c| * (|β| ^ n.natAbs / (n.natAbs.factorial : ℝ) * besselE β) +
      (if n = 0 then 2 * |c| else 0),
    ((summable_besselMajorant β).mul_left _).add (hasSum_ite_eq (0 : ℤ) (2 * |c|)).summable,
    fun n Ω hΩ hΩδ => ?_⟩
  have hΩ1 : Ω ≤ 1 := hΩδ.trans (min_le_left _ _)
  have hΩc : Ω ≤ 1 / (|c| + 1) := hΩδ.trans (min_le_right _ _)
  have hb := abs_besselI_sub_le β n hΩ hΩ1
  have hexp : Real.exp (c * Ω) ≤ Real.exp |c| := by
    apply Real.exp_le_exp.mpr
    calc c * Ω ≤ |c| * Ω := mul_le_mul_of_nonneg_right (le_abs_self c) hΩ.le
      _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hΩ1 (abs_nonneg c)
      _ = |c| := mul_one _
  have hcΩ : |c * Ω| ≤ 1 := by
    rw [abs_mul, abs_of_pos hΩ]
    have h1 : Ω * (|c| + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hΩc; linarith
    nlinarith [abs_nonneg c]
  have he1 : |Real.exp (c * Ω) - 1| ≤ 2 * |c| * Ω := by
    have := Real.abs_exp_sub_one_le hcΩ
    rwa [abs_mul, abs_of_pos hΩ, ← mul_assoc] at this
  have hsplit : expBessel c β n Ω - expBessel c β n 0 =
      Real.exp (c * Ω) * (besselI n (2 * β * Ω) - besselI n (2 * β * 0)) +
        (Real.exp (c * Ω) - 1) * besselI n (2 * β * 0) := by
    simp only [expBessel, mul_zero, Real.exp_zero, one_mul]
    ring
  have hI0 : |besselI n (2 * β * 0)| = if n = 0 then 1 else 0 := by
    rw [mul_zero, besselI_at_zero]
    split_ifs <;> simp
  have t1 : Real.exp (c * Ω) * |besselI n (2 * β * Ω) - besselI n (2 * β * 0)| ≤
      Real.exp |c| * (|β| ^ n.natAbs / (n.natAbs.factorial : ℝ) * besselE β) * Ω := by
    calc Real.exp (c * Ω) * |besselI n (2 * β * Ω) - besselI n (2 * β * 0)|
        ≤ Real.exp |c| * (|β| ^ n.natAbs / (n.natAbs.factorial : ℝ) * besselE β * Ω) :=
          mul_le_mul hexp hb (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have t2 : |Real.exp (c * Ω) - 1| * (if n = 0 then (1 : ℝ) else 0) ≤
      (if n = 0 then 2 * |c| else 0) * Ω := by
    split_ifs
    · simpa using he1
    · simp
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, hI0, abs_of_pos (Real.exp_pos (c * Ω))]
  refine (add_le_add t1 t2).trans (le_of_eq ?_)
  ring

/-- **No differentiable charged ansatz function when `c β ≠ 0`.** If `c ≠ 0` and `β ≠ 0` and
`exp (c Ω) · I_1(2βΩ) = Ω · q (Ω²)` for `Ω > 0`, then `q` is not differentiable within
`[0, ∞)` at `0`: the factor `exp (c √y)` gives `q` an infinite slope at `y = 0`. -/
theorem expBessel_one_not_differentiable {c β : ℝ} (hc : c ≠ 0) (hβ : β ≠ 0) (q : ℝ → ℝ)
    (hq : ∀ Ω : ℝ, 0 < Ω → expBessel c β 1 Ω = Ω * q (Ω ^ 2)) :
    ¬ DifferentiableWithinAt ℝ q (Ici 0) 0 := by
  intro hdiff
  set Q : ℝ → ℝ := fun Ω => q (Ω ^ 2) with hQdef
  set R : ℝ → ℝ := fun Ω => Real.exp (c * Ω) * besselF β 1 (Ω ^ 2) with hRdef
  have hQ : HasDerivWithinAt Q 0 (Ioi 0) 0 :=
    (hasDerivWithinAt_sq_comp hdiff).mono Ioi_subset_Ici_self
  have hR : HasDerivWithinAt R (c * β) (Ioi 0) 0 := by
    have h1 : HasDerivAt (fun Ω : ℝ => Real.exp (c * Ω)) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
    have h3 := (h1.hasDerivWithinAt.mul
      (hasDerivWithinAt_sq_comp (besselF_differentiableWithinAt β 1))).mono Ioi_subset_Ici_self
    convert h3 using 1
    simp [besselF_zero]
  have heq : ∀ Ω ∈ Ioi (0 : ℝ), Q Ω = R Ω := by
    intro Ω hΩ
    have hΩ' : (0 : ℝ) < Ω := hΩ
    have h := hq Ω hΩ'
    rw [expBessel, bessel_ansatz_all β 1 Ω] at h
    simp only [Int.natAbs_one, pow_one] at h
    have h2 : Ω * (q (Ω ^ 2) - Real.exp (c * Ω) * besselF β 1 (Ω ^ 2)) = 0 := by
      linear_combination -h
    have h3 := (mul_eq_zero.mp h2).resolve_left hΩ'.ne'
    simp only [hQdef, hRdef]
    linarith
  have h0 : Q 0 = R 0 := by
    have t1 : Tendsto Q (𝓝[>] 0) (𝓝 (Q 0)) := hQ.continuousWithinAt.tendsto
    have t2 : Tendsto Q (𝓝[>] 0) (𝓝 (R 0)) :=
      hR.continuousWithinAt.tendsto.congr'
        (eventually_nhdsWithin_of_forall fun Ω hΩ => (heq Ω hΩ).symm)
    exact tendsto_nhds_unique t1 t2
  have hR' : HasDerivWithinAt R 0 (Ioi 0) 0 :=
    hQ.congr (fun y hy => (heq y hy).symm) h0.symm
  exact mul_ne_zero hc hβ ((uniqueDiffWithinAt_Ioi 0).eq_deriv _ hR' hR).symm

/-- **The weakened ansatz fits `exp (c Ω) · I_n(2βΩ)` only when `c β = 0`.** There are `F0` and
charged ansatz functions `f k` (`k ≠ 0`) differentiable within `[0, ∞)` at `0` with
`WeakAnsatz (expBessel c β) F0 f` iff `c = 0` or `β = 0`. -/
theorem expBessel_weakAnsatz_iff (c β : ℝ) :
    (∃ (F0 : ℝ → ℝ) (f : ℕ → ℝ → ℝ), WeakAnsatz (expBessel c β) F0 f ∧
      ∀ k, k ≠ 0 → DifferentiableWithinAt ℝ (f k) (Ici 0) 0) ↔ c = 0 ∨ β = 0 := by
  constructor
  · rintro ⟨F0, f, hA, hf⟩
    by_contra h
    rw [not_or] at h
    exact expBessel_one_not_differentiable h.1 h.2 (f 1)
      (fun Ω hΩ => by simpa using hA.2 1 one_ne_zero Ω hΩ.le) (hf 1 one_ne_zero)
  · rintro (rfl | rfl)
    · refine ⟨fun Ω => besselI 0 (2 * β * Ω), besselF β,
        ⟨fun Ω _ => by simp [expBessel], fun n _ Ω _ => ?_⟩,
        fun k _ => besselF_differentiableWithinAt β k⟩
      simp only [expBessel, zero_mul, Real.exp_zero, one_mul]
      exact bessel_ansatz_all β n Ω
    · refine ⟨fun Ω => Real.exp (c * Ω), fun _ _ => 0, ⟨fun Ω _ => ?_, fun n hn Ω _ => ?_⟩,
        fun k _ => differentiableWithinAt_const 0⟩
      · simp [expBessel, besselI_at_zero]
      · simp [expBessel, besselI_at_zero, hn]

/-- For `c ≠ 0`, `exp (c Ω) · I_n(2βΩ)` satisfies the original ansatz for no `f` with `f 0`
differentiable within `[0, ∞)` at `0`. -/
theorem expBessel_not_ansatz {c : ℝ} (hc : c ≠ 0) (β : ℝ) (f : ℕ → ℝ → ℝ)
    (hA : SmallVolumeAnsatz (expBessel c β) f) : ¬ DifferentiableWithinAt ℝ (f 0) (Ici 0) 0 := by
  intro hf
  have h1 := ansatz_hasDerivWithinAt hA 0 (by simpa using hf)
  rw [ansatzSlope_zero] at h1
  have hfun : expBessel c β 0 = fun Ω => Real.exp (c * Ω) * besselF β 0 (Ω ^ 2) := by
    funext Ω
    rw [expBessel, bessel_ansatz_all β 0 Ω]
    simp
  have e1 : HasDerivAt (fun Ω : ℝ => Real.exp (c * Ω)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).exp
  have e3 := e1.hasDerivWithinAt.mul (hasDerivWithinAt_sq_comp (besselF_differentiableWithinAt β 0))
    (s := Ici 0)
  have h2 : HasDerivWithinAt (expBessel c β 0) c (Ici 0) 0 := by
    rw [hfun]
    convert e3 using 1
    simp [besselF_zero]
  exact hc ((uniqueDiffWithinAt_Ici 0).eq_deriv _ h2 h1)

/-- **T001-55's weakened classification is degenerate.** Under the hypotheses of
`sectors_of_weakAnsatz`, `c = 0` or `f 1 0 = 0`: the family is the Bessel family (`c = 0`) or
`diagModel c` (`f 1 0 = 0`). -/
theorem weakAnsatz_hypotheses_degenerate (g : ℤ → ℝ → ℝ) (F0 : ℝ → ℝ) (f : ℕ → ℝ → ℝ)
    (c : ℝ) (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hA : WeakAnsatz g F0 f) (hF0 : F0 0 = 1) (hc : HasDerivWithinAt F0 c (Ici 0) 0)
    (hf : ∀ k, k ≠ 0 → DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (hdom : SlopeDominated g) : c = 0 ∨ f 1 0 = 0 := by
  have hg := sectors_of_weakAnsatz g F0 f c hconv hsum hA hF0 hc hf hdom
  refine (expBessel_weakAnsatz_iff c (f 1 0)).mp
    ⟨F0, f, ⟨fun Ω hΩ => ?_, fun n hn Ω hΩ => ?_⟩, hf⟩
  · rw [← hA.1 Ω hΩ, hg 0 Ω hΩ]; rfl
  · rw [← hA.2 n hn Ω hΩ, hg n Ω hΩ]; rfl

/-! ## Complex sector weights -/

/-- Generating function of complex sector weights, `G(φ, Ω) = ∑' n, g n Ω e^{inφ}`. -/
noncomputable def genFunC (g : ℤ → ℝ → ℂ) (φ Ω : ℝ) : ℂ :=
  ∑' n : ℤ, g n Ω * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))

/-- Generator `h(φ) = ∂_Ω G(φ, 0⁺)` of complex sector weights. -/
noncomputable def genFunHC (g : ℤ → ℝ → ℂ) (φ : ℝ) : ℂ :=
  derivWithin (fun Ω : ℝ => genFunC g φ Ω) (Ici 0) 0

/-- Complex small-volume ansatz with signed-index functions: `g n Ω = Ω ^ |n| * f n (Ω ^ 2)`
for `Ω ≥ 0`. Unlike `SmallVolumeAnsatz`, the sectors `n` and `-n` may have different `f`. -/
def ComplexAnsatz (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℂ) : Prop :=
  ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = (Ω : ℂ) ^ n.natAbs * f n (Ω ^ 2)

/-- Domination of the difference quotients at `Ω = 0` for complex weights. -/
def SlopeDominatedC (g : ℤ → ℝ → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ u : ℤ → ℝ, Summable u ∧
    ∀ (n : ℤ) (Ω : ℝ), 0 < Ω → Ω ≤ δ → ‖g n Ω - g n 0‖ ≤ u n * Ω

/-- Right derivative at `0` predicted by `ComplexAnsatz`: `f n 0` for `|n| = 1`, else `0`. -/
noncomputable def complexSlope (f : ℤ → ℝ → ℂ) (n : ℤ) : ℂ :=
  if n.natAbs = 1 then f n 0 else 0

theorem hasDerivWithinAt_sq_compC {q : ℝ → ℂ} (hq : DifferentiableWithinAt ℝ q (Ici 0) 0) :
    HasDerivWithinAt (fun Ω : ℝ => q (Ω ^ 2)) 0 (Ici 0) 0 := by
  have h2 : HasDerivWithinAt (fun Ω : ℝ => Ω ^ 2) 0 (Ici 0) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
  have hq' : HasDerivWithinAt q (derivWithin q (Ici 0) 0) (Ici 0) ((0 : ℝ) ^ 2) := by
    rw [zero_pow two_ne_zero]; exact hq.hasDerivWithinAt
  have := HasDerivWithinAt.scomp (h := fun Ω : ℝ => Ω ^ 2) (0 : ℝ) hq' h2
    (fun y _ => sq_nonneg y)
  rw [zero_smul] at this
  exact this

theorem pow_mul_sq_hasDerivWithinAtC (k : ℕ) {q : ℝ → ℂ}
    (hq : DifferentiableWithinAt ℝ q (Ici 0) 0) :
    HasDerivWithinAt (fun Ω : ℝ => (Ω : ℂ) ^ k * q (Ω ^ 2)) (if k = 1 then q 0 else 0)
      (Ici 0) 0 := by
  have hp := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).pow k
  have hprod := hp.hasDerivWithinAt.mul (hasDerivWithinAt_sq_compC hq)
  have hfun : (fun Ω : ℝ => (Ω : ℂ) ^ k * q (Ω ^ 2)) =
      ((fun y : ℝ => ((id y : ℝ) : ℂ)) ^ k * fun Ω => q (Ω ^ 2)) := by
    funext Ω; simp
  rw [hfun]
  convert hprod using 1
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h
  · simp [h]
  · simp [h]
  · have h1 : k ≠ 1 := by omega
    have h2 : k - 1 ≠ 0 := by omega
    simp [h1, zero_pow h2]

/-- **Complex sector slopes.** -/
theorem complexAnsatz_hasDerivWithinAt {g : ℤ → ℝ → ℂ} {f : ℤ → ℝ → ℂ}
    (hA : ComplexAnsatz g f) (n : ℤ) (hf : DifferentiableWithinAt ℝ (f n) (Ici 0) 0) :
    HasDerivWithinAt (g n) (complexSlope f n) (Ici 0) 0 :=
  (pow_mul_sq_hasDerivWithinAtC n.natAbs hf).congr (fun x hx => hA n x hx) (hA n 0 le_rfl)

theorem summable_genFunC_slice {g : ℤ → ℝ → ℂ} {φ Ω : ℝ}
    (hs : Summable fun n : ℤ => ‖g n Ω‖) :
    Summable fun n : ℤ => ‖g n Ω * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))‖ :=
  hs.congr fun n => by rw [norm_mul, norm_exp_int_mul, mul_one]

/-- **Termwise differentiation at `Ω = 0`**, complex weights. -/
theorem hasDerivWithinAt_genFunC (g : ℤ → ℝ → ℂ) (d : ℤ → ℂ) (φ : ℝ)
    (hd : ∀ n, HasDerivWithinAt (g n) (d n) (Ici 0) 0)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hdom : SlopeDominatedC g) :
    HasDerivWithinAt (fun Ω => genFunC g φ Ω)
      (∑' n : ℤ, d n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) (Ici 0) 0 := by
  obtain ⟨δ, hδ, u, hu, hbound⟩ := hdom
  set e : ℤ → ℂ := fun n => Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) with he
  have h0 : (0 : ℝ) ∉ Ioi (0 : ℝ) := by simp
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' h0]
  have hslope : ∀ Ω : ℝ, 0 < Ω → slope (fun Ω => genFunC g φ Ω) 0 Ω =
      ∑' n : ℤ, ((Ω : ℂ)⁻¹ * (g n Ω - g n 0)) * e n := by
    intro Ω hΩ
    rw [slope_def_module, sub_zero]
    have hs1 := Summable.of_norm (summable_genFunC_slice (φ := φ) (hsum Ω hΩ.le))
    have hs0 := Summable.of_norm (summable_genFunC_slice (φ := φ) (hsum 0 le_rfl))
    unfold genFunC
    rw [← hs1.tsum_sub hs0, Complex.real_smul, ← tsum_mul_left]
    congr 1
    funext n
    simp only [he]
    push_cast
    ring
  have hlim : Tendsto (fun Ω : ℝ => ∑' n : ℤ, ((Ω : ℂ)⁻¹ * (g n Ω - g n 0)) * e n)
      (𝓝[>] 0) (𝓝 (∑' n : ℤ, d n * e n)) := by
    refine tendsto_tsum_of_dominated_convergence hu (fun n => ?_) ?_
    · have h := hasDerivWithinAt_Ioi_iff_Ici.mpr (hd n)
      rw [hasDerivWithinAt_iff_tendsto_slope' h0] at h
      have h2 : Tendsto (fun Ω : ℝ => (Ω : ℂ)⁻¹ * (g n Ω - g n 0)) (𝓝[>] 0) (𝓝 (d n)) := by
        refine h.congr (fun Ω => ?_)
        simp [slope_def_module, Complex.real_smul]
      exact h2.mul_const (e n)
    · have hmem : Ioi (0 : ℝ) ∩ Iic δ ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds hδ)
      filter_upwards [hmem] with Ω hΩ n
      obtain ⟨hpos, hle⟩ := hΩ
      rw [mem_Ioi] at hpos
      rw [mem_Iic] at hle
      rw [norm_mul, he, norm_exp_int_mul, mul_one, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos]
      calc ‖g n Ω - g n 0‖ ≤ u n * Ω := hbound n Ω hpos hle
        _ = Ω * u n := mul_comm _ _
  exact hlim.congr' (eventually_nhdsWithin_of_forall (fun Ω hΩ => (hslope Ω hΩ).symm))

theorem tsum_complexSlope (f : ℤ → ℝ → ℂ) (φ : ℝ) :
    ∑' n : ℤ, complexSlope f n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) =
      f 1 0 * Complex.exp (Complex.I * (φ : ℂ)) +
        f (-1) 0 * Complex.exp (Complex.I * (-(φ : ℂ))) := by
  rw [tsum_eq_sum (s := {1, -1})]
  · have e1 : complexSlope f 1 = f 1 0 := by simp [complexSlope]
    have e2 : complexSlope f (-1) = f (-1) 0 := by simp [complexSlope]
    rw [Finset.sum_pair (by decide), e1, e2]
    push_cast
    ring_nf
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [complexSlope, natAbs_ne_one_of_not_mem hn.1 hn.2]

/-- **Generator from the complex ansatz:** `h(φ) = f 1 0 e^{iφ} + f (-1) 0 e^{-iφ}`. -/
theorem genFunHC_of_complexAnsatz (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℂ) (hA : ComplexAnsatz g f)
    (hf : ∀ n, DifferentiableWithinAt ℝ (f n) (Ici 0) 0)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hdom : SlopeDominatedC g) (φ : ℝ) :
    genFunHC g φ = f 1 0 * Complex.exp (Complex.I * (φ : ℂ)) +
      f (-1) 0 * Complex.exp (Complex.I * (-(φ : ℂ))) := by
  rw [genFunHC, (hasDerivWithinAt_genFunC g (complexSlope f) φ
    (fun n => complexAnsatz_hasDerivWithinAt hA n (hf n)) hsum hdom).derivWithin
    (uniqueDiffWithinAt_Ici 0), tsum_complexSlope]

theorem genFunC_add (g : ℤ → ℝ → ℂ) (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (φ : ℝ) {Ω₁ Ω₂ : ℝ} (h₁ : 0 ≤ Ω₁) (h₂ : 0 ≤ Ω₂) :
    genFunC g φ (Ω₁ + Ω₂) = genFunC g φ Ω₁ * genFunC g φ Ω₂ := by
  refine tsum_convolution (w := fun Ω n =>
    g n Ω * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) ?_ ?_ h₁ h₂
  · intro Ω hΩ
    exact summable_genFunC_slice (hsum Ω hΩ)
  · intro n Ω₁ Ω₂ h₁' h₂'
    have hfac : ∀ k : ℤ,
        (g k Ω₁ * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) *
          (g (n - k) Ω₂ * Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (φ : ℂ))) =
        (g k Ω₁ * g (n - k) Ω₂) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) := by
      intro k
      have hexp : Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) *
          Complex.exp (Complex.I * ((n - k : ℤ) : ℂ) * (φ : ℂ)) =
          Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_mul_mul_comm, hexp]
    simp_rw [hfac]
    rw [tsum_mul_right, hconv.convolution n Ω₁ Ω₂ h₁' h₂']

theorem genFunC_zero_of_ansatz {g : ℤ → ℝ → ℂ} {f : ℤ → ℝ → ℂ} (hA : ComplexAnsatz g f)
    (hf0 : f 0 0 = 1) (φ : ℝ) : genFunC g φ 0 = 1 := by
  unfold genFunC
  rw [tsum_eq_single 0]
  · rw [hA 0 0 le_rfl]
    simp [hf0]
  · intro n hn
    rw [hA n 0 le_rfl, Complex.ofReal_zero, zero_pow (Int.natAbs_ne_zero.mpr hn), zero_mul,
      zero_mul]

/-! ### Fourier coefficients of absolutely summable complex series -/

/-- Fourier series of complex coefficients. -/
noncomputable def seriesC (a : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑' n : ℤ, a n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))

theorem integral_exp_int (m : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1]
    simp

/-- **Uniqueness of Fourier coefficients.** Two absolutely summable complex sequences with the
same Fourier series at every angle are equal. -/
theorem coeff_unique {a b : ℤ → ℂ} (ha : Summable fun n => ‖a n‖)
    (hb : Summable fun n => ‖b n‖) (h : ∀ t : ℝ, seriesC a t = seriesC b t) (n : ℤ) :
    a n = b n := by
  set c : ℤ → ℂ := fun k => a k - b k with hc
  have hcs : Summable fun k => ‖c k‖ :=
    (ha.add hb).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_sub_le _ _)
  have hslice (t : ℝ) (d : ℤ → ℂ) (hd : Summable fun k => ‖d k‖) :
      Summable fun k => d k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) :=
    Summable.of_norm (hd.congr fun k => by rw [norm_mul, norm_exp_int_mul, mul_one])
  have hzero : ∀ t : ℝ, seriesC c t = 0 := by
    intro t
    have h1 : seriesC c t = seriesC a t - seriesC b t := by
      unfold seriesC
      rw [← (hslice t a ha).tsum_sub (hslice t b hb)]
      exact tsum_congr fun k => by simp only [hc]; ring
    rw [h1, h t, sub_self]
  set F : ℤ → ℝ → ℂ := fun k t => c k * Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (t : ℂ))
    with hF
  have hI : HasSum (fun k => ∫ t in (0 : ℝ)..(2 * Real.pi), F k t)
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        seriesC c t * Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ))) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (F := F)
      (μ := MeasureTheory.volume) (fun k _ => ‖c k‖)
    · intro k
      exact (show Continuous (F k) by simp only [hF]; fun_prop).aestronglyMeasurable
    · intro k
      filter_upwards with t _
      simp only [hF]
      rw [norm_mul, norm_exp_int_mul, mul_one]
    · filter_upwards with t _
      exact hcs
    · exact intervalIntegrable_const
    · filter_upwards with t _
      refine ((hslice t c hcs).hasSum.mul_right
        (Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ)))).congr_fun fun k => ?_
      simp only [hF]
      rw [mul_assoc (c k), ← Complex.exp_add]
      congr 2
      push_cast
      ring
  have hrhs : (∫ t in (0 : ℝ)..(2 * Real.pi),
      seriesC c t * Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * (t : ℂ))) = 0 := by
    simp [hzero]
  rw [hrhs] at hI
  have hlhs : (fun k => ∫ t in (0 : ℝ)..(2 * Real.pi), F k t) =
      fun k => if k = n then c n * ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    funext k
    simp only [hF]
    rw [intervalIntegral.integral_const_mul, integral_exp_int]
    by_cases hk : k = n
    · subst hk; simp
    · have : k - n ≠ 0 := sub_ne_zero.mpr hk
      simp [hk, this]
  rw [hlhs] at hI
  have hval := (hasSum_ite_eq n (c n * ((2 * Real.pi : ℝ) : ℂ))).unique hI
  have hπ : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hcn : c n = 0 := (mul_eq_zero.mp hval).resolve_right hπ
  simpa [hc, sub_eq_zero] using hcn

theorem summable_of_seriesC_ne_zero {a : ℤ → ℂ} {t : ℝ} (h : seriesC a t ≠ 0) :
    Summable fun n => ‖a n‖ := by
  have hs : Summable fun n => a n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by
    by_contra hn
    exact h (tsum_eq_zero_of_not_summable hn)
  exact (summable_norm_iff.mpr hs).congr fun n => by rw [norm_mul, norm_exp_int_mul, mul_one]

/-! ### The two-mode coefficients -/

/-- Coefficients of `exp (z e^{it})`: `z^k / k!` for `k ≥ 0`, else `0`. -/
noncomputable def cray (z : ℂ) (k : ℤ) : ℂ :=
  if 0 ≤ k then z ^ k.toNat / (k.toNat.factorial : ℂ) else 0

theorem cray_natCast (z : ℂ) (k : ℕ) : cray z k = z ^ k / (k.factorial : ℂ) := by
  simp [cray]

theorem cray_eq_zero {z : ℂ} {k : ℤ} (h : k ∉ Set.range ((↑) : ℕ → ℤ)) : cray z k = 0 :=
  ite_eq_right fun h0 => h ⟨k.toNat, Int.toNat_of_nonneg h0⟩

theorem cray_summable (z : ℂ) : Summable fun k : ℤ => ‖cray z k‖ := by
  rw [← Function.Injective.summable_iff (Nat.cast_injective (R := ℤ))
    fun n hn => by rw [cray_eq_zero hn, norm_zero]]
  simpa only [Function.comp_def, cray_natCast] using NormedSpace.norm_expSeries_div_summable z

theorem cray_series (z : ℂ) (t : ℝ) :
    seriesC (cray z) t = Complex.exp (z * Complex.exp (Complex.I * t)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (z * Complex.exp (Complex.I * t))
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine ((Function.Injective.hasSum_iff (Nat.cast_injective (R := ℤ))
    fun n hn => by rw [cray_eq_zero hn, zero_mul]).mp (h.congr_fun fun k => ?_)).tsum_eq
  rw [Function.comp_apply, cray_natCast, mul_pow, ← Complex.exp_natCast_mul]
  push_cast
  rw [mul_div_right_comm]
  congr 2
  ring

theorem seriesC_conv {a b : ℤ → ℂ} (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) (t : ℝ) :
    seriesC (fun n => ∑' k : ℤ, a k * b (n - k)) t = seriesC a t * seriesC b t := by
  set F : ℤ → ℂ := fun k => a k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) with hF
  set G : ℤ → ℂ := fun k => b k * Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) with hG
  have sF : Summable fun k => ‖F k‖ := ha.congr fun k => by
    rw [hF, norm_mul, norm_exp_int_mul, mul_one]
  have sG : Summable fun k => ‖G k‖ := hb.congr fun k => by
    rw [hG, norm_mul, norm_exp_int_mul, mul_one]
  have hprod : Summable fun p : ℤ × ℤ => F p.1 * G p.2 := summable_mul_of_summable_norm sF sG
  have hterm (n : ℤ) : (∑' k : ℤ, a k * b (n - k)) *
      Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) = ∑' k : ℤ, F k * G (n - k) := by
    rw [← tsum_mul_right]
    refine tsum_congr fun k => ?_
    simp only [hF, hG]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  calc seriesC (fun n => ∑' k : ℤ, a k * b (n - k)) t
      = ∑' n : ℤ, ∑' k : ℤ, F k * G (n - k) := tsum_congr hterm
    _ = ∑' p : ℤ × ℤ, F p.1 * G p.2 := tsum_diagonal (F := fun k m => F k * G m) hprod
    _ = (∑' k, F k) * ∑' k, G k := (tsum_mul_tsum_of_summable_norm sF sG).symm

theorem reflected_seriesC (a : ℤ → ℂ) (t : ℝ) :
    seriesC (fun n => a (-n)) t = seriesC a (-t) := by
  refine Eq.trans (tsum_congr fun n => ?_) ((Equiv.neg ℤ).tsum_eq fun n : ℤ =>
    a n * Complex.exp (Complex.I * (n : ℂ) * ((-t : ℝ) : ℂ)))
  rw [Equiv.neg_apply]
  congr 2
  push_cast
  ring

/-- Two-mode coefficients: the Fourier coefficients of `exp (Ω (A e^{iφ} + B e^{-iφ}))`,
`twoMode A B Ω n = ∑_k (ΩA)^k/k! · (ΩB)^(k-n)/(k-n)!` (terms with `k < 0` or `k < n` vanish). -/
noncomputable def twoMode (A B : ℂ) (Ω : ℝ) (n : ℤ) : ℂ :=
  ∑' k : ℤ, cray (Ω * A) k * cray (Ω * B) (k - n)

theorem twoMode_series (A B : ℂ) (Ω t : ℝ) :
    seriesC (twoMode A B Ω) t = Complex.exp ((Ω : ℂ) *
      (A * Complex.exp (Complex.I * (t : ℂ)) + B * Complex.exp (Complex.I * (-(t : ℂ))))) := by
  have h := seriesC_conv (b := fun m => cray (Ω * B) (-m)) (cray_summable (Ω * A))
    ((Equiv.neg ℤ).summable_iff.mpr (cray_summable (Ω * B))) t
  have heq : (fun n => ∑' k : ℤ, cray (Ω * A) k * (fun m => cray (Ω * B) (-m)) (n - k)) =
      twoMode A B Ω := by
    funext n
    simp only [twoMode, neg_sub]
  rw [heq] at h
  rw [h, reflected_seriesC, cray_series, cray_series, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem twoMode_summable (A B : ℂ) (Ω : ℝ) : Summable fun n => ‖twoMode A B Ω n‖ :=
  summable_of_seriesC_ne_zero (t := 0) (by rw [twoMode_series]; exact Complex.exp_ne_zero _)

/-- **Classification of complex sector weights.** Subvolume convolution, absolute slice
summability, the complex ansatz with `f 0 0 = 1` and every `f n` differentiable within
`[0, ∞)` at `0`, and domination give `g n Ω = twoMode (f 1 0) (f (-1) 0) Ω n` for `Ω ≥ 0`. -/
theorem sectors_of_complexAnsatz (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℂ)
    (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hA : ComplexAnsatz g f) (hf0 : f 0 0 = 1)
    (hf : ∀ n, DifferentiableWithinAt ℝ (f n) (Ici 0) 0)
    (hdom : SlopeDominatedC g) :
    ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = twoMode (f 1 0) (f (-1) 0) Ω n := by
  intro n Ω hΩ
  have hG : ∀ φ : ℝ, genFunC g φ Ω = Complex.exp ((Ω : ℂ) *
      (f 1 0 * Complex.exp (Complex.I * (φ : ℂ)) +
        f (-1) 0 * Complex.exp (Complex.I * (-(φ : ℂ))))) := by
    intro φ
    have h0 := hasDerivWithinAt_genFunC g (complexSlope f) φ
      (fun n => complexAnsatz_hasDerivWithinAt hA n (hf n)) hsum hdom
    rw [tsum_complexSlope] at h0
    have hmul : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        genFunC g φ (a + b) = genFunC g φ a * genFunC g φ b :=
      fun a b ha hb => genFunC_add g hconv hsum φ ha hb
    have h1 := genFunC_zero_of_ansatz hA hf0 φ
    have hreg : ∀ x : ℝ, 0 ≤ x →
        DifferentiableWithinAt ℝ (fun Ω => genFunC g φ Ω) (Ici 0) x :=
      fun x hx => (hasDerivWithinAt_of_mul hmul h1 h0 hx).differentiableWithinAt
    rw [eq_exp_of_mul (F := fun Ω => genFunC g φ Ω) hmul h1 hreg Ω hΩ,
      h0.derivWithin (uniqueDiffWithinAt_Ici 0)]
  refine coeff_unique (a := fun n => g n Ω) (hsum Ω hΩ) (twoMode_summable _ _ Ω)
    (fun t => ?_) n
  rw [twoMode_series]
  exact hG t

/-! ### When does the phase factor `e^{i θ̄ n}` emerge? -/

/-- `twoMode (ρ w) (ρ w⁻¹) Ω n = w^n · I_n(2ρΩ)` for real `ρ` and `w ≠ 0`. -/
theorem twoMode_scaled (ρ : ℝ) {w : ℂ} (hw : w ≠ 0) (Ω : ℝ) (n : ℤ) :
    twoMode (ρ * w) (ρ * w⁻¹) Ω n = w ^ n * (besselI n (2 * ρ * Ω) : ℂ) := by
  rw [besselI_eq_tsum_ray, Complex.ofReal_tsum, ← tsum_mul_left]
  unfold twoMode
  refine tsum_congr fun k => ?_
  by_cases hk : 0 ≤ k
  · by_cases hkn : 0 ≤ k - n
    · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hkn
      have hn : n = (a : ℤ) - b := by omega
      rw [hb, cray_natCast, cray_natCast, ray_natCast, ray_natCast, hn, zpow_sub₀ hw,
        zpow_natCast, zpow_natCast, show 2 * ρ * Ω / 2 = ρ * Ω by ring]
      have ha : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
      have hb' : (b.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
      push_cast
      simp only [mul_pow, inv_pow]
      field_simp
    · have h1 : cray ((Ω : ℂ) * (ρ * w⁻¹)) (k - n) = 0 := ite_eq_right_iff.mpr (fun h => absurd h hkn)
      have h2 : ray (2 * ρ * Ω) (k - n) = 0 := ite_eq_right_iff.mpr (fun h => absurd h hkn)
      rw [h1, h2]
      simp
  · have h1 : cray ((Ω : ℂ) * (ρ * w)) k = 0 := ite_eq_right_iff.mpr (fun h => absurd h hk)
    have h2 : ray (2 * ρ * Ω) k = 0 := ite_eq_right_iff.mpr (fun h => absurd h hk)
    rw [h1, h2]
    simp

/-- With `w = e^{iθ}`: `twoMode (β e^{iθ}) (β e^{-iθ}) Ω n = I_n(2βΩ) e^{inθ}`, the form of
`Ai:2022htq#EQ-02`. -/
theorem twoMode_phase (β θ : ℝ) (Ω : ℝ) (n : ℤ) :
    twoMode (β * Complex.exp ((θ : ℂ) * Complex.I)) (β * Complex.exp (-((θ : ℂ) * Complex.I)))
      Ω n = (besselI n (2 * β * Ω) : ℂ) * Complex.exp (Complex.I * n * θ) := by
  rw [Complex.exp_neg, twoMode_scaled β (Complex.exp_ne_zero _), ← Complex.exp_intCast_mul,
    mul_comm]
  congr 2
  ring

theorem besselI_pm_one_hasDerivAt (β : ℝ) {m : ℤ} (hm : m = 1 ∨ m = -1) :
    HasDerivAt (fun Ω : ℝ => besselI m (2 * β * Ω)) β 0 := by
  have h := (besselI_deriv m (2 * β * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul (2 * β))
  refine h.congr_deriv ?_
  rw [mul_zero, besselI_at_zero, besselI_at_zero]
  rcases hm with rfl | rfl <;> norm_num <;> ring

/-- **The phase factor emerges iff `B = conj A`.** Under the hypotheses of
`sectors_of_complexAnsatz`, the weights have the form `I_n(2βΩ) e^{inθ}` for some real `β`, `θ`
(all `n`, all `Ω ≥ 0`) iff `f (-1) 0 = conj (f 1 0)`. -/
theorem phase_form_iff (g : ℤ → ℝ → ℂ) (f : ℤ → ℝ → ℂ)
    (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hA : ComplexAnsatz g f) (hf0 : f 0 0 = 1)
    (hf : ∀ n, DifferentiableWithinAt ℝ (f n) (Ici 0) 0)
    (hdom : SlopeDominatedC g) :
    (∃ β θ : ℝ, ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω →
      g n Ω = (besselI n (2 * β * Ω) : ℂ) * Complex.exp (Complex.I * n * θ)) ↔
      f (-1) 0 = (starRingEnd ℂ) (f 1 0) := by
  constructor
  · rintro ⟨β, θ, hph⟩
    have hslope : ∀ m : ℤ, (m = 1 ∨ m = -1) →
        f m 0 = β * Complex.exp (Complex.I * m * θ) := by
      intro m hm
      have h1 := complexAnsatz_hasDerivWithinAt hA m (hf m)
      have hm1 : m.natAbs = 1 := by rcases hm with rfl | rfl <;> rfl
      simp only [complexSlope, hm1, ↓reduceIte] at h1
      have h2 : HasDerivWithinAt (g m) (β * Complex.exp (Complex.I * m * θ)) (Ici 0) 0 := by
        have h3 := ((besselI_pm_one_hasDerivAt β hm).ofReal_comp.mul_const
          (Complex.exp (Complex.I * m * θ))).hasDerivWithinAt (s := Ici 0)
        exact h3.congr (fun x hx => hph m x hx) (hph m 0 le_rfl)
      exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1 h2
    rw [hslope 1 (Or.inl rfl), hslope (-1) (Or.inr rfl), map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj]
    congr 2
    simp [Complex.conj_ofReal]
  · intro hB
    have hg := sectors_of_complexAnsatz g f hconv hsum hA hf0 hf hdom
    obtain ⟨ρ, θ, hA1⟩ : ∃ ρ θ : ℝ, f 1 0 = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      ⟨_, _, (Complex.norm_mul_exp_arg_mul_I (f 1 0)).symm⟩
    have hB1 : f (-1) 0 = (ρ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [hB, hA1, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal]
    refine ⟨ρ, θ, fun n Ω hΩ => ?_⟩
    rw [hg n Ω hΩ, hA1, hB1]
    exact twoMode_phase ρ θ Ω n

/-! ### Complex-angle weights: `r^n · I_n(2ρΩ)` -/

/-- Weights with a sector-dependent ratio, `r^n · I_n(2ρΩ)`. For `r > 0`, `r^n = e^{inθ̄}` formally,
with the complex (non-real for `r ≠ 1`) angle `θ̄ = -i log r`. -/
noncomputable def ratioModel (ρ r : ℝ) (n : ℤ) (Ω : ℝ) : ℂ :=
  (r : ℂ) ^ n * (besselI n (2 * ρ * Ω) : ℂ)

/-- Ansatz functions of `ratioModel`: `r^n · besselF ρ |n|`. -/
noncomputable def ratioF (ρ r : ℝ) (n : ℤ) (y : ℝ) : ℂ :=
  (r : ℂ) ^ n * (besselF ρ n.natAbs y : ℂ)

theorem ratioModel_ansatz (ρ r : ℝ) : ComplexAnsatz (ratioModel ρ r) (ratioF ρ r) := by
  intro n Ω _
  rw [ratioModel, ratioF, bessel_ansatz_all ρ n Ω]
  push_cast
  ring

theorem ratioF_zero (ρ r : ℝ) : ratioF ρ r 0 0 = 1 := by
  simp [ratioF, besselF_zero]

theorem ratioF_one (ρ r : ℝ) : ratioF ρ r 1 0 = (ρ : ℂ) * r := by
  simp only [ratioF, besselF_zero, Int.natAbs_one, zpow_one, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one]
  ring

theorem ratioF_neg_one (ρ r : ℝ) : ratioF ρ r (-1) 0 = (ρ : ℂ) * (r : ℂ)⁻¹ := by
  simp only [ratioF, besselF_zero, Int.natAbs_neg, Int.natAbs_one, zpow_neg, zpow_one, pow_one,
    Nat.factorial_one, Nat.cast_one, div_one]
  ring

theorem ratioF_differentiableWithinAt (ρ r : ℝ) (n : ℤ) :
    DifferentiableWithinAt ℝ (ratioF ρ r n) (Ici 0) 0 :=
  (((besselF_hasDerivAt ρ n.natAbs).ofReal_comp).const_mul ((r : ℂ) ^ n)).differentiableAt
    |>.differentiableWithinAt

theorem norm_ofReal_zpow (r : ℝ) (n : ℤ) : ‖(r : ℂ) ^ n‖ = |r| ^ n := by
  rw [norm_zpow, Complex.norm_real, Real.norm_eq_abs]

theorem summable_zpow_mul (s r : ℝ) :
    Summable fun n : ℤ => r ^ n * (s ^ n.natAbs / (n.natAbs.factorial : ℝ)) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (Real.summable_pow_div_factorial (r * s)).congr fun m => ?_
    simp only [zpow_natCast, Int.natAbs_natCast, mul_pow]
    ring
  · refine (Real.summable_pow_div_factorial (r⁻¹ * s)).congr fun m => ?_
    simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, mul_pow, inv_pow]
    ring

theorem ratioModel_summable (ρ r Ω : ℝ) :
    Summable fun n : ℤ => ‖ratioModel ρ r n Ω‖ := by
  set S := ∑' j : ℕ, (ρ ^ 2 * |Ω ^ 2|) ^ j / (j.factorial : ℝ)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((summable_zpow_mul (|ρ| * |Ω|) |r|).mul_right S)
  rw [ratioModel, norm_mul, norm_ofReal_zpow, Complex.norm_real, Real.norm_eq_abs,
    bessel_ansatz_all ρ n Ω, abs_mul, abs_pow]
  have h1 := abs_besselF_le ρ n.natAbs (Ω ^ 2)
  have hz : 0 ≤ |r| ^ n := zpow_nonneg (abs_nonneg r) n
  calc |r| ^ n * (|Ω| ^ n.natAbs * |besselF ρ n.natAbs (Ω ^ 2)|)
      ≤ |r| ^ n * (|Ω| ^ n.natAbs * (|ρ| ^ n.natAbs / (n.natAbs.factorial : ℝ) * S)) := by
        gcongr
    _ = |r| ^ n * ((|ρ| * |Ω|) ^ n.natAbs / (n.natAbs.factorial : ℝ)) * S := by
        rw [mul_pow]; ring

theorem ratioModel_convolution (ρ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    SubvolumeConvolution (ratioModel ρ r) where
  summable n Ω₁ Ω₂ h₁ h₂ := by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    refine ((Complex.summable_ofReal.mpr ((bessel_convolution ρ).summable n Ω₁ Ω₂ h₁ h₂)).mul_left
      ((r : ℂ) ^ n)).congr fun k => ?_
    have hz : (r : ℂ) ^ k * (r : ℂ) ^ (n - k) = (r : ℂ) ^ n := by
      rw [← zpow_add₀ hr', add_sub_cancel]
    simp only [ratioModel]
    rw [← hz]
    push_cast
    ring
  convolution n Ω₁ Ω₂ h₁ h₂ := by
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have h := (bessel_convolution ρ).convolution n Ω₁ Ω₂ h₁ h₂
    simp only [ratioModel]
    rw [h, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hz : (r : ℂ) ^ k * (r : ℂ) ^ (n - k) = (r : ℂ) ^ n := by
      rw [← zpow_add₀ hr', add_sub_cancel]
    rw [← hz]
    push_cast
    ring

theorem ratioModel_slopeDominated (ρ r : ℝ) :
    SlopeDominatedC (ratioModel ρ r) := by
  refine ⟨1, one_pos,
    fun n => |r| ^ n * (|ρ| ^ n.natAbs / (n.natAbs.factorial : ℝ)) * besselE ρ,
    (summable_zpow_mul |ρ| |r|).mul_right _, fun n Ω hΩ hΩ1 => ?_⟩
  have hb := abs_besselI_sub_le ρ n hΩ hΩ1
  rw [ratioModel, ratioModel, ← mul_sub, norm_mul, norm_ofReal_zpow, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have hz : 0 ≤ |r| ^ n := zpow_nonneg (abs_nonneg r) n
  calc |r| ^ n * |besselI n (2 * ρ * Ω) - besselI n (2 * ρ * 0)|
      ≤ |r| ^ n * (|ρ| ^ n.natAbs / (n.natAbs.factorial : ℝ) * besselE ρ * Ω) :=
        mul_le_mul_of_nonneg_left hb hz
    _ = _ := by ring

/-- **`ratioModel` satisfies every hypothesis** of `sectors_of_complexAnsatz` (for `r ≠ 0`). -/
theorem ratioModel_hypotheses (ρ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    SubvolumeConvolution (ratioModel ρ r) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖ratioModel ρ r n Ω‖) ∧
    ComplexAnsatz (ratioModel ρ r) (ratioF ρ r) ∧ ratioF ρ r 0 0 = 1 ∧
    (∀ n, DifferentiableWithinAt ℝ (ratioF ρ r n) (Ici 0) 0) ∧
    SlopeDominatedC (ratioModel ρ r) :=
  ⟨ratioModel_convolution ρ hr, fun Ω _ => ratioModel_summable ρ r Ω, ratioModel_ansatz ρ r,
    ratioF_zero ρ r, ratioF_differentiableWithinAt ρ r, ratioModel_slopeDominated ρ r⟩

/-- Generator of `ratioModel`: `h(φ) = ρ r e^{iφ} + ρ r⁻¹ e^{-iφ}`. -/
theorem ratioModel_genFunHC (ρ r φ : ℝ) :
    genFunHC (ratioModel ρ r) φ = (ρ : ℂ) * r * Complex.exp (Complex.I * (φ : ℂ)) +
      (ρ : ℂ) * (r : ℂ)⁻¹ * Complex.exp (Complex.I * (-(φ : ℂ))) := by
  rw [genFunHC_of_complexAnsatz _ _ (ratioModel_ansatz ρ r) (ratioF_differentiableWithinAt ρ r)
    (fun Ω _ => ratioModel_summable ρ r Ω) (ratioModel_slopeDominated ρ r) φ, ratioF_one,
    ratioF_neg_one]

/-- **Complex-angle weights are not of phase form.** For `ρ ≠ 0` and `r ≠ 0`, `r^n · I_n(2ρΩ)` has
the form `I_n(2βΩ) e^{inθ}` (real `β`, `θ`) iff `r = 1` or `r = -1`. -/
theorem ratioModel_phase_iff (ρ : ℝ) (hρ : ρ ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    (∃ β θ : ℝ, ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω →
      ratioModel ρ r n Ω = (besselI n (2 * β * Ω) : ℂ) * Complex.exp (Complex.I * n * θ)) ↔
      r = 1 ∨ r = -1 := by
  rw [phase_form_iff _ _ (ratioModel_convolution ρ hr) (fun Ω _ => ratioModel_summable ρ r Ω)
    (ratioModel_ansatz ρ r) (ratioF_zero ρ r) (ratioF_differentiableWithinAt ρ r)
    (ratioModel_slopeDominated ρ r), ratioF_one, ratioF_neg_one, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal]
  constructor
  · intro h
    have h1 : (r : ℂ)⁻¹ = r := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρ) h
    have h2 : r⁻¹ = r := by exact_mod_cast h1
    have h3 : r * r = 1 := by
      calc r * r = r⁻¹ * r := by rw [h2]
        _ = 1 := inv_mul_cancel₀ hr
    have h4 : (r - 1) * (r + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h4 with h5 | h5
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> push_cast <;> norm_num

/-! ## Provenance -/

/-- Provenance: the Bessel converse of `eq:Ansatz0` for `eq:Zbeta0` (`Ai:2022htq#EQ-02`). -/
def t001_60_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.SmallVolumeConverse.bessel_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 141
    lineEnd := 149
  }
  assumptions := ["Ai:2022htq#ASSUMP-01", "Ai:2024cnp#ASSUMP-06"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .high
  }

/-- Provenance: the phase factor `e^{i θ̄ Δn}` of `eq:Zbeta0` (`Ai:2022htq#EQ-02`) for complex
sector weights. -/
def t001_60_phase_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.SmallVolumeConverse.phase_form_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 141
    lineEnd := 149
  }
  assumptions := ["Ai:2022htq#ASSUMP-01", "Ai:2024cnp#ASSUMP-06"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .high
  }

/-- Provenance: the analytic subvolume ansatz `Ai:2024cnp#ASSUMP-06` and its weakened form. -/
def t001_60_ansatz_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-06"
  leanDecl := "LeanHEP.Topics.StrongCP.SmallVolumeConverse.weakAnsatz_hypotheses_degenerate"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 652
    lineEnd := 656
  }
  assumptions := ["Ai:2024cnp#ASSUMP-06"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .high
  }

end LeanHEP.Topics.StrongCP.SmallVolumeConverse
