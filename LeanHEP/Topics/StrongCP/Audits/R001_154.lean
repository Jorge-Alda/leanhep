import LeanHEP.Topics.StrongCP.Extensions.T001_154

/-!
# Concrete ray crossing, threshold brackets, and scaling-boundary witnesses (R001-154)

Review of T001-154, Ai:2020ptm (2001.07152v5), CPlimits.tex L1999–2026 (EQ-16) and
L2069–2070 (LIMIT-04).

Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: high
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_154

open Real Filter Topology Set
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions.T001_98 (besselTail printedBound)
open LeanHEP.Topics.StrongCP.Extensions.T001_147 (rPoly_zero rPoly_one_eval)
open LeanHEP.Topics.StrongCP.Extensions.T001_154

/-- The strict failure threshold `IsThreshold x N` uniquely determines `N`. -/
theorem threshold_unique {x : ℝ} {N₁ N₂ : ℕ}
    (h₁ : IsThreshold x N₁) (h₂ : IsThreshold x N₂) : N₁ = N₂ := by
  have h12 : N₁ ≤ N₂ := (h₁.2 N₂ h₂.1).1 ((h₂.2 N₂ h₂.1).2 le_rfl)
  have h21 : N₂ ≤ N₁ := (h₂.2 N₁ h₁.1).1 ((h₁.2 N₁ h₁.1).2 le_rfl)
  exact le_antisymm h12 h21

/-- Along the concrete ray `A = 3 > e`, the ratio starts below `1` at `M = 1`,
strictly increases from `M = 1` to `M = 2`, and crosses `1` at a natural
threshold `N` with `1 < N ≤ 192`. -/
theorem ray_A3_witness :
    besselTail (1 / 3) 1 < printedBound (1 / 3) 1 ∧
    besselTail (1 / 3) 1 / printedBound (1 / 3) 1 <
      besselTail (2 / 3) 2 / printedBound (2 / 3) 2 ∧
    ∃ N : ℕ, 1 < N ∧ N ≤ 192 ∧ ∀ M : ℕ, 0 < M →
      (printedBound (M / 3) M < besselTail (M / 3) M ↔ N ≤ M) ∧
      (M + 1 < N → besselTail (M / 3) M < printedBound (M / 3) M) := by
  have heLo := Real.exp_one_gt_d9
  have heHi := Real.exp_one_lt_d9
  have hA : exp 1 < (3 : ℝ) := by linarith
  have h1 : besselTail (1 / 3) 1 < printedBound (1 / 3) 1 :=
    (ray_tests hA (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : ((1 : ℕ) : ℝ) = 3 * (1 / 3))).1
      (by linarith)
  have h12 : besselTail (1 / 3) 1 / printedBound (1 / 3) 1 <
      besselTail (2 / 3) 2 / printedBound (2 / 3) 2 := by
    simpa using ray_strict hA (M := 1) (N := 2) (by decide) (by decide)
  obtain ⟨N, hN1, hN⟩ := ray_crossing hA
  have hN_le : ∀ M : ℕ, 0 < M → (M : ℝ) = 192 → N ≤ M := by
    intro M hM0 hM
    have hpos : (0 : ℝ) < 1 - exp 1 / 3 := by linarith
    have hxM : (0 : ℝ) < (M : ℝ) / 3 := by rw [hM]; norm_num
    have hreq : (M : ℝ) = 3 * ((M : ℝ) / 3) := by ring
    have hlt : printedBound ((M : ℝ) / 3) M < besselTail ((M : ℝ) / 3) M := by
      refine (ray_tests hA hxM hreq).2 ?_
      rw [hM, div_le_iff₀ hpos]
      norm_num
      linarith
    exact (hN M hM0).1.1 hlt
  have hN192 : N ≤ 192 := hN_le 192 (by omega) (by norm_num)
  exact ⟨h1, h12, N, hN1, hN192, hN⟩

/-- At concrete argument `x = 20`, there is a unique strict failure threshold `N`,
and it satisfies `55 ≤ N ≤ 85`. -/
theorem threshold_x20_witness :
    ∃ N : ℕ, (IsThreshold 20 N ∧ ∀ M : ℕ, IsThreshold 20 M → M = N) ∧
      55 ≤ N ∧ N ≤ 85 := by
  have heLo := Real.exp_one_gt_d9
  have heHi := Real.exp_one_lt_d9
  have hg : 0 < gap 20 := by unfold gap; linarith
  obtain ⟨N, hN⟩ := threshold_exists (x := 20) (by norm_num) hg
  obtain ⟨hlo, hhi⟩ := threshold_large (x := 20) (by norm_num) hN
  have h55 : 55 ≤ N := by
    have : (54 : ℝ) < N := by linarith
    exact_mod_cast (show 54 < N by exact_mod_cast this)
  have h85 : N ≤ 85 := by
    have : (N : ℝ) < 86 := by linarith
    have : N < 86 := by exact_mod_cast this
    omega
  exact ⟨N, ⟨hN, fun M hM => threshold_unique hM hN⟩, h55, h85⟩

/-- The unique positive zero `r` of `gap` lies in `(7 / 4, 9 / 5)`, and at `x = 2`
the unique strict failure threshold `N` satisfies the near-root bounds
`1 / 2 < N * (2 - r) < 45` together with `6 ≤ N ≤ 224`. -/
theorem boundary_root_and_x2_witness :
    ∃ r : ℝ, (0 < r ∧ gap r = 0 ∧ ∀ r' : ℝ, 0 < r' ∧ gap r' = 0 → r' = r) ∧
      (7 / 4 : ℝ) < r ∧ r < 9 / 5 ∧
      ∃ N : ℕ, (IsThreshold 2 N ∧ ∀ M : ℕ, IsThreshold 2 M → M = N) ∧
        1 / 2 < (N : ℝ) * (2 - r) ∧ (N : ℝ) * (2 - r) < 45 ∧
        6 ≤ N ∧ N ≤ 224 := by
  have heLo := Real.exp_one_gt_d9
  have heHi := Real.exp_one_lt_d9
  obtain ⟨r, ⟨hr0, hgapr⟩, hruniq⟩ := boundary_root
  have hr_gt : (7 / 4 : ℝ) < r := by
    by_contra! hle
    have : gap r < 0 := by
      unfold gap
      have h1 : (r - 7 / 4) * (r + 7 / 4 - (exp 1 - 1)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      nlinarith
    linarith
  have hr_lt : r < (9 / 5 : ℝ) := by
    by_contra! hge
    have : 0 < gap r := by
      unfold gap
      have h1 : 0 ≤ (r - 9 / 5) * (r + 9 / 5 - (exp 1 - 1)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    linarith
  have hg2 : 0 < gap 2 := by unfold gap; linarith
  obtain ⟨N, hN⟩ := threshold_exists (x := 2) (by norm_num) hg2
  obtain ⟨hlo, hhi⟩ := threshold_near_root hr0 hgapr (by linarith : r < 2) le_rfl hN
  have h6 : 6 ≤ N := by
    have : (5 : ℝ) < N := by linarith [hN.1]
    exact_mod_cast (show 5 < N by exact_mod_cast this)
  have h224 : N ≤ 224 := by
    have hdiff : (1 / 5 : ℝ) < 2 - r := by linarith
    have hNlt : (N : ℝ) < 225 := by nlinarith
    have : N < 225 := by exact_mod_cast hNlt
    omega
  exact ⟨r, ⟨hr0, hgapr, hruniq⟩, hr_gt, hr_lt,
    N, ⟨hN, fun M hM => threshold_unique hM hN⟩, hlo, hhi, h6, h224⟩

/-- Boundary contrast for the truncation error `err` (all limits as `x → +∞`):
* at `s = 0` (`c = 0`), `remainder K 0 = 0` and `err K 0 x = 0` for all `x > 0`;
* at `c = 1`, `K = 0`, `err 0 ⌊x⌋ x → -1` as `x → +∞` (bounded, confirming `0 < K` in
  `error_linear_unbounded` is necessary);
* at `c = 1`, `K = 1`, as `x → +∞`, `err 1 ⌊x⌋ x / x → 1 / 2`, `|err 1 ⌊x⌋ x| → +∞`, and
  `err 1 ⌊√x⌋ x → exp (-1 / 2) - 1 / 2 ≠ 0`;
* at the excluded argument `x = 0`, Lean's `a / 0 = 0` convention gives `err 1 1 0 = -1`. -/
theorem sqrt_linear_boundary_witness :
    (∀ K : ℕ, remainder K 0 = 0) ∧
    (∀ K : ℕ, ∀ x : ℝ, 0 < x → err K 0 x = 0) ∧
    Tendsto (fun x : ℝ => err 0 ⌊x⌋ x) atTop (𝓝 (-1)) ∧
    Tendsto (fun x : ℝ => err 1 ⌊x⌋ x / x) atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun x : ℝ => |err 1 ⌊x⌋ x|) atTop atTop ∧
    (Tendsto (fun x : ℝ => err 1 ⌊√x⌋ x) atTop (𝓝 (exp (-(1 / 2)) - 1 / 2)) ∧
      exp (-(1 / 2)) - 1 / 2 ≠ 0) ∧
    err 1 1 0 = -1 := by
  have hrem0 : ∀ K : ℕ, remainder K 0 = 0 := by
    intro K
    unfold remainder
    rw [Finset.sum_range_succ']
    simp [lead]
  have hlin0 : Tendsto (fun x : ℝ => err 0 ⌊x⌋ x) atTop (𝓝 (-1)) := by
    simpa [lead] using error_linear 0 (c := 1) one_ne_zero
  have hlin1 : Tendsto (fun x : ℝ => err 1 ⌊x⌋ x / x) atTop (𝓝 (1 / 2)) := by
    have h := error_linear 1 (c := 1) one_ne_zero
    norm_num [lead] at h
    exact h
  have hunb1 : Tendsto (fun x : ℝ => |err 1 ⌊x⌋ x|) atTop atTop := by
    simpa using error_linear_unbounded (K := 1) (c := 1) one_pos one_ne_zero
  have hrem1_eq : remainder 1 1 = exp (-(1 / 2)) - 1 / 2 := by
    unfold remainder
    norm_num [Finset.sum_range_succ, lead]
  have hsqrt1 : Tendsto (fun x : ℝ => err 1 ⌊√x⌋ x) atTop (𝓝 (exp (-(1 / 2)) - 1 / 2)) := by
    have h := error_sqrt 1 (c := 1) one_ne_zero
    simp only [one_mul, one_pow, hrem1_eq] at h
    exact h
  have hrem1_ne : exp (-(1 / 2)) - 1 / 2 ≠ 0 := by
    rw [← hrem1_eq]
    exact remainder_ne 1 (by norm_num)
  have hjunk : err 1 1 0 = -1 := by
    have hb0 : besselI 0 0 = 1 := by
      simp only [besselI, AnalyticInsertion.coeff, AnalyticInsertion.kernel,
        zero_mul, Real.exp_zero, Int.cast_zero, Real.cos_zero, mul_one,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [pi_ne_zero]
    have hb1 : besselI 1 0 = 0 := by
      simp only [besselI, AnalyticInsertion.coeff, AnalyticInsertion.kernel,
        zero_mul, Real.exp_zero, Int.cast_one, one_mul, integral_cos,
        Real.sin_pi, Real.sin_zero, sub_self, zero_div]
    unfold err
    simp [Finset.sum_range_succ, hb0, hb1, rPoly_zero, rPoly_one_eval]
  exact ⟨hrem0, fun K x hx => error_zero K x hx, hlin0, hlin1, hunb1, ⟨hsqrt1, hrem1_ne⟩, hjunk⟩

end LeanHEP.Topics.StrongCP.Audits.R001_154
