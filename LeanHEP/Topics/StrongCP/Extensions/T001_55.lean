/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_42
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# T001-55: The generating-function generator from the small-volume sector ansatz

Source: `Ai:2022htq` (`arXiv:2205.15093v1`), `CP_proceedings_arxiv.tex:L141-L149`
(`eq:Ansatz0`, `eq:Zbeta0`, `#EQ-02`), and `Ai:2024cnp` (`arXiv:2404.16026v2`),
`cpconservation.tex:L652-L656` (`#ASSUMP-06`), with the subvolume convolution law
`#EQ-14` (`cpconservation.tex:L644-L646`).

T001-37 reduced the Bessel solution `#EQ-02` to the generating function
`G(φ, Ω) = ∑' n, g n Ω e^{inφ}` (`genFun`) and its generator `h(φ) = ∂_Ω G(φ, 0⁺)`
(`genFunH`), and assumed the first-harmonic form of `h`. This file derives that form from the
ansatz `g n Ω = Ω ^ |n| * f |n| (Ω ^ 2)` (`SmallVolumeAnsatz`, imposed for `Ω ≥ 0` only).

## Results

1. **Sector slopes** (`pow_mul_sq_hasDerivWithinAt`, `ansatz_hasDerivWithinAt`). If `f |n|` is
   differentiable within `[0, ∞)` at `0`, the right derivative of `g n` at `Ω = 0` is
   `ansatzSlope f n`: `0` for `n = 0`, `f 1 0` for `|n| = 1`, and `0` for `|n| ≥ 2`.
2. **Termwise differentiation** (`hasDerivWithinAt_genFun`, `genFunH_eq_tsum`). If every sector
   has a right derivative `d n` at `0`, every slice is absolutely summable for `Ω ≥ 0`, and the
   difference quotients are dominated, `|g n Ω - g n 0| ≤ u n * Ω` for `0 < Ω ≤ δ` with `u`
   summable (`SlopeDominated`), then `h(φ) = ∑' n, d n e^{inφ}`.
3. **Generator from the ansatz** (`genFunH_of_ansatz`, `genFunH_of_ansatz_cos`). Under the ansatz,
   differentiability of each `f k` within `[0, ∞)` at `0`, absolute slice summability for `Ω ≥ 0`
   and domination (`SlopeDominated`),
   `h(φ) = f 1 0 e^{iφ} + f 1 0 e^{-iφ} = 2 f 1 0 cos φ`. This is the hypothesis `hform` of
   T001-37 (`genFun_exp_form_cos`, T001-42 `sectors_eq_besselI`) with `A = B = f 1 0`. The
   conditions `f k 0 ≠ 0` of the paper are not used.
4. **Regularity on the whole ray** (`hasDerivWithinAt_of_mul`). A function `F` on `[0, ∞)` with
   `F (a + b) = F a * F b`, `F 0 = 1` and a right derivative `L` at `0` has derivative `F x * L`
   within `[0, ∞)` at every `x ≥ 0`. Applied to `G`, which is multiplicative under convolution
   and absolute slice summability and equals `1` at `0` under the zero-volume normalization,
   T001-37's ray-differentiability hypothesis follows from the right derivative at `0`.
5. **Classification** (`sectors_eq_besselI_of_ansatz`). Subvolume convolution, absolute slice
   summability, the ansatz with `f 0 0 = 1`, differentiability of each `f k` at `0` and domination
   give `g n Ω = besselI n (2 * f 1 0 * Ω)` for every `n` and every `Ω ≥ 0`. No parity hypothesis
   and no ray-differentiability hypothesis is needed.
6. **Dropping the `Ω²` dependence at `n = 0`** (`WeakAnsatz`). Suppose that for `Ω ≥ 0`,
   `g 0 Ω = F0 Ω` where `F0` has right derivative `c` at `0`, and the charged sectors keep the
   ansatz. Given absolute slice summability, domination and differentiability of the charged
   `f k` at `0`, `h(φ) = c + 2 f 1 0 cos φ` (`genFunH_of_weakAnsatz`). If in addition the
   convolution law holds and `F0 0 = 1`, then `g n Ω = exp (c * Ω) * besselI n (2 * f 1 0 * Ω)`
   for `Ω ≥ 0` (`sectors_of_weakAnsatz`).
   T001-37's `diagModel c` satisfies the weakened hypotheses with `f = 0` (`diagModel_weakAnsatz`,
   `diagModel_slopeDominated`), has `h ≡ c` (`diagModel_genFunH`), and is the `f 1 0 = 0` member of
   the enlarged family (`diagModel_eq_exp_mul_besselI`). For `c ≠ 0` it satisfies the original
   ansatz for no `f` with `f 0` differentiable at `0` (`diagModel_not_ansatz`). The `Ω²` dependence
   at `n = 0` is what removes the constant term from `h`.
7. **Domination cannot be dropped** (`spike`). The sectors `spike` satisfy the ansatz with every
   `f k` differentiable at `0` and `f 0 0 = 1` (`spike_ansatz`, `spikeF_differentiableWithinAt`),
   every slice is absolutely summable (`spike_summable`), and every sector has right derivative
   `0` at `0` (`spike_hasDerivWithinAt`). Yet
   `Ω ↦ G(0, Ω)` is not differentiable within `[0, ∞)` at `0`
   (`spike_not_differentiableWithinAt`).

**Scope.** The ansatz is an input, not derived from the cluster decomposition. The convolution
law is not used in items 1–3. Item 5 identifies the parameter `β` of `#EQ-02` with `f 1 0`.
Whether a given family satisfies the domination hypothesis is not checked here beyond
`diagModel`; in particular the Bessel family itself is not shown to satisfy the ansatz.

- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.SmallVolume

open Filter Topology Set
open LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.GenFun
open LeanHEP.Topics.StrongCP.AnalyticInsertion

/-! ## Hypotheses -/

/-- The small-volume sector ansatz `eq:Ansatz0` on the ray `Ω ≥ 0`:
`g n Ω = Ω ^ |n| * f |n| (Ω ^ 2)`. -/
def SmallVolumeAnsatz (g : ℤ → ℝ → ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = Ω ^ n.natAbs * f n.natAbs (Ω ^ 2)

/-- Domination of the difference quotients at `Ω = 0` by a summable sequence. -/
def SlopeDominated (g : ℤ → ℝ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ u : ℤ → ℝ, Summable u ∧
    ∀ (n : ℤ) (Ω : ℝ), 0 < Ω → Ω ≤ δ → |g n Ω - g n 0| ≤ u n * Ω

/-- Right derivative at `Ω = 0` predicted by the ansatz: `f 1 0` for `|n| = 1`, else `0`. -/
noncomputable def ansatzSlope (f : ℕ → ℝ → ℝ) (n : ℤ) : ℝ :=
  if n.natAbs = 1 then f 1 0 else 0

/-! ## Sector slopes -/

theorem hasDerivWithinAt_sq_comp {q : ℝ → ℝ} (hq : DifferentiableWithinAt ℝ q (Ici 0) 0) :
    HasDerivWithinAt (fun Ω : ℝ => q (Ω ^ 2)) 0 (Ici 0) 0 := by
  have h2 : HasDerivWithinAt (fun Ω : ℝ => Ω ^ 2) 0 (Ici 0) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
  have hq' : HasDerivWithinAt q (derivWithin q (Ici 0) 0) (Ici 0) ((0 : ℝ) ^ 2) := by
    rw [zero_pow two_ne_zero]; exact hq.hasDerivWithinAt
  have := HasDerivWithinAt.comp (h := fun Ω : ℝ => Ω ^ 2) (0 : ℝ) hq' h2
    (fun y _ => sq_nonneg y)
  rw [mul_zero] at this
  exact this

/-- **One sector.** If `q` is differentiable within `[0, ∞)` at `0`, then `Ω ↦ Ω ^ k * q (Ω ^ 2)`
has right derivative `q 0` at `0` when `k = 1` and `0` otherwise. -/
theorem pow_mul_sq_hasDerivWithinAt (k : ℕ) {q : ℝ → ℝ}
    (hq : DifferentiableWithinAt ℝ q (Ici 0) 0) :
    HasDerivWithinAt (fun Ω : ℝ => Ω ^ k * q (Ω ^ 2)) (if k = 1 then q 0 else 0) (Ici 0) 0 := by
  have hp : HasDerivWithinAt (fun Ω : ℝ => Ω ^ k) ((k : ℝ) * 0 ^ (k - 1)) (Ici 0) 0 :=
    (hasDerivAt_pow k 0).hasDerivWithinAt
  have hprod := hp.mul (hasDerivWithinAt_sq_comp hq)
  have hval : (k : ℝ) * 0 ^ (k - 1) * q ((0 : ℝ) ^ 2) + (0 : ℝ) ^ k * 0 =
      if k = 1 then q 0 else 0 := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h
    · simp [h]
    · simp [h]
    · have h1 : k ≠ 1 := by omega
      have h2 : k - 1 ≠ 0 := by omega
      simp [h1, zero_pow h2]
  rw [← hval]
  exact hprod

/-- **Sector slopes under the ansatz.** -/
theorem ansatz_hasDerivWithinAt {g : ℤ → ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hA : SmallVolumeAnsatz g f)
    (n : ℤ) (hf : DifferentiableWithinAt ℝ (f n.natAbs) (Ici 0) 0) :
    HasDerivWithinAt (g n) (ansatzSlope f n) (Ici 0) 0 := by
  have h := (pow_mul_sq_hasDerivWithinAt n.natAbs hf).congr (fun x hx => hA n x hx)
    (hA n 0 le_rfl)
  have hval : (if n.natAbs = 1 then f n.natAbs 0 else 0) = ansatzSlope f n := by
    unfold ansatzSlope
    split_ifs with h1
    · rw [h1]
    · rfl
  rwa [hval] at h

theorem ansatzSlope_zero (f : ℕ → ℝ → ℝ) : ansatzSlope f 0 = 0 := by simp [ansatzSlope]

theorem ansatzSlope_one (f : ℕ → ℝ → ℝ) : ansatzSlope f 1 = f 1 0 := by simp [ansatzSlope]

theorem ansatzSlope_neg_one (f : ℕ → ℝ → ℝ) : ansatzSlope f (-1) = f 1 0 := by
  simp [ansatzSlope]

theorem ansatzSlope_of_two_le (f : ℕ → ℝ → ℝ) {n : ℤ} (hn : 2 ≤ n.natAbs) :
    ansatzSlope f n = 0 := by
  simp [ansatzSlope, show n.natAbs ≠ 1 by omega]

/-! ## Termwise differentiation -/

/-- **Termwise differentiation at `Ω = 0`.** Sector right derivatives `d n`, absolute slice
summability and domination of the difference quotients give the right derivative of
`Ω ↦ G(φ, Ω)` at `0` as `∑' n, d n e^{inφ}`. -/
theorem hasDerivWithinAt_genFun (g : ℤ → ℝ → ℝ) (d : ℤ → ℝ) (φ : ℝ)
    (hd : ∀ n, HasDerivWithinAt (g n) (d n) (Ici 0) 0)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hdom : SlopeDominated g) :
    HasDerivWithinAt (fun Ω => genFun g φ Ω)
      (∑' n : ℤ, (d n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) (Ici 0) 0 := by
  obtain ⟨δ, hδ, u, hu, hbound⟩ := hdom
  set e : ℤ → ℂ := fun n => Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) with he
  have h0 : (0 : ℝ) ∉ Ioi (0 : ℝ) := by simp
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' h0]
  have hslope : ∀ Ω : ℝ, 0 < Ω → slope (fun Ω => genFun g φ Ω) 0 Ω =
      ∑' n : ℤ, ((Ω⁻¹ * (g n Ω - g n 0) : ℝ) : ℂ) * e n := by
    intro Ω hΩ
    rw [slope_def_module, sub_zero]
    have hs1 := Summable.of_norm (summable_genFun_slice (φ := φ) (hsum Ω hΩ.le))
    have hs0 := Summable.of_norm (summable_genFun_slice (φ := φ) (hsum 0 le_rfl))
    unfold genFun
    rw [← hs1.tsum_sub hs0, Complex.real_smul, ← tsum_mul_left]
    congr 1
    funext n
    simp only [he]
    push_cast
    ring
  have hlim : Tendsto (fun Ω => ∑' n : ℤ, ((Ω⁻¹ * (g n Ω - g n 0) : ℝ) : ℂ) * e n)
      (𝓝[>] 0) (𝓝 (∑' n : ℤ, (d n : ℂ) * e n)) := by
    refine tendsto_tsum_of_dominated_convergence hu (fun n => ?_) ?_
    · have h := hasDerivWithinAt_Ioi_iff_Ici.mpr (hd n)
      rw [hasDerivWithinAt_iff_tendsto_slope' h0] at h
      have h2 : Tendsto (fun Ω : ℝ => ((Ω⁻¹ * (g n Ω - g n 0) : ℝ) : ℂ)) (𝓝[>] 0)
          (𝓝 (d n : ℂ)) := by
        refine (Complex.continuous_ofReal.tendsto _).comp (h.congr (fun Ω => ?_))
        simp [slope_def_module, smul_eq_mul]
      exact h2.mul_const (e n)
    · have hmem : Ioi (0 : ℝ) ∩ Iic δ ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds hδ)
      filter_upwards [hmem] with Ω hΩ n
      obtain ⟨hpos, hle⟩ := hΩ
      rw [mem_Ioi] at hpos
      rw [mem_Iic] at hle
      rw [norm_mul, he, norm_exp_int_mul, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
      calc |g n Ω - g n 0| ≤ u n * Ω := hbound n Ω hpos hle
        _ = Ω * u n := mul_comm _ _
  exact hlim.congr' (eventually_nhdsWithin_of_forall (fun Ω hΩ => (hslope Ω hΩ).symm))

/-- The generator equals the termwise sum of the sector slopes. -/
theorem genFunH_eq_tsum (g : ℤ → ℝ → ℝ) (d : ℤ → ℝ) (φ : ℝ)
    (hd : ∀ n, HasDerivWithinAt (g n) (d n) (Ici 0) 0)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hdom : SlopeDominated g) :
    genFunH g φ = ∑' n : ℤ, (d n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) :=
  (hasDerivWithinAt_genFun g d φ hd hsum hdom).derivWithin (uniqueDiffWithinAt_Ici 0)

theorem natAbs_ne_one_of_not_mem {n : ℤ} (h1 : n ≠ 1) (h2 : n ≠ -1) : n.natAbs ≠ 1 := by
  intro h
  rcases Int.natAbs_eq_iff.mp h with h | h
  · exact h1 (by exact_mod_cast h)
  · exact h2 (by exact_mod_cast h)

theorem tsum_ansatzSlope (f : ℕ → ℝ → ℝ) (φ : ℝ) :
    ∑' n : ℤ, (ansatzSlope f n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) =
      (f 1 0 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) +
        (f 1 0 : ℂ) * Complex.exp (Complex.I * (-(φ : ℂ))) := by
  rw [tsum_eq_sum (s := {1, -1})]
  · rw [Finset.sum_pair (by decide), ansatzSlope_one, ansatzSlope_neg_one]
    push_cast
    ring_nf
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [ansatzSlope, natAbs_ne_one_of_not_mem hn.1 hn.2]

/-! ## The generator from the ansatz -/

/-- **Generator from the ansatz**, in the two-mode form assumed by T001-37 (`A = B = f 1 0`). -/
theorem genFunH_of_ansatz (g : ℤ → ℝ → ℝ) (f : ℕ → ℝ → ℝ) (hA : SmallVolumeAnsatz g f)
    (hf : ∀ k, DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hdom : SlopeDominated g) (φ : ℝ) :
    genFunH g φ = (f 1 0 : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) +
      (f 1 0 : ℂ) * Complex.exp (Complex.I * (-(φ : ℂ))) := by
  rw [genFunH_eq_tsum g (ansatzSlope f) φ (fun n => ansatz_hasDerivWithinAt hA n (hf _))
    hsum hdom, tsum_ansatzSlope]

/-- **Generator from the ansatz**, cosine form: `h(φ) = 2 f 1 0 cos φ`. -/
theorem genFunH_of_ansatz_cos (g : ℤ → ℝ → ℝ) (f : ℕ → ℝ → ℝ) (hA : SmallVolumeAnsatz g f)
    (hf : ∀ k, DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hdom : SlopeDominated g) (φ : ℝ) :
    genFunH g φ = 2 * (f 1 0 : ℂ) * (Real.cos φ : ℂ) := by
  rw [genFunH_of_ansatz g f hA hf hsum hdom φ, ← mul_add, exp_add_exp_neg]
  ring

/-! ## Regularity on the whole ray from the semigroup law -/

/-- **Right derivative at `0` propagates along the ray.** For `F` multiplicative on `[0, ∞)` with
`F 0 = 1` and right derivative `L` at `0`, `F` has derivative `F x * L` within `[0, ∞)` at every
`x ≥ 0`. -/
theorem hasDerivWithinAt_of_mul {F : ℝ → ℂ} {L : ℂ}
    (hmul : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → F (a + b) = F a * F b) (hF0 : F 0 = 1)
    (h0 : HasDerivWithinAt F L (Ici 0) 0) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt F (F x * L) (Ici 0) x := by
  -- right derivative at `x`
  have hright : HasDerivWithinAt F (F x * L) (Ici x) x := by
    have hG : HasDerivWithinAt (fun t => F (x + t)) (F x * L) (Ici 0) (x - x) := by
      rw [sub_self]
      exact (h0.const_mul (F x)).congr (fun t ht => hmul x t hx ht) (by simp [hF0])
    have hsub : HasDerivWithinAt (fun y : ℝ => y - x) 1 (Ici x) x :=
      ((hasDerivAt_id x).sub_const x).hasDerivWithinAt
    have hmaps : MapsTo (fun y : ℝ => y - x) (Ici x) (Ici 0) := by
      intro y hy; simp only [mem_Ici] at hy ⊢; linarith
    have := HasDerivWithinAt.scomp (h := fun y : ℝ => y - x) x hG hsub hmaps
    rw [one_smul] at this
    exact this.congr (fun y _ => by simp) (by simp)
  rcases hx.eq_or_lt with rfl | hxpos
  · simpa [hF0] using h0
  -- left derivative at `x > 0`
  have hne : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), F s ≠ 0 :=
    h0.continuousWithinAt.tendsto.eventually_ne (by rw [hF0]; exact one_ne_zero)
  have hH : HasDerivWithinAt (fun s => F (x - s)) (-(F x * L)) (Ici 0) 0 := by
    have hdiv := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (F x)).div h0
      (by rw [hF0]; exact one_ne_zero)
    have hval : (0 * F 0 - F x * L) / F 0 ^ 2 = -(F x * L) := by rw [hF0]; ring
    rw [hval] at hdiv
    refine hdiv.congr_of_eventuallyEq ?_ (by simp [hF0])
    have hlt : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), s < x := nhdsWithin_le_nhds (Iio_mem_nhds hxpos)
    filter_upwards [hne, hlt, self_mem_nhdsWithin] with s hs hsx hs0
    have hm := hmul (x - s) s (by linarith) hs0
    rw [sub_add_cancel] at hm
    show F (x - s) = F x / F s
    rw [hm, mul_div_cancel_right₀ _ hs]
  have hleft : HasDerivWithinAt F (F x * L) (Iic x) x := by
    have hneg : HasDerivWithinAt (fun y : ℝ => x - y) (-1) (Iic x) x := by
      simpa using ((hasDerivAt_id x).const_sub x).hasDerivWithinAt
    have hH' : HasDerivWithinAt (fun s => F (x - s)) (-(F x * L)) (Ici 0) (x - x) := by
      rw [sub_self]; exact hH
    have hmaps : MapsTo (fun y : ℝ => x - y) (Iic x) (Ici 0) := by
      intro y hy; simp only [mem_Ici, mem_Iic] at hy ⊢; linarith
    have := HasDerivWithinAt.scomp (h := fun y : ℝ => x - y) x hH' hneg hmaps
    rw [neg_smul, one_smul, neg_neg] at this
    exact this.congr (fun y _ => by simp) (by simp)
  exact (hleft.union hright).mono (fun y _ => le_total y x)

/-! ## Dropping the `Ω²` dependence at `n = 0` -/

/-- Weakened ansatz: the neutral sector is an arbitrary function `F0` of `Ω`, the charged sectors
keep `Ω ^ |n| * f |n| (Ω ^ 2)`. -/
def WeakAnsatz (g : ℤ → ℝ → ℝ) (F0 : ℝ → ℝ) (f : ℕ → ℝ → ℝ) : Prop :=
  (∀ Ω : ℝ, 0 ≤ Ω → g 0 Ω = F0 Ω) ∧
    ∀ n : ℤ, n ≠ 0 → ∀ Ω : ℝ, 0 ≤ Ω → g n Ω = Ω ^ n.natAbs * f n.natAbs (Ω ^ 2)

/-- Sector slopes under the weakened ansatz: `c` at `n = 0`, otherwise `ansatzSlope f n`. -/
noncomputable def weakSlope (c : ℝ) (f : ℕ → ℝ → ℝ) (n : ℤ) : ℝ :=
  if n = 0 then c else ansatzSlope f n

theorem weakAnsatz_hasDerivWithinAt {g : ℤ → ℝ → ℝ} {F0 : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {c : ℝ}
    (hA : WeakAnsatz g F0 f) (hc : HasDerivWithinAt F0 c (Ici 0) 0)
    (hf : ∀ k, k ≠ 0 → DifferentiableWithinAt ℝ (f k) (Ici 0) 0) (n : ℤ) :
    HasDerivWithinAt (g n) (weakSlope c f n) (Ici 0) 0 := by
  unfold weakSlope
  split_ifs with hn
  · subst hn
    exact hc.congr (fun x hx => hA.1 x hx) (hA.1 0 le_rfl)
  · have hk : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
    have h := (pow_mul_sq_hasDerivWithinAt n.natAbs (hf _ hk)).congr
      (fun x hx => hA.2 n hn x hx) (hA.2 n hn 0 le_rfl)
    have hval : (if n.natAbs = 1 then f n.natAbs 0 else 0) = ansatzSlope f n := by
      unfold ansatzSlope
      split_ifs with h1
      · rw [h1]
      · rfl
    rwa [hval] at h

theorem tsum_weakSlope (c : ℝ) (f : ℕ → ℝ → ℝ) (φ : ℝ) :
    ∑' n : ℤ, (weakSlope c f n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) =
      (c : ℂ) + 2 * (f 1 0 : ℂ) * (Real.cos φ : ℂ) := by
  rw [tsum_eq_sum (s := {0, 1, -1})]
  · rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have e0 : weakSlope c f 0 = c := by simp [weakSlope]
    have e1 : weakSlope c f 1 = f 1 0 := by simp [weakSlope, ansatzSlope]
    have e2 : weakSlope c f (-1) = f 1 0 := by simp [weakSlope, ansatzSlope]
    rw [e0, e1, e2, show (c : ℂ) + 2 * (f 1 0 : ℂ) * (Real.cos φ : ℂ) =
      c + f 1 0 * (2 * (Real.cos φ : ℂ)) by ring, ← exp_add_exp_neg]
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, mul_zero, zero_mul, Complex.exp_zero,
      mul_one, mul_neg, neg_mul]
    ring
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [weakSlope, hn.1, ansatzSlope, natAbs_ne_one_of_not_mem hn.2.1 hn.2.2]

/-- **Generator under the weakened ansatz:** `h(φ) = c + 2 f 1 0 cos φ`. -/
theorem genFunH_of_weakAnsatz (g : ℤ → ℝ → ℝ) (F0 : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (c : ℝ)
    (hA : WeakAnsatz g F0 f) (hc : HasDerivWithinAt F0 c (Ici 0) 0)
    (hf : ∀ k, k ≠ 0 → DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hdom : SlopeDominated g) (φ : ℝ) :
    genFunH g φ = (c : ℂ) + 2 * (f 1 0 : ℂ) * (Real.cos φ : ℂ) := by
  rw [genFunH_eq_tsum g (weakSlope c f) φ (weakAnsatz_hasDerivWithinAt hA hc hf) hsum hdom,
    tsum_weakSlope]

/-- **Classification under the weakened ansatz.** Convolution, absolute slice summability, the
weakened ansatz with `F0 0 = 1` and right derivative `c`, differentiability of the charged `f k`
at `0` and domination give `g n Ω = exp (c * Ω) * besselI n (2 * f 1 0 * Ω)` for `Ω ≥ 0`. -/
theorem sectors_of_weakAnsatz (g : ℤ → ℝ → ℝ) (F0 : ℝ → ℝ) (f : ℕ → ℝ → ℝ) (c : ℝ)
    (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hA : WeakAnsatz g F0 f) (hF0 : F0 0 = 1) (hc : HasDerivWithinAt F0 c (Ici 0) 0)
    (hf : ∀ k, k ≠ 0 → DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (hdom : SlopeDominated g) :
    ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = Real.exp (c * Ω) * besselI n (2 * f 1 0 * Ω) := by
  have hnorm : ∀ n : ℤ, g n 0 = if n = 0 then 1 else 0 := by
    intro n
    split_ifs with hn
    · subst hn; rw [hA.1 0 le_rfl, hF0]
    · rw [hA.2 n hn 0 le_rfl, zero_pow (Int.natAbs_ne_zero.mpr hn), zero_mul]
  have hd := weakAnsatz_hasDerivWithinAt hA hc hf
  have hG : ∀ (φ Ω : ℝ), 0 ≤ Ω →
      genFun g φ Ω = Complex.exp ((Ω : ℂ) * ((c : ℂ) + 2 * (f 1 0 : ℂ) * (Real.cos φ : ℂ))) := by
    intro φ Ω hΩ
    have h0 := hasDerivWithinAt_genFun g (weakSlope c f) φ hd hsum hdom
    rw [tsum_weakSlope] at h0
    have hreg : ∀ x : ℝ, 0 ≤ x →
        DifferentiableWithinAt ℝ (fun Ω : ℝ => genFun g φ Ω) (Ici 0) x := fun x hx =>
      (hasDerivWithinAt_of_mul (fun a b ha hb => genFun_add g hconv hsum φ ha hb)
        (genFun_zero g hnorm φ) h0 hx).differentiableWithinAt
    rw [genFun_exp_form g hconv hsum hnorm φ hreg hΩ,
      genFunH_of_weakAnsatz g F0 f c hA hc hf hsum hdom φ]
  intro n Ω hΩ
  -- rescale by `exp (-(c * Ω))`
  set g' : ℤ → ℝ → ℝ := fun k Ω => Real.exp (-(c * Ω)) * g k Ω with hg'
  have hs' : Summable fun k : ℤ => ‖g' k Ω‖ := by
    refine ((hsum Ω hΩ).mul_left (Real.exp (-(c * Ω)))).congr (fun k => ?_)
    simp [hg', norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : ∀ t : ℝ, genFun g' t Ω = (Real.exp ((2 * f 1 0 * Ω) * Real.cos t) : ℂ) := by
    intro t
    have h1 : genFun g' t Ω = (Real.exp (-(c * Ω)) : ℂ) * genFun g t Ω := by
      unfold genFun
      rw [← tsum_mul_left]
      congr 1
      funext k
      simp only [hg']
      push_cast
      ring
    rw [h1, hG t Ω hΩ]
    push_cast
    rw [← Complex.exp_add]
    congr 1
    ring
  have := sector_eq_besselI_of_genFun hs' hexp n
  simp only [hg'] at this
  rw [← this, ← mul_assoc, ← Real.exp_add]
  simp

/-- **Classification from the ansatz.** Subvolume convolution, absolute slice summability, the
ansatz with `f 0 0 = 1`, differentiability of each `f k` at `0` and domination give
`g n Ω = besselI n (2 * f 1 0 * Ω)` for every `n` and every `Ω ≥ 0`. -/
theorem sectors_eq_besselI_of_ansatz (g : ℤ → ℝ → ℝ) (f : ℕ → ℝ → ℝ)
    (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hA : SmallVolumeAnsatz g f) (hf0 : f 0 0 = 1)
    (hf : ∀ k, DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (hdom : SlopeDominated g) :
    ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = besselI n (2 * f 1 0 * Ω) := by
  have hW : WeakAnsatz g (fun Ω => f 0 (Ω ^ 2)) f :=
    ⟨fun Ω hΩ => by simpa using hA 0 Ω hΩ, fun n _ Ω hΩ => hA n Ω hΩ⟩
  intro n Ω hΩ
  have := sectors_of_weakAnsatz g (fun Ω => f 0 (Ω ^ 2)) f 0 hconv hsum hW (by simpa using hf0)
    (hasDerivWithinAt_sq_comp (hf 0)) (fun k _ => hf k) hdom n Ω hΩ
  simpa using this

/-! ### `diagModel` -/

theorem diagModel_weakAnsatz (c : ℝ) :
    WeakAnsatz (diagModel c) (fun Ω => Real.exp (c * Ω)) (fun _ _ => 0) :=
  ⟨fun Ω _ => by simp [diagModel], fun n hn Ω _ => by simp [diagModel, hn]⟩

theorem diagModel_slopeDominated (c : ℝ) : SlopeDominated (diagModel c) := by
  refine ⟨1 / (|c| + 1), by positivity, fun n => if n = 0 then 2 * |c| else 0,
    (hasSum_ite_eq (0 : ℤ) (2 * |c|)).summable, fun n Ω hΩ hΩδ => ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp only [diagModel, mul_zero, Real.exp_zero]
    have hcΩ : |c * Ω| ≤ 1 := by
      rw [abs_mul, abs_of_pos hΩ]
      have h1 : Ω * (|c| + 1) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hΩδ; linarith
      nlinarith [abs_nonneg c]
    calc |Real.exp (c * Ω) - 1| ≤ 2 * |c * Ω| := Real.abs_exp_sub_one_le hcΩ
      _ = 2 * |c| * Ω := by rw [abs_mul, abs_of_pos hΩ]; ring
  · simp [diagModel, hn]

theorem diagModel_hasDerivWithinAt (c : ℝ) :
    HasDerivWithinAt (fun Ω : ℝ => Real.exp (c * Ω)) c (Ici 0) 0 := by
  have := ((hasDerivAt_id (0 : ℝ)).const_mul c).exp.hasDerivWithinAt (s := Ici 0)
  simpa using this

/-- With the `Ω²` dependence dropped at `n = 0`, the generator acquires the constant `c`:
`genFunH (diagModel c) φ = c`. -/
theorem diagModel_genFunH (c φ : ℝ) : genFunH (diagModel c) φ = c := by
  rw [genFunH_of_weakAnsatz (diagModel c) _ (fun _ _ => 0) c (diagModel_weakAnsatz c)
    (diagModel_hasDerivWithinAt c) (fun k _ => differentiableWithinAt_const 0)
    (fun Ω _ => diagModel_slice_summable c Ω) (diagModel_slopeDominated c) φ]
  simp

/-- `diagModel c` is the `f 1 0 = 0` member of the enlarged family of `sectors_of_weakAnsatz`. -/
theorem diagModel_eq_exp_mul_besselI (c : ℝ) (n : ℤ) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    diagModel c n Ω = Real.exp (c * Ω) * besselI n 0 := by
  have := sectors_of_weakAnsatz (diagModel c) _ (fun _ _ => 0) c (diagModel_convolution c)
    (fun Ω _ => diagModel_slice_summable c Ω) (diagModel_weakAnsatz c) (by simp)
    (diagModel_hasDerivWithinAt c) (fun k _ => differentiableWithinAt_const 0)
    (diagModel_slopeDominated c) n Ω hΩ
  simpa using this

/-- For `c ≠ 0`, `diagModel c` satisfies the original ansatz for no `f` with `f 0` differentiable
within `[0, ∞)` at `0`. -/
theorem diagModel_not_ansatz {c : ℝ} (hc : c ≠ 0) (f : ℕ → ℝ → ℝ)
    (hA : SmallVolumeAnsatz (diagModel c) f) :
    ¬ DifferentiableWithinAt ℝ (f 0) (Ici 0) 0 := by
  intro hf
  have h1 := ansatz_hasDerivWithinAt hA 0 (by simpa using hf)
  rw [ansatzSlope_zero] at h1
  have h2 : HasDerivWithinAt (diagModel c 0) c (Ici 0) 0 :=
    (diagModel_hasDerivWithinAt c).congr (fun x _ => by simp [diagModel]) (by simp [diagModel])
  exact hc ((uniqueDiffWithinAt_Ici 0).eq_deriv _ h2 h1)

/-! ## Domination cannot be dropped -/

/-- Spike sectors: `spike 0 = 1`, and for `n ≠ 0`, `spike n Ω = 1` at `Ω = 1/|n|`, else `0`. -/
noncomputable def spike (n : ℤ) (Ω : ℝ) : ℝ :=
  if n = 0 then 1 else if Ω = ((n.natAbs : ℝ))⁻¹ then 1 else 0

/-- Ansatz functions for `spike`: `spikeF 0 = 1`, and `spikeF k t = k ^ k` at `t = 1/k²`, else `0`. -/
noncomputable def spikeF (k : ℕ) (t : ℝ) : ℝ :=
  if k = 0 then 1 else if t = ((k : ℝ) ^ 2)⁻¹ then (k : ℝ) ^ k else 0

theorem spike_ansatz : SmallVolumeAnsatz spike spikeF := by
  intro n Ω hΩ
  by_cases hn : n = 0
  · subst hn; simp [spike, spikeF]
  have hk : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
  have hkpos : (0 : ℝ) < n.natAbs := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hiff : Ω ^ 2 = ((n.natAbs : ℝ) ^ 2)⁻¹ ↔ Ω = ((n.natAbs : ℝ))⁻¹ := by
    rw [← inv_pow]
    exact sq_eq_sq₀ hΩ (inv_nonneg.mpr hkpos.le)
  by_cases hΩk : Ω = ((n.natAbs : ℝ))⁻¹
  · have h2 : Ω ^ 2 = ((n.natAbs : ℝ) ^ 2)⁻¹ := hiff.mpr hΩk
    have c1 : (Ω = ((n.natAbs : ℝ))⁻¹) = True := eq_true hΩk
    have c2 : (Ω ^ 2 = ((n.natAbs : ℝ) ^ 2)⁻¹) = True := eq_true h2
    simp only [spike, spikeF, hn, hk, c1, c2, ↓reduceIte]
    rw [hΩk, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hkpos.ne')]
  · have h2 : ¬ Ω ^ 2 = ((n.natAbs : ℝ) ^ 2)⁻¹ := fun h => hΩk (hiff.mp h)
    simp only [spike, spikeF, hn, hk, hΩk, h2, ↓reduceIte, mul_zero]

theorem spikeF_differentiableWithinAt (k : ℕ) :
    DifferentiableWithinAt ℝ (spikeF k) (Ici 0) 0 := by
  by_cases hk : k = 0
  · subst hk
    have h1 : spikeF 0 = fun _ => 1 := by funext t; simp [spikeF]
    rw [h1]
    exact differentiableWithinAt_const 1
  · have hkpos : (0 : ℝ) < ((k : ℝ) ^ 2)⁻¹ := by positivity
    have heq : spikeF k =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hkpos] with t ht
      simp [spikeF, hk, (ne_of_lt (mem_Iio.mp ht))]
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq).differentiableAt
      |>.differentiableWithinAt

theorem spike_summable (Ω : ℝ) : Summable fun n : ℤ => ‖spike n Ω‖ := by
  set N : ℕ := ⌈Ω⁻¹⌉₊
  apply summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N)
  intro n hn
  by_contra hne
  have hsp : spike n Ω ≠ 0 := fun h => hne (by simp [h])
  by_cases hn0 : n = 0
  · subst hn0; simp at hn
  · have hΩ : Ω = ((n.natAbs : ℝ))⁻¹ := by
      by_contra h; exact hsp (by simp only [spike, hn0, h, ↓reduceIte])
    have hle : (n.natAbs : ℝ) ≤ N := by
      have h1 : (n.natAbs : ℝ) = Ω⁻¹ := by rw [hΩ, inv_inv]
      rw [h1]; exact Nat.le_ceil _
    have hle' : n.natAbs ≤ N := by exact_mod_cast hle
    apply hn
    rw [Finset.mem_Icc]
    omega

theorem spike_of_ne_zero {n : ℤ} (hn : n ≠ 0) (Ω : ℝ) :
    spike n Ω = if Ω = ((n.natAbs : ℝ))⁻¹ then 1 else 0 := by
  simp only [spike, hn, ↓reduceIte]

theorem spike_slope (m : ℕ) :
    slope (fun Ω => genFun spike 0 Ω) 0 (((m + 1 : ℕ) : ℝ))⁻¹ =
      ((2 * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
  set Ω : ℝ := (((m + 1 : ℕ) : ℝ))⁻¹ with hΩ
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hG0 : genFun spike 0 0 = 1 := by
    apply genFun_zero
    intro n
    by_cases hn : n = 0
    · simp [spike, hn]
    · have hk : (0 : ℝ) < n.natAbs := by
        exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
      simp only [spike_of_ne_zero hn, (inv_pos.mpr hk).ne, ↓reduceIte, hn]
  have hGΩ : genFun spike 0 Ω = 3 := by
    unfold genFun
    have hm : ((m + 1 : ℕ) : ℤ) ≠ 0 := by positivity
    rw [tsum_eq_sum (s := {0, ((m + 1 : ℕ) : ℤ), -((m + 1 : ℕ) : ℤ)})]
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
      have e0 : spike 0 Ω = 1 := by simp [spike]
      have e1 : spike ((m + 1 : ℕ) : ℤ) Ω = 1 := by
        rw [spike_of_ne_zero hm, Int.natAbs_natCast]; simp [hΩ]
      have e2 : spike (-((m + 1 : ℕ) : ℤ)) Ω = 1 := by
        rw [spike_of_ne_zero (neg_ne_zero.mpr hm), Int.natAbs_neg, Int.natAbs_natCast]; simp [hΩ]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, e0, e1, e2]
      norm_num
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hn0 : n ≠ 0 := hn.1
      have hk : n.natAbs ≠ m + 1 := by omega
      have hne : Ω ≠ ((n.natAbs : ℝ))⁻¹ := by
        rw [hΩ]
        intro h
        have := inv_injective h
        exact hk (by exact_mod_cast this.symm)
      simp only [spike_of_ne_zero hn0, hne, ↓reduceIte, Complex.ofReal_zero, zero_mul]
  rw [slope_def_module, hGΩ, hG0, sub_zero, hΩ, inv_inv, Complex.real_smul]
  push_cast
  ring

/-- Every spike sector has right derivative `0` at `Ω = 0`. -/
theorem spike_hasDerivWithinAt (n : ℤ) : HasDerivWithinAt (spike n) 0 (Ici 0) 0 := by
  have h := ansatz_hasDerivWithinAt spike_ansatz n (spikeF_differentiableWithinAt _)
  have h0 : ansatzSlope spikeF n = 0 := by
    unfold ansatzSlope
    split_ifs
    · simp [spikeF]
    · rfl
  rwa [h0] at h

/-- **Domination cannot be dropped.** The spike sectors satisfy the ansatz with every `spikeF k`
differentiable within `[0, ∞)` at `0` and absolutely summable slices, yet `Ω ↦ G(0, Ω)` is not
differentiable within `[0, ∞)` at `0`. -/
theorem spike_not_differentiableWithinAt :
    ¬ DifferentiableWithinAt ℝ (fun Ω => genFun spike 0 Ω) (Ici 0) 0 := by
  intro hdiff
  have h := hasDerivWithinAt_Ioi_iff_Ici.mpr hdiff.hasDerivWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at h
  have hseq : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun m => ?_)⟩
    · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [one_div] using this
    · simp only [mem_Ioi]; positivity
  have hlim := (tendsto_norm.comp (h.comp hseq))
  have hup : ∀ᶠ m : ℕ in atTop,
      ‖derivWithin (fun Ω => genFun spike 0 Ω) (Ici 0) 0‖ + 1 < 2 * ((m + 1 : ℕ) : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_gt
      ((‖derivWithin (fun Ω => genFun spike 0 Ω) (Ici 0) 0‖ + 1) / 2)
    filter_upwards [eventually_ge_atTop M] with m hm
    have : (M : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    linarith
  have hbd := hlim.eventually (gt_mem_nhds (lt_add_one
    ‖derivWithin (fun Ω => genFun spike 0 Ω) (Ici 0) 0‖))
  obtain ⟨m, hm1, hm2⟩ := (hup.and hbd).exists
  simp only [Function.comp_apply, spike_slope, Complex.norm_real, Real.norm_eq_abs] at hm2
  rw [abs_of_pos (by positivity)] at hm2
  linarith

/-! ## Provenance -/

/-- Provenance: the generator `h(φ) = 2 f 1 0 cos φ` from `eq:Ansatz0` (`Ai:2022htq#EQ-02`). -/
def t001_55_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.SmallVolume.genFunH_of_ansatz_cos"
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
    reasoningEffort := .unknown
  }

/-- Provenance: the analytic subvolume ansatz `Ai:2024cnp#ASSUMP-06` encoded as
`SmallVolumeAnsatz` in the classification theorem. -/
def t001_55_ansatz_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#ASSUMP-06"
  leanDecl := "LeanHEP.Topics.StrongCP.SmallVolume.sectors_eq_besselI_of_ansatz"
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
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.SmallVolume
