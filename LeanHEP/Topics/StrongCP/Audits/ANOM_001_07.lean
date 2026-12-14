/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_15

/-!
# ANOM-001-07 · Phase derivative at fixed microscopic angle

The inclusive radius M corresponds to the strict cutoff N = M + 1 in
Ai:2022htq, CP_proceedings_arxiv.tex L120–128 and L150–160.
See topics/001-strong-cp-garbrecht-tamarit/notes/ANOM-001-07.md.

For b n x = I_n(x) / I_0(x), besselDerivWeight b is I'_n(x) / I_0(x).
The phase derivative contributes the term with n / x. The recurrence and
fixed-index asymptotics are explicit hypotheses. This file does not
formalize the special functions or the Wirtinger derivative.
-/
open LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.SubleadingRootOfUnity
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open Filter Topology
namespace LeanHEP.Topics.StrongCP.Audits.ANOM_001_07

noncomputable section

def mixed (b : ℤ → ℝ → ℂ) (c k : ℂ) (θ : ℝ) (M : ℕ) (x : ℝ) : ℂ :=
  (c - k) * derivativeRatio (besselDerivWeight b) b θ M x + k * shiftedPhaseRatio b θ M x

/-- Finite sum with the phase derivative included. -/
def insertion (b : ℤ → ℝ → ℂ) (c k : ℂ) (θ : ℝ) (M : ℕ) (x : ℝ) : ℂ :=
  (∑ n ∈ PhaseFactorizedSectorModel.sectorWindow M,
    phaseExp θ ^ n * (c * besselDerivWeight b n x - k * ((n : ℂ) * b n x / (x : ℂ)))) /
    phaseWeightedDen b θ M x

variable {b : ℤ → ℝ → ℂ}

theorem insertion_eq (c k : ℂ) (θ : ℝ) (M : ℕ) (x : ℝ)
    (hrec : ∀ n : ℤ, (n : ℂ) * b n x / (x : ℂ) = besselDerivWeight b n x - b (n + 1) x) :
    insertion b c k θ M x = mixed b c k θ M x := by
  have hn : (∑ n ∈ PhaseFactorizedSectorModel.sectorWindow M,
      phaseExp θ ^ n * (c * besselDerivWeight b n x - k * ((n : ℂ) * b n x / (x : ℂ)))) =
      (c - k) * derivativeNum (besselDerivWeight b) θ M x + k * shiftedNum b (phaseExp θ) M x := by
    unfold derivativeNum shiftedNum
    change _ = _ + k * ∑ n ∈ PhaseFactorizedSectorModel.sectorWindow M,
      phaseExp θ ^ n * b (n + 1) x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [hrec n]
    ring
  unfold insertion mixed derivativeRatio shiftedPhaseRatio shiftedRatio
  rw [hn, add_div, mul_div_assoc, mul_div_assoc]
  rfl

theorem regular (hb : SubleadingSectorAsymptotic b) (c k : ℂ) {θ : ℝ} {M : ℕ}
    (hne : PhaseFactorizedSectorModel.phaseWindowSum θ M ≠ 0) :
    Tendsto (mixed b c k θ M) atTop (𝓝 c) := by
  have ha := derivativeRatio_tendsto_one (besselDerivWeight_asymptotic hb) hb θ M
  have hs := shiftedPhaseRatio_tendsto_one_of_ne_zero hb hne
  have ht := (ha.const_mul (c - k)).add (hs.const_mul k)
  rw [show (c - k) * 1 + k * 1 = c by ring] at ht
  exact ht

theorem exceptional (hb : SubleadingSectorAsymptotic b) (c k : ℂ) {θ : ℝ} {M : ℕ}
    (hzero : PhaseFactorizedSectorModel.phaseWindowSum θ M = 0) :
    Tendsto (mixed b c k θ M) atTop (𝓝 (c - 2 * Complex.I * k * (Real.tan (θ / 2) : ℂ))) := by
  have ha := derivativeRatio_tendsto_one (besselDerivWeight_asymptotic hb) hb θ M
  have hs := shiftedPhaseRatio_tendsto_of_eq_zero hb hzero
  have ht := (ha.const_mul (c - k)).add (hs.const_mul k)
  rw [show (c - k) * 1 + k * (1 - 2 * Complex.I * (Real.tan (θ / 2) : ℂ)) =
    c - 2 * Complex.I * k * (Real.tan (θ / 2) : ℂ) by ring] at ht
  exact ht

theorem no_outer (hb : SubleadingSectorAsymptotic b) (c k : ℂ) (hk : k ≠ 0)
    (p : ℤ) {q : ℕ} (hodd : Odd q) (hq3 : 3 ≤ q) (hcop : Int.gcd p q = 1) :
    ¬ ∃ L : ℂ, IteratedLimit (mixed b c k (2 * Real.pi * (p : ℝ) / (q : ℝ)))
      atTop atTop L := by
  let θ := 2 * Real.pi * (p : ℝ) / (q : ℝ)
  rintro ⟨L, g, hg, hL⟩
  apply shiftedPhaseRatio_no_iteratedLimit_of_odd_rat hb p hodd hq3 hcop
  refine ⟨(L - (c - k) * 1) / k, fun n => (g n - (c - k) * 1) / k, ?_, (hL.sub_const _).div_const _⟩
  filter_upwards [hg] with M hM
  have ha := derivativeRatio_tendsto_one (besselDerivWeight_asymptotic hb) hb θ M
  have h := (hM.sub (ha.const_mul (c - k))).div_const k
  refine h.congr' (Eventually.of_forall fun x => ?_)
  change (mixed b c k θ M x - (c - k) * derivativeRatio (besselDerivWeight b) b θ M x) / k =
    shiftedPhaseRatio b θ M x
  rw [mixed, add_sub_cancel_left, mul_div_cancel_left₀ _ hk]

/-- No reliance on a quotient at x = 0. Only the positive tail needs recurrence. -/
theorem insertion_no_outer (hb : SubleadingSectorAsymptotic b)
    (hrec : ∀ x : ℝ, 0 < x → ∀ n : ℤ,
      (n : ℂ) * b n x / (x : ℂ) = besselDerivWeight b n x - b (n + 1) x)
    (c k : ℂ) (hk : k ≠ 0) (p : ℤ) {q : ℕ} (hodd : Odd q) (hq3 : 3 ≤ q)
    (hcop : Int.gcd p q = 1) :
    ¬ ∃ L : ℂ, IteratedLimit (insertion b c k (2 * Real.pi * (p : ℝ) / (q : ℝ)))
      atTop atTop L := by
  rintro ⟨L, g, hg, hL⟩
  apply no_outer hb c k hk p hodd hq3 hcop
  refine ⟨L, g, ?_, hL⟩
  filter_upwards [hg] with M hM
  apply hM.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact insertion_eq c k _ M x (hrec x hx)

end

end LeanHEP.Topics.StrongCP.Audits.ANOM_001_07
