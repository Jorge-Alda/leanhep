/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_27
import LeanHEP.Topics.StrongCP.Extensions.T001_93

/-!
# Bessel Sector Sum vs Fixed-Flux Sectors: Mean Density, Second Moments, and Subvolume Fluctuations (`T001-201`)

Tests `Ai:2024cnp` (`arXiv:2404.16026v2`, `cpconservation.tex` L1084–1086, L1093, L1095, L1097,
L1101–1102: `#EQ-96`, `#EQ-97`, `#CLAIM-125`, `#CLAIM-127`, `#CLAIM-128`, `#CLAIM-130`,
`#ASSUMP-74`, `#LIMIT-47`) in the dilute-gas Bessel sector model
`Z(Ω, θbar) = ∑' k : ℤ, (-1)^(N_f * k) * exp(i * k * θbar) * I_k(2 κ Ω)` versus a fixed-charge
sector `Δn = q`, reusing `LeanHEP.Topics.StrongCP.AnalyticInsertion.besselI`,
`R001_42.besselI_series`, `R001_42.besselI_add`, `R001_42.besselI_summable`, and `T001_93`'s positivity, generating-function,
and Bessel-ratio bounds while keeping continuum 4D Yang-Mills boundary-field derivations separate.

## Summary of Formalized Results

1. **Grand-summed Bessel sector model (`#EQ-96`, `#CLAIM-125`, `#CLAIM-127`, `#ASSUMP-74`):**
   - For all `N_f : ℕ` and `κ, Ω, θbar : ℝ`, proves absolute summability of the zeroth, first,
     and second `k`-weighted Bessel sector sums (`summable_besselWeights`) and evaluates them in
     closed form purely from `besselI_series` and the integer Bessel recurrence
     `k * I_k(x) = (x / 2) * (I_{k-1}(x) - I_{k+1}(x))` (`besselI_mul_order`):
     * `besselZ N_f κ Ω θbar = (Real.exp (2 * κ * Ω * (-1)^N_f * Real.cos θbar) : ℂ)` (nonzero
       positive-real exponential, `besselZ_eq`, `besselZ_ne_zero`),
     * `besselM1 N_f κ Ω θbar = i * (2 κ Ω (-1)^N_f sin θbar) * besselZ N_f κ Ω θbar` (`besselM1_eq`),
     * `besselM2 N_f κ Ω θbar = (2 κ Ω (-1)^N_f cos θbar - (2 κ Ω)² sin² θbar) * besselZ N_f κ Ω θbar`
       (`besselM2_eq`).
   - For `Ω ≠ 0`, proves exact normalized moments:
     * **Mean density (`#EQ-96`):** `besselMeanDensity N_f κ Ω θbar = 2 i (-1)^N_f κ sin θbar`,
       which is `2π`-periodic in `θbar`, has identically zero real part (purely imaginary for all
       real `κ, θbar`, `Ω ≠ 0`), and vanishes iff `κ = 0 ∨ sin θbar = 0` (`besselMeanDensity_eq`).
     * **Full-volume raw vs connected second moments per volume:**
       `besselRawSecondMomentPerVol N_f κ Ω θbar = 2 (-1)^N_f κ cos θbar - 4 κ² Ω sin² θbar`
       (real; tending to `-∞` as `Ω → +∞` whenever `κ ≠ 0 ∧ sin θbar ≠ 0`, with exact sign-change
       threshold `Ω_* = (-1)^N_f cos θbar / (2 κ sin² θbar) > 0` when `κ * (-1)^N_f * cos θbar > 0`
       and `sin θbar ≠ 0`), while `besselConnectedSecondMomentPerVol N_f κ Ω θbar = 2 (-1)^N_f κ cos θbar`
       is independent of `Ω`, and both real values are strictly negative for `Ω > 0` whenever
       `κ * (-1)^N_f * cos θbar < 0` (`besselSecondMoments_eq`, `besselRawSecondMoment_sign_and_limit`).
   - **Imaginary-angle (`θbar = -i μ`, `N_f = 0`) real-weight Skellam contrast:**
     For `κ, μ : ℝ` and `Ω ≠ 0`, proves `skellamZ κ Ω μ = exp(2 κ Ω cosh μ)`, real mean density
     `skellamMeanDensity κ Ω μ = 2 κ sinh μ`, connected second moment per volume `2 κ cosh μ`
     (strictly positive for `κ > 0`), and raw second moment per volume
     `2 κ cosh μ + 4 κ² Ω sinh² μ` (strictly positive for `κ > 0, Ω > 0`) (`skellam_moments_eq`).

2. **Fixed-charge sector (`Δn = q`) vs Bessel sector sum (`#EQ-96`, `#EQ-97`, `#CLAIM-125`,
   `#CLAIM-127`, `#CLAIM-128`, `#CLAIM-130`, `#LIMIT-47`):**
   - For any real fixed flux `q : ℝ` and `Ω : ℝ`, defines `fixedMeanDensity q Ω := q / Ω`,
     `fixedRawSecondMomentPerVol q Ω := q² / Ω`, and
     `fixedConnectedSecondMomentPerVol q Ω := (q² - q²) / Ω`:
     * `fixedConnectedSecondMomentPerVol q Ω = 0` identically for all `Ω : ℝ` (`#EQ-97`), while
       for `Ω > 0`, `fixedRawSecondMomentPerVol q Ω = (fixedMeanDensity q Ω)² * Ω ≥ 0`, vanishing
       iff `q = 0` (`#LIMIT-47`, `#CLAIM-130`), and for fixed `q : ℝ`, both `fixedMeanDensity q Ω → 0`
       and `fixedRawSecondMomentPerVol q Ω → 0` as `Ω → +∞` (`fixedSector_moments`).
     * For `Ω ≠ 0`, the complex mean densities agree
       (`besselMeanDensity N_f κ Ω θbar = (fixedMeanDensity q Ω : ℂ)`) iff BOTH vanish
       (`q = 0 ∧ (κ = 0 ∨ sin θbar = 0)`), and `fixedMeanDensity _ Ω` is injective in `q`
       (`bessel_vs_fixed_sector_comparison`).

3. **Subvolume fluctuations inside a fixed total-charge sector (`#CLAIM-128`, `#CLAIM-130`, `#EQ-97`):**
   - For `κ, Ω₁, Ω₂ : ℝ` and `q, k₁ : ℤ`, defines the conditional subvolume weight
     `subvolProb κ Ω₁ Ω₂ q k₁ := I_{k₁}(2 κ Ω₁) * I_{q - k₁}(2 κ Ω₂) / I_q(2 κ (Ω₁ + Ω₂))`.
   - Proves exact cancellation of `(-1)^(N_f * q) * exp(i q θbar)` in the grand-summed conditional
     ratio for all `N_f : ℕ`, `κ, Ω₁, Ω₂, θbar : ℝ`, `q, k₁ : ℤ` (`subvolWeight_phase_cancel`;
     collapsing to `0 = 0` via totalized division when `I_q(2 κ (Ω₁ + Ω₂)) = 0`, i.e., `q ≠ 0`
     and `κ * (Ω₁ + Ω₂) = 0`, with nonzero denominator `I_q > 0` for `κ, Ω₁, Ω₂ > 0`), and for
     `κ, Ω₁, Ω₂ > 0` proves strict positivity `0 < subvolProb` and normalization
     `∑' k₁, subvolProb = 1` (`subvolProb_pos_and_sum_one`).
   - For `κ, Ω₁, Ω₂ > 0` and all `q : ℤ`, proves exact finite-volume conditional mean
     `subvolMean = (Ω₁ / (Ω₁ + Ω₂)) * q` (`subvolMean_eq`), exact raw second moment, variance,
     variance per subvolume
     `subvolVariancePerVol κ Ω₁ Ω₂ q = 2 κ * (Ω₂ / (Ω₁ + Ω₂)) * ((I_{q-1}(2κ(Ω₁+Ω₂)) + I_{q+1}(2κ(Ω₁+Ω₂))) / (2 I_q(2κ(Ω₁+Ω₂))))`,
     and universal strict positivity `0 < subvolVariancePerVol` (`subvolSecondMoment_and_variance_eq`),
     together with the `q = 0` specialization
     `2 κ * (Ω₂ / (Ω₁ + Ω₂)) * (I₁(2κ(Ω₁+Ω₂)) / I₀(2κ(Ω₁+Ω₂))) > 0`
     (`subvol_zero_charge`).
   - Proves three exact limits:
     * **Full-volume limit (`Ω₂ → 0⁺`, `Ω₁ = Ω - Ω₂` at fixed `κ, Ω > 0, q : ℤ`):**
       `subvolMean → q` and `subvolVariance → 0` (`tendsto_subvol_full_volume`).
     * **Infinite-bath limit (`Ω₂ → +∞` at fixed `κ, Ω₁ > 0, q : ℤ`):**
       `subvolMean → 0` and `subvolVariancePerVol → 2 κ` (`tendsto_subvol_infinite_bath`).
     * **Fixed-ratio thermodynamic limit (`Ω₁ = f Ω, Ω₂ = (1 - f) Ω`, `f ∈ (0, 1)`, fixed `κ > 0,
       q : ℤ`, `Ω → +∞`):** `subvolVariancePerVol → 2 κ (1 - f)` (`tendsto_subvol_fixed_ratio`).

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L1084-L1086,L1093,L1095,L1097,L1101-L1102`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_201

noncomputable section

open Real Filter Topology Set
open scoped Real
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open LeanHEP.Topics.StrongCP.Audits.R001_42
open LeanHEP.Topics.StrongCP.Extensions.T001_93

/-! ============================================================================
## Section 1: Bessel Recurrence, Summability, and Grand-Summed Model (`#EQ-96`)
============================================================================ -/

/-- Division-free integer Bessel recurrence valid for ALL `k : ℤ` and ALL `x : ℝ` (including `x ≤ 0`):
`k * I_k(x) = (x / 2) * (I_{k-1}(x) - I_{k+1}(x))`. -/
lemma besselI_mul_order (k : ℤ) (x : ℝ) :
    (k : ℝ) * besselI k x = (x / 2) * (besselI (k - 1) x - besselI (k + 1) x) := by
  have h := coeff_recurrence k x
  unfold besselI
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  linarith

/-- Absolute summability of `k * I_k(x)` over `k : ℤ` for every `x : ℝ`, proved directly from
`besselI_summable` and `besselI_mul_order`. -/
lemma besselI_mul_order_summable (x : ℝ) :
    Summable (fun k : ℤ => ‖(k : ℝ) * besselI k x‖) := by
  have hsub : Summable (fun k : ℤ => ‖besselI (k - 1) x‖) :=
    (besselI_summable x).comp_injective fun a b h => by omega
  have hadd : Summable (fun k : ℤ => ‖besselI (k + 1) x‖) :=
    (besselI_summable x).comp_injective fun a b h => by omega
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((hsub.add hadd).mul_left |x / 2|)
  rw [besselI_mul_order k x, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)

/-- Absolute summability of `k² * I_k(x)` over `k : ℤ` for every `x : ℝ`. -/
lemma besselI_sq_mul_order_summable (x : ℝ) :
    Summable (fun k : ℤ => ‖(k : ℝ) ^ 2 * besselI k x‖) := by
  have h1m : Summable (fun k : ℤ => ‖((k - 1 : ℤ) : ℝ) * besselI (k - 1) x‖) :=
    (besselI_mul_order_summable x).comp_injective fun a b h => by omega
  have h1p : Summable (fun k : ℤ => ‖((k + 1 : ℤ) : ℝ) * besselI (k + 1) x‖) :=
    (besselI_mul_order_summable x).comp_injective fun a b h => by omega
  have h0m : Summable (fun k : ℤ => ‖besselI (k - 1) x‖) :=
    (besselI_summable x).comp_injective fun a b h => by omega
  have h0p : Summable (fun k : ℤ => ‖besselI (k + 1) x‖) :=
    (besselI_summable x).comp_injective fun a b h => by omega
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((((h1m.add h0m).add h1p).add h0p).mul_left |x / 2|)
  have hid : (k : ℝ) ^ 2 * besselI k x =
      (x / 2) * ((((k - 1 : ℤ) : ℝ) * besselI (k - 1) x + besselI (k - 1) x) -
        (((k + 1 : ℤ) : ℝ) * besselI (k + 1) x - besselI (k + 1) x)) := by
    have hk := besselI_mul_order k x
    push_cast
    linear_combination (k : ℝ) * hk
  rw [hid, norm_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have htri1 := norm_sub_le
    (((k - 1 : ℤ) : ℝ) * besselI (k - 1) x + besselI (k - 1) x)
    (((k + 1 : ℤ) : ℝ) * besselI (k + 1) x - besselI (k + 1) x)
  have htri2 := norm_add_le (((k - 1 : ℤ) : ℝ) * besselI (k - 1) x) (besselI (k - 1) x)
  have htri3 := norm_sub_le (((k + 1 : ℤ) : ℝ) * besselI (k + 1) x) (besselI (k + 1) x)
  linarith

/-- Cosine shift by `N_f * π`: `cos (θ + N_f * π) = (-1)^N_f * cos θ`. -/
lemma cos_add_nat_mul_pi (θ : ℝ) (N_f : ℕ) :
    Real.cos (θ + (N_f : ℝ) * Real.pi) = (-1 : ℝ) ^ N_f * Real.cos θ := by
  induction N_f with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.cos_add_pi, ih, pow_succ]
    ring

/-- Sine shift by `N_f * π`: `sin (θ + N_f * π) = (-1)^N_f * sin θ`. -/
lemma sin_add_nat_mul_pi (θ : ℝ) (N_f : ℕ) :
    Real.sin (θ + (N_f : ℝ) * Real.pi) = (-1 : ℝ) ^ N_f * Real.sin θ := by
  induction N_f with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.sin_add_pi, ih, pow_succ]
    ring

/-- Phase weight identity: `(-1)^(N_f * k) * exp(i k θ) = exp(i k (θ + N_f π))`. -/
lemma neg_one_zpow_mul_exp (N_f : ℕ) (θ : ℝ) (k : ℤ) :
    (-1 : ℂ) ^ ((N_f : ℤ) * k) * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * ((θ + (N_f : ℝ) * Real.pi : ℝ) : ℂ)) := by
  have hexp : Complex.exp (Complex.I * (k : ℂ) * ((θ + (N_f : ℝ) * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) *
        Complex.exp ((((N_f : ℤ) * k : ℤ) : ℂ) * (Real.pi * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, Complex.exp_intCast_mul, Complex.exp_pi_mul_I, mul_comm]

/-- Sector weight `(-1)^(N_f * k) * exp(i k θbar) * I_k(2 κ Ω)` in the dilute-gas Bessel model. -/
def besselWeight (N_f : ℕ) (κ Ω θbar : ℝ) (k : ℤ) : ℂ :=
  (-1 : ℂ) ^ ((N_f : ℤ) * k) * Complex.exp (Complex.I * (k : ℂ) * (θbar : ℂ)) *
    (besselI k (2 * κ * Ω) : ℂ)

/-- Grand-summed Bessel partition function `Z(Ω, θbar) = ∑' k : ℤ, besselWeight N_f κ Ω θbar k`. -/
def besselZ (N_f : ℕ) (κ Ω θbar : ℝ) : ℂ :=
  ∑' k : ℤ, besselWeight N_f κ Ω θbar k

/-- First unnormalized moment `M₁ = ∑' k : ℤ, k * besselWeight N_f κ Ω θbar k`. -/
def besselM1 (N_f : ℕ) (κ Ω θbar : ℝ) : ℂ :=
  ∑' k : ℤ, (k : ℂ) * besselWeight N_f κ Ω θbar k

/-- Second unnormalized moment `M₂ = ∑' k : ℤ, k² * besselWeight N_f κ Ω θbar k`. -/
def besselM2 (N_f : ℕ) (κ Ω θbar : ℝ) : ℂ :=
  ∑' k : ℤ, (k : ℂ) ^ 2 * besselWeight N_f κ Ω θbar k

/-- Mean topological charge density `⟨Δn⟩ / Ω = (M₁ / Z) / Ω` in the Bessel sector sum. -/
def besselMeanDensity (N_f : ℕ) (κ Ω θbar : ℝ) : ℂ :=
  (besselM1 N_f κ Ω θbar / besselZ N_f κ Ω θbar) / (Ω : ℂ)

/-- Full-volume raw second moment per unit volume `⟨(Δn)²⟩ / Ω = (M₂ / Z) / Ω`. -/
def besselRawSecondMomentPerVol (N_f : ℕ) (κ Ω θbar : ℝ) : ℂ :=
  (besselM2 N_f κ Ω θbar / besselZ N_f κ Ω θbar) / (Ω : ℂ)

/-- Full-volume connected second moment per unit volume `(⟨(Δn)²⟩ - ⟨Δn⟩²) / Ω`. -/
def besselConnectedSecondMomentPerVol (N_f : ℕ) (κ Ω θbar : ℝ) : ℂ :=
  (besselM2 N_f κ Ω θbar / besselZ N_f κ Ω θbar -
    (besselM1 N_f κ Ω θbar / besselZ N_f κ Ω θbar) ^ 2) / (Ω : ℂ)

/-- Norm of the unit-modulus phase factor `(-1)^(N_f * k) * exp(i k θbar)` is `1`. -/
lemma norm_besselPhase (N_f : ℕ) (θbar : ℝ) (k : ℤ) :
    ‖(-1 : ℂ) ^ ((N_f : ℤ) * k) * Complex.exp (Complex.I * (k : ℂ) * (θbar : ℂ))‖ = 1 := by
  rw [neg_one_zpow_mul_exp]
  have harg : Complex.I * (k : ℂ) * ((θbar + (N_f : ℝ) * Real.pi : ℝ) : ℂ) =
      (((k : ℝ) * (θbar + (N_f : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Summability of `besselWeight`, `k * besselWeight`, and `k² * besselWeight` for all parameters. -/
lemma summable_besselWeights (N_f : ℕ) (κ Ω θbar : ℝ) :
    Summable (besselWeight N_f κ Ω θbar) ∧
    Summable (fun k : ℤ => (k : ℂ) * besselWeight N_f κ Ω θbar k) ∧
    Summable (fun k : ℤ => (k : ℂ) ^ 2 * besselWeight N_f κ Ω θbar k) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Summable.of_norm
    refine (besselI_summable (2 * κ * Ω)).congr fun k => ?_
    unfold besselWeight
    rw [norm_mul, norm_besselPhase, one_mul, Complex.norm_real]
  · apply Summable.of_norm
    refine (besselI_mul_order_summable (2 * κ * Ω)).congr fun k => ?_
    unfold besselWeight
    rw [norm_mul, norm_mul (a := (k : ℂ)), norm_mul (b := (besselI k (2 * κ * Ω) : ℂ)),
      norm_besselPhase, one_mul, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs]
  · apply Summable.of_norm
    refine (besselI_sq_mul_order_summable (2 * κ * Ω)).congr fun k => ?_
    unfold besselWeight
    rw [norm_mul, norm_mul (a := (k : ℂ) ^ 2), norm_mul (b := (besselI k (2 * κ * Ω) : ℂ)),
      norm_besselPhase, one_mul, Complex.norm_real, norm_pow, norm_pow, Complex.norm_intCast,
      Real.norm_eq_abs]

/-- Exact closed form of the Bessel sector sum:
`besselZ N_f κ Ω θbar = exp(2 κ Ω (-1)^N_f cos θbar)` (strictly positive real, never zero). -/
theorem besselZ_eq (N_f : ℕ) (κ Ω θbar : ℝ) :
    besselZ N_f κ Ω θbar =
      (Real.exp (2 * κ * Ω * (-1 : ℝ) ^ N_f * Real.cos θbar) : ℂ) := by
  unfold besselZ besselWeight
  have hcongr : (∑' k : ℤ, (-1 : ℂ) ^ ((N_f : ℤ) * k) *
      Complex.exp (Complex.I * (k : ℂ) * (θbar : ℂ)) * (besselI k (2 * κ * Ω) : ℂ)) =
      series (fun k => besselI k (2 * κ * Ω)) (θbar + (N_f : ℝ) * Real.pi) := by
    unfold series
    refine tsum_congr fun k => ?_
    rw [neg_one_zpow_mul_exp, mul_comm]
  rw [hcongr, besselI_series, cos_add_nat_mul_pi]
  congr 2
  ring

/-- Non-vanishing of `besselZ N_f κ Ω θbar` for all real `κ, Ω, θbar` and all `N_f : ℕ`. -/
lemma besselZ_ne_zero (N_f : ℕ) (κ Ω θbar : ℝ) : besselZ N_f κ Ω θbar ≠ 0 := by
  rw [besselZ_eq]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-- Single-step complex phase factor `w = (-1)^N_f * exp(i θbar)` and its trig identities. -/
lemma besselStep_identities (N_f : ℕ) (θbar : ℝ) :
    let w : ℂ := (-1 : ℂ) ^ N_f * Complex.exp (Complex.I * (θbar : ℂ))
    w - w⁻¹ = 2 * Complex.I * (((-1 : ℝ) ^ N_f * Real.sin θbar : ℝ) : ℂ) ∧
    w + w⁻¹ = 2 * (((-1 : ℝ) ^ N_f * Real.cos θbar : ℝ) : ℂ) := by
  intro w
  have hsign_sq : ((-1 : ℂ) ^ N_f) * ((-1 : ℂ) ^ N_f) = 1 := by
    rw [← mul_pow]; norm_num
  have hsign_inv : ((-1 : ℂ) ^ N_f)⁻¹ = (-1 : ℂ) ^ N_f := by
    apply inv_eq_of_mul_eq_one_right hsign_sq
  have hwinv : w⁻¹ = (-1 : ℂ) ^ N_f * Complex.exp (-(Complex.I * (θbar : ℂ))) := by
    simp only [w, mul_inv, hsign_inv, Complex.exp_neg]
  have hexp_p : Complex.exp (Complex.I * (θbar : ℂ)) =
      (Real.cos θbar : ℂ) + Complex.I * (Real.sin θbar : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  have hexp_m : Complex.exp (-(Complex.I * (θbar : ℂ))) =
      (Real.cos θbar : ℂ) - Complex.I * (Real.sin θbar : ℂ) := by
    rw [show -(Complex.I * (θbar : ℂ)) = ((-θbar : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm, sub_eq_add_neg]
  rw [hwinv]
  dsimp only [w]
  rw [hexp_p, hexp_m]
  push_cast
  constructor <;> ring

/-- Exact first unnormalized moment `M₁` in the Bessel sector sum, proved purely from
`besselI_mul_order` and index shifting:
`besselM1 N_f κ Ω θbar = i * (2 κ Ω (-1)^N_f sin θbar) * besselZ N_f κ Ω θbar`. -/
theorem besselM1_eq (N_f : ℕ) (κ Ω θbar : ℝ) :
    besselM1 N_f κ Ω θbar =
      Complex.I * ((2 * κ * Ω * (-1 : ℝ) ^ N_f * Real.sin θbar : ℝ) : ℂ) *
        besselZ N_f κ Ω θbar := by
  set w : ℂ := (-1 : ℂ) ^ N_f * Complex.exp (Complex.I * (θbar : ℂ))
  have hwt : ∀ k : ℤ, besselWeight N_f κ Ω θbar k = w ^ k * (besselI k (2 * κ * Ω) : ℂ) := by
    intro k
    unfold besselWeight
    simp only [w, mul_zpow, ← Complex.exp_intCast_mul, ← zpow_natCast, ← zpow_mul]
    congr 2
    ring
  have hw_ne : w ≠ 0 :=
    mul_ne_zero (pow_ne_zero N_f (by norm_num)) (Complex.exp_ne_zero _)
  have hs0 : Summable (besselWeight N_f κ Ω θbar) := (summable_besselWeights N_f κ Ω θbar).1
  have hsm : Summable (fun k : ℤ => w * besselWeight N_f κ Ω θbar (k - 1)) :=
    (hs0.comp_injective (fun a b h => by omega)).mul_left w
  have hsp : Summable (fun k : ℤ => w⁻¹ * besselWeight N_f κ Ω θbar (k + 1)) :=
    (hs0.comp_injective (fun a b h => by omega)).mul_left w⁻¹
  have hterm : ∀ k : ℤ, (k : ℂ) * besselWeight N_f κ Ω θbar k =
      ((κ * Ω : ℝ) : ℂ) * (w * besselWeight N_f κ Ω θbar (k - 1) -
        w⁻¹ * besselWeight N_f κ Ω θbar (k + 1)) := by
    intro k
    rw [hwt k, hwt (k - 1), hwt (k + 1)]
    have hrec := congrArg Complex.ofReal (besselI_mul_order k (2 * κ * Ω))
    push_cast at hrec
    have hzm : w * w ^ (k - 1) = w ^ k := by
      rw [← zpow_one_add₀ hw_ne]; congr 1; omega
    have hzp : w⁻¹ * w ^ (k + 1) = w ^ k := by
      rw [show w⁻¹ = w ^ (-1 : ℤ) by simp, ← zpow_add₀ hw_ne]; congr 1; omega
    calc (k : ℂ) * (w ^ k * (besselI k (2 * κ * Ω) : ℂ))
        = w ^ k * ((k : ℂ) * (besselI k (2 * κ * Ω) : ℂ)) := by ring
      _ = w ^ k * (((2 * (κ : ℂ) * (Ω : ℂ)) / 2) *
            ((besselI (k - 1) (2 * κ * Ω) : ℂ) - (besselI (k + 1) (2 * κ * Ω) : ℂ))) := by
          rw [hrec]
      _ = ((κ * Ω : ℝ) : ℂ) * (w ^ k * (besselI (k - 1) (2 * κ * Ω) : ℂ) -
            w ^ k * (besselI (k + 1) (2 * κ * Ω) : ℂ)) := by push_cast; ring
      _ = ((κ * Ω : ℝ) : ℂ) * (w * (w ^ (k - 1) * (besselI (k - 1) (2 * κ * Ω) : ℂ)) -
            w⁻¹ * (w ^ (k + 1) * (besselI (k + 1) (2 * κ * Ω) : ℂ))) := by
          rw [← mul_assoc w, hzm, ← mul_assoc w⁻¹, hzp]
  unfold besselM1
  simp_rw [hterm]
  rw [tsum_mul_left, hsm.tsum_sub hsp, tsum_mul_left, tsum_mul_left]
  have hsh_m : (∑' k : ℤ, besselWeight N_f κ Ω θbar (k - 1)) = besselZ N_f κ Ω θbar :=
    (Equiv.subRight (1 : ℤ)).tsum_eq (besselWeight N_f κ Ω θbar)
  have hsh_p : (∑' k : ℤ, besselWeight N_f κ Ω θbar (k + 1)) = besselZ N_f κ Ω θbar :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (besselWeight N_f κ Ω θbar)
  rw [hsh_m, hsh_p, ← sub_mul, (besselStep_identities N_f θbar).1]
  push_cast
  ring

/-- Exact second unnormalized moment `M₂` in the Bessel sector sum:
`besselM2 N_f κ Ω θbar = (2 κ Ω (-1)^N_f cos θbar - (2 κ Ω)² sin² θbar) * besselZ N_f κ Ω θbar`. -/
theorem besselM2_eq (N_f : ℕ) (κ Ω θbar : ℝ) :
    besselM2 N_f κ Ω θbar =
      ((2 * κ * Ω * (-1 : ℝ) ^ N_f * Real.cos θbar -
        (2 * κ * Ω) ^ 2 * Real.sin θbar ^ 2 : ℝ) : ℂ) * besselZ N_f κ Ω θbar := by
  set w : ℂ := (-1 : ℂ) ^ N_f * Complex.exp (Complex.I * (θbar : ℂ))
  have hwt : ∀ k : ℤ, besselWeight N_f κ Ω θbar k = w ^ k * (besselI k (2 * κ * Ω) : ℂ) := by
    intro k
    unfold besselWeight
    simp only [w, mul_zpow, ← Complex.exp_intCast_mul, ← zpow_natCast, ← zpow_mul]
    congr 2
    ring
  have hw_ne : w ≠ 0 :=
    mul_ne_zero (pow_ne_zero N_f (by norm_num)) (Complex.exp_ne_zero _)
  have hs0 : Summable (besselWeight N_f κ Ω θbar) := (summable_besselWeights N_f κ Ω θbar).1
  have hs1 : Summable (fun k : ℤ => (k : ℂ) * besselWeight N_f κ Ω θbar k) :=
    (summable_besselWeights N_f κ Ω θbar).2.1
  have h1m : Summable (fun k : ℤ => w * (((k - 1 : ℤ) : ℂ) * besselWeight N_f κ Ω θbar (k - 1))) :=
    (hs1.comp_injective (fun a b h => by omega)).mul_left w
  have h0m : Summable (fun k : ℤ => w * besselWeight N_f κ Ω θbar (k - 1)) :=
    (hs0.comp_injective (fun a b h => by omega)).mul_left w
  have h1p : Summable (fun k : ℤ => w⁻¹ * (((k + 1 : ℤ) : ℂ) * besselWeight N_f κ Ω θbar (k + 1))) :=
    (hs1.comp_injective (fun a b h => by omega)).mul_left w⁻¹
  have h0p : Summable (fun k : ℤ => w⁻¹ * besselWeight N_f κ Ω θbar (k + 1)) :=
    (hs0.comp_injective (fun a b h => by omega)).mul_left w⁻¹
  have hterm : ∀ k : ℤ, (k : ℂ) ^ 2 * besselWeight N_f κ Ω θbar k =
      ((κ * Ω : ℝ) : ℂ) *
        ((w * (((k - 1 : ℤ) : ℂ) * besselWeight N_f κ Ω θbar (k - 1)) +
          w * besselWeight N_f κ Ω θbar (k - 1)) -
         (w⁻¹ * (((k + 1 : ℤ) : ℂ) * besselWeight N_f κ Ω θbar (k + 1)) -
          w⁻¹ * besselWeight N_f κ Ω θbar (k + 1))) := by
    intro k
    rw [hwt k, hwt (k - 1), hwt (k + 1)]
    have hrec := congrArg Complex.ofReal (besselI_mul_order k (2 * κ * Ω))
    push_cast at hrec
    have hzm : w * w ^ (k - 1) = w ^ k := by
      rw [← zpow_one_add₀ hw_ne]; congr 1; omega
    have hzp : w⁻¹ * w ^ (k + 1) = w ^ k := by
      rw [show w⁻¹ = w ^ (-1 : ℤ) by simp, ← zpow_add₀ hw_ne]; congr 1; omega
    have hzm' : w * (((k - 1 : ℤ) : ℂ) * (w ^ (k - 1) * (besselI (k - 1) (2 * κ * Ω) : ℂ))) +
        w * (w ^ (k - 1) * (besselI (k - 1) (2 * κ * Ω) : ℂ)) =
        (k : ℂ) * w ^ k * (besselI (k - 1) (2 * κ * Ω) : ℂ) := by
      push_cast
      linear_combination (k : ℂ) * (besselI (k - 1) (2 * κ * Ω) : ℂ) * hzm
    have hzp' : w⁻¹ * (((k + 1 : ℤ) : ℂ) * (w ^ (k + 1) * (besselI (k + 1) (2 * κ * Ω) : ℂ))) -
        w⁻¹ * (w ^ (k + 1) * (besselI (k + 1) (2 * κ * Ω) : ℂ)) =
        (k : ℂ) * w ^ k * (besselI (k + 1) (2 * κ * Ω) : ℂ) := by
      push_cast
      linear_combination (k : ℂ) * (besselI (k + 1) (2 * κ * Ω) : ℂ) * hzp
    rw [hzm', hzp']
    calc (k : ℂ) ^ 2 * (w ^ k * (besselI k (2 * κ * Ω) : ℂ))
        = (k : ℂ) * w ^ k * ((k : ℂ) * (besselI k (2 * κ * Ω) : ℂ)) := by ring
      _ = (k : ℂ) * w ^ k * (((2 * (κ : ℂ) * (Ω : ℂ)) / 2) *
            ((besselI (k - 1) (2 * κ * Ω) : ℂ) - (besselI (k + 1) (2 * κ * Ω) : ℂ))) := by
          rw [hrec]
      _ = ((κ * Ω : ℝ) : ℂ) *
            ((k : ℂ) * w ^ k * (besselI (k - 1) (2 * κ * Ω) : ℂ) -
             (k : ℂ) * w ^ k * (besselI (k + 1) (2 * κ * Ω) : ℂ)) := by push_cast; ring
  unfold besselM2
  simp_rw [hterm]
  rw [tsum_mul_left, (h1m.add h0m).tsum_sub (h1p.sub h0p), h1m.tsum_add h0m, h1p.tsum_sub h0p,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
  have hsh0m : (∑' k : ℤ, besselWeight N_f κ Ω θbar (k - 1)) = besselZ N_f κ Ω θbar :=
    (Equiv.subRight (1 : ℤ)).tsum_eq (besselWeight N_f κ Ω θbar)
  have hsh0p : (∑' k : ℤ, besselWeight N_f κ Ω θbar (k + 1)) = besselZ N_f κ Ω θbar :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (besselWeight N_f κ Ω θbar)
  have hsh1m : (∑' k : ℤ, ((k - 1 : ℤ) : ℂ) * besselWeight N_f κ Ω θbar (k - 1)) =
      besselM1 N_f κ Ω θbar :=
    (Equiv.subRight (1 : ℤ)).tsum_eq (fun k : ℤ => (k : ℂ) * besselWeight N_f κ Ω θbar k)
  have hsh1p : (∑' k : ℤ, ((k + 1 : ℤ) : ℂ) * besselWeight N_f κ Ω θbar (k + 1)) =
      besselM1 N_f κ Ω θbar :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => (k : ℂ) * besselWeight N_f κ Ω θbar k)
  rw [hsh0m, hsh0p, hsh1m, hsh1p, besselM1_eq]
  have hstep := besselStep_identities N_f θbar
  have hcomb : ((κ * Ω : ℝ) : ℂ) *
      ((w * (Complex.I * ((2 * κ * Ω * (-1 : ℝ) ^ N_f * Real.sin θbar : ℝ) : ℂ) *
          besselZ N_f κ Ω θbar) + w * besselZ N_f κ Ω θbar) -
       (w⁻¹ * (Complex.I * ((2 * κ * Ω * (-1 : ℝ) ^ N_f * Real.sin θbar : ℝ) : ℂ) *
          besselZ N_f κ Ω θbar) - w⁻¹ * besselZ N_f κ Ω θbar)) =
      ((κ * Ω : ℝ) : ℂ) *
        ((w - w⁻¹) * (Complex.I * ((2 * κ * Ω * (-1 : ℝ) ^ N_f * Real.sin θbar : ℝ) : ℂ)) +
         (w + w⁻¹)) * besselZ N_f κ Ω θbar := by ring
  rw [hcomb, hstep.1, hstep.2]
  have hsq : ((-1 : ℂ) ^ N_f) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_neg, Complex.ofReal_one]
  linear_combination ((4 : ℂ) * (κ : ℂ) ^ 2 * (Ω : ℂ) ^ 2 * (Real.sin θbar : ℂ) ^ 2 *
      besselZ N_f κ Ω θbar) * (Complex.I ^ 2 * hsq + hI2)

/-- Exact mean topological charge density in the Bessel sector sum (`Ai:2024cnp#EQ-96`,
`cpconservation.tex` L1095): for all `N_f : ℕ`, `κ, θbar : ℝ`, and `Ω ≠ 0`:
1. `besselMeanDensity N_f κ Ω θbar = i * (2 * (-1)^N_f * κ * sin θbar)` (independent of `Ω`),
2. its real part vanishes identically (purely imaginary),
3. it vanishes iff `κ = 0 ∨ sin θbar = 0`,
4. it is `2π`-periodic in `θbar`. -/
theorem besselMeanDensity_eq (N_f : ℕ) (κ : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) (θbar : ℝ) :
    besselMeanDensity N_f κ Ω θbar =
      Complex.I * ((2 * (-1 : ℝ) ^ N_f * κ * Real.sin θbar : ℝ) : ℂ) ∧
    (besselMeanDensity N_f κ Ω θbar).re = 0 ∧
    (besselMeanDensity N_f κ Ω θbar = 0 ↔ κ = 0 ∨ Real.sin θbar = 0) ∧
    besselMeanDensity N_f κ Ω (θbar + 2 * Real.pi) = besselMeanDensity N_f κ Ω θbar := by
  have hZ : besselZ N_f κ Ω θbar ≠ 0 := besselZ_ne_zero N_f κ Ω θbar
  have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  have heq : besselMeanDensity N_f κ Ω θbar =
      Complex.I * ((2 * (-1 : ℝ) ^ N_f * κ * Real.sin θbar : ℝ) : ℂ) := by
    unfold besselMeanDensity
    rw [besselM1_eq, mul_div_cancel_right₀ _ hZ]
    field_simp
    push_cast
    ring
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [heq, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]; ring
  · rw [heq]
    have hsign : (-1 : ℝ) ^ N_f ≠ 0 := pow_ne_zero N_f (by norm_num)
    constructor
    · intro h
      have h0 : ((2 * (-1 : ℝ) ^ N_f * κ * Real.sin θbar : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
      have hr : 2 * (-1 : ℝ) ^ N_f * κ * Real.sin θbar = 0 := Complex.ofReal_eq_zero.mp h0
      rcases mul_eq_zero.mp hr with h1 | hsin
      · exact Or.inl ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero two_ne_zero hsign))
      · exact Or.inr hsin
    · rintro (rfl | hsin)
      · simp
      · simp [hsin]
  · have hper : besselMeanDensity N_f κ Ω (θbar + 2 * Real.pi) =
        Complex.I * ((2 * (-1 : ℝ) ^ N_f * κ * Real.sin (θbar + 2 * Real.pi) : ℝ) : ℂ) := by
      unfold besselMeanDensity
      rw [besselM1_eq, mul_div_cancel_right₀ _ (besselZ_ne_zero N_f κ Ω (θbar + 2 * Real.pi))]
      field_simp
      push_cast
      ring
    rw [hper, heq, Real.sin_add_two_pi]

/-- Exact full-volume raw and connected second moments per unit volume in the Bessel sector sum:
for all `N_f : ℕ`, `κ, θbar : ℝ`, and `Ω ≠ 0`:
- `besselRawSecondMomentPerVol = 2 * (-1)^N_f * κ * cos θbar - 4 * κ² * Ω * sin² θbar` (real),
- `besselConnectedSecondMomentPerVol = 2 * (-1)^N_f * κ * cos θbar` (real, `Ω`-independent). -/
theorem besselSecondMoments_eq (N_f : ℕ) (κ : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) (θbar : ℝ) :
    besselRawSecondMomentPerVol N_f κ Ω θbar =
      ((2 * (-1 : ℝ) ^ N_f * κ * Real.cos θbar - 4 * κ ^ 2 * Ω * Real.sin θbar ^ 2 : ℝ) : ℂ) ∧
    besselConnectedSecondMomentPerVol N_f κ Ω θbar =
      ((2 * (-1 : ℝ) ^ N_f * κ * Real.cos θbar : ℝ) : ℂ) := by
  have hZ : besselZ N_f κ Ω θbar ≠ 0 := besselZ_ne_zero N_f κ Ω θbar
  have hΩc : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ
  have hraw : besselRawSecondMomentPerVol N_f κ Ω θbar =
      ((2 * (-1 : ℝ) ^ N_f * κ * Real.cos θbar - 4 * κ ^ 2 * Ω * Real.sin θbar ^ 2 : ℝ) : ℂ) := by
    unfold besselRawSecondMomentPerVol
    rw [besselM2_eq, mul_div_cancel_right₀ _ hZ]
    field_simp
    push_cast
    ring
  have hconn : besselConnectedSecondMomentPerVol N_f κ Ω θbar =
      ((2 * (-1 : ℝ) ^ N_f * κ * Real.cos θbar : ℝ) : ℂ) := by
    unfold besselConnectedSecondMomentPerVol
    rw [besselM2_eq, besselM1_eq, mul_div_cancel_right₀ _ hZ, mul_div_cancel_right₀ _ hZ]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_neg, Complex.ofReal_one]
    have hsqc : ((-1 : ℂ) ^ N_f) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linear_combination (-(4 : ℂ) * (κ : ℂ) ^ 2 * (Ω : ℂ) ^ 2 * (Real.sin θbar : ℂ) ^ 2) *
      (Complex.I ^ 2 * hsqc + hI2)
  exact ⟨hraw, hconn⟩

/-- Sign classification and large-volume divergence of `besselRawSecondMomentPerVol` and
`besselConnectedSecondMomentPerVol`:
1. Whenever `κ ≠ 0` and `sin θbar ≠ 0`, `(besselRawSecondMomentPerVol N_f κ Ω θbar).re → -∞`
   as `Ω → +∞`.
2. Whenever `κ ≠ 0`, `sin θbar ≠ 0`, and `0 < κ * (-1)^N_f * cos θbar`, setting
   `Ω_* := (-1)^N_f * cos θbar / (2 * κ * sin² θbar) > 0`, the real value of
   `besselRawSecondMomentPerVol` is strictly positive on `0 < Ω < Ω_*`, zero at `Ω = Ω_*`, and
   strictly negative for `Ω > Ω_*`.
3. Whenever `κ * (-1)^N_f * cos θbar < 0` (in particular at `θbar = 0` with odd `N_f`, or at
   `θbar = π` with even `N_f`, for `κ > 0`) and `Ω > 0`, both the connected and raw second moments
   per unit volume are strictly negative real numbers. -/
theorem besselRawSecondMoment_sign_and_limit (N_f : ℕ) (κ θbar : ℝ) :
    (κ ≠ 0 → Real.sin θbar ≠ 0 →
      Tendsto (fun Ω : ℝ => (besselRawSecondMomentPerVol N_f κ Ω θbar).re) atTop atBot) ∧
    (κ ≠ 0 → Real.sin θbar ≠ 0 → 0 < κ * (-1 : ℝ) ^ N_f * Real.cos θbar →
      let Ωstar := (-1 : ℝ) ^ N_f * Real.cos θbar / (2 * κ * Real.sin θbar ^ 2)
      0 < Ωstar ∧
      ∀ {Ω : ℝ}, 0 < Ω →
        ((Ω < Ωstar → 0 < (besselRawSecondMomentPerVol N_f κ Ω θbar).re) ∧
         (Ω = Ωstar → (besselRawSecondMomentPerVol N_f κ Ω θbar).re = 0) ∧
         (Ωstar < Ω → (besselRawSecondMomentPerVol N_f κ Ω θbar).re < 0))) ∧
    (κ * (-1 : ℝ) ^ N_f * Real.cos θbar < 0 → ∀ {Ω : ℝ}, 0 < Ω →
      (besselConnectedSecondMomentPerVol N_f κ Ω θbar).re < 0 ∧
      (besselRawSecondMomentPerVol N_f κ Ω θbar).re < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hκ hsin
    have ha : 0 < 4 * κ ^ 2 * Real.sin θbar ^ 2 := by positivity
    have hlin : Tendsto (fun Ω : ℝ => 2 * (-1 : ℝ) ^ N_f * κ * Real.cos θbar -
        (4 * κ ^ 2 * Real.sin θbar ^ 2) * Ω) atTop atBot := by
      have hmul : Tendsto (fun Ω : ℝ => (4 * κ ^ 2 * Real.sin θbar ^ 2) * Ω) atTop atTop :=
        Tendsto.const_mul_atTop ha tendsto_id
      have hneg : Tendsto (fun Ω : ℝ => -((4 * κ ^ 2 * Real.sin θbar ^ 2) * Ω)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp hmul
      simpa [sub_eq_add_neg] using
        tendsto_atBot_add_const_left atTop (2 * (-1 : ℝ) ^ N_f * κ * Real.cos θbar) hneg
    refine hlin.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
    rw [(besselSecondMoments_eq N_f κ hΩ.ne' θbar).1, Complex.ofReal_re]
    ring
  · intro hκ hsin hpos Ωstar
    have hden_pos : 0 < 2 * κ ^ 2 * Real.sin θbar ^ 2 := by positivity
    have hstar_pos : 0 < Ωstar := by
      have hrew : Ωstar = (κ * (-1 : ℝ) ^ N_f * Real.cos θbar) / (2 * κ ^ 2 * Real.sin θbar ^ 2) := by
        simp only [Ωstar]; field_simp
      rw [hrew]; exact div_pos hpos hden_pos
    refine ⟨hstar_pos, fun {Ω} hΩ => ?_⟩
    rw [(besselSecondMoments_eq N_f κ hΩ.ne' θbar).1, Complex.ofReal_re]
    have hfac : 2 * (-1 : ℝ) ^ N_f * κ * Real.cos θbar - 4 * κ ^ 2 * Ω * Real.sin θbar ^ 2 =
        4 * κ ^ 2 * Real.sin θbar ^ 2 * (Ωstar - Ω) := by
      simp only [Ωstar]; field_simp; ring
    rw [hfac]
    have hc : 0 < 4 * κ ^ 2 * Real.sin θbar ^ 2 := by positivity
    refine ⟨fun h => mul_pos hc (sub_pos.mpr h),
      fun h => by rw [h, sub_self, mul_zero],
      fun h => mul_neg_of_pos_of_neg hc (sub_neg.mpr h)⟩
  · intro hneg Ω hΩ
    rw [(besselSecondMoments_eq N_f κ hΩ.ne' θbar).1,
      (besselSecondMoments_eq N_f κ hΩ.ne' θbar).2, Complex.ofReal_re, Complex.ofReal_re]
    have h1 : 2 * (-1 : ℝ) ^ N_f * κ * Real.cos θbar < 0 := by linarith
    have h2 : 0 ≤ 4 * κ ^ 2 * Ω * Real.sin θbar ^ 2 := by positivity
    exact ⟨h1, by linarith⟩

/-- Real-weight (imaginary-angle `θbar = -i μ`, `N_f = 0`) Skellam partition sum
`∑' k : ℤ, exp (μ k) * I_k(2 κ Ω)`. -/
def skellamZ (κ Ω μ : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω)

/-- First unnormalized moment `∑' k : ℤ, k * exp (μ k) * I_k(2 κ Ω)`. -/
def skellamM1 (κ Ω μ : ℝ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) * (Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω))

/-- Second unnormalized moment `∑' k : ℤ, k² * exp (μ k) * I_k(2 κ Ω)`. -/
def skellamM2 (κ Ω μ : ℝ) : ℝ :=
  ∑' k : ℤ, (k : ℝ) ^ 2 * (Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω))

/-- Mean density, raw second moment per volume, and connected second moment per volume in the
real-weight (`θbar = -i μ`, `N_f = 0`) Skellam model. -/
def skellamMeanDensity (κ Ω μ : ℝ) : ℝ := (skellamM1 κ Ω μ / skellamZ κ Ω μ) / Ω
def skellamRawSecondMomentPerVol (κ Ω μ : ℝ) : ℝ := (skellamM2 κ Ω μ / skellamZ κ Ω μ) / Ω
def skellamConnectedSecondMomentPerVol (κ Ω μ : ℝ) : ℝ :=
  (skellamM2 κ Ω μ / skellamZ κ Ω μ - (skellamM1 κ Ω μ / skellamZ κ Ω μ) ^ 2) / Ω

/-- Exact closed forms in the imaginary-angle (`θbar = -i μ`, `N_f = 0`) real-weight Skellam model:
for all `κ, μ : ℝ` and `Ω ≠ 0`, `skellamZ = exp(2 κ Ω cosh μ)`,
`skellamMeanDensity = 2 κ sinh μ`, `skellamConnectedSecondMomentPerVol = 2 κ cosh μ`
(strictly positive when `κ > 0`), and `skellamRawSecondMomentPerVol = 2 κ cosh μ + 4 κ² Ω sinh² μ`
(strictly positive when `κ > 0` and `Ω > 0`). -/
theorem skellam_moments_eq (κ : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) (μ : ℝ) :
    skellamZ κ Ω μ = Real.exp (2 * κ * Ω * Real.cosh μ) ∧
    skellamMeanDensity κ Ω μ = 2 * κ * Real.sinh μ ∧
    skellamConnectedSecondMomentPerVol κ Ω μ = 2 * κ * Real.cosh μ ∧
    skellamRawSecondMomentPerVol κ Ω μ = 2 * κ * Real.cosh μ + 4 * κ ^ 2 * Ω * Real.sinh μ ^ 2 ∧
    (0 < κ → 0 < skellamConnectedSecondMomentPerVol κ Ω μ) ∧
    (0 < κ → 0 < Ω → 0 < skellamRawSecondMomentPerVol κ Ω μ) := by
  have hgen := hasSum_bessel_genFun (κ * Ω) μ
  have h2x : 2 * (κ * Ω) = 2 * κ * Ω := by ring
  rw [h2x] at hgen
  have hZ : skellamZ κ Ω μ = Real.exp (2 * κ * Ω * Real.cosh μ) := hgen.tsum_eq
  have hZ_ne : skellamZ κ Ω μ ≠ 0 := by rw [hZ]; exact (Real.exp_pos _).ne'
  have hs0 : Summable (fun k : ℤ => Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω)) := hgen.summable
  have hsm : Summable (fun k : ℤ => Real.exp μ * (Real.exp (μ * ((k - 1 : ℤ) : ℝ)) *
      besselI (k - 1) (2 * κ * Ω))) :=
    (hs0.comp_injective (fun a b h => by omega)).mul_left (Real.exp μ)
  have hsp : Summable (fun k : ℤ => Real.exp (-μ) * (Real.exp (μ * ((k + 1 : ℤ) : ℝ)) *
      besselI (k + 1) (2 * κ * Ω))) :=
    (hs0.comp_injective (fun a b h => by omega)).mul_left (Real.exp (-μ))
  have hterm1 : ∀ k : ℤ, (k : ℝ) * (Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω)) =
      (κ * Ω) * (Real.exp μ * (Real.exp (μ * ((k - 1 : ℤ) : ℝ)) * besselI (k - 1) (2 * κ * Ω)) -
        Real.exp (-μ) * (Real.exp (μ * ((k + 1 : ℤ) : ℝ)) * besselI (k + 1) (2 * κ * Ω))) := by
    intro k
    have hrec := besselI_mul_order k (2 * κ * Ω)
    have hem : Real.exp μ * Real.exp (μ * ((k - 1 : ℤ) : ℝ)) = Real.exp (μ * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hep : Real.exp (-μ) * Real.exp (μ * ((k + 1 : ℤ) : ℝ)) = Real.exp (μ * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [← mul_assoc (Real.exp μ), hem, ← mul_assoc (Real.exp (-μ)), hep]
    linear_combination Real.exp (μ * (k : ℝ)) * hrec
  have hs1 : Summable (fun k : ℤ => (k : ℝ) * (Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω))) := by
    simp_rw [hterm1]
    exact (hsm.sub hsp).mul_left (κ * Ω)
  have hM1 : skellamM1 κ Ω μ = 2 * κ * Ω * Real.sinh μ * skellamZ κ Ω μ := by
    unfold skellamM1
    simp_rw [hterm1]
    rw [tsum_mul_left, hsm.tsum_sub hsp, tsum_mul_left, tsum_mul_left]
    have hshm : (∑' k : ℤ, Real.exp (μ * ((k - 1 : ℤ) : ℝ)) * besselI (k - 1) (2 * κ * Ω)) =
        skellamZ κ Ω μ :=
      (Equiv.subRight (1 : ℤ)).tsum_eq
        (fun k : ℤ => Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω))
    have hshp : (∑' k : ℤ, Real.exp (μ * ((k + 1 : ℤ) : ℝ)) * besselI (k + 1) (2 * κ * Ω)) =
        skellamZ κ Ω μ :=
      (Equiv.addRight (1 : ℤ)).tsum_eq
        (fun k : ℤ => Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω))
    rw [hshm, hshp, Real.sinh_eq]
    ring
  have h1m : Summable (fun k : ℤ => Real.exp μ * (((k - 1 : ℤ) : ℝ) *
      (Real.exp (μ * ((k - 1 : ℤ) : ℝ)) * besselI (k - 1) (2 * κ * Ω)))) :=
    (hs1.comp_injective (fun a b h => by omega)).mul_left (Real.exp μ)
  have h1p : Summable (fun k : ℤ => Real.exp (-μ) * (((k + 1 : ℤ) : ℝ) *
      (Real.exp (μ * ((k + 1 : ℤ) : ℝ)) * besselI (k + 1) (2 * κ * Ω)))) :=
    (hs1.comp_injective (fun a b h => by omega)).mul_left (Real.exp (-μ))
  have hterm2 : ∀ k : ℤ, (k : ℝ) ^ 2 * (Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω)) =
      (κ * Ω) *
        ((Real.exp μ * (((k - 1 : ℤ) : ℝ) *
            (Real.exp (μ * ((k - 1 : ℤ) : ℝ)) * besselI (k - 1) (2 * κ * Ω))) +
          Real.exp μ * (Real.exp (μ * ((k - 1 : ℤ) : ℝ)) * besselI (k - 1) (2 * κ * Ω))) -
         (Real.exp (-μ) * (((k + 1 : ℤ) : ℝ) *
            (Real.exp (μ * ((k + 1 : ℤ) : ℝ)) * besselI (k + 1) (2 * κ * Ω))) -
          Real.exp (-μ) * (Real.exp (μ * ((k + 1 : ℤ) : ℝ)) * besselI (k + 1) (2 * κ * Ω)))) := by
    intro k
    have hrec := besselI_mul_order k (2 * κ * Ω)
    have hem : Real.exp μ * Real.exp (μ * ((k - 1 : ℤ) : ℝ)) = Real.exp (μ * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hep : Real.exp (-μ) * Real.exp (μ * ((k + 1 : ℤ) : ℝ)) = Real.exp (μ * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hA : Real.exp μ * (((k - 1 : ℤ) : ℝ) *
          (Real.exp (μ * ((k - 1 : ℤ) : ℝ)) * besselI (k - 1) (2 * κ * Ω))) +
        Real.exp μ * (Real.exp (μ * ((k - 1 : ℤ) : ℝ)) * besselI (k - 1) (2 * κ * Ω)) =
        (k : ℝ) * Real.exp (μ * (k : ℝ)) * besselI (k - 1) (2 * κ * Ω) := by
      push_cast at hem ⊢; linear_combination (k : ℝ) * besselI (k - 1) (2 * κ * Ω) * hem
    have hB : Real.exp (-μ) * (((k + 1 : ℤ) : ℝ) *
          (Real.exp (μ * ((k + 1 : ℤ) : ℝ)) * besselI (k + 1) (2 * κ * Ω))) -
        Real.exp (-μ) * (Real.exp (μ * ((k + 1 : ℤ) : ℝ)) * besselI (k + 1) (2 * κ * Ω)) =
        (k : ℝ) * Real.exp (μ * (k : ℝ)) * besselI (k + 1) (2 * κ * Ω) := by
      push_cast at hep ⊢; linear_combination (k : ℝ) * besselI (k + 1) (2 * κ * Ω) * hep
    rw [hA, hB]
    linear_combination (k : ℝ) * Real.exp (μ * (k : ℝ)) * hrec
  have hM2 : skellamM2 κ Ω μ =
      (2 * κ * Ω * Real.cosh μ + (2 * κ * Ω) ^ 2 * Real.sinh μ ^ 2) * skellamZ κ Ω μ := by
    unfold skellamM2
    simp_rw [hterm2]
    rw [tsum_mul_left, (h1m.add hsm).tsum_sub (h1p.sub hsp), h1m.tsum_add hsm, h1p.tsum_sub hsp,
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have hsh0m : (∑' k : ℤ, Real.exp (μ * ((k - 1 : ℤ) : ℝ)) * besselI (k - 1) (2 * κ * Ω)) =
        skellamZ κ Ω μ :=
      (Equiv.subRight (1 : ℤ)).tsum_eq
        (fun k : ℤ => Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω))
    have hsh0p : (∑' k : ℤ, Real.exp (μ * ((k + 1 : ℤ) : ℝ)) * besselI (k + 1) (2 * κ * Ω)) =
        skellamZ κ Ω μ :=
      (Equiv.addRight (1 : ℤ)).tsum_eq
        (fun k : ℤ => Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω))
    have hsh1m : (∑' k : ℤ, ((k - 1 : ℤ) : ℝ) *
        (Real.exp (μ * ((k - 1 : ℤ) : ℝ)) * besselI (k - 1) (2 * κ * Ω))) = skellamM1 κ Ω μ :=
      (Equiv.subRight (1 : ℤ)).tsum_eq
        (fun k : ℤ => (k : ℝ) * (Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω)))
    have hsh1p : (∑' k : ℤ, ((k + 1 : ℤ) : ℝ) *
        (Real.exp (μ * ((k + 1 : ℤ) : ℝ)) * besselI (k + 1) (2 * κ * Ω))) = skellamM1 κ Ω μ :=
      (Equiv.addRight (1 : ℤ)).tsum_eq
        (fun k : ℤ => (k : ℝ) * (Real.exp (μ * (k : ℝ)) * besselI k (2 * κ * Ω)))
    rw [hsh0m, hsh0p, hsh1m, hsh1p, hM1, Real.sinh_eq, Real.cosh_eq]
    ring
  have hmean : skellamMeanDensity κ Ω μ = 2 * κ * Real.sinh μ := by
    unfold skellamMeanDensity; rw [hM1, mul_div_cancel_right₀ _ hZ_ne]; field_simp
  have hconn : skellamConnectedSecondMomentPerVol κ Ω μ = 2 * κ * Real.cosh μ := by
    unfold skellamConnectedSecondMomentPerVol
    rw [hM2, hM1, mul_div_cancel_right₀ _ hZ_ne, mul_div_cancel_right₀ _ hZ_ne]
    field_simp; ring
  have hraw : skellamRawSecondMomentPerVol κ Ω μ =
      2 * κ * Real.cosh μ + 4 * κ ^ 2 * Ω * Real.sinh μ ^ 2 := by
    unfold skellamRawSecondMomentPerVol; rw [hM2, mul_div_cancel_right₀ _ hZ_ne]; field_simp; ring
  refine ⟨hZ, hmean, hconn, hraw, ?_, ?_⟩
  · intro hκ; rw [hconn]; exact mul_pos (mul_pos two_pos hκ) (Real.cosh_pos μ)
  · intro hκ hΩp; rw [hraw]
    have h1 : 0 < 2 * κ * Real.cosh μ := mul_pos (mul_pos two_pos hκ) (Real.cosh_pos μ)
    have h2 : 0 ≤ 4 * κ ^ 2 * Ω * Real.sinh μ ^ 2 := by positivity
    linarith

/-! ============================================================================
## Section 2: Fixed-Flux Sector (`Δn = q`) vs Bessel Sector Sum (`#EQ-96`, `#EQ-97`)
============================================================================ -/

/-- Mean topological charge density `q / Ω` in a fixed-flux sector `Δn = q` (`q : ℝ`, covering
both integer and non-integer fixed flux per `#CLAIM-129`). -/
def fixedMeanDensity (q Ω : ℝ) : ℝ := q / Ω

/-- Full-volume raw second moment per unit volume `q² / Ω` in a fixed-flux sector (`#EQ-97`). -/
def fixedRawSecondMomentPerVol (q Ω : ℝ) : ℝ := q ^ 2 / Ω

/-- Full-volume connected second moment per unit volume `(q² - q²) / Ω` in a fixed-flux sector. -/
def fixedConnectedSecondMomentPerVol (q Ω : ℝ) : ℝ := (q ^ 2 - q ^ 2) / Ω

/-- Exact properties of fixed-flux full-volume moments (`Ai:2024cnp#EQ-97`, `#CLAIM-130`, `#LIMIT-47`):
for any `q : ℝ`:
1. `fixedConnectedSecondMomentPerVol q Ω = 0` identically for all `Ω : ℝ` (purely disconnected
   full-volume moment),
2. for `Ω > 0`, `fixedRawSecondMomentPerVol q Ω = (fixedMeanDensity q Ω)² * Ω ≥ 0`,
3. for `Ω > 0`, `fixedRawSecondMomentPerVol q Ω = 0 ↔ q = 0`,
4. for fixed `q : ℝ`, both `fixedMeanDensity q Ω → 0` and `fixedRawSecondMomentPerVol q Ω → 0`
   as `Ω → +∞`. -/
theorem fixedSector_moments (q : ℝ) :
    (∀ Ω : ℝ, fixedConnectedSecondMomentPerVol q Ω = 0) ∧
    (∀ {Ω : ℝ}, 0 < Ω →
      fixedRawSecondMomentPerVol q Ω = fixedMeanDensity q Ω ^ 2 * Ω ∧
      0 ≤ fixedRawSecondMomentPerVol q Ω ∧
      (fixedRawSecondMomentPerVol q Ω = 0 ↔ q = 0)) ∧
    Tendsto (fun Ω : ℝ => fixedMeanDensity q Ω) atTop (𝓝 0) ∧
    Tendsto (fun Ω : ℝ => fixedRawSecondMomentPerVol q Ω) atTop (𝓝 0) := by
  refine ⟨fun Ω => by simp [fixedConnectedSecondMomentPerVol], ?_, ?_, ?_⟩
  · intro Ω hΩ
    unfold fixedRawSecondMomentPerVol fixedMeanDensity
    refine ⟨by field_simp, by positivity, ?_⟩
    rw [div_eq_zero_iff, sq_eq_zero_iff]
    exact ⟨fun h => h.resolve_right hΩ.ne', Or.inl⟩
  · exact tendsto_const_nhds.div_atTop tendsto_id
  · exact tendsto_const_nhds.div_atTop tendsto_id

/-- Direct contrast between the Bessel sector sum and a fixed-flux sector (`Ai:2024cnp#EQ-96`,
`#CLAIM-125`, `#CLAIM-127`): for `N_f : ℕ`, `κ, θbar, q : ℝ`, and `Ω ≠ 0`:
1. `besselMeanDensity N_f κ Ω θbar = (fixedMeanDensity q Ω : ℂ) ↔ q = 0 ∧ (κ = 0 ∨ sin θbar = 0)`
   (a nonzero purely imaginary Bessel mean density can never match a real fixed-flux density, and a
   nonzero fixed-flux density can never match a purely imaginary Bessel mean density).
2. `fixedMeanDensity _ Ω` is injective in `q` (non-periodic, contrasting with `2π`-periodicity of
   `besselMeanDensity` in `θbar` proved in `besselMeanDensity_eq`). -/
theorem bessel_vs_fixed_sector_comparison (N_f : ℕ) (κ θbar q : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) :
    (besselMeanDensity N_f κ Ω θbar = (fixedMeanDensity q Ω : ℂ) ↔
      q = 0 ∧ (κ = 0 ∨ Real.sin θbar = 0)) ∧
    (∀ q₁ q₂ : ℝ, fixedMeanDensity q₁ Ω = fixedMeanDensity q₂ Ω → q₁ = q₂) := by
  have hb := besselMeanDensity_eq N_f κ hΩ θbar
  constructor
  · constructor
    · intro heq
      have hre := congrArg Complex.re heq
      rw [hb.2.1, Complex.ofReal_re] at hre
      have hq0 : q = 0 := by
        unfold fixedMeanDensity at hre
        exact (div_eq_zero_iff.mp hre.symm).resolve_right hΩ
      have hb0 : besselMeanDensity N_f κ Ω θbar = 0 := by
        rw [heq, hq0]; simp [fixedMeanDensity]
      exact ⟨hq0, hb.2.2.1.mp hb0⟩
    · rintro ⟨rfl, hzero⟩
      rw [hb.2.2.1.mpr hzero]
      simp [fixedMeanDensity]
  · intro q₁ q₂ h
    unfold fixedMeanDensity at h
    exact (div_left_inj₀ hΩ).mp h

/-! ============================================================================
## Section 3: Subvolume Fluctuations at Fixed Total Charge `q` (`#CLAIM-128`, `#CLAIM-130`, `#EQ-97`)
============================================================================ -/

/-- Conditional subvolume probability distribution `P(k₁ | q; Ω₁, Ω₂) = I_{k₁}(2κΩ₁) I_{q-k₁}(2κΩ₂) / I_q(2κ(Ω₁+Ω₂))`
for subvolume charge `k₁ : ℤ` given fixed total charge `k₁ + k₂ = q` in total volume `Ω₁ + Ω₂`. -/
def subvolProb (κ Ω₁ Ω₂ : ℝ) (q k₁ : ℤ) : ℝ :=
  besselI k₁ (2 * κ * Ω₁) * besselI (q - k₁) (2 * κ * Ω₂) / besselI q (2 * κ * (Ω₁ + Ω₂))

/-- Conditional mean `E[k₁ | q] = ∑' k₁ : ℤ, k₁ * P(k₁ | q; Ω₁, Ω₂)`. -/
def subvolMean (κ Ω₁ Ω₂ : ℝ) (q : ℤ) : ℝ :=
  ∑' k₁ : ℤ, (k₁ : ℝ) * subvolProb κ Ω₁ Ω₂ q k₁

/-- Conditional raw second moment `E[k₁² | q] = ∑' k₁ : ℤ, k₁² * P(k₁ | q; Ω₁, Ω₂)`. -/
def subvolRawSecondMoment (κ Ω₁ Ω₂ : ℝ) (q : ℤ) : ℝ :=
  ∑' k₁ : ℤ, (k₁ : ℝ) ^ 2 * subvolProb κ Ω₁ Ω₂ q k₁

/-- Conditional subvolume variance (connected second moment) `Var(k₁ | q) = E[k₁² | q] - E[k₁ | q]²`. -/
def subvolVariance (κ Ω₁ Ω₂ : ℝ) (q : ℤ) : ℝ :=
  subvolRawSecondMoment κ Ω₁ Ω₂ q - subvolMean κ Ω₁ Ω₂ q ^ 2

/-- Conditional subvolume variance per unit subvolume `Var(k₁ | q) / Ω₁`. -/
def subvolVariancePerVol (κ Ω₁ Ω₂ : ℝ) (q : ℤ) : ℝ :=
  subvolVariance κ Ω₁ Ω₂ q / Ω₁

/-- Exact phase cancellation in the conditional subvolume ratio: for ALL `N_f : ℕ`, `κ, Ω₁, Ω₂, θbar : ℝ`,
and `q, k₁ : ℤ`, the grand-sum phase factor `(-1)^(N_f * q) * exp(i q θbar)` factors out of
`besselWeight N_f κ Ω₁ θbar k₁ * besselWeight N_f κ Ω₂ θbar (q - k₁)` and cancels identically
in the conditional ratio, leaving `(subvolProb κ Ω₁ Ω₂ q k₁ : ℂ)` independent of `(N_f, θbar)`
(note: when `I_q(2 κ (Ω₁ + Ω₂)) = 0`, both totalized ratios evaluate to `0`; for `κ, Ω₁, Ω₂ > 0`,
`I_q(2 κ (Ω₁ + Ω₂)) > 0` by `besselI_pos_int`). -/
theorem subvolWeight_phase_cancel (N_f : ℕ) (κ Ω₁ Ω₂ θbar : ℝ) (q k₁ : ℤ) :
    (besselWeight N_f κ Ω₁ θbar k₁ * besselWeight N_f κ Ω₂ θbar (q - k₁)) /
      (∑' j : ℤ, besselWeight N_f κ Ω₁ θbar j * besselWeight N_f κ Ω₂ θbar (q - j)) =
      (subvolProb κ Ω₁ Ω₂ q k₁ : ℂ) := by
  set φ : ℂ := (-1 : ℂ) ^ ((N_f : ℤ) * q) * Complex.exp (Complex.I * (q : ℂ) * (θbar : ℂ))
  have hφ_ne : φ ≠ 0 := by
    simp only [φ]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)
  have hprod : ∀ j : ℤ, besselWeight N_f κ Ω₁ θbar j * besselWeight N_f κ Ω₂ θbar (q - j) =
      φ * ((besselI j (2 * κ * Ω₁) * besselI (q - j) (2 * κ * Ω₂) : ℝ) : ℂ) := by
    intro j
    unfold besselWeight
    simp only [φ]
    have hz : (-1 : ℂ) ^ ((N_f : ℤ) * j) * (-1 : ℂ) ^ ((N_f : ℤ) * (q - j)) =
        (-1 : ℂ) ^ ((N_f : ℤ) * q) := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      congr 1; ring
    have he : Complex.exp (Complex.I * (j : ℂ) * (θbar : ℂ)) *
        Complex.exp (Complex.I * ((q - j : ℤ) : ℂ) * (θbar : ℂ)) =
        Complex.exp (Complex.I * (q : ℂ) * (θbar : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    push_cast at he ⊢
    linear_combination (besselI j (2 * κ * Ω₁) : ℂ) * (besselI (q - j) (2 * κ * Ω₂) : ℂ) *
      (Complex.exp (Complex.I * (j : ℂ) * (θbar : ℂ)) *
        Complex.exp (Complex.I * ((q : ℂ) - (j : ℂ)) * (θbar : ℂ)) * hz +
       (-1 : ℂ) ^ ((N_f : ℤ) * q) * he)
  simp_rw [hprod]
  rw [tsum_mul_left, mul_div_mul_left _ _ hφ_ne, ← Complex.ofReal_tsum]
  have hadd : (∑' j : ℤ, besselI j (2 * κ * Ω₁) * besselI (q - j) (2 * κ * Ω₂)) =
      besselI q (2 * κ * (Ω₁ + Ω₂)) := by
    rw [show 2 * κ * (Ω₁ + Ω₂) = 2 * κ * Ω₁ + 2 * κ * Ω₂ by ring]
    exact besselI_add (2 * κ * Ω₁) (2 * κ * Ω₂) q
  rw [hadd]
  unfold subvolProb
  push_cast
  rfl

/-- Strict positivity and normalization of `subvolProb` for `κ, Ω₁, Ω₂ > 0` and all `q : ℤ`. -/
theorem subvolProb_pos_and_sum_one {κ Ω₁ Ω₂ : ℝ} (hκ : 0 < κ) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂)
    (q : ℤ) :
    (∀ k₁ : ℤ, 0 < subvolProb κ Ω₁ Ω₂ q k₁) ∧
    (∑' k₁ : ℤ, subvolProb κ Ω₁ Ω₂ q k₁) = 1 := by
  have h1 : 0 < 2 * κ * Ω₁ := by positivity
  have h2 : 0 < 2 * κ * Ω₂ := by positivity
  have h12 : 0 < 2 * κ * (Ω₁ + Ω₂) := by positivity
  have hIq : 0 < besselI q (2 * κ * (Ω₁ + Ω₂)) := besselI_pos_int q h12
  refine ⟨fun k₁ => div_pos (mul_pos (besselI_pos_int k₁ h1) (besselI_pos_int (q - k₁) h2)) hIq, ?_⟩
  unfold subvolProb
  have h2eq : 2 * κ * (Ω₁ + Ω₂) = 2 * κ * Ω₁ + 2 * κ * Ω₂ := by ring
  rw [tsum_div_const, h2eq, besselI_add (2 * κ * Ω₁) (2 * κ * Ω₂) q,
    div_self (by rw [← h2eq]; exact hIq.ne')]

/-- Summability of `besselI k x * besselI (q - k) y` and its `k`- and `k²`-weighted variants
for all `x, y : ℝ` and `q : ℤ`. -/
lemma summable_bessel_conv_moments (x y : ℝ) (q : ℤ) :
    Summable (fun k : ℤ => besselI k x * besselI (q - k) y) ∧
    Summable (fun k : ℤ => (k : ℝ) * (besselI k x * besselI (q - k) y)) ∧
    Summable (fun k : ℤ => (k : ℝ) ^ 2 * (besselI k x * besselI (q - k) y)) := by
  have hy_sum : Summable (fun k : ℤ => ‖besselI (q - k) y‖) :=
    (besselI_summable y).comp_injective fun a b h => by omega
  set B : ℝ := ∑' k : ℤ, ‖besselI (q - k) y‖
  have hB : ∀ k : ℤ, ‖besselI (q - k) y‖ ≤ B := fun k =>
    hy_sum.le_tsum k fun _ _ => norm_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded ((besselI_summable x).mul_right B) fun k => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
  · refine Summable.of_norm_bounded ((besselI_mul_order_summable x).mul_right B) fun k => ?_
    rw [← mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)
  · refine Summable.of_norm_bounded ((besselI_sq_mul_order_summable x).mul_right B) fun k => ?_
    rw [← mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hB k) (norm_nonneg _)

/-- Exact unnormalized first convolution moment:
`∑' k : ℤ, k * I_k(z₁) * I_{q - k}(z₂) = (z₁ / (z₁ + z₂)) * q * I_q(z₁ + z₂)` for `z₁ + z₂ ≠ 0`. -/
lemma tsum_mul_bessel_conv {z₁ z₂ : ℝ} (hz : z₁ + z₂ ≠ 0) (q : ℤ) :
    (∑' k : ℤ, (k : ℝ) * (besselI k z₁ * besselI (q - k) z₂)) =
      (z₁ / (z₁ + z₂)) * (q : ℝ) * besselI q (z₁ + z₂) := by
  have hm : Summable (fun k : ℤ => besselI (k - 1) z₁ * besselI (q - k) z₂) := by
    have h := (summable_bessel_conv_moments z₁ z₂ (q - 1)).1.comp_injective
      (Equiv.subRight (1 : ℤ)).injective
    exact h.congr fun k => by change besselI (k - 1) z₁ * besselI (q - 1 - (k - 1)) z₂ = _; congr 2; omega
  have hp : Summable (fun k : ℤ => besselI (k + 1) z₁ * besselI (q - k) z₂) := by
    have h := (summable_bessel_conv_moments z₁ z₂ (q + 1)).1.comp_injective
      (Equiv.addRight (1 : ℤ)).injective
    exact h.congr fun k => by change besselI (k + 1) z₁ * besselI (q + 1 - (k + 1)) z₂ = _; congr 2; omega
  have hterm : ∀ k : ℤ, (k : ℝ) * (besselI k z₁ * besselI (q - k) z₂) =
      (z₁ / 2) * (besselI (k - 1) z₁ * besselI (q - k) z₂ -
        besselI (k + 1) z₁ * besselI (q - k) z₂) := by
    intro k
    linear_combination besselI (q - k) z₂ * besselI_mul_order k z₁
  simp_rw [hterm]
  rw [tsum_mul_left, hm.tsum_sub hp]
  have hshm : (∑' k : ℤ, besselI (k - 1) z₁ * besselI (q - k) z₂) = besselI (q - 1) (z₁ + z₂) := by
    rw [← besselI_add z₁ z₂ (q - 1), ← (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun j : ℤ => besselI j z₁ * besselI (q - 1 - j) z₂)]
    refine tsum_congr fun k => ?_
    change besselI (k - 1) z₁ * besselI (q - k) z₂ =
      besselI (k - 1) z₁ * besselI (q - 1 - (k - 1)) z₂
    congr 2; omega
  have hshp : (∑' k : ℤ, besselI (k + 1) z₁ * besselI (q - k) z₂) = besselI (q + 1) (z₁ + z₂) := by
    rw [← besselI_add z₁ z₂ (q + 1), ← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun j : ℤ => besselI j z₁ * besselI (q + 1 - j) z₂)]
    refine tsum_congr fun k => ?_
    change besselI (k + 1) z₁ * besselI (q - k) z₂ =
      besselI (k + 1) z₁ * besselI (q + 1 - (k + 1)) z₂
    congr 2; omega
  rw [hshm, hshp]
  have hrec := besselI_mul_order q (z₁ + z₂)
  field_simp
  linear_combination 2 * z₁ * hrec.symm

/-- Exact unnormalized second convolution moment:
`∑' k : ℤ, k² * I_k(z₁) * I_{q - k}(z₂) = (z₁ / (z₁ + z₂))² * q² * I_q(z₁ + z₂) +
  (z₁ * z₂ / (z₁ + z₂)) * ((I_{q-1}(z₁ + z₂) + I_{q+1}(z₁ + z₂)) / 2)` for `z₁ + z₂ ≠ 0`. -/
lemma tsum_sq_mul_bessel_conv {z₁ z₂ : ℝ} (hz : z₁ + z₂ ≠ 0) (q : ℤ) :
    (∑' k : ℤ, (k : ℝ) ^ 2 * (besselI k z₁ * besselI (q - k) z₂)) =
      (z₁ / (z₁ + z₂)) ^ 2 * (q : ℝ) ^ 2 * besselI q (z₁ + z₂) +
        (z₁ * z₂ / (z₁ + z₂)) *
          ((besselI (q - 1) (z₁ + z₂) + besselI (q + 1) (z₁ + z₂)) / 2) := by
  have h1m : Summable (fun k : ℤ => ((k - 1 : ℤ) : ℝ) * (besselI (k - 1) z₁ * besselI (q - k) z₂)) := by
    have h := (summable_bessel_conv_moments z₁ z₂ (q - 1)).2.1.comp_injective
      (Equiv.subRight (1 : ℤ)).injective
    exact h.congr fun k => by
      change ((k - 1 : ℤ) : ℝ) * (besselI (k - 1) z₁ * besselI (q - 1 - (k - 1)) z₂) = _
      congr 3; omega
  have h0m : Summable (fun k : ℤ => besselI (k - 1) z₁ * besselI (q - k) z₂) := by
    have h := (summable_bessel_conv_moments z₁ z₂ (q - 1)).1.comp_injective
      (Equiv.subRight (1 : ℤ)).injective
    exact h.congr fun k => by change besselI (k - 1) z₁ * besselI (q - 1 - (k - 1)) z₂ = _; congr 2; omega
  have h1p : Summable (fun k : ℤ => ((k + 1 : ℤ) : ℝ) * (besselI (k + 1) z₁ * besselI (q - k) z₂)) := by
    have h := (summable_bessel_conv_moments z₁ z₂ (q + 1)).2.1.comp_injective
      (Equiv.addRight (1 : ℤ)).injective
    exact h.congr fun k => by
      change ((k + 1 : ℤ) : ℝ) * (besselI (k + 1) z₁ * besselI (q + 1 - (k + 1)) z₂) = _
      congr 3; omega
  have h0p : Summable (fun k : ℤ => besselI (k + 1) z₁ * besselI (q - k) z₂) := by
    have h := (summable_bessel_conv_moments z₁ z₂ (q + 1)).1.comp_injective
      (Equiv.addRight (1 : ℤ)).injective
    exact h.congr fun k => by change besselI (k + 1) z₁ * besselI (q + 1 - (k + 1)) z₂ = _; congr 2; omega
  have hterm : ∀ k : ℤ, (k : ℝ) ^ 2 * (besselI k z₁ * besselI (q - k) z₂) =
      (z₁ / 2) *
        ((((k - 1 : ℤ) : ℝ) * (besselI (k - 1) z₁ * besselI (q - k) z₂) +
          besselI (k - 1) z₁ * besselI (q - k) z₂) -
         (((k + 1 : ℤ) : ℝ) * (besselI (k + 1) z₁ * besselI (q - k) z₂) -
          besselI (k + 1) z₁ * besselI (q - k) z₂)) := by
    intro k
    push_cast
    linear_combination (k : ℝ) * besselI (q - k) z₂ * besselI_mul_order k z₁
  simp_rw [hterm]
  rw [tsum_mul_left, (h1m.add h0m).tsum_sub (h1p.sub h0p), h1m.tsum_add h0m, h1p.tsum_sub h0p]
  have hsh0m : (∑' k : ℤ, besselI (k - 1) z₁ * besselI (q - k) z₂) = besselI (q - 1) (z₁ + z₂) := by
    rw [← besselI_add z₁ z₂ (q - 1), ← (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun j : ℤ => besselI j z₁ * besselI (q - 1 - j) z₂)]
    refine tsum_congr fun k => by change _ = besselI (k - 1) z₁ * besselI (q - 1 - (k - 1)) z₂; congr 2; omega
  have hsh0p : (∑' k : ℤ, besselI (k + 1) z₁ * besselI (q - k) z₂) = besselI (q + 1) (z₁ + z₂) := by
    rw [← besselI_add z₁ z₂ (q + 1), ← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun j : ℤ => besselI j z₁ * besselI (q + 1 - j) z₂)]
    refine tsum_congr fun k => by change _ = besselI (k + 1) z₁ * besselI (q + 1 - (k + 1)) z₂; congr 2; omega
  have hsh1m : (∑' k : ℤ, ((k - 1 : ℤ) : ℝ) * (besselI (k - 1) z₁ * besselI (q - k) z₂)) =
      (z₁ / (z₁ + z₂)) * ((q - 1 : ℤ) : ℝ) * besselI (q - 1) (z₁ + z₂) := by
    rw [← tsum_mul_bessel_conv hz (q - 1), ← (Equiv.subRight (1 : ℤ)).tsum_eq
      (fun j : ℤ => (j : ℝ) * (besselI j z₁ * besselI (q - 1 - j) z₂))]
    refine tsum_congr fun k => by
      change _ = ((k - 1 : ℤ) : ℝ) * (besselI (k - 1) z₁ * besselI (q - 1 - (k - 1)) z₂)
      congr 3; omega
  have hsh1p : (∑' k : ℤ, ((k + 1 : ℤ) : ℝ) * (besselI (k + 1) z₁ * besselI (q - k) z₂)) =
      (z₁ / (z₁ + z₂)) * ((q + 1 : ℤ) : ℝ) * besselI (q + 1) (z₁ + z₂) := by
    rw [← tsum_mul_bessel_conv hz (q + 1), ← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun j : ℤ => (j : ℝ) * (besselI j z₁ * besselI (q + 1 - j) z₂))]
    refine tsum_congr fun k => by
      change _ = ((k + 1 : ℤ) : ℝ) * (besselI (k + 1) z₁ * besselI (q + 1 - (k + 1)) z₂)
      congr 3; omega
  rw [hsh0m, hsh0p, hsh1m, hsh1p]
  have hrec := besselI_mul_order q (z₁ + z₂)
  push_cast
  field_simp
  linear_combination 2 * z₁ ^ 2 * (q : ℝ) * hrec.symm

/-- Exact finite-volume conditional subvolume mean (`#CLAIM-128`):
for `κ > 0`, `Ω₁ > 0`, `Ω₂ > 0`, and any `q : ℤ`,
`subvolMean κ Ω₁ Ω₂ q = (Ω₁ / (Ω₁ + Ω₂)) * q` (so `subvolMean / Ω₁ = q / (Ω₁ + Ω₂)`). -/
theorem subvolMean_eq {κ Ω₁ Ω₂ : ℝ} (hκ : 0 < κ) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂) (q : ℤ) :
    subvolMean κ Ω₁ Ω₂ q = (Ω₁ / (Ω₁ + Ω₂)) * (q : ℝ) := by
  have hz : 2 * κ * Ω₁ + 2 * κ * Ω₂ ≠ 0 := by positivity
  have hIq : besselI q (2 * κ * (Ω₁ + Ω₂)) ≠ 0 := (besselI_pos_int q (by positivity)).ne'
  unfold subvolMean subvolProb
  have hrew : (fun k₁ : ℤ => (k₁ : ℝ) * (besselI k₁ (2 * κ * Ω₁) * besselI (q - k₁) (2 * κ * Ω₂) /
      besselI q (2 * κ * (Ω₁ + Ω₂)))) =
      fun k₁ : ℤ => ((k₁ : ℝ) * (besselI k₁ (2 * κ * Ω₁) * besselI (q - k₁) (2 * κ * Ω₂))) /
        besselI q (2 * κ * (Ω₁ + Ω₂)) := by
    funext k₁; ring
  rw [hrew, tsum_div_const, tsum_mul_bessel_conv hz q,
    show 2 * κ * Ω₁ + 2 * κ * Ω₂ = 2 * κ * (Ω₁ + Ω₂) by ring]
  have hsum : Ω₁ + Ω₂ ≠ 0 := by linarith
  field_simp

/-- Exact finite-volume conditional raw second moment, variance, and variance per unit subvolume
(`#CLAIM-128`, `#CLAIM-130`, `#EQ-97`): for `κ > 0`, `Ω₁ > 0`, `Ω₂ > 0`, and any `q : ℤ`
(with `z := 2 κ (Ω₁ + Ω₂)`):
1. `subvolRawSecondMoment = (Ω₁/(Ω₁+Ω₂))² q² + 2 κ (Ω₁ Ω₂ / (Ω₁+Ω₂)) * ((I_{q-1}(z) + I_{q+1}(z)) / (2 I_q(z)))`,
2. `subvolVariance = 2 κ (Ω₁ Ω₂ / (Ω₁+Ω₂)) * ((I_{q-1}(z) + I_{q+1}(z)) / (2 I_q(z)))`,
3. `subvolVariancePerVol = 2 κ (Ω₂ / (Ω₁+Ω₂)) * ((I_{q-1}(z) + I_{q+1}(z)) / (2 I_q(z)))`,
4. `0 < subvolVariancePerVol κ Ω₁ Ω₂ q` strictly (contrasting with `fixedConnectedSecondMomentPerVol = 0`). -/
theorem subvolSecondMoment_and_variance_eq {κ Ω₁ Ω₂ : ℝ} (hκ : 0 < κ) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂)
    (q : ℤ) :
    let z := 2 * κ * (Ω₁ + Ω₂)
    let rho := (besselI (q - 1) z + besselI (q + 1) z) / (2 * besselI q z)
    subvolRawSecondMoment κ Ω₁ Ω₂ q =
      (Ω₁ / (Ω₁ + Ω₂)) ^ 2 * (q : ℝ) ^ 2 + 2 * κ * (Ω₁ * Ω₂ / (Ω₁ + Ω₂)) * rho ∧
    subvolVariance κ Ω₁ Ω₂ q = 2 * κ * (Ω₁ * Ω₂ / (Ω₁ + Ω₂)) * rho ∧
    subvolVariancePerVol κ Ω₁ Ω₂ q = 2 * κ * (Ω₂ / (Ω₁ + Ω₂)) * rho ∧
    0 < subvolVariancePerVol κ Ω₁ Ω₂ q := by
  intro z rho
  have hz_pos : 0 < z := by positivity
  have hz_ne : 2 * κ * Ω₁ + 2 * κ * Ω₂ ≠ 0 := by positivity
  have hIq_pos : 0 < besselI q z := besselI_pos_int q hz_pos
  have hIq_ne : besselI q z ≠ 0 := hIq_pos.ne'
  have hsum_ne : Ω₁ + Ω₂ ≠ 0 := by linarith
  have hraw : subvolRawSecondMoment κ Ω₁ Ω₂ q =
      (Ω₁ / (Ω₁ + Ω₂)) ^ 2 * (q : ℝ) ^ 2 + 2 * κ * (Ω₁ * Ω₂ / (Ω₁ + Ω₂)) * rho := by
    unfold subvolRawSecondMoment subvolProb
    have hrew : (fun k₁ : ℤ => (k₁ : ℝ) ^ 2 *
        (besselI k₁ (2 * κ * Ω₁) * besselI (q - k₁) (2 * κ * Ω₂) / besselI q z)) =
        fun k₁ : ℤ => ((k₁ : ℝ) ^ 2 * (besselI k₁ (2 * κ * Ω₁) * besselI (q - k₁) (2 * κ * Ω₂))) /
          besselI q z := by
      funext k₁; ring
    rw [hrew, tsum_div_const, tsum_sq_mul_bessel_conv hz_ne q,
      show 2 * κ * Ω₁ + 2 * κ * Ω₂ = z by simp only [z]; ring]
    simp only [rho]
    field_simp
    simp only [z]
    ring
  have hvar : subvolVariance κ Ω₁ Ω₂ q = 2 * κ * (Ω₁ * Ω₂ / (Ω₁ + Ω₂)) * rho := by
    unfold subvolVariance
    rw [hraw, subvolMean_eq hκ h₁ h₂ q]
    ring
  have hvpv : subvolVariancePerVol κ Ω₁ Ω₂ q = 2 * κ * (Ω₂ / (Ω₁ + Ω₂)) * rho := by
    unfold subvolVariancePerVol
    rw [hvar]
    field_simp
  have hrho_pos : 0 < rho :=
    div_pos (add_pos (besselI_pos_int (q - 1) hz_pos) (besselI_pos_int (q + 1) hz_pos)) (by positivity)
  have hpos : 0 < subvolVariancePerVol κ Ω₁ Ω₂ q := by
    rw [hvpv]; positivity
  exact ⟨hraw, hvar, hvpv, hpos⟩

/-- Zero-flux (`q = 0`) specialization (`#CLAIM-130`, `#LIMIT-47`): for `κ > 0`, `Ω₁ > 0`,
`Ω₂ > 0`, while the full-volume raw and connected moments both vanish
(`fixedRawSecondMomentPerVol 0 Ω = 0`), we have `subvolMean κ Ω₁ Ω₂ 0 = 0` and
`subvolVariancePerVol κ Ω₁ Ω₂ 0 = 2 κ (Ω₂ / (Ω₁ + Ω₂)) * (I₁(2κ(Ω₁+Ω₂)) / I₀(2κ(Ω₁+Ω₂))) > 0`. -/
theorem subvol_zero_charge {κ Ω₁ Ω₂ : ℝ} (hκ : 0 < κ) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂) :
    subvolMean κ Ω₁ Ω₂ 0 = 0 ∧
    subvolVariancePerVol κ Ω₁ Ω₂ 0 =
      2 * κ * (Ω₂ / (Ω₁ + Ω₂)) * (besselI 1 (2 * κ * (Ω₁ + Ω₂)) / besselI 0 (2 * κ * (Ω₁ + Ω₂))) ∧
    0 < subvolVariancePerVol κ Ω₁ Ω₂ 0 := by
  have h := subvolSecondMoment_and_variance_eq hκ h₁ h₂ 0
  have hneg : besselI (-1) (2 * κ * (Ω₁ + Ω₂)) = besselI 1 (2 * κ * (Ω₁ + Ω₂)) :=
    besselI_neg 1 (2 * κ * (Ω₁ + Ω₂))
  refine ⟨by rw [subvolMean_eq hκ h₁ h₂ 0]; simp, ?_, h.2.2.2⟩
  rw [h.2.2.1]
  simp only [zero_sub, zero_add, hneg]
  ring

/-- Limit of the Bessel derivative ratio `(I_{q-1}(z) + I_{q+1}(z)) / (2 I_q(z)) → 1` as `z → +∞`
for every fixed `q : ℤ`, proved directly from `T001_93.besselI_shift_div_bounds`. -/
lemma tendsto_besselI_deriv_ratio_atTop (q : ℤ) :
    Tendsto (fun z : ℝ => (besselI (q - 1) z + besselI (q + 1) z) / (2 * besselI q z))
      atTop (𝓝 1) := by
  have hshift : ∀ m : ℤ, Tendsto (fun z : ℝ => besselI (q + m) z / besselI q z) atTop (𝓝 1) := by
    intro m
    have hbase : Tendsto (fun z : ℝ => 1 + 2 * (((|q| + |m| : ℤ) : ℝ) / z)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun z : ℝ => ((|q| + |m| : ℤ) : ℝ) / z) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (hdiv.const_mul 2).const_add 1
    have hhi : Tendsto (fun z : ℝ => (1 + 2 * (((|q| + |m| : ℤ) : ℝ) / z)) ^ m.natAbs)
        atTop (𝓝 1) := by
      simpa using hbase.pow m.natAbs
    have hlo : Tendsto (fun z : ℝ => ((1 + 2 * (((|q| + |m| : ℤ) : ℝ) / z)) ^ m.natAbs)⁻¹)
        atTop (𝓝 1) := by
      simpa using hhi.inv₀ one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact (besselI_shift_div_bounds q m hz).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact (besselI_shift_div_bounds q m hz).2
  have hm1 : Tendsto (fun z : ℝ => besselI (q - 1) z / besselI q z) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg] using hshift (-1)
  have hp1 : Tendsto (fun z : ℝ => besselI (q + 1) z / besselI q z) atTop (𝓝 1) := hshift 1
  have havg : Tendsto (fun z : ℝ => (besselI (q - 1) z / besselI q z +
      besselI (q + 1) z / besselI q z) / 2) atTop (𝓝 1) := by
    simpa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using (hm1.add hp1).div_const 2
  refine havg.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hIq : besselI q z ≠ 0 := (besselI_pos_int q hz).ne'
  field_simp

/-- Full-volume limit (`Ω₂ → 0⁺`, `Ω₁ = Ω - Ω₂` at fixed `κ > 0, Ω > 0, q : ℤ`):
the conditional subvolume mean converges to `q` and the conditional variance vanishes, recovering
the fixed-charge full-volume sector of `#EQ-97`. -/
theorem tendsto_subvol_full_volume {κ Ω : ℝ} (hκ : 0 < κ) (hΩ : 0 < Ω) (q : ℤ) :
    Tendsto (fun Ω₂ : ℝ => subvolMean κ (Ω - Ω₂) Ω₂ q) (𝓝[>] 0) (𝓝 (q : ℝ)) ∧
    Tendsto (fun Ω₂ : ℝ => subvolVariance κ (Ω - Ω₂) Ω₂ q) (𝓝[>] 0) (𝓝 0) := by
  have hev : Ioo 0 Ω ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hΩ
  have hid : Tendsto (fun Ω₂ : ℝ => Ω₂) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · have hlim : Tendsto (fun Ω₂ : ℝ => ((Ω - Ω₂) / Ω) * (q : ℝ)) (𝓝[>] 0) (𝓝 (q : ℝ)) := by
      have h1 : Tendsto (fun Ω₂ : ℝ => (Ω - Ω₂) / Ω) (𝓝[>] 0) (𝓝 1) := by
        simpa [div_self hΩ.ne'] using ((tendsto_const_nhds (x := Ω)).sub hid).div_const Ω
      simpa using h1.mul_const (q : ℝ)
    refine hlim.congr' ?_
    filter_upwards [hev] with Ω₂ h₂
    rw [subvolMean_eq hκ (sub_pos.mpr h₂.2) h₂.1 q, sub_add_cancel]
  · set rho : ℝ := (besselI (q - 1) (2 * κ * Ω) + besselI (q + 1) (2 * κ * Ω)) /
        (2 * besselI q (2 * κ * Ω))
    have hlim : Tendsto (fun Ω₂ : ℝ => 2 * κ * ((Ω - Ω₂) * Ω₂ / Ω) * rho) (𝓝[>] 0) (𝓝 0) := by
      have hnum : Tendsto (fun Ω₂ : ℝ => (Ω - Ω₂) * Ω₂) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds.sub hid).mul hid
      simpa using ((hnum.div_const Ω).const_mul (2 * κ)).mul_const rho
    refine hlim.congr' ?_
    filter_upwards [hev] with Ω₂ h₂
    have hvar := (subvolSecondMoment_and_variance_eq hκ (sub_pos.mpr h₂.2) h₂.1 q).2.1
    simpa only [sub_add_cancel, rho] using hvar.symm

/-- Infinite-bath limit (`Ω₂ → +∞` at fixed `κ > 0, Ω₁ > 0, q : ℤ`):
`subvolMean κ Ω₁ Ω₂ q → 0` and `subvolVariancePerVol κ Ω₁ Ω₂ q → 2 κ > 0`, independent of `q`
and matching the `θbar = 0, N_f = 0` grand-summed susceptibility (`#CLAIM-128`, `#CLAIM-130`). -/
theorem tendsto_subvol_infinite_bath {κ Ω₁ : ℝ} (hκ : 0 < κ) (h₁ : 0 < Ω₁) (q : ℤ) :
    Tendsto (fun Ω₂ : ℝ => subvolMean κ Ω₁ Ω₂ q) atTop (𝓝 0) ∧
    Tendsto (fun Ω₂ : ℝ => subvolVariancePerVol κ Ω₁ Ω₂ q) atTop (𝓝 (2 * κ)) := by
  have hsum_top : Tendsto (fun Ω₂ : ℝ => Ω₁ + Ω₂) atTop atTop :=
    tendsto_atTop_add_const_left atTop Ω₁ tendsto_id
  have hz_top : Tendsto (fun Ω₂ : ℝ => 2 * κ * (Ω₁ + Ω₂)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) hsum_top
  constructor
  · have hlim : Tendsto (fun Ω₂ : ℝ => (Ω₁ / (Ω₁ + Ω₂)) * (q : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hsum_top).mul_const (q : ℝ)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₂ h₂
    exact (subvolMean_eq hκ h₁ h₂ q).symm
  · have hfrac : Tendsto (fun Ω₂ : ℝ => Ω₂ / (Ω₁ + Ω₂)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun Ω₂ : ℝ => 1 - Ω₁ / (Ω₁ + Ω₂)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsum_top)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₂ h₂
      have hne : Ω₁ + Ω₂ ≠ 0 := by linarith
      field_simp; ring
    have hrho : Tendsto (fun Ω₂ : ℝ =>
        (besselI (q - 1) (2 * κ * (Ω₁ + Ω₂)) + besselI (q + 1) (2 * κ * (Ω₁ + Ω₂))) /
          (2 * besselI q (2 * κ * (Ω₁ + Ω₂)))) atTop (𝓝 1) :=
      (tendsto_besselI_deriv_ratio_atTop q).comp hz_top
    have hprod : Tendsto (fun Ω₂ : ℝ => 2 * κ * (Ω₂ / (Ω₁ + Ω₂)) *
        ((besselI (q - 1) (2 * κ * (Ω₁ + Ω₂)) + besselI (q + 1) (2 * κ * (Ω₁ + Ω₂))) /
          (2 * besselI q (2 * κ * (Ω₁ + Ω₂))))) atTop (𝓝 (2 * κ)) := by
      simpa using (hfrac.const_mul (2 * κ)).mul hrho
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₂ h₂
    exact (subvolSecondMoment_and_variance_eq hκ h₁ h₂ q).2.2.1.symm

/-- Fixed-ratio thermodynamic limit (`Ω₁ = f Ω`, `Ω₂ = (1 - f) Ω`, `f ∈ (0, 1)`, fixed `κ > 0, q : ℤ`,
`Ω → +∞`): `subvolVariancePerVol κ (f * Ω) ((1 - f) * Ω) q → 2 κ (1 - f)` (showing the
finite-fraction conservation suppression factor `1 - f`). -/
theorem tendsto_subvol_fixed_ratio {κ f : ℝ} (hκ : 0 < κ) (hf : f ∈ Ioo 0 1) (q : ℤ) :
    Tendsto (fun Ω : ℝ => subvolVariancePerVol κ (f * Ω) ((1 - f) * Ω) q)
      atTop (𝓝 (2 * κ * (1 - f))) := by
  have hz_top : Tendsto (fun Ω : ℝ => 2 * κ * Ω) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  have hrho : Tendsto (fun Ω : ℝ =>
      (besselI (q - 1) (2 * κ * Ω) + besselI (q + 1) (2 * κ * Ω)) / (2 * besselI q (2 * κ * Ω)))
      atTop (𝓝 1) :=
    (tendsto_besselI_deriv_ratio_atTop q).comp hz_top
  have hlim : Tendsto (fun Ω : ℝ => (2 * κ * (1 - f)) *
      ((besselI (q - 1) (2 * κ * Ω) + besselI (q + 1) (2 * κ * Ω)) / (2 * besselI q (2 * κ * Ω))))
      atTop (𝓝 (2 * κ * (1 - f))) := by
    simpa using hrho.const_mul (2 * κ * (1 - f))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
  have h1 : 0 < f * Ω := mul_pos hf.1 hΩ
  have h2 : 0 < (1 - f) * Ω := mul_pos (sub_pos.mpr hf.2) hΩ
  have hadd : f * Ω + (1 - f) * Ω = Ω := by ring
  have hfrac : (1 - f) * Ω / Ω = 1 - f := mul_div_cancel_right₀ (1 - f) hΩ.ne'
  have hvpv := (subvolSecondMoment_and_variance_eq hκ h1 h2 q).2.2.1
  rw [hadd, hfrac] at hvpv
  rw [hvpv]

/-! ============================================================================
## Section 4: Literature Provenance Records (`Ai:2024cnp`)
============================================================================ -/

def eq96_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-96"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_201.besselMeanDensity_eq"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1095
    lineEnd := 1095
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-69", "Ai:2024cnp#ASSUMP-74"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def claim127_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-127"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_201.bessel_vs_fixed_sector_comparison"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1095
    lineEnd := 1095
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-69", "Ai:2024cnp#ASSUMP-74"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def claim128_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-128"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_201.subvolSecondMoment_and_variance_eq"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1097
    lineEnd := 1097
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-69", "Ai:2024cnp#ASSUMP-71", "Ai:2024cnp#ASSUMP-74"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def claim130_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-130"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_201.subvol_zero_charge"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1101
    lineEnd := 1102
    latexLabel := none
  }
  assumptions := []
  validityLimits := ["Ai:2024cnp#LIMIT-47"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

def eq97_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-97"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_201.fixedSector_moments"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1102
    lineEnd := 1102
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-65", "Ai:2024cnp#ASSUMP-69"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_201
