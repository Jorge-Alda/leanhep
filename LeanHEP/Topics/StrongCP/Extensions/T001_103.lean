import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_27
import LeanHEP.Topics.StrongCP.Extensions.T001_61
import LeanHEP.Topics.StrongCP.Extensions.T001_92

/-!
# Charge fluctuations in the dilute gas

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L2119–2146 and L2213–2222.
We take the weights as given. Identifying the integrated density with the integer
charge is a physical input. The variable φ includes the flavour sign, so the
reference angle of DEF-03 has unit phase. The derivatives below are with respect
to φ at fixed volume. The window and split calculations use the real Bessel kernel.

@philip-soerensen-physics | GPT-6.3-Astra | max
-/

open Filter Topology LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_92

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_103

/-! ## Unrestricted gas

Shift the exponential series before multiplying. This proves summability of
the moments directly, without differentiating an infinite sum.
-/

def term (a : ℂ) (n : ℕ) : ℂ := a ^ n / n.factorial

lemma exp_sum (a : ℂ) : HasSum (term a) (Complex.exp a) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp a

lemma term_succ (a : ℂ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * term a (n + 1) = a * term a n := by
  unfold term
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

lemma first_sum (a : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) * term a n) (a * Complex.exp a) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  exact ((exp_sum a).mul_left a).congr_fun (term_succ a)

lemma square_sum (a : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ)^2 * term a n) ((a^2 + a) * Complex.exp a) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, sub_zero]
  rw [show (a^2 + a) * Complex.exp a = a * (a * Complex.exp a + Complex.exp a) by ring]
  refine (((first_sum a).add (exp_sum a)).mul_left a).congr_fun fun n => ?_
  rw [sq, mul_assoc, term_succ]
  push_cast
  ring

def charge (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - p.2

lemma pair_first (a b : ℂ) :
    HasSum (fun p : ℕ × ℕ => (charge p : ℂ) * (term a p.1 * term b p.2))
      ((a - b) * Complex.exp (a + b)) := by
  rw [Complex.exp_add, show (a - b) * (Complex.exp a * Complex.exp b) =
    a * Complex.exp a * Complex.exp b - Complex.exp a * (b * Complex.exp b) by ring]
  refine ((BesselKernel.product (first_sum a) (exp_sum b)).sub
    (BesselKernel.product (exp_sum a) (first_sum b))).congr_fun fun p => ?_
  unfold charge
  push_cast
  ring

lemma pair_second (a b : ℂ) :
    HasSum (fun p : ℕ × ℕ => (charge p : ℂ)^2 * (term a p.1 * term b p.2))
      (((a + b) + (a - b)^2) * Complex.exp (a + b)) := by
  rw [Complex.exp_add, show ((a + b) + (a - b)^2) * (Complex.exp a * Complex.exp b) =
    (a^2+a) * Complex.exp a * Complex.exp b -
      2 * (a * Complex.exp a * (b * Complex.exp b)) +
      Complex.exp a * ((b^2+b) * Complex.exp b) by ring]
  refine (((BesselKernel.product (square_sum a) (exp_sum b)).sub
    ((BesselKernel.product (first_sum a) (first_sum b)).mul_left 2)).add
    (BesselKernel.product (exp_sum a) (square_sum b))).congr_fun fun p => ?_
  unfold charge
  push_cast
  ring

/-- Here t = κΩ. At φ = 0 these are exactly the input weights. -/
def weighted (t φ : ℝ) (p : ℕ × ℕ) : ℂ :=
  phaseExp φ ^ charge p * (poissonWeight t p : ℂ)

theorem weighted_zero (t : ℝ) (p : ℕ × ℕ) :
    weighted t 0 p = (poissonWeight t p : ℂ) := by
  simp [weighted, phaseExp]

lemma factor_weight (t φ : ℝ) (p : ℕ × ℕ) :
    weighted t φ p = term (phaseExp φ * t) p.1 * term ((phaseExp φ)⁻¹ * t) p.2 := by
  unfold weighted charge term poissonWeight
  rw [zpow_sub₀ (phaseExp_ne_zero φ), zpow_natCast, zpow_natCast]
  push_cast
  simp only [mul_pow, pow_add, inv_pow, div_eq_mul_inv, mul_inv_rev]
  ring

lemma phase_values (t φ : ℝ) :
    phaseExp φ * t + (phaseExp φ)⁻¹ * t = ((2 * t * Real.cos φ : ℝ) : ℂ) ∧
    phaseExp φ * t - (phaseExp φ)⁻¹ * t = ((2 * t * Real.sin φ : ℝ) : ℂ) * Complex.I := by
  have hp : phaseExp φ = (Real.cos φ : ℂ) + Real.sin φ * Complex.I := by
    rw [phaseExp, mul_comm, Complex.exp_ofReal_mul_I]
  have hm : (phaseExp φ)⁻¹ = (Real.cos φ : ℂ) - Real.sin φ * Complex.I := by
    rw [phaseExp, ← Complex.exp_neg, mul_comm, ← neg_mul, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hm, hp]
  push_cast
  constructor <;> ring

def partition (t φ : ℝ) : ℝ := Real.exp (2 * t * Real.cos φ)

theorem full_sum (t φ : ℝ) : HasSum (weighted t φ) (partition t φ : ℂ) := by
  have h := BesselKernel.product (exp_sum (phaseExp φ * t)) (exp_sum ((phaseExp φ)⁻¹ * t))
  rw [← Complex.exp_add, (phase_values t φ).1, ← Complex.ofReal_exp] at h
  exact h.congr_fun (factor_weight t φ)

theorem full_ne_zero (t φ : ℝ) : (∑' p, weighted t φ p) ≠ 0 := by
  rw [(full_sum t φ).tsum_eq]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-- The absolutely convergent sum by sector has the same partition function. -/
theorem full_by_sector (t φ : ℝ) :
    HasSum (fun d : ℤ => phaseExp φ ^ d * (Extensions.T001_92.sectorZ d t : ℂ))
      (∑' p, weighted t φ p) := by
  rw [(full_sum t φ).tsum_eq]
  simpa only [sectorZ_eq_besselI, partition] using BesselKernel.transform (2 * t) φ

theorem full_first (t φ : ℝ) :
    HasSum (fun p => (charge p : ℂ) * weighted t φ p)
      (((2 * t * Real.sin φ : ℝ) : ℂ) * Complex.I * (partition t φ : ℂ)) := by
  have h := pair_first (phaseExp φ * t) ((phaseExp φ)⁻¹ * t)
  rw [(phase_values t φ).1, (phase_values t φ).2, ← Complex.ofReal_exp] at h
  exact h.congr_fun fun p => by rw [factor_weight]

theorem full_second (t φ : ℝ) :
    HasSum (fun p => (charge p : ℂ)^2 * weighted t φ p)
      (((2*t*Real.cos φ - (2*t*Real.sin φ)^2 : ℝ) : ℂ) * (partition t φ : ℂ)) := by
  have h := pair_second (phaseExp φ * t) ((phaseExp φ)⁻¹ * t)
  rw [(phase_values t φ).1, (phase_values t φ).2, ← Complex.ofReal_exp,
    mul_pow, Complex.I_sq, mul_neg_one, ← sub_eq_add_neg, ← Complex.ofReal_pow,
    ← Complex.ofReal_sub] at h
  exact h.congr_fun fun p => by rw [factor_weight]

def mean (t φ : ℝ) : ℂ :=
  (∑' p, (charge p : ℂ) * weighted t φ p) / ∑' p, weighted t φ p

def susceptibility (κ Ω φ : ℝ) : ℂ :=
  (∑' p, (charge p : ℂ)^2 * weighted (κ*Ω) φ p) /
    ((Ω : ℂ) * ∑' p, weighted (κ*Ω) φ p)

theorem phased_moment (κ φ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    susceptibility κ Ω φ = ((2*κ*Real.cos φ - 4*κ^2*Ω*(Real.sin φ)^2 : ℝ) : ℂ) := by
  have hz : (partition (κ*Ω) φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [susceptibility, (full_second _ _).tsum_eq, (full_sum _ _).tsum_eq,
    mul_div_mul_right _ _ hz, ← Complex.ofReal_div]
  congr 1
  field_simp
  ring

/-- CPlimits.tex L2218 gives the raw moment per positive volume at arbitrary θ̄. -/
theorem finite_volume_source (nf : ℕ) (θbar κ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    susceptibility κ Ω (nf * Real.pi + θbar) =
      ((2*κ * (Real.cos (nf * Real.pi + θbar) -
        2*κ*Ω * (Real.sin (nf * Real.pi + θbar))^2) : ℝ) : ℂ) := by
  rw [phased_moment κ _ hΩ]
  congr 1
  ring

/-- Ai:2020ptm#EQ-18, CPlimits.tex L2136–2140, at positive volume for the supplied weights. -/
theorem unphased_moment (κ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    (∑' p, (charge p : ℂ)^2 * (poissonWeight (κ*Ω) p : ℂ)) /
      ((Ω : ℂ) * ∑' p, (poissonWeight (κ*Ω) p : ℂ)) = 2 * (κ : ℂ) := by
  simpa [susceptibility, weighted_zero] using phased_moment κ 0 hΩ

lemma log_slope (t : ℝ) :
    deriv (fun φ => Real.log (partition t φ)) = fun φ => 2*t * (-Real.sin φ) := by
  simp only [partition, Real.log_exp]
  exact funext fun φ => ((Real.hasDerivAt_cos φ).const_mul (2*t)).deriv

theorem mean_log_derivative (t φ : ℝ) :
    mean t φ = -Complex.I * ((deriv (fun θ => Real.log (partition t θ)) φ : ℝ) : ℂ) := by
  have hz : (partition t φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [mean, (full_first _ _).tsum_eq, (full_sum _ _).tsum_eq,
    mul_div_cancel_right₀ _ hz, log_slope]
  push_cast
  ring

theorem connected_moment (κ φ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    susceptibility κ Ω φ - (mean (κ*Ω) φ)^2 / (Ω : ℂ) =
      ((-deriv (deriv (fun θ => Real.log (partition (κ*Ω) θ))) φ / Ω : ℝ) : ℂ) ∧
    -deriv (deriv (fun θ => Real.log (partition (κ*Ω) θ))) φ / Ω = 2*κ*Real.cos φ := by
  have hz : (partition (κ*Ω) φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h2 : deriv (fun θ => 2 * (κ*Ω) * (-Real.sin θ)) φ = 2 * (κ*Ω) * (-Real.cos φ) :=
    (((Real.hasDerivAt_sin φ).neg).const_mul (2*(κ*Ω))).deriv
  rw [log_slope, h2,
    phased_moment κ φ hΩ, mean, (full_first _ _).tsum_eq, (full_sum _ _).tsum_eq,
    mul_div_cancel_right₀ _ hz, mul_pow, Complex.I_sq]
  push_cast
  have hΩ' := Complex.ofReal_ne_zero.mpr hΩ.ne'
  constructor <;> field_simp
  ring

/-! ## Fixed charge and finite symmetric windows

For κ > 0 and Ω > 0 the phase and sector weight cancel at fixed d. Inside a window,
normalize each term by the same positive I₀(2κΩ). The finite denominator need only
be nonzero on a tail to define the volume limit.
-/

theorem fixed_sector (d : ℤ) {κ Ω : ℝ} (hk : 0 < κ) (hΩ : 0 < Ω) :
    0 < Extensions.T001_92.sectorZ d (κ*Ω) ∧
    (d : ℝ)^2 * Extensions.T001_92.sectorZ d (κ*Ω) /
      (Ω * Extensions.T001_92.sectorZ d (κ*Ω)) = (d : ℝ)^2 / Ω := by
  rw [sectorZ_eq_besselI]
  have h := besselI_pos d (by positivity : 0 < 2*(κ*Ω))
  exact ⟨h, mul_div_mul_right _ _ h.ne'⟩

theorem fixed_limit (d : ℤ) :
    Tendsto (fun Ω : ℝ => (d : ℝ)^2 / Ω) atTop (𝓝 0) :=
  tendsto_id.const_div_atTop _

def second (φ : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ d ∈ sectorWindow N, (d : ℂ)^2 * phaseExp φ ^ d * normalized d x

def raw (κ φ : ℝ) (N : ℕ) (Ω : ℝ) : ℂ :=
  second φ N (2 * κ * Ω) / ((Ω : ℂ) * phaseWeightedDen normalized φ N (2 * κ * Ω))

/-- Cancelling I₀ recovers the ratio with the original sector weights. -/
theorem raw_eq_sector_ratio (κ φ : ℝ) (N : ℕ) (Ω : ℝ) :
    raw κ φ N Ω =
      (∑ d ∈ sectorWindow N, (d : ℂ)^2 * phaseExp φ ^ d *
        (Extensions.T001_92.sectorZ d (κ*Ω) : ℂ)) /
      ((Ω : ℂ) * ∑ d ∈ sectorWindow N, phaseExp φ ^ d *
        (Extensions.T001_92.sectorZ d (κ*Ω) : ℂ)) := by
  simp only [raw, second, phaseWeightedDen, normalized, sectorZ_eq_besselI, mul_assoc 2 κ Ω,
    Complex.ofReal_div, ← mul_div_assoc, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (besselI_zero_pos _).ne') _ _

lemma second_limit (φ : ℝ) (N : ℕ) :
    Tendsto (second φ N) atTop (𝓝 (moment2 φ N)) := by
  unfold second moment2
  refine tendsto_finsetSum _ fun d _ => ?_
  simpa only [mul_one] using (normalized_asymptotic.tendsto_one d).const_mul
    ((d : ℂ)^2 * phaseExp φ ^ d)

theorem defined_on_tail {κ : ℝ} (hk : 0 < κ) (φ : ℝ) (N : ℕ) :
    ∀ᶠ Ω : ℝ in atTop, (Ω : ℂ) * phaseWeightedDen normalized φ N (2 * κ * Ω) ≠ 0 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ), (scale_tendsto hk).eventually
    (phaseWeightedDen_eventually_ne_zero normalized_asymptotic φ N)] with Ω hΩ hD
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hΩ.ne') hD

theorem regular_window {κ φ : ℝ} {N : ℕ} (hk : 0 < κ) (h : phaseWindowSum φ N ≠ 0) :
    Tendsto (raw κ φ N) atTop (𝓝 0) := by
  have inv : Tendsto (fun Ω : ℝ => (Ω : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ratio := ((second_limit φ N).div
    (phaseWeightedDen_tendsto_phaseWindowSum normalized_asymptotic φ N) h).comp (scale_tendsto hk)
  have lim := ratio.mul inv
  rw [mul_zero] at lim
  refine lim.congr fun Ω => ?_
  simp only [Function.comp_apply, Pi.div_apply, raw]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem cancelling_window {κ φ : ℝ} {N : ℕ} (hk : 0 < κ) (h : phaseWindowSum φ N = 0) :
    Tendsto (raw κ φ N) atTop (𝓝 (-4 * (κ : ℂ))) := by
  have hm := moment2_ne_zero_of_phaseWindowSum_eq_zero h
  have hd : -(1 / 2 : ℂ) * moment2 φ N ≠ 0 := mul_ne_zero (by norm_num) hm
  have lim := (((second_limit φ N).const_mul (2 * (κ : ℂ))).div
    (mul_phaseWeightedDen_tendsto_subDen normalized_asymptotic h) hd).comp (scale_tendsto hk)
  rw [show (2 * (κ : ℂ)) * moment2 φ N / (-(1/2 : ℂ) * moment2 φ N) = -4 * (κ : ℂ) by
    field_simp; ring] at lim
  refine lim.congr fun Ω => ?_
  simp only [Function.comp_apply, Pi.div_apply, raw, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_assoc (2 * (κ : ℂ)) (Ω : ℂ), mul_div_mul_left _ _
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hk.ne'))]

lemma along {f : ℕ → ℝ → ℂ} {L v : ℂ} (hl : IteratedLimit f atTop atTop L)
    (a M : ℕ) (hv : ∀ k : ℕ, Tendsto (f (a + k * (2*M+1))) atTop (𝓝 v)) :
    L = v := by
  obtain ⟨g, hg, hL⟩ := hl
  have ht : Tendsto (fun k : ℕ => a + k * (2*M+1)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by
      have := Nat.le_mul_of_pos_right k (by omega : 0 < 2*M+1)
      omega⟩
  apply tendsto_nhds_unique (hL.comp ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually hg] with k hk
  exact tendsto_nhds_unique (hv k) hk

/-- Ai:2020ptm#LIMIT-05, CPlimits.tex L2132–2134, extended to arbitrary phases.
For κ > 0, a cancelling cutoff forces two different subsequential limits. -/
theorem volume_first_iff {κ : ℝ} (hk : 0 < κ) (φ : ℝ) (L : ℂ) :
    IteratedLimit (raw κ φ) atTop atTop L ↔ (∀ N, phaseWindowSum φ N ≠ 0) ∧ L = 0 := by
  constructor
  · intro hl
    have hall : ∀ N, phaseWindowSum φ N ≠ 0 := by
      intro M hM
      have hs : strictSum φ (M+1) = 0 := by rwa [strictSum_succ]
      have hzero : strictSum φ (0+1) ≠ 0 := by
        rw [strictSum_succ, phaseWindowSum_eq_zpow]
        simp [sectorWindow]
      have hreg := along (v := 0) hl 0 M (fun k => by
        apply regular_window hk
        rw [← strictSum_succ]
        exact mt (cancellation_repeats hs 0 k).mp hzero)
      have hcan := along (v := -4 * (κ : ℂ)) hl M M (fun k => by
        apply cancelling_window hk
        rw [← strictSum_succ]
        exact (cancellation_repeats hs M k).mpr hs)
      exact (mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0)
        (Complex.ofReal_ne_zero.mpr hk.ne')) (hcan.symm.trans hreg)
    exact ⟨hall, along hl 0 0 fun k => regular_window hk (hall _)⟩
  · rintro ⟨hall, rfl⟩
    exact ⟨fun _ => 0, Eventually.of_forall fun N => regular_window hk (hall N),
      tendsto_const_nhds⟩

theorem cube_root {κ : ℝ} (hk : 0 < κ) :
    ¬ ∃ L, IteratedLimit (raw κ (2 * Real.pi / 3)) atTop atTop L := by
  rintro ⟨L, hl⟩
  apply ((volume_first_iff hk _ L).mp hl).1 1
  simpa using (phaseWindowSum_rat_eq_zero_iff (1 : ℤ) (by decide : 0 < (3 : ℕ))
    (by decide) 1).mpr ⟨by decide, by decide⟩

theorem reference_volume_first {κ φ : ℝ} (hk : 0 < κ) (h : phaseExp φ = 1) :
    IteratedLimit (raw κ φ) atTop atTop 0 := by
  refine (volume_first_iff hk φ 0).mpr ⟨fun N => ?_, rfl⟩
  rw [phaseWindowSum_of_phaseExp_eq_one N h]
  exact_mod_cast (show 2*N+1 ≠ 0 by omega)

/-! ## Subvolume at fixed total charge

Use a = κΩ₁ and b = κΩ₂. The weight for charge j in the first region is
Iⱼ(2a) I_{d−j}(2b). Shift the first factor to take moments.
-/

def kernel (j : ℤ) (a : ℝ) : ℂ := (besselI j (2*a) : ℂ)

theorem kernel_ne_zero (j : ℤ) {a : ℝ} (ha : 0 < a) : kernel j a ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (besselI_pos j (by positivity : 0 < 2*a)).ne'

lemma shift_sum (a b : ℝ) (d r : ℤ) :
    HasSum (fun j : ℤ => kernel (j+r) a * kernel (d-j) b) (kernel (d+r) (a+b)) := by
  have h := (Equiv.addRight r).hasSum_iff.mpr (BesselKernel.split (2*a) (2*b) (d+r))
  unfold kernel
  rw [mul_add]
  refine h.congr_fun fun j => ?_
  change _ = (besselI (j+r) (2*a) : ℂ) * (besselI (d+r-(j+r)) (2*b) : ℂ)
  rw [show d+r-(j+r) = d-j by omega]

theorem split_sum (a b : ℝ) (d : ℤ) :
    HasSum (fun j : ℤ => kernel j a * kernel (d-j) b) (kernel d (a+b)) := by
  simpa only [add_zero] using shift_sum a b d 0

lemma first_shift (j : ℤ) {a : ℝ} (ha : 0 < a) :
    (j : ℂ) * kernel j a = (a : ℂ) * (kernel (j-1) a - kernel (j+1) a) := by
  unfold kernel
  rw [← Complex.ofReal_sub, besselI_recurrence j (by positivity : 0 < 2*a)]
  push_cast
  have h := Complex.ofReal_ne_zero.mpr ha.ne'
  field_simp

lemma second_shift (j : ℤ) {a : ℝ} (ha : 0 < a) :
    (j : ℂ)^2 * kernel j a =
      (a : ℂ) * (kernel (j-1) a + kernel (j+1) a) +
      (a : ℂ)^2 * (kernel (j-2) a - 2*kernel j a + kernel (j+2) a) := by
  have hm := first_shift (j-1) ha
  have hp := first_shift (j+1) ha
  rw [show j-1-1 = j-2 by omega, sub_add_cancel] at hm
  rw [show j+1+1 = j+2 by omega, add_sub_cancel_right] at hp
  push_cast at hm hp
  linear_combination (j : ℂ) * first_shift j ha + (a : ℂ) * hm - (a : ℂ) * hp

def splitNumerator (d : ℤ) (a b : ℝ) : ℂ :=
  (a : ℂ) * (kernel (d-1) (a+b) + kernel (d+1) (a+b)) +
  (a : ℂ)^2 * (kernel (d-2) (a+b) - 2*kernel d (a+b) + kernel (d+2) (a+b))

theorem split_second (d : ℤ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasSum (fun j : ℤ => (j : ℂ)^2 * kernel j a * kernel (d-j) b)
      (splitNumerator d a b) := by
  have h := (((shift_sum a b d (-1)).add (shift_sum a b d 1)).mul_left (a : ℂ)).add
    ((((shift_sum a b d (-2)).sub ((split_sum a b d).mul_left 2)).add
      (shift_sum a b d 2)).mul_left ((a : ℂ)^2))
  simp only [← sub_eq_add_neg] at h
  refine h.congr_fun fun j => ?_
  rw [second_shift j ha]
  ring

def splitMoment (d : ℤ) (a b : ℝ) : ℂ :=
  (∑' j : ℤ, (j : ℂ)^2 * kernel j a * kernel (d-j) b) /
    ∑' j : ℤ, kernel j a * kernel (d-j) b

/-- For a, b > 0 the first region need not be small relative to the finite complement. -/
theorem finite_split (d : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∑' j : ℤ, kernel j a * kernel (d-j) b) ≠ 0 ∧
    splitMoment d a b = splitNumerator d a b / kernel d (a+b) := by
  unfold splitMoment
  rw [(split_sum a b d).tsum_eq, (split_second d ha b).tsum_eq]
  exact ⟨kernel_ne_zero d (add_pos ha hb), rfl⟩

lemma shifted_ratio (d r : ℤ) {κ : ℝ} (hk : 0 < κ) (a : ℝ) :
    Tendsto (fun Ω : ℝ => kernel (d+r) (a+κ*Ω) / kernel d (a+κ*Ω)) atTop (𝓝 1) := by
  have ht : Tendsto (fun Ω : ℝ => 2 * (a + κ * Ω)) atTop atTop :=
    (tendsto_atTop_add_const_left _ a (tendsto_id.const_mul_atTop hk)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)
  have h := ((normalized_asymptotic.tendsto_one (d+r)).div
    (normalized_asymptotic.tendsto_one d) one_ne_zero).comp ht
  rw [div_one] at h
  refine h.congr fun Ω => ?_
  simp only [Function.comp_apply, Pi.div_apply, normalized, Complex.ofReal_div, kernel]
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (besselI_zero_pos _).ne') _ _

/-- For fixed d, κ > 0 and a > 0 the second moment approaches 2a as the complement grows. -/
theorem split_limit (d : ℤ) {κ a : ℝ} (hk : 0 < κ) (ha : 0 < a) :
    Tendsto (fun Ω : ℝ => splitMoment d a (κ*Ω)) atTop (𝓝 (2 * (a : ℂ))) := by
  have hr := fun r => shifted_ratio d r hk a
  have h := (((hr (-1)).add (hr 1)).const_mul (a : ℂ)).add
    ((((hr (-2)).sub ((hr 0).const_mul 2)).add (hr 2)).const_mul ((a : ℂ)^2))
  rw [show (a : ℂ)*(1+1) + (a : ℂ)^2*(1-2*1+1) = 2*a by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
  rw [(finite_split d ha (mul_pos hk hΩ)).2]
  simp only [splitNumerator, add_zero, ← sub_eq_add_neg,
    div_eq_mul_inv]
  ring

/-- Ai:2020ptm#EQ-18, CPlimits.tex L2136–2140. For κ > 0, a fixed positive subvolume
in a fixed total sector recovers the unphased susceptibility as the complement grows. -/
theorem split_susceptibility (d : ℤ) {κ Ω₁ : ℝ} (hk : 0 < κ) (h₁ : 0 < Ω₁) :
    Tendsto (fun Ω₂ : ℝ => splitMoment d (κ*Ω₁) (κ*Ω₂) / (Ω₁ : ℂ))
      atTop (𝓝 (2 * (κ : ℂ))) := by
  have h := (split_limit d hk (mul_pos hk h₁)).div_const (Ω₁ : ℂ)
  rwa [Complex.ofReal_mul, ← mul_assoc, mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr h₁.ne')] at h

/-! ## The angle in the definition

The field-strength contraction is an input to the density normalization.
The gas model takes its integrated value as a function of the two counts.
-/

/-- Ai:2020ptm#DEF-03, CPlimits.tex L2123–2130. -/
def density (contraction : ℝ) : ℝ := contraction / (32 * Real.pi^2)

def theta0 (nf : ℕ) : ℝ := (1 - (-1 : ℝ)^nf) / 2 * Real.pi

theorem unit_phase (nf : ℕ) : phaseExp (theta0 nf + nf * Real.pi) = 1 := by
  apply (phaseExp_eq_one_iff _).mpr
  rcases Nat.even_or_odd nf with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k, ?_⟩
    rw [theta0, (show Even nf from ⟨k, hk⟩).neg_one_pow, hk]
    push_cast
    ring
  · refine ⟨(k : ℤ)+1, ?_⟩
    rw [theta0, (show Odd nf from ⟨k, hk⟩).neg_one_pow, hk]
    push_cast
    ring

/-- Raw moment of the supplied integrated density at the reference angle. -/
def referenceMoment (Q : ℕ × ℕ → ℝ) (nf : ℕ) (κ Ω : ℝ) : ℂ :=
  let φ := theta0 nf + nf * Real.pi
  (∑' p, (Q p : ℂ)^2 * weighted (κ*Ω) φ p) / ((Ω : ℂ) * ∑' p, weighted (κ*Ω) φ p)

theorem reference_contrast (Q : ℕ × ℕ → ℝ) (hQ : ∀ p, Q p = (charge p : ℝ))
    (nf : ℕ) {κ Ω : ℝ} (hk : 0 < κ) (hΩ : 0 < Ω) :
    referenceMoment Q nf κ Ω = 2 * (κ : ℂ) ∧
    IteratedLimit (raw κ (theta0 nf + nf * Real.pi)) atTop atTop 0 := by
  refine ⟨?_, reference_volume_first hk (unit_phase nf)⟩
  simpa only [referenceMoment, hQ, Complex.ofReal_intCast, weighted, unit_phase, one_zpow,
    one_mul] using unphased_moment κ hΩ

def referenceMoment_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_103.referenceMoment"
  kind := .definition
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2123
    lineEnd := 2130
    latexLabel := some "topological:susceptibility"
  }
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .max
  }

def volume_first_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_103.volume_first_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2132
    lineEnd := 2134
  }
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .max
  }

def unphased_moment_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_103.unphased_moment"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2136
    lineEnd := 2140
    latexLabel := some "eq:chi_omega_1"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01", "Ai:2020ptm#ASSUMP-05"]
  validityLimits := ["Ai:2020ptm#LIMIT-01", "Ai:2020ptm#LIMIT-03", "Ai:2020ptm#LIMIT-05"]
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .max
  }

def split_susceptibility_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_103.split_susceptibility"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2136
    lineEnd := 2140
    latexLabel := some "eq:chi_omega_1"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01", "Ai:2020ptm#ASSUMP-05"]
  validityLimits := ["Ai:2020ptm#LIMIT-01", "Ai:2020ptm#LIMIT-03", "Ai:2020ptm#LIMIT-05"]
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .max
  }

end LeanHEP.Topics.StrongCP.Extensions.T001_103
