/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_76
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# T001-83: Sobolev `H²([0, L])` Bloch domain identification and unitary Bloch-Floquet decomposition

Sources:
- `Ai:2024vfa` (`arXiv:2403.00747v1`), `torus.tex:L462-L466` (`#CLAIM-02`) and `L398-L405` (`#EQ-11`)
- `Ai:2024cnp` (`arXiv:2404.16026v2`), `reply_to_recents.tex:L135` (`#CLAIM-06`)

The interval problem fixes a common twist θ and a length L > 0. T001-76
identifies the weak operator graph. Here the H² domain is defined by a
weighted Fourier coefficient condition. The weak image is in L², while
the pointwise conclusions concern the representative and its first derivative.

## Summary of proved results
1. **Bloch domain of the negative second derivative on [0,L]**
   - `InH2BlochCoeff` and `InH2Bloch` require summability over n ∈ ℤ of
     `(1 + (2πn + θ)⁴) * ‖c n‖²`. A finite value of Lean’s totalized
     `tsum` alone would give no convergence test.
   - `inH2BlochCoeff_summable_norm`, `inH2BlochCoeff_summable_freq_norm`: proves `ℓ¹` summability
     of `‖c n‖` and `|k_n| * ‖c n‖` (`k_n = (2πn + θ)/L`) via AM-GM and `∑ (1 + n²)⁻¹ < ∞`.
   - `h2Rep_tendstoUniformly`, `h2RepDeriv_tendstoUniformly`, `h2Rep_hasDerivAt`,
     `h2Rep_continuous`, `h2RepDeriv_continuous`: proves uniform convergence of `ψ` and `ψ'` on
     `ℝ` (hence on `[0, L]`), `C¹` regularity, and termwise differentiation `HasDerivAt ψ (ψ' x) x`.
   - `h2Rep_bloch_traces`: proves exact Bloch boundary-trace matching
     `ψ(L) = phase θ * ψ(0)` and `ψ'(L) = phase θ * ψ'(0)`.
   - For `f` satisfying `InH2Bloch hL θ f`, `h2Rep_ae_eq` gives a representative
     equal to `f` almost everywhere on (0,L]. By `inH2Bloch_iff_exists_weak`,
     the same coefficient condition is equivalent to membership in the weak domain
     `∃ g, weak (twist θ) (f, g)`. Uniqueness of g follows separately from
     T001-76, theorem weak_single_valued.
2. **Unitary Bloch-Floquet decomposition of periodic lattice Hamiltonians over `S¹`:**
   - `shiftL2`, `floquet_shiftL2`: unitary lattice shift on `ℓ²(ℤ, ℂ)` intertwined by `floquet`
     into multiplication by `fourier k θ` on `Angular = L²(AddCircle (2π))`.
     The convention is `(shiftL2 k a) n = a (n - k)`.
   - `bloch_floquet_diagonalization`: for a finite set of shifts `s`, the Floquet transform
     takes `H = periodicLatticeOp s h` to multiplication by `dispersion s h`, the function
     `E(θ) = ∑_{k ∈ s} h k * fourier k θ`. This holds for arbitrary complex h.
     Equality of representatives holds almost everywhere for Haar measure.
   - `periodicLatticeOp_selfAdjoint`: if every `k ∈ s` satisfies both `-k ∈ s` and
     `h (-k) = conj (h k)`, then `E(θ)` is real for every `θ` and
     `⟪H a, b⟫ = ⟪a, H b⟫` for all lattice vectors `a, b`.
   - `floquetMulti`, `periodicMultiBandOp`, `bloch_floquet_multiband_diagonalization`: `N`-band
     unitary Bloch-Floquet transform with matrix action almost everywhere in each
     coordinate. No Hermitian symmetry is required for this identity.
   - `direct_integral_orthogonality`: exact
     orthogonality `⟪a, b⟫ = 0` and vanishing Hamiltonian coupling `⟪a, H b⟫ = 0` between wave
     packets whose transforms vanish almost everywhere outside respective disjoint
     subsets of the circle. This holds for every finite shift sum.

The overlap in `torus.tex` lines 398–405 is distributional. Line 424
(`Ai:2024vfa#LIMIT-03`) discusses the failure of individual states to be
normalizable. The theorems below concern interval and lattice Hilbert spaces.
They leave the four-dimensional gauge-field integral and the delta distribution open.

- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: high`
-/

namespace LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet

open Filter MeasureTheory Set Real Topology
open scoped ComplexConjugate InnerProductSpace lp
open LeanHEP LeanHEP.Topics.StrongCP.BlochBoundary
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions

noncomputable section

/-! ## Section 1: Sobolev `H²([0, L])` Bloch Space and Boundary Traces -/

/-- The nonnegative terms `(1 + (2πn + θ)⁴) ‖c n‖²` must be summable over ℤ. -/
def InH2BlochCoeff (θ : ℝ) (c : ℤ → ℂ) : Prop :=
  Summable fun n : ℤ => (1 + (2 * π * (n : ℝ) + θ) ^ 4) * ‖c n‖ ^ 2

/-- An `L²((0, L])` function lies in the Bloch `H²` domain if its `intervalBasis hL θ`
coefficients satisfy `InH2BlochCoeff`. -/
def InH2Bloch {L : ℝ} (hL : 0 < L) (θ : ℝ) (f : IntervalL2 L) : Prop :=
  InH2BlochCoeff θ (fun n => ⟪intervalBasis hL θ n, f⟫_ℂ)

/-- For L > 0 and coefficients satisfying `InH2BlochCoeff`, the pointwise `C¹` representative `ψ(x) = ∑' n : ℤ, c n * mode L θ n x`. -/
def h2Rep (L θ : ℝ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, c n * mode L θ n x

/-- For L > 0 and coefficients satisfying `InH2BlochCoeff`, the pointwise derivative `ψ'(x) = ∑' n : ℤ, c n * (i * k_n) * mode L θ n x`. -/
def h2RepDeriv (L θ : ℝ) (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, c n * ((frequency L θ n : ℂ) * Complex.I) * mode L θ n x

lemma summable_inv_one_add_sq_int_clean :
    Summable fun n : ℤ => (1 : ℝ) / (1 + (n : ℝ) ^ 2) := by
  have hp : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ := by
    simp [Real.summable_nat_pow_inv]
  have hshift : Summable fun n : ℕ => 2 * ((n + 1 : ℝ) ^ 2)⁻¹ := by
    have h := ((summable_nat_add_iff 1).mpr hp).mul_left 2
    exact h.congr fun n => by push_cast; rfl
  let g : ℤ → ℝ := fun n => (1 : ℝ) / (1 + (n : ℝ) ^ 2)
  have hpos : Summable fun n : ℕ => g (n : ℤ) := by
    refine hshift.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    dsimp only [g]
    rw [Int.cast_natCast, div_le_iff₀ (by positivity)]
    have hmul : 2 * ((n + 1 : ℝ) ^ 2)⁻¹ * (1 + (n : ℝ) ^ 2) =
        2 * (1 + (n : ℝ) ^ 2) / (n + 1 : ℝ) ^ 2 := by ring
    rw [hmul, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hneg : Summable fun n : ℕ => g (-(n + 1 : ℕ)) := by
    refine hshift.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    dsimp only [g]
    have hcast : ((-(n + 1 : ℕ) : ℤ) : ℝ) ^ 2 = ((n : ℝ) + 1) ^ 2 := by push_cast; ring
    rw [hcast, div_le_iff₀ (by positivity)]
    have hmul : 2 * ((n + 1 : ℝ) ^ 2)⁻¹ * (1 + ((n : ℝ) + 1) ^ 2) =
        2 * (1 + ((n : ℝ) + 1) ^ 2) / ((n : ℝ) + 1) ^ 2 := by ring
    rw [hmul, le_div_iff₀ (by positivity)]
    nlinarith
  exact (HasSum.of_nat_of_neg_add_one hpos.hasSum hneg.hasSum).summable

lemma summable_inv_one_add_phase_sq (θ : ℝ) :
    Summable fun n : ℤ => (1 : ℝ) / (1 + (2 * π * (n : ℝ) + θ) ^ 2) := by
  -- For `|n| ≥ N0`, `(2πn + θ)^2 ≥ n^2`, so `1 / (1 + (2πn + θ)^2) ≤ 1 / (1 + n^2)`
  let N0 : ℕ := Nat.ceil (|θ| / π) + 1
  have hbase := summable_inv_one_add_sq_int_clean
  have hfin : Set.Finite {n : ℤ | n.natAbs < N0} := by
    refine (Finset.Icc (-(N0 : ℤ)) (N0 : ℤ)).finite_toSet.subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq] at hn
    simp only [Finset.mem_coe, Finset.mem_Icc]
    omega
  have hle_cof : ∀ᶠ n : ℤ in Filter.cofinite,
      (1 : ℝ) / (1 + (2 * π * (n : ℝ) + θ) ^ 2) ≤ (1 : ℝ) / (1 + (n : ℝ) ^ 2) := by
    filter_upwards [Filter.mem_cofinite.mpr (by simpa only [compl_compl] using hfin : ({n : ℤ | n.natAbs < N0}ᶜ)ᶜ.Finite)] with n hn
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hn
    have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
    have habs_n : (N0 : ℝ) ≤ |(n : ℝ)| := by
      have h1 : (N0 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
      have h2 : (n.natAbs : ℝ) = |(n : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith
    have hθ_le : |θ| ≤ π * |(n : ℝ)| := by
      have h1 : |θ| / π ≤ (Nat.ceil (|θ| / π) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (|θ| / π) : ℝ) ≤ (N0 : ℝ) := by dsimp [N0]; push_cast; linarith
      have h3 : |θ| / π ≤ |(n : ℝ)| := h1.trans (h2.trans habs_n)
      have := mul_le_mul_of_nonneg_left h3 pi_pos.le
      rwa [mul_div_cancel₀ _ pi_ne_zero] at this
    have hge : |(n : ℝ)| ≤ |2 * π * (n : ℝ) + θ| := by
      have htri := abs_sub_abs_le_abs_sub (2 * π * (n : ℝ)) (-θ)
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos pi_pos] at htri
      nlinarith
    have hsq : (n : ℝ) ^ 2 ≤ (2 * π * (n : ℝ) + θ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hge 2
      simpa [sq_abs] using this
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  exact Summable.of_norm_bounded_eventually (g := fun n : ℤ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) hbase
    (hle_cof.mono fun n hn => by rw [Real.norm_of_nonneg (by positivity)]; exact hn)

/-- AM-GM `ℓ¹` summability of `‖c n‖` for every `c` in the Sobolev `H²` Bloch space. -/
theorem inH2BlochCoeff_summable_norm {θ : ℝ} {c : ℤ → ℂ} (hc : InH2BlochCoeff θ c) :
    Summable fun n : ℤ => ‖c n‖ := by
  have hmaj : Summable fun n : ℤ =>
      (1 / 2 : ℝ) * (1 / (1 + (2 * π * (n : ℝ) + θ) ^ 2)) +
      (1 + (2 * π * (n : ℝ) + θ) ^ 4) * ‖c n‖ ^ 2 :=
    ((summable_inv_one_add_phase_sq θ).mul_left (1 / 2)).add hc
  refine hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  set w : ℝ := 2 * π * (n : ℝ) + θ
  have h1pw : 0 < 1 + w ^ 2 := by positivity
  have hw_le : 1 + w ^ 2 ≤ 2 * (1 + w ^ 4) := by nlinarith [sq_nonneg (w ^ 2 - 1)]
  have ham : ‖c n‖ ≤ (1 / 2 : ℝ) * (1 / (1 + w ^ 2)) + (1 / 2 : ℝ) * ((1 + w ^ 2) * ‖c n‖ ^ 2) := by
    have hsq : 0 ≤ (1 / √(1 + w ^ 2) - √(1 + w ^ 2) * ‖c n‖) ^ 2 := sq_nonneg _
    have hsqrt_ne : √(1 + w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1pw).ne'
    have hsq_r : √(1 + w ^ 2) ^ 2 = 1 + w ^ 2 := Real.sq_sqrt h1pw.le
    have hinv_sq : (1 / √(1 + w ^ 2)) ^ 2 = 1 / (1 + w ^ 2) := by
      rw [div_pow, one_pow, hsq_r]
    have hcross : 1 / √(1 + w ^ 2) * (√(1 + w ^ 2) * ‖c n‖) = ‖c n‖ := by
      field_simp [hsqrt_ne]
    nlinarith [hsq, hinv_sq, hsq_r, hcross]
  nlinarith [sq_nonneg ‖c n‖]

/-- AM-GM `ℓ¹` summability of `|frequency L θ n| * ‖c n‖` for every `c` in `H²`. -/
theorem inH2BlochCoeff_summable_freq_norm {L : ℝ} (hL : 0 < L) {θ : ℝ} {c : ℤ → ℂ}
    (hc : InH2BlochCoeff θ c) :
    Summable fun n : ℤ => |frequency L θ n| * ‖c n‖ := by
  have hmaj : Summable fun n : ℤ =>
      (1 / L) * ((1 / 2 : ℝ) * (1 / (1 + (2 * π * (n : ℝ) + θ) ^ 2)) +
        (1 + (2 * π * (n : ℝ) + θ) ^ 4) * ‖c n‖ ^ 2) :=
    (((summable_inv_one_add_phase_sq θ).mul_left (1 / 2)).add hc).mul_left (1 / L)
  refine hmaj.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  unfold frequency
  rw [abs_div, abs_of_pos hL, div_eq_mul_inv, mul_comm _ L⁻¹, mul_assoc, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set w : ℝ := 2 * π * (n : ℝ) + θ
  have h1pw : 0 < 1 + w ^ 2 := by positivity
  have hw_le : w ^ 2 * (1 + w ^ 2) ≤ 2 * (1 + w ^ 4) := by nlinarith [sq_nonneg (w ^ 2 - 1)]
  have ham : |w| * ‖c n‖ ≤
      (1 / 2 : ℝ) * (1 / (1 + w ^ 2)) + (1 / 2 : ℝ) * (w ^ 2 * (1 + w ^ 2) * ‖c n‖ ^ 2) := by
    have hsq : 0 ≤ (1 / √(1 + w ^ 2) - √(1 + w ^ 2) * (|w| * ‖c n‖)) ^ 2 := sq_nonneg _
    have hsqrt_ne : √(1 + w ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1pw).ne'
    have hsq_r : √(1 + w ^ 2) ^ 2 = 1 + w ^ 2 := Real.sq_sqrt h1pw.le
    have hinv_sq : (1 / √(1 + w ^ 2)) ^ 2 = 1 / (1 + w ^ 2) := by
      rw [div_pow, one_pow, hsq_r]
    have hcross : 1 / √(1 + w ^ 2) * (√(1 + w ^ 2) * (|w| * ‖c n‖)) = |w| * ‖c n‖ := by
      field_simp [hsqrt_ne]
    have hsq_w : (|w| * ‖c n‖) ^ 2 = w ^ 2 * ‖c n‖ ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [hsq, hinv_sq, hsq_r, hcross, hsq_w]
  nlinarith [sq_nonneg ‖c n‖]

lemma mode_norm {L : ℝ} (hL : 0 < L) (θ : ℝ) (n : ℤ) (x : ℝ) :
    ‖mode L θ n x‖ = (√L)⁻¹ := by
  rw [mode_formula, norm_mul, norm_mul, phase, Complex.norm_exp_ofReal_mul_I,
    fourier_apply, Circle.norm_coe, mul_one, mul_one, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hL)]

/-- **Uniform convergence of the `H²` Fourier series `ψ` on `ℝ` (hence on `[0, L]`):** -/
theorem h2Rep_tendstoUniformly {L : ℝ} (hL : 0 < L) {θ : ℝ} {c : ℤ → ℂ} (hc : InH2BlochCoeff θ c) :
    TendstoUniformly (fun s : Finset ℤ => fun x : ℝ => ∑ n ∈ s, c n * mode L θ n x)
      (h2Rep L θ c) atTop := by
  have hu : Summable fun n : ℤ => (√L)⁻¹ * ‖c n‖ :=
    (inH2BlochCoeff_summable_norm hc).mul_left (√L)⁻¹
  refine tendstoUniformly_tsum hu fun n x => ?_
  rw [norm_mul, mode_norm hL θ n x, mul_comm]

/-- **Uniform convergence of the differentiated `H²` series `ψ'` on `ℝ` (hence on `[0, L]`):** -/
theorem h2RepDeriv_tendstoUniformly {L : ℝ} (hL : 0 < L) {θ : ℝ} {c : ℤ → ℂ}
    (hc : InH2BlochCoeff θ c) :
    TendstoUniformly
      (fun s : Finset ℤ => fun x : ℝ => ∑ n ∈ s, c n * ((frequency L θ n : ℂ) * Complex.I) * mode L θ n x)
      (h2RepDeriv L θ c) atTop := by
  have hu : Summable fun n : ℤ => (√L)⁻¹ * (|frequency L θ n| * ‖c n‖) :=
    (inH2BlochCoeff_summable_freq_norm hL hc).mul_left (√L)⁻¹
  refine tendstoUniformly_tsum hu fun n x => ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
    mode_norm hL θ n x]
  linarith [le_of_eq (by ring : ‖c n‖ * |frequency L θ n| * (√L)⁻¹ = (√L)⁻¹ * (|frequency L θ n| * ‖c n‖))]

/-- Continuous `C¹` regularity and termwise differentiation `HasDerivAt ψ (ψ' x) x` for every `x : ℝ`. -/
theorem h2Rep_hasDerivAt {L : ℝ} (hL : 0 < L) {θ : ℝ} {c : ℤ → ℂ} (hc : InH2BlochCoeff θ c)
    (x : ℝ) : HasDerivAt (h2Rep L θ c) (h2RepDeriv L θ c x) x := by
  have hu : Summable fun n : ℤ => (√L)⁻¹ * (|frequency L θ n| * ‖c n‖) :=
    (inH2BlochCoeff_summable_freq_norm hL hc).mul_left (√L)⁻¹
  have hg : ∀ (n : ℤ) (y : ℝ),
      HasDerivAt (fun z => c n * mode L θ n z)
        (c n * ((frequency L θ n : ℂ) * Complex.I) * mode L θ n y) y := fun n y => by
    have h := (mode_deriv L θ n y).const_mul (c n)
    convert h using 1; ring
  have hgb : ∀ (n : ℤ) (y : ℝ),
      ‖c n * ((frequency L θ n : ℂ) * Complex.I) * mode L θ n y‖ ≤
        (√L)⁻¹ * (|frequency L θ n| * ‖c n‖) := fun n y => by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      mode_norm hL θ n y]
    linarith [le_of_eq (by ring : ‖c n‖ * |frequency L θ n| * (√L)⁻¹ = (√L)⁻¹ * (|frequency L θ n| * ‖c n‖))]
  have hg0 : Summable fun n : ℤ => c n * mode L θ n 0 := by
    refine Summable.of_norm ?_
    have hu0 : Summable fun n : ℤ => (√L)⁻¹ * ‖c n‖ :=
      (inH2BlochCoeff_summable_norm hc).mul_left (√L)⁻¹
    exact hu0.congr fun n => by rw [norm_mul, mode_norm hL θ n 0, mul_comm]
  exact hasDerivAt_tsum hu hg hgb hg0 x

theorem h2Rep_continuous {L : ℝ} (hL : 0 < L) {θ : ℝ} {c : ℤ → ℂ} (hc : InH2BlochCoeff θ c) :
    Continuous (h2Rep L θ c) :=
  continuous_iff_continuousAt.mpr fun x => (h2Rep_hasDerivAt hL hc x).continuousAt

theorem h2RepDeriv_continuous {L : ℝ} (hL : 0 < L) {θ : ℝ} {c : ℤ → ℂ} (hc : InH2BlochCoeff θ c) :
    Continuous (h2RepDeriv L θ c) := by
  refine (h2RepDeriv_tendstoUniformly hL hc).continuous (Eventually.of_forall fun s => ?_).frequently
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x : ℝ => ∑ n ∈ insert a s, c n * ((frequency L θ n : ℂ) * Complex.I) * mode L θ n x) =
        fun x => c a * ((frequency L θ a : ℂ) * Complex.I) * mode L θ a x +
          ∑ n ∈ s, c n * ((frequency L θ n : ℂ) * Complex.I) * mode L θ n x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    have hm : Continuous (mode L θ a) := by unfold mode; fun_prop
    exact (continuous_const.mul hm).add ih

/-- **Exact Bloch boundary-trace matching on `[0, L]`:**
Every `c` in `InH2BlochCoeff θ` yields `ψ(L) = phase θ * ψ(0)` and `ψ'(L) = phase θ * ψ'(0)`. -/
theorem h2Rep_bloch_traces {L : ℝ} (hL : 0 < L) {θ : ℝ} {c : ℤ → ℂ} (_hc : InH2BlochCoeff θ c) :
    h2Rep L θ c L = phase θ * h2Rep L θ c 0 ∧
    h2RepDeriv L θ c L = phase θ * h2RepDeriv L θ c 0 := by
  have hmodeL : ∀ n : ℤ, mode L θ n L = phase θ * mode L θ n 0 := fun n => by
    have h := (twist_iff θ (eigenstate L θ n)).mp (bloch_eigenstate hL θ n).1
    exact h.1
  constructor
  · unfold h2Rep
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [hmodeL n]; ring
  · unfold h2RepDeriv
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [hmodeL n]; ring

/-- Every `f ∈ InH2Bloch hL θ` agrees a.e. on `(0, L]` with its canonical `C¹` Bloch representative `h2Rep`. -/
theorem h2Rep_ae_eq {L : ℝ} (hL : 0 < L) {θ : ℝ} {f : IntervalL2 L} (hf : InH2Bloch hL θ f) :
    let c : ℤ → ℂ := fun n => ⟪intervalBasis hL θ n, f⟫_ℂ
    f =ᵐ[volume.restrict (Ioc 0 L)] h2Rep L θ c := by
  intro c
  have hcont : Continuous (h2Rep L θ c) := h2Rep_continuous hL hf
  let g : IntervalL2 L := (continuous_mem hcont.continuousOn).toLp _
  have hg_ae : g =ᵐ[volume.restrict (Ioc 0 L)] h2Rep L θ c := (continuous_mem hcont.continuousOn).coeFn_toLp
  have hcoeff : ∀ m : ℤ, ⟪intervalBasis hL θ m, g⟫_ℂ = c m := fun m => by
    -- The integrated norms sum to ∑ ‖c n‖, so integration commutes with the series.
    have hpair := pairing_eq_inner hL (basis_ae hL θ m) hg_ae
    rw [← hpair, pairing, intervalIntegral.integral_of_le hL.le]
    have hint_eq : (∫ x in Ioc 0 L, conj (mode L θ m x) * h2Rep L θ c x) =
        ∑' n : ℤ, ∫ x in Ioc 0 L, conj (mode L θ m x) * (c n * mode L θ n x) := by
      have hterm_int : ∀ n : ℤ, Integrable (fun x => conj (mode L θ m x) * (c n * mode L θ n x))
          (volume.restrict (Ioc 0 L)) := fun n => by
        have hcm : Continuous fun x => conj (mode L θ m x) * (c n * mode L θ n x) := by
          unfold mode; fun_prop
        exact (hcm.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hbound : Summable fun n : ℤ => ∫ x in Ioc 0 L, ‖conj (mode L θ m x) * (c n * mode L θ n x)‖ := by
        have hconst : ∀ n : ℤ, (∫ x in Ioc 0 L, ‖conj (mode L θ m x) * (c n * mode L θ n x)‖) = ‖c n‖ := fun n => by
          have hpt : ∀ x : ℝ, ‖conj (mode L θ m x) * (c n * mode L θ n x)‖ = (1 / L) * ‖c n‖ := fun x => by
            rw [norm_mul, norm_mul, RCLike.norm_conj, mode_norm hL θ m x, mode_norm hL θ n x]
            have hsq : (√L)⁻¹ * (√L)⁻¹ = 1 / L := by
              rw [← mul_inv, Real.mul_self_sqrt hL.le, one_div]
            linear_combination ‖c n‖ * hsq
          simp_rw [hpt]
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hL.le, sub_zero]
          field_simp [hL.ne']
        simp_rw [hconst]
        exact inH2BlochCoeff_summable_norm hf
      have hsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hterm_int hbound
      rw [hsum_eq]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      unfold h2Rep
      rw [← tsum_mul_left]
    rw [hint_eq]
    have hterm_val : ∀ n : ℤ, (∫ x in Ioc 0 L, conj (mode L θ m x) * (c n * mode L θ n x)) =
        if n = m then c m else 0 := fun n => by
      have hpull : (∫ x in Ioc 0 L, conj (mode L θ m x) * (c n * mode L θ n x)) =
          c n * ∫ x in Ioc 0 L, conj (mode L θ m x) * mode L θ n x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hpull]
      have horth : (∫ x in Ioc 0 L, conj (mode L θ m x) * mode L θ n x) =
          ⟪intervalBasis hL θ m, intervalBasis hL θ n⟫_ℂ := by
        have := pairing_eq_inner hL (basis_ae hL θ m) (basis_ae hL θ n)
        rwa [pairing, intervalIntegral.integral_of_le hL.le] at this
      rw [horth, orthonormal_iff_ite.mp (intervalBasis hL θ).orthonormal]
      split_ifs with hmn hnm
      · subst hmn; ring
      · exact absurd hmn.symm hnm
      · exact absurd (Eq.symm ‹n = m›) hmn
      · ring
    simp_rw [hterm_val]
    rw [tsum_ite_eq]
  have hfg : f = g := by
    apply (intervalBasis hL θ).repr.injective
    apply lp.ext; funext m
    rw [(intervalBasis hL θ).repr_apply_apply, (intervalBasis hL θ).repr_apply_apply, hcoeff m]
  exact hfg ▸ hg_ae

/-- **Sobolev `H²` domain equivalence with the `T001-76` self-adjoint Bloch graph domain:**
`InH2Bloch hL θ f ↔ ∃ g, weak (twist θ) (f, g)` (and when it holds, `g` is unique). -/
theorem inH2Bloch_iff_exists_weak {L : ℝ} (hL : 0 < L) (θ : ℝ) (f : IntervalL2 L) :
    InH2Bloch hL θ f ↔ ∃ g : IntervalL2 L, weak (twist θ) (f, g) := by
  have hL4 : 0 < L ^ 4 := pow_pos hL 4
  constructor
  · intro hf
    let cg : ℤ → ℂ := fun n => (energy L θ n : ℂ) * ⟪intervalBasis hL θ n, f⟫_ℂ
    have hmem : Memℓp cg 2 := by
      apply memℓp_gen
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      have hmaj : Summable fun n : ℤ =>
          (1 / L ^ 4) * ((1 + (2 * π * (n : ℝ) + θ) ^ 4) * ‖⟪intervalBasis hL θ n, f⟫_ℂ‖ ^ 2) :=
        hf.mul_left (1 / L ^ 4)
      refine hmaj.of_nonneg_of_le (fun _ => sq_nonneg _) fun n => ?_
      dsimp only [cg]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, energy, frequency]
      have heq : (((2 * π * (n : ℝ) + θ) / L) ^ 2) ^ 2 = (1 / L ^ 4) * (2 * π * (n : ℝ) + θ) ^ 4 := by
        field_simp [hL.ne']
      rw [heq, mul_assoc]
      have hle : (2 * π * (n : ℝ) + θ) ^ 4 ≤ 1 + (2 * π * (n : ℝ) + θ) ^ 4 := by linarith
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (by positivity)
    let g : IntervalL2 L := (intervalBasis hL θ).repr.symm ⟨cg, hmem⟩
    refine ⟨g, (weak_twist_iff hL θ (f, g)).mpr fun n => ?_⟩
    rw [← (intervalBasis hL θ).repr_apply_apply]
    dsimp only [g]
    rw [LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨g, hg⟩
    have hsol : solution hL θ f g := (weak_twist_iff hL θ (f, g)).mp hg
    have hf2 : Summable fun n : ℤ => ‖⟪intervalBasis hL θ n, f⟫_ℂ‖ ^ 2 :=
      (intervalBasis hL θ).summable_norm_inner_sq f
    have hg2 : Summable fun n : ℤ => ‖⟪intervalBasis hL θ n, g⟫_ℂ‖ ^ 2 :=
      (intervalBasis hL θ).summable_norm_inner_sq g
    have hsum : Summable fun n : ℤ =>
        ‖⟪intervalBasis hL θ n, f⟫_ℂ‖ ^ 2 + L ^ 4 * ‖⟪intervalBasis hL θ n, g⟫_ℂ‖ ^ 2 :=
      hf2.add (hg2.mul_left (L ^ 4))
    refine hsum.congr fun n => ?_
    rw [hsol n, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, energy, frequency]
    have hLne : L ≠ 0 := hL.ne'
    field_simp [hLne]

/-! ## Section 2: Unitary Bloch-Floquet Decomposition Over `S¹ = AddCircle (2π)` -/

local instance twoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Unitary lattice shift `(shiftL2 k a) n = a (n - k)` on `ℓ²(ℤ, ℂ)`. -/
def shiftL2 (k : ℤ) : ℓ²(ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ) :=
  let E : ℓ²(ℤ, ℂ) ≃ₗ[ℂ] ℓ²(ℤ, ℂ) :=
    { toFun := fun a => ⟨fun n => a (n - k), by
        apply memℓp_gen
        have ha : Summable fun m : ℤ => ‖a m‖ ^ (2 : ENNReal).toReal :=
          (lp.memℓp a).summable (by norm_num)
        exact ha.comp_injective (fun m₁ m₂ h => by omega)⟩
      invFun := fun a => ⟨fun n => a (n + k), by
        apply memℓp_gen
        have ha : Summable fun m : ℤ => ‖a m‖ ^ (2 : ENNReal).toReal :=
          (lp.memℓp a).summable (by norm_num)
        exact ha.comp_injective (fun m₁ m₂ h => by omega)⟩
      left_inv := fun a => by apply lp.ext; funext n; change a (n + k - k) = a n; rw [add_sub_cancel_right]
      right_inv := fun a => by apply lp.ext; funext n; change a (n - k + k) = a n; rw [sub_add_cancel]
      map_add' := fun a b => by
        apply lp.ext; funext n
        change (a + b) (n - k) = a (n - k) + b (n - k)
        rw [lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c a => by
        apply lp.ext; funext n
        change (c • a) (n - k) = c * a (n - k)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] }
  LinearIsometryEquiv.ofBounds E
    (fun a => by
      have hnorm : ∀ y : ℓ²(ℤ, ℂ), ‖y‖ ^ 2 = ∑' m : ℤ, ‖y m‖ ^ 2 := fun y => by
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
      have hsq : ‖E a‖ ^ 2 = ‖a‖ ^ 2 := by
        rw [hnorm (E a), hnorm a]
        exact (Equiv.subRight k).tsum_eq (fun m : ℤ => ‖a m‖ ^ 2)
      nlinarith [norm_nonneg (E a), norm_nonneg a])
    (fun a => by
      have hnorm : ∀ y : ℓ²(ℤ, ℂ), ‖y‖ ^ 2 = ∑' m : ℤ, ‖y m‖ ^ 2 := fun y => by
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
      have hsq : ‖E.symm a‖ ^ 2 = ‖a‖ ^ 2 := by
        rw [hnorm (E.symm a), hnorm a]
        exact (Equiv.addRight k).tsum_eq (fun m : ℤ => ‖a m‖ ^ 2)
      nlinarith [norm_nonneg (E.symm a), norm_nonneg a])

lemma shiftL2_apply (k : ℤ) (a : ℓ²(ℤ, ℂ)) (n : ℤ) : shiftL2 k a n = a (n - k) := rfl

lemma shiftL2_single (k m : ℤ) (c : ℂ) :
    shiftL2 k (lp.single 2 m c) = lp.single 2 (m + k) c := by
  apply lp.ext; funext n
  rw [shiftL2_apply, lp.single_apply, lp.single_apply]
  by_cases h : n = m + k
  · subst h; simp
  · have h' : n - k ≠ m := by omega
    rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne h]

lemma shiftL2_inner_adj (k : ℤ) (a b : ℓ²(ℤ, ℂ)) :
    ⟪shiftL2 k a, b⟫_ℂ = ⟪a, shiftL2 (-k) b⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have heq := (Equiv.addRight k).tsum_eq (fun n : ℤ => ⟪shiftL2 k a n, b n⟫_ℂ)
  rw [← heq]
  refine tsum_congr fun n => ?_
  change ⟪a (n + k - k), b (n + k)⟫_ℂ = ⟪a n, b (n - -k)⟫_ℂ
  rw [add_sub_cancel_right, sub_neg_eq_add]

lemma mulAng_mem (m : C(AddCircle (2 * π), ℂ)) (f : Angular) :
    MemLp (fun θ => m θ * f θ) 2 AddCircle.haarAddCircle :=
  ((Lp.memLp f).const_mul (‖m‖ : ℂ)).of_le
    (m.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun θ => by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg m)]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm m θ) (norm_nonneg _))

/-- Multiplication by `m : C(AddCircle (2π), ℂ)` on `Angular = L²(AddCircle (2π))`. -/
def mulAng (m : C(AddCircle (2 * π), ℂ)) : Angular →L[ℂ] Angular :=
  let F : Angular →ₗ[ℂ] Angular :=
    { toFun := fun f => (mulAng_mem m f).toLp _
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(mulAng_mem m (f + g)).coeFn_toLp,
          Lp.coeFn_add ((mulAng_mem m f).toLp _) ((mulAng_mem m g).toLp _),
          (mulAng_mem m f).coeFn_toLp, (mulAng_mem m g).coeFn_toLp, Lp.coeFn_add f g] with θ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(mulAng_mem m (c • f)).coeFn_toLp, Lp.coeFn_smul c ((mulAng_mem m f).toLp _),
          (mulAng_mem m f).coeFn_toLp, Lp.coeFn_smul c f] with θ h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
  LinearMap.mkContinuous F ‖m‖ fun f => by
    have hae : ∀ᵐ θ ∂AddCircle.haarAddCircle, ‖(F f) θ‖ ≤ ‖((‖m‖ : ℂ) • f) θ‖ := by
      filter_upwards [(mulAng_mem m f).coeFn_toLp, Lp.coeFn_smul (‖m‖ : ℂ) f] with θ hθ hsm
      change ‖((mulAng_mem m f).toLp _) θ‖ ≤ ‖((‖m‖ : ℂ) • f) θ‖
      rw [hθ, hsm, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (norm_nonneg m)]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm m θ) (norm_nonneg _)
    have h1 : ‖F f‖ ≤ ‖(‖m‖ : ℂ) • f‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg m)] at h1
    exact h1

lemma mulAng_ae (m : C(AddCircle (2 * π), ℂ)) (f : Angular) :
    mulAng m f =ᵐ[AddCircle.haarAddCircle] fun θ => m θ * f θ :=
  (mulAng_mem m f).coeFn_toLp

/-- **Bloch-Floquet shift intertwining:**
`floquet (shiftL2 k a)` equals fiberwise multiplication `θ ↦ fourier k θ * floquet a θ` a.e. -/
theorem floquet_shiftL2 (k : ℤ) (a : ℓ²(ℤ, ℂ)) :
    floquet (shiftL2 k a) = mulAng (fourier k) (floquet a) := by
  let L₁ : ℓ²(ℤ, ℂ) →L[ℂ] Angular :=
    floquet.toLinearIsometry.toContinuousLinearMap.comp (shiftL2 k).toLinearIsometry.toContinuousLinearMap
  let L₂ : ℓ²(ℤ, ℂ) →L[ℂ] Angular :=
    (mulAng (fourier k)).comp floquet.toLinearIsometry.toContinuousLinearMap
  change L₁ a = L₂ a
  have hsingle : ∀ m : ℤ, L₁ (lp.single 2 m 1) = L₂ (lp.single 2 m 1) := fun m => by
    change floquet (shiftL2 k (lp.single 2 m 1)) = mulAng (fourier k) (floquet (lp.single 2 m 1))
    rw [shiftL2_single]
    apply Lp.ext
    filter_upwards [single_mode (m + k), mulAng_ae (fourier k) (floquet (lp.single 2 m 1)),
      single_mode m] with θ h1 h2 h3
    rw [h1, h2, h3, fourier_add, mul_comm]
  -- Extend from `lp.single 2 m 1` to all `a ∈ ℓ²(ℤ, ℂ)` via `fourierBasis.hasSum_repr`!
  have hsum : HasSum (fun m : ℤ => a m • lp.single 2 m (1 : ℂ)) a := by
    have h := wave_packet a
    have h' := h.map floquet.symm.toLinearIsometry.toContinuousLinearMap
      floquet.symm.continuous
    rw [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.symm_apply_apply] at h'
    refine h'.congr_fun fun m => ?_
    simp only [Function.comp_apply, floquet, LinearIsometryEquiv.symm_symm, map_smul]
    congr 1
    rw [← coe_fourierBasis]
    exact ((fourierBasis (T := 2 * π)).repr_self m).symm
  have h1 : HasSum (fun m : ℤ => a m • L₂ (lp.single 2 m 1)) (L₁ a) :=
    (hsum.map L₁ L₁.continuous).congr_fun fun m => by
      simp only [Function.comp_apply, map_smul, hsingle m]
  have h2 : HasSum (fun m : ℤ => a m • L₂ (lp.single 2 m 1)) (L₂ a) :=
    (hsum.map L₂ L₂.continuous).congr_fun fun m => by
      simp only [Function.comp_apply, map_smul]
  exact h1.unique h2

/-- Finite-range periodic lattice Hamiltonian `H = ∑_{k ∈ s} h k • shiftL2 k` on `ℓ²(ℤ, ℂ)`. -/
def periodicLatticeOp (s : Finset ℤ) (h : ℤ → ℂ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  ∑ k ∈ s, h k • (shiftL2 k).toLinearIsometry.toContinuousLinearMap

/-- Continuous Bloch band dispersion `E(θ) = ∑_{k ∈ s} h k * fourier k θ` on `S¹ = AddCircle (2π)`. -/
def dispersion (s : Finset ℤ) (h : ℤ → ℂ) : C(AddCircle (2 * π), ℂ) :=
  ∑ k ∈ s, h k • fourier k

/-- **Unitary Bloch-Floquet diagonalization (1-band periodic lattice Hamiltonian):**
`floquet (H a) =ᵐ[haarAddCircle] fun θ => E(θ) * floquet a θ`. -/
theorem bloch_floquet_diagonalization (s : Finset ℤ) (h : ℤ → ℂ) (a : ℓ²(ℤ, ℂ)) :
    floquet (periodicLatticeOp s h a) = mulAng (dispersion s h) (floquet a) ∧
    floquet (periodicLatticeOp s h a) =ᵐ[AddCircle.haarAddCircle]
      fun θ => dispersion s h θ * floquet a θ := by
  have heq : floquet (periodicLatticeOp s h a) = mulAng (dispersion s h) (floquet a) := by
    unfold periodicLatticeOp
    rw [sum_apply, map_sum]
    have hmul_sum : ∀ t : Finset ℤ,
        mulAng (∑ k ∈ t, h k • fourier k) (floquet a) =
          ∑ k ∈ t, h k • mulAng (fourier k) (floquet a) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        apply Lp.ext
        filter_upwards [mulAng_ae 0 (floquet a), Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle] with θ h1 h2
        rw [h1, h2]; simp
      | @insert k t hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
        apply Lp.ext
        filter_upwards [mulAng_ae (h k • fourier k + ∑ j ∈ t, h j • fourier j) (floquet a),
          Lp.coeFn_add (h k • mulAng (fourier k) (floquet a)) (mulAng (∑ j ∈ t, h j • fourier j) (floquet a)),
          Lp.coeFn_smul (h k) (mulAng (fourier k) (floquet a)),
          mulAng_ae (fourier k) (floquet a),
          mulAng_ae (∑ j ∈ t, h j • fourier j) (floquet a)] with θ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5]
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
        ring
    rw [dispersion, hmul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_apply, map_smul, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, floquet_shiftL2]
  exact ⟨heq, heq ▸ mulAng_ae (dispersion s h) (floquet a)⟩

/-- Real-valuedness of `dispersion` and self-adjointness of `periodicLatticeOp` under Hermitian
hopping symmetry `∀ k ∈ s, -k ∈ s ∧ h (-k) = conj (h k)`. -/
theorem periodicLatticeOp_selfAdjoint {s : Finset ℤ} {h : ℤ → ℂ}
    (hsym : ∀ k ∈ s, -k ∈ s ∧ h (-k) = conj (h k)) :
    (∀ θ : AddCircle (2 * π), conj (dispersion s h θ) = dispersion s h θ) ∧
    (∀ a b : ℓ²(ℤ, ℂ), ⟪periodicLatticeOp s h a, b⟫_ℂ = ⟪a, periodicLatticeOp s h b⟫_ℂ) := by
  have hneg_bij : ∀ (F : ℤ → ℂ), (∑ k ∈ s, F (-k)) = ∑ k ∈ s, F k := fun F => by
    refine Finset.sum_nbij (fun k => -k) (fun k hk => (hsym k hk).1)
      (fun _ _ _ _ h => neg_inj.mp h) (fun k hk => ⟨-k, (hsym k hk).1, neg_neg k⟩)
      (fun _ _ => rfl)
  constructor
  · intro θ
    unfold dispersion
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul]
    rw [← hneg_bij (fun k => h k * fourier k θ)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hsym k hk).2]
    have hconj : conj (fourier k θ) = fourier (-k) θ := by
      rw [fourier_apply, fourier_apply, neg_smul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
    rw [hconj]
  · intro a b
    unfold periodicLatticeOp
    simp only [sum_apply, smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [← hneg_bij (fun k => h k * ⟪a, shiftL2 k b⟫_ℂ)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(hsym k hk).2, shiftL2_inner_adj]

/-! ### Multi-Band (`Fin N`) Bloch-Floquet Fiber Decomposition -/

/-- `N`-band Hilbert space `PiLp 2 (fun _ : Fin N => ℓ²(ℤ, ℂ))`. -/
abbrev MultiBandL2 (N : ℕ) := PiLp 2 (fun _ : Fin N => ℓ²(ℤ, ℂ))

/-- `N`-band fiber space `PiLp 2 (fun _ : Fin N => Angular)` over `S¹ = AddCircle (2π)`. -/
abbrev MultiBandAngular (N : ℕ) := PiLp 2 (fun _ : Fin N => Angular)

/-- Unitary `N`-band Bloch-Floquet transform `MultiBandL2 N ≃ₗᵢ[ℂ] MultiBandAngular N`. -/
def floquetMulti (N : ℕ) : MultiBandL2 N ≃ₗᵢ[ℂ] MultiBandAngular N :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ => WithLp.toLp 2 (fun i => floquet (ψ i))
      invFun := fun φ => WithLp.toLp 2 (fun i => floquet.symm (φ i))
      left_inv := fun ψ => by ext i; simp
      right_inv := fun φ => by ext i; simp
      map_add' := fun ψ₁ ψ₂ => by ext i; simp
      map_smul' := fun c ψ => by ext i; simp }
    (fun ψ => by
      change ‖WithLp.toLp 2 (fun i : Fin N => floquet (ψ i))‖ ≤ ‖ψ‖
      have hsq : ‖WithLp.toLp 2 (fun i : Fin N => floquet (ψ i))‖ ^ 2 = ‖ψ‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ => by simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin N => floquet (ψ i))), norm_nonneg ψ])
    (fun φ => by
      change ‖WithLp.toLp 2 (fun i : Fin N => floquet.symm (φ i))‖ ≤ ‖φ‖
      have hsq : ‖WithLp.toLp 2 (fun i : Fin N => floquet.symm (φ i))‖ ^ 2 = ‖φ‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ => by simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin N => floquet.symm (φ i))), norm_nonneg φ])

/-- Periodic `N`-band lattice Hamiltonian `(H ψ)_i = ∑_j ∑_{k ∈ s} h_{k, i, j} S_k ψ_j`. -/
def periodicMultiBandOp {N : ℕ} (s : Finset ℤ) (h : ℤ → Fin N → Fin N → ℂ)
    (ψ : MultiBandL2 N) : MultiBandL2 N :=
  WithLp.toLp 2 fun i => ∑ j : Fin N, periodicLatticeOp s (fun k => h k i j) (ψ j)

/-- Fiberwise `N × N` Bloch matrix entry `H_θ(i, j) = ∑_{k ∈ s} h_{k, i, j} e^{i k θ}`. -/
def fiberMatrix {N : ℕ} (s : Finset ℤ) (h : ℤ → Fin N → Fin N → ℂ) (i j : Fin N) :
    C(AddCircle (2 * π), ℂ) :=
  dispersion s (fun k => h k i j)

/-- **Multi-band Bloch-Floquet fiberwise decomposition:**
Under `floquetMulti N`, the periodic `N`-band lattice Hamiltonian acts fiberwise by the
`N × N` Bloch matrix `H_θ(i, j)` at a.e. `θ ∈ S¹`. -/
theorem bloch_floquet_multiband_diagonalization {N : ℕ} (s : Finset ℤ)
    (h : ℤ → Fin N → Fin N → ℂ) (ψ : MultiBandL2 N) (i : Fin N) :
    (floquetMulti N (periodicMultiBandOp s h ψ)) i =ᵐ[AddCircle.haarAddCircle]
      fun θ => ∑ j : Fin N, fiberMatrix s h i j θ * ((floquetMulti N ψ) j) θ := by
  have hstep : (floquetMulti N (periodicMultiBandOp s h ψ)) i =
      ∑ j : Fin N, mulAng (fiberMatrix s h i j) ((floquetMulti N ψ) j) := by
    change floquet (∑ j : Fin N, periodicLatticeOp s (fun k => h k i j) (ψ j)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (bloch_floquet_diagonalization s (fun k => h k i j) (ψ j)).1
  rw [hstep]
  have hae_sum : ∀ (t : Finset (Fin N)),
      (∑ j ∈ t, mulAng (fiberMatrix s h i j) ((floquetMulti N ψ) j)) =ᵐ[AddCircle.haarAddCircle]
        fun θ => ∑ j ∈ t, fiberMatrix s h i j θ * ((floquetMulti N ψ) j) θ := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle] with θ _
      simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (mulAng (fiberMatrix s h i a) ((floquetMulti N ψ) a))
          (∑ j ∈ t, mulAng (fiberMatrix s h i j) ((floquetMulti N ψ) j)),
        mulAng_ae (fiberMatrix s h i a) ((floquetMulti N ψ) a), ih] with θ h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
  exact hae_sum Finset.univ

/-! ### Direct-Integral Fiber Orthogonality (`Ai:2024vfa#EQ-11`) -/

/-- **Direct-integral orthogonality across disjoint `θ`-bands (`Ai:2024vfa#EQ-11`):**
Wave packets `a, b ∈ ℓ²(ℤ, ℂ)` whose Bloch-Floquet transforms vanish a.e. outside disjoint
frequency sets `A, B ⊆ AddCircle (2π)` are strictly orthogonal (`⟪a, b⟫_ℂ = 0`) and have
strictly vanishing Hamiltonian matrix element (`⟪a, H b⟫_ℂ = 0`) for every periodic lattice
Hamiltonian `H = periodicLatticeOp s h`. -/
theorem direct_integral_orthogonality {A B : Set (AddCircle (2 * π))} (hAB : Disjoint A B)
    {a b : ℓ²(ℤ, ℂ)}
    (ha : ∀ᵐ θ ∂AddCircle.haarAddCircle, θ ∉ A → floquet a θ = 0)
    (hb : ∀ᵐ θ ∂AddCircle.haarAddCircle, θ ∉ B → floquet b θ = 0) :
    ⟪a, b⟫_ℂ = 0 ∧
    ∀ (s : Finset ℤ) (h : ℤ → ℂ), ⟪a, periodicLatticeOp s h b⟫_ℂ = 0 := by
  constructor
  · rw [← floquet.inner_map_map, L2.inner_def]
    have hzero : (fun θ => ⟪floquet a θ, floquet b θ⟫_ℂ) =ᵐ[AddCircle.haarAddCircle] fun _ => (0 : ℂ) := by
      filter_upwards [ha, hb] with θ hθa hθb
      by_cases hθ : θ ∈ A
      · have hnotB : θ ∉ B := Set.disjoint_left.mp hAB hθ
        rw [hθb hnotB, inner_zero_right]
      · rw [hθa hθ, inner_zero_left]
    rw [integral_congr_ae hzero, integral_zero]
  · intro s h
    rw [← floquet.inner_map_map, L2.inner_def]
    have hdiag := (bloch_floquet_diagonalization s h b).2
    have hzero : (fun θ => ⟪floquet a θ, floquet (periodicLatticeOp s h b) θ⟫_ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun _ => (0 : ℂ) := by
      filter_upwards [ha, hb, hdiag] with θ hθa hθb hθd
      rw [hθd]
      by_cases hθ : θ ∈ A
      · have hnotB : θ ∉ B := Set.disjoint_left.mp hAB hθ
        rw [hθb hnotB, mul_zero, inner_zero_right]
      · rw [hθa hθ, inner_zero_left]
    rw [integral_congr_ae hzero, integral_zero]

/-! ## Section 3: Provenance Records -/

def t001_83_sobolev_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet.inH2Bloch_iff_exists_weak"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 462
    lineEnd := 466
    latexLabel := some "product:function:phase2"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-06", "Ai:2024vfa#ASSUMP-07"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

def t001_83_claim06_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-06"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet.h2Rep_bloch_traces"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 135
    lineEnd := 135
  }
  assumptions := ["Ai:2024cnp#ASSUMP-08", "Ai:2024cnp#ASSUMP-09"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

def t001_83_floquet_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet.direct_integral_orthogonality"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 398
    lineEnd := 405
    latexLabel := some "prod:nonnormalizable"
  }
  assumptions := ["Ai:2024vfa#ASSUMP-08"]
  validityLimits := ["Ai:2024vfa#LIMIT-01", "Ai:2024vfa#LIMIT-03"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

end

end LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet
