/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_60
import LeanHEP.Topics.StrongCP.Defs.SectorPartition

/-!
# T001-70: Linear-in-Ω small-volume classification and `PhaseFactorizedSectorModel` bridge

Source: `Ai:2022htq` (`arXiv:2205.15093v1`), `CP_proceedings_arxiv.tex:L135-L149`
(`#EQ-01`, `#EQ-02`), and `Ai:2024cnp` (`arXiv:2404.16026v2`), `cpconservation.tex:L644-L656`
(`#EQ-14`, `#ASSUMP-06`).

## Results

1. **Relaxed complex linear-in-`Ω` ansatz (`LinearAnsatzC`)**: Relaxing `T001-60`'s
   `g n Ω = Ω^|n| · f n (Ω²)` to `g n Ω = Ω^|n| · h n Ω` with each `h n` differentiable within
   `[0, ∞)` at `0` removes the `Ω²`-parity obstruction at `n = 0`. Together with subvolume
   convolution, absolute slice summability, `h 0 0 = 1`, and `SlopeDominatedC`, this
   bidirectionally characterizes the three-parameter family
   `expTwoMode c A B n Ω = exp (c Ω) · twoMode A B Ω n` on `Ω ≥ 0` (`expTwoMode_iff`).
2. **Real symmetric linear-in-`Ω` ansatz (`LinearAnsatz`)**: For real symmetric weights
   `g n Ω = Ω^|n| · h |n| Ω`, the same hypotheses bidirectionally characterize the
   two-parameter family `expBessel c β n Ω = exp (c Ω) · I_n(2βΩ)` on `Ω ≥ 0` (`expBessel_iff`).
3. **Bridge to `PhaseFactorizedSectorModel` (`Ai:2022htq#EQ-01`)**:
   - Under `ComplexAnsatz` (`T001-60`), `g` factors through a `PhaseFactorizedSectorModel` on
     `Ω ≥ 0` iff `f (-1) 0 = conj (f 1 0)` (`complexAnsatz_phaseFactorized_iff`).
   - Under `LinearAnsatzC`, `g` factors through a `PhaseFactorizedSectorModel` on `Ω ≥ 0` iff
     `(derivWithin (h 0) (Ici 0) 0).im = 0 ∧ h (-1) 0 = conj (h 1 0)`
     (`linearAnsatzC_phaseFactorized_iff`).
   - Sharpness witnesses show neither condition alone suffices (`imagShift_not_phaseFactorized`,
     `ratioModel_not_phaseFactorized`).

**Scope.** Subvolume convolution, absolute slice summability, slope domination, and the
small-volume ansatz are inputs. Continuum instanton derivations and analyticity derivations
remain separate.

- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: medium`
-/

namespace LeanHEP.Topics.StrongCP.LinearSmallVolume

open Filter Topology Set
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.GenFun
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.SmallVolume
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open LeanHEP.Topics.StrongCP.SubvolumeConvolution

noncomputable section

/-! ## Part 1: Linear-in-`Ω` complex ansatz and `expTwoMode` classification -/

/-- Relaxed complex small-volume ansatz without `Ω²`-parity:
`g n Ω = Ω^|n| · h n Ω` for `Ω ≥ 0`. -/
def LinearAnsatzC (g h : ℤ → ℝ → ℂ) : Prop :=
  ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = (Ω : ℂ) ^ n.natAbs * h n Ω

/-- Right slope of `g n` at `0` under `LinearAnsatzC g h`:
`derivWithin (h 0) (Ici 0) 0` at `n = 0`, `h n 0` at `|n| = 1`, and `0` for `|n| ≥ 2`. -/
def linearSlope (h : ℤ → ℝ → ℂ) (n : ℤ) : ℂ :=
  if n = 0 then derivWithin (h 0) (Ici 0) 0
  else if n.natAbs = 1 then h n 0
  else 0

theorem linearAnsatzC_hasDerivWithinAt {g h : ℤ → ℝ → ℂ} (hA : LinearAnsatzC g h) (n : ℤ)
    (hh : DifferentiableWithinAt ℝ (h n) (Ici 0) 0) :
    HasDerivWithinAt (g n) (linearSlope h n) (Ici 0) 0 := by
  have hfn : HasDerivWithinAt (fun Ω : ℝ => (Ω : ℂ) ^ n.natAbs * h n Ω)
      (linearSlope h n) (Ici 0) 0 := by
    by_cases hn0 : n = 0
    · subst hn0
      simpa [linearSlope] using hh.hasDerivWithinAt
    · have hpow : HasDerivWithinAt (fun Ω : ℝ => (Ω : ℂ) ^ n.natAbs)
          ((n.natAbs : ℂ) * (0 : ℂ) ^ (n.natAbs - 1)) (Ici 0) 0 := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow n.natAbs).hasDerivWithinAt (s := Ici 0)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero, Complex.ofReal_one, mul_one] at h1
        exact h1.congr (fun _ _ => rfl) rfl
      have hmul : HasDerivWithinAt (fun Ω : ℝ => (Ω : ℂ) ^ n.natAbs * h n Ω)
          (((n.natAbs : ℂ) * (0 : ℂ) ^ (n.natAbs - 1)) * h n 0 +
            (0 : ℂ) ^ n.natAbs * derivWithin (h n) (Ici 0) 0) (Ici 0) 0 := by
        simpa [Pi.mul_def] using hpow.mul hh.hasDerivWithinAt
      have h0 : (0 : ℂ) ^ n.natAbs = 0 := zero_pow (Int.natAbs_ne_zero.mpr hn0)
      simp only [h0, zero_mul, add_zero] at hmul
      by_cases hn1 : n.natAbs = 1
      · simp only [linearSlope, hn0, ↓reduceIte, hn1]
        simpa [hn1] using hmul
      · have hge2 : 1 ≤ n.natAbs - 1 := by
          have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn0
          omega
        have hpow0 : (0 : ℂ) ^ (n.natAbs - 1) = 0 := zero_pow (by omega)
        simp only [linearSlope, hn0, ↓reduceIte, hn1]
        simpa [hpow0] using hmul
  exact hfn.congr (fun Ω hΩ => hA n Ω hΩ) (hA n 0 le_rfl)

theorem tsum_linearSlope (h : ℤ → ℝ → ℂ) (φ : ℝ) :
    ∑' n : ℤ, linearSlope h n * Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) =
      derivWithin (h 0) (Ici 0) 0 +
        h 1 0 * Complex.exp (Complex.I * (φ : ℂ)) +
        h (-1) 0 * Complex.exp (Complex.I * (-(φ : ℂ))) := by
  rw [tsum_eq_sum (s := {0, 1, -1})]
  · have h01 : (0 : ℤ) ∉ ({1, -1} : Finset ℤ) := by decide
    have h1m1 : (1 : ℤ) ≠ -1 := by decide
    rw [Finset.sum_insert h01, Finset.sum_pair h1m1]
    have e0 : linearSlope h 0 = derivWithin (h 0) (Ici 0) 0 := by simp [linearSlope]
    have e1 : linearSlope h 1 = h 1 0 := by simp [linearSlope]
    have em1 : linearSlope h (-1) = h (-1) 0 := by simp [linearSlope]
    rw [e0, e1, em1]
    push_cast
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
    ring
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hne1 : n.natAbs ≠ 1 := by
      intro habs
      rcases Int.natAbs_eq n with hpos | hneg
      · exact hn.2.1 (by omega)
      · exact hn.2.2 (by omega)
    simp [linearSlope, hn.1, hne1]

/-- Generator under `LinearAnsatzC`: `h(φ) = c + A e^{iφ} + B e^{-iφ}` with
`c = derivWithin (h 0) (Ici 0) 0`, `A = h 1 0`, `B = h (-1) 0`. -/
theorem genFunHC_of_linearAnsatzC (g h : ℤ → ℝ → ℂ) (hA : LinearAnsatzC g h)
    (hh : ∀ n, DifferentiableWithinAt ℝ (h n) (Ici 0) 0)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hdom : SlopeDominatedC g) (φ : ℝ) :
    genFunHC g φ = derivWithin (h 0) (Ici 0) 0 +
      h 1 0 * Complex.exp (Complex.I * (φ : ℂ)) +
      h (-1) 0 * Complex.exp (Complex.I * (-(φ : ℂ))) := by
  rw [genFunHC, (hasDerivWithinAt_genFunC g (linearSlope h) φ
    (fun n => linearAnsatzC_hasDerivWithinAt hA n (hh n)) hsum hdom).derivWithin
    (uniqueDiffWithinAt_Ici 0), tsum_linearSlope]

theorem genFunC_zero_of_linearAnsatzC {g h : ℤ → ℝ → ℂ} (hA : LinearAnsatzC g h)
    (hh0 : h 0 0 = 1) (φ : ℝ) : genFunC g φ 0 = 1 := by
  unfold genFunC
  rw [tsum_eq_single 0]
  · rw [hA 0 0 le_rfl]
    simp [hh0]
  · intro n hn
    rw [hA n 0 le_rfl, Complex.ofReal_zero, zero_pow (Int.natAbs_ne_zero.mpr hn), zero_mul,
      zero_mul]

/-- Exponential-shifted two-mode sector family: `exp (c Ω) · twoMode A B Ω n`. -/
def expTwoMode (c A B : ℂ) (n : ℤ) (Ω : ℝ) : ℂ :=
  Complex.exp (c * (Ω : ℂ)) * twoMode A B Ω n

/-- Forward classification: `SubvolumeConvolution`, `ℓ¹` slice summability, `LinearAnsatzC` with
`h 0 0 = 1` and right-differentiable `h n` at `0`, and `SlopeDominatedC` force
`g n Ω = expTwoMode c A B n Ω` on `Ω ≥ 0`. -/
theorem sectors_of_linearAnsatzC (g h : ℤ → ℝ → ℂ)
    (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hA : LinearAnsatzC g h) (hh0 : h 0 0 = 1)
    (hh : ∀ n, DifferentiableWithinAt ℝ (h n) (Ici 0) 0)
    (hdom : SlopeDominatedC g) :
    ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω →
      g n Ω = expTwoMode (derivWithin (h 0) (Ici 0) 0) (h 1 0) (h (-1) 0) n Ω := by
  intro n Ω hΩ
  set c := derivWithin (h 0) (Ici 0) 0
  have hG : ∀ φ : ℝ, genFunC g φ Ω = Complex.exp ((Ω : ℂ) *
      (c + h 1 0 * Complex.exp (Complex.I * (φ : ℂ)) +
        h (-1) 0 * Complex.exp (Complex.I * (-(φ : ℂ))))) := by
    intro φ
    have h0 := hasDerivWithinAt_genFunC g (linearSlope h) φ
      (fun k => linearAnsatzC_hasDerivWithinAt hA k (hh k)) hsum hdom
    rw [tsum_linearSlope] at h0
    have hmul : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        genFunC g φ (a + b) = genFunC g φ a * genFunC g φ b :=
      fun a b ha hb => genFunC_add g hconv hsum φ ha hb
    have h1 := genFunC_zero_of_linearAnsatzC hA hh0 φ
    have hreg : ∀ x : ℝ, 0 ≤ x →
        DifferentiableWithinAt ℝ (fun Ω => genFunC g φ Ω) (Ici 0) x :=
      fun x hx => (hasDerivWithinAt_of_mul hmul h1 h0 hx).differentiableWithinAt
    rw [eq_exp_of_mul (F := fun Ω => genFunC g φ Ω) hmul h1 hreg Ω hΩ,
      h0.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have hexp_sum : Summable fun k : ℤ => ‖expTwoMode c (h 1 0) (h (-1) 0) k Ω‖ := by
    simpa [expTwoMode, norm_mul] using (twoMode_summable (h 1 0) (h (-1) 0) Ω).mul_left
      ‖Complex.exp (c * (Ω : ℂ))‖
  refine coeff_unique (a := fun k => g k Ω) (hsum Ω hΩ) hexp_sum (fun t => ?_) n
  have hser : seriesC (fun k => expTwoMode c (h 1 0) (h (-1) 0) k Ω) t =
      Complex.exp (c * (Ω : ℂ)) * seriesC (twoMode (h 1 0) (h (-1) 0) Ω) t := by
    unfold seriesC expTwoMode
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by ring
  rw [hser, twoMode_series, ← Complex.exp_add]
  have hGt := hG t
  unfold genFunC at hGt
  rw [show seriesC (fun k => g k Ω) t = ∑' n : ℤ, g n Ω * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) from rfl, hGt]
  congr 1
  ring

/-! ## Part 2: Power series and converse for `expTwoMode` -/

/-- Taylor coefficient of `twoMode A B Ω n / Ω^|n|` in `y = Ω²`. -/
def twoModeCoeff (A B : ℂ) (n : ℤ) (j : ℕ) : ℂ :=
  if 0 ≤ n then
    A ^ (n.natAbs + j) * B ^ j / (((n.natAbs + j).factorial : ℂ) * (j.factorial : ℂ))
  else
    A ^ j * B ^ (n.natAbs + j) / ((j.factorial : ℂ) * ((n.natAbs + j).factorial : ℂ))

/-- Power series `twoModeF A B n y` such that `twoMode A B Ω n = Ω^|n| · twoModeF A B n (Ω²)`. -/
def twoModeF (A B : ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  ∑' j : ℕ, twoModeCoeff A B n j * (y : ℂ) ^ j

lemma norm_twoModeCoeff_le (A B : ℂ) (n : ℤ) (j : ℕ) :
    ‖twoModeCoeff A B n j‖ ≤
      (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
        ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ)) := by
  have hfac : (n.natAbs.factorial : ℝ) * (j.factorial : ℝ) ≤
      ((n.natAbs + j).factorial : ℝ) * (j.factorial : ℝ) := by
    have hle : n.natAbs.factorial ≤ (n.natAbs + j).factorial :=
      Nat.factorial_le (Nat.le_add_right _ _)
    gcongr
  have hpos : 0 < (n.natAbs.factorial : ℝ) * (j.factorial : ℝ) := by positivity
  have hM : 0 ≤ max ‖A‖ ‖B‖ := le_trans (norm_nonneg A) (le_max_left _ _)
  unfold twoModeCoeff
  split_ifs with hn
  · rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, pow_add]
    have hnum : ‖A‖ ^ n.natAbs * ‖A‖ ^ j * ‖B‖ ^ j ≤
        (max ‖A‖ ‖B‖) ^ n.natAbs * (‖A‖ * ‖B‖) ^ j := by
      rw [mul_pow, mul_assoc]
      gcongr
      exact le_max_left _ _
    calc ‖A‖ ^ n.natAbs * ‖A‖ ^ j * ‖B‖ ^ j / (((n.natAbs + j).factorial : ℝ) * (j.factorial : ℝ))
        ≤ (max ‖A‖ ‖B‖) ^ n.natAbs * (‖A‖ * ‖B‖) ^ j /
            (((n.natAbs + j).factorial : ℝ) * (j.factorial : ℝ)) := by gcongr
      _ ≤ (max ‖A‖ ‖B‖) ^ n.natAbs * (‖A‖ * ‖B‖) ^ j /
            ((n.natAbs.factorial : ℝ) * (j.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hpos hfac
      _ = (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
            ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ)) := by ring
  · rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, pow_add]
    have hnum : ‖A‖ ^ j * (‖B‖ ^ n.natAbs * ‖B‖ ^ j) ≤
        (max ‖A‖ ‖B‖) ^ n.natAbs * (‖A‖ * ‖B‖) ^ j := by
      rw [mul_pow]
      have hB : ‖B‖ ^ n.natAbs ≤ (max ‖A‖ ‖B‖) ^ n.natAbs := by
        gcongr
        exact le_max_right _ _
      calc ‖A‖ ^ j * (‖B‖ ^ n.natAbs * ‖B‖ ^ j)
          = ‖B‖ ^ n.natAbs * (‖A‖ ^ j * ‖B‖ ^ j) := by ring
        _ ≤ (max ‖A‖ ‖B‖) ^ n.natAbs * (‖A‖ ^ j * ‖B‖ ^ j) := by gcongr
    have hfac' : (n.natAbs.factorial : ℝ) * (j.factorial : ℝ) ≤
        (j.factorial : ℝ) * ((n.natAbs + j).factorial : ℝ) := by
      linarith
    calc ‖A‖ ^ j * (‖B‖ ^ n.natAbs * ‖B‖ ^ j) /
            ((j.factorial : ℝ) * ((n.natAbs + j).factorial : ℝ))
        ≤ (max ‖A‖ ‖B‖) ^ n.natAbs * (‖A‖ * ‖B‖) ^ j /
            ((j.factorial : ℝ) * ((n.natAbs + j).factorial : ℝ)) := by gcongr
      _ ≤ (max ‖A‖ ‖B‖) ^ n.natAbs * (‖A‖ * ‖B‖) ^ j /
            ((n.natAbs.factorial : ℝ) * (j.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hpos hfac'
      _ = (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
            ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ)) := by ring

lemma summable_norm_twoModeCoeff_mul (A B : ℂ) (n : ℤ) (y : ℝ) :
    Summable fun j : ℕ => ‖twoModeCoeff A B n j * (y : ℂ) ^ j‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((Real.summable_pow_div_factorial (‖A‖ * ‖B‖ * |y|)).mul_left
      ((max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ)))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc ‖twoModeCoeff A B n j‖ * |y| ^ j
      ≤ ((max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
          ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ))) * |y| ^ j := by
        gcongr
        exact norm_twoModeCoeff_le A B n j
    _ = (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
          ((‖A‖ * ‖B‖ * |y|) ^ j / (j.factorial : ℝ)) := by
        rw [mul_pow]
        ring

theorem twoMode_eq_pow_mul_twoModeF (A B : ℂ) (n : ℤ) (Ω : ℝ) :
    twoMode A B Ω n = (Ω : ℂ) ^ n.natAbs * twoModeF A B n (Ω ^ 2) := by
  unfold twoMode twoModeF
  rw [← tsum_mul_left]
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hinj : Function.Injective (fun j : ℕ => ((m + j : ℕ) : ℤ)) := fun a b h => by
      simp only [Nat.cast_add, add_right_inj, Nat.cast_inj] at h
      exact h
    have hsupp : Function.support (fun k : ℤ => cray ((Ω : ℂ) * A) k * cray ((Ω : ℂ) * B) (k - m)) ⊆
        Set.range (fun j : ℕ => ((m + j : ℕ) : ℤ)) := by
      intro k hk
      rw [Function.mem_support] at hk
      have h2 : cray ((Ω : ℂ) * B) (k - m) ≠ 0 := right_ne_zero_of_mul hk
      have h3 : 0 ≤ k - m := by
        by_contra h
        exact h2 (ite_eq_right_iff.mpr (fun h' => absurd h' h))
      exact ⟨(k - m).toNat, by push_cast; omega⟩
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun j => ?_
    have hj : ((m + j : ℕ) : ℤ) - (m : ℤ) = (j : ℤ) := by push_cast; ring
    rw [hj, cray_natCast, cray_natCast]
    simp only [twoModeCoeff, Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast,
      Complex.ofReal_pow, mul_pow]
    rw [← pow_mul, pow_add, pow_add]
    have h2j : (Ω : ℂ) ^ (2 * j) = (Ω : ℂ) ^ j * (Ω : ℂ) ^ j := by rw [two_mul, pow_add]
    rw [h2j]
    ring
  · have hlt : n < 0 := not_le.mp hn
    have hpos : 0 ≤ -n := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos
    have hneq : n = -(m : ℤ) := by omega
    have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) := Nat.cast_injective
    have hsupp : Function.support (fun k : ℤ => cray ((Ω : ℂ) * A) k * cray ((Ω : ℂ) * B) (k - n)) ⊆
        Set.range (fun j : ℕ => (j : ℤ)) := by
      intro k hk
      rw [Function.mem_support] at hk
      have h1 : cray ((Ω : ℂ) * A) k ≠ 0 := left_ne_zero_of_mul hk
      have h3 : 0 ≤ k := by
        by_contra h
        exact h1 (ite_eq_right_iff.mpr (fun h' => absurd h' h))
      exact ⟨k.toNat, Int.toNat_of_nonneg h3⟩
    rw [← hinj.tsum_eq hsupp]
    refine tsum_congr fun j => ?_
    have hj : (j : ℤ) - n = ((m + j : ℕ) : ℤ) := by push_cast; omega
    have hnat : n.natAbs = m := by rw [hneq, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hj, cray_natCast, cray_natCast]
    simp only [twoModeCoeff, hn, ↓reduceIte, hnat, Complex.ofReal_pow, mul_pow]
    rw [← pow_mul, pow_add, pow_add]
    have h2j : (Ω : ℂ) ^ (2 * j) = (Ω : ℂ) ^ j * (Ω : ℂ) ^ j := by rw [two_mul, pow_add]
    rw [h2j]
    ring

theorem twoModeF_zero (A B : ℂ) : twoModeF A B 0 0 = 1 := by
  unfold twoModeF
  rw [tsum_eq_single 0]
  · simp [twoModeCoeff]
  · intro j hj
    simp [zero_pow hj]

theorem norm_twoModeF_le (A B : ℂ) (n : ℤ) (y : ℝ) :
    ‖twoModeF A B n y‖ ≤
      (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
        Real.exp (‖A‖ * ‖B‖ * |y|) := by
  have hs := summable_norm_twoModeCoeff_mul A B n y
  calc ‖twoModeF A B n y‖
      ≤ ∑' j : ℕ, ‖twoModeCoeff A B n j * (y : ℂ) ^ j‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j : ℕ, (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
          ((‖A‖ * ‖B‖ * |y|) ^ j / (j.factorial : ℝ)) := by
        refine hs.tsum_le_tsum (fun j => ?_)
          ((Real.summable_pow_div_factorial (‖A‖ * ‖B‖ * |y|)).mul_left _)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        calc ‖twoModeCoeff A B n j‖ * |y| ^ j
            ≤ ((max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
                ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ))) * |y| ^ j := by
              gcongr; exact norm_twoModeCoeff_le A B n j
          _ = (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
                ((‖A‖ * ‖B‖ * |y|) ^ j / (j.factorial : ℝ)) := by rw [mul_pow]; ring
    _ = (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
          Real.exp (‖A‖ * ‖B‖ * |y|) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ]
        congr 1
        exact (NormedSpace.expSeries_div_hasSum_exp (‖A‖ * ‖B‖ * |y|)).tsum_eq

theorem twoModeF_hasDerivAt (A B : ℂ) (n : ℤ) :
    HasDerivAt (twoModeF A B n) (twoModeCoeff A B n 1) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hval : twoModeF A B n 0 = twoModeCoeff A B n 0 := by
    unfold twoModeF
    rw [tsum_eq_single 0]
    · simp
    · intro j hj; simp [zero_pow hj]
  have hslope : ∀ y : ℝ, y ≠ 0 →
      slope (twoModeF A B n) 0 y =
        ∑' j : ℕ, twoModeCoeff A B n (j + 1) * (y : ℂ) ^ j := by
    intro y hy
    have hsy : Summable fun j : ℕ => twoModeCoeff A B n j * (y : ℂ) ^ j :=
      Summable.of_norm (summable_norm_twoModeCoeff_mul A B n y)
    rw [slope_def_module, sub_zero, hval, twoModeF, hsy.tsum_eq_zero_add, pow_zero, mul_one,
      add_sub_cancel_left]
    simp only [pow_succ']
    have hcy : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    rw [show (∑' j : ℕ, twoModeCoeff A B n (j + 1) * ((y : ℂ) * (y : ℂ) ^ j)) =
        (y : ℂ) * ∑' j : ℕ, twoModeCoeff A B n (j + 1) * (y : ℂ) ^ j by
      rw [← tsum_mul_left]
      exact tsum_congr fun j => by ring]
    rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ hcy]
  have hlim : Tendsto (fun y : ℝ => ∑' j : ℕ, twoModeCoeff A B n (j + 1) * (y : ℂ) ^ j)
      (𝓝[≠] 0) (𝓝 (∑' j : ℕ, twoModeCoeff A B n (j + 1) * (0 : ℂ) ^ j)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun j => ‖twoModeCoeff A B n (j + 1)‖) ?_ ?_ ?_
    · have hs1 := summable_norm_twoModeCoeff_mul A B n 1
      have hs1' : Summable fun j : ℕ => ‖twoModeCoeff A B n j‖ :=
        hs1.congr fun j => by simp
      exact (summable_nat_add_iff 1).mpr hs1'
    · intro j
      exact (((Complex.continuous_ofReal.pow j).const_mul (twoModeCoeff A B n (j + 1))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    · have hnhds : Metric.ball (0 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
      filter_upwards [hnhds] with y hy
      intro j
      have hy1 : |y| ≤ 1 := by
        simpa [Real.dist_eq, sub_zero] using (Metric.mem_ball.mp hy).le
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      calc ‖twoModeCoeff A B n (j + 1)‖ * |y| ^ j
          ≤ ‖twoModeCoeff A B n (j + 1)‖ * 1 ^ j := by
            gcongr
        _ = ‖twoModeCoeff A B n (j + 1)‖ := by simp
  have h0sum : (∑' j : ℕ, twoModeCoeff A B n (j + 1) * (0 : ℂ) ^ j) = twoModeCoeff A B n 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro j hj; simp [zero_pow hj]
  rw [h0sum] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun y hy => (hslope y hy).symm)

/-- Profile function `expTwoModeH c A B n Ω = exp (c Ω) · twoModeF A B n (Ω²)`. -/
def expTwoModeH (c A B : ℂ) (n : ℤ) (Ω : ℝ) : ℂ :=
  Complex.exp (c * (Ω : ℂ)) * twoModeF A B n (Ω ^ 2)

theorem expTwoMode_linearAnsatzC (c A B : ℂ) :
    LinearAnsatzC (expTwoMode c A B) (expTwoModeH c A B) := by
  intro n Ω _
  unfold expTwoMode expTwoModeH
  rw [twoMode_eq_pow_mul_twoModeF]
  ring

theorem expTwoModeH_zero (c A B : ℂ) : expTwoModeH c A B 0 0 = 1 := by
  simp [expTwoModeH, twoModeF_zero]

theorem expTwoModeH_differentiableWithinAt (c A B : ℂ) (n : ℤ) :
    DifferentiableWithinAt ℝ (expTwoModeH c A B n) (Ici 0) 0 := by
  have h1 : DifferentiableAt ℝ (fun Ω : ℝ => Complex.exp (c * (Ω : ℂ))) 0 := by
    have hmul : HasDerivAt (fun Ω : ℝ => c * (Ω : ℂ)) c 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
    exact (Complex.hasDerivAt_exp _).comp (0 : ℝ) hmul |>.differentiableAt
  have h2 : DifferentiableAt ℝ (fun Ω : ℝ => twoModeF A B n (Ω ^ 2)) 0 := by
    have hsq : HasDerivAt (fun Ω : ℝ => Ω ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hcomp := (show HasDerivAt (twoModeF A B n) (twoModeCoeff A B n 1) ((0 : ℝ) ^ 2) by
      simpa using twoModeF_hasDerivAt A B n).scomp (0 : ℝ) hsq
    exact hcomp.differentiableAt
  exact (h1.mul h2).differentiableWithinAt

theorem twoMode_convolution (A B : ℂ) :
    SubvolumeConvolution (fun n Ω => twoMode A B Ω n) where
  summable n Ω₁ Ω₂ _ _ := by
    have hs1 := twoMode_summable A B Ω₁
    have hs2 := twoMode_summable A B Ω₂
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hs1.mul_right (∑' m : ℤ, ‖twoMode A B Ω₂ m‖)))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (hs2.le_tsum (n - k) (fun _ _ => norm_nonneg _)) (norm_nonneg _)
  convolution n Ω₁ Ω₂ _ _ := by
    have hs1 := twoMode_summable A B Ω₁
    have hs2 := twoMode_summable A B Ω₂
    have hcsum : Summable fun m : ℤ => ‖∑' k : ℤ, twoMode A B Ω₁ k * twoMode A B Ω₂ (m - k)‖ :=
      summable_of_seriesC_ne_zero (t := 0) (by
        rw [seriesC_conv hs1 hs2, twoMode_series, twoMode_series, ← Complex.exp_add]
        exact Complex.exp_ne_zero _)
    refine coeff_unique (a := twoMode A B (Ω₁ + Ω₂)) (twoMode_summable A B (Ω₁ + Ω₂)) hcsum
      (fun t => ?_) n
    rw [seriesC_conv hs1 hs2, twoMode_series, twoMode_series, twoMode_series, ← Complex.exp_add]
    congr 1
    push_cast
    ring

theorem expTwoMode_convolution (c A B : ℂ) : SubvolumeConvolution (expTwoMode c A B) where
  summable n Ω₁ Ω₂ h₁ h₂ := by
    have hs := (twoMode_convolution A B).summable n Ω₁ Ω₂ h₁ h₂
    refine (hs.mul_left (Complex.exp (c * (Ω₁ : ℂ)) * Complex.exp (c * (Ω₂ : ℂ)))).congr
      fun k => by simp only [expTwoMode]; ring
  convolution n Ω₁ Ω₂ h₁ h₂ := by
    have hc := (twoMode_convolution A B).convolution n Ω₁ Ω₂ h₁ h₂
    simp only [expTwoMode]
    rw [hc, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hexp : Complex.exp (c * ((Ω₁ + Ω₂ : ℝ) : ℂ)) =
        Complex.exp (c * (Ω₁ : ℂ)) * Complex.exp (c * (Ω₂ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp]
    ring

theorem expTwoMode_summable (c A B : ℂ) (Ω : ℝ) :
    Summable fun n : ℤ => ‖expTwoMode c A B n Ω‖ := by
  simpa [expTwoMode, norm_mul] using (twoMode_summable A B Ω).mul_left
    ‖Complex.exp (c * (Ω : ℂ))‖

lemma norm_exp_sub_one_le (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  simpa [Finset.sum_range_one] using h

lemma norm_twoMode_sub_zero_le (A B : ℂ) (n : ℤ) {Ω : ℝ} (hΩ : 0 < Ω) (hΩ1 : Ω ≤ 1) :
    ‖twoMode A B Ω n - twoMode A B 0 n‖ ≤
      ((max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
        Real.exp (‖A‖ * ‖B‖) + (if n = 0 then ‖A‖ * ‖B‖ * Real.exp (‖A‖ * ‖B‖) else 0)) * Ω := by
  have hΩ2 : |Ω ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg Ω)]
    nlinarith
  by_cases hn : n = 0
  · subst hn
    have h0 : twoMode A B 0 0 = 1 := by
      rw [twoMode_eq_pow_mul_twoModeF, Int.natAbs_zero, pow_zero, one_mul]
      simp [twoModeF_zero]
    rw [twoMode_eq_pow_mul_twoModeF, Int.natAbs_zero, pow_zero, one_mul, h0]
    have hsy : Summable fun j : ℕ => twoModeCoeff A B 0 j * ((Ω ^ 2 : ℝ) : ℂ) ^ j :=
      Summable.of_norm (summable_norm_twoModeCoeff_mul A B 0 (Ω ^ 2))
    rw [twoModeF, hsy.tsum_eq_zero_add]
    have hc0 : twoModeCoeff A B 0 0 * ((Ω ^ 2 : ℝ) : ℂ) ^ 0 = 1 := by simp [twoModeCoeff]
    rw [hc0, add_sub_cancel_left]
    have htail_norm : Summable fun j : ℕ => ‖twoModeCoeff A B 0 (j + 1) * ((Ω ^ 2 : ℝ) : ℂ) ^ (j + 1)‖ :=
      (summable_nat_add_iff 1).mpr (summable_norm_twoModeCoeff_mul A B 0 (Ω ^ 2))
    have hbound : Summable fun j : ℕ =>
        ‖A‖ * ‖B‖ * Ω * ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial (‖A‖ * ‖B‖)).mul_left _
    calc ‖∑' j : ℕ, twoModeCoeff A B 0 (j + 1) * ((Ω ^ 2 : ℝ) : ℂ) ^ (j + 1)‖
        ≤ ∑' j : ℕ, ‖twoModeCoeff A B 0 (j + 1) * ((Ω ^ 2 : ℝ) : ℂ) ^ (j + 1)‖ :=
          norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' j : ℕ, ‖A‖ * ‖B‖ * Ω * ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ)) := by
          refine htail_norm.tsum_le_tsum (fun j => ?_) hbound
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_succ' |Ω ^ 2|]
          have h1 := norm_twoModeCoeff_le A B 0 (j + 1)
          simp only [Int.natAbs_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
            one_mul] at h1
          have hfac : ((j.factorial : ℝ)) ≤ (((j + 1).factorial : ℝ)) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ j)
          have hfac_pos : 0 < (j.factorial : ℝ) := by positivity
          have hpow1 : |Ω ^ 2| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _) hΩ2
          have hΩsq : |Ω ^ 2| ≤ Ω := by
            rw [abs_of_nonneg (sq_nonneg Ω)]
            nlinarith
          have h2 : ‖twoModeCoeff A B 0 (j + 1)‖ ≤
              (‖A‖ * ‖B‖) * ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ)) := by
            calc ‖twoModeCoeff A B 0 (j + 1)‖
                ≤ (‖A‖ * ‖B‖) ^ (j + 1) / ((j + 1).factorial : ℝ) := h1
              _ ≤ (‖A‖ * ‖B‖) ^ (j + 1) / (j.factorial : ℝ) :=
                  div_le_div_of_nonneg_left (by positivity) hfac_pos hfac
              _ = (‖A‖ * ‖B‖) * ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ)) := by
                  rw [pow_succ']; ring
          calc ‖twoModeCoeff A B 0 (j + 1)‖ * (|Ω ^ 2| * |Ω ^ 2| ^ j)
              ≤ (‖A‖ * ‖B‖ * ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ))) * (Ω * 1) := by
                gcongr
            _ = ‖A‖ * ‖B‖ * Ω * ((‖A‖ * ‖B‖) ^ j / (j.factorial : ℝ)) := by ring
      _ = ‖A‖ * ‖B‖ * Real.exp (‖A‖ * ‖B‖) * Ω := by
          rw [tsum_mul_left, Real.exp_eq_exp_ℝ,
            (NormedSpace.expSeries_div_hasSum_exp (‖A‖ * ‖B‖)).tsum_eq]
          ring
      _ ≤ (1 * Real.exp (‖A‖ * ‖B‖) + ‖A‖ * ‖B‖ * Real.exp (‖A‖ * ‖B‖)) * Ω := by
          have hexp : 0 ≤ Real.exp (‖A‖ * ‖B‖) := (Real.exp_pos _).le
          nlinarith
      _ = ((max ‖A‖ ‖B‖) ^ (0 : ℤ).natAbs / ((0 : ℤ).natAbs.factorial : ℝ) *
            Real.exp (‖A‖ * ‖B‖) +
            (if (0 : ℤ) = 0 then ‖A‖ * ‖B‖ * Real.exp (‖A‖ * ‖B‖) else 0)) * Ω := by
          simp
  · have h0 : twoMode A B 0 n = 0 := by
      rw [twoMode_eq_pow_mul_twoModeF, Complex.ofReal_zero, zero_pow (Int.natAbs_ne_zero.mpr hn),
        zero_mul]
    rw [h0, sub_zero, twoMode_eq_pow_mul_twoModeF, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hΩ]
    have hpow : Ω ^ n.natAbs ≤ Ω := by
      have hge1 : 1 ≤ n.natAbs := Int.natAbs_pos.mpr hn
      calc Ω ^ n.natAbs ≤ Ω ^ 1 := pow_le_pow_of_le_one hΩ.le hΩ1 hge1
        _ = Ω := pow_one Ω
    have hF := norm_twoModeF_le A B n (Ω ^ 2)
    have hexp_le : Real.exp (‖A‖ * ‖B‖ * |Ω ^ 2|) ≤ Real.exp (‖A‖ * ‖B‖) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (norm_nonneg A) (norm_nonneg B)]
    simp only [hn, ↓reduceIte, add_zero]
    calc Ω ^ n.natAbs * ‖twoModeF A B n (Ω ^ 2)‖
        ≤ Ω * ((max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
            Real.exp (‖A‖ * ‖B‖)) := by
          gcongr
          exact hF.trans (by gcongr)
      _ = (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) *
            Real.exp (‖A‖ * ‖B‖) * Ω := by ring

theorem expTwoMode_slopeDominated (c A B : ℂ) : SlopeDominatedC (expTwoMode c A B) := by
  let u1 : ℤ → ℝ := fun n =>
    Real.exp ‖c‖ * ((max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) * Real.exp (‖A‖ * ‖B‖) +
      (if n = 0 then ‖A‖ * ‖B‖ * Real.exp (‖A‖ * ‖B‖) else 0))
  let u2 : ℤ → ℝ := fun n => if n = 0 then ‖c‖ * Real.exp ‖c‖ else 0
  have hs_base : Summable fun n : ℤ => (max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · simpa using Real.summable_pow_div_factorial (max ‖A‖ ‖B‖)
    · simpa using Real.summable_pow_div_factorial (max ‖A‖ ‖B‖)
  have hs_u1 : Summable u1 := by
    refine ((hs_base.mul_right (Real.exp (‖A‖ * ‖B‖))).add
      (summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all)).mul_left _
  have hs_u2 : Summable u2 :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all [u2]
  refine ⟨1, one_pos, fun n => u1 n + u2 n, hs_u1.add hs_u2, fun n Ω hΩ hΩ1 => ?_⟩
  have hsplit : expTwoMode c A B n Ω - expTwoMode c A B n 0 =
      Complex.exp (c * (Ω : ℂ)) * (twoMode A B Ω n - twoMode A B 0 n) +
        (Complex.exp (c * (Ω : ℂ)) - 1) * twoMode A B 0 n := by
    unfold expTwoMode
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    ring
  rw [hsplit]
  have hnorm_exp : ‖Complex.exp (c * (Ω : ℂ))‖ ≤ Real.exp ‖c‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc (c * (Ω : ℂ)).re ≤ ‖c * (Ω : ℂ)‖ := Complex.re_le_norm _
      _ = ‖c‖ * Ω := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ]
      _ ≤ ‖c‖ * 1 := by gcongr
      _ = ‖c‖ := mul_one _
  have hterm1 : ‖Complex.exp (c * (Ω : ℂ)) * (twoMode A B Ω n - twoMode A B 0 n)‖ ≤ u1 n * Ω := by
    rw [norm_mul]
    have hdiff := norm_twoMode_sub_zero_le A B n hΩ hΩ1
    calc ‖Complex.exp (c * (Ω : ℂ))‖ * ‖twoMode A B Ω n - twoMode A B 0 n‖
        ≤ Real.exp ‖c‖ *
            (((max ‖A‖ ‖B‖) ^ n.natAbs / (n.natAbs.factorial : ℝ) * Real.exp (‖A‖ * ‖B‖) +
              (if n = 0 then ‖A‖ * ‖B‖ * Real.exp (‖A‖ * ‖B‖) else 0)) * Ω) := by
          gcongr
      _ = u1 n * Ω := by simp only [u1]; ring
  have hterm2 : ‖(Complex.exp (c * (Ω : ℂ)) - 1) * twoMode A B 0 n‖ ≤ u2 n * Ω := by
    by_cases hn : n = 0
    · subst hn
      have h0 : twoMode A B 0 0 = 1 := by
        rw [twoMode_eq_pow_mul_twoModeF, Int.natAbs_zero, pow_zero, one_mul]
        simp [twoModeF_zero]
      rw [h0, mul_one]
      have h1 := norm_exp_sub_one_le (c * (Ω : ℂ))
      have hcz : ‖c * (Ω : ℂ)‖ = ‖c‖ * Ω := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ]
      rw [hcz] at h1
      have hexp : Real.exp (‖c‖ * Ω) ≤ Real.exp ‖c‖ := by
        apply Real.exp_le_exp.mpr
        nlinarith [norm_nonneg c]
      simp only [u2, ↓reduceIte]
      calc ‖Complex.exp (c * (Ω : ℂ)) - 1‖
          ≤ ‖c‖ * Ω * Real.exp (‖c‖ * Ω) := h1
        _ ≤ ‖c‖ * Ω * Real.exp ‖c‖ := by gcongr
        _ = ‖c‖ * Real.exp ‖c‖ * Ω := by ring
    · have h0 : twoMode A B 0 n = 0 := by
        rw [twoMode_eq_pow_mul_twoModeF, Complex.ofReal_zero,
          zero_pow (Int.natAbs_ne_zero.mpr hn), zero_mul]
      simp [u2, hn, h0]
  calc ‖Complex.exp (c * (Ω : ℂ)) * (twoMode A B Ω n - twoMode A B 0 n) +
          (Complex.exp (c * (Ω : ℂ)) - 1) * twoMode A B 0 n‖
      ≤ ‖Complex.exp (c * (Ω : ℂ)) * (twoMode A B Ω n - twoMode A B 0 n)‖ +
          ‖(Complex.exp (c * (Ω : ℂ)) - 1) * twoMode A B 0 n‖ := norm_add_le _ _
    _ ≤ u1 n * Ω + u2 n * Ω := add_le_add hterm1 hterm2
    _ = (u1 n + u2 n) * Ω := by ring

/-- **Bidirectional complex linear-in-`Ω` classification.** A complex sector family agrees on
`Ω ≥ 0` with `exp (c Ω) · twoMode A B Ω n` for some `c, A, B : ℂ` iff it satisfies subvolume
convolution, absolute slice summability on `Ω ≥ 0`, `SlopeDominatedC`, and `LinearAnsatzC` with
`h 0 0 = 1` and every `h n` differentiable within `[0, ∞)` at `0`. -/
theorem expTwoMode_iff (g : ℤ → ℝ → ℂ) :
    (∃ c A B : ℂ, ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = expTwoMode c A B n Ω) ↔
      SubvolumeConvolution g ∧
      (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖) ∧
      SlopeDominatedC g ∧
      ∃ h : ℤ → ℝ → ℂ, LinearAnsatzC g h ∧ h 0 0 = 1 ∧
        ∀ n, DifferentiableWithinAt ℝ (h n) (Ici 0) 0 := by
  constructor
  · rintro ⟨c, A, B, hg⟩
    have hconv : SubvolumeConvolution g := {
      summable := fun n Ω₁ Ω₂ h₁ h₂ =>
        ((expTwoMode_convolution c A B).summable n Ω₁ Ω₂ h₁ h₂).congr fun k => by
          rw [hg k Ω₁ h₁, hg (n - k) Ω₂ h₂]
      convolution := fun n Ω₁ Ω₂ h₁ h₂ => by
        rw [hg n (Ω₁ + Ω₂) (add_nonneg h₁ h₂),
          (expTwoMode_convolution c A B).convolution n Ω₁ Ω₂ h₁ h₂]
        exact tsum_congr fun k => by rw [hg k Ω₁ h₁, hg (n - k) Ω₂ h₂]
    }
    have hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖ := fun Ω hΩ =>
      (expTwoMode_summable c A B Ω).congr fun n => by rw [hg n Ω hΩ]
    have hdom : SlopeDominatedC g := by
      obtain ⟨δ, hδ, u, hu, hbound⟩ := expTwoMode_slopeDominated c A B
      refine ⟨δ, hδ, u, hu, fun n Ω hΩ hle => ?_⟩
      rw [hg n Ω hΩ.le, hg n 0 le_rfl]
      exact hbound n Ω hΩ hle
    have hlin : LinearAnsatzC g (expTwoModeH c A B) := fun n Ω hΩ => by
      rw [hg n Ω hΩ]
      exact expTwoMode_linearAnsatzC c A B n Ω hΩ
    exact ⟨hconv, hsum, hdom, expTwoModeH c A B, hlin, expTwoModeH_zero c A B,
      expTwoModeH_differentiableWithinAt c A B⟩
  · rintro ⟨hconv, hsum, hdom, h, hlin, hh0, hh⟩
    exact ⟨derivWithin (h 0) (Ici 0) 0, h 1 0, h (-1) 0,
      sectors_of_linearAnsatzC g h hconv hsum hlin hh0 hh hdom⟩

/-! ## Part 3: Real symmetric linear-in-`Ω` classification (`expBessel_iff`) -/

/-- Relaxed real symmetric small-volume ansatz without `Ω²`-parity:
`g n Ω = Ω^|n| · h |n| Ω` for `Ω ≥ 0`. -/
def LinearAnsatz (g : ℤ → ℝ → ℝ) (h : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = Ω ^ n.natAbs * h n.natAbs Ω

/-- **Bidirectional real symmetric linear-in-`Ω` classification.** A real sector family agrees on
`Ω ≥ 0` with `exp (c Ω) · I_n(2βΩ)` for some real `c, β` iff it satisfies subvolume convolution,
absolute slice summability on `Ω ≥ 0`, `SlopeDominated`, and `LinearAnsatz` with `h 0 0 = 1` and
every `h k` differentiable within `[0, ∞)` at `0`. -/
theorem expBessel_iff (g : ℤ → ℝ → ℝ) :
    (∃ c β : ℝ, ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = expBessel c β n Ω) ↔
      SubvolumeConvolution g ∧
      (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖) ∧
      SlopeDominated g ∧
      ∃ h : ℕ → ℝ → ℝ, LinearAnsatz g h ∧ h 0 0 = 1 ∧
        ∀ k, DifferentiableWithinAt ℝ (h k) (Ici 0) 0 := by
  constructor
  · rintro ⟨c, β, hg⟩
    have hconv : SubvolumeConvolution g := {
      summable := fun n Ω₁ Ω₂ h₁ h₂ =>
        ((expBessel_convolution c β).summable n Ω₁ Ω₂ h₁ h₂).congr fun k => by
          rw [hg k Ω₁ h₁, hg (n - k) Ω₂ h₂]
      convolution := fun n Ω₁ Ω₂ h₁ h₂ => by
        rw [hg n (Ω₁ + Ω₂) (add_nonneg h₁ h₂),
          (expBessel_convolution c β).convolution n Ω₁ Ω₂ h₁ h₂]
        exact tsum_congr fun k => by rw [hg k Ω₁ h₁, hg (n - k) Ω₂ h₂]
    }
    have hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖ := fun Ω hΩ =>
      (expBessel_summable c β Ω).congr fun n => by rw [hg n Ω hΩ]
    have hdom : SlopeDominated g := by
      obtain ⟨δ, hδ, u, hu, hbound⟩ := expBessel_slopeDominated c β
      refine ⟨δ, hδ, u, hu, fun n Ω hΩ hle => ?_⟩
      rw [hg n Ω hΩ.le, hg n 0 le_rfl]
      exact hbound n Ω hΩ hle
    let h : ℕ → ℝ → ℝ := fun k Ω => Real.exp (c * Ω) * besselF β k (Ω ^ 2)
    have hlin : LinearAnsatz g h := fun n Ω hΩ => by
      rw [hg n Ω hΩ, expBessel, bessel_ansatz_all β n Ω]
      simp only [h]
      ring
    have hh0 : h 0 0 = 1 := by simp [h, besselF_zero]
    have hh : ∀ k, DifferentiableWithinAt ℝ (h k) (Ici 0) 0 := fun k => by
      have h1 : DifferentiableAt ℝ (fun Ω : ℝ => Real.exp (c * Ω)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul c).exp.differentiableAt
      have h2 : DifferentiableAt ℝ (fun Ω : ℝ => besselF β k (Ω ^ 2)) 0 := by
        have hsq : HasDerivAt (fun Ω : ℝ => Ω ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        have hcomp := (show HasDerivAt (besselF β k) (besselCoeff β k 1) ((0 : ℝ) ^ 2) by
          simpa using besselF_hasDerivAt β k).comp (0 : ℝ) hsq
        exact hcomp.differentiableAt
      exact (h1.mul h2).differentiableWithinAt
    exact ⟨hconv, hsum, hdom, h, hlin, hh0, hh⟩
  · rintro ⟨hconv, hsum, hdom, h, hlin, hh0, hh⟩
    let gc : ℤ → ℝ → ℂ := fun n Ω => (g n Ω : ℂ)
    let hc : ℤ → ℝ → ℂ := fun n Ω => (h n.natAbs Ω : ℂ)
    have hconvC : SubvolumeConvolution gc := {
      summable := fun n Ω₁ Ω₂ h₁ h₂ => by
        simpa [gc] using Complex.summable_ofReal.mpr (hconv.summable n Ω₁ Ω₂ h₁ h₂)
      convolution := fun n Ω₁ Ω₂ h₁ h₂ => by
        simp only [gc, ← Complex.ofReal_mul, ← Complex.ofReal_tsum]
        exact congrArg Complex.ofReal (hconv.convolution n Ω₁ Ω₂ h₁ h₂)
    }
    have hsumC : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖gc n Ω‖ := fun Ω hΩ => by
      simpa [gc, Complex.norm_real] using hsum Ω hΩ
    have hdomC : SlopeDominatedC gc := by
      obtain ⟨δ, hδ, u, hu, hbound⟩ := hdom
      refine ⟨δ, hδ, u, hu, fun n Ω hΩ hle => ?_⟩
      simpa [gc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
        hbound n Ω hΩ hle
    have hlinC : LinearAnsatzC gc hc := fun n Ω hΩ => by
      simp only [gc, hc, hlin n Ω hΩ, Complex.ofReal_mul, Complex.ofReal_pow]
    have hhc0 : hc 0 0 = 1 := by simp [hc, hh0]
    have hhc : ∀ n, DifferentiableWithinAt ℝ (hc n) (Ici 0) 0 := fun n =>
      (hh n.natAbs).hasDerivWithinAt.ofReal_comp.differentiableWithinAt
    have hderiv : derivWithin (hc 0) (Ici 0) 0 = ((derivWithin (h 0) (Ici 0) 0 : ℝ) : ℂ) := by
      have hd := (hh 0).hasDerivWithinAt.ofReal_comp
      exact hd.derivWithin (uniqueDiffWithinAt_Ici 0)
    have hsec := sectors_of_linearAnsatzC gc hc hconvC hsumC hlinC hhc0 hhc hdomC
    refine ⟨derivWithin (h 0) (Ici 0) 0, h 1 0, fun n Ω hΩ => ?_⟩
    apply Complex.ofReal_injective
    have h1 := hsec n Ω hΩ
    simp only [gc, expTwoMode, hderiv, hc, Int.natAbs_one, Int.natAbs_neg] at h1
    have hphase := twoMode_phase (h 1 0) 0 Ω n
    simp only [Complex.ofReal_zero, zero_mul, mul_zero, neg_zero, Complex.exp_zero, mul_one] at hphase
    rw [hphase] at h1
    rw [h1, expBessel, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]

/-! ## Part 4: Bridging `ComplexAnsatz` and `LinearAnsatzC` to `PhaseFactorizedSectorModel` -/

/-- Concrete `PhaseFactorizedSectorModel` for the pure modified-Bessel family `I_n(2βΩ)`. -/
def besselModel (β : ℝ) : PhaseFactorizedSectorModel where
  g n Ω := besselI n (2 * β * Ω)
  g_neg n Ω := besselI_neg n (2 * β * Ω)

/-- Concrete `PhaseFactorizedSectorModel` for the exponential-shifted Bessel family
`exp (c Ω) · I_n(2βΩ)`. -/
def expBesselModel (c β : ℝ) : PhaseFactorizedSectorModel where
  g n Ω := expBessel c β n Ω
  g_neg n Ω := by simp [expBessel, besselI_neg]

lemma sectorZ_neg_eq_conj (M : PhaseFactorizedSectorModel) (θbar : ℝ) (n : ℤ) (Ω : ℝ) :
    M.sectorZ θbar (-n) Ω = (starRingEnd ℂ) (M.sectorZ θbar n Ω) := by
  simp only [PhaseFactorizedSectorModel.sectorZ, M.g_neg, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, map_intCast]
  congr 2
  push_cast
  ring

/-- **Exact bridge from `ComplexAnsatz` to `PhaseFactorizedSectorModel` (`Ai:2022htq#EQ-01`).**
Under the hypotheses of `T001-60`'s `sectors_of_complexAnsatz`, `g` factors through a
`PhaseFactorizedSectorModel` on `Ω ≥ 0` iff `f (-1) 0 = conj (f 1 0)`. -/
theorem complexAnsatz_phaseFactorized_iff (g f : ℤ → ℝ → ℂ)
    (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hA : ComplexAnsatz g f) (hf0 : f 0 0 = 1)
    (hf : ∀ n, DifferentiableWithinAt ℝ (f n) (Ici 0) 0)
    (hdom : SlopeDominatedC g) :
    (∃ (M : PhaseFactorizedSectorModel) (θbar : ℝ),
      ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = M.sectorZ θbar n Ω) ↔
      f (-1) 0 = (starRingEnd ℂ) (f 1 0) := by
  constructor
  · rintro ⟨M, θbar, hM⟩
    have h1 := complexAnsatz_hasDerivWithinAt hA 1 (hf 1)
    have hm1 := complexAnsatz_hasDerivWithinAt hA (-1) (hf (-1))
    simp only [complexSlope, Int.natAbs_one, Int.natAbs_neg, ↓reduceIte] at h1 hm1
    have hconj_deriv : HasDerivWithinAt (fun Ω => (starRingEnd ℂ) (g 1 Ω))
        ((starRingEnd ℂ) (f 1 0)) (Ici 0) 0 := by
      simpa [Function.comp_def] using (Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt 0 h1)
    have heq : Set.EqOn (g (-1)) (fun Ω => (starRingEnd ℂ) (g 1 Ω)) (Ici 0) := by
      intro Ω hΩ
      dsimp only
      rw [hM (-1) Ω hΩ, hM 1 Ω hΩ, sectorZ_neg_eq_conj]
    have hm1' := hconj_deriv.congr heq (heq (Set.mem_Ici.mpr le_rfl))
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hm1 hm1'
  · intro hB
    obtain ⟨β, θ, hph⟩ := (phase_form_iff g f hconv hsum hA hf0 hf hdom).mpr hB
    refine ⟨besselModel β, θ, fun n Ω hΩ => ?_⟩
    rw [hph n Ω hΩ, PhaseFactorizedSectorModel.sectorZ, besselModel, mul_comm]

/-- **Exact bridge from `LinearAnsatzC` to `PhaseFactorizedSectorModel` (`Ai:2022htq#EQ-01`).**
Under the hypotheses of `sectors_of_linearAnsatzC`, `g` factors through a
`PhaseFactorizedSectorModel` on `Ω ≥ 0` iff the zero-sector right slope is real
(`(derivWithin (h 0) (Ici 0) 0).im = 0`) and the first-harmonic slopes are conjugate-symmetric
(`h (-1) 0 = conj (h 1 0)`). -/
theorem linearAnsatzC_phaseFactorized_iff (g h : ℤ → ℝ → ℂ)
    (hconv : SubvolumeConvolution g)
    (hsum : ∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖g n Ω‖)
    (hA : LinearAnsatzC g h) (hh0 : h 0 0 = 1)
    (hh : ∀ n, DifferentiableWithinAt ℝ (h n) (Ici 0) 0)
    (hdom : SlopeDominatedC g) :
    (∃ (M : PhaseFactorizedSectorModel) (θbar : ℝ),
      ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → g n Ω = M.sectorZ θbar n Ω) ↔
      (derivWithin (h 0) (Ici 0) 0).im = 0 ∧ h (-1) 0 = (starRingEnd ℂ) (h 1 0) := by
  constructor
  · rintro ⟨M, θbar, hM⟩
    constructor
    · have h0 := linearAnsatzC_hasDerivWithinAt hA 0 (hh 0)
      simp only [linearSlope, ↓reduceIte] at h0
      have him : HasDerivWithinAt (fun Ω => (g 0 Ω).im) (derivWithin (h 0) (Ici 0) 0).im (Ici 0) 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0 h0
      have hzero : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici 0) 0 :=
        hasDerivWithinAt_const 0 (Ici 0) 0
      have heq : Set.EqOn (fun Ω => (g 0 Ω).im) (fun _ => (0 : ℝ)) (Ici 0) := by
        intro Ω hΩ
        dsimp only
        rw [hM 0 Ω hΩ, PhaseFactorizedSectorModel.sectorZ]
        simp
      exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ him
        (hzero.congr heq (heq (Set.mem_Ici.mpr le_rfl)))
    · have h1 := linearAnsatzC_hasDerivWithinAt hA 1 (hh 1)
      have hm1 := linearAnsatzC_hasDerivWithinAt hA (-1) (hh (-1))
      simp only [linearSlope, one_ne_zero, ↓reduceIte, Int.natAbs_one, neg_eq_zero,
        Int.natAbs_neg] at h1 hm1
      have hconj_deriv : HasDerivWithinAt (fun Ω => (starRingEnd ℂ) (g 1 Ω))
          ((starRingEnd ℂ) (h 1 0)) (Ici 0) 0 := by
        simpa [Function.comp_def] using (Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt 0 h1)
      have heq : Set.EqOn (g (-1)) (fun Ω => (starRingEnd ℂ) (g 1 Ω)) (Ici 0) := by
        intro Ω hΩ
        dsimp only
        rw [hM (-1) Ω hΩ, hM 1 Ω hΩ, sectorZ_neg_eq_conj]
      exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hm1
        (hconj_deriv.congr heq (heq (Set.mem_Ici.mpr le_rfl)))
  · rintro ⟨hc_im, hB⟩
    have hg := sectors_of_linearAnsatzC g h hconv hsum hA hh0 hh hdom
    set c := derivWithin (h 0) (Ici 0) 0
    have hc_real : c = (c.re : ℂ) := Complex.ext rfl (by simp [hc_im])
    obtain ⟨ρ, θ, hA1⟩ : ∃ ρ θ : ℝ, h 1 0 = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
      ⟨_, _, (Complex.norm_mul_exp_arg_mul_I (h 1 0)).symm⟩
    have hB1 : h (-1) 0 = (ρ : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
      rw [hB, hA1, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_ofReal]
    refine ⟨expBesselModel c.re ρ, θ, fun n Ω hΩ => ?_⟩
    rw [hg n Ω hΩ, expTwoMode, hc_real, hA1, hB1, twoMode_phase,
      PhaseFactorizedSectorModel.sectorZ, expBesselModel]
    simp only [expBessel, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_re]
    ring

/-! ## Part 5: Sharpness witnesses -/

/-- A purely imaginary zero-sector shift `exp (i Ω) · δ_{n,0}` satisfies all `LinearAnsatzC`
hypotheses and conjugate symmetry `h (-1) 0 = conj (h 1 0)` (`0 = 0`), yet fails to factor
through any `PhaseFactorizedSectorModel` because `c.im = 1 ≠ 0`. -/
theorem imagShift_not_phaseFactorized :
    SubvolumeConvolution (expTwoMode Complex.I 0 0) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → Summable fun n : ℤ => ‖expTwoMode Complex.I 0 0 n Ω‖) ∧
    SlopeDominatedC (expTwoMode Complex.I 0 0) ∧
    LinearAnsatzC (expTwoMode Complex.I 0 0) (expTwoModeH Complex.I 0 0) ∧
    expTwoModeH Complex.I 0 0 (-1) 0 = (starRingEnd ℂ) (expTwoModeH Complex.I 0 0 1 0) ∧
    ¬ ∃ (M : PhaseFactorizedSectorModel) (θbar : ℝ),
      ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → expTwoMode Complex.I 0 0 n Ω = M.sectorZ θbar n Ω := by
  refine ⟨expTwoMode_convolution Complex.I 0 0, fun Ω _ => expTwoMode_summable Complex.I 0 0 Ω,
    expTwoMode_slopeDominated Complex.I 0 0, expTwoMode_linearAnsatzC Complex.I 0 0, ?_, ?_⟩
  · simp [expTwoModeH, twoModeF, twoModeCoeff]
  · rintro ⟨M, θbar, hM⟩
    have h1 := hM 0 (Real.pi / 2) (by positivity)
    have htwo : twoMode (0 : ℂ) 0 (Real.pi / 2) 0 = 1 := by
      rw [twoMode_eq_pow_mul_twoModeF, Int.natAbs_zero, pow_zero, one_mul]
      unfold twoModeF
      rw [tsum_eq_single 0]
      · simp [twoModeCoeff]
      · intro j hj
        simp [twoModeCoeff, zero_pow hj]
    simp only [expTwoMode, htwo, mul_one, PhaseFactorizedSectorModel.sectorZ, Int.cast_zero,
      mul_zero, zero_mul, Complex.exp_zero, one_mul] at h1
    have him := congrArg Complex.im h1
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_two, Complex.ofReal_im] at him
    norm_num at him

/-- The asymmetric `ratioModel 1 2` satisfies all `ComplexAnsatz` hypotheses (hence `c.im = 0`),
yet fails to factor through any `PhaseFactorizedSectorModel` because `f (-1) 0 ≠ conj (f 1 0)`. -/
theorem ratioModel_not_phaseFactorized :
    ¬ ∃ (M : PhaseFactorizedSectorModel) (θbar : ℝ),
      ∀ (n : ℤ) (Ω : ℝ), 0 ≤ Ω → ratioModel 1 2 n Ω = M.sectorZ θbar n Ω := by
  have hhyp := ratioModel_hypotheses 1 (by norm_num : (2 : ℝ) ≠ 0)
  rw [complexAnsatz_phaseFactorized_iff (ratioModel 1 2) (ratioF 1 2)
    hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2.1 hhyp.2.2.2.2.1 hhyp.2.2.2.2.2]
  simp only [ratioF_one, ratioF_neg_one, Complex.ofReal_one, one_mul, Complex.conj_ofReal]
  norm_num

/-! ## Provenance -/

/-- Provenance: bidirectional linear-in-`Ω` classification extending `Ai:2022htq#EQ-02` and
`Ai:2024cnp#EQ-14`, `#ASSUMP-06`. -/
def t001_70_linear_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.LinearSmallVolume.expTwoMode_iff"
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
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

/-- Provenance: exact `PhaseFactorizedSectorModel` factorization bridge for `Ai:2022htq#EQ-01`. -/
def t001_70_bridge_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.LinearSmallVolume.linearAnsatzC_phaseFactorized_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 135
    lineEnd := 142
    latexLabel := some "eq:Ztildeg"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-06"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .medium
  }

end

end LeanHEP.Topics.StrongCP.LinearSmallVolume
