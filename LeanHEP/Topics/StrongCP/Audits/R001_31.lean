/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_31

/-!
# Blind Adversarial Audit Witness for `R001-31` (Reviewing `T001-31`)

`T001-31` (`track: extension`) formalizes the outer cutoff limit for a general sector
observable in `LeanHEP/Topics/StrongCP/Extensions/T001_31.lean`. This file certifies
`T001-31` by exercising `OuterCutoff` across three regimes:

1. **Non-vacuity for even denominator (`r001_31_nonvacuous_even_denom`):**
   A concrete `PhaseFactorizedSectorModel` (`constOneModel`, `g n Ω = 1`) satisfies
   `UniformSectorRatioAsymptotic`, and for `obs n Ω = 2` (`c = 2 ≠ 0`) at `θ = 2π * 1 / 2`
   (`q = 2` even), `even_denominator` establishes the volume-first `IteratedLimit` to `2`.
2. **Zero-angle coverage via `volume_first` (`r001_31_zero_angle_volume_first`):**
   At `θ = 0` (odd reduced denominator `q = 1`), `phaseWindowSum 0 N = 2N + 1 ≠ 0` for all `N`,
   so `volume_first` establishes the volume-first `IteratedLimit` to `2`.
3. **Odd-denominator boundary (`r001_31_odd_denom_vanishes_infinitely_often`):**
   At `θ = 2π/3`, `phaseWindowSum (2π/3) (3k + 1) = 0` for every `k : ℕ`, proving
   `¬ (∀ᶠ N in atTop, phaseWindowSum (2π/3) N ≠ 0)` (confirming that `hθ` in `volume_first`
   genuinely excludes odd reduced denominators `q > 1`).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_31

open Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OuterCutoff

noncomputable section

/-- Constant-1 parity-symmetric model satisfying `UniformSectorRatioAsymptotic`. -/
def constOneModel : PhaseFactorizedSectorModel where
  g _ _ := 1
  g_neg _ _ := rfl

lemma constOneModel_asymp : UniformSectorRatioAsymptotic constOneModel where
  g0_eventually_ne_zero := Eventually.of_forall fun _ => one_ne_zero
  ratio_tendsto_one _ := by
    simp only [constOneModel, div_one]
    exact tendsto_const_nhds

/-- Non-vacuity witness for `even_denominator` at `θ = 2π * 1 / 2` (`q = 2`) with `c = 2 ≠ 0`. -/
theorem r001_31_nonvacuous_even_denom :
    IteratedLimit (constOneModel.truncatedCorrelatorRatio (fun _ _ => (2 : ℂ))
      (2 * Real.pi * (1 : ℤ) / (2 : ℕ))) atTop atTop 2 := by
  refine even_denominator constOneModel constOneModel_asymp (fun _ _ => (2 : ℂ)) 2 ?_
    (1 : ℤ) (q := 2) (by decide) (by decide) ⟨1, rfl⟩
  intro _
  simp only [constOneModel, Complex.ofReal_one, div_one]
  exact tendsto_const_nhds

/-- Coverage at `θ = 0` via `volume_first` (since `phaseWindowSum 0 N = 2N + 1 ≠ 0`). -/
theorem r001_31_zero_angle_volume_first :
    IteratedLimit (constOneModel.truncatedCorrelatorRatio (fun _ _ => (2 : ℂ)) 0)
      atTop atTop 2 := by
  refine volume_first constOneModel constOneModel_asymp (fun _ _ => (2 : ℂ)) 2 ?_ 0 ?_
  · intro _
    simp only [constOneModel, Complex.ofReal_one, div_one]
    exact tendsto_const_nhds
  · refine Eventually.of_forall fun N => ?_
    unfold phaseWindowSum sectorWindow
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
      Int.card_Icc, nsmul_eq_mul, mul_one]
    have hpos : (0 : ℤ) < (N : ℤ) + 1 - -(N : ℤ) := by omega
    have hne : ((N : ℤ) + 1 - -(N : ℤ)).toNat ≠ 0 := by omega
    exact Nat.cast_ne_zero.mpr hne

/-- Auxiliary cube-root-of-unity sum `1 + exp(2πi/3) + exp(-2πi/3) = 0`. -/
lemma cube_root_sum_zero :
    (1 : ℂ) + Complex.exp (Complex.I * (1 : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
      Complex.exp (Complex.I * (-1 : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) = 0 := by
  have h1 : Complex.I * (1 : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by ring
  have h2 : Complex.I * (-1 : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) =
      (-((2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  have hcos : Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) = -(1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos, show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    push_cast; ring
  rw [hcos]
  ring

/-- Odd-denominator boundary: at `θ = 2π/3`, `phaseWindowSum (2π/3) 1 = 0`, and more
generally `phaseWindowSum (2π/3) (3k + 1) = 0` for all `k : ℕ`, so `hθ` in `volume_first`
fails at `θ = 2π/3`. -/
theorem r001_31_odd_denom_vanishes_infinitely_often :
    (∀ k : ℕ, phaseWindowSum (2 * Real.pi / 3) (3 * k + 1) = 0) ∧
      ¬ (∀ᶠ N in atTop, phaseWindowSum (2 * Real.pi / 3) N ≠ 0) := by
  have hper (m : ℤ) :
      Complex.exp (Complex.I * ((m + 3 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
    have hsplit : Complex.I * ((m + 3 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) =
        Complex.I * (m : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have htriple (m : ℤ) :
      Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((m + 2 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) = 0 := by
    have hfactor :
        Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((m + 2 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
          ((1 : ℂ) + Complex.exp (Complex.I * (1 : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * (-1 : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ))) := by
      rw [mul_add, mul_add, mul_one, ← Complex.exp_add, ← Complex.exp_add]
      have ha : Complex.I * ((m + 1 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) +
          Complex.I * (1 : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) =
          Complex.I * ((m + 2 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
      have hb : Complex.I * ((m + 1 : ℤ) : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) +
          Complex.I * (-1 : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) =
          Complex.I * (m : ℂ) * ((2 * Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [ha, hb]; ring
    rw [hfactor, cube_root_sum_zero, mul_zero]
  have hall : ∀ k : ℕ, phaseWindowSum (2 * Real.pi / 3) (3 * k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      unfold phaseWindowSum sectorWindow
      have hset : Finset.Icc (-((3 * 0 + 1 : ℕ) : ℤ)) ((3 * 0 + 1 : ℕ) : ℤ) = {-1, 0, 1} := by
        decide
      rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
      linear_combination cube_root_sum_zero
    | succ k ih =>
      unfold phaseWindowSum sectorWindow at ih ⊢
      have hstep :
          Finset.Icc (-((3 * (k + 1) + 1 : ℕ) : ℤ)) ((3 * (k + 1) + 1 : ℕ) : ℤ) =
            Finset.Icc (-((3 * k + 1 : ℕ) : ℤ)) ((3 * k + 1 : ℕ) : ℤ) ∪
              {-(3 * k + 4 : ℤ), -(3 * k + 3 : ℤ), -(3 * k + 2 : ℤ),
                (3 * k + 2 : ℤ), (3 * k + 3 : ℤ), (3 * k + 4 : ℤ)} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hdisj : Disjoint (Finset.Icc (-((3 * k + 1 : ℕ) : ℤ)) ((3 * k + 1 : ℕ) : ℤ))
          {-(3 * k + 4 : ℤ), -(3 * k + 3 : ℤ), -(3 * k + 2 : ℤ),
            (3 * k + 2 : ℤ), (3 * k + 3 : ℤ), (3 * k + 4 : ℤ)} := by
        rw [Finset.disjoint_left]
        intro x hx hmem
        simp only [Finset.mem_Icc] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        omega
      rw [hstep, Finset.sum_union hdisj, ih, zero_add]
      rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.sum_singleton]
      have hneg := htriple (-(3 * k + 4 : ℤ))
      have hpos := htriple (3 * k + 2 : ℤ)
      have ha1 : (-(3 * k + 4 : ℤ) + 1 : ℤ) = -(3 * k + 3 : ℤ) := by omega
      have ha2 : (-(3 * k + 4 : ℤ) + 2 : ℤ) = -(3 * k + 2 : ℤ) := by omega
      have hb1 : ((3 * k + 2 : ℤ) + 1 : ℤ) = (3 * k + 3 : ℤ) := by omega
      have hb2 : ((3 * k + 2 : ℤ) + 2 : ℤ) = (3 * k + 4 : ℤ) := by omega
      rw [ha1, ha2] at hneg
      rw [hb1, hb2] at hpos
      linear_combination hneg + hpos
  refine ⟨hall, ?_⟩
  intro hev
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  exact hN0 (3 * N0 + 1) (by omega) (hall N0)

end

end LeanHEP.Topics.StrongCP.Audits.R001_31
