/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_129

/-!
# Concrete witnesses and boundary checks for R001-129 (audit of T001-129)

Audits `T001_129.lean` across `Ai:2024cnp#CLAIM-01` and
`Ai:2020ptm#EQ-17`, `#LIMIT-04`, `#LIMIT-06`.
Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.

We construct concrete non-vacuous witnesses covering all major regimes:
1. Signed scales (`κ = -1, 0, 1`): cancelling window `φ = -π / 3` at `κ = -1, N = 1`
   (effective angle `ψ = 2π / 3`, giving `meanDensity → 4i√3`, `raw → -4`, no volume-first
   iterated limit, cutoff-first limit `i√3`, and non-commutation), opposite-order disagreement
   for `raw (-1) 0` (`0` vs. `-2`), and zero-scale vs. nonzero-scale local analyticity at
   `φ = π / 3`.
2. Finite-cutoff denominator zeros and totalized division at `N = 1`: uniform zero-free
   neighborhood near `0` across all `Ω > 0` for `κ = 1`, zero at `φ = π` for `κ = 1` with zero
   numerator, interior `h ∈ (0, π)` denominator zero with nonzero numerator where totalized
   `meanDensity 1 h 1 Ω = 0`, and `κ = -1` zero at `h = 0` with zero numerator.
3. Fixed-sector cluster quotients: cubic growing-index regime `d_n = 2(n+1)^2, b_n = (n+1)^3`
   at `a = 1` (diverging `indexCost`, vanishing `I_{d_n}(2b_n)/I_0(2b_n)`, vanishing window
   difference for both `M_n = n + 1` and fixed `M = 2`, convergence to `localRatio` for
   `M_n = n + 1`, and persistent positive bias for fixed `M = 2`), `C = 0` relative-error
   impossibility at `(a, b, M, d) = (1, 2, 3, 5)`, and fixed-cutoff `growing_interior`
   convergence with `keep = true`, fixed `b_n = 1`, and `d_n = (n + 1)^2`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_129

noncomputable section

open Filter Topology Complex
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.Extensions
open LeanHEP.Topics.StrongCP.Extensions.T001_129

lemma phaseWindowSum_two_pi_div_three_one :
    phaseWindowSum (2 * Real.pi / 3) 1 = 0 := by
  have h := T001_118.moving_cancellation (show 0 < (1 : ℕ) by decide)
  rw [T001_118.movingAngle] at h
  convert h using 2
  norm_num

/-- Concrete signed-scale witness covering `κ = -1, 0, 1`:
1. At `κ = -1, φ = -π / 3, N = 1` (`ψ = φ + π = 2π / 3`), `meanDensity` tends to `4i√3` and
   `raw` tends to `-4`; no volume-first iterated limit exists, cutoff-first equals `i√3`, and
   the two orders do not commute.
2. At `κ = -1, φ = 0`, `meanDensity` commutes at `0`, while `raw` has volume-first limit `0`
   and cutoff-first limit `-2`.
3. At `φ = π / 3`, local analyticity of the volume-first mean holds for `κ = 0` and fails for
   `κ = 1`. -/
theorem witness_signed_scales_and_analyticity :
    Tendsto (T001_117.meanDensity (-1) (-Real.pi / 3) 1) atTop (𝓝 (4 * I * (Real.sqrt 3 : ℂ))) ∧
    Tendsto (T001_103.raw (-1) (-Real.pi / 3) 1) atTop (𝓝 (-4 : ℂ)) ∧
    (¬ ∃ L : ℂ, IteratedLimit (T001_117.meanDensity (-1) (-Real.pi / 3)) atTop atTop L) ∧
    IteratedLimit (fun Ω N => T001_117.meanDensity (-1) (-Real.pi / 3) N Ω) atTop atTop
      ((Real.sqrt 3 : ℂ) * I) ∧
    (¬ ∃ L : ℂ, LimitsCommuteAt (T001_117.meanDensity (-1) (-Real.pi / 3)) atTop atTop L) ∧
    LimitsCommuteAt (T001_117.meanDensity (-1) 0) atTop atTop 0 ∧
    IteratedLimit (T001_103.raw (-1) 0) atTop atTop 0 ∧
    IteratedLimit (fun Ω N => T001_103.raw (-1) 0 N Ω) atTop atTop (-2 : ℂ) ∧
    (∃ f : ℝ → ℂ, AnalyticAt ℝ f (Real.pi / 3) ∧
      ∀ᶠ ψ in 𝓝 (Real.pi / 3), IteratedLimit (T001_117.meanDensity 0 ψ) atTop atTop (f ψ)) ∧
    (¬ ∃ f : ℝ → ℂ, AnalyticAt ℝ f (Real.pi / 3) ∧
      ∀ᶠ ψ in 𝓝 (Real.pi / 3), IteratedLimit (T001_117.meanDensity 1 ψ) atTop atTop (f ψ)) := by
  have hpsi : (-Real.pi / 3 : ℝ) + Real.pi = 2 * Real.pi / 3 := by ring
  have hzero : phaseWindowSum (-Real.pi / 3 + Real.pi) 1 = 0 := by
    rw [hpsi]
    exact phaseWindowSum_two_pi_div_three_one
  have hfix := signed_fixed_limits (-1) (-Real.pi / 3) 1
  simp only [show (-1 : ℝ) < 0 by norm_num, ↓reduceIte, hzero, abs_neg, abs_one] at hfix
  have htan : Real.tan ((-Real.pi / 3 + Real.pi) / 2) = Real.sqrt 3 := by
    rw [hpsi, show (2 * Real.pi / 3) / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three]
  rw [htan] at hfix
  have hmean_fix : Tendsto (T001_117.meanDensity (-1) (-Real.pi / 3) 1) atTop
      (𝓝 (4 * I * (Real.sqrt 3 : ℂ))) := by
    simpa [mul_assoc] using hfix.1
  have hraw_fix : Tendsto (T001_103.raw (-1) (-Real.pi / 3) 1) atTop (𝓝 (-4 : ℂ)) := by
    simpa using hfix.2
  have hnolim : ¬ ∃ L : ℂ, IteratedLimit (T001_117.meanDensity (-1) (-Real.pi / 3)) atTop atTop L := by
    rintro ⟨L, hL⟩
    have h := ((mean_signed_volume_iff (-1) (-Real.pi / 3) L).mp hL).1
    rcases h with hz | hreg
    · norm_num at hz
    · have h1 := hreg 1
      simp only [show (-1 : ℝ) < 0 by norm_num, ↓reduceIte] at h1
      exact h1 hzero
  have hcut : IteratedLimit (fun Ω N => T001_117.meanDensity (-1) (-Real.pi / 3) N Ω) atTop atTop
      ((Real.sqrt 3 : ℂ) * I) := by
    have h := mean_signed_cutoff (-1) (-Real.pi / 3)
    have hsin : 2 * (-1 : ℝ) * Real.sin (-Real.pi / 3) = Real.sqrt 3 := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_three]
      ring
    rwa [hsin] at h
  have hnocomm : ¬ ∃ L : ℂ,
      LimitsCommuteAt (T001_117.meanDensity (-1) (-Real.pi / 3)) atTop atTop L := by
    rintro ⟨L, hL⟩
    exact hnolim ⟨L, hL.1⟩
  have hcomm0 : LimitsCommuteAt (T001_117.meanDensity (-1) 0) atTop atTop 0 :=
    (signed_commute_iff (-1) 0 0).mpr ⟨.inr ⟨0, by simp⟩, rfl⟩
  have hraw0_vol : IteratedLimit (T001_103.raw (-1) 0) atTop atTop 0 :=
    signed_reference_volume (-1)
  have hraw0_cut : IteratedLimit (fun Ω N => T001_103.raw (-1) 0 N Ω) atTop atTop (-2 : ℂ) := by
    simpa using (signed_cutoff_response (-1) 0).2
  have hana0 : ∃ f : ℝ → ℂ, AnalyticAt ℝ f (Real.pi / 3) ∧
      ∀ᶠ ψ in 𝓝 (Real.pi / 3), IteratedLimit (T001_117.meanDensity 0 ψ) atTop atTop (f ψ) :=
    (mean_volume_analytic_iff 0 (Real.pi / 3)).mpr rfl
  have hana1 : ¬ ∃ f : ℝ → ℂ, AnalyticAt ℝ f (Real.pi / 3) ∧
      ∀ᶠ ψ in 𝓝 (Real.pi / 3), IteratedLimit (T001_117.meanDensity 1 ψ) atTop atTop (f ψ) := by
    rw [mean_volume_analytic_iff]
    norm_num
  exact ⟨hmean_fix, hraw_fix, hnolim, hcut, hnocomm, hcomm0, hraw0_vol, hraw0_cut, hana0, hana1⟩

/-- Concrete finite-cutoff denominator zero and totalized-division witnesses at `N = 1`:
1. `κ = 1`: uniform zero-free neighborhood near `0` across all `Ω > 0`.
2. `κ = 1, h = π`: positive volume where both denominator and first numerator vanish.
3. `κ = 1`: positive volume and interior `h ∈ (0, π)` where denominator vanishes, first
   numerator is nonzero, and Lean's totalized `meanDensity 1 h 1 Ω` evaluates to `0`.
4. `κ = -1, h = 0`: positive volume where both denominator and first numerator vanish. -/
theorem witness_denominator_zeros_and_totalized_div :
    (∀ᶠ h : ℝ in 𝓝 0, ∀ Ω : ℝ, 0 < Ω →
      (Ω : ℂ) * ∑ j ∈ sectorWindow 1, phaseExp h ^ j * (T001_92.sectorZ j (1 * Ω) : ℂ) ≠ 0) ∧
    (∃ Ω : ℝ, 0 < Ω ∧
      (∑ j ∈ sectorWindow 1, phaseExp Real.pi ^ j * (T001_92.sectorZ j (1 * Ω) : ℂ)) = 0 ∧
      (∑ j ∈ sectorWindow 1, (j : ℂ) * phaseExp Real.pi ^ j *
        (T001_92.sectorZ j (1 * Ω) : ℂ)) = 0) ∧
    (∃ Ω : ℝ, 0 < Ω ∧ ∃ h ∈ Set.Ioo 0 Real.pi,
      (∑ j ∈ sectorWindow 1, phaseExp h ^ j * (T001_92.sectorZ j (1 * Ω) : ℂ)) = 0 ∧
      (∑ j ∈ sectorWindow 1, (j : ℂ) * phaseExp h ^ j * (T001_92.sectorZ j (1 * Ω) : ℂ)) ≠ 0 ∧
      T001_117.meanDensity 1 h 1 Ω = 0) ∧
    (∃ Ω : ℝ, 0 < Ω ∧
      (∑ j ∈ sectorWindow 1, phaseExp 0 ^ j * (T001_92.sectorZ j ((-1) * Ω) : ℂ)) = 0 ∧
      (∑ j ∈ sectorWindow 1, (j : ℂ) * phaseExp 0 ^ j *
        (T001_92.sectorZ j ((-1) * Ω) : ℂ)) = 0) := by
  refine ⟨fixed_cutoff_zero_free one_pos 1, ?_, ?_, ?_⟩
  · obtain ⟨Ω, hΩ, hd⟩ := three_terms_zero_pi (κ := 1) one_pos
    exact ⟨Ω, hΩ, hd, endpoint_numerator_zero (1 * Ω) 1 (.inr rfl)⟩
  · obtain ⟨Ω, hΩ, hh⟩ :=
      ((eventually_gt_atTop (0 : ℝ)).and (three_terms_nonzero_numerator (κ := 1) one_pos)).exists
    exact ⟨Ω, hΩ, hh⟩
  · obtain ⟨Ω, hΩ, hd⟩ := negative_scale_zero (κ := -1) (by norm_num)
    exact ⟨Ω, hΩ, hd, endpoint_numerator_zero ((-1) * Ω) 1 (.inl rfl)⟩

/-- Concrete witnesses for the fixed-sector cluster quotient (`Scale`, `Windows`, `Interior`):
1. Along `d_n = 2(n+1)^2, b_n = (n+1)^3` at `a = 1`, `s = {()}, B = 1, m = 1, c = 1`:
   `indexCost` diverges for `M_n = n + 1`, `I_{d_n}(2b_n)/I_0(2b_n) → 0`, yet the retained vs.
   flattened window difference vanishes for both `M_n = n + 1` and fixed `M = 2`; `M_n = n + 1`
   recovers `localRatio`, while fixed `M = 2` retains strictly positive bias.
2. At `(a, b, M, d) = (1, 2, 3, 5)` with shifts `(-1, 1)` and weights `(1, -1)`: `C = 0`,
   flattened ratio `A = 0`, exact ratio `R = 5 / 3`, and `100 * ‖C‖ < ‖A - R‖`.
3. Fixed-cutoff `growing_interior`: for `keep = true`, fixed `M = 1`, `a_n = n + 1`, constant
   `b_n = 1`, and unbounded `d_n = (n + 1)^2`, `approxRatio` converges to `1`. -/
theorem witness_cluster_quotient_regimes :
    let d : ℕ → ℤ := fun n => 2 * ((n : ℤ) + 1) ^ 2
    let b : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ 3
    let s : Finset Unit := {()}
    let B : Unit → ℂ := fun _ => 1
    let m : Unit → ℤ := fun _ => 1
    Tendsto (fun n => T001_119.indexCost (b n) (n + 1) (d n)) atTop atTop ∧
    Tendsto (fun n => besselI (d n) (2 * b n) / besselI 0 (2 * b n)) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖T001_119.approxRatio false s B m 1 (d n) 1 (b n) (n + 1) -
      T001_119.approxRatio true s B m 1 (d n) 1 (b n) (n + 1)‖) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖T001_119.approxRatio false s B m 1 (d n) 1 (b n) 2 -
      T001_119.approxRatio true s B m 1 (d n) 1 (b n) 2‖) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖T001_119.approxRatio false s B m 1 (d n) 1 (b n) (n + 1) -
      T001_93.localRatio s B m 1 (d n) 1 (b n)‖) atTop (𝓝 0) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop,
      ε < ‖T001_119.approxRatio false s B m 1 (d n) 1 (b n) 2 -
        T001_93.localRatio s B m 1 (d n) 1 (b n)‖) ∧
    (T001_119.approxRatio false (Finset.univ : Finset (Fin 2)) ![1, -1] ![-1, 1] 1 5 1 2 3 = 0 ∧
      T001_93.localRatio (Finset.univ : Finset (Fin 2)) ![1, -1] ![-1, 1] 1 5 1 2 = (5 / 3 : ℂ) ∧
      (100 : ℝ) * ‖(0 : ℂ)‖ <
        ‖T001_119.approxRatio false (Finset.univ : Finset (Fin 2)) ![1, -1] ![-1, 1] 1 5 1 2 3 -
          T001_93.localRatio (Finset.univ : Finset (Fin 2)) ![1, -1] ![-1, 1] 1 5 1 2‖) ∧
    Tendsto (fun n : ℕ => T001_119.approxRatio true s B m 1 (((n : ℤ) + 1) ^ 2) ((n : ℝ) + 1) 1 1)
      atTop (𝓝 (1 : ℂ)) := by
  intro d b s B m
  have hb : ∀ n, 0 < b n := fun n => by unfold b; positivity
  have hcomp := cubic_scale_comparison (a := fun _ => (1 : ℝ)) (fun _ => one_pos) (fun n => n + 1)
  have hgrow := cubic_ratios s B m 1 (a := 1) one_pos (fun n => n + 1)
  have hfix := cubic_ratios s B m 1 (a := 1) one_pos (fun _ => 2)
  have hM : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_add_atTop_nat 1
  have hbias := persistent_shift (a := 1) (b := b) (d := d) one_pos hb
    cubic_outer.1 cubic_outer.2 2
  have hzero := no_relative_error_at_zero (a := 1) (b := 2) (by norm_num) (by norm_num) 3
    (d := 5) (by decide)
  have hint := growing_interior true s B m 1 1
    (a := fun n : ℕ => (n : ℝ) + 1) (b := fun _ => (1 : ℝ)) (d := fun n : ℕ => ((n : ℤ) + 1) ^ 2)
    (fun n => by positivity) (fun _ => one_pos)
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine ⟨hcomp.2.2, hgrow.1, hgrow.2.1, hfix.2.1, hgrow.2.2.1 hM, hbias, ?_, ?_⟩
  · refine ⟨hzero.2.1, ?_, ?_⟩
    · rw [hzero.2.2.1]
      norm_num
    · have hK := hzero.2.2.2 100
      simpa [hzero.1] using hK
  · simpa [s, B, m] using hint

end
end LeanHEP.Topics.StrongCP.Audits.R001_129
