/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.LimitNoncommutativityModel
import LeanHEP.Topics.StrongCP.Extensions.T001_15

/-!
# Blind Adversarial Audit Witness for `R001-13` (Reviewing `T001-13`)

Certifies `LeanHEP.Topics.StrongCP.GeometricSectors` (`LimitNoncommutativityModel.lean`). This
witness strengthens its result for the zero-sector observable `corr θ N Ω = (1 - q)/Z_N(θ, Ω)`,
where `q = 1 - exp(-Ω)` and `Z_N` is the truncated partition of the geometric model.

1. **Cutoff-first limit at every angle (`r001_13_cutoff_first_all_theta`):** for every real
   `θ`, `lim_{Ω→∞} lim_{N→∞} corr θ N Ω = kernel θ 1 / 2`, and `kernel θ 1 / 2 = 1 - cos θ`
   (`kernel_one_half`). `T001-13` states this iterated limit only at `θ = 0` and `θ = π`.
2. **The limits also disagree at `θ = π/2` (`r001_13_limits_disagree_quarter`):** the
   volume-first limit is `0`. This follows from `T001-13`'s `volume_first`, because
   `phaseWindowSum (π/2) N ≠ 0` for every `N` by `T001-15`'s even-denominator theorem. The
   cutoff-first limit is `1`. So `LimitsDisagree (corr (π/2)) atTop atTop` holds with values
   `0` and `1`. The disagreement is not special to `θ = π`, where the values are `0` and `2`.
3. **General form (`r001_13_limits_disagree_of`):** if `phaseWindowSum θ N` is eventually nonzero
   in `N` and `cos θ ≠ 1`, the two orders disagree, with values `0` and `1 - cos θ`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_13

open Filter Topology
open LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.GeometricSectors
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel

/-- For `Ω ≥ 0` the cutoff limit of the zero-sector observable is `kernel θ q / (1 + q)`. -/
lemma corr_cutoff_limit (θ : ℝ) {Ω : ℝ} (hΩ : 0 ≤ Ω) :
    Tendsto (fun N => corr θ N Ω) atTop (𝓝 (kernel θ (q Ω) / (1 + (q Ω : ℂ)))) := by
  obtain ⟨hZ, hk, _⟩ := partition_cutoff_limit θ hΩ
  obtain ⟨hq0, hq1⟩ := q_range hΩ
  have h1q : (1 : ℂ) - (q Ω : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have h1q' : (1 : ℂ) + (q Ω : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  have hsq : (1 : ℂ) - (q Ω : ℂ) ^ 2 ≠ 0 := by
    rw [show (1 : ℂ) - (q Ω : ℂ) ^ 2 = (1 - (q Ω : ℂ)) * (1 + (q Ω : ℂ)) by ring]
    exact mul_ne_zero h1q h1q'
  have hlim : (1 - (q Ω : ℂ) ^ 2) / kernel θ (q Ω) ≠ 0 := div_ne_zero hsq hk
  have h := (tendsto_const_nhds (x := ((1 - q Ω : ℝ) : ℂ))).div hZ hlim
  simp_rw [corr_eq]
  convert h using 2
  push_cast
  field_simp
  ring

/-- **Cutoff-first limit at every angle:** for every real `θ`,
`lim_{Ω→∞} lim_{N→∞} corr θ N Ω = kernel θ 1 / 2`, that is `1 - cos θ`. -/
theorem r001_13_cutoff_first_all_theta (θ : ℝ) :
    IteratedLimit (fun Ω N => corr θ N Ω) atTop atTop (kernel θ 1 / 2) := by
  refine ⟨fun Ω => kernel θ (q Ω) / (1 + (q Ω : ℂ)), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Ω hΩ
    exact corr_cutoff_limit θ hΩ
  · have h := (kernel_limit θ).div (tendsto_const_nhds.add complex_q_limit)
      (by norm_num : (1 : ℂ) + 1 ≠ 0)
    convert h using 2
    norm_num

/-- The cutoff-first value as a cosine: `kernel θ 1 / 2 = 1 - cos θ`. -/
lemma kernel_one_half (θ : ℝ) : kernel θ 1 / 2 = 1 - (Real.cos θ : ℂ) := by
  have h : phasePair θ 1 = 2 * (Real.cos θ : ℂ) := by
    simp only [phasePair, pow_one, ← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
    ring_nf
  simp only [kernel, h]
  ring

/-- **General disagreement:** whenever `phaseWindowSum θ N` is eventually nonzero in `N` and
`cos θ ≠ 1`, the two orders of limits disagree, with volume-first value `0` and cutoff-first value
`1 - cos θ`. -/
theorem r001_13_limits_disagree_of (θ : ℝ) (hθ : ∀ᶠ N in atTop, phaseWindowSum θ N ≠ 0)
    (hc : Real.cos θ ≠ 1) : LimitsDisagree (corr θ) atTop atTop := by
  refine ⟨0, kernel θ 1 / 2, ?_, volume_first θ hθ, r001_13_cutoff_first_all_theta θ⟩
  rw [kernel_one_half]
  intro h
  apply hc
  have h' : ((Real.cos θ : ℝ) : ℂ) = 1 := by linear_combination h
  exact_mod_cast h'

/-- `kernel (π/2) 1 = 2`, so the cutoff-first limit at `θ = π/2` is `1`. -/
lemma kernel_quarter : kernel (Real.pi / 2) 1 = 2 := by
  have hI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  simp only [kernel, phasePair, pow_one, hI, Complex.inv_I]
  ring

/-- **The two orders of limits also disagree at `θ = π/2`,** with values `0` (volume first) and
`1` (cutoff first). -/
theorem r001_13_limits_disagree_quarter :
    LimitsDisagree (corr (Real.pi / 2)) atTop atTop := by
  have hP : ∀ N : ℕ, phaseWindowSum (Real.pi / 2) N ≠ 0 := by
    intro N
    have h := OddRootOfUnityClassification.phaseWindowSum_ne_zero_of_even_denom 1 (q := 4)
      (by norm_num) (by norm_num) (by decide) N
    convert h using 2
    push_cast
    ring
  refine ⟨0, 1, zero_ne_one, volume_first _ (Eventually.of_forall hP), ?_⟩
  have h := r001_13_cutoff_first_all_theta (Real.pi / 2)
  rw [kernel_quarter, div_self (two_ne_zero)] at h
  exact h

end LeanHEP.Topics.StrongCP.Audits.R001_13
