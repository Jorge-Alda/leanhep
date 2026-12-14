/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Claims.SubvolumeConvolution

/-!
# Constant vs Sector-Dependent Phase Consistency (`T001-30`)

Classification of phase factors compatible with `SubvolumeConvolution`
(`Ai:2024cnp#EQ-14`, `cpconservation.tex:L644-L646`, formalized in
`LeanHEP.Topics.StrongCP.Claims.SubvolumeConvolution`), for a real sector
weight `g : ℤ → ℝ → ℝ` satisfying `SubvolumeConvolution g`:

1. **Constant scaling.** For `c : ℂ`, the scaled weight
   `n Ω ↦ c * (g n Ω : ℂ)` satisfies `SubvolumeConvolution` iff either `g`
   vanishes at every `(n, Ω ≥ 0)`, or `c = 0`, or `c = 1`
   (`subvolumeConvolution_const_mul_iff`). Hence, under the nonvanishing
   hypothesis `∃ n Ω, 0 ≤ Ω ∧ g n Ω ≠ 0`, the exact set of admissible
   constants is `{0, 1}` (`const_mul_set_eq`).
2. **Sector-dependent phase.** For every `φ : ℝ`, the weight
   `n Ω ↦ exp (i n φ) * (g n Ω : ℂ)` satisfies `SubvolumeConvolution` iff
   `g` does (`subvolumeConvolution_exp_mul_iff`). This is the parity-free
   generalization of `subvolume_convolution_iff`: no parity hypothesis
   (`g_neg`) on `g` is used, only `exp (i k φ) * exp (i (n-k) φ) = exp (i n φ)`.
3. **Printed sector-independent phase (`Ai:2024cnp#EQ-15`,
   `cpconservation.tex:L657-L659`).** With a nonzero value of `g` as above,
   the constant-phase weight with `ψ = θ + α` satisfies
   `SubvolumeConvolution` iff `θ + α ∈ 2πℤ`
   (`printed_eq15_const_phase_iff`). So the sector-independent exponential
   printed at L658 is convolution-consistent only in that discrete case,
   whereas the sector-dependent exponential printed at L650 is consistent
   for every `θ + α`.

**Scope honesty.** This file proves only the phase-consistency classification
for an abstract real `g` satisfying `SubvolumeConvolution g`. It does *not*
prove that the Bessel function `I_Δn` satisfies the convolution law, nor the
full printed identity `Z_Δn(Ω) = e^{i(θ+α)} I_Δn(2βΩ)` of
`Ai:2024cnp#EQ-15`; that equation is therefore at most partially formalized
here (see `claims.yaml`).

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L644-L659` (`Ai:2024cnp#EQ-14`, `#EQ-15`)
- **Signed-By:** `@Jorge-Alda` | `model: Muse Ember 1.1` | `effort: high`
-/

namespace LeanHEP.Topics.StrongCP.PhaseConsistency

open LeanHEP.Topics.StrongCP

/-- `SubvolumeConvolution` repackaged as a single `HasSum` statement
(same internal `law` as in `subvolume_convolution_iff`). -/
theorem subvolumeConvolution_iff_hasSum {K : Type*} [NormedCommRing K]
    (w : ℤ → ℝ → K) :
    SubvolumeConvolution w ↔ ∀ (n : ℤ) (u v : ℝ), 0 ≤ u → 0 ≤ v →
      HasSum (fun k : ℤ => w k u * w (n - k) v) (w n (u + v)) := by
  constructor
  · intro h n u v hu hv
    exact (h.summable n u v hu hv).hasSum_iff.mpr (h.convolution n u v hu hv).symm
  · intro h
    exact ⟨fun n u v hu hv => (h n u v hu hv).summable,
      fun n u v hu hv => (h n u v hu hv).tsum_eq.symm⟩

/-- Casting a real sector weight to `ℂ` preserves-and-reflects
`SubvolumeConvolution` (summability included, via the `HasSum` form). -/
theorem subvolumeConvolution_ofReal_iff (g : ℤ → ℝ → ℝ) :
    SubvolumeConvolution (fun n Ω => (g n Ω : ℂ)) ↔ SubvolumeConvolution g := by
  rw [subvolumeConvolution_iff_hasSum, subvolumeConvolution_iff_hasSum]
  refine forall_congr' fun n => forall_congr' fun u => forall_congr' fun v => ?_
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  have hcast :
      (fun k : ℤ => (g k u : ℂ) * (g (n - k) v : ℂ)) =
        fun k : ℤ => ((g k u * g (n - k) v : ℝ) : ℂ) := by
    funext k
    simp [Complex.ofReal_mul]
  rw [hcast]
  exact Complex.hasSum_ofReal

/-- **Parity-free twist equivalence.** If `f : ℤ → ℂ` is nowhere zero and
satisfies the exponential law `f k * f (n-k) = f n` for all `k, n`, then
twisting the cast of `g` by `f` preserves-and-reflects `SubvolumeConvolution`.
No parity hypothesis on `g` is needed (generalizing
`subvolume_convolution_iff`, whose `PhaseFactorizedSectorModel.g_neg` field
is unused here). -/
theorem subvolumeConvolution_twist_iff {g : ℤ → ℝ → ℝ} {f : ℤ → ℂ}
    (hf0 : ∀ n, f n ≠ 0) (hf : ∀ k n, f k * f (n - k) = f n) :
    SubvolumeConvolution (fun n Ω => f n * (g n Ω : ℂ)) ↔
      SubvolumeConvolution g := by
  have hcast : SubvolumeConvolution (fun n Ω => f n * (g n Ω : ℂ)) ↔
      SubvolumeConvolution (fun n Ω => (g n Ω : ℂ)) := by
    rw [subvolumeConvolution_iff_hasSum, subvolumeConvolution_iff_hasSum]
    refine forall_congr' fun n => forall_congr' fun u => forall_congr' fun v => ?_
    refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
    have hsplit :
        (fun k : ℤ => (f k * (g k u : ℂ)) * (f (n - k) * (g (n - k) v : ℂ))) =
          fun k : ℤ => f n * ((g k u * g (n - k) v : ℝ) : ℂ) := by
      funext k
      rw [← hf k n]
      push_cast
      ring
    have hcast' :
        (fun k : ℤ => (g k u : ℂ) * (g (n - k) v : ℂ)) =
          fun k : ℤ => ((g k u * g (n - k) v : ℝ) : ℂ) := by
      funext k
      simp [Complex.ofReal_mul]
    rw [hsplit, hcast']
    exact hasSum_mul_left_iff (hf0 n)
  exact hcast.trans (subvolumeConvolution_ofReal_iff g)

/-- **Sector-dependent phase `exp (i n φ)` is always consistent:** for every
`φ : ℝ`, twisting by `n ↦ exp (i n φ)` preserves-and-reflects
`SubvolumeConvolution`. This covers the sector-dependent exponential
`e^{i(θ+α)Δn}` printed at `cpconservation.tex:L650`. -/
theorem subvolumeConvolution_exp_mul_iff (g : ℤ → ℝ → ℝ) (φ : ℝ) :
    SubvolumeConvolution
        (fun n Ω => Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ)) * (g n Ω : ℂ)) ↔
      SubvolumeConvolution g := by
  exact subvolumeConvolution_twist_iff (f :=
    fun n => Complex.exp (Complex.I * (n : ℂ) * (φ : ℂ))) (by
      intro n
      exact Complex.exp_ne_zero _) (by
      intro k n
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring)

/-- **Exact classification of constant scalings.** Let `g` satisfy
`SubvolumeConvolution g` and `c : ℂ`. Then `n Ω ↦ c * (g n Ω : ℂ)` satisfies
`SubvolumeConvolution` iff `g` vanishes on all `Ω ≥ 0`, or `c = 0`, or
`c = 1`. (At `(n₀, Ω₀, 0)` the convolution equation for the scaled weight
reads `c * G = c² * G` with `G = (g n₀ Ω₀ : ℂ)`.) -/
theorem subvolumeConvolution_const_mul_iff {g : ℤ → ℝ → ℝ}
    (hg : SubvolumeConvolution g) (c : ℂ) :
    SubvolumeConvolution (fun n Ω => c * (g n Ω : ℂ)) ↔
      (∀ n Ω, 0 ≤ Ω → g n Ω = 0) ∨ c = 0 ∨ c = 1 := by
  have hgC : SubvolumeConvolution (fun n Ω => (g n Ω : ℂ)) :=
    (subvolumeConvolution_ofReal_iff g).mpr hg
  rw [subvolumeConvolution_iff_hasSum]
  constructor
  · intro hw
    by_cases hz : ∀ n Ω, 0 ≤ Ω → g n Ω = 0
    · exact Or.inl hz
    · push Not at hz
      obtain ⟨n₀, Ω₀, hΩ, hne⟩ := hz
      have htsum := (hw n₀ Ω₀ 0 hΩ (le_refl 0)).tsum_eq
      have hterm :
          (fun k : ℤ => (c * (g k Ω₀ : ℂ)) * (c * (g (n₀ - k) 0 : ℂ))) =
            fun k : ℤ => c ^ 2 * ((g k Ω₀ : ℂ) * (g (n₀ - k) 0 : ℂ)) := by
        funext k
        ring
      rw [hterm, tsum_mul_left] at htsum
      have hsum_eq : (∑' k : ℤ, (g k Ω₀ : ℂ) * (g (n₀ - k) 0 : ℂ)) = (g n₀ Ω₀ : ℂ) := by
        have hconv := hgC.convolution n₀ Ω₀ 0 hΩ (le_refl 0)
        rw [add_zero] at hconv
        exact hconv.symm
      rw [hsum_eq] at htsum
      rw [add_zero] at htsum
      have hG : (g n₀ Ω₀ : ℂ) ≠ 0 := by exact_mod_cast hne
      have hcc : c = c ^ 2 := (mul_right_cancel₀ hG htsum).symm
      have hfactor : c * (1 - c) = 0 := by
        have hsub : c - c ^ 2 = 0 := by rw [← hcc]; simp
        linear_combination hsub
      rcases mul_eq_zero.mp hfactor with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (sub_eq_zero.mp h1).symm)
  · rintro (hz | rfl | rfl)
    · intro n u v hu hv
      have hfun : (fun k : ℤ => (c * (g k u : ℂ)) * (c * (g (n - k) v : ℂ))) =
          fun _ => 0 := by
        funext k
        rw [hz k u hu]
        simp
      have htot : c * (g n (u + v) : ℂ) = 0 := by
        rw [hz n (u + v) (add_nonneg hu hv)]
        simp
      rw [hfun, htot]
      exact hasSum_zero
    · intro n u v _ _
      simp
    · intro n u v hu hv
      simpa using
        ((subvolumeConvolution_iff_hasSum (fun n Ω => (g n Ω : ℂ))).mp hgC n u v hu hv)

/-- **Exact admissible-constant set in the nonzero case:** if `g` satisfies
`SubvolumeConvolution g` and is nonzero at some `(n, Ω ≥ 0)`, the set of
constants `c : ℂ` whose scaling of `g` satisfies `SubvolumeConvolution` is
exactly `{0, 1}`. -/
theorem const_mul_set_eq {g : ℤ → ℝ → ℝ} (hg : SubvolumeConvolution g)
    (hex : ∃ n Ω, 0 ≤ Ω ∧ g n Ω ≠ 0) :
    {c : ℂ | SubvolumeConvolution (fun n Ω => c * (g n Ω : ℂ))} = {0, 1} := by
  obtain ⟨n₀, Ω₀, hΩ, hne⟩ := hex
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [subvolumeConvolution_const_mul_iff hg c]
  constructor
  · rintro (hz | h | h)
    · exact (hne (hz n₀ Ω₀ hΩ)).elim
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- **Constant-phase classification:** in the nonzero case, the constant
phase `exp (i ψ)` is convolution-consistent iff `exp (i ψ) = 1`, i.e. iff
`ψ ∈ 2πℤ`. -/
theorem subvolumeConvolution_const_exp_iff {g : ℤ → ℝ → ℝ}
    (hg : SubvolumeConvolution g)
    (hex : ∃ n Ω, 0 ≤ Ω ∧ g n Ω ≠ 0) (ψ : ℝ) :
    SubvolumeConvolution
        (fun n Ω => Complex.exp (Complex.I * (ψ : ℂ)) * (g n Ω : ℂ)) ↔
      ∃ m : ℤ, ψ = (m : ℝ) * (2 * Real.pi) := by
  have hset := const_mul_set_eq hg hex
  have hmem_iff : SubvolumeConvolution
        (fun n Ω => Complex.exp (Complex.I * (ψ : ℂ)) * (g n Ω : ℂ)) ↔
      Complex.exp (Complex.I * (ψ : ℂ)) = 1 := by
    constructor
    · intro h
      have hc : Complex.exp (Complex.I * (ψ : ℂ)) ∈ ({0, 1} : Set ℂ) := by
        rw [← hset]
        exact h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with h0 | h1
      · exact absurd h0 (Complex.exp_ne_zero _)
      · exact h1
    · intro h1
      have hc : Complex.exp (Complex.I * (ψ : ℂ)) ∈
          {c : ℂ | SubvolumeConvolution (fun n Ω => c * (g n Ω : ℂ))} := by
        rw [hset]
        simp [h1]
      exact hc
  rw [hmem_iff]
  constructor
  · intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp at him
    exact him
  · rintro ⟨m, rfl⟩
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨m, ?_⟩
    push_cast
    ring

/-- **Phase condition for the printed `Ai:2024cnp#EQ-15` factor.** The
sector-independent phase `e^{i(θ+α)}` at `cpconservation.tex:L658` is
convolution-consistent (for a nonzero-on-`Ω ≥ 0` real `g` satisfying
`SubvolumeConvolution g`) iff `θ + α ∈ 2πℤ`. This is only the phase
consistency of EQ-15; the Bessel identity itself is not proved here. -/
theorem printed_eq15_const_phase_iff {g : ℤ → ℝ → ℝ}
    (hg : SubvolumeConvolution g)
    (hex : ∃ n Ω, 0 ≤ Ω ∧ g n Ω ≠ 0) (θ α : ℝ) :
    SubvolumeConvolution
        (fun n Ω => Complex.exp (Complex.I * ((θ + α : ℝ) : ℂ)) * (g n Ω : ℂ)) ↔
      ∃ m : ℤ, θ + α = (m : ℝ) * (2 * Real.pi) :=
  subvolumeConvolution_const_exp_iff hg hex (θ + α)

def t001_30_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-15"
  leanDecl := "LeanHEP.Topics.StrongCP.PhaseConsistency.printed_eq15_const_phase_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 657
    lineEnd := 659
    latexLabel := some "eq:Zclustering"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-06"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "Muse Ember 1.1"
    reasoningEffort := .high
  }

end LeanHEP.Topics.StrongCP.PhaseConsistency
