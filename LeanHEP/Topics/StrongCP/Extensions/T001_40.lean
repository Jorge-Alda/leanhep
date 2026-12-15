/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rotor winding classes for fixed endpoints (`T001-40`)

`Ai:2024cnp#CLAIM-05` (`reply_to_recents.tex:L159`) contrasts Yang–Mills
theory, where the winding number between fixed initial and final
configurations "is not fixed modulo an integer since topological flux can go
through the timelike surfaces", with the rotor, "where the winding number can
only take values `φ(t_f) − φ(t_i) + 2πn` (`n ∈ ℤ`)". This file formalizes the
rotor side and a toy version of the contrast. Circle angles are `Real.Angle`
values `ℝ/2πℤ`.

1. **Rotor: lifted displacements.** For `ti < tf`, the displacements
   `γ tf − γ ti` of real paths `γ`, continuous on `[ti, tf]`, whose endpoint
   values reduce to the circle angles `φi`, `φf` modulo `2π`, form exactly
   the coset `φf − φi + 2πℤ` (`liftedDisplacements_eq`). The inclusion `⊆`
   uses only the endpoint conditions, not continuity
   (`liftedDisplacements_subset`). Any two such displacements differ by an
   integer multiple of `2π` (`lifted_displacements_differ`), and distinct
   elements of the coset are at least `2π` apart
   (`windingCoset_separated`).
2. **Rotor: lifts of one circle path.** Two lifts of the same circle-valued
   path, both continuous on `[ti, tf]`, differ by one constant in `2πℤ` on
   all of `[ti, tf]` (`lifts_differ_by_const`). This is where continuity
   enters (the proof uses the intermediate value theorem on `[ti, tf]`).
3. **Integrated density.** For a `C¹` lift with fixed circle endpoints, the
   integrated winding density `∫_{ti}^{tf} γ'` lies in the coset
   (`integral_deriv_mem_windingCoset`).
4. **Contrast (open boundary).** Without the circle endpoint constraint,
   every real number is the displacement of a continuous real path for
   `ti ≠ tf` (`freeDisplacements_eq_univ`), and every real number is
   `∫_{ti}^{tf} ρ` for some continuous density `ρ`
   (`integral_density_eq_univ`). With fixed circle endpoints but an
   arbitrary real boundary flux `Φ` added, the total `d + Φ` again takes
   every real value (`fluxWindings_eq_univ`). The coset itself is a proper
   subset of `ℝ` (`windingCoset_ne_univ`).

**Scope honesty.** Item 4 is a one-dimensional toy model of "flux through the
timelike surfaces": the boundary flux is an added real parameter, not
derived from Yang–Mills fields. Nothing here formalizes the Yang–Mills
winding number `(1/16π²)∫ F F̃`, the gauge-invariance arguments
(`Ai:2024cnp#ASSUMP-07`, `#ASSUMP-09`), or the restricted comparison
`Ai:2024cnp#LIMIT-08`.

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `reply_to_recents.tex:L159` (`Ai:2024cnp#CLAIM-05`)
- **Signed-By:** `@arossia94` | `model: claude-opus-5-5` | `effort: unknown`
-/

namespace LeanHEP.Topics.StrongCP.RotorWinding

open Real

/-- The coset `φf - φi + 2πℤ`. -/
def WindingCoset (φi φf : ℝ) : Set ℝ :=
  {d | ∃ n : ℤ, d = φf - φi + 2 * π * n}

/-- Lifted displacements `γ tf - γ ti` of continuous real lifts `γ` on
`[ti, tf]` whose endpoint values reduce to the circle angles `φi`, `φf`
modulo `2π`. -/
def LiftedDisplacements (ti tf φi φf : ℝ) : Set ℝ :=
  {d | ∃ γ : ℝ → ℝ, ContinuousOn γ (Set.Icc ti tf) ∧
    (γ ti : Real.Angle) = φi ∧ (γ tf : Real.Angle) = φf ∧ d = γ tf - γ ti}

theorem mem_windingCoset_iff (φi φf d : ℝ) :
    d ∈ WindingCoset φi φf ↔ ((d : Real.Angle) = (φf - φi : ℝ)) := by
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩

/-- Every lifted displacement lies in the coset (no continuity needed). -/
theorem liftedDisplacements_subset (ti tf φi φf : ℝ) :
    LiftedDisplacements ti tf φi φf ⊆ WindingCoset φi φf := by
  rintro d ⟨γ, -, hi, hf, rfl⟩
  rw [mem_windingCoset_iff, Real.Angle.coe_sub, Real.Angle.coe_sub, hi, hf]

/-- **Lifted-displacement classification (`Ai:2024cnp#CLAIM-05`, rotor side).**
For `ti < tf`, the set of lifted displacements is exactly `φf - φi + 2πℤ`. -/
theorem liftedDisplacements_eq (ti tf φi φf : ℝ) (h : ti < tf) :
    LiftedDisplacements ti tf φi φf = WindingCoset φi φf := by
  refine (liftedDisplacements_subset ti tf φi φf).antisymm ?_
  rintro d ⟨n, rfl⟩
  have hne : tf - ti ≠ 0 := sub_ne_zero.mpr h.ne'
  refine ⟨fun t => φi + (t - ti) / (tf - ti) * (φf - φi + 2 * π * n),
    by fun_prop, ?_, ?_, ?_⟩
  · simp
  · dsimp only
    rw [div_self hne, one_mul]
    have : φi + (φf - φi + 2 * π * n) = φf + n * (2 * π) := by ring
    rw [this, Real.Angle.coe_add]
    simp [Real.Angle.coe_two_pi]
  · dsimp only
    rw [sub_self, zero_div, zero_mul, add_zero, div_self hne, one_mul]
    ring

/-- Any two lifted displacements differ by an integer multiple of `2π`. -/
theorem lifted_displacements_differ (ti tf φi φf : ℝ) {d₁ d₂ : ℝ}
    (h₁ : d₁ ∈ LiftedDisplacements ti tf φi φf)
    (h₂ : d₂ ∈ LiftedDisplacements ti tf φi φf) :
    ∃ m : ℤ, d₁ - d₂ = 2 * π * m := by
  obtain ⟨n₁, rfl⟩ := liftedDisplacements_subset ti tf φi φf h₁
  obtain ⟨n₂, rfl⟩ := liftedDisplacements_subset ti tf φi φf h₂
  exact ⟨n₁ - n₂, by push_cast; ring⟩

/-- A real function, continuous on a preconnected set, whose values there all
lie in `2πℤ`, is constant on that set. -/
theorem const_of_two_pi_int_valued {s : Set ℝ} (hs : IsPreconnected s) {δ : ℝ → ℝ}
    (hδ : ContinuousOn δ s) (hint : ∀ t ∈ s, ∃ k : ℤ, δ t = 2 * π * k)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : δ a = δ b := by
  have key : ∀ x ∈ s, ∀ y ∈ s, ∀ m n : ℤ, δ x = 2 * π * m → δ y = 2 * π * n → ¬ m < n := by
    intro x hx y hy m n hm hn hlt
    have hmem : 2 * π * ((m : ℝ) + 1 / 2) ∈ Set.Icc (δ x) (δ y) := by
      have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      rw [hm, hn]
      constructor <;> nlinarith [Real.pi_pos]
    obtain ⟨t, ht, hδt⟩ := hs.intermediate_value hx hy hδ hmem
    obtain ⟨k, hk⟩ := hint t ht
    rw [hk] at hδt
    have hk' : (k : ℝ) = m + 1 / 2 := by
      have := mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) hδt
      exact this
    have h1 : (m : ℝ) < k := by rw [hk']; linarith
    have h2 : (k : ℝ) < m + 1 := by rw [hk']; linarith
    have h1' : m < k := by exact_mod_cast h1
    have h2' : k < m + 1 := by exact_mod_cast h2
    omega
  obtain ⟨m, hm⟩ := hint a ha
  obtain ⟨n, hn⟩ := hint b hb
  have h1 := key a ha b hb m n hm hn
  have h2 := key b hb a ha n m hn hm
  have : m = n := by omega
  rw [hm, hn, this]

/-- **Two lifts of the same circle path differ by a constant in `2πℤ`.** -/
theorem lifts_differ_by_const {ti tf : ℝ} {p : ℝ → Real.Angle} {γ₁ γ₂ : ℝ → ℝ}
    (h₁ : ContinuousOn γ₁ (Set.Icc ti tf)) (h₂ : ContinuousOn γ₂ (Set.Icc ti tf))
    (hl₁ : ∀ t ∈ Set.Icc ti tf, (γ₁ t : Real.Angle) = p t)
    (hl₂ : ∀ t ∈ Set.Icc ti tf, (γ₂ t : Real.Angle) = p t) :
    ∃ n : ℤ, ∀ t ∈ Set.Icc ti tf, γ₁ t - γ₂ t = 2 * π * n := by
  have hint : ∀ t ∈ Set.Icc ti tf, ∃ k : ℤ, γ₁ t - γ₂ t = 2 * π * k := by
    intro t ht
    have h := (hl₁ t ht).trans (hl₂ t ht).symm
    exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  by_cases hne : (Set.Icc ti tf).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨n, hn⟩ := hint t₀ ht₀
    refine ⟨n, fun t ht => ?_⟩
    rw [← hn]
    exact const_of_two_pi_int_valued isPreconnected_Icc (h₁.sub h₂) hint ht ht₀
  · exact ⟨0, fun t ht => absurd ⟨t, ht⟩ hne⟩

/-- Distinct elements of the winding coset are at least `2π` apart. -/
theorem windingCoset_separated {φi φf d₁ d₂ : ℝ} (h₁ : d₁ ∈ WindingCoset φi φf)
    (h₂ : d₂ ∈ WindingCoset φi φf) (hne : d₁ ≠ d₂) : 2 * π ≤ |d₁ - d₂| := by
  obtain ⟨n₁, rfl⟩ := h₁
  obtain ⟨n₂, rfl⟩ := h₂
  have hn : n₁ ≠ n₂ := by
    rintro rfl
    exact hne rfl
  have hsub : φf - φi + 2 * π * n₁ - (φf - φi + 2 * π * n₂) = 2 * π * ((n₁ - n₂ : ℤ) : ℝ) := by
    push_cast; ring
  rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have h1 : (1 : ℝ) ≤ |((n₁ - n₂ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  nlinarith [Real.pi_pos]

/-- The winding coset is a proper subset of `ℝ`: it misses `φf - φi + π`. -/
theorem windingCoset_ne_univ (φi φf : ℝ) : WindingCoset φi φf ≠ Set.univ := by
  intro h
  have hmem : φf - φi + π ∈ WindingCoset φi φf := h ▸ Set.mem_univ _
  have h0 : φf - φi ∈ WindingCoset φi φf := ⟨0, by simp⟩
  have := windingCoset_separated hmem h0 (by linarith [Real.pi_pos] : φf - φi + π ≠ φf - φi)
  rw [show φf - φi + π - (φf - φi) = π by ring, abs_of_pos Real.pi_pos] at this
  linarith [Real.pi_pos]

/-- Displacements `γ tf - γ ti` of continuous real paths with unconstrained
boundary values. -/
def FreeDisplacements (ti tf : ℝ) : Set ℝ :=
  {d | ∃ γ : ℝ → ℝ, ContinuousOn γ (Set.Icc ti tf) ∧ d = γ tf - γ ti}

/-- **Contrast: unconstrained boundary values.** For `ti ≠ tf`, every real
number is the displacement of a continuous real path. -/
theorem freeDisplacements_eq_univ {ti tf : ℝ} (h : ti ≠ tf) :
    FreeDisplacements ti tf = Set.univ := by
  refine Set.eq_univ_of_forall fun d => ?_
  have hne : tf - ti ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨fun t => (t - ti) / (tf - ti) * d, by fun_prop, ?_⟩
  dsimp only
  rw [div_self hne, sub_self, zero_div, zero_mul, one_mul, sub_zero]

/-- Total winding with an extra flux `Φ` through the boundary: lifted
displacement plus an arbitrary real boundary contribution. -/
def FluxWindings (ti tf φi φf : ℝ) : Set ℝ :=
  {w | ∃ d ∈ LiftedDisplacements ti tf φi φf, ∃ Φ : ℝ, w = d + Φ}

/-- **Contrast: boundary flux.** With fixed circle endpoints but an arbitrary
real boundary flux, the total winding takes every real value; with zero
flux it is confined to the coset. -/
theorem fluxWindings_eq_univ {ti tf : ℝ} (h : ti < tf) (φi φf : ℝ) :
    FluxWindings ti tf φi φf = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  have hd : φf - φi ∈ LiftedDisplacements ti tf φi φf := by
    rw [liftedDisplacements_eq ti tf φi φf h]
    exact ⟨0, by simp⟩
  exact ⟨φf - φi, hd, w - (φf - φi), by ring⟩

/-- **Integrated winding density of a `C¹` lift.** For a `C¹` lift with fixed
circle endpoints, `∫_{ti}^{tf} γ'` equals the displacement and so lies in the
coset `φf - φi + 2πℤ`. -/
theorem integral_deriv_mem_windingCoset {ti tf φi φf : ℝ} {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hi : (γ ti : Real.Angle) = φi) (hf : (γ tf : Real.Angle) = φf) :
    (∫ t in ti..tf, deriv γ t) ∈ WindingCoset φi φf := by
  have hdiff : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hcont : Continuous (deriv γ) := hγ.continuous_deriv_one
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hdiff x)
    (hcont.intervalIntegrable ti tf)]
  exact liftedDisplacements_subset ti tf φi φf
    ⟨γ, hdiff.continuous.continuousOn, hi, hf, rfl⟩

/-- **Contrast: unconstrained density.** For `ti ≠ tf`, the integral of a
continuous density over `[ti, tf]` takes every real value. -/
theorem integral_density_eq_univ {ti tf : ℝ} (h : ti ≠ tf) :
    {w | ∃ ρ : ℝ → ℝ, Continuous ρ ∧ w = ∫ t in ti..tf, ρ t} = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  have hne : tf - ti ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  refine ⟨fun _ => w / (tf - ti), continuous_const, ?_⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ hne]

def t001_40_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-05"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorWinding.liftedDisplacements_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 159
    lineEnd := 159
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "claude-opus-5-5"
    reasoningEffort := .unknown
  }

end LeanHEP.Topics.StrongCP.RotorWinding
