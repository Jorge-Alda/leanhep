/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_217
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# R001-217. Concrete witnesses and boundary checks for normalized cell expectations

We instantiate the main regimes and sharp boundary hypotheses of `T001_217`:
1. `alternating_trivial_phase_witness`: for the oscillating bounded observable
   `evenIndicator q := if Even q then 2 else 0` (symmetric Cesàro mean `1`) at `t = 2 * π`,
   `gaussian_orders_trivial_phase` certifies denominator positivity (for all `V ≥ 1` in the
   full sum and all `V, K : ℕ` in the truncated sum) and iterated-limit agreement at limit
   `1` (with the fixed-`V`, `K → ∞` inner limit for all `V ≥ 1`).
2. `small_cutoff_zero_and_tightWeight_witness`: at `V = 1`, `K = 1`, and
   `t₀ = zeroCutoffAngle = arccos (-(exp (1 / 2) / 2))`, the truncated Gaussian denominator
   vanishes (`gaussianCutoff 1 1 t₀ (fun _ => 1) = 0`), while
   `0 < (gaussianFull 1 t₀ (fun _ => 1)).re` and `tightWeight_orders` (for `b ≡ 1`) still
   gives `SameOrders` (showing `∀ᶠ K in atTop` in `SameOrders` cannot be strengthened to
   `∀ K`).
3. `cutoff_zero_and_volume_zero_boundaries`: at `K = 0`, the truncated ratio for
   `gaussianWitness` at `t = π` is identically `2` for every `V : ℕ` (showing `1 ≤ K` in
   `gaussianCutoff_ratio_pi_tendsto_zero` cannot be relaxed to `K = 0`); at `V = 0`,
   `gaussianWeight 0 q = 1` for every `q : ℤ` and `gaussianFull 0 0 (fun _ => 1) = 0`
   (showing `1 ≤ V` in `gaussianFull_one_pos` cannot be relaxed to `V = 0`).
4. `third_turn_and_barrier_witness`: at `t = 2 * π / 3`, the full `centralCell` ratio real
   part diverges to `+∞` while the `K = 1` truncated denominator tends to `0` as `V → ∞`;
   meanwhile `cellAction (n : ℝ) (gaussianWeight 1) (0 : ℤ)` tends to `+∞` as `n → ∞` while
   the whole-line integral of its Boltzmann density
   `(1 : ℂ) * ((Real.exp (-cellAction (n : ℝ) (gaussianWeight 1) x) : ℂ) * phase 0 ⌊x⌋)`
   equals `gaussianFull 1 0 (fun _ => 1)` for every `n : ℕ`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_217

open Filter MeasureTheory Set Complex
open scoped Topology BigOperators
open LeanHEP.Topics.StrongCP.Extensions.T001_217

noncomputable section

/-- Bounded oscillating observable taking value `2` on even integers and `0` on odd integers. -/
def evenIndicator (q : ℤ) : ℝ := if Even q then 2 else 0

lemma evenIndicator_bound (q : ℤ) : |evenIndicator q| ≤ 2 := by
  unfold evenIndicator
  split_ifs <;> norm_num

lemma evenIndicator_sum_window (K : ℕ) :
    ∑ q ∈ window K, evenIndicator q = if Even K then 2 * (K : ℝ) + 2 else 2 * (K : ℝ) := by
  induction K with
  | zero =>
    simp [window, evenIndicator]
  | succ k ih =>
    rw [sum_window_succ, ih]
    have hneg : Even (-(k + 1 : ℤ)) ↔ Even (k + 1 : ℤ) := even_neg
    have hcast : Even (k + 1 : ℤ) ↔ Even (k + 1) := by
      simpa using (Int.even_natCast (k + 1))
    by_cases hk : Even k
    · have hsucc : ¬ Even (k + 1) := by
        simpa [Nat.even_add_one] using hk
      have hpos_not : ¬ Even (k + 1 : ℤ) := fun h => hsucc (hcast.mp h)
      have hneg_not : ¬ Even (-(k + 1 : ℤ)) := fun h => hpos_not (hneg.mp h)
      simp only [evenIndicator, hk, hsucc, hpos_not, hneg_not, ↓reduceIte]
      push_cast
      ring
    · have hsucc : Even (k + 1) := by
        simpa [Nat.even_add_one] using hk
      have hpos_ev : Even (k + 1 : ℤ) := hcast.mpr hsucc
      have hneg_ev : Even (-(k + 1 : ℤ)) := hneg.mpr hpos_ev
      simp only [evenIndicator, hk, hsucc, hpos_ev, hneg_ev, ↓reduceIte]
      push_cast
      ring

lemma evenIndicator_cesaro_tendsto :
    Tendsto (fun K : ℕ => (∑ q ∈ window K, evenIndicator q) / ((window K).card : ℝ))
      atTop (𝓝 (1 : ℝ)) := by
  have hcard (K : ℕ) : ((window K).card : ℝ) = 2 * (K : ℝ) + 1 := by
    have hc : (window K).card = 2 * K + 1 := by
      simp [window]
      omega
    exact_mod_cast hc
  have hdiff : Tendsto (fun K : ℕ =>
      (∑ q ∈ window K, evenIndicator q) / ((window K).card : ℝ) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun K : ℕ => 1 / (2 * (K : ℝ) + 1)) (fun K => ?_) ?_
    · rw [evenIndicator_sum_window, hcard]
      have hpos : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
      by_cases hK : Even K
      · simp only [hK, ↓reduceIte]
        have heq : (2 * (K : ℝ) + 2) / (2 * (K : ℝ) + 1) - 1 = 1 / (2 * (K : ℝ) + 1) := by
          field_simp; ring
        rw [heq, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hpos)]
      · simp only [hK, ↓reduceIte]
        have heq : (2 * (K : ℝ)) / (2 * (K : ℝ) + 1) - 1 = -(1 / (2 * (K : ℝ) + 1)) := by
          field_simp; ring
        rw [heq, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hpos)]
    · have hgrow : Tendsto (fun K : ℕ => 2 * (K : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds
      simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop hgrow
  simpa using hdiff.add (tendsto_const_nhds (x := (1 : ℝ)))

/-- At `t = 2 * π`, `evenIndicator` satisfies all six conclusions of
`gaussian_orders_trivial_phase` with common iterated limit `1`. -/
theorem alternating_trivial_phase_witness :
    let t := ((1 : ℤ) : ℝ) * (2 * Real.pi)
    let m := fun K : ℕ => (((∑ q ∈ window K, evenIndicator q) / ((window K).card : ℝ) : ℝ) : ℂ)
    (∀ V, 1 ≤ V → 0 < (gaussianFull V t (fun _ => 1)).re) ∧
    (∀ V K, 0 < (gaussianCutoff V K t (fun _ => 1)).re) ∧
    (∀ V, 1 ≤ V → Tendsto (fun K => gaussianCutoff V K t evenIndicator / gaussianCutoff V K t (fun _ => 1))
      atTop (𝓝 (gaussianFull V t evenIndicator / gaussianFull V t (fun _ => 1)))) ∧
    Tendsto (fun V => gaussianFull V t evenIndicator / gaussianFull V t (fun _ => 1)) atTop (𝓝 (1 : ℂ)) ∧
    (∀ K, Tendsto (fun V => gaussianCutoff V K t evenIndicator / gaussianCutoff V K t (fun _ => 1))
      atTop (𝓝 (m K))) ∧
    Tendsto m atTop (𝓝 (1 : ℂ)) := by
  simpa using gaussian_orders_trivial_phase 1 evenIndicator evenIndicator_bound evenIndicator_cesaro_tendsto

/-- Angle `arccos (-(exp (1 / 2) / 2))` at which the `V = 1, K = 1` truncated Gaussian
denominator vanishes. -/
def zeroCutoffAngle : ℝ := Real.arccos (-(Real.exp (1 / 2) / 2))

lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2)]

/-- At `t₀ = zeroCutoffAngle`, the `V = 1, K = 1` truncated Gaussian denominator is `0`,
while the full `V = 1` denominator has strictly positive real part and `tightWeight_orders`
(with `b ≡ 1`) still gives `SameOrders` (showing `∀ᶠ K in atTop` cannot be strengthened to
`∀ K`). -/
theorem small_cutoff_zero_and_tightWeight_witness :
    gaussianCutoff 1 1 zeroCutoffAngle (fun _ => 1) = 0 ∧
    0 < (gaussianFull 1 zeroCutoffAngle (fun _ => 1)).re ∧
    SameOrders
      (fun n q => (1 : ℂ) * ((tightWeight n q : ℂ) * phase zeroCutoffAngle q))
      (fun n q => (tightWeight n q : ℂ) * phase zeroCutoffAngle q)
      (fun q => (1 : ℂ) * ((gaussianWeight 1 q : ℂ) * phase zeroCutoffAngle q))
      (fun q => (gaussianWeight 1 q : ℂ) * phase zeroCutoffAngle q) := by
  refine ⟨?_, gaussianFull_one_pos le_rfl zeroCutoffAngle,
    tightWeight_orders zeroCutoffAngle (fun _ => (1 : ℂ)) (M := 1) (fun _ => by norm_num)⟩
  have hcos : Real.cos zeroCutoffAngle = -(Real.exp (1 / 2) / 2) := by
    unfold zeroCutoffAngle
    apply Real.cos_arccos
    · linarith [exp_half_lt_two]
    · linarith [Real.exp_pos (1 / 2)]
  have hset : (Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)) = {(-1 : ℤ), 0, 1} := by decide
  unfold gaussianCutoff
  rw [hset]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Int.reduceNeg, Int.reduceEq, or_self, not_false_eq_true, Complex.ofReal_one, one_mul]
  unfold gaussianSector gaussianWeight
  have hexp_sum :
      Complex.exp (Complex.I * (zeroCutoffAngle : ℂ) * ((-1 : ℤ) : ℂ)) +
      Complex.exp (Complex.I * (zeroCutoffAngle : ℂ) * ((1 : ℤ) : ℂ)) =
      ((2 * Real.cos zeroCutoffAngle : ℝ) : ℂ) := by
    have h1 : Complex.I * (zeroCutoffAngle : ℂ) * ((-1 : ℤ) : ℂ) = -(zeroCutoffAngle * Complex.I) := by
      push_cast; ring
    have h2 : Complex.I * (zeroCutoffAngle : ℂ) * ((1 : ℤ) : ℂ) = zeroCutoffAngle * Complex.I := by
      push_cast; ring
    rw [h1, h2, add_comm, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      Complex.cos]
    field_simp
  have hpow1 : -(((-1 : ℤ) : ℝ) ^ 2) / (2 * (1 : ℕ)) = -(1 / 2 : ℝ) := by norm_num
  have hpow2 : -(((1 : ℤ) : ℝ) ^ 2) / (2 * (1 : ℕ)) = -(1 / 2 : ℝ) := by norm_num
  have hpow0 : -(((0 : ℤ) : ℝ) ^ 2) / (2 * (1 : ℕ)) = 0 := by norm_num
  rw [hpow1, hpow2, hpow0, Real.exp_zero]
  simp only [Int.cast_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
  have hfac :
      (Real.exp (-(1 / 2 : ℝ)) : ℂ) * Complex.exp (Complex.I * (zeroCutoffAngle : ℂ) * ((-1 : ℤ) : ℂ)) +
      (1 + (Real.exp (-(1 / 2 : ℝ)) : ℂ) * Complex.exp (Complex.I * (zeroCutoffAngle : ℂ) * ((1 : ℤ) : ℂ))) =
      1 + (Real.exp (-(1 / 2 : ℝ)) : ℂ) *
        (Complex.exp (Complex.I * (zeroCutoffAngle : ℂ) * ((-1 : ℤ) : ℂ)) +
         Complex.exp (Complex.I * (zeroCutoffAngle : ℂ) * ((1 : ℤ) : ℂ))) := by ring
  rw [hfac, hexp_sum, hcos]
  have hcancel : Real.exp (-(1 / 2 : ℝ)) * (2 * -(Real.exp (1 / 2) / 2)) = -1 := by
    have hmul : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    linarith
  norm_cast
  linarith

/-- Boundary checks for `1 ≤ K` and `1 ≤ V`: at `K = 0`, the truncated `t = π` ratio for
`gaussianWitness` is identically `2` for every `V : ℕ` (so `1 ≤ K` in
`gaussianCutoff_ratio_pi_tendsto_zero` cannot be relaxed to `K = 0`); at `V = 0`,
`gaussianWeight 0 q = 1` for every `q : ℤ` and `gaussianFull 0 0 (fun _ => 1) = 0` by
non-summable `tsum` (so `1 ≤ V` in `gaussianFull_one_pos` cannot be relaxed to `V = 0`). -/
theorem cutoff_zero_and_volume_zero_boundaries :
    (∀ V : ℕ, gaussianCutoff V 0 Real.pi gaussianWitness /
      gaussianCutoff V 0 Real.pi (fun _ => 1) = 2) ∧
    (∀ q : ℤ, gaussianWeight 0 q = 1) ∧
    gaussianFull 0 0 (fun _ => 1) = 0 := by
  refine ⟨fun V => ?_, fun q => ?_, ?_⟩
  · simp [gaussianCutoff, gaussianWitness, gaussianSector, gaussianWeight]
  · simp [gaussianWeight]
  · have hconst : (fun q : ℤ => ((1 : ℝ) : ℂ) * gaussianSector 0 0 q) = fun _ => (1 : ℂ) := by
      funext q
      simp [gaussianSector, gaussianWeight]
    unfold gaussianFull
    rw [hconst]
    refine tsum_eq_zero_of_not_summable ?_
    intro hsum
    have h0 := hsum.tendsto_cofinite_zero
    have h1 : Tendsto (fun _ : ℤ => (1 : ℂ)) cofinite (𝓝 (1 : ℂ)) := tendsto_const_nhds
    have heq : (1 : ℂ) = 0 := tendsto_nhds_unique h1 h0
    norm_num at heq

/-- At `t = 2 * π / 3`, the full `centralCell` ratio real part diverges to `+∞` while
the `K = 1` truncated Gaussian denominator tends to `0` as `V → ∞`; meanwhile
`cellAction (n : ℝ) (gaussianWeight 1) (0 : ℤ)` tends to `+∞` as `n → ∞` while the
whole-line integral of its Boltzmann density
`(1 : ℂ) * ((Real.exp (-cellAction (n : ℝ) (gaussianWeight 1) x) : ℂ) * phase 0 ⌊x⌋)`
equals `gaussianFull 1 0 (fun _ => 1)` for every `n : ℕ`. -/
theorem third_turn_and_barrier_witness :
    Tendsto (fun V => (gaussianFull V (2 * Real.pi / 3) centralCell /
      gaussianFull V (2 * Real.pi / 3) (fun _ => 1)).re) atTop atTop ∧
    Tendsto (fun V => gaussianCutoff V 1 (2 * Real.pi / 3) (fun _ => 1)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => cellAction (n : ℝ) (gaussianWeight 1) (0 : ℤ)) atTop atTop ∧
    (∀ n : ℕ,
      (∫ x : ℝ, (1 : ℂ) * ((Real.exp (-cellAction (n : ℝ) (gaussianWeight 1) x) : ℂ) * phase 0 ⌊x⌋)) =
        gaussianFull 1 0 (fun _ => 1)) := by
  have ht : ∀ k : ℤ, 2 * Real.pi / 3 ≠ (k : ℝ) * (2 * Real.pi) := by
    intro k hk
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have h3 : (1 : ℝ) = 3 * (k : ℝ) := by
      have h' : 2 * Real.pi = 3 * ((k : ℝ) * (2 * Real.pi)) := by linarith
      have h'' : (1 - 3 * (k : ℝ)) * (2 * Real.pi) = 0 := by linarith
      rcases mul_eq_zero.mp h'' with h0 | h0
      · linarith
      · exact absurd h0 (mul_ne_zero (by norm_num) hpi)
    have h3z : (1 : ℤ) = 3 * k := by exact_mod_cast h3
    omega
  refine ⟨gaussianFull_centralCell_nontrivial ht, ?_, ?_, ?_⟩
  · have hroot := gaussianCutoff_dirichlet_root (K := 1) (j := 1) le_rfl le_rfl (by norm_num)
    have hangle : 2 * Real.pi * (1 : ℕ) / (2 * (1 : ℕ) + 1) = 2 * Real.pi / 3 := by norm_num
    simpa only [hangle] using hroot
  · exact boundary_height (fun n : ℕ => (n : ℝ)) (fun _ => gaussianWeight 1)
      tendsto_natCast_atTop_atTop 0
  · intro n
    have hw : ∀ q : ℤ, 0 < gaussianWeight 1 q := fun q => Real.exp_pos _
    have hs : Summable fun q : ℤ => ‖(1 : ℂ) * ((gaussianWeight 1 q : ℂ) * phase 0 q)‖ := by
      have heq : (fun q : ℤ => ‖(1 : ℂ) * ((gaussianWeight 1 q : ℂ) * phase 0 q)‖) =
          gaussianWeight 1 := by
        funext q
        rw [one_mul, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hw q)]
      rw [heq]
      exact gaussianWeight_summable le_rfl
    have hint := cellAction_integral (n : ℝ) 0 (gaussianWeight 1) hw (fun _ => (1 : ℂ)) hs
    simpa only [gaussianFull, gaussianSector, phase, Complex.ofReal_one] using hint

end

end LeanHEP.Topics.StrongCP.Audits.R001_217
