import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import LeanHEP.Topics.StrongCP.Extensions.T001_107

/-!
# Normalization, angular translation and the imaginary axis

R001-107, signed by @philip-soerensen-physics | model GPT-6.3-Astra | effort ultra.

For Ai:2020ptm EQ-07, CPlimits.tex L1441–1451, test the normalized sum against
sine at a nonzero mass phase and odd flavour number. On the imaginary axis the
first Fourier mode is independent of every cutoff from one onward. This allows
a direct test of the joint limit and both iterated orders, including Lean's
convention at zeros of the normalizing coefficient.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_107

noncomputable section

open Filter Topology
open LeanHEP LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_107

/-- The constant test distinguishes a normalized mass from a zero denominator. -/
theorem constant_test (N : ℕ) (w : ℂ) :
    pair (fun _ => 1) (normSum N w) =
      if besselIC 0 w = 0 then 0 else (2 * Real.pi : ℂ) := by
  rw [pair_normSum_eq_div, pair_one_rawSum]
  split <;> rename_i h
  · simp [h]
  · exact mul_div_cancel_right₀ _ h

/-- Joint convergence and convergence in each iterated order to the same value. -/
def allOrders (F : ℕ → ℝ → ℂ) (L : ℂ) : Prop :=
  Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ atTop) (𝓝 L) ∧
  IteratedLimit F atTop atTop L ∧ IteratedLimit (fun x N => F N x) atTop atTop L

/-- One flavour and mass phase π/2 translate the test by 3π/2. -/
def sinePair (N : ℕ) (z : ℂ) : ℂ :=
  partitionPair 1 N (Real.pi / 2) (fun t => ↑(Real.sin t)) z

/-- At κ = 2 and tilt π/3, the real and damped limits are 2π.
Reversing the tilt changes the limit to −2π. All three use the same test. -/
theorem opposite_tilts :
    allOrders (fun N x => sinePair N ((2 : ℝ) * x)) (2 * Real.pi) ∧
    allOrders (fun N x => sinePair N
      (Complex.I * (2 : ℝ) * x * Complex.exp (-Complex.I * (Real.pi / 3 : ℝ)))) (2 * Real.pi) ∧
    allOrders (fun N x => sinePair N
      (Complex.I * (2 : ℝ) * x * Complex.exp (Complex.I * (Real.pi / 3 : ℝ)))) (-(2 * Real.pi)) := by
  let f : ℝ → ℂ := fun t => ↑(Real.sin t)
  have hc : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  have hp : Function.Periodic f (2 * Real.pi) :=
    Real.sin_periodic.comp (fun r : ℝ => (r : ℂ))
  have hr : f (-(Real.pi / 2 + ↑(1 : ℕ) * Real.pi)) = 1 := by
    simp only [f, Nat.cast_one, one_mul, Real.sin_neg, Real.sin_add_pi,
      Real.sin_pi_div_two, neg_neg, Complex.ofReal_one]
  have hl : f (Real.pi - (Real.pi / 2 + ↑(1 : ℕ) * Real.pi)) = -1 := by
    rw [show Real.pi - (Real.pi / 2 + ↑(1 : ℕ) * Real.pi) = -(Real.pi / 2) by
      push_cast; ring]
    simp [f]
  have hk : (0 : ℝ) < 2 := by norm_num
  have h0 : 0 < Real.pi / 3 := by positivity
  have h1 : Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [allOrders, sinePair, hr, mul_one] using partition_real 1 (Real.pi / 2) hk hc hp
  · simpa only [allOrders, sinePair, hr, mul_one] using partition_minkowski 1 (Real.pi / 2) hk h0 h1 hc hp
  · simpa only [allOrders, sinePair, hl, mul_neg_one] using partition_minkowski_reversed 1 (Real.pi / 2) hk h0 h1 hc hp

/-- Pair the normalized finite sum with the first Fourier test. -/
def firstPair (N : ℕ) (w : ℂ) : ℂ :=
  pair (fun t => Complex.exp (-(Complex.I * (1 : ℤ) * t))) (normSum N w)

/-- The cutoff zero window has no first mode. -/
theorem firstPair_zero (w : ℂ) : firstPair 0 w = 0 := by
  unfold firstPair
  rw [pair_normSum (by fun_prop)]
  simp_rw [moment_exp]
  simp

/-- Every window including the first mode gives the same answer. -/
theorem firstPair_stable {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    firstPair N w = firstPair 1 w := by
  unfold firstPair
  rw [pair_exp_normSum (by simpa using hN), pair_exp_normSum (by decide)]

/-- On either imaginary half-axis this single test has no finite joint
limit and neither iterated limit exists. -/
theorem imaginary_failure {σ : ℂ} (hσ : σ = Complex.I ∨ σ = -Complex.I) (L : ℂ) :
    (¬ Tendsto (fun p : ℕ × ℝ => firstPair p.1 (σ * p.2)) (atTop ×ˢ atTop) (𝓝 L)) ∧
    (¬ IteratedLimit (fun (N : ℕ) (x : ℝ) => firstPair N (σ * x)) atTop atTop L) ∧
    (¬ IteratedLimit (fun (x : ℝ) (N : ℕ) => firstPair N (σ * x)) atTop atTop L) := by
  have fail : ¬ ∃ l : ℂ, Tendsto (fun x : ℝ => firstPair 1 (σ * x)) atTop (𝓝 l) :=
    imaginary_axis_no_limit (N := 1) le_rfl hσ
  refine ⟨?_, ?_, ?_⟩
  · intro hj
    have hh : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
    refine fail ⟨L, (hj.comp (hh.prodMk tendsto_id)).congr' ?_⟩
    filter_upwards [hh.eventually (eventually_ge_atTop 1)] with x hx
    exact firstPair_stable hx _
  · rintro ⟨g, hg, _⟩
    obtain ⟨N, hn, hN⟩ := (hg.and (eventually_ge_atTop 1)).exists
    exact imaginary_axis_no_limit hN hσ ⟨g N, hn⟩
  · rintro ⟨g, hg, hL⟩
    refine fail ⟨L, hL.congr' ?_⟩
    filter_upwards [hg] with x hx
    refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (firstPair_stable hN _).symm

end

end LeanHEP.Topics.StrongCP.Audits.R001_107
