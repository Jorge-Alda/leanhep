/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_16
import LeanHEP.Topics.StrongCP.Extensions.T001_15
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Blind Adversarial Audit Witness for `R001-16` (Reviewing `T001-16`)

Certifies the sum-first versus fixed-cutoff contrast of `LeanHEP.Topics.StrongCP.RotorPoisson`,
and shows that the guard of the fixed-cutoff theorem `cutoff_connected_tendsto_zero` is
essential and fails on infinitely many symmetric cutoffs.

Notation: `a = 2πm/β`, `t = θ/(2π)`, `s = Δφ₀/(2π)`, symmetric cutoff `K_N = {-N, …, N}`.

1. **Non-vacuity of the contrast (`r001_16_nonvacuity_contrast`):** at `θ = 0`, `m = 1`, the
   sum-first connected susceptibility tends to `1/(4π²) > 0`, while every nonempty fixed cutoff
   (here `K_1`) gives the limit `0`. At `θ = π`, `s = 0`, the half-integer theorem applies with a
   strictly negative coefficient `-1/(16π²)`.
2. **Guard as a Dirichlet kernel (`r001_16_cutoff_denominator_eq_phaseWindowSum`):** the limiting
   cutoff denominator `cutoffMoment K_N 0 0 s t` is exactly `phaseWindowSum (2πt) N` from
   `T001-15`, independently of `s`.
3. **Infinite failure locus (`r001_16_cutoff_guard_fails_iff`):** for `t = p/q` in lowest terms
   with `q ≥ 3` odd, the guard fails iff `N = q k + (q-1)/2` for some `k : ℕ`. This gives infinitely
   many cutoffs at every such twist, and the twists are dense in `θ`.
4. **The guard is essential (`r001_16_unguarded_cutoff_diverges`):** at `K_1`, `t = 1/3`, `s = 0`,
   and any `m > 0`, the guard fails and the real part of the unguarded fixed-cutoff expression
   diverges to `+∞`. The closed form is `(4x² - x)/((1-x)² β)` with `x = exp(-2π²m/β)`, so the
   expression does **not** tend to `0`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_16

open Complex Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel

noncomputable section

/-! ## 1. Non-vacuity of the sum-first vs fixed-cutoff contrast -/

/-- Concrete non-vacuity witness: at `θ = 0`, `m = 1`, the sum-first limit is the strictly
positive contact susceptibility, while the fixed cutoff `K_1` satisfies the guard (denominator
`3`) and gives limit `0`. At `θ = π`, `s = 0`, the guard of the half-integer theorem holds and the
limiting coefficient of `connected / β` is the strictly negative `-1/(16π²)`. -/
theorem r001_16_nonvacuity_contrast :
    Tendsto (fun β : ℝ => connected 1 β 0 0) atTop (𝓝 ↑(rotorContactSusceptibility 1)) ∧
      0 < rotorContactSusceptibility 1 ∧
      cutoffMoment (sectorWindow 1) 0 0 0 0 = 3 ∧
      Tendsto (fun β : ℝ =>
        (cutoffMoment (sectorWindow 1) 2 (2 * Real.pi * 1 / β) 0 0 /
          cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * 1 / β) 0 0 -
          (cutoffMoment (sectorWindow 1) 1 (2 * Real.pi * 1 / β) 0 0 /
            cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * 1 / β) 0 0) ^ 2) * (↑β : ℂ)⁻¹)
        atTop (𝓝 0) ∧
      Tendsto (fun β : ℝ => connected 1 β 0 ((0 : ℤ) + 1 / 2) / ↑β) atTop
        (𝓝 (-(1 / (16 * (Real.pi : ℂ) ^ 2)))) := by
  have h3 : cutoffMoment (sectorWindow 1) 0 0 0 0 = 3 := by
    rw [cutoff_zero_twist_denominator]
    simp [sectorWindow]
  refine ⟨(connected_tendsto_contact_off_half_integer 1 0 0 one_pos ?_).2, ?_, h3,
    cutoff_connected_tendsto_zero _ 1 0 0 (by rw [h3]; norm_num), ?_⟩
  · intro r hr
    have : (2 : ℝ) * r = -1 := by linarith
    have hz : (2 : ℤ) * r = -1 := by exact_mod_cast this
    omega
  · unfold rotorContactSusceptibility
    positivity
  · have h := (connected_scaled_tendsto_half_integer 1 0 0 one_pos (by norm_num)).2
    convert h using 2
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, ofReal_one]
    field_simp
    norm_num

/-! ## 2–3. The fixed-cutoff guard is a Dirichlet kernel with an infinite zero locus -/

/-- The limiting denominator of the fixed-cutoff theorem on the symmetric window `K_N` is the
pure phase sum `∑_{|n| ≤ N} exp(i n (2πt))`, for every endpoint shift `s`. -/
theorem r001_16_cutoff_denominator_eq_phaseWindowSum (N : ℕ) (s t : ℝ) :
    cutoffMoment (sectorWindow N) 0 0 s t = phaseWindowSum (2 * Real.pi * t) N := by
  unfold cutoffMoment phaseWindowSum
  apply Finset.sum_congr rfl
  intro k _
  rw [weight, pow_zero, one_mul]
  congr 1
  push_cast
  ring

/-- **Infinite failure locus of the guard.** For a twist `t = p/q` in lowest terms with `q ≥ 3`
odd, the guard `cutoffMoment K_N 0 0 s t ≠ 0` of `cutoff_connected_tendsto_zero` fails exactly
on the infinite arithmetic progression of cutoffs `N = q k + (q-1)/2`. -/
theorem r001_16_cutoff_guard_fails_iff (p : ℤ) {q : ℕ} (hodd : Odd q) (hq3 : 3 ≤ q)
    (hcop : Int.gcd p q = 1) (N : ℕ) (s : ℝ) :
    cutoffMoment (sectorWindow N) 0 0 s ((p : ℝ) / (q : ℝ)) = 0 ↔
      ∃ k : ℕ, N = q * k + (q - 1) / 2 := by
  rw [r001_16_cutoff_denominator_eq_phaseWindowSum, ← mul_div_assoc]
  exact OddRootOfUnityClassification.phaseWindowSum_odd_rat_eq_zero_iff p hodd hq3 hcop N

/-- In particular, at `θ = 2π/3` the guard fails for every cutoff `N = 3k + 1`. -/
theorem r001_16_cutoff_guard_fails_third (k : ℕ) (s : ℝ) :
    cutoffMoment (sectorWindow (3 * k + 1)) 0 0 s (1 / 3) = 0 := by
  have h := (r001_16_cutoff_guard_fails_iff 1 (q := 3) (by decide) le_rfl (by decide)
    (3 * k + 1) s).mpr ⟨k, by omega⟩
  simpa using h

/-! ## 4. Without the guard the fixed-cutoff limit diverges -/

/-- Primitive cube root of unity `exp(2πi/3)`. -/
def cubeRoot : ℂ := Complex.exp (2 * ↑Real.pi * I / 3)

lemma cubeRoot_isPrimitiveRoot : IsPrimitiveRoot cubeRoot 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

lemma cubeRoot_pow_three : cubeRoot ^ 3 = 1 := cubeRoot_isPrimitiveRoot.pow_eq_one

lemma one_add_cubeRoot_add_sq : 1 + cubeRoot + cubeRoot ^ 2 = 0 := by
  have h := cubeRoot_isPrimitiveRoot.geom_sum_eq_zero (by norm_num : 1 < 3)
  simpa [Finset.sum_range_succ, add_assoc] using h

lemma cubeRoot_sub_sq_sq : (cubeRoot - cubeRoot ^ 2) ^ 2 = -3 := by
  linear_combination one_add_cubeRoot_add_sq + (cubeRoot - 2) * cubeRoot_pow_three

lemma sectorWindow_one : sectorWindow 1 = {-1, 0, 1} := by
  ext x
  simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma weight_third_zero (a : ℝ) : weight a 0 (1 / 3) 0 = 1 := by simp [weight]

lemma weight_third_one (a : ℝ) :
    weight a 0 (1 / 3) 1 = (Real.exp (-Real.pi * a) : ℂ) * cubeRoot := by
  rw [weight, cubeRoot, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma weight_third_neg_one (a : ℝ) :
    weight a 0 (1 / 3) (-1) = (Real.exp (-Real.pi * a) : ℂ) * cubeRoot ^ 2 := by
  rw [weight, cubeRoot, Complex.ofReal_exp, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  have : -↑Real.pi * ↑a * (((-1 : ℤ) : ℂ) + ((0 : ℝ) : ℂ)) ^ 2 +
      2 * ↑Real.pi * I * ((1 / 3 : ℝ) : ℂ) * ((-1 : ℤ) : ℂ) =
      (↑(-Real.pi * a) + ↑(2 : ℕ) * (2 * ↑Real.pi * I / 3)) +
        (-1 : ℤ) * (2 * ↑Real.pi * I) := by
    push_cast; ring
  rw [this, Complex.exp_add _ ((-1 : ℤ) * (2 * ↑Real.pi * I)),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma cutoffMoment_third (j : ℕ) (a : ℝ) :
    cutoffMoment (sectorWindow 1) j a 0 (1 / 3) =
      (-1 : ℂ) ^ j * ((Real.exp (-Real.pi * a) : ℂ) * cubeRoot ^ 2) + (0 : ℂ) ^ j +
        (Real.exp (-Real.pi * a) : ℂ) * cubeRoot := by
  rw [cutoffMoment, sectorWindow_one, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, weight_third_neg_one,
    weight_third_zero, weight_third_one]
  push_cast
  ring

lemma cutoffMoment_third_zero (a : ℝ) :
    cutoffMoment (sectorWindow 1) 0 a 0 (1 / 3) = 1 - (Real.exp (-Real.pi * a) : ℂ) := by
  rw [cutoffMoment_third]
  linear_combination (Real.exp (-Real.pi * a) : ℂ) * one_add_cubeRoot_add_sq

lemma cutoffMoment_third_one (a : ℝ) :
    cutoffMoment (sectorWindow 1) 1 a 0 (1 / 3) =
      (Real.exp (-Real.pi * a) : ℂ) * (cubeRoot - cubeRoot ^ 2) := by
  rw [cutoffMoment_third]
  ring

lemma cutoffMoment_third_two (a : ℝ) :
    cutoffMoment (sectorWindow 1) 2 a 0 (1 / 3) = -(Real.exp (-Real.pi * a) : ℂ) := by
  rw [cutoffMoment_third]
  linear_combination (Real.exp (-Real.pi * a) : ℂ) * one_add_cubeRoot_add_sq

/-- Closed form of the fixed-cutoff connected moment on `K_1` at `t = 1/3`, `s = 0`: with
`x = exp(-πa)`, it equals the real number `(4x² - x)/(1 - x)²` for every `a > 0`. -/
lemma connected_cutoff_third (a : ℝ) (ha : 0 < a) :
    cutoffMoment (sectorWindow 1) 2 a 0 (1 / 3) / cutoffMoment (sectorWindow 1) 0 a 0 (1 / 3) -
        (cutoffMoment (sectorWindow 1) 1 a 0 (1 / 3) /
          cutoffMoment (sectorWindow 1) 0 a 0 (1 / 3)) ^ 2 =
      (((4 * Real.exp (-Real.pi * a) ^ 2 - Real.exp (-Real.pi * a)) /
        (1 - Real.exp (-Real.pi * a)) ^ 2 : ℝ) : ℂ) := by
  have hx1 : Real.exp (-Real.pi * a) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hne : (1 : ℂ) - (Real.exp (-Real.pi * a) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  rw [cutoffMoment_third_zero, cutoffMoment_third_one, cutoffMoment_third_two]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  generalize (Real.exp (-Real.pi * a) : ℂ) = X at hne ⊢
  rw [div_pow, mul_pow, cubeRoot_sub_sq_sq]
  field_simp
  ring

/-- Elementary lower bound `β/(4π⁴m²)` for the real closed form at `a = 2πm/β`, using
`1 - exp(-y) ≤ y` and `exp(-y) ≥ 3/4` for `y = 2π²m/β ≤ 1/4`. -/
lemma connected_cutoff_third_lower_bound (m β : ℝ) (hm : 0 < m) (hβ1 : 1 ≤ β)
    (hβ : 8 * Real.pi ^ 2 * m ≤ β) :
    β / (4 * Real.pi ^ 4 * m ^ 2) ≤
      ((4 * Real.exp (-Real.pi * (2 * Real.pi * m / β)) ^ 2 -
          Real.exp (-Real.pi * (2 * Real.pi * m / β))) /
        (1 - Real.exp (-Real.pi * (2 * Real.pi * m / β))) ^ 2) / β := by
  set y : ℝ := 2 * Real.pi ^ 2 * m / β with hy
  have hβ0 : 0 < β := by linarith
  have hy0 : 0 < y := by positivity
  have hyq : y ≤ 1 / 4 := by
    rw [hy, div_le_iff₀ hβ0]; nlinarith [Real.pi_pos]
  have hexp : -Real.pi * (2 * Real.pi * m / β) = -y := by rw [hy]; ring
  rw [hexp]
  set x := Real.exp (-y) with hx
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hxlow : 1 - y ≤ x := by have := Real.add_one_le_exp (-y); linarith
  have hgap : 0 < 1 - x := by linarith
  have hgap' : 1 - x ≤ y := by linarith
  have hnum : 1 ≤ 4 * x ^ 2 - x := by nlinarith
  have hsq : (1 - x) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hgap.le hgap' 2
  have hyb : y ^ 2 * β = 4 * Real.pi ^ 4 * m ^ 2 / β := by
    rw [hy]; field_simp; ring
  calc β / (4 * Real.pi ^ 4 * m ^ 2) = 1 / (y ^ 2 * β) := by
        rw [hyb]; field_simp
    _ ≤ 1 / ((1 - x) ^ 2 * β) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_right hsq hβ0.le
    _ ≤ (4 * x ^ 2 - x) / ((1 - x) ^ 2 * β) := by
        apply div_le_div_of_nonneg_right hnum (by positivity)
    _ = _ := by rw [div_div]

/-- **The guard of `cutoff_connected_tendsto_zero` is essential.** On the symmetric cutoff
`K_1 = {-1, 0, 1}` at twist `t = 1/3` (`θ = 2π/3`), `s = 0`, and any `m > 0`, the limiting
denominator vanishes. The real part of the fixed-cutoff connected moment divided by `β` then
diverges to `+∞`, so the conclusion of `cutoff_connected_tendsto_zero` is false there. -/
theorem r001_16_unguarded_cutoff_diverges (m : ℝ) (hm : 0 < m) :
    cutoffMoment (sectorWindow 1) 0 0 0 (1 / 3) = 0 ∧
    Tendsto (fun β : ℝ =>
      ((cutoffMoment (sectorWindow 1) 2 (2 * Real.pi * m / β) 0 (1 / 3) /
          cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * m / β) 0 (1 / 3) -
        (cutoffMoment (sectorWindow 1) 1 (2 * Real.pi * m / β) 0 (1 / 3) /
          cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * m / β) 0 (1 / 3)) ^ 2) *
        (↑β : ℂ)⁻¹).re)
      atTop atTop ∧
    ¬ Tendsto (fun β : ℝ =>
      (cutoffMoment (sectorWindow 1) 2 (2 * Real.pi * m / β) 0 (1 / 3) /
          cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * m / β) 0 (1 / 3) -
        (cutoffMoment (sectorWindow 1) 1 (2 * Real.pi * m / β) 0 (1 / 3) /
          cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * m / β) 0 (1 / 3)) ^ 2) *
        (↑β : ℂ)⁻¹)
      atTop (𝓝 0) := by
  have hzero : cutoffMoment (sectorWindow 1) 0 0 0 (1 / 3) = 0 := by
    simpa using r001_16_cutoff_guard_fails_third 0 0
  have hre : Tendsto (fun β : ℝ =>
      ((cutoffMoment (sectorWindow 1) 2 (2 * Real.pi * m / β) 0 (1 / 3) /
          cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * m / β) 0 (1 / 3) -
        (cutoffMoment (sectorWindow 1) 1 (2 * Real.pi * m / β) 0 (1 / 3) /
          cutoffMoment (sectorWindow 1) 0 (2 * Real.pi * m / β) 0 (1 / 3)) ^ 2) *
        (↑β : ℂ)⁻¹).re) atTop atTop := by
    have hlin : Tendsto (fun β : ℝ => β / (4 * Real.pi ^ 4 * m ^ 2)) atTop atTop :=
      tendsto_id.atTop_div_const (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (8 * Real.pi ^ 2 * m)]
      with β hβ1 hβ
    have hβ0 : 0 < β := by linarith
    rw [connected_cutoff_third _ (by positivity), ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← div_eq_mul_inv]
    exact connected_cutoff_third_lower_bound m β hm hβ1 hβ
  refine ⟨hzero, hre, fun h0 => ?_⟩
  have hre0 := (Complex.continuous_re.tendsto 0).comp h0
  simp only [Complex.zero_re] at hre0
  exact not_tendsto_nhds_of_tendsto_atTop hre 0 hre0

end

end LeanHEP.Topics.StrongCP.Audits.R001_16
