import LeanHEP.Topics.StrongCP.Extensions.T001_216

/-!
# Adversarial Review Witness for `R001-216` (Target: `T001-216`)

Non-vacuity, small-volume scaling comparison, unequal-mass antipodal commutation vs.
sign inversion, odd-cutoff sign change with finite-volume zero denominator, zero-mass
and zero-weight-sum degeneracies, and negative-mass / zero-volume totalization witnesses
for `LeanHEP.Topics.StrongCP.Extensions.T001_216`.

Reviewed by @Jorge-Alda, model gemini-4-neon, effort xhigh.
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_216

open Real MeasureTheory Set Filter Topology
open scoped BigOperators
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.SmallVolumeConverse LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_216

/-- For every integer index `n` and real masses `a, b`, the Fourier sector weight
`x ↦ sector n x a b` is continuous on `ℝ`. -/
lemma continuous_sector (n : ℤ) (a b : ℝ) : Continuous (fun x : ℝ => sector n x a b) := by
  have h : (fun x : ℝ => sector n x a b) =
      fun x : ℝ => x ^ (2 * n.natAbs) * scaledSector n.natAbs x a b := by
    funext x
    rw [sector_natAbs_eq, sector_natCast_factor]
  rw [h]
  exact (continuous_pow (2 * n.natAbs)).mul (continuous_scaledSector n.natAbs a b)

/-- For any positive masses `a, b > 0` and any fixed symmetric cutoff `k : ℕ`, the
volume-first limit of `cutoffMassResponse k x a b π` as `x → +∞` equals `1`. -/
lemma symmetric_pi_volume_first_limit (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x : ℝ => cutoffMassResponse k x a b π) atTop (𝓝 1) := by
  have hw : (∑ j : Fin (2 * k + 1), cos (((j : ℕ) : ℝ) * π - (k : ℝ) * π)) ≠ 0 := by
    rw [symmetric_pi_phase_sum]
    exact pow_ne_zero k (by norm_num)
  have h := (finite_sector_mass_limit Finset.univ
    (fun j : Fin (2 * k + 1) => ((j : ℕ) : ℤ) - k)
    (fun j : Fin (2 * k + 1) => cos (((j : ℕ) : ℝ) * π - (k : ℝ) * π)) hw ha hb).2
  simpa only [cutoffMassResponse, symmetricSum, Int.cast_sub, Int.cast_natCast, sub_mul] using h

/-- Concrete non-vacuity and small-volume scaling comparison witness at `a = b = 1`.

Verifies simultaneously:
1. Strict sector positivity `0 < sector 1 1 1 1` and antipodal degeneracy
   (`radSq 1 1 π = 0`, `weight 1 1 1 π = 1/2`, vanishing mass and angle log-derivatives at `x = 1`);
2. Fixed-angle large-`x` limits at `t = π/2` (`1 / √2` for mass response, `-1 / √2` for
   angle response) and fixed-sector large-`x` mass response `1` at `n = 1`;
3. Small-volume (`x → 0+`) scaling `(sector 1 x 1 1 / sector 0 x 1 1) / x^2 → 1/8`
   contrasted with the dilute-gas scaling `(besselI 1 (2 x) / besselI 0 (2 x)) / x → 1`;
4. Iterated-limit discrepancy `1` (volume first) vs. `0` (cutoff first) at `a = b = 1, t = π`. -/
theorem two_flavour_nonvacuity_and_small_volume_witness :
    (0 < sector 1 1 1 1) ∧
    (radSq 1 1 π = 0 ∧ weight 1 1 1 π = 1 / 2 ∧
      deriv (fun u => log (weight 1 u 1 π)) 1 = 0 ∧
      deriv (fun u => log (weight 1 1 1 u)) π = 0) ∧
    Tendsto (fun x => deriv (fun u => log (weight x u 1 (π / 2))) 1 / x) atTop
      (𝓝 (1 / sqrt 2)) ∧
    Tendsto (fun x => deriv (fun u => log (weight x 1 1 u)) (π / 2) / x) atTop
      (𝓝 (-(1 / sqrt 2))) ∧
    Tendsto (fun x => deriv (fun u => log (sector 1 x u 1)) 1 / x) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => (sector 1 x 1 1 / sector 0 x 1 1) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 8)) ∧
    Tendsto (fun x : ℝ => (besselI 1 (2 * 1 * x) / besselI 0 (2 * 1 * x)) / x ^ 1) (𝓝[>] 0)
      (𝓝 1) ∧
    (Tendsto (fun k : ℕ => limUnder atTop (fun x : ℝ => cutoffMassResponse k x 1 1 π)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℝ => limUnder atTop (fun k : ℕ => cutoffMassResponse k x 1 1 π)) atTop (𝓝 0)) := by
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hrad_half : radSq 1 1 (π / 2) = 2 := by
    simp [radSq, Real.cos_pi_div_two]
    norm_num
  have hrad_half_pos : 0 < radSq 1 1 (π / 2) := by linarith
  refine ⟨sector_pos 1 h1 h1 h1, ?_, ?_, ?_, ?_, ?_, ?_, iterated_mass_limits_differ h1⟩
  · refine ⟨(radSq_eq_zero_iff h1 h1 π).mpr ⟨rfl, Real.cos_pi⟩, degenerate_pi_responses 1 1⟩
  · have h := fixed_angle_mass_limit (a := 1) (b := 1) (t := π / 2) hrad_half_pos
    simpa [hrad_half, Real.cos_pi_div_two] using h
  · have h := fixed_angle_response_limit (a := 1) (b := 1) (t := π / 2) hrad_half_pos
    simpa [hrad_half, Real.sin_pi_div_two, neg_div] using h
  · exact (fixed_sector_mass_limit 1 h1 h1).2
  · have h := tendsto_sector_ratio_small 1 1 1
    have hval : ((1 : ℝ) * 1 / 4) ^ (1 : ℤ).natAbs /
        (((1 : ℤ).natAbs.factorial : ℝ) * (((1 : ℤ).natAbs + 1).factorial : ℝ)) = 1 / 8 := by
      norm_num
    rw [hval] at h
    exact h
  · have h := gas_small_sector_ratio 1 1
    have hval : (1 : ℝ) ^ (1 : ℤ).natAbs / ((1 : ℤ).natAbs.factorial : ℝ) = 1 := by
      norm_num
    rw [hval] at h
    exact h

/-- Antipodal (`t = π`) iterated-limit behavior of `cutoffMassResponse` for unequal positive masses:
1. For any `0 < b < a`, both iterated limits of `cutoffMassResponse k x a b π` equal `1`
   (the limits commute at `t = π`);
2. For any `0 < a < b`, the volume-first limit equals `1` whereas the cutoff-first limit
   equals `-1` (sign inversion at `t = π`). -/
theorem unequal_masses_antipodal_commutation_vs_inversion :
    (∀ {a b : ℝ}, 0 < b → b < a →
      Tendsto (fun k : ℕ => limUnder atTop (fun x : ℝ => cutoffMassResponse k x a b π)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℝ => limUnder atTop (fun k : ℕ => cutoffMassResponse k x a b π)) atTop (𝓝 1)) ∧
    (∀ {a b : ℝ}, 0 < a → a < b →
      Tendsto (fun k : ℕ => limUnder atTop (fun x : ℝ => cutoffMassResponse k x a b π)) atTop (𝓝 1) ∧
      Tendsto (fun x : ℝ => limUnder atTop (fun k : ℕ => cutoffMassResponse k x a b π)) atTop
        (𝓝 (-1))) := by
  refine ⟨?_, ?_⟩
  · intro a b hb hba
    have ha : 0 < a := hb.trans hba
    refine ⟨?_, ?_⟩
    · apply (tendsto_const_nhds (x := (1 : ℝ))).congr
      intro k
      exact (symmetric_pi_volume_first_limit k ha hb).limUnder_eq.symm
    · have hpos : 0 < a - b := sub_pos.mpr hba
      have hlim := antipodal_mass_limit (a := a) (b := b) hba.ne'
      have hval : (a - b) / |a - b| = 1 := by
        rw [abs_of_pos hpos, div_self hpos.ne']
      rw [hval] at hlim
      exact hlim.congr fun x => ((cutoff_first_mass_response x a b π).2.limUnder_eq).symm
  · intro a b ha hab
    have hb : 0 < b := ha.trans hab
    refine ⟨?_, ?_⟩
    · apply (tendsto_const_nhds (x := (1 : ℝ))).congr
      intro k
      exact (symmetric_pi_volume_first_limit k ha hb).limUnder_eq.symm
    · have hneg : a - b < 0 := sub_neg.mpr hab
      have hlim := antipodal_mass_limit (a := a) (b := b) hab.ne
      have hval : (a - b) / |a - b| = -1 := by
        rw [abs_of_neg hneg]
        field_simp [hneg.ne]
      rw [hval] at hlim
      exact hlim.congr fun x => ((cutoff_first_mass_response x a b π).2.limUnder_eq).symm

/-- Odd-cutoff sign change, finite-volume zero denominator, and negative-argument
logarithm witness at equal positive masses `a = b = 1` and `t = π`.

For every odd symmetric cutoff `k = 2 * m + 1`, let
`D(x) = symmetricSum k (fun n => cos (n * π) * sector n x 1 1)`. Then:
1. `D 0 = 1 / 2 > 0`;
2. `D x < 0` for all sufficiently large `x` (because `D x / sector 0 x 1 1 → (-1)^k = -1`);
3. By the Intermediate Value Theorem, there exists a finite `x₀ > 0` with `D x₀ = 0`,
   where `cutoffMassResponse k x₀ 1 1 π = 0` via totalized division by zero;
4. For all sufficiently large `x`, `D x < 0` and `cutoffMassResponse_eq_log_deriv` holds
   at that strictly negative denominator (relying on Mathlib's even extension
   `Real.log (-|y|) = Real.log |y|`). -/
theorem odd_cutoff_sign_change_and_finite_zero_denominator (m : ℕ) :
    let k := 2 * m + 1
    let D : ℝ → ℝ := fun x => symmetricSum k (fun n => cos ((n : ℝ) * π) * sector n x 1 1)
    D 0 = 1 / 2 ∧
    (∀ᶠ x : ℝ in atTop, D x < 0) ∧
    (∃ x₀ : ℝ, 0 < x₀ ∧ D x₀ = 0 ∧ cutoffMassResponse k x₀ 1 1 π = 0) ∧
    (∀ᶠ x : ℝ in atTop, D x < 0 ∧
      cutoffMassResponse k x 1 1 π =
        deriv (fun u => log (symmetricSum k (fun n => cos ((n : ℝ) * π) * sector n x u 1))) 1 / x) := by
  intro k D
  have h1 : (0 : ℝ) < 1 := by norm_num
  have hD0 : D 0 = 1 / 2 := by
    dsimp only [D, symmetricSum]
    let j0 : Fin (2 * k + 1) := ⟨k, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have h0 : (((j0 : ℕ) : ℤ) - k) = 0 := by dsimp [j0]; omega
      rw [h0]
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, one_mul]
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, sector_natCast_factor, scaledSector_zero]
      norm_num [besselCoeff]
    · intro j _ hne
      have hz : (((j : ℕ) : ℤ) - k) ≠ 0 := by
        intro he
        apply hne
        apply Fin.ext
        dsimp [j0]
        omega
      have hna : (((j : ℕ) : ℤ) - k).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
      have hpow : 2 * (((j : ℕ) : ℤ) - k).natAbs ≠ 0 := by omega
      rw [sector_natAbs_eq, sector_natCast_factor, zero_pow hpow, zero_mul, mul_zero]
    · intro hmem
      exact (hmem (Finset.mem_univ j0)).elim
  have hratio : Tendsto (fun x : ℝ => D x / sector 0 x 1 1) atTop (𝓝 (-1 : ℝ)) := by
    have hsum : Tendsto
        (fun x : ℝ => ∑ j : Fin (2 * k + 1),
          cos (((((j : ℕ) : ℤ) - k : ℤ) : ℝ) * π) *
            (sector (((j : ℕ) : ℤ) - k) x 1 1 / sector 0 x 1 1))
        atTop
        (𝓝 (∑ j : Fin (2 * k + 1), cos (((((j : ℕ) : ℤ) - k : ℤ) : ℝ) * π) * 1)) := by
      apply tendsto_finsetSum
      intro j _
      exact ((sector_relative_limits (((j : ℕ) : ℤ) - k) h1 h1).1).const_mul _
    have hlim_val :
        (∑ j : Fin (2 * k + 1), cos (((((j : ℕ) : ℤ) - k : ℤ) : ℝ) * π) * 1) = -1 := by
      simp only [mul_one, Int.cast_sub, Int.cast_natCast, sub_mul]
      rw [symmetric_pi_phase_sum]
      dsimp only [k]
      rw [pow_succ, pow_mul]
      norm_num
    rw [hlim_val] at hsum
    refine hsum.congr fun x => ?_
    dsimp only [D, symmetricSum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hneg : ∀ᶠ x : ℝ in atTop, D x < 0 := by
    have hlt : ∀ᶠ x : ℝ in atTop, D x / sector 0 x 1 1 < 0 :=
      hratio.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
    filter_upwards [hlt, eventually_gt_atTop (0 : ℝ)] with x hx hxp
    have hs0 : 0 < sector 0 x 1 1 := sector_pos 0 hxp h1 h1
    exact (div_neg_iff.mp hx).resolve_left (fun h => not_lt_of_gt hs0 h.2) |>.1
  have hcont : Continuous D := by
    dsimp only [D, symmetricSum]
    exact continuous_iff_continuousAt.mpr fun x =>
      tendsto_finsetSum Finset.univ fun j _ =>
        (continuous_const.mul (continuous_sector (((j : ℕ) : ℤ) - k) 1 1)).continuousAt
  have hex : ∃ x₀ : ℝ, 0 < x₀ ∧ D x₀ = 0 ∧ cutoffMassResponse k x₀ 1 1 π = 0 := by
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (hneg.and (eventually_gt_atTop (0 : ℝ)))
    obtain ⟨hDX_neg, hX_pos⟩ := hX X le_rfl
    have h0_mem : (0 : ℝ) ∈ Icc (D X) (D 0) := ⟨hDX_neg.le, by linarith [hD0]⟩
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hX_pos.le hcont.continuousOn h0_mem
    have hx₀_pos : 0 < x₀ := by
      rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hlt
      · linarith [hD0, hx₀_eq]
      · exact hlt
    refine ⟨x₀, hx₀_pos, hx₀_eq, ?_⟩
    unfold cutoffMassResponse
    change _ / D x₀ = 0
    rw [hx₀_eq, div_zero]
  refine ⟨hD0, hneg, hex, ?_⟩
  filter_upwards [hneg] with x hx
  exact ⟨hx, cutoffMassResponse_eq_log_deriv k x 1 1 π hx.ne⟩

/-- Sharpness of `0 < b` in `sector_pos` / `fixed_sector_mass_limit`, sharpness of
`hw : ∑ w ≠ 0` in `finite_sector_mass_limit`, and vanishing-weight-sum degeneracies:
1. At `b = 0`, `sector n x a 0 = 0` for every nonzero integer `n ≠ 0` and all `x, a : ℝ`;
2. On `s = {-1, 1}` with weights `w(-1) = -1, w(1) = 1`, `∑ i ∈ s, w i = 0` and
   `∑ i ∈ s, w i * sector i x a b = 0` identically for all `x, a, b : ℝ` (so the
   denominator vanishes everywhere and the totalized quotient is `0 ≠ 1`, proving
   `hw` cannot be dropped from `finite_sector_mass_limit`);
3. Vanishing weight sums where `hw` is not met (without claiming failure of
   `finite_sector_mass_limit`'s conclusion on these windows): the Dirichlet sum
   `symmetricSum 1 (fun n => cos (n * (2π/3))) = 0` at `t = 2π/3, k = 1`, and the
   even-cardinality phase sum `∑ n ∈ Icc (-1) 0, cos (n * π) = 0` at `t = π`. -/
theorem zero_mass_and_zero_weight_sum_degeneracies :
    (∀ (n : ℤ) (x a : ℝ), n ≠ 0 → sector n x a 0 = 0) ∧
    ((∑ i ∈ ({-1, 1} : Finset ℤ), (i : ℝ)) = 0 ∧
      ∀ (x a b : ℝ),
        (∑ i ∈ ({-1, 1} : Finset ℤ), (i : ℝ) * sector i x a b) = 0 ∧
        ((∑ i ∈ ({-1, 1} : Finset ℤ), (i : ℝ) * (deriv (fun u => sector i x u b) a / x)) /
          (∑ i ∈ ({-1, 1} : Finset ℤ), (i : ℝ) * sector i x a b)) = 0) ∧
    (symmetricSum 1 (fun n => cos ((n : ℝ) * (2 * π / 3))) = 0) ∧
    ((∑ n ∈ Finset.Icc (-1 : ℤ) 0, cos ((n : ℝ) * π)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x a hn
    unfold sector weight radSq
    have hconst : (fun t : ℝ => Real.cos ((n : ℝ) * t) * profile (x ^ 2 * (a ^ 2 + 0 ^ 2 + 2 * a * 0 * Real.cos t))) =
        fun t : ℝ => Real.cos ((n : ℝ) * t) * profile (x ^ 2 * a ^ 2) := by
      funext t
      simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, zero_mul]
    rw [hconst, intervalIntegral.integral_mul_const]
    have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hint : (∫ t in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * t)) = 0 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun u : ℝ => Real.sin ((n : ℝ) * u) / (n : ℝ)) (Real.cos ((n : ℝ) * t)) t := by
        intro t _
        have hlin : HasDerivAt (fun u : ℝ => (n : ℝ) * u) (n : ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (n : ℝ)
        have hsin : HasDerivAt (fun u : ℝ => Real.sin ((n : ℝ) * u))
            (Real.cos ((n : ℝ) * t) * (n : ℝ)) t :=
          (Real.hasDerivAt_sin ((n : ℝ) * t)).comp t hlin
        simpa [mul_div_cancel_right₀ _ hnR] using hsin.div_const (n : ℝ)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun u : ℝ => Real.cos ((n : ℝ) * u))).intervalIntegrable 0 Real.pi)]
      have hsin_pi : Real.sin ((n : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi n
      simp [hsin_pi]
    rw [hint, zero_mul, zero_div]
  · refine ⟨?_, ?_⟩
    · rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
      norm_num
    · intro x a b
      have hden : (∑ i ∈ ({-1, 1} : Finset ℤ), (i : ℝ) * sector i x a b) = 0 := by
        rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
        have heven : sector (-1) x a b = sector 1 x a b := by
          rw [sector_natAbs_eq (-1), sector_natAbs_eq 1]
          rfl
        rw [heven]
        norm_num
      exact ⟨hden, by rw [hden, div_zero]⟩
  · unfold symmetricSum
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_sub, sub_self, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_sub,
      neg_one_mul, zero_mul, Real.cos_neg, Real.cos_zero]
    have h21 : ((2 : ℤ) : ℝ) - 1 = 1 := by norm_num
    have hcos : Real.cos (2 * π / 3) = -(1 / 2) := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [Int.cast_ofNat] at h21 ⊢
    rw [h21, one_mul, hcos]
    ring
  · have hset : Finset.Icc (-1 : ℤ) 0 = {-1, 0} := by decide
    rw [hset, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0)]
    simp [Real.cos_neg, Real.cos_pi]

/-- Zero-volume totalization and negative-mass sign-flip witnesses:
1. At `x = 0`, both `cutoffMassResponse k 0 a b t` and `deriv (fun u => log (weight 0 u b t)) a / 0`
   evaluate to `0` for all `k, a, b, t` by totalized division by zero;
2. At negative masses `a = b = -1` and `t = 0`, `fixed_angle_mass_limit` tends to `-1`
   (opposite sign to `a = b = 1`);
3. At opposite-sign masses `a = -1, b = 1` and `n = 1`, `sector 1 x (-1) 1 < 0` eventually as
   `x → 0+`, confirming `sector_pos` fails for opposite-sign masses (`a * b < 0`, so `0 < a`
   cannot be dropped while keeping `0 < b` fixed; remark: for `x > 0`, `a, b < 0` still yields
   `sector n x a b = sector n x (-a) (-b) > 0` via `sector_pos` since
   `radSq (-a) (-b) t = radSq a b t`, whereas at `x = 0` and `n ≠ 0`, `sector n 0 a b = 0`). -/
theorem negative_mass_and_zero_volume_totalization_witness :
    (∀ (k : ℕ) (a b t : ℝ),
      cutoffMassResponse k 0 a b t = 0 ∧
      deriv (fun u => log (weight 0 u b t)) a / 0 = 0) ∧
    Tendsto (fun x => deriv (fun u => log (weight x u (-1) 0)) (-1) / x) atTop (𝓝 (-1)) ∧
    (∀ᶠ x : ℝ in 𝓝[>] 0, sector 1 x (-1) 1 < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k a b t
    refine ⟨?_, div_zero _⟩
    unfold cutoffMassResponse symmetricSum
    simp
  · have hrad : radSq (-1) (-1) 0 = 4 := by simp [radSq]; norm_num
    have hpos : 0 < radSq (-1) (-1) 0 := by linarith
    have h := fixed_angle_mass_limit (a := (-1 : ℝ)) (b := -1) (t := 0) hpos
    have hval : ((-1 : ℝ) + (-1) * Real.cos 0) / Real.sqrt (radSq (-1) (-1) 0) = -1 := by
      rw [hrad, Real.cos_zero]
      have hs : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs]
      norm_num
    simpa only [hval] using h
  · have hsmall := tendsto_sector_ratio_small 1 (-1) 1
    have hlim_neg : (((-1 : ℝ) * 1 / 4) ^ (1 : ℤ).natAbs /
        (((1 : ℤ).natAbs.factorial : ℝ) * (((1 : ℤ).natAbs + 1).factorial : ℝ))) < 0 := by
      norm_num
    have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0,
        (sector 1 x (-1) 1 / sector 0 x (-1) 1) / x ^ (2 * (1 : ℤ).natAbs) < 0 :=
      hsmall.eventually (Iio_mem_nhds hlim_neg)
    filter_upwards [hlt, self_mem_nhdsWithin] with x hx hxp
    have hxp' : 0 < x := hxp
    have hpow_pos : 0 < x ^ (2 * (1 : ℤ).natAbs) := pow_pos hxp' _
    have hs0_pos : 0 < sector 0 x (-1) 1 := by
      unfold sector
      apply div_pos _ Real.pi_pos
      have hc : Continuous (fun t : ℝ => Real.cos ((0 : ℤ) * t) * weight x (-1) 1 t) := by
        have hw : Continuous (fun t : ℝ => weight x (-1) 1 t) := by
          unfold weight radSq
          exact profile_contDiff.continuous.comp (by fun_prop)
        exact (by fun_prop : Continuous (fun t : ℝ => Real.cos ((0 : ℤ) * t))).mul hw
      apply intervalIntegral.integral_pos Real.pi_pos hc.continuousOn
      · intro t _
        simp only [Int.cast_zero, zero_mul, Real.cos_zero, one_mul]
        exact (profile_pos (mul_nonneg (sq_nonneg x) (radSq_nonneg (-1) 1 t))).le
      · refine ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
        simp only [Int.cast_zero, zero_mul, Real.cos_zero, one_mul]
        exact profile_pos (mul_nonneg (sq_nonneg x) (radSq_nonneg (-1) 1 0))
    have hdiv_neg : sector 1 x (-1) 1 / sector 0 x (-1) 1 < 0 :=
      (div_neg_iff.mp hx).resolve_left (fun h => not_lt_of_gt hpow_pos h.2) |>.1
    exact (div_neg_iff.mp hdiv_neg).resolve_left (fun h => not_lt_of_gt hs0_pos h.2) |>.1

end LeanHEP.Topics.StrongCP.Audits.R001_216
