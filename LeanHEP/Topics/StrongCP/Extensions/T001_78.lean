/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_68

/-!
# A periodic winding model with an exact charge constraint (T001-78)

Ai:2024cnp, `reply_to_recents.tex`, lines 84–92 (DEF-02, DEF-03, CLAIM-03).

On a circle of L sites, choose a site j uniformly. The charge increments
consist of a constant background and a single step at j, compensated so
that the total winding is k. The uniform choice defines a positive,
normalized site measure within each sector, and `avg` preserves
nonnegativity of functions. Individual charge configurations and the
subsequent Fourier weights can be signed or complex; no pointwise
positivity of `charge` is asserted. We subtract the product of means
after this second average, as in T001-68.

The compensation changes the constant term accompanying the contact
correlation. We can vary the local amplitude B independently of the mass
in the sector weights and still satisfy the sum rule at every volume.
We work with a circular lattice, without assuming a local transfer matrix
or taking a continuum limit in four dimensions.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.PeriodicWinding

open Filter Topology RotorPoisson LocalGlobal PhaseFactorizedSectorModel
open OddRootOfUnityClassification

noncomputable section

variable {L : ℕ}

/-- The shortest separation in lattice units around the circle. -/
def dist (x y : Fin L) : ℕ :=
  let r := (x.val - y.val) + (y.val - x.val)
  min r (L - r)

lemma dist_zero (x y : Fin L) : dist x y = 0 ↔ x = y := by
  simp only [dist, Fin.ext_iff]
  omega

/-- A winding configuration is labelled by its distinguished site j. -/
def charge (B : ℝ) (k : ℤ) (x j : Fin L) : ℝ :=
  (k - Real.sqrt (L * B)) / L + if j = x then Real.sqrt (L * B) else 0

def avg (u : Fin L → ℝ) : ℝ := (∑ j, u j) / L

/-- Within each winding sector the uniform measure on the distinguished site
has total mass one and preserves nonnegativity of real test functions. -/
theorem positive_law (hL : 0 < L) :
    avg (fun _ : Fin L => 1) = 1 ∧
    ∀ u : Fin L → ℝ, (∀ j, 0 ≤ u j) → 0 ≤ avg u := by
  constructor
  · simp [avg, hL.ne']
  · intro u hu
    exact div_nonneg (Finset.sum_nonneg fun j _ => hu j) (by positivity)

theorem winding (B : ℝ) (k : ℤ) (j : Fin L) :
    ∑ x, charge B k x j = k := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
  simp only [charge, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    mul_div_cancel₀ _ hn, sub_add_cancel]

theorem mean (B : ℝ) (k : ℤ) (x : Fin L) :
    avg (charge B k x) = k / (L : ℝ) := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos x).ne'
  simp [avg, charge, Finset.sum_add_distrib, mul_div_cancel₀ _ hn]

def pair (B : ℝ) (k : ℤ) (x y : Fin L) : ℝ :=
  avg fun j => charge B k x j * charge B k y j

/-- The sum rule follows configuration by configuration. -/
theorem sum_rule (B : ℝ) (k : ℤ) (hL : 0 < L) :
    ∑ x : Fin L, ∑ y : Fin L, pair B k x y = (k : ℝ) ^ 2 := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  simp only [pair, avg, ← Finset.sum_div]
  rw [show (∑ x : Fin L, ∑ y : Fin L, ∑ j : Fin L, charge B k x j * charge B k y j) =
      ∑ j : Fin L, (k : ℝ) ^ 2 by
    simp_rw [show ∀ x : Fin L, (∑ y : Fin L, ∑ j : Fin L, charge B k x j * charge B k y j) =
        ∑ j : Fin L, charge B k x j * (k : ℝ) from fun x => by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, winding]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, winding, sq]]
  simp [mul_div_cancel_left₀ _ hn]

/-- Expanding both steps leaves one contact term and a uniform correction. -/
theorem pair_eq {B : ℝ} (hB : 0 ≤ B) (k : ℤ) (x y : Fin L) :
    pair B k x y = (if dist x y = 0 then B else 0) - B / L + ((k : ℝ) / L) ^ 2 := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos x).ne'
  let a := Real.sqrt (L * B)
  let u := ((k : ℝ) - a) / L
  have ha : a ^ 2 = L * B := Real.sq_sqrt (by positivity)
  have he (j : Fin L) : charge B k x j * charge B k y j =
      u ^ 2 + (if j = x then a * u else 0) + (if j = y then a * u else 0) +
      (if j = x then (if x = y then a ^ 2 else 0) else 0) := by
    change (u + if j = x then a else 0) * (u + if j = y then a else 0) = _
    by_cases hj : j = x
    · subst j
      by_cases h : x = y <;> simp [h] <;> ring
    · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj]
      split <;> ring
  simp only [pair, avg, he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dist_zero]
  dsimp only [u]
  split <;> field_simp <;> ring_nf <;> rw [ha]
  ring


/-- Cyclically shifting the distinguished site transports the entire
configuration. Averaging over its uniform law preserves translations. -/
theorem rotation {B : ℝ} (hB : 0 ≤ B) (k : ℤ) (x y j r : Fin L) :
    charge B k (x + r) (j + r) = charge B k x j ∧
    pair B k (x + r) (y + r) = pair B k x y := by
  simp [charge, pair_eq hB, dist_zero]

/-- At L = 2 a bond reflection exchanges the sites. The reflection-even
linear test fails at k = 0. With the opposite sign it fails at k = 2
if one tests within that fixed sector. An odd reflection can interchange
k and −k, so these tests make no assertion about reflection positivity of
a law averaged over sectors. -/
theorem reflection_tests :
    pair 1 0 (0 : Fin 2) 1 < 0 ∧ -pair 1 2 (0 : Fin 2) 1 < 0 := by
  norm_num [pair_eq (by norm_num : (0 : ℝ) ≤ 1), dist_zero]

/-- The constant part of the connected correlator is fixed by the same
amplitude as the contact term. Here V is the normalised winding variance. -/
def kernel (B : ℝ) (V : ℂ) (x y : Fin L) : ℂ :=
  (if dist x y = 0 then (B : ℂ) else 0) + smoothConn B V L

/-- After the site average in each sector, form a second average with complex
sector weights of nonzero total weight. Subtracting the squared one-point
function at this stage gives the connected kernel. -/
theorem connected_average {B : ℝ} (hB : 0 ≤ B) (x y : Fin L)
    (K : Finset ℤ) (w : ℤ → ℂ) (h0 : ∑ k ∈ K, w k ≠ 0) :
    (∑ k ∈ K, w k * (pair B k x y : ℂ)) / (∑ k ∈ K, w k) -
        ((∑ k ∈ K, w k * (avg (charge B k x) : ℂ)) / (∑ k ∈ K, w k)) ^ 2 =
      kernel B (normVar (∑ k ∈ K, w k) (∑ k ∈ K, (k : ℂ) * w k)
        (∑ k ∈ K, (k : ℂ) ^ 2 * w k) L) x y := by
  have hn : (L : ℝ) ≠ 0 := by exact_mod_cast (Fin.pos x).ne'
  let d : ℂ := if dist x y = 0 then B else 0
  have hpair (k : ℤ) : (pair B k x y : ℂ) =
      d + (-((B : ℂ) / L) + (k : ℂ) ^ 2 / (L : ℂ) ^ 2) := by
    rw [pair_eq hB]
    unfold d
    split <;> push_cast <;> ring
  simp only [hpair, mean, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast,
    mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, add_div, mul_div_cancel_left₀ _ h0]
  have factor (k : ℤ) (a b : ℂ) : w k * (a / b) = a * w k / b := by ring
  simp only [factor, ← Finset.sum_div, kernel, smoothConn, normVar, Complex.ofReal_natCast, d]
  ring

/-- At every cutoff with nonvanishing partition sum, the kernel comes from
the normalised average of the two-point function of the winding steps. -/
theorem finite_kernel {B : ℝ} (hB : 0 ≤ B) (x y : Fin L) (m t : ℝ) (N : ℕ)
    (h0 : FixedCutoff.Z N 0 m 0 t L ≠ 0) :
    let w := weight (2 * Real.pi * m / L) 0 t
    let K := sectorWindow N
    (∑ k ∈ K, w k * (pair B k x y : ℂ)) / (∑ k ∈ K, w k) -
        ((∑ k ∈ K, w k * (avg (charge B k x) : ℂ)) / (∑ k ∈ K, w k)) ^ 2 =
      kernel B (cutoffVar K m 0 t L) x y := by
  intro w K
  have hw : ∑ k ∈ K, w k ≠ 0 := by
    simpa [FixedCutoff.Z, cutoffMoment, w, K] using h0
  simpa only [cutoffVar, cutoffMoment, pow_zero, pow_one, one_mul] using
    connected_average hB x y K w hw

/-- Only the size of the local window matters, provided it contains x. -/
def window (B : ℝ) (V : ℂ) (L W : ℕ) : ℂ := B + W * smoothConn B V L

theorem window_sum (B : ℝ) (V : ℂ) (x : Fin L) (S : Finset (Fin L)) (hx : x ∈ S) :
    ∑ y ∈ S, kernel B V x y = window B V L S.card := by
  simp [kernel, dist_zero, window, Finset.sum_add_distrib, hx]

theorem full_row (B : ℝ) (V : ℂ) (x : Fin L) :
    ∑ y, kernel B V x y = V := by
  have hn : (L : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos x).ne'
  rw [window_sum B V x _ (Finset.mem_univ _)]
  simp [window, smoothConn, mul_div_cancel₀ _ hn]

theorem full_average (B : ℝ) (V : ℂ) (hL : 0 < L) :
    (∑ x : Fin L, ∑ y : Fin L, kernel B V x y) / (L : ℂ) = V := by
  simp [full_row, mul_div_cancel_left₀ _ (show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne')]


/-- For sufficiently large L, a fixed positive W is realised by the first
W consecutive sites, with the insertion at the origin. -/
theorem window_realised (B : ℝ) (V : ℂ) {W : ℕ} (hW : 0 < W) (h : W ≤ L) :
    let S := (Finset.univ : Finset (Fin W)).map (Fin.castLEEmb h)
    ∑ y ∈ S, kernel B V (⟨0, hW.trans_le h⟩ : Fin L) y = window B V L W := by
  intro S
  have hx : (⟨0, hW.trans_le h⟩ : Fin L) ∈ S :=
    Finset.mem_map.mpr ⟨⟨0, hW⟩, Finset.mem_univ _, rfl⟩
  rw [window_sum B V _ S hx]
  simp [S]

/-! ## Two orders of limits

In the generic local-limit statements below, `cutoff_first` excludes
half-integer twists only (and therefore includes odd roots), while
`order_comparison` additionally requires ¬ oddRoot. Half-integer twists are
handled separately by `cutoff_first_half` and `volume_first_half`. This local
usage differs from `Gapped.regular_iff` (¬ oddRoot), under which half-integer
twists are regular and `volume_first` applies to them.

The next two definitions are the reduced expressions obtained above.
For fixed W > 0 we only need L ≥ W. The denominator statements ensure
that eventual values are ordinary quotients in both orders of limits. -/

def glob (m t : ℝ) (N L : ℕ) : ℂ := cutoffVar (sectorWindow N) m 0 t L

def win (B m t : ℝ) (W N L : ℕ) : ℂ := window B (glob m t N L) L W

theorem window_limit (B : ℝ) (W : ℕ) {V : ℝ → ℂ} {a : ℂ}
    (h : Tendsto (fun β => V β / β) atTop (𝓝 a)) :
    Tendsto (fun L : ℕ => window B (V L) L W) atTop (𝓝 (B + (W : ℂ) * a)) := by
  have hw : (0 : ℝ) ≤ W := by positivity
  have ht := localWindow_tendsto_of_scaled B h (le_refl 0) hw
  simp only [localWindow_eq B _ _ (le_refl 0) hw, sub_zero, Complex.ofReal_natCast] at ht
  exact ht.comp tendsto_natCast_atTop_atTop

theorem cutoff_first_inner (B t : ℝ) (W : ℕ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ L : ℕ in atTop, moment 0 m L 0 t ≠ 0 ∧
      (∀ᶠ N in atTop, FixedCutoff.Z N 0 m 0 t L ≠ 0) ∧
      Tendsto (fun N => glob m t N L) atTop (𝓝 (connected m L 0 t)) ∧
      Tendsto (fun N => win B m t W N L) atTop
        (𝓝 (window B (connected m L 0 t) L W)) := by
  have hz : ∀ᶠ β in atTop, moment 0 m β 0 t ≠ 0 := by
    by_cases h : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2
    · exact (connected_tendsto_contact_off_half_integer m 0 t hm h).1
    push Not at h
    obtain ⟨r, rfl⟩ := h
    exact (connected_scaled_tendsto_half_integer m 0 r hm (by norm_num)).1
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hz, eventually_gt_atTop 0]
    with L h0 hL
  obtain ⟨hn, hv⟩ := Gapped.variance_limit t hm (by exact_mod_cast hL : (0 : ℝ) < L) h0
  exact ⟨h0, hn, hv, (((hv.sub_const (B : ℂ)).div_const ((L : ℝ) : ℂ)).const_mul
    (W : ℂ)).const_add (B : ℂ)⟩

/-- Summing the sectors first, the local limit is B, while the global one
is c = 1/(4π²m), except at half-integer twists. This includes odd roots. -/
theorem cutoff_first (B t : ℝ) (W : ℕ) {m : ℝ} (hm : 0 < m)
    (ht : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2) :
    IteratedLimit (fun L N => win B m t W N L) atTop atTop (B : ℂ) ∧
    IteratedLimit (fun L N => glob m t N L) atTop atTop (rotorContactSusceptibility m : ℂ) := by
  have hv := (connected_tendsto_contact_off_half_integer m 0 t hm ht).2
  have hi := cutoff_first_inner B t W hm
  refine ⟨⟨_, hi.mono fun _ h => h.2.2.2, ?_⟩,
    ⟨_, hi.mono fun _ h => h.2.2.1, hv.comp tendsto_natCast_atTop_atTop⟩⟩
  simpa only [mul_zero, add_zero] using! window_limit B W (scaled_tendsto_zero hv)

/-- At half twist the global real part tends to minus infinity. The local
limit depends on the number of sites retained. -/
theorem cutoff_first_half (B : ℝ) (W : ℕ) (r : ℤ) {m : ℝ} (hm : 0 < m) :
    let t := (r : ℝ) + 1 / 2
    halfCoefficient m 0 ≠ 0 ∧
    IteratedLimit (fun L N => win B m t W N L) atTop atTop
      (B + (W : ℂ) * halfCoefficient m 0) ∧
    (∀ᶠ L : ℕ in atTop, Tendsto (fun N => glob m t N L) atTop (𝓝 (connected m L 0 t))) ∧
    Tendsto (fun L : ℕ => (connected m L 0 t).re) atTop atBot := by
  intro t
  have hi := cutoff_first_inner B t W hm
  have hv : Tendsto (fun β : ℝ => connected m β 0 t / β) atTop (𝓝 (halfCoefficient m 0)) :=
    (connected_scaled_tendsto_half_integer m 0 r hm (by norm_num)).2
  have hr := connected_real_tendsto_atBot_half_integer m 0 r hm (by norm_num)
  refine ⟨sumFirst_half_coefficient_ne_zero m 0 hm (by norm_num),
    ⟨_, hi.mono fun _ h => h.2.2.2, ?_⟩, hi.mono fun _ h => h.2.2.1, ?_⟩
  · exact window_limit B W (V := fun β => connected m β 0 t) hv
  · exact hr.comp tendsto_natCast_atTop_atTop

theorem finite_denominator (t : ℝ) (N : ℕ) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ L : ℕ in atTop, FixedCutoff.Z N 0 m 0 t L ≠ 0 :=
  tendsto_natCast_atTop_atTop.eventually (Gapped.finite_denominator t N hm)

theorem volume_regular (B t : ℝ) (W N : ℕ) {m : ℝ} (hm : 0 < m)
    (h : phaseWindowSum (2 * Real.pi * t) N ≠ 0) :
    Tendsto (win B m t W N) atTop (𝓝 (B : ℂ)) ∧
    Tendsto (glob m t N) atTop (𝓝 0) := by
  have hv : Tendsto (cutoffVar (sectorWindow N) m 0 t) atTop (𝓝 0) := by
    rw [show cutoffVar (sectorWindow N) m 0 t = FixedCutoff.susceptibility N m 0 t from
      funext (cutoffVar_eq_susceptibility N m 0 t)]
    exact (FixedCutoff.tendsto_zero_iff N m 0 t hm.ne').mpr h
  refine ⟨?_, hv.comp tendsto_natCast_atTop_atTop⟩
  simpa only [mul_zero, add_zero] using! window_limit B W (scaled_tendsto_zero hv)

theorem volume_cancelling (B t : ℝ) (W N : ℕ) {m : ℝ} (hm : 0 < m)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) :
    Gapped.slope m t ≠ 0 ∧
    Tendsto (win B m t W N) atTop (𝓝 (B + (W : ℂ) * Gapped.slope m t)) ∧
    Tendsto (fun L => ‖glob m t N L‖) atTop atTop := by
  have hv : Tendsto (fun β => cutoffVar (sectorWindow N) m 0 t β / β) atTop
      (𝓝 (Gapped.slope m t)) := by
    simp only [cutoffVar_eq_susceptibility, ← Gapped.coefficient_eq m t N h]
    exact FixedCutoff.linear_limit N m 0 t hm.ne' h
  have hn : Gapped.slope m t ≠ 0 := by
    rw [← Gapped.coefficient_eq m t N h]
    exact FixedCutoff.coefficient_ne_zero 0 hm.ne' h
  exact ⟨hn, window_limit B W hv, (Gapped.norm_diverges hv hn).comp tendsto_natCast_atTop_atTop⟩


/-- This order includes half-integer twists. Removing the volume regulator
first suppresses the global variance at every regular cutoff. -/
theorem volume_first (B t : ℝ) (W : ℕ) {m : ℝ} (hm : 0 < m) (h : ¬ Gapped.oddRoot t) :
    IteratedLimit (win B m t W) atTop atTop (B : ℂ) ∧
    IteratedLimit (glob m t) atTop atTop 0 := by
  have H := fun N => volume_regular B t W N hm ((Gapped.regular_iff t).mpr h N)
  exact ⟨⟨fun _ => _, Eventually.of_forall fun N => (H N).1, tendsto_const_nhds⟩,
    ⟨fun _ => _, Eventually.of_forall fun N => (H N).2, tendsto_const_nhds⟩⟩

theorem volume_first_half (B : ℝ) (W : ℕ) (r : ℤ) {m : ℝ} (hm : 0 < m) :
    let t := (r : ℝ) + 1 / 2
    IteratedLimit (win B m t W) atTop atTop (B : ℂ) ∧
    IteratedLimit (glob m t) atTop atTop 0 :=
  volume_first B _ W hm (Gapped.half_regular r)

/-- At an odd root the two classes of inner limits recur arbitrarily far
out. The local limits differ for any nonempty window. Some global inner
limits already diverge in norm. -/
theorem volume_first_odd (B : ℝ) {W : ℕ} (hW : 0 < W) {m t : ℝ}
    (hm : 0 < m) (ho : Gapped.oddRoot t) :
    (¬ ∃ z, IteratedLimit (win B m t W) atTop atTop z) ∧
    ¬ ∃ z, IteratedLimit (glob m t) atTop atTop z := by
  obtain ⟨hz, hr⟩ := Gapped.mixed_at_odd_root ho
  constructor
  · rintro ⟨z, g, hg, hl⟩
    have e : z = B := by
      refine tendsto_nhds_unique_of_frequently_eq hl tendsto_const_nhds ?_
      exact (hr.and_eventually hg).mono fun N hN => tendsto_nhds_unique hN.2
        (volume_regular B t W N hm hN.1).1
    have e' : z = B + (W : ℂ) * Gapped.slope m t := by
      refine tendsto_nhds_unique_of_frequently_eq hl tendsto_const_nhds ?_
      exact (hz.and_eventually hg).mono fun N hN => tendsto_nhds_unique hN.2
        (volume_cancelling B t W N hm hN.1).2.1
    obtain ⟨N, hN⟩ := hz.exists
    apply mul_ne_zero (show (W : ℂ) ≠ 0 by exact_mod_cast hW.ne')
      (volume_cancelling B t W N hm hN).1
    linear_combination e - e'
  · rintro ⟨z, g, hg, _⟩
    obtain ⟨N, hN, h'⟩ := (hz.and_eventually hg).exists
    exact not_tendsto_nhds_of_tendsto_atTop (volume_cancelling B t W N hm hN).2.2 _ h'.norm

theorem cutoff_first_odd (B : ℝ) (W : ℕ) {m t : ℝ} (hm : 0 < m) (ho : Gapped.oddRoot t) :
    IteratedLimit (fun L N => win B m t W N L) atTop atTop (B : ℂ) ∧
    IteratedLimit (fun L N => glob m t N L) atTop atTop (rotorContactSusceptibility m : ℂ) := by
  apply cutoff_first B t W hm
  rintro r rfl
  exact Gapped.half_regular r ho

/-- The nonzero slope at an exceptional twist also obstructs the final
large-window limit of the shifted branch. -/
theorem growing_window (B : ℝ) {a : ℂ} (ha : a ≠ 0) :
    Tendsto (fun W : ℕ => ‖(B : ℂ) + W * a‖) atTop atTop := by
  have h : Tendsto (fun r : ℝ => ((B : ℂ) + r * a) / r) atTop (𝓝 a) := by
    have ht := (scaled_tendsto_zero (tendsto_const_nhds (x := (B : ℂ)))).add_const a
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [add_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
  simpa only [Function.comp_def, Complex.ofReal_natCast] using
    (Gapped.norm_diverges h ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Away from half-integer twists and nontrivial odd-order roots of the twist
phase, both orders give the same fixed-window value B. The global limit is
zero with volume taken first and 1/(4π²m) with the sector sum taken first.
The limit identity allows every real B. For the charge construction giving
this kernel, `finite_kernel` requires B ≥ 0 and a nonzero partition sum. -/
theorem order_comparison (B t : ℝ) (W : ℕ) {m : ℝ} (hm : 0 < m)
    (ht : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2) (ho : ¬ Gapped.oddRoot t) :
    IteratedLimit (win B m t W) atTop atTop (B : ℂ) ∧
    IteratedLimit (fun L N => win B m t W N L) atTop atTop (B : ℂ) ∧
    IteratedLimit (glob m t) atTop atTop 0 ∧
    IteratedLimit (fun L N => glob m t N L) atTop atTop (rotorContactSusceptibility m : ℂ) ∧
    rotorContactSusceptibility m ≠ 0 := by
  obtain ⟨hw, hg⟩ := volume_first B t W hm ho
  obtain ⟨hw', hg'⟩ := cutoff_first B t W hm ht
  exact ⟨hw, hw', hg, hg', by unfold rotorContactSusceptibility; positivity⟩

/-- Explicit mismatch at zero twist, with a strictly positive amplitude.
The sector sum rule holds for every L and k, yet the volume-first global
limit is zero even though the local amplitude is twice c. -/
theorem mismatch {m : ℝ} (hm : 0 < m) (W : ℕ) :
    let B := 2 * rotorContactSusceptibility m
    0 < B ∧ B ≠ rotorContactSusceptibility m ∧
    (∀ L : ℕ, 0 < L → ∀ k : ℤ, ∑ x : Fin L, ∑ y : Fin L, pair B k x y = (k : ℝ) ^ 2) ∧
    IteratedLimit (win B m 0 W) atTop atTop (B : ℂ) ∧
    IteratedLimit (glob m 0) atTop atTop 0 := by
  intro B
  have hc : 0 < rotorContactSusceptibility m := by unfold rotorContactSusceptibility; positivity
  have ho : ¬ Gapped.oddRoot 0 := by
    rintro ⟨h, _⟩
    exact h (by simp [phaseExp])
  obtain ⟨hw, hg⟩ := volume_first B 0 W hm ho
  exact ⟨by unfold B; positivity, by unfold B; linarith, fun _ hL k => sum_rule B k hL, hw, hg⟩

end

def provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.PeriodicWinding.order_comparison"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 84, lineEnd := 92 }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.3-astra", reasoningEffort := .unknown }

end LeanHEP.Topics.StrongCP.PeriodicWinding
