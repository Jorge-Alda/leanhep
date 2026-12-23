import Mathlib.RingTheory.Idempotents
import LeanHEP.Topics.StrongCP.Extensions.T001_110
import LeanHEP.Topics.StrongCP.Extensions.T001_111

/-!
# Massless flavours, stationary branches and product-measure sums

Ai:2020ptm, CPlimits.tex L1125–1162, L1630–1648 and L2166–2171. This continues T001-110
and T001-111.

* `guarded`, `totalized_massless`, `guarded_tendsto_massless`: the relaxed susceptibility
  at vanishing coefficients, where `0⁻¹ = 0` would drop a massless flavour.
* `critical_exists_unique`, `branch_unique`, `theta_branch`: local uniqueness of the relaxed
  branch and its theta dependence, for the static three-angle potential.
* `weighted_average_guarded`, `weighted_average_fails`: the weighted mean with and without
  integrability of the weighted insertion.
* `count_sum`, `count_sector`, `count_bessel`: sums over counts of product-measure integrals.
* `separated_pair_closed`: excluded separations on `[0,1]` including `r = 0`.

The one-body weights, their integrals and the static potential are inputs.

@Jorge-Alda | claude-opus-5-6 | medium

F001-126. @arossia94 | gpt-6.2-astra | ultra
-/

open Filter Topology LeanHEP
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_126

section Susceptibility

open LeanHEP.Topics.StrongCP.Extensions.T001_96 LeanHEP.Topics.StrongCP.Extensions.T001_99
  LeanHEP.Topics.StrongCP.Extensions.T001_110

/-- Product of the three coefficients. -/
def triple (A : Angles) : ℝ := A 0 * A 1 * A 2

/-- Sum of the pairwise products. -/
def pairs (A : Angles) : ℝ := A 0 * A 1 + A 0 * A 2 + A 1 * A 2

/-- Susceptibility without inverses of the individual coefficients. The quotient itself is
totalized where its denominator vanishes, see `denominator_eq_zero_iff`. -/
def guarded (A : Angles) (C : ℝ) : ℝ := susceptibility A C

theorem guarded_eq {A : Angles} (C : ℝ) (_ha : ∀ i, 0 < A i) :
    guarded A C = susceptibility A C := rfl

/-- For nonnegative input the denominator vanishes exactly when two coefficients vanish,
or when `C` and one coefficient vanish. -/
theorem denominator_eq_zero_iff {A : Angles} {C : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 ≤ C) :
    triple A + C * pairs A = 0 ↔
      (∃ i j, i ≠ j ∧ A i = 0 ∧ A j = 0) ∨ (C = 0 ∧ ∃ i, A i = 0) := by
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have h01 := mul_nonneg h0 h1
  have h02 := mul_nonneg h0 h2
  have h12 := mul_nonneg h1 h2
  constructor
  · intro h
    have ht : 0 ≤ triple A := mul_nonneg h01 h2
    have hp : 0 ≤ pairs A := by unfold pairs; positivity
    have hcp := mul_nonneg hc hp
    have t0 : triple A = 0 := by linarith
    have p0 : C * pairs A = 0 := by linarith
    have hz : A 0 = 0 ∨ A 1 = 0 ∨ A 2 = 0 := by
      simpa [triple, or_assoc] using t0
    rcases mul_eq_zero.mp p0 with hC | hP
    · right
      refine ⟨hC, ?_⟩
      rcases hz with h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
    · left
      have e01 : A 0 * A 1 = 0 := by unfold pairs at hP; linarith
      have e02 : A 0 * A 2 = 0 := by unfold pairs at hP; linarith
      have e12 : A 1 * A 2 = 0 := by unfold pairs at hP; linarith
      rcases mul_eq_zero.mp e01 with h | h
      · rcases mul_eq_zero.mp e12 with h' | h'
        exacts [⟨0, 1, by decide, h, h'⟩, ⟨0, 2, by decide, h, h'⟩]
      · rcases mul_eq_zero.mp e02 with h' | h'
        exacts [⟨1, 0, by decide, h, h'⟩, ⟨1, 2, by decide, h, h'⟩]
  · rintro (⟨i, j, hij, hi, hj⟩ | ⟨rfl, i, hi⟩)
    · fin_cases i <;> fin_cases j <;> simp_all [triple, pairs]
    · fin_cases i <;> simp_all [triple]

theorem guarded_bounds {A : Angles} {C : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 ≤ C) (i : Fin 3) :
    0 ≤ guarded A C ∧ guarded A C ≤ A i := by
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  have ht : 0 ≤ triple A := by unfold triple; positivity
  have hp : 0 ≤ pairs A := by unfold pairs; positivity
  change 0 ≤ C * triple A / (triple A + C * pairs A) ∧
    C * triple A / (triple A + C * pairs A) ≤ A i
  refine ⟨by positivity, div_le_of_le_mul₀ (by positivity) (ha i) ?_⟩
  have key : triple A ≤ A i * pairs A := by
    have h01 := mul_nonneg h0 h1
    have h02 := mul_nonneg h0 h2
    have h12 := mul_nonneg h1 h2
    unfold triple pairs
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · nlinarith [mul_nonneg h0 h01, mul_nonneg h0 h02]
    · nlinarith [mul_nonneg h1 h01, mul_nonneg h1 h12]
    · nlinarith [mul_nonneg h2 h02, mul_nonneg h2 h12]
  nlinarith [mul_le_mul_of_nonneg_left key hc, mul_nonneg (ha i) ht]

theorem guarded_massless {A : Angles} (C : ℝ) {i : Fin 3} (hi : A i = 0) : guarded A C = 0 := by
  have ht : triple A = 0 := by fin_cases i <;> simp_all [triple]
  change C * triple A / (triple A + C * pairs A) = 0
  rw [ht, mul_zero, zero_div]

/-- With `0⁻¹ = 0` the reciprocal expression drops a massless flavour. For nonnegative
input with a massless flavour it agrees with `guarded` only at `C = 0`. -/
theorem totalized_massless {A : Angles} {C : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 ≤ C) {i : Fin 3}
    (hi : A i = 0) : inverseSusceptibility A C = guarded A C ↔ C = 0 := by
  have hd : 0 < 1 + C * ∑ j, (A j)⁻¹ :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hc (Finset.sum_nonneg fun j _ => inv_nonneg.mpr (ha j)))
  rw [guarded_massless C hi, inverseSusceptibility, div_eq_zero_iff, or_iff_left hd.ne']

/-- At any point with a vanishing coefficient, `guarded` tends to its value zero as the
coefficients and `C` jointly approach the point through nonnegative values. -/
theorem guarded_tendsto_massless (A₀ : Angles) (C₀ : ℝ) {i : Fin 3} (hi : A₀ i = 0) :
    Tendsto (fun p : Angles × ℝ => guarded p.1 p.2)
      (𝓝[{p | (∀ j, 0 ≤ p.1 j) ∧ 0 ≤ p.2}] (A₀, C₀)) (𝓝 0) := by
  have ht : Tendsto (fun p : Angles × ℝ => p.1 i) (𝓝[{p | (∀ j, 0 ≤ p.1 j) ∧ 0 ≤ p.2}] (A₀, C₀))
      (𝓝 0) := by
    have h : Continuous (fun p : Angles × ℝ => p.1 i) := by fun_prop
    have h' := h.tendsto (A₀, C₀)
    simp only [hi] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  refine tendsto_const_nhds.squeeze' ht ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with p hp
  · exact (guarded_bounds hp.1 hp.2 i).1
  · exact (guarded_bounds hp.1 hp.2 i).2

/-- At a point with a vanishing coefficient, the reciprocal expression has the same limit zero
when approached through positive coefficients and `C ≥ 0`. -/
theorem totalized_tendsto_massless (A₀ : Angles) (C₀ : ℝ) {i : Fin 3} (hi : A₀ i = 0) :
    Tendsto (fun p : Angles × ℝ => inverseSusceptibility p.1 p.2)
      (𝓝[{p | (∀ j, 0 < p.1 j) ∧ 0 ≤ p.2}] (A₀, C₀)) (𝓝 0) := by
  refine ((guarded_tendsto_massless A₀ C₀ hi).mono_left (nhdsWithin_mono _ ?_)).congr' ?_
  · exact fun p hp => ⟨fun j => (hp.1 j).le, hp.2⟩
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact susceptibility_eq_inverse p.2 fun i => (hp.1 i).ne'

theorem coeff_pos {f B : ℝ} {m : Angles} (hf : 0 < f) (hB : 0 < B) (hm : ∀ i, 0 < m i)
    (i : Fin 3) : 0 < coeff f B m i := mul_pos (mul_pos hB (pow_pos hf _)) (hm i)

/-- For positive `f`, `B` and masses the strong-coupling limit is the same for both signs of `lam`. -/
theorem strong_coupling_both {f B : ℝ} {m : Angles} (hf : 0 < f) (hB : 0 < B)
    (hm : ∀ i, 0 < m i) :
    Tendsto (fun lam => guarded (coeff f B m) (strength f lam)) (cocompact ℝ)
      (𝓝 ((∑ i, (coeff f B m i)⁻¹)⁻¹)) := by
  simp only [guarded_eq _ (coeff_pos hf hB hm)]
  have h := strong_coupling hf hB hm
  rw [cocompact_eq_atBot_atTop, tendsto_sup]
  refine ⟨(h.comp tendsto_neg_atBot_atTop).congr fun lam => ?_, h⟩
  simp [strength]

/-- With a massless flavour the guarded value is zero at every coupling. -/
theorem strong_coupling_massless (f B : ℝ) {m : Angles} {i : Fin 3} (hi : m i = 0) (lam : ℝ) :
    guarded (coeff f B m) (strength f lam) = 0 :=
  guarded_massless _ (i := i) (by simp [coeff, hi])

end Susceptibility

section Branch

open LeanHEP.Topics.StrongCP.Extensions.T001_96 LeanHEP.Topics.StrongCP.Extensions.T001_99
  LeanHEP.Topics.StrongCP.Extensions.T001_110

/-- The three stationarity equations. -/
def critical (A : Angles) (C q : ℝ) (x : Angles) : Prop :=
  ∀ i, A i * Real.sin (x i) = C * Real.sin (q - ∑ j, x j)

theorem critical_iff (f B lam q : ℝ) (m α x : Angles) :
    critical (coeff f B m) (strength f lam) (q + ∑ i, α i) x ↔ stationary f B lam q m α x := by
  simp only [critical, stationary, component, angle, coeff, strength, sub_eq_zero]

theorem residual_small {q : ℝ} {x : Angles} (hq : |q| < Real.pi / 8)
    (hx : ∀ i, |x i| < Real.pi / 8) :
    -(Real.pi / 2) < q - ∑ j, x j ∧ q - ∑ j, x j < Real.pi / 2 := by
  have h0 := abs_lt.mp (hx 0)
  have h1 := abs_lt.mp (hx 1)
  have h2 := abs_lt.mp (hx 2)
  have h := abs_lt.mp hq
  rw [Fin.sum_univ_three]
  constructor <;> linarith [h.1, h.2, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

theorem critical_le {A : Angles} {C q : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 ≤ C)
    (hq : |q| < Real.pi / 8) {x y : Angles} (hx : ∀ i, |x i| < Real.pi / 8)
    (hy : ∀ i, |y i| < Real.pi / 8) (cx : critical A C q x) (cy : critical A C q y)
    (hs : ∑ j, x j ≤ ∑ j, y j) (i : Fin 3) : y i ≤ x i := by
  have rx := residual_small hq hx
  have ry := residual_small hq hy
  have hsin : Real.sin (q - ∑ j, y j) ≤ Real.sin (q - ∑ j, x j) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two ry.1.le rx.2.le (by linarith)
  have h : Real.sin (y i) ≤ Real.sin (x i) := by
    refine le_of_mul_le_mul_left ?_ (ha i)
    rw [cx i, cy i]
    exact mul_le_mul_of_nonneg_left hsin hc
  have hp := Real.pi_pos
  have bx := abs_lt.mp (hx i)
  have bY := abs_lt.mp (hy i)
  exact (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [bY.1], by linarith [bY.2]⟩
    ⟨by linarith [bx.1], by linarith [bx.2]⟩).mp h

/-- For positive coefficients, `C ≥ 0` and `|q| < π/8`, there is at most one stationary point
with all angles below `π/8` in absolute value. This cube does not depend on `A` or `C`. -/
theorem critical_unique {A : Angles} {C q : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 ≤ C)
    (hq : |q| < Real.pi / 8) {x y : Angles} (hx : ∀ i, |x i| < Real.pi / 8)
    (hy : ∀ i, |y i| < Real.pi / 8) (cx : critical A C q x) (cy : critical A C q y) : x = y := by
  have main {x y : Angles} (hx : ∀ i, |x i| < Real.pi / 8) (hy : ∀ i, |y i| < Real.pi / 8)
      (cx : critical A C q x) (cy : critical A C q y) (hs : ∑ j, x j ≤ ∑ j, y j) : x = y := by
    have h := critical_le ha hc hq hx hy cx cy hs
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [Fin.sum_univ_three] at hs
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  rcases le_total (∑ j, x j) (∑ j, y j) with h | h
  · exact main hx hy cx cy h
  · exact (main hy hx cy cx h).symm

theorem eventually_small {x : ℝ → Angles} (hx : x 0 = 0)
    (hd : ∀ i, ContinuousAt (fun q => x q i) 0) :
    ∀ᶠ q in 𝓝 (0 : ℝ), |q| < Real.pi / 8 ∧ ∀ i, |x q i| < Real.pi / 8 := by
  have hp : 0 < Real.pi / 8 := by positivity
  refine Filter.Eventually.and ?_ (eventually_all.mpr fun i => ?_)
  · exact (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const hp
  · exact (hd i).abs.tendsto.eventually_lt_const (by simpa [hx] using hp)

/-- For positive coefficients, `C ≥ 0` and `q` near zero there is exactly one stationary point
in the cube. -/
theorem critical_exists_unique {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 ≤ C) :
    ∀ᶠ q in 𝓝 (0 : ℝ), ∃! x : Angles, (∀ i, |x i| < Real.pi / 8) ∧ critical A C q x := by
  obtain ⟨x, hx, hv, hs⟩ := branch_exists A C ha hc
  filter_upwards [hs, eventually_small hx fun i => (hv i).continuousAt] with q h hb
  exact ⟨x q, ⟨hb.2, h.2⟩, fun y hy => critical_unique ha hc hb.1 hy.1 hb.2 hy.2 h.2⟩

/-- For positive coefficients and `C ≥ 0`, two stationary branches through zero, continuous
there, agree near `q = 0`. -/
theorem branch_unique {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 ≤ C) {x y : ℝ → Angles}
    (hx : x 0 = 0) (hy : y 0 = 0) (hdx : ∀ i, ContinuousAt (fun q => x q i) 0)
    (hdy : ∀ i, ContinuousAt (fun q => y q i) 0) (cx : ∀ᶠ q in 𝓝 (0 : ℝ), critical A C q (x q))
    (cy : ∀ᶠ q in 𝓝 (0 : ℝ), critical A C q (y q)) : x =ᶠ[𝓝 0] y := by
  filter_upwards [cx, cy, eventually_small hx hdx, eventually_small hy hdy] with q h h' b b'
  exact critical_unique ha hc b.1 b.2 b'.2 h h'

/-- For `|q| < π/8`, uniqueness in the cube survives exactly one massless flavour when `C > 0`
and the other two coefficients are positive. The point has
`x i = q` and its other two angles zero. -/
theorem critical_one_massless {A : Angles} {C q : ℝ} (hc : 0 < C) {i : Fin 3} (hi : A i = 0)
    (ha : ∀ j, j ≠ i → 0 < A j) (hq : |q| < Real.pi / 8) {x : Angles}
    (hx : ∀ j, |x j| < Real.pi / 8) : critical A C q x ↔ x = Pi.single i q := by
  constructor
  · intro cx
    have r := residual_small hq hx
    have hp := Real.pi_pos
    have hs : Real.sin (q - ∑ j, x j) = 0 := by
      have h := cx i
      rw [hi, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hc.ne'
    have hr : q - ∑ j, x j = 0 :=
      (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [r.1]) (by linarith [r.2])).mp hs
    have hj (j : Fin 3) (h : j ≠ i) : x j = 0 := by
      have e := cx j
      rw [hs, mul_zero] at e
      have b := abs_lt.mp (hx j)
      exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [b.1]) (by linarith [b.2])).mp
        ((mul_eq_zero.mp e).resolve_left (ha j h).ne')
    have hsum : ∑ j, x j = x i := Finset.sum_eq_single i (fun j _ h => hj j h) (by simp)
    ext j
    by_cases h : j = i
    · subst h
      rw [Pi.single_eq_same]
      linarith
    · rw [Pi.single_eq_of_ne h, hj j h]
  · rintro rfl j
    have hs : ∑ k, (Pi.single i q : Angles) k = q := by simp
    rw [hs, sub_self, Real.sin_zero, mul_zero]
    by_cases h : j = i
    · rw [h, hi, zero_mul]
    · rw [Pi.single_eq_of_ne h, Real.sin_zero, mul_zero]

/-- At `q = 0`, with two massless flavours, a whole line of stationary points passes through
zero. -/
theorem two_massless_line {A : Angles} (C : ℝ) (h0 : A 0 = 0) (h1 : A 1 = 0) (t : ℝ) :
    critical A C 0 ![t, -t, 0] := by
  intro i
  fin_cases i <;> simp [h0, h1, Fin.sum_univ_three]

/-- Uniqueness is only local: at `q = 0` the point `(π,0,0)` is also stationary. -/
theorem critical_not_global (A : Angles) (C : ℝ) :
    critical A C 0 0 ∧ critical A C 0 ![Real.pi, 0, 0] ∧ (![Real.pi, 0, 0] : Angles) ≠ 0 := by
  refine ⟨fun i => by simp, fun i => ?_, fun h => ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_three]
  · exact Real.pi_ne_zero (by simpa using congrFun h 0)

/-- Theta dependence at fixed mass phases `α`, along the relaxed branch, for positive `f`, `B`
and masses. The first derivative
is given for every `θ` near `-∑ α`. The slope vanishes and the curvature equals the
susceptibility at `θ = -∑ α`. If the phases are instead chosen with `∑ β = -θ` for each `θ`,
the energy is a constant. -/
theorem theta_branch {f B : ℝ} (lam : ℝ) (m α : Angles) (hf : 0 < f) (hB : 0 < B)
    (hm : ∀ i, 0 < m i) :
    ∃ x : ℝ → Angles, x 0 = 0 ∧
      (∀ᶠ θ in 𝓝 (-∑ i, α i), stationary f B lam θ m α (x (θ + ∑ i, α i)) ∧
        (∀ᶠ y in 𝓝 (x (θ + ∑ i, α i)), y ≠ x (θ + ∑ i, α i) →
          shiftedPotential f B lam θ m α (x (θ + ∑ i, α i)) < shiftedPotential f B lam θ m α y) ∧
        HasDerivAt (fun t => shiftedPotential f B lam t m α (x (t + ∑ i, α i)))
          (strength f lam * Real.sin (θ + ∑ i, α i - ∑ j, x (θ + ∑ i, α i) j)) θ) ∧
      deriv (fun t => shiftedPotential f B lam t m α (x (t + ∑ i, α i))) (-∑ i, α i) = 0 ∧
      deriv (deriv (fun t => shiftedPotential f B lam t m α (x (t + ∑ i, α i)))) (-∑ i, α i) =
        guarded (coeff f B m) (strength f lam) ∧
      ∀ (θ : ℝ) (β : Angles), ∑ i, β i = -θ →
        shiftedPotential f B lam θ m β (x (θ + ∑ i, β i)) =
          -(∑ i, coeff f B m i) - strength f lam := by
  have ha := coeff_pos hf hB hm
  have hc : 0 ≤ strength f lam := by unfold strength; positivity
  obtain ⟨x, hx, hv, hs⟩ := branch_exists _ _ ha hc
  have hmin := stationary_min hf hB hm x hx (fun i => (hv i).continuousAt) (hs.mono fun _ h => h.2)
  have hrel := relaxed _ _ ha hc x hx hv hs
  have hE : (fun t => shiftedPotential f B lam t m α (x (t + ∑ i, α i))) =
      fun t => energy (coeff f B m) (strength f lam) x (t + ∑ i, α i) := by
    funext t
    rw [shifted_eq, energy]
  have htheta := theta_choice _ (∑ i, α i) _ hrel.1 hrel.2
  have hshift : Tendsto (fun θ : ℝ => θ + ∑ i, α i) (𝓝 (-∑ i, α i)) (𝓝 0) := by
    have h : Continuous (fun θ : ℝ => θ + ∑ i, α i) := by fun_prop
    exact h.tendsto' _ _ (neg_add_cancel _)
  refine ⟨x, hx, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hshift.eventually hmin, hshift.eventually hs] with θ h h'
    refine ⟨(critical_iff f B lam θ m α _).mp h'.2, ?_, ?_⟩
    · simpa only [shifted_eq, energy] using h.2
    · rw [hE]
      exact (envelope _ _ x _ h'.1 h'.2).comp_add_const θ (∑ i, α i)
  · rw [hE]
    exact htheta.1
  · rw [hE, guarded_eq _ ha]
    exact htheta.2
  · intro θ β hβ
    rw [shifted_eq, hβ, add_neg_cancel, hx]
    simp [potential]

/-- For positive coefficients, `C > 0` and `|q| < π/8`, the slope at a stationary point in the
cube vanishes only at `q = 0`. -/
theorem slope_eq_zero {A : Angles} {C q : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (hq : |q| < Real.pi / 8) {x : Angles} (hx : ∀ i, |x i| < Real.pi / 8)
    (cx : critical A C q x) : C * Real.sin (q - ∑ j, x j) = 0 ↔ q = 0 := by
  have hp := Real.pi_pos
  constructor
  · intro h
    have hj (j : Fin 3) : x j = 0 := by
      have e := cx j
      rw [h] at e
      have b := abs_lt.mp (hx j)
      exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [b.1]) (by linarith [b.2])).mp
        ((mul_eq_zero.mp e).resolve_left (ha j).ne')
    have hs := (mul_eq_zero.mp h).resolve_left hc.ne'
    simp only [hj, Finset.sum_const_zero, sub_zero] at hs
    have b := abs_lt.mp hq
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [b.1]) (by linarith [b.2])).mp hs
  · rintro rfl
    have h : x = 0 := critical_unique ha hc.le hq hx (by simpa using hp) cx (fun i => by simp)
    simp [h]

end Branch

section Average

open MeasureTheory LeanHEP.Topics.StrongCP.Extensions.T001_111

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w h : X → ℂ}

/-- For integrable `w h` and nonzero integral of `w`, the centred and uncentred equations for
a constant `m` both hold exactly when `m` is the weighted mean. Integrability of `w` follows
from its nonzero integral. -/
theorem weighted_average_guarded (hwh : Integrable (fun x => w x * h x) μ)
    (hw : (∫ x, w x ∂μ) ≠ 0) (m : ℂ) :
    ((∫ x, w x * h x ∂μ) = (∫ x, w x * m ∂μ) ↔
      m = (∫ x, w x * h x ∂μ) / (∫ x, w x ∂μ)) ∧
    ((∫ x, w x * (h x - m) ∂μ) = 0 ↔
      m = (∫ x, w x * h x ∂μ) / (∫ x, w x ∂μ)) := by
  have hi : Integrable w μ := by
    by_contra hn
    exact hw (integral_undef hn)
  have h1 := weighted_average μ w h hw m
  exact ⟨h1, (constant_exact μ w h m hi hwh).symm.trans h1⟩

/-- If `w` is integrable with nonzero integral and `w h` is not integrable, Lean's convention
makes the centred integral zero for every `m`, while the uncentred equation holds only for
`m = 0`. Neither determines a mean of `h`. -/
theorem weighted_average_fails (hw : Integrable w μ) (hw0 : (∫ x, w x ∂μ) ≠ 0)
    (hwh : ¬ Integrable (fun x => w x * h x) μ) (m : ℂ) :
    (∫ x, w x * (h x - m) ∂μ) = 0 ∧
    ((∫ x, w x * h x ∂μ) = (∫ x, w x * m ∂μ) ↔ m = 0) := by
  constructor
  · refine integral_undef fun hn => hwh ((hn.add (hw.mul_const m)).congr ?_)
    exact Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring
  · rw [integral_undef hwh, integral_mul_const, eq_comm, mul_eq_zero, or_iff_right hw0]

instance unitFinite : IsFiniteMeasure unitCentres := by unfold unitCentres; infer_instance

theorem unit_mass : unitCentres Set.univ = 1 := by
  simp [unitCentres, Real.volume_Icc]

/-- On `[0,1]` with unit weight, `1/x` satisfies the hypotheses of `weighted_average_fails`. -/
theorem inverse_not_integrable :
    Integrable (fun _ : ℝ => (1 : ℂ)) unitCentres ∧ (∫ _x : ℝ, (1 : ℂ) ∂unitCentres) = 1 ∧
    ¬ Integrable (fun x : ℝ => (1 : ℂ) * ((x⁻¹ : ℝ) : ℂ)) unitCentres := by
  refine ⟨integrable_const _, by simp [Measure.real, unit_mass], fun h => ?_⟩
  have hr : Integrable (fun x : ℝ => x⁻¹) unitCentres := by
    simpa using h.re
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hr
  rcases intervalIntegrable_inv_iff.mp hi with h | h
  · exact zero_ne_one h
  · exact h (by simp)

end Average

section DoubleSum

open MeasureTheory LeanHEP.Topics.StrongCP.Extensions.T001_111
  LeanHEP.Topics.StrongCP.Extensions.T001_102 LeanHEP.Topics.StrongCP.Extensions.T001_92

variable {X : Type*} [MeasurableSpace X]

/-- Product-measure integral with one additive insertion, divided by the two factorials. -/
def countIntegral (μ : Measure X) (w h v g : X → ℂ) (c : ℂ) (p : ℕ × ℕ) : ℂ :=
  (∫ z, pairMarked w h v g c z
    ∂(Measure.pi (fun _ : Fin p.1 => μ)).prod (Measure.pi (fun _ : Fin p.2 => μ))) /
    ((p.1.factorial : ℂ) * p.2.factorial)

variable {μ : Measure X} [IsFiniteMeasure μ] {w h v g : X → ℂ}

theorem countIntegral_eq (hw : Integrable w μ) (hwh : Integrable (fun y => w y * h y) μ)
    (hv : Integrable v μ) (hvg : Integrable (fun y => v y * g y) μ) (c : ℂ) :
    countIntegral μ w h v g c = insertTerm (∫ y, w y ∂μ) (∫ y, v y ∂μ)
      (∫ y, w y * h y ∂μ) (∫ y, v y * g y ∂μ) c :=
  funext fun p => factorial_integral hw hwh hv hvg c p.1 p.2

/-- For a finite measure and integrable `w`, `v`, `w h` and `v g`, the sum of the integrals over
all pairs of counts. -/
theorem count_sum (hw : Integrable w μ) (hwh : Integrable (fun y => w y * h y) μ)
    (hv : Integrable v μ) (hvg : Integrable (fun y => v y * g y) μ) (c : ℂ) :
    HasSum (countIntegral μ w h v g c)
      ((c + (∫ y, w y * h y ∂μ) + ∫ y, v y * g y ∂μ) *
        Complex.exp ((∫ y, w y ∂μ) + ∫ y, v y ∂μ)) := by
  rw [countIntegral_eq hw hwh hv hvg]
  exact insert_sum _ _ _ _ _

/-- For a finite measure and integrable `w`, `v`, `w h` and `v g`, the sum of the integrals at
any fixed integer difference `d` of the counts. -/
theorem count_sector (hw : Integrable w μ) (hwh : Integrable (fun y => w y * h y) μ)
    (hv : Integrable v μ) (hvg : Integrable (fun y => v y * g y) μ) (c : ℂ) (d : ℤ) :
    HasSum (restrictD d (countIntegral μ w h v g c))
      (c * sector (∫ y, w y ∂μ) (∫ y, v y ∂μ) d +
        (∫ y, w y * h y ∂μ) * sector (∫ y, w y ∂μ) (∫ y, v y ∂μ) (d - 1) +
        (∫ y, v y * g y ∂μ) * sector (∫ y, w y ∂μ) (∫ y, v y ∂μ) (d + 1)) := by
  rw [countIntegral_eq hw hwh hv hvg]
  exact sector_insert _ _ _ _ _ d

/-- For a finite measure and integrable `w` and `v`, the integrals without insertions at fixed
difference sum to the Bessel form `sectorZ`. The values of the two one-body integrals are
inputs. -/
theorem count_partition (y V : ℂ) (α θ : ℝ) (hw : Integrable w μ) (hv : Integrable v μ)
    (ea : (∫ y, w y ∂μ) = y * V * twist α θ) (eb : (∫ y, v y ∂μ) = y * V * (twist α θ)⁻¹)
    (d : ℤ) :
    HasSum (fun k => countIntegral μ w (fun _ => 0) v (fun _ => 0) 1 (instantonPair d k))
      (T001_102.sectorZ y V α θ d) := by
  have z (u : X → ℂ) : Integrable (fun y => u y * (0 : ℂ)) μ := by simp
  rw [countIntegral_eq hw (z w) hv (z v), ea, eb]
  simpa only [mul_zero, integral_zero, insertTerm, one_mul, zero_mul, add_zero] using
    pair_bessel y V α θ d

/-- The two coefficients in the fixed-difference sum form a complete orthogonal family precisely when
the grading squares to the identity (Ai:2020ptm, CPlimits.tex L1132–1151). -/
theorem chiral_coefficients_iff {R : Type*} [Ring R] [Algebra ℂ R] (g5 : R) :
    CompleteOrthogonalIdempotents ![projL g5, projR g5] ↔ g5 * g5 = 1 := by
  constructor
  · intro h
    have hLR : projL g5 * projR g5 = 0 := h.ortho (show (0 : Fin 2) ≠ 1 by decide)
    have hz : (1 - g5) * (1 + g5) = 0 := by
      calc
        (1 - g5) * (1 + g5) = (4 : ℂ) • (projL g5 * projR g5) := by
          rw [projL, projR, smul_mul_smul_comm, smul_smul]
          norm_num
        _ = 0 := by rw [hLR, smul_zero]
    calc
      g5 * g5 = 1 - (1 - g5) * (1 + g5) := by noncomm_ring
      _ = 1 := by rw [hz, sub_zero]
  · intro hg
    apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    refine ⟨?_, by simpa [Fin.sum_univ_two] using projL_add_projR g5⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact projL_mul_projR hg
    · exact projR_mul_projL hg
    · exact (hij rfl).elim

/-- For a finite measure, the two weighted integrals at fixed count difference combine
linearly to give `sectorCorr` for any `g5`. The four integrals are prescribed and their
integrands are integrable, with nonzero volume and mass. -/
theorem count_bessel {R : Type*} [Ring R] [Algebra ℂ R] [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousSMul ℂ R] (g5 : R) (H S y : ℂ) {V : ℂ} (hV : V ≠ 0) {m : ℝ} (hm : m ≠ 0)
    (α θ : ℝ) (hw : Integrable w μ) (hwh : Integrable (fun y => w y * h y) μ)
    (hv : Integrable v μ) (hvg : Integrable (fun y => v y * g y) μ)
    (ea : (∫ y, w y ∂μ) = y * V * twist α θ) (eb : (∫ y, v y ∂μ) = y * V * (twist α θ)⁻¹)
    (eP : (∫ y, w y * h y ∂μ) =
      y * V * twist α θ * (H / V / (m * Complex.exp (Complex.I * α))))
    (eQ : (∫ y, v y * g y ∂μ) =
      y * V * (twist α θ)⁻¹ * (H / V / (m * Complex.exp (-(Complex.I * α))))) (d : ℤ) :
    HasSum (fun k => T001_102.chi g5 (countIntegral μ w (fun _ => 0) v g S (instantonPair d k))
      (countIntegral μ w h v (fun _ => 0) S (instantonPair d k)))
      (T001_102.sectorCorr g5 H S y V m α θ d) := by
  have z (u : X → ℂ) : Integrable (fun y => u y * (0 : ℂ)) μ := by simp
  have e := marked_bessel g5 H S y hV hm α θ d
  rw [countIntegral_eq hw (z w) hv hvg, countIntegral_eq hw hwh hv (z v), ea, eb, eP, eQ]
  simpa only [mul_zero, integral_zero, projections] using e

/-- For an involutive grading the two coefficients are complementary idempotents. On a
finite measure, with nonzero volume and mass and the four integrable one-body terms having
the prescribed moments, the count sum at each fixed difference gives `sectorCorr`
(Ai:2020ptm, CPlimits.tex L1132–1151). -/
theorem count_bessel_projectors {R : Type*} [Ring R] [Algebra ℂ R] [TopologicalSpace R] [ContinuousAdd R]
    [ContinuousSMul ℂ R] (g5 : R) (hg : g5 * g5 = 1) (H S y : ℂ) {V : ℂ} (hV : V ≠ 0) {m : ℝ} (hm : m ≠ 0)
    (α θ : ℝ) (hw : Integrable w μ) (hwh : Integrable (fun y => w y * h y) μ)
    (hv : Integrable v μ) (hvg : Integrable (fun y => v y * g y) μ)
    (ea : (∫ y, w y ∂μ) = y * V * twist α θ) (eb : (∫ y, v y ∂μ) = y * V * (twist α θ)⁻¹)
    (eP : (∫ y, w y * h y ∂μ) =
      y * V * twist α θ * (H / V / (m * Complex.exp (Complex.I * α))))
    (eQ : (∫ y, v y * g y ∂μ) =
      y * V * (twist α θ)⁻¹ * (H / V / (m * Complex.exp (-(Complex.I * α))))) (d : ℤ) :
    CompleteOrthogonalIdempotents ![projL g5, projR g5] ∧
    HasSum (fun k => T001_102.chi g5 (countIntegral μ w (fun _ => 0) v g S (instantonPair d k))
      (countIntegral μ w h v (fun _ => 0) S (instantonPair d k)))
      (T001_102.sectorCorr g5 H S y V m α θ d) :=
  ⟨(chiral_coefficients_iff g5).2 hg, count_bessel g5 H S y hV hm α θ hw hwh hv hvg ea eb eP eQ d⟩

/-- The comparison with `corrTerm` at each pair of counts, stated for nonzero mass and volume.
The lemma of T001-111 has no mass hypothesis, although both sides divide by `m`. -/
theorem projections_corrTerm_guarded {R : Type*} [Ring R] [Algebra ℂ R] (g5 : R) (H S y : ℂ)
    {V : ℂ} (hV : V ≠ 0) {m : ℝ} (_hm : m ≠ 0) (α θ : ℝ) (p : ℕ × ℕ) :
    projections g5 (y * V * twist α θ) (y * V * (twist α θ)⁻¹)
      (H / V / (m * Complex.exp (Complex.I * α)))
      (H / V / (m * Complex.exp (-(Complex.I * α)))) S p = corrTerm g5 H S y V m α θ p :=
  projections_corrTerm g5 H S y hV m α θ p

end DoubleSum

section Separation

open MeasureTheory Set LeanHEP.Topics.StrongCP.Extensions.T001_111

/-- For the product of Lebesgue measure on `[0,1]` with itself, the two orderings at separation
`r ≥ 0` overlap in a null set, which at `r = 0` is the diagonal. -/
theorem orderings_aedisjoint {r : ℝ} (hr : 0 ≤ r) :
    AEDisjoint (unitCentres.prod unitCentres)
      {z : ℝ × ℝ | z.1 + r ≤ z.2} {z : ℝ × ℝ | z.2 + r ≤ z.1} := by
  have hd : (unitCentres.prod unitCentres) (diagonal ℝ) = 0 := by
    rw [Measure.measure_prod_null measurableSet_diagonal]
    refine Eventually.of_forall fun x => ?_
    have e : Prod.mk x ⁻¹' diagonal ℝ = {x} := by
      ext y
      simp [eq_comm]
    change unitCentres (Prod.mk x ⁻¹' diagonal ℝ) = 0
    rw [e]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self (measure_singleton x)
  refine measure_mono_null (fun z hz => ?_) hd
  have h1 : z.1 + r ≤ z.2 := hz.1
  have h2 : z.2 + r ≤ z.1 := hz.2
  exact mem_diagonal_iff.mpr (by linarith)

/-- For unit weights on `[0,1]` the formula of `separated_pair` extends to the closed range `0 ≤ r ≤ 1`. -/
theorem separated_pair_closed {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∫ _z in {z : ℝ × ℝ | r ≤ dist z.1 z.2}, (1 : ℝ) ∂unitCentres.prod unitCentres) =
      (1 - r) ^ 2 := by
  let T := {z : ℝ × ℝ | z.1 + r ≤ z.2}
  have ht : MeasurableSet T :=
    measurableSet_le (measurable_fst.add_const r) measurable_snd
  have hu : {z : ℝ × ℝ | r ≤ dist z.1 z.2} = T ∪ (Prod.swap ⁻¹' T) := by
    ext z
    change r ≤ dist z.1 z.2 ↔ z.1 + r ≤ z.2 ∨ z.2 + r ≤ z.1
    rw [Real.dist_eq, le_abs']
    constructor <;> rintro (h | h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith
  have hswap := (Measure.measurePreserving_swap (μ := unitCentres)
    (ν := unitCentres)).setIntegral_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding (fun _ => (1 : ℝ)) T
  rw [hu, setIntegral_union₀
    (show AEDisjoint _ T (Prod.swap ⁻¹' T) from orderings_aedisjoint hr) (measurable_swap ht).nullMeasurableSet
    (integrable_const _).integrableOn (integrable_const _).integrableOn, hswap,
    upper_triangle hr hr']
  ring

/-- For unit weights on `[0,1]` and `0 ≤ r ≤ 1`, the pair correction with the factor `1/2!`. It
vanishes at `r = 0`. -/
theorem excluded_pair_closed {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ((∫ _z in {z : ℝ × ℝ | r ≤ dist z.1 z.2}, (1 : ℝ) ∂unitCentres.prod unitCentres) -
      (∫ _z, (1 : ℝ) ∂unitCentres.prod unitCentres)) / 2 = -r + r ^ 2 / 2 := by
  rw [separated_pair_closed hr hr', integral_const, smul_eq_mul, mul_one, Measure.real,
    ← univ_prod_univ, Measure.prod_prod, unit_mass]
  norm_num
  ring

/-- For unit weights on `[0,1]` the integral is one for `r ≤ 0` and zero for `r > 1`, so the
quadratic formula fails for `r < 0` and for `r > 1`. -/
theorem separated_pair_outside (r : ℝ) :
    (r ≤ 0 → (∫ _z in {z : ℝ × ℝ | r ≤ dist z.1 z.2}, (1 : ℝ)
      ∂unitCentres.prod unitCentres) = 1) ∧
    (1 < r → (∫ _z in {z : ℝ × ℝ | r ≤ dist z.1 z.2}, (1 : ℝ)
      ∂unitCentres.prod unitCentres) = 0) := by
  constructor
  · intro h
    have e : {z : ℝ × ℝ | r ≤ dist z.1 z.2} = univ :=
      eq_univ_of_forall fun z => h.trans dist_nonneg
    rw [e, setIntegral_univ, integral_const, smul_eq_mul, mul_one, Measure.real,
      ← univ_prod_univ, Measure.prod_prod, unit_mass]
    norm_num
  · intro h
    have hz : (unitCentres.prod unitCentres) {z : ℝ × ℝ | r ≤ dist z.1 z.2} = 0 := by
      unfold unitCentres
      rw [Measure.prod_restrict, Measure.restrict_apply
        (measurableSet_le measurable_const measurable_dist)]
      have e : {z : ℝ × ℝ | r ≤ dist z.1 z.2} ∩ Icc 0 1 ×ˢ Icc 0 1 = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => ?_
        obtain ⟨hd, ⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := hz
        have h3 : |z.1 - z.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have h4 : r ≤ |z.1 - z.2| := hd
        linarith
      rw [e, measure_empty]
    exact setIntegral_measure_zero _ hz

end Separation

def guarded_eq_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.guarded_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def denominator_eq_zero_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.denominator_eq_zero_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def totalized_massless_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.totalized_massless"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def guarded_tendsto_massless_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.guarded_tendsto_massless"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def strong_coupling_both_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.strong_coupling_both"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def critical_exists_unique_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.critical_exists_unique"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def branch_unique_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.branch_unique"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def critical_one_massless_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.critical_one_massless"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def two_massless_line_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.two_massless_line"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def critical_not_global_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.critical_not_global"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def theta_branch_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.theta_branch"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def slope_eq_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.slope_eq_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def guarded_massless_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.guarded_massless"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2166
    lineEnd := 2171
    latexLabel := some "etaprime:mass"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def weighted_average_guarded_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.weighted_average_guarded"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def weighted_average_fails_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.weighted_average_fails"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def inverse_not_integrable_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.inverse_not_integrable"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def orderings_aedisjoint_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.orderings_aedisjoint"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def separated_pair_closed_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.separated_pair_closed"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def excluded_pair_closed_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.excluded_pair_closed"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def separated_pair_outside_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.separated_pair_outside"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def count_sum_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.count_sum"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def count_sector_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.count_sector"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def count_bessel_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.count_bessel"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def chiral_coefficients_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.chiral_coefficients_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def count_bessel_projectors_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.count_bessel_projectors"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def projections_corrTerm_guarded_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.projections_corrTerm_guarded"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def count_partition_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_126.count_partition"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1159
    lineEnd := 1162
    latexLabel := some "Z:Delta:n"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_126
