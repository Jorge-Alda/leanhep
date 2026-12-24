import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_116
import LeanHEP.Topics.StrongCP.Extensions.T001_132
import LeanHEP.Topics.StrongCP.Extensions.T001_134

/-!
# Global minima and the small-angle expansion

We study the diagonal three-angle potential of Ai:2020ptm, CPlimits.tex L1630–1678
(EQ-29, EQ-30). The expansion of a minimizing lift depends on whether the fourth
angle is allowed to relax or the three angles are constrained to have total `q`.
The physical coefficients used below are `Aᵢ = B₀ f² mᵢ`.

For nonnegative coefficients we locate the cusps of the minimum energy on the
whole real line and compute both one-sided derivatives there. For positive
coefficients the same boundary at odd multiples of π determines uniqueness
modulo periods. We also obtain a bound on the constrained energy difference
uniform in the total angle, and compare the angle error at a critical endpoint
with the rate on the central interval.
The finite-dimensional potential is the input to these results. The singlet-mass matching in
CLAIM-04 (L2166–2171) is a separate physical input.

Signed by @arossia94 | gpt-6.2-astra | ultra.
-/

open Filter Topology Real LeanHEP
open LeanHEP.Topics.StrongCP.Extensions.T001_99 LeanHEP.Topics.StrongCP.Extensions.T001_110
open LeanHEP.Topics.StrongCP.Extensions.T001_126 LeanHEP.Topics.StrongCP.Extensions.T001_132

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_140

/-- Fraction of the total angle carried by coordinate `i` in the linear system
with positive weights `a`. -/
def linearFraction {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  (a i)⁻¹ / ∑ j, (a j)⁻¹

/-- For positive weights, angles of total `q` satisfying `|tᵢ| ≤ |q|` and sharing a weighted sine
differ from their linear values by at most `(1+n)|q|³/6`. -/
theorem common_angle_error {n : ℕ} {a t : Fin n → ℝ} {q s : ℝ} (ha : ∀ i, 0 < a i)
    (ht : ∀ i, |t i| ≤ |q|) (hs : ∀ i, a i * sin (t i) = s) (hq : ∑ i, t i = q)
    (i : Fin n) :
    |t i - linearFraction a i * q| ≤ (1 + n) * (|q|^3 / 6) := by
  let D := ∑ j, (a j)⁻¹
  have hai : (a i)⁻¹ ≤ D :=
    Finset.single_le_sum (f := fun j => (a j)⁻¹) (fun j _ => (inv_pos.mpr (ha j)).le)
      (Finset.mem_univ i)
  have hD := (inv_pos.mpr (ha i)).trans_le hai
  have hp : 0 ≤ linearFraction a i := div_nonneg (inv_pos.mpr (ha i)).le hD.le
  have hp' : linearFraction a i ≤ 1 := (div_le_one hD).mpr hai
  have he (j : Fin n) : sin (t j) = (a j)⁻¹ * s := by
    rw [← hs j, ← mul_assoc, inv_mul_cancel₀ (ha j).ne', one_mul]
  have hlin : linearFraction a i * (∑ j, sin (t j)) = sin (t i) := by
    simp only [he, ← Finset.sum_mul, linearFraction]
    change (a i)⁻¹ / D * (D * s) = _
    field_simp
  let B := |q| ^ 3 / 6
  have hb (j : Fin n) : |t j - sin (t j)| ≤ B :=
    (abs_sub_sin_le _).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ht j) 3)
      (by norm_num))
  have hsum : |∑ j, (t j - sin (t j))| ≤ n * B := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  have hid : t i - linearFraction a i * q =
      (t i - sin (t i)) - linearFraction a i * (∑ j, (t j - sin (t j))) := by
    rw [Finset.sum_sub_distrib, hq, mul_sub, hlin]; ring
  rw [hid]
  calc
    _ ≤ |t i - sin (t i)| + |linearFraction a i * ∑ j, (t j - sin (t j))| := abs_sub _ _
    _ ≤ B + n * B := by
      rw [abs_mul, abs_of_nonneg hp]
      exact add_le_add (hb i) ((mul_le_mul_of_nonneg_right hp' (abs_nonneg _)).trans (by simpa using hsum))
    _ = _ := by dsimp [B]; ring

/-- For positive weights and `|q| ≤ π/2` choose a global minimizer and a
constrained minimizer on their small-angle lifts. Each differs from its own
linearization by at most an explicit multiple of `|q|³`. -/
theorem minimizers_cubic {A : Angles} {C q : ℝ} (ha : ∀ i, 0 < A i) (hC : 0 < C)
    (hq : |q| ≤ π/2) :
    ∃ x z : Angles, Minimizer A C q x ∧ (∑ i, z i = q) ∧
      (∀ y : Angles, ∑ i, y i = q → -∑ i, A i * cos (z i) ≤ -∑ i, A i * cos (y i)) ∧
      ∀ i, |x i - linearFraction (weight A C) i.succ * q| ≤ 5 * (|q|^3/6) ∧
        |z i - linearFraction A i * q| ≤ 4 * (|q|^3/6) := by
  obtain ⟨x, hx, hr, hm⟩ := balanced_minimizer ha hC.le hq
  obtain ⟨z, s, hz, sz, hs, hopt⟩ := constrained_exists ha hq
  have hx' (j : Fin 4) : |four q x j| ≤ |q| := Fin.cases hr hx j
  refine ⟨x, z, hm, sz, hopt, fun i => ⟨?_, ?_⟩⟩
  · have hh := common_angle_error (weight_pos ha hC) hx' hm.slope (four_sum q x) i.succ
    norm_num [four] at hh
    exact hh
  · convert common_angle_error ha hz hs sz i using 1
    norm_num

/-- For positive masses and finite positive strength, the finite-strength coefficient is strictly
below the constrained EQ-30 coefficient. Their difference multiplies `q` in the small-angle
expansion. -/
theorem finite_linear_discrepancy {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hC : 0 < C)
    (i : Fin 3) :
    linearFraction A i - linearFraction (weight A C) i.succ =
      linearFraction A i / (1 + C * ∑ j, (A j)⁻¹) ∧
    0 < linearFraction A i - linearFraction (weight A C) i.succ := by
  let D := ∑ j, (A j)⁻¹
  have hD : 0 < D := Finset.sum_pos (fun i _ => inv_pos.mpr (ha i)) Finset.univ_nonempty
  have hs : ∑ j, (weight A C j)⁻¹ = C⁻¹ + D := by rw [Fin.sum_univ_succ]; rfl
  have he : linearFraction A i - linearFraction (weight A C) i.succ =
      linearFraction A i / (1 + C * D) := by
    simp only [linearFraction, hs]
    change (A i)⁻¹ / D - (A i)⁻¹ / (C⁻¹ + D) = (A i)⁻¹ / D / (1 + C * D)
    have hpos : 0 < C⁻¹ + D := by positivity
    have hpos' : 0 < 1 + C * D := by positivity
    field_simp
    ring
  exact ⟨he, he ▸ div_pos (div_pos (inv_pos.mpr (ha i)) hD) (by positivity)⟩

/-- For `k > 0` and positive masses, the constrained linear coefficient at weights `k mᵢ` is the
reduced mass in EQ-30 divided by the individual mass. -/
theorem eq30_fraction {μ : Angles} {k : ℝ} (hm : ∀ i, 0 < μ i) (hk : 0 < k) (i : Fin 3) :
    linearFraction (fun j => k * μ j) i = T001_104.reduced μ / μ i := by
  let D := ∑ j, (μ j)⁻¹
  have hD : 0 < D := Finset.sum_pos (fun j _ => inv_pos.mpr (hm j)) Finset.univ_nonempty
  have hsum : ∑ j, (k * μ j)⁻¹ = D / k := by
    simp [D, mul_inv_rev, div_eq_mul_inv, Finset.sum_mul]
  rw [linearFraction, hsum]
  simp only [T001_104.reduced, T001_104.inverseSum, one_div, mul_inv_rev]
  change ((μ i)⁻¹ * k⁻¹) / (D / k) = D⁻¹ / μ i
  field_simp [hk.ne', hD.ne', (hm i).ne']

/-- For positive masses and finite positive strength, the constrained linear
formula has a linear correction for the exact minimizing lift and a cubic
remainder for both minimizers when `|q| ≤ π/2`. -/
theorem eq30_errors {A : Angles} {C q : ℝ} (ha : ∀ i, 0 < A i) (hC : 0 < C)
    (hq : |q| ≤ π/2) :
    ∃ x z : Angles, Minimizer A C q x ∧ (∑ i, z i = q) ∧
      (∀ y : Angles, ∑ i, y i = q → -∑ i, A i * cos (z i) ≤ -∑ i, A i * cos (y i)) ∧
      ∀ i, |(x i - linearFraction A i * q) +
        (linearFraction A i / (1 + C * ∑ j, (A j)⁻¹)) * q| ≤ 5 * (|q|^3 / 6) ∧
        |z i - linearFraction A i * q| ≤ 4 * (|q|^3 / 6) := by
  obtain ⟨x, z, hx, hz, hmin, h⟩ := minimizers_cubic ha hC hq
  refine ⟨x, z, hx, hz, hmin, fun i => ⟨?_, (h i).2⟩⟩
  rw [← (finite_linear_discrepancy ha hC i).1]
  convert (h i).1 using 2
  ring

section Diff

open Set

open T001_96 T001_99 T001_110 T001_126 T001_132

/-- For nonnegative masses and strength, the minimum energy is differentiable at every angle if a
coefficient vanishes. For strictly positive coefficients the only possible cusps are the odd
multiples of π, with the exact weight criterion below. -/
theorem differentiableAt_iff {A : Angles} {C : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 ≤ C) (q : ℝ) :
    DifferentiableAt ℝ (minEnergy A C) q ↔
      (C = 0 ∨ ∃ i, A i = 0) ∨ (∃ j, weight A C j ≤ 2 * susceptibility A C) ∨
      ¬ ∃ k : ℤ, q = π + k • (2 * π) := by
  by_cases hz : C = 0 ∨ ∃ i, A i = 0
  · have e := funext (minEnergy_massless ha hc hz)
    exact ⟨fun _ => Or.inl hz, fun _ => e ▸ differentiableAt_const _⟩
  have hc' : 0 < C := lt_of_le_of_ne hc (fun e => hz (.inl e.symm))
  have ha' (i) : 0 < A i := lt_of_le_of_ne (ha i) (fun e => hz (.inr ⟨i, e.symm⟩))
  have shift (t : ℝ) (k : ℤ) :
      DifferentiableAt ℝ (minEnergy A C) (t + k • (2 * π)) ↔
        DifferentiableAt ℝ (minEnergy A C) t := by
    rw [← differentiableAt_comp_add_const, funext ((minEnergy_periodic A C).zsmul k)]
  by_cases ho : ∃ k : ℤ, q = π + k • (2 * π)
  · simp only [hz, ho, not_true_eq_false, false_or, or_false]
    obtain ⟨k, hk⟩ := ho
    rw [hk, shift, differentiableAt_pi ha' hc']
  · refine ⟨fun _ => .inr (.inr ho), fun _ => ?_⟩
    let u := toIocMod two_pi_pos (-π) q
    let k := toIocDiv two_pi_pos (-π) q
    have eq : u + k • (2 * π) = q := toIocMod_add_toIocDiv_zsmul ..
    have hu := toIocMod_mem_Ioc two_pi_pos (-π) q
    have hu' : u < π := lt_of_le_of_ne (by linarith [hu.2]) (fun e => ho ⟨k, e ▸ eq.symm⟩)
    obtain ⟨_, _, hmin⟩ := exists_minimizer A C u
    rw [← eq, shift]
    exact (deriv_inside ha' hc' (abs_lt.mpr ⟨hu.1, hu'⟩) hmin).differentiableAt


/-- The active slopes attain their minimum on a fundamental box. -/
theorem exists_least_slope (A : Angles) (C q : ℝ) :
    ∃ x ∈ box, Minimizer A C q x ∧
      ∀ y ∈ box, Minimizer A C q y → C * sin (q - ∑ i, x i) ≤ C * sin (q - ∑ i, y i) := by
  let K := box ∩ {y | potential A C q y = minEnergy A C q}
  have hK : IsCompact K := box_compact.inter_right
    (isClosed_eq (potential_continuous A C q) continuous_const)
  obtain ⟨y, hy, hm⟩ := exists_minimizer A C q
  obtain ⟨x, hx, h⟩ := hK.exists_isMinOn (f := fun z => C * sin (q - ∑ i, z i))
    ⟨y, hy, hm.energy_eq.symm⟩ (by fun_prop)
  have he : potential A C q x = minEnergy A C q := hx.2
  exact ⟨x, hx.1, fun z => he.trans_le (minEnergy_le A C q z),
    fun z hz hmz => isMinOn_iff.mp h z ⟨hz, hmz.energy_eq.symm⟩⟩

/-- The right derivative of the minimum equals the smallest slope among its active branches. -/
theorem right_derivative_of_least {A x : Angles} {C q : ℝ} (hx : Minimizer A C q x)
    (hl : ∀ y ∈ box, Minimizer A C q y → C * sin (q - ∑ i, x i) ≤ C * sin (q - ∑ i, y i)) :
    HasDerivWithinAt (minEnergy A C) (C * sin (q - ∑ i, x i)) (Ioi q) q := by
  let l := C * sin (q - ∑ i, x i)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp), Metric.tendsto_nhds]
  intro ε hε
  let K : Set Angles := box ∩ {y | C * sin (q - ∑ i, y i) ≤ l - ε / 2}
  have hK : IsCompact K := box_compact.inter_right (isClosed_le (by fun_prop) continuous_const)
  have gap : ∃ δ > 0, ∀ y ∈ K, minEnergy A C q + δ ≤ potential A C q y := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne (potential_continuous A C q).continuousOn
    have hlt : minEnergy A C q < potential A C q y := by
      refine lt_of_le_of_ne (minEnergy_le A C q y) fun e => ?_
      have hm : Minimizer A C q y := fun z => e.symm.trans_le (minEnergy_le A C q z)
      have hbad : C * sin (q - ∑ i, y i) ≤ l - ε / 2 := hy.2
      have hgood : l ≤ C * sin (q - ∑ i, y i) := hl y hy.1 hm
      linarith
    exact ⟨_, sub_pos.mpr hlt, fun z hz => by linarith [isMinOn_iff.mp hmin z hz]⟩
  obtain ⟨δ, hδ, hgap⟩ := gap
  have ht : Tendsto (fun t : ℝ => |C| * (t - q)) (𝓝[>] q) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => |C| * (t - q)) := by fun_prop
    exact (h.tendsto' q 0 (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const (show 0 < δ / 2 by positivity),
    ht.eventually_lt_const (show 0 < ε / 2 by positivity)] with t hqt hδt hεt
  have htq : 0 < t - q := sub_pos.mpr hqt
  obtain ⟨y, hyb, hy⟩ := exists_minimizer A C t
  have hclose : l - ε / 2 < C * sin (q - ∑ i, y i) := by
    by_contra! hno
    have g := hgap y ⟨hyb, hno⟩
    have b₁ := abs_le.mp (potential_lipschitz A C q (t - q) y)
    have b₂ := abs_le.mp (minEnergy_lipschitz A C q (t - q))
    rw [add_sub_cancel, abs_of_pos htq] at b₁ b₂
    rw [hy.energy_eq] at b₂
    linarith [b₁.1, b₂.2]
  have ax := abs_le.mp (potential_shift A C q (t - q) x)
  have ay := abs_le.mp (potential_shift A C q (t - q) y)
  rw [add_sub_cancel] at ax ay
  have hquad : |C| * (t - q)^2 < ε / 2 * (t - q) := by
    rw [sq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hεt htq
  have hlower := mul_lt_mul_of_pos_right hclose htq
  rw [Real.dist_eq, slope_def_field, abs_lt]
  change -ε < (minEnergy A C t - minEnergy A C q) / (t - q) - l ∧
    (minEnergy A C t - minEnergy A C q) / (t - q) - l < ε
  rw [lt_sub_iff_add_lt, lt_div_iff₀ htq, sub_lt_iff_lt_add, div_lt_iff₀ htq,
    hy.energy_eq, hx.energy_eq]
  dsimp [l] at *
  constructor <;> nlinarith [ax.2, ay.1, hx y, hy x]


/-- At a point of non-differentiability for nonnegative masses and strength, the right derivative is
the strictly negative least slope among the minimizing branches. The left derivative has the
opposite sign. -/
theorem cusp_derivatives {A : Angles} {C q : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 ≤ C)
    (hn : ¬ DifferentiableAt ℝ (minEnergy A C) q) :
    ∃ x ∈ box, Minimizer A C q x ∧
      (∀ y ∈ box, Minimizer A C q y → C * sin (q - ∑ i, x i) ≤ C * sin (q - ∑ i, y i)) ∧
      C * sin (q - ∑ i, x i) < 0 ∧
      HasDerivWithinAt (minEnergy A C) (-(C * sin (q - ∑ i, x i))) (Iic q) q ∧
      HasDerivWithinAt (minEnergy A C) (C * sin (q - ∑ i, x i)) (Ici q) q := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, q = π + k • (2 * π) := by
    by_contra ho
    exact hn ((differentiableAt_iff ha hc q).mpr (.inr (.inr ho)))
  have hsinq : sin q = 0 := by rw [hk, zsmul_eq_mul, sin_add_int_mul_two_pi, sin_pi]
  have reflE : (minEnergy A C) ∘ (fun t => 2 * q - t) = minEnergy A C := by
    funext t
    change minEnergy A C (2 * q - t) = minEnergy A C t
    have e : 2 * q - t = -t + (2 * k + 1) • (2 * π) := by
      rw [hk, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    rw [e, (minEnergy_periodic A C).zsmul, minEnergy_even]
  obtain ⟨x, hxb, hx, hleast⟩ := exists_least_slope A C q
  let l := C * sin (q - ∑ i, x i)
  have hr : HasDerivWithinAt (minEnergy A C) l (Ici q) q :=
    (right_derivative_of_least hx hleast).Ici_of_Ioi
  have hd : HasDerivWithinAt (fun t => 2 * q - t) (-1) (Iic q) q :=
    ((hasDerivAt_id' q).const_sub (2*q)).hasDerivWithinAt
  have hmap : MapsTo (fun t => 2 * q - t) (Iic q) (Ici q) := fun t (ht : t ≤ q) => by
    change q ≤ 2 * q - t
    linarith
  have hleft := hr.comp_of_eq q hd hmap (by ring)
  rw [reflE, mul_neg_one] at hleft
  refine ⟨x, hxb, hx, hleast, ?_, hleft, hr⟩
  have e (z : Angles) : potential A C q (-z) = potential A C q z := by
    simp [potential, Finset.sum_neg_distrib, cos_add, cos_sub, hsinq]
  have hneg : Minimizer A C q (-x) := fun z => (e x).trans_le (hx z)
  have hbox : -x ∈ box := fun i hi => by
    have h := hxb i hi
    exact ⟨by simpa using neg_le_neg h.2, by simpa using neg_le_neg h.1⟩
  have hle := hleast (-x) hbox hneg
  have he : C * sin (q - ∑ i, (-x) i) = -l := by
    simp [l, Finset.sum_neg_distrib, sin_add, sin_sub, hsinq]
  rw [he] at hle
  change l < 0
  refine lt_of_le_of_ne (by change l ≤ -l at hle; linarith) fun hzero => ?_
  rw [hzero, neg_zero] at hleft
  rw [hzero] at hr
  have hfull := hleft.union hr
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at hfull
  exact hn hfull.differentiableAt

end Diff

section Unique

open LeanHEP.Topics.StrongCP

/-- Coordinatewise equality in the three-dimensional torus. -/
def SamePhases (x y : Angles) : Prop := ∀ i, ∃ k : ℤ, x i = y i + k * (2 * π)

/-- All global minimizers at this total angle represent the same point on the torus. -/
def UniquePhases (A : Angles) (C q : ℝ) : Prop :=
  ∀ x y, Minimizer A C q x → Minimizer A C q y → SamePhases x y

theorem phase_period_iff {x y : ℝ} :
    (∃ k : ℤ, x = y + k * (2 * π)) ↔ cos x = cos y ∧ sin x = sin y := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨cos_add_int_mul_two_pi _ _, sin_add_int_mul_two_pi _ _⟩
  · rintro ⟨hc, hs⟩
    have h : cos (x - y) = 1 := by
      rw [cos_sub, hc, hs]
      nlinarith [sin_sq_add_cos_sq y]
    obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp h
    exact ⟨k, by linarith⟩

/-- Below total angle π, the coordinatewise sines distinguish points in the nonnegative simplex. -/
theorem simplex_sin_injective {ι : Type*} [Fintype ι] {q : ℝ} {t u : ι → ℝ}
    (hq : q < π) (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, 0 ≤ u i)
    (st : ∑ i, t i = q) (su : ∑ i, u i = q) (hs : ∀ i, sin (t i) = sin (u i)) : t = u := by
  classical
  have bound {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (sv : ∑ i, v i = q) (i : ι) : v i ≤ q :=
    sv ▸ Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
  have supplement (i : ι) (hne : t i ≠ u i) : t i + u i = π := by
    have htπ := (bound ht st i).trans hq.le
    have huπ := (bound hu su i).trans hq.le
    have he : cos (t i) ^ 2 = cos (u i) ^ 2 := by
      have h := sin_sq_add_cos_sq (t i)
      rw [hs] at h
      linarith [sin_sq_add_cos_sq (u i)]
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h | h
    · exact (hne (injOn_cos ⟨ht i, htπ⟩ ⟨hu i, huπ⟩ h)).elim
    · rw [← cos_pi_sub] at h
      have heq : t i = π - u i := injOn_cos ⟨ht i, htπ⟩ ⟨by linarith, by linarith [hu i]⟩ h
      linarith
  have pairBound {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (sv : ∑ i, v i = q) {i j : ι}
      (hij : i ≠ j) : v i + v j ≤ q := by
    rw [← sv, ← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hv k
  funext i
  by_contra hi
  have hother (j : ι) (hj : j ≠ i) : t j = u j := by
    by_contra hj'
    linarith [supplement i hi, supplement j hj', pairBound ht st hj, pairBound hu su hj]
  have hsum : ∑ j ∈ Finset.univ.erase i, t j = ∑ j ∈ Finset.univ.erase i, u j :=
    Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at st su
  exact hi (by linarith)

theorem uniquePhases_inside {A : Angles} {C q : ℝ}
    (ha : ∀ i, 0 < A i) (hc : 0 < C) (h0 : 0 < q) (h1 : q < π) : UniquePhases A C q := by
  intro x y hx hy
  obtain ⟨t, ht, st, tx, sx⟩ := hx.unfold ha hc h0 h1
  obtain ⟨u, hu, su, ty, sy⟩ := hy.unfold ha hc h0 h1
  have hsl := slope_unique ha hc h0 h1 hx hy
  have he : t = u := simplex_sin_injective h1 ht hu st su fun i => by
    rw [← sx, ← sy]
    exact mul_left_cancel₀ (weight_pos ha hc i).ne' ((hx.slope i).trans (hsl.trans (hy.slope i).symm))
  subst u
  intro i
  exact phase_period_iff.mpr ⟨(tx i.succ).trans (ty i.succ).symm,
    (sx i.succ).trans (sy i.succ).symm⟩

theorem differentiable_of_uniquePhases {A : Angles} {C q : ℝ} (h : UniquePhases A C q) :
    DifferentiableAt ℝ (minEnergy A C) q := by
  obtain ⟨x, _, hx⟩ := exists_minimizer A C q
  refine HasDerivAt.differentiableAt ((hasDerivAt_iff A C q (A 0 * sin (x 0))).mpr fun y hy => ?_)
  rw [← hy.critical 0, (phase_period_iff.mp (h y x hy hx 0)).2]

theorem collapsed_periods {A : Angles} {C : ℝ} {j : Fin 4} (ha : ∀ i, 0 < A i)
    (hc : 0 < C) (hj : weight A C j ≤ 2 * susceptibility A C)
    {x : Angles} (hx : Minimizer A C π x) (i : Fin 4) (hi : i ≠ j) :
    ∃ k : ℤ, four π x i = k * (2 * π) := by
  have h1 : ∑ i, (Pi.single j π : Fin 4 → ℝ) i = π := by simp
  have h2 := hx.cost_le h1
  have h3 : ∑ i, weight A C i * (1 - cos ((Pi.single j π : Fin 4 → ℝ) i)) = 2 * weight A C j := by
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, cos_pi]
      ring
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, cos_zero, sub_self, mul_zero]
    · simp
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp
    (collapsed (weight_pos ha hc) ((threshold ha hc j).mp hj) (four_sum π x) (h2.trans_eq h3) i hi)
  exact ⟨k, by linarith⟩

theorem uniquePhases_pi {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    UniquePhases A C π ↔ ∃ j, weight A C j ≤ 2 * susceptibility A C := by
  constructor
  · exact fun h => (differentiableAt_pi ha hc).mp (differentiable_of_uniquePhases h)
  · rintro ⟨j, hj⟩ x y hx hy
    let s := Finset.univ.erase j
    have other (i : Fin 4) (hi : i ≠ j) : ∃ k : ℤ, four π x i - four π y i = k * (2 * π) := by
      obtain ⟨a, ha'⟩ := collapsed_periods ha hc hj hx i hi
      obtain ⟨b, hb'⟩ := collapsed_periods ha hc hj hy i hi
      exact ⟨a-b, by rw [ha', hb', Int.cast_sub]; ring⟩
    have all (i : Fin 4) : ∃ k : ℤ, four π x i - four π y i = k * (2 * π) := by
      by_cases hi : i = j
      · subst i
        let n : Fin 4 → ℤ := fun l => if hl : l ≠ j then (other l hl).choose else 0
        have hn (l : Fin 4) (hl : l ∈ s) : four π x l - four π y l = n l * (2 * π) := by
          have hlj := Finset.ne_of_mem_erase hl
          simpa [n, hlj] using (other l hlj).choose_spec
        have hs : ∑ l ∈ s, (four π x l - four π y l) = ((∑ l ∈ s, n l : ℤ) : ℝ) * (2 * π) := by
          rw [Int.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl hn
        have hxy : ∑ l, (four π x l - four π y l) = 0 := by
          rw [Finset.sum_sub_distrib, four_sum, four_sum, sub_self]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hxy
        refine ⟨-∑ l ∈ s, n l, ?_⟩
        rw [Int.cast_neg, neg_mul, ← hs]
        linarith
      · exact other i hi
    intro i
    obtain ⟨k, hk⟩ := all i.succ
    exact ⟨k, by change x i - y i = _ at hk; linarith⟩


theorem uniquePhases_zero {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) :
    UniquePhases A C 0 := by
  have zero {x : Angles} (hx : Minimizer A C 0 x) (i : Fin 3) : cos (x i) = 1 := by
    have hl := hx.cost_le (y := fun _ => 0) (by simp)
    simp only [cos_zero, sub_self, mul_zero, Finset.sum_const_zero] at hl
    have hb := Finset.single_le_sum (f := fun j => weight A C j * (1 - cos (four 0 x j)))
      (fun j _ => mul_nonneg (weight_pos ha hc j).le (sub_nonneg.mpr (cos_le_one _)))
      (Finset.mem_univ i.succ)
    change A i * (1 - cos (x i)) ≤ _ at hb
    have hprod := nonpos_of_mul_nonpos_right (hb.trans hl) (ha i)
    linarith [cos_le_one (x i)]
  intro x y hx hy i
  have hcx := zero hx i
  have hcy := zero hy i
  exact phase_period_iff.mpr ⟨hcx.trans hcy.symm,
    (sin_eq_zero_iff_cos_eq.mpr (Or.inl hcx)).trans (sin_eq_zero_iff_cos_eq.mpr (Or.inl hcy)).symm⟩

theorem uniquePhases_shift (A : Angles) (C q : ℝ) (k : ℤ) :
    UniquePhases A C (q + k * (2 * π)) ↔ UniquePhases A C q := by
  have h (x : Angles) : potential A C (q + k * (2 * π)) x = potential A C q x := by
    unfold potential
    rw [show q + k * (2 * π) - ∑ i, x i = q - ∑ i, x i + k * (2 * π) by ring,
      cos_add_int_mul_two_pi]
  simp only [UniquePhases, Minimizer, h]

theorem uniquePhases_neg (A : Angles) (C q : ℝ) :
    UniquePhases A C (-q) ↔ UniquePhases A C q := by
  have back (q : ℝ) (h : UniquePhases A C (-q)) : UniquePhases A C q := by
    intro x y hx hy i
    obtain ⟨k, hk⟩ := h (-x) (-y) hx.neg hy.neg i
    refine ⟨-k, ?_⟩
    rw [Pi.neg_apply, Pi.neg_apply] at hk
    rw [Int.cast_neg, neg_mul]
    linarith
  exact ⟨back q, fun h => back (-q) (by simpa using h)⟩

/-- For positive weights, all total angles have a unique minimizing torus point when
some weight is at most twice the susceptibility. Otherwise only the odd multiples of π
have distinct minimizing torus points. -/
theorem uniquePhases_iff {A : Angles} {C : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C) (q : ℝ) :
    UniquePhases A C q ↔ cos q ≠ -1 ∨ ∃ j, weight A C j ≤ 2 * susceptibility A C := by
  apply T001_134.angle_cases (fun q => UniquePhases A C q ↔ cos q ≠ -1 ∨
    ∃ j, weight A C j ≤ 2 * susceptibility A C) _ _ _ q
  · intro s k h
    simpa only [uniquePhases_shift, cos_add_int_mul_two_pi] using h
  · intro s h
    simpa only [uniquePhases_neg, cos_neg] using h
  · intro s hs hp
    rcases hp.eq_or_lt with rfl | hsπ
    · simpa only [cos_pi, ne_self_iff_false, false_or] using uniquePhases_pi ha hc
    · have hcos : cos s ≠ -1 := by
        have h := cos_lt_cos_of_nonneg_of_le_pi hs le_rfl hsπ
        rw [cos_pi] at h
        exact h.ne'
      rcases hs.eq_or_lt with rfl | hpos
      · exact iff_of_true (uniquePhases_zero ha hc) (Or.inl hcos)
      · exact iff_of_true (uniquePhases_inside ha hc hpos hsπ) (Or.inl hcos)


open ChiralVacuumClassification

/-- A minimizer of the three mass terms at fixed real sum. -/
def ConstrainedMinimizer (A : Angles) (q : ℝ) (x : Angles) : Prop :=
  (∑ i, x i = q) ∧ ∀ y : Angles, ∑ i, y i = q →
    -∑ i, A i * cos (x i) ≤ -∑ i, A i * cos (y i)

def triple (q u v : ℝ) : Angles := ![u, v, q-u-v]

theorem triple_sum (q u v : ℝ) : ∑ i, triple q u v i = q := by
  simp [triple, Fin.sum_univ_three]

theorem eq_triple {q : ℝ} {x : Angles} (h : ∑ i, x i = q) :
    x = triple q (x 0) (x 1) := by
  rw [Fin.sum_univ_three] at h
  funext i
  fin_cases i <;> simp [triple]
  linarith

theorem triple_mass (A : Angles) (q u v : ℝ) :
    -∑ i, A i * cos (triple q u v i) = reducedPotential (A 0) (A 1) (A 2) q u v := by
  simp [Fin.sum_univ_three, triple, reducedPotential]
  ring

theorem constrained_iff_reduced (A : Angles) (q u v : ℝ) :
    ConstrainedMinimizer A q (triple q u v) ↔
      IsGlobalMinimizer (reducedPotential (A 0) (A 1) (A 2) q) u v := by
  constructor
  · intro h a b
    simpa only [triple_mass] using h.2 _ (triple_sum q a b)
  · intro h
    refine ⟨triple_sum q u v, fun x hx => ?_⟩
    conv_rhs => rw [eq_triple hx]
    simpa only [triple_mass] using (h (x 0) (x 1))

theorem triple_same {q u v x y : ℝ} :
    SamePhases (triple q u v) (triple q x y) ↔ T001_134.Same u v x y := by
  constructor
  · intro h
    obtain ⟨cu, su⟩ := phase_period_iff.mp (h 0)
    obtain ⟨cv, sv⟩ := phase_period_iff.mp (h 1)
    exact ⟨cu, su, cv, sv⟩
  · rintro ⟨cu, su, cv, sv⟩
    obtain ⟨k, hk⟩ := phase_period_iff.mpr ⟨cu, su⟩
    obtain ⟨l, hl⟩ := phase_period_iff.mpr ⟨cv, sv⟩
    intro i
    fin_cases i
    · exact ⟨k, hk⟩
    · exact ⟨l, hl⟩
    · refine ⟨-(k+l), ?_⟩
      change q-u-v = q-x-y + _ * (2 * π)
      push_cast
      rw [hk, hl]
      ring

/-- For positive masses the constrained minimizing torus point fails to be unique exactly at odd
multiples of π with strict triangle inequalities for the three reciprocal coefficients. -/
theorem constrained_unique_iff {A : Angles} (ha : ∀ i, 0 < A i) (q : ℝ) :
    (∀ x y, ConstrainedMinimizer A q x → ConstrainedMinimizer A q y → SamePhases x y) ↔
    ¬ (cos q = -1 ∧ |A 0 - A 1| < A 0 * A 1 / A 2 ∧ A 0 * A 1 / A 2 < A 0 + A 1) := by
  rw [← T001_134.unique_iff (ha 0) (ha 1) (ha 2) q]
  constructor
  · intro h u v x y huv hxy
    exact triple_same.mp (h _ _ ((constrained_iff_reduced _ _ _ _).mpr huv)
      ((constrained_iff_reduced _ _ _ _).mpr hxy))
  · intro h x y hx hy
    have ex := eq_triple hx.1
    have ey := eq_triple hy.1
    have hx' := (constrained_iff_reduced A q (x 0) (x 1)).mp (ex ▸ hx)
    have hy' := (constrained_iff_reduced A q (y 0) (y 1)).mp (ey ▸ hy)
    exact ex ▸ ey ▸ triple_same.mpr (h _ _ _ _ hx' hy')

end Unique

section Zero

theorem cos_one_iff_angle_zero (x : ℝ) : cos x = 1 ↔ (x : Angle) = 0 := by
  rw [cos_eq_one_iff, Angle.coe_eq_zero_iff]
  simp [zsmul_eq_mul]

/-- At positive strength with nonnegative masses, if any mass vanishes the
positive-mass angles are zero modulo `2π` and the sum of all angles equals `q`
modulo `2π`. Conversely these conditions suffice for a global minimum. -/
theorem massless_phases {A : Angles} {C q : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 < C)
    (hz : ∃ i, A i = 0) (x : Angles) :
    Minimizer A C q x ↔ (∀ i, 0 < A i → (x i : Angle) = 0) ∧
      (∑ i, (x i : Angle)) = (q : Angle) := by
  have he := minEnergy_massless ha hc.le (Or.inr hz) q
  have hsum : ((∑ i, x i : ℝ) : Angle) = ∑ i, (x i : Angle) := map_sum Angle.coeHom _ _
  have hid : Minimizer A C q x ↔
      ∀ j, weight A C j = 0 ∨ cos (four q x j) = 1 := by
    have hcost := cost_eq A C q x
    have hn (j : Fin 4) : 0 ≤ weight A C j * (1 - cos (four q x j)) :=
      mul_nonneg (weight_nonneg ha hc.le j) (sub_nonneg.mpr (cos_le_one _))
    constructor
    · intro hx
      have hh := hx.energy_eq
      have hzero : ∑ j, weight A C j * (1 - cos (four q x j)) = 0 := by linarith
      intro j
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn j).mp hzero j (Finset.mem_univ _)
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · intro h
      have hzero : ∑ j, weight A C j * (1 - cos (four q x j)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rcases h j with hj | hj <;> simp [hj]
      have hp : potential A C q x = minEnergy A C q := by linarith
      exact fun y => hp.trans_le (minEnergy_le A C q y)
  rw [hid]
  have hr : cos (q - ∑ i, x i) = 1 ↔ (∑ i, (x i : Angle)) = (q : Angle) := by
    rw [cos_one_iff_angle_zero, Angle.coe_sub, hsum, sub_eq_zero, eq_comm]
  constructor
  · intro h
    exact ⟨fun i hi => (cos_one_iff_angle_zero _).mp ((h i.succ).resolve_left hi.ne'),
      hr.mp ((h 0).resolve_left hc.ne')⟩
  · rintro ⟨h,hs⟩ j
    refine Fin.cases (Or.inr (hr.mpr hs)) (fun i => ?_) j
    rcases (ha i).eq_or_lt with hz | hp
    · exact Or.inl hz.symm
    · exact Or.inr ((cos_one_iff_angle_zero _).mpr (h i hp))

/-- For nonnegative masses and positive strength, if any mass vanishes all minimizers agree modulo
periods exactly when only one mass vanishes. -/
theorem massless_unique_iff {A : Angles} {C q : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 < C)
    (hz : ∃ i, A i = 0) :
    (∀ x y, Minimizer A C q x → Minimizer A C q y → ∀ i, (x i : Angle) = y i) ↔
      ∃! i, A i = 0 := by
  obtain ⟨j,hj⟩ := hz
  have crit := massless_phases (q := q) ha hc ⟨j,hj⟩
  constructor
  · intro h
    refine ⟨j,hj,fun i hi => ?_⟩
    by_contra hij
    let x : Angles := Pi.single j q
    let y : Angles := Pi.single j (q-π) + Pi.single i π
    have X : Minimizer A C q x := by
      apply (crit x).mpr
      constructor
      · intro t ht
        have hne : t ≠ j := by rintro rfl; linarith
        simp [x, Pi.single_eq_of_ne hne]
      · have : (∑ t, (x t : Angle)) = ((∑ t, x t : ℝ) : Angle) := (map_sum Angle.coeHom _ _).symm
        rw [this]; simp [x]
    have Y : Minimizer A C q y := by
      apply (crit y).mpr
      constructor
      · intro t ht
        have hne : t ≠ j := by rintro rfl; linarith
        have hne' : t ≠ i := by rintro rfl; linarith
        simp [y, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne']
      · have : (∑ t, (y t : Angle)) = ((∑ t, y t : ℝ) : Angle) := (map_sum Angle.coeHom _ _).symm
        rw [this]; simp [y, Finset.sum_add_distrib]
    apply Angle.pi_ne_zero
    simpa [x,y,Pi.single_eq_of_ne hij] using (h x y X Y i).symm
  · rintro ⟨i,hi,hu⟩ x y hx hy j
    have val {w : Angles} (hw : Minimizer A C q w) (t : Fin 3) (ht : t ≠ i) : (w t : Angle) = 0 :=
      ((crit w).mp hw).1 t (lt_of_le_of_ne (ha t) (fun ez => ht (hu t ez.symm)))
    by_cases hji : j = i
    · subst j
      have at_i {w : Angles} (hw : Minimizer A C q w) : (w i : Angle) = q := by
        have hh := ((crit w).mp hw).2
        rwa [Finset.sum_eq_single i (fun t _ ht => val hw t ht)
          (fun h => (h (Finset.mem_univ i)).elim)] at hh
      exact (at_i hx).trans (at_i hy).symm
    · rw [val hx j hji, val hy j hji]

theorem phase_angle_iff {x y : ℝ} :
    (∃ k : ℤ, x = y + k * (2 * π)) ↔ (x : Angle) = y := by
  rw [Angle.angle_eq_iff_two_pi_dvd_sub]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

theorem uniquePhases_massless {A : Angles} {C : ℝ} (ha : ∀ i, 0 ≤ A i)
    (hc : 0 < C) (hz : ∃ i, A i = 0) (q : ℝ) :
    UniquePhases A C q ↔ ∃! i, A i = 0 := by
  simpa only [UniquePhases, SamePhases, phase_angle_iff] using
    (massless_unique_iff (q := q) ha hc hz)

/-- For nonnegative masses at zero strength each positive-mass phase is fixed at zero modulo
periods. The phases at zero masses can be chosen independently. -/
theorem zero_strength_phases {A : Angles} (ha : ∀ i, 0 ≤ A i) (q : ℝ) (x : Angles) :
    Minimizer A 0 q x ↔ ∀ i, 0 < A i → (x i : Angle) = 0 := by
  have E := minEnergy_massless ha le_rfl (Or.inl rfl) q
  simp only [sub_zero] at E
  have expand : potential A 0 q x + ∑ i, A i = ∑ i, A i * (1 - cos (x i)) := by
    simp [potential, mul_sub, Finset.sum_sub_distrib]; ring
  have hn (i : Fin 3) : 0 ≤ A i * (1 - cos (x i)) :=
    mul_nonneg (ha i) (sub_nonneg.mpr (cos_le_one _))
  constructor
  · intro hm i hi
    have ee := hm.energy_eq
    have hs : ∑ i, A i * (1 - cos (x i)) = 0 := by linarith
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn j).mp hs i (Finset.mem_univ _)
    apply (cos_one_iff_angle_zero _).mp
    linarith [(mul_eq_zero.mp h).resolve_left hi.ne']
  · intro h
    have hs : ∑ i, A i * (1 - cos (x i)) = 0 := Finset.sum_eq_zero fun i _ => by
      rcases (ha i).eq_or_lt with he | hp
      · rw [← he, zero_mul]
      · simp [(cos_one_iff_angle_zero _).mpr (h i hp)]
    exact fun y => (by linarith : potential A 0 q x = minEnergy A 0 q).trans_le
      (minEnergy_le A 0 q y)

end Zero

section Physical

/-- Write `Aᵢ = k mᵢ`, where the physical normalization is `k = B₀ f²`.
For positive masses, `k` and `C`, these are the two branches of the
differentiability condition at `π`. -/
theorem mass_boundary {μ : Angles} {k C : ℝ} (hm : ∀ i, 0 < μ i) (hk : 0 < k) (hc : 0 < C) :
    DifferentiableAt ℝ (minEnergy (fun i => k * μ i) C) π ↔
      C * (∑ i, (μ i)⁻¹) ≤ k ∨ ∃ i, k ≤ C * (2 * (μ i)⁻¹ - ∑ j, (μ j)⁻¹) := by
  let A (i : Fin 3) := k * μ i
  let D := ∑ i, (μ i)⁻¹
  have ha (i : Fin 3) : 0 < A i := mul_pos hk (hm i)
  have he : ∑ i, (weight A C i)⁻¹ = C⁻¹ + D / k := by
    rw [Fin.sum_univ_succ]
    simp only [weight, Fin.cons_zero, Fin.cons_succ, A, mul_inv_rev, D, div_eq_mul_inv, Finset.sum_mul]
  have hD : 0 < C⁻¹ + D / k :=
    he ▸ Finset.sum_pos (fun i _ => inv_pos.mpr (weight_pos ha hc i)) Finset.univ_nonempty
  have iff' (w : ℝ) (hw : 0 < w) : w ≤ 2 * susceptibility A C ↔ C⁻¹ + D / k ≤ 2/w := by
    rw [susceptibility_weight ha hc, he, ← div_eq_mul_inv, le_div_iff₀ hD, le_div_iff₀ hw, mul_comm]
  have h0 : C⁻¹ + D/k ≤ 2/C ↔ C*D ≤ k := by
    field_simp
    constructor <;> intro h <;> linarith
  have hi (i : Fin 3) : C⁻¹ + D/k ≤ 2/(k * μ i) ↔ k ≤ C * (2 * (μ i)⁻¹ - D) := by
    have e : 2 / (k * μ i) = (2 * (μ i)⁻¹) / k := by ring
    rw [e, le_div_iff₀ hk]
    have h : (C⁻¹ + D / k) * k = k / C + D := by field_simp
    rw [h, ← le_sub_iff_add_le, div_le_iff₀ hc, mul_comm]
  rw [differentiableAt_pi ha hc]
  constructor
  · rintro ⟨j, hj⟩
    have h := (iff' _ (weight_pos ha hc j)).mp hj
    revert h
    refine Fin.cases ?_ (fun i hi' => Or.inr ⟨i, (hi i).mp hi'⟩) j
    exact fun h => Or.inl (h0.mp h)
  · rintro (h | ⟨i,h⟩)
    · exact ⟨0, (iff' _ hc).mpr (h0.mpr h)⟩
    · exact ⟨i.succ, (iff' _ (ha i)).mpr ((hi i).mpr h)⟩

/-- For `mᵤ = m_d = m > 0`, `mₛ = s > 0`, `k = B₀ f² > 0` and `C > 0`,
the lower branch is possible only when the strange mass is below `m/2`. -/
theorem isospin_boundary {m s k C : ℝ} (hm : 0 < m) (hs : 0 < s) (hk : 0 < k) (hc : 0 < C) :
    DifferentiableAt ℝ (minEnergy (fun i => k * (![m,m,s] : Angles) i) C) π ↔
      C * (2/m + 1/s) ≤ k ∨ k ≤ C * (1/s - 2/m) := by
  have hpos (i : Fin 3) : 0 < (![m,m,s] : Angles) i := by fin_cases i <;> assumption
  rw [mass_boundary hpos hk hc, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_one]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.succ_zero_eq_one, div_eq_mul_inv, one_mul]
  change (C * (m⁻¹ + m⁻¹ + s⁻¹) ≤ k ∨ k ≤ C * (2*m⁻¹ - (m⁻¹ + m⁻¹ + s⁻¹)) ∨
    k ≤ C * (2*m⁻¹ - (m⁻¹ + m⁻¹ + s⁻¹)) ∨ k ≤ C * (2*s⁻¹ - (m⁻¹ + m⁻¹ + s⁻¹))) ↔ _
  have hneg : C * (2 * m⁻¹ - (m⁻¹ + m⁻¹ + s⁻¹)) < 0 := by
    nlinarith [mul_pos hc (inv_pos.mpr hs)]
  constructor <;> rintro (h | h)
  · left; linarith only [h]
  · right
    rcases h with h | h | h
    · linarith
    · linarith
    · linarith only [h]
  · left; linarith only [h]
  · right; right; right; linarith only [h]

end Physical

section Strong

open LeanHEP.Topics.StrongCP.Extensions.T001_96 LeanHEP.Topics.StrongCP.Extensions.T001_99
  LeanHEP.Topics.StrongCP.Extensions.T001_110 LeanHEP.Topics.StrongCP.Extensions.T001_126
  LeanHEP.Topics.StrongCP.Extensions.T001_132

/-- For positive masses and strength and `|q| ≤ π/2`, take a stationary lift with all angles and its
residual bounded by `|q|` in absolute value. Its distance in each coordinate to a lift of total `q`
sharing a weighted sine and obeying the same angle bound is at most `π Aⱼ |q|/(2C)` for each `j`. -/
theorem strong_rate_half {A x z : Angles} {C q s : ℝ} (ha : ∀ i, 0 < A i) (hc : 0 < C)
    (hq : |q| ≤ π / 2) (hx : ∀ i, |x i| ≤ |q|) (hr : |q - ∑ i, x i| ≤ |q|)
    (cx : critical A C q x) (hz : ∀ i, |z i| ≤ |q|) (sz : ∑ i, z i = q)
    (hs : ∀ i, A i * sin (z i) = s) (i j : Fin 3) :
    |x i - z i| ≤ π / 2 * (A j * |q|) / C := by
  have box' {u : Angles} (hu : ∀ i, |u i| ≤ |q|) (i : Fin 3) :
      u i ∈ Set.Icc (-(π / 2)) (π / 2) := abs_le.mp ((hu i).trans hq)
  have h := balanced_lipschitz ha (box' hx) (box' hz) cx hs i
  rw [sz, abs_sub_comm (∑ i, x i)] at h
  set r := q - ∑ i, x i
  have h₂ : 2 / π * |r| ≤ |sin r| := mul_abs_le_abs_sin (hr.trans hq)
  have h₃ : C * |sin r| ≤ A j * |q| := by
    rw [← abs_of_pos hc, ← abs_mul, ← cx j, abs_mul, abs_of_pos (ha j)]
    exact mul_le_mul_of_nonneg_left (abs_sin_le_abs.trans (hx j)) (ha j).le
  apply h.trans
  rw [le_div_iff₀ hc]
  calc
    |r| * C = π / 2 * (C * (2 / π * |r|)) := by field_simp
    _ ≤ π / 2 * (C * |sin r|) := by gcongr
    _ ≤ _ := by gcongr

/-- For fixed positive masses as `C → ∞`, the chosen constrained minima attract every minimizing
lift with all three angles and the residual bounded by `|q|` in absolute value, uniformly on `|q| ≤
π/2`. -/
theorem strong_uniform_half {A : Angles} (ha : ∀ i, 0 < A i) :
    ∃ z : ℝ → Angles, (∀ q, |q| ≤ π / 2 → ∑ i, z q i = q ∧
      ∀ y : Angles, ∑ i, y i = q → -∑ i, A i * cos (z q i) ≤ -∑ i, A i * cos (y i)) ∧
    ∀ ε > 0, ∀ᶠ C in atTop, ∀ q, |q| ≤ π / 2 → ∀ x : Angles, (∀ i, |x i| ≤ |q|) →
      |q - ∑ i, x i| ≤ |q| → Minimizer A C q x → ∀ i, |x i - z q i| < ε := by
  have h (q : ℝ) : ∃ z : Angles, |q| ≤ π / 2 → ∃ s : ℝ, (∀ i, |z i| ≤ |q|) ∧ ∑ i, z i = q ∧
      (∀ i, A i * sin (z i) = s) ∧
      ∀ y : Angles, ∑ i, y i = q → -∑ i, A i * cos (z i) ≤ -∑ i, A i * cos (y i) := by
    by_cases hq : |q| ≤ π / 2
    · obtain ⟨z, s, h⟩ := constrained_exists ha hq
      exact ⟨z, fun _ => ⟨s, h⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose z hz using h
  refine ⟨z, fun q hq => ?_, fun ε hε => ?_⟩
  · obtain ⟨s, -, h₂, -, h₄⟩ := hz q hq
    exact ⟨h₂, h₄⟩
  · have ht : Tendsto (fun C : ℝ => π / 2 * (A 0 * (π / 2)) / C) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [ht.eventually_lt_const hε, eventually_gt_atTop 0] with C hlt hc q hq x hx hr hm i
    obtain ⟨s, hb, hsum, hs, -⟩ := hz q hq
    refine (strong_rate_half ha hc hq hx hr hm.critical hb hsum hs i 0).trans_lt (lt_of_le_of_lt ?_ hlt)
    have := (ha 0).le
    gcongr

/-- The mass contribution of the three free phases. -/
def massEnergy (A x : Angles) : ℝ := -∑ i, A i * cos (x i)

/-- The constrained minimum is attained for every total angle and all real masses. -/
theorem constrained_attained (A : Angles) (q : ℝ) :
    ∃ z : Angles, ∑ i, z i = q ∧ ∀ y : Angles, ∑ i, y i = q → massEnergy A z ≤ massEnergy A y := by
  let f (x : Angles) := -(A 0 * cos (x 0) + A 1 * cos (x 1) + A 2 * cos (q - x 0 - x 1))
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨x, -, hm⟩ := box_compact.exists_isMinOn
    ⟨0, fun _ _ => ⟨neg_nonpos.mpr pi_pos.le, pi_pos.le⟩⟩ hf.continuousOn
  refine ⟨![x 0, x 1, q - x 0 - x 1], by simp [Fin.sum_univ_three], fun y hy => ?_⟩
  let k (i : Fin 3) := toIocDiv two_pi_pos (-π) (y i)
  let t (i : Fin 3) := y i - (k i : ℝ) * (2 * π)
  have hb : t ∈ box := by
    intro i _
    have h := toIocMod_mem_Ioc two_pi_pos (-π) (y i)
    simp only [toIocMod, zsmul_eq_mul] at h
    exact ⟨h.1.le, by dsimp [t,k]; linarith [h.2]⟩
  have he : q - t 0 - t 1 = y 2 + ((k 0 + k 1 : ℤ) : ℝ) * (2 * π) := by
    rw [Fin.sum_univ_three] at hy
    dsimp [t]
    push_cast
    linarith
  have h := isMinOn_iff.mp hm t hb
  simpa only [f, he, cos_add_int_mul_two_pi, t, cos_sub_int_mul_two_pi, massEnergy,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] using h

/-- The infinite-coupling energy, with the divergent additive constant removed. -/
def constrainedEnergy (A : Angles) (q : ℝ) : ℝ :=
  massEnergy A (constrained_attained A q).choose

theorem constrainedEnergy_spec (A : Angles) (q : ℝ) :
    ∃ z : Angles, ∑ i, z i = q ∧ constrainedEnergy A q = massEnergy A z ∧
      ∀ y : Angles, ∑ i, y i = q → constrainedEnergy A q ≤ massEnergy A y :=
  ⟨_, (constrained_attained A q).choose_spec.1, rfl, (constrained_attained A q).choose_spec.2⟩

theorem move_residual (A x : Angles) (q : ℝ) (j : Fin 3) :
    ∃ y : Angles, ∑ i, y i = q ∧ massEnergy A y - massEnergy A x ≤
        2 * |A j| * |sin ((q - ∑ i, x i) / 2)| := by
  let r := q - ∑ i, x i
  let y := x + Pi.single j r
  refine ⟨y, ?_, ?_⟩
  · simp [y, r, Finset.sum_add_distrib]
  have change_one : massEnergy A y - massEnergy A x = A j * (cos (x j) - cos (x j + r)) := by
    unfold massEnergy
    rw [neg_sub_neg, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp [y, mul_sub]
    · intro i _ hi
      simp [y, Pi.single_eq_of_ne hi]
    · simp
  rw [change_one]
  have h : |cos (x j) - cos (x j + r)| ≤ 2 * |sin (r / 2)| := by
    rw [cos_sub_cos, show (x j - (x j + r)) / 2 = -(r / 2) by ring, sin_neg,
      abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_sin_le_one ((x j + (x j + r)) / 2)])
      (abs_nonneg _)
  exact (le_abs_self _).trans (by rw [abs_mul]; calc
    _ ≤ |A j| * (2 * |sin (r / 2)|) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring)

/-- For `C > 0` and arbitrary real masses and total angle, the constrained energy exceeds or equals
the renormalized minimum, with gap at most `Aⱼ²/(2C)` for each coordinate. -/
theorem constrained_energy_rate (A : Angles) {C : ℝ} (hc : 0 < C) (q : ℝ) (j : Fin 3) :
    0 ≤ constrainedEnergy A q - (minEnergy A C q + C) ∧
    constrainedEnergy A q - (minEnergy A C q + C) ≤ (A j)^2 / (2*C) := by
  obtain ⟨z, sz, ez, hz⟩ := constrainedEnergy_spec A q
  obtain ⟨x, -, hm⟩ := exists_minimizer A C q
  obtain ⟨y, sy, hy⟩ := move_residual A x q j
  have h₁ := minEnergy_le A C q z
  simp only [potential, sz, sub_self, cos_zero, mul_one] at h₁
  constructor
  · rw [ez, massEnergy]
    linarith
  · set r := q - ∑ i, x i
    have hr : 1 - cos r = 2 * |sin (r/2)|^2 := by
      rw [sq_abs]
      calc
        1 - cos r = 1 - cos (2 * (r/2)) := by ring_nf
        _ = _ := by rw [cos_two_mul]; linarith [sin_sq_add_cos_sq (r/2)]
    have he : minEnergy A C q + C = massEnergy A x + 2*C*|sin (r/2)|^2 := by
      rw [hm.energy_eq]
      change massEnergy A x - C*cos r + C = _
      linear_combination C * hr
    rw [he, le_div_iff₀ (by positivity : 0 < 2*C)]
    have h₂ := mul_le_mul_of_nonneg_left ((hz y sy).trans (by linarith [hy] :
      massEnergy A y ≤ massEnergy A x + 2 * |A j| * |sin (r/2)|)) (show 0 ≤ 2*C by positivity)
    nlinarith only [h₂, sq_nonneg (2*C*|sin (r/2)| - |A j|), sq_abs (A j)]

/-- For every total angle the renormalized minimum tends to the attained constrained mass energy. -/
theorem constrained_energy_limit (A : Angles) (q : ℝ) :
    Tendsto (fun C => minEnergy A C q + C) atTop (𝓝 (constrainedEnergy A q)) := by
  have h : Tendsto (fun C : ℝ => ((A 0)^2 / 2) / C) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun C => constrainedEnergy A q - ((A 0)^2/2)/C)
    (h := fun _ => constrainedEnergy A q)
  · simpa using (tendsto_const_nhds (x := constrainedEnergy A q)).sub h
  · exact tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with C hc
    have h := (constrained_energy_rate A hc q 0).2
    rw [← div_div] at h
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with C hc
    linarith [(constrained_energy_rate A hc q 0).1]

/-- The selected collapsed configuration at the critical mass ratio is a constrained minimum. -/
theorem critical_constrained_pi : ∑ i, (![π, 0, 0] : Angles) i = π ∧
    ∀ y : Angles, ∑ i, y i = π →
      massEnergy ![1, 2, 2] ![π, 0, 0] ≤ massEnergy ![1, 2, 2] y := by
  refine ⟨by simp [Fin.sum_univ_three], fun y hy => ?_⟩
  have h := (T001_116.weak_coupling_odd_min (a := 2) (c := 1) (by norm_num)
    (by norm_num) (by norm_num)).1 (y 1) (y 2)
  rw [Fin.sum_univ_three] at hy
  unfold LeanHEP.Topics.StrongCP.ChiralVacuumClassification.reducedPotential at h
  rw [show π - y 1 - y 2 = y 0 by linarith] at h
  norm_num [massEnergy, Fin.sum_univ_three] at h ⊢
  linarith

theorem minimizer_psd {A x : Angles} {C q : ℝ} (hc : 0 ≤ C) (hm : Minimizer A C q x) :
    PSD (fun i => A i * cos (x i)) (C * cos (q - ∑ i, x i)) := by
  have hc' : 0 ≤ C/2 := by positivity
  have h₂ : 2 * (C/2) = C := by ring
  have heA : coeff 1 1 A = A := by funext i; simp [coeff]
  have heW : weights 1 1 A x = fun i => A i * cos (x i) := by funext i; simp [weights]
  have e : shiftedPotential 1 1 (C/2) q A 0 = potential A C q := by
    funext y
    rw [shifted_eq]
    simp [heA, strength, abs_of_nonneg hc', h₂]
  have hl : IsLocalMin (shiftedPotential 1 1 (C/2) q A 0) x := by
    rw [e]
    exact Filter.Eventually.of_forall hm
  simpa [heW, shift, angle, abs_of_nonneg hc', h₂] using (necessary hl).2

/-- For `A = (1,2,2)`, `q = π` and `C > 0`, every finite-strength minimizing lift obeys `(x₀−π)² ≥
2/(C+1)`. The accompanying bound on the cosine is independent of the chosen representative. -/
theorem critical_endpoint_lower {C : ℝ} (hc : 0 < C) {x : Angles}
    (hm : Minimizer ![1, 2, 2] C π x) :
    1 / (C+1) ≤ 1 + cos (x 0) ∧ 2 / (C+1) ≤ (x 0 - π)^2 := by
  have hp := minimizer_psd hc.le hm ![C+1, -C/2, -C/2]
  simp [form, Fin.sum_univ_three] at hp
  have hu (i : Fin 3) := mul_le_mul_of_nonneg_right (cos_le_one (x i)) (sq_nonneg (C/2))
  have hr := mul_le_mul_of_nonneg_left (cos_le_one (π - (x 0 + x 1 + x 2))) hc.le
  rw [cos_pi_sub] at hr
  have h : (C+1) ≤ ((1 + cos (x 0)) * (C+1)) * (C+1) := by
    nlinarith only [hp, hu 1, hu 2, hr]
  have hc₁ : 0 < C+1 := by positivity
  have hb : 1 / (C+1) ≤ 1 + cos (x 0) := (div_le_iff₀ hc₁).mpr
    (le_of_mul_le_mul_right (by simpa only [one_mul] using h :
      1 * (C+1) ≤ _ * (C+1)) hc₁)
  refine ⟨hb, ?_⟩
  have ht := one_sub_sq_div_two_le_cos (x := x 0 - π)
  rw [cos_sub, cos_pi, sin_pi] at ht
  rw [show 2 / (C+1) = 2 * (1 / (C+1)) by ring]
  linarith

/-- For `A = (1,2,2)` and `q = π`, for every real `K` and all sufficiently large `C`, every
minimizing lift has `|x₀−π| > K/C`. -/
theorem critical_endpoint_no_inverse_rate (K : ℝ) :
    ∀ᶠ C : ℝ in atTop, ∀ x : Angles, Minimizer ![1, 2, 2] C π x →
      K / C < |x 0 - π| := by
  filter_upwards [eventually_gt_atTop (max 1 (K^2))] with C hC x hm
  have hc₁ : 1 < C := (le_max_left _ _).trans_lt hC
  have hc : 0 < C := zero_lt_one.trans hc₁
  have hk : K^2 < C := (le_max_right _ _).trans_lt hC
  have h₁ : 1 / C ≤ 2 / (C+1) := (div_le_div_iff₀ hc (by positivity)).mpr (by linarith)
  have h₂ := h₁.trans (critical_endpoint_lower hc hm).2
  have h₃ : (|K| / C)^2 < 1 / C := by
    rw [div_pow, sq_abs, div_lt_div_iff₀ (sq_pos_of_pos hc) hc]
    nlinarith [mul_lt_mul_of_pos_right hk hc]
  refine (div_le_div_of_nonneg_right (le_abs_self K) hc.le).trans_lt ?_
  apply (sq_lt_sq₀ (div_nonneg (abs_nonneg _) hc.le) (abs_nonneg _)).mp
  rw [sq_abs]
  exact h₃.trans_le h₂

end Strong

section Cusp

open Set
open T001_96 T001_99 T001_110 T001_126 T001_132

/-- Squared common ratio of the two pair resultants to their weight products at a cusp. -/
def pairScale (a b c d : ℝ) : ℝ :=
  ((a^2+b^2)/(a*b) + (c^2+d^2)/(c*d))/(a*b+c*d)

/-- Cosine of the sum of the first pair of angles at a cusp. -/
def pairCos (a b c d : ℝ) : ℝ := ((a*b)^2 * pairScale a b c d - a^2-b^2)/(2*(a*b))

/-- Magnitude of either one-sided slope at a point of non-differentiability. -/
def cuspMagnitude (a b c d : ℝ) : ℝ :=
  √((1-(pairCos a b c d)^2) / pairScale a b c d)

theorem pair_resultant {a b u v J : ℝ} (hu : a * sin u = J) (hv : b * sin v = J) :
    J * (a * cos u + b * cos v) = (a*b) * sin (u+v) ∧
    (a * cos u + b * cos v)^2 = a^2+b^2+2*(a*b)*cos (u+v) := by
  constructor
  · rw [sin_add]
    linear_combination -(b*cos v)*hu - (a*cos u)*hv
  · have he : (a*sin u-b*sin v)^2 = 0 := by rw [hu, hv, sub_self]; norm_num
    rw [cos_add]
    linear_combination a^2 * sin_sq_add_cos_sq u + b^2 * sin_sq_add_cos_sq v - he

/-- Closing two pairs at total angle π modulo 2π determines the magnitude of every
nonzero stationary current with positive weights. -/
theorem cuspMagnitude_eq {a b c d u v z w J : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hJ : J ≠ 0) (hu : a * sin u = J) (hv : b * sin v = J)
    (hz : c * sin z = J) (hw : d * sin w = J)
    (hs : sin (u+v) = sin (z+w)) (hcos : cos (u+v) = -cos (z+w)) :
    cuspMagnitude a b c d = |J| := by
  obtain ⟨hl, hlr⟩ := pair_resultant hu hv
  obtain ⟨hr, hrr⟩ := pair_resultant hz hw
  let p := (a*cos u+b*cos v)/(a*b)
  have hab := mul_pos ha hb
  have hcd := mul_pos hc hd
  have habcd := add_pos hab hcd
  have eq₁ : a*cos u+b*cos v = p*(a*b) := by
    exact (div_mul_cancel₀ _ hab.ne').symm
  have hs₁ : J*p = sin (u+v) := by
    apply mul_right_cancel₀ hab.ne'
    rw [mul_assoc, ← eq₁, hl, mul_comm]
  have eq₂ : c*cos z+d*cos w = p*(c*d) := by
    apply mul_left_cancel₀ hJ
    rw [hr, ← hs, ← mul_assoc, hs₁, mul_comm]
  rw [eq₁, mul_pow] at hlr
  rw [eq₂, mul_pow, ← neg_eq_iff_eq_neg.mpr hcos] at hrr
  have he₁ : (a^2+b^2)/(a*b) = p^2*(a*b) - 2*cos (u+v) := by
    apply (div_eq_iff hab.ne').mpr
    linear_combination -hlr
  have he₂ : (c^2+d^2)/(c*d) = p^2*(c*d) + 2*cos (u+v) := by
    apply (div_eq_iff hcd.ne').mpr
    linear_combination -hrr
  have hnorm : pairScale a b c d = p^2 := by
    rw [pairScale, he₁, he₂]
    apply (div_eq_iff habcd.ne').mpr
    ring
  have ht : pairCos a b c d = cos (u+v) := by
    unfold pairCos
    rw [hnorm]
    apply (div_eq_iff (mul_pos (by norm_num) hab).ne').mpr
    linarith only [hlr, mul_comm (p^2) ((a*b)^2), mul_comm (2*(a*b)) (cos (u+v))]
  have hnormpos : 0 < pairScale a b c d := by unfold pairScale; positivity
  have hratio : (1 - (pairCos a b c d)^2) / pairScale a b c d = J^2 := by
    apply (div_eq_iff hnormpos.ne').mpr
    rw [ht, hnorm, ← mul_pow, hs₁]
    linarith only [sin_sq_add_cos_sq (u+v)]
  rw [cuspMagnitude, hratio, sqrt_sq_eq_abs]

end Cusp

section Cusp

open Set
open T001_96 T001_99 T001_110 T001_126 T001_132

/-- For nonnegative masses and strength, at every point of non-differentiability the left derivative
is the strictly positive four-weight radical and the right derivative is its negative. -/
theorem cusp_derivatives_explicit {A : Angles} {C q : ℝ} (ha : ∀ i, 0 ≤ A i) (hc : 0 ≤ C)
    (hn : ¬ DifferentiableAt ℝ (minEnergy A C) q) :
    0 < cuspMagnitude C (A 0) (A 1) (A 2) ∧
    HasDerivWithinAt (minEnergy A C) (cuspMagnitude C (A 0) (A 1) (A 2)) (Iic q) q ∧
    HasDerivWithinAt (minEnergy A C) (-cuspMagnitude C (A 0) (A 1) (A 2)) (Ici q) q := by
  have hc' : 0 < C := hc.lt_of_ne' fun he =>
    hn ((differentiableAt_iff ha hc q).mpr (.inl (.inl he)))
  have ha' (i) : 0 < A i := (ha i).lt_of_ne' fun he =>
    hn ((differentiableAt_iff ha hc q).mpr (.inl (.inr ⟨i, he⟩)))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, q = π + k • (2 * π) := by
    by_contra ho
    exact hn ((differentiableAt_iff ha hc q).mpr (.inr (.inr ho)))
  have hsinq : sin q = 0 := by rw [hk, zsmul_eq_mul, sin_add_int_mul_two_pi, sin_pi]
  have hcosq : cos q = -1 := by rw [hk, zsmul_eq_mul, cos_add_int_mul_two_pi, cos_pi]
  obtain ⟨x, _, hx, _, hJ, hleft, hright⟩ := cusp_derivatives ha hc hn
  have ep : q - ∑ i, x i + x 0 = q - (x 1 + x 2) := by rw [Fin.sum_univ_three]; ring
  have hs : sin (q - ∑ i, x i + x 0) = sin (x 1 + x 2) := by
    rw [ep, sin_sub, hsinq, hcosq]
    ring
  have hc₁ : cos (q - ∑ i, x i + x 0) = -cos (x 1 + x 2) := by
    rw [ep, cos_sub, hsinq, hcosq]
    ring
  have e := cuspMagnitude_eq hc' (ha' 0) (ha' 1) (ha' 2) hJ.ne rfl
    (hx.critical 0) (hx.critical 1) (hx.critical 2) hs hc₁
  rw [abs_of_neg hJ] at e
  rw [e, neg_neg]
  exact ⟨neg_pos.mpr hJ, hleft, hright⟩

end Cusp

section PhaseLimits

open Filter Topology

theorem strong_limit_lift {A : Angles} {C q : ℕ → ℝ} {x : ℕ → Angles}
    {q₀ : ℝ} {w : Angles} (hC : Tendsto C atTop atTop) (hq : Tendsto q atTop (𝓝 q₀))
    (hm : ∀ n, Minimizer A (C n) (q n) (x n)) (hx : Tendsto x atTop (𝓝 w)) :
    ∃ z, ConstrainedMinimizer A q₀ z ∧ SamePhases w z := by
  let E (v : Angles) := -∑ i, A i * cos (v i)
  have he : Continuous E := by unfold E; fun_prop
  have heₓ : Tendsto (fun n => E (x n)) atTop (𝓝 (E w)) := he.continuousAt.tendsto.comp hx
  have ht (a b : ℝ) : Continuous (fun t => E (triple t a b)) := by
    simp only [E, triple, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    fun_prop
  let r (n : ℕ) := q n - ∑ i, x n i
  have hr : Tendsto (fun n => cos (r n)) atTop (𝓝 (cos (q₀ - ∑ i, w i))) := by
    have hs : Continuous (fun v : Angles => ∑ i, v i) := by fun_prop
    exact continuous_cos.continuousAt.tendsto.comp (hq.sub (hs.continuousAt.tendsto.comp hx))
  have hc : ∀ᶠ n in atTop, 0 < C n := hC.eventually (eventually_gt_atTop 0)
  have cmp (a b : ℝ) (n : ℕ) :
      E (x n) + C n * (1 - cos (r n)) ≤ E (triple (q n) a b) := by
    have h := hm n (triple (q n) a b)
    simp only [potential, triple_sum, sub_self, cos_zero, mul_one] at h
    dsimp [E, r]
    linarith
  have bound : 1 - cos (q₀ - ∑ i, w i) ≤ 0 := by
    have ht₀ := (ht 0 0).continuousAt.tendsto.comp hq
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hr) ((ht₀.sub heₓ).div_atTop hC)
    filter_upwards [hc] with n hn
    apply (le_div_iff₀ hn).mpr
    change (1 - cos (r n)) * C n ≤ E (triple (q n) 0 0) - E (x n)
    linarith only [cmp 0 0 n]
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).mp (show cos (q₀ - ∑ i, w i) = 1 by
    linarith [cos_le_one (q₀ - ∑ i, w i)])
  let z := triple q₀ (w 0) (w 1)
  have hp : SamePhases w z := by
    intro i
    fin_cases i
    · exact ⟨0, by simp [z, triple]⟩
    · exact ⟨0, by simp [z, triple]⟩
    · refine ⟨-k, ?_⟩
      change w 2 = q₀ - w 0 - w 1 + _ * (2 * π)
      rw [Fin.sum_univ_three] at hk
      push_cast
      linarith
  have heq : E z = E w := by
    unfold E
    simp_rw [fun i => (phase_period_iff.mp (hp i)).1]
  refine ⟨z, ⟨triple_sum .., fun y hy => ?_⟩, hp⟩
  change E z ≤ E y
  rw [heq, eq_triple hy]
  apply le_of_tendsto_of_tendsto heₓ ((ht (y 0) (y 1)).continuousAt.tendsto.comp hq)
  filter_upwards [hc] with n hn
  exact (le_add_of_nonneg_right (mul_nonneg hn.le (sub_nonneg.mpr (cos_le_one _)))).trans
    (cmp (y 0) (y 1) n)

/-- If the total angles converge to `q₀` and the strengths tend to infinity, every convergent
subsequence of global minimizing lifts has a limit equivalent modulo periods to a constrained
minimizer at `q₀`. -/
theorem strong_cluster_constrained {A : Angles} {C q : ℕ → ℝ} {x : ℕ → Angles}
    {q₀ : ℝ} {w : Angles} (hC : Tendsto C atTop atTop) (hq : Tendsto q atTop (𝓝 q₀))
    (hm : ∀ n, Minimizer A (C n) (q n) (x n)) (hw : MapClusterPt w atTop x) :
    ∃ z, ConstrainedMinimizer A q₀ z ∧ SamePhases w z := by
  obtain ⟨φ, hφ, hlim⟩ := hw.tendsto_subseq
  exact strong_limit_lift (hC.comp hφ.tendsto_atTop) (hq.comp hφ.tendsto_atTop)
    (fun n => hm (φ n)) hlim

/-- If the total angles converge to `q₀`, the strengths tend to infinity and the constrained
minimizing point at `q₀` is unique modulo periods, the sine and cosine of each coordinate converge
to its phases for every sequence of minimizing lifts in a common compact set. -/
theorem strong_phases_tendsto {A z : Angles} {C q : ℕ → ℝ} {x : ℕ → Angles}
    {q₀ : ℝ} {K : Set Angles} (hK : IsCompact K) (hmem : ∀ n, x n ∈ K)
    (hC : Tendsto C atTop atTop) (hq : Tendsto q atTop (𝓝 q₀))
    (hm : ∀ n, Minimizer A (C n) (q n) (x n)) (hz : ConstrainedMinimizer A q₀ z)
    (hu : ∀ u v, ConstrainedMinimizer A q₀ u → ConstrainedMinimizer A q₀ v → SamePhases u v)
    (i : Fin 3) : Tendsto (fun n => (cos (x n i), sin (x n i))) atTop (𝓝 (cos (z i), sin (z i))) := by
  apply tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨w, -, ψ, hψ, hw⟩ := hK.tendsto_subseq (fun n => hmem (φ n))
  have hf := hφ.comp hψ.tendsto_atTop
  obtain ⟨v, hv, hwv⟩ := strong_limit_lift (hC.comp hf) (hq.comp hf) (fun n => hm (φ (ψ n))) hw
  have h₁ := phase_period_iff.mp (hwv i)
  have h₂ := phase_period_iff.mp (hu v z hv hz i)
  have hcont : Continuous (fun u : Angles => (cos (u i), sin (u i))) := by fun_prop
  refine ⟨ψ, ?_⟩
  rw [← h₂.1, ← h₂.2, ← h₁.1, ← h₁.2]
  exact hcont.continuousAt.tendsto.comp hw

end PhaseLimits

theorem cuspMagnitude_inv {p q r s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (hs : 0 < s) :
    let S := p + q + r + s
    cuspMagnitude p⁻¹ q⁻¹ r⁻¹ s⁻¹ =
      √(((S - 2*p)*(S - 2*q)*(S - 2*r)*(S - 2*s)) /
        (4*(p*q + r*s)*(p*r + q*s)*(p*s + q*r))) := by
  dsimp only
  let A := p*q + r*s
  let B := p*r + q*s
  let C := p*s + q*r
  let D := r^2 + s^2 - p^2 - q^2
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hi : 0 < p⁻¹*q⁻¹ + r⁻¹*s⁻¹ := by positivity
  have hscale : pairScale p⁻¹ q⁻¹ r⁻¹ s⁻¹ = B*C/A := by
    unfold pairScale
    apply (div_eq_iff hi.ne').2
    field_simp [hp.ne', hq.ne', hr.ne', hs.ne', hA.ne']
    dsimp [A, B, C]
    ring
  have hcos : pairCos p⁻¹ q⁻¹ r⁻¹ s⁻¹ = D/(2*A) := by
    unfold pairCos
    rw [hscale]
    field_simp [hp.ne', hq.ne', hA.ne']
    dsimp [A, B, C, D]
    ring
  let S := p + q + r + s
  have hprod : (2*A)^2-D^2 = (S-2*p)*(S-2*q)*(S-2*r)*(S-2*s) := by
    dsimp [A, D, S]
    ring
  unfold cuspMagnitude
  rw [hcos, hscale]
  apply congrArg Real.sqrt
  change (1-(D/(2*A))^2)/(B*C/A) =
    ((S-2*p)*(S-2*q)*(S-2*r)*(S-2*s))/(4*A*B*C)
  rw [← hprod]
  field_simp [hA.ne', hB.ne', hC.ne']
  ring

/-- Symmetric expression for the cusp slope in terms of the four reciprocal weights. -/
theorem cuspMagnitude_symmetric {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    let p := a⁻¹
    let q := b⁻¹
    let r := c⁻¹
    let s := d⁻¹
    let S := p + q + r + s
    cuspMagnitude a b c d =
      √(((S - 2*p)*(S - 2*q)*(S - 2*r)*(S - 2*s)) /
        (4*(p*q + r*s)*(p*r + q*s)*(p*s + q*r))) := by
  simpa only [inv_inv] using
    cuspMagnitude_inv (inv_pos.mpr ha) (inv_pos.mpr hb) (inv_pos.mpr hc) (inv_pos.mpr hd)

def differentiableAt_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.differentiableAt_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1648
    latexLabel := some "chiral:trafo:EFT"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def cusp_derivatives_explicit_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.cusp_derivatives_explicit" }

def cuspMagnitude_symmetric_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.cuspMagnitude_symmetric" }

def uniquePhases_iff_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.uniquePhases_iff" }

def massless_phases_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.massless_phases" }

def uniquePhases_massless_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.uniquePhases_massless" }

def zero_strength_phases_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.zero_strength_phases" }

def mass_boundary_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.mass_boundary" }

def isospin_boundary_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.isospin_boundary" }

def constrained_energy_rate_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.constrained_energy_rate" }

def constrained_energy_limit_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.constrained_energy_limit" }

def critical_endpoint_lower_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.critical_endpoint_lower" }

def critical_endpoint_no_inverse_rate_provenance : ProvenanceRecord :=
  { differentiableAt_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.critical_endpoint_no_inverse_rate" }

def constrained_unique_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.constrained_unique_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1663
    lineEnd := 1678
    latexLabel := some "mphi"
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def strong_uniform_half_provenance : ProvenanceRecord :=
  { constrained_unique_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.strong_uniform_half" }

def strong_rate_half_provenance : ProvenanceRecord :=
  { constrained_unique_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.strong_rate_half" }

def strong_cluster_constrained_provenance : ProvenanceRecord :=
  { constrained_unique_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.strong_cluster_constrained" }

def strong_phases_tendsto_provenance : ProvenanceRecord :=
  { constrained_unique_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.strong_phases_tendsto" }

def eq30_errors_provenance : ProvenanceRecord :=
  { constrained_unique_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.eq30_errors" }

def eq30_fraction_provenance : ProvenanceRecord :=
  { constrained_unique_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.eq30_fraction" }

def finite_linear_discrepancy_provenance : ProvenanceRecord :=
  { constrained_unique_iff_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_140.finite_linear_discrepancy" }

end LeanHEP.Topics.StrongCP.Extensions.T001_140
