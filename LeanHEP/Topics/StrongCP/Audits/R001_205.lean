/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_205

/-!
# R001-205: Independent Adversarial Audit Witness for `T001-205`

Concrete sorry-free witnesses certifying `LeanHEP.Topics.StrongCP.Extensions.T001_205`
(three-flavour linearized axial-phase allocation, harmonic reduced-mass coefficient, and
constrained three-cosine potential minimization at total phase `π`):

1. **Linear allocation & reduced-mass non-vacuity (`linear_allocation_witness`):**
   Instantiates `T001_205.linear_allocation_iff` and `T001_205.common_coefficient` at
   `(a, b, c) = (1, 2, 3)` and `t = 11`, yielding `linearCoeff 1 2 3 11 = 6` and unique
   allocation `(x, y, z) = (6, 3, 2)`.
2. **Totalized-inverse junk-value boundary probe (`linearCoeff_zero_mass_junk`,
   `linearCoeff_pole_junk`):**
   Shows `linearCoeff 0 1 1 2 = 1` (Lean's `0⁻¹ = 0` drops the zero mass instead of giving the
   `a → 0⁺` limit `0`) and `linearCoeff 1 1 (-1 / 2) 1 = 0` (reciprocal-sum zero totalized to `0`),
   confirming that the explicit positivity guards `ha, hb, hc` in `linear_allocation_iff` and
   `common_coefficient` are sufficient to block both `0⁻¹ = 0` failure modes and cannot be dropped
   without replacement (e.g. by `a ≠ 0`, `b ≠ 0`, `c ≠ 0`, and `a⁻¹ + b⁻¹ + c⁻¹ ≠ 0`).
3. **Unique CP-conserving vacuum witnesses — strict interior and critical boundary
   (`dashen_unique_strict_witness`, `dashen_unique_boundary_witness`):**
   Instantiates `T001_205.vacuum_at_pi_unique` at `(3, 3, 1)` (`c(a + b) = 6 < 9 = ab`, energy `-5`)
   and at the exact quadratically flat (vanishing-Hessian-determinant, quartically stabilized)
   transition boundary `(2, 2, 1)` (`c(a + b) = 4 = ab`, energy `-3`), verifying in both cases that
   `(0, 0)` is a global minimizer with third phase `π` (`samePhase (π - (0 + 0)) π`) and that
   `IsVacuum a b c x y ↔ cos x = 1 ∧ cos y = 1`.
4. **CP-breaking two-vacuum distinctness & concrete witnesses (`dashen_pair_distinct_classes`,
   `dashen_pair_equal_mass_witness`, `dashen_pair_asymmetric_witness`):**
   Proves for every `a, b, c > 0` with `c ≤ a, c ≤ b, ab < c(a + b)` that the existential pair
   `(u, v)` from `T001_205.vacuum_at_pi_pair` satisfies `¬ samePhase u (-u) ∧ ¬ samePhase v (-v)`
   (confirming the two minimizing phase classes are strictly disjoint in both coordinates);
   explicitly computes the symmetric witness `(1, 1, 1)` with exact vacua `(π/3, π/3)` and
   `(-π/3, -π/3)` and energy `-3/2 < -1 = potential 1 1 1 0 0`; and instantiates the asymmetric
   case `(3, 4, 2)` showing `¬ IsVacuum 3 4 2 0 0` because every vacuum achieves energy `-61/12 < -5`.
5. **Cyclic relabeling and sharpness of `c ≤ a, c ≤ b` (`non_minimal_c_unique_witness`,
   `non_minimal_c_pair_witness`):**
   Uses `T001_205.vacuum_cyclic` at `(1, 3, 3)` (violating only `c ≤ a` while satisfying
   `ab < c(a + b)`) to prove `IsVacuum 1 3 3 x y ↔ cos x = -1 ∧ cos y = 1` (unique vacuum class
   `(π, 0, 0)`, showing `hca` cannot be dropped without replacement from `vacuum_at_pi_pair`),
   and at `(2, 2, 3)` (violating both `c ≤ a` and `c ≤ b` while satisfying the symmetric
   reciprocal-triangle inequalities) to prove two strictly disjoint CP-breaking vacuum classes
   exist after one cyclic shift.

- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.StrongCP.Audits.R001_205

noncomputable section

open Real
open LeanHEP.Topics.StrongCP.Extensions.T001_205

/-- Concrete non-vacuity witness for `linear_allocation_iff` and `common_coefficient` at
`(a, b, c) = (1, 2, 3)` and total phase `t = 11`: `linearCoeff 1 2 3 11 = 6` and the unique
solution is `(x, y, z) = (6, 3, 2)`. -/
theorem linear_allocation_witness :
    linearCoeff 1 2 3 11 = 6 ∧
    (∀ x y z : ℝ,
      (x + y + z = 11 ∧ 1 * x = 2 * y ∧ 2 * y = 3 * z) ↔ (x = 6 ∧ y = 3 ∧ z = 2)) ∧
    (1 * (6 : ℝ) = linearCoeff 1 2 3 11 ∧
      2 * (3 : ℝ) = linearCoeff 1 2 3 11 ∧
      3 * (2 : ℝ) = linearCoeff 1 2 3 11) := by
  have hk : linearCoeff 1 2 3 11 = 6 := by
    unfold linearCoeff
    norm_num
  refine ⟨hk, ?_, ?_⟩
  · intro x y z
    rw [linear_allocation_iff (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3) x y z 11, hk]
    norm_num
  · exact common_coefficient (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (6 : ℝ) + 3 + 2 = 11 ∧ (1 : ℝ) * 6 = 2 * 3 ∧ (2 : ℝ) * 3 = 3 * 2)

/-- Junk-value boundary probe: Lean's totalized inverse `0⁻¹ = 0` gives `linearCoeff 0 1 1 2 = 1`
(dropping the zero-mass entry rather than matching `lim_{a → 0⁺} linearCoeff a 1 1 2 = 0`),
demonstrating that the positivity hypotheses in `linear_allocation_iff` and `common_coefficient`
cannot be dropped without replacement (at minimum `a ≠ 0`, `b ≠ 0`, `c ≠ 0`, and
`a⁻¹ + b⁻¹ + c⁻¹ ≠ 0` are needed to block `0⁻¹ = 0` artifacts). -/
theorem linearCoeff_zero_mass_junk : linearCoeff 0 1 1 2 = 1 := by
  unfold linearCoeff
  norm_num

/-- Junk-value pole probe: at `(a, b, c) = (1, 1, -1 / 2)` the reciprocal sum vanishes, so Lean's
totalized inverse returns `linearCoeff 1 1 (-1 / 2) 1 = 0`. -/
theorem linearCoeff_pole_junk : linearCoeff 1 1 (-1 / 2) 1 = 0 := by
  unfold linearCoeff
  norm_num

/-- Strict-interior CP-conserving vacuum witness at `(a, b, c) = (3, 3, 1)` (`c(a + b) = 6 < 9 = ab`):
unique minimizing class `cos x = 1 ∧ cos y = 1`, realized by `(0, 0)` with third phase `π` and
potential value `-5`. -/
theorem dashen_unique_strict_witness :
    IsVacuum 3 3 1 0 0 ∧
    potential 3 3 1 0 0 = -5 ∧
    samePhase (π - (0 + 0)) π ∧
    (∀ x y : ℝ, IsVacuum 3 3 1 x y ↔ cos x = 1 ∧ cos y = 1) := by
  have hiff : ∀ x y : ℝ, IsVacuum 3 3 1 x y ↔ cos x = 1 ∧ cos y = 1 :=
    vacuum_at_pi_unique (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(hiff 0 0).mpr ⟨cos_zero, cos_zero⟩, ?_, ?_, hiff⟩
  · simp [potential]
    norm_num
  · simp [samePhase]

/-- Exact critical-boundary CP-conserving vacuum witness at `(a, b, c) = (2, 2, 1)`
(`c(a + b) = 4 = ab`, where the quadratic Hessian determinant vanishes): `(0, 0)` remains the
unique minimizing phase class mod `2π`, with third phase `π` and potential value `-3`. -/
theorem dashen_unique_boundary_witness :
    IsVacuum 2 2 1 0 0 ∧
    potential 2 2 1 0 0 = -3 ∧
    samePhase (π - (0 + 0)) π ∧
    (∀ x y : ℝ, IsVacuum 2 2 1 x y ↔ cos x = 1 ∧ cos y = 1) := by
  have hiff : ∀ x y : ℝ, IsVacuum 2 2 1 x y ↔ cos x = 1 ∧ cos y = 1 :=
    vacuum_at_pi_unique (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(hiff 0 0).mpr ⟨cos_zero, cos_zero⟩, ?_, ?_, hiff⟩
  · simp [potential]
    norm_num
  · simp [samePhase]

/-- General distinctness corollary for `T001_205.vacuum_at_pi_pair`: whenever `a, b, c > 0`,
`c ≤ a`, `c ≤ b`, and `a * b < c * (a + b)`, the existential witness `(u, v)` produced by
`vacuum_at_pi_pair` has strictly disjoint `(2πℤ)`-cosets in both coordinates
(`¬ samePhase u (-u) ∧ ¬ samePhase v (-v)`), confirming that the two minimizing phase classes
never collapse to one. -/
theorem dashen_pair_distinct_classes {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hca : c ≤ a) (hcb : c ≤ b) (hin : a * b < c * (a + b)) :
    ∃ u v : ℝ,
      IsVacuum a b c u v ∧
      IsVacuum a b c (-u) (-v) ∧
      ¬ samePhase u (-u) ∧
      ¬ samePhase v (-v) ∧
      ∀ x y : ℝ, IsVacuum a b c x y ↔
        (samePhase x u ∧ samePhase y v) ∨ (samePhase x (-u) ∧ samePhase y (-v)) := by
  obtain ⟨u, v, hu, hv, hiff⟩ := vacuum_at_pi_pair ha hb hc hca hcb hin
  refine ⟨u, v, (hiff u v).mpr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩),
    (hiff (-u) (-v)).mpr (Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩), ?_, ?_, hiff⟩
  · intro h
    have hs : sin u = -sin u := by simpa [sin_neg] using h.2
    linarith
  · intro h
    have hs : sin v = -sin v := by simpa [sin_neg] using h.2
    linarith

/-- Symmetric equal-mass CP-breaking witness at `(a, b, c) = (1, 1, 1)`:
explicitly identifies the two strictly distinct minimizing classes `(π / 3, π / 3)` and
`(-π / 3, -π / 3)`, with vacuum energy `-3 / 2 < -1 = potential 1 1 1 0 0` (so `(0, 0)` is
strictly non-minimal). -/
theorem dashen_pair_equal_mass_witness :
    IsVacuum 1 1 1 (π / 3) (π / 3) ∧
    IsVacuum 1 1 1 (-(π / 3)) (-(π / 3)) ∧
    ¬ samePhase (π / 3) (-(π / 3)) ∧
    potential 1 1 1 (π / 3) (π / 3) = -(3 / 2 : ℝ) ∧
    potential 1 1 1 0 0 = -1 ∧
    ¬ IsVacuum 1 1 1 0 0 ∧
    (∀ x y : ℝ, IsVacuum 1 1 1 x y ↔
      (samePhase x (π / 3) ∧ samePhase y (π / 3)) ∨
      (samePhase x (-(π / 3)) ∧ samePhase y (-(π / 3)))) := by
  have hres0 : Extensions.T001_205.residual 1 1 1 (π / 3) (π / 3) = 0 := by
    unfold Extensions.T001_205.residual
    rw [cos_pi_div_three, sin_pi_div_three]
    ring
  have hvac_pos : IsVacuum 1 1 1 (π / 3) (π / 3) := by
    rw [vacuum_residual_iff (d := 1) (by norm_num) (by norm_num)]
    intro u v
    rw [hres0]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpot_vac : potential 1 1 1 (π / 3) (π / 3) = -(3 / 2 : ℝ) := by
    unfold potential
    have harg : π - (π / 3 + π / 3) = π / 3 := by ring
    rw [harg, cos_pi_div_three]
    ring
  have hpot_0 : potential 1 1 1 0 0 = -1 := by
    simp [potential]
  have hnot0 : ¬ IsVacuum 1 1 1 0 0 := by
    intro h0
    have hle := h0 (π / 3) (π / 3)
    linarith
  have hdist : ¬ samePhase (π / 3) (-(π / 3)) := by
    intro h
    have hs : sin (π / 3) = -sin (π / 3) := by simpa [sin_neg] using h.2
    rw [sin_pi_div_three] at hs
    have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    linarith
  obtain ⟨u, v, hu, hv, hiff⟩ := vacuum_at_pi_pair (a := 1) (b := 1) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
  have hp_class : samePhase (π / 3) u ∧ samePhase (π / 3) v := by
    rcases (hiff (π / 3) (π / 3)).mp hvac_pos with h1 | h2
    · exact h1
    · exfalso
      have hs : sin (π / 3) = -sin u := by simpa [sin_neg] using h2.1.2
      rw [sin_pi_div_three] at hs
      have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
      linarith
  have hiff_explicit : ∀ x y : ℝ, IsVacuum 1 1 1 x y ↔
      (samePhase x (π / 3) ∧ samePhase y (π / 3)) ∨
      (samePhase x (-(π / 3)) ∧ samePhase y (-(π / 3))) := by
    intro x y
    rw [hiff x y]
    have hneg_u : samePhase (-(π / 3)) (-u) := by
      refine ⟨?_, ?_⟩
      · simpa [cos_neg] using hp_class.1.1
      · simpa [sin_neg] using hp_class.1.2
    have hneg_v : samePhase (-(π / 3)) (-v) := by
      refine ⟨?_, ?_⟩
      · simpa [cos_neg] using hp_class.2.1
      · simpa [sin_neg] using hp_class.2.2
    constructor
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl ⟨⟨hx.1.trans hp_class.1.1.symm, hx.2.trans hp_class.1.2.symm⟩,
          ⟨hy.1.trans hp_class.2.1.symm, hy.2.trans hp_class.2.2.symm⟩⟩
      · exact Or.inr ⟨⟨hx.1.trans hneg_u.1.symm, hx.2.trans hneg_u.2.symm⟩,
          ⟨hy.1.trans hneg_v.1.symm, hy.2.trans hneg_v.2.symm⟩⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact Or.inl ⟨⟨hx.1.trans hp_class.1.1, hx.2.trans hp_class.1.2⟩,
          ⟨hy.1.trans hp_class.2.1, hy.2.trans hp_class.2.2⟩⟩
      · exact Or.inr ⟨⟨hx.1.trans hneg_u.1, hx.2.trans hneg_u.2⟩,
          ⟨hy.1.trans hneg_v.1, hy.2.trans hneg_v.2⟩⟩
  refine ⟨hvac_pos, (hiff_explicit (-(π / 3)) (-(π / 3))).mpr (Or.inr ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩),
    hdist, hpot_vac, hpot_0, hnot0, hiff_explicit⟩

/-- Asymmetric CP-breaking witness at `(a, b, c) = (3, 4, 2)` (`c ≤ a, c ≤ b`, `ab = 12 < 14 = c(a + b)`):
there exist two strictly distinct minimizing classes `(u, v)` and `(-u, -v)` with exact vacuum
energy `-61 / 12 < -5 = potential 3 4 2 0 0`, so `(0, 0)` is strictly non-minimal. -/
theorem dashen_pair_asymmetric_witness :
    ∃ u v : ℝ,
      IsVacuum 3 4 2 u v ∧
      IsVacuum 3 4 2 (-u) (-v) ∧
      ¬ samePhase u (-u) ∧
      ¬ samePhase v (-v) ∧
      potential 3 4 2 u v = -(61 / 12 : ℝ) ∧
      potential 3 4 2 0 0 = -5 ∧
      ¬ IsVacuum 3 4 2 0 0 := by
  obtain ⟨u, v, hu, hv, hnu, hnv, hiff⟩ := dashen_pair_distinct_classes (a := 3) (b := 4) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hres_zero : Extensions.T001_205.residual 3 4 6 u v = 0 := by
    have hmin : ∀ s t, Extensions.T001_205.residual 3 4 6 u v ≤ Extensions.T001_205.residual 3 4 6 s t :=
      (vacuum_residual_iff (d := 6) (by norm_num) (by norm_num) u v).mp hu
    obtain ⟨u0, v0, _, _, hcls⟩ := interior_angles_classification (a := 3) (b := 4) (d := 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hz : Extensions.T001_205.residual 3 4 6 u0 v0 = 0 :=
      (residual_zero_iff 3 4 6 u0 v0).mpr ((hcls u0 v0).mpr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
    exact le_antisymm ((hmin u0 v0).trans_eq hz) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hpot_uv : potential 3 4 2 u v = -(61 / 12 : ℝ) := by
    have hen := residual_energy (a := 3) (b := 4) (c := 2) (d := 6) (by norm_num) u v
    linarith
  have hpot_0 : potential 3 4 2 0 0 = -5 := by
    simp [potential]
    norm_num
  have hnot0 : ¬ IsVacuum 3 4 2 0 0 := by
    intro h0
    have hle := h0 u v
    linarith
  exact ⟨u, v, hu, hv, hnu, hnv, hpot_uv, hpot_0, hnot0⟩

/-- Cyclic-relabeling & sharpness witness at `(a, b, c) = (1, 3, 3)`:
violates only `hca : c ≤ a` among the hypotheses of `vacuum_at_pi_pair` (since `a * b = 3 < 12 = c * (a + b)`
and `c ≤ b`), yet via `vacuum_cyclic` + `vacuum_at_pi_unique` its unique minimizing phase class is
`(π, 0, 0)` (`cos x = -1 ∧ cos y = 1`), showing that `hca` cannot be dropped without replacement
from `vacuum_at_pi_pair`. -/
theorem non_minimal_c_unique_witness :
    IsVacuum 1 3 3 π 0 ∧
    (∀ x y : ℝ, IsVacuum 1 3 3 x y ↔ cos x = -1 ∧ cos y = 1) := by
  have hiff : ∀ x y : ℝ, IsVacuum 1 3 3 x y ↔ cos x = -1 ∧ cos y = 1 := by
    intro x y
    rw [vacuum_cyclic 1 3 3 x y,
      vacuum_at_pi_unique (a := 3) (b := 3) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    constructor
    · rintro ⟨hcy, hcz⟩
      have hsy : sin y = 0 := by
        have h := Real.sin_sq_add_cos_sq y
        rw [hcy] at h
        nlinarith [sq_nonneg (sin y)]
      rw [cos_pi_sub, cos_add, hcy, hsy, mul_one, mul_zero, sub_zero] at hcz
      exact ⟨by linarith, hcy⟩
    · rintro ⟨hcx, hcy⟩
      have hsy : sin y = 0 := by
        have h := Real.sin_sq_add_cos_sq y
        rw [hcy] at h
        nlinarith [sq_nonneg (sin y)]
      refine ⟨hcy, ?_⟩
      rw [cos_pi_sub, cos_add, hcx, hcy, hsy]
      ring
  exact ⟨(hiff π 0).mpr ⟨cos_pi, cos_zero⟩, hiff⟩

/-- Cyclic-relabeling witness at `(a, b, c) = (2, 2, 3)` (violating both `c ≤ a` and `c ≤ b`, while
satisfying the symmetric reciprocal-triangle inequalities): one cyclic shift via `vacuum_cyclic`
maps `(2, 2, 3)` to `(2, 3, 2)` where `vacuum_at_pi_pair` yields two strictly disjoint CP-breaking
minimizing classes `(u, v)` and `(-u, -v)` with `¬ samePhase u (-u) ∧ ¬ samePhase v (-v)`. -/
theorem non_minimal_c_pair_witness :
    ∃ u v : ℝ,
      IsVacuum 2 2 3 u v ∧
      IsVacuum 2 2 3 (-u) (-v) ∧
      ¬ samePhase u (-u) ∧
      ¬ samePhase v (-v) := by
  obtain ⟨y0, z0, hy0, hz0, hiff⟩ := vacuum_at_pi_pair (a := 2) (b := 3) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let u : ℝ := π - (y0 + z0)
  let v : ℝ := y0
  have hthird : π - (u + v) = z0 := by dsimp [u, v]; ring
  have huv : IsVacuum 2 2 3 u v := by
    rw [vacuum_cyclic 2 2 3 u v, hthird]
    exact (hiff y0 z0).mpr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
  have hneg_uv : IsVacuum 2 2 3 (-u) (-v) := by
    rw [vacuum_cyclic 2 2 3 (-u) (-v)]
    have hconj : samePhase (π - (-u + -v)) (-z0) := by
      simpa [hthird] using conjugate_third_phase u v
    exact (hiff (-v) (π - (-u + -v))).mpr (Or.inr ⟨⟨rfl, rfl⟩, hconj⟩)
  have hnv : ¬ samePhase v (-v) := by
    intro h
    have hs : sin y0 = -sin y0 := by simpa [v, sin_neg] using h.2
    linarith
  have hnu : ¬ samePhase u (-u) := by
    intro h
    have hsu : sin u = 0 := by
      have hs : sin u = -sin u := by simpa [sin_neg] using h.2
      linarith
    have hres_y0z0 : Extensions.T001_205.residual 2 3 3 y0 z0 = 0 := by
      have hmin := (vacuum_residual_iff (d := 3) (by norm_num) (by norm_num) y0 z0).mp
        ((hiff y0 z0).mpr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
      obtain ⟨y1, z1, _, _, hcls⟩ := interior_angles_classification (a := 2) (b := 3) (d := 3)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hz1 : Extensions.T001_205.residual 2 3 3 y1 z1 = 0 :=
        (residual_zero_iff 2 3 3 y1 z1).mpr ((hcls y1 z1).mpr (Or.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩))
      exact le_antisymm ((hmin y1 z1).trans_eq hz1) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have ⟨hc_eq, hs_eq⟩ := (residual_zero_iff 2 3 3 y0 z0).mp hres_y0z0
    have hcy0 : 2 * cos y0 = (3 ^ 2 + 2 ^ 2 - 3 ^ 2) / (2 * 3) :=
      horizontalProjection (by norm_num) hc_eq hs_eq
    have hcos_y0 : cos y0 = 1 / 3 := by linarith
    have hcos_z0 : cos z0 = 7 / 9 := by linarith
    have hsin_u : sin u = sin y0 * cos z0 + cos y0 * sin z0 := by
      dsimp [u]
      rw [sin_pi_sub, sin_add]
    have hpos : 0 < sin y0 * cos z0 + cos y0 * sin z0 := by
      rw [hcos_y0, hcos_z0]
      linarith
    linarith
  exact ⟨u, v, huv, hneg_uv, hnu, hnv⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_205
