/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_96
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Second variation of the three-flavour static potential

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L1630–1670, EQ-29 and EQ-30.
Signed by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: ultra.

We use the shifted angles φ = θ + α and the static potential of T001-96.
In particular the coefficient from the determinant includes f⁴ as in L1641
(the Lagrangian labelled eq:LC within the longer EQ-29 source range).
The individual weights are aᵢ = b f² mᵢ cos φᵢ. The common shift is
c = 2 |λ| f⁴ cos(ξ + ∑ αᵢ − ∑ φᵢ). At nonzero f and λ, its sign
is the sign of this cosine. At zero f or λ the shift vanishes.

The angular Hessian gives a diagonal form plus c times the square of the
sum of the components. The scalar criteria include the zero-pivot case.
Increasing c preserves nonnegative or positive curvature. For c < 0
nonnegative curvature requires every aᵢ positive. For c = 0 test the
weights separately. A positive shift can compensate one negative weight.
At each cosine sign all three curvature classes occur even with positive
masses and nonzero coupling.

The local minimum tests refer to the angular variables. For a separate
unitary variation along any Hermitian generator with zero diagonal, the
three pair coefficients are already tested by angular differences.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_99

noncomputable section

open Filter LeanHEP.Topics.StrongCP.Extensions.T001_96
open scoped Topology Matrix



/-- The diagonal quadratic form plus the rank-one term along the sum of coordinates. -/
def form (a : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  (∑ i, a i * v i ^ 2) + c * (∑ i, v i) ^ 2

/-- Nonnegative curvature in every direction. -/
def PSD (a : Fin 3 → ℝ) (c : ℝ) : Prop := ∀ v, 0 ≤ form a c v

/-- Strictly positive curvature in every nonzero direction. -/
def PD (a : Fin 3 → ℝ) (c : ℝ) : Prop := ∀ v, v ≠ 0 → 0 < form a c v

def binaryForm (p q r x y : ℝ) : ℝ := p * x ^ 2 + 2 * r * x * y + q * y ^ 2

lemma binary_complete (p q r x y : ℝ) :
    p * binaryForm p q r x y = (p * x + r * y) ^ 2 + (p * q - r ^ 2) * y ^ 2 := by
  unfold binaryForm
  ring

lemma binary_psd_iff (p q r : ℝ) :
    (∀ x y, 0 ≤ binaryForm p q r x y) ↔ 0 ≤ p ∧ 0 ≤ q ∧ r ^ 2 ≤ p * q := by
  constructor
  · intro h
    refine ⟨by simpa [binaryForm] using h 1 0, by simpa [binaryForm] using h 0 1, ?_⟩
    have d : discrim p (2 * r) q ≤ 0 := discrim_le_zero fun x => by
      simpa [binaryForm, pow_two] using h x 1
    unfold discrim at d
    linarith only [d]
  · rintro ⟨hp, hq, hr⟩ x y
    rcases hp.eq_or_lt with he | hp'
    · subst p
      rw [zero_mul] at hr
      have hr' := sq_eq_zero_iff.mp (le_antisymm hr (sq_nonneg r))
      simpa [binaryForm, hr'] using mul_nonneg hq (sq_nonneg y)
    · apply nonneg_of_mul_nonneg_right _ hp'
      rw [binary_complete]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))

lemma binary_pd_iff (p q r : ℝ) :
    (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < binaryForm p q r x y) ↔ 0 < p ∧ r ^ 2 < p * q := by
  constructor
  · intro h
    have hp : 0 < p := by simpa [binaryForm] using h 1 0 (.inl one_ne_zero)
    refine ⟨hp, ?_⟩
    have d : discrim p (2 * r) q < 0 := discrim_lt_zero hp.ne' fun x => by
      simpa [binaryForm, pow_two] using h x 1 (.inr one_ne_zero)
    unfold discrim at d
    linarith only [d]
  · rintro ⟨hp, hr⟩ x y hxy
    by_cases hy : y = 0
    · have hx := hxy.resolve_right (not_not.mpr hy)
      simpa [binaryForm, hy] using mul_pos hp (sq_pos_of_ne_zero hx)
    · apply pos_of_mul_pos_right _ hp.le
      rw [binary_complete]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sub_pos.mpr hr) (sq_pos_of_ne_zero hy))

/-- Completing the square in the first variable uses no sign hypothesis. -/
lemma form_schur (a : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ) :
    (a 0 + c) * form a c v =
      ((a 0 + c) * v 0 + c * (v 1 + v 2)) ^ 2 +
      binaryForm ((a 0 + c) * (a 1 + c) - c ^ 2)
        ((a 0 + c) * (a 2 + c) - c ^ 2) (a 0 * c) (v 1) (v 2) := by
  simp only [form, Fin.sum_univ_three, binaryForm]
  ring

lemma form_min_first (a : Fin 3 → ℝ) (c : ℝ) (ha : 0 < a 0 + c) (x y : ℝ) :
    (a 0 + c) * form a c ![-(c * (x + y)) / (a 0 + c), x, y] =
      binaryForm ((a 0 + c) * (a 1 + c) - c ^ 2)
        ((a 0 + c) * (a 2 + c) - c ^ 2) (a 0 * c) x y := by
  rw [form_schur]
  simp [mul_div_cancel₀ _ ha.ne']

/-- Three strict polynomial inequalities characterize positive definiteness.
The last inequality is the determinant test for the scaled Schur complement. -/
theorem pd_iff (a : Fin 3 → ℝ) (c : ℝ) :
    PD a c ↔
      0 < a 0 + c ∧
      0 < (a 0 + c) * (a 1 + c) - c ^ 2 ∧
      (a 0 * c) ^ 2 <
        ((a 0 + c) * (a 1 + c) - c ^ 2) * ((a 0 + c) * (a 2 + c) - c ^ 2) := by
  constructor
  · intro h
    have h0 : 0 < a 0 + c := by
      have he : ![(1 : ℝ), 0, 0] ≠ 0 := fun hv => one_ne_zero (congrFun hv 0)
      simpa [form, Fin.sum_univ_three] using h _ he
    refine ⟨h0, (binary_pd_iff _ _ _).mp ?_⟩
    intro x y hxy
    rw [← form_min_first a c h0 x y]
    refine mul_pos h0 (h _ ?_)
    intro hv
    rcases hxy with hx | hy
    · exact hx (congrFun hv 1)
    · exact hy (congrFun hv 2)
  · rintro ⟨h0, hbin⟩ v hv
    apply pos_of_mul_pos_right _ h0.le
    rw [form_schur]
    by_cases htail : v 1 ≠ 0 ∨ v 2 ≠ 0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        ((binary_pd_iff _ _ _).mpr hbin _ _ htail)
    · push Not at htail
      have hv0 : v 0 ≠ 0 := by
        intro he
        apply hv
        funext i
        fin_cases i
        · exact he
        · exact htail.1
        · exact htail.2
      simpa [binaryForm, htail.1, htail.2] using
        sq_pos_of_ne_zero (mul_ne_zero h0.ne' hv0)

/-- The non-strict criterion retains both diagonal tests for the Schur complement.
If the first pivot vanishes, semidefiniteness forces the entire first row to vanish. -/
theorem psd_iff (a : Fin 3 → ℝ) (c : ℝ) :
    PSD a c ↔
      (a 0 + c = 0 ∧ c = 0 ∧ 0 ≤ a 1 ∧ 0 ≤ a 2) ∨
      (0 < a 0 + c ∧
        0 ≤ (a 0 + c) * (a 1 + c) - c ^ 2 ∧
        0 ≤ (a 0 + c) * (a 2 + c) - c ^ 2 ∧
        (a 0 * c) ^ 2 ≤
          ((a 0 + c) * (a 1 + c) - c ^ 2) * ((a 0 + c) * (a 2 + c) - c ^ 2)) := by
  constructor
  · intro h
    have hpair : ∀ x y, 0 ≤ binaryForm (a 0 + c) (a 1 + c) c x y := by
      intro x y
      have he : binaryForm (a 0 + c) (a 1 + c) c x y = form a c ![x, y, 0] := by
        simp [binaryForm, form, Fin.sum_univ_three]
        ring
      rw [he]
      exact h _
    obtain ⟨h0, h1, hc⟩ := (binary_psd_iff _ _ _).mp hpair
    rcases h0.eq_or_lt with he | hp
    · rw [← he, zero_mul] at hc
      have hz := sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg c))
      subst c
      exact .inl ⟨he.symm, rfl, by simpa using h1, by
        simpa [form, Fin.sum_univ_three] using h ![0, 0, 1]⟩
    · refine .inr ⟨hp, (binary_psd_iff _ _ _).mp ?_⟩
      intro x y
      rw [← form_min_first a c hp x y]
      exact mul_nonneg hp.le (h _)
  · rintro (⟨he, rfl, h1, h2⟩ | ⟨hp, hbin⟩) v
    · rw [add_zero] at he
      simpa [form, Fin.sum_univ_three, he] using
        add_nonneg (mul_nonneg h1 (sq_nonneg (v 1))) (mul_nonneg h2 (sq_nonneg (v 2)))
    · apply nonneg_of_mul_nonneg_right _ hp
      rw [form_schur]
      exact add_nonneg (sq_nonneg _) ((binary_psd_iff _ _ _).mpr hbin _ _)

abbrev Angles := Fin 3 → ℝ

def angle (ξ : ℝ) (α φ : Angles) : ℝ := ξ + (∑ i, α i) - ∑ i, φ i

def weights (f b : ℝ) (m φ : Angles) : Angles :=
  fun i => b * f ^ 2 * m i * Real.cos (φ i)

def shift (f lam ξ : ℝ) (α φ : Angles) : ℝ :=
  2 * |lam| * f ^ 4 * Real.cos (angle ξ α φ)

def component (f b lam ξ : ℝ) (m α φ : Angles) (i : Fin 3) : ℝ :=
  b * f ^ 2 * m i * Real.sin (φ i) - 2 * |lam| * f ^ 4 * Real.sin (angle ξ α φ)

def slope (f b lam ξ : ℝ) (m α φ v : Angles) : ℝ :=
  ∑ i, component f b lam ξ m α φ i * v i

def stationary (f b lam ξ : ℝ) (m α φ : Angles) : Prop :=
  ∀ i, component f b lam ξ m α φ i = 0

def hessian (a : Angles) (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (if i = j then a i else 0) + c

section Derivatives

variable (f b lam ξ : ℝ) (m α φ v : Angles)

theorem stationary_iff :
    stationary f b lam ξ m α φ ↔
      ∀ i, deriv (fun s => shiftedPotential f b lam ξ m α (Function.update φ i s)) (φ i) = 0 := by
  rw [shiftedPotential_stationary_iff]
  simp only [stationary, component, angle, sub_eq_zero]

/-- Every mixed angular derivative, with no stationarity restriction. -/
theorem hessian_entry (i j : Fin 3) :
    HasDerivAt (fun s => component f b lam ξ m α (Function.update φ j s) i)
      (hessian (weights f b m φ) (shift f lam ξ α φ) i j) (φ j) := by
  have ha (k : Fin 3) : HasDerivAt (fun s : ℝ => Function.update φ j s k)
      (if k = j then 1 else 0) (φ j) := by
    by_cases h : k = j
    · subst k
      simpa using hasDerivAt_id' (φ j)
    · simpa [Function.update_of_ne h, h] using hasDerivAt_const (φ j) (φ k)
  have hs : HasDerivAt (fun s : ℝ => ∑ k, Function.update φ j s k) 1 (φ j) := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => ha k)
  have h := ((ha i).sin.const_mul (b * f ^ 2 * m i)).sub
    ((hs.const_sub (ξ + ∑ k, α k)).sin.const_mul (2 * |lam| * f ^ 4))
  convert h using 1
  · rfl
  · by_cases hij : i = j <;> simp [hessian, weights, shift, angle, hij]

lemma line_deriv (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (φ + s • v) i) (v i) t := by
  simpa using ((hasDerivAt_id' t).mul_const (v i)).const_add (φ i)

lemma angle_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => angle ξ α (φ + s • v)) (-(∑ i, v i)) t :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => line_deriv φ v i t)).const_sub _

theorem first_line (t : ℝ) :
    HasDerivAt (fun s : ℝ => shiftedPotential f b lam ξ m α (φ + s • v))
      (slope f b lam ξ m α (φ + t • v) v) t := by
  have hm := HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => (line_deriv φ v i t).cos.const_mul (m i))
  have h := (hm.const_mul (-(b * f ^ 2))).sub
    ((angle_deriv ξ α φ v t).cos.const_mul (2 * |lam| * f ^ 4))
  convert h using 1
  · rfl
  · simp only [slope, component, angle, Fin.sum_univ_succ]
    ring

/-- At a stationary point the linear term vanishes, and at every point
the second derivative along v is the diagonal form plus the common shift. -/
theorem second_line (t : ℝ) :
    HasDerivAt (fun s : ℝ => slope f b lam ξ m α (φ + s • v) v)
      (form (weights f b m (φ + t • v)) (shift f lam ξ α (φ + t • v)) v) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (((line_deriv φ v i t).sin.const_mul (b * f ^ 2 * m i)).sub
      ((angle_deriv ξ α φ v t).sin.const_mul (2 * |lam| * f ^ 4))).mul_const (v i))
  convert h using 1
  · rfl
  · simp only [form, weights, shift, Fin.sum_univ_succ]
    ring

theorem stationary_variation (h : stationary f b lam ξ m α φ) :
    slope f b lam ξ m α φ v = 0 ∧
    deriv (fun t : ℝ => deriv (fun s : ℝ =>
      shiftedPotential f b lam ξ m α (φ + s • v)) t) 0 =
      form (weights f b m φ) (shift f lam ξ α φ) v := by
  unfold stationary at h
  refine ⟨by simp [slope, h], ?_⟩
  simp only [(first_line f b lam ξ m α φ v _).deriv]
  simpa using (second_line f b lam ξ m α φ v 0).deriv

end Derivatives


section SecondVariation

open Filter Topology

local notation "E₃" => (Fin 3 → ℝ)

variable {F : E₃ → ℝ} {D Q : E₃ → E₃ → ℝ} {x : E₃}
    (h1 : ∀ (x v : E₃) (t : ℝ), HasDerivAt (fun s : ℝ => F (x + s • v)) (D (x + t • v) v) t)
    (h2 : ∀ (x v : E₃) (t : ℝ), HasDerivAt (fun s : ℝ => D (x + s • v) v) (Q (x + t • v) v) t)

include h1 h2

/-- At a local minimum the second variation along each line is nonnegative. -/
theorem secondVariation_nonneg_of_isLocalMin (hx : IsLocalMin F x) : ∀ v, 0 ≤ Q x v := by
  intro v
  let f := fun t : ℝ => F (x + t • v)
  have hmin : IsLocalMin f 0 := by
    have h : IsLocalMin F (x + (0 : ℝ) • v) := by simpa using hx
    exact h.comp_continuous (g := fun t : ℝ => x + t • v) (by fun_prop)
  have hd : deriv f = fun t : ℝ => D (x + t • v) v := funext fun t => (h1 x v t).deriv
  have hdd : deriv (deriv f) 0 = Q x v := by
    rw [hd, (h2 x v 0).deriv]
    simp
  rw [← hdd]
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero (h1 x v 0).continuousAt
  have hconst : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hmin, hmax] with t ht ht'
    exact le_antisymm ht' ht
  have hz : deriv (deriv f) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  exact hneg.ne hz

/-- A stationary point is a strict local minimum if the second variation is positive
in every nonzero direction throughout a neighborhood of the point. -/
theorem strictLocalMin_of_secondVariation_pos (hD : ∀ v, D x v = 0)
    (hQ : ∀ᶠ y in 𝓝 x, ∀ v ≠ 0, 0 < Q y v) :
    ∀ᶠ y in 𝓝 x, y ≠ x → F x < F y := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hQ
  refine Metric.eventually_nhds_iff.mpr ⟨r, hr, ?_⟩
  intro y hy hyx
  let v := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hyx
  have hseg := (convex_ball x r).segment_subset (Metric.mem_ball_self hr)
    (show y ∈ Metric.ball x r from hy)
  rw [segment_eq_image'] at hseg
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => F (x + t • v)) (fun t => D (x + t • v) v) zero_lt_one
    (fun t _ => (h1 x v t).continuousAt.continuousWithinAt) (fun t _ => h1 x v t)
  obtain ⟨u, hu, huslope⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => D (x + t • v) v) (fun t => Q (x + t • v) v) hs.1
    (fun t _ => (h2 x v t).continuousAt.continuousWithinAt) (fun t _ => h2 x v t)
  have hu' : x + u • v ∈ Metric.ball x r :=
    hseg ⟨u, ⟨hu.1.le, (hu.2.trans hs.2).le⟩, rfl⟩
  have hpos := hball (Metric.mem_ball.mp hu') v hv
  rw [huslope, sub_zero, div_pos_iff_of_pos_right hs.1, sub_pos] at hpos
  rw [hslope] at hpos
  simpa [hD, v, add_comm x (y - x)] using hpos

end SecondVariation


section Stability

variable {f b lam ξ : ℝ} {m α φ : Angles}

/-- Local minimality in the three angles requires stationarity and PSD. -/
theorem necessary (h : IsLocalMin (shiftedPotential f b lam ξ m α) φ) :
    stationary f b lam ξ m α φ ∧ PSD (weights f b m φ) (shift f lam ξ α φ) := by
  refine ⟨(stationary_iff ..).mpr (coordinate_deriv_zero_of_localMin h), ?_⟩
  exact secondVariation_nonneg_of_isLocalMin
    (D := slope f b lam ξ m α)
    (Q := fun x => form (weights f b m x) (shift f lam ξ α x))
    (first_line f b lam ξ m α) (second_line f b lam ξ m α) h

lemma near_lt {g h : Angles → ℝ} (hg : Continuous g) (hh : Continuous h) (hle : g φ < h φ) :
    ∀ᶠ y in 𝓝 φ, g y < h y :=
  hg.continuousAt.eventually_lt hh.continuousAt hle

/-- The strict scalar inequalities are open in the angular variables. -/
theorem pd_near (hp : PD (weights f b m φ) (shift f lam ξ α φ)) :
    ∀ᶠ y in 𝓝 φ, PD (weights f b m y) (shift f lam ξ α y) := by
  simp only [pd_iff, weights, shift, angle] at hp ⊢
  obtain ⟨ha,hb,hc⟩ := hp
  refine (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))
  · apply near_lt _ _ ha <;> fun_prop
  · apply near_lt _ _ hb <;> fun_prop
  · apply near_lt _ _ hc <;> fun_prop

/-- At a stationary point PD suffices for a strict local minimum in the angles. -/
theorem sufficient (hs : stationary f b lam ξ m α φ)
    (hp : PD (weights f b m φ) (shift f lam ξ α φ)) :
    ∀ᶠ y in 𝓝 φ, y ≠ φ →
      shiftedPotential f b lam ξ m α φ < shiftedPotential f b lam ξ m α y := by
  exact strictLocalMin_of_secondVariation_pos
    (F := shiftedPotential f b lam ξ m α) (D := slope f b lam ξ m α)
    (Q := fun x => form (weights f b m x) (shift f lam ξ α x))
    (first_line f b lam ξ m α) (second_line f b lam ξ m α)
    (fun v => (stationary_variation f b lam ξ m α φ v hs).1) (pd_near hp)

/-- At f = 0 every point minimizes the identically zero potential. -/
theorem zero_scale (b lam ξ : ℝ) (m α φ : Angles) :
    IsLocalMin (shiftedPotential 0 b lam ξ m α) φ ∧
    stationary 0 b lam ξ m α φ ∧ weights 0 b m φ = 0 ∧ shift 0 lam ξ α φ = 0 := by
  refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · simp [shiftedPotential]
  · simp [stationary, component, weights, shift, funext_iff]

end Stability


/-! ## Signs and zero weights -/

section Signs

variable {a : Angles} {c : ℝ}

theorem shift_sign {f lam : ℝ} (hf : f ≠ 0) (hl : lam ≠ 0) (ξ : ℝ) (α φ : Angles) :
    (0 < shift f lam ξ α φ ↔ 0 < Real.cos (angle ξ α φ)) ∧
    (shift f lam ξ α φ = 0 ↔ Real.cos (angle ξ α φ) = 0) ∧
    (shift f lam ξ α φ < 0 ↔ Real.cos (angle ξ α φ) < 0) := by
  have hp : 0 < 2 * |lam| * f ^ 4 := by positivity
  simp only [shift, mul_pos_iff_of_pos_left hp, mul_eq_zero, hp.ne', false_or,
    true_and]
  constructor
  · intro hn
    by_contra! h
    exact (not_lt.mpr (mul_nonneg hp.le h)) hn
  · exact mul_neg_of_pos_of_neg hp

lemma PSD.mono (h : PSD a c) {e : ℝ} (hc : c ≤ e) : PSD a e := by
  intro v
  exact (h v).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))

lemma PD.mono (h : PD a c) {e : ℝ} (hc : c ≤ e) : PD a e := by
  intro v hv
  exact (h v hv).trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _)))

lemma PD.psd (h : PD a c) : PSD a c := by
  intro v
  by_cases hv : v = 0
  · simp [hv, form]
  exact (h v hv).le

def axis (i : Fin 3) : Angles := fun j => if i = j then 1 else 0

lemma form_axis (a : Angles) (c : ℝ) (i : Fin 3) :
    form a c (axis i) = a i + c := by
  fin_cases i <;> simp [form, axis]

lemma form_pair (a : Angles) (c : ℝ) {i j : Fin 3} (h : i ≠ j) :
    form a c (axis i - axis j) = a i + a j := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [form, axis, Fin.sum_univ_three]
  all_goals ring

lemma PSD.pair (h : PSD a c) {i j : Fin 3} (hn : i ≠ j) : 0 ≤ a i + a j :=
  form_pair a c hn ▸ h (axis i - axis j)

lemma PD.pair (h : PD a c) {i j : Fin 3} (hn : i ≠ j) : 0 < a i + a j := by
  rw [← form_pair a c hn]
  apply h
  intro he
  simpa [axis, hn.symm] using congrFun he i

lemma PSD.diag (h : PSD a c) (i : Fin 3) : 0 ≤ a i + c := by
  rw [← form_axis]
  exact h _

lemma PD.diag (h : PD a c) (i : Fin 3) : 0 < a i + c := by
  rw [← form_axis]
  exact h _ (fun he => by simpa [axis] using congrFun he i)

lemma nonneg_form (ha : ∀ i, 0 ≤ a i) (hc : 0 ≤ c) : PSD a c :=
  fun _ => add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))
    (mul_nonneg hc (sq_nonneg _))

/-- With negative shift even PSD requires three strictly positive diagonal
weights. The scalar criteria above still test the size of the shift. -/
theorem negative_shift (hc : c < 0) (h : PSD a c) : ∀ i, 0 < a i :=
  fun i => by linarith [h.diag i]

theorem zero_shift_psd (a : Angles) : PSD a 0 ↔ ∀ i, 0 ≤ a i :=
  ⟨fun h i => by simpa using h.diag i, fun ha => nonneg_form ha le_rfl⟩

theorem zero_shift_pd (a : Angles) : PD a 0 ↔ ∀ i, 0 < a i := by
  refine ⟨fun h i => by simpa using h.diag i, ?_⟩
  intro ha v hv
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  rw [form, zero_mul, add_zero]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (ha j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (ha i) (sq_pos_of_ne_zero hi)⟩

/-- A zero mass forces the corresponding weight to vanish. -/
theorem massless_weight {m : Angles} {i : Fin 3} (hm : m i = 0) (f b : ℝ) (φ : Angles) :
    weights f b m φ i = 0 := by simp [weights, hm]

theorem zero_weight_psd {i : Fin 3} (hi : a i = 0) :
    PSD a c ↔ 0 ≤ c ∧ ∀ j, 0 ≤ a j := by
  refine ⟨fun h => ⟨by simpa [hi] using h.diag i, fun j => ?_⟩,
    fun h => nonneg_form h.2 h.1⟩
  by_cases he : i = j
  · exact (he ▸ hi).ge
  simpa [hi] using h.pair he

/-- A single zero weight is compatible with PD exactly when the shift
and both remaining weights are positive. Two zero masses exclude PD. -/
theorem zero_weight_pd {i : Fin 3} (hi : a i = 0) :
    PD a c ↔ 0 < c ∧ ∀ j, i ≠ j → 0 < a j := by
  refine ⟨fun h => ⟨by simpa [hi] using h.diag i,
    fun j hj => by simpa [hi] using h.pair hj⟩, ?_⟩
  rintro ⟨hc,ha⟩ v hv
  have hnon (j : Fin 3) : 0 ≤ a j * v j ^ 2 := by
    by_cases h : i = j
    · simp [← h, hi]
    exact mul_nonneg (ha j h).le (sq_nonneg _)
  by_cases he : ∃ j, i ≠ j ∧ v j ≠ 0
  · obtain ⟨j,hj,hv'⟩ := he
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun k _ => hnon k)
      ⟨j, Finset.mem_univ _, mul_pos (ha j hj) (sq_pos_of_ne_zero hv')⟩)
      (mul_nonneg hc.le (sq_nonneg _))
  push Not at he
  have hsum : ∑ j, v j = v i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => he j hj.symm)
  have hn : v i ≠ 0 := by
    intro h
    apply hv
    ext j
    by_cases hj : i = j
    · exact hj ▸ h
    exact he j hj
  rw [form, hsum]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => hnon j)
    (mul_pos hc (sq_pos_of_ne_zero hn))

end Signs



/-- A stationary witness with positive masses and coupling, at unit `f` and `b`
and zero mass phases. The real number `z` is the cosine of the total angle. -/
def realized (z : ℝ) (P : Angles → ℝ → Prop) : Prop :=
  ∃ (lam ξ : ℝ) (m φ : Angles), 0 < lam ∧ (∀ i, 0 < m i) ∧
    stationary 1 1 lam ξ m 0 φ ∧ Real.cos (angle ξ 0 φ) = z ∧
    P (weights 1 1 m φ) (shift 1 lam ξ 0 φ)

/-- Each of the three curvature classes occurs at the specified cosine. -/
def allCurvatures (z : ℝ) : Prop :=
  realized z PD ∧ realized z (fun a c => PSD a c ∧ ¬ PD a c) ∧
    realized z (fun a c => ¬ PSD a c)

lemma realize_at (P : Angles → ℝ → Prop) (z lam ψ : ℝ) (m φ : Angles)
    (hlam : 0 < lam) (hm : ∀ i, 0 < m i) (hc : Real.cos ψ = z)
    (hs : ∀ i, m i * Real.sin (φ i) = 2 * lam * Real.sin ψ)
    (hp : P (fun i => m i * Real.cos (φ i)) (2 * lam * z)) :
    realized z P := by
  have he : angle (ψ + ∑ i, φ i) 0 φ = ψ := by simp [angle]
  refine ⟨lam, ψ + ∑ i, φ i, m, φ, hlam, hm, ?_, by rw [he, hc], ?_⟩
  · intro i
    simp [component, he, abs_of_pos hlam, hs i]
  · unfold weights
    simpa [shift, he, abs_of_pos hlam, hc] using hp

lemma realize_positive (P : Angles → ℝ → Prop) (x t : ℝ) (hx : 0 < x)
    (ht : Real.sin t = 0) (h : P ![x * Real.cos t, 3, 3] 3) : realized 1 P := by
  refine realize_at P 1 (3 / 2) 0 ![x, 3, 3] ![t, 0, 0] (by norm_num) ?_
    Real.cos_zero ?_ ?_
  · intro i
    fin_cases i <;> norm_num [hx]
  · intro i
    fin_cases i <;> simp [ht]
  · have he : (fun i => ![x, 3, 3] i * Real.cos (![t, 0, 0] i)) =
        ![x * Real.cos t, 3, 3] := by
      funext i
      fin_cases i <;> simp
    rw [he]
    norm_num
    exact h

lemma realize_negative (P : Angles → ℝ → Prop) (x : ℝ) (hx : 0 < x)
    (h : P (fun _ => x) (-1)) : realized (-1) P := by
  refine realize_at P (-1) (1 / 2) Real.pi (fun _ => x) 0 (by norm_num) (fun _ => hx)
    Real.cos_pi ?_ ?_
  · simp
  · norm_num
    exact h

lemma realize_zero (P : Angles → ℝ → Prop) (x t : ℝ) (hx : 0 < x)
    (ht : x * Real.sin t = 1) (h : P (fun _ => x * Real.cos t) 0) : realized 0 P := by
  refine realize_at P 0 (1 / 2) (Real.pi / 2) (fun _ => x) (fun _ => t)
    (by norm_num) (fun _ => hx) Real.cos_pi_div_two ?_ ?_
  · intro i
    norm_num [ht]
  · simpa using h

/-- For f = 1 and λ = 3/2, total angle zero gives shift three. A phase of π in the first
component flips its weight while preserving positive masses. -/
theorem stationary_cos_pos : allCurvatures 1 := by
  refine ⟨realize_positive _ 1 0 (by norm_num) Real.sin_zero ?_,
    realize_positive _ 1 Real.pi (by norm_num) Real.sin_pi ?_,
    realize_positive _ 2 Real.pi (by norm_num) Real.sin_pi ?_⟩
  all_goals norm_num [pd_iff, psd_iff]

/-- For f = 1 and λ = 1/2, total angle π gives shift minus one. Equal masses four, three and
two give the three cases in order. -/
theorem stationary_cos_neg : allCurvatures (-1) := by
  refine ⟨realize_negative _ 4 (by norm_num) ?_, realize_negative _ 3 (by norm_num) ?_,
    realize_negative _ 2 (by norm_num) ?_⟩
  all_goals norm_num [pd_iff, psd_iff]

/-- For f = 1 and λ = 1/2, total angle π/2 gives zero shift.
All three stationary equations balance a nonzero sine term. -/
theorem stationary_cos_zero : allCurvatures 0 := by
  have hs : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨realize_zero _ (Real.sqrt 2) (Real.pi / 4) (by positivity) ?_ ?_,
    realize_zero _ 1 (Real.pi / 2) (by norm_num) ?_ ?_,
    realize_zero _ (Real.sqrt 2) (Real.pi - Real.pi / 4) (by positivity) ?_ ?_⟩
  all_goals
    norm_num [Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_four,
      Real.cos_pi_div_four, mul_neg, hs, pd_iff, psd_iff]




/-- Opposite shifts in the first two angles preserve the potential but violate
the balance equations arbitrarily close to the equal-angle point. -/
theorem flat_not_min :
    let φ : Fin 3 → ℝ := fun _ => Real.pi / 2
    ¬ IsLocalMin (shiftedPotential 1 1 (1 / 2) (Real.pi / 2 + ∑ i, φ i) (fun _ => 1) 0) φ := by
  intro φ hmin
  let V := shiftedPotential 1 1 (1 / 2) (Real.pi / 2 + ∑ i, φ i) (fun _ => 1) 0
  let p : ℝ → Fin 3 → ℝ := fun t i =>
    if i = 0 then Real.pi / 2 - t else if i = 1 then Real.pi / 2 + t else Real.pi / 2
  have hp : Continuous p := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [p] <;> fun_prop
  have hp0 : p 0 = φ := by ext i; simp [p, φ]
  have hval (t : ℝ) : V (p t) = V φ := by
    have hsum : ∑ i, p t i = ∑ i, φ i := by
      simp [Fin.sum_univ_three, p, φ]
      ring
    simp only [V, shiftedPotential, hsum]
    simp [Fin.sum_univ_three, p, φ, Real.cos_add, Real.cos_sub]
  have h : ∀ᶠ y in 𝓝 φ, V φ ≤ V y := hmin
  have htend : Tendsto p (𝓝[>] 0) (𝓝 φ) := by
    rw [← hp0]
    exact hp.continuousAt.continuousWithinAt
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < Real.pi :=
    eventually_mem_nhdsWithin.and ((eventually_lt_nhds Real.pi_pos).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, ⟨ht, htπ⟩, hnear⟩ := (hsmall.and (htend.eventually h.eventually_nhds)).exists
  have hmin' : IsLocalMin V (p t) := by
    change ∀ᶠ y in 𝓝 (p t), V (p t) ≤ V y
    rwa [hval]
  have hbal := shiftedPotential_balance_of_localMin hmin'
  have heq : Real.cos t = 1 := by
    simpa [p, Real.sin_pi_div_two_sub] using (hbal 0).trans (hbal 2).symm
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl htπ.le ht
  exact hlt.ne (heq.trans Real.cos_zero.symm)


/-- The nonminimum above is stationary with zero quadratic form. -/
theorem flat_stationary :
    let φ : Angles := fun _ => Real.pi / 2
    let ξ := Real.pi / 2 + ∑ i, φ i
    stationary 1 1 (1/2) ξ (fun _ => 1) 0 φ ∧
    weights 1 1 (fun _ => 1) φ = 0 ∧ shift 1 (1/2) ξ 0 φ = 0 := by
  intro φ ξ
  have he : angle ξ 0 φ = Real.pi / 2 := by simp [angle, ξ]
  norm_num [stationary, component, shift, he, weights, funext_iff, φ]

/-- At f = 0 a local minimum can have a singular Hessian. -/
theorem minimum_without_pd (b lam ξ : ℝ) (m α φ : Angles) :
    IsLocalMin (shiftedPotential 0 b lam ξ m α) φ ∧
      ¬ PD (weights 0 b m φ) (shift 0 lam ξ α φ) := by
  obtain ⟨hl, _, hw, hs⟩ := zero_scale b lam ξ m α φ
  rw [hw, hs, zero_shift_pd]
  exact ⟨hl, fun h => (lt_irrefl _ (h 0))⟩

section OffDiagonal


open T001_96
open scoped Matrix Matrix.Norms.Operator
open NormedSpace

set_option backward.isDefEq.respectTransparency false in
/-- For a complex multiple of a Hermitian generator the determinant of its
exponential follows by diagonalizing the generator. -/
lemma det_exp_hermitian_smul (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian) (z : ℂ) :
    (exp (z • H)).det = Complex.exp (z * H.trace) := by
  let U := hH.eigenvectorUnitary
  let c := Unitary.conjStarAlgAut ℂ _ U
  have hc : Continuous c := by
    change Continuous (fun X => (U : Matrix (Fin 3) (Fin 3) ℂ) * X * star U.val)
    fun_prop
  rw [hH.spectral_theorem, ← map_smul]
  erw [← map_exp c hc]
  rw [Unitary.conjStarAlgAut_apply,
    Matrix.det_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    ← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.det_diagonal, Matrix.trace_diagonal,
    Finset.mul_sum, Complex.exp_sum]
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]

/-- Every off-diagonal Hermitian generator is traceless, so this path
leaves the determinant term unchanged for every time. -/
lemma det_offDiag_exp (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian)
    (h0 : ∀ i, H i i = 0) (t : ℝ) :
    (exp (t • (Complex.I • H))).det = 1 := by
  have htr : H.trace = 0 := by simp [Matrix.trace, h0]
  rw [← Complex.coe_smul, smul_smul, det_exp_hermitian_smul H hH, htr, mul_zero,
    Complex.exp_zero]

/-- The perturbed vacuum stays on the unitary group. -/
lemma vacuum_mul_exp_unitary (θ : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : H.IsHermitian) (t : ℝ) :
    vacuumMatrix θ * exp (t • (Complex.I • H)) ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Submonoid.mul_mem
  · rw [Matrix.mem_unitaryGroup_iff]
    have hn (i : Fin 3) : ‖unitPhase (θ i)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp only [vacuumMatrix, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one, Matrix.diagonal_one]
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose]
    have hskew : (t • (Complex.I • H))ᴴ = -(t • (Complex.I • H)) := by
      simp [Matrix.conjTranspose_smul, hH.eq]
    rw [hskew, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • (Complex.I • H))).neg_right,
      add_neg_cancel, exp_zero]

/-- Differentiate the real trace against a fixed matrix along an exponential curve. -/
lemma hasDerivAt_trace_exp (D X : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (D * exp (s • X)).trace.re)
      ((D * X) * exp (t • X)).trace.re t := by
  let L := Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap
  rw [mul_assoc]
  exact L.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_exp_smul_const' X t).const_mul D)

/-- The diagonal phases add in the product of the mass and vacuum matrices. -/
lemma mass_mul_vacuum (m α φ : Fin 3 → ℝ) :
    massMatrix m α * vacuumMatrix (φ - α) = massMatrix m φ := by
  simp only [massMatrix, vacuumMatrix, Matrix.diagonal_mul_diagonal, mul_assoc,
    ← unitPhase_add, Pi.sub_apply, add_sub_cancel]

/-- Only the real mass trace can vary with time. -/
lemma offDiag_curve (f b lam ξ : ℝ) (m α φ : Fin 3 → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian) (h0 : ∀ i, H i i = 0) (t : ℝ) :
    matrixPotential f b lam ξ (massMatrix m α)
      (vacuumMatrix (φ - α) * exp (t • (Complex.I • H))) =
    -(b * f ^ 2) * (massMatrix m φ * exp (t • (Complex.I • H))).trace.re -
      2 * |lam| * f ^ 4 * (unitPhase (-ξ) * (vacuumMatrix (φ - α)).det).re := by
  simp only [matrixPotential, Matrix.det_mul, det_offDiag_exp H hH h0, mul_one, ← mul_assoc,
    mass_mul_vacuum, Matrix.trace_add, Matrix.trace_conjTranspose, Complex.add_re,
    Complex.star_def, Complex.conj_re]
  ring

lemma offDiag_deriv (f b lam ξ : ℝ) (m α φ : Fin 3 → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian) (h0 : ∀ i, H i i = 0) :
    deriv (fun t : ℝ => matrixPotential f b lam ξ (massMatrix m α)
      (vacuumMatrix (φ - α) * exp (t • (Complex.I • H)))) =
    fun t : ℝ => -(b * f ^ 2) *
      (massMatrix m φ * (Complex.I • H) * exp (t • (Complex.I • H))).trace.re := by
  simp only [offDiag_curve f b lam ξ m α φ H hH h0]
  funext t
  exact (((hasDerivAt_trace_exp (massMatrix m φ) (Complex.I • H) t).const_mul
    (-(b * f ^ 2))).sub_const _).deriv

/-- The off-diagonal first variation vanishes at every diagonal field. -/
theorem offDiag_first_deriv (f b lam ξ : ℝ) (m α φ : Fin 3 → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian) (h0 : ∀ i, H i i = 0) :
    deriv (fun t : ℝ => matrixPotential f b lam ξ (massMatrix m α)
      (vacuumMatrix (φ - α) * exp (t • (Complex.I • H)))) 0 = 0 := by
  rw [offDiag_deriv f b lam ξ m α φ H hH h0]
  simp [massMatrix, Matrix.trace, Matrix.diagonal_mul, h0]

/-- The three independent complex off-diagonal entries of a Hermitian generator
each have coefficient given by the sum of the corresponding diagonal weights. -/
def offDiagForm (a : Fin 3 → ℝ) (H : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (a 0 + a 1) * ‖H 0 1‖ ^ 2 + (a 0 + a 2) * ‖H 0 2‖ ^ 2 + (a 1 + a 2) * ‖H 1 2‖ ^ 2

lemma hermitian_square_diag (H : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : H.IsHermitian) (i : Fin 3) :
    (H * H) i i = ((∑ j, ‖H i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hH.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma offDiag_trace (f b : ℝ) (m φ : Fin 3 → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian) (h0 : ∀ i, H i i = 0) :
    b * f ^ 2 * (massMatrix m φ * (H * H)).trace.re =
      offDiagForm (fun i => b * f ^ 2 * m i * Real.cos (φ i)) H := by
  have hn (i j : Fin 3) : ‖H j i‖ = ‖H i j‖ := by
    rw [← hH.apply j i, Complex.star_def, Complex.norm_conj]
  simp only [massMatrix, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    hermitian_square_diag H hH, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, sub_zero, unitPhase_re, Fin.sum_univ_three,
    h0, norm_zero, hn 0 1, hn 0 2, hn 1 2, offDiagForm]
  ring

/-- Actual second derivative of the static potential along the unitary curve
obtained by exponentiating an arbitrary off-diagonal Hermitian generator.
The determinant term is constant along this curve. -/
theorem offDiag_second_deriv (f b lam ξ : ℝ) (m α φ : Fin 3 → ℝ)
    (H : Matrix (Fin 3) (Fin 3) ℂ) (hH : H.IsHermitian) (h0 : ∀ i, H i i = 0) :
    deriv (deriv (fun t : ℝ => matrixPotential f b lam ξ (massMatrix m α)
      (vacuumMatrix (φ - α) * exp (t • (Complex.I • H))))) 0 =
      offDiagForm (fun i => b * f ^ 2 * m i * Real.cos (φ i)) H := by
  rw [offDiag_deriv f b lam ξ m α φ H hH h0,
    ((hasDerivAt_trace_exp (massMatrix m φ * (Complex.I • H)) (Complex.I • H) 0).const_mul
      (-(b * f ^ 2))).deriv, zero_smul, exp_zero, mul_one, mul_assoc, Matrix.smul_mul,
    Matrix.mul_smul H, smul_smul, Complex.I_mul_I, neg_one_smul, mul_neg,
    Matrix.trace_neg, Complex.neg_re, neg_mul_neg, offDiag_trace f b m φ H hH h0]

end OffDiagonal


section PairBounds
variable {a : Angles} {c : ℝ}

/-- The vectors eᵢ − eⱼ test all three off-diagonal coefficients already. -/
theorem offDiag_nonneg (hp : PSD a c) (H : Matrix (Fin 3) (Fin 3) ℂ) :
    0 ≤ offDiagForm a H := by
  unfold offDiagForm
  have h01 := hp.pair (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hp.pair (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hp.pair (by decide : (1 : Fin 3) ≠ 2)
  positivity

theorem offDiag_pos (hp : PD a c) (H : Matrix (Fin 3) (Fin 3) ℂ)
    (hH : H.IsHermitian) (h0 : ∀ i, H i i = 0) (hn : H ≠ 0) :
    0 < offDiagForm a H := by
  unfold offDiagForm
  have h01 := hp.pair (by decide : (0 : Fin 3) ≠ 1)
  have h02 := hp.pair (by decide : (0 : Fin 3) ≠ 2)
  have h12 := hp.pair (by decide : (1 : Fin 3) ≠ 2)
  by_cases e : H 0 1 = 0
  · by_cases g : H 0 2 = 0
    · have h : H 1 2 ≠ 0 := by
        intro he
        apply hn
        have h10 : H 1 0 = 0 := by rw [← hH.apply 1 0, e, star_zero]
        have h20 : H 2 0 = 0 := by rw [← hH.apply 2 0, g, star_zero]
        have h21 : H 2 1 = 0 := by rw [← hH.apply 2 1, he, star_zero]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h0, e, g, he, h10, h20, h21]
      positivity
    · positivity
  · positivity
end PairBounds


def hessian_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_99.hessian_entry"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1663
    lineEnd := 1670
  }
  assumptions := ["Ai:2020ptm#ASSUMP-11"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def offDiag_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_99.offDiag_second_deriv"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1640
    lineEnd := 1642
  }
  assumptions := ["Ai:2020ptm#ASSUMP-11"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_99
