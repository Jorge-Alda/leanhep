/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_17
import LeanHEP.Topics.StrongCP.Extensions.T001_104
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Finite anomaly coupling in the two-flavour vacuum

The potential in `Ai:2025quf`, clearingcomment.tex L200–209, reduces to
`−a cos u − b cos v − c cos(s−u−v)` after division by the positive factor
`f² B`. Here `a,b > 0` are the quark masses, `u,v` include the shift by θ̄/2,
`s = ξ + θ̄`, and `c = 2 |λ| f²/B`. Write `d = s−u−v` and `m = min a b`.

At a stationary point the common current is `J = a sin u = b sin v = c sin d`.
For a regular fixed sum `t = s−d`, its two branches are `±ab sin t / R(t)`,
where `R(t)² = a²+b²+2ab cos t`. Global minimization selects the positive
sign in front of this quotient. The quotient itself can have either sign.
On the zero-radius slice full stationarity requires |c sin d| ≤ a. For positive
masses this slice cannot contain a global minimum.

For `c > m` a minimizing residual lies within `arcsin(m/c)` of an even
multiple of π. On the first quadrant `min_first_quadrant_error` bounds the
absolute error of replacing `t` by `s` by `6m²/c`. Thus the hierarchy with
the down-quark mass at L203 suffices for a small error measured in units
of the lighter mass, for either mass ordering.

At `s = π`, for positive masses and `c > 0`, the minimizing radius is the projection of `ab/c` onto
`[|a−b|, a+b]`. The current is nonzero precisely when `|a−b| < ab/c < a+b`.
At equal masses the nonzero-current regime begins at `2c > a`, in agreement
with `chiral_dashen_canted_sine_branches` in the
`ChiralVacuumClassification` namespace. At equal masses the printed quotient
at π has a vanishing denominator. The unequal-mass examples below use
positive denominators, including for angles strictly below π.

In `Ai:2020ptm`, CPlimits.tex L1663–1679, the shifted two-flavour convention
uses `s = ξ + αᵤ + α_d`. The finite-coupling comparison uses the coefficient
from the potential with its factor of f⁴. Decoupling the strange quark and
linearizing the three-flavour equations are separate approximations.

Signed by `@arossia94` · `gpt-6.2-astra` · `ultra`.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_116

open Real Filter Topology LeanHEP.Topics.StrongCP.ChiralVacuumClassification

noncomputable section

/-- Both mass-weighted sines equal the anomaly contribution at a stationary point. -/
def Stationary (a b c s u v : ℝ) : Prop :=
  a * sin u = c * sin (s-u-v) ∧ b * sin v = c * sin (s-u-v)

theorem stationary_iff_derivatives (a b c s u v : ℝ) :
    Stationary a b c s u v ↔
      deriv (fun z => reducedPotential a b c s z v) u = 0 ∧
      deriv (fun z => reducedPotential a b c s u z) v = 0 := by
  have du := (((hasDerivAt_cos u).const_mul a).add_const (b * cos v)).neg.sub
    (((((hasDerivAt_id u).const_sub s).sub_const v).cos).const_mul c)
  have dv := ((((hasDerivAt_cos v).const_mul b).const_add (a * cos u))).neg.sub
    ((((hasDerivAt_id v).const_sub (s-u)).cos).const_mul c)
  have hu : deriv (fun z => reducedPotential a b c s z v) u = _ := du.deriv
  have hv : deriv (fun z => reducedPotential a b c s u z) v = _ := dv.deriv
  rw [hu, hv]
  simp only [Stationary, id_eq, mul_neg,
    mul_one, neg_neg]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem stationary_of_min {a b c s u v : ℝ}
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) : Stationary a b c s u v := by
  apply (stationary_iff_derivatives ..).mpr
  exact ⟨(show IsLocalMin (fun z => reducedPotential a b c s z v) u from
    Filter.Eventually.of_forall (fun z => h z v)).deriv_eq_zero,
    (show IsLocalMin (fun z => reducedPotential a b c s u z) v from
    Filter.Eventually.of_forall (fun z => h u z)).deriv_eq_zero⟩

theorem current_le_min {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a * sin u = b * sin v) : |a * sin u| ≤ min a b := by
  refine le_min ?_ ?_
  · simpa [abs_mul, abs_of_nonneg ha] using mul_le_mul_of_nonneg_left (abs_sin_le_one u) ha
  · rw [h]
    simpa [abs_mul, abs_of_nonneg hb] using mul_le_mul_of_nonneg_left (abs_sin_le_one v) hb

theorem residual_sine_bound {a b c s u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : Stationary a b c s u v) : |sin (s-u-v)| ≤ min a b / c := by
  have hj := current_le_min ha hb (h.1.trans h.2.symm)
  rw [h.1, abs_mul, abs_of_pos hc, mul_comm] at hj
  exact (le_div_iff₀ hc).mpr hj

/-- If |sin d| ≤ r, then d differs from an even or an odd multiple of π by at most arcsin r. -/
theorem residual_branches {d r : ℝ} (h : |sin d| ≤ r) :
    ∃ k : ℤ, ∃ ε : ℝ, |ε| ≤ arcsin r ∧ cos ε ≥ 0 ∧
      (d = ε + k * (2*π) ∨ d = π - ε + k * (2*π)) := by
  let ε := arcsin (sin d)
  have hs : sin ε = sin d := sin_arcsin (neg_one_le_sin d) (sin_le_one d)
  obtain ⟨k, hk⟩ := Real.sin_eq_sin_iff.mp hs
  refine ⟨k, ε, abs_le.mpr ⟨?_, ?_⟩, cos_nonneg_of_mem_Icc (arcsin_mem_Icc _), ?_⟩
  · simpa [ε, arcsin_neg] using monotone_arcsin (show -r ≤ sin d from (abs_le.mp h).1)
  · exact monotone_arcsin (abs_le.mp h).2
  · rcases hk with h | h <;> [left; right] <;> linarith

theorem cos_residual_pos_of_flip {a c u d : ℝ} (ha : 0 ≤ a) (hac : a < c)
    (hj : a * sin u = c * sin d) (hflip : 0 ≤ a*cos u + c*cos d) : 0 < cos d := by
  by_contra! hcos
  have hc : 0 < c := lt_of_le_of_lt ha hac
  have hx : 0 ≤ -(c * cos d) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hc.le hcos)
  have hy : -(c*cos d) ≤ a*cos u := by linarith
  have hsq := pow_le_pow_left₀ hx hy 2
  have hjsq := congrArg (fun x : ℝ => x^2) hj
  have hau := sin_sq_add_cos_sq u
  have hcd := sin_sq_add_cos_sq d
  nlinarith [congrArg (fun x : ℝ => a^2*x) hau, congrArg (fun x : ℝ => c^2*x) hcd,
    sq_lt_sq' (show -c < a by linarith) hac]

/-- At a global minimum, a coupling above the lighter mass excludes the odd branch. -/
theorem cos_residual_pos {a b c s u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : min a b < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) : 0 < cos (s-u-v) := by
  have hs := stationary_of_min h
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hc
    apply cos_residual_pos_of_flip ha hc hs.1
    have hh := h (u+π) v
    unfold reducedPotential at hh
    rw [show s-(u+π)-v = (s-u-v)-π by ring, cos_sub_pi, cos_add_pi] at hh
    linarith
  · rw [min_eq_right hba] at hc
    apply cos_residual_pos_of_flip hb hc hs.2
    have hh := h u (v+π)
    unfold reducedPotential at hh
    rw [show s-u-(v+π) = (s-u-v)-π by ring, cos_sub_pi, cos_add_pi] at hh
    linarith

theorem min_near_even_period {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : min a b < c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    ∃ k : ℤ, |s-u-v-k*(2*π)| ≤ arcsin (min a b / c) := by
  have hd := residual_sine_bound ha.le hb.le (lt_trans (lt_min ha hb) hc) (stationary_of_min h)
  obtain ⟨k, ε, he, hcos, h₁ | h₂⟩ := residual_branches hd
  · exact ⟨k, by rwa [h₁, add_sub_cancel_right]⟩
  · have hh := cos_residual_pos ha.le hb.le hc h
    rw [h₂, cos_add_int_mul_two_pi, cos_pi_sub] at hh
    linarith

/-- Dividing the source potential by its positive mass prefactor gives the normalized
two-angle problem. The anomaly coefficient here includes the factor f⁴ from the potential. -/
theorem physical_min_iff {f B : ℝ} (hf : 0 < f) (hB : 0 < B) (a b lam θ ξ x y : ℝ) :
    IsGlobalMinimizer (chiralCondensatePotential f B a b |lam| θ ξ) x y ↔
    IsGlobalMinimizer (reducedPotential a b (T001_104.strength f B lam) (ξ+θ))
      (θ/2+x) (θ/2+y) := by
  rw [isGlobalMinimizer_chiral_iff]
  have hfac (u v : ℝ) :
      reducedPotential (f^2*B*a) (f^2*B*b) (2 * |lam| * f^4) (ξ+θ) u v =
        (f^2*B) * reducedPotential a b (T001_104.strength f B lam) (ξ+θ) u v := by
    unfold reducedPotential T001_104.strength
    field_simp
  unfold IsGlobalMinimizer
  simp only [hfac, mul_le_mul_iff_right₀ (show 0 < f^2*B by positivity)]

/-- Maximum mass contribution at a prescribed sum of quark phases. -/
def radius (a b t : ℝ) : ℝ := √(a ^ 2 + b ^ 2 + 2 * a * b * cos t)

/-- Principal argument of the complex number (a + b cos t) + i b sin t. At zero its value is 0. -/
def massPhase (a b t : ℝ) : ℝ := Complex.arg ⟨a + b * cos t, b * sin t⟩

theorem radius_eq_norm (a b t : ℝ) :
    radius a b t = ‖(⟨a + b * cos t, b * sin t⟩ : ℂ)‖ := by
  rw [radius, Complex.norm_def, Complex.normSq_apply]
  congr 1
  change _ = (a + b * cos t) * (a + b * cos t) + (b * sin t) * (b * sin t)
  linear_combination -(b ^ 2) * (sin_sq_add_cos_sq t)

theorem radius_sq (a b t : ℝ) :
    radius a b t ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * cos t := by
  rw [radius_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  change (a + b * cos t) * (a + b * cos t) + (b * sin t) * (b * sin t) = _
  linear_combination b ^ 2 * (sin_sq_add_cos_sq t)

theorem radius_nonneg (a b t : ℝ) : 0 ≤ radius a b t := sqrt_nonneg _

theorem radius_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    radius a b t = 0 ↔ a = b ∧ cos t = -1 := by
  have h := radius_sq a b t
  have ht : 0 ≤ 1 + cos t := by linarith [neg_one_le_cos t]
  have hp : 0 < 2 * a * b := by positivity
  constructor
  · intro hz
    rw [hz] at h
    have hab : a = b := by nlinarith [sq_nonneg (a-b), mul_nonneg hp.le ht]
    refine ⟨hab, ?_⟩
    have hz' : (2 * a * b) * (1 + cos t) = 0 := by nlinarith [sq_nonneg (a-b)]
    linarith [(mul_eq_zero.mp hz').resolve_left hp.ne']
  · rintro ⟨rfl, ht'⟩
    rw [ht'] at h
    nlinarith [sq_nonneg (radius a a t)]

theorem massPhase_components (a b t : ℝ) :
    radius a b t * cos (massPhase a b t) = a + b * cos t ∧
    radius a b t * sin (massPhase a b t) = b * sin t := by
  rw [radius_eq_norm]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

theorem fixedSum_polar (a b t u : ℝ) :
    a * cos u + b * cos (t - u) = radius a b t * cos (u - massPhase a b t) ∧
    a * sin u - b * sin (t - u) = radius a b t * sin (u - massPhase a b t) := by
  obtain ⟨hc, hs⟩ := massPhase_components a b t
  rw [cos_sub, cos_sub, sin_sub, sin_sub]
  constructor
  · linear_combination -(cos u) * hc - (sin u) * hs
  · linear_combination -(sin u) * hc + (cos u) * hs

/-- For positive radius the stationary values of u differ from the principal argument by integer
multiples of π. On the zero-radius slice every u satisfies the fixed-sum equation. -/
theorem fixedSum_stationary_iff (a b t u : ℝ) :
    a * sin u = b * sin (t-u) ↔
      radius a b t = 0 ∨ ∃ k : ℤ, u = massPhase a b t + k * π := by
  have h := (fixedSum_polar a b t u).2
  rw [← sub_eq_zero, h, mul_eq_zero, sin_eq_zero_iff]
  constructor
  · rintro (hz | ⟨k, hk⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨k, by linarith⟩
  · rintro (hz | ⟨k, hk⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨k, by linarith⟩

/-- At fixed sum `t`, imposing the remaining current equation selects the full stationary
solutions, including the degenerate slice. Integer parity distinguishes the two regular branches. -/
theorem stationary_branches_iff (a b c s t u : ℝ) :
    (a * sin u = b * sin (t-u) ∧ a * sin u = c * sin (s-t)) ↔
      ((radius a b t = 0 ∧ a * sin u = c * sin (s-t)) ∨
       ∃ k : ℤ, u = massPhase a b t + k * π ∧
         a * sin (massPhase a b t + k * π) = c * sin (s-t)) := by
  rw [fixedSum_stationary_iff]
  constructor
  · rintro ⟨hz | ⟨k, hk⟩, h⟩
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨k, hk, hk ▸ h⟩
  · rintro (⟨hz, h⟩ | ⟨k, rfl, h⟩)
    · exact ⟨Or.inl hz, h⟩
    · exact ⟨Or.inr ⟨k, rfl⟩, h⟩

theorem fixedSum_le_radius (a b t u : ℝ) :
    a * cos u + b * cos (t-u) ≤ radius a b t := by
  rw [(fixedSum_polar a b t u).1]
  exact mul_le_of_le_one_right (radius_nonneg ..) (cos_le_one _)

theorem fixedSum_radius_attained (a b t : ℝ) :
    ∃ u : ℝ, a * cos u + b * cos (t-u) = radius a b t := by
  refine ⟨massPhase a b t, ?_⟩
  simp [(fixedSum_polar a b t (massPhase a b t)).1]

/-- Global minimization reduces exactly to minimization of the one-dimensional envelope,
together with saturation of the mass bound at the selected sum of phases. -/
theorem global_min_iff_envelope (a b c s u v : ℝ) :
    IsGlobalMinimizer (reducedPotential a b c s) u v ↔
      a * cos u + b * cos v = radius a b (u+v) ∧
      ∀ t, -(radius a b (u+v)) - c * cos (s-(u+v)) ≤
        -(radius a b t) - c * cos (s-t) := by
  have hbound (x y : ℝ) : a * cos x + b * cos y ≤ radius a b (x+y) := by
    simpa using fixedSum_le_radius a b (x+y) x
  constructor
  · intro hm
    have hcomp (t : ℝ) : reducedPotential a b c s u v ≤ -(radius a b t) - c * cos (s-t) := by
      obtain ⟨x, hx⟩ := fixedSum_radius_attained a b t
      have h := hm x (t-x)
      unfold reducedPotential at h ⊢
      rwa [hx, show s-x-(t-x) = s-t by ring] at h
    have h := hcomp (u+v)
    unfold reducedPotential at h
    rw [sub_sub] at h
    have hs : a * cos u + b * cos v = radius a b (u+v) := by linarith [hbound u v]
    refine ⟨hs, fun t => ?_⟩
    simpa [reducedPotential, sub_sub, hs] using hcomp t
  · rintro ⟨hs, hh⟩ x y
    have h := hh (x+y)
    simp only [reducedPotential, sub_sub, hs]
    linarith [hbound x y]

/-- At a global minimum with equal mass-weighted sines the product identity J R(u+v) = ab sin(u+v)
holds, including at zero radius. -/
theorem min_current_radius {a b c s u v : ℝ}
    (hmin : IsGlobalMinimizer (reducedPotential a b c s) u v)
    (hstat : a * sin u = b * sin v) :
    a * sin u * radius a b (u+v) = a * b * sin (u+v) := by
  rw [← ((global_min_iff_envelope ..).mp hmin).1, sin_add]
  linear_combination a * cos u * hstat

/-- For a > 0 and R(t) = 0, a full stationary solution at fixed t exists exactly when |c sin(s−t)| ≤
a. -/
theorem singular_stationary_exists_iff {a b : ℝ} (ha : 0 < a) (c s t : ℝ)
    (hz : radius a b t = 0) :
    (∃ u, a * sin u = b * sin (t-u) ∧ a * sin u = c * sin (s-t)) ↔
      |c * sin (s-t)| ≤ a := by
  constructor
  · rintro ⟨u, _, hu⟩
    rw [← hu, abs_mul, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (abs_sin_le_one _)
  · intro h
    obtain ⟨hl, hh⟩ := abs_le.mp h
    have hl' : -1 ≤ c * sin (s-t) / a := (le_div_iff₀ ha).2 (by linarith)
    have hh' : c * sin (s-t) / a ≤ 1 := (div_le_iff₀ ha).2 (by linarith)
    refine ⟨arcsin (c * sin (s-t) / a), (fixedSum_stationary_iff ..).2 (Or.inl hz), ?_⟩
    rw [sin_arcsin hl' hh']
    field_simp

/-- A positive quark mass excludes the degenerate slice. Every angle on that slice has the same energy, whereas
the quark currents at zero and at π/2 differ by the mass. -/
theorem min_radius_pos {a b c s u v : ℝ} (ha : 0 < a)
    (hmin : IsGlobalMinimizer (reducedPotential a b c s) u v)
    :
    0 < radius a b (u+v) := by
  by_contra! hz
  have hr := le_antisymm hz (radius_nonneg a b (u+v))
  have he := ((global_min_iff_envelope ..).mp hmin).2
  have lift (x : ℝ) : IsGlobalMinimizer (reducedPotential a b c s) x (u+v-x) := by
    apply (global_min_iff_envelope ..).2
    rw [show x+(u+v-x) = u+v by ring]
    refine ⟨?_, he⟩
    rw [(fixedSum_polar ..).1, hr, zero_mul]
  have hx (x : ℝ) : a * sin x = c * sin (s-(u+v)) := by
    simpa only [show s-x-(u+v-x) = s-(u+v) by ring] using (stationary_of_min (lift x)).1
  have h := (hx (π/2)).trans (hx 0).symm
  simp at h
  exact ha.ne' h

/-- For positive radius the global minimum takes the aligned fixed-sum branch modulo 2π. -/
theorem min_massPhase_mod_two_pi {a b c s u v : ℝ}
    (hmin : IsGlobalMinimizer (reducedPotential a b c s) u v)
    (hr : 0 < radius a b (u+v)) :
    ∃ k : ℤ, u = massPhase a b (u+v) + k * (2 * π) := by
  have h := (fixedSum_polar a b (u+v) u).1
  simp only [add_sub_cancel_left] at h
  rw [((global_min_iff_envelope ..).mp hmin).1] at h
  have hc : cos (u - massPhase a b (u+v)) = 1 := by
    apply mul_left_cancel₀ hr.ne'
    simpa using h.symm
  obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 hc
  exact ⟨k, by linarith⟩

/-- On a regular slice the two possible currents differ by a sign. This is a scalar
equation for the residual angle d after setting t = s − d. -/
theorem regular_residual_iff {a b c s t : ℝ} (hr : 0 < radius a b t) :
    (∃ u, a * sin u = b * sin (t-u) ∧ a * sin u = c * sin (s-t)) ↔
      c * sin (s-t) = a*b*sin t / radius a b t ∨
      c * sin (s-t) = -(a*b*sin t / radius a b t) := by
  have hj : a * sin (massPhase a b t) = a*b*sin t / radius a b t := by
    apply (eq_div_iff hr.ne').mpr
    linear_combination a * (massPhase_components a b t).2
  constructor
  · rintro ⟨u, hfix, hu⟩
    obtain (hz | ⟨k, hk⟩) := (fixedSum_stationary_iff ..).mp hfix
    · exact (hr.ne' hz).elim
    · have hsgn : (-1 : ℝ)^k = 1 ∨ (-1 : ℝ)^k = -1 := by
        apply abs_eq_abs.mp
        simp
      rw [← hu, hk, sin_add_int_mul_pi]
      rcases hsgn with he | ho
      · exact Or.inl (by simpa [he] using hj)
      · exact Or.inr (by simp [ho, hj])
  · rintro (h | h)
    · exact ⟨massPhase a b t, (fixedSum_stationary_iff ..).mpr (Or.inr ⟨0, by simp⟩),
        hj.trans h.symm⟩
    · refine ⟨massPhase a b t + π, (fixedSum_stationary_iff ..).mpr (Or.inr ⟨1, by simp⟩), ?_⟩
      simp [sin_add_pi, hj, h]

/-- At the antipode, the squared mass splitting and the displacement of the angle
enter the denominator through an exact sum of squares. -/
theorem radius_near_pi (a b η : ℝ) :
    radius a b (π-η)^2 = (a-b)^2 + 4*a*b*sin (η/2)^2 := by
  rw [radius_sq, cos_pi_sub, show cos η = 2 * cos (η/2)^2 - 1 by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul (η/2)]
  linear_combination -(4*a*b) * sin_sq_add_cos_sq (η/2)

/-- The reciprocal-mass expression in both sources, written with the polar radius.
At a zero radius the original real quotient is undefined. -/
theorem printed_formula_eq_radius {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ)
    (hr : 0 < radius a b t) :
    largeLambdaSineFormula a b t = a*b*sin t / radius a b t := by
  have hab : 0 < a*b := mul_pos ha hb
  have hs : 1/a^2 + 1/b^2 + 2*cos t/(a*b) = (radius a b t / (a*b))^2 := by
    rw [div_pow, radius_sq]
    field_simp
    ring
  rw [largeLambdaSineFormula, hs, sqrt_sq (div_pos hr hab).le, div_div_eq_mul_div]
  ring

/-- For positive masses at a global minimum, the exact current equals the printed expression
evaluated at u+v = s−d. -/
theorem min_printed_at_shifted_sum {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    0 < radius a b (u+v) ∧ a * sin u = largeLambdaSineFormula a b (u+v) := by
  have hr := min_radius_pos ha h
  have st := stationary_of_min h
  refine ⟨hr, ?_⟩
  rw [printed_formula_eq_radius ha hb _ hr, eq_div_iff hr.ne']
  exact min_current_radius h (st.1.trans st.2.symm)

lemma crossover_radius_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    |a - b| ≤ radius a b t ∧ radius a b t ≤ a + b := by
  have hsq := radius_sq a b t
  have hp : 0 ≤ radius a b t := sqrt_nonneg _
  have hab : 0 < 2 * a * b := by positivity
  constructor
  · rw [← sq_le_sq₀ (abs_nonneg _) hp, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos t) hab.le]
  · rw [← sq_le_sq₀ hp (by positivity : 0 ≤ a + b)]
    nlinarith [mul_le_mul_of_nonneg_left (cos_le_one t) hab.le]

lemma crossover_radius_attained {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : |a - b| ≤ r) (hu : r ≤ a + b) : ∃ t, radius a b t = r := by
  let x := (r ^ 2 - a ^ 2 - b ^ 2) / (2 * a * b)
  have hab : 0 < 2 * a * b := by positivity
  have hr := (abs_nonneg (a-b)).trans hl
  have h₁ := (sq_le_sq₀ (abs_nonneg _) hr).mpr hl
  rw [sq_abs] at h₁
  have h₂ := (sq_le_sq₀ hr (by positivity : 0 ≤ a+b)).mpr hu
  have hx : -1 ≤ x ∧ x ≤ 1 :=
    ⟨(le_div_iff₀ hab).mpr (by nlinarith), (div_le_iff₀ hab).mpr (by nlinarith)⟩
  refine ⟨arccos x, ?_⟩
  have hsq := radius_sq a b (arccos x)
  rw [cos_arccos hx.1 hx.2, mul_comm (2*a*b) x,
    show x * (2*a*b) = r^2 - a^2 - b^2 from div_mul_cancel₀ _ hab.ne'] at hsq
  nlinarith [show 0 ≤ radius a b (arccos x) from sqrt_nonneg _]

lemma crossover_envelope_le_iff {a b c q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hq : q * c = a * b) (t v : ℝ) :
    -radius a b t - c * cos (π-t) ≤ -radius a b v - c * cos (π-v) ↔
      (radius a b t-q)^2 ≤ (radius a b v-q)^2 := by
  have hid : (2*a*b) * ((-radius a b t - c * cos (π-t)) -
      (-radius a b v - c * cos (π-v))) =
      c * ((radius a b t-q)^2 - (radius a b v-q)^2) := by
    rw [cos_pi_sub, cos_pi_sub]
    linear_combination -c * radius_sq a b t +
      c * radius_sq a b v + 2 * (radius a b t - radius a b v) * hq
  have hab : 0 < 2 * a * b := by positivity
  have hsign {k z : ℝ} (hk : 0 < k) : k*z ≤ 0 ↔ z ≤ 0 :=
    ⟨fun hz => nonpos_of_mul_nonpos_right hz hk, mul_nonpos_of_nonneg_of_nonpos hk.le⟩
  rw [← sub_nonpos, ← hsign hab, hid, hsign hc, sub_nonpos]

lemma squared_distance_projection (l h q r : ℝ) (hl : l ≤ r) (hu : r ≤ h) :
    let m := max l (min h q)
    (m-q)^2 ≤ (r-q)^2 ∧ ((r-q)^2 ≤ (m-q)^2 → r=m) := by
  dsimp only
  rcases le_or_gt q l with hq | hq
  · rw [min_eq_right (hq.trans (hl.trans hu)), max_eq_left hq]
    rw [sq_le_sq₀ (by linarith) (by linarith), sq_le_sq₀ (by linarith) (by linarith)]
    constructor
    · linarith
    · intro he
      linarith
  · rcases le_or_gt q h with hqh | hqh
    · rw [min_eq_right hqh, max_eq_right hq.le, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact ⟨sq_nonneg _, fun hh => by nlinarith [sq_nonneg (r-q)]⟩
    · rw [min_eq_left hqh.le, max_eq_right (hl.trans hu), ← neg_sq (h-q), ← neg_sq (r-q)]
      rw [sq_le_sq₀ (by linarith) (by linarith), sq_le_sq₀ (by linarith) (by linarith)]
      constructor
      · linarith
      · intro he
        linarith

/-- For positive masses and coupling at π, the minimizing radius is the projection of ab/c onto the
interval of attainable radii. -/
theorem pi_envelope_min_iff {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (t : ℝ) :
    (∀ v, -radius a b t - c * cos (π-t) ≤ -radius a b v - c * cos (π-v)) ↔
      radius a b t = max |a-b| (min (a+b) (a*b/c)) := by
  let q := a*b/c
  let m := max |a-b| (min (a+b) q)
  have hq : q*c = a*b := div_mul_cancel₀ _ hc.ne'
  have hinterval := crossover_radius_bounds ha hb
  have hends : |a-b| ≤ a+b := (hinterval t).1.trans (hinterval t).2
  obtain ⟨v₀, hv₀⟩ := crossover_radius_attained ha hb
    (show |a-b| ≤ m from le_max_left ..) (max_le hends (min_le_left ..))
  have hproj (v : ℝ) := squared_distance_projection |a-b| (a+b) q (radius a b v)
    (hinterval v).1 (hinterval v).2
  constructor
  · intro hm
    have h := (crossover_envelope_le_iff ha hb hc hq t v₀).mp (hm v₀)
    rw [hv₀] at h
    exact (hproj t).2 h
  · intro ht v
    apply (crossover_envelope_le_iff ha hb hc hq t v).mpr
    rw [ht]
    exact (hproj v).1

/-- At π with positive masses and coupling, the squared current at each minimizing sum factors into
two distances in squared radius. It vanishes at the endpoints of the attainable interval. -/
theorem pi_min_current_sq {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : ∀ v, -radius a b t - c * cos (π-t) ≤ -radius a b v - c * cos (π-v)) :
    let r := max |a-b| (min (a+b) (a*b/c))
    (2*a*b)^2 * (c*sin (π-t))^2 = c^2 * ((a+b)^2-r^2) * (r^2-(a-b)^2) := by
  dsimp only
  rw [← (pi_envelope_min_iff ha hb hc t).mp hm, radius_sq a b t, sin_pi_sub]
  linear_combination 4*a^2*b^2*c^2 * sin_sq_add_cos_sq t

theorem error_phase_shift {s d q : ℝ} (hcos : 0 ≤ cos d) (hsin : |sin d| ≤ q) :
    |sin (s - d) - sin s| ≤ 2*q ∧ |cos (s - d) - cos s| ≤ 2*q := by
  have hc : |cos d - 1| ≤ q := by
    apply le_trans _ hsin
    apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq d, mul_nonneg hcos (sub_nonneg.mpr (Real.cos_le_one d))]
  have prod {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ q) : |x*y| ≤ q := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans (by simpa using hy)
  constructor
  · rw [Real.sin_sub]
    calc
      _ = |sin s * (cos d - 1) - cos s * sin d| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ 2*q := by linarith [prod (Real.abs_sin_le_one s) hc, prod (Real.abs_cos_le_one s) hsin]
  · rw [Real.cos_sub]
    calc
      _ = |cos s * (cos d - 1) + sin s * sin d| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2*q := by linarith [prod (Real.abs_cos_le_one s) hc, prod (Real.abs_sin_le_one s) hsin]

theorem error_radius_change {a b s t : ℝ} (hb : 0 ≤ b) :
    |radius a b t - radius a b s| ≤ b*(|cos t - cos s| + |sin t - sin s|) := by
  let z (x : ℝ) : ℂ := ⟨a + b*cos x, b*sin x⟩
  have hr (x : ℝ) : radius a b x = ‖z x‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    unfold radius
    congr 1
    change a^2+b^2+2*a*b*cos x = (a+b*cos x)^2+(b*sin x)^2
    linear_combination -(b^2)*Real.sin_sq_add_cos_sq x
  rw [hr, hr]
  calc
    _ ≤ ‖z t-z s‖ := abs_norm_sub_norm_le _ _
    _ ≤ _ := Complex.norm_le_abs_re_add_abs_im _
    _ = _ := by
      change |(a+b*cos t) - (a+b*cos s)| + |b*sin t-b*sin s| = _
      rw [show (a+b*cos t) - (a+b*cos s) = b*(cos t-cos s) by ring, ← mul_sub]
      rw [abs_mul, abs_mul, abs_of_nonneg hb, mul_add]

theorem error_radius_comm (a b t : ℝ) : radius a b t = radius b a t := by
  unfold radius
  congr 1
  ring

/-- For positive masses and coupling, the residual and current hypotheses give an absolute
current-error bound proportional to 1/R(s) wherever R(s) > 0. -/
theorem current_error_of_radius_pos {a b c s d J : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hrpos : 0 < radius a b s) (hd : 0 ≤ cos d)
    (hsin : |sin d| ≤ min a b / c) (hJ : |J| ≤ min a b)
    (hcurrent : J * radius a b (s-d) = a*b*sin (s-d)) :
    |J - a*b*sin s / radius a b s| ≤
      6*a*b*(min a b) / (c * radius a b s) := by
  let m := min a b
  let q := m / c
  let r := radius a b s
  let t := radius a b (s-d)
  have hm : 0 ≤ m := le_min ha.le hb.le
  have hq : 0 ≤ q := div_nonneg hm hc.le
  change 0 < r at hrpos
  obtain ⟨hsind, hcosd⟩ := error_phase_shift (s := s) hd hsin
  have hchange : |t-r| ≤ m*(|cos (s-d) - cos s| + |sin (s-d) - sin s|) := by
    rcases le_total a b with hab | hba
    · change |radius a b (s-d) - radius a b s| ≤ min a b * _
      rw [min_eq_left hab, error_radius_comm a b (s-d), error_radius_comm a b s]
      exact error_radius_change ha.le
    · change |radius a b (s-d) - radius a b s| ≤ min a b * _
      rw [min_eq_right hba]
      exact error_radius_change hb.le
  have hgap : |t-r| ≤ 4*m*q := by
    refine hchange.trans ?_
    have hΔ : |cos (s-d) - cos s| + |sin (s-d) - sin s| ≤ 4*q := by
      change |cos (s-d) - cos s| + |sin (s-d) - sin s| ≤ 4*(min a b/c)
      linarith
    linarith only [mul_le_mul_of_nonneg_left hΔ hm]
  have herr : |J*r - a*b*sin s| ≤ m*(4*m*q) + (a*b)*(2*q) := by
    calc
      _ = |J*(r-t) + (a*b)*(sin (s-d)-sin s)| := by
        congr 1
        change J*t = a*b*sin (s-d) at hcurrent
        linarith only [hcurrent]
      _ ≤ _ := abs_add_le _ _
      _ = |J| * |t-r| + (a*b)*|sin (s-d)-sin s| := by
        rw [abs_mul, abs_sub_comm r t, abs_mul, abs_of_nonneg (mul_nonneg ha.le hb.le)]
      _ ≤ _ := add_le_add (mul_le_mul hJ hgap (abs_nonneg _) hm)
        (mul_le_mul_of_nonneg_left hsind (mul_nonneg ha.le hb.le))
  have hmab : m*m ≤ a*b := mul_le_mul (min_le_left _ _) (min_le_right _ _) hm ha.le
  change |J - a*b*sin s/r| ≤ 6*a*b*m/(c*r)
  rw [sub_div' hrpos.ne', abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos]
  calc
    _ ≤ _ := herr
    _ ≤ 6*a*b*q := by nlinarith only [mul_le_mul_of_nonneg_right hmab hq]
    _ = _ := by dsimp [q]; field_simp

/-- Let m be the lighter of two positive masses and take c > 0. For cos s, cos d ≥ 0, |sin d| ≤ m/c
and |J| ≤ m, the shifted current identity gives an absolute error at most 6m²/c. -/
theorem firstQuadrant_current_error {a b c s d J : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hs : 0 ≤ cos s) (hd : 0 ≤ cos d)
    (hsin : |sin d| ≤ min a b / c) (hJ : |J| ≤ min a b)
    (hcurrent : J * radius a b (s-d) = a*b*sin (s-d)) :
    |J - a*b*sin s / radius a b s| ≤ 6*(min a b)^2 / c := by
  let m := min a b
  let r := radius a b s
  have hm : 0 ≤ m := le_min ha.le hb.le
  have hq : 0 ≤ m/c := div_nonneg hm hc.le
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrs : r ^ 2 = _ := radius_sq a b s
  have hrab : a^2+b^2 ≤ r^2 := by
    rw [hrs]
    linarith [mul_nonneg (mul_nonneg ha.le hb.le) hs]
  have har : a ≤ r := (sq_le_sq₀ ha.le hr).mp (by nlinarith [sq_nonneg b])
  have hbr : b ≤ r := (sq_le_sq₀ hb.le hr).mp (by nlinarith [sq_nonneg a])
  have hrpos : 0 < r := ha.trans_le har
  have hab : a*b/r ≤ m := by
    apply (div_le_iff₀ hrpos).mpr
    rcases le_total a b with hab | hba
    · change a*b ≤ min a b*r
      rw [min_eq_left hab]
      gcongr
    · change a*b ≤ min a b*r
      rw [min_eq_right hba, mul_comm b r]
      gcongr
  calc
    _ ≤ _ := current_error_of_radius_pos ha hb hc hrpos hd hsin hJ hcurrent
    _ = 6*(a*b/r)*(m/c) := by change 6*a*b*m/(c*r) = _; ring
    _ ≤ 6*m*(m/c) := mul_le_mul_of_nonneg_right (by linarith) hq
    _ = _ := by change 6*m*(m/c) = 6*m^2/c; ring

/-- Mass parameter used in the examples near π with the second mass fixed to one. -/
def puncturedMass (c s : ℝ) : ℝ := -(c * cos s) / radius 1 c (s - π / 2)

theorem punctured_minimizer {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ sin s) :
    let a := puncturedMass c s
    let v := massPhase 1 c (s - π / 2)
    IsGlobalMinimizer (reducedPotential a 1 c s) (π / 2) v ∧
      c * sin (s - π / 2 - v) = a := by
  let L := radius 1 c (s - π / 2)
  let a := puncturedMass c s
  let v := massPhase 1 c (s - π / 2)
  change IsGlobalMinimizer (reducedPotential a 1 c s) (π / 2) v ∧
    c * sin (s - π / 2 - v) = a
  have hsq := radius_sq 1 c (s-π/2)
  rw [cos_sub_pi_div_two] at hsq
  change L ^ 2 = _ at hsq
  have hL : 0 < L := by
    have := radius_nonneg 1 c (s-π/2)
    change 0 ≤ L at this
    nlinarith [mul_nonneg hc.le hs]
  have ha : a*L = -(c * cos s) := div_mul_cancel₀ _ hL.ne'
  obtain ⟨hb, hj⟩ := fixedSum_polar 1 c (s-π/2) v
  change _ = L * cos (v-v) at hb
  change _ = L * sin (v-v) at hj
  simp only [sub_self, sin_zero, cos_zero, mul_one, mul_zero, one_mul] at hb hj
  constructor
  · intro x y
    have ht := fixedSum_le_radius 1 c (s-x) y
    have hr := radius_sq 1 c (s-x)
    rw [cos_sub] at hr
    have hcmp : a*cos x + radius 1 c (s-x) ≤ L := by
      apply (mul_le_mul_iff_left₀ hL).mp
      nlinarith only [sq_nonneg (radius 1 c (s-x)-L), hr, hsq,
        mul_nonneg (mul_nonneg hc.le hs) (sub_nonneg.mpr (sin_le_one x)),
        congrArg (fun z : ℝ => z * cos x) ha]
    simp only [reducedPotential, cos_pi_div_two, mul_zero, zero_add, one_mul]
    linarith
  · have hpol := (fixedSum_polar 1 c (s-π/2) 0).2
    change _ = L * sin (0-v) at hpol
    simp only [sin_zero, mul_zero, sub_zero, sin_sub_pi_div_two, zero_sub, sin_neg] at hpol
    apply mul_right_cancel₀ hL.ne'
    nlinarith only [ha, hpol, congrArg (fun z : ℝ => z*L) hj]

lemma puncturedMass_pi (c : ℝ) :
    puncturedMass c π = c / √(1+c^2) := by
  simp [puncturedMass, radius, cos_sub_pi_div_two]

theorem pi_mass_bounds {c : ℝ} (hc : 1 ≤ c) :
    0 < puncturedMass c π ∧ puncturedMass c π < 1 ∧
    (1-puncturedMass c π)*c^2 ≤ 1 ∧ 1/2 ≤ puncturedMass c π := by
  let L := √(1+c^2)
  let a := puncturedMass c π
  change 0 < a ∧ a < 1 ∧ (1-a)*c^2 ≤ 1 ∧ 1/2 ≤ a
  have hp : 0 < c := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  have hsq : L^2 = 1+c^2 := sq_sqrt (by positivity)
  have he : a = c/L := puncturedMass_pi c
  have haL : a*L = c := by rw [he, div_mul_cancel₀ _ hL.ne']
  have ha1 : a < 1 := by rw [he, div_lt_one hL]; nlinarith
  have hgap : (1-a)*(L*(L+c)) = 1 := by
    linear_combination hsq - (L+c)*haL
  have hh : c^2 ≤ L*(L+c) := by nlinarith [mul_pos hL hp]
  refine ⟨he ▸ div_pos hp hL, ha1,
    (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ha1.le)).trans hgap.le, ?_⟩
  rw [he, le_div_iff₀ hL]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by linarith : 0 ≤ c + 1)]

/-- For c ≥ 1 and s = π, the mass a = c/√(1+c²) with b = 1 gives a global minimizer with current at
least 1/2. The unequal-mass source quotient vanishes there. -/
theorem unequal_mass_pi_counterexample (c : ℝ) (hc : 1 ≤ c) :
    let a := puncturedMass c π
    let v := massPhase 1 c (π-π/2)
    a = c / √(1+c^2) ∧ 0 < a ∧ a < 1 ∧ (1-a)*c^2 ≤ 1 ∧
    IsGlobalMinimizer (reducedPotential a 1 c π) (π/2) v ∧
    c * sin (π-π/2-v) = a ∧ 1/2 ≤ a ∧ largeLambdaSineFormula a 1 π = 0 := by
  obtain ⟨hm,hj⟩ := punctured_minimizer (s := π) (lt_of_lt_of_le zero_lt_one hc) (by simp)
  obtain ⟨hpos,hlt,hgap,hhalf⟩ := pi_mass_bounds hc
  exact ⟨puncturedMass_pi c,hpos,hlt,hgap,hm,hj,hhalf,largeLambdaSineFormula_at_pi ..⟩

/-- At fixed normalized anomaly strength `c ≥ 1`, every left neighborhood of π contains
an unequal-mass global minimum for which the absolute error exceeds one quarter.
The splitting from unit mass is less than `2/c²`. -/
theorem punctured_unequal_mass_counterexample (c : ℝ) (hc : 1 ≤ c) (ε : ℝ) (hε : 0 < ε) :
    ∃ s a v : ℝ, π - ε < s ∧ s < π ∧ 0 < a ∧ a < 1 ∧ (1-a)*c^2 < 2 ∧
      IsGlobalMinimizer (reducedPotential a 1 c s) (π/2) v ∧
      c * sin (s-π/2-v) = a ∧ 1/4 < |c * sin (s-π/2-v) - largeLambdaSineFormula a 1 s| := by
  let L := √(1+c^2)
  let A := puncturedMass c
  have hp : 0 < c := by linarith
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨ha0, ha1, hgap, hhalf⟩ := pi_mass_bounds hc
  change 0 < A π at ha0
  change A π < 1 at ha1
  have ha4 : 1/4 < A π := lt_of_lt_of_le (by norm_num) hhalf
  have hgapπ : (1-A π)*c^2 < 2 := lt_of_le_of_lt hgap (by norm_num)
  have hden : radius 1 c (π-π/2) ≠ 0 := by
    simpa [radius, cos_sub_pi_div_two] using hL.ne'
  have hAc : ContinuousAt A π := by
    have hn : ContinuousAt (fun s : ℝ => -(c * cos s)) π := by fun_prop
    have hd : ContinuousAt (fun s : ℝ => radius 1 c (s-π/2)) π := by
      unfold radius
      fun_prop
    exact hn.div hd hden
  have hrad : √(1 / A π ^ 2 + 1 / (1:ℝ) ^ 2 + 2 * cos π / (A π * 1)) ≠ 0 := by
    apply (sqrt_pos.2 (lt_of_le_of_ne (largeLambda_radicand_nonneg ha0 zero_lt_one π) _)).ne'
    intro hz
    exact ha1.ne ((largeLambda_radicand_eq_zero_iff ha0 zero_lt_one π).1 hz.symm).1
  have hprinted : ContinuousAt (fun s => largeLambdaSineFormula (A s) 1 s) π := by
    have hd : ContinuousAt (fun s => √(1 / A s ^ 2 + 1 / (1:ℝ) ^ 2 +
        2 * cos s / (A s * 1))) π := by
      fun_prop (disch := positivity)
    exact continuous_sin.continuousAt.div hd hrad
  have hem : ∀ᶠ s in 𝓝 π, 0 < A s ∧ A s < 1 ∧ (1-A s)*c^2 < 2 ∧
        1/4 < A s - largeLambdaSineFormula (A s) 1 s := by
    have hg : ContinuousAt (fun s => (1-A s)*c^2) π := by fun_prop
    have he := hAc.sub hprinted
    have hv : 1/4 < A π - largeLambdaSineFormula (A π) 1 π := by
      simpa [largeLambdaSineFormula_at_pi] using ha4
    filter_upwards [hAc.tendsto.eventually_const_lt ha0, hAc.tendsto.eventually_lt_const ha1,
      hg.tendsto.eventually_lt_const hgapπ, he.tendsto.eventually_const_lt hv] with s h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  have hleft : ∀ᶠ s in 𝓝[<] π, 0 < s ∧ π-ε < s ∧ s < π ∧
      0 < A s ∧ A s < 1 ∧ (1-A s)*c^2 < 2 ∧ 1/4 < A s - largeLambdaSineFormula (A s) 1 s := by
    filter_upwards [Ioo_mem_nhdsLT pi_pos, Ioo_mem_nhdsLT (show π-ε < π by linarith),
      hem.filter_mono nhdsWithin_le_nhds] with s h₁ h₂ h₃
    exact ⟨h₁.1, h₂.1, h₁.2, h₃⟩
  obtain ⟨s, hs0, hse, hsp, ha, hab, hg, he⟩ := hleft.exists
  obtain ⟨hm, hj⟩ := punctured_minimizer hp (sin_nonneg_of_nonneg_of_le_pi hs0.le hsp.le)
  refine ⟨s, A s, massPhase 1 c (s-π/2), hse, hsp, ha, hab, hg, hm, hj, ?_⟩
  rw [hj]
  exact he.trans_le (le_abs_self _)

/-- For positive masses, c > min(a,b) and R(s) > 0, the absolute error at a global minimum is at
most 6ab min(a,b)/(c R(s)). -/
theorem min_error_of_radius_pos {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : min a b < c) (hr : 0 < radius a b s)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    |a * sin u - largeLambdaSineFormula a b s| ≤
      6 * a * b * min a b / (c * radius a b s) := by
  let d := s-u-v
  have hc' := lt_trans (lt_min ha hb) hc
  have hs := stationary_of_min h
  have hj := hs.1.trans hs.2.symm
  rw [printed_formula_eq_radius ha hb _ hr]
  apply current_error_of_radius_pos (d := d) ha hb hc' hr
    (cos_residual_pos ha.le hb.le hc h).le (residual_sine_bound ha.le hb.le hc' hs)
    (current_le_min ha.le hb.le hj)
  simpa only [show s-d = u+v by dsimp [d]; ring] using min_current_radius h hj

/-- For positive masses and c > min(a,b), the first-quadrant error bound at a global minimum holds
throughout the region cos s ≥ 0. -/
theorem min_first_quadrant_error {a b c s u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : min a b < c) (hs : 0 ≤ cos s)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    |a * sin u - largeLambdaSineFormula a b s| ≤ 6 * (min a b)^2 / c := by
  have hr : 0 < radius a b s := by unfold radius; positivity
  have st := stationary_of_min h
  have hj := st.1.trans st.2.symm
  have hc' := lt_trans (lt_min ha hb) hc
  rw [printed_formula_eq_radius ha hb _ hr]
  apply firstQuadrant_current_error (d := s-u-v) ha hb hc' hs
    (cos_residual_pos ha.le hb.le hc h).le (residual_sine_bound ha.le hb.le hc' st)
    (current_le_min ha.le hb.le hj)
  simpa only [show s-(s-u-v) = u+v by ring] using min_current_radius h hj

/-- In the variables of clearingcomment.tex L200–209 the coefficient is
c = 2 |λ| f²/B. The mass named at L203 provides a sufficient bound since min(a,b) ≤ b. -/
theorem physical_first_quadrant_error {f B a b lam θ ξ x y : ℝ}
    (hf : 0 < f) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) (hlam : 0 < |lam|)
    (hscale : min a b < T001_104.strength f B lam) (hs : 0 ≤ cos (ξ+θ))
    (h : IsGlobalMinimizer (chiralCondensatePotential f B a b |lam| θ ξ) x y) :
    |a * sin (θ/2+x) - largeLambdaSineFormula a b (ξ+θ)| ≤
      3 * B * (min a b)^2 / (|lam| * f^2) := by
  have hm := (physical_min_iff hf hB ..).mp h
  refine (min_first_quadrant_error ha hb hscale hs hm).trans_eq ?_
  unfold T001_104.strength
  field_simp [hlam.ne', hf.ne', hB.ne']
  ring

/-- CPlimits.tex L1670–1672 uses mass-shifted angles. For positive masses at a two-flavour global
minimum, the exact positive branch takes the argument (ξ + αᵤ + α_d) − (ξ − x − y). -/
theorem quoted_two_flavour_branch {a b c ξ α β x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : IsGlobalMinimizer (reducedPotential a b c (ξ+α+β)) (x+α) (y+β)) :
    a * sin (x+α) = b * sin (y+β) ∧
    a * sin (x+α) = c * sin (ξ-x-y) ∧
    a * sin (x+α) = largeLambdaSineFormula a b ((ξ+α+β)-(ξ-x-y)) := by
  have hs := stationary_of_min h
  have hd : ξ+α+β-(x+α)-(y+β) = ξ-x-y := by ring
  have he : ξ+α+β-(ξ-x-y) = (x+α)+(y+β) := by ring
  exact ⟨hs.1.trans hs.2.symm, hd ▸ hs.1, he ▸ (min_printed_at_shifted_sum ha hb h).2⟩

/-- At π with positive masses and coupling, a phase pair is a global minimum precisely when it
saturates the mass bound and its radius is the projection of ab/c onto the attainable interval. -/
theorem pi_global_min_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (u v : ℝ) :
    IsGlobalMinimizer (reducedPotential a b c π) u v ↔
      a*cos u + b*cos v = radius a b (u+v) ∧
      radius a b (u+v) = max |a-b| (min (a+b) (a*b/c)) := by
  rw [global_min_iff_envelope, pi_envelope_min_iff ha hb hc]

/-- Small anomaly coupling can put a global minimum on the opposite residual branch. -/
theorem weak_coupling_odd_min {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hweak : 2*c ≤ a) :
    IsGlobalMinimizer (reducedPotential a a c π) 0 0 ∧ cos (π - 0 - 0) = -1 := by
  constructor
  · intro u v
    have h₀ := ((reducedPotential_dashen_aligned ha hc hweak 0 0).2).2 (by simp)
    rw [h₀]
    exact (reducedPotential_dashen_aligned ha hc hweak u v).1
  · simp

/-- At a global minimum with positive a, b, c and s = π, the current is nonzero exactly for |a−b| <
ab/c < a+b. At both thresholds it vanishes. -/
theorem pi_current_ne_zero_iff {a b c u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : IsGlobalMinimizer (reducedPotential a b c π) u v) :
    c * sin (π-u-v) ≠ 0 ↔ |a-b| < a*b/c ∧ a*b/c < a+b := by
  let q := a*b/c
  let r := max |a-b| (min (a+b) q)
  have hend : |a-b| < a+b := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsq := pi_min_current_sq ha hb hc ((global_min_iff_envelope ..).mp hm).2
  have hfactor : c * sin (π-(u+v)) ≠ 0 ↔ (a+b)^2-r^2 ≠ 0 ∧ r^2-(a-b)^2 ≠ 0 := by
    calc
      _ ↔ (2*a*b)^2 * (c*sin (π-(u+v)))^2 ≠ 0 := by simp [ha.ne', hb.ne']
      _ ↔ _ := by rw [hsq]; simp [hc.ne', r, q]
  rw [sub_sub, hfactor]
  change _ ↔ |a-b| < q ∧ q < a+b
  constructor
  · intro hn
    constructor
    · by_contra! hq
      have hr : r = |a-b| := max_eq_left ((min_le_right ..).trans hq)
      exact hn.2 (by rw [hr, sq_abs, sub_self])
    · by_contra! hq
      have hr : r = a+b := by simp [r, min_eq_left hq, max_eq_right hend.le]
      exact hn.1 (by rw [hr, sub_self])
  · rintro ⟨hl, hh⟩
    have hr : r = q := by simp [r, min_eq_right hh.le, max_eq_right hl.le]
    have hq : 0 ≤ q := (abs_nonneg _).trans hl.le
    rw [hr, ← sq_abs (a-b)]
    exact ⟨(sub_pos.mpr ((sq_lt_sq₀ hq (by positivity)).mpr hh)).ne',
      (sub_pos.mpr ((sq_lt_sq₀ (abs_nonneg _) hq).mpr hl)).ne'⟩

def physical_first_quadrant_error_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_116.physical_first_quadrant_error"
  kind := .extension
  source := ⟨"Ai:2025quf", "2511.04216v1", "clearingcomment.tex", 204, 209,
    some "eq:xi-varphiu-varphid"⟩
  assumptions := ["Ai:2025quf#ASSUMP-01", "Ai:2025quf#ASSUMP-02"]
  validityLimits := ["Ai:2025quf#LIMIT-01", "Ai:2025quf#LIMIT-02"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def min_near_even_period_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_116.min_near_even_period"
  kind := .validityLimit
  source := ⟨"Ai:2025quf", "2511.04216v1", "clearingcomment.tex", 203, 203, none⟩
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def quoted_two_flavour_branch_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_116.quoted_two_flavour_branch"
  kind := .extension
  source := ⟨"Ai:2020ptm", "2001.07152v5", "CPlimits.tex", 1670, 1673, none⟩
  validityLimits := ["Ai:2020ptm#LIMIT-08"]
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def punctured_unequal_mass_counterexample_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-08"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_116.punctured_unequal_mass_counterexample"
  kind := .extension
  source := ⟨"Ai:2020ptm", "2001.07152v5", "CPlimits.tex", 1670, 1673, none⟩
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end

end LeanHEP.Topics.StrongCP.Extensions.T001_116
