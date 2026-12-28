/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_61
import LeanHEP.Topics.StrongCP.Extensions.T001_164
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Order.Filter.AtTopBot.Interval
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Large-volume Fourier sectors of a periodic free-energy density

We consider a continuous real energy f and a continuous complex insertion g
on the circle with Boltzmann weight exp(−V f). The coordinate measures turns, so an angle θ corresponds to θ/(2π).
Real V tends to positive infinity. The reference measure is Haar probability.

The sector prescriptions follow Ai:2024cnp (arXiv:2404.16026v2),
`cpconservation.tex` L154–160 (EQ-01), L173–182 (EQ-02) and L545–553
(EQ-07). The dilute-gas weight appears at L539–542. The finite circle model,
its energy and its insertion are inputs to this extension.

At a unique minimum the normalized fixed-sector insertion converges to the
value of g there. A finite sharp sum gives the same answer when its Dirichlet
kernel is nonzero at the minimum. The finite-volume error depends on the
variation of the integrands near the minimum, an energy gap outside that
neighbourhood and a lower bound for the denominator. The proof uses continuity
and therefore also applies to a flat minimum and to a cusp.

At fixed volume, absolute summability gives ordinary Fourier reconstruction.
Cesàro summation of the numerator and denominator separately recovers every
continuous insertion. For several minima the leading denominator can cancel.
For a finite partition into one-sided power-law arcs, the largest exponent
determines the leading scale. Each side at that exponent contributes its
endpoint value multiplied by the one-sided Laplace coefficient. For a fixed
sector or sharp cutoff the resulting quotient requires a nonzero leading
denominator. We also give an exactly soluble two-well example. We compare fixed and growing volume in the ideal gas and
in the Villain-shifted Gaussian lattice sectors for character insertions.

At zero angle in the positive-activity gas, the connected global charge variance
per volume tends to zero at fixed cutoff. Removing the cutoff by Fejér
reconstruction gives −(log Z)″/V = 2κ at every positive volume, with the
angular derivative taken in radians. This comparison concerns the global observable in
Ai:2024cnp, `reply_to_recents.tex` L92 (CLAIM-03).

Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/


noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_183

open MeasureTheory Set Filter
open scoped Topology BigOperators

abbrev Circle := AddCircle (1 : ℝ)

def moment (V : ℝ) (f : Circle → ℝ) (g : Circle → ℂ) : ℂ :=
  ∫ x, Real.exp (-V * f x) • g x ∂AddCircle.haarAddCircle

def mass (V : ℝ) (f : Circle → ℝ) : ℝ :=
  ∫ x, Real.exp (-V * f x) ∂AddCircle.haarAddCircle

/-- Haar probability measure on the circle with angle measured in turns. -/
abbrev circleHaar : Measure Circle := AddCircle.haarAddCircle

lemma circle_integrable {E : Type*} [NormedAddCommGroup E] {k : Circle → E}
    (hk : Continuous k) : Integrable k circleHaar := by
  simpa only [integrableOn_univ] using hk.continuousOn.integrableOn_compact
    (μ := circleHaar) (K := (univ : Set Circle)) isCompact_univ

theorem mass_pos (V : ℝ) {f : Circle → ℝ} (hf : Continuous f) : 0 < mass V f := by
  have hw : Continuous (fun x => Real.exp (-V * f x)) := by fun_prop
  exact integral_pos_of_integrable_nonneg_ne_zero hw (circle_integrable hw)
    (fun x => (Real.exp_pos _).le) (x := (0 : Circle)) (Real.exp_ne_zero _)

lemma mass_lower {V a : ℝ} (hV : 0 ≤ V) {f : Circle → ℝ} (hf : Continuous f)
    {S : Set Circle} (hS : MeasurableSet S) (hfa : ∀ x ∈ S, f x ≤ a) :
    circleHaar.real S * Real.exp (-V * a) ≤ mass V f := by
  have hw : Continuous (fun x => Real.exp (-V * f x)) := by fun_prop
  calc
    circleHaar.real S * Real.exp (-V * a) = ∫ _ in S, Real.exp (-V * a) ∂circleHaar := by simp
    _ ≤ ∫ x in S, Real.exp (-V * f x) ∂circleHaar := by
      apply setIntegral_mono_on (integrable_const _) (circle_integrable hw).integrableOn hS
      intro x hx
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hfa x hx) (neg_nonpos.mpr hV))
    _ ≤ mass V f := setIntegral_le_integral (circle_integrable hw)
      (.of_forall fun x => (Real.exp_pos _).le)

lemma centered_moment_bound {V b ε M : ℝ} (hV : 0 ≤ V)
    {f : Circle → ℝ} {g : Circle → ℂ} {x₀ : Circle} (hf : Continuous f) (hg : Continuous g)
    {U : Set Circle} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hnear : ∀ x ∈ U, ‖g x - g x₀‖ ≤ ε) (hbound : ∀ x, ‖g x - g x₀‖ ≤ M)
    (hfar : ∀ x ∉ U, b ≤ f x) :
    ‖moment V f g - (mass V f : ℂ) * g x₀‖ ≤ mass V f * ε + Real.exp (-V * b) * M := by
  let w := fun x => Real.exp (-V * f x)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hcenter : (moment V f g - (mass V f : ℂ) * g x₀) =
      ∫ x, w x • (g x - g x₀) ∂circleHaar := by
    simp_rw [smul_sub]
    have I : Integrable (fun x => w x • g x) circleHaar := circle_integrable (hw.smul hg)
    have J : Integrable (fun x => w x • g x₀) circleHaar := circle_integrable (hw.smul continuous_const)
    rw [integral_sub I J, integral_smul_const, RCLike.real_smul_eq_coe_mul]
    rfl
  rw [hcenter]
  calc
    _ ≤ ∫ x, ‖w x • (g x - g x₀)‖ ∂circleHaar := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (w x * ε + Real.exp (-V * b) * M) ∂circleHaar := by
      apply integral_mono (circle_integrable (hw.smul (hg.sub continuous_const)).norm)
        (circle_integrable ((hw.mul continuous_const).add continuous_const))
      intro x
      change ‖w x • (g x - g x₀)‖ ≤ w x * ε + Real.exp (-V * b) * M
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ w x from (Real.exp_pos _).le)]
      by_cases hx : x ∈ U
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hnear x hx) (Real.exp_pos _).le)
          (mul_nonneg (Real.exp_pos _).le hM)
      · have hxw : w x ≤ Real.exp (-V * b) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hfar x hx) (neg_nonpos.mpr hV))
        exact le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le hε)
          (mul_le_mul hxw (hbound x) (norm_nonneg _) (Real.exp_pos _).le)
    _ = mass V f * ε + Real.exp (-V * b) * M := by
      rw [integral_add ((circle_integrable hw).mul_const _) (integrable_const _), integral_mul_const]
      simp [mass, circleHaar, w]

/-- A local modulus on `U` controls the normalized observable. The second term uses the
Haar measure of a comparison set `S` and the gap between the two energy levels. -/
theorem moment_div_mass_error_le {V a b ε M : ℝ} (hV : 0 ≤ V)
    {f : Circle → ℝ} {g : Circle → ℂ} {x₀ : Circle} (hf : Continuous f) (hg : Continuous g)
    {U S : Set Circle} (hS : MeasurableSet S) (hSpos : 0 < circleHaar.real S)
    (hfa : ∀ x ∈ S, f x ≤ a) (hfar : ∀ x ∉ U, b ≤ f x)
    (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hnear : ∀ x ∈ U, ‖g x - g x₀‖ ≤ ε) (hbound : ∀ x, ‖g x - g x₀‖ ≤ M) :
    ‖moment V f g / (mass V f : ℂ) - g x₀‖ ≤
      ε + (M / circleHaar.real S) * Real.exp (-V * (b - a)) := by
  have hmass := mass_pos V hf
  have hlow := mass_lower hV hf hS hfa
  have hcenter := centered_moment_bound hV hf hg hε hM hnear hbound hfar
  have hmassC : (mass V f : ℂ) ≠ 0 := by exact_mod_cast hmass.ne'
  rw [div_sub' hmassC, norm_div, Complex.norm_real, Real.norm_of_nonneg hmass.le]
  apply (div_le_iff₀ hmass).mpr
  apply hcenter.trans
  have he : Real.exp (-V * b) = Real.exp (-V * (b - a)) * Real.exp (-V * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have htail := mul_le_mul_of_nonneg_left hlow
    (mul_nonneg (div_nonneg hM hSpos.le) (Real.exp_pos (-V * (b - a))).le)
  calc
    mass V f * ε + Real.exp (-V * b) * M =
        ε * mass V f + ((M / circleHaar.real S) * Real.exp (-V * (b - a))) *
          (circleHaar.real S * Real.exp (-V * a)) := by rw [he]; field_simp
    _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl htail

/-- Let the continuous energies converge uniformly to f after subtracting volume-dependent
constants. If f x > f x₀ wherever the continuous insertion g differs from g x₀, its
normalized moment tends to g x₀. -/
theorem varying_potential_moment_tendsto {f : Circle → ℝ} {F : ℝ → Circle → ℝ}
    {g : Circle → ℂ} {x₀ : Circle} (hf : Continuous f)
    (hmin : ∀ x, g x ≠ g x₀ → f x₀ < f x) (hg : Continuous g)
    (hF : ∀ V, Continuous (F V))
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ V : ℝ in atTop, ∃ c : ℝ, ∀ x,
      |F V x - (f x + c)| ≤ η) :
    Tendsto (fun V : ℝ => moment V (F V) g / (mass V (F V) : ℂ)) atTop (𝓝 (g x₀)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := fun x => ‖g x - g x₀‖
  have hd : Continuous d := (hg.sub continuous_const).norm
  let U := {x | d x < ε / 2}
  have hU : IsOpen U := isOpen_lt hd continuous_const
  obtain ⟨b, hb, hfar⟩ : ∃ b, f x₀ < b ∧ ∀ x ∉ U, b ≤ f x := by
    rcases eq_empty_or_nonempty Uᶜ with hempty | hne
    · refine ⟨f x₀ + 1, by linarith, fun x hx => ?_⟩
      exact False.elim (by simpa [hempty] using (show x ∈ Uᶜ from hx))
    · obtain ⟨y, hy, hleast⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hf.continuousOn
      refine ⟨f y, hmin y ?_, fun x hx => isMinOn_iff.mp hleast x hx⟩
      intro he
      exact hy (by simpa [U, d, he] using half_pos hε)
  obtain ⟨a, ha, hab⟩ := exists_between hb
  let S := {x | f x < a}
  have hS : IsOpen S := isOpen_lt hf continuous_const
  have hSpos : 0 < circleHaar.real S :=
    ENNReal.toReal_pos (hS.measure_pos circleHaar ⟨x₀, ha⟩).ne' (measure_ne_top circleHaar S)
  obtain ⟨y, _, hmax⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Circle)) hd.continuousOn
  let η := (b - a) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hgap : 0 < b - a - 2 * η := by dsimp [η]; linarith
  have ht : Tendsto (fun V : ℝ => Real.exp (-V * (b - a - 2 * η))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hgap)
  have htail : Tendsto (fun V : ℝ => (d y / circleHaar.real S) *
      Real.exp (-V * (b - a - 2 * η))) atTop (𝓝 0) := by
    simpa using ht.const_mul (d y / circleHaar.real S)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hconv η hη,
      htail.eventually_lt_const (half_pos hε)] with V hV ⟨c, hc⟩ htailV
  have hin : ∀ x ∈ S, F V x ≤ a + c + η := by
    intro x (hx : f x < a)
    linarith [(abs_le.mp (hc x)).2]
  have hout : ∀ x ∉ U, b + c - η ≤ F V x := by
    intro x hx
    linarith [(abs_le.mp (hc x)).1, hfar x hx]
  have hest := moment_div_mass_error_le hV (hF V) hg hS.measurableSet hSpos hin hout
    (half_pos hε).le (norm_nonneg (g y - g x₀))
    (fun x (hx : d x < ε / 2) => hx.le) (fun x => isMaxOn_iff.mp hmax x (mem_univ x))
  rw [show (b + c - η) - (a + c + η) = b - a - 2 * η by ring] at hest
  rw [dist_eq_norm]
  change d y / circleHaar.real S * Real.exp (-V * (b - a - 2 * η)) < ε / 2 at htailV
  apply hest.trans_lt
  change ε / 2 + d y / circleHaar.real S * Real.exp (-V * (b - a - 2 * η)) < ε
  linarith

/-- Concentration holds when every point with a different observable value has higher energy. -/
theorem moment_div_mass_tendsto_of_agree {f : Circle → ℝ} {g : Circle → ℂ} {x₀ : Circle}
    (hf : Continuous f) (hmin : ∀ x, g x ≠ g x₀ → f x₀ < f x) (hg : Continuous g) :
    Tendsto (fun V : ℝ => moment V f g / (mass V f : ℂ)) atTop (𝓝 (g x₀)) :=
  varying_potential_moment_tendsto hf hmin hg (fun _ => hf)
    (fun η hη => .of_forall fun _ => ⟨0, fun x => by simpa using hη.le⟩)

/-- Real-volume concentration at a unique minimum. -/
theorem moment_div_mass_tendsto {f : Circle → ℝ} {g : Circle → ℂ} {x₀ : Circle}
    (hf : Continuous f) (hmin : ∀ x, x ≠ x₀ → f x₀ < f x) (hg : Continuous g) :
    Tendsto (fun V : ℝ => moment V f g / (mass V f : ℂ)) atTop (𝓝 (g x₀)) :=
  moment_div_mass_tendsto_of_agree hf (fun x hx => hmin x (fun he => hx (congrArg g he))) hg

theorem moment_eventually_ne_zero {f : Circle → ℝ} {g : Circle → ℂ} {x₀ : Circle}
    (hf : Continuous f) (hmin : ∀ x, x ≠ x₀ → f x₀ < f x)
    (hg : Continuous g) (hne : g x₀ ≠ 0) :
    ∀ᶠ V : ℝ in atTop, moment V f g ≠ 0 := by
  filter_upwards [(moment_div_mass_tendsto hf hmin hg).eventually_ne hne] with V hV
  exact fun h => hV (by simp [h])

theorem moment_ratio_tendsto {f : Circle → ℝ} {g h : Circle → ℂ} {x₀ : Circle}
    (hf : Continuous f) (hmin : ∀ x, x ≠ x₀ → f x₀ < f x)
    (hg : Continuous g) (hh : Continuous h) (hne : h x₀ ≠ 0) :
    Tendsto (fun V : ℝ => moment V f (fun x => g x * h x) / moment V f h)
      atTop (𝓝 (g x₀)) := by
  have ht := (moment_div_mass_tendsto hf hmin (hg.mul hh)).div
    (moment_div_mass_tendsto hf hmin hh) hne
  simp only [Pi.mul_apply, mul_div_cancel_right₀ _ hne] at ht
  apply ht.congr
  intro V
  have hm : (mass V f : ℂ) ≠ 0 := by exact_mod_cast (mass_pos V hf).ne'
  exact div_div_div_cancel_right₀ hm _ _

/-- Finite-volume quotient error in terms of normalized moment errors for the numerator
and denominator. The strict margin also ensures that the weighted denominator is nonzero. -/
theorem moment_ratio_error_le {V P D : ℝ} {f : Circle → ℝ} {g h : Circle → ℂ}
    {x₀ : Circle} (hf : Continuous f)
    (hP : ‖moment V f (fun x => g x * h x) / (mass V f : ℂ) - g x₀ * h x₀‖ ≤ P)
    (hD : ‖moment V f h / (mass V f : ℂ) - h x₀‖ ≤ D) (hmargin : D < ‖h x₀‖) :
    ‖moment V f (fun x => g x * h x) / moment V f h - g x₀‖ ≤
      (P + ‖g x₀‖ * D) / (‖h x₀‖ - D) := by
  let A := moment V f (fun x => g x * h x) / (mass V f : ℂ)
  let B := moment V f h / (mass V f : ℂ)
  change ‖A - g x₀ * h x₀‖ ≤ P at hP
  change ‖B - h x₀‖ ≤ D at hD
  have hb : ‖h x₀‖ - D ≤ ‖B‖ := by
    have H := norm_sub_norm_le (h x₀) B
    rw [norm_sub_rev] at H
    linarith
  have hB := (sub_pos.mpr hmargin).trans_le hb
  have hm : (mass V f : ℂ) ≠ 0 := by exact_mod_cast (mass_pos V hf).ne'
  have heq : A / B = moment V f (fun x => g x * h x) / moment V f h :=
    div_div_div_cancel_right₀ hm _ _
  rw [← heq, div_sub' (norm_pos_iff.mp hB), norm_div]
  have hnum : 0 ≤ P + ‖g x₀‖ * D := add_nonneg ((norm_nonneg (A - g x₀ * h x₀)).trans hP)
    (mul_nonneg (norm_nonneg (g x₀)) ((norm_nonneg (B - h x₀)).trans hD))
  apply div_le_div₀ hnum _ (sub_pos.mpr hmargin) hb
  calc
    ‖A - B * g x₀‖ = ‖(A - g x₀ * h x₀) - g x₀ * (B - h x₀)‖ := by congr 1; ring
    _ ≤ ‖A - g x₀ * h x₀‖ + ‖g x₀ * (B - h x₀)‖ := norm_sub_le _ _
    _ ≤ _ := by rw [norm_mul]; gcongr

/-- Explicit local-modulus and exponential-tail bound for a weighted ratio at finite volume.
Both normalized moments use the same neighbourhood and comparison set. -/
theorem moment_ratio_exp_error_le {V a b ε M δ N : ℝ} (hV : 0 ≤ V)
    {f : Circle → ℝ} {g h : Circle → ℂ} {x₀ : Circle}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    {U S : Set Circle} (hS : MeasurableSet S) (hSpos : 0 < circleHaar.real S)
    (hfa : ∀ x ∈ S, f x ≤ a) (hfar : ∀ x ∉ U, b ≤ f x)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hN : 0 ≤ N)
    (hn : ∀ x ∈ U, ‖g x * h x - g x₀ * h x₀‖ ≤ ε)
    (hnb : ∀ x, ‖g x * h x - g x₀ * h x₀‖ ≤ M)
    (hd : ∀ x ∈ U, ‖h x - h x₀‖ ≤ δ) (hdb : ∀ x, ‖h x - h x₀‖ ≤ N)
    (hmargin : δ + N / circleHaar.real S * Real.exp (-V * (b - a)) < ‖h x₀‖) :
    let E := Real.exp (-V * (b - a))
    let P := ε + M / circleHaar.real S * E
    let D := δ + N / circleHaar.real S * E
    ‖moment V f (fun x => g x * h x) / moment V f h - g x₀‖ ≤
      (P + ‖g x₀‖ * D) / (‖h x₀‖ - D) :=
  moment_ratio_error_le hf
    (moment_div_mass_error_le hV hf (hg.mul hh) hS hSpos hfa hfar hε hM hn hnb)
    (moment_div_mass_error_le hV hf hh hS hSpos hfa hfar hδ hN hd hdb) hmargin

/-- At a unique minimum the varying-potential limit preserves a weighted ratio when its
limiting denominator is nonzero. -/
theorem varying_potential_ratio_tendsto {f : Circle → ℝ} {F : ℝ → Circle → ℝ}
    {g h : Circle → ℂ} {x₀ : Circle} (hf : Continuous f)
    (hmin : ∀ x, x ≠ x₀ → f x₀ < f x) (hg : Continuous g) (hh : Continuous h)
    (hne : h x₀ ≠ 0) (hF : ∀ V, Continuous (F V))
    (hconv : ∀ η : ℝ, 0 < η → ∀ᶠ V : ℝ in atTop, ∃ c : ℝ, ∀ x,
      |F V x - (f x + c)| ≤ η) :
    (∀ᶠ V : ℝ in atTop, moment V (F V) h ≠ 0) ∧
      Tendsto (fun V : ℝ => moment V (F V) (fun x => g x * h x) / moment V (F V) h)
        atTop (𝓝 (g x₀)) := by
  have transfer {u : Circle → ℂ} (hu : Continuous u) :
      Tendsto (fun V : ℝ => moment V (F V) u / (mass V (F V) : ℂ)) atTop (𝓝 (u x₀)) :=
    varying_potential_moment_tendsto hf
      (fun x hx => hmin x (fun he => hx (congrArg u he))) hu hF hconv
  have hd := transfer hh
  refine ⟨?_, ?_⟩
  · filter_upwards [hd.eventually_ne hne] with V hV
    exact fun hz => hV (by simp [hz])
  · have H := (transfer (hg.mul hh)).div hd hne
    simp only [Pi.mul_apply, mul_div_cancel_right₀ _ hne] at H
    apply H.congr
    intro V
    have hm : (mass V (F V) : ℂ) ≠ 0 := by exact_mod_cast (mass_pos V (hF V)).ne'
    exact div_div_div_cancel_right₀ hm _ _

/-- Boltzmann weight times the insertion, with unit-period circle coordinate. -/
def weighted (V : ℝ) (f : Circle → ℝ) (g : Circle → ℂ) (x : Circle) : ℂ :=
  Real.exp (-V * f x) • g x

theorem weighted_continuous (V : ℝ) {f : Circle → ℝ} {g : Circle → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (weighted V f g) := by
  unfold weighted
  fun_prop

theorem fourierCoeff_weighted (V : ℝ) (f : Circle → ℝ) (g : Circle → ℂ) (q : ℤ) :
    fourierCoeff (weighted V f g) q = moment V f (fun x => fourier (-q) x * g x) := by
  unfold fourierCoeff weighted moment
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- A ratio of Fourier coefficients in the negative-exponent convention. It represents a normalized
fixed-sector insertion when its denominator is nonzero. -/
def fixedRatio (V : ℝ) (f : Circle → ℝ) (g : Circle → ℂ) (q : ℤ) : ℂ :=
  fourierCoeff (weighted V f g) q / fourierCoeff (weighted V f (fun _ => 1)) q

theorem fixedRatio_eq_moments (V : ℝ) (f : Circle → ℝ) (g : Circle → ℂ) (q : ℤ) :
    fixedRatio V f g q =
      moment V f (fun x => fourier (-q) x * g x) / moment V f (fun x => fourier (-q) x) := by
  simp only [fixedRatio, fourierCoeff_weighted, mul_one]

theorem fourier_phase_ne_zero (q : ℤ) (x : Circle) : fourier q x ≠ 0 :=
  _root_.Circle.coe_ne_zero _

/-- Sharp symmetric partial sum over the actual integer Fourier sectors. -/
def sharpSum (h : Circle → ℂ) (K : ℕ) (t : Circle) : ℂ :=
  ∑ q ∈ Finset.Icc (-(K : ℤ)) K, fourier q t * fourierCoeff h q

def sharpRatio (V : ℝ) (f : Circle → ℝ) (g : Circle → ℂ) (K : ℕ) (t : Circle) : ℂ :=
  sharpSum (weighted V f g) K t / sharpSum (weighted V f (fun _ => 1)) K t

def sharpKernel (K : ℕ) (t x : Circle) : ℂ :=
  ∑ q ∈ Finset.Icc (-(K : ℤ)) K, fourier q t * fourier (-q) x

theorem sharpKernel_continuous (K : ℕ) (t : Circle) : Continuous (sharpKernel K t) := by
  unfold sharpKernel
  fun_prop

theorem sharpSum_weighted (V : ℝ) {f : Circle → ℝ} {g : Circle → ℂ}
    (hf : Continuous f) (hg : Continuous g) (K : ℕ) (t : Circle) :
    sharpSum (weighted V f g) K t = moment V f (fun x => sharpKernel K t x * g x) := by
  let s := Finset.Icc (-(K : ℤ)) K
  let F (q : ℤ) (x : Circle) := fourier q t * (fourier (-q) x * weighted V f g x)
  have hF (q : ℤ) : Continuous (F q) :=
    continuous_const.mul ((fourier (-q)).continuous.mul (weighted_continuous V hf hg))
  calc
    _ = ∑ q ∈ s, ∫ x, F q x ∂AddCircle.haarAddCircle := by
      simp only [sharpSum, s, F, integral_const_mul, fourierCoeff, smul_eq_mul]
    _ = ∫ x, ∑ q ∈ s, F q x ∂AddCircle.haarAddCircle :=
      (integral_finsetSum s fun q _ =>
        (hF q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [F, s, sharpKernel, weighted, Complex.real_smul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring

theorem sharpRatio_eq_moments (V : ℝ) {f : Circle → ℝ} {g : Circle → ℂ}
    (hf : Continuous f) (hg : Continuous g) (K : ℕ) (t : Circle) :
    sharpRatio V f g K t =
      moment V f (fun x => sharpKernel K t x * g x) / moment V f (sharpKernel K t) := by
  simp only [sharpRatio, sharpSum_weighted V hf hg, sharpSum_weighted V hf continuous_const,
    mul_one]

theorem sharpSum_tendsto {h : Circle → ℂ} (hc : Continuous h)
    (hs : Summable (fourierCoeff h)) (t : Circle) :
    Tendsto (fun K => sharpSum h K t) atTop (𝓝 (h t)) := by
  let H : C(Circle, ℂ) := ⟨h, hc⟩
  have hh : HasSum (fun q : ℤ => fourierCoeff h q • fourier q t) (h t) :=
    has_pointwise_sum_fourier_series_of_summable (f := H) hs t
  simpa only [sharpSum, smul_eq_mul, mul_comm, Function.comp_def] using
    (show Tendsto _ atTop _ from hh).comp (Finset.tendsto_Icc_neg (R := ℤ))

/-- Sum all sectors first at a fixed volume. The numerator and denominator each
admit pointwise reconstruction under summability of their Fourier coefficients. -/
theorem sharpRatio_tendsto_full (V : ℝ) {f : Circle → ℝ} {g : Circle → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hnum : Summable (fourierCoeff (weighted V f g)))
    (hden : Summable (fourierCoeff (weighted V f (fun _ => 1)))) (t : Circle) :
    Tendsto (fun K => sharpRatio V f g K t) atTop (𝓝 (g t)) := by
  have hn := sharpSum_tendsto (weighted_continuous V hf hg) hnum t
  have hd := sharpSum_tendsto (weighted_continuous V hf continuous_const) hden t
  have limit := hn.div hd (by simp [weighted, Complex.real_smul])
  change Tendsto (fun K => sharpRatio V f g K t) atTop
    (𝓝 (weighted V f g t / weighted V f (fun _ => 1) t)) at limit
  simpa [weighted, Complex.real_smul] using limit


/-- The nonzero unit phase measuring the angular difference. -/
def phaseDifference (t x : Circle) : ℂ :=
  (AddCircle.toCircle t : ℂ) / (AddCircle.toCircle x : ℂ)

theorem phaseDifference_ne_zero (t x : Circle) : phaseDifference t x ≠ 0 :=
  div_ne_zero (_root_.Circle.coe_ne_zero _) (_root_.Circle.coe_ne_zero _)

theorem sharpKernel_geometric (K : ℕ) (t x : Circle) :
    sharpKernel K t x =
      phaseDifference t x ^ (-(K : ℤ)) *
        ∑ j ∈ Finset.range (2 * K + 1), phaseDifference t x ^ j := by
  let z := phaseDifference t x
  have hp (q : ℤ) : fourier q t * fourier (-q) x = z ^ q := by
    simp only [z, phaseDifference, fourier_apply, AddCircle.toCircle_zsmul,
      _root_.Circle.coe_zpow, zpow_neg, _root_.Circle.coe_inv, div_eq_mul_inv, mul_zpow, inv_zpow]
  have hsize : ((K : ℤ) + 1 - -K).toNat = 2 * K + 1 := by omega
  simp only [sharpKernel, hp, Int.Icc_eq_finset_map, Finset.sum_map, hsize, Finset.mul_sum,
    Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [zpow_add₀ (phaseDifference_ne_zero t x), zpow_natCast]

/-- At fixed cutoff the exceptional phases are precisely the nontrivial
`(2*K+1)`-st roots of unity. -/
theorem sharpKernel_eq_zero_iff (K : ℕ) (t x : Circle) :
    sharpKernel K t x = 0 ↔
      phaseDifference t x ≠ 1 ∧ phaseDifference t x ^ (2 * K + 1) = 1 := by
  rw [sharpKernel_geometric, mul_eq_zero,
    or_iff_right (zpow_ne_zero _ (phaseDifference_ne_zero t x))]
  by_cases h : phaseDifference t x = 1
  · have hn : ((2 * K + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * K)
    simpa only [h, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ne_self_iff_false, false_and, iff_false] using hn
  · rw [geom_sum_eq h, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr h), sub_eq_zero]
    simp [h]

theorem sharpKernel_self_ne_zero (K : ℕ) (x : Circle) : sharpKernel K x x ≠ 0 := by
  simp [sharpKernel_eq_zero_iff, phaseDifference, _root_.Circle.coe_ne_zero]



/-- In circle coordinates, the exceptional angles differ from the minimum by a
nonzero multiple of one period divided by `2*K+1`. -/
theorem sharpKernel_eq_zero_iff_torsion (K : ℕ) (t x : Circle) :
    sharpKernel K t x = 0 ↔ t ≠ x ∧ (2 * K + 1) • (t - x) = 0 := by
  have hp : phaseDifference t x = (AddCircle.toCircle (t - x) : ℂ) := by
    simp [phaseDifference, sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg,
      div_eq_mul_inv]
  have hunit (y : Circle) : (AddCircle.toCircle y : ℂ) = 1 ↔ y = 0 := by
    rw [_root_.Circle.coe_eq_one, ← AddCircle.toCircle_zero (T := (1 : ℝ))]
    exact (AddCircle.injective_toCircle one_ne_zero).eq_iff
  rw [sharpKernel_eq_zero_iff, hp, ← _root_.Circle.coe_pow, ← AddCircle.toCircle_nsmul,
    hunit]
  simp only [ne_eq, hunit, sub_eq_zero]



/-- Unordered Fourier reconstruction of the unregulated sector sum. -/
def fullSum (h : Circle → ℂ) (t : Circle) : ℂ :=
  ∑' q : ℤ, fourier q t * fourierCoeff h q

theorem fullSum_eq {h : Circle → ℂ} (hc : Continuous h)
    (hs : Summable (fourierCoeff h)) (t : Circle) : fullSum h t = h t := by
  let H : C(Circle, ℂ) := ⟨h, hc⟩
  have hh : HasSum (fun q : ℤ => fourierCoeff h q • fourier q t) (h t) :=
    has_pointwise_sum_fourier_series_of_summable (f := H) hs t
  simpa only [fullSum, smul_eq_mul, mul_comm] using hh.tsum_eq

theorem fullSum_ratio (V : ℝ) {f : Circle → ℝ} {g : Circle → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hnum : Summable (fourierCoeff (weighted V f g)))
    (hden : Summable (fourierCoeff (weighted V f (fun _ => 1)))) (t : Circle) :
    fullSum (weighted V f g) t / fullSum (weighted V f (fun _ => 1)) t = g t := by
  rw [fullSum_eq (weighted_continuous V hf hg) hnum,
    fullSum_eq (weighted_continuous V hf continuous_const) hden]
  simp [weighted, Complex.real_smul]

/-- Each pair of indices contributes its difference sector. Thus the mode
`q` occurs `N+1-|q|` times for `|q| ≤ N`. -/
def fejerSum (h : Circle → ℂ) (N : ℕ) (t : Circle) : ℂ :=
  (∑ j ∈ Finset.range (N+1), ∑ k ∈ Finset.range (N+1),
     fourier ((j : ℤ)-k) t * fourierCoeff h ((j : ℤ)-k)) / (N+1 : ℂ)

def fejerNumerator (N : ℕ) (t x : Circle) : ℂ :=
  ∑ j ∈ Finset.range (N+1), fourier (j : ℤ) t * fourier (-(j : ℤ)) x

def fejerKernel (N : ℕ) (t x : Circle) : ℝ :=
  ‖fejerNumerator N t x‖ ^ 2 / (N+1 : ℝ)

lemma fejer_continuous (N : ℕ) (t : Circle) : Continuous (fejerKernel N t) := by
  unfold fejerKernel fejerNumerator
  fun_prop

lemma fejer_expansion (N : ℕ) (t x : Circle) :
    (‖fejerNumerator N t x‖ ^ 2 : ℝ) =
      (∑ j ∈ Finset.range (N+1), ∑ k ∈ Finset.range (N+1),
        fourier ((j : ℤ)-k) t * fourier (-((j : ℤ)-k)) x : ℂ) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [fejerNumerator, map_sum, map_mul, ← fourier_neg, neg_neg, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [sub_eq_add_neg, neg_add, neg_neg, fourier_add]
  ring

lemma fejerSum_eq_integral {h : Circle → ℂ}
    (hi : Integrable h AddCircle.haarAddCircle) (N : ℕ) (t : Circle) :
    fejerSum h N t = ∫ x, fejerKernel N t x • h x ∂AddCircle.haarAddCircle := by
  let F (j k : ℕ) (x : Circle) := fourier ((j : ℤ)-k) t * (fourier (-((j : ℤ)-k)) x * h x)
  have hF (j k : ℕ) : Integrable (F j k) AddCircle.haarAddCircle :=
    (hi.fourier_smul (-((j : ℤ)-k))).const_mul _
  calc
    _ = (∑ j ∈ Finset.range (N+1), ∑ k ∈ Finset.range (N+1), ∫ x, F j k x
        ∂AddCircle.haarAddCircle) / (N+1 : ℂ) := by
      simp only [fejerSum, F, integral_const_mul, fourierCoeff, smul_eq_mul]
    _ = (∫ x, ∑ j ∈ Finset.range (N+1), ∑ k ∈ Finset.range (N+1), F j k x
        ∂AddCircle.haarAddCircle) / (N+1 : ℂ) := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hF j k))]
      simp_rw [integral_finsetSum _ (fun k _ => hF _ k)]
    _ = _ := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards with x
      simp only [fejerKernel, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_natCast, Complex.ofReal_one, fejer_expansion]
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      simp only [Finset.sum_mul, F, mul_assoc]

lemma fejer_mass (N : ℕ) (t : Circle) :
    ∫ x, fejerKernel N t x ∂AddCircle.haarAddCircle = 1 := by
  have hint := fejerSum_eq_integral (h := fun _ => 1) (integrable_const _) N t
  have hdelta (j k : ℕ) : fourier ((j : ℤ)-k) t *
      fourierCoeff (fun _ : Circle => (1 : ℂ)) ((j : ℤ)-k) = if j = k then 1 else 0 := by
    by_cases h : j = k
    · subst k
      simp [fourierCoeff_const]
    · have hq : (j : ℤ) - k ≠ 0 := by omega
      simp [fourierCoeff_const, h, hq]
  simp only [fejerSum, hdelta, Finset.sum_ite_eq, Finset.mem_range, Complex.real_smul, mul_one,
    integral_complex_ofReal] at hint
  have hsum : (∑ j ∈ Finset.range (N+1), (if j ∈ Finset.range (N+1) then (1:ℂ) else 0)) = N+1 := by
    rw [Finset.sum_congr rfl (fun j hj => ite_eq_left hj)]
    simp
  have hsum' := hsum
  simp only [Finset.mem_range] at hsum'
  rw [hsum', div_self (by exact_mod_cast Nat.succ_ne_zero N)] at hint
  exact_mod_cast hint.symm


lemma fejer_nonneg (N : ℕ) (t x : Circle) : 0 ≤ fejerKernel N t x :=
  div_nonneg (sq_nonneg _) (by positivity)

lemma fejer_uniform_off (t : Circle) (u : Set Circle) (hu : IsOpen u) (htu : t ∈ u) :
    TendstoUniformlyOn (fun N => fejerKernel N t) 0 atTop uᶜ := by
  let z := phaseDifference t
  have hc : Continuous z :=
    continuous_const.div (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
      (fun x => _root_.Circle.coe_ne_zero _)
  have hzunit (x : Circle) : ‖z x‖ = 1 := by simp [z, phaseDifference]
  have hne (x : Circle) (hx : x ∈ uᶜ) : 0 < ‖z x - 1‖ := by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h => ?_)
    have eq1 : (AddCircle.toCircle t : ℂ) = (AddCircle.toCircle x : ℂ) :=
      (div_eq_one_iff_eq (_root_.Circle.coe_ne_zero _)).mp h
    exact hx ((AddCircle.injective_toCircle one_ne_zero (_root_.Circle.coe_injective eq1)) ▸ htu)
  obtain ⟨δ, hδ, hlow⟩ := hu.isClosed_compl.isCompact.exists_forall_le'
    (hc.sub continuous_const).norm.continuousOn hne
  have hbound (N : ℕ) (x : Circle) (hx : x ∈ uᶜ) : ‖fejerNumerator N t x‖ ≤ 2 / δ := by
    have hg : fejerNumerator N t x = ∑ j ∈ Finset.range (N+1), (z x)^j := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [z, phaseDifference, fourier_apply, AddCircle.toCircle_zsmul,
        zpow_neg, _root_.Circle.coe_inv, zpow_natCast, _root_.Circle.coe_pow,
        div_eq_mul_inv, mul_pow, inv_pow]
    apply (le_div_iff₀ hδ).mpr
    calc
      ‖fejerNumerator N t x‖ * δ ≤ ‖fejerNumerator N t x‖ * ‖z x - 1‖ :=
        mul_le_mul_of_nonneg_left (hlow x hx) (norm_nonneg _)
      _ = ‖(z x)^(N+1)-1‖ := by rw [← norm_mul, hg, geom_sum_mul]
      _ ≤ ‖(z x)^(N+1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hzunit]; norm_num
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 / δ)^2 / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro x hx
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hsize := (div_lt_iff₀ hε).mp hN
  have htail : (2 / δ)^2 < ε * ((n : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hn' hε.le]
  simpa only [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (fejer_nonneg n t x)] using
    (show fejerKernel n t x < ε from (div_lt_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
      ((pow_le_pow_left₀ (norm_nonneg _) (hbound n x hx) 2).trans_lt htail))

/-- Fejér reconstruction at each continuity point of an integrable function.
The two finite index sums are the triangularly weighted Fourier sectors. -/
theorem fejerSum_tendsto {h : Circle → ℂ} (hi : Integrable h AddCircle.haarAddCircle)
    {t : Circle} (hc : ContinuousAt h t) :
    Tendsto (fun N => fejerSum h N t) atTop (𝓝 (h t)) := by
  simp_rw [fejerSum_eq_integral hi]
  apply tendsto_integral_peak_smul_of_integrable_of_tendsto
    (t := Set.univ) MeasurableSet.univ Filter.univ_mem (measure_ne_top _ _)
  · exact .of_forall fun N x => fejer_nonneg N t x
  · exact fejer_uniform_off t
  · simpa only [Measure.restrict_univ, fejer_mass] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ)))
  · exact .of_forall fun N => (fejer_continuous N t).aestronglyMeasurable
  · exact hi
  · exact hc

/-- Fejér summation of the sectors recovers the observable at fixed volume for
every continuous energy and insertion. -/
theorem fejerRatio_tendsto_full (V : ℝ) {f : Circle → ℝ} {g : Circle → ℂ}
    (hf : Continuous f) (hg : Continuous g) (t : Circle) :
    Tendsto (fun N => fejerSum (weighted V f g) N t / fejerSum (weighted V f (fun _ => 1)) N t)
      atTop (𝓝 (g t)) := by
  have H (a : Circle → ℂ) (ha : Continuous a) :
      Tendsto (fun N => fejerSum a N t) atTop (𝓝 (a t)) :=
    fejerSum_tendsto (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ha.continuousAt
  have hd := H (weighted V f (fun _ => 1)) (weighted_continuous V hf continuous_const)
  have he : weighted V f (fun _ => 1) t ≠ 0 := by simp [weighted, Complex.real_smul]
  have ht := (H _ (weighted_continuous V hf hg)).div hd he
  change Tendsto (fun N => fejerSum (weighted V f g) N t / fejerSum (weighted V f (fun _ => 1)) N t)
    atTop (𝓝 (weighted V f g t / weighted V f (fun _ => 1) t)) at ht
  simpa [weighted, Complex.real_smul] using ht


lemma symmetric_shell (F : ℤ → ℂ) (m : ℕ) :
    ∑ q ∈ Finset.Icc (-(m : ℤ)) m, F q =
      (∑ j ∈ Finset.range m, F ((j : ℤ) - m)) +
        ∑ k ∈ Finset.range (m+1), F ((m : ℤ) - k) := by
  have hsize : ((m : ℤ) + 1 - -m).toNat = m + (m+1) := by omega
  rw [Int.Icc_eq_finset_map, Finset.sum_map, hsize, Finset.sum_range_add]
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    congr 1
    omega
  · calc
      _ = ∑ k ∈ Finset.range (m+1), F (k : ℤ) := by
        apply Finset.sum_congr rfl
        intro k _
        congr 1
        omega
      _ = ∑ k ∈ Finset.range (m+1), F ((m+1-1-k : ℕ) : ℤ) :=
        (Finset.sum_range_reflect (fun k : ℕ => F (k : ℤ)) (m+1)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k hk
        have := Finset.mem_range.mp hk
        congr 1
        omega

lemma sector_pair_sum (F : ℤ → ℂ) (m : ℕ) :
    (∑ j ∈ Finset.range m, ∑ k ∈ Finset.range m, F ((j : ℤ)-k)) =
      ∑ n ∈ Finset.range m, ∑ q ∈ Finset.Icc (-(n : ℤ)) n, F q := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (∑ j ∈ Finset.range m, ((∑ k ∈ Finset.range m, F ((j : ℤ)-k)) + F ((j : ℤ)-m))) +
          ∑ k ∈ Finset.range (m+1), F ((m : ℤ)-k) := by
        rw [Finset.sum_range_succ _ m]
        congr 1
        exact Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ m
      _ = _ := by rw [Finset.sum_add_distrib, ih, add_assoc, ← symmetric_shell F m,
        Finset.sum_range_succ (fun n : ℕ => ∑ q ∈ Finset.Icc (-(n : ℤ)) n, F q) m]

/-- The triangularly weighted sector sum is precisely the arithmetic mean of
the sharp symmetric truncations from zero through `N`. -/
theorem fejerSum_eq_cesaro (h : Circle → ℂ) (N : ℕ) (t : Circle) :
    fejerSum h N t = (∑ k ∈ Finset.range (N+1), sharpSum h k t) / (N+1 : ℂ) := by
  unfold fejerSum sharpSum
  rw [sector_pair_sum (fun q => fourier q t * fourierCoeff h q) (N+1)]



/-- The denominator of the Fejér-regulated ratio is nonzero at every cutoff:
the positive continuous Boltzmann weight has a positive minimum and the kernel
is nonnegative with mass one. -/
theorem fejer_den_ne_zero (V : ℝ) {f : Circle → ℝ} (hf : Continuous f) (N : ℕ) (t : Circle) :
    fejerSum (weighted V f (fun _ => 1)) N t ≠ 0 := by
  let w := fun x => Real.exp (-V * f x)
  have hw : Continuous w := by dsimp [w]; fun_prop
  obtain ⟨m, hm, hmin⟩ := isCompact_univ.exists_forall_le' hw.continuousOn
    (fun x _ => Real.exp_pos (-V * f x))
  have hk := fejer_continuous N t
  have lower : m ≤ ∫ x, fejerKernel N t x * w x ∂AddCircle.haarAddCircle := calc
    m = ∫ x, fejerKernel N t x * m ∂AddCircle.haarAddCircle := by
      rw [integral_mul_const, fejer_mass, one_mul]
    _ ≤ _ := by
      apply integral_mono ((hk.mul continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
        ((hk.mul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      exact fun x => mul_le_mul_of_nonneg_left (hmin x (Set.mem_univ _)) (fejer_nonneg N t x)
  rw [fejerSum_eq_integral ((weighted_continuous V hf continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [weighted, Complex.real_smul, mul_one, ← Complex.ofReal_mul, integral_complex_ofReal]
  exact_mod_cast (hm.trans_le lower).ne'

/-! ### The two orders for an angular insertion -/

/-- For continuous f and g and a unique minimum of f, the fixed-sector denominator is eventually
nonzero and the ratio tends to g at that minimum. -/
theorem fixedRatio_limit {f : Circle → ℝ} {g : Circle → ℂ} {m : Circle}
    (hf : Continuous f) (hm : ∀ x, x ≠ m → f m < f x) (hg : Continuous g) (q : ℤ) :
    (∀ᶠ V : ℝ in atTop, fourierCoeff (weighted V f (fun _ => 1)) q ≠ 0) ∧
    Tendsto (fun V => fixedRatio V f g q) atTop (𝓝 (g m)) := by
  constructor
  · simpa only [fourierCoeff_weighted, mul_one] using
      moment_eventually_ne_zero hf hm (fourier (-q)).continuous (fourier_phase_ne_zero _ _)
  · simpa only [fixedRatio_eq_moments, mul_comm] using
      moment_ratio_tendsto hf hm hg (fourier (-q)).continuous (fourier_phase_ne_zero _ _)

/-- The same limit holds at a fixed sharp cutoff whose Dirichlet kernel is
nonzero at the minimum. The finite-volume denominator is eventually nonzero. -/
theorem regular_sharp_limit {f : Circle → ℝ} {g : Circle → ℂ} {m : Circle}
    (hf : Continuous f) (hm : ∀ x, x ≠ m → f m < f x) (hg : Continuous g)
    (K : ℕ) (t : Circle) (hreg : sharpKernel K t m ≠ 0) :
    (∀ᶠ V : ℝ in atTop, sharpSum (weighted V f (fun _ => 1)) K t ≠ 0) ∧
    Tendsto (fun V => sharpRatio V f g K t) atTop (𝓝 (g m)) := by
  constructor
  · simpa only [sharpSum_weighted _ hf continuous_const, mul_one] using
      moment_eventually_ne_zero hf hm (sharpKernel_continuous K t) hreg
  · simpa only [sharpRatio_eq_moments _ hf hg, mul_comm] using
      moment_ratio_tendsto hf hm hg (sharpKernel_continuous K t) hreg

/-- For a fixed index and a normalized denominator error at most D < 1, the unit norm of the phase
gives the lower bound 1−D for the normalized denominator norm. -/
theorem fixedRatio_error_le {V P D : ℝ} {f : Circle → ℝ} {g : Circle → ℂ}
    (m : Circle) (hf : Continuous f) (q : ℤ)
    (hP : ‖fourierCoeff (weighted V f g) q / (mass V f : ℂ) - fourier (-q) m * g m‖ ≤ P)
    (hD : ‖fourierCoeff (weighted V f (fun _ => 1)) q / (mass V f : ℂ) - fourier (-q) m‖ ≤ D)
    (hd : D < 1) :
    ‖fixedRatio V f g q - g m‖ ≤ (P + ‖g m‖ * D) / (1 - D) := by
  simp only [fourierCoeff_weighted, mul_one] at hP hD
  have hn : ‖fourier (-q) m‖ = 1 := _root_.Circle.norm_coe _
  rw [fixedRatio_eq_moments]
  simpa only [mul_comm, hn] using moment_ratio_error_le hf
    (g := g) (h := fourier (-q)) (by simpa only [mul_comm] using hP) hD (hn.symm ▸ hd)

/-- Translation exchanging the two wells on the unit-period circle. -/
def halfPeriod : Circle := ((1 / 2 : ℝ) : Circle)

theorem halfPeriod_ne_zero : halfPeriod ≠ 0 := by
  exact fun h => (by norm_num : (1 / 2 : ℝ) ≠ 0)
    ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (by constructor <;> norm_num)).mp h)

lemma fourier_mul_translate (n : ℤ) (x y : Circle) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, smul_add, AddCircle.toCircle_add, _root_.Circle.coe_mul]

lemma fourier_halfPeriod_of_odd {n : ℤ} (hn : Odd n) :
    fourier n halfPeriod = -1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [halfPeriod, fourier_coe_apply]
  convert (Complex.exp_add ((k : ℂ) * (2 * Real.pi * Complex.I)) (Real.pi * Complex.I)).trans
    (by rw [Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]) using 2
  push_cast
  ring

/-- A half-period symmetry forces every odd Fourier mode of the weight to vanish exactly. -/
theorem moment_odd_eq_zero (V : ℝ) (f : Circle → ℝ)
    (hs : ∀ x, f (x + halfPeriod) = f x) {n : ℤ} (hn : Odd n) :
    moment V f (fourier n) = 0 := by
  have ht := integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
    (fun x : Circle => Real.exp (-V * f x) • fourier n x) halfPeriod
  simp only [hs, fourier_mul_translate, fourier_halfPeriod_of_odd hn, mul_neg, mul_one,
    smul_neg, integral_neg] at ht
  change -moment V f (fourier n) = moment V f (fourier n) at ht
  linear_combination -(1 / 2 : ℂ) * ht

/-- A smooth periodic two-well energy with nonnegative values. -/
def twoWellEnergy (x : Circle) : ℝ := ‖(fourier 1 x)^2 - 1‖^2

lemma continuous_twoWellEnergy : Continuous twoWellEnergy :=
  (((fourier (T := (1 : ℝ)) 1).continuous.pow 2).sub continuous_const).norm.pow 2

lemma twoWellEnergy_translate (x : Circle) : twoWellEnergy (x + halfPeriod) = twoWellEnergy x := by
  simp only [twoWellEnergy, fourier_mul_translate, fourier_halfPeriod_of_odd odd_one,
    mul_neg, mul_one, neg_sq]

/-- The two points listed here are precisely the zeros, hence the global minima. -/
theorem twoWellEnergy_eq_zero_iff (x : Circle) :
    twoWellEnergy x = 0 ↔ x = 0 ∨ x = halfPeriod := by
  have hi : Function.Injective (fun y : Circle => fourier 1 y) := by
    intro a b hab
    apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero
    apply Subtype.ext
    simpa only [fourier_one] using hab
  have h0 := fourier_eval_zero (T := (1 : ℝ)) 1
  have hh := fourier_halfPeriod_of_odd (n := 1) odd_one
  simp only [twoWellEnergy, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero, sub_eq_zero,
    sq_eq_one_iff]
  rw [← hh, ← h0]
  exact or_congr hi.eq_iff hi.eq_iff

lemma twoWellEnergy_nonneg (x : Circle) : 0 ≤ twoWellEnergy x := sq_nonneg _

/-- The lifted density is smooth on the real line. -/
theorem twoWellEnergy_lift_smooth :
    ContDiff ℝ ⊤ (fun t : ℝ => twoWellEnergy (t : Circle)) := by
  simp only [twoWellEnergy, fourier_coe_apply, Complex.sq_norm, Complex.normSq_apply]
  let p := fun t : ℝ =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * t / (1 : ℝ)) ^ 2 - 1
  have hc : ContDiff ℝ ⊤ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hp : ContDiff ℝ ⊤ p := by dsimp [p]; fun_prop
  have hr := Complex.reCLM.contDiff.comp hp
  have hi := Complex.imCLM.contDiff.comp hp
  exact (hr.mul hr).add (hi.mul hi)

/-- For opposite Fourier characters the numerator reduces to the positive zeroth moment. -/
theorem opposite_character_moment_ne_zero (V : ℝ) {f : Circle → ℝ} (hf : Continuous f) (n : ℤ) :
    moment V f (fun x => fourier n x * fourier (-n) x) ≠ 0 := by
  have hcont : Continuous (fun x => Real.exp (-V * f x)) :=
    (continuous_const.mul hf).rexp
  have hpos := integral_pos_of_integrable_nonneg_ne_zero (μ := AddCircle.haarAddCircle)
    hcont (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => (Real.exp_pos _).le) (x := (0 : Circle)) (Real.exp_ne_zero _)
  simp only [moment, ← fourier_add, add_neg_cancel, fourier_zero, Complex.real_smul, mul_one]
  rw [integral_complex_ofReal, Complex.ofReal_ne_zero]
  exact hpos.ne'

/-- At each real volume the smooth two-well energy has zero odd coefficient. Inserting the opposite
character gives the positive zeroth moment as numerator. -/
theorem twoWell_odd_obstruction (V : ℝ) {n : ℤ} (hn : Odd n) :
    moment V twoWellEnergy (fourier n) = 0 ∧
    moment V twoWellEnergy (fun x => fourier n x * fourier (-n) x) ≠ 0 :=
  ⟨moment_odd_eq_zero V _ twoWellEnergy_translate hn,
    opposite_character_moment_ne_zero V continuous_twoWellEnergy n⟩

theorem halfPeriod_add_self : halfPeriod + halfPeriod = 0 := by
  rw [halfPeriod, ← AddCircle.coe_add, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
  exact AddCircle.coe_period _

/-- Symmetrization preserves the finite-volume expectation whenever a half-period
translation preserves the energy. -/
theorem moment_halfPeriod_average (V : ℝ) {f : Circle → ℝ} (hf : Continuous f)
    (hs : ∀ x, f (x + halfPeriod) = f x) {g : Circle → ℂ} (hg : Continuous g) :
    moment V f (fun x => (g x + g (x + halfPeriod)) / 2) = moment V f g := by
  let w := fun x => Real.exp (-V * f x)
  have hw : Continuous w := (continuous_const.mul hf).rexp
  have hint {k : Circle → ℂ} (hk : Continuous k) :
      Integrable (fun x => w x • k x) AddCircle.haarAddCircle :=
    (hw.smul hk).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htr := integral_add_right_eq_self (μ := AddCircle.haarAddCircle)
    (fun x : Circle => w x • g x) halfPeriod
  have hws (x : Circle) : w (x + halfPeriod) = w x := by simp only [w, hs]
  simp only [hws] at htr
  change (∫ x, w x • ((g x + g (x + halfPeriod)) / 2) ∂AddCircle.haarAddCircle) = _
  simp_rw [Complex.real_smul, ← mul_div_assoc, mul_add]
  rw [integral_div]
  have hgs : Continuous (fun x => g (x + halfPeriod)) := hg.comp (continuous_id.add continuous_const)
  change (∫ x, w x • g x + w x • g (x + halfPeriod) ∂AddCircle.haarAddCircle) / 2 = _
  rw [integral_add (hint hg) (hint hgs)]
  change ((∫ x, w x • g x ∂AddCircle.haarAddCircle) +
    (∫ x, w x • g (x + halfPeriod) ∂AddCircle.haarAddCircle)) / 2 = _
  rw [htr]
  change (moment V f g + moment V f g) / 2 = _
  ring

/-- Suppose a half-period translation preserves the continuous energy on the whole circle and there
are exactly two minima, at zero and half a turn. Every continuous insertion then tends in
normalized expectation to the arithmetic mean of its values at the minima. -/
theorem symmetric_twoWell_limit {f : Circle → ℝ} (hf : Continuous f)
    (hs : ∀ x, f (x + halfPeriod) = f x)
    (hmin : ∀ x, x ≠ 0 → x ≠ halfPeriod → f 0 < f x)
    {g : Circle → ℂ} (hg : Continuous g) :
    Tendsto (fun V : ℝ => moment V f g / (mass V f : ℂ)) atTop
      (𝓝 ((g 0 + g halfPeriod) / 2)) := by
  let G := fun x => (g x + g (x + halfPeriod)) / 2
  have hG : Continuous G := (hg.add (hg.comp (continuous_id.add continuous_const))).div_const 2
  have hGh : G halfPeriod = G 0 := by simp [G, halfPeriod_add_self, add_comm]
  have h := moment_div_mass_tendsto_of_agree (x₀ := 0) hf
    (fun x (hx : G x ≠ G 0) => hmin x (fun e => hx (congrArg G e))
      (fun e => hx ((congrArg G e).trans hGh))) hG
  simpa only [G, zero_add, moment_halfPeriod_average _ hf hs hg] using h

/-- The displayed smooth profile realizes the equal two-point mixture. -/
theorem twoWell_limit {g : Circle → ℂ} (hg : Continuous g) :
    Tendsto (fun V : ℝ => moment V twoWellEnergy g / (mass V twoWellEnergy : ℂ)) atTop
      (𝓝 ((g 0 + g halfPeriod) / 2)) := by
  apply symmetric_twoWell_limit continuous_twoWellEnergy
    twoWellEnergy_translate _ hg
  intro x hx hh
  rw [(twoWellEnergy_eq_zero_iff 0).mpr (Or.inl rfl)]
  exact lt_of_le_of_ne (twoWellEnergy_nonneg x) (fun he =>
    ((twoWellEnergy_eq_zero_iff x).mp he.symm).elim hx hh)

/-- For a continuous, globally half-period-invariant energy with minima exactly at zero and half a
turn, the weighted ratio of continuous insertions has a limit if the two denominator weights sum
to a nonzero value. -/
theorem symmetric_twoWell_ratio {f : Circle → ℝ} (hf : Continuous f)
    (hs : ∀ x, f (x + halfPeriod) = f x)
    (hmin : ∀ x, x ≠ 0 → x ≠ halfPeriod → f 0 < f x)
    {g d : Circle → ℂ} (hg : Continuous g) (hd : Continuous d)
    (hD : d 0 + d halfPeriod ≠ 0) :
    (∀ᶠ V : ℝ in atTop, moment V f d ≠ 0) ∧ Tendsto
      (fun V : ℝ => moment V f (fun x => d x * g x) / moment V f d) atTop
      (𝓝 ((d 0 * g 0 + d halfPeriod * g halfPeriod) / (d 0 + d halfPeriod))) := by
  have hn := symmetric_twoWell_limit hf hs hmin (hd.mul hg)
  have he := symmetric_twoWell_limit hf hs hmin hd
  have hD' : (d 0 + d halfPeriod) / 2 ≠ 0 := div_ne_zero hD two_ne_zero
  have hNZ := he.eventually_ne hD'
  refine ⟨hNZ.mono fun V h => (div_ne_zero_iff.mp h).1, ?_⟩
  have hl := hn.div he hD'
  rw [div_div_div_cancel_right₀ (two_ne_zero : (2 : ℂ) ≠ 0)] at hl
  apply hl.congr'
  filter_upwards [hNZ] with V h
  exact div_div_div_cancel_right₀ (div_ne_zero_iff.mp h).2 _ _

/-- The even characters agree at the two wells. -/
theorem fourier_halfPeriod_of_even {n : ℤ} (hn : Even n) : fourier n halfPeriod = 1 := by
  obtain ⟨k, rfl⟩ := hn
  rw [fourier_add, ← fourier_mul_translate, halfPeriod_add_self, fourier_eval_zero]

/-- For the specified smooth two-well energy, every even fixed character has an eventually nonzero
denominator. For continuous g the limiting ratio is the mean of g at zero and at half a turn. -/
theorem twoWell_even_limit {g : Circle → ℂ} (hg : Continuous g) {n : ℤ} (hn : Even n) :
    (∀ᶠ V : ℝ in atTop, moment V twoWellEnergy (fourier n) ≠ 0) ∧ Tendsto
      (fun V : ℝ => moment V twoWellEnergy (fun x => fourier n x * g x) /
        moment V twoWellEnergy (fourier n)) atTop (𝓝 ((g 0 + g halfPeriod) / 2)) := by
  have hmin (x : Circle) (hx : x ≠ 0) (hh : x ≠ halfPeriod) :
      twoWellEnergy 0 < twoWellEnergy x := by
    rw [(twoWellEnergy_eq_zero_iff 0).mpr (Or.inl rfl)]
    exact lt_of_le_of_ne (twoWellEnergy_nonneg x) (fun he =>
      ((twoWellEnergy_eq_zero_iff x).mp he.symm).elim hx hh)
  have he := fourier_halfPeriod_of_even hn
  have hz := fourier_eval_zero (T := (1 : ℝ)) n
  have hden : fourier n (0 : Circle) + fourier n halfPeriod ≠ 0 := by rw [he, hz]; norm_num
  simpa only [he, hz, one_mul, one_add_one_eq_two] using
    symmetric_twoWell_ratio continuous_twoWellEnergy
      twoWellEnergy_translate hmin hg (fourier n).continuous hden

/-- The contribution from one measurable region at finite volume. -/
def basinMoment (s : Set Circle) (V : ℝ) (f : Circle → ℝ) (g : Circle → ℂ) : ℂ :=
  ∫ x in s, Real.exp (-V * f x) • g x ∂AddCircle.haarAddCircle

theorem common_factor_ratio {N D c : ℝ → ℂ} {a b : ℂ}
    (hn : Tendsto (fun V => c V * N V) atTop (𝓝 a))
    (hd : Tendsto (fun V => c V * D V) atTop (𝓝 b)) (hb : b ≠ 0) :
    (∀ᶠ V in atTop, D V ≠ 0) ∧ Tendsto (fun V => N V / D V) atTop (𝓝 (a / b)) := by
  have hNZ : ∀ᶠ V : ℝ in atTop, c V * D V ≠ 0 := hd.eventually_ne hb
  refine ⟨hNZ.mono (fun V h => (mul_ne_zero_iff.mp h).2), ?_⟩
  apply (hn.div hd hb).congr'
  exact hNZ.mono fun V h => mul_div_mul_left (N V) (D V) (mul_ne_zero_iff.mp h).1

/-- Local Laplace asymptotics on a finite partition imply the corresponding global
ratio when the weighted denominator survives. The hypothesis on each restricted integral
carries the local shape information, including any curvature factors. -/
theorem finiteBasin_ratio {ι : Type*} [Fintype ι] (s : ι → Set Circle)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise fun i j => Disjoint (s i) (s j))
    (hcover : ⋃ i, s i = Set.univ) (a : ι → Circle) (w : ι → ℝ)
    (scale : ℝ → ℂ) {f : Circle → ℝ} (hf : Continuous f)
    {g d : Circle → ℂ} (hg : Continuous g) (hdc : Continuous d)
    (hlocal : ∀ (u : Circle → ℂ), Continuous u → ∀ i, Tendsto
      (fun V => scale V * basinMoment (s i) V f u) atTop (𝓝 ((w i : ℂ) * u (a i))))
    (hD : (∑ i, (w i : ℂ) * d (a i)) ≠ 0) :
    (∀ᶠ V in atTop, moment V f d ≠ 0) ∧ Tendsto
      (fun V => moment V f g / moment V f d) atTop
      (𝓝 ((∑ i, (w i : ℂ) * g (a i)) / (∑ i, (w i : ℂ) * d (a i)))) := by
  have limit (u : Circle → ℂ) (hu : Continuous u) :
      Tendsto (fun V => scale V * moment V f u) atTop (𝓝 (∑ i, (w i : ℂ) * u (a i))) := by
    refine (tendsto_finsetSum Finset.univ (fun i _ => hlocal u hu i)).congr (fun V => ?_)
    rw [← Finset.mul_sum]
    congr 1
    have hc : Continuous (fun x => Real.exp (-V * f x) • u x) :=
      (continuous_const.mul hf).rexp.smul hu
    have hi := hc.integrable_of_hasCompactSupport (μ := AddCircle.haarAddCircle)
      (HasCompactSupport.of_compactSpace _)
    simpa only [basinMoment, moment, hcover, setIntegral_univ] using
      (integral_iUnion_fintype hs hd (fun _ => hi.integrableOn)).symm
  exact common_factor_ratio (limit g hg) (limit d hdc) hD

/-- A perturbation bounded by ε on the support of the probability weight changes
the unnormalized moment of a test bounded by B by at most ε B times the mass. -/
theorem moment_perturbation_bound (V : ℝ) {f : Circle → ℝ} (hf : Continuous f)
    {r g : Circle → ℂ} (hr : Continuous r) (hg : Continuous g) {ε B : ℝ}
    (he : ∀ x, ‖r x - 1‖ ≤ ε) (hB : ∀ x, ‖g x‖ ≤ B) :
    ‖moment V f (fun x => r x * g x) - moment V f g‖ ≤ ε * B * mass V f := by
  let w := fun x => Real.exp (-V * f x)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have intc {u : Circle → ℂ} (hu : Continuous u) :
      Integrable u AddCircle.haarAddCircle := hu.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have intl {u : Circle → ℝ} (hu : Continuous u) :
      Integrable u AddCircle.haarAddCircle := hu.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  change ‖(∫ x, w x • (r x * g x) ∂_) - ∫ x, w x • g x ∂_‖ ≤ _
  rw [← integral_sub (f := fun x => w x • (r x * g x)) (g := fun x => w x • g x)
    (intc (hw.smul (hr.mul hg))) (intc (hw.smul hg))]
  calc
    _ ≤ ∫ x, ‖w x • (r x * g x) - w x • g x‖ ∂AddCircle.haarAddCircle :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, (ε * B) * w x ∂AddCircle.haarAddCircle := by
      apply integral_mono (intl (((hw.smul (hr.mul hg)).sub (hw.smul hg)).norm))
        (intl (continuous_const.mul hw))
      intro x
      change ‖w x • (r x * g x) - w x • g x‖ ≤ (ε * B) * w x
      rw [← smul_sub, show r x * g x - g x = (r x - 1) * g x by ring,
        norm_smul, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm (ε * B)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (he x) (hB x) (norm_nonneg _)
        ((norm_nonneg _).trans (he x))) (Real.exp_pos _).le
    _ = _ := integral_const_mul _ _

/-- If the continuous relative factor tends uniformly to one, the change in each continuous
insertion's moment divided by the positive unperturbed mass tends to zero. -/
theorem normalized_perturbation_tendsto {f : Circle → ℝ} (hf : Continuous f)
    {g : Circle → ℂ} (hg : Continuous g) {r : ℝ → Circle → ℂ}
    (hr : ∀ V, Continuous (r V)) {ε : ℝ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (herr : ∀ᶠ V in atTop, ∀ x, ‖r V x - 1‖ ≤ ε V)
    (hpos : ∀ V, 0 < mass V f) :
    Tendsto (fun V => (moment V f (fun x => r V x * g x) - moment V f g) /
      (mass V f : ℂ)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  apply squeeze_zero_norm' _ (by simpa using hε.mul_const B)
  filter_upwards [herr] with V he
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hpos V),
    div_le_iff₀ (hpos V)]
  exact moment_perturbation_bound V hf (hr V) hg he (fun x => hB x (Set.mem_univ _))

/-- Suppose both unperturbed moments converge after division by the same positive mass,
with a nonzero denominator limit. A continuous relative factor tending uniformly to one
preserves the limiting ratio and gives an eventually nonzero perturbed denominator. -/
theorem perturbed_ratio_tendsto {f : Circle → ℝ} (hf : Continuous f)
    {g h : Circle → ℂ} (hg : Continuous g) (hh : Continuous h)
    {r : ℝ → Circle → ℂ} (hr : ∀ V, Continuous (r V)) {ε : ℝ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (herr : ∀ᶠ V in atTop, ∀ x, ‖r V x - 1‖ ≤ ε V)
    (hpos : ∀ V, 0 < mass V f) {a b : ℂ}
    (ha : Tendsto (fun V => moment V f g / (mass V f : ℂ)) atTop (𝓝 a))
    (hb : Tendsto (fun V => moment V f h / (mass V f : ℂ)) atTop (𝓝 b))
    (hne : b ≠ 0) :
    (∀ᶠ V in atTop, moment V f (fun x => r V x * h x) ≠ 0) ∧
    Tendsto (fun V => moment V f (fun x => r V x * g x) /
      moment V f (fun x => r V x * h x)) atTop (𝓝 (a / b)) := by
  have transfer {u : Circle → ℂ} (hu : Continuous u) {c : ℂ}
      (hc : Tendsto (fun V => moment V f u / (mass V f : ℂ)) atTop (𝓝 c)) :
      Tendsto (fun V => moment V f (fun x => r V x * u x) / (mass V f : ℂ))
        atTop (𝓝 c) := by
    simpa only [sub_div, sub_add_cancel, zero_add] using
      (normalized_perturbation_tendsto hf hu hr hε herr hpos).add hc
  have hd := transfer hh hb
  refine ⟨?_, ?_⟩
  · filter_upwards [hd.eventually_ne hne] with V hV
    exact fun hz => hV (by simp [hz])
  · apply ((transfer hg ha).div hd hne).congr
    intro V
    have hm : (mass V f : ℂ) ≠ 0 := by exact_mod_cast (hpos V).ne'
    simp [div_div_div_cancel_right₀ hm]

/-- Angular free-energy density for an ideal dilute gas. The circle coordinate is the physical angle
divided by 2π. -/
def gasDensity (κ : ℝ) (x : Circle) : ℝ := -(2 * κ) * (fourier 1 x).re

theorem gasDensity_continuous (κ : ℝ) : Continuous (gasDensity κ) :=
  continuous_const.mul (Complex.continuous_re.comp (fourier 1).continuous)

theorem character_re_lt_one {x : Circle} (hx : x ≠ 0) : (fourier 1 x).re < 1 := by
  let z : ℂ := fourier 1 x
  have hn : ‖z‖ = 1 := _root_.Circle.norm_coe _
  have hle : z.re ≤ 1 := hn ▸ Complex.re_le_norm z
  apply lt_of_le_of_ne hle
  intro hre
  have him : z.im = 0 := Complex.abs_re_eq_norm.mp (by rw [hre, abs_one, hn])
  have hz : z = 1 := Complex.ext hre him
  have he : x.toCircle = (0 : Circle).toCircle := by
    apply Subtype.ext
    simpa only [AddCircle.toCircle_zero, _root_.Circle.coe_one] using (show (x.toCircle : ℂ) = 1 from (fourier_one.symm.trans hz))
  exact hx (AddCircle.injective_toCircle one_ne_zero he)

theorem gasDensity_unique_min {κ : ℝ} (hκ : 0 < κ) (x : Circle) (hx : x ≠ 0) :
    gasDensity κ 0 < gasDensity κ x := by
  unfold gasDensity
  rw [fourier_eval_zero, Complex.one_re]
  exact mul_lt_mul_of_neg_left (character_re_lt_one hx) (by linarith)

/-- A cusp (p = 1) and a flat minimum (e.g. p = 4) both give a strict minimum
of the periodic distance power. -/
theorem distancePow_unique_min {p : ℕ} (hp : 0 < p) (x : Circle) (hx : x ≠ 0) :
    dist (0 : Circle) 0 ^ p < dist x 0 ^ p := by
  rw [dist_self, zero_pow hp.ne']
  exact pow_pos (dist_pos.mpr hx) _

/-- At positive lattice coupling β, the ratio of a shifted to an unshifted Gaussian sector weight
tends to one as the plaquette count increases. -/
theorem lattice_shifted_sector_tendsto {β : ℝ} (hβ : 0 < β) (q k : ℤ) :
    Tendsto (fun P : ℕ => T001_164.gVillainPer P β (q - k) /
      T001_164.gVillainPer P β q) atTop (𝓝 1) := by
  have hn := T001_164.tendsto_gVillainPer_ratio_one hβ (q-k)
  have hd := T001_164.tendsto_gVillainPer_ratio_one hβ q
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) from by simpa using hn.div hd one_ne_zero).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with P hP
  exact div_div_div_cancel_right₀ (T001_164.gVillainPer_pos hP hβ 0).ne' _ _

/-- At positive coupling and for a fixed finite set of charges, the ratio of the shifted and
unshifted Gaussian sums tends to one when the sum of phases is nonzero. -/
theorem lattice_shifted_cutoff_tendsto {β : ℝ} (hβ : 0 < β) (s : Finset ℤ)
    (k : ℤ) (phase : ℤ → ℂ) (hs : ∑ q ∈ s, phase q ≠ 0) :
    Tendsto (fun P : ℕ =>
      (∑ q ∈ s, phase q * (T001_164.gVillainPer P β (q - k) : ℂ)) /
      (∑ q ∈ s, phase q * (T001_164.gVillainPer P β q : ℂ))) atTop (𝓝 1) := by
  let Z := T001_164.gVillainPer
  have h (j : ℤ → ℤ) :
      Tendsto (fun P : ℕ => ∑ q ∈ s, phase q * (Z P β (j q) / Z P β 0 : ℝ))
        atTop (𝓝 (∑ q ∈ s, phase q)) := by
    apply tendsto_finsetSum
    intro q _
    simpa using (T001_164.tendsto_gVillainPer_ratio_one hβ (j q)).ofReal.const_mul (phase q)
  have H := (h (fun q => q-k)).div (h id) hs
  rw [div_self hs] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with P hP
  have h0 : (Z P β 0 : ℂ) ≠ 0 := by exact_mod_cast (T001_164.gVillainPer_pos hP hβ 0).ne'
  simp only [Complex.ofReal_div, ← mul_div_assoc, ← Finset.sum_div, id_eq]
  exact div_div_div_cancel_right₀ h0 _ _

theorem fourier_at_turns (q : ℤ) (x : ℝ) :
    fourier q (x : Circle) = OddRootOfUnityClassification.phaseExp (2 * Real.pi * x) ^ q := by
  rw [fourier_coe_apply, OddRootOfUnityClassification.phaseExp_zpow]
  congr 1; push_cast; ring

/-- The project Bessel coefficients are exactly the Fourier coefficients of
the angular dilute-gas Boltzmann weight. -/
theorem gas_fourierCoeff (V κ : ℝ) :
    fourierCoeff (weighted V (gasDensity κ) (fun _ => 1)) =
      fun q => (AnalyticInsertion.besselI q (2 * κ * V) : ℂ) := by
  apply fourierCoeff_eq_of_hasSum
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    change HasSum (fun i : ℤ => fourier i (y : Circle) • _) _
    have ht := BesselKernel.transform (2 * κ * V) (2 * Real.pi * y)
    simp only [fourier_at_turns, smul_eq_mul]
    convert ht using 1
    change Real.exp (-V * gasDensity κ (y : Circle)) • (1 : ℂ) = _
    rw [Complex.real_smul, mul_one]
    congr 2
    have hc : (fourier 1 (y : Circle)).re = Real.cos (2 * Real.pi * y) := by
      rw [fourier_at_turns, zpow_one, OddRootOfUnityClassification.phaseExp, mul_comm,
        Complex.exp_ofReal_mul_I_re]
    unfold gasDensity
    rw [hc]
    ring

theorem fourierCoeff_character_mul (a : Circle → ℂ) (q k : ℤ) :
    fourierCoeff (fun x => fourier k x * a x) q = fourierCoeff a (q-k) := by
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, ← mul_assoc, ← fourier_add, neg_sub]
  congr 2; abel

/-- Angle series of the two-dimensional Gaussian lattice sectors. Absolute convergence holds for
positive plaquette count P and positive coupling β. -/
def latticeSeries (P : ℕ) (β : ℝ) (x : Circle) : ℂ :=
  ∑' q : ℤ, fourier q x • (T001_164.gVillainPer P β q : ℂ)

theorem latticeSeries_fourierCoeff {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) :
    fourierCoeff (latticeSeries P β) = fun q => (T001_164.gVillainPer P β q : ℂ) := by
  apply fourierCoeff_tsum_fourier_smul
  exact (Complex.summable_ofReal.mpr (T001_164.summable_gVillainPer hP hβ)).norm

theorem latticeSeries_at_angle {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (y : ℝ) :
    latticeSeries P β (y : Circle) = (T001_164.ZVillainPer P β (2 * Real.pi * y) : ℂ) := by
  rw [T001_164.ZVillainPer_eq_tsum_gVillainPer hP hβ]
  apply tsum_congr
  intro q
  simp only [smul_eq_mul, fourier_at_turns, OddRootOfUnityClassification.phaseExp_zpow,
    T001_164.ZVillainSector]
  rw [mul_comm]
  congr 2; ring

theorem latticeSeries_ne_zero {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (x : Circle) :
    latticeSeries P β x ≠ 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    rw [latticeSeries_at_angle hP hβ]
    exact Complex.ofReal_ne_zero.mpr (T001_164.ZVillainPer_pos hP hβ _).ne'

/-- At positive coupling β a character insertion shifts the Fourier index of the lattice partition
function, and its fixed-sector ratio tends to one. -/
theorem lattice_fourier_ratio_tendsto {β : ℝ} (hβ : 0 < β) (q k : ℤ) :
    Tendsto (fun P : ℕ => fourierCoeff (fun x => fourier k x * latticeSeries P β x) q /
      fourierCoeff (latticeSeries P β) q) atTop (𝓝 1) := by
  apply (show Tendsto (fun P : ℕ => ((T001_164.gVillainPer P β (q-k) /
      T001_164.gVillainPer P β q : ℝ) : ℂ)) atTop (𝓝 1) from by
    simpa using (lattice_shifted_sector_tendsto hβ q k).ofReal).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with P hP
  rw [fourierCoeff_character_mul, latticeSeries_fourierCoeff hP hβ, Complex.ofReal_div]

lemma tsum_shift_character (k : ℤ) (t : Circle) (c : ℤ → ℂ) :
    (∑' q : ℤ, fourier q t * c (q-k)) = ∑' q : ℤ, fourier (q+k) t * c q := by
  simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
    ((Equiv.addRight k).tsum_eq (fun q : ℤ => fourier q t * c (q-k))).symm

/-- At fixed positive lattice volume and coupling, summing every sector
before taking the ratio returns the inserted character at the chosen angle. -/
theorem lattice_fullSum_ratio {P : ℕ} (hP : 1 ≤ P) {β : ℝ} (hβ : 0 < β) (k : ℤ) (t : Circle) :
    fullSum (fun x => fourier k x * latticeSeries P β x) t /
      fullSum (latticeSeries P β) t = fourier k t := by
  have hd : fullSum (latticeSeries P β) t = latticeSeries P β t := by
    simp only [fullSum, latticeSeries_fourierCoeff hP hβ, latticeSeries, smul_eq_mul]
  have hn : fullSum (fun x => fourier k x * latticeSeries P β x) t =
      fourier k t * latticeSeries P β t := by
    unfold fullSum
    simp_rw [fourierCoeff_character_mul, latticeSeries_fourierCoeff hP hβ]
    unfold latticeSeries
    rw [← tsum_mul_left]
    calc
      _ = ∑' q : ℤ, fourier (q+k) t * (T001_164.gVillainPer P β q : ℂ) :=
        tsum_shift_character k t _
      _ = _ := tsum_congr fun q => by rw [fourier_add, smul_eq_mul]; ring
  rw [hd, hn, mul_div_cancel_right₀ _ (latticeSeries_ne_zero hP hβ t)]

/-- The fixed-sector limit also applies to periodic cusp and flat wells. -/
theorem distancePow_fixedRatio_limit {p : ℕ} (hp : 0 < p) {g : Circle → ℂ}
    (hg : Continuous g) (q : ℤ) :
    Tendsto (fun V => fixedRatio V (fun x => dist x 0 ^ p) g q) atTop (𝓝 (g 0)) :=
  (fixedRatio_limit ((continuous_id.dist continuous_const).pow p) (distancePow_unique_min hp) hg q).2

/-- Fixed Bessel-sector ratios for the positive-activity gas, obtained from
the general minimum theorem and a single character insertion. -/
theorem gas_bessel_shift_limit {κ : ℝ} (hκ : 0 < κ) (q k : ℤ) :
    Tendsto (fun V : ℝ => (AnalyticInsertion.besselI (q-k) (2*κ*V) : ℂ) /
      (AnalyticInsertion.besselI q (2*κ*V) : ℂ)) atTop (𝓝 1) := by
  have H := (fixedRatio_limit (gasDensity_continuous κ) (gasDensity_unique_min hκ)
    (fourier k).continuous q).2
  rw [fourier_eval_zero] at H
  apply H.congr
  intro V
  have hfun : weighted V (gasDensity κ) (fourier k) =
      fun x => fourier k x * weighted V (gasDensity κ) (fun _ => 1) x := by
    funext x
    simp [weighted, Complex.real_smul, mul_comm]
  rw [fixedRatio, hfun, fourierCoeff_character_mul, gas_fourierCoeff]

/-- For positive activity κ, a continuous insertion and a fixed regular sharp cutoff, the dilute-gas
ratio tends to the value of the insertion at zero angle. -/
theorem gas_cutoff_limit {κ : ℝ} (hκ : 0 < κ) {g : Circle → ℂ} (hg : Continuous g)
    (K : ℕ) (t : Circle) (hreg : sharpKernel K t 0 ≠ 0) :
    Tendsto (fun V => sharpRatio V (gasDensity κ) g K t) atTop (𝓝 (g 0)) :=
  (regular_sharp_limit (gasDensity_continuous κ) (gasDensity_unique_min hκ) hg K t hreg).2

/-! ### A sharp three-mode sum at an exceptional angle -/

abbrev modeOne (x : Circle) : ℂ := fourier 1 x

/-- One third of a turn in the unit-period coordinate. -/
def thirdTurn : Circle := ((1 / 3 : ℝ) : Circle)

lemma third_root : IsPrimitiveRoot (modeOne thirdTurn) 3 := by
  convert Complex.isPrimitiveRoot_exp 3 (by decide) using 1
  unfold modeOne thirdTurn
  rw [fourier_coe_apply]
  congr 1; push_cast; ring

lemma modeOne_neg (x : Circle) : modeOne (-x) = (modeOne x)⁻¹ := by
  simp only [modeOne, fourier_one, AddCircle.toCircle_neg, _root_.Circle.coe_inv]

lemma modeOne_nonzero (x : Circle) : modeOne x ≠ 0 := _root_.Circle.coe_ne_zero _

lemma sharpKernel_one (t x : Circle) :
    sharpKernel 1 t x = 1 + modeOne t * (modeOne x)⁻¹ + (modeOne t)⁻¹ * modeOne x := by
  have hh : Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} := by decide
  unfold sharpKernel
  norm_num only [Nat.cast_one, hh, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, neg_neg, neg_zero, fourier_zero, one_mul, Int.reduceNeg, Int.reduceEq,
    not_false_eq_true, or_self]
  simp only [fourier_neg, fourier_one, ← _root_.Circle.coe_inv_eq_conj, _root_.Circle.coe_inv]
  ring

/-- A trigonometric-polynomial insertion selected to expose cancellation at
one third of a turn. It takes the value one at zero. -/
def exceptionalTest (x : Circle) : ℂ :=
  (modeOne x - modeOne thirdTurn * modeOne (-x)) / (1 - modeOne thirdTurn)

theorem exceptionalTest_continuous : Continuous exceptionalTest :=
  (((fourier 1).continuous.sub (continuous_const.mul
    ((fourier 1).continuous.comp continuous_neg)))).div_const _

theorem exceptionalTest_zero : exceptionalTest 0 = 1 := by
  have hn := third_root.ne_one (by decide)
  rw [exceptionalTest, neg_zero, show modeOne 0 = 1 from fourier_eval_zero _, mul_one, div_self (sub_ne_zero.mpr hn.symm)]

theorem thirdTurn_identities (x : Circle) :
    let K := sharpKernel 1 thirdTurn
    K x + K (-x) = 2 * ((1 - (modeOne x).re : ℝ) : ℂ) ∧
    K x * exceptionalTest x + K (-x) * exceptionalTest (-x) = -(K x + K (-x)) := by
  let z := modeOne thirdTurn
  let u := modeOne x
  let v := u⁻¹
  have hu : u ≠ 0 := modeOne_nonzero _
  have hz : z ≠ 0 := modeOne_nonzero _
  have hzne : z ≠ 1 := third_root.ne_one (by decide)
  have hc : z ^ 3 = 1 := third_root.pow_eq_one
  have hq : 1 + z + z ^ 2 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hzne)
    linear_combination hc
  have hz2 : z⁻¹ = z ^ 2 := by
    apply mul_left_cancel₀ hz
    rw [mul_inv_cancel₀ hz]
    linear_combination -hc
  have huv : u * v = 1 := mul_inv_cancel₀ hu
  have huv' : u + v = ((2 * u.re : ℝ) : ℂ) := by
    have hv : v = starRingEnd ℂ u := by
      simpa only [v, u, modeOne, fourier_one, _root_.Circle.coe_inv] using (_root_.Circle.coe_inv_eq_conj x.toCircle)
    rw [hv, Complex.add_conj]
  have hK (y : Circle) : sharpKernel 1 thirdTurn y =
      1 + z * (modeOne y)⁻¹ + z ^ 2 * modeOne y := by rw [sharpKernel_one]; rw [← hz2]
  dsimp only
  simp only [hK, exceptionalTest, neg_neg, modeOne_neg, inv_inv]
  change (1 + z*v + z^2*u) + (1 + z*u + z^2*v) = _ ∧
    (1+z*v+z^2*u)*((u-z*v)/(1-z)) + (1+z*u+z^2*v)*((v-z*u)/(1-z)) =
    -((1+z*v+z^2*u)+(1+z*u+z^2*v))
  constructor
  · change _ = 2 * ((1-u.re : ℝ) : ℂ)
    push_cast at huv' ⊢
    linear_combination (u+v)*hq - huv'
  · field_simp [sub_ne_zero.mpr hzne.symm]
    linear_combination (u+v)*(1-z)*hq - 2*(u*v)*hc + 2*(z-1)*huv

lemma moment_reflected_sum (V : ℝ) {f : Circle → ℝ} (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) {g : Circle → ℂ} (hg : Continuous g) :
    moment V f (fun x => g x + g (-x)) = 2 * moment V f g := by
  have h (u : Circle → ℂ) (hc : Continuous u) :
      Integrable (fun x => Real.exp (-V * f x) • u x) AddCircle.haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have hr := integral_neg_eq_self (fun x => Real.exp (-V * f x) • g x) (@AddCircle.haarAddCircle 1 _)
  simp only [he] at hr
  simp only [moment, smul_add, two_mul]
  rw [integral_add (h g hg) (h (fun x => g (-x)) (hg.comp continuous_neg)), hr]

/-- At the exceptional angle the sharp denominator is strictly nonzero for
every real volume and continuous even energy. The insertion gives exactly
minus one although it equals one at the origin. -/
theorem sharpRatio_thirdTurn (V : ℝ) {f : Circle → ℝ} (hf : Continuous f)
    (he : ∀ x, f (-x) = f x) :
    sharpSum (weighted V f (fun _ => 1)) 1 thirdTurn ≠ 0 ∧
    sharpRatio V f exceptionalTest 1 thirdTurn = -1 := by
  let K := sharpKernel 1 thirdTurn
  have hK : Continuous K := sharpKernel_continuous _ _
  let F : Circle → ℝ := fun x => Real.exp (-V * f x) * (1 - (modeOne x).re)
  have hF : Continuous F := by
    exact (Real.continuous_exp.comp (continuous_const.mul hf)).mul
      (continuous_const.sub (Complex.continuous_re.comp (fourier 1).continuous))
  have hre (x : Circle) : (modeOne x).re ≤ 1 := by
    exact (Complex.re_le_norm _).trans_eq (_root_.Circle.norm_coe _)
  have ht : thirdTurn ≠ 0 := by
    intro ht
    have h := third_root.ne_one (by decide)
    exact h (by simp [ht, modeOne])
  have hp : 0 < ∫ x, F x ∂AddCircle.haarAddCircle :=
    integral_pos_of_integrable_nonneg_ne_zero hF
      (hF.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun x => mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hre x)))
      (x := thirdTurn) (mul_pos (Real.exp_pos _) (sub_pos.mpr (character_re_lt_one ht))).ne'
  have hden : moment V f K ≠ 0 := by
    have hs := moment_reflected_sum V hf he hK
    have hval : moment V f (fun x => K x + K (-x)) = 2 * ((∫ x, F x ∂AddCircle.haarAddCircle : ℝ) : ℂ) := by
      unfold moment
      rw [← integral_complex_ofReal, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      rw [(thirdTurn_identities x).1]
      simp only [F, Complex.real_smul, Complex.ofReal_mul]
      ring
    intro hzero
    rw [hs, hzero, mul_zero] at hval
    exact (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hp.ne')) hval.symm
  have hnum : moment V f (fun x => K x * exceptionalTest x) = -moment V f K := by
    have hs := moment_reflected_sum V hf he (hK.mul exceptionalTest_continuous)
    have hfun : (fun x => K x * exceptionalTest x + K (-x) * exceptionalTest (-x)) =
        fun x => -(K x + K (-x)) := funext (fun x => (thirdTurn_identities x).2)
    simp only [Pi.mul_apply] at hs
    rw [hfun] at hs
    have hneg : moment V f (fun x => -(K x + K (-x))) = -moment V f (fun x => K x + K (-x)) := by
      simp only [moment, smul_neg, integral_neg]
    rw [hneg, moment_reflected_sum V hf he hK] at hs
    linear_combination -(1 / 2 : ℂ) * hs
  constructor
  · simpa only [sharpSum_weighted V hf continuous_const, mul_one] using hden
  · rw [sharpRatio_eq_moments V hf exceptionalTest_continuous, hnum, neg_div, div_self hden]

/-- The exceptional three-mode example has a genuine nonzero denominator in
the positive-activity gas, while all fixed-index ratios tend to one. -/
theorem gas_exceptional_cutoff {κ : ℝ} (hκ : 0 < κ) :
    sharpKernel 1 thirdTurn 0 = 0 ∧
    (∀ q : ℤ, Tendsto (fun V => fixedRatio V (gasDensity κ) exceptionalTest q)
      atTop (𝓝 1)) ∧
    ∀ V, sharpSum (weighted V (gasDensity κ) (fun _ => 1)) 1 thirdTurn ≠ 0 ∧
      sharpRatio V (gasDensity κ) exceptionalTest 1 thirdTurn = -1 := by
  constructor
  · have h := (thirdTurn_identities 0).1
    simp only [neg_zero, show modeOne 0 = 1 from fourier_eval_zero _, Complex.one_re,
      sub_self, Complex.ofReal_zero, mul_zero] at h
    linear_combination (1/2 : ℂ) * h
  constructor
  · intro q
    simpa only [exceptionalTest_zero] using
      (fixedRatio_limit (gasDensity_continuous κ) (gasDensity_unique_min hκ)
        exceptionalTest_continuous q).2
  · intro V
    apply sharpRatio_thirdTurn V (gasDensity_continuous _)
    intro x
    simp only [gasDensity, fourier_one, AddCircle.toCircle_neg, _root_.Circle.coe_inv_eq_conj,
      Complex.conj_re]

/-- For positive gas activity and evaluation at half a turn, every symmetric cutoff is regular. For
the first character, the volume-first limit at each cutoff is one and the cutoff-first limit at
each volume is minus one. -/
theorem gas_sharp_orders {κ : ℝ} (hκ : 0 < κ) :
    (∀ K : ℕ, Tendsto (fun V => sharpRatio V (gasDensity κ) (fourier 1) K halfPeriod)
      atTop (𝓝 1)) ∧
    (∀ V : ℝ, Tendsto (fun K => sharpRatio V (gasDensity κ) (fourier 1) K halfPeriod)
      atTop (𝓝 (-1))) := by
  constructor
  · intro K
    have hreg : sharpKernel K halfPeriod 0 ≠ 0 := by
      intro hz
      have h := ((sharpKernel_eq_zero_iff_torsion K halfPeriod 0).mp hz).2
      rw [sub_zero, add_nsmul, one_nsmul, mul_nsmul, two_nsmul,
        halfPeriod_add_self, nsmul_zero, zero_add] at h
      exact halfPeriod_ne_zero h
    simpa only [fourier_eval_zero] using gas_cutoff_limit hκ (fourier 1).continuous K halfPeriod hreg
  · intro V
    have hs : Summable (fun q : ℤ => (AnalyticInsertion.besselI q (2*κ*V) : ℂ)) := by
      simpa only [OddRootOfUnityClassification.phaseExp, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_zpow, one_mul] using (BesselKernel.transform (2*κ*V) 0).summable
    have hfun : weighted V (gasDensity κ) (fourier 1) =
        fun x => fourier 1 x * weighted V (gasDensity κ) (fun _ => 1) x := by
      funext x
      simp [weighted, Complex.real_smul, mul_comm]
    have hn : Summable (fourierCoeff (weighted V (gasDensity κ) (fourier 1))) := by
      rw [hfun]
      have hcoef : fourierCoeff (fun x => fourier 1 x * weighted V (gasDensity κ) (fun _ => 1) x) =
          fun q : ℤ => (AnalyticInsertion.besselI (q-1) (2*κ*V) : ℂ) := by
        funext q
        rw [fourierCoeff_character_mul, gas_fourierCoeff]
      rw [hcoef]
      exact hs.comp_injective (fun a b hab => by simpa using hab)
    simpa only [fourier_halfPeriod_of_odd odd_one] using
      sharpRatio_tendsto_full V (gasDensity_continuous _) (fourier 1).continuous hn
        (by rwa [gas_fourierCoeff]) halfPeriod

/-- A one-sided local moment in a coordinate measured from the minimum.
The minimum energy has been subtracted. -/
def powerWellMoment (V p R : ℝ) (q : ℝ → ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..R, Real.exp (-V * q x * x ^ p) • g x

/-- One-sided Laplace coefficient for exponent p > 0 and endpoint factor c > 0. -/
def powerWellWeight (p c : ℝ) : ℝ := c ^ (-1 / p) * Real.Gamma (1 / p + 1)

theorem powerWellWeight_pos {p c : ℝ} (hp : 0 < p) (hc : 0 < c) : 0 < powerWellWeight p c :=
  mul_pos (Real.rpow_pos_of_pos hc _) (Real.Gamma_pos_of_pos (by positivity))

def scaledProfile (p R t : ℝ) (q : ℝ → ℝ) (g : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Iic (t * R)).indicator (fun z => Real.exp (-q (z / t) * z ^ p) • g (z / t)) y

lemma scaledProfile_integral {p R V : ℝ} (hp : 0 < p) (hR : 0 < R) (hV : 0 < V)
    (q : ℝ → ℝ) (g : ℝ → ℂ) :
    (∫ y in Ioi (0 : ℝ), scaledProfile p R (V ^ (1 / p)) q g y) =
      V ^ (1 / p) • powerWellMoment V p R q g := by
  let t := V ^ (1 / p)
  have ht : 0 < t := Real.rpow_pos_of_pos hV _
  have htp : t ^ p = V := by
    rw [show t = V ^ (1 / p) from rfl, ← Real.rpow_mul hV.le, one_div_mul_cancel hp.ne',
      Real.rpow_one]
  let F := fun z : ℝ => Real.exp (-q (z / t) * z ^ p) • g (z / t)
  have heq : (∫ x in (0 : ℝ)..R, F (t * x)) = powerWellMoment V p R q g := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hR.le] at hx
    change Real.exp (-q (t*x/t) * (t*x)^p) • g (t*x/t) = Real.exp (-V * q x * x ^ p) • g x
    rw [mul_div_cancel_left₀ _ ht.ne', Real.mul_rpow ht.le hx.1, htp]
    rw [show -q x * (V * x ^ p) = -V * q x * x ^ p by ring]
  calc
    _ = ∫ y in Ioc (0 : ℝ) (t*R), F y :=
      setIntegral_indicator (s := Ioi (0 : ℝ)) measurableSet_Iic
    _ = ∫ y in (0 : ℝ)..t*R, F y :=
      (intervalIntegral.integral_of_le (mul_nonneg ht.le hR.le)).symm
    _ = t • ∫ x in (0 : ℝ)..R, F (t*x) := by
      simpa only [mul_zero] using
        (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := R) F t).symm
    _ = _ := congrArg (fun z : ℂ => t • z) heq

lemma scaledProfile_limit {p R : ℝ} (hp : 0 < p) (hR : 0 < R)
    {q : ℝ → ℝ} (hq : Continuous q) (hpos : ∀ x ∈ Icc 0 R, 0 < q x)
    {g : ℝ → ℂ} (hg : Continuous g) :
    Tendsto (fun t : ℝ => ∫ y in Ioi (0 : ℝ), scaledProfile p R t q g y) atTop
      (𝓝 (powerWellWeight p (q 0) • g 0)) := by
  have hnonempty : (Icc 0 R).Nonempty := ⟨0, left_mem_Icc.mpr hR.le⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hnonempty hq.continuousOn
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hnonempty hg.norm.continuousOn
  let B := fun y : ℝ => Real.exp (-q a * y ^ p) * ‖g b‖
  have hB : IntegrableOn B (Ioi 0) := by
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow (p := p) (b := q a)
      (s := (0 : ℝ)) (by norm_num) hp (hpos a ha)
    simp only [Real.rpow_zero, one_mul] at H
    exact H.mul_const _
  have hc : Continuous (fun x : ℝ => x ^ p) := Real.continuous_rpow_const hp.le
  have hm (t : ℝ) : AEStronglyMeasurable (scaledProfile p R t q g) (volume.restrict (Ioi 0)) := by
    have hdiv : Continuous (fun z : ℝ => z / t) := continuous_id.div_const t
    exact (((hq.comp hdiv).neg.mul hc).rexp.smul (hg.comp hdiv)).aestronglyMeasurable.indicator
      measurableSet_Iic
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      ‖scaledProfile p R t q g y‖ ≤ B y := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y (hy : 0 < y)
    by_cases h : y ≤ t * R
    · have hmem : y / t ∈ Icc 0 R :=
        ⟨div_nonneg hy.le ht.le, (div_le_iff₀ ht).mpr (by simpa only [mul_comm R t] using h)⟩
      rw [scaledProfile, indicator_of_mem (show y ∈ Iic (t * R) from h), norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_mul _ (isMaxOn_iff.mp hmax _ hmem) (norm_nonneg _) (Real.exp_pos _).le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (isMinOn_iff.mp hmin _ hmem)) (Real.rpow_nonneg hy.le _))
    · rw [scaledProfile, indicator_of_notMem (show y ∉ Iic (t * R) from h), norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hlim (y : ℝ) : Tendsto (fun t : ℝ => scaledProfile p R t q g y) atTop
      (𝓝 (Real.exp (-q 0 * y ^ p) • g 0)) := by
    have ht : Tendsto (fun t : ℝ => y / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hu := ((((hq.tendsto 0).comp ht).neg.mul_const (y ^ p)).rexp).smul ((hg.tendsto 0).comp ht)
    apply hu.congr'
    filter_upwards [(tendsto_id.atTop_mul_const hR).eventually_ge_atTop y] with t ht
    rw [scaledProfile, indicator_of_mem (show y ∈ Iic (t * R) from ht)]
    rfl
  have h := tendsto_integral_filter_of_dominated_convergence B (.of_forall hm) hbound hB
    (.of_forall hlim)
  simpa only [integral_smul_const, integral_exp_neg_mul_rpow hp (hpos 0 (left_mem_Icc.mpr hR.le)),
    powerWellWeight] using h

/-- For p,R > 0, let the energy excess on [0,R] be q(x)x^p, with continuous q strictly positive on
the interval and continuous insertion g. The scaled integral tends to q(0)^(−1/p) Γ(1+1/p) g(0). -/
theorem powerWellMoment_tendsto {p R : ℝ} (hp : 0 < p) (hR : 0 < R)
    {q : ℝ → ℝ} (hq : Continuous q) (hpos : ∀ x ∈ Icc 0 R, 0 < q x)
    {g : ℝ → ℂ} (hg : Continuous g) :
    Tendsto (fun V : ℝ => V ^ (1 / p) • powerWellMoment V p R q g) atTop
      (𝓝 (powerWellWeight p (q 0) • g 0)) := by
  apply ((scaledProfile_limit hp hR hq hpos hg).comp (tendsto_rpow_atTop (one_div_pos.mpr hp))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  exact scaledProfile_integral hp hR hV q g

/-- For a positive continuous profile factor on [0,R] with R > 0, and a continuous insertion, the
side contributes zero on the V^(1/P) scale if 0 < p < P. At p = P its endpoint coefficient
survives. -/
theorem powerWellMoment_dominant_scale {p P R : ℝ} (hp : 0 < p) (hpP : p ≤ P) (hR : 0 < R)
    {q : ℝ → ℝ} (hq : Continuous q) (hpos : ∀ x ∈ Icc 0 R, 0 < q x)
    {g : ℝ → ℂ} (hg : Continuous g) :
    Tendsto (fun V : ℝ => V ^ (1 / P) • powerWellMoment V p R q g) atTop
      (𝓝 (if p = P then powerWellWeight p (q 0) • g 0 else 0)) := by
  rcases hpP.eq_or_lt with rfl | hlt
  · simpa using powerWellMoment_tendsto hp hR hq hpos hg
  rw [ite_eq_right hlt.ne]
  have hi : 0 < 1 / p - 1 / P := sub_pos.mpr (one_div_lt_one_div_of_lt hp hlt)
  have ht := (tendsto_rpow_neg_atTop hi).smul (powerWellMoment_tendsto hp hR hq hpos hg)
  rw [zero_smul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  rw [smul_smul, ← Real.rpow_add hV]
  congr 2
  ring

/-- With continuous positive profile factors on finite intervals of positive length, continuous
insertions and 0 < pᵢ ≤ P, the V^(1/P)-scaled sum retains the terms with pᵢ = P. If all exponents
are strictly smaller than P, its limit is zero. -/
theorem finitePowerWells_scaled {ι : Type*} [Fintype ι] (P : ℝ) (p R : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hpP : ∀ i, p i ≤ P) (hR : ∀ i, 0 < R i)
    (q : ι → ℝ → ℝ) (hq : ∀ i, Continuous (q i)) (hpos : ∀ i x, x ∈ Icc 0 (R i) → 0 < q i x)
    (u : ι → ℝ → ℂ) (hu : ∀ i, Continuous (u i)) :
    Tendsto (fun V : ℝ => V ^ (1 / P) • ∑ i, powerWellMoment V (p i) (R i) (q i) (u i))
      atTop (𝓝 (∑ i, if p i = P then powerWellWeight (p i) (q i 0) • u i 0 else 0)) := by
  have H (i : ι) := powerWellMoment_dominant_scale (hp i) (hpP i) (hR i) (hq i) (hpos i) (hu i)
  simpa only [Finset.smul_sum] using tendsto_finsetSum Finset.univ (fun i _ => H i)

/-- A nonzero limit of the scaled denominator makes both factors eventually nonzero.
The common real scale therefore cancels in the ratio. -/
theorem scaled_local_ratio {N D : ℝ → ℂ} {s : ℝ → ℝ} {a b : ℂ}
    (hn : Tendsto (fun V => s V • N V) atTop (𝓝 a))
    (hd : Tendsto (fun V => s V • D V) atTop (𝓝 b)) (hb : b ≠ 0) :
    (∀ᶠ V in atTop, D V ≠ 0) ∧ Tendsto (fun V => N V / D V) atTop (𝓝 (a / b)) := by
  apply common_factor_ratio (c := fun V => (s V : ℂ)) (a := a) (b := b)
  · simpa only [Complex.real_smul] using hn
  · simpa only [Complex.real_smul] using hd
  · exact hb

/-- The parameter measures distance from the lower-energy endpoint of an arc.
Either orientation is allowed. -/
def powerArcPoint (a b : ℝ) (fromRight : Bool) (x : ℝ) : Circle :=
  ((if fromRight then b - x else a + x : ℝ) : Circle)

lemma powerArcPoint_continuous (a b : ℝ) (r : Bool) : Continuous (powerArcPoint a b r) := by
  cases r
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.add continuous_id)
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.sub continuous_id)

/-- A finite partition of one period into one-sided intervals. Along an interval the
energy excess equals a positive continuous factor times a positive power of the
distance to its chosen endpoint. Adjacent intervals may share a minimum. -/
structure PowerWellPartition (f : Circle → ℝ) (n : ℕ) where
  cut : ℕ → ℝ
  period : cut n = cut 0 + 1
  increasing : ∀ i : Fin n, cut i < cut (i + 1 : ℕ)
  fromRight : Fin n → Bool
  exponent : Fin n → ℝ
  exponent_pos : ∀ i, 0 < exponent i
  factor : Fin n → ℝ → ℝ
  continuous_factor : ∀ i, Continuous (factor i)
  factor_pos : ∀ (i : Fin n) x, x ∈ Icc 0 (cut (i + 1 : ℕ) - cut i) → 0 < factor i x
  level : ℝ
  profile : ∀ (i : Fin n) x, x ∈ Icc 0 (cut (i + 1 : ℕ) - cut i) →
    f (powerArcPoint (cut i) (cut (i + 1 : ℕ)) (fromRight i) x) - level =
      factor i x * x ^ exponent i

namespace PowerWellPartition

variable {f : Circle → ℝ} {n : ℕ} (A : PowerWellPartition f n)

abbrev radius (i : Fin n) : ℝ := A.cut (i + 1 : ℕ) - A.cut i
abbrev point (i : Fin n) := powerArcPoint (A.cut i) (A.cut (i + 1 : ℕ)) (A.fromRight i)

/-- Sum of endpoint coefficients for the sides with exponent exactly P. For P greater than every side
exponent this sum is zero. -/
def leading (P : ℝ) (u : Circle → ℂ) : ℂ :=
  ∑ i, if A.exponent i = P then
    powerWellWeight (A.exponent i) (A.factor i 0) • u (A.point i 0) else 0

lemma arc_integral (i : Fin n) (V : ℝ) (u : Circle → ℂ) :
    (∫ x in A.cut i..A.cut (i + 1 : ℕ), Real.exp (-V * (f (x : Circle) - A.level)) • u (x : Circle)) =
      powerWellMoment V (A.exponent i) (A.radius i) (A.factor i) (fun x => u (A.point i x)) := by
  let G := fun z : Circle => Real.exp (-V * (f z - A.level)) • u z
  have hchange : (∫ x in (0 : ℝ)..A.radius i, G (A.point i x)) =
      ∫ x in A.cut i..A.cut (i + 1 : ℕ), G (x : Circle) := by
    cases hr : A.fromRight i
    · simpa only [point, powerArcPoint, hr, Bool.false_eq_true, ite_false, add_zero, radius,
        add_sub_cancel] using intervalIntegral.integral_comp_add_left
          (a := 0) (b := A.radius i) (fun x : ℝ => G (x : Circle)) (A.cut i)
    · simpa only [point, powerArcPoint, hr, ite_true, sub_zero, radius, sub_sub_cancel] using
        intervalIntegral.integral_comp_sub_left (a := 0) (b := A.radius i)
          (fun x : ℝ => G (x : Circle)) (A.cut (i + 1 : ℕ))
  refine hchange.symm.trans (intervalIntegral.integral_congr ?_)
  intro x hx
  rw [uIcc_of_le (sub_nonneg.mpr (A.increasing i).le)] at hx
  dsimp only [G]
  rw [A.profile i x hx, mul_assoc]

lemma centered_moment_eq_sum (V : ℝ) (hf : Continuous f) {u : Circle → ℂ}
    (hu : Continuous u) :
    moment V (fun z => f z - A.level) u =
      ∑ i, powerWellMoment V (A.exponent i) (A.radius i) (A.factor i) (fun x => u (A.point i x)) := by
  let G := fun z : Circle => Real.exp (-V * (f z - A.level)) • u z
  have hG : Continuous G := ((continuous_const.mul (hf.sub continuous_const)).rexp).smul hu
  have hc : Continuous (fun x : ℝ => G (x : Circle)) := hG.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hi := intervalIntegral.sum_integral_adjacent_intervals (f := fun x : ℝ => G (x : Circle))
    (μ := volume) (a := A.cut) (n := n) (fun k _ => hc.intervalIntegrable _ _)
  rw [← Fin.sum_univ_eq_sum_range] at hi
  have hz : moment V (fun z => f z - A.level) u = ∫ y : Circle, G y := by
    simp only [moment, AddCircle.integral_haarAddCircle, inv_one, one_smul, G]
  rw [hz, ← AddCircle.intervalIntegral_preimage 1 (A.cut 0), ← A.period, ← hi]
  exact Finset.sum_congr rfl fun i _ => A.arc_integral i V u

/-- On the original circle, a profile on every part of a partition suffices to
determine the leading moment. The common minimum energy is subtracted here. -/
theorem centered_moment_scaled (P : ℝ) (hP : ∀ i, A.exponent i ≤ P)
    (hf : Continuous f) {u : Circle → ℂ} (hu : Continuous u) :
    Tendsto (fun V : ℝ => V ^ (1 / P) • moment V (fun z => f z - A.level) u)
      atTop (𝓝 (A.leading P u)) := by
  simp only [A.centered_moment_eq_sum _ hf hu]
  exact finitePowerWells_scaled P A.exponent A.radius A.exponent_pos hP
    (fun i => sub_pos.mpr (A.increasing i)) A.factor A.continuous_factor A.factor_pos
    (fun i x => u (A.point i x)) (fun i => hu.comp (powerArcPoint_continuous _ _ _))


/-- On a finite partition into power-law arcs, the centered moment ratio tends to the
quotient of the leading coefficients when the leading denominator is nonzero. -/
theorem centered_ratio (P : ℝ) (hP : ∀ i, A.exponent i ≤ P)
    (hf : Continuous f) {g d : Circle → ℂ} (hg : Continuous g) (hd : Continuous d)
    (hb : A.leading P d ≠ 0) :
    (∀ᶠ V : ℝ in atTop, moment V (fun x => f x - A.level) d ≠ 0) ∧
    Tendsto (fun V : ℝ => moment V (fun x => f x - A.level) g /
      moment V (fun x => f x - A.level) d) atTop (𝓝 (A.leading P g / A.leading P d)) :=
  scaled_local_ratio (A.centered_moment_scaled P hP hf hg) (A.centered_moment_scaled P hP hf hd) hb

theorem moment_sub_const (V c : ℝ) (u : Circle → ℂ) :
    moment V (fun z => f z - c) u = Real.exp (V * c) • moment V f u := by
  unfold moment
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with z
  rw [smul_smul, ← Real.exp_add, show -V * (f z - c) = V * c + -V * f z by ring]

/-- Suppose P bounds every arc exponent from above. At the original energy level the
leading quotient uses the arcs with exponent P, provided their combined denominator
coefficient is nonzero. -/
theorem moment_ratio (P : ℝ) (hP : ∀ i, A.exponent i ≤ P)
    (hf : Continuous f) {g d : Circle → ℂ} (hg : Continuous g) (hd : Continuous d)
    (hb : A.leading P d ≠ 0) :
    (∀ᶠ V : ℝ in atTop, moment V f d ≠ 0) ∧
    Tendsto (fun V : ℝ => moment V f g / moment V f d) atTop
      (𝓝 (A.leading P g / A.leading P d)) := by
  have scaled (u : Circle → ℂ) (hu : Continuous u) :
      Tendsto (fun V : ℝ => (V ^ (1 / P) * Real.exp (V * A.level)) • moment V f u)
        atTop (𝓝 (A.leading P u)) := by
    simpa only [moment_sub_const, smul_smul] using A.centered_moment_scaled P hP hf hu
  exact scaled_local_ratio (scaled g hg) (scaled d hd) hb

/-- Fixed Fourier sector on a finite partition into power-law arcs. -/
theorem fixedRatio_limit (P : ℝ) (hP : ∀ i, A.exponent i ≤ P) (hf : Continuous f)
    {g : Circle → ℂ} (hg : Continuous g) (q : ℤ)
    (hb : A.leading P (fourier (-q)) ≠ 0) :
    (∀ᶠ V : ℝ in atTop, fourierCoeff (weighted V f (fun _ => 1)) q ≠ 0) ∧
    Tendsto (fun V => fixedRatio V f g q) atTop
      (𝓝 (A.leading P (fun x => fourier (-q) x * g x) / A.leading P (fourier (-q)))) := by
  simpa only [fourierCoeff_weighted, mul_one, fixedRatio_eq_moments] using
    A.moment_ratio P hP hf (g := fun x => fourier (-q) x * g x) (d := fun x => fourier (-q) x)
      ((fourier (-q)).continuous.mul hg) (fourier (-q)).continuous hb

/-- Fixed sharp cutoff on a finite partition into power-law arcs. -/
theorem sharpRatio_limit (P : ℝ) (hP : ∀ i, A.exponent i ≤ P) (hf : Continuous f)
    {g : Circle → ℂ} (hg : Continuous g) (K : ℕ) (t : Circle)
    (hb : A.leading P (sharpKernel K t) ≠ 0) :
    (∀ᶠ V : ℝ in atTop, sharpSum (weighted V f (fun _ => 1)) K t ≠ 0) ∧
    Tendsto (fun V => sharpRatio V f g K t) atTop
      (𝓝 (A.leading P (fun x => sharpKernel K t x * g x) / A.leading P (sharpKernel K t))) := by
  simpa only [sharpSum_weighted _ hf continuous_const, mul_one, sharpRatio_eq_moments _ hf hg] using
    A.moment_ratio P hP hf (g := fun x => sharpKernel K t x * g x) (d := sharpKernel K t)
      ((sharpKernel_continuous K t).mul hg) (sharpKernel_continuous K t) hb

end PowerWellPartition

/-- Finite sharp sum of the nth charge moment divided by the partition sum. A normalized charge
statistic requires a nonzero partition sum. -/
def cutoffChargeMoment (n : ℕ) (V : ℝ) (f : Circle → ℝ) (K : ℕ) (t : Circle) : ℂ :=
  (∑ q ∈ Finset.Icc (-(K : ℤ)) K,
    ((q : ℂ)^n * fourier q t) * fourierCoeff (weighted V f (fun _ => 1)) q) /
      sharpSum (weighted V f (fun _ => 1)) K t

theorem cutoffChargeMoment_tendsto {f : Circle → ℝ} {m : Circle} (hf : Continuous f)
    (hm : ∀ x, x ≠ m → f m < f x) (n K : ℕ) (t : Circle) (hreg : sharpKernel K t m ≠ 0) :
    Tendsto (fun V => cutoffChargeMoment n V f K t) atTop
      (𝓝 (∑ q ∈ Finset.Icc (-(K : ℤ)) K,
        ((q : ℂ)^n * fourier q t) * (fourier (-q) m / sharpKernel K t m))) := by
  let a := fun V => weighted V f (fun _ => 1)
  have terms (q : ℤ) : Tendsto (fun V => fourierCoeff (a V) q / sharpSum (a V) K t)
      atTop (𝓝 (fourier (-q) m / sharpKernel K t m)) := by
    have H := (moment_div_mass_tendsto hf hm (fourier (-q)).continuous).div
      (moment_div_mass_tendsto hf hm (sharpKernel_continuous K t)) hreg
    apply H.congr
    intro V
    have hmass : (mass V f : ℂ) ≠ 0 := by exact_mod_cast (mass_pos V hf).ne'
    simp only [a, fourierCoeff_weighted, mul_one, sharpSum_weighted V hf continuous_const,
      Pi.div_apply, div_div_div_cancel_right₀ hmass]
  have H := tendsto_finsetSum (Finset.Icc (-(K : ℤ)) K)
    (fun q _ => (terms q).const_mul ((q : ℂ)^n * fourier q t))
  apply H.congr
  intro V
  simp only [cutoffChargeMoment, Finset.sum_div, a, mul_div_assoc]

/-- For a continuous energy with a unique minimum and a fixed regular cutoff, the raw second charge
moment per volume and the connected variance per volume both tend to zero as real volume
increases. The weights may be complex. -/
theorem cutoff_susceptibility_tendsto {f : Circle → ℝ} {m : Circle} (hf : Continuous f)
    (hm : ∀ x, x ≠ m → f m < f x) (K : ℕ) (t : Circle) (hreg : sharpKernel K t m ≠ 0) :
    Tendsto (fun V : ℝ => cutoffChargeMoment 2 V f K t / (V : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun V : ℝ =>
      (cutoffChargeMoment 2 V f K t - (cutoffChargeMoment 1 V f K t)^2) / (V : ℂ))
        atTop (𝓝 0) := by
  have H := cutoffChargeMoment_tendsto hf hm 2 K t hreg
  have G := cutoffChargeMoment_tendsto hf hm 1 K t hreg
  have hp : Tendsto (fun V : ℝ => (V : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  constructor
  · simpa only [div_eq_mul_inv, mul_zero] using H.mul hp
  · simpa only [div_eq_mul_inv, mul_zero] using (H.sub (G.pow 2)).mul hp

/-- Partition function reconstructed from all sectors by Fejér summation at
fixed volume. Its argument is the physical angle in radians. -/
def reconstructedPartition (V : ℝ) (f : Circle → ℝ) (θ : ℝ) : ℝ :=
  (limUnder atTop (fun N => fejerSum (weighted V f (fun _ => 1)) N
    ((θ / (2 * Real.pi) : ℝ) : Circle))).re

theorem reconstructedPartition_eq (V : ℝ) {f : Circle → ℝ} (hf : Continuous f) (θ : ℝ) :
    reconstructedPartition V f θ = Real.exp (-V * f ((θ / (2 * Real.pi) : ℝ) : Circle)) := by
  have hc : Continuous (weighted V f (fun _ => (1 : ℂ))) := weighted_continuous V hf continuous_const
  have ht := fejerSum_tendsto (circle_integrable hc)
    (hc.continuousAt (x := ((θ / (2 * Real.pi) : ℝ) : Circle)))
  rw [reconstructedPartition, ht.limUnder_eq]
  simp only [weighted, Complex.real_smul, mul_one, Complex.ofReal_re]

/-- Minus the second derivative of the reconstructed log partition in the physical angle, divided by
volume. Its physical interpretation below uses positive volume and a twice differentiable angular
energy. -/
def fullSusceptibility (V : ℝ) (f : Circle → ℝ) (θ : ℝ) : ℝ :=
  -iteratedDeriv 2 (fun α => Real.log (reconstructedPartition V f α)) θ / V

theorem fullSusceptibility_eq {V : ℝ} (hV : 0 < V) {f : Circle → ℝ} (hf : Continuous f) (θ : ℝ)
    (h2 : ContDiffAt ℝ 2 (fun α : ℝ => f ((α / (2 * Real.pi) : ℝ) : Circle)) θ) :
    fullSusceptibility V f θ =
      iteratedDeriv 2 (fun α : ℝ => f ((α / (2 * Real.pi) : ℝ) : Circle)) θ := by
  have hlog : (fun α => Real.log (reconstructedPartition V f α)) =
      (fun α : ℝ => -V * f ((α / (2 * Real.pi) : ℝ) : Circle)) := by
    funext α
    rw [reconstructedPartition_eq V hf, Real.log_exp]
  rw [fullSusceptibility, hlog, iteratedDeriv_const_mul (-V) h2]
  field_simp

/-- The factor 1/(2π)² converts curvature in turns into curvature in radians. -/
theorem fullSusceptibility_turns {V : ℝ} (hV : 0 < V) {f : Circle → ℝ} (hf : Continuous f)
    (h2 : ContDiff ℝ 2 (fun y : ℝ => f (y : Circle))) (θ : ℝ) :
    fullSusceptibility V f θ =
      iteratedDeriv 2 (fun y : ℝ => f (y : Circle)) (θ / (2 * Real.pi)) / (2 * Real.pi)^2 := by
  let c : ℝ := (2 * Real.pi)⁻¹
  have hp : (fun α : ℝ => f ((α / (2 * Real.pi) : ℝ) : Circle)) =
      (fun α : ℝ => f ((c * α : ℝ) : Circle)) := by
    funext α
    simp [c, div_eq_mul_inv, mul_comm]
  have hd : ContDiff ℝ 2 (fun α : ℝ => f ((c * α : ℝ) : Circle)) :=
    h2.comp (contDiff_const.mul contDiff_id)
  rw [fullSusceptibility_eq hV hf θ (hp ▸ hd.contDiffAt), hp,
    iteratedDeriv_comp_const_mul h2 c]
  simp only [c, div_eq_mul_inv, inv_pow, mul_comm]

theorem gas_physical_angle (κ θ : ℝ) :
    gasDensity κ ((θ / (2*Real.pi) : ℝ) : Circle) = -(2*κ) * Real.cos θ := by
  unfold gasDensity
  rw [fourier_coe_apply]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) *
      ((θ / (2*Real.pi) : ℝ) : ℂ) / (1 : ℂ) = (θ : ℂ) * Complex.I := by
    push_cast
    field_simp
  simp only [Complex.ofReal_one]
  rw [he, Complex.exp_ofReal_mul_I_re]

theorem gas_fullSusceptibility {V : ℝ} (hV : 0 < V) (κ θ : ℝ) :
    fullSusceptibility V (gasDensity κ) θ = 2 * κ * Real.cos θ := by
  have hg := funext (gas_physical_angle κ)
  have h2 : ContDiffAt ℝ 2 (fun α => -(2 * κ) * Real.cos α) θ :=
    (contDiff_const.mul Real.contDiff_cos).contDiffAt
  rw [fullSusceptibility_eq hV (gasDensity_continuous κ) θ (hg ▸ h2), hg,
    iteratedDeriv_const_mul_field]
  have hc : iteratedDeriv 2 Real.cos θ = -Real.cos θ := by
    rw [show (2 : ℕ) = 1+1 by rfl, Real.iteratedDeriv_add_one_cos]
    simp
  rw [hc]
  ring

/-- At zero angle and positive gas activity κ, the connected global charge variance per volume tends
to zero at each fixed cutoff. Removing the cutoff first gives the negative angular curvature of
the reconstructed log partition divided by volume, equal to 2κ at every positive volume. -/
theorem gas_susceptibility_orders {κ : ℝ} (hκ : 0 < κ) (K : ℕ) :
    Tendsto (fun V : ℝ => (cutoffChargeMoment 2 V (gasDensity κ) K 0 -
        (cutoffChargeMoment 1 V (gasDensity κ) K 0)^2) / (V : ℂ)) atTop (𝓝 0) ∧
    ∀ V : ℝ, 0 < V → fullSusceptibility V (gasDensity κ) 0 = 2 * κ := by
  refine ⟨(cutoff_susceptibility_tendsto (gasDensity_continuous κ) (gasDensity_unique_min hκ)
    K 0 (sharpKernel_self_ne_zero K 0)).2, fun V hV => ?_⟩
  rw [gas_fullSusceptibility hV, Real.cos_zero, mul_one]

def cutoffCorrelator_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_183.regular_sharp_limit"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 545
    lineEnd := 553
    latexLabel := some "correlation:function"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-01", "Ai:2024cnp#ASSUMP-02"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02", "Ai:2024cnp#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def fixedSector_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_183.fixedRatio_limit"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 154
    lineEnd := 160
    latexLabel := some "partition:function:sectors"
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def sectorSumFirst_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_183.fejerRatio_tendsto_full"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 173
    lineEnd := 182
    latexLabel := some "partition:function:wrong:limits"
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def globalResponse_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_183.gas_susceptibility_orders"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 92
    lineEnd := 92
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_183
