import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_102
import LeanHEP.Topics.StrongCP.Extensions.T001_103
import Mathlib

/-!
# Fractional charge in a window

Ai:2020ptm, CPlimits.tex L1961 and L2136–2140. Ai:2024cnp,
cpconservation.tex L606. Both signs have the same intensity κ.
We sum the independent finite-volume weights and study the resulting
characteristic function. The line estimates concern integrated profiles.

@philip-soerensen-physics | GPT-6.3-Astra | Ultra
-/

open Filter MeasureTheory Topology Set LeanHEP
open LeanHEP.Topics.StrongCP.Extensions.T001_102
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_112

def phi {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X → ℝ) (κ t : ℝ) :=
  Real.exp (2 * κ * ∫ x, (Real.cos (t * p x) - 1) ∂μ)


section Gas
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (p : X → ℝ) (κ : ℝ)

def wave (t : ℝ) (x : X) := Complex.exp (↑(t * p x) * Complex.I)

def mode (t : ℝ) := (κ : ℂ) * ∫ x, wave p t x ∂μ

theorem finite_product (t : ℝ) (n k : ℕ) :
    (∫ z, (∏ i, (κ : ℂ) * wave p t (z.1 i)) * ∏ j, (κ : ℂ) * wave p (-t) (z.2 j)
      ∂(Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin k => μ))) =
      mode μ p κ t ^ n * mode μ p κ (-t) ^ k := by
  rw [integral_prod_mul (fun x : Fin n → X => ∏ i, (κ : ℂ) * wave p t (x i))
    (fun x : Fin k → X => ∏ j, (κ : ℂ) * wave p (-t) (x j)),
    integral_fintype_prod_eq_pow (fun x => (κ : ℂ) * wave p t x),
    integral_fintype_prod_eq_pow (fun x => (κ : ℂ) * wave p (-t) x)]
  simp [mode, integral_const_mul]

theorem wave_integrable (hp : Measurable p) (t : ℝ) : Integrable (wave p t) μ := by
  refine Integrable.of_bound (by unfold wave; fun_prop) 1 ?_
  exact Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I (t * p x)).le

theorem phase_exponent (hp : Measurable p) (t : ℝ) :
    -(2 * (κ : ℂ) * μ.real univ) + (mode μ p κ t + mode μ p κ (-t)) =
      ↑(2 * κ * ∫ x, (Real.cos (t * p x) - 1) ∂μ) := by
  have hc : Integrable (fun x => Real.cos (t * p x)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
    exact Real.abs_cos_le_one _
  have he (x : X) : wave p t x + wave p (-t) x = 2 * ↑(Real.cos (t * p x)) := by
    rw [wave, wave, neg_mul t, Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  rw [mode, mode, ← mul_add, ← integral_add (wave_integrable μ p hp t)
    (wave_integrable μ p hp (-t)), integral_sub hc (integrable_const 1), integral_const,
    smul_eq_mul, mul_one]
  simp_rw [he, integral_const_mul, integral_complex_ofReal]
  push_cast
  ring

theorem poisson_cf (hp : Measurable p) (t : ℝ) :
    HasSum (fun nk : ℕ × ℕ => Complex.exp (-(2 * (κ : ℂ) * μ.real univ)) *
      (mode μ p κ t ^ nk.1 / nk.1.factorial * (mode μ p κ (-t) ^ nk.2 / nk.2.factorial)))
      (phi μ p κ t : ℂ) := by
  rw [phi, Complex.ofReal_exp, ← phase_exponent μ p κ hp t, Complex.exp_add, Complex.exp_add]
  exact (hasSum_prod_mul (hasSum_exp_series _) (hasSum_exp_series _)).mul_left _

def offset (t : ℝ) := ∫ x, (Real.cos (t * p x) - 1) ∂μ
def velocity (t : ℝ) := ∫ x, -Real.sin (t * p x) * p x ∂μ

theorem offset_deriv (hp : Measurable p) (hb : ∀ x, |p x| ≤ 1) (t : ℝ) :
    HasDerivAt (offset μ p) (velocity μ p t) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => Real.cos (u * p x) - 1) (F' := fun u x => -Real.sin (u * p x) * p x)
    (μ := μ) (x₀ := t) (bound := fun _ => 1) (univ_mem)
    (Eventually.of_forall fun u => by fun_prop)
    (Integrable.of_bound (by fun_prop) 2 ?_) (by fun_prop) ?_
    (integrable_const _) ?_).2
  · exact Eventually.of_forall fun x => (abs_sub _ _).trans (by
      linarith [Real.abs_cos_le_one (t * p x), abs_one (α := ℝ)])
  · refine Eventually.of_forall fun x u _ => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)).trans (by simpa using hb x)
  · exact Eventually.of_forall fun x u _ => by
      simpa using (((hasDerivAt_id' u).mul_const (p x)).cos.sub_const 1)

theorem velocity_deriv (hp : Measurable p) (hb : ∀ x, |p x| ≤ 1) :
    HasDerivAt (velocity μ p) (-(∫ x, p x ^ 2 ∂μ)) 0 := by
  have he : (∫ x, -Real.cos (0 * p x) * p x ^ 2 ∂μ) = -(∫ x, p x ^ 2 ∂μ) := by
    simp [integral_neg]
  rw [← he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => -Real.sin (u * p x) * p x)
    (F' := fun u x => -Real.cos (u * p x) * p x ^ 2)
    (μ := μ) (x₀ := (0 : ℝ)) (bound := fun _ => 1) univ_mem
    (Eventually.of_forall fun u => by fun_prop) (by simp) (by fun_prop) ?_
    (integrable_const _) ?_).2
  · refine Eventually.of_forall fun x u _ => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
    exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (sq_nonneg _)).trans
      (by rw [one_mul]; exact pow_le_one₀ (abs_nonneg _) (hb x))
  · refine Eventually.of_forall fun x u _ => ?_
    simpa [sq, mul_assoc] using ((((hasDerivAt_id' u).mul_const (p x)).sin.neg).mul_const (p x))

theorem phi_deriv (hp : Measurable p) (hb : ∀ x, |p x| ≤ 1) (t : ℝ) :
    HasDerivAt (phi μ p κ) (phi μ p κ t * (2 * κ * velocity μ p t)) t :=
  ((offset_deriv μ p hp hb t).const_mul (2 * κ)).exp

theorem phi_moments (hp : Measurable p) (hb : ∀ x, |p x| ≤ 1) :
    HasDerivAt (phi μ p κ) 0 0 ∧
    HasDerivAt (deriv (phi μ p κ)) (-(2 * κ * ∫ x, p x ^ 2 ∂μ)) 0 := by
  have h : HasDerivAt (phi μ p κ) 0 0 := by
    simpa [velocity] using phi_deriv μ p κ hp hb 0
  have he : deriv (phi μ p κ) = fun t => phi μ p κ t * (2 * κ * velocity μ p t) :=
    funext fun t => (phi_deriv μ p κ hp hb t).deriv
  refine ⟨h, ?_⟩
  rw [he]
  have hd := h.mul ((velocity_deriv μ p hp hb).const_mul (2 * κ))
  rw [zero_mul, zero_add, show phi μ p κ 0 = 1 by simp [phi], one_mul, mul_neg] at hd
  exact hd

theorem gas_moments (hp : Measurable p) (hb : ∀ x, |p x| ≤ 1) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (h₂ : MemLp id 2 ν)
    (hν : charFun ν = fun t => (phi μ p κ t : ℂ)) :
    (∫ q, q ∂ν) = 0 ∧ (∫ q, q ^ 2 ∂ν) = 2 * κ * ∫ x, p x ^ 2 ∂μ := by
  obtain ⟨h,h'⟩ := phi_moments μ p κ hp hb
  have he : deriv (charFun ν) = fun t => ((deriv (phi μ p κ) t : ℝ) : ℂ) := by
    rw [hν]
    funext t
    rw [(phi_deriv μ p κ hp hb t).ofReal_comp.deriv, (phi_deriv μ p κ hp hb t).deriv]
  have h1 := iteratedDeriv_charFun_zero (μ := ν) (n := 1)
    (h₂.mono_exponent (by norm_num))
  have h2 := iteratedDeriv_charFun_zero (μ := ν) (n := 2) (by simpa using h₂)
  rw [iteratedDeriv_one, he] at h1
  rw [iteratedDeriv_succ, iteratedDeriv_one, he, h'.ofReal_comp.deriv] at h2
  simp [h.deriv, Complex.I_ne_zero] at h1
  simp [Complex.I_sq] at h2
  refine ⟨h1, Complex.ofReal_injective ?_⟩
  push_cast
  exact h2.symm

end Gas

/-- For κ > 0 and integrable 0 ≤ p ≤ 1 of total mass L > 0, the loss from
2κ per unit length is (2κ/L) ∫ p(1−p). -/
theorem point_comparison {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : X → ℝ} (hi : Integrable p μ) (hb : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) (hm : (∫ x, p x ∂μ) = L) :
    2 * κ - 2 * κ * (∫ x, p x ^ 2 ∂μ) / L =
        2 * κ * (∫ x, p x * (1 - p x) ∂μ) / L ∧
    2 * κ * (∫ x, p x ^ 2 ∂μ) / L ≤ 2 * κ := by
  have hs : ∀ x, p x ^ 2 ≤ p x := fun x => by
    simpa [sq] using mul_le_mul_of_nonneg_left (hb x).2 (hb x).1
  have hsq : Integrable (fun x => p x ^ 2) μ := hi.mono' (hi.aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hs x)
  constructor
  · have hv : (fun x => p x * (1 - p x)) = (fun x => p x - p x ^ 2) := by funext x; ring
    rw [hv, integral_sub hi hsq, hm]
    field_simp
  · rw [div_le_iff₀ hL]
    exact mul_le_mul_of_nonneg_left ((integral_mono hsq hi hs).trans_eq hm) (by positivity)

section Periodicity


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : X → ℝ} {κ : ℝ}

theorem cos_full_turn (u : ℝ) :
    Real.cos (2 * Real.pi * u) = 1 ↔ ∃ z : ℤ, u = (z : ℝ) := by
  rw [Real.cos_eq_one_iff, mul_comm (2 * Real.pi) u]
  exact exists_congr fun z =>
    ⟨fun h => (mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) h).symm,
      fun h => by rw [h]⟩

theorem integral_cos_full_turn (hp : Measurable p) :
    (∫ x, Real.cos (2 * Real.pi * p x) ∂μ) = μ.real Set.univ ↔
      ∀ᵐ x ∂μ, ∃ z : ℤ, p x = (z : ℝ) := by
  have hc : Integrable (fun x => Real.cos (2 * Real.pi * p x)) μ :=
    (integrable_const (1 : ℝ)).mono' (hp.const_mul _).cos.aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have he := integral_eq_zero_iff_of_nonneg
    (fun x => sub_nonneg.mpr (Real.cos_le_one _)) ((integrable_const (1 : ℝ)).sub hc)
  simp only [integral_sub (integrable_const (1 : ℝ)) hc,
    integral_const, smul_eq_mul, mul_one, sub_eq_zero] at he
  rw [eq_comm, he]
  exact eventually_congr (Eventually.of_forall fun x => by
    change 1 - Real.cos (2 * Real.pi * p x) = 0 ↔ _
    rw [sub_eq_zero, eq_comm, cos_full_turn])

theorem phi_two_pi (hκ : 0 < κ) (hp : Measurable p)
    (hu : ∀ᵐ x ∂μ, p x ∈ Set.Icc (0 : ℝ) 1) :
    phi μ p κ (2 * Real.pi) = 1 ↔ ∀ᵐ x ∂μ, p x = 0 ∨ p x = 1 := by
  have hc : Integrable (fun x => Real.cos (2 * Real.pi * p x)) μ :=
    (integrable_const (1 : ℝ)).mono' (hp.const_mul _).cos.aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [phi, Real.exp_eq_one_iff, mul_eq_zero, or_iff_right (by positivity : 2 * κ ≠ 0),
    integral_sub hc (integrable_const (1 : ℝ)), integral_const, smul_eq_mul, mul_one,
    sub_eq_zero, integral_cos_full_turn hp]
  refine eventually_congr (hu.mono fun x hx => ?_)
  constructor
  · rintro ⟨z, hz⟩
    rw [hz] at hx ⊢
    have h₀ : 0 ≤ z := by exact_mod_cast hx.1
    have h₁ : z ≤ 1 := by exact_mod_cast hx.2
    exact_mod_cast (show z = 0 ∨ z = 1 by omega)
  · rintro (h|h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩

theorem phi_periodic (hκ : 0 < κ) (hp : Measurable p)
    (hu : ∀ᵐ x ∂μ, p x ∈ Set.Icc (0 : ℝ) 1) :
    Function.Periodic (phi μ p κ) (2 * Real.pi) ↔ ∀ᵐ x ∂μ, p x = 0 ∨ p x = 1 := by
  constructor
  · intro h
    apply (phi_two_pi hκ hp hu).mp
    simpa [phi] using h 0
  · intro h t
    unfold phi
    apply congrArg Real.exp
    apply congrArg (2 * κ * ·)
    refine integral_congr_ae (h.mono fun x hx => ?_)
    rcases hx with hx|hx <;> simp [hx, Real.cos_add_two_pi]

theorem phase_periodic_iff (q : ℝ) :
    Function.Periodic (fun t : ℝ => Complex.exp (↑(t * q) * Complex.I)) (2 * Real.pi) ↔
      ∃ z : ℤ, q = (z : ℝ) := by
  constructor
  · intro h
    rw [← cos_full_turn]
    simpa [Complex.exp_re, Complex.mul_re, Complex.mul_im] using congrArg Complex.re (h 0)
  · rintro ⟨z, rfl⟩ t
    change Complex.exp (↑((t + 2 * Real.pi) * (z : ℝ)) * Complex.I) = _
    rw [show (↑((t + 2 * Real.pi) * (z : ℝ)) : ℂ) * Complex.I =
      ↑(t * (z : ℝ)) * Complex.I + z * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [IsFiniteMeasure μ] in
theorem law_integer_iff (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ t, (∫ q, Real.cos (t * q) ∂ν) = phi μ p κ t) :
    (∀ᵐ q ∂ν, ∃ z : ℤ, q = (z : ℝ)) ↔ phi μ p κ (2 * Real.pi) = 1 := by
  have h := integral_cos_full_turn (μ := ν) (p := fun q => q) measurable_id
  rwa [hν, probReal_univ, iff_comm] at h

theorem phi_full (μ : Measure X) [IsFiniteMeasure μ] (κ t : ℝ) :
    phi μ (fun _ => 1) κ t =
      Real.exp (2 * κ * μ.real Set.univ * (Real.cos t - 1)) := by
  simp [phi, integral_const, mul_assoc]

/-- A continuous captured fraction with strictly intermediate integral cannot be
binary almost everywhere on a connected centre domain with full support. -/
theorem proper_window_nonperiodic [TopologicalSpace X] [BorelSpace X]
    [PreconnectedSpace X] [μ.IsOpenPosMeasure]
    (hκ : 0 < κ) (hp : Continuous p) (hu : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hl : 0 < ∫ x, p x ∂μ) (hr : (∫ x, p x ∂μ) < μ.real Set.univ) :
    ¬ Function.Periodic (phi μ p κ) (2 * Real.pi) := by
  intro h
  have hb := (phi_periodic hκ hp.measurable (Eventually.of_forall hu)).mp h
  have he : (fun x => p x * p x) =ᵐ[μ] p := hb.mono fun x hx => by
    rcases hx with hx|hx <;> simp [hx]
  have hall := Measure.eq_of_ae_eq he (hp.mul hp) hp
  have hz (x : X) : p x = 0 ∨ p x = 1 := by
    have hm : p x * (p x - 1) = 0 := by
      rw [mul_sub, mul_one, sub_eq_zero]
      exact congrFun hall x
    rwa [mul_eq_zero, sub_eq_zero] at hm
  obtain ⟨a, ha⟩ : ∃ a, p a = 0 := by
    by_contra! h
    have hu' : p = fun _ => 1 := funext fun x => (hz x).resolve_left (h x)
    simp [hu', integral_const] at hr
  obtain ⟨b, hb'⟩ : ∃ b, p b = 1 := by
    by_contra! h
    have hu' : p = fun _ => 0 := funext fun x => (hz x).resolve_right (h x)
    simp [hu'] at hl
  obtain ⟨x, hx⟩ := intermediate_value_univ a b hp
    (show (1/2 : ℝ) ∈ Set.Icc (p a) (p b) by rw [ha, hb']; norm_num)
  have hbad := hz x
  norm_num [hx] at hbad

end Periodicity
section GeneralProfile

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

/-- Probability of the displaced point falling in the window [0,L]. -/
def captured (ρ : Measure ℝ) (L x : ℝ) := ρ.real (Icc (-x) (L-x))

theorem captured_integral {L : ℝ} (hL : 0 ≤ L) :
    Integrable (captured ρ L) ∧ (∫ x, captured ρ L x) = L := by
  let s := {p : ℝ × ℝ | p.1 + p.2 ∈ Icc 0 L}
  have hs : MeasurableSet s := measurableSet_Icc.preimage
    (measurable_fst.add measurable_snd)
  have he (x : ℝ) : Prod.mk x ⁻¹' s = Icc (-x) (L-x) := by
    ext z
    change 0 ≤ x + z ∧ x + z ≤ L ↔ -x ≤ z ∧ z ≤ L-x
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have he' (z : ℝ) : (fun x => (x,z)) ⁻¹' s = Icc (-z) (L-z) := by
    simpa only [s, preimage_ofPred_eq, add_comm z] using he z
  have hm : Measurable (fun x => ρ (Icc (-x) (L-x))) := by
    simp_rw [← he]
    exact measurable_measure_prodMk_left hs
  have ht : (∫⁻ x, ρ (Icc (-x) (L-x))) = ENNReal.ofReal L := by
    simp_rw [← he]
    rw [← Measure.prod_apply hs, Measure.prod_apply_symm hs]
    simp [he', Real.volume_Icc]
  constructor
  · exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by rw [ht]; finiteness)
  · unfold captured
    simp only [measureReal_def]
    rw [integral_toReal hm.aemeasurable (Eventually.of_forall fun _ => measure_lt_top _ _),
      ht, ENNReal.toReal_ofReal hL]

theorem captured_sq_le (L x : ℝ) : captured ρ L x ^ 2 ≤ captured ρ L x :=
  sq_le (show 0 ≤ captured ρ L x from measureReal_nonneg)
    (show captured ρ L x ≤ 1 from measureReal_le_one)

theorem captured_sq_integrable {L : ℝ} (hL : 0 ≤ L) :
    Integrable (fun x => captured ρ L x ^ 2) := by
  have hi := (captured_integral ρ hL).1
  refine hi.mono' (hi.aestronglyMeasurable.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact captured_sq_le ρ L x

theorem captured_centres_bounds {L : ℝ} (hL : 0 ≤ L) (R : ℝ)
    (D : Set ℝ) (hD : Icc R (L-R) ⊆ D) :
    (L - 2 * R) * ρ.real (Icc (-R) R) ^ 2 ≤ (∫ x in D, captured ρ L x ^ 2) ∧
    (∫ x in D, captured ρ L x ^ 2) ≤ L := by
  have hi := captured_sq_integrable ρ hL
  constructor
  · have hcore (x : ℝ) (hx : x ∈ Icc R (L-R)) :
        ρ.real (Icc (-R) R) ^ 2 ≤ captured ρ L x ^ 2 := by
      exact pow_le_pow_left₀ measureReal_nonneg
        (measureReal_mono (Icc_subset_Icc (neg_le_neg hx.1) (by linarith [hx.2]))) 2
    have hc := setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) hi.integrableOn
      measurableSet_Icc hcore
    refine le_trans ?_ (hc.trans (setIntegral_mono_set hi.integrableOn
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ h => hD h)))
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    exact mul_le_mul_of_nonneg_right ((show L - 2 * R = L-R-R by ring).le.trans
      (le_max_left _ _)) (sq_nonneg _)
  · refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans ?_
    exact (integral_mono hi (captured_integral ρ hL).1 (captured_sq_le ρ L)).trans
      (captured_integral ρ hL).2.le

theorem captured_bounds {L : ℝ} (hL : 0 ≤ L) (R : ℝ) :
    (L - 2 * R) * ρ.real (Icc (-R) R) ^ 2 ≤ (∫ x, captured ρ L x ^ 2) ∧
    (∫ x, captured ρ L x ^ 2) ≤ L := by
  simpa using captured_centres_bounds ρ hL R univ (subset_univ _)

theorem captured_centres_deficit {L : ℝ} (hL : 0 < L) (R : ℝ)
    (D : Set ℝ) (hD : Icc R (L-R) ⊆ D) :
    0 ≤ 1 - (∫ x in D, captured ρ L x ^ 2) / L ∧
    1 - (∫ x in D, captured ρ L x ^ 2) / L ≤
      1 - (1 - 2*R/L) * ρ.real (Icc (-R) R) ^ 2 := by
  obtain ⟨hl,hu⟩ := captured_centres_bounds ρ hL.le R D hD
  refine ⟨sub_nonneg.mpr (by rw [div_le_iff₀ hL, one_mul]; exact hu),
    sub_le_sub_left ?_ 1⟩
  have he : 1 - 2*R/L = (L-2*R)/L := by rw [sub_div, div_self hL.ne']
  rw [he, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hl hL.le

theorem captured_deficit {L : ℝ} (hL : 0 < L) (R : ℝ) :
    0 ≤ 1 - (∫ x, captured ρ L x ^ 2) / L ∧
    1 - (∫ x, captured ρ L x ^ 2) / L ≤
      1 - (1 - 2*R/L) * ρ.real (Icc (-R) R) ^ 2 := by
  simpa using captured_centres_deficit ρ hL R univ (subset_univ _)

theorem profile_tight :
    Tendsto (fun R : ℝ => ρ.real (Icc (-R) R)) atTop (𝓝 1) := by
  have hm : Monotone (fun R : ℝ => Icc (-R) R) :=
    fun _ _ h => Icc_subset_Icc (neg_le_neg h) h
  have hu : (⋃ R : ℝ, Icc (-R) R) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨|x|, neg_abs_le x, le_abs_self x⟩
  have ht := tendsto_measure_iUnion_atTop (μ := ρ) hm
  rw [hu, measure_univ] at ht
  simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht

/-- No moment or compact-support hypothesis on the displacement law is needed. -/
theorem captured_centres_limit (D : ℝ → Set ℝ) (hD : ∀ L, Icc 0 L ⊆ D L) :
    Tendsto (fun L : ℝ => (∫ x in D L, captured ρ L x ^ 2) / L) atTop (𝓝 1) := by
  have ht : Tendsto (fun L : ℝ => (1 - 2 / Real.sqrt L) *
      ρ.real (Icc (-Real.sqrt L) (Real.sqrt L)) ^ 2) atTop (𝓝 1) := by
    have hu : Tendsto (fun L : ℝ => 2 / Real.sqrt L) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hu).mul
      (((profile_tight ρ).comp Real.tendsto_sqrt_atTop).pow 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hsqrt := Real.sqrt_nonneg L
    have h := (captured_centres_deficit ρ hL (Real.sqrt L) (D L)
      ((Icc_subset_Icc hsqrt (sub_le_self L hsqrt)).trans (hD L))).2
    have he : 2 * Real.sqrt L / L = 2 / Real.sqrt L := by
      have hs := Real.sqrt_pos.mpr hL
      rw [div_eq_div_iff hL.ne' hs.ne', mul_assoc, ← sq, Real.sq_sqrt hL.le]
    rw [he] at h
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    exact sub_nonneg.mp (captured_centres_deficit ρ hL 0 (D L) (by simpa using hD L)).1

theorem captured_limit :
    Tendsto (fun L : ℝ => (∫ x, captured ρ L x ^ 2) / L) atTop (𝓝 1) := by
  simpa using captured_centres_limit ρ (fun _ => univ) (fun _ => subset_univ _)

end GeneralProfile
section BoxProfile

/-- For w > 0, the captured fraction of a translated uniform profile on [x,x+w] measured in the window [0,L]. -/
def boxFraction (w L x : ℝ) :=
  max (min (x+w) L - max x 0) 0 / w

theorem boxFraction_overlap (w L x : ℝ) :
    boxFraction w L x = volume.real (Set.Icc x (x+w) ∩ Set.Icc 0 L) / w := by
  rw [Set.Icc_inter_Icc, Real.volume_real_Icc]
  rfl

theorem boxFraction_support (w L x : ℝ) (hx : x ∉ Set.Icc (-w) L) :
    boxFraction w L x = 0 := by
  have h : min (x+w) L ≤ max x 0 := by
    rcases not_and_or.mp hx with h | h
    · exact (min_le_left _ _).trans ((show x+w ≤ 0 by linarith).trans (le_max_right _ _))
    exact (min_le_right _ _).trans ((not_le.mp h).le.trans (le_max_left _ _))
  rw [boxFraction, max_eq_right (sub_nonpos.mpr h), zero_div]

theorem box_integral {w L : ℝ} (hw : 0 < w) (hL : 0 < L) :
    (∫ x, boxFraction w L x ^ 2) =
      (min L w)^2 * (L+w - 4 * min L w / 3) / w^2 := by
  let s := min L w
  have hs : 0 < s := lt_min hL hw
  have hsL : s ≤ L := min_le_left _ _
  have hsw : s ≤ w := min_le_right _ _
  have ha : -w ≤ s-w := by linarith
  have hb : s-w ≤ L-s := by linarith
  have hc : L-s ≤ L := by linarith
  have h₁ : (∫ x in -w..s-w, boxFraction w L x ^ 2) = s^3 / 3 / w^2 := by
    have e : Set.EqOn (fun x => boxFraction w L x ^ 2)
        (fun x => (x+w)^2 / w^2) (Set.uIcc (-w) (s-w)) := by
      rw [Set.uIcc_of_le ha]
      rintro x ⟨hl,hu⟩
      simp only [boxFraction, min_eq_left (show x+w ≤ L by linarith),
        max_eq_right (show x ≤ 0 by linarith), sub_zero,
        max_eq_left (show 0 ≤ x+w by linarith), div_pow]
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_add_right (fun x : ℝ => x^2) w, integral_pow]
    norm_num
  have h₂ : (∫ x in s-w..L-s, boxFraction w L x ^ 2) = ((L-s)-(s-w)) * (s/w)^2 := by
    have e : Set.EqOn (fun x => boxFraction w L x ^ 2)
        (fun _ => (s/w)^2) (Set.uIcc (s-w) (L-s)) := by
      rw [Set.uIcc_of_le hb]
      rintro x ⟨hl,hu⟩
      have ht : min (x+w) L - max x 0 = s := by
        rcases le_total L w with h | h
        · have e : s = L := min_eq_left h
          rw [min_eq_right (show L ≤ x+w by linarith), max_eq_right (show x ≤ 0 by linarith),
            sub_zero, e]
        have e : s = w := min_eq_right h
        rw [min_eq_left (show x+w ≤ L by linarith), max_eq_left (show 0 ≤ x by linarith), e]
        ring
      simp only [boxFraction, ht, max_eq_left hs.le]
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const, smul_eq_mul]
  have h₃ : (∫ x in L-s..L, boxFraction w L x ^ 2) = s^3 / 3 / w^2 := by
    have e : Set.EqOn (fun x => boxFraction w L x ^ 2)
        (fun x => (L-x)^2 / w^2) (Set.uIcc (L-s) L) := by
      rw [Set.uIcc_of_le hc]
      rintro x ⟨hl,hu⟩
      simp only [boxFraction, min_eq_right (show L ≤ x+w by linarith),
        max_eq_left (show 0 ≤ x by linarith), max_eq_left (sub_nonneg.mpr hu), div_pow]
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2) L, integral_pow]
    norm_num
  have hi : Continuous (fun x => boxFraction w L x ^ 2) := by unfold boxFraction; fun_prop
  have hsup : ∀ x, x ∉ Set.Icc (-w) L → boxFraction w L x ^ 2 = 0 :=
    fun x hx => by rw [boxFraction_support w L x hx]; norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsup, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (ha.trans (hb.trans hc)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (-w) (s-w))
      (hi.intervalIntegrable (s-w) L),
    ← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable (s-w) (L-s))
      (hi.intervalIntegrable (L-s) L),
    h₁, h₂, h₃]
  dsimp [s]
  ring

theorem box_small {w L : ℝ} (hL : 0 < L) (h : L ≤ w) :
    (∫ x, boxFraction w L x ^ 2) / L = L/w - L^2/(3*w^2) := by
  have hw := lt_of_lt_of_le hL h
  rw [box_integral hw hL, min_eq_left h]
  field_simp
  ring

theorem box_large {w L : ℝ} (hw : 0 < w) (h : w ≤ L) :
    (∫ x, boxFraction w L x ^ 2) / L = 1 - w/(3*L) := by
  have hL := lt_of_lt_of_le hw h
  rw [box_integral hw hL, min_eq_right h]
  field_simp
  ring

end BoxProfile
def finite_product_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.finite_product"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2136
    lineEnd := 2140
    latexLabel := some "eq:chi_omega_1"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def poisson_cf_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.poisson_cf"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2136
    lineEnd := 2140
    latexLabel := some "eq:chi_omega_1"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def phi_moments_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.phi_moments"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2136
    lineEnd := 2140
    latexLabel := some "eq:chi_omega_1"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def gas_moments_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.gas_moments"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2136
    lineEnd := 2140
    latexLabel := some "eq:chi_omega_1"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def point_comparison_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-18"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.point_comparison"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2136
    lineEnd := 2140
    latexLabel := some "eq:chi_omega_1"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def box_small_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.box_small"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def box_large_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.box_large"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def captured_centres_deficit_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.captured_centres_deficit"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def captured_centres_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.captured_centres_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def phi_two_pi_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.phi_two_pi"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def law_integer_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.law_integer_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def proper_window_nonperiodic_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_112.proper_window_nonperiodic"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩
end LeanHEP.Topics.StrongCP.Extensions.T001_112
