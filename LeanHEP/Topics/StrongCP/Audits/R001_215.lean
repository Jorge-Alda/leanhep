import LeanHEP.Topics.StrongCP.Extensions.T001_215

/-!
# Adversarial Review Witness for `R001-215` (Target: `T001-215`)

Non-vacuity, exact finite-volume agreement, curvature non-identifiability,
degenerate-denominator / multi-minimum failure, zero-curvature totalization,
and non-periodic boundary-observable witnesses for
`LeanHEP.Topics.StrongCP.Extensions.T001_215`.

Reviewed by @Jorge-Alda, model gemini-4-neon, effort xhigh.
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_215

open Filter MeasureTheory Set
open scoped Topology ContDiff
open LeanHEP.Topics.StrongCP.Extensions.T001_215

/-- For any continuous real potential `f` and any real volume `V`, the zero-charge
moment `radMoment V 0 f (fun _ => 1)` is nonzero because its integrand is the strictly
positive real exponential `exp (-V * f t)` integrated over `(0, 2π)`. -/
lemma radMoment_zero_one_ne_zero (V : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    radMoment V 0 f (fun _ => 1) ≠ 0 := by
  have hcast :
      radMoment V 0 f (fun _ => 1) =
        ((∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (-V * f t) : ℝ) : ℂ) := by
    unfold radMoment density freq
    simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, mul_one]
    have hfun :
        (fun t : ℝ => Complex.exp (-(V : ℂ) * (f t : ℂ))) =
          fun t : ℝ => ((Real.exp (-V * f t) : ℝ) : ℂ) := by
      funext t
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [hfun, intervalIntegral.integral_ofReal]
  rw [hcast, Complex.ofReal_ne_zero]
  have hpos : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (-V * f t) := by
    apply intervalIntegral.integral_pos (by positivity : (0 : ℝ) < 2 * Real.pi)
    · exact (Real.continuous_exp.comp (continuous_const.mul hf)).continuousOn
    · intro x _
      exact (Real.exp_pos _).le
    · exact ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, Real.exp_pos _⟩
  exact hpos.ne'

/-- The cosine potential `t ↦ 1 - cos t` is smooth (`ContDiff ℝ ∞`), `2π`-periodic,
has a strict unique global minimum at `0` modulo `2π`, and satisfies
`deriv (deriv (fun t => 1 - Real.cos t)) 0 = 1` (`> 0`) and
`deriv (deriv (deriv (fun t => 1 - Real.cos t))) 0 = 0`. -/
lemma unitCosine_hypotheses :
    ContDiff ℝ ∞ (fun t : ℝ => 1 - Real.cos t) ∧
    Function.Periodic (fun t : ℝ => 1 - Real.cos t) (2 * Real.pi) ∧
    (∀ x : ℝ, (∀ j : ℤ, x ≠ 0 + (j : ℝ) * (2 * Real.pi)) →
      (1 - Real.cos 0) < (1 - Real.cos x)) ∧
    deriv (deriv (fun t : ℝ => 1 - Real.cos t)) 0 = 1 ∧
    deriv (deriv (deriv (fun t : ℝ => 1 - Real.cos t))) 0 = 0 := by
  have hd1 : deriv (fun t : ℝ => 1 - Real.cos t) = Real.sin := by
    funext t
    have h : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (0 - -Real.sin t) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)
    rw [h.deriv]
    ring
  have hd2 : deriv (deriv (fun t : ℝ => 1 - Real.cos t)) = Real.cos := by
    rw [hd1]
    funext t
    exact (Real.hasDerivAt_sin t).deriv
  have hd3 : deriv (deriv (deriv (fun t : ℝ => 1 - Real.cos t))) = fun t => -Real.sin t := by
    rw [hd2]
    funext t
    exact (Real.hasDerivAt_cos t).deriv
  refine ⟨contDiff_const.sub Real.contDiff_cos, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [Real.cos_add_two_pi]
  · intro x hx
    simp only [Real.cos_zero, sub_self, sub_pos]
    have hne : Real.cos x ≠ 1 := by
      intro h1
      have hsq : Real.sin (x / 2) ^ 2 = 0 := by
        have hc2 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
          simpa [two_mul, add_halves] using Real.cos_two_mul (x / 2)
        have hsc : Real.sin (x / 2) ^ 2 + Real.cos (x / 2) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq (x / 2)
        linarith
      have hsin : Real.sin (x / 2) = 0 := sq_eq_zero_iff.mp hsq
      obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hsin
      exact hx j (by linarith)
    exact lt_of_le_of_ne (Real.cos_le_one x) hne
  · rw [hd2]; simp
  · rw [hd3]; simp

/-- Concrete non-vacuity and exact finite-volume agreement witness for
`periodic_first_correction` and `cosine_derivative_ratio`.

1. On `f(t) = 1 - cos t` (unique nondegenerate minimum at `t = 0` mod `2π`) and
   `O₁(t) = 2 + sin t` at `k = 1`, all hypotheses of `periodic_first_correction` hold
   simultaneously with `firstCoefficient = -I`, yielding an eventually nonzero denominator
   and `O(V⁻²)` remainder; at every `V > 0` where the denominator is nonzero,
   `cosine_derivative_ratio` gives the exact identity `radRatio V 1 f O₁ = 2 - I / V`.
2. On the same potential with `O₂(t) = cos t` (`O₂'(0) = 0`, `O₂''(0) = -1`),
   `periodic_first_correction` holds at every fixed `k : ℤ` with nonzero `k`-independent
   coefficient `firstCoefficient = -1/2 ≠ 0`, confirming that vanishing `O'(0)` removes
   the `k`-linear term without killing the `1/V` correction. -/
theorem cosine_nonvacuity_and_exact_witness :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ V : ℝ in atTop,
      radMoment V 1 (fun t => 1 - Real.cos t) (fun _ => 1) ≠ 0 ∧
      ‖radRatio V 1 (fun t => 1 - Real.cos t) (fun t => (2 : ℂ) + (Real.sin t : ℂ)) -
        ((2 : ℂ) + (V⁻¹ : ℝ) * (-Complex.I))‖ ≤ C * (V⁻¹) ^ 2) ∧
    (∀ V : ℝ, 0 < V →
      radMoment V 1 (fun t => 1 - Real.cos t) (fun _ => 1) ≠ 0 →
      radRatio V 1 (fun t => 1 - Real.cos t) (fun t => (2 : ℂ) + (Real.sin t : ℂ)) =
        (2 : ℂ) + (-Complex.I) / (V : ℂ)) ∧
    (∀ k : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ V : ℝ in atTop,
      radMoment V k (fun t => 1 - Real.cos t) (fun _ => 1) ≠ 0 ∧
      ‖radRatio V k (fun t => 1 - Real.cos t) (fun t => (Real.cos t : ℂ)) -
        ((1 : ℂ) + (V⁻¹ : ℝ) * (-(1 / 2 : ℂ)))‖ ≤ C * (V⁻¹) ^ 2) ∧
    (-(1 / 2 : ℂ)) ≠ 0 := by
  obtain ⟨hf_cd, hf_per, hf_min, hf_d2, hf_d3⟩ := unitCosine_hypotheses
  have hcurv : 0 < deriv (deriv (fun t : ℝ => 1 - Real.cos t)) 0 := by linarith
  -- Derivatives of O₁(t) = 2 + sin t
  let O₁ : ℝ → ℂ := fun t => (2 : ℂ) + (Real.sin t : ℂ)
  have hO₁_cd : ContDiff ℝ ∞ O₁ :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin)
  have hO₁_per : Function.Periodic O₁ (2 * Real.pi) := by
    intro t; dsimp [O₁]; rw [Real.sin_add_two_pi]
  have hO₁_d1 : deriv O₁ = fun t => (Real.cos t : ℂ) := by
    funext t
    have h := ((Real.hasDerivAt_sin t).ofReal_comp).const_add (2 : ℂ)
    exact h.deriv
  have hO₁_d2 : deriv (deriv O₁) = fun t => -(Real.sin t : ℂ) := by
    rw [hO₁_d1]
    funext t
    have h := (Real.hasDerivAt_cos t).ofReal_comp
    simp only [Complex.ofReal_neg] at h
    exact h.deriv
  -- Derivatives of O₂(t) = cos t
  let O₂ : ℝ → ℂ := fun t => (Real.cos t : ℂ)
  have hO₂_cd : ContDiff ℝ ∞ O₂ :=
    Complex.ofRealCLM.contDiff.comp Real.contDiff_cos
  have hO₂_per : Function.Periodic O₂ (2 * Real.pi) := by
    intro t; dsimp [O₂]; rw [Real.cos_add_two_pi]
  have hO₂_d1 : deriv O₂ = fun t => -(Real.sin t : ℂ) := by
    funext t
    have h := (Real.hasDerivAt_cos t).ofReal_comp
    simp only [Complex.ofReal_neg] at h
    exact h.deriv
  have hO₂_d2 : deriv (deriv O₂) = fun t => -(Real.cos t : ℂ) := by
    rw [hO₂_d1]
    funext t
    exact ((Real.hasDerivAt_sin t).ofReal_comp.neg).deriv
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · have hmain := periodic_first_correction 1 hf_cd hO₁_cd hf_per hO₁_per hf_min hcurv
    have hO₁_0 : O₁ 0 = 2 := by simp [O₁]
    have hcoeff :
        firstCoefficient (deriv (deriv (fun t : ℝ => 1 - Real.cos t)) 0)
          (deriv (deriv (deriv (fun t : ℝ => 1 - Real.cos t))) 0)
          (deriv O₁ 0) (deriv (deriv O₁) 0) 1 = -Complex.I := by
      rw [hf_d2, hf_d3, hO₁_d2, hO₁_d1]
      simp [firstCoefficient, freq]
    simpa only [O₁, hO₁_0, hcoeff] using hmain
  · intro V hV hz
    have h := cosine_derivative_ratio hV 1 1 (2 : ℂ) (by simpa using hz)
    simpa [freq] using h
  · intro k
    have hmain := periodic_first_correction k hf_cd hO₂_cd hf_per hO₂_per hf_min hcurv
    have hO₂_0 : O₂ 0 = 1 := by simp [O₂]
    have hcoeff :
        firstCoefficient (deriv (deriv (fun t : ℝ => 1 - Real.cos t)) 0)
          (deriv (deriv (deriv (fun t : ℝ => 1 - Real.cos t))) 0)
          (deriv O₂ 0) (deriv (deriv O₂) 0) k = -(1 / 2 : ℂ) := by
      rw [hf_d2, hf_d3, hO₂_d2, hO₂_d1]
      simp [firstCoefficient]
      ring
    simpa only [O₂, hO₂_0, hcoeff] using hmain

/-- Curvature non-identifiability and two-charge jet recovery witness.

1. The potentials `f₁(t) = 1 - cos t` (`A = 1`) and `f₂(t) = 2(1 - cos t)` (`A = 2`)
   have distinct curvatures (`1 ≠ 2`), yet paired with their respective derivative
   insertions `b₀ + sin t` and `b₀ + 2 sin t` they have identical `firstCoefficient`
   (`= freq k`) for every charge `k : ℤ` and identical exact `radRatio` (`= b₀ + freq k / V`)
   at every `V > 0` where their denominators are nonzero.
2. On two distinct charges `j = 0, k = 1`, the distinct jets `(a, c, p, d) = (2, 6, 4, 14)`
   and `(A, C, P, D) = (1, 0, 2, 1)` yield identical first coefficients at both charges
   (and hence at every charge), with `recover_two_charges` extracting `p / a = 2` and
   `equal_iff_combinations` matching `(d - c(p/a)) / (2a) = 1/2`. -/
theorem curvature_nonidentifiability_and_two_charge_witness :
    (deriv (deriv (fun t => (1 : ℝ) * (1 - Real.cos t))) 0 ≠
      deriv (deriv (fun t => (2 : ℝ) * (1 - Real.cos t))) 0) ∧
    (∀ k : ℤ, firstCoefficient 1 0 1 0 k = firstCoefficient 2 0 2 0 k) ∧
    (∀ (V : ℝ) (k : ℤ) (b₀ : ℂ), 0 < V →
      radMoment V k (fun t => 1 * (1 - Real.cos t)) (fun _ => 1) ≠ 0 →
      radMoment V k (fun t => 2 * (1 - Real.cos t)) (fun _ => 1) ≠ 0 →
      radRatio V k (fun t => 1 * (1 - Real.cos t)) (fun t => b₀ + ((1 * Real.sin t : ℝ) : ℂ)) =
        radRatio V k (fun t => 2 * (1 - Real.cos t)) (fun t => b₀ + ((2 * Real.sin t : ℝ) : ℂ))) ∧
    ((firstCoefficient 2 6 4 14 1 - firstCoefficient 2 6 4 14 0) / (freq 1 - freq 0) = 2) ∧
    (firstCoefficient 2 6 4 14 0 = firstCoefficient 1 0 2 1 0 ∧
      firstCoefficient 2 6 4 14 1 = firstCoefficient 1 0 2 1 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cosine_curvature 1, cosine_curvature 2]
    norm_num
  · intro k
    have h1 := compatible_jets (show (0 : ℝ) < 1 by norm_num) 0 1 0 k
    have h2 := compatible_jets (show (0 : ℝ) < 2 by norm_num) 0 1 0 k
    norm_num at h1 h2
    rw [h1, h2]
  · intro V k b₀ hV hz1 hz2
    rw [cosine_derivative_ratio hV k 1 b₀ hz1, cosine_derivative_ratio hV k 2 b₀ hz2]
  · rw [recover_two_charges 2 6 4 14 (show (0 : ℤ) ≠ 1 by decide)]
    norm_num
  · rw [equal_iff_combinations 2 6 1 0 4 14 2 1 (show (0 : ℤ) ≠ 1 by decide)]
    norm_num

/-- Sharpness of the strict unique-minimum hypothesis `hmin` in `periodic_first_correction`
and of the nonvanishing-denominator hypothesis `hz` in `cosine_derivative_ratio`.

1. For the smooth `2π`-periodic double-well potential `f₂(t) = 1 - cos (2 t)` (which has
   positive curvature `4 > 0` at `t = 0` but equal minima at `0` and `π` mod `2π`):
   - At odd charge `k = 1`, `radMoment V 1 f₂ 1 = 0` for every `V : ℝ`, so `radRatio V 1 f₂ O = 0`
     identically by totalized division by zero.
   - At even charge `k = 0` and smooth `2π`-periodic `O(t) = cos t`, the denominator
     `radMoment V 0 f₂ 1` is nonzero for every `V : ℝ`, yet `radMoment V 0 f₂ O = 0` and
     `radRatio V 0 f₂ O = 0 ≠ 1 = O 0` for every `V : ℝ` (refuting even the leading `O(1)`
     limit `O 0`).
2. For the flat cosine case `A = 0` (`f(t) = 0`) and any nonzero charge `k ≠ 0`,
   `radMoment V k (fun _ => 0) 1 = 0` for every `V : ℝ`, so at `V = 1, k = 1, b₀ = 0` the
   totalized quotient evaluates to `0 ≠ 0 + freq 1 / 1 = -I`. -/
theorem double_minimum_and_flat_potential_degeneracies :
    (deriv (deriv (fun t : ℝ => 1 - Real.cos (2 * t))) 0 = 4) ∧
    (∀ V : ℝ, radMoment V 1 (fun t => 1 - Real.cos (2 * t)) (fun _ => 1) = 0) ∧
    (∀ (V : ℝ) (O : ℝ → ℂ), radRatio V 1 (fun t => 1 - Real.cos (2 * t)) O = 0) ∧
    (∀ V : ℝ,
      radMoment V 0 (fun t => 1 - Real.cos (2 * t)) (fun _ => 1) ≠ 0 ∧
      radRatio V 0 (fun t => 1 - Real.cos (2 * t)) (fun t => (Real.cos t : ℂ)) = 0) ∧
    (∀ (V : ℝ) {k : ℤ}, k ≠ 0 →
      radMoment V k (fun t => (0 : ℝ) * (1 - Real.cos t)) (fun _ => 1) = 0) ∧
    (radRatio 1 1 (fun t => (0 : ℝ) * (1 - Real.cos t))
      (fun t => (0 : ℂ) + (((0 : ℝ) * Real.sin t : ℝ) : ℂ)) ≠
      (0 : ℂ) + freq 1 / (1 : ℂ)) := by
  let f₂ : ℝ → ℝ := fun t => 1 - Real.cos (2 * t)
  have hf₂_per : Function.Periodic f₂ (2 * Real.pi) := by
    intro t
    dsimp [f₂]
    have : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hf₂_half : (fun x => f₂ (x + Real.pi)) = f₂ := by
    funext x
    dsimp [f₂]
    have : 2 * (x + Real.pi) = 2 * x + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi]
  have hodd_zero : ∀ V : ℝ, radMoment V 1 f₂ (fun _ => 1) = 0 := by
    intro V
    have ht := radMoment_translate (b := fun _ => 1) V 1 Real.pi hf₂_per (fun _ => rfl)
    rw [hf₂_half] at ht
    have hexp : Complex.exp (-(freq 1 * (Real.pi : ℂ))) = -1 := by
      have heq : -(freq 1 * (Real.pi : ℂ)) = (Real.pi : ℂ) * Complex.I := by
        unfold freq; push_cast; ring
      rw [heq, Complex.exp_pi_mul_I]
    rw [hexp, neg_one_mul] at ht
    have h2 : (2 : ℂ) * radMoment V 1 f₂ (fun _ => 1) = 0 := by linear_combination ht
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hflat : ∀ (V : ℝ) {k : ℤ}, k ≠ 0 →
      radMoment V k (fun _ : ℝ => (0 : ℝ)) (fun _ => 1) = 0 := by
    intro V k hk
    have hfk : freq k ≠ 0 := by
      unfold freq
      exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun t => Complex.exp (freq k * (t : ℂ)) / freq k
    have hF : ∀ t : ℝ, HasDerivAt F (density V k (fun _ => 0) t * 1) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => Complex.exp (freq k * (x : ℂ)))
          (Complex.exp (freq k * (t : ℂ)) * freq k) t := by
        have hlin : HasDerivAt (fun x : ℝ => freq k * (x : ℂ)) (freq k) t := by
          simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (freq k))
        exact hlin.cexp
      have h2 := h1.div_const (freq k)
      convert h2 using 1
      unfold density
      simp only [Complex.ofReal_zero, mul_zero, zero_add, mul_one]
      field_simp [hfk]
    have hc : Continuous (fun t => density V k (fun _ => 0) t * 1) :=
      (density_continuous V k continuous_const).mul continuous_const
    unfold radMoment
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      (hc.intervalIntegrable 0 (2 * Real.pi))]
    have hend : Complex.exp (freq k * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have he : freq k * ((2 * Real.pi : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        unfold freq; push_cast; ring
      rw [he, Complex.exp_int_mul_two_pi_mul_I]
    dsimp only [F]
    rw [hend]
    simp
  refine ⟨?_, hodd_zero, ?_, ?_, ?_, ?_⟩
  · have hd1 : deriv (fun t : ℝ => 1 - Real.cos (2 * t)) = fun t => 2 * Real.sin (2 * t) := by
      funext t
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * t) * 2) t :=
        (Real.hasDerivAt_cos (2 * t)).comp t h1
      have h3 : HasDerivAt (fun x : ℝ => 1 - Real.cos (2 * x)) (0 - -Real.sin (2 * t) * 2) t :=
        (hasDerivAt_const t (1 : ℝ)).sub h2
      rw [h3.deriv]
      ring
    have hd2 : deriv (deriv (fun t : ℝ => 1 - Real.cos (2 * t))) = fun t => 4 * Real.cos (2 * t) := by
      rw [hd1]
      funext t
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => 2 * Real.sin (2 * x)) (2 * (Real.cos (2 * t) * 2)) t :=
        ((Real.hasDerivAt_sin (2 * t)).comp t h1).const_mul (2 : ℝ)
      rw [h2.deriv]
      ring
    rw [hd2]
    norm_num
  · intro V O
    unfold radRatio
    rw [hodd_zero V, div_zero]
  · intro V
    refine ⟨radMoment_zero_one_ne_zero V (by fun_prop), ?_⟩
    have hcos_per : Function.Periodic (fun t : ℝ => (Real.cos t : ℂ)) (2 * Real.pi) := by
      intro t; simp [Real.cos_add_two_pi]
    have ht := radMoment_translate V 0 Real.pi hf₂_per hcos_per
    rw [hf₂_half] at ht
    have hneg : (fun x : ℝ => (Real.cos (x + Real.pi) : ℂ)) = fun x => -(Real.cos x : ℂ) := by
      funext x; simp [Real.cos_add_pi]
    have hnum : radMoment V 0 f₂ (fun x => (Real.cos x : ℂ)) = 0 := by
      rw [hneg] at ht
      have hpull :
          radMoment V 0 f₂ (fun x => -(Real.cos x : ℂ)) =
            -radMoment V 0 f₂ (fun x => (Real.cos x : ℂ)) := by
        unfold radMoment
        simp only [mul_neg, intervalIntegral.integral_neg]
      rw [hpull] at ht
      simp only [freq, Int.cast_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at ht
      have h2 : (2 : ℂ) * radMoment V 0 f₂ (fun x => (Real.cos x : ℂ)) = 0 := by
        linear_combination -ht
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    unfold radRatio
    rw [hnum, zero_div]
  · intro V k hk
    simpa only [zero_mul] using hflat V hk
  · have hz : radMoment 1 1 (fun t => (0 : ℝ) * (1 - Real.cos t)) (fun _ => 1) = 0 := by
      simpa only [zero_mul] using hflat 1 (show (1 : ℤ) ≠ 0 by decide)
    unfold radRatio
    rw [hz, div_zero]
    simp [freq]

/-- Sharpness of `0 < a` in `compatible_jets` and totalized collapse of
`firstCoefficient` at zero curvature `a = 0`: because Lean totalizes division by zero
as `x / 0 = 0`, `firstCoefficient 0 c p d k = 0` for all `c, p, d, k`, so the identity
of `compatible_jets` fails at `a = 0, s = 0, d = 1`. -/
theorem firstCoefficient_zero_curvature_totalized :
    (∀ (c : ℝ) (p d : ℂ) (k : ℤ), firstCoefficient 0 c p d k = 0) ∧
    (firstCoefficient 0 0 ((0 : ℂ) * 0) (2 * (0 : ℂ) * 1 + (0 : ℂ) * 0) 0 ≠
      (1 : ℂ) + freq 0 * 0) := by
  refine ⟨?_, ?_⟩
  · intro c p d k
    simp [firstCoefficient]
  · simp [firstCoefficient]

/-- Sharpness of the observable-periodicity hypothesis `pO` in `periodic_first_correction`
when the unique minimum lies on the integration boundary `t = 0`.

For the smooth `2π`-periodic cosine potential `f(t) = 1 - cos t` (unique strict minimum
at `t = 0` mod `2π`, curvature `1 > 0`) and the smooth non-periodic observable `O(t) = t`
(`O 0 = 0`), at `k = 0` and every `V : ℝ`, the denominator `radMoment V 0 f 1` is nonzero
and reflection `t ↦ 2π - t` yields the exact identity `radRatio V 0 f (fun t => (t : ℂ)) = π`,
which disagrees with `O 0 = 0` for every `V : ℝ`. -/
theorem nonperiodic_observable_boundary_limit (V : ℝ) :
    radMoment V 0 (fun t => 1 - Real.cos t) (fun _ => 1) ≠ 0 ∧
    radRatio V 0 (fun t => 1 - Real.cos t) (fun t => (t : ℂ)) = (Real.pi : ℂ) ∧
    radRatio V 0 (fun t => 1 - Real.cos t) (fun t => (t : ℂ)) ≠ ((0 : ℝ) : ℂ) := by
  let f : ℝ → ℝ := fun t => 1 - Real.cos t
  have hf_cont : Continuous f := by fun_prop
  have hZ : radMoment V 0 f (fun _ => 1) ≠ 0 := radMoment_zero_one_ne_zero V hf_cont
  have hd_refl : ∀ t : ℝ, density V 0 f (2 * Real.pi - t) = density V 0 f t := by
    intro t
    simp [density, freq, f, Real.cos_two_pi_sub]
  have hI_refl :
      radMoment V 0 f (fun t => (t : ℂ)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), density V 0 f t * ((2 * Real.pi : ℂ) - (t : ℂ)) := by
    unfold radMoment
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => density V 0 f u * (u : ℂ)) (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hd_refl t]
    push_cast
    rfl
  have hcW : Continuous (density V 0 f) := density_continuous V 0 hf_cont
  have hsplit :
      (∫ t in (0 : ℝ)..(2 * Real.pi), density V 0 f t * ((2 * Real.pi : ℂ) - (t : ℂ))) =
        (2 * Real.pi : ℂ) * radMoment V 0 f (fun _ => 1) -
          radMoment V 0 f (fun t => (t : ℂ)) := by
    have hA : IntervalIntegrable (fun t : ℝ => density V 0 f t * (2 * Real.pi : ℂ))
        volume 0 (2 * Real.pi) := (hcW.mul continuous_const).intervalIntegrable _ _
    have hB : IntervalIntegrable (fun t : ℝ => density V 0 f t * (t : ℂ))
        volume 0 (2 * Real.pi) := (hcW.mul Complex.continuous_ofReal).intervalIntegrable _ _
    have hmul :
        (fun t : ℝ => density V 0 f t * ((2 * Real.pi : ℂ) - (t : ℂ))) =
          fun t : ℝ => density V 0 f t * (2 * Real.pi : ℂ) - density V 0 f t * (t : ℂ) := by
      funext t; ring
    rw [hmul, intervalIntegral.integral_sub hA hB, intervalIntegral.integral_mul_const]
    unfold radMoment
    simp only [mul_one]
    ring
  have hI_eq : radMoment V 0 f (fun t => (t : ℂ)) = (Real.pi : ℂ) * radMoment V 0 f (fun _ => 1) := by
    rw [hsplit] at hI_refl
    have h2 : (2 : ℂ) * radMoment V 0 f (fun t => (t : ℂ)) =
        (2 : ℂ) * ((Real.pi : ℂ) * radMoment V 0 f (fun _ => 1)) := by
      linear_combination hI_refl
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2
  have hrat : radRatio V 0 f (fun t => (t : ℂ)) = (Real.pi : ℂ) := by
    unfold radRatio
    rw [hI_eq, mul_div_cancel_right₀ _ hZ]
  refine ⟨hZ, hrat, ?_⟩
  rw [hrat, Complex.ofReal_zero]
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

end LeanHEP.Topics.StrongCP.Audits.R001_215
