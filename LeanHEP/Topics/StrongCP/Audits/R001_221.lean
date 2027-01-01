/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_221
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# R001-221. Non-vacuity and boundary witnesses for the reduced SO(3) circle model

We verify non-vacuity and boundary behavior of the key hypotheses in `T001_221`:
1. `chebyshevCharacterBasis : CharacterBasis` constructs an explicit Hilbert basis of
   `ClassSpace = Lp ℂ 2 weylMeasure` represented `weylMeasure`-a.e. by `character n`,
   proving `Nonempty CharacterBasis` (so `reflect_basis`, `reflect_coefficient`,
   `reflect_iff_sector`, and `coefficients_realized` are non-vacuous).
2. `no_hamiltonian_intertwiner` proves that for `0 < κ`, no `ℂ`-linear map
   `T : Coeff →ₗ[ℂ] Coeff` mapping `InDomain κ ∩ Sector 1` into `InDomain κ ∩ Sector (-1)`,
   injective (sending every nonzero vector to a nonzero vector) on `InDomain κ ∩ Sector 1`,
   and intertwining `hamiltonian κ` there exists, whereas at `κ = 0` such a map exists via
   the right shift (`zero_scale_shift_intertwiner`).
3. `twist_const_one_boundary` checks `f ≡ 1`: `twist f = traceSign` satisfies the odd
   `weylMeasure`-a.e. condition while failing pointwise at `x = 0` and failing continuity
   on `(-1, 1)`.
4. `negative_scale_unbounded_below` verifies that at `κ = -1`, `energy (-1) 1 = -3 / 4`,
   `{E | IsLevel (-1) 1 E}` is not bounded below, and `0` is not its least element,
   witnessing that the conclusion of `ground_levels` fails at `κ = -1` (so the sign
   hypothesis on `κ` cannot be dropped; by contrast, at `κ = 0`, `zero_scale_levels`
   collapses both spectra to `{0}`).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_221

open Polynomial Polynomial.Chebyshev MeasureTheory Filter Set Complex
open scoped Topology ENNReal BigOperators
open LeanHEP.Topics.StrongCP.Extensions.T001_221

noncomputable section

def weylDensity (x : ℝ) : ℝ :=
  2 / Real.pi * Real.sqrt (1 - x ^ 2)

lemma weylDensity_nonneg (x : ℝ) : 0 ≤ weylDensity x := by
  unfold weylDensity
  positivity

lemma weylDensity_eq_zero_of_not_mem_Icc {x : ℝ} (hx : x ∉ Set.Icc (-1 : ℝ) 1) :
    weylDensity x = 0 := by
  unfold weylDensity
  have h1 : 1 - x ^ 2 ≤ 0 := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h <;> nlinarith
  rw [Real.sqrt_eq_zero_of_nonpos h1, mul_zero]

lemma weylMeasure_compl_Icc : weylMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  rw [weylMeasure, withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero measurableSet_Icc.compl ?_
  intro x hx
  change ENNReal.ofReal (weylDensity x) = 0
  rw [weylDensity_eq_zero_of_not_mem_Icc hx, ENNReal.ofReal_zero]

lemma weylMeasure_eq_restrict_Ioc :
    weylMeasure = weylMeasure.restrict (Set.Ioc (-1 : ℝ) 1) := by
  symm
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have hsub : (Set.Ioc (-1 : ℝ) 1)ᶜ ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ ∪ {-1} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · rcases eq_or_lt_of_le h with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl (fun hI => hlt.not_ge hI.1)
    · exact Or.inl (fun hI => h.not_ge hI.2)
  refine measure_mono_null hsub ?_
  exact measure_union_null weylMeasure_compl_Icc (measure_singleton (-1))

lemma continuous_weylDensity : Continuous weylDensity := by
  unfold weylDensity
  fun_prop

lemma integrable_weylDensity : Integrable weylDensity volume := by
  have hcs : HasCompactSupport weylDensity := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro x hx
    by_contra hnot
    exact hx (weylDensity_eq_zero_of_not_mem_Icc hnot)
  exact continuous_weylDensity.integrable_of_hasCompactSupport hcs

lemma integral_weylMeasure_eq_cos (f : ℝ → ℝ) :
    ∫ x, f x ∂weylMeasure =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.sin θ ^ 2 := by
  rw [weylMeasure_eq_restrict_Ioc, weylMeasure,
    restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr :
      ∫ x in Set.Ioc (-1 : ℝ) 1,
        (ENNReal.ofReal (weylDensity x)).toReal • f x =
      ∫ x in (-1 : ℝ)..1,
        (2 / Real.pi) * (f x * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2)⁻¹ := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [ENNReal.toReal_ofReal (weylDensity_nonneg x), smul_eq_mul]
    unfold weylDensity
    by_cases h0 : 1 - x ^ 2 = 0
    · simp [h0]
    · have hpos : 0 < 1 - x ^ 2 := lt_of_le_of_ne hnn (Ne.symm h0)
      have hsq : Real.sqrt (1 - x ^ 2) = (1 - x ^ 2) * Real.sqrt (1 - x ^ 2)⁻¹ := by
        rw [Real.sqrt_inv, ← div_eq_mul_inv, Real.div_sqrt]
      rw [hsq]
      ring
  change ∫ x in Set.Ioc (-1 : ℝ) 1, (ENNReal.ofReal (weylDensity x)).toReal • f x = _
  rw [hcongr]
  have hpull :
      ∫ x in (-1 : ℝ)..1,
        (2 / Real.pi) * (f x * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2)⁻¹ =
      (2 / Real.pi) *
        ∫ x in (-1 : ℝ)..1, (f x * (1 - x ^ 2)) * Real.sqrt (1 - x ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => by ring
  rw [hpull, ← integral_measureT, integral_measureT_eq_integral_cos]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [Real.sin_sq]

lemma integral_cos_int_mul_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hkr : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
      have h2 := (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ h1
      simpa [mul_div_cancel_right₀ _ hkr] using h2.div_const (k : ℝ)
    have hint : IntervalIntegrable (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) volume 0 Real.pi :=
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.sin_int_mul_pi]

lemma integral_character_mul_character (m n : ℕ) :
    ∫ x, character m x * character n x ∂weylMeasure = if m = n then 1 else 0 := by
  rw [integral_weylMeasure_eq_cos]
  have hsin :
      ∫ θ in (0 : ℝ)..Real.pi,
        character m (Real.cos θ) * character n (Real.cos θ) * Real.sin θ ^ 2 =
      (1 / 2 : ℝ) *
        ((∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ)) -
         (∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ))) := by
    have hstep :
        ∫ θ in (0 : ℝ)..Real.pi,
          character m (Real.cos θ) * character n (Real.cos θ) * Real.sin θ ^ 2 =
        ∫ θ in (0 : ℝ)..Real.pi,
          (1 / 2 : ℝ) * (Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) -
            Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hm := character_weyl m θ
      have hn := character_weyl n θ
      have hprod :
          character m (Real.cos θ) * character n (Real.cos θ) * Real.sin θ ^ 2 =
          Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ) := by
        calc
          _ = (character m (Real.cos θ) * Real.sin θ) * (character n (Real.cos θ) * Real.sin θ) := by
            ring
          _ = _ := by rw [hm, hn]
      have htrig (a b : ℝ) : Real.sin a * Real.sin b =
          (1 / 2 : ℝ) * (Real.cos (a - b) - Real.cos (a + b)) := by
        rw [Real.cos_sub, Real.cos_add]; ring
      rw [hprod, htrig]
      have h1 : ((m : ℝ) + 1) * θ - ((n : ℝ) + 1) * θ = (((m : ℤ) - (n : ℤ)) : ℝ) * θ := by
        push_cast; ring
      have h2 : ((m : ℝ) + 1) * θ + ((n : ℝ) + 1) * θ = (((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ := by
        push_cast; ring
      rw [h1, h2]
    rw [hstep, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hsin]
  have hcast1 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * θ) =
      if (m : ℤ) - (n : ℤ) = 0 then Real.pi else 0 := by
    simpa [Int.cast_sub] using integral_cos_int_mul_pi ((m : ℤ) - (n : ℤ))
  have hcast2 : ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((((m : ℤ) + (n : ℤ) + 2) : ℝ) * θ) = 0 := by
    have hne : ((m : ℤ) + (n : ℤ) + 2) ≠ 0 := by omega
    have h0 := integral_cos_int_mul_pi ((m : ℤ) + (n : ℤ) + 2)
    simp only [hne, ↓reduceIte] at h0
    simpa [Int.cast_add, Int.cast_ofNat] using h0
  rw [hcast1, hcast2, sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, ↓reduceIte]
    field_simp
  · have hsub : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
    simp [hmn, hsub]

instance : IsProbabilityMeasure weylMeasure where
  measure_univ := by
    have h1 : ∫ x, (1 : ℝ) ∂weylMeasure = 1 := by
      have h0 := integral_character_mul_character 0 0
      simpa [character] using h0
    rw [weylMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlin : ∫⁻ x, ENNReal.ofReal (weylDensity x) ∂volume =
        ENNReal.ofReal (∫ x, weylDensity x ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal integrable_weylDensity
        (.of_forall weylDensity_nonneg)).symm
    change ∫⁻ x, ENNReal.ofReal (weylDensity x) ∂volume = 1
    rw [hlin]
    have hint : ∫ x, weylDensity x ∂volume = 1 := by
      rw [← h1, weylMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      symm
      change (ENNReal.ofReal (weylDensity x)).toReal • (1 : ℝ) = weylDensity x
      rw [ENNReal.toReal_ofReal (weylDensity_nonneg x), smul_eq_mul, mul_one]
    rw [hint, ENNReal.ofReal_one]

lemma memLp_of_continuousOn_Icc {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) :
    MemLp f 2 weylMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f weylMeasure := by
    rw [weylMeasure_eq_restrict_Ioc]
    exact (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine MemLp.of_bound hmeas C ?_
  have hae : ∀ᵐ x ∂weylMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff]
    exact weylMeasure_compl_Icc
  exact hae.mono fun x hx => hC x hx

lemma memLp_character (n : ℕ) :
    MemLp (fun x => (character n x : ℂ)) 2 weylMeasure := by
  refine memLp_of_continuousOn_Icc ?_
  unfold character
  fun_prop

/-- The `n`-th Chebyshev character embedded into `ClassSpace`. -/
def charVec (n : ℕ) : ClassSpace :=
  (memLp_character n).toLp (fun x => (character n x : ℂ))

lemma charVec_orthonormal : Orthonormal ℂ charVec := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hcongr :
      (fun x => inner ℂ (charVec m x) (charVec n x)) =ᵐ[weylMeasure]
      fun x => ((character m x * character n x : ℝ) : ℂ) := by
    filter_upwards [(memLp_character m).coeFn_toLp, (memLp_character n).coeFn_toLp] with x hm hn
    unfold charVec
    rw [hm, hn, RCLike.inner_apply]
    simp [mul_comm]
  have hofReal :
      ∫ x, ((character m x * character n x : ℝ) : ℂ) ∂weylMeasure =
      ((∫ x, character m x * character n x ∂weylMeasure : ℝ) : ℂ) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      (integral_ofReal (𝕜 := ℂ) (μ := weylMeasure) (f := fun x => character m x * character n x))
  rw [integral_congr_ae hcongr, hofReal, integral_character_mul_character m n]
  split_ifs <;> simp

lemma polynomial_mem_span_U (p : ℝ[X]) :
    p ∈ Submodule.span ℝ (Set.range (fun n : ℕ => U ℝ n)) := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hp : p = 0
    · subst hp; exact Submodule.zero_mem _
    · let c : ℝ := p.leadingCoeff / (2 : ℝ) ^ d
      let q : ℝ[X] := p - c • U ℝ d
      have hdegU : (U ℝ d).natDegree = d := natDegree_U_natCast ℝ d
      have hlcU : (U ℝ d).leadingCoeff = (2 : ℝ) ^ d := leadingCoeff_U_natCast ℝ d
      have hdeg_cU : (c • U ℝ d).natDegree = d := by
        have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp) (by positivity)
        rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hc, hdegU]
      have hcoeff_eq : p.coeff d = (c • U ℝ d).coeff d := by
        have hp_c : p.coeff d = p.leadingCoeff := by rw [← hn, coeff_natDegree]
        have hU_c : (U ℝ d).coeff d = (2 : ℝ) ^ d := by
          have h := coeff_natDegree (p := U ℝ d)
          rwa [hdegU, hlcU] at h
        rw [hp_c, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, hU_c]
        dsimp [c]
        field_simp
      have hq_mem : q ∈ Submodule.span ℝ (Set.range (fun n : ℕ => U ℝ n)) := by
        by_cases hq : q = 0
        · rw [hq]; exact Submodule.zero_mem _
        · have hlt : q.natDegree < d := by
            have hle : q.natDegree ≤ d := by
              refine (natDegree_sub_le _ _).trans ?_
              rw [hn, hdeg_cU, max_self]
            refine lt_of_le_of_ne hle ?_
            intro heq
            have hnz : q.coeff d ≠ 0 := by
              rw [← heq]; exact leadingCoeff_ne_zero.mpr hq
            apply hnz
            simp [q, hcoeff_eq]
          exact ih q.natDegree hlt q rfl
      have hU_mem : c • U ℝ d ∈ Submodule.span ℝ (Set.range (fun n : ℕ => U ℝ n)) :=
        Submodule.smul_mem _ c (Submodule.subset_span ⟨d, rfl⟩)
      have hadd : p = q + c • U ℝ d := by simp [q]
      rw [hadd]
      exact Submodule.add_mem _ hq_mem hU_mem

def polyLp (p : ℝ[X]) : ClassSpace :=
  (memLp_of_continuousOn_Icc (f := fun x : ℝ => ((Polynomial.eval x p : ℝ) : ℂ)) (by fun_prop)).toLp _

lemma polyLp_coeFn (p : ℝ[X]) :
    ⇑(polyLp p) =ᵐ[weylMeasure] fun x : ℝ => ((Polynomial.eval x p : ℝ) : ℂ) :=
  (memLp_of_continuousOn_Icc (f := fun x : ℝ => ((Polynomial.eval x p : ℝ) : ℂ)) (by fun_prop)).coeFn_toLp

lemma poly_toLp_mem_span (p : ℝ[X]) :
    polyLp p ∈ Submodule.span ℂ (Set.range charVec) := by
  have hmem := polynomial_mem_span_U p
  refine Submodule.span_induction
    (p := fun q _ => polyLp q ∈ Submodule.span ℂ (Set.range charVec)) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨n, rfl⟩
    have heq : polyLp (U ℝ n) = charVec n := by
      apply Lp.ext
      filter_upwards [polyLp_coeFn (U ℝ n), (memLp_character n).coeFn_toLp] with x hx hy
      unfold charVec
      rw [hx, hy]; rfl
    rw [heq]
    exact Submodule.subset_span ⟨n, rfl⟩
  · have hzero : polyLp (0 : ℝ[X]) = 0 := by
      apply Lp.ext
      filter_upwards [polyLp_coeFn (0 : ℝ[X]), Lp.coeFn_zero ℂ 2 weylMeasure] with x hx hy
      rw [hx, hy]; simp
    rw [hzero]
    exact Submodule.zero_mem _
  · intro q₁ q₂ _ _ h₁ h₂
    have hadd : polyLp (q₁ + q₂) = polyLp q₁ + polyLp q₂ := by
      apply Lp.ext
      filter_upwards [polyLp_coeFn (q₁ + q₂), Lp.coeFn_add (polyLp q₁) (polyLp q₂),
        polyLp_coeFn q₁, polyLp_coeFn q₂] with x h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]; simp
    rw [hadd]
    exact Submodule.add_mem _ h₁ h₂
  · intro r q _ hq
    have hsmul : polyLp (r • q) = (r : ℂ) • polyLp q := by
      apply Lp.ext
      filter_upwards [polyLp_coeFn (r • q), Lp.coeFn_smul (r : ℂ) (polyLp q),
        polyLp_coeFn q] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]; simp
    rw [hsmul]
    exact Submodule.smul_mem _ (r : ℂ) hq

lemma charVec_dense :
    ⊤ ≤ (Submodule.span ℂ (Set.range charVec)).topologicalClosure := by
  intro f _
  change f ∈ closure (Submodule.span ℂ (Set.range charVec) : Set ClassSpace)
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε3 : (0 : ℝ) < ε / 3 := by linarith
  have hε6 : (0 : ℝ) < ε / 6 := by linarith
  have hf_mem : MemLp (f : ℝ → ℂ) 2 weylMeasure := Lp.memLp f
  obtain ⟨g, _, hg_dist, hg_cont, hg_mem⟩ :=
    hf_mem.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
      (ENNReal.ofReal_pos.mpr hε3).ne'
  obtain ⟨pRe, hpRe⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun x => (g x).re) (Complex.continuous_re.comp hg_cont).continuousOn (ε / 6) hε6
  obtain ⟨pIm, hpIm⟩ := exists_polynomial_near_of_continuousOn (-1) 1
    (fun x => (g x).im) (Complex.continuous_im.comp hg_cont).continuousOn (ε / 6) hε6
  let hRe : ClassSpace := polyLp pRe
  let hIm : ClassSpace := polyLp pIm
  let hPoly : ClassSpace := hRe + Complex.I • hIm
  have hPoly_mem : hPoly ∈ Submodule.span ℂ (Set.range charVec) :=
    Submodule.add_mem _ (poly_toLp_mem_span pRe)
      (Submodule.smul_mem _ Complex.I (poly_toLp_mem_span pIm))
  refine ⟨hPoly, hPoly_mem, ?_⟩
  let gLp : ClassSpace := hg_mem.toLp g
  have hd1 : dist f gLp ≤ ε / 3 := by
    rw [dist_eq_norm, Lp.norm_def]
    have hsub : eLpNorm (⇑(f - gLp)) 2 weylMeasure = eLpNorm ((f : ℝ → ℂ) - g) 2 weylMeasure := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f gLp, hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, Pi.sub_apply]
      change f x - (hg_mem.toLp g) x = f x - g x
      rw [h2]
    rw [hsub]
    exact (ENNReal.toReal_le_of_le_ofReal hε3.le hg_dist)
  have hd2 : dist gLp hPoly ≤ ε / 3 := by
    rw [dist_eq_norm, Lp.norm_def]
    have hpt : ∀ᵐ x ∂weylMeasure, ‖(gLp - hPoly) x‖ ≤ ε / 3 := by
      have hae : ∀ᵐ x ∂weylMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [ae_iff]; exact weylMeasure_compl_Icc
      filter_upwards [hae, Lp.coeFn_sub gLp hPoly, hg_mem.coeFn_toLp,
        Lp.coeFn_add hRe (Complex.I • hIm), Lp.coeFn_smul Complex.I hIm,
        polyLp_coeFn pRe, polyLp_coeFn pIm] with x hx hsub hg' hadd hsmul hre him
      have hval : (gLp - hPoly) x =
          (((g x).re - Polynomial.eval x pRe : ℝ) : ℂ) +
            Complex.I * (((g x).im - Polynomial.eval x pIm : ℝ) : ℂ) := by
        rw [hsub, Pi.sub_apply]
        dsimp only [gLp, hPoly]
        rw [hg', hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
        dsimp only [hRe, hIm]
        rw [hre, him]
        apply Complex.ext <;> simp
      rw [hval]
      calc
        ‖(((g x).re - Polynomial.eval x pRe : ℝ) : ℂ) +
            Complex.I * (((g x).im - Polynomial.eval x pIm : ℝ) : ℂ)‖
            ≤ ‖(((g x).re - Polynomial.eval x pRe : ℝ) : ℂ)‖ +
              ‖Complex.I * (((g x).im - Polynomial.eval x pIm : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |(g x).re - Polynomial.eval x pRe| + |(g x).im - Polynomial.eval x pIm| := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ = |Polynomial.eval x pRe - (g x).re| + |Polynomial.eval x pIm - (g x).im| := by
            rw [abs_sub_comm (g x).re, abs_sub_comm (g x).im]
        _ ≤ ε / 6 + ε / 6 := add_le_add (hpRe x hx).le (hpIm x hx).le
        _ = ε / 3 := by ring
    have hbound : eLpNorm (⇑(gLp - hPoly)) 2 weylMeasure ≤ ENNReal.ofReal (ε / 3) := by
      have hle := eLpNorm_le_of_ae_bound (p := 2) (μ := weylMeasure) (C := ε / 3)
        (Lp.aestronglyMeasurable (gLp - hPoly)) hpt
      simpa [measure_univ] using hle
    exact ENNReal.toReal_le_of_le_ofReal hε3.le hbound
  exact lt_of_le_of_lt (dist_triangle f gLp hPoly) (by linarith)

/-- Explicit inhabitant of `T001_221.CharacterBasis`, certifying non-vacuity of the
external Peter–Weyl basis hypothesis used in `reflect_basis`, `reflect_coefficient`,
`reflect_iff_sector`, and `coefficients_realized`. -/
def chebyshevCharacterBasis : CharacterBasis where
  basis := HilbertBasis.mk charVec_orthonormal charVec_dense
  represents n := by
    rw [HilbertBasis.coe_mk]
    exact (memLp_character n).coeFn_toLp

/-- Non-vacuity of `CharacterBasis` and concrete realization of basis eigenstates in the
two reflection sectors (`n = 0` with `z = 1` and `n = 1` with `z = -1`, which realize the
ground-level modes for `0 < κ`). -/
theorem characterBasis_nonempty_and_sectors :
    Nonempty CharacterBasis ∧
    reflect (chebyshevCharacterBasis.basis 0) = (1 : ℂ) • chebyshevCharacterBasis.basis 0 ∧
    reflect (chebyshevCharacterBasis.basis 1) = (-1 : ℂ) • chebyshevCharacterBasis.basis 1 := by
  refine ⟨⟨chebyshevCharacterBasis⟩, ?_, ?_⟩
  · simpa using reflect_basis chebyshevCharacterBasis 0
  · simpa using reflect_basis chebyshevCharacterBasis 1

/-- For `0 < κ`, no `ℂ`-linear map `T : Coeff →ₗ[ℂ] Coeff` mapping `InDomain κ ∩ Sector 1`
into `InDomain κ ∩ Sector (-1)`, sending every nonzero `a ∈ InDomain κ ∩ Sector 1` to a
nonzero vector (injective on `InDomain κ ∩ Sector 1`), and intertwining `hamiltonian κ` on
`InDomain κ ∩ Sector 1` exists (direct consequence of `disjoint_levels`). -/
theorem no_hamiltonian_intertwiner {κ : ℝ} (hκ : 0 < κ) :
    ¬ ∃ T : Coeff →ₗ[ℂ] Coeff,
      (∀ a, InDomain κ a → Sector 1 a → InDomain κ (T a) ∧ Sector (-1) (T a)) ∧
      (∀ a, InDomain κ a → Sector 1 a → (∃ n, a n ≠ 0) → ∃ n, T a n ≠ 0) ∧
      (∀ a, InDomain κ a → Sector 1 a → hamiltonian κ (T a) = T (hamiltonian κ a)) := by
  rintro ⟨T, hmap, hnz, hint⟩
  let e0 : Coeff := fun n => if n = 0 then 1 else 0
  have hdom : InDomain κ e0 := single_in_domain κ 0
  have hsec : Sector 1 e0 := fun n => by by_cases h : n = 0 <;> simp [e0, h]
  have hne : ∃ n, e0 n ≠ 0 := ⟨0, by simp [e0]⟩
  have hTe0 : InDomain κ (T e0) ∧ Sector (-1) (T e0) := hmap e0 hdom hsec
  have hTnz : ∃ n, T e0 n ≠ 0 := hnz e0 hdom hsec hne
  have hHe0 : hamiltonian κ e0 = 0 := by
    funext n
    by_cases h : n = 0 <;> simp [hamiltonian, energy, e0, h]
  have hE1 : IsLevel κ 1 0 := (levels_iff κ 1 0).mpr ⟨0, by norm_num, by simp [energy]⟩
  have hEm1 : IsLevel κ (-1) 0 := ⟨T e0, hTe0.1, hTe0.2, hTnz, fun n => by
    have h := congrFun (hint e0 hdom hsec) n
    rw [hHe0, map_zero] at h
    simpa using h⟩
  exact disjoint_levels hκ 0 ⟨hE1, hEm1⟩

/-- At `κ = 0`, there exists a `ℂ`-linear map `T : Coeff →ₗ[ℂ] Coeff` (witnessed by the right
shift) mapping `InDomain 0 ∩ Sector 1` into `InDomain 0 ∩ Sector (-1)`, sending every nonzero
`a ∈ InDomain 0 ∩ Sector 1` to a nonzero vector, and intertwining `hamiltonian 0` on
`InDomain 0 ∩ Sector 1` (showing that `0 < κ` in `no_hamiltonian_intertwiner` cannot be
relaxed to `0 ≤ κ`). -/
theorem zero_scale_shift_intertwiner :
    ∃ T : Coeff →ₗ[ℂ] Coeff,
      (∀ a, InDomain 0 a → Sector 1 a → InDomain 0 (T a) ∧ Sector (-1) (T a)) ∧
      (∀ a, InDomain 0 a → Sector 1 a → (∃ n, a n ≠ 0) → ∃ n, T a n ≠ 0) ∧
      (∀ a, InDomain 0 a → Sector 1 a → hamiltonian 0 (T a) = T (hamiltonian 0 a)) := by
  let shift : Coeff →ₗ[ℂ] Coeff :=
    { toFun := fun a n => match n with | 0 => 0 | k + 1 => a k
      map_add' := fun a b => by funext n; cases n <;> simp
      map_smul' := fun c a => by funext n; cases n <;> simp }
  refine ⟨shift, ?_, ?_, ?_⟩
  · intro a ha hsec
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hsum : Summable (fun n : ℕ => ‖shift a (n + 1)‖ ^ 2) := ha.1
      exact (summable_nat_add_iff 1).mp hsum
    · unfold SquareSummable
      have h0 : (fun n : ℕ => ‖hamiltonian 0 (shift a) n‖ ^ 2) = fun _ => 0 := by
        funext n; simp [hamiltonian, energy]
      rw [h0]
      exact summable_zero
    · intro n
      cases n with
      | zero => simp [shift]
      | succ k =>
        have hk := hsec k
        change (-1 : ℂ) ^ (k + 1) * a k = -1 * a k
        rw [pow_succ, mul_right_comm, hk]
        ring
  · rintro a _ _ ⟨n, hn⟩
    exact ⟨n + 1, hn⟩
  · intro a _ _
    funext n
    have h0 : hamiltonian 0 a = 0 := by funext k; simp [hamiltonian, energy]
    rw [h0, map_zero]
    simp [hamiltonian, energy]

/-- On the constant function `f ≡ 1`, `twist f = traceSign` satisfies the odd
`weylMeasure`-a.e. equation, yet fails pointwise oddness at `x = 0` and fails
`ContinuousOn` on `(-1, 1)` (explaining why `continuous_odd_vanishes` does not apply). -/
theorem twist_const_one_boundary :
    (∀ᵐ x ∂weylMeasure, twist (fun _ => (1 : ℂ)) (-x) = -1 * twist (fun _ => (1 : ℂ)) x) ∧
    twist (fun _ => (1 : ℂ)) (-0) ≠ -1 * twist (fun _ => (1 : ℂ)) 0 ∧
    ¬ ContinuousOn (twist (fun _ => (1 : ℂ))) (Set.Ioo (-1 : ℝ) 1) := by
  refine ⟨(twist_sector 1 (fun _ => (1 : ℂ))).mpr (.of_forall fun _ => by ring), ?_, ?_⟩
  · simp only [twist, traceSign, neg_zero, lt_self_iff_false, ↓reduceIte, mul_one, ne_eq]
    norm_num
  · intro hcont
    have hodd : ∀ᵐ x ∂weylMeasure, twist (fun _ => (1 : ℂ)) (-x) = -twist (fun _ => (1 : ℂ)) x := by
      filter_upwards [(twist_sector 1 (fun _ => (1 : ℂ))).mpr (.of_forall fun _ => by ring)] with x hx
      simpa using hx
    have h0 := continuous_odd_vanishes hcont hodd
    simp [twist, traceSign] at h0

/-- At `κ = -1`, `energy (-1) 1 = -3 / 4` and `{E | IsLevel (-1) 1 E}` has no lower bound
(so `0` is not its least element, witnessing that `ground_levels` fails at `κ = -1` and
cannot drop its sign hypothesis on `κ`). -/
theorem negative_scale_unbounded_below :
    energy (-1) 1 = -3 / 4 ∧
    (∀ M : ℝ, ∃ E : ℝ, IsLevel (-1) 1 E ∧ E < M) ∧
    ¬ IsLeast {E | IsLevel (-1) 1 E} 0 := by
  have hunb : ∀ M : ℝ, ∃ E : ℝ, IsLevel (-1) 1 E ∧ E < M := by
    intro M
    obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (-M))
    refine ⟨(-1 : ℝ) * k * (k + 1), (sector_energies (-1) _).1.mpr ⟨k, rfl⟩, ?_⟩
    have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
    have hkM : -M < k := lt_of_le_of_lt (le_max_right _ _) hk
    nlinarith
  refine ⟨by norm_num [energy], hunb, ?_⟩
  intro hleast
  obtain ⟨E, hE, hElt⟩ := hunb 0
  linarith [hleast.2 hE]

end

end LeanHEP.Topics.StrongCP.Audits.R001_221
