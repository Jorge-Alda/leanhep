import LeanHEP.Topics.StrongCP.Extensions.T001_106
import LeanHEP.Topics.StrongCP.Audits.R001_107

/-!
# Spectral weights, constant packets and angular limits

The finite examples use the conventions of T001_106. For the regulated
sector sum we use the first Fourier pairing of R001_107 and the normalization
of T001_107. All angle integrals use unnormalized angular measure.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_125

noncomputable section

/-! ### Finite spectral inverses (Ai:2020ptm, CPlimits.tex L858, L867–882) -/

section FiniteModes

open T001_106
open scoped Matrix

/-- If the proposed rows have singular Gram matrix, no linear combinations of
them can supply the missing dual coordinates. This includes the rows returned
by `correctedAdjoints` if its determinant hypothesis is dropped. -/
theorem singular_gram_no_recombination {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] {u : ι → V} {d : ι → ℂ} {T : V →ₗ[ℂ] V}
    (hu : LinearIndependent ℂ u) (hd : ∀ i, d i ≠ 0) (hT : ∀ i, T (u i) = d i • u i)
    (l : ι → V →ₗ[ℂ] ℂ) (hs : (modeGram u l).det = 0) (A : Matrix ι ι ℂ) :
    let S := modeSum u d (fun i => ∑ j, A i j • l j)
    ¬ ∀ x ∈ Submodule.span ℂ (Set.range u), T (S x) = x ∧ S (T x) = x := by
  intro S hinv
  have h := (modeSum_inverse_iff hu hd hT (fun i => ∑ j, A i j • l j)).mp hinv
  have hmul : A * modeGram u l = 1 := by
    rw [← h]
    ext i j
    simp [modeGram, Matrix.mul_apply, LinearMap.sum_apply]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hs, mul_zero, Matrix.det_one] at hdet
  exact zero_ne_one hdet

/-- Two nonorthogonal eigenmodes with distinct nonzero eigenvalues. The usual
conjugate rows give both off-diagonal entries equal to one. The naive inverse
fails already on the first vector. Gram correction works on the whole space.
Duplicating the first row makes the pairing singular while keeping the same
operator and eigenbasis. Neither the naive sum nor Gram inversion then works. -/
theorem two_mode_gram_test :
    let T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.toLin' !![2, 1; 0, 3]
    let u : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![1, 1]]
    let d : Fin 2 → ℂ := ![2, 3]
    let p : Fin 2 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ := fun i => LinearMap.proj i
    let l := ![p 0, p 0 + p 1]
    let b : Fin 2 → (Fin 2 → ℂ) →ₗ[ℂ] ℂ := fun _ => p 0
    LinearIndependent ℂ u ∧ (∀ i, d i ≠ 0) ∧ (∀ i, T (u i) = d i • u i) ∧
      modeGram u l = !![1, 1; 1, 2] ∧ (modeGram u l).det = 1 ∧
      modeSum u d l (u 0) 0 = 5 / 6 ∧ modeSum u d (correctedAdjoints u l) (u 0) 0 = 1 / 2 ∧
      (∀ x, T (modeSum u d (correctedAdjoints u l) x) = x ∧
        modeSum u d (correctedAdjoints u l) (T x) = x) ∧
      modeGram u b = !![1, 1; 1, 1] ∧ (modeGram u b).det = 0 ∧
      T (modeSum u d b (u 1 - u 0)) ≠ u 1 - u 0 ∧
      ¬ (∀ x, T (modeSum u d (correctedAdjoints u b) x) = x ∧
        modeSum u d (correctedAdjoints u b) (T x) = x) := by
  intro T u d p l b
  have hu : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp [u, Fin.sum_univ_two] at h0 h1
    fin_cases i
    · simpa [h1] using h0
    · exact h1
  have hd : ∀ i, d i ≠ 0 := by intro i; fin_cases i <;> norm_num [d]
  have hT : ∀ i, T (u i) = d i • u i := by
    intro i
    fin_cases i <;> ext j <;> fin_cases j <;>
      norm_num [T, u, d, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hg : modeGram u l = !![1, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [modeGram, u, l, p]
  have hdet : (modeGram u l).det = 1 := by rw [hg, Matrix.det_fin_two]; norm_num
  have hb : modeGram u b = !![1, 1; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [modeGram, u, b, p]
  have hs : (modeGram u b).det = 0 := by rw [hb, Matrix.det_fin_two]; norm_num
  have hinv (x : Fin 2 → ℂ) :
      T (modeSum u d (correctedAdjoints u l) x) = x ∧
        modeSum u d (correctedAdjoints u l) (T x) = x := by
    apply modeSum_gram_inverse hu hd hT l (by rw [hdet]; exact isUnit_one)
    have hx : x = (x 0 - x 1) • u 0 + x 1 • u 1 := by
      ext j
      fin_cases j <;> simp [u]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))
  refine ⟨hu, hd, hT, hg, hdet, ?_, ?_, hinv, hb, hs, ?_, ?_⟩
  · norm_num [modeSum, u, d, l, p, Fin.sum_univ_two]
  · have h := (hinv (u 0)).2
    rw [hT, map_smul] at h
    have h0 := congrFun h 0
    change (2 : ℂ) * modeSum u d (correctedAdjoints u l) (u 0) 0 = 1 at h0
    linear_combination h0 / 2
  · have hzero : modeSum u d b (u 1 - u 0) = 0 := by
      simp [modeSum, Fin.sum_univ_two, u, b, p]
    rw [hzero, map_zero]
    intro he
    simpa [u] using congrFun he 1
  · exact fun h => singular_gram_no_recombination hu hd hT b hs (modeGram u b)⁻¹
      (fun x _ => h x)

/-- A zero eigenvalue makes the totalized reciprocal erase a genuine mode.
No linear operator can be a left inverse on a span containing that mode. -/
theorem zero_eigenvalue_obstruction {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] (u : ι → V) (d : ι → ℂ) (T : V →ₗ[ℂ] V)
    (hT : ∀ i, T (u i) = d i • u i) (j : ι) (hu : u j ≠ 0) (hd : d j = 0) :
    (∀ q : ι → ℂ, modeKernel d (fun i => if i = j then 1 else 0) q = 0) ∧
      ∀ S : V →ₗ[ℂ] V, S (T (u j)) ≠ u j := by
  constructor
  · intro q
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i = j
    · simp [h, hd]
    · simp [h]
  · intro S
    rw [hT, hd, zero_smul, map_zero]
    exact Ne.symm hu

end FiniteModes

section Fresnel

open T001_106 T001_97 Complex MeasureTheory

/-- At fixed spatial coordinates take the zeroth Euclidean jet component from
a complex derivative. In L814 the rotated time component is then the derivative
along the real parameter of L821. L819 is read as supplying lower components,
as in `operator_map`. This identity concerns symbols at a point. -/
theorem operator_map_deriv {R : Type*} [Ring R] [Algebra ℂ R] (G : MinkowskiGamma R)
    (v t : ℝ) (m α : ℂ) (d A : ℂ → Fin 4 → ℂ) (f : ℂ → ℂ)
    (hf : HasDerivAt f (d (contour v * t) 0) (contour v * t)) :
    HasDerivAt (fun s : ℝ => f (contour v * s)) (pullLower v (d (contour v * t)) 0) t ∧
    I • diracSymbol (gammaUp G v)
        (Function.update (d (contour v * t)) 0 (deriv (fun s : ℝ => f (contour v * s)) t))
        (pullLower v (A (contour v * t))) - m • G.expIG5 α =
      -diracSymbol (gammaTimeFirst G) (d (contour v * t)) (A (contour v * t)) -
        m • G.expIG5 α := by
  have ht := (time_derivative v (t : ℂ) hf).comp_ofReal
  have he : Function.update (d (contour v * t)) 0 (deriv (fun s : ℝ => f (contour v * s)) t) =
      pullLower v (d (contour v * t)) := by
    funext μ
    by_cases h : μ = 0 <;> simp [h, ht.deriv, pullLower, timeFactor]
  refine ⟨by simpa [pullLower, timeFactor] using ht, ?_⟩
  rw [he]
  exact operator_map G v t m α d A

/-- Nonzero time-derivative test with the source matrices, the quadratic
function on the time line and unit spatial jet components. -/
theorem operator_map_square (v t : ℝ) (ht : t ≠ 0) (m α : ℂ) (A : ℂ → Fin 4 → ℂ) :
    let d := fun (z : ℂ) (μ : Fin 4) => if μ = 0 then 2 * z else 1
    let f := fun s : ℝ => (contour v * s) ^ 2
    deriv f t ≠ 0 ∧
    I • diracSymbol (gammaUp sourceGamma v)
        (Function.update (d (contour v * t)) 0 (deriv f t))
        (pullLower v (A (contour v * t))) - m • sourceGamma.expIG5 α =
      -diracSymbol (gammaTimeFirst sourceGamma) (d (contour v * t)) (A (contour v * t)) -
        m • sourceGamma.expIG5 α := by
  intro d f
  have h := operator_map_deriv sourceGamma v t m α d A (fun z => z ^ 2)
    (by simpa [d] using hasDerivAt_pow 2 (contour v * t))
  refine ⟨?_, h.2⟩
  have he : deriv f t = pullLower v (d (contour v * t)) 0 := h.1.deriv
  simp [he, d, pullLower, timeFactor, ht, contour_ne_zero]

/-- For arbitrary complex constants and positive widths the sum of the two
one-sided improper limits at π/4 gives the Euclidean value. Only a zero
product also has a Lebesgue integral on this contour. -/
theorem packet_constant_fresnel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℂ) :
    Ordinary (pairingIntegrand (contour (Real.pi / 4)) a b (Polynomial.C x) (Polynomial.C y))
      (∫ t, pairingIntegrand 1 a b (Polynomial.C x) (Polynomial.C y) t) ∧
    (∫ t, pairingIntegrand 1 a b (Polynomial.C x) (Polynomial.C y) t) =
      star x * y * ↑(Real.sqrt (Real.pi / ((a + b) / 2))) ∧
    (Integrable (pairingIntegrand (contour (Real.pi / 4)) a b (Polynomial.C x) (Polynomial.C y))
      ↔ x = 0 ∨ y = 0) := by
  have hp : 0 < (a + b) / 2 := by positivity
  have hc : 0 < (contour (Real.pi / 4)).re := by
    rw [(contour_coordinates _).1, Real.sin_pi_div_four]
    positivity
  have hd : (contour (Real.pi / 4) ^ 2).re = 0 :=
    (angle_decay (by positivity) (by linarith [Real.pi_pos])).2.mpr rfl
  have he (c : ℂ) : pairingIntegrand c a b (Polynomial.C x) (Polynomial.C y) =
      ray ((a + b) / 2) (Polynomial.C (star x * y)) c := by
    funext t
    rw [pairingIntegrand, pair_formula, Polynomial.map_C, starRingEnd_apply, Polynomial.C_mul]
  rw [he, he]
  exact ⟨boundary_pos hp hc hd _, real_axis_constant hp _, by
    simp [absolute_iff hp (contour_ne_zero _), hd, mul_eq_zero]⟩

/-- Extension of `packet_dual` to the Fresnel boundary for constant polynomials.
Euclidean orthonormality here already forces any two indices to coincide.
Thus these scalar Gaussians cannot model a multi-mode orthonormal family. -/
theorem packet_dual_fresnel {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (x : ι → ℂ)
    (ha : ∀ i, 0 < a i)
    (he : ∀ i j, (∫ t, pairingIntegrand 1 (a i) (a j)
      (Polynomial.C (x i)) (Polynomial.C (x j)) t) = if i = j then 1 else 0)
    (i j : ι) :
    i = j ∧
    Ordinary (pairingIntegrand (contour (Real.pi / 4)) (a i) (a j)
      (Polynomial.C (x i)) (Polynomial.C (x j))) (if i = j then 1 else 0) ∧
    ¬ Integrable (pairingIntegrand (contour (Real.pi / 4)) (a i) (a j)
      (Polynomial.C (x i)) (Polynomial.C (x j))) := by
  have hn (k : ι) : x k ≠ 0 := by
    intro hk
    have hu := (packet_constant_fresnel (ha k) (ha k) (x k) (x k)).2.1.symm.trans (he k k)
    simp [hk] at hu
  obtain ⟨ho, hu, hi⟩ := packet_constant_fresnel (ha i) (ha j) (x i) (x j)
  rw [he i j] at ho hu
  refine ⟨?_, ho, by simp [hi, hn]⟩
  by_contra hij
  rw [ite_eq_right hij] at hu
  have hroot : 0 < Real.sqrt (Real.pi / ((a i + a j) / 2)) := by
    have hi_pos := ha i
    have hj_pos := ha j
    positivity
  exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr (hn i)) (hn j))
    (Complex.ofReal_ne_zero.mpr hroot.ne') hu.symm

/-- A normalized singleton at width π realizes L858 in the ordinary sense.
The totalized Lebesgue integral would instead return zero. -/
theorem packet_dual_fresnel_singleton :
    Ordinary (pairingIntegrand (contour (Real.pi / 4)) Real.pi Real.pi 1 1) 1 ∧
    ¬ Integrable (pairingIntegrand (contour (Real.pi / 4)) Real.pi Real.pi 1 1) ∧
    (∫ t, pairingIntegrand (contour (Real.pi / 4)) Real.pi Real.pi 1 1 t) = 0 := by
  have he : (∫ t, pairingIntegrand 1 Real.pi Real.pi (Polynomial.C 1) (Polynomial.C 1) t) = 1 := by
    rw [(packet_constant_fresnel Real.pi_pos Real.pi_pos 1 1).2.1,
      add_self_div_two, div_self Real.pi_pos.ne']
    simp
  have h := (packet_dual_fresnel (fun _ : Unit => Real.pi) (fun _ => 1)
    (fun _ => Real.pi_pos) (fun _ _ => by simpa using he) () ()).2
  simpa using And.intro h.1 (And.intro h.2 (integral_undef h.2))

end Fresnel

/-! ### Regular limits on the imaginary axis (Ai:2020ptm#EQ-07)

For N ≥ 1 the first pairing already equals the sum-first result.
At an exact zero of the zeroth mode the ordinary normalization is undefined.
-/

open Filter Topology
open LeanHEP LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_102
open LeanHEP.Topics.StrongCP.Extensions.T001_107
open LeanHEP.Topics.StrongCP.Audits.R001_107

section Axis

lemma firstPair_eq {N : ℕ} (hN : 1 ≤ N) (w : ℂ) :
    firstPair N w = 2 * Real.pi * besselIC 1 w / besselIC 0 w := by
  rw [firstPair, pair_exp_normSum (by simpa using hN), mode, mul_div_assoc]

lemma continuous_besselIC (d : ℤ) : Continuous (besselIC d) := by
  unfold besselIC
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z : ℂ => fun t : ℝ =>
      Complex.exp (z * (Real.cos t : ℂ)) * (Real.cos ((d : ℝ) * t) : ℂ))
  unfold Function.uncurry
  fun_prop

variable {σ : ℂ} (hσ : σ = Complex.I ∨ σ = -Complex.I)
include hσ

lemma axis_values (x : ℝ) :
    besselIC 0 (σ * x) = (besselJ 0 x : ℂ) ∧
    besselIC 1 (σ * x) = σ * (besselJ 1 x : ℂ) := by
  rcases hσ with rfl | rfl
  · simp [besselIC_pure_imag]
  · simp [neg_mul, besselIC_neg_arg, besselIC_pure_imag]

/-- At arbitrarily large simple zeros the numerator survives. Lean assigns
zero to the quotient there. On a punctured neighbourhood the denominator
stays nonzero and the norm exceeds any prescribed bound, for every N ≥ 1. -/
theorem axis_poles (R : ℝ) :
    ∃ a : ℝ, R < a ∧ besselJ 0 a = 0 ∧ deriv (besselJ 0) a ≠ 0 ∧
      besselIC 0 (σ * a) = 0 ∧ besselIC 1 (σ * a) ≠ 0 ∧
      (∀ N : ℕ, 1 ≤ N → firstPair N (σ * a) = 0) ∧
      ∀ M : ℝ, ∀ᶠ (x : ℝ) in 𝓝[≠] a, besselIC 0 (σ * x) ≠ 0 ∧
        ∀ N : ℕ, 1 ≤ N → M < ‖firstPair N (σ * x)‖ := by
  obtain ⟨a, ha, hz, hd⟩ := besselJ_exists_simple_zero 0
    (a := max R 0 + 1) (by simp; positivity)
  have hp : 0 < a := by linarith [ha.1, le_max_right R 0]
  have h0 : besselIC 0 (σ * a) = 0 := by rw [(axis_values hσ a).1, hz]; simp
  have h1 : besselIC 1 (σ * a) ≠ 0 := by
    rw [(axis_values hσ a).2]
    have hJ : besselJ 1 a = -deriv (besselJ 0) a := by
      simpa using besselJ_step 0 (s := 1) (.inl rfl) hp.ne'
    rw [hJ]
    rcases hσ with rfl | rfl <;> simp [hd, Complex.I_ne_zero]
  refine ⟨a, by linarith [ha.1, le_max_left R 0], hz, hd, h0, h1,
    fun N hN => by rw [firstPair_eq hN, h0, div_zero], ?_⟩
  intro M
  have hsl := (besselJ_hasDerivAt 0 a).tendsto_slope
  rw [← (besselJ_hasDerivAt 0 a).deriv] at hsl
  have hn : ∀ᶠ (x : ℝ) in 𝓝[≠] a, besselIC 0 (σ * x) ≠ 0 := by
    filter_upwards [hsl.eventually_ne hd] with x hx
    rw [(axis_values hσ x).1, Complex.ofReal_ne_zero]
    intro he
    exact hx (by simp [slope_def_field, he, hz])
  have hc : Continuous (fun x : ℝ => σ * (x : ℂ)) := by fun_prop
  have hl : Continuous (fun x : ℝ => M * ‖besselIC 0 (σ * x)‖) :=
    continuous_const.mul ((continuous_besselIC 0).comp hc).norm
  have hr : Continuous (fun x : ℝ => ‖2 * Real.pi * besselIC 1 (σ * x)‖) :=
    (continuous_const.mul ((continuous_besselIC 1).comp hc)).norm
  have ht := hl.continuousAt.eventually_lt hr.continuousAt
    (x₀ := a) (by simp only [h0, norm_zero, mul_zero, norm_pos_iff]; exact mul_ne_zero (by simp [Real.pi_ne_zero]) h1)
  filter_upwards [hn, ht.filter_mono nhdsWithin_le_nhds] with x hx hgt
  refine ⟨hx, fun N hN => ?_⟩
  rw [firstPair_eq hN, norm_div, lt_div_iff₀ (norm_pos_iff.mpr hx)]
  exact hgt

/-- The filter removes the exact poles before taking the large-volume limit. -/
def regularAxis (s : ℂ) : Filter ℝ :=
  atTop ⊓ 𝓟 {x : ℝ | besselIC 0 (s * x) ≠ 0}

theorem axis_spikes (R M : ℝ) :
    ∃ x : ℝ, R < x ∧ besselIC 0 (σ * x) ≠ 0 ∧
      ∀ N : ℕ, 1 ≤ N → M < ‖firstPair N (σ * x)‖ := by
  obtain ⟨a, ha, _, _, _, _, _, hb⟩ := axis_poles hσ R
  exact ((show ∀ᶠ x in 𝓝[≠] a, R < x from
    (eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds).and (hb M)).exists

/-- Neither iterated order nor the joint filter has a finite limit, even
on the domain of ordinary division. See also R001_107.imaginary_failure
for Lean's everywhere-defined quotient. -/
theorem regular_axis_failure (L : ℂ) :
    (¬ Tendsto (fun p : ℕ × ℝ => firstPair p.1 (σ * p.2))
      (atTop ×ˢ regularAxis σ) (𝓝 L)) ∧
    (¬ IteratedLimit (fun (N : ℕ) (x : ℝ) => firstPair N (σ * x))
      atTop (regularAxis σ) L) ∧
    (¬ IteratedLimit (fun (x : ℝ) (N : ℕ) => firstPair N (σ * x))
      (regularAxis σ) atTop L) := by
  have fail (l : ℂ) :
      ¬ Tendsto (fun x : ℝ => firstPair 1 (σ * x)) (regularAxis σ) (𝓝 l) := by
    intro ht
    obtain ⟨R, hr⟩ := eventually_atTop.mp (eventually_inf_principal.mp
      (ht.norm.eventually_lt_const (show ‖l‖ < ‖l‖ + 1 by linarith)))
    obtain ⟨x, hx, hn, hb⟩ := axis_spikes hσ R (‖l‖ + 1)
    exact (hb 1 le_rfl).not_ge (hr x hx.le hn).le
  refine ⟨?_, ?_, ?_⟩
  · intro hj
    have hh : Tendsto (fun x : ℝ => ⌊x⌋₊) (regularAxis σ) atTop :=
      tendsto_nat_floor_atTop.mono_left inf_le_left
    refine fail L ((hj.comp (hh.prodMk tendsto_id)).congr' ?_)
    filter_upwards [hh.eventually (eventually_ge_atTop 1)] with x hx
    exact firstPair_stable hx _
  · rintro ⟨g, hg, _⟩
    obtain ⟨N, hn, hN⟩ := (hg.and (eventually_ge_atTop 1)).exists
    exact fail (g N) (hn.congr (fun _ => firstPair_stable hN _))
  · rintro ⟨g, hg, hL⟩
    refine fail L (hL.congr' ?_)
    filter_upwards [hg] with x hx
    refine tendsto_nhds_unique hx (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (firstPair_stable hN _).symm

end Axis

/-! ### Dependence on the damping angle

Write θ = ±π/2 and approach the endpoint through angles uθ with 0 < u < 1.
The first Fourier test detects spikes at arbitrarily large radii as u varies towards 1. -/

section Tilt

variable {θ : ℝ} (hθ : θ = Real.pi / 2 ∨ θ = -(Real.pi / 2))
include hθ

lemma fixed_tilt {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun R : ℝ => firstPair N (ray (u * θ) R)) atTop (𝓝 (2 * Real.pi)) := by
  have he : |θ| = Real.pi / 2 := by
    rcases hθ with rfl | rfl <;> simp [abs_of_pos Real.pi_div_two_pos]
  have ha : |u * θ| < Real.pi / 2 := by
    rw [abs_mul, he, abs_of_pos hu.1]
    exact mul_lt_of_lt_one_left Real.pi_div_two_pos hu.2
  have ht := (mode_tendsto ha 1).const_mul (2 * Real.pi : ℂ)
  rw [mul_one] at ht
  exact ht.congr (fun _ => (pair_exp_normSum (k := 1) (by simpa using hN) _).symm)

/-- With tilt arbitrarily close to either endpoint, the first pairing at
regular arguments is unbounded on every tail, simultaneously for all N ≥ 1. -/
theorem tilt_spikes {b : ℝ} (hb : b < 1) (R M : ℝ) :
    ∃ x : ℝ, R < x ∧ ∃ u ∈ Set.Ioo (max b 0) 1, besselIC 0 (ray (u * θ) x) ≠ 0 ∧
      ∀ N : ℕ, 1 ≤ N → M < ‖firstPair N (ray (u * θ) x)‖ := by
  let s := Complex.exp (Complex.I * (θ : ℂ))
  have hs : s = Complex.I ∨ s = -Complex.I := by
    unfold s
    rw [mul_comm]
    rcases hθ with rfl | rfl
    · left
      push_cast
      exact Complex.exp_pi_div_two_mul_I
    · right
      push_cast
      rw [← neg_div]
      exact Complex.exp_neg_pi_div_two_mul_I
  obtain ⟨x, hx, hn, hM⟩ := axis_spikes hs R M
  let z := fun u : ℝ => ray (u * θ) x
  have hz : z 1 = s * x := by simp [z, ray, s, mul_comm]
  have hc : Continuous z := by unfold z ray; fun_prop
  have h0 := (continuous_besselIC 0).comp hc
  have hd : (besselIC 0 ∘ z) 1 ≠ 0 := by simpa only [Function.comp_apply, hz] using hn
  have ht : ContinuousAt (fun u => firstPair 1 (z u)) 1 := by
    simp_rw [firstPair_eq (N := 1) le_rfl]
    exact (continuous_const.mul ((continuous_besselIC 1).comp hc)).continuousAt.div
      h0.continuousAt hd
  have hg := ht.norm.tendsto.eventually_const_lt
    (show M < ‖firstPair 1 (z 1)‖ by rw [hz]; exact hM 1 le_rfl)
  have he := (h0.continuousAt.eventually_ne hd).and hg
  have hi : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Set.Ioo (max b 0) 1 :=
    Ioo_mem_nhdsLT (max_lt hb zero_lt_one)
  obtain ⟨u, hu, hden, hgt⟩ := (hi.and (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨x, hx, u, hu, hden, fun N hN => ?_⟩
  rw [firstPair_stable hN]
  exact hgt

/-- Uniform convergence fails in every one-sided strip, already on this
single smooth periodic test. The cutoffs may tend to infinity jointly
with the radius or stay fixed above zero. -/
theorem tilt_nonuniform {b : ℝ} (hb : b < 1) :
    (¬ TendstoUniformlyOn
      (fun p : ℕ × ℝ => fun u => firstPair p.1 (ray (u * θ) p.2))
      (fun _ => 2 * Real.pi) (atTop ×ˢ atTop) (Set.Ioo (max b 0) 1)) ∧
    ∀ N : ℕ, 1 ≤ N → ¬ TendstoUniformlyOn
      (fun x : ℝ => fun u => firstPair N (ray (u * θ) x))
      (fun _ => 2 * Real.pi) atTop (Set.Ioo (max b 0) 1) := by
  have fail (N : ℕ) (hN : 1 ≤ N) :
      ¬ ∀ᶠ x : ℝ in atTop, ∀ u ∈ Set.Ioo (max b 0) 1,
        dist (2 * Real.pi : ℂ) (firstPair N (ray (u * θ) x)) < 1 := by
    intro ht
    obtain ⟨R, hr⟩ := eventually_atTop.mp ht
    obtain ⟨x, hx, u, hu, _, hl⟩ := tilt_spikes hθ hb R (1 + ‖(2 * Real.pi : ℂ)‖)
    have hh := hr x hx.le u hu
    rw [dist_comm, dist_eq_norm] at hh
    exact (hl N hN).not_ge ((norm_le_norm_sub_add _ _).trans (add_le_add_left hh.le _))
  constructor
  · intro h
    obtain ⟨_, hn, _, hx, hp⟩ := eventually_prod_iff.mp
      (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one)
    obtain ⟨N, hN, hk⟩ := (hn.and (eventually_ge_atTop 1)).exists
    exact fail N hk (hx.mono fun _ hy => hp hN hy)
  · intro N hN h
    exact fail N hN (Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one)

end Tilt

section LeftRays

open Filter Topology
open LeanHEP LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_97 LeanHEP.Topics.StrongCP.Extensions.T001_102
open LeanHEP.Topics.StrongCP.Extensions.T001_107

/-! ## Fixed left-half-plane rays (Ai:2020ptm#EQ-07, `CPlimits.tex` L1441–1451)

Reflection rotates the finite sum by π at every cutoff. The bounds on the ray angle
include both descriptions of the negative real axis. -/

/-- A sign reversal of the argument shifts the unnormalized kernel by a half period. -/
lemma rawSum_neg (N : ℕ) (w : ℂ) (t : ℝ) :
    rawSum N (-w) t = rawSum N w (t + Real.pi) := by
  unfold rawSum
  refine Finset.sum_congr rfl fun d _ => ?_
  have h : (-1 : ℂ) ^ d.natAbs = (-1 : ℂ) ^ d := by
    rcases Int.natAbs_eq d with hd | hd
    · conv_rhs => rw [hd, zpow_natCast]
    · conv_rhs => rw [hd, zpow_neg, zpow_natCast]
      rcases neg_one_pow_eq_or ℂ d.natAbs with he | he <;> rw [he] <;> norm_num
  rw [besselIC_neg_arg, h, ← mul_assoc, ← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The zeroth mode is unchanged, so the normalized kernel shifts by the same angle. -/
lemma normSum_neg (N : ℕ) (w : ℂ) (t : ℝ) :
    normSum N (-w) t = normSum N w (t + Real.pi) := by
  simp [normSum, rawSum_neg, besselIC_neg_arg]

/-- Every fixed left ray eventually has nonvanishing zeroth mode. -/
theorem besselIC_zero_ne_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi) :
    ∀ᶠ R : ℝ in atTop, besselIC 0 (ray φ R) ≠ 0 := by
  obtain ⟨ψ, hψ, hneg⟩ := exists_reflected hφ1 hφ2
  simpa [hneg, besselIC_neg_arg] using besselIC_zero_ne hψ

/-- The modulus of the unnormalized zeroth mode diverges on every fixed left ray. -/
theorem norm_besselIC_zero_tendsto_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi) :
    Tendsto (fun R : ℝ => ‖besselIC 0 (ray φ R)‖) atTop atTop := by
  obtain ⟨ψ, hψ, hneg⟩ := exists_reflected hφ1 hφ2
  simpa [hneg, besselIC_neg_arg] using norm_besselIC_zero_tendsto hψ

/-- The joint raw pairing diverges in modulus for every 2π-periodic C¹ test nonzero at π. -/
theorem raw_unbounded_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi))
    (hπ : f Real.pi ≠ 0) :
    Tendsto (fun p : ℕ × ℝ => ‖pair f (rawSum p.1 (ray φ p.2))‖) (atTop ×ˢ atTop) atTop := by
  have hpos : 0 < ‖(2 * Real.pi * f Real.pi : ℂ)‖ := norm_pos_iff.mpr
    (mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') hπ)
  have h := (joint_limit_left hφ1 hφ2 hf hp).norm.pos_mul_atTop hpos
    ((norm_besselIC_zero_tendsto_left hφ1 hφ2).comp tendsto_snd)
  refine h.congr' ?_
  filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℝ))).eventually
    (besselIC_zero_ne_left hφ1 hφ2)] with p hz
  simp only [Function.comp_apply]
  rw [pair_normSum_eq_div, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-- At fixed cutoff the volume limit is a phase window centered at π modulo 2π. -/
theorem normSum_volume_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi)
    (N : ℕ) (t : ℝ) :
    Tendsto (fun R : ℝ => normSum N (ray φ R) t) atTop (𝓝 (phaseWindowSum (t + Real.pi) N)) := by
  obtain ⟨ψ, hψ, hneg⟩ := exists_reflected hφ1 hφ2
  simp only [hneg, normSum_neg]
  exact normSum_volume hψ N _

/-- For every angle the normalized volume-first iterated limit fails on each left ray. -/
theorem no_pointwise_volume_first_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi)
    (t : ℝ) (L : ℂ) :
    ¬ IteratedLimit (fun (N : ℕ) (R : ℝ) => normSum N (ray φ R) t) atTop atTop L := by
  obtain ⟨ψ, hψ, hneg⟩ := exists_reflected hφ1 hφ2
  simp only [hneg, normSum_neg]
  exact no_pointwise_volume_first hψ _ L

/-- For every angle the normalized joint pointwise limit fails on each left ray. -/
theorem no_pointwise_joint_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi)
    (t : ℝ) (L : ℂ) :
    ¬ Tendsto (fun p : ℕ × ℝ => normSum p.1 (ray φ p.2) t) (atTop ×ˢ atTop) (𝓝 L) := by
  obtain ⟨ψ, hψ, hneg⟩ := exists_reflected hφ1 hφ2
  simp only [hneg, normSum_neg]
  exact no_pointwise_joint hψ _ L

/-- Summing all sectors first, the normalized density tends to zero away from π modulo 2π. -/
theorem density_tendsto_zero_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi)
    {t : ℝ} (ht : -1 < Real.cos t) :
    Tendsto (fun R : ℝ => Complex.exp (ray φ R * Real.cos t) / besselIC 0 (ray φ R))
      atTop (𝓝 0) := by
  obtain ⟨ψ, hψ, hneg⟩ := exists_reflected hφ1 hφ2
  have hc : Real.cos (t + Real.pi) < 1 := by rw [Real.cos_add_pi]; linarith
  simpa [hneg, besselIC_neg_arg, Real.cos_add_pi] using density_tendsto_zero hψ hc

/-- Summing all sectors first, the normalized density diverges in modulus at π modulo 2π. -/
theorem density_tendsto_atTop_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi)
    {t : ℝ} (ht : Real.cos t = -1) :
    Tendsto (fun R : ℝ => ‖Complex.exp (ray φ R * Real.cos t) / besselIC 0 (ray φ R)‖)
      atTop atTop := by
  obtain ⟨ψ, hψ, hneg⟩ := exists_reflected hφ1 hφ2
  have hc : Real.cos (t + Real.pi) = 1 := by rw [Real.cos_add_pi, ht, neg_neg]
  simpa [hneg, besselIC_neg_arg, Real.cos_add_pi] using density_tendsto_atTop hψ hc

end LeftRays

/-! ### Provenance

These extensions test the displayed formulas as mathematical models.
The finite Gram tests do not require a completeness assumption. The
fixed-tilt result uses the open right sector of LIMIT-02. The imaginary
axis and the left sector have their own explicit angle conditions. -/

def two_mode_gram_test_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-27"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.two_mode_gram_test"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 868
    lineEnd := 882
    latexLabel := some "eq:Scontinuation"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def singular_gram_no_recombination_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-27"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.singular_gram_no_recombination"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 868
    lineEnd := 882
    latexLabel := some "eq:Scontinuation"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def zero_eigenvalue_obstruction_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-27"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.zero_eigenvalue_obstruction"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 868
    lineEnd := 882
    latexLabel := some "eq:Scontinuation"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def operator_map_deriv_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-26"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.operator_map_deriv"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 812
    lineEnd := 823
    latexLabel := some "eq:Diraccont"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def operator_map_square_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-26"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.operator_map_square"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 812
    lineEnd := 823
    latexLabel := some "eq:Diraccont"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def packet_constant_fresnel_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.packet_constant_fresnel"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 855
    lineEnd := 865
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def packet_dual_fresnel_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.packet_dual_fresnel"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 855
    lineEnd := 865
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def packet_dual_fresnel_singleton_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.packet_dual_fresnel_singleton"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 855
    lineEnd := 865
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def axis_poles_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.axis_poles"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def axis_spikes_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.axis_spikes"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def regular_axis_failure_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.regular_axis_failure"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def fixed_tilt_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.fixed_tilt"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  validityLimits := ["Ai:2020ptm#LIMIT-02"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def tilt_spikes_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.tilt_spikes"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def tilt_nonuniform_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.tilt_nonuniform"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def raw_unbounded_left_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.raw_unbounded_left"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def no_pointwise_volume_first_left_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.no_pointwise_volume_first_left"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def no_pointwise_joint_left_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.no_pointwise_joint_left"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def density_tendsto_zero_left_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.density_tendsto_zero_left"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def density_tendsto_atTop_left_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_125.density_tendsto_atTop_left"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_125
