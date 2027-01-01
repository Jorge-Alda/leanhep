import LeanHEP.Topics.StrongCP.Extensions.T001_183
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First correction in a fixed Fourier sector

Ai:2024cnp, reply_to_recents.tex L92, motivates testing a fixed-sector
expectation in a smooth periodic scalar model. We use radians and the factor
exp(−iQt) in both moments. At a nondegenerate minimum t, write
a = f″(t), c = f‴(t), p = O′(t), and d = O″(t). The coefficient multiplying
1/V is d/(2a) − cp/(2a²) − iQp/a. The remainder estimate is for each fixed Q. For comparison, Brower et al., QCD at Fixed
Topology (hep-lat/0302005), study finite-volume effects of restricting the
topological charge. Here the coefficient belongs to a scalar Fourier integral.

Signed by @arossia94, model gpt-6.2-astra, effort ultra.
-/

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_215
open Filter MeasureTheory
open scoped Topology

def freq (k : ℤ) : ℂ := -Complex.I * (k : ℂ)

def density (V : ℝ) (k : ℤ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-(V : ℂ) * (f t : ℂ) + freq k * (t : ℂ))

def radMoment (V : ℝ) (k : ℤ) (f : ℝ → ℝ) (b : ℝ → ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), density V k f t * b t

def radRatio (V : ℝ) (k : ℤ) (f : ℝ → ℝ) (b : ℝ → ℂ) : ℂ :=
  radMoment V k f b / radMoment V k f (fun _ => 1)

theorem density_continuous (V : ℝ) (k : ℤ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (density V k f) := by unfold density; fun_prop

theorem density_deriv (V : ℝ) (k : ℤ) {f : ℝ → ℝ} {a t : ℝ} (hf : HasDerivAt f a t) :
    HasDerivAt (density V k f) (density V k f t * (-(V : ℂ) * (a : ℂ) + freq k)) t := by
  have h := ((hf.ofReal_comp.const_mul (-(V : ℂ))).add
    ((hasDerivAt_id t).ofReal_comp.const_mul (freq k))).cexp
  unfold density
  simpa [Function.comp_def] using h

theorem density_end (V : ℝ) (k : ℤ) {f : ℝ → ℝ} (h : f (2*Real.pi) = f 0) :
    density V k f (2*Real.pi) = density V k f 0 := by
  have hh : freq k * ((2 * Real.pi : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold freq
    push_cast
    ring
  simp only [density, h, hh, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Integration by parts on one period. The endpoint assumptions suffice even
when this integral is considered independently of a periodic extension. -/
theorem periodic_parts (V : ℝ) (k : ℤ) (f a : ℝ → ℝ) (b d : ℝ → ℂ)
    (hf : ∀ t, HasDerivAt f (a t) t) (ha : Continuous a)
    (hb : ∀ t, HasDerivAt b (d t) t) (hd : Continuous d)
    (pf : f (2*Real.pi) = f 0) (pb : b (2*Real.pi) = b 0) :
    (V : ℂ) * radMoment V k f (fun t => (a t : ℂ) * b t) =
      radMoment V k f (fun t => d t + freq k * b t) := by
  have cf := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have cb := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  have cw := density_continuous V k cf
  let A (t : ℝ) := density V k f t * (d t + freq k * b t)
  let B (t : ℝ) := (V : ℂ) * (density V k f t * ((a t : ℂ) * b t))
  have da (t : ℝ) : HasDerivAt (fun x => density V k f x * b x) (A t - B t) t := by
    convert (density_deriv V k (hf t)).mul (hb t) using 1
    dsimp [A, B]
    ring
  have cA : Continuous A := cw.mul (hd.add (continuous_const.mul cb))
  have cB : Continuous B := continuous_const.mul (cw.mul ((Complex.continuous_ofReal.comp ha).mul cb))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2*Real.pi) (fun t _ => da t) ((cA.sub cB).intervalIntegrable _ _)
  rw [density_end V k pf, pb, sub_self, intervalIntegral.integral_sub
    (cA.intervalIntegrable _ _) (cB.intervalIntegrable _ _)] at ht
  change (∫ t in (0 : ℝ)..(2*Real.pi), A t) - (∫ t in (0 : ℝ)..(2*Real.pi),
    (V : ℂ) * (density V k f t * ((a t : ℂ) * b t))) = 0 at ht
  rw [intervalIntegral.integral_const_mul] at ht
  exact (sub_eq_zero.mp ht).symm

/-- Slope and intercept determine the affine dependence on integer charge. -/
def firstCoefficient (a c : ℝ) (p d : ℂ) (k : ℤ) : ℂ :=
  (d - (c : ℂ) * (p / (a : ℂ))) / (2 * (a : ℂ)) + freq k * (p / (a : ℂ))

theorem coefficient_difference (a c : ℝ) (p d : ℂ) (j k : ℤ) :
    firstCoefficient a c p d k - firstCoefficient a c p d j =
      (freq k - freq j) * (p / (a : ℂ)) := by unfold firstCoefficient; ring

theorem recover_two_charges (a c : ℝ) (p d : ℂ) {j k : ℤ} (h : j ≠ k) :
    (firstCoefficient a c p d k - firstCoefficient a c p d j) / (freq k - freq j) =
      p / (a : ℂ) := by
  have hi : freq k - freq j ≠ 0 := by
    intro he
    have := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) (sub_eq_zero.mp he)
    exact h (by exact_mod_cast this.symm)
  rw [coefficient_difference, mul_div_cancel_left₀ _ hi]

/-- For any positive curvature and any real cubic derivative, jets with the
same two observable combinations have exactly the same coefficient for every charge. -/
theorem compatible_jets {a : ℝ} (ha : 0 < a) (c : ℝ) (s d : ℂ) (k : ℤ) :
    firstCoefficient a c ((a : ℂ) * s) (2 * (a : ℂ) * d + (c : ℂ) * s) k =
      d + freq k * s := by
  have hn : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  unfold firstCoefficient
  field_simp
  ring

/-- The observable consisting of a constant plus the derivative of the potential
has an exact expectation at all nonzero volumes with nonvanishing denominator. -/
theorem derivative_observable (V : ℝ) (hV : V ≠ 0) (k : ℤ) (b₀ : ℂ) (f a : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (a t) t) (ha : Continuous a) (pf : f (2*Real.pi) = f 0)
    (hz : radMoment V k f (fun _ => 1) ≠ 0) :
    radRatio V k f (fun t => b₀ + (a t : ℂ)) = b₀ + freq k / (V : ℂ) := by
  let Z := radMoment V k f (fun _ => 1)
  have hc : Continuous (density V k f) :=
    density_continuous V k (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt)
  have h := periodic_parts V k f a (fun _ => 1) (fun _ => 0) hf ha
    (fun _ => hasDerivAt_const _ _) continuous_const pf rfl
  have hZ : (∫ t in (0 : ℝ)..(2*Real.pi), density V k f t) = Z := by simp [Z, radMoment]
  have h1 : (V : ℂ) * radMoment V k f (fun t => (a t : ℂ)) = Z * freq k := by
    simpa [radMoment, intervalIntegral.integral_mul_const, hZ] using h
  have hsum : radMoment V k f (fun t => b₀ + (a t : ℂ)) =
      Z * b₀ + radMoment V k f (fun t => (a t : ℂ)) := by
    simp only [radMoment, mul_add]
    have hA : IntervalIntegrable (fun t => density V k f t * b₀) volume 0 (2*Real.pi) :=
      (hc.mul continuous_const).intervalIntegrable _ _
    have hB : IntervalIntegrable (fun t => density V k f t * (a t : ℂ)) volume 0 (2*Real.pi) :=
      (hc.mul (Complex.continuous_ofReal.comp ha)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hA hB,
      intervalIntegral.integral_mul_const, hZ]
  have hv : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
  change _ / Z = _
  rw [hsum, div_eq_iff (show Z ≠ 0 from hz)]
  field_simp [hv]
  linear_combination h1

theorem coefficient_of_product_jets {a : ℝ} (ha : 0 < a) (c : ℝ) (s d : ℂ) (k : ℤ) :
    firstCoefficient a c ((a : ℂ)*s) ((c : ℂ)*s + 2*(a : ℂ)*d) k = d + freq k*s := by
  simpa only [add_comm ((c : ℂ)*s) _] using compatible_jets ha c s d k

/-- At the minimum, differentiating the local identity b−b₀=uH twice identifies
the coefficient H′−ikH when u is the derivative of the scalar potential. -/
theorem local_jet_coefficient {t a c : ℝ} (ha : 0 < a) (k : ℤ) (b₀ : ℂ)
    (b u u₁ H H₁ : ℝ → ℂ) (H₂ : ℂ) (hu : ∀ z, HasDerivAt u (u₁ z) z)
    (hu' : HasDerivAt u₁ (c : ℂ) t) (hH : ∀ z, HasDerivAt H (H₁ z) z)
    (hH' : HasDerivAt H₁ H₂ t) (h0 : u t = 0) (h1 : u₁ t = (a : ℂ))
    (he : b =ᶠ[𝓝 t] fun z => b₀ + u z * H z) :
    firstCoefficient a c (deriv b t) (deriv (deriv b) t) k = H₁ t + freq k * H t := by
  have hd (z : ℝ) : HasDerivAt (fun z => b₀ + u z * H z) (u₁ z * H z + u z * H₁ z) z :=
    ((hu z).mul (hH z)).const_add b₀
  have he' : deriv b =ᶠ[𝓝 t] fun z => u₁ z * H z + u z * H₁ z :=
    he.deriv.trans (.of_forall fun z => (hd z).deriv)
  have hd2 := ((hu'.mul (hH t)).add ((hu t).mul hH')).deriv
  change deriv (fun z => u₁ z * H z + u z * H₁ z) t = _ at hd2
  have hb : deriv b t = (a : ℂ)*H t := by simpa [h0, h1] using he'.eq_of_nhds
  have hb2 : deriv (deriv b) t = (c : ℂ)*H t + 2*(a : ℂ)*H₁ t := by
    rw [he'.deriv_eq, hd2, h0, h1]
    ring
  rw [hb, hb2, coefficient_of_product_jets ha]

/-- Two distinct charges determine exactly the slope and the intercept of the
first coefficient. This statement concerns the derivative combinations in the
coefficient, for any two sets of jets. -/
theorem equal_iff_combinations (a c A C : ℝ) (p d P D : ℂ) {j k : ℤ} (h : j ≠ k) :
    (firstCoefficient a c p d j = firstCoefficient A C P D j ∧
      firstCoefficient a c p d k = firstCoefficient A C P D k) ↔
    p / (a : ℂ) = P / (A : ℂ) ∧
      (d - (c : ℂ) * (p / (a : ℂ))) / (2 * (a : ℂ)) =
      (D - (C : ℂ) * (P / (A : ℂ))) / (2 * (A : ℂ)) := by
  constructor
  · rintro ⟨hj,hk⟩
    have hs : p / (a : ℂ) = P / (A : ℂ) := by
      rw [← recover_two_charges a c p d h, ← recover_two_charges A C P D h, hj, hk]
    refine ⟨hs, ?_⟩
    unfold firstCoefficient at hj
    rw [hs] at hj ⊢
    exact add_right_cancel hj
  · rintro ⟨hs, hd⟩
    constructor <;> unfold firstCoefficient <;> rw [hd, hs]

/-- At every positive scale for which the sector has nonzero mass, the cosine
potential and its derivative insertion give the same response for every
potential amplitude. Curvature can therefore vary in this family. -/
theorem cosine_derivative_ratio {V : ℝ} (hV : 0 < V) (k : ℤ) (A : ℝ) (b₀ : ℂ)
    (hz : radMoment V k (fun t => A * (1 - Real.cos t)) (fun _ => 1) ≠ 0) :
    radRatio V k (fun t => A * (1 - Real.cos t)) (fun t => b₀ + ((A * Real.sin t : ℝ) : ℂ)) =
      b₀ + freq k / (V : ℂ) := by
  apply derivative_observable V hV.ne' k b₀
  · intro t
    simpa using (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul A)
  · fun_prop
  · simp
  · exact hz

theorem cosine_curvature (A : ℝ) :
    deriv (deriv (fun t => A * (1 - Real.cos t))) 0 = A := by
  have he (t : ℝ) : HasDerivAt (fun t => A * (1 - Real.cos t)) (A * Real.sin t) t := by
    simpa using (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).const_mul A)
  have hp : deriv (fun t => A * (1 - Real.cos t)) = fun t => A * Real.sin t := funext fun t => (he t).deriv
  rw [hp]
  simp

end LeanHEP.Topics.StrongCP.Extensions.T001_215

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_215
open MeasureTheory Set Filter
open scoped Topology

/-- Twice integrating the linear transport equation for the oscillatory weight. The
auxiliary functions need only satisfy the division identities near the saddle.
Away from it their defects remain in the exact residual. -/
theorem localized_transport_identity {L R : ℝ} {s ℓ o c : ℂ}
    {W p O H H₁ J J₁ : ℝ → ℂ}
    (hs : s ≠ 0) (hW : ∀ x, HasDerivAt W ((ℓ - p x / s) * W x) x)
    (hH : ∀ x, HasDerivAt H (H₁ x) x) (hJ : ∀ x, HasDerivAt J (J₁ x) x)
    (hcW : Continuous W) (hcp : Continuous p) (hcO : Continuous O)
    (hcH : Continuous H) (hcH₁ : Continuous H₁) (hcJ : Continuous J)
    (hcJ₁ : Continuous J₁)
    (hend : W R * (s * H R + s^2 * J R) = W L * (s * H L + s^2 * J L)) :
    (∫ x in L..R, W x * O x) - (o + s*c) * (∫ x in L..R, W x) =
    ∫ x in L..R, W x * ((O x - o - p x * H x) +
      s * (H₁ x + ℓ * H x - c - p x * J x) + s^2 * (J₁ x + ℓ * J x)) := by
  let D := fun x => (ℓ - p x / s) * W x * (s * H x + s^2 * J x) +
    W x * (s * H₁ x + s^2 * J₁ x)
  have hcD : Continuous D := by dsimp [D]; fun_prop
  have hD (x : ℝ) : HasDerivAt (fun y => W y * (s * H y + s^2 * J y)) (D x) x := by
    simpa only [D, Pi.mul_apply, Pi.add_apply] using!
      (hW x).mul (((hH x).const_mul s).add ((hJ x).const_mul (s^2)))
  have hz : (∫ x in L..R, D x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hD x) (hcD.intervalIntegrable L R), hend, sub_self]
  have hwO : Continuous (fun x => W x * O x) := hcW.mul hcO
  have hwc : Continuous (fun x => (o+s*c) * W x) := continuous_const.mul hcW
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (hwO.intervalIntegrable L R) (hwc.intervalIntegrable L R)]
  conv_lhs => rw [← add_zero (∫ x in L..R, _), ← hz]
  have hcDiff : Continuous (fun x => W x * O x - (o+s*c)*W x) := hwO.sub hwc
  rw [← intervalIntegral.integral_add
    (hcDiff.intervalIntegrable L R)
    (hcD.intervalIntegrable L R)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp [D]
  field_simp [hs]
  ring

/-- A pointwise cutoff estimate. On the local set the first two defects vanish;
elsewhere their weight has the uniform upper bound `tail`. -/
theorem localized_transport_bound {L R u tail K₀ K₁ K₂ : ℝ} (hLR : L ≤ R)
    (hu : 0 < u) (htail : 0 ≤ tail)
    {ℓ o c : ℂ} {W p O H H₁ J J₁ : ℝ → ℂ} {U : Set ℝ}
    (hW : ∀ x, HasDerivAt W ((ℓ - p x / (u : ℂ)) * W x) x)
    (hH : ∀ x, HasDerivAt H (H₁ x) x) (hJ : ∀ x, HasDerivAt J (J₁ x) x)
    (hcp : Continuous p) (hcO : Continuous O) (hcH₁ : Continuous H₁)
    (hcJ₁ : Continuous J₁)
    (hend : W R * ((u:ℂ) * H R + (u:ℂ)^2 * J R) =
      W L * ((u:ℂ) * H L + (u:ℂ)^2 * J L))
    (hnear : ∀ x ∈ U, O x - o - p x * H x = 0 ∧ H₁ x + ℓ * H x - c - p x * J x = 0)
    (hfar : ∀ x ∈ Ioc L R, x ∉ U → ‖W x‖ ≤ tail)
    (h₀ : ∀ x ∈ Ioc L R, ‖O x - o - p x * H x‖ ≤ K₀)
    (h₁ : ∀ x ∈ Ioc L R, ‖H₁ x + ℓ * H x - c - p x * J x‖ ≤ K₁)
    (h₂ : ∀ x ∈ Ioc L R, ‖J₁ x + ℓ * J x‖ ≤ K₂)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hden : (∫ x in L..R, W x) ≠ 0) :
    ‖(∫ x in L..R, W x * O x) / (∫ x in L..R, W x) - (o + (u:ℂ)*c)‖ ≤
      ((R-L) * tail * (K₀ + u*K₁) + u^2 * K₂ * (∫ x in L..R, ‖W x‖)) /
        ‖(∫ x in L..R, W x)‖ := by
  have hcW : Continuous W := continuous_iff_continuousAt.mpr fun x => (hW x).continuousAt
  have hcH : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have hcJ : Continuous J := continuous_iff_continuousAt.mpr fun x => (hJ x).continuousAt
  have hId := localized_transport_identity (o := o) (c := c)
    (Complex.ofReal_ne_zero.mpr hu.ne') hW hH hJ hcW hcp hcO hcH hcH₁ hcJ hcJ₁ hend
  rw [div_sub' hden, mul_comm (∫ x in L..R, W x), hId, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  let A := fun x => O x - o - p x * H x
  let B := fun x => H₁ x + ℓ * H x - c - p x * J x
  let C := fun x => J₁ x + ℓ * J x
  have hp (x : ℝ) (hx : x ∈ Ioc L R) :
      ‖W x * (A x + (u:ℂ)*B x + (u:ℂ)^2*C x)‖ ≤
        tail*(K₀+u*K₁) + (u^2*K₂)*‖W x‖ := by
    have hAB : ‖W x‖ * ‖A x + (u:ℂ)*B x‖ ≤ tail*(K₀+u*K₁) := by
      by_cases h : x ∈ U
      · obtain ⟨ha,hb⟩ := hnear x h
        simp only [A, B, ha, hb, mul_zero, add_zero, norm_zero]
        positivity
      · apply mul_le_mul (hfar x hx h) _ (norm_nonneg _) htail
        apply (norm_add_le _ _).trans
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
        exact add_le_add (h₀ x hx) (mul_le_mul_of_nonneg_left (h₁ x hx) hu.le)
    rw [norm_mul]
    calc
      _ ≤ ‖W x‖ * (‖A x + (u:ℂ)*B x‖ + ‖(u:ℂ)^2*C x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_add, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
        apply add_le_add hAB
        rw [mul_comm (u^2*K₂)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ x hx) (sq_nonneg u))
          (norm_nonneg _)
  have hcM : Continuous (fun x => tail*(K₀+u*K₁) + (u^2*K₂)*‖W x‖) := by fun_prop
  have he := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hLR
    (Filter.Eventually.of_forall hp)
    (hcM.intervalIntegrable L R)
  refine he.trans_eq ?_
  have hcT : Continuous (fun x => (u^2*K₂)*‖W x‖) := by fun_prop
  rw [intervalIntegral.integral_add (f := fun _ => tail*(K₀+u*K₁))
      (continuous_const.intervalIntegrable L R) (hcT.intervalIntegrable L R),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]
  ring

/-- A comparison arc gives a lower bound for the positive mass using only its length
and a pointwise lower bound for the absolute weight. -/
theorem mass_of_comparison_arc {L A B R m : ℝ} (hLA : L ≤ A) (hAB : A ≤ B)
    (hBR : B ≤ R) {W : ℝ → ℂ} (hW : Continuous W)
    (hmin : ∀ t ∈ Icc A B, m ≤ ‖W t‖) :
    (B-A)*m ≤ ∫ t in L..R, ‖W t‖ := by
  calc
    _ = ∫ _ in A..B, m := by simp [smul_eq_mul]
    _ ≤ ∫ t in A..B, ‖W t‖ := intervalIntegral.integral_mono_on hAB
      (continuous_const.intervalIntegrable _ _) (hW.norm.intervalIntegrable _ _) hmin
    _ ≤ _ := intervalIntegral.integral_mono_interval hLA hAB hBR
      (.of_forall fun _ => norm_nonneg _) (hW.norm.intervalIntegrable _ _)

/-- The oscillatory denominator is bounded from below by the positive mass,
up to the phase variation on the central arc and the weight outside it. -/
theorem localized_denominator_margin {L R ε tail : ℝ} (hLR : L ≤ R) (hε : 0 ≤ ε)
    (htail : 0 ≤ tail) {W : ℝ → ℂ} (hW : Continuous W) {z : ℂ} (hz : ‖z‖ = 1)
    {U : Set ℝ}
    (hlocal : ∀ x ∈ U, ‖W x - z * (‖W x‖ : ℂ)‖ ≤ ε*‖W x‖)
    (hfar : ∀ x ∈ Ioc L R, x ∉ U → ‖W x‖ ≤ tail) :
    (1-ε)*(∫ x in L..R, ‖W x‖) - 2*tail*(R-L) ≤ ‖∫ x in L..R, W x‖ := by
  let m := ∫ x in L..R, ‖W x‖
  have hm : 0 ≤ m := intervalIntegral.integral_nonneg hLR fun _ _ => norm_nonneg _
  have hc : Continuous (fun x => z * (‖W x‖ : ℂ)) := by fun_prop
  have hcmp : ∀ x ∈ Ioc L R, ‖W x - z * (‖W x‖ : ℂ)‖ ≤ ε*‖W x‖ + 2*tail := by
    intro x hx
    by_cases h : x ∈ U
    · exact (hlocal x h).trans (le_add_of_nonneg_right (by positivity))
    · have htri := norm_sub_le (W x) (z * (‖W x‖ : ℂ))
      rw [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at htri
      linarith [hfar x hx h, mul_nonneg hε (norm_nonneg (W x))]
  have hc' : Continuous (fun x => ε*‖W x‖) := by fun_prop
  have hc'' : Continuous (fun x => ε*‖W x‖ + 2*tail) := by fun_prop
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hLR
    (.of_forall hcmp) (hc''.intervalIntegrable L R)
  rw [intervalIntegral.integral_sub (hW.intervalIntegrable L R) (hc.intervalIntegrable L R),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_add (hc'.intervalIntegrable L R) (continuous_const.intervalIntegrable L R),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hb
  change ‖(∫ x in L..R, W x) - z*(m : ℂ)‖ ≤ ε*m + (R-L)*(2*tail) at hb
  have ht := norm_sub_norm_le (z*(m : ℂ)) (∫ x in L..R, W x)
  rw [norm_sub_rev, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg hm] at ht
  change (1-ε)*m - 2*tail*(R-L) ≤ _
  linarith

/-- A fixed positive energy gap dominates the inverse-square volume
on every positive volume, with an explicit constant. -/
theorem exp_gap_le_inverse_square {V a b : ℝ} (hV : 0 < V) (hab : a < b) :
    Real.exp (-V*b) ≤ Real.exp (-V*a) * ((2 / (b-a)^2) / V^2) := by
  have hg := sub_pos.mpr hab
  have hx := Real.pow_div_factorial_le_exp (V*(b-a)) (mul_nonneg hV.le hg.le) 2
  norm_num at hx
  have h := (Real.exp_pos (V*(b-a)))
  have he : Real.exp (-V*b) = Real.exp (-V*a) / Real.exp (V*(b-a)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [he, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [inv_le_iff_one_le_mul₀ h]
  field_simp [hV.ne', hg.ne']
  rw [mul_comm (b-a) V]
  nlinarith [hx]


/-- Division by the phase-sensitive denominator preserves the inverse-square
error when the absolute mass bounds both tail and denominator as indicated.
Here `u = 1/V`, `length` is the period and `M` is the positive mass. -/
theorem inverse_square_of_transport_estimate {u length tail κ K₀ K₁ K₂ M E : ℝ} {D : ℂ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hlength : 0 ≤ length) (hκ : 0 ≤ κ)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hM : 0 < M) (hmargin : M / 2 ≤ ‖D‖) (hgap : tail ≤ κ*u^2*M)
    (hE : E ≤ (length*tail*(K₀ + u*K₁) + u^2*K₂*M)/‖D‖) :
    D ≠ 0 ∧ E ≤ 2*(length*κ*(K₀+K₁)+K₂)*u^2 := by
  have hd : 0 < ‖D‖ := (half_pos hM).trans_le hmargin
  refine ⟨norm_pos_iff.mp hd, hE.trans ((div_le_iff₀ hd).mpr ?_)⟩
  have hk : K₀ + u*K₁ ≤ K₀ + K₁ := by nlinarith [mul_nonneg (sub_nonneg.mpr hu') hK₁]
  calc
    _ ≤ length*(κ*u^2*M)*(K₀+K₁) + u^2*K₂*M := by
      exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hgap hlength) hk
        (by positivity) (by positivity)) le_rfl
    _ = (length*κ*(K₀+K₁)+K₂)*u^2*M := by ring
    _ ≤ (length*κ*(K₀+K₁)+K₂)*u^2*(2*‖D‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- An energy gap and a positive-length comparison arc give the tail
hypothesis in the preceding bound, in the same normalization as the weight. -/
theorem tail_relative_to_mass {V a b width mass : ℝ} (hV : 0 < V) (hab : a < b)
    (hw : 0 < width) (hm : width*Real.exp (-V*a) ≤ mass) :
    Real.exp (-V*b) ≤ (2/(width*(b-a)^2))*(V⁻¹)^2*mass := by
  have hg := sub_pos.mpr hab
  calc
    _ ≤ _ := exp_gap_le_inverse_square hV hab
    _ = (2/(width*(b-a)^2))*(V⁻¹)^2*(width*Real.exp (-V*a)) := by
      field_simp [hw.ne', hg.ne', hV.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)


end LeanHEP.Topics.StrongCP.Extensions.T001_215

namespace LeanHEP.Topics.StrongCP.Extensions.T001_215

def finiteVolume_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_215.derivative_observable"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 92, lineEnd := 92 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_215

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_215
open Filter MeasureTheory Set
open scoped Topology ContDiff

/-- Integrating the first derivative over a unit segment gives the smooth
divided difference, including its value on the diagonal. -/
theorem smooth_divided_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b : ℝ → E} (hb : ContDiff ℝ ∞ b) (t : ℝ) :
    ∃ B : ℝ → E, ContDiff ℝ ∞ B ∧ B t = deriv b t ∧
      ∀ x, (x-t) • B x = b x - b t := by
  let B (x : ℝ) := ∫ s in (0:ℝ)..1, deriv b (t + s*(x-t))
  have hd := (contDiff_infty_iff_deriv.mp hb).2
  have hF : ContDiff ℝ ∞ (fun z : ℝ × ℝ => deriv b (t + z.2*(z.1-t))) :=
    hd.comp (by fun_prop)
  refine ⟨B, hF.parametric_intervalIntegral, ?_, ?_⟩
  · simp [B]
  intro x
  have hh (s : ℝ) : HasDerivAt (fun r : ℝ => b (t + r*(x-t)))
      ((x-t) • deriv b (t+s*(x-t))) s := by
    have hg : HasDerivAt (fun r : ℝ => t + r*(x-t)) (x-t) s := by
      simpa using (((hasDerivAt_id s).mul_const (x-t)).const_add t)
    exact ((contDiff_infty_iff_deriv.mp hb).1 _).hasDerivAt.scomp s hg
  have hc : Continuous (fun s : ℝ => (x-t) • deriv b (t+s*(x-t))) :=
    continuous_const.smul (hd.continuous.comp (by fun_prop))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hh s) (hc.intervalIntegrable 0 1)
  simpa [B, intervalIntegral.integral_smul] using he

/-- The centered observable b(x)−b(t) admits a smooth local quotient by a
function with a simple zero at t. The witness is supported near t. -/
theorem smooth_local_division {p : ℝ → ℝ} {b : ℝ → ℂ} {t : ℝ}
    (hp : ContDiff ℝ ∞ p) (hb : ContDiff ℝ ∞ b)
    (hz : p t = 0) (hn : deriv p t ≠ 0) (U : Set ℝ) (hU : U ∈ 𝓝 t) :
    ∃ H : ℝ → ℂ, ContDiff ℝ ∞ H ∧ tsupport H ⊆ U ∧
      ∀ᶠ x in 𝓝 t, b x - b t = (p x : ℂ) * H x := by
  obtain ⟨P, hP, hPt, hpEq⟩ := smooth_divided_difference hp t
  obtain ⟨B, hB, hBt, hbEq⟩ := smooth_divided_difference hb t
  have hne : ∀ᶠ x in 𝓝 t, P x ≠ 0 :=
    hP.continuous.continuousAt.eventually_ne (hPt ▸ hn)
  obtain ⟨r, hr, hball⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall t r ⊆
      {x | P x ≠ 0} ∩ U := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hne hU)
  let χ : ContDiffBump t := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hs : tsupport (χ : ℝ → ℝ) ⊆ {x | P x ≠ 0} ∩ U := by
    rw [χ.tsupport_eq]; exact hball
  let H := fun x => (χ x / P x) • B x
  have hsH : tsupport H ⊆ tsupport (χ : ℝ → ℝ) := by
    apply closure_mono
    intro x hx hχ
    apply hx
    simp [H, hχ]
  refine ⟨H, contDiff_iff_contDiffAt.mpr ?_, hsH.trans (hs.trans inter_subset_right), ?_⟩
  · intro x
    by_cases h : x ∈ tsupport (χ : ℝ → ℝ)
    · exact (χ.contDiffAt.div hP.contDiffAt (hs h).1).smul hB.contDiffAt
    · have hh := notMem_tsupport_iff_eventuallyEq.mp (fun hH => h (hsH hH))
      exact contDiffAt_const.congr_of_eventuallyEq hh
  filter_upwards [hne, χ.eventuallyEq_one] with x hx hχ
  have hp' : (x-t) * P x = p x := by simpa [hz, smul_eq_mul] using hpEq x
  rw [← hbEq x, ← hp']
  change _ = _ * ((χ x / P x) • B x)
  rw [show χ x = 1 from hχ, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp [hx]

/-- Both transport equations hold on a common neighborhood. Their witnesses
are globally smooth and have support in any prescribed neighborhood. -/
theorem smooth_transport_witnesses {f : ℝ → ℝ} {b : ℝ → ℂ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (hz : deriv f t = 0) (hn : deriv (deriv f) t ≠ 0) (ℓ : ℂ)
    (U : Set ℝ) (hU : U ∈ 𝓝 t) :
    ∃ H J : ℝ → ℂ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ J ∧ tsupport H ⊆ U ∧
      tsupport J ⊆ U ∧ ∀ᶠ x in 𝓝 t,
        (b x - b t = ((deriv f x : ℝ) : ℂ) * H x) ∧
        (deriv H x + ℓ * H x - (deriv H t + ℓ * H t) = ((deriv f x : ℝ) : ℂ) * J x) := by
  have hp := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨H, hH, hsH, h₁⟩ := smooth_local_division hp hb hz hn U hU
  have hdH := (contDiff_infty_iff_deriv.mp hH).2
  have hB : ContDiff ℝ ∞ (fun x => deriv H x + ℓ * H x) :=
    hdH.add (contDiff_const.mul hH)
  obtain ⟨J, hJ, hsJ, h₂⟩ := smooth_local_division hp hB hz hn U hU
  exact ⟨H, J, hH, hJ, hsH, hsJ, h₁.and h₂⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_215

namespace LeanHEP.Topics.StrongCP.Extensions.T001_215
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff


/-- On a nondegenerate interval continuity supplies a positive-width comparison
arc below any level strictly above the value at the selected point. -/
theorem exists_comparison_interval {f : ℝ → ℝ} (hf : Continuous f)
    {L R t a : ℝ} (hLR : L < R) (ht : t ∈ Icc L R) (ha : f t < a) :
    ∃ A B, L ≤ A ∧ A < B ∧ B ≤ R ∧ ∀ x ∈ Icc A B, f x ≤ a := by
  obtain ⟨d, hd, hc⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (Iio_mem_nhds ha))
  refine ⟨max L (t-d/2), min R (t+d/2), le_max_left _ _, ?_, min_le_left _ _, ?_⟩
  · rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hLR, by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith⟩⟩
  · intro x hx
    have hball : x ∈ Metric.ball t d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      obtain ⟨h₁,h₂⟩ := hx
      exact ⟨by linarith [le_trans (le_max_right L _) h₁],
        by linarith [le_trans h₂ (min_le_right R _)]⟩
    exact (hc hball).le

/-- A compact exterior containing only higher energies has a uniform strict gap. -/
theorem exists_exterior_level {f : ℝ → ℝ} (hf : Continuous f) {L R t : ℝ}
    {U : Set ℝ} (hU : IsOpen U)
    (hmin : ∀ x ∈ Icc L R, x ∉ U → f t < f x) :
    ∃ b, f t < b ∧ ∀ x ∈ Icc L R, x ∉ U → b ≤ f x := by
  by_cases he : (Icc L R \ U).Nonempty
  · obtain ⟨x, hx, hm⟩ := (isCompact_Icc.diff hU).exists_isMinOn he hf.continuousOn
    exact ⟨f x, hmin x hx.1 hx.2, fun y hy hu => hm ⟨hy,hu⟩⟩
  · exact ⟨f t + 1, by linarith, fun y hy hu => (he ⟨y,hy,hu⟩).elim⟩

/-- For any neighbourhood of the unique minimum, a comparison arc of positive
length lies at an energy strictly below every point in the exterior. -/
theorem exists_gap_and_comparison_arc {f : ℝ → ℝ} (hf : Continuous f) {L R t : ℝ}
    (hLR : L < R) (ht : t ∈ Icc L R)
    (hmin : ∀ x ∈ Icc L R, x ≠ t → f t < f x) {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    ∃ A B a b : ℝ, L ≤ A ∧ A < B ∧ B ≤ R ∧ a < b ∧
      (∀ x ∈ Icc A B, f x ≤ a) ∧ (∀ x ∈ Ioc L R, x ∉ U → b ≤ f x) := by
  obtain ⟨O,hOU,hO,htO⟩ := mem_nhds_iff.mp hU
  obtain ⟨b,hb,hfar⟩ := exists_exterior_level hf hO
    (fun x hx ho => hmin x hx (fun h => ho (h ▸ htO)))
  obtain ⟨a,hta,hab⟩ := exists_between hb
  obtain ⟨A,B,hLA,hAB,hBR,hlo⟩ := exists_comparison_interval hf hLR ht hta
  exact ⟨A,B,a,b,hLA,hAB,hBR,hab,hlo,fun x hx hu =>
    hfar x ⟨hx.1.le,hx.2⟩ (fun ho => hu (hOU ho))⟩


end
end LeanHEP.Topics.StrongCP.Extensions.T001_215

namespace LeanHEP.Topics.StrongCP.Extensions.T001_215
open Filter MeasureTheory Set
noncomputable section

theorem density_norm (V : ℝ) (k : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    ‖density V k f x‖ = Real.exp (-V*f x) := by
  simp [density, freq, Complex.norm_exp, Complex.add_re, Complex.mul_re, Complex.mul_im]

/-- At every volume satisfying the displayed threshold, the localized division
identities give a first-order expansion of the actual fixed-sector quotient.
The comparison interval supplies a strictly positive denominator margin. -/
theorem radRatio_localized_expansion (k : ℤ) {V A B a b K₀ K₁ K₂ : ℝ}
    (hV : 1 ≤ V) (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ 2*Real.pi) (hgap : a < b)
    {f p : ℝ → ℝ} {O H H₁ J J₁ : ℝ → ℂ} {o c z : ℂ} {U : Set ℝ}
    (hf : ∀ x, HasDerivAt f (p x) x) (hcp : Continuous p) (hcO : Continuous O)
    (hH : ∀ x, HasDerivAt H (H₁ x) x) (hJ : ∀ x, HasDerivAt J (J₁ x) x)
    (hcH₁ : Continuous H₁) (hcJ₁ : Continuous J₁)
    (pf : f (2*Real.pi) = f 0) (pH : H (2*Real.pi) = H 0) (pJ : J (2*Real.pi) = J 0)
    (harc : ∀ x ∈ Icc A B, f x ≤ a) (hfar : ∀ x ∈ Ioc 0 (2*Real.pi), x ∉ U → b ≤ f x)
    (hz : ‖z‖ = 1) (hphase : ∀ x ∈ U, ‖Complex.exp (freq k * (x : ℂ)) - z‖ ≤ 1/4)
    (hnear : ∀ x ∈ U, O x - o - (p x : ℂ)*H x = 0 ∧
        H₁ x + freq k * H x - c - (p x : ℂ)*J x = 0)
    (h₀ : ∀ x ∈ Ioc 0 (2*Real.pi), ‖O x - o - (p x : ℂ)*H x‖ ≤ K₀)
    (h₁ : ∀ x ∈ Ioc 0 (2*Real.pi), ‖H₁ x + freq k * H x - c - (p x : ℂ)*J x‖ ≤ K₁)
    (h₂ : ∀ x ∈ Ioc 0 (2*Real.pi), ‖J₁ x + freq k * J x‖ ≤ K₂)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hthreshold : 2*(2*Real.pi)*(2/((B-A)*(b-a)^2))*(V⁻¹)^2 ≤ 1/4) :
    radMoment V k f (fun _ => 1) ≠ 0 ∧
      ‖radRatio V k f O - (o + (V⁻¹ : ℝ) * c)‖ ≤
        2*((2*Real.pi)*(2/((B-A)*(b-a)^2))*(K₀+K₁)+K₂)*(V⁻¹)^2 := by
  let W := density V k f
  let M := ∫ x in (0:ℝ)..(2*Real.pi), ‖W x‖
  let D := ∫ x in (0:ℝ)..(2*Real.pi), W x
  let T := 2/((B-A)*(b-a)^2)
  have hVp : 0 < V := by linarith
  have hw : 0 < B-A := sub_pos.mpr hAB
  have hd : 0 < b-a := sub_pos.mpr hgap
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hpi : 0 ≤ 2*Real.pi := by positivity
  have cf := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have cw : Continuous W := density_continuous V k cf
  have hnorm (x : ℝ) : ‖W x‖ = Real.exp (-V*f x) := density_norm V k f x
  have hminor (x : ℝ) (hx : x ∈ Icc A B) : Real.exp (-V*a) ≤ ‖W x‖ := by
    rw [hnorm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (harc x hx) (neg_nonpos.mpr hVp.le))
  have hm := mass_of_comparison_arc hA hAB.le hB cw hminor
  change (B-A)*Real.exp (-V*a) ≤ M at hm
  have hmpos : 0 < M := (mul_pos hw (Real.exp_pos _)).trans_le hm
  have htail : Real.exp (-V*b) ≤ T*(V⁻¹)^2*M := tail_relative_to_mass hVp hgap hw hm
  have houtside (x) (hx : x ∈ Ioc 0 (2*Real.pi)) (h : x ∉ U) :
      ‖W x‖ ≤ Real.exp (-V*b) := by
    rw [hnorm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hfar x hx h) (neg_nonpos.mpr hVp.le))
  have hcomp (x) (hx : x ∈ U) :
      ‖W x - z * (‖W x‖ : ℂ)‖ ≤ (1/4)*‖W x‖ := by
    have he : W x = (Real.exp (-V*f x) : ℂ) * Complex.exp (freq k * (x : ℂ)) := by
      dsimp [W, density]
      rw [Complex.exp_add, Complex.ofReal_exp]
      push_cast
      rfl
    rw [hnorm, he, mul_comm z, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (1/4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hphase x hx) (Real.exp_pos _).le
  have hmarg := localized_denominator_margin hpi (by norm_num : (0:ℝ) ≤ 1/4)
    (Real.exp_pos _).le cw hz hcomp houtside
  change (1-1/4)*M - 2*Real.exp (-V*b)*(2*Real.pi-0) ≤ ‖D‖ at hmarg
  have hsmall : 2*Real.exp (-V*b)*(2*Real.pi) ≤ M/4 := calc
    _ ≤ 2*(T*(V⁻¹)^2*M)*(2*Real.pi) := by gcongr
    _ = (2*(2*Real.pi)*T*(V⁻¹)^2)*M := by ring
    _ ≤ _ := by convert mul_le_mul_of_nonneg_right hthreshold hmpos.le using 1; ring
  have hmD : M / 2 ≤ ‖D‖ := by linarith
  have hD : D ≠ 0 := norm_pos_iff.mp ((half_pos hmpos).trans_le hmD)
  have hW (x) : HasDerivAt W ((freq k - (p x : ℂ) / ((V⁻¹:ℝ):ℂ)) * W x) x := by
    convert density_deriv V k (hf x) using 1
    dsimp [W]
    push_cast
    simp only [div_eq_mul_inv, inv_inv]
    ring
  have hend : W (2*Real.pi) = W 0 := density_end V k pf
  have herr := localized_transport_bound hpi (inv_pos.mpr hVp) (Real.exp_pos _).le
    hW hH hJ (Complex.continuous_ofReal.comp hcp) hcO hcH₁ hcJ₁ (by rw [hend,pH,pJ])
    hnear houtside h₀ h₁ h₂ hK₀ hK₁ hD
  simp only [sub_zero] at herr
  have hres := inverse_square_of_transport_estimate (inv_nonneg.mpr hVp.le)
    ((inv_le_one₀ hVp).mpr hV) hpi hT hK₀ hK₁ hK₂ hmpos hmD htail herr
  simpa only [radRatio, radMoment, mul_one, W, D, M, T] using hres

end
end LeanHEP.Topics.StrongCP.Extensions.T001_215

namespace LeanHEP.Topics.StrongCP.Extensions.T001_215
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- Compactness bounds the auxiliary amplitudes uniformly in volume. For every fixed
charge the threshold follows from the decay of the inverse-square volume. -/
theorem eventually_radRatio_localized_expansion (k : ℤ) {A B a b : ℝ}
    (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ 2*Real.pi) (hgap : a < b)
    {f p : ℝ → ℝ} {O H H₁ J J₁ : ℝ → ℂ} {o c z : ℂ} {U : Set ℝ}
    (hf : ∀ x, HasDerivAt f (p x) x) (hcp : Continuous p) (hcO : Continuous O)
    (hH : ∀ x, HasDerivAt H (H₁ x) x) (hJ : ∀ x, HasDerivAt J (J₁ x) x)
    (hcH₁ : Continuous H₁) (hcJ₁ : Continuous J₁)
    (pf : f (2*Real.pi) = f 0) (pH : H (2*Real.pi) = H 0) (pJ : J (2*Real.pi) = J 0)
    (harc : ∀ x ∈ Icc A B, f x ≤ a) (hfar : ∀ x ∈ Ioc 0 (2*Real.pi), x ∉ U → b ≤ f x)
    (hz : ‖z‖ = 1) (hphase : ∀ x ∈ U, ‖Complex.exp (freq k * (x : ℂ)) - z‖ ≤ 1/4)
    (hnear : ∀ x ∈ U, O x - o - (p x : ℂ)*H x = 0 ∧
        H₁ x + freq k * H x - c - (p x : ℂ)*J x = 0)
    : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ V : ℝ in atTop,
        radMoment V k f (fun _ => 1) ≠ 0 ∧
        ‖radRatio V k f O - (o + (V⁻¹ : ℝ)*c)‖ ≤ C*(V⁻¹)^2 := by
  let L := 2*Real.pi
  let T := 2/((B-A)*(b-a)^2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hw : 0 < B-A := sub_pos.mpr hAB
  have hd : 0 < b-a := sub_pos.mpr hgap
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have cH := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
  have cJ := continuous_iff_continuousAt.mpr fun x => (hJ x).continuousAt
  have bound (g : ℝ → ℂ) (cg : Continuous g) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ioc 0 L, ‖g x‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := L)).exists_bound_of_continuousOn cg.continuousOn
    refine ⟨M, (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, hL⟩),
      fun x hx => hM x ⟨hx.1.le, hx.2⟩⟩
  obtain ⟨K₀,hK₀,h₀⟩ := bound (fun x => O x - o - (p x : ℂ)*H x) (by fun_prop)
  obtain ⟨K₁,hK₁,h₁⟩ := bound (fun x => H₁ x + freq k * H x - c - (p x : ℂ)*J x) (by fun_prop)
  obtain ⟨K₂,hK₂,h₂⟩ := bound (fun x => J₁ x + freq k * J x) (by fun_prop)
  refine ⟨2*(L*T*(K₀+K₁)+K₂), by positivity, ?_⟩
  have hlim : Tendsto (fun V : ℝ => (2*L*T)*(V⁻¹)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul (2*L*T)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    hlim.eventually_lt_const (show (0:ℝ) < 1/4 by norm_num)] with V hV hth
  exact radRatio_localized_expansion k hV hA hAB hB hgap hf hcp hcO hH hJ hcH₁ hcJ₁
    pf pH pJ harc hfar hz hphase hnear h₀ h₁ h₂ hK₀ hK₁ hK₂ hth.le

end
end LeanHEP.Topics.StrongCP.Extensions.T001_215

namespace LeanHEP.Topics.StrongCP.Extensions.T001_215
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

/-- At an interior nondegenerate minimum, the two cutoff witnesses vanish
at both endpoints and their transport coefficient is determined by the jets. -/
theorem interior_transport_witnesses {f : ℝ → ℝ} {b : ℝ → ℂ} {t : ℝ} (k : ℤ)
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b) (ht : t ∈ Ioo 0 (2*Real.pi))
    (hz : deriv f t = 0) (ha : 0 < deriv (deriv f) t) :
    ∃ H J : ℝ → ℂ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ J ∧
      tsupport H ⊆ Ioo 0 (2*Real.pi) ∧ tsupport J ⊆ Ioo 0 (2*Real.pi) ∧
      ∀ᶠ x in 𝓝 t, (b x - b t = ((deriv f x : ℝ):ℂ) * H x) ∧
        deriv H x + freq k * H x -
          firstCoefficient (deriv (deriv f) t) (deriv (deriv (deriv f)) t)
            (deriv b t) (deriv (deriv b) t) k = ((deriv f x : ℝ):ℂ) * J x := by
  obtain ⟨H, J, hH, hJ, hsH, hsJ, he⟩ :=
    smooth_transport_witnesses hf hb hz ha.ne' (freq k) _ (isOpen_Ioo.mem_nhds ht)
  have hp := (contDiff_infty_iff_deriv.mp hf).2
  have hpp := (contDiff_infty_iff_deriv.mp hp).2
  have dH := (contDiff_infty_iff_deriv.mp hH).2
  have heq : b =ᶠ[𝓝 t] fun x => b t + ((deriv f x : ℝ):ℂ) * H x := by
    filter_upwards [he] with x hx
    linear_combination hx.1
  have hvalue := local_jet_coefficient ha k (b t) b
    (fun x => ((deriv f x : ℝ):ℂ)) (fun x => ((deriv (deriv f) x : ℝ):ℂ))
    H (deriv H) (deriv (deriv H) t)
    (fun x => ((contDiff_infty_iff_deriv.mp hp).1 x).hasDerivAt.ofReal_comp)
    (((contDiff_infty_iff_deriv.mp hpp).1 t).hasDerivAt.ofReal_comp)
    (fun x => ((contDiff_infty_iff_deriv.mp hH).1 x).hasDerivAt)
    (((contDiff_infty_iff_deriv.mp dH).1 t).hasDerivAt) (by simp [hz]) rfl heq
  exact ⟨H, J, hH, hJ, hsH, hsJ, hvalue ▸ he⟩

/-- Translating the potential and the observable multiplies both moments by
the inverse Fourier phase of the translation. -/
theorem radMoment_translate (V : ℝ) (k : ℤ) (a : ℝ) {f : ℝ → ℝ} {b : ℝ → ℂ}
    (hf : Function.Periodic f (2*Real.pi)) (hb : Function.Periodic b (2*Real.pi)) :
    radMoment V k (fun x => f (x+a)) (fun x => b (x+a)) =
      Complex.exp (-(freq k * (a:ℂ))) * radMoment V k f b := by
  let g := fun x => density V k f x * b x
  have hc : Complex.exp (freq k * ((2*Real.pi : ℝ):ℂ)) = 1 := by
    have e : freq k * ((2*Real.pi : ℝ):ℂ) = ((-k : ℤ):ℂ)*(2*Real.pi*Complex.I) := by
      unfold freq
      push_cast
      ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I]
  have hg : Function.Periodic g (2*Real.pi) := by
    intro x
    simp only [g, density, hf x, hb x, Complex.ofReal_add, mul_add, ← add_assoc,
      Complex.exp_add _ (freq k * ((2*Real.pi : ℝ):ℂ)), hc, mul_one]
  have ht (x : ℝ) : density V k (fun y => f (y+a)) x * b (x+a) =
      Complex.exp (-(freq k * (a:ℂ))) * g (x+a) := by
    unfold g density
    rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
    congr 2
    ring
  unfold radMoment
  simp_rw [ht, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]
  rw [zero_add, add_comm (2*Real.pi) a, hg.intervalIntegral_add_eq a 0, zero_add]

/-- Translating the angular origin preserves the quotient. If the denominator
vanishes, both quotients take the totalized value zero. -/
theorem radRatio_translate (V : ℝ) (k : ℤ) (a : ℝ) {f : ℝ → ℝ} {b : ℝ → ℂ}
    (hf : Function.Periodic f (2*Real.pi)) (hb : Function.Periodic b (2*Real.pi)) :
    radRatio V k (fun x => f (x+a)) (fun x => b (x+a)) = radRatio V k f b := by
  unfold radRatio
  rw [radMoment_translate V k a hf hb, radMoment_translate (b := fun _ => 1) V k a hf
    (fun _ => rfl), mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- A fixed interior minimizing point with positive curvature yields an eventually
nonzero Fourier coefficient and a uniform inverse-square bound at each fixed charge. -/
theorem interior_first_correction (k : ℤ) {f : ℝ → ℝ} {O : ℝ → ℂ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (hO : ContDiff ℝ ∞ O) (ht : t ∈ Ioo 0 (2*Real.pi))
    (hmin : ∀ x ∈ Icc 0 (2*Real.pi), x ≠ t → f t < f x)
    (hcurv : 0 < deriv (deriv f) t) (pf : f (2*Real.pi) = f 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ V : ℝ in atTop, radMoment V k f (fun _ => 1) ≠ 0 ∧
      ‖radRatio V k f O - (O t + (V⁻¹ : ℝ) * firstCoefficient (deriv (deriv f) t)
        (deriv (deriv (deriv f)) t) (deriv O t) (deriv (deriv O) t) k)‖ ≤ C*(V⁻¹)^2 := by
  let c := firstCoefficient (deriv (deriv f) t) (deriv (deriv (deriv f)) t) (deriv O t) (deriv (deriv O) t) k
  have hm : IsMinOn f (Icc 0 (2*Real.pi)) t := by
    intro x hx
    by_cases h : x = t
    · simp [h]
    · exact (hmin x hx h).le
  have hcrit := (hm.isLocalMin (Icc_mem_nhds ht.1 ht.2)).deriv_eq_zero
  obtain ⟨H,J,hH,hJ,sH,sJ,he⟩ := interior_transport_witnesses k hf hO ht hcrit hcurv
  let phase (x : ℝ) := Complex.exp (freq k * (x : ℂ))
  have cp : Continuous phase := by unfold phase; fun_prop
  have hph : ∀ᶠ x in 𝓝 t, ‖phase x - phase t‖ ≤ 1/4 := by
    have hh : Tendsto (fun x => ‖phase x - phase t‖) (𝓝 t) (𝓝 0) := by
      simpa using ((cp.continuousAt (x := t)).tendsto.sub_const (phase t)).norm
    exact (hh.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))).mono fun _ h => le_of_lt h
  let U := {x : ℝ | (O x - O t = ((deriv f x : ℝ) : ℂ)*H x ∧
        deriv H x + freq k * H x - c = ((deriv f x : ℝ) : ℂ)*J x) ∧ ‖phase x - phase t‖ ≤ 1/4}
  have hU : U ∈ 𝓝 t := he.and hph
  obtain ⟨A,B,a,b,hA,hAB,hB,hgap,harc,hfar⟩ :=
    exists_gap_and_comparison_arc hf.continuous (by positivity : 0 < 2*Real.pi)
      ⟨ht.1.le,ht.2.le⟩ hmin hU
  have ends {g : ℝ → ℂ} (hs : tsupport g ⊆ Ioo 0 (2*Real.pi)) : g (2*Real.pi) = g 0 := by
    have hR : 2*Real.pi ∉ tsupport g := fun h => (lt_irrefl _ (hs h).2)
    have hL : (0:ℝ) ∉ tsupport g := fun h => (lt_irrefl _ (hs h).1)
    rw [image_eq_zero_of_notMem_tsupport hR, image_eq_zero_of_notMem_tsupport hL]
  have hz : ‖phase t‖ = 1 := by simp [phase, freq, Complex.norm_exp, Complex.mul_re]
  apply eventually_radRatio_localized_expansion k hA hAB hB hgap
    (fun x => ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt)
    (contDiff_infty_iff_deriv.mp hf).2.continuous hO.continuous
    (fun x => ((contDiff_infty_iff_deriv.mp hH).1 x).hasDerivAt)
    (fun x => ((contDiff_infty_iff_deriv.mp hJ).1 x).hasDerivAt)
    (contDiff_infty_iff_deriv.mp hH).2.continuous (contDiff_infty_iff_deriv.mp hJ).2.continuous
    pf (ends sH) (ends sJ) harc hfar hz (fun _ hx => hx.2)
  intro x hx
  exact ⟨sub_eq_zero.mpr hx.1.1, sub_eq_zero.mpr hx.1.2⟩


end
end LeanHEP.Topics.StrongCP.Extensions.T001_215

namespace LeanHEP.Topics.StrongCP.Extensions.T001_215
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

set_option maxHeartbeats 600000 in
/-- For a smooth periodic scalar potential with a unique nondegenerate
minimum modulo the period, every fixed Fourier charge has the stated first
correction with an inverse-square error in the positive-volume limit. -/
theorem periodic_first_correction (k : ℤ) {f : ℝ → ℝ} {O : ℝ → ℂ} {t : ℝ}
    (hf : ContDiff ℝ ∞ f) (hO : ContDiff ℝ ∞ O)
    (pf : Function.Periodic f (2*Real.pi)) (pO : Function.Periodic O (2*Real.pi))
    (hmin : ∀ x : ℝ, (∀ j : ℤ, x ≠ t + (j:ℝ)*(2*Real.pi)) → f t < f x)
    (hcurv : 0 < deriv (deriv f) t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ V : ℝ in atTop, radMoment V k f (fun _ => 1) ≠ 0 ∧
      ‖radRatio V k f O - (O t + (V⁻¹ : ℝ) *
        firstCoefficient (deriv (deriv f) t) (deriv (deriv (deriv f)) t)
        (deriv O t) (deriv (deriv O) t) k)‖ ≤ C*(V⁻¹)^2 := by
  let a := t - Real.pi
  have ha : Real.pi + a = t := by dsimp [a]; ring
  have hh : Real.pi ∈ Ioo 0 (2*Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hm : ∀ x ∈ Icc 0 (2*Real.pi), x ≠ Real.pi → f (Real.pi+a) < f (x+a) := by
    intro x hx hne
    rw [ha]
    apply hmin
    intro j he
    dsimp [a] at he
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · have hJ : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      linarith [hx.1, mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ 2*Real.pi), Real.pi_pos]
    · apply hne
      push_cast at he
      linarith
    · have hJ : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      linarith [hx.2, mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ 2*Real.pi), Real.pi_pos]
  have dshift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
      deriv (fun x => g (x+a)) = fun x => deriv g (x+a) :=
    funext (deriv_comp_add_const g a)
  have hc : 0 < deriv (deriv (fun x => f (x+a))) Real.pi := by
    simpa only [dshift f, dshift (deriv f), ha] using hcurv
  have hp : f (2*Real.pi+a) = f (0+a) := by simpa only [zero_add, add_comm (2*Real.pi) a] using pf a
  have htrans : ContDiff ℝ ∞ (fun x : ℝ => x+a) := contDiff_id.add contDiff_const
  obtain ⟨C, hC, hev⟩ := interior_first_correction k
    (f := fun x => f (x+a)) (O := fun x => O (x+a)) (hf.comp htrans)
    (hO.comp htrans) hh hm hc hp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with V hV
  have hd := radMoment_translate (b := fun _ => 1) V k a pf (fun _ => rfl)
  have hn : radMoment V k f (fun _ => 1) ≠ 0 := by
    intro hz
    exact hV.1 (by simpa only [hz, mul_zero] using hd)
  refine ⟨hn, ?_⟩
  simpa only [radRatio_translate V k a pf pO, dshift f, dshift (deriv f),
    dshift (deriv (deriv f)), dshift O, dshift (deriv O), ha] using hV.2

end
end LeanHEP.Topics.StrongCP.Extensions.T001_215

namespace LeanHEP.Topics.StrongCP.Extensions.T001_215

def firstCorrection_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_215.periodic_first_correction"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 92, lineEnd := 92 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_215
