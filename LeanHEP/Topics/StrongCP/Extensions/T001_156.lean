import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_149
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Homotopy.Lifting

/-!
# Automatic slope domination and reconstruction (T001-156)

Ai:2020ptm (2001.07152v5), CPlimits.tex L1805–1854, EQ-10 and EQ-11.
The weights obey the discrete convolution law on the closed half-line.
For unit initial data with absolutely summable slices and absolutely
summable coordinate derivatives at zero, Fourier positivity gives
nonvanishing. Roots of every order give a periodic logarithm. Its scalar
ambiguity near zero is fixed by the central coefficient. The resulting
exponential in the uniform norm gives the Taylor series and an explicit
summable bound for all slopes on each bounded interval.

For the converse, telescoping controls the slopes at two different
scales. Thus the total slope bound implies derivative existence. Shifting
the initial slice gives the equivalence even without normalization.
The real and complex specializations concern reduced coefficients. The
convolution law, phase assumptions and a nonzero normalization in the
physical application still require separate justification.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_156
open Filter Topology Set MeasureTheory Real
open SmallVolume SmallVolumeConverse GenFun AnalyticInsertion T001_149
open scoped ComplexConjugate ContDiff
noncomputable section

local notation "τ" => (2 * Real.pi)
local notation "X" => (AddCircle τ)
local notation "D" => C(X, ℂ)
local instance : Fact (0 < τ) := ⟨by positivity⟩

local notation "μ₀" => (@AddCircle.haarAddCircle τ _)

/-- Normalized integration on the circle. -/
def avg : D →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f : D => ∫ x, f x ∂μ₀
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f } 1 (by
        intro f
        simpa using norm_integral_le_of_norm_le_const
          (μ := μ₀) (f := ⇑f) (Filter.Eventually.of_forall f.norm_coe_le_norm))

def cf (n : ℤ) : D →L[ℂ] ℂ := avg.comp (ContinuousLinearMap.mul ℂ _ (fourier (-n)))

lemma cf_eq (n : ℤ) (f : D) : cf n f = fourierCoeff f n := rfl

lemma avg_re (f : D) : (avg f).re = ∫ z, (f z).re ∂μ₀ := by
  exact (integral_re (𝕜 := ℂ) (f := ⇑f)
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

lemma test_nonneg (f w : D) (hf : ∀ z, 0 ≤ (f z).re) :
    0 ≤ (avg (star w * w * f)).re := by
  rw [avg_re]
  refine integral_nonneg fun z => ?_
  change 0 ≤ (conj (w z) * w z * f z).re
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (sq_nonneg _) (hf z)

/-- Transfer pointwise positivity of real parts through convergence of each
Fourier coefficient. No uniform bound on the imaginary parts is needed. -/
theorem positive_limit {u : ℕ → D} {v : D}
    (hu : ∀ m z, 0 ≤ (u m z).re)
    (h : ∀ n, Tendsto (fun m => cf n (u m)) atTop (𝓝 (cf n v))) (z : X) :
    0 ≤ (v z).re := by
  have ht (w : D) (hw : w ∈ Submodule.span ℂ (range (@fourier τ))) :
      Tendsto (fun m => avg (w * u m)) atTop (𝓝 (avg (w * v))) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      have hh := h (-j)
      unfold cf at hh
      simpa only [neg_neg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] using hh
    | zero => simp
    | add f g _ _ hf hg =>
      simpa only [add_mul, map_add] using hf.add hg
    | smul a f _ hf =>
      simpa only [smul_mul_assoc, map_smul] using hf.const_smul a
  have good (w : D) : 0 ≤ (avg (star w * w * v)).re := by
    have c : Continuous (fun w : D => (avg (star w * w * v)).re) :=
      Complex.continuous_re.comp (avg.continuous.comp
        ((continuous_id.star.mul continuous_id).mul continuous_const))
    have H : IsClosed {w : D | 0 ≤ (avg (star w * w * v)).re} :=
      isClosed_le continuous_const c
    have hmem : w ∈ closure (↑(fourierSubalgebra (T := τ)) : Set D) := by
      change w ∈ (fourierSubalgebra (T := τ)).topologicalClosure
      rw [fourierSubalgebra_closure_eq_top]
      exact trivial
    refine closure_minimal ?_ H hmem
    intro w hw
    have hw' : star w * w ∈ Submodule.span ℂ (range (@fourier τ)) := by
      rw [← fourierSubalgebra_coe]
      exact fourierSubalgebra.mul_mem ((@fourierSubalgebra τ).star_mem' hw) hw
    exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (ht _ hw'))
      (Eventually.of_forall fun m => test_nonneg _ _ (hu m))
  by_contra! hz
  let w : D := ⟨fun y => (max (-(v y).re) 0 : ℝ),
    Complex.continuous_ofReal.comp (((Complex.continuous_re.comp v.continuous).neg).max continuous_const)⟩
  let b := star w * w * v
  have eq (y : X) : -(b y).re = (max (-(v y).re) 0)^3 := by
    change -(conj (w y) * w y * v y).re = _
    rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp only [w, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rcases le_total (-(v y).re) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  have hc : Continuous (fun y => -(b y).re) := (Complex.continuous_re.comp b.continuous).neg
  have p : 0 < ∫ y, -(b y).re ∂μ₀ := by
    refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      (fun y => ?_) (x := z) ?_
    · change 0 ≤ -(b y).re
      rw [eq]; exact pow_nonneg (le_max_right _ _) _
    · rw [eq]; exact (pow_pos (lt_max_of_lt_left (neg_pos.mpr hz)) _).ne'
  rw [integral_neg, ← avg_re] at p
  exact (not_lt_of_ge (good w)) (neg_pos.mp p)

/-- Fourier transform in the uniform norm. -/
def ft (a : ℤ → ℂ) : D := ∑' j, a j • fourier j

lemma ft_sum {a : ℤ → ℂ} (ha : Summable fun j => ‖a j‖) :
    HasSum (fun j => a j • fourier j) (ft a) :=
  (Summable.of_norm (by simpa only [norm_smul, fourier_norm, mul_one] using ha)).hasSum

lemma ft_eval {a : ℤ → ℂ} (ha : Summable fun j => ‖a j‖) (x : ℝ) :
    ft a (x : X) = seriesC a x := by
  refine ((ContinuousMap.evalCLM ℂ (x : X)).hasSum (ft_sum ha)).tsum_eq.symm.trans ?_
  refine tsum_congr fun j => ?_
  change a j * fourier j (x : X) = _
  rw [fourier_coe_apply]
  push_cast
  congr 2
  field_simp

lemma cf_ft {a : ℤ → ℂ} (ha : Summable fun j => ‖a j‖) (n : ℤ) :
    cf n (ft a) = a n := by
  rw [cf_eq]
  refine congrFun (fourierCoeff_eq_of_hasSum ?_) n
  intro z
  have h := (ContinuousMap.evalCLM ℂ z).hasSum (ft_sum ha)
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_comm] using h

lemma cf_injective {f g : D} (h : ∀ n : ℤ, cf n f = cf n g) : f = g := by
  have hz : fourierCoeff (⇑(f-g)) = 0 := by
    funext j
    rw [← cf_eq, map_sub, h, sub_self, Pi.zero_apply]
  have hs := hasSum_fourier_series_of_summable (f := f-g) (by rw [hz]; exact summable_zero)
  rw [hz] at hs
  simpa using sub_eq_zero.mp (hs.unique (by simp))

variable {g : ℤ → ℝ → ℂ} {a : ℤ → ℂ}

def slice (g : ℤ → ℝ → ℂ) (t : ℝ) : D := ft fun n => g n t

def Slices (g : ℤ → ℝ → ℂ) : Prop := ∀ t, 0 ≤ t → Summable fun j => ‖g j t‖

def UnitStart (g : ℤ → ℝ → ℂ) : Prop := ∀ j, g j 0 = if j = 0 then 1 else 0

def Initial (g : ℤ → ℝ → ℂ) (a : ℤ → ℂ) : Prop :=
  ∀ j, HasDerivWithinAt (g j) (a j) (Ici 0) 0

lemma cf_slice (hs : Slices g) {t : ℝ} (ht : 0 ≤ t) (n : ℤ) :
    cf n (slice g t) = g n t := cf_ft (hs t ht) n

lemma slice_zero (h0 : UnitStart g) : slice g 0 = 1 := by
  unfold slice ft
  simp [show ∀ j, g j 0 = _ from h0, ite_smul, show (fourier 0 : D) = 1 by
    ext1; exact fourier_zero]

lemma slice_add (hc : SubvolumeConvolution g) (hs : Slices g) {t s : ℝ}
    (ht : 0 ≤ t) (hs' : 0 ≤ s) : slice g (t+s) = slice g t * slice g s := by
  ext1 z
  induction z using QuotientAddGroup.induction_on with
  | _ x =>
    change ft _ (x : X) = ft _ (x : X) * ft _ (x : X)
    rw [ft_eval (hs _ (add_nonneg ht hs')), ft_eval (hs _ ht), ft_eval (hs _ hs')]
    exact genFunC_add g hc hs x ht hs'

lemma slice_pow (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : slice g (m * t) = slice g t ^ m := by
  induction m with
  | zero => simpa using slice_zero h0
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, slice_add hc hs (by positivity) ht, ih, pow_succ]

def step (t : ℝ) (n : ℕ) : ℝ := t / (n+1 : ℝ)

lemma step_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < step t n := by unfold step; positivity

lemma step_lim {t : ℝ} (ht : 0 < t) : Tendsto (step t) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (step_pos ht)⟩
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ n + 1 by linarith) tendsto_natCast_atTop_atTop)

lemma roots (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    {t : ℝ} (ht : 0 < t) (n : ℕ) : slice g (step t n) ^ (n+1) = slice g t := by
  rw [← slice_pow hc hs h0 (step_pos ht n).le, step, Nat.cast_add, Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)]

lemma cf_smul (j : ℤ) (t : ℝ) (f : D) : cf j (t • f) = t • cf j f :=
  ((cf j).restrictScalars ℝ).map_smul t f

lemma real_re (t : ℝ) (z : ℂ) : (t • z).re = t * z.re := Complex.smul_re _ _

lemma cf_slope (hs : Slices g) (hi : Initial g a) (j : ℤ) :
    Tendsto (fun h => cf j (slope (slice g) 0 h)) (𝓝[>] 0) (𝓝 (a j)) := by
  have H := (hasDerivWithinAt_iff_tendsto_slope.mp (hi j)).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from
      fun y h => ⟨(show 0 < y from h).le, (show 0 < y from h).ne'⟩))
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [slope_def_module, slope_def_module, cf_smul, map_sub,
    cf_slice hs (show 0 ≤ h from (show 0 < h from hh).le), cf_slice hs le_rfl]

/-- At positive times the affine tangent of the real part bounds the modulus
from below. We use Bernoulli on roots and pass through finite Fourier tests. -/
theorem tangent_bound (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    (hi : Initial g a) (ha : Summable fun j => ‖a j‖) {t : ℝ} (ht : 0 < t) (z : X) :
    1 + t * (ft a z).re ≤ ‖slice g t z‖ := by
  let b : D := ⟨fun y => (‖slice g t y‖ : ℂ),
    Complex.continuous_ofReal.comp (slice g t).continuous.norm⟩
  let u := fun n => b - 1 - t • slope (slice g) 0 (step t n)
  have h (n : ℕ) (y : X) : 0 ≤ (u n y).re := by
    let v := slice g (step t n) y
    have e : ‖slice g t y‖ = ‖v‖ ^ (n+1) := by
      conv_lhs => rw [← roots hc hs h0 ht n]
      rw [ContinuousMap.pow_apply, norm_pow]
    have hn : 1 + ((n : ℝ)+1) * (v.re-1) ≤ ‖v‖^(n+1) := by
      have hh := one_add_mul_le_pow (show -2 ≤ ‖v‖ - 1 by linarith [norm_nonneg v]) (n+1)
      rw [Nat.cast_succ, add_sub_cancel] at hh
      refine le_trans ?_ hh
      gcongr; exact Complex.re_le_norm _
    have ht' : t * (step t n)⁻¹ = (n : ℝ) + 1 := by unfold step; field_simp
    unfold u
    rw [slope_def_module, sub_zero, smul_smul, ht', slice_zero h0]
    change 0 ≤ ((‖slice g t y‖ : ℂ) - 1 - ((n : ℝ)+1) • (v - 1)).re
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, real_re, e]
    linarith
  have hh : ∀ j, Tendsto (fun n => cf j (u n)) atTop (𝓝 (cf j (b - 1 - t • ft a))) := by
    intro j
    simp only [u, map_sub, cf_smul, cf_ft ha]
    exact tendsto_const_nhds.sub (((cf_slope hs hi j).comp (step_lim ht)).const_smul _)
  have hl := positive_limit h hh z
  change 0 ≤ ((‖slice g t z‖ : ℂ) - 1 - t • ft a z).re at hl
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, real_re] at hl
  linarith

theorem nowhere_zero (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    (hi : Initial g a) (ha : Summable fun j => ‖a j‖) {t : ℝ} (ht : 0 < t) (z : X) :
    slice g t z ≠ 0 := by
  have hh : Tendsto (fun n => 1 + step t n * (ft a z).re) atTop (𝓝 1) := by
    simpa using (((step_lim ht).mono_right nhdsWithin_le_nhds).mul_const (ft a z).re).const_add 1
  obtain ⟨n, hn⟩ := (hh.eventually_const_lt (by norm_num : (0 : ℝ) < 1)).exists
  have hpos := hn.trans_le (tangent_bound hc hs h0 hi ha (step_pos ht n) z)
  rw [← roots hc hs h0 ht n, ContinuousMap.pow_apply]
  exact pow_ne_zero _ (norm_pos_iff.mp hpos)

lemma root_ratio {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
    {u v : Y → ℂ} (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ y, u y ≠ 0) (hv' : ∀ y, v y ≠ 0)
    (n : ℕ) (he : ∀ y, u y ^ (n+1) = v y ^ (n+1)) (x y : Y) :
    u x / v x = u y / v y := by
  let r : Y → {z : ℂ // z ≠ 0} := fun a => ⟨_, div_ne_zero (hu' a) (hv' a)⟩
  have hr : Continuous r := (hu.div hv hv').subtype_mk _
  apply congrArg Subtype.val
    ((isCoveringMap_npow (n+1) (by exact_mod_cast Nat.succ_ne_zero n : ((n+1 : ℕ) : ℂ) ≠ 0)).const_of_comp hr ?_ x y)
  intro z w
  apply Subtype.ext
  change (u z / v z)^(n+1) = (u w / v w)^(n+1)
  rw [div_pow, div_pow, he, he, div_self (pow_ne_zero _ (hv' z)), div_self (pow_ne_zero _ (hv' w))]

lemma step_mul {t : ℝ} (n : ℕ) : ((n+1 : ℕ) : ℂ) * (step t n : ℂ) = t := by
  unfold step
  push_cast
  field_simp

lemma exp_step (z : ℂ) (t : ℝ) (n : ℕ) :
    Complex.exp ((step t n : ℂ) * z) ^ (n+1) = Complex.exp (t * z) := by
  rw [← Complex.exp_natCast_mul, ← mul_assoc, step_mul]

lemma step_strip (z : ℂ) : ∀ᶠ n in atTop,
    ((step 1 n : ℂ) * z).im ∈ Ioo (-π) π := by
  have H := ((step_lim one_pos).mono_right nhdsWithin_le_nhds).ofReal.mul_const z
  simp only [Complex.ofReal_zero, zero_mul] at H
  exact (Complex.continuous_im.continuousAt.tendsto.comp H).eventually
    (Ioo_mem_nhds (by simpa using Real.pi_pos) (by simpa using Real.pi_pos))

/-- The availability of roots of every order forces the logarithm on the
line to have period 2π. The only time regularity assumed is coordinate
right differentiability at zero. -/
theorem periodic_log (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    (hi : Initial g a) (ha : Summable fun j => ‖a j‖) {t : ℝ} (ht : 0 < t) :
    ∃ L : D, ∀ z, Complex.exp (L z) = slice g t z := by
  have ho : IsSimplyConnected (univ : Set ℝ) := by
    let := (convex_univ (𝕜 := ℝ) (E := ℝ)).contractibleSpace univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  have hcont : Continuous fun x : ℝ => slice g t (x : X) :=
    (slice g t).continuous.comp (AddCircle.continuous_mk' τ)
  obtain ⟨l, hl, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp ho isOpen_univ
    hcont.continuousOn (by
      rintro ⟨x, _, hx⟩
      exact nowhere_zero hc hs h0 hi ha ht _ hx)
  have hl' := continuousOn_univ.mp hl
  have hp : Function.Periodic l τ := by
    intro x
    obtain ⟨n, ⟨h1, h2⟩, h3, h4⟩ :=
      ((step_strip (l (x+τ))).and (step_strip (l x))).exists
    let u := fun y : ℝ => slice g (step t n) (y : X)
    let v := fun y => Complex.exp ((step 1 n : ℂ) * l y)
    have hu : Continuous u := (slice g _).continuous.comp (AddCircle.continuous_mk' τ)
    have hv : Continuous v := Complex.continuous_exp.comp (continuous_const.mul hl')
    have hu' (y) : u y ≠ 0 := nowhere_zero hc hs h0 hi ha (step_pos ht n) _
    have hv' (y) : v y ≠ 0 := Complex.exp_ne_zero _
    have he' (y) : u y ^ (n+1) = v y ^ (n+1) := by
      unfold u v
      rw [← ContinuousMap.pow_apply, roots hc hs h0 ht, exp_step, Complex.ofReal_one, one_mul]
      exact (he (mem_univ y)).symm
    have H := root_ratio hu hv hu' hv' n he' (x+τ) x
    rw [show u (x+τ) = u x by simp only [u, AddCircle.coe_add_period],
      div_eq_div_iff (hv' _) (hv' _)] at H
    exact mul_left_cancel₀ (show (step 1 n : ℂ) ≠ 0 by exact_mod_cast (step_pos one_pos n).ne')
      (Complex.exp_inj_of_neg_pi_lt_of_le_pi h1 h2.le h3 h4.le (mul_left_cancel₀ (hu' x) H.symm))
  refine ⟨⟨hp.lift, hl'.quotient_lift _⟩, fun z => ?_⟩
  induction z using QuotientAddGroup.induction_on with
  | _ x => exact he (mem_univ x)

lemma ev_exp (f : D) (x : X) : NormedSpace.exp f x = Complex.exp (f x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x) (ContinuousMap.evalCLM ℂ x).continuous f

lemma right_slope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {d : E} (hd : HasDerivWithinAt f d (Ici 0) 0) :
    Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) :=
  (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from
      fun y h => ⟨(show 0 < y from h).le, (show 0 < y from h).ne'⟩))

lemma scalar_power {f : ℝ → ℂ} {d w : ℂ} {t : ℝ} (ht : 0 < t)
    (h : HasDerivWithinAt f d (Ici 0) 0) (hf : f 0 = 1)
    (hw : ∀ᶠ n in atTop, f (step t n) ^ (n+1) = w) :
    w = Complex.exp (t * d) := by
  have hd : HasDerivWithinAt (Complex.log ∘ f) d (Ici 0) 0 := by
    simpa using (Complex.hasDerivAt_log Complex.one_mem_slitPlane).comp_hasDerivWithinAt_of_eq 0 h hf.symm
  have H := Complex.continuous_exp.continuousAt.tendsto.comp
    (((right_slope hd).comp (step_lim ht)).const_mul (t : ℂ))
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds H
  have hf' : Tendsto (fun n => f (step t n)) atTop (𝓝 1) := by
    rw [← hf]
    exact h.continuousWithinAt.tendsto.comp
      ((step_lim ht).mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self))
  filter_upwards [hw, hf'.eventually_ne one_ne_zero] with n hn hn'
  change w = Complex.exp (t * slope (Complex.log ∘ f) 0 (step t n))
  rw [← hn, slope_def_module, sub_zero, Function.comp_apply, Function.comp_apply, hf,
    Complex.log_one, sub_zero, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
    ← div_eq_mul_inv, div_eq_iff (by exact_mod_cast (step_pos ht n).ne') |>.mpr
      (step_mul (t := t) n).symm, Complex.exp_natCast_mul, Complex.exp_log hn']

lemma match_path (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    (hi : Initial g a) (ha : Summable fun j => ‖a j‖) {t : ℝ} (ht : 0 < t)
    {F : ℝ → D} {d : D} (h : HasDerivWithinAt F d (Ici 0) 0) (hf : F 0 = 1)
    (hw : ∀ᶠ n in atTop, F (step t n) = slice g (step t n)) :
    slice g t = NormedSpace.exp (t • ft a) := by
  have hd : d = ft a := by
    apply cf_injective
    intro j
    rw [cf_ft ha]
    have H := (cf j).continuous.continuousAt.tendsto.comp ((right_slope h).comp (step_lim ht))
    apply tendsto_nhds_unique_of_eventuallyEq H ((cf_slope hs hi j).comp (step_lim ht))
    filter_upwards [hw] with n hn
    simp only [Function.comp_apply, slope_def_module, hn, hf, slice_zero h0]
  ext1 z
  rw [ev_exp, ContinuousMap.smul_apply, Complex.real_smul, ← hd]
  refine scalar_power (f := fun s => F s z) ht
    ((ContinuousMap.evalCLM ℝ z : D →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivWithinAt 0 h)
    (by rw [hf]; rfl) ?_
  filter_upwards [hw] with n hn
  rw [hn, ← ContinuousMap.pow_apply, roots hc hs h0 ht]

/-- A smooth choice of roots up to a scalar. The zeroth coefficient
fixes that scalar near zero, including any winding in time. -/
theorem exponential (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    (hi : Initial g a) (ha : Summable fun j => ‖a j‖) {t : ℝ} (ht : 0 ≤ t) :
    slice g t = NormedSpace.exp (t • ft a) := by
  rcases ht.eq_or_lt with rfl | hp
  · simp [slice_zero h0]
  obtain ⟨l, hl⟩ := periodic_log hc hs h0 hi ha hp
  let Q := t⁻¹ • l
  let V := fun h : ℝ => NormedSpace.exp (h • Q)
  have hV : HasDerivAt V Q 0 := by
    simpa using hasDerivAt_exp_smul_const Q (0 : ℝ)
  let A := fun h => cf 0 (V h)
  have hA : HasDerivAt A (cf 0 Q) 0 :=
    ((cf 0).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hV
  have hV0 : V 0 = 1 := by simp [V]
  have hg : g 0 0 = 1 := by simp [h0 0]
  have hA0 : A 0 = 1 := by
    unfold A
    rw [hV0, ← slice_zero h0, cf_slice hs le_rfl, hg]
  have hdiv := (hi 0).div hA.hasDerivWithinAt (by rw [hA0]; exact one_ne_zero)
  refine match_path hc hs h0 hi ha hp (hdiv.smul hV.hasDerivWithinAt)
    (by simp [hV0, hA0, hg]) ?_
  have hlim := hA.continuousAt.tendsto.comp ((step_lim hp).mono_right nhdsWithin_le_nhds)
  filter_upwards [hlim.eventually_ne (show A 0 ≠ 0 by simp [hA0])] with n hn
  let h := step t n
  let u := slice g h
  have hu (z) : u z ≠ 0 := nowhere_zero hc hs h0 hi ha (step_pos hp n) z
  have hv (z) : V h z ≠ 0 := by unfold V; rw [ev_exp]; exact Complex.exp_ne_zero _
  have he (z) : u z ^ (n+1) = V h z ^ (n+1) := by
    change slice g (step t n) z ^ (n+1) = NormedSpace.exp (step t n • Q) z ^ (n+1)
    rw [← ContinuousMap.pow_apply, roots hc hs h0 hp, ev_exp, ContinuousMap.smul_apply,
      Complex.real_smul, exp_step, ← Complex.real_smul, ← ContinuousMap.smul_apply,
      show t • Q = l by unfold Q; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul], hl]
  let c := u 0 / V h 0
  have hu' : u = c • V h := by
    ext1 z
    exact (div_eq_iff (hv z)).mp
      (root_ratio u.continuous (V h).continuous hu hv n he z 0)
  have hc' : g 0 h = c * A h := by
    rw [← cf_slice hs (step_pos hp n).le]
    exact (congrArg (cf 0) hu').trans (map_smul (cf 0) c (V h))
  change (g 0 h / A h) • V h = u
  rw [hc', mul_div_cancel_right₀ _ (show A h ≠ 0 from hn), hu']

theorem fourier_exponential (hc : SubvolumeConvolution g) (hs : Slices g)
    (h0 : UnitStart g) (hi : Initial g a) (ha : Summable fun j => ‖a j‖)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    seriesC (fun j => g j t) x = Complex.exp (t * seriesC a x) := by
  rw [← ft_eval (hs t ht), ← ft_eval ha, ← Complex.real_smul, ← ContinuousMap.smul_apply,
    ← ev_exp, ← exponential hc hs h0 hi ha ht]
  rfl

/-- Absolute summability along all convolution diagonals, with the product
of the two masses as a bound. -/
lemma conv_mass {b : ℤ → ℂ} (ha : Summable fun j => ‖a j‖)
    (hb : Summable fun j => ‖b j‖) :
    (∀ d, Summable fun k => a k * b (d-k)) ∧
    (Summable fun d => ‖∑' k, a k * b (d-k)‖) ∧
    ∑' d, ‖∑' k, a k * b (d-k)‖ ≤ (∑' k, ‖a k‖) * ∑' k, ‖b k‖ := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := by rintro ⟨_, _⟩; simp
      right_inv := by rintro ⟨_, _⟩; simp }
  let f := fun p : ℤ × ℤ => ‖a p.1‖ * ‖b p.2‖
  have hf : Summable f := ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have he : Summable fun p => f (e p) := (e.summable_iff (f := f)).mpr hf
  have hd (d : ℤ) : Summable fun k => ‖a k * b (d-k)‖ := by
    simp only [norm_mul]
    exact he.prod_factor d
  have hm (d : ℤ) : ‖∑' k, a k * b (d-k)‖ ≤ ∑' k, f (e (d,k)) := by
    simpa [f, e, norm_mul] using norm_tsum_le_tsum_norm (hd d)
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm he.prod
  refine ⟨fun d => (hd d).of_norm, h, (h.tsum_le_tsum hm he.prod).trans_eq ?_⟩
  rw [← he.tsum_prod, e.tsum_eq f, hf.tsum_prod]
  simp only [f, tsum_mul_left, tsum_mul_right]

/-- Every power has absolutely summable coefficients. -/
theorem power_mass (ha : Summable fun j => ‖a j‖) (n : ℕ) :
    (Summable fun j => ‖cf j (ft a ^ n)‖) ∧
    ∑' j, ‖cf j (ft a ^ n)‖ ≤ (∑' j, ‖a j‖)^n ∧
    ft (fun j => cf j (ft a ^ n)) = ft a ^ n := by
  induction n with
  | zero =>
    let b := fun j : ℤ => if j = 0 then (1 : ℂ) else 0
    have hb : Summable fun j => ‖b j‖ := by
      apply summable_of_ne_finset_zero (s := {0})
      intro j hj
      simp [b, show j ≠ 0 by simpa using hj]
    have he : ft b = 1 := by
      simp [ft, b, ite_smul, show (fourier 0 : D) = 1 by ext1; exact fourier_zero]
    have hm (j : ℤ) : cf j 1 = b j := he ▸ cf_ft hb j
    simp only [pow_zero, hm]
    exact ⟨hb, by simp [b, apply_ite norm], he⟩
  | succ n ih =>
    obtain ⟨hb, hm, he⟩ := ih
    let b := fun j => cf j (ft a ^ n)
    let w := fun d => ∑' k, a k * b (d-k)
    obtain ⟨_, hw, hl⟩ := conv_mass ha hb
    have he' : ft w = ft a ^ (n+1) := by
      rw [pow_succ', ← he]
      ext1 z
      induction z using QuotientAddGroup.induction_on with
      | _ x =>
        rw [ft_eval hw, ContinuousMap.mul_apply, ft_eval ha, ft_eval hb]
        exact seriesC_conv ha hb x
    have hw' (j : ℤ) : cf j (ft a ^ (n+1)) = w j := by rw [← he', cf_ft hw]
    simp only [hw']
    refine ⟨hw, hl.trans ?_, he'⟩
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hm (tsum_nonneg fun _ => norm_nonneg _)

lemma coeff_series (P : D) (x : ℝ) (j : ℤ) :
    HasSum (fun n : ℕ => cf j (P ^ n) * (x : ℂ) ^ n / (n.factorial : ℂ))
      (cf j (NormedSpace.exp (x • P))) := by
  refine ((cf j).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (x • P))).congr_fun ?_
  intro n
  rw [map_smul, smul_pow, cf_smul, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  ring

lemma jets {P : D} {f : ℝ → ℂ} {j : ℤ}
    (h : ∀ t, 0 ≤ t → f t = cf j (NormedSpace.exp (t • P))) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    iteratedDerivWithin n f (Ici 0) t = cf j (NormedSpace.exp (t • P) * P ^ n) := by
  induction n generalizing t with
  | zero => simpa using h t ht
  | succ n ih =>
    rw [iteratedDerivWithin_succ]
    have H := ((cf j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const P t).mul_const (P^n))
    have H' : EqOn (iteratedDerivWithin n f (Ici 0))
        (fun s => cf j (NormedSpace.exp (s • P) * P ^ n)) (Ici 0) := fun _ hx => ih hx
    rw [derivWithin_congr H' (ih ht), pow_succ', ← mul_assoc]
    exact H.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici _ _ ht)

theorem taylor (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    (hi : Initial g a) (ha : Summable fun j => ‖a j‖) {t : ℝ} (ht : 0 ≤ t) (j : ℤ) :
    HasSum (fun n : ℕ => iteratedDerivWithin n (g j) (Ici 0) 0 *
      (t : ℂ) ^ n / (n.factorial : ℂ)) (g j t) := by
  have H (s : ℝ) (hs' : 0 ≤ s) : g j s = cf j (NormedSpace.exp (s • ft a)) := by
    rw [← exponential hc hs h0 hi ha hs', cf_slice hs hs']
  rw [H t ht]
  refine (coeff_series _ _ _).congr_fun ?_
  intro n
  simp [jets H n le_rfl]

def term (P : D) (R : ℝ) (p : ℕ × ℤ) : ℝ :=
  ‖cf p.2 (P ^ (p.1+1))‖ * R ^ (p.1+1) / ((p.1+1).factorial : ℝ)

lemma term_mass (ha : Summable fun j => ‖a j‖) {R : ℝ} (hR : 0 < R) :
    Summable (term (ft a) R) ∧
    ∑' p, term (ft a) R p ≤ Real.exp ((∑' j, ‖a j‖) * R) - 1 := by
  let M := ∑' j, ‖a j‖
  let b := term (ft a) R
  have he := (hasSum_nat_add_iff' 1).mpr (NormedSpace.expSeries_div_hasSum_exp (M * R))
  simp only [← Real.exp_eq_exp_ℝ, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at he
  have hn : 0 ≤ b := by intro p; unfold b term; positivity
  have hb (n : ℕ) : Summable fun j => b (n,j) :=
    (((power_mass ha (n+1)).1).mul_right (R^(n+1))).div_const ((n+1).factorial : ℝ)
  have hle (n : ℕ) : ∑' j, b (n,j) ≤ (M * R)^(n+1) / ((n+1).factorial : ℝ) := by
    simp only [b, term, tsum_div_const, tsum_mul_right, mul_pow]
    gcongr
    exact (power_mass ha (n+1)).2.1
  have H := Summable.of_nonneg_of_le (fun n => tsum_nonneg fun j => hn (n,j)) hle he.summable
  have hS := (summable_prod_of_nonneg hn).mpr ⟨hb, H⟩
  exact ⟨hS, hS.tsum_prod.trans_le ((H.tsum_le_tsum hle he.summable).trans_eq he.tsum_eq)⟩

lemma term_bound (P : D) (j : ℤ) (n : ℕ) {h R : ℝ} (hp : 0 < h) (hl : h ≤ R) :
    ‖cf j (P^(n+1)) * (h : ℂ)^(n+1) / ((n+1).factorial : ℂ)‖ ≤ term P R (n,j) / R * h := by
  have hR := hp.trans_le hl
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    Complex.norm_natCast]
  simp only [term, pow_succ]
  field_simp
  gcongr

/-- A single envelope on a whole interval. Taking R = 1 gives the bound
exp(‖a‖₁) − 1, with no prefactor. -/
theorem domination (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    (hi : Initial g a) (ha : Summable fun j => ‖a j‖) {R : ℝ} (hR : 0 < R) :
    ∃ u : ℤ → ℝ, Summable u ∧
      (∀ j h, 0 < h → h ≤ R → ‖g j h - g j 0‖ ≤ u j * h) ∧
      ∑' j, u j ≤ (Real.exp ((∑' j, ‖a j‖) * R) - 1) / R := by
  let P := ft a
  let b := term P R
  obtain ⟨hS,hM⟩ := term_mass ha hR
  refine ⟨fun j => (∑' n, b (n,j)) / R, hS.prod_symm.prod.div_const _, ?_, ?_⟩
  · intro j h hp hl
    have H' := (hasSum_nat_add_iff' 1).mpr (coeff_series P h j)
    have h1 : cf j 1 = g j 0 := by rw [← slice_zero h0, cf_slice hs le_rfl]
    have h2 : cf j (NormedSpace.exp (h • P)) = g j h := by
      rw [← exponential hc hs h0 hi ha hp.le, cf_slice hs hp.le]
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, mul_one, h1, h2] at H'
    refine H'.norm_le_of_bounded (((hS.prod_symm.prod_factor j).hasSum.div_const R).mul_right h) ?_
    exact fun n => term_bound P j n hp hl
  · rw [tsum_div_const]
    apply div_le_div_of_nonneg_right _ hR.le
    exact hS.prod_symm.tsum_prod.symm.trans_le
      (((Equiv.prodComm _ _).tsum_eq b).trans_le hM)

theorem unit_interval (hc : SubvolumeConvolution g) (hs : Slices g) (h0 : UnitStart g)
    (hi : Initial g a) (ha : Summable fun j => ‖a j‖) :
    ∃ u : ℤ → ℝ, Summable u ∧
      (∀ j h, 0 < h → h ≤ 1 → ‖g j h - g j 0‖ ≤ u j * h) ∧
      ∑' j, u j ≤ Real.exp (∑' j, ‖a j‖) - 1 := by
  simpa using domination hc hs h0 hi ha one_pos

/-! ## Bounded slopes alone

Replace the initial slice by the unit without changing any increment.
The convolution identities at zero and at positive times give the same
law for the shifted family, even without absolute summability at zero.
-/

def shifted (g : ℤ → ℝ → ℂ) (j : ℤ) (t : ℝ) :=
  g j t - g j 0 + if j = 0 then 1 else 0

lemma shift_start (g : ℤ → ℝ → ℂ) : UnitStart (shifted g) := fun j => by simp [shifted]

lemma shift_sum (hc : SubvolumeConvolution g) (d : ℤ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasSum (fun k => shifted g k s * shifted g (d-k) t) (shifted g d (s+t)) := by
  have H (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      HasSum (fun k => g k x * g (d-k) y) (g d (x+y)) :=
    (hc.summable d x y hx hy).hasSum_iff.mpr (hc.convolution d x y hx hy).symm
  have h := ((((H s t hs ht).sub (H s 0 hs le_rfl)).sub
    ((H 0 t le_rfl ht).sub (H 0 0 le_rfl le_rfl))).add
      (hasSum_ite_eq d (g d s - g d 0))).add (hasSum_ite_eq (0 : ℤ) (shifted g d t))
  simp only [add_zero, zero_add] at h
  convert h.congr_fun (g := fun k => shifted g k s * shifted g (d-k) t) (fun k => ?_) using 1
  · unfold shifted; ring
  · by_cases hk : k = 0
    · subst k
      by_cases hd : d = 0
      · subst d; simp [shifted]; ring
      simp [shifted, hd, Ne.symm hd]; ring
    by_cases hd : k = d
    · subst k; simp [shifted, hk]; ring
    simp [shifted, hk, hd, sub_ne_zero.mpr (Ne.symm hd)]
    ring

lemma shift_law (hc : SubvolumeConvolution g) : SubvolumeConvolution (shifted g) where
  summable d _ _ hs ht := (shift_sum hc d hs ht).summable
  convolution d _ _ hs ht := (shift_sum hc d hs ht).tsum_eq.symm

variable {δ C : ℝ}

lemma shift_bounded (hb : BoundedSlopes g δ C) : BoundedSlopes (shifted g) δ C := by
  intro h hp hl
  simpa [shifted, slope_def_module] using hb h hp hl

lemma slices_of_bounded (hc : SubvolumeConvolution g) (h0 : UnitStart g)
    (hδ : 0 < δ) (hb : BoundedSlopes g δ C) : Slices g := by
  have hz : Summable fun j => g j 0 := (hasSum_ite_eq (0 : ℤ) (1 : ℂ)).summable.congr (fun j => (h0 j).symm)
  have small (h : ℝ) (hp : 0 < h) (hl : h ≤ δ) : Summable fun j => g j h := by
    refine ((((hb h hp hl).1.of_norm).const_smul h).add hz).congr fun j => ?_
    simp [slope_def_module, hp.ne']
  have aux (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hl : s ≤ n * δ) : Summable fun j => g j s := by
    induction n generalizing s with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hl
      rwa [le_antisymm hl hs]
    | succ n ih =>
      rcases le_total s δ with h | h
      · rcases hs.eq_or_lt with rfl | hp
        · exact hz
        exact small _ hp h
      rw [Nat.cast_succ, add_mul, one_mul] at hl
      have hh := sub_nonneg.mpr h
      have H := (conv_mass (ih (s-δ) hh (by linarith)).norm (small δ hδ le_rfl).norm).2.1
      refine H.of_norm.congr fun j => ?_
      rw [← hc.convolution j _ _ hh hδ.le, sub_add_cancel]
  intro s hs
  obtain ⟨n, hn⟩ := exists_nat_gt (s / δ)
  exact (aux n s hs (div_lt_iff₀ hδ |>.mp hn).le).norm

lemma slope_bound (hb : BoundedSlopes g δ C) (d : ℤ) {h : ℝ} (hp : 0 < h) (hl : h ≤ δ) :
    ‖slope (g d) 0 h‖ ≤ C :=
  ((hb h hp hl).1.le_tsum d (fun _ _ => norm_nonneg _)).trans (hb h hp hl).2

lemma inc_bound (hb : BoundedSlopes g δ C) (d : ℤ) {s : ℝ} (hs : 0 ≤ s) (hl : s ≤ δ) :
    ‖g d s - g d 0‖ ≤ s * C := by
  rcases hs.eq_or_lt with rfl | hp
  · simp
  have H := slope_bound hb d hp hl
  rwa [slope_def_module, sub_zero, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
    inv_mul_le_iff₀ hp] at H

lemma inc_error (hc : SubvolumeConvolution g) (hb : BoundedSlopes g δ C)
    (hC : 0 ≤ C) (d : ℤ) {s h : ℝ} (hs : 0 ≤ s) (hl : s ≤ δ)
    (hp : 0 < h) (hh : h ≤ δ) :
    ‖g d (s+h) - g d s - h • slope (g d) 0 h‖ ≤ h * (C * (s * C)) := by
  have H : HasSum (fun j => slope (g j) 0 h * (g (d-j) s - g (d-j) 0))
      (slope (g d) s (s+h) - slope (g d) 0 h) := by
    simpa only [zero_add, mul_sub] using
      (product_sum hc d hp.le hs).sub (product_sum hc d hp.le le_rfl)
  have he := weighted_bound (hb h hp hh).1 (hb h hp hh).2 (mul_nonneg hs hC)
    (v := fun j => g (d-j) s - g (d-j) 0) (fun j => inc_bound hb _ hs hl) H
  have he' := mul_le_mul_of_nonneg_left he hp.le
  conv_lhs at he' => lhs; rw [← abs_of_pos hp, ← Real.norm_eq_abs]
  rw [← norm_smul, smul_sub,
    slope_def_module, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at he'
  exact he'

/-- Telescope steps of size h, starting with the leftover interval. -/
lemma grid (hc : SubvolumeConvolution g) (hb : BoundedSlopes g δ C)
    (hC : 0 ≤ C) (d : ℤ) {r h T : ℝ} (hr : 0 ≤ r) (hr' : r ≤ h)
    (hp : 0 < h) (hh : h ≤ δ) (hT : T ≤ δ) (n : ℕ) (hl : r + n*h ≤ T) :
    ‖g d (r + n*h) - g d 0 - (r + n*h) • slope (g d) 0 h‖ ≤
      2*h*C + n*h*(C*(T*C)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have H := norm_sub_le_of_le (inc_bound hb d hr (hr'.trans hh))
      (show ‖r • slope (g d) 0 h‖ ≤ r * C by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left (slope_bound hb d hp hh) hr)
    exact H.trans (by nlinarith)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc] at hl ⊢
    let s := r + n*h
    have hs : 0 ≤ s := by unfold s; positivity
    have hs' : s ≤ T := (le_add_of_nonneg_right hp.le).trans hl
    have H := norm_add_le_of_le (ih hs') (inc_error hc hb hC d hs (hs'.trans hT) hp hh)
    rw [show g d (r + n*h + h) - g d 0 - (r + n*h + h) • slope (g d) 0 h =
      (g d (r + n*h) - g d 0 - (r + n*h) • slope (g d) 0 h) +
        (g d (s+h) - g d s - h • slope (g d) 0 h) by unfold s; rw [add_smul]; abel]
    refine H.trans ?_
    rw [add_mul (n*h) h (C*(T*C)), ← add_assoc]
    gcongr

lemma slope_compare (hc : SubvolumeConvolution g) (hb : BoundedSlopes g δ C)
    (hC : 0 ≤ C) (d : ℤ) {T h : ℝ} (ht : 0 < T) (hT : T ≤ δ)
    (hp : 0 < h) (hh : h ≤ δ) :
    dist (slope (g d) 0 h) (slope (g d) 0 T) ≤ 2*h*C / T + C*(T*C) := by
  let n := ⌊T / h⌋₊
  have hn : n*h ≤ T := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hl : T < ((n : ℝ)+1)*h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have H := grid hc hb hC d (sub_nonneg.mpr hn) (by linarith : T - n*h ≤ h)
    hp hh hT n (by rw [sub_add_cancel])
  rw [sub_add_cancel] at H
  rw [dist_comm, dist_eq_norm, ← mul_le_mul_iff_right₀ ht, mul_add, mul_div_cancel₀ _ ht.ne']
  conv_lhs => lhs; rw [← abs_of_pos ht, ← Real.norm_eq_abs]
  rw [← norm_smul, smul_sub, slope_def_module, sub_zero, smul_smul,
    mul_inv_cancel₀ ht.ne', one_smul]
  exact H.trans (by gcongr)

/-- Under convolution a uniform bound on the sum of absolute slopes for
0 < h ≤ δ, with δ > 0, forces coordinate right derivatives at zero.
Choose the comparison interval T first, then let h tend to zero. -/
theorem derivative_exists (hc : SubvolumeConvolution g) (hb : BoundedSlopes g δ C)
    (hδ : 0 < δ) (hC : 0 ≤ C) (d : ℤ) :
    ∃ z, HasDerivWithinAt (g d) z (Ici 0) 0 := by
  simp only [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  have H0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have H : Tendsto (fun t : ℝ => C*(t*C)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (H0.mul_const C).const_mul C
  obtain ⟨T, ⟨ht, hT⟩, h⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioc 0 δ from Ioc_mem_nhdsGT hδ).and
    (H.eventually_lt_const (half_pos hε))).exists
  have H' : Tendsto (fun x : ℝ => 2*x*C / T + C*(T*C)) (𝓝[>] 0) (𝓝 (C*(T*C))) := by
    simpa using ((((H0.const_mul 2).mul_const C).div_const T).add_const (C*(T*C)))
  refine ⟨Metric.ball (slope (g d) 0 T) (ε/2), ?_, fun x hx y hy => ?_⟩
  · rw [Filter.mem_map]
    filter_upwards [Ioc_mem_nhdsGT hδ, H'.eventually_lt_const h] with x hx hx'
    exact Metric.mem_ball.mpr ((slope_compare hc hb hC d ht hT hx.1 hx.2).trans_lt hx')
  · exact (dist_triangle_right x y _).trans_lt (by
      simpa only [add_halves] using add_lt_add (Metric.mem_ball.mp hx) (Metric.mem_ball.mp hy))

theorem summable_generator (hb : BoundedSlopes g δ C) (hδ : 0 < δ)
    (hi : Initial g a) : Summable fun j => ‖a j‖ := by
  apply summable_of_sum_le (c := C) (fun _ => norm_nonneg _)
  intro s
  apply le_of_tendsto (tendsto_finsetSum s (fun j _ => (right_slope (hi j)).norm))
  filter_upwards [Ioc_mem_nhdsGT hδ] with h hh
  exact ((hb h hh.1 hh.2).1.sum_le_tsum s (fun _ _ => norm_nonneg _)).trans (hb h hh.1 hh.2).2

/-- On every fixed positive interval the two bounds are equivalent under
convolution alone. There is no hypothesis on g(0) or on derivatives. -/
theorem bounds_iff (hc : SubvolumeConvolution g) (hδ : 0 < δ) :
    (∃ C, BoundedSlopes g δ C) ↔
      ∃ u : ℤ → ℝ, Summable u ∧ ∀ j h, 0 < h → h ≤ δ → ‖g j h - g j 0‖ ≤ u j * h := by
  constructor
  · rintro ⟨C,hb⟩
    have hC := (norm_nonneg _).trans (slope_bound hb 0 hδ le_rfl)
    have H := shift_bounded hb
    choose a ha using derivative_exists (shift_law hc) H hδ hC
    have hs := slices_of_bounded (shift_law hc) (shift_start g) hδ H
    obtain ⟨u, hu, hl, _⟩ := domination (shift_law hc) hs (shift_start g) ha
      (summable_generator H hδ ha) hδ
    exact ⟨u, hu, by simpa [shifted] using hl⟩
  · rintro ⟨u,hu,hl⟩
    exact ⟨_, bounded_of_domination hu hl⟩

/-! ## The neutral and signed ansätze -/

lemma zero_or_unit {K : Type} [RCLike K] {w : ℤ → ℝ → K}
    (hc : SubvolumeConvolution w) (h : ∀ j, j ≠ 0 → w j 0 = 0) :
    (∀ j t, 0 ≤ t → w j t = 0) ∨ ∀ j, w j 0 = if j = 0 then 1 else 0 := by
  have H (j : ℤ) (t : ℝ) (ht : 0 ≤ t) : w j t = w 0 0 * w j t := by
    have e := hc.convolution j 0 t le_rfl ht
    rw [zero_add, tsum_eq_single 0 (fun k hk => by rw [h k hk, zero_mul]), sub_zero] at e
    exact e
  by_cases hu : w 0 0 = 1
  · right
    intro j
    split_ifs with hj
    · rwa [hj]
    exact h _ hj
  left
  intro j t ht
  exact (mul_eq_zero.mp (show (1 - w 0 0)*w j t = 0 by
    rw [sub_mul, one_mul, ← H j t ht, sub_self])).resolve_left (sub_ne_zero.mpr (Ne.symm hu))

lemma complexify {w : ℤ → ℝ → ℝ} (hc : SubvolumeConvolution w) :
    SubvolumeConvolution (fun j t => (w j t : ℂ)) where
  summable j s t hs ht := by
    simpa only [Complex.ofReal_mul] using Complex.summable_ofReal.mpr (hc.summable j s t hs ht)
  convolution j s t hs ht := by
    rw [hc.convolution j s t hs ht, Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul]

lemma finite_rates {b : ℤ → ℂ}
    (h : ∀ j, j ≠ 0 → j.natAbs ≠ 1 → b j = 0) : Summable fun j => ‖b j‖ := by
  apply summable_of_ne_finset_zero (s := {0, 1, -1})
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rw [h j hj.1 (natAbs_ne_one_of_not_mem hj.2.1 hj.2.2), norm_zero]

/-- For normalized real weights satisfying the weak ansatz, convolution
and absolute slice summability, right differentiability at zero of the
neutral weight and charged profiles rules out two nonzero rates.
The Taylor sum includes the neutral factor. -/
theorem weak_reconstruction {w : ℤ → ℝ → ℝ} {F : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {c : ℝ}
    (hc : SubvolumeConvolution w) (hs : ∀ t, 0 ≤ t → Summable fun j => ‖w j t‖)
    (hA : WeakAnsatz w F f) (h0 : F 0 = 1) (hF : HasDerivWithinAt F c (Ici 0) 0)
    (hf : ∀ k, k ≠ 0 → DifferentiableWithinAt ℝ (f k) (Ici 0) 0) (j : ℤ)
    {t : ℝ} (ht : 0 ≤ t) :
    (c = 0 ∨ f 1 0 = 0) ∧ ContDiffOn ℝ ∞ (w j) (Ici 0) ∧
    HasSum (fun n : ℕ => iteratedDerivWithin n (fun x => (w j x : ℂ)) (Ici 0) 0 *
      (t : ℂ) ^ n / (n.factorial : ℂ)) (w j t : ℂ) ∧
    w j t = Real.exp (c*t) * besselI j (2 * f 1 0 * t) := by
  let v := fun j x => (w j x : ℂ)
  let a := fun j => (weakSlope c f j : ℂ)
  have hv : Slices v := fun x hx => by simpa only [v, Complex.norm_real] using hs x hx
  have hu : UnitStart v := by
    intro k
    unfold v
    split_ifs with hk
    · rw [hk, hA.1 0 le_rfl, h0, Complex.ofReal_one]
    rw [hA.2 k hk 0 le_rfl, zero_pow (Int.natAbs_ne_zero.mpr hk), zero_mul, Complex.ofReal_zero]
  have hi : Initial v a := fun k => (weakAnsatz_hasDerivWithinAt hA hF hf k).ofReal_comp
  have ha : Summable fun k => ‖a k‖ := finite_rates fun k hk hk' => by
    simp [a, weakSlope, ansatzSlope, hk, hk']
  obtain ⟨u, hu', hl, _⟩ := unit_interval (complexify hc) hv hu hi ha
  have hd : SlopeDominated w :=
    ⟨1, one_pos, u, hu', by simpa only [← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hl⟩
  refine ⟨weakAnsatz_hypotheses_degenerate w F f c hc hs hA h0 hF hf hd, ?_,
    taylor (complexify hc) hv hu hi ha ht j,
    sectors_of_weakAnsatz w F f c hc hs hA h0 hF hf hd j t ht⟩
  apply smooth_on (uniqueDiffOn_Ici 0) (a := f 1 0) (b := f 1 0) (c := c) (g := w)
  intro k x hx
  simpa only [mul_add] using neutral hc hs hA hF hf hd k hx

/-- For the normalized signed ansatz under convolution, absolute slice
summability and right differentiability of all profiles at zero, no
relation between the rates is needed. The Taylor sum is a convolution
of the positive and reflected exponential rays. -/
theorem signed_reconstruction {f : ℤ → ℝ → ℂ}
    (hc : SubvolumeConvolution g) (hs : Slices g) (hA : ComplexAnsatz g f)
    (h0 : f 0 0 = 1) (hf : ∀ k, DifferentiableWithinAt ℝ (f k) (Ici 0) 0)
    (j : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffOn ℝ ∞ (g j) (Ici 0) ∧
    HasSum (fun n : ℕ => iteratedDerivWithin n (g j) (Ici 0) 0 *
      (t : ℂ) ^ n / (n.factorial : ℂ)) (g j t) ∧
    g j t = twoMode (f 1 0) (f (-1) 0) t j := by
  have hu : UnitStart g := by
    intro k
    rw [hA k 0 le_rfl, Complex.ofReal_zero]
    split_ifs with hk
    · simp [hk, h0]
    rw [zero_pow (Int.natAbs_ne_zero.mpr hk), zero_mul]
  have hi : Initial g (complexSlope f) := fun k => complexAnsatz_hasDerivWithinAt hA k (hf k)
  have ha : Summable fun k => ‖complexSlope f k‖ := finite_rates fun k _ hk => by
    simp [complexSlope, hk]
  obtain ⟨u, hu', hl, _⟩ := unit_interval hc hs hu hi ha
  have hd : SlopeDominatedC g := ⟨1, one_pos, u, hu', hl⟩
  refine ⟨?_, taylor hc hs hu hi ha ht j, sectors_of_complexAnsatz g f hc hs hA h0 hf hd j t ht⟩
  apply smooth_on (uniqueDiffOn_Ici 0) (a := f (-1) 0) (b := f 1 0) (c := 0) (g := g)
  intro k x hx
  simpa only [zero_mul, zero_add, add_comm] using signed hc hs hA hf hd k hx

/-- Exact range of normalized real rates. -/
theorem weak_rates_iff (c b : ℝ) :
    (∃ (w : ℤ → ℝ → ℝ) (F : ℝ → ℝ) (f : ℕ → ℝ → ℝ),
      SubvolumeConvolution w ∧ (∀ t, 0 ≤ t → Summable fun j => ‖w j t‖) ∧
      WeakAnsatz w F f ∧ F 0 = 1 ∧ HasDerivWithinAt F c (Ici 0) 0 ∧
      (∀ k, k ≠ 0 → DifferentiableWithinAt ℝ (f k) (Ici 0) 0) ∧ f 1 0 = b) ↔
      c = 0 ∨ b = 0 := by
  constructor
  · rintro ⟨w,F,f,hc,hs,hA,h0,hF,hf,rfl⟩
    exact (weak_reconstruction hc hs hA h0 hF hf 0 le_rfl).1
  rintro (rfl | rfl)
  · refine ⟨_, fun t => besselF b 0 (t^2), besselF b, bessel_convolution b,
      fun t _ => Audits.R001_42.besselI_summable (2 * b * t), ⟨?_, fun j _ t _ => bessel_ansatz_all b j t⟩,
      by simp [besselF_zero], hasDerivWithinAt_sq_comp (besselF_differentiableWithinAt b 0),
      fun k _ => besselF_differentiableWithinAt b k, by simp [besselF_zero]⟩
    intro t _
    simpa using bessel_ansatz_all b 0 t
  · refine ⟨_, fun t => Real.exp (c*t), fun _ _ => 0, expBessel_convolution c 0,
      fun t _ => expBessel_summable c 0 t, ⟨?_, ?_⟩, by simp, ?_,
      fun _ _ => differentiableWithinAt_const 0, rfl⟩
    · intro t _; simp [expBessel, besselI_at_zero]
    · intro j hj t _; simp [expBessel, besselI_at_zero, hj]
    · simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).exp.hasDerivWithinAt (s := Ici 0))

/-- Multiplication of Fourier series proves convolution even for a
one-sided or zero generator. -/
theorem twoMode_law (A B : ℂ) : SubvolumeConvolution (fun j t => twoMode A B t j) where
  summable d s t _ _ := (conv_mass (twoMode_summable A B s) (twoMode_summable A B t)).1 d
  convolution d s t _ _ := by
    have hs := twoMode_summable A B s
    have ht := twoMode_summable A B t
    refine coeff_unique (twoMode_summable A B (s+t)) (conv_mass hs ht).2.1 ?_ d
    intro x
    rw [seriesC_conv hs ht, twoMode_series, twoMode_series, twoMode_series,
      Complex.ofReal_add, add_mul, Complex.exp_add]

/-- The kth pair in sector d has indices (d₊ + k, d₋ + k). -/
def pairCoeff (A B : ℂ) (d : ℤ) (k : ℕ) : ℂ :=
  cray A ((d.toNat + k : ℕ) : ℤ) * cray B (((-d).toNat + k : ℕ) : ℤ)

def profile (A B : ℂ) (d : ℤ) (s : ℝ) : ℂ :=
  ∑' k, pairCoeff A B d k * (s : ℂ)^k

lemma profile_zero (A B : ℂ) (d : ℤ) : profile A B d 0 = pairCoeff A B d 0 := by
  rw [profile, tsum_eq_single 0 (fun k hk => by simp [hk])]
  simp

lemma profile_diff (A B : ℂ) (d : ℤ) :
    DifferentiableWithinAt ℝ (profile A B d) (Ici 0) 0 := by
  let c := pairCoeff A B d
  have hc : Summable fun k => ‖c k‖ := by
    have H := summable_mul_of_summable_norm (cray_summable A) (cray_summable B)
    exact (H.comp_injective (i := fun k : ℕ =>
      (((d.toNat + k : ℕ) : ℤ), (((-d).toNat + k : ℕ) : ℤ))) (by
        intro j k h; simpa using congrArg Prod.fst h)).norm
  have H (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) (k : ℕ) : ‖(y : ℂ)^k‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy.1]
    exact pow_le_one₀ hy.1.le hy.2
  have hs : Tendsto (fun y : ℝ => ∑' k, c (k+1) * (y : ℂ)^k) (𝓝[>] 0)
      (𝓝 (∑' k, c (k+1) * ((0 : ℝ) : ℂ)^k)) := by
    refine tendsto_tsum_of_dominated_convergence ((summable_nat_add_iff 1).mpr hc)
      (fun k => ?_) ?_
    · exact (((Complex.continuous_ofReal.pow k).tendsto 0).const_mul _).mono_left nhdsWithin_le_nhds
    filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with y hy k
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (H y hy k)
  apply HasDerivWithinAt.differentiableWithinAt
    (f' := ∑' k, c (k+1) * ((0 : ℝ) : ℂ)^k)
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  refine hs.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with y hy
  have hsum : Summable fun k => c k * (y : ℂ)^k :=
    Summable.of_norm_bounded hc fun k => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (H y hy k)
  rw [slope_def_module, sub_zero, profile_zero, profile, hsum.tsum_eq_zero_add,
    pow_zero, mul_one, add_sub_cancel_left, Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [pow_succ, Complex.ofReal_inv]
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.1.ne'
  field_simp

lemma twoMode_ansatz (A B : ℂ) :
    ComplexAnsatz (fun j t => twoMode A B t j) (profile A B) := by
  intro d t _
  let i := fun k : ℕ => ((d.toNat + k : ℕ) : ℤ)
  have hi : Function.Injective i := fun j k h => by simpa [i] using h
  let v := fun m => cray (t * A) m * cray (t * B) (m-d)
  have hv : Function.support v ⊆ range i := by
    intro m hm
    change v m ≠ 0 at hm
    have h₁ : 0 ≤ m := by
      by_contra h
      exact hm (by simp [v, cray, h])
    have h₂ : 0 ≤ m-d := by
      by_contra h
      exact hm (by simp only [v, cray, ite_eq_right h, mul_zero])
    exact ⟨m.toNat - d.toNat, by unfold i; omega⟩
  change (∑' m, v m) = _
  rw [← hi.tsum_eq hv, profile, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hsub : i k - d = (((-d).toNat + k : ℕ) : ℤ) := by unfold i; omega
  unfold v pairCoeff
  rw [hsub]
  unfold i
  simp only [cray_natCast, Complex.ofReal_pow, ← Int.toNat_add_toNat_neg_eq_natAbs,
    mul_pow, pow_add]
  ring

/-- All signed rates are realized, with no phase, reality, or nonzero
restriction on either one. -/
theorem signed_rates (A B : ℂ) :
    ∃ (w f : ℤ → ℝ → ℂ), SubvolumeConvolution w ∧ Slices w ∧ ComplexAnsatz w f ∧
      f 0 0 = 1 ∧ (∀ j, DifferentiableWithinAt ℝ (f j) (Ici 0) 0) ∧
      f 1 0 = A ∧ f (-1) 0 = B := by
  refine ⟨_, profile A B, twoMode_law A B, fun t _ => twoMode_summable A B t,
    twoMode_ansatz A B, ?_, profile_diff A B, ?_, ?_⟩ <;>
    norm_num [profile_zero, pairCoeff, cray]

/-- A nonunit initial value leaves only the zero solution under the
support condition shared by both ansätze. -/
theorem zero_branch {K : Type} [RCLike K] {w : ℤ → ℝ → K}
    (hc : SubvolumeConvolution w) (hz : ∀ j, j ≠ 0 → w j 0 = 0)
    (hne : w 0 0 ≠ 1) (j : ℤ) {t : ℝ} (ht : 0 ≤ t) :
    w j t = 0 ∧ HasSum (fun n : ℕ => iteratedDerivWithin n (w j) (Ici 0) 0 *
      (algebraMap ℝ K t) ^ n / (n.factorial : K)) 0 := by
  have H := (zero_or_unit hc hz).resolve_right (fun h => hne (by simpa using h 0))
  have J (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : iteratedDerivWithin n (w j) (Ici 0) x = 0 := by
    induction n generalizing x with
    | zero => simpa using H j x hx
    | succ n ih =>
      have he : EqOn (iteratedDerivWithin n (w j) (Ici 0)) (fun _ => 0) (Ici 0) :=
        fun _ hy => ih hy
      rw [iteratedDerivWithin_succ, derivWithin_congr he (ih hx)]
      simp
  exact ⟨H j t ht, by simp [J _ le_rfl]⟩

/-- Uniform control of the slopes used to recover the recurrence. -/
def domination_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_156.unit_interval"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1817
    lineEnd := 1831
    latexLabel := some "eq:derszero" }
  assumptions := ["Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06", "Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

/-- Taylor reconstruction for the reduced weights. -/
def reconstruction_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_156.signed_reconstruction"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1841
    lineEnd := 1854
    latexLabel := some "eq:Zbeta" }
  assumptions := ["Ai:2020ptm#ASSUMP-05", "Ai:2020ptm#ASSUMP-06", "Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_156
