import LeanHEP.Topics.StrongCP.Audits.R001_185
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import LeanHEP.Topics.StrongCP.Extensions.T001_93
import LeanHEP.Common.Provenance

/-!
# Local charge moments in the factorized dilute gas

We consider a window of fixed volume V > 0 at positive activity κ and compare the
two orders for the raw and connected second moments of its charge. In each fixed total sector, the raw and
connected second moments per unit volume both tend to 2κ. In the full sum the
connected value is 2κ cos θ, whereas the raw value also contains
−4κ²V sin² θ. The fixed-sector value therefore agrees with either full value
precisely at θ in 2πℤ.

We compare multiplicative unit-circle weights, Fourier coefficients of a finite
positive measure, and complex sector weights specified directly as a sequence.
The latter comparison requires summability and eventual nonzero normalization.
The model tests the inference from a nonzero fixed-sector susceptibility to
order independence in Ai:2024cnp, reply_to_recents.tex line 92.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_196.Gas

noncomputable section

open Filter Topology
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.Extensions.T001_185

/-- Interior charge moment at one common angle and fixed total charge. -/
def fixedMoment (κ V W θ : ℝ) (d : ℤ) (n : ℕ) : ℂ :=
  GasResponse.inserted (fun j => (j : ℂ)^n) (κ*V) (κ*W) θ θ d /
    GasSector.sector (κ*V) (κ*W) θ θ d

def fixedRaw (κ V W θ : ℝ) (d : ℤ) : ℂ :=
  fixedMoment κ V W θ d 2 / (V : ℂ)

def fixedConnected (κ V W θ : ℝ) (d : ℤ) : ℂ :=
  (fixedMoment κ V W θ d 2 - (fixedMoment κ V W θ d 1)^2) / (V : ℂ)

def fullRaw (κ V W θ : ℝ) : ℂ :=
  GasFull.localMoment (κ*V) (κ*W) θ θ 2 / (V : ℂ)

/-- The common phase leaves the positive-activity fixed-sector partition nonzero. -/
theorem sector_ne_zero {A B : ℝ} (h : 0 < A+B) (θ : ℝ) (d : ℤ) :
    GasSector.sector A B θ θ d ≠ 0 := by
  have he : GasSector.sector A B θ θ d = phaseExp θ ^ d * T001_103.kernel d (A+B) := by
    rw [GasSector.sector, ← (T001_103.split_sum A B d).tsum_eq, ← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [GasSector.localTerm_factor]
    simp [phaseExp, mul_assoc]
  rw [he]
  exact mul_ne_zero (zpow_ne_zero _ (phaseExp_ne_zero _)) (T001_103.kernel_ne_zero d h)

/-- The two fixed-sector limits coincide at a uniform angle for any total charge. -/
theorem fixed_limits {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) (θ : ℝ) (d : ℤ) :
    Tendsto (fun W => fixedRaw κ V W θ d) atTop (𝓝 ((2*κ : ℝ) : ℂ)) ∧
      Tendsto (fun W => fixedConnected κ V W θ d) atTop (𝓝 ((2*κ : ℝ) : ℂ)) := by
  have hW : Tendsto (fun W : ℝ => κ*W) atTop atTop := tendsto_id.const_mul_atTop hκ
  have hreg : phaseWindowSum θ 0 ≠ 0 := by simp [phaseWindowSum, sectorWindow]
  have hraw := ((GasResponse.second_limits (κ*V) θ θ d 0 hreg).1.comp hW).div_const (V : ℂ)
  rw [GasResponse.raw_density κ θ θ hV] at hraw
  refine ⟨?_, ?_⟩
  · simpa [fixedRaw, fixedMoment, Function.comp_def] using hraw
  · simpa only [fixedConnected, fixedMoment, pow_one] using
      (LeanHEP.Topics.StrongCP.Audits.R001_185.uniform_local_orders hκ hV θ d).1

/-- The unrestricted sector sum yields the same formulas at every exterior volume. -/
theorem full_values {V : ℝ} (hV : 0 < V) (κ W θ : ℝ) :
    fullRaw κ V W θ = ((2*κ*Real.cos θ - 4*κ^2*V*(Real.sin θ)^2 : ℝ) : ℂ) ∧
      GasFull.localConnected κ V W θ θ = ((2*κ*Real.cos θ : ℝ) : ℂ) :=
  ⟨GasFull.raw_susceptibility_eq κ W θ θ hV, GasFull.connected_eq κ W θ θ hV⟩

theorem full_limits {V : ℝ} (hV : 0 < V) (κ θ : ℝ) :
    Tendsto (fun W => fullRaw κ V W θ) atTop
        (𝓝 ((2*κ*Real.cos θ - 4*κ^2*V*(Real.sin θ)^2 : ℝ) : ℂ)) ∧
      Tendsto (fun W => GasFull.localConnected κ V W θ θ) atTop
        (𝓝 ((2*κ*Real.cos θ : ℝ) : ℂ)) := by
  constructor
  · simp_rw [(full_values hV κ _ θ).1]
    exact tendsto_const_nhds
  · exact GasFull.exterior_connected κ θ θ hV

/-- The full raw and connected values coincide precisely at integer multiples of π. -/
theorem full_raw_eq_connected_iff {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) (W θ : ℝ) :
    fullRaw κ V W θ = GasFull.localConnected κ V W θ θ ↔
      ∃ k : ℤ, (k : ℝ)*Real.pi = θ := by
  rw [(full_values hV κ W θ).1, (full_values hV κ W θ).2, Complex.ofReal_inj,
    ← Real.sin_eq_zero_iff]
  constructor
  · intro h
    by_contra hs
    have hpos : 0 < 4*κ^2*V*(Real.sin θ)^2 := by positivity
    linarith
  · intro h
    simp [h]

theorem raw_value_eq_iff {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) (θ : ℝ) :
    2*κ*Real.cos θ - 4*κ^2*V*(Real.sin θ)^2 = 2*κ ↔ Real.cos θ = 1 := by
  constructor
  · intro h
    by_contra hc
    have hlt : 2*κ*Real.cos θ < 2*κ*1 :=
      mul_lt_mul_of_pos_left (lt_of_le_of_ne (Real.cos_le_one _) hc) (by positivity)
    have hsq : 0 ≤ 4*κ^2*V*(Real.sin θ)^2 := by positivity
    linarith
  · intro hc
    have hs := Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl hc)
    simp [hc, hs]

/-- Agreement with the fixed-sector exterior limit has the same angle locus for the
raw and connected observables separately. -/
theorem order_agreement_iff {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) (W θ : ℝ) (d : ℤ) :
    (fullRaw κ V W θ = limUnder atTop (fun w => fixedRaw κ V w θ d) ↔
      ∃ k : ℤ, (k : ℝ)*(2*Real.pi) = θ) ∧
    (GasFull.localConnected κ V W θ θ = limUnder atTop (fun w => fixedConnected κ V w θ d) ↔
      ∃ k : ℤ, (k : ℝ)*(2*Real.pi) = θ) := by
  obtain ⟨hr, hc⟩ := fixed_limits hκ hV θ d
  rw [hr.limUnder_eq, hc.limUnder_eq, (full_values hV κ W θ).1, (full_values hV κ W θ).2]
  simp only [Complex.ofReal_inj, ← Real.cos_eq_one_iff]
  refine ⟨raw_value_eq_iff hκ hV θ, ?_⟩
  constructor
  · intro h
    apply mul_left_cancel₀ (show 2*κ ≠ 0 by positivity)
    simpa using h
  · intro h
    rw [h, mul_one]

lemma phase_add (θ φ : ℝ) : phaseExp (θ+φ) = phaseExp θ * phaseExp φ := by
  simp only [phaseExp, Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Integer charge is generated by one, so the value there determines the character. -/
theorem character_at_charge (χ : AddChar ℤ Circle) (d : ℤ) : χ d = χ 1 ^ d := by
  simpa using χ.map_zsmul_eq_zpow d 1

/-- Every circle character of the integer sectors is a phase twist by a real angle. -/
theorem character_angle (χ : AddChar ℤ Circle) :
    ∃ φ : ℝ, ∀ d : ℤ, (χ d : ℂ) = phaseExp φ ^ d := by
  obtain ⟨φ, hφ⟩ := Circle.exp_surjective (χ 1)
  refine ⟨φ, fun d => ?_⟩
  rw [character_at_charge χ d, ← hφ, Circle.coe_zpow, Circle.coe_exp, phaseExp, mul_comm]

/-- Multiplication by a character of the total charge translates both angles. -/
theorem weight_twist (A B θ φ : ℝ) (p : GasFull.Counts × GasFull.Counts) :
    phaseExp φ ^ GasFull.totalCharge p * GasFull.weight A B θ θ p =
      GasFull.weight A B (θ+φ) (θ+φ) p := by
  simp only [GasFull.totalCharge, GasFull.weight, T001_103.weighted, phase_add,
    zpow_add₀ (phaseExp_ne_zero φ), mul_zpow]
  ring

/-- An arbitrary sector character in each term of the unrestricted sum translates
the angle of every normalized interior moment by the same amount. -/
theorem twisted_normalized_moments (χ : AddChar ℤ Circle) :
    ∃ φ : ℝ, (∀ d : ℤ, (χ d : ℂ) = phaseExp φ ^ d) ∧
      ∀ (A B θ : ℝ) (n : ℕ),
        (∑' p : GasFull.Counts × GasFull.Counts, (T001_103.charge p.1 : ℂ)^n *
            ((χ (GasFull.totalCharge p) : ℂ) * GasFull.weight A B θ θ p)) /
          (∑' p : GasFull.Counts × GasFull.Counts,
            (χ (GasFull.totalCharge p) : ℂ) * GasFull.weight A B θ θ p) =
        GasFull.localMoment A B (θ+φ) (θ+φ) n := by
  obtain ⟨φ, hφ⟩ := character_angle χ
  refine ⟨φ, hφ, fun A B θ n => ?_⟩
  simp only [hφ, weight_twist, GasFull.localMoment, GasFull.Z]

/-- Conditioning on a sector with nonzero multiplier preserves its normalized
insertions. For positive total intensity the sector itself has nonzero partition. -/
theorem fixed_ratio_weight (f : ℤ → ℂ) (A B θ : ℝ) (d : ℤ) {w : ℤ → ℂ} (hw : w d ≠ 0) :
    (w d * GasResponse.inserted f A B θ θ d) / (w d * GasSector.sector A B θ θ d) =
      GasResponse.inserted f A B θ θ d / GasSector.sector A B θ θ d :=
  mul_div_mul_left _ _ hw

/-- A sector phase cancels from each normalized insertion at fixed total charge. -/
theorem fixed_ratio_twist (f : ℤ → ℂ) (A B θ φ : ℝ) (d : ℤ) :
    (phaseExp φ ^ d * GasResponse.inserted f A B θ θ d) /
        (phaseExp φ ^ d * GasSector.sector A B θ θ d) =
      GasResponse.inserted f A B θ θ d / GasSector.sector A B θ θ d :=
  mul_div_mul_left _ _ (zpow_ne_zero _ (phaseExp_ne_zero _))

/-- At a prescribed angle a twist matches either observable precisely when the
product character is trivial. -/
theorem twist_agreement_iff {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V)
    (W θ φ : ℝ) (d : ℤ) :
    (fullRaw κ V W (θ+φ) = limUnder atTop (fun w => fixedRaw κ V w θ d) ↔
      phaseExp θ * phaseExp φ = 1) ∧
    (GasFull.localConnected κ V W (θ+φ) (θ+φ) =
        limUnder atTop (fun w => fixedConnected κ V w θ d) ↔ phaseExp θ * phaseExp φ = 1) := by
  have h := order_agreement_iff hκ hV W (θ+φ) d
  obtain ⟨hr, hc⟩ := fixed_limits hκ hV θ d
  obtain ⟨hr', hc'⟩ := fixed_limits hκ hV (θ+φ) d
  rw [hr'.limUnder_eq, hc'.limUnder_eq] at h
  rw [hr.limUnder_eq, hc.limUnder_eq, ← phase_add, phaseExp_eq_one_iff]
  have hperiod : (∃ k : ℤ, (k : ℝ)*(2*Real.pi) = θ+φ) ↔
      ∃ k : ℤ, θ+φ = 2*Real.pi*(k : ℝ) :=
    exists_congr fun k => by rw [mul_comm (2*Real.pi), eq_comm]
  exact ⟨h.1.trans hperiod, h.2.trans hperiod⟩

/-- Agreement at all angles forces the added phase to cancel the original phase
pointwise. This holds separately for each observable. -/
theorem all_angles_twist_iff {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V)
    (W : ℝ) (d : ℤ) (φ : ℝ → ℝ) :
    ((∀ θ, fullRaw κ V W (θ+φ θ) = limUnder atTop (fun w => fixedRaw κ V w θ d)) ↔
      ∀ θ, phaseExp θ * phaseExp (φ θ) = 1) ∧
    ((∀ θ, GasFull.localConnected κ V W (θ+φ θ) (θ+φ θ) =
        limUnder atTop (fun w => fixedConnected κ V w θ d)) ↔
      ∀ θ, phaseExp θ * phaseExp (φ θ) = 1) :=
  ⟨forall_congr' fun θ => (twist_agreement_iff hκ hV W θ (φ θ) d).1,
    forall_congr' fun θ => (twist_agreement_iff hκ hV W θ (φ θ) d).2⟩

/-- For a fixed twist, the full raw value at π minus the twist differs from the
fixed-sector limit. -/
theorem fixed_twist_counterexample {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V)
    (W φ : ℝ) (d : ℤ) :
    fullRaw κ V W (Real.pi - φ + φ) ≠ limUnder atTop (fun w => fixedRaw κ V w (Real.pi-φ) d) := by
  rw [sub_add_cancel, (fixed_limits hκ hV (Real.pi-φ) d).1.limUnder_eq,
    (full_values hV κ W Real.pi).1, Ne, Complex.ofReal_inj, raw_value_eq_iff hκ hV,
    Real.cos_pi]
  norm_num

end
end LeanHEP.Topics.StrongCP.Extensions.T001_196.Gas

open MeasureTheory Filter Set Topology
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_196

/-- The real and imaginary parts of the translated character on the circle. -/
def phaseCos (t x : Circle) : ℝ := ((t*x : Circle) : ℂ).re
def phaseSin (t x : Circle) : ℝ := ((t*x : Circle) : ℂ).im

@[fun_prop] theorem continuous_phaseCos (t : Circle) : Continuous (phaseCos t) := by
  unfold phaseCos
  fun_prop
@[fun_prop] theorem continuous_phaseSin (t : Circle) : Continuous (phaseSin t) := by
  unfold phaseSin
  fun_prop

theorem phase_unit (t x : Circle) : phaseCos t x ^ 2 + phaseSin t x ^ 2 = 1 := by
  have H := Complex.sq_norm ((t*x : Circle) : ℂ)
  rw [Circle.norm_coe] at H
  simpa [phaseCos, phaseSin, Complex.normSq_apply, sq] using H.symm

theorem intCont (μ : Measure Circle) [IsFiniteMeasure μ] {f : Circle → ℝ}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Laplace integral for the Fourier mixture, with parameter twice the total intensity. -/
def laplaceMoment (μ : Measure Circle) (f : Circle → ℝ) (r : ℝ) (g : Circle → ℝ) : ℝ :=
  (∫ x, Real.exp (r*f x)*g x ∂μ) / ∫ x, Real.exp (r*f x) ∂μ

theorem laplaceZ_pos (μ : Measure Circle) [IsFiniteMeasure μ] (hne : μ ≠ 0)
    {f : Circle → ℝ} (hf : Continuous f) (r : ℝ) :
    0 < ∫ x, Real.exp (r*f x) ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (intCont μ (by fun_prop))).2
  simpa [Function.support, Real.exp_ne_zero] using (Measure.measure_univ_pos.mpr hne)

/-- Continuous observables controlled by the distance in energy to a support maximum
converge under the normalized Laplace integral. -/
theorem laplaceMoment_tendsto_of_gap (μ : Measure Circle) [IsFiniteMeasure μ]
    {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g) {x₀ : Circle}
    (hx : x₀ ∈ μ.support)
    {G L B : ℝ} (hL : 0 < L)
    (hgap : ∀ x ∈ μ.support, |g x-G| ≤ L*(f x₀-f x))
    (hB : 0 ≤ B) (hbound : ∀ x, |g x-G| ≤ B) :
    Tendsto (fun r ↦ laplaceMoment μ f r g) atTop (𝓝 G) := by
  have hn : μ ≠ 0 := by rintro rfl; simp at hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (2*L)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδL : L*δ=ε/2 := by dsimp [δ]; field_simp
  let U := {x | f x₀-δ/2 < f x}
  have hOpen : IsOpen U := isOpen_lt continuous_const hf
  have hU : 0 < μ.real U := by
    refine lt_of_le_of_ne (measureReal_nonneg) (Ne.symm ((measureReal_ne_zero_iff).2 ?_))
    exact ((Measure.mem_support_iff_forall _).1 hx U
      (hOpen.mem_nhds (show f x₀-δ/2 < f x₀ by linarith))).ne'
  let A := B * μ.real univ / μ.real U
  have hsmall : Tendsto (fun r : ℝ ↦ A * Real.exp (-(δ/2*r))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < δ/2 by positivity))).const_mul A
  filter_upwards [eventually_ge_atTop (0:ℝ),
    hsmall.eventually_lt_const (show 0 < ε/2 by positivity)] with r hr htail
  let w := fun x ↦ Real.exp (r*f x)
  have hw : Continuous w := by dsimp [w]; fun_prop
  let Z := ∫ x, w x ∂μ
  have hZ : 0 < Z := laplaceZ_pos μ hn hf r
  let q := Real.exp (r*(f x₀-δ/2))
  let p := Real.exp (r*(f x₀-δ))
  have hden : μ.real U * q ≤ Z := by
    have H := integral_mono ((integrable_const q).indicator hOpen.measurableSet)
      (intCont μ hw) (show ∀ x, U.indicator (fun _ ↦ q) x ≤ w x from by
        intro x
        by_cases hxU : x ∈ U
        · rw [indicator_of_mem hxU]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hxU) hr)
        · rw [indicator_of_notMem hxU]; exact (Real.exp_pos _).le)
    simpa only [integral_indicator_const q hOpen.measurableSet, smul_eq_mul] using H
  have hdiff : |∫ x, w x*(g x-G) ∂μ| ≤ (ε/2)*Z + B*p*μ.real univ := by
    calc
      _ ≤ ∫ x, |w x*(g x-G)| ∂μ := by simpa [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (μ := μ) (fun x ↦ w x*(g x-G)))
      _ ≤ ∫ x, ((ε/2)*w x + B*p) ∂μ := by
        apply integral_mono_ae (intCont μ (by fun_prop)) (intCont μ (by fun_prop))
        filter_upwards [μ.support_mem_ae] with x hx'
        rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        by_cases near : f x₀-δ ≤ f x
        · have hg' := (hgap x hx').trans (mul_le_mul_of_nonneg_left
              (show f x₀-f x ≤ δ by linarith) hL.le)
          rw [hδL] at hg'
          have := mul_le_mul_of_nonneg_left hg' (show 0 ≤ w x from (Real.exp_pos _).le)
          have hp : 0 ≤ p := (Real.exp_pos _).le
          nlinarith [mul_nonneg hB hp]
        · have hw' : w x ≤ p := Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left (le_of_not_ge near) hr)
          have := mul_le_mul hw' (hbound x) (abs_nonneg _) (Real.exp_pos _).le
          have h : 0 ≤ (ε/2)*w x := mul_nonneg (by positivity) (Real.exp_pos _).le
          nlinarith
      _ = _ := by
        rw [integral_add (intCont μ (by fun_prop)) (integrable_const _),
          integral_const_mul, integral_const, smul_eq_mul]
        ring
  have hnum : (∫ x, w x*(g x-G) ∂μ) = (∫ x, w x*g x ∂μ)-Z*G := by
    simp_rw [mul_sub]
    rw [integral_sub (intCont μ (by fun_prop)) (intCont μ (by fun_prop)), integral_mul_const]
  have hratio : p = Real.exp (-(δ/2*r))*q := by
    dsimp [p,q]; rw [← Real.exp_add]; congr 1; ring
  have htail' : B*p*μ.real univ < ε/2 * Z := by
    have hh := (div_lt_iff₀ hU).mp (show B*μ.real univ*Real.exp (-(δ/2*r))/μ.real U < ε/2 by
      convert htail using 1; dsimp [A]; ring)
    have hq : 0 < q := Real.exp_pos _
    calc
      _ = (B*μ.real univ*Real.exp (-(δ/2*r)))*q := by rw [hratio]; ring
      _ < (ε/2*μ.real U)*q := mul_lt_mul_of_pos_right hh hq
      _ ≤ ε/2 * Z := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hden (by positivity)
  change |(∫ x, w x*g x ∂μ)/Z - G| < ε
  rw [div_sub' hZ.ne', abs_div, abs_of_pos hZ, div_lt_iff₀ hZ]
  rw [← hnum]
  linarith

theorem phaseCos_abs_le (t x : Circle) : |phaseCos t x| ≤ 1 := by
  simpa only [phaseCos, Circle.norm_coe] using Complex.abs_re_le_norm ((t*x : Circle) : ℂ)

/-- Both even moments of the phase have limits, including at a tied maximum. -/
theorem mixture_even_limits (μ : Measure Circle) [IsFiniteMeasure μ] (t : Circle)
    {x₀ : Circle} (hx : x₀ ∈ μ.support) (hm : IsMaxOn (phaseCos t) μ.support x₀) :
    Tendsto (fun r ↦ laplaceMoment μ (phaseCos t) r (phaseCos t)) atTop (𝓝 (phaseCos t x₀)) ∧
    Tendsto (fun r ↦ laplaceMoment μ (phaseCos t) r (fun x ↦ phaseSin t x ^ 2)) atTop
      (𝓝 (1 - phaseCos t x₀ ^ 2)) := by
  have bound := fun x ↦ abs_le.mp (phaseCos_abs_le t x)
  constructor
  · refine laplaceMoment_tendsto_of_gap μ (continuous_phaseCos t) (continuous_phaseCos t)
      hx (L := 1) (B := 2) (by norm_num) ?_ (by norm_num) ?_
    · intro x hx'
      rw [abs_of_nonpos (sub_nonpos.mpr (isMaxOn_iff.mp hm x hx'))]; linarith
    · intro x; exact abs_le.mpr ⟨by linarith [(bound x).1,(bound x₀).2],
        by linarith [(bound x).2,(bound x₀).1]⟩
  · refine laplaceMoment_tendsto_of_gap μ (continuous_phaseCos t) (by fun_prop)
      hx (L := 2) (B := 2) (by norm_num) ?_ (by norm_num) ?_
    · intro x hx'
      have h := isMaxOn_iff.mp hm x hx'
      have he : phaseSin t x ^ 2 - (1-phaseCos t x₀ ^ 2) =
          (phaseCos t x₀-phaseCos t x)*(phaseCos t x₀+phaseCos t x) := by
        nlinarith [phase_unit t x]
      rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr h), mul_comm 2]
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
      linarith [abs_add_le (phaseCos t x₀) (phaseCos t x), phaseCos_abs_le t x₀, phaseCos_abs_le t x]
    · intro x
      apply abs_le.mpr
      constructor <;> nlinarith [phase_unit t x, phase_unit t x₀, sq_nonneg (phaseSin t x),
        sq_nonneg (phaseCos t x), sq_nonneg (phaseSin t x₀), sq_nonneg (phaseCos t x₀)]

/-- Nonnegative variance under the normalized positive angular tilt. -/
theorem laplaceMoment_variance_nonneg (μ : Measure Circle) [IsFiniteMeasure μ] (hn : μ ≠ 0)
    {f g : Circle → ℝ} (hf : Continuous f) (hg : Continuous g) (r : ℝ) :
    0 ≤ laplaceMoment μ f r (fun x ↦ g x ^ 2) - (laplaceMoment μ f r g)^2 := by
  let w := fun x ↦ Real.exp (r*f x)
  have hw : Continuous w := by dsimp [w]; fun_prop
  let Z := ∫ x, w x ∂μ
  have hZ : 0 < Z := laplaceZ_pos μ hn hf r
  let m := laplaceMoment μ f r g
  have hm : (∫ x, w x*g x ∂μ)=m*Z := by
    change _ = (_/Z)*Z; field_simp; rfl
  have he x : w x*(g x-m)^2 = w x*(g x)^2 - (w x*g x)*(2*m) + w x*m^2 := by ring
  have hn' := integral_nonneg (μ := μ) (fun x ↦ mul_nonneg (show 0 ≤ w x from
    (Real.exp_pos _).le) (sq_nonneg (g x-m)))
  simp_rw [he] at hn'
  rw [integral_add (intCont μ (by fun_prop)) (intCont μ (by fun_prop)),
    integral_sub (intCont μ (by fun_prop)) (intCont μ (by fun_prop)),
    integral_mul_const, integral_mul_const, hm] at hn'
  change 0 ≤ (∫ x, w x * g x ^ 2 ∂μ)/Z - m^2
  apply sub_nonneg.mpr
  apply (le_div_iff₀ hZ).mpr
  change 0 ≤ _ - m*Z*(2*m)+Z*m^2 at hn'
  nlinarith

/-- Connected second moment divided by the observation volume for a positive Fourier mixture. -/
def mixtureConnected (μ : Measure Circle) (t : Circle) (c v r : ℝ) : ℝ :=
  2*c*laplaceMoment μ (phaseCos t) r (phaseCos t) - 4*c^2*v*
    (laplaceMoment μ (phaseCos t) r (fun x ↦ phaseSin t x ^ 2) -
      laplaceMoment μ (phaseCos t) r (phaseSin t)^2)

/-- Uncentered second moment divided by the observation volume for the same mixture. -/
def mixtureRaw (μ : Measure Circle) (t : Circle) (c v r : ℝ) : ℝ :=
  2*c*laplaceMoment μ (phaseCos t) r (phaseCos t) - 4*c^2*v*
    laplaceMoment μ (phaseCos t) r (fun x ↦ phaseSin t x ^ 2)

/-- The uncentered limit depends only on the maximal cosine over the support. -/
theorem mixtureRaw_tendsto (μ : Measure Circle) [IsFiniteMeasure μ] (t : Circle) (c v : ℝ)
    {x₀ : Circle} (hx : x₀ ∈ μ.support) (hm : IsMaxOn (phaseCos t) μ.support x₀) :
    Tendsto (mixtureRaw μ t c v) atTop
      (𝓝 (2*c*phaseCos t x₀ - 4*c^2*v*(1-phaseCos t x₀^2))) := by
  obtain ⟨hC,hS⟩ := mixture_even_limits μ t hx hm
  exact (hC.const_mul _).sub (hS.const_mul _)

/-- At tied extrema the squared tilted sine mean is the only term that can
obstruct the existence of the connected limit. -/
theorem mixtureConnected_tendsto_iff_sineMeanSq (μ : Measure Circle) [IsFiniteMeasure μ]
    (t : Circle) {c v : ℝ} (hc : 0 < c) (hv : 0 < v) {x₀ : Circle}
    (hx : x₀ ∈ μ.support) (hm : IsMaxOn (phaseCos t) μ.support x₀) (S : ℝ) :
    Tendsto (mixtureConnected μ t c v) atTop
      (𝓝 (2*c*phaseCos t x₀ - 4*c^2*v*(1-phaseCos t x₀^2) + 4*c^2*v*S)) ↔
    Tendsto (fun r ↦ laplaceMoment μ (phaseCos t) r (phaseSin t)^2) atTop (𝓝 S) := by
  let k := 4*c^2*v
  let m := 2*c*phaseCos t x₀ - k*(1-phaseCos t x₀^2)
  let s := fun r ↦ laplaceMoment μ (phaseCos t) r (phaseSin t)^2
  have hk : k ≠ 0 := by dsimp [k]; positivity
  have he r : mixtureConnected μ t c v r = mixtureRaw μ t c v r + k*s r := by
    unfold mixtureConnected mixtureRaw; dsimp [k,s]; ring
  have hr := mixtureRaw_tendsto μ t c v hx hm
  change Tendsto (mixtureRaw μ t c v) atTop (𝓝 m) at hr
  change Tendsto (mixtureConnected μ t c v) atTop (𝓝 (m+k*S)) ↔ Tendsto s atTop (𝓝 S)
  constructor
  · intro H
    have hu := (H.sub hr).div_const k
    convert hu using 1
    · ext r; rw [he]; field_simp; ring
    · congr 1; field_simp; ring
  · intro H
    exact (hr.add (H.const_mul k)).congr (fun r ↦ (he r).symm)

theorem mixtureConnected_le (μ : Measure Circle) [IsFiniteMeasure μ] (hn : μ ≠ 0)
    (t : Circle) {c v : ℝ} (hv : 0 < v) (r : ℝ) :
    mixtureConnected μ t c v r ≤ 2*c*laplaceMoment μ (phaseCos t) r (phaseCos t) := by
  exact sub_le_self _ (mul_nonneg (by positivity) (laplaceMoment_variance_nonneg μ hn
    (continuous_phaseCos t) (continuous_phaseSin t) r))

theorem phaseCos_eq_one (t x : Circle) : phaseCos t x = 1 ↔ x=t⁻¹ := by
  constructor
  · intro h
    apply eq_inv_of_mul_eq_one_right
    apply Circle.coe_eq_one.mp
    apply Complex.ext h
    change phaseSin t x=0
    nlinarith [phase_unit t x, sq_nonneg (phaseSin t x)]
  · rintro rfl; simp [phaseCos]

/-- At each angle the connected response tends to the fixed-sector result exactly when
the opposite angle belongs to the support of the mixing measure. -/
theorem mixtureConnected_tendsto_iff (μ : Measure Circle) [IsFiniteMeasure μ] (hn : μ ≠ 0)
    (t : Circle) {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    Tendsto (mixtureConnected μ t c v) atTop (𝓝 (2*c)) ↔ t⁻¹ ∈ μ.support := by
  constructor
  · intro H
    obtain ⟨x₀,hx,hm⟩ := Measure.isClosed_support.isCompact.exists_isMaxOn
      (Measure.nonempty_support hn) (continuous_phaseCos t).continuousOn
    have H' := ((mixture_even_limits μ t hx hm).1).const_mul (2*c)
    have h := le_of_tendsto_of_tendsto' H H' (mixtureConnected_le μ hn t hv)
    have h1 : phaseCos t x₀ = 1 := by
      have := (abs_le.mp (phaseCos_abs_le t x₀)).2
      nlinarith
    rwa [← (phaseCos_eq_one t x₀).mp h1]
  · intro hx
    have h1 := (phaseCos_eq_one t t⁻¹).mpr rfl
    have hm : IsMaxOn (phaseCos t) μ.support t⁻¹ := by
      apply isMaxOn_iff.mpr; intro x _; rw [h1]; exact (abs_le.mp (phaseCos_abs_le t x)).2
    obtain ⟨hcos, hsin⟩ := mixture_even_limits μ t hx hm
    rw [h1] at hcos hsin
    simp only [one_pow, sub_self] at hsin
    have hu := hcos.const_mul (2*c)
    have hl := hu.sub (hsin.const_mul (4*c^2*v))
    simp only [mul_zero, sub_zero, mul_one] at hl hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu _ (mixtureConnected_le μ hn t hv)
    intro r
    dsimp [mixtureConnected]
    nlinarith [mul_nonneg (show 0 ≤ 4*c^2*v by positivity)
      (sq_nonneg (laplaceMoment μ (phaseCos t) r (phaseSin t)))]

/-- A fixed positive mixing measure restores the fixed-sector connected limit at every
angle precisely when it has full support. -/
theorem mixtureConnected_all_iff (μ : Measure Circle) [IsFiniteMeasure μ] (hn : μ ≠ 0)
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v) :
    (∀ t, Tendsto (mixtureConnected μ t c v) atTop (𝓝 (2*c))) ↔ μ.support = univ := by
  simp_rw [mixtureConnected_tendsto_iff μ hn _ hc hv]
  constructor
  · intro h; exact eq_univ_of_forall (fun t ↦ by simpa using h t⁻¹)
  · intro h t; simp [h]

end LeanHEP.Topics.StrongCP.Extensions.T001_196
end

open Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Audits.R001_42
open LeanHEP.Topics.StrongCP.Extensions.T001_93
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_196

/-- The charge coefficient at intensity A in the independent gas. -/
def gasCoeff (A : ℝ) (j : ℤ) : ℂ := besselI j (2*A)

theorem gasFirst_recurrence {A : ℝ} (hA : 0 < A) (j : ℤ) :
    (j : ℂ)*gasCoeff A j = A*(gasCoeff A (j-1)-gasCoeff A (j+1)) := by
  have H := besselI_recurrence_int j (show 0 < 2*A by positivity)
  have he : (j : ℝ)*besselI j (2*A)=A*(besselI (j-1) (2*A)-besselI (j+1) (2*A)) := by
    rw [H]; field_simp
  unfold gasCoeff
  exact_mod_cast he

theorem gasSecond_recurrence {A : ℝ} (hA : 0 < A) (j : ℤ) :
    (j : ℂ)^2*gasCoeff A j = A*(gasCoeff A (j-1)+gasCoeff A (j+1))+
      (A : ℂ)^2*(gasCoeff A (j-2)-2*gasCoeff A j+gasCoeff A (j+2)) := by
  have hm := gasFirst_recurrence hA (j-1)
  have hp := gasFirst_recurrence hA (j+1)
  rw [show j-1-1=j-2 by omega, show j-1+1=j by omega] at hm
  rw [show j+1-1=j by omega, show j+1+1=j+2 by omega] at hp
  push_cast at hm hp
  linear_combination (j:ℂ)*(gasFirst_recurrence hA j) + (A:ℂ)*hm - (A:ℂ)*hp

/-- The two integers are the interior and exterior charges. Their sum is the sector. -/
def shiftedGasTerm (w : ℤ → ℂ) (A B : ℝ) (k : ℤ) (p : ℤ × ℤ) : ℂ :=
  w (p.1+p.2) * gasCoeff A (p.1-k) * gasCoeff B p.2

def shiftedGasSum (w : ℤ → ℂ) (A B : ℝ) (k : ℤ) : ℂ :=
  ∑' p, shiftedGasTerm w A B k p

/-- The equivalent shift on the sector weight leaves both gas coefficients unshifted. -/
theorem shiftedGasSum_eq_shift_weight (w : ℤ → ℂ) (A B : ℝ) (k : ℤ) :
    shiftedGasSum w A B k =
      ∑' p : ℤ × ℤ, w (p.1+p.2+k) * gasCoeff A p.1 * gasCoeff B p.2 := by
  let e := (Equiv.addRight k).prodCongr (Equiv.refl ℤ)
  rw [shiftedGasSum, ← e.tsum_eq (shiftedGasTerm w A B k)]
  apply tsum_congr; intro p
  change w ((p.1+k)+p.2)* gasCoeff A (p.1+k-k)*gasCoeff B p.2 = _
  rw [add_sub_cancel_right, show p.1+k+p.2=p.1+p.2+k by omega]

/-- Every bounded complex sector sequence gives absolutely convergent shifted sums. -/
theorem shiftedGasTerm_summable_bounded {w : ℤ → ℂ} {M : ℝ} (hw : ∀ d, ‖w d‖ ≤ M)
    (A B : ℝ) (k : ℤ) : Summable (shiftedGasTerm w A B k) := by
  have h₁ : Summable (fun j : ℤ ↦ ‖besselI (j-k) (2*A)‖) :=
    (Equiv.subRight k).summable_iff.mpr (besselI_summable (2*A))
  have hyp := h₁.mul_of_nonneg (besselI_summable (2*B)) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)
  apply Summable.of_norm_bounded (hyp.mul_left M)
  intro p
  simp only [shiftedGasTerm, gasCoeff, norm_mul, Complex.norm_real]
  calc
    _ ≤ M*‖besselI (p.1-k) (2*A)‖*‖besselI p.2 (2*B)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := mul_assoc ..

/-- Numerator of the uncentered j^n moment with the given complex sector weights. -/
def gasMomentSum (w : ℤ → ℂ) (A B : ℝ) (n : ℕ) : ℂ :=
  ∑' p : ℤ × ℤ, (p.1 : ℂ)^n * shiftedGasTerm w A B 0 p

/-- The first two inserted mode sums are finite differences of the partition sums. -/
theorem gasMomentSum_eq_differences (w : ℤ → ℂ) {A : ℝ} (hA : 0 < A) (B : ℝ)
    (hs : ∀ k : ℤ, Summable (shiftedGasTerm w A B k)) :
    gasMomentSum w A B 1 = A*(shiftedGasSum w A B 1 - shiftedGasSum w A B (-1)) ∧
    gasMomentSum w A B 2 =
      A*(shiftedGasSum w A B 1 + shiftedGasSum w A B (-1)) +
      (A:ℂ)^2*(shiftedGasSum w A B 2 - 2*shiftedGasSum w A B 0 + shiftedGasSum w A B (-2)) := by
  have H (k : ℤ) : HasSum (shiftedGasTerm w A B k) (shiftedGasSum w A B k) := (hs k).hasSum
  constructor
  · have hh := ((H 1).sub (H (-1))).mul_left (A:ℂ)
    apply HasSum.tsum_eq (hh.congr_fun ?_)
    intro p
    simp only [shiftedGasTerm, sub_neg_eq_add, sub_zero, pow_one]
    linear_combination (w (p.1+p.2)) * gasCoeff B p.2 * (gasFirst_recurrence hA p.1)
  · have hh := (((H 1).add (H (-1))).mul_left (A:ℂ)).add
        (((((H 2).sub ((H 0).mul_left 2)).add (H (-2)))).mul_left ((A:ℂ)^2))
    apply HasSum.tsum_eq (hh.congr_fun ?_)
    intro p
    simp only [shiftedGasTerm, sub_neg_eq_add, sub_zero]
    linear_combination (w (p.1+p.2)) * gasCoeff B p.2 * (gasSecond_recurrence hA p.1)

/-- A single total-charge series, evaluated at total intensity T. -/
def sectorShift (w : ℤ → ℂ) (T : ℝ) (k : ℤ) : ℂ := ∑' d, w d*gasCoeff T (d-k)

/-- Grouping the two independent charges by total charge and applying Bessel addition
reduces the shifted gas sum to a single series. -/
theorem shiftedGasSum_eq_sectorShift (w : ℤ → ℂ) (A B : ℝ) (k : ℤ)
    (hs : Summable (shiftedGasTerm w A B k)) :
    shiftedGasSum w A B k = sectorShift w (A+B) k := by
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun p ↦ (p.2,p.1-p.2)
      invFun := fun p ↦ (p.1+p.2,p.1)
      left_inv := fun p ↦ by ext <;> dsimp; omega
      right_inv := fun p ↦ by ext <;> dsimp; omega }
  have hs' := e.summable_iff.mpr hs
  rw [shiftedGasSum, ← e.tsum_eq (shiftedGasTerm w A B k)]
  change (∑' p, (shiftedGasTerm w A B k ∘ e) p) = _
  rw [hs'.tsum_prod]
  apply tsum_congr; intro d
  change (∑' j, w (j+(d-j))*gasCoeff A (j-k)*gasCoeff B (d-j)) = w d*gasCoeff (A+B) (d-k)
  simp_rw [show ∀ j : ℤ, j+(d-j)=d by intro; omega, mul_assoc]
  rw [tsum_mul_left]; congr 1
  simpa only [gasCoeff, sub_eq_add_neg, mul_comm] using tsum_bessel_conv d (-k) A B

/-- Finite differences of the single sector series give the actual first and second numerators. -/
theorem gasMomentSum_eq_sectorShift (w : ℤ → ℂ) {A : ℝ} (hA : 0 < A) (B : ℝ)
    (hs : ∀ k : ℤ, Summable (shiftedGasTerm w A B k)) :
    gasMomentSum w A B 1 = A*(sectorShift w (A+B) 1 - sectorShift w (A+B) (-1)) ∧
    gasMomentSum w A B 2 =
      A*(sectorShift w (A+B) 1 + sectorShift w (A+B) (-1)) +
      (A:ℂ)^2*(sectorShift w (A+B) 2 - 2*sectorShift w (A+B) 0 + sectorShift w (A+B) (-2)) := by
  simpa only [fun k ↦ shiftedGasSum_eq_sectorShift w A B k (hs k)] using
    gasMomentSum_eq_differences w hA B hs

/-- Choose η=0 for the uncentered moment and η=1 for the connected moment. -/
def sectorMomentPerVolume (w : ℤ → ℂ) (c v B : ℝ) (η : ℂ) : ℂ :=
  let Z := shiftedGasSum w (c*v) B 0
  (gasMomentSum w (c*v) B 2 / Z - η*(gasMomentSum w (c*v) B 1 / Z)^2)/v

/-- The discrepancy uses only translates of the sector weights against the total gas
coefficient. The correction proportional to η subtracts the squared first moment. -/
def sectorDifferenceTest (w : ℤ → ℂ) (c v B : ℝ) (η : ℂ) : ℂ :=
  let A : ℂ := (c*v : ℝ)
  let S := sectorShift w (c*v+B)
  (A*(S 1+S (-1)-2*S 0)*S 0 +
    A^2*((S 2-2*S 0+S (-2))*S 0 - η*(S 1-S (-1))^2))/((v:ℂ)*(S 0)^2)

/-- Exact weight-only test for agreement as the exterior intensity tends to infinity.
An eventually nonzero normalization also permits regulators that vanish at isolated
finite intensities. -/
theorem sectorMomentPerVolume_tendsto_iff (w : ℤ → ℂ) {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (η : ℂ) (hs : ∀ᶠ B in atTop, ∀ k : ℤ, Summable (shiftedGasTerm w (c*v) B k))
    (hZ : ∀ᶠ B in atTop, sectorShift w (c*v+B) 0 ≠ 0) :
    Tendsto (fun B ↦ sectorMomentPerVolume w c v B η) atTop (𝓝 (2*(c:ℂ))) ↔
      Tendsto (fun B ↦ sectorDifferenceTest w c v B η) atTop (𝓝 0) := by
  have he : (fun B ↦ sectorMomentPerVolume w c v B η - 2*(c:ℂ)) =ᶠ[atTop]
      (fun B ↦ sectorDifferenceTest w c v B η) := by
    filter_upwards [hs,hZ] with B hsum hnon
    obtain ⟨h₁,h₂⟩ := gasMomentSum_eq_sectorShift w (mul_pos hc hv) B hsum
    unfold sectorMomentPerVolume sectorDifferenceTest
    dsimp only
    rw [shiftedGasSum_eq_sectorShift w (c*v) B 0 (hsum _), h₁, h₂]
    push_cast
    have hv' : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp [hnon,hv']
    ring
  rw [← tendsto_congr' he]
  constructor
  · intro H; simpa using H.sub_const (2*(c:ℂ))
  · intro H; simpa using H.add_const (2*(c:ℂ))

/-- For bounded complex sector weights the eventual normalization condition suffices. -/
theorem bounded_sectorMomentPerVolume_tendsto_iff {w : ℤ → ℂ} {M c v : ℝ}
    (hw : ∀ d, ‖w d‖ ≤ M) (hc : 0 < c) (hv : 0 < v) (η : ℂ)
    (hZ : ∀ᶠ B in atTop, sectorShift w (c*v+B) 0 ≠ 0) :
    Tendsto (fun B ↦ sectorMomentPerVolume w c v B η) atTop (𝓝 (2*(c:ℂ))) ↔
      Tendsto (fun B ↦ sectorDifferenceTest w c v B η) atTop (𝓝 0) :=
  sectorMomentPerVolume_tendsto_iff w hc hv η
    (Eventually.of_forall (fun B k ↦ shiftedGasTerm_summable_bounded hw (c*v) B k)) hZ

end LeanHEP.Topics.StrongCP.Extensions.T001_196
end

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_196

open LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open T001_185 T001_103 MeasureTheory Filter Set Topology

/-- Fourier multiplier on the integer total-charge sector. -/
def fourierMultiplier (μ : Measure Circle) (d : ℤ) : ℂ :=
  ∫ u, ((u ^ d : Circle) : ℂ) ∂μ

/-- Unnormalised moment after multiplying every four-count weight by its sector coefficient. -/
def weightedNumerator (μ : Measure Circle) (A B θ : ℝ) (n : ℕ) : ℂ :=
  ∑' p : GasFull.Counts × GasFull.Counts, (charge p.1 : ℂ)^n *
    GasFull.weight A B θ θ p * fourierMultiplier μ (GasFull.totalCharge p)

/-- The positive Fourier mixture of the unnormalised angular sums. -/
theorem fourierMultiplier_hasSum (μ : Measure Circle) [IsFiniteMeasure μ] (A B θ : ℝ)
    (f : GasFull.Counts → ℂ) (F : Circle → ℂ)
    (h : ∀ φ : ℝ, HasSum (fun p : GasFull.Counts × GasFull.Counts =>
      f p.1 * GasFull.weight A B φ φ p) (F (Circle.exp φ))) :
    HasSum (fun p : GasFull.Counts × GasFull.Counts =>
      f p.1 * GasFull.weight A B θ θ p * fourierMultiplier μ (GasFull.totalCharge p))
      (∫ u, F (Circle.exp θ * u) ∂μ) := by
  let c := fun p : GasFull.Counts × GasFull.Counts => f p.1 * GasFull.weight A B θ θ p
  let H := fun p (u : Circle) => c p * ((u ^ GasFull.totalCharge p : Circle) : ℂ)
  have hc : Summable (fun p => ‖c p‖) := (h θ).summable.norm
  have hlim (u : Circle) : HasSum (fun p => H p u) (F (Circle.exp θ * u)) := by
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
    rw [← Circle.exp_add]
    refine (h (θ + φ)).congr_fun fun p => ?_
    dsimp [H, c]
    rw [mul_comm (φ : ℂ) Complex.I, ← Gas.weight_twist]
    unfold phaseExp
    ring
  have hs := hasSum_integral_of_dominated_convergence (μ := μ) (F := H)
    (fun p (_ : Circle) => ‖c p‖)
    (fun p => (show Continuous (H p) by exact continuous_const.mul (continuous_subtypeVal.comp (continuous_id.zpow _))).aestronglyMeasurable)
    (fun p => .of_forall fun u => le_of_eq (by simp [H]))
    (.of_forall fun _ => hc) (integrable_const _) (.of_forall hlim)
  simpa only [H, integral_const_mul, c, fourierMultiplier] using hs

theorem cos_exp_circle (φ : ℝ) : ((Circle.exp φ : Circle) : ℂ).re = Real.cos φ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]
theorem sin_exp_circle (φ : ℝ) : ((Circle.exp φ : Circle) : ℂ).im = Real.sin φ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]

/-- Positive tilt of the angular measure at finite total intensity. -/
def angularWeight (A B : ℝ) (t x : Circle) := Real.exp (2*(A+B)*phaseCos t x)

theorem pair_partition (A B φ : ℝ) :
    (partition A φ : ℂ) * (partition B φ : ℂ) =
      (Real.exp (2*(A+B)*((Circle.exp φ : Circle) : ℂ).re) : ℝ) := by
  rw [← Complex.ofReal_mul, T001_103.partition, T001_103.partition, ← Real.exp_add, cos_exp_circle]
  congr 2
  ring

theorem weightedNumerator_zero (μ : Measure Circle) [IsFiniteMeasure μ] (A B θ : ℝ) :
    weightedNumerator μ A B θ 0 = (∫ x, angularWeight A B (Circle.exp θ) x ∂μ : ℝ) := by
  have H := fourierMultiplier_hasSum μ A B θ (fun _ => 1)
    (fun z => (Real.exp (2*(A+B)*(z : ℂ).re) : ℝ)) (fun φ => by
      simpa only [one_mul, pair_partition] using GasFull.sum_weight A B φ φ)
  simpa only [weightedNumerator, pow_zero, one_mul, angularWeight, phaseCos,
    integral_complex_ofReal] using H.tsum_eq

theorem weightedNumerator_zero_ne (μ : Measure Circle) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (A B θ : ℝ) : weightedNumerator μ A B θ 0 ≠ 0 := by
  rw [weightedNumerator_zero]
  exact Complex.ofReal_ne_zero.mpr (laplaceZ_pos μ hμ (continuous_phaseCos _) _).ne'

theorem first_integral (μ : Measure Circle) [IsFiniteMeasure μ] (A B θ : ℝ) :
    weightedNumerator μ A B θ 1 =
      ((∫ x, angularWeight A B (Circle.exp θ) x * phaseSin (Circle.exp θ) x ∂μ : ℝ) : ℂ) *
        (2*A*Complex.I) := by
  let F := fun z : Circle =>
    (((Real.exp (2*(A+B)*(z : ℂ).re) * (z : ℂ).im : ℝ) : ℂ) * (2*A*Complex.I))
  have H := fourierMultiplier_hasSum μ A B θ (fun p => (charge p : ℂ)) F (fun φ => by
    have H := BesselKernel.product (full_first A φ) (full_sum B φ)
    have he : F (Circle.exp φ) =
        (((2*A*Real.sin φ : ℝ) : ℂ) * Complex.I * (partition A φ : ℂ)) * partition B φ := by
      unfold F
      rw [Complex.ofReal_mul, ← pair_partition, sin_exp_circle]
      push_cast
      ring
    rw [he]
    simpa only [GasFull.weight, mul_assoc] using H)
  simpa only [weightedNumerator, pow_one, F, integral_mul_const, integral_complex_ofReal,
    angularWeight, phaseSin, phaseCos] using H.tsum_eq

theorem second_integral (μ : Measure Circle) [IsFiniteMeasure μ] (A B θ : ℝ) :
    weightedNumerator μ A B θ 2 =
      (∫ x, (angularWeight A B (Circle.exp θ) x *
        (2*A*phaseCos (Circle.exp θ) x - (2*A*phaseSin (Circle.exp θ) x)^2)) ∂μ : ℝ) := by
  let F := fun z : Circle => ((Real.exp (2*(A+B)*(z : ℂ).re) *
    (2*A*(z : ℂ).re - (2*A*(z : ℂ).im)^2) : ℝ) : ℂ)
  have H := fourierMultiplier_hasSum μ A B θ (fun p => (charge p : ℂ)^2) F (fun φ => by
    have H := BesselKernel.product (full_second A φ) (full_sum B φ)
    have he : F (Circle.exp φ) =
        (((2*A*Real.cos φ-(2*A*Real.sin φ)^2 : ℝ) : ℂ) * (partition A φ : ℂ)) * partition B φ := by
      unfold F
      rw [Complex.ofReal_mul, ← pair_partition, cos_exp_circle, sin_exp_circle]
      ring
    rw [he]
    simpa only [GasFull.weight, mul_assoc] using H)
  simpa only [weightedNumerator, F, integral_complex_ofReal, angularWeight, phaseSin, phaseCos]
    using H.tsum_eq

/-- Normalized local charge moment under the Fourier multiplier. -/
def weightedMoment (μ : Measure Circle) (A B θ : ℝ) (n : ℕ) : ℂ :=
  weightedNumerator μ A B θ n / weightedNumerator μ A B θ 0

theorem weightedMoment_first (μ : Measure Circle) [IsFiniteMeasure μ] (A B θ : ℝ) :
    weightedMoment μ A B θ 1 =
      (2*A*laplaceMoment μ (phaseCos (Circle.exp θ)) (2*(A+B)) (phaseSin (Circle.exp θ)) : ℝ) *
        Complex.I := by
  rw [weightedMoment, first_integral, weightedNumerator_zero]
  unfold laplaceMoment angularWeight
  push_cast
  ring

theorem weightedMoment_second (μ : Measure Circle) [IsFiniteMeasure μ] (A B θ : ℝ) :
    weightedMoment μ A B θ 2 =
      (2*A*laplaceMoment μ (phaseCos (Circle.exp θ)) (2*(A+B)) (phaseCos (Circle.exp θ)) -
        4*A^2*laplaceMoment μ (phaseCos (Circle.exp θ)) (2*(A+B))
          (fun x => phaseSin (Circle.exp θ) x ^ 2) : ℝ) := by
  let t := Circle.exp θ
  let w := angularWeight A B t
  have hw : Continuous w := by unfold w angularWeight; fun_prop
  have eqn (x : Circle) : w x * (2*A*phaseCos t x - (2*A*phaseSin t x)^2) =
      (2*A)*(w x * phaseCos t x) - (4*A^2)*(w x * phaseSin t x^2) := by ring
  rw [weightedMoment, second_integral, weightedNumerator_zero, ← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  change (∫ x, w x * (2*A*phaseCos t x - (2*A*phaseSin t x)^2) ∂μ) / (∫ x, w x ∂μ) =
    2*A*((∫ x, w x * phaseCos t x ∂μ)/(∫ x, w x ∂μ)) -
      4*A^2*((∫ x, w x * phaseSin t x^2 ∂μ)/(∫ x, w x ∂μ))
  simp_rw [eqn]
  rw [integral_sub (intCont μ (by fun_prop)) (intCont μ (by fun_prop)),
    integral_const_mul, integral_const_mul]
  ring

theorem weighted_raw_eq_mixture (μ : Measure Circle) [IsFiniteMeasure μ]
    (c B θ : ℝ) {v : ℝ} (hv : 0 < v) :
    weightedMoment μ (c*v) B θ 2 / (v : ℂ) =
      mixtureRaw μ (Circle.exp θ) c v (2*(c*v+B)) := by
  rw [weightedMoment_second, ← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  unfold mixtureRaw
  field_simp

theorem weighted_connected_eq_mixture (μ : Measure Circle) [IsFiniteMeasure μ]
    (c B θ : ℝ) {v : ℝ} (hv : 0 < v) :
    (weightedMoment μ (c*v) B θ 2 - weightedMoment μ (c*v) B θ 1 ^ 2) / (v : ℂ) =
      mixtureConnected μ (Circle.exp θ) c v (2*(c*v+B)) := by
  rw [weightedMoment_first, weightedMoment_second, mul_pow _ Complex.I, Complex.I_sq, mul_neg_one,
    sub_neg_eq_add, ← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  unfold mixtureConnected
  field_simp
  ring

end LeanHEP.Topics.StrongCP.Extensions.T001_196
end

namespace LeanHEP.Topics.StrongCP.Extensions.T001_196

open MeasureTheory Filter Set Topology

/-- Agreement for the actual four-count gas with a Fourier multiplier of a finite
positive measure. The unweighted fixed-sector value is 2κ, and weighting a fixed
sector preserves it whenever its multiplier is nonzero. -/
theorem weighted_gas_connected_limit_iff (μ : Measure Circle) [IsFiniteMeasure μ] (hn : μ ≠ 0)
    {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) (θ : ℝ) :
    Tendsto (fun B => (weightedMoment μ (κ*V) B θ 2 - weightedMoment μ (κ*V) B θ 1 ^ 2) / (V : ℂ))
      atTop (𝓝 ((2*κ : ℝ) : ℂ)) ↔ (Circle.exp θ)⁻¹ ∈ μ.support := by
  simp_rw [weighted_connected_eq_mixture μ κ _ θ hV]
  rw [← mixtureConnected_tendsto_iff μ hn _ hκ hV]
  constructor
  · intro h
    have H := (Complex.continuous_re.tendsto _).comp h
    have back : Tendsto (fun r : ℝ => r / 2 - κ*V) atTop atTop := by
      have hdiv : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
        Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(κ*V)) hdiv
    have H' := H.comp back
    simpa only [Function.comp_def, Complex.ofReal_re, show ∀ r : ℝ, 2 * (κ*V + (r/2 - κ*V)) = r
      from fun r => by ring] using H'
  · intro h
    have forward : Tendsto (fun B : ℝ => 2 * (κ*V+B)) atTop atTop :=
      (tendsto_atTop_add_const_left atTop (κ*V) (tendsto_id : Tendsto (fun B : ℝ => B) atTop atTop)).const_mul_atTop (by norm_num)
    exact (Complex.continuous_ofReal.tendsto _).comp (h.comp forward)

/-- For a nonzero finite positive Fourier measure, full support is necessary and
sufficient for agreement of the connected value at every real angle. -/
theorem weighted_gas_all_angles_iff (μ : Measure Circle) [IsFiniteMeasure μ] (hn : μ ≠ 0)
    {κ V : ℝ} (hκ : 0 < κ) (hV : 0 < V) :
    (∀ θ, Tendsto (fun B => (weightedMoment μ (κ*V) B θ 2 -
      weightedMoment μ (κ*V) B θ 1 ^ 2) / (V : ℂ)) atTop (𝓝 ((2*κ : ℝ) : ℂ))) ↔
      μ.support = Set.univ := by
  simp_rw [weighted_gas_connected_limit_iff μ hn hκ hV]
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨θ, he⟩ := Circle.exp_surjective x⁻¹
    simpa [he] using h θ
  · intro h θ
    simp [h]

def orderAgreement_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_196.Gas.order_agreement_iff"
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

def fullSupport_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_196.weighted_gas_all_angles_iff"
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

end LeanHEP.Topics.StrongCP.Extensions.T001_196
