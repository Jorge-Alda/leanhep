import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_126
import LeanHEP.Topics.StrongCP.Extensions.T001_127

/-!
# Integrating the coincident count insertion (T001-133)

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L1112–1151, L1872–1912.
At L1901 the paper asks how the two calculations are related. We work entrywise
in the independent product model of T001-126. We take real scale c |z| and
absorb the count sign into θ + π. In particular we do not differentiate a
fluctuation determinant or identify the free propagator with a mass derivative.
The coincident scalar overlaps and the scalar free term are model inputs.
For a grading squaring to one, T001_126.chiral_coefficients_iff gives the
projectors used below. Their scalar coefficients are specified even if one
projector vanishes.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

open Filter Topology MeasureTheory LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open scoped ComplexConjugate

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_133
open T001_97 T001_102 T001_115 T001_126

section Overlap

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Either of the marked one-body moment equations for a constant weight w,
mass factor u and a real overlap row f. V is the volume. -/
def moment (μ : Measure X) (V : ℝ) (w u : ℂ) (f : X → ℝ) (H : ℝ) : Prop :=
  (∫ x, w * ((f x : ℂ) / u) ∂μ) = w * V * ((H : ℂ) / V / u)

/-- For V > 0 and nonzero weight and mass factor the moment condition is
equivalent to row normalization. This holds for signed integrable rows too. -/
theorem moment_iff {V : ℝ} (hV : 0 < V) {w u : ℂ} (hw : w ≠ 0) (hu : u ≠ 0)
    {f : X → ℝ} (_hf : Integrable f μ) (H : ℝ) :
    moment μ V w u f H ↔ (∫ x, f x ∂μ) = H := by
  have v := Complex.ofReal_ne_zero.mpr hV.ne'
  rw [moment, integral_const_mul, integral_div, integral_complex_ofReal,
    show w * V * ((H : ℂ) / V / u) = w * ((H : ℂ) / u) by field_simp,
    mul_right_inj' hw, div_left_inj₀ hu, Complex.ofReal_inj]

/-- A zero weight carries no information about the overlap. -/
theorem zero_weight {V : ℝ} (_hV : 0 < V) {u : ℂ} (_hu : u ≠ 0)
    {f : X → ℝ} (_hf : Integrable f μ) (H : ℝ) : moment μ V 0 u f H := by
  simp [moment]

/-- On a space of finite positive volume, with nonzero weights and mass
factors, unrelated nonnegative rows can attain a common target on either side alone. Here H = V and the rows are 1 and 0. -/
theorem independent_rows [IsFiniteMeasure μ] (hV : 0 < μ.real Set.univ)
    {w v u t : ℂ} (hw : w ≠ 0) (hv : v ≠ 0) (hu : u ≠ 0) (ht : t ≠ 0) :
    let V := μ.real Set.univ
    (moment μ V w u (fun _ => 1) V ∧ ¬ moment μ V v t (fun _ => 0) V) ∧
    (moment μ V v t (fun _ => 1) V ∧ ¬ moment μ V w u (fun _ => 0) V) := by
  dsimp only
  rw [moment_iff hV hw hu (integrable_const _), moment_iff hV hv ht (integrable_const _),
    moment_iff hV hv ht (integrable_const _), moment_iff hV hw hu (integrable_const _)]
  simp [integral_const, hV.ne]

/-- For positive V, nonzero weights and mass factors, the moment equations
are equivalent for integrable profiles related by a measure-preserving change of centres. -/
theorem same_row {V : ℝ} (hV : 0 < V) {w v u t : ℂ} (hw : w ≠ 0) (hv : v ≠ 0)
    (hu : u ≠ 0) (ht : t ≠ 0) {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {e : X ≃ᵐ X} (he : MeasurePreserving e μ μ) (h : ∀ x, g x = f (e x)) (H : ℝ) :
    moment μ V w u f H ↔ moment μ V v t g H := by
  rw [moment_iff hV hw hu hf, moment_iff hV hv ht hg, funext h, he.integral_comp' f]

/-- On a periodic box take e x to be the volume-preserving translation
and reflection u ↦ x − u. Each normalized profile then has row integral one. -/
theorem periodic_row {f : X → ℝ} (_hf : Integrable f μ) (_hn : 0 ≤ f)
    (h1 : (∫ u, f u ∂μ) = 1) (e : X → X ≃ᵐ X) (he : ∀ x, MeasurePreserving (e x) μ μ)
    (x : X) : (∫ u, f (e x u) ∂μ) = 1 :=
  ((he x).integral_comp' f).trans h1

/-- On an open box D the deficit of a normalized ambient row is the
overlap outside D. This uses the actual restriction of the measure. -/
theorem open_row {D : Set X} (hD : MeasurableSet D) {f : X → ℝ}
    (hf : Integrable f μ) (hn : 0 ≤ f) (h1 : (∫ u, f u ∂μ) = 1) :
    (∫ u in D, f u ∂μ) = 1 - ∫ u in Dᶜ, f u ∂μ ∧
    (∫ u in D, f u ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (integral_add_compl hD hf).trans h1
  exact ⟨eq_sub_of_add_eq h, integral_nonneg hn,
    (le_add_of_nonneg_right (integral_nonneg hn)).trans_eq h⟩

/-- Integrated deficit for normalized translates, with x and the centres
in the same box. The exterior integral need only be measurable and integrable
on the box as a function of x. -/
theorem box_deficit {D : Set X} (hD : MeasurableSet D) [IsFiniteMeasure (μ.restrict D)]
    {K : X → X → ℝ} (hf : ∀ x, Integrable (K x) μ) (hn : ∀ x, 0 ≤ K x)
    (h1 : ∀ x, (∫ u, K x u ∂μ) = 1)
    (hout : Integrable (fun x => ∫ u in Dᶜ, K x u ∂μ) (μ.restrict D)) :
    (∫ x in D, ∫ u in D, K x u ∂μ ∂μ) =
      (μ.restrict D).real Set.univ - ∫ x in D, ∫ u in Dᶜ, K x u ∂μ ∂μ := by
  have h (x : X) := (open_row hD (hf x) (hn x) (h1 x)).1
  simp_rw [h]
  rw [integral_sub (integrable_const 1) hout, integral_const, smul_eq_mul, mul_one]

/-- On a finite measure space, joint integrability and almost-everywhere
column normalization give the integrated periodic value without fixing each row. -/
theorem column_normalized [IsFiniteMeasure μ] {K : X → X → ℝ}
    (hk : Integrable (Function.uncurry K) (μ.prod μ))
    (hcol : ∀ᵐ u ∂μ, (∫ x, K x u ∂μ) = 1) :
    (∫ x, ∫ u, K x u ∂μ ∂μ) = μ.real Set.univ := by
  rw [integral_integral_swap hk, integral_congr_ae hcol, integral_const, smul_eq_mul, mul_one]

variable [IsFiniteMeasure μ]

/-- Ai:2020ptm#ASSUMP-02 and #EQ-02. One constant product weight with
a real overlap row supplies the unmarked and marked inputs of count_bessel.
The result is parameterized by the phase q and by the complex denominator u. -/
theorem row_inputs (hV : 0 < μ.real Set.univ) {y q u : ℂ} (hy : y ≠ 0)
    (hq : q ≠ 0) (hu : u ≠ 0) {f : X → ℝ} (hf : Integrable f μ)
    {H : ℝ} (h : (∫ x, f x ∂μ) = H) :
    let V : ℂ := ↑(μ.real Set.univ)
    Integrable (fun _ => y * q) μ ∧
    Integrable (fun x => y * q * ((f x : ℂ) / u)) μ ∧
    (∫ _x, y * q ∂μ) = y * V * q ∧
    (∫ x, y * q * ((f x : ℂ) / u) ∂μ) = y * V * q * ((H : ℂ) / V / u) := by
  dsimp only
  have hf' : Integrable (fun x => (f x : ℂ)) μ := hf.ofReal (𝕜 := ℂ)
  have hm := (hf'.div_const u).const_mul (y * q)
  refine ⟨integrable_const (y * q), hm, ?_, ?_⟩
  · rw [integral_const, Complex.real_smul]
    ring
  · rw [mul_right_comm y (μ.real Set.univ : ℂ) q]
    exact (moment_iff hV (mul_ne_zero hy hq) hu hf H).2 h

/-- Both one-body moment equations for the weights c m q and c m / q.
The two nonnegative rows can differ, provided their integrals coincide. -/
theorem count_rows {m : ℝ} (hm : 0 < m) (hV : 0 < μ.real Set.univ) {c : ℝ} (hc : 0 < c)
    (α θ : ℝ) {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (_nf : 0 ≤ f) (_ng : 0 ≤ g) {H : ℝ}
    (hP : (∫ u, f u ∂μ) = H) (hQ : (∫ u, g u ∂μ) = H) :
    let y : ℂ := ↑(c * m)
    let q := twist α θ
    let V : ℂ := ↑(μ.real Set.univ)
    let z := (m : ℂ) * Complex.exp (Complex.I * α)
    (∫ u, y * q * ((f u : ℂ) / z) ∂μ) = y * V * q * ((H : ℂ) / V / z) ∧
    (∫ u, y * q⁻¹ * ((g u : ℂ) / conj z) ∂μ) = y * V * q⁻¹ * ((H : ℂ) / V / conj z) := by
  intro y q V z
  have hy : y ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hc hm).ne'
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hm.ne') (Complex.exp_ne_zero _)
  have ht := twist_ne_zero α θ
  exact ⟨(row_inputs hV hy ht hz hf hP).2.2.2,
    (row_inputs hV hy (inv_ne_zero ht) (show conj z ≠ 0 by simpa using hz) hg hQ).2.2.2⟩

/-- Ai:2020ptm#ASSUMP-02 and #EQ-02. In the independent product model
the unmarked and marked moment inputs of count_bessel follow from constant
weights and equal integrals of the two nonnegative integrable rows. The
volume, mass and proportionality constant are positive. -/
theorem count_series {R : Type*} [Ring R] [Algebra ℂ R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousSMul ℂ R] (G : R)
    {m : ℝ} (hm : 0 < m) (hV : 0 < μ.real Set.univ) {c : ℝ} (hc : 0 < c)
    (α θ : ℝ) (S : ℂ) {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (_nf : 0 ≤ f) (_ng : 0 ≤ g) {H : ℝ}
    (hP : (∫ u, f u ∂μ) = H) (hQ : (∫ u, g u ∂μ) = H) (d : ℤ) :
    let y : ℂ := ↑(c * m)
    let w : X → ℂ := fun _ => y * twist α θ
    let v : X → ℂ := fun _ => y * (twist α θ)⁻¹
    let h := fun u => (f u : ℂ) / (m * Complex.exp (Complex.I * α))
    let l := fun u => (g u : ℂ) / (m * Complex.exp (-(Complex.I * α)))
    HasSum (fun k => chi G
        (countIntegral μ w (fun _ => 0) v l S (T001_92.instantonPair d k))
        (countIntegral μ w h v (fun _ => 0) S (T001_92.instantonPair d k)))
      (sectorCorr G H S y (μ.real Set.univ) m α θ d) := by
  intro y w v h l
  have hy : y ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hc hm).ne'
  have hu := Complex.ofReal_ne_zero.mpr hm.ne'
  have ht := twist_ne_zero α θ
  obtain ⟨hw, hh, ea, eP⟩ := row_inputs hV hy ht
    (mul_ne_zero hu (Complex.exp_ne_zero (Complex.I * α))) hf hP
  obtain ⟨hv, hl, eb, eQ⟩ := row_inputs hV hy (inv_ne_zero ht)
    (mul_ne_zero hu (Complex.exp_ne_zero (-(Complex.I * α)))) hg hQ
  exact count_bessel G H S y (Complex.ofReal_ne_zero.mpr hV.ne') hm.ne' α θ
    (w := w) (h := h) (v := v) (g := l) hw hh hv hl ea eb eP eQ d

end Overlap

section Mass

/-- Linear dependence on the modulus, expressed in the squared modulus. -/
def scale (c r : ℝ) : ℝ := c * √r

lemma scale_at (c : ℝ) (z : ℂ) : scale c (Complex.normSq z) = c * ‖z‖ := by
  rw [scale, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma scale_deriv (c : ℝ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (scale c) (c / (2 * ‖z‖)) (Complex.normSq z) := by
  have h := (((hasDerivAt_id' (Complex.normSq z)).sqrt (Complex.normSq_pos.mpr hz).ne').const_mul c)
  rw [show √(Complex.normSq z) = ‖z‖ by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)], ← mul_div_assoc, mul_one] at h
  exact h

lemma phase_twist (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    phase (θ + Real.pi) z = twist z.arg θ := by
  rw [phase_shift_pi, phase_eq θ hz, phaseExp, twist, Complex.ofReal_add,
    add_comm (θ : ℂ), mul_neg_one]

/-- At fixed θ the first weight is proportional to z and the second to its
conjugate. The sign per count shifts the angle in the derivative calculation. -/
theorem weights (c θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    let y : ℂ := ↑(c * ‖z‖)
    y * twist z.arg θ = -c * phaseExp θ * z ∧
    y * (twist z.arg θ)⁻¹ = -c * conj (phaseExp θ) * conj z := by
  intro y
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : y * phase (θ + Real.pi) z = -c * phaseExp θ * z := by
    rw [phase_shift_pi, phase]
    dsimp [y]
    push_cast
    field_simp
  rw [← phase_twist θ hz, ← phase_star]
  refine ⟨he, ?_⟩
  have h := congrArg (starRingEnd ℂ) he
  simpa only [map_mul, map_neg, Complex.conj_ofReal, y] using h

/-- One term of partition before dividing by the finite sum. -/
def Z (c θ V : ℝ) (d : ℤ) (z : ℂ) : ℂ :=
  phase (θ + Real.pi) z ^ d * ↑(besselI d (2 * scale c (Complex.normSq z) * V))

lemma real_argument (c V : ℝ) (z : ℂ) (d : ℤ) :
    besselIC d (2 * ((↑(c * ‖z‖) : ℂ) * V)) =
      ↑(besselI d (2 * scale c (Complex.normSq z) * V)) := by
  rw [scale_at, ← besselIC_ofReal]
  push_cast
  ring_nf

theorem sector_partition (c θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0) :
    sectorZ (↑(c * ‖z‖)) V z.arg θ d = Z c θ V d z := by
  rw [sectorZ, Z, phase_twist θ hz, real_argument]

lemma Z_line (c θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    HasDerivAt (fun t => Z c θ V d (line z v t))
      (sectorSlope (θ + Real.pi) z (c / (2 * ‖z‖)) V
        (2 * scale c (Complex.normSq z) * V) v d) 0 := by
  have hd := (phase_pow_line (θ + Real.pi) d hz v).fun_mul (radial_line (scale_deriv c hz) v d V)
  rw [line_zero, mul_assoc (phase _ z ^ d), mul_assoc (phase _ z ^ d), ← mul_add] at hd
  simpa only [Z, sectorSlope, mul_assoc] using hd

lemma polar_inv {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (-(Complex.I * z.arg)) = (‖z‖ : ℂ) / z := by
  rw [Complex.exp_neg, eq_div_iff hz, mul_comm Complex.I]
  calc
    _ = (Complex.exp (↑z.arg * Complex.I))⁻¹ *
        (↑‖z‖ * Complex.exp (↑z.arg * Complex.I)) := by rw [Complex.norm_mul_exp_arg_mul_I]
    _ = _ := by field_simp

/-- Ai:2020ptm#EQ-12, CPlimits.tex L1872–1898. The phase derivative and
radial derivative at fixed θ combine into the d − 1 shift. No division by Z. -/
theorem right_sector (c θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0) :
    wirtinger (Z c θ V d) z =
      V * (twist z.arg θ ^ d * (c * Complex.exp (-(Complex.I * z.arg)) *
        besselIC (d - 1) (2 * ((↑(c * ‖z‖) : ℂ) * V)))) := by
  change (deriv (fun t => Z c θ V d (line z 1 t)) 0 -
    Complex.I * deriv (fun t => Z c θ V d (line z Complex.I t)) 0) / 2 = _
  rw [(Z_line c θ V d hz 1).deriv, (Z_line c θ V d hz Complex.I).deriv,
    sector_identity hz, T001_127.order_mul, phase_twist θ hz, polar_inv hz, real_argument]
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have he : conj z = (‖z‖ : ℂ) ^ 2 / z := (eq_div_iff hz).2 (Complex.conj_mul' z)
  rw [he, scale_at, avg]
  push_cast
  field_simp
  ring

lemma bar_conj (F : ℂ → ℂ) (z : ℂ) :
    barWirtinger (fun x => conj (F x)) z = conj (wirtinger F z) := by
  have hd (v : ℂ) : deriv (fun t : ℝ => conj (F (z + ↑t * v))) 0 =
      conj (deriv (fun t : ℝ => F (z + ↑t * v)) 0) := by
    change deriv (fun t : ℝ => star (F (z + ↑t * v))) 0 =
      star (deriv (fun t : ℝ => F (z + ↑t * v)) 0)
    rw [deriv.star]
  rw [barWirtinger, hd, hd, wirtinger, map_div₀, map_sub, map_mul, Complex.conj_I]
  simp [map_ofNat]

/-- Conjugation also reverses the integer sector. The left coefficient
therefore uses d + 1 in the original sector. -/
theorem left_sector (c θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0) :
    barWirtinger (Z c θ V d) z =
      V * (twist z.arg θ ^ d * (c * Complex.exp (Complex.I * z.arg) *
        besselIC (d + 1) (2 * ((↑(c * ‖z‖) : ℂ) * V)))) := by
  have he : Z c θ V d = fun w => conj (Z c θ V (-d) w) := by
    funext w
    rw [Z, Z, map_mul, map_zpow₀, phase_star, inv_zpow, zpow_neg, inv_inv,
      Complex.conj_ofReal, SmallVolumeConverse.besselI_neg]
  rw [he, bar_conj, right_sector c θ V (-d) hz, real_argument, real_argument,
    ← phase_twist θ hz, map_mul, map_mul, map_mul, map_mul, map_zpow₀, phase_star,
    inv_zpow, zpow_neg, inv_inv, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I,
    show -d - 1 = -(d + 1) by omega, SmallVolumeConverse.besselI_neg]
  simp

end Mass

section Comparison

variable {R : Type*} [Ring R] [Algebra ℂ R] {z : ℂ} {V : ℝ}

/-- Coefficient with free term S, overlap H, weight A and positive derivative B. -/
def component (V : ℝ) (H S A B : ℂ) : ℂ := S * A + H / V * B

/-- The order of the fields in chi is left, then right. Here the propagator
coefficient carries a plus sign. The insertion defined at L1873 uses minus. -/
theorem sector_components (G : R) (c θ : ℝ) (hV : 0 < V) (hz : z ≠ 0) (d : ℤ)
    (H S : ℂ) :
    sectorCorr G H S (↑(c * ‖z‖)) V ‖z‖ z.arg θ d =
      chi G
        (component V H S (Z c θ V d z) (barWirtinger (Z c θ V d) z))
        (component V H S (Z c θ V d z) (wirtinger (Z c θ V d) z)) := by
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hv := Complex.ofReal_ne_zero.mpr hV.ne'
  rw [sectorCorr, ← chi_same G, smul_chi, chi_add, smul_chi, left_sector c θ V d hz,
    right_sector c θ V d hz, ← sector_partition c θ V d hz, sectorZ, component, component]
  congr 1 <;> push_cast <;> field_simp <;> ring

/-- Integration of either coefficient in the coincident argument x for
integrable overlap and free term on a space of finite positive volume.
Use sector_components with A = Z and B the corresponding derivative.
For H = 1 the multiplier of B is one. For the box of box_deficit it
is one minus the exterior overlap divided by the volume. -/
theorem integrated_component {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hV : 0 < μ.real Set.univ) {H : X → ℝ} {S : X → ℂ}
    (hH : Integrable H μ) (hS : Integrable S μ) (A B : ℂ) :
    let V := μ.real Set.univ
    let loss := V - ∫ x, H x ∂μ
    (∫ x, component V (H x) (S x) A B ∂μ) =
      (∫ x, S x ∂μ) * A + (1 - (loss : ℂ) / V) * B := by
  intro V loss
  have hv : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have hc : Integrable (fun x => (H x : ℂ)) μ := hH.ofReal (𝕜 := ℂ)
  unfold component
  rw [integral_add (hS.mul_const A) ((hc.div_const (V : ℂ)).mul_const B),
    integral_mul_const, integral_mul_const, integral_div, integral_complex_ofReal]
  unfold loss
  push_cast
  field_simp
  ring

lemma cutoff_Z (c θ V : ℝ) (N : ℕ) (hz : z ≠ 0) :
    truncZ N (↑(c * ‖z‖)) V z.arg θ = partition (scale c) (θ + Real.pi) (N + 1) V z := by
  rw [truncZ, partition, strictWindow_succ]
  exact Finset.sum_congr rfl fun d _ => sector_partition c θ V d hz

lemma sum_Z (c θ V : ℝ) (N : ℕ) (z : ℂ) :
    (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Z c θ V d z) =
      partition (scale c) (θ + Real.pi) (N + 1) V z := by
  rw [partition, strictWindow_succ]
  rfl

lemma sum_deriv (c θ V : ℝ) (N : ℕ) (hz : z ≠ 0) (v : ℂ) :
    (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      deriv (fun t => Z c θ V d (line z v t)) 0) =
      deriv (fun t => partition (scale c) (θ + Real.pi) (N + 1) V (line z v t)) 0 := by
  rw [(partition_line hz (scale_deriv c hz) (θ + Real.pi) (N + 1) V v).deriv,
    strictWindow_succ]
  exact Finset.sum_congr rfl fun d _ => (Z_line c θ V d hz v).deriv

lemma sum_right (c θ V : ℝ) (N : ℕ) (hz : z ≠ 0) :
    (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), wirtinger (Z c θ V d) z) =
      wirtinger (partition (scale c) (θ + Real.pi) (N + 1) V) z := by
  have h := sum_deriv c θ V N hz
  unfold line at h
  unfold wirtinger
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, h, h]

lemma sum_left (c θ V : ℝ) (N : ℕ) (hz : z ≠ 0) :
    (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), barWirtinger (Z c θ V d) z) =
      barWirtinger (partition (scale c) (θ + Real.pi) (N + 1) V) z := by
  have h := sum_deriv c θ V N hz
  unfold line at h
  unfold barWirtinger
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, h, h]

/-- Ai:2020ptm#EQ-12, L1872–1905. The inclusive cutoff N corresponds to
the strict cutoff N + 1. For the spacetime average use H = ∫ h / V and
S = ∫ S₀ / V for integrable data and V > 0, as proved in averaged_cutoff. -/
theorem finite_comparison (G : R) (c θ : ℝ) (hV : 0 < V) (hz : z ≠ 0) (N : ℕ)
    (hZ : partition (scale c) (θ + Real.pi) (N + 1) V z ≠ 0) (H S : ℂ) :
    normCorr G N H S (↑(c * ‖z‖)) V ‖z‖ z.arg θ =
      chi G (S - H * leftInsertion (scale c) (θ + Real.pi) z (N + 1) V)
        (S - H * rightInsertion (scale c) (θ + Real.pi) z (N + 1) V) := by
  have hv := Complex.ofReal_ne_zero.mpr hV.ne'
  rw [normCorr, cutoff_Z c θ V N hz, Finset.sum_congr rfl
    (fun d _ => sector_components G c θ hV hz d H S), chi_sum, smul_chi]
  unfold component
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_Z, sum_left c θ V N hz, sum_right c θ V N hz,
    leftInsertion, rightInsertion]
  congr 1 <;> field_simp <;> ring

/-- Integrate each scalar coefficient, sum over sectors and divide by
volume and total partition function. S may depend on the insertion point.
The result keeps its mean separate from both mass insertions. -/
theorem averaged_cutoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (G : R) (c θ : ℝ) (hz : z ≠ 0) (N : ℕ)
    (hV : 0 < μ.real Set.univ)
    (hZ : partition (scale c) (θ + Real.pi) (N + 1) (μ.real Set.univ) z ≠ 0)
    {H : X → ℝ} {S : X → ℂ} (hH : Integrable H μ) (hS : Integrable S μ) :
    let V := μ.real Set.univ
    let A := (↑(∫ x, H x ∂μ) : ℂ) / V
    let F := (∫ x, S x ∂μ) / V
    let C := fun d B => (∫ x, component V (H x) (S x) (Z c θ V d z) B ∂μ) / V
    (truncZ N (↑(c * ‖z‖)) V z.arg θ)⁻¹ •
      (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), chi G
        (C d (barWirtinger (Z c θ V d) z)) (C d (wirtinger (Z c θ V d) z))) =
      chi G (F - A * leftInsertion (scale c) (θ + Real.pi) z (N + 1) V)
        (F - A * rightInsertion (scale c) (θ + Real.pi) z (N + 1) V) := by
  intro V A F C
  have hv : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  have he (d : ℤ) (B : ℂ) : C d B = component V A F (Z c θ V d z) B := by
    unfold C
    rw [integrated_component hV hH hS]
    dsimp only [V, A, F, component] at hv ⊢
    push_cast
    field_simp
    ring
  rw [← finite_comparison G c θ hV hz N hZ A F, normCorr]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [he, he, sector_components G c θ hV hz]

end Comparison

section Limits

variable {R : Type*} [Ring R] [Algebra ℂ R]

lemma norm_affine (G : R) (N : ℕ) (H S y V : ℂ) (m α θ : ℝ)
    (hZ : truncZ N y V α θ ≠ 0) :
    S • (1 : R) + H • normCorr G N 1 0 y V m α θ = normCorr G N H S y V m α θ := by
  rw [normCorr_eq G N 1 0 y V m α θ hZ, normCorr_eq G N H S y V m α θ hZ,
    ← chi_same G, smul_chi, chi_add]
  congr 1 <;> ring

lemma limit_affine (G : R) (N : ℕ) (H S y : ℂ) (m α θ : ℝ) :
    S • (1 : R) + H • volumeLimit G 1 0 y m α θ N = volumeLimit G H S y m α θ N := by
  unfold volumeLimit regularLimit exceptionalLimit
  split_ifs <;> rw [zero_smul, zero_add, smul_smul, ← mul_assoc, mul_one_div]

variable [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]

/-- At fixed cutoff, the overlap may approach its limit arbitrarily slowly.
Only the unit-overlap, zero-free-term limit and eventual nonvanishing are used. -/
lemma variable_of_unit (G : R) (N : ℕ) {H : ℝ → ℂ} {h : ℂ} (hH : Tendsto H atTop (𝓝 h))
    (S y : ℂ) (m α θ : ℝ) (V : ℝ → ℂ)
    (hu : (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
      Tendsto (fun x => normCorr G N 1 0 y (V x) m α θ) atTop
        (𝓝 (volumeLimit G 1 0 y m α θ N))) :
    (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
    Tendsto (fun x => normCorr G N (H x) S y (V x) m α θ) atTop
      (𝓝 (volumeLimit G h S y m α θ N)) := by
  have ht := (hH.smul hu.2).const_add (S • (1 : R))
  rw [limit_affine] at ht
  exact ⟨hu.1, ht.congr' (hu.1.mono fun x hx => norm_affine G N (H x) S y (V x) m α θ hx)⟩

/-- This covers the regulated rays of T001-102 including cutoffs with
a cancelling phase sum. The tilt stays fixed strictly inside the right half-plane. -/
theorem variable_ray (G : R) (N : ℕ) {H : ℝ → ℂ} {h : ℂ} (hH : Tendsto H atTop (𝓝 h))
    (S y : ℂ) {m : ℝ} (_hm : 0 < m) (α θ : ℝ) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    {V : ℝ → ℂ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (hV : ∀ x, 2 * (y * V x) = ray φ (ρ x)) :
    (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
    Tendsto (fun x => normCorr G N (H x) S y (V x) m α θ) atTop
      (𝓝 (volumeLimit G h S y m α θ N)) :=
  variable_of_unit G N hH S y m α θ V (tendsto_normCorr_of_ray G N 1 0 y m α θ hφ hρ hV)

/-- Positive real volumes. Even if the leading phase sum cancels, the
denominator is eventually nonzero and the same exceptional value applies. -/
theorem variable_volume (G : R) (N : ℕ) {H : ℝ → ℂ} {h : ℂ} (hH : Tendsto H atTop (𝓝 h))
    (S : ℂ) {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (α θ : ℝ) :
    (∀ᶠ V : ℝ in atTop, truncZ N (↑(c * m)) V α θ ≠ 0) ∧
    Tendsto (fun V : ℝ => normCorr G N (H V) S (↑(c * m)) V m α θ) atTop
      (𝓝 (volumeLimit G h S (↑(c * m)) m α θ N)) :=
  variable_of_unit G N hH S _ m α θ (fun V => ↑V)
    (tendsto_normCorr_euclidean G N 1 0 m α θ (mul_pos hc hm))

/-- Removing the cutoff first also has an eventually nonzero denominator.
Here the full generating series has a nonzero exponential as its sum. -/
theorem variable_cutoff (G : R) {H : ℝ → ℂ} {h : ℂ} (hH : Tendsto H atTop (𝓝 h))
    (S : ℂ) {c m : ℝ} (_hc : 0 < c) (_hm : 0 < m) (α θ : ℝ) :
    (∀ V : ℝ, 0 < V → ∀ᶠ N in atTop, truncZ N (↑(c * m)) V α θ ≠ 0) ∧
    IteratedLimit (fun (V : ℝ) N => normCorr G N (H V) S (↑(c * m)) V m α θ)
      atTop atTop (sumFirstValue G h S (↑(c * m)) m θ) := by
  constructor
  · intro V _
    have ht : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
      refine tendsto_atTop_finset_of_monotone
        (fun a b hab => Finset.Icc_subset_Icc (by omega) (by omega))
        (fun d => ⟨d.natAbs, ?_⟩)
      rw [Finset.mem_Icc]
      omega
    exact ((hasSum_all_Z (↑(c * m)) V α θ).comp ht).eventually_ne (Complex.exp_ne_zero _)
  · refine ⟨fun V => sumFirstValue G (H V) S (↑(c * m)) m θ,
      Eventually.of_forall fun V => tendsto_normCorr_cutoff G (H V) S _ V m α θ, ?_⟩
    unfold sumFirstValue
    simp_rw [sub_eq_add_neg, ← neg_smul]
    exact (((hH.div_const (m : ℂ)).mul_const (↑(c * m) : ℂ)).neg.smul_const
      (chiralPhase G (-θ))).const_add _

/-- Classification of the other order for the actual varying overlap.
If it tends to zero every limit is the free term. Otherwise every cutoff
must be regular for an outer limit to exist. -/
theorem variable_volume_iff [Nontrivial R] [T2Space R] {G : R} (hG : G * G = 1)
    {H : ℝ → ℂ} {h : ℂ} (hH : Tendsto H atTop (𝓝 h)) (S : ℂ)
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (α θ : ℝ) (L : R) :
    IteratedLimit (fun N (V : ℝ) => normCorr G N (H V) S (↑(c * m)) V m α θ)
      atTop atTop L ↔
    (h = 0 ∨ ∀ N, dirichletSum N (twist α θ) ≠ 0) ∧
      L = regularLimit G h S (↑(c * m)) m α := by
  have inner (N : ℕ) := (variable_volume G N hH S hc hm α θ).2
  have he (hr : h = 0 ∨ ∀ N, dirichletSum N (twist α θ) ≠ 0) (N : ℕ) :
      volumeLimit G h S (↑(c * m)) m α θ N = regularLimit G h S (↑(c * m)) m α := by
    rcases hr with rfl | hr
    · simp [volumeLimit_zero, regularLimit]
    · exact volumeLimit_of_regular G h S _ m α θ (hr N)
  constructor
  · rintro ⟨g, hg, hl⟩
    have ht : Tendsto (volumeLimit G h S (↑(c * m)) m α θ) atTop (𝓝 L) :=
      hl.congr' (hg.mono fun N hN => tendsto_nhds_unique hN (inner N))
    have hr : h = 0 ∨ ∀ N, dirichletSum N (twist α θ) ≠ 0 := by
      by_cases hh : h = 0
      · exact Or.inl hh
      · exact Or.inr ((outer_limit_exists_iff hG hh
          (Complex.ofReal_ne_zero.mpr (mul_pos hc hm).ne') S hm.ne' α θ).1 ⟨L, ht⟩)
    exact ⟨hr, tendsto_nhds_unique ht (tendsto_const_nhds.congr fun N => (he hr N).symm)⟩
  · rintro ⟨hr, rfl⟩
    exact ⟨_, Eventually.of_forall inner, tendsto_const_nhds.congr fun N => (he hr N).symm⟩

end Limits

/-- For nonzero limiting overlap the two orders agree exactly at unit
twist. If the overlap vanishes the common answer is the free term. -/
theorem count_orders {R : Type*} [Ring R] [Algebra ℂ R] [Nontrivial R]
    [TopologicalSpace R] [T2Space R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    {G : R} (hG : G * G = 1) {H : ℝ → ℂ} {h : ℂ} (hH : Tendsto H atTop (𝓝 h))
    (S : ℂ) {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (α θ : ℝ) :
    LimitsCommuteAt (fun N (V : ℝ) => normCorr G N (H V) S (↑(c * m)) V m α θ)
      atTop atTop (sumFirstValue G h S (↑(c * m)) m θ) ↔ h = 0 ∨ twist α θ = 1 := by
  rw [LimitsCommuteAt, and_iff_left (variable_cutoff G hH S hc hm α θ).2,
    variable_volume_iff hG hH S hc hm]
  by_cases hh : h = 0
  · simp [hh, sumFirstValue, regularLimit]
  rw [orders_agree_iff hG hh (Complex.ofReal_ne_zero.mpr (mul_pos hc hm).ne') S hm.ne' α θ,
    or_iff_right hh, or_iff_right hh]
  have he : twist α θ = 1 ↔ Complex.exp (Complex.I * ((α : ℂ) + θ)) = -1 := by
    rw [twist, neg_eq_iff_eq_neg]
  refine ⟨fun h => he.mpr h.2, fun ht => ⟨fun N => ?_, he.mp ht⟩⟩
  have hn : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  rw [ht, dirichletSum]
  simp only [one_zpow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_ne_zero]
  exact (Finset.card_pos.mpr hn).ne'

/-- For the normalized right and left insertions the same unit-twist
condition applies when c > 0 and z ≠ 0, with the angle shifted by π.
The displayed value and its conjugate are the cutoff-first answers. -/
theorem insertion_orders {c : ℝ} (hc : 0 < c) (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    let b := scale c
    let L := value z (c * ‖z‖) (c / (2 * ‖z‖)) (θ + Real.pi + z.arg)
    (LimitsCommuteAt (rightInsertion b (θ + Real.pi) z) atTop atTop L ↔ twist z.arg θ = 1) ∧
    (LimitsCommuteAt (leftInsertion b (θ + Real.pi) z) atTop atTop (conj L) ↔ twist z.arg θ = 1) := by
  have hp := mul_pos hc (norm_pos_iff.mpr hz)
  have hd : 0 < c / (2 * ‖z‖) := by positivity
  simpa only [scale_at, hp.ne', hd.ne', hp, hp.not_gt, phase_twist θ hz,
    false_or, true_and, false_and, and_false, or_false] using
    T001_127.insertion_commutation (θ + Real.pi) hz (scale_deriv c hz)

/-- For c > 0 and z ≠ 0 the volume-first limit of either normalized
insertion requires testing every positive strict cutoff for cancellation. -/
theorem insertion_volume {c : ℝ} (hc : 0 < c) (θ : ℝ) {z : ℂ} (hz : z ≠ 0) (L : ℂ) :
    let b := scale c
    let ok := ∀ N : ℕ, 0 < N → strictSum (θ + Real.pi + z.arg) N ≠ 0
    let a := -2 * conj z * (↑(c / (2 * ‖z‖)) : ℂ)
    (IteratedLimit (rightInsertion b (θ + Real.pi) z) atTop atTop L ↔ ok ∧ L = a) ∧
    (IteratedLimit (leftInsertion b (θ + Real.pi) z) atTop atTop (conj L) ↔ ok ∧ L = a) := by
  have hp : 0 < scale c (Complex.normSq z) := by rw [scale_at]; exact mul_pos hc (norm_pos_iff.mpr hz)
  have h := rightInsertion_limit_iff (θ + Real.pi) hz (scale_deriv c hz) hp L
  dsimp only
  rw [left_iff, starRingEnd_self_apply]
  exact ⟨h, h⟩

def count_rows_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_133.count_rows"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def count_series_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_133.count_series"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-02"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def right_sector_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_133.right_sector"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1872
    lineEnd := 1898
    latexLabel := some "eq:nuI"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def left_sector_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_133.left_sector"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1872
    lineEnd := 1898
    latexLabel := some "eq:nuI"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def averaged_cutoff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_133.averaged_cutoff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1872
    lineEnd := 1898
    latexLabel := some "eq:nuI"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def variable_volume_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_133.variable_volume"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  assumptions := ["Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def count_orders_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_133.count_orders"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  assumptions := ["Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

def insertion_orders_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_133.insertion_orders"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
  }
  assumptions := ["Ai:2020ptm#ASSUMP-07"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_133
