import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_133
import LeanHEP.Topics.StrongCP.Extensions.T001_60
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Single-Bessel collapse, finite-volume partition zeros, massless limit, and box deficit (T001-141)

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L1112–1151, L1652, L1840–1912
(`Ai:2020ptm#ASSUMP-02`, `#EQ-02`, `#EQ-12`, `#EQ-13`).
Extends T001-126 and T001-133 in four directions:

1. **Single-Bessel collapse of Wirtinger derivatives** (`sectorWeight_wirtinger`,
   `sectorWeight_barWirtinger`, `single_bessel_collapse_pointwise_iff`, `single_bessel_ode_iff`,
   `zero_order_always_single_bessel`, `zero_order_const_coeff_iff`, `additive_shift_mixing`,
   `power_law_mixing`, `inverse_norm_chirality_reversal`): for `β : ℝ → ℝ` differentiable at
   `|z|²` (`z ≠ 0`), both Wirtinger derivatives of `sectorWeight β θ V d` are exact linear
   combinations of `I_{d-1}` and `I_{d+1}`. Pointwise for `z ≠ 0`, `V ≠ 0`, and `β(|z|²) ≠ 0`,
   the cross-order term `B` vanishes (so `∂_z` collapses to `A · I_{d-1}` and `∂_{z̄}` to
   `A · I_{d+1}`) iff `2 |z|² β'(|z|²) = β(|z|²)`; for `β` differentiable on `(0, ∞)`,
   `2 r β'(r) = β(r)` on `(0, ∞)` iff `β(r) = c √r`. At `d = 0` (`z ≠ 0`), `I_{-1} = I_1` makes
   both derivatives single-Bessel for every `β` differentiable at `|z|²`, and for `β`
   differentiable on `(0, ∞)` constancy of the radial coefficient `2 √r β'(r) = c` holds iff
   `β(r) = c √r + a`. Explicit mixing formulas at `z ≠ 0` are proved for `c √r + a` and `c r^γ`,
   including chirality reversal at `γ = -1/2` (`A = 0`).
2. **Finite-volume partition zeros at `q = -1`** (`altNum_identity`, `even_altPartition_pos`,
   `odd_altPartition_exists_unique_zero`, `odd_partition_exists_unique_zero`,
   `odd_zero_strictMono`, `altNum_neg_at_zero`, `altRatio_tendsto_nhdsWithin`,
   `insertion_pole_at_odd_zero`): for `twist (z.arg) θ = -1` (e.g. `θ + arg z = 0`), `c > 0`,
   `z ≠ 0`, `partition (scale c) (θ + π) (N + 1) V z` is strictly positive for all `V ≥ 0` when
   `N` is even, and has a unique positive root `V_N > 0` when `N` is odd, strictly increasing in
   odd `N`. At every odd-`N` root `V_N > 0`, the derivative / numerator `altNum N x_N` is strictly
   negative, so `altNum N / altPartition N → -∞` (from `< x_N`) and `+∞` (from `> x_N`) and both
   `‖rightInsertion‖` and `‖leftInsertion‖` diverge to `+∞` as `V → V_N`, `V ≠ V_N` (non-removable
   blow-up; pole order is not formalized, and at `V = V_N` itself Lean's totalized division returns
   `0`).
3. **Smoothness through `z = 0` and the `m → 0+` limit** (`Z_ext_eq_Z`, `Z_ext_contDiff`,
   `Z_ext_wirtinger`, `sectorZ_tendsto_massless`, `sectorCorr_tendsto_massless`,
   `fixedSectorRatio_zero_tendsto_massless`, `fixedSectorRatio_pos_residue`,
   `fixedSectorRatio_neg_residue`, `truncZ_tendsto_massless`, `normCorr_tendsto_massless_zero`,
   `normCorr_tendsto_massless_pos`): `T001_133.Z c θ V d` extends via `Z_ext c θ V d` to a real
   `C^∞` (`ContDiff ℝ ⊤`) function on all of `ℂ` (including `z = 0`) satisfying both Wirtinger shift
   identities everywhere. As `m → 0+` at fixed real `V` with `y = c m` (in a topological
   `ℂ`-algebra with continuous addition and scalar action), fixed-sector normalized ratios stay
   finite at `d = 0` (`→ S • 1`) and for `d ≠ 0` (`c, V > 0`) satisfy
   `m • ratio → (H * d / V * exp(-i α)) • projR G` (`d ≥ 1`) and
   `(H * (-d) / V * exp(i α)) • projL G` (`d ≤ -1`). In a Hausdorff algebra the unscaled ratio
   has no finite right-hand limit when `H • projR G ≠ 0` for positive `d` or `H • projL G ≠ 0`
   for negative `d` (`fixedSectorRatio_pos_not_tendsto`, `fixedSectorRatio_neg_not_tendsto`).
   The truncated normalized correlator tends to `S • 1` for `N = 0` and to
   `S • 1 - (H * c) • chiralPhase G (-θ)` for every `N ≥ 1`.
4. **Euclidean box `[-L, L]^d` deficit and variable `S(V) → S₀`** (`cubeBox_deficit_eq`,
   `cubeDeficit_eq_integral`, `cubeDeficit_tendsto_zero`, `cubeDeficit_first_moment_bound`,
   `cubeDeficit_first_moment_limit`, `cubeDeficit_rate_implies_first_moment`,
   `heavy_tail_1d_counterexample`, `variable_ray_S`, `variable_volume_S`, `variable_cutoff_S`,
   `variable_volume_iff_S`, `count_orders_S`): instantiates `T001_133.box_deficit` on `[-L, L]^d`
   (`L > 0`) for any nonnegative integrable kernel `ρ` with `∫ ρ = 1`, proves universal vanishing
   `Δ(L) → 0` for any nonnegative integrable `ρ` without moment hypotheses, proves
   `L * Δ(L)` is eventually bounded above iff `ρ` has integrable coordinate first moments (with
   exact limit `(1/2) ∑_j ∫ |w_j| ρ(w)` and explicit 1D heavy-tail counterexample
   `1 / (2 (1 + |w|)²)` giving `log(1 + 2L)/(2L)` for `L > 0`), and extends `T001_133`'s
   volume/cutoff limit theorems to volume-dependent free terms `S(V) → S₀` (for `c, m > 0`,
   `H → h`, continuous addition and complex scalar action, and `G² = 1` in a nontrivial Hausdorff
   `ℂ`-algebra for the iff and commutation theorems).

No continuum functional determinant, interacting fermion propagator, or spacetime-dependent
free-field Green's function is constructed.

@Jorge-Alda | gemini-4-neon | high
-/

open Filter Topology MeasureTheory LeanHEP LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open LeanHEP.Topics.StrongCP.Extensions.T001_97
open LeanHEP.Topics.StrongCP.Extensions.T001_102
open LeanHEP.Topics.StrongCP.Extensions.T001_115
open LeanHEP.Topics.StrongCP.Extensions.T001_126
open LeanHEP.Topics.StrongCP.Extensions.T001_133
open scoped ComplexConjugate

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_141

/-! ## Section 1: Single-Bessel collapse of Wirtinger derivatives -/

section SingleBesselCollapse

/-- Fixed-sector weight for an arbitrary radial scale function `β : ℝ → ℝ`. -/
def sectorWeight (β : ℝ → ℝ) (θ V : ℝ) (d : ℤ) (z : ℂ) : ℂ :=
  phase θ z ^ d * ↑(besselI d (2 * β (Complex.normSq z) * V))

lemma sectorWeight_eq_Z (c θ V : ℝ) (d : ℤ) (z : ℂ) :
    sectorWeight (scale c) (θ + Real.pi) V d z = Z c θ V d z := rfl

/-- For `x > 0` and every integer order `d`, the modified Bessel function `besselI d x` is
strictly positive. -/
theorem besselI_pos_of_pos {x : ℝ} (hx : 0 < x) (d : ℤ) : 0 < besselI d x := by
  rw [← besselI_natAbs, besselI_natCast_eq_tsum]
  set n := d.natAbs
  have hterm : ∀ j : ℕ, 0 ≤ (x / 2) ^ (n + j) / ((n + j).factorial : ℝ) *
      ((x / 2) ^ j / (j.factorial : ℝ)) := fun j => by positivity
  have hs : Summable fun j : ℕ => (x / 2) ^ (n + j) / ((n + j).factorial : ℝ) *
      ((x / 2) ^ j / (j.factorial : ℝ)) := by
    have h1 := summable_besselCoeff_mul (1 : ℝ) n ((x / 2) ^ 2)
    have h2 := h1.mul_left ((x / 2) ^ n)
    refine h2.congr fun j => ?_
    rw [besselCoeff, one_pow, one_div]
    have hfac1 : ((n + j).factorial : ℝ) ≠ 0 := by positivity
    have hfac2 : (j.factorial : ℝ) ≠ 0 := by positivity
    have hpow : ((x / 2) ^ 2) ^ j = (x / 2) ^ j * (x / 2) ^ j := by rw [sq, mul_pow]
    rw [hpow, pow_add]
    field_simp
  have h0 : 0 < (x / 2) ^ (n + 0) / ((n + 0).factorial : ℝ) *
      ((x / 2) ^ 0 / ((0 : ℕ).factorial : ℝ)) := by positivity
  exact lt_of_lt_of_le h0 (hs.le_tsum 0 fun j _ => hterm j)

/-- For every nonzero real `x` and integer order `d`, `besselI d x ≠ 0`. -/
theorem besselI_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) (d : ℤ) : besselI d x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hpos' : 0 < -x := neg_pos.mpr hneg
    have h := besselIC_neg_arg_zpow d (x : ℂ)
    rw [← Complex.ofReal_neg, besselIC_ofReal, besselIC_ofReal] at h
    intro h0
    rw [h0, Complex.ofReal_zero, mul_zero] at h
    exact (besselI_pos_of_pos hpos' d).ne' (Complex.ofReal_injective h)
  · exact (besselI_pos_of_pos hpos d).ne'

/-- Real Bessel recurrence `d * I_d(x) = (x / 2) * (I_{d-1}(x) - I_{d+1}(x))` for all `d, x`. -/
lemma besselI_recurrence_real (d : ℤ) (x : ℝ) :
    (d : ℝ) * besselI d x = (x / 2) * (besselI (d - 1) x - besselI (d + 1) x) := by
  have h := congrArg (· / Real.pi) (coeff_recurrence d x)
  unfold besselI
  linear_combination h

lemma sectorWeight_line {β : ℝ → ℝ} {b' : ℝ} (θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0)
    (hb : HasDerivAt β b' (Complex.normSq z)) (v : ℂ) :
    HasDerivAt (fun t => sectorWeight β θ V d (line z v t))
      (sectorSlope θ z b' V (2 * β (Complex.normSq z) * V) v d) 0 := by
  have hd := (phase_pow_line θ d hz v).fun_mul (radial_line hb v d V)
  rw [line_zero, mul_assoc (phase θ z ^ d), mul_assoc (phase θ z ^ d), ← mul_add] at hd
  simpa only [sectorWeight, sectorSlope, mul_assoc] using hd

lemma phase_mul_inv_z (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    phase θ z / z = phaseExp θ / (‖z‖ : ℂ) := by
  unfold phase
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  field_simp

lemma phase_mul_conj_z (θ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    phase θ z * conj z = phaseExp θ * (‖z‖ : ℂ) := by
  unfold phase
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hc : z * conj z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  field_simp
  linear_combination phaseExp θ * hc

/-- Exact Wirtinger derivative `∂_z` of `sectorWeight β θ V d` at `z ≠ 0` for any `β`
differentiable at `|z|²`, decomposed into `I_{d-1}` and `I_{d+1}`. -/
theorem sectorWeight_wirtinger {β : ℝ → ℝ} {b' : ℝ} (θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0)
    (hb : HasDerivAt β b' (Complex.normSq z)) :
    let u := 2 * β (Complex.normSq z) * V
    let A : ℝ := ‖z‖ * b' + β (Complex.normSq z) / (2 * ‖z‖)
    let B : ℝ := ‖z‖ * b' - β (Complex.normSq z) / (2 * ‖z‖)
    wirtinger (sectorWeight β θ V d) z =
      (V : ℂ) * phaseExp θ * phase θ z ^ (d - 1) *
        ((A : ℂ) * (besselI (d - 1) u : ℂ) + (B : ℂ) * (besselI (d + 1) u : ℂ)) := by
  intro u A B
  change (deriv (fun t => sectorWeight β θ V d (line z 1 t)) 0 -
    Complex.I * deriv (fun t => sectorWeight β θ V d (line z Complex.I t)) 0) / 2 = _
  rw [(sectorWeight_line θ V d hz hb 1).deriv, (sectorWeight_line θ V d hz hb Complex.I).deriv,
    sector_identity hz]
  have hp : phase θ z ≠ 0 := by rw [phase_eq θ hz]; exact phaseExp_ne_zero _
  have hpow : phase θ z ^ d = phase θ z ^ (d - 1) * phase θ z := by
    rw [zpow_sub_one₀ hp]; field_simp
  have hrec : (d : ℂ) * (besselI d u : ℂ) =
      (β (Complex.normSq z) : ℂ) * (V : ℂ) * ((besselI (d - 1) u : ℂ) - (besselI (d + 1) u : ℂ)) := by
    have hr := congrArg Complex.ofReal (besselI_recurrence_real d u)
    dsimp only [u] at hr ⊢
    push_cast at hr ⊢
    linear_combination hr
  have h1 := phase_mul_inv_z θ hz
  have h2 := phase_mul_conj_z θ hz
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  rw [hpow, avg]
  dsimp only [A, B]
  push_cast
  have hz1 : phase θ z ^ (d - 1) * phase θ z * ((d : ℂ) * ↑(besselI d u) / (2 * z)) =
      phase θ z ^ (d - 1) * (phase θ z / z) * ((d : ℂ) * ↑(besselI d u) / 2) := by ring
  have hz2 : phase θ z ^ (d - 1) * phase θ z *
      (((↑(besselI (d - 1) u) + ↑(besselI (d + 1) u)) / 2) * (2 * ↑b' * ↑V * conj z)) =
      phase θ z ^ (d - 1) * (phase θ z * conj z) *
        ((↑(besselI (d - 1) u) + ↑(besselI (d + 1) u)) * ↑b' * ↑V) := by ring
  rw [mul_add, hz1, hz2, h1, h2, hrec]
  field_simp
  ring

/-- Exact conjugate Wirtinger derivative `∂_{z̄}` of `sectorWeight β θ V d` at `z ≠ 0` for any `β`
differentiable at `|z|²`, decomposed into `I_{d-1}` and `I_{d+1}`. -/
theorem sectorWeight_barWirtinger {β : ℝ → ℝ} {b' : ℝ} (θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0)
    (hb : HasDerivAt β b' (Complex.normSq z)) :
    let u := 2 * β (Complex.normSq z) * V
    let A : ℝ := ‖z‖ * b' + β (Complex.normSq z) / (2 * ‖z‖)
    let B : ℝ := ‖z‖ * b' - β (Complex.normSq z) / (2 * ‖z‖)
    barWirtinger (sectorWeight β θ V d) z =
      (V : ℂ) * conj (phaseExp θ) * phase θ z ^ (d + 1) *
        ((B : ℂ) * (besselI (d - 1) u : ℂ) + (A : ℂ) * (besselI (d + 1) u : ℂ)) := by
  intro u A B
  have hconj : sectorWeight β θ V d = fun w => conj (sectorWeight β θ V (-d) w) := by
    funext w
    rw [sectorWeight, sectorWeight, map_mul, map_zpow₀, phase_star, inv_zpow, zpow_neg, inv_inv,
      Complex.conj_ofReal, besselI_neg]
  rw [hconj, bar_conj, sectorWeight_wirtinger θ V (-d) hz hb]
  simp only [map_mul, map_add, map_zpow₀, phase_star, inv_zpow, Complex.conj_ofReal]
  rw [show -d - 1 = -(d + 1) by omega, show -d + 1 = -(d - 1) by omega,
    besselI_neg, besselI_neg, zpow_neg, inv_inv]
  ring

/-- Pointwise single-Bessel collapse criterion: for `z ≠ 0`, `V ≠ 0`, `β(|z|²) ≠ 0`, and `β`
differentiable at `|z|²` with derivative `b'`, `∂_z (sectorWeight β θ V d)` equals the `I_{d-1}`
term with coefficient `A` (equivalently, `∂_{z̄}` equals the `I_{d+1}` term with coefficient `A`)
iff `2 |z|² b' = β(|z|²)`. -/
theorem single_bessel_collapse_pointwise_iff {β : ℝ → ℝ} {b' : ℝ} (θ : ℝ) {V : ℝ} (hV : V ≠ 0)
    (d : ℤ) {z : ℂ} (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hβ : β (Complex.normSq z) ≠ 0) :
    let u := 2 * β (Complex.normSq z) * V
    let A : ℝ := ‖z‖ * b' + β (Complex.normSq z) / (2 * ‖z‖)
    (wirtinger (sectorWeight β θ V d) z =
        (V : ℂ) * phaseExp θ * phase θ z ^ (d - 1) * ((A : ℂ) * (besselI (d - 1) u : ℂ)) ↔
      2 * Complex.normSq z * b' = β (Complex.normSq z)) ∧
    (barWirtinger (sectorWeight β θ V d) z =
        (V : ℂ) * conj (phaseExp θ) * phase θ z ^ (d + 1) * ((A : ℂ) * (besselI (d + 1) u : ℂ)) ↔
      2 * Complex.normSq z * b' = β (Complex.normSq z)) := by
  intro u A
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hβ) hV
  have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
  have hp : phase θ z ≠ 0 := by rw [phase_eq θ hz]; exact phaseExp_ne_zero _
  have hpe : phaseExp θ ≠ 0 := phaseExp_ne_zero θ
  have hB_iff : ‖z‖ * b' - β (Complex.normSq z) / (2 * ‖z‖) = 0 ↔
      2 * Complex.normSq z * b' = β (Complex.normSq z) := by
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [sub_eq_zero, eq_div_iff (by positivity), Complex.normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith
  constructor
  · rw [sectorWeight_wirtinger θ V d hz hb]
    have hpre : (V : ℂ) * phaseExp θ * phase θ z ^ (d - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hVc hpe) (zpow_ne_zero _ hp)
    rw [mul_right_inj' hpre, add_eq_left, mul_eq_zero, Complex.ofReal_eq_zero,
      Complex.ofReal_eq_zero, or_iff_left (besselI_ne_zero_of_ne_zero hu (d + 1))]
    exact hB_iff
  · rw [sectorWeight_barWirtinger θ V d hz hb]
    have hpre : (V : ℂ) * conj (phaseExp θ) * phase θ z ^ (d + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hVc (by simpa using hpe)) (zpow_ne_zero _ hp)
    rw [mul_right_inj' hpre, add_eq_right, mul_eq_zero, Complex.ofReal_eq_zero,
      Complex.ofReal_eq_zero, or_iff_left (besselI_ne_zero_of_ne_zero hu (d - 1))]
    exact hB_iff

/-- At `d = 0`, because `I_{-1} = I_1`, both Wirtinger derivatives of `sectorWeight β θ V 0`
collapse to a single Bessel order `I_1` for every `β` differentiable at `|z|²` (`z ≠ 0`), with no
ODE required. -/
theorem zero_order_always_single_bessel {β : ℝ → ℝ} {b' : ℝ} (θ V : ℝ) {z : ℂ} (hz : z ≠ 0)
    (hb : HasDerivAt β b' (Complex.normSq z)) :
    wirtinger (sectorWeight β θ V 0) z =
      2 * (V : ℂ) * (b' : ℂ) * conj z * (besselI 1 (2 * β (Complex.normSq z) * V) : ℂ) ∧
    barWirtinger (sectorWeight β θ V 0) z =
      2 * (V : ℂ) * (b' : ℂ) * z * (besselI 1 (2 * β (Complex.normSq z) * V) : ℂ) := by
  have hp : phase θ z ≠ 0 := by rw [phase_eq θ hz]; exact phaseExp_ne_zero _
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have h1 : phaseExp θ * phase θ z ^ (-1 : ℤ) * (‖z‖ : ℂ) = conj z := by
    rw [zpow_neg_one, ← div_eq_mul_inv, ← mul_div_right_comm]
    rw [div_eq_iff hp, mul_comm (conj z), phase_mul_conj_z θ hz]
  have h2 : conj (phaseExp θ) * phase θ z ^ (1 : ℤ) * (‖z‖ : ℂ) = z := by
    rw [zpow_one]
    unfold phase
    have hc : conj (phaseExp θ) * phaseExp θ = 1 := by
      rw [phaseExp, ← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_I]
    calc conj (phaseExp θ) * (phaseExp θ * (z / (‖z‖ : ℂ))) * (‖z‖ : ℂ)
        = (conj (phaseExp θ) * phaseExp θ) * (z / (‖z‖ : ℂ) * (‖z‖ : ℂ)) := by ring
      _ = z := by rw [hc, one_mul, div_mul_cancel₀ _ hn]
  constructor
  · rw [sectorWeight_wirtinger θ V 0 hz hb, zero_sub, zero_add, besselI_neg]
    push_cast
    linear_combination 2 * (V : ℂ) * (b' : ℂ) * (besselI 1 (2 * β (Complex.normSq z) * V) : ℂ) * h1
  · rw [sectorWeight_barWirtinger θ V 0 hz hb, zero_sub, zero_add, besselI_neg]
    push_cast
    linear_combination 2 * (V : ℂ) * (b' : ℂ) * (besselI 1 (2 * β (Complex.normSq z) * V) : ℂ) * h2

/-- Complete classification of differentiable functions `β` on `(0, ∞)` satisfying the single-Bessel
collapse ODE `2 r β'(r) = β(r)`: they are precisely the homogeneous square-root scales
`β(r) = c √r` on `(0, ∞)`. -/
theorem single_bessel_ode_iff {β : ℝ → ℝ} (hβ : DifferentiableOn ℝ β (Set.Ioi 0)) :
    (∀ r > 0, 2 * r * deriv β r = β r) ↔ ∃ c : ℝ, ∀ r > 0, β r = c * √r := by
  constructor
  · intro hode
    let f : ℝ → ℝ := fun r => β r / √r
    have hf_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 r := by
      intro r hr
      have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr
      have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      have hβr : HasDerivAt β (deriv β r) r :=
        ((hβ r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
      have hdiv := hβr.div (Real.hasDerivAt_sqrt hr0) hsr
      convert hdiv using 1
      have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
      have hode_r := hode r hr
      field_simp
      rw [hsq]
      linarith
    have hmono : MonotoneOn f (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => by rw [interior_Ioi] at hx; exact (hf_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [interior_Ioi] at hx; rw [(hf_deriv x hx).deriv])
    have hanti : AntitoneOn f (Set.Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => by rw [interior_Ioi] at hx; exact (hf_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [interior_Ioi] at hx; rw [(hf_deriv x hx).deriv])
    have hconst : ∀ r ∈ Set.Ioi (0 : ℝ), f r = f 1 := fun r hr => by
      rcases le_total r 1 with hle | hle
      · exact le_antisymm (hmono hr (by norm_num) hle) (hanti hr (by norm_num) hle)
      · exact (le_antisymm (hmono (by norm_num) hr hle) (hanti (by norm_num) hr hle)).symm
    refine ⟨f 1, fun r hr => ?_⟩
    have h := hconst r hr
    dsimp only [f] at h ⊢
    rw [div_eq_iff (Real.sqrt_pos.mpr hr).ne'] at h
    exact h
  · rintro ⟨c, hc⟩ r hr
    have heq : β =ᶠ[𝓝 r] fun t => c * √t := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact hc t ht
    have hd : HasDerivAt β (c * (1 / (2 * √r))) r :=
      ((Real.hasDerivAt_sqrt hr.ne').const_mul c).congr_of_eventuallyEq heq
    rw [hd.deriv, hc r hr]
    have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hsq : √r ^ 2 = r := Real.sq_sqrt hr.le
    field_simp
    rw [hsq]
    ring

/-- At `d = 0` alone, for `β` differentiable on `(0, ∞)`, requiring the single-Bessel radial
coefficient `2 √r β'(r)` to equal a constant `c` on `(0, ∞)` holds iff `β(r) = c √r + a` on
`(0, ∞)` for some additive constant `a`. -/
theorem zero_order_const_coeff_iff {β : ℝ → ℝ} (hβ : DifferentiableOn ℝ β (Set.Ioi 0)) (c : ℝ) :
    (∀ r > 0, 2 * √r * deriv β r = c) ↔ ∃ a : ℝ, ∀ r > 0, β r = c * √r + a := by
  constructor
  · intro hode
    let g : ℝ → ℝ := fun r => β r - c * √r
    have hg_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 r := by
      intro r hr
      have hβr : HasDerivAt β (deriv β r) r :=
        ((hβ r hr).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
      have hsub := hβr.sub ((Real.hasDerivAt_sqrt hr.ne').const_mul c)
      convert hsub using 1
      have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
      have hode_r := hode r hr
      field_simp
      linarith
    have hmono : MonotoneOn g (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0)
        (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => by rw [interior_Ioi] at hx; exact (hg_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [interior_Ioi] at hx; rw [(hg_deriv x hx).deriv])
    have hanti : AntitoneOn g (Set.Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt)
        (fun x hx => by rw [interior_Ioi] at hx; exact (hg_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => by rw [interior_Ioi] at hx; rw [(hg_deriv x hx).deriv])
    have hconst : ∀ r ∈ Set.Ioi (0 : ℝ), g r = g 1 := fun r hr => by
      rcases le_total r 1 with hle | hle
      · exact le_antisymm (hmono hr (by norm_num) hle) (hanti hr (by norm_num) hle)
      · exact (le_antisymm (hmono (by norm_num) hr hle) (hanti (by norm_num) hr hle)).symm
    refine ⟨g 1, fun r hr => ?_⟩
    have h := hconst r hr
    dsimp only [g] at h
    linarith
  · rintro ⟨a, ha⟩ r hr
    have heq : β =ᶠ[𝓝 r] fun t => c * √t + a := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact ha t ht
    have hd : HasDerivAt β (c * (1 / (2 * √r))) r := by
      simpa using (((Real.hasDerivAt_sqrt hr.ne').const_mul c).add_const a).congr_of_eventuallyEq heq
    rw [hd.deriv]
    have hsr : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    field_simp

/-- Non-homogeneous additive perturbation `β(r) = c √r + a`: produces exact cross-order mixing
coefficient `-a / (2 ‖z‖)` on `I_{d+1}` in `∂_z` at `z ≠ 0`, nonzero whenever `a ≠ 0`. -/
theorem additive_shift_mixing (c a θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0) :
    let β : ℝ → ℝ := fun r => c * √r + a
    let u := 2 * (c * ‖z‖ + a) * V
    wirtinger (sectorWeight β θ V d) z =
      (V : ℂ) * phaseExp θ * phase θ z ^ (d - 1) *
        ((((c + a / (2 * ‖z‖) : ℝ) : ℂ) * (besselI (d - 1) u : ℂ)) +
          (((-a / (2 * ‖z‖) : ℝ) : ℂ) * (besselI (d + 1) u : ℂ))) := by
  intro β u
  have hsq : √(Complex.normSq z) = ‖z‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  have hb : HasDerivAt β (c / (2 * ‖z‖)) (Complex.normSq z) := by
    have h := (scale_deriv c hz).add_const a
    simpa only [scale, β] using h
  have h := sectorWeight_wirtinger θ V d hz hb
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hu : 2 * β (Complex.normSq z) * V = u := by simp only [β, u, hsq]
  have hA : ‖z‖ * (c / (2 * ‖z‖)) + β (Complex.normSq z) / (2 * ‖z‖) = c + a / (2 * ‖z‖) := by
    simp only [β, hsq]; field_simp; ring
  have hB : ‖z‖ * (c / (2 * ‖z‖)) - β (Complex.normSq z) / (2 * ‖z‖) = -a / (2 * ‖z‖) := by
    simp only [β, hsq]; field_simp; ring
  simpa only [hu, hA, hB] using h

/-- Power-law perturbation `β(r) = c r^γ` (`z ≠ 0`): produces exact main coefficient
`c (γ + 1/2) ‖z‖^(2γ - 1)` and cross-order mixing coefficient `c (γ - 1/2) ‖z‖^(2γ - 1)`. -/
theorem power_law_mixing (c γ θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0) :
    let β : ℝ → ℝ := fun r => c * r ^ γ
    let u := 2 * (c * (Complex.normSq z) ^ γ) * V
    wirtinger (sectorWeight β θ V d) z =
      (V : ℂ) * phaseExp θ * phase θ z ^ (d - 1) *
        ((((c * (γ + 1 / 2) * ‖z‖ ^ (2 * γ - 1) : ℝ) : ℂ) * (besselI (d - 1) u : ℂ)) +
          (((c * (γ - 1 / 2) * ‖z‖ ^ (2 * γ - 1) : ℝ) : ℂ) * (besselI (d + 1) u : ℂ))) := by
  intro β u
  have hrpos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hb : HasDerivAt β (c * (γ * (Complex.normSq z) ^ (γ - 1))) (Complex.normSq z) :=
    (Real.hasDerivAt_rpow_const (Or.inl hrpos.ne')).const_mul c
  have h := sectorWeight_wirtinger θ V d hz hb
  have hpow1 : ‖z‖ * (Complex.normSq z) ^ (γ - 1) = ‖z‖ ^ (2 * γ - 1) := by
    rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hn.le]
    conv_lhs => arg 1; rw [← Real.rpow_one ‖z‖]
    rw [← Real.rpow_add hn]
    congr 1; push_cast; ring
  have hpow2 : (Complex.normSq z) ^ γ / ‖z‖ = ‖z‖ ^ (2 * γ - 1) := by
    rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hn.le]
    conv_lhs => arg 2; rw [← Real.rpow_one ‖z‖]
    rw [← Real.rpow_sub hn]
    congr 1
  have hA : ‖z‖ * (c * (γ * (Complex.normSq z) ^ (γ - 1))) +
      c * (Complex.normSq z) ^ γ / (2 * ‖z‖) = c * (γ + 1 / 2) * ‖z‖ ^ (2 * γ - 1) := by
    have : c * (Complex.normSq z) ^ γ / (2 * ‖z‖) = (c / 2) * ((Complex.normSq z) ^ γ / ‖z‖) := by ring
    rw [this, hpow2, show ‖z‖ * (c * (γ * (Complex.normSq z) ^ (γ - 1))) =
      c * γ * (‖z‖ * (Complex.normSq z) ^ (γ - 1)) by ring, hpow1]
    ring
  have hB : ‖z‖ * (c * (γ * (Complex.normSq z) ^ (γ - 1))) -
      c * (Complex.normSq z) ^ γ / (2 * ‖z‖) = c * (γ - 1 / 2) * ‖z‖ ^ (2 * γ - 1) := by
    have : c * (Complex.normSq z) ^ γ / (2 * ‖z‖) = (c / 2) * ((Complex.normSq z) ^ γ / ‖z‖) := by ring
    rw [this, hpow2, show ‖z‖ * (c * (γ * (Complex.normSq z) ^ (γ - 1))) =
      c * γ * (‖z‖ * (Complex.normSq z) ^ (γ - 1)) by ring, hpow1]
    ring
  simpa only [β, u, hA, hB] using h

/-- Bonus chirality-reversal edge case `γ = -1/2` (`β(r) = c / √r`, `z ≠ 0`): `A = 0` identically,
so `∂_z` collapses purely onto `I_{d+1}` with coefficient `-c / ‖z‖²`. -/
theorem inverse_norm_chirality_reversal (c θ V : ℝ) (d : ℤ) {z : ℂ} (hz : z ≠ 0) :
    let β : ℝ → ℝ := fun r => c * r ^ (-(1 / 2 : ℝ))
    let u := 2 * (c * (Complex.normSq z) ^ (-(1 / 2 : ℝ))) * V
    wirtinger (sectorWeight β θ V d) z =
      (V : ℂ) * phaseExp θ * phase θ z ^ (d - 1) *
        (((-c / ‖z‖ ^ 2 : ℝ) : ℂ) * (besselI (d + 1) u : ℂ)) := by
  intro β u
  have h := power_law_mixing c (-(1 / 2 : ℝ)) θ V d hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpow : ‖z‖ ^ (2 * (-(1 / 2 : ℝ)) - 1) = (‖z‖ ^ 2)⁻¹ := by
    rw [show 2 * (-(1 / 2 : ℝ)) - 1 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn.le,
      Real.rpow_natCast]
  have h0 : c * (-(1 / 2 : ℝ) + 1 / 2) * ‖z‖ ^ (2 * (-(1 / 2 : ℝ)) - 1) = 0 := by ring
  have h1 : c * (-(1 / 2 : ℝ) - 1 / 2) * ‖z‖ ^ (2 * (-(1 / 2 : ℝ)) - 1) = -c / ‖z‖ ^ 2 := by
    rw [hpow]; ring
  simpa only [β, u, h0, h1, Complex.ofReal_zero, zero_mul, zero_add] using h

end SingleBesselCollapse

/-! ## Section 2: Finite-volume partition zeros at `θ + α = 0` (`q = -1`) -/

section FiniteVolumeZeros

/-- Alternating truncated Bessel sum `P_N(x) = ∑_{d=-N}^{N} (-1)^d I_d(x)`. -/
def altPartition (N : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ d * besselI d x

/-- Alternating truncated shifted Bessel sum `N_N(x) = ∑_{d=-N}^{N} (-1)^d I_{d-1}(x)`. -/
def altNum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ d * besselI (d - 1) x

lemma neg_one_zpow_neg_real (d : ℤ) : (-1 : ℝ) ^ (-d) = (-1 : ℝ) ^ d := by
  rw [zpow_neg]
  have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  exact inv_eq_of_mul_eq_one_left hsq

/-- When `z ≠ 0` and `twist z.arg θ = -1` (e.g. `θ + z.arg = 0`), `T001_27.partition` with
`scale c` at angle `θ + π` reduces to `altPartition N (2 * c * ‖z‖ * V)`. -/
theorem altPartition_eq_partition (c θ V : ℝ) (N : ℕ) {z : ℂ} (hz : z ≠ 0)
    (htw : twist z.arg θ = -1) :
    partition (scale c) (θ + Real.pi) (N + 1) V z =
      (altPartition N (2 * c * ‖z‖ * V) : ℂ) := by
  rw [partition, strictWindow_succ, PhaseFactorizedSectorModel.sectorWindow, altPartition,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [phase_twist θ hz, htw, scale_at, Complex.ofReal_mul, Complex.ofReal_zpow,
    Complex.ofReal_neg, Complex.ofReal_one, show 2 * (c * ‖z‖) * V = 2 * c * ‖z‖ * V by ring]

/-- By `d ↦ -d` and `I_{-m} = I_m`, `altNum N x` equals the `d + 1` shifted sum as well. -/
theorem altNum_eq_plus (N : ℕ) (x : ℝ) :
    altNum N x = ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ d * besselI (d + 1) x := by
  unfold altNum
  refine Finset.sum_bij' (fun d _ => -d) (fun d _ => -d)
    (fun d hd => Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hd).2],
      by linarith [(Finset.mem_Icc.mp hd).1]⟩)
    (fun d hd => Finset.mem_Icc.mpr ⟨by linarith [(Finset.mem_Icc.mp hd).2],
      by linarith [(Finset.mem_Icc.mp hd).1]⟩)
    (fun d _ => neg_neg d) (fun d _ => neg_neg d) fun d _ => ?_
  rw [neg_one_zpow_neg_real, ← besselI_neg (d - 1), show -(d - 1) = -d + 1 by ring]

/-- Derivative of `altPartition N` is `altNum N`. -/
theorem hasDerivAt_altPartition (N : ℕ) (x : ℝ) :
    HasDerivAt (altPartition N) (altNum N x) x := by
  have hd : HasDerivAt (altPartition N)
      (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (-1 : ℝ) ^ d * ((besselI (d - 1) x + besselI (d + 1) x) / 2)) x := by
    unfold altPartition
    refine HasDerivAt.fun_sum fun d _ => (besselI_deriv d x).const_mul ((-1 : ℝ) ^ d)
  convert hd using 1
  have hsplit : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (-1 : ℝ) ^ d * ((besselI (d - 1) x + besselI (d + 1) x) / 2) =
      (altNum N x + ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ d * besselI (d + 1) x) / 2 := by
    unfold altNum
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hsplit, ← altNum_eq_plus]; ring

/-- Exact boundary-telescoping identity:
`altNum N x = -altPartition N x + (-1)^N (I_N(x) + I_{N+1}(x))`. -/
theorem altNum_identity (N : ℕ) (x : ℝ) :
    altNum N x = -altPartition N x + (-1 : ℝ) ^ N * (besselI N x + besselI (N + 1) x) := by
  rw [altNum_eq_plus]
  have hshift : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ d * besselI (d + 1) x =
      -(∑ m ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1), (-1 : ℝ) ^ m * besselI m x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun d _ => d + 1) (fun m _ => m - 1)
      (fun d hd => by simp only [Finset.mem_Icc] at hd ⊢; omega)
      (fun m hm => by simp only [Finset.mem_Icc] at hm ⊢; omega)
      (fun d _ => by omega) (fun m _ => by omega) fun d _ => ?_
    rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  rw [hshift]
  have hlow : (-(N : ℤ)) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
  have hhi : ((N : ℤ) + 1) ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1) := by simp
  have hmid : (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase (-(N : ℤ)) =
      Finset.Icc (-(N : ℤ) + 1) (N : ℤ) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hmid2 : (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1)).erase ((N : ℤ) + 1) =
      Finset.Icc (-(N : ℤ) + 1) (N : ℤ) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  have hP : altPartition N x = (-1 : ℝ) ^ (-(N : ℤ)) * besselI (-(N : ℤ)) x +
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) (N : ℤ), (-1 : ℝ) ^ m * besselI m x := by
    unfold altPartition
    rw [← Finset.add_sum_erase _ _ hlow, hmid]
  have hS : ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) + 1), (-1 : ℝ) ^ m * besselI m x =
      (-1 : ℝ) ^ ((N : ℤ) + 1) * besselI ((N : ℤ) + 1) x +
      ∑ m ∈ Finset.Icc (-(N : ℤ) + 1) (N : ℤ), (-1 : ℝ) ^ m * besselI m x := by
    rw [← Finset.add_sum_erase _ _ hhi, hmid2]
  have hnegN : (-1 : ℝ) ^ (-(N : ℤ)) = (-1 : ℝ) ^ N := by
    rw [neg_one_zpow_neg_real, zpow_natCast]
  have hsuccN : (-1 : ℝ) ^ ((N : ℤ) + 1) = -((-1 : ℝ) ^ N) := by
    rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]; ring
  rw [hS, hP, hnegN, hsuccN, besselI_neg]
  ring

/-- Exact derivative of the integrating-factor product `exp(x) * altPartition N x`. -/
theorem hasDerivAt_exp_altPartition (N : ℕ) (x : ℝ) :
    HasDerivAt (fun t => Real.exp t * altPartition N t)
      ((-1 : ℝ) ^ N * Real.exp x * (besselI N x + besselI (N + 1) x)) x := by
  have h := (Real.hasDerivAt_exp x).mul (hasDerivAt_altPartition N x)
  convert h using 1
  rw [altNum_identity]; ring

lemma altPartition_zero (N : ℕ) : altPartition N 0 = 1 := by
  unfold altPartition
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp [GenFun.besselI_at_zero]
  · intro d _ hd
    simp [GenFun.besselI_at_zero, hd]
  · intro h; exfalso; apply h; simp

/-- For every **even** `N`, `altPartition N x ≥ exp(-x) > 0` for all `x ≥ 0`, so there are NO
nonnegative zeros. -/
theorem even_altPartition_pos {N : ℕ} (hN : Even N) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ altPartition N x ∧ 0 < altPartition N x := by
  let g : ℝ → ℝ := fun t => Real.exp t * altPartition N t
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < deriv g t := fun t ht => by
    rw [(hasDerivAt_exp_altPartition N t).deriv, hN.neg_one_pow, one_mul]
    exact mul_pos (Real.exp_pos t) (add_pos (besselI_pos_of_pos ht N) (besselI_pos_of_pos ht (N + 1)))
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hasDerivAt_exp_altPartition N t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_exp_altPartition N t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [interior_Ici] at ht; exact (hg_deriv t ht).le)
  have h1 : 1 ≤ g x := by
    have := hg_mono (Set.mem_Ici.mpr le_rfl) hx hx
    simpa [g, altPartition_zero] using this
  have hge : Real.exp (-x) ≤ altPartition N x := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x), mul_comm]
    exact h1
  exact ⟨hge, lt_of_lt_of_le (Real.exp_pos (-x)) hge⟩

lemma altPartition_div_tendsto (N : ℕ) :
    Tendsto (fun x => altPartition N x / besselI 0 x) atTop (𝓝 ((-1 : ℝ) ^ N)) := by
  have hsum : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ d = (-1 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      have hsub : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
          insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsub, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
        neg_one_zpow_neg_real, zpow_natCast, pow_succ]
      ring
  rw [← hsum]
  have hterm : ∀ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Tendsto (fun x => (-1 : ℝ) ^ d * (besselI d x / besselI 0 x)) atTop (𝓝 ((-1 : ℝ) ^ d)) := by
    intro d _
    have h1 := normalized_asymptotic.tendsto_one d
    have h2 : Tendsto (fun x => besselI d x / besselI 0 x) atTop (𝓝 1) := by
      have := (Complex.continuous_re.tendsto (1 : ℂ)).comp h1
      simpa [Function.comp_def, normalized] using this
    simpa using h2.const_mul ((-1 : ℝ) ^ d)
  refine (tendsto_finsetSum _ hterm).congr fun x => ?_
  unfold altPartition
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => (mul_div_assoc _ _ _).symm

/-- For every **odd** `N`, `altPartition N` has a unique positive root `x_N > 0`. -/
theorem odd_altPartition_exists_unique_zero {N : ℕ} (hN : Odd N) :
    ∃! x : ℝ, 0 < x ∧ altPartition N x = 0 := by
  let g : ℝ → ℝ := fun t => Real.exp t * altPartition N t
  have hg_strictAnti : StrictAntiOn g (Set.Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t _ => (hasDerivAt_exp_altPartition N t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hasDerivAt_exp_altPartition N t).deriv, hN.neg_one_pow]
        have h1 : 0 < Real.exp t * (besselI N t + besselI (N + 1) t) :=
          mul_pos (Real.exp_pos t) (add_pos (besselI_pos_of_pos ht N) (besselI_pos_of_pos ht (N + 1)))
        linarith)
  have hneg_ev : ∀ᶠ x in atTop, altPartition N x < 0 := by
    have hlim := altPartition_div_tendsto N
    rw [hN.neg_one_pow] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx
    rcases div_neg_iff.mp hx with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact absurd (besselI_zero_pos x) h2.not_gt
    · exact h1
  obtain ⟨B, hBpos, hBneg⟩ : ∃ B : ℝ, 0 < B ∧ altPartition N B < 0 := by
    obtain ⟨M, hM⟩ := eventually_atTop.mp hneg_ev
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hM _ (le_max_left _ _)⟩
  have hcont : ContinuousOn g (Set.Icc 0 B) :=
    fun t _ => (hasDerivAt_exp_altPartition N t).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g B) (g 0) := by
    refine ⟨?_, ?_⟩
    · exact (mul_neg_of_pos_of_neg (Real.exp_pos B) hBneg).le
    · simp [g, altPartition_zero]
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc' hBpos.le hcont h0_mem
  have hx₀_pos : 0 < x₀ := by
    rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hpos
    · simp [g, altPartition_zero] at hx₀_eq
    · exact hpos
  have hx₀_zero : altPartition N x₀ = 0 :=
    (mul_eq_zero.mp hx₀_eq).resolve_left (Real.exp_pos x₀).ne'
  refine ⟨x₀, ⟨hx₀_pos, hx₀_zero⟩, ?_⟩
  rintro y ⟨hy_pos, hy_zero⟩
  have hgy : g y = g x₀ := by simp [g, hy_zero, hx₀_zero]
  exact hg_strictAnti.injOn hy_pos.le hx₀_pos.le hgy

/-- Sign of `altPartition N` on either side of its unique positive zero `x_N` for odd `N`. -/
theorem odd_altPartition_sign {N : ℕ} (hN : Odd N) {x₀ : ℝ} (hx₀_pos : 0 < x₀)
    (hx₀ : altPartition N x₀ = 0) :
    (∀ x, 0 ≤ x → x < x₀ → 0 < altPartition N x) ∧
    (∀ x, x₀ < x → altPartition N x < 0) := by
  let g : ℝ → ℝ := fun t => Real.exp t * altPartition N t
  have hg_strictAnti : StrictAntiOn g (Set.Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun t _ => (hasDerivAt_exp_altPartition N t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hasDerivAt_exp_altPartition N t).deriv, hN.neg_one_pow]
        have h1 : 0 < Real.exp t * (besselI N t + besselI (N + 1) t) :=
          mul_pos (Real.exp_pos t) (add_pos (besselI_pos_of_pos ht N) (besselI_pos_of_pos ht (N + 1)))
        linarith)
  have hgx₀ : g x₀ = 0 := by simp [g, hx₀]
  constructor
  · intro x hx0 hlt
    have hgt : 0 < g x := hgx₀ ▸ hg_strictAnti hx0 hx₀_pos.le hlt
    exact (mul_pos_iff_of_pos_left (Real.exp_pos x)).mp hgt
  · intro x hgt
    have hlt : g x < 0 := hgx₀ ▸ hg_strictAnti hx₀_pos.le (hx₀_pos.trans hgt).le hgt
    exact (mul_neg_iff.mp hlt).resolve_right (fun h => not_lt.mpr (Real.exp_pos x).le h.1) |>.2

/-- Direct translation to `T001_27.partition (T001_133.scale c) (θ + π) (N + 1) V z`:
at `twist z.arg θ = -1` (`c > 0`, `z ≠ 0`), even `N` has NO nonnegative volume zeros while odd `N`
has a unique positive finite-volume zero `V_N > 0`. -/
theorem odd_partition_exists_unique_zero {c : ℝ} (hc : 0 < c) (θ : ℝ) {z : ℂ} (hz : z ≠ 0)
    (htw : twist z.arg θ = -1) (N : ℕ) :
    (Even N → ∀ V : ℝ, 0 ≤ V → partition (scale c) (θ + Real.pi) (N + 1) V z ≠ 0) ∧
    (Odd N → ∃! V : ℝ, 0 < V ∧ partition (scale c) (θ + Real.pi) (N + 1) V z = 0) := by
  have hcz : 0 < 2 * c * ‖z‖ := mul_pos (mul_pos two_pos hc) (norm_pos_iff.mpr hz)
  constructor
  · intro hEven V hV
    rw [altPartition_eq_partition c θ V N hz htw, Complex.ofReal_ne_zero]
    exact (even_altPartition_pos hEven (mul_nonneg hcz.le hV)).2.ne'
  · intro hOdd
    obtain ⟨x₀, ⟨hx₀_pos, hx₀_zero⟩, hx₀_uniq⟩ := odd_altPartition_exists_unique_zero hOdd
    refine ⟨x₀ / (2 * c * ‖z‖), ⟨div_pos hx₀_pos hcz, ?_⟩, ?_⟩
    · rw [altPartition_eq_partition c θ _ N hz htw, mul_div_cancel₀ _ hcz.ne', hx₀_zero,
        Complex.ofReal_zero]
    · rintro V ⟨hV_pos, hV_zero⟩
      rw [altPartition_eq_partition c θ V N hz htw, Complex.ofReal_eq_zero] at hV_zero
      have hmul := hx₀_uniq (2 * c * ‖z‖ * V) ⟨mul_pos hcz hV_pos, hV_zero⟩
      exact (eq_div_iff hcz.ne').mpr (by linarith)

/-- Strict monotonicity of the odd-`N` positive zeros: `x_N < x_{N+2}`. -/
theorem odd_zero_strictMono {N : ℕ} (hN : Odd N) {x₁ x₂ : ℝ}
    (hx₁_pos : 0 < x₁) (hx₁ : altPartition N x₁ = 0)
    (hx₂_pos : 0 < x₂) (hx₂ : altPartition (N + 2) x₂ = 0) :
    x₁ < x₂ := by
  have hN2 : Odd (N + 2) := by rcases hN with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  let h : ℝ → ℝ := fun t => Real.exp t * (altPartition (N + 2) t - altPartition N t)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h
      (Real.exp t * ((besselI N t - besselI (N + 2) t) + (besselI (N + 1) t - besselI (N + 3) t))) t := by
    intro t
    have hsub := (hasDerivAt_exp_altPartition (N + 2) t).fun_sub (hasDerivAt_exp_altPartition N t)
    have hEq : (fun s => Real.exp s * altPartition (N + 2) s - Real.exp s * altPartition N s) = h := by
      funext s; simp only [h]; ring
    rw [hEq, hN2.neg_one_pow, hN.neg_one_pow] at hsub
    convert hsub using 1
    push_cast; ring
  have hdiff_pos : ∀ k : ℕ, ∀ t > 0, 0 < besselI k t - besselI (k + 2) t := fun k t ht => by
    have hrec := besselI_recurrence_real ((k : ℤ) + 1) t
    have h1 : besselI (((k : ℤ) + 1) - 1) t = besselI k t := by rw [add_sub_cancel_right]
    have h2 : besselI (((k : ℤ) + 1) + 1) t = besselI (k + 2) t := by congr 1
    rw [h1, h2] at hrec
    have hlhs : 0 < (((k : ℤ) + 1 : ℤ) : ℝ) * besselI ((k : ℤ) + 1) t :=
      mul_pos (by exact_mod_cast (by omega : 0 < (k : ℤ) + 1)) (besselI_pos_of_pos ht _)
    have hrhs : 0 < (t / 2) * (besselI k t - besselI (k + 2) t) := hrec ▸ hlhs
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hrhs
  have hh_strictMono : StrictMonoOn h (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        rw [(hh_deriv t).deriv]
        have h2 : 0 < besselI ((N : ℤ) + 1) t - besselI ((N : ℤ) + 3) t := by
          have := hdiff_pos (N + 1) t ht
          simpa only [Nat.cast_add, Nat.cast_one, show (N : ℤ) + 1 + 2 = (N : ℤ) + 3 by omega] using this
        exact mul_pos (Real.exp_pos t) (add_pos (hdiff_pos N t ht) h2))
  have hh0 : h 0 = 0 := by simp [h, altPartition_zero]
  have hh_x1_pos : 0 < h x₁ :=
    hh0 ▸ hh_strictMono (Set.mem_Ici.mpr le_rfl) hx₁_pos.le hx₁_pos
  have hP2_x1_pos : 0 < altPartition (N + 2) x₁ := by
    simp only [h, hx₁, sub_zero] at hh_x1_pos
    exact (mul_pos_iff_of_pos_left (Real.exp_pos x₁)).mp hh_x1_pos
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hP2_x1_pos.ne' hx₂
  · exact not_lt.mpr hP2_x1_pos.le ((odd_altPartition_sign hN2 hx₂_pos hx₂).2 x₁ hlt)

/-- At the positive zero `x₀ > 0` of `altPartition N` (for odd `N`), the numerator / derivative
`altNum N x₀` is strictly negative (never zero). -/
theorem altNum_neg_at_zero {N : ℕ} (hN : Odd N) {x₀ : ℝ} (hx₀_pos : 0 < x₀)
    (hx₀ : altPartition N x₀ = 0) :
    altNum N x₀ = -(besselI N x₀ + besselI (N + 1) x₀) ∧ altNum N x₀ < 0 := by
  have heq : altNum N x₀ = -(besselI N x₀ + besselI (N + 1) x₀) := by
    rw [altNum_identity, hx₀, hN.neg_one_pow]; ring
  exact ⟨heq, by rw [heq]; linarith [besselI_pos_of_pos hx₀_pos N, besselI_pos_of_pos hx₀_pos (N + 1)]⟩

/-- Across the unique positive zero `x₀ > 0` of `altPartition N` (for odd `N`), the ratio
`altNum N x / altPartition N x` has a non-removable sign-changing divergence: it tends to `-∞`
from the left (`𝓝[<] x₀`) and `+∞` from the right (`𝓝[>] x₀`) (at `x = x₀` itself Lean's totalized
division returns `0`). -/
theorem altRatio_tendsto_nhdsWithin {N : ℕ} (hN : Odd N) {x₀ : ℝ} (hx₀_pos : 0 < x₀)
    (hx₀ : altPartition N x₀ = 0) :
    Tendsto (fun x => altNum N x / altPartition N x) (𝓝[<] x₀) atBot ∧
    Tendsto (fun x => altNum N x / altPartition N x) (𝓝[>] x₀) atTop := by
  obtain ⟨_, hnum_neg⟩ := altNum_neg_at_zero hN hx₀_pos hx₀
  have hsign := odd_altPartition_sign hN hx₀_pos hx₀
  have hcont_num : Continuous (altNum N) := by
    unfold altNum
    refine continuous_finsetSum _ fun d _ =>
      continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (besselI_deriv (d - 1) x).continuousAt)
  have hcont_den : Continuous (altPartition N) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_altPartition N x).continuousAt
  constructor
  · have hden_pos : Tendsto (altPartition N) (𝓝[<] x₀) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hcont_den.tendsto x₀).mono_left nhdsWithin_le_nhds |>.trans (by rw [hx₀])) ?_
      filter_upwards [Ioo_mem_nhdsLT hx₀_pos] with x hx
      exact hsign.1 x hx.1.le hx.2
    have hinv : Tendsto (fun x => (altPartition N x)⁻¹) (𝓝[<] x₀) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_pos
    have hmul := Tendsto.neg_mul_atTop hnum_neg
      ((hcont_num.tendsto x₀).mono_left nhdsWithin_le_nhds) hinv
    simpa [div_eq_mul_inv] using hmul
  · have hden_neg : Tendsto (altPartition N) (𝓝[>] x₀) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hcont_den.tendsto x₀).mono_left nhdsWithin_le_nhds |>.trans (by rw [hx₀])) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact hsign.2 x hx
    have hinv : Tendsto (fun x => (altPartition N x)⁻¹) (𝓝[>] x₀) atBot :=
      tendsto_inv_nhdsLT_zero.comp hden_neg
    have hmul := Tendsto.neg_mul_atBot hnum_neg
      ((hcont_num.tendsto x₀).mono_left nhdsWithin_le_nhds) hinv
    simpa [div_eq_mul_inv] using hmul

/-- Across the unique positive finite-volume zero `V₀ > 0` for odd `N`, `c > 0`, `z ≠ 0`, and
`twist z.arg θ = -1`, both `rightInsertion` and `leftInsertion` diverge in norm on the punctured
neighborhood (their norms tend to `+∞` as `V → V₀`, `V ≠ V₀`, ruling out a removable singularity;
at `V = V₀` itself Lean's totalized division returns `0`). -/
theorem insertion_pole_at_odd_zero {c : ℝ} (hc : 0 < c) (θ : ℝ) {z : ℂ} (hz : z ≠ 0)
    (htw : twist z.arg θ = -1) {N : ℕ} (hN : Odd N) {V₀ : ℝ} (hV₀_pos : 0 < V₀)
    (hV₀ : partition (scale c) (θ + Real.pi) (N + 1) V₀ z = 0) :
    Tendsto (fun V => ‖rightInsertion (scale c) (θ + Real.pi) z (N + 1) V‖) (𝓝[≠] V₀) atTop ∧
    Tendsto (fun V => ‖leftInsertion (scale c) (θ + Real.pi) z (N + 1) V‖) (𝓝[≠] V₀) atTop := by
  have hcz : 0 < 2 * c * ‖z‖ := mul_pos (mul_pos two_pos hc) (norm_pos_iff.mpr hz)
  have hx₀_pos : 0 < 2 * c * ‖z‖ * V₀ := mul_pos hcz hV₀_pos
  have hx₀ : altPartition N (2 * c * ‖z‖ * V₀) = 0 := by
    rw [altPartition_eq_partition c θ V₀ N hz htw, Complex.ofReal_eq_zero] at hV₀
    exact hV₀
  have hright_eq : ∀ V : ℝ, V ≠ 0 →
      ‖rightInsertion (scale c) (θ + Real.pi) z (N + 1) V‖ =
        c * |altNum N (2 * c * ‖z‖ * V) / altPartition N (2 * c * ‖z‖ * V)| := by
    intro V hV
    rw [rightInsertion, ← sum_right c θ V N hz]
    have hsum_w : (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), wirtinger (Z c θ V d) z) =
        (V : ℂ) * (c : ℂ) * Complex.exp (-(Complex.I * (z.arg : ℂ))) *
          (altNum N (2 * c * ‖z‖ * V) : ℂ) := by
      rw [altNum, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [right_sector c θ V d hz, htw, real_argument, scale_at,
        show ((-1 : ℂ) ^ d) = (((-1 : ℝ) ^ d : ℝ) : ℂ) by
          rw [Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one]]
      push_cast; ring
    rw [hsum_w, altPartition_eq_partition c θ V N hz htw]
    have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
    have hfrac : -((V : ℂ) * (c : ℂ) * Complex.exp (-(Complex.I * (z.arg : ℂ))) *
        (altNum N (2 * c * ‖z‖ * V) : ℂ)) /
        ((V : ℂ) * (altPartition N (2 * c * ‖z‖ * V) : ℂ)) =
        -(c : ℂ) * Complex.exp (-(Complex.I * (z.arg : ℂ))) *
          (((altNum N (2 * c * ‖z‖ * V) / altPartition N (2 * c * ‖z‖ * V) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_div]
      field_simp [hVc]
    rw [hfrac, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc.le,
      Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-(Complex.I * (z.arg : ℂ)))‖ = 1 := by
      rw [show -(Complex.I * (z.arg : ℂ)) = ((-z.arg : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  have hnorm_right : Tendsto (fun V => ‖rightInsertion (scale c) (θ + Real.pi) z (N + 1) V‖)
      (𝓝[≠] V₀) atTop := by
    have hratio := altRatio_tendsto_nhdsWithin hN hx₀_pos hx₀
    have habs_lt : Tendsto (fun x => |altNum N x / altPartition N x|) (𝓝[<] (2 * c * ‖z‖ * V₀)) atTop :=
      tendsto_abs_atBot_atTop.comp hratio.1
    have habs_gt : Tendsto (fun x => |altNum N x / altPartition N x|) (𝓝[>] (2 * c * ‖z‖ * V₀)) atTop :=
      tendsto_abs_atTop_atTop.comp hratio.2
    have habs_ne : Tendsto (fun x => |altNum N x / altPartition N x|) (𝓝[≠] (2 * c * ‖z‖ * V₀)) atTop := by
      rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
      exact ⟨habs_lt, habs_gt⟩
    have hmap : Tendsto (fun V : ℝ => 2 * c * ‖z‖ * V) (𝓝[≠] V₀) (𝓝[≠] (2 * c * ‖z‖ * V₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.mul continuous_id).tendsto V₀ |>.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with V hV
      exact fun heq => hV (mul_left_cancel₀ hcz.ne' heq)
    have hcomp := (Tendsto.const_mul_atTop hc (habs_ne.comp hmap))
    refine hcomp.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hV₀_pos)] with V hV
    exact (hright_eq V hV.ne').symm
  refine ⟨hnorm_right, ?_⟩
  refine hnorm_right.congr fun V => ?_
  rw [left_eq, RCLike.norm_conj]

end FiniteVolumeZeros

/-! ## Section 3: Smoothness through `z = 0` and the `m → 0+` limit -/

section MasslessLimit

/-- Real-`C^∞` extension of `T001_133.Z c θ V d` to all of `ℂ` (including `z = 0`). -/
def Z_ext (c θ V : ℝ) (d : ℤ) (z : ℂ) : ℂ :=
  (if 0 ≤ d then (-phaseExp θ) ^ d.natAbs * z ^ d.natAbs
   else (-conj (phaseExp θ)) ^ d.natAbs * conj z ^ d.natAbs) *
    (besselF (c * V) d.natAbs (Complex.normSq z) : ℂ)

/-- `Z_ext` agrees with `T001_133.Z` at every `z ≠ 0`, and evaluates to `δ_{d,0}` at `z = 0`. -/
theorem Z_ext_eq_Z (c θ V : ℝ) (d : ℤ) :
    (∀ z : ℂ, z ≠ 0 → Z_ext c θ V d z = Z c θ V d z) ∧
    Z_ext c θ V d 0 = if d = 0 then 1 else 0 := by
  constructor
  · intro z hz
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hscale : 2 * scale c (Complex.normSq z) * V = 2 * (c * V) * ‖z‖ := by
      rw [scale_at]; ring
    have hans := bessel_ansatz_all (c * V) d ‖z‖
    rw [← Complex.normSq_eq_norm_sq] at hans
    rw [Z, hscale, hans, Complex.ofReal_mul, Complex.ofReal_pow, Z_ext, ← mul_assoc]
    congr 1
    by_cases hd : 0 ≤ d
    · simp only [hd, ↓reduceIte]
      have hd_eq : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd
      conv_rhs => rw [← hd_eq, zpow_natCast]
      rw [phase_shift_pi, phase, Int.natAbs_natCast]
      have : phaseExp θ * (z / (‖z‖ : ℂ)) * (-1) = (-phaseExp θ * z) / (‖z‖ : ℂ) := by ring
      rw [this, div_pow, mul_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    · simp only [hd, ↓reduceIte]
      have hd_eq : d = -(d.natAbs : ℤ) := by omega
      conv_rhs => rw [hd_eq, zpow_neg, zpow_natCast, ← inv_pow, ← phase_star]
      rw [phase_shift_pi, phase, map_mul, map_mul, map_div₀, map_neg, map_one,
        Complex.conj_ofReal, Int.natAbs_neg, Int.natAbs_natCast]
      have : conj (phaseExp θ) * (conj z / (‖z‖ : ℂ)) * (-1) =
          (-conj (phaseExp θ) * conj z) / (‖z‖ : ℂ) := by ring
      rw [this, div_pow, mul_pow, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  · rw [Z_ext, map_zero, Complex.normSq_zero, besselF_zero]
    split_ifs with hd hd0 hd0
    · subst hd0; simp
    · have hna : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd0
      rw [zero_pow hna, mul_zero, zero_mul]
    · subst hd0; exact absurd le_rfl hd
    · have hna : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd0
      rw [zero_pow hna, mul_zero, zero_mul]

/-- The real power series `besselF β k` is `C^∞` (`ContDiff ℝ ⊤`) on all of `ℝ` (proved via its
power series expansion). -/
theorem besselF_contDiff (β : ℝ) (k : ℕ) : ContDiff ℝ (⊤ : WithTop ℕ∞) (besselF β k) := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ (besselCoeff β k)
  have hrad : p.radius = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc => ?_
    lift c to NNReal using hc.ne_top
    let r : NNReal := c + 1
    have hcr : (c : ENNReal) < (r : ENNReal) := by
      exact_mod_cast (lt_add_one (c : ℝ))
    refine lt_of_lt_of_le hcr ?_
    refine p.le_radius_of_bound ((|β| ^ k / (k.factorial : ℝ)) * Real.exp (β ^ 2 * (r : ℝ))) fun n => ?_
    have hp_norm : ‖p n‖ ≤ |besselCoeff β k n| := by
      refine ContinuousMultilinearMap.opNorm_le_bound (abs_nonneg _) fun v => ?_
      simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        List.prod_ofFn, Finset.abs_prod, le_refl]
    have h1 := norm_besselCoeff_mul_le β k n (r : ℝ)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg r.coe_nonneg,
      abs_of_nonneg r.coe_nonneg] at h1
    have h2 : (β ^ 2 * (r : ℝ)) ^ n / (n.factorial : ℝ) ≤ Real.exp (β ^ 2 * (r : ℝ)) :=
      Real.pow_div_factorial_le_exp (β ^ 2 * (r : ℝ)) (by positivity) n
    exact (mul_le_mul_of_nonneg_right hp_norm (pow_nonneg r.coe_nonneg n)).trans
      (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  have hps : HasFPowerSeriesOnBall (besselF β k) p 0 ⊤ := {
    r_le := hrad ▸ le_rfl
    r_pos := ENNReal.zero_lt_top
    hasSum := fun {y} _ => by
      rw [zero_add]
      have h := (summable_besselCoeff_mul β k y).hasSum
      refine h.congr_fun fun j => ?_
      simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
  }
  have han : AnalyticOnNhd ℝ (besselF β k) Set.univ := fun y _ => hps.analyticAt_of_mem (by simp)
  exact contDiffOn_univ.mp (han.contDiffOn uniqueDiffOn_univ)

/-- `Z_ext c θ V d` is `C^∞` on all of `ℂ` (over `ℝ`), including at `z = 0`. -/
theorem Z_ext_contDiff (c θ V : ℝ) (d : ℤ) : ContDiff ℝ (⊤ : WithTop ℕ∞) (Z_ext c θ V d) := by
  unfold Z_ext
  have hnormSq : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun z : ℂ => Complex.normSq z) := by
    have heq : (fun z : ℂ => Complex.normSq z) = fun z : ℂ => z.re * z.re + z.im * z.im := by
      funext z; exact Complex.normSq_apply z
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hbes : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun z : ℂ => (besselF (c * V) d.natAbs (Complex.normSq z) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((besselF_contDiff (c * V) d.natAbs).comp hnormSq)
  split_ifs
  · exact (contDiff_const.mul (contDiff_id.pow d.natAbs)).mul hbes
  · exact (contDiff_const.mul (Complex.conjCLE.contDiff.pow d.natAbs)).mul hbes

lemma wirtinger_continuous_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : WithTop ℕ∞) f) :
    Continuous (wirtinger f) ∧ Continuous (barWirtinger f) := by
  have h1 : ContDiff ℝ 1 f := hf.of_le le_top
  have hdir (v : ℂ) : (fun z : ℂ => deriv (fun t : ℝ => f (z + (t : ℂ) * v)) 0) =
      fun z : ℂ => fderiv ℝ f z v := by
    funext z
    have hfd : HasFDerivAt f (fderiv ℝ f z) (z + ((0 : ℝ) : ℂ) * v) := by
      simpa using (h1.differentiable (by norm_num) z).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
    exact (hfd.comp_hasDerivAt (0 : ℝ) hline).deriv
  have hcont (v : ℂ) : Continuous (fun z : ℂ => deriv (fun t : ℝ => f (z + (t : ℂ) * v)) 0) := by
    rw [hdir v]
    exact (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  constructor
  · unfold wirtinger
    exact ((hcont 1).sub (continuous_const.mul (hcont Complex.I))).div_const 2
  · unfold barWirtinger
    exact ((hcont 1).add (continuous_const.mul (hcont Complex.I))).div_const 2

lemma wirtinger_eq_of_eventuallyEq {f g : ℂ → ℂ} {z : ℂ} (hfg : f =ᶠ[𝓝 z] g) :
    wirtinger f z = wirtinger g z ∧ barWirtinger f z = barWirtinger g z := by
  have hd (v : ℂ) : deriv (fun t : ℝ => f (z + (t : ℂ) * v)) 0 =
      deriv (fun t : ℝ => g (z + (t : ℂ) * v)) 0 := by
    refine Filter.EventuallyEq.deriv_eq ?_
    have hcont : ContinuousAt (fun t : ℝ => z + (t : ℂ) * v) 0 := by fun_prop
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, f (z + (t : ℂ) * v) = g (z + (t : ℂ) * v) :=
      hcont.eventually (by simpa using hfg.eventually)
    exact hmem
  exact ⟨by unfold wirtinger; rw [hd 1, hd Complex.I], by unfold barWirtinger; rw [hd 1, hd Complex.I]⟩

/-- Global Wirtinger shift identities for `Z_ext` valid on ALL of `ℂ` (including `z = 0`). -/
theorem Z_ext_wirtinger (c θ V : ℝ) (d : ℤ) (z : ℂ) :
    wirtinger (Z_ext c θ V d) z = -(c : ℂ) * (V : ℂ) * phaseExp θ * Z_ext c θ V (d - 1) z ∧
    barWirtinger (Z_ext c θ V d) z = -(c : ℂ) * (V : ℂ) * conj (phaseExp θ) * Z_ext c θ V (d + 1) z := by
  have hcont_w := wirtinger_continuous_of_contDiff (Z_ext_contDiff c θ V d)
  have hcont_r : Continuous (fun w => -(c : ℂ) * (V : ℂ) * phaseExp θ * Z_ext c θ V (d - 1) w) :=
    continuous_const.mul (Z_ext_contDiff c θ V (d - 1)).continuous
  have hcont_l : Continuous (fun w => -(c : ℂ) * (V : ℂ) * conj (phaseExp θ) * Z_ext c θ V (d + 1) w) :=
    continuous_const.mul (Z_ext_contDiff c θ V (d + 1)).continuous
  have hdense : Dense ({(0 : ℂ)}ᶜ : Set ℂ) := dense_compl_singleton (0 : ℂ)
  have heq_ne : ∀ w : ℂ, w ≠ 0 →
      wirtinger (Z_ext c θ V d) w = -(c : ℂ) * (V : ℂ) * phaseExp θ * Z_ext c θ V (d - 1) w ∧
      barWirtinger (Z_ext c θ V d) w = -(c : ℂ) * (V : ℂ) * conj (phaseExp θ) * Z_ext c θ V (d + 1) w := by
    intro w hw
    have hev : Z_ext c θ V d =ᶠ[𝓝 w] Z c θ V d := by
      filter_upwards [isOpen_ne.mem_nhds hw] with y hy
      exact (Z_ext_eq_Z c θ V d).1 y hy
    have hweq := wirtinger_eq_of_eventuallyEq hev
    rw [hweq.1, hweq.2, (Z_ext_eq_Z c θ V (d - 1)).1 w hw, (Z_ext_eq_Z c θ V (d + 1)).1 w hw]
    rw [right_sector c θ V d hw, left_sector c θ V d hw, Z, Z, real_argument, real_argument]
    have htw_eq : twist w.arg θ = phase (θ + Real.pi) w := (phase_twist θ hw).symm
    have htw_ne : twist w.arg θ ≠ 0 := twist_ne_zero w.arg θ
    have hpe1 : twist w.arg θ * Complex.exp (-(Complex.I * (w.arg : ℂ))) = -phaseExp θ := by
      rw [twist, phaseExp, neg_mul, ← Complex.exp_add]
      congr 2; ring
    have hpe2 : (twist w.arg θ)⁻¹ * Complex.exp (Complex.I * (w.arg : ℂ)) = -conj (phaseExp θ) := by
      rw [twist, inv_neg, neg_mul, ← Complex.exp_neg, ← Complex.exp_add, phaseExp,
        ← Complex.exp_conj]
      congr 2; simp [Complex.conj_I]; ring
    have hpe1' : Complex.exp (-(Complex.I * (w.arg : ℂ))) = -phaseExp θ * (twist w.arg θ)⁻¹ := by
      rw [← hpe1]; field_simp [htw_ne]
    have hpe2' : Complex.exp (Complex.I * (w.arg : ℂ)) = -conj (phaseExp θ) * twist w.arg θ := by
      rw [← hpe2]; field_simp [htw_ne]
    constructor
    · rw [← htw_eq, zpow_sub_one₀ htw_ne, hpe1']; ring
    · rw [← htw_eq, zpow_add_one₀ htw_ne, hpe2']; ring
  have h1 : wirtinger (Z_ext c θ V d) = fun w => -(c : ℂ) * (V : ℂ) * phaseExp θ * Z_ext c θ V (d - 1) w :=
    hcont_w.1.ext_on hdense hcont_r fun w hw => (heq_ne w hw).1
  have h2 : barWirtinger (Z_ext c θ V d) = fun w => -(c : ℂ) * (V : ℂ) * conj (phaseExp θ) * Z_ext c θ V (d + 1) w :=
    hcont_w.2.ext_on hdense hcont_l fun w hw => (heq_ne w hw).2
  exact ⟨congrFun h1 z, congrFun h2 z⟩

/-- Massless limit `m → 0+` of the fixed-sector Bessel weight `sectorZ (c * m) V α θ d`. -/
theorem sectorZ_tendsto_massless (c V α θ : ℝ) (d : ℤ) :
    Tendsto (fun m : ℝ => sectorZ (↑(c * m)) V α θ d) (𝓝[>] 0)
      (𝓝 (if d = 0 then (1 : ℂ) else 0)) := by
  have hcont : Continuous (fun m : ℝ => sectorZ (↑(c * m)) V α θ d) := by
    have heq : (fun m : ℝ => sectorZ (↑(c * m)) V α θ d) =
        fun m : ℝ => twist α θ ^ d * (besselI d (2 * c * V * m) : ℂ) := by
      funext m
      rw [sectorZ, show 2 * ((↑(c * m) : ℂ) * (V : ℂ)) = ((2 * c * V * m : ℝ) : ℂ) by push_cast; ring,
        besselIC_ofReal]
    rw [heq]
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    exact (continuous_iff_continuousAt.mpr fun x => (besselI_deriv d x).continuousAt).comp
      (continuous_const.mul continuous_id)
  have h0 : sectorZ (↑(c * (0 : ℝ))) V α θ d = if d = 0 then 1 else 0 := by
    rw [sectorZ, mul_zero, Complex.ofReal_zero, zero_mul, mul_zero,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, besselIC_ofReal, GenFun.besselI_at_zero]
    split_ifs with hd
    · subst hd; simp
    · simp
  rw [← h0]
  exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- Massless limit `m → 0+` of the unnormalized fixed-sector correlator `sectorCorr`:
only `d = 0` (`→ S • 1`), `d = 1` (`→ -(H c e^{iθ}) P_R`), and `d = -1` (`→ -(H c e^{-iθ}) P_L`)
survive; all `|d| ≥ 2` vanish. -/
theorem sectorCorr_tendsto_massless {R : Type*} [Ring R] [Algebra ℂ R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousSMul ℂ R] (G : R) (H S : ℂ) (c V α θ : ℝ) (d : ℤ) :
    Tendsto (fun m : ℝ => sectorCorr G H S (↑(c * m)) V m α θ d) (𝓝[>] 0)
      (𝓝 (if d = 0 then S • (1 : R)
          else if d = 1 then chi G 0 (-(H * (c : ℂ) * phaseExp θ))
          else if d = -1 then chi G (-(H * (c : ℂ) * conj (phaseExp θ))) 0
          else 0)) := by
  have hb_lim (k : ℤ) :
      Tendsto (fun m : ℝ => besselIC k (2 * ((↑(c * m) : ℂ) * (V : ℂ)))) (𝓝[>] 0)
        (𝓝 (if k = 0 then (1 : ℂ) else 0)) := by
    have hcont : Continuous (fun m : ℝ => (besselI k (2 * c * V * m) : ℂ)) :=
      Complex.continuous_ofReal.comp
        ((continuous_iff_continuousAt.mpr fun x => (besselI_deriv k x).continuousAt).comp
          (continuous_const.mul continuous_id))
    have h0 : (besselI k (2 * c * V * 0) : ℂ) = if k = 0 then 1 else 0 := by
      rw [mul_zero, GenFun.besselI_at_zero]; split_ifs <;> simp
    have ht : Tendsto (fun m : ℝ => (besselI k (2 * c * V * m) : ℂ)) (𝓝[>] 0)
        (𝓝 (if k = 0 then (1 : ℂ) else 0)) := by
      rw [← h0]; exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ht.congr fun m => ?_
    rw [show 2 * ((↑(c * m) : ℂ) * (V : ℂ)) = ((2 * c * V * m : ℝ) : ℂ) by push_cast; ring,
      besselIC_ofReal]
  have htw_R : twist α θ * Complex.exp (-(Complex.I * (α : ℂ))) = -phaseExp θ := by
    rw [twist, phaseExp, neg_mul, ← Complex.exp_add]
    congr 2; ring
  have htw_L : (twist α θ)⁻¹ * Complex.exp (Complex.I * (α : ℂ)) = -conj (phaseExp θ) := by
    rw [twist, inv_neg, neg_mul, ← Complex.exp_neg, ← Complex.exp_add, phaseExp, ← Complex.exp_conj]
    congr 2; simp [Complex.conj_I]; ring
  have hrew : ∀ m : ℝ, m ≠ 0 →
      sectorCorr G H S (↑(c * m)) V m α θ d =
        (S * (twist α θ ^ d * besselIC d (2 * ((↑(c * m) : ℂ) * (V : ℂ))))) • (1 : R) +
        (H * (c : ℂ) * twist α θ ^ d * Complex.exp (Complex.I * (α : ℂ)) *
          besselIC (d + 1) (2 * ((↑(c * m) : ℂ) * (V : ℂ)))) • projL G +
        (H * (c : ℂ) * twist α θ ^ d * Complex.exp (-(Complex.I * (α : ℂ))) *
          besselIC (d - 1) (2 * ((↑(c * m) : ℂ) * (V : ℂ)))) • projR G := by
    intro m hm
    have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    unfold sectorCorr chi
    rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : H / (m : ℂ) * (↑(c * m) : ℂ) = H * (c : ℂ) := by push_cast; field_simp [hmc]
    rw [h1]
    have hL : twist α θ ^ d * (H * (c : ℂ)) * (Complex.exp (Complex.I * ↑α) *
        besselIC (d + 1) (2 * (↑(c * m) * ↑V))) =
        H * ↑c * twist α θ ^ d * Complex.exp (Complex.I * ↑α) *
          besselIC (d + 1) (2 * (↑(c * m) * ↑V)) := by ring
    have hR : twist α θ ^ d * (H * (c : ℂ)) * (Complex.exp (-(Complex.I * ↑α)) *
        besselIC (d - 1) (2 * (↑(c * m) * ↑V))) =
        H * ↑c * twist α θ ^ d * Complex.exp (-(Complex.I * ↑α)) *
          besselIC (d - 1) (2 * (↑(c * m) * ↑V)) := by ring
    have hS : twist α θ ^ d * (S * besselIC d (2 * (↑(c * m) * ↑V))) =
        S * (twist α θ ^ d * besselIC d (2 * (↑(c * m) * ↑V))) := by ring
    rw [hL, hR, hS]
    abel
  have ht1 := ((hb_lim d).const_mul (twist α θ ^ d) |>.const_mul S).smul_const (1 : R)
  have ht2 := ((hb_lim (d + 1)).const_mul (H * (c : ℂ) * twist α θ ^ d * Complex.exp (Complex.I * (α : ℂ)))).smul_const (projL G)
  have ht3 := ((hb_lim (d - 1)).const_mul (H * (c : ℂ) * twist α θ ^ d * Complex.exp (-(Complex.I * (α : ℂ))))).smul_const (projR G)
  have htot := (ht1.add ht2).add ht3
  have hlim_eq :
      (S * (twist α θ ^ d * if d = 0 then (1 : ℂ) else 0)) • (1 : R) +
      (H * (c : ℂ) * twist α θ ^ d * Complex.exp (Complex.I * (α : ℂ)) * if d + 1 = 0 then 1 else 0) • projL G +
      (H * (c : ℂ) * twist α θ ^ d * Complex.exp (-(Complex.I * (α : ℂ))) * if d - 1 = 0 then 1 else 0) • projR G =
      if d = 0 then S • (1 : R)
      else if d = 1 then chi G 0 (-(H * (c : ℂ) * phaseExp θ))
      else if d = -1 then chi G (-(H * (c : ℂ) * conj (phaseExp θ))) 0
      else 0 := by
    by_cases h0 : d = 0
    · subst h0; simp
    · by_cases h1 : d = 1
      · subst h1
        simp only [one_ne_zero, ↓reduceIte, show (1 : ℤ) + 1 ≠ 0 by omega, sub_self, mul_zero,
          zero_smul, add_zero, zero_add, mul_one, zpow_one, chi]
        rw [show H * (c : ℂ) * twist α θ * Complex.exp (-(Complex.I * (α : ℂ))) =
          H * (c : ℂ) * (twist α θ * Complex.exp (-(Complex.I * (α : ℂ)))) by ring, htw_R]
        congr 1; ring
      · by_cases hm1 : d = -1
        · subst hm1
          simp only [show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceIte,
            show (-1 : ℤ) + 1 = 0 by omega, show (-1 : ℤ) - 1 ≠ 0 by omega, mul_zero,
            zero_smul, add_zero, zero_add, mul_one, zpow_neg_one, chi]
          rw [show H * (c : ℂ) * (twist α θ)⁻¹ * Complex.exp (Complex.I * (α : ℂ)) =
            H * (c : ℂ) * ((twist α θ)⁻¹ * Complex.exp (Complex.I * (α : ℂ))) by ring, htw_L]
          congr 1; ring
        · have hp1 : d + 1 ≠ 0 := by omega
          have hm1' : d - 1 ≠ 0 := by omega
          simp [h0, h1, hm1, hp1, hm1']
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  exact (hrew m hm.ne').symm

/-- For `d = 0`, the normalized fixed-sector ratio converges to `S • 1` as `m → 0+`. -/
theorem fixedSectorRatio_zero_tendsto_massless {R : Type*} [Ring R] [Algebra ℂ R]
    [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (G : R) (H S : ℂ) (c V α θ : ℝ) :
    Tendsto (fun m : ℝ => (sectorZ (↑(c * m)) V α θ 0)⁻¹ • sectorCorr G H S (↑(c * m)) V m α θ 0)
      (𝓝[>] 0) (𝓝 (S • (1 : R))) := by
  have hZ : Tendsto (fun m : ℝ => (sectorZ (↑(c * m)) V α θ 0)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have h := (sectorZ_tendsto_massless c V α θ 0).inv₀ (by simp)
    simpa using h
  have hC := sectorCorr_tendsto_massless G H S c V α θ 0
  simp only [↓reduceIte] at hC
  simpa using hZ.smul hC

lemma besselI_ratio_step_massless (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℝ => besselI ((k + 1 : ℕ) : ℤ) (2 * a * m) / besselI (k : ℤ) (2 * a * m))
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun m : ℝ => m * (besselI (k : ℤ) (2 * a * m) / besselI ((k + 1 : ℕ) : ℤ) (2 * a * m)))
      (𝓝[>] 0) (𝓝 (((k + 1 : ℕ) : ℝ) / a)) := by
  have hf_cont (n : ℕ) : Continuous (fun m : ℝ => besselF a n (m ^ 2)) :=
    (besselF_contDiff a n).continuous.comp (continuous_pow 2)
  have hf0 (n : ℕ) : besselF a n (0 ^ 2) = a ^ n / (n.factorial : ℝ) := by
    rw [zero_pow (by norm_num), besselF_zero]
  have hfn_pos (n : ℕ) : 0 < a ^ n / (n.factorial : ℝ) := by positivity
  have hlim_up : Tendsto (fun m : ℝ => m * (besselF a (k + 1) (m ^ 2) / besselF a k (m ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have hq : Tendsto (fun m : ℝ => besselF a (k + 1) (m ^ 2) / besselF a k (m ^ 2)) (𝓝[>] 0)
        (𝓝 (besselF a (k + 1) (0 ^ 2) / besselF a k (0 ^ 2))) :=
      (((hf_cont (k + 1)).tendsto 0).div ((hf_cont k).tendsto 0)
        (by rw [hf0]; exact (hfn_pos k).ne')).mono_left nhdsWithin_le_nhds
    have hm : Tendsto (fun m : ℝ => m) (𝓝[>] 0) (𝓝 0) :=
      (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hm.mul hq
  have hup : Tendsto (fun m : ℝ => besselI ((k + 1 : ℕ) : ℤ) (2 * a * m) / besselI (k : ℤ) (2 * a * m))
      (𝓝[>] 0) (𝓝 0) := by
    refine hlim_up.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    have h1 := bessel_ansatz_all a (k + 1 : ℕ) m
    have h2 := bessel_ansatz_all a (k : ℕ) m
    simp only [Int.natAbs_natCast] at h1 h2
    rw [h1, h2, pow_succ]
    have hmk : m ^ k ≠ 0 := pow_ne_zero k (Set.mem_Ioi.mp hm).ne'
    field_simp [hmk]; ring
  have hdn : Tendsto (fun m : ℝ => m * (besselI (k : ℤ) (2 * a * m) / besselI ((k + 1 : ℕ) : ℤ) (2 * a * m)))
      (𝓝[>] 0) (𝓝 (((k + 1 : ℕ) : ℝ) / a)) := by
    have hq : Tendsto (fun m : ℝ => besselF a k (m ^ 2) / besselF a (k + 1) (m ^ 2)) (𝓝[>] 0)
        (𝓝 (besselF a k (0 ^ 2) / besselF a (k + 1) (0 ^ 2))) :=
      (((hf_cont k).tendsto 0).div ((hf_cont (k + 1)).tendsto 0)
        (by rw [hf0]; exact (hfn_pos (k + 1)).ne')).mono_left nhdsWithin_le_nhds
    have hval : besselF a k (0 ^ 2) / besselF a (k + 1) (0 ^ 2) = ((k + 1 : ℕ) : ℝ) / a := by
      rw [hf0, hf0, pow_succ, Nat.factorial_succ]
      push_cast
      have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp [h1, ha.ne']
    rw [hval] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    have h1 := bessel_ansatz_all a (k + 1 : ℕ) m
    have h2 := bessel_ansatz_all a (k : ℕ) m
    simp only [Int.natAbs_natCast] at h1 h2
    rw [h1, h2, pow_succ]
    have hm0 : m ≠ 0 := (Set.mem_Ioi.mp hm).ne'
    have hmk : m ^ k ≠ 0 := pow_ne_zero k hm0
    field_simp [hmk, hm0]; ring
  exact ⟨hup, hdn⟩

/-- In a complex algebra with continuous addition and scalar multiplication, for `d ≥ 1`,
`c > 0`, and `V > 0`, the product of `m` and the normalized fixed-sector ratio tends to
`(H * d / V * exp(-i α)) • projR G` as `m → 0+`. -/
theorem fixedSectorRatio_pos_residue {R : Type*} [Ring R] [Algebra ℂ R]
    [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (G : R) (H S : ℂ) {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (α θ : ℝ) {d : ℤ} (hd : 0 < d) :
    Tendsto (fun m : ℝ => (m : ℂ) • ((sectorZ (↑(c * m)) V α θ d)⁻¹ •
        sectorCorr G H S (↑(c * m)) V m α θ d)) (𝓝[>] 0)
      (𝓝 ((H * (d : ℂ) / (V : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)))) • projR G)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = ((k + 1 : ℕ) : ℤ) := ⟨(d - 1).toNat, by omega⟩
  have ha : 0 < c * V := mul_pos hc hV
  have hdn := (besselI_ratio_step_massless k ha).2
  have hup_k1 := (besselI_ratio_step_massless (k + 1) ha).1
  have hlim_S : Tendsto (fun m : ℝ => ((m : ℂ) * S) • (1 : R)) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun m : ℝ => (m : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (hm.mul_const S).smul_const (1 : R)
  have hlim_L : Tendsto (fun m : ℝ =>
      ((m : ℂ) * (H * (c : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
        ((besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m) : ℝ) : ℂ))) • projL G)
      (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun m : ℝ => (m : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hq : Tendsto (fun m : ℝ =>
        ((besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun m : ℝ => besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)) (𝓝[>] 0) (𝓝 0) := hup_k1
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa using (hm.mul (hq.const_mul _)).smul_const (projL G)
  have hlim_R : Tendsto (fun m : ℝ =>
      (H * (c : ℂ) * Complex.exp (-(Complex.I * (α : ℂ))) *
        ((m * (besselI (k : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)) : ℝ) : ℂ)) • projR G)
      (𝓝[>] 0)
      (𝓝 ((H * (((k + 1 : ℕ) : ℤ) : ℂ) / (V : ℂ) * Complex.exp (-(Complex.I * (α : ℂ)))) • projR G)) := by
    have hq : Tendsto (fun m : ℝ =>
        ((m * (besselI (k : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((((k + 1 : ℕ) : ℝ) / (c * V) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (((k + 1 : ℕ) : ℝ) / (c * V))).comp hdn
    have hm := (hq.const_mul (H * (c : ℂ) * Complex.exp (-(Complex.I * (α : ℂ))))).smul_const (projR G)
    have hval : H * (c : ℂ) * Complex.exp (-(Complex.I * (α : ℂ))) * ((((k + 1 : ℕ) : ℝ) / (c * V) : ℝ) : ℂ) =
        H * (((k + 1 : ℕ) : ℤ) : ℂ) / (V : ℂ) * Complex.exp (-(Complex.I * (α : ℂ))) := by
      push_cast
      have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
      field_simp [hcc, hVc]
    rwa [hval] at hm
  have htot := (hlim_S.add hlim_L).add hlim_R
  simp only [zero_add] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have htw : twist α θ ^ ((k + 1 : ℕ) : ℤ) ≠ 0 := zpow_ne_zero _ (twist_ne_zero α θ)
  have hbes : (besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (besselI_pos_of_pos (mul_pos (mul_pos two_pos ha) hm) _).ne'
  have harg : 2 * ((↑(c * m) : ℂ) * (V : ℂ)) = ((2 * (c * V) * m : ℝ) : ℂ) := by push_cast; ring
  rw [sectorZ, sectorCorr, harg, besselIC_ofReal, besselIC_ofReal, besselIC_ofReal]
  have h1 : (((k + 1 : ℕ) : ℤ) + 1) = ((k + 2 : ℕ) : ℤ) := by push_cast; omega
  have h2 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; omega
  rw [h1, h2]
  unfold chi
  simp only [smul_add, smul_smul]
  have hcdiv : H / (m : ℂ) * (↑(c * m) : ℂ) = H * (c : ℂ) := by push_cast; field_simp [hmc]
  rw [hcdiv]
  have c1 : (m : ℂ) * S = (m : ℂ) * ((twist α θ ^ ((k + 1 : ℕ) : ℤ) * ↑(besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)))⁻¹ *
      (twist α θ ^ ((k + 1 : ℕ) : ℤ) * (S * ↑(besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m))))) := by
    field_simp [htw, hbes]
    rw [show 2 * c * V * m = 2 * (c * V) * m by ring, mul_div_cancel_right₀ _ hbes]
  have c2 : (m : ℂ) * (H * ↑c * Complex.exp (Complex.I * ↑α) *
        ↑(besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m) / besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m))) =
      (m : ℂ) * ((twist α θ ^ ((k + 1 : ℕ) : ℤ) * ↑(besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)))⁻¹ *
        (twist α θ ^ ((k + 1 : ℕ) : ℤ) * (H * ↑c * (Complex.exp (Complex.I * ↑α) *
          ↑(besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m)))))) := by
    rw [Complex.ofReal_div]
    field_simp [htw, hbes]
  have c3 : H * ↑c * Complex.exp (-(Complex.I * ↑α)) *
        ↑(m * (besselI (k : ℤ) (2 * (c * V) * m) / besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m))) =
      (m : ℂ) * ((twist α θ ^ ((k + 1 : ℕ) : ℤ) * ↑(besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)))⁻¹ *
        (twist α θ ^ ((k + 1 : ℕ) : ℤ) * (H * ↑c * (Complex.exp (-(Complex.I * ↑α)) *
          ↑(besselI (k : ℤ) (2 * (c * V) * m)))))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [htw, hbes]
  rw [c1, c2, c3]
  abel

/-- In a complex algebra with continuous addition and scalar multiplication, for `d ≤ -1`,
`c > 0`, and `V > 0`, the product of `m` and the normalized fixed-sector ratio tends to
`(H * (-d) / V * exp(i α)) • projL G` as `m → 0+`. -/
theorem fixedSectorRatio_neg_residue {R : Type*} [Ring R] [Algebra ℂ R]
    [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (G : R) (H S : ℂ) {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (α θ : ℝ) {d : ℤ} (hd : d < 0) :
    Tendsto (fun m : ℝ => (m : ℂ) • ((sectorZ (↑(c * m)) V α θ d)⁻¹ •
        sectorCorr G H S (↑(c * m)) V m α θ d)) (𝓝[>] 0)
      (𝓝 ((H * ((-d : ℤ) : ℂ) / (V : ℂ) * Complex.exp (Complex.I * (α : ℂ))) • projL G)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = -((k + 1 : ℕ) : ℤ) := ⟨(-d - 1).toNat, by omega⟩
  have ha : 0 < c * V := mul_pos hc hV
  have hdn := (besselI_ratio_step_massless k ha).2
  have hup_k1 := (besselI_ratio_step_massless (k + 1) ha).1
  have hlim_S : Tendsto (fun m : ℝ => ((m : ℂ) * S) • (1 : R)) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun m : ℝ => (m : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (hm.mul_const S).smul_const (1 : R)
  have hlim_R : Tendsto (fun m : ℝ =>
      ((m : ℂ) * (H * (c : ℂ) * Complex.exp (-(Complex.I * (α : ℂ))) *
        ((besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m) : ℝ) : ℂ))) • projR G)
      (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun m : ℝ => (m : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hq : Tendsto (fun m : ℝ =>
        ((besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun m : ℝ => besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)) (𝓝[>] 0) (𝓝 0) := hup_k1
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp h1
    simpa using (hm.mul (hq.const_mul _)).smul_const (projR G)
  have hlim_L : Tendsto (fun m : ℝ =>
      (H * (c : ℂ) * Complex.exp (Complex.I * (α : ℂ)) *
        ((m * (besselI (k : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)) : ℝ) : ℂ)) • projL G)
      (𝓝[>] 0)
      (𝓝 ((H * ((-(-((k + 1 : ℕ) : ℤ)) : ℤ) : ℂ) / (V : ℂ) * Complex.exp (Complex.I * (α : ℂ))) • projL G)) := by
    have hq : Tendsto (fun m : ℝ =>
        ((m * (besselI (k : ℤ) (2 * (c * V) * m) /
          besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 ((((k + 1 : ℕ) : ℝ) / (c * V) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto (((k + 1 : ℕ) : ℝ) / (c * V))).comp hdn
    have hm := (hq.const_mul (H * (c : ℂ) * Complex.exp (Complex.I * (α : ℂ)))).smul_const (projL G)
    have hval : H * (c : ℂ) * Complex.exp (Complex.I * (α : ℂ)) * ((((k + 1 : ℕ) : ℝ) / (c * V) : ℝ) : ℂ) =
        H * ((-(-((k + 1 : ℕ) : ℤ)) : ℤ) : ℂ) / (V : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
      rw [neg_neg]; push_cast
      have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      have hVc : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
      field_simp [hcc, hVc]
    rwa [hval] at hm
  have htot := (hlim_S.add hlim_L).add hlim_R
  simp only [zero_add, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have htw : twist α θ ^ (-((k + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ (twist_ne_zero α θ)
  have hbes : (besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (besselI_pos_of_pos (mul_pos (mul_pos two_pos ha) hm) _).ne'
  have harg : 2 * ((↑(c * m) : ℂ) * (V : ℂ)) = ((2 * (c * V) * m : ℝ) : ℂ) := by push_cast; ring
  rw [sectorZ, sectorCorr, harg, besselIC_ofReal, besselIC_ofReal, besselIC_ofReal]
  have h0 : besselI (-((k + 1 : ℕ) : ℤ)) (2 * (c * V) * m) = besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m) :=
    besselI_neg _ _
  have h1 : besselI (-((k + 1 : ℕ) : ℤ) + 1) (2 * (c * V) * m) = besselI (k : ℤ) (2 * (c * V) * m) := by
    rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega, besselI_neg]
  have h2 : besselI (-((k + 1 : ℕ) : ℤ) - 1) (2 * (c * V) * m) = besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m) := by
    rw [show -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) by omega, besselI_neg]
  rw [h0, h1, h2]
  unfold chi
  simp only [smul_add, smul_smul]
  have hcdiv : H / (m : ℂ) * (↑(c * m) : ℂ) = H * (c : ℂ) := by push_cast; field_simp [hmc]
  rw [hcdiv]
  have c1 : (m : ℂ) * S = (m : ℂ) * ((twist α θ ^ (-((k + 1 : ℕ) : ℤ)) * ↑(besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)))⁻¹ *
      (twist α θ ^ (-((k + 1 : ℕ) : ℤ)) * (S * ↑(besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m))))) := by
    field_simp [htw, hbes]
    rw [show 2 * c * V * m = 2 * (c * V) * m by ring, mul_div_cancel_right₀ _ hbes]
  have c2 : H * ↑c * Complex.exp (Complex.I * ↑α) *
        ↑(m * (besselI (k : ℤ) (2 * (c * V) * m) / besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m))) =
      (m : ℂ) * ((twist α θ ^ (-((k + 1 : ℕ) : ℤ)) * ↑(besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)))⁻¹ *
        (twist α θ ^ (-((k + 1 : ℕ) : ℤ)) * (H * ↑c * (Complex.exp (Complex.I * ↑α) *
          ↑(besselI (k : ℤ) (2 * (c * V) * m)))))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [htw, hbes]
  have c3 : (m : ℂ) * (H * ↑c * Complex.exp (-(Complex.I * ↑α)) *
        ↑(besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m) / besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m))) =
      (m : ℂ) * ((twist α θ ^ (-((k + 1 : ℕ) : ℤ)) * ↑(besselI ((k + 1 : ℕ) : ℤ) (2 * (c * V) * m)))⁻¹ *
        (twist α θ ^ (-((k + 1 : ℕ) : ℤ)) * (H * ↑c * (Complex.exp (-(Complex.I * ↑α)) *
          ↑(besselI ((k + 2 : ℕ) : ℤ) (2 * (c * V) * m)))))) := by
    rw [Complex.ofReal_div]
    field_simp [htw, hbes]
  rw [c1, c2, c3]
  abel

/-- In a Hausdorff complex algebra with continuous scalar multiplication, if `m • f m`
tends to a nonzero element as `m → 0+`, then `f` has no finite right-hand limit at zero. -/
theorem not_tendsto_of_nonzero_residue {R : Type*} [Ring R] [Algebra ℂ R]
    [TopologicalSpace R] [T2Space R] [ContinuousSMul ℂ R] {f : ℝ → R} {a : R}
    (hscaled : Tendsto (fun m : ℝ => (m : ℂ) • f m) (𝓝[>] 0) (𝓝 a))
    (ha : a ≠ 0) (L : R) : ¬ Tendsto f (𝓝[>] 0) (𝓝 L) := by
  intro hL
  have hm : Tendsto (fun m : ℝ => (m : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ha (tendsto_nhds_unique hscaled (by simpa using hm.smul hL))

/-- In a Hausdorff complex algebra with continuous addition and scalar multiplication,
for `c > 0`, `V > 0`, and `0 < d`, the normalized fixed-sector ratio has no finite
right-hand limit as `m → 0+` when `H • projR G ≠ 0`. -/
theorem fixedSectorRatio_pos_not_tendsto {R : Type*} [Ring R] [Algebra ℂ R]
    [TopologicalSpace R] [T2Space R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (G : R) (H S : ℂ) {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (α θ : ℝ) {d : ℤ}
    (hd : 0 < d) (hproj : H • projR G ≠ 0) (L : R) :
    ¬ Tendsto (fun m : ℝ => (sectorZ (↑(c * m)) V α θ d)⁻¹ •
      sectorCorr G H S (↑(c * m)) V m α θ d) (𝓝[>] 0) (𝓝 L) := by
  refine not_tendsto_of_nonzero_residue (fixedSectorRatio_pos_residue G H S hc hV α θ hd) ?_ L
  obtain ⟨hH, hP⟩ := smul_ne_zero_iff.mp hproj
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  exact smul_ne_zero
    (mul_ne_zero (div_ne_zero (mul_ne_zero hH hdC) (Complex.ofReal_ne_zero.mpr hV.ne'))
      (Complex.exp_ne_zero _)) hP

/-- In a Hausdorff complex algebra with continuous addition and scalar multiplication,
for `c > 0`, `V > 0`, and `d < 0`, the normalized fixed-sector ratio has no finite
right-hand limit as `m → 0+` when `H • projL G ≠ 0`. -/
theorem fixedSectorRatio_neg_not_tendsto {R : Type*} [Ring R] [Algebra ℂ R]
    [TopologicalSpace R] [T2Space R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (G : R) (H S : ℂ) {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (α θ : ℝ) {d : ℤ}
    (hd : d < 0) (hproj : H • projL G ≠ 0) (L : R) :
    ¬ Tendsto (fun m : ℝ => (sectorZ (↑(c * m)) V α θ d)⁻¹ •
      sectorCorr G H S (↑(c * m)) V m α θ d) (𝓝[>] 0) (𝓝 L) := by
  refine not_tendsto_of_nonzero_residue (fixedSectorRatio_neg_residue G H S hc hV α θ hd) ?_ L
  obtain ⟨hH, hP⟩ := smul_ne_zero_iff.mp hproj
  have hdC : ((-d : ℤ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hd.ne
  exact smul_ne_zero
    (mul_ne_zero (div_ne_zero (mul_ne_zero hH hdC) (Complex.ofReal_ne_zero.mpr hV.ne'))
      (Complex.exp_ne_zero _)) hP

/-- For every cutoff `N : ℕ`, `truncZ N (c * m) V α θ → 1` as `m → 0+` (hence eventually nonzero). -/
theorem truncZ_tendsto_massless (N : ℕ) (c V α θ : ℝ) :
    Tendsto (fun m : ℝ => truncZ N (↑(c * m)) V α θ) (𝓝[>] 0) (𝓝 1) := by
  unfold truncZ
  have h := tendsto_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
    fun d _ => sectorZ_tendsto_massless c V α θ d
  have hval : ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (if d = 0 then (1 : ℂ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp
  rwa [hval] at h

/-- Massless limit `m → 0+` of the truncated normalized correlator at `N = 0`: tends to `S • 1`. -/
theorem normCorr_tendsto_massless_zero {R : Type*} [Ring R] [Algebra ℂ R]
    [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (G : R) (H S : ℂ) (c V α θ : ℝ) :
    Tendsto (fun m : ℝ => normCorr G 0 H S (↑(c * m)) V m α θ) (𝓝[>] 0) (𝓝 (S • (1 : R))) := by
  have hZ : Tendsto (fun m : ℝ => (truncZ 0 (↑(c * m)) V α θ)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (truncZ_tendsto_massless 0 c V α θ).inv₀ one_ne_zero
  have hC := sectorCorr_tendsto_massless G H S c V α θ 0
  simp only [↓reduceIte] at hC
  have h := hZ.smul hC
  simp only [one_smul] at h
  refine h.congr fun m => ?_
  unfold normCorr
  simp

/-- Massless limit `m → 0+` of the truncated normalized correlator for every `N ≥ 1`: tends to
the finite, `α`- and `V`-independent limit `S • 1 - (H * c) • chiralPhase G (-θ)`. -/
theorem normCorr_tendsto_massless_pos {R : Type*} [Ring R] [Algebra ℂ R]
    [TopologicalSpace R] [ContinuousAdd R] [ContinuousSMul ℂ R]
    (G : R) {N : ℕ} (hN : 1 ≤ N) (H S : ℂ) (c V α θ : ℝ) :
    Tendsto (fun m : ℝ => normCorr G N H S (↑(c * m)) V m α θ) (𝓝[>] 0)
      (𝓝 (S • (1 : R) - (H * (c : ℂ)) • chiralPhase G (-θ))) := by
  have hZ : Tendsto (fun m : ℝ => (truncZ N (↑(c * m)) V α θ)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (truncZ_tendsto_massless N c V α θ).inv₀ one_ne_zero
  have hnum := tendsto_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
    fun d _ => sectorCorr_tendsto_massless G H S c V α θ d
  have hsum_val :
      (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        if d = 0 then S • (1 : R)
        else if d = 1 then chi G 0 (-(H * (c : ℂ) * phaseExp θ))
        else if d = -1 then chi G (-(H * (c : ℂ) * conj (phaseExp θ))) 0
        else 0) = S • (1 : R) - (H * (c : ℂ)) • chiralPhase G (-θ) := by
    have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
    have hmem1 : (1 : ℤ) ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    have hmemm1 : (-1 : ℤ) ∈ ((Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0).erase 1 := by
      simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmem1,
      ← Finset.add_sum_erase _ _ hmemm1]
    have hrest : ∑ d ∈ (((Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0).erase 1).erase (-1),
        (if d = 0 then S • (1 : R)
        else if d = 1 then chi G 0 (-(H * (c : ℂ) * phaseExp θ))
        else if d = -1 then chi G (-(H * (c : ℂ) * conj (phaseExp θ))) 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      simp only [Finset.mem_erase] at hd
      simp [hd.1, hd.2.1, hd.2.2.1]
    rw [hrest, add_zero]
    simp only [↓reduceIte, one_ne_zero, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega]
    have hch : chi G 0 (-(H * (c : ℂ) * phaseExp θ)) +
        chi G (-(H * (c : ℂ) * conj (phaseExp θ))) 0 =
        -((H * (c : ℂ)) • chiralPhase G (-θ)) := by
      rw [chi_add, zero_add, add_zero, chiralPhase, smul_chi]
      have h1 : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) = conj (phaseExp θ) := by
        rw [phaseExp, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
      have h2 : Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ))) = phaseExp θ := by
        rw [phaseExp]; congr 1; push_cast; ring
      rw [h1, h2]
      unfold chi
      rw [neg_smul, neg_smul, ← neg_add]
    rw [hch, sub_eq_add_neg]
  rw [hsum_val] at hnum
  have h := hZ.smul hnum
  simpa [normCorr] using h

end MasslessLimit

/-! ## Section 4: Euclidean box `[-L, L]^d` deficit and variable `S(V) → S₀` -/

section BoxDeficitAndVariableS

/-- The closed Euclidean box `[-L, L]^d ⊂ ℝ^d`. -/
def cubeBox (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ => Set.Icc (-L) L

lemma cubeBox_measurableSet (d : ℕ) (L : ℝ) : MeasurableSet (cubeBox d L) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma cubeBox_volume_real (d : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (volume.restrict (cubeBox d L)).real Set.univ = (2 * L) ^ d := by
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, cubeBox,
    show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * L)]

lemma cubeBox_isFiniteMeasure (d : ℕ) (L : ℝ) :
    IsFiniteMeasure (volume.restrict (cubeBox d L)) := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, cubeBox,
    show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) from rfl, Measure.pi_pi]
  refine ENNReal.prod_lt_top fun _ _ => ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- Normalized open-box deficit `Δ(L) = (1 / (2L)^d) ∫_{D_L} ∫_{D_Lᶜ} ρ(x - u) du dx`. -/
def cubeDeficit (d : ℕ) (ρ : (Fin d → ℝ) → ℝ) (L : ℝ) : ℝ :=
  (1 / (2 * L) ^ d) * ∫ x in cubeBox d L, ∫ u in (cubeBox d L)ᶜ, ρ (x - u)

lemma deficit_integrand_integrable (d : ℕ) (L : ℝ) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : Integrable ρ volume) (_hnn : ∀ w, 0 ≤ ρ w) :
    let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {p | p.1 - p.2 ∉ cubeBox d L}
    Integrable (S.indicator fun p => ρ p.2) ((volume.restrict (cubeBox d L)).prod volume) := by
  intro S
  have : IsFiniteMeasure (volume.restrict (cubeBox d L)) := cubeBox_isFiniteMeasure d L
  have hS : MeasurableSet S := (cubeBox_measurableSet d L).compl.preimage continuous_sub.measurable
  have hbase : Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ρ p.2)
      ((volume.restrict (cubeBox d L)).prod volume) := by
    simpa using (integrable_const (1 : ℝ) (μ := volume.restrict (cubeBox d L))).mul_prod hρ
  exact hbase.indicator hS

lemma outer_integral_sub_eq (d : ℕ) (L : ℝ) (ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    (∫ u in (cubeBox d L)ᶜ, ρ (x - u)) =
      ∫ w, ({p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 - p.2 ∉ cubeBox d L}.indicator fun p => ρ p.2) (x, w) := by
  rw [← integral_indicator (cubeBox_measurableSet d L).compl]
  rw [← integral_sub_left_eq_self (fun u => (cubeBox d L)ᶜ.indicator (fun t => ρ (x - t)) u) volume x]
  congr 1
  funext w
  by_cases h : x - w ∈ cubeBox d L <;> simp [h]

/-- Instantiation of `T001_133.box_deficit` on `D_L = [-L, L]^d` (`L > 0`) with
translation-invariant kernel `K x u = ρ (x - u)` for any nonnegative integrable
`ρ : (Fin d → ℝ) → ℝ` with `∫ ρ = 1`. -/
theorem cubeBox_deficit_eq (d : ℕ) {L : ℝ} (hL : 0 < L) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : Integrable ρ volume) (hnn : ∀ w, 0 ≤ ρ w) (h1 : (∫ w, ρ w) = 1) :
    (∫ x in cubeBox d L, ∫ u in cubeBox d L, ρ (x - u)) =
      (2 * L) ^ d * (1 - cubeDeficit d ρ L) := by
  have : IsFiniteMeasure (volume.restrict (cubeBox d L)) := cubeBox_isFiniteMeasure d L
  have hrow_int (x : Fin d → ℝ) : Integrable (fun u => ρ (x - u)) volume := hρ.comp_sub_left x
  have hrow_one (x : Fin d → ℝ) : (∫ u, ρ (x - u)) = 1 := by
    rw [integral_sub_left_eq_self ρ volume x, h1]
  have hout_int : Integrable (fun x => ∫ u in (cubeBox d L)ᶜ, ρ (x - u))
      (volume.restrict (cubeBox d L)) := by
    have h := (deficit_integrand_integrable d L hρ hnn).integral_prod_left
    exact h.congr (Eventually.of_forall fun x => (outer_integral_sub_eq d L ρ x).symm)
  have hbd := box_deficit (μ := (volume : Measure (Fin d → ℝ))) (D := cubeBox d L)
    (cubeBox_measurableSet d L) (K := fun x u => ρ (x - u))
    hrow_int (fun x u => hnn (x - u)) hrow_one hout_int
  rw [cubeBox_volume_real d hL.le] at hbd
  rw [hbd, cubeDeficit]
  have hpow : (2 * L) ^ d ≠ 0 := by positivity
  field_simp [hpow]

/-- Exact Fubini representation of the normalized box deficit on `[-L, L]^d` for `L > 0` and
nonnegative integrable `ρ`: `Δ(L) = ∫ ρ(w) * (1 - ∏_j max(0, 1 - |w_j| / (2L))) dw`. -/
theorem cubeDeficit_eq_integral (d : ℕ) {L : ℝ} (hL : 0 < L) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : Integrable ρ volume) (hnn : ∀ w, 0 ≤ ρ w) :
    cubeDeficit d ρ L =
      ∫ w, ρ w * (1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L))) := by
  have : IsFiniteMeasure (volume.restrict (cubeBox d L)) := cubeBox_isFiniteMeasure d L
  let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := {p | p.1 - p.2 ∉ cubeBox d L}
  have hint : Integrable (Function.uncurry fun x w => S.indicator (fun p => ρ p.2) (x, w))
      ((volume.restrict (cubeBox d L)).prod volume) :=
    deficit_integrand_integrable d L hρ hnn
  have hswap := integral_integral_swap hint
  have hrew : (∫ x in cubeBox d L, ∫ u in (cubeBox d L)ᶜ, ρ (x - u)) =
      ∫ x in cubeBox d L, ∫ w, S.indicator (fun p => ρ p.2) (x, w) :=
    setIntegral_congr_fun (cubeBox_measurableSet d L) fun x _ => outer_integral_sub_eq d L ρ x
  rw [cubeDeficit, hrew, hswap, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  let A : Set (Fin d → ℝ) := {x | x ∈ cubeBox d L ∧ x - w ∈ cubeBox d L}
  have hA_eq : A = Set.univ.pi fun j => Set.Icc (max (-L) (-L + w j)) (min L (L + w j)) := by
    ext x
    simp only [A, cubeBox, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc, Pi.sub_apply,
      max_le_iff, le_min_iff]
    constructor
    · intro ⟨h1, h2⟩ j; exact ⟨⟨(h1 j).1, by linarith [(h2 j).1]⟩, ⟨(h1 j).2, by linarith [(h2 j).2]⟩⟩
    · intro h; exact ⟨fun j => ⟨(h j).1.1, (h j).2.1⟩, fun j => ⟨by linarith [(h j).1.2], by linarith [(h j).2.2]⟩⟩
  have hA_meas : MeasurableSet A := by rw [hA_eq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hA_sub : A ⊆ cubeBox d L := fun x hx => hx.1
  have hind : ∀ x ∈ cubeBox d L, S.indicator (fun p => ρ p.2) (x, w) =
      (cubeBox d L \ A).indicator (fun _ => ρ w) x := by
    intro x hx
    by_cases hxw : x - w ∈ cubeBox d L
    · have h1 : (x, w) ∉ S := by simp [S, hxw]
      have h2 : x ∉ cubeBox d L \ A := by simp [A, hx, hxw]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : (x, w) ∈ S := by simp [S, hxw]
      have h2 : x ∈ cubeBox d L \ A := by simp [A, hx, hxw]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  have hinner : (∫ x in cubeBox d L, S.indicator (fun p => ρ p.2) (x, w)) =
      (volume.real (cubeBox d L \ A)) * ρ w := by
    rw [setIntegral_congr_fun (cubeBox_measurableSet d L) hind,
      setIntegral_indicator ((cubeBox_measurableSet d L).diff hA_meas),
      Set.inter_eq_right.mpr Set.sdiff_subset, setIntegral_const, smul_eq_mul]
  have hvol_A : volume A = ∏ j : Fin d, ENNReal.ofReal (2 * L - |w j|) := by
    rw [hA_eq, show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Real.volume_Icc]
    congr 1
    rcases le_total 0 (w j) with hj | hj
    · rw [abs_of_nonneg hj, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos hj, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have hvol_D_fin : volume (cubeBox d L) ≠ ⊤ := by
    have := (cubeBox_isFiniteMeasure d L).measure_univ_lt_top
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at this
    exact this.ne
  have hvol_A_fin : volume A ≠ ⊤ := (lt_of_le_of_lt (measure_mono hA_sub) hvol_D_fin.lt_top).ne
  have hdiff_real : volume.real (cubeBox d L \ A) =
      (2 * L) ^ d - ∏ j : Fin d, max (0 : ℝ) (2 * L - |w j|) := by
    rw [Measure.real, measure_sdiff hA_sub hA_meas.nullMeasurableSet hvol_A_fin,
      ENNReal.toReal_sub_of_le (measure_mono hA_sub) hvol_D_fin]
    congr 1
    · have h := cubeBox_volume_real d hL.le
      rwa [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
    · rw [hvol_A, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [ENNReal.toReal_ofReal', max_comm]
  dsimp only
  rw [hinner, hdiff_real]
  have hpow : (2 * L) ^ d ≠ 0 := by positivity
  have hprod_div : (∏ j : Fin d, max (0 : ℝ) (2 * L - |w j|)) / (2 * L) ^ d =
      ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L)) := by
    rw [show (2 * L) ^ d = ∏ _j : Fin d, (2 * L) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h2L : 0 < 2 * L := by positivity
    rcases le_total 0 (2 * L - |w j|) with h | h
    · rw [max_eq_right h, max_eq_right (by rw [sub_nonneg, div_le_one h2L]; linarith),
        sub_div, div_self h2L.ne']
    · rw [max_eq_left h, zero_div, max_eq_left (by rw [sub_nonpos, one_le_div h2L]; linarith)]
  calc (1 / (2 * L) ^ d) * (((2 * L) ^ d - ∏ j : Fin d, max (0 : ℝ) (2 * L - |w j|)) * ρ w)
      = ρ w * (1 - (∏ j : Fin d, max (0 : ℝ) (2 * L - |w j|)) / (2 * L) ^ d) := by
          field_simp [hpow]
    _ = ρ w * (1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L))) := by rw [hprod_div]

lemma one_sub_prod_bounds {d : ℕ} {a : Fin d → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) :
    0 ≤ 1 - ∏ j : Fin d, (1 - a j) ∧
    1 - ∏ j : Fin d, (1 - a j) ≤ 1 ∧
    1 - ∏ j : Fin d, (1 - a j) ≤ ∑ j : Fin d, a j ∧
    ∀ j : Fin d, a j ≤ 1 - ∏ i : Fin d, (1 - a i) := by
  have hfac0 (j : Fin d) : 0 ≤ 1 - a j := sub_nonneg.mpr (ha1 j)
  have hfac1 (j : Fin d) : 1 - a j ≤ 1 := by linarith [ha0 j]
  have hprod0 : 0 ≤ ∏ j : Fin d, (1 - a j) := Finset.prod_nonneg fun j _ => hfac0 j
  have hprod_le : ∀ s : Finset (Fin d), ∏ j ∈ s, (1 - a j) ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact (mul_le_mul_of_nonneg_right (hfac1 j) (Finset.prod_nonneg fun i _ => hfac0 i)).trans
        (by simpa using ih)
  have hprod1 : ∏ j : Fin d, (1 - a j) ≤ 1 := hprod_le Finset.univ
  have hsum : 1 - ∏ j : Fin d, (1 - a j) ≤ ∑ j : Fin d, a j := by
    have aux : ∀ s : Finset (Fin d), 1 - ∏ j ∈ s, (1 - a j) ≤ ∑ j ∈ s, a j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        have hs0 : 0 ≤ ∏ i ∈ s, (1 - a i) := Finset.prod_nonneg fun i _ => hfac0 i
        have hs1 : ∏ i ∈ s, (1 - a i) ≤ 1 := hprod_le s
        nlinarith [ha0 j, ha1 j]
    exact aux Finset.univ
  refine ⟨by linarith, by linarith, hsum, fun j => ?_⟩
  have hle : ∏ i : Fin d, (1 - a i) ≤ 1 - a j := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_of_le_one_right (hfac0 j) (hprod_le _)
  linarith

/-- Universal vanishing of the open-box deficit on `[-L, L]^d` as `L → +∞`, for EVERY nonnegative
integrable kernel `ρ` (requiring NO finite-moment or compact-support hypothesis). -/
theorem cubeDeficit_tendsto_zero (d : ℕ) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : Integrable ρ volume) (hnn : ∀ w, 0 ≤ ρ w) :
    Tendsto (cubeDeficit d ρ) atTop (𝓝 0) := by
  let f : ℝ → (Fin d → ℝ) → ℝ :=
    fun L w => ρ w * (1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L)))
  have hlim : Tendsto (fun L : ℝ => ∫ w, f L w) atTop (𝓝 (∫ _w : Fin d → ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence ρ ?_ ?_ hρ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
      refine hρ.aestronglyMeasurable.mul ?_
      have hcont : Continuous (fun w : Fin d → ℝ => 1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L))) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      refine Eventually.of_forall fun w => ?_
      let a : Fin d → ℝ := fun j => min 1 (|w j| / (2 * L))
      have ha_eq (j : Fin d) : max (0 : ℝ) (1 - |w j| / (2 * L)) = 1 - a j := by
        dsimp only [a]
        rcases le_total 1 (|w j| / (2 * L)) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith)]
      have hb := one_sub_prod_bounds (a := a)
        (fun j => le_min zero_le_one (by positivity)) (fun j => min_le_left _ _)
      dsimp only [f]
      simp_rw [ha_eq]
      rw [Real.norm_of_nonneg (mul_nonneg (hnn w) hb.1)]
      exact mul_le_of_le_one_right (hnn w) hb.2.1
    · refine Eventually.of_forall fun w => ?_
      have hprod : Tendsto (fun L : ℝ => ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L)))
          atTop (𝓝 (∏ _j : Fin d, (1 : ℝ))) := by
        refine tendsto_finsetProd _ fun j _ => ?_
        have hdiv : Tendsto (fun L : ℝ => |w j| / (2 * L)) atTop (𝓝 0) :=
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop |w j|
        have hsub : Tendsto (fun L : ℝ => 1 - |w j| / (2 * L)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub hdiv
        simpa only [sub_zero, max_eq_right zero_le_one] using
          (tendsto_const_nhds (x := (0 : ℝ))).max hsub
      simpa [f] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hprod).const_mul (ρ w)
  simp only [integral_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (cubeDeficit_eq_integral d hL hρ hnn).symm

/-- Non-asymptotic `O(1 / L)` upper bound for `L > 0` and nonnegative integrable `ρ` when all
coordinate first moments `|w_j| * ρ(w)` are integrable. -/
theorem cubeDeficit_first_moment_bound (d : ℕ) {L : ℝ} (hL : 0 < L) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : Integrable ρ volume) (hnn : ∀ w, 0 ≤ ρ w)
    (hmom : ∀ j : Fin d, Integrable (fun w => |w j| * ρ w) volume) :
    cubeDeficit d ρ L ≤ (1 / (2 * L)) * ∑ j : Fin d, ∫ w, |w j| * ρ w := by
  rw [cubeDeficit_eq_integral d hL hρ hnn]
  have hle : ∀ w : Fin d → ℝ,
      ρ w * (1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L))) ≤
        (1 / (2 * L)) * ∑ j : Fin d, |w j| * ρ w := by
    intro w
    let a : Fin d → ℝ := fun j => min 1 (|w j| / (2 * L))
    have ha_eq (j : Fin d) : max (0 : ℝ) (1 - |w j| / (2 * L)) = 1 - a j := by
      dsimp only [a]
      rcases le_total 1 (|w j| / (2 * L)) with h | h
      · rw [min_eq_left h, max_eq_left (by linarith)]; ring
      · rw [min_eq_right h, max_eq_right (by linarith)]
    have hb := one_sub_prod_bounds (a := a)
      (fun j => le_min zero_le_one (by positivity)) (fun j => min_le_left _ _)
    simp_rw [ha_eq]
    calc ρ w * (1 - ∏ j : Fin d, (1 - a j))
        ≤ ρ w * ∑ j : Fin d, a j := mul_le_mul_of_nonneg_left hb.2.2.1 (hnn w)
      _ ≤ ρ w * ∑ j : Fin d, |w j| / (2 * L) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => min_le_right _ _) (hnn w)
      _ = (1 / (2 * L)) * ∑ j : Fin d, |w j| * ρ w := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hint_lhs : Integrable (fun w => ρ w * (1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L)))) volume := by
    refine hρ.mono' ?_ ?_
    · refine hρ.aestronglyMeasurable.mul ?_
      have hcont : Continuous (fun w : Fin d → ℝ => 1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L))) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun w => ?_
      let a : Fin d → ℝ := fun j => min 1 (|w j| / (2 * L))
      have ha_eq (j : Fin d) : max (0 : ℝ) (1 - |w j| / (2 * L)) = 1 - a j := by
        dsimp only [a]
        rcases le_total 1 (|w j| / (2 * L)) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith)]
      have hb := one_sub_prod_bounds (a := a)
        (fun j => le_min zero_le_one (by positivity)) (fun j => min_le_left _ _)
      simp_rw [ha_eq]
      rw [Real.norm_of_nonneg (mul_nonneg (hnn w) hb.1)]
      exact mul_le_of_le_one_right (hnn w) hb.2.1
  have hint_rhs : Integrable (fun w => (1 / (2 * L)) * ∑ j : Fin d, |w j| * ρ w) volume :=
    (integrable_finsetSum _ fun j _ => hmom j).const_mul _
  calc ∫ w, ρ w * (1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L)))
      ≤ ∫ w, (1 / (2 * L)) * ∑ j : Fin d, |w j| * ρ w := integral_mono hint_lhs hint_rhs hle
    _ = (1 / (2 * L)) * ∑ j : Fin d, ∫ w, |w j| * ρ w := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => hmom j]

/-- Exact leading `1 / L` asymptotic for nonnegative integrable `ρ` with integrable coordinate first
moments: `L * cubeDeficit d ρ L → (1 / 2) * ∑ j, ∫ |w j| * ρ w` as `L → +∞`. -/
theorem cubeDeficit_first_moment_limit (d : ℕ) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : Integrable ρ volume) (hnn : ∀ w, 0 ≤ ρ w)
    (hmom : ∀ j : Fin d, Integrable (fun w => |w j| * ρ w) volume) :
    Tendsto (fun L : ℝ => L * cubeDeficit d ρ L) atTop
      (𝓝 ((1 / 2 : ℝ) * ∑ j : Fin d, ∫ w, |w j| * ρ w)) := by
  let g : ℝ → (Fin d → ℝ) → ℝ :=
    fun L w => L * (ρ w * (1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L))))
  let bound : (Fin d → ℝ) → ℝ := fun w => (1 / 2 : ℝ) * ∑ j : Fin d, |w j| * ρ w
  have hbound_int : Integrable bound volume :=
    (integrable_finsetSum _ fun j _ => hmom j).const_mul _
  have hlim : Tendsto (fun L : ℝ => ∫ w, g L w) atTop (𝓝 (∫ w, bound w)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
      refine (hρ.aestronglyMeasurable.mul ?_).const_mul L
      have hcont : Continuous (fun w : Fin d → ℝ => 1 - ∏ j : Fin d, max (0 : ℝ) (1 - |w j| / (2 * L))) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      refine Eventually.of_forall fun w => ?_
      let a : Fin d → ℝ := fun j => min 1 (|w j| / (2 * L))
      have ha_eq (j : Fin d) : max (0 : ℝ) (1 - |w j| / (2 * L)) = 1 - a j := by
        dsimp only [a]
        rcases le_total 1 (|w j| / (2 * L)) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith)]
      have hb := one_sub_prod_bounds (a := a)
        (fun j => le_min zero_le_one (by positivity)) (fun j => min_le_left _ _)
      dsimp only [g, bound]
      simp_rw [ha_eq]
      rw [Real.norm_of_nonneg (mul_nonneg hL.le (mul_nonneg (hnn w) hb.1))]
      calc L * (ρ w * (1 - ∏ j : Fin d, (1 - a j)))
          ≤ L * (ρ w * ∑ j : Fin d, a j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.2.2.1 (hnn w)) hL.le
        _ ≤ L * (ρ w * ∑ j : Fin d, |w j| / (2 * L)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ => min_le_right _ _) (hnn w)) hL.le
        _ = (1 / 2 : ℝ) * ∑ j : Fin d, |w j| * ρ w := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            field_simp [hL.ne']
    · refine Eventually.of_forall fun w => ?_
      -- For `L > max_j |w j|`, `max 0 (1 - |w j| / (2L)) = 1 - |w j| / (2L)`, and the product
      -- is a polynomial in `1 / (2L)` with linear term `-∑_j |w j| / (2L)`.
      have hderiv : HasDerivAt (fun t : ℝ => ∏ j : Fin d, (1 - |w j| * t))
          (-(∑ j : Fin d, |w j|)) 0 := by
        have aux : ∀ s : Finset (Fin d),
            HasDerivAt (fun t : ℝ => ∏ j ∈ s, (1 - |w j| * t)) (-(∑ j ∈ s, |w j|)) 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
          | insert j s hj ih =>
            have h1 : HasDerivAt (fun t : ℝ => 1 - |w j| * t) (-|w j|) 0 := by
              simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (|w j|)).const_sub 1
            have hmul := h1.fun_mul ih
            have heq : (fun t : ℝ => (1 - |w j| * t) * ∏ i ∈ s, (1 - |w i| * t)) =
                fun t : ℝ => ∏ i ∈ insert j s, (1 - |w i| * t) := by
              funext t; rw [Finset.prod_insert hj]
            rw [heq] at hmul
            convert hmul using 1
            rw [Finset.sum_insert hj]
            simp; ring
        exact aux Finset.univ
      have hslope : Tendsto (fun t : ℝ => (1 - ∏ j : Fin d, (1 - |w j| * t)) / t)
          (𝓝[>] 0) (𝓝 (∑ j : Fin d, |w j|)) := by
        have hs := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun x hx => ne_of_gt hx)
        have hs_neg := hs.neg
        rw [neg_neg] at hs_neg
        refine hs_neg.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp only [slope_def_field, mul_zero, sub_zero, Finset.prod_const_one]
        ring
      have hmap : Tendsto (fun L : ℝ => (2 * L)⁻¹) atTop (𝓝[>] 0) :=
        tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.const_mul_atTop two_pos)
      have hcomp : Tendsto (fun L : ℝ =>
          L * (1 - ∏ j : Fin d, (1 - |w j| / (2 * L)))) atTop
          (𝓝 ((1 / 2 : ℝ) * ∑ j : Fin d, |w j|)) := by
        have h := (hslope.comp hmap).const_mul (1 / 2 : ℝ)
        refine h.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
        simp only [Function.comp_apply, div_eq_mul_inv]
        field_simp [hL.ne']
      have hbound_w : ∃ M : ℝ, 0 < M ∧ ∀ j : Fin d, |w j| ≤ 2 * M := by
        have hsum_nn : 0 ≤ ∑ i : Fin d, |w i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        refine ⟨(∑ j : Fin d, |w j|) + 1, by positivity, fun j => ?_⟩
        have h1 : |w j| ≤ ∑ i : Fin d, |w i| :=
          Finset.single_le_sum (fun i _ => abs_nonneg (w i)) (Finset.mem_univ j)
        linarith
      obtain ⟨M, hM, hMw⟩ := hbound_w
      have hfin := hcomp.const_mul (ρ w)
      have hval : ρ w * ((1 / 2 : ℝ) * ∑ j : Fin d, |w j|) = bound w := by
        dsimp only [bound]
        rw [← mul_assoc, mul_comm (ρ w) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hval] at hfin
      refine hfin.congr' ?_
      filter_upwards [eventually_gt_atTop M] with L hL
      have hL0 : 0 < L := hM.trans hL
      have hmax (j : Fin d) : max (0 : ℝ) (1 - |w j| / (2 * L)) = 1 - |w j| / (2 * L) := by
        refine max_eq_right (sub_nonneg.mpr ?_)
        rw [div_le_one (by positivity)]
        linarith [hMw j]
      dsimp only [g]
      simp_rw [hmax]
      ring
  have hval : ∫ w, bound w = (1 / 2 : ℝ) * ∑ j : Fin d, ∫ w, |w j| * ρ w := by
    dsimp only [bound]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hmom j]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [cubeDeficit_eq_integral d hL hρ hnn, ← integral_const_mul]

/-- Sharp converse for nonnegative integrable `ρ`: if `L * cubeDeficit d ρ L` is eventually
bounded above by a constant `C` as `L → +∞`, then every coordinate first moment `|w j| * ρ w` is
integrable. -/
theorem cubeDeficit_rate_implies_first_moment (d : ℕ) {ρ : (Fin d → ℝ) → ℝ}
    (hρ : Integrable ρ volume) (hnn : ∀ w, 0 ≤ ρ w) {C : ℝ}
    (hC : ∀ᶠ L : ℝ in atTop, L * cubeDeficit d ρ L ≤ C) (j : Fin d) :
    Integrable (fun w => |w j| * ρ w) volume := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hC
  let M₀ : ℕ := Nat.ceil (max L₀ 1)
  have hL_ge (n : ℕ) : (M₀ + n + 1 : ℝ) ≥ max L₀ 1 := by
    have : max L₀ 1 ≤ (M₀ : ℝ) := Nat.le_ceil _
    linarith
  have hstep (n : ℕ) :
      ∫⁻ w, ENNReal.ofReal (min ((M₀ + n + 1 : ℝ)) (|w j| / 2) * ρ w) ≤ ENNReal.ofReal C := by
    set L : ℝ := M₀ + n + 1
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one ((le_max_right L₀ 1).trans (hL_ge n))
    have hL_bd : L * cubeDeficit d ρ L ≤ C := hL₀ L ((le_max_left L₀ 1).trans (hL_ge n))
    have hpt (w : Fin d → ℝ) :
        min L (|w j| / 2) * ρ w ≤
          L * (ρ w * (1 - ∏ i : Fin d, max (0 : ℝ) (1 - |w i| / (2 * L)))) := by
      let a : Fin d → ℝ := fun i => min 1 (|w i| / (2 * L))
      have ha_eq (i : Fin d) : max (0 : ℝ) (1 - |w i| / (2 * L)) = 1 - a i := by
        dsimp only [a]
        rcases le_total 1 (|w i| / (2 * L)) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith)]; ring
        · rw [min_eq_right h, max_eq_right (by linarith)]
      have hb := one_sub_prod_bounds (a := a)
        (fun i => le_min zero_le_one (by positivity)) (fun i => min_le_left _ _)
      simp_rw [ha_eq]
      have hmin : min L (|w j| / 2) = L * a j := by
        dsimp only [a]
        rw [mul_min_of_nonneg _ _ hLpos.le, mul_one]
        congr 1; field_simp [hLpos.ne']
      rw [hmin, mul_assoc, mul_comm (a j)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hb.2.2.2 j) (hnn w)) hLpos.le
    have hint_rhs : Integrable (fun w => L * (ρ w * (1 - ∏ i : Fin d, max (0 : ℝ) (1 - |w i| / (2 * L))))) volume := by
      refine (hρ.const_mul L).mono' ?_ ?_
      · refine (hρ.aestronglyMeasurable.mul ?_).const_mul L
        have hcont : Continuous (fun w : Fin d → ℝ => 1 - ∏ i : Fin d, max (0 : ℝ) (1 - |w i| / (2 * L))) := by
          fun_prop
        exact hcont.aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        let a : Fin d → ℝ := fun i => min 1 (|w i| / (2 * L))
        have ha_eq (i : Fin d) : max (0 : ℝ) (1 - |w i| / (2 * L)) = 1 - a i := by
          dsimp only [a]
          rcases le_total 1 (|w i| / (2 * L)) with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]; ring
          · rw [min_eq_right h, max_eq_right (by linarith)]
        have hb := one_sub_prod_bounds (a := a)
          (fun i => le_min zero_le_one (by positivity)) (fun i => min_le_left _ _)
        simp_rw [ha_eq]
        rw [Real.norm_of_nonneg (mul_nonneg hLpos.le (mul_nonneg (hnn w) hb.1))]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hnn w) hb.2.1) hLpos.le
    have hint_lhs : Integrable (fun w => min L (|w j| / 2) * ρ w) volume := by
      refine (hρ.const_mul L).mono' ?_ ?_
      · exact ((continuous_const.min (((continuous_apply j).abs).div_const 2)).aestronglyMeasurable).mul
          hρ.aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (le_min hLpos.le (by positivity)) (hnn w))]
        exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hnn w)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
      (Eventually.of_forall fun w => mul_nonneg (le_min hLpos.le (by positivity)) (hnn w))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ w, min L (|w j| / 2) * ρ w
        ≤ ∫ w, L * (ρ w * (1 - ∏ i : Fin d, max (0 : ℝ) (1 - |w i| / (2 * L)))) :=
          integral_mono hint_lhs hint_rhs hpt
      _ = L * cubeDeficit d ρ L := by rw [integral_const_mul, ← cubeDeficit_eq_integral d hLpos hρ hnn]
      _ ≤ C := hL_bd
  have hlim_pt (w : Fin d → ℝ) :
      (⨆ n : ℕ, ENNReal.ofReal (min (M₀ + n + 1 : ℝ) (|w j| / 2) * ρ w)) =
        ENNReal.ofReal ((|w j| / 2) * ρ w) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hnn w)
    · obtain ⟨n, hn⟩ := exists_nat_gt (|w j| / 2)
      refine le_iSup_of_le n (le_of_eq ?_)
      have hge : |w j| / 2 ≤ (M₀ + n + 1 : ℝ) := by linarith
      rw [min_eq_right hge]
  have hmeas_seq (n : ℕ) :
      AEMeasurable (fun w : Fin d → ℝ => ENNReal.ofReal (min (M₀ + n + 1 : ℝ) (|w j| / 2) * ρ w)) volume :=
    (((continuous_const.min (((continuous_apply j).abs).div_const 2)).aestronglyMeasurable).mul
      hρ.aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have hmono : ∀ᵐ w ∂volume, Monotone fun n : ℕ =>
      ENNReal.ofReal (min (M₀ + n + 1 : ℝ) (|w j| / 2) * ρ w) := by
    refine Eventually.of_forall fun w a b hab => ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_right ?_ (hnn w)
    exact min_le_min_right _ (by exact_mod_cast (by omega : M₀ + a + 1 ≤ M₀ + b + 1))
  have hlint_half : ∫⁻ w, ENNReal.ofReal ((|w j| / 2) * ρ w) < ⊤ := by
    have hmct := lintegral_iSup' hmeas_seq hmono
    have hsup : (∫⁻ w, ENNReal.ofReal ((|w j| / 2) * ρ w)) =
        ⨆ n : ℕ, ∫⁻ w, ENNReal.ofReal (min (M₀ + n + 1 : ℝ) (|w j| / 2) * ρ w) := by
      rw [← hmct]
      congr 1; funext w; exact (hlim_pt w).symm
    rw [hsup]
    exact lt_of_le_of_lt (iSup_le hstep) ENNReal.ofReal_lt_top
  have hint_half : Integrable (fun w => (|w j| / 2) * ρ w) volume := by
    refine ⟨(((continuous_apply j).abs.div_const 2).aestronglyMeasurable).mul hρ.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => mul_nonneg (by positivity) (hnn w))]
    exact hlint_half
  exact (hint_half.const_mul (2 : ℝ)).congr (Eventually.of_forall fun w => by ring)

/-- Explicit 1D heavy-tail counterexample to `O(1 / L)` decay when the first moment diverges:
`ρ₁(w) = 1 / (2 (1 + |w 0|)²)` is nonnegative, integrable with `∫ ρ₁ = 1`, satisfies
`cubeDeficit 1 ρ₁ L = log(1 + 2L) / (2L)` for all `L > 0` (so `Δ(L) → 0`), yet
`L * cubeDeficit 1 ρ₁ L → +∞`. -/
theorem heavy_tail_1d_counterexample :
    let ρ₁ : (Fin 1 → ℝ) → ℝ := fun w => 1 / (2 * (1 + |w 0|) ^ 2)
    (∀ w, 0 ≤ ρ₁ w) ∧
    Integrable ρ₁ volume ∧
    (∫ w, ρ₁ w) = 1 ∧
    (∀ L : ℝ, 0 < L → cubeDeficit 1 ρ₁ L = Real.log (1 + 2 * L) / (2 * L)) ∧
    Tendsto (cubeDeficit 1 ρ₁) atTop (𝓝 0) ∧
    Tendsto (fun L => L * cubeDeficit 1 ρ₁ L) atTop atTop := by
  intro ρ₁
  let r : ℝ → ℝ := fun x => 1 / (2 * (1 + |x|) ^ 2)
  have hr_nn : ∀ x, 0 ≤ r x := fun x => by dsimp only [r]; positivity
  have hr_even : ∀ x, r (-x) = r x := fun x => by simp [r, abs_neg]
  have hpos_int (a : ℝ) (ha : 0 ≤ a) :
      IntegrableOn (fun x : ℝ => 1 / (1 + x) ^ 2) (Set.Ioi a) volume := by
    have hlim0 : Tendsto (fun x : ℝ => -(1 / (1 + x))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
      simpa [one_div] using h1.neg
    exact integrableOn_Ioi_deriv_of_nonneg (g := fun x => -(1 / (1 + x)))
      (g' := fun x => 1 / (1 + x) ^ 2) (a := a) (l := 0)
      (by
        have hpos : 0 < 1 + a := by linarith
        have hc : ContinuousAt (fun t : ℝ => -(1 / (1 + t))) a :=
          (continuousAt_const.div (continuousAt_const.add continuousAt_id) hpos.ne').neg
        exact hc.continuousWithinAt)
      (fun x hx => by
        have hpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
        have hd := ((hasDerivAt_id' x).const_add 1).inv hpos.ne'
        convert hd.neg using 1
        · ext t; simp [one_div]
        · field_simp [hpos.ne'])
      (fun x _ => by positivity)
      hlim0
  have hIoi_deriv (a : ℝ) (ha : 0 ≤ a) :
      ∫ x in Set.Ioi a, 1 / (1 + x) ^ 2 = 1 / (1 + a) := by
    have hlim0 : Tendsto (fun x : ℝ => -(1 / (1 + x))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
      simpa [one_div] using h1.neg
    have h := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun x => -(1 / (1 + x))) (f' := fun x => 1 / (1 + x) ^ 2) (a := a) (m := 0)
      (fun x hx => by
        have hpos : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
        have hd := ((hasDerivAt_id' x).const_add 1).inv hpos.ne'
        convert hd.neg using 1
        · ext t; simp [one_div]
        · field_simp [hpos.ne'])
      (hpos_int a ha)
      hlim0
    simpa [sub_neg_eq_add, zero_add] using h
  have hr_int_Ioi : IntegrableOn r (Set.Ioi 0) volume := by
    refine IntegrableOn.congr_fun ((hpos_int 0 le_rfl).const_mul (1 / 2 : ℝ)) (fun x hx => ?_) measurableSet_Ioi
    dsimp only [r]
    have hpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    rw [abs_of_pos (Set.mem_Ioi.mp hx)]
    field_simp [hpos.ne']
  have hr_int_Iic : IntegrableOn r (Set.Iic 0) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi 0) (f := r) |>.mpr hr_int_Ioi
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    rw [hpre] at hcomp
    have heq : IntegrableOn r (Set.Iio 0) volume := hcomp.congr_fun (fun x _ => hr_even x) measurableSet_Iio
    have hIic : Set.Iic (0 : ℝ) =ᵐ[volume] Set.Iio 0 := Iio_ae_eq_Iic.symm
    exact heq.congr_set_ae hIic
  have hr_int : Integrable r volume := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hr_int_Iic.union hr_int_Ioi
  have hr_integral : ∫ x, r x = 1 := by
    have hsplit : ∫ x, r x = (∫ x in Set.Iic 0, r x) + ∫ x in Set.Ioi 0, r x := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hr_int_Iic hr_int_Ioi]
    have hneg_eq : ∫ x in Set.Iic 0, r x = ∫ x in Set.Ioi 0, r x := by
      rw [← setIntegral_congr_set Iio_ae_eq_Iic]
      have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding r (Set.Ioi 0)
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
      rw [hpre] at h1
      rw [← h1]
      exact setIntegral_congr_fun measurableSet_Iio fun x _ => (hr_even x).symm
    have hpos_val : ∫ x in Set.Ioi 0, r x = 1 / 2 := by
      have heq : ∫ x in Set.Ioi 0, r x = (1 / 2 : ℝ) * ∫ x in Set.Ioi 0, 1 / (1 + x) ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        dsimp only [r]
        have hpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
        rw [abs_of_pos (Set.mem_Ioi.mp hx)]
        field_simp [hpos.ne']
      rw [heq, hIoi_deriv 0 le_rfl]; norm_num
    rw [hsplit, hneg_eq, hpos_val]; norm_num
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hρ₁_int : Integrable ρ₁ volume := by
    have h := hmp.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding |>.mpr hr_int
    exact h
  have hρ₁_one : ∫ w, ρ₁ w = 1 := by
    change ∫ w, r ((MeasurableEquiv.funUnique (Fin 1) ℝ) w) = 1
    rw [hmp.integral_comp' r, hr_integral]
  have hdef_eq : ∀ L : ℝ, 0 < L → cubeDeficit 1 ρ₁ L = Real.log (1 + 2 * L) / (2 * L) := by
    intro L hL
    rw [cubeDeficit_eq_integral 1 hL hρ₁_int (fun w => hr_nn (w 0))]
    let F : ℝ → ℝ := fun x => r x * (1 - max (0 : ℝ) (1 - |x| / (2 * L)))
    have hF_eq : (fun w : Fin 1 → ℝ => ρ₁ w * (1 - ∏ j : Fin 1, max (0 : ℝ) (1 - |w j| / (2 * L)))) =
        fun w => F ((MeasurableEquiv.funUnique (Fin 1) ℝ) w) := by
      funext w; simp [F, ρ₁, r]
    rw [hF_eq, hmp.integral_comp' F]
    have hF_even : ∀ x, F (-x) = F x := fun x => by simp [F, hr_even, abs_neg]
    have hF_int : Integrable F volume := by
      refine hr_int.mono' ?_ ?_
      · refine hr_int.aestronglyMeasurable.mul ?_
        exact (by fun_prop : Continuous (fun x : ℝ => 1 - max (0 : ℝ) (1 - |x| / (2 * L)))).aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        have hle1 : 1 - max (0 : ℝ) (1 - |x| / (2 * L)) ≤ 1 := by linarith [le_max_left (0 : ℝ) (1 - |x| / (2 * L))]
        have hge0 : 0 ≤ 1 - max (0 : ℝ) (1 - |x| / (2 * L)) := by
          rw [sub_nonneg, max_le_iff]; exact ⟨zero_le_one, by linarith [div_nonneg (abs_nonneg x) (by positivity : 0 ≤ 2 * L)]⟩
        rw [Real.norm_of_nonneg (mul_nonneg (hr_nn x) hge0)]
        exact mul_le_of_le_one_right (hr_nn x) hle1
    have hF_split : ∫ x, F x = 2 * ∫ x in Set.Ioi 0, F x := by
      have h1 : ∫ x, F x = (∫ x in Set.Iic 0, F x) + ∫ x in Set.Ioi 0, F x := by
        rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
          setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hF_int.integrableOn hF_int.integrableOn]
      have hneg : ∫ x in Set.Iic 0, F x = ∫ x in Set.Ioi 0, F x := by
        rw [← setIntegral_congr_set Iio_ae_eq_Iic]
        have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding F (Set.Ioi 0)
        have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
        rw [hpre] at h2
        rw [← h2]
        exact setIntegral_congr_fun measurableSet_Iio fun x _ => (hF_even x).symm
      linarith
    rw [hF_split]
    have hsplit2 : ∫ x in Set.Ioi 0, F x =
        (∫ x in Set.Ioc 0 (2 * L), F x) + ∫ x in Set.Ioi (2 * L), F x := by
      have hu : Set.Ioi (0 : ℝ) = Set.Ioc 0 (2 * L) ∪ Set.Ioi (2 * L) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by positivity)).symm
      rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        hF_int.integrableOn hF_int.integrableOn]
    have hpart1 : ∫ x in Set.Ioc 0 (2 * L), F x =
        (1 / (4 * L)) * (Real.log (1 + 2 * L) - 2 * L / (1 + 2 * L)) := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * L)]
      have hcongr : ∫ x in (0 : ℝ)..(2 * L), F x =
          (1 / (4 * L)) * ∫ x in (0 : ℝ)..(2 * L), x / (1 + x) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * L)] at hx
        dsimp only [F, r]
        rw [abs_of_nonneg hx.1, max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hx.2))]
        have hpos : 0 < 1 + x := by linarith [hx.1]
        field_simp [hL.ne', hpos.ne']
        ring
      rw [hcongr]
      congr 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => Real.log (1 + x) + 1 / (1 + x))
        (f' := fun x => x / (1 + x) ^ 2) (a := 0) (b := 2 * L)
        (fun x hx => by
          rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * L)] at hx
          have hpos : 0 < 1 + x := by linarith [hx.1]
          have hd1 := ((hasDerivAt_id' x).const_add 1).log hpos.ne'
          have hd2 := ((hasDerivAt_id' x).const_add 1).inv hpos.ne'
          convert hd1.add hd2 using 1
          · ext t; simp [one_div]
          · field_simp [hpos.ne']; ring)
        (by
          refine ContinuousOn.intervalIntegrable ?_
          rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * L)]
          intro x hx
          have hpos : 0 < 1 + x := by linarith [hx.1]
          exact (continuousAt_id.div ((continuousAt_const.add continuousAt_id).pow 2)
            (pow_ne_zero 2 hpos.ne')).continuousWithinAt)
      rw [hftc]
      simp only [add_zero, Real.log_one, div_one, zero_add]
      have hpos : 0 < 1 + 2 * L := by linarith
      field_simp [hpos.ne']
      ring
    have hpart2 : ∫ x in Set.Ioi (2 * L), F x = 1 / (2 * (1 + 2 * L)) := by
      have hcongr : ∫ x in Set.Ioi (2 * L), F x = (1 / 2 : ℝ) * ∫ x in Set.Ioi (2 * L), 1 / (1 + x) ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
        have hxgt : 2 * L < x := Set.mem_Ioi.mp hx
        dsimp only [F, r]
        rw [abs_of_pos (lt_trans (by positivity) hxgt),
          max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr hxgt.le))]
        have hpos : 0 < 1 + x := by linarith
        rw [sub_zero]
        field_simp [hpos.ne']
      rw [hcongr, hIoi_deriv (2 * L) (by positivity)]
      have hpos : 0 < 1 + 2 * L := by linarith
      field_simp [hpos.ne']
    rw [hsplit2, hpart1, hpart2]
    have hpos : 0 < 1 + 2 * L := by linarith
    field_simp [hL.ne', hpos.ne']
    ring
  refine ⟨fun w => hr_nn (w 0), hρ₁_int, hρ₁_one, hdef_eq,
    cubeDeficit_tendsto_zero 1 hρ₁_int (fun w => hr_nn (w 0)), ?_⟩
  have hlog : Tendsto (fun L : ℝ => Real.log (1 + 2 * L) / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_id.const_mul_atTop two_pos))).atTop_div_const two_pos
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [hdef_eq L hL]
  field_simp [hL.ne']

/-! ### Extending `T001_133` limit theorems to a volume-dependent free term `S(V) → S₀` -/

section VariableFreeTerm

variable {R : Type*} [Ring R] [Algebra ℂ R] [TopologicalSpace R]
  [ContinuousAdd R] [ContinuousSMul ℂ R]

/-- Affine limit lemma with both variable overlap `H(x) → h` and variable free term `S(x) → S₀`. -/
lemma variable_of_unit_S (G : R) (N : ℕ) {H S : ℝ → ℂ} {h S₀ : ℂ}
    (hH : Tendsto H atTop (𝓝 h)) (hS : Tendsto S atTop (𝓝 S₀))
    (y : ℂ) (m α θ : ℝ) (V : ℝ → ℂ)
    (hu : (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
      Tendsto (fun x => normCorr G N 1 0 y (V x) m α θ) atTop
        (𝓝 (volumeLimit G 1 0 y m α θ N))) :
    (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
    Tendsto (fun x => normCorr G N (H x) (S x) y (V x) m α θ) atTop
      (𝓝 (volumeLimit G h S₀ y m α θ N)) := by
  have ht := (hS.smul_const (1 : R)).add (hH.smul hu.2)
  rw [limit_affine] at ht
  exact ⟨hu.1, ht.congr' (hu.1.mono fun x hx => norm_affine G N (H x) (S x) y (V x) m α θ hx)⟩

/-- Extension of `T001_133.variable_ray` to variable `H(x) → h` and `S(x) → S₀` along a right-half-plane
ray `2 y V(x) = ρ(x) e^{iφ}` (`|φ| < π/2`, `ρ → +∞`, `m > 0`, continuous addition and complex scalar action). -/
theorem variable_ray_S (G : R) (N : ℕ) {H S : ℝ → ℂ} {h S₀ : ℂ}
    (hH : Tendsto H atTop (𝓝 h)) (hS : Tendsto S atTop (𝓝 S₀))
    (y : ℂ) {m : ℝ} (_hm : 0 < m) (α θ : ℝ) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    {V : ℝ → ℂ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ atTop atTop)
    (hV : ∀ x, 2 * (y * V x) = ray φ (ρ x)) :
    (∀ᶠ x in atTop, truncZ N y (V x) α θ ≠ 0) ∧
    Tendsto (fun x => normCorr G N (H x) (S x) y (V x) m α θ) atTop
      (𝓝 (volumeLimit G h S₀ y m α θ N)) :=
  variable_of_unit_S G N hH hS y m α θ V (tendsto_normCorr_of_ray G N 1 0 y m α θ hφ hρ hV)

/-- Extension of `T001_133.variable_volume` to variable `H(V) → h` and `S(V) → S₀` (`c, m > 0`). -/
theorem variable_volume_S (G : R) (N : ℕ) {H S : ℝ → ℂ} {h S₀ : ℂ}
    (hH : Tendsto H atTop (𝓝 h)) (hS : Tendsto S atTop (𝓝 S₀))
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (α θ : ℝ) :
    (∀ᶠ V : ℝ in atTop, truncZ N (↑(c * m)) V α θ ≠ 0) ∧
    Tendsto (fun V : ℝ => normCorr G N (H V) (S V) (↑(c * m)) V m α θ) atTop
      (𝓝 (volumeLimit G h S₀ (↑(c * m)) m α θ N)) :=
  variable_of_unit_S G N hH hS _ m α θ (fun V => ↑V)
    (tendsto_normCorr_euclidean G N 1 0 m α θ (mul_pos hc hm))

/-- Extension of `T001_133.variable_cutoff` to variable `H(V) → h` and `S(V) → S₀` (`c, m > 0`). -/
theorem variable_cutoff_S (G : R) {H S : ℝ → ℂ} {h S₀ : ℂ}
    (hH : Tendsto H atTop (𝓝 h)) (hS : Tendsto S atTop (𝓝 S₀))
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (α θ : ℝ) :
    (∀ V : ℝ, 0 < V → ∀ᶠ N in atTop, truncZ N (↑(c * m)) V α θ ≠ 0) ∧
    IteratedLimit (fun (V : ℝ) N => normCorr G N (H V) (S V) (↑(c * m)) V m α θ)
      atTop atTop (sumFirstValue G h S₀ (↑(c * m)) m θ) := by
  refine ⟨(variable_cutoff G hH 0 hc hm α θ).1, ?_⟩
  refine ⟨fun V => sumFirstValue G (H V) (S V) (↑(c * m)) m θ,
    Eventually.of_forall fun V => tendsto_normCorr_cutoff G (H V) (S V) _ V m α θ, ?_⟩
  unfold sumFirstValue
  simp_rw [sub_eq_add_neg, ← neg_smul]
  exact (hS.smul_const (1 : R)).add
    (((hH.div_const (m : ℂ)).mul_const (↑(c * m) : ℂ)).neg.smul_const (chiralPhase G (-θ)))

/-- Extension of `T001_133.variable_volume_iff` to variable `S(V) → S₀` in a nontrivial Hausdorff
complex algebra with continuous addition and scalar action (`c, m > 0`, `G² = 1`). -/
theorem variable_volume_iff_S [Nontrivial R] [T2Space R] {G : R} (hG : G * G = 1)
    {H S : ℝ → ℂ} {h S₀ : ℂ} (hH : Tendsto H atTop (𝓝 h)) (hS : Tendsto S atTop (𝓝 S₀))
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (α θ : ℝ) (L : R) :
    IteratedLimit (fun N (V : ℝ) => normCorr G N (H V) (S V) (↑(c * m)) V m α θ)
      atTop atTop L ↔
    (h = 0 ∨ ∀ N, dirichletSum N (twist α θ) ≠ 0) ∧
      L = regularLimit G h S₀ (↑(c * m)) m α := by
  have inner (N : ℕ) := (variable_volume_S G N hH hS hc hm α θ).2
  have he (hr : h = 0 ∨ ∀ N, dirichletSum N (twist α θ) ≠ 0) (N : ℕ) :
      volumeLimit G h S₀ (↑(c * m)) m α θ N = regularLimit G h S₀ (↑(c * m)) m α := by
    rcases hr with rfl | hr
    · simp [volumeLimit_zero, regularLimit]
    · exact volumeLimit_of_regular G h S₀ _ m α θ (hr N)
  constructor
  · rintro ⟨g, hg, hl⟩
    have ht : Tendsto (volumeLimit G h S₀ (↑(c * m)) m α θ) atTop (𝓝 L) :=
      hl.congr' (hg.mono fun N hN => tendsto_nhds_unique hN (inner N))
    have hr : h = 0 ∨ ∀ N, dirichletSum N (twist α θ) ≠ 0 := by
      by_cases hh : h = 0
      · exact Or.inl hh
      · exact Or.inr ((outer_limit_exists_iff hG hh
          (Complex.ofReal_ne_zero.mpr (mul_pos hc hm).ne') S₀ hm.ne' α θ).1 ⟨L, ht⟩)
    exact ⟨hr, tendsto_nhds_unique ht (tendsto_const_nhds.congr fun N => (he hr N).symm)⟩
  · rintro ⟨hr, rfl⟩
    exact ⟨_, Eventually.of_forall inner, tendsto_const_nhds.congr fun N => (he hr N).symm⟩

/-- Extension of `T001_133.count_orders` to variable `H(V) → h` and `S(V) → S₀` (for `c, m > 0`,
`G² = 1` in a nontrivial Hausdorff `ℂ`-algebra with continuous addition and scalar action): adding
`S(V) → S₀` shifts the limiting values by `S₀ • 1` (whenever the volume-first iterated limit
exists) and preserves the exact commutation criterion `h = 0 ∨ twist α θ = 1`. -/
theorem count_orders_S [Nontrivial R] [T2Space R] {G : R} (hG : G * G = 1)
    {H S : ℝ → ℂ} {h S₀ : ℂ} (hH : Tendsto H atTop (𝓝 h)) (hS : Tendsto S atTop (𝓝 S₀))
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (α θ : ℝ) :
    LimitsCommuteAt (fun N (V : ℝ) => normCorr G N (H V) (S V) (↑(c * m)) V m α θ)
      atTop atTop (sumFirstValue G h S₀ (↑(c * m)) m θ) ↔ h = 0 ∨ twist α θ = 1 := by
  rw [LimitsCommuteAt, and_iff_left (variable_cutoff_S G hH hS hc hm α θ).2,
    variable_volume_iff_S hG hH hS hc hm]
  by_cases hh : h = 0
  · simp [hh, sumFirstValue, regularLimit]
  rw [orders_agree_iff hG hh (Complex.ofReal_ne_zero.mpr (mul_pos hc hm).ne') S₀ hm.ne' α θ,
    or_iff_right hh, or_iff_right hh]
  have he : twist α θ = 1 ↔ Complex.exp (Complex.I * ((α : ℂ) + θ)) = -1 := by
    rw [twist, neg_eq_iff_eq_neg]
  rw [he]
  refine ⟨fun h => h.2, fun h => ⟨fun N => ?_, h⟩⟩
  rw [show twist α θ = 1 from he.2 h, dirichletSum, Finset.sum_congr rfl (fun _ _ => one_zpow _)]
  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr (by omega)

end VariableFreeTerm

end BoxDeficitAndVariableS

/-! ## Provenance Records -/

def sectorWeight_wirtinger_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.sectorWeight_wirtinger"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1872
    lineEnd := 1898
    latexLabel := some "eq:nuI"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def sectorWeight_barWirtinger_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.sectorWeight_barWirtinger" }

def single_bessel_collapse_pointwise_iff_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.single_bessel_collapse_pointwise_iff" }

def zero_order_always_single_bessel_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.zero_order_always_single_bessel" }

def single_bessel_ode_iff_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.single_bessel_ode_iff" }

def zero_order_const_coeff_iff_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.zero_order_const_coeff_iff" }

def additive_shift_mixing_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.additive_shift_mixing" }

def power_law_mixing_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.power_law_mixing" }

def inverse_norm_chirality_reversal_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.inverse_norm_chirality_reversal" }

def Z_ext_eq_Z_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.Z_ext_eq_Z" }

def Z_ext_contDiff_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.Z_ext_contDiff" }

def Z_ext_wirtinger_provenance : ProvenanceRecord :=
  { sectorWeight_wirtinger_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.Z_ext_wirtinger" }

def altNum_identity_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.altNum_identity"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1908
    lineEnd := 1912
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def even_altPartition_pos_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.even_altPartition_pos" }

def odd_altPartition_exists_unique_zero_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.odd_altPartition_exists_unique_zero" }

def odd_partition_exists_unique_zero_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.odd_partition_exists_unique_zero" }

def odd_zero_strictMono_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.odd_zero_strictMono" }

def altNum_neg_at_zero_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.altNum_neg_at_zero" }

def altRatio_tendsto_nhdsWithin_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.altRatio_tendsto_nhdsWithin" }

def insertion_pole_at_odd_zero_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.insertion_pole_at_odd_zero" }

def variable_volume_S_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.variable_volume_S" }

def variable_cutoff_S_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.variable_cutoff_S" }

def variable_volume_iff_S_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.variable_volume_iff_S" }

def count_orders_S_provenance : ProvenanceRecord :=
  { altNum_identity_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.count_orders_S" }

def sectorZ_tendsto_massless_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.sectorZ_tendsto_massless"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1132
    lineEnd := 1151
    latexLabel := some "correlation:sum"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def sectorCorr_tendsto_massless_provenance : ProvenanceRecord :=
  { sectorZ_tendsto_massless_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.sectorCorr_tendsto_massless" }

def fixedSectorRatio_zero_tendsto_massless_provenance : ProvenanceRecord :=
  { sectorZ_tendsto_massless_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.fixedSectorRatio_zero_tendsto_massless" }

def fixedSectorRatio_pos_residue_provenance : ProvenanceRecord :=
  { sectorZ_tendsto_massless_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.fixedSectorRatio_pos_residue" }

def fixedSectorRatio_neg_residue_provenance : ProvenanceRecord :=
  { sectorZ_tendsto_massless_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.fixedSectorRatio_neg_residue" }

def fixedSectorRatio_pos_not_tendsto_provenance : ProvenanceRecord :=
  { fixedSectorRatio_pos_residue_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.fixedSectorRatio_pos_not_tendsto"
    signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩ }

def fixedSectorRatio_neg_not_tendsto_provenance : ProvenanceRecord :=
  { fixedSectorRatio_neg_residue_provenance with
    leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.fixedSectorRatio_neg_not_tendsto"
    signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩ }

def truncZ_tendsto_massless_provenance : ProvenanceRecord :=
  { sectorZ_tendsto_massless_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.truncZ_tendsto_massless" }

def normCorr_tendsto_massless_zero_provenance : ProvenanceRecord :=
  { sectorZ_tendsto_massless_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.normCorr_tendsto_massless_zero" }

def normCorr_tendsto_massless_pos_provenance : ProvenanceRecord :=
  { sectorZ_tendsto_massless_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.normCorr_tendsto_massless_pos" }

def variable_ray_S_provenance : ProvenanceRecord :=
  { sectorZ_tendsto_massless_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.variable_ray_S" }

def cubeBox_deficit_eq_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.cubeBox_deficit_eq"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1125
    lineEnd := 1131
    latexLabel := some "eq:hav"
  }
  signedBy := ⟨"Jorge-Alda", "gemini-4-neon", .high⟩

def cubeDeficit_eq_integral_provenance : ProvenanceRecord :=
  { cubeBox_deficit_eq_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.cubeDeficit_eq_integral" }

def cubeDeficit_tendsto_zero_provenance : ProvenanceRecord :=
  { cubeBox_deficit_eq_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.cubeDeficit_tendsto_zero" }

def cubeDeficit_first_moment_bound_provenance : ProvenanceRecord :=
  { cubeBox_deficit_eq_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.cubeDeficit_first_moment_bound" }

def cubeDeficit_first_moment_limit_provenance : ProvenanceRecord :=
  { cubeBox_deficit_eq_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.cubeDeficit_first_moment_limit" }

def cubeDeficit_rate_implies_first_moment_provenance : ProvenanceRecord :=
  { cubeBox_deficit_eq_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.cubeDeficit_rate_implies_first_moment" }

def heavy_tail_1d_counterexample_provenance : ProvenanceRecord :=
  { cubeBox_deficit_eq_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_141.heavy_tail_1d_counterexample" }

end LeanHEP.Topics.StrongCP.Extensions.T001_141
