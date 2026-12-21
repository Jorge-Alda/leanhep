/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_73
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# T001-80: Measurability and local-boundedness regularity for real-charge cluster cancellation

The integer approximation appears at `cpconservation.tex:606` in
`Ai:2024cnp` (`arXiv:2404.16026v2`). Line 608 motivates exterior cancellation.
The phase implication in lines 609–612 (`eq:ftheta`, `#EQ-10`) requires extra
hypotheses. For example, the multiplicative weight f(x) = exp(x) has
modulus greater than one at x = 1. Even a unit character on ℝ can be
discontinuous, as shown by `Charges.discontinuous_example`.

In a working copy, end line 608 after “from the fractions.” and replace
lines 609–612 with the following sufficient conditions for the phase formula.

```latex
Let $G=\mathbb{Z}$ or $G=\mathbb{R}$ and let $f:G\to\mathbb{C}$
satisfy $|f(x)|=1$ for every $x\in G$. For $G=\mathbb{R}$ assume
also that $f$ is Lebesgue measurable. Then
\begin{align}
\label{eq:ftheta}
  \bigl(\forall x,y\in G,\ f(x+y)=f(x)f(y)\bigr)
  \Rightarrow \exists\theta\in\mathbb{R}\ \forall x\in G,\quad
  f(x)=\mathrm{e}^{\mathrm{i}x\theta}.
\end{align}
```

Multiplicativity and unit modulus give f(0) = 1. The finite cancellation
test compares ratios only when both denominators are nonzero and permits
an overall factor f(0). It leaves the order of limits in line 613 open.

Extends `T001-73` (`ClusterCancellation.Charges`) and addresses the future work noted in `R001-73`.

## Summary of proved results
1. **Lebesgue measurability upgrade via Steinhaus's theorem:**
   - `aemeasurable_character_continuousAt_zero`, `continuous_character_eq_exp`: every Lebesgue
     measurable real character `χ : ℝ → ℂ` is continuous and of the exponential form
     `χ(x) = exp(z * x)` (`z : ℂ`).
   - `cancels_aemeasurable_classification`, `cancels_unit_aemeasurable_phase`: upgrades `T001-73`'s
     `ContinuousAt f 0` hypothesis to `AEMeasurable f volume`. Under `Cancels f`, one obtains
     `f = 0` or `f(x) = f(0) exp(z x)` with complex `z`. The real-charge analogue of `ASSUMP-05`, namely `∀ x, ‖f x‖ = 1`,
     gives `f(x) = f(0) exp(i θ x)` with real `θ`.
2. **Local boundedness and sufficient positive-measure conditions:**
   - `local_boundedness_insufficient_complex`: local (or even global) boundedness of `‖f‖` on
     nonempty intervals / positive-measure sets does NOT force continuity of complex `f : ℝ → ℂ`
     (witnessed by `Charges.discontinuous_example`, which has `‖f x‖ = 1` globally).
   - `cancels_locally_bounded_norm_exp`, `cancels_bounded_norm_exp_of_nullMeasurableSet`: for `Cancels f` with `f 0 ≠ 0`,
     an upper norm bound on a nonempty open interval or bounds `0 < m ≤ ‖f x‖ ≤ M` on a
     positive-measure Lebesgue-measurable set give the continuous exponential modulus `‖f x‖ = ‖f 0‖ * exp(α x)`.
   - `cancels_real_locally_bounded_exp`: assume `Cancels f`, `f 0 ≠ 0` and `(f x / f 0).im = 0`
     for all x. An upper norm bound on a nonempty open interval gives continuous
     `f(x) = f(0) exp(α x)` for real α.
   - `cancels_re_ge_pos_Ioo_exp`, `cancels_ball_exp_of_nullMeasurableSet`: for `Cancels f` with `f 0 ≠ 0`, a sector condition (`Re(f x / f 0) ≥ c₀ > 0` on a nonempty open interval, or `‖f x / f 0 - 1‖ ≤ c < 1/3`
     on a positive-measure Lebesgue-measurable set) gives full continuity and `f x = f 0 * exp(z * x)`
     for complex z. Under unit modulus, `Charges.unit_iff` then yields the phase form.
3. **Explicit coupled `ℓ¹(ℤ)` infinite-support distinct-exterior witness:**
   - `coupled_infinite_support_witness`: for every scaled unit character `f(k) = c * r^k`
     (`c ≠ 0`, `‖r‖ = 1`), explicit strictly-positive full-support `ℓ¹(ℤ)` weights
     `a = geomTwoSided (1/2)`, `b₁ = geomTwoSided (1/2)`, `b₂ = geomTwoSided (1/3)` (`b₁ ≠ b₂`)
     yield admissible pairs with nonzero denominators and equal observable ratios for both
     bounded (`O₁ = 1_{0}`) and polynomial (`O₂ n = n`) non-constant observables.

F001-80 formulates Lebesgue measurability using `AEMeasurable f volume` and
`NullMeasurableSet E volume`. The Borel specializations retain their original names.
Continuum cluster decomposition (`Ai:2024cnp#ASSUMP-04`) remains separate.

- **Signed-By (T001-80):** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: high`
- **Signed-By (F001-80):** `@arossia94` | `model: gpt-6.2-astra` | `effort: ultra`
-/

namespace LeanHEP.Topics.StrongCP.ClusterCancellation.Regularity

open Filter Topology Set MeasureTheory
open scoped NNReal Pointwise
open LeanHEP LeanHEP.Topics.StrongCP.ClusterCancellation
open LeanHEP.Topics.StrongCP.ClusterCancellation.Charges

noncomputable section

/-! ## Section 1: Basic Character Algebra and Steinhaus Measurability Upgrade -/

lemma character_ne_zero {χ : ℝ → ℂ} (hχ : Character χ) (x : ℝ) : χ x ≠ 0 := by
  intro hx
  have h0 : χ 0 = χ x * χ (-x) := by rw [← hχ.2, add_neg_cancel]
  rw [hχ.1, hx, zero_mul] at h0
  exact one_ne_zero h0

lemma character_neg {χ : ℝ → ℂ} (hχ : Character χ) (x : ℝ) : χ (-x) = (χ x)⁻¹ := by
  apply mul_left_cancel₀ (character_ne_zero hχ x)
  rw [← hχ.2, add_neg_cancel, hχ.1, mul_inv_cancel₀ (character_ne_zero hχ x)]

lemma character_sub {χ : ℝ → ℂ} (hχ : Character χ) (x y : ℝ) : χ (x - y) = χ x / χ y := by
  rw [sub_eq_add_neg, hχ.2, character_neg hχ, div_eq_mul_inv]

/-- Steinhaus for a Lebesgue-measurable set of positive volume, using a Borel
subset of the same volume. -/
lemma sub_mem_nhds_zero_of_nullMeasurableSet {E : Set ℝ}
    (hE : NullMeasurableSet E volume) (hpos : 0 < volume E) : E - E ∈ 𝓝 (0 : ℝ) := by
  obtain ⟨B, hsub, hB, heq⟩ := hE.exists_measurable_subset_ae_eq
  have hBpos : 0 < volume B := (measure_congr heq).symm ▸ hpos
  exact Filter.mem_of_superset (volume.sub_mem_nhds_zero_of_addHaar_pos B hB hBpos)
    (Set.sub_subset_sub hsub hsub)

/-- **Steinhaus measurability theorem for complex characters:**
Every Lebesgue measurable character `χ : ℝ → ℂ` is continuous at `0`. -/
theorem aemeasurable_character_continuousAt_zero {χ : ℝ → ℂ} (hχ : Character χ)
    (hm : AEMeasurable χ volume) : ContinuousAt χ 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / 5)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_eps : 4 * δ < ε := by
    have : δ ≤ ε / 5 := min_le_right _ _
    linarith
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense ℂ
  let D0 : Set ℂ := {z ∈ D | z ≠ 0}
  have hD0_cnt : D0.Countable := hD_cnt.mono fun _ hz => hz.1
  have hcover : (⋃ z ∈ D0, χ ⁻¹' Metric.ball z (δ * ‖z‖)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Metric.mem_ball, Set.mem_univ, iff_true]
    have hxw : 0 < ‖χ x‖ := norm_pos_iff.mpr (character_ne_zero hχ x)
    have hrad : 0 < (δ / 2) * ‖χ x‖ := by positivity
    obtain ⟨z, hzball, hzD⟩ := Metric.dense_iff.mp hD_dense (χ x) ((δ / 2) * ‖χ x‖) hrad
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hzball
    have htri := norm_sub_norm_le (χ x) z
    have hz_ge : (1 / 2) * ‖χ x‖ ≤ ‖z‖ := by nlinarith
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
    refine ⟨z, ⟨hzD, hz_ne⟩, ?_⟩
    rw [dist_eq_norm]
    calc ‖χ x - z‖ < (δ / 2) * ‖χ x‖ := hzball
      _ ≤ δ * ‖z‖ := by nlinarith
  have hex : ∃ z ∈ D0, 0 < volume (χ ⁻¹' Metric.ball z (δ * ‖z‖)) := by
    by_contra hall
    push Not at hall
    have hzero : volume (Set.univ : Set ℝ) = 0 := by
      rw [← hcover]
      refine measure_biUnion_null_iff hD0_cnt |>.mpr fun z hz => ?_
      exact le_antisymm (hall z hz) bot_le
    have hpos : (0 : ENNReal) < volume (Set.univ : Set ℝ) := by simp
    exact hpos.ne' hzero
  obtain ⟨z, ⟨_, hz_ne⟩, hEpos⟩ := hex
  set E : Set ℝ := χ ⁻¹' Metric.ball z (δ * ‖z‖)
  have hE_meas : NullMeasurableSet E volume :=
    hm.nullMeasurableSet_preimage Metric.isOpen_ball.measurableSet
  have hnhds : E - E ∈ 𝓝 (0 : ℝ) :=
    sub_mem_nhds_zero_of_nullMeasurableSet hE_meas hEpos
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨r, hr_pos, fun d hd => ?_⟩
  have hd_mem : d ∈ E - E := hr_sub hd
  obtain ⟨x, hxE, y, hyE, hxy⟩ := Set.mem_sub.mp hd_mem
  rw [← hxy, hχ.1, dist_eq_norm, character_sub hχ]
  have hx_lt : ‖χ x - z‖ < δ * ‖z‖ := by simpa [E, Metric.mem_ball, dist_eq_norm] using hxE
  have hy_lt : ‖χ y - z‖ < δ * ‖z‖ := by simpa [E, Metric.mem_ball, dist_eq_norm] using hyE
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hy_ge : (1 / 2) * ‖z‖ ≤ ‖χ y‖ := by
    have htri := norm_sub_norm_le z (χ y)
    rw [norm_sub_rev] at htri
    nlinarith
  have hxy_lt : ‖χ x - χ y‖ < 2 * δ * ‖z‖ := by
    calc ‖χ x - χ y‖ = ‖(χ x - z) - (χ y - z)‖ := by ring_nf
      _ ≤ ‖χ x - z‖ + ‖χ y - z‖ := norm_sub_le _ _
      _ < δ * ‖z‖ + δ * ‖z‖ := add_lt_add hx_lt hy_lt
      _ = 2 * δ * ‖z‖ := by ring
  have hy_ne : χ y ≠ 0 := character_ne_zero hχ y
  rw [show χ x / χ y - 1 = (χ x - χ y) / χ y by field_simp [hy_ne], norm_div]
  calc ‖χ x - χ y‖ / ‖χ y‖
      < (2 * δ * ‖z‖) / ((1 / 2) * ‖z‖) := by
        rw [div_lt_div_iff₀ (norm_pos_iff.mpr hy_ne) (by positivity)]
        have h1 := mul_lt_mul_of_pos_right hxy_lt (by positivity : 0 < (1 / 2) * ‖z‖)
        have h2 := mul_le_mul_of_nonneg_left hy_ge (by positivity : 0 ≤ 2 * δ * ‖z‖)
        linarith
    _ = 4 * δ := by field_simp [hz_pos.ne']; ring
    _ < ε := hδ_lt_eps

/-- Borel-measurable specialization of `aemeasurable_character_continuousAt_zero`. -/
theorem measurable_character_continuousAt_zero {χ : ℝ → ℂ} (hχ : Character χ)
    (hm : Measurable χ) : ContinuousAt χ 0 :=
  aemeasurable_character_continuousAt_zero hχ hm.aemeasurable

/-- Every character continuous at `0` is continuous everywhere and equals `exp(z * x)` for some `z : ℂ`. -/
theorem continuous_character_eq_exp {χ : ℝ → ℂ} (hχ : Character χ) (hc : ContinuousAt χ 0) :
    Continuous χ ∧ ∃ z : ℂ, ∀ x : ℝ, χ x = Complex.exp (z * (x : ℂ)) := by
  have hcont : Continuous χ := continuous_character hχ hc
  refine ⟨hcont, ?_⟩
  -- Radial part: `a(x) = log ‖χ x‖` is continuous and additive, hence `a(x) = α * x`
  let a : ℝ →+ ℝ :=
    { toFun := fun x => Real.log ‖χ x‖
      map_zero' := by simp [hχ.1]
      map_add' := fun x y => by
        rw [hχ.2, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (character_ne_zero hχ x))
          (norm_ne_zero_iff.mpr (character_ne_zero hχ y))] }
  have ha_cont : Continuous a :=
    Continuous.log hcont.norm fun x => norm_ne_zero_iff.mpr (character_ne_zero hχ x)
  have ha_lin : ∀ x : ℝ, Real.log ‖χ x‖ = a 1 * x := fun x => by
    change a x = a 1 * x
    simpa [smul_eq_mul, mul_comm] using map_real_smul a ha_cont x 1
  have hnorm_eq : ∀ x : ℝ, ‖χ x‖ = Real.exp (a 1 * x) := fun x => by
    rw [← ha_lin x, Real.exp_log (norm_pos_iff.mpr (character_ne_zero hχ x))]
  -- Phase part: `u(x) = χ(x) / ‖χ(x)‖` is a continuous unit-modulus character
  let u : ℝ → ℂ := fun x => χ x / (‖χ x‖ : ℂ)
  have hu_char : Character u := by
    refine ⟨by simp [u, hχ.1], fun x y => ?_⟩
    simp only [u, hχ.2, norm_mul, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (character_ne_zero hχ x)),
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (character_ne_zero hχ y))]
  have hu_unit : ∀ x : ℝ, ‖u x‖ = 1 := fun x => by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr (character_ne_zero hχ x)),
      div_self (norm_ne_zero_iff.mpr (character_ne_zero hχ x))]
  have hu_cont0 : ContinuousAt u 0 :=
    hcont.continuousAt.div (Complex.continuous_ofReal.continuousAt.comp hcont.norm.continuousAt)
      (by simp [hχ.1])
  obtain ⟨θ, hθ⟩ := phase hu_char hu_unit hu_cont0
  refine ⟨(a 1 : ℂ) + (θ : ℂ) * Complex.I, fun x => ?_⟩
  have hx_eq : χ x = ((‖χ x‖ : ℝ) : ℂ) * u x := by
    dsimp only [u]
    exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (character_ne_zero hχ x)))).symm
  rw [hx_eq, hnorm_eq x, hθ x, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **Measurable real-charge cluster classification (`Ai:2024cnp#EQ-10`):**
Any Lebesgue measurable weight `f : ℝ → ℂ` satisfying `Cancels f` is either identically zero
or continuous and exponential `f(x) = f(0) * exp(z * x)`. -/
theorem cancels_aemeasurable_classification {f : ℝ → ℂ} (h : Cancels f) (hm : AEMeasurable f volume) :
    f = 0 ∨ (Continuous f ∧ ∃ z : ℂ, ∀ x : ℝ, f x = f 0 * Complex.exp (z * (x : ℂ))) := by
  rcases (real_classification f).mp h with rfl | ⟨c, χ, hc0, hχ, hf⟩
  · exact Or.inl rfl
  · right
    have h0 : f 0 = c := by rw [hf, hχ.1, mul_one]
    have hχ_eq : χ = fun x => f x / c := funext fun x => by rw [hf, mul_div_cancel_left₀ _ hc0]
    have hχ_meas : AEMeasurable χ volume := by rw [hχ_eq]; exact hm.div_const c
    obtain ⟨hχ_cont, z, hz⟩ := continuous_character_eq_exp hχ
      (aemeasurable_character_continuousAt_zero hχ hχ_meas)
    refine ⟨?_, z, fun x => by rw [h0, hf x, hz x]⟩
    have hf_eq : f = fun x => c * χ x := funext hf
    rw [hf_eq]; exact continuous_const.mul hχ_cont

/-- Borel-measurable specialization of `cancels_aemeasurable_classification`. -/
theorem cancels_measurable_classification {f : ℝ → ℂ} (h : Cancels f) (hm : Measurable f) :
    f = 0 ∨ (Continuous f ∧ ∃ z : ℂ, ∀ x : ℝ, f x = f 0 * Complex.exp (z * (x : ℂ))) :=
  cancels_aemeasurable_classification h hm.aemeasurable

/-- **Unit-modulus measurable classification (`Ai:2024cnp#EQ-10`, `#ASSUMP-05`):**
For a Lebesgue-measurable cancellable weight of unit modulus, `T001-73`'s `unit_iff` gives `f(x) = f(0) * exp(i * θ * x)`. -/
theorem cancels_unit_aemeasurable_phase {f : ℝ → ℂ} (h : Cancels f)
    (hu : ∀ x : ℝ, ‖f x‖ = 1) (hm : AEMeasurable f volume) :
    Continuous f ∧ ∃ θ : ℝ, ∀ x : ℝ, f x = f 0 * Complex.exp (((θ * x : ℝ) : ℂ) * Complex.I) := by
  rcases cancels_aemeasurable_classification h hm with rfl | ⟨hcont, _, _⟩
  · have := hu 0; simp at this
  · exact ⟨hcont, (unit_iff h hu).mp hcont.continuousAt⟩

/-- Borel-measurable specialization of `cancels_unit_aemeasurable_phase`. -/
theorem cancels_unit_measurable_phase {f : ℝ → ℂ} (h : Cancels f)
    (hu : ∀ x : ℝ, ‖f x‖ = 1) (hm : Measurable f) :
    Continuous f ∧ ∃ θ : ℝ, ∀ x : ℝ, f x = f 0 * Complex.exp (((θ * x : ℝ) : ℂ) * Complex.I) :=
  cancels_unit_aemeasurable_phase h hu hm.aemeasurable

/-! ## Section 2: Local Boundedness & Positive-Measure Regularity -/

/-- **Negative result for complex local boundedness:**
Global (hence local-interval and positive-measure) boundedness of `‖f‖` does NOT force continuity
or exponential form for complex-valued `Cancels f` weights. -/
theorem local_boundedness_insufficient_complex :
    ∃ f : ℝ → ℂ, Cancels f ∧ (∀ x : ℝ, ‖f x‖ = 1) ∧
      (∀ (a b : ℝ), ∀ x ∈ Ioo a b, ‖f x‖ ≤ 1) ∧
      (∀ (E : Set ℝ), ∀ x ∈ E, ‖f x‖ ≤ 1) ∧
      ¬ ContinuousAt f 0 ∧
      ¬ ∃ c z : ℂ, ∀ x : ℝ, f x = c * Complex.exp (z * (x : ℂ)) := by
  obtain ⟨f, _, hcan, hunit, hdiscont, hnoexp⟩ := discontinuous_example
  exact ⟨f, hcan, hunit, fun _ _ x _ => (hunit x).le, fun _ x _ => (hunit x).le, hdiscont, hnoexp⟩

/-- Elementary Darboux theorem: an additive function `a : ℝ → ℝ` bounded above on a nonempty
open interval `(c, d)` is continuous and linear (`a(x) = a(1) * x`). -/
lemma additive_bounded_above_on_Ioo_linear {a : ℝ → ℝ}
    (hadd : ∀ x y : ℝ, a (x + y) = a x + a y)
    {c d M : ℝ} (hcd : c < d) (hbdd : ∀ x ∈ Ioo c d, a x ≤ M) :
    Continuous a ∧ ∀ x : ℝ, a x = a 1 * x := by
  have ha0 : a 0 = 0 := by have := hadd 0 0; rw [add_zero] at this; linarith
  have haneg : ∀ x : ℝ, a (-x) = -a x := fun x => by
    have := hadd x (-x); rw [add_neg_cancel, ha0] at this; linarith
  have ha_nat : ∀ (n : ℕ) (x : ℝ), a ((n : ℝ) * x) = (n : ℝ) * a x := fun n x => by
    induction n with
    | zero => simp [ha0]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd, ih]; ring
  set x0 : ℝ := (c + d) / 2
  set δ : ℝ := (d - c) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set B : ℝ := max (M - a x0) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have habs_bdd : ∀ h : ℝ, |h| < δ → |a h| ≤ B := fun h hh => by
    have hlt := abs_lt.mp hh
    have hp : x0 + h ∈ Ioo c d := ⟨by dsimp only [x0, δ] at *; linarith, by dsimp only [x0, δ] at *; linarith⟩
    have hm : x0 - h ∈ Ioo c d := ⟨by dsimp only [x0, δ] at *; linarith, by dsimp only [x0, δ] at *; linarith⟩
    have h1 : a h ≤ M - a x0 := by linarith [hbdd (x0 + h) hp, hadd x0 h]
    have h2 : -a h ≤ M - a x0 := by
      have := hbdd (x0 - h) hm
      rw [sub_eq_add_neg, hadd, haneg] at this
      linarith
    exact abs_le.mpr ⟨by linarith [le_max_left (M - a x0) 0], by linarith [le_max_left (M - a x0) 0]⟩
  have hcont0 : ContinuousAt a 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (B / ε)
    have hn_pos : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    refine ⟨δ / (n : ℝ), by positivity, fun x hx => ?_⟩
    rw [Real.dist_eq, sub_zero] at hx
    rw [ha0, Real.dist_eq, sub_zero]
    have hnx : |(n : ℝ) * x| < δ := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact (lt_div_iff₀' hn_pos).mp hx
    have hle : (n : ℝ) * |a x| ≤ B := by
      have h := habs_bdd ((n : ℝ) * x) hnx
      rwa [ha_nat, abs_mul, abs_of_pos hn_pos] at h
    have hB_lt : B < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    have : |a x| ≤ B / (n : ℝ) := (le_div_iff₀' hn_pos).mpr hle
    have : B / (n : ℝ) < ε := (div_lt_iff₀' hn_pos).mpr (by linarith)
    linarith
  have hcont : Continuous a := by
    rw [continuous_iff_continuousAt]
    intro x
    have he : a = fun y => a (y - x) + a x := funext fun y => by rw [← hadd, sub_add_cancel]
    have ht : ContinuousAt (fun y : ℝ => y - x) x := by fun_prop
    exact he.symm ▸ (show ContinuousAt (fun y => a (y - x) + a x) x from
      (hcont0.comp_of_eq ht (sub_self x)).add continuousAt_const)
  let A : ℝ →+ ℝ := ⟨⟨a, ha0⟩, hadd⟩
  exact ⟨hcont, fun x => by simpa [A, smul_eq_mul, mul_comm] using map_real_smul A hcont x 1⟩

/-- **Modulus regularity under local boundedness on a nonempty interval:**
For any nonzero `Cancels f`, an upper bound `‖f x‖ ≤ M` on a nonempty open interval `(c, d)`
forces the modulus `x ↦ ‖f x‖` to be continuous and exponential `‖f 0‖ * exp(α x)`. -/
theorem cancels_locally_bounded_norm_exp {f : ℝ → ℂ} (h : Cancels f) (hf0 : f 0 ≠ 0)
    {c d M : ℝ} (hcd : c < d) (hbdd : ∀ x ∈ Ioo c d, ‖f x‖ ≤ M) :
    Continuous (fun x => ‖f x‖) ∧ ∃ α : ℝ, ∀ x : ℝ, ‖f x‖ = ‖f 0‖ * Real.exp (α * x) := by
  rcases (real_classification f).mp h with rfl | ⟨c0, χ, hc0, hχ, hf⟩
  · exact absurd rfl hf0
  have h0 : f 0 = c0 := by rw [hf, hχ.1, mul_one]
  have hc0_pos : 0 < ‖c0‖ := norm_pos_iff.mpr hc0
  have hM_pos : 0 < M := by
    set mid := (c + d) / 2
    have hmid : mid ∈ Ioo c d := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hfm : 0 < ‖f mid‖ := by
      rw [hf, norm_mul]; exact mul_pos hc0_pos (norm_pos_iff.mpr (character_ne_zero hχ mid))
    exact lt_of_lt_of_le hfm (hbdd mid hmid)
  let a : ℝ → ℝ := fun x => Real.log ‖χ x‖
  have hadd : ∀ x y : ℝ, a (x + y) = a x + a y := fun x y => by
    dsimp only [a]
    rw [hχ.2, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (character_ne_zero hχ x))
      (norm_ne_zero_iff.mpr (character_ne_zero hχ y))]
  have habdd : ∀ x ∈ Ioo c d, a x ≤ Real.log (M / ‖c0‖) := fun x hx => by
    dsimp only [a]
    apply Real.log_le_log (norm_pos_iff.mpr (character_ne_zero hχ x))
    rw [le_div_iff₀ hc0_pos, mul_comm, ← norm_mul, ← hf]
    exact hbdd x hx
  obtain ⟨_, ha_lin⟩ := additive_bounded_above_on_Ioo_linear hadd hcd habdd
  have hnorm : ∀ x : ℝ, ‖f x‖ = ‖f 0‖ * Real.exp (a 1 * x) := fun x => by
    rw [hf x, norm_mul, h0, ← Real.exp_log (norm_pos_iff.mpr (character_ne_zero hχ x))]
    congr 2; exact ha_lin x
  refine ⟨?_, a 1, hnorm⟩
  rw [show (fun x => ‖f x‖) = fun x => ‖f 0‖ * Real.exp (a 1 * x) from funext hnorm]
  fun_prop

/-- **Modulus regularity on a positive-measure measurable set (via Steinhaus):**
For any nonzero `Cancels f`, a two-sided bound `0 < m ≤ ‖f x‖ ≤ M` on a Lebesgue measurable set `E`
of positive measure forces `‖f x‖ = ‖f 0‖ * exp(α x)` globally. -/
theorem cancels_bounded_norm_exp_of_nullMeasurableSet {f : ℝ → ℂ} (h : Cancels f) (hf0 : f 0 ≠ 0)
    {E : Set ℝ} (hE : NullMeasurableSet E volume) (hEpos : 0 < volume E)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ x ∈ E, m ≤ ‖f x‖) (hhi : ∀ x ∈ E, ‖f x‖ ≤ M) :
    Continuous (fun x => ‖f x‖) ∧ ∃ α : ℝ, ∀ x : ℝ, ‖f x‖ = ‖f 0‖ * Real.exp (α * x) := by
  have hnhds : E - E ∈ 𝓝 (0 : ℝ) :=
    sub_mem_nhds_zero_of_nullMeasurableSet hE hEpos
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  rcases (real_classification f).mp h with rfl | ⟨c0, χ, hc0, hχ, hf⟩
  · exact absurd rfl hf0
  have h0 : f 0 = c0 := by rw [hf, hχ.1, mul_one]
  refine cancels_locally_bounded_norm_exp h hf0 (c := -δ) (d := δ) (M := ‖c0‖ * (M / m))
    (by linarith) fun d hd => ?_
  have hd_ball : d ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hd
  obtain ⟨x, hxE, y, hyE, rfl⟩ := Set.mem_sub.mp (hsub hd_ball)
  rw [hf, norm_mul, character_sub hχ, norm_div]
  have hdiv : ‖χ x‖ / ‖χ y‖ = ‖f x‖ / ‖f y‖ := by
    rw [hf x, hf y, norm_mul, norm_mul]
    have hc_ne : ‖c0‖ ≠ 0 := norm_ne_zero_iff.mpr hc0
    field_simp [hc_ne]
  rw [hdiv]
  have hbound : ‖f x‖ / ‖f y‖ ≤ M / m :=
    div_le_div₀ (le_trans hm.le (hlo x hxE |>.trans (hhi x hxE))) (hhi x hxE) hm (hlo y hyE)
  exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)

/-- Borel-set specialization of `cancels_bounded_norm_exp_of_nullMeasurableSet`. -/
theorem cancels_pos_measure_bounded_norm_exp {f : ℝ → ℂ} (h : Cancels f) (hf0 : f 0 ≠ 0)
    {E : Set ℝ} (hE : MeasurableSet E) (hEpos : 0 < volume E)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ x ∈ E, m ≤ ‖f x‖) (hhi : ∀ x ∈ E, ‖f x‖ ≤ M) :
    Continuous (fun x => ‖f x‖) ∧ ∃ α : ℝ, ∀ x : ℝ, ‖f x‖ = ‖f 0‖ * Real.exp (α * x) :=
  cancels_bounded_norm_exp_of_nullMeasurableSet h hf0 hE.nullMeasurableSet hEpos hm hlo hhi

/-- Every real-valued character on `ℝ` is strictly positive (`χ x = χ(x/2)² > 0`). -/
lemma real_character_pos {χ : ℝ → ℂ} (hχ : Character χ) (hreal : ∀ x : ℝ, (χ x).im = 0)
    (x : ℝ) : 0 < (χ x).re := by
  have hsq : χ x = χ (x / 2) * χ (x / 2) := by rw [← hχ.2, add_halves]
  have hre : (χ x).re = (χ (x / 2)).re ^ 2 := by
    rw [hsq, Complex.mul_re, hreal (x / 2)]; ring
  have hne : (χ (x / 2)).re ≠ 0 := by
    intro hz
    apply character_ne_zero hχ (x / 2)
    exact Complex.ext hz (hreal (x / 2))
  rw [hre]; exact sq_pos_of_ne_zero hne

/-- **Real-valued local boundedness classification:**
If `f : ℝ → ℂ` satisfies `Cancels f`, `f 0 ≠ 0`, takes real ratio values `(f x / f 0).im = 0`,
and is bounded on a nonempty open interval `(c, d)`, then `f` is continuous and `f(x) = f(0) * exp(α x)`. -/
theorem cancels_real_locally_bounded_exp {f : ℝ → ℂ} (h : Cancels f) (hf0 : f 0 ≠ 0)
    (hreal : ∀ x : ℝ, (f x / f 0).im = 0)
    {c d M : ℝ} (hcd : c < d) (hbdd : ∀ x ∈ Ioo c d, ‖f x‖ ≤ M) :
    Continuous f ∧ ∃ α : ℝ, ∀ x : ℝ, f x = f 0 * Complex.exp (((α * x : ℝ) : ℂ)) := by
  obtain ⟨_, α, hnorm⟩ := cancels_locally_bounded_norm_exp h hf0 hcd hbdd
  rcases (real_classification f).mp h with rfl | ⟨c0, χ, hc0, hχ, hf⟩
  · exact absurd rfl hf0
  have h0 : f 0 = c0 := by rw [hf, hχ.1, mul_one]
  have hχ_real : ∀ x : ℝ, (χ x).im = 0 := fun x => by
    have := hreal x; rw [hf x, h0, mul_div_cancel_left₀ _ hc0] at this; exact this
  have hχ_eq : ∀ x : ℝ, χ x = ((Real.exp (α * x) : ℝ) : ℂ) := fun x => by
    have hpos := real_character_pos hχ hχ_real x
    have hn : ‖χ x‖ = Real.exp (α * x) := by
      have h1 := hnorm x; rw [hf x, norm_mul, h0] at h1
      exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hc0) h1
    have hre_eq : (χ x).re = ‖χ x‖ := by
      have hx : χ x = ((χ x).re : ℂ) := Complex.ext (by simp) (by simp [hχ_real x])
      calc (χ x).re = |(χ x).re| := (abs_of_pos hpos).symm
        _ = ‖((χ x).re : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖χ x‖ := by rw [← hx]
    exact Complex.ext (by simp only [Complex.ofReal_re, hre_eq, hn])
      (by simp only [Complex.ofReal_im, hχ_real x])
  have hf_eq : ∀ x : ℝ, f x = f 0 * Complex.exp (((α * x : ℝ) : ℂ)) := fun x => by
    rw [hf x, h0, hχ_eq x, Complex.ofReal_exp]
  refine ⟨?_, α, hf_eq⟩
  rw [show f = fun x => f 0 * Complex.exp (((α * x : ℝ) : ℂ)) from funext hf_eq]
  fun_prop

/-- Elementary non-wraparound lemma: if a unit-modulus character `u : ℝ → ℂ` stays in the open
right half-plane `{Re > 0}` on a nonempty open interval `(c, d)`, then `u` is continuous at `0`. -/
lemma unit_character_re_pos_on_Ioo_continuousAt_zero {u : ℝ → ℂ} (hu : Character u)
    (hunit : ∀ x : ℝ, ‖u x‖ = 1) {c d : ℝ} (hcd : c < d)
    (hre : ∀ x ∈ Ioo c d, 0 < (u x).re) : ContinuousAt u 0 := by
  set x0 : ℝ := (c + d) / 2
  set δ : ℝ := (d - c) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have harg_half : ∀ x ∈ Ioo c d, -(Real.pi / 2) < Complex.arg (u x) ∧ Complex.arg (u x) < Real.pi / 2 :=
    fun x hx => Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre x hx)) |> abs_lt.mp
  -- For any `n ≥ 1` and `|h| < δ / n`, prove `|arg(u h)| < π / n` by induction with zero wraparound
  have harg_small : ∀ (n : ℕ), 0 < n → ∀ h : ℝ, |h| < δ / (n : ℝ) →
      |Complex.arg (u h)| < Real.pi / (n : ℝ) := fun n hn h hh => by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmem : ∀ k : ℕ, k ≤ n → x0 + (k : ℝ) * h ∈ Ioo c d := fun k hk => by
      have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      have hkh : |(k : ℝ) * h| < δ := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        calc (k : ℝ) * |h| ≤ (n : ℝ) * |h| := mul_le_mul_of_nonneg_right hk_le (abs_nonneg _)
          _ < (n : ℝ) * (δ / (n : ℝ)) := mul_lt_mul_of_pos_left hh hn_pos
          _ = δ := mul_div_cancel₀ _ hn_pos.ne'
      have hlt := abs_lt.mp hkh
      exact ⟨by dsimp only [x0, δ] at *; linarith, by dsimp only [x0, δ] at *; linarith⟩
    have hu_exp : ∀ x : ℝ, u x = Complex.exp ((Complex.arg (u x) : ℂ) * Complex.I) := fun x => by
      have := Complex.norm_mul_exp_arg_mul_I (u x)
      rw [hunit x, Complex.ofReal_one, one_mul] at this
      exact this.symm
    -- Step 1: `arg(u h) < π` (strictly `< π`, since `u(x0)` and `u(x0 + h)` are both in `{Re > 0}`)
    have harg_lt_pi : |Complex.arg (u h)| < Real.pi := by
      have h0 := harg_half x0 (by simpa using hmem 0 (Nat.zero_le n))
      have h1 := harg_half (x0 + h) (by simpa using hmem 1 hn)
      have hprod : Complex.exp (((Complex.arg (u x0) + Complex.arg (u h) - Complex.arg (u (x0 + h)) : ℝ) : ℂ) *
          Complex.I) = 1 := by
        rw [show (((Complex.arg (u x0) + Complex.arg (u h) - Complex.arg (u (x0 + h)) : ℝ) : ℂ) * Complex.I) =
          (Complex.arg (u x0) : ℂ) * Complex.I + (Complex.arg (u h) : ℂ) * Complex.I -
          (Complex.arg (u (x0 + h)) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_add, ← hu_exp, ← hu_exp, ← hu_exp, ← hu.2]
        exact div_self (character_ne_zero hu _)
      obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp hprod
      have hjR : Complex.arg (u x0) + Complex.arg (u h) - Complex.arg (u (x0 + h)) = (j : ℝ) * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hc := mul_right_cancel₀ hI (by
          push_cast at hj ⊢
          linear_combination hj :
          (((Complex.arg (u x0) + Complex.arg (u h) - Complex.arg (u (x0 + h)) : ℝ) : ℂ)) * Complex.I =
          (((j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
        exact Complex.ofReal_injective hc
      have hpi_le := Complex.neg_pi_lt_arg (u h)
      have hpi_ge := Complex.arg_le_pi (u h)
      have hj0 : j = 0 := by
        have hlt1 : (j : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [Real.pi_pos]
        have hgt1 : -(2 * Real.pi) < (j : ℝ) * (2 * Real.pi) := by linarith [Real.pi_pos]
        have hjlt : (j : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have hjgt : (-1 : ℝ) < (j : ℝ) := by nlinarith [Real.pi_pos]
        have hj1 : j < 1 := by exact_mod_cast hjlt
        have hj2 : -1 < j := by exact_mod_cast hjgt
        omega
      rw [hj0, Int.cast_zero, zero_mul] at hjR
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    -- Step 2: Induction `arg(u(x0 + k * h)) = arg(u x0) + k * arg(u h)` for all `k ≤ n`
    have hind : ∀ k : ℕ, k ≤ n → Complex.arg (u (x0 + (k : ℝ) * h)) =
        Complex.arg (u x0) + (k : ℝ) * Complex.arg (u h) := fun k hk => by
      induction k with
      | zero => simp
      | succ m ih =>
        have hm_le : m ≤ n := Nat.le_of_succ_le hk
        have hprev := ih hm_le
        have h_m := harg_half (x0 + (m : ℝ) * h) (hmem m hm_le)
        have h_s := harg_half (x0 + ((m + 1 : ℕ) : ℝ) * h) (hmem (m + 1) hk)
        have hprod : Complex.exp (((Complex.arg (u (x0 + (m : ℝ) * h)) + Complex.arg (u h) -
            Complex.arg (u (x0 + ((m + 1 : ℕ) : ℝ) * h)) : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [show (((Complex.arg (u (x0 + (m : ℝ) * h)) + Complex.arg (u h) -
              Complex.arg (u (x0 + ((m + 1 : ℕ) : ℝ) * h)) : ℝ) : ℂ) * Complex.I) =
            (Complex.arg (u (x0 + (m : ℝ) * h)) : ℂ) * Complex.I + (Complex.arg (u h) : ℂ) * Complex.I -
            (Complex.arg (u (x0 + ((m + 1 : ℕ) : ℝ) * h)) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_sub, Complex.exp_add, ← hu_exp, ← hu_exp, ← hu_exp, ← hu.2]
          have heq : x0 + (m : ℝ) * h + h = x0 + ((m + 1 : ℕ) : ℝ) * h := by push_cast; ring
          rw [heq]; exact div_self (character_ne_zero hu _)
        obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp hprod
        have hjR : Complex.arg (u (x0 + (m : ℝ) * h)) + Complex.arg (u h) -
            Complex.arg (u (x0 + ((m + 1 : ℕ) : ℝ) * h)) = (j : ℝ) * (2 * Real.pi) := by
          have hc := mul_right_cancel₀ Complex.I_ne_zero (by
            push_cast at hj ⊢
            linear_combination hj :
            (((Complex.arg (u (x0 + (m : ℝ) * h)) + Complex.arg (u h) -
              Complex.arg (u (x0 + ((m + 1 : ℕ) : ℝ) * h)) : ℝ) : ℂ)) * Complex.I =
            (((j : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
          exact Complex.ofReal_injective hc
        have h_lt := abs_lt.mp harg_lt_pi
        have hj0 : j = 0 := by
          have hlt1 : (j : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith
          have hgt1 : -(2 * Real.pi) < (j : ℝ) * (2 * Real.pi) := by linarith
          have hjlt : (j : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have hjgt : (-1 : ℝ) < (j : ℝ) := by nlinarith [Real.pi_pos]
          have hj1 : j < 1 := by exact_mod_cast hjlt
          have hj2 : -1 < j := by exact_mod_cast hjgt
          omega
        rw [hj0, Int.cast_zero, zero_mul] at hjR
        push_cast at hjR ⊢; linarith
    have h0 := harg_half x0 (by simpa using hmem 0 (Nat.zero_le n))
    have hn_half := harg_half (x0 + (n : ℝ) * h) (hmem n le_rfl)
    rw [hind n le_rfl] at hn_half
    have hbound : |(n : ℝ) * Complex.arg (u h)| < Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hn_pos] at hbound
    exact (lt_div_iff₀' hn_pos).mpr hbound
  -- Step 3: `|arg(u h)| → 0` implies `‖u h - 1‖ ≤ |arg(u h)| → 0`
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / ε)
  have hn_pos : 0 < n := by
    by_contra hz
    have h0 : n = 0 := by omega
    rw [h0, Nat.cast_zero] at hn
    exact not_lt.mpr (by positivity : (0 : ℝ) ≤ Real.pi / ε) hn
  refine ⟨δ / (n : ℝ), by positivity, fun h hh => ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  rw [hu.1, dist_eq_norm]
  have harg := harg_small n hn_pos h hh
  have hu_exp : u h = Complex.exp ((Complex.arg (u h) : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (u h)
    rw [hunit h, Complex.ofReal_one, one_mul] at this; exact this.symm
  have hchord : ‖Complex.exp ((Complex.arg (u h) : ℂ) * Complex.I) - 1‖ ≤ |Complex.arg (u h)| := by
    have h1 : ‖Complex.exp ((Complex.arg (u h) : ℂ) * Complex.I) - 1‖ =
        2 * |Real.sin (Complex.arg (u h) / 2)| := by
      rw [Complex.exp_ofReal_mul_I, Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add,
        Complex.one_im]
      have hid : (Real.cos (Complex.arg (u h)) - 1) * (Real.cos (Complex.arg (u h)) - 1) +
          Real.sin (Complex.arg (u h)) * Real.sin (Complex.arg (u h)) =
          (2 * |Real.sin (Complex.arg (u h) / 2)|) ^ 2 := by
        have hcos := Real.cos_two_mul' (Complex.arg (u h) / 2)
        have hsc := Real.sin_sq_add_cos_sq (Complex.arg (u h))
        have hsc2 := Real.sin_sq_add_cos_sq (Complex.arg (u h) / 2)
        rw [show 2 * (Complex.arg (u h) / 2) = Complex.arg (u h) by ring] at hcos
        rw [mul_pow, sq_abs]; nlinarith
      rw [hid, Real.sqrt_sq (by positivity)]
    rw [h1]
    have hsin : |Real.sin (Complex.arg (u h) / 2)| ≤ |Complex.arg (u h) / 2| := by
      simpa [Real.sin_zero] using Real.abs_sin_sub_sin_le (Complex.arg (u h) / 2) 0
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hsin
    linarith
  have hpi_lt : Real.pi / (n : ℝ) < ε := by
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    rw [div_lt_iff₀ hnR]
    have := (div_lt_iff₀ hε).mp hn
    linarith
  rw [hu_exp]; linarith

/-- **Sector / half-plane regularity on a nonempty open interval:**
If `Cancels f`, `f 0 ≠ 0`, and `Re(f x / f 0) ≥ c₀ > 0` on a nonempty open interval `(c, d)`,
then `f` is continuous and `f(x) = f(0) * exp(z * x)` (and `f(0) * exp(i θ x)` under unit modulus). -/
theorem cancels_re_ge_pos_Ioo_exp {f : ℝ → ℂ} (h : Cancels f) (hf0 : f 0 ≠ 0)
    {c d c0 : ℝ} (hcd : c < d) (hc0 : 0 < c0)
    (hre : ∀ x ∈ Ioo c d, c0 ≤ (f x / f 0).re) :
    Continuous f ∧ ∃ z : ℂ, ∀ x : ℝ, f x = f 0 * Complex.exp (z * (x : ℂ)) := by
  rcases (real_classification f).mp h with rfl | ⟨k0, χ, hk0, hχ, hf⟩
  · exact absurd rfl hf0
  have h0 : f 0 = k0 := by rw [hf, hχ.1, mul_one]
  have hχ_re : ∀ x ∈ Ioo c d, c0 ≤ (χ x).re := fun x hx => by
    have := hre x hx; rw [hf x, h0, mul_div_cancel_left₀ _ hk0] at this; exact this
  -- Lower bound `c0 ≤ ‖χ x‖` gives upper bound `-log ‖χ x‖ ≤ -log c0`, forcing `‖χ x‖ = exp(α x)`
  let a : ℝ → ℝ := fun x => -Real.log ‖χ x‖
  have hadd : ∀ x y : ℝ, a (x + y) = a x + a y := fun x y => by
    dsimp only [a]
    rw [hχ.2, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (character_ne_zero hχ x))
      (norm_ne_zero_iff.mpr (character_ne_zero hχ y))]; ring
  have habdd : ∀ x ∈ Ioo c d, a x ≤ -Real.log c0 := fun x hx => by
    dsimp only [a]
    have hle : c0 ≤ ‖χ x‖ := (hχ_re x hx).trans (Complex.re_le_norm (χ x))
    linarith [Real.log_le_log hc0 hle]
  obtain ⟨ha_cont, _⟩ := additive_bounded_above_on_Ioo_linear hadd hcd habdd
  have hnorm_cont : Continuous (fun x => ‖χ x‖) := by
    have heq : (fun x => ‖χ x‖) = fun x => Real.exp (-a x) := funext fun x => by
      dsimp only [a]; rw [neg_neg, Real.exp_log (norm_pos_iff.mpr (character_ne_zero hχ x))]
    rw [heq]; exact Real.continuous_exp.comp ha_cont.neg
  -- Unit part `u(x) = χ(x) / ‖χ(x)‖` stays in `{Re > 0}` on `(c, d)` ⇒ continuous at 0
  let u : ℝ → ℂ := fun x => χ x / (‖χ x‖ : ℂ)
  have hu_char : Character u := by
    refine ⟨by simp [u, hχ.1], fun x y => ?_⟩
    simp only [u, hχ.2, norm_mul, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (character_ne_zero hχ x)),
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (character_ne_zero hχ y))]
  have hu_unit : ∀ x : ℝ, ‖u x‖ = 1 := fun x => by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr (character_ne_zero hχ x)),
      div_self (norm_ne_zero_iff.mpr (character_ne_zero hχ x))]
  have hu_re : ∀ x ∈ Ioo c d, 0 < (u x).re := fun x hx => by
    dsimp only [u]
    rw [Complex.div_ofReal_re]
    exact div_pos (lt_of_lt_of_le hc0 (hχ_re x hx)) (norm_pos_iff.mpr (character_ne_zero hχ x))
  have hu_cont0 : ContinuousAt u 0 :=
    unit_character_re_pos_on_Ioo_continuousAt_zero hu_char hu_unit hcd hu_re
  have hχ_cont0 : ContinuousAt χ 0 := by
    have heq : χ = fun x => ((‖χ x‖ : ℝ) : ℂ) * u x := funext fun x => by
      dsimp only [u]
      exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (character_ne_zero hχ x)))).symm
    rw [heq]
    exact (Complex.continuous_ofReal.continuousAt.comp hnorm_cont.continuousAt).mul hu_cont0
  obtain ⟨hχ_cont, z, hz⟩ := continuous_character_eq_exp hχ hχ_cont0
  refine ⟨?_, z, fun x => by rw [h0, hf x, hz x]⟩
  rw [show f = fun x => k0 * χ x from funext hf]
  exact continuous_const.mul hχ_cont

/-- **Positive-measure ball regularity (via Steinhaus):**
If `Cancels f`, `f 0 ≠ 0`, and `‖f x / f 0 - 1‖ ≤ c < 1 / 3` on a Lebesgue measurable set `E`
of positive measure, then `f` is continuous and `f(x) = f(0) * exp(z * x)`. -/
theorem cancels_ball_exp_of_nullMeasurableSet {f : ℝ → ℂ} (h : Cancels f) (hf0 : f 0 ≠ 0)
    {E : Set ℝ} (hE : NullMeasurableSet E volume) (hEpos : 0 < volume E)
    {c : ℝ} (hc_lt : c < 1 / 3) (hball : ∀ x ∈ E, ‖f x / f 0 - 1‖ ≤ c) :
    Continuous f ∧ ∃ z : ℂ, ∀ x : ℝ, f x = f 0 * Complex.exp (z * (x : ℂ)) := by
  have hnhds : E - E ∈ 𝓝 (0 : ℝ) :=
    sub_mem_nhds_zero_of_nullMeasurableSet hE hEpos
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
  rcases (real_classification f).mp h with rfl | ⟨k0, χ, hk0, hχ, hf⟩
  · exact absurd rfl hf0
  have h0 : f 0 = k0 := by rw [hf, hχ.1, mul_one]
  have hχ_ball : ∀ x ∈ E, ‖χ x - 1‖ ≤ c := fun x hx => by
    have := hball x hx; rwa [hf x, h0, mul_div_cancel_left₀ _ hk0] at this
  have hc_nn : 0 ≤ c := by
    have hne : E.Nonempty := by
      by_contra hmt; rw [Set.not_nonempty_iff_eq_empty] at hmt; simp [hmt] at hEpos
    obtain ⟨x, hx⟩ := hne
    exact (norm_nonneg _).trans (hχ_ball x hx)
  set c0 : ℝ := 1 - 2 * c / (1 - c)
  have hc0_pos : 0 < c0 := by
    dsimp only [c0]
    have h1 : 0 < 1 - c := by linarith
    rw [sub_pos, div_lt_one h1]; linarith
  refine cancels_re_ge_pos_Ioo_exp h hf0 (c := -δ) (d := δ) (c0 := c0) (by linarith) hc0_pos fun d hd => ?_
  have hd_ball : d ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hd
  obtain ⟨x, hxE, y, hyE, rfl⟩ := Set.mem_sub.mp (hsub hd_ball)
  rw [hf, h0, mul_div_cancel_left₀ _ hk0, character_sub hχ]
  have hy_ge : 1 - c ≤ ‖χ y‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (χ y)
    rw [norm_one, norm_sub_rev] at htri; linarith [hχ_ball y hyE]
  have hxy_le : ‖χ x - χ y‖ ≤ 2 * c := by
    calc ‖χ x - χ y‖ = ‖(χ x - 1) - (χ y - 1)‖ := by ring_nf
      _ ≤ ‖χ x - 1‖ + ‖χ y - 1‖ := norm_sub_le _ _
      _ ≤ c + c := add_le_add (hχ_ball x hxE) (hχ_ball y hyE)
      _ = 2 * c := by ring
  have hdiff : ‖χ x / χ y - 1‖ ≤ 2 * c / (1 - c) := by
    rw [show χ x / χ y - 1 = (χ x - χ y) / χ y by field_simp [character_ne_zero hχ y], norm_div]
    exact div_le_div₀ (by positivity) hxy_le (by linarith) hy_ge
  have hre_sub : |(χ x / χ y - 1).re| ≤ 2 * c / (1 - c) :=
    (Complex.abs_re_le_norm _).trans hdiff
  rw [Complex.sub_re, Complex.one_re] at hre_sub
  linarith [(abs_le.mp hre_sub).1]

/-- Borel-set specialization of `cancels_ball_exp_of_nullMeasurableSet`. -/
theorem cancels_pos_measure_ball_exp {f : ℝ → ℂ} (h : Cancels f) (hf0 : f 0 ≠ 0)
    {E : Set ℝ} (hE : MeasurableSet E) (hEpos : 0 < volume E)
    {c : ℝ} (hc_lt : c < 1 / 3) (hball : ∀ x ∈ E, ‖f x / f 0 - 1‖ ≤ c) :
    Continuous f ∧ ∃ z : ℂ, ∀ x : ℝ, f x = f 0 * Complex.exp (z * (x : ℂ)) :=
  cancels_ball_exp_of_nullMeasurableSet h hf0 hE.nullMeasurableSet hEpos hc_lt hball

/-! ## Section 3: Explicit Coupled `ℓ¹(ℤ)` Infinite-Support Distinct-Exterior Witness -/

/-- Two-sided geometric sequence `n ↦ q^{|n|}` on `ℤ`. -/
def geomTwoSided (q : ℝ) (n : ℤ) : ℂ := ((q ^ n.natAbs : ℝ) : ℂ)

lemma geomTwoSided_positive {q : ℝ} (hq : 0 ≤ q) : Positive (geomTwoSided q) := fun n =>
  ⟨⟨q ^ n.natAbs, pow_nonneg hq _⟩, rfl⟩

lemma geomTwoSided_ne_zero {q : ℝ} (hq : 0 < q) (n : ℤ) : geomTwoSided q n ≠ 0 := by
  unfold geomTwoSided; exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hq.ne')

lemma geomTwoSided_summable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun n : ℤ => ‖geomTwoSided q n‖ := by
  let g : ℤ → ℝ := fun n => ‖geomTwoSided q n‖
  have h1 : Summable fun n : ℕ => g (n : ℤ) :=
    (summable_geometric_of_lt_one hq0 hq1).congr fun n => by
      dsimp only [g, geomTwoSided]
      rw [Complex.norm_real, Real.norm_eq_abs, Int.natAbs_natCast, abs_of_nonneg (pow_nonneg hq0 n)]
  have h2 : Summable fun n : ℕ => g (-(n + 1 : ℕ)) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left q).congr fun n => by
      dsimp only [g, geomTwoSided]
      have habs : (-(n + 1 : ℕ) : ℤ).natAbs = n + 1 := by omega
      rw [Complex.norm_real, Real.norm_eq_abs, habs, abs_of_nonneg (pow_nonneg hq0 _), pow_succ']
  exact (HasSum.of_nat_of_neg_add_one h1.hasSum h2.hasSum).summable

/-- Exact Poisson-kernel closed form for `∑' n : ℤ, r^n * q^{|n|}` at every unit `‖r‖ = 1`, `0 < q < 1`. -/
lemma geomTwoSided_tsum_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℂ} (hr : ‖r‖ = 1) :
    (∑' n : ℤ, r ^ n * geomTwoSided q n) =
      ((1 - q ^ 2 : ℝ) : ℂ) / ((1 - (q : ℂ) * r) * (1 - (q : ℂ) * r⁻¹)) := by
  have hr_ne : r ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnorm_qr : ‖(q : ℂ) * r‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, hr, mul_one]; exact hq1
  have hnorm_qri : ‖(q : ℂ) * r⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, hr, inv_one, mul_one]
    exact hq1
  let g : ℤ → ℂ := fun n => r ^ n * geomTwoSided q n
  have hpos : HasSum (fun n : ℕ => g (n : ℤ)) ((1 - (q : ℂ) * r)⁻¹) := by
    have h := hasSum_geometric_of_norm_lt_one hnorm_qr
    refine h.congr_fun fun n => ?_
    dsimp only [g, geomTwoSided]
    rw [zpow_natCast, Int.natAbs_natCast, Complex.ofReal_pow, mul_pow, mul_comm]
  have hneg : HasSum (fun n : ℕ => g (-(n + 1 : ℕ)))
      ((q : ℂ) * r⁻¹ * (1 - (q : ℂ) * r⁻¹)⁻¹) := by
    have h := (hasSum_geometric_of_norm_lt_one hnorm_qri).mul_left ((q : ℂ) * r⁻¹)
    refine h.congr_fun fun n => ?_
    dsimp only [g, geomTwoSided]
    have habs : (-(n + 1 : ℕ) : ℤ).natAbs = n + 1 := by omega
    have hzp : r ^ (-(n + 1 : ℕ) : ℤ) = r⁻¹ * (r⁻¹) ^ n := by
      have hcast : (-(n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, zpow_neg, zpow_natCast, ← inv_pow, pow_succ']
    rw [habs, hzp, pow_succ', Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
    ring
  have htot : HasSum g ((1 - (q : ℂ) * r)⁻¹ + (q : ℂ) * r⁻¹ * (1 - (q : ℂ) * r⁻¹)⁻¹) :=
    HasSum.of_nat_of_neg_add_one hpos hneg
  change ∑' n : ℤ, g n = _
  rw [htot.tsum_eq]
  have h1 : (1 - (q : ℂ) * r) ≠ 0 := by
    intro hz
    have hq_eq : (q : ℂ) * r = 1 := by linear_combination -hz
    have hnorm := congrArg norm hq_eq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, hr, mul_one, norm_one] at hnorm
    linarith
  have h2 : (1 - (q : ℂ) * r⁻¹) ≠ 0 := by
    intro hz
    have hq_eq : (q : ℂ) * r⁻¹ = 1 := by linear_combination -hz
    have hnorm := congrArg norm hq_eq
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, hr, inv_one,
      mul_one, norm_one] at hnorm
    linarith
  rw [eq_div_iff (mul_ne_zero h1 h2), add_mul]
  have hL1 : (1 - (q : ℂ) * r)⁻¹ * ((1 - (q : ℂ) * r) * (1 - (q : ℂ) * r⁻¹)) = 1 - (q : ℂ) * r⁻¹ := by
    rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
  have hL2 : (q : ℂ) * r⁻¹ * (1 - (q : ℂ) * r⁻¹)⁻¹ * ((1 - (q : ℂ) * r) * (1 - (q : ℂ) * r⁻¹)) =
      (q : ℂ) * r⁻¹ * (1 - (q : ℂ) * r) := by
    rw [mul_comm (1 - (q : ℂ) * r) (1 - (q : ℂ) * r⁻¹), ← mul_assoc,
      mul_assoc ((q : ℂ) * r⁻¹), inv_mul_cancel₀ h2, mul_one]
  rw [hL1, hL2]
  have hr_inv : r⁻¹ * r = 1 := inv_mul_cancel₀ hr_ne
  push_cast
  linear_combination -(q : ℂ) ^ 2 * hr_inv

lemma geomTwoSided_tsum_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℂ} (hr : ‖r‖ = 1) :
    (∑' n : ℤ, r ^ n * geomTwoSided q n) ≠ 0 := by
  rw [geomTwoSided_tsum_eq hq0 hq1 hr]
  have hnum : ((1 - q ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by nlinarith)
  have h1 : (1 - (q : ℂ) * r) ≠ 0 := by
    intro hz
    have hq_eq : (q : ℂ) * r = 1 := by linear_combination -hz
    have hnorm := congrArg norm hq_eq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, hr, mul_one, norm_one] at hnorm
    linarith
  have h2 : (1 - (q : ℂ) * r⁻¹) ≠ 0 := by
    intro hz
    have hq_eq : (q : ℂ) * r⁻¹ = 1 := by linear_combination -hz
    have hnorm := congrArg norm hq_eq
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, hr, inv_one,
      mul_one, norm_one] at hnorm
    linarith
  exact div_ne_zero hnum (mul_ne_zero h1 h2)

/-- Summability of the polynomial insertion `n ↦ ‖geomTwoSided q n‖ * ‖(n : ℂ)‖` for `0 < q < 1`. -/
lemma geomTwoSided_poly_summable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n : ℤ => ‖geomTwoSided q n‖ * ‖(n : ℂ)‖ := by
  let g : ℤ → ℝ := fun n => ‖geomTwoSided q n‖ * ‖(n : ℂ)‖
  have hnat : Summable fun n : ℕ => q ^ n * (n : ℝ) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := q)
      (by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1)
    exact h1.congr fun n => by simp [mul_comm]
  have h1 : Summable fun n : ℕ => g (n : ℤ) :=
    hnat.congr fun n => by
      dsimp only [g, geomTwoSided]
      rw [Complex.norm_real, Real.norm_eq_abs, Int.natAbs_natCast, abs_of_pos (pow_pos hq0 n),
        Int.cast_natCast, Complex.norm_natCast]
  have hshift : Summable fun n : ℕ => q * (q ^ n * (n : ℝ) + q ^ n) :=
    (hnat.add (summable_geometric_of_lt_one hq0.le hq1)).mul_left q
  have h2 : Summable fun n : ℕ => g (-(n + 1 : ℕ)) :=
    hshift.congr fun n => by
      dsimp only [g, geomTwoSided]
      have habs : (-(n + 1 : ℕ) : ℤ).natAbs = n + 1 := by omega
      have hnorm_n : ‖((-(n + 1 : ℕ) : ℤ) : ℂ)‖ = (n : ℝ) + 1 := by
        have hcast : ((-(n + 1 : ℕ) : ℤ) : ℂ) = -(((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        push_cast; rfl
      rw [Complex.norm_real, Real.norm_eq_abs, habs, abs_of_pos (pow_pos hq0 _), hnorm_n, pow_succ']
      ring
  exact (HasSum.of_nat_of_neg_add_one h1.hasSum h2.hasSum).summable

/-- **Explicit coupled `ℓ¹(ℤ)` infinite-support distinct-exterior witness:**
For every scaled unit character `f(k) = c * r^k` (`c ≠ 0`, `‖r‖ = 1`), the strictly positive
full-support `ℓ¹(ℤ)` weights `a = geomTwoSided (1/2)`, `b₁ = geomTwoSided (1/2)`,
`b₂ = geomTwoSided (1/3)` satisfy `b₁ ≠ b₂`, nonzero denominators for BOTH exteriors, and exact
ratio equality for both the bounded observable `O₁ = 1_{0}` and the unbounded polynomial
observable `O₂(n) = n`. -/
theorem coupled_infinite_support_witness {c r : ℂ} (hc : c ≠ 0) (hr : ‖r‖ = 1) :
    let f : ℤ → ℂ := fun k => c * r ^ k
    let a : ℤ → ℂ := geomTwoSided (1 / 2)
    let b₁ : ℤ → ℂ := geomTwoSided (1 / 2)
    let b₂ : ℤ → ℂ := geomTwoSided (1 / 3)
    let O₁ : ℤ → ℂ := fun n => if n = 0 then 1 else 0
    let O₂ : ℤ → ℂ := fun n => (n : ℂ)
    Positive a ∧ Positive b₁ ∧ Positive b₂ ∧
    (∀ n : ℤ, a n ≠ 0) ∧ (∀ n : ℤ, b₁ n ≠ 0) ∧ (∀ n : ℤ, b₂ n ≠ 0) ∧
    b₁ ≠ b₂ ∧
    Admissible f a b₁ O₁ ∧ Admissible f a b₂ O₁ ∧
    Admissible f a b₁ O₂ ∧ Admissible f a b₂ O₂ ∧
    pair f a b₁ 1 ≠ 0 ∧ pair f a b₂ 1 ≠ 0 ∧
    pair f a b₁ O₁ / pair f a b₁ 1 = pair f a b₂ O₁ / pair f a b₂ 1 ∧
    pair f a b₁ O₂ / pair f a b₁ 1 = pair f a b₂ O₂ / pair f a b₂ 1 := by
  intro f a b₁ b₂ O₁ O₂
  have hpos_a : Positive a := geomTwoSided_positive (by norm_num)
  have hpos_b1 : Positive b₁ := geomTwoSided_positive (by norm_num)
  have hpos_b2 : Positive b₂ := geomTwoSided_positive (by norm_num)
  have hne_a : ∀ n : ℤ, a n ≠ 0 := geomTwoSided_ne_zero (by norm_num)
  have hne_b1 : ∀ n : ℤ, b₁ n ≠ 0 := geomTwoSided_ne_zero (by norm_num)
  have hne_b2 : ∀ n : ℤ, b₂ n ≠ 0 := geomTwoSided_ne_zero (by norm_num)
  have hb_ne : b₁ ≠ b₂ := by
    intro heq
    have h1 := congrFun heq 1
    simp only [b₁, b₂, geomTwoSided] at h1
    have hR := Complex.ofReal_injective h1
    norm_num at hR
  have ha_sum : Summable fun n => ‖a n‖ := geomTwoSided_summable (by norm_num) (by norm_num)
  have hb1_sum : Summable fun n => ‖b₁ n‖ := geomTwoSided_summable (by norm_num) (by norm_num)
  have hb2_sum : Summable fun n => ‖b₂ n‖ := geomTwoSided_summable (by norm_num) (by norm_num)
  have hO1_sum : Summable fun n => ‖a n‖ * ‖O₁ n‖ := by
    refine ha_sum.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    dsimp only [O₁]; split_ifs <;> simp
  have hO2_sum : Summable fun n => ‖a n‖ * ‖O₂ n‖ :=
    geomTwoSided_poly_summable (by norm_num) (by norm_num)
  have hadm1_1 : Admissible f a b₁ O₁ := unit_admissible c r hr ha_sum hb1_sum hO1_sum
  have hadm2_1 : Admissible f a b₂ O₁ := unit_admissible c r hr ha_sum hb2_sum hO1_sum
  have hadm1_2 : Admissible f a b₁ O₂ := unit_admissible c r hr ha_sum hb1_sum hO2_sum
  have hadm2_2 : Admissible f a b₂ O₂ := unit_admissible c r hr ha_sum hb2_sum hO2_sum
  have hr_ne : r ≠ 0 := norm_pos_iff.mp (by linarith)
  have hf_eq : ∀ k : ℤ, f k = f 0 * r ^ k := fun k => by simp [f]
  have hden_ne : ∀ (q : ℝ), 0 < q → q < 1 → pair f a (geomTwoSided q) 1 ≠ 0 := fun q hq0 hq1 => by
    have hbq : Tests.Admissible f (geomTwoSided q) :=
      Tests.admissible_unit c r hr (geomTwoSided_summable hq0.le hq1)
    rw [pair_factor hr_ne hf_eq hbq]
    have hrow0 : Tests.row f (geomTwoSided q) 0 = c * ∑' m : ℤ, r ^ m * geomTwoSided q m := by
      unfold Tests.row
      rw [← tsum_mul_left]
      exact tsum_congr fun m => by simp [f, mul_assoc]
    have hrow_ne : Tests.row f (geomTwoSided q) 0 ≠ 0 := by
      rw [hrow0]; exact mul_ne_zero hc (geomTwoSided_tsum_ne_zero hq0 hq1 hr)
    have ha_ne : (∑' n : ℤ, r ^ n * a n * (1 : ℤ → ℂ) n) ≠ 0 := by
      have : (∑' n : ℤ, r ^ n * a n * (1 : ℤ → ℂ) n) = ∑' n : ℤ, r ^ n * geomTwoSided (1 / 2) n :=
        tsum_congr fun n => by simp [a]
      rw [this]
      exact geomTwoSided_tsum_ne_zero (by norm_num) (by norm_num) hr
    exact mul_ne_zero hrow_ne ha_ne
  have hd1 : pair f a b₁ 1 ≠ 0 := hden_ne (1 / 2) (by norm_num) (by norm_num)
  have hd2 : pair f a b₂ 1 ≠ 0 := hden_ne (1 / 3) (by norm_num) (by norm_num)
  have hcoupled : Coupled f := (coupled_iff f).mpr (Or.inr ⟨c, r, hc, hr_ne, fun _ => rfl⟩)
  exact ⟨hpos_a, hpos_b1, hpos_b2, hne_a, hne_b1, hne_b2, hb_ne,
    hadm1_1, hadm2_1, hadm1_2, hadm2_2, hd1, hd2,
    hcoupled a b₁ b₂ O₁ hpos_a hpos_b1 hpos_b2 hadm1_1 hadm2_1 hd1 hd2,
    hcoupled a b₁ b₂ O₂ hpos_a hpos_b1 hpos_b2 hadm1_2 hadm2_2 hd1 hd2⟩

/-! ## Section 4: Provenance Records -/

def t001_80_measurable_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.ClusterCancellation.Regularity.cancels_unit_measurable_phase"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 613
  }
  assumptions := ["Ai:2024cnp#ASSUMP-05"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

def f001_80_aemeasurable_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.ClusterCancellation.Regularity.cancels_unit_aemeasurable_phase"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 613
  }
  assumptions := ["Ai:2024cnp#ASSUMP-05"]
  validityLimits := []
  signedBy := {
    github := "arossia94"
    model := "gpt-6.2-astra"
    reasoningEffort := .ultra
  }

def t001_80_coupled_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.ClusterCancellation.Regularity.coupled_infinite_support_witness"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 613
  }
  assumptions := ["Ai:2024cnp#ASSUMP-05"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .high
  }

end

end LeanHEP.Topics.StrongCP.ClusterCancellation.Regularity
