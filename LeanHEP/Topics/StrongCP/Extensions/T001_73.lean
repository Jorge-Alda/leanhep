/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_64
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Cancellation for real charges and summable tests (T001-73)

Ai:2024cnp, `cpconservation.tex`, lines 606–613, EQ-10 and ASSUMP-05.

At the boundary of the two subvolumes the winding numbers need not be
integers, although the source regards integer windings as an adequate
approximation only for a sufficiently dilute instanton gas. The real-charge
model below is an unconditional algebraic extension, not a derivation of
that physical regime. We therefore ask what follows from independence of
the exterior weight when the charges take values in ℝ. Positive finite tests
determine a character up to an overall factor. For unit weights continuity
at the origin is necessary and sufficient for the usual phase. We give an
example showing why the regularity condition matters.

On ℤ we allow both weights to have infinite support. We compare only
absolutely convergent expressions with nonzero denominators. In
particular, we do not require a fixed exponential to be integrable against
every ℓ¹ sequence. Throughout, the tests are algebraic. Deriving cluster
decomposition for continuum fields (ASSUMP-04) is a separate question.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.ClusterCancellation.Charges

open scoped NNReal
noncomputable section

/-- Setting the observable to one gives the denominator. The two finite
sets may contain arbitrary real charges, including zero and negative ones. -/
def moment (f : ℝ → ℂ) (S : Finset ℝ) (a : ℝ → ℝ≥0)
    (T : Finset ℝ) (b : ℝ → ℝ≥0) (O : ℝ → ℂ) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ T, f (x + y) * (a x : ℝ) * (b y : ℝ) * O x

def Cancels (f : ℝ → ℂ) : Prop :=
  ∀ (S : Finset ℝ) (a : ℝ → ℝ≥0) (T U : Finset ℝ) (b d : ℝ → ℝ≥0) (O : ℝ → ℂ),
    moment f S a T b 1 ≠ 0 → moment f S a U d 1 ≠ 0 →
    moment f S a T b O / moment f S a T b 1 =
    moment f S a U d O / moment f S a U d 1

def Character (χ : ℝ → ℂ) : Prop :=
  χ 0 = 1 ∧ ∀ x y, χ (x + y) = χ x * χ y

/-- A natural weight can avoid the two possible zeros simultaneously. -/
theorem minor {f : ℝ → ℂ} (h : Cancels f) (x y : ℝ) :
    f 0 * f (x + y) = f x * f y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases h₁ : f 0 ≠ 0 ∨ f x ≠ 0
  · by_cases h₂ : f y ≠ 0 ∨ f (x + y) ≠ 0
    · obtain ⟨k, hk⟩ := exists_nat_gt (max ‖-f x / f 0‖ ‖-f (x + y) / f y‖)
      obtain ⟨hp, hq⟩ := max_lt_iff.mp hk
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ((norm_nonneg _).trans_lt hp))
      have hd := Tests.avoid h₁ hp
      have he := Tests.avoid h₂ hq
      have e := h {0, x} (fun t => if t = 0 then k else 1) {0} {y} 1 1
        (fun t => if t = 0 then 1 else 0)
      simp [moment, hx, Ne.symm hx, mul_comm _ (k : ℂ)] at e
      have eq := (div_eq_div_iff hd he).mp (e hd he)
      apply mul_left_cancel₀ hk0
      linear_combination eq
    · push Not at h₂
      rw [h₂.1, h₂.2, mul_zero, mul_zero]
  · push Not at h₁
    rw [h₁.1, h₁.2, zero_mul, zero_mul]

theorem factor {f χ : ℝ → ℂ} {c : ℂ} (hχ : Character χ)
    (hf : ∀ x, f x = c * χ x) (S : Finset ℝ) (a : ℝ → ℝ≥0)
    (T : Finset ℝ) (b : ℝ → ℝ≥0) (O : ℝ → ℂ) :
    moment f S a T b O =
      (∑ x ∈ S, c * χ x * (a x : ℝ) * O x) * ∑ y ∈ T, χ y * (b y : ℝ) := by
  unfold moment
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hf, hχ.2]
  ring

theorem real_classification (f : ℝ → ℂ) :
    Cancels f ↔ f = 0 ∨ ∃ (c : ℂ) (χ : ℝ → ℂ), c ≠ 0 ∧ Character χ ∧ ∀ x, f x = c * χ x := by
  constructor
  · intro h
    by_cases h₀ : f 0 = 0
    · left
      funext x
      have e := minor h x x
      rw [h₀, zero_mul] at e
      exact (mul_eq_zero.mp e.symm).elim id id
    right
    refine ⟨f 0, fun x => f x / f 0, h₀, ⟨div_self h₀, ?_⟩, fun x => (mul_div_cancel₀ _ h₀).symm⟩
    intro x y
    dsimp
    field_simp
    linear_combination minor h x y
  · rintro (rfl | ⟨c, χ, _, hχ, hf⟩) S a T U b d O h₁ h₂
    · simp [moment] at h₁
    rw [factor hχ hf] at h₁ h₂
    simp only [factor hχ hf, mul_div_mul_right _ _ (right_ne_zero_of_mul h₁),
      mul_div_mul_right _ _ (right_ne_zero_of_mul h₂)]


/-- Translating the argument transports continuity at zero to every point. -/
theorem continuous_character {χ : ℝ → ℂ} (h : Character χ) (hc : ContinuousAt χ 0) :
    Continuous χ := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ht : ContinuousAt (fun y : ℝ => y - x) x := by fun_prop
  have he : χ = fun y => χ (y - x) * χ x := by
    funext y
    rw [← h.2, sub_add_cancel]
  exact he.symm ▸ (show ContinuousAt (fun y => χ (y - x) * χ x) x from
    (hc.comp_of_eq ht (sub_self x)).mul continuousAt_const)

/-- Lift the phase through the covering ℝ → S¹, choosing the lift zero at
the origin. Uniqueness makes the lift additive, hence real linear. -/
theorem phase {χ : ℝ → ℂ} (h : Character χ) (hu : ∀ x, ‖χ x‖ = 1)
    (hc : ContinuousAt χ 0) :
    ∃ θ : ℝ, ∀ x : ℝ, χ x = Complex.exp (↑(θ * x) * Complex.I) := by
  let g : C(ℝ, Circle) := ⟨fun x => ⟨χ x, mem_sphere_zero_iff_norm.mpr (hu x)⟩,
    (continuous_character h hc).subtype_mk _⟩
  have g0 : Circle.exp 0 = g 0 := by
    apply Subtype.ext
    change (Circle.exp 0 : ℂ) = χ 0
    simp [h.1]
  obtain ⟨u, ⟨hu0, he⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 0 g0
  have hex (x : ℝ) : Circle.exp (u x) = g x := congrFun he x
  have hadd (x y : ℝ) : u (x + y) = u x + u y := by
    have H : (fun t => u (x + t)) = (fun t => u x + u t) := by
      apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0
      · simp [hu0]
      · funext t
        simp only [Function.comp_apply, Circle.exp_add, hex]
        exact Subtype.ext (h.2 x t)
    exact congrFun H y
  let A : ℝ →+ ℝ := ⟨⟨u, hu0⟩, hadd⟩
  refine ⟨u 1, fun x => ?_⟩
  have hx : u x = u 1 * x := by
    simpa [smul_eq_mul, A, mul_comm] using map_real_smul A u.continuous x 1
  rw [← hx]
  exact congrArg (fun z : Circle => (z : ℂ)) (hex x).symm

/-- Within the class of unit-modulus weights satisfying `Cancels`, continuity
at the origin is necessary and sufficient for this exponential form. We retain
the overall phase. Measurability-based regularity criteria are not formalized
in this module. -/
theorem unit_iff {f : ℝ → ℂ} (h : Cancels f) (hu : ∀ x, ‖f x‖ = 1) :
    ContinuousAt f 0 ↔
      ∃ θ : ℝ, ∀ x : ℝ, f x = f 0 * Complex.exp (↑(θ * x) * Complex.I) := by
  constructor
  · intro hc
    rcases (real_classification f).mp h with rfl | ⟨c, χ, hc0, hχ, hf⟩
    · have := hu 0; simp at this
    have h0 : f 0 = c := by rw [hf, hχ.1, mul_one]
    have hn : ‖c‖ = 1 := h0 ▸ hu 0
    have hχu (x) : ‖χ x‖ = 1 := by simpa [hf, norm_mul, hn] using hu x
    have he : χ = fun x => f x / c := by
      funext x
      rw [hf, mul_div_cancel_left₀ _ hc0]
    have hχc : ContinuousAt χ 0 := by rw [he]; exact hc.div_const c
    obtain ⟨θ, hθ⟩ := phase hχ hχu hχc
    exact ⟨θ, fun x => by rw [h0, hf x, hθ]⟩
  · rintro ⟨θ, hθ⟩
    rw [funext hθ]
    fun_prop

/-- A rational-linear extension takes the value π at √2 and vanishes on ℚ.
Its phase is one on a dense set, but equals minus one at √2. -/
theorem discontinuous_example :
    ∃ f : ℝ → ℂ, Character f ∧ Cancels f ∧ (∀ x, ‖f x‖ = 1) ∧ ¬ ContinuousAt f 0 ∧
      ¬ ∃ c z : ℂ, ∀ x : ℝ, f x = c * Complex.exp (z * x) := by
  let p := Submodule.span ℚ ({(1 : ℝ)} : Set ℝ)
  have hout : Real.sqrt 2 ∉ p := by
    intro hm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hm
    exact irrational_sqrt_two.ne_rat r (by simpa using hr.symm)
  obtain ⟨A, hA, hs⟩ := LinearMap.exists_extend_of_notMem (0 : p →ₗ[ℚ] ℝ) hout Real.pi
  let f : ℝ → ℂ := fun x => Complex.exp (↑(A x) * Complex.I)
  have hf : Character f := by
    refine ⟨by simp [f], fun x y => ?_⟩
    simp [f, add_mul, Complex.exp_add]
  have hq (r : ℚ) : f r = 1 := by
    have hr : (r : ℝ) ∈ p := Submodule.mem_span_singleton.mpr ⟨r, by simp⟩
    have he : A r = 0 := DFunLike.congr_fun hA (⟨r, hr⟩ : p)
    simp [f, he]
  have hn : ¬ ContinuousAt f 0 := by
    intro h
    have H : f = fun _ => 1 := Rat.isDenseEmbedding_coe_real.dense.equalizer
      (continuous_character hf h) continuous_const (funext hq)
    have hbad := congrFun H (Real.sqrt 2)
    norm_num [f, hs, Complex.exp_pi_mul_I] at hbad
  refine ⟨f, hf, (real_classification f).mpr (.inr ⟨1, f, one_ne_zero, hf, by simp⟩),
    fun x => by simp [f, Complex.norm_exp], hn, ?_⟩
  rintro ⟨c, z, he⟩
  exact hn (by rw [funext he]; fun_prop)


/-! ## Coupled nonnegative ℓ¹ tests on ℤ -/

/-- Complex notation for a nonnegative real sequence. -/
def Positive (a : ℤ → ℂ) : Prop := ∀ n, ∃ t : ℝ≥0, a n = ((t : ℝ) : ℂ)

/-- Absolute convergence is required before taking ratios. The last two
conditions sum the absolute values over both indices, also with the insertion. -/
def Admissible (f a b O : ℤ → ℂ) : Prop :=
  (Summable fun n => ‖a n‖) ∧ Tests.Admissible f b ∧
  (Summable fun n => (∑' m, ‖f (n + m) * b m‖) * ‖a n‖) ∧
  (Summable fun n => (∑' m, ‖f (n + m) * b m‖) * ‖a n‖ * ‖O n‖)

def pair (f a b O : ℤ → ℂ) := ∑' n, Tests.row f b n * a n * O n

def Coupled (f : ℤ → ℂ) : Prop :=
  ∀ (a b d O : ℤ → ℂ), Positive a → Positive b → Positive d →
    Admissible f a b O → Admissible f a d O →
    pair f a b 1 ≠ 0 → pair f a d 1 ≠ 0 →
    pair f a b O / pair f a b 1 = pair f a d O / pair f a d 1

lemma finite_admissible (f : ℤ → ℂ) (a b : ℤ →₀ ℂ) (O : ℤ → ℂ) :
    Admissible f a b O := by
  refine ⟨?_, ⟨?_, fun n => ?_⟩, ?_, ?_⟩
  · exact summable_of_ne_finset_zero (s := a.support) fun n hn => by
      simp [Finsupp.notMem_support_iff.mp hn]
  · exact summable_of_ne_finset_zero (s := b.support) fun m hm => by
      simp [Finsupp.notMem_support_iff.mp hm]
  · exact summable_of_ne_finset_zero (s := b.support) fun m hm => by
      simp [Finsupp.notMem_support_iff.mp hm]
  · exact summable_of_ne_finset_zero (s := a.support) fun n hn => by
      simp [Finsupp.notMem_support_iff.mp hn]
  · exact summable_of_ne_finset_zero (s := a.support) fun n hn => by
      simp [Finsupp.notMem_support_iff.mp hn]

lemma finite_pair (f : ℤ → ℂ) (a b : ℤ →₀ ℂ) (O : ℤ → ℂ) :
    pair f a b O = clusterNum f a b O ∧ pair f a b 1 = clusterDen f a b := by
  rw [← (Tests.finite_bridge f a b O).1, ← (Tests.finite_bridge f a b O).2]
  simp only [pair, Tests.num, Tests.den, Pi.one_apply, mul_one, Finsupp.sum]
  constructor <;> apply tsum_eq_sum <;> intro n hn <;>
    simp [Finsupp.notMem_support_iff.mp hn]

theorem coupled_positive {f : ℤ → ℂ} (h : Coupled f) : Tests.PositiveTests f := by
  intro a b d O
  have hp (v : ℤ →₀ ℝ≥0) : Positive (Tests.embed v) := fun n => ⟨v n, rfl⟩
  have H := h _ _ _ O (hp a) (hp b) (hp d) (finite_admissible ..) (finite_admissible ..)
  obtain ⟨nb, db⟩ := finite_pair f (Tests.embed a) (Tests.embed b) O
  obtain ⟨nd, dd⟩ := finite_pair f (Tests.embed a) (Tests.embed d) O
  rwa [nb, db, nd, dd] at H

/-- This standalone factorization uses Lean's totalized `tsum` when the outer
family is not summable. Its use in `coupled_iff` is under `Admissible`, which
supplies the absolute-summability majorants for the compared pairs. -/
lemma pair_factor {f b : ℤ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hf : ∀ k, f k = f 0 * r ^ k) (hb : Tests.Admissible f b) (a O : ℤ → ℂ) :
    pair f a b O = Tests.row f b 0 * ∑' n, r ^ n * a n * O n := by
  rw [pair, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have he : Tests.row f b n = Tests.row f b 0 * r ^ n := (Tests.row_sum hr hf hb n).tsum_eq
  rw [he]
  ring

/-- Admissibility is a restriction on each tested pair. All finite tests
survive, and the same factor cancels for every admissible infinite pair. -/
theorem coupled_iff (f : ℤ → ℂ) : Coupled f ↔ Tests.Form f := by
  refine ⟨fun h => (Tests.positive_iff f).mp (coupled_positive h), ?_⟩
  rintro (rfl | ⟨c, r, _, hr, hf⟩) a b d O _ _ _ hb hd h₁ h₂
  · simp [pair, Tests.row] at h₁
  have h (k : ℤ) : f k = f 0 * r ^ k := by rw [hf k, hf 0, zpow_zero, mul_one]
  rw [pair_factor hr h hb.2.1] at h₁
  rw [pair_factor hr h hd.2.1] at h₂
  rw [pair_factor hr h hb.2.1, pair_factor hr h hb.2.1, pair_factor hr h hd.2.1,
    pair_factor hr h hd.2.1, mul_div_mul_left _ _ (left_ne_zero_of_mul h₁),
    mul_div_mul_left _ _ (left_ne_zero_of_mul h₂)]

/-- Unit ratios admit arbitrary ℓ¹ inputs when the insertion is integrable
against the local weight. Neither input need have finite support. -/
theorem unit_admissible (c r : ℂ) (hr : ‖r‖ = 1) {a b O : ℤ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖)
    (hO : Summable fun n => ‖a n‖ * ‖O n‖) :
    Admissible (fun n => c * r ^ n) a b O := by
  refine ⟨ha, Tests.admissible_unit c r hr hb, ?_, ?_⟩
  · simp only [norm_mul, norm_zpow, hr, one_zpow, mul_one]
    exact ha.mul_left _
  · simp only [norm_mul, norm_zpow, hr, one_zpow, mul_assoc]
    exact hO.mul_left _

def provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-10"
  leanDecl := "LeanHEP.Topics.StrongCP.ClusterCancellation.Charges.unit_iff"
  kind := .extension
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 606, lineEnd := 613,
              latexLabel := some "eq:ftheta" }
  -- `Cancels` is the explicit algebraic hypothesis; continuum cluster
  -- decomposition itself remains outside this module's scope.
  assumptions := ["Ai:2024cnp#ASSUMP-04", "Ai:2024cnp#ASSUMP-05"]
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.3-astra", reasoningEffort := .unknown }

end

end LeanHEP.Topics.StrongCP.ClusterCancellation.Charges
