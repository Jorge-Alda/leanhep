/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_07

/-!
# Reflection of a one-point function

At the origin, the coordinate transformation in `Fields.Scaling.improper`
fixes the insertion point. If the field changes sign, linearity forces its
one-point function to vanish there. Translation invariance gives the same
value at every point.

A decomposition supplies Euclidean covariance in each component. In
particular, reflected adjunction conjugates its one-point function. The
full Pin covariance of the scaling kernel is a separate hypothesis.
T002-07 gives a criterion for the odd one-point function to vanish in
every component. A two-point probability space illustrates the freedom
left by the one-point averaging clauses.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_18

open YM YM.Massive MeasureTheory
open scoped ENNReal

variable {F : Fields}

/-- Kernel evaluated at one insertion. -/
def onePoint (S : Fields.Kernel F) (x : E4) (v : F.W) : ℂ :=
  S 1 (points fun _ => x) (fun _ => v)

theorem singleton_conf (x : Points 1) : x ∈ conf 1 :=
  fun i j _ => Subsingleton.elim i j

theorem singleton_moment (S : Fields.Kernel F) (x : E4) (v : F.W) :
    Fields.pointMoment S [(x, v)] = onePoint S x v := by
  have hx : Fields.located [(x, v)] = points (fun _ : Fin 1 => x) := by
    apply PiLp.ext
    intro i
    fin_cases i
    rfl
  have hv : (fun i : Fin 1 => ([(x, v)].get i).2) = fun _ => v := by
    funext i
    fin_cases i
    rfl
  unfold Fields.pointMoment onePoint
  rw [hx]
  exact congrArg (fun u : Fin 1 → F.W => S 1 (points fun _ => x) u) hv

theorem onePoint_neg (S : Fields.Kernel F) (x : E4) (v : F.W) :
    onePoint S x (-v) = -onePoint S x v := by
  simpa [onePoint] using (S 1 (points fun _ => x)).map_smul_univ
    (fun _ => (-1 : ℂ)) (fun _ => v)

/-- A Euclidean one-point function is independent of the insertion point. -/
theorem onePoint_eq_origin {S : Fields.Kernel F} (hE : Fields.Euclidean S)
    (x : E4) (v : F.W) : onePoint S x v = onePoint S 0 v := by
  simpa [onePoint] using hE.translation 1 (points fun _ => (0 : E4))
    (singleton_conf _) x (fun _ => v)

/-- In a scaling kernel, a field sent to its negative has zero one-point function at the origin. -/
theorem odd_onePoint_origin {S : Fields.Kernel F} {C : Sequence} {Q : Calibration C}
    (hScale : Fields.Scaling S C Q) (s : EuPin) (v : F.W) (hv : F.action s v = -v) :
    onePoint S 0 v = 0 := by
  have h := hScale.improper s [(0, v)] (singleton_conf _)
  have heq : -onePoint S 0 v = onePoint S 0 v := by
    simpa [singleton_moment, hv, Ortho.move, M4.move, onePoint_neg] using h
  exact neg_eq_self.mp heq

/-- An odd insertion has zero one-point function throughout a Euclidean scaling kernel. -/
theorem odd_onePoint_eq_zero {S : Fields.Kernel F} {C : Sequence} {Q : Calibration C}
    (hScale : Fields.Scaling S C Q) (hE : Fields.Euclidean S) (s : EuPin)
    (v : F.W) (hv : F.action s v = -v) (x : E4) : onePoint S x v = 0 :=
  (onePoint_eq_origin hE x v).trans (odd_onePoint_origin hScale s v hv)

variable {P : Vacua F} {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}

/-- In each component, a proper rotation preserves the one-point function and
reflected adjunction conjugates it. Translation invariance lets both identities
be stated at the same arbitrary point. -/
theorem component_onePoint_symmetries (hD : P.Decomposes S T X) (p : P.X)
    (s : EuPin) (hs : s.IsRotation) (a : Axis) (x : E4) (v : F.W) :
    onePoint (P.ensemble p) x (F.action s v) = onePoint (P.ensemble p) x v ∧
    onePoint (P.ensemble p) x (F.adj a v) = star (onePoint (P.ensemble p) x v) := by
  have hE := hD.euclidean p
  have hr := hE.rotation 1 (points fun _ => x) (singleton_conf _) s hs (fun _ => v)
  have hc := hE.conjugate a [(x, v)] (singleton_conf _)
  constructor
  · change onePoint _ (Ortho.move s.coord x) (F.action s v) = onePoint _ x v at hr
    simpa only [onePoint_eq_origin hE] using hr
  · simpa only [Fields.reflect, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_cons, List.map_nil, singleton_moment, onePoint_eq_origin hE] using hc

/-- For an odd field, covariance of this one-point value under the given Pin
element is equivalent to its vanishing in the specified component. -/
theorem component_odd_covariance_iff (hD : P.Decomposes S T X) (p : P.X)
    (s : EuPin) (v : F.W) (hv : F.action s v = -v) (x : E4) :
    (onePoint (P.ensemble p) (Ortho.move s.coord x) (F.action s v) =
      onePoint (P.ensemble p) x v) ↔ onePoint (P.ensemble p) x v = 0 := by
  simp only [hv, onePoint_neg, onePoint_eq_origin (hD.euclidean p), neg_eq_self]

/-- Under a decomposition, component translation invariance suffices to extend
the ensemble zero from the origin. At a fixed point all components vanish
exactly when their second absolute moment vanishes. -/
theorem odd_onePoint_decomposition {C : Sequence} {Q : Calibration C}
    (hScale : Fields.Scaling S C Q) (hD : P.Decomposes S T X)
    (s : EuPin) (v : F.W) (hv : F.action s v = -v) (x : E4) :
    onePoint S x v = 0 ∧
    (∫ p, onePoint (P.ensemble p) x v ∂P.μ) = 0 ∧
    ((∀ p, onePoint (P.ensemble p) x v = 0) ↔
      (∫ p, ‖onePoint (P.ensemble p) x v‖ ^ 2 ∂P.μ) = 0) := by
  have hmean (y : E4) : onePoint S y v = ∫ p, onePoint (P.ensemble p) y v ∂P.μ :=
    hD.preserves 1 _ (singleton_conf _) _
  have hx : onePoint S x v = 0 := calc
    onePoint S x v = ∫ p, onePoint (P.ensemble p) x v ∂P.μ := hmean x
    _ = ∫ p, onePoint (P.ensemble p) 0 v ∂P.μ := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun p =>
        onePoint_eq_origin (hD.euclidean p) x v)
    _ = onePoint S 0 v := (hmean 0).symm
    _ = 0 := odd_onePoint_origin hScale s v hv
  refine ⟨hx, (hmean x).symm.trans hx, ?_⟩
  have h : (∀ p, onePoint (P.ensemble p) x v = onePoint S x v) ↔
      (∫ p, ‖onePoint (P.ensemble p) x v‖ ^ 2 ∂P.μ) = ‖onePoint S x v‖ ^ 2 :=
    T002_07.forall_component_eq_ensemble_iff_second_moment_eq_norm_sq hD (singleton_conf (points fun _ => x)) (fun _ => v)
  simpa only [hx, norm_zero, zero_pow (by decide : 2 ≠ 0)] using h

/-- At one insertion take the two linear responses `z ↦ ±z`. The sign change
`z ↦ -z` exchanges the responses. This scalar example retains `accessible`
and `support`, and the one-point versions of `continuous`, `readable` and
`preserves`. Its averaged response is zero for every input. It supplies
neither higher kernels nor an instance of the remaining `Decomposes` clauses. -/
theorem two_component_onePoint_example :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let k (b : Bool) (z : ℂ) := (if b then (1 : ℂ) else -1) * z
    IsProbabilityMeasure μ ∧ (∀ U : Set Bool, IsOpen U → U.Nonempty → 0 < μ U) ∧
    (∀ z, Continuous (fun b => k b z) ∧ Integrable (fun b => k b z) μ ∧
      (∫ b, k b z ∂μ) = 0) ∧
    (∀ b z, k (!b) (-z) = k b z) ∧ (∀ b, k b 1 ≠ 0) := by
  intro μ k
  obtain ⟨hμ, hsupp, _, hmean, _, _⟩ := T002_07.average_does_not_determine_components_example
  haveI : IsProbabilityMeasure μ := hμ
  refine ⟨hμ, hsupp, fun z => ⟨continuous_of_discreteTopology,
    T002_07.integrable_of_continuous_compact continuous_of_discreteTopology, ?_⟩, ?_, ?_⟩
  · change (∫ b, (if b then (1 : ℂ) else -1) * z ∂μ) = 0
    rw [integral_mul_const, hmean, zero_mul]
  · intro b z
    cases b <;> simp [k]
  · intro b
    cases b <;> simp [k]

def sources : LeanProvenance where
  localDecl := ``odd_onePoint_decomposition
  sources := [
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Kernel },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.pointMoment },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Scaling.improper },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.translation },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.rotation },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.conjugate },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``Vacua.Decomposes },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``Vacua.Decomposes.euclidean },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``Vacua.Decomposes.preserves }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_18
