/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_18

/-!
# R002-18: Certification witness for T002-18 (reflection properties of vacuum components)

Audits `LeanHEP.Topics.ContinuumQCD.Extensions.T002_18` (`T002_18.lean`):
1. `component_eq_zero_of_isRotation_odd`: proves the proper-rotation vanishing half of the
   proper-vs-improper split for `T002_18.odd_onePoint_decomposition` — under
   `hD : P.Decomposes S T X`, if `hs : s.IsRotation` and `hv : F.action s v = -v`, then
   `onePoint (P.ensemble p) x v = 0` for every component `p : P.X` and every `x : E4`
   (without `Fields.Scaling`). Hence any componentwise nonvanishing can occur only for
   improper `s : EuPin` (`¬ s.IsRotation`).
2. `compKernel_euclidean`, `avgKernel_euclidean`, `avgKernel_improper`, and
   `avgKernel_preserves_all_arities`: upgrades the one-point scalar `Bool` example
   `T002_18.two_component_onePoint_example` to a concrete all-arity two-component kernel
   family `compKernel : Bool → pinFields.Kernel` on `W := ℂ × ℂ` (with `EuPin` acting by
   `(a, b) ↦ (a, (pinSign s : ℂ) * b)` via `pinSign s := LinearMap.det s.coord.motion...`):
   - both `compKernel false` and `compKernel true` satisfy ALL 13 axioms of
     `YM.Massive.Fields.Euclidean`;
   - their equal-weight average `avgKernel` satisfies `YM.Massive.Fields.Euclidean` and exact
     `EuPin` covariance `Fields.pointMoment avgKernel (l.map fun x => (Ortho.move s.coord x.1, pinFields.action s x.2)) = Fields.pointMoment avgKernel l`
     for every `s : EuPin` (proper or improper) and every placement list `l` (all arities `n`);
   - at every arity `n`, configuration `p : Points n`, and insertions `u : Fin n → pinFields.W`,
     `fairBoolMeasure` is a full-support probability measure and
     `avgKernel n p u = ∫ b, compKernel b n p u ∂fairBoolMeasure`, with `Continuous` and
     `Integrable` dependence on `b : Bool`.
3. `two_component_all_arity_nonvacuity_witness`: instantiates the `pseudoscalar := (0, 1)`
   channel for any improper `s : EuPin` (`¬ s.IsRotation`) and any `x : E4`, proving
   `pinFields.action s pseudoscalar = -pseudoscalar`, `onePoint (compKernel true) x pseudoscalar = 3 / 2`,
   `onePoint (compKernel false) x pseudoscalar = -(3 / 2)`, `onePoint avgKernel x pseudoscalar = 0`,
   `(∫ b, onePoint (compKernel b) x pseudoscalar ∂fairBoolMeasure) = 0`,
   `(∫ b, ‖onePoint (compKernel b) x pseudoscalar‖ ^ 2 ∂fairBoolMeasure) = 9 / 4`, and failure
   of componentwise `s`-covariance in both components (`b = false` and `b = true`).

- **Reviewed Task:** `T002-18`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_18

open YM YM.Massive YM.Massive.Fields MeasureTheory Set
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_07
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_18
open scoped ComplexOrder BigOperators ENNReal

/-! ## 1. Proper-rotation vanishing in `T002_18` -/

/-- Under `hD : P.Decomposes S T X`, if `s : EuPin` is a proper rotation (`hs : s.IsRotation`)
and `hv : F.action s v = -v`, then `component_onePoint_symmetries` already forces
`onePoint (P.ensemble p) x v = 0` in every vacuum component `p : P.X` and at every `x : E4`
without needing `Fields.Scaling`. Thus componentwise nonvanishing in
`T002_18.odd_onePoint_decomposition` is possible only when `¬ s.IsRotation`. -/
theorem component_eq_zero_of_isRotation_odd {F : Fields} {P : Vacua F}
    {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hD : P.Decomposes S T X) (s : EuPin) (hs : s.IsRotation)
    (v : F.W) (hv : F.action s v = -v) (x : E4) (p : P.X) :
    onePoint (P.ensemble p) x v = 0 := by
  have hrot := (component_onePoint_symmetries hD p s hs timeAxis x v).1
  rw [hv, onePoint_neg] at hrot
  exact neg_eq_self.mp hrot

/-! ## 2. Concrete all-arity two-component Euclidean model with exact `EuPin` average covariance -/

/-- Determinant sign of a `EuPin` element on `E4`: equals `1` iff `s.IsRotation`, and `-1`
iff `¬ s.IsRotation`. -/
noncomputable def pinSign (s : EuPin) : ℝ :=
  LinearMap.det s.coord.motion.toLinearEquiv.toLinearMap

lemma pinSign_eq_matrix_det (s : EuPin) : pinSign s = s.coord.val.det := by
  unfold pinSign
  let e : (Axis → ℝ) ≃ₗ[ℝ] E4 := (EuclideanSpace.equiv Axis ℝ).symm.toLinearEquiv
  have hlin :
      s.coord.motion.toLinearEquiv.toLinearMap =
        e.toLinearMap.comp ((Matrix.toLin' s.coord.val).comp e.symm.toLinearMap) := by
    ext x i
    rfl
  rw [hlin, LinearMap.det_conj, LinearMap.det_toLin']

lemma pinSign_one : pinSign 1 = 1 := by
  rw [pinSign_eq_matrix_det]
  change (1 : M4).det = 1
  exact Matrix.det_one

lemma pinSign_mul (s t : EuPin) : pinSign (s * t) = pinSign s * pinSign t := by
  rw [pinSign_eq_matrix_det, pinSign_eq_matrix_det, pinSign_eq_matrix_det]
  change (s.coord.val * t.coord.val).det = s.coord.val.det * t.coord.val.det
  exact Matrix.det_mul s.coord.val t.coord.val

lemma pinSign_mul_self (s : EuPin) : pinSign s * pinSign s = 1 := by
  rw [pinSign_eq_matrix_det]
  have h := congrArg Matrix.det (Ortho.transp s.coord)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact h

lemma pinSign_eq_one_or_neg_one (s : EuPin) : pinSign s = 1 ∨ pinSign s = -1 :=
  mul_self_eq_one_iff.mp (pinSign_mul_self s)

lemma pinSign_eq_one_iff (s : EuPin) : pinSign s = 1 ↔ s.IsRotation :=
  Iff.rfl

lemma pinSign_eq_neg_one_of_not_isRotation {s : EuPin} (hs : ¬ s.IsRotation) :
    pinSign s = -1 :=
  (pinSign_eq_one_or_neg_one s).resolve_left hs

/-- Linear equivalence `(a, b) ↦ (a, (pinSign s : ℂ) * b)` on `ℂ × ℂ`. -/
noncomputable def pinActionEquiv (s : EuPin) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun w := (w.1, (pinSign s : ℂ) * w.2)
  invFun w := (w.1, (pinSign s : ℂ) * w.2)
  map_add' x y := by
    ext <;> simp [mul_add]
  map_smul' c x := by
    ext <;> simp [mul_left_comm]
  left_inv x := by
    have hsq : (pinSign s : ℂ) * (pinSign s : ℂ) = 1 := by
      exact_mod_cast pinSign_mul_self s
    ext
    · rfl
    · simp [← mul_assoc, hsq]
  right_inv x := by
    have hsq : (pinSign s : ℂ) * (pinSign s : ℂ) = 1 := by
      exact_mod_cast pinSign_mul_self s
    ext
    · rfl
    · simp [← mul_assoc, hsq]

/-- Group homomorphism `EuPin →* ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))` acting trivially on the first
coordinate and by `pinSign s` on the second coordinate. -/
noncomputable def pinAction : EuPin →* ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) where
  toFun := pinActionEquiv
  map_one' := by
    ext w <;> simp [pinActionEquiv, pinSign_one]
  map_mul' s t := by
    ext w
    · rfl
    · simp [pinActionEquiv, pinSign_mul, mul_assoc]

/-- Coordinatewise complex conjugation on `ℂ × ℂ`. -/
noncomputable def realAdj : (ℂ × ℂ) ≃ₛₗ[starRingEnd ℂ] (ℂ × ℂ) where
  toFun w := (star w.1, star w.2)
  invFun w := (star w.1, star w.2)
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp
  left_inv x := by
    ext <;> simp
  right_inv x := by
    ext <;> simp

/-- Concrete `YM.Massive.Fields` with `W := ℂ × ℂ`, unit `(1, 0)`, coordinatewise
conjugation `realAdj`, and determinant-sign `EuPin` action `pinAction`
(`(a, b) ↦ (a, (pinSign s : ℂ) * b)`, flipping the second coordinate whenever
`¬ s.IsRotation`). -/
noncomputable def pinFields : Fields where
  W := ℂ × ℂ
  level _ := ⊤
  quotient _ _ := 0
  unit := (1, 0)
  adj _ := realAdj
  parity := LinearEquiv.refl ℂ (ℂ × ℂ)
  charge := LinearEquiv.refl ℂ (ℂ × ℂ)
  flavor := 1
  action := pinAction
  partialD _ := 0
  lie _ := 0

/-- Linear form `(a, b) ↦ a + c * b` on `ℂ × ℂ` for a real weight `c : ℝ`. -/
noncomputable def linForm (c : ℝ) : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun w := w.1 + (c : ℂ) * w.2
  map_add' x y := by simp [mul_add]; ring
  map_smul' r x := by simp; ring

lemma linForm_adj (c : ℝ) (w : ℂ × ℂ) : linForm c (realAdj w) = star (linForm c w) := by
  simp [linForm, realAdj]

lemma linForm_pinAction (c : ℝ) (s : EuPin) (w : ℂ × ℂ) :
    linForm c (pinActionEquiv s w) = linForm (pinSign s * c) w := by
  simp only [linForm, pinActionEquiv, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk,
    Complex.ofReal_mul]
  ring

lemma norm_linForm_le (c : ℝ) (w : ℂ × ℂ) (hw : ‖w‖ ≤ 1) :
    ‖linForm c w‖ ≤ 1 + |c| := by
  have h1 : ‖w.1‖ ≤ 1 := (le_max_left _ _).trans hw
  have h2 : ‖w.2‖ ≤ 1 := (le_max_right _ _).trans hw
  calc
    ‖w.1 + (c : ℂ) * w.2‖ ≤ ‖w.1‖ + ‖(c : ℂ) * w.2‖ := norm_add_le _ _
    _ = ‖w.1‖ + |c| * ‖w.2‖ := by simp [Complex.norm_real]
    _ ≤ 1 + |c| * 1 := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg c))
    _ = 1 + |c| := by ring

/-- Product multilinear map induced by a linear form `φ : (ℂ × ℂ) →ₗ[ℂ] ℂ`. -/
noncomputable def prodMap (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ) (n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => ℂ × ℂ) ℂ where
  toFun u := ∏ i : Fin n, φ (u i)
  map_update_add' u i x y := by
    classical
    have hsplit (z : ℂ × ℂ) :
        ∏ j : Fin n, φ (Function.update u i z j) =
          φ z * ∏ j ∈ Finset.univ.erase i, φ (u j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit (x + y), hsplit x, hsplit y, map_add, add_mul]
  map_update_smul' u i c x := by
    classical
    have hsplit (z : ℂ × ℂ) :
        ∏ j : Fin n, φ (Function.update u i z j) =
          φ z * ∏ j ∈ Finset.univ.erase i, φ (u j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsplit (c • x), hsplit x, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Component sign `±1` indexed by `b : Bool`. -/
def compSign (b : Bool) : ℝ := if b then 1 else -1

/-- Concrete two-component kernel family `compKernel : Bool → pinFields.Kernel`:
for `b = true`, weights `(1, 2)` with `onePoint = 3 / 2` on `(0, 1)`;
for `b = false`, weights `(-1, -2)` with `onePoint = -3 / 2` on `(0, 1)`. -/
noncomputable def compKernel (b : Bool) : pinFields.Kernel :=
  fun n _ =>
    ((1 / 2 : ℂ) • prodMap (linForm (compSign b)) n) +
      ((1 / 2 : ℂ) • prodMap (linForm (2 * compSign b)) n)

/-- Equal-weight average kernel `(1 / 2) * compKernel false + (1 / 2) * compKernel true`. -/
noncomputable def avgKernel : pinFields.Kernel :=
  fun n _ => ((1 / 2 : ℂ) • compKernel false n 0) + ((1 / 2 : ℂ) • compKernel true n 0)

/-- Fair two-point probability measure `(1 / 2) δ_false + (1 / 2) δ_true` on `Bool`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

lemma compKernel_apply (b : Bool) (n : ℕ) (p : Points n) (u : Fin n → ℂ × ℂ) :
    compKernel b n p u =
      (1 / 2 : ℂ) * (∏ i : Fin n, linForm (compSign b) (u i)) +
        (1 / 2 : ℂ) * (∏ i : Fin n, linForm (2 * compSign b) (u i)) :=
  rfl

lemma avgKernel_apply (n : ℕ) (p : Points n) (u : Fin n → ℂ × ℂ) :
    avgKernel n p u =
      (1 / 2 : ℂ) * compKernel false n p u + (1 / 2 : ℂ) * compKernel true n p u :=
  rfl

noncomputable def wordProd (c : ℝ) (l : Placements pinFields) : ℂ :=
  (l.map fun x => linForm c x.2).prod

lemma fin_prod_eq_wordProd (c : ℝ) (l : Placements pinFields) :
    (∏ i : Fin l.length, linForm c (l.get i).2) = wordProd c l := by
  induction l with
  | nil => simp [wordProd]
  | cons a t ih =>
    change (∏ i : Fin (t.length + 1), linForm c ((a :: t).get i).2) = wordProd c (a :: t)
    rw [Fin.prod_univ_succ]
    simp only [List.get_eq_getElem]
    simpa [wordProd, List.map_cons, List.prod_cons] using congrArg (linForm c a.2 * ·) ih

lemma pointMoment_compKernel (b : Bool) (l : Placements pinFields) :
    pointMoment (compKernel b) l =
      (1 / 2 : ℂ) * wordProd (compSign b) l + (1 / 2 : ℂ) * wordProd (2 * compSign b) l := by
  change compKernel b l.length (located l) (fun i => (l.get i).2) = _
  rw [compKernel_apply, fin_prod_eq_wordProd, fin_prod_eq_wordProd]

lemma pointMoment_avgKernel (l : Placements pinFields) :
    pointMoment avgKernel l =
      (1 / 2 : ℂ) * pointMoment (compKernel false) l +
        (1 / 2 : ℂ) * pointMoment (compKernel true) l :=
  rfl

lemma wordProd_append (c : ℝ) (l₁ l₂ : Placements pinFields) :
    wordProd c (l₁ ++ l₂) = wordProd c l₁ * wordProd c l₂ := by
  simp [wordProd, List.map_append, List.prod_append]

lemma wordProd_reflect (c : ℝ) (a : Axis) (l : Placements pinFields) :
    wordProd c (reflect a l) = star (wordProd c l) := by
  induction l with
  | nil => simp [wordProd, reflect]
  | cons x t ih =>
    have hstep :
        reflect a (x :: t) =
          reflect a t ++ ([(Ortho.move (Signed.reflect a) x.1, pinFields.adj a x.2)] :
            Placements pinFields) := by
      simp [reflect]
    have hadj : pinFields.adj a x.2 = realAdj x.2 := rfl
    rw [hstep, wordProd_append, ih]
    simp only [wordProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hadj, linForm_adj, star_mul]

lemma wordProd_prepend (c : ℝ) (a : Axis) (d : ℝ) (p q : Placements pinFields) :
    wordProd c (prepend a d p q) = wordProd c p * wordProd c q := by
  simp [prepend, wordProd, List.map_append, List.map_map, Function.comp_def, List.prod_append]

lemma wordProd_map_pinAction (c : ℝ) (s : EuPin) (l : Placements pinFields) :
    wordProd c (l.map fun x => (Ortho.move s.coord x.1, pinFields.action s x.2)) =
      wordProd (pinSign s * c) l := by
  induction l with
  | nil => simp [wordProd]
  | cons x t ih =>
    have hact : pinFields.action s x.2 = pinActionEquiv s x.2 := rfl
    simp only [wordProd, List.map_cons, List.prod_cons, hact, linForm_pinAction]
    exact congrArg (linForm (pinSign s * c) x.2 * ·) ih

lemma star_mul_self_eq_normSq (z : ℂ) :
    star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

lemma gram_compKernel (b : Bool) (a : Axis) {n : ℕ} (l : Fin n → Placements pinFields)
    (u : Fin n → ℂ) :
    gram (compKernel b) a l u =
      ((1 / 2 * Complex.normSq (∑ i, u i * wordProd (compSign b) (l i)) +
        1 / 2 * Complex.normSq (∑ i, u i * wordProd (2 * compSign b) (l i)) : ℝ) : ℂ) := by
  set S1 : ℂ := ∑ i, u i * wordProd (compSign b) (l i)
  set S2 : ℂ := ∑ i, u i * wordProd (2 * compSign b) (l i)
  have hgram : gram (compKernel b) a l u =
      (1 / 2 : ℂ) * (star S1 * S1) + (1 / 2 : ℂ) * (star S2 * S2) := by
    have hexpand (c : ℝ) :
        star (∑ i, u i * wordProd c (l i)) * (∑ j, u j * wordProd c (l j)) =
          ∑ i, ∑ j, star (u i) * (star (wordProd c (l i)) * wordProd c (l j)) * u j := by
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [star_mul]
      ring
    rw [hexpand (compSign b), hexpand (2 * compSign b)]
    simp only [gram, pointMoment_compKernel, wordProd_append, wordProd_reflect,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hgram, star_mul_self_eq_normSq S1, star_mul_self_eq_normSq S2]
  push_cast
  ring

lemma gram_avgKernel (a : Axis) {n : ℕ} (l : Fin n → Placements pinFields)
    (u : Fin n → ℂ) :
    gram avgKernel a l u =
      (1 / 2 : ℂ) * gram (compKernel false) a l u +
        (1 / 2 : ℂ) * gram (compKernel true) a l u := by
  simp only [gram, pointMoment_avgKernel, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma normSq_wordProd_le (c : ℝ) (hc : |c| ≤ 2) (p : Placements pinFields)
    (hp : ∀ x ∈ p, ‖x.2‖ ≤ 1) :
    Complex.normSq (wordProd c p) ≤ ((3 : ℝ) ^ p.length) ^ 2 := by
  have hnorm : ‖wordProd c p‖ ≤ (3 : ℝ) ^ p.length := by
    induction p with
    | nil => simp [wordProd]
    | cons x t ih =>
      have hx : ‖linForm c x.2‖ ≤ 3 :=
        (norm_linForm_le c x.2 (hp x (by simp))).trans (by linarith)
      have ht : ‖wordProd c t‖ ≤ (3 : ℝ) ^ t.length :=
        ih (fun y hy => hp y (by simp [hy]))
      simp only [wordProd, List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
      exact mul_le_mul hx ht (norm_nonneg _) (by positivity)
  calc
    Complex.normSq (wordProd c p) = ‖wordProd c p‖ ^ 2 := Complex.normSq_eq_norm_sq _
    _ ≤ ((3 : ℝ) ^ p.length) ^ 2 := by gcongr

/-- Both components `compKernel false` and `compKernel true` satisfy all 13 axioms of
`YM.Massive.Fields.Euclidean`. -/
theorem compKernel_euclidean (b : Bool) : pinFields.Euclidean (compKernel b) where
  translation _ _ _ _ _ := rfl
  rotation n x _ p hp u := by
    have hsign : pinSign p = 1 := hp
    have hact : (pinFields.action p ∘ u) = u := by
      funext i
      change pinActionEquiv p (u i) = u i
      apply Prod.ext
      · rfl
      · simp [pinActionEquiv, hsign]
    rw [hact]
    rfl
  conjugate a l _ := by
    rw [pointMoment_compKernel, pointMoment_compKernel, wordProd_reflect, wordProd_reflect,
      star_add, star_mul, star_mul]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf]
    ring
  parity _ _ _ _ := rfl
  swap l r x y _ p q hp hq := by
    cases hpq : (p && q)
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, pointMoment_compKernel]
      have hcomm (c : ℝ) :
          wordProd c (l ++ x :: y :: r) = wordProd c (l ++ y :: x :: r) := by
        simp only [wordProd, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        ring
      rw [hcomm (compSign b), hcomm (2 * compSign b)]
    · have hp1 : p = true := by
        cases p <;> simp at hpq ⊢
      subst hp1
      have hxneg : x.2 = -x.2 := hp
      have hx0 : x.2 = 0 := by
        have h2 : x.2 + x.2 = 0 := by
          calc x.2 + x.2 = x.2 + -x.2 := by nth_rw 2 [hxneg]
            _ = 0 := add_neg_cancel _
        have h2c : (2 : ℂ) • x.2 = 0 := by rw [two_smul]; exact h2
        exact (smul_eq_zero.mp h2c).resolve_left (by norm_num)
      have hzero (c : ℝ) (a : Placements pinFields) (hxmem : x ∈ a) : wordProd c a = 0 := by
        unfold wordProd
        apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨x, hxmem, by rw [hx0]; exact map_zero (linForm c)⟩
      rw [pointMoment_compKernel, pointMoment_compKernel,
        hzero (compSign b) (l ++ x :: y :: r) (by simp),
        hzero (2 * compSign b) (l ++ x :: y :: r) (by simp),
        hzero (compSign b) (l ++ y :: x :: r) (by simp),
        hzero (2 * compSign b) (l ++ y :: x :: r) (by simp)]
      simp
  empty := by
    rw [compKernel_apply]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    norm_num
  unit n x _ p := by
    rw [compKernel_apply, compKernel_apply, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 (c : ℝ) : linForm c pinFields.unit = 1 := by simp [linForm, pinFields]
    rw [h1 (compSign b), h1 (2 * compSign b), one_mul, one_mul]
  smooth _ _ := contDiffOn_const
  capped n u j := by
    cases j with
    | zero =>
      refine ⟨0, ‖compKernel b n 0 u‖, norm_nonneg _, ?_⟩
      intro r _ _ x _
      simp [compKernel]
    | succ k =>
      refine ⟨0, 0, le_rfl, ?_⟩
      intro r _ _ x _
      have hzero : iteratedFDeriv ℝ (k + 1) (fun _ : Points n => compKernel b n 0 u) x = 0 :=
        congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (compKernel b n 0 u)) x
      change ‖iteratedFDeriv ℝ (k + 1) (fun _ : Points n => compKernel b n 0 u) x‖ ≤ 0 * r⁻¹ ^ 0
      rw [hzero]
      simp
  derivatives n u i x _ a := by
    have hlhs : YM.Analysis.D (Points.direction i a) (fun y => compKernel b n y u) x = 0 := by
      change fderiv ℝ (fun _ : Points n => compKernel b n 0 u) x (Points.direction i a) = 0
      simp
    have hrhs : compKernel b n x (Function.update u i (pinFields.partialD a (u i))) = 0 := by
      have hzero : pinFields.partialD a (u i) = 0 := rfl
      rw [hzero]
      exact (compKernel b n x).map_update_zero u i
    rw [hlhs, hrhs]
  rp a n l _ u := by
    rw [gram_compKernel]
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, Complex.real_le_real]
    have h1 : 0 ≤ Complex.normSq (∑ i, u i * wordProd (compSign b) (l i)) := Complex.normSq_nonneg _
    have h2 : 0 ≤ Complex.normSq (∑ i, u i * wordProd (2 * compSign b) (l i)) := Complex.normSq_nonneg _
    linarith
  bounded a := by
    refine ⟨fun j D => ⟨0, (3 : ℝ) ^ j, by positivity, ?_⟩⟩
    intro d r _ _ _ p hlen _ hnorm n l _ u
    rw [gram_compKernel, gram_compKernel]
    simp only [Function.comp_apply]
    have hscale (c : ℝ) :
        Complex.normSq (∑ i, u i * wordProd c (prepend a d p (l i))) =
          Complex.normSq (wordProd c p) *
            Complex.normSq (∑ i, u i * wordProd c (l i)) := by
      have hsum :
          (∑ i, u i * wordProd c (prepend a d p (l i))) =
            wordProd c p * (∑ i, u i * wordProd c (l i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [wordProd_prepend]
        ring
      rw [hsum, map_mul]
    rw [hscale (compSign b), hscale (2 * compSign b)]
    rw [← Complex.ofReal_mul, Complex.real_le_real]
    have hcs1 : |compSign b| ≤ 2 := by cases b <;> norm_num [compSign]
    have hcs2 : |2 * compSign b| ≤ 2 := by cases b <;> norm_num [compSign]
    have hb1 : Complex.normSq (wordProd (compSign b) p) ≤ ((3 : ℝ) ^ j) ^ 2 := by
      rw [← hlen]
      exact normSq_wordProd_le (compSign b) hcs1 p (fun x hx => (hnorm x hx).2)
    have hb2 : Complex.normSq (wordProd (2 * compSign b) p) ≤ ((3 : ℝ) ^ j) ^ 2 := by
      rw [← hlen]
      exact normSq_wordProd_le (2 * compSign b) hcs2 p (fun x hx => (hnorm x hx).2)
    have h1 : 0 ≤ Complex.normSq (∑ i, u i * wordProd (compSign b) (l i)) := Complex.normSq_nonneg _
    have h2 : 0 ≤ Complex.normSq (∑ i, u i * wordProd (2 * compSign b) (l i)) := Complex.normSq_nonneg _
    have hpow : (((3 : ℝ) ^ j * r⁻¹ ^ 0) ^ 2) = ((3 : ℝ) ^ j) ^ 2 := by simp
    rw [hpow]
    nlinarith
  faithful w hw := by
    refine ⟨1, one_pos, ?_⟩
    have heval :
        compKernel b 2 (points ![0, (1 : ℝ) • basis timeAxis]) ![pinFields.adj timeAxis w, w] =
          (((1 / 2 : ℝ) * Complex.normSq (linForm (compSign b) w) +
            (1 / 2 : ℝ) * Complex.normSq (linForm (2 * compSign b) w) : ℝ) : ℂ) := by
      rw [compKernel_apply, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hadj : pinFields.adj timeAxis w = realAdj w := rfl
      rw [hadj, linForm_adj, linForm_adj, star_mul_self_eq_normSq, star_mul_self_eq_normSq]
      push_cast
      ring
    rw [heval, show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, Complex.real_lt_real]
    have hne : linForm (compSign b) w ≠ 0 ∨ linForm (2 * compSign b) w ≠ 0 := by
      by_contra h
      push Not at h
      have hsub : linForm (2 * compSign b) w - linForm (compSign b) w = 0 := by
        rw [h.1, h.2, sub_self]
      have hw2_mul : ((compSign b : ℂ) * w.2) = 0 := by
        have hdiff : linForm (2 * compSign b) w - linForm (compSign b) w =
            (compSign b : ℂ) * w.2 := by
          simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          ring
        rwa [hdiff] at hsub
      have hcs_ne : (compSign b : ℂ) ≠ 0 := by
        cases b <;> norm_num [compSign]
      have hw2 : w.2 = 0 := (mul_eq_zero.mp hw2_mul).resolve_left hcs_ne
      have hw1 : w.1 = 0 := by
        have h1 := h.1
        simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, hw2, mul_zero, add_zero] at h1
        exact h1
      exact hw (Prod.ext hw1 hw2)
    rcases hne with h1 | h2
    · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (linForm (2 * compSign b) w)]
    · linarith [Complex.normSq_nonneg (linForm (compSign b) w), Complex.normSq_pos.mpr h2]

/-- The equal-weight average kernel `avgKernel` also satisfies all 13 axioms of
`YM.Massive.Fields.Euclidean`. -/
theorem avgKernel_euclidean : pinFields.Euclidean avgKernel where
  translation _ _ _ _ _ := rfl
  rotation n x hx p hp u := by
    rw [avgKernel_apply, avgKernel_apply]
    rw [(compKernel_euclidean false).rotation n x hx p hp u,
      (compKernel_euclidean true).rotation n x hx p hp u]
  conjugate a l h := by
    rw [pointMoment_avgKernel, pointMoment_avgKernel,
      (compKernel_euclidean false).conjugate a l h,
      (compKernel_euclidean true).conjugate a l h,
      star_add, star_mul, star_mul]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf]
    ring
  parity _ _ _ _ := rfl
  swap l r x y h p q hp hq := by
    rw [pointMoment_avgKernel, pointMoment_avgKernel,
      (compKernel_euclidean false).swap l r x y h p q hp hq,
      (compKernel_euclidean true).swap l r x y h p q hp hq]
    ring
  empty := by
    rw [avgKernel_apply, (compKernel_euclidean false).empty, (compKernel_euclidean true).empty]
    norm_num
  unit n x hx p := by
    rw [avgKernel_apply, avgKernel_apply,
      (compKernel_euclidean false).unit n x hx p,
      (compKernel_euclidean true).unit n x hx p]
  smooth _ _ := contDiffOn_const
  capped n u j := by
    cases j with
    | zero =>
      refine ⟨0, ‖avgKernel n 0 u‖, norm_nonneg _, ?_⟩
      intro r _ _ x _
      simp [avgKernel]
    | succ k =>
      refine ⟨0, 0, le_rfl, ?_⟩
      intro r _ _ x _
      have hzero : iteratedFDeriv ℝ (k + 1) (fun _ : Points n => avgKernel n 0 u) x = 0 :=
        congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (avgKernel n 0 u)) x
      change ‖iteratedFDeriv ℝ (k + 1) (fun _ : Points n => avgKernel n 0 u) x‖ ≤ 0 * r⁻¹ ^ 0
      rw [hzero]
      simp
  derivatives n u i x _ a := by
    have hlhs : YM.Analysis.D (Points.direction i a) (fun y => avgKernel n y u) x = 0 := by
      change fderiv ℝ (fun _ : Points n => avgKernel n 0 u) x (Points.direction i a) = 0
      simp
    have hrhs : avgKernel n x (Function.update u i (pinFields.partialD a (u i))) = 0 := by
      have hzero : pinFields.partialD a (u i) = 0 := rfl
      rw [hzero]
      exact (avgKernel n x).map_update_zero u i
    rw [hlhs, hrhs]
  rp a n l he u := by
    rw [gram_avgKernel]
    have h0 := (compKernel_euclidean false).rp a n l he u
    have h1 := (compKernel_euclidean true).rp a n l he u
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      rw [Complex.le_def]
      norm_num
    exact add_nonneg (mul_nonneg hhalf h0) (mul_nonneg hhalf h1)
  bounded a := by
    refine ⟨fun j D => ⟨0, (3 : ℝ) ^ j, by positivity, ?_⟩⟩
    intro d r hd hr hr1 p hlen hslab hnorm n l hl u
    rw [gram_avgKernel, gram_avgKernel]
    have hcomp (b : Bool) :
        gram (compKernel b) a (prepend a d p ∘ l) u ≤
          (((3 : ℝ) ^ j * r⁻¹ ^ 0) ^ 2 : ℝ) * gram (compKernel b) a l u := by
      rw [gram_compKernel, gram_compKernel]
      simp only [Function.comp_apply]
      have hscale (c : ℝ) :
          Complex.normSq (∑ i, u i * wordProd c (prepend a d p (l i))) =
            Complex.normSq (wordProd c p) *
              Complex.normSq (∑ i, u i * wordProd c (l i)) := by
        have hsum :
            (∑ i, u i * wordProd c (prepend a d p (l i))) =
              wordProd c p * (∑ i, u i * wordProd c (l i)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [wordProd_prepend]
          ring
        rw [hsum, map_mul]
      rw [hscale (compSign b), hscale (2 * compSign b), ← Complex.ofReal_mul, Complex.real_le_real]
      have hcs1 : |compSign b| ≤ 2 := by cases b <;> norm_num [compSign]
      have hcs2 : |2 * compSign b| ≤ 2 := by cases b <;> norm_num [compSign]
      have hb1 : Complex.normSq (wordProd (compSign b) p) ≤ ((3 : ℝ) ^ j) ^ 2 := by
        rw [← hlen]
        exact normSq_wordProd_le (compSign b) hcs1 p (fun x hx => (hnorm x hx).2)
      have hb2 : Complex.normSq (wordProd (2 * compSign b) p) ≤ ((3 : ℝ) ^ j) ^ 2 := by
        rw [← hlen]
        exact normSq_wordProd_le (2 * compSign b) hcs2 p (fun x hx => (hnorm x hx).2)
      have h1 : 0 ≤ Complex.normSq (∑ i, u i * wordProd (compSign b) (l i)) := Complex.normSq_nonneg _
      have h2 : 0 ≤ Complex.normSq (∑ i, u i * wordProd (2 * compSign b) (l i)) := Complex.normSq_nonneg _
      have hpow : (((3 : ℝ) ^ j * r⁻¹ ^ 0) ^ 2) = ((3 : ℝ) ^ j) ^ 2 := by simp
      rw [hpow]
      nlinarith
    have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
      rw [Complex.le_def]
      norm_num
    have hmul0 := mul_le_mul_of_nonneg_left (hcomp false) hhalf
    have hmul1 := mul_le_mul_of_nonneg_left (hcomp true) hhalf
    have hadd := add_le_add hmul0 hmul1
    calc
      (1 / 2 : ℂ) * gram (compKernel false) a (prepend a d p ∘ l) u +
          (1 / 2 : ℂ) * gram (compKernel true) a (prepend a d p ∘ l) u
        ≤ (1 / 2 : ℂ) * (↑(((3 : ℝ) ^ j * r⁻¹ ^ 0) ^ 2) * gram (compKernel false) a l u) +
            (1 / 2 : ℂ) * (↑(((3 : ℝ) ^ j * r⁻¹ ^ 0) ^ 2) * gram (compKernel true) a l u) := hadd
      _ = ↑(((3 : ℝ) ^ j * r⁻¹ ^ 0) ^ 2) *
            ((1 / 2 : ℂ) * gram (compKernel false) a l u +
              (1 / 2 : ℂ) * gram (compKernel true) a l u) := by ring
  faithful w hw := by
    refine ⟨1, one_pos, ?_⟩
    rw [avgKernel_apply]
    have h0 : 0 < compKernel false 2 (points ![0, (1 : ℝ) • basis timeAxis])
        ![pinFields.adj timeAxis w, w] := by
      have heval :
          compKernel false 2 (points ![0, (1 : ℝ) • basis timeAxis]) ![pinFields.adj timeAxis w, w] =
            (((1 / 2 : ℝ) * Complex.normSq (linForm (compSign false) w) +
              (1 / 2 : ℝ) * Complex.normSq (linForm (2 * compSign false) w) : ℝ) : ℂ) := by
        rw [compKernel_apply, Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hadj : pinFields.adj timeAxis w = realAdj w := rfl
        rw [hadj, linForm_adj, linForm_adj, star_mul_self_eq_normSq, star_mul_self_eq_normSq]
        push_cast
        ring
      rw [heval, show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, Complex.real_lt_real]
      have hne : linForm (compSign false) w ≠ 0 ∨ linForm (2 * compSign false) w ≠ 0 := by
        by_contra h
        push Not at h
        have hsub : linForm (2 * compSign false) w - linForm (compSign false) w = 0 := by
          rw [h.1, h.2, sub_self]
        have hw2 : w.2 = 0 := by
          have hdiff : linForm (2 * compSign false) w - linForm (compSign false) w = -w.2 := by
            simp only [linForm, compSign, Bool.false_eq_true, ↓reduceIte, LinearMap.coe_mk,
              AddHom.coe_mk, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one,
              Complex.ofReal_ofNat]
            ring
          rw [hdiff, neg_eq_zero] at hsub
          exact hsub
        have hw1 : w.1 = 0 := by
          have h1 := h.1
          simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, hw2, mul_zero, add_zero] at h1
          exact h1
        exact hw (Prod.ext hw1 hw2)
      rcases hne with h1 | h2
      · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (linForm (2 * compSign false) w)]
      · linarith [Complex.normSq_nonneg (linForm (compSign false) w), Complex.normSq_pos.mpr h2]
    have h1 : 0 < compKernel true 2 (points ![0, (1 : ℝ) • basis timeAxis])
        ![pinFields.adj timeAxis w, w] := by
      have heval :
          compKernel true 2 (points ![0, (1 : ℝ) • basis timeAxis]) ![pinFields.adj timeAxis w, w] =
            (((1 / 2 : ℝ) * Complex.normSq (linForm (compSign true) w) +
              (1 / 2 : ℝ) * Complex.normSq (linForm (2 * compSign true) w) : ℝ) : ℂ) := by
        rw [compKernel_apply, Fin.prod_univ_two, Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hadj : pinFields.adj timeAxis w = realAdj w := rfl
        rw [hadj, linForm_adj, linForm_adj, star_mul_self_eq_normSq, star_mul_self_eq_normSq]
        push_cast
        ring
      rw [heval, show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, Complex.real_lt_real]
      have hne : linForm (compSign true) w ≠ 0 ∨ linForm (2 * compSign true) w ≠ 0 := by
        by_contra h
        push Not at h
        have hsub : linForm (2 * compSign true) w - linForm (compSign true) w = 0 := by
          rw [h.1, h.2, sub_self]
        have hw2 : w.2 = 0 := by
          have hdiff : linForm (2 * compSign true) w - linForm (compSign true) w = w.2 := by
            simp only [linForm, compSign, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk,
              Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat]
            ring
          rwa [hdiff] at hsub
        have hw1 : w.1 = 0 := by
          have h1 := h.1
          simp only [linForm, LinearMap.coe_mk, AddHom.coe_mk, hw2, mul_zero, add_zero] at h1
          exact h1
        exact hw (Prod.ext hw1 hw2)
      rcases hne with h1 | h2
      · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg (linForm (2 * compSign true) w)]
      · linarith [Complex.normSq_nonneg (linForm (compSign true) w), Complex.normSq_pos.mpr h2]
    have hhalf : (0 : ℂ) < (1 / 2 : ℂ) := by
      rw [Complex.lt_def]
      norm_num
    exact add_pos (mul_pos hhalf h0) (mul_pos hhalf h1)

/-- The equal-weight average kernel `avgKernel` satisfies full-arity `EuPin` covariance
(the `Fields.Scaling.improper` clause) for every `s : EuPin` (proper or improper) and every
placement list `l`. -/
theorem avgKernel_improper (s : EuPin) (l : Placements pinFields) :
    pointMoment avgKernel (l.map fun x => (Ortho.move s.coord x.1, pinFields.action s x.2)) =
      pointMoment avgKernel l := by
  rw [pointMoment_avgKernel, pointMoment_avgKernel,
    pointMoment_compKernel false, pointMoment_compKernel true,
    pointMoment_compKernel false, pointMoment_compKernel true,
    wordProd_map_pinAction, wordProd_map_pinAction,
    wordProd_map_pinAction, wordProd_map_pinAction]
  rcases pinSign_eq_one_or_neg_one s with hs | hs
  · rw [hs]
    simp only [one_mul]
  · rw [hs]
    have h1 : -1 * compSign false = compSign true := by norm_num [compSign]
    have h2 : -1 * (2 * compSign false) = 2 * compSign true := by norm_num [compSign]
    have h3 : -1 * compSign true = compSign false := by norm_num [compSign]
    have h4 : -1 * (2 * compSign true) = 2 * compSign false := by norm_num [compSign]
    rw [h1, h2, h3, h4]
    ring

/-- At every arity `n`, configuration `p : Points n`, and field tuple `u`,
`fairBoolMeasure` is a full-support probability measure on `Bool`, `compKernel b n p u`
depends continuously and integrably on `b : Bool`, and
`avgKernel n p u = ∫ b, compKernel b n p u ∂fairBoolMeasure`. -/
theorem avgKernel_preserves_all_arities (n : ℕ) (p : Points n) (u : Fin n → pinFields.W) :
    IsProbabilityMeasure fairBoolMeasure ∧
    (∀ U : Set Bool, IsOpen U → U.Nonempty → 0 < fairBoolMeasure U) ∧
    Continuous (fun b => compKernel b n p u) ∧
    Integrable (fun b => compKernel b n p u) fairBoolMeasure ∧
    avgKernel n p u = ∫ b, compKernel b n p u ∂fairBoolMeasure := by
  obtain ⟨hprob, hsupp, _, _, _, _⟩ := average_does_not_determine_components_example
  haveI : IsProbabilityMeasure fairBoolMeasure := hprob
  have hcont : Continuous (fun b => compKernel b n p u) := continuous_of_discreteTopology
  have hint : Integrable (fun b => compKernel b n p u) fairBoolMeasure :=
    integrable_of_continuous_compact hcont
  have hpres : avgKernel n p u = ∫ b, compKernel b n p u ∂fairBoolMeasure := by
    haveI : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    haveI : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have hf1 : Integrable (fun b => compKernel b n p u)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      integrable_of_continuous_compact hcont
    have hf2 : Integrable (fun b => compKernel b n p u)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      integrable_of_continuous_compact hcont
    unfold fairBoolMeasure
    rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, avgKernel_apply]
    simp
  exact ⟨hprob, hsupp, hcont, hint, hpres⟩

/-- Concrete nonzero insertion `(0, 1) : pinFields.W` that is invariant under proper rotations
(`s.IsRotation`) and odd (`pinFields.action s pseudoscalar = -pseudoscalar`) under any
improper `s : EuPin` (`¬ s.IsRotation`). -/
def pseudoscalar : pinFields.W := (0, 1)

lemma onePoint_compKernel_pseudoscalar (b : Bool) (x : E4) :
    onePoint (compKernel b) x pseudoscalar = (3 / 2 : ℂ) * (compSign b : ℂ) := by
  unfold onePoint
  rw [compKernel_apply]
  simp only [Fin.prod_univ_one, linForm, LinearMap.coe_mk, AddHom.coe_mk, pseudoscalar, zero_add,
    mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- One-point componentwise-cancellation witness in the all-arity two-component Euclidean model
(`compKernel`, `avgKernel`, satisfying `Fields.Euclidean`, the `Fields.Scaling.improper` clause,
and the `accessible`/`support`/`continuous`/`readable`/`preserves` clauses, without instantiating
the remaining `Vacua.Decomposes` or `Fields.Scaling` clauses): for any improper `s : EuPin`
(`¬ s.IsRotation`) and any `x : E4`, `pseudoscalar := (0, 1)` satisfies
`pinFields.action s pseudoscalar = -pseudoscalar`; the two Euclidean components
`compKernel true` and `compKernel false` have nonzero one-point values `+3/2` and `-3/2`
(breaking componentwise `s`-covariance in both components), their `EuPin`-covariant average
`avgKernel` and `fairBoolMeasure` mean both equal `0`, and the component one-point values have
`fairBoolMeasure` second absolute moment
`(∫ b, ‖onePoint (compKernel b) x pseudoscalar‖ ^ 2 ∂fairBoolMeasure) = 9 / 4`. -/
theorem two_component_all_arity_nonvacuity_witness (s : EuPin) (hs : ¬ s.IsRotation) (x : E4) :
    pinFields.action s pseudoscalar = -pseudoscalar ∧
    onePoint (compKernel true) x pseudoscalar = 3 / 2 ∧
    onePoint (compKernel false) x pseudoscalar = -(3 / 2) ∧
    onePoint avgKernel x pseudoscalar = 0 ∧
    (∫ b, onePoint (compKernel b) x pseudoscalar ∂fairBoolMeasure) = 0 ∧
    (∫ b, ‖onePoint (compKernel b) x pseudoscalar‖ ^ 2 ∂fairBoolMeasure) = 9 / 4 ∧
    (∀ b : Bool,
      onePoint (compKernel b) (Ortho.move s.coord x) (pinFields.action s pseudoscalar) ≠
        onePoint (compKernel b) x pseudoscalar) := by
  have hsign : pinSign s = -1 := pinSign_eq_neg_one_of_not_isRotation hs
  have hv : pinFields.action s pseudoscalar = -pseudoscalar := by
    change ((0 : ℂ), (pinSign s : ℂ) * (1 : ℂ)) = (-(0 : ℂ), -(1 : ℂ))
    rw [hsign]
    simp
  have htrue : onePoint (compKernel true) x pseudoscalar = 3 / 2 := by
    rw [onePoint_compKernel_pseudoscalar]
    simp [compSign]
  have hfalse : onePoint (compKernel false) x pseudoscalar = -(3 / 2) := by
    rw [onePoint_compKernel_pseudoscalar]
    simp [compSign]
  have havg : onePoint avgKernel x pseudoscalar = 0 := by
    change (1 / 2 : ℂ) * onePoint (compKernel false) x pseudoscalar +
        (1 / 2 : ℂ) * onePoint (compKernel true) x pseudoscalar = 0
    rw [hfalse, htrue]
    ring
  have hmean : (∫ b, onePoint (compKernel b) x pseudoscalar ∂fairBoolMeasure) = 0 := by
    have hpres := (avgKernel_preserves_all_arities 1 (points fun _ => x) (fun _ => pseudoscalar)).2.2.2.2
    exact hpres.symm.trans havg
  have hsec : (∫ b, ‖onePoint (compKernel b) x pseudoscalar‖ ^ 2 ∂fairBoolMeasure) = 9 / 4 := by
    obtain ⟨hprob, _, _, _, _, _⟩ := average_does_not_determine_components_example
    haveI : IsProbabilityMeasure fairBoolMeasure := hprob
    have hconst :
        (fun b : Bool => ‖onePoint (compKernel b) x pseudoscalar‖ ^ 2) = fun _ => (9 / 4 : ℝ) := by
      funext b
      cases b
      · rw [hfalse]
        have hn : ‖(-(3 / 2 : ℂ))‖ = 3 / 2 := by norm_num
        rw [hn]
        norm_num
      · rw [htrue]
        have hn : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
        rw [hn]
        norm_num
    rw [hconst, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hfail : ∀ b : Bool,
      onePoint (compKernel b) (Ortho.move s.coord x) (pinFields.action s pseudoscalar) ≠
        onePoint (compKernel b) x pseudoscalar := by
    intro b heq
    rw [hv, onePoint_neg, onePoint_eq_origin (compKernel_euclidean b),
      onePoint_eq_origin (compKernel_euclidean b) x] at heq
    have hz : onePoint (compKernel b) 0 pseudoscalar = 0 := neg_eq_self.mp heq
    cases b
    · rw [onePoint_compKernel_pseudoscalar] at hz
      norm_num [compSign] at hz
    · rw [onePoint_compKernel_pseudoscalar] at hz
      norm_num [compSign] at hz
  exact ⟨hv, htrue, hfalse, havg, hmean, hsec, hfail⟩

def reviewSources : LeanProvenance where
  localDecl := ``two_component_all_arity_nonvacuity_witness
  sources := [
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Scaling.improper },
    { moduleName := `YM.Massive.Target.Covers, declaration := ``EuPin.IsRotation },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``Vacua.Decomposes },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``Vacua.Decomposes.euclidean },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``Vacua.Decomposes.preserves }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_18
