/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_17

/-!
# R002-17: Certification witness for T002-17 (sign of time-reflection-odd two-point function)

Audits `LeanHEP.Topics.ContinuumQCD.ReflectionOdd` (`T002_17.lean`):
1. `oddKernel_euclidean`: constructs a concrete nontrivial `YM.Massive.Fields` (`oddFields`,
   with `W := ℂ × ℂ`, `unit := (1, 0)`, and conjugate-linear `adj _ (a, b) = (star a, -star b)`)
   together with a kernel `oddKernel` satisfying ALL 13 fields of `YM.Massive.Fields.Euclidean`
   (including `rp`, `faithful`, `translation`, `rotation`, `conjugate`, `parity`, `swap`, `empty`,
   `unit`, `smooth`, `capped`, `derivatives`, and `bounded` (`Slabs`)).
2. `oddField_instantiates_T002_17`: witnesses the nonzero time-reflection-odd insertion
   `oddField := (0, 1) : oddFields.W` (`oddFields.adj timeAxis oddField = -oddField`,
   `oddField ≠ 0`), proving non-vacuity of `reflected_nonpos`, `time_nonpos`, `rotated_nonpos`,
   `exists_time_neg`, and `not_ae_nonneg`, with exact evaluation
   `∀ p : Points 2, oddKernel 2 p ![oddField, oddField] = -1`.
3. `evenField_shows_hv_nonredundant`: on the same Euclidean kernel `oddKernel`, the nonzero
   time-reflection-even insertion `evenField := (0, Complex.I)` satisfies
   `oddFields.adj timeAxis evenField = evenField`, `oddKernel 2 p ![evenField, evenField] = 1 > 0`,
   and `∀ᵐ x ∂(volume.restrict ContactMass.punctured), 0 ≤ (oddKernel 2 (points ![0, x]) ![evenField, evenField]).re`,
   confirming that `hv : F.adj timeAxis v = -v` is non-redundant across all sign theorems.
4. `zeroField_shows_hn_nonredundant`: at `v = 0`, `oddFields.adj timeAxis 0 = -0` holds while
   `oddKernel 2 p ![0, 0] = 0`, so both `exists_time_neg` and `not_ae_nonneg` fail without
   `hn : v ≠ 0`.

- **Reviewed Task:** `T002-17`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_17

open YM YM.Massive YM.Massive.Fields MeasureTheory Set
open LeanHEP.Topics.ContinuumQCD.ReflectionOdd
open scoped ComplexOrder BigOperators

/-- Conjugate-linear reflection on `ℂ × ℂ` fixing the first slot and negating the second
on real elements: `(a, b) ↦ (star a, -star b)`. -/
noncomputable def oddAdj : (ℂ × ℂ) ≃ₛₗ[starRingEnd ℂ] (ℂ × ℂ) where
  toFun w := (star w.1, -star w.2)
  invFun w := (star w.1, -star w.2)
  map_add' x y := by
    ext <;> simp [add_comm]
  map_smul' c x := by
    ext <;> simp [mul_neg]
  left_inv x := by
    ext <;> simp
  right_inv x := by
    ext <;> simp

/-- Concrete `YM.Massive.Fields` with `W := ℂ × ℂ`, unit `(1, 0)`, and reflection `oddAdj`. -/
noncomputable def oddFields : Fields where
  W := ℂ × ℂ
  level _ := ⊤
  quotient _ _ := 0
  unit := (1, 0)
  adj _ := oddAdj
  parity := LinearEquiv.refl ℂ (ℂ × ℂ)
  charge := LinearEquiv.refl ℂ (ℂ × ℂ)
  flavor := 1
  action := 1
  partialD _ := 0
  lie _ := 0

/-- Linear form `(a, b) ↦ a + i b` on `ℂ × ℂ`. -/
noncomputable def phiPlus : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun w := w.1 + Complex.I * w.2
  map_add' x y := by simp [mul_add]; ring
  map_smul' c x := by simp; ring

/-- Linear form `(a, b) ↦ a - i b` on `ℂ × ℂ`. -/
noncomputable def phiMinus : (ℂ × ℂ) →ₗ[ℂ] ℂ where
  toFun w := w.1 - Complex.I * w.2
  map_add' x y := by simp [mul_add]; ring
  map_smul' c x := by simp; ring

lemma phiPlus_adj (w : ℂ × ℂ) : phiPlus (oddAdj w) = star (phiPlus w) := by
  simp [phiPlus, oddAdj, mul_neg]

lemma phiMinus_adj (w : ℂ × ℂ) : phiMinus (oddAdj w) = star (phiMinus w) := by
  simp [phiMinus, oddAdj, mul_neg, sub_eq_add_neg]

lemma norm_phiPlus_le (w : ℂ × ℂ) (hw : ‖w‖ ≤ 1) : ‖phiPlus w‖ ≤ 2 := by
  have h1 : ‖w.1‖ ≤ 1 := (le_max_left _ _).trans hw
  have h2 : ‖w.2‖ ≤ 1 := (le_max_right _ _).trans hw
  calc
    ‖w.1 + Complex.I * w.2‖ ≤ ‖w.1‖ + ‖Complex.I * w.2‖ := norm_add_le _ _
    _ = ‖w.1‖ + ‖w.2‖ := by simp
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

lemma norm_phiMinus_le (w : ℂ × ℂ) (hw : ‖w‖ ≤ 1) : ‖phiMinus w‖ ≤ 2 := by
  have h1 : ‖w.1‖ ≤ 1 := (le_max_left _ _).trans hw
  have h2 : ‖w.2‖ ≤ 1 := (le_max_right _ _).trans hw
  calc
    ‖w.1 - Complex.I * w.2‖ ≤ ‖w.1‖ + ‖Complex.I * w.2‖ := norm_sub_le _ _
    _ = ‖w.1‖ + ‖w.2‖ := by simp
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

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

/-- Position-independent two-point-mass Euclidean kernel on `oddFields`:
`S n _ u = (1 / 2) * (∏ k, ((u k).1 + i * (u k).2)) + (1 / 2) * (∏ k, ((u k).1 - i * (u k).2))`. -/
noncomputable def oddKernel : oddFields.Kernel :=
  fun n _ => ((1 / 2 : ℂ) • prodMap phiPlus n) + ((1 / 2 : ℂ) • prodMap phiMinus n)

lemma oddKernel_apply (n : ℕ) (p : Points n) (u : Fin n → ℂ × ℂ) :
    oddKernel n p u =
      (1 / 2 : ℂ) * (∏ i : Fin n, phiPlus (u i)) +
        (1 / 2 : ℂ) * (∏ i : Fin n, phiMinus (u i)) :=
  rfl

noncomputable def wordProd (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ) (l : Placements oddFields) : ℂ :=
  (l.map fun x => φ x.2).prod

lemma fin_prod_eq_wordProd (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ) (l : Placements oddFields) :
    (∏ i : Fin l.length, φ (l.get i).2) = wordProd φ l := by
  induction l with
  | nil => simp [wordProd]
  | cons a t ih =>
    change (∏ i : Fin (t.length + 1), φ ((a :: t).get i).2) = wordProd φ (a :: t)
    rw [Fin.prod_univ_succ]
    simp only [List.get_eq_getElem]
    simpa [wordProd, List.map_cons, List.prod_cons] using congrArg (φ a.2 * ·) ih

lemma pointMoment_oddKernel (l : Placements oddFields) :
    pointMoment oddKernel l =
      (1 / 2 : ℂ) * wordProd phiPlus l + (1 / 2 : ℂ) * wordProd phiMinus l := by
  change oddKernel l.length (located l) (fun i => (l.get i).2) = _
  rw [oddKernel_apply, fin_prod_eq_wordProd, fin_prod_eq_wordProd]

lemma wordProd_append (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ) (l₁ l₂ : Placements oddFields) :
    wordProd φ (l₁ ++ l₂) = wordProd φ l₁ * wordProd φ l₂ := by
  simp [wordProd, List.map_append, List.prod_append]

lemma wordProd_reflect_plus (a : Axis) (l : Placements oddFields) :
    wordProd phiPlus (reflect a l) = star (wordProd phiPlus l) := by
  induction l with
  | nil => simp [wordProd, reflect]
  | cons x t ih =>
    have hstep :
        reflect a (x :: t) =
          reflect a t ++ ([(Ortho.move (Signed.reflect a) x.1, oddFields.adj a x.2)] :
            Placements oddFields) := by
      simp [reflect]
    have hadj : oddFields.adj a x.2 = oddAdj x.2 := rfl
    rw [hstep, wordProd_append, ih]
    simp only [wordProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hadj, phiPlus_adj, star_mul]

lemma wordProd_reflect_minus (a : Axis) (l : Placements oddFields) :
    wordProd phiMinus (reflect a l) = star (wordProd phiMinus l) := by
  induction l with
  | nil => simp [wordProd, reflect]
  | cons x t ih =>
    have hstep :
        reflect a (x :: t) =
          reflect a t ++ ([(Ortho.move (Signed.reflect a) x.1, oddFields.adj a x.2)] :
            Placements oddFields) := by
      simp [reflect]
    have hadj : oddFields.adj a x.2 = oddAdj x.2 := rfl
    rw [hstep, wordProd_append, ih]
    simp only [wordProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      hadj, phiMinus_adj, star_mul]

lemma wordProd_prepend (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ) (a : Axis) (d : ℝ)
    (p q : Placements oddFields) :
    wordProd φ (prepend a d p q) = wordProd φ p * wordProd φ q := by
  simp [prepend, wordProd, List.map_append, List.map_map, Function.comp_def, List.prod_append]

lemma star_mul_self_eq_normSq (z : ℂ) :
    star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

lemma gram_oddKernel (a : Axis) {n : ℕ} (l : Fin n → Placements oddFields)
    (u : Fin n → ℂ) :
    gram oddKernel a l u =
      ((1 / 2 * Complex.normSq (∑ i, u i * wordProd phiPlus (l i)) +
        1 / 2 * Complex.normSq (∑ i, u i * wordProd phiMinus (l i)) : ℝ) : ℂ) := by
  set Splus : ℂ := ∑ i, u i * wordProd phiPlus (l i)
  set Sminus : ℂ := ∑ i, u i * wordProd phiMinus (l i)
  have hgram : gram oddKernel a l u =
      (1 / 2 : ℂ) * (star Splus * Splus) + (1 / 2 : ℂ) * (star Sminus * Sminus) := by
    have hexpand (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ) :
        star (∑ i, u i * wordProd φ (l i)) * (∑ j, u j * wordProd φ (l j)) =
          ∑ i, ∑ j, star (u i) * (star (wordProd φ (l i)) * wordProd φ (l j)) * u j := by
      rw [star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [star_mul]
      ring
    rw [hexpand phiPlus, hexpand phiMinus]
    simp only [gram, pointMoment_oddKernel, wordProd_append, wordProd_reflect_plus,
      wordProd_reflect_minus, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hgram, star_mul_self_eq_normSq Splus, star_mul_self_eq_normSq Sminus]
  push_cast
  ring

lemma normSq_wordProd_le (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ)
    (hφ : ∀ w : ℂ × ℂ, ‖w‖ ≤ 1 → ‖φ w‖ ≤ 2)
    (p : Placements oddFields) (hp : ∀ x ∈ p, ‖x.2‖ ≤ 1) :
    Complex.normSq (wordProd φ p) ≤ ((2 : ℝ) ^ p.length) ^ 2 := by
  have hnorm : ‖wordProd φ p‖ ≤ (2 : ℝ) ^ p.length := by
    induction p with
    | nil => simp [wordProd]
    | cons x t ih =>
      have hx : ‖φ x.2‖ ≤ 2 := hφ x.2 (hp x (by simp))
      have ht : ‖wordProd φ t‖ ≤ (2 : ℝ) ^ t.length :=
        ih (fun y hy => hp y (by simp [hy]))
      simp only [wordProd, List.map_cons, List.prod_cons, List.length_cons, pow_succ', norm_mul]
      exact mul_le_mul hx ht (norm_nonneg _) (by positivity)
  calc
    Complex.normSq (wordProd φ p) = ‖wordProd φ p‖ ^ 2 := Complex.normSq_eq_norm_sq _
    _ ≤ ((2 : ℝ) ^ p.length) ^ 2 := by
      gcongr

/-- Concrete full non-vacuity witness: `oddKernel` satisfies every axiom of
`YM.Massive.Fields.Euclidean`. -/
theorem oddKernel_euclidean : oddFields.Euclidean oddKernel where
  translation _ _ _ _ _ := rfl
  rotation _ _ _ _ _ _ := by
    rfl
  conjugate a l _ := by
    rw [pointMoment_oddKernel, pointMoment_oddKernel, wordProd_reflect_plus,
      wordProd_reflect_minus, star_add, star_mul, star_mul]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf]
    ring
  parity _ _ _ _ := by
    rfl
  swap l r x y _ p q hp hq := by
    cases hpq : (p && q)
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, pointMoment_oddKernel]
      have hcomm (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ) :
          wordProd φ (l ++ x :: y :: r) = wordProd φ (l ++ y :: x :: r) := by
        simp only [wordProd, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        ring
      rw [hcomm phiPlus, hcomm phiMinus]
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
      have hzero (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ) (a : Placements oddFields)
          (hxmem : x ∈ a) : wordProd φ a = 0 := by
        unfold wordProd
        apply List.prod_eq_zero
        exact List.mem_map.mpr ⟨x, hxmem, by rw [hx0]; exact map_zero φ⟩
      rw [pointMoment_oddKernel, pointMoment_oddKernel,
        hzero phiPlus (l ++ x :: y :: r) (by simp),
        hzero phiMinus (l ++ x :: y :: r) (by simp),
        hzero phiPlus (l ++ y :: x :: r) (by simp),
        hzero phiMinus (l ++ y :: x :: r) (by simp)]
      simp
  empty := by
    rw [oddKernel_apply]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    norm_num
  unit n x _ p := by
    rw [oddKernel_apply, oddKernel_apply, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hp1 : phiPlus oddFields.unit = 1 := by simp [phiPlus, oddFields]
    have hm1 : phiMinus oddFields.unit = 1 := by simp [phiMinus, oddFields]
    rw [hp1, hm1, one_mul, one_mul]
  smooth _ _ := contDiffOn_const
  capped n u j := by
    cases j with
    | zero =>
      refine ⟨0, ‖oddKernel n 0 u‖, norm_nonneg _, ?_⟩
      intro r _ _ x _
      simp [oddKernel]
    | succ k =>
      refine ⟨0, 0, le_rfl, ?_⟩
      intro r _ _ x _
      have hzero : iteratedFDeriv ℝ (k + 1) (fun _ : Points n => oddKernel n 0 u) x = 0 :=
        congrFun (iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (oddKernel n 0 u)) x
      change ‖iteratedFDeriv ℝ (k + 1) (fun _ : Points n => oddKernel n 0 u) x‖ ≤ 0 * r⁻¹ ^ 0
      rw [hzero]
      simp
  derivatives n u i x _ a := by
    have hlhs : YM.Analysis.D (Points.direction i a) (fun y => oddKernel n y u) x = 0 := by
      change fderiv ℝ (fun _ : Points n => oddKernel n 0 u) x (Points.direction i a) = 0
      simp
    have hrhs : oddKernel n x (Function.update u i (oddFields.partialD a (u i))) = 0 := by
      have hzero : oddFields.partialD a (u i) = 0 := rfl
      rw [hzero]
      exact (oddKernel n x).map_update_zero u i
    rw [hlhs, hrhs]
  rp a n l _ u := by
    rw [gram_oddKernel]
    rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, Complex.real_le_real]
    have h1 : 0 ≤ Complex.normSq (∑ i, u i * wordProd phiPlus (l i)) := Complex.normSq_nonneg _
    have h2 : 0 ≤ Complex.normSq (∑ i, u i * wordProd phiMinus (l i)) := Complex.normSq_nonneg _
    linarith
  bounded a := by
    refine ⟨fun j D => ⟨0, (2 : ℝ) ^ j, by positivity, ?_⟩⟩
    intro d r _ _ _ p hlen _ hnorm n l _ u
    rw [gram_oddKernel, gram_oddKernel]
    simp only [Function.comp_apply]
    have hscale :
        ∀ (φ : (ℂ × ℂ) →ₗ[ℂ] ℂ),
          Complex.normSq (∑ i, u i * wordProd φ (prepend a d p (l i))) =
            Complex.normSq (wordProd φ p) *
              Complex.normSq (∑ i, u i * wordProd φ (l i)) := by
      intro φ
      have hsum :
          (∑ i, u i * wordProd φ (prepend a d p (l i))) =
            wordProd φ p * (∑ i, u i * wordProd φ (l i)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [wordProd_prepend]
        ring
      rw [hsum, map_mul]
    rw [hscale phiPlus, hscale phiMinus]
    rw [← Complex.ofReal_mul, Complex.real_le_real]
    have hpBound : Complex.normSq (wordProd phiPlus p) ≤ ((2 : ℝ) ^ j) ^ 2 := by
      rw [← hlen]
      exact normSq_wordProd_le phiPlus norm_phiPlus_le p (fun x hx => (hnorm x hx).2)
    have hmBound : Complex.normSq (wordProd phiMinus p) ≤ ((2 : ℝ) ^ j) ^ 2 := by
      rw [← hlen]
      exact normSq_wordProd_le phiMinus norm_phiMinus_le p (fun x hx => (hnorm x hx).2)
    have h1 : 0 ≤ Complex.normSq (∑ i, u i * wordProd phiPlus (l i)) := Complex.normSq_nonneg _
    have h2 : 0 ≤ Complex.normSq (∑ i, u i * wordProd phiMinus (l i)) := Complex.normSq_nonneg _
    have hpow : (((2 : ℝ) ^ j * r⁻¹ ^ 0) ^ 2) = ((2 : ℝ) ^ j) ^ 2 := by simp
    rw [hpow]
    nlinarith
  faithful w hw := by
    refine ⟨1, one_pos, ?_⟩
    have heval :
        oddKernel 2 (points ![0, (1 : ℝ) • basis timeAxis]) ![oddFields.adj timeAxis w, w] =
          ((Complex.normSq w.1 + Complex.normSq w.2 : ℝ) : ℂ) := by
      rw [oddKernel_apply, Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hadj : oddFields.adj timeAxis w = oddAdj w := rfl
      rw [hadj, phiPlus_adj, phiMinus_adj, star_mul_self_eq_normSq, star_mul_self_eq_normSq]
      have hpar :
          Complex.normSq (phiPlus w) + Complex.normSq (phiMinus w) =
            2 * (Complex.normSq w.1 + Complex.normSq w.2) := by
        simp only [phiPlus, phiMinus, LinearMap.coe_mk, AddHom.coe_mk, Complex.normSq_apply,
          Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
        ring
      have hcast :
          (1 / 2 : ℂ) * ((Complex.normSq (phiPlus w) : ℝ) : ℂ) +
              (1 / 2 : ℂ) * ((Complex.normSq (phiMinus w) : ℝ) : ℂ) =
            (((1 / 2 : ℝ) * (Complex.normSq (phiPlus w) + Complex.normSq (phiMinus w)) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, hpar]
      push_cast
      ring
    rw [heval, show (0 : ℂ) = ((0 : ℝ) : ℂ) by rfl, Complex.real_lt_real]
    have hne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · linarith [Complex.normSq_pos.mpr h1, Complex.normSq_nonneg w.2]
    · linarith [Complex.normSq_nonneg w.1, Complex.normSq_pos.mpr h2]

/-- Concrete nonzero time-reflection-odd insertion `(0, 1) : oddFields.W`. -/
def oddField : oddFields.W := (0, 1)

/-- Concrete nonzero time-reflection-even insertion `(0, i) : oddFields.W`. -/
def evenField : oddFields.W := (0, Complex.I)

lemma oddKernel_oddField (p : Points 2) :
    oddKernel 2 p ![oddField, oddField] = -1 := by
  rw [oddKernel_apply, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, phiPlus, phiMinus, LinearMap.coe_mk,
    AddHom.coe_mk, oddField]
  ring_nf
  simp

lemma oddKernel_evenField (p : Points 2) :
    oddKernel 2 p ![evenField, evenField] = 1 := by
  rw [oddKernel_apply, Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, phiPlus, phiMinus, LinearMap.coe_mk,
    AddHom.coe_mk, evenField]
  ring_nf
  simp

/-- Non-vacuity certification witness for all five main theorems of `T002_17`
(`reflected_nonpos`, `time_nonpos`, `rotated_nonpos`, `exists_time_neg`, `not_ae_nonneg`),
instantiated on the concrete Euclidean kernel `oddKernel` and odd insertion `oddField`. -/
theorem oddField_instantiates_T002_17 :
    oddFields.adj timeAxis oddField = -oddField ∧
    oddField ≠ 0 ∧
    (∀ x : E4, 0 < x timeAxis →
      oddKernel 2 (points ![Ortho.move (Signed.reflect timeAxis) x, x]) ![oddField, oddField] ≤ 0) ∧
    (∀ (z : E4) (r : ℝ), 0 < r →
      oddKernel 2 (points ![z, z + r • basis timeAxis]) ![oddField, oddField] ≤ 0) ∧
    (∀ (p : EuPin), p.IsRotation → ∀ (z : E4) (r : ℝ), 0 < r →
      oddKernel 2
        (points ![Ortho.move p.coord z, Ortho.move p.coord (z + r • basis timeAxis)])
        ![oddFields.action p oddField, oddFields.action p oddField] ≤ 0) ∧
    (∃ r : ℝ, 0 < r ∧
      oddKernel 2 (points ![0, r • basis timeAxis]) ![oddField, oddField] < 0) ∧
    (¬ ∀ᵐ x ∂(volume.restrict ContactMass.punctured),
      0 ≤ (oddKernel 2 (points ![0, x]) ![oddField, oddField]).re) ∧
    (∀ p : Points 2, oddKernel 2 p ![oddField, oddField] = -1) := by
  have hv : oddFields.adj timeAxis oddField = -oddField := by
    change (star (0 : ℂ), -star (1 : ℂ)) = (-(0 : ℂ), -(1 : ℂ))
    simp
  have hn : oddField ≠ 0 := by
    intro h
    have h2 : (1 : ℂ) = 0 := congrArg Prod.snd h
    exact one_ne_zero h2
  refine ⟨hv, hn, ?_, ?_, ?_, ?_, ?_, oddKernel_oddField⟩
  · intro x hx
    exact reflected_nonpos oddKernel_euclidean hv x hx
  · intro z r hr
    exact time_nonpos oddKernel_euclidean hv z hr
  · intro p hp z r hr
    exact rotated_nonpos oddKernel_euclidean hv p hp z hr
  · exact exists_time_neg oddKernel_euclidean hv hn
  · exact not_ae_nonneg oddKernel_euclidean hv hn

/-- Non-redundancy of `hv : F.adj timeAxis v = -v`: on the same Euclidean kernel `oddKernel`,
the nonzero even insertion `evenField := (0, i)` satisfies `oddFields.adj timeAxis evenField = evenField`
and has strictly positive two-point value `+1` everywhere, falsifying every sign conclusion
of `T002_17`. -/
theorem evenField_shows_hv_nonredundant :
    oddFields.adj timeAxis evenField = evenField ∧
    oddFields.adj timeAxis evenField ≠ -evenField ∧
    evenField ≠ 0 ∧
    (∀ p : Points 2, oddKernel 2 p ![evenField, evenField] = 1) ∧
    (∀ p : Points 2, ¬ oddKernel 2 p ![evenField, evenField] ≤ 0) ∧
    (∀ᵐ x ∂(volume.restrict ContactMass.punctured),
      0 ≤ (oddKernel 2 (points ![0, x]) ![evenField, evenField]).re) := by
  have heven : oddFields.adj timeAxis evenField = evenField := by
    change (star (0 : ℂ), -star Complex.I) = (0, Complex.I)
    simp
  have hne : evenField ≠ 0 := by
    intro h
    have h2 : Complex.I = 0 := congrArg Prod.snd h
    exact Complex.I_ne_zero h2
  have hnotodd : oddFields.adj timeAxis evenField ≠ -evenField := by
    rw [heven]
    intro h
    have h2 : Complex.I = -Complex.I := congrArg Prod.snd h
    have hI : Complex.I + Complex.I = 0 := by
      calc Complex.I + Complex.I = Complex.I + -Complex.I := by nth_rw 2 [h2]
        _ = 0 := add_neg_cancel _
    have h2I : (2 : ℂ) * Complex.I = 0 := by
      calc (2 : ℂ) * Complex.I = Complex.I + Complex.I := two_mul _
        _ = 0 := hI
    exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left (by norm_num))
  refine ⟨heven, hnotodd, hne, oddKernel_evenField, ?_, ?_⟩
  · intro p hle
    rw [oddKernel_evenField] at hle
    exact (Complex.le_def.mp hle).1.not_gt zero_lt_one
  · exact Filter.Eventually.of_forall fun x => by
      rw [oddKernel_evenField]
      simp

/-- Non-redundancy of `hn : v ≠ 0` in `exists_time_neg` and `not_ae_nonneg`:
at `v = 0`, `oddFields.adj timeAxis 0 = -0` holds while `oddKernel 2 p ![0, 0] = 0`,
so both strict negativity and failure of a.e. non-negativity fail. -/
theorem zeroField_shows_hn_nonredundant :
    oddFields.adj timeAxis (0 : oddFields.W) = -(0 : oddFields.W) ∧
    (∀ p : Points 2, oddKernel 2 p ![0, 0] = 0) ∧
    (¬ ∃ r : ℝ, 0 < r ∧ oddKernel 2 (points ![0, r • basis timeAxis]) ![0, 0] < 0) ∧
    (∀ᵐ x ∂(volume.restrict ContactMass.punctured),
      0 ≤ (oddKernel 2 (points ![0, x]) ![0, 0]).re) := by
  have hzero (p : Points 2) : oddKernel 2 p ![0, 0] = 0 := by
    have hupd : Function.update (![0, 0] : Fin 2 → oddFields.W) 0 0 = ![0, 0] := by
      funext i
      fin_cases i <;> rfl
    rw [← hupd]
    exact (oddKernel 2 p).map_update_zero _ 0
  refine ⟨by simp, hzero, ?_, ?_⟩
  · rintro ⟨r, _, hlt⟩
    rw [hzero] at hlt
    exact lt_irrefl _ hlt
  · exact Filter.Eventually.of_forall fun x => by
      rw [hzero]
      simp

def reviewSources : LeanProvenance where
  localDecl := ``oddField_instantiates_T002_17
  sources := [
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.rp },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.faithful },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.translation },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.rotation },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``Fields.Euclidean.smooth },
    { moduleName := `YM.Space.Orthogonal, declaration := ``Signed.mirrored }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_17
