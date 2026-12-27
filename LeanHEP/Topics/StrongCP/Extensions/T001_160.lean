/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Curvature of the two centred BPST potentials

We use the potential and the two symbols of Ai:2020ptm (arXiv:2001.07152v5),
`CPlimits.tex` L488–510, registry entry `Ai:2020ptm#EQ-20`. In Lean the four
coordinates are numbered from zero. The first three are spatial. We choose
ε₀₁₂₃ = +1 and take `true` for the printed η, `false` for its barred partner.

Writing `E` for either symbol, the source conventions `D = ∂ - i A` and
`[Tᵃ,Tᵇ] = i εᵃᵇᶜ Tᶜ` give a positive bracket term in the real component
curvature. For size ρ > 0 its value is −4ρ² E / (|x|² + ρ²)². Hence the
unbarred potential gives a self-dual field and the barred potential gives an
anti-self-dual field. The text assigns them winding numbers +1 and −1,
respectively (L499, L509–510). The pointwise contraction of each colour
component with its dual has the corresponding strict sign. Computing the integrated charge is the subject of T001-161.

Keeping the same potential and reversing just the bracket sign changes the
classification. At the centre the bracket vanishes. At every other point
both Hodge components are present for each colour separately.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_160

/-- Sign of the last coordinate in the two orientations. -/
def mixedSign (s : Bool) : ℝ := if s then 1 else -1

/-- The nonzero entries are the six permutations of the ordered spatial basis. -/
def spatialEntry : ℕ → ℕ → ℕ → ℝ
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0

/-- Spatial Levi-Civita tensor with positive entry on the ordered basis. -/
def epsilon3 (a b d : Fin 3) : ℝ := spatialEntry a.val b.val d.val

/-- Four-dimensional orientation, with ε₀₁₂₃ = +1. -/
def epsilon4 (i j k l : Fin 4) : ℝ :=
  match i.val, j.val, k.val, l.val with
  | 3, b, c, d => -spatialEntry b c d
  | a, 3, c, d => spatialEntry a c d
  | a, b, 3, d => -spatialEntry a b d
  | a, b, c, 3 => spatialEntry a b c
  | _, _, _, _ => 0

/-- The two printed symbols agree on spatial pairs and differ in their mixed entries. -/
def symbol (s : Bool) (a : Fin 3) (i j : Fin 4) : ℝ :=
  match i.val, j.val with
  | 3, 3 => 0
  | 3, j => if a.val = j then -mixedSign s else 0
  | i, 3 => if a.val = i then mixedSign s else 0
  | i, j => spatialEntry a.val i j

/-- Euclidean Hodge dual of a two-form for the chosen orientation. -/
noncomputable def hodge (T : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  (1 / 2) * ∑ k, ∑ l, epsilon4 i j k l * T k l

/-- Squared Euclidean radius. -/
def normSq (x : Fin 4 → ℝ) : ℝ := ∑ k, x k ^ 2

/-- Contraction of one coefficient row with a coordinate vector. -/
def rowEval (u x : Fin 4 → ℝ) : ℝ := ∑ k, u k * x k

/-- The linear numerator of a potential component, without its factor of two. -/
def symbolRow (s : Bool) (a : Fin 3) (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  rowEval (symbol s a i) x

/-- Antisymmetric product of the contracted row with the radius vector. -/
def radialTerm (s : Bool) (a : Fin 3) (i j : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  symbolRow s a i x * x j - symbolRow s a j x * x i

/-- Contraction of two linear numerators with the SU(2) structure constants. -/
def bracketNumerator (s : Bool) (a : Fin 3) (i j : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  ∑ b, ∑ d, epsilon3 a b d * symbolRow s b i x * symbolRow s d j x

set_option maxHeartbeats 0 in
theorem symbol_skew (s : Bool) (a : Fin 3) (i j : Fin 4) :
    symbol s a i j = -symbol s a j i := by
  cases s <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [symbol, mixedSign, spatialEntry, Fin.isValue]

set_option maxHeartbeats 0 in
theorem hodge_symbol (s : Bool) (a : Fin 3) (i j : Fin 4) :
    hodge (symbol s a) i j = mixedSign s * symbol s a i j := by
  cases s <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [hodge, Fin.sum_univ_four, symbol, mixedSign, epsilon4, spatialEntry, Fin.isValue]

set_option maxHeartbeats 0 in
theorem contraction_identity (s : Bool) (a : Fin 3) (i j : Fin 4) (x : Fin 4 → ℝ) :
    radialTerm s a i j x + bracketNumerator s a i j x = normSq x * symbol s a i j := by
  cases s <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [radialTerm, bracketNumerator, normSq, symbolRow, rowEval, Fin.sum_univ_three, Fin.sum_univ_four,
      epsilon3, symbol, mixedSign, spatialEntry, Fin.isValue] <;> ring

set_option maxHeartbeats 0 in
theorem hodge_bracketNumerator (s : Bool) (a : Fin 3) (i j : Fin 4) (x : Fin 4 → ℝ) :
    hodge (fun k l => bracketNumerator s a k l x) i j = mixedSign s * radialTerm s a i j x := by
  cases s <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [hodge, epsilon4, Fin.sum_univ_four, spatialEntry, Fin.isValue] <;>
    norm_num [bracketNumerator, radialTerm, symbolRow, rowEval, Fin.sum_univ_three, Fin.sum_univ_four,
      epsilon3, symbol, mixedSign, spatialEntry, Fin.isValue] <;> ring

set_option maxHeartbeats 0 in
/-- The squared length of the three off-diagonal entries in the first row. -/
theorem duality_defect_first_row_sq (s : Bool) (a : Fin 3) (x : Fin 4 → ℝ) :
    (radialTerm s a 0 1 x - bracketNumerator s a 0 1 x)^2 +
    (radialTerm s a 0 2 x - bracketNumerator s a 0 2 x)^2 +
    (radialTerm s a 0 3 x - bracketNumerator s a 0 3 x)^2 = (normSq x)^2 := by
  cases s <;> fin_cases a <;>
    simp only [radialTerm, bracketNumerator, normSq, symbolRow, rowEval, Fin.sum_univ_three, Fin.sum_univ_four] <;>
    norm_num [epsilon3, symbol, mixedSign, spatialEntry] <;> ring

theorem eq_zero_of_radial_eq_bracket (s : Bool) (a : Fin 3) (x : Fin 4 → ℝ)
    (h : ∀ i j, radialTerm s a i j x = bracketNumerator s a i j x) : x = 0 := by
  have hsq : (normSq x)^2 = 0 := by simpa [h] using (duality_defect_first_row_sq s a x).symm
  have hq : normSq x = 0 := sq_eq_zero_iff.mp hsq
  funext i
  exact (Finset.sum_sq_eq_zero_iff Finset.univ x).1 hq i (Finset.mem_univ i)

/-! ## Coordinate derivatives and field strength -/

/-- The scalar component associated to any fixed coefficient row. -/
def rowPotential (u : Fin 4 → ℝ) (r : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  2 * rowEval u x / (normSq x + r ^ 2)

theorem rowPotential_hasDerivAt (u x : Fin 4 → ℝ) (r : ℝ) (hr : 0 < r) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => rowPotential u r (x + t • Pi.single i 1))
      ((2 * u i * (normSq x + r ^ 2) - 2 * rowEval u x * (2 * x i)) /
        (normSq x + r ^ 2) ^ 2) 0 := by
  let e : Fin 4 → ℝ := Pi.single i 1
  have hc (k : Fin 4) : HasDerivAt (fun t : ℝ => (x + t • e) k) (e k) 0 := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (e k)).const_add (x k))
  have hb : HasDerivAt (fun t : ℝ => rowEval u (x + t • e)) (u i) 0 := by
    have H := HasDerivAt.fun_sum (u := Finset.univ)
      (fun (k : Fin 4) _ => (hc k).const_mul (u k))
    simpa [rowEval, e, Pi.single_apply, mul_ite] using H
  have hq : HasDerivAt (fun t : ℝ => normSq (x + t • e)) (2 * x i) 0 := by
    have H := HasDerivAt.fun_sum (u := Finset.univ)
      (fun (k : Fin 4) _ => (hc k).fun_pow 2)
    simpa [normSq, e, Pi.single_apply, mul_ite] using H
  have hn : 0 ≤ normSq x := Finset.sum_nonneg fun k _ => sq_nonneg (x k)
  have hd : normSq (x + (0 : ℝ) • e) + r ^ 2 ≠ 0 := by
    simpa using (add_pos_of_nonneg_of_pos hn (sq_pos_of_pos hr)).ne'
  simpa [rowPotential, e] using
    (hb.const_mul 2).fun_div (hq.add_const (r ^ 2)) hd

theorem rowPotential_partial (u x : Fin 4 → ℝ) (r : ℝ) (hr : 0 < r) (i : Fin 4) :
    deriv (fun t : ℝ => rowPotential u r (x + t • Pi.single i 1)) 0 =
      (2 * u i * (normSq x + r ^ 2) - 2 * rowEval u x * (2 * x i)) /
        (normSq x + r ^ 2) ^ 2 :=
  (rowPotential_hasDerivAt u x r hr i).deriv

/-- With Hermitian generators and `D = ∂ - i A`, a generator bracket
`[u,v] = i w` contributes `-i w` to the bracket in the covariant derivative.
Thus factoring out `-i` gives the positive structure-constant term. -/
theorem covariant_generator_bracket {R : Type*} [Ring R] [Algebra ℂ R]
    (u v w : R) (h : u * v - v * u = Complex.I • w) :
    ((-Complex.I) • u) * ((-Complex.I) • v) -
      ((-Complex.I) • v) * ((-Complex.I) • u) = (-Complex.I) • w := by
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub, h, smul_smul]
  norm_num

/-- Components of the potential in Ai:2020ptm#EQ-20, with the centre at zero. -/
def potential (s : Bool) (ρ : ℝ) (a : Fin 3) (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  rowPotential (symbol s a i) ρ x

/-- Coordinate derivative minus the transposed derivative, plus a signed Lie bracket.
The source convention has `c = 1`. -/
def curvature (s : Bool) (c ρ : ℝ) (x : Fin 4 → ℝ) (a : Fin 3) (i j : Fin 4) : ℝ :=
  deriv (fun t : ℝ => potential s ρ a j (x + t • Pi.single i 1)) 0 -
    deriv (fun t : ℝ => potential s ρ a i (x + t • Pi.single j 1)) 0 +
    c * ∑ b, ∑ d, epsilon3 a b d * potential s ρ b i x * potential s ρ d j x

theorem denom_pos (x : Fin 4 → ℝ) {ρ : ℝ} (hρ : 0 < ρ) : 0 < normSq x + ρ ^ 2 :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => sq_nonneg (x k)) (sq_pos_of_pos hρ)

theorem bracket_eq (s : Bool) (ρ : ℝ) (x : Fin 4 → ℝ) (a : Fin 3) (i j : Fin 4) :
    (∑ b, ∑ d, epsilon3 a b d * potential s ρ b i x * potential s ρ d j x) =
      (4 / (normSq x + ρ ^ 2) ^ 2) * bracketNumerator s a i j x := by
  unfold bracketNumerator
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  change _ * (2 * symbolRow s b i x / (normSq x + ρ ^ 2)) * (2 * symbolRow s d j x / (normSq x + ρ ^ 2)) = _
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- Pointwise field strength for positive size, either symbol and any bracket coefficient. -/
theorem curvature_eq (s : Bool) (c ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ)
    (a : Fin 3) (i j : Fin 4) :
    curvature s c ρ x a i j = (-4 * ρ ^ 2 / (normSq x + ρ ^ 2) ^ 2) * symbol s a i j +
      (4 * (c - 1) / (normSq x + ρ ^ 2) ^ 2) * bracketNumerator s a i j x := by
  rw [curvature, bracket_eq]
  unfold potential
  rw [rowPotential_partial _ _ _ hρ, rowPotential_partial _ _ _ hρ]
  change (2 * symbol s a j i * (normSq x + ρ ^ 2) - 2 * symbolRow s a j x * (2 * x i)) / _ -
    (2 * symbol s a i j * (normSq x + ρ ^ 2) - 2 * symbolRow s a i x * (2 * x j)) / _ + _ = _
  rw [symbol_skew s a j i]
  have h : bracketNumerator s a i j x = normSq x * symbol s a i j - radialTerm s a i j x := by
    linarith only [contraction_identity s a i j x]
  rw [h]
  unfold radialTerm
  field_simp [(denom_pos x hρ).ne']
  ring

/-- For positive size and the source covariant derivative, the nonlinear term
cancels the angular dependence in the numerator. -/
theorem source_curvature (s : Bool) (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ)
    (a : Fin 3) (i j : Fin 4) :
    curvature s 1 ρ x a i j = (-4 * ρ ^ 2 / (normSq x + ρ ^ 2) ^ 2) * symbol s a i j := by
  simp [curvature_eq s 1 ρ hρ]

/-! ## Hodge classification -/

theorem hodge_linear (F G : Fin 4 → Fin 4 → ℝ) (u v : ℝ) (i j : Fin 4) :
    hodge (fun k l => u * F k l + v * G k l) i j =
      u * hodge F i j + v * hodge G i j := by
  have distribute (k l : Fin 4) :
      epsilon4 i j k l * (u * F k l + v * G k l) =
        u * (epsilon4 i j k l * F k l) + v * (epsilon4 i j k l * G k l) := by ring
  unfold hodge
  simp only [distribute, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem hodge_curvature (s : Bool) (c ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ)
    (a : Fin 3) (i j : Fin 4) :
    hodge (curvature s c ρ x a) i j =
      (-4 * ρ ^ 2 / (normSq x + ρ ^ 2) ^ 2) * (mixedSign s * symbol s a i j) +
      (4 * (c - 1) / (normSq x + ρ ^ 2) ^ 2) * (mixedSign s * radialTerm s a i j x) := by
  have heq := funext fun k => funext (curvature_eq s c ρ hρ x a k)
  rw [heq, hodge_linear (symbol s a) (fun k l => bracketNumerator s a k l x), hodge_symbol, hodge_bracketNumerator]

/-- Equality with the signed Euclidean Hodge dual, tested on all components. -/
def HasDuality (e : ℝ) (F : Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ i j, hodge F i j = e * F i j

/-- For positive size and the source bracket sign, the unbarred field is self-dual and the
barred field is anti-self-dual for the orientation ε₁₂₃₄ = +1. -/
theorem source_duality (s : Bool) (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ) (a : Fin 3) :
    HasDuality (mixedSign s) (curvature s 1 ρ x a) := by
  intro i j
  rw [hodge_curvature s 1 ρ hρ, source_curvature s ρ hρ]
  ring

theorem flip_difference (s : Bool) (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ)
    (a : Fin 3) (i j : Fin 4) :
    mixedSign s * hodge (curvature s (-1) ρ x a) i j - curvature s (-1) ρ x a i j =
      (-8 / (normSq x + ρ ^ 2) ^ 2) * (radialTerm s a i j x - bracketNumerator s a i j x) := by
  rw [hodge_curvature s (-1) ρ hρ, curvature_eq s (-1) ρ hρ]
  cases s <;> simp only [mixedSign, Bool.false_eq_true, ite_false, ite_true] <;> ring

theorem flip_sum (s : Bool) (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ)
    (a : Fin 3) (i j : Fin 4) :
    mixedSign s * hodge (curvature s (-1) ρ x a) i j + curvature s (-1) ρ x a i j =
      (-8 / (normSq x + ρ ^ 2)) * symbol s a i j := by
  rw [hodge_curvature s (-1) ρ hρ, curvature_eq s (-1) ρ hρ]
  calc
    _ = (-8 / (normSq x + ρ ^ 2) ^ 2) * (ρ ^ 2 * symbol s a i j +
          (radialTerm s a i j x + bracketNumerator s a i j x)) := by
            cases s <;> simp only [mixedSign, Bool.false_eq_true, ite_false, ite_true] <;> ring
    _ = _ := by rw [contraction_identity]; field_simp [(denom_pos x hρ).ne']; ring

theorem mixedSign_cancel (s : Bool) (z : ℝ) : mixedSign s * (mixedSign s * z) = z := by
  cases s <;> simp [mixedSign]

theorem symbol_mixed (s : Bool) (a : Fin 3) : symbol s a a.castSucc 3 = mixedSign s := by
  fin_cases a <;> rfl

/-- For positive size, the source curvature has a nonzero mixed component for each colour. -/
theorem source_mixed_ne_zero (s : Bool) (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ) (a : Fin 3) :
    curvature s 1 ρ x a a.castSucc 3 ≠ 0 := by
  rw [source_curvature s ρ hρ, symbol_mixed]
  have hs : mixedSign s ≠ 0 := by cases s <;> norm_num [mixedSign]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hρ.ne'))
    (pow_ne_zero _ (denom_pos x hρ).ne')) hs

/-- For positive size and the sign-reversed bracket, no point has the opposite Hodge duality. -/
theorem flipped_not_opposite (s : Bool) (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ) (a : Fin 3) :
    ¬ HasDuality (-mixedSign s) (curvature s (-1) ρ x a) := by
  intro h
  have heq := flip_sum s ρ hρ x a a.castSucc 3
  rw [h, neg_mul, mul_neg, mixedSign_cancel, neg_add_cancel, symbol_mixed] at heq
  have hn : mixedSign s ≠ 0 := by cases s <;> norm_num [mixedSign]
  exact (mul_ne_zero (div_ne_zero (by norm_num) (denom_pos x hρ).ne') hn) heq.symm

/-- For positive size and the negative bracket sign, each colour has the original
symbol's duality exactly at the centre, for both choices of symbol. -/
theorem flipped_duality_iff (s : Bool) (ρ : ℝ) (hρ : 0 < ρ) (x : Fin 4 → ℝ) (a : Fin 3) :
    HasDuality (mixedSign s) (curvature s (-1) ρ x a) ↔ x = 0 := by
  constructor
  · intro h
    apply eq_zero_of_radial_eq_bracket s a x
    intro i j
    have heq := flip_difference s ρ hρ x a i j
    rw [h, mixedSign_cancel, sub_self] at heq
    have hn : (-8 / (normSq x + ρ ^ 2) ^ 2) ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero _ (denom_pos x hρ).ne')
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq.symm).resolve_left hn)
  · rintro rfl i j
    have heq := flip_difference s ρ hρ 0 a i j
    simp only [radialTerm, bracketNumerator, symbolRow, rowEval, Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_self] at heq
    have hh := congrArg (mixedSign s * ·) (sub_eq_zero.mp heq)
    exact (mixedSign_cancel s _).symm.trans hh

/-- For positive size and the source bracket sign, the pointwise contraction with the dual
has the sign assigned to the corresponding winding sector for each colour separately. -/
theorem signed_dual_contraction_pos (s : Bool) (ρ : ℝ) (hρ : 0 < ρ)
    (x : Fin 4 → ℝ) (a : Fin 3) :
    0 < mixedSign s * ∑ i, ∑ j, curvature s 1 ρ x a i j * hodge (curvature s 1 ρ x a) i j := by
  let F := curvature s 1 ρ x a
  change 0 < mixedSign s * ∑ i, ∑ j, F i j * hodge F i j
  have he (i j : Fin 4) : hodge F i j = mixedSign s * F i j := source_duality s ρ hρ x a i j
  have hc : F a.castSucc 3 ≠ 0 := source_mixed_ne_zero s ρ hρ x a
  have hpos : 0 < ∑ i, ∑ j, F i j ^ 2 := by
    apply Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (F i j))
    exact ⟨a.castSucc, Finset.mem_univ _, Finset.sum_pos' (fun j _ => sq_nonneg (F a.castSucc j))
      ⟨3, Finset.mem_univ _, sq_pos_of_ne_zero hc⟩⟩
  have hsquare (i j : Fin 4) : mixedSign s * (F i j * hodge F i j) = F i j ^ 2 := by
    rw [he]
    cases s <;> simp [mixedSign, pow_two]
  simpa only [Finset.mul_sum, hsquare] using hpos

/-- Curvature derived from the source potential, with the printed generator convention. -/
def source_curvature_provenance : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-20"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_160.source_curvature"
  kind := .equation
  source := { inspireKey := "Ai:2020ptm", arxivEprint := "2001.07152v5",
              file := "CPlimits.tex", lineStart := 500, lineEnd := 510,
              latexLabel := some "A:antiinstanton" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_160
