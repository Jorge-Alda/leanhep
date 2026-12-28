/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_95
import LeanHEP.Topics.StrongCP.Extensions.T001_106
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Massive Dirac Fourier Modes on a 4-Torus Under a Rotated Time Contour (`T001-176`)

First-principles analysis of free massive Dirac Fourier modes with complex mass
`m e^{i α γ⁵} = m_R I_4 + i m_I γ⁵` (`m_R, m_I ∈ ℝ`) on the finite 4-torus
`Torus4 = Fin 4 → AddCircle (2 π)` under time-contour rotation `ϑ ∈ (0, π / 2]`
(and comparison with the real-time Minkowski limit `ϑ = 0` and Feynman `+ i ε`
prescription), linked to `Ai:2020ptm` (`arXiv:2001.07152v5`):
- `Ai:2020ptm#EQ-21` (`CPlimits.tex` L545–562, `Dirac:massive`)
- `Ai:2020ptm#EQ-23` (`CPlimits.tex` L668–695, `eq:eigenv`)
- `Ai:2020ptm#EQ-25` (`CPlimits.tex` L762–800, `eq:Euccontinuum`)
- `Ai:2020ptm#EQ-26` (`CPlimits.tex` L812–835, `eq:Diraccont`)
- `Ai:2020ptm#EQ-36` (`CPlimits.tex` L2441–2474)

Gauge backgrounds and `ℝ⁴` scattering spectral theory stay outside.
Signed-By: @Jorge-Alda | model: gemini-4-neon | effort: high
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_176

open Complex Real Matrix MeasureTheory Filter Topology Set Finset AddCircle
open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

/-! ## Section 0: Minkowski & Euclidean Clifford Matrices -/

/-- Minkowski metric `η = diag(1, -1, -1, -1)` in time-first indexing (`0` = time). -/
def minkEta (μ ν : Fin 4) : ℂ :=
  if μ = ν then (if μ = 0 then 1 else -1) else 0

/-- Abstract `4 × 4` Dirac gamma matrices with signature `(+, -, -, -)` and chiral `γ⁵`. -/
structure DiracMatrices where
  g : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  g5 : Matrix (Fin 4) (Fin 4) ℂ
  anticomm : ∀ μ ν : Fin 4, g μ * g ν + g ν * g μ = (2 * minkEta μ ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  g0_herm : (g 0)ᴴ = g 0
  gi_antiherm : ∀ j : Fin 4, j ≠ 0 → (g j)ᴴ = -g j
  g5_herm : g5ᴴ = g5
  g5_sq : g5 * g5 = 1
  g5_anticomm : ∀ μ : Fin 4, g5 * g μ + g μ * g5 = 0

/-- Euclidean Hermitian gamma matrices in time-first order:
`gE 0 = γ⁰`, `gE j = -i γʲ` (`j = 1, 2, 3`). -/
def DiracMatrices.gE (D : DiracMatrices) (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  if μ = 0 then D.g 0 else (-Complex.I) • D.g μ

lemma DiracMatrices.g0_sq (D : DiracMatrices) : D.g 0 * D.g 0 = 1 := by
  have h := D.anticomm 0 0
  simp only [minkEta, ↓reduceIte, mul_one, two_smul] at h
  exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) (two_ne_zero : (2 : ℂ) ≠ 0) (by
    simpa [two_smul] using h)

lemma DiracMatrices.gi_sq (D : DiracMatrices) {j : Fin 4} (hj : j ≠ 0) : D.g j * D.g j = -1 := by
  have h := D.anticomm j j
  simp only [minkEta, ↓reduceIte, hj, mul_neg, mul_one] at h
  have h2 : (2 : ℂ) • (D.g j * D.g j) = (2 : ℂ) • (-1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [two_smul, h, smul_neg, neg_smul]
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2

lemma DiracMatrices.g_anticomm_of_ne (D : DiracMatrices) {μ ν : Fin 4} (h : μ ≠ ν) :
    D.g μ * D.g ν + D.g ν * D.g μ = 0 := by
  simpa [minkEta, h] using D.anticomm μ ν

lemma DiracMatrices.gE_herm (D : DiracMatrices) (μ : Fin 4) : (D.gE μ)ᴴ = D.gE μ := by
  unfold DiracMatrices.gE
  split_ifs with h
  · exact D.g0_herm
  · rw [Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      D.gi_antiherm μ h, smul_neg, neg_smul]

lemma DiracMatrices.gE_anticomm (D : DiracMatrices) (μ ν : Fin 4) :
    D.gE μ * D.gE ν + D.gE ν * D.gE μ =
      (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold DiracMatrices.gE
  by_cases hμ : μ = 0 <;> by_cases hν : ν = 0
  · subst hμ; subst hν
    simpa [minkEta] using D.anticomm 0 0
  · subst hμ
    simp only [↓reduceIte, hν, Ne.symm hν, zero_smul]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, D.g_anticomm_of_ne (Ne.symm hν), smul_zero]
  · subst hν
    simp only [hμ, ↓reduceIte, zero_smul]
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, D.g_anticomm_of_ne hμ, smul_zero]
  · simp only [hμ, hν, ↓reduceIte]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, D.anticomm μ ν, smul_smul]
    by_cases h : μ = ν
    · subst h
      simp only [minkEta, ↓reduceIte, hμ]
      congr 1
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination -2 * hI
    · simp [minkEta, h]

lemma DiracMatrices.gE_anticomm_g5 (D : DiracMatrices) (μ : Fin 4) :
    D.g5 * D.gE μ + D.gE μ * D.g5 = 0 := by
  unfold DiracMatrices.gE
  split_ifs with h
  · exact D.g5_anticomm 0
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add, D.g5_anticomm μ, smul_zero]

lemma DiracMatrices.trace_g (D : DiracMatrices) (μ : Fin 4) : (D.g μ).trace = 0 := by
  have h : D.g5 * D.g μ * D.g5 = -D.g μ := by
    have ha := eq_neg_of_add_eq_zero_left (D.g5_anticomm μ)
    rw [ha, neg_mul, Matrix.mul_assoc, D.g5_sq, Matrix.mul_one]
  have ht : (D.g5 * D.g μ * D.g5).trace = (D.g μ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, D.g5_sq, Matrix.one_mul]
  rw [h, Matrix.trace_neg] at ht
  exact (mul_eq_zero.mp (by linear_combination -ht : (2 : ℂ) * (D.g μ).trace = 0)).resolve_left two_ne_zero

lemma DiracMatrices.trace_g5 (D : DiracMatrices) : D.g5.trace = 0 := by
  have h : D.g 0 * D.g5 * D.g 0 = -D.g5 := by
    have ha := eq_neg_of_add_eq_zero_right (D.g5_anticomm 0)
    rw [ha, neg_mul, Matrix.mul_assoc, D.g0_sq, Matrix.mul_one]
  have ht : (D.g 0 * D.g5 * D.g 0).trace = D.g5.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, D.g0_sq, Matrix.one_mul]
  rw [h, Matrix.trace_neg] at ht
  exact (mul_eq_zero.mp (by linear_combination -ht : (2 : ℂ) * D.g5.trace = 0)).resolve_left two_ne_zero

lemma DiracMatrices.trace_gE (D : DiracMatrices) (μ : Fin 4) : (D.gE μ).trace = 0 := by
  unfold DiracMatrices.gE
  split_ifs with h
  · exact D.trace_g 0
  · rw [Matrix.trace_smul, D.trace_g μ, smul_zero]

/-- Concrete Weyl/chiral `4 × 4` representation of `DiracMatrices`:
`γ⁰ = [[0, I₂], [I₂, 0]]`, `γʲ = [[0, σⱼ], [-σⱼ, 0]]`, `γ⁵ = diag(-I₂, I₂)`. -/
def weylG : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := ![
  !![(0 : ℂ), 0, 1, 0;
     0, 0, 0, 1;
     1, 0, 0, 0;
     0, 1, 0, 0],
  !![(0 : ℂ), 0, 0, 1;
     0, 0, 1, 0;
     0, -1, 0, 0;
     -1, 0, 0, 0],
  !![(0 : ℂ), 0, 0, -Complex.I;
     0, 0, Complex.I, 0;
     0, Complex.I, 0, 0;
     -Complex.I, 0, 0, 0],
  !![(0 : ℂ), 0, 1, 0;
     0, 0, 0, -1;
     -1, 0, 0, 0;
     0, 1, 0, 0]]

def weylG5 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(-1 : ℂ), 0, 0, 0;
     0, -1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma weylG_anticomm_0 (ν : Fin 4) :
    weylG 0 * weylG ν + weylG ν * weylG 0 = (2 * minkEta 0 ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [weylG, minkEta] <;> ring

lemma weylG_anticomm_1 (ν : Fin 4) :
    weylG 1 * weylG ν + weylG ν * weylG 1 = (2 * minkEta 1 ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [weylG, minkEta] <;> ring

lemma weylG_anticomm_2 (ν : Fin 4) :
    weylG 2 * weylG ν + weylG ν * weylG 2 = (2 * minkEta 2 ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [weylG, minkEta] <;> ring

lemma weylG_anticomm_3 (ν : Fin 4) :
    weylG 3 * weylG ν + weylG ν * weylG 3 = (2 * minkEta 3 ν) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [weylG, minkEta] <;> ring

def diracWeyl : DiracMatrices where
  g := weylG
  g5 := weylG5
  anticomm := fun μ ν => by
    fin_cases μ
    · exact weylG_anticomm_0 ν
    · exact weylG_anticomm_1 ν
    · exact weylG_anticomm_2 ν
    · exact weylG_anticomm_3 ν
  g0_herm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weylG, Matrix.conjTranspose_apply]
  gi_antiherm := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · ext a b; fin_cases a <;> fin_cases b <;> simp [weylG, Matrix.conjTranspose_apply]
    · ext a b; fin_cases a <;> fin_cases b <;> simp [weylG, Matrix.conjTranspose_apply]
    · ext a b; fin_cases a <;> fin_cases b <;> simp [weylG, Matrix.conjTranspose_apply]
  g5_herm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weylG5, Matrix.conjTranspose_apply]
  g5_sq := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [weylG5]
  g5_anticomm := by
    intro μ
    fin_cases μ <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [weylG, weylG5]

/-! ## Section 1: Euclidean Massive Dirac Operator on the 4-Torus `L²(𝕋⁴; ℂ⁴)` -/

/-- Squared Euclidean norm `∑ μ, k μ ^ 2` of a 4-momentum `k : Fin 4 → ℝ`. -/
def euclidNormSq (k : Fin 4 → ℝ) : ℝ := ∑ μ : Fin 4, (k μ) ^ 2

lemma euclidNormSq_nonneg (k : Fin 4 → ℝ) : 0 ≤ euclidNormSq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma euclidNormSq_eq_zero_iff (k : Fin 4 → ℝ) : euclidNormSq k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext μ
    have h0 : (k μ) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h μ (Finset.mem_univ μ)
    exact sq_eq_zero_iff.mp h0
  · rintro rfl
    simp [euclidNormSq]

/-- Hermitian matrix `A(k) = ∑ μ, k_μ gE_μ + m_I γ⁵` in `L_E(k) = m_R I_4 + i A(k)`.
The Hermitian part of `L_E(k)` is `m_R I_4`. -/
def euclidHerm (D : DiracMatrices) (mI : ℝ) (k : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (∑ μ : Fin 4, (k μ : ℂ) • D.gE μ) + (mI : ℂ) • D.g5

/-- Euclidean massive Dirac Fourier symbol `L_E(k) = m_R I_4 + i (∑ μ, k_μ gE_μ + m_I γ⁵)`. -/
def euclidSymbol (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + Complex.I • euclidHerm D mI k

lemma euclidHerm_isHermitian (D : DiracMatrices) (mI : ℝ) (k : Fin 4 → ℝ) :
    (euclidHerm D mI k).IsHermitian := by
  unfold Matrix.IsHermitian euclidHerm
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    D.g5_herm, Complex.star_def, Complex.conj_ofReal]
  congr 1
  apply Finset.sum_congr rfl
  intro μ _
  rw [Matrix.conjTranspose_smul, D.gE_herm, Complex.star_def, Complex.conj_ofReal]

lemma euclidHerm_trace (D : DiracMatrices) (mI : ℝ) (k : Fin 4 → ℝ) :
    (euclidHerm D mI k).trace = 0 := by
  unfold euclidHerm
  rw [Matrix.trace_add, Matrix.trace_sum, Matrix.trace_smul, D.trace_g5, smul_zero, add_zero]
  exact Finset.sum_eq_zero fun μ _ => by rw [Matrix.trace_smul, D.trace_gE, smul_zero]

lemma euclidSlash_sq (D : DiracMatrices) (k : Fin 4 → ℝ) :
    (∑ μ : Fin 4, (k μ : ℂ) • D.gE μ) * (∑ ν : Fin 4, (k ν : ℂ) • D.gE ν) =
      ((euclidNormSq k : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hpair :
      (∑ μ : Fin 4, (k μ : ℂ) • D.gE μ) * (∑ ν : Fin 4, (k ν : ℂ) • D.gE ν) +
      (∑ μ : Fin 4, (k μ : ℂ) • D.gE μ) * (∑ ν : Fin 4, (k ν : ℂ) • D.gE ν) =
      (2 * ((euclidNormSq k : ℝ) : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
    have hswap :
        (∑ μ : Fin 4, ∑ ν : Fin 4, ((k μ : ℂ) * (k ν : ℂ)) • (D.gE μ * D.gE ν)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ((k μ : ℂ) * (k ν : ℂ)) • (D.gE ν * D.gE μ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro μ _
      apply Finset.sum_congr rfl
      intro ν _
      rw [mul_comm (k ν : ℂ) (k μ : ℂ)]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add, D.gE_anticomm, smul_smul]
    simp only [mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [← Finset.sum_smul]
    congr 1
    unfold euclidNormSq
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ _
    ring
  have h2 : (2 : ℂ) • ((∑ μ : Fin 4, (k μ : ℂ) • D.gE μ) * (∑ ν : Fin 4, (k ν : ℂ) • D.gE ν)) =
      (2 : ℂ) • (((euclidNormSq k : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [two_smul, hpair, smul_smul]
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2

lemma euclidHerm_sq (D : DiracMatrices) (mI : ℝ) (k : Fin 4 → ℝ) :
    euclidHerm D mI k * euclidHerm D mI k =
      ((euclidNormSq k + mI ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold euclidHerm
  let K := ∑ μ : Fin 4, (k μ : ℂ) • D.gE μ
  have hKg5 : K * D.g5 + D.g5 * K = 0 := by
    simp only [K, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_eq_zero fun μ _ => by
      have ha := D.gE_anticomm_g5 μ
      rw [add_comm] at ha
      rw [ha, smul_zero]
  change (K + (mI : ℂ) • D.g5) * (K + (mI : ℂ) • D.g5) = _
  rw [add_mul, mul_add, mul_add, euclidSlash_sq, smul_mul_smul_comm, D.g5_sq,
    mul_smul_comm, smul_mul_assoc]
  have hmid : (mI : ℂ) • (K * D.g5) + (mI : ℂ) • (D.g5 * K) = 0 := by
    rw [← smul_add, hKg5, smul_zero]
  calc
    ((euclidNormSq k : ℝ) : ℂ) • 1 + (mI : ℂ) • (K * D.g5) +
        ((mI : ℂ) • (D.g5 * K) + ((mI : ℂ) * (mI : ℂ)) • 1)
      = ((euclidNormSq k : ℝ) : ℂ) • 1 + ((mI : ℂ) * (mI : ℂ)) • 1 +
          ((mI : ℂ) • (K * D.g5) + (mI : ℂ) • (D.g5 * K)) := by abel
    _ = ((euclidNormSq k : ℝ) : ℂ) • 1 + ((mI : ℂ) * (mI : ℂ)) • 1 := by rw [hmid, add_zero]
    _ = ((euclidNormSq k + mI ^ 2 : ℝ) : ℂ) • 1 := by
        rw [← add_smul]; congr 1; push_cast; ring

/-- `L_E(k)† L_E(k) = (‖k‖² + m_R² + m_I²) I_4` for every `k, m_R, m_I`. -/
theorem euclidSymbol_conjTranspose_mul (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ) :
    (euclidSymbol D mR mI k)ᴴ * euclidSymbol D mR mI k =
      ((euclidNormSq k + mR ^ 2 + mI ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hh : (euclidSymbol D mR mI k)ᴴ =
      (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Complex.I • euclidHerm D mI k := by
    unfold euclidSymbol
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, (euclidHerm_isHermitian D mI k).eq,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [hh]
  unfold euclidSymbol
  rw [sub_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, smul_mul_smul_comm, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    euclidHerm_sq, Complex.I_mul_I, neg_one_smul]
  rw [mul_comm (Complex.I) (mR : ℂ)]
  have hcancel : ∀ (a b c : Matrix (Fin 4) (Fin 4) ℂ), a + b - (b + -c) = a + c := by
    intro a b c; abel
  rw [hcancel, ← add_smul]
  congr 1; push_cast; ring

/-- `L_E(k) L_E(k)† = (‖k‖² + m_R² + m_I²) I_4`, so `L_E(k)` is normal for every `k, m_R, m_I`. -/
theorem euclidSymbol_mul_conjTranspose (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ) :
    euclidSymbol D mR mI k * (euclidSymbol D mR mI k)ᴴ =
      ((euclidNormSq k + mR ^ 2 + mI ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hh : (euclidSymbol D mR mI k)ᴴ =
      (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - Complex.I • euclidHerm D mI k := by
    unfold euclidSymbol
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, (euclidHerm_isHermitian D mI k).eq,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_smul, sub_eq_add_neg]
  rw [hh]
  unfold euclidSymbol
  rw [add_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, smul_mul_smul_comm, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
    euclidHerm_sq, Complex.I_mul_I, neg_one_smul]
  rw [mul_comm (Complex.I) (mR : ℂ)]
  have hcancel : ∀ (a b c : Matrix (Fin 4) (Fin 4) ℂ), a - b + (b - -c) = a + c := by
    intro a b c; abel
  rw [hcancel, ← add_smul]
  congr 1; push_cast; ring

/-- Exact inverse `L_E(k)⁻¹ = L_E(k)† / (‖k‖² + m_R² + m_I²)` (totalized at denominator `0`). -/
def euclidInv (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (((euclidNormSq k + mR ^ 2 + mI ^ 2 : ℝ) : ℂ)⁻¹) • (euclidSymbol D mR mI k)ᴴ

theorem euclidSymbol_mul_inv (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ)
    (hpos : 0 < euclidNormSq k + mR ^ 2 + mI ^ 2) :
    euclidSymbol D mR mI k * euclidInv D mR mI k = 1 ∧
    euclidInv D mR mI k * euclidSymbol D mR mI k = 1 := by
  have hne : ((euclidNormSq k + mR ^ 2 + mI ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hpos.ne'
  unfold euclidInv
  constructor
  · rw [mul_smul_comm, euclidSymbol_mul_conjTranspose, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rw [smul_mul_assoc, euclidSymbol_conjTranspose_mul, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Orthonormal eigenbasis of `euclidHerm D mI k` (and hence of `euclidSymbol D mR mI k`)
in `EuclideanSpace ℂ (Fin 4)`, valid for all `k, m_R, m_I` including `k = 0` and `m = 0`. -/
def euclidSpinorBasis (D : DiracMatrices) (mI : ℝ) (k : Fin 4 → ℝ) :
    OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)) :=
  (euclidHerm_isHermitian D mI k).eigenvectorBasis

/-- Eigenvalues `ξ_{k, j} = m_R + i λ_{k, j}` of `euclidSymbol D mR mI k` on `euclidSpinorBasis`. -/
def euclidEig (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ) (j : Fin 4) : ℂ :=
  (mR : ℂ) + Complex.I * (((euclidHerm_isHermitian D mI k).eigenvalues j : ℝ) : ℂ)

/-- Every basis vector of `euclidSpinorBasis D mI k` is an exact eigenvector of
`euclidSymbol D mR mI k` with eigenvalue `euclidEig D mR mI k j`. -/
theorem euclidSymbol_mulVec_basis (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ) (j : Fin 4) :
    euclidSymbol D mR mI k *ᵥ (euclidSpinorBasis D mI k j).ofLp =
      euclidEig D mR mI k j • (euclidSpinorBasis D mI k j).ofLp := by
  have hA : euclidHerm D mI k *ᵥ (euclidSpinorBasis D mI k j).ofLp =
      (((euclidHerm_isHermitian D mI k).eigenvalues j : ℝ) : ℂ) •
        (euclidSpinorBasis D mI k j).ofLp := by
    simpa [euclidSpinorBasis] using
      (euclidHerm_isHermitian D mI k).mulVec_eigenvectorBasis j
  unfold euclidSymbol euclidEig
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hA, smul_smul, ← add_smul]

/-- Every eigenvalue of `euclidHerm D mI k` squares to `‖k‖² + m_I²`, hence equals
`± √(‖k‖² + m_I²)`, so `euclidEig D mR mI k j = m_R ± i √(‖k‖² + m_I²)`. -/
theorem euclidEig_sq_and_pm (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ) (j : Fin 4) :
    ((euclidHerm_isHermitian D mI k).eigenvalues j) ^ 2 = euclidNormSq k + mI ^ 2 ∧
    (euclidEig D mR mI k j = (mR : ℂ) + Complex.I * (Real.sqrt (euclidNormSq k + mI ^ 2) : ℂ) ∨
     euclidEig D mR mI k j = (mR : ℂ) - Complex.I * (Real.sqrt (euclidNormSq k + mI ^ 2) : ℂ)) := by
  set lamj : ℝ := (euclidHerm_isHermitian D mI k).eigenvalues j
  set v : Fin 4 → ℂ := (euclidSpinorBasis D mI k j).ofLp
  have hv_ne : v ≠ 0 := by
    intro h
    have hnorm := (euclidSpinorBasis D mI k).orthonormal.1 j
    have h0 : euclidSpinorBasis D mI k j = 0 := WithLp.ofLp_injective 2 h
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hA : euclidHerm D mI k *ᵥ v = (lamj : ℂ) • v := by
    simpa [euclidSpinorBasis, lamj, v] using
      (euclidHerm_isHermitian D mI k).mulVec_eigenvectorBasis j
  have hsq_vec : ((lamj : ℂ) ^ 2) • v = ((euclidNormSq k + mI ^ 2 : ℝ) : ℂ) • v := by
    calc ((lamj : ℂ) ^ 2) • v = (lamj : ℂ) • ((lamj : ℂ) • v) := by rw [sq, mul_smul]
      _ = (lamj : ℂ) • (euclidHerm D mI k *ᵥ v) := by rw [hA]
      _ = euclidHerm D mI k *ᵥ ((lamj : ℂ) • v) := by rw [Matrix.mulVec_smul]
      _ = euclidHerm D mI k *ᵥ (euclidHerm D mI k *ᵥ v) := by rw [hA]
      _ = (euclidHerm D mI k * euclidHerm D mI k) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = ((euclidNormSq k + mI ^ 2 : ℝ) : ℂ) • v := by
            rw [euclidHerm_sq, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hsqC : (lamj : ℂ) ^ 2 = ((euclidNormSq k + mI ^ 2 : ℝ) : ℂ) :=
    smul_left_injective ℂ hv_ne hsq_vec
  have hsq : lamj ^ 2 = euclidNormSq k + mI ^ 2 := by
    have := congrArg Complex.re hsqC
    simpa [sq] using this
  have hnonneg : 0 ≤ euclidNormSq k + mI ^ 2 := add_nonneg (euclidNormSq_nonneg k) (sq_nonneg mI)
  have hpm : lamj = Real.sqrt (euclidNormSq k + mI ^ 2) ∨
      lamj = -Real.sqrt (euclidNormSq k + mI ^ 2) := by
    have : lamj ^ 2 = (Real.sqrt (euclidNormSq k + mI ^ 2)) ^ 2 := by
      rw [hsq, Real.sq_sqrt hnonneg]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  refine ⟨hsq, ?_⟩
  rcases hpm with hpos | hneg
  · left; unfold euclidEig; rw [show (euclidHerm_isHermitian D mI k).eigenvalues j = lamj from rfl, hpos]
  · right; unfold euclidEig
    rw [show (euclidHerm_isHermitian D mI k).eigenvalues j = lamj from rfl, hneg]
    push_cast; ring

/-- Exact modulus squared `‖euclidEig D mR mI k j‖² = ‖k‖² + m_R² + m_I²` (`Ai:2020ptm#EQ-25`). -/
theorem euclidEig_normSq (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ) (j : Fin 4) :
    ‖euclidEig D mR mI k j‖ ^ 2 = euclidNormSq k + mR ^ 2 + mI ^ 2 := by
  have hsq := (euclidEig_sq_and_pm D mR mI k j).1
  unfold euclidEig
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, one_mul,
    mul_zero]
  nlinarith [hsq]

/-- Exact multiplicity count: whenever `‖k‖² + m_I² > 0`, `euclidSymbol D mR mI k` has
exact multiplicity `2` for `m_R + i √(‖k‖² + m_I²)` and `2` for `m_R - i √(‖k‖² + m_I²)`. -/
theorem euclidSymbol_eigenvalue_counts (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ)
    (hr : 0 < euclidNormSq k + mI ^ 2) :
    (Finset.univ.filter fun j : Fin 4 =>
      euclidEig D mR mI k j = (mR : ℂ) + Complex.I * (Real.sqrt (euclidNormSq k + mI ^ 2) : ℂ)).card = 2 ∧
    (Finset.univ.filter fun j : Fin 4 =>
      euclidEig D mR mI k j = (mR : ℂ) - Complex.I * (Real.sqrt (euclidNormSq k + mI ^ 2) : ℂ)).card = 2 := by
  set r : ℝ := Real.sqrt (euclidNormSq k + mI ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr
  let Spos := Finset.univ.filter fun j : Fin 4 => (euclidHerm_isHermitian D mI k).eigenvalues j = r
  let Sneg := Finset.univ.filter fun j : Fin 4 => (euclidHerm_isHermitian D mI k).eigenvalues j = -r
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    linarith [h1.symm.trans h2]
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Spos, Sneg]
    have hsq := (euclidEig_sq_and_pm D mR mI k j).1
    have : ((euclidHerm_isHermitian D mI k).eigenvalues j) ^ 2 = r ^ 2 := by
      rw [hsq, Real.sq_sqrt hr.le]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  have hcard_sum : Spos.card + Sneg.card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  have htr : ∑ j : Fin 4, (euclidHerm_isHermitian D mI k).eigenvalues j = 0 := by
    have hC : ((∑ j : Fin 4, (euclidHerm_isHermitian D mI k).eigenvalues j : ℝ) : ℂ) =
        (euclidHerm D mI k).trace := by
      rw [(euclidHerm_isHermitian D mI k).trace_eq_sum_eigenvalues]
      push_cast; rfl
    rw [euclidHerm_trace] at hC
    exact Complex.ofReal_eq_zero.mp hC
  have htr_split : ((Spos.card : ℝ) - (Sneg.card : ℝ)) * r = 0 := by
    have hsum : ∑ j : Fin 4, (euclidHerm_isHermitian D mI k).eigenvalues j =
        (∑ j ∈ Spos, (euclidHerm_isHermitian D mI k).eigenvalues j) +
        (∑ j ∈ Sneg, (euclidHerm_isHermitian D mI k).eigenvalues j) := by
      rw [← Finset.sum_union hdisj, hunion]
    have hp : ∑ j ∈ Spos, (euclidHerm_isHermitian D mI k).eigenvalues j = (Spos.card : ℝ) * r := by
      rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2), Finset.sum_const, nsmul_eq_mul]
    have hn : ∑ j ∈ Sneg, (euclidHerm_isHermitian D mI k).eigenvalues j = -((Sneg.card : ℝ) * r) := by
      rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2), Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hceq : Spos.card = Sneg.card := by
    have hdiff : (Spos.card : ℝ) - (Sneg.card : ℝ) = 0 :=
      (mul_eq_zero.mp htr_split).resolve_right hr_pos.ne'
    exact_mod_cast sub_eq_zero.mp hdiff
  have h2pos : Spos.card = 2 := by omega
  have h2neg : Sneg.card = 2 := by omega
  have hfpos : (Finset.univ.filter fun j : Fin 4 =>
      euclidEig D mR mI k j = (mR : ℂ) + Complex.I * (r : ℂ)) = Spos := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Spos]
    constructor
    · intro h
      unfold euclidEig at h
      have h1 : Complex.I * (((euclidHerm_isHermitian D mI k).eigenvalues j : ℝ) : ℂ) =
          Complex.I * (r : ℂ) := add_left_cancel h
      exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
    · intro h; unfold euclidEig; rw [h]
  have hfneg : (Finset.univ.filter fun j : Fin 4 =>
      euclidEig D mR mI k j = (mR : ℂ) - Complex.I * (r : ℂ)) = Sneg := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sneg]
    constructor
    · intro h
      unfold euclidEig at h
      have h1 : Complex.I * (((euclidHerm_isHermitian D mI k).eigenvalues j : ℝ) : ℂ) =
          Complex.I * ((-r : ℝ) : ℂ) := by
        have h2 : Complex.I * (((euclidHerm_isHermitian D mI k).eigenvalues j : ℝ) : ℂ) =
            -(Complex.I * (r : ℂ)) := by
          have := sub_eq_zero.mpr h
          linear_combination this
        rw [h2]; push_cast; ring
      exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h1)
    · intro h; unfold euclidEig; rw [h]; push_cast; ring
  exact ⟨hfpos.symm ▸ h2pos, hfneg.symm ▸ h2neg⟩

/-- Special cases of `euclidSymbol`: zero momentum (`k = 0`) and zero mass (`m_R = m_I = 0`). -/
theorem euclidSymbol_zero_momentum_and_zero_mass (D : DiracMatrices) (mR mI : ℝ) :
    euclidSymbol D mR mI 0 = (mR : ℂ) • 1 + (Complex.I * (mI : ℂ)) • D.g5 ∧
    euclidSymbol D mR 0 0 = (mR : ℂ) • 1 ∧
    euclidSymbol D 0 0 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold euclidSymbol euclidHerm
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_add,
      smul_smul]
  · unfold euclidSymbol euclidHerm
    simp
  · unfold euclidSymbol euclidHerm
    simp

/-! ### 1.2 Completeness of Euclidean Dirac Eigenmodes on `L²(𝕋⁴; ℂ⁴)` -/

/-- The 4-torus `𝕋⁴ = (ℝ / 2πℤ)⁴`. -/
abbrev Torus4 := Fin 4 → AddCircle (2 * Real.pi)

instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Normalized product Haar probability measure on `𝕋⁴`. -/
def torusMeasure : Measure Torus4 :=
  Measure.pi fun _ : Fin 4 => (@haarAddCircle (2 * Real.pi) inferInstance)

instance : IsProbabilityMeasure torusMeasure := by
  unfold torusMeasure
  infer_instance

/-- Continuous Fourier character `e_k(x) = ∏ μ, fourier (k μ) (x μ)` on `𝕋⁴`. -/
def torusFourier (k : Fin 4 → ℤ) : C(Torus4, ℂ) where
  toFun x := ∏ μ : Fin 4, fourier (T := 2 * Real.pi) (k μ) (x μ)
  continuous_toFun := by fun_prop

lemma torusFourier_zero (x : Torus4) : torusFourier 0 x = 1 := by
  simp [torusFourier]

lemma torusFourier_add (k l : Fin 4 → ℤ) (x : Torus4) :
    torusFourier (k + l) x = torusFourier k x * torusFourier l x := by
  simp [torusFourier, Finset.prod_mul_distrib]

lemma torusFourier_neg (k : Fin 4 → ℤ) (x : Torus4) :
    torusFourier (-k) x = starRingEnd ℂ (torusFourier k x) := by
  simp [torusFourier, map_prod]

/-- Star subalgebra of `C(𝕋⁴, ℂ)` generated by the 4-torus Fourier characters. -/
def torusFourierSubalgebra : StarSubalgebra ℂ C(Torus4, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range torusFourier)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range torusFourier) ≤
      star (Algebra.adjoin ℂ (Set.range torusFourier))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    exact Algebra.subset_adjoin ⟨-k, ContinuousMap.ext fun x => torusFourier_neg k x⟩

lemma torusFourierSubalgebra_coe :
    Subalgebra.toSubmodule torusFourierSubalgebra.toSubalgebra =
      Submodule.span ℂ (Set.range torusFourier) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro f hf
  refine Submonoid.closure_induction (fun _ => id) ⟨0, ContinuousMap.ext torusFourier_zero⟩ ?_ hf
  rintro _ _ _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
  exact ⟨k + l, ContinuousMap.ext (torusFourier_add k l)⟩

lemma torusFourierSubalgebra_separatesPoints : torusFourierSubalgebra.SeparatesPoints := by
  intro x y hxy
  have hne : ∃ μ : Fin 4, x μ ≠ y μ := by
    by_contra hall
    push Not at hall
    exact hxy (funext hall)
  rcases hne with ⟨μ, hμ⟩
  refine ⟨_, ⟨torusFourier (Pi.single μ 1), Algebra.subset_adjoin ⟨Pi.single μ 1, rfl⟩, rfl⟩, ?_⟩
  have hval (z : Torus4) : torusFourier (Pi.single μ 1) z = fourier (T := 2 * Real.pi) 1 (z μ) := by
    unfold torusFourier
    simp only [ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single μ]
    · simp
    · intro ν _ hν
      simp [Pi.single_eq_of_ne hν]
    · intro h; exact absurd (Finset.mem_univ μ) h
  dsimp only
  rw [hval x, hval y, fourier_one, fourier_one]
  intro heq
  rw [Circle.coe_inj] at heq
  exact hμ (AddCircle.injective_toCircle (by positivity : (2 * Real.pi : ℝ) ≠ 0) heq)

/-- The linear span of the 4-torus Fourier characters is uniformly dense in `C(𝕋⁴, ℂ)`. -/
theorem span_torusFourier_closure_eq_top :
    (Submodule.span ℂ (Set.range torusFourier)).topologicalClosure = ⊤ := by
  rw [← torusFourierSubalgebra_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      torusFourierSubalgebra torusFourierSubalgebra_separatesPoints)

/-- Integral orthogonality of the 4-torus Fourier characters under `torusMeasure`. -/
lemma integral_torusFourier_orthog (k l : Fin 4 → ℤ) :
    (∫ x : Torus4, starRingEnd ℂ (torusFourier k x) * torusFourier l x ∂torusMeasure) =
      if k = l then 1 else 0 := by
  have hprod : (fun x : Torus4 => starRingEnd ℂ (torusFourier k x) * torusFourier l x) =
      fun x : Torus4 => ∏ μ : Fin 4,
        (starRingEnd ℂ (fourier (T := 2 * Real.pi) (k μ) (x μ)) *
          fourier (T := 2 * Real.pi) (l μ) (x μ)) := by
    funext x
    simp [torusFourier, map_prod, Finset.prod_mul_distrib]
  rw [hprod]
  change (∫ x : Fin 4 → AddCircle (2 * Real.pi),
    ∏ μ : Fin 4,
      (starRingEnd ℂ (fourier (T := 2 * Real.pi) (k μ) (x μ)) *
        fourier (T := 2 * Real.pi) (l μ) (x μ))
    ∂Measure.pi (fun _ : Fin 4 => @haarAddCircle (2 * Real.pi) inferInstance)) =
      if k = l then 1 else 0
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun μ t => starRingEnd ℂ (fourier (T := 2 * Real.pi) (k μ) t) *
      fourier (T := 2 * Real.pi) (l μ) t)]
  have h1d (μ : Fin 4) :
      (∫ t : AddCircle (2 * Real.pi),
        starRingEnd ℂ (fourier (T := 2 * Real.pi) (k μ) t) *
          fourier (T := 2 * Real.pi) (l μ) t ∂haarAddCircle) =
        if k μ = l μ then 1 else 0 := by
    have horth := (orthonormal_iff_ite (𝕜 := ℂ)).mp
      (@orthonormal_fourier (2 * Real.pi) inferInstance) (k μ) (l μ)
    rw [ContinuousMap.inner_toLp (@haarAddCircle (2 * Real.pi) inferInstance)
      (fourier (k μ)) (fourier (l μ))] at horth
    simpa [RCLike.inner_apply, mul_comm] using horth
  simp_rw [h1d]
  by_cases h : k = l
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hne : ∃ μ : Fin 4, k μ ≠ l μ := by
      by_contra hall; push Not at hall; exact h (funext hall)
    rcases hne with ⟨μ, hμ⟩
    exact Finset.prod_eq_zero (Finset.mem_univ μ) (by simp [hμ])

/-- Continuous 4-torus spinor mode `e_k(x) • u_{k, j}` for any family of spinor bases `u`. -/
def torusSpinorMode (u : (Fin 4 → ℤ) → OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)))
    (p : (Fin 4 → ℤ) × Fin 4) : C(Torus4, EuclideanSpace ℂ (Fin 4)) where
  toFun x := torusFourier p.1 x • u p.1 p.2
  continuous_toFun := (torusFourier p.1).continuous.smul continuous_const

/-- `L²(𝕋⁴; ℂ⁴)` element associated to `torusSpinorMode u p`. -/
abbrev torusSpinorModeLp (u : (Fin 4 → ℤ) → OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4)))
    (p : (Fin 4 → ℤ) × Fin 4) : Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure :=
  ContinuousMap.toLp 2 torusMeasure ℂ (torusSpinorMode u p)

lemma orthonormal_torusSpinorModeLp
    (u : (Fin 4 → ℤ) → OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4))) :
    Orthonormal ℂ (torusSpinorModeLp u) := by
  rw [orthonormal_iff_ite]
  rintro ⟨k, j⟩ ⟨l, j'⟩
  unfold torusSpinorModeLp
  rw [MeasureTheory.L2.inner_def]
  have hae : (∫ x : Torus4,
      ⟪(ContinuousMap.toLp 2 torusMeasure ℂ (torusSpinorMode u (k, j))) x,
       (ContinuousMap.toLp 2 torusMeasure ℂ (torusSpinorMode u (l, j'))) x⟫_ℂ ∂torusMeasure) =
      ∫ x : Torus4,
        ⟪torusSpinorMode u (k, j) x, torusSpinorMode u (l, j') x⟫_ℂ ∂torusMeasure := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) torusMeasure (𝕜 := ℂ) (torusSpinorMode u (k, j)),
      ContinuousMap.coeFn_toLp (p := 2) torusMeasure (𝕜 := ℂ) (torusSpinorMode u (l, j'))] with x hx1 hx2
    rw [hx1, hx2]
  rw [hae]
  have hfun : (fun x : Torus4 => ⟪torusSpinorMode u (k, j) x, torusSpinorMode u (l, j') x⟫_ℂ) =
      fun x : Torus4 =>
        (starRingEnd ℂ (torusFourier k x) * torusFourier l x) * ⟪u k j, u l j'⟫_ℂ := by
    funext x
    change ⟪torusFourier k x • u k j, torusFourier l x • u l j'⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right]
    change starRingEnd ℂ (torusFourier k x) * (torusFourier l x * ⟪u k j, u l j'⟫_ℂ) = _
    ring
  rw [hfun, integral_mul_const, integral_torusFourier_orthog]
  by_cases hkl : k = l
  · subst hkl
    have hu := (orthonormal_iff_ite (𝕜 := ℂ)).mp (u k).orthonormal j j'
    simp only [↓reduceIte, one_mul, hu, Prod.mk.injEq, true_and]
  · simp [hkl]

lemma span_torusSpinorMode_closure_eq_top
    (u : (Fin 4 → ℤ) → OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4))) :
    (Submodule.span ℂ (Set.range (torusSpinorMode u))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  let e : Fin 4 → EuclideanSpace ℂ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℂ
  let L (a : Fin 4) : C(Torus4, ℂ) →L[ℂ] C(Torus4, EuclideanSpace ℂ (Fin 4)) :=
    LinearMap.mkContinuous
      { toFun := fun g => ⟨fun x => g x • e a, g.continuous.smul continuous_const⟩
        map_add' := fun g₁ g₂ => by ext x; simp [add_smul]
        map_smul' := fun c g => by ext x; simp [smul_smul] }
      1
      (fun g => by
        rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg g)]
        intro x
        change ‖g x • e a‖ ≤ ‖g‖
        rw [norm_smul, (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.1 a, mul_one]
        exact ContinuousMap.norm_coe_le_norm g x)
  have hL_apply (a : Fin 4) (g : C(Torus4, ℂ)) (x : Torus4) : L a g x = g x • e a := rfl
  have hf_sum : f = ∑ a : Fin 4,
      L a ⟨fun x => (f x).ofLp a, (EuclideanSpace.proj a).continuous.comp f.continuous⟩ := by
    ext x b
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, hL_apply]
    have hpt : f x = ∑ a : Fin 4, (f x).ofLp a • e a := by
      simpa [e] using ((EuclideanSpace.basisFun (Fin 4) ℂ).sum_repr (f x)).symm
    have hptb := congrArg (fun v : EuclideanSpace ℂ (Fin 4) => v.ofLp b) hpt
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hptb
    exact hptb
  rw [hf_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  have hmem_top : (⟨fun x => (f x).ofLp a, (EuclideanSpace.proj a).continuous.comp f.continuous⟩ :
      C(Torus4, ℂ)) ∈ (Submodule.span ℂ (Set.range torusFourier)).topologicalClosure := by
    rw [span_torusFourier_closure_eq_top]
    trivial
  have hmap_le : (Submodule.span ℂ (Set.range torusFourier)).map (L a : C(Torus4, ℂ) →ₗ[ℂ] _) ≤
      Submodule.span ℂ (Set.range (torusSpinorMode u)) := by
    rw [Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hea : e a = ∑ j : Fin 4, (u k).repr (e a) j • u k j :=
      ((u k).sum_repr (e a)).symm
    have hLk : L a (torusFourier k) =
        ∑ j : Fin 4, (u k).repr (e a) j • torusSpinorMode u (k, j) := by
      ext x b
      change (torusFourier k x • e a).ofLp b =
        ((∑ j : Fin 4, (u k).repr (e a) j • torusSpinorMode u (k, j)) x).ofLp b
      conv_lhs => rw [hea, Finset.smul_sum]
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
        torusSpinorMode, ContinuousMap.coe_mk, WithLp.ofLp_sum, WithLp.ofLp_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_eq_mul]
      ring
    change L a (torusFourier k) ∈ Submodule.span ℂ (Set.range (torusSpinorMode u))
    rw [hLk]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, j), rfl⟩)
  have himg : L a ⟨fun x => (f x).ofLp a, (EuclideanSpace.proj a).continuous.comp f.continuous⟩ ∈
      closure ((L a : C(Torus4, ℂ) → _) ''
        (Submodule.span ℂ (Set.range torusFourier) : Set C(Torus4, ℂ))) :=
    image_closure_subset_closure_image (L a).continuous ⟨_, hmem_top, rfl⟩
  have hsub : ((L a : C(Torus4, ℂ) → _) ''
      (Submodule.span ℂ (Set.range torusFourier) : Set C(Torus4, ℂ))) ⊆
      (Submodule.span ℂ (Set.range (torusSpinorMode u)) :
        Set C(Torus4, EuclideanSpace ℂ (Fin 4))) := by
    rintro _ ⟨g, hg, rfl⟩
    exact hmap_le (Submodule.mem_map_of_mem hg)
  exact closure_mono hsub himg

lemma span_torusSpinorModeLp_closure_eq_top
    (u : (Fin 4 → ℤ) → OrthonormalBasis (Fin 4) ℂ (EuclideanSpace ℂ (Fin 4))) :
    (Submodule.span ℂ (Set.range (torusSpinorModeLp u))).topologicalClosure = ⊤ := by
  have hd := ContinuousMap.toLp_denseRange (E := EuclideanSpace ℂ (Fin 4)) (p := 2)
    (μ := torusMeasure) ℂ (by norm_num : (2 : ENNReal) ≠ ⊤)
  have htop := hd.topologicalClosure_map_submodule (span_torusSpinorMode_closure_eq_top u)
  convert htop using 2
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- Complete orthonormal Hilbert basis of `L²(𝕋⁴; ℂ⁴)` formed by the Euclidean massive Dirac
Fourier eigenmodes (`Ai:2020ptm#EQ-23, #EQ-25`). Valid for all `m_R, m_I ∈ ℝ`, including
zero momentum (`k = 0`) and zero mass (`m_R = m_I = 0`). -/
def euclidDiracBasis (D : DiracMatrices) (mI : ℝ) :
    HilbertBasis ((Fin 4 → ℤ) × Fin 4) ℂ (Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure) :=
  HilbertBasis.mk
    (orthonormal_torusSpinorModeLp fun k => euclidSpinorBasis D mI (fun μ => (k μ : ℝ)))
    (span_torusSpinorModeLp_closure_eq_top fun k => euclidSpinorBasis D mI (fun μ => (k μ : ℝ))).ge

/-- Standard Fourier Hilbert basis of `L²(𝕋⁴; ℂ⁴)` using `e_k(x) • e_j`. -/
def torusStdBasis :
    HilbertBasis ((Fin 4 → ℤ) × Fin 4) ℂ (Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure) :=
  HilbertBasis.mk
    (orthonormal_torusSpinorModeLp fun _ => EuclideanSpace.basisFun (Fin 4) ℂ)
    (span_torusSpinorModeLp_closure_eq_top fun _ => EuclideanSpace.basisFun (Fin 4) ℂ).ge

/-- Unconditional `L²` completeness of the Euclidean Dirac eigenbasis: every `f ∈ L²(𝕋⁴; ℂ⁴)`
equals the `L²`-convergent sum of its projections onto `euclidDiracBasis D mI`. -/
theorem hasSum_euclidDiracBasis (D : DiracMatrices) (mI : ℝ)
    (f : Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure) :
    HasSum (fun p : (Fin 4 → ℤ) × Fin 4 =>
      ⟪euclidDiracBasis D mI p, f⟫_ℂ • euclidDiracBasis D mI p) f := by
  simpa [HilbertBasis.repr_apply_apply] using (euclidDiracBasis D mI).hasSum_repr f

/-- Differential action on smooth plane waves `x ↦ exp(i k·x) • v` on `ℝ⁴` (for arbitrary `k : Fin 4 → ℝ`):
applying `∑ μ, gE_μ ∂_μ + m_R I_4 + i m_I γ⁵` multiplies by `euclidSymbol D mR mI k`. -/
theorem euclidDirac_diff_on_planeWave (D : DiracMatrices) (mR mI : ℝ) (k : Fin 4 → ℝ)
    (v : Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    let ψ : (Fin 4 → ℝ) → (Fin 4 → ℂ) :=
      fun y => Complex.exp (Complex.I * ∑ ν : Fin 4, (k ν : ℂ) * (y ν : ℂ)) • v
    (∑ μ : Fin 4, D.gE μ *ᵥ fderiv ℝ ψ x (Pi.single μ 1)) +
      ((mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + (Complex.I * (mI : ℂ)) • D.g5) *ᵥ ψ x =
      Complex.exp (Complex.I * ∑ ν : Fin 4, (k ν : ℂ) * (x ν : ℂ)) •
        (euclidSymbol D mR mI k *ᵥ v) := by
  intro ψ
  set E : ℂ := Complex.exp (Complex.I * ∑ ν : Fin 4, (k ν : ℂ) * (x ν : ℂ))
  have hderiv (μ : Fin 4) :
      fderiv ℝ ψ x (Pi.single μ 1) = (Complex.I * (k μ : ℂ) * E) • v := by
    have hline : HasDerivAt (fun t : ℝ => ψ (x + t • Pi.single μ 1))
        ((Complex.I * (k μ : ℂ) * E) • v) 0 := by
      let δ : Fin 4 → ℝ := Pi.single μ (1 : ℝ)
      have harg : HasDerivAt (fun t : ℝ =>
          Complex.I * ∑ ν : Fin 4, (k ν : ℂ) * ((x ν + t * δ ν : ℝ) : ℂ))
          (Complex.I * (k μ : ℂ)) 0 := by
        have hsum : HasDerivAt (fun t : ℝ => ∑ ν : Fin 4, (k ν : ℂ) * ((x ν + t * δ ν : ℝ) : ℂ))
            (k μ : ℂ) 0 := by
          have hterm (ν : Fin 4) : HasDerivAt
              (fun t : ℝ => (k ν : ℂ) * ((x ν + t * δ ν : ℝ) : ℂ))
              (if ν = μ then (k μ : ℂ) else 0) 0 := by
            have h1 : HasDerivAt (fun t : ℝ => ((x ν + t * δ ν : ℝ) : ℂ))
                ((δ ν : ℝ) : ℂ) 0 := by
              simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (δ ν)).const_add (x ν)).ofReal_comp
            have h2 := h1.const_mul (k ν : ℂ)
            apply h2.congr_deriv
            by_cases hν : ν = μ
            · subst hν; simp [δ]
            · simp [δ, hν]
          simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun ν _ => hterm ν)
        simpa using hsum.const_mul Complex.I
      have hexp := harg.cexp
      have hsmul := hexp.smul_const v
      have hfun_eq : (fun t : ℝ => ψ (x + t • Pi.single μ 1)) =
          fun y : ℝ => Complex.exp (Complex.I * ∑ ν : Fin 4, (k ν : ℂ) * ((x ν + y * δ ν : ℝ) : ℂ)) • v := by
        funext t; simp [ψ, δ]
      have hderiv_eq : (Complex.exp (Complex.I * ∑ ν : Fin 4, (k ν : ℂ) * ((x ν + (0 : ℝ) * δ ν : ℝ) : ℂ)) *
          (Complex.I * (k μ : ℂ))) • v = (Complex.I * (k μ : ℂ) * E) • v := by
        simp [E, mul_comm]
      rw [hfun_eq, ← hderiv_eq]
      exact hsmul
    have hdiff : DifferentiableAt ℝ ψ x := by
      have harg_d : DifferentiableAt ℝ (fun y : Fin 4 → ℝ =>
          Complex.I * ∑ ν : Fin 4, (k ν : ℂ) * (y ν : ℂ)) x := by
        refine (DifferentiableAt.fun_sum fun ν _ => ?_).const_mul Complex.I
        exact (Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_apply ν x)).const_mul _
      exact (harg_d.cexp).smul (differentiableAt_const v)
    have hlin : HasDerivAt (fun t : ℝ => x + t • Pi.single μ (1 : ℝ)) (Pi.single μ 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ (1 : ℝ))).const_add x
    have hx0 : x + (0 : ℝ) • Pi.single μ (1 : ℝ) = x := by simp
    have hf0 : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • Pi.single μ (1 : ℝ)) := by
      rw [hx0]; exact hdiff.hasFDerivAt
    have hcomp := hf0.comp_hasDerivAt 0 hlin
    exact hcomp.unique hline
  simp_rw [hderiv, Matrix.mulVec_smul]
  unfold euclidSymbol euclidHerm
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, smul_add, Finset.smul_sum, smul_smul, ψ, E]
  have h1 : (∑ μ : Fin 4, (Complex.I * (k μ : ℂ) *
      Complex.exp (Complex.I * ∑ ν : Fin 4, (k ν : ℂ) * (x ν : ℂ))) • D.gE μ *ᵥ v) =
      ∑ μ : Fin 4, (Complex.exp (Complex.I * ∑ ν : Fin 4, (k ν : ℂ) * (x ν : ℂ)) *
        (Complex.I * (k μ : ℂ))) • D.gE μ *ᵥ v := by
    apply Finset.sum_congr rfl; intro μ _; congr 1; ring
  rw [h1]
  abel

/-! ### 1.3 Bounded Euclidean Inverse on `L²(𝕋⁴; ℂ⁴)` (`m > 0`) and Zero-Mass Kernel (`m = 0`) -/

lemma lp2_norm_sq {ι : Type*} (g : lp (fun _ : ι => ℂ) 2) :
    ‖g‖ ^ 2 = ∑' i : ι, ‖g i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) g
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Bounded diagonal multiplier on `ℓ²(ι, ℂ)` with uniformly bounded weights `w : ι → ℂ`. -/
def diagLpCLM {ι : Type*} (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ i, ‖w i‖ ≤ C) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  have hmem (f : lp (fun _ : ι => ℂ) 2) : Memℓp (fun i => w i * f i) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp f.2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) (hf.mul_left (C ^ 2))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (w i), hw i]) (hw i))
      (sq_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => w i * f i, hmem f⟩
      map_add' := fun f g => by
        ext i; change w i * (f i + g i) = w i * f i + w i * g i; ring
      map_smul' := fun c f => by
        ext i; change w i * (c * f i) = c * (w i * f i); ring }
    C
    (fun f => by
      change ‖(⟨fun i => w i * f i, hmem f⟩ : lp (fun _ : ι => ℂ) 2)‖ ≤ C * ‖f‖
      have hsq : ‖(⟨fun i => w i * f i, hmem f⟩ : lp (fun _ : ι => ℂ) 2)‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
        rw [lp2_norm_sq, mul_pow, lp2_norm_sq, ← tsum_mul_left]
        have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp f.2
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf
        have hwf : Summable (fun i => ‖w i * f i‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => by
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq' (by linarith [norm_nonneg (w i), hw i]) (hw i)) (sq_nonneg _))
            (hf.mul_left (C ^ 2))
        refine hwf.tsum_le_tsum (fun i => ?_) (hf.mul_left (C ^ 2))
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [norm_nonneg (w i), hw i]) (hw i)) (sq_nonneg _)
      nlinarith [norm_nonneg f, norm_nonneg (⟨fun i => w i * f i, hmem f⟩ : lp (fun _ : ι => ℂ) 2),
        mul_nonneg hC (norm_nonneg f)])

lemma diagLpCLM_opNorm_le {ι : Type*} (w : ι → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ i, ‖w i‖ ≤ C) : ‖diagLpCLM w C hC hw‖ ≤ C := by
  unfold diagLpCLM
  exact LinearMap.mkContinuous_norm_le _ hC _

lemma euclidResolvent_weight_le (D : DiracMatrices) {mR mI : ℝ}
    (hm : 0 < mR ^ 2 + mI ^ 2) (p : (Fin 4 → ℤ) × Fin 4) :
    ‖(euclidEig D mR mI (fun μ => (p.1 μ : ℝ)) p.2)⁻¹‖ ≤ (Real.sqrt (mR ^ 2 + mI ^ 2))⁻¹ := by
  rw [norm_inv]
  have hsq := euclidEig_normSq D mR mI (fun μ => (p.1 μ : ℝ)) p.2
  have hge : mR ^ 2 + mI ^ 2 ≤ ‖euclidEig D mR mI (fun μ => (p.1 μ : ℝ)) p.2‖ ^ 2 := by
    linarith [euclidNormSq_nonneg (fun μ => (p.1 μ : ℝ))]
  have hsqrt : Real.sqrt (mR ^ 2 + mI ^ 2) ≤ ‖euclidEig D mR mI (fun μ => (p.1 μ : ℝ)) p.2‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hge
  exact inv_anti₀ (Real.sqrt_pos.mpr hm) hsqrt

def euclidResolventDiag (D : DiracMatrices) {mR mI : ℝ} (hm : 0 < mR ^ 2 + mI ^ 2) :
    lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2 :=
  diagLpCLM (ι := (Fin 4 → ℤ) × Fin 4)
    (fun p : (Fin 4 → ℤ) × Fin 4 => (euclidEig D mR mI (fun μ => (p.1 μ : ℝ)) p.2)⁻¹)
    (Real.sqrt (mR ^ 2 + mI ^ 2))⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (euclidResolvent_weight_le D hm)

/-- Bounded Euclidean Dirac inverse `L_E⁻¹ ∈ ℬ(L²(𝕋⁴; ℂ⁴))` for nonzero mass `m_R² + m_I² > 0`,
acting on `euclidDiracBasis D mI (k, j)` by `(euclidEig D mR mI k j)⁻¹`. -/
def euclidResolventCLM (D : DiracMatrices) {mR mI : ℝ} (hm : 0 < mR ^ 2 + mI ^ 2) :
    Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure :=
  let b := euclidDiracBasis D mI
  (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((euclidResolventDiag D hm).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Action and exact operator norm `‖L_E⁻¹‖ = 1 / √(m_R² + m_I²)` (attained at `k = 0`)
for `m_R² + m_I² > 0`. -/
theorem euclidResolventCLM_apply_and_norm (D : DiracMatrices) {mR mI : ℝ}
    (hm : 0 < mR ^ 2 + mI ^ 2) :
    (∀ p : (Fin 4 → ℤ) × Fin 4,
      euclidResolventCLM D hm (euclidDiracBasis D mI p) =
        (euclidEig D mR mI (fun μ => (p.1 μ : ℝ)) p.2)⁻¹ • euclidDiracBasis D mI p) ∧
    ‖euclidResolventCLM D hm‖ = (Real.sqrt (mR ^ 2 + mI ^ 2))⁻¹ := by
  have happly : ∀ p : (Fin 4 → ℤ) × Fin 4,
      euclidResolventCLM D hm (euclidDiracBasis D mI p) =
        (euclidEig D mR mI (fun μ => (p.1 μ : ℝ)) p.2)⁻¹ • euclidDiracBasis D mI p := by
    intro p
    have hcomp : euclidResolventCLM D hm (euclidDiracBasis D mI p) =
        (euclidDiracBasis D mI).repr.symm
          (euclidResolventDiag D hm ((euclidDiracBasis D mI).repr (euclidDiracBasis D mI p))) := rfl
    rw [hcomp]
    have hsingle : (euclidDiracBasis D mI).repr (euclidDiracBasis D mI p) = lp.single 2 p 1 := by
      ext q
      rw [HilbertBasis.repr_self]
    have hmul : euclidResolventDiag D hm (lp.single 2 p 1) =
        (euclidEig D mR mI (fun μ => (p.1 μ : ℝ)) p.2)⁻¹ • lp.single 2 p 1 := by
      ext q
      change (euclidEig D mR mI (fun μ => (q.1 μ : ℝ)) q.2)⁻¹ *
        (lp.single (E := fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2 p (1 : ℂ) q) = _
      by_cases h : q = p
      · subst h; simp [lp.single_apply]
      · simp [lp.single_apply, h]
    apply (euclidDiracBasis D mI).repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, hsingle, hmul]
  refine ⟨happly, le_antisymm ?_ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) fun f => ?_
    have hcomp : euclidResolventCLM D hm f =
        (euclidDiracBasis D mI).repr.symm
          (euclidResolventDiag D hm ((euclidDiracBasis D mI).repr f)) := rfl
    rw [hcomp, LinearIsometryEquiv.norm_map]
    have hdiag_le : ‖euclidResolventDiag D hm‖ ≤ (Real.sqrt (mR ^ 2 + mI ^ 2))⁻¹ :=
      diagLpCLM_opNorm_le _ _ _ _
    calc ‖euclidResolventDiag D hm ((euclidDiracBasis D mI).repr f)‖
        ≤ ‖euclidResolventDiag D hm‖ * ‖(euclidDiracBasis D mI).repr f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Real.sqrt (mR ^ 2 + mI ^ 2))⁻¹ * ‖(euclidDiracBasis D mI).repr f‖ :=
          mul_le_mul_of_nonneg_right hdiag_le (norm_nonneg _)
      _ = (Real.sqrt (mR ^ 2 + mI ^ 2))⁻¹ * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
  · have hv : ‖euclidDiracBasis D mI (0, 0)‖ = 1 := (euclidDiracBasis D mI).orthonormal.1 (0, 0)
    have hle := ContinuousLinearMap.le_opNorm (euclidResolventCLM D hm) (euclidDiracBasis D mI (0, 0))
    rw [happly (0, 0), norm_smul, hv, mul_one, mul_one, norm_inv] at hle
    have hsq := euclidEig_normSq D mR mI (fun μ => ((0 : Fin 4 → ℤ) μ : ℝ)) 0
    have hnorm0 : ‖euclidEig D mR mI (fun μ => ((0 : Fin 4 → ℤ) μ : ℝ)) 0‖ =
        Real.sqrt (mR ^ 2 + mI ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      congr 1
      simp [euclidNormSq]
    rwa [hnorm0] at hle

/-! ## Section 2: Rotated Time Contour `ϑ ∈ (0, π / 2]`, Minkowski `ϑ = 0`, Jordan Blocks & Convergence -/

/-- Rotated momentum slash `e^{iϑ} p_0 γ⁰ - ∑_{j=1}^3 p_j γʲ`. -/
def rotSlash (D : DiracMatrices) (v : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • D.g 0 -
    ((p 1 : ℂ) • D.g 1 + (p 2 : ℂ) • D.g 2 + (p 3 : ℂ) • D.g 3)

/-- Traceless part `B_ϑ(p) = rotSlash D v p - i m_I γ⁵` of the rotated Dirac symbol. -/
def rotB (D : DiracMatrices) (v mI : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  rotSlash D v p - (Complex.I * (mI : ℂ)) • D.g5

/-- Rotated massive Dirac symbol `L_ϑ(p) = e^{iϑ} p_0 γ⁰ - ∑ p_j γʲ - (m_R I_4 + i m_I γ⁵)`. -/
def rotSymbol (D : DiracMatrices) (v mR mI : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  -(mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + rotB D v mI p

/-- Rationalized numerator `N_ϑ(p) = e^{iϑ} p_0 γ⁰ - ∑ p_j γʲ + m_R I_4 - i m_I γ⁵`
(`m_R` flips sign while `-i m_I γ⁵` keeps its sign). -/
def rotNum (D : DiracMatrices) (v mR mI : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + rotB D v mI p

/-- Spatial squared norm `p_1² + p_2² + p_3²`. -/
def spatialNormSq (p : Fin 4 → ℝ) : ℝ := p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2

/-- Discriminant `Δ_ϑ(p) = e^{2iϑ} p_0² - ‖p⃗‖² - m_I²` of `rotB D v mI p`. -/
def rotDisc (v mI : ℝ) (p : Fin 4 → ℝ) : ℂ :=
  Complex.exp (2 * (v : ℂ) * Complex.I) * (p 0 : ℂ) ^ 2 -
    ((spatialNormSq p + mI ^ 2 : ℝ) : ℂ)

/-- Quadratic denominator `Q_ϑ(p) = e^{2iϑ} p_0² - ‖p⃗‖² - m_R² - m_I²`. -/
def rotQuad (v mR mI : ℝ) (p : Fin 4 → ℝ) : ℂ :=
  Complex.exp (2 * (v : ℂ) * Complex.I) * (p 0 : ℂ) ^ 2 -
    ((spatialNormSq p + mR ^ 2 + mI ^ 2 : ℝ) : ℂ)

/-- Matrix inverse `L_ϑ(p)⁻¹ = Q_ϑ(p)⁻¹ • N_ϑ(p)` (totalized at `Q_ϑ(p) = 0`). -/
def rotInv (D : DiracMatrices) (v mR mI : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (rotQuad v mR mI p)⁻¹ • rotNum D v mR mI p

/-- Exact analytic continuation from Euclidean to rotated angle `ϑ` (`Ai:2020ptm#EQ-21, #EQ-26`):
substituting `k_0 = +i e^{iϑ} p_0` and `k_j = p_j` into `-L_E(k)` recovers `rotSymbol D v mR mI p`
identically; at `ϑ = π/2` this equals `-euclidSymbol D mR mI (![-p 0, p 1, p 2, p 3])`. -/
theorem rotSymbol_eq_neg_euclid_continuation (D : DiracMatrices) (v mR mI : ℝ) (p : Fin 4 → ℝ) :
    rotSymbol D v mR mI p =
      -(Complex.I • ((Complex.I * Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • D.gE 0 +
          (p 1 : ℂ) • D.gE 1 + (p 2 : ℂ) • D.gE 2 + (p 3 : ℂ) • D.gE 3 +
          (mI : ℂ) • D.g5) + (mR : ℂ) • 1) ∧
    rotSymbol D (Real.pi / 2) mR mI p =
      -euclidSymbol D mR mI ![-(p 0), p 1, p 2, p 3] := by
  have hgE0 : D.gE 0 = D.g 0 := by simp [DiracMatrices.gE]
  have hgEj (j : Fin 4) (hj : j ≠ 0) : Complex.I • D.gE j = D.g j := by
    simp [DiracMatrices.gE, hj, smul_smul, Complex.I_mul_I]
  constructor
  · unfold rotSymbol rotB rotSlash
    rw [hgE0, smul_add, smul_add, smul_add, smul_add,
      smul_comm Complex.I (p 1 : ℂ), hgEj 1 (by decide),
      smul_comm Complex.I (p 2 : ℂ), hgEj 2 (by decide),
      smul_comm Complex.I (p 3 : ℂ), hgEj 3 (by decide),
      smul_smul, smul_smul]
    have hI : Complex.I * (Complex.I * Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) =
        -(Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) := by
      have := Complex.I_mul_I
      linear_combination (Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) * this
    rw [hI]
    simp only [neg_smul, neg_add, neg_neg, sub_eq_add_neg]
    abel
  · unfold rotSymbol rotB rotSlash euclidSymbol euclidHerm
    rw [Fin.sum_univ_four]
    have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      push_cast; exact Complex.exp_pi_div_two_mul_I
    simp only [hexp, hgE0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_add]
    rw [smul_comm Complex.I (p 1 : ℂ), hgEj 1 (by decide),
      smul_comm Complex.I (p 2 : ℂ), hgEj 2 (by decide),
      smul_comm Complex.I (p 3 : ℂ), hgEj 3 (by decide)]
    have h0 : Complex.I • (-(p 0 : ℂ)) • D.g 0 = -((Complex.I * (p 0 : ℂ)) • D.g 0) := by
      rw [smul_smul, mul_neg, neg_smul]
    rw [Complex.ofReal_neg, h0, smul_smul, neg_smul, neg_add, neg_add, neg_add, neg_add, neg_add,
      neg_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add]
    abel

lemma rotSlash_sq (D : DiracMatrices) (v : ℝ) (p : Fin 4 → ℝ) :
    rotSlash D v p * rotSlash D v p =
      (Complex.exp (2 * (v : ℂ) * Complex.I) * (p 0 : ℂ) ^ 2 - (spatialNormSq p : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  let a : Fin 4 → ℂ := ![Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ), -(p 1 : ℂ), -(p 2 : ℂ), -(p 3 : ℂ)]
  have hsum : rotSlash D v p = ∑ μ : Fin 4, a μ • D.g μ := by
    rw [Fin.sum_univ_four]
    unfold rotSlash
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, neg_smul, sub_eq_add_neg, neg_add]
    abel
  rw [hsum]
  have hpair :
      (∑ μ : Fin 4, a μ • D.g μ) * (∑ ν : Fin 4, a ν • D.g ν) +
      (∑ μ : Fin 4, a μ • D.g μ) * (∑ ν : Fin 4, a ν • D.g ν) =
      (2 * (Complex.exp (2 * (v : ℂ) * Complex.I) * (p 0 : ℂ) ^ 2 - (spatialNormSq p : ℂ))) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm]
    have hswap :
        (∑ μ : Fin 4, ∑ ν : Fin 4, (a μ * a ν) • (D.g μ * D.g ν)) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, (a μ * a ν) • (D.g ν * D.g μ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro μ _
      apply Finset.sum_congr rfl; intro ν _
      rw [mul_comm (a ν) (a μ)]
    nth_rw 2 [hswap]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← smul_add, D.anticomm, smul_smul]
    simp only [minkEta, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    rw [Fin.sum_univ_four]
    simp only [Fin.reduceEq, ↓reduceIte, ← add_smul]
    congr 1
    simp only [a, spatialNormSq, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    have hexp2 : Complex.exp ((v : ℂ) * Complex.I) * Complex.exp ((v : ℂ) * Complex.I) =
        Complex.exp (2 * (v : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; ring
    push_cast
    linear_combination 2 * (p 0 : ℂ) ^ 2 * hexp2
  have h2 : (2 : ℂ) • ((∑ μ : Fin 4, a μ • D.g μ) * (∑ ν : Fin 4, a ν • D.g ν)) =
      (2 : ℂ) • ((Complex.exp (2 * (v : ℂ) * Complex.I) * (p 0 : ℂ) ^ 2 - (spatialNormSq p : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    rw [two_smul, hpair, smul_smul]
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- `B_ϑ(p)² = Δ_ϑ(p) I_4` identically for all `ϑ, m_I, p`. -/
theorem rotB_sq (D : DiracMatrices) (v mI : ℝ) (p : Fin 4 → ℝ) :
    rotB D v mI p * rotB D v mI p = rotDisc v mI p • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hanti : rotSlash D v p * D.g5 + D.g5 * rotSlash D v p = 0 := by
    unfold rotSlash
    have ha (μ : Fin 4) : D.g μ * D.g5 + D.g5 * D.g μ = 0 := by
      rw [add_comm]; exact D.g5_anticomm μ
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3
    have e0 : D.g 0 * D.g5 = -(D.g5 * D.g 0) := eq_neg_of_add_eq_zero_left h0
    have e1 : D.g 1 * D.g5 = -(D.g5 * D.g 1) := eq_neg_of_add_eq_zero_left h1
    have e2 : D.g 2 * D.g5 = -(D.g5 * D.g 2) := eq_neg_of_add_eq_zero_left h2
    have e3 : D.g 3 * D.g5 = -(D.g5 * D.g 3) := eq_neg_of_add_eq_zero_left h3
    rw [e0, e1, e2, e3]
    simp only [smul_neg]
    abel
  unfold rotB
  rw [sub_mul, mul_sub, mul_sub, rotSlash_sq, smul_mul_smul_comm, D.g5_sq,
    mul_smul_comm, smul_mul_assoc]
  have hmid : (Complex.I * (mI : ℂ)) • (rotSlash D v p * D.g5) +
      (Complex.I * (mI : ℂ)) • (D.g5 * rotSlash D v p) = 0 := by
    rw [← smul_add, hanti, smul_zero]
  have hcomb :
      (Complex.exp (2 * (v : ℂ) * Complex.I) * (p 0 : ℂ) ^ 2 - (spatialNormSq p : ℂ)) •
        (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        (Complex.I * (mI : ℂ)) • (rotSlash D v p * D.g5) -
      ((Complex.I * (mI : ℂ)) • (D.g5 * rotSlash D v p) -
        ((Complex.I * (mI : ℂ)) * (Complex.I * (mI : ℂ))) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) =
      (Complex.exp (2 * (v : ℂ) * Complex.I) * (p 0 : ℂ) ^ 2 - (spatialNormSq p : ℂ)) • 1 +
        ((Complex.I * (mI : ℂ)) * (Complex.I * (mI : ℂ))) • 1 -
        ((Complex.I * (mI : ℂ)) • (rotSlash D v p * D.g5) +
          (Complex.I * (mI : ℂ)) • (D.g5 * rotSlash D v p)) := by abel
  rw [hcomb, hmid, sub_zero, ← add_smul]
  congr 1
  unfold rotDisc
  push_cast
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (mI : ℂ) ^ 2 * hI

/-- Exact algebraic rationalized inverse identity (`Ai:2020ptm#EQ-26, #EQ-36`):
`L_ϑ(p) N_ϑ(p) = N_ϑ(p) L_ϑ(p) = Q_ϑ(p) I_4`. -/
theorem rotSymbol_mul_rotNum (D : DiracMatrices) (v mR mI : ℝ) (p : Fin 4 → ℝ) :
    rotSymbol D v mR mI p * rotNum D v mR mI p = rotQuad v mR mI p • 1 ∧
    rotNum D v mR mI p * rotSymbol D v mR mI p = rotQuad v mR mI p • 1 := by
  have h (s : ℂ) : (s • (1 : Matrix (Fin 4) (Fin 4) ℂ) + rotB D v mI p) *
      ((-s) • 1 + rotB D v mI p) = (rotDisc v mI p - s ^ 2) • 1 := by
    rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, Matrix.one_mul,
      smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, rotB_sq, neg_smul]
    calc (s * -s) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + s • rotB D v mI p +
          (-(s • rotB D v mI p) + rotDisc v mI p • 1)
        = (rotDisc v mI p + s * -s) • 1 := by rw [add_smul]; abel
      _ = (rotDisc v mI p - s ^ 2) • 1 := by congr 1; ring
  have hq : rotDisc v mI p - (mR : ℂ) ^ 2 = rotQuad v mR mI p := by
    unfold rotDisc rotQuad; push_cast; ring
  constructor
  · have h1 := h (-(mR : ℂ))
    simp only [neg_neg, neg_sq, hq] at h1
    simpa [rotSymbol, rotNum, neg_smul] using h1
  · have h2 := h (mR : ℂ)
    rw [hq] at h2
    simpa [rotSymbol, rotNum, neg_smul] using h2

/-- Two-sided inverse whenever `rotQuad v mR mI p ≠ 0`. -/
theorem rotSymbol_mul_rotInv (D : DiracMatrices) (v mR mI : ℝ) (p : Fin 4 → ℝ)
    (hq : rotQuad v mR mI p ≠ 0) :
    rotSymbol D v mR mI p * rotInv D v mR mI p = 1 ∧
    rotInv D v mR mI p * rotSymbol D v mR mI p = 1 := by
  unfold rotInv
  have h := rotSymbol_mul_rotNum D v mR mI p
  exact ⟨by rw [mul_smul_comm, h.1, smul_smul, inv_mul_cancel₀ hq, one_smul],
         by rw [smul_mul_assoc, h.2, smul_smul, inv_mul_cancel₀ hq, one_smul]⟩

/-- Exact algebraic identity for `‖e^{2iϑ} a - b‖²` for all `ϑ, a, b ∈ ℝ`:
`‖e^{2iϑ} a - b‖² = (a + b)² sin² ϑ + (a - b)² cos² ϑ`. -/
lemma norm_sq_cexp_two_mul_sub (v a b : ℝ) :
    ‖Complex.exp (2 * (v : ℂ) * Complex.I) * (a : ℂ) - (b : ℂ)‖ ^ 2 =
      (a + b) ^ 2 * Real.sin v ^ 2 + (a - b) ^ 2 * Real.cos v ^ 2 := by
  have hexp : Complex.exp (2 * (v : ℂ) * Complex.I) =
      (Real.cos (2 * v) : ℂ) + (Real.sin (2 * v) : ℂ) * Complex.I := by
    rw [show 2 * (v : ℂ) * Complex.I = ((2 * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
  rw [hexp, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.sub_im, Complex.mul_im, Complex.add_im,
    mul_zero, sub_zero, mul_one, add_zero]
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have hcs : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
  have hcs4 : Real.cos v ^ 4 = (1 - Real.sin v ^ 2) ^ 2 := by
    rw [show Real.cos v ^ 4 = (Real.cos v ^ 2) ^ 2 by ring, hcs]
  ring_nf
  rw [hcs4, hcs]
  ring

/-- For `ϑ ∈ (0, π / 2]`, `‖Q_ϑ(p)‖ ≥ sin ϑ · (‖p‖² + m_R² + m_I²)`. -/
theorem rotQuad_norm_ge (v mR mI : ℝ) (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2) (p : Fin 4 → ℝ) :
    Real.sin v * (euclidNormSq p + mR ^ 2 + mI ^ 2) ≤ ‖rotQuad v mR mI p‖ := by
  have hsin : 0 ≤ Real.sin v := Real.sin_nonneg_of_nonneg_of_le_pi hv0.le (by linarith [Real.pi_pos])
  have hsum : p 0 ^ 2 + (spatialNormSq p + mR ^ 2 + mI ^ 2) = euclidNormSq p + mR ^ 2 + mI ^ 2 := by
    unfold euclidNormSq spatialNormSq; rw [Fin.sum_univ_four]; ring
  have hsq : (Real.sin v * (euclidNormSq p + mR ^ 2 + mI ^ 2)) ^ 2 ≤ ‖rotQuad v mR mI p‖ ^ 2 := by
    unfold rotQuad
    rw [show (p 0 : ℂ) ^ 2 = ((p 0 ^ 2 : ℝ) : ℂ) by push_cast; ring,
      norm_sq_cexp_two_mul_sub, hsum]
    nlinarith [sq_nonneg ((p 0 ^ 2 - (spatialNormSq p + mR ^ 2 + mI ^ 2)) * Real.cos v)]
  have hnonneg : 0 ≤ Real.sin v * (euclidNormSq p + mR ^ 2 + mI ^ 2) :=
    mul_nonneg hsin (by linarith [euclidNormSq_nonneg p, sq_nonneg mR, sq_nonneg mI])
  nlinarith [norm_nonneg (rotQuad v mR mI p)]

/-- Zeros of `Q_ϑ(p)` for `ϑ ∈ (0, π / 2]`:
if `m_R² + m_I² > 0`, `Q_ϑ(p) ≠ 0` for every `p : Fin 4 → ℝ`;
if `m_R = m_I = 0`, `Q_ϑ(p) = 0 ↔ p = 0`. -/
theorem rotQuad_ne_zero_of_pos_angle (v mR mI : ℝ) (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2) :
    (0 < mR ^ 2 + mI ^ 2 → ∀ p : Fin 4 → ℝ, rotQuad v mR mI p ≠ 0) ∧
    (∀ p : Fin 4 → ℝ, rotQuad v 0 0 p = 0 ↔ p = 0) := by
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  constructor
  · intro hm p h0
    have hge := rotQuad_norm_ge v mR mI hv0 hv1 p
    rw [h0, norm_zero] at hge
    have hpos : 0 < Real.sin v * (euclidNormSq p + mR ^ 2 + mI ^ 2) :=
      mul_pos hsin (by linarith [euclidNormSq_nonneg p])
    linarith
  · intro p
    constructor
    · intro h0
      have hge := rotQuad_norm_ge v 0 0 hv0 hv1 p
      rw [h0, norm_zero] at hge
      have hle : euclidNormSq p ≤ 0 := by nlinarith
      exact (euclidNormSq_eq_zero_iff p).mp (le_antisymm hle (euclidNormSq_nonneg p))
    · rintro rfl
      simp [rotQuad, spatialNormSq]

/-- Zeros of the discriminant `Δ_ϑ(p)` for `ϑ ∈ (0, π / 2]`:
`Δ_ϑ(p) = 0 ↔ p = 0 ∧ m_I = 0` (where `L_ϑ(0) = -m_R I_4` is scalar). -/
theorem rotDisc_eq_zero_iff_of_pos_angle (v mI : ℝ) (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2)
    (p : Fin 4 → ℝ) :
    rotDisc v mI p = 0 ↔ p = 0 ∧ mI = 0 := by
  have hdisc : rotDisc v mI p = rotQuad v 0 mI p := by
    unfold rotDisc rotQuad; simp
  rw [hdisc]
  constructor
  · intro h0
    have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
    have hge := rotQuad_norm_ge v 0 mI hv0 hv1 p
    rw [h0, norm_zero] at hge
    have hle : euclidNormSq p + mI ^ 2 ≤ 0 := by nlinarith
    have hp0 : euclidNormSq p = 0 := le_antisymm (by linarith [sq_nonneg mI]) (euclidNormSq_nonneg p)
    have hm0 : mI ^ 2 = 0 := le_antisymm (by linarith [euclidNormSq_nonneg p]) (sq_nonneg mI)
    exact ⟨(euclidNormSq_eq_zero_iff p).mp hp0, sq_eq_zero_iff.mp hm0⟩
  · rintro ⟨rfl, rfl⟩
    simp [rotQuad, spatialNormSq]

/-- Oblique spectral projectors `Π_±(ϑ, p) = (1/2) (I_4 ± Δ_ϑ(p)^{-1/2} B_ϑ(p))`
diagonalizing `rotSymbol D v mR mI p` whenever `Δ_ϑ(p) ≠ 0`. -/
def rotProj (D : DiracMatrices) (v mI : ℝ) (p : Fin 4 → ℝ) (sgn : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 : ℂ) / 2) • ((1 : Matrix (Fin 4) (Fin 4) ℂ) +
    (sgn * (T001_95.csqrt (rotDisc v mI p))⁻¹) • rotB D v mI p)

/-- Complete spectral decomposition of `rotSymbol D v mR mI p` whenever `Δ_ϑ(p) ≠ 0`, and of
`rotInv D v mR mI p` when additionally `Q_ϑ(p) ≠ 0` (for `ϑ ∈ (0, π / 2]`, `Δ_ϑ(p) ≠ 0` holds
for every `(p, m_I) ≠ (0, 0)`, while at `(p, m_I) = (0, 0)` the symbol is scalar `-m_R I_4`).
The eigenbasis across the full positive-angle interval is given by
`rotSymbol_eigenbasis_of_pos_angle` below. -/
theorem rotSymbol_spectral_projectors (D : DiracMatrices) (v mR mI : ℝ) (p : Fin 4 → ℝ)
    (hΔ : rotDisc v mI p ≠ 0) :
    let Ppos := rotProj D v mI p 1
    let Pneg := rotProj D v mI p (-1)
    let ξpos := -(mR : ℂ) + T001_95.csqrt (rotDisc v mI p)
    let ξneg := -(mR : ℂ) - T001_95.csqrt (rotDisc v mI p)
    Ppos + Pneg = 1 ∧
    Ppos * Ppos = Ppos ∧
    Pneg * Pneg = Pneg ∧
    Ppos * Pneg = 0 ∧
    Pneg * Ppos = 0 ∧
    rotSymbol D v mR mI p = ξpos • Ppos + ξneg • Pneg ∧
    (rotQuad v mR mI p ≠ 0 →
      rotInv D v mR mI p = ξpos⁻¹ • Ppos + ξneg⁻¹ • Pneg) := by
  intro Ppos Pneg ξpos ξneg
  set s : ℂ := T001_95.csqrt (rotDisc v mI p)
  have hs_ne : s ≠ 0 := T001_95.csqrt_ne_zero hΔ
  have hs_sq : s ^ 2 = rotDisc v mI p := T001_95.csqrt_sq (rotDisc v mI p)
  have hsum : Ppos + Pneg = 1 := by
    simp only [Ppos, Pneg, rotProj, one_mul, neg_mul, neg_smul, ← smul_add]
    have h1 : (1 : Matrix (Fin 4) (Fin 4) ℂ) + s⁻¹ • rotB D v mI p +
        (1 + -(s⁻¹ • rotB D v mI p)) = (2 : ℂ) • 1 := by
      rw [two_smul]; abel
    rw [h1, smul_smul]
    norm_num
  have hidem (ε : ℂ) (hε : ε ^ 2 = 1) : rotProj D v mI p ε * rotProj D v mI p ε = rotProj D v mI p ε := by
    unfold rotProj
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
      mul_smul_comm, Matrix.one_mul, smul_mul_smul_comm, rotB_sq, smul_smul]
    have hsc : ε * s⁻¹ * (ε * s⁻¹) * rotDisc v mI p = 1 := by
      calc ε * s⁻¹ * (ε * s⁻¹) * rotDisc v mI p = ε ^ 2 * ((s ^ 2)⁻¹ * rotDisc v mI p) := by ring
        _ = 1 * ((rotDisc v mI p)⁻¹ * rotDisc v mI p) := by rw [hε, hs_sq]
        _ = 1 := by rw [one_mul, inv_mul_cancel₀ hΔ]
    rw [hsc, one_smul]
    have h2 : (1 : Matrix (Fin 4) (Fin 4) ℂ) + (ε * s⁻¹) • rotB D v mI p +
        ((ε * s⁻¹) • rotB D v mI p + 1) = (2 : ℂ) • (1 + (ε * s⁻¹) • rotB D v mI p) := by
      rw [two_smul]; abel
    rw [h2, smul_smul]
    congr 1; norm_num
  have horth (ε : ℂ) (hε : ε ^ 2 = 1) : rotProj D v mI p ε * rotProj D v mI p (-ε) = 0 := by
    unfold rotProj
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
      mul_smul_comm, Matrix.one_mul, smul_mul_smul_comm, rotB_sq, smul_smul]
    have hsc : ε * s⁻¹ * (-ε * s⁻¹) * rotDisc v mI p = -1 := by
      calc ε * s⁻¹ * (-ε * s⁻¹) * rotDisc v mI p = -(ε ^ 2 * ((s ^ 2)⁻¹ * rotDisc v mI p)) := by ring
        _ = -(1 * ((rotDisc v mI p)⁻¹ * rotDisc v mI p)) := by rw [hε, hs_sq]
        _ = -1 := by rw [one_mul, inv_mul_cancel₀ hΔ]
    rw [hsc, neg_one_smul, neg_mul, neg_smul]
    have h0 : (1 : Matrix (Fin 4) (Fin 4) ℂ) + -((ε * s⁻¹) • rotB D v mI p) +
        ((ε * s⁻¹) • rotB D v mI p + -1) = 0 := by abel
    rw [h0, smul_zero]
  have hspec : rotSymbol D v mR mI p = ξpos • Ppos + ξneg • Pneg := by
    simp only [Ppos, Pneg, rotProj, one_mul, neg_mul, neg_smul, smul_add, smul_neg, smul_smul]
    have hc1 : ξpos * (1 / 2 : ℂ) + ξneg * (1 / 2 : ℂ) = -(mR : ℂ) := by
      dsimp only [ξpos, ξneg]; ring
    have hc2 : ξpos * (1 / 2 * s⁻¹) - ξneg * (1 / 2 * s⁻¹) = 1 := by
      dsimp only [ξpos, ξneg]
      have : (-(mR : ℂ) + s) * (1 / 2 * s⁻¹) - (-(mR : ℂ) - s) * (1 / 2 * s⁻¹) = s * s⁻¹ := by ring
      rw [this, mul_inv_cancel₀ hs_ne]
    calc rotSymbol D v mR mI p = -(mR : ℂ) • 1 + (1 : ℂ) • rotB D v mI p := by
            unfold rotSymbol; rw [one_smul]
      _ = (ξpos * (1 / 2) + ξneg * (1 / 2)) • 1 +
            (ξpos * (1 / 2 * s⁻¹) - ξneg * (1 / 2 * s⁻¹)) • rotB D v mI p := by rw [hc1, hc2]
      _ = (ξpos * (1 / 2)) • 1 + (ξpos * (1 / 2 * s⁻¹)) • rotB D v mI p +
            ((ξneg * (1 / 2)) • 1 + -((ξneg * (1 / 2 * s⁻¹)) • rotB D v mI p)) := by
            rw [add_smul, sub_smul]; abel
  have hneg_pos : Pneg * Ppos = 0 := by simpa [Ppos, Pneg] using horth (-1) (by norm_num)
  refine ⟨hsum, hidem 1 (by norm_num), hidem (-1) (by norm_num),
    horth 1 (by norm_num), hneg_pos, hspec, ?_⟩
  intro hq
  have hprod : ξpos * ξneg = -rotQuad v mR mI p := by
    dsimp only [ξpos, ξneg]
    have : (-(mR : ℂ) + s) * (-(mR : ℂ) - s) = (mR : ℂ) ^ 2 - s ^ 2 := by ring
    rw [this, hs_sq]; unfold rotDisc rotQuad; push_cast; ring
  have hξpos_ne : ξpos ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact hq (neg_eq_zero.mp hprod.symm)
  have hξneg_ne : ξneg ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; exact hq (neg_eq_zero.mp hprod.symm)
  have hright : rotSymbol D v mR mI p * (ξpos⁻¹ • Ppos + ξneg⁻¹ • Pneg) = 1 := by
    rw [hspec, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, smul_mul_smul_comm, hidem 1 (by norm_num), hidem (-1) (by norm_num),
      horth 1 (by norm_num), hneg_pos, smul_zero, smul_zero,
      add_zero, zero_add, mul_inv_cancel₀ hξpos_ne, mul_inv_cancel₀ hξneg_ne, one_smul, one_smul,
      hsum]
  have hinv := (rotSymbol_mul_rotInv D v mR mI p hq).2
  calc rotInv D v mR mI p = rotInv D v mR mI p * 1 := (Matrix.mul_one _).symm
    _ = rotInv D v mR mI p * (rotSymbol D v mR mI p * (ξpos⁻¹ • Ppos + ξneg⁻¹ • Pneg)) := by
          rw [hright]
    _ = (rotInv D v mR mI p * rotSymbol D v mR mI p) * (ξpos⁻¹ • Ppos + ξneg⁻¹ • Pneg) := by
          rw [Matrix.mul_assoc]
    _ = ξpos⁻¹ • Ppos + ξneg⁻¹ • Pneg := by rw [hinv, Matrix.one_mul]

/-- The images of complementary spectral projectors span the vector space, even
when the projectors are oblique. Select a basis from their eigenvectors. -/
theorem eigenbasis_of_projectors
    {L P Q : Matrix (Fin 4) (Fin 4) ℂ} {α β : ℂ}
    (hsum : P + Q = 1) (hP : L * P = α • P) (hQ : L * Q = β • Q) :
    ∃ b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ), ∀ i, ∃ ξ : ℂ, L *ᵥ b i = ξ • b i := by
  classical
  let E : Set (Fin 4 → ℂ) := {u | ∃ ξ : ℂ, L *ᵥ u = ξ • u}
  have hspan : Submodule.span ℂ E = ⊤ := by
    refine top_unique fun u _ => ?_
    have hsplit : P *ᵥ u + Q *ᵥ u = u := by
      rw [← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
    rw [← hsplit]
    apply Submodule.add_mem
    · exact Submodule.subset_span (show P *ᵥ u ∈ E from
        ⟨α, by rw [Matrix.mulVec_mulVec, hP, Matrix.smul_mulVec]⟩)
    · exact Submodule.subset_span (show Q *ᵥ u ∈ E from
        ⟨β, by rw [Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec]⟩)
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℂ E
  rw [hspan] at hsp
  let b : Module.Basis s ℂ (Fin 4 → ℂ) := Module.Basis.mk hli
    (by rw [← hsp, Subtype.range_coe_subtype, Set.ofPred_mem_eq])
  let e := b.indexEquiv (Pi.basisFun ℂ (Fin 4))
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, show b (e.symm i) = (e.symm i).val from
    Module.Basis.mk_apply _ _ _]
  exact hs (e.symm i).property

/-- For real momentum and masses and `0 < v ≤ π / 2`, the free rotated symbol
has a complex basis of four eigenvectors. At zero discriminant the symbol is
scalar and the coordinate basis suffices.
`Ai:2020ptm#EQ-26`, `CPlimits.tex` L812–835. -/
theorem rotSymbol_eigenbasis_of_pos_angle (D : DiracMatrices) (v mR mI : ℝ)
    (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2) (p : Fin 4 → ℝ) :
    ∃ b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ), ∀ i, ∃ ξ : ℂ,
      rotSymbol D v mR mI p *ᵥ b i = ξ • b i := by
  by_cases hΔ : rotDisc v mI p = 0
  · obtain ⟨rfl, rfl⟩ := (rotDisc_eq_zero_iff_of_pos_angle v mI hv0 hv1 p).mp hΔ
    refine ⟨Pi.basisFun ℂ (Fin 4), fun i => ⟨-(mR : ℂ), ?_⟩⟩
    have hscalar : rotSymbol D v mR 0 0 = -(mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      simp [rotSymbol, rotB, rotSlash]
    rw [hscalar, Matrix.smul_mulVec, Matrix.one_mulVec]
  · obtain ⟨hsum, hpp, hqq, hpq, hqp, hL, _⟩ := rotSymbol_spectral_projectors D v mR mI p hΔ
    refine eigenbasis_of_projectors (α := -(mR : ℂ) + T001_95.csqrt (rotDisc v mI p))
      (β := -(mR : ℂ) - T001_95.csqrt (rotDisc v mI p)) hsum ?_ ?_
    · rw [hL, add_mul, smul_mul_assoc, smul_mul_assoc, hpp, hqp, smul_zero, add_zero]
    · rw [hL, add_mul, smul_mul_assoc, smul_mul_assoc, hpq, hqq, smul_zero, zero_add]

/-- Helper: Hilbert-Schmidt / Frobenius inner product bound proving `rotB D 0 mI p ≠ 0`
whenever `p ≠ 0` or `mI ≠ 0`. -/
lemma rotB_zero_ne_zero (D : DiracMatrices) (mI : ℝ) (p : Fin 4 → ℝ)
    (hne : p ≠ 0 ∨ mI ≠ 0) : rotB D 0 mI p ≠ 0 := by
  intro h0
  -- Pair `rotB D 0 mI p` with each basis matrix `g 0, g 1, g 2, g 3, g5` via `trace`
  have htr_g (μ : Fin 4) : (D.g μ * rotB D 0 mI p).trace = 0 := by rw [h0, Matrix.mul_zero, Matrix.trace_zero]
  have htr_g5 : (D.g5 * rotB D 0 mI p).trace = 0 := by rw [h0, Matrix.mul_zero, Matrix.trace_zero]
  have htr_prod_ne (μ ν : Fin 4) (h : μ ≠ ν) : (D.g μ * D.g ν).trace = 0 := by
    have ha := D.g_anticomm_of_ne h
    have h1 : (D.g μ * D.g ν).trace + (D.g ν * D.g μ).trace = 0 := by
      rw [← Matrix.trace_add, ha, Matrix.trace_zero]
    rw [Matrix.trace_mul_comm (D.g ν) (D.g μ)] at h1
    exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * (D.g μ * D.g ν).trace = 0)).resolve_left
      two_ne_zero
  have htr_g_g5 (μ : Fin 4) : (D.g μ * D.g5).trace = 0 := by
    have ha := D.g5_anticomm μ
    have h1 : (D.g5 * D.g μ).trace + (D.g μ * D.g5).trace = 0 := by
      rw [← Matrix.trace_add, ha, Matrix.trace_zero]
    rw [Matrix.trace_mul_comm D.g5 (D.g μ)] at h1
    exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * (D.g μ * D.g5).trace = 0)).resolve_left
      two_ne_zero
  have hp0 : p 0 = 0 := by
    have h := htr_g 0
    unfold rotB rotSlash at h
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_sub, mul_add,
      mul_smul_comm, D.g0_sq, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
      htr_prod_ne 0 1 (by decide), htr_prod_ne 0 2 (by decide), htr_prod_ne 0 3 (by decide),
      htr_g_g5 0, mul_zero, add_zero, sub_zero] at h
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by norm_num))
  have hpj (j : Fin 4) (hj : j ≠ 0) : p j = 0 := by
    have h := htr_g j
    unfold rotB rotSlash at h
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_sub, mul_add,
      mul_smul_comm, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
      htr_g_g5 j, mul_zero, sub_zero] at h
    fin_cases j
    · exact absurd rfl hj
    · dsimp only at h ⊢
      change (p 0 : ℂ) * (D.g 1 * D.g 0).trace - ((p 1 : ℂ) * (D.g 1 * D.g 1).trace +
        (p 2 : ℂ) * (D.g 1 * D.g 2).trace + (p 3 : ℂ) * (D.g 1 * D.g 3).trace) = 0 at h
      rw [D.gi_sq (by decide : (1 : Fin 4) ≠ 0), htr_prod_ne 1 0 (by decide),
        htr_prod_ne 1 2 (by decide), htr_prod_ne 1 3 (by decide)] at h
      simp only [Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
        mul_zero, zero_sub, add_zero, mul_neg, neg_neg] at h
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by norm_num))
    · dsimp only at h ⊢
      change (p 0 : ℂ) * (D.g 2 * D.g 0).trace - ((p 1 : ℂ) * (D.g 2 * D.g 1).trace +
        (p 2 : ℂ) * (D.g 2 * D.g 2).trace + (p 3 : ℂ) * (D.g 2 * D.g 3).trace) = 0 at h
      rw [D.gi_sq (by decide : (2 : Fin 4) ≠ 0), htr_prod_ne 2 0 (by decide),
        htr_prod_ne 2 1 (by decide), htr_prod_ne 2 3 (by decide)] at h
      simp only [Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
        mul_zero, zero_sub, zero_add, add_zero, mul_neg, neg_neg] at h
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by norm_num))
    · dsimp only at h ⊢
      change (p 0 : ℂ) * (D.g 3 * D.g 0).trace - ((p 1 : ℂ) * (D.g 3 * D.g 1).trace +
        (p 2 : ℂ) * (D.g 3 * D.g 2).trace + (p 3 : ℂ) * (D.g 3 * D.g 3).trace) = 0 at h
      rw [D.gi_sq (by decide : (3 : Fin 4) ≠ 0), htr_prod_ne 3 0 (by decide),
        htr_prod_ne 3 1 (by decide), htr_prod_ne 3 2 (by decide)] at h
      simp only [Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
        mul_zero, zero_sub, zero_add, mul_neg, neg_neg] at h
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by norm_num))
  have hmI : mI = 0 := by
    have h := htr_g5
    unfold rotB rotSlash at h
    have hg5g (μ : Fin 4) : (D.g5 * D.g μ).trace = 0 := by
      rw [Matrix.trace_mul_comm]; exact htr_g_g5 μ
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_sub, mul_add,
      mul_smul_comm, D.g5_sq, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul,
      hg5g 0, hg5g 1, hg5g 2, hg5g 3, mul_zero, add_zero, sub_zero, zero_sub, neg_eq_zero] at h
    have h1 : Complex.I * (mI : ℂ) = 0 := (mul_eq_zero.mp h).resolve_right (by norm_num)
    exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero)
  rcases hne with hp_ne | hm_ne
  · apply hp_ne
    funext μ
    by_cases hμ : μ = 0
    · subst hμ; exact hp0
    · exact hpj μ hμ
  · exact hm_ne hmI

/-- **Minkowski defectiveness / Jordan-block obstruction at `ϑ = 0`:**
whenever `p_0² - ‖p⃗‖² = m_I²` and `p ≠ 0` (the entire 3D hyperboloid when `m_I ≠ 0`, or the
punctured light cone when `m_I = 0`), `rotB D 0 mI p` is nonzero nilpotent of index `2`, so
`rotSymbol D 0 mR mI p` is **NOT diagonalizable** over `ℂ`. -/
theorem rotSymbol_zero_not_diagonalizable (D : DiracMatrices) (mR mI : ℝ) (p : Fin 4 → ℝ)
    (hcone : p 0 ^ 2 - spatialNormSq p = mI ^ 2) (hp : p ≠ 0) :
    rotB D 0 mI p ≠ 0 ∧
    rotB D 0 mI p * rotB D 0 mI p = 0 ∧
    ¬ ∃ (S : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) (d : Fin 4 → ℂ),
      (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * rotSymbol D 0 mR mI p *
        (↑S : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.diagonal d := by
  have hΔ : rotDisc 0 mI p = 0 := by
    unfold rotDisc
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    have : ((p 0 ^ 2 - (spatialNormSq p + mI ^ 2) : ℝ) : ℂ) = 0 := by
      rw [show p 0 ^ 2 - (spatialNormSq p + mI ^ 2) = 0 by linarith, Complex.ofReal_zero]
    simpa [sub_eq_add_neg] using this
  have hBne : rotB D 0 mI p ≠ 0 := rotB_zero_ne_zero D mI p (Or.inl hp)
  have hBsq : rotB D 0 mI p * rotB D 0 mI p = 0 := by rw [rotB_sq, hΔ, zero_smul]
  refine ⟨hBne, hBsq, ?_⟩
  rintro ⟨S, d, hdiag⟩
  have hSinv : (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * (↑S : Matrix (Fin 4) (Fin 4) ℂ) = 1 := S.inv_val
  have hSval : (↑S : Matrix (Fin 4) (Fin 4) ℂ) * (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) = 1 := S.val_inv
  have hBdiag : (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * rotB D 0 mI p *
      (↑S : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.diagonal (fun i => d i + (mR : ℂ)) := by
    have h1 : rotB D 0 mI p = rotSymbol D 0 mR mI p + (mR : ℂ) • 1 := by
      unfold rotSymbol; rw [neg_smul]; abel
    rw [h1, mul_add, add_mul, hdiag, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, hSinv]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hd0 : ∀ i : Fin 4, d i + (mR : ℂ) = 0 := by
    intro i
    have hsq : Matrix.diagonal (fun j => d j + (mR : ℂ)) *
        Matrix.diagonal (fun j => d j + (mR : ℂ)) = 0 := by
      rw [← hBdiag]
      calc (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * rotB D 0 mI p * (↑S : Matrix (Fin 4) (Fin 4) ℂ) *
            ((↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * rotB D 0 mI p * (↑S : Matrix (Fin 4) (Fin 4) ℂ))
          = (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * rotB D 0 mI p *
              ((↑S : Matrix (Fin 4) (Fin 4) ℂ) * (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ)) *
              rotB D 0 mI p * (↑S : Matrix (Fin 4) (Fin 4) ℂ) := by simp only [Matrix.mul_assoc]
        _ = (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * (rotB D 0 mI p * rotB D 0 mI p) *
              (↑S : Matrix (Fin 4) (Fin 4) ℂ) := by
              rw [hSval, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hBsq, Matrix.mul_zero, Matrix.zero_mul]
    have hi := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i i) hsq
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.zero_apply] at hi
    exact mul_self_eq_zero.mp hi
  have hB0 : (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * rotB D 0 mI p *
      (↑S : Matrix (Fin 4) (Fin 4) ℂ) = 0 := by
    rw [hBdiag]
    ext i j
    by_cases hij : i = j <;> simp [hij, hd0]
  have hBeq0 : rotB D 0 mI p = 0 := by
    calc rotB D 0 mI p = ((↑S : Matrix (Fin 4) (Fin 4) ℂ) * (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ)) *
          rotB D 0 mI p * ((↑S : Matrix (Fin 4) (Fin 4) ℂ) * (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ)) := by
            rw [hSval, Matrix.one_mul, Matrix.mul_one]
      _ = (↑S : Matrix (Fin 4) (Fin 4) ℂ) *
            ((↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * rotB D 0 mI p * (↑S : Matrix (Fin 4) (Fin 4) ℂ)) *
            (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hB0, Matrix.mul_zero, Matrix.zero_mul]
  exact hBne hBeq0

/-! ### 2.2 Fixed-Angle Bound on `rotInv` and Convergence on `𝕋⁴` -/

/-- Unitarity `(D.g μ)ᴴ * D.g μ = 1` of the Minkowski gamma matrices. -/
lemma DiracMatrices.g_unitary (D : DiracMatrices) (μ : Fin 4) :
    (D.g μ)ᴴ * D.g μ = 1 := by
  by_cases h0 : μ = 0
  · subst h0; rw [D.g0_herm, D.g0_sq]
  · rw [D.gi_antiherm μ h0, neg_mul, D.gi_sq h0, neg_neg]

lemma DiracMatrices.g5_unitary (D : DiracMatrices) : D.g5ᴴ * D.g5 = 1 := by
  rw [D.g5_herm, D.g5_sq]

lemma unitary_mulVec_norm {M : Matrix (Fin 4) (Fin 4) ℂ} (hM : Mᴴ * M = 1)
    (w : EuclideanSpace ℂ (Fin 4)) :
    ‖(WithLp.toLp 2 (M *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ = ‖w‖ := by
  have hsq : ‖(WithLp.toLp 2 (M *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ^ 2 = ‖w‖ ^ 2 := by
    have hinner : ∀ u : EuclideanSpace ℂ (Fin 4), ((‖u‖ ^ 2 : ℝ) : ℂ) = dotProduct (star u.ofLp) u.ofLp := by
      intro u
      have h1 : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [← h1, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    have hC : ((‖(WithLp.toLp 2 (M *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ^ 2 : ℝ) : ℂ) =
        ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [hinner, hinner]
      change dotProduct (star (M *ᵥ w.ofLp)) (M *ᵥ w.ofLp) = dotProduct (star w.ofLp) w.ofLp
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hM, Matrix.vecMul_one]
    exact Complex.ofReal_injective hC
  nlinarith [norm_nonneg (WithLp.toLp 2 (M *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4)), norm_nonneg w]

lemma euclideanSpace_toLp_norm_sq (v : Fin 4 → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 4))‖ ^ 2 = ∑ i : Fin 4, ‖v i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq _

/-- Clean uniform operator bound on `rotNum D v mR mI p`:
`‖rotNum D v mR mI p *ᵥ w‖ ≤ √6 * √(‖p‖² + m_R² + m_I²) * ‖w‖` for every `v, mR, mI, p, w`. -/
lemma rotNum_mulVec_norm_le (D : DiracMatrices) (v mR mI : ℝ) (p : Fin 4 → ℝ)
    (w : EuclideanSpace ℂ (Fin 4)) :
    ‖(WithLp.toLp 2 (rotNum D v mR mI p *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ≤
      Real.sqrt 6 * Real.sqrt (euclidNormSq p + mR ^ 2 + mI ^ 2) * ‖w‖ := by
  have hsum : WithLp.toLp 2 (rotNum D v mR mI p *ᵥ w.ofLp) =
      (mR : ℂ) • w +
      (Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • WithLp.toLp 2 (D.g 0 *ᵥ w.ofLp) +
      (-(p 1 : ℂ)) • WithLp.toLp 2 (D.g 1 *ᵥ w.ofLp) +
      (-(p 2 : ℂ)) • WithLp.toLp 2 (D.g 2 *ᵥ w.ofLp) +
      (-(p 3 : ℂ)) • WithLp.toLp 2 (D.g 3 *ᵥ w.ofLp) +
      (-(Complex.I * (mI : ℂ))) • WithLp.toLp 2 (D.g5 *ᵥ w.ofLp) := by
    apply WithLp.ofLp_injective 2
    unfold rotNum rotB rotSlash
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, neg_smul, sub_eq_add_neg, neg_add]
    abel
  rw [hsum]
  have htri : ‖(mR : ℂ) • w +
      (Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • WithLp.toLp 2 (D.g 0 *ᵥ w.ofLp) +
      (-(p 1 : ℂ)) • WithLp.toLp 2 (D.g 1 *ᵥ w.ofLp) +
      (-(p 2 : ℂ)) • WithLp.toLp 2 (D.g 2 *ᵥ w.ofLp) +
      (-(p 3 : ℂ)) • WithLp.toLp 2 (D.g 3 *ᵥ w.ofLp) +
      (-(Complex.I * (mI : ℂ))) • WithLp.toLp 2 (D.g5 *ᵥ w.ofLp)‖ ≤
      (|mR| + |p 0| + |p 1| + |p 2| + |p 3| + |mI|) * ‖w‖ := by
    have h1 := norm_add_le
      ((mR : ℂ) • w + (Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • WithLp.toLp 2 (D.g 0 *ᵥ w.ofLp) +
       (-(p 1 : ℂ)) • WithLp.toLp 2 (D.g 1 *ᵥ w.ofLp) + (-(p 2 : ℂ)) • WithLp.toLp 2 (D.g 2 *ᵥ w.ofLp) +
       (-(p 3 : ℂ)) • WithLp.toLp 2 (D.g 3 *ᵥ w.ofLp))
      ((-(Complex.I * (mI : ℂ))) • WithLp.toLp 2 (D.g5 *ᵥ w.ofLp))
    have h2 := norm_add_le
      ((mR : ℂ) • w + (Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • WithLp.toLp 2 (D.g 0 *ᵥ w.ofLp) +
       (-(p 1 : ℂ)) • WithLp.toLp 2 (D.g 1 *ᵥ w.ofLp) + (-(p 2 : ℂ)) • WithLp.toLp 2 (D.g 2 *ᵥ w.ofLp))
      ((-(p 3 : ℂ)) • WithLp.toLp 2 (D.g 3 *ᵥ w.ofLp))
    have h3 := norm_add_le
      ((mR : ℂ) • w + (Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • WithLp.toLp 2 (D.g 0 *ᵥ w.ofLp) +
       (-(p 1 : ℂ)) • WithLp.toLp 2 (D.g 1 *ᵥ w.ofLp))
      ((-(p 2 : ℂ)) • WithLp.toLp 2 (D.g 2 *ᵥ w.ofLp))
    have h4 := norm_add_le
      ((mR : ℂ) • w + (Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • WithLp.toLp 2 (D.g 0 *ᵥ w.ofLp))
      ((-(p 1 : ℂ)) • WithLp.toLp 2 (D.g 1 *ᵥ w.ofLp))
    have h5 := norm_add_le
      ((mR : ℂ) • w)
      ((Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • WithLp.toLp 2 (D.g 0 *ᵥ w.ofLp))
    simp only [norm_smul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_I,
      unitary_mulVec_norm (D.g_unitary _), unitary_mulVec_norm D.g5_unitary] at h1 h2 h3 h4 h5
    linarith
  have hcs : (|mR| + |p 0| + |p 1| + |p 2| + |p 3| + |mI|) ^ 2 ≤
      6 * (euclidNormSq p + mR ^ 2 + mI ^ 2) := by
    unfold euclidNormSq
    rw [Fin.sum_univ_four]
    have hsq (a : ℝ) : |a| ^ 2 = a ^ 2 := sq_abs a
    nlinarith [sq_nonneg (|mR| - |p 0|), sq_nonneg (|mR| - |p 1|), sq_nonneg (|mR| - |p 2|),
      sq_nonneg (|mR| - |p 3|), sq_nonneg (|mR| - |mI|), sq_nonneg (|p 0| - |p 1|),
      sq_nonneg (|p 0| - |p 2|), sq_nonneg (|p 0| - |p 3|), sq_nonneg (|p 0| - |mI|),
      sq_nonneg (|p 1| - |p 2|), sq_nonneg (|p 1| - |p 3|), sq_nonneg (|p 1| - |mI|),
      sq_nonneg (|p 2| - |p 3|), sq_nonneg (|p 2| - |mI|), sq_nonneg (|p 3| - |mI|),
      hsq mR, hsq (p 0), hsq (p 1), hsq (p 2), hsq (p 3), hsq mI]
  have hsqrt : |mR| + |p 0| + |p 1| + |p 2| + |p 3| + |mI| ≤
      Real.sqrt 6 * Real.sqrt (euclidNormSq p + mR ^ 2 + mI ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |mR| + |p 0| + |p 1| + |p 2| + |p 3| + |mI|)]
    exact Real.sqrt_le_sqrt hcs
  exact htri.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg w))

/-- For fixed `ϑ ∈ (0, π / 2]` and `T = ‖p‖² + m_R² + m_I² > 0`, the operator norm of
`rotInv D v mR mI p` is at most `√6 / (sin ϑ √T)`. The dependence on the angle is essential
by `torus_discrete_onshell_blowup`. -/
theorem rotInv_mulVec_norm_le (D : DiracMatrices) (v mR mI : ℝ)
    (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2) (p : Fin 4 → ℝ)
    (hpos : 0 < euclidNormSq p + mR ^ 2 + mI ^ 2) (w : EuclideanSpace ℂ (Fin 4)) :
    ‖(WithLp.toLp 2 (rotInv D v mR mI p *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ≤
      (Real.sqrt 6 / (Real.sin v * Real.sqrt (euclidNormSq p + mR ^ 2 + mI ^ 2))) * ‖w‖ := by
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hq_ge := rotQuad_norm_ge v mR mI hv0 hv1 p
  have hq_pos : 0 < ‖rotQuad v mR mI p‖ := lt_of_lt_of_le (mul_pos hsin hpos) hq_ge
  have hinv_le : ‖rotQuad v mR mI p‖⁻¹ ≤ (Real.sin v * (euclidNormSq p + mR ^ 2 + mI ^ 2))⁻¹ :=
    inv_anti₀ (mul_pos hsin hpos) hq_ge
  unfold rotInv
  rw [Matrix.smul_mulVec]
  change ‖(rotQuad v mR mI p)⁻¹ • WithLp.toLp 2 (rotNum D v mR mI p *ᵥ w.ofLp)‖ ≤ _
  rw [norm_smul, norm_inv]
  calc ‖rotQuad v mR mI p‖⁻¹ *
        ‖(WithLp.toLp 2 (rotNum D v mR mI p *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖
      ≤ (Real.sin v * (euclidNormSq p + mR ^ 2 + mI ^ 2))⁻¹ *
        (Real.sqrt 6 * Real.sqrt (euclidNormSq p + mR ^ 2 + mI ^ 2) * ‖w‖) :=
          mul_le_mul hinv_le (rotNum_mulVec_norm_le D v mR mI p w) (norm_nonneg _) (by positivity)
    _ = (Real.sqrt 6 / (Real.sin v * Real.sqrt (euclidNormSq p + mR ^ 2 + mI ^ 2))) * ‖w‖ := by
          set r : ℝ := Real.sqrt (euclidNormSq p + mR ^ 2 + mI ^ 2)
          have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          have hr2 : euclidNormSq p + mR ^ 2 + mI ^ 2 = r ^ 2 := (Real.sq_sqrt hpos.le).symm
          rw [hr2]
          field_simp [hsin.ne', hr_ne]

def blockAct (M : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ)
    (f : lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2) (p : (Fin 4 → ℤ) × Fin 4) : ℂ :=
  (M p.1 *ᵥ fun j => f (p.1, j)) p.2

lemma blockAct_block_le (M : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ k (w : EuclideanSpace ℂ (Fin 4)),
      ‖(WithLp.toLp 2 (M k *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ≤ C * ‖w‖)
    (f : lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2) (k : Fin 4 → ℤ) :
    (∑ j : Fin 4, ‖blockAct M f (k, j)‖ ^ 2) ≤ C ^ 2 * (∑ j : Fin 4, ‖f (k, j)‖ ^ 2) := by
  let w : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (fun j => f (k, j))
  have hnorm_w : ‖w‖ ^ 2 = ∑ j : Fin 4, ‖f (k, j)‖ ^ 2 := euclideanSpace_toLp_norm_sq _
  have hnorm_Mw : ‖(WithLp.toLp 2 (M k *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ^ 2 =
      ∑ j : Fin 4, ‖blockAct M f (k, j)‖ ^ 2 := euclideanSpace_toLp_norm_sq _
  have hle := hM k w
  have hsq : ‖(WithLp.toLp 2 (M k *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ^ 2 ≤ (C * ‖w‖) ^ 2 := by
    have h1 : 0 ≤ ‖(WithLp.toLp 2 (M k *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ := norm_nonneg _
    have h2 : 0 ≤ C * ‖w‖ := mul_nonneg hC (norm_nonneg w)
    nlinarith
  rw [hnorm_Mw, mul_pow, hnorm_w] at hsq
  exact hsq

lemma blockAct_mem (M : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ k (w : EuclideanSpace ℂ (Fin 4)),
      ‖(WithLp.toLp 2 (M k *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ≤ C * ‖w‖)
    (f : lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2) :
    Memℓp (blockAct M f) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp f.2
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf
  have hf_k : Summable (fun k : Fin 4 → ℤ => ∑ j : Fin 4, ‖f (k, j)‖ ^ 2) :=
    summable_sum fun j _ => hf.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
  have hact_k : Summable (fun k : Fin 4 → ℤ => ∑ j : Fin 4, ‖blockAct M f (k, j)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (blockAct_block_le M C hC hM f) (hf_k.mul_left (C ^ 2))
  refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ?_
  refine ⟨fun k => (hasSum_fintype _).summable, ?_⟩
  simpa only [tsum_fintype] using hact_k

/-- Block-diagonal bounded operator on `ℓ²((Fin 4 → ℤ) × Fin 4, ℂ)` acting on each `k`-block
by a `4 × 4` matrix `M k` with uniform Euclidean operator bound `C`. -/
def blockLpCLM (M : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ k (w : EuclideanSpace ℂ (Fin 4)),
      ‖(WithLp.toLp 2 (M k *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ≤ C * ‖w‖) :
    lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2 →L[ℂ] lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨blockAct M f, blockAct_mem M C hC hM f⟩
      map_add' := fun f g => by
        ext ⟨k, j⟩
        change (M k *ᵥ fun l => f (k, l) + g (k, l)) j =
          (M k *ᵥ fun l => f (k, l)) j + (M k *ᵥ fun l => g (k, l)) j
        have h : (fun l => f (k, l) + g (k, l)) = (fun l => f (k, l)) + (fun l => g (k, l)) := rfl
        rw [h, Matrix.mulVec_add]; rfl
      map_smul' := fun c f => by
        ext ⟨k, j⟩
        change (M k *ᵥ fun l => c * f (k, l)) j = c * (M k *ᵥ fun l => f (k, l)) j
        have h : (fun l => c * f (k, l)) = c • (fun l => f (k, l)) := rfl
        rw [h, Matrix.mulVec_smul]; rfl }
    C
    (fun f => by
      change ‖(⟨blockAct M f, blockAct_mem M C hC hM f⟩ :
        lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2)‖ ≤ C * ‖f‖
      have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp f.2
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf
      have ha := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp
        (blockAct_mem M C hC hM f)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ha
      have hsq : ‖(⟨blockAct M f, blockAct_mem M C hC hM f⟩ :
          lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2)‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
        rw [lp2_norm_sq, mul_pow, lp2_norm_sq]
        have htsum_eq (g : (Fin 4 → ℤ) × Fin 4 → ℝ) (hg : Summable g) :
            (∑' p : (Fin 4 → ℤ) × Fin 4, g p) = ∑' k : Fin 4 → ℤ, ∑ j : Fin 4, g (k, j) := by
          rw [hg.tsum_prod]
          simp_rw [tsum_fintype]
        rw [htsum_eq _ ha, htsum_eq _ hf, ← tsum_mul_left]
        have hf_k : Summable (fun k : Fin 4 → ℤ => ∑ j : Fin 4, ‖f (k, j)‖ ^ 2) :=
          summable_sum fun j _ => hf.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
        have ha_k : Summable (fun k : Fin 4 → ℤ => ∑ j : Fin 4, ‖blockAct M f (k, j)‖ ^ 2) :=
          summable_sum fun j _ => ha.comp_injective (fun _ _ h => (Prod.mk.inj h).1)
        exact ha_k.tsum_le_tsum (blockAct_block_le M C hC hM f) (hf_k.mul_left (C ^ 2))
      nlinarith [norm_nonneg f,
        norm_nonneg (⟨blockAct M f, blockAct_mem M C hC hM f⟩ :
          lp (fun _ : (Fin 4 → ℤ) × Fin 4 => ℂ) 2),
        mul_nonneg hC (norm_nonneg f)])

/-- Bounded rotated-contour inverse `S^ϑ ∈ ℬ(L²(𝕋⁴; ℂ⁴))` for `ϑ ∈ (0, π / 2]` and `m_R² + m_I² > 0`. -/
def rotResolventCLM (D : DiracMatrices) {v mR mI : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2) (hm : 0 < mR ^ 2 + mI ^ 2) :
    Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure :=
  let C := Real.sqrt 6 / (Real.sin v * Real.sqrt (mR ^ 2 + mI ^ 2))
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hC : 0 ≤ C := by positivity
  have hM : ∀ (k : Fin 4 → ℤ) (w : EuclideanSpace ℂ (Fin 4)),
      ‖(WithLp.toLp 2 (rotInv D v mR mI (fun μ => (k μ : ℝ)) *ᵥ w.ofLp) :
        EuclideanSpace ℂ (Fin 4))‖ ≤ C * ‖w‖ := by
    intro k w
    have hpos : 0 < euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2 := by
      linarith [euclidNormSq_nonneg (fun μ => (k μ : ℝ))]
    have h1 := rotInv_mulVec_norm_le D v mR mI hv0 hv1 (fun μ => (k μ : ℝ)) hpos w
    have hge : Real.sqrt (mR ^ 2 + mI ^ 2) ≤
        Real.sqrt (euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [euclidNormSq_nonneg (fun μ => (k μ : ℝ))])
    have hdiv : Real.sqrt 6 / (Real.sin v * Real.sqrt (euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2)) ≤ C :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg 6) (mul_pos hsin (Real.sqrt_pos.mpr hm))
        (mul_le_mul_of_nonneg_left hge hsin.le)
    exact h1.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg w))
  (torusStdBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((blockLpCLM (fun k => rotInv D v mR mI (fun μ => (k μ : ℝ))) C hC hM).comp
      torusStdBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Radial Fourier truncation `S^ϑ_N` retaining modes `k` with `‖k‖² ≤ N²`. -/
def rotResolventTrunc (D : DiracMatrices) {v mR mI : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2) (hm : 0 < mR ^ 2 + mI ^ 2) (N : ℕ) :
    Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure →L[ℂ]
      Lp (EuclideanSpace ℂ (Fin 4)) 2 torusMeasure :=
  let C := Real.sqrt 6 / (Real.sin v * Real.sqrt (mR ^ 2 + mI ^ 2))
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  have hC : 0 ≤ C := by positivity
  have hM : ∀ (k : Fin 4 → ℤ) (w : EuclideanSpace ℂ (Fin 4)),
      ‖(WithLp.toLp 2 ((if euclidNormSq (fun μ => (k μ : ℝ)) ≤ (N : ℝ) ^ 2
        then rotInv D v mR mI (fun μ => (k μ : ℝ)) else 0) *ᵥ w.ofLp) :
        EuclideanSpace ℂ (Fin 4))‖ ≤ C * ‖w‖ := by
    intro k w
    split_ifs with hle
    · have hpos : 0 < euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2 := by
        linarith [euclidNormSq_nonneg (fun μ => (k μ : ℝ))]
      have h1 := rotInv_mulVec_norm_le D v mR mI hv0 hv1 (fun μ => (k μ : ℝ)) hpos w
      have hge : Real.sqrt (mR ^ 2 + mI ^ 2) ≤
          Real.sqrt (euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [euclidNormSq_nonneg (fun μ => (k μ : ℝ))])
      have hdiv : Real.sqrt 6 / (Real.sin v * Real.sqrt (euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2)) ≤ C :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg 6) (mul_pos hsin (Real.sqrt_pos.mpr hm))
          (mul_le_mul_of_nonneg_left hge hsin.le)
      exact h1.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg w))
    · simp only [Matrix.zero_mulVec]
      change ‖(0 : EuclideanSpace ℂ (Fin 4))‖ ≤ C * ‖w‖
      rw [norm_zero]
      exact mul_nonneg hC (norm_nonneg w)
  (torusStdBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((blockLpCLM (fun k => if euclidNormSq (fun μ => (k μ : ℝ)) ≤ (N : ℝ) ^ 2
        then rotInv D v mR mI (fun μ => (k μ : ℝ)) else 0) C hC hM).comp
      torusStdBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- **Sense 1 — Operator-norm convergence on `L²(𝕋⁴; ℂ⁴)`:**
for fixed `ϑ ∈ (0, π / 2]` and `m_R² + m_I² > 0`, the truncated spectral sums `S^ϑ_N` converge
to `S^ϑ` in operator norm (proved via the internal `√6 / (sin ϑ · √(N² + m_R² + m_I²))` tail bound). -/
theorem rotResolventTrunc_tendsto_opNorm (D : DiracMatrices) {v mR mI : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2) (hm : 0 < mR ^ 2 + mI ^ 2) :
    Tendsto (fun N : ℕ => ‖rotResolventTrunc D hv0 hv1 hm N - rotResolventCLM D hv0 hv1 hm‖)
      atTop (𝓝 0) := by
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  let B : ℕ → ℝ := fun N => Real.sqrt 6 / (Real.sin v * Real.sqrt ((N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2))
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have hden : Tendsto (fun N : ℕ => Real.sin v * Real.sqrt ((N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2))
        atTop atTop := by
      refine Tendsto.const_mul_atTop hsin ?_
      refine Real.tendsto_sqrt_atTop.comp ?_
      have hsq : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      have h1 := tendsto_atTop_add_const_right atTop (mR ^ 2 + mI ^ 2) hsq
      refine h1.congr fun N => by ring
    exact tendsto_const_nhds.div_atTop hden
  have hle (N : ℕ) : ‖rotResolventTrunc D hv0 hv1 hm N - rotResolventCLM D hv0 hv1 hm‖ ≤ B N := by
    have hBN : 0 ≤ B N := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hBN fun f => ?_
    -- Compute the difference directly in `torusStdBasis.repr`
    let tail : (Fin 4 → ℤ) → Matrix (Fin 4) (Fin 4) ℂ := fun k =>
      if euclidNormSq (fun μ => (k μ : ℝ)) ≤ (N : ℝ) ^ 2 then 0
      else -rotInv D v mR mI (fun μ => (k μ : ℝ))
    have htail : ∀ (k : Fin 4 → ℤ) (w : EuclideanSpace ℂ (Fin 4)),
        ‖(WithLp.toLp 2 (tail k *ᵥ w.ofLp) : EuclideanSpace ℂ (Fin 4))‖ ≤ B N * ‖w‖ := by
      intro k w
      dsimp only [tail]
      split_ifs with hle
      · simp only [Matrix.zero_mulVec]
        change ‖(0 : EuclideanSpace ℂ (Fin 4))‖ ≤ B N * ‖w‖
        rw [norm_zero]; exact mul_nonneg hBN (norm_nonneg w)
      · push Not at hle
        rw [Matrix.neg_mulVec]
        change ‖-(WithLp.toLp 2 (rotInv D v mR mI (fun μ => (k μ : ℝ)) *ᵥ w.ofLp) :
          EuclideanSpace ℂ (Fin 4))‖ ≤ B N * ‖w‖
        rw [norm_neg]
        have hpos : 0 < euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2 := by
          linarith [euclidNormSq_nonneg (fun μ => (k μ : ℝ))]
        have h1 := rotInv_mulVec_norm_le D v mR mI hv0 hv1 (fun μ => (k μ : ℝ)) hpos w
        have hge : Real.sqrt ((N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2) ≤
            Real.sqrt (euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2) :=
          Real.sqrt_le_sqrt (by linarith)
        have hdiv : Real.sqrt 6 / (Real.sin v * Real.sqrt (euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2)) ≤ B N :=
          div_le_div_of_nonneg_left (Real.sqrt_nonneg 6)
            (mul_pos hsin (Real.sqrt_pos.mpr (by linarith [sq_nonneg (N : ℝ)])))
            (mul_le_mul_of_nonneg_left hge hsin.le)
        exact h1.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg w))
    have heq : (rotResolventTrunc D hv0 hv1 hm N - rotResolventCLM D hv0 hv1 hm) f =
        torusStdBasis.repr.symm (blockLpCLM tail (B N) hBN htail (torusStdBasis.repr f)) := by
      apply torusStdBasis.repr.injective
      rw [LinearIsometryEquiv.apply_symm_apply, sub_apply, map_sub]
      unfold rotResolventTrunc rotResolventCLM
      change torusStdBasis.repr (torusStdBasis.repr.symm _) -
        torusStdBasis.repr (torusStdBasis.repr.symm _) = _
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
      ext ⟨k, j⟩
      change ((if euclidNormSq (fun μ => (k μ : ℝ)) ≤ (N : ℝ) ^ 2
          then rotInv D v mR mI (fun μ => (k μ : ℝ)) else 0) *ᵥ
            fun l => torusStdBasis.repr f (k, l)) j -
        (rotInv D v mR mI (fun μ => (k μ : ℝ)) *ᵥ
            fun l => torusStdBasis.repr f (k, l)) j =
        (tail k *ᵥ fun l => torusStdBasis.repr f (k, l)) j
      dsimp only [tail]
      split_ifs <;> simp [Matrix.neg_mulVec]
    rw [heq, LinearIsometryEquiv.norm_map]
    calc ‖blockLpCLM tail (B N) hBN htail (torusStdBasis.repr f)‖
        ≤ ‖blockLpCLM tail (B N) hBN htail‖ * ‖torusStdBasis.repr f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ B N * ‖torusStdBasis.repr f‖ :=
          mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hBN _) (norm_nonneg _)
      _ = B N * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]
  exact squeeze_zero (fun N => norm_nonneg _) hle hB_tendsto

lemma rotInv_frobenius_sq_lower (D : DiracMatrices) (v mR mI : ℝ)
    (k : Fin 4 → ℤ) (hk : k 0 = 0) (hkne : k ≠ 0) :
    (1 : ℝ) / (6 * (euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2)) ≤
      ∑ i : Fin 4, ∑ j : Fin 4, ‖rotInv D v mR mI (fun μ => (k μ : ℝ)) i j‖ ^ 2 := by
  set p : Fin 4 → ℝ := fun μ => (k μ : ℝ)
  have hp_pos : 0 < euclidNormSq p := by
    have hne : p ≠ 0 := by
      intro h0
      apply hkne
      funext μ
      have hμ : (k μ : ℝ) = 0 := congrFun h0 μ
      exact Int.cast_eq_zero.mp hμ
    exact lt_of_le_of_ne (euclidNormSq_nonneg p) (Ne.symm fun h => hne ((euclidNormSq_eq_zero_iff p).mp h))
  have hq_ne : rotQuad v mR mI p ≠ 0 := by
    unfold rotQuad
    have hp0 : p 0 = 0 := by simp [p, hk]
    rw [hp0]
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_sub, neg_eq_zero, Complex.ofReal_eq_zero]
    have hsp : spatialNormSq p = euclidNormSq p := by
      unfold spatialNormSq euclidNormSq
      rw [Fin.sum_univ_four, hp0]
      ring
    linarith [sq_nonneg mR, sq_nonneg mI]
  let e0 : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℂ 0
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.1 0
  let w : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (rotInv D v mR mI p *ᵥ e0.ofLp)
  have hLw : WithLp.toLp 2 (rotSymbol D v mR mI p *ᵥ w.ofLp) = e0 := by
    apply WithLp.ofLp_injective 2
    change rotSymbol D v mR mI p *ᵥ (rotInv D v mR mI p *ᵥ e0.ofLp) = e0.ofLp
    rw [Matrix.mulVec_mulVec, (rotSymbol_mul_rotInv D v mR mI p hq_ne).1, Matrix.one_mulVec]
  have hsym_eq : rotSymbol D v mR mI p = rotNum D v (-mR) mI p := by
    unfold rotSymbol rotNum; simp
  have hnorm_le := rotNum_mulVec_norm_le D v (-mR) mI p w
  rw [← hsym_eq, hLw, he0_norm, neg_sq] at hnorm_le
  have hden_pos : 0 < euclidNormSq p + mR ^ 2 + mI ^ 2 := by
    linarith [sq_nonneg mR, sq_nonneg mI]
  have hw_sq : 1 / (6 * (euclidNormSq p + mR ^ 2 + mI ^ 2)) ≤ ‖w‖ ^ 2 := by
    have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt 6 * Real.sqrt (euclidNormSq p + mR ^ 2 + mI ^ 2) * ‖w‖) ^ 2 := by
      have hnonneg : 0 ≤ Real.sqrt 6 * Real.sqrt (euclidNormSq p + mR ^ 2 + mI ^ 2) * ‖w‖ := by
        positivity
      nlinarith
    rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt hden_pos.le] at hsq
    rw [div_le_iff₀ (by positivity : 0 < 6 * (euclidNormSq p + mR ^ 2 + mI ^ 2))]
    linarith
  have hw_le_frob : ‖w‖ ^ 2 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖rotInv D v mR mI p i j‖ ^ 2 := by
    have hw_eq : ‖w‖ ^ 2 = ∑ i : Fin 4, ‖rotInv D v mR mI p i 0‖ ^ 2 := by
      rw [show ‖w‖ ^ 2 = ∑ i : Fin 4, ‖(rotInv D v mR mI p *ᵥ e0.ofLp) i‖ ^ 2 from
        euclideanSpace_toLp_norm_sq _]
      apply Finset.sum_congr rfl
      intro i _
      have hcol : (rotInv D v mR mI p *ᵥ e0.ofLp) i = rotInv D v mR mI p i 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single 0]
        · simp [e0, EuclideanSpace.basisFun_apply]
        · intro j _ hj; simp [e0, EuclideanSpace.basisFun_apply, hj]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hcol]
    rw [hw_eq]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j : Fin 4 => ‖rotInv D v mR mI p i j‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4))
  exact hw_sq.trans hw_le_frob

/-- **Sense 2 — Divergence of the 4D Hilbert-Schmidt norm.**
For every `ϑ, m_R, m_I ∈ ℝ`, the squared Frobenius norms of `rotInv` fail to be summable
over `k ∈ ℤ⁴`. The formula for `rotInv` assigns zero wherever `rotQuad` vanishes. -/
theorem not_summable_rotInv_frobenius_sq (D : DiracMatrices) (v mR mI : ℝ) :
    ¬ Summable (fun k : Fin 4 → ℤ =>
      ∑ i : Fin 4, ∑ j : Fin 4, ‖rotInv D v mR mI (fun μ => (k μ : ℝ)) i j‖ ^ 2) := by
  intro hsum
  have hlower := rotInv_frobenius_sq_lower D v mR mI
  -- Even restricting to the 3D spatial lattice `(0, a, b, c)` with `1 ≤ a, b, c ≤ N` already diverges!
  let emb : ℕ × ℕ × ℕ → (Fin 4 → ℤ) := fun t => ![0, (t.1 + 1 : ℤ), (t.2.1 + 1 : ℤ), (t.2.2 + 1 : ℤ)]
  have hemb_inj : Function.Injective emb := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
    have h1 : (a1 : ℤ) + 1 = (a2 : ℤ) + 1 := congrFun h 1
    have h2 : (b1 : ℤ) + 1 = (b2 : ℤ) + 1 := congrFun h 2
    have h3 : (c1 : ℤ) + 1 = (c2 : ℤ) + 1 := congrFun h 3
    have ha : a1 = a2 := by omega
    have hb : b1 = b2 := by omega
    have hc : c1 = c2 := by omega
    subst ha; subst hb; subst hc; rfl
  have hsum3 := hsum.comp_injective hemb_inj
  -- Over `t ∈ range N × range N × range N`, `euclidNormSq (emb t) ≤ 3 N²`, and there are `N³` terms,
  -- so the partial sum is `≥ N³ / (6 * (3 N² + m²)) → ∞`, contradicting `hsum3.sum_le_tsum`!
  set S : ℝ := ∑' t : ℕ × ℕ × ℕ,
    ∑ i : Fin 4, ∑ j : Fin 4, ‖rotInv D v mR mI (fun μ => (emb t μ : ℝ)) i j‖ ^ 2
  have hbound : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ 3 / (6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2)) ≤ S := by
    intro N hN
    let box : Finset (ℕ × ℕ × ℕ) := Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
    have hle_tsum : (∑ t ∈ box,
        ∑ i : Fin 4, ∑ j : Fin 4, ‖rotInv D v mR mI (fun μ => (emb t μ : ℝ)) i j‖ ^ 2) ≤ S :=
      hsum3.sum_le_tsum box (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hterm : ∀ t ∈ box,
        1 / (6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2)) ≤
          ∑ i : Fin 4, ∑ j : Fin 4, ‖rotInv D v mR mI (fun μ => (emb t μ : ℝ)) i j‖ ^ 2 := by
      intro ⟨a, b, c⟩ ht
      simp only [box, Finset.mem_product, Finset.mem_range] at ht
      have hne : emb (a, b, c) ≠ 0 := by
        intro h0
        have h1 := congrFun h0 1
        simp [emb] at h1
        omega
      have hl := hlower (emb (a, b, c)) (by simp [emb]) hne
      have hnorm_le : euclidNormSq (fun μ => (emb (a, b, c) μ : ℝ)) ≤ 3 * (N : ℝ) ^ 2 := by
        unfold euclidNormSq
        rw [Fin.sum_univ_four]
        simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Int.cast_zero, zero_pow two_ne_zero,
          zero_add, Int.cast_add, Int.cast_natCast, Int.cast_one]
        have ha : (a : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : a + 1 ≤ N)
        have hb : (b : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : b + 1 ≤ N)
        have hc : (c : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : c + 1 ≤ N)
        nlinarith [sq_nonneg (a : ℝ), sq_nonneg (b : ℝ), sq_nonneg (c : ℝ)]
      have hpos1 : 0 < 6 * (euclidNormSq (fun μ => (emb (a, b, c) μ : ℝ)) + mR ^ 2 + mI ^ 2) := by
        have hp : 0 < euclidNormSq (fun μ => (emb (a, b, c) μ : ℝ)) := by
          unfold euclidNormSq; rw [Fin.sum_univ_four]
          simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Int.cast_zero,
            zero_pow two_ne_zero, zero_add, Int.cast_add, Int.cast_natCast, Int.cast_one]
          positivity
        linarith [sq_nonneg mR, sq_nonneg mI]
      have hdiv : 1 / (6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2)) ≤
          1 / (6 * (euclidNormSq (fun μ => (emb (a, b, c) μ : ℝ)) + mR ^ 2 + mI ^ 2)) :=
        one_div_le_one_div_of_le hpos1 (by linarith)
      exact hdiv.trans hl
    have hbox_sum : (N : ℝ) ^ 3 / (6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2)) ≤
        ∑ t ∈ box, ∑ i : Fin 4, ∑ j : Fin 4, ‖rotInv D v mR mI (fun μ => (emb t μ : ℝ)) i j‖ ^ 2 := by
      calc (N : ℝ) ^ 3 / (6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2))
          = (box.card : ℝ) * (1 / (6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2))) := by
              simp only [box, Finset.card_product, Finset.card_range, Nat.cast_mul]; ring
        _ = ∑ _t ∈ box, (1 / (6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hterm
    exact hbox_sum.trans hle_tsum
  -- Pick `N` large enough that `N³ / (6 * (3 N² + m²)) > S`
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max 1 (mR ^ 2 + mI ^ 2)) (24 * |S| + 1))
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt ((le_max_left 1 _).trans (le_max_left _ _)) hN
  have hNm : mR ^ 2 + mI ^ 2 < N := lt_of_le_of_lt ((le_max_right 1 _).trans (le_max_left _ _)) hN
  have hNS : 24 * |S| + 1 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNnat : 1 ≤ N := by
    have : (1 : ℕ) < N := by exact_mod_cast hN1
    omega
  have hle := hbound N hNnat
  have hden_pos : 0 < 6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2) := by
    have : (0 : ℝ) < N := by linarith
    positivity
  have hden_le : 6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2) ≤ 24 * (N : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (N : ℝ)]
  have hcontra : (N : ℝ) / 24 ≤ S := by
    have h1 : (N : ℝ) / 24 ≤ (N : ℝ) ^ 3 / (6 * (3 * (N : ℝ) ^ 2 + mR ^ 2 + mI ^ 2)) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 24) hden_pos]
      nlinarith
    exact h1.trans hle
  linarith [le_abs_self S]

/-- **Sense 3 — Pointwise absolute summability against `ℓ¹`-Fourier coefficients:**
for `ϑ ∈ (0, π / 2]` and `m_R² + m_I² > 0`, if `fHat : (Fin 4 → ℤ) → EuclideanSpace ℂ (Fin 4)`
is `ℓ¹`-summable, then `k ↦ ‖torusFourier k x • (rotInv k *ᵥ fHat k)‖` is summable for every
`x : Torus4` (dominated in the proof by the `x`-independent bound `C ‖fHat k‖`). -/
theorem rotInv_summable_of_l1_fourier (D : DiracMatrices) {v mR mI : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2) (hm : 0 < mR ^ 2 + mI ^ 2)
    (fHat : (Fin 4 → ℤ) → EuclideanSpace ℂ (Fin 4))
    (hf : Summable fun k : Fin 4 → ℤ => ‖fHat k‖) (x : Torus4) :
    Summable fun k : Fin 4 → ℤ =>
      ‖torusFourier k x • WithLp.toLp 2 (rotInv D v mR mI (fun μ => (k μ : ℝ)) *ᵥ (fHat k).ofLp)‖ := by
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  let C := Real.sqrt 6 / (Real.sin v * Real.sqrt (mR ^ 2 + mI ^ 2))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hf.mul_left C)
  rw [norm_smul]
  have hchar : ‖torusFourier k x‖ = 1 := by
    unfold torusFourier
    simp only [ContinuousMap.coe_mk, norm_prod]
    exact Finset.prod_eq_one fun μ _ => by
      rw [fourier_apply]
      exact Circle.norm_coe _
  rw [hchar, one_mul]
  have hpos : 0 < euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2 := by
    linarith [euclidNormSq_nonneg (fun μ => (k μ : ℝ))]
  have h1 := rotInv_mulVec_norm_le D v mR mI hv0 hv1 (fun μ => (k μ : ℝ)) hpos (fHat k)
  have hge : Real.sqrt (mR ^ 2 + mI ^ 2) ≤
      Real.sqrt (euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [euclidNormSq_nonneg (fun μ => (k μ : ℝ))])
  have hdiv : Real.sqrt 6 / (Real.sin v * Real.sqrt (euclidNormSq (fun μ => (k μ : ℝ)) + mR ^ 2 + mI ^ 2)) ≤ C :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg 6) (mul_pos hsin (Real.sqrt_pos.mpr hm))
      (mul_le_mul_of_nonneg_left hge hsin.le)
  exact h1.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _))

/-- Helper: every `D : DiracMatrices` admits a nonzero `+1` eigenvector of `D.g 0`
(since `(D.g 0 + 1).trace = 4 ≠ 0` and `(D.g 0 - 1) * (D.g 0 + 1) = 0`). -/
lemma DiracMatrices.exists_g0_pos_eigenvector (D : DiracMatrices) :
    ∃ u : EuclideanSpace ℂ (Fin 4), u ≠ 0 ∧ D.g 0 *ᵥ u.ofLp = u.ofLp := by
  have hne : D.g 0 + (1 : Matrix (Fin 4) (Fin 4) ℂ) ≠ 0 := by
    intro h0
    have htr := congrArg Matrix.trace h0
    rw [Matrix.trace_add, D.trace_g 0, Matrix.trace_one, Fintype.card_fin, Matrix.trace_zero] at htr
    norm_num at htr
  have hex : ∃ j : Fin 4, (D.g 0 + 1) *ᵥ (EuclideanSpace.basisFun (Fin 4) ℂ j).ofLp ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext i j
    have hj := congrFun (hall j) i
    simpa [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply] using hj
  rcases hex with ⟨j, hj⟩
  refine ⟨WithLp.toLp 2 ((D.g 0 + 1) *ᵥ (EuclideanSpace.basisFun (Fin 4) ℂ j).ofLp), ?_, ?_⟩
  · intro h0
    exact hj (congrArg WithLp.ofLp h0)
  · change D.g 0 *ᵥ ((D.g 0 + 1) *ᵥ _) = (D.g 0 + 1) *ᵥ _
    rw [Matrix.mulVec_mulVec, mul_add, D.g0_sq, Matrix.mul_one, add_comm]

/-- **Failure of the `ϑ → 0⁺` limit on the discrete torus `ℤ⁴` (on-shell lattice mode):**
for `m_R = 1, m_I = 0` and the on-shell integer mode `k = (1, 0, 0, 0)`, there exists a nonzero
spinor `u` such that `‖L_ϑ(k)⁻¹ *ᵥ u‖ → +∞` as `ϑ → 0⁺` (proved using a `+1` eigenvector of
`D.g 0`, where the norm equals `‖u‖ / ‖e^{iϑ} - 1‖` for `ϑ ∈ (0, π / 2)`). -/
theorem torus_discrete_onshell_blowup (D : DiracMatrices) :
    let k : Fin 4 → ℝ := ![1, 0, 0, 0]
    ∃ u : EuclideanSpace ℂ (Fin 4), u ≠ 0 ∧
      Tendsto (fun v : ℝ =>
        ‖(WithLp.toLp 2 (rotInv D v 1 0 k *ᵥ u.ofLp) : EuclideanSpace ℂ (Fin 4))‖)
        (𝓝[>] 0) atTop := by
  intro k
  obtain ⟨u, hu_ne, hu_eig⟩ := D.exists_g0_pos_eigenvector
  refine ⟨u, hu_ne, ?_⟩
  have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have heval : ∀ᶠ v : ℝ in 𝓝[>] 0,
      ‖(WithLp.toLp 2 (rotInv D v 1 0 k *ᵥ u.ofLp) : EuclideanSpace ℂ (Fin 4))‖ =
        ‖u‖ / ‖Complex.exp ((v : ℂ) * Complex.I) - 1‖ := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with v hv
    have hq_ne : rotQuad v 1 0 k ≠ 0 :=
      (rotQuad_ne_zero_of_pos_angle v 1 0 hv.1 hv.2.le).1 (by norm_num) k
    have hq_eq : rotQuad v 1 0 k =
        (Complex.exp ((v : ℂ) * Complex.I) - 1) * (Complex.exp ((v : ℂ) * Complex.I) + 1) := by
      unfold rotQuad spatialNormSq
      simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hexp2 : Complex.exp (2 * (v : ℂ) * Complex.I) =
          Complex.exp ((v : ℂ) * Complex.I) * Complex.exp ((v : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp2]
      push_cast; ring
    have hplus_ne : Complex.exp ((v : ℂ) * Complex.I) + 1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hq_eq; exact hq_ne hq_eq
    have hnum : rotNum D v 1 0 k *ᵥ u.ofLp = (Complex.exp ((v : ℂ) * Complex.I) + 1) • u.ofLp := by
      unfold rotNum rotB rotSlash
      simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one,
        Complex.ofReal_zero, mul_one, mul_zero, zero_smul, add_zero, sub_zero,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hu_eig]
      rw [add_comm, ← add_smul]
    have hinv_u : rotInv D v 1 0 k *ᵥ u.ofLp =
        (Complex.exp ((v : ℂ) * Complex.I) - 1)⁻¹ • u.ofLp := by
      unfold rotInv
      rw [Matrix.smul_mulVec, hnum, smul_smul, hq_eq, mul_inv,
        mul_assoc, inv_mul_cancel₀ hplus_ne, mul_one]
    rw [hinv_u]
    change ‖(Complex.exp ((v : ℂ) * Complex.I) - 1)⁻¹ • u‖ = _
    rw [norm_smul, norm_inv, inv_mul_eq_div]
  refine (Tendsto.congr' (heval.mono fun _ h => h.symm)) ?_
  have hden0 : Tendsto (fun v : ℝ => ‖Complex.exp ((v : ℂ) * Complex.I) - 1‖) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun v : ℝ => ‖Complex.exp ((v : ℂ) * Complex.I) - 1‖) := by fun_prop
      have ht : Tendsto (fun v : ℝ => ‖Complex.exp ((v : ℂ) * Complex.I) - 1‖) (𝓝 0) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := 0)).tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with v hv
      have hne : Complex.exp ((v : ℂ) * Complex.I) - 1 ≠ 0 := by
        intro h0
        have hq : rotQuad v 1 0 k = 0 := by
          unfold rotQuad spatialNormSq
          simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          have hexp2 : Complex.exp (2 * (v : ℂ) * Complex.I) =
              Complex.exp ((v : ℂ) * Complex.I) * Complex.exp ((v : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; ring
          have he1 : Complex.exp ((v : ℂ) * Complex.I) = 1 := sub_eq_zero.mp h0
          rw [hexp2, he1]; norm_num
        exact (rotQuad_ne_zero_of_pos_angle v 1 0 hv.1 hv.2.le).1 (by norm_num) k hq
      exact norm_pos_iff.mpr hne
  have hinv_top : Tendsto (fun v : ℝ => (‖Complex.exp ((v : ℂ) * Complex.I) - 1‖)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden0
  simpa [div_eq_mul_inv] using hinv_top.const_mul_atTop hnorm_pos

/-- **Unboundedness of the `ϑ = 0` inverse on `ℤ⁴` even when `m² ∉ ℤ`:**
at `m_R = 1 / √2, m_I = 0`, there exists a nonzero spinor `u` such that
`‖L_0(n, n, 0, 0)⁻¹ *ᵥ u‖ → +∞` as `n → ∞` (proved via `Q_0(n, n, 0, 0) = -1/2` and a linear
lower bound in `n`). -/
theorem torus_discrete_offshell_unbounded (D : DiracMatrices) :
    ∃ u : EuclideanSpace ℂ (Fin 4), u ≠ 0 ∧
      Tendsto (fun n : ℕ =>
        ‖(WithLp.toLp 2 (rotInv D 0 (1 / Real.sqrt 2) 0 ![(n : ℝ), (n : ℝ), 0, 0] *ᵥ u.ofLp) :
          EuclideanSpace ℂ (Fin 4))‖)
        atTop atTop := by
  have hne : D.g 0 - D.g 1 ≠ 0 := by
    intro h0
    have hmul : (D.g 0 - D.g 1) * D.g 0 = 0 := by rw [h0, Matrix.zero_mul]
    have htr := congrArg Matrix.trace hmul
    rw [sub_mul, D.g0_sq, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_zero] at htr
    have hg10 : (D.g 1 * D.g 0).trace = 0 := by
      have ha := D.g_anticomm_of_ne (by decide : (1 : Fin 4) ≠ 0)
      have h1 : (D.g 1 * D.g 0).trace + (D.g 0 * D.g 1).trace = 0 := by
        rw [← Matrix.trace_add, ha, Matrix.trace_zero]
      rw [Matrix.trace_mul_comm (D.g 0) (D.g 1)] at h1
      exact (mul_eq_zero.mp (by linear_combination h1 : (2 : ℂ) * (D.g 1 * D.g 0).trace = 0)).resolve_left
        two_ne_zero
    rw [hg10, sub_zero] at htr
    norm_num at htr
  have hex : ∃ j : Fin 4, (D.g 0 - D.g 1) *ᵥ (EuclideanSpace.basisFun (Fin 4) ℂ j).ofLp ≠ 0 := by
    by_contra hall; push Not at hall; apply hne; ext i j
    have hj := congrFun (hall j) i
    simpa [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply] using hj
  rcases hex with ⟨j, hj⟩
  let u : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℂ j
  let w : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ((D.g 0 - D.g 1) *ᵥ u.ofLp)
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := (EuclideanSpace.basisFun (Fin 4) ℂ).orthonormal.1 j
    rw [show EuclideanSpace.basisFun (Fin 4) ℂ j = u from rfl, h0, norm_zero] at h1
    exact zero_ne_one h1
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 => hj (congrArg WithLp.ofLp h0)
  refine ⟨u, hu_ne, ?_⟩
  have hge (n : ℕ) :
      2 * ((n : ℝ) * ‖w‖ - (1 / Real.sqrt 2) * ‖u‖) ≤
        ‖(WithLp.toLp 2 (rotInv D 0 (1 / Real.sqrt 2) 0 ![(n : ℝ), (n : ℝ), 0, 0] *ᵥ u.ofLp) :
          EuclideanSpace ℂ (Fin 4))‖ := by
    have hq : rotQuad 0 (1 / Real.sqrt 2) 0 ![(n : ℝ), (n : ℝ), 0, 0] = -((1 : ℂ) / 2) := by
      unfold rotQuad spatialNormSq
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, zero_pow two_ne_zero, add_zero, one_div, inv_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; ring
    have hnum : WithLp.toLp 2 (rotNum D 0 (1 / Real.sqrt 2) 0 ![(n : ℝ), (n : ℝ), 0, 0] *ᵥ u.ofLp) =
        ((n : ℝ) : ℂ) • w + ((1 / Real.sqrt 2 : ℝ) : ℂ) • u := by
      apply WithLp.ofLp_injective 2
      unfold rotNum rotB rotSlash
      simp only [w, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
        zero_smul, add_zero, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.add_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_sub]
      abel
    have hinv_u : WithLp.toLp 2 (rotInv D 0 (1 / Real.sqrt 2) 0 ![(n : ℝ), (n : ℝ), 0, 0] *ᵥ u.ofLp) =
        (-2 : ℂ) • (((n : ℝ) : ℂ) • w + ((1 / Real.sqrt 2 : ℝ) : ℂ) • u) := by
      unfold rotInv
      rw [Matrix.smul_mulVec, hq]
      change (-((1 : ℂ) / 2))⁻¹ •
        WithLp.toLp 2 (rotNum D 0 (1 / Real.sqrt 2) 0 ![(n : ℝ), (n : ℝ), 0, 0] *ᵥ u.ofLp) = _
      rw [hnum]
      congr 1; norm_num
    rw [hinv_u, norm_smul]
    have hnorm2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm2]
    have hrev := norm_sub_norm_le (((n : ℝ) : ℂ) • w) (-(((1 / Real.sqrt 2 : ℝ) : ℂ) • u))
    rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg (by positivity)] at hrev
    linarith
  have hlin : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * ‖w‖ - (1 / Real.sqrt 2) * ‖u‖)) atTop atTop := by
    refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) ?_
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(1 / Real.sqrt 2 * ‖u‖))
      (tendsto_natCast_atTop_atTop.atTop_mul_const hw_pos)
  exact tendsto_atTop_mono hge hlin

/-! ## Section 3: Time-Momentum Integral Limit `ϑ → 0⁺` vs Feynman `+iε` Prescription -/

/-- Assemble 4-momentum `(p₀, p⃗)` from energy `p₀` and spatial 3-momentum `pvec`. -/
def fourMom (p0 : ℝ) (pvec : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![p0, pvec 0, pvec 1, pvec 2]

/-- On-shell relativistic dispersion energy `ω = √(‖p⃗‖² + m_R² + m_I²)`. -/
def dispersionEnergy (mR mI : ℝ) (pvec : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (pvec 0 ^ 2 + pvec 1 ^ 2 + pvec 2 ^ 2 + mR ^ 2 + mI ^ 2)

lemma dispersionEnergy_sq (mR mI : ℝ) (pvec : Fin 3 → ℝ) :
    dispersionEnergy mR mI pvec ^ 2 = pvec 0 ^ 2 + pvec 1 ^ 2 + pvec 2 ^ 2 + mR ^ 2 + mI ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma rotQuad_fourMom (v mR mI : ℝ) (pvec : Fin 3 → ℝ) (p0 : ℝ) :
    rotQuad v mR mI (fourMom p0 pvec) =
      Complex.exp (2 * (v : ℂ) * Complex.I) * (p0 : ℂ) ^ 2 -
        ((dispersionEnergy mR mI pvec : ℝ) : ℂ) ^ 2 := by
  unfold rotQuad spatialNormSq fourMom
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [show ((dispersionEnergy mR mI pvec : ℝ) : ℂ) ^ 2 =
      ((dispersionEnergy mR mI pvec ^ 2 : ℝ) : ℂ) by push_cast; ring, dispersionEnergy_sq]

/-- Feynman (`eps > 0`) / anti-Feynman (`eps < 0`) `±iε`-regulated free Dirac propagator
`N₀(p) / (p₀² - ‖p⃗‖² - m_R² - m_I² + i ε)`. -/
def feynmanInv (D : DiracMatrices) (eps mR mI : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (rotQuad 0 mR mI p + (eps : ℂ) * Complex.I)⁻¹ • rotNum D 0 mR mI p

/-- Entrywise time-momentum integral of `φ(p₀) L_ϑ(p₀, p⃗)⁻¹` over `p₀ ∈ ℝ`. -/
def rotatedTimeIntegral (D : DiracMatrices) (v mR mI : ℝ) (pvec : Fin 3 → ℝ) (φ : ℝ → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ∫ p0 : ℝ, φ p0 * rotInv D v mR mI (fourMom p0 pvec) i j

/-- Entrywise time-momentum integral of
`φ(p₀) • feynmanInv D eps mR mI (p₀, p⃗) = φ(p₀) • N₀(p₀, p⃗) / (Q₀(p₀, p⃗) + i ε)` over `p₀ ∈ ℝ`. -/
def feynmanTimeIntegral (D : DiracMatrices) (eps mR mI : ℝ) (pvec : Fin 3 → ℝ) (φ : ℝ → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ∫ p0 : ℝ, φ p0 * feynmanInv D eps mR mI (fourMom p0 pvec) i j

/-- For `φ ∈ C_c¹(ℝ)`, the Cauchy principal value at `a ∈ ℝ` is given by the split formula
`PV(φ, a) = ∫_{[-1, 1]} (φ(u + a) - φ(a)) / u du + ∫_{[-1, 1]ᶜ} φ(u + a) / u du`. -/
def pvAt (φ : ℝ → ℂ) (a : ℝ) : ℂ :=
  (∫ u in Set.Icc (-1 : ℝ) 1, (φ (u + a) - φ a) / (u : ℂ)) +
    (∫ u in (Set.Icc (-1 : ℝ) 1)ᶜ, φ (u + a) / (u : ℂ))

/-- For `ω > 0` and `φ ∈ C_c¹(ℝ)`, the limit is `(1 / (2ω)) [PV(φ, ω) N₀(ω) - PV(φ, -ω) N₀(-ω)]
+ sgn · (i π / (2ω)) [φ(ω) N₀(ω) + φ(-ω) N₀(-ω)]` (`sgn = -1` for Feynman `+iε` and `ϑ → 0⁺`,
`sgn = +1` for anti-Feynman `-iε` and `ϑ → 0⁻`). -/
def diracPropagatorDistLimit (D : DiracMatrices) (mR mI : ℝ) (pvec : Fin 3 → ℝ)
    (φ : ℝ → ℂ) (sgn : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let ω := dispersionEnergy mR mI pvec
  let Np := rotNum D 0 mR mI (fourMom ω pvec)
  let Nm := rotNum D 0 mR mI (fourMom (-ω) pvec)
  ((1 : ℂ) / (2 * (ω : ℂ))) • (pvAt φ ω • Np - pvAt φ (-ω) • Nm) +
    (sgn * Complex.I * (Real.pi : ℂ) / (2 * (ω : ℂ))) • (φ ω • Np + φ (-ω) • Nm)

/-! ### 3.1 Exact Sokhotski–Plemelj Theorem for `C_c¹(ℝ)` Test Functions -/

/-- Exact closed-form integral `∫_{u ∈ [-1, 1]} (u - i sgn b)⁻¹ du = 2 i sgn arctan(1 / b)`
for `b > 0` and `sgn ∈ {1, -1}`. -/
lemma integral_Icc_inv_sub_I (b sgn : ℝ) (hb : 0 < b) (hsgn : sgn ^ 2 = 1) :
    (∫ u in Set.Icc (-1 : ℝ) 1, ((u : ℂ) - ((sgn * b : ℝ) : ℂ) * Complex.I)⁻¹) =
      ((2 * sgn * Real.arctan (1 / b) : ℝ) : ℂ) * Complex.I := by
  have hIoc : (∫ u in Set.Icc (-1 : ℝ) 1, ((u : ℂ) - ((sgn * b : ℝ) : ℂ) * Complex.I)⁻¹) =
      ∫ u in (-1 : ℝ)..1, ((u : ℂ) - ((sgn * b : ℝ) : ℂ) * Complex.I)⁻¹ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [hIoc]
  let F : ℝ → ℂ := fun u =>
    (((Real.log (u ^ 2 + b ^ 2) / 2 : ℝ) : ℂ)) +
      ((sgn * Real.arctan (u / b) : ℝ) : ℂ) * Complex.I
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt F (((u : ℂ) - ((sgn * b : ℝ) : ℂ) * Complex.I)⁻¹) u := by
    intro u _
    have hpos : 0 < u ^ 2 + b ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + b ^ 2) / 2)
        (u / (u ^ 2 + b ^ 2)) u := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + b ^ 2) (2 * u) u := by
        simpa using ((hasDerivAt_pow 2 u).add_const (b ^ 2))
      have hlog : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + b ^ 2)) ((2 * u) / (u ^ 2 + b ^ 2)) u :=
        hsq.log hpos.ne'
      have hdiv := hlog.div_const 2
      apply hdiv.congr_deriv
      field_simp [hpos.ne']
    have h2 : HasDerivAt (fun t : ℝ => sgn * Real.arctan (t / b))
        (sgn * b / (u ^ 2 + b ^ 2)) u := by
      have hdiv : HasDerivAt (fun t : ℝ => t / b) (1 / b) u :=
        (hasDerivAt_id u).div_const b
      have hat := hdiv.arctan
      have hmul := hat.const_mul sgn
      apply hmul.congr_deriv
      have hbne : b ≠ 0 := hb.ne'
      field_simp [hbne, hpos.ne']
      ring
    have hF : HasDerivAt F
        (((u / (u ^ 2 + b ^ 2) : ℝ) : ℂ) + ((sgn * b / (u ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I) u :=
      (h1.ofReal_comp).add ((h2.ofReal_comp).mul_const Complex.I)
    apply hF.congr_deriv
    refine eq_inv_of_mul_eq_one_left ?_
    have hposC : (u : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
    push_cast
    field_simp [hposC]
    calc ((u : ℂ) + (b : ℂ) * (sgn : ℂ) * Complex.I) *
          ((u : ℂ) - (b : ℂ) * (sgn : ℂ) * Complex.I)
        = (u : ℂ) ^ 2 - (b : ℂ) ^ 2 * (sgn : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (u : ℂ) ^ 2 + (b : ℂ) ^ 2 := by rw [hsgnC, Complex.I_sq]; ring
  have hcont : ContinuousOn (fun u : ℝ => ((u : ℂ) - ((sgn * b : ℝ) : ℂ) * Complex.I)⁻¹)
      (Set.uIcc (-1 : ℝ) 1) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun u _ h0 => ?_
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, neg_eq_zero,
      Complex.zero_im] at him
    have : b ^ 2 = 0 := by
      calc b ^ 2 = sgn ^ 2 * b ^ 2 := by rw [hsgn, one_mul]
        _ = (sgn * b) ^ 2 := by ring
        _ = 0 := by rw [him]; ring
    exact hb.ne' (sq_eq_zero_iff.mp this)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [F, neg_sq, neg_div, Real.arctan_neg]
  push_cast
  ring

/-- Global derivative and value bounds for `φ ∈ C_c¹(ℝ)`. -/
lemma cc1_bounds {φ : ℝ → ℂ} (hdiff : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖φ t‖ ≤ K) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖deriv φ t‖ ≤ M) ∧
    (∃ R : ℝ, 1 ≤ R ∧ ∀ t : ℝ, R ≤ |t| → φ t = 0) := by
  have hcont : Continuous φ := hdiff.continuous
  have hdcont : Continuous (deriv φ) := hdiff.continuous_deriv le_rfl
  have hdsupp : HasCompactSupport (deriv φ) := hsupp.deriv
  obtain ⟨K, hK⟩ := hcont.bounded_above_of_compact_support hsupp
  obtain ⟨M, hM⟩ := hdcont.bounded_above_of_compact_support hdsupp
  obtain ⟨R0, hR0⟩ := (isBounded_iff_forall_norm_le.mp hsupp.isCompact.isBounded)
  refine ⟨⟨max K 0, le_max_right _ _, fun t => (hK t).trans (le_max_left _ _)⟩,
    ⟨max M 0, le_max_right _ _, fun t => (hM t).trans (le_max_left _ _)⟩,
    ⟨max R0 0 + 1, by linarith [le_max_right R0 0], fun t ht => ?_⟩⟩
  by_contra hne
  have hmem : t ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
  have hle := hR0 t hmem
  rw [Real.norm_eq_abs] at hle
  linarith [le_max_left R0 0]

/-- Lower bound `|u| ≤ ‖(u : ℂ) - (y : ℂ) * I‖`. -/
lemma abs_le_norm_sub_I (u y : ℝ) :
    |u| ≤ ‖(u : ℂ) - (y : ℂ) * Complex.I‖ := by
  have hre : ((u : ℂ) - (y : ℂ) * Complex.I).re = u := by simp
  simpa [hre] using Complex.abs_re_le_norm ((u : ℂ) - (y : ℂ) * Complex.I)

/-- Lower bound `|y| ≤ ‖(u : ℂ) - (y : ℂ) * I‖`. -/
lemma abs_im_le_norm_sub_I (u y : ℝ) :
    |y| ≤ ‖(u : ℂ) - (y : ℂ) * Complex.I‖ := by
  have him : ((u : ℂ) - (y : ℂ) * Complex.I).im = -y := by simp
  simpa [him, abs_neg] using Complex.abs_im_le_norm ((u : ℂ) - (y : ℂ) * Complex.I)

/-- **Cauchy principal value equivalence:** `pvAt φ a` equals the symmetric punctured-domain
limit `lim_{δ → 0⁺} ∫_{|t - a| ≥ δ} φ(t) / (t - a) dt` for every `φ ∈ C_c¹(ℝ)`. -/
theorem pvAt_eq_tendsto_cauchyPV {φ : ℝ → ℂ} (hdiff : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (a : ℝ) :
    Tendsto (fun δ : ℝ => ∫ t in {t : ℝ | δ ≤ |t - a|}, φ t / ((t - a : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (pvAt φ a)) := by
  obtain ⟨⟨K, hK0, hK⟩, ⟨M, hM0, hM⟩, ⟨R, hR1, hR⟩⟩ := cc1_bounds hdiff hsupp
  have hdiff_all : Differentiable ℝ φ := hdiff.differentiable one_ne_zero
  have hmvt (u : ℝ) : ‖φ (u + a) - φ a‖ ≤ M * |u| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff_all x)
      (fun x _ => hM x) convex_univ (Set.mem_univ a) (Set.mem_univ (u + a))
    simpa [Real.norm_eq_abs] using h
  -- Rewrite the punctured integral via `t = u + a` and split into `δ ≤ |u| ≤ 1` and `|u| > 1`
  have hrewrite : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∫ t in {t : ℝ | δ ≤ |t - a|}, φ t / ((t - a : ℝ) : ℂ)) =
        (∫ u in Set.Icc (-1 : ℝ) 1,
          (if δ ≤ |u| then (φ (u + a) - φ a) / (u : ℂ) else 0)) +
        (∫ u in (Set.Icc (-1 : ℝ) 1)ᶜ, φ (u + a) / (u : ℂ)) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hshift : (∫ t in {t : ℝ | δ ≤ |t - a|}, φ t / ((t - a : ℝ) : ℂ)) =
        ∫ u : ℝ, (if δ ≤ |u| then φ (u + a) / (u : ℂ) else 0) := by
      rw [← MeasureTheory.integral_indicator (by
        exact isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
          |>.measurableSet)]
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun t => Set.indicator {t : ℝ | δ ≤ |t - a|} (fun t => φ t / ((t - a : ℝ) : ℂ)) t) a]
      congr 1; funext u
      simp [Set.indicator]
    rw [hshift]
    have hint_all : Integrable (fun u : ℝ => if δ ≤ |u| then φ (u + a) / (u : ℂ) else 0) := by
      have hB : Integrable (Set.indicator (Set.Icc (-(R + |a|)) (R + |a|))
          (fun _ : ℝ => K / δ)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      refine hB.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        exact Measurable.ite
          ((isClosed_le continuous_const continuous_abs).measurableSet)
          ((hdiff.continuous.comp (continuous_id.add continuous_const)).measurable.div
            Complex.continuous_ofReal.measurable)
          measurable_const
      · by_cases hdu : δ ≤ |u|
        · simp only [hdu, ↓reduceIte]
          by_cases hu : |u| ≤ R + |a|
          · have hmem : u ∈ Set.Icc (-(R + |a|)) (R + |a|) := abs_le.mp hu
            simp only [Set.indicator_of_mem hmem, norm_div, Complex.norm_real, Real.norm_eq_abs]
            exact div_le_div₀ hK0 (hK _) hδ.1 hdu
          · push Not at hu
            have hbig : R ≤ |u + a| := by
              have htri : |u| - |a| ≤ |u + a| := by
                simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub u (-a)
              linarith
            rw [hR (u + a) hbig, zero_div, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hδ.1.le) _
        · simp only [hdu, ↓reduceIte, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hδ.1.le) _
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hint_all]
    congr 1
    · -- On `Icc (-1) 1`, subtract `φ a / u` which integrates to `0` on `δ ≤ |u| ≤ 1` by oddness
      have hodd : (∫ u in Set.Icc (-1 : ℝ) 1, if δ ≤ |u| then φ a / (u : ℂ) else 0) = 0 := by
        have hneg := MeasureTheory.integral_neg_eq_self
          (fun u : ℝ => Set.indicator (Set.Icc (-1 : ℝ) 1)
            (fun u => if δ ≤ |u| then φ a / (u : ℂ) else 0) u) volume
        have hpt : (fun u : ℝ => Set.indicator (Set.Icc (-1 : ℝ) 1)
            (fun u => if δ ≤ |u| then φ a / (u : ℂ) else 0) (-u)) =
            fun u : ℝ => -(Set.indicator (Set.Icc (-1 : ℝ) 1)
              (fun u => if δ ≤ |u| then φ a / (u : ℂ) else 0) u) := by
          funext u
          by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
          · have hnu : -u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
            simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hnu, abs_neg]
            split_ifs
            · push_cast; ring
            · simp
          · have hnu : -u ∉ Set.Icc (-1 : ℝ) 1 := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
            simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnu]
        rw [← MeasureTheory.integral_indicator measurableSet_Icc]
        rw [hpt, MeasureTheory.integral_neg] at hneg
        have h2 : (2 : ℂ) * (∫ u : ℝ, Set.indicator (Set.Icc (-1 : ℝ) 1)
            (fun u => if δ ≤ |u| then φ a / (u : ℂ) else 0) u) = 0 := by
          linear_combination -hneg
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      have hint_const : IntegrableOn (fun u : ℝ => if δ ≤ |u| then φ a / (u : ℂ) else 0)
          (Set.Icc (-1 : ℝ) 1) := by
        refine (integrableOn_const (C := ‖φ a‖ / δ) (hs := measure_Icc_lt_top.ne)).mono' ?_
          (Filter.Eventually.of_forall fun u => ?_)
        · exact (Measurable.ite ((isClosed_le continuous_const continuous_abs).measurableSet)
            (measurable_const.div Complex.continuous_ofReal.measurable) measurable_const).aestronglyMeasurable
        · split_ifs with hdu
          · rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
            exact div_le_div₀ (norm_nonneg _) le_rfl hδ.1 hdu
          · rw [norm_zero]; exact div_nonneg (norm_nonneg _) hδ.1.le
      have hsub := MeasureTheory.integral_sub hint_all.integrableOn hint_const
      rw [hodd, sub_zero] at hsub
      rw [← hsub]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
      split_ifs <;> ring
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc.compl fun u hu => ?_
      have hgt : 1 < |u| := by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [show δ ≤ |u| by linarith [hδ.2]]
  refine (Tendsto.congr' (hrewrite.mono fun _ h => h.symm)) ?_
  unfold pvAt
  refine Tendsto.add ?_ tendsto_const_nhds
  -- Dominated convergence on `Icc (-1) 1` with constant bound `M`
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
  · refine Filter.Eventually.of_forall fun δ => ?_
    exact (Measurable.ite ((isClosed_le continuous_const continuous_abs).measurableSet)
      (((hdiff.continuous.comp (continuous_id.add continuous_const)).sub continuous_const).measurable.div
        Complex.continuous_ofReal.measurable) measurable_const).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun δ => Filter.Eventually.of_forall fun u => ?_
    split_ifs with hdu
    · by_cases hu0 : u = 0
      · subst hu0; simp [hM0]
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
        exact (div_le_iff₀ (abs_pos.mpr hu0)).mpr (hmvt u)
    · rw [norm_zero]; exact hM0
  · have hae0 : ∀ᵐ u ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), u ≠ 0 := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
      filter_upwards [this] with u hu _
      exact hu
    filter_upwards [hae0] with u hu0
    have hpos : 0 < |u| := abs_pos.mpr hu0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    simp [hδ.2.le]

/-- **General Sokhotski–Plemelj theorem for `φ ∈ C_c¹(ℝ)`:**
for any `α → a` and `β → 0⁺` along a countably generated filter `l`, and `sgn ∈ {1, -1}`,
`∫ t, φ(t) / (t - (α s + i sgn β s)) dt → pvAt φ a + i sgn π φ(a)`. -/
theorem sokhotski_plemelj_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {φ : ℝ → ℂ} (hdiff : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    {α β : ι → ℝ} {a sgn : ℝ} (hsgn : sgn ^ 2 = 1)
    (hα : Tendsto α l (𝓝 a)) (hβ : Tendsto β l (𝓝[>] 0)) :
    Tendsto (fun s => ∫ t : ℝ, φ t / ((t : ℂ) - ((α s : ℂ) + ((sgn * β s : ℝ) : ℂ) * Complex.I)))
      l (𝓝 (pvAt φ a + ((sgn * Real.pi : ℝ) : ℂ) * Complex.I * φ a)) := by
  obtain ⟨⟨K, hK0, hK⟩, ⟨M, hM0, hM⟩, ⟨R, hR1, hR⟩⟩ := cc1_bounds hdiff hsupp
  have hdiff_all : Differentiable ℝ φ := hdiff.differentiable one_ne_zero
  have hmvt (a' u : ℝ) : ‖φ (u + a') - φ a'‖ ≤ M * |u| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hdiff_all x)
      (fun x _ => hM x) convex_univ (Set.mem_univ a') (Set.mem_univ (u + a'))
    simpa [Real.norm_eq_abs] using h
  have hβ0 : Tendsto β l (𝓝 0) := hβ.mono_right nhdsWithin_le_nhds
  have hβpos : ∀ᶠ s in l, 0 < β s := hβ.eventually self_mem_nhdsWithin
  have hαnear : ∀ᶠ s in l, |α s - a| ≤ 1 := by
    have hmem : Set.Icc (a - 1) (a + 1) ∈ 𝓝 a := Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hα.eventually hmem] with s hs
    exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- Rewrite integral via shift `t = u + α s` and split into `Icc (-1) 1` and `(Icc (-1) 1)ᶜ`
  have hsplit : ∀ᶠ s in l,
      (∫ t : ℝ, φ t / ((t : ℂ) - ((α s : ℂ) + ((sgn * β s : ℝ) : ℂ) * Complex.I))) =
        (∫ u in Set.Icc (-1 : ℝ) 1,
          (φ (u + α s) - φ (α s)) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) +
        φ (α s) * (((2 * sgn * Real.arctan (1 / β s) : ℝ) : ℂ) * Complex.I) +
        (∫ u in (Set.Icc (-1 : ℝ) 1)ᶜ,
          φ (u + α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) := by
    filter_upwards [hβpos, hαnear] with s hb ha'
    have hshift : (∫ t : ℝ, φ t / ((t : ℂ) - ((α s : ℂ) + ((sgn * β s : ℝ) : ℂ) * Complex.I))) =
        ∫ u : ℝ, φ (u + α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I) := by
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun t : ℝ => φ t / ((t : ℂ) - ((α s : ℂ) + ((sgn * β s : ℝ) : ℂ) * Complex.I))) (α s)]
      congr 1; funext u
      congr 1; push_cast; ring
    rw [hshift]
    have hden_ge (u : ℝ) : β s ≤ ‖(u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I‖ := by
      have h1 := abs_im_le_norm_sub_I u (sgn * β s)
      have habs : |sgn * β s| = β s := by
        rw [abs_mul, abs_of_pos hb]
        have hs1 : |sgn| = 1 := by nlinarith [sq_abs sgn, abs_nonneg sgn]
        rw [hs1, one_mul]
      linarith
    have hint_all : Integrable (fun u : ℝ =>
        φ (u + α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) := by
      have hB : Integrable (Set.indicator (Set.Icc (-(R + |a| + 1)) (R + |a| + 1))
          (fun _ : ℝ => K / β s)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      refine hB.mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
      · exact ((hdiff.continuous.comp (continuous_id.add continuous_const)).div
          (Complex.continuous_ofReal.sub continuous_const) fun u h0 => by
          change (u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I = 0 at h0
          have := hden_ge u; rw [h0, norm_zero] at this
          exact hb.ne' (le_antisymm this hb.le)).aestronglyMeasurable
      · by_cases hu : |u| ≤ R + |a| + 1
        · have hmem : u ∈ Set.Icc (-(R + |a| + 1)) (R + |a| + 1) := abs_le.mp hu
          simp only [Set.indicator_of_mem hmem, norm_div]
          exact div_le_div₀ hK0 (hK _) hb (hden_ge u)
        · push Not at hu
          have hbig : R ≤ |u + α s| := by
            have htri : |u| - |α s| ≤ |u + α s| := by
              simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub u (-α s)
            have ha_le : |α s| ≤ |a| + 1 := by
              have h2 := abs_sub_abs_le_abs_sub (α s) a
              linarith
            linarith
          rw [hR (u + α s) hbig, zero_div, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hb.le) _
    rw [← MeasureTheory.integral_add_compl measurableSet_Icc hint_all]
    congr 1
    have hint_const : IntegrableOn (fun u : ℝ =>
        φ (α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) (Set.Icc (-1 : ℝ) 1) := by
      refine (integrableOn_const (C := ‖φ (α s)‖ / β s) (hs := measure_Icc_lt_top.ne)).mono' ?_
        (Filter.Eventually.of_forall fun u => ?_)
      · exact (continuous_const.div (Complex.continuous_ofReal.sub continuous_const) fun u h0 => by
          change (u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I = 0 at h0
          have := hden_ge u; rw [h0, norm_zero] at this
          exact hb.ne' (le_antisymm this hb.le)).aestronglyMeasurable
      · rw [norm_div]
        exact div_le_div₀ (norm_nonneg _) le_rfl hb (hden_ge u)
    have hsub := MeasureTheory.integral_sub hint_all.integrableOn hint_const
    have hsplit_in : (∫ u in Set.Icc (-1 : ℝ) 1,
        φ (u + α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) =
      (∫ u in Set.Icc (-1 : ℝ) 1,
        (φ (u + α s) - φ (α s)) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) +
      (∫ u in Set.Icc (-1 : ℝ) 1,
        φ (α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) := by
      have heq : (∫ u in Set.Icc (-1 : ℝ) 1,
          (φ (u + α s) - φ (α s)) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) =
        ∫ u in Set.Icc (-1 : ℝ) 1,
          (φ (u + α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I) -
           φ (α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u _ => by ring
      rw [heq, hsub]; ring
    rw [hsplit_in]
    congr 1
    have hdiv_eq : (fun u : ℝ => φ (α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)) =
        fun u : ℝ => φ (α s) * ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I)⁻¹ :=
      funext fun _ => div_eq_mul_inv _ _
    rw [hdiv_eq, MeasureTheory.integral_const_mul, integral_Icc_inv_sub_I (β s) sgn hb hsgn]
  refine (Tendsto.congr' (hsplit.mono fun _ h => h.symm)) ?_
  -- Limit of piece 1 (inner difference integral) by DCT on `Icc (-1) 1`
  have ht1 : Tendsto (fun s => ∫ u in Set.Icc (-1 : ℝ) 1,
        (φ (u + α s) - φ (α s)) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I))
      l (𝓝 (∫ u in Set.Icc (-1 : ℝ) 1, (φ (u + a) - φ a) / (u : ℂ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
    · filter_upwards [hβpos] with s hb
      exact (((hdiff.continuous.comp (continuous_id.add continuous_const)).sub continuous_const).div
        (Complex.continuous_ofReal.sub continuous_const) fun u h0 => by
        change (u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I = 0 at h0
        have h1 := abs_im_le_norm_sub_I u (sgn * β s)
        rw [h0, norm_zero, abs_mul, abs_of_pos hb] at h1
        have hs1 : |sgn| = 1 := by nlinarith [sq_abs sgn, abs_nonneg sgn]
        rw [hs1, one_mul] at h1; linarith).aestronglyMeasurable
    · filter_upwards [hβpos] with s hb
      refine Filter.Eventually.of_forall fun u => ?_
      by_cases hu0 : u = 0
      · subst hu0; simp [hM0]
      · rw [norm_div]
        have hge : |u| ≤ ‖(u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I‖ :=
          abs_le_norm_sub_I u (sgn * β s)
        exact ((div_le_div₀ (by positivity) (hmvt (α s) u) (abs_pos.mpr hu0) hge).trans_eq
          (by field_simp [(abs_pos.mpr hu0).ne']))
    · have hae0 : ∀ᵐ u ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)), u ≠ 0 := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        have : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
        filter_upwards [this] with u hu _
        exact hu
      filter_upwards [hae0] with u hu0
      have hnum : Tendsto (fun s => φ (u + α s) - φ (α s)) l (𝓝 (φ (u + a) - φ a)) :=
        ((hdiff.continuous.tendsto (u + a)).comp (tendsto_const_nhds.add hα)).sub
          ((hdiff.continuous.tendsto a).comp hα)
      have hden : Tendsto (fun s => (u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I) l (𝓝 (u : ℂ)) := by
        have hmul : Tendsto (fun s => sgn * β s) l (𝓝 0) := by
          simpa only [mul_zero] using hβ0.const_mul sgn
        have h0 : Tendsto (fun s => ((sgn * β s : ℝ) : ℂ) * Complex.I) l (𝓝 0) := by
          simpa only [Function.comp_apply, Complex.ofReal_zero, zero_mul] using
            (Complex.continuous_ofReal.tendsto 0 |>.comp hmul).mul_const Complex.I
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      exact hnum.div hden (Complex.ofReal_ne_zero.mpr hu0)
  -- Limit of piece 2 (`φ(α s) * 2 sgn arctan(1 / β s) * I → sgn * π * I * φ(a)`)
  have ht2 : Tendsto (fun s => φ (α s) * (((2 * sgn * Real.arctan (1 / β s) : ℝ) : ℂ) * Complex.I))
      l (𝓝 (((sgn * Real.pi : ℝ) : ℂ) * Complex.I * φ a)) := by
    have hφa : Tendsto (fun s => φ (α s)) l (𝓝 (φ a)) := (hdiff.continuous.tendsto a).comp hα
    have hinv : Tendsto (fun s => 1 / β s) l atTop :=
      (tendsto_inv_nhdsGT_zero.comp hβ).congr fun s => (one_div (β s)).symm
    have hat : Tendsto (fun s => Real.arctan (1 / β s)) l (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hinv
    have hsc : Tendsto (fun s => (((2 * sgn * Real.arctan (1 / β s) : ℝ) : ℂ) * Complex.I))
        l (𝓝 (((sgn * Real.pi : ℝ) : ℂ) * Complex.I)) := by
      have hr : Tendsto (fun s => 2 * sgn * Real.arctan (1 / β s)) l (𝓝 (sgn * Real.pi)) := by
        have h := hat.const_mul (2 * sgn)
        rwa [show 2 * sgn * (Real.pi / 2) = sgn * Real.pi by ring] at h
      exact (Complex.continuous_ofReal.tendsto _ |>.comp hr).mul_const Complex.I
    simpa [mul_comm] using hφa.mul hsc
  -- Limit of piece 3 (outer integral on `(Icc (-1) 1)ᶜ`) by DCT with compact-support indicator bound
  have ht3 : Tendsto (fun s => ∫ u in (Set.Icc (-1 : ℝ) 1)ᶜ,
        φ (u + α s) / ((u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I))
      l (𝓝 (∫ u in (Set.Icc (-1 : ℝ) 1)ᶜ, φ (u + a) / (u : ℂ))) := by
    let B : ℝ → ℝ := Set.indicator (Set.Icc (-(R + |a| + 1)) (R + |a| + 1)) (fun _ => K)
    have hB_int : IntegrableOn B (Set.Icc (-1 : ℝ) 1)ᶜ :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).integrableOn
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · filter_upwards [hβpos] with s hb
      exact ((hdiff.continuous.comp (continuous_id.add continuous_const)).div
        (Complex.continuous_ofReal.sub continuous_const) fun u h0 => by
        change (u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I = 0 at h0
        have h1 := abs_im_le_norm_sub_I u (sgn * β s)
        rw [h0, norm_zero, abs_mul, abs_of_pos hb] at h1
        have hs1 : |sgn| = 1 := by nlinarith [sq_abs sgn, abs_nonneg sgn]
        rw [hs1, one_mul] at h1; linarith).aestronglyMeasurable
    · filter_upwards [hαnear] with s ha'
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc.compl]
      refine Filter.Eventually.of_forall fun u hu => ?_
      have hu1 : 1 < |u| := by
        simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      by_cases hbox : |u| ≤ R + |a| + 1
      · have hmem : u ∈ Set.Icc (-(R + |a| + 1)) (R + |a| + 1) := abs_le.mp hbox
        simp only [B, Set.indicator_of_mem hmem, norm_div]
        have hge : 1 ≤ ‖(u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I‖ :=
          hu1.le.trans (abs_le_norm_sub_I u (sgn * β s))
        exact (div_le_div₀ hK0 (hK _) zero_lt_one hge).trans_eq (div_one K)
      · push Not at hbox
        have hbig : R ≤ |u + α s| := by
          have htri : |u| - |α s| ≤ |u + α s| := by
            simpa [sub_neg_eq_add, abs_neg] using abs_sub_abs_le_abs_sub u (-α s)
          have ha_le : |α s| ≤ |a| + 1 := by
            have h2 := abs_sub_abs_le_abs_sub (α s) a
            linarith
          linarith
        rw [hR (u + α s) hbig, zero_div, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hK0) _
    · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc.compl]
      refine Filter.Eventually.of_forall fun u hu => ?_
      have hu0 : u ≠ 0 := fun h0 => hu (by subst h0; exact ⟨by norm_num, by norm_num⟩)
      have hnum : Tendsto (fun s => φ (u + α s)) l (𝓝 (φ (u + a))) :=
        (hdiff.continuous.tendsto (u + a)).comp (tendsto_const_nhds.add hα)
      have hden : Tendsto (fun s => (u : ℂ) - ((sgn * β s : ℝ) : ℂ) * Complex.I) l (𝓝 (u : ℂ)) := by
        have hmul : Tendsto (fun s => sgn * β s) l (𝓝 0) := by
          simpa only [mul_zero] using hβ0.const_mul sgn
        have h0 : Tendsto (fun s => ((sgn * β s : ℝ) : ℂ) * Complex.I) l (𝓝 0) := by
          simpa only [Function.comp_apply, Complex.ofReal_zero, zero_mul] using
            (Complex.continuous_ofReal.tendsto 0 |>.comp hmul).mul_const Complex.I
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      exact hnum.div hden (Complex.ofReal_ne_zero.mpr hu0)
  have hsum := (ht1.add ht2).add ht3
  have hlim_eq :
      (∫ u in Set.Icc (-1 : ℝ) 1, (φ (u + a) - φ a) / (u : ℂ)) +
          ((sgn * Real.pi : ℝ) : ℂ) * Complex.I * φ a +
        (∫ u in (Set.Icc (-1 : ℝ) 1)ᶜ, φ (u + a) / (u : ℂ)) =
      pvAt φ a + ((sgn * Real.pi : ℝ) : ℂ) * Complex.I * φ a := by
    unfold pvAt; ring
  rwa [hlim_eq] at hsum

/-! ### 3.2 Exact Partial Fractions & Equivalence of `ϑ → 0⁺` with Feynman `+iε` (and `ϑ → 0⁻` with `-iε`) -/

/-- Exact partial-fraction identity for the rotated propagator `rotInv D v mR mI (fourMom p0 pvec)`
when `ω = dispersionEnergy mR mI pvec > 0` and `rotQuad v mR mI (fourMom p0 pvec) ≠ 0`. -/
lemma rotInv_partial_fraction (D : DiracMatrices) (v mR mI : ℝ) (pvec : Fin 3 → ℝ) (p0 : ℝ)
    (hω : 0 < dispersionEnergy mR mI pvec)
    (hq : rotQuad v mR mI (fourMom p0 pvec) ≠ 0) :
    let ω := dispersionEnergy mR mI pvec
    let eNeg := Complex.exp (-(v : ℂ) * Complex.I)
    rotInv D v mR mI (fourMom p0 pvec) =
      (eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) - (ω : ℂ) * eNeg)) •
        rotNum D 0 mR mI (fourMom ω pvec) -
      (eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) + (ω : ℂ) * eNeg)) •
        rotNum D 0 mR mI (fourMom (-ω) pvec) := by
  intro ω eNeg
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hePos_ne : Complex.exp ((v : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have heNeg_ne : eNeg ≠ 0 := Complex.exp_ne_zero _
  have he_mul : Complex.exp ((v : ℂ) * Complex.I) * eNeg = 1 := by
    dsimp only [eNeg]; rw [← Complex.exp_add]; simp
  have he2_mul : Complex.exp (2 * (v : ℂ) * Complex.I) * (eNeg * eNeg) = 1 := by
    dsimp only [eNeg]; rw [← Complex.exp_add, ← Complex.exp_add]
    have : 2 * (v : ℂ) * Complex.I + (-(v : ℂ) * Complex.I + -(v : ℂ) * Complex.I) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hq_fac : rotQuad v mR mI (fourMom p0 pvec) =
      Complex.exp (2 * (v : ℂ) * Complex.I) *
        (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)) := by
    rw [rotQuad_fourMom]
    have h1 : Complex.exp (2 * (v : ℂ) * Complex.I) * ((ω : ℂ) ^ 2 * (eNeg * eNeg)) = (ω : ℂ) ^ 2 := by
      calc Complex.exp (2 * (v : ℂ) * Complex.I) * ((ω : ℂ) ^ 2 * (eNeg * eNeg))
          = (Complex.exp (2 * (v : ℂ) * Complex.I) * (eNeg * eNeg)) * (ω : ℂ) ^ 2 := by ring
        _ = (ω : ℂ) ^ 2 := by rw [he2_mul, one_mul]
    linear_combination h1
  have hsub_ne : (p0 : ℂ) - (ω : ℂ) * eNeg ≠ 0 := by
    intro h0; rw [h0, zero_mul, mul_zero] at hq_fac; exact hq hq_fac
  have hadd_ne : (p0 : ℂ) + (ω : ℂ) * eNeg ≠ 0 := by
    intro h0; rw [h0, mul_zero, mul_zero] at hq_fac; exact hq hq_fac
  -- Decompose `rotNum` into `p0`-term + spatial/mass remainder `R`
  let R : Matrix (Fin 4) (Fin 4) ℂ :=
    (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      ((pvec 0 : ℂ) • D.g 1 + (pvec 1 : ℂ) • D.g 2 + (pvec 2 : ℂ) • D.g 3) -
      (Complex.I * (mI : ℂ)) • D.g5
  have hN (v' q0 : ℝ) : rotNum D v' mR mI (fourMom q0 pvec) =
      (Complex.exp ((v' : ℂ) * Complex.I) * (q0 : ℂ)) • D.g 0 + R := by
    unfold rotNum rotB rotSlash fourMom
    simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_eq_add_neg]
    abel
  set a1 : ℂ := eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) - (ω : ℂ) * eNeg)
  set a2 : ℂ := eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) + (ω : ℂ) * eNeg)
  have hePos_eq : Complex.exp ((v : ℂ) * Complex.I) = eNeg⁻¹ :=
    eq_inv_of_mul_eq_one_left he_mul
  have he2_eq : Complex.exp (2 * (v : ℂ) * Complex.I) = (eNeg * eNeg)⁻¹ :=
    eq_inv_of_mul_eq_one_left he2_mul
  have hmul_ne : ((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg) ≠ 0 :=
    mul_ne_zero hsub_ne hadd_ne
  have h2ω_ne : (2 * (ω : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hωC
  have hc0 : (rotQuad v mR mI (fourMom p0 pvec))⁻¹ * (Complex.exp ((v : ℂ) * Complex.I) * (p0 : ℂ)) =
      a1 * (ω : ℂ) - a2 * (-(ω : ℂ)) := by
    rw [hq_fac, hePos_eq, he2_eq]
    dsimp only [a1, a2]
    have hL : ((eNeg * eNeg)⁻¹ * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)))⁻¹ *
        (eNeg⁻¹ * (p0 : ℂ)) =
        (eNeg * (p0 : ℂ)) / (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)) := by
      rw [mul_inv, inv_inv, div_eq_mul_inv]
      calc (eNeg * eNeg * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))⁻¹) *
            (eNeg⁻¹ * (p0 : ℂ))
          = (eNeg * (eNeg * eNeg⁻¹) * (p0 : ℂ)) *
              (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))⁻¹ := by ring
        _ = (eNeg * (p0 : ℂ)) *
              (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))⁻¹ := by
              rw [mul_inv_cancel₀ heNeg_ne, mul_one]
    rw [hL]
    refine mul_right_cancel₀ (mul_ne_zero h2ω_ne hmul_ne) ?_
    have h1 : (eNeg * (p0 : ℂ)) / (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)) *
        ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) =
        2 * (ω : ℂ) * eNeg * (p0 : ℂ) := by
      rw [div_eq_mul_inv]
      calc (eNeg * (p0 : ℂ) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))⁻¹) *
            ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)))
          = 2 * (ω : ℂ) * eNeg * (p0 : ℂ) *
              ((((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))⁻¹ *
               (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) := by ring
        _ = 2 * (ω : ℂ) * eNeg * (p0 : ℂ) := by rw [inv_mul_cancel₀ hmul_ne, mul_one]
    have h2 : (eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) - (ω : ℂ) * eNeg) * (ω : ℂ) -
        eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) + (ω : ℂ) * eNeg) * -(ω : ℂ)) *
        ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) =
        2 * (ω : ℂ) * eNeg * (p0 : ℂ) := by
      have ha : eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) - (ω : ℂ) * eNeg) * (ω : ℂ) *
          ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) =
          eNeg * (ω : ℂ) * ((p0 : ℂ) + (ω : ℂ) * eNeg) := by
        simp only [div_eq_mul_inv]
        calc eNeg * (2 * (ω : ℂ))⁻¹ * ((p0 : ℂ) - (ω : ℂ) * eNeg)⁻¹ * (ω : ℂ) *
              (2 * (ω : ℂ) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)))
            = eNeg * (ω : ℂ) * ((p0 : ℂ) + (ω : ℂ) * eNeg) *
                ((2 * (ω : ℂ))⁻¹ * (2 * (ω : ℂ))) *
                (((p0 : ℂ) - (ω : ℂ) * eNeg)⁻¹ * ((p0 : ℂ) - (ω : ℂ) * eNeg)) := by ring
          _ = eNeg * (ω : ℂ) * ((p0 : ℂ) + (ω : ℂ) * eNeg) := by
                rw [inv_mul_cancel₀ h2ω_ne, inv_mul_cancel₀ hsub_ne, mul_one, mul_one]
      have hb : eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) + (ω : ℂ) * eNeg) * -(ω : ℂ) *
          ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) =
          -(eNeg * (ω : ℂ) * ((p0 : ℂ) - (ω : ℂ) * eNeg)) := by
        simp only [div_eq_mul_inv]
        calc eNeg * (2 * (ω : ℂ))⁻¹ * ((p0 : ℂ) + (ω : ℂ) * eNeg)⁻¹ * -(ω : ℂ) *
              (2 * (ω : ℂ) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)))
            = -(eNeg * (ω : ℂ) * ((p0 : ℂ) - (ω : ℂ) * eNeg)) *
                ((2 * (ω : ℂ))⁻¹ * (2 * (ω : ℂ))) *
                (((p0 : ℂ) + (ω : ℂ) * eNeg)⁻¹ * ((p0 : ℂ) + (ω : ℂ) * eNeg)) := by ring
          _ = -(eNeg * (ω : ℂ) * ((p0 : ℂ) - (ω : ℂ) * eNeg)) := by
                rw [inv_mul_cancel₀ h2ω_ne, inv_mul_cancel₀ hadd_ne, mul_one, mul_one]
      rw [sub_mul, ha, hb]; ring
    exact h1.trans h2.symm
  have hcR : (rotQuad v mR mI (fourMom p0 pvec))⁻¹ = a1 - a2 := by
    rw [hq_fac, he2_eq]
    dsimp only [a1, a2]
    rw [mul_inv, inv_inv]
    refine mul_right_cancel₀ (mul_ne_zero h2ω_ne hmul_ne) ?_
    have h1 : (eNeg * eNeg * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))⁻¹) *
        ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) =
        2 * (ω : ℂ) * (eNeg * eNeg) := by
      calc (eNeg * eNeg * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))⁻¹) *
            ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)))
          = 2 * (ω : ℂ) * (eNeg * eNeg) *
              ((((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))⁻¹ *
               (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) := by ring
        _ = 2 * (ω : ℂ) * (eNeg * eNeg) := by rw [inv_mul_cancel₀ hmul_ne, mul_one]
    have h2 : (eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) - (ω : ℂ) * eNeg) -
        eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) + (ω : ℂ) * eNeg)) *
        ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) =
        2 * (ω : ℂ) * (eNeg * eNeg) := by
      have ha : eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) - (ω : ℂ) * eNeg) *
          ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) =
          eNeg * ((p0 : ℂ) + (ω : ℂ) * eNeg) := by
        simp only [div_eq_mul_inv]
        calc eNeg * (2 * (ω : ℂ))⁻¹ * ((p0 : ℂ) - (ω : ℂ) * eNeg)⁻¹ *
              (2 * (ω : ℂ) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)))
            = eNeg * ((p0 : ℂ) + (ω : ℂ) * eNeg) *
                ((2 * (ω : ℂ))⁻¹ * (2 * (ω : ℂ))) *
                (((p0 : ℂ) - (ω : ℂ) * eNeg)⁻¹ * ((p0 : ℂ) - (ω : ℂ) * eNeg)) := by ring
          _ = eNeg * ((p0 : ℂ) + (ω : ℂ) * eNeg) := by
                rw [inv_mul_cancel₀ h2ω_ne, inv_mul_cancel₀ hsub_ne, mul_one, mul_one]
      have hb : eNeg / (2 * (ω : ℂ)) / ((p0 : ℂ) + (ω : ℂ) * eNeg) *
          ((2 * (ω : ℂ)) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg))) =
          eNeg * ((p0 : ℂ) - (ω : ℂ) * eNeg) := by
        simp only [div_eq_mul_inv]
        calc eNeg * (2 * (ω : ℂ))⁻¹ * ((p0 : ℂ) + (ω : ℂ) * eNeg)⁻¹ *
              (2 * (ω : ℂ) * (((p0 : ℂ) - (ω : ℂ) * eNeg) * ((p0 : ℂ) + (ω : ℂ) * eNeg)))
            = eNeg * ((p0 : ℂ) - (ω : ℂ) * eNeg) *
                ((2 * (ω : ℂ))⁻¹ * (2 * (ω : ℂ))) *
                (((p0 : ℂ) + (ω : ℂ) * eNeg)⁻¹ * ((p0 : ℂ) + (ω : ℂ) * eNeg)) := by ring
          _ = eNeg * ((p0 : ℂ) - (ω : ℂ) * eNeg) := by
                rw [inv_mul_cancel₀ h2ω_ne, inv_mul_cancel₀ hadd_ne, mul_one, mul_one]
      rw [sub_mul, ha, hb]; ring
    exact h1.trans h2.symm
  unfold rotInv
  rw [hN v p0, hN 0 ω, hN 0 (-ω)]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_neg,
    smul_add, smul_smul]
  rw [hc0, hcR, sub_smul, sub_smul]
  abel

/-- Real part `a_ε` of the off-axis simple pole `z = a_ε + i sgn b_ε` of
`feynmanInv D (-(sgn * eps))` for `ω > 0`, `eps > 0`, `sgn ∈ {-1, +1}` (Feynman `+iε` when
`sgn = -1`, anti-Feynman `-iε` when `sgn = +1`), satisfying `z² = ω² + i sgn eps` (paired with
`feynmanPoleIm` and `feynmanPole_sq`). -/
def feynmanPoleRe (ω eps : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (ω ^ 4 + eps ^ 2) + ω ^ 2) / 2)

def feynmanPoleIm (ω eps : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (ω ^ 4 + eps ^ 2) - ω ^ 2) / 2)

lemma feynmanPole_sq (ω eps sgn : ℝ) (hω : 0 < ω) (heps : 0 < eps) (hsgn : sgn ^ 2 = 1) :
    ((feynmanPoleRe ω eps : ℂ) + ((sgn * feynmanPoleIm ω eps : ℝ) : ℂ) * Complex.I) ^ 2 =
      (ω : ℂ) ^ 2 + ((sgn * eps : ℝ) : ℂ) * Complex.I := by
  have hge : ω ^ 2 ≤ Real.sqrt (ω ^ 4 + eps ^ 2) := by
    rw [← Real.sqrt_sq (sq_nonneg ω)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg eps])
  have hre2 : feynmanPoleRe ω eps ^ 2 = (Real.sqrt (ω ^ 4 + eps ^ 2) + ω ^ 2) / 2 :=
    Real.sq_sqrt (by linarith [sq_nonneg ω])
  have him2 : feynmanPoleIm ω eps ^ 2 = (Real.sqrt (ω ^ 4 + eps ^ 2) - ω ^ 2) / 2 :=
    Real.sq_sqrt (by linarith)
  have hprod : 2 * feynmanPoleRe ω eps * feynmanPoleIm ω eps = eps := by
    have hsq : (2 * feynmanPoleRe ω eps * feynmanPoleIm ω eps) ^ 2 = eps ^ 2 := by
      calc (2 * feynmanPoleRe ω eps * feynmanPoleIm ω eps) ^ 2
          = 4 * feynmanPoleRe ω eps ^ 2 * feynmanPoleIm ω eps ^ 2 := by ring
        _ = (Real.sqrt (ω ^ 4 + eps ^ 2)) ^ 2 - (ω ^ 2) ^ 2 := by rw [hre2, him2]; ring
        _ = (ω ^ 4 + eps ^ 2) - ω ^ 4 := by rw [Real.sq_sqrt (by positivity)]; ring
        _ = eps ^ 2 := by ring
    have hnonneg : 0 ≤ 2 * feynmanPoleRe ω eps * feynmanPoleIm ω eps := by
      unfold feynmanPoleRe feynmanPoleIm; positivity
    nlinarith [sq_nonneg (2 * feynmanPoleRe ω eps * feynmanPoleIm ω eps - eps)]
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, zero_add, Complex.add_im,
      Complex.mul_im]
    calc feynmanPoleRe ω eps * feynmanPoleRe ω eps - sgn * feynmanPoleIm ω eps * (sgn * feynmanPoleIm ω eps)
        = feynmanPoleRe ω eps ^ 2 - sgn ^ 2 * feynmanPoleIm ω eps ^ 2 := by ring
      _ = ω * ω := by rw [hsgn, one_mul, hre2, him2]; ring
  · simp only [sq, Complex.mul_im, Complex.add_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      zero_mul, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, zero_add,
      Complex.add_im, Complex.mul_re]
    calc feynmanPoleRe ω eps * (sgn * feynmanPoleIm ω eps) + sgn * feynmanPoleIm ω eps * feynmanPoleRe ω eps
        = sgn * (2 * feynmanPoleRe ω eps * feynmanPoleIm ω eps) := by ring
      _ = sgn * eps := by rw [hprod]

/-- Exact partial-fraction decomposition for `feynmanInv D (-sgn * eps)`
(`ω > 0`, `eps > 0`, `sgn ∈ {1, -1}`):
when `sgn = -1` this is Feynman `+iε`; when `sgn = +1` this is anti-Feynman `-iε`. -/
lemma feynmanInv_partial_fraction (D : DiracMatrices) (eps mR mI sgn : ℝ) (pvec : Fin 3 → ℝ)
    (p0 : ℝ) (hω : 0 < dispersionEnergy mR mI pvec) (heps : 0 < eps) (hsgn : sgn ^ 2 = 1) :
    let ω := dispersionEnergy mR mI pvec
    let z : ℂ := (feynmanPoleRe ω eps : ℂ) + ((sgn * feynmanPoleIm ω eps : ℝ) : ℂ) * Complex.I
    let R : Matrix (Fin 4) (Fin 4) ℂ :=
      (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        ((pvec 0 : ℂ) • D.g 1 + (pvec 1 : ℂ) • D.g 2 + (pvec 2 : ℂ) • D.g 3) -
        (Complex.I * (mI : ℂ)) • D.g5
    feynmanInv D (-(sgn * eps)) mR mI (fourMom p0 pvec) =
      ((1 / (2 * z)) / ((p0 : ℂ) - z)) • (z • D.g 0 + R) -
      ((1 / (2 * z)) / ((p0 : ℂ) + z)) • ((-z) • D.g 0 + R) := by
  intro ω z R
  have hz2 : z ^ 2 = (ω : ℂ) ^ 2 + ((sgn * eps : ℝ) : ℂ) * Complex.I :=
    feynmanPole_sq ω eps sgn hω heps hsgn
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hz2
    have hre := congrArg Complex.re hz2
    simp only [Complex.zero_re, Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re, Complex.I_im, mul_one, add_zero] at hre
    exact hω.ne' (sq_eq_zero_iff.mp (by nlinarith))
  have him_pos : 0 < feynmanPoleIm ω eps := by
    unfold feynmanPoleIm
    refine Real.sqrt_pos.mpr ?_
    have hlt : ω ^ 2 < Real.sqrt (ω ^ 4 + eps ^ 2) := by
      rw [← Real.sqrt_sq (sq_nonneg ω)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    linarith
  have hz_im_ne : sgn * feynmanPoleIm ω eps ≠ 0 := by
    intro h0
    have : feynmanPoleIm ω eps ^ 2 = 0 := by
      calc feynmanPoleIm ω eps ^ 2 = sgn ^ 2 * feynmanPoleIm ω eps ^ 2 := by rw [hsgn, one_mul]
        _ = (sgn * feynmanPoleIm ω eps) ^ 2 := by ring
        _ = 0 := by rw [h0]; ring
    exact him_pos.ne' (sq_eq_zero_iff.mp this)
  have hsub_ne : (p0 : ℂ) - z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [z, Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
      zero_sub, neg_eq_zero, Complex.zero_im] at him
    exact hz_im_ne him
  have hadd_ne : (p0 : ℂ) + z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.zero_im] at him
    exact hz_im_ne him
  have hden : rotQuad 0 mR mI (fourMom p0 pvec) + ((-(sgn * eps) : ℝ) : ℂ) * Complex.I =
      ((p0 : ℂ) - z) * ((p0 : ℂ) + z) := by
    rw [rotQuad_fourMom]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    have h1 : (p0 : ℂ) ^ 2 - (ω : ℂ) ^ 2 + ((-(sgn * eps) : ℝ) : ℂ) * Complex.I =
        (p0 : ℂ) ^ 2 - ((ω : ℂ) ^ 2 + ((sgn * eps : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [show (dispersionEnergy mR mI pvec : ℂ) = (ω : ℂ) from rfl, h1, ← hz2]
    ring
  have hN : rotNum D 0 mR mI (fourMom p0 pvec) = (p0 : ℂ) • D.g 0 + R := by
    unfold rotNum rotB rotSlash fourMom
    simp only [R, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, sub_eq_add_neg]
    abel
  set a1 : ℂ := 1 / (2 * z) / ((p0 : ℂ) - z)
  set a2 : ℂ := 1 / (2 * z) / ((p0 : ℂ) + z)
  have hc0 : (((p0 : ℂ) - z) * ((p0 : ℂ) + z))⁻¹ * (p0 : ℂ) = a1 * z - a2 * (-z) := by
    dsimp only [a1, a2]; field_simp [hsub_ne, hadd_ne, hz_ne]; ring
  have hcR : (((p0 : ℂ) - z) * ((p0 : ℂ) + z))⁻¹ = a1 - a2 := by
    dsimp only [a1, a2]; field_simp [hsub_ne, hadd_ne, hz_ne]; ring
  unfold feynmanInv
  rw [hden, hN]
  simp only [smul_add, smul_smul]
  rw [hc0, hcR, sub_smul, sub_smul]
  abel

/-- Helper: integrability of `φ(t) / (t - (a' + i b'))` for `φ ∈ C_c¹(ℝ)` and `b' ≠ 0`. -/
lemma integrable_cc1_div_pole {φ : ℝ → ℂ} (hdiff : ContDiff ℝ 1 φ)
    (hsupp : HasCompactSupport φ) (a' b' : ℝ) (hb' : b' ≠ 0) :
    Integrable (fun t : ℝ => φ t / ((t : ℂ) - ((a' : ℂ) + (b' : ℂ) * Complex.I))) := by
  obtain ⟨⟨K, hK0, hK⟩, _, ⟨R, _, hR⟩⟩ := cc1_bounds hdiff hsupp
  have hden_ge (t : ℝ) : |b'| ≤ ‖(t : ℂ) - ((a' : ℂ) + (b' : ℂ) * Complex.I)‖ := by
    rw [show (t : ℂ) - ((a' : ℂ) + (b' : ℂ) * Complex.I) =
      ((t - a' : ℝ) : ℂ) - (b' : ℂ) * Complex.I by push_cast; ring]
    exact abs_im_le_norm_sub_I (t - a') b'
  have hB : Integrable (Set.indicator (Set.Icc (-R) R) (fun _ : ℝ => K / |b'|)) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  refine hB.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (hdiff.continuous.div (Complex.continuous_ofReal.sub continuous_const) fun t h0 => by
      change (t : ℂ) - ((a' : ℂ) + (b' : ℂ) * Complex.I) = 0 at h0
      have := hden_ge t; rw [h0, norm_zero] at this
      exact hb' (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))).aestronglyMeasurable
  · by_cases ht : |t| ≤ R
    · have hmem : t ∈ Set.Icc (-R) R := abs_le.mp ht
      simp only [Set.indicator_of_mem hmem, norm_div]
      exact div_le_div₀ hK0 (hK _) (abs_pos.mpr hb') (hden_ge t)
    · push Not at ht
      rw [hR t ht.le, zero_div, norm_zero]
      by_cases hmem : t ∈ Set.Icc (-R) R
      · simp [Set.indicator_of_mem hmem]; positivity
      · simp [Set.indicator_of_notMem hmem]

/-- Unified entrywise limit for the rotated contour (`v → 0⁺` with `sgn = -1`, or `v → 0⁻` with
`sgn = +1`) when `ω = dispersionEnergy mR mI pvec > 0` and `φ ∈ C_c¹(ℝ)`. -/
lemma rotatedTimeIntegral_tendsto_signed (D : DiracMatrices) (mR mI : ℝ) (pvec : Fin 3 → ℝ)
    {φ : ℝ → ℂ} (hdiff : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hω : 0 < dispersionEnergy mR mI pvec) (s0 : ℝ) (hs0 : s0 ^ 2 = 1) (i j : Fin 4) :
    Tendsto (fun t : ℝ => rotatedTimeIntegral D (s0 * t) mR mI pvec φ i j)
      (𝓝[>] 0) (𝓝 (diracPropagatorDistLimit D mR mI pvec φ (-s0) i j)) := by
  set ω := dispersionEnergy mR mI pvec
  let Np := rotNum D 0 mR mI (fourMom ω pvec)
  let Nm := rotNum D 0 mR mI (fourMom (-ω) pvec)
  -- Express `ω * exp(-i s0 t) = (ω cos t) + (-s0) * (ω sin t) * I`
  have hpol (t : ℝ) : (ω : ℂ) * Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) =
      ((ω * Real.cos t : ℝ) : ℂ) + ((((-s0) * (ω * Real.sin t) : ℝ) : ℂ) * Complex.I) := by
    have hcos : Real.cos (-(s0 * t)) = Real.cos t := by
      rw [Real.cos_neg]
      rcases sq_eq_one_iff.mp hs0 with rfl | rfl <;> simp
    have hsin : Real.sin (-(s0 * t)) = (-s0) * Real.sin t := by
      rw [Real.sin_neg]
      rcases sq_eq_one_iff.mp hs0 with rfl | rfl <;> simp
    rw [show -((s0 * t : ℝ) : ℂ) * Complex.I = ((-(s0 * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, hcos, hsin]
    push_cast; ring
  have hpol_neg (t : ℝ) : -((ω : ℂ) * Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I)) =
      ((-(ω * Real.cos t) : ℝ) : ℂ) + (((s0 * (ω * Real.sin t) : ℝ) : ℂ) * Complex.I) := by
    rw [hpol t]; push_cast; ring
  have hsin_tend : Tendsto (fun t : ℝ => ω * Real.sin t) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => ω * Real.sin t) := by fun_prop
      have ht : Tendsto (fun t : ℝ => ω * Real.sin t) (𝓝 0) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := 0)).tendsto
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with t ht
      exact mul_pos hω (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]))
  have hcos_tend : Tendsto (fun t : ℝ => ω * Real.cos t) (𝓝[>] 0) (𝓝 ω) := by
    have hcont : Continuous (fun t : ℝ => ω * Real.cos t) := by fun_prop
    have ht : Tendsto (fun t : ℝ => ω * Real.cos t) (𝓝 0) (𝓝 ω) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have hneg_cos_tend : Tendsto (fun t : ℝ => -(ω * Real.cos t)) (𝓝[>] 0) (𝓝 (-ω)) :=
    hcos_tend.neg
  have hsp1 := sokhotski_plemelj_tendsto hdiff hsupp (by rw [neg_sq]; exact hs0 : (-s0) ^ 2 = 1)
    hcos_tend hsin_tend
  have hsp2 := sokhotski_plemelj_tendsto hdiff hsupp hs0 hneg_cos_tend hsin_tend
  -- Eventually on `t ∈ (0, π / 2)`, rewrite `rotatedTimeIntegral` using `rotInv_partial_fraction`
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      rotatedTimeIntegral D (s0 * t) mR mI pvec φ i j =
        (Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)) * Np i j) *
          (∫ p0 : ℝ, φ p0 / ((p0 : ℂ) - (((ω * Real.cos t : ℝ) : ℂ) +
            (((-s0) * (ω * Real.sin t) : ℝ) : ℂ) * Complex.I))) -
        (Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)) * Nm i j) *
          (∫ p0 : ℝ, φ p0 / ((p0 : ℂ) - (((-(ω * Real.cos t) : ℝ) : ℂ) +
            ((s0 * (ω * Real.sin t) : ℝ) : ℂ) * Complex.I))) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 2)] with t ht
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hq_ne (p0 : ℝ) : rotQuad (s0 * t) mR mI (fourMom p0 pvec) ≠ 0 := by
      rw [rotQuad_fourMom]
      intro h0
      have h' : Complex.exp (2 * ((s0 * t : ℝ) : ℂ) * Complex.I) * ((p0 ^ 2 : ℝ) : ℂ) -
          ((ω ^ 2 : ℝ) : ℂ) = 0 := by
        simpa only [Complex.ofReal_pow] using h0
      have hre : ‖Complex.exp (2 * ((s0 * t : ℝ) : ℂ) * Complex.I) * ((p0 ^ 2 : ℝ) : ℂ) -
          ((ω ^ 2 : ℝ) : ℂ)‖ ^ 2 = 0 := by
        rw [h', norm_zero, zero_pow two_ne_zero]
      rw [norm_sq_cexp_two_mul_sub] at hre
      have hsin_sq : Real.sin (s0 * t) ^ 2 = Real.sin t ^ 2 := by
        rcases sq_eq_one_iff.mp hs0 with rfl | rfl <;> simp
      rw [hsin_sq] at hre
      have hpos : 0 < (p0 ^ 2 + ω ^ 2) ^ 2 * Real.sin t ^ 2 := by positivity
      nlinarith [sq_nonneg ((p0 ^ 2 - ω ^ 2) * Real.cos (s0 * t))]
    have hpt (p0 : ℝ) :
        φ p0 * rotInv D (s0 * t) mR mI (fourMom p0 pvec) i j =
          (Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)) * Np i j) *
            (φ p0 / ((p0 : ℂ) - (((ω * Real.cos t : ℝ) : ℂ) +
              (((-s0) * (ω * Real.sin t) : ℝ) : ℂ) * Complex.I))) -
          (Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)) * Nm i j) *
            (φ p0 / ((p0 : ℂ) - (((-(ω * Real.cos t) : ℝ) : ℂ) +
              ((s0 * (ω * Real.sin t) : ℝ) : ℂ) * Complex.I))) := by
      have hij : rotInv D (s0 * t) mR mI (fourMom p0 pvec) i j =
          (Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)) /
            ((p0 : ℂ) - (ω : ℂ) * Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I))) * Np i j -
          (Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)) /
            ((p0 : ℂ) + (ω : ℂ) * Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I))) * Nm i j := by
        simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
          congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j)
            (rotInv_partial_fraction D (s0 * t) mR mI pvec p0 hω (hq_ne p0))
      have hd1 : (p0 : ℂ) - (ω : ℂ) * Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) =
          (p0 : ℂ) - (((ω * Real.cos t : ℝ) : ℂ) + (((-s0) * (ω * Real.sin t) : ℝ) : ℂ) * Complex.I) := by
        rw [hpol t]
      have hd2 : (p0 : ℂ) + (ω : ℂ) * Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) =
          (p0 : ℂ) - (((-(ω * Real.cos t) : ℝ) : ℂ) + ((s0 * (ω * Real.sin t) : ℝ) : ℂ) * Complex.I) := by
        rw [← hpol_neg t]; ring
      rw [hij, hd1, hd2]
      ring
    have hb1 : (-s0) * (ω * Real.sin t) ≠ 0 := by
      rcases sq_eq_one_iff.mp hs0 with rfl | rfl <;> positivity
    have hb2 : s0 * (ω * Real.sin t) ≠ 0 := by
      rcases sq_eq_one_iff.mp hs0 with rfl | rfl <;> positivity
    have hi1 := (integrable_cc1_div_pole hdiff hsupp (ω * Real.cos t) ((-s0) * (ω * Real.sin t)) hb1).const_mul
      (Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)) * Np i j)
    have hi2 := (integrable_cc1_div_pole hdiff hsupp (-(ω * Real.cos t)) (s0 * (ω * Real.sin t)) hb2).const_mul
      (Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)) * Nm i j)
    change (∫ p0 : ℝ, φ p0 * rotInv D (s0 * t) mR mI (fourMom p0 pvec) i j) = _
    simp_rw [hpt]
    rw [MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]
  refine (Tendsto.congr' (hev.mono fun _ h => h.symm)) ?_
  have hexp_tend : Tendsto (fun t : ℝ => Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)))
      (𝓝[>] 0) (𝓝 (1 / (2 * (ω : ℂ)))) := by
    have hcont : Continuous (fun t : ℝ => Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ))) := by
      fun_prop
    have ht : Tendsto (fun t : ℝ => Complex.exp (-((s0 * t : ℝ) : ℂ) * Complex.I) / (2 * (ω : ℂ)))
        (𝓝 0) (𝓝 (1 / (2 * (ω : ℂ)))) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have hlim := ((hexp_tend.mul (tendsto_const_nhds (x := Np i j))).mul hsp1).sub
    ((hexp_tend.mul (tendsto_const_nhds (x := Nm i j))).mul hsp2)
  convert hlim using 1
  unfold diracPropagatorDistLimit
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Np, Nm, ω]
  push_cast
  ring

lemma feynmanPoleRe_tendsto {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun eps : ℝ => feynmanPoleRe ω eps) (𝓝[>] 0) (𝓝 ω) := by
  have hcont : Continuous (fun eps : ℝ => feynmanPoleRe ω eps) := by
    unfold feynmanPoleRe; fun_prop
  have h0 : feynmanPoleRe ω 0 = ω := by
    unfold feynmanPoleRe
    have hsq : Real.sqrt (ω ^ 4 + 0 ^ 2) = ω ^ 2 := by
      rw [zero_pow two_ne_zero, add_zero, show ω ^ 4 = (ω ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg ω)]
    rw [hsq, show (ω ^ 2 + ω ^ 2) / 2 = ω ^ 2 by ring, Real.sqrt_sq hω.le]
  have ht : Tendsto (fun eps : ℝ => feynmanPoleRe ω eps) (𝓝 0) (𝓝 ω) := by
    simpa [h0] using (hcont.continuousAt (x := 0)).tendsto
  exact ht.mono_left nhdsWithin_le_nhds

lemma feynmanPoleIm_tendsto {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun eps : ℝ => feynmanPoleIm ω eps) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun eps : ℝ => feynmanPoleIm ω eps) := by
      unfold feynmanPoleIm; fun_prop
    have h0 : feynmanPoleIm ω 0 = 0 := by
      unfold feynmanPoleIm
      have hsq : Real.sqrt (ω ^ 4 + 0 ^ 2) = ω ^ 2 := by
        rw [zero_pow two_ne_zero, add_zero, show ω ^ 4 = (ω ^ 2) ^ 2 by ring,
          Real.sqrt_sq (sq_nonneg ω)]
      rw [hsq, sub_self, zero_div, Real.sqrt_zero]
    have ht : Tendsto (fun eps : ℝ => feynmanPoleIm ω eps) (𝓝 0) (𝓝 0) := by
      simpa [h0] using (hcont.continuousAt (x := 0)).tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with eps heps
    unfold feynmanPoleIm
    refine Real.sqrt_pos.mpr ?_
    have hlt : ω ^ 2 < Real.sqrt (ω ^ 4 + eps ^ 2) := by
      rw [← Real.sqrt_sq (sq_nonneg ω)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [Set.mem_Ioi.mp heps])
    linarith

def rotNumSpatial (D : DiracMatrices) (mR mI : ℝ) (pvec : Fin 3 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
    ((pvec 0 : ℂ) • D.g 1 + (pvec 1 : ℂ) • D.g 2 + (pvec 2 : ℂ) • D.g 3) -
    (Complex.I * (mI : ℂ)) • D.g5

def feynmanPole (ω sgn eps : ℝ) : ℂ :=
  (feynmanPoleRe ω eps : ℂ) + ((sgn * feynmanPoleIm ω eps : ℝ) : ℂ) * Complex.I

lemma feynmanTimeIntegral_split_eq (D : DiracMatrices) (mR mI : ℝ) (pvec : Fin 3 → ℝ)
    {φ : ℝ → ℂ} (hdiff : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hω : 0 < dispersionEnergy mR mI pvec) (sgn eps : ℝ) (hsgn : sgn ^ 2 = 1) (heps_pos : 0 < eps)
    (i j : Fin 4) :
    feynmanTimeIntegral D (-(sgn * eps)) mR mI pvec φ i j =
      (1 / (2 * feynmanPole (dispersionEnergy mR mI pvec) sgn eps) *
          (feynmanPole (dispersionEnergy mR mI pvec) sgn eps * D.g 0 i j +
            rotNumSpatial D mR mI pvec i j)) *
        (∫ p0 : ℝ, φ p0 / ((p0 : ℂ) - ((feynmanPoleRe (dispersionEnergy mR mI pvec) eps : ℂ) +
          ((sgn * feynmanPoleIm (dispersionEnergy mR mI pvec) eps : ℝ) : ℂ) * Complex.I))) -
      (1 / (2 * feynmanPole (dispersionEnergy mR mI pvec) sgn eps) *
          ((-feynmanPole (dispersionEnergy mR mI pvec) sgn eps) * D.g 0 i j +
            rotNumSpatial D mR mI pvec i j)) *
        (∫ p0 : ℝ, φ p0 / ((p0 : ℂ) - (((-feynmanPoleRe (dispersionEnergy mR mI pvec) eps : ℝ) : ℂ) +
          (((-sgn) * feynmanPoleIm (dispersionEnergy mR mI pvec) eps : ℝ) : ℂ) * Complex.I))) := by
  set ω := dispersionEnergy mR mI pvec
  set z := feynmanPole ω sgn eps
  set R := rotNumSpatial D mR mI pvec
  have him_pos : 0 < feynmanPoleIm ω eps := by
    unfold feynmanPoleIm
    refine Real.sqrt_pos.mpr ?_
    have hlt : ω ^ 2 < Real.sqrt (ω ^ 4 + eps ^ 2) := by
      rw [← Real.sqrt_sq (sq_nonneg ω)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    linarith
  have hb1 : sgn * feynmanPoleIm ω eps ≠ 0 := by
    rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;> positivity
  have hb2 : (-sgn) * feynmanPoleIm ω eps ≠ 0 := by
    rcases sq_eq_one_iff.mp hsgn with rfl | rfl <;> positivity
  have hpt (p0 : ℝ) :
      φ p0 * feynmanInv D (-(sgn * eps)) mR mI (fourMom p0 pvec) i j =
        (1 / (2 * z) * (z * D.g 0 i j + R i j)) *
          (φ p0 / ((p0 : ℂ) - ((feynmanPoleRe ω eps : ℂ) +
            ((sgn * feynmanPoleIm ω eps : ℝ) : ℂ) * Complex.I))) -
        (1 / (2 * z) * ((-z) * D.g 0 i j + R i j)) *
          (φ p0 / ((p0 : ℂ) - (((-feynmanPoleRe ω eps : ℝ) : ℂ) +
            (((-sgn) * feynmanPoleIm ω eps : ℝ) : ℂ) * Complex.I))) := by
    have hpf := feynmanInv_partial_fraction D eps mR mI sgn pvec p0 hω heps_pos hsgn
    have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M i j) hpf
    have hij : feynmanInv D (-(sgn * eps)) mR mI (fourMom p0 pvec) i j =
        ((1 / (2 * z)) / ((p0 : ℂ) - z)) * (z * D.g 0 i j + R i j) -
        ((1 / (2 * z)) / ((p0 : ℂ) + z)) * ((-z) * D.g 0 i j + R i j) := by
      change feynmanInv D (-(sgn * eps)) mR mI (fourMom p0 pvec) i j =
        (((1 / (2 * z)) / ((p0 : ℂ) - z)) • (z • D.g 0 + R) -
         ((1 / (2 * z)) / ((p0 : ℂ) + z)) • ((-z) • D.g 0 + R)) i j at h1
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul] at h1
      exact h1
    have hneg_z : (p0 : ℂ) + z =
        (p0 : ℂ) - (((-feynmanPoleRe ω eps : ℝ) : ℂ) +
          (((-sgn) * feynmanPoleIm ω eps : ℝ) : ℂ) * Complex.I) := by
      change (p0 : ℂ) + ((feynmanPoleRe ω eps : ℂ) + ((sgn * feynmanPoleIm ω eps : ℝ) : ℂ) * Complex.I) = _
      push_cast; ring
    have hpos_z : (p0 : ℂ) - z =
        (p0 : ℂ) - ((feynmanPoleRe ω eps : ℂ) +
          ((sgn * feynmanPoleIm ω eps : ℝ) : ℂ) * Complex.I) := rfl
    rw [hij, hneg_z, hpos_z]
    ring
  have hi1 := (integrable_cc1_div_pole hdiff hsupp (feynmanPoleRe ω eps)
    (sgn * feynmanPoleIm ω eps) hb1).const_mul
    (1 / (2 * z) * (z * D.g 0 i j + R i j))
  have hi2 := (integrable_cc1_div_pole hdiff hsupp (-feynmanPoleRe ω eps)
    ((-sgn) * feynmanPoleIm ω eps) hb2).const_mul
    (1 / (2 * z) * ((-z) * D.g 0 i j + R i j))
  change (∫ p0 : ℝ, φ p0 * feynmanInv D (-(sgn * eps)) mR mI (fourMom p0 pvec) i j) = _
  simp_rw [hpt]
  rw [MeasureTheory.integral_sub hi1 hi2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]

lemma feynmanTimeIntegral_limit_alg (D : DiracMatrices) (mR mI : ℝ) (pvec : Fin 3 → ℝ)
    (φ : ℝ → ℂ) (sgn : ℝ) (i j : Fin 4) :
    1 / (2 * (dispersionEnergy mR mI pvec : ℂ)) *
        ((dispersionEnergy mR mI pvec : ℂ) * D.g 0 i j + rotNumSpatial D mR mI pvec i j) *
        (pvAt φ (dispersionEnergy mR mI pvec) +
          ((sgn * Real.pi : ℝ) : ℂ) * Complex.I * φ (dispersionEnergy mR mI pvec)) -
      1 / (2 * (dispersionEnergy mR mI pvec : ℂ)) *
        ((-(dispersionEnergy mR mI pvec : ℂ)) * D.g 0 i j + rotNumSpatial D mR mI pvec i j) *
        (pvAt φ (-(dispersionEnergy mR mI pvec)) +
          (((-sgn) * Real.pi : ℝ) : ℂ) * Complex.I * φ (-(dispersionEnergy mR mI pvec))) =
    diracPropagatorDistLimit D mR mI pvec φ sgn i j := by
  set ω := dispersionEnergy mR mI pvec
  have hNp_eq : rotNum D 0 mR mI (fourMom ω pvec) i j =
      (ω : ℂ) * D.g 0 i j + rotNumSpatial D mR mI pvec i j := by
    unfold rotNum rotB rotSlash fourMom rotNumSpatial
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hNm_eq : rotNum D 0 mR mI (fourMom (-ω) pvec) i j =
      (-(ω : ℂ)) * D.g 0 i j + rotNumSpatial D mR mI pvec i j := by
    unfold rotNum rotB rotSlash fourMom rotNumSpatial
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, Complex.ofReal_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  change _ =
    (((1 : ℂ) / (2 * (ω : ℂ))) •
        (pvAt φ ω • rotNum D 0 mR mI (fourMom ω pvec) -
         pvAt φ (-ω) • rotNum D 0 mR mI (fourMom (-ω) pvec)) +
      ((sgn : ℂ) * Complex.I * (Real.pi : ℂ) / (2 * (ω : ℂ))) •
        (φ ω • rotNum D 0 mR mI (fourMom ω pvec) +
         φ (-ω) • rotNum D 0 mR mI (fourMom (-ω) pvec))) i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hNp_eq, hNm_eq]
  push_cast
  ring

lemma feynmanPole_tendsto {ω : ℝ} (hω : 0 < ω) (sgn : ℝ) :
    Tendsto (fun eps : ℝ => feynmanPole ω sgn eps) (𝓝[>] 0) (𝓝 (ω : ℂ)) := by
  have h1 : Tendsto (fun eps : ℝ => (feynmanPoleRe ω eps : ℂ)) (𝓝[>] 0) (𝓝 (ω : ℂ)) :=
    (Complex.continuous_ofReal.tendsto ω).comp (feynmanPoleRe_tendsto hω)
  have hmul : Tendsto (fun eps : ℝ => sgn * feynmanPoleIm ω eps) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((feynmanPoleIm_tendsto hω).mono_right nhdsWithin_le_nhds).const_mul sgn
  have h2 : Tendsto (fun eps : ℝ => ((sgn * feynmanPoleIm ω eps : ℝ) : ℂ) * Complex.I)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, Complex.ofReal_zero, zero_mul] using
      (Complex.continuous_ofReal.tendsto 0 |>.comp hmul).mul_const Complex.I
  unfold feynmanPole
  simpa only [add_zero] using h1.add h2

lemma feynmanCoeff_pos_tendsto {ω : ℝ} (hω : 0 < ω) (sgn : ℝ) (g0ij Rij : ℂ) :
    Tendsto (fun eps : ℝ => 1 / (2 * feynmanPole ω sgn eps) * (feynmanPole ω sgn eps * g0ij + Rij))
      (𝓝[>] 0) (𝓝 (1 / (2 * (ω : ℂ)) * ((ω : ℂ) * g0ij + Rij))) := by
  have hz := feynmanPole_tendsto hω sgn
  have h2ω_ne : (2 * (ω : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne')
  exact (tendsto_const_nhds.div (tendsto_const_nhds.mul hz) h2ω_ne).mul
    ((hz.mul tendsto_const_nhds).add tendsto_const_nhds)

lemma feynmanCoeff_neg_tendsto {ω : ℝ} (hω : 0 < ω) (sgn : ℝ) (g0ij Rij : ℂ) :
    Tendsto (fun eps : ℝ => 1 / (2 * feynmanPole ω sgn eps) * ((-feynmanPole ω sgn eps) * g0ij + Rij))
      (𝓝[>] 0) (𝓝 (1 / (2 * (ω : ℂ)) * ((-(ω : ℂ)) * g0ij + Rij))) := by
  have hz := feynmanPole_tendsto hω sgn
  have h2ω_ne : (2 * (ω : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hω.ne')
  exact (tendsto_const_nhds.div (tendsto_const_nhds.mul hz) h2ω_ne).mul
    ((hz.neg.mul tendsto_const_nhds).add tendsto_const_nhds)

/-- Unified entrywise limit for the `±iε`-regulated propagator (`feynmanTimeIntegral D (-sgn * eps)`
as `eps → 0⁺`, so `sgn = -1` is Feynman `+iε` and `sgn = +1` is anti-Feynman `-iε`), when
`ω = dispersionEnergy mR mI pvec > 0`, `sgn ∈ {-1, +1}`, and `φ ∈ C_c¹(ℝ)`. -/
lemma feynmanTimeIntegral_tendsto_signed (D : DiracMatrices) (mR mI : ℝ) (pvec : Fin 3 → ℝ)
    {φ : ℝ → ℂ} (hdiff : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hω : 0 < dispersionEnergy mR mI pvec) (sgn : ℝ) (hsgn : sgn ^ 2 = 1) (i j : Fin 4) :
    Tendsto (fun eps : ℝ => feynmanTimeIntegral D (-(sgn * eps)) mR mI pvec φ i j)
      (𝓝[>] 0) (𝓝 (diracPropagatorDistLimit D mR mI pvec φ sgn i j)) := by
  have hev : ∀ᶠ eps : ℝ in 𝓝[>] 0,
      feynmanTimeIntegral D (-(sgn * eps)) mR mI pvec φ i j =
        (1 / (2 * feynmanPole (dispersionEnergy mR mI pvec) sgn eps) *
            (feynmanPole (dispersionEnergy mR mI pvec) sgn eps * D.g 0 i j +
              rotNumSpatial D mR mI pvec i j)) *
          (∫ p0 : ℝ, φ p0 / ((p0 : ℂ) - ((feynmanPoleRe (dispersionEnergy mR mI pvec) eps : ℂ) +
            ((sgn * feynmanPoleIm (dispersionEnergy mR mI pvec) eps : ℝ) : ℂ) * Complex.I))) -
        (1 / (2 * feynmanPole (dispersionEnergy mR mI pvec) sgn eps) *
            ((-feynmanPole (dispersionEnergy mR mI pvec) sgn eps) * D.g 0 i j +
              rotNumSpatial D mR mI pvec i j)) *
          (∫ p0 : ℝ, φ p0 / ((p0 : ℂ) - (((-feynmanPoleRe (dispersionEnergy mR mI pvec) eps : ℝ) : ℂ) +
            (((-sgn) * feynmanPoleIm (dispersionEnergy mR mI pvec) eps : ℝ) : ℂ) * Complex.I))) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact feynmanTimeIntegral_split_eq D mR mI pvec hdiff hsupp hω sgn eps hsgn (Set.mem_Ioi.mp heps) i j
  refine (Tendsto.congr' (hev.mono fun _ h => h.symm)) ?_
  rw [← feynmanTimeIntegral_limit_alg D mR mI pvec φ sgn i j]
  have hc1 := feynmanCoeff_pos_tendsto hω sgn (D.g 0 i j) (rotNumSpatial D mR mI pvec i j)
  have hc2 := feynmanCoeff_neg_tendsto hω sgn (D.g 0 i j) (rotNumSpatial D mR mI pvec i j)
  have hsp1 := sokhotski_plemelj_tendsto hdiff hsupp hsgn (feynmanPoleRe_tendsto hω)
    (feynmanPoleIm_tendsto hω)
  have hsp2 := sokhotski_plemelj_tendsto hdiff hsupp (by rw [neg_sq]; exact hsgn : (-sgn) ^ 2 = 1)
    (show Tendsto (fun eps : ℝ => -feynmanPoleRe (dispersionEnergy mR mI pvec) eps)
      (𝓝[>] 0) (𝓝 (-(dispersionEnergy mR mI pvec))) from (feynmanPoleRe_tendsto hω).neg)
    (feynmanPoleIm_tendsto hω)
  exact (hc1.mul hsp1).sub (hc2.mul hsp2)

/-- **Deliverable 3 (Positive rotation `ϑ → 0⁺` = Feynman `+iε`):**
for `ω = √(‖p⃗‖² + m_R² + m_I²) > 0` and any `φ ∈ C_c¹(ℝ)`, the rotated-contour time-momentum
integral `rotatedTimeIntegral D v mR mI pvec φ` converges entrywise as `v → 0⁺` to the exact
same distributional limit as the Feynman `+iε` propagator `feynmanTimeIntegral D eps mR mI pvec φ`
as `eps → 0⁺`: `diracPropagatorDistLimit D mR mI pvec φ (-1)` (PV minus `iπ/(2ω)` on-shell delta). -/
theorem rotatedTimeIntegral_tendsto_eq_feynman (D : DiracMatrices) (mR mI : ℝ) (pvec : Fin 3 → ℝ)
    {φ : ℝ → ℂ} (hdiff : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hω : 0 < dispersionEnergy mR mI pvec) (i j : Fin 4) :
    Tendsto (fun v : ℝ => rotatedTimeIntegral D v mR mI pvec φ i j)
      (𝓝[>] 0) (𝓝 (diracPropagatorDistLimit D mR mI pvec φ (-1) i j)) ∧
    Tendsto (fun eps : ℝ => feynmanTimeIntegral D eps mR mI pvec φ i j)
      (𝓝[>] 0) (𝓝 (diracPropagatorDistLimit D mR mI pvec φ (-1) i j)) := by
  constructor
  · simpa using rotatedTimeIntegral_tendsto_signed D mR mI pvec hdiff hsupp hω 1 (by norm_num) i j
  · simpa using feynmanTimeIntegral_tendsto_signed D mR mI pvec hdiff hsupp hω (-1) (by norm_num) i j

/-- **Deliverable 3 (Opposite rotation `ϑ → 0⁻` = anti-Feynman `-iε`):**
For `ω = dispersionEnergy mR mI pvec > 0` and `φ ∈ C_c¹(ℝ)`, rotating in the opposite
direction (`v = -t` as `t → 0⁺`) gives the anti-Feynman (`-iε`) limit
`diracPropagatorDistLimit D mR mI pvec φ 1`. The on-shell delta coefficient is
`+iπ/(2ω)`, with the opposite sign from the Feynman `+iε` limit. -/
theorem rotatedTimeIntegral_tendsto_neg_eq_antifeynman (D : DiracMatrices) (mR mI : ℝ)
    (pvec : Fin 3 → ℝ) {φ : ℝ → ℂ} (hdiff : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hω : 0 < dispersionEnergy mR mI pvec) (i j : Fin 4) :
    Tendsto (fun t : ℝ => rotatedTimeIntegral D (-t) mR mI pvec φ i j)
      (𝓝[>] 0) (𝓝 (diracPropagatorDistLimit D mR mI pvec φ 1 i j)) ∧
    Tendsto (fun eps : ℝ => feynmanTimeIntegral D (-eps) mR mI pvec φ i j)
      (𝓝[>] 0) (𝓝 (diracPropagatorDistLimit D mR mI pvec φ 1 i j)) := by
  constructor
  · simpa using rotatedTimeIntegral_tendsto_signed D mR mI pvec hdiff hsupp hω (-1) (by norm_num) i j
  · simpa using feynmanTimeIntegral_tendsto_signed D mR mI pvec hdiff hsupp hω 1 (by norm_num) i j

/-! ### 3.3 Non-Integrability at `ω = 0` (`m = 0, p⃗ = 0`) and `CPlimits.tex` L2458 Numerator Typo -/

/-- **Failure of Lebesgue integrability at `ω = 0` (`m_R = m_I = 0, p⃗ = 0`):**
for every `ϑ ∈ ℝ`, `rotInv D v 0 0 (fourMom p0 0) = (e^{-iϑ} / p₀) • D.g 0` for `p₀ ≠ 0`,
so for every test function `φ` continuous at `0` with `φ 0 ≠ 0`, there is a matrix entry `(i, j)`
for which `p₀ ↦ φ(p₀) rotInv D v 0 0 (fourMom p0 0) i j` is NOT Lebesgue integrable on `ℝ`. -/
theorem rotatedTimeIntegral_not_integrable_at_omega_zero (D : DiracMatrices) (v : ℝ)
    {φ : ℝ → ℂ} (hcont : ContinuousAt φ 0) (hφ0 : φ 0 ≠ 0) :
    ∃ i j : Fin 4, ¬ Integrable (fun p0 : ℝ =>
      φ p0 * rotInv D v 0 0 (fourMom p0 0) i j) := by
  have hg0_ne : D.g 0 ≠ 0 := by
    intro h0
    have h1 := D.g0_sq
    rw [h0, Matrix.zero_mul] at h1
    have htr := congrArg Matrix.trace h1
    rw [Matrix.trace_zero, Matrix.trace_one, Fintype.card_fin] at htr
    norm_num at htr
  have hex : ∃ i j : Fin 4, D.g 0 i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg0_ne (Matrix.ext fun i j => hall i j)
  rcases hex with ⟨i, j, hij⟩
  refine ⟨i, j, fun hint => ?_⟩
  have hc_pos : 0 < ‖φ 0‖ / 2 := half_pos (norm_pos_iff.mpr hφ0)
  have hnear : ∀ᶠ p0 : ℝ in 𝓝 0, ‖φ 0‖ / 2 ≤ ‖φ p0‖ := by
    have hball : Metric.ball (φ 0) (‖φ 0‖ / 2) ∈ 𝓝 (φ 0) := Metric.ball_mem_nhds _ hc_pos
    filter_upwards [hcont.preimage_mem_nhds hball] with p0 hp0
    have hd : ‖φ p0 - φ 0‖ < ‖φ 0‖ / 2 := by simpa [dist_eq_norm] using hp0
    have htri := norm_sub_norm_le (φ 0) (φ p0)
    rw [norm_sub_rev] at htri
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnear
  set η : ℝ := δ / 2
  have hη_pos : 0 < η := half_pos hδ_pos
  have hinv_int : IntegrableOn (fun p0 : ℝ => p0⁻¹) (Set.Ioc 0 η) := by
    have hconst_pos : 0 < (‖φ 0‖ / 2) * ‖D.g 0 i j‖ :=
      mul_pos hc_pos (norm_pos_iff.mpr hij)
    have hdom := (hint.norm.integrableOn (s := Set.Ioc 0 η)).const_mul (((‖φ 0‖ / 2) * ‖D.g 0 i j‖)⁻¹)
    refine hdom.mono' ((continuousOn_inv₀.mono fun p0 (h : p0 ∈ Set.Ioc 0 η) => h.1.ne').aestronglyMeasurable measurableSet_Ioc) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun p0 hp0 => ?_
    have hp0_pos : 0 < p0 := hp0.1
    have hnear_p0 : ‖φ 0‖ / 2 ≤ ‖φ p0‖ := hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hp0_pos]
      have hle : p0 ≤ δ / 2 := hp0.2
      linarith)
    have hrot : rotInv D v 0 0 (fourMom p0 0) i j =
        (Complex.exp (-(v : ℂ) * Complex.I) * ((p0 : ℂ)⁻¹)) * D.g 0 i j := by
      have hq : rotQuad v 0 0 (fourMom p0 0) =
          Complex.exp (2 * (v : ℂ) * Complex.I) * (p0 : ℂ) ^ 2 := by
        unfold rotQuad spatialNormSq fourMom
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
        norm_num
      have hnum : rotNum D v 0 0 (fourMom p0 0) i j =
          (Complex.exp ((v : ℂ) * Complex.I) * (p0 : ℂ)) * D.g 0 i j := by
        unfold rotNum rotB rotSlash fourMom
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply,
          Complex.ofReal_zero, mul_zero, zero_smul, add_zero, sub_zero, zero_add,
          Matrix.smul_apply, smul_eq_mul]
      unfold rotInv
      simp only [Matrix.smul_apply, smul_eq_mul, hq, hnum]
      have hp0C : (p0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0_pos.ne'
      have hexp2 : Complex.exp (2 * (v : ℂ) * Complex.I) =
          Complex.exp ((v : ℂ) * Complex.I) * Complex.exp ((v : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he_inv : (Complex.exp ((v : ℂ) * Complex.I))⁻¹ = Complex.exp (-(v : ℂ) * Complex.I) := by
        rw [← Complex.exp_neg]; congr 1; ring
      have he_mul : Complex.exp (-(v : ℂ) * Complex.I) * Complex.exp ((v : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      rw [hexp2, mul_inv, mul_inv, he_inv]
      calc Complex.exp (-(v : ℂ) * Complex.I) * Complex.exp (-(v : ℂ) * Complex.I) *
              ((p0 : ℂ) ^ 2)⁻¹ * (Complex.exp ((v : ℂ) * Complex.I) * (p0 : ℂ) * D.g 0 i j)
          = (Complex.exp (-(v : ℂ) * Complex.I) *
              (Complex.exp (-(v : ℂ) * Complex.I) * Complex.exp ((v : ℂ) * Complex.I))) *
              (((p0 : ℂ) ^ 2)⁻¹ * (p0 : ℂ)) * D.g 0 i j := by ring
        _ = Complex.exp (-(v : ℂ) * Complex.I) * (p0 : ℂ)⁻¹ * D.g 0 i j := by
              rw [he_mul, mul_one]; field_simp [hp0C]
    have hnorm_rot : ‖rotInv D v 0 0 (fourMom p0 0) i j‖ = p0⁻¹ * ‖D.g 0 i j‖ := by
      rw [hrot, norm_mul, norm_mul, show -(v : ℂ) * Complex.I = ((-v : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hp0_pos.le]
    have hnorm_prod : ((‖φ 0‖ / 2) * ‖D.g 0 i j‖) * p0⁻¹ ≤
        ‖φ p0 * rotInv D v 0 0 (fourMom p0 0) i j‖ := by
      rw [norm_mul, hnorm_rot]
      have h1 : (‖φ 0‖ / 2) * (p0⁻¹ * ‖D.g 0 i j‖) ≤ ‖φ p0‖ * (p0⁻¹ * ‖D.g 0 i j‖) :=
        mul_le_mul_of_nonneg_right hnear_p0 (by positivity)
      linarith
    have hnorm_inv : ‖p0⁻¹‖ = p0⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hp0_pos.le)
    rw [hnorm_inv]
    calc p0⁻¹ = ((‖φ 0‖ / 2) * ‖D.g 0 i j‖)⁻¹ * (((‖φ 0‖ / 2) * ‖D.g 0 i j‖) * p0⁻¹) := by
            field_simp [hconst_pos.ne']
      _ ≤ ((‖φ 0‖ / 2) * ‖D.g 0 i j‖)⁻¹ * ‖φ p0 * rotInv D v 0 0 (fourMom p0 0) i j‖ :=
            mul_le_mul_of_nonneg_left hnorm_prod (inv_nonneg.mpr hconst_pos.le)
  have hint_iv : IntervalIntegrable (fun p0 : ℝ => p0⁻¹) volume 0 η :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hη_pos.le).mpr hinv_int
  have hiff := intervalIntegrable_inv_iff.mp hint_iv
  rcases hiff with heq | h0
  · exact hη_pos.ne heq
  · exact h0 (Set.left_mem_uIcc)

/-- **Audit of `CPlimits.tex` L2458 missing-`α` numerator typo (`Ai:2020ptm#EQ-36`):**
`CPlimits.tex` L2458 omits `α` in `(\slashed{p} + m e^{-i \gamma^5})`. At `m_R = 1, m_I = 0`
(`m = 1, α = 0`), the true numerator is `rotNum D 0 1 0 p = \slashed{p} + I_4`, whereas
substituting `e^{-i \gamma^5} = \cos 1 · I_4 - i \sin 1 · \gamma^5` fails the rationalization
identity `L_0(p) · N_printed(p) = Q_0(p) I_4` at `p = 0`. -/
theorem printed_numerator_missing_alpha_fails (D : DiracMatrices) :
    let Nprinted := rotSlash D 0 0 +
      ((Real.cos 1 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - (Complex.I * (Real.sin 1 : ℂ)) • D.g5)
    rotSymbol D 0 1 0 0 * Nprinted ≠ rotQuad 0 1 0 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro Nprinted heq
  have hsym : rotSymbol D 0 1 0 0 = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    unfold rotSymbol rotB rotSlash
    simp
  have hslash0 : rotSlash D 0 0 = 0 := by unfold rotSlash; simp
  have hquad : rotQuad 0 1 0 0 = -1 := by unfold rotQuad spatialNormSq; simp
  rw [hsym, hquad] at heq
  dsimp only [Nprinted] at heq
  rw [hslash0, zero_add, neg_mul, Matrix.one_mul, neg_one_smul, neg_inj] at heq
  have hmul := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => (D.g5 * M).trace) heq
  rw [mul_sub, mul_smul_comm, mul_smul_comm, Matrix.mul_one, D.g5_sq,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, D.trace_g5, Matrix.trace_one,
    Fintype.card_fin] at hmul
  simp only [smul_eq_mul, mul_zero, zero_sub, neg_eq_zero, Nat.cast_ofNat] at hmul
  have hsin0 : (Real.sin 1 : ℂ) = 0 := by
    have h1 : Complex.I * (Real.sin 1 : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_right (by norm_num)
    exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  have hsin_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  exact hsin_pos.ne' (Complex.ofReal_eq_zero.mp hsin0)

/-! ## Section 4: Dirac-Adjoint Pseudo-Hermiticity & Zero-Norm Classification (`Ai:2020ptm#EQ-36`) -/

/-- Indefinite Dirac-adjoint sesquilinear pairing `⟨u, v⟩_D = u† γ⁰ v = \bar u v`. -/
def diracInner (D : DiracMatrices) (u v : Fin 4 → ℂ) : ℂ :=
  dotProduct (star u) (D.g 0 *ᵥ v)

/-- Dirac-adjoint self-norm `\bar u u = u† γ⁰ u`. -/
def diracNorm (D : DiracMatrices) (u : Fin 4 → ℂ) : ℂ :=
  diracInner D u u

/-- Positive-definite Euclidean squared norm `‖u‖₂² = ∑ i, ‖u i‖²` of a 4-spinor. -/
def spinorNormSq (u : Fin 4 → ℂ) : ℝ :=
  ∑ i : Fin 4, ‖u i‖ ^ 2

lemma spinorNormSq_pos_of_ne_zero {u : Fin 4 → ℂ} (hu : u ≠ 0) : 0 < spinorNormSq u := by
  have hex : ∃ i : Fin 4, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  rcases hex with ⟨i, hi⟩
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
    (Finset.single_le_sum (f := fun j : Fin 4 => ‖u j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

lemma dotProduct_star_self_eq_spinorNormSq (u : Fin 4 → ℂ) :
    dotProduct (star u) u = (spinorNormSq u : ℂ) := by
  unfold dotProduct spinorNormSq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

lemma diracInner_conj (D : DiracMatrices) (u v : Fin 4 → ℂ) :
    star (diracInner D u v) = diracInner D v u := by
  unfold diracInner
  rw [star_dotProduct, star_star, Matrix.star_mulVec, D.g0_herm, Matrix.dotProduct_mulVec]

lemma diracNorm_real (D : DiracMatrices) (u : Fin 4 → ℂ) :
    star (diracNorm D u) = diracNorm D u ∧ (diracNorm D u).im = 0 := by
  have h := diracInner_conj D u u
  exact ⟨h, Complex.conj_eq_iff_im.mp h⟩

/-- **Exact Dirac-adjoint pseudo-Hermiticity defect for arbitrary angle `ϑ`:**
`γ⁰ L_ϑ(p) - L_ϑ(p)† γ⁰ = 2 i sin(ϑ) p₀ I_4`. -/
theorem dirac_pseudoHermitian_defect (D : DiracMatrices) (v mR mI : ℝ) (p : Fin 4 → ℝ) :
    D.g 0 * rotSymbol D v mR mI p - (rotSymbol D v mR mI p)ᴴ * D.g 0 =
      (2 * Complex.I * (Real.sin v : ℂ) * (p 0 : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hg0j (j : Fin 4) (hj : j ≠ 0) : (D.g j)ᴴ * D.g 0 = D.g 0 * D.g j := by
    rw [D.gi_antiherm j hj, neg_mul]
    have ha := D.g_anticomm_of_ne hj
    calc -(D.g j * D.g 0) = -(D.g j * D.g 0) + (D.g j * D.g 0 + D.g 0 * D.g j) := by
            rw [ha, add_zero]
      _ = D.g 0 * D.g j := by abel
  have hg50 : D.g5ᴴ * D.g 0 = -(D.g 0 * D.g5) := by
    rw [D.g5_herm]
    exact eq_neg_of_add_eq_zero_left (D.g5_anticomm 0)
  have hexp_diff : Complex.exp ((v : ℂ) * Complex.I) - star (Complex.exp ((v : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin v : ℂ) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.exp_ofReal_mul_I, show (v : ℂ) * -Complex.I = ((-v : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  unfold rotSymbol rotB rotSlash
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, D.g0_herm, Complex.star_def,
    Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul, mul_add, mul_sub, add_mul, sub_mul,
    mul_neg, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul, D.g0_sq,
    hg0j 1 (by decide), hg0j 2 (by decide), hg0j 3 (by decide), hg50, smul_neg, neg_smul, neg_neg]
  -- Everything cancels except the `p 0 • 1` term!
  have h0 : (Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
      ((starRingEnd ℂ (Complex.exp ((v : ℂ) * Complex.I)) * (p 0 : ℂ)) • 1) =
      (2 * Complex.I * (Real.sin v : ℂ) * (p 0 : ℂ)) • 1 := by
    rw [← sub_smul]
    congr 1
    calc Complex.exp ((v : ℂ) * Complex.I) * (p 0 : ℂ) -
          starRingEnd ℂ (Complex.exp ((v : ℂ) * Complex.I)) * (p 0 : ℂ)
        = (Complex.exp ((v : ℂ) * Complex.I) - star (Complex.exp ((v : ℂ) * Complex.I))) * (p 0 : ℂ) := by
            rw [Complex.star_def]; ring
      _ = 2 * Complex.I * (Real.sin v : ℂ) * (p 0 : ℂ) := by rw [hexp_diff]
  rw [← h0]
  abel

/-- **Exact `γ⁰`-pseudo-Hermiticity at `ϑ = 0` (`Minkowski`):**
`γ⁰ L_0(p) = L_0(p)† γ⁰`, so `⟨u, L_0(p) w⟩_D = ⟨L_0(p) u, w⟩_D` for all `u, w, p, m_R, m_I`. -/
theorem dirac_pseudoHermitian_zero (D : DiracMatrices) (mR mI : ℝ) (p : Fin 4 → ℝ) :
    D.g 0 * rotSymbol D 0 mR mI p = (rotSymbol D 0 mR mI p)ᴴ * D.g 0 ∧
    ∀ u w : Fin 4 → ℂ,
      diracInner D u (rotSymbol D 0 mR mI p *ᵥ w) =
        diracInner D (rotSymbol D 0 mR mI p *ᵥ u) w := by
  have hmat : D.g 0 * rotSymbol D 0 mR mI p = (rotSymbol D 0 mR mI p)ᴴ * D.g 0 := by
    have h := dirac_pseudoHermitian_defect D 0 mR mI p
    simp only [Real.sin_zero, Complex.ofReal_zero, mul_zero, zero_mul, zero_smul] at h
    exact sub_eq_zero.mp h
  refine ⟨hmat, fun u w => ?_⟩
  unfold diracInner
  rw [Matrix.mulVec_mulVec, hmat, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

/-- **Breakdown of `γ⁰`-pseudo-Hermiticity for `ϑ ∈ (0, π / 2]`:**
`L_ϑ(p)` is `γ⁰`-self-adjoint iff `p₀ = 0`; whenever `p₀ ≠ 0`, EVERY nonzero eigenvector `u` of
`L_ϑ(p)` satisfies `(ξ - ξ*) \bar u u = 2 i sin(ϑ) p₀ ‖u‖₂² ≠ 0`, hence `\bar u u ≠ 0` and
`Im(ξ) ≠ 0`. -/
theorem rotSymbol_dirac_hermitian_iff_of_pos_angle (D : DiracMatrices) {v : ℝ}
    (hv0 : 0 < v) (hv1 : v ≤ Real.pi / 2) (mR mI : ℝ) (p : Fin 4 → ℝ) :
    (D.g 0 * rotSymbol D v mR mI p = (rotSymbol D v mR mI p)ᴴ * D.g 0 ↔ p 0 = 0) ∧
    (p 0 ≠ 0 → ∀ (u : Fin 4 → ℂ) (ξ : ℂ), u ≠ 0 → rotSymbol D v mR mI p *ᵥ u = ξ • u →
      (ξ - star ξ) * diracNorm D u =
        (2 * Complex.I * (Real.sin v : ℂ) * (p 0 : ℂ)) * (spinorNormSq u : ℂ) ∧
      diracNorm D u ≠ 0 ∧ ξ.im ≠ 0) := by
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 (by linarith [Real.pi_pos])
  constructor
  · constructor
    · intro h
      have hd := dirac_pseudoHermitian_defect D v mR mI p
      rw [h, sub_self] at hd
      have htr := congrArg Matrix.trace hd.symm
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.trace_zero, smul_eq_mul] at htr
      have hsc : 2 * Complex.I * (Real.sin v : ℂ) * (p 0 : ℂ) = 0 :=
        (mul_eq_zero.mp htr).resolve_right (by norm_num)
      have h1 : (p 0 : ℂ) = 0 := (mul_eq_zero.mp hsc).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hsin.ne'))
      exact Complex.ofReal_eq_zero.mp h1
    · intro hp0
      have hd := dirac_pseudoHermitian_defect D v mR mI p
      rw [hp0, Complex.ofReal_zero, mul_zero, zero_smul] at hd
      exact sub_eq_zero.mp hd
  · intro hp0 u ξ hu heig
    have hid : (ξ - star ξ) * diracNorm D u =
        (2 * Complex.I * (Real.sin v : ℂ) * (p 0 : ℂ)) * (spinorNormSq u : ℂ) := by
      have h1 : dotProduct (star u) ((D.g 0 * rotSymbol D v mR mI p) *ᵥ u) = ξ * diracNorm D u := by
        rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        rfl
      have h2 : dotProduct (star u) (((rotSymbol D v mR mI p)ᴴ * D.g 0) *ᵥ u) =
          star ξ * diracNorm D u := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, heig,
          star_smul, smul_dotProduct, smul_eq_mul]
        rfl
      have h3 : dotProduct (star u) ((D.g 0 * rotSymbol D v mR mI p -
          (rotSymbol D v mR mI p)ᴴ * D.g 0) *ᵥ u) =
          (2 * Complex.I * (Real.sin v : ℂ) * (p 0 : ℂ)) * (spinorNormSq u : ℂ) := by
        rw [dirac_pseudoHermitian_defect, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_smul, smul_eq_mul, dotProduct_star_self_eq_spinorNormSq]
      rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2] at h3
      linear_combination h3
    have hrhs_ne : (2 * Complex.I * (Real.sin v : ℂ) * (p 0 : ℂ)) * (spinorNormSq u : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hsin.ne')) (Complex.ofReal_ne_zero.mpr hp0))
        (Complex.ofReal_ne_zero.mpr (spinorNormSq_pos_of_ne_zero hu).ne')
    have hprod_ne : (ξ - star ξ) * diracNorm D u ≠ 0 := by rw [hid]; exact hrhs_ne
    refine ⟨hid, right_ne_zero_of_mul hprod_ne, ?_⟩
    intro him0
    apply left_ne_zero_of_mul hprod_ne
    rw [Complex.star_def, Complex.conj_eq_iff_im.mpr him0, sub_self]

/-- Key Hermitian-part identity for `B_0(p)`: `B_0(p) + B_0(p)† = 2 p₀ γ⁰`. -/
lemma rotB_zero_add_conjTranspose (D : DiracMatrices) (mI : ℝ) (p : Fin 4 → ℝ) :
    rotB D 0 mI p + (rotB D 0 mI p)ᴴ = (2 * (p 0 : ℂ)) • D.g 0 := by
  unfold rotB rotSlash
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    D.g0_herm, D.gi_antiherm 1 (by decide), D.gi_antiherm 2 (by decide),
    D.gi_antiherm 3 (by decide), D.g5_herm]
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, neg_mul,
    smul_neg, neg_smul, sub_eq_add_neg, neg_add, neg_neg]
  rw [two_mul, add_smul]
  abel

/-- **Exact `ϑ = 0` eigenvector Dirac-norm identities:**
for any eigenvector `L_0(p) u = ξ u`:
1. `(ξ - ξ*) \bar u u = 0` (from `γ⁰`-pseudo-Hermiticity);
2. `p₀ \bar u u = Re(ξ + m_R) ‖u‖₂²` (from `B_0(p) + B_0(p)† = 2 p₀ γ⁰`). -/
theorem diracNorm_eigenvector_identities (D : DiracMatrices) (mR mI : ℝ) (p : Fin 4 → ℝ)
    (u : Fin 4 → ℂ) (ξ : ℂ) (heig : rotSymbol D 0 mR mI p *ᵥ u = ξ • u) :
    (ξ - star ξ) * diracNorm D u = 0 ∧
    (p 0 : ℂ) * diracNorm D u = (((ξ + (mR : ℂ)).re : ℝ) : ℂ) * (spinorNormSq u : ℂ) := by
  have h1 : (ξ - star ξ) * diracNorm D u = 0 := by
    have hp := (dirac_pseudoHermitian_zero D mR mI p).2 u u
    rw [heig] at hp
    unfold diracInner at hp
    rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul] at hp
    rw [sub_mul]
    exact sub_eq_zero.mpr hp
  have hBeig : rotB D 0 mI p *ᵥ u = (ξ + (mR : ℂ)) • u := by
    have h : rotB D 0 mI p = rotSymbol D 0 mR mI p + (mR : ℂ) • 1 := by
      unfold rotSymbol; rw [neg_smul]; abel
    rw [h, Matrix.add_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul]
  have h2 : (2 * (p 0 : ℂ)) * diracNorm D u =
      ((ξ + (mR : ℂ)) + star (ξ + (mR : ℂ))) * (spinorNormSq u : ℂ) := by
    have hL : dotProduct (star u) ((rotB D 0 mI p + (rotB D 0 mI p)ᴴ) *ᵥ u) =
        (2 * (p 0 : ℂ)) * diracNorm D u := by
      rw [rotB_zero_add_conjTranspose, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rfl
    have hR : dotProduct (star u) ((rotB D 0 mI p + (rotB D 0 mI p)ᴴ) *ᵥ u) =
        ((ξ + (mR : ℂ)) + star (ξ + (mR : ℂ))) * (spinorNormSq u : ℂ) := by
      rw [Matrix.add_mulVec, dotProduct_add, hBeig, dotProduct_smul, smul_eq_mul,
        Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, hBeig, star_smul, smul_dotProduct,
        smul_eq_mul, dotProduct_star_self_eq_spinorNormSq]
      ring
    exact hL.symm.trans hR
  have hre : (ξ + (mR : ℂ)) + star (ξ + (mR : ℂ)) = 2 * (((ξ + (mR : ℂ)).re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
    push_cast; ring
  rw [hre] at h2
  have h2' : (2 : ℂ) * ((p 0 : ℂ) * diracNorm D u) =
      (2 : ℂ) * ((((ξ + (mR : ℂ)).re : ℝ) : ℂ) * (spinorNormSq u : ℂ)) := by
    linear_combination h2
  exact ⟨h1, mul_left_cancel₀ two_ne_zero h2'⟩

/-- **Regime 1 (`p₀² - ‖p⃗‖² < m_I²`):** complex conjugate eigenvalues `Im(ξ) ≠ 0`, so
EVERY eigenvector of `L_0(p)` has strictly ZERO Dirac norm `\bar u u = 0`. -/
theorem diracNorm_zero_of_submass (D : DiracMatrices) (mR mI : ℝ) (p : Fin 4 → ℝ)
    (hlt : p 0 ^ 2 - spatialNormSq p < mI ^ 2)
    (u : Fin 4 → ℂ) (ξ : ℂ) (hu : u ≠ 0) (heig : rotSymbol D 0 mR mI p *ᵥ u = ξ • u) :
    diracNorm D u = 0 := by
  have hBeig : rotB D 0 mI p *ᵥ u = (ξ + (mR : ℂ)) • u := by
    have h : rotB D 0 mI p = rotSymbol D 0 mR mI p + (mR : ℂ) • 1 := by
      unfold rotSymbol; rw [neg_smul]; abel
    rw [h, Matrix.add_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul]
  have hsq : ((ξ + (mR : ℂ)) ^ 2) • u = rotDisc 0 mI p • u := by
    have h := congrArg (fun v => rotB D 0 mI p *ᵥ v) hBeig
    rw [Matrix.mulVec_mulVec, rotB_sq, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul, hBeig, smul_smul, ← sq] at h
    exact h.symm
  have hξsq : (ξ + (mR : ℂ)) ^ 2 = ((p 0 ^ 2 - spatialNormSq p - mI ^ 2 : ℝ) : ℂ) := by
    have hsc : (ξ + (mR : ℂ)) ^ 2 = rotDisc 0 mI p := by
      have hex : ∃ i : Fin 4, u i ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      rcases hex with ⟨i, hi⟩
      have hci := congrFun hsq i
      simp only [Pi.smul_apply, smul_eq_mul] at hci
      exact mul_right_cancel₀ hi hci
    rw [hsc]
    unfold rotDisc
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    push_cast; ring
  have him_ne : ξ.im ≠ 0 := by
    intro him0
    have hre := congrArg Complex.re hξsq
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero, him0, mul_zero, sub_zero] at hre
    nlinarith [sq_nonneg (ξ.re + mR)]
  have hstar_ne : ξ - star ξ ≠ 0 := by
    intro h0
    have := sub_eq_zero.mp h0
    rw [Complex.star_def] at this
    exact him_ne (Complex.conj_eq_iff_im.mp this.symm)
  exact (mul_eq_zero.mp (diracNorm_eigenvector_identities D mR mI p u ξ heig).1).resolve_left hstar_ne

/-- **Regime 2 (`p₀² - ‖p⃗‖² > m_I²` — refuting blanket `\bar f_i f_i = 0` in `CPlimits.tex` L2468):**
every nonzero eigenvector `u` has strictly nonzero Dirac norm with
`Re(\bar u u) = ± (√(p² - m_I²) / p₀) ‖u‖₂²` (and `Im(\bar u u) = 0` by `diracNorm_real`);
moreover nonzero eigenvectors genuinely exist (explicit witness at `p = (1, 0, 0, 0), m_I = 0`). -/
theorem diracNorm_ne_zero_of_above_mI (D : DiracMatrices) (mR mI : ℝ) (p : Fin 4 → ℝ)
    (hgt : mI ^ 2 < p 0 ^ 2 - spatialNormSq p) :
    (∀ (u : Fin 4 → ℂ) (ξ : ℂ), u ≠ 0 → rotSymbol D 0 mR mI p *ᵥ u = ξ • u →
      diracNorm D u ≠ 0 ∧
      ((diracNorm D u).re = Real.sqrt (p 0 ^ 2 - spatialNormSq p - mI ^ 2) / p 0 * spinorNormSq u ∨
       (diracNorm D u).re = -(Real.sqrt (p 0 ^ 2 - spatialNormSq p - mI ^ 2) / p 0) * spinorNormSq u)) ∧
    (∃ u : Fin 4 → ℂ, u ≠ 0 ∧
      rotSymbol D 0 mR 0 ![1, 0, 0, 0] *ᵥ u = (-(mR : ℂ) + 1) • u ∧
      diracNorm D u = (spinorNormSq u : ℂ) ∧ diracNorm D u ≠ 0) := by
  have hp0_ne : p 0 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hgt
    have hsp : 0 ≤ spatialNormSq p := by unfold spatialNormSq; positivity
    nlinarith [sq_nonneg mI]
  constructor
  · intro u ξ hu heig
    have hBeig : rotB D 0 mI p *ᵥ u = (ξ + (mR : ℂ)) • u := by
      have h : rotB D 0 mI p = rotSymbol D 0 mR mI p + (mR : ℂ) • 1 := by
        unfold rotSymbol; rw [neg_smul]; abel
      rw [h, Matrix.add_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul]
    have hξsq : (ξ + (mR : ℂ)) ^ 2 = ((p 0 ^ 2 - spatialNormSq p - mI ^ 2 : ℝ) : ℂ) := by
      have h := congrArg (fun v => rotB D 0 mI p *ᵥ v) hBeig
      rw [Matrix.mulVec_mulVec, rotB_sq, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul, hBeig, smul_smul, ← sq] at h
      have hex : ∃ i : Fin 4, u i ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      rcases hex with ⟨i, hi⟩
      have hci := congrFun h.symm i
      simp only [Pi.smul_apply, smul_eq_mul] at hci
      rw [mul_right_cancel₀ hi hci]
      unfold rotDisc
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      push_cast; ring
    have hre_sq : (ξ + (mR : ℂ)).re ^ 2 = p 0 ^ 2 - spatialNormSq p - mI ^ 2 := by
      have him := congrArg Complex.im hξsq
      simp only [sq, Complex.mul_im, Complex.ofReal_im] at him
      have hre := congrArg Complex.re hξsq
      simp only [sq, Complex.mul_re, Complex.ofReal_re] at hre
      have him0 : (ξ + (mR : ℂ)).im = 0 := by
        by_contra hne
        have hre0 : (ξ + (mR : ℂ)).re = 0 := by
          have hmul0 : (2 * (ξ + (mR : ℂ)).re) * (ξ + (mR : ℂ)).im = 0 := by linarith
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hne)).resolve_left two_ne_zero
        rw [hre0, mul_zero, zero_sub] at hre
        nlinarith [sq_nonneg (ξ + (mR : ℂ)).im]
      rw [him0, mul_zero, sub_zero] at hre
      linarith
    set s : ℝ := Real.sqrt (p 0 ^ 2 - spatialNormSq p - mI ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hpm : (ξ + (mR : ℂ)).re = s ∨ (ξ + (mR : ℂ)).re = -s := by
      have hsq : (ξ + (mR : ℂ)).re ^ 2 = s ^ 2 := by rw [hre_sq, Real.sq_sqrt (by linarith)]
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hid := (diracNorm_eigenvector_identities D mR mI p u ξ heig).2
    have hre_id := congrArg Complex.re hid
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre_id
    have hre_ne : (ξ + (mR : ℂ)).re ≠ 0 := by
      rcases hpm with h | h <;> rw [h] <;> linarith
    have hd_ne : diracNorm D u ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hid
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hre_ne)
        (Complex.ofReal_ne_zero.mpr (spinorNormSq_pos_of_ne_zero hu).ne') hid.symm
    refine ⟨hd_ne, ?_⟩
    rcases hpm with h | h
    · left; rw [h] at hre_id; field_simp [hp0_ne]; linarith
    · right; rw [h] at hre_id; field_simp [hp0_ne]; linarith
  · obtain ⟨u, hu_ne, hu_eig⟩ := D.exists_g0_pos_eigenvector
    have hu_vec_ne : u.ofLp ≠ 0 := fun h0 => hu_ne (WithLp.ofLp_injective 2 h0)
    refine ⟨u.ofLp, hu_vec_ne, ?_, ?_, ?_⟩
    · unfold rotSymbol rotB rotSlash
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_one, zero_smul, add_zero, sub_zero,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, one_smul, hu_eig]
      rw [add_smul, one_smul]
    · unfold diracNorm diracInner
      rw [hu_eig, dotProduct_star_self_eq_spinorNormSq]
    · unfold diracNorm diracInner
      rw [hu_eig, dotProduct_star_self_eq_spinorNormSq]
      exact Complex.ofReal_ne_zero.mpr (spinorNormSq_pos_of_ne_zero hu_vec_ne).ne'

lemma diracInner_rotB_zero_cross (D : DiracMatrices) (mI : ℝ) (p : Fin 4 → ℝ)
    (hBsq : rotB D 0 mI p * rotB D 0 mI p = 0) (hp0 : p 0 ≠ 0) (w : Fin 4 → ℂ)
    (hv0_ne : rotB D 0 mI p *ᵥ w ≠ 0) :
    let v0 := rotB D 0 mI p *ᵥ w
    (2 * (p 0 : ℂ)) * diracInner D w v0 = (spinorNormSq v0 : ℂ) ∧
    diracInner D w v0 ≠ 0 ∧
    star (diracInner D w v0) = diracInner D w v0 := by
  intro v0
  have hcross_eq : (2 * (p 0 : ℂ)) * diracInner D w v0 = (spinorNormSq v0 : ℂ) := by
    have hBh : (rotB D 0 mI p)ᴴ = (2 * (p 0 : ℂ)) • D.g 0 - rotB D 0 mI p :=
      eq_sub_of_add_eq' (rotB_zero_add_conjTranspose D mI p)
    have h1 : (spinorNormSq v0 : ℂ) = dotProduct (star w) (((rotB D 0 mI p)ᴴ * rotB D 0 mI p) *ᵥ w) := by
      rw [← dotProduct_star_self_eq_spinorNormSq]
      dsimp only [v0]
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    rw [hBh, sub_mul, Matrix.sub_mulVec, smul_mul_assoc, Matrix.smul_mulVec, hBsq,
      Matrix.zero_mulVec, sub_zero, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec] at h1
    exact h1.symm
  have hcross_ne : diracInner D w v0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcross_eq
    exact (spinorNormSq_pos_of_ne_zero hv0_ne).ne' (Complex.ofReal_eq_zero.mp hcross_eq.symm)
  have hcross_real : star (diracInner D w v0) = diracInner D w v0 := by
    have hconj := congrArg star hcross_eq
    simp only [star_mul, Complex.star_def, map_ofNat, Complex.conj_ofReal] at hconj
    have hconj' : (starRingEnd ℂ (diracInner D w v0)) * (2 * (p 0 : ℂ)) = (spinorNormSq v0 : ℂ) := by
      rw [mul_comm (2 : ℂ) (p 0 : ℂ)]; exact hconj
    have hcomm : diracInner D w v0 * (2 * (p 0 : ℂ)) = (spinorNormSq v0 : ℂ) := by
      rw [mul_comm]; exact hcross_eq
    have h2 : (starRingEnd ℂ (diracInner D w v0)) * (2 * (p 0 : ℂ)) =
        diracInner D w v0 * (2 * (p 0 : ℂ)) := hconj'.trans hcomm.symm
    rw [Complex.star_def]
    exact mul_right_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hp0)) h2
  exact ⟨hcross_eq, hcross_ne, hcross_real⟩

/-- **Regime 3 (`p₀² - ‖p⃗‖² = m_I²`, `p ≠ 0` — defective Jordan surface):**
1. Every true eigenvector `u` satisfies `diracNorm D u = 0`;
2. There exists a generalized eigenvector `w` (`B_0 w ≠ 0`, `B_0² w = 0`) with nonzero
   cross-pairing `diracInner D w (B_0 w) ≠ 0` (evaluated in `diracInner_rotB_zero_cross`),
   such that shifting `w ↦ w + c • (B_0 w)` preserves `B_0 (w + c B_0 w) = B_0 w` while
   achieving EVERY real Dirac self-norm `r : ℝ`. -/
theorem diracNorm_jordan_regime (D : DiracMatrices) (mR mI : ℝ) (p : Fin 4 → ℝ)
    (hcone : p 0 ^ 2 - spatialNormSq p = mI ^ 2) (hp : p ≠ 0) :
    (∀ (u : Fin 4 → ℂ) (ξ : ℂ), u ≠ 0 → rotSymbol D 0 mR mI p *ᵥ u = ξ • u →
      diracNorm D u = 0) ∧
    (∃ w : Fin 4 → ℂ, rotB D 0 mI p *ᵥ w ≠ 0 ∧
      rotB D 0 mI p *ᵥ (rotB D 0 mI p *ᵥ w) = 0 ∧
      diracInner D w (rotB D 0 mI p *ᵥ w) ≠ 0 ∧
      ∀ r : ℝ, ∃ c : ℂ,
        let w' := w + c • (rotB D 0 mI p *ᵥ w)
        rotB D 0 mI p *ᵥ w' = rotB D 0 mI p *ᵥ w ∧
        diracNorm D w' = (r : ℂ)) := by
  have hp0_ne : p 0 ≠ 0 := by
    intro h0
    apply hp
    have hsp0 : spatialNormSq p = 0 := by
      have hsp_nn : 0 ≤ spatialNormSq p := by unfold spatialNormSq; positivity
      rw [h0, zero_pow two_ne_zero] at hcone
      nlinarith [sq_nonneg mI]
    unfold spatialNormSq at hsp0
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have hp2 : p 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have hp3 : p 3 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    funext μ
    fin_cases μ
    · exact h0
    · exact hp1
    · exact hp2
    · exact hp3
  have hBne_sq := rotSymbol_zero_not_diagonalizable D mR mI p hcone hp
  have hBne : rotB D 0 mI p ≠ 0 := hBne_sq.1
  have hBsq : rotB D 0 mI p * rotB D 0 mI p = 0 := hBne_sq.2.1
  have htrue : ∀ (u : Fin 4 → ℂ) (ξ : ℂ), u ≠ 0 → rotSymbol D 0 mR mI p *ᵥ u = ξ • u →
      diracNorm D u = 0 := by
    intro u ξ hu heig
    have hBeig : rotB D 0 mI p *ᵥ u = (ξ + (mR : ℂ)) • u := by
      have h : rotB D 0 mI p = rotSymbol D 0 mR mI p + (mR : ℂ) • 1 := by
        unfold rotSymbol; rw [neg_smul]; abel
      rw [h, Matrix.add_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul]
    have hsq0 : ((ξ + (mR : ℂ)) ^ 2) • u = 0 := by
      have h := congrArg (fun v => rotB D 0 mI p *ᵥ v) hBeig
      rw [Matrix.mulVec_mulVec, hBsq, Matrix.zero_mulVec, Matrix.mulVec_smul, hBeig,
        smul_smul, ← sq] at h
      exact h.symm
    have hξ0 : ξ + (mR : ℂ) = 0 := by
      have hex : ∃ i : Fin 4, u i ≠ 0 := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      rcases hex with ⟨i, hi⟩
      have hci := congrFun hsq0 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hci
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hci).resolve_right hi)
    have hid := (diracNorm_eigenvector_identities D mR mI p u ξ heig).2
    rw [hξ0, Complex.zero_re, Complex.ofReal_zero, zero_mul] at hid
    exact (mul_eq_zero.mp hid).resolve_left (Complex.ofReal_ne_zero.mpr hp0_ne)
  refine ⟨htrue, ?_⟩
  have hex : ∃ j : Fin 4, rotB D 0 mI p *ᵥ (EuclideanSpace.basisFun (Fin 4) ℂ j).ofLp ≠ 0 := by
    by_contra hall; push Not at hall; apply hBne
    ext i j
    have hj := congrFun (hall j) i
    simpa [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply] using hj
  rcases hex with ⟨j, hj⟩
  let w : Fin 4 → ℂ := (EuclideanSpace.basisFun (Fin 4) ℂ j).ofLp
  set v0 : Fin 4 → ℂ := rotB D 0 mI p *ᵥ w
  have hv0_ne : v0 ≠ 0 := hj
  have hBv0 : rotB D 0 mI p *ᵥ v0 = 0 := by
    dsimp only [v0]; rw [Matrix.mulVec_mulVec, hBsq, Matrix.zero_mulVec]
  obtain ⟨_, hcross_ne, hcross_real⟩ := diracInner_rotB_zero_cross D mI p hBsq hp0_ne w hv0_ne
  have hv0_dnorm : diracNorm D v0 = 0 := by
    refine htrue v0 (-(mR : ℂ)) hv0_ne ?_
    unfold rotSymbol
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBv0, add_zero]
  refine ⟨w, hv0_ne, hBv0, hcross_ne, fun r => ?_⟩
  let c : ℂ := ((r : ℂ) - diracNorm D w) / (2 * diracInner D w v0)
  refine ⟨c, ?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hBv0, smul_zero, add_zero]
  · have hc_real : star c = c := by
      dsimp only [c]
      rw [star_div₀, star_sub, star_mul, (diracNorm_real D w).1, hcross_real,
        Complex.star_def, Complex.conj_ofReal, map_ofNat, mul_comm (diracInner D w v0) 2]
    unfold diracNorm diracInner
    rw [star_add, star_smul, hc_real, Matrix.mulVec_add, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hvu : dotProduct (star v0) (D.g 0 *ᵥ w) = diracInner D w v0 := by
      change diracInner D v0 w = diracInner D w v0
      rw [← diracInner_conj D w v0, hcross_real]
    have hvv : dotProduct (star v0) (D.g 0 *ᵥ v0) = 0 := hv0_dnorm
    change diracNorm D w + c * diracInner D w v0 +
      (c * dotProduct (star v0) (D.g 0 *ᵥ w) + c * (c * dotProduct (star v0) (D.g 0 *ᵥ v0))) = (r : ℂ)
    rw [hvu, hvv, mul_zero, mul_zero, add_zero]
    dsimp only [c]
    have h2c : 2 * diracInner D w v0 ≠ 0 := mul_ne_zero two_ne_zero hcross_ne
    rw [div_eq_mul_inv]
    calc diracNorm D w + ((r : ℂ) - diracNorm D w) * (2 * diracInner D w v0)⁻¹ * diracInner D w v0 +
          ((r : ℂ) - diracNorm D w) * (2 * diracInner D w v0)⁻¹ * diracInner D w v0
        = diracNorm D w + ((r : ℂ) - diracNorm D w) *
            ((2 * diracInner D w v0)⁻¹ * (2 * diracInner D w v0)) := by ring
      _ = (r : ℂ) := by rw [inv_mul_cancel₀ h2c, mul_one]; ring

/-- **Regime 4 (`p = 0, m_I = 0`):** `L_0(0) = -m_R I_4` (every nonzero vector is an eigenvector), and
in `diracWeyl`, `diracNorm` attains strictly positive (`+2`), zero (`0`), and strictly negative
(`-2`) values. -/
theorem diracNorm_zero_momentum_zero_mI (mR : ℝ) :
    rotSymbol diracWeyl 0 mR 0 0 = -(mR : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
    diracNorm diracWeyl ![1, 0, 1, 0] = 2 ∧
    diracNorm diracWeyl ![1, 0, 0, 0] = 0 ∧
    diracNorm diracWeyl ![1, 0, -1, 0] = -2 := by
  refine ⟨by unfold rotSymbol rotB rotSlash; simp, ?_, ?_, ?_⟩
  · unfold diracNorm diracInner diracWeyl weylG
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    norm_num
  · unfold diracNorm diracInner diracWeyl weylG
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  · unfold diracNorm diracInner diracWeyl weylG
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
    norm_num

/-! ## Section 5: Literature Provenance Records (`Ai:2020ptm`) -/

def provenance_EQ21 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-21"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_176.rotSymbol_eq_neg_euclid_continuation"
  kind := .equation
  source :=
    { inspireKey := "Ai:2020ptm"
      arxivEprint := "2001.07152v5"
      file := "CPlimits.tex"
      lineStart := 545
      lineEnd := 562
      latexLabel := some "Dirac:massive" }
  assumptions := []
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

def provenance_EQ23 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-23"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_176.hasSum_euclidDiracBasis"
  kind := .equation
  source :=
    { inspireKey := "Ai:2020ptm"
      arxivEprint := "2001.07152v5"
      file := "CPlimits.tex"
      lineStart := 668
      lineEnd := 695
      latexLabel := some "eq:eigenv" }
  assumptions := []
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

def provenance_EQ25 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-25"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_176.euclidSymbol_eigenvalue_counts"
  kind := .equation
  source :=
    { inspireKey := "Ai:2020ptm"
      arxivEprint := "2001.07152v5"
      file := "CPlimits.tex"
      lineStart := 762
      lineEnd := 800
      latexLabel := some "eq:Euccontinuum" }
  assumptions := []
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

def provenance_EQ26 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-26"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_176.rotResolventTrunc_tendsto_opNorm"
  kind := .equation
  source :=
    { inspireKey := "Ai:2020ptm"
      arxivEprint := "2001.07152v5"
      file := "CPlimits.tex"
      lineStart := 812
      lineEnd := 835
      latexLabel := some "eq:Diraccont" }
  assumptions := []
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

def provenance_eigenbasis_EQ26 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-26"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_176.rotSymbol_eigenbasis_of_pos_angle"
  kind := .equation
  source :=
    { inspireKey := "Ai:2020ptm"
      arxivEprint := "2001.07152v5"
      file := "CPlimits.tex"
      lineStart := 812
      lineEnd := 835
      latexLabel := some "eq:Diraccont" }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def provenance_EQ36 : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-36"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_176.diracNorm_ne_zero_of_above_mI"
  kind := .equation
  source :=
    { inspireKey := "Ai:2020ptm"
      arxivEprint := "2001.07152v5"
      file := "CPlimits.tex"
      lineStart := 2441
      lineEnd := 2474
      latexLabel := none }
  assumptions := []
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .high }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_176
