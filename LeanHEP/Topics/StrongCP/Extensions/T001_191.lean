/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Common.Regime
import LeanHEP.Topics.StrongCP.Extensions.T001_163
import LeanHEP.Topics.StrongCP.Extensions.T001_166
import LeanHEP.Topics.StrongCP.Extensions.T001_27
import LeanHEP.Topics.StrongCP.Extensions.T001_15
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic
import LeanHEP.Topics.StrongCP.Extensions.T001_103
import LeanHEP.Topics.StrongCP.Extensions.T001_141

/-!
# Chiral determinant insertions and the regulated charge

In the finite block matrix the marked mass entry is m exp(iβ). Its cofactor is the
residual determinant, including at zero mass. A marked plus or minus mode changes
the total charge by +1 or −1 relative to the remaining matrix.

The determinant factors into a real amplitude and the charge character. At nonnegative
mass and nonzero determinant the character is the normalized phase. Independent
factorial weights for the occupation numbers determine the radial amplitudes in the
sector example. We compare cutoffs on total and residual charge. The open-boundary
examples integrate continuously varying boundary data. Each normalized amplitude is
interpreted at nonzero partition weight.

The source passages are Ai:2022htq, `CP_proceedings_arxiv.tex` L164–172, and
Ai:2024cnp, `cpconservation.tex` L500–553. The sector and boundary measures
below specify finite models. The effective coupling of QCD requires further
dynamical input.

Signed by @arossia94 | model: gpt-6.2-astra | effort: ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191.Blocks

open LeanHEP.Topics.StrongCP.Extensions.T001_163
open scoped BigOperators

noncomputable section

/-- The imbalance of the two chiral zero-mode counts. A split pair contributes zero. -/
def charge (p q : ℕ) : ℤ := (p : ℤ) - q

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The direct sum contains p plus coordinates, q minus coordinates and the mixed blocks of
T001-163. At zero mass, each vanishing mixing parameter adds two zero modes. -/
def sector (p q : ℕ) (m α : ℝ) (z : ι → ℂ) :
    Matrix ((Fin p ⊕ Fin q) ⊕ (Fin 2 × ι)) ((Fin p ⊕ Fin q) ⊕ (Fin 2 × ι)) ℂ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks
      (Matrix.diagonal (fun _ : Fin p => (m : ℂ) * pairPhase α)) 0 0
      (Matrix.diagonal (fun _ : Fin q => (m : ℂ) * pairPhase (-α))))
    0 0 (splitFamily m α z)

/-- The determinant's real amplitude, including the mass factors on the explicit zero modes. -/
def magnitude (p q : ℕ) (m : ℝ) (z : ι → ℂ) : ℝ :=
  m ^ (p + q) * ∏ j, pairDen m (z j)

theorem sector_det_product (p q : ℕ) (m α : ℝ) (z : ι → ℂ) :
    (sector p q m α z).det =
      ((m : ℂ) * pairPhase α) ^ p * ((m : ℂ) * pairPhase (-α)) ^ q *
        ∏ j, (pairDen m (z j) : ℂ) := by
  simp [sector, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, splitFamily,
    Matrix.det_blockDiagonal, splitPair_det]

theorem signed_phase (p q : ℕ) (α : ℝ) :
    pairPhase α ^ p * pairPhase (-α) ^ q = pairPhase ((charge p q : ℝ) * α) := by
  unfold pairPhase charge
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
  push_cast
  ring_nf

theorem sector_det (p q : ℕ) (m α : ℝ) (z : ι → ℂ) :
    (sector p q m α z).det =
      (magnitude p q m z : ℂ) * pairPhase ((charge p q : ℝ) * α) := by
  rw [sector_det_product, ← signed_phase]
  simp only [magnitude, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
    mul_pow, pow_add]
  ring

omit [DecidableEq ι] in
theorem magnitude_nonneg (p q : ℕ) {m : ℝ} (hm : 0 ≤ m) (z : ι → ℂ) :
    0 ≤ magnitude p q m z := by
  exact mul_nonneg (pow_nonneg hm _) (Finset.prod_nonneg fun j _ =>
    add_nonneg (sq_nonneg m) (sq_nonneg ‖z j‖))

omit [DecidableEq ι] in
theorem magnitude_pos (p q : ℕ) {m : ℝ} (hm : 0 < m) (z : ι → ℂ) :
    0 < magnitude p q m z := by
  exact mul_pos (pow_pos hm _) (Finset.prod_pos fun _ _ => pairDen_pos (.inl hm.ne'))

/-- A positive weight multiplies the absolute value by w. For nonnegative mass the nonzero
weighted determinant has the phase of the sector charge. -/
theorem weighted_det_phase (p q : ℕ) {m w : ℝ} (hm : 0 ≤ m) (hw : 0 < w)
    (α : ℝ) (z : ι → ℂ) (h : (w : ℂ) * (sector p q m α z).det ≠ 0) :
    (w : ℂ) * (sector p q m α z).det /
      (‖(w : ℂ) * (sector p q m α z).det‖ : ℂ) = pairPhase ((charge p q : ℝ) * α) := by
  have heq : (w : ℂ) * (sector p q m α z).det =
      ((w * magnitude p q m z : ℝ) : ℂ) * pairPhase ((charge p q : ℝ) * α) := by
    rw [sector_det, Complex.ofReal_mul, mul_assoc]
  rw [heq] at h ⊢
  have hc := left_ne_zero_of_mul h
  rw [norm_mul, pairPhase_norm, mul_one, Complex.norm_of_nonneg
    (mul_nonneg hw.le (magnitude_nonneg p q hm z))]
  exact mul_div_cancel_left₀ _ hc

/-- A source on one designated zero mode. Its mass angle β is α for a positive mode
and −α for a negative mode. The unmarked sector counts the remaining zero modes. -/
def markedSector (p q : ℕ) (m α : ℝ) (z : ι → ℂ) (β : ℝ) (u : ℂ) :
    Matrix (Fin 1 ⊕ ((Fin p ⊕ Fin q) ⊕ (Fin 2 × ι)))
      (Fin 1 ⊕ ((Fin p ⊕ Fin q) ⊕ (Fin 2 × ι))) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal fun _ : Fin 1 => (m : ℂ) * pairPhase β + u)
    0 0 (sector p q m α z)

theorem marked_det (p q : ℕ) (m α : ℝ) (z : ι → ℂ) (β : ℝ) (u : ℂ) :
    (markedSector p q m α z β u).det =
      ((m : ℂ) * pairPhase β + u) * (sector p q m α z).det := by
  simp [markedSector, Matrix.det_fromBlocks_zero₂₁]

/-- The coefficient of the source is the determinant after deleting the marked mode.
The affine identity also holds at zero mass and singular matrices. -/
theorem source_coefficient (p q : ℕ) (m α : ℝ) (z : ι → ℂ) (β : ℝ) (u : ℂ) :
    (markedSector p q m α z β u).det =
      (markedSector p q m α z β 0).det + u * (sector p q m α z).det := by
  simp only [marked_det, add_zero, add_mul]

theorem charge_mark_plus (p q : ℕ) : charge (p + 1) q - 1 = charge p q := by
  unfold charge
  omega

theorem charge_mark_minus (p q : ℕ) : charge p (q + 1) + 1 = charge p q := by
  unfold charge
  omega

/-- An additional unremoved zero mode kills the marked-mode coefficient at zero mass. -/
theorem source_zero_of_remaining_modes (p q : ℕ) (h : p + q ≠ 0)
    (α : ℝ) (z : ι → ℂ) : (sector p q 0 α z).det = 0 := by
  simp [sector_det, magnitude, zero_pow h]

/-- With no remaining explicit zero modes, a single mark survives exactly when
all the mixed blocks have nonzero splitting. -/
theorem source_zero_mass_unpaired (α : ℝ) (z : ι → ℂ) :
    (sector 0 0 0 α z).det = ((∏ j, ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  simp [sector_det, magnitude, charge, pairDen, pairPhase]

/-- A common scalar source on k explicit zero modes of the same chirality. -/
def markedFamily (k p q : ℕ) (m α : ℝ) (z : ι → ℂ) (β : ℝ) (u : ℂ) :
    Matrix (Fin k ⊕ ((Fin p ⊕ Fin q) ⊕ (Fin 2 × ι)))
      (Fin k ⊕ ((Fin p ⊕ Fin q) ⊕ (Fin 2 × ι))) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal fun _ : Fin k => (m : ℂ) * pairPhase β + u)
    0 0 (sector p q m α z)

theorem markedFamily_det (k p q : ℕ) (m α : ℝ) (z : ι → ℂ) (β : ℝ) (u : ℂ) :
    (markedFamily k p q m α z β u).det =
      ((m : ℂ) * pairPhase β + u) ^ k * (sector p q m α z).det := by
  simp [markedFamily, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]

/-- The derivative with respect to a common source counts all choices of a marked mode.
Its multiplicity is k, including the case k = 0. No inverse mass or matrix is used. -/
theorem markedFamily_hasDerivAt (k p q : ℕ) (m α : ℝ) (z : ι → ℂ) (β : ℝ) :
    HasDerivAt (fun u : ℂ => (markedFamily k p q m α z β u).det)
      ((k : ℂ) * ((m : ℂ) * pairPhase β) ^ (k - 1) * (sector p q m α z).det) 0 := by
  simp only [markedFamily_det]
  simpa using (((hasDerivAt_id (0 : ℂ)).const_add ((m : ℂ) * pairPhase β)).fun_pow k).mul_const
    (sector p q m α z).det

/-- Specializing the direct sum to a family with no mixed pairs gives exactly the
two zero-mode factors, including sectors with either count zero. -/
theorem sector_det_no_pairs (p q : ℕ) (m α : ℝ) :
    (sector p q m α (Fin.elim0 : Fin 0 → ℂ)).det =
      ((m : ℂ) * pairPhase α) ^ p * ((m : ℂ) * pairPhase (-α)) ^ q := by
  simp [sector_det_product]

/-- At fixed dimension the marked-mode coefficient is continuous in the real mass. -/
theorem continuous_sector_det (p q : ℕ) (α : ℝ) (z : ι → ℂ) :
    Continuous (fun m : ℝ => (sector p q m α z).det) := by
  simp only [sector_det, magnitude, pairDen]
  fun_prop

theorem tendsto_sector_det_zero (p q : ℕ) (α : ℝ) (z : ι → ℂ) :
    Filter.Tendsto (fun m : ℝ => (sector p q m α z).det)
      (nhds 0) (nhds (sector p q 0 α z).det) :=
  (continuous_sector_det p q α z).continuousAt

/-- A positive mark in full sectors with counts (1,0) and (2,1) leaves (0,0) and
(1,1), respectively. Their common charge fails to fix the massless coefficient. -/
theorem accidental_pair_example (α : ℝ) :
    charge 1 0 = charge 2 1 ∧
      (sector 0 0 0 α (Fin.elim0 : Fin 0 → ℂ)).det = 1 ∧
      (sector 1 1 0 α (Fin.elim0 : Fin 0 → ℂ)).det = 0 := by
  simp [charge, sector_det_no_pairs]

/-- The nonzero massless coefficient requires a unique marked zero mode, including zeros
that arise from vanishing mixings in nominally paired blocks. -/
theorem source_massless_ne_zero_iff (p q : ℕ) (α : ℝ) (z : ι → ℂ) :
    (sector p q 0 α z).det ≠ 0 ↔ p = 0 ∧ q = 0 ∧ ∀ j, z j ≠ 0 := by
  by_cases hpq : p + q = 0
  · have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    simp [source_zero_mass_unpaired, Finset.prod_ne_zero_iff]
  · simp [source_zero_of_remaining_modes p q hpq α z]
    omega

/-- Before inserting the source, a marked positive mode contributes one ordinary positive
mass factor to the full sector. -/
theorem marked_plus_unperturbed (p q : ℕ) (m α : ℝ) (z : ι → ℂ) :
    (markedSector p q m α z α 0).det = (sector (p + 1) q m α z).det := by
  simp only [marked_det, sector_det_product, add_zero, pow_succ]
  ring

theorem marked_minus_unperturbed (p q : ℕ) (m α : ℝ) (z : ι → ℂ) :
    (markedSector p q m α z (-α) 0).det = (sector p (q + 1) m α z).det := by
  simp only [marked_det, sector_det_product, add_zero, pow_succ]
  ring

/-- Sourcing all p + 1 explicit positive modes gives p + 1 copies of the deleted determinant. -/
theorem all_plus_source_count (p q : ℕ) (m α : ℝ) (z : ι → ℂ) :
    HasDerivAt (fun u : ℂ => (markedFamily (p + 1) 0 q m α z α u).det)
      (((p + 1 : ℕ) : ℂ) * (sector p q m α z).det) 0 := by
  convert markedFamily_hasDerivAt (p + 1) 0 q m α z α using 1
  simp only [Nat.add_sub_cancel, sector_det_product, pow_zero, one_mul]
  ring

theorem all_minus_source_count (p q : ℕ) (m α : ℝ) (z : ι → ℂ) :
    HasDerivAt (fun u : ℂ => (markedFamily (q + 1) p 0 m α z (-α) u).det)
      (((q + 1 : ℕ) : ℂ) * (sector p q m α z).det) 0 := by
  convert markedFamily_hasDerivAt (q + 1) p 0 m α z (-α) using 1
  simp only [Nat.add_sub_cancel, sector_det_product, pow_zero, mul_one]
  ring

open scoped Matrix ComplexOrder

/-- Coordinates of positive chirality, including the first member of each mixed pair. -/
def plusSlot (p q : ℕ) : Fin p ⊕ ι → (Fin p ⊕ Fin q) ⊕ (Fin 2 × ι) :=
  Sum.elim (fun i => .inl (.inl i)) (fun j => .inr (0, j))

/-- Coordinates of negative chirality, including the second member of each mixed pair. -/
def minusSlot (p q : ℕ) : Fin q ⊕ ι → (Fin p ⊕ Fin q) ⊕ (Fin 2 × ι) :=
  Sum.elim (fun i => .inl (.inr i)) (fun j => .inr (1, j))

omit [Fintype ι] in
theorem same_chirality_zero (p q : ℕ) (α : ℝ) (z : ι → ℂ) :
    (sector p q 0 α z).submatrix (plusSlot p q) (plusSlot p q) = 0 ∧
      (sector p q 0 α z).submatrix (minusSlot p q) (minusSlot p q) = 0 := by
  constructor <;> ext x y <;> rcases x with x | x <;> rcases y with y | y <;>
    simp [plusSlot, minusSlot, sector, splitFamily, Matrix.blockDiagonal_apply,
      splitPair, Matrix.submatrix_apply]

omit [Fintype ι] in
theorem massless_skew (p q : ℕ) (α : ℝ) (z : ι → ℂ) :
    (sector p q 0 α z)ᴴ = -(sector p q 0 α z) := by
  have hb : (splitFamily 0 α z)ᴴ = -(splitFamily 0 α z) := by
    unfold splitFamily
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_neg]
    congr 1
    funext j
    exact (splitPair_massless_structure α (z j)).2.2
  simp [sector, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg, hb]

/-- The massless map from positive to negative chirality in the original matrix. -/
def chiralMap (p q : ℕ) (α : ℝ) (z : ι → ℂ) : Matrix (Fin q ⊕ ι) (Fin p ⊕ ι) ℂ :=
  (sector p q 0 α z).submatrix (minusSlot p q) (plusSlot p q)

omit [Fintype ι] in
theorem chiralMap_partner (p q : ℕ) (α : ℝ) (z : ι → ℂ) :
    (sector p q 0 α z).submatrix (plusSlot p q) (minusSlot p q) =
      -(chiralMap p q α z)ᴴ := by
  rw [chiralMap, Matrix.conjTranspose_submatrix, massless_skew]
  exact (neg_neg _).symm

/-- The signed difference of chiral nullities is the sector charge, even when some
nominally mixed pairs contain additional exact zero modes. -/
theorem chiral_kernel_index (p q : ℕ) (α : ℝ) (z : ι → ℂ) :
    (Module.finrank ℂ (LinearMap.ker (chiralMap p q α z).mulVecLin) : ℤ) -
      Module.finrank ℂ (LinearMap.ker (chiralMap p q α z)ᴴ.mulVecLin) = charge p q := by
  let W := chiralMap p q α z
  change (Module.finrank ℂ (LinearMap.ker W.mulVecLin) : ℤ) -
    Module.finrank ℂ (LinearMap.ker Wᴴ.mulVecLin) = (p : ℤ) - q
  have hp := W.mulVecLin.finrank_range_add_finrank_ker
  have hq := Wᴴ.mulVecLin.finrank_range_add_finrank_ker
  simp only [Matrix.finrank_range_mulVecLin, Matrix.rank_conjTranspose, Module.finrank_pi,
    Fintype.card_sum, Fintype.card_fin] at hp hq
  omega

end

end LeanHEP.Topics.StrongCP.Extensions.T001_191.Blocks

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191.Sums

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_166

/-- Fourier character of an integer sector. -/
def character (x : ℝ) (q : ℤ) : ℂ := Complex.exp (Complex.I * (x : ℂ) * (q : ℂ))

/-- The external angle couples to total charge. The mass angle couples to the residual charge. -/
def insertionPhase (θ α : ℝ) (k q : ℤ) : ℂ :=
  Complex.exp (Complex.I * ((θ : ℂ) * (q : ℂ) + (α : ℂ) * ((q - k : ℤ) : ℂ)))

theorem norm_character (x : ℝ) (q : ℤ) : ‖character x q‖ = 1 := by
  simp [character, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem insertionPhase_total (θ α : ℝ) (k q : ℤ) :
    insertionPhase θ α k q = character (-α) k * character (θ + α) q := by
  unfold insertionPhase character
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem insertionPhase_residual (θ α : ℝ) (k j : ℤ) :
    insertionPhase θ α k (j + k) = character θ k * character (θ + α) j := by
  unfold insertionPhase character
  rw [add_sub_cancel_right, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Regulated denominator at combined angle x. The physical quotient requires convergence
and a nonzero denominator. -/
def partition (r w : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' q, r q * (w q * character x q)

/-- Matching microscopic residual weights to w(q−k) identifies the regulated numerator with
this model. -/
def numerator (r w : ℤ → ℂ) (θ α : ℝ) (k : ℤ) : ℂ :=
  ∑' q, r q * (w (q-k) * insertionPhase θ α k q)

/-- Nonzero denominators are required in all phase conclusions. -/
def amplitude (r w : ℤ → ℂ) (θ α : ℝ) (k : ℤ) : ℂ :=
  numerator r w θ α k / partition r w (θ+α)

/-- At fixed scale a regulator on total charge appears translated after reindexing. -/
theorem numerator_reindex (r w : ℤ → ℂ) (θ α : ℝ) (k : ℤ) :
    numerator r w θ α k =
      character θ k * partition (fun j => r (j+k)) w (θ+α) := by
  unfold numerator partition
  rw [← tsum_mul_left, ← Equiv.tsum_eq (Equiv.addRight k)]
  apply tsum_congr
  intro j
  simp only [Equiv.coe_addRight, add_sub_cancel_right, insertionPhase_residual]
  ring

/-- The measured cofactor transform uses an arbitrary complex coefficient c(q). If c(q)=a(q)
exp(iα(q−k)), a(q) may be specified independently of w(q−k). -/
def cofactorSum (r c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑' q, r q * (c q * character θ q)

theorem split_insertion_phase (θ α : ℝ) (k q : ℤ) :
    character α (q-k) * character θ q = insertionPhase θ α k q := by
  unfold character insertionPhase
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Suppose c(q)=a(q) exp(iα(q−k)). Reindexing then gives the shifted radial coefficient
a(j+k) in the regulated transform. -/
theorem cofactor_sum_reindex (r c a : ℤ → ℂ) (θ α : ℝ) (k : ℤ)
    (hc : ∀ q, c q = a q * character α (q-k)) :
    cofactorSum r c θ =
      character θ k * partition (fun j => r (j+k)) (fun j => a (j+k)) (θ+α) := by
  rw [← numerator_reindex]
  unfold cofactorSum numerator
  apply tsum_congr
  intro q
  simp only [hc, sub_add_cancel, mul_assoc (a q), split_insertion_phase]

/-- An independent matching of radial coefficients, with common factor b, suffices
to identify the microscopic numerator with the translated model. -/
theorem cofactor_sum_matching (r c w : ℤ → ℂ) (b : ℂ) (θ α : ℝ) (k : ℤ)
    (hc : ∀ q, c q = (b * w (q-k)) * character α (q-k)) :
    cofactorSum r c θ = b * numerator r w θ α k := by
  unfold cofactorSum numerator
  rw [← tsum_mul_left]
  apply tsum_congr
  intro q
  rw [hc, ← split_insertion_phase]
  ring

/-- A regulator acting on the charge left by the insertion gives the same denominator
after reindexing, including at a zero of that denominator. -/
theorem residual_numerator (r w : ℤ → ℂ) (θ α : ℝ) (k : ℤ) :
    numerator (fun q => r (q-k)) w θ α k = character θ k * partition r w (θ+α) := by
  simpa only [add_sub_cancel_right] using numerator_reindex (fun q => r (q-k)) w θ α k

theorem residual_phase (r w : ℤ → ℂ) (θ α : ℝ) (k : ℤ)
    (hZ : partition r w (θ+α) ≠ 0) :
    numerator (fun q => r (q-k)) w θ α k / partition r w (θ+α) = character θ k := by
  rw [residual_numerator, mul_div_cancel_right₀ _ hZ]

/-- With the regulator removed the residual and total charge prescriptions coincide. -/
theorem full_phase (w : ℤ → ℂ) (θ α : ℝ) (k : ℤ)
    (hZ : partition (fun _ => 1) w (θ+α) ≠ 0) :
    amplitude (fun _ => 1) w θ α k = character θ k :=
  residual_phase (fun _ => 1) w θ α k hZ

/-- Exact answer for a general total-charge regulator, including smooth regulators. -/
theorem total_phase (r w : ℤ → ℂ) (θ α : ℝ) (k : ℤ) :
    amplitude r w θ α k =
      character θ k * (partition (fun j => r (j+k)) w (θ+α) / partition r w (θ+α)) := by
  rw [amplitude, numerator_reindex, mul_div_assoc]

/-- The symmetric cutoff on the index supplied to it. -/
def window (N : ℕ) (q : ℤ) : ℂ := if q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then 1 else 0

lemma window_sum (N : ℕ) (f : ℤ → ℂ) :
    (∑' q, window N q * f q) = ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f q := by
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun q hq => by simp [window, hq])]
  exact Finset.sum_congr rfl fun q hq => by simp [window, hq]

lemma window_summable (N : ℕ) : Summable (fun q => ‖window N q‖) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun q hq => by simp [window, hq])

/-- For absolutely summable sector weights and nonzero unrestricted partition weight, the
symmetric-window amplitude tends to the full phase as N tends to infinity at fixed scale. -/
theorem remove_total_window (w : ℤ → ℂ) (θ α : ℝ) (k : ℤ)
    (hw : Summable (fun q => ‖w q‖)) (hZ : partition (fun _ => 1) w (θ+α) ≠ 0) :
    Tendsto (fun N => amplitude (window N) w θ α k) atTop (𝓝 (character θ k)) := by
  have hd : Summable (fun q => w q * character (θ+α) q) :=
    hw.of_norm_bounded (fun q => by simp [norm_character])
  have hs : Summable (fun q => ‖w (q-k)‖) := by
    simpa [sub_eq_add_neg, Function.comp_def] using (Equiv.addRight (-k)).summable_iff.mpr hw
  have hn : Summable (fun q => w (q-k) * insertionPhase θ α k q) :=
    hs.of_norm_bounded (fun q => by simp [insertionPhase_total, norm_character])
  have h := full_phase w θ α k hZ
  rw [← h]
  simpa [amplitude, numerator, partition, window_sum, Pi.div_def] using
    (tendsto_sum_Icc_of_summable hn).div (tendsto_sum_Icc_of_summable hd)
      (by simpa [partition] using hZ)

/-- At fixed volume assume absolute summability of the sector weights and a nonzero
unrestricted partition weight. An eventually uniformly bounded family of regulators tending
pointwise to one recovers the full phase. -/
theorem remove_total_regulator {ι : Type*} {l : Filter ι} (r : ι → ℤ → ℂ)
    (w : ℤ → ℂ) (θ α : ℝ) (k : ℤ) (hw : Summable (fun q => ‖w q‖))
    (hr : ∀ q, Tendsto (fun v => r v q) l (𝓝 1))
    {C : ℝ} (hb : ∀ᶠ v in l, ∀ q, ‖r v q‖ ≤ C)
    (hZ : partition (fun _ => 1) w (θ+α) ≠ 0) :
    Tendsto (fun v => amplitude (r v) w θ α k) l (𝓝 (character θ k)) := by
  have hp (s : ℤ) : Tendsto (fun v => partition (fun q => r v (q+s)) w (θ+α)) l
      (𝓝 (partition (fun _ => 1) w (θ+α))) := by
    unfold partition
    apply tendsto_tsum_of_dominated_convergence (hw.mul_left C)
    · intro q
      exact (hr (q+s)).mul_const _
    · filter_upwards [hb] with v hv q
      simpa [norm_character] using mul_le_mul_of_nonneg_right (hv (q+s)) (norm_nonneg (w q))
  have hd : Tendsto (fun v => partition (r v) w (θ+α)) l
      (𝓝 (partition (fun _ => 1) w (θ+α))) := by simpa only [add_zero] using hp 0
  have h := ((hp k).div hd hZ).const_mul (character θ k)
  rw [div_self hZ, mul_one] at h
  exact h.congr fun v => (total_phase (r v) w θ α k).symm

/-- Fourier transform of the regulator alone. -/
def transform (r : ℤ → ℂ) (x : ℝ) := ∑' q, r q * character x q

/-- For an absolutely summable regulator, pointwise convergence of the relative weights to one
and an eventual bound uniform in sector imply convergence to the regulator transform. The
zero-sector scale may tend to zero. -/
theorem relative_sum_limit {ι : Type*} {l : Filter ι} (w : ι → ℤ → ℂ)
    {r : ℤ → ℂ} (hr : Summable (fun q => ‖r q‖)) (x : ℝ) (k : ℤ)
    (hflat : ∀ j, Tendsto (fun v => w v j / w v 0) l (𝓝 1))
    {C : ℝ} (hbound : ∀ᶠ v in l, ∀ j, ‖w v j / w v 0‖ ≤ C) :
    Tendsto (fun v => ∑' q, (w v (q-k) / w v 0) * (r q * character x q))
      l (𝓝 (transform r x)) := by
  apply tendsto_tsum_of_dominated_convergence (hr.mul_left C)
  · intro j
    simpa using (hflat (j-k)).mul_const (r j * character x j)
  · filter_upwards [hbound] with v hv j
    simpa [norm_mul, norm_character] using mul_le_mul_of_nonneg_right (hv (j-k)) (norm_nonneg (r j))

lemma normalized_numerator (r w : ℤ → ℂ) (θ α : ℝ) (k : ℤ) :
    numerator r w θ α k / w 0 = character (-α) k *
      ∑' q, (w (q-k) / w 0) * (r q * character (θ+α) q) := by
  unfold numerator
  rw [← tsum_div_const, ← tsum_mul_left]
  apply tsum_congr
  intro q
  rw [insertionPhase_total]
  ring

lemma normalized_partition (r w : ℤ → ℂ) (x : ℝ) :
    partition r w x / w 0 = ∑' q, (w q / w 0) * (r q * character x q) := by
  unfold partition
  rw [← tsum_div_const]
  apply tsum_congr
  intro q
  ring

theorem total_limit_of_relative_limits {ι : Type*} {l : Filter ι} (w : ι → ℤ → ℂ)
    (r : ℤ → ℂ) (θ α : ℝ) (k : ℤ) (hscale : ∀ᶠ v in l, w v 0 ≠ 0)
    (hF : transform r (θ+α) ≠ 0)
    (hl : ∀ j : ℤ, Tendsto (fun v => ∑' q, (w v (q-j) / w v 0) * (r q * character (θ+α) q))
      l (𝓝 (transform r (θ+α)))) :
    Tendsto (fun v => amplitude r (w v) θ α k) l (𝓝 (character (-α) k)) := by
  have hd : Tendsto (fun v => partition r (w v) (θ+α) / w v 0) l (𝓝 (transform r (θ+α))) := by
    simp_rw [normalized_partition]
    simpa only [sub_zero] using hl 0
  have hn : Tendsto (fun v => numerator r (w v) θ α k / w v 0) l
      (𝓝 (character (-α) k * transform r (θ+α))) := by
    simp_rw [normalized_numerator]
    exact (hl k).const_mul _
  have h := hn.div hd hF
  rw [mul_div_cancel_right₀ _ hF] at h
  apply h.congr'
  filter_upwards [hscale] with v hv
  exact div_div_div_cancel_right₀ hv _ _

/-- For an absolutely summable total-charge regulator, assume pointwise convergence of the
relative weights to one, an eventual uniform bound and eventual nonvanishing of the
zero-sector weight. Off the regulator's Fourier zeros the amplitude tends to exp(−ikα). -/
theorem summable_total_limit {ι : Type*} {l : Filter ι} (w : ι → ℤ → ℂ)
    {r : ℤ → ℂ} (hr : Summable (fun q => ‖r q‖)) (θ α : ℝ) (k : ℤ)
    (hflat : ∀ j, Tendsto (fun v => w v j / w v 0) l (𝓝 1))
    {C : ℝ} (hbound : ∀ᶠ v in l, ∀ j, ‖w v j / w v 0‖ ≤ C)
    (hscale : ∀ᶠ v in l, w v 0 ≠ 0) (hF : transform r (θ+α) ≠ 0) :
    Tendsto (fun v => amplitude r (w v) θ α k) l (𝓝 (character (-α) k)) :=
  total_limit_of_relative_limits w r θ α k hscale hF
    (fun j => relative_sum_limit w hr (θ+α) j hflat hbound)

/-- At fixed cutoff assume relative weights tend pointwise to one and the zero-sector weight
is eventually nonzero. Off the zeros of the finite Fourier sum the amplitude tends to
exp(−ikα). At a zero the leading denominator alone cannot determine the ratio. -/
theorem window_total_limit {ι : Type*} {l : Filter ι} (w : ι → ℤ → ℂ)
    (N : ℕ) (θ α : ℝ) (k : ℤ) (hflat : ∀ j, Tendsto (fun v => w v j / w v 0) l (𝓝 1))
    (hscale : ∀ᶠ v in l, w v 0 ≠ 0) (hF : dirichletKernel N (θ+α) ≠ 0) :
    Tendsto (fun v => amplitude (window N) (w v) θ α k) l (𝓝 (character (-α) k)) := by
  have hD : transform (window N) (θ+α) = dirichletKernel N (θ+α) := window_sum N _
  apply total_limit_of_relative_limits w (window N) θ α k hscale (hD ▸ hF)
  intro j
  simp_rw [mul_left_comm (w _ _ / w _ 0) (window N _), window_sum, hD]
  unfold dirichletKernel
  exact tendsto_finsetSum _ fun q _ => by
    simpa [character] using (hflat (q-j)).mul_const (character (θ+α) q)

/-- At a Fourier zero of an absolutely summable regulator, assume the scaled relative
deviations tend pointwise to a, with summable majorants for the shifts 0 and k. If scale and
zero-sector weight are eventually nonzero and the unshifted transform of a is nonzero, the
shifted and unshifted transforms determine the limit. -/
theorem summable_first_order_root {ι : Type*} {l : Filter ι} (w : ι → ℤ → ℂ) (s : ι → ℂ)
    (a r : ℤ → ℂ) (θ α : ℝ) (k : ℤ) (hr : Summable (fun q => ‖r q‖))
    (hF : transform r (θ+α) = 0)
    (hfirst : ∀ j, Tendsto (fun v => s v * (w v j / w v 0 - 1)) l (𝓝 (a j)))
    (hdom : ∀ j ∈ ({0,k} : Finset ℤ), ∃ b : ℤ → ℝ, Summable b ∧
      ∀ᶠ v in l, ∀ q, ‖s v * (w v (q-j)/w v 0 - 1)‖ * ‖r q‖ ≤ b q)
    (hs : ∀ᶠ v in l, s v ≠ 0) (hw : ∀ᶠ v in l, w v 0 ≠ 0)
    (ha : partition r a (θ+α) ≠ 0) :
    Tendsto (fun v => amplitude r (w v) θ α k) l
      (𝓝 (character (-α) k * (partition r (fun q => a (q-k)) (θ+α) / partition r a (θ+α)))) := by
  let X := θ+α
  have hc : Summable (fun q => r q * character X q) :=
    hr.of_norm_bounded fun q => by simp [norm_character]
  have hp (j : ℤ) (hj : j ∈ ({0,k} : Finset ℤ)) :
      Tendsto (fun v => (s v / w v 0) * partition r (fun q => w v (q-j)) X) l
        (𝓝 (partition r (fun q => a (q-j)) X)) := by
    obtain ⟨b,hb,hv⟩ := hdom j hj
    let f (v : ι) (q : ℤ) := (s v * (w v (q-j) / w v 0 - 1)) * (r q * character X q)
    have hbound : ∀ᶠ v in l, ∀ q, ‖f v q‖ ≤ b q := by
      filter_upwards [hv] with v hv q
      simpa [f, norm_character] using hv q
    have hl : Tendsto (fun v => ∑' q, f v q) l
        (𝓝 (partition r (fun q => a (q-j)) X)) := by
      unfold partition
      apply tendsto_tsum_of_dominated_convergence hb _ hbound
      intro q
      simpa [f, mul_left_comm (a _) (r q)] using
        (hfirst (q-j)).mul_const (r q * character X q)
    apply hl.congr'
    filter_upwards [hbound] with v hv
    have hf : Summable (f v) := hb.of_norm_bounded hv
    have hzero : (∑' q, s v * (r q * character X q)) = 0 := by
      rw [tsum_mul_left, show (∑' q, r q * character X q) = 0 from hF, mul_zero]
    rw [← add_zero (∑' q, f v q), ← hzero, ← hf.tsum_add (hc.mul_left (s v))]
    unfold partition
    rw [← tsum_mul_left]
    exact tsum_congr fun q => by dsimp [f]; ring
  have hd : Tendsto (fun v => (s v / w v 0) * partition r (w v) X) l
      (𝓝 (partition r a X)) := by simpa only [sub_zero] using hp 0 (by simp)
  have he (v : ι) : numerator r (w v) θ α k =
      character (-α) k * partition r (fun q => w v (q-k)) X := by
    unfold numerator partition
    rw [← tsum_mul_left]
    exact tsum_congr fun q => by rw [insertionPhase_total]; dsimp [X]; ring
  apply (((hp k (by simp)).div hd ha).const_mul (character (-α) k)).congr'
  filter_upwards [hs, hw] with v hsv hwv
  simp only [Pi.div_apply, amplitude, he, mul_div_mul_left _ _ (div_ne_zero hsv hwv),
    mul_div_assoc, X]

/-- The finite Fourier sum of a profile shifted by k sectors. -/
def moment (N : ℕ) (x : ℝ) (k : ℤ) (a : ℤ → ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a (q-k) * character x q

lemma window_amp (w : ℤ → ℂ) (N : ℕ) (θ α : ℝ) (k : ℤ) :
    amplitude (window N) w θ α k =
      character (-α) k * (moment N (θ+α) k w / moment N (θ+α) 0 w) := by
  unfold amplitude numerator partition moment
  rw [← mul_div_assoc, window_sum, window_sum, Finset.mul_sum]
  simp only [sub_zero, insertionPhase_total, mul_left_comm (w _) (character (-α) k)]

lemma moment_correction (N : ℕ) (x : ℝ) (k : ℤ) (a : ℤ → ℂ) (s c : ℂ)
    (hD : dirichletKernel N x = 0) :
    moment N x k (fun j => s * (a j/c-1)) = (s/c) * moment N x k a := by
  calc
    _ = (s/c) * moment N x k a - s * dirichletKernel N x := by
      unfold moment dirichletKernel character
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    _ = _ := by rw [hD, mul_zero, sub_zero]

theorem scaled_moment_limit {ι : Type*} {l : Filter ι} (w : ι → ℤ → ℂ) (s : ι → ℂ)
    (a : ℤ → ℂ) (N : ℕ) (x : ℝ) (k : ℤ) (hD : dirichletKernel N x = 0)
    (hfirst : ∀ j, Tendsto (fun v => s v * (w v j / w v 0 - 1)) l (𝓝 (a j))) :
    Tendsto (fun v => (s v / w v 0) * moment N x k (w v)) l (𝓝 (moment N x k a)) := by
  simp_rw [← moment_correction N x k _ _ _ hD]
  unfold moment
  exact tendsto_finsetSum _ fun q _ => (hfirst (q-k)).mul_const _

/-- At a zero of the finite Fourier sum, the first nonvanishing denominator moment and
the corresponding shifted numerator moment determine the quotient. The scaling parameter
s and the prelimit zero-sector weight are eventually nonzero. -/
theorem first_order_root {ι : Type*} {l : Filter ι} (w : ι → ℤ → ℂ) (s : ι → ℂ)
    (a : ℤ → ℂ) (N : ℕ) (θ α : ℝ) (k : ℤ) (hD : dirichletKernel N (θ+α) = 0)
    (hfirst : ∀ j, Tendsto (fun v => s v * (w v j / w v 0 - 1)) l (𝓝 (a j)))
    (hs : ∀ᶠ v in l, s v ≠ 0) (hw : ∀ᶠ v in l, w v 0 ≠ 0)
    (ha : moment N (θ+α) 0 a ≠ 0) :
    Tendsto (fun v => amplitude (window N) (w v) θ α k) l
      (𝓝 (character (-α) k * (moment N (θ+α) k a / moment N (θ+α) 0 a))) := by
  have hm (j : ℤ) := scaled_moment_limit w s a N (θ+α) j hD hfirst
  apply (((hm k).div (hm 0) ha).const_mul (character (-α) k)).congr'
  filter_upwards [hs, hw] with v hsv hwv
  rw [window_amp, ← mul_div_mul_left _ _ (div_ne_zero hsv hwv)]
  rfl

/-- At a Dirichlet zero, assume the scaled relative deviations have pointwise limits and both
scales are eventually nonzero. If only the shifted first moment survives and the finite
denominator is eventually nonzero, the modulus diverges. If both first moments vanish, this
test is inconclusive. -/
theorem first_order_root_pole {ι : Type*} {l : Filter ι} (w : ι → ℤ → ℂ) (s : ι → ℂ)
    (a : ℤ → ℂ) (N : ℕ) (θ α : ℝ) (k : ℤ) (hD : dirichletKernel N (θ+α) = 0)
    (hfirst : ∀ j, Tendsto (fun v => s v * (w v j / w v 0 - 1)) l (𝓝 (a j)))
    (hs : ∀ᶠ v in l, s v ≠ 0) (hw : ∀ᶠ v in l, w v 0 ≠ 0)
    (hden : ∀ᶠ v in l, moment N (θ+α) 0 (w v) ≠ 0)
    (ha₀ : moment N (θ+α) 0 a = 0) (hak : moment N (θ+α) k a ≠ 0) :
    Tendsto (fun v => ‖amplitude (window N) (w v) θ α k‖) l atTop := by
  have hd : Tendsto (fun v => ‖(s v / w v 0) * moment N (θ+α) 0 (w v)‖) l (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa only [ha₀, norm_zero] using (scaled_moment_limit w s a N (θ+α) 0 hD hfirst).norm
    · filter_upwards [hs, hw, hden] with v hsv hwv hdv
      exact norm_pos_iff.mpr (mul_ne_zero (div_ne_zero hsv hwv) hdv)
  have hn := (scaled_moment_limit w s a N (θ+α) k hD hfirst).norm
  apply (hn.pos_mul_atTop (norm_pos_iff.mpr hak) (tendsto_inv_nhdsGT_zero.comp hd)).congr'
  filter_upwards [hs, hw] with v hsv hwv
  change ‖(s v / w v 0) * moment N (θ+α) k (w v)‖ *
    ‖(s v / w v 0) * moment N (θ+α) 0 (w v)‖⁻¹ = _
  rw [← div_eq_mul_inv, ← norm_div, mul_div_mul_left _ _ (div_ne_zero hsv hwv),
    window_amp, norm_mul, norm_character, one_mul]

lemma quadratic_moment (N : ℕ) (x : ℝ) (k : ℤ) (hD : dirichletKernel N x = 0) :
    moment N x k (fun j => -(j : ℂ)^2/2) =
      -(1/2 : ℂ) * dirichletMom2 N x + (k : ℂ) * dirichletMom1 N x := by
  calc
    _ = -(1/2 : ℂ) * dirichletMom2 N x + (k : ℂ) * dirichletMom1 N x -
        ((k : ℂ)^2/2) * dirichletKernel N x := by
      unfold moment character dirichletMom2 dirichletMom1 dirichletKernel
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by push_cast; ring
    _ = _ := by rw [hD, mul_zero, sub_zero]

open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)

/-- At every Dirichlet root in (0,2π), the first Bessel correction gives the complete
fixed-cutoff large-argument limit. This applies to x=2mV at each fixed m>0. -/
theorem bessel_root {N j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) (hj' : j ≤ 2*N)
    {θ α : ℝ} (hx : θ+α = 2*Real.pi*(j : ℝ)/(2*(N : ℝ)+1)) (k : ℤ) :
    Tendsto (fun x : ℝ => amplitude (window N) (fun q => (besselI q x : ℂ)) θ α k) atTop
      (𝓝 (character (-α) k * (1 + 2 * Complex.I * (k : ℂ) * (Real.tan ((θ+α)/2) : ℂ)))) := by
  obtain ⟨hD, hM, hQ⟩ := dirichlet_at_root hN hj hj'
  rw [← hx] at hD hM hQ
  have hf (q : ℤ) : Tendsto (fun x : ℝ => (x : ℂ) * ((besselI q x : ℂ) / (besselI 0 x : ℂ) - 1))
      atTop (𝓝 (-(q : ℂ)^2/2)) := by
    simpa [LeanHEP.Topics.StrongCP.AnalyticInsertion.normalized] using
      LeanHEP.Topics.StrongCP.AnalyticInsertion.normalized_asymptotic.subleading_quad q
  have hm : moment N (θ+α) 0 (fun q => -(q : ℂ)^2/2) ≠ 0 := by
    simpa [quadratic_moment N (θ+α) 0 hD] using
      (mul_ne_zero (show -(1/2 : ℂ) ≠ 0 by norm_num) hM)
  have hs : ∀ᶠ x : ℝ in atTop, (x : ℂ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ h => Complex.ofReal_ne_zero.mpr h.ne'
  have hw (x : ℝ) : (besselI 0 x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (LeanHEP.Topics.StrongCP.AnalyticInsertion.besselI_zero_pos x).ne'
  have h := first_order_root (fun x q => (besselI q x : ℂ)) (fun x => (x : ℂ))
    (fun q => -(q : ℂ)^2/2) N θ α k hD hf hs (Eventually.of_forall hw) hm
  rw [quadratic_moment _ _ k hD, quadratic_moment _ _ 0 hD] at h
  convert h using 3
  rw [← show 1 - 2 * (k : ℂ) * (dirichletMom1 N (θ+α) / dirichletMom2 N (θ+α)) =
      1 + 2 * Complex.I * (k : ℂ) * (Real.tan ((θ+α)/2) : ℂ) by rw [hQ]; ring]
  push_cast
  field_simp [hM]
  ring

/-- In the periodic Gaussian rotor the regulated expression agrees term by term with
the previously computed winding amplitude. -/
theorem gaussian_total_window (β θ α : ℝ) (T N : ℕ) (k : ℤ) :
    amplitude (window N) (fun q => (rotorWeight β T (q : ℝ) : ℂ)) θ α k =
      APerTrunc β θ α T N k := by
  simp only [amplitude, numerator, partition, window_sum, APerTrunc, MPerTrunc,
    ZPerTrunc, character, insertionPhase]

/-- For β>0, θ=π/2, α=0 and k=1, removing the window at fixed T≥1 gives i. Taking T→∞ at fixed
N gives 1. -/
theorem gaussian_orders {β : ℝ} (hβ : 0 < β) :
    (∀ T : ℕ, 1 ≤ T → Tendsto (fun N => amplitude (window N)
      (fun q => (rotorWeight β T (q : ℝ) : ℂ)) (Real.pi/2) 0 1) atTop (𝓝 Complex.I)) ∧
    (∀ N : ℕ, Tendsto (fun T => amplitude (window N)
      (fun q => (rotorWeight β T (q : ℝ) : ℂ)) (Real.pi/2) 0 1) atTop (𝓝 1)) ∧
    Complex.I ≠ (1 : ℂ) := by
  simpa only [gaussian_total_window] using order_of_limits_phase_noncommute hβ

/-- For β>0, N≥1 and θ+α=2πj/(2N+1), 1≤j≤2N, the first Gaussian correction determines the
fixed-cutoff large-volume limit. -/
theorem gaussian_root {β : ℝ} (hβ : 0 < β) {N j : ℕ} (hN : 1 ≤ N)
    (hj : 1 ≤ j) (hj' : j ≤ 2*N) {θ α : ℝ}
    (hx : θ+α = 2*Real.pi*(j : ℝ)/(2*(N : ℝ)+1)) (k : ℤ) :
    Tendsto (fun T => amplitude (window N) (fun q => (rotorWeight β T (q : ℝ) : ℂ)) θ α k)
      atTop (𝓝 (Complex.exp (-Complex.I * (k : ℂ) * (α : ℂ)) *
        (1 + 2 * Complex.I * (k : ℂ) * (Real.tan ((θ+α)/2) : ℂ)))) := by
  simpa only [gaussian_total_window] using tendsto_APerTrunc_at_root hβ hN hj hj' hx k

end

end LeanHEP.Topics.StrongCP.Extensions.T001_191.Sums

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191.Sums

noncomputable section

open Complex Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.Extensions.T001_166
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)

/-- The Bessel formula extends to every real zero of the finite Dirichlet kernel. -/
theorem bessel_root_all {N : ℕ} {θ α : ℝ} (hD : dirichletKernel N (θ+α) = 0) (k : ℤ) :
    Tendsto (fun x : ℝ => amplitude (window N) (fun q => (besselI q x : ℂ)) θ α k) atTop
      (𝓝 (character (-α) k * (1 + 2 * Complex.I * (k : ℂ) * (Real.tan ((θ+α)/2) : ℂ)))) := by
  have he (q : ℤ) : phaseExp (θ+α) ^ q = Complex.exp (Complex.I * ((θ+α : ℝ) : ℂ) * (q : ℂ)) := by
    rw [phaseExp_zpow, mul_right_comm]
  have hD' : PhaseFactorizedSectorModel.phaseWindowSum (θ+α) N = 0 := by
    simpa only [phaseWindowSum_eq_zpow, he, PhaseFactorizedSectorModel.sectorWindow,
      dirichletKernel] using hD
  have hM : dirichletMom2 N (θ+α) ≠ 0 := by
    simpa only [moment2, he, PhaseFactorizedSectorModel.sectorWindow, dirichletMom2] using
      moment2_ne_zero_of_phaseWindowSum_eq_zero hD'
  have hQ : dirichletMom1 N (θ+α) / dirichletMom2 N (θ+α) =
      -Complex.I * (Real.tan ((θ+α)/2) : ℂ) := by
    simpa only [moment1, moment2, he, PhaseFactorizedSectorModel.sectorWindow,
      dirichletMom1, dirichletMom2] using moment1_div_moment2_eq_neg_I_tan hD'
  have hf (q : ℤ) : Tendsto (fun x : ℝ => (x : ℂ) * ((besselI q x : ℂ) / (besselI 0 x : ℂ) - 1))
      atTop (𝓝 (-(q : ℂ)^2/2)) := by
    simpa [LeanHEP.Topics.StrongCP.AnalyticInsertion.normalized] using
      LeanHEP.Topics.StrongCP.AnalyticInsertion.normalized_asymptotic.subleading_quad q
  have hm : moment N (θ+α) 0 (fun q => -(q : ℂ)^2/2) ≠ 0 := by
    simpa [quadratic_moment N (θ+α) 0 hD] using
      (mul_ne_zero (show -(1/2 : ℂ) ≠ 0 by norm_num) hM)
  have hs : ∀ᶠ x : ℝ in atTop, (x : ℂ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun _ h => Complex.ofReal_ne_zero.mpr h.ne'
  have hw (x : ℝ) : (besselI 0 x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (LeanHEP.Topics.StrongCP.AnalyticInsertion.besselI_zero_pos x).ne'
  have h := first_order_root (fun x q => (besselI q x : ℂ)) (fun x => (x : ℂ))
    (fun q => -(q : ℂ)^2/2) N θ α k hD hf hs (Eventually.of_forall hw) hm
  rw [quadratic_moment _ _ k hD, quadratic_moment _ _ 0 hD] at h
  convert h using 3
  rw [← show 1 - 2 * (k : ℂ) * (dirichletMom1 N (θ+α) / dirichletMom2 N (θ+α)) =
      1 + 2 * Complex.I * (k : ℂ) * (Real.tan ((θ+α)/2) : ℂ) by rw [hQ]; ring]
  push_cast
  field_simp [hM]
  ring

/-- Even at a zero of the leading Dirichlet kernel the finite Bessel denominator
is nonzero for every sufficiently large positive argument. -/
theorem bessel_root_eventually_nonzero {N : ℕ} {x : ℝ} (hD : dirichletKernel N x = 0) :
    ∀ᶠ t : ℝ in atTop, partition (window N) (fun q => (besselI q t : ℂ)) x ≠ 0 := by
  have h : Tendsto (fun t : ℝ => amplitude (window N) (fun q => (besselI q t : ℂ)) x 0 0)
      atTop (𝓝 1) := by
    simpa [character] using bessel_root_all (θ := x) (α := 0) (by simpa using hD) 0
  filter_upwards [h.eventually_ne one_ne_zero] with t ht hz
  exact ht (by simp [amplitude, hz])

end

end LeanHEP.Topics.StrongCP.Extensions.T001_191.Sums

noncomputable section

open MeasureTheory
open scoped Interval

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191.OpenIntegral

/-- Character evaluated on a real boundary coordinate. -/
def wave (t x : ℝ) : ℂ := Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)

theorem wave_add_right (t x a : ℝ) : wave t (x + a) = wave t a * wave t x := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem norm_wave (t x : ℝ) : ‖wave t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Real-line amplitude with complex boundary weight. -/
def amplitude (ρ r : ℝ → ℂ) (t : ℝ) : ℂ := ∫ x, ρ x * r x * wave t x

/-- In this density model an insertion translates the density by a real displacement
and carries the explicit mass phase. Its form is an extra specification of the model. -/
def insertion (ρ r : ℝ → ℂ) (θ α a : ℝ) : ℂ :=
  wave (-α) a * ∫ x, ρ (x - a) * r x * wave (θ + α) x

theorem weighted_integrable {ρ r : ℝ → ℂ} (t : ℝ)
    (h : Integrable (fun x => ρ x * r x)) :
    Integrable (fun x => ρ x * r x * wave t x) :=
  h.mul_bdd (c := 1) (by unfold wave; fun_prop) (Filter.Eventually.of_forall fun x =>
    (norm_wave t x).le)

theorem phase_combine (θ α a : ℝ) :
    wave (-α) a * wave (θ + α) a = wave θ a := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

/-- Translation transports every boundary weight by the same displacement.
Lebesgue measure is translation invariant. The algebraic integral identity also
holds for Mathlib's totalized integral; integrability is included in the ratio
and finite-window witnesses below. -/
theorem insertion_translate (ρ r : ℝ → ℂ) (θ α a : ℝ) :
    insertion ρ r θ α a = wave θ a * amplitude ρ (fun y => r (y + a)) (θ + α) := by
  let f := fun y => ρ y * r (y + a) * wave (θ + α) y
  have h (x : ℝ) : ρ (x - a) * r x * wave (θ + α) x =
      wave (θ + α) a * f (x - a) := by
    have hw := wave_add_right (θ + α) (x - a) a
    simp only [sub_add_cancel] at hw
    dsimp [f]
    rw [sub_add_cancel, hw]
    ring
  unfold insertion amplitude
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self, ← mul_assoc, phase_combine]

/-- With a translation-invariant weight (including a constant weight), the
normalized amplitude is defined on the stated nonzero locus. -/
theorem ratio_of_invariant_weight (ρ r : ℝ → ℂ) (θ α a : ℝ)
    (hr : ∀ x, r (x + a) = r x) (hi : Integrable (fun x => ρ x * r x))
    (hD : amplitude ρ r (θ + α) ≠ 0) :
    Integrable (fun x => ρ x * r x * wave (θ + α) x) ∧
      insertion ρ r θ α a / amplitude ρ r (θ + α) = wave θ a := by
  refine ⟨weighted_integrable _ hi, ?_⟩
  rw [insertion_translate]
  simp_rw [hr]
  exact mul_div_cancel_right₀ _ hD

/-- At a zero of a translation-invariant denominator the unnormalized numerator
also vanishes. No division is made. -/
theorem insertion_zero_of_invariant_weight (ρ r : ℝ → ℂ) (θ α a : ℝ)
    (hr : ∀ x, r (x + a) = r x) (hD : amplitude ρ r (θ + α) = 0) :
    insertion ρ r θ α a = 0 := by
  rw [insertion_translate]
  simp_rw [hr]
  rw [hD, mul_zero]

/-- Lebesgue boundary data integrated on an oriented real interval. -/
def window (ρ r : ℝ → ℂ) (t l u : ℝ) : ℂ :=
  ∫ x in l..u, ρ x * r x * wave t x

def windowInsertion (ρ r : ℝ → ℂ) (θ α a l u : ℝ) : ℂ :=
  wave (-α) a * ∫ x in l..u, ρ (x - a) * r x * wave (θ + α) x

/-- A cutoff on the original boundary coordinate leaves a shifted integration
interval after the insertion is removed. -/
theorem window_translate (ρ r : ℝ → ℂ) (θ α a l u : ℝ) :
    windowInsertion ρ r θ α a l u =
      wave θ a * window ρ (fun y => r (y + a)) (θ + α) (l - a) (u - a) := by
  let f := fun y => ρ y * r (y + a) * wave (θ + α) y
  have h (x : ℝ) : ρ (x - a) * r x * wave (θ + α) x =
      wave (θ + α) a * f (x - a) := by
    have hw := wave_add_right (θ + α) (x - a) a
    simp only [sub_add_cancel] at hw
    dsimp [f]
    rw [sub_add_cancel, hw]
    ring
  unfold windowInsertion window
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    ← mul_assoc, phase_combine]

/-- A cutoff and weight on the coordinate left after removal are transported
together. The endpoints for the original coordinate become l+a and u+a. -/
theorem residual_window (ρ r : ℝ → ℂ) (θ α a l u : ℝ) :
    windowInsertion ρ (fun x => r (x - a)) θ α a (l + a) (u + a) =
      wave θ a * window ρ r (θ + α) l u := by
  rw [window_translate]
  simp only [add_sub_cancel_right]

/-- A nonnegative compactly supported input with a nonzero denominator. On the
unit interval the unit translation removes all the interior support. -/
theorem unit_window_boundary_loss :
    let ρ := fun x : ℝ => if x ∈ Set.Icc (0 : ℝ) 1 then (1 : ℂ) else 0
    Integrable ρ ∧ Integrable (fun x => ρ (x - 1)) ∧
    window ρ (fun _ => 1) 0 0 1 = 1 ∧
      windowInsertion ρ (fun _ => 1) 0 0 1 0 1 = 0 := by
  intro ρ
  have hρ : Integrable ρ := by
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Icc (0 : ℝ) 1) :=
      integrableOn_const measure_Icc_lt_top.ne
    have he : ρ = (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) := by
      funext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx]
        exact ite_eq_left hx
      · rw [Set.indicator_of_notMem hx]
        exact ite_eq_right hx
    rw [he]
    exact (integrable_indicator_iff measurableSet_Icc).mpr hc
  refine ⟨hρ, hρ.comp_sub_right 1, ?_⟩
  have hd : (∫ x in (0 : ℝ)..1, ρ x) = 1 := by
    calc
      _ = ∫ _x in (0 : ℝ)..1, (1 : ℂ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro x hx
        exact ite_eq_left ⟨hx.1.le, hx.2.le⟩
      _ = 1 := by norm_num
  have hn : (∫ x in (0 : ℝ)..1, ρ (x - 1)) = 0 := by
    calc
      _ = ∫ _x in (0 : ℝ)..1, (0 : ℂ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        intro x hx
        apply ite_eq_right
        intro h
        linarith [h.1, hx.2]
      _ = 0 := by simp
  simpa [window, windowInsertion, wave] using And.intro hd hn

/-- Family consisting of a single chiral mode. Its boundary amplitude s is
real, and its mass is m times the positive-angle phase. -/
def oneMode (s : ℝ → ℝ) (m α x : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ => ((s x : ℝ) : ℂ) * ((m : ℂ) * wave α 1)

/-- The unnormalized determinant and the inserted cofactor are integrated
over real boundary data before taking any quotient. -/
def matrixAmplitudes {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    (r : ℝ → ℂ) (t : ℝ) : ℂ × ℂ :=
  (∫ x, r x * wave t x * (A x).det,
   ∫ x, r x * wave t x * (A x).adjugate i i)

/-- The determinant integral carries the density s(x)r(x) and the cofactor integral carries
r(x). The adjugate computation requires no inverse. -/
theorem oneMode_integrals (s : ℝ → ℝ) (m α : ℝ) (r : ℝ → ℂ) (t : ℝ) :
    matrixAmplitudes (oneMode s m α) 0 r t =
      (((m : ℂ) * wave α 1) * amplitude (fun x => (s x : ℂ)) r t,
       amplitude (fun _ => 1) r t) := by
  unfold matrixAmplitudes amplitude
  simp only [Matrix.det_fin_one, oneMode, Matrix.adjugate_fin_one, Matrix.one_apply_eq,
    mul_one, one_mul]
  have hk (x : ℝ) : r x * wave t x * ((s x : ℂ) * ((m : ℂ) * wave α 1)) =
      ((m : ℂ) * wave α 1) * ((s x : ℂ) * r x * wave t x) := by ring
  simp_rw [hk]
  rw [integral_const_mul]

/-- For m≠0, integrable r and sr, and nonzero overlap of sr at t, the cofactor-to-determinant
ratio is exp(−iα)/m times the ratio of the two Fourier overlaps. The pointwise matrices may be
singular. -/
theorem oneMode_ratio (s : ℝ → ℝ) (m α : ℝ) (r : ℝ → ℂ) (t : ℝ)
    (hm : m ≠ 0) (hN : Integrable r)
    (hs : Integrable (fun x => (s x : ℂ) * r x))
    (hd : amplitude (fun x => (s x : ℂ)) r t ≠ 0) :
    let p := matrixAmplitudes (oneMode s m α) 0 r t
    Integrable (fun x => r x * wave t x) ∧
      Integrable (fun x => (s x : ℂ) * r x * wave t x) ∧
      p.2 / p.1 = wave (-α) 1 / (m : ℂ) *
        (amplitude (fun _ => 1) r t / amplitude (fun x => (s x : ℂ)) r t) := by
  intro p
  refine ⟨?_, weighted_integrable _ hs, ?_⟩
  · simpa only [one_mul] using weighted_integrable (ρ := fun _ => 1) (r := r) t
      (by simpa only [one_mul] using hN)
  · dsimp only [p]
    rw [oneMode_integrals]
    have hw : wave (-α) 1 = (wave α 1)⁻¹ := by simp [wave, Complex.exp_neg]
    have hw0 : wave α 1 ≠ 0 := Complex.exp_ne_zero _
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    dsimp
    rw [hw]
    field_simp

/-- For s=1, m≠0, integrable r and nonzero boundary Fourier overlap, the normalized cofactor
is exp(−iα)/m. -/
theorem constant_oneMode_ratio (m α t : ℝ) (r : ℝ → ℂ) (hm : m ≠ 0)
    (hi : Integrable r) (hd : amplitude (fun _ => 1) r t ≠ 0) :
    let p := matrixAmplitudes (oneMode (fun _ => 1) m α) 0 r t
    p.2 / p.1 = wave (-α) 1 / (m : ℂ) := by
  have h := oneMode_ratio (fun _ => 1) m α r t hm hi
    (by simpa only [Complex.ofReal_one, one_mul] using hi)
    (by simpa only [Complex.ofReal_one] using hd)
  simpa only [Complex.ofReal_one, div_self hd, mul_one] using h.2.2

/-- At a singular matrix the integrated cofactor density can survive.
The equality is pointwise and does not divide by the determinant. -/
theorem singular_oneMode (s : ℝ → ℝ) (m α x : ℝ) (hx : s x = 0) :
    (oneMode s m α x).det = 0 ∧ (oneMode s m α x).adjugate 0 0 = 1 := by
  simp [Matrix.adjugate_fin_one, oneMode, hx]

/-- Vanishing of the determinant on a set carrying all the boundary weight
does not force the inserted integral to vanish. -/
theorem zero_block_integrated (m α t : ℝ) (r : ℝ → ℂ)
    (hD : amplitude (fun _ => 1) r t ≠ 0) :
    let p := matrixAmplitudes (oneMode (fun _ => 0) m α) 0 r t
    p.1 = 0 ∧ p.2 ≠ 0 := by
  intro p
  dsimp only [p]
  rw [oneMode_integrals]
  exact ⟨by simp [amplitude], hD⟩

/-- A nonzero raw integral certifies integrability of its actual kernel. -/
theorem integrable_of_nonzero_amplitude {ρ r : ℝ → ℂ} {t : ℝ}
    (h : amplitude ρ r t ≠ 0) : Integrable (fun x => ρ x * r x * wave t x) := by
  by_contra hn
  exact h (integral_undef hn)

/-- For a strictly positive profile R, nonzero mass and nonzero Fourier overlap of R at t, the
profile R(x−a)/R(x) multiplies the normalized cofactor by exp(−ita). The displacement a is
real. -/
theorem translated_oneMode_ratio (R : ℝ → ℝ) (hR : ∀ x, 0 < R x)
    (m α t a : ℝ) (hm : m ≠ 0)
    (hD : amplitude (fun _ => 1) (fun x => (R x : ℂ)) t ≠ 0) :
    let s := fun x => R (x - a) / R x
    let p := matrixAmplitudes (oneMode s m α) 0 (fun x => (R x : ℂ)) t
    p.1 ≠ 0 ∧ p.2 / p.1 = wave (-α) 1 * wave (-t) a / (m : ℂ) := by
  intro s p
  let r := fun x => (R x : ℂ)
  let d := amplitude (fun _ => 1) r t
  have hsr (x : ℝ) : (s x : ℂ) * r x = r (x - a) := by
    have hrx : (R x : ℂ) ≠ 0 := by exact_mod_cast (hR x).ne'
    dsimp [s, r]
    rw [Complex.ofReal_div, div_mul_cancel₀ _ hrx]
  have hshift : amplitude (fun x => (s x : ℂ)) r t = wave t a * d := by
    unfold amplitude
    simp_rw [hsr]
    have hz : wave (-0) a = 1 := by simp [wave]
    simpa only [insertion, amplitude, hz, add_zero, one_mul, mul_one, d] using
      insertion_translate r (fun _ => 1) t 0 a
  change (matrixAmplitudes (oneMode s m α) 0 r t).1 ≠ 0 ∧
    (matrixAmplitudes (oneMode s m α) 0 r t).2 /
      (matrixAmplitudes (oneMode s m α) 0 r t).1 = _
  rw [oneMode_integrals, hshift]
  have hw (v b : ℝ) : wave (-v) b = (wave v b)⁻¹ := by simp [wave, Complex.exp_neg]
  have hma : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have he (v b : ℝ) : wave v b ≠ 0 := Complex.exp_ne_zero _
  have hd : d ≠ 0 := hD
  change (m : ℂ) * wave α 1 * (wave t a * d) ≠ 0 ∧
    d / ((m : ℂ) * wave α 1 * (wave t a * d)) = _
  refine ⟨mul_ne_zero (mul_ne_zero hma (he _ _)) (mul_ne_zero (he _ _) hd), ?_⟩
  rw [hw, hw]
  field_simp [he]

open LeanHEP.Topics.StrongCP.Extensions.T001_166 in
/-- For β>0 and T≥1 the Villain Gaussian gives a nonvanishing full-line Fourier amplitude at
every real frequency. -/
theorem gaussian_amplitude {β : ℝ} (hβ : 0 < β) {T : ℕ} (hT : 1 ≤ T) (t : ℝ) :
    amplitude (fun _ => 1) (fun x => (rotorWeight β T x : ℂ)) t =
      ((rotorEig β t 0 : ℂ) ^ T) := by
  have h := integral_rotorWeight_cexp hβ hT t 0
  have hw (x : ℝ) : wave t x = Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
    unfold wave
    rw [Complex.ofReal_mul]
    congr 1
    ring
  simpa only [amplitude, hw, one_mul, Int.cast_zero, mul_zero, sub_zero] using h

open LeanHEP.Topics.StrongCP.Extensions.T001_166 in
/-- At unit mass, zero mass angle, frequency π, and unit displacement the
integrated Gaussian determinant is nonzero and the normalized cofactor is −1. -/
theorem gaussian_oneMode_opposite_sign :
    let R := rotorWeight 1 1
    let s := fun x : ℝ => R (x - 1) / R x
    let p := matrixAmplitudes (oneMode s 1 0) 0 (fun x => (R x : ℂ)) Real.pi
    p.1 ≠ 0 ∧ p.2 / p.1 = -1 := by
  intro R s p
  have hp (x : ℝ) : 0 < R x := rotorWeight_pos (by norm_num) (by norm_num) x
  have hD : amplitude (fun _ => 1) (fun x => (R x : ℂ)) Real.pi ≠ 0 := by
    rw [show R = rotorWeight 1 1 from rfl, gaussian_amplitude (by norm_num) (by norm_num)]
    exact pow_ne_zero _ (by exact_mod_cast (rotorEig_pos (by norm_num : (0 : ℝ) < 1)
      Real.pi 0).ne')
  have h := translated_oneMode_ratio R hp 1 0 Real.pi 1 (by norm_num) hD
  have he : wave (-Real.pi) 1 = -1 := by
    simp [wave, Complex.exp_neg, Complex.exp_pi_mul_I]
  have hz : wave (-0) 1 = 1 := by simp [wave]
  simpa only [p, s, he, hz, one_mul, Complex.ofReal_one, div_one] using h

open Filter Topology

/-- Scalar massive comparison family with effective block entry 1+mV.
The determinant and cofactor are both integrated against the same open data. -/
def volumeAmplitudes (r : ℝ → ℂ) (m : ℝ) (V : ℕ) : ℂ × ℂ :=
  matrixAmplitudes (oneMode (fun _ => 1) (1 + m * V) 0) 0 r 0

/-- A nonzero common overlap and nonnegative mass make this quotient a
genuine normalized matrix observable at every finite volume. -/
theorem volume_ratio (r : ℝ → ℂ) (hD : amplitude (fun _ => 1) r 0 ≠ 0)
    {m : ℝ} (hm : 0 ≤ m) (V : ℕ) :
    (volumeAmplitudes r m V).1 ≠ 0 ∧
    (volumeAmplitudes r m V).2 / (volumeAmplitudes r m V).1 =
      (((1 + m * (V : ℝ))⁻¹ : ℝ) : ℂ) := by
  let d := amplitude (fun _ => 1) r 0
  have he : volumeAmplitudes r m V = (((1 + m * (V : ℝ) : ℝ) : ℂ) * d, d) := by
    simp [volumeAmplitudes, oneMode_integrals, d, wave]
  have hpos : 0 < 1 + m * (V : ℝ) := by positivity
  have hc : ((1 + m * (V : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hd : d ≠ 0 := hD
  rw [he, Complex.ofReal_inv]
  exact ⟨mul_ne_zero hc hd, (div_eq_iff (mul_ne_zero hc hd)).mpr
    (by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])⟩

/-- For a nonzero common overlap, the ratio tends to one as m↓0 at each fixed natural V, and
to zero as V→∞ at each fixed m>0. The remaining limits of the constant inner values preserve
these values. -/
theorem volume_mass_inner_limits (r : ℝ → ℂ)
    (hD : amplitude (fun _ => 1) r 0 ≠ 0) :
    let F := fun m V => (volumeAmplitudes r m V).2 / (volumeAmplitudes r m V).1
    (∀ V, Tendsto (fun m => F m V) (𝓝[>] (0 : ℝ)) (𝓝 1)) ∧
    (∀ m : ℝ, 0 < m → Tendsto (F m) atTop (𝓝 0)) := by
  intro F
  constructor
  · intro V
    have hc : ContinuousAt (fun m : ℝ => (1 + m * (V : ℝ))⁻¹) 0 := by fun_prop (disch := norm_num)
    have hlim := Complex.continuous_ofReal.continuousAt.comp hc
    have H : Tendsto (fun m : ℝ => (((1 + m * (V : ℝ))⁻¹ : ℝ) : ℂ))
        (𝓝 0) (𝓝 1) := by simpa [Function.comp_def] using hlim.tendsto
    refine (H.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with m hm
    exact (volume_ratio r hD (le_of_lt hm) V).2.symm
  · intro m hm
    have hmul : Tendsto (fun V : ℕ => m * (V : ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hm).mpr tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun V : ℕ => 1 + m * (V : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun V => by linarith) hmul
    have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp hden)
    apply Filter.Tendsto.congr _ (by simpa using hlim)
    intro V
    exact (volume_ratio r hD hm.le V).2.symm

end LeanHEP.Topics.StrongCP.Extensions.T001_191.OpenIntegral

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191.Counting

noncomputable section
open Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_92
open LeanHEP.Topics.StrongCP.Extensions.T001_163

/-- The factor from the unpaired entries in the determinant. -/
def massProduct (m α : ℝ) (p q : ℕ) : ℂ :=
  ((m : ℂ)*pairPhase α)^p * ((m : ℂ)*pairPhase (-α))^q

theorem massProduct_eq (m α : ℝ) (p q : ℕ) :
    massProduct m α p q = ((m^(p+q) : ℝ) : ℂ) * phaseExp α ^ ((p : ℤ)-q) := by
  have hc : pairPhase α = phaseExp α := by simp [pairPhase, phaseExp, mul_comm]
  have hi : pairPhase (-α) = (phaseExp α)⁻¹ := by
    rw [← hc]
    apply mul_left_cancel₀ (show pairPhase α ≠ 0 from Complex.exp_ne_zero _)
    rw [pairPhase_cancel, mul_inv_cancel₀ (show pairPhase α ≠ 0 from Complex.exp_ne_zero _)]
  rw [massProduct, hc, hi, zpow_sub₀ (phaseExp_ne_zero α), zpow_natCast, zpow_natCast]
  push_cast
  ring

theorem boson_mass (x m : ℝ) (p q : ℕ) :
    poissonWeight x (p,q) * m^(p+q) = poissonWeight (x*m) (p,q) := by
  simp only [poissonWeight, mul_pow]
  ring

theorem plus_count (x : ℝ) (p q : ℕ) :
    (p+1 : ℝ) * poissonWeight x (p+1,q) = x*poissonWeight x (p,q) := by
  simp only [poissonWeight, Nat.factorial_succ]
  rw [show p+1+q = p+q+1 by omega, pow_succ]
  push_cast
  field_simp

theorem minus_count (x : ℝ) (p q : ℕ) :
    (q+1 : ℝ) * poissonWeight x (p,q+1) = x*poissonWeight x (p,q) := by
  simp only [poissonWeight, Nat.factorial_succ, ← Nat.add_assoc, pow_succ]
  push_cast
  field_simp

/-- Each of the p+1 indistinguishable marked plus coordinates gives the
same residual determinant. The sector phase still carries total charge d. -/
def plusTerm (x m α θ : ℝ) (d : ℤ) (p q : ℕ) : ℂ :=
  (((p+1 : ℝ)*poissonWeight x (p+1,q) : ℝ) : ℂ) * phaseExp θ ^ d * massProduct m α p q

def minusTerm (x m α θ : ℝ) (d : ℤ) (p q : ℕ) : ℂ :=
  (((q+1 : ℝ)*poissonWeight x (p,q+1) : ℝ) : ℂ) * phaseExp θ ^ d * massProduct m α p q

theorem plus_term (x m α θ : ℝ) (d : ℤ) (p q : ℕ) :
    plusTerm x m α θ d p q =
      (x : ℂ)*phaseExp θ^d*phaseExp α^((p : ℤ)-q)*(poissonWeight (x*m) (p,q) : ℂ) := by
  rw [plusTerm, plus_count, massProduct_eq, ← boson_mass]
  push_cast
  ring

theorem minus_term (x m α θ : ℝ) (d : ℤ) (p q : ℕ) :
    minusTerm x m α θ d p q =
      (x : ℂ)*phaseExp θ^d*phaseExp α^((p : ℤ)-q)*(poissonWeight (x*m) (p,q) : ℂ) := by
  rw [minusTerm, minus_count, massProduct_eq, ← boson_mass]
  push_cast
  ring

/-- Sector sum of single-coordinate cofactors. The original, undeleted
matrix has charge d in both sums, including at zero mass. -/
theorem cofactor_sector (x m α θ : ℝ) (d : ℤ) :
    HasSum (fun k : ℕ => plusTerm x m α θ d (instantonPair (d-1) k).1 (instantonPair (d-1) k).2)
      ((x : ℂ)*phaseExp θ^d*phaseExp α^(d-1)*T001_103.kernel (d-1) (x*m)) ∧
    HasSum (fun k : ℕ => minusTerm x m α θ d (instantonPair (d+1) k).1 (instantonPair (d+1) k).2)
      ((x : ℂ)*phaseExp θ^d*phaseExp α^(d+1)*T001_103.kernel (d+1) (x*m)) := by
  have H (e : ℤ) := (Complex.ofRealCLM.hasSum (hasSum_poissonWeight e (x*m))).mul_left
    ((x : ℂ)*phaseExp θ^d*phaseExp α^e)
  constructor
  · exact (H (d-1)).congr_fun fun k => by rw [plus_term, instantonPair_sub]; rfl
  · exact (H (d+1)).congr_fun fun k => by rw [minus_term, instantonPair_sub]; rfl

/-- The factorial weights, positive when x>0, multiply the unmarked determinant to give the
partition weight in the original sector. -/
theorem partition_sector (x m α θ : ℝ) (d : ℤ) :
    HasSum (fun k : ℕ => (poissonWeight x (instantonPair d k) : ℂ) * phaseExp θ ^ d *
      massProduct m α (instantonPair d k).1 (instantonPair d k).2)
      (phaseExp θ ^ d * phaseExp α ^ d * T001_103.kernel d (x*m)) := by
  have H := (Complex.ofRealCLM.hasSum (hasSum_poissonWeight d (x*m))).mul_left
    (phaseExp θ ^ d * phaseExp α ^ d)
  refine H.congr_fun fun k => ?_
  change _ = _ * (poissonWeight (x*m) (instantonPair d k) : ℂ)
  rw [massProduct_eq, instantonPair_sub, ← Prod.eta (instantonPair d k), ← boson_mass]
  push_cast
  ring

end
end LeanHEP.Topics.StrongCP.Extensions.T001_191.Counting

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191.Mass
noncomputable section
open Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_166
open Sums

/-- Bessel sector weights from the factorially weighted determinant with activity cVm. -/
def w (c V m : ℝ) (q : ℤ) := T001_103.kernel q (c*V*m)

theorem at_zero (c V : ℝ) (q : ℤ) : w c V 0 q = if q = 0 then 1 else 0 := by
  simp [w, T001_103.kernel, GenFun.besselI_at_zero, apply_ite Complex.ofReal]

theorem continuous_weight (c V : ℝ) (q : ℤ) : Continuous (fun m => w c V m q) :=
  Complex.continuous_ofReal.comp ((continuous_iff_continuousAt.mpr fun t =>
    (besselI_deriv q t).continuousAt).comp (by fun_prop : Continuous (fun m : ℝ => 2*(c*V*m))))

theorem character_eq (x : ℝ) (q : ℤ) : character x q = phaseExp x ^ q := by
  rw [character, phaseExp_zpow]
  congr 1
  ring

/-- At every finite volume the unrestricted sum is a positive exponential for real angles. -/
theorem full_partition (c V m x : ℝ) :
    partition (fun _ => 1) (w c V m) x = (Real.exp (2*(c*V*m)*Real.cos x) : ℂ) := by
  rw [Sums.partition, ← (BesselKernel.transform (2*(c*V*m)) x).tsum_eq]
  exact tsum_congr fun j => by rw [one_mul, character_eq, mul_comm]; rfl

theorem full_at_all_scales (c V m θ α : ℝ) (k : ℤ) :
    amplitude (fun _ => 1) (w c V m) θ α k = character θ k := by
  apply full_phase
  rw [full_partition]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem finite_massless (c V θ α : ℝ) (k : ℤ) (N : ℕ) :
    (∀ᶠ m : ℝ in 𝓝 0, partition (window N) (w c V m) (θ+α) ≠ 0) ∧
    Tendsto (fun m => amplitude (window N) (w c V m) θ α k) (𝓝 0)
      (𝓝 (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then character θ k else 0)) := by
  let F := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hc (j : ℤ) := (continuous_weight c V j).continuousAt (x := 0)
  have hD := tendsto_finsetSum F fun j _ => (hc j).tendsto.mul_const (character (θ+α) j)
  have hN := tendsto_finsetSum F fun j _ => (hc (j-k)).tendsto.mul_const (insertionPhase θ α k j)
  have hd0 : (∑ j ∈ F, w c V 0 j * character (θ+α) j) = 1 := by
    simp [F, at_zero, ite_mul, character]
  have hn0 : (∑ j ∈ F, w c V 0 (j-k) * insertionPhase θ α k j) =
      if k ∈ F then character θ k else 0 := by
    simp only [at_zero, sub_eq_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    simp [insertionPhase, character, mul_assoc]
  rw [hd0] at hD
  rw [hn0] at hN
  have hn := hN.div hD one_ne_zero
  rw [div_one] at hn
  simp only [Pi.div_def] at hn
  simpa only [amplitude, Sums.partition, numerator, window_sum, F] using
    And.intro (hD.eventually_ne one_ne_zero) hn

theorem relative_flat {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (j : ℤ) :
    Tendsto (fun V => w c V m j / w c V m 0) atTop (𝓝 1) := by
  have T : Tendsto (fun V : ℝ => 2*(c*V*m)) atTop atTop := by
    simpa only [id_eq, mul_assoc, mul_comm, mul_left_comm] using
      (tendsto_id.const_mul_atTop (show 0 < 2*(c*m) by positivity))
  simpa only [w, T001_103.kernel, normalized, Complex.ofReal_div, Function.comp_def] using
    (normalized_asymptotic.tendsto_one j).comp T

theorem volume_first {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (θ α : ℝ) (k : ℤ) (N : ℕ)
    (hD : dirichletKernel N (θ+α) ≠ 0) :
    Tendsto (fun V => amplitude (window N) (w c V m) θ α k) atTop (𝓝 (character (-α) k)) := by
  apply window_total_limit (fun V => w c V m) N θ α k (relative_flat hc hm) _ hD
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  exact T001_103.kernel_ne_zero 0 (by positivity)

/-- For c>0 and a nonzero Dirichlet kernel at the fixed cutoff, the first iterated limit takes
m↓0 at fixed V. The second takes V→∞ at fixed m>0. -/
theorem two_orders {c : ℝ} (hc : 0 < c) (θ α : ℝ) (k : ℤ) (N : ℕ)
    (hD : dirichletKernel N (θ+α) ≠ 0) :
    LeanHEP.IteratedLimit (fun V m => amplitude (window N) (w c V m) θ α k)
      atTop (𝓝[>] 0) (if k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then character θ k else 0) ∧
    LeanHEP.IteratedLimit (fun m V => amplitude (window N) (w c V m) θ α k)
      (𝓝[>] 0) atTop (character (-α) k) := by
  constructor
  · exact ⟨_, .of_forall (fun V => (finite_massless c V θ α k N).2.mono_left nhdsWithin_le_nhds), tendsto_const_nhds⟩
  · refine ⟨_, ?_, tendsto_const_nhds⟩
    filter_upwards [self_mem_nhdsWithin] with m hm
    exact volume_first hc hm θ α k N hD

end
end LeanHEP.Topics.StrongCP.Extensions.T001_191.Mass

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191.Mass
noncomputable section
open Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open Sums

lemma normalized_bound {c V m : ℝ} (h : 0 < c*V*m) (j : ℤ) :
    ‖w c V m j / w c V m 0‖ ≤ 1 := by
  let x := 2*(c*V*m)
  have hx : 0 < x := by dsimp [x]; positivity
  change ‖(besselI j x : ℂ) / (besselI 0 x : ℂ)‖ ≤ 1
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (T001_92.besselI_pos j hx).le (besselI_zero_pos x).le),
    div_le_one (besselI_zero_pos x)]
  unfold besselI
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [coeff_zero]
  exact intervalIntegral.integral_mono_on Real.pi_pos.le
    ((kernel_cont j x).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => Real.exp (x * Real.cos t))).intervalIntegrable _ _)
    (fun t _ => mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _))

theorem summable_volume_first {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {r : ℤ → ℂ} (hr : Summable (fun d => ‖r d‖)) (θ α : ℝ) (k : ℤ)
    (hF : transform r (θ+α) ≠ 0) :
    Tendsto (fun V => amplitude r (w c V m) θ α k) atTop (𝓝 (character (-α) k)) := by
  apply summable_total_limit (fun V => w c V m) hr θ α k (relative_flat hc hm) (C := 1) _ _ hF
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV j
    exact normalized_bound (by positivity) j
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    exact T001_103.kernel_ne_zero 0 (by positivity)

lemma massless_partition {c V : ℝ} (hc : 0 < c) (hV : 0 < V)
    {r : ℤ → ℂ} (hr : Summable (fun j => ‖r j‖)) (x : ℝ) :
    Tendsto (fun m => Sums.partition r (w c V m) x / w c V m 0)
      (𝓝[>] 0) (𝓝 (r 0)) := by
  have h0 : Tendsto (fun m => w c V m 0) (𝓝[>] 0) (𝓝 1) := by
    simpa [at_zero] using ((continuous_weight c V 0).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hj (j : ℤ) : Tendsto (fun m => w c V m j / w c V m 0) (𝓝[>] 0)
      (𝓝 (if j=0 then (1 : ℂ) else 0)) := by
    simpa only [at_zero, div_one, Pi.div_def] using
      ((((continuous_weight c V j).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).div h0 one_ne_zero)
  have H := tendsto_tsum_of_dominated_convergence (bound := fun j => ‖r j‖) hr
    (fun j => (hj j).mul_const (r j * character x j))
    (show ∀ᶠ m : ℝ in 𝓝[>] 0, ∀ j, ‖(w c V m j / w c V m 0) * (r j * character x j)‖ ≤ ‖r j‖ from by
      filter_upwards [self_mem_nhdsWithin] with m hm j
      have hm' : 0 < m := hm
      simpa only [norm_mul, norm_character, mul_one, one_mul] using
        mul_le_mul_of_nonneg_right (normalized_bound (c := c) (V := V) (m := m) (by positivity) j)
          (norm_nonneg (r j)))
  simp only [normalized_partition]
  simpa [ite_mul, tsum_ite_eq, character] using H

/-- For c,V>0, an absolutely summable total-charge regulator and r(0)≠0, the m↓0 limit is
exp(iθk) r(k)/r(0). -/
theorem summable_massless {c V : ℝ} (hc : 0 < c) (hV : 0 < V)
    {r : ℤ → ℂ} (hr : Summable (fun j => ‖r j‖)) (h0 : r 0 ≠ 0) (θ α : ℝ) (k : ℤ) :
    Tendsto (fun m => amplitude r (w c V m) θ α k) (𝓝[>] 0)
      (𝓝 (character θ k * (r k / r 0))) := by
  have hs : Summable (fun j => ‖r (j+k)‖) := (Equiv.addRight k).summable_iff.mpr hr
  have H := ((massless_partition hc hV hs (θ+α)).div (massless_partition hc hV hr (θ+α)) h0).const_mul
    (character θ k)
  simp only [zero_add] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with m hm
  have hm' : 0 < m := hm
  simp only [Pi.div_apply]
  rw [total_phase, div_div_div_cancel_right₀ (show w c V m 0 ≠ 0 from T001_103.kernel_ne_zero 0 (by positivity))]

theorem root_volume_first {c m : ℝ} (hc : 0 < c) (hm : 0 < m) {N j : ℕ} (hN : 1 ≤ N)
    (hj : 1 ≤ j) (hj' : j ≤ 2*N) {θ α : ℝ} (hx : θ+α = 2*Real.pi*(j : ℝ)/(2*(N : ℝ)+1)) (k : ℤ) :
    Tendsto (fun V => amplitude (window N) (w c V m) θ α k) atTop
      (𝓝 (character (-α) k * (1+2*Complex.I*(k : ℂ)*(Real.tan ((θ+α)/2) : ℂ)))) := by
  have T : Tendsto (fun V : ℝ => 2*(c*V*m)) atTop atTop := by
    simpa only [id_eq, mul_assoc, mul_comm, mul_left_comm] using
      (tendsto_id.const_mul_atTop (show 0 < 2*(c*m) by positivity))
  exact (bessel_root hN hj hj' hx k).comp T

end
end LeanHEP.Topics.StrongCP.Extensions.T001_191.Mass

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191.Mass
noncomputable section
open Filter Topology
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.SmallVolumeConverse
open Sums

/-- Ratio of marked and unmarked sector weights, with the factor c per unit volume omitted.
Interpret it where the unmarked weight is nonzero. -/
def fixedCharge (c V m θ α : ℝ) (k d : ℤ) : ℂ :=
  w c V m (d-k) * insertionPhase θ α k d / (w c V m d * character (θ+α) d)

theorem fixedCharge_eq (c V m θ α : ℝ) (k d : ℤ) :
    fixedCharge c V m θ α k d = character (-α) k * (w c V m (d-k) / w c V m d) := by
  rw [fixedCharge, insertionPhase_total]
  have h : character (θ+α) d ≠ 0 := Complex.exp_ne_zero _
  by_cases hz : w c V m d = 0
  · simp [hz]
  · field_simp [h,hz]

lemma small_ratio (a : ℝ) (d k : ℤ) (m : ℝ) :
    w 1 a m (d-k) / w 1 a m d =
      ((besselI ((d-k).natAbs : ℤ) (2*a*m) / besselI (d.natAbs : ℤ) (2*a*m) : ℝ) : ℂ) := by
  rw [w, w, T001_103.kernel, T001_103.kernel, one_mul, ← mul_assoc, ← Complex.ofReal_div,
    besselI_natAbs, besselI_natAbs]

/-- For c,V>0 and |d−k|=|d|+1 the normalized coefficient tends to zero as m↓0. -/
theorem fixed_charge_massless_zero {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (θ α : ℝ) (k d : ℤ)
    (hu : (d-k).natAbs = d.natAbs+1) :
    Tendsto (fun m => fixedCharge c V m θ α k d) (𝓝[>] 0) (𝓝 0) := by
  have H := (Complex.continuous_ofReal.tendsto _).comp
    (T001_141.besselI_ratio_step_massless d.natAbs (mul_pos hc hV)).1
  have K := H.const_mul (character (-α) k)
  rw [Complex.ofReal_zero, mul_zero] at K
  refine K.congr fun m => ?_
  rw [fixedCharge_eq, show w c V m = w 1 (c*V) m by unfold w; rw [one_mul], small_ratio, hu]
  rfl

/-- For c,V>0 and |d|=|d−k|+1 the m↓0 limit of m times the ratio is exp(−iαk)|d|/(cV), which
is nonzero. -/
theorem fixed_charge_massless_pole {c V : ℝ} (hc : 0 < c) (hV : 0 < V) (θ α : ℝ) (k d : ℤ)
    (hu : d.natAbs = (d-k).natAbs+1) :
    Tendsto (fun m : ℝ => (m : ℂ)*fixedCharge c V m θ α k d) (𝓝[>] 0)
      (𝓝 (character (-α) k * ((d.natAbs : ℂ) / ((c*V : ℝ) : ℂ)))) := by
  have H := (Complex.continuous_ofReal.tendsto _).comp
    (T001_141.besselI_ratio_step_massless (d-k).natAbs (mul_pos hc hV)).2
  have K := H.const_mul (character (-α) k)
  rw [hu, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
  refine K.congr fun m => ?_
  rw [fixedCharge_eq, show w c V m = w 1 (c*V) m by unfold w; rw [one_mul], small_ratio, hu]
  simp only [Function.comp_apply, Complex.ofReal_mul]
  ring

theorem unit_cases (k d : ℤ) (hk : k=1 ∨ k = -1) :
    (d-k).natAbs = d.natAbs+1 ∨ d.natAbs = (d-k).natAbs+1 := by omega

theorem fixed_charge_volume_first {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (θ α : ℝ) (k d : ℤ) :
    Tendsto (fun V => fixedCharge c V m θ α k d) atTop (𝓝 (character (-α) k)) := by
  have H := ((relative_flat hc hm (d-k)).div (relative_flat hc hm d) one_ne_zero).const_mul
    (character (-α) k)
  rw [div_one, mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
  simp only [Pi.div_apply]
  rw [fixedCharge_eq, div_div_div_cancel_right₀ (show w c V m 0 ≠ 0 from T001_103.kernel_ne_zero 0 (by positivity))]

end
end LeanHEP.Topics.StrongCP.Extensions.T001_191.Mass

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191.Counting
noncomputable section
open Filter Topology
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_92
open LeanHEP.Topics.StrongCP.Extensions.T001_163

/-- Differentiate the finite determinant with a common source on its plus entries.
The scalar weight is strictly positive for x>0 before the external phase is applied. -/
theorem microscopic_plus (x m α θ : ℝ) (d : ℤ) (p q : ℕ) :
    HasDerivAt (fun u : ℂ => (poissonWeight x (p+1,q) : ℂ) * phaseExp θ^d *
      (Blocks.markedFamily (p+1) 0 q m α (Fin.elim0 : Fin 0 → ℂ) α u).det)
      (plusTerm x m α θ d p q) 0 := by
  have H := (Blocks.markedFamily_hasDerivAt (p+1) 0 q m α
    (Fin.elim0 : Fin 0 → ℂ) α).const_mul ((poissonWeight x (p+1,q) : ℂ)*phaseExp θ^d)
  rw [Blocks.sector_det_no_pairs, pow_zero, one_mul, Nat.add_sub_cancel] at H
  convert H using 1
  dsimp only [plusTerm, massProduct]
  push_cast
  ring

theorem microscopic_minus (x m α θ : ℝ) (d : ℤ) (p q : ℕ) :
    HasDerivAt (fun u : ℂ => (poissonWeight x (p,q+1) : ℂ) * phaseExp θ^d *
      (Blocks.markedFamily (q+1) p 0 m α (Fin.elim0 : Fin 0 → ℂ) (-α) u).det)
      (minusTerm x m α θ d p q) 0 := by
  have H := (Blocks.markedFamily_hasDerivAt (q+1) p 0 m α
    (Fin.elim0 : Fin 0 → ℂ) (-α)).const_mul ((poissonWeight x (p,q+1) : ℂ)*phaseExp θ^d)
  rw [Blocks.sector_det_no_pairs, pow_zero, mul_one, Nat.add_sub_cancel] at H
  convert H using 1
  dsimp only [minusTerm, massProduct]
  push_cast
  ring

/-- Sum the determinant coefficients at fixed total charge, including at zero mass.
The coherent source acts on the plus coordinates for the first sum and the minus
coordinates for the second. No interchange of a derivative and an infinite sum is needed. -/
theorem sector_source_coefficients (x m α θ : ℝ) (d : ℤ) :
    let plus := fun p q : ℕ => fun u : ℂ => (poissonWeight x (p+1,q) : ℂ)*phaseExp θ^d *
      (Blocks.markedFamily (p+1) 0 q m α (Fin.elim0 : Fin 0 → ℂ) α u).det
    let minus := fun p q : ℕ => fun u : ℂ => (poissonWeight x (p,q+1) : ℂ)*phaseExp θ^d *
      (Blocks.markedFamily (q+1) p 0 m α (Fin.elim0 : Fin 0 → ℂ) (-α) u).det
    HasSum (fun j => deriv (plus (instantonPair (d-1) j).1 (instantonPair (d-1) j).2) 0)
      ((x : ℂ) * Sums.insertionPhase θ α 1 d * T001_103.kernel (d-1) (x*m)) ∧
    HasSum (fun j => deriv (minus (instantonPair (d+1) j).1 (instantonPair (d+1) j).2) 0)
      ((x : ℂ) * Sums.insertionPhase θ α (-1) d * T001_103.kernel (d+1) (x*m)) := by
  dsimp only
  simp only [(microscopic_plus x m α θ d _ _).deriv, (microscopic_minus x m α θ d _ _).deriv]
  have H := cofactor_sector x m α θ d
  have hp (k : ℤ) : Sums.insertionPhase θ α k d = phaseExp θ^d * phaseExp α^(d-k) := by
    rw [← Sums.split_insertion_phase, Mass.character_eq, Mass.character_eq, mul_comm]
  simpa only [hp, sub_neg_eq_add, mul_assoc] using H

/-- Per-unit-volume contribution from the sector coefficients above, with the
regulator on the total charge. For a common plus or minus source, k is +1 or −1. -/
def vertexDensity (r : ℤ → ℂ) (c V m θ α : ℝ) (k : ℤ) : ℂ :=
  (∑' d, r d * (((c*V : ℝ) : ℂ)*Sums.insertionPhase θ α k d*Mass.w c V m (d-k))) /
    Sums.partition r (Mass.w c V m) (θ+α) / (V : ℂ)

theorem vertex_density_eq (r : ℤ → ℂ) (c m θ α : ℝ) {V : ℝ} (hV : 0 < V) (k : ℤ) :
    vertexDensity r c V m θ α k = (c : ℂ)*Sums.amplitude r (Mass.w c V m) θ α k := by
  have H (d : ℤ) : r d * (((c*V : ℝ) : ℂ)*Sums.insertionPhase θ α k d*Mass.w c V m (d-k)) =
      ((c : ℂ)*V) * (r d * (Mass.w c V m (d-k)*Sums.insertionPhase θ α k d)) := by push_cast; ring
  simp only [vertexDensity, H, tsum_mul_left, Sums.amplitude, Sums.numerator]
  have hv := Complex.ofReal_ne_zero.mpr hV.ne'
  field_simp [hv]

theorem full_vertex_density (c m θ α : ℝ) {V : ℝ} (hV : 0 < V) (k : ℤ) :
    vertexDensity (fun _ => 1) c V m θ α k = (c : ℂ)*Sums.character θ k := by
  rw [vertex_density_eq _ _ _ _ _ hV, Mass.full_at_all_scales]

end
end LeanHEP.Topics.StrongCP.Extensions.T001_191.Counting

namespace LeanHEP.Topics.StrongCP.Extensions.T001_191

def matrixVertex_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_191.Counting.sector_source_coefficients"
  kind := .equation
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 168
    lineEnd := 171
    latexLabel := some "eq:eff:operator"
  }
  assumptions := ["Ai:2022htq#ASSUMP-06"]
  validityLimits := ["Ai:2022htq#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def regulatedPhase_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_191.Sums.gaussian_orders"
  kind := .claim
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 172
    lineEnd := 172
  }
  assumptions := ["Ai:2022htq#ASSUMP-06"]
  validityLimits := ["Ai:2022htq#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def volumeFirst_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_191.Mass.volume_first"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 545
    lineEnd := 553
    latexLabel := some "correlation:function"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-01", "Ai:2024cnp#ASSUMP-02"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02", "Ai:2024cnp#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_191
