/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_82
import Mathlib.Analysis.PSeries

/-!
# Polynomial insertions in a discrete Euclidean spectral expansion

Ai:2022htq (arXiv:2205.15093v1), `CP_proceedings_arxiv.tex` L86–93 and L104–110,
uses completeness to express a transition amplitude in the energy basis.
We consider a countable Hilbert basis and specify the insertions by their matrix
elements on finite linear combinations of basis states. Polynomial growth is
allowed in both indices independently. Gibbs summability at one time is an
additional hypothesis of this extension.

For a pair of insertions, the separation τ controls the sum over the intermediate
level. The outer propagation time controls the projection onto the lowest eigenspace.
All boundary vectors here belong to the Hilbert space. The continuum functional
integral with field-eigenstate boundaries lies outside this construction.

Signed by @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Insertion.Gibbs

open Filter Topology SpectralProjection MultiTimeAndUnbounded
open scoped InnerProductSpace ComplexConjugate NNReal

noncomputable section

section Weights

/-- Polynomial growth in the absolute energy, including the constant term. -/
def weightPoly (E : ℕ → ℝ) (p n : ℕ) : ℝ := 1 + |E n| ^ p

/-- The diagonal evolution with the ground energy subtracted. -/
def damp (E : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-((E n - E 0) * t))

lemma damp_add (E : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
    damp E (s + t) n = damp E s n * damp E t n := by
  simp only [damp, mul_add, neg_add, Real.exp_add]

lemma damp_half_sq (E : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    damp E (t / 2) n ^ 2 = damp E t n := by
  rw [sq, ← damp_add, show t / 2 + t / 2 = t by ring]

lemma damp_weight_bounded (E : ℕ → ℝ) (p : ℕ)
    (hE : ∀ n, E 0 ≤ E n) {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, ∀ n, damp E s n * weightPoly E p n ≤ B := by
  refine ⟨1 + 2 ^ (p + 1) * (|E 0| ^ p + (p.factorial : ℝ) / s ^ p), fun n => ?_⟩
  have h := MultiTimeAndUnbounded.poly_two_sided_damp_le (hE n) (hE 0) hs p
  simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one, neg_mul] at h
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg (abs_nonneg (E 0)) p))
    (Real.exp_pos _).le).trans h

/-- Above the Gibbs time the damped polynomial weights belong to ℓ². -/
theorem summable_weight_sq (E : ℕ → ℝ) (p : ℕ) {T₀ T : ℝ}
    (hE : ∀ n, E 0 ≤ E n) (hG : Summable (damp E T₀)) (hT : T₀ < T) :
    Summable (fun n => (damp E (T / 2) n * weightPoly E p n) ^ 2) := by
  let s := (T - T₀) / 2
  have hs : 0 < s := half_pos (sub_pos.mpr hT)
  obtain ⟨B, hB⟩ := damp_weight_bounded E p hE hs
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (hG.mul_right (B ^ 2))
  calc
    (damp E (T / 2) n * weightPoly E p n) ^ 2 =
        damp E T₀ n * (damp E s n * weightPoly E p n) ^ 2 := by
      rw [show T / 2 = T₀ / 2 + s by dsimp [s]; ring, damp_add, ← damp_half_sq E T₀ n]
      ring
    _ ≤ damp E T₀ n * B ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le
        (by unfold weightPoly; positivity)) (hB n) 2

/-- A separable ℓ² majorant makes the squared coefficients summable over both indices. -/
theorem summable_kernel_sq {K : ℕ → ℕ → ℂ} {u v : ℕ → ℝ} {C : ℝ}
    (hu : Summable fun n => u n ^ 2) (hv : Summable fun n => v n ^ 2)
    (hK : ∀ m n, ‖K m n‖ ≤ C * u m * v n) :
    Summable (fun mn : ℕ × ℕ => ‖K mn.1 mn.2‖ ^ 2) := by
  have huv := hu.mul_of_nonneg hv (fun n => sq_nonneg (u n)) (fun n => sq_nonneg (v n))
  refine Summable.of_nonneg_of_le (fun mn => sq_nonneg _) (fun mn => ?_) (huv.mul_left (C ^ 2))
  calc
    ‖K mn.1 mn.2‖ ^ 2 ≤ (C * u mn.1 * v mn.2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hK mn.1 mn.2) 2
    _ = _ := by ring

end Weights

section Matrix

theorem dominated_sequence (g : lp (fun _ : ℕ => ℝ) 2)
    (a : ℝ) (ha : 0 ≤ a) (f : ℕ → ℂ) (hf : ∀ i, ‖f i‖ ≤ a * ‖g i‖) :
    ∃ z : lp (fun _ : ℕ => ℂ) 2, (∀ i, z i = f i) ∧ ‖z‖ ≤ a * ‖g‖ := by
  have hb (i : ℕ) : ‖f i‖ ≤ ‖(a • g) i‖ := by
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha] using hf i
  let z : lp (fun _ : ℕ => ℂ) 2 := ⟨f, (lp.memℓp (a • g)).mono' hb⟩
  refine ⟨z, fun _ => rfl, ?_⟩
  calc
    ‖z‖ ≤ ‖a • g‖ := lp.norm_mono (by norm_num) hb
    _ = a * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

/-- A matrix dominated by a product of two square-summable sequences gives a bounded
operator with the prescribed matrix elements in the given Hilbert basis. -/
theorem exists_bounded_matrix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (K : ℕ → ℕ → ℂ) (L R : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hL : ∀ n, 0 ≤ L n) (hR : ∀ n, 0 ≤ R n)
    (sL : Summable (fun n => L n ^ 2)) (sR : Summable (fun n => R n ^ 2))
    (hK : ∀ m n, ‖K m n‖ ≤ C * L m * R n) :
    ∃ A : H →L[ℂ] H, ∀ m n, e.repr (A (e n)) m = K m n := by
  classical
  let l : lp (fun _ : ℕ => ℝ) 2 := ⟨L, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (hL _)]
      using sL)⟩
  let r : lp (fun _ : ℕ => ℝ) 2 := ⟨R, memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (hR _)]
      using sR)⟩
  have rows (m : ℕ) := dominated_sequence r (C * L m) (mul_nonneg hC (hL m))
    (fun n => conj (K m n)) (fun n => by
      change ‖conj (K m n)‖ ≤ C * L m * ‖R n‖
      simpa only [RCLike.norm_conj, Real.norm_eq_abs, abs_of_nonneg (hR n)] using hK m n)
  choose row hrow row_bound using rows
  have outputs (x : lp (fun _ : ℕ => ℂ) 2) := dominated_sequence l (C * ‖r‖ * ‖x‖)
    (by positivity) (fun m => ⟪row m, x⟫_ℂ) (fun m => by
      calc
        ‖⟪row m, x⟫_ℂ‖ ≤ ‖row m‖ * ‖x‖ := norm_inner_le_norm _ _
        _ ≤ (C * L m * ‖r‖) * ‖x‖ := mul_le_mul_of_nonneg_right (row_bound m) (norm_nonneg _)
        _ = C * ‖r‖ * ‖x‖ * ‖l m‖ := by
          change _ = _ * ‖L m‖
          rw [Real.norm_eq_abs, abs_of_nonneg (hL m)]
          ring)
  choose out hout out_bound using outputs
  let F : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
    { toFun := out
      map_add' := fun x y => by
        apply lp.ext
        funext m
        change out (x + y) m = out x m + out y m
        rw [hout, hout, hout, inner_add_right]
      map_smul' := fun b x => by
        apply lp.ext
        funext m
        change out (b • x) m = b * out x m
        rw [hout, hout, inner_smul_right] }
  let B := F.mkContinuous (C * ‖r‖ * ‖l‖) (fun x => by
    change ‖out x‖ ≤ _
    exact (out_bound x).trans_eq (by ring))
  refine ⟨e.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    (B.comp e.repr.toLinearIsometry.toContinuousLinearMap), fun m n => ?_⟩
  change e.repr (e.repr.symm (B (e.repr (e n)))) m = K m n
  rw [LinearIsometryEquiv.apply_symm_apply, e.repr_self]
  change out (lp.single 2 n (1 : ℂ)) m = K m n
  rw [hout, lp.inner_single_right, hrow]
  simp [RCLike.inner_apply]

end Matrix

section Series

/-- Majorant at intermediate energy `d k`; the two observables may have different weights. -/
def gibbsTerm (d : ℕ → ℝ) (u : ℝ) (w v : ℕ → ℝ) (k : ℕ) : ℝ :=
  w k * v k * Real.exp (-(d k * u))

/-- The contribution of a single intermediate level to the shifted two-point matrix. -/
def middleTerm (d : ℕ → ℝ) (u : ℝ) (a b : ℕ → ℕ → ℂ) (m n k : ℕ) : ℂ :=
  a m k * (Real.exp (-(d k * u)) : ℂ) * b k n

/-- The intermediate matrix, interpreted as a series under the hypotheses of `middleEntry_spec`. -/
def middleEntry (d : ℕ → ℝ) (u : ℝ) (a b : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  ∑' k, middleTerm d u a b m n k

/-- Under the weighted Gibbs condition every intermediate matrix entry is absolutely summable.
The bound on the resulting matrix retains only the weights of the external indices. -/
theorem middleEntry_spec {d w v : ℕ → ℝ} {u C₁ C₂ : ℝ} {a b : ℕ → ℕ → ℂ}
    (hw : ∀ i, 0 ≤ w i) (_hv : ∀ i, 0 ≤ v i) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (ha : ∀ i j, ‖a i j‖ ≤ C₁ * w i * w j) (hb : ∀ i j, ‖b i j‖ ≤ C₂ * v i * v j)
    (hG : Summable (gibbsTerm d u w v)) (m n : ℕ) :
    Summable (fun k => ‖middleTerm d u a b m n k‖) ∧
      ‖middleEntry d u a b m n‖ ≤ (C₁ * C₂ * ∑' k, gibbsTerm d u w v k) * w m * v n := by
  let L := C₁ * C₂ * w m * v n
  have hle (k : ℕ) : ‖middleTerm d u a b m n k‖ ≤ L * gibbsTerm d u w v k := by
    rw [middleTerm, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (C₁ * w m * w k * Real.exp (-(d k * u))) * (C₂ * v k * v n) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (ha m k) (Real.exp_pos _).le) (hb k n)
          (norm_nonneg _) (by have := hw m; have := hw k; positivity)
      _ = _ := by unfold L gibbsTerm; ring
  refine ⟨(hG.mul_left L).of_nonneg_of_le (fun _ => norm_nonneg _) hle, ?_⟩
  calc
    ‖middleEntry d u a b m n‖ ≤ L * ∑' k, gibbsTerm d u w v k :=
      tsum_of_norm_bounded (hG.hasSum.mul_left L) hle
    _ = _ := by unfold L; ring

/-- For weights bounded below by one, the weighted Gibbs condition characterizes absolute
summability uniformly over the class of matrices satisfying the two entrywise growth bounds.
Necessity already follows by testing the ground-to-ground entry. -/
theorem weightedGibbs_iff {d w v : ℕ → ℝ} {u : ℝ} (hw : ∀ i, 1 ≤ w i)
    (hv : ∀ i, 1 ≤ v i) :
    Summable (gibbsTerm d u w v) ↔
      ∀ a b : ℕ → ℕ → ℂ, (∀ i j, ‖a i j‖ ≤ w i * w j) →
        (∀ i j, ‖b i j‖ ≤ v i * v j) →
        ∀ m n, Summable (fun k => ‖middleTerm d u a b m n k‖) := by
  have hw₀ (i : ℕ) := zero_le_one.trans (hw i)
  have hv₀ (i : ℕ) := zero_le_one.trans (hv i)
  constructor
  · intro hG a b ha hb m n
    exact (middleEntry_spec hw₀ hv₀ (C₁ := 1) (C₂ := 1) zero_le_one zero_le_one
      (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hb) hG m n).1
  · intro h
    let a : ℕ → ℕ → ℂ := fun _ j => (w j : ℂ)
    let b : ℕ → ℕ → ℂ := fun i _ => (v i : ℂ)
    have ha (i j : ℕ) : ‖a i j‖ ≤ w i * w j := by
      simpa only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw₀ j), one_mul]
        using mul_le_mul_of_nonneg_right (hw i) (hw₀ j)
    have hb (i j : ℕ) : ‖b i j‖ ≤ v i * v j := by
      simpa only [b, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hv₀ i), mul_one]
        using mul_le_mul_of_nonneg_left (hv j) (hv₀ i)
    refine (h a b ha hb 0 0).congr fun k => ?_
    simp only [a, b, middleTerm, gibbsTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw₀ k), abs_of_nonneg (hv₀ k), abs_of_pos (Real.exp_pos _)]
    ring

/-- Infinitely many states at energy one above a unique ground state give a divergent Gibbs
sum and a divergent ground-to-ground intermediate series for the constant matrices. -/
theorem noGibbs_middle_failure (u : ℝ) :
    let d : ℕ → ℝ := fun n => if n = 0 then 0 else 1
    let a : ℕ → ℕ → ℂ := fun _ _ => 1
    (∀ n, d n = 0 ↔ n = 0) ∧
      ¬ Summable (fun k => Real.exp (-(d k * u))) ∧
      ¬ Summable (middleTerm d u a a 0 0) := by
  intro d a
  refine ⟨fun n => by by_cases hn : n = 0 <;> simp [d, hn], ?_, ?_⟩
  · intro h
    have hc : Summable (fun _ : ℕ => Real.exp (-u)) := by
      simpa [Function.comp_def, d] using h.comp_injective Nat.succ_injective
    exact (Real.exp_ne_zero _) ((summable_const_iff _).mp hc)
  · intro h
    have hc : Summable (fun _ : ℕ => (Real.exp (-u) : ℂ)) := by
      simpa [Function.comp_def, middleTerm, d, a] using h.comp_injective Nat.succ_injective
    exact (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) ((summable_const_iff _).mp hc)

/-- For logarithmic energy growth the Gibbs sum is a shifted p-series. -/
theorem logSpectrum_gibbs_iff (u : ℝ) :
    Summable (fun k : ℕ => Real.exp (-(Real.log ((k + 1 : ℕ) : ℝ) * u))) ↔ 1 < u := by
  have heq : (fun k : ℕ => Real.exp (-(Real.log ((k + 1 : ℕ) : ℝ) * u))) =
      fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ u)⁻¹ := by
    funext k
    rw [Real.exp_neg, Real.rpow_def_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ))]
  rw [heq]
  exact (summable_nat_add_iff (f := fun k : ℕ => ((k : ℝ) ^ u)⁻¹) 1).trans
    Real.summable_nat_rpow_inv

/-- Finite Gibbs sum at time two coexists with a divergent intermediate series at time one,
even with a unique ground level, finite level multiplicities, and constant matrix entries. -/
theorem laterGibbs_middle_failure :
    let d : ℕ → ℝ := fun k => Real.log ((k + 1 : ℕ) : ℝ)
    let a : ℕ → ℕ → ℂ := fun _ _ => 1
    Summable (fun k => Real.exp (-(d k * 2))) ∧ ¬ Summable (middleTerm d 1 a a 0 0) := by
  intro d a
  refine ⟨(logSpectrum_gibbs_iff 2).mpr (by norm_num), ?_⟩
  intro h
  have hc : Summable (fun k => (Real.exp (-(d k * 1)) : ℂ)) := by
    change Summable (fun k => (1 : ℂ) * (Real.exp (-(d k * 1)) : ℂ) * 1) at h
    simpa only [one_mul, mul_one] using h
  exact (lt_irrefl (1 : ℝ)) ((logSpectrum_gibbs_iff 1).mp (Complex.summable_ofReal.mp hc))

end Series

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : HilbertBasis ℕ ℂ H) (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n)

/-- After reserving time `r` on each side inside the bounded operator `B`,
the two exterior time intervals have lengths `T/2 - τ - r` and `T/2 - r`.
These are the physical intervals on the tail `τ + r ≤ T/2`. -/
def outerPair (B : H →L[ℂ] H) (τ r : ℝ≥0) (x y : H) (T : ℝ≥0) : ℂ :=
  ⟪shiftedEvolution e E hE (T / 2 - (τ + r)) x,
    B (shiftedEvolution e E hE (T / 2 - r) y)⟫_ℂ

/-- Restore the common factor exp(−E₀T) before normalizing by the original denominator. -/
def insertionRatio (B : H →L[ℂ] H) (τ r : ℝ≥0) (x y : H) (T : ℝ≥0) : ℂ :=
  (Real.exp (-(E 0 * (T : ℝ))) : ℂ) * outerPair e E hE B τ r x y T /
    denominator e E hE x y T

theorem outerTime_tendsto (a : ℝ≥0) :
    Tendsto (fun T : ℝ≥0 => T / 2 - a) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b => ⟨2 * (b + a), fun T hT => ?_⟩
  apply le_tsub_of_add_le_right
  exact (le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr (by simpa [mul_comm] using hT)

/-- The numerator and the denominator have the same energy shift. -/
theorem insertionRatio_eq_shifted (B : H →L[ℂ] H) (τ r : ℝ≥0) (x y : H) (T : ℝ≥0) :
    insertionRatio e E hE B τ r x y T =
      outerPair e E hE B τ r x y T / ⟪shifted e E hE x T, shifted e E hE y T⟫_ℂ := by
  rw [shifted_inner, insertionRatio]
  have hscale : conj (scale E T) * scale E T = (Real.exp (E 0 * (T : ℝ)) : ℂ) := by
    simp only [scale, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  rw [hscale, Real.exp_neg, Complex.ofReal_inv, div_mul_eq_div_div]
  simp only [div_eq_mul_inv]
  ring

/-- With nonzero mutual ground overlap the denominator is eventually nonzero.
The compressed matrix element retains the boundary vectors for a degenerate minimum. -/
theorem compression_limit (B : H →L[ℂ] H) (τ r : ℝ≥0) (x y : H)
    (hxy : ⟪ground e E x, ground e E y⟫_ℂ ≠ 0) :
    (∀ᶠ T in atTop, denominator e E hE x y T ≠ 0) ∧
    Tendsto (insertionRatio e E hE B τ r x y) atTop
      (𝓝 (⟪ground e E x, B (ground e E y)⟫_ℂ / ⟪ground e E x, ground e E y⟫_ℂ)) := by
  have hx := (shiftedEvolution_tendsto e E hE x).comp (outerTime_tendsto (τ + r))
  have hy := (shiftedEvolution_tendsto e E hE y).comp (outerTime_tendsto r)
  have hn := hx.inner (𝕜 := ℂ) ((B.continuous.tendsto _).comp hy)
  have hd := (shifted_limit e E hE x).inner (𝕜 := ℂ) (shifted_limit e E hE y)
  refine ⟨?_, (hn.div hd hxy).congr fun T => (insertionRatio_eq_shifted e E hE B τ r x y T).symm⟩
  filter_upwards [hd.eventually_ne hxy] with T ht
  rw [shifted_inner] at ht
  exact right_ne_zero_of_mul ht

theorem simple_limit (B : H →L[ℂ] H) (τ r : ℝ≥0) (x y : H)
    (hs : ∀ n, E n = E 0 → n = 0)
    (hxy : ⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ ≠ 0) :
    Tendsto (insertionRatio e E hE B τ r x y) atTop (𝓝 ⟪e 0, B (e 0)⟫_ℂ) := by
  have hd : ⟪ground e E x, ground e E y⟫_ℂ = ⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ := by
    rw [simple_ground e E hs, simple_ground e E hs, inner_smul_left, inner_smul_right,
      inner_conj_symm, orthonormal_iff_ite.mp e.orthonormal]
    simp
  have h := (compression_limit e E hE B τ r x y (hd.symm ▸ hxy)).2
  rw [hd, simple_ground e E hs, simple_ground e E hs, map_smul,
    inner_smul_left, inner_smul_right, inner_conj_symm, ← mul_assoc, mul_div_cancel_left₀ _ hxy] at h
  exact h

end Projection

section Assembly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : HilbertBasis ℕ ℂ H) (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n)

lemma poly_nonneg (p n : ℕ) : 0 ≤ weightPoly E p n := by
  unfold weightPoly
  positivity

/-- A form specified by all its matrix entries. No bandwidth or domain of an undamped
operator on the entire Hilbert space is required. -/
structure PolyMatrix (E : ℕ → ℝ) where
  entry : ℕ → ℕ → ℂ
  degree : ℕ
  bound : ℝ
  nonneg : 0 ≤ bound
  growth : ∀ m n, ‖entry m n‖ ≤ bound * weightPoly E degree m * weightPoly E degree n

/-- The basis coefficients reserve a time `r` on each side of the matrix. -/
def Represents (B : H →L[ℂ] H) (r : ℝ) (a : ℕ → ℕ → ℂ) : Prop :=
  ∀ m n, ⟪e m, B (e n)⟫_ℂ = (damp E r m : ℂ) * a m n * (damp E r n : ℂ)

/-- Summability of the squared matrix coefficients in the specified orthonormal basis. -/
def HilbertSchmidtIn (B : H →L[ℂ] H) : Prop :=
  Summable (fun ij : ℕ × ℕ => ‖⟪e ij.1, B (e ij.2)⟫_ℂ‖ ^ 2)

include hE in
/-- A time strictly above the Gibbs time makes a polynomially bounded matrix Hilbert–Schmidt.
The two exterior degrees may differ. -/
theorem damped_realization {T₀ T C : ℝ} (p q : ℕ) (a : ℕ → ℕ → ℂ)
    (hG : Summable (damp E T₀)) (hT : T₀ < T) (hC : 0 ≤ C)
    (ha : ∀ m n, ‖a m n‖ ≤ C * weightPoly E p m * weightPoly E q n) :
    ∃ B : H →L[ℂ] H, Represents e E B (T / 2) a ∧ HilbertSchmidtIn e B := by
  let L (n : ℕ) := damp E (T / 2) n * weightPoly E p n
  let R (n : ℕ) := damp E (T / 2) n * weightPoly E q n
  let K (m n : ℕ) := (damp E (T / 2) m : ℂ) * a m n * (damp E (T / 2) n : ℂ)
  have hL n : 0 ≤ L n := mul_nonneg (Real.exp_pos _).le (poly_nonneg E p n)
  have hR n : 0 ≤ R n := mul_nonneg (Real.exp_pos _).le (poly_nonneg E q n)
  have sL := summable_weight_sq E p hE hG hT
  have sR := summable_weight_sq E q hE hG hT
  have dnorm (n : ℕ) : ‖damp E (T / 2) n‖ = damp E (T / 2) n :=
    Real.norm_of_nonneg (Real.exp_pos _).le
  have hK (m n : ℕ) : ‖K m n‖ ≤ C * L m * R n := by
    simp only [K, norm_mul, Complex.norm_real, dnorm]
    calc
      _ ≤ damp E (T / 2) m * (C * weightPoly E p m * weightPoly E q n) * damp E (T / 2) n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha m n) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ = _ := by dsimp only [L, R]; ring
  obtain ⟨B, hB⟩ := exists_bounded_matrix e K L R C hC hL hR sL sR hK
  simp only [HilbertBasis.repr_apply_apply] at hB
  refine ⟨B, hB, ?_⟩
  exact (summable_kernel_sq sL sR hK).congr fun ij => by rw [hB]

include hE in
/-- At every separation strictly above the unweighted Gibbs time, the intermediate
weighted sum converges, also for unequal polynomial degrees. -/
theorem middle_summable_of_lt (p q : ℕ) {T₀ τ : ℝ}
    (hG : Summable (damp E T₀)) (hτ : T₀ < τ) :
    Summable (gibbsTerm (fun k => E k - E 0) τ (weightPoly E p) (weightPoly E q)) := by
  have hp := summable_weight_sq E p hE hG hτ
  have hq := summable_weight_sq E q hE hG hτ
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hp.add hq)
  · exact mul_nonneg (mul_nonneg (poly_nonneg E p n) (poly_nonneg E q n)) (Real.exp_pos _).le
  · change weightPoly E p n * weightPoly E q n * damp E τ n ≤
      (damp E (τ / 2) n * weightPoly E p n) ^ 2 + (damp E (τ / 2) n * weightPoly E q n) ^ 2
    rw [← damp_half_sq E τ n]
    nlinarith only [sq_nonneg (damp E (τ / 2) n * weightPoly E p n -
      damp E (τ / 2) n * weightPoly E q n), sq_nonneg (damp E (τ / 2) n * weightPoly E p n +
      damp E (τ / 2) n * weightPoly E q n)]

lemma evolution_on_level (t : ℝ≥0) (n : ℕ) :
    shiftedEvolution e E hE t (e n) = (damp E (t : ℝ) n : ℂ) • e n := by
  rw [shiftedEvolution, smul_apply, evolution_basis, smul_smul]
  simp only [weight, damp, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  ring

/-- Identification at every pair of basis vectors on the physical time interval.
Setting τ=0 gives the single insertion. Taking `a` to be the intermediate series gives the
two insertions with the full time τ retained in that series. -/
theorem outerPair_basis {B : H →L[ℂ] H} {a : ℕ → ℕ → ℂ} (τ r T : ℝ≥0)
    (hB : Represents e E B r a) (ht : τ + r ≤ T / 2) (m n : ℕ) :
    outerPair e E hE B τ r (e m) (e n) T =
      (damp E ((T : ℝ) / 2 - τ) m : ℂ) * a m n * (damp E ((T : ℝ) / 2) n : ℂ) := by
  have hr : r ≤ T / 2 := (le_add_of_nonneg_left (by positivity) : r ≤ τ + r).trans ht
  have hl : ((T / 2 - (τ + r) : ℝ≥0) : ℝ) + r = (T : ℝ) / 2 - τ := by
    rw [NNReal.coe_sub ht]; push_cast; ring
  have hh : (r : ℝ) + ((T / 2 - r : ℝ≥0) : ℝ) = (T : ℝ) / 2 := by
    rw [NNReal.coe_sub hr]; push_cast; ring
  rw [outerPair, evolution_on_level, evolution_on_level, map_smul, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, hB]
  have hleft := damp_add E ((T / 2 - (τ + r) : ℝ≥0) : ℝ) (r : ℝ) m
  have hright := damp_add E (r : ℝ) ((T / 2 - r : ℝ≥0) : ℝ) n
  rw [hl] at hleft
  rw [hh] at hright
  rw [hleft, hright, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

/-- At the ground level both reserved damping factors equal one. -/
theorem simple_matrix_limit {B : H →L[ℂ] H} {a : ℕ → ℕ → ℂ} (τ r : ℝ≥0)
    (hB : Represents e E B r a) (x y : H) (hs : ∀ n, E n = E 0 → n = 0)
    (hxy : ⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ ≠ 0) :
    Tendsto (insertionRatio e E hE B τ r x y) atTop (𝓝 (a 0 0)) := by
  have h := simple_limit e E hE B τ r x y hs hxy
  simpa only [hB 0 0, damp, sub_self, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul, mul_one] using h

include hE in
/-- The same reserve works for any matrix with the stated growth, at every T sufficiently
large for the two outer intervals. The simple-vacuum value is its 00 coefficient. -/
theorem single_insertion (O : PolyMatrix E) {T₀ : ℝ} (hG : Summable (damp E T₀))
    (r : ℝ≥0) (hr : T₀ < 2 * (r : ℝ)) :
    ∃ B : H →L[ℂ] H, Represents e E B r O.entry ∧ HilbertSchmidtIn e B := by
  simpa using damped_realization e E hE O.degree O.degree O.entry hG hr O.nonneg O.growth

include hE in
/-- With the sharp intermediate summability condition at τ, the same Hilbert–Schmidt
construction applies to the two-point matrix. Its 00 entry is the absolutely convergent
vacuum sum. The two exterior legs require only a fixed reserve above the Gibbs threshold. -/
theorem two_insertions (A B : PolyMatrix E) {T₀ : ℝ} (hG : Summable (damp E T₀))
    (τ r : ℝ≥0) (hr : T₀ < 2 * (r : ℝ))
    (hτ : Summable (gibbsTerm (fun k => E k - E 0) τ
      (weightPoly E A.degree) (weightPoly E B.degree))) :
    let a := middleEntry (fun k => E k - E 0) τ A.entry B.entry
    (∀ m n, Summable (fun k => ‖middleTerm (fun j => E j - E 0) τ A.entry B.entry m n k‖)) ∧
    ∃ F : H →L[ℂ] H, Represents e E F r a ∧ HilbertSchmidtIn e F := by
  have h := middleEntry_spec (poly_nonneg E A.degree) (poly_nonneg E B.degree)
    A.nonneg B.nonneg A.growth B.growth hτ
  refine ⟨fun m n => (h m n).1, ?_⟩
  have hn : 0 ≤ ∑' k, gibbsTerm (fun j => E j - E 0) τ
      (weightPoly E A.degree) (weightPoly E B.degree) k :=
    tsum_nonneg fun k => mul_nonneg (mul_nonneg (poly_nonneg E _ _) (poly_nonneg E _ _))
      (Real.exp_pos _).le
  simpa using damped_realization e E hE A.degree B.degree _ hG hr
    (mul_nonneg (mul_nonneg A.nonneg B.nonneg) hn) (fun m n => (h m n).2)

end Assembly

section Conclusions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : HilbertBasis ℕ ℂ H) (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n)

lemma hs_smul (c : ℂ) {B : H →L[ℂ] H} (h : HilbertSchmidtIn e B) :
    HilbertSchmidtIn e (c • B) := by
  unfold HilbertSchmidtIn at *
  simpa only [smul_apply, inner_smul_right, norm_mul, mul_pow] using h.mul_left (‖c‖ ^ 2)

include hE in
/-- The unshifted single insertion at each total time above the Gibbs time.
Its matrix coefficients contain the actual energies, including their common offset. -/
theorem single_unshifted_hilbertSchmidt (O : PolyMatrix E) {T₀ T : ℝ}
    (hG : Summable (damp E T₀)) (hT : T₀ < T) :
    ∃ B : H →L[ℂ] H, HilbertSchmidtIn e B ∧ ∀ m n,
      ⟪e m, B (e n)⟫_ℂ = (Real.exp (-(E m * (T / 2))) : ℂ) * O.entry m n *
        (Real.exp (-(E n * (T / 2))) : ℂ) := by
  obtain ⟨B, hB, hHS⟩ := damped_realization e E hE O.degree O.degree O.entry
    hG hT O.nonneg O.growth
  let c : ℂ := Real.exp (-(E 0 * (T / 2)))
  have split (j : ℕ) : (Real.exp (-(E j * (T / 2))) : ℂ) = c * (damp E (T / 2) j : ℂ) := by
    dsimp only [c, damp]
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  refine ⟨c • (c • B), hs_smul e c (hs_smul e c hHS), fun m n => ?_⟩
  simp only [smul_apply, inner_smul_right, hB m n, split m, split n]
  ring

/-- On the lowest energy block the reserved operator represents the original matrix exactly,
independently of either the reserve time or its choice of bounded realization. -/
theorem ground_block {B : H →L[ℂ] H} {a : ℕ → ℕ → ℂ} {r : ℝ}
    (hB : Represents e E B r a) {m n : ℕ} (hm : E m = E 0) (hn : E n = E 0) :
    ⟪e m, B (e n)⟫_ℂ = a m n := by
  simp [hB m n, damp, hm, hn]

/-- The normalized single insertion approaches its compression to the full ground space
whenever the projected boundary vectors have nonzero mutual overlap. -/
theorem single_projection (O : PolyMatrix E) {T₀ : ℝ} (hG : Summable (damp E T₀))
    (r : ℝ≥0) (hr : T₀ < 2 * (r : ℝ)) :
    ∃ B : H →L[ℂ] H, Represents e E B r O.entry ∧ HilbertSchmidtIn e B ∧
      ∀ (x y : H), ⟪ground e E x, ground e E y⟫_ℂ ≠ 0 →
        (∀ᶠ T in atTop, denominator e E hE x y T ≠ 0) ∧
        Tendsto (insertionRatio e E hE B 0 r x y) atTop
          (𝓝 (⟪ground e E x, B (ground e E y)⟫_ℂ / ⟪ground e E x, ground e E y⟫_ℂ)) := by
  obtain ⟨B, hB, hs⟩ := single_insertion e E hE O hG r hr
  exact ⟨B, hB, hs, compression_limit e E hE B 0 r⟩

/-- At fixed separation the limit in a simple vacuum is the convergent sum over every
intermediate level. In particular, the middle propagator survives the exterior time limit. -/
theorem twoPoint_vacuum_projection (A B : PolyMatrix E) {T₀ : ℝ} (hG : Summable (damp E T₀))
    (τ r : ℝ≥0) (hr : T₀ < 2 * (r : ℝ))
    (hτ : Summable (gibbsTerm (fun k => E k - E 0) τ
      (weightPoly E A.degree) (weightPoly E B.degree))) :
    let a := middleEntry (fun k => E k - E 0) τ A.entry B.entry
    ∃ F : H →L[ℂ] H, Represents e E F r a ∧ HilbertSchmidtIn e F ∧
      ∀ (x y : H), (∀ n, E n = E 0 → n = 0) → ⟪x, e 0⟫_ℂ * ⟪e 0, y⟫_ℂ ≠ 0 →
        Tendsto (insertionRatio e E hE F τ r x y) atTop (𝓝 (a 0 0)) := by
  obtain ⟨F, hF, hs⟩ := (two_insertions e E hE A B hG τ r hr hτ).2
  exact ⟨F, hF, hs, simple_matrix_limit e E hE τ r hF⟩

end Conclusions

section Physical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : HilbertBasis ℕ ℂ H) (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n)

/-- In the original energy convention the physical numerator contains three propagators,
of lengths `T/2 - τ`, `τ`, and `T/2`. The middle series converges under the absolute
summability hypothesis provided by `two_insertions`. -/
theorem physical_twoPoint_basis {F : H →L[ℂ] H} {A B : ℕ → ℕ → ℂ} (τ r T : ℝ≥0)
    (hF : Represents e E F r (middleEntry (fun k => E k - E 0) τ A B))
    (ht : τ + r ≤ T / 2) (m n : ℕ)
    (hs : Summable (fun k => ‖middleTerm (fun j => E j - E 0) τ A B m n k‖)) :
    Summable (middleTerm E τ A B m n) ∧
      (Real.exp (-(E 0 * (T : ℝ))) : ℂ) * outerPair e E hE F τ r (e m) (e n) T =
        (Real.exp (-(E m * ((T : ℝ) / 2 - τ))) : ℂ) *
          middleEntry E τ A B m n * (Real.exp (-(E n * ((T : ℝ) / 2))) : ℂ) := by
  let c : ℂ := (Real.exp (-(E 0 * (τ : ℝ))) : ℂ)
  have hsum : HasSum (middleTerm E τ A B m n)
      (c * middleEntry (fun k => E k - E 0) τ A B m n) := by
    refine (hs.of_norm.hasSum.mul_left c).congr_fun fun k => ?_
    have he : Real.exp (-(E k * (τ : ℝ))) =
        Real.exp (-(E 0 * (τ : ℝ))) * Real.exp (-((E k - E 0) * (τ : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [c, middleTerm, he, Complex.ofReal_mul]
    ring
  refine ⟨hsum.summable, ?_⟩
  have hext :
      Real.exp (-(E 0 * (T : ℝ))) * damp E ((T : ℝ) / 2 - τ) m * damp E ((T : ℝ) / 2) n =
        Real.exp (-(E m * ((T : ℝ) / 2 - τ))) * Real.exp (-(E 0 * (τ : ℝ))) *
          Real.exp (-(E n * ((T : ℝ) / 2))) := by
    simp only [damp, ← Real.exp_add]
    congr 1
    ring
  have hcoeff := congrArg (fun x : ℝ => (x : ℂ)) hext
  simp only [Complex.ofReal_mul] at hcoeff
  rw [outerPair_basis e E hE τ r T hF ht m n,
    show middleEntry E τ A B m n = _ from hsum.tsum_eq]
  dsimp only [c]
  linear_combination hcoeff * middleEntry (fun k => E k - E 0) τ A B m n

end Physical

section Ground

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : HilbertBasis ℕ ℂ H) (E : ℕ → ℝ) (hE : ∀ n, E 0 ≤ E n)

/-- A pair of projected boundary vectors samples only the ground block of the matrix,
for any ground-state multiplicity and any pair of reserve times. -/
theorem ground_pair_eq {B F : H →L[ℂ] H} {r s : ℝ} {a : ℕ → ℕ → ℂ}
    (hB : Represents e E B r a) (hF : Represents e E F s a) (x y : H) :
    ⟪ground e E x, B (ground e E y)⟫_ℂ = ⟪ground e E x, F (ground e E y)⟫_ℂ := by
  have column (n : ℕ) (hn : E n = E 0) :
      ⟪ground e E x, B (e n)⟫_ℂ = ⟪ground e E x, F (e n)⟫_ℂ := by
    rw [← e.tsum_inner_mul_inner (ground e E x) (B (e n)),
      ← e.tsum_inner_mul_inner (ground e E x) (F (e n))]
    refine tsum_congr fun m => ?_
    by_cases hm : E m = E 0
    · rw [ground_block e E hB hm hn, ground_block e E hF hm hn]
    · have hzero : ⟪e m, ground e E x⟫_ℂ = 0 := by
        rw [← e.repr_apply_apply, coeff_ground, ite_eq_right hm]
      rw [← inner_conj_symm (ground e E x) (e m), hzero]
      simp
  rw [← (resolve_input e B (ground e E x) (ground e E y)).tsum_eq,
    ← (resolve_input e F (ground e E x) (ground e E y)).tsum_eq]
  refine tsum_congr fun n => ?_
  by_cases hn : E n = E 0
  · rw [column n hn]
  · have hzero : ⟪e n, ground e E y⟫_ℂ = 0 := by
      rw [← e.repr_apply_apply, coeff_ground, ite_eq_right hn]
    simp [hzero]

theorem pair_eq_of_basis (P Q R S : H →L[ℂ] H)
    (h : ∀ m n, ⟪P (e m), Q (e n)⟫_ℂ = ⟪R (e m), S (e n)⟫_ℂ) (x y : H) :
    ⟪P x, Q y⟫_ℂ = ⟪R x, S y⟫_ℂ := by
  have hy (m : ℕ) : ⟪P (e m), Q y⟫_ℂ = ⟪R (e m), S y⟫_ℂ := by
    rw [← (resolve_input e Q (P (e m)) y).tsum_eq, ← (resolve_input e S (R (e m)) y).tsum_eq]
    exact tsum_congr fun n => by rw [h m n]
  rw [← inner_conj_symm (P x) (Q y), ← inner_conj_symm (R x) (S y)]
  apply congrArg
  rw [← (resolve_input e P (Q y) x).tsum_eq, ← (resolve_input e R (S y) x).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [← inner_conj_symm (Q y) (P (e m)), ← inner_conj_symm (S y) (R (e m)), hy m]

/-- At every time admitting both reserves the two realizations give the same unnormalized
pairing for arbitrary boundary vectors. -/
theorem outerPair_eq_of_represents {B F : H →L[ℂ] H} {a : ℕ → ℕ → ℂ} (τ r s T : ℝ≥0)
    (hB : Represents e E B r a) (hF : Represents e E F s a)
    (hr : τ + r ≤ T / 2) (hs : τ + s ≤ T / 2) (x y : H) :
    outerPair e E hE B τ r x y T = outerPair e E hE F τ s x y T := by
  apply pair_eq_of_basis e (shiftedEvolution e E hE (T / 2 - (τ + r)))
    (B.comp (shiftedEvolution e E hE (T / 2 - r))) (shiftedEvolution e E hE (T / 2 - (τ + s)))
    (F.comp (shiftedEvolution e E hE (T / 2 - s))) _ x y
  intro m n
  exact (outerPair_basis e E hE τ r T hB hr m n).trans (outerPair_basis e E hE τ s T hF hs m n).symm

end Ground

/-- The extension uses the discrete spectral resolution in the fixed-boundary kernel. -/
def t001_88_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Insertion.Gibbs.twoPoint_vacuum_projection"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 90
    lineEnd := 92
    latexLabel := some "eq:pathint"
  }
  assumptions := ["Ai:2022htq#ASSUMP-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end

end LeanHEP.Topics.StrongCP.Insertion.Gibbs
