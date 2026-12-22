/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_35
import LeanHEP.Topics.StrongCP.Extensions.T001_47
import LeanHEP.Topics.StrongCP.Extensions.T001_96
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Three-flavour mass couplings in shifted angles

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L1626–1697, EQ-29 through EQ-31.
Signed by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: ultra.

Physical comparisons assume f = fπ > 0 and b = B₀ > 0. The linearized
solution takes positive masses and k ≥ 0. The exact equations also cover
massless flavours.

The static potential uses the negative of the Lagrangian mass and determinant
terms. The shifted angles are φᵢ = θᵢ + αᵢ. We use the f⁴ factor from L1641,
missing on L1668. The common weighted sine in the exact stationary equations
and its small-angle approximation are separate quantities.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_104

noncomputable section

open LeanHEP.Topics.StrongCP.Extensions.T001_96 Filter
open scoped Matrix Topology

abbrev Triple := Fin 3 → ℝ

def strength (f b lam : ℝ) : ℝ := 2 * |lam| * f^2 / b

def common (f b lam ξ : ℝ) (α φ : Triple) : ℝ :=
  strength f b lam * Real.sin (ξ + (∑ i, α i) - ∑ i, φ i)

/-- The three exact angular equations following from L1641. -/
theorem exact_stationarity {f b : ℝ} (hf : 0 < f) (hb : 0 < b)
    (lam ξ : ℝ) (m α φ : Triple) :
    (∀ i, deriv (fun s => shiftedPotential f b lam ξ m α (Function.update φ i s)) (φ i) = 0)
      ↔ ∀ i, m i * Real.sin (φ i) = common f b lam ξ α φ := by
  rw [shiftedPotential_stationary_iff]
  apply forall_congr'
  intro i
  rw [← mul_right_inj' (show b * f^2 ≠ 0 by positivity) (b := m i * Real.sin (φ i))]
  unfold common strength
  field_simp

theorem common_at_min {f b lam ξ : ℝ} {m α φ : Triple}
    (hf : 0 < f) (hb : 0 < b) (h : IsLocalMin (shiftedPotential f b lam ξ m α) φ) :
    ∀ i, m i * Real.sin (φ i) = common f b lam ξ α φ :=
  (exact_stationarity hf hb lam ξ m α φ).mp (coordinate_deriv_zero_of_localMin h)

/-- A zero mass kills the common weighted sine already at any stationary point. -/
theorem massless {m φ : Triple} {C : ℝ} (h : ∀ i, m i * Real.sin (φ i) = C)
    (hm : ∃ i, m i = 0) : C = 0 := by
  obtain ⟨i,hi⟩ := hm
  simpa [hi] using (h i).symm

theorem common_zero_iff {f b : ℝ} (hf : 0 < f) (hb : 0 < b)
    (lam ξ : ℝ) (α φ : Triple) :
    common f b lam ξ α φ = 0 ↔
      lam = 0 ∨ Real.sin (ξ + (∑ i, α i) - ∑ i, φ i) = 0 := by
  simp [common, strength, hf.ne', hb.ne']

/-- For nonzero masses and anomaly coupling, a vanishing common weighted sine
at a stationary point requires a multiple of π for the total input angle. -/
theorem input_sine_zero {f b lam ξ : ℝ} {m α φ : Triple}
    (hf : 0 < f) (hb : 0 < b) (hl : lam ≠ 0) (hm : ∀ i, m i ≠ 0)
    (hs : ∀ i, m i * Real.sin (φ i) = common f b lam ξ α φ)
    (hz : common f b lam ξ α φ = 0) : Real.sin (ξ + ∑ i, α i) = 0 := by
  have he (i) := (mul_eq_zero.mp ((hs i).trans hz)).resolve_left (hm i)
  have hc := ((common_zero_iff hf hb lam ξ α φ).mp hz).resolve_left hl
  have ht : Real.sin (∑ i, φ i) = 0 := by
    simp [Fin.sum_univ_three, Real.sin_add, he]
  generalize ξ + ∑ i, α i = q at *
  rw [← sub_add_cancel q (∑ i, φ i), Real.sin_add, ht, hc]
  ring

/-! ## Linearized equations on a chosen small lift q of the input angle -/

def inverseSum (m : Triple) : ℝ := ∑ i, 1 / m i

def reduced (m : Triple) : ℝ := 1 / inverseSum m

def response (m : Triple) (k q : ℝ) : ℝ := k * q / (1 + k * inverseSum m)

lemma inverseSum_pos {m : Triple} (hm : ∀ i, 0 < m i) : 0 < inverseSum m :=
  Finset.sum_pos (fun i _ => one_div_pos.mpr (hm i)) Finset.univ_nonempty

/-- For positive masses and finite k ≥ 0 this system replaces both sines by their
arguments. Its unique solution is valid as algebra for every real q. -/
theorem linear_solution {m : Triple} (hm : ∀ i, 0 < m i)
    {k : ℝ} (hk : 0 ≤ k) (q : ℝ) (φ : Triple) :
    (∀ i, m i * φ i = k * (q - ∑ j, φ j)) ↔
      ∀ i, φ i = response m k q / m i := by
  have hp := inverseSum_pos hm
  have hsum (C : ℝ) (h : ∀ i, φ i = C / m i) : ∑ i, φ i = C * inverseSum m := by
    simp only [h, inverseSum, Finset.mul_sum, mul_one_div]
  constructor
  · intro h
    let C := k * (q - ∑ j, φ j)
    have hφ (i) : φ i = C / m i :=
      (eq_div_iff (hm i).ne').mpr ((mul_comm _ _).trans (h i))
    have hc : C = response m k q := by
      rw [response, eq_div_iff (by positivity)]
      have he : C = k * (q - ∑ i, φ i) := rfl
      rw [hsum C hφ] at he
      linarith
    exact fun i => (hφ i).trans (congrArg (fun x => x / m i) hc)
  · intro h i
    rw [hsum _ h, h i]
    unfold response
    have := hm i
    field_simp
    ring

theorem reduced_eq {m : Triple} (hm : ∀ i, 0 < m i) :
    reduced m = m 0 * m 1 * m 2 / (m 0 * m 1 + m 1 * m 2 + m 2 * m 0) := by
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  unfold reduced inverseSum
  rw [Fin.sum_univ_three]
  field_simp
  ring

/-- For positive masses, a prescribed sum and equal linear weights give L1677. -/
theorem constrained {m φ : Triple} (hm : ∀ i, 0 < m i) (q C : ℝ)
    (hs : ∑ i, φ i = q) (h : ∀ i, m i * φ i = C) : C = reduced m * q := by
  have he (i) : φ i = C / m i := (eq_div_iff (hm i).ne').mpr ((mul_comm _ _).trans (h i))
  have hq : q = C * inverseSum m := by
    rw [← hs]
    simp only [he, inverseSum, Finset.mul_sum, mul_one_div]
  rw [hq, reduced]
  have := inverseSum_pos hm
  field_simp

theorem finite_correction {m : Triple} (hm : ∀ i, 0 < m i) {k : ℝ} (hk : 0 < k)
    (q : ℝ) : response m k q = reduced m * q / (1 + reduced m / k) := by
  unfold reduced response
  have := inverseSum_pos hm
  field_simp
  ring

theorem strong_limit {m : Triple} (hm : ∀ i, 0 < m i) (q : ℝ) :
    Tendsto (fun k => response m k q) atTop (𝓝 (reduced m * q)) := by
  have h : Tendsto (fun k : ℝ => reduced m / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hl := (tendsto_const_nhds (x := reduced m * q)).div (h.const_add 1) (by norm_num)
  rw [add_zero, div_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (finite_correction hm hk q).symm


/-- Error of the finite-strength linearization on a chosen real lift.
The bound records the residual angle as well as all three field angles. -/
theorem linear_error {m φ : Triple} {k q C : ℝ} (hm : ∀ i, 0 < m i) (hk : 0 ≤ k)
    (hs : ∀ i, m i * Real.sin (φ i) = C)
    (hc : C = k * Real.sin (q - ∑ i, φ i)) :
    |C - response m k q| ≤ k / (1 + k * inverseSum m) *
      (|(q - ∑ i, φ i)| ^ 3 / 6 + ∑ i, |φ i| ^ 3 / 6) := by
  have hp := inverseSum_pos hm
  have he : ∑ i, Real.sin (φ i) = C * inverseSum m := by
    rw [inverseSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_one_div, eq_div_iff (hm i).ne', mul_comm, hs]
  let δ := q - ∑ i, φ i
  have hid : response m k q - C = k / (1 + k * inverseSum m) *
      ((δ - Real.sin δ) + ∑ i, (φ i - Real.sin (φ i))) := by
    rw [Finset.sum_sub_distrib, he, response]
    have hδ : δ + (∑ i, φ i) = q := sub_add_cancel _ _
    change C = k * Real.sin δ at hc
    field_simp
    linarith [congrArg (fun z => k * z) hδ]
  rw [abs_sub_comm, hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ k / (1+k*inverseSum m))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add (Real.abs_sub_sin_le δ)
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Real.abs_sub_sin_le (φ i))))

/-- Relative suppression of the constrained coefficient in the linear system,
including the case q = 0 without dividing by the angle. -/
theorem constrained_error {m : Triple} (hm : ∀ i, 0 < m i) {k : ℝ} (hk : 0 ≤ k)
    (q : ℝ) : reduced m * q - response m k q =
      reduced m * q / (1 + k * inverseSum m) := by
  unfold response reduced
  have := inverseSum_pos hm
  field_simp
  ring

/-! ## An example where the input phase alone does not ensure alignment -/

/-- For f = B₀ = mᵢ = 1, λ = 1/2, ξ = π and α = 0, the common weighted sine
is nonzero at every global diagonal minimum. -/
theorem pi_nonzero {φ : Triple}
    (hmin : ∀ ψ, shiftedPotential 1 1 (1/2) Real.pi (fun _ => 1) 0 φ ≤
      shiftedPotential 1 1 (1/2) Real.pi (fun _ => 1) 0 ψ) :
    common 1 1 (1/2) Real.pi 0 φ ≠ 0 := by
  intro hz
  have hloc : IsLocalMin (shiftedPotential 1 1 (1/2) Real.pi (fun _ => 1) 0) φ :=
    Eventually.of_forall hmin
  have hs (i : Fin 3) : Real.sin (φ i) = 0 := by
    simpa only [one_mul] using (common_at_min one_pos one_pos hloc i).trans hz
  have hc (i : Fin 3) : Real.cos (φ i) = 1 ∨ Real.cos (φ i) = -1 := by
    have := Real.sin_sq_add_cos_sq (φ i)
    rw [hs] at this
    have h : (Real.cos (φ i)-1)*(Real.cos (φ i)+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with ha | ha
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have he : 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
  have h := hmin (fun _ => Real.pi / 4)
  norm_num [shiftedPotential, Fin.sum_univ_three, Real.cos_pi_div_four,
    Real.cos_pi_sub, Real.cos_add, Real.sin_add, hs] at h
  rw [he, Real.cos_pi_sub, Real.cos_pi_div_four] at h
  have hr : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1 <;> rcases hc 2 with h2 | h2 <;>
    rw [h0, h1, h2] at h <;> linarith


/-- For f = B₀ = mᵢ = 1, λ = 1/2, ξ = π and α = 0, all angles π/4 give a
global diagonal minimum. Pair the four cosines into two components
of a unit vector dotted with two entries of absolute value at most one. -/
theorem pi_quarter_min (ψ : Triple) :
    shiftedPotential 1 1 (1/2) Real.pi (fun _ => 1) 0 (fun _ => Real.pi / 4) ≤
      shiftedPotential 1 1 (1/2) Real.pi (fun _ => 1) 0 ψ := by
  let a := (ψ 0 + ψ 1) / 2
  let d := (ψ 0 - ψ 1) / 2
  let e := a + ψ 2
  have hp : Real.cos (ψ 0) + Real.cos (ψ 1) =
      2 * Real.cos a * Real.cos d := by
    rw [show ψ 0 = a + d by unfold a d; ring, show ψ 1 = a - d by unfold a d; ring,
      Real.cos_add, Real.cos_sub]
    ring
  have hs : Real.cos (ψ 2) - Real.cos (ψ 0 + ψ 1 + ψ 2) =
      2 * Real.sin a * Real.sin e := by
    calc
      _ = Real.cos (e - a) - Real.cos (e + a) := by
        rw [show e - a = ψ 2 by unfold e; ring,
          show e + a = ψ 0 + ψ 1 + ψ 2 by unfold e a; ring]
      _ = _ := by rw [Real.cos_sub e a, Real.cos_add e a]; ring
  have hsq : (Real.cos a * Real.cos d + Real.sin a * Real.sin e)^2 ≤ 2 := by
    calc
      _ ≤ (Real.sin a ^ 2 + Real.cos a ^ 2) * (Real.cos d ^ 2 + Real.sin e ^ 2) := by
        nlinarith only [sq_nonneg (Real.cos a * Real.sin e - Real.sin a * Real.cos d)]
      _ ≤ 2 := by
        rw [Real.sin_sq_add_cos_sq, one_mul]
        nlinarith [Real.sin_sq_add_cos_sq d, Real.sin_sq_add_cos_sq e]
  have hle : Real.cos a * Real.cos d + Real.sin a * Real.sin e ≤ Real.sqrt 2 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by norm_num)]; exact hsq) (Real.sqrt_nonneg _)
  have he : 3 * (Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
  norm_num [shiftedPotential, Fin.sum_univ_three, Real.cos_pi_div_four, Real.cos_pi_sub]
  rw [he, Real.cos_pi_sub, Real.cos_pi_div_four]
  linarith only [hp, hs, hle]



lemma weighted_sin_zero_of_gap_nonpos {m φ : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hgap : ∑ i, m i * (1 - Real.cos (φ i)) ≤ 0) :
    ∀ i, m i * Real.sin (φ i) = 0 := by
  have hn (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ m i * (1 - Real.cos (φ i)) :=
    mul_nonneg (hm i) (sub_nonneg.mpr (Real.cos_le_one _))
  intro i
  have hi := le_antisymm ((Finset.single_le_sum hn (Finset.mem_univ i)).trans hgap)
    (hn i (Finset.mem_univ i))
  rcases mul_eq_zero.mp hi with hmi | hci
  · exact mul_eq_zero.mpr (.inl hmi)
  · apply mul_eq_zero.mpr
    right
    apply sq_eq_zero_iff.mp
    have hid := Real.sin_sq_add_cos_sq (φ i)
    rw [(sub_eq_zero.mp hci).symm] at hid
    linarith only [hid]

/-- For f, B₀ > 0 and nonnegative masses, alignment modulo a full turn forces
all weighted sines to vanish at every global diagonal minimum. The proof does
not require the sine of a massless angle to vanish. -/
theorem weighted_sin_zero_of_aligned_globalMin {f b lam ξ : ℝ} {m α φ : Fin 3 → ℝ}
    (hf : 0 < f) (hb : 0 < b) (hm : ∀ i, 0 ≤ m i)
    (hq : Real.cos (ξ + ∑ i, α i) = 1)
    (hmin : ∀ ψ, shiftedPotential f b lam ξ m α φ ≤ shiftedPotential f b lam ξ m α ψ) :
    ∀ i, m i * Real.sin (φ i) = 0 := by
  apply weighted_sin_zero_of_gap_nonpos hm
  have hzero := hmin 0
  simp only [shiftedPotential, Pi.zero_apply, Real.cos_zero, Finset.sum_const_zero, sub_zero,
    hq, mul_one] at hzero
  have hdet := mul_le_mul_of_nonneg_left (Real.cos_le_one (ξ + (∑ i, α i) - ∑ i, φ i))
    (show 0 ≤ 2 * |lam| * f ^ 4 by positivity)
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  apply nonpos_of_mul_nonpos_right _ (show 0 < b * f ^ 2 by positivity)
  linarith only [hzero, hdet]

lemma one_sub_cos_add_le (x y : ℝ) :
    1 - Real.cos (x + y) ≤ 2 * (1 - Real.cos x) + 2 * (1 - Real.cos y) := by
  rw [Real.cos_add]
  linarith only [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y,
    sq_nonneg (Real.sin x - Real.sin y), sq_nonneg (2 - Real.cos x - Real.cos y)]

lemma one_sub_cos_three_le (φ : Fin 3 → ℝ) :
    1 - Real.cos (∑ i, φ i) ≤ 4 * ∑ i, (1 - Real.cos (φ i)) := by
  simp only [Fin.sum_univ_three]
  linarith only [one_sub_cos_add_le (φ 0) (φ 1),
    one_sub_cos_add_le (φ 0 + φ 1) (φ 2), Real.cos_le_one (φ 2)]

/-- For f = B₀ = mᵢ = 1, λ = 1/10, ξ = π and α = 0, the determinant's possible
gain is at most four fifths of the mass penalty. -/
lemma pi_potential_gap (φ : Fin 3 → ℝ) :
    (∑ i, (1 - Real.cos (φ i))) / 5 ≤
      shiftedPotential 1 1 (1 / 10) Real.pi 1 0 φ -
      shiftedPotential 1 1 (1 / 10) Real.pi 1 0 0 := by
  have h := one_sub_cos_three_le φ
  norm_num [shiftedPotential, Real.cos_pi_sub, Fin.sum_univ_three] at h ⊢
  linarith only [h]

/-- For f = B₀ = mᵢ = 1, λ = 1/10, ξ = π and α = 0, the origin minimizes
the potential and every global diagonal minimum has vanishing weighted sines.
Thus alignment modulo a full turn is unnecessary. -/
theorem pi_globalMin_counterexample :
    ¬ (∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = Real.pi) ∧
    (∀ ψ, shiftedPotential 1 1 (1 / 10) Real.pi 1 0 0 ≤
      shiftedPotential 1 1 (1 / 10) Real.pi 1 0 ψ) ∧
    (∀ φ, (∀ ψ, shiftedPotential 1 1 (1 / 10) Real.pi 1 0 φ ≤
      shiftedPotential 1 1 (1 / 10) Real.pi 1 0 ψ) →
      ∀ i, (1 : Fin 3 → ℝ) i * Real.sin (φ i) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.cos_eq_one_iff, Real.cos_pi]
    norm_num
  · intro ψ
    have hn : 0 ≤ ∑ i, (1 - Real.cos (ψ i)) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _)
    linarith only [hn, pi_potential_gap ψ]
  · intro φ hmin
    apply weighted_sin_zero_of_gap_nonpos (by simp)
    simp only [Pi.one_apply, one_mul]
    linarith only [hmin 0, pi_potential_gap φ]

/-- For f = B₀ = mᵢ = 1, λ = 1/2 and ξ = αᵢ = 0, the three right angles
solve the exact stationarity equations with common weighted sine one.
The origin has lower energy. -/
theorem aligned_stationary_nonzero :
    let φ : Fin 3 → ℝ := fun _ => Real.pi / 2
    let V := shiftedPotential 1 1 (1 / 2) 0 1 0
    (∀ i, deriv (fun t => V (Function.update φ i t)) (φ i) = 0) ∧
    (∀ i, (1 : Fin 3 → ℝ) i * Real.sin (φ i) = 1) ∧ V 0 < V φ := by
  have hphase : 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  refine ⟨(shiftedPotential_stationary_iff ..).mpr ?_, ?_, ?_⟩
  · intro i
    norm_num [Fin.sum_univ_three]
    rw [hphase, Real.sin_add_pi, Real.sin_pi_div_two, neg_neg]
  · simp
  · norm_num [shiftedPotential, Fin.sum_univ_three]
    linarith only [Real.cos_le_one (3 * (Real.pi / 2))]



section MassExpansion
open scoped Matrix.Norms.Operator ComplexConjugate


/-- Three-flavour complex matrices. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

/-- The diagonal angles are `φ - α`. With the anomaly switched off, the minus
sign converts the static potential of T001-96 into the mass Lagrangian. -/
def massLine (f b ξ : ℝ) (m α φ : Fin 3 → ℝ) (Φ : Mat3) (t : ℝ) : ℝ :=
  -matrixPotential f b 0 ξ (massMatrix m α)
    (vacuumMatrix (φ - α) * NormedSpace.exp (t • ((Complex.I / (f : ℂ)) • Φ)))

lemma trace_exp_iterated (A X : Mat3) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => (A * NormedSpace.exp (t • X)).trace.re) =
      fun t => (A * X ^ n * NormedSpace.exp (t • X)).trace.re := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    let L : Mat3 →L[ℝ] ℝ :=
      Complex.reCLM.comp (Matrix.traceLinearMap (Fin 3) ℝ ℂ).toContinuousLinearMap
    rw [pow_succ, ← mul_assoc A, mul_assoc (A * X ^ n)]
    exact (L.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_exp_smul_const' X t).const_mul (A * X ^ n))).deriv

lemma massLine_trace (f b ξ : ℝ) (m α φ : Fin 3 → ℝ) (Φ : Mat3) :
    massLine f b ξ m α φ Φ = fun t =>
      (((b * f ^ 2 : ℝ) • massMatrix m φ) *
        NormedSpace.exp (t • ((Complex.I / (f : ℂ)) • Φ))).trace.re := by
  have hm : massMatrix m α * vacuumMatrix (φ - α) = massMatrix m φ := by
    simp [massMatrix, vacuumMatrix, Matrix.diagonal_mul_diagonal, mul_assoc,
      ← unitPhase_add, add_sub_cancel]
  funext t
  simp only [massLine, matrixPotential, abs_zero, zero_mul, sub_zero, ← mul_assoc, hm,
    Matrix.trace_add, Matrix.trace_conjTranspose, Complex.add_re, Complex.star_def,
    Complex.conj_re, smul_mul_assoc, Matrix.trace_smul, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  norm_cast
  ring

/-- Reality of each diagonal moment, including off-diagonal charged fields. -/
lemma diagonal_moment_real (Φ : Mat3) (hΦ : Φ.IsHermitian) (n : ℕ) (i : Fin 3) :
    ((Φ ^ n) i i).im = 0 :=
  Complex.conj_eq_iff_im.mp ((hΦ.pow n).apply i i)

lemma weighted_trace_moment (f b : ℝ) (m φ : Fin 3 → ℝ)
    (Φ : Mat3) (hΦ : Φ.IsHermitian) (n : ℕ) :
    (((b * f ^ 2 : ℝ) • massMatrix m φ) * ((Complex.I / (f : ℂ)) • Φ) ^ n).trace.re =
      b * f ^ 2 / f ^ n * ∑ i, m i * (unitPhase (φ i) * Complex.I ^ n).re *
        ((Φ ^ n) i i).re := by
  rw [smul_pow, smul_mul_assoc, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.trace, Complex.re_sum,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, massMatrix, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul,
    div_pow, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, diagonal_moment_real Φ hΦ]
  ring

/-- Exact derivatives of the matrix exponential on a real line. -/
theorem massLine_iteratedDeriv (f b ξ : ℝ) (m α φ : Fin 3 → ℝ) (Φ : Mat3)
    (hΦ : Φ.IsHermitian) (n : ℕ) :
    iteratedDeriv n (massLine f b ξ m α φ Φ) 0 =
      b * f ^ 2 / f ^ n * ∑ i, m i * (unitPhase (φ i) * Complex.I ^ n).re *
        ((Φ ^ n) i i).re := by
  rw [massLine_trace, trace_exp_iterated]
  simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using
    weighted_trace_moment f b m φ Φ hΦ n

/-- Orders zero through three for the Lagrangian. In particular the linear and
cubic sine terms have opposite signs. Divide the last derivative by `3!`. -/
theorem massLine_expansion (f b ξ : ℝ) (hf : 0 < f) (m α φ : Fin 3 → ℝ)
    (Φ : Mat3) (hΦ : Φ.IsHermitian) :
    massLine f b ξ m α φ Φ 0 = b * f ^ 2 * ∑ i, m i * Real.cos (φ i) ∧
    iteratedDeriv 1 (massLine f b ξ m α φ Φ) 0 =
      -(b * f) * ∑ i, m i * Real.sin (φ i) * (Φ i i).re ∧
    iteratedDeriv 2 (massLine f b ξ m α φ Φ) 0 =
      -b * ∑ i, m i * Real.cos (φ i) * ((Φ ^ 2) i i).re ∧
    iteratedDeriv 3 (massLine f b ξ m α φ Φ) 0 =
      b / f * ∑ i, m i * Real.sin (φ i) * ((Φ ^ 3) i i).re := by
  have h := massLine_iteratedDeriv f b ξ m α φ Φ hΦ
  have him (x : ℝ) : (unitPhase x).im = Real.sin x := Complex.exp_ofReal_mul_I_im _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [unitPhase_re] using h 0
  · rw [h 1]
    simp only [pow_one, Complex.mul_I_re, him, mul_neg, neg_mul, Finset.sum_neg_distrib]
    field_simp
  · rw [h 2]
    simp only [Complex.I_sq, mul_neg, mul_one, Complex.neg_re, unitPhase_re, neg_mul,
      Finset.sum_neg_distrib]
    field_simp
  · rw [h 3]
    simp only [Complex.I_pow_three, mul_neg, Complex.neg_re, Complex.mul_I_re, him, neg_neg]
    field_simp


/-- π⁰, η and η′ are real. In L1630–1637, π⁻, K⁻ and the antikaon K̄⁰ are
complex conjugates of the independent fields π⁺, K⁺ and K⁰. -/
def mesons (z η η' : ℝ) (p k k₀ : ℂ) : Mat3 :=
  let q := η / Real.sqrt 3 + Real.sqrt (2 / 3) * η'
  let r := -(2 * η / Real.sqrt 3) + Real.sqrt (2 / 3) * η'
  let a := (Real.sqrt 2 : ℂ)
  !![↑(z + q), a * p, a * k;
     a * conj p, ↑(-z + q), a * k₀;
     a * conj k, a * conj k₀, ↑r]

theorem mesons_hermitian (z η η' : ℝ) (p k k₀ : ℂ) :
    (mesons z η η' p k k₀).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [mesons]

/-- The degree-three Taylor term in the real fields. -/
def massCubic (f b ξ : ℝ) (m α φ : Fin 3 → ℝ) (Φ : Mat3) : ℝ :=
  iteratedDeriv 3 (massLine f b ξ m α φ Φ) 0 / 6

lemma massCubic_eq (f b ξ : ℝ) (hf : 0 < f) (m α φ : Fin 3 → ℝ) (Φ : Mat3)
    (hΦ : Φ.IsHermitian) :
    massCubic f b ξ m α φ Φ =
      b / (6 * f) * ∑ i, m i * Real.sin (φ i) * ((Φ ^ 3) i i).re := by
  rw [massCubic, (massLine_expansion f b ξ hf m α φ Φ hΦ).2.2.2]
  ring

/-- Only pion and isosinglet coordinates can occur in a monomial of degree
three with two pions and one isosinglet. Set the other fields to zero, take
the even part in the pions and subtract its constant part. -/
def pionCubic (f b ξ : ℝ) (m α φ : Fin 3 → ℝ) (z η η' : ℝ) (p : ℂ) : ℝ :=
  let F := massCubic f b ξ m α φ
  (F (mesons z η η' p 0 0) + F (mesons (-z) η η' (-p) 0 0)) / 2 -
    F (mesons 0 η η' 0 0 0)


set_option maxHeartbeats 800000 in
/-- The even pion part of the cubed matrix after subtracting the pion-free
piece. Keeping the kaons arbitrary checks that no kaon term survives. -/
lemma mesons_cube_diagonal (z η η' : ℝ) (p k k₀ : ℂ) (i : Fin 3) :
    let d := fun x w => ((mesons x η η' w k k₀) ^ 3) i i
    (d z p + d (-z) (-p)) / 2 - d 0 0 =
      if i = 2 then (0 : ℂ) else
        ↑(3 * (η / Real.sqrt 3 + Real.sqrt (2 / 3) * η') * (z ^ 2 + 2 * Complex.normSq p) : ℝ) := by
  let q := η / Real.sqrt 3 + Real.sqrt (2 / 3) * η'
  have hc : ((3 * q * (z ^ 2 + 2 * Complex.normSq p) : ℝ) : ℂ) =
      3 * ↑q * ((z : ℂ) ^ 2 + (Real.sqrt 2 : ℂ) ^ 2 * (p * conj p)) := by
    rw [Complex.mul_conj, ← Complex.ofReal_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    rfl
  dsimp only
  rw [hc]
  fin_cases i <;>
    simp [mesons, q, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring


/-- Projection from the full L1630–1637 matrix, before imposing stationarity.
Even projection in the pions removes odd pion degrees, and the subtraction
removes degree zero. The surviving expression is real and linear in η, η′. -/
theorem pionCubic_full (f b ξ : ℝ) (hf : 0 < f) (m α φ : Fin 3 → ℝ)
    (z η η' : ℝ) (p k k₀ : ℂ) :
    let F := fun x w => massCubic f b ξ m α φ (mesons x η η' w k k₀)
    (F z p + F (-z) (-p)) / 2 - F 0 0 =
      b / (2 * f) * (m 0 * Real.sin (φ 0) + m 1 * Real.sin (φ 1)) *
        (η / Real.sqrt 3 + Real.sqrt (2 / 3) * η') * (z ^ 2 + 2 * Complex.normSq p) := by
  let d := fun x w (i : Fin 3) => (((mesons x η η' w k k₀) ^ 3) i i).re
  let v := 3 * (η / Real.sqrt 3 + Real.sqrt (2 / 3) * η') * (z ^ 2 + 2 * Complex.normSq p)
  have div2 (x : ℂ) : (x / 2).re = x.re / 2 := by simp
  have hd (i : Fin 3) :
      (d z p i + d (-z) (-p) i) / 2 - d 0 0 i = if i = 2 then 0 else v := by
    simpa only [d, v, Complex.sub_re, div2, Complex.add_re, apply_ite Complex.re,
      Complex.zero_re, Complex.ofReal_re] using
      congrArg Complex.re (mesons_cube_diagonal z η η' p k k₀ i)
  have hsum :
      (∑ i, m i * Real.sin (φ i) * ((d z p i + d (-z) (-p) i) / 2 - d 0 0 i)) =
        (m 0 * Real.sin (φ 0) + m 1 * Real.sin (φ 1)) * v := by
    simp [hd, Fin.sum_univ_three, add_mul]
  simp only [massCubic_eq f b ξ hf m α φ _ (mesons_hermitian ..)]
  calc
    _ = b / (6 * f) *
        ∑ i, m i * Real.sin (φ i) * ((d z p i + d (-z) (-p) i) / 2 - d 0 0 i) := by
          simp only [d, mul_sub, ← mul_div_assoc, mul_add, Finset.sum_sub_distrib,
            ← Finset.sum_div, Finset.sum_add_distrib]
    _ = _ := by rw [hsum]; unfold v; ring

/-- All four η(′)ππ terms, allowing unequal light-flavour weights. -/
theorem pionCubic_eq (f b ξ : ℝ) (hf : 0 < f) (m α φ : Fin 3 → ℝ)
    (z η η' : ℝ) (p : ℂ) :
    pionCubic f b ξ m α φ z η η' p =
      b / (2 * f) * (m 0 * Real.sin (φ 0) + m 1 * Real.sin (φ 1)) *
        (η / Real.sqrt 3 + Real.sqrt (2 / 3) * η') * (z ^ 2 + 2 * Complex.normSq p) :=
  pionCubic_full f b ξ hf m α φ z η η' p 0 0

/-- Exact common-weight specialization. The charged product is π⁺π⁻ = |π⁺|². -/
theorem pionCubic_stationary (f b ξ : ℝ) (hf : 0 < f) (m α φ : Fin 3 → ℝ)
    (C : ℝ) (h : ∀ i, m i * Real.sin (φ i) = C) (z η η' : ℝ) (p : ℂ) :
    pionCubic f b ξ m α φ z η η' p =
      b * C / f * (η / Real.sqrt 3 + Real.sqrt (2 / 3) * η') *
        (z ^ 2 + 2 * Complex.normSq p) := by
  rw [pionCubic_eq f b ξ hf, h 0, h 1]
  ring

end MassExpansion

section Nucleon

open LeanHEP.Topics.StrongCP.NucleonSpurion LeanHEP.Topics.StrongCP.ChiralProjectors
open LeanHEP.Topics.StrongCP.Extensions.T001_96
open Matrix
open scoped Matrix.Norms.Operator

/-! ### Scalar nucleon operator (Ai:2020ptm, CPlimits.tex L1689–1694)

We test the two spurions of T001-35 with the Weyl realization of T001-47.
Take Hermitian `Φ` and the diagonal unitary half-angle matrix `W`.
For the right fluctuation `U = U₀ exp(i t Φ/f)`, set `W² = U₀`, `P = W Φ W†`,
`v = exp(i t P/(2f))`. The **two** rotations `N = T(W) T(v) 𝒩` first move the
vacuum to the identity and then split the fluctuation. In general `W v` is
not a square root of `U`. The matrix between the redefined fields is in the
`P` basis. A constant vector rephasing returns it to the `Φ` basis.
-/

/-- Diagonal vacuum square root and effective mass after the first rotation.
The shifted angles are `φᵢ = θᵢ + αᵢ`. -/
theorem nucleon_vacuum_rotation (m α θ : Fin 3 → ℝ) :
    let W := vacuumMatrix (fun i => θ i / 2)
    Wᴴ * W = 1 ∧ W * W = vacuumMatrix θ ∧
      W * massMatrix m α * W = massMatrix m (fun i => θ i + α i) := by
  intro W
  refine ⟨?_, ?_, ?_⟩
  · simp only [W, vacuumMatrix, diagonal_conjTranspose, diagonal_mul_diagonal,
      Pi.star_apply, Complex.star_def, Complex.conj_mul', unitPhase,
      Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow, diagonal_one]
  · simp [W, vacuumMatrix, diagonal_mul_diagonal, ← unitPhase_add]
  · simp only [W, vacuumMatrix, massMatrix, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [show θ i + α i = θ i / 2 + α i + θ i / 2 by ring, unitPhase_add, unitPhase_add]
    ring

/-- Symmetric placement of the fluctuation requires rotating the charged fields.
The equality holds for all amplitudes, including noncommuting `W` and `Φ`. -/
theorem nucleon_vacuum_chart (W Φ : Matrix (Fin 3) (Fin 3) ℂ) (hW : Wᴴ * W = 1)
    (hΦ : Φᴴ = Φ) (t : ℝ) (z : ℂ) :
    let P := W * Φ * Wᴴ
    Pᴴ = P ∧ Wᴴ * P * W = Φ ∧
      W * NormedSpace.exp (t • (z • P)) * W =
        W * W * NormedSpace.exp (t • (z • Φ)) := by
  intro P
  have hW' := mul_eq_one_comm.mp hW
  have hu : IsUnit W := ⟨⟨W, Wᴴ, hW', hW⟩, rfl⟩
  refine ⟨by simp [P, hΦ, Matrix.mul_assoc], ?_, ?_⟩
  · rw [show Wᴴ * P * W = (Wᴴ * W) * Φ * (Wᴴ * W) by simp only [P, Matrix.mul_assoc],
      hW, Matrix.one_mul, Matrix.mul_one]
  · have he := Matrix.exp_conj W (t • (z • Φ)) hu
    rw [Matrix.inv_eq_left_inv hW] at he
    simp only [Matrix.mul_smul, Matrix.smul_mul] at he
    unfold P
    rw [he]
    simp only [Matrix.mul_assoc, hW, Matrix.mul_one]

/-- First vacuum rotation of the `c₂` term for a general fluctuation `V`. -/
theorem nucleon_c2_vacuum (W M V : Matrix (Fin 3) (Fin 3) ℂ) (hW : Wᴴ * W = 1) :
    redef W (c2Pair M (W * V * W)) = c2Pair (W * M * W) V := by
  have hW' := mul_eq_one_comm.mp hW
  have hl (A : Matrix (Fin 3) (Fin 3) ℂ) : Wᴴ * (W * A) = A := by
    rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hr (A : Matrix (Fin 3) (Fin 3) ℂ) : W * (Wᴴ * A) = A := by
    rw [← Matrix.mul_assoc, hW', Matrix.one_mul]
  simp only [redef, c2Pair, conjTranspose_mul, Matrix.mul_assoc,
    hW, hW', Matrix.mul_one, hl, hr]

/-- Exact transformed bilinears with `U = W v² W` and `N = T(W) T(v) 𝒩`.
For unitary W and v the two terms have interchanged left and right kernels. -/
theorem nucleon_vacuum_bilinears (W M v : Matrix (Fin 3) (Fin 3) ℂ)
    (hW : Wᴴ * W = 1) (hv : vᴴ * v = 1) (N : Fin 4 × Fin 3 → ℂ) :
    let Nold := redefOp PL4 PR4 W *ᵥ (redefOp PL4 PR4 v *ᵥ N)
    let X := v * (W * M * W) * v
    bilin (metric G4) (chiralOp PL4 PR4 (c1Pair M)) Nold =
        bilin (metric G4) (chiralOp PL4 PR4 ⟨Xᴴ, X⟩) N ∧
      bilin (metric G4) (chiralOp PL4 PR4 (c2Pair M (W * (v * v) * W))) Nold =
        bilin (metric G4) (chiralOp PL4 PR4 ⟨X, Xᴴ⟩) N := by
  intro Nold X
  unfold Nold X
  constructor
  · rw [weyl_transformed_bilinear, weyl_transformed_bilinear,
      show redef W (c1Pair M) = c1Pair (W * M * W) from redef_c1 M, redef_c1]
  · rw [weyl_transformed_bilinear, weyl_transformed_bilinear, nucleon_c2_vacuum W M _ hW,
      redef_c2 hv (mul_eq_one_comm.mp hv)]

/-- Half the fluctuation in the vacuum-aligned basis. -/
def nucleonHalf (f : ℝ) (P : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) :=
  NormedSpace.exp (t • ((Complex.I / (2 * (f : ℂ))) • P))

/-- For Hermitian P the half fluctuation is unitary and squares to the full fluctuation. -/
theorem nucleon_half_spec (f : ℝ) (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᴴ = P) (t : ℝ) :
    (nucleonHalf f P t)ᴴ * nucleonHalf f P t = 1 ∧
      nucleonHalf f P t * nucleonHalf f P t =
        NormedSpace.exp (t • ((Complex.I / (f : ℂ)) • P)) := by
  let A := (Complex.I / (2 * (f : ℂ))) • P
  have ha : (t • A)ᴴ = -(t • A) := by
    simp [A, conjTranspose_smul, hP, neg_div]
  unfold nucleonHalf
  constructor
  · rw [← Matrix.exp_conjTranspose, ha,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • A)).neg_left,
      neg_add_cancel, NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← smul_add, ← add_smul,
      show Complex.I / (2 * (f : ℂ)) + Complex.I / (2 * (f : ℂ)) =
        Complex.I / (f : ℂ) by ring]

/-- With the Lagrangian signs `−c₁`, `−c₂` of T001-35, define `c₊ = 2(c₁+c₂)`.
This identifies the normalization of a free EFT parameter. -/
theorem nucleon_scalar_normalization (c₁ c₂ : ℝ) (M v : Matrix (Fin 3) (Fin 3) ℂ)
    (hv : vᴴ * v = 1) :
    (-(c₁ : ℂ)) • scalarPart (redef v (c1Pair M)) +
      (-(c₂ : ℂ)) • scalarPart (redef v (c2Pair M (v * v))) =
      (-((2 * (c₁ + c₂) : ℝ) : ℂ) / 2) • scalarPart (redef v (c1Pair M)) := by
  rw [← scalarPart_c1_eq_c2 hv (mul_eq_one_comm.mp hv), ← add_smul]
  congr 1
  push_cast
  ring

/-- At angular stationarity the anti-Hermitian mass part is proportional
to the identity. No division by a quark mass is used. -/
theorem nucleon_mass_difference (m φ : Fin 3 → ℝ) (C : ℝ)
    (hC : ∀ i, m i * Real.sin (φ i) = C) :
    massMatrix m φ - (massMatrix m φ)ᴴ =
      (2 * (C : ℂ) * Complex.I) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  simp only [massMatrix, diagonal_conjTranspose, diagonal_sub]
  rw [← diagonal_one, ← diagonal_smul]
  congr 1
  funext i
  simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [Complex.ext_iff]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, unitPhase, Complex.exp_ofReal_mul_I_im]
  rw [hC i]
  constructor <;> ring

/-- The two derivatives contribute the anticommutator with `M − M†`. -/
theorem nucleon_pair_deriv (A M : Matrix (Fin 3) (Fin 3) ℂ) (ha : Aᴴ = -A) :
    HasDerivAt (fun t : ℝ => scalarPart (redef (NormedSpace.exp (t • A)) (c1Pair M)))
      ((1 / 2 : ℂ) • (A * (M - Mᴴ) + (M - Mᴴ) * A)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A)) A 0 := by
    simpa using! hasDerivAt_exp_smul_const A (0 : ℝ)
  have hc : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • A))ᴴ) (-A) 0 := by
    simp only [← Matrix.exp_conjTranspose, conjTranspose_smul, star_trivial, ha]
    simpa using! hasDerivAt_exp_smul_const (-A) (0 : ℝ)
  have hl := (hc.mul_const Mᴴ).fun_mul hc
  have hr := (hd.mul_const M).fun_mul hd
  refine ((hl.fun_add hr).fun_const_smul (1 / 2 : ℂ)).congr_deriv ?_
  simp only [zero_smul, NormedSpace.exp_zero, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, neg_mul, mul_neg]
  congr 1
  abel

/-- Scalar matrix multiplying the redefined bilinear at first order in the
meson fields (Ai:2020ptm, CPlimits.tex L1690–1693). Here `C` is the exact
common sine-weighted mass. For positive masses, the constrained linear
approximation (LIMIT-08) replaces it by `m̃ (ξ + ∑ αᵢ)`. No EDM or value of `c₊` is inferred. -/
theorem nucleon_scalar_linear (f cPlus C : ℝ) (hf : 0 < f) (m φ : Fin 3 → ℝ)
    (hC : ∀ i, m i * Real.sin (φ i) = C)
    (P : Matrix (Fin 3) (Fin 3) ℂ) (hP : Pᴴ = P) :
    HasDerivAt (fun t : ℝ => (-(cPlus : ℂ) / 2) •
      scalarPart (redef (nucleonHalf f P t) (c1Pair (massMatrix m φ))))
      (((cPlus * C / (2 * f) : ℝ) : ℂ) • P) 0 := by
  let A := (Complex.I / (2 * (f : ℂ))) • P
  have ha : Aᴴ = -A := by simp [A, conjTranspose_smul, hP, neg_div]
  refine ((nucleon_pair_deriv A (massMatrix m φ) ha).fun_const_smul
    (-(cPlus : ℂ) / 2)).congr_deriv ?_
  rw [nucleon_mass_difference m φ C hC, Matrix.mul_smul, Matrix.smul_mul _ 1 A,
    Matrix.mul_one, Matrix.one_mul, ← add_smul]
  simp only [A, smul_smul]
  congr 1
  push_cast
  have hf' : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf.ne'
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- A direct root of the *whole* field, as in the two-flavour first-order
formula of T001-35, need not give the same coefficient. Here `W = diag(1,i)`,
the Sylvester denominator is nonzero and both aligned masses have imaginary
part `1`. The unweighted scalar multiplier is `−1/2` instead of `−1` for `f = 1`.
This tests the common-imaginary-part condition alone, without asserting a minimum. -/
theorem nucleon_direct_root_test (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : Pᴴ = P) :
    let b := Complex.I
    let x := 1 + b
    let y := -2 - b
    star b * b = 1 ∧ 1 + b ≠ 0 ∧ x.im = 1 ∧ (b * y * b).im = 1 ∧
      (Kcoef 1 b x y).re = -1 / 2 ∧
      scalarPart ⟨(dX 1 b x y P)ᴴ, dX 1 b x y P⟩ 0 1 = (-1 / 2 : ℂ) * P 0 1 := by
  intro b x y
  have hk : (Kcoef 1 b x y).re = -1 / 2 := by
    norm_num [Kcoef, x, y, b, Complex.div_re, Complex.normSq_apply]
  rw [scalar_offDiag _ _ _ _ P hP, hk]
  norm_num [x, y, b, Complex.ext_iff]

end Nucleon


/-! ## Vanishing of the couplings and the printed phase -/

/-- With zero weighted sines both odd orders of the mass Lagrangian
through degree three vanish for every Hermitian field. -/
theorem odd_mass_zero {f : ℝ} (hf : 0 < f) (b ξ : ℝ) (m α φ : Triple)
    (hs : ∀ i, m i * Real.sin (φ i) = 0) (Φ : Mat3) (hΦ : Φ.IsHermitian) :
    iteratedDeriv 1 (massLine f b ξ m α φ Φ) 0 = 0 ∧
    iteratedDeriv 3 (massLine f b ξ m α φ Φ) 0 = 0 := by
  obtain ⟨_, h₁, _, h₃⟩ := massLine_expansion f b ξ hf m α φ Φ hΦ
  simp [h₁, h₃, hs]

/-- For f, B₀ > 0 the common weight vanishes exactly when the two-pion polynomial
vanishes identically in its fields. A single neutral test detects it. -/
theorem pion_zero_iff {f b : ℝ} (hf : 0 < f) (hb : 0 < b)
    (ξ : ℝ) (m α φ : Triple) (C : ℝ) (hs : ∀ i, m i * Real.sin (φ i) = C) :
    (∀ z η η' p, pionCubic f b ξ m α φ z η η' p = 0) ↔ C = 0 := by
  constructor
  · intro h
    have he := h 1 (Real.sqrt 3) 0 0
    rw [pionCubic_stationary f b ξ hf m α φ C hs] at he
    simpa [div_self (by positivity : Real.sqrt 3 ≠ 0), hf.ne', hb.ne'] using he
  · intro h z η η' p
    rw [pionCubic_stationary f b ξ hf m α φ C hs, h]
    ring

/-- At a local angular minimum this is the exact residual-angle test,
including zero anomaly coupling. -/
theorem minimum_pion_iff {f b lam ξ : ℝ} {m α φ : Triple}
    (hf : 0 < f) (hb : 0 < b) (h : IsLocalMin (shiftedPotential f b lam ξ m α) φ) :
    (∀ z η η' p, pionCubic f b ξ m α φ z η η' p = 0) ↔
      lam = 0 ∨ Real.sin (ξ + (∑ i, α i) - ∑ i, φ i) = 0 :=
  (pion_zero_iff hf hb ξ m α φ _ (common_at_min hf hb h)).trans
    (common_zero_iff hf hb lam ξ α φ)

/-- For f, B₀ > 0 and nonnegative masses, q ∈ 2πℤ suffices at global diagonal minima.
No assumption of a unique minimizer is required. -/
theorem aligned_pion_zero {f b lam ξ : ℝ} {m α φ : Triple}
    (hf : 0 < f) (hb : 0 < b) (hm : ∀ i, 0 ≤ m i)
    (hq : ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = ξ + ∑ i, α i)
    (hmin : ∀ ψ, shiftedPotential f b lam ξ m α φ ≤ shiftedPotential f b lam ξ m α ψ) :
    ∀ z η η' p, pionCubic f b ξ m α φ z η η' p = 0 :=
  (pion_zero_iff hf hb ξ m α φ 0
    (weighted_sin_zero_of_aligned_globalMin hf hb hm (by
      obtain ⟨n, hn⟩ := hq
      rw [← hn, Real.cos_int_mul_two_pi]) hmin)).mpr rfl

/-- The nonzero η′ coefficient in the mass Lagrangian is real.
Multiplication by −i on L1685 changes it whenever the common weight is nonzero. -/
theorem printed_phase_mismatch {f b C : ℝ} (hf : 0 < f) (hb : 0 < b) (hc : C ≠ 0) :
    let a := Real.sqrt (2 / 3) * b * C / f
    (a : ℂ) ≠ -Complex.I * (a : ℂ) := by
  intro a he
  have hn : a ≠ 0 := by unfold a; positivity
  apply hn
  simpa using congrArg Complex.re he

/-- Both meson coefficients use the same common weight. The third is the scalar
nucleon coefficient in the specified symmetric chart. -/
def couplings (f b cPlus C : ℝ) : ℝ × ℝ × ℝ :=
  (b * C / f / Real.sqrt 3, b * C / f * Real.sqrt (2/3), cPlus * C / (2*f))

theorem couplings_zero_iff {f b : ℝ} (hf : 0 < f) (hb : 0 < b) (cPlus C : ℝ) :
    couplings f b cPlus C = 0 ↔ C = 0 := by
  constructor
  · intro h
    have h₁ : b * C / f / Real.sqrt 3 = 0 := congrArg Prod.fst h
    simpa [hf.ne', hb.ne', (by positivity : Real.sqrt 3 ≠ 0)] using h₁
  · rintro rfl
    change couplings f b cPlus 0 = (0, 0, 0)
    simp [couplings]

theorem nucleon_coefficient_zero_iff {f : ℝ} (hf : 0 < f) (cPlus C : ℝ) :
    cPlus * C / (2 * f) = 0 ↔ cPlus = 0 ∨ C = 0 := by
  simp [hf.ne']

/-- For positive masses and finite k ≥ 0 the common linear weight is
response m k q. Its strong-coupling limit gives the constrained coefficients. -/
theorem linear_couplings {m : Triple} (hm : ∀ i, 0 < m i) (f b cPlus q : ℝ) :
    Tendsto (fun k => couplings f b cPlus (response m k q)) atTop
      (𝓝 (couplings f b cPlus (reduced m * q))) := by
  have hc : Continuous (couplings f b cPlus) := by
    unfold couplings
    fun_prop
  exact (hc.tendsto _).comp (strong_limit hm q)


def linear_solution_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-30"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_104.linear_solution"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1663
    lineEnd := 1678
    latexLabel := some "mphi"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-11"]
  validityLimits := ["Ai:2020ptm#LIMIT-08"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def massLine_expansion_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-29"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_104.massLine_expansion"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1630
    lineEnd := 1642
  }
  assumptions := ["Ai:2020ptm#ASSUMP-11"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def pionCubic_stationary_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-31"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_104.pionCubic_stationary"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1683
    lineEnd := 1686
  }
  assumptions := ["Ai:2020ptm#ASSUMP-11"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def nucleon_scalar_linear_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-31"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_104.nucleon_scalar_linear"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1690
    lineEnd := 1693
    latexLabel := some "EFT:CPV:nucleons"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-11"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def aligned_pion_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_104.aligned_pion_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1652
    lineEnd := 1652
  }
  assumptions := ["Ai:2020ptm#ASSUMP-11"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_104
