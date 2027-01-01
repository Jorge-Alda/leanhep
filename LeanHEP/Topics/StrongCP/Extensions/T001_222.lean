/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_205
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The cubic singlet–pion interaction for two and three flavours

Ai:2024cnp, arXiv:2404.16026v2, `cpconservation.tex` lines 773–779 and 864–885.
We use the sign of the mass term in EQ-73 and the exponential with positive
imaginary argument. We normalize the isosinglet and pion generators by Tr(T²) = 2. We absorb the diagonal vacuum phases into the mass entries. On the aligned
branch the imaginary parts of those entries are equal.

We compute the term of degree three in the matrix exponential and retain the
coefficient of one singlet and two pions. For positive quark masses and first-order
vacuum alignment we minimize the quadratic energy in the flavour phases at fixed total phase.
Its minimizing allocation fixes the common imaginary mass. For B > 0 and f > 0 the mass potential
has this same quadratic minimum. Once the aligned branch is specified, the
coefficient quotient applies algebraically to either sign of nonzero B.
At zero angle the two coefficients vanish, and their derivatives can be compared.
The two theories have the same up and down masses, total angle, mass coupling and decay constant.

The comparison concerns the chiral mass operator with all other meson fields
set to zero. The heavy-strange limit is a limit of the resulting coefficient
formula with the three-flavour singlet normalization held fixed.

Signed by @arossia94 | model: gpt-6.2-astra | effort: ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_222

noncomputable section

open Filter Matrix
open scoped Matrix Topology

/-- Homogeneous term of order `r` in the matrix exponential. -/
noncomputable def matrixExpTerm {n : ℕ} (r : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ) :=
  NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ) r (fun _ => Y)

/-- Conjugate transposition of the exponential reverses the sign of its
imaginary scalar when the matrix is Hermitian. -/
theorem exp_smul_conjTranspose {n : ℕ} (f : ℝ) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : X.IsHermitian) :
    (NormedSpace.exp ((Complex.I / (f : ℂ)) • X))ᴴ =
      NormedSpace.exp ((-Complex.I / (f : ℂ)) • X) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hX.eq]
  simp

/-- The order-`r` contribution from the two exponential branches. -/
noncomputable def massTraceTerm {n : ℕ} (B f : ℝ) (d : Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) : ℂ :=
  (B : ℂ) * (f : ℂ)^2 / 2 * Matrix.trace
    (Matrix.diagonal d * matrixExpTerm r ((Complex.I / (f : ℂ)) • X) +
      matrixExpTerm r ((-Complex.I / (f : ℂ)) • X) * (Matrix.diagonal d)ᴴ)

/-- For f ≠ 0, a common imaginary part of the diagonal entries gives a universal
coefficient multiplying the cubic trace. -/
theorem massTraceTerm_three {n : ℕ} (B f k : ℝ) (hf : f ≠ 0) (d : Fin n → ℂ)
    (him : ∀ i, (d i).im = k) (X : Matrix (Fin n) (Fin n) ℂ) :
    massTraceTerm B f d X 3 =
      (B : ℂ) * (k : ℂ) / (6 * (f : ℂ)) * Matrix.trace (X ^ 3) := by
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf
  unfold massTraceTerm matrixExpTerm
  simp only [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul,
    Matrix.diagonal_conjTranspose, Matrix.trace, Matrix.diag_apply,
    Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, Pi.star_apply, Complex.star_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hid := Complex.sub_conj (d i)
  rw [him i, Complex.ofReal_mul, Complex.ofReal_ofNat] at hid
  norm_num [Nat.factorial, div_pow, Complex.I_pow_three]
  field_simp [hf']
  linear_combination (norm := (ring_nf; simp [Complex.I_sq]))
    -(B : ℂ) * (X ^ 3) i i * Complex.I * hid

/-- Positive singlet entry in the convention Tr(T²) = 2. -/
def singlet3 : ℝ := Real.sqrt (2 / 3)

theorem singlet_canonical :
    Matrix.trace ((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ 2) = 2 ∧
    Matrix.trace ((singlet3 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2) = 2 := by
  have h : singlet3 ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  simp [smul_pow, h, Matrix.trace_one, Fintype.card_fin]

/-- The nonstrange pion block. The entries `u,v` include the conventional
factor √2 multiplying each charged field. For real e,z and v equal to the conjugate of u the field is Hermitian. -/
def phi2 (e z u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![e + z, u; v, e - z]

/-- The same pion block in three flavours, with only the singlet on the strange entry. -/
def phi3 (e z u v : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a := (singlet3 : ℂ) * e
  !![a + z, u, 0; v, a - z, 0; 0, 0, a]

theorem trace_phi2_cube (e z u v : ℂ) :
    Matrix.trace (phi2 e z u v ^ 3) = 2 * e ^ 3 + 6 * e * (z ^ 2 + u * v) := by
  simp [phi2, pow_succ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem trace_phi3_cube (e z u v : ℂ) :
    Matrix.trace (phi3 e z u v ^ 3) =
      3 * ((singlet3 : ℂ) * e) ^ 3 + 6 * singlet3 * e * (z ^ 2 + u * v) := by
  simp [phi3, pow_succ, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Mixed-channel coefficient for one singlet and two pions, with diagonal
singlet entry `s` and common imaginary mass `k`. -/
def mixedCoeff (B f k s : ℝ) : ℝ := B * k * s / f

/-- Both traces separate the pure singlet cubic from the mixed channel. -/
theorem pion_channel (B f k : ℝ) (e z u v : ℂ) :
    (B * k / (6 * f) : ℝ) * Matrix.trace (phi2 e z u v ^ 3) =
      (B * k / (6 * f) : ℝ) * (2 * e ^ 3) +
        (mixedCoeff B f k 1 : ℂ) * e * (z ^ 2 + u * v) ∧
    (B * k / (6 * f) : ℝ) * Matrix.trace (phi3 e z u v ^ 3) =
      (B * k / (6 * f) : ℝ) * (3 * ((singlet3 : ℂ) * e) ^ 3) +
        (mixedCoeff B f k singlet3 : ℂ) * e * (z ^ 2 + u * v) := by
  rw [trace_phi2_cube, trace_phi3_cube]
  push_cast [mixedCoeff]
  constructor <;> ring

/-- The diagonal entry m exp(i α) through first order at the aligned phase
α = k/m. Its imaginary part is k for nonzero mass. -/
def alignedMass (m k : ℝ) : ℂ :=
  (m : ℂ) * (1 + Complex.I * ((k / m : ℝ) : ℂ))

/-- Cubic trace for f ≠ 0 and positive diagonal masses with first-order phases k/m.
For positive reciprocal sum, `minimizing_phases` gives the constrained minimum. -/
theorem aligned_mass_cubic {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (t B f : ℝ) (hf : f ≠ 0) (X : Matrix (Fin n) (Fin n) ℂ) :
    let k := (∑ i, (m i)⁻¹)⁻¹ * t
    massTraceTerm B f (fun i => alignedMass (m i) k) X 3 =
      (B : ℂ) * (k : ℂ) / (6 * (f : ℂ)) * Matrix.trace (X ^ 3) := by
  dsimp only
  apply massTraceTerm_three B f _ hf
  intro i
  simp only [alignedMass, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.one_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_add, add_zero]
  field_simp [(hm i).ne']

/-- Charged entries in the pion block of EQ-73. -/
def chargedEntry (p : ℂ) : ℂ := (Real.sqrt 2 : ℂ) * p

theorem charged_product (p m : ℂ) : chargedEntry p * chargedEntry m = 2 * p * m := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold chargedEntry
  linear_combination (p * m) * h

/-- For f ≠ 0, the cubic contribution of the mass term on the two pion blocks. The diagonal masses
can have different common imaginary parts in the two theories. For physical fields
`e,z` are real and `m` is the conjugate of `p`. The polynomial identity extends to
independent complex arguments. The last summand in each line is the EQ-73 channel. -/
theorem mass_term_pion_channels (B f k₂ k₃ : ℝ) (hf : f ≠ 0)
    (d₂ : Fin 2 → ℂ) (d₃ : Fin 3 → ℂ)
    (h₂ : ∀ i, (d₂ i).im = k₂) (h₃ : ∀ i, (d₃ i).im = k₃) (e z p m : ℂ) :
    massTraceTerm B f d₂ (phi2 e z (chargedEntry p) (chargedEntry m)) 3 =
      (B * k₂ / (6 * f) : ℝ) * (2 * e ^ 3) +
        (mixedCoeff B f k₂ 1 : ℂ) * e * (z ^ 2 + 2 * p * m) ∧
    massTraceTerm B f d₃ (phi3 e z (chargedEntry p) (chargedEntry m)) 3 =
      (B * k₃ / (6 * f) : ℝ) * (3 * ((singlet3 : ℂ) * e) ^ 3) +
        (mixedCoeff B f k₃ singlet3 : ℂ) * e * (z ^ 2 + 2 * p * m) := by
  rw [massTraceTerm_three B f k₂ hf d₂ h₂, massTraceTerm_three B f k₃ hf d₃ h₃]
  constructor
  · simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, charged_product]
      using (pion_channel B f k₂ e z (chargedEntry p) (chargedEntry m)).1
  · simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, charged_product]
      using (pion_channel B f k₃ e z (chargedEntry p) (chargedEntry m)).2

/-- On a differentiable branch through zero, the slope of each imaginary mass
is the mass times the phase slope. -/
theorem imaginary_mass_deriv {α : ℝ → ℝ} {a : ℝ} (m : ℝ)
    (hz : α 0 = 0) (hα : HasDerivAt α a 0) :
    HasDerivAt (fun t => m * Real.sin (α t)) (m * a) 0 := by
  simpa [hz] using ((Real.hasDerivAt_sin _).comp 0 hα).const_mul m

/-- At fixed total phase the linearized alignment conditions express the change in
quadratic energy as a mass-weighted sum of squared phase differences. -/
theorem phase_cost_difference {n : ℕ} (m x y : Fin n → ℝ) (k : ℝ)
    (hx : ∀ i, m i * x i = k) (hs : ∑ i, y i = ∑ i, x i) :
    (∑ i, m i * y i ^ 2) - (∑ i, m i * x i ^ 2) =
      ∑ i, m i * (y i - x i) ^ 2 := by
  have h (i : Fin n) : m i * y i ^ 2 =
      m i * x i ^ 2 + m i * (y i - x i) ^ 2 + (2 * k) * (y i - x i) := by
    rw [← hx i]
    ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hs,
    sub_self, mul_zero, add_zero, add_sub_cancel_left]

/-- With the sign B > 0 in the mass potential and f > 0, alignment minimizes
its quadratic energy at fixed angle for positive masses. -/
theorem quadratic_mass_energy_min {n : ℕ} (m x y : Fin n → ℝ) (k B f : ℝ)
    (hm : ∀ i, 0 < m i) (hB : 0 < B) (hf : 0 < f)
    (hx : ∀ i, m i * x i = k) (hs : ∑ i, y i = ∑ i, x i) :
    B * f ^ 2 / 2 * (∑ i, m i * x i ^ 2) ≤ B * f ^ 2 / 2 * ∑ i, m i * y i ^ 2 := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_nonneg.mp
  rw [phase_cost_difference m x y k hx hs]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)

/-- For positive masses with positive reciprocal sum, the reciprocal-mass
allocation realizes the minimum of the quadratic energy
at fixed total angle. Its common imaginary mass is the total angle divided by
the sum of the reciprocal masses. -/
theorem minimizing_phases {n : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (hS : 0 < ∑ i, (m i)⁻¹) (t : ℝ) :
    let k := (∑ i, (m i)⁻¹)⁻¹ * t
    let x := fun i => k / m i
    (∑ i, x i) = t ∧ (∀ i, m i * x i = k) ∧
      ∀ y : Fin n → ℝ, (∑ i, y i) = t →
        (∑ i, m i * x i ^ 2) ≤ ∑ i, m i * y i ^ 2 := by
  dsimp only
  let k := (∑ i, (m i)⁻¹)⁻¹ * t
  have hx (i : Fin n) : m i * (k / m i) = k := by field_simp [(hm i).ne']
  have ht : (∑ i, k / m i) = t := by
    simp only [div_eq_mul_inv, ← Finset.mul_sum, k]
    field_simp [hS.ne']
  refine ⟨ht, hx, ?_⟩
  intro y hy
  apply sub_nonneg.mp
  rw [phase_cost_difference m (fun i => k / m i) y k hx (hy.trans ht.symm)]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)

/-- Common first-order mass for two flavours, including the total angle. -/
def linearCoeff2 (u d t : ℝ) : ℝ := (u⁻¹ + d⁻¹)⁻¹ * t

/-- Characterization of the common imaginary masses on the aligned branches at first order.
`x,y` are the two-flavour phases and `a,b,c` are the three-flavour phases. -/
theorem aligned_coefficients {u d s t x y a b c : ℝ}
    (hu : 0 < u) (hd : 0 < d) (hs : 0 < s)
    (h₂ : x + y = t ∧ u * x = d * y)
    (h₃ : a + b + c = t ∧ u * a = d * b ∧ d * b = s * c) :
    u * x = linearCoeff2 u d t ∧ u * a = T001_205.linearCoeff u d s t := by
  refine ⟨?_, (T001_205.common_coefficient hu hd hs h₃).1⟩
  have hA : u⁻¹ + d⁻¹ ≠ 0 := (show 0 < u⁻¹ + d⁻¹ by positivity).ne'
  have ht : (u⁻¹ + d⁻¹) * (u * x) = t := by
    rw [add_mul, ← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul, h₂.2, ← mul_assoc,
      inv_mul_cancel₀ hd.ne', one_mul, h₂.1]
  rw [linearCoeff2, ← ht, inv_mul_cancel_left₀ hA]

/-- Ratio of mixed-channel coefficients for positive masses, a shared nonzero total
angle, shared B ≠ 0 and shared f > 0, including the change in the reduced mass. -/
def massRatio (u d s : ℝ) : ℝ := singlet3 * (u⁻¹ + d⁻¹) / (u⁻¹ + d⁻¹ + s⁻¹)

/-- Equal nonzero total angle, shared light masses, shared B ≠ 0 and shared f > 0. All
masses are finite and positive. The quotient is strictly below the printed factor. -/
theorem equal_angle_ratio {u d s B f t : ℝ}
    (hu : 0 < u) (hd : 0 < d) (hs : 0 < s)
    (hB : B ≠ 0) (hf : 0 < f) (ht : t ≠ 0) :
    mixedCoeff B f (T001_205.linearCoeff u d s t) singlet3 /
      mixedCoeff B f (linearCoeff2 u d t) 1 = massRatio u d s ∧
      0 < massRatio u d s ∧ massRatio u d s < singlet3 := by
  have hA : 0 < u⁻¹ + d⁻¹ := by positivity
  have hS : 0 < s⁻¹ := inv_pos.mpr hs
  have hN : 0 < singlet3 := Real.sqrt_pos.2 (by norm_num)
  unfold mixedCoeff T001_205.linearCoeff linearCoeff2 massRatio
  generalize ha : u⁻¹ + d⁻¹ = A at *
  have hD : 0 < A + s⁻¹ := add_pos hA hS
  refine ⟨?_, by positivity, (div_lt_iff₀ hD).2 ?_⟩
  · field_simp [hB, hf.ne', ht, hA.ne', hD.ne']
  · nlinarith [mul_pos hN hS]

/-- At zero total angle, compare the derivatives of the linearized coefficients.
For positive masses, shared B ≠ 0 and f > 0 their ratio equals the nonzero-angle result. -/
theorem zero_angle_slope_ratio {u d s B f : ℝ} (hu : 0 < u) (hd : 0 < d)
    (hs : 0 < s) (hB : B ≠ 0) (hf : 0 < f) :
    deriv (fun t => mixedCoeff B f (T001_205.linearCoeff u d s t) singlet3) 0 /
      deriv (fun t => mixedCoeff B f (linearCoeff2 u d t) 1) 0 = massRatio u d s := by
  have slope (r q : ℝ) : deriv (fun t => mixedCoeff B f (r * t) q) 0 = mixedCoeff B f r q := by
    simp [mixedCoeff]
  unfold linearCoeff2 T001_205.linearCoeff
  rw [slope, slope]
  simpa [linearCoeff2, T001_205.linearCoeff] using
    (equal_angle_ratio (t := 1) hu hd hs hB hf one_ne_zero).1

/-- The two coefficients vanish at zero angle or zero mass coupling. -/
theorem coefficients_vanish {B t : ℝ} (u d s f : ℝ) (hz : B = 0 ∨ t = 0) :
    mixedCoeff B f (linearCoeff2 u d t) 1 = 0 ∧
    mixedCoeff B f (T001_205.linearCoeff u d s t) singlet3 = 0 := by
  rcases hz with rfl | rfl <;> simp [mixedCoeff, linearCoeff2, T001_205.linearCoeff]

/-- For fixed positive u,d, the ratio tends to the normalization factor as s → +∞. -/
theorem heavy_limit {u d : ℝ} (hu : 0 < u) (hd : 0 < d) :
    Tendsto (massRatio u d) atTop (𝓝 singlet3) := by
  have hA : 0 < u⁻¹ + d⁻¹ := by positivity
  have hD : Tendsto (fun s : ℝ => u⁻¹ + d⁻¹ + s⁻¹) atTop (𝓝 (u⁻¹ + d⁻¹)) := by
    simpa using (tendsto_const_nhds (x := u⁻¹ + d⁻¹)).add tendsto_inv_atTop_zero
  have h := (tendsto_const_nhds (x := singlet3 * (u⁻¹ + d⁻¹))).div hD hA.ne'
  change Tendsto (fun s : ℝ => singlet3 * (u⁻¹ + d⁻¹) / (u⁻¹ + d⁻¹ + s⁻¹)) atTop _
  simpa only [Pi.div_def, mul_div_cancel_right₀ _ hA.ne'] using h


def mass_term_pion_channels_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-73"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_222.mass_term_pion_channels"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 876
    lineEnd := 884
    latexLabel := some "eq:L:EFT"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-49"]
  validityLimits := ["Ai:2024cnp#LIMIT-37", "Ai:2024cnp#LIMIT-38"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }


def equal_angle_ratio_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-150"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_222.equal_angle_ratio"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 885
    lineEnd := 885
  }
  assumptions := []
  validityLimits := ["Ai:2024cnp#LIMIT-38"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_222
