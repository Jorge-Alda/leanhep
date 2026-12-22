/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Common.Regime
import LeanHEP.Topics.StrongCP.Extensions.T001_27
import LeanHEP.Topics.StrongCP.Extensions.T001_28
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite sectors in the double well and the periodic chain

Ai:2020ptm (arXiv:2001.07152v5), `CPlimits.tex:L2082–2116`, EQ-32 and CLAIM-06.
Signed by @arossia94 | model: gpt-6.2-astra | effort: ultra.

We take the two-state Hamiltonian and the common semiclassical prefactor as
inputs. The parity projectors then determine both sector amplitudes and the
domain of the normalized expectation. For the periodic chain we distinguish
the time limit at fixed size from the continuum of momenta obtained at fixed
time. For positive hopping and fixed displacement the shifted amplitude tends
to zero in both orders. Restoring the diagonal energy gives zero in both
orders for a nonnegative ground energy. For a negative ground energy the
real part tends to positive infinity in both orders. At fixed size we also
identify the lowest modes for negative hopping and the flat band at zero hopping.

A fixed finite sum preserves component limits. Normalizing the sum requires
control of its denominator. On the integer sectors one must also control the
weights outside each fixed window. The examples at the end illustrate these
two conditions. Gauge-theory superselection is outside these models.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_105

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Matrix BigOperators Interval

/-- Two localized states with a common on-site energy and a real tunnelling amplitude. -/
noncomputable def doubleWellHamiltonian (b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![b, -c; -c, b]

theorem doubleWellHamiltonian_symmetric (b c : ℝ) :
    (doubleWellHamiltonian b c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Euclidean evolution operator in the localized basis. -/
noncomputable def doubleWellEvolution (b c T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp ((-T) • doubleWellHamiltonian b c)

noncomputable def parityBasis : (Matrix (Fin 2) (Fin 2) ℝ)ˣ where
  val := !![1, 1; 1, -1]
  inv := !![1/2, 1/2; 1/2, -1/2]
  val_inv := by
    norm_num [Matrix.mul_fin_two]
    exact Matrix.one_fin_two.symm
  inv_val := by
    norm_num [Matrix.mul_fin_two]
    exact Matrix.one_fin_two.symm

/-- Diagonalize the generator in the parity basis before exponentiating. -/
theorem doubleWell_generator (b c T : ℝ) :
    (-T) • doubleWellHamiltonian b c =
      (parityBasis : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal ![-b*T+c*T, -b*T+ -(c*T)] * (↑(parityBasis⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [doubleWellHamiltonian, parityBasis, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul_diagonal, Matrix.diagonal_apply] <;> ring

/-- The same-well and opposite-well entries are respectively the even and odd
functions of the tunnelling amplitude, with a common factor exp(−bT). -/
theorem doubleWellEvolution_eq (b c T : ℝ) :
    doubleWellEvolution b c T =
      !![Real.exp (-b*T) * Real.cosh (c*T), Real.exp (-b*T) * Real.sinh (c*T);
         Real.exp (-b*T) * Real.sinh (c*T), Real.exp (-b*T) * Real.cosh (c*T)] := by
  rw [doubleWellEvolution, doubleWell_generator, Matrix.exp_units_conj, Matrix.exp_diagonal,
    Matrix.diagonal_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [parityBasis, Matrix.mul_apply, Fin.sum_univ_two, Pi.coe_exp,
      ← Real.exp_eq_exp_ℝ, Real.cosh_eq, Real.sinh_eq, Real.exp_add] <;> ring

/-- The source normalization multiplies both entries of the evolution operator. -/
noncomputable def sameWell (k b c T : ℝ) : ℝ := k * doubleWellEvolution b c T 0 0
noncomputable def crossWell (k b c T : ℝ) : ℝ := k * doubleWellEvolution b c T 0 1

/-- Parameter identification in the two sector sums at CPlimits.tex L2103–2106. -/
theorem doubleWell_source_amplitudes (ω κ S T : ℝ) :
    let k := Real.sqrt (ω / Real.pi)
    let b := ω / 2
    let c := κ * Real.exp (-S)
    sameWell k b c T = k / 2 * Real.exp (-(ω*T/2)) *
        (Real.exp (c*T) + Real.exp (-(c*T))) ∧
      crossWell k b c T = k / 2 * Real.exp (-(ω*T/2)) *
        (Real.exp (c*T) - Real.exp (-(c*T))) := by
  dsimp only
  rw [sameWell, crossWell, doubleWellEvolution_eq]
  change _ * (Real.exp _ * Real.cosh _) = _ ∧ _ * (Real.exp _ * Real.sinh _) = _
  rw [Real.cosh_eq, Real.sinh_eq, show -(ω / 2) * T = -(ω*T/2) by ring]
  constructor <;> ring

/-- Denominator of the parity expectation in either parity channel. -/
noncomputable def parityDen (s k b c T : ℝ) : ℝ := sameWell k b c T + s * crossWell k b c T

/-- The numerator implements the exchange of the two localized states. -/
noncomputable def parityNum (s k b c T : ℝ) : ℝ := s * sameWell k b c T + crossWell k b c T

theorem parityDen_eq (s k b c T : ℝ) (hs : s = 1 ∨ s = -1) :
    parityDen s k b c T = k * Real.exp ((-b + s*c)*T) := by
  rw [parityDen, sameWell, crossWell, doubleWellEvolution_eq]
  change k * (Real.exp _ * Real.cosh _) + s * (k * (Real.exp _ * Real.sinh _)) = _
  rw [add_mul, Real.exp_add]
  rcases hs with rfl | rfl
  · rw [one_mul, one_mul, ← Real.cosh_add_sinh (c*T)]
    ring
  · rw [neg_one_mul, neg_one_mul, neg_mul c T, ← Real.cosh_sub_sinh (c*T)]
    ring

theorem parityDen_zero_iff (s k b c T : ℝ) (hs : s = 1 ∨ s = -1) :
    parityDen s k b c T = 0 ↔ k = 0 := by
  rw [parityDen_eq _ _ _ _ _ hs]
  simp [Real.exp_ne_zero]

/-- At zero normalization both components of the ratio vanish. -/
theorem parity_zero_normalization (s b c T : ℝ) :
    parityNum s 0 b c T = 0 ∧ parityDen s 0 b c T = 0 := by
  simp [parityNum, parityDen, sameWell, crossWell]

/-- CPlimits.tex L2108–2110. The ordinary quotient exists exactly when k ≠ 0.
The formula holds, in particular, for every nonnegative time including zero. -/
theorem parity_ratio (s k b c T : ℝ) (hs : s = 1 ∨ s = -1) (hk : k ≠ 0) :
    parityNum s k b c T / parityDen s k b c T = s := by
  apply (div_eq_iff (fun h => hk ((parityDen_zero_iff _ _ _ _ _ hs).mp h))).mpr
  rcases hs with rfl | rfl <;> unfold parityNum parityDen <;> ring

theorem parity_ratio_limit (s k b c : ℝ) (hs : s = 1 ∨ s = -1) (hk : k ≠ 0) :
    Tendsto (fun T => parityNum s k b c T / parityDen s k b c T) atTop (𝓝 s) := by
  simpa only [parity_ratio s k b c _ hs hk] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => s) atTop (𝓝 s))

/-- With the real source prefactor, a positive frequency is precisely the domain
on which the ordinary parity ratio exists. -/
theorem source_parityDen_ne_zero_iff (s ω κ S T : ℝ) (hs : s = 1 ∨ s = -1) :
    parityDen s (Real.sqrt (ω / Real.pi)) (ω/2) (κ * Real.exp (-S)) T ≠ 0 ↔ 0 < ω := by
  rw [ne_eq, parityDen_zero_iff _ _ _ _ _ hs, Real.sqrt_eq_zero', not_le,
    div_pos_iff_of_pos_right Real.pi_pos]

/-! ## Finite sums and cancellation -/

/-- Component limits suffice on a fixed finite set of sectors if their limiting
denominator has nonzero sum. The summed denominator is eventually nonzero along the filter. -/
theorem finite_ratio_limit {ι τ : Type*} (S : Finset ι) (l : Filter τ)
    (u v : ι → τ → ℂ) (a b : ι → ℂ)
    (hu : ∀ i ∈ S, Tendsto (u i) l (𝓝 (a i)))
    (hv : ∀ i ∈ S, Tendsto (v i) l (𝓝 (b i)))
    (hb : ∑ i ∈ S, b i ≠ 0) :
    Tendsto (fun t => (∑ i ∈ S, u i t) / ∑ i ∈ S, v i t) l
      (𝓝 ((∑ i ∈ S, a i) / ∑ i ∈ S, b i)) ∧
    ∀ᶠ t in l, ∑ i ∈ S, v i t ≠ 0 := by
  have hn := tendsto_finsetSum S hu
  have hd := tendsto_finsetSum S hv
  exact ⟨hn.div hd hb, hd.eventually_ne hb⟩

/-- Two sectors with leading weights 1 and −1. The limiting weights of both
sums are independent of L, yet their finite-time quotient can equal any L. -/
theorem cancelling_weights (L : ℝ) :
    Tendsto (fun t : ℝ => -1 + L * Real.exp (-t)) atTop (𝓝 (-1)) ∧
    Tendsto (fun t : ℝ => -1 + Real.exp (-t)) atTop (𝓝 (-1)) ∧
    ∀ t : ℝ, 1 + (-1 + Real.exp (-t)) ≠ 0 ∧
      (1 + (-1 + L * Real.exp (-t))) / (1 + (-1 + Real.exp (-t))) = L := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  refine ⟨by simpa using
    (tendsto_const_nhds (x := (-1 : ℝ))).add (h.const_mul L),
    by simpa using (tendsto_const_nhds (x := (-1 : ℝ))).add h, ?_⟩
  intro t
  have hd : 1 + (-1 + Real.exp (-t)) ≠ 0 := by
    simpa only [← add_assoc, add_neg_cancel, zero_add] using Real.exp_ne_zero (-t)
  exact ⟨hd, (div_eq_iff hd).mpr (by ring)⟩

/-! ## Periodic nearest-neighbour hopping -/

/-- The momenta on a periodic lattice with `M > 0` sites and `0 ≤ j < M`. -/
def ringAngle (M j : ℕ) : ℝ := 2 * Real.pi * j / M

/-- Plane waves are written on the integer covering lattice. -/
def ringWave (M j : ℕ) (r : ℤ) : ℂ :=
  Complex.exp (Complex.I * (r : ℂ) * (ringAngle M j : ℂ))

/-- The diagonal energy `b` and hopping matrix element `-c`. -/
def ringHamiltonian (b c : ℝ) (ψ : ℤ → ℂ) (r : ℤ) : ℂ :=
  b * ψ r - c * (ψ (r + 1) + ψ (r - 1))

theorem ringWave_periodic {M : ℕ} (hM : 0 < M) (j : ℕ) :
    Function.Periodic (ringWave M j) (M : ℤ) := by
  intro r
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  unfold ringWave ringAngle
  push_cast
  rw [show Complex.I * ((r : ℂ) + M) * (2 * Real.pi * j / M) =
      Complex.I * r * (2 * Real.pi * j / M) + j * (2 * Real.pi * Complex.I) by
        field_simp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem ringHamiltonian_wave (M j : ℕ) (b c : ℝ) (r : ℤ) :
    ringHamiltonian b c (ringWave M j) r =
      ((b - 2 * c * Real.cos (ringAngle M j) : ℝ) : ℂ) * ringWave M j r := by
  let q : ℂ := ringAngle M j
  unfold ringHamiltonian ringWave
  push_cast
  change _ = ((b : ℂ) - 2 * c * Complex.cos q) * Complex.exp (Complex.I * r * q)
  rw [show Complex.I * ((r : ℂ) + 1) * q =
      Complex.I * r * q + q * Complex.I by ring,
      show Complex.I * ((r : ℂ) - 1) * q =
      Complex.I * r * q + (-q) * Complex.I by ring,
      Complex.exp_add, Complex.exp_add, Complex.cos]
  ring

/-- The inverse Fourier transform of the Euclidean multiplier, with the
zero-momentum energy `b - 2*c` subtracted. For a ring of positive size
and positive hopping this is the ground energy. The spatial argument is a site difference. -/
def ringKernel (M : ℕ) (c T : ℝ) (r : ℤ) : ℂ :=
  (∑ j ∈ Finset.range M,
      (Real.exp (-2*c*(1-Real.cos (ringAngle M j))*T) : ℂ) *
        Complex.exp (Complex.I * (r:ℂ) * (ringAngle M j : ℂ))) / (M:ℂ)

/-- The mode energies enter relative to the zero-momentum energy. -/
theorem ringKernel_energy_sum (M : ℕ) (b c T : ℝ) (r : ℤ) :
    ringKernel M c T r =
      (∑ j ∈ Finset.range M,
        (Real.exp (-((b - 2*c*Real.cos (ringAngle M j)) - (b - 2*c))*T) : ℂ) *
          ringWave M j r) / M := by
  have gap (q : ℝ) : -((b - 2*c*Real.cos q) - (b - 2*c))*T =
      -2*c*(1-Real.cos q)*T := by ring
  simp only [ringKernel, ringWave, gap]

theorem ringWave_root (M j : ℕ) (r : ℤ) :
    ringWave M j r =
      (Complex.exp (2 * Real.pi * Complex.I / M) ^ r) ^ j := by
  unfold ringWave ringAngle
  push_cast
  rw [← Complex.exp_intCast_mul, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- At time zero this is the Kronecker delta on the cyclic lattice. -/
theorem ringKernel_initial {M : ℕ} (hM : 0 < M) (c : ℝ) (r : ℤ) :
    ringKernel M c 0 r = if (M : ℤ) ∣ r then 1 else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM.ne'
  have hn : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [ringKernel, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  change (∑ j ∈ Finset.range M, ringWave M j r) / M = _
  simp_rw [ringWave_root]
  change (∑ j ∈ Finset.range M, (ζ ^ r) ^ j) / M = _
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd r).2 h, hn]
  · have hr : ζ ^ r ≠ 1 := fun e => h ((hζ.zpow_eq_one_iff_dvd r).1 e)
    have hpow : (ζ ^ r) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    simp [geom_sum_eq hr, hpow]

/-- Every nonzero momentum in the finite Brillouin zone lies strictly
above the ground energy for positive hopping. -/
theorem ringAngle_cos_lt_one {M j : ℕ} (hj : 0 < j) (hjM : j < M) :
    Real.cos (ringAngle M j) < 1 := by
  have hM : (0 : ℝ) < M := by exact_mod_cast hj.trans hjM
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hlo : 0 < ringAngle M j := by unfold ringAngle; positivity
  have hhi : ringAngle M j < 2 * Real.pi := by
    exact (div_lt_iff₀ hM).2 (mul_lt_mul_of_pos_left (by exact_mod_cast hjM) Real.two_pi_pos)
  exact lt_of_le_of_ne (Real.cos_le_one _) fun h =>
    hlo.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hhi).1 h)

theorem ringKernel_tendsto {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c) (r : ℤ) :
    Tendsto (fun T => ringKernel M c T r) atTop (𝓝 (1 / (M : ℂ))) := by
  have hm (j : ℕ) (hj : j ∈ Finset.range M) :
      Tendsto (fun T : ℝ => (Real.exp (-2*c*(1-Real.cos (ringAngle M j))*T) : ℂ) *
        ringWave M j r) atTop (𝓝 (if j = 0 then 1 else 0)) := by
    by_cases hz : j = 0
    · subst j
      simp [ringAngle, ringWave]
    · have hcos := ringAngle_cos_lt_one (Nat.pos_of_ne_zero hz) (Finset.mem_range.mp hj)
      have ha : 0 < 2*c*(1-Real.cos (ringAngle M j)) := by positivity
      have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop ha)
      have hcoe := Complex.continuous_ofReal.continuousAt.tendsto.comp hexp
      simpa [Function.comp_def, hz] using hcoe.mul_const (ringWave M j r)
  have hs := (tendsto_finsetSum (Finset.range M) hm).div_const (M : ℂ)
  simpa [ringKernel, ringWave, hM] using hs

/-- After shifting the diagonal energy to 2c the Fourier kernel solves the
Euclidean evolution equation for the nearest-neighbour Hamiltonian. Together
with the time-zero delta this identifies the propagating initial state. -/
theorem ringKernel_evolution (M : ℕ) (c T : ℝ) (r : ℤ) :
    HasDerivAt (fun t => ringKernel M c t r)
      (-ringHamiltonian (2*c) c (ringKernel M c T) r) T := by
  let a (j : ℕ) := -2*c*(1-Real.cos (ringAngle M j))
  let w (j : ℕ) := (Real.exp (a j * T) : ℂ)
  have he (j : ℕ) : HasDerivAt (fun t : ℝ =>
      (Real.exp (a j * t) : ℂ) * ringWave M j r)
      (w j * (a j : ℂ) * ringWave M j r) T := by
    have h := ((((hasDerivAt_id T).const_mul (a j)).exp).ofReal_comp).mul_const (ringWave M j r)
    simpa [w] using h
  have hs := (HasDerivAt.fun_sum (u := Finset.range M) fun j _ => he j).div_const (M : ℂ)
  change HasDerivAt (fun t : ℝ =>
    (∑ j ∈ Finset.range M, (Real.exp (a j * t) : ℂ) * ringWave M j r) / M) _ T
  convert hs using 1
  unfold ringHamiltonian
  change -((↑(2*c) : ℂ) * ((∑ j ∈ Finset.range M, w j * ringWave M j r) / M) -
    (c : ℂ) * ((∑ j ∈ Finset.range M, w j * ringWave M j (r+1)) / M +
    (∑ j ∈ Finset.range M, w j * ringWave M j (r-1)) / M)) = _
  rw [← add_div, mul_div_assoc', mul_div_assoc', ← sub_div, ← neg_div]
  congr 1
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib, mul_add]
  apply Finset.sum_congr rfl
  intro j _
  have h := ringHamiltonian_wave M j (2*c) c r
  unfold ringHamiltonian at h
  dsimp only [a]
  push_cast at h ⊢
  linear_combination -(w j) * h

/-- Left-endpoint averages of a continuous function converge to its integral over the unit
interval. The proof bounds the error on each cell by uniform continuity. -/
theorem unitRiemann_tendsto (f : ℝ → ℂ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, f ((j : ℝ) / n)) / (n : ℂ))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hf.continuousOn)
    (ε / 2) (half_pos hε)
  have hmesh : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hmesh.eventually_lt_const hδ] with n hn hsmall
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  let a (j : ℕ) : ℝ := (j : ℝ) / n
  have hwidth (j : ℕ) : a (j+1) - a j = (n : ℝ)⁻¹ := by
    simp [a, add_div]
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a) (n := n)
    (fun k _ => hf.intervalIntegrable (a k) (a (k+1)))
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := div_self hnR.ne'
  rw [ha0, han] at hsplit
  have hcell (j : ℕ) (hj : j ∈ Finset.range n) :
      ‖f (a j) / (n : ℂ) - ∫ x in a j..a (j+1), f x‖ ≤ (ε / 2) * (n : ℝ)⁻¹ := by
    have hlen : a j ≤ a (j+1) := by linarith [hwidth j, inv_pos.mpr hnR]
    have hleft : 0 ≤ a j := by dsimp [a]; positivity
    have hright : a (j+1) ≤ 1 := by
      apply (div_le_one hnR).mpr
      exact_mod_cast Finset.mem_range.mp hj
    have hconst : (∫ _ in a j..a (j+1), f (a j)) = f (a j) / (n : ℂ) := by
      rw [intervalIntegral.integral_const, hwidth, Complex.real_smul]
      push_cast
      ring
    rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      (hf.intervalIntegrable _ _), ← hwidth j, ← abs_of_nonneg (sub_nonneg.mpr hlen)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hlen] at hx
    apply le_of_lt
    rw [← dist_eq_norm]
    apply hmod (a j) ⟨hleft, hlen.trans hright⟩ x ⟨hleft.trans hx.1.le, hx.2.trans hright⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
    linarith [hwidth j, hx.2]
  rw [dist_eq_norm, ← hsplit, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, (ε / 2) * (n : ℝ)⁻¹ := Finset.sum_le_sum hcell
    _ = ε / 2 := by simp [hnR.ne', mul_comm]
    _ < ε := half_lt_self hε

/-- Continuum Fourier coefficient in the variable `x = θ / (2π)`. -/
def ringContinuum (c T : ℝ) (r : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (Real.exp (-2*c*(1-Real.cos (2*Real.pi*x))*T) : ℂ) *
    Complex.exp (Complex.I * (r:ℂ) * ((2*Real.pi*x : ℝ) : ℂ))

theorem ringKernel_tendsto_continuum (c T : ℝ) (r : ℤ) :
    Tendsto (fun M => ringKernel M c T r) atTop (𝓝 (ringContinuum c T r)) := by
  unfold ringContinuum ringKernel ringAngle
  simpa only [mul_div_assoc] using unitRiemann_tendsto
    (fun x : ℝ => (Real.exp (-2*c*(1-Real.cos (2*Real.pi*x))*T) : ℂ) *
      Complex.exp (Complex.I * (r:ℂ) * ((2*Real.pi*x : ℝ) : ℂ))) (by fun_prop)

theorem ringContinuum_tendsto_zero {c : ℝ} (hc : 0 < c) (r : ℤ) :
    Tendsto (fun T => ringContinuum c T r) atTop (𝓝 0) := by
  let F (T x : ℝ) : ℂ := (Real.exp (-2*c*(1-Real.cos (2*Real.pi*x))*T) : ℂ) *
    Complex.exp (Complex.I * (r:ℂ) * ((2*Real.pi*x : ℝ) : ℂ))
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => (0 : ℂ)) (a := 0) (b := 1) (μ := volume) (l := atTop)
    (fun _ => (1 : ℝ))
  have hlim : Tendsto (fun T => ∫ x in (0 : ℝ)..1, F T x) atTop
      (𝓝 (∫ _x in (0 : ℝ)..1, (0 : ℂ))) := by
    apply h
    · exact .of_forall fun T => (by dsimp [F]; fun_prop : Continuous (F T)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      apply Eventually.of_forall
      intro x _
      have hphase : Complex.I * (r : ℂ) * ((2*Real.pi*x : ℝ) : ℂ) =
          (((r : ℝ) * (2*Real.pi*x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      dsimp only [F]
      rw [norm_mul, hphase, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_one_iff.mpr
      have := Real.cos_le_one (2*Real.pi*x)
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hT
    · exact intervalIntegrable_const
    · filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
      intro hxi
      rw [uIoc_of_le (zero_le_one' ℝ)] at hxi
      have hx0 := hxi.1
      have hx1 : x < 1 := lt_of_le_of_ne hxi.2 hx
      have hθ : 0 < 2*Real.pi*x := mul_pos Real.two_pi_pos hx0
      have hθ' : 2*Real.pi*x < 2*Real.pi := (mul_lt_iff_lt_one_right Real.two_pi_pos).mpr hx1
      have hcos : Real.cos (2*Real.pi*x) < 1 :=
        lt_of_le_of_ne (Real.cos_le_one _) fun he =>
          hθ.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) hθ').mp he)
      have hd : 0 < 2*c*(1-Real.cos (2*Real.pi*x)) := mul_pos (by linarith) (sub_pos.mpr hcos)
      have hdecay := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)
      have hcdecay := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hdecay
      simpa [F, Function.comp_def, neg_mul] using hcdecay.mul_const
        (Complex.exp (Complex.I * (r:ℂ) * ((2*Real.pi*x : ℝ) : ℂ)))
  simpa [ringContinuum, F] using hlim

/-- With the bottom of the positive-hopping band set to zero, the transition
amplitude at fixed integer displacement tends to zero in either order. -/
theorem ring_limits_commute {c : ℝ} (hc : 0 < c) (r : ℤ) :
    LimitsCommuteAt (fun M T => ringKernel M c T r) atTop atTop 0 := by
  constructor
  · refine ⟨fun M => 1 / (M : ℂ), ?_, ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
      exact ringKernel_tendsto hM hc r
    · have h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, one_div] using Complex.continuous_ofReal.continuousAt.tendsto.comp h
  · exact ⟨fun T => ringContinuum c T r,
      Eventually.of_forall (fun T => ringKernel_tendsto_continuum c T r),
      ringContinuum_tendsto_zero hc r⟩

/-! ### Absolute energies in the ring propagator -/

open LeanHEP.Topics.StrongCP.AnalyticInsertion

def rawRingKernel (M : ℕ) (b c T : ℝ) (r : ℤ) : ℂ :=
  (Real.exp ((2*c-b)*T) : ℂ) * ringKernel M c T r

def rawRingContinuum (b c T : ℝ) (r : ℤ) : ℂ :=
  (Real.exp ((2*c-b)*T) : ℂ) * ringContinuum c T r

theorem rawRing_energy_sum (M : ℕ) (b c T : ℝ) (r : ℤ) :
    rawRingKernel M b c T r = (∑ j ∈ Finset.range M,
      (Real.exp (-(b-2*c*Real.cos (ringAngle M j))*T) : ℂ) * ringWave M j r) / M := by
  unfold rawRingKernel ringKernel ringWave
  rw [← mul_div_assoc, Finset.mul_sum]
  apply congrArg (fun z : ℂ => z / M)
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show (2*c-b)*T + -2*c*(1-Real.cos (ringAngle M j))*T =
      -(b-2*c*Real.cos (ringAngle M j))*T by ring]

theorem rawRing_size_first (b c T : ℝ) (r : ℤ) :
    Tendsto (fun M => rawRingKernel M b c T r) atTop (𝓝 (rawRingContinuum b c T r)) :=
  (ringKernel_tendsto_continuum c T r).const_mul _

theorem raw_decay {b c : ℝ} (hb : 2*c < b) :
    Tendsto (fun T : ℝ => (Real.exp ((2*c-b)*T) : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hb)))
  simpa [Function.comp_def, neg_sub, ← neg_mul] using h

theorem rawRing_time_decay {b c : ℝ} (hc : 0 < c) (hb : 2*c < b) {M : ℕ}
    (hM : 0 < M) (r : ℤ) : Tendsto (fun T => rawRingKernel M b c T r) atTop (𝓝 0) := by
  simpa [rawRingKernel] using (raw_decay hb).mul (ringKernel_tendsto hM hc r)

theorem rawRing_continuum_decay {b c : ℝ} (hc : 0 < c) (hb : 2*c < b) (r : ℤ) :
    Tendsto (fun T => rawRingContinuum b c T r) atTop (𝓝 0) := by
  simpa [rawRingContinuum] using (raw_decay hb).mul (ringContinuum_tendsto_zero hc r)

theorem rawRing_time_threshold {c : ℝ} (hc : 0 < c) {M : ℕ} (hM : 0 < M) (r : ℤ) :
    Tendsto (fun T => rawRingKernel M (2*c) c T r) atTop (𝓝 (1 / (M : ℂ))) := by
  simpa [rawRingKernel] using ringKernel_tendsto hM hc r

theorem rawRing_continuum_threshold {c : ℝ} (hc : 0 < c) (r : ℤ) :
    Tendsto (fun T => rawRingContinuum (2*c) c T r) atTop (𝓝 0) := by
  simpa [rawRingContinuum] using ringContinuum_tendsto_zero hc r

theorem rawRing_time_growth {b c : ℝ} (hc : 0 < c) (hb : b < 2*c) {M : ℕ}
    (hM : 0 < M) (r : ℤ) : Tendsto (fun T => (rawRingKernel M b c T r).re) atTop atTop := by
  have hf := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hb))
  have hg := Complex.continuous_re.continuousAt.tendsto.comp (ringKernel_tendsto hM hc r)
  have he : (1 / (M : ℂ)).re = 1 / (M : ℝ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one] using
      Complex.ofReal_re ((1 : ℝ) / M)
  rw [he] at hg
  simpa only [rawRingKernel, Complex.re_ofReal_mul, Function.comp_apply, id_eq] using
    hf.atTop_mul_pos (by positivity : 0 < 1 / (M : ℝ)) hg

/-- Reflection about π converts the full-circle integral to the standard cosine coefficient. -/
theorem unit_integral_kernel (r : ℤ) (z : ℝ) :
    (∫ x in (0 : ℝ)..1, kernel r z (2*Real.pi*x)) = besselI r z := by
  have hsym (t : ℝ) : kernel r z (2*Real.pi-t) = kernel r z t := by
    simp [kernel, Real.cos_two_pi_sub, mul_sub, Real.cos_int_mul_two_pi_sub]
  have hsecond := intervalIntegral.integral_comp_sub_left (kernel r z)
    (a := 0) (b := Real.pi) (2*Real.pi)
  simp_rw [hsym] at hsecond
  have hp := Real.pi_pos
  rw [sub_zero, show 2*Real.pi - Real.pi = Real.pi by ring] at hsecond
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((kernel_cont r z).intervalIntegrable 0 Real.pi (μ := volume))
    ((kernel_cont r z).intervalIntegrable Real.pi (2*Real.pi))
  rw [← hsecond] at hadd
  rw [intervalIntegral.integral_comp_mul_left (kernel r z) Real.two_pi_pos.ne', mul_zero,
    mul_one, ← hadd, smul_eq_mul, besselI, coeff]
  field_simp
  ring

theorem rawRing_continuum_re (b c T : ℝ) (r : ℤ) :
    (rawRingContinuum b c T r).re = Real.exp (-b*T) * besselI r (2*c*T) := by
  let F (x : ℝ) : ℂ := (Real.exp (-2*c*(1-Real.cos (2*Real.pi*x))*T) : ℂ) *
    Complex.exp (Complex.I * (r:ℂ) * ((2*Real.pi*x : ℝ) : ℂ))
  have hi := intervalIntegral.intervalIntegral_re (μ := volume) (a := 0) (b := 1)
    ((by dsimp [F]; fun_prop : Continuous F).intervalIntegrable 0 1)
  rw [rawRingContinuum, Complex.re_ofReal_mul]
  change Real.exp ((2*c-b)*T) * (∫ x in (0 : ℝ)..1, F x).re = _
  rw [← RCLike.re_eq_complex_re, ← hi, ← unit_integral_kernel,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hphase : Complex.I * (r : ℂ) * ((2*Real.pi*x : ℝ) : ℂ) =
      (((r : ℝ) * (2*Real.pi*x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  dsimp only [F]
  rw [RCLike.re_eq_complex_re, Complex.re_ofReal_mul, hphase, Complex.exp_ofReal_mul_I_re]
  unfold kernel
  simp only [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- For c > 0 and b < 2c, a short arc around zero gives an exponentially
growing lower bound for the order-zero integral. -/
theorem raw_bessel_zero_growth {b c : ℝ} (hc : 0 < c) (hb : b < 2*c) :
    Tendsto (fun T : ℝ => Real.exp (-b*T) * besselI 0 (2*c*T)) atTop atTop := by
  have hcos : Continuous (fun u : ℝ => 2*c*Real.cos u) := by fun_prop
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), b < 2*c*Real.cos u :=
    (hcos.tendsto 0).eventually_const_lt (by simpa using hb)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let u := min (δ/2) Real.pi
  have hu : 0 < u := lt_min (by linarith) Real.pi_pos
  have huπ : u ≤ Real.pi := min_le_right _ _
  have huδ : u < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrate : 0 < 2*c*Real.cos u-b := by
    apply sub_pos.mpr
    apply hball
    simpa [Real.dist_eq, abs_of_pos hu] using huδ
  have hinf := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hrate)).atTop_mul_const
    (div_pos hu Real.pi_pos)
  apply tendsto_atTop_mono' atTop _ hinf
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  let z := 2*c*T
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hl : u * Real.exp (z*Real.cos u) ≤ coeff 0 z := by
    rw [coeff_zero]
    have hcont : Continuous (fun t => Real.exp (z*Real.cos t)) := by fun_prop
    calc
      _ = ∫ _t in (0 : ℝ)..u, Real.exp (z*Real.cos u) := by simp
      _ ≤ ∫ t in (0 : ℝ)..u, Real.exp (z*Real.cos t) := by
        apply intervalIntegral.integral_mono_on hu.le intervalIntegrable_const
          (hcont.intervalIntegrable _ _)
        intro t ht
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Real.cos_le_cos_of_nonneg_of_le_pi ht.1 huπ ht.2) hz)
      _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hu.le huπ
        (.of_forall fun _ => (Real.exp_pos _).le) (hcont.intervalIntegrable _ _)
  have hx := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl Real.pi_pos.le)
    (Real.exp_pos (-b*T)).le
  change Real.exp ((2*c*Real.cos u-b)*T) * (u/Real.pi) ≤ Real.exp (-b*T) * besselI 0 z
  apply le_trans _ hx
  have he : (2*c*Real.cos u-b)*T = -b*T + z*Real.cos u := by dsimp [z]; ring
  rw [he, Real.exp_add]
  exact le_of_eq (by ring)

theorem rawRing_continuum_growth {b c : ℝ} (hc : 0 < c) (hb : b < 2*c) (r : ℤ) :
    Tendsto (fun T => (rawRingContinuum b c T r).re) atTop atTop := by
  simp_rw [rawRing_continuum_re]
  have hratio := (leading (all_corrections r)).comp (tendsto_id.const_mul_atTop
    (by linarith : 0 < 2*c))
  refine ((raw_bessel_zero_growth hc hb).atTop_mul_pos zero_lt_one hratio).congr fun T => ?_
  dsimp [besselI, Function.comp_def]
  have hz := (coeff_pos (2*c*T)).ne'
  generalize 2*c*T = z at hz ⊢
  field_simp [hz, Real.pi_ne_zero]

/-- With positive hopping and nonnegative bottom energy, both iterated limits vanish at fixed displacement. -/
theorem rawRing_limits_commute {b c : ℝ} (hc : 0 < c) (hb : 2*c ≤ b) (r : ℤ) :
    LimitsCommuteAt (fun M T => rawRingKernel M b c T r) atTop atTop 0 := by
  rcases hb.eq_or_lt with he | h
  · subst b
    constructor
    · refine ⟨fun M => 1 / (M : ℂ), ?_, ?_⟩
      · filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
        exact rawRing_time_threshold hc hM r
      · have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        simpa [Function.comp_def, one_div] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hi
    · exact ⟨fun T => rawRingContinuum (2*c) c T r,
        .of_forall fun T => rawRing_size_first _ _ T r, rawRing_continuum_threshold hc r⟩
  · constructor
    · refine ⟨fun _ => 0, ?_, tendsto_const_nhds⟩
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
      exact rawRing_time_decay hc h hM r
    · exact ⟨fun T => rawRingContinuum b c T r,
        .of_forall fun T => rawRing_size_first b c T r, rawRing_continuum_decay hc h r⟩

/-- For positive hopping and negative bottom energy, the real part tends
to positive infinity in both orders at fixed displacement. -/
theorem rawRing_limits_infinite {b c : ℝ} (hc : 0 < c) (hb : b < 2*c) (r : ℤ) :
    LimitsCommuteAt (fun M T => ((rawRingKernel M b c T r).re : EReal)) atTop atTop ⊤ := by
  constructor
  · refine ⟨fun _ => ⊤, ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with M hM
    exact EReal.tendsto_coe_nhds_top_iff.mpr (rawRing_time_growth hc hb hM r)
  · refine ⟨fun T => ((rawRingContinuum b c T r).re : EReal), .of_forall fun T => ?_,
      EReal.tendsto_coe_nhds_top_iff.mpr (rawRing_continuum_growth hc hb r)⟩
    exact EReal.tendsto_coe.mpr (Complex.continuous_re.continuousAt.tendsto.comp
      (rawRing_size_first b c T r))

/-! ## Negative and zero hopping at fixed size -/

/-- Single-mode energy for hopping of either sign. -/
def ringModeEnergy (M j : ℕ) (b c : ℝ) : ℝ :=
  b - 2 * c * Real.cos (ringAngle M j)

theorem ringModeEnergy_zero (M j : ℕ) (b : ℝ) :
    ringModeEnergy M j b 0 = b := by simp [ringModeEnergy]

theorem ringKernel_zero_hopping {M : ℕ} (hM : 0 < M) (T : ℝ) (r : ℤ) :
    ringKernel M 0 T r = if (M : ℤ) ∣ r then 1 else 0 := by
  simpa [ringKernel] using ringKernel_initial hM 0 r

theorem ringCos_fold (M j : ℕ) (hj : j ≤ M) :
    Real.cos (ringAngle M j) = Real.cos (ringAngle M (min j (M-j))) := by
  rcases le_total j (M-j) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    by_cases hM : M = 0
    · subst M
      have := Nat.le_zero.mp hj
      subst j
      rfl
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
    rw [show ringAngle M (M-j) = 2*Real.pi-ringAngle M j by
      unfold ringAngle
      rw [Nat.cast_sub hj]
      field_simp, Real.cos_two_pi_sub]

theorem ringAngle_strict {M i j : ℕ} (hM : 0 < M) (hij : i < j) :
    ringAngle M i < ringAngle M j := by
  unfold ringAngle
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (by exact_mod_cast hij) Real.two_pi_pos) (by exact_mod_cast hM)

theorem ringAngle_half_le {M : ℕ} (hM : 0 < M) :
    ringAngle M (M/2) ≤ Real.pi := by
  have hn : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : (2 : ℝ) * ((M / 2 : ℕ) : ℝ) ≤ M := by
    exact_mod_cast (show 2*(M/2) ≤ M by omega)
  unfold ringAngle
  apply (div_le_iff₀ hn).2
  nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hh)]

/-- For negative hopping the minimum occurs precisely at the lattice momenta
nearest to π. The reflected index agrees with the first index at even size. -/
theorem ring_negative_minimum_iff {M j : ℕ} (hM : 0 < M) (hj : j < M)
    (b : ℝ) {c : ℝ} (hc : c < 0) :
    (∀ k < M, ringModeEnergy M j b c ≤ ringModeEnergy M k b c) ↔
      j = M/2 ∨ j = M - M/2 := by
  let m := M/2
  have hm : m < M := by dsimp [m]; omega
  have hmin (k : ℕ) (hk : k < M) : min k (M-k) ≤ m := by dsimp [m]; omega
  have hle (k : ℕ) (hk : k < M) :
      Real.cos (ringAngle M m) ≤ Real.cos (ringAngle M k) := by
    rw [ringCos_fold M k hk.le]
    apply Real.cos_le_cos_of_nonneg_of_le_pi _ (ringAngle_half_le hM)
    · rcases (hmin k hk).lt_or_eq with h | h
      · exact (ringAngle_strict hM h).le
      · rw [h]
    · unfold ringAngle
      positivity
  have henergy (k : ℕ) (hk : k < M) :
      ringModeEnergy M m b c ≤ ringModeEnergy M k b c := by
    unfold ringModeEnergy
    exact sub_le_sub_left (mul_le_mul_of_nonpos_left (hle k hk) (by linarith)) b
  constructor
  · intro h
    by_contra! hne
    have hnear : min j (M-j) < m := by dsimp [m]; omega
    have hstrict : Real.cos (ringAngle M m) < Real.cos (ringAngle M j) := by
      rw [ringCos_fold M j hj.le]
      apply Real.cos_lt_cos_of_nonneg_of_le_pi _ (ringAngle_half_le hM) (ringAngle_strict hM hnear)
      unfold ringAngle
      positivity
    have hbad := h m hm
    unfold ringModeEnergy at hbad
    nlinarith [mul_neg_of_neg_of_pos hc (sub_pos.mpr hstrict)]
  · rintro (heq | heq)
    · subst j
      exact henergy
    · have hfold : min j (M-j) = m := by dsimp [m]; omega
      have hcos := ringCos_fold M j hj.le
      rw [hfold] at hcos
      intro k hk
      simpa only [ringModeEnergy, hcos] using henergy k hk

theorem ring_negative_even_minimum {n j : ℕ} (hn : 0 < n) (hj : j < 2*n)
    (b : ℝ) {c : ℝ} (hc : c < 0) :
    (∀ k < 2*n, ringModeEnergy (2*n) j b c ≤ ringModeEnergy (2*n) k b c) ↔ j = n := by
  rw [ring_negative_minimum_iff (by omega) hj b hc]
  omega

theorem ring_negative_odd_minimum {n j : ℕ} (hj : j < 2*n+1)
    (b : ℝ) {c : ℝ} (hc : c < 0) :
    (∀ k < 2*n+1, ringModeEnergy (2*n+1) j b c ≤ ringModeEnergy (2*n+1) k b c) ↔
      j = n ∨ j = n+1 := by
  rw [ring_negative_minimum_iff (by omega) hj b hc]
  omega

theorem ring_one_mode (j : ℕ) (hj : j < 1) (b c : ℝ) (r : ℤ) :
    j = 0 ∧ ringModeEnergy 1 j b c = b-2*c ∧ ringWave 1 j r = 1 := by
  obtain rfl : j = 0 := by omega
  simp [ringModeEnergy, ringWave, ringAngle]


theorem ringWave_pi (r : ℤ) :
    Complex.exp (Complex.I * (r : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ)^r := by
  rw [show Complex.I * (r : ℂ) * (Real.pi : ℂ) = r * (Real.pi * Complex.I) by ring,
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

theorem ring_even_ground_wave {n : ℕ} (hn : 0 < n) (r : ℤ) :
    ringWave (2*n) n r = (-1 : ℂ)^r := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : ringAngle (2*n) n = Real.pi := by
    unfold ringAngle
    push_cast
    field_simp
  simpa only [ringWave, ha] using ringWave_pi r

/-- The waves with indices n and n+1 have a real sum. For negative hopping
and n > 0 these are the two distinct ground modes of the (2n+1)-site ring. -/
theorem ring_odd_ground_waves (n : ℕ) (r : ℤ) :
    ringWave (2*n+1) n r + ringWave (2*n+1) (n+1) r =
      2*(-1 : ℂ)^r*(Real.cos ((r : ℝ)*Real.pi/(2*n+1)) : ℂ) := by
  have hn : (2*(n : ℝ)+1) ≠ 0 := by positivity
  have hleft : ringAngle (2*n+1) n = Real.pi - Real.pi / (2*n+1) := by
    unfold ringAngle
    push_cast
    field_simp
    ring
  have hright : ringAngle (2*n+1) (n+1) = Real.pi + Real.pi / (2*n+1) := by
    unfold ringAngle
    push_cast
    field_simp
    ring
  unfold ringWave
  rw [hleft, hright]
  push_cast
  let d : ℂ := (r : ℂ)*Real.pi/(2*n+1)
  have he₁ : Complex.I*r*(Real.pi - (Real.pi:ℂ)/(2*n+1)) =
      Complex.I*r*Real.pi + (-d)*Complex.I := by dsimp [d]; ring
  have he₂ : Complex.I*r*(Real.pi + (Real.pi:ℂ)/(2*n+1)) =
      Complex.I*r*Real.pi + d*Complex.I := by dsimp [d]; ring
  rw [he₁, he₂, Complex.exp_add, Complex.exp_add, ringWave_pi]
  change _ = 2*(-1 : ℂ)^r*Complex.cos d
  rw [← mul_add, add_comm (Complex.exp (-d*Complex.I)), ← Complex.two_cos]
  ring

/-- The finite-ring Euclidean kernel referred to a specified energy `E`. -/
def ringShiftedKernel (M : ℕ) (b c E T : ℝ) (r : ℤ) : ℂ :=
  (∑ j ∈ Finset.range M,
    (Real.exp (-(ringModeEnergy M j b c-E)*T) : ℂ) * ringWave M j r) / M

theorem ring_decay {a : ℝ} (ha : 0 < a) (z : ℂ) :
    Tendsto (fun T : ℝ => (Real.exp (-a*T) : ℂ)*z) atTop (𝓝 0) := by
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have hcoe := Complex.continuous_ofReal.continuousAt.tendsto.comp hexp
  simpa [Function.comp_def] using hcoe.mul_const z

set_option maxHeartbeats 800000 in
theorem ring_negative_projector {M : ℕ} (hM : 0 < M) (b : ℝ)
    {c : ℝ} (hc : c < 0) (r : ℤ) :
    Tendsto (fun T => ringShiftedKernel M b c (ringModeEnergy M (M/2) b c) T r)
      atTop (𝓝 ((∑ j ∈ Finset.range M,
        if j = M/2 ∨ j = M-M/2 then ringWave M j r else 0) / M)) := by
  let E := ringModeEnergy M (M/2) b c
  have hm : M/2 < M := by omega
  have hground := (ring_negative_minimum_iff hM hm b hc).2 (Or.inl rfl)
  have mode (j : ℕ) (hj : j ∈ Finset.range M) :
      Tendsto (fun T : ℝ => (Real.exp (-(ringModeEnergy M j b c-E)*T) : ℂ) * ringWave M j r)
        atTop (𝓝 (if j = M/2 ∨ j = M-M/2 then ringWave M j r else 0)) := by
    have hlt := Finset.mem_range.mp hj
    have hle : E ≤ ringModeEnergy M j b c := hground j hlt
    split_ifs with h
    · have hje := (ring_negative_minimum_iff hM hlt b hc).2 h (M/2) hm
      rw [show ringModeEnergy M j b c = E from le_antisymm hje hle]
      simp
    · have hgap : 0 < ringModeEnergy M j b c - E := by
        apply sub_pos.mpr
        exact lt_of_le_of_ne hle fun he => h ((ring_negative_minimum_iff hM hlt b hc).1
          (fun k hk => le_trans he.ge (hground k hk)))
      exact ring_decay hgap (ringWave M j r)
  exact (tendsto_finsetSum (Finset.range M) mode).div_const _

theorem ring_negative_even_limit {n : ℕ} (hn : 0 < n) (b : ℝ) {c : ℝ}
    (hc : c < 0) (r : ℤ) :
    Tendsto (fun T => ringShiftedKernel (2*n) b c (ringModeEnergy (2*n) n b c) T r)
      atTop (𝓝 ((-1 : ℂ)^r / (2*n))) := by
  have ha : 2*n/2 = n := by omega
  have hb : 2*n-n = n := by omega
  have hj : n ∈ Finset.range (2*n) := Finset.mem_range.mpr (by omega)
  simpa [ha, hb, hj, ring_even_ground_wave hn] using
    ring_negative_projector (M := 2*n) (by omega) b hc r

theorem ring_negative_odd_limit {n : ℕ} (hn : 0 < n) (b : ℝ) {c : ℝ}
    (hc : c < 0) (r : ℤ) :
    Tendsto (fun T => ringShiftedKernel (2*n+1) b c (ringModeEnergy (2*n+1) n b c) T r)
      atTop (𝓝 (2*(-1 : ℂ)^r*(Real.cos ((r : ℝ)*Real.pi/(2*n+1)) : ℂ) / (2*n+1))) := by
  have ha : (2*n+1)/2 = n := by omega
  have hb : 2*n+1-n = n+1 := by omega
  have h₀ : n ∈ Finset.range (2*n+1) := Finset.mem_range.mpr (by omega)
  have h₁ : n+1 ∈ Finset.range (2*n+1) := Finset.mem_range.mpr (by omega)
  have hterm (j : ℕ) : (if j=n ∨ j=n+1 then ringWave (2*n+1) j r else 0) =
      (if j=n then ringWave (2*n+1) j r else 0) +
      (if j=n+1 then ringWave (2*n+1) j r else 0) := by
    by_cases h : j=n
    · subst j
      simp
    · simp [h]
  simpa [ha, hb, hterm, Finset.sum_add_distrib, h₀, h₁, ring_odd_ground_waves] using
    ring_negative_projector (M := 2*n+1) (by omega) b hc r

/-- The absolute-energy and reference-energy conventions describe the same mode sum. -/
theorem ringShiftedKernel_zero_reference (M : ℕ) (b c T : ℝ) (r : ℤ) :
    ringShiftedKernel M b c 0 T r = rawRingKernel M b c T r := by
  simp only [ringShiftedKernel, sub_zero, rawRing_energy_sum, ringModeEnergy]

/-! ## Removing an integer-sector cutoff -/

/-- On the integer sectors a unit weight supported at n escapes to infinity.
Each fixed sector tends to zero although the full sum is one for every n. -/
theorem integer_escape :
    (∀ j : ℤ, Tendsto (fun n : ℕ => if j = (n : ℤ) then (1 : ℝ) else 0)
      atTop (𝓝 0)) ∧
    (∀ n : ℕ, HasSum (fun j : ℤ => if j = (n : ℤ) then (1 : ℝ) else 0) 1) := by
  constructor
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j.natAbs] with n hn
    simp [show j ≠ (n : ℤ) by omega]
  · intro n
    simpa using (hasSum_ite_eq (n : ℤ) (1 : ℝ))

/-- The windowed sum of the escaping unit mass. Removing the window and
taking the time limit give distinct answers in the two orders. -/
theorem integer_window_orders :
    LimitsDisagree (fun M n : ℕ =>
      ∑ j ∈ Finset.Icc (-(M : ℤ)) M, if j = (n : ℤ) then (1 : ℝ) else 0)
      atTop atTop := by
  have he (M n : ℕ) :
      (∑ j ∈ Finset.Icc (-(M : ℤ)) M, if j = (n : ℤ) then (1 : ℝ) else 0) =
        if n ≤ M then 1 else 0 := by
    simp [Finset.mem_Icc, show -(M : ℤ) ≤ n by omega]
  simp_rw [he]
  refine ⟨0, 1, zero_ne_one, ⟨fun _ => 0, ?_, tendsto_const_nhds⟩,
    ⟨fun _ => 1, ?_, tendsto_const_nhds⟩⟩
  · apply Eventually.of_forall
    intro M
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop M] with n hn
    simp [hn.not_ge]
  · apply Eventually.of_forall
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with M hM
    simp [hM]

open ChargeCutoff

/-- At angle 2π/3, take positive a and b and a kernel with K.w a 1 ≠ 0.
The total-charge regulator at charge one has no iterated limit under the
transform, convolution, expansion and offset hypotheses of `ChargeCutoff.Kernel`. -/
theorem integer_odd_twist (K : ChargeCutoff.Kernel) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : K.w a 1 ≠ 0) :
    ¬ ∃ L, IteratedLimit (fun N x =>
      total (2 * Real.pi / 3) N (inserted K a b 1) (K.w x) /
        total (2 * Real.pi / 3) N (K.w (a+b)) (K.w x)) atTop atTop L := by
  simpa using ChargeCutoff.no_outer K a b ha hb 1 one_ne_zero hw 1
    (q := 3) (by decide) (by decide) (by decide)

/-! ## Source records -/

def doubleWell_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-32"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_105.doubleWell_source_amplitudes"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2103
    lineEnd := 2110
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def parity_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-32"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_105.parity_ratio"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2103
    lineEnd := 2110
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def finiteRatio_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_105.finite_ratio_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2096
    lineEnd := 2116
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def ring_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#CLAIM-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_105.ring_limits_commute"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2096
    lineEnd := 2116
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

end

end LeanHEP.Topics.StrongCP.Extensions.T001_105
