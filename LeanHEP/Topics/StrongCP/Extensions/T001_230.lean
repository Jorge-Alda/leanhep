/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_92
import LeanHEP.Topics.StrongCP.Extensions.T001_226
import LeanHEP.Topics.StrongCP.Extensions.T001_103
import LeanHEP.Topics.StrongCP.Extensions.T001_177
import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Pendulum Lowest-Band Trace, Fourier-Projected Bessel Weight, Shift Basis, and Spectral Subtraction

Formalizes the lowest-band quantum-pendulum model of `Aghaie:2026pkf` (`arXiv:2601.18248v2`,
`revised_manuscript.tex`, `#EQ-25..#EQ-27`, `#EQ-35..#EQ-39`, `#EQ-42`, `#EQ-44..#EQ-47`), building directly
on `T001_226` (fixed-cutoff pendulum trace and Dirichlet kernel), `T001_92` / `T001_103` (dilute-gas
Poisson–Bessel sums), and `T001_177` / `T001_83` (`ℓ²(ℤ, ℂ)` localized-well lattice shift).
WKB/bounce instanton derivations and continuum 4D QCD analogies are kept strictly separate.

## Summary of Results

1. **Lowest-band dispersion, trace, and curvature (`Aghaie:2026pkf#EQ-25..#EQ-27`, `#EQ-35`,
   `#CLAIM-18`):**
   - `pendulumEnergy Estar Δ θ = Estar - 2 * Δ * Real.cos θ` (`#EQ-25` at `Estar = ω / 2`,
     `Δ = K * exp (-S)`) and `pendulumTrace Estar Δ θ β = Real.exp (-β * pendulumEnergy Estar Δ θ)`
     (`#EQ-26`, strictly positive for all `Estar, Δ, θ, β : ℝ`, `pendulumTrace_pos`).
   - `pendulumFreeEnergy_eq` (`β ≠ 0`) and `tendsto_pendulumFreeEnergy` (`β → ∞`, `#EQ-35`):
     `-(1 / β) * Real.log (pendulumTrace Estar Δ θ β) = pendulumEnergy Estar Δ θ`.
   - `pendulumEnergy_secondDeriv`, `pendulumTrace_curvature` (`β ≠ 0`),
     `tendsto_pendulumTrace_curvature` (`β → ∞`), and `pendulumCurvature_sign_classification`
     (`#EQ-27`): both `deriv (deriv (pendulumEnergy Estar Δ)) θ` and
     `-(1 / β) * deriv (deriv (fun φ => Real.log (pendulumTrace Estar Δ φ β))) θ` equal
     `2 * Δ * Real.cos θ`, which vanishes iff `Δ = 0 ∨ Real.cos θ = 0` and is positive iff
     `(0 < Δ ∧ 0 < Real.cos θ) ∨ (Δ < 0 ∧ Real.cos θ < 0)`.

2. **Fourier projection, modified-Bessel single-winding weight, and printed `#EQ-36`/`#EQ-37`
   discrepancies (`Aghaie:2026pkf#EQ-36..#EQ-38`, `#DEF-14`):**
   - `fourierProj_pendulumTrace` (`#EQ-38`): for all `Estar, Δ, β : ℝ` and `k : ℤ`,
     `(1 / (2 π)) ∫_0^{2π} exp(-i k θ) * pendulumTrace Estar Δ θ β dθ = pendulumSectorWeight Estar Δ β k`,
     where `pendulumSectorWeight Estar Δ β k = exp(-β Estar) * besselI k (2 * Δ * β)`.
   - `hasSum_pendulumSectorWeight` (`#EQ-37` with corrected denominator `m! * (|k| + m)!`) and
     `hasSum_pendulumTrace_fourier` (`#DEF-14`): exact `HasSum` over `m : ℕ` (via
     `T001_92.hasSum_bessel_series`) and over `k : ℤ` (via `T001_103.full_by_sector`).
   - `eq36_printed_bessel_discrepancy` (`#EQ-36`, L825): the printed series
     `printedBesselL825 n x = ∑' m, (2 x)^(n + 2m) / (m! (m + n)!)` equals `besselI n (4 * x)` for
     all `n : ℕ, x : ℝ`, and agrees with `besselI n x` (or `besselI n (2 * x)`) **if and only if**
     `x = 0`.
   - `eq37_printed_sector_discrepancy` (`#EQ-37`, L831): the printed series stripped of
     `exp(-ω β / 2)`, `printedSectorSeriesL831 k u = ∑' m, u^(|k| + 2m) / (|k|! (|k| + m)!)`,
     equals `exp (u²)` at `k = 0`, agrees with `besselI k (2 * u)` iff `u = 0` for `|k| ∈ {0, 1}`,
     and satisfies `printedSectorSeriesL831 2 1 < besselI 2 2` at `k = 2, u = 1`.

3. **Angle-averaged mixture and order-of-limits contrast (`Aghaie:2026pkf#EQ-39`, `#EQ-40`,
   `#EQ-42`, `#DEF-15`, `#DEF-16`, `#CLAIM-21`, `#CLAIM-23`, `#CLAIM-26`):**
   - `fourierKernel_eq_coeff`, `pendulumTruncatedTrace_eq_T001_226_Z`, and
     `pendulumTruncatedTrace_eq_complex_mixture` (`#EQ-39`): for all `N : ℕ` and
     `Estar, Δ, θ, β : ℝ`, the finite-cutoff sum `pendulumTruncatedTrace N Estar Δ θ β` equals
     `T001_226.Z` at `Estar = ω / 2, Δ = K * exp (-S)` and satisfies the exact complex Dirichlet-kernel
     convolution `(1 / (2 π)) ∫_0^{2π} fourierKernel N θ θ' * pendulumTrace Estar Δ θ' β dθ'`.
   - `tendsto_pendulumTruncatedTrace_atTop_cutoff` and `pendulum_order_of_limits_freeEnergy`
     (`#CLAIM-21`, `#CLAIM-23`, `#CLAIM-26`): removing `N → ∞` at fixed `β` recovers
     `pendulumTrace`, and then taking `β → ∞` (or evaluating `-(1 / β) * Real.log (pendulumTrace ...)`
     at any `β ≠ 0`) gives free energy `ω / 2 - 2 K exp(-S) cos θ`, whereas taking `β → ∞` of
     `-Real.log |pendulumTruncatedTrace N ...| / β` at fixed `N : ℕ` (`K > 0`, via
     `T001_226.log_abs_limit`) gives `ω / 2 - 2 K exp(-S)` (strictly different iff `Real.cos θ ≠ 1`;
     and by `T001_226.cutoff_one_pi`, `T001_226.Z 1 π K S ω β < 0` eventually).
   - `eq42_printed_prefactor_discrepancy` (`#EQ-42`, L869): for `K > 0` and any `θ, S : ℝ`, at
     cutoff `N = 0`, the ratio of the printed L869 prefactor `(1/2) √(π / (K exp(-S)))` to
     `T001_226.leading 0 θ K S` equals `π ≠ 1`.

4. **Localized-well shift basis, tight-binding Hamiltonian, and discrete time-slicing
   (`Aghaie:2026pkf#DEF-17`, `#EQ-44..#EQ-46`):**
   - On `AngleObservables.Lattice = ℓ²(ℤ, ℂ)` with `wellState n = lp.single 2 n 1` and
     `shiftOp = (shiftL2 1).toLinearIsometry.toContinuousLinearMap`: `wellState_orthonormal` and
     `shiftOp_wellState` (`shiftOp (wellState n) = wellState (n + 1)`, `#EQ-44`).
   - `shiftOp_thetaStatePos`, `shiftOp_thetaStateNeg`, and `eq45_eigenvalue_sign_mismatch`
     (`#EQ-45`, L906–909): the printed L908 sum `∑_{|n| ≤ M} exp(+i n θ) |2πn⟩` has approximate
     shift eigenvalue `exp(-i θ)` (boundary residual norm `√2`), while `∑_{|n| ≤ M} exp(-i n θ) |2πn⟩`
     has approximate eigenvalue `exp(+i θ)` (boundary residual norm `√2`), and
     `exp(-i θ) = exp(i θ) ↔ Real.sin θ = 0`.
   - `tightBindingH_thetaStateNeg`, `inner_wellState_exp_tightBindingH`, and
     `truncatedTrace_eq_wellState_sum`: for `tightBindingH Estar Δ = Estar · I - Δ · (U + U⁻¹)`
     on `ℓ²(ℤ, ℂ)`, `tightBindingH Estar Δ (thetaStateNeg M θ) - (pendulumEnergy Estar Δ θ) • thetaStateNeg M θ`
     is supported solely on the boundary sites `{M + 1, -M, -(M + 1), M}` (at most four sites;
     `-M` and `M` coincide at `M = 0`);
     `⟪wellState 0, NormedSpace.exp (-β • tightBindingH Estar Δ) (wellState k)⟫_ℂ` equals
     `pendulumSectorWeight Estar Δ β k` for all `Estar, Δ, β : ℝ` and `k : ℤ`; and pairing with
     `thetaStatePos N θ` recovers `pendulumTruncatedTrace N Estar Δ θ β`.
   - `timeSlicing_semigroup_and_eq46_discrepancy` (`#EQ-46`, L926): for any bounded operator
     `A : AngleObservables.Lattice →L[ℂ] AngleObservables.Lattice`, `T : ℝ`, and `N : ℕ` with `N ≠ 0`,
     `(NormedSpace.exp (-(T / N : ℂ) • A)) ^ N = NormedSpace.exp (-T • A)`,
     whereas `(NormedSpace.exp (-(T * N : ℂ) • A)) ^ N = NormedSpace.exp (-(T * N^2 : ℂ) • A)`,
     and `T * (N : ℝ)^2 = T ↔ T = 0 ∨ N = 1`.

5. **Spectral subtraction and curvature bound (`Aghaie:2026pkf#EQ-47`, `#EQ-27`, `#CLAIM-18`):**
   - `spectralSubtraction_eq_pendulumCurvature_iff` (`I > 0`):
     `1 / (4 π² I) - (1 / (2 π² I²)) * M = 2 * Δ ↔ M = (I / 2) * (1 - 8 π² I Δ)`.
   - `spectralSubtraction_le_freeRotor` and `pendulumCurvature_requires_excited_weight` (`I > 0`,
     `w k ≥ 0`, `ΔE k > 0`): `pendulumSpectralSusceptibility I w ΔE ≤ 1 / (4 π² I)` (with equality
     under `Summable (fun k => w k / ΔE k)` iff `∀ k, w k = 0`), and under
     `Summable (fun k => w k / ΔE k)`, matching `pendulumSpectralSusceptibility I w ΔE = 2 * Δ` with
     `2 * Δ < 1 / (4 π² I)` forces `8 π² I Δ < 1`, `∑' k, w k / ΔE k = (I / 2) * (1 - 8 π² I Δ) > 0`,
     and `∃ k, 0 < w k`.

Signed-By: `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_230

noncomputable section

open Complex Real Filter Topology Set Finset
open scoped InnerProductSpace lp
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.AnalyticInsertion (besselI)
open LeanHEP.Topics.StrongCP.SmallVolumeConverse (besselI_natAbs besselI_neg besselI_natCast_eq_tsum)
open LeanHEP.Topics.StrongCP.Extensions.T001_92 (hasSum_bessel_series summable_bessel_series)
open LeanHEP.Topics.StrongCP.Extensions.T001_226
open LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet (shiftL2 shiftL2_single)
open LeanHEP.Topics.StrongCP.AngleObservables (Lattice shift_add shift_zero)

local instance : NormedAlgebra ℚ (Lattice →L[ℂ] Lattice) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Lattice →L[ℂ] Lattice)

/-! ## Section 1: Lowest-Band Dispersion, Trace, and Curvature
(`Aghaie:2026pkf#EQ-25..#EQ-27`, `#EQ-35`, `#CLAIM-18`) -/

/-- Lowest-band pendulum dispersion `E₀(θ) = E_* - 2 Δ cos θ` (`Aghaie:2026pkf#EQ-25`, L715,
at `E_* = ω / 2`, `Δ = K exp(-S)`). -/
def pendulumEnergy (Estar Δ θ : ℝ) : ℝ :=
  Estar - 2 * Δ * Real.cos θ

/-- Lowest-band Euclidean trace `Z(θ, β) = exp(-β E₀(θ))` (`Aghaie:2026pkf#EQ-26`, L726). -/
def pendulumTrace (Estar Δ θ β : ℝ) : ℝ :=
  Real.exp (-β * pendulumEnergy Estar Δ θ)

/-- Explicit exponential expansion matching `Aghaie:2026pkf#EQ-26` (L726) at
`Estar = ω / 2`, `Δ = K * exp (-S)`. -/
theorem pendulumTrace_eq_exp (ω K S θ β : ℝ) :
    pendulumTrace (ω / 2) (K * Real.exp (-S)) θ β =
      Real.exp (-ω * β / 2 + 2 * K * β * Real.exp (-S) * Real.cos θ) := by
  unfold pendulumTrace pendulumEnergy
  apply congrArg Real.exp
  ring

theorem pendulumTrace_pos (Estar Δ θ β : ℝ) : 0 < pendulumTrace Estar Δ θ β :=
  Real.exp_pos _

/-- Exact free energy `-(1 / β) * log Z(θ, β) = E₀(θ)` for all `β ≠ 0` (`Aghaie:2026pkf#EQ-35`). -/
theorem pendulumFreeEnergy_eq (Estar Δ θ : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    -(1 / β) * Real.log (pendulumTrace Estar Δ θ β) = pendulumEnergy Estar Δ θ := by
  unfold pendulumTrace
  rw [Real.log_exp]
  field_simp [hβ]

/-- Infinite-time free energy limit `-(1 / β) * log Z(θ, β) → E₀(θ)` (`Aghaie:2026pkf#EQ-35`). -/
theorem tendsto_pendulumFreeEnergy (Estar Δ θ : ℝ) :
    Tendsto (fun β : ℝ => -(1 / β) * Real.log (pendulumTrace Estar Δ θ β))
      atTop (𝓝 (pendulumEnergy Estar Δ θ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (pendulumFreeEnergy_eq Estar Δ θ hβ.ne').symm

/-- Exact second derivative of the lowest band `E₀''(θ) = 2 Δ cos θ` (`Aghaie:2026pkf#EQ-27`). -/
theorem pendulumEnergy_secondDeriv (Estar Δ θ : ℝ) :
    deriv (deriv (pendulumEnergy Estar Δ)) θ = 2 * Δ * Real.cos θ := by
  have hd1 : deriv (pendulumEnergy Estar Δ) = fun φ => 2 * Δ * Real.sin φ := by
    ext φ
    unfold pendulumEnergy
    have h1 : HasDerivAt (fun x : ℝ => Estar) 0 φ := hasDerivAt_const φ Estar
    have h2 : HasDerivAt (fun x : ℝ => 2 * Δ * Real.cos x) (2 * Δ * (-Real.sin φ)) φ :=
      (Real.hasDerivAt_cos φ).const_mul (2 * Δ)
    exact ((h1.sub h2).congr_deriv (by ring)).deriv
  rw [hd1]
  exact ((Real.hasDerivAt_sin θ).const_mul (2 * Δ)).deriv

/-- Exact finite-`β` curvature `-(1 / β) ∂_θ² log Z(θ, β) = 2 Δ cos θ` for `β ≠ 0`
(`Aghaie:2026pkf#EQ-27`, L731–734). -/
theorem pendulumTrace_curvature (Estar Δ θ : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    -(1 / β) * deriv (deriv (fun φ => Real.log (pendulumTrace Estar Δ φ β))) θ =
      2 * Δ * Real.cos θ := by
  have hlog : (fun φ => Real.log (pendulumTrace Estar Δ φ β)) =
      fun φ => -β * pendulumEnergy Estar Δ φ := by
    ext φ; unfold pendulumTrace; exact Real.log_exp _
  have hd1 : deriv (fun φ => -β * pendulumEnergy Estar Δ φ) =
      fun φ => -β * (2 * Δ * Real.sin φ) := by
    ext φ
    unfold pendulumEnergy
    have h1 : HasDerivAt (fun x : ℝ => Estar) 0 φ := hasDerivAt_const φ Estar
    have h2 : HasDerivAt (fun x : ℝ => 2 * Δ * Real.cos x) (2 * Δ * (-Real.sin φ)) φ :=
      (Real.hasDerivAt_cos φ).const_mul (2 * Δ)
    exact (((h1.sub h2).congr_deriv (by ring)).const_mul (-β)).deriv
  have hd2 : deriv (fun φ => -β * (2 * Δ * Real.sin φ)) θ = -β * (2 * Δ * Real.cos θ) :=
    (((Real.hasDerivAt_sin θ).const_mul (2 * Δ)).const_mul (-β)).deriv
  rw [hlog, hd1, hd2]
  field_simp [hβ]

/-- Infinite-time limit of the lowest-band susceptibility (`Aghaie:2026pkf#EQ-27`, L731–734). -/
theorem tendsto_pendulumTrace_curvature (Estar Δ θ : ℝ) :
    Tendsto (fun β : ℝ => -(1 / β) * deriv (deriv (fun φ => Real.log (pendulumTrace Estar Δ φ β))) θ)
      atTop (𝓝 (2 * Δ * Real.cos θ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (pendulumTrace_curvature Estar Δ θ hβ.ne').symm

/-- Complete sign classification of the lowest-band curvature `2 Δ cos θ`. -/
theorem pendulumCurvature_sign_classification (Δ θ : ℝ) :
    (2 * Δ * Real.cos θ = 0 ↔ Δ = 0 ∨ Real.cos θ = 0) ∧
    (0 < 2 * Δ * Real.cos θ ↔ (0 < Δ ∧ 0 < Real.cos θ) ∨ (Δ < 0 ∧ Real.cos θ < 0)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      have h' : Δ * Real.cos θ = 0 := by linarith
      exact mul_eq_zero.mp h'
    · rintro (rfl | hc)
      · simp
      · simp [hc]
  · constructor
    · intro h
      have h' : 0 < Δ * Real.cos θ := by linarith
      exact mul_pos_iff.mp h'
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · positivity
      · nlinarith

/-! ## Section 2: Fourier Projection, Bessel Single-Winding Weight, and `#EQ-36`/`#EQ-37` Checks
(`Aghaie:2026pkf#EQ-36..#EQ-38`, `#DEF-14`) -/

/-- Single-winding weight `Z_k(β) = exp(-β E_*) I_{|k|}(2 Δ β)` (`Aghaie:2026pkf#EQ-37`, L832). -/
def pendulumSectorWeight (Estar Δ β : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-β * Estar) * besselI k (2 * Δ * β)

lemma pendulumSectorWeight_eq_natAbs (Estar Δ β : ℝ) (k : ℤ) :
    pendulumSectorWeight Estar Δ β k = Real.exp (-β * Estar) * besselI (k.natAbs : ℤ) (2 * Δ * β) := by
  unfold pendulumSectorWeight
  rw [besselI_natAbs]

/-- Reflection cancellation `∫_0^{2π} sin(k θ) exp(a + x cos θ) dθ = 0` for all `k : ℤ, a, x : ℝ`. -/
lemma integral_sin_mul_exp_cos_eq_zero (k : ℤ) (a x : ℝ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin ((k : ℝ) * θ) * Real.exp (a + x * Real.cos θ) = 0 := by
  let f : ℝ → ℝ := fun θ => Real.sin ((k : ℝ) * θ) * Real.exp (a + x * Real.cos θ)
  have hc : Continuous f := by unfold f; fun_prop
  have hr : (∫ θ in (0 : ℝ)..Real.pi, f (2 * Real.pi - θ)) = ∫ θ in Real.pi..2 * Real.pi, f θ := by
    rw [intervalIntegral.integral_comp_sub_left f, sub_zero,
      show 2 * Real.pi - Real.pi = Real.pi by ring]
  change (∫ θ in (0 : ℝ)..2 * Real.pi, f θ) = 0
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2 * Real.pi)), ← hr,
    ← intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)]
  have hzero : ∀ θ : ℝ, f θ + f (2 * Real.pi - θ) = 0 := by
    intro θ
    dsimp only [f]
    rw [Real.cos_two_pi_sub,
      show (k : ℝ) * (2 * Real.pi - θ) = -((k : ℝ) * θ) + (k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]
    ring
  simp_rw [hzero]
  simp

/-- **Exact Fourier projection recovers the modified-Bessel single-winding weight
(`Aghaie:2026pkf#EQ-38`, L843):**
for all `Estar, Δ, β : ℝ` and `k : ℤ`,
`(1 / (2 π)) ∫_0^{2π} exp(-i k θ) * pendulumTrace Estar Δ θ β dθ = pendulumSectorWeight Estar Δ β k`. -/
theorem fourierProj_pendulumTrace (Estar Δ β : ℝ) (k : ℤ) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp (-((k : ℂ) * Complex.I * (θ : ℂ))) * (pendulumTrace Estar Δ θ β : ℂ)) =
      (pendulumSectorWeight Estar Δ β k : ℂ) := by
  have hsplit : ∀ θ : ℝ,
      Complex.exp (-((k : ℂ) * Complex.I * (θ : ℂ))) * (pendulumTrace Estar Δ θ β : ℂ) =
        ((Real.cos ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ) : ℝ) : ℂ) +
        (-Complex.I) *
          ((Real.sin ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ) : ℝ) : ℂ) := by
    intro θ
    have hexp : Complex.exp (-((k : ℂ) * Complex.I * (θ : ℂ))) =
        (Real.cos ((k : ℝ) * θ) : ℂ) - Complex.I * (Real.sin ((k : ℝ) * θ) : ℂ) := by
      rw [show -((k : ℂ) * Complex.I * (θ : ℂ)) = (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_ofReal_mul_I]
      rw [show -(k : ℝ) * θ = -((k : ℝ) * θ) by ring, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have htr : pendulumTrace Estar Δ θ β = Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ) := by
      unfold pendulumTrace pendulumEnergy; apply congrArg Real.exp; ring
    rw [hexp, htr]
    push_cast; ring
  have hcongr : (∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-((k : ℂ) * Complex.I * (θ : ℂ))) * (pendulumTrace Estar Δ θ β : ℂ)) =
      (∫ θ in (0 : ℝ)..2 * Real.pi,
        ((Real.cos ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ) : ℝ) : ℂ)) +
      (-Complex.I) * (∫ θ in (0 : ℝ)..2 * Real.pi,
        ((Real.sin ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ) : ℝ) : ℂ)) := by
    have hI1 : IntervalIntegrable
        (fun θ : ℝ => ((Real.cos ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ) : ℝ) : ℂ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun θ : ℝ =>
          Real.cos ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ))).intervalIntegrable _ _
    have hI2 : IntervalIntegrable
        (fun θ : ℝ => (-Complex.I) *
          ((Real.sin ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ) : ℝ) : ℂ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (by fun_prop : Continuous fun θ : ℝ =>
          Real.sin ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ)))).intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI1 hI2]
    exact intervalIntegral.integral_congr fun θ _ => hsplit θ
  rw [hcongr, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_sin_mul_exp_cos_eq_zero k (-β * Estar) (2 * Δ * β),
    Complex.ofReal_zero, mul_zero, add_zero]
  have hcos : (∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.cos ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ)) =
      2 * Real.pi * pendulumSectorWeight Estar Δ β k := by
    have hm := T001_226.mode_integral k 0 (-β * Estar) (2 * Δ * β)
    have hrew : (∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.cos ((k : ℝ) * θ) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ)) =
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.cos ((0 - θ) * (k : ℝ)) * Real.exp (-β * Estar + 2 * Δ * β * Real.cos θ) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [show (0 - θ) * (k : ℝ) = -((k : ℝ) * θ) by ring, Real.cos_neg]
    rw [hrew, hm, zero_mul, Real.cos_zero, mul_one]
    unfold pendulumSectorWeight besselI
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hπ]
  rw [hcos, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  have h2π : 2 * Real.pi ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel_left₀ h2π]

/-- **Exact corrected `#EQ-37` (L831–832) single-winding series:**
for all `Estar, Δ, β : ℝ` and `k : ℤ`, replacing the printed `|k|! (|k| + m)!` denominator with
`m! (|k| + m)!` sums to `pendulumSectorWeight Estar Δ β k = exp(-β E_*) I_{|k|}(2 Δ β)`. -/
theorem hasSum_pendulumSectorWeight (Estar Δ β : ℝ) (k : ℤ) :
    HasSum (fun m : ℕ =>
      Real.exp (-β * Estar) * (Δ * β) ^ (k.natAbs + 2 * m) /
        ((m.factorial : ℝ) * ((k.natAbs + m).factorial : ℝ)))
      (pendulumSectorWeight Estar Δ β k) := by
  rw [pendulumSectorWeight_eq_natAbs]
  have h := (hasSum_bessel_series k.natAbs (Δ * β)).mul_left (Real.exp (-β * Estar))
  rw [show 2 * (Δ * β) = 2 * Δ * β by ring] at h
  refine h.congr_fun fun m => ?_
  rw [show k.natAbs + 2 * m = k.natAbs + m + m by omega]
  ring

/-- **Full Fourier reconstruction (`Aghaie:2026pkf#DEF-14`, L820):**
for all `Estar, Δ, θ, β : ℝ`, summing `pendulumSectorWeight Estar Δ β k * exp(i k θ)` over `k : ℤ`
recovers `pendulumTrace Estar Δ θ β`. -/
theorem hasSum_pendulumTrace_fourier (Estar Δ θ β : ℝ) :
    HasSum (fun k : ℤ =>
      (pendulumSectorWeight Estar Δ β k : ℂ) * Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)))
      (pendulumTrace Estar Δ θ β : ℂ) := by
  have h0 := T001_103.full_by_sector (Δ * β) θ
  rw [(T001_103.full_sum (Δ * β) θ).tsum_eq] at h0
  have h1 := h0.mul_left (Real.exp (-β * Estar) : ℂ)
  have hrhs : (Real.exp (-β * Estar) : ℂ) * (T001_103.partition (Δ * β) θ : ℂ) =
      (pendulumTrace Estar Δ θ β : ℂ) := by
    unfold T001_103.partition pendulumTrace pendulumEnergy
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    apply congrArg Complex.ofReal
    apply congrArg Real.exp
    ring
  rw [hrhs] at h1
  refine h1.congr_fun fun k => ?_
  rw [T001_92.sectorZ_eq_besselI]
  unfold pendulumSectorWeight
  rw [OddRootOfUnityClassification.phaseExp_zpow, Complex.ofReal_mul]
  have hexp : Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
    apply congrArg Complex.exp; ring
  rw [hexp, show 2 * (Δ * β) = 2 * Δ * β by ring]
  rw [mul_assoc, mul_comm (besselI k (2 * Δ * β) : ℂ)]

/-- Printed Bessel series of `Aghaie:2026pkf#EQ-36` (L825):
`∑' m, (2 x)^(n + 2 m) / (m! * (m + n)!)` (replaces `x / 2` by `2 * x`, an extra factor of `4` in the argument). -/
def printedBesselL825 (n : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, (2 * x) ^ (n + 2 * m) / ((m.factorial : ℝ) * ((m + n).factorial : ℝ))

/-- **Printed `#EQ-36` (L825) discrepancy:**
for every `n : ℕ` and `x : ℝ`, `printedBesselL825 n x = besselI n (4 * x)`, so it equals
`besselI n x` **iff** `x = 0` and equals `besselI n (2 * x)` **iff** `x = 0`. -/
theorem eq36_printed_bessel_discrepancy (n : ℕ) (x : ℝ) :
    printedBesselL825 n x = besselI (n : ℤ) (4 * x) ∧
    (printedBesselL825 n x = besselI (n : ℤ) x ↔ x = 0) ∧
    (printedBesselL825 n x = besselI (n : ℤ) (2 * x) ↔ x = 0) := by
  have h4x : printedBesselL825 n x = besselI (n : ℤ) (4 * x) := by
    unfold printedBesselL825
    have h := (hasSum_bessel_series n (2 * x)).tsum_eq
    rw [show 2 * (2 * x) = 4 * x by ring] at h
    rw [← h]
    refine tsum_congr fun m => ?_
    rw [show n + 2 * m = n + m + m by omega, add_comm m n, mul_comm (m.factorial : ℝ)]
  have hstrict : ∀ {a b : ℝ}, 0 < a → a < b → x ≠ 0 →
      besselI (n : ℤ) (2 * (a * x)) ≠ besselI (n : ℤ) (2 * (b * x)) := by
    intro a b ha hab hx heq
    have hsub0 : besselI (n : ℤ) (2 * (b * x)) - besselI (n : ℤ) (2 * (a * x)) = 0 := by linarith
    have hdiff := (hasSum_bessel_series n (b * x)).sub (hasSum_bessel_series n (a * x))
    have hsum_pos : 0 < ∑' m : ℕ,
        ((b ^ (n + 2 * m) - a ^ (n + 2 * m)) * (x ^ 2) ^ m) /
          (((n + m).factorial : ℝ) * (m.factorial : ℝ)) := by
      have hsumm : Summable fun m : ℕ =>
          ((b ^ (n + 2 * m) - a ^ (n + 2 * m)) * (x ^ 2) ^ m) /
            (((n + m).factorial : ℝ) * (m.factorial : ℝ)) := by
        have hs := ((summable_bessel_series n (b * x)).sub (summable_bessel_series n (a * x))).mul_left (x ^ n)⁻¹
        refine hs.congr fun m => ?_
        have hxn : x ^ n ≠ 0 := pow_ne_zero n hx
        have heq1 : (b * x) ^ (n + m + m) = x ^ n * (b ^ (n + 2 * m) * (x ^ 2) ^ m) := by
          rw [mul_pow, show n + m + m = n + 2 * m by omega, pow_add, pow_mul]; ring
        have heq2 : (a * x) ^ (n + m + m) = x ^ n * (a ^ (n + 2 * m) * (x ^ 2) ^ m) := by
          rw [mul_pow, show n + m + m = n + 2 * m by omega, pow_add, pow_mul]; ring
        rw [heq1, heq2]
        field_simp [hxn]
      have hnn : ∀ m : ℕ, 0 ≤ ((b ^ (n + 2 * m) - a ^ (n + 2 * m)) * (x ^ 2) ^ m) /
          (((n + m).factorial : ℝ) * (m.factorial : ℝ)) := by
        intro m
        have hpow : a ^ (n + 2 * m) ≤ b ^ (n + 2 * m) := pow_le_pow_left₀ ha.le hab.le _
        have hsub : 0 ≤ b ^ (n + 2 * m) - a ^ (n + 2 * m) := sub_nonneg.mpr hpow
        positivity
      have h1_pos : 0 < ((b ^ (n + 2 * 1) - a ^ (n + 2 * 1)) * (x ^ 2) ^ 1) /
          (((n + 1).factorial : ℝ) * ((1 : ℕ).factorial : ℝ)) := by
        have hpow : a ^ (n + 2 * 1) < b ^ (n + 2 * 1) :=
          pow_lt_pow_left₀ hab ha.le (by omega)
        have hsub : 0 < b ^ (n + 2 * 1) - a ^ (n + 2 * 1) := sub_pos.mpr hpow
        have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
        positivity
      exact lt_of_lt_of_le h1_pos (hsumm.le_tsum 1 (fun m _ => hnn m))
    rw [← hdiff.tsum_eq] at hsub0
    have hfac : (∑' m : ℕ,
        ((b * x) ^ (n + m + m) / (((n + m).factorial : ℝ) * (m.factorial : ℝ)) -
          (a * x) ^ (n + m + m) / (((n + m).factorial : ℝ) * (m.factorial : ℝ)))) =
        x ^ n * ∑' m : ℕ,
          ((b ^ (n + 2 * m) - a ^ (n + 2 * m)) * (x ^ 2) ^ m) /
            (((n + m).factorial : ℝ) * (m.factorial : ℝ)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [mul_pow, mul_pow, show n + m + m = n + 2 * m by omega, pow_add, pow_add, pow_mul, pow_mul]
      ring
    rw [hfac] at hsub0
    rcases mul_eq_zero.mp hsub0 with hxn | hpos0
    · exact pow_ne_zero n hx hxn
    · linarith
  refine ⟨h4x, ?_, ?_⟩
  · constructor
    · intro h
      by_contra hx
      have hne := hstrict (a := (1 / 2 : ℝ)) (b := 2) (by norm_num) (by norm_num) hx
      rw [show 2 * ((1 / 2 : ℝ) * x) = x by ring, show 2 * (2 * x) = 4 * x by ring] at hne
      exact hne (h4x.symm.trans h).symm
    · intro hx; rw [h4x, hx]; simp
  · constructor
    · intro h
      by_contra hx
      have hne := hstrict (a := 1) (b := 2) (by norm_num) (by norm_num) hx
      rw [one_mul, show 2 * (2 * x) = 4 * x by ring] at hne
      exact hne (h4x.symm.trans h).symm
    · intro hx; rw [h4x, hx]; simp

/-- Printed single-winding series of `Aghaie:2026pkf#EQ-37` (L831, stripped of `exp(-ω β / 2)`):
`∑' m, u^(|k| + 2 m) / (|k|! * (|k| + m)!)` (replaces `m!` by `|k|!`). -/
def printedSectorSeriesL831 (k : ℤ) (u : ℝ) : ℝ :=
  ∑' m : ℕ, u ^ (k.natAbs + 2 * m) / ((k.natAbs.factorial : ℝ) * ((k.natAbs + m).factorial : ℝ))

/-- **Printed `#EQ-37` (L831) discrepancy:**
(1) at `k = 0`, `printedSectorSeriesL831 0 u = exp (u²)` for all `u : ℝ`;
(2) for `|k| ∈ {0, 1}`, `printedSectorSeriesL831 k u = besselI k (2 * u) ↔ u = 0`;
(3) at `k = 2, u = 1`, `printedSectorSeriesL831 2 1 < besselI 2 2`. -/
theorem eq37_printed_sector_discrepancy :
    (∀ u : ℝ, printedSectorSeriesL831 0 u = Real.exp (u ^ 2)) ∧
    (∀ k : ℤ, k.natAbs ≤ 1 → ∀ u : ℝ,
      printedSectorSeriesL831 k u = besselI k (2 * u) ↔ u = 0) ∧
    printedSectorSeriesL831 2 1 < besselI 2 2 := by
  have hexp0 : ∀ u : ℝ, printedSectorSeriesL831 0 u = Real.exp (u ^ 2) := by
    intro u
    unfold printedSectorSeriesL831
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine tsum_congr fun m => ?_
    simp [pow_mul]
  have hsumm_L831 : ∀ (n : ℕ) (u : ℝ),
      Summable fun m : ℕ => u ^ (n + 2 * m) / ((n.factorial : ℝ) * ((n + m).factorial : ℝ)) := by
    intro n u
    have h1 := (Real.summable_pow_div_factorial (u ^ 2)).mul_left (|u| ^ n / (n.factorial : ℝ))
    refine Summable.of_norm_bounded h1 fun m => ?_
    rw [Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n.factorial : ℝ) * ((n + m).factorial : ℝ))]
    have hfac : (m.factorial : ℝ) ≤ ((n + m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left m n)
    have hpow : |u| ^ (n + 2 * m) = |u| ^ n * (u ^ 2) ^ m := by
      rw [pow_add, pow_mul, sq_abs]
    rw [hpow]
    calc
      |u| ^ n * (u ^ 2) ^ m / ((n.factorial : ℝ) * ((n + m).factorial : ℝ))
        = (|u| ^ n / (n.factorial : ℝ)) * ((u ^ 2) ^ m / ((n + m).factorial : ℝ)) := by ring
      _ ≤ (|u| ^ n / (n.factorial : ℝ)) * ((u ^ 2) ^ m / (m.factorial : ℝ)) := by
          gcongr
  refine ⟨hexp0, ?_, ?_⟩
  · intro k hk u
    rw [← besselI_natAbs k (2 * u)]
    set n : ℕ := k.natAbs
    have hn1 : (n.factorial : ℝ) = 1 := by
      interval_cases n <;> norm_num
    constructor
    · intro heq
      by_contra hu
      have hsub0 : printedSectorSeriesL831 k u - besselI (n : ℤ) (2 * u) = 0 := by linarith
      unfold printedSectorSeriesL831 at hsub0
      change (∑' m : ℕ, u ^ (n + 2 * m) / ((n.factorial : ℝ) * ((n + m).factorial : ℝ))) -
        besselI (n : ℤ) (2 * u) = 0 at hsub0
      have hdiff := ((hsumm_L831 n u).hasSum.sub (hasSum_bessel_series n u)).tsum_eq
      rw [← hdiff] at hsub0
      have hfac : (∑' m : ℕ,
          (u ^ (n + 2 * m) / ((n.factorial : ℝ) * ((n + m).factorial : ℝ)) -
            u ^ (n + m + m) / (((n + m).factorial : ℝ) * (m.factorial : ℝ)))) =
          u ^ n * ∑' m : ℕ,
            ((1 - 1 / (m.factorial : ℝ)) * (u ^ 2) ^ m) / ((n + m).factorial : ℝ) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [hn1, one_mul, show n + m + m = n + 2 * m by omega, pow_add, pow_mul]
        have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
        have hfnm : ((n + m).factorial : ℝ) ≠ 0 := by positivity
        field_simp [hfm, hfnm]
      rw [hfac] at hsub0
      have hsumm_g : Summable fun m : ℕ =>
          ((1 - 1 / (m.factorial : ℝ)) * (u ^ 2) ^ m) / ((n + m).factorial : ℝ) := by
        have hs := ((hsumm_L831 n u).sub (summable_bessel_series n u)).mul_left (u ^ n)⁻¹
        refine hs.congr fun m => ?_
        have hun : u ^ n ≠ 0 := pow_ne_zero n hu
        have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
        have hfnm : ((n + m).factorial : ℝ) ≠ 0 := by positivity
        rw [hn1, one_mul, show n + m + m = n + 2 * m by omega, pow_add, pow_mul]
        field_simp [hun, hfm, hfnm]
      have hnn : ∀ m : ℕ, 0 ≤ ((1 - 1 / (m.factorial : ℝ)) * (u ^ 2) ^ m) / ((n + m).factorial : ℝ) := by
        intro m
        have h1le : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
        have hsub : 0 ≤ 1 - 1 / (m.factorial : ℝ) := by
          rw [sub_nonneg, div_le_one (by positivity)]; exact h1le
        positivity
      have h2_pos : 0 < ((1 - 1 / ((2 : ℕ).factorial : ℝ)) * (u ^ 2) ^ 2) / ((n + 2).factorial : ℝ) := by
        have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
        have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        rw [hfac2]
        have hhalf : (0 : ℝ) < 1 - 1 / 2 := by norm_num
        positivity
      have hpos := lt_of_lt_of_le h2_pos (hsumm_g.le_tsum 2 (fun m _ => hnn m))
      rcases mul_eq_zero.mp hsub0 with hun | hzero
      · exact pow_ne_zero n hu hun
      · linarith
    · intro hu
      subst hu
      unfold printedSectorSeriesL831
      have h0 := (hasSum_bessel_series n 0).tsum_eq
      rw [mul_zero] at h0
      rw [mul_zero, ← h0]
      change (∑' m : ℕ, (0 : ℝ) ^ (n + 2 * m) / ((n.factorial : ℝ) * ((n + m).factorial : ℝ))) = _
      refine tsum_congr fun m => ?_
      rw [hn1, one_mul, show n + m + m = n + 2 * m by omega]
      cases m with
      | zero => simp
      | succ m =>
        have hne : n + 2 * (m + 1) ≠ 0 := by omega
        simp [zero_pow hne]
  · -- k = 2, u = 1: printedSectorSeriesL831 2 1 = (exp 1 - 2) / 2 < 2 / 3 ≤ besselI 2 2
    have hL : printedSectorSeriesL831 2 1 = (Real.exp 1 - 2) / 2 := by
      unfold printedSectorSeriesL831
      have h1 : (∑' m : ℕ, (1 : ℝ) ^ (2 + 2 * m) / (((2 : ℕ).factorial : ℝ) * ((2 + m).factorial : ℝ))) =
          (1 / 2 : ℝ) * ∑' m : ℕ, (1 : ℝ) / ((m + 2).factorial : ℝ) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m => ?_
        have hf2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
        rw [one_pow, hf2, add_comm 2 m]
        ring
      have hshift : (∑' m : ℕ, (1 : ℝ) / ((m + 2).factorial : ℝ)) = Real.exp 1 - 2 := by
        have hexp : HasSum (fun k : ℕ => (1 : ℝ) / (k.factorial : ℝ)) (Real.exp 1) := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
          simpa [one_pow] using (Real.summable_pow_div_factorial (1 : ℝ)).hasSum
        rw [← hasSum_nat_add_iff' 2] at hexp
        have hsum2 : (∑ i ∈ Finset.range 2, (1 : ℝ) / (i.factorial : ℝ)) = 2 := by
          simp [Finset.sum_range_succ]; norm_num
        rw [hsum2] at hexp
        exact hexp.tsum_eq
      change (∑' m : ℕ, (1 : ℝ) ^ (2 + 2 * m) / (((2 : ℕ).factorial : ℝ) * ((2 + m).factorial : ℝ))) = _
      rw [h1, hshift]; ring
    have hR : (2 / 3 : ℝ) ≤ besselI 2 2 := by
      have hb := hasSum_bessel_series 2 1
      rw [show 2 * (1 : ℝ) = 2 by ring] at hb
      change (2 / 3 : ℝ) ≤ besselI ((2 : ℕ) : ℤ) 2
      rw [← hb.tsum_eq]
      have h2 := hb.summable.sum_le_tsum (Finset.range 2) (fun m _ => by positivity)
      have hval : (∑ m ∈ Finset.range 2, (1 : ℝ) ^ (2 + m + m) / (((2 + m).factorial : ℝ) * (m.factorial : ℝ))) =
          2 / 3 := by
        simp [Finset.sum_range_succ, Nat.factorial]
        norm_num
      linarith
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith

/-! ## Section 3: Angle-Averaged Mixture and Order-of-Limits Contrast
(`Aghaie:2026pkf#EQ-39`, `#EQ-40`, `#EQ-42`, `#DEF-15`, `#DEF-16`, `#CLAIM-21`, `#CLAIM-23`, `#CLAIM-26`) -/

/-- Complex Dirichlet Fourier kernel `f(θ'; θ, N) = ∑_{j=-N}^N exp(i j (θ - θ'))`
(`Aghaie:2026pkf#DEF-16`, L853). -/
def fourierKernel (N : ℕ) (θ θ' : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp ((j : ℂ) * Complex.I * ((θ - θ' : ℝ) : ℂ))

/-- Exact equality between `fourierKernel` and `T001_226.coeff N (θ - θ') 0`. -/
theorem fourierKernel_eq_coeff (N : ℕ) (θ θ' : ℝ) :
    fourierKernel N θ θ' = (T001_226.coeff N (θ - θ') 0 : ℂ) := by
  rw [T001_226.coeff_zero_eq_kernel]
  unfold fourierKernel T001_166.dirichletKernel
  refine Finset.sum_congr rfl fun j _ => ?_
  apply congrArg Complex.exp
  push_cast; ring

/-- Truncated lowest-band pendulum trace `Z(θ, β; N) = ∑_{k=-N}^N cos(k θ) Z_k(β)`
(`Aghaie:2026pkf#DEF-15`, L837). -/
def pendulumTruncatedTrace (N : ℕ) (Estar Δ θ β : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Real.cos (θ * (k : ℝ)) * pendulumSectorWeight Estar Δ β k

/-- Exact identification with `T001_226.Z` at `Estar = ω / 2`, `Δ = K * exp (-S)`. -/
theorem pendulumTruncatedTrace_eq_T001_226_Z (N : ℕ) (θ K S ω β : ℝ) :
    pendulumTruncatedTrace N (ω / 2) (K * Real.exp (-S)) θ β =
      T001_226.Z N θ K S ω β := by
  unfold pendulumTruncatedTrace pendulumSectorWeight T001_226.Z T001_226.rate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show -β * (ω / 2) = -ω * β / 2 by ring,
    show 2 * (K * Real.exp (-S)) * β = 2 * K * Real.exp (-S) * β by ring]
  ring

/-- **Angle-averaged mixture identity (`Aghaie:2026pkf#EQ-39`, L848):**
for all `N : ℕ` and `Estar, Δ, θ, β : ℝ`,
`pendulumTruncatedTrace N Estar Δ θ β = (1 / (2 π)) ∫_0^{2π} f(θ'; θ, N) Z(θ', β) dθ'`. -/
theorem pendulumTruncatedTrace_eq_complex_mixture (N : ℕ) (Estar Δ θ β : ℝ) :
    (pendulumTruncatedTrace N Estar Δ θ β : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ' in (0 : ℝ)..2 * Real.pi,
          fourierKernel N θ θ' * (pendulumTrace Estar Δ θ' β : ℂ) := by
  have heven : ∀ k : ℤ, pendulumSectorWeight Estar Δ β (-k) = pendulumSectorWeight Estar Δ β k := by
    intro k; unfold pendulumSectorWeight; rw [besselI_neg]
  unfold pendulumTruncatedTrace
  rw [T001_226.cosine_sum_eq_exp N θ (pendulumSectorWeight Estar Δ β) heven]
  have hsum : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) * (pendulumSectorWeight Estar Δ β k : ℂ)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          ∫ θ' in (0 : ℝ)..2 * Real.pi,
            Complex.exp ((k : ℂ) * Complex.I * ((θ - θ' : ℝ) : ℂ)) *
              (pendulumTrace Estar Δ θ' β : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← fourierProj_pendulumTrace Estar Δ β k, mul_left_comm, ← intervalIntegral.integral_const_mul]
    apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
    refine intervalIntegral.integral_congr fun θ' _ => ?_
    rw [← mul_assoc, ← Complex.exp_add]
    apply congrArg (· * (pendulumTrace Estar Δ θ' β : ℂ))
    apply congrArg Complex.exp
    push_cast; ring
  rw [hsum, ← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum
      (f := fun (k : ℤ) (θ' : ℝ) =>
        Complex.exp ((k : ℂ) * Complex.I * ((θ - θ' : ℝ) : ℂ)) * (pendulumTrace Estar Δ θ' β : ℂ))
      (fun _ _ => Continuous.intervalIntegrable (by unfold pendulumTrace pendulumEnergy; fun_prop) _ _)]
  apply congrArg (((1 / (2 * Real.pi) : ℝ) : ℂ) * ·)
  refine intervalIntegral.integral_congr fun θ' _ => ?_
  unfold fourierKernel
  rw [Finset.sum_mul]

/-- Symmetric integer-interval partial sums of a summable `ℤ → ℂ` series converge to its `tsum`. -/
lemma tendsto_sum_Icc_complex {f : ℤ → ℂ} (hf : Summable f) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k) atTop (𝓝 (∑' k : ℤ, f k)) := by
  have hIcc : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ n ∈ s, -(M : ℤ) ≤ n ∧ n ≤ (M : ℤ) := by
      refine ⟨s.sup (fun n => n.natAbs), fun n hn => ?_⟩
      have hle : n.natAbs ≤ s.sup (fun m => m.natAbs) := Finset.le_sup hn
      omega
    refine ⟨M, fun N hN n hn => ?_⟩
    simp only [Finset.mem_Icc]
    have hMn := hM n hn
    omega
  exact hf.hasSum.comp hIcc

/-- Removing the winding cutoff at fixed `β` recovers the full lowest-band trace (`#DEF-15`). -/
theorem tendsto_pendulumTruncatedTrace_atTop_cutoff (Estar Δ θ β : ℝ) :
    Tendsto (fun N : ℕ => pendulumTruncatedTrace N Estar Δ θ β)
      atTop (𝓝 (pendulumTrace Estar Δ θ β)) := by
  have hf := hasSum_pendulumTrace_fourier Estar Δ θ β
  have hC := tendsto_sum_Icc_complex hf.summable
  rw [hf.tsum_eq] at hC
  have hre : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (pendulumSectorWeight Estar Δ β k : ℂ) * Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))).re)
      atTop (𝓝 ((pendulumTrace Estar Δ θ β : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hC
  have heven : ∀ k : ℤ, pendulumSectorWeight Estar Δ β (-k) = pendulumSectorWeight Estar Δ β k := by
    intro k; unfold pendulumSectorWeight; rw [besselI_neg]
  have hre' : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (pendulumSectorWeight Estar Δ β k : ℂ) * Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))).re)
      atTop (𝓝 (pendulumTrace Estar Δ θ β)) := by
    simpa only [Complex.ofReal_re] using hre
  refine hre'.congr fun N => ?_
  have hrew : (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (pendulumSectorWeight Estar Δ β k : ℂ) * Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ))) =
      (pendulumTruncatedTrace N Estar Δ θ β : ℂ) := by
    unfold pendulumTruncatedTrace
    rw [T001_226.cosine_sum_eq_exp N θ (pendulumSectorWeight Estar Δ β) heven]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    apply congrArg (· * (pendulumSectorWeight Estar Δ β k : ℂ))
    apply congrArg Complex.exp
    ring
  rw [hrew, Complex.ofReal_re]

/-- **Order-of-limits separation for the pendulum free energy (`Aghaie:2026pkf#CLAIM-21`,
`#CLAIM-23`, `#CLAIM-26`, reusing `T001_226.log_abs_limit`):**
for `K > 0` and any `N : ℕ`, `S, ω, θ : ℝ`:
(1) removing `N → ∞` first at fixed `β` recovers `pendulumTrace` and then taking `β → ∞` gives free energy `E₀(θ) = ω / 2 - 2 K exp(-S) cos θ`;
(2) taking `β → ∞` at fixed `N` gives `-log |Z(θ, β; N)| / β → ω / 2 - 2 K exp(-S) = E₀(0)`;
(3) the two limits disagree iff `Real.cos θ ≠ 1`. -/
theorem pendulum_order_of_limits_freeEnergy (N : ℕ) (θ K S ω : ℝ) (hK : 0 < K) :
    (∀ β : ℝ, Tendsto (fun M : ℕ => pendulumTruncatedTrace M (ω / 2) (K * Real.exp (-S)) θ β)
      atTop (𝓝 (pendulumTrace (ω / 2) (K * Real.exp (-S)) θ β))) ∧
    Tendsto (fun β : ℝ => -(1 / β) * Real.log (pendulumTrace (ω / 2) (K * Real.exp (-S)) θ β))
      atTop (𝓝 (pendulumEnergy (ω / 2) (K * Real.exp (-S)) θ)) ∧
    Tendsto (fun β : ℝ => -Real.log |pendulumTruncatedTrace N (ω / 2) (K * Real.exp (-S)) θ β| / β)
      atTop (𝓝 (pendulumEnergy (ω / 2) (K * Real.exp (-S)) 0)) ∧
    (pendulumEnergy (ω / 2) (K * Real.exp (-S)) θ ≠ pendulumEnergy (ω / 2) (K * Real.exp (-S)) 0 ↔
      Real.cos θ ≠ 1) := by
  refine ⟨fun β => tendsto_pendulumTruncatedTrace_atTop_cutoff (ω / 2) (K * Real.exp (-S)) θ β,
    tendsto_pendulumFreeEnergy (ω / 2) (K * Real.exp (-S)) θ, ?_, ?_⟩
  · have h226 := (T001_226.log_abs_limit N θ K S ω hK).2
    have hE0 : pendulumEnergy (ω / 2) (K * Real.exp (-S)) 0 = ω / 2 - T001_226.rate K S := by
      unfold pendulumEnergy T001_226.rate; simp; ring
    rw [hE0]
    refine h226.congr fun β => ?_
    rw [pendulumTruncatedTrace_eq_T001_226_Z]
  · unfold pendulumEnergy
    rw [Real.cos_zero, mul_one]
    have hpos : 0 < 2 * (K * Real.exp (-S)) := by positivity
    constructor
    · intro hne hc
      exact hne (by rw [hc, mul_one])
    · intro hc heq
      have hmul : 2 * (K * Real.exp (-S)) * (Real.cos θ - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | hsub
      · linarith
      · exact hc (sub_eq_zero.mp hsub)

/-- **Printed `#EQ-42` (L869) prefactor discrepancy at `N = 0` (`K > 0`):**
the ratio of the printed L869 prefactor `(1/2) √(π / (K exp(-S)))` to the exact `T001_226.leading 0 θ K S`
equals `π ≠ 1` (confirming the missing `1 / π` factor even when `f(0) = 1`). -/
theorem eq42_printed_prefactor_discrepancy (θ K S : ℝ) (hK : 0 < K) :
    ((1 / 2 : ℝ) * Real.sqrt (Real.pi / (K * Real.exp (-S)))) / T001_226.leading 0 θ K S = Real.pi ∧
    Real.pi ≠ 1 := by
  have hKs : 0 < K * Real.exp (-S) := by positivity
  have hc0 : T001_226.coeff 0 θ 0 = 1 := by
    unfold T001_226.coeff; simp [T001_147.a_zero]
  have hord : T001_226.order 0 θ = 0 := by
    unfold T001_226.order; simp [hc0]
  have hlead : T001_226.leading 0 θ K S = 1 / (2 * Real.sqrt (Real.pi * (K * Real.exp (-S)))) := by
    unfold T001_226.leading T001_226.rate
    rw [hord, hc0, pow_zero, mul_one,
      show 2 * Real.pi * (2 * K * Real.exp (-S)) = 4 * (Real.pi * (K * Real.exp (-S))) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]
  refine ⟨?_, by linarith [Real.pi_gt_three]⟩
  rw [hlead, Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
  have hsπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsK : Real.sqrt (K * Real.exp (-S)) ≠ 0 := (Real.sqrt_pos.mpr hKs).ne'
  field_simp [hsπ, hsK]
  rw [sq, Real.mul_self_sqrt Real.pi_pos.le]

/-! ## Section 4: Localized-Well Shift Basis, Tight-Binding Hamiltonian & Discrete Completeness
(`Aghaie:2026pkf#DEF-17`, `#EQ-44..#EQ-46`) -/

/-- Orthonormal localized-well state `|2π n⟩` in `Lattice = ℓ²(ℤ, ℂ)` (`Aghaie:2026pkf#DEF-17`). -/
def wellState (n : ℤ) : Lattice :=
  lp.single 2 n (1 : ℂ)

/-- Continuous linear map for shift by `k` lattice sites on `ℓ²(ℤ, ℂ)`. -/
def shiftOpCLM (k : ℤ) : Lattice →L[ℂ] Lattice :=
  (shiftL2 k).toLinearIsometry.toContinuousLinearMap

/-- Unit shift operator `G` (`|2π n⟩ ↦ |2π (n + 1)⟩`, `Aghaie:2026pkf#EQ-44`). -/
def shiftOp : Lattice →L[ℂ] Lattice :=
  shiftOpCLM 1

/-- Shift action on localized wells (`Aghaie:2026pkf#EQ-44`, L904): `G |2π n⟩ = |2π(n + 1)⟩`. -/
theorem shiftOp_wellState (n : ℤ) : shiftOp (wellState n) = wellState (n + 1) := by
  exact shiftL2_single 1 n 1

lemma inner_wellState (m n : ℤ) :
    ⟪wellState m, wellState n⟫_ℂ = if m = n then (1 : ℂ) else 0 := by
  unfold wellState
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single m]
  · simp only [lp.single_apply, Pi.single_eq_same]
    split_ifs with h
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; simp
  · intro k hk
    simp only [lp.single_apply, Pi.single_eq_of_ne hk, inner_zero_left]

/-- Orthonormality of the localized-well basis `{|2π n⟩}_{n ∈ ℤ}`. -/
theorem wellState_orthonormal : Orthonormal ℂ wellState := by
  rw [orthonormal_iff_ite]
  intro m n
  exact inner_wellState m n

/-- Finite-cutoff `θ`-state with the printed L908 sign (`+i n θ`, `Aghaie:2026pkf#EQ-45`). -/
def thetaStatePos (M : ℕ) (θ : ℝ) : Lattice :=
  ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) • wellState n

/-- Finite-cutoff `θ`-state with the corrected sign (`-i n θ`, giving approximate shift eigenvalue `e^{+iθ}` up to boundary residual norm `√2`). -/
def thetaStateNeg (M : ℕ) (θ : ℝ) : Lattice :=
  ∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), Complex.exp (-((n : ℂ) * Complex.I * (θ : ℂ))) • wellState n

/-- Exact shift residual on `thetaStatePos` (`#EQ-45`, L908): the printed `+i n θ` sum has
approximate shift eigenvalue `exp(-i θ)` (which differs from the printed `exp(+i θ)` iff
`Real.sin θ ≠ 0`, see `eq45_eigenvalue_sign_mismatch`), with boundary residual norm `√2`. -/
theorem shiftOp_thetaStatePos (M : ℕ) (θ : ℝ) :
    shiftOp (thetaStatePos M θ) - Complex.exp (-(Complex.I * (θ : ℂ))) • thetaStatePos M θ =
      Complex.exp ((M : ℂ) * Complex.I * (θ : ℂ)) • wellState ((M : ℤ) + 1) -
        Complex.exp (-(((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ))) • wellState (-(M : ℤ)) ∧
    ‖shiftOp (thetaStatePos M θ) - Complex.exp (-(Complex.I * (θ : ℂ))) • thetaStatePos M θ‖ =
      Real.sqrt 2 := by
  have hres : shiftOp (thetaStatePos M θ) - Complex.exp (-(Complex.I * (θ : ℂ))) • thetaStatePos M θ =
      Complex.exp ((M : ℂ) * Complex.I * (θ : ℂ)) • wellState ((M : ℤ) + 1) -
        Complex.exp (-(((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ))) • wellState (-(M : ℤ)) := by
    unfold thetaStatePos
    rw [map_sum, Finset.smul_sum]
    have hshift : (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        shiftOp (Complex.exp ((n : ℂ) * Complex.I * (θ : ℂ)) • wellState n)) =
        ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) + 1),
          Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * (θ : ℂ)) • wellState m := by
      refine Finset.sum_nbij (fun n : ℤ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro m hm
        refine ⟨m - 1, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
      · intro n _
        rw [map_smul, shiftOp_wellState, add_sub_cancel_right]
    rw [hshift]
    have hIcc1 : Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) + 1) =
        insert ((M : ℤ) + 1) (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc (-(M : ℤ)) (M : ℤ) =
        insert (-(M : ℤ)) (Finset.Icc (-(M : ℤ) + 1) (M : ℤ)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((M : ℤ) + 1) ∉ Finset.Icc (-(M : ℤ) + 1) (M : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hnot2 : (-(M : ℤ)) ∉ Finset.Icc (-(M : ℤ) + 1) (M : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc1, hIcc2, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have hmid : (∑ m ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ),
        Complex.exp (((m - 1 : ℤ) : ℂ) * Complex.I * (θ : ℂ)) • wellState m) =
        ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) (M : ℤ),
          Complex.exp (-(Complex.I * (θ : ℂ))) •
            (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) • wellState m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul, ← Complex.exp_add]
      apply congrArg (· • wellState m)
      apply congrArg Complex.exp
      push_cast; ring
    rw [hmid, add_sub_add_right_eq_sub, add_sub_cancel_right, smul_smul, ← Complex.exp_add]
    have hbot : -(Complex.I * (θ : ℂ)) + ((-(M : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ) =
        -(((M : ℂ) + 1) * Complex.I * (θ : ℂ)) := by push_cast; ring
    rw [hbot]
    rfl
  refine ⟨hres, ?_⟩
  rw [hres]
  set a : ℂ := Complex.exp ((M : ℂ) * Complex.I * (θ : ℂ))
  set b : ℂ := Complex.exp (-(((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ)))
  have ha : ‖a‖ = 1 := by
    have : a = Complex.exp ((((M : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [a]; apply congrArg Complex.exp; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hb : ‖b‖ = 1 := by
    have : b = Complex.exp (((-(((M : ℝ) + 1) * θ) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [b]; apply congrArg Complex.exp; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hne : ((M : ℤ) + 1) ≠ -(M : ℤ) := by omega
  have horth : ⟪a • wellState ((M : ℤ) + 1), b • wellState (-(M : ℤ))⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_wellState]
    simp only [hne, ↓reduceIte, mul_zero]
  have hsq : ‖a • wellState ((M : ℤ) + 1) - b • wellState (-(M : ℤ))‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero,
      norm_smul, norm_smul, ha, hb, one_mul, one_mul,
      wellState_orthonormal.1 ((M : ℤ) + 1), wellState_orthonormal.1 (-(M : ℤ))]
    norm_num
  have hnn : 0 ≤ ‖a • wellState ((M : ℤ) + 1) - b • wellState (-(M : ℤ))‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, hsq]

/-- Exact shift residual on `thetaStateNeg` (`#EQ-45`, corrected `-i n θ` sign):
approximate shift eigenvalue is `exp(+i θ)`, with boundary residual norm `√2`. -/
theorem shiftOp_thetaStateNeg (M : ℕ) (θ : ℝ) :
    shiftOp (thetaStateNeg M θ) - Complex.exp (Complex.I * (θ : ℂ)) • thetaStateNeg M θ =
      Complex.exp (-((M : ℂ) * Complex.I * (θ : ℂ))) • wellState ((M : ℤ) + 1) -
        Complex.exp (((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ)) • wellState (-(M : ℤ)) ∧
    ‖shiftOp (thetaStateNeg M θ) - Complex.exp (Complex.I * (θ : ℂ)) • thetaStateNeg M θ‖ =
      Real.sqrt 2 := by
  have hneg : thetaStateNeg M θ = thetaStatePos M (-θ) := by
    unfold thetaStateNeg thetaStatePos
    refine Finset.sum_congr rfl fun n _ => ?_
    apply congrArg (· • wellState n)
    apply congrArg Complex.exp
    push_cast; ring
  have h := shiftOp_thetaStatePos M (-θ)
  rw [← hneg] at h
  have he1 : Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
    apply congrArg Complex.exp; push_cast; ring
  have he2 : Complex.exp ((M : ℂ) * Complex.I * ((-θ : ℝ) : ℂ)) =
      Complex.exp (-((M : ℂ) * Complex.I * (θ : ℂ))) := by
    apply congrArg Complex.exp; push_cast; ring
  have he3 : Complex.exp (-(((M : ℤ) + 1 : ℂ) * Complex.I * ((-θ : ℝ) : ℂ))) =
      Complex.exp (((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ)) := by
    apply congrArg Complex.exp; push_cast; ring
  rw [he1, he2, he3] at h
  exact h

/-- **Printed `#EQ-45` (L906 vs. L908) eigenvalue sign mismatch:**
`exp(-i θ) = exp(+i θ)` holds **if and only if** `Real.sin θ = 0` (so L906 and L908 disagree at
every angle with `Real.sin θ ≠ 0`, e.g. `θ = π / 2`). -/
theorem eq45_eigenvalue_sign_mismatch (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) ↔ Real.sin θ = 0 := by
  have h1 : Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have h2 : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_ofReal_mul_I]
  rw [h1, h2]
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add] at him
    linarith
  · intro hs
    rw [hs]; simp

/-- Lowest-band tight-binding Hamiltonian `H = E_* I - Δ (U + U⁻¹)` on `ℓ²(ℤ, ℂ)`. -/
def tightBindingH (Estar Δ : ℝ) : Lattice →L[ℂ] Lattice :=
  (Estar : ℂ) • ContinuousLinearMap.id ℂ Lattice - (Δ : ℂ) • (shiftOpCLM 1 + shiftOpCLM (-1))

lemma shiftOpCLM_mul (k l : ℤ) : shiftOpCLM k * shiftOpCLM l = shiftOpCLM (k + l) :=
  ContinuousLinearMap.ext fun x => shift_add k l x

lemma shiftOpCLM_zero : shiftOpCLM 0 = (1 : Lattice →L[ℂ] Lattice) :=
  ContinuousLinearMap.ext fun x => shift_zero x

/-- Exact inverse-shift residual on `thetaStateNeg`: `U⁻¹ |θ⟩_M - e^{-iθ} |θ⟩_M` is supported on the
two boundary sites `-(M + 1)` and `M`. -/
lemma shiftOpInv_thetaStateNeg (M : ℕ) (θ : ℝ) :
    shiftOpCLM (-1) (thetaStateNeg M θ) - Complex.exp (-(Complex.I * (θ : ℂ))) • thetaStateNeg M θ =
      Complex.exp ((M : ℂ) * Complex.I * (θ : ℂ)) • wellState (-(M : ℤ) - 1) -
        Complex.exp (-(((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ))) • wellState (M : ℤ) := by
  have h1 := (shiftOp_thetaStateNeg M θ).1
  have hinv := congrArg (shiftOpCLM (-1)) h1
  have hmul : shiftOpCLM (-1) (shiftOp (thetaStateNeg M θ)) = thetaStateNeg M θ := by
    change (shiftOpCLM (-1) * shiftOpCLM 1) (thetaStateNeg M θ) = thetaStateNeg M θ
    rw [shiftOpCLM_mul, show (-1 : ℤ) + 1 = 0 by omega, shiftOpCLM_zero]; rfl
  have hw1 : shiftOpCLM (-1) (wellState ((M : ℤ) + 1)) = wellState (M : ℤ) := by
    change shiftL2 (-1) (lp.single 2 ((M : ℤ) + 1) 1) = lp.single 2 (M : ℤ) 1
    rw [shiftL2_single]; congr 1; omega
  have hw2 : shiftOpCLM (-1) (wellState (-(M : ℤ))) = wellState (-(M : ℤ) - 1) := by
    change shiftL2 (-1) (lp.single 2 (-(M : ℤ)) 1) = lp.single 2 (-(M : ℤ) - 1) 1
    rw [shiftL2_single, sub_eq_add_neg]
  rw [map_sub, map_smul, map_sub, map_smul, map_smul, hmul, hw1, hw2] at hinv
  have hsc := congrArg (fun v : Lattice => -(Complex.exp (-(Complex.I * (θ : ℂ)))) • v) hinv
  have he1 : -(Complex.exp (-(Complex.I * (θ : ℂ)))) * Complex.exp (Complex.I * (θ : ℂ)) = -1 := by
    rw [neg_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have he2 : -(Complex.exp (-(Complex.I * (θ : ℂ)))) * Complex.exp (-((M : ℂ) * Complex.I * (θ : ℂ))) =
      -Complex.exp (-(((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ))) := by
    rw [neg_mul, ← Complex.exp_add]
    congr 1; apply congrArg Complex.exp; push_cast; ring
  have he3 : -(Complex.exp (-(Complex.I * (θ : ℂ)))) * Complex.exp (((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ)) =
      -Complex.exp ((M : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [neg_mul, ← Complex.exp_add]
    congr 1; apply congrArg Complex.exp; push_cast; ring
  simp only [smul_sub, smul_smul, he1, he2, he3, neg_smul, one_smul, sub_neg_eq_add] at hsc
  calc
    shiftOpCLM (-1) (thetaStateNeg M θ) - Complex.exp (-(Complex.I * (θ : ℂ))) • thetaStateNeg M θ
      = -(Complex.exp (-(Complex.I * (θ : ℂ))) • thetaStateNeg M θ) +
          shiftOpCLM (-1) (thetaStateNeg M θ) := by abel
    _ = -(Complex.exp (-(((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ))) • wellState (M : ℤ)) +
          Complex.exp ((M : ℂ) * Complex.I * (θ : ℂ)) • wellState (-(M : ℤ) - 1) := hsc
    _ = Complex.exp ((M : ℂ) * Complex.I * (θ : ℂ)) • wellState (-(M : ℤ) - 1) -
          Complex.exp (-(((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ))) • wellState (M : ℤ) := by abel

/-- **Exact tight-binding Hamiltonian action on `thetaStateNeg` (`Aghaie:2026pkf#EQ-25`, `#EQ-44`, `#EQ-45`):**
`tightBindingH Estar Δ (thetaStateNeg M θ) - (pendulumEnergy Estar Δ θ) • thetaStateNeg M θ`
is supported solely on the boundary sites `{M + 1, -(M + 1), -M, M}` (at most four sites; `-M` and `M` coincide at `M = 0`). -/
theorem tightBindingH_thetaStateNeg (Estar Δ : ℝ) (M : ℕ) (θ : ℝ) :
    tightBindingH Estar Δ (thetaStateNeg M θ) -
      (pendulumEnergy Estar Δ θ : ℂ) • thetaStateNeg M θ =
      -(Δ : ℂ) •
        ((Complex.exp (-((M : ℂ) * Complex.I * (θ : ℂ))) • wellState ((M : ℤ) + 1) -
          Complex.exp (((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ)) • wellState (-(M : ℤ))) +
        (Complex.exp ((M : ℂ) * Complex.I * (θ : ℂ)) • wellState (-(M : ℤ) - 1) -
          Complex.exp (-(((M : ℤ) + 1 : ℂ) * Complex.I * (θ : ℂ))) • wellState (M : ℤ))) := by
  have h1 := (shiftOp_thetaStateNeg M θ).1
  have h2 := shiftOpInv_thetaStateNeg M θ
  have hcos : Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (-(Complex.I * (θ : ℂ))) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      show -((θ : ℂ) * Complex.I) = (-θ : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  unfold tightBindingH pendulumEnergy
  change (Estar : ℂ) • thetaStateNeg M θ -
      (Δ : ℂ) • (shiftOp (thetaStateNeg M θ) + shiftOpCLM (-1) (thetaStateNeg M θ)) -
      ((Estar - 2 * Δ * Real.cos θ : ℝ) : ℂ) • thetaStateNeg M θ = _
  rw [← h1, ← h2]
  have hsum : (shiftOp (thetaStateNeg M θ) - Complex.exp (Complex.I * (θ : ℂ)) • thetaStateNeg M θ) +
      (shiftOpCLM (-1) (thetaStateNeg M θ) - Complex.exp (-(Complex.I * (θ : ℂ))) • thetaStateNeg M θ) =
      (shiftOp (thetaStateNeg M θ) + shiftOpCLM (-1) (thetaStateNeg M θ)) -
        ((2 * Real.cos θ : ℝ) : ℂ) • thetaStateNeg M θ := by
    rw [← hcos, add_smul]
    abel
  have hsub_c : ((Estar - 2 * Δ * Real.cos θ : ℝ) : ℂ) =
      (Estar : ℂ) - (Δ : ℂ) * ((2 * Real.cos θ : ℝ) : ℂ) := by push_cast; ring
  rw [hsum, hsub_c, sub_smul, mul_smul, neg_smul, smul_sub]
  abel

lemma shiftOpCLM_pow (k : ℤ) (n : ℕ) : (shiftOpCLM k) ^ n = shiftOpCLM ((n : ℤ) * k) := by
  induction n with
  | zero => simp [shiftOpCLM_zero]
  | succ m ih =>
    rw [pow_succ, ih, shiftOpCLM_mul]
    congr 1; push_cast; ring

lemma norm_shiftOpCLM_le (k : ℤ) : ‖shiftOpCLM k‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact ((shiftL2 k).norm_map x).le

/-- Exact exponential series of `a • shiftOpCLM k` acting on `wellState m`. -/
lemma hasSum_exp_shiftOpCLM_wellState (a : ℂ) (k m : ℤ) :
    HasSum (fun n : ℕ => (a ^ n / (n.factorial : ℂ)) • wellState (m + (n : ℤ) * k))
      ((NormedSpace.exp (a • shiftOpCLM k)) (wellState m)) := by
  have hsumm : Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (a • shiftOpCLM k) ^ n := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖a‖) fun n => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, smul_pow, norm_smul, norm_pow, shiftOpCLM_pow]
    have h1 : ‖shiftOpCLM ((n : ℤ) * k)‖ ≤ 1 := norm_shiftOpCLM_le _
    calc
      (n.factorial : ℝ)⁻¹ * (‖a‖ ^ n * ‖shiftOpCLM ((n : ℤ) * k)‖)
        ≤ (n.factorial : ℝ)⁻¹ * (‖a‖ ^ n * 1) := by gcongr
      _ = ‖a‖ ^ n / (n.factorial : ℝ) := by ring
  have hclm : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (a • shiftOpCLM k) ^ n)
      (NormedSpace.exp (a • shiftOpCLM k)) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact hsumm.hasSum
  have happ := hclm.map (ContinuousLinearMap.apply ℂ Lattice (wellState m))
    (ContinuousLinearMap.apply ℂ Lattice (wellState m)).continuous
  refine happ.congr_fun fun n => ?_
  rw [Function.comp_apply, ContinuousLinearMap.apply_apply, smul_pow, shiftOpCLM_pow,
    smul_apply, smul_apply, smul_smul, div_eq_inv_mul]
  congr 1
  exact (shiftL2_single ((n : ℤ) * k) m 1).symm

/-- Exact matrix element `⟪wellState 0, exp (a • shiftOpCLM 1) (wellState m)⟫_ℂ`. -/
lemma inner_wellState_exp_shift_one (a : ℂ) (m : ℤ) :
    ⟪wellState 0, (NormedSpace.exp (a • shiftOpCLM 1)) (wellState m)⟫_ℂ =
      if m ≤ 0 then a ^ (-m).toNat / ((-m).toNat.factorial : ℂ) else 0 := by
  have h := (hasSum_exp_shiftOpCLM_wellState a 1 m).map
    (innerSL ℂ (wellState 0)) (innerSL ℂ (wellState 0)).continuous
  change ((innerSL ℂ) (wellState 0)) ((NormedSpace.exp (a • shiftOpCLM 1)) (wellState m)) = _
  rw [← h.tsum_eq]
  have hterm : ∀ n : ℕ,
      (innerSL ℂ (wellState 0)) ((a ^ n / (n.factorial : ℂ)) • wellState (m + (n : ℤ) * 1)) =
        if (0 : ℤ) = m + n then a ^ n / (n.factorial : ℂ) else 0 := by
    intro n
    change ⟪wellState 0, (a ^ n / (n.factorial : ℂ)) • wellState (m + (n : ℤ) * 1)⟫_ℂ = _
    rw [inner_smul_right, mul_one, inner_wellState]
    split_ifs <;> simp
  simp_rw [Function.comp_apply, hterm]
  split_ifs with hm
  · rw [tsum_eq_single (-m).toNat]
    · have heq : (0 : ℤ) = m + ((-m).toNat : ℤ) := by omega
      simp only [heq, ↓reduceIte]
    · intro n hn
      have hne : (0 : ℤ) ≠ m + (n : ℤ) := by omega
      simp only [hne, ↓reduceIte]
  · rw [tsum_congr (g := fun _ => (0 : ℂ)) fun n => by
      have hne : (0 : ℤ) ≠ m + (n : ℤ) := by omega
      simp only [hne, ↓reduceIte]]
    exact tsum_zero

/-- **Exact tight-binding propagator matrix element (`Aghaie:2026pkf#EQ-25`, `#EQ-37`, `#EQ-44`):**
for all `Estar, Δ, β : ℝ` and `k : ℤ`,
`⟪wellState 0, NormedSpace.exp (-(β : ℂ) • tightBindingH Estar Δ) (wellState k)⟫_ℂ = pendulumSectorWeight Estar Δ β k`. -/
theorem inner_wellState_exp_tightBindingH (Estar Δ β : ℝ) (k : ℤ) :
    ⟪wellState 0, (NormedSpace.exp (-(β : ℂ) • tightBindingH Estar Δ)) (wellState k)⟫_ℂ =
      (pendulumSectorWeight Estar Δ β k : ℂ) := by
  set a : ℂ := ((Δ * β : ℝ) : ℂ)
  set c : ℂ := ((-β * Estar : ℝ) : ℂ)
  have hdecomp : -(β : ℂ) • tightBindingH Estar Δ =
      c • (1 : Lattice →L[ℂ] Lattice) + (a • shiftOpCLM 1 + a • shiftOpCLM (-1)) := by
    unfold tightBindingH
    change -(β : ℂ) • ((Estar : ℂ) • (1 : Lattice →L[ℂ] Lattice) -
      (Δ : ℂ) • (shiftOpCLM 1 + shiftOpCLM (-1))) = _
    have hneg_smul : ∀ (r : ℂ) (T : Lattice →L[ℂ] Lattice), -(r • T) = (-r) • T :=
      fun r T => (neg_smul r T).symm
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, hneg_smul, smul_add]
    have hc' : -(β : ℂ) * (Estar : ℂ) = c := by dsimp only [c]; push_cast; ring
    have ha' : -(-(β : ℂ) * (Δ : ℂ)) = a := by dsimp only [a]; push_cast; ring
    rw [hc', ha']
  have hcomm1 : Commute (c • (1 : Lattice →L[ℂ] Lattice)) (a • shiftOpCLM 1 + a • shiftOpCLM (-1)) := by
    simp [Commute, SemiconjBy]
  have hcomm2 : Commute (a • shiftOpCLM 1) (a • shiftOpCLM (-1)) := by
    simp only [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, shiftOpCLM_mul]
    norm_num
  have hexp_c : NormedSpace.exp (c • (1 : Lattice →L[ℂ] Lattice)) =
      Complex.exp c • (1 : Lattice →L[ℂ] Lattice) := by
    have hmap := NormedSpace.map_exp (Algebra.ofId ℂ (Lattice →L[ℂ] Lattice))
      (continuous_algebraMap ℂ (Lattice →L[ℂ] Lattice)) c
    simpa [Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ] using hmap.symm
  rw [hdecomp, NormedSpace.exp_add_of_commute hcomm1, NormedSpace.exp_add_of_commute hcomm2, hexp_c]
  change ⟪wellState 0, Complex.exp c •
    ((NormedSpace.exp (a • shiftOpCLM 1)) ((NormedSpace.exp (a • shiftOpCLM (-1))) (wellState k)))⟫_ℂ = _
  rw [inner_smul_right]
  have hinner : ⟪wellState 0,
      (NormedSpace.exp (a • shiftOpCLM 1)) ((NormedSpace.exp (a • shiftOpCLM (-1))) (wellState k))⟫_ℂ =
      (besselI k (2 * Δ * β) : ℂ) := by
    let L : Lattice →L[ℂ] ℂ := (innerSL ℂ (wellState 0)).comp (NormedSpace.exp (a • shiftOpCLM 1))
    have hL := (hasSum_exp_shiftOpCLM_wellState a (-1) k).map L L.continuous
    change L ((NormedSpace.exp (a • shiftOpCLM (-1))) (wellState k)) = _
    rw [← hL.tsum_eq]
    have hterm : ∀ n : ℕ,
        L ((a ^ n / (n.factorial : ℂ)) • wellState (k + (n : ℤ) * (-1))) =
          if k ≤ (n : ℤ) then
            (a ^ n / (n.factorial : ℂ)) * (a ^ (n - k).toNat / ((n - k).toNat.factorial : ℂ))
          else 0 := by
      intro n
      dsimp only [L]
      rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, innerSL_apply_apply,
        inner_wellState_exp_shift_one a (k + (n : ℤ) * (-1))]
      have hneg : -(k + (n : ℤ) * (-1)) = (n : ℤ) - k := by ring
      rw [hneg]
      split_ifs with h1 h2
      · simp [smul_eq_mul]
      · omega
      · omega
      · simp
    simp_rw [Function.comp_apply, hterm]
    have hbessel : HasSum (fun m : ℕ =>
        (((Δ * β) ^ (k.natAbs + m + m) / (((k.natAbs + m).factorial : ℝ) * (m.factorial : ℝ)) : ℝ) : ℂ))
        (besselI k (2 * Δ * β) : ℂ) := by
      rw [← besselI_natAbs k (2 * Δ * β), show 2 * Δ * β = 2 * (Δ * β) by ring]
      exact Complex.hasSum_ofReal.mpr (hasSum_bessel_series k.natAbs (Δ * β))
    by_cases hk : 0 ≤ k
    · have hshift : HasSum (fun n : ℕ =>
          if k ≤ (n : ℤ) then
            (a ^ n / (n.factorial : ℂ)) * (a ^ (n - k).toNat / ((n - k).toNat.factorial : ℂ))
          else 0) (besselI k (2 * Δ * β) : ℂ) := by
        rw [← hasSum_nat_add_iff' k.toNat]
        have hzero : (∑ i ∈ Finset.range k.toNat,
            if k ≤ (i : ℤ) then
              (a ^ i / (i.factorial : ℂ)) * (a ^ (i - k).toNat / ((i - k).toNat.factorial : ℂ))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hnot : ¬ (k ≤ (i : ℤ)) := by omega
          simp [hnot]
        rw [hzero, sub_zero]
        refine hbessel.congr_fun fun m => ?_
        have hle : k ≤ ((m + k.toNat : ℕ) : ℤ) := by omega
        have htoNat : (((m + k.toNat : ℕ) : ℤ) - k).toNat = m := by omega
        have hna : k.natAbs = k.toNat := by omega
        simp only [hle, ↓reduceIte, htoNat, hna]
        dsimp only [a]
        push_cast
        rw [show k.toNat + m + m = (m + k.toNat) + m by omega, pow_add, add_comm k.toNat m]
        ring
      exact hshift.tsum_eq
    · have hshift : HasSum (fun n : ℕ =>
          if k ≤ (n : ℤ) then
            (a ^ n / (n.factorial : ℂ)) * (a ^ (n - k).toNat / ((n - k).toNat.factorial : ℂ))
          else 0) (besselI k (2 * Δ * β) : ℂ) := by
        refine hbessel.congr_fun fun m => ?_
        have hle : k ≤ (m : ℤ) := by omega
        have htoNat : ((m : ℤ) - k).toNat = k.natAbs + m := by omega
        simp only [hle, ↓reduceIte, htoNat]
        dsimp only [a]
        push_cast
        rw [show k.natAbs + m + m = m + (k.natAbs + m) by omega, pow_add]
        ring
      exact hshift.tsum_eq
  rw [hinner]
  unfold pendulumSectorWeight
  have hexp_c' : Complex.exp c = (Real.exp (-β * Estar) : ℂ) := by
    dsimp only [c]
    rw [Complex.ofReal_exp]
  rw [hexp_c', Complex.ofReal_mul]

/-- **Truncated trace as a tight-binding propagator overlap (`Aghaie:2026pkf#DEF-15`, `#EQ-44`, `#EQ-45`):**
for all `N : ℕ` and `Estar, Δ, θ, β : ℝ`,
`⟪wellState 0, NormedSpace.exp (-β • tightBindingH Estar Δ) (thetaStatePos N θ)⟫_ℂ = pendulumTruncatedTrace N Estar Δ θ β`. -/
theorem truncatedTrace_eq_wellState_sum (N : ℕ) (Estar Δ θ β : ℝ) :
    ⟪wellState 0, (NormedSpace.exp (-(β : ℂ) • tightBindingH Estar Δ)) (thetaStatePos N θ)⟫_ℂ =
      (pendulumTruncatedTrace N Estar Δ θ β : ℂ) := by
  unfold thetaStatePos pendulumTruncatedTrace
  rw [map_sum, inner_sum]
  have heven : ∀ k : ℤ, pendulumSectorWeight Estar Δ β (-k) = pendulumSectorWeight Estar Δ β k := by
    intro k; unfold pendulumSectorWeight; rw [besselI_neg]
  rw [T001_226.cosine_sum_eq_exp N θ (pendulumSectorWeight Estar Δ β) heven]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_right, inner_wellState_exp_tightBindingH]
  apply congrArg (· * (pendulumSectorWeight Estar Δ β k : ℂ))
  apply congrArg Complex.exp
  ring

/-- Helper: natural-number power of an operator exponential `(exp A) ^ N = exp ((N : ℂ) • A)`. -/
lemma exp_pow_nat (A : Lattice →L[ℂ] Lattice) (N : ℕ) :
    (NormedSpace.exp A) ^ N = NormedSpace.exp ((N : ℂ) • A) := by
  induction N with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_smul ℂ A, NormedSpace.exp_zero]
  | succ m ih =>
    rw [pow_succ, ih]
    have hcomm : Commute ((m : ℂ) • A) A := by
      simp [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm]
    rw [← NormedSpace.exp_add_of_commute hcomm]
    congr 1
    rw [Nat.cast_succ, add_smul (m : ℂ) (1 : ℂ) A, one_smul]

/-- **Discrete time-slicing semigroup identity and `#EQ-46` (L926) factor check:**
for any bounded operator `A : Lattice →L[ℂ] Lattice`, `T : ℝ`, and `N : ℕ` with `N ≠ 0`:
(1) `(exp (-(T / N) • A)) ^ N = exp (-T • A)`;
(2) the printed L926 factor `exp (-(T * N) • A)` raised to the `N`-th power equals
    `exp (-(T * N²) • A)`;
(3) `T * (N : ℝ) ^ 2 = T ↔ T = 0 ∨ N = 1` (disagreeing for every `N ≥ 2` and `T ≠ 0`). -/
theorem timeSlicing_semigroup_and_eq46_discrepancy (A : Lattice →L[ℂ] Lattice) (T : ℝ)
    {N : ℕ} (hN : N ≠ 0) :
    (NormedSpace.exp (-((T / (N : ℝ) : ℝ) : ℂ) • A)) ^ N =
      NormedSpace.exp (-(T : ℂ) • A) ∧
    (NormedSpace.exp (-((T * (N : ℝ) : ℝ) : ℂ) • A)) ^ N =
      NormedSpace.exp (-((T * (N : ℝ) ^ 2 : ℝ) : ℂ) • A) ∧
    (T * (N : ℝ) ^ 2 = T ↔ T = 0 ∨ N = 1) := by
  have hNC : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hN
  refine ⟨?_, ?_, ?_⟩
  · rw [exp_pow_nat, smul_smul]
    congr 2
    push_cast
    field_simp [hNC]
  · rw [exp_pow_nat, smul_smul]
    congr 2
    push_cast
    ring
  · constructor
    · intro h
      have hfac : T * (((N : ℝ) - 1) * ((N : ℝ) + 1)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with hT | hNfac
      · exact Or.inl hT
      · rcases mul_eq_zero.mp hNfac with hm1 | hp1
        · right
          have h1 : (N : ℝ) = 1 := sub_eq_zero.mp hm1
          exact_mod_cast h1
        · exfalso; linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    · rintro (rfl | rfl) <;> norm_num

/-! ## Section 5: Spectral Subtraction & Pendulum Curvature Bound
(`Aghaie:2026pkf#EQ-47`, `#EQ-27`, `#CLAIM-18`) -/

/-- Spectral-subtraction susceptibility formula (`Aghaie:2026pkf#EQ-47`, L517):
`χ = 1 / (4 π² I) - (1 / (2 π² I²)) * ∑' k, w k / ΔE k`. -/
def pendulumSpectralSusceptibility {ι : Type*} (I : ℝ) (w ΔE : ι → ℝ) : ℝ :=
  1 / (4 * Real.pi ^ 2 * I) - (1 / (2 * Real.pi ^ 2 * I ^ 2)) * ∑' k : ι, w k / ΔE k

/-- **Exact spectral-subtraction matching condition (`Aghaie:2026pkf#EQ-47`, `#EQ-27`):**
for `I > 0` and real `M, Δ`, `1 / (4 π² I) - (1 / (2 π² I²)) * M = 2 * Δ` holds **if and only if**
`M = (I / 2) * (1 - 8 π² I Δ)`. -/
theorem spectralSubtraction_eq_pendulumCurvature_iff {I : ℝ} (hI : 0 < I) (M Δ : ℝ) :
    1 / (4 * Real.pi ^ 2 * I) - (1 / (2 * Real.pi ^ 2 * I ^ 2)) * M = 2 * Δ ↔
      M = (I / 2) * (1 - 8 * Real.pi ^ 2 * I * Δ) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    field_simp [hI.ne', hπ] at h ⊢
    nlinarith
  · intro h
    rw [h]
    field_simp [hI.ne', hπ]
    ring

/-- **Free-rotor upper bound on spectral susceptibility (`Aghaie:2026pkf#EQ-47`):**
for `I > 0`, `w k ≥ 0`, and `ΔE k > 0`, `pendulumSpectralSusceptibility I w ΔE ≤ 1 / (4 π² I)`,
and under `Summable (fun k => w k / ΔE k)` equality holds **if and only if** `∀ k, w k = 0`. -/
theorem spectralSubtraction_le_freeRotor {ι : Type*} {I : ℝ} (hI : 0 < I) {w ΔE : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hΔE : ∀ k, 0 < ΔE k) :
    pendulumSpectralSusceptibility I w ΔE ≤ 1 / (4 * Real.pi ^ 2 * I) ∧
    (Summable (fun k => w k / ΔE k) →
      (pendulumSpectralSusceptibility I w ΔE = 1 / (4 * Real.pi ^ 2 * I) ↔ ∀ k, w k = 0)) := by
  have hMnn : 0 ≤ ∑' k : ι, w k / ΔE k :=
    tsum_nonneg fun k => div_nonneg (hw k) (hΔE k).le
  have hcoeff : 0 < 1 / (2 * Real.pi ^ 2 * I ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · unfold pendulumSpectralSusceptibility
    nlinarith
  · intro hsum
    unfold pendulumSpectralSusceptibility
    constructor
    · intro heq k
      have hM0 : ∑' j : ι, w j / ΔE j = 0 := by nlinarith
      have hle : w k / ΔE k ≤ ∑' j : ι, w j / ΔE j :=
        hsum.le_tsum k fun j _ => div_nonneg (hw j) (hΔE j).le
      have hdiv0 : w k / ΔE k = 0 := le_antisymm (hM0 ▸ hle) (div_nonneg (hw k) (hΔE k).le)
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (hΔE k).ne'
    · intro hw0
      have hM0 : ∑' j : ι, w j / ΔE j = 0 := by
        simp [hw0]
      rw [hM0, mul_zero, sub_zero]

/-- **Necessity of excited-state spectral weight for suppressed pendulum curvature
(`Aghaie:2026pkf#EQ-47`, `#EQ-27`, `#CLAIM-18`):**
for `I > 0`, `w k ≥ 0`, `ΔE k > 0`, `Summable (fun k => w k / ΔE k)`, if
`pendulumSpectralSusceptibility I w ΔE = 2 * Δ` with `2 * Δ < 1 / (4 π² I)`, then
`8 π² I Δ < 1`, `∑' k, w k / ΔE k = (I / 2) * (1 - 8 π² I Δ) > 0`, and `∃ k, 0 < w k`. -/
theorem pendulumCurvature_requires_excited_weight {ι : Type*} {I : ℝ} (hI : 0 < I)
    {w ΔE : ι → ℝ} (hw : ∀ k, 0 ≤ w k) (hΔE : ∀ k, 0 < ΔE k)
    (hsum : Summable (fun k => w k / ΔE k)) {Δ : ℝ}
    (hmatch : pendulumSpectralSusceptibility I w ΔE = 2 * Δ)
    (hsup : 2 * Δ < 1 / (4 * Real.pi ^ 2 * I)) :
    8 * Real.pi ^ 2 * I * Δ < 1 ∧
    (∑' k : ι, w k / ΔE k) = (I / 2) * (1 - 8 * Real.pi ^ 2 * I * Δ) ∧
    0 < ∑' k : ι, w k / ΔE k ∧
    ∃ k : ι, 0 < w k := by
  have hM : (∑' k : ι, w k / ΔE k) = (I / 2) * (1 - 8 * Real.pi ^ 2 * I * Δ) :=
    (spectralSubtraction_eq_pendulumCurvature_iff hI _ Δ).mp hmatch
  have h8 : 8 * Real.pi ^ 2 * I * Δ < 1 := by
    have hpos : 0 < 4 * Real.pi ^ 2 * I := by positivity
    have h1 := (lt_div_iff₀ hpos).mp hsup
    linarith
  have hMpos : 0 < ∑' k : ι, w k / ΔE k := by
    rw [hM]
    have hsub : 0 < 1 - 8 * Real.pi ^ 2 * I * Δ := by linarith
    positivity
  have hex : ∃ k : ι, 0 < w k := by
    by_contra hall
    push Not at hall
    have hw0 : ∀ k, w k = 0 := fun k => le_antisymm (hall k) (hw k)
    have htop := ((spectralSubtraction_le_freeRotor hI hw hΔE).2 hsum).mpr hw0
    linarith
  exact ⟨h8, hM, hMpos, hex⟩

/-! ## Section 6: Source-Linked `ProvenanceRecord`s
(`Aghaie:2026pkf#EQ-25..#EQ-27`, `#EQ-37..#EQ-39`, `#EQ-44..#EQ-47`) -/

def eq25_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-25"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.pendulumEnergy"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 713
    lineEnd := 717
    latexLabel := some "eq:E0 from schroedinger eq"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-07", "Aghaie:2026pkf#ASSUMP-08"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-05"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

def eq26_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-26"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.pendulumTrace_eq_exp"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 723
    lineEnd := 727
    latexLabel := some "eq:Z from schroedinger eq"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-07", "Aghaie:2026pkf#ASSUMP-08"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-05", "Aghaie:2026pkf#LIMIT-06"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

def eq27_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-27"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.pendulumTrace_curvature"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 729
    lineEnd := 735
    latexLabel := some "eq:chi from schroedinger eq"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-07", "Aghaie:2026pkf#ASSUMP-08"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-05", "Aghaie:2026pkf#LIMIT-06"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

def eq37_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-37"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.hasSum_pendulumSectorWeight"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 828
    lineEnd := 833
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-09"]
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

def eq38_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-38"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.fourierProj_pendulumTrace"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 841
    lineEnd := 844
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-09"]
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

def eq39_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-39"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.pendulumTruncatedTrace_eq_complex_mixture"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 846
    lineEnd := 850
    latexLabel := some "eq:Z with finite delta from Ztheta"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-09"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-07"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

def eq44_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-44"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.shiftOp_wellState"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 902
    lineEnd := 905
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-11"]
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

def eq45_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-45"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.shiftOp_thetaStatePos"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 906
    lineEnd := 909
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-11", "Aghaie:2026pkf#ASSUMP-12"]
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

def eq46_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-46"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.timeSlicing_semigroup_and_eq46_discrepancy"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 919
    lineEnd := 929
    latexLabel := some "eq:path integral definition"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-01"]
  validityLimits := ["Aghaie:2026pkf#LIMIT-01"]
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

def eq47_provenance : ProvenanceRecord where
  registryId := "Aghaie:2026pkf#EQ-47"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_230.spectralSubtraction_eq_pendulumCurvature_iff"
  kind := .equation
  source := {
    inspireKey := "Aghaie:2026pkf"
    arxivEprint := "2601.18248v2"
    file := "revised_manuscript.tex"
    lineStart := 515
    lineEnd := 518
    latexLabel := some "eq:ts from methodB"
  }
  assumptions := ["Aghaie:2026pkf#ASSUMP-01"]
  validityLimits := []
  signedBy := { github := "Jorge-Alda", model := "gemini-4-neon", reasoningEffort := .xhigh }

end
end LeanHEP.Topics.StrongCP.Extensions.T001_230
